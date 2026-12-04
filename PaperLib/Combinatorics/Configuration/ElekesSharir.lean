module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Elekes–Sharir Reduction for Planar Distinct Distances

Develops the Elekes–Sharir correspondence between planar distance quadruples in
`EuclideanSpace ℝ (Fin 2)` and pairwise intersections of lines in `ℝ³` (`Fin 3 → ℝ`), together
with the Guth–Katz non-clustering bounds showing that no point, plane, or ruling family of a
doubly-ruled quadric contains too many Elekes–Sharir lines.

## Main definitions

- `PaperLib.Configuration.elekesSharirLine`: the affine line $L_{p, q} \subset \mathbb{R}^3$
  parameterizing all non-translation orientation-preserving planar rigid motions mapping $p$ to $q$.
- `PaperLib.Configuration.elekesSharirPoint`: the parameterized point $\gamma_{p, q}(z)$ on
  $L_{p, q}$.
- `PaperLib.Configuration.elekesSharirLines`: the `Finset` of all lines $L_{p, q}$ for $p, q \in P$.
- `PaperLib.Configuration.lineMultiplicity`: the number of lines in a finite family passing through
  a point in $\mathbb{R}^3$.
- `PaperLib.Configuration.distanceQuadruples`: the `Finset` of off-diagonal equal-distance
  quadruples $((p_1, p_2), (q_1, q_2))$ in $P$.
- `PaperLib.Configuration.richPoints3D`: the `Finset` of $k$-rich points of a finite line family in
  $\mathbb{R}^3$.

## Main results

- `PaperLib.Configuration.elekesSharirLine_injective`: distinct pairs $(p, q)$ give distinct lines
  $L_{p, q}$, so $|\mathcal{L}_P| = |P|^2$.
- `PaperLib.Configuration.card_elekesSharirLines_through_le`: every point in $\mathbb{R}^3$ lies on
  at most $|P|$ lines of $\mathcal{L}_P$.
- `PaperLib.Configuration.card_elekesSharirLines_in_plane_le`: every plane in $\mathbb{R}^3$
  contains at most $|P|$ lines of $\mathcal{L}_P$.
- `PaperLib.Configuration.card_elekesSharirLines_transversal_le`: any subset of $\mathcal{L}_P$
  meeting all but finitely many lines of an infinite family of affine lines in $\mathbb{R}^3$ has
  cardinality at most $2 |P|$.
- `PaperLib.Configuration.card_distanceQuadruples_le`: the Elekes–Sharir quadruple bound relating
  $|Q(P)|$ to the sum of $\mu(x)(\mu(x) - 1)$ over $2$-rich intersection points of $\mathcal{L}_P$.
- `PaperLib.Configuration.card_distinctDistances_mul_quadruples`: Cauchy–Schwarz lower bound
  $(|P|(|P| - 1))^2 \le |\Delta^*(P)| \cdot |Q(P)|$.
- `PaperLib.Configuration.distinctDistances_lower_of_richPoints3D_bound`: dyadic summation
  converting a $O(|P|^3 / k^2)$ upper bound on $k$-rich points of $\mathcal{L}_P$ into the
  Guth–Katz lower bound $\Omega(|P| / \log |P|)$ on off-diagonal distinct distances.

## References

- G. Elekes and M. Sharir, *Incidences in three dimensions and distinct distances in the plane*,
  Combin. Probab. Comput. **20** (2011), no. 4, 571–608, doi:10.1017/S0963548311000137.
- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. (2) **181** (2015), no. 1, 155–190, doi:10.4007/annals.2015.181.1.2.
-/

public section

namespace PaperLib.Configuration

open Finset

/-- The affine line $L_{p, q} \subset \mathbb{R}^3$ parameterizing all non-translation
orientation-preserving rigid motions $(c_0, c_1, \cot(\theta/2))$ mapping $p$ to $q$. -/
def elekesSharirLine (p q : EuclideanSpace ℝ (Fin 2)) : Set (Fin 3 → ℝ) :=
  {x | ∃ z : ℝ,
    x 0 = (p 0 + q 0) / 2 + (q 1 - p 1) / 2 * z ∧
    x 1 = (p 1 + q 1) / 2 - (q 0 - p 0) / 2 * z ∧
    x 2 = z}

/-- The parameterized point on `elekesSharirLine p q` at height `z`. -/
noncomputable def elekesSharirPoint (p q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Fin 3 → ℝ :=
  ![(p 0 + q 0) / 2 + (q 1 - p 1) / 2 * z,
    (p 1 + q 1) / 2 - (q 0 - p 0) / 2 * z,
    z]

private lemma elekesSharirPoint_zero (p q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    elekesSharirPoint p q z 0 = (p 0 + q 0) / 2 + (q 1 - p 1) / 2 * z := rfl

private lemma elekesSharirPoint_one (p q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    elekesSharirPoint p q z 1 = (p 1 + q 1) / 2 - (q 0 - p 0) / 2 * z := rfl

private lemma elekesSharirPoint_two (p q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    elekesSharirPoint p q z 2 = z := rfl

private lemma fin3_ext {x y : Fin 3 → ℝ}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Membership characterization for `elekesSharirLine p q` via `elekesSharirPoint`. -/
theorem mem_elekesSharirLine_iff {p q : EuclideanSpace ℝ (Fin 2)} {x : Fin 3 → ℝ} :
    x ∈ elekesSharirLine p q ↔ x = elekesSharirPoint p q (x 2) := by
  constructor
  · rintro ⟨z, h0, h1, h2⟩
    subst h2
    exact fin3_ext h0 h1 rfl
  · intro hx
    refine ⟨x 2, ?_, ?_, rfl⟩
    · simpa [elekesSharirPoint_zero] using congrFun hx 0
    · simpa [elekesSharirPoint_one] using congrFun hx 1

/-- Every `elekesSharirPoint p q z` lies on `elekesSharirLine p q`. -/
@[simp]
theorem elekesSharirPoint_mem (p q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    elekesSharirPoint p q z ∈ elekesSharirLine p q :=
  ⟨z, rfl, rfl, rfl⟩

/-- `elekesSharirLine p q` is an affine line in `ℝ³` with direction vector having nonzero third
coordinate `1`. -/
theorem elekesSharirLine_eq_ray (p q : EuclideanSpace ℝ (Fin 2)) :
    elekesSharirLine p q =
      {x | ∃ t : ℝ, x = ![(p 0 + q 0) / 2, (p 1 + q 1) / 2, 0] +
        t • ![(q 1 - p 1) / 2, -(q 0 - p 0) / 2, 1]} := by
  ext x
  constructor
  · rintro ⟨z, h0, h1, h2⟩
    refine ⟨z, fin3_ext ?_ ?_ ?_⟩
    · simp [h0]; ring
    · simp [h1]; ring
    · simp [h2]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · have := congrFun ht 0; simp at this; linarith
    · have := congrFun ht 1; simp at this; linarith
    · have := congrFun ht 2; simpa using this

private lemma euclideanSpace_fin2_ext {p q : EuclideanSpace ℝ (Fin 2)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The map `(p, q) ↦ elekesSharirLine p q` is injective. -/
theorem elekesSharirLine_injective :
    Function.Injective (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      elekesSharirLine pq.1 pq.2) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
  dsimp only at heq
  have h0 : elekesSharirPoint p₁ q₁ 0 ∈ elekesSharirLine p₂ q₂ := by
    rw [← heq]; exact elekesSharirPoint_mem p₁ q₁ 0
  have h1 : elekesSharirPoint p₁ q₁ 1 ∈ elekesSharirLine p₂ q₂ := by
    rw [← heq]; exact elekesSharirPoint_mem p₁ q₁ 1
  rw [mem_elekesSharirLine_iff] at h0 h1
  have h00 := congrFun h0 0
  have h01 := congrFun h0 1
  have h10 := congrFun h1 0
  have h11 := congrFun h1 1
  simp only [elekesSharirPoint_zero, elekesSharirPoint_one, elekesSharirPoint_two,
    mul_zero, add_zero, sub_zero, mul_one] at h00 h01 h10 h11
  exact Prod.ext
    (euclideanSpace_fin2_ext (by linarith) (by linarith))
    (euclideanSpace_fin2_ext (by linarith) (by linarith))

/-- Explicit formula for `q` determined by `p` and `g ∈ elekesSharirLine p q`. -/
private lemma eq_of_mem_elekesSharirLine {p q : EuclideanSpace ℝ (Fin 2)} {g : Fin 3 → ℝ}
    (hg : g ∈ elekesSharirLine p q) :
    (1 + (g 2) ^ 2) * (q 0 - g 0) = ((g 2) ^ 2 - 1) * (p 0 - g 0) + 2 * g 2 * (p 1 - g 1) ∧
    (1 + (g 2) ^ 2) * (q 1 - g 1) = -2 * g 2 * (p 0 - g 0) + ((g 2) ^ 2 - 1) * (p 1 - g 1) := by
  rcases hg with ⟨z, h0, h1, h2⟩
  subst h2
  constructor
  · linear_combination -2 * h0 + 2 * g 2 * h1
  · linear_combination -2 * g 2 * h0 - 2 * h1

/-- For fixed `g ∈ ℝ³` and `p ∈ ℝ²`, there is at most one `q ∈ ℝ²` with `g ∈ elekesSharirLine p q`.
-/
theorem eq_right_of_mem_elekesSharirLine {p q₁ q₂ : EuclideanSpace ℝ (Fin 2)} {g : Fin 3 → ℝ}
    (h1 : g ∈ elekesSharirLine p q₁) (h2 : g ∈ elekesSharirLine p q₂) : q₁ = q₂ := by
  have ⟨ha1, hb1⟩ := eq_of_mem_elekesSharirLine h1
  have ⟨ha2, hb2⟩ := eq_of_mem_elekesSharirLine h2
  have hpos : (0 : ℝ) < 1 + (g 2) ^ 2 := by positivity
  have hq0 : q₁ 0 = q₂ 0 := by
    have : (1 + (g 2) ^ 2) * (q₁ 0 - q₂ 0) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hpos.ne']
  have hq1 : q₁ 1 = q₂ 1 := by
    have : (1 + (g 2) ^ 2) * (q₁ 1 - q₂ 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hpos.ne']
  exact euclideanSpace_fin2_ext hq0 hq1

/-- If two Elekes–Sharir lines `L_{p₁, q₁}` and `L_{p₂, q₂}` intersect at some `g ∈ ℝ³`, then
`‖p₁ - p₂‖² = ‖q₁ - q₂‖²`. -/
theorem dist_sq_eq_of_mem_elekesSharirLine_inter
    {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)} {g : Fin 3 → ℝ}
    (h1 : g ∈ elekesSharirLine p₁ q₁) (h2 : g ∈ elekesSharirLine p₂ q₂) :
    (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 = (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 := by
  have ⟨ha1, hb1⟩ := eq_of_mem_elekesSharirLine h1
  have ⟨ha2, hb2⟩ := eq_of_mem_elekesSharirLine h2
  have hda : (1 + (g 2) ^ 2) * (q₁ 0 - q₂ 0) =
      ((g 2) ^ 2 - 1) * (p₁ 0 - p₂ 0) + 2 * g 2 * (p₁ 1 - p₂ 1) := by linarith
  have hdb : (1 + (g 2) ^ 2) * (q₁ 1 - q₂ 1) =
      -2 * g 2 * (p₁ 0 - p₂ 0) + ((g 2) ^ 2 - 1) * (p₁ 1 - p₂ 1) := by linarith
  have hsq : (1 + (g 2) ^ 2) ^ 2 * ((q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2) =
      (1 + (g 2) ^ 2) ^ 2 * ((p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2) := by
    calc (1 + (g 2) ^ 2) ^ 2 * ((q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2)
        = ((1 + (g 2) ^ 2) * (q₁ 0 - q₂ 0)) ^ 2 + ((1 + (g 2) ^ 2) * (q₁ 1 - q₂ 1)) ^ 2 := by
            ring
      _ = (((g 2) ^ 2 - 1) * (p₁ 0 - p₂ 0) + 2 * g 2 * (p₁ 1 - p₂ 1)) ^ 2 +
            (-2 * g 2 * (p₁ 0 - p₂ 0) + ((g 2) ^ 2 - 1) * (p₁ 1 - p₂ 1)) ^ 2 := by
            rw [hda, hdb]
      _ = (1 + (g 2) ^ 2) ^ 2 * ((p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2) := by ring
  have hpos : (1 + (g 2) ^ 2) ^ 2 ≠ 0 := by positivity
  exact (mul_left_cancel₀ hpos hsq).symm

/-- Squared Euclidean distance on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
private lemma dist_sq_eq_coord (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Any non-translation equal-distance quadruple determines an intersection point of
`elekesSharirLine p₁ q₁` and `elekesSharirLine p₂ q₂`. -/
theorem exists_mem_elekesSharirLine_inter {p₁ p₂ q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hdist : dist p₁ p₂ = dist q₁ q₂) (hnt : q₂ - q₁ ≠ p₂ - p₁) :
    ∃ g : Fin 3 → ℝ, g ∈ elekesSharirLine p₁ q₁ ∧ g ∈ elekesSharirLine p₂ q₂ := by
  set α := p₂ 0 - p₁ 0
  set β := p₂ 1 - p₁ 1
  set γ := q₂ 0 - q₁ 0
  set δ := q₂ 1 - q₁ 1
  have hsq : α ^ 2 + β ^ 2 = γ ^ 2 + δ ^ 2 := by
    have := congrArg (· ^ 2) hdist
    rw [dist_sq_eq_coord, dist_sq_eq_coord] at this
    linear_combination this
  have hne_diff : (α - γ) ^ 2 + (β - δ) ^ 2 ≠ 0 := by
    intro h0
    have hαγ : α = γ := by nlinarith
    have hβδ : β = δ := by nlinarith
    apply hnt
    exact euclideanSpace_fin2_ext
      (by simp only [PiLp.sub_apply]; linarith)
      (by simp only [PiLp.sub_apply]; linarith)
  have hdenom : (α ^ 2 + β ^ 2) - (α * γ + β * δ) ≠ 0 := by
    intro h0
    apply hne_diff
    linear_combination 2 * h0 - hsq
  let z : ℝ := (β * γ - α * δ) / ((α ^ 2 + β ^ 2) - (α * γ + β * δ))
  have hnum0 : (α + γ) + (δ - β) * z = 0 := by
    have hmul : ((α + γ) + (δ - β) * z) * ((α ^ 2 + β ^ 2) - (α * γ + β * δ)) = 0 := by
      dsimp only [z]
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hdenom]
      linear_combination α * hsq
    exact (mul_eq_zero.mp hmul).resolve_right hdenom
  have hnum1 : (β + δ) - (γ - α) * z = 0 := by
    have hmul : ((β + δ) - (γ - α) * z) * ((α ^ 2 + β ^ 2) - (α * γ + β * δ)) = 0 := by
      dsimp only [z]
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hdenom]
      linear_combination β * hsq
    exact (mul_eq_zero.mp hmul).resolve_right hdenom
  refine ⟨elekesSharirPoint p₁ q₁ z, elekesSharirPoint_mem p₁ q₁ z, ?_⟩
  refine ⟨z, ?_, ?_, rfl⟩
  · simp only [elekesSharirPoint_zero]
    linear_combination -hnum0 / 2
  · simp only [elekesSharirPoint_one]
    linear_combination -hnum1 / 2

/-- Two distinct Elekes–Sharir lines intersect in at most one point. -/
theorem eq_of_mem_elekesSharirLine_inter {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : (p₁, q₁) ≠ (p₂, q₂)) {g₁ g₂ : Fin 3 → ℝ}
    (h11 : g₁ ∈ elekesSharirLine p₁ q₁) (h12 : g₁ ∈ elekesSharirLine p₂ q₂)
    (h21 : g₂ ∈ elekesSharirLine p₁ q₁) (h22 : g₂ ∈ elekesSharirLine p₂ q₂) :
    g₁ = g₂ := by
  rw [mem_elekesSharirLine_iff] at h11 h12 h21 h22
  by_cases hz : g₁ 2 = g₂ 2
  · rw [h11, h21, hz]
  · exfalso
    have h10 := congrFun (h11.symm.trans h12) 0
    have h11' := congrFun (h11.symm.trans h12) 1
    have h20 := congrFun (h21.symm.trans h22) 0
    have h21' := congrFun (h21.symm.trans h22) 1
    simp only [elekesSharirPoint_zero, elekesSharirPoint_one] at h10 h11' h20 h21'
    have hsub0 : ((q₁ 1 - p₁ 1) - (q₂ 1 - p₂ 1)) * (g₁ 2 - g₂ 2) = 0 := by
      linear_combination 2 * h10 - 2 * h20
    have hsub1 : ((q₁ 0 - p₁ 0) - (q₂ 0 - p₂ 0)) * (g₁ 2 - g₂ 2) = 0 := by
      linear_combination -2 * h11' + 2 * h21'
    have hzsub : g₁ 2 - g₂ 2 ≠ 0 := sub_ne_zero.mpr hz
    have hd1 := (mul_eq_zero.mp hsub0).resolve_right hzsub
    have hd0 := (mul_eq_zero.mp hsub1).resolve_right hzsub
    have hs0 : (p₁ 0 + q₁ 0) = (p₂ 0 + q₂ 0) := by linear_combination 2 * h10 - g₁ 2 * hd1
    have hs1 : (p₁ 1 + q₁ 1) = (p₂ 1 + q₂ 1) := by linear_combination 2 * h11' + g₁ 2 * hd0
    apply hne
    exact Prod.ext
      (euclideanSpace_fin2_ext (by linarith) (by linarith))
      (euclideanSpace_fin2_ext (by linarith) (by linarith))

/-- The `Finset` of all Elekes–Sharir lines `L_{p, q}` for `p, q ∈ P`. -/
noncomputable def elekesSharirLines (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Set (Fin 3 → ℝ)) := by
  classical exact (P ×ˢ P).image fun pq ↦ elekesSharirLine pq.1 pq.2

/-- The multiplicity of a point `g ∈ ℝ³` with respect to a finite family of lines `L`. -/
noncomputable def lineMultiplicity (L : Finset (Set (Fin 3 → ℝ))) (g : Fin 3 → ℝ) : ℕ := by
  classical exact (L.filter fun ℓ ↦ g ∈ ℓ).card

/-- Membership characterization for `elekesSharirLines P`. -/
theorem mem_elekesSharirLines_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : Set (Fin 3 → ℝ)} :
    ℓ ∈ elekesSharirLines P ↔ ∃ p ∈ P, ∃ q ∈ P, elekesSharirLine p q = ℓ := by
  classical
  unfold elekesSharirLines
  simp only [mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨p, hp, q, hq, h⟩ ↦ ⟨p, q, ⟨hp, hq⟩, h⟩⟩

/-- Expresses `lineMultiplicity L g` as a filtered cardinality for any `DecidablePred`. -/
theorem lineMultiplicity_eq_card_filter (L : Finset (Set (Fin 3 → ℝ))) (g : Fin 3 → ℝ)
    [DecidablePred fun ℓ : Set (Fin 3 → ℝ) ↦ g ∈ ℓ] :
    lineMultiplicity L g = (L.filter fun ℓ ↦ g ∈ ℓ).card := by
  unfold lineMultiplicity
  congr 1
  ext ℓ
  simp

/-- Exact cardinality `|(elekesSharirLines P)| = |P| ^ 2`. -/
@[simp]
theorem card_elekesSharirLines (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (elekesSharirLines P).card = P.card ^ 2 := by
  classical
  unfold elekesSharirLines
  rw [card_image_of_injective _ elekesSharirLine_injective, card_product, sq]

/-- Every point `g ∈ ℝ³` lies on at most `|P|` lines of `elekesSharirLines P`. -/
theorem card_elekesSharirLines_through_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (g : Fin 3 → ℝ) :
    lineMultiplicity (elekesSharirLines P) g ≤ P.card := by
  classical
  unfold lineMultiplicity
  have hcard :
      ((elekesSharirLines P).filter fun ℓ ↦ g ∈ ℓ).card =
      ((P ×ˢ P).filter fun pq ↦ g ∈ elekesSharirLine pq.1 pq.2).card := by
    unfold elekesSharirLines
    rw [filter_image, card_image_of_injective _ elekesSharirLine_injective]
  rw [hcard]
  refine card_le_card_of_injOn Prod.fst (fun pq hpq ↦ (mem_product.mp (mem_filter.mp hpq).1).1) ?_
  rintro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 hp
  dsimp only at hp
  subst hp
  have h1' := (mem_filter.mp h1).2
  have h2' := (mem_filter.mp h2).2
  exact Prod.ext rfl (eq_right_of_mem_elekesSharirLine h1' h2')

/-- Every plane `a x + b y + c z + d = 0` (`(a, b, c) ≠ 0`) contains at most `|P|` lines of
`elekesSharirLines P`. -/
theorem card_elekesSharirLines_in_plane_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {S : Finset (Set (Fin 3 → ℝ))} (hS : S ⊆ elekesSharirLines P)
    {a b c d : ℝ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hplane : ∀ ℓ ∈ S, ∀ x ∈ ℓ, a * x 0 + b * x 1 + c * x 2 + d = 0) :
    S.card ≤ P.card := by
  classical
  let T := (P ×ˢ P).filter fun pq ↦
    ∀ x ∈ elekesSharirLine pq.1 pq.2, a * x 0 + b * x 1 + c * x 2 + d = 0
  have hST : S.card ≤ T.card := by
    have hsub : S ⊆ T.image fun pq ↦ elekesSharirLine pq.1 pq.2 := by
      intro ℓ hℓ
      have hmem := hS hℓ
      unfold elekesSharirLines at hmem
      obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨pq, mem_filter.mpr ⟨hpq, hplane _ hℓ⟩, rfl⟩
    exact (card_le_card hsub).trans card_image_le
  refine hST.trans ?_
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    have hc : c ≠ 0 := by tauto
    have hemp : T = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro pq hpq
      have hpl := (mem_filter.mp hpq).2
      have h0 := hpl (elekesSharirPoint pq.1 pq.2 0) (elekesSharirPoint_mem pq.1 pq.2 0)
      have h1 := hpl (elekesSharirPoint pq.1 pq.2 1) (elekesSharirPoint_mem pq.1 pq.2 1)
      simp only [elekesSharirPoint_two, zero_mul, zero_add] at h0 h1
      exact hc (by linarith)
    rw [hemp, card_empty]
    exact Nat.zero_le _
  · have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp hab with ha | hb <;> positivity
    refine card_le_card_of_injOn Prod.fst (fun pq hpq ↦ (mem_product.mp (mem_filter.mp hpq).1).1) ?_
    rintro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 hp
    dsimp only at hp
    subst hp
    have hp1 := (mem_filter.mp h1).2
    have hp2 := (mem_filter.mp h2).2
    have h10 := hp1 (elekesSharirPoint p₁ q₁ 0) (elekesSharirPoint_mem p₁ q₁ 0)
    have h11 := hp1 (elekesSharirPoint p₁ q₁ 1) (elekesSharirPoint_mem p₁ q₁ 1)
    have h20 := hp2 (elekesSharirPoint p₁ q₂ 0) (elekesSharirPoint_mem p₁ q₂ 0)
    have h21 := hp2 (elekesSharirPoint p₁ q₂ 1) (elekesSharirPoint_mem p₁ q₂ 1)
    simp only [elekesSharirPoint_zero, elekesSharirPoint_one, elekesSharirPoint_two,
      mul_zero, add_zero, sub_zero, mul_one] at h10 h11 h20 h21
    have heq1 : a * (q₁ 0 - q₂ 0) + b * (q₁ 1 - q₂ 1) = 0 := by
      linear_combination 2 * h10 - 2 * h20
    have heq2 : -b * (q₁ 0 - q₂ 0) + a * (q₁ 1 - q₂ 1) = 0 := by
      linear_combination 2 * (h11 - h10) - 2 * (h21 - h20)
    have hq0 : (a ^ 2 + b ^ 2) * (q₁ 0 - q₂ 0) = 0 := by
      linear_combination a * heq1 - b * heq2
    have hq1 : (a ^ 2 + b ^ 2) * (q₁ 1 - q₂ 1) = 0 := by
      linear_combination b * heq1 + a * heq2
    have h0 := (mul_eq_zero.mp hq0).resolve_left hpos.ne'
    have h1 := (mul_eq_zero.mp hq1).resolve_left hpos.ne'
    exact Prod.ext rfl (euclideanSpace_fin2_ext (by linarith) (by linarith))

/-- Two circles in `ℝ²` with distinct centers intersect in at most two points. -/
private lemma card_two_circles_inter_le_two {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hb : b₁ ≠ b₂)
    (r₁ r₂ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (P.filter fun q ↦
      (q 0 - b₁ 0) ^ 2 + (q 1 - b₁ 1) ^ 2 = r₁ ∧
      (q 0 - b₂ 0) ^ 2 + (q 1 - b₂ 1) ^ 2 = r₂).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  have ⟨h1a, h1b⟩ := (mem_filter.mp hq₁).2
  have ⟨h2a, h2b⟩ := (mem_filter.mp hq₂).2
  have ⟨h3a, h3b⟩ := (mem_filter.mp hq₃).2
  set dx := b₂ 0 - b₁ 0
  set dy := b₂ 1 - b₁ 1
  have hd_pos : 0 < dx ^ 2 + dy ^ 2 := by
    have hne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (euclideanSpace_fin2_ext (by linarith) (by linarith))
    rcases hne with h | h <;> positivity
  have hlin2 : dx * (q₂ 0 - q₁ 0) + dy * (q₂ 1 - q₁ 1) = 0 := by
    linear_combination (h2a - h2b - h1a + h1b) / 2
  have hlin3 : dx * (q₃ 0 - q₁ 0) + dy * (q₃ 1 - q₁ 1) = 0 := by
    linear_combination (h3a - h3b - h1a + h1b) / 2
  set t₂ := (-(q₂ 0 - q₁ 0) * dy + (q₂ 1 - q₁ 1) * dx) / (dx ^ 2 + dy ^ 2)
  set t₃ := (-(q₃ 0 - q₁ 0) * dy + (q₃ 1 - q₁ 1) * dx) / (dx ^ 2 + dy ^ 2)
  have hq2x : q₂ 0 - q₁ 0 = -t₂ * dy := by
    dsimp only [t₂]; field_simp [hd_pos.ne']; linear_combination dx * hlin2
  have hq2y : q₂ 1 - q₁ 1 = t₂ * dx := by
    dsimp only [t₂]; field_simp [hd_pos.ne']; linear_combination dy * hlin2
  have hq3x : q₃ 0 - q₁ 0 = -t₃ * dy := by
    dsimp only [t₃]; field_simp [hd_pos.ne']; linear_combination dx * hlin3
  have hq3y : q₃ 1 - q₁ 1 = t₃ * dx := by
    dsimp only [t₃]; field_simp [hd_pos.ne']; linear_combination dy * hlin3
  have ht2_ne : t₂ ≠ 0 := by
    intro h0
    apply h12
    rw [h0] at hq2x hq2y
    exact euclideanSpace_fin2_ext (by linarith) (by linarith)
  have ht3_ne : t₃ ≠ 0 := by
    intro h0
    apply h13
    rw [h0] at hq3x hq3y
    exact euclideanSpace_fin2_ext (by linarith) (by linarith)
  have ht23_ne : t₂ ≠ t₃ := by
    intro h0
    apply h23
    rw [h0] at hq2x hq2y
    exact euclideanSpace_fin2_ext (by linarith) (by linarith)
  have hquad2 : t₂ * (t₂ * (dx ^ 2 + dy ^ 2) + 2 * (-(q₁ 0 - b₁ 0) * dy + (q₁ 1 - b₁ 1) * dx)) =
      0 := by
    have hq20 : q₂ 0 - b₁ 0 = (q₁ 0 - b₁ 0) - t₂ * dy := by linarith
    have hq21 : q₂ 1 - b₁ 1 = (q₁ 1 - b₁ 1) + t₂ * dx := by linarith
    linear_combination h2a - h1a - (q₂ 0 - b₁ 0 + (q₁ 0 - b₁ 0) - t₂ * dy) * hq20
      - (q₂ 1 - b₁ 1 + (q₁ 1 - b₁ 1) + t₂ * dx) * hq21
  have hquad3 : t₃ * (t₃ * (dx ^ 2 + dy ^ 2) + 2 * (-(q₁ 0 - b₁ 0) * dy + (q₁ 1 - b₁ 1) * dx)) =
      0 := by
    have hq30 : q₃ 0 - b₁ 0 = (q₁ 0 - b₁ 0) - t₃ * dy := by linarith
    have hq31 : q₃ 1 - b₁ 1 = (q₁ 1 - b₁ 1) + t₃ * dx := by linarith
    linear_combination h3a - h1a - (q₃ 0 - b₁ 0 + (q₁ 0 - b₁ 0) - t₃ * dy) * hq30
      - (q₃ 1 - b₁ 1 + (q₁ 1 - b₁ 1) + t₃ * dx) * hq31
  have hlin2' := (mul_eq_zero.mp hquad2).resolve_left ht2_ne
  have hlin3' := (mul_eq_zero.mp hquad3).resolve_left ht3_ne
  have hdiff : (t₂ - t₃) * (dx ^ 2 + dy ^ 2) = 0 := by linear_combination hlin2' - hlin3'
  exact (sub_ne_zero.mpr ht23_ne) ((mul_eq_zero.mp hdiff).resolve_right hd_pos.ne')

/-- Every non-horizontal affine line `{p + t • v | t : ℝ}` (`v 2 ≠ 0`) equals
`elekesSharirLine a b` for a pair `(a, b)`. -/
private lemma exists_elekesSharirLine_of_nonHorizontal {p v : Fin 3 → ℝ} (hv2 : v 2 ≠ 0) :
    ∃ a b : EuclideanSpace ℝ (Fin 2),
      {x : Fin 3 → ℝ | ∃ t : ℝ, x = p + t • v} = elekesSharirLine a b := by
  let x₀ := p 0 - p 2 / v 2 * v 0
  let y₀ := p 1 - p 2 / v 2 * v 1
  let u := v 0 / v 2
  let w := v 1 / v 2
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀ + w, y₀ - u]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀ - w, y₀ + u]
  have ha0 : a 0 = x₀ + w := rfl
  have ha1 : a 1 = y₀ - u := rfl
  have hb0 : b 0 = x₀ - w := rfl
  have hb1 : b 1 = y₀ + u := rfl
  refine ⟨a, b, ?_⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨p 2 + t * v 2, ?_, ?_, by simp⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha0, ha1, hb0, hb1]
      dsimp only [x₀, y₀, u, w]
      field_simp [hv2]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha0, ha1, hb0, hb1]
      dsimp only [x₀, y₀, u, w]
      field_simp [hv2]
      ring
  · rintro ⟨z, h0, h1, h2⟩
    refine ⟨(z - p 2) / v 2, fin3_ext ?_ ?_ ?_⟩
    · rw [ha0, ha1, hb0, hb1] at h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h0]
      dsimp only [x₀, y₀, u, w]
      field_simp [hv2]
      ring
    · rw [ha0, ha1, hb0, hb1] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1]
      dsimp only [x₀, y₀, u, w]
      field_simp [hv2]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h2]
      field_simp [hv2]
      ring

/-- Every horizontal affine line (`v 2 = 0`, `v ≠ 0`) is `{x | a * x 0 + b * x 1 = c ∧ x 2 = z₀}`
for some `(a, b) ≠ (0, 0)` and `c, z₀ : ℝ`. -/
private lemma horizontal_line_eq {p v : Fin 3 → ℝ} (hv : v ≠ 0) (hv2 : v 2 = 0) :
    ∃ a b c z₀ : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      {x : Fin 3 → ℝ | ∃ t : ℝ, x = p + t • v} =
        {x : Fin 3 → ℝ | a * x 0 + b * x 1 = c ∧ x 2 = z₀} := by
  refine ⟨v 1, -v 0, v 1 * p 0 - v 0 * p 1, p 2, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hv (fin3_ext (neg_eq_zero.mp h.2) h.1 hv2)
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv2, mul_zero,
        add_zero]
      exact ⟨by ring, trivial⟩
    · rintro ⟨hlin, hz⟩
      by_cases hv0 : v 0 ≠ 0
      · refine ⟨(x 0 - p 0) / v 0, fin3_ext ?_ ?_ ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hv0]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hv0]; linarith
        · simp [hv2, hz]
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := fun h0 ↦ hv (fin3_ext hv0 h0 hv2)
        refine ⟨(x 1 - p 1) / v 1, fin3_ext ?_ ?_ ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0, mul_zero, add_zero]
          have : v 1 * (x 0 - p 0) = 0 := by rw [hv0] at hlin; linarith
          linarith [(mul_eq_zero.mp this).resolve_left hv1]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hv1]; ring
        · simp [hv2, hz]

/-- Algebraic lemma for two horizontal lines: if both the `q`-determinant and `p`-determinant
vanish, then either `z₁ = z₂` (and the two normals are proportional) or `z₁ * z₂ = -1`. -/
private lemma horizontal_det_zero_imp {a₁ b₁ z₁ a₂ b₂ z₂ : ℝ}
    (h1 : a₁ ≠ 0 ∨ b₁ ≠ 0) (h2 : a₂ ≠ 0 ∨ b₂ ≠ 0)
    (hdq : (a₁ - b₁ * z₁) * (b₂ + a₂ * z₂) - (b₁ + a₁ * z₁) * (a₂ - b₂ * z₂) = 0)
    (hdp : (a₁ + b₁ * z₁) * (b₂ - a₂ * z₂) - (b₁ - a₁ * z₁) * (a₂ + b₂ * z₂) = 0) :
    (z₁ = z₂ ∧ a₁ * b₂ = b₁ * a₂) ∨ z₁ * z₂ = -1 := by
  have hsum : (a₁ * b₂ - b₁ * a₂) * (1 + z₁ * z₂) = 0 := by
    linear_combination (hdq + hdp) / 2
  have hdiff : (a₁ * a₂ + b₁ * b₂) * (z₂ - z₁) = 0 := by
    linear_combination (hdq - hdp) / 2
  by_cases hzz : z₁ = z₂
  · subst hzz
    have hpos : (0 : ℝ) < 1 + z₁ * z₁ := by nlinarith [sq_nonneg z₁]
    have hab0 := (mul_eq_zero.mp hsum).resolve_right hpos.ne'
    exact Or.inl ⟨rfl, by linarith⟩
  · have hdot : a₁ * a₂ + b₁ * b₂ = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (Ne.symm hzz))
    have hne_cross : a₁ * b₂ - b₁ * a₂ ≠ 0 := by
      intro hc
      have hsq : (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) =
          (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - b₁ * a₂) ^ 2 := by ring
      rw [hdot, hc] at hsq
      have hp1 : 0 < a₁ ^ 2 + b₁ ^ 2 := by rcases h1 with h | h <;> positivity
      have hp2 : 0 < a₂ ^ 2 + b₂ ^ 2 := by rcases h2 with h | h <;> positivity
      nlinarith
    have h1z := (mul_eq_zero.mp hsum).resolve_left hne_cross
    exact Or.inr (by linarith)

/-- Core transversal bound: any finite subset `S ⊆ elekesSharirLines P` whose lines each meet all
but finitely many lines of an infinite family `R` of affine lines in `ℝ³` has `S.card ≤ 2 * P.card`.
-/
theorem card_elekesSharirLines_transversal_le (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {S : Finset (Set (Fin 3 → ℝ))} (hS : S ⊆ elekesSharirLines P)
    {R : Set (Set (Fin 3 → ℝ))} (hR_inf : R.Infinite)
    (hR_line : ∀ M ∈ R, ∃ p v : Fin 3 → ℝ, v ≠ 0 ∧ M = {x | ∃ t : ℝ, x = p + t • v})
    (hmeet : ∀ ℓ ∈ S, Set.Finite {M ∈ R | Disjoint ℓ M}) :
    S.card ≤ 2 * P.card := by
  classical
  let bad : Set (Set (Fin 3 → ℝ)) := ⋃ ℓ ∈ (S : Set (Set (Fin 3 → ℝ))), {M ∈ R | Disjoint ℓ M}
  have hbad_fin : bad.Finite := S.finite_toSet.biUnion fun ℓ hℓ ↦ hmeet ℓ hℓ
  let Rgood : Set (Set (Fin 3 → ℝ)) := R \ bad
  have hRgood_inf : Rgood.Infinite := hR_inf.sdiff hbad_fin
  have hRgood_meet : ∀ ℓ ∈ S, ∀ M ∈ Rgood, (ℓ ∩ M).Nonempty := by
    intro ℓ hℓ M hM
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hM.2 (Set.mem_biUnion hℓ ⟨hM.1, Set.disjoint_iff_inter_eq_empty.mpr hemp⟩)
  let T : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (P ×ˢ P).filter fun pq ↦ elekesSharirLine pq.1 pq.2 ∈ S
  have hT_card : T.card = S.card := by
    have himg : T.image (fun pq ↦ elekesSharirLine pq.1 pq.2) = S := by
      ext ℓ
      simp only [T, mem_image, mem_filter]
      constructor
      · rintro ⟨pq, ⟨_, hmem⟩, rfl⟩; exact hmem
      · intro hℓ
        have hmem := hS hℓ
        unfold elekesSharirLines at hmem
        obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hmem
        exact ⟨pq, ⟨hpq, hℓ⟩, rfl⟩
    rw [← himg, card_image_of_injective _ elekesSharirLine_injective]
  rw [← hT_card]
  let RnonH : Set (Set (Fin 3 → ℝ)) :=
    {M ∈ Rgood | ∃ a b : EuclideanSpace ℝ (Fin 2), M = elekesSharirLine a b}
  by_cases hnh : ∃ M₁ ∈ RnonH, ∃ M₂ ∈ RnonH, M₁ ≠ M₂
  · rcases hnh with ⟨M₁, ⟨hM₁g, a₁, b₁, rfl⟩, M₂, ⟨hM₂g, a₂, b₂, rfl⟩, hne⟩
    have hab_ne : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne (by cases h; rfl)
    have hdist : ∀ pq ∈ T,
        (pq.1 0 - a₁ 0) ^ 2 + (pq.1 1 - a₁ 1) ^ 2 = (pq.2 0 - b₁ 0) ^ 2 + (pq.2 1 - b₁ 1) ^ 2 ∧
        (pq.1 0 - a₂ 0) ^ 2 + (pq.1 1 - a₂ 1) ^ 2 = (pq.2 0 - b₂ 0) ^ 2 + (pq.2 1 - b₂ 1) ^ 2 := by
      intro pq hpq
      have hmemS : elekesSharirLine pq.1 pq.2 ∈ S := (mem_filter.mp hpq).2
      obtain ⟨g₁, hg1a, hg1b⟩ := hRgood_meet _ hmemS _ hM₁g
      obtain ⟨g₂, hg2a, hg2b⟩ := hRgood_meet _ hmemS _ hM₂g
      exact ⟨dist_sq_eq_of_mem_elekesSharirLine_inter hg1a hg1b,
             dist_sq_eq_of_mem_elekesSharirLine_inter hg2a hg2b⟩
    by_cases hb : b₁ ≠ b₂
    · have hbound : T.card ≤ ∑ p ∈ P, (P.filter fun q ↦ (p, q) ∈ T).card := by
        have hsub : T ⊆ P.biUnion fun p ↦ (P.filter fun q ↦ (p, q) ∈ T).map
            ⟨fun q ↦ (p, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
          intro ⟨p, q⟩ hpq
          rw [mem_biUnion]
          refine ⟨p, (mem_product.mp (mem_filter.mp hpq).1).1, ?_⟩
          rw [mem_map]
          exact ⟨q, mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpq).1).2, hpq⟩, rfl⟩
        calc T.card ≤ (P.biUnion _).card := card_le_card hsub
          _ ≤ ∑ p ∈ P, _ := card_biUnion_le
          _ = ∑ p ∈ P, (P.filter fun q ↦ (p, q) ∈ T).card := by simp
      calc T.card ≤ ∑ p ∈ P, (P.filter fun q ↦ (p, q) ∈ T).card := hbound
        _ ≤ ∑ _p ∈ P, 2 := by
          refine sum_le_sum fun p _ ↦ ?_
          refine (card_le_card fun q hq ↦ ?_).trans
            (card_two_circles_inter_le_two hb
              ((p 0 - a₁ 0) ^ 2 + (p 1 - a₁ 1) ^ 2)
              ((p 0 - a₂ 0) ^ 2 + (p 1 - a₂ 1) ^ 2) P)
          have hq' := mem_filter.mp hq
          have ⟨hd1, hd2⟩ := hdist (p, q) hq'.2
          exact mem_filter.mpr ⟨hq'.1, hd1.symm, hd2.symm⟩
        _ = 2 * P.card := by simp [mul_comm]
    · push Not at hb
      have ha : a₁ ≠ a₂ := fun h ↦ hab_ne (Prod.ext h hb)
      have hbound : T.card ≤ ∑ q ∈ P, (P.filter fun p ↦ (p, q) ∈ T).card := by
        have hsub : T ⊆ P.biUnion fun q ↦ (P.filter fun p ↦ (p, q) ∈ T).map
            ⟨fun p ↦ (p, q), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
          intro ⟨p, q⟩ hpq
          rw [mem_biUnion]
          refine ⟨q, (mem_product.mp (mem_filter.mp hpq).1).2, ?_⟩
          rw [mem_map]
          exact ⟨p, mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpq).1).1, hpq⟩, rfl⟩
        calc T.card ≤ (P.biUnion _).card := card_le_card hsub
          _ ≤ ∑ q ∈ P, _ := card_biUnion_le
          _ = ∑ q ∈ P, (P.filter fun p ↦ (p, q) ∈ T).card := by simp
      calc T.card ≤ ∑ q ∈ P, (P.filter fun p ↦ (p, q) ∈ T).card := hbound
        _ ≤ ∑ _q ∈ P, 2 := by
          refine sum_le_sum fun q _ ↦ ?_
          refine (card_le_card fun p hp ↦ ?_).trans
            (card_two_circles_inter_le_two ha
              ((q 0 - b₁ 0) ^ 2 + (q 1 - b₁ 1) ^ 2)
              ((q 0 - b₂ 0) ^ 2 + (q 1 - b₂ 1) ^ 2) P)
          have hp' := mem_filter.mp hp
          have ⟨hd1, hd2⟩ := hdist (p, q) hp'.2
          exact mem_filter.mpr ⟨hp'.1, hd1, hd2⟩
        _ = 2 * P.card := by simp [mul_comm]
  · have hnh_sub : RnonH.Subsingleton := by
      intro M₁ h1 M₂ h2
      by_contra hne
      exact hnh ⟨M₁, h1, M₂, h2, hne⟩
    have hH_inf : (Rgood \ RnonH).Infinite := hRgood_inf.sdiff hnh_sub.finite
    obtain ⟨M₁, hM₁⟩ := hH_inf.nonempty
    obtain ⟨M₂, hM₂, h12⟩ := (hH_inf.sdiff (Set.finite_singleton M₁)).nonempty
    obtain ⟨M₃, hM₃, h13⟩ :=
      (hH_inf.sdiff ((Set.finite_singleton M₂).insert M₁)).nonempty
    have hM₁2 : M₁ ≠ M₂ := fun h ↦ h12 (by simp [h])
    have hM₁3 : M₁ ≠ M₃ := fun h ↦ h13 (by simp [h])
    have hM₂3 : M₂ ≠ M₃ := fun h ↦ h13 (by simp [h])
    have hhoriz : ∀ M ∈ Rgood \ RnonH,
        ∃ a b c z₀ : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          M = {x : Fin 3 → ℝ | a * x 0 + b * x 1 = c ∧ x 2 = z₀} := by
      intro M hM
      obtain ⟨p, v, hv, rfl⟩ := hR_line M hM.1.1
      have hv2 : v 2 = 0 := by
        by_contra hnz
        obtain ⟨a, b, hab⟩ := exists_elekesSharirLine_of_nonHorizontal hnz
        exact hM.2 ⟨hM.1, a, b, hab⟩
      exact horizontal_line_eq hv hv2
    obtain ⟨a₁, b₁, c₁, z₁, hab₁, hM₁_eq⟩ := hhoriz M₁ hM₁
    obtain ⟨a₂, b₂, c₂, z₂, hab₂, hM₂_eq⟩ := hhoriz M₂ hM₂
    obtain ⟨a₃, b₃, c₃, z₃, hab₃, hM₃_eq⟩ := hhoriz M₃ hM₃
    have hpair : ∀ {a b c z a' b' c' z' : ℝ} {M M' : Set (Fin 3 → ℝ)},
        M ∈ Rgood → M' ∈ Rgood → M ≠ M' →
        (a ≠ 0 ∨ b ≠ 0) → (a' ≠ 0 ∨ b' ≠ 0) →
        M = {x | a * x 0 + b * x 1 = c ∧ x 2 = z} →
        M' = {x | a' * x 0 + b' * x 1 = c' ∧ x 2 = z'} →
        T.card ≤ P.card ∨ z * z' = -1 := by
      intro a b c z a' b' c' z' M M' hMg hM'g hne hab hab' hMeq hM'eq
      have hlin : ∀ pq ∈ T,
          (a - b * z) * pq.2 0 + (b + a * z) * pq.2 1 +
            (a + b * z) * pq.1 0 + (b - a * z) * pq.1 1 = 2 * c ∧
          (a' - b' * z') * pq.2 0 + (b' + a' * z') * pq.2 1 +
            (a' + b' * z') * pq.1 0 + (b' - a' * z') * pq.1 1 = 2 * c' := by
        intro pq hpq
        have hmemS : elekesSharirLine pq.1 pq.2 ∈ S := (mem_filter.mp hpq).2
        obtain ⟨g, hg1, hg2⟩ := hRgood_meet _ hmemS _ hMg
        obtain ⟨g', hg'1, hg'2⟩ := hRgood_meet _ hmemS _ hM'g
        rw [hMeq] at hg2; rw [hM'eq] at hg'2
        rcases hg1 with ⟨zg, h0, h1, h2⟩
        rcases hg'1 with ⟨zg', h0', h1', h2'⟩
        have hzg : zg = z := h2.symm.trans hg2.2
        have hzg' : zg' = z' := h2'.symm.trans hg'2.2
        subst hzg; subst hzg'
        exact ⟨by linear_combination 2 * hg2.1 - 2 * a * h0 - 2 * b * h1,
               by linear_combination 2 * hg'2.1 - 2 * a' * h0' - 2 * b' * h1'⟩
      set dq := (a - b * z) * (b' + a' * z') - (b + a * z) * (a' - b' * z')
      set dp := (a + b * z) * (b' - a' * z') - (b - a * z) * (a' + b' * z')
      by_cases hdq : dq ≠ 0
      · left
        refine card_le_card_of_injOn Prod.fst
          (fun pq hpq ↦ (mem_product.mp (mem_filter.mp hpq).1).1) ?_
        rintro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 hp
        dsimp only at hp; subst hp
        have ⟨l1, l1'⟩ := hlin _ h1
        have ⟨l2, l2'⟩ := hlin _ h2
        have e1 : (a - b * z) * (q₁ 0 - q₂ 0) + (b + a * z) * (q₁ 1 - q₂ 1) = 0 := by
          linear_combination l1 - l2
        have e2 : (a' - b' * z') * (q₁ 0 - q₂ 0) + (b' + a' * z') * (q₁ 1 - q₂ 1) = 0 := by
          linear_combination l1' - l2'
        have hq0 : dq * (q₁ 0 - q₂ 0) = 0 := by
          dsimp only [dq]; linear_combination (b' + a' * z') * e1 - (b + a * z) * e2
        have hq1 : dq * (q₁ 1 - q₂ 1) = 0 := by
          dsimp only [dq]; linear_combination -(a' - b' * z') * e1 + (a - b * z) * e2
        exact Prod.ext rfl (euclideanSpace_fin2_ext
          (by linarith [(mul_eq_zero.mp hq0).resolve_left hdq])
          (by linarith [(mul_eq_zero.mp hq1).resolve_left hdq]))
      · push Not at hdq
        by_cases hdp : dp ≠ 0
        · left
          refine card_le_card_of_injOn Prod.snd
            (fun pq hpq ↦ (mem_product.mp (mem_filter.mp hpq).1).2) ?_
          rintro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 hq
          dsimp only at hq; subst hq
          have ⟨l1, l1'⟩ := hlin _ h1
          have ⟨l2, l2'⟩ := hlin _ h2
          have e1 : (a + b * z) * (p₁ 0 - p₂ 0) + (b - a * z) * (p₁ 1 - p₂ 1) = 0 := by
            linear_combination l1 - l2
          have e2 : (a' + b' * z') * (p₁ 0 - p₂ 0) + (b' - a' * z') * (p₁ 1 - p₂ 1) = 0 := by
            linear_combination l1' - l2'
          have hp0 : dp * (p₁ 0 - p₂ 0) = 0 := by
            dsimp only [dp]; linear_combination (b' - a' * z') * e1 - (b - a * z) * e2
          have hp1 : dp * (p₁ 1 - p₂ 1) = 0 := by
            dsimp only [dp]; linear_combination -(a' + b' * z') * e1 + (a + b * z) * e2
          exact Prod.ext
            (euclideanSpace_fin2_ext
              (by linarith [(mul_eq_zero.mp hp0).resolve_left hdp])
              (by linarith [(mul_eq_zero.mp hp1).resolve_left hdp]))
            rfl
        · push Not at hdp
          rcases horizontal_det_zero_imp hab hab' hdq hdp with ⟨rfl, hcross⟩ | hzz
          · left
            have hemp : T = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              intro pq hpq
              have hmemS : elekesSharirLine pq.1 pq.2 ∈ S := (mem_filter.mp hpq).2
              obtain ⟨g, hg1, hg2⟩ := hRgood_meet _ hmemS _ hMg
              obtain ⟨g', hg'1, hg'2⟩ := hRgood_meet _ hmemS _ hM'g
              rw [hMeq] at hg2; rw [hM'eq] at hg'2
              have hgeq : g = g' := by
                rw [mem_elekesSharirLine_iff] at hg1 hg'1
                rw [hg1, hg'1, hg2.2, hg'2.2]
              subst hgeq
              apply hne
              rw [hMeq, hM'eq]
              ext x
              simp only [Set.mem_ofPred_eq]
              constructor
              · rintro ⟨hx, hxz⟩
                refine ⟨?_, hxz⟩
                have ha2b2 : 0 < a ^ 2 + b ^ 2 := by rcases hab with h | h <;> positivity
                have hdiff : (a ^ 2 + b ^ 2) * (a' * x 0 + b' * x 1 - c') = 0 := by
                  have h1 := hg2.1; have h2 := hg'2.1
                  linear_combination (a * a' + b * b') * (hx - h1) + (a ^ 2 + b ^ 2) * h2
                    + (a * (x 1 - g 1) - b * (x 0 - g 0)) * hcross
                linarith [(mul_eq_zero.mp hdiff).resolve_left ha2b2.ne']
              · rintro ⟨hx, hxz⟩
                refine ⟨?_, hxz⟩
                have ha2b2 : 0 < a' ^ 2 + b' ^ 2 := by rcases hab' with h | h <;> positivity
                have hdiff : (a' ^ 2 + b' ^ 2) * (a * x 0 + b * x 1 - c) = 0 := by
                  have h1 := hg2.1; have h2 := hg'2.1
                  linear_combination (a * a' + b * b') * (hx - h2) + (a' ^ 2 + b' ^ 2) * h1
                    - (a' * (x 1 - g 1) - b' * (x 0 - g 0)) * hcross
                linarith [(mul_eq_zero.mp hdiff).resolve_left ha2b2.ne']
            rw [hemp, card_empty]
            exact Nat.zero_le _
          · exact Or.inr hzz
    rcases hpair hM₁.1 hM₂.1 hM₁2 hab₁ hab₂ hM₁_eq hM₂_eq with hle | hz12
    · omega
    rcases hpair hM₁.1 hM₃.1 hM₁3 hab₁ hab₃ hM₁_eq hM₃_eq with hle | hz13
    · omega
    rcases hpair hM₂.1 hM₃.1 hM₂3 hab₂ hab₃ hM₂_eq hM₃_eq with hle | hz23
    · omega
    exfalso
    have hsq : (z₁ * z₂ * z₃) ^ 2 = -1 := by
      calc (z₁ * z₂ * z₃) ^ 2 = (z₁ * z₂) * (z₁ * z₃) * (z₂ * z₃) := by ring
        _ = (-1) * (-1) * (-1) := by rw [hz12, hz13, hz23]
        _ = -1 := by norm_num
    nlinarith [sq_nonneg (z₁ * z₂ * z₃)]

/-- The `Finset` of off-diagonal equal-distance quadruples in `P`. -/
noncomputable def distanceQuadruples (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
            (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (P.offDiag ×ˢ P.offDiag).filter fun pq ↦
    dist pq.1.1 pq.1.2 = dist pq.2.1 pq.2.2

/-- Cauchy–Schwarz lower bound relating off-diagonal distinct distances and distance quadruples. -/
theorem card_distinctDistances_mul_quadruples (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (P.offDiag.card : ℝ) ^ 2 ≤
      ((P.offDiag.image fun pq ↦ dist pq.1 pq.2).card : ℝ) *
        ((distanceQuadruples P).card : ℝ) := by
  classical
  let D : Finset ℝ := P.offDiag.image fun pq ↦ dist pq.1 pq.2
  let m : ℝ → ℕ := fun r ↦ (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r).card
  have hsum1 : P.offDiag.card = ∑ r ∈ D, m r := by
    rw [card_eq_sum_card_image (fun pq ↦ dist pq.1 pq.2) P.offDiag]
  have hsum2 : (distanceQuadruples P).card = ∑ r ∈ D, (m r) ^ 2 := by
    have hpart : distanceQuadruples P =
        D.biUnion fun r ↦
          (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r) ×ˢ
          (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = r) := by
      ext ⟨pq₁, pq₂⟩
      simp only [distanceQuadruples, D, mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        exact ⟨dist pq₁.1 pq₁.2, ⟨pq₁, h1, rfl⟩, ⟨h1, rfl⟩, ⟨h2, hd.symm⟩⟩
      · rintro ⟨r, _, ⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
        exact ⟨⟨h1, h2⟩, hd1.trans hd2.symm⟩
    rw [hpart, card_biUnion]
    · refine sum_congr rfl fun r _ ↦ ?_
      rw [card_product, sq]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨pq₁, pq₂⟩ h1 h2
      simp only [mem_product, mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  have hcs : (∑ r ∈ D, (m r : ℝ)) ^ 2 ≤ (D.card : ℝ) * ∑ r ∈ D, (m r : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ r₁ ∈ D, ∑ r₂ ∈ D, ((m r₁ : ℝ) - (m r₂ : ℝ)) ^ 2 :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ r₁ ∈ D, ∑ r₂ ∈ D, ((m r₁ : ℝ) - (m r₂ : ℝ)) ^ 2 =
        2 * ((D.card : ℝ) * ∑ r ∈ D, (m r : ℝ) ^ 2 - (∑ r ∈ D, (m r : ℝ)) ^ 2) := by
      simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, ← sum_mul]
      ring
    linarith
  have h1r : (P.offDiag.card : ℝ) = ∑ r ∈ D, (m r : ℝ) := by exact_mod_cast hsum1
  have h2r : ((distanceQuadruples P).card : ℝ) = ∑ r ∈ D, (m r : ℝ) ^ 2 := by
    exact_mod_cast hsum2
  rw [h1r, h2r]
  exact hcs

/-- The `Finset` of `k`-rich points of a finite set of lines `L` in `ℝ³`. -/
noncomputable def richPoints3D (L : Finset (Set (Fin 3 → ℝ))) (k : ℕ) :
    Finset (Fin 3 → ℝ) := by
  classical
  let pairs := L.offDiag
  let candidates : Finset (Fin 3 → ℝ) :=
    pairs.biUnion fun ll ↦
      if h : ∃ g : Fin 3 → ℝ, g ∈ ll.1 ∧ g ∈ ll.2 then {Classical.choose h} else ∅
  exact candidates.filter fun g ↦ k ≤ lineMultiplicity L g

/-- Membership characterization for `richPoints3D L k` when `2 ≤ k` and distinct lines in `L`
intersect in at most one point. -/
theorem mem_richPoints3D_iff {L : Finset (Set (Fin 3 → ℝ))}
    (hinter : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∀ x y, x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y)
    {k : ℕ} (hk : 2 ≤ k) {g : Fin 3 → ℝ} :
    g ∈ richPoints3D L k ↔ k ≤ lineMultiplicity L g := by
  classical
  unfold richPoints3D
  rw [mem_filter]
  constructor
  · exact And.right
  · intro hge
    refine ⟨?_, hge⟩
    have h2 : 1 < (L.filter fun ℓ ↦ g ∈ ℓ).card := by
      unfold lineMultiplicity at hge
      omega
    obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne⟩ := one_lt_card.mp h2
    have hℓ₁' := mem_filter.mp hℓ₁
    have hℓ₂' := mem_filter.mp hℓ₂
    rw [mem_biUnion]
    refine ⟨(ℓ₁, ℓ₂), mem_offDiag.mpr ⟨hℓ₁'.1, hℓ₂'.1, hne⟩, ?_⟩
    have hex : ∃ x : Fin 3 → ℝ, x ∈ ℓ₁ ∧ x ∈ ℓ₂ := ⟨g, hℓ₁'.2, hℓ₂'.2⟩
    simp only [hex, ↓reduceDIte, mem_singleton]
    have hspec := Classical.choose_spec hex
    exact hinter ℓ₁ hℓ₁'.1 ℓ₂ hℓ₂'.1 hne g (Classical.choose hex) hℓ₁'.2 hℓ₂'.2 hspec.1 hspec.2

/-- **Elekes–Sharir Quadruple Bound**: the number of off-diagonal equal-distance quadruples in `P`
is bounded by `|P| ^ 3` (pure translations) plus `∑ g ∈ richPoints3D (elekesSharirLines P) 2,
μ(g) * (μ(g) - 1)` (rotations). -/
theorem card_distanceQuadruples_le (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (distanceQuadruples P).card ≤
      P.card ^ 3 +
        ∑ g ∈ richPoints3D (elekesSharirLines P) 2,
          lineMultiplicity (elekesSharirLines P) g *
            (lineMultiplicity (elekesSharirLines P) g - 1) := by
  classical
  let Q := distanceQuadruples P
  let Qtrans := Q.filter fun pq ↦ pq.2.2 - pq.2.1 = pq.1.2 - pq.1.1
  let Qrot := Q.filter fun pq ↦ pq.2.2 - pq.2.1 ≠ pq.1.2 - pq.1.1
  have hsplit : Q.card = Qtrans.card + Qrot.card := by
    rw [← card_filter_add_card_filter_not (fun pq ↦ pq.2.2 - pq.2.1 = pq.1.2 - pq.1.1)]
  rw [hsplit]
  refine Nat.add_le_add ?_ ?_
  · have hle : Qtrans.card ≤ ((P ×ˢ P) ×ˢ P).card := by
      refine card_le_card_of_injOn (fun pq ↦ ((pq.1.1, pq.1.2), pq.2.1)) ?_ ?_
      · intro pq hpq
        have hq := (mem_filter.mp (mem_filter.mp hpq).1).1
        have hp1 := (mem_offDiag.mp (mem_product.mp hq).1).1
        have hp2 := (mem_offDiag.mp (mem_product.mp hq).1).2.1
        have hq1 := (mem_offDiag.mp (mem_product.mp hq).2).1
        exact mem_product.mpr ⟨mem_product.mpr ⟨hp1, hp2⟩, hq1⟩
      · intro a ha b hb heq
        have hta := (mem_filter.mp ha).2
        have htb := (mem_filter.mp hb).2
        have h11 : a.1.1 = b.1.1 := congrArg (fun x ↦ x.1.1) heq
        have h12 : a.1.2 = b.1.2 := congrArg (fun x ↦ x.1.2) heq
        have h21 : a.2.1 = b.2.1 := congrArg (fun x ↦ x.2) heq
        have h22 : a.2.2 = b.2.2 := by
          have ha' : a.2.2 = a.2.1 + (a.1.2 - a.1.1) := eq_add_of_sub_eq' hta
          have hb' : b.2.2 = b.2.1 + (b.1.2 - b.1.1) := eq_add_of_sub_eq' htb
          rw [ha', hb', h11, h12, h21]
        exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    simpa [card_product, pow_succ, mul_assoc] using hle
  · let L := elekesSharirLines P
    let target := (richPoints3D L 2).sigma fun g ↦ (L.filter fun ℓ ↦ g ∈ ℓ).offDiag
    have htarget_card : target.card =
        ∑ g ∈ richPoints3D L 2,
          lineMultiplicity L g * (lineMultiplicity L g - 1) := by
      rw [card_sigma]
      refine sum_congr rfl fun g _ ↦ ?_
      unfold lineMultiplicity
      rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← htarget_card]
    have hinter : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∀ x y,
        x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y := by
      intro ℓ₁ h1 ℓ₂ h2 hne x y hx1 hx2 hy1 hy2
      unfold L elekesSharirLines at h1 h2
      obtain ⟨⟨p₁, q₁⟩, _, rfl⟩ := mem_image.mp h1
      obtain ⟨⟨p₂, q₂⟩, _, rfl⟩ := mem_image.mp h2
      exact eq_of_mem_elekesSharirLine_inter (fun h ↦ hne (by cases h; rfl)) hx1 hx2 hy1 hy2
    let f : ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
             (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) →
            Σ _g : Fin 3 → ℝ, Set (Fin 3 → ℝ) × Set (Fin 3 → ℝ) := fun pq ↦
      if h : ∃ g : Fin 3 → ℝ,
          g ∈ elekesSharirLine pq.1.1 pq.2.1 ∧ g ∈ elekesSharirLine pq.1.2 pq.2.2
      then ⟨Classical.choose h, (elekesSharirLine pq.1.1 pq.2.1, elekesSharirLine pq.1.2 pq.2.2)⟩
      else ⟨0, (∅, ∅)⟩
    refine card_le_card_of_injOn f ?_ ?_
    · intro pq hpq
      have hQ := mem_filter.mp (mem_filter.mp hpq).1
      have hnt := (mem_filter.mp hpq).2
      have h1 := mem_offDiag.mp (mem_product.mp hQ.1).1
      have h2 := mem_offDiag.mp (mem_product.mp hQ.1).2
      have hex := exists_mem_elekesSharirLine_inter hQ.2 hnt
      dsimp only [f, target]
      simp only [hex, ↓reduceDIte]
      rw [mem_coe, mem_sigma]
      set g := Classical.choose hex
      have hg : g ∈ elekesSharirLine pq.1.1 pq.2.1 ∧ g ∈ elekesSharirLine pq.1.2 pq.2.2 :=
        Classical.choose_spec hex
      have hL1 : elekesSharirLine pq.1.1 pq.2.1 ∈ L :=
        mem_image.mpr ⟨(pq.1.1, pq.2.1), mem_product.mpr ⟨h1.1, h2.1⟩, rfl⟩
      have hL2 : elekesSharirLine pq.1.2 pq.2.2 ∈ L :=
        mem_image.mpr ⟨(pq.1.2, pq.2.2), mem_product.mpr ⟨h1.2.1, h2.2.1⟩, rfl⟩
      have hLne : elekesSharirLine pq.1.1 pq.2.1 ≠ elekesSharirLine pq.1.2 pq.2.2 := by
        intro heq
        have hpair := @elekesSharirLine_injective (pq.1.1, pq.2.1) (pq.1.2, pq.2.2) heq
        exact h1.2.2 (Prod.mk.inj hpair).1
      have hmem1 : elekesSharirLine pq.1.1 pq.2.1 ∈ L.filter fun ℓ ↦ g ∈ ℓ :=
        mem_filter.mpr ⟨hL1, hg.1⟩
      have hmem2 : elekesSharirLine pq.1.2 pq.2.2 ∈ L.filter fun ℓ ↦ g ∈ ℓ :=
        mem_filter.mpr ⟨hL2, hg.2⟩
      refine ⟨(mem_richPoints3D_iff hinter le_rfl).mpr ?_,
        mem_offDiag.mpr ⟨hmem1, hmem2, hLne⟩⟩
      unfold lineMultiplicity
      have hpair_sub : ({elekesSharirLine pq.1.1 pq.2.1, elekesSharirLine pq.1.2 pq.2.2} :
          Finset (Set (Fin 3 → ℝ))) ⊆ L.filter fun ℓ ↦ g ∈ ℓ := by
        intro ℓ hℓ
        simp only [mem_insert, mem_singleton] at hℓ
        rcases hℓ with rfl | rfl <;> assumption
      simpa [card_pair hLne] using card_le_card hpair_sub
    · intro a ha b hb heq
      have hQa := mem_filter.mp (mem_filter.mp ha).1
      have hQb := mem_filter.mp (mem_filter.mp hb).1
      have hexa := exists_mem_elekesSharirLine_inter hQa.2 (mem_filter.mp ha).2
      have hexb := exists_mem_elekesSharirLine_inter hQb.2 (mem_filter.mp hb).2
      dsimp only [f] at heq
      simp only [hexa, hexb, ↓reduceDIte] at heq
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have he1 := @elekesSharirLine_injective (a.1.1, a.2.1) (b.1.1, b.2.1) (Prod.mk.inj h2).1
      have he2 := @elekesSharirLine_injective (a.1.2, a.2.2) (b.1.2, b.2.2) (Prod.mk.inj h2).2
      exact Prod.ext
        (Prod.ext (Prod.mk.inj he1).1 (Prod.mk.inj he2).1)
        (Prod.ext (Prod.mk.inj he1).2 (Prod.mk.inj he2).2)

/-- **Dyadic Reduction from 3D `k`-Rich Points to Planar Distinct Distances**: given `C > 0`
such that `|richPoints3D (elekesSharirLines P) k| ≤ C * |P|^3 / k^2` for every `2 ≤ k ≤ |P|`,
the off-diagonal distinct distance set of `P` has cardinality at least
`(Real.log 2 / (4 * (1 + 4 * C))) * |P| / Real.log |P|`. -/
theorem distinctDistances_lower_of_richPoints3D_bound
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : 2 ≤ P.card)
    {C : ℝ} (hC : 0 < C)
    (hrich : ∀ k : ℕ, 2 ≤ k → k ≤ P.card →
      ((richPoints3D (elekesSharirLines P) k).card : ℝ) ≤ C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2) :
    (Real.log 2 / (4 * (1 + 4 * C))) * (P.card : ℝ) / Real.log (P.card : ℝ) ≤
      ((P.offDiag.image fun pq ↦ dist pq.1 pq.2).card : ℝ) := by
  classical
  let L := elekesSharirLines P
  let N := P.card
  let J := Nat.log 2 N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hP
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2_le_logN : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) hN_ge2
  have hJ_le : (J : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hpow : (2 : ℕ) ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hpow_r : ((2 : ℝ) ^ J) ≤ (N : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ J) hpow_r
    simpa [Real.log_pow] using hlog
  have hJ_div : (J : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hJ_le
  have hinter : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∀ x y,
      x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y := by
    intro ℓ₁ h1 ℓ₂ h2 hne x y hx1 hx2 hy1 hy2
    unfold L elekesSharirLines at h1 h2
    obtain ⟨⟨p₁, q₁⟩, _, rfl⟩ := mem_image.mp h1
    obtain ⟨⟨p₂, q₂⟩, _, rfl⟩ := mem_image.mp h2
    exact eq_of_mem_elekesSharirLine_inter (fun h ↦ hne (by cases h; rfl)) hx1 hx2 hy1 hy2
  have hdyadic :
      (∑ g ∈ richPoints3D L 2,
          (lineMultiplicity L g : ℝ) * ((lineMultiplicity L g - 1 : ℕ) : ℝ)) ≤
        4 * C * (J : ℝ) * (N : ℝ) ^ 3 := by
    let part : ℕ → Finset (Fin 3 → ℝ) := fun j ↦
      (richPoints3D L 2).filter fun g ↦ Nat.log 2 (lineMultiplicity L g) = j
    have hcover : richPoints3D L 2 = (Finset.Icc 1 J).biUnion part := by
      ext g
      simp only [part, mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hg
        have hm2 : 2 ≤ lineMultiplicity L g := (mem_richPoints3D_iff hinter le_rfl).mp hg
        have hmN : lineMultiplicity L g ≤ N := card_elekesSharirLines_through_le P g
        have hlo : 1 ≤ Nat.log 2 (lineMultiplicity L g) :=
          Nat.le_log_of_pow_le (by norm_num) (by simpa using hm2)
        have hhi : Nat.log 2 (lineMultiplicity L g) ≤ J := Nat.log_mono_right hmN
        exact ⟨Nat.log 2 (lineMultiplicity L g), ⟨hlo, hhi⟩, hg, rfl⟩
      · rintro ⟨_, _, hg, _⟩
        exact hg
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 J) : Set ℕ) part := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hcover, sum_biUnion hdisj]
    calc ∑ j ∈ Finset.Icc 1 J, ∑ g ∈ part j,
            (lineMultiplicity L g : ℝ) * ((lineMultiplicity L g - 1 : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 J,
            4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * ((richPoints3D L (2 ^ j)).card : ℝ) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
          have h2j_ge2 : 2 ≤ 2 ^ j := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          have hsub : part j ⊆ richPoints3D L (2 ^ j) := by
            intro g hg
            have hg' := mem_filter.mp hg
            have hm2 : 2 ≤ lineMultiplicity L g := (mem_richPoints3D_iff hinter le_rfl).mp hg'.1
            have hpow : 2 ^ j ≤ lineMultiplicity L g := by
              rw [← hg'.2]
              exact Nat.pow_log_le_self 2 (by omega)
            exact (mem_richPoints3D_iff hinter h2j_ge2).mpr hpow
          calc ∑ g ∈ part j,
                  (lineMultiplicity L g : ℝ) * ((lineMultiplicity L g - 1 : ℕ) : ℝ)
              ≤ ∑ _g ∈ part j, 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 := by
                refine sum_le_sum fun g hg ↦ ?_
                have hg' := mem_filter.mp hg
                have hlt : lineMultiplicity L g < 2 ^ (j + 1) := by
                  rw [← hg'.2]
                  exact Nat.lt_pow_succ_log_self (by norm_num) _
                have hle_m : (lineMultiplicity L g : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
                  have hnat : lineMultiplicity L g ≤ 2 * 2 ^ j := by
                    have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
                    omega
                  exact_mod_cast hnat
                have hle_m1 : ((lineMultiplicity L g - 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
                  have hnat : lineMultiplicity L g - 1 ≤ 2 * 2 ^ j := by
                    have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
                    omega
                  exact_mod_cast hnat
                nlinarith [Nat.cast_nonneg (α := ℝ) (lineMultiplicity L g),
                  Nat.cast_nonneg (α := ℝ) (lineMultiplicity L g - 1)]
            _ = (part j).card * (4 * ((2 ^ j : ℕ) : ℝ) ^ 2) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ ((richPoints3D L (2 ^ j)).card : ℝ) * (4 * ((2 ^ j : ℕ) : ℝ) ^ 2) := by
                have hc : ((part j).card : ℝ) ≤ ((richPoints3D L (2 ^ j)).card : ℝ) := by
                  exact_mod_cast card_le_card hsub
                nlinarith [sq_nonneg ((2 ^ j : ℕ) : ℝ)]
            _ = 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * ((richPoints3D L (2 ^ j)).card : ℝ) := by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 J, 4 * C * (N : ℝ) ^ 3 := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
          have hjJ : j ≤ J := (mem_Icc.mp hj).2
          have h2j_ge2 : 2 ≤ 2 ^ j := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          have h2j_leN : 2 ^ j ≤ N :=
            (Nat.pow_le_pow_right (by norm_num) hjJ).trans (Nat.pow_log_le_self 2 (by omega))
          have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ 2 := by positivity
          have hb := hrich (2 ^ j) h2j_ge2 h2j_leN
          have hmul := mul_le_mul_of_nonneg_left hb
            (by positivity : (0 : ℝ) ≤ 4 * ((2 ^ j : ℕ) : ℝ) ^ 2)
          have hsimp : 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 * (C * (N : ℝ) ^ 3 / ((2 ^ j : ℕ) : ℝ) ^ 2) =
              4 * C * (N : ℝ) ^ 3 := by
            field_simp [h2j_pos.ne']
          linarith
      _ = 4 * C * (J : ℝ) * (N : ℝ) ^ 3 := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  have hQ_le : ((distanceQuadruples P).card : ℝ) ≤
      ((1 + 4 * C) / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ) := by
    have hnat : ((distanceQuadruples P).card : ℝ) ≤
        (N : ℝ) ^ 3 +
          ∑ g ∈ richPoints3D L 2,
            (lineMultiplicity L g : ℝ) * ((lineMultiplicity L g - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_distanceQuadruples_le P
    have hone_le : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog2_le_logN
    have h1 : (N : ℝ) ^ 3 ≤ (1 / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ) := by
      have : (N : ℝ) ^ 3 * 1 ≤ (N : ℝ) ^ 3 * (Real.log (N : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
      linarith [show (N : ℝ) ^ 3 * (Real.log (N : ℝ) / Real.log 2) =
        (1 / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ) by ring]
    have h2 : 4 * C * (J : ℝ) * (N : ℝ) ^ 3 ≤
        (4 * C / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hJ_div (by positivity : (0 : ℝ) ≤ 4 * C * (N : ℝ) ^ 3)
      linarith [show 4 * C * (N : ℝ) ^ 3 * (Real.log (N : ℝ) / Real.log 2) =
        (4 * C / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ) by ring]
    have hsum_eq : (1 / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ) +
        (4 * C / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ) =
        ((1 + 4 * C) / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ) := by ring
    linarith
  have hoff_ge : (N : ℝ) ^ 4 / 4 ≤ (P.offDiag.card : ℝ) ^ 2 := by
    have hnat : N ^ 2 ≤ 2 * P.offDiag.card := by
      rw [offDiag_card]
      change N ^ 2 ≤ 2 * (N * N - N)
      have hmul_sub : N * (N - 1) = N * N - N := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [← hmul_sub]
      have h2n : N ≤ 2 * (N - 1) := by omega
      calc N ^ 2 = N * N := sq N
        _ ≤ N * (2 * (N - 1)) := Nat.mul_le_mul_left N h2n
        _ = 2 * (N * (N - 1)) := by ring
    have hr : (N : ℝ) ^ 2 ≤ 2 * (P.offDiag.card : ℝ) := by exact_mod_cast hnat
    nlinarith [sq_nonneg ((N : ℝ) ^ 2), sq_nonneg (P.offDiag.card : ℝ)]
  have hcs := card_distinctDistances_mul_quadruples P
  set M := ((1 + 4 * C) / Real.log 2) * (N : ℝ) ^ 3 * Real.log (N : ℝ)
  have hM_pos : 0 < M := by positivity
  have hmul_le : (N : ℝ) ^ 4 / 4 ≤
      ((P.offDiag.image fun pq ↦ dist pq.1 pq.2).card : ℝ) * M := by
    calc (N : ℝ) ^ 4 / 4 ≤ (P.offDiag.card : ℝ) ^ 2 := hoff_ge
      _ ≤ ((P.offDiag.image fun pq ↦ dist pq.1 pq.2).card : ℝ) *
            ((distanceQuadruples P).card : ℝ) := hcs
      _ ≤ ((P.offDiag.image fun pq ↦ dist pq.1 pq.2).card : ℝ) * M :=
            mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg _)
  have hdiv := (div_le_iff₀ hM_pos).mpr hmul_le
  have heq : (N : ℝ) ^ 4 / 4 / M =
      (Real.log 2 / (4 * (1 + 4 * C))) * (N : ℝ) / Real.log (N : ℝ) := by
    dsimp only [M]
    have h14 : (1 + 4 * C) ≠ 0 := by positivity
    field_simp [hlog2_pos.ne', hlogN_pos.ne', hN_pos.ne', h14]
  linarith

end PaperLib.Configuration
