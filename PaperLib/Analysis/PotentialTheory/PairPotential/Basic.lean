module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pairwise Cluster Energies and Classical Radial Pair Potentials

This module develops foundational combinatorics, partition decompositions, isometric invariance,
and pointwise analytical bounds for finite-particle pairwise interaction energies on Euclidean
space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and the classical unit-normalized Lennard–Jones,
Morse, and Mie radial pair potentials:

1. **Pairwise cluster energy (`PotentialTheory.PairPotential.clusterEnergy`)**: half-sum over
   ordered distinct pairs in a finite configuration $X \subset \mathbb{R}^d$, evaluation on empty,
   singleton, and two-point clusters, off-diagonal double-sum identity, disjoint-union and
   finite-partition (`biUnion`) decompositions, invariance under arbitrary isometries and
   translations, ordered-index summation for injective enumerations
   `Fin m ↪ EuclideanSpace ℝ (Fin d)`, and quadratic $\binom{|X|}{2}$ lower and upper comparison
   bounds.
2. **Lennard–Jones $(12, 6)$ potential (`PotentialTheory.PairPotential.lennardJones`)**:
   equilibrium-normalized potential $V_{\mathrm{LJ}}(r) = (r^{12})^{-1} - 2(r^6)^{-1}$, real-power
   representation on $(0, \infty)$, exact values at $0, 1, 2$, even symmetry, global well lower
   bound $-1$, strict negativity on $[1, \infty)$ and nonpositivity on $[\sqrt{2}, \infty)$,
   antitonicity of $-V_{\mathrm{LJ}}$ on $[1, \infty)$, global $-2(r^6)^{-1}$ attractive tail
   bound, and short-range $\frac{1}{2}(r^{12})^{-1}$ repulsive core bound on $(0, 1/2]$.
3. **Normalized Morse potential (`PotentialTheory.PairPotential.morse`)**: exponential pair
   potential $V_{\mathrm{Morse}, a}(r) = e^{-2a(r - 1)} - 2 e^{-a(r - 1)}$, global well minimum
   $-1$ at $r = 1$, strict negativity on $[1, \infty)$ and nonpositivity on $[\sqrt{2}, \infty)$
   for $a > 0$, and soft-core origin attraction $V_{\mathrm{Morse}, a}(0) < 0$ for
   $0 < a < \ln 2$.
4. **Unit-normalized Mie $(p, q)$ potential (`PotentialTheory.PairPotential.mie`)**: generalized
   power-law pair potential
   $V_{\mathrm{Mie}, p, q}(r) = \frac{q}{p - q} r^{-p} - \frac{p}{p - q} r^{-q}$ for
   $0 < q < p$, specialization to `lennardJones` at $(p, q) = (12, 6)$, global well lower bound
   $-1$ on $(0, \infty)$ attained at $r = 1$, strict negativity on $[1, \infty)$, global
   $-\frac{p}{p - q} r^{-q}$ attractive tail bound, and short-range $\frac{q}{2(p - q)} r^{-p}$
   repulsive core bound on $(0, (q / (2p))^{1/(p - q)}]$.

## Main declarations

* `PotentialTheory.PairPotential.clusterEnergy`: pairwise interaction energy of a finite
  configuration in `EuclideanSpace ℝ (Fin d)`.
* `PotentialTheory.PairPotential.two_mul_clusterEnergy_eq_offDiag`,
  `PotentialTheory.PairPotential.clusterEnergy_disjoint_union`,
  `PotentialTheory.PairPotential.clusterEnergy_biUnion_fin`,
  `PotentialTheory.PairPotential.clusterEnergy_map_fin_eq_sum_Ioi`: off-diagonal, disjoint-union,
  finite-partition, and ordered-enumeration energy identities.
* `PotentialTheory.PairPotential.clusterEnergy_image_isometry`,
  `PotentialTheory.PairPotential.clusterEnergy_translate`,
  `PotentialTheory.PairPotential.mul_choose_two_le_clusterEnergy`,
  `PotentialTheory.PairPotential.clusterEnergy_le_mul_choose_two`: isometric/translational
  invariance and pairwise comparison bounds.
* `PotentialTheory.PairPotential.lennardJones`,
  `PotentialTheory.PairPotential.neg_one_le_lennardJones`,
  `PotentialTheory.PairPotential.antitoneOn_neg_lennardJones`,
  `PotentialTheory.PairPotential.half_inv_pow_twelve_le_lennardJones`: Lennard–Jones $(12, 6)$
  potential and analytical bounds.
* `PotentialTheory.PairPotential.morse`, `PotentialTheory.PairPotential.neg_one_le_morse`,
  `PotentialTheory.PairPotential.morse_zero_neg_of_lt_log_two`: normalized Morse potential and
  soft-core origin attraction.
* `PotentialTheory.PairPotential.mie`,
  `PotentialTheory.PairPotential.mie_twelve_six_eq_lennardJones`,
  `PotentialTheory.PairPotential.neg_one_le_mie`,
  `PotentialTheory.PairPotential.half_div_mul_rpow_le_mie`: unit-normalized Mie $(p, q)$ potential
  and short- and long-range bounds.
-/

@[expose] public section

open scoped BigOperators

namespace PotentialTheory.PairPotential

/-! ### 1. Pairwise cluster energy on finite subsets of Euclidean space -/

section ClusterEnergy

/-- Pairwise configurational energy
$E_V(X) = \frac{1}{2} \sum_{x \in X} \sum_{y \in X \setminus \{x\}} V(\|x - y\|)$ of a finite point
configuration `X` in $d$-dimensional Euclidean space interacting via radial potential `V`. -/
noncomputable def clusterEnergy {d : ℕ} (V : ℝ → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ X, ∑ y ∈ X.erase x, V (dist x y)

/-- Unfolding identity for `PotentialTheory.PairPotential.clusterEnergy`. -/
theorem clusterEnergy_def {d : ℕ} (V : ℝ → ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    clusterEnergy V X = (1 / 2 : ℝ) * ∑ x ∈ X, ∑ y ∈ X.erase x, V (dist x y) :=
  rfl

/-- The pairwise cluster energy of the empty configuration is zero. -/
@[simp, grind =]
theorem clusterEnergy_empty {d : ℕ} (V : ℝ → ℝ) :
    clusterEnergy V (∅ : Finset (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [clusterEnergy_def]

/-- The pairwise cluster energy of a singleton configuration is zero. -/
@[simp, grind =]
theorem clusterEnergy_singleton {d : ℕ} (V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    clusterEnergy V {x} = 0 := by
  simp [clusterEnergy_def]

/-- The pairwise cluster energy of a two-point configuration `{x, y}` with `x ≠ y` equals the pair
interaction `V (dist x y)`. -/
theorem clusterEnergy_pair {d : ℕ} {V : ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    clusterEnergy V {x, y} = V (dist x y) := by
  rw [clusterEnergy_def, Finset.sum_pair hxy]
  have hx : ({x, y} : Finset (EuclideanSpace ℝ (Fin d))).erase x = {y} := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hzx, h⟩ ↦ h.resolve_left hzx, fun h ↦ ⟨h ▸ hxy.symm, Or.inr h⟩⟩
  have hy : ({x, y} : Finset (EuclideanSpace ℝ (Fin d))).erase y = {x} := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hzy, h⟩ ↦ h.resolve_right hzy, fun h ↦ ⟨h ▸ hxy, Or.inl h⟩⟩
  rw [hx, hy, Finset.sum_singleton, Finset.sum_singleton, dist_comm y x]
  ring

/-- Twice the pairwise cluster energy equals the sum of `V (dist p.1 p.2)` over the off-diagonal
ordered pairs `X.offDiag`. -/
theorem two_mul_clusterEnergy_eq_offDiag {d : ℕ} (V : ℝ → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    2 * clusterEnergy V X = ∑ p ∈ X.offDiag, V (dist p.1 p.2) := by
  have hoff : X.offDiag = X.biUnion fun x ↦ (X.erase x).image fun y ↦ (x, y) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
      Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨a, ha, b, ⟨hab.symm, hb⟩, rfl, rfl⟩
    · rintro ⟨x, hx, y, ⟨hyx, hy⟩, rfl, rfl⟩
      exact ⟨hx, hy, hyx.symm⟩
  have hdisj : Set.PairwiseDisjoint (X : Set (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (X.erase x).image fun y ↦ (x, y)) := by
    intro x₁ _ x₂ _ hx₁₂
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_image, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl, _⟩
    rcases h₂ with ⟨_, _, hax₂, _⟩
    exact hx₁₂ hax₂.symm
  rw [hoff, Finset.sum_biUnion hdisj]
  have hsum : ∑ x ∈ X, ∑ p ∈ (X.erase x).image (fun y ↦ (x, y)), V (dist p.1 p.2) =
      ∑ x ∈ X, ∑ y ∈ X.erase x, V (dist x y) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact Finset.sum_image fun y₁ _ y₂ _ h ↦ (Prod.mk.inj h).2
  rw [hsum, clusterEnergy_def]
  ring

/-- Disjoint-union decomposition of `PotentialTheory.PairPotential.clusterEnergy` into
intra-cluster energies and cross-cluster pair interactions. -/
theorem clusterEnergy_disjoint_union {d : ℕ} {V : ℝ → ℝ}
    {X Y : Finset (EuclideanSpace ℝ (Fin d))} (hXY : Disjoint X Y) :
    clusterEnergy V (X ∪ Y) =
      clusterEnergy V X + clusterEnergy V Y + ∑ x ∈ X, ∑ y ∈ Y, V (dist x y) := by
  have h2 : 2 * clusterEnergy V (X ∪ Y) =
      2 * (clusterEnergy V X + clusterEnergy V Y + ∑ x ∈ X, ∑ y ∈ Y, V (dist x y)) := by
    rw [two_mul_clusterEnergy_eq_offDiag, Finset.offDiag_union hXY]
    have hd1 : Disjoint X.offDiag Y.offDiag := by
      rw [Finset.disjoint_left]
      intro p hpX hpY
      exact Finset.disjoint_left.mp hXY (Finset.mem_offDiag.mp hpX).1 (Finset.mem_offDiag.mp hpY).1
    have hd2 : Disjoint (X.offDiag ∪ Y.offDiag) (X ×ˢ Y) := by
      rw [Finset.disjoint_left]
      intro p hp hpXY
      rcases Finset.mem_union.mp hp with hpX | hpY
      · exact Finset.disjoint_left.mp hXY (Finset.mem_offDiag.mp hpX).2.1
          (Finset.mem_product.mp hpXY).2
      · exact Finset.disjoint_left.mp hXY (Finset.mem_product.mp hpXY).1
          (Finset.mem_offDiag.mp hpY).1
    have hd3 : Disjoint (X.offDiag ∪ Y.offDiag ∪ X ×ˢ Y) (Y ×ˢ X) := by
      rw [Finset.disjoint_left]
      intro p hp hpYX
      rcases Finset.mem_union.mp hp with hp1 | hpXY
      · rcases Finset.mem_union.mp hp1 with hpX | hpY
        · exact Finset.disjoint_left.mp hXY (Finset.mem_offDiag.mp hpX).1
            (Finset.mem_product.mp hpYX).1
        · exact Finset.disjoint_left.mp hXY (Finset.mem_product.mp hpYX).2
            (Finset.mem_offDiag.mp hpY).2.1
      · exact Finset.disjoint_left.mp hXY (Finset.mem_product.mp hpXY).1
          (Finset.mem_product.mp hpYX).1
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      ← two_mul_clusterEnergy_eq_offDiag, ← two_mul_clusterEnergy_eq_offDiag,
      Finset.sum_product, Finset.sum_product]
    have hcomm : (∑ y ∈ Y, ∑ x ∈ X, V (dist y x)) = ∑ x ∈ X, ∑ y ∈ Y, V (dist x y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [dist_comm]
    rw [hcomm]
    ring
  linarith

/-- Finite-partition decomposition of `PotentialTheory.PairPotential.clusterEnergy` across
pairwise disjoint cells indexed by `Fin D`. -/
theorem clusterEnergy_biUnion_fin {d D : ℕ} {V : ℝ → ℝ}
    {B : Fin D → Finset (EuclideanSpace ℝ (Fin d))}
    (hB : Set.PairwiseDisjoint (Set.univ : Set (Fin D)) B) :
    clusterEnergy V (Finset.univ.biUnion B) =
      (∑ k : Fin D, clusterEnergy V (B k)) +
        ∑ i : Fin D, ∑ j ∈ Finset.Ioi i, ∑ x ∈ B i, ∑ y ∈ B j, V (dist x y) := by
  induction D with
  | zero =>
    simp
  | succ D ih =>
    let B' : Fin D → Finset (EuclideanSpace ℝ (Fin d)) := fun i ↦ B i.castSucc
    have hB' : Set.PairwiseDisjoint (Set.univ : Set (Fin D)) B' := fun i _ j _ hij ↦
      hB (Set.mem_univ _) (Set.mem_univ _) (Fin.castSucc_injective D |>.ne hij)
    have huniv : (Finset.univ : Finset (Fin (D + 1))).biUnion B =
        (Finset.univ.biUnion B') ∪ B (Fin.last D) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, B']
      constructor
      · rintro ⟨k, hk⟩
        rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
        · exact Or.inl ⟨i, hk⟩
        · exact Or.inr hk
      · rintro (⟨i, hi⟩ | hlast)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last D, hlast⟩
    have hdisj : Disjoint (Finset.univ.biUnion B') (B (Fin.last D)) := by
      rw [Finset.disjoint_biUnion_left]
      intro i _
      exact hB (Set.mem_univ _) (Set.mem_univ _) (Fin.castSucc_lt_last i).ne
    rw [huniv, clusterEnergy_disjoint_union hdisj, ih hB', Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    have hlast_empty : Finset.Ioi (Fin.last D) = ∅ := by
      ext j
      simp [Fin.le_last]
    rw [hlast_empty, Finset.sum_empty, add_zero]
    have hcross : (∑ x ∈ Finset.univ.biUnion B', ∑ y ∈ B (Fin.last D), V (dist x y)) =
        ∑ i : Fin D, ∑ x ∈ B' i, ∑ y ∈ B (Fin.last D), V (dist x y) :=
      Finset.sum_biUnion (by simpa only [Finset.coe_univ] using hB')
    rw [hcross]
    have hIoi : ∀ i : Fin D,
        (∑ j ∈ Finset.Ioi i.castSucc, ∑ x ∈ B i.castSucc, ∑ y ∈ B j, V (dist x y)) =
          (∑ j ∈ Finset.Ioi i, ∑ x ∈ B' i, ∑ y ∈ B' j, V (dist x y)) +
            ∑ x ∈ B' i, ∑ y ∈ B (Fin.last D), V (dist x y) := by
      intro i
      have hset : Finset.Ioi i.castSucc =
          insert (Fin.last D) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext k
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · simp [(Fin.castSucc_lt_last j).ne, Fin.castSucc_lt_castSucc_iff]
        · simp [Fin.castSucc_lt_last]
      have hnotmem : Fin.last D ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro j _ hj
        exact (Fin.castSucc_lt_last j).ne hj
      rw [hset, Finset.sum_insert hnotmem, Finset.sum_map, add_comm]
      rfl
    simp_rw [hIoi, Finset.sum_add_distrib, B']
    ring

/-- Pairwise cluster energy is invariant under any isometry between Euclidean spaces. -/
theorem clusterEnergy_image_isometry {d₁ d₂ : ℕ} {V : ℝ → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d₁))}
    {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)} (hf : Isometry f) :
    clusterEnergy V (X.image f) = clusterEnergy V X := by
  have h2 : 2 * clusterEnergy V (X.image f) = 2 * clusterEnergy V X := by
    rw [two_mul_clusterEnergy_eq_offDiag, two_mul_clusterEnergy_eq_offDiag]
    have hoff : (X.image f).offDiag = X.offDiag.image (Prod.map f f) := by
      ext ⟨u, w⟩
      simp only [Finset.mem_offDiag, Finset.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab⟩
        exact ⟨a, b, ⟨ha, hb, fun h ↦ hab (congrArg f h)⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hf.injective.ne hab⟩
    rw [hoff, Finset.sum_image]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Prod.map_apply, hf.dist_eq]
    · intro p₁ _ p₂ _ hp
      exact Prod.ext (hf.injective (congrArg Prod.fst hp)) (hf.injective (congrArg Prod.snd hp))
  linarith

/-- Pairwise cluster energy is translation-invariant on $\mathbb{R}^d$. -/
theorem clusterEnergy_translate {d : ℕ} (V : ℝ → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    clusterEnergy V (X.image (· + v)) = clusterEnergy V X :=
  clusterEnergy_image_isometry (Isometry.of_dist_eq fun x y ↦ dist_add_right x y v)

/-- Ordered-index formula for `PotentialTheory.PairPotential.clusterEnergy` along an injective
enumeration `p : Fin m ↪ EuclideanSpace ℝ (Fin d)`. -/
theorem clusterEnergy_map_fin_eq_sum_Ioi {d m : ℕ} (V : ℝ → ℝ)
    (p : Fin m ↪ EuclideanSpace ℝ (Fin d)) :
    clusterEnergy V (Finset.univ.map p) =
      ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, V (dist (p i) (p j)) := by
  let B : Fin m → Finset (EuclideanSpace ℝ (Fin d)) := fun i ↦ {p i}
  have hmap : Finset.univ.map p = Finset.univ.biUnion B := by
    ext x
    simp [B, eq_comm]
  have hB : Set.PairwiseDisjoint (Set.univ : Set (Fin m)) B := by
    intro i _ j _ hij
    simp [B, p.injective.ne hij]
  rw [hmap, clusterEnergy_biUnion_fin hB]
  simp [B]

private lemma cast_offDiag_card {α : Type*} (X : Finset α) :
    (X.offDiag.card : ℝ) = (X.card : ℝ) * ((X.card : ℝ) - 1) := by
  rw [Finset.offDiag_card]
  rcases eq_or_ne X.card 0 with h0 | hpos
  · simp [h0]
  · have hle : X.card ≤ X.card * X.card := Nat.le_mul_self X.card
    rw [Nat.cast_sub hle, Nat.cast_mul]
    ring

/-- Pairwise lower-bound comparison: if `c ≤ V (dist x y)` for all distinct `x, y ∈ X`, then
`c * (|X| * (|X| - 1)) / 2 ≤ clusterEnergy V X`. -/
theorem mul_choose_two_le_clusterEnergy {d : ℕ} {V : ℝ → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hV : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c ≤ V (dist x y)) :
    c * ((X.card : ℝ) * ((X.card : ℝ) - 1)) / 2 ≤ clusterEnergy V X := by
  have hsum : (X.offDiag.card : ℝ) * c ≤ ∑ p ∈ X.offDiag, V (dist p.1 p.2) := by
    simpa only [nsmul_eq_mul] using Finset.card_nsmul_le_sum X.offDiag _ c fun p hp ↦ by
      rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      exact hV p.1 hp1 p.2 hp2 hne
  rw [← two_mul_clusterEnergy_eq_offDiag, cast_offDiag_card] at hsum
  linarith

/-- Pairwise upper-bound comparison: if `V (dist x y) ≤ c` for all distinct `x, y ∈ X`, then
`clusterEnergy V X ≤ c * (|X| * (|X| - 1)) / 2`. -/
theorem clusterEnergy_le_mul_choose_two {d : ℕ} {V : ℝ → ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hV : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → V (dist x y) ≤ c) :
    clusterEnergy V X ≤ c * ((X.card : ℝ) * ((X.card : ℝ) - 1)) / 2 := by
  have hsum : ∑ p ∈ X.offDiag, V (dist p.1 p.2) ≤ (X.offDiag.card : ℝ) * c := by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul X.offDiag _ c fun p hp ↦ by
      rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      exact hV p.1 hp1 p.2 hp2 hne
  rw [← two_mul_clusterEnergy_eq_offDiag, cast_offDiag_card] at hsum
  linarith

end ClusterEnergy

/-! ### 2. Unit-normalized Lennard–Jones $(12, 6)$ potential -/

section LennardJones

/-- Equilibrium-normalized Lennard–Jones $(12, 6)$ pair potential
$V_{\mathrm{LJ}}(r) = (r^{12})^{-1} - 2(r^6)^{-1}$, achieving its global minimum $-1$ at $r = 1$. -/
noncomputable def lennardJones (r : ℝ) : ℝ :=
  (r ^ 12)⁻¹ - 2 * (r ^ 6)⁻¹

/-- Unfolding identity for `PotentialTheory.PairPotential.lennardJones`. -/
theorem lennardJones_def (r : ℝ) : lennardJones r = (r ^ 12)⁻¹ - 2 * (r ^ 6)⁻¹ :=
  rfl

/-- On $(0, \infty)$, `PotentialTheory.PairPotential.lennardJones` coincides with the real-power
expression $r^{-12} - 2 r^{-6}$. -/
theorem lennardJones_eq_rpow {r : ℝ} (hr : 0 < r) :
    lennardJones r = r ^ (-12 : ℝ) - 2 * r ^ (-6 : ℝ) := by
  rw [lennardJones_def, show (-12 : ℝ) = -(12 : ℕ) by norm_num,
    show (-6 : ℝ) = -(6 : ℕ) by norm_num, Real.rpow_neg hr.le, Real.rpow_neg hr.le,
    Real.rpow_natCast, Real.rpow_natCast]

/-- Totalized value `lennardJones 0 = 0` under `0⁻¹ = 0`. -/
@[simp, grind =]
theorem lennardJones_zero : lennardJones 0 = 0 := by
  norm_num [lennardJones_def]

/-- Equilibrium well minimum `lennardJones 1 = -1`. -/
@[simp, grind =]
theorem lennardJones_one : lennardJones 1 = -1 := by
  norm_num [lennardJones_def]

/-- Exact evaluation `lennardJones 2 = -127 / 4096`. -/
theorem lennardJones_two : lennardJones 2 = -127 / 4096 := by
  norm_num [lennardJones_def]

/-- Evenness of `PotentialTheory.PairPotential.lennardJones`. -/
@[simp]
theorem lennardJones_neg (r : ℝ) : lennardJones (-r) = lennardJones r := by
  rw [lennardJones_def, lennardJones_def, Even.neg_pow (by decide : Even 12),
    Even.neg_pow (by decide : Even 6)]

/-- Global lower bound `-1 ≤ lennardJones r` via completion of the square
`((r ^ 6)⁻¹ - 1) ^ 2 ≥ 0`. -/
theorem neg_one_le_lennardJones (r : ℝ) : -1 ≤ lennardJones r := by
  have hsq : 0 ≤ ((r ^ 6)⁻¹ - 1) ^ 2 := sq_nonneg _
  have hid : lennardJones r + 1 = ((r ^ 6)⁻¹ - 1) ^ 2 := by
    rw [lennardJones_def, show r ^ 12 = (r ^ 6) ^ 2 by ring, ← inv_pow]
    ring
  linarith

/-- Negated global bound `-lennardJones r ≤ 1`. -/
theorem neg_lennardJones_le_one (r : ℝ) : -lennardJones r ≤ 1 := by
  linarith [neg_one_le_lennardJones r]

/-- The Lennard–Jones $(12, 6)$ potential is strictly negative on $[1, \infty)$. -/
theorem lennardJones_neg_of_ge_one {r : ℝ} (hr : 1 ≤ r) : lennardJones r < 0 := by
  have hr6_ge : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ hr
  have hr6_pos : (0 : ℝ) < r ^ 6 := by positivity
  have hinv_pos : 0 < (r ^ 6)⁻¹ := inv_pos.mpr hr6_pos
  have hinv_le : (r ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr6_ge
  have hid : lennardJones r = (r ^ 6)⁻¹ * ((r ^ 6)⁻¹ - 2) := by
    rw [lennardJones_def, show r ^ 12 = (r ^ 6) ^ 2 by ring, ← inv_pow]
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg hinv_pos (by linarith)

/-- The Lennard–Jones $(12, 6)$ potential is nonpositive for $r \ge \sqrt{2}$. -/
theorem lennardJones_nonpos_of_ge_sqrt_two {r : ℝ} (hr : Real.sqrt 2 ≤ r) :
    lennardJones r ≤ 0 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    norm_num
  exact (lennardJones_neg_of_ge_one (h1.trans hr)).le

/-- The negated Lennard–Jones potential `-lennardJones` is antitone on $[1, \infty)$. -/
theorem antitoneOn_neg_lennardJones : AntitoneOn (fun r ↦ -lennardJones r) (Set.Ici 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  simp only [Set.mem_Ici] at hr₁ hr₂
  dsimp only
  have hr₁_pow : (1 : ℝ) ≤ r₁ ^ 6 := one_le_pow₀ hr₁
  have hr₁₂_pow : r₁ ^ 6 ≤ r₂ ^ 6 := pow_le_pow_left₀ (by linarith) hr₁₂ 6
  have hu₂_pos : 0 < (r₂ ^ 6)⁻¹ := inv_pos.mpr (by linarith)
  have hu₂₁ : (r₂ ^ 6)⁻¹ ≤ (r₁ ^ 6)⁻¹ := inv_anti₀ (by linarith) hr₁₂_pow
  have hu₁_le : (r₁ ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr₁_pow
  have hid : ∀ x : ℝ, -lennardJones x = 1 - (1 - (x ^ 6)⁻¹) ^ 2 := fun x ↦ by
    rw [lennardJones_def, show x ^ 12 = (x ^ 6) ^ 2 by ring, ← inv_pow]
    ring
  rw [hid r₂, hid r₁]
  have hsq : (1 - (r₁ ^ 6)⁻¹) ^ 2 ≤ (1 - (r₂ ^ 6)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-- Global attractive-tail lower bound `-2 * (r ^ 6)⁻¹ ≤ lennardJones r`. -/
theorem neg_two_mul_inv_pow_le_lennardJones (r : ℝ) : -2 * (r ^ 6)⁻¹ ≤ lennardJones r := by
  rw [lennardJones_def]
  have h12 : 0 ≤ (r ^ 12)⁻¹ := by
    rw [show r ^ 12 = (r ^ 6) ^ 2 by ring]
    positivity
  linarith

/-- Short-range repulsive core bound `(1 / 2) * (r ^ 12)⁻¹ ≤ lennardJones r` for `0 < r ≤ 1 / 2`. -/
theorem half_inv_pow_twelve_le_lennardJones {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    (1 / 2 : ℝ) * (r ^ 12)⁻¹ ≤ lennardJones r := by
  have hr6 : r ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ hr0.le hr 6
  have hr12_pos : 0 < (r ^ 12)⁻¹ := inv_pos.mpr (pow_pos hr0 12)
  have hid : lennardJones r - (1 / 2 : ℝ) * (r ^ 12)⁻¹ =
      (r ^ 12)⁻¹ * (1 / 2 - 2 * r ^ 6) := by
    have hne : r ^ 6 ≠ 0 := pow_ne_zero 6 hr0.ne'
    rw [lennardJones_def, show r ^ 12 = r ^ 6 * r ^ 6 by ring, mul_inv]
    field_simp
    ring
  have hhalf : (0 : ℝ) ≤ 1 / 2 - 2 * r ^ 6 := by norm_num at hr6; linarith
  have hprod : 0 ≤ (r ^ 12)⁻¹ * (1 / 2 - 2 * r ^ 6) := mul_nonneg hr12_pos.le hhalf
  linarith

end LennardJones

/-! ### 3. Equilibrium-normalized Morse potential -/

section Morse

/-- Equilibrium-normalized Morse pair potential
$V_{\mathrm{Morse}, a}(r) = e^{-2a(r - 1)} - 2 e^{-a(r - 1)}$ with stiffness parameter `a`. -/
noncomputable def morse (a r : ℝ) : ℝ :=
  Real.exp (-2 * a * (r - 1)) - 2 * Real.exp (-a * (r - 1))

/-- Unfolding identity for `PotentialTheory.PairPotential.morse`. -/
theorem morse_def (a r : ℝ) :
    morse a r = Real.exp (-2 * a * (r - 1)) - 2 * Real.exp (-a * (r - 1)) :=
  rfl

/-- Equilibrium well minimum `morse a 1 = -1`. -/
@[simp, grind =]
theorem morse_one (a : ℝ) : morse a 1 = -1 := by
  rw [morse_def, sub_self, mul_zero, mul_zero, Real.exp_zero]
  norm_num

/-- Global lower bound `-1 ≤ morse a r` via completion of the square
`(exp (-a * (r - 1)) - 1) ^ 2 ≥ 0`. -/
theorem neg_one_le_morse (a r : ℝ) : -1 ≤ morse a r := by
  have hsq : 0 ≤ (Real.exp (-a * (r - 1)) - 1) ^ 2 := sq_nonneg _
  have hid : morse a r + 1 = (Real.exp (-a * (r - 1)) - 1) ^ 2 := by
    rw [morse_def, show -2 * a * (r - 1) = -a * (r - 1) + -a * (r - 1) by ring, Real.exp_add]
    ring
  linarith

/-- For positive stiffness `0 < a`, `morse a r` is strictly negative on $[1, \infty)$. -/
theorem morse_neg_of_ge_one {a r : ℝ} (ha : 0 < a) (hr : 1 ≤ r) : morse a r < 0 := by
  have hexp_pos : 0 < Real.exp (-a * (r - 1)) := Real.exp_pos _
  have hexp_le : Real.exp (-a * (r - 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hid : morse a r = Real.exp (-a * (r - 1)) * (Real.exp (-a * (r - 1)) - 2) := by
    rw [morse_def, show -2 * a * (r - 1) = -a * (r - 1) + -a * (r - 1) by ring, Real.exp_add]
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg hexp_pos (by linarith)

/-- For positive stiffness `0 < a`, `morse a r` is nonpositive for $r \ge \sqrt{2}$. -/
theorem morse_nonpos_of_ge_sqrt_two {a r : ℝ} (ha : 0 < a) (hr : Real.sqrt 2 ≤ r) :
    morse a r ≤ 0 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    norm_num
  exact (morse_neg_of_ge_one ha (h1.trans hr)).le

/-- Soft-core origin attraction: for `0 < a < log 2`, `morse a 0 < 0`. -/
theorem morse_zero_neg_of_lt_log_two {a : ℝ} (ha0 : 0 < a) (ha : a < Real.log 2) :
    morse a 0 < 0 := by
  have hexp_gt_one : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha0
  have hexp_lt_two : Real.exp a < 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ha
  have hid : morse a 0 = Real.exp a * (Real.exp a - 2) := by
    rw [morse_def, show -2 * a * (0 - 1) = a + a by ring, show -a * (0 - 1) = a by ring,
      Real.exp_add]
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (zero_lt_one.trans hexp_gt_one) (by linarith)

end Morse

/-! ### 4. Unit-normalized Mie $(p, q)$ potential -/

section Mie

/-- Unit-normalized Mie $(p, q)$ pair potential
$V_{\mathrm{Mie}, p, q}(r) = \frac{q}{p - q} r^{-p} - \frac{p}{p - q} r^{-q}$. -/
noncomputable def mie (p q r : ℝ) : ℝ :=
  (q / (p - q)) * r ^ (-p) - (p / (p - q)) * r ^ (-q)

/-- Unfolding identity for `PotentialTheory.PairPotential.mie`. -/
theorem mie_def (p q r : ℝ) :
    mie p q r = (q / (p - q)) * r ^ (-p) - (p / (p - q)) * r ^ (-q) :=
  rfl

/-- Equilibrium well minimum `mie p q 1 = -1` for `q < p`. -/
theorem mie_one {p q : ℝ} (hpq : q < p) : mie p q 1 = -1 := by
  have hsub : p - q ≠ 0 := (sub_pos.mpr hpq).ne'
  rw [mie_def, Real.one_rpow, Real.one_rpow]
  field_simp
  ring

/-- At exponents `(p, q) = (12, 6)`, `mie 12 6 r` agrees with `lennardJones r` for `0 < r`. -/
theorem mie_twelve_six_eq_lennardJones {r : ℝ} (hr : 0 < r) :
    mie 12 6 r = lennardJones r := by
  rw [mie_def, lennardJones_eq_rpow hr]
  ring

/-- For `0 < q < p`, `mie p q r` is strictly negative on $[1, \infty)$. -/
theorem mie_neg_of_ge_one {p q r : ℝ} (hq : 0 < q) (hpq : q < p) (hr : 1 ≤ r) :
    mie p q r < 0 := by
  have hsub : 0 < p - q := sub_pos.mpr hpq
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hrpow_le : r ^ (-p) ≤ r ^ (-q) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hrpow_pos : 0 < r ^ (-q) := Real.rpow_pos_of_pos hr_pos (-q)
  have hq_div_pos : 0 < q / (p - q) := div_pos hq hsub
  have hcoeff_lt : q / (p - q) < p / (p - q) := div_lt_div_of_pos_right hpq hsub
  have h1 : (q / (p - q)) * r ^ (-p) ≤ (q / (p - q)) * r ^ (-q) :=
    mul_le_mul_of_nonneg_left hrpow_le hq_div_pos.le
  have h2 : (q / (p - q)) * r ^ (-q) < (p / (p - q)) * r ^ (-q) :=
    mul_lt_mul_of_pos_right hcoeff_lt hrpow_pos
  rw [mie_def]
  linarith

/-- For `0 < q < p`, `mie p q r` is nonpositive for $r \ge \sqrt{2}$. -/
theorem mie_nonpos_of_ge_sqrt_two {p q r : ℝ} (hq : 0 < q) (hpq : q < p)
    (hr : Real.sqrt 2 ≤ r) : mie p q r ≤ 0 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    norm_num
  exact (mie_neg_of_ge_one hq hpq (h1.trans hr)).le

/-- Global well lower bound `-1 ≤ mie p q r` for `0 < q < p` and `0 < r`. -/
theorem neg_one_le_mie {p q r : ℝ} (hq : 0 < q) (hpq : q < p) (hr : 0 < r) :
    -1 ≤ mie p q r := by
  have hp : 0 < p := hq.trans hpq
  have hsub : 0 < p - q := sub_pos.mpr hpq
  let s : ℝ := -Real.log r
  have he1 : 1 + (p - q) * s ≤ Real.exp ((p - q) * s) := by
    simpa only [add_comm] using Real.add_one_le_exp ((p - q) * s)
  have he2 : 1 + (-q * s) ≤ Real.exp (-q * s) := by
    simpa only [add_comm] using Real.add_one_le_exp (-q * s)
  have hcomb : 1 ≤ (q / p) * Real.exp ((p - q) * s) + ((p - q) / p) * Real.exp (-q * s) := by
    have hq_p : 0 ≤ q / p := div_nonneg hq.le hp.le
    have hsub_p : 0 ≤ (p - q) / p := div_nonneg hsub.le hp.le
    have hlin : (q / p) * (1 + (p - q) * s) + ((p - q) / p) * (1 + (-q * s)) = 1 := by
      field_simp [hp.ne']
      ring
    linarith [mul_le_mul_of_nonneg_left he1 hq_p, mul_le_mul_of_nonneg_left he2 hsub_p]
  have hexp_qs_pos : 0 < Real.exp (q * s) := Real.exp_pos _
  have hmul : Real.exp (q * s) ≤ (q / p) * Real.exp (p * s) + (p - q) / p := by
    have hstep := mul_le_mul_of_nonneg_left hcomb hexp_qs_pos.le
    have hid1 : Real.exp (q * s) * Real.exp ((p - q) * s) = Real.exp (p * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hid2 : Real.exp (q * s) * Real.exp (-q * s) = 1 := by
      rw [← Real.exp_add, show q * s + -q * s = 0 by ring, Real.exp_zero]
    calc
      Real.exp (q * s) = Real.exp (q * s) * 1 := (mul_one _).symm
      _ ≤ Real.exp (q * s) *
            ((q / p) * Real.exp ((p - q) * s) + ((p - q) / p) * Real.exp (-q * s)) := hstep
      _ = (q / p) * (Real.exp (q * s) * Real.exp ((p - q) * s)) +
            ((p - q) / p) * (Real.exp (q * s) * Real.exp (-q * s)) := by ring
      _ = (q / p) * Real.exp (p * s) + (p - q) / p := by rw [hid1, hid2, mul_one]
  have hrp : r ^ (-p) = Real.exp (p * s) := by
    rw [Real.rpow_def_of_pos hr]
    congr 1
    dsimp only [s]
    ring
  have hrq : r ^ (-q) = Real.exp (q * s) := by
    rw [Real.rpow_def_of_pos hr]
    congr 1
    dsimp only [s]
    ring
  have hscale : 0 < p / (p - q) := div_pos hp hsub
  have hfinal := mul_le_mul_of_nonneg_left hmul hscale.le
  rw [← hrp, ← hrq] at hfinal
  have hid_rhs : (p / (p - q)) * ((q / p) * r ^ (-p) + (p - q) / p) =
      (q / (p - q)) * r ^ (-p) + 1 := by
    field_simp [hp.ne', hsub.ne']
  rw [hid_rhs] at hfinal
  rw [mie_def]
  linarith

/-- Global attractive-tail lower bound `-(p / (p - q)) * r ^ (-q) ≤ mie p q r` for `0 < q < p`
and `0 < r`. -/
theorem neg_div_mul_rpow_le_mie {p q r : ℝ} (hq : 0 < q) (hpq : q < p) (hr : 0 < r) :
    -(p / (p - q)) * r ^ (-q) ≤ mie p q r := by
  have hpos : 0 < (q / (p - q)) * r ^ (-p) :=
    mul_pos (div_pos hq (sub_pos.mpr hpq)) (Real.rpow_pos_of_pos hr (-p))
  rw [mie_def]
  linarith

/-- Short-range repulsive core bound `(q / (2 * (p - q))) * r ^ (-p) ≤ mie p q r` for
`0 < q < p` and `0 < r ≤ (q / (2 * p)) ^ (1 / (p - q))`. -/
theorem half_div_mul_rpow_le_mie {p q r : ℝ} (hq : 0 < q) (hpq : q < p) (hr0 : 0 < r)
    (hr : r ≤ (q / (2 * p)) ^ (1 / (p - q))) :
    (q / (2 * (p - q))) * r ^ (-p) ≤ mie p q r := by
  have hp : 0 < p := hq.trans hpq
  have hsub : 0 < p - q := sub_pos.mpr hpq
  have hq2p : 0 < q / (2 * p) := by positivity
  have hpow : r ^ (p - q) ≤ q / (2 * p) := by
    calc
      r ^ (p - q) ≤ ((q / (2 * p)) ^ (1 / (p - q))) ^ (p - q) :=
        Real.rpow_le_rpow hr0.le hr hsub.le
      _ = (q / (2 * p)) ^ ((1 / (p - q)) * (p - q)) :=
        (Real.rpow_mul hq2p.le _ _).symm
      _ = q / (2 * p) := by
        rw [one_div_mul_cancel hsub.ne', Real.rpow_one]
  have hrq_eq : r ^ (-q) = r ^ (-p) * r ^ (p - q) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have hcoeff_pos : 0 ≤ (p / (p - q)) * r ^ (-p) :=
    mul_nonneg (div_nonneg hp.le hsub.le) (Real.rpow_pos_of_pos hr0 (-p)).le
  have hterm : (p / (p - q)) * r ^ (-q) ≤ (q / (2 * (p - q))) * r ^ (-p) := by
    calc
      (p / (p - q)) * r ^ (-q) = ((p / (p - q)) * r ^ (-p)) * r ^ (p - q) := by
        rw [hrq_eq]
        ring
      _ ≤ ((p / (p - q)) * r ^ (-p)) * (q / (2 * p)) :=
        mul_le_mul_of_nonneg_left hpow hcoeff_pos
      _ = (q / (2 * (p - q))) * r ^ (-p) := by
        field_simp [hp.ne', hsub.ne']
  have hdiff : (q / (p - q)) * r ^ (-p) - (q / (2 * (p - q))) * r ^ (-p) =
      (q / (2 * (p - q))) * r ^ (-p) := by
    field_simp [hsub.ne']
    ring
  rw [mie_def]
  linarith

end Mie

end PotentialTheory.PairPotential
