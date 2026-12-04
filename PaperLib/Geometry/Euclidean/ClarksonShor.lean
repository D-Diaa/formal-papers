module

public import PaperLib.Geometry.Euclidean.DelaunayUpperBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Clarkson–Shor Bounded-Order Delaunay Complexity Bound

This module develops the theory of at-most-$K$-order Delaunay simplices and circum-simplices of
a finite Euclidean point set $A \subset \mathbb{R}^d$, establishes their $K = 0$ equivalence with
the Euclidean Delaunay nerve `EuclideanSpace.delaunayNerve`, proves the Clarkson–Shor asymptotic
upper bound
$$|\mathrm{Del}_{\le K}(A)| \le
  C_d \, |A|^{\lceil d / 2 \rceil} (K + 1)^{\lfloor d / 2 \rfloor + 1}$$
for point sets in spherical general position via probabilistic double counting over random
subsamples from `EuclideanSpace.delaunayNerve_card_upper_bound` under standard Lean axioms,
and provides unmarked base cases ($d = 0$, $d = 1$, and unconditional cardinality bounds) together
with cocircular exponential-blowup sharpness witnesses ($d \ge 2$) under standard Lean axioms.

## Main declarations

* `EuclideanSpace.IsAtMostOrderDelaunaySimplex`,
  `EuclideanSpace.isAtMostOrderDelaunaySimplex_def`,
  `EuclideanSpace.isAtMostOrderDelaunaySimplex_iff`,
  `EuclideanSpace.IsAtMostOrderDelaunaySimplex.mono`,
  `EuclideanSpace.IsAtMostOrderDelaunaySimplex.cospherical`,
  `EuclideanSpace.IsAtMostOrderDelaunaySimplex.card_le_add_one`:
  at-most-$K$-order Delaunay simplex predicate, order monotonicity, cosphericality, and face
  size bound under `EuclideanSpace.InSphericalGeneralPosition`.
* `EuclideanSpace.boundedOrderDelaunaySimplices`,
  `EuclideanSpace.boundedOrderDelaunaySimplices_def`,
  `EuclideanSpace.mem_boundedOrderDelaunaySimplices_iff`,
  `EuclideanSpace.boundedOrderDelaunaySimplices_mono`,
  `EuclideanSpace.boundedOrderCircumSimplices`,
  `EuclideanSpace.boundedOrderCircumSimplices_def`,
  `EuclideanSpace.mem_boundedOrderCircumSimplices_iff`,
  `EuclideanSpace.boundedOrderCircumSimplices_subset`,
  `EuclideanSpace.boundedOrderCircumSimplices_mono`:
  finite collections of at-most-$K$-order Delaunay simplices and full-dimensional
  $(d + 1)$-vertex circum-simplices.
* `EuclideanSpace.isAtMostOrderDelaunaySimplex_zero_iff`,
  `EuclideanSpace.mem_boundedOrderDelaunaySimplices_zero_iff`,
  `EuclideanSpace.card_boundedOrderDelaunaySimplices_zero_eq`:
  exact identification at $K = 0$ with `EuclideanSpace.delaunayNerve A`.
* `EuclideanSpace.card_boundedOrderDelaunaySimplices_le`,
  `EuclideanSpace.card_boundedOrderDelaunaySimplices_le_ceil`,
  `EuclideanSpace.card_boundedOrderDelaunaySimplices_le_of_pos`,
  `EuclideanSpace.card_boundedOrderCircumSimplices_le`,
  `EuclideanSpace.card_boundedOrderCircumSimplices_le_ceil`,
  `EuclideanSpace.card_boundedOrderCircumSimplices_le_of_pos`:
  Clarkson–Shor upper bounds for point sets in spherical general position proved under standard Lean
  axioms.
* `EuclideanSpace.card_boundedOrderDelaunaySimplices_le_two_pow_sub_one`,
  `EuclideanSpace.card_boundedOrderDelaunaySimplices_le_two_pow`,
  `EuclideanSpace.card_boundedOrderCircumSimplices_le_choose`,
  `EuclideanSpace.card_boundedOrderDelaunaySimplices_dim_zero`,
  `EuclideanSpace.card_boundedOrderCircumSimplices_dim_one`,
  `EuclideanSpace.card_boundedOrderDelaunaySimplices_dim_one`:
  unmarked base cases and unconditional bounds proved under standard Lean axioms.
* `EuclideanSpace.card_boundedOrderDelaunaySimplices_cocircularPoints_zero`,
  `EuclideanSpace.card_boundedOrderDelaunaySimplices_cocircularPoints_ge`,
  `EuclideanSpace.not_polynomial_bound_boundedOrderDelaunaySimplices`:
  unmarked cocircular sharpness witnesses for $d \ge 2$ proved under standard Lean axioms.
-/

public section

namespace EuclideanSpace

/-! ### 1. Bounded-Order Delaunay Simplices and Basic Properties -/

section Definitions

variable {d : ℕ}

/-- A nonempty subset $T \subseteq A$ of a finite point set $A \subset \mathbb{R}^d$ is an
**at-most-$K$-order Delaunay simplex** if there exist a circumcenter $c \in \mathbb{R}^d$ and
radius $r \in \mathbb{R}$ equidistant from every point of $T$ whose open ball $B(c, r)$ contains
at most $K$ sites of $A$. -/
@[expose] def IsAtMostOrderDelaunaySimplex (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  T.Nonempty ∧ T ⊆ A ∧
    ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      (∀ a ∈ T, dist c a = r) ∧
      ((A : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball c r).ncard ≤ K

/-- Definitional unfolding of `EuclideanSpace.IsAtMostOrderDelaunaySimplex`. -/
theorem isAtMostOrderDelaunaySimplex_def (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) :
    IsAtMostOrderDelaunaySimplex A K T =
      (T.Nonempty ∧ T ⊆ A ∧
        ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          (∀ a ∈ T, dist c a = r) ∧
          ((A : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball c r).ncard ≤ K) :=
  rfl

/-- Characterization of `EuclideanSpace.IsAtMostOrderDelaunaySimplex`. -/
@[simp, grind =]
theorem isAtMostOrderDelaunaySimplex_iff {A : Finset (EuclideanSpace ℝ (Fin d))} {K : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} :
    IsAtMostOrderDelaunaySimplex A K T ↔
      T.Nonempty ∧ T ⊆ A ∧
        ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          (∀ a ∈ T, dist c a = r) ∧
          ((A : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball c r).ncard ≤ K :=
  Iff.rfl

/-- The finite collection of all at-most-$K$-order Delaunay simplices of $A \subset \mathbb{R}^d$.
-/
@[expose] noncomputable def boundedOrderDelaunaySimplices
    (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact A.powerset.filter fun T ↦ IsAtMostOrderDelaunaySimplex A K T

/-- Definitional unfolding of `EuclideanSpace.boundedOrderDelaunaySimplices`. -/
theorem boundedOrderDelaunaySimplices_def (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    boundedOrderDelaunaySimplices A K = by
      classical
      exact A.powerset.filter fun T ↦ IsAtMostOrderDelaunaySimplex A K T :=
  rfl

/-- Membership characterization for `EuclideanSpace.boundedOrderDelaunaySimplices`. -/
@[simp, grind =]
theorem mem_boundedOrderDelaunaySimplices_iff {A : Finset (EuclideanSpace ℝ (Fin d))} {K : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} :
    T ∈ boundedOrderDelaunaySimplices A K ↔ IsAtMostOrderDelaunaySimplex A K T := by
  classical
  simp only [boundedOrderDelaunaySimplices, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.2.1, h⟩⟩

/-- The finite collection of full-dimensional ($(d + 1)$-vertex) at-most-$K$-order Delaunay
circum-simplices of $A \subset \mathbb{R}^d$. -/
@[expose] noncomputable def boundedOrderCircumSimplices
    (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact (boundedOrderDelaunaySimplices A K).filter fun T ↦ T.card = d + 1

/-- Definitional unfolding of `EuclideanSpace.boundedOrderCircumSimplices`. -/
theorem boundedOrderCircumSimplices_def (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    boundedOrderCircumSimplices A K = by
      classical
      exact (boundedOrderDelaunaySimplices A K).filter fun T ↦ T.card = d + 1 :=
  rfl

/-- Membership characterization for `EuclideanSpace.boundedOrderCircumSimplices`. -/
@[simp, grind =]
theorem mem_boundedOrderCircumSimplices_iff {A : Finset (EuclideanSpace ℝ (Fin d))} {K : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} :
    T ∈ boundedOrderCircumSimplices A K ↔
      IsAtMostOrderDelaunaySimplex A K T ∧ T.card = d + 1 := by
  classical
  simp only [boundedOrderCircumSimplices, Finset.mem_filter,
    mem_boundedOrderDelaunaySimplices_iff]

/-- Every at-most-$K$-order circum-simplex is an at-most-$K$-order Delaunay simplex. -/
theorem boundedOrderCircumSimplices_subset (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    boundedOrderCircumSimplices A K ⊆ boundedOrderDelaunaySimplices A K := by
  intro T hT
  exact mem_boundedOrderDelaunaySimplices_iff.mpr (mem_boundedOrderCircumSimplices_iff.mp hT).1

/-- Order monotonicity of `EuclideanSpace.IsAtMostOrderDelaunaySimplex`. -/
theorem IsAtMostOrderDelaunaySimplex.mono {A : Finset (EuclideanSpace ℝ (Fin d))}
    {K₁ K₂ : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))} (hK : K₁ ≤ K₂)
    (h : IsAtMostOrderDelaunaySimplex A K₁ T) :
    IsAtMostOrderDelaunaySimplex A K₂ T := by
  obtain ⟨hTne, hTA, c, r, hdist, hball⟩ := isAtMostOrderDelaunaySimplex_iff.mp h
  exact isAtMostOrderDelaunaySimplex_iff.mpr ⟨hTne, hTA, c, r, hdist, hball.trans hK⟩

/-- Order monotonicity of `EuclideanSpace.boundedOrderDelaunaySimplices`. -/
theorem boundedOrderDelaunaySimplices_mono (A : Finset (EuclideanSpace ℝ (Fin d)))
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    boundedOrderDelaunaySimplices A K₁ ⊆ boundedOrderDelaunaySimplices A K₂ := by
  intro T hT
  rw [mem_boundedOrderDelaunaySimplices_iff] at hT ⊢
  exact hT.mono hK

/-- Order monotonicity of `EuclideanSpace.boundedOrderCircumSimplices`. -/
theorem boundedOrderCircumSimplices_mono (A : Finset (EuclideanSpace ℝ (Fin d)))
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    boundedOrderCircumSimplices A K₁ ⊆ boundedOrderCircumSimplices A K₂ := by
  intro T hT
  rw [mem_boundedOrderCircumSimplices_iff] at hT ⊢
  exact ⟨hT.1.mono hK, hT.2⟩

/-- Every at-most-$K$-order Delaunay simplex is cospherical in $\mathbb{R}^d$. -/
theorem IsAtMostOrderDelaunaySimplex.cospherical {A : Finset (EuclideanSpace ℝ (Fin d))}
    {K : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))}
    (h : IsAtMostOrderDelaunaySimplex A K T) :
    EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨_, _, c, r, hdist, _⟩ := isAtMostOrderDelaunaySimplex_iff.mp h
  rw [EuclideanGeometry.cospherical_def]
  refine ⟨c, r, fun p hp ↦ ?_⟩
  simpa only [dist_comm] using hdist p hp

/-- Under `EuclideanSpace.InSphericalGeneralPosition`, every at-most-$K$-order Delaunay simplex
has at most $d + 1$ vertices. -/
theorem IsAtMostOrderDelaunaySimplex.card_le_add_one {A : Finset (EuclideanSpace ℝ (Fin d))}
    {K : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))))
    (h : IsAtMostOrderDelaunaySimplex A K T) :
    T.card ≤ d + 1 := by
  have hTA : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (A : Set (EuclideanSpace ℝ (Fin d))) :=
    Finset.coe_subset.mpr (isAtMostOrderDelaunaySimplex_iff.mp h).2.1
  exact (inSphericalGeneralPosition_iff.mp hA) T hTA h.cospherical

/-- At order $K = 0$, `EuclideanSpace.IsAtMostOrderDelaunaySimplex` coincides with admitting an
empty open circum-ball disjoint from $A$. -/
theorem isAtMostOrderDelaunaySimplex_zero_iff {A : Finset (EuclideanSpace ℝ (Fin d))}
    {T : Finset (EuclideanSpace ℝ (Fin d))} :
    IsAtMostOrderDelaunaySimplex A 0 T ↔
      T.Nonempty ∧ T ⊆ A ∧
        ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          (∀ a ∈ T, dist c a = r) ∧
          Disjoint (A : Set (EuclideanSpace ℝ (Fin d))) (Metric.ball c r) := by
  rw [isAtMostOrderDelaunaySimplex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine exists₂_congr fun c r ↦ and_congr_right fun _ ↦ ?_
  have hfin : ((A : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball c r).Finite :=
    A.finite_toSet.inter_of_left _
  rw [Nat.le_zero, Set.ncard_eq_zero hfin, ← Set.disjoint_iff_inter_eq_empty]

/-- At order $K = 0$, `EuclideanSpace.boundedOrderDelaunaySimplices A 0` is the image of
`(EuclideanSpace.delaunayNerve A).faces` in $\mathbb{R}^d$. -/
theorem mem_boundedOrderDelaunaySimplices_zero_iff {A : Finset (EuclideanSpace ℝ (Fin d))}
    {T : Finset (EuclideanSpace ℝ (Fin d))} :
    T ∈ boundedOrderDelaunaySimplices A 0 ↔
      ∃ σ ∈ delaunayNerve A, σ.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
  rw [mem_boundedOrderDelaunaySimplices_iff, isAtMostOrderDelaunaySimplex_zero_iff]
  constructor
  · rintro ⟨hTne, hTA, c, r, hdist, hdisj⟩
    refine ⟨T.attach.map ⟨fun x ↦ ⟨x.1, hTA x.2⟩, fun x y hxy ↦
      Subtype.ext (Subtype.mk.inj hxy)⟩, ?_, ?_⟩
    · rw [mem_delaunayNerve_iff_exists_disjoint_ball]
      refine ⟨hTne.attach.map, c, r, fun a ha ↦ ?_, hdisj⟩
      rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩
      exact hdist x.1 x.2
    · ext x
      simp only [Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
      exact ⟨fun ⟨y, ⟨z, hzy⟩, hyx⟩ ↦ hyx ▸ (congrArg Subtype.val hzy ▸ z.2),
        fun hx ↦ ⟨⟨x, hTA hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hσne, c, r, hdist, hdisj⟩ := mem_delaunayNerve_iff_exists_disjoint_ball.mp hσ
    refine ⟨hσne.map, ?_, c, r, fun a ha ↦ ?_, hdisj⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    · rcases Finset.mem_map.mp ha with ⟨y, hy, rfl⟩
      exact hdist y hy

/-- At order $K = 0$, the cardinality of `EuclideanSpace.boundedOrderDelaunaySimplices A 0`
equals `(EuclideanSpace.delaunayNerve A).faces.ncard`. -/
theorem card_boundedOrderDelaunaySimplices_zero_eq
    (A : Finset (EuclideanSpace ℝ (Fin d))) :
    (boundedOrderDelaunaySimplices A 0).card = (delaunayNerve A).faces.ncard := by
  let emb : Finset A ↪ Finset (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun σ ↦ σ.map ⟨Subtype.val, Subtype.val_injective⟩,
      Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩⟩
  have himg : (boundedOrderDelaunaySimplices A 0 : Set (Finset (EuclideanSpace ℝ (Fin d)))) =
      emb '' (delaunayNerve A).faces := by
    ext T
    rw [Finset.mem_coe, mem_boundedOrderDelaunaySimplices_zero_iff, Set.mem_image]
    rfl
  rw [← Set.ncard_coe_finset, himg, Set.ncard_image_of_injective _ emb.injective]

end Definitions

/-! ### 2. Clarkson–Shor Bounded-Order Asymptotic Upper Bound -/

section ClarksonShorBound

private lemma choose_succ_mul_succ :
    ∀ (a b : ℕ), (a + 1).choose (b + 1) * (b + 1) = (a + 1) * a.choose b
  | 0, 0 => by simp
  | 0, b + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
  | a + 1, 0 => by simp
  | a + 1, b + 1 => by
    have ih1 := choose_succ_mul_succ a b
    have ih2 := choose_succ_mul_succ a (b + 1)
    rw [Nat.choose_succ_succ (a + 1) (b + 1), Nat.add_mul]
    have h1 : (a + 1).choose (b + 1) * (b + 1 + 1) =
        (a + 1).choose (b + 1) * (b + 1) + (a + 1).choose (b + 1) := by ring
    rw [h1, ih1, ih2]
    calc
      (a + 1) * a.choose b + (a + 1).choose (b + 1) + (a + 1) * a.choose (b + 1)
          = (a + 1) * (a.choose b + a.choose (b + 1)) + (a + 1).choose (b + 1) := by ring
      _ = (a + 1) * (a + 1).choose (b + 1) + (a + 1).choose (b + 1) := by
            rw [← Nat.choose_succ_succ]
      _ = (a + 2) * (a + 1).choose (b + 1) := by ring

private lemma choose_mul_self {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    a.choose b * b = a * (a - 1).choose (b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel_right] using choose_succ_mul_succ a' b'

private lemma choose_mul_descFactorial :
    ∀ {j m n : ℕ}, j ≤ m → m ≤ n →
      n.choose m * m.descFactorial j = n.descFactorial j * (n - j).choose (m - j)
  | 0, _, _, _, _ => by simp
  | j + 1, m, n, hjm, hmn => by
    have ih := choose_mul_descFactorial (j := j) (m := m) (n := n) (by omega) hmn
    calc
      n.choose m * m.descFactorial (j + 1)
          = (n.choose m * m.descFactorial j) * (m - j) := by rw [Nat.descFactorial_succ]; ring
      _ = n.descFactorial j * ((n - j).choose (m - j) * (m - j)) := by rw [ih]; ring
      _ = n.descFactorial j * ((n - j) * (n - j - 1).choose (m - j - 1)) := by
          rw [choose_mul_self (by omega) (by omega)]
      _ = n.descFactorial (j + 1) * (n - (j + 1)).choose (m - (j + 1)) := by
          rw [Nat.descFactorial_succ, Nat.sub_sub, Nat.sub_sub]; ring

private lemma pow_le_two_pow_mul_descFactorial :
    ∀ {j m : ℕ}, 2 * j ≤ m → m ^ j ≤ 2 ^ j * m.descFactorial j
  | 0, _, _ => by simp
  | j + 1, m, hjm => by
    have ih := pow_le_two_pow_mul_descFactorial (j := j) (m := m) (by omega)
    calc
      m ^ (j + 1) = m ^ j * m := pow_succ m j
      _ ≤ (2 ^ j * m.descFactorial j) * (2 * (m - j)) := Nat.mul_le_mul ih (by omega)
      _ = 2 ^ (j + 1) * m.descFactorial (j + 1) := by
          rw [pow_succ, Nat.descFactorial_succ]; ring

private lemma descFactorial_le_pow : ∀ (n j : ℕ), n.descFactorial j ≤ n ^ j
  | _, 0 => by simp
  | n, j + 1 => by
    calc
      n.descFactorial (j + 1) = n.descFactorial j * (n - j) := by
          rw [Nat.descFactorial_succ]; ring
      _ ≤ n ^ j * n := Nat.mul_le_mul (descFactorial_le_pow n j) (Nat.sub_le n j)
      _ = n ^ (j + 1) := (pow_succ n j).symm

private lemma choose_mul_pow_le_two_pow_mul {j m n : ℕ} (hjm : 2 * j ≤ m) (hmn : m ≤ n) :
    n.choose m * m ^ j ≤ 2 ^ j * n ^ j * (n - j).choose (m - j) := by
  calc
    n.choose m * m ^ j
        ≤ n.choose m * (2 ^ j * m.descFactorial j) :=
          Nat.mul_le_mul_left _ (pow_le_two_pow_mul_descFactorial hjm)
    _ = 2 ^ j * (n.descFactorial j * (n - j).choose (m - j)) := by
          rw [← mul_assoc, mul_comm (n.choose m), mul_assoc,
            choose_mul_descFactorial (by omega) hmn]
    _ ≤ 2 ^ j * n ^ j * (n - j).choose (m - j) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (descFactorial_le_pow n j))

private lemma choose_succ_mul_sub_eq {a M : ℕ} (hMa : M ≤ a) :
    (a + 1).choose M * (a + 1 - M) = a.choose M * (a + 1) := by
  cases M with
  | zero => simp
  | succ b =>
    rw [Nat.choose_succ_succ a b, Nat.add_sub_add_right, Nat.add_mul,
      ← Nat.choose_succ_right_eq a b]
    have hsum : (b + 1) + (a - b) = a + 1 := by omega
    calc
      a.choose (b + 1) * (b + 1) + a.choose (b + 1) * (a - b)
          = a.choose (b + 1) * ((b + 1) + (a - b)) := by ring
      _ = a.choose (b + 1) * (a + 1) := by rw [hsum]

private lemma choose_le_three_mul_choose_sub {N M K : ℕ} (hNM : 2 * M * (K + 1) ≤ N) :
    N.choose M ≤ 3 * (N - K).choose M := by
  cases M with
  | zero => simp
  | succ b =>
    have hM1 : 1 ≤ b + 1 := Nat.succ_pos b
    have hstep : ∀ t ≤ K, (N.choose (b + 1) : ℝ) ≤
        (1 + 1 / ((K : ℝ) + 1)) ^ t * ((N - t).choose (b + 1) : ℝ) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have ih' := ih (Nat.le_of_succ_le ht)
        set a : ℕ := N - (t + 1)
        have hK_le_MK : K + 1 ≤ (b + 1) * (K + 1) := Nat.le_mul_of_pos_left _ hM1
        have ha_sub : a + (t + 1) = N := Nat.sub_add_cancel (by nlinarith)
        have ha_succ : N - t = a + 1 := by omega
        have hb_le_MK : b + 1 ≤ (b + 1) * (K + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
        have hMK_le_a : (b + 1) * (K + 1) + (b + 1) ≤ a + 1 := by nlinarith
        have hMK_bound : (b + 1) * (K + 1) ≤ a + 1 - (b + 1) := by omega
        have hreal : ((a + 1).choose (b + 1) : ℝ) * ((a + 1 - (b + 1) : ℕ) : ℝ) =
            (a.choose (b + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
          exact_mod_cast choose_succ_mul_sub_eq (by omega : b + 1 ≤ a)
        have hden_pos : (0 : ℝ) < ((a + 1 - (b + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < a + 1 - (b + 1))
        have hnum_le : ((a + 1 : ℕ) : ℝ) ≤
            ((a + 1 - (b + 1) : ℕ) : ℝ) * (1 + 1 / ((K : ℝ) + 1)) := by
          have hsub_eq : ((a + 1 : ℕ) : ℝ) =
              ((a + 1 - (b + 1) : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : a + 1 = (a + 1 - (b + 1)) + (b + 1))
          rw [hsub_eq, mul_add, mul_one, mul_one_div, add_le_add_iff_left,
            le_div_iff₀ (by positivity)]
          exact_mod_cast hMK_bound
        have hchoose_step : ((a + 1).choose (b + 1) : ℝ) ≤
            (1 + 1 / ((K : ℝ) + 1)) * (a.choose (b + 1) : ℝ) := by
          refine le_of_mul_le_mul_right ?_ hden_pos
          calc
            ((a + 1).choose (b + 1) : ℝ) * ((a + 1 - (b + 1) : ℕ) : ℝ)
                = (a.choose (b + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := hreal
            _ ≤ (a.choose (b + 1) : ℝ) *
                  (((a + 1 - (b + 1) : ℕ) : ℝ) * (1 + 1 / ((K : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hnum_le (Nat.cast_nonneg _)
            _ = (1 + 1 / ((K : ℝ) + 1)) * (a.choose (b + 1) : ℝ) *
                  ((a + 1 - (b + 1) : ℕ) : ℝ) := by ring
        calc
          (N.choose (b + 1) : ℝ)
              ≤ (1 + 1 / ((K : ℝ) + 1)) ^ t * (((a + 1).choose (b + 1) : ℕ) : ℝ) := by
                simpa only [ha_succ] using ih'
          _ ≤ (1 + 1 / ((K : ℝ) + 1)) ^ t *
                ((1 + 1 / ((K : ℝ) + 1)) * (a.choose (b + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hchoose_step (by positivity)
          _ = (1 + 1 / ((K : ℝ) + 1)) ^ (t + 1) * (a.choose (b + 1) : ℝ) := by
              rw [pow_succ]; ring
    have hle3 : (1 + 1 / ((K : ℝ) + 1)) ^ K ≤ 3 := by
      refine (?_ : (1 + 1 / ((K : ℝ) + 1)) ^ K ≤ Real.exp 1).trans Real.exp_one_lt_three.le
      calc
        (1 + 1 / ((K : ℝ) + 1)) ^ K ≤ (Real.exp (1 / ((K : ℝ) + 1))) ^ K := by
          gcongr; linarith [Real.add_one_le_exp (1 / ((K : ℝ) + 1))]
        _ = Real.exp ((K : ℝ) * (1 / ((K : ℝ) + 1))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
          rw [mul_one_div, div_le_one (by positivity)]; linarith)
    exact_mod_cast (hstep K le_rfl).trans (mul_le_mul_of_nonneg_right hle3 (Nat.cast_nonneg _))

private lemma sum_card_filter_eq_sum_card_filter {α β : Type*}
    (S : Finset α) (Q : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ∑ a ∈ S, (Q.filter fun b ↦ P a b).card = ∑ b ∈ Q, (S.filter fun a ↦ P a b).card := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]

private lemma card_filter_card_eq_le_of_large {d C₀ : ℕ}
    (hDelaunay : ∀ (R : Finset (EuclideanSpace ℝ (Fin d))),
      InSphericalGeneralPosition (R : Set (EuclideanSpace ℝ (Fin d))) →
        (delaunayNerve R).faces.ncard ≤ C₀ * R.card ^ ((d + 1) / 2))
    {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))))
    {K j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d + 1) (hn : 4 * (d + 1) * (K + 1) ≤ A.card) :
    (by classical exact ((boundedOrderDelaunaySimplices A K).filter fun T ↦ T.card = j).card) ≤
      3 * 2 ^ (d + 1) * 4 ^ (d + 1 - (d + 1) / 2) * C₀ *
        A.card ^ ((d + 1) / 2) * (K + 1) ^ (d + 1 - (d + 1) / 2) := by
  classical
  set n : ℕ := A.card
  set p : ℕ := (d + 1) / 2
  set q : ℕ := d + 1 - p
  have hpq : p + q = d + 1 := Nat.add_sub_of_le (by omega)
  set m : ℕ := n / (2 * (K + 1))
  have hm_ge : 2 * (d + 1) ≤ m := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : 2 * (d + 1) * (2 * (K + 1)) = 4 * (d + 1) * (K + 1) := by ring
    omega
  have hm_pos : 0 < m := by omega
  have h2mK : 2 * m * (K + 1) ≤ n := by
    have hdiv : m * (2 * (K + 1)) ≤ n := Nat.div_mul_le_self n (2 * (K + 1))
    linarith
  have hmn : m ≤ n := by nlinarith
  have hn_le_4Km : n ≤ 4 * (K + 1) * m := by
    have hlt : n < m * (2 * (K + 1)) + 2 * (K + 1) := Nat.lt_div_mul_add (by positivity)
    nlinarith
  let Sj := (boundedOrderDelaunaySimplices A K).filter fun T ↦ T.card = j
  let Q := A.powersetCard m
  let P : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)) → Prop :=
    fun T R ↦ T ⊆ R ∧ IsAtMostOrderDelaunaySimplex R 0 T
  have hupper_R : ∀ R ∈ Q, (Sj.filter fun T ↦ P T R).card ≤ C₀ * m ^ p := fun R hR ↦ by
    rw [Finset.mem_powersetCard] at hR
    have hsub : Sj.filter (fun T ↦ P T R) ⊆ boundedOrderDelaunaySimplices R 0 := fun T hT ↦
      mem_boundedOrderDelaunaySimplices_iff.mpr (Finset.mem_filter.mp hT).2.2
    calc
      (Sj.filter fun T ↦ P T R).card
          ≤ (boundedOrderDelaunaySimplices R 0).card := Finset.card_le_card hsub
      _ = (delaunayNerve R).faces.ncard := card_boundedOrderDelaunaySimplices_zero_eq R
      _ ≤ C₀ * m ^ p := hR.2 ▸ hDelaunay R (hA.subset (Finset.coe_subset.mpr hR.1))
  have hlower_T : ∀ T ∈ Sj, (n - (j + K)).choose (m - j) ≤ (Q.filter fun R ↦ P T R).card := by
    intro T hT
    obtain ⟨⟨hTne, hTA, c, r, hdist, hball⟩, hTcard⟩ :=
      (Finset.mem_filter.mp hT).imp_left mem_boundedOrderDelaunaySimplices_iff.mp
    let IT := A.filter fun a ↦ dist c a < r
    have hIT_coe : (IT : Set (EuclideanSpace ℝ (Fin d))) =
        (A : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball c r := by
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe,
        Metric.mem_ball', IT]
    have hIT_card : IT.card ≤ K := by rwa [← Set.ncard_coe_finset, hIT_coe]
    have hdisj_TI : Disjoint T IT := Finset.disjoint_left.mpr fun a haT haI ↦ by
      linarith [hdist a haT, (Finset.mem_filter.mp haI).2]
    let FT := (A \ (T ∪ IT)).powersetCard (m - j)
    let f : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)) := (T ∪ ·)
    have hinj : Set.InjOn f (FT : Set (Finset (EuclideanSpace ℝ (Fin d)))) := by
      intro B₁ hB₁ B₂ hB₂ heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB₁ hB₂
      have hd₁ : Disjoint T B₁ := Finset.disjoint_left.mpr fun x hxT hxB ↦
        (Finset.mem_sdiff.mp (hB₁.1 hxB)).2 (Finset.mem_union_left _ hxT)
      have hd₂ : Disjoint T B₂ := Finset.disjoint_left.mpr fun x hxT hxB ↦
        (Finset.mem_sdiff.mp (hB₂.1 hxB)).2 (Finset.mem_union_left _ hxT)
      dsimp only [f] at heq
      rw [← Finset.union_sdiff_cancel_left hd₁, heq, Finset.union_sdiff_cancel_left hd₂]
    have hmaps : ∀ B ∈ FT, f B ∈ Q.filter fun R ↦ P T R := fun B hB ↦ by
      rw [Finset.mem_powersetCard] at hB
      have hdTB : Disjoint T B := Finset.disjoint_left.mpr fun x hxT hxB ↦
        (Finset.mem_sdiff.mp (hB.1 hxB)).2 (Finset.mem_union_left _ hxT)
      have hsubA : T ∪ B ⊆ A := Finset.union_subset hTA (hB.1.trans Finset.sdiff_subset)
      have hcardR : (T ∪ B).card = m := by
        rw [Finset.card_union_of_disjoint hdTB, hTcard, hB.2]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubA, hcardR⟩,
        Finset.subset_union_left, isAtMostOrderDelaunaySimplex_zero_iff.mpr
          ⟨hTne, Finset.subset_union_left, c, r, hdist, Set.disjoint_left.mpr fun x hxR hxb ↦ ?_⟩⟩
      rw [Finset.mem_coe, Finset.mem_union] at hxR
      have hxIT : x ∈ IT := Finset.mem_filter.mpr ⟨hsubA (Finset.mem_union.mpr hxR),
        Metric.mem_ball'.mp hxb⟩
      exact hxR.elim (fun hxT ↦ Finset.disjoint_left.mp hdisj_TI hxT hxIT)
        (fun hxB ↦ (Finset.mem_sdiff.mp (hB.1 hxB)).2 (Finset.mem_union_right _ hxIT))
    have hFT_card : FT.card = (n - (j + IT.card)).choose (m - j) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.union_subset hTA (Finset.filter_subset _ _)),
        Finset.card_union_of_disjoint hdisj_TI, hTcard]
    exact (Nat.choose_le_choose _ (by omega)).trans
      (hFT_card.symm ▸ Finset.card_le_card_of_injOn f (fun B hB ↦ hmaps B hB) hinj)
  have hdouble : Sj.card * (n - (j + K)).choose (m - j) ≤ n.choose m * (C₀ * m ^ p) := by
    calc
      Sj.card * (n - (j + K)).choose (m - j)
          = ∑ _ ∈ Sj, (n - (j + K)).choose (m - j) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ T ∈ Sj, (Q.filter fun R ↦ P T R).card := Finset.sum_le_sum hlower_T
      _ = ∑ R ∈ Q, (Sj.filter fun T ↦ P T R).card := sum_card_filter_eq_sum_card_filter Sj Q P
      _ ≤ ∑ _ ∈ Q, C₀ * m ^ p := Finset.sum_le_sum hupper_R
      _ = n.choose m * (C₀ * m ^ p) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  set N : ℕ := n - j
  set M : ℕ := m - j
  have hM_add : M + j = m := Nat.sub_add_cancel (by omega)
  have hN_add : N + j = n := Nat.sub_add_cancel (by omega)
  have hNK_eq : n - (j + K) = N - K := by omega
  have hjK_pos : 1 ≤ j * (K + 1) := Nat.mul_pos hj1 (Nat.succ_pos K)
  have hNM : 2 * M * (K + 1) ≤ N := by nlinarith
  have hM_le_NK : M ≤ N - K := by
    cases hM : M with
    | zero => exact Nat.zero_le _
    | succ M' =>
      rw [hM] at hNM
      have hM_le_MK : M' + 1 ≤ (M' + 1) * (K + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
      have hK_le_MK : K ≤ (M' + 1) * (K + 1) := by
        have := Nat.mul_le_mul_right (K + 1) (Nat.succ_pos M')
        nlinarith
      exact Nat.le_sub_of_add_le (by nlinarith)
  have hmul_cancel : Sj.card * m ^ j ≤ 3 * 2 ^ j * C₀ * n ^ j * m ^ p := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos hM_le_NK)
    calc
      (Sj.card * m ^ j) * (N - K).choose M
          = (Sj.card * (n - (j + K)).choose (m - j)) * m ^ j := by rw [hNK_eq]; ring
      _ ≤ (n.choose m * m ^ j) * (C₀ * m ^ p) := by
          nlinarith [Nat.mul_le_mul_right (m ^ j) hdouble]
      _ ≤ (2 ^ j * n ^ j * N.choose M) * (C₀ * m ^ p) :=
          Nat.mul_le_mul_right _ (choose_mul_pow_le_two_pow_mul (by omega) hmn)
      _ ≤ (2 ^ j * n ^ j * (3 * (N - K).choose M)) * (C₀ * m ^ p) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (choose_le_three_mul_choose_sub hNM))
      _ = (3 * 2 ^ j * C₀ * n ^ j * m ^ p) * (N - K).choose M := by ring
  have hmonom : n ^ j * m ^ p ≤ m ^ j * n ^ p * (4 * (K + 1)) ^ q := by
    rcases le_or_gt j p with hjp | hpj
    · have hp_split : p = j + (p - j) := (Nat.add_sub_of_le hjp).symm
      calc
        n ^ j * m ^ p = n ^ j * m ^ (j + (p - j)) := by conv_lhs => rw [hp_split]
        _ = (m ^ j * n ^ j) * m ^ (p - j) := by rw [pow_add]; ring
        _ ≤ (m ^ j * n ^ j) * n ^ (p - j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmn _)
        _ = m ^ j * n ^ (j + (p - j)) := by rw [pow_add]; ring
        _ = m ^ j * n ^ p := by conv_rhs => rw [hp_split]
        _ ≤ m ^ j * n ^ p * (4 * (K + 1)) ^ q :=
            Nat.le_mul_of_pos_right _ (pow_pos (by positivity) q)
    · have hj_split : j = p + (j - p) := (Nat.add_sub_of_le hpj.le).symm
      calc
        n ^ j * m ^ p = (n ^ p * n ^ (j - p)) * m ^ p := by
            conv_lhs => rw [hj_split]
            rw [pow_add]
        _ ≤ (n ^ p * (4 * (K + 1) * m) ^ (j - p)) * m ^ p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le_4Km _))
        _ = m ^ (p + (j - p)) * n ^ p * (4 * (K + 1)) ^ (j - p) := by
            rw [mul_pow, pow_add]; ring
        _ = m ^ j * n ^ p * (4 * (K + 1)) ^ (j - p) := by
            conv_rhs => enter [1, 1]; rw [hj_split]
        _ ≤ m ^ j * n ^ p * (4 * (K + 1)) ^ q :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))
  have hSj_le : Sj.card ≤ 3 * 2 ^ j * 4 ^ q * C₀ * n ^ p * (K + 1) ^ q := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hm_pos j)
    calc
      Sj.card * m ^ j ≤ 3 * 2 ^ j * C₀ * (n ^ j * m ^ p) := by
          simpa only [mul_assoc] using hmul_cancel
      _ ≤ 3 * 2 ^ j * C₀ * (m ^ j * n ^ p * (4 * (K + 1)) ^ q) :=
          Nat.mul_le_mul_left _ hmonom
      _ = (3 * 2 ^ j * 4 ^ q * C₀ * n ^ p * (K + 1) ^ q) * m ^ j := by rw [mul_pow]; ring
  have h2j_le : 2 ^ j ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) hjd
  exact hSj_le.trans (by gcongr)

private lemma card_boundedOrderDelaunaySimplices_le_of_small {d : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℕ} (hn : A.card < 4 * (d + 1) * (K + 1)) :
    (boundedOrderDelaunaySimplices A K).card ≤
      (d + 2) * (4 * (d + 1)) ^ (d + 1 - (d + 1) / 2) *
        A.card ^ ((d + 1) / 2) * (K + 1) ^ (d + 1 - (d + 1) / 2) := by
  classical
  set n : ℕ := A.card
  set p : ℕ := (d + 1) / 2
  set q : ℕ := d + 1 - p
  have hpq : p + q = d + 1 := Nat.add_sub_of_le (by omega)
  cases Nat.eq_zero_or_pos n with
  | inl hn0 =>
    have hemp : boundedOrderDelaunaySimplices A K = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦ by
        obtain ⟨hTne, hTA, _⟩ := isAtMostOrderDelaunaySimplex_iff.mp
          (mem_boundedOrderDelaunaySimplices_iff.mp hT)
        have := Finset.card_pos.mpr hTne
        have := Finset.card_le_card hTA
        omega
    simp [hemp]
  | inr hnpos =>
    have hsub : boundedOrderDelaunaySimplices A K ⊆
        (Finset.range (d + 2)).biUnion fun j ↦ A.powersetCard j := fun T hT ↦ by
      have hsim := mem_boundedOrderDelaunaySimplices_iff.mp hT
      exact Finset.mem_biUnion.mpr ⟨T.card,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hsim.card_le_add_one hA)),
        Finset.mem_powersetCard.mpr ⟨(isAtMostOrderDelaunaySimplex_iff.mp hsim).2.1, rfl⟩⟩
    have hcard_range : ∀ j ∈ Finset.range (d + 2), (A.powersetCard j).card ≤ n ^ (d + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      exact (Finset.card_powersetCard j A).trans_le
        ((Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right hnpos (by omega)))
    have hpow_le : n ^ (d + 1) ≤ (4 * (d + 1)) ^ q * n ^ p * (K + 1) ^ q := by
      calc
        n ^ (d + 1) = n ^ p * n ^ q := by rw [← hpq, pow_add]
        _ ≤ n ^ p * (4 * (d + 1) * (K + 1)) ^ q :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn.le q)
        _ = (4 * (d + 1)) ^ q * n ^ p * (K + 1) ^ q := by rw [mul_pow]; ring
    calc
      (boundedOrderDelaunaySimplices A K).card
          ≤ ∑ j ∈ Finset.range (d + 2), (A.powersetCard j).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ (d + 2) * n ^ (d + 1) := by
          refine (Finset.sum_le_sum hcard_range).trans_eq ?_
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ (d + 2) * (4 * (d + 1)) ^ q * n ^ p * (K + 1) ^ q := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (d + 2) hpow_le

/-- **Clarkson–Shor Bounded-Order Delaunay Upper Bound Theorem**: for every dimension
$d \in \mathbb{N}$, there exists a constant $C > 0$ depending only on $d$ such that for every
finite point set $A \subset \mathbb{R}^d$ in spherical general position and every order
$K \in \mathbb{N}$, the number of at-most-$K$-order Delaunay simplices of $A$ is at most
$C \, |A|^{\lceil d / 2 \rceil} (K + 1)^{\lfloor d / 2 \rfloor + 1}$. -/
theorem card_boundedOrderDelaunaySimplices_le (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (boundedOrderDelaunaySimplices A K).card ≤
            C * A.card ^ ((d + 1) / 2) * (K + 1) ^ (d + 1 - (d + 1) / 2) := by
  classical
  obtain ⟨C₀, hC₀, hDelaunay⟩ := delaunayNerve_card_upper_bound d
  set p : ℕ := (d + 1) / 2
  set q : ℕ := d + 1 - p
  let C_large : ℕ := (d + 1) * (3 * 2 ^ (d + 1) * 4 ^ q * C₀)
  let C_small : ℕ := (d + 2) * (4 * (d + 1)) ^ q
  refine ⟨C_large + C_small + 1, Nat.succ_pos _, fun A K hA ↦ ?_⟩
  rcases lt_or_ge A.card (4 * (d + 1) * (K + 1)) with hsmall | hlarge
  · calc
      (boundedOrderDelaunaySimplices A K).card
          ≤ C_small * A.card ^ p * (K + 1) ^ q :=
            card_boundedOrderDelaunaySimplices_le_of_small hA hsmall
      _ ≤ (C_large + C_small + 1) * A.card ^ p * (K + 1) ^ q := by
            gcongr
            omega
  · have hpart : boundedOrderDelaunaySimplices A K =
        (Finset.Icc 1 (d + 1)).biUnion fun j ↦
          (boundedOrderDelaunaySimplices A K).filter fun T ↦ T.card = j := by
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hT
        have hsim := mem_boundedOrderDelaunaySimplices_iff.mp hT
        exact ⟨T.card, ⟨Finset.card_pos.mpr (isAtMostOrderDelaunaySimplex_iff.mp hsim).1,
          hsim.card_le_add_one hA⟩, hT, rfl⟩
      · rintro ⟨_, _, hT, _⟩
        exact hT
    calc
      (boundedOrderDelaunaySimplices A K).card
          = ((Finset.Icc 1 (d + 1)).biUnion fun j ↦
              (boundedOrderDelaunaySimplices A K).filter fun T ↦ T.card = j).card := by
            rw [← hpart]
      _ ≤ ∑ j ∈ Finset.Icc 1 (d + 1),
            ((boundedOrderDelaunaySimplices A K).filter fun T ↦ T.card = j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Finset.Icc 1 (d + 1),
            3 * 2 ^ (d + 1) * 4 ^ q * C₀ * A.card ^ p * (K + 1) ^ q := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          exact card_filter_card_eq_le_of_large hDelaunay hA hj.1 hj.2 hlarge
      _ = (d + 1) * (3 * 2 ^ (d + 1) * 4 ^ q * C₀ * A.card ^ p * (K + 1) ^ q) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      _ = C_large * A.card ^ p * (K + 1) ^ q := by ring
      _ ≤ (C_large + C_small + 1) * A.card ^ p * (K + 1) ^ q := by
          gcongr
          omega

/-- Ceiling-exponent formulation of `EuclideanSpace.card_boundedOrderDelaunaySimplices_le`. -/
theorem card_boundedOrderDelaunaySimplices_le_ceil (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (boundedOrderDelaunaySimplices A K).card ≤
            C * A.card ^ Nat.ceil ((d : ℝ) / 2) *
              (K + 1) ^ (d + 1 - Nat.ceil ((d : ℝ) / 2)) := by
  simpa only [← nat_add_one_div_two_eq_ceil d] using card_boundedOrderDelaunaySimplices_le d

/-- Positive-order ($K \ge 1$) Clarkson–Shor upper bound for
`EuclideanSpace.boundedOrderDelaunaySimplices`. -/
theorem card_boundedOrderDelaunaySimplices_le_of_pos (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ),
        1 ≤ K →
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (boundedOrderDelaunaySimplices A K).card ≤
            C * A.card ^ ((d + 1) / 2) * K ^ (d + 1 - (d + 1) / 2) := by
  obtain ⟨C, hC, hbound⟩ := card_boundedOrderDelaunaySimplices_le d
  set q : ℕ := d + 1 - (d + 1) / 2
  refine ⟨C * 2 ^ q, Nat.mul_pos hC (pow_pos (by omega) q), fun A K hK hA ↦ ?_⟩
  have hK1 : K + 1 ≤ 2 * K := by omega
  calc
    (boundedOrderDelaunaySimplices A K).card
        ≤ C * A.card ^ ((d + 1) / 2) * (K + 1) ^ q := hbound A K hA
    _ ≤ C * A.card ^ ((d + 1) / 2) * (2 * K) ^ q :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK1 q)
    _ = (C * 2 ^ q) * A.card ^ ((d + 1) / 2) * K ^ q := by
        rw [mul_pow]; ring

/-- **Clarkson–Shor Bounded-Order Circum-Simplex Upper Bound**: for every dimension
$d \in \mathbb{N}$, there exists $C > 0$ depending only on $d$ such that for every finite point
set $A \subset \mathbb{R}^d$ in spherical general position and every $K \in \mathbb{N}$,
`EuclideanSpace.boundedOrderCircumSimplices A K` has cardinality at most
$C \, |A|^{\lceil d / 2 \rceil} (K + 1)^{\lfloor d / 2 \rfloor + 1}$. -/
theorem card_boundedOrderCircumSimplices_le (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (boundedOrderCircumSimplices A K).card ≤
            C * A.card ^ ((d + 1) / 2) * (K + 1) ^ (d + 1 - (d + 1) / 2) := by
  obtain ⟨C, hC, hbound⟩ := card_boundedOrderDelaunaySimplices_le d
  refine ⟨C, hC, fun A K hA ↦ ?_⟩
  exact (Finset.card_le_card (boundedOrderCircumSimplices_subset A K)).trans (hbound A K hA)

/-- Ceiling-exponent formulation of `EuclideanSpace.card_boundedOrderCircumSimplices_le`. -/
theorem card_boundedOrderCircumSimplices_le_ceil (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ),
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (boundedOrderCircumSimplices A K).card ≤
            C * A.card ^ Nat.ceil ((d : ℝ) / 2) *
              (K + 1) ^ (d + 1 - Nat.ceil ((d : ℝ) / 2)) := by
  simpa only [← nat_add_one_div_two_eq_ceil d] using card_boundedOrderCircumSimplices_le d

/-- Positive-order ($K \ge 1$) Clarkson–Shor upper bound for
`EuclideanSpace.boundedOrderCircumSimplices`. -/
theorem card_boundedOrderCircumSimplices_le_of_pos (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ),
        1 ≤ K →
        InSphericalGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) →
          (boundedOrderCircumSimplices A K).card ≤
            C * A.card ^ ((d + 1) / 2) * K ^ (d + 1 - (d + 1) / 2) := by
  obtain ⟨C, hC, hbound⟩ := card_boundedOrderDelaunaySimplices_le_of_pos d
  refine ⟨C, hC, fun A K hK hA ↦ ?_⟩
  exact (Finset.card_le_card (boundedOrderCircumSimplices_subset A K)).trans (hbound A K hK hA)

end ClarksonShorBound

/-! ### 3. Unmarked Base Cases Under Standard Lean Axioms -/

section BaseCases

/-- Unconditional upper bound `(boundedOrderDelaunaySimplices A K).card ≤ 2 ^ A.card - 1` in any
dimension and for any order $K$ (every face is a nonempty subset of $A$). -/
theorem card_boundedOrderDelaunaySimplices_le_two_pow_sub_one {d : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    (boundedOrderDelaunaySimplices A K).card ≤ 2 ^ A.card - 1 := by
  classical
  have hsub : boundedOrderDelaunaySimplices A K ⊆ A.powerset.erase ∅ := by
    intro T hT
    obtain ⟨hTne, hTA, _⟩ := isAtMostOrderDelaunaySimplex_iff.mp
      (mem_boundedOrderDelaunaySimplices_iff.mp hT)
    exact Finset.mem_erase.mpr ⟨hTne.ne_empty, Finset.mem_powerset.mpr hTA⟩
  calc
    (boundedOrderDelaunaySimplices A K).card
        ≤ (A.powerset.erase ∅).card := Finset.card_le_card hsub
    _ = 2 ^ A.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset A), Finset.card_powerset]

/-- Unconditional upper bound `(boundedOrderDelaunaySimplices A K).card ≤ 2 ^ A.card` in any
dimension and for any order $K$. -/
theorem card_boundedOrderDelaunaySimplices_le_two_pow {d : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    (boundedOrderDelaunaySimplices A K).card ≤ 2 ^ A.card :=
  (card_boundedOrderDelaunaySimplices_le_two_pow_sub_one A K).trans (Nat.sub_le _ _)

/-- Unconditional binomial upper bound
`(boundedOrderCircumSimplices A K).card ≤ A.card.choose (d + 1)` in any dimension and for any
order $K$. -/
theorem card_boundedOrderCircumSimplices_le_choose {d : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    (boundedOrderCircumSimplices A K).card ≤ A.card.choose (d + 1) := by
  have hsub : boundedOrderCircumSimplices A K ⊆ A.powersetCard (d + 1) := by
    intro T hT
    obtain ⟨hsim, hcard⟩ := mem_boundedOrderCircumSimplices_iff.mp hT
    exact Finset.mem_powersetCard.mpr ⟨(isAtMostOrderDelaunaySimplex_iff.mp hsim).2.1, hcard⟩
  calc
    (boundedOrderCircumSimplices A K).card
        ≤ (A.powersetCard (d + 1)).card := Finset.card_le_card hsub
    _ = A.card.choose (d + 1) := Finset.card_powersetCard (d + 1) A

/-- Zero-dimensional base case under standard Lean axioms: any finite subset of $\mathbb{R}^0$
has at most $1$ at-most-$K$-order Delaunay simplex for every $K \in \mathbb{N}$. -/
theorem card_boundedOrderDelaunaySimplices_dim_zero
    (A : Finset (EuclideanSpace ℝ (Fin 0))) (K : ℕ) :
    (boundedOrderDelaunaySimplices A K).card ≤ 1 := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
    refine ⟨fun x y ↦ ?_⟩
    ext i
    exact Fin.elim0 i
  have hA : A.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y
  have hpow : 2 ^ A.card - 1 ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
    · simp [h0]
    · simp [h1]
  exact (card_boundedOrderDelaunaySimplices_le_two_pow_sub_one A K).trans hpow

private lemma fin_one_dist_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private lemma fin_one_coord_inj :
    Function.Injective (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  intro x y h
  ext i
  fin_cases i
  exact h

private lemma card_le_two_of_isAtMostOrderDelaunaySimplex_dim_one
    {A : Finset (EuclideanSpace ℝ (Fin 1))} {K : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin 1))}
    (h : IsAtMostOrderDelaunaySimplex A K T) :
    T.card ≤ 2 := by
  classical
  obtain ⟨⟨a₀, ha₀⟩, _, c, r, hdist, _⟩ := isAtMostOrderDelaunaySimplex_iff.mp h
  have hr : 0 ≤ r := by
    rw [← hdist a₀ ha₀]
    exact dist_nonneg
  have hsub : T.image (fun a : EuclideanSpace ℝ (Fin 1) ↦ a 0) ⊆ {c 0 - r, c 0 + r} := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have hda : |c 0 - a 0| = r := by simpa only [fin_one_dist_eq] using hdist a ha
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases abs_eq hr |>.mp hda with h1 | h2
    · left; linarith
    · right; linarith
  calc
    T.card = (T.image (fun a ↦ a 0)).card :=
      (Finset.card_image_of_injective T fin_one_coord_inj).symm
    _ ≤ ({c 0 - r, c 0 + r} : Finset ℝ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma between_card_le_of_pair_dim_one
    {A : Finset (EuclideanSpace ℝ (Fin 1))} {K : ℕ}
    {a b : EuclideanSpace ℝ (Fin 1)} (hab : a 0 < b 0)
    (h : IsAtMostOrderDelaunaySimplex A K {a, b}) :
    (by classical exact (A.filter fun w ↦ a 0 < w 0 ∧ w 0 < b 0).card) ≤ K := by
  classical
  obtain ⟨_, _, c, r, hdist, hball⟩ := isAtMostOrderDelaunaySimplex_iff.mp h
  have hda : |c 0 - a 0| = r := by
    simpa only [fin_one_dist_eq] using hdist a (Finset.mem_insert_self a {b})
  have hdb : |c 0 - b 0| = r := by
    simpa only [fin_one_dist_eq] using
      hdist b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hsq : (c 0 - a 0) ^ 2 = (c 0 - b 0) ^ 2 := by
    have ha2 := congrArg (fun t : ℝ ↦ t ^ 2) hda
    have hb2 := congrArg (fun t : ℝ ↦ t ^ 2) hdb
    rw [sq_abs] at ha2 hb2
    linarith
  have hprod : (b 0 - a 0) * (2 * c 0 - a 0 - b 0) = 0 := by linarith
  have hc0 : c 0 = (a 0 + b 0) / 2 := by
    have h2 : 2 * c 0 - a 0 - b 0 = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_pos.mpr hab).ne'
    linarith
  have hr : r = (b 0 - a 0) / 2 := by
    rw [← hda, hc0]
    have hdiff : (a 0 + b 0) / 2 - a 0 = (b 0 - a 0) / 2 := by ring
    rw [hdiff, abs_of_pos (by linarith)]
  have hcoe : ((A.filter fun w ↦ a 0 < w 0 ∧ w 0 < b 0 : Finset (EuclideanSpace ℝ (Fin 1))) :
      Set (EuclideanSpace ℝ (Fin 1))) =
      (A : Set (EuclideanSpace ℝ (Fin 1))) ∩ Metric.ball c r := by
    ext w
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe,
      Metric.mem_ball', fin_one_dist_eq, hc0, hr, abs_lt]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨hw1, hw2⟩; constructor <;> linarith
    · rintro ⟨hw1, hw2⟩; constructor <;> linarith
  rwa [← Set.ncard_coe_finset, hcoe]

/-- One-dimensional circum-simplex upper bound under standard Lean axioms: for every finite
subset $A \subset \mathbb{R}^1$ and order $K \in \mathbb{N}$,
`(boundedOrderCircumSimplices A K).card ≤ (K + 1) * A.card`. -/
theorem card_boundedOrderCircumSimplices_dim_one
    (A : Finset (EuclideanSpace ℝ (Fin 1))) (K : ℕ) :
    (boundedOrderCircumSimplices A K).card ≤ (K + 1) * A.card := by
  classical
  let R : EuclideanSpace ℝ (Fin 1) → Finset (EuclideanSpace ℝ (Fin 1)) := fun a ↦
    A.filter fun b ↦ a 0 < b 0 ∧ (A.filter fun w ↦ a 0 < w 0 ∧ w 0 < b 0).card ≤ K
  have hsub : boundedOrderCircumSimplices A K ⊆
      A.biUnion fun a ↦ (R a).image fun b ↦ ({a, b} : Finset (EuclideanSpace ℝ (Fin 1))) := by
    intro T hT
    obtain ⟨hsim, hcard⟩ := mem_boundedOrderCircumSimplices_iff.mp hT
    have hTA := (isAtMostOrderDelaunaySimplex_iff.mp hsim).2.1
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hxA : x ∈ A := hTA (Finset.mem_insert_self x {y})
    have hyA : y ∈ A := hTA (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hcoord_ne : x 0 ≠ y 0 := fun h ↦ hxy (fin_one_coord_inj h)
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hcoord_ne with hlt | hgt
    · refine ⟨x, hxA, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨hyA, hlt, between_card_le_of_pair_dim_one hlt hsim⟩
    · have hsim' : IsAtMostOrderDelaunaySimplex A K {y, x} := by
        simpa only [Finset.pair_comm] using hsim
      refine ⟨y, hyA, Finset.mem_image.mpr ⟨x, ?_, Finset.pair_comm y x⟩⟩
      exact Finset.mem_filter.mpr ⟨hxA, hgt, between_card_le_of_pair_dim_one hgt hsim'⟩
  have hR_le : ∀ a ∈ A, (R a).card ≤ K + 1 := by
    intro a _
    let g : EuclideanSpace ℝ (Fin 1) → ℕ :=
      fun b ↦ (A.filter fun w ↦ a 0 < w 0 ∧ w 0 < b 0).card
    have hmaps : ∀ b ∈ R a, g b ∈ Finset.range (K + 1) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hb.2.2)
    have hlt_g : ∀ {b₁ b₂ : EuclideanSpace ℝ (Fin 1)}, b₁ ∈ A → b₂ ∈ A →
        a 0 < b₁ 0 → b₁ 0 < b₂ 0 → g b₁ < g b₂ := by
      intro b₁ b₂ hb₁ hb₂ ha₁ hlt
      refine Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq_f ↦ ?_⟩)
      · rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hw.2.1, hw.2.2.trans hlt⟩
      · have hb1_in : b₁ ∈ A.filter fun w ↦ a 0 < w 0 ∧ w 0 < b₂ 0 :=
          Finset.mem_filter.mpr ⟨hb₁, ha₁, hlt⟩
        rw [← heq_f, Finset.mem_filter] at hb1_in
        exact lt_irrefl _ hb1_in.2.2
    have hinj : Set.InjOn g (R a : Set (EuclideanSpace ℝ (Fin 1))) := by
      intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      by_contra hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (fin_one_coord_inj h)) with hlt | hgt
      · exact (hlt_g hb₁.1 hb₂.1 hb₁.2.1 hlt).ne heq
      · exact (hlt_g hb₂.1 hb₁.1 hb₂.2.1 hgt).ne' heq
    calc
      (R a).card ≤ (Finset.range (K + 1)).card :=
        Finset.card_le_card_of_injOn g (fun b hb ↦ hmaps b hb) hinj
      _ = K + 1 := Finset.card_range (K + 1)
  calc
    (boundedOrderCircumSimplices A K).card
        ≤ (A.biUnion fun a ↦ (R a).image fun b ↦ ({a, b} : Finset _)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, ((R a).image fun b ↦ ({a, b} : Finset _)).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (R a).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _ ∈ A, (K + 1) := Finset.sum_le_sum hR_le
    _ = (K + 1) * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- One-dimensional bounded-order Delaunay upper bound under standard Lean axioms: for every
finite subset $A \subset \mathbb{R}^1$ and order $K \in \mathbb{N}$,
`(boundedOrderDelaunaySimplices A K).card ≤ (K + 2) * A.card`. -/
theorem card_boundedOrderDelaunaySimplices_dim_one
    (A : Finset (EuclideanSpace ℝ (Fin 1))) (K : ℕ) :
    (boundedOrderDelaunaySimplices A K).card ≤ (K + 2) * A.card := by
  classical
  let S₁ : Finset (Finset (EuclideanSpace ℝ (Fin 1))) :=
    (boundedOrderDelaunaySimplices A K).filter fun T ↦ T.card = 1
  have hsub : boundedOrderDelaunaySimplices A K ⊆ S₁ ∪ boundedOrderCircumSimplices A K := by
    intro T hT
    have hsim := mem_boundedOrderDelaunaySimplices_iff.mp hT
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr (isAtMostOrderDelaunaySimplex_iff.mp hsim).1
    have hle2 := card_le_two_of_isAtMostOrderDelaunaySimplex_dim_one hsim
    rw [Finset.mem_union]
    rcases (by omega : T.card = 1 ∨ T.card = 2) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hT, h1⟩)
    · exact Or.inr (mem_boundedOrderCircumSimplices_iff.mpr ⟨hsim, h2⟩)
  have hS₁_sub : S₁ ⊆ A.image singleton := by
    intro T hT
    rw [Finset.mem_filter, mem_boundedOrderDelaunaySimplices_iff] at hT
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hT.2
    exact Finset.mem_image_of_mem _ ((isAtMostOrderDelaunaySimplex_iff.mp hT.1).2.1
      (Finset.mem_singleton_self a))
  have hS₁_le : S₁.card ≤ A.card :=
    (Finset.card_le_card hS₁_sub).trans Finset.card_image_le
  calc
    (boundedOrderDelaunaySimplices A K).card
        ≤ (S₁ ∪ boundedOrderCircumSimplices A K).card := Finset.card_le_card hsub
    _ ≤ S₁.card + (boundedOrderCircumSimplices A K).card := Finset.card_union_le _ _
    _ ≤ A.card + (K + 1) * A.card :=
        Nat.add_le_add hS₁_le (card_boundedOrderCircumSimplices_dim_one A K)
    _ = (K + 2) * A.card := by ring

end BaseCases

/-! ### 4. Cocircular Sharpness Counterexamples for `d ≥ 2` -/

section Sharpness

/-- Exact order-$0$ simplex count under standard Lean axioms: for $d \ge 2$, the cocircular
configuration `EuclideanSpace.cocircularPoints d m` has $2^m - 1$ order-$0$ Delaunay simplices.
-/
theorem card_boundedOrderDelaunaySimplices_cocircularPoints_zero {d m : ℕ} (hd : 2 ≤ d) :
    (boundedOrderDelaunaySimplices (cocircularPoints d m) 0).card = 2 ^ m - 1 := by
  rw [card_boundedOrderDelaunaySimplices_zero_eq, delaunayNerve_cocircularPoints_faces_ncard hd]

/-- Exponential lower bound under standard Lean axioms: for $d \ge 2$ and every order
$K \in \mathbb{N}$, `EuclideanSpace.cocircularPoints d m` has at least $2^m - 1$
at-most-$K$-order Delaunay simplices. -/
theorem card_boundedOrderDelaunaySimplices_cocircularPoints_ge {d m K : ℕ} (hd : 2 ≤ d) :
    2 ^ m - 1 ≤ (boundedOrderDelaunaySimplices (cocircularPoints d m) K).card := by
  rw [← card_boundedOrderDelaunaySimplices_cocircularPoints_zero (m := m) hd]
  exact Finset.card_le_card
    (boundedOrderDelaunaySimplices_mono (cocircularPoints d m) (Nat.zero_le K))

/-- Hypothesis-sharpness theorem under standard Lean axioms: for every dimension $d \ge 2$ and
order $K \in \mathbb{N}$, omitting `EuclideanSpace.InSphericalGeneralPosition` breaks every
polynomial cardinality bound on `EuclideanSpace.boundedOrderDelaunaySimplices A K`. -/
theorem not_polynomial_bound_boundedOrderDelaunaySimplices {d : ℕ} (hd : 2 ≤ d) (K : ℕ) :
    ∀ C p : ℕ, ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
      ¬ ((boundedOrderDelaunaySimplices A K).card ≤ C * A.card ^ p) := by
  intro C p
  obtain ⟨A, hnot⟩ := not_polynomial_bound_delaunayNerve hd C p
  refine ⟨A, fun hle ↦ hnot ?_⟩
  rw [← card_boundedOrderDelaunaySimplices_zero_eq]
  exact (Finset.card_le_card (boundedOrderDelaunaySimplices_mono A (Nat.zero_le K))).trans hle

end Sharpness

end EuclideanSpace
