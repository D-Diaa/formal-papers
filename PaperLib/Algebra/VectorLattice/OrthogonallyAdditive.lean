module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Algebra.VectorLattice.OrderConvergence

/-!
# Orthogonally Additive, Popov, and Abstract Uryson Operators on Vector Lattices

Foundational Riesz-space theory of binary Riesz decompositions, fragment decomposition over
disjoint sums, order-bounded sets and operators, order continuity of band projections, lateral
convergence and lateral continuity, orthogonally additive operators ($O(E, F)$), Popov operators
($P(E, F)$), and abstract Uryson operators ($U(E, F)$), together with canonical linear
order-embeddings $U(E, F) \hookrightarrow P(E, F) \hookrightarrow O(E, F)$ and separation
witnesses ($P(\mathbb{R}, \mathbb{R}) \not\subseteq U(\mathbb{R}, \mathbb{R})$).

## Main declarations

- `VectorLattice.riesz_decomp_nonneg`, `VectorLattice.riesz_decomp_abs_le`,
  `VectorLattice.isFragment_add_iff_of_disjoint`,
  `VectorLattice.IsOrderBoundedSet`, `VectorLattice.isOrderBoundedSet_iff_exists_abs_le`,
  `VectorLattice.IsOrderBounded`, `VectorLattice.isOrderBounded_iff_Icc_neg_self`,
  `VectorLattice.IsLaterallyOrderBounded`, `VectorLattice.IsOrderBounded.toIsLaterallyOrderBounded`
- `VectorLattice.OrderTendsto.bandProj`, `VectorLattice.IsOrderContinuous.bandProj`,
  `VectorLattice.LateralTendsto`, `VectorLattice.IsLaterallyContinuous`,
  `VectorLattice.IsOrderContinuous.toIsLaterallyContinuous`
- `VectorLattice.IsOrthogonallyAdditive`, `VectorLattice.isOrthogonallyAdditive_real_iff`,
  `VectorLattice.IsOrthogonallyAdditive.map_posPart_add_negPart`,
  `VectorLattice.IsOrthogonallyAdditive.map_sum`,
  `VectorLattice.IsOrthogonallyAdditive.comp_bandProj`
- `VectorLattice.OrthogonallyAdditiveMap`, `VectorLattice.PopovMap`, `VectorLattice.UrysonMap`,
  `VectorLattice.PopovMap.toOrthogonallyAdditiveMap`, `VectorLattice.UrysonMap.toPopov`,
  `VectorLattice.UrysonMap.toPopovMap`, `VectorLattice.UrysonMap.toOrthogonallyAdditiveMap`
- `VectorLattice.sqUrysonReal`, `VectorLattice.sqUrysonReal_not_additive`,
  `VectorLattice.not_isOrthogonallyAdditive_add_one_real`, `VectorLattice.invPopovReal`,
  `VectorLattice.not_isOrderBounded_invPopovReal`
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

/-! ### Section 1: Binary Riesz Decompositions, Fragment Splitting, and Bounded Maps -/

section RieszDecomposition
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- **Binary nonnegative Riesz decomposition**: `0 ≤ x ≤ u + v` (`u, v ≥ 0`) splits into `[0, u]`
and `[0, v]`. -/
theorem riesz_decomp_nonneg {u v x : E} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hle : x ≤ u + v) :
    ∃ x₁ x₂ : E, x = x₁ + x₂ ∧ 0 ≤ x₁ ∧ x₁ ≤ u ∧ 0 ≤ x₂ ∧ x₂ ≤ v :=
  let ⟨x₁, x₂, hx₁0, hx₁u, hx₂0, hx₂v, hsum⟩ := exists_add_of_nonneg_of_le_add hx hu hv hle
  ⟨x₁, x₂, hsum, hx₁0, hx₁u, hx₂0, hx₂v⟩

/-- **Signed modulus Riesz decomposition**: `|x| ≤ u + v` (`u, v ≥ 0`) splits into `|x₁| ≤ u` and
`|x₂| ≤ v`. -/
theorem riesz_decomp_abs_le {u v x : E} (hu : 0 ≤ u) (hv : 0 ≤ v) (hle : |x| ≤ u + v) :
    ∃ x₁ x₂ : E, x = x₁ + x₂ ∧ |x₁| ≤ u ∧ |x₂| ≤ v := by
  obtain ⟨p₁, p₂, hp_eq, hp₁0, hp₁u, hp₂0, hp₂v⟩ := riesz_decomp_nonneg hu hv
    (posPart_nonneg x) ((sup_le (le_abs_self x) (abs_nonneg x)).trans hle)
  obtain ⟨q₁, q₂, hq_eq, hq₁0, hq₁u, hq₂0, hq₂v⟩ := riesz_decomp_nonneg hu hv
    (negPart_nonneg x) ((sup_le (neg_le_abs x) (abs_nonneg x)).trans hle)
  refine ⟨p₁ - q₁, p₂ - q₂, by rw [← posPart_sub_negPart x, hp_eq, hq_eq]; abel,
    abs_le'.mpr ⟨(sub_le_self p₁ hq₁0).trans hp₁u,
      (neg_sub p₁ q₁).trans_le ((sub_le_self q₁ hp₁0).trans hq₁u)⟩,
    abs_le'.mpr ⟨(sub_le_self p₂ hq₂0).trans hp₂v,
      (neg_sub p₂ q₂).trans_le ((sub_le_self q₂ hp₂0).trans hq₂v)⟩⟩

private lemma inf_le_split {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbc : Disjoint b c) (hle : a ≤ b + c) : a = (a ⊓ b) + (a ⊓ c) := by
  refine le_antisymm ?_ ?_
  · calc a = (b + c) ⊓ a := (inf_eq_right.mpr hle).symm
      _ ≤ (b ⊓ a) + (c ⊓ a) := inf_add_le_add_inf hb hc ha
      _ = (a ⊓ b) + (a ⊓ c) := by rw [inf_comm b a, inf_comm c a]
  · have hab : |a ⊓ b| ≤ |b| := by
      rw [abs_of_nonneg (le_inf ha hb), abs_of_nonneg hb]; exact inf_le_right
    have hac : |a ⊓ c| ≤ |c| := by
      rw [abs_of_nonneg (le_inf ha hc), abs_of_nonneg hc]; exact inf_le_right
    rw [VectorLattice.add_eq_sup_of_disjoint_of_nonneg (le_inf ha hb) (le_inf ha hc)
      (disjoint_of_abs_le_left hab (disjoint_of_abs_le_right hac hbc))]
    exact sup_le inf_le_left inf_le_left

private lemma abs_inf_diff_le (y u : E) (hu : 0 ≤ u) : |(y⁺ ⊓ u) - (y⁻ ⊓ u)| ≤ u := by
  have hd : Disjoint (y⁺ ⊓ u) (y⁻ ⊓ u) :=
    (disjoint_iff_of_nonneg (le_inf (posPart_nonneg y) hu) (le_inf (negPart_nonneg y) hu)).mpr <|
      le_antisymm ((inf_le_inf inf_le_left inf_le_left).trans_eq (posPart_inf_negPart_eq_zero y))
        (le_inf (le_inf (posPart_nonneg y) hu) (le_inf (negPart_nonneg y) hu))
  calc |(y⁺ ⊓ u) - (y⁻ ⊓ u)| = (y⁺ ⊓ u) + (y⁻ ⊓ u) := by
        rw [abs_sub_eq_of_disjoint hd, abs_of_nonneg (le_inf (posPart_nonneg y) hu),
          abs_of_nonneg (le_inf (negPart_nonneg y) hu)]
    _ = (y⁺ ⊓ u) ⊔ (y⁻ ⊓ u) := VectorLattice.add_eq_sup_of_disjoint_of_nonneg
        (le_inf (posPart_nonneg y) hu) (le_inf (negPart_nonneg y) hu) hd
    _ ≤ u := sup_le inf_le_right inf_le_right

/-- **Fragment decomposition over disjoint sums**: when `Disjoint x₁ x₂`, an element `y : E` is a
fragment of `x₁ + x₂` if and only if `y = y₁ + y₂` for fragments `y₁ ⊑ x₁` and `y₂ ⊑ x₂`. -/
theorem isFragment_add_iff_of_disjoint {x₁ x₂ y : E} (hdisj : Disjoint x₁ x₂) :
    IsFragment y (x₁ + x₂) ↔
      ∃ y₁ y₂ : E, IsFragment y₁ x₁ ∧ IsFragment y₂ x₂ ∧ y = y₁ + y₂ := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hy_le : |y| ≤ |x₁| + |x₂| := hy.abs_le.trans_eq (abs_add_eq_of_disjoint hdisj)
    have hd_abs : Disjoint |x₁| |x₂| := disjoint_abs_left.mpr (disjoint_abs_right.mpr hdisj)
    have hp_eq := inf_le_split (posPart_nonneg y) (abs_nonneg x₁) (abs_nonneg x₂) hd_abs
      ((sup_le (le_abs_self y) (abs_nonneg y)).trans hy_le)
    have hn_eq := inf_le_split (negPart_nonneg y) (abs_nonneg x₁) (abs_nonneg x₂) hd_abs
      ((sup_le (neg_le_abs y) (abs_nonneg y)).trans hy_le)
    let y₁ : E := (y⁺ ⊓ |x₁|) - (y⁻ ⊓ |x₁|)
    let y₂ : E := (y⁺ ⊓ |x₂|) - (y⁻ ⊓ |x₂|)
    have hy_sum : y = y₁ + y₂ := by
      have hy0 : y = y⁺ - y⁻ := (posPart_sub_negPart y).symm
      rw [hy0, hp_eq, hn_eq]; dsimp only [y₁, y₂]; abel
    have hy₁_abs : |y₁| ≤ |x₁| := abs_inf_diff_le y |x₁| (abs_nonneg x₁)
    have hy₂_abs : |y₂| ≤ |x₂| := abs_inf_diff_le y |x₂| (abs_nonneg x₂)
    have hy₁₂_disj : Disjoint y₁ y₂ :=
      disjoint_of_abs_le_left hy₁_abs (disjoint_of_abs_le_right hy₂_abs hdisj)
    have hsub_disj : Disjoint (x₁ - y₁) (x₂ - y₂) := by
      have h₁ : |x₁ - y₁| ≤ |(|x₁| + |x₁|)| := by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg x₁) (abs_nonneg x₁)), sub_eq_add_neg]
        exact (abs_add_le _ _).trans ((abs_neg y₁).symm ▸ add_le_add_right hy₁_abs |x₁|)
      have h₂ : |x₂ - y₂| ≤ |(|x₂| + |x₂|)| := by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg x₂) (abs_nonneg x₂)), sub_eq_add_neg]
        exact (abs_add_le _ _).trans ((abs_neg y₂).symm ▸ add_le_add_right hy₂_abs |x₂|)
      exact disjoint_of_abs_le_left h₁ (disjoint_of_abs_le_right h₂
        (disjoint_add_left (disjoint_add_right hd_abs hd_abs) (disjoint_add_right hd_abs hd_abs)))
    have htot : Disjoint (y₁ + y₂) ((x₁ - y₁) + (x₂ - y₂)) := by
      rw [← hy_sum, show (x₁ - y₁) + (x₂ - y₂) = (x₁ + x₂) - y by rw [hy_sum]; abel]
      exact (isFragment_iff y (x₁ + x₂)).mp hy
    have hy₁_le : |y₁| ≤ |y₁ + y₂| :=
      (le_add_of_nonneg_right (abs_nonneg y₂)).trans_eq (abs_add_eq_of_disjoint hy₁₂_disj).symm
    have hy₂_le : |y₂| ≤ |y₁ + y₂| :=
      (le_add_of_nonneg_left (abs_nonneg y₁)).trans_eq (abs_add_eq_of_disjoint hy₁₂_disj).symm
    have hs₁_le : |x₁ - y₁| ≤ |(x₁ - y₁) + (x₂ - y₂)| :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans_eq (abs_add_eq_of_disjoint hsub_disj).symm
    have hs₂_le : |x₂ - y₂| ≤ |(x₁ - y₁) + (x₂ - y₂)| :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans_eq (abs_add_eq_of_disjoint hsub_disj).symm
    exact ⟨y₁, y₂,
      (isFragment_iff y₁ x₁).mpr
        (disjoint_of_abs_le_left hy₁_le (disjoint_of_abs_le_right hs₁_le htot)),
      (isFragment_iff y₂ x₂).mpr
        (disjoint_of_abs_le_left hy₂_le (disjoint_of_abs_le_right hs₂_le htot)),
      hy_sum⟩
  · rintro ⟨y₁, y₂, hy₁, hy₂, rfl⟩
    have hy₁_x : IsFragment y₁ (x₁ + x₂) := by
      rw [isFragment_iff, show (x₁ + x₂) - y₁ = (x₁ - y₁) + x₂ by abel]
      exact disjoint_add_right ((isFragment_iff y₁ x₁).mp hy₁)
        (disjoint_of_abs_le_left hy₁.abs_le hdisj)
    have hy₂_x : IsFragment y₂ (x₁ + x₂) := by
      rw [isFragment_iff, show (x₁ + x₂) - y₂ = x₁ + (x₂ - y₂) by abel]
      exact disjoint_add_right (disjoint_of_abs_le_left hy₂.abs_le hdisj.symm)
        ((isFragment_iff y₂ x₂).mp hy₂)
    exact hy₁_x.add_mem_of_disjoint hy₂_x
      (disjoint_of_abs_le_left hy₁.abs_le (disjoint_of_abs_le_right hy₂.abs_le hdisj))
end RieszDecomposition

section OrderBoundedSets
section PreorderSet
variable {E : Type*} [Preorder E]
/-- A subset `S : Set E` of a preordered type is *order bounded* if `S ⊆ Set.Icc a b`. -/
def IsOrderBoundedSet (S : Set E) : Prop := ∃ a b : E, S ⊆ Set.Icc a b

lemma isOrderBoundedSet_def (S : Set E) : IsOrderBoundedSet S = (∃ a b : E, S ⊆ Set.Icc a b) := rfl

@[simp, grind =] lemma isOrderBoundedSet_iff {S : Set E} :
    IsOrderBoundedSet S ↔ ∃ a b : E, S ⊆ Set.Icc a b := Iff.rfl

/-- Every order interval `Set.Icc a b` is order bounded. -/
theorem isOrderBoundedSet_Icc (a b : E) : IsOrderBoundedSet (Set.Icc a b) := ⟨a, b, Set.Subset.rfl⟩

/-- The empty set is order bounded in any nonempty preordered type. -/
theorem isOrderBoundedSet_empty [Nonempty E] : IsOrderBoundedSet (∅ : Set E) :=
  let ⟨a⟩ := ‹Nonempty E›; ⟨a, a, Set.empty_subset _⟩

/-- Every singleton is order bounded. -/
theorem isOrderBoundedSet_singleton (x : E) : IsOrderBoundedSet ({x} : Set E) :=
  ⟨x, x, Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩⟩

/-- Order boundedness of sets is hereditary under inclusion. -/
theorem IsOrderBoundedSet.subset {S T : Set E} (hT : IsOrderBoundedSet T) (hST : S ⊆ T) :
    IsOrderBoundedSet S := let ⟨a, b, hab⟩ := hT; ⟨a, b, hST.trans hab⟩
end PreorderSet

section LatticeSet
variable {E : Type*} [Lattice E]
/-- In a lattice, `IsOrderBoundedSet S` is equivalent to `BddBelow S ∧ BddAbove S`. -/
theorem isOrderBoundedSet_iff_bddBelow_and_bddAbove {S : Set E} :
    IsOrderBoundedSet S ↔ BddBelow S ∧ BddAbove S :=
  ⟨fun ⟨a, b, h⟩ ↦ ⟨⟨a, fun _ hx ↦ (h hx).1⟩, ⟨b, fun _ hx ↦ (h hx).2⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, fun _ hx ↦ ⟨ha hx, hb hx⟩⟩⟩

/-- Binary unions of order-bounded sets in a lattice are order bounded. -/
theorem IsOrderBoundedSet.union {S T : Set E} (hS : IsOrderBoundedSet S)
    (hT : IsOrderBoundedSet T) : IsOrderBoundedSet (S ∪ T) :=
  let ⟨a₁, b₁, h₁⟩ := hS; let ⟨a₂, b₂, h₂⟩ := hT
  ⟨a₁ ⊓ a₂, b₁ ⊔ b₂, fun _ hx ↦ hx.elim
    (fun hx ↦ ⟨inf_le_of_left_le (h₁ hx).1, le_sup_of_le_left (h₁ hx).2⟩)
    (fun hx ↦ ⟨inf_le_of_right_le (h₂ hx).1, le_sup_of_le_right (h₂ hx).2⟩)⟩

/-- Finite indexed unions of order-bounded sets in a nonempty lattice are order bounded. -/
theorem IsOrderBoundedSet.biUnion_finset {ι : Type*} [Nonempty E] (s : Finset ι) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsOrderBoundedSet (f i)) : IsOrderBoundedSet (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
end LatticeSet

section OrderedGroupSet
variable {α E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
/-- Modulus characterization: `IsOrderBoundedSet S ↔ ∃ u ≥ 0, ∀ x ∈ S, |x| ≤ u`. -/
theorem isOrderBoundedSet_iff_exists_abs_le {S : Set E} :
    IsOrderBoundedSet S ↔ ∃ u : E, 0 ≤ u ∧ ∀ x ∈ S, |x| ≤ u :=
  ⟨fun ⟨a, b, hab⟩ ↦ ⟨|a| ⊔ |b|, le_sup_of_le_left (abs_nonneg a), fun _ hx ↦
    abs_le'.mpr ⟨(hab hx).2.trans ((le_abs_self b).trans le_sup_right),
      (neg_le_neg (hab hx).1).trans ((le_abs_self (-a)).trans ((abs_neg a).le.trans le_sup_left))⟩⟩,
   fun ⟨u, _, hu⟩ ↦ ⟨-u, u, fun x hx ↦
    ⟨neg_le.mp (abs_le'.mp (hu x hx)).2, (abs_le'.mp (hu x hx)).1⟩⟩⟩

/-- Pointwise modulus domination transfers order boundedness along an image. -/
theorem IsOrderBoundedSet.image_of_abs_le {S : Set α} {f g : α → E}
    (hg : IsOrderBoundedSet (g '' S)) (hle : ∀ x ∈ S, |f x| ≤ |g x|) :
    IsOrderBoundedSet (f '' S) :=
  let ⟨u, hu0, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hg
  isOrderBoundedSet_iff_exists_abs_le.mpr
    ⟨u, hu0, by rintro _ ⟨x, hx, rfl⟩; exact (hle x hx).trans (hu (g x) ⟨x, hx, rfl⟩)⟩

/-- Pointwise sum of maps with order-bounded images on `S` has an order-bounded image on `S`. -/
theorem IsOrderBoundedSet.add {S : Set α} {f g : α → E}
    (hf : IsOrderBoundedSet (f '' S)) (hg : IsOrderBoundedSet (g '' S)) :
    IsOrderBoundedSet ((fun x ↦ f x + g x) '' S) :=
  let ⟨u, hu0, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hf
  let ⟨v, hv0, hv⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hg
  isOrderBoundedSet_iff_exists_abs_le.mpr ⟨u + v, add_nonneg hu0 hv0, by
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_add_le (f x) (g x)).trans (add_le_add (hu _ ⟨x, hx, rfl⟩) (hv _ ⟨x, hx, rfl⟩))⟩

/-- Negating a map preserves order boundedness of its image on `S`. -/
theorem IsOrderBoundedSet.neg {S : Set α} {f : α → E} (hf : IsOrderBoundedSet (f '' S)) :
    IsOrderBoundedSet ((fun x ↦ -f x) '' S) := hf.image_of_abs_le fun x _ ↦ (abs_neg (f x)).le

/-- `ℕ`-scaling preserves order boundedness of images on `S`. -/
theorem IsOrderBoundedSet.nsmul {S : Set α} {f : α → E} (n : ℕ) (hf : IsOrderBoundedSet (f '' S)) :
    IsOrderBoundedSet ((fun x ↦ n • f x) '' S) := by
  induction n with
  | zero => exact ⟨0, 0, by rintro _ ⟨_, _, rfl⟩; simp⟩
  | succ k ih => exact (funext fun x ↦ succ_nsmul (f x) k) ▸ ih.add hf

/-- `ℤ`-scaling preserves order boundedness of images on `S`. -/
theorem IsOrderBoundedSet.zsmul {S : Set α} {f : α → E} (z : ℤ) (hf : IsOrderBoundedSet (f '' S)) :
    IsOrderBoundedSet ((fun x ↦ z • f x) '' S) := by
  cases z with
  | ofNat n => exact (funext fun x ↦ natCast_zsmul (f x) n) ▸ hf.nsmul n
  | negSucc n => exact (funext fun x ↦ negSucc_zsmul (f x) n) ▸ (hf.nsmul (n + 1)).neg

/-- Real scalar multiplication preserves order boundedness of images on `S`. -/
theorem IsOrderBoundedSet.smul [Module ℝ E] [PosSMulMono ℝ E] {S : Set α} {f : α → E} (r : ℝ)
    (hf : IsOrderBoundedSet (f '' S)) : IsOrderBoundedSet ((fun x ↦ r • f x) '' S) :=
  let ⟨u, hu0, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hf
  isOrderBoundedSet_iff_exists_abs_le.mpr ⟨|r| • u, smul_nonneg (abs_nonneg r) hu0, by
    rintro _ ⟨x, hx, rfl⟩
    exact (VectorLattice.abs_smul r (f x)).trans_le
      (smul_le_smul_of_nonneg_left (hu _ ⟨x, hx, rfl⟩) (abs_nonneg r))⟩
end OrderedGroupSet

/-- A map `T : E → F` is *order bounded* if it maps order-bounded sets to order-bounded sets. -/
def IsOrderBounded {E F : Type*} [Preorder E] [Preorder F] (T : E → F) : Prop :=
  ∀ ⦃S : Set E⦄, IsOrderBoundedSet S → IsOrderBoundedSet (T '' S)

lemma isOrderBounded_def {E F : Type*} [Preorder E] [Preorder F] (T : E → F) :
    IsOrderBounded T = (∀ ⦃S : Set E⦄, IsOrderBoundedSet S → IsOrderBoundedSet (T '' S)) := rfl

@[simp, grind =] lemma isOrderBounded_iff {E F : Type*} [Preorder E] [Preorder F] {T : E → F} :
    IsOrderBounded T ↔ ∀ ⦃S : Set E⦄, IsOrderBoundedSet S → IsOrderBoundedSet (T '' S) := Iff.rfl

/-- Symmetric interval criterion for `IsOrderBounded`. -/
theorem isOrderBounded_iff_Icc_neg_self {E F : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Preorder F] {T : E → F} :
    IsOrderBounded T ↔ ∀ ⦃e : E⦄, 0 ≤ e → IsOrderBoundedSet (T '' Set.Icc (-e) e) :=
  ⟨fun hT e _ ↦ hT (isOrderBoundedSet_Icc (-e) e), fun h _ hS ↦
    let ⟨_, he0, he⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hS
    (h he0).subset
      (Set.image_mono fun x hx ↦ ⟨neg_le.mp (abs_le'.mp (he x hx)).2, (abs_le'.mp (he x hx)).1⟩)⟩

/-- The zero map is order bounded. -/
theorem isOrderBounded_zero {E F : Type*} [Preorder E] [Preorder F] [Zero F] :
    IsOrderBounded (0 : E → F) := fun _ _ ↦ ⟨0, 0, by rintro _ ⟨_, _, rfl⟩; exact ⟨le_rfl, le_rfl⟩⟩

/-- Composition of order-bounded maps is order bounded. -/
theorem IsOrderBounded.comp {E F G : Type*} [Preorder E] [Preorder F] [Preorder G]
    {S : F → G} {T : E → F} (hS : IsOrderBounded S) (hT : IsOrderBounded T) :
    IsOrderBounded (S ∘ T) := fun A hA ↦ by rw [Set.image_comp]; exact hS (hT hA)

section OrderedMapCodomain
variable {E F : Type*} [Preorder E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
/-- Pointwise sums of order-bounded maps are order bounded. -/
theorem IsOrderBounded.add {S T : E → F} (hS : IsOrderBounded S) (hT : IsOrderBounded T) :
    IsOrderBounded (S + T) := fun _ hA ↦ (hS hA).add (hT hA)

/-- Pointwise negation preserves `IsOrderBounded`. -/
theorem IsOrderBounded.neg {T : E → F} (hT : IsOrderBounded T) : IsOrderBounded (-T) :=
  fun _ hA ↦ (hT hA).neg

/-- Pointwise differences of order-bounded maps are order bounded. -/
theorem IsOrderBounded.sub {S T : E → F} (hS : IsOrderBounded S) (hT : IsOrderBounded T) :
    IsOrderBounded (S - T) := sub_eq_add_neg S T ▸ hS.add hT.neg

/-- `ℕ`-scaling preserves `IsOrderBounded`. -/
theorem IsOrderBounded.nsmul {T : E → F} (n : ℕ) (hT : IsOrderBounded T) :
    IsOrderBounded (n • T) := fun _ hA ↦ (hT hA).nsmul n

/-- `ℤ`-scaling preserves `IsOrderBounded`. -/
theorem IsOrderBounded.zsmul {T : E → F} (z : ℤ) (hT : IsOrderBounded T) :
    IsOrderBounded (z • T) := fun _ hA ↦ (hT hA).zsmul z

/-- Real scalar multiplication preserves `IsOrderBounded`. -/
theorem IsOrderBounded.smul [Module ℝ F] [PosSMulMono ℝ F] {T : E → F} (r : ℝ)
    (hT : IsOrderBounded T) : IsOrderBounded (r • T) := fun _ hA ↦ (hT hA).smul r
end OrderedMapCodomain

section LaterallyBounded
variable {E F : Type*} [AddCommGroup E] [Lattice E]
/-- A map `T : E → F` is *laterally-to-order bounded* if `T '' F_x` is order bounded for all `x`. -/
def IsLaterallyOrderBounded [Preorder F] (T : E → F) : Prop :=
  ∀ x : E, IsOrderBoundedSet (T '' {y : E | IsFragment y x})

lemma isLaterallyOrderBounded_def [Preorder F] (T : E → F) :
    IsLaterallyOrderBounded T = (∀ x : E, IsOrderBoundedSet (T '' {y : E | IsFragment y x})) := rfl

@[simp, grind =] lemma isLaterallyOrderBounded_iff [Preorder F] {T : E → F} :
    IsLaterallyOrderBounded T ↔ ∀ x : E, IsOrderBoundedSet (T '' {y : E | IsFragment y x}) :=
  Iff.rfl

/-- Every order-bounded map on a lattice-ordered abelian group is laterally-to-order bounded. -/
theorem IsOrderBounded.toIsLaterallyOrderBounded [IsOrderedAddMonoid E] [Preorder F] {T : E → F}
    (hT : IsOrderBounded T) : IsLaterallyOrderBounded T := fun x ↦
  hT (isOrderBoundedSet_iff_exists_abs_le.mpr ⟨|x|, abs_nonneg x, fun _ hy ↦ hy.abs_le⟩)

/-- The zero map is laterally-to-order bounded. -/
theorem isLaterallyOrderBounded_zero [Preorder F] [Zero F] : IsLaterallyOrderBounded (0 : E → F) :=
  fun _ ↦ ⟨0, 0, by rintro _ ⟨_, _, rfl⟩; exact ⟨le_rfl, le_rfl⟩⟩

section Algebra
variable [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
/-- Pointwise sums of laterally-to-order bounded maps are laterally-to-order bounded. -/
theorem IsLaterallyOrderBounded.add {S T : E → F} (hS : IsLaterallyOrderBounded S)
    (hT : IsLaterallyOrderBounded T) : IsLaterallyOrderBounded (S + T) := fun x ↦ (hS x).add (hT x)

/-- Pointwise negation preserves `IsLaterallyOrderBounded`. -/
theorem IsLaterallyOrderBounded.neg {T : E → F} (hT : IsLaterallyOrderBounded T) :
    IsLaterallyOrderBounded (-T) := fun x ↦ (hT x).neg

/-- Pointwise differences of laterally-to-order bounded maps are laterally-to-order bounded. -/
theorem IsLaterallyOrderBounded.sub {S T : E → F} (hS : IsLaterallyOrderBounded S)
    (hT : IsLaterallyOrderBounded T) : IsLaterallyOrderBounded (S - T) :=
  sub_eq_add_neg S T ▸ hS.add hT.neg

/-- `ℕ`-scaling preserves `IsLaterallyOrderBounded`. -/
theorem IsLaterallyOrderBounded.nsmul {T : E → F} (n : ℕ) (hT : IsLaterallyOrderBounded T) :
    IsLaterallyOrderBounded (n • T) := fun x ↦ (hT x).nsmul n

/-- `ℤ`-scaling preserves `IsLaterallyOrderBounded`. -/
theorem IsLaterallyOrderBounded.zsmul {T : E → F} (z : ℤ) (hT : IsLaterallyOrderBounded T) :
    IsLaterallyOrderBounded (z • T) := fun x ↦ (hT x).zsmul z

/-- Real scalar multiplication preserves `IsLaterallyOrderBounded`. -/
theorem IsLaterallyOrderBounded.smul [Module ℝ F] [PosSMulMono ℝ F] {T : E → F} (r : ℝ)
    (hT : IsLaterallyOrderBounded T) : IsLaterallyOrderBounded (r • T) := fun x ↦ (hT x).smul r
end Algebra
end LaterallyBounded
end OrderBoundedSets

/-! ### Section 2: Order Continuity of Band Projections, Lateral Convergence, and Continuity -/

section BandProjOrderContinuity
variable {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Band projections preserve order convergence of nets. -/
theorem OrderTendsto.bandProj {B : Submodule ℝ E} (hB : IsProjectionBand B) {x : Γ → E} {a : E}
    (hx : OrderTendsto x a) :
    OrderTendsto (fun α ↦ VectorLattice.bandProj B hB (x α)) (VectorLattice.bandProj B hB a) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [← map_sub]
  exact (isFragment_bandProj B hB (x α - a)).abs_le.trans (hα₀ α hα)

/-- Every band projection `bandProj B hB` on a real vector lattice is order continuous. -/
theorem IsOrderContinuous.bandProj {B : Submodule ℝ E} (hB : IsProjectionBand B) :
    IsOrderContinuous (VectorLattice.bandProj B hB) :=
  isOrderContinuous_iff.mpr fun _ _ _ _ _ _ hx ↦ OrderTendsto.bandProj hB hx
end BandProjOrderContinuity

section LateralConvergence
section Defs
variable {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
/-- A net `x : Γ → E` *laterally converges* to `a` if `x α ⊑ x β ⊑ a` (`α ≤ β`) and `x →^{o} a`. -/
def LateralTendsto (x : Γ → E) (a : E) : Prop :=
  (∀ ⦃α β : Γ⦄, α ≤ β → IsFragment (x α) (x β)) ∧ (∀ α : Γ, IsFragment (x α) a) ∧ OrderTendsto x a

lemma lateralTendsto_def (x : Γ → E) (a : E) :
    LateralTendsto x a = ((∀ ⦃α β : Γ⦄, α ≤ β → IsFragment (x α) (x β)) ∧
      (∀ α : Γ, IsFragment (x α) a) ∧ OrderTendsto x a) := rfl

@[simp, grind =] lemma lateralTendsto_iff {x : Γ → E} {a : E} :
    LateralTendsto x a ↔ (∀ ⦃α β : Γ⦄, α ≤ β → IsFragment (x α) (x β)) ∧
      (∀ α : Γ, IsFragment (x α) a) ∧ OrderTendsto x a := Iff.rfl

/-- Fragment monotonicity of a laterally convergent net. -/
theorem LateralTendsto.isFragment_mono {x : Γ → E} {a : E} (h : LateralTendsto x a) {α β : Γ}
    (hαβ : α ≤ β) : IsFragment (x α) (x β) := h.1 hαβ

/-- Every term of a net laterally converging to `a` is a fragment of `a`. -/
theorem LateralTendsto.isFragment_limit {x : Γ → E} {a : E} (h : LateralTendsto x a) (α : Γ) :
    IsFragment (x α) a := h.2.1 α

/-- Lateral convergence implies order convergence. -/
theorem LateralTendsto.orderTendsto {x : Γ → E} {a : E} (h : LateralTendsto x a) :
    OrderTendsto x a := h.2.2

/-- A constant net on a nonempty preorder laterally converges to its value. -/
theorem lateralTendsto_const [Nonempty Γ] [IsOrderedAddMonoid E] (a : E) :
    LateralTendsto (fun _ : Γ ↦ a) a :=
  ⟨fun _ _ _ ↦ isFragment_self a, fun _ ↦ isFragment_self a, orderTendsto_const a⟩
end Defs

universe u v
section Continuity
variable {E : Type u} {F : Type v} [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F]
/-- A map `f : E → F` is *laterally continuous* if it sends laterally convergent nets indexed in
`Type u` to order-convergent nets. -/
def IsLaterallyContinuous (f : E → F) : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (a : E),
    LateralTendsto x a → OrderTendsto (f ∘ x) (f a)

lemma isLaterallyContinuous_def (f : E → F) : IsLaterallyContinuous f =
    (∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (a : E),
      LateralTendsto x a → OrderTendsto (f ∘ x) (f a)) := rfl

@[simp, grind =] lemma isLaterallyContinuous_iff {f : E → F} : IsLaterallyContinuous f ↔
    ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (a : E),
      LateralTendsto x a → OrderTendsto (f ∘ x) (f a) := Iff.rfl

/-- Every order-continuous map is laterally continuous. -/
theorem IsOrderContinuous.toIsLaterallyContinuous {f : E → F} (hf : IsOrderContinuous f) :
    IsLaterallyContinuous f :=
  fun _ _ _ _ x a hx ↦ isOrderContinuous_iff.mp hf x a hx.orderTendsto
end Continuity
end LateralConvergence

/-! ### Section 3: Orthogonally Additive Operators -/

section OrthogonallyAdditive
variable {E V : Type*} [AddCommGroup E] [Lattice E] [AddCommGroup V]
/-- A map `T : E → V` is *orthogonally additive* if `T (x + y) = T x + T y` when `Disjoint x y`. -/
def IsOrthogonallyAdditive (T : E → V) : Prop := ∀ ⦃x y : E⦄, Disjoint x y → T (x + y) = T x + T y

lemma isOrthogonallyAdditive_def (T : E → V) :
    IsOrthogonallyAdditive T = (∀ ⦃x y : E⦄, Disjoint x y → T (x + y) = T x + T y) := rfl

@[simp, grind =] lemma isOrthogonallyAdditive_iff {T : E → V} :
    IsOrthogonallyAdditive T ↔ ∀ ⦃x y : E⦄, Disjoint x y → T (x + y) = T x + T y := Iff.rfl

/-- Additivity of an orthogonally additive map on disjoint elements. -/
theorem IsOrthogonallyAdditive.map_add_of_disjoint {T : E → V} (hT : IsOrthogonallyAdditive T)
    {x y : E} (h : Disjoint x y) : T (x + y) = T x + T y := hT h

/-- If `y ⊑ x`, an orthogonally additive map satisfies `T (x - y) = T x - T y`. -/
theorem IsOrthogonallyAdditive.map_sub_of_isFragment {T : E → V} (hT : IsOrthogonallyAdditive T)
    {y x : E} (hy : IsFragment y x) : T (x - y) = T x - T y :=
  eq_sub_of_add_eq'
    ((congrArg T (add_sub_cancel y x).symm).trans (hT ((isFragment_iff y x).mp hy))).symm

/-- Precomposing an orthogonally additive map with negation yields an orthogonally additive map. -/
theorem IsOrthogonallyAdditive.comp_neg {T : E → V} (hT : IsOrthogonallyAdditive T) :
    IsOrthogonallyAdditive (fun x : E ↦ T (-x)) := fun x y hxy ↦ by
  dsimp only; rw [show -(x + y) = -x + -y by abel]
  exact hT (disjoint_neg_left.mpr (disjoint_neg_right.mpr hxy))

/-- Every additive homomorphism `E →+ V` is orthogonally additive. -/
theorem IsOrthogonallyAdditive.of_addMonoidHom (T : E →+ V) :
    IsOrthogonallyAdditive (T : E → V) := fun x y _ ↦ T.map_add x y

/-- Every real-linear map `E →ₗ[ℝ] V` is orthogonally additive. -/
theorem IsOrthogonallyAdditive.of_linearMap [Module ℝ E] [Module ℝ V] (T : E →ₗ[ℝ] V) :
    IsOrthogonallyAdditive (T : E → V) := fun x y _ ↦ T.map_add x y

/-- The zero map is orthogonally additive. -/
theorem isOrthogonallyAdditive_zero : IsOrthogonallyAdditive (0 : E → V) :=
  fun _ _ _ ↦ (add_zero 0).symm

/-- Pointwise sums of orthogonally additive maps are orthogonally additive. -/
theorem IsOrthogonallyAdditive.add {S T : E → V} (hS : IsOrthogonallyAdditive S)
    (hT : IsOrthogonallyAdditive T) : IsOrthogonallyAdditive (S + T) := fun _ _ hxy ↦ by
  simp only [Pi.add_apply, hS hxy, hT hxy]; abel

/-- Pointwise negation preserves orthogonal additivity. -/
theorem IsOrthogonallyAdditive.neg {T : E → V} (hT : IsOrthogonallyAdditive T) :
    IsOrthogonallyAdditive (-T) := fun _ _ hxy ↦ by simp only [Pi.neg_apply, hT hxy]; abel

/-- Pointwise differences of orthogonally additive maps are orthogonally additive. -/
theorem IsOrthogonallyAdditive.sub {S T : E → V} (hS : IsOrthogonallyAdditive S)
    (hT : IsOrthogonallyAdditive T) : IsOrthogonallyAdditive (S - T) :=
  sub_eq_add_neg S T ▸ hS.add hT.neg

/-- Scalar multiplication by any distributive action preserves orthogonal additivity. -/
theorem IsOrthogonallyAdditive.smul {R : Type*} [DistribSMul R V] {T : E → V} (r : R)
    (hT : IsOrthogonallyAdditive T) : IsOrthogonallyAdditive (r • T) := fun _ _ hxy ↦ by
  simp only [Pi.smul_apply, hT hxy, smul_add]

section OrderedDomain
variable [IsOrderedAddMonoid E]
/-- Every orthogonally additive operator maps `0` to `0`. -/
theorem IsOrthogonallyAdditive.map_zero {T : E → V} (hT : IsOrthogonallyAdditive T) : T 0 = 0 := by
  have h := hT (disjoint_zero_left (0 : E)); rw [add_zero] at h; exact left_eq_add.mp h

/-- Jordan decomposition identity for orthogonally additive maps: `T x = T x⁺ + T (-x⁻)`. -/
theorem IsOrthogonallyAdditive.map_posPart_add_negPart {T : E → V} (hT : IsOrthogonallyAdditive T)
    (x : E) : T x = T x⁺ + T (-x⁻) := by
  conv_lhs => rw [← posPart_sub_negPart x, sub_eq_add_neg]
  exact hT (disjoint_neg_right.mpr (disjoint_posPart_negPart x))

/-- Finite additivity of an orthogonally additive map on pairwise disjoint families. -/
theorem IsOrthogonallyAdditive.map_sum {ι : Type*} {T : E → V} (hT : IsOrthogonallyAdditive T)
    (s : Finset ι) (f : ι → E) (hdisj : (s : Set ι).Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hT.map_zero]
  | @insert a s ha ih =>
    have hsum_disj : Disjoint (f a) (∑ i ∈ s, f i) := by
      have hmem : ∀ i ∈ s, Disjoint (f a) (f i) := fun i hi ↦
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun hEq ↦ ha (hEq ▸ hi))
      clear ih hdisj ha
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact disjoint_zero_right (f a)
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact disjoint_add_right (hmem b (Finset.mem_insert_self b t))
          (iht fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hT hsum_disj,
      ih (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- Precomposing with a band projection preserves orthogonal additivity. -/
theorem IsOrthogonallyAdditive.comp_bandProj [Module ℝ E] [PosSMulMono ℝ E] {B : Submodule ℝ E}
    (hB : IsProjectionBand B) {T : E → V} (hT : IsOrthogonallyAdditive T) :
    IsOrthogonallyAdditive (fun x : E ↦ T (bandProj B hB x)) := fun x y hxy ↦ by
  dsimp only; rw [map_add (bandProj B hB) x y]; exact hT (hxy.map_bandProj hB)
end OrderedDomain

/-- On a linearly ordered abelian group, `T : L → V` is orthogonally additive iff `T 0 = 0`. -/
theorem isOrthogonallyAdditive_of_linearOrder_iff {L : Type*} [AddCommGroup L] [LinearOrder L]
    [IsOrderedAddMonoid L] {T : L → V} : IsOrthogonallyAdditive T ↔ T 0 = 0 := by
  refine ⟨IsOrthogonallyAdditive.map_zero, fun h0 x y hxy ↦ ?_⟩
  have hmin := (disjoint_iff x y).mp hxy
  rcases min_choice |x| |y| with h | h
  · rw [abs_eq_zero.mp (h.symm.trans hmin), zero_add, h0, zero_add]
  · rw [abs_eq_zero.mp (h.symm.trans hmin), add_zero, h0, add_zero]

/-- A map `T : ℝ → V` into an abelian group is orthogonally additive if and only if `T 0 = 0`. -/
theorem isOrthogonallyAdditive_real_iff {T : ℝ → V} : IsOrthogonallyAdditive T ↔ T 0 = 0 :=
  isOrthogonallyAdditive_of_linearOrder_iff
end OrthogonallyAdditive

/-! ### Section 4: Bundled Spaces `OrthogonallyAdditiveMap`, `PopovMap`, and `UrysonMap` -/

/-- Bundled orthogonally additive operators $O(E, F)$. -/
structure OrthogonallyAdditiveMap (E F : Type*) [AddCommGroup E] [Lattice E] [AddCommGroup F] where
  /-- Underlying function `E → F`. -/ toFun : E → F
  /-- Proof that `toFun` is additive on disjoint elements. -/
  map_add_of_disjoint' : IsOrthogonallyAdditive toFun

namespace OrthogonallyAdditiveMap
section Basic
variable {E F : Type*} [AddCommGroup E] [Lattice E] [AddCommGroup F]
instance instFunLike : FunLike (OrthogonallyAdditiveMap E F) E F where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {S T : OrthogonallyAdditiveMap E F} (h : ∀ x, S x = T x) : S = T :=
  DFunLike.ext S T h

@[simp, grind =] lemma toFun_eq_coe (T : OrthogonallyAdditiveMap E F) : T.toFun = T := rfl

@[simp, grind =] lemma coe_mk (f : E → F) (hf) : ⇑(mk f hf) = f := rfl

@[simp, grind =] lemma mk_apply (f : E → F) (hf) (x : E) : mk f hf x = f x := rfl

/-- Underlying `IsOrthogonallyAdditive` proof for `T : OrthogonallyAdditiveMap E F`. -/
theorem isOrthogonallyAdditive (T : OrthogonallyAdditiveMap E F) :
    IsOrthogonallyAdditive (T : E → F) := T.map_add_of_disjoint'

/-- Disjoint additivity of a bundled `OrthogonallyAdditiveMap`. -/
theorem map_add_of_disjoint (T : OrthogonallyAdditiveMap E F) {x y : E} (h : Disjoint x y) :
    T (x + y) = T x + T y := T.map_add_of_disjoint' h

@[simp] lemma map_zero [IsOrderedAddMonoid E] (T : OrthogonallyAdditiveMap E F) : T 0 = 0 :=
  T.isOrthogonallyAdditive.map_zero

instance instZero : Zero (OrthogonallyAdditiveMap E F) := ⟨⟨0, isOrthogonallyAdditive_zero⟩⟩

instance instAdd : Add (OrthogonallyAdditiveMap E F) :=
  ⟨fun S T ↦ ⟨S + T, S.map_add_of_disjoint'.add T.map_add_of_disjoint'⟩⟩

instance instNeg : Neg (OrthogonallyAdditiveMap E F) := ⟨fun T ↦ ⟨-T, T.map_add_of_disjoint'.neg⟩⟩

instance instSub : Sub (OrthogonallyAdditiveMap E F) :=
  ⟨fun S T ↦ ⟨S - T, S.map_add_of_disjoint'.sub T.map_add_of_disjoint'⟩⟩

instance instSMul {R : Type*} [DistribSMul R F] : SMul R (OrthogonallyAdditiveMap E F) :=
  ⟨fun r T ↦ ⟨r • ⇑T, T.map_add_of_disjoint'.smul r⟩⟩

@[simp, grind =] lemma coe_zero : ⇑(0 : OrthogonallyAdditiveMap E F) = 0 := rfl

@[simp, grind =] lemma zero_apply (x : E) : (0 : OrthogonallyAdditiveMap E F) x = 0 := rfl

@[simp, grind =] lemma coe_add (S T : OrthogonallyAdditiveMap E F) : ⇑(S + T) = S + T := rfl

@[simp, grind =] lemma add_apply (S T : OrthogonallyAdditiveMap E F) (x : E) :
    (S + T) x = S x + T x := rfl

@[simp, grind =] lemma coe_neg (T : OrthogonallyAdditiveMap E F) : ⇑(-T) = -T := rfl

@[simp, grind =] lemma neg_apply (T : OrthogonallyAdditiveMap E F) (x : E) : (-T) x = -T x := rfl

@[simp, grind =] lemma coe_sub (S T : OrthogonallyAdditiveMap E F) : ⇑(S - T) = S - T := rfl

@[simp, grind =] lemma sub_apply (S T : OrthogonallyAdditiveMap E F) (x : E) :
    (S - T) x = S x - T x := rfl

@[simp, grind =] lemma coe_smul {R : Type*} [DistribSMul R F]
    (r : R) (T : OrthogonallyAdditiveMap E F) : ⇑(r • T) = r • ⇑T := rfl

@[simp, grind =] lemma smul_apply {R : Type*} [DistribSMul R F]
    (r : R) (T : OrthogonallyAdditiveMap E F) (x : E) : (r • T) x = r • T x := rfl

instance instInhabited : Inhabited (OrthogonallyAdditiveMap E F) := ⟨0⟩

instance instAddCommGroup : AddCommGroup (OrthogonallyAdditiveMap E F) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {R : Type*} [Semiring R] [Module R F] :
    Module R (OrthogonallyAdditiveMap E F) :=
  DFunLike.coe_injective.module R ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
end Basic

section Order
variable {E F : Type*} [AddCommGroup E] [Lattice E] [AddCommGroup F] [PartialOrder F]
/-- Explicit pointwise `PartialOrder` witness on `OrthogonallyAdditiveMap E F`. -/
@[instance_reducible] def oaoPartialOrder : PartialOrder (OrthogonallyAdditiveMap E F) where
  le S T := ∀ x : E, S x ≤ T x; le_refl _ _ := le_rfl; le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)

instance instPartialOrder : PartialOrder (OrthogonallyAdditiveMap E F) := oaoPartialOrder

@[simp, grind =] lemma le_def {S T : OrthogonallyAdditiveMap E F} : S ≤ T ↔ ∀ x : E, S x ≤ T x :=
  Iff.rfl

lemma nonneg_iff {T : OrthogonallyAdditiveMap E F} : 0 ≤ T ↔ ∀ x : E, 0 ≤ T x := Iff.rfl

instance instIsOrderedAddMonoid [IsOrderedAddMonoid F] :
    IsOrderedAddMonoid (OrthogonallyAdditiveMap E F) where
  add_le_add_left _ _ h U x := add_le_add_left (h x) (U x)

instance instPosSMulMono [Module ℝ F] [PosSMulMono ℝ F] :
    PosSMulMono ℝ (OrthogonallyAdditiveMap E F) :=
  ⟨fun _ hr _ _ h x ↦ smul_le_smul_of_nonneg_left (h x) hr⟩
end Order
end OrthogonallyAdditiveMap

/-- Bundled Popov operators $P(E, F)$: laterally-to-order bounded orthogonally additive maps. -/
structure PopovMap (E F : Type*) [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F] where
  /-- Underlying function `E → F`. -/ toFun : E → F
  /-- Proof that `toFun` is additive on disjoint elements. -/
  map_add_of_disjoint' : IsOrthogonallyAdditive toFun
  /-- Proof that `toFun` maps every fragment set `{y | IsFragment y x}` to an order-bounded set. -/
  isLaterallyOrderBounded' : IsLaterallyOrderBounded toFun

namespace PopovMap
variable {E F : Type*} [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F]
instance instFunLike : FunLike (PopovMap E F) E F where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {S T : PopovMap E F} (h : ∀ x, S x = T x) : S = T := DFunLike.ext S T h

@[simp, grind =] lemma toFun_eq_coe (T : PopovMap E F) : T.toFun = T := rfl

@[simp, grind =] lemma coe_mk (f : E → F) (h₁ h₂) : ⇑(mk f h₁ h₂) = f := rfl

@[simp, grind =] lemma mk_apply (f : E → F) (h₁ h₂) (x : E) : mk f h₁ h₂ x = f x := rfl

/-- Underlying `IsOrthogonallyAdditive` proof for `T : PopovMap E F`. -/
theorem isOrthogonallyAdditive (T : PopovMap E F) : IsOrthogonallyAdditive (T : E → F) :=
  T.map_add_of_disjoint'

/-- Underlying `IsLaterallyOrderBounded` proof for `T : PopovMap E F`. -/
theorem isLaterallyOrderBounded (T : PopovMap E F) : IsLaterallyOrderBounded (T : E → F) :=
  T.isLaterallyOrderBounded'

/-- Disjoint additivity of a bundled `PopovMap`. -/
theorem map_add_of_disjoint (T : PopovMap E F) {x y : E} (h : Disjoint x y) :
    T (x + y) = T x + T y := T.map_add_of_disjoint' h

@[simp] lemma map_zero [IsOrderedAddMonoid E] (T : PopovMap E F) : T 0 = 0 :=
  T.isOrthogonallyAdditive.map_zero

instance instZero : Zero (PopovMap E F) :=
  ⟨⟨0, isOrthogonallyAdditive_zero, isLaterallyOrderBounded_zero⟩⟩

instance instInhabited : Inhabited (PopovMap E F) := ⟨0⟩

/-- Explicit pointwise `PartialOrder` witness on `PopovMap E F`. -/
@[instance_reducible] def popovPartialOrder : PartialOrder (PopovMap E F) where
  le S T := ∀ x : E, S x ≤ T x; le_refl _ _ := le_rfl; le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)

instance instPartialOrder : PartialOrder (PopovMap E F) := popovPartialOrder

@[simp, grind =] lemma coe_zero : ⇑(0 : PopovMap E F) = 0 := rfl

@[simp, grind =] lemma zero_apply (x : E) : (0 : PopovMap E F) x = 0 := rfl

@[simp, grind =] lemma le_def {S T : PopovMap E F} : S ≤ T ↔ ∀ x : E, S x ≤ T x := Iff.rfl

lemma nonneg_iff {T : PopovMap E F} : 0 ≤ T ↔ ∀ x : E, 0 ≤ T x := Iff.rfl

section OrderedCodomain
variable [IsOrderedAddMonoid F]
instance instAdd : Add (PopovMap E F) := ⟨fun S T ↦ ⟨S + T,
  S.map_add_of_disjoint'.add T.map_add_of_disjoint',
  S.isLaterallyOrderBounded'.add T.isLaterallyOrderBounded'⟩⟩

instance instNeg : Neg (PopovMap E F) :=
  ⟨fun T ↦ ⟨-T, T.map_add_of_disjoint'.neg, T.isLaterallyOrderBounded'.neg⟩⟩

instance instSub : Sub (PopovMap E F) := ⟨fun S T ↦ ⟨S - T,
  S.map_add_of_disjoint'.sub T.map_add_of_disjoint',
  S.isLaterallyOrderBounded'.sub T.isLaterallyOrderBounded'⟩⟩

instance instNSMul : SMul ℕ (PopovMap E F) :=
  ⟨fun n T ↦ ⟨n • ⇑T, T.map_add_of_disjoint'.smul n, T.isLaterallyOrderBounded'.nsmul n⟩⟩

instance instZSMul : SMul ℤ (PopovMap E F) :=
  ⟨fun z T ↦ ⟨z • ⇑T, T.map_add_of_disjoint'.smul z, T.isLaterallyOrderBounded'.zsmul z⟩⟩

instance instSMul [Module ℝ F] [PosSMulMono ℝ F] : SMul ℝ (PopovMap E F) :=
  ⟨fun r T ↦ ⟨r • ⇑T, T.map_add_of_disjoint'.smul r, T.isLaterallyOrderBounded'.smul r⟩⟩

@[simp, grind =] lemma coe_add (S T : PopovMap E F) : ⇑(S + T) = S + T := rfl

@[simp, grind =] lemma add_apply (S T : PopovMap E F) (x : E) : (S + T) x = S x + T x := rfl

@[simp, grind =] lemma coe_neg (T : PopovMap E F) : ⇑(-T) = -T := rfl

@[simp, grind =] lemma neg_apply (T : PopovMap E F) (x : E) : (-T) x = -T x := rfl

@[simp, grind =] lemma coe_sub (S T : PopovMap E F) : ⇑(S - T) = S - T := rfl

@[simp, grind =] lemma sub_apply (S T : PopovMap E F) (x : E) : (S - T) x = S x - T x := rfl

@[simp, grind =] lemma coe_smul [Module ℝ F] [PosSMulMono ℝ F] (r : ℝ) (T : PopovMap E F) :
    ⇑(r • T) = r • ⇑T := rfl

@[simp, grind =] lemma smul_apply [Module ℝ F] [PosSMulMono ℝ F] (r : ℝ) (T : PopovMap E F)
    (x : E) : (r • T) x = r • T x := rfl

instance instAddCommGroup : AddCommGroup (PopovMap E F) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule [Module ℝ F] [PosSMulMono ℝ F] : Module ℝ (PopovMap E F) :=
  DFunLike.coe_injective.module ℝ ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (PopovMap E F) where
  add_le_add_left _ _ h U x := add_le_add_left (h x) (U x)

instance instPosSMulMono [Module ℝ F] [PosSMulMono ℝ F] : PosSMulMono ℝ (PopovMap E F) :=
  ⟨fun _ hr _ _ h x ↦ smul_le_smul_of_nonneg_left (h x) hr⟩

section ModuleCodomain
variable [Module ℝ F] [PosSMulMono ℝ F]
/-- Canonical injective order-preserving real-linear embedding $P(E, F) \hookrightarrow O(E, F)$. -/
def toOrthogonallyAdditiveMap : PopovMap E F →ₗ[ℝ] OrthogonallyAdditiveMap E F where
  toFun T := ⟨T.toFun, T.map_add_of_disjoint'⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma toOrthogonallyAdditiveMap_def (T : PopovMap E F) :
    toOrthogonallyAdditiveMap T = ⟨T.toFun, T.map_add_of_disjoint'⟩ := rfl

@[simp, grind =] lemma coe_toOrthogonallyAdditiveMap (T : PopovMap E F) :
    ⇑(toOrthogonallyAdditiveMap T) = T := rfl

@[simp, grind =] lemma toOrthogonallyAdditiveMap_apply (T : PopovMap E F) (x : E) :
    toOrthogonallyAdditiveMap T x = T x := rfl

/-- `PopovMap.toOrthogonallyAdditiveMap` is injective. -/
theorem toOrthogonallyAdditiveMap_injective :
    Function.Injective (toOrthogonallyAdditiveMap (E := E) (F := F)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

@[grind =] lemma toOrthogonallyAdditiveMap_le_iff {S T : PopovMap E F} :
    toOrthogonallyAdditiveMap S ≤ toOrthogonallyAdditiveMap T ↔ S ≤ T := Iff.rfl
end ModuleCodomain
end OrderedCodomain
end PopovMap

/-- Bundled abstract Uryson operators $U(E, F)$: order-bounded orthogonally additive operators. -/
structure UrysonMap (E F : Type*) [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F] where
  /-- Underlying function `E → F`. -/ toFun : E → F
  /-- Proof that `toFun` is additive on disjoint elements. -/
  map_add_of_disjoint' : IsOrthogonallyAdditive toFun
  /-- Proof that `toFun` maps every order-bounded set in `E` to an order-bounded set in `F`. -/
  isOrderBounded' : IsOrderBounded toFun

namespace UrysonMap
variable {E F : Type*} [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F]
instance instFunLike : FunLike (UrysonMap E F) E F where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {S T : UrysonMap E F} (h : ∀ x, S x = T x) : S = T := DFunLike.ext S T h

@[simp, grind =] lemma toFun_eq_coe (T : UrysonMap E F) : T.toFun = T := rfl

@[simp, grind =] lemma coe_mk (f : E → F) (h₁ h₂) : ⇑(mk f h₁ h₂) = f := rfl

@[simp, grind =] lemma mk_apply (f : E → F) (h₁ h₂) (x : E) : mk f h₁ h₂ x = f x := rfl

/-- Underlying `IsOrthogonallyAdditive` proof for `T : UrysonMap E F`. -/
theorem isOrthogonallyAdditive (T : UrysonMap E F) : IsOrthogonallyAdditive (T : E → F) :=
  T.map_add_of_disjoint'

/-- Underlying `IsOrderBounded` proof for `T : UrysonMap E F`. -/
theorem isOrderBounded (T : UrysonMap E F) : IsOrderBounded (T : E → F) := T.isOrderBounded'

/-- Every bundled `UrysonMap` is laterally-to-order bounded. -/
theorem isLaterallyOrderBounded [IsOrderedAddMonoid E] (T : UrysonMap E F) :
    IsLaterallyOrderBounded (T : E → F) := T.isOrderBounded'.toIsLaterallyOrderBounded

/-- Disjoint additivity of a bundled `UrysonMap`. -/
theorem map_add_of_disjoint (T : UrysonMap E F) {x y : E} (h : Disjoint x y) :
    T (x + y) = T x + T y := T.map_add_of_disjoint' h

@[simp] lemma map_zero [IsOrderedAddMonoid E] (T : UrysonMap E F) : T 0 = 0 :=
  T.isOrthogonallyAdditive.map_zero

instance instZero : Zero (UrysonMap E F) := ⟨⟨0, isOrthogonallyAdditive_zero, isOrderBounded_zero⟩⟩

instance instInhabited : Inhabited (UrysonMap E F) := ⟨0⟩

/-- Explicit pointwise `PartialOrder` witness on `UrysonMap E F`. -/
@[instance_reducible] def urysonPartialOrder : PartialOrder (UrysonMap E F) where
  le S T := ∀ x : E, S x ≤ T x; le_refl _ _ := le_rfl; le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)

instance instPartialOrder : PartialOrder (UrysonMap E F) := urysonPartialOrder

@[simp, grind =] lemma coe_zero : ⇑(0 : UrysonMap E F) = 0 := rfl

@[simp, grind =] lemma zero_apply (x : E) : (0 : UrysonMap E F) x = 0 := rfl

@[simp, grind =] lemma le_def {S T : UrysonMap E F} : S ≤ T ↔ ∀ x : E, S x ≤ T x := Iff.rfl

lemma nonneg_iff {T : UrysonMap E F} : 0 ≤ T ↔ ∀ x : E, 0 ≤ T x := Iff.rfl

/-- Forgetful inclusion of `UrysonMap E F` into `PopovMap E F` without scalar hypotheses on `F`. -/
def toPopov [IsOrderedAddMonoid E] (T : UrysonMap E F) : PopovMap E F :=
  ⟨T.toFun, T.map_add_of_disjoint', T.isOrderBounded'.toIsLaterallyOrderBounded⟩

@[simp, grind =] lemma coe_toPopov [IsOrderedAddMonoid E] (T : UrysonMap E F) :
    ⇑(toPopov T) = T := rfl

@[simp, grind =] lemma toPopov_apply [IsOrderedAddMonoid E] (T : UrysonMap E F) (x : E) :
    toPopov T x = T x := rfl

section OrderedCodomain
variable [IsOrderedAddMonoid F]
instance instAdd : Add (UrysonMap E F) := ⟨fun S T ↦ ⟨S + T,
  S.map_add_of_disjoint'.add T.map_add_of_disjoint', S.isOrderBounded'.add T.isOrderBounded'⟩⟩

instance instNeg : Neg (UrysonMap E F) :=
  ⟨fun T ↦ ⟨-T, T.map_add_of_disjoint'.neg, T.isOrderBounded'.neg⟩⟩

instance instSub : Sub (UrysonMap E F) := ⟨fun S T ↦ ⟨S - T,
  S.map_add_of_disjoint'.sub T.map_add_of_disjoint', S.isOrderBounded'.sub T.isOrderBounded'⟩⟩

instance instNSMul : SMul ℕ (UrysonMap E F) :=
  ⟨fun n T ↦ ⟨n • ⇑T, T.map_add_of_disjoint'.smul n, T.isOrderBounded'.nsmul n⟩⟩

instance instZSMul : SMul ℤ (UrysonMap E F) :=
  ⟨fun z T ↦ ⟨z • ⇑T, T.map_add_of_disjoint'.smul z, T.isOrderBounded'.zsmul z⟩⟩

instance instSMul [Module ℝ F] [PosSMulMono ℝ F] : SMul ℝ (UrysonMap E F) :=
  ⟨fun r T ↦ ⟨r • ⇑T, T.map_add_of_disjoint'.smul r, T.isOrderBounded'.smul r⟩⟩

@[simp, grind =] lemma coe_add (S T : UrysonMap E F) : ⇑(S + T) = S + T := rfl

@[simp, grind =] lemma add_apply (S T : UrysonMap E F) (x : E) : (S + T) x = S x + T x := rfl

@[simp, grind =] lemma coe_neg (T : UrysonMap E F) : ⇑(-T) = -T := rfl

@[simp, grind =] lemma neg_apply (T : UrysonMap E F) (x : E) : (-T) x = -T x := rfl

@[simp, grind =] lemma coe_sub (S T : UrysonMap E F) : ⇑(S - T) = S - T := rfl

@[simp, grind =] lemma sub_apply (S T : UrysonMap E F) (x : E) : (S - T) x = S x - T x := rfl

@[simp, grind =] lemma coe_smul [Module ℝ F] [PosSMulMono ℝ F] (r : ℝ) (T : UrysonMap E F) :
    ⇑(r • T) = r • ⇑T := rfl

@[simp, grind =] lemma smul_apply [Module ℝ F] [PosSMulMono ℝ F] (r : ℝ) (T : UrysonMap E F)
    (x : E) : (r • T) x = r • T x := rfl

instance instAddCommGroup : AddCommGroup (UrysonMap E F) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule [Module ℝ F] [PosSMulMono ℝ F] : Module ℝ (UrysonMap E F) :=
  DFunLike.coe_injective.module ℝ ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (UrysonMap E F) where
  add_le_add_left _ _ h U x := add_le_add_left (h x) (U x)

instance instPosSMulMono [Module ℝ F] [PosSMulMono ℝ F] : PosSMulMono ℝ (UrysonMap E F) :=
  ⟨fun _ hr _ _ h x ↦ smul_le_smul_of_nonneg_left (h x) hr⟩

section ModuleCodomain
variable [Module ℝ F] [PosSMulMono ℝ F]
/-- Canonical injective order-preserving real-linear embedding $U(E, F) \hookrightarrow P(E, F)$. -/
def toPopovMap [IsOrderedAddMonoid E] : UrysonMap E F →ₗ[ℝ] PopovMap E F where
  toFun := toPopov; map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma toPopovMap_def [IsOrderedAddMonoid E] (T : UrysonMap E F) : toPopovMap T = toPopov T := rfl

@[simp, grind =] lemma coe_toPopovMap [IsOrderedAddMonoid E] (T : UrysonMap E F) :
    ⇑(toPopovMap T) = T := rfl

@[simp, grind =] lemma toPopovMap_apply [IsOrderedAddMonoid E] (T : UrysonMap E F) (x : E) :
    toPopovMap T x = T x := rfl

/-- `UrysonMap.toPopovMap` is injective. -/
theorem toPopovMap_injective [IsOrderedAddMonoid E] :
    Function.Injective (toPopovMap (E := E) (F := F)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

@[grind =] lemma toPopovMap_le_iff [IsOrderedAddMonoid E] {S T : UrysonMap E F} :
    toPopovMap S ≤ toPopovMap T ↔ S ≤ T := Iff.rfl

/-- Canonical injective order-preserving real-linear embedding $U(E, F) \hookrightarrow O(E, F)$. -/
def toOrthogonallyAdditiveMap : UrysonMap E F →ₗ[ℝ] OrthogonallyAdditiveMap E F where
  toFun T := ⟨T.toFun, T.map_add_of_disjoint'⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma toOrthogonallyAdditiveMap_def (T : UrysonMap E F) :
    toOrthogonallyAdditiveMap T = ⟨T.toFun, T.map_add_of_disjoint'⟩ := rfl

@[simp, grind =] lemma coe_toOrthogonallyAdditiveMap (T : UrysonMap E F) :
    ⇑(toOrthogonallyAdditiveMap T) = T := rfl

@[simp, grind =] lemma toOrthogonallyAdditiveMap_apply (T : UrysonMap E F) (x : E) :
    toOrthogonallyAdditiveMap T x = T x := rfl

/-- `UrysonMap.toOrthogonallyAdditiveMap` is injective. -/
theorem toOrthogonallyAdditiveMap_injective :
    Function.Injective (toOrthogonallyAdditiveMap (E := E) (F := F)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x
end ModuleCodomain
end OrderedCodomain
end UrysonMap

/-! ### Section 5: Non-Vacuity and Separation Witnesses -/

section Witnesses
/-- Nonlinear Uryson witness `x ↦ x ^ 2` on `ℝ`. -/
def sqUrysonReal : UrysonMap ℝ ℝ where
  toFun x := x ^ 2
  map_add_of_disjoint' := isOrthogonallyAdditive_real_iff.mpr (by norm_num)
  isOrderBounded' := isOrderBounded_iff_Icc_neg_self.mpr fun e _ ↦ ⟨0, e ^ 2, by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨sq_nonneg x, sq_le_sq.mpr ((abs_le.mpr hx).trans (le_abs_self e))⟩⟩

@[simp, grind =] lemma sqUrysonReal_apply (x : ℝ) : sqUrysonReal x = x ^ 2 := rfl

/-- Positive/nonlinear witness: `sqUrysonReal` is not additive on `(1, 1)`. -/
theorem sqUrysonReal_not_additive : sqUrysonReal (1 + 1) ≠ sqUrysonReal 1 + sqUrysonReal 1 := by
  simp only [sqUrysonReal_apply]; norm_num

/-- Negative witness: `x ↦ x + 1` on `ℝ` is not orthogonally additive. -/
theorem not_isOrthogonallyAdditive_add_one_real :
    ¬ IsOrthogonallyAdditive (fun x : ℝ ↦ x + 1) := fun h ↦ by
  have h0 := h.map_zero; norm_num at h0

/-- Reciprocal Popov witness `x ↦ x⁻¹` (with `0⁻¹ = 0`) on `ℝ`. -/
noncomputable def invPopovReal : PopovMap ℝ ℝ where
  toFun x := x⁻¹
  map_add_of_disjoint' := isOrthogonallyAdditive_real_iff.mpr inv_zero
  isLaterallyOrderBounded' x := isOrderBoundedSet_iff_exists_abs_le.mpr ⟨|x⁻¹|, abs_nonneg x⁻¹, by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hx : x = 0
    · subst hx; simp [(isFragment_zero y).antisymm hy]
    · rcases (isWeakAtom_iff.mp (isAtom_of_linearOrder hx).toIsWeakAtom).2 hy with rfl | rfl <;>
        simp⟩

@[simp, grind =] lemma invPopovReal_apply (x : ℝ) : invPopovReal x = x⁻¹ := rfl

/-- Separation witness ($P(\mathbb{R}, \mathbb{R}) \not\subseteq U(\mathbb{R}, \mathbb{R})$):
`invPopovReal` is a Popov operator on `ℝ` that is not order bounded. -/
theorem not_isOrderBounded_invPopovReal : ¬ IsOrderBounded (invPopovReal : ℝ → ℝ) := fun hbdd ↦ by
  obtain ⟨u, _, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp
    (isOrderBounded_iff_Icc_neg_self.mp hbdd (zero_le_one : (0 : ℝ) ≤ 1))
  obtain ⟨n, hn⟩ := exists_nat_gt u
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hx_mem : ((n + 1 : ℝ)⁻¹) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [inv_nonneg.mpr hn_pos.le],
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hle := hu (invPopovReal (n + 1 : ℝ)⁻¹) ⟨(n + 1 : ℝ)⁻¹, hx_mem, rfl⟩
  rw [invPopovReal_apply, inv_inv, abs_of_pos hn_pos] at hle; linarith
end Witnesses

end VectorLattice
