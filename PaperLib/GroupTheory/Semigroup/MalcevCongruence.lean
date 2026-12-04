module

public import PaperLib.GroupTheory.Perm.NormalSubgroups
public import PaperLib.GroupTheory.Semigroup.StableJCongruence
public import PaperLib.GroupTheory.Semigroup.TransformationSemigroup
public import PaperLib.GroupTheory.Semigroup.Variant.Transformation
public import PaperLib.Order.Lattice.SubdirectProduct
public import Mathlib.Order.RelClasses

import PaperLib.GroupTheory.Semigroup.FiniteStructure
import PaperLib.GroupTheory.Semigroup.Stability
import PaperLib.GroupTheory.Semigroup.TransformationGreen
import Mathlib.Data.Set.Card

/-!
# Mal'cev's Congruence Theorem on Finite Full Transformation Monoids

This module develops Mal'cev's 1952 classification of congruences on finite full right
transformation monoids `Semigroup.EndRight X = (Function.End X)ᵐᵒᵖ`:

1. **Green's relations, rank ideals, and maximal subgroups of `Semigroup.EndRight X`**:
   Transfers Green's relations $\mathcal{L}$, $\mathcal{R}$, $\mathcal{H}$, $\mathcal{J}$, and
   $\mathcal{D}$ to `Semigroup.EndRight X` via images, kernels, and ranks; defines the rank
   ideals `Semigroup.EndRight.rankIdeal X q` and $\mathcal{D}$-classes `rankDClass X q`; and
   constructs the group isomorphism
   `Semigroup.EndRight.maximalSubgroupMulEquivPerm` from `IdempotentPoset.MaximalSubgroup e` to
   `Equiv.Perm (PaperLib.Semigroup.EndRight.im e.val)`.
2. **Mal'cev's Congruence Theorem (1952)**:
   Proves that every proper congruence $\sigma \neq \top$ on `Semigroup.EndRight X` (`[Finite X]`)
   is uniquely of the form $R_{I_{q-1}, N}$ (`Semigroup.EndRight.rankNormalCon`) for a rank
   $1 \le q \le \lvert X \rvert$ and a normal subgroup $N \trianglelefteq H_{e_q} \cong S_q$.
   Deduces that `Con (Semigroup.EndRight X)` is a finite chain
   (`Con.isTotal_endRight`, `Con.finite_endRight`) of cardinality and `Order.chainHeight` equal
   to $1$ if $\lvert X \rvert = 0$, $3 \lvert X \rvert - 2$ if $1 \le \lvert X \rvert \le 3$, and
   $3 \lvert X \rvert - 1$ if $\lvert X \rvert \ge 4$.
3. **Concrete non-vacuity witnesses**:
   Verifies `Order.chainHeight (Con (Semigroup.EndRight (Fin 3))) = 7` and
   `Order.chainHeight (Con (Semigroup.EndRight (Fin 4))) = 11`.

## Main declarations

- `Semigroup.EndRight.isRegular_endRight`, `Semigroup.EndRight.greenLLE_iff_im_subset`,
  `Semigroup.EndRight.greenL_iff_im_eq`, `Semigroup.EndRight.greenRLE_iff_ker_le`,
  `Semigroup.EndRight.greenR_iff_ker_eq`, `Semigroup.EndRight.greenH_iff_im_eq_and_ker_eq`,
  `Semigroup.EndRight.rank_mul_le_left`, `Semigroup.EndRight.rank_mul_le_right`,
  `Semigroup.EndRight.one_le_rank`, `Semigroup.EndRight.greenJLE_iff_rank_le`,
  `Semigroup.EndRight.greenJ_iff_rank_eq`, `Semigroup.EndRight.greenD_iff_rank_eq`,
  `Semigroup.EndRight.rankIdeal`, `Semigroup.EndRight.isTwoSidedIdeal_rankIdeal`,
  `Semigroup.EndRight.rankDClass`, `Semigroup.EndRight.exists_idempotent_rank_eq`,
  `Semigroup.EndRight.rankIdem`, `Semigroup.EndRight.maximalSubgroupMulEquivPermOp`,
  `Semigroup.EndRight.maximalSubgroupMulEquivPerm`,
  `Semigroup.EndRight.isTotal_normalSubgroup_maximalSubgroup`.
- `Semigroup.EndRight.rankNormalCon`,
  `Semigroup.EndRight.reesCon_rankIdeal_one_le_of_ne_bot`,
  `Semigroup.EndRight.reesCon_rankIdeal_le_of_rank_lt`,
  `Semigroup.EndRight.reesCon_rankIdeal_le_of_not_greenH`,
  `Semigroup.EndRight.reesCon_rankIdeal_pred_le_of_greenH_ne`,
  `Semigroup.EndRight.exists_eq_rankNormalCon_of_ne_top`,
  `Semigroup.EndRight.existsUnique_rank_normalSubgroup_eq_of_ne_top`.
- `Con.isTotal_endRight`, `Con.finite_endRight`, `Con.natCard_endRight_of_isEmpty`,
  `Con.chainHeight_endRight_of_isEmpty`, `Con.natCard_endRight_of_le_three`,
  `Con.chainHeight_endRight_of_le_three`, `Con.natCard_endRight_of_four_le`,
  `Con.chainHeight_endRight_of_four_le`, `Con.chainHeight_endRight_fin_three`,
  `Con.chainHeight_endRight_fin_four`.

## Source correspondence

- A. I. Mal'cev (1952), *Symmetric groupoids*, Mat. Sbornik N.S. 31(73), 136–151.
- A. H. Clifford and G. B. Preston (1967), *The Algebraic Theory of Semigroups*, Vol. II,
  AMS Mathematical Surveys 7, §10.8.
- O. Ganyushkin and V. Mazorchuk (2009), *Classical Finite Transformation Semigroups: An
  Introduction*, Springer, Chapter 6.
-/

public section

/-! ### 1. Green's Relations, Rank Ideals, and Maximal Subgroups of `EndRight X` -/

namespace Semigroup.EndRight

open PaperLib.Semigroup.EndRight
  (im im_def im_mul_subset_right rank rank_def rank_le_card rank_one constElem constElem_mul)
open scoped PaperLib.Semigroup.EndRight

section GreenAndRank

/-- Every full right transformation monoid `Semigroup.EndRight X` is von Neumann regular. -/
theorem isRegular_endRight (X : Type*) : IsRegular (EndRight X) :=
  isRegular_endOp X

/-- In `Semigroup.EndRight X`, `GreenLLE f g` holds iff `im f ⊆ im g`. -/
theorem greenLLE_iff_im_subset {X : Type*} {f g : EndRight X} :
    GreenLLE f g ↔ im f ⊆ im g := by
  simpa only [MulOpposite.op_unop, im_def] using
    (endOp_greenLLE_iff_range_subset (α := f.unop) (β := g.unop))

/-- In `Semigroup.EndRight X`, `GreenL f g` holds iff `im f = im g`. -/
theorem greenL_iff_im_eq {X : Type*} {f g : EndRight X} :
    GreenL f g ↔ im f = im g := by
  simpa only [MulOpposite.op_unop, im_def] using
    (endOp_greenL_iff_range_eq (α := f.unop) (β := g.unop))

/-- In `Semigroup.EndRight X`, `GreenRLE f g` holds iff `Setoid.ker g.unop ≤ Setoid.ker f.unop`. -/
theorem greenRLE_iff_ker_le {X : Type*} {f g : EndRight X} :
    GreenRLE f g ↔ Setoid.ker g.unop ≤ Setoid.ker f.unop := by
  simpa only [MulOpposite.op_unop] using
    (endOp_greenRLE_iff_ker_le (α := f.unop) (β := g.unop))

/-- In `Semigroup.EndRight X`, `GreenR f g` holds iff `Setoid.ker f.unop = Setoid.ker g.unop`. -/
theorem greenR_iff_ker_eq {X : Type*} {f g : EndRight X} :
    GreenR f g ↔ Setoid.ker f.unop = Setoid.ker g.unop := by
  simpa only [MulOpposite.op_unop] using
    (endOp_greenR_iff_ker_eq (α := f.unop) (β := g.unop))

/-- In `Semigroup.EndRight X`, `GreenH f g` holds iff `f` and `g` have equal images and equal
kernels. -/
theorem greenH_iff_im_eq_and_ker_eq {X : Type*} {f g : EndRight X} :
    GreenH f g ↔ im f = im g ∧ Setoid.ker f.unop = Setoid.ker g.unop := by
  simpa only [MulOpposite.op_unop, im_def] using
    (endOp_greenH_iff (α := f.unop) (β := g.unop))

private lemma natCard_subset_le_of_finite {X : Type*} [Finite X] {s t : Set X} (h : s ⊆ t) :
    Nat.card s ≤ Nat.card t := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard h (Set.toFinite t)

private lemma natCard_ssubset_lt_of_finite {X : Type*} [Finite X] {s t : Set X} (h : s ⊂ t) :
    Nat.card s < Nat.card t := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_lt_ncard h (Set.toFinite t)

private lemma eq_of_subset_of_natCard_le_of_finite {X : Type*} [Finite X] {s t : Set X}
    (h : s ⊆ t) (hc : Nat.card t ≤ Nat.card s) : s = t := by
  by_contra hne
  exact absurd (natCard_ssubset_lt_of_finite (lt_of_le_of_ne h hne)) (not_lt.mpr hc)

private lemma natCard_image_le_of_finite {X Y : Type*} [Finite X] (f : X → Y) (s : Set X) :
    Nat.card (f '' s) ≤ Nat.card s :=
  Nat.card_image_le (Set.toFinite s)

/-- On a finite type `X`, `rank (f * g) ≤ rank f`. -/
theorem rank_mul_le_left {X : Type*} [Finite X] (f g : EndRight X) :
    rank (f * g) ≤ rank f := by
  have him : im (f * g) = g.unop '' im f := Set.ext fun _ ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨f.unop x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x, hy⟩⟩
  rw [rank_def, rank_def, him]
  exact natCard_image_le_of_finite g.unop (im f)

/-- On a finite type `X`, `rank (f * g) ≤ rank g`. -/
theorem rank_mul_le_right {X : Type*} [Finite X] (f g : EndRight X) :
    rank (f * g) ≤ rank g :=
  natCard_subset_le_of_finite (im_mul_subset_right f g)

/-- On a nonempty finite type `X`, every transformation has `1 ≤ rank f`. -/
theorem one_le_rank {X : Type*} [Finite X] [Nonempty X] (f : EndRight X) : 1 ≤ rank f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (im f) := ⟨⟨f.unop x, ⟨x, rfl⟩⟩⟩
  exact Nat.card_pos

/-- On a finite type `X`, `GreenJLE f g` holds iff `rank f ≤ rank g`. -/
theorem greenJLE_iff_rank_le {X : Type*} [Finite X] {f g : EndRight X} :
    GreenJLE f g ↔ rank f ≤ rank g := by
  classical
  rw [greenJLE_monoid_iff]
  refine ⟨?_, fun hrank ↦ ?_⟩
  · rintro ⟨u, v, huv⟩
    rw [← huv]
    exact (rank_mul_le_left (u * g) v).trans (rank_mul_le_right u g)
  · rcases isEmpty_or_nonempty X with hX | hX
    · refine ⟨1, 1, EndRight.ext fun x ↦ (IsEmpty.false x).elim⟩
    · have hle_fin : Nat.card (im f) ≤ Nat.card (im g) := hrank
      let ef : im f ≃ Fin (rank f) := Finite.equivFinOfCardEq rfl
      let eg : im g ≃ Fin (rank g) := Finite.equivFinOfCardEq rfl
      let ι : im f → im g := fun y ↦ eg.symm ⟨(ef y).1, lt_of_lt_of_le (ef y).2 hle_fin⟩
      have hι : Function.Injective ι := by
        intro y₁ y₂ hy
        apply ef.injective; apply Fin.ext
        simpa only [ι, Equiv.apply_symm_apply] using congrArg Fin.val (congrArg eg hy)
      let u0 : im f → X := fun y ↦ Classical.choose (ι y).2
      let u : EndRight X := EndRight.of X fun x ↦ u0 ⟨f.unop x, ⟨x, rfl⟩⟩
      let v : EndRight X := EndRight.of X fun w ↦
        if hw : ∃ y : im f, (ι y).1 = w then (Classical.choose hw).1 else w
      refine ⟨u, v, EndRight.ext fun x ↦ ?_⟩
      change v.unop (g.unop (u0 ⟨f.unop x, ⟨x, rfl⟩⟩)) = f.unop x
      have hgu : g.unop (u0 ⟨f.unop x, ⟨x, rfl⟩⟩) = (ι ⟨f.unop x, ⟨x, rfl⟩⟩).1 :=
        Classical.choose_spec (ι ⟨f.unop x, ⟨x, rfl⟩⟩).2
      have hex : ∃ y : im f, (ι y).1 = g.unop (u0 ⟨f.unop x, ⟨x, rfl⟩⟩) :=
        ⟨⟨f.unop x, ⟨x, rfl⟩⟩, hgu.symm⟩
      simp only [v, of_unop, hex, ↓reduceDIte]
      exact congrArg Subtype.val (hι (Subtype.ext ((Classical.choose_spec hex).trans hgu)))

/-- On a finite type `X`, `GreenJ f g` holds iff `rank f = rank g`. -/
theorem greenJ_iff_rank_eq {X : Type*} [Finite X] {f g : EndRight X} :
    GreenJ f g ↔ rank f = rank g := by
  rw [greenJ_iff, greenJLE_iff_rank_le, greenJLE_iff_rank_le, le_antisymm_iff]

/-- On a finite type `X`, `GreenD f g` holds iff `rank f = rank g`. -/
theorem greenD_iff_rank_eq {X : Type*} [Finite X] {f g : EndRight X} :
    GreenD f g ↔ rank f = rank g :=
  (isStable_of_finite.greenD_iff_greenJ).trans greenJ_iff_rank_eq

end GreenAndRank

section IdealsAndIdempotents

/-- The rank ideal $I_q = \{\alpha \in T_X \mid \mathrm{rank}(\alpha) \le q\}$. -/
def rankIdeal (X : Type*) (q : ℕ) : Set (EndRight X) := {f | rank f ≤ q}

/-- Definitional unfolding of `Semigroup.EndRight.rankIdeal`. -/
lemma rankIdeal_def (X : Type*) (q : ℕ) :
    rankIdeal X q = {f : EndRight X | rank f ≤ q} := by rfl

/-- Membership characterization for `Semigroup.EndRight.rankIdeal`. -/
@[simp, grind =]
theorem mem_rankIdeal_iff {X : Type*} {q : ℕ} {f : EndRight X} :
    f ∈ rankIdeal X q ↔ rank f ≤ q := Iff.rfl

/-- For finite `X` and any `q`, `Semigroup.EndRight.rankIdeal X q` is a two-sided ideal of
`EndRight X`. -/
theorem isTwoSidedIdeal_rankIdeal (X : Type*) [Finite X] (q : ℕ) :
    IsTwoSidedIdeal (rankIdeal X q) :=
  ⟨fun s _ hx ↦ (rank_mul_le_right s _).trans hx,
   fun _ s hx ↦ (rank_mul_le_left _ s).trans hx⟩

/-- On a nonempty finite type `X`, `Semigroup.EndRight.rankIdeal X 0 = ∅`. -/
@[simp]
theorem rankIdeal_zero (X : Type*) [Finite X] [Nonempty X] : rankIdeal X 0 = ∅ := by
  ext f
  simp only [mem_rankIdeal_iff, Set.mem_empty_iff_false, iff_false]
  have := one_le_rank f
  omega

/-- On a finite type `X`, `Semigroup.EndRight.rankIdeal X (Nat.card X) = Set.univ`. -/
@[simp]
theorem rankIdeal_natCard (X : Type*) [Finite X] :
    rankIdeal X (Nat.card X) = Set.univ := by
  cases nonempty_fintype X
  ext f
  simp only [mem_rankIdeal_iff, Set.mem_univ, iff_true, Nat.card_eq_fintype_card]
  exact rank_le_card f

/-- On a `Fintype` `X`, `Semigroup.EndRight.rankIdeal X (Fintype.card X) = Set.univ`. -/
@[simp]
theorem rankIdeal_card (X : Type*) [Fintype X] :
    rankIdeal X (Fintype.card X) = Set.univ := by
  simpa only [Nat.card_eq_fintype_card] using rankIdeal_natCard X

/-- Monotonicity of `Semigroup.EndRight.rankIdeal` in the rank threshold `q`. -/
theorem rankIdeal_mono (X : Type*) {p q : ℕ} (hpq : p ≤ q) :
    rankIdeal X p ⊆ rankIdeal X q :=
  fun _ hf ↦ hf.trans hpq

/-- Monotonicity of Rees congruences of rank ideals. -/
theorem reesCon_rankIdeal_mono (X : Type*) [Finite X] {p q : ℕ} (hpq : p ≤ q) :
    reesCon (isTwoSidedIdeal_rankIdeal X p) ≤ reesCon (isTwoSidedIdeal_rankIdeal X q) := by
  intro x y hxy
  rcases reesCon_iff.mp hxy with rfl | ⟨hx, hy⟩
  · exact reesCon_iff.mpr (Or.inl rfl)
  · exact reesCon_iff.mpr (Or.inr ⟨rankIdeal_mono X hpq hx, rankIdeal_mono X hpq hy⟩)

/-- For nonempty finite `X`, the Rees congruence of `rankIdeal X 0` is `⊥`. -/
theorem reesCon_rankIdeal_zero (X : Type*) [Finite X] [Nonempty X] :
    reesCon (isTwoSidedIdeal_rankIdeal X 0) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x y hxy
  rcases reesCon_iff.mp hxy with rfl | ⟨hx, _⟩
  · exact (⊥ : Con (EndRight X)).refl x
  · exfalso; rw [mem_rankIdeal_iff] at hx; have := one_le_rank x; omega

/-- For finite `X`, the Rees congruence of `rankIdeal X (Nat.card X)` is `⊤`. -/
theorem reesCon_rankIdeal_natCard (X : Type*) [Finite X] :
    reesCon (isTwoSidedIdeal_rankIdeal X (Nat.card X)) = ⊤ :=
  le_antisymm le_top fun _ _ _ ↦ reesCon_iff.mpr (Or.inr ⟨by simp, by simp⟩)

/-- For `Fintype` `X`, the Rees congruence of `rankIdeal X (Fintype.card X)` is `⊤`. -/
theorem reesCon_rankIdeal_card (X : Type*) [Fintype X] :
    reesCon (isTwoSidedIdeal_rankIdeal X (Fintype.card X)) = ⊤ :=
  le_antisymm le_top fun _ _ _ ↦ reesCon_iff.mpr (Or.inr ⟨by simp, by simp⟩)

/-- The rank-`q` $\mathcal{D}$-class $D_q = \{\alpha \in T_X \mid \mathrm{rank}(\alpha) = q\}$. -/
def rankDClass (X : Type*) (q : ℕ) : Set (EndRight X) := {f | rank f = q}

/-- Definitional unfolding of `Semigroup.EndRight.rankDClass`. -/
lemma rankDClass_def (X : Type*) (q : ℕ) :
    rankDClass X q = {f : EndRight X | rank f = q} := by rfl

/-- Membership characterization for `Semigroup.EndRight.rankDClass`. -/
@[simp, grind =]
theorem mem_rankDClass_iff {X : Type*} {q : ℕ} {f : EndRight X} :
    f ∈ rankDClass X q ↔ rank f = q := Iff.rfl

/-- For finite `X`, the $\mathcal{J}$-class of any element `f` of rank `q` equals
`rankDClass X q`. -/
theorem greenJClass_eq_rankDClass {X : Type*} [Finite X] {q : ℕ} {f : EndRight X}
    (hf : rank f = q) : greenJClass f = rankDClass X q := by
  ext g
  rw [mem_greenJClass_iff, greenJ_iff_rank_eq, hf, mem_rankDClass_iff]

/-- For finite `X`, the $\mathcal{D}$-class of any element `f` of rank `q` equals
`rankDClass X q`. -/
theorem greenDClass_eq_rankDClass {X : Type*} [Finite X] {q : ℕ} {f : EndRight X}
    (hf : rank f = q) : greenDClass f = rankDClass X q := by
  ext g
  rw [mem_greenDClass_iff, greenD_iff_rank_eq, hf, mem_rankDClass_iff]

/-- Any nonempty subset `B ⊆ X` is the image of an idempotent `e : IdempotentPoset (EndRight X)`
fixing `B` pointwise. -/
theorem exists_idempotent_im_eq {X : Type*} (B : Set X) (hB : B.Nonempty) :
    ∃ e : IdempotentPoset (EndRight X), im e.val = B ∧ ∀ b ∈ B, e.val.unop b = b := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB
  let f : X → X := fun x ↦ if x ∈ B then x else b₀
  have hmem : ∀ x : X, f x ∈ B := fun x ↦ by
    dsimp only [f]; split_ifs with hx <;> [exact hx; exact hb₀]
  have hfix : ∀ b ∈ B, f b = b := fun b hb ↦ by simp only [f, hb, ↓reduceIte]
  let e : EndRight X := EndRight.of X f
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]; refine EndRight.ext fun x ↦ hfix (f x) (hmem x)
  refine ⟨⟨e, he⟩, Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨y, hfix y hy⟩⟩, hfix⟩
  rintro ⟨x, rfl⟩
  exact hmem x

/-- For finite `X` and `1 ≤ q ≤ Nat.card X`, there exists an idempotent of rank `q`. -/
theorem exists_idempotent_rank_eq {X : Type*} [Finite X] {q : ℕ}
    (hq₁ : 1 ≤ q) (hq₂ : q ≤ Nat.card X) :
    ∃ e : IdempotentPoset (EndRight X), rank e.val = q := by
  cases nonempty_fintype X
  classical
  have hq' : q ≤ (Finset.univ : Finset X).card := by
    simpa [Nat.card_eq_fintype_card] using hq₂
  obtain ⟨s, -, hscard⟩ := Finset.exists_subset_card_eq hq'
  have hsne : (s : Set X).Nonempty := Finset.card_pos.mp (hscard ▸ hq₁)
  obtain ⟨e, he_im, -⟩ := exists_idempotent_im_eq (s : Set X) hsne
  refine ⟨e, ?_⟩
  rw [rank_def, he_im, Nat.card_coe_set_eq, Set.ncard_coe_finset, hscard]

/-- Chosen idempotent of rank `q` in `Semigroup.EndRight X` when `1 ≤ q ≤ Nat.card X`. -/
noncomputable def rankIdem {X : Type*} [Finite X] {q : ℕ}
    (hq₁ : 1 ≤ q) (hq₂ : q ≤ Nat.card X) : IdempotentPoset (EndRight X) :=
  Classical.choose (exists_idempotent_rank_eq hq₁ hq₂)

/-- Specification of `Semigroup.EndRight.rankIdem`: it has rank `q`. -/
@[simp]
theorem rank_rankIdem {X : Type*} [Finite X] {q : ℕ}
    (hq₁ : 1 ≤ q) (hq₂ : q ≤ Nat.card X) : rank (rankIdem hq₁ hq₂).val = q :=
  Classical.choose_spec (exists_idempotent_rank_eq hq₁ hq₂)

/-- Any element `e` of rank `q ≥ 1` lies outside `rankIdeal X (q - 1)`. -/
theorem notMem_rankIdeal_pred {X : Type*} {q : ℕ} (hq : 1 ≤ q) {e : EndRight X}
    (he : rank e = q) : e ∉ rankIdeal X (q - 1) := by
  rw [mem_rankIdeal_iff, he]
  omega

/-- Every element `y ≤_J e` in `EndRight X` (`[Finite X]`) belongs to `greenJClass e` or
`rankIdeal X (q - 1)` when `rank e = q`. -/
theorem mem_greenJClass_or_rankIdeal_pred_of_greenJLE {X : Type*} [Finite X] {q : ℕ}
    {e : EndRight X} (he : rank e = q) {y : EndRight X} (hy : GreenJLE y e) :
    y ∈ greenJClass e ∨ y ∈ rankIdeal X (q - 1) := by
  rw [greenJClass_eq_rankDClass he, mem_rankDClass_iff, mem_rankIdeal_iff]
  have hyq : rank y ≤ q := he ▸ greenJLE_iff_rank_le.mp hy
  omega

end IdealsAndIdempotents

section MaximalSubgroupIso

private lemma idem_unop_apply_mem {X : Type*} {e : IdempotentPoset (EndRight X)}
    {y : X} (hy : y ∈ im e.val) : e.val.unop y = y := by
  obtain ⟨x, rfl⟩ := hy
  change (e.val * e.val).unop x = e.val.unop x
  rw [e.isIdempotent.eq]

/-- Canonical group isomorphism
`IdempotentPoset.MaximalSubgroup e ≃* (Equiv.Perm (im e.val))ᵐᵒᵖ` restricting each element of
$H_e$ to `im e.val`. -/
noncomputable def maximalSubgroupMulEquivPermOp {X : Type*}
    (e : IdempotentPoset (EndRight X)) :
    IdempotentPoset.MaximalSubgroup e ≃* (Equiv.Perm (im e.val))ᵐᵒᵖ where
  toFun g := MulOpposite.op
    { toFun := fun y ↦ ⟨g.val.unop y.1,
        (greenL_iff_im_eq.mp g.mem.greenL).subset ⟨y.1, rfl⟩⟩
      invFun := fun y ↦ ⟨(g⁻¹).val.unop y.1,
        (greenL_iff_im_eq.mp (g⁻¹).mem.greenL).subset ⟨y.1, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext <| by
        have hmul : g.val * (g⁻¹).val = e.val := by
          rw [← IdempotentPoset.MaximalSubgroup.val_mul]
          exact congrArg IdempotentPoset.MaximalSubgroup.val (mul_inv_cancel g)
        have h1 : (g⁻¹).val.unop (g.val.unop y.1) = e.val.unop y.1 := by
          simpa only [mul_apply] using congrArg (fun f : EndRight X ↦ f.unop y.1) hmul
        exact h1.trans (idem_unop_apply_mem y.2)
      right_inv := fun y ↦ Subtype.ext <| by
        have hmul : (g⁻¹).val * g.val = e.val := by
          rw [← IdempotentPoset.MaximalSubgroup.val_mul]
          exact congrArg IdempotentPoset.MaximalSubgroup.val (inv_mul_cancel g)
        have h1 : g.val.unop ((g⁻¹).val.unop y.1) = e.val.unop y.1 := by
          simpa only [mul_apply] using congrArg (fun f : EndRight X ↦ f.unop y.1) hmul
        exact h1.trans (idem_unop_apply_mem y.2) }
  invFun σ :=
    let g : EndRight X := EndRight.of X fun x ↦ (σ.unop ⟨e.val.unop x, ⟨x, rfl⟩⟩).1
    let g' : EndRight X := EndRight.of X fun x ↦ (σ.unop⁻¹ ⟨e.val.unop x, ⟨x, rfl⟩⟩).1
    have hge : g * e.val = g := EndRight.ext fun x ↦
      idem_unop_apply_mem (σ.unop ⟨e.val.unop x, ⟨x, rfl⟩⟩).2
    have hgg' : g * g' = e.val := EndRight.ext fun x ↦ by
      change (σ.unop⁻¹ ⟨e.val.unop (σ.unop ⟨e.val.unop x, ⟨x, rfl⟩⟩).1, _⟩).1 = e.val.unop x
      have him :
          (⟨e.val.unop (σ.unop ⟨e.val.unop x, ⟨x, rfl⟩⟩).1,
              ⟨(σ.unop ⟨e.val.unop x, ⟨x, rfl⟩⟩).1, rfl⟩⟩ : im e.val) =
            σ.unop ⟨e.val.unop x, ⟨x, rfl⟩⟩ :=
        Subtype.ext (idem_unop_apply_mem (σ.unop ⟨e.val.unop x, ⟨x, rfl⟩⟩).2)
      rw [him]
      exact congrArg Subtype.val (σ.unop.symm_apply_apply ⟨e.val.unop x, ⟨x, rfl⟩⟩)
    have hg'g : g' * g = e.val := EndRight.ext fun x ↦ by
      change (σ.unop ⟨e.val.unop (σ.unop⁻¹ ⟨e.val.unop x, ⟨x, rfl⟩⟩).1, _⟩).1 = e.val.unop x
      have him :
          (⟨e.val.unop (σ.unop⁻¹ ⟨e.val.unop x, ⟨x, rfl⟩⟩).1,
              ⟨(σ.unop⁻¹ ⟨e.val.unop x, ⟨x, rfl⟩⟩).1, rfl⟩⟩ : im e.val) =
            σ.unop⁻¹ ⟨e.val.unop x, ⟨x, rfl⟩⟩ :=
        Subtype.ext (idem_unop_apply_mem (σ.unop⁻¹ ⟨e.val.unop x, ⟨x, rfl⟩⟩).2)
      rw [him]
      exact congrArg Subtype.val (σ.unop.apply_symm_apply ⟨e.val.unop x, ⟨x, rfl⟩⟩)
    have heg : e.val * g = g := EndRight.ext fun x ↦ by
      change (σ.unop ⟨e.val.unop (e.val.unop x), _⟩).1 = (σ.unop ⟨e.val.unop x, _⟩).1
      congr 2
      exact Subtype.ext (idem_unop_apply_mem ⟨x, rfl⟩)
    ⟨g, ⟨⟨⟨WithOne.coe g, by rw [← WithOne.coe_mul, hge]⟩,
          ⟨WithOne.coe g', by rw [← WithOne.coe_mul, hg'g]⟩⟩,
        ⟨⟨WithOne.coe g, by rw [← WithOne.coe_mul, heg]⟩,
          ⟨WithOne.coe g', by rw [← WithOne.coe_mul, hgg']⟩⟩⟩⟩
  left_inv g := IdempotentPoset.MaximalSubgroup.ext <| EndRight.ext fun x ↦ by
    have heq : e.val * g.val = g.val :=
      e.isIdempotent.mul_eq_right_of_greenRLE g.mem.greenR.1
    change g.val.unop (e.val.unop x) = g.val.unop x
    simpa only [mul_apply] using congrArg (fun f : EndRight X ↦ f.unop x) heq
  right_inv σ := MulOpposite.unop_injective <| Equiv.ext fun y ↦ Subtype.ext <| by
    change (σ.unop ⟨e.val.unop y.1, ⟨y.1, rfl⟩⟩).1 = (σ.unop y).1
    congr 2
    exact Subtype.ext (idem_unop_apply_mem y.2)
  map_mul' g₁ g₂ := MulOpposite.unop_injective <| Equiv.ext fun y ↦ Subtype.ext <| by
    change (g₁ * g₂).val.unop y.1 = g₂.val.unop (g₁.val.unop y.1)
    rw [IdempotentPoset.MaximalSubgroup.val_mul, mul_apply]

@[simp, grind =]
theorem coe_maximalSubgroupMulEquivPermOp_apply {X : Type*}
    (e : IdempotentPoset (EndRight X)) (g : IdempotentPoset.MaximalSubgroup e) (y : im e.val) :
    ((maximalSubgroupMulEquivPermOp e g).unop y : X) = g.val.unop y.1 := by rfl

@[simp, grind =]
theorem val_maximalSubgroupMulEquivPermOp_symm_unop_apply {X : Type*}
    (e : IdempotentPoset (EndRight X)) (σ : (Equiv.Perm (im e.val))ᵐᵒᵖ) (x : X) :
    ((maximalSubgroupMulEquivPermOp e).symm σ).val.unop x =
      (σ.unop ⟨e.val.unop x, ⟨x, rfl⟩⟩).1 := by rfl

/-- Canonical group isomorphism `IdempotentPoset.MaximalSubgroup e ≃* Equiv.Perm (im e.val)`. -/
noncomputable def maximalSubgroupMulEquivPerm {X : Type*}
    (e : IdempotentPoset (EndRight X)) :
    IdempotentPoset.MaximalSubgroup e ≃* Equiv.Perm (im e.val) :=
  (maximalSubgroupMulEquivPermOp e).trans (Equiv.Perm.mulOppositeMulEquiv (im e.val))

@[simp, grind =]
theorem coe_maximalSubgroupMulEquivPerm_apply {X : Type*}
    (e : IdempotentPoset (EndRight X)) (g : IdempotentPoset.MaximalSubgroup e) (y : im e.val) :
    (maximalSubgroupMulEquivPerm e g y : X) = (g⁻¹).val.unop y.1 := by
  rw [maximalSubgroupMulEquivPerm, MulEquiv.trans_apply, Equiv.Perm.mulOppositeMulEquiv_apply]
  have hinv : (maximalSubgroupMulEquivPermOp e g).unop⁻¹ =
      (maximalSubgroupMulEquivPermOp e g⁻¹).unop := by
    rw [← MulOpposite.unop_inv, ← map_inv]
  rw [hinv, coe_maximalSubgroupMulEquivPermOp_apply]

@[simp, grind =]
theorem val_maximalSubgroupMulEquivPerm_symm_unop_apply {X : Type*}
    (e : IdempotentPoset (EndRight X)) (σ : Equiv.Perm (im e.val)) (x : X) :
    ((maximalSubgroupMulEquivPerm e).symm σ).val.unop x =
      (σ⁻¹ ⟨e.val.unop x, ⟨x, rfl⟩⟩).1 := by
  rw [maximalSubgroupMulEquivPerm, MulEquiv.symm_trans_apply,
    Equiv.Perm.mulOppositeMulEquiv_symm_apply, val_maximalSubgroupMulEquivPermOp_symm_unop_apply]
  rfl

private noncomputable def normalSubgroupMaximalSubgroupOrderIso {X : Type*}
    (e : IdempotentPoset (EndRight X)) :
    {N : Subgroup (IdempotentPoset.MaximalSubgroup e) // N.Normal} ≃o
      {M : Subgroup (Equiv.Perm (im e.val)) // M.Normal} :=
  Equiv.Perm.normalSubgroupOrderIsoOfMulEquiv (maximalSubgroupMulEquivPerm e)

/-- The normal subgroups of `IdempotentPoset.MaximalSubgroup e` form a chain for finite `X`. -/
theorem isTotal_normalSubgroup_maximalSubgroup {X : Type*} [Finite X]
    (e : IdempotentPoset (EndRight X)) :
    Std.Total (α := {N : Subgroup (IdempotentPoset.MaximalSubgroup e) // N.Normal}) (· ≤ ·) := by
  let iso := normalSubgroupMaximalSubgroupOrderIso e
  have htot : Std.Total (α := {M : Subgroup (Equiv.Perm (im e.val)) // M.Normal}) (· ≤ ·) :=
    Equiv.Perm.isTotal_normalSubgroup (im e.val)
  refine ⟨fun N₁ N₂ ↦ ?_⟩
  rcases htot.total (iso N₁) (iso N₂) with h | h
  · exact Or.inl (iso.map_rel_iff.mp h)
  · exact Or.inr (iso.map_rel_iff.mp h)

private theorem natCard_normalSubgroup_maximalSubgroup {X : Type*}
    (e : IdempotentPoset (EndRight X)) :
    Nat.card {N : Subgroup (IdempotentPoset.MaximalSubgroup e) // N.Normal} =
      Nat.card {M : Subgroup (Equiv.Perm (im e.val)) // M.Normal} :=
  Nat.card_congr (normalSubgroupMaximalSubgroupOrderIso e).toEquiv

end MaximalSubgroupIso

/-! ### 2. Mal'cev's Congruence Classification Theorem (1952) -/

section RankNormalConAPI

/-- The ideal-normal congruence $R_{I_{q-1}, N}$ on `Semigroup.EndRight X` (`[Finite X]`)
associated to an idempotent `e` of rank `q ≥ 1` and a normal subgroup
`N : Subgroup (IdempotentPoset.MaximalSubgroup e)`. -/
def rankNormalCon {X : Type*} [Finite X] {q : ℕ} (hq : 1 ≤ q)
    (e : IdempotentPoset (EndRight X)) (he : rank e.val = q)
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal] :
    Con (EndRight X) :=
  idealNormalCon (isTwoSidedIdeal_rankIdeal X (q - 1))
    (isStableJClass_greenJClass_of_finite e.val)
    (notMem_rankIdeal_pred hq he)
    (fun _ hy ↦ mem_greenJClass_or_rankIdeal_pred_of_greenJLE he hy)
    N

/-- Definitional unfolding of `Semigroup.EndRight.rankNormalCon`. -/
lemma rankNormalCon_def {X : Type*} [Finite X] {q : ℕ} (hq : 1 ≤ q)
    (e : IdempotentPoset (EndRight X)) (he : rank e.val = q)
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal] :
    rankNormalCon hq e he N =
      idealNormalCon (isTwoSidedIdeal_rankIdeal X (q - 1))
        (isStableJClass_greenJClass_of_finite e.val)
        (notMem_rankIdeal_pred hq he)
        (fun _ hy ↦ mem_greenJClass_or_rankIdeal_pred_of_greenJLE he hy)
        N := by rfl

/-- Pointwise characterization of `Semigroup.EndRight.rankNormalCon`. -/
@[simp, grind =]
theorem rankNormalCon_iff {X : Type*} [Finite X] {q : ℕ} {hq : 1 ≤ q}
    {e : IdempotentPoset (EndRight X)} {he : rank e.val = q}
    {N : Subgroup (IdempotentPoset.MaximalSubgroup e)} [N.Normal] {x y : EndRight X} :
    rankNormalCon hq e he N x y ↔
      (rank x ≤ q - 1 ∧ rank y ≤ q - 1) ∨ nuRel e N x y ∨ x = y := by
  rw [rankNormalCon_def, idealNormalCon_iff, mem_rankIdeal_iff, mem_rankIdeal_iff]

/-- At `N = ⊥`, `Semigroup.EndRight.rankNormalCon` is the Rees congruence of
`rankIdeal X (q - 1)`. -/
@[simp]
theorem rankNormalCon_bot_eq_reesCon {X : Type*} [Finite X] {q : ℕ} (hq : 1 ≤ q)
    (e : IdempotentPoset (EndRight X)) (he : rank e.val = q) :
    rankNormalCon hq e he ⊥ = reesCon (isTwoSidedIdeal_rankIdeal X (q - 1)) :=
  idealNormalCon_bot_eq_reesCon _ _ _ _

/-- Order embedding on normal subgroups at a fixed rank-$q$ idempotent `e`. -/
@[simp]
theorem rankNormalCon_le_iff {X : Type*} [Finite X] {q : ℕ} (hq : 1 ≤ q)
    (e : IdempotentPoset (EndRight X)) (he : rank e.val = q)
    (N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N₁.Normal] [N₂.Normal] :
    rankNormalCon hq e he N₁ ≤ rankNormalCon hq e he N₂ ↔ N₁ ≤ N₂ :=
  idealNormalCon_le_iff _ _ _ _ N₁ N₂

/-- Taking `Semigroup.conNormalSubgroup` of `Semigroup.EndRight.rankNormalCon` recovers `N`. -/
@[simp]
theorem conNormalSubgroup_rankNormalCon {X : Type*} [Finite X] {q : ℕ} (hq : 1 ≤ q)
    (e : IdempotentPoset (EndRight X)) (he : rank e.val = q)
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal] :
    conNormalSubgroup (rankNormalCon hq e he N) e = N :=
  conNormalSubgroup_idealNormalCon _ _ _ _ N

/-- Independence of the choice of rank-$q$ idempotent: any two idempotents of rank `q` induce the
same family of congruences `rankNormalCon`. -/
theorem exists_normal_rankNormalCon_eq {X : Type*} [Finite X] {q : ℕ} (hq : 1 ≤ q)
    {e₁ e₂ : IdempotentPoset (EndRight X)} (he₁ : rank e₁.val = q) (he₂ : rank e₂.val = q)
    (N₁ : Subgroup (IdempotentPoset.MaximalSubgroup e₁)) [N₁.Normal] :
    ∃ (N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e₂)) (_ : N₂.Normal),
      rankNormalCon hq e₁ he₁ N₁ = rankNormalCon hq e₂ he₂ N₂ := by
  have hD : GreenD e₁.val e₂.val := greenD_iff_rank_eq.mpr (he₁.trans he₂.symm)
  obtain ⟨N₂, hN₂, hnu⟩ := exists_normal_nuRel_eq_of_greenD hD N₁
  refine ⟨N₂, hN₂, ?_⟩
  ext x y
  rw [rankNormalCon_iff, @rankNormalCon_iff _ _ _ hq e₂ he₂ N₂ hN₂, hnu]

private lemma rank_constElem {X : Type*} (x : X) : rank (constElem x) = 1 := by
  have him : im (constElem x) = {x} :=
    Set.ext fun y ↦ ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x, hy.symm⟩⟩
  rw [rank_def, him, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- When `2 ≤ Nat.card X`, every congruence `rankNormalCon hq e he N` is strictly below `⊤`. -/
theorem rankNormalCon_lt_top {X : Type*} [Finite X] (hX : 2 ≤ Nat.card X)
    {q : ℕ} (hq : 1 ≤ q) (e : IdempotentPoset (EndRight X)) (he : rank e.val = q)
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal] :
    rankNormalCon hq e he N < ⊤ := by
  cases nonempty_fintype X
  have hqle : q ≤ Fintype.card X := by simpa [← he] using rank_le_card e.val
  have hX' : 2 ≤ Fintype.card X := by simpa [Nat.card_eq_fintype_card] using hX
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hrel : rankNormalCon hq e he N (1 : EndRight X) (constElem x₀) := by rw [heq]; trivial
  have hc_rank : rank (constElem x₀) = 1 := rank_constElem x₀
  have h1_rank : rank (1 : EndRight X) = Fintype.card X := rank_one
  rcases rankNormalCon_iff.mp hrel with ⟨h1le, _⟩ | hnu | h1c
  · omega
  · have hH : GreenH (1 : EndRight X) (constElem x₀) :=
      nuRel_sub_greenH (isStableJClass_greenJClass_of_finite e.val) hnu
    have hrank : rank (1 : EndRight X) = rank (constElem x₀) :=
      greenJ_iff_rank_eq.mp hH.greenD.greenJ
    omega
  · have hrank : rank (1 : EndRight X) = rank (constElem x₀) := congrArg rank h1c
    omega

/-- Strict order comparison across distinct ranks: if `q₁ < q₂`, then every `rankNormalCon` at
rank `q₁` is strictly below every `rankNormalCon` at rank `q₂`. -/
theorem rankNormalCon_lt_of_rank_lt {X : Type*} [Finite X] {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hlt : q₁ < q₂)
    (e₁ : IdempotentPoset (EndRight X)) (he₁ : rank e₁.val = q₁)
    (e₂ : IdempotentPoset (EndRight X)) (he₂ : rank e₂.val = q₂)
    (N₁ : Subgroup (IdempotentPoset.MaximalSubgroup e₁)) [N₁.Normal]
    (N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e₂)) [N₂.Normal] :
    rankNormalCon hq₁ e₁ he₁ N₁ < rankNormalCon (by omega : 1 ≤ q₂) e₂ he₂ N₂ := by
  have hq₂ : 1 ≤ q₂ := by omega
  have hle : rankNormalCon hq₁ e₁ he₁ N₁ ≤ rankNormalCon hq₂ e₂ he₂ N₂ := by
    intro x y hxy
    rcases rankNormalCon_iff.mp hxy with ⟨hx, hy⟩ | hnu | rfl
    · exact rankNormalCon_iff.mpr (Or.inl ⟨by omega, by omega⟩)
    · have hxrank : rank x = q₁ := he₁ ▸ greenJ_iff_rank_eq.mp (nuRel_iff_coe.mp hnu).1
      have hyrank : rank y = q₁ := he₁ ▸ greenJ_iff_rank_eq.mp (nuRel_iff_coe.mp hnu).2.1
      exact rankNormalCon_iff.mpr (Or.inl ⟨by omega, by omega⟩)
    · exact (rankNormalCon hq₂ e₂ he₂ N₂).refl x
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hbot₁ : reesCon (isTwoSidedIdeal_rankIdeal X (q₂ - 1)) ≤ rankNormalCon hq₁ e₁ he₁ N₁ :=
    heq ▸ (by rw [← rankNormalCon_bot_eq_reesCon hq₂ e₂ he₂, rankNormalCon_le_iff]; exact bot_le)
  cases nonempty_fintype X
  have hq₂le : q₂ ≤ Fintype.card X := by simpa [← he₂] using rank_le_card e₂.val
  by_cases h1 : q₁ = 1
  · obtain ⟨a, b, hab⟩ := (Fintype.one_lt_card_iff_nontrivial (α := X)).mp (by omega)
    have ha_rank : rank (constElem a) = 1 := rank_constElem a
    have hb_rank : rank (constElem b) = 1 := rank_constElem b
    have hrel : reesCon (isTwoSidedIdeal_rankIdeal X (q₂ - 1)) (constElem a) (constElem b) :=
      reesCon_iff.mpr (Or.inr ⟨by rw [mem_rankIdeal_iff, ha_rank]; omega,
        by rw [mem_rankIdeal_iff, hb_rank]; omega⟩)
    rcases rankNormalCon_iff.mp (hbot₁ hrel) with ⟨hale, _⟩ | hnu | hce
    · omega
    · have him := greenL_iff_im_eq.mp
        (nuRel_sub_greenH (isStableJClass_greenJClass_of_finite e₁.val) hnu).greenL
      have ha_mem : a ∈ im (constElem a) := ⟨a, rfl⟩
      rw [him] at ha_mem
      obtain ⟨_, hba⟩ := ha_mem
      exact hab hba.symm
    · exact hab (congrArg (fun f : EndRight X ↦ f.unop a) hce)
  · obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
    have ha_rank : rank (constElem a) = 1 := rank_constElem a
    have hrel : reesCon (isTwoSidedIdeal_rankIdeal X (q₂ - 1)) e₁.val (constElem a) :=
      reesCon_iff.mpr (Or.inr ⟨by rw [mem_rankIdeal_iff, he₁]; omega,
        by rw [mem_rankIdeal_iff, ha_rank]; omega⟩)
    rcases rankNormalCon_iff.mp (hbot₁ hrel) with ⟨hele, _⟩ | hnu | hec
    · omega
    · have hrank : rank e₁.val = rank (constElem a) :=
        greenJ_iff_rank_eq.mp (nuRel_sub_greenH
          (isStableJClass_greenJClass_of_finite e₁.val) hnu).greenD.greenJ
      omega
    · have hrank : rank e₁.val = rank (constElem a) := congrArg rank hec
      omega

end RankNormalConAPI

section MalcevSteps

private lemma eq_constElem_of_rank_le_one {X : Type*} [Finite X] {w : EndRight X}
    (hw : rank w ≤ 1) (z : X) : w = constElem (w.unop z) := by
  have hsub : Subsingleton (im w) := Finite.card_le_one_iff_subsingleton.mp hw
  refine EndRight.ext fun a ↦ ?_
  have heq : (⟨w.unop a, ⟨a, rfl⟩⟩ : im w) = ⟨w.unop z, ⟨z, rfl⟩⟩ := Subsingleton.elim _ _
  exact congrArg Subtype.val heq

/-- **Mal'cev Step 1**: Every nontrivial congruence `σ : Con (EndRight X)` (`σ ≠ ⊥`) on a finite
type `X` contains `reesCon (isTwoSidedIdeal_rankIdeal X 1)` (identifies all constant maps). -/
theorem reesCon_rankIdeal_one_le_of_ne_bot {X : Type*} [Finite X] {σ : Con (EndRight X)}
    (hσ : σ ≠ ⊥) : reesCon (isTwoSidedIdeal_rankIdeal X 1) ≤ σ := by
  classical
  have hpair : ∃ f g : EndRight X, σ f g ∧ f ≠ g := by
    by_contra! h
    apply hσ; ext f g
    exact ⟨fun hfg ↦ h f g hfg, fun heq ↦ heq ▸ σ.refl f⟩
  obtain ⟨f, g, hfg, hne⟩ := hpair
  have hex : ∃ z : X, f.unop z ≠ g.unop z := by by_contra! h; exact hne (EndRight.ext h)
  obtain ⟨z, hz⟩ := hex
  have hconst : ∀ u v : X, σ (constElem u) (constElem v) := by
    intro u v
    have hleft : σ (constElem (f.unop z)) (constElem (g.unop z)) := by
      simpa only [constElem_mul] using σ.mul (σ.refl (constElem z)) hfg
    let φ : EndRight X := EndRight.of X fun t ↦ if t = f.unop z then u else v
    have hright := σ.mul hleft (σ.refl φ)
    have hu : constElem (f.unop z) * φ = constElem u := by rw [constElem_mul]; simp [φ]
    have hv : constElem (g.unop z) * φ = constElem v := by
      rw [constElem_mul]; simp [φ, hz.symm]
    rwa [hu, hv] at hright
  intro x y hxy
  rcases reesCon_iff.mp hxy with rfl | ⟨hx, hy⟩
  · exact σ.refl x
  · rw [mem_rankIdeal_iff] at hx hy
    rw [eq_constElem_of_rank_le_one hx z, eq_constElem_of_rank_le_one hy z]
    exact hconst (x.unop z) (y.unop z)

private lemma exists_idem_mul_left_eq_of_finite {X : Type*} [Finite X] (f : EndRight X) :
    ∃ e : IdempotentPoset (EndRight X), ∃ s : EndRight X,
      s * f = e.val ∧ rank e.val = rank f := by
  obtain ⟨e_val, he_idem, heL⟩ := (isRegular_endRight X).exists_isIdempotentElem_greenL f
  obtain ⟨s, hs⟩ := greenLLE_monoid_iff.mp heL.1
  exact ⟨⟨e_val, he_idem⟩, s, hs, greenJ_iff_rank_eq.mp heL.greenD.greenJ⟩

private lemma exists_update_rank_drop {X : Type*} [Finite X] (e h : EndRight X)
    {q : ℕ} (hq : 3 ≤ q) (he : rank e = q) (hh : rank h = q - 1) :
    ∃ w : EndRight X, rank (h * w) = q - 2 ∧ q - 1 ≤ rank (e * w) := by
  classical
  cases nonempty_fintype X
  have hh2 : 2 ≤ Fintype.card (im h) := by
    rw [← Nat.card_eq_fintype_card, ← rank_def, hh]; omega
  obtain ⟨c₁, c₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (im h))
  have hc₁ : c₁.1 ∈ im h := c₁.2
  have hc₂ : c₂.1 ∈ im h := c₂.2
  have hne' : c₁.1 ≠ c₂.1 := fun hval ↦ hne (Subtype.ext hval)
  let φ : X → X := Function.update id c₂.1 c₁.1
  let w : EndRight X := EndRight.of X φ
  have him_h : im (h * w) = im h \ {c₂.1} := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      change φ (h.unop x) ∈ im h \ {c₂.1}
      by_cases hxc : h.unop x = c₂.1
      · rw [hxc, show φ c₂.1 = c₁.1 from Function.update_self c₂.1 c₁.1 id]
        exact ⟨hc₁, fun hmem ↦ hne' (Set.mem_singleton_iff.mp hmem)⟩
      · rw [show φ (h.unop x) = h.unop x from Function.update_of_ne hxc c₁.1 id]
        exact ⟨⟨x, rfl⟩, fun hmem ↦ hxc (Set.mem_singleton_iff.mp hmem)⟩
    · rintro ⟨⟨x, rfl⟩, hy2⟩
      refine ⟨x, ?_⟩
      change φ (h.unop x) = h.unop x
      exact Function.update_of_ne (fun hmem ↦ hy2 (Set.mem_singleton_iff.mp hmem)) c₁.1 id
  have hrank_h : rank (h * w) = q - 2 := by
    have hdiff : (im h \ {c₂.1}).ncard = (im h).ncard - 1 := Set.ncard_sdiff_singleton_of_mem hc₂
    have hnc_h : (im h).ncard = q - 1 := by rw [← Nat.card_coe_set_eq, ← rank_def, hh]
    rw [rank_def, him_h, Nat.card_coe_set_eq, hdiff, hnc_h]
    omega
  have him_e : im e \ {c₂.1} ⊆ im (e * w) := by
    rintro y ⟨⟨x, rfl⟩, hy2⟩
    refine ⟨x, ?_⟩
    change φ (e.unop x) = e.unop x
    exact Function.update_of_ne (fun hmem ↦ hy2 (Set.mem_singleton_iff.mp hmem)) c₁.1 id
  have hrank_e : q - 1 ≤ rank (e * w) := by
    have hle : (im e \ {c₂.1}).ncard ≤ rank (e * w) := by
      simpa only [rank_def, Nat.card_coe_set_eq] using natCard_subset_le_of_finite him_e
    have hnc_e : (im e).ncard = q := by rw [← Nat.card_coe_set_eq, ← rank_def, he]
    have hsub_le : (im e).ncard - 1 ≤ (im e \ {c₂.1}).ncard := by
      by_cases hc2e : c₂.1 ∈ im e
      · rw [Set.ncard_sdiff_singleton_of_mem hc2e]
      · rw [Set.sdiff_singleton_eq_self hc2e]; omega
    omega
  exact ⟨w, hrank_h, hrank_e⟩

private lemma reesCon_rankIdeal_le_of_rank_lt_aux {X : Type*} [Finite X] {σ : Con (EndRight X)} :
    ∀ q : ℕ, ∀ f g : EndRight X, σ f g → rank f = q → rank g < q →
      reesCon (isTwoSidedIdeal_rankIdeal X q) ≤ σ
  | 0, _, _, _, _, hlt => by omega
  | 1, f, g, _, hf, hlt => by
    have : Nonempty X := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have him : im f = ∅ := Set.eq_empty_of_isEmpty (im f)
      simp only [rank_def, him, Nat.card_coe_set_eq, Set.ncard_empty] at hf
      omega
    have := one_le_rank g
    omega
  | q + 2, f, g, hσ, hf, hlt => by
    have hne_fg : f ≠ g := fun heq ↦ by rw [heq] at hf; omega
    have hσ_ne : σ ≠ ⊥ := fun hbot ↦ hne_fg (by rw [hbot] at hσ; exact hσ)
    have hstep1 : reesCon (isTwoSidedIdeal_rankIdeal X 1) ≤ σ :=
      reesCon_rankIdeal_one_le_of_ne_bot hσ_ne
    obtain ⟨e, s, hsf, he_rank⟩ := exists_idem_mul_left_eq_of_finite f
    let h := s * g
    have heh : σ e.val h := by rw [← hsf]; exact σ.mul (σ.refl s) hσ
    have hh_le : rank h ≤ q + 1 := by
      have h1 := (rank_mul_le_right s g).trans_lt hlt
      change rank h < q + 2 at h1
      omega
    have he_card : rank e.val ≤ Nat.card X := by
      cases nonempty_fintype X; simpa [Nat.card_eq_fintype_card] using rank_le_card e.val
    have hrees_pred : reesCon (isTwoSidedIdeal_rankIdeal X (q + 1)) ≤ σ := by
      cases q with
      | zero => exact hstep1
      | succ k =>
        obtain ⟨p, hp_rank⟩ :=
          exists_idempotent_rank_eq (X := X) (by omega : 1 ≤ k + 2) (by omega : k + 2 ≤ Nat.card X)
        by_cases hlt_pred : rank h < k + 2
        · obtain ⟨u, v, huv⟩ := greenJLE_monoid_iff.mp
            (greenJLE_iff_rank_le.mpr
              (by rw [hp_rank, he_rank, hf]; omega : rank p.val ≤ rank e.val))
          have hpσ : σ p.val (u * h * v) := by
            rw [← huv]; exact σ.mul (σ.mul (σ.refl u) heh) (σ.refl v)
          exact reesCon_rankIdeal_le_of_rank_lt_aux (k + 2) p.val (u * h * v) hpσ hp_rank
            ((rank_mul_le_left (u * h) v).trans_lt ((rank_mul_le_right u h).trans_lt hlt_pred))
        · obtain ⟨w, _, hew_rank⟩ :=
            exists_update_rank_drop e.val h (by omega : 3 ≤ k + 3) (by omega) (by omega)
          obtain ⟨u, v, huv⟩ := greenJLE_monoid_iff.mp
            (greenJLE_iff_rank_le.mpr
              (by rw [hp_rank]; exact hew_rank : rank p.val ≤ rank (e.val * w)))
          have hpσ : σ p.val (u * (h * w) * v) := by
            rw [← huv]; exact σ.mul (σ.mul (σ.refl u) (σ.mul heh (σ.refl w))) (σ.refl v)
          have hsub_lt : rank (u * (h * w) * v) < k + 2 := by
            have h1 := (rank_mul_le_left (u * (h * w)) v).trans (rank_mul_le_right u (h * w))
            omega
          exact reesCon_rankIdeal_le_of_rank_lt_aux (k + 2) p.val (u * (h * w) * v)
            hpσ hp_rank hsub_lt
    intro x y hxy
    rcases reesCon_iff.mp hxy with rfl | ⟨hx, hy⟩
    · exact σ.refl x
    · rw [mem_rankIdeal_iff] at hx hy
      obtain ⟨u₁, v₁, hu₁⟩ := greenJLE_monoid_iff.mp
        ((greenJLE_iff_rank_le (f := x) (g := e.val)).mpr (by rw [he_rank, hf]; exact hx))
      obtain ⟨u₂, v₂, hu₂⟩ := greenJLE_monoid_iff.mp
        ((greenJLE_iff_rank_le (f := y) (g := e.val)).mpr (by rw [he_rank, hf]; exact hy))
      have hxσ : σ x (u₁ * h * v₁) := by
        rw [← hu₁]; exact σ.mul (σ.mul (σ.refl u₁) heh) (σ.refl v₁)
      have hyσ : σ y (u₂ * h * v₂) := by
        rw [← hu₂]; exact σ.mul (σ.mul (σ.refl u₂) heh) (σ.refl v₂)
      have hx_le : rank (u₁ * h * v₁) ≤ q + 1 :=
        (rank_mul_le_left (u₁ * h) v₁).trans ((rank_mul_le_right u₁ h).trans hh_le)
      have hy_le : rank (u₂ * h * v₂) ≤ q + 1 :=
        (rank_mul_le_left (u₂ * h) v₂).trans ((rank_mul_le_right u₂ h).trans hh_le)
      exact σ.trans hxσ
        (σ.trans (hrees_pred (reesCon_iff.mpr (Or.inr ⟨hx_le, hy_le⟩))) (σ.symm hyσ))

/-- **Mal'cev Step 2 (Rank-drop propagation)**: If `σ f g` with `rank g < rank f`, then
`reesCon (isTwoSidedIdeal_rankIdeal X (rank f)) ≤ σ`. -/
theorem reesCon_rankIdeal_le_of_rank_lt {X : Type*} [Finite X] {σ : Con (EndRight X)}
    {f g : EndRight X} (hσ : σ f g) (hlt : rank g < rank f) :
    reesCon (isTwoSidedIdeal_rankIdeal X (rank f)) ≤ σ :=
  reesCon_rankIdeal_le_of_rank_lt_aux (rank f) f g hσ rfl hlt

private lemma rank_range_lt_of_not_injective {A X : Type*} [Finite A] [Finite X]
    {k : A → X} (hninj : ¬ Function.Injective k) :
    Nat.card (Set.range k) < Nat.card A := by
  classical
  cases nonempty_fintype A; cases nonempty_fintype X
  have hle : Nat.card (Set.range k) ≤ Nat.card A := by
    rw [← Set.image_univ]
    exact (natCard_image_le_of_finite k (Set.univ : Set A)).trans_eq (by simp)
  refine lt_of_le_of_ne hle fun heq ↦ hninj ?_
  have hcard : Fintype.card A = Fintype.card (Set.range k) := by
    simpa only [Nat.card_eq_fintype_card] using heq.symm
  have hbij := (Fintype.bijective_iff_surjective_and_card (Set.rangeFactorization k)).mpr
    ⟨Set.rangeFactorization_surjective, hcard⟩
  intro a₁ a₂ ha
  exact hbij.1 (Subtype.ext ha)

private lemma reesCon_rankIdeal_le_of_im_ne {X : Type*} [Finite X] {σ : Con (EndRight X)}
    {f g : EndRight X} (hσ : σ f g) (hrank : rank f = rank g) (him : im f ≠ im g) :
    reesCon (isTwoSidedIdeal_rankIdeal X (rank f)) ≤ σ := by
  classical
  by_cases h1 : rank f ≤ 1
  · have hne : f ≠ g := fun heq ↦ him (congrArg im heq)
    have hσ_ne : σ ≠ ⊥ := fun hbot ↦ hne (by rw [hbot] at hσ; exact hσ)
    have hf1 : rank f = 1 := by
      have : Nonempty X := by
        by_contra hneX; rw [not_nonempty_iff] at hneX
        exact hne (EndRight.ext fun x ↦ (IsEmpty.false x).elim)
      have := one_le_rank f; omega
    rw [hf1]
    exact reesCon_rankIdeal_one_le_of_ne_bot hσ_ne
  · have hq2 : 2 ≤ rank f := by omega
    have hnot_sub : ¬ im g ⊆ im f := fun hsub ↦
      him (eq_of_subset_of_natCard_le_of_finite hsub (le_of_eq hrank)).symm
    obtain ⟨z, hzg, hzf⟩ := Set.not_subset.mp hnot_sub
    cases nonempty_fintype X
    have hcard_g : 1 < Fintype.card (im g) := by
      rw [← Nat.card_eq_fintype_card, ← rank_def, ← hrank]; omega
    obtain ⟨z', hz'⟩ := Fintype.exists_ne_of_one_lt_card hcard_g ⟨z, hzg⟩
    have hz'_ne : z'.1 ≠ z := fun heq ↦ hz' (Subtype.ext heq)
    let φ : X → X := Function.update id z z'.1
    let w : EndRight X := EndRight.of X φ
    have hfw : f * w = f := EndRight.ext fun x ↦ by
      have hfx : f.unop x ≠ z := fun heq ↦ hzf (heq ▸ ⟨x, rfl⟩)
      change φ (f.unop x) = f.unop x
      exact Function.update_of_ne hfx z'.1 id
    have hgw_im : im (g * w) = im g \ {z} := by
      ext y; refine ⟨?_, ?_⟩
      · rintro ⟨x, rfl⟩; change φ (g.unop x) ∈ im g \ {z}
        by_cases hxz : g.unop x = z
        · rw [hxz, show φ z = z'.1 from Function.update_self z z'.1 id]
          exact ⟨z'.2, fun hmem ↦ hz'_ne (Set.mem_singleton_iff.mp hmem)⟩
        · rw [show φ (g.unop x) = g.unop x from Function.update_of_ne hxz z'.1 id]
          exact ⟨⟨x, rfl⟩, fun hmem ↦ hxz (Set.mem_singleton_iff.mp hmem)⟩
      · rintro ⟨⟨x, rfl⟩, hy⟩
        refine ⟨x, ?_⟩
        change φ (g.unop x) = g.unop x
        exact Function.update_of_ne (fun hmem ↦ hy (Set.mem_singleton_iff.mpr hmem)) z'.1 id
    have hgw_lt : rank (g * w) < rank (f * w) := by
      have hssub : im (g * w) ⊂ im g := by
        rw [hgw_im]; exact ⟨Set.sdiff_subset, fun hsub ↦ (hsub hzg).2 rfl⟩
      rw [hfw, hrank]; exact natCard_ssubset_lt_of_finite hssub
    rw [← hfw]
    exact reesCon_rankIdeal_le_of_rank_lt (σ.mul hσ (σ.refl w)) hgw_lt

private lemma reesCon_rankIdeal_le_of_not_ker_le {X : Type*} [Finite X] {σ : Con (EndRight X)}
    {f g : EndRight X} (hσ : σ f g) (hrank : rank f = rank g)
    (hnker : ¬ Setoid.ker g.unop ≤ Setoid.ker f.unop) :
    reesCon (isTwoSidedIdeal_rankIdeal X (rank f)) ≤ σ := by
  classical
  have hex : ∃ x₁ x₂ : X, g.unop x₁ = g.unop x₂ ∧ f.unop x₁ ≠ f.unop x₂ := by
    by_contra! h; apply hnker; intro x y hxy; by_contra hne; exact hne (h x y hxy)
  obtain ⟨x₁, x₂, hg12, hf12⟩ := hex
  let y₀ : im f := ⟨f.unop x₁, ⟨x₁, rfl⟩⟩
  let s : im f → X := fun y ↦
    if y.1 = f.unop x₁ then x₁ else if y.1 = f.unop x₂ then x₂ else Classical.choose y.2
  have hs_sec : ∀ y : im f, f.unop (s y) = y.1 := fun y ↦ by
    dsimp only [s]; split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · exact Classical.choose_spec y.2
  let u : EndRight X := EndRight.of X fun x ↦ if hx : x ∈ im f then s ⟨x, hx⟩ else s y₀
  have huf_im : im (u * f) = im f := by
    refine Set.Subset.antisymm (im_mul_subset_right u f) fun y hy ↦ ⟨y, ?_⟩
    change f.unop (u.unop y) = y
    have hu : u.unop y = s ⟨y, hy⟩ := by simp only [u, of_unop, hy, ↓reduceDIte]
    rw [hu]; exact hs_sec ⟨y, hy⟩
  have huf_rank : rank (u * f) = rank f := by rw [rank_def, rank_def, huf_im]
  have hug_im : im (u * g) ⊆ Set.range (g.unop ∘ s) := by
    rintro _ ⟨x, rfl⟩; change g.unop (u.unop x) ∈ Set.range (g.unop ∘ s)
    dsimp only [u, of_unop]; split_ifs with hx
    · exact ⟨⟨x, hx⟩, rfl⟩
    · exact ⟨y₀, rfl⟩
  have hninj : ¬ Function.Injective (g.unop ∘ s) := by
    intro hinj
    have hy₁ : (⟨f.unop x₁, ⟨x₁, rfl⟩⟩ : im f) = ⟨f.unop x₂, ⟨x₂, rfl⟩⟩ := by
      apply hinj
      change g.unop (s ⟨f.unop x₁, ⟨x₁, rfl⟩⟩) = g.unop (s ⟨f.unop x₂, ⟨x₂, rfl⟩⟩)
      have hs₁ : s ⟨f.unop x₁, ⟨x₁, rfl⟩⟩ = x₁ := by simp only [s, ↓reduceIte]
      have hs₂ : s ⟨f.unop x₂, ⟨x₂, rfl⟩⟩ = x₂ := by simp only [s, hf12.symm, ↓reduceIte]
      rw [hs₁, hs₂, hg12]
    exact hf12 (congrArg Subtype.val hy₁)
  have hug_lt : rank (u * g) < rank (u * f) := by
    have hlt := rank_range_lt_of_not_injective hninj
    have hle := natCard_subset_le_of_finite hug_im
    change rank (u * g) ≤ Nat.card (Set.range (g.unop ∘ s)) at hle
    change Nat.card (Set.range (g.unop ∘ s)) < rank f at hlt
    omega
  rw [← huf_rank]
  exact reesCon_rankIdeal_le_of_rank_lt (σ.mul (σ.refl u) hσ) hug_lt

/-- **Mal'cev Step 3 (Non-$\mathcal{H}$-pair propagation)**: If `σ f g` with `rank f = rank g` and
`¬ GreenH f g`, then `reesCon (isTwoSidedIdeal_rankIdeal X (rank f)) ≤ σ`. -/
theorem reesCon_rankIdeal_le_of_not_greenH {X : Type*} [Finite X] {σ : Con (EndRight X)}
    {f g : EndRight X} (hσ : σ f g) (hrank : rank f = rank g) (hnH : ¬ GreenH f g) :
    reesCon (isTwoSidedIdeal_rankIdeal X (rank f)) ≤ σ := by
  rw [greenH_iff_im_eq_and_ker_eq] at hnH
  by_cases him : im f = im g
  · have hker : Setoid.ker f.unop ≠ Setoid.ker g.unop := fun hk ↦ hnH ⟨him, hk⟩
    by_cases hle₁ : Setoid.ker g.unop ≤ Setoid.ker f.unop
    · have hle₂ : ¬ Setoid.ker f.unop ≤ Setoid.ker g.unop := fun h2 ↦ hker (le_antisymm h2 hle₁)
      rw [hrank]
      exact reesCon_rankIdeal_le_of_not_ker_le (σ.symm hσ) hrank.symm hle₂
    · exact reesCon_rankIdeal_le_of_not_ker_le hσ hrank hle₁
  · exact reesCon_rankIdeal_le_of_im_ne hσ hrank him

/-- **Mal'cev Step 4 ($\mathcal{H}$-pair lower bound)**: If `σ f g` with `f ≠ g` and
`GreenH f g`, then `reesCon (isTwoSidedIdeal_rankIdeal X (rank f - 1)) ≤ σ`. -/
theorem reesCon_rankIdeal_pred_le_of_greenH_ne {X : Type*} [Finite X] {σ : Con (EndRight X)}
    {f g : EndRight X} (hσ : σ f g) (hne : f ≠ g) (hH : GreenH f g) :
    reesCon (isTwoSidedIdeal_rankIdeal X (rank f - 1)) ≤ σ := by
  classical
  obtain ⟨s, hs⟩ := isRegular_endRight X f
  let e : IdempotentPoset (EndRight X) := ⟨f * s, hs.isIdempotentElem_mul_right⟩
  have hRef : GreenR f e.val :=
    ⟨⟨WithOne.coe f, by rw [← WithOne.coe_mul]; exact congrArg WithOne.coe hs.eq⟩,
     ⟨WithOne.coe s, (WithOne.coe_mul f s).symm⟩⟩
  have hu : WithOne.coe f * WithOne.coe s = WithOne.coe e.val := (WithOne.coe_mul f s).symm
  have hv : WithOne.coe e.val * WithOne.coe f = WithOne.coe f := by
    rw [← WithOne.coe_mul]; exact congrArg WithOne.coe hs.eq
  let ρ := greenLClassEquiv hu hv
  let h : EndRight X := g * s
  have hgL : g ∈ greenLClass f := hH.greenL.symm
  have hfL : f ∈ greenLClass f := GreenL.refl f
  have hne_he : h ≠ e.val := fun heq ↦ by
    have hρeq : ρ ⟨g, hgL⟩ = ρ ⟨f, hfL⟩ := Subtype.ext heq
    exact hne (congrArg Subtype.val (ρ.injective hρeq)).symm
  have hHe : GreenH e.val h := by
    have hRgh : GreenR g h := by
      have h1 := greenR_greenLClassEquiv hu hv ⟨g, hgL⟩
      rwa [show (greenLClassEquiv hu hv ⟨g, hgL⟩).1 = h from rfl] at h1
    exact ⟨(ρ ⟨g, hgL⟩).2.symm, hRef.symm.trans (hH.greenR.trans hRgh)⟩
  have he_rank : rank e.val = rank f := greenJ_iff_rank_eq.mp hRef.symm.greenD.greenJ
  have hσeh : σ e.val h := σ.mul hσ (σ.refl s)
  have heh_mul : e.val * h = h := e.isIdempotent.mul_eq_right_of_greenRLE hHe.greenR.symm.1
  have hex_y : ∃ y ∈ im e.val, h.unop y ≠ y := by
    by_contra! hy; apply hne_he.symm; refine EndRight.ext fun x ↦ ?_
    have heh_x : h.unop (e.val.unop x) = h.unop x :=
      congrArg (fun k : EndRight X ↦ k.unop x) heh_mul
    rw [← heh_x]; exact (hy (e.val.unop x) ⟨x, rfl⟩).symm
  obtain ⟨y, hy_im, hy_ne⟩ := hex_y
  let y' := h.unop y
  have hy'_im : y' ∈ im e.val := (greenL_iff_im_eq.mp hHe.greenL).symm ▸ ⟨y, rfl⟩
  let u : EndRight X := EndRight.of X fun x ↦
    if x ∈ im e.val then (if x = y' then y else x) else y
  have hu_im : im u = im e.val \ {y'} := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩; dsimp only [u, of_unop]; split_ifs with hx hxy'
      · exact ⟨hy_im, fun hmem ↦ hy_ne (Set.mem_singleton_iff.mp hmem).symm⟩
      · exact ⟨hx, fun hmem ↦ hxy' (Set.mem_singleton_iff.mp hmem)⟩
      · exact ⟨hy_im, fun hmem ↦ hy_ne (Set.mem_singleton_iff.mp hmem).symm⟩
    · rintro ⟨hz_im, hzy'⟩; refine ⟨z, ?_⟩
      have hne_zy' : z ≠ y' := fun hmem ↦ hzy' (Set.mem_singleton_iff.mpr hmem)
      simp only [u, of_unop, hz_im, ↓reduceIte, hne_zy']
  have hu_rank : rank u = rank f - 1 := by
    have hdiff : (im e.val \ {y'}).ncard = (im e.val).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem hy'_im
    have hnc_e : (im e.val).ncard = rank f := by rw [← Nat.card_coe_set_eq, ← rank_def, he_rank]
    rw [rank_def, hu_im, Nat.card_coe_set_eq, hdiff, hnc_e]
  have hue : u * e.val = u := EndRight.ext fun x ↦ by
    change e.val.unop (u.unop x) = u.unop x
    exact idem_unop_apply_mem (hu_im ▸ ⟨x, rfl⟩ : u.unop x ∈ im e.val \ {y'}).1
  have hy'_mem_uh : y' ∈ im (u * h) := by
    refine ⟨y, ?_⟩
    change h.unop (u.unop y) = y'
    have hu_y : u.unop y = y := by dsimp only [u, of_unop]; split_ifs <;> rfl
    rw [hu_y]
  have him_ne : im (u * e.val) ≠ im (u * h) := fun heq ↦ by
    have hy'_in_ue : y' ∈ im (u * e.val) := heq ▸ hy'_mem_uh
    rw [hue, hu_im] at hy'_in_ue
    exact hy'_in_ue.2 rfl
  have huh_le : rank (u * h) ≤ rank (u * e.val) := by rw [hue]; exact rank_mul_le_left u h
  have hσu : σ (u * e.val) (u * h) := σ.mul (σ.refl u) hσeh
  have hue_rank : rank (u * e.val) = rank f - 1 := by rw [hue, hu_rank]
  rcases lt_or_eq_of_le huh_le with hlt | heq_rank
  · rw [← hue_rank]; exact reesCon_rankIdeal_le_of_rank_lt hσu hlt
  · rw [← hue_rank]; exact reesCon_rankIdeal_le_of_not_greenH hσu heq_rank.symm fun hHu ↦
      him_ne (greenL_iff_im_eq.mp hHu.greenL)

end MalcevSteps

section MalcevClassification

/-- **Mal'cev's Congruence Classification Theorem (1952), existence**: every proper congruence
`σ ≠ ⊤` on `Semigroup.EndRight X` (`[Finite X]`) is equal to `rankNormalCon hq₁ e he N` for some
rank `1 ≤ q ≤ Nat.card X`, idempotent `e` of rank `q`, and normal subgroup
`N ◁ IdempotentPoset.MaximalSubgroup e`. -/
theorem exists_eq_rankNormalCon_of_ne_top {X : Type*} [Finite X] {σ : Con (EndRight X)}
    (hσ : σ ≠ ⊤) :
    ∃ (q : ℕ) (hq₁ : 1 ≤ q) (_ : q ≤ Nat.card X)
      (e : IdempotentPoset (EndRight X)) (he : rank e.val = q)
      (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) (_ : N.Normal),
      σ = rankNormalCon hq₁ e he N := by
  classical
  have hnt_X : Nontrivial X := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton (EndRight X) := ⟨fun _ _ ↦ EndRight.ext fun _ ↦ Subsingleton.elim _ _⟩
    have : Subsingleton (Con (EndRight X)) :=
      ⟨fun c d ↦ Con.ext fun x y ↦ by
        rw [Subsingleton.elim x y]; exact ⟨fun _ ↦ d.refl y, fun _ ↦ c.refl y⟩⟩
    exact hσ (Subsingleton.elim σ ⊤)
  have hex_top : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.card X ∧
      ¬ reesCon (isTwoSidedIdeal_rankIdeal X k) ≤ σ := by
    refine ⟨Nat.card X, Nat.card_pos, le_rfl, fun hle ↦ hσ ?_⟩
    rw [reesCon_rankIdeal_natCard] at hle; exact le_antisymm le_top hle
  let q := Nat.find hex_top
  have hq_spec := Nat.find_spec hex_top
  have hq₁ : 1 ≤ q := hq_spec.1
  have hq₂ : q ≤ Nat.card X := hq_spec.2.1
  have hnot_q : ¬ reesCon (isTwoSidedIdeal_rankIdeal X q) ≤ σ := hq_spec.2.2
  have hrees_pred : reesCon (isTwoSidedIdeal_rankIdeal X (q - 1)) ≤ σ := by
    by_cases hqeq : q = 1
    · rw [hqeq, Nat.sub_self, reesCon_rankIdeal_zero]; exact bot_le
    · by_contra hnot; exact Nat.find_min hex_top (by omega) ⟨by omega, by omega, hnot⟩
  let e : IdempotentPoset (EndRight X) := rankIdem hq₁ hq₂
  have he : rank e.val = q := rank_rankIdem hq₁ hq₂
  let N : Subgroup (IdempotentPoset.MaximalSubgroup e) := conNormalSubgroup σ e
  have hD : IsStableJClass (greenJClass e.val) := isStableJClass_greenJClass_of_finite e.val
  refine ⟨q, hq₁, hq₂, e, he, N, inferInstance, le_antisymm ?_ ?_⟩
  · intro x y hxy
    by_cases hxeqy : x = y
    · exact rankNormalCon_iff.mpr (Or.inr (Or.inr hxeqy))
    have hnot_gt : ∀ a b : EndRight X,
        σ a b → a ≠ b → q < rank a → rank b ≤ rank a → False := by
      intro a b hab hne hqa hba
      rcases lt_or_eq_of_le hba with hlt | heq
      · exact hnot_q ((reesCon_rankIdeal_mono X (le_of_lt hqa)).trans
          (reesCon_rankIdeal_le_of_rank_lt hab hlt))
      · by_cases hH : GreenH a b
        · exact hnot_q ((reesCon_rankIdeal_mono X (by omega : q ≤ rank a - 1)).trans
            (reesCon_rankIdeal_pred_le_of_greenH_ne hab hne hH))
        · exact hnot_q ((reesCon_rankIdeal_mono X (le_of_lt hqa)).trans
            (reesCon_rankIdeal_le_of_not_greenH hab heq.symm hH))
    have hx_le : rank x ≤ q := by
      by_contra hgt; push Not at hgt
      rcases le_total (rank y) (rank x) with hle | hle
      · exact hnot_gt x y hxy hxeqy hgt hle
      · exact hnot_gt y x (σ.symm hxy) (Ne.symm hxeqy) (lt_of_lt_of_le hgt hle) hle
    have hy_le : rank y ≤ q := by
      by_contra hgt; push Not at hgt
      rcases le_total (rank x) (rank y) with hle | hle
      · exact hnot_gt y x (σ.symm hxy) (Ne.symm hxeqy) hgt hle
      · exact hnot_gt x y hxy hxeqy (lt_of_lt_of_le hgt hle) hle
    by_cases hxq : rank x = q
    · have hyq : rank y = q := by
        by_contra hne_q
        exact hnot_q (hxq ▸ reesCon_rankIdeal_le_of_rank_lt hxy (by omega))
      have hH : GreenH x y := by
        by_contra hnH
        exact hnot_q (hxq ▸ reesCon_rankIdeal_le_of_not_greenH hxy (hxq.trans hyq.symm) hnH)
      have hxJ : x ∈ greenJClass e.val := by
        rw [greenJClass_eq_rankDClass he, mem_rankDClass_iff, hxq]
      have hyJ : y ∈ greenJClass e.val := by
        rw [greenJClass_eq_rankDClass he, mem_rankDClass_iff, hyq]
      exact rankNormalCon_iff.mpr (Or.inr (Or.inl
        ((con_inter_greenH_on_greenJClass_eq_nuRel σ hD x y).mp ⟨hxJ, hyJ, hxy, hH⟩)))
    · have hyq : rank y ≠ q := fun hyq' ↦
        hnot_q (hyq' ▸ reesCon_rankIdeal_le_of_rank_lt (σ.symm hxy) (by omega))
      exact rankNormalCon_iff.mpr (Or.inl ⟨by omega, by omega⟩)
  · intro x y hxy
    rcases rankNormalCon_iff.mp hxy with ⟨hx, hy⟩ | hnu | rfl
    · exact hrees_pred (reesCon_iff.mpr (Or.inr ⟨hx, hy⟩))
    · exact ((con_inter_greenH_on_greenJClass_eq_nuRel σ hD x y).mpr hnu).2.2.1
    · exact σ.refl x

/-- **Mal'cev's Congruence Classification Theorem (1952), canonical uniqueness**: for any fixed
family of rank-$q$ idempotents `Semigroup.EndRight.rankIdem`, every proper congruence `σ ≠ ⊤`
on `Semigroup.EndRight X` (`[Finite X]`) is represented by a **unique** pair `(q, N)` with
`1 ≤ q ≤ Nat.card X` and `N ◁ MaximalSubgroup (rankIdem ...)`. -/
theorem existsUnique_rank_normalSubgroup_eq_of_ne_top {X : Type*} [Finite X]
    {σ : Con (EndRight X)} (hσ : σ ≠ ⊤) :
    ∃! p : Σ q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X},
        {N : Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2)) // N.Normal},
      @rankNormalCon X _ p.1.1 p.1.2.1 (rankIdem p.1.2.1 p.1.2.2)
        (rank_rankIdem p.1.2.1 p.1.2.2) p.2.1 p.2.2 = σ := by
  obtain ⟨q, hq₁, hq₂, e, he, N, hN, heq⟩ := exists_eq_rankNormalCon_of_ne_top hσ
  obtain ⟨N', hN', hcon⟩ := exists_normal_rankNormalCon_eq hq₁ he (rank_rankIdem hq₁ hq₂) N
  refine ⟨⟨⟨q, hq₁, hq₂⟩, ⟨N', hN'⟩⟩, (heq.trans hcon).symm, ?_⟩
  rintro ⟨⟨q', hq'₁, hq'₂⟩, ⟨M, hM⟩⟩ hσM
  have hEq :
      @rankNormalCon X _ q' hq'₁ (rankIdem hq'₁ hq'₂) (rank_rankIdem hq'₁ hq'₂) M hM =
        @rankNormalCon X _ q hq₁ (rankIdem hq₁ hq₂) (rank_rankIdem hq₁ hq₂) N' hN' :=
    hσM.trans (heq.trans hcon)
  have hq_eq : q' = q := by
    rcases lt_trichotomy q' q with hlt | heqq | hgt
    · exact False.elim ((@rankNormalCon_lt_of_rank_lt X _ q' q hq'₁ hlt
        (rankIdem hq'₁ hq'₂) (rank_rankIdem hq'₁ hq'₂) (rankIdem hq₁ hq₂) (rank_rankIdem hq₁ hq₂)
        M hM N' hN').ne hEq)
    · exact heqq
    · exact False.elim ((@rankNormalCon_lt_of_rank_lt X _ q q' hq₁ hgt
        (rankIdem hq₁ hq₂) (rank_rankIdem hq₁ hq₂) (rankIdem hq'₁ hq'₂) (rank_rankIdem hq'₁ hq'₂)
        N' hN' M hM).ne hEq.symm)
  subst hq_eq
  have hM_eq : M = N' := by
    have hsub := congrArg (fun c ↦ conNormalSubgroup c (rankIdem hq'₁ hq'₂)) hEq
    simpa only [@conNormalSubgroup_rankNormalCon _ _ _ hq'₁ _ _ M hM,
      @conNormalSubgroup_rankNormalCon _ _ _ hq'₁ _ _ N' hN'] using hsub
  subst hM_eq
  rfl

end MalcevClassification

end Semigroup.EndRight

namespace Con

open Semigroup Semigroup.EndRight
open PaperLib.Semigroup.EndRight (im rank_def)
open scoped PaperLib.Semigroup.EndRight

/-- **Chain property (Mal'cev 1952)**: the congruence lattice `Con (Semigroup.EndRight X)` on any
finite type `X` is totally ordered (`Std.Total`). -/
theorem isTotal_endRight (X : Type*) [Finite X] :
    Std.Total (α := Con (EndRight X)) (· ≤ ·) := by
  refine ⟨fun σ₁ σ₂ ↦ ?_⟩
  by_cases h1 : σ₁ = ⊤
  · exact Or.inr (h1 ▸ le_top)
  by_cases h2 : σ₂ = ⊤
  · exact Or.inl (h2 ▸ le_top)
  obtain ⟨q₁, hq₁, _, e₁, he₁, N₁, hN₁, rfl⟩ := exists_eq_rankNormalCon_of_ne_top h1
  obtain ⟨q₂, hq₂, _, e₂, he₂, N₂, hN₂, rfl⟩ := exists_eq_rankNormalCon_of_ne_top h2
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact Or.inl (rankNormalCon_lt_of_rank_lt hq₁ hlt e₁ he₁ e₂ he₂ N₁ N₂).le
  · obtain ⟨N₂', hN₂', hcon⟩ := exists_normal_rankNormalCon_eq hq₂ he₂ he₁ N₂
    rw [hcon]
    rcases (isTotal_normalSubgroup_maximalSubgroup e₁).total ⟨N₁, hN₁⟩ ⟨N₂', hN₂'⟩ with hle | hle
    · exact Or.inl ((rankNormalCon_le_iff hq₁ e₁ he₁ N₁ N₂').mpr hle)
    · exact Or.inr ((@rankNormalCon_le_iff _ _ _ hq₁ e₁ he₁ N₂' N₁ hN₂' _).mpr hle)
  · exact Or.inr (rankNormalCon_lt_of_rank_lt hq₂ hgt e₂ he₂ e₁ he₁ N₂ N₁).le

/-- Finiteness of `Con (Semigroup.EndRight X)` for any finite type `X`. -/
theorem finite_endRight (X : Type*) [Finite X] : Finite (Con (EndRight X)) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

local instance instFiniteConEndRight (X : Type*) [Finite X] : Finite (Con (EndRight X)) :=
  finite_endRight X

private theorem chainHeight_eq_natCard_of_isTotal {α : Type*} [PartialOrder α] [Finite α]
    (htot : Std.Total (α := α) (· ≤ ·)) : Order.chainHeight α = Nat.card α := by
  classical
  cases nonempty_fintype α
  refine le_antisymm (Order.chainHeight_le_natCard α) ?_
  have hchain : IsChain (· ≤ ·) ((Finset.univ : Finset α) : Set α) :=
    fun x _ y _ _ ↦ htot.total x y
  simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using
    Order.card_le_chainHeight_of_isChain hchain

private noncomputable def conEndRightEquivSigma {X : Type*} [Finite X]
    (hX : 2 ≤ Nat.card X) :
    Con (EndRight X) ≃
      Option (Σ q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X},
        {N : Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2)) // N.Normal}) := by
  classical
  refine
    { toFun := fun σ ↦
        if h : σ = ⊤ then none
        else some (Classical.choose (existsUnique_rank_normalSubgroup_eq_of_ne_top h))
      invFun := fun
        | none => ⊤
        | some p => @rankNormalCon X _ p.1.1 p.1.2.1 (rankIdem p.1.2.1 p.1.2.2)
            (rank_rankIdem p.1.2.1 p.1.2.2) p.2.1 p.2.2
      left_inv := fun σ ↦ by
        by_cases h : σ = ⊤
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact (Classical.choose_spec (existsUnique_rank_normalSubgroup_eq_of_ne_top h)).1
      right_inv := fun p ↦ by
        cases p with
        | none => simp
        | some p =>
          have hne :
              @rankNormalCon X _ p.1.1 p.1.2.1 (rankIdem p.1.2.1 p.1.2.2)
                (rank_rankIdem p.1.2.1 p.1.2.2) p.2.1 p.2.2 ≠ ⊤ :=
            (@rankNormalCon_lt_top X _ hX p.1.1 p.1.2.1 (rankIdem p.1.2.1 p.1.2.2)
              (rank_rankIdem p.1.2.1 p.1.2.2) p.2.1 p.2.2).ne
          simp only [hne, ↓reduceDIte, Option.some.injEq]
          symm
          exact (Classical.choose_spec (existsUnique_rank_normalSubgroup_eq_of_ne_top hne)).2
            p rfl }

private lemma natCard_normalSubgroup_rankIdem {X : Type*} [Finite X] {q : ℕ}
    (hq₁ : 1 ≤ q) (hq₂ : q ≤ Nat.card X) :
    Nat.card {N : Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem hq₁ hq₂)) // N.Normal} =
      if q ≤ 1 then 1 else if q = 2 then 2 else if q = 4 then 4 else 3 := by
  let e := rankIdem hq₁ hq₂
  have him : Nat.card (im e.val) = q := by rw [← rank_def]; exact rank_rankIdem hq₁ hq₂
  rw [natCard_normalSubgroup_maximalSubgroup e]
  split_ifs with h1 h2 h4
  · exact Equiv.Perm.natCard_normalSubgroup_of_card_le_one (by rw [him]; exact h1)
  · exact Equiv.Perm.natCard_normalSubgroup_of_card_eq_two (by rw [him]; exact h2)
  · exact Equiv.Perm.natCard_normalSubgroup_of_card_eq_four (by rw [him]; exact h4)
  · refine Equiv.Perm.natCard_normalSubgroup_of_card_eq_three_or_five_le (by rw [him]; omega)

private lemma sum_normalCount_Icc (r : ℕ) :
    1 + ∑ q ∈ Finset.Icc 1 r, (if q ≤ 1 then 1 else if q = 2 then 2 else if q = 4 then 4 else 3) =
      if r ≤ 1 then r + 1 else if r ≤ 3 then 3 * r - 2 else 3 * r - 1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge k 4 with hk4 | hk4
    · interval_cases k <;> decide
    · have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      have h1 : ¬ k + 1 ≤ 1 := by omega
      have h2 : k + 1 ≠ 2 := by omega
      have h4 : k + 1 ≠ 4 := by omega
      have hk1 : ¬ k ≤ 1 := by omega
      have hk3 : ¬ k ≤ 3 := by omega
      have hk13 : ¬ k + 1 ≤ 3 := by omega
      simp only [h1, ↓reduceIte, h2, h4, hk1, hk3, hk13] at ih ⊢
      omega

private theorem natCard_endRight_of_two_le {X : Type*} [Finite X] (hX : 2 ≤ Nat.card X) :
    Nat.card (Con (EndRight X)) =
      if Nat.card X ≤ 3 then 3 * Nat.card X - 2 else 3 * Nat.card X - 1 := by
  classical
  have : Finite (Con (EndRight X)) := finite_endRight X
  rw [Nat.card_congr (conEndRightEquivSigma hX)]
  have : ∀ q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X},
      Finite (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2)) := fun q ↦
    Finite.of_injective IdempotentPoset.MaximalSubgroup.val
      (fun _ _ ↦ IdempotentPoset.MaximalSubgroup.ext)
  have : ∀ q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X},
      Finite (Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2))) := fun q ↦
    Finite.of_injective
      (fun N : Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2)) ↦
        fun g ↦ decide (g ∈ N))
      (fun N₁ N₂ h ↦ SetLike.ext fun g ↦ by simpa using congr_fun h g)
  have : ∀ q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X},
      Finite {N : Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2)) //
        N.Normal} :=
    fun _ ↦ Subtype.finite
  have : Fintype {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X} :=
    Fintype.ofEquiv (Finset.Icc 1 (Nat.card X))
      { toFun := fun q ↦ ⟨q.1, Finset.mem_Icc.mp q.2⟩
        invFun := fun q ↦ ⟨q.1, Finset.mem_Icc.mpr q.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  have : Fintype (Σ q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X},
      {N : Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2)) // N.Normal}) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, Nat.card_sigma]
  have hsum : (∑ q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X}, Nat.card
      {N : Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2)) // N.Normal}) =
      ∑ q ∈ Finset.Icc 1 (Nat.card X),
        (if q ≤ 1 then 1 else if q = 2 then 2 else if q = 4 then 4 else 3) := by
    have hq_fn : ∀ q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X}, Nat.card
        {N : Subgroup (IdempotentPoset.MaximalSubgroup (rankIdem q.2.1 q.2.2)) // N.Normal} =
        (if q.1 ≤ 1 then 1 else if q.1 = 2 then 2 else if q.1 = 4 then 4 else 3) :=
      fun q ↦ natCard_normalSubgroup_rankIdem q.2.1 q.2.2
    simp_rw [hq_fn]
    refine Finset.sum_nbij' (fun q : {q : ℕ // 1 ≤ q ∧ q ≤ Nat.card X} ↦ q.1)
      (fun q ↦ if h : q ∈ Finset.Icc 1 (Nat.card X) then ⟨q, Finset.mem_Icc.mp h⟩
        else ⟨1, le_rfl, by omega⟩) (fun q _ ↦ Finset.mem_Icc.mpr q.2)
      (fun _ _ ↦ Finset.mem_univ _) (fun q _ ↦ by simp [Finset.mem_Icc.mpr q.2])
      (fun q hq ↦ by simp [hq]) (fun _ _ ↦ rfl)
  rw [add_comm, hsum, sum_normalCount_Icc (Nat.card X)]
  have hn1 : ¬ Nat.card X ≤ 1 := by omega
  simp only [hn1, ↓reduceIte]

/-- Exact congruence count for `EndRight X` when `X` is empty (`Nat.card X = 0`): `1`. -/
theorem natCard_endRight_of_isEmpty {X : Type*} [IsEmpty X] :
    Nat.card (Con (EndRight X)) = 1 := by
  have : Subsingleton (EndRight X) := ⟨fun _ _ ↦ EndRight.ext fun x ↦ (IsEmpty.false x).elim⟩
  have : Subsingleton (Con (EndRight X)) :=
    ⟨fun c d ↦ Con.ext fun x y ↦ by
      rw [Subsingleton.elim x y]; exact ⟨fun _ ↦ d.refl y, fun _ ↦ c.refl y⟩⟩
  exact Nat.card_unique

/-- Exact chain height of `Con (EndRight X)` when `X` is empty: `1`. -/
theorem chainHeight_endRight_of_isEmpty {X : Type*} [IsEmpty X] :
    Order.chainHeight (Con (EndRight X)) = 1 := by
  have : Finite (Con (EndRight X)) := finite_endRight X
  rw [chainHeight_eq_natCard_of_isTotal (isTotal_endRight X), natCard_endRight_of_isEmpty]

/-- Exact congruence count for `EndRight X` when `1 ≤ Nat.card X ≤ 3`: `3 * Nat.card X - 2`. -/
theorem natCard_endRight_of_le_three {X : Type*} [Finite X]
    (h1 : 1 ≤ Nat.card X) (h3 : Nat.card X ≤ 3) :
    Nat.card (Con (EndRight X)) = 3 * Nat.card X - 2 := by
  by_cases hle1 : Nat.card X = 1
  · have : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have : Subsingleton (EndRight X) := ⟨fun _ _ ↦ EndRight.ext fun _ ↦ Subsingleton.elim _ _⟩
    have : Subsingleton (Con (EndRight X)) :=
      ⟨fun c d ↦ Con.ext fun x y ↦ by
        rw [Subsingleton.elim x y]; exact ⟨fun _ ↦ d.refl y, fun _ ↦ c.refl y⟩⟩
    rw [Nat.card_unique, hle1]
  · rw [natCard_endRight_of_two_le (by omega)]
    simp only [h3, ↓reduceIte]

/-- Exact chain height of `Con (EndRight X)` when `1 ≤ Nat.card X ≤ 3`: `3 * Nat.card X - 2`. -/
theorem chainHeight_endRight_of_le_three {X : Type*} [Finite X]
    (h1 : 1 ≤ Nat.card X) (h3 : Nat.card X ≤ 3) :
    Order.chainHeight (Con (EndRight X)) = 3 * Nat.card X - 2 := by
  have : Finite (Con (EndRight X)) := finite_endRight X
  rw [chainHeight_eq_natCard_of_isTotal (isTotal_endRight X),
    natCard_endRight_of_le_three h1 h3]

/-- Exact congruence count for `EndRight X` when `4 ≤ Nat.card X`: `3 * Nat.card X - 1`. -/
theorem natCard_endRight_of_four_le {X : Type*} [Finite X] (h4 : 4 ≤ Nat.card X) :
    Nat.card (Con (EndRight X)) = 3 * Nat.card X - 1 := by
  have hn3 : ¬ Nat.card X ≤ 3 := by omega
  rw [natCard_endRight_of_two_le (by omega)]
  simp only [hn3, ↓reduceIte]

/-- Exact chain height of `Con (EndRight X)` when `4 ≤ Nat.card X`: `3 * Nat.card X - 1`. -/
theorem chainHeight_endRight_of_four_le {X : Type*} [Finite X] (h4 : 4 ≤ Nat.card X) :
    Order.chainHeight (Con (EndRight X)) = 3 * Nat.card X - 1 := by
  have : Finite (Con (EndRight X)) := finite_endRight X
  rw [chainHeight_eq_natCard_of_isTotal (isTotal_endRight X),
    natCard_endRight_of_four_le h4]

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `Fin 3`: `Order.chainHeight (Con (EndRight (Fin 3))) = 7`. -/
theorem chainHeight_endRight_fin_three :
    Order.chainHeight (Con (EndRight (Fin 3))) = 7 := by
  simpa using chainHeight_endRight_of_le_three (X := Fin 3) (by simp) (by simp)

/-- Non-vacuity witness on `Fin 4`: `Order.chainHeight (Con (EndRight (Fin 4))) = 11`. -/
theorem chainHeight_endRight_fin_four :
    Order.chainHeight (Con (EndRight (Fin 4))) = 11 := by
  simpa using chainHeight_endRight_of_four_le (X := Fin 4) (by simp)

end Con
