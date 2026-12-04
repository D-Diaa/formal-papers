module

public import PaperLib.Combinatorics.SetFamily.SchreierFamily.Union

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Higher-Order Schreier Convolutions, Regularity, and Cardinality Bounds

This module develops regular families of finite subsets of $\mathbb{N}$, admissible families and
the Schreier convolution operator $M * N$, bounded-cardinality families $\mathcal{A}_m$, the
higher-order Schreier hierarchy $\mathcal{S}_n$ ($n \in \mathbb{N}$), and the fundamental
convolution swapping bound $\mathcal{S}_n * \mathcal{A}_m \subseteq \mathcal{A}_m * \mathcal{S}_n$.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All public declarations live in `namespace PaperLib.Finset`.

## Main definitions

- `PaperLib.Finset.IsHereditaryFamily`, `PaperLib.Finset.IsFullHereditaryFamily`,
  `PaperLib.Finset.IsSpreadingFamily`: hereditary and spreading regularity predicates on families
  of finite subsets of $\mathbb{N}$.
- `PaperLib.Finset.IsFamilyAdmissible`, `PaperLib.Finset.schreierConv`: $M$-admissible successive
  tuples and the Schreier convolution operator $M * N$.
- `PaperLib.Finset.cardLeFamily`, `PaperLib.Finset.IsSchreierN`: bounded-cardinality families
  $\mathcal{A}_m$ and the higher-order Schreier hierarchy $\mathcal{S}_n$.

## Main results

- `PaperLib.Finset.isHereditaryFamily_isSchreier`, `PaperLib.Finset.isSpreadingFamily_isSchreier`,
  `PaperLib.Finset.isFullHereditaryFamily_isKSchreier`,
  `PaperLib.Finset.isSpreadingFamily_isKSchreier`,
  `PaperLib.Finset.exists_strictMonoOn_image_eq_of_injOn`: regularity of Schreier families and
  order-preserving reparametrization of upward shifts.
- `PaperLib.Finset.isFamilyAdmissible_iff_of_isSpreadingFamily`,
  `PaperLib.Finset.IsHereditaryFamily.schreierConv`,
  `PaperLib.Finset.IsSpreadingFamily.schreierConv`, `PaperLib.Finset.schreierConv_assoc`:
  spreading admissibility criterion, preservation of regularity, and associativity of convolution.
- `PaperLib.Finset.IsSchreierN.isHereditaryFamily`,
  `PaperLib.Finset.IsSchreierN.isSpreadingFamily`, `PaperLib.Finset.IsSchreierN.mono`,
  `PaperLib.Finset.schreierConv_isSchreierN`, `PaperLib.Finset.isSchreierN_two_iff_isSchreierConv`:
  regularity, monotonicity, semigroup law $\mathcal{S}_n * \mathcal{S}_m = \mathcal{S}_{n+m}$, and
  equivalence of $\mathcal{S}_2$ with disjoint Schreier unions.
- `PaperLib.Finset.schreierConv_isSchreierN_cardLe_subset`,
  `PaperLib.Finset.isSchreierN_succ_of_conv_cardLe`: convolution swapping
  $\mathcal{S}_n * \mathcal{A}_m \subseteq \mathcal{A}_m * \mathcal{S}_n$ and the level-climbing
  criterion into $\mathcal{S}_{n+1}$.

## References

- S. A. Argyros, S. Mercourakis, and A. Tsarpalias (1998), *Convex unconditionality and summability
  of weakly null sequences*, Israel Journal of Mathematics **107**, 157–193,
  `doi:10.1007/bf02764008`.
- R. Judd (1999), *A dichotomy on Schreier sets*, Studia Mathematica **132** (3), 245–256,
  `doi:10.4064/sm-132-3-245-256`.
- S. A. Argyros and S. Todorcevic (2005), *Ramsey Methods in Analysis*, Birkhäuser,
  `doi:10.1007/3-7643-7360-1`.
- V. Farmaki and S. Negrepontis (2007), *Schreier sets in Ramsey theory*, Transactions of the
  American Mathematical Society, `doi:10.1090/s0002-9947-07-04323-1`.
- S. Jukna (2011), *Extremal Combinatorics*, Springer, `doi:10.1007/978-3-642-17364-6`.

## Tags

combinatorics, set families, Schreier family, Schreier convolution, hereditary families
-/

public section

open _root_.Finset
open scoped Function

namespace PaperLib.Finset

private lemma card_filter_fin_Ico {n a b : ℕ} (hb : b ≤ n) :
    (univ.filter fun u : Fin n ↦ a ≤ (u : ℕ) ∧ (u : ℕ) < b).card = b - a := by
  have hbij : (univ.filter fun u : Fin n ↦ a ≤ (u : ℕ) ∧ (u : ℕ) < b) =
      (Ico a b).attach.image fun u ↦ ⟨u.1, (mem_Ico.mp u.2).2.trans_le hb⟩ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_Ico]
    exact ⟨fun h ↦ ⟨u.1, h, Fin.ext rfl⟩, fun ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ hw⟩
  rw [hbij, card_image_of_injOn (fun x _ y _ h ↦ Subtype.ext (congrArg Fin.val h)),
    card_attach, Nat.card_Ico]

private lemma min'_congr {A B : Finset ℕ} (h : A = B) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.min' hA = B.min' hB := by
  subst h; rfl

private lemma fin_family_cast {r : ℕ} {k : Fin r → ℕ} (E : ∀ j, Fin (k j) → Finset ℕ)
    {j₁ j₂ : Fin r} (hj : j₁ = j₂) (s : Fin (k j₂)) :
    E j₁ (Fin.cast (congrArg k hj.symm) s) = E j₂ s := by
  subst hj; rfl

private lemma exists_orderEmbOfFin_eq {α : Type*} [LinearOrder α] (s : Finset α) {x : α}
    (hx : x ∈ s) : ∃ i : Fin s.card, s.orderEmbOfFin rfl i = x :=
  (Set.ext_iff.mp (range_orderEmbOfFin s rfl) x).mpr (mem_coe.mpr hx)

private lemma biUnion_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    (f : α → Finset ℕ) :
    (univ.biUnion fun i : Fin s.card ↦ f (s.orderEmbOfFin rfl i)) = s.biUnion f := by
  ext x; simp only [mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨s.orderEmbOfFin rfl i, orderEmbOfFin_mem s rfl i, hi⟩,
    fun ⟨a, ha, hfa⟩ ↦ let ⟨i, hi⟩ := exists_orderEmbOfFin_eq s ha; ⟨i, hi ▸ hfa⟩⟩

/-! ### 1. Regular families: hereditary and spreading closure -/

section RegularFamilies

/-- A family `M : Finset ℕ → Prop` is hereditary if it is closed under passing to non-empty
subsets. -/
def IsHereditaryFamily (M : Finset ℕ → Prop) : Prop :=
  ∀ {E F : Finset ℕ}, F ⊆ E → F.Nonempty → M E → M F

/-- Definitional unfolding of `PaperLib.Finset.IsHereditaryFamily`. -/
theorem isHereditaryFamily_def {M : Finset ℕ → Prop} :
    IsHereditaryFamily M ↔ ∀ {E F : Finset ℕ}, F ⊆ E → F.Nonempty → M E → M F := Iff.rfl

/-- Subset closure projection for `PaperLib.Finset.IsHereditaryFamily`. -/
theorem IsHereditaryFamily.subset {M : Finset ℕ → Prop} (hM : IsHereditaryFamily M)
    {E F : Finset ℕ} (hFE : F ⊆ E) (hF : F.Nonempty) (hE : M E) : M F :=
  hM hFE hF hE

/-- A family `M : Finset ℕ → Prop` is full-hereditary if it is closed under all subsets, including
the empty set whenever `M` is inhabited. -/
def IsFullHereditaryFamily (M : Finset ℕ → Prop) : Prop :=
  ∀ {E F : Finset ℕ}, F ⊆ E → M E → M F

/-- Definitional unfolding of `PaperLib.Finset.IsFullHereditaryFamily`. -/
theorem isFullHereditaryFamily_def {M : Finset ℕ → Prop} :
    IsFullHereditaryFamily M ↔ ∀ {E F : Finset ℕ}, F ⊆ E → M E → M F := Iff.rfl

/-- Subset closure projection for `PaperLib.Finset.IsFullHereditaryFamily`. -/
theorem IsFullHereditaryFamily.subset {M : Finset ℕ → Prop} (hM : IsFullHereditaryFamily M)
    {E F : Finset ℕ} (hFE : F ⊆ E) (hE : M E) : M F :=
  hM hFE hE

/-- Every full-hereditary family is hereditary on non-empty subsets. -/
theorem IsFullHereditaryFamily.isHereditaryFamily {M : Finset ℕ → Prop}
    (hM : IsFullHereditaryFamily M) : IsHereditaryFamily M :=
  fun hFE _ hE ↦ hM hFE hE

/-- A hereditary family containing `∅` is full-hereditary. -/
theorem IsHereditaryFamily.isFullHereditaryFamily_of_empty {M : Finset ℕ → Prop}
    (hM : IsHereditaryFamily M) (h0 : M ∅) : IsFullHereditaryFamily M := fun {E F} hFE hE ↦ by
  by_cases hF : F.Nonempty
  · exact hM hFE hF hE
  · rw [not_nonempty_iff_eq_empty.mp hF]; exact h0

/-- Characterization of `IsFullHereditaryFamily` in terms of `IsHereditaryFamily` and `∅`. -/
theorem isFullHereditaryFamily_iff {M : Finset ℕ → Prop} :
    IsFullHereditaryFamily M ↔ IsHereditaryFamily M ∧ ∀ E, M E → M ∅ :=
  ⟨fun h ↦ ⟨IsFullHereditaryFamily.isHereditaryFamily h, fun _ hE ↦ h (empty_subset _) hE⟩,
    fun ⟨hM, h0⟩ _ F hFE hE ↦ by
      by_cases hF : F.Nonempty
      · exact hM hFE hF hE
      · rw [not_nonempty_iff_eq_empty.mp hF]; exact h0 _ hE⟩

/-- A family `M : Finset ℕ → Prop` is spreading if it is preserved under injective maps `f` on `E`
that satisfy `x ≤ f x` for every `x ∈ E`. -/
def IsSpreadingFamily (M : Finset ℕ → Prop) : Prop :=
  ∀ {E : Finset ℕ} {f : ℕ → ℕ}, Set.InjOn f E → (∀ x ∈ E, x ≤ f x) → M E → M (E.image f)

/-- Definitional unfolding of `PaperLib.Finset.IsSpreadingFamily`. -/
theorem isSpreadingFamily_def {M : Finset ℕ → Prop} :
    IsSpreadingFamily M ↔
      ∀ {E : Finset ℕ} {f : ℕ → ℕ}, Set.InjOn f E → (∀ x ∈ E, x ≤ f x) → M E → M (E.image f) :=
  Iff.rfl

/-- Upward-shift closure projection for `PaperLib.Finset.IsSpreadingFamily`. -/
theorem IsSpreadingFamily.image {M : Finset ℕ → Prop} (hM : IsSpreadingFamily M)
    {E : Finset ℕ} {f : ℕ → ℕ} (hinj : Set.InjOn f E) (hle : ∀ x ∈ E, x ≤ f x) (hE : M E) :
    M (E.image f) :=
  hM hinj hle hE

/-- The Schreier family `PaperLib.Finset.IsSchreier` is hereditary on non-empty subsets. -/
theorem isHereditaryFamily_isSchreier : IsHereditaryFamily IsSchreier :=
  fun hFE hF hE ↦ hE.subset hFE hF

/-- The Schreier family `PaperLib.Finset.IsSchreier` is spreading. -/
theorem isSpreadingFamily_isSchreier : IsSpreadingFamily IsSchreier :=
  fun hinj hle hE ↦ hE.image_of_injOn_of_le hinj hle

/-- Every weighted `(p, q)`-Schreier family is hereditary on non-empty subsets. -/
theorem isHereditaryFamily_isWeightedSchreier (p q : ℕ) :
    IsHereditaryFamily (IsWeightedSchreier p q) :=
  fun hFE hF hE ↦ hE.subset hFE hF

/-- Every weighted `(p, q)`-Schreier family is spreading. -/
theorem isSpreadingFamily_isWeightedSchreier (p q : ℕ) :
    IsSpreadingFamily (IsWeightedSchreier p q) :=
  fun hinj hle hE ↦ hE.image_of_injOn_of_le hinj hle

/-- Every `k`-Schreier union family `IsKSchreier k` is full-hereditary. -/
theorem isFullHereditaryFamily_isKSchreier (k : ℕ) : IsFullHereditaryFamily (IsKSchreier k) :=
  fun hFE hE ↦ hE.subset hFE

/-- Every `k`-Schreier union family `IsKSchreier k` is hereditary. -/
theorem isHereditaryFamily_isKSchreier (k : ℕ) : IsHereditaryFamily (IsKSchreier k) :=
  IsFullHereditaryFamily.isHereditaryFamily (isFullHereditaryFamily_isKSchreier k)

/-- Every `k`-Schreier union family `IsKSchreier k` is spreading. -/
theorem isSpreadingFamily_isKSchreier (k : ℕ) : IsSpreadingFamily (IsKSchreier k) :=
  fun hinj hle hE ↦ hE.image_of_injOn_of_le hinj hle

/-- Given an injective upward shift `f` on `E : Finset ℕ`, the unique order-preserving bijection
`g` from `E` onto `E.image f` also satisfies `x ≤ g x` for every `x ∈ E`. -/
theorem exists_strictMonoOn_image_eq_of_injOn {E : Finset ℕ} {f : ℕ → ℕ}
    (hinj : Set.InjOn f E) (hle : ∀ x ∈ E, x ≤ f x) :
    ∃ g : ℕ → ℕ, StrictMonoOn g E ∧ (∀ x ∈ E, x ≤ g x) ∧ E.image g = E.image f := by
  classical
  let F := E.image f
  have hcard : F.card = E.card := card_image_of_injOn hinj
  let eE := E.orderIsoOfFin rfl
  let eF := F.orderIsoOfFin hcard
  let g : ℕ → ℕ := fun x ↦ if hx : x ∈ E then (eF (eE.symm ⟨x, hx⟩) : ℕ) else x
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxE : x ∈ E := mem_coe.mp hx
    have hyE : y ∈ E := mem_coe.mp hy
    dsimp only [g]
    simp only [hxE, hyE, ↓reduceDIte]
    exact eF.strictMono (eE.symm.strictMono (Subtype.mk_lt_mk.mpr hxy))
  · intro x hx
    obtain ⟨j, hj⟩ : ∃ j : Fin E.card, (eE j : ℕ) = x :=
      ⟨eE.symm ⟨x, hx⟩, congrArg Subtype.val (eE.apply_symm_apply ⟨x, hx⟩)⟩
    have hj_symm : eE.symm ⟨x, hx⟩ = j := eE.injective (Subtype.ext (by simp [hj]))
    have hge : (eE j : ℕ) ≤ (eF j : ℕ) := by
      by_contra hlt
      have hlt' : (eF j : ℕ) < (eE j : ℕ) := Nat.lt_of_not_ge hlt
      let S : Finset (Fin E.card) := univ.filter fun i ↦ j ≤ i
      let T : Finset (Fin E.card) := univ.filter fun i ↦ (eE j : ℕ) ≤ (eF i : ℕ)
      have hS_card : S.card = E.card - (j : ℕ) := by
        have hS_eq : S = univ.filter fun i : Fin E.card ↦
            (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < E.card := by
          ext i; simp only [S, mem_filter, mem_univ, true_and]
          exact ⟨fun h ↦ ⟨Fin.le_def.mp h, i.isLt⟩, fun h ↦ Fin.le_def.mpr h.1⟩
        rw [hS_eq, card_filter_fin_Ico le_rfl]
      have hT_sub : T ⊆ univ.filter fun i : Fin E.card ↦ j < i := fun i hi ↦
        mem_filter.mpr ⟨mem_univ _, eF.strictMono.lt_iff_lt.mp (hlt'.trans_le (mem_filter.mp hi).2)⟩
      have hT_card_le : T.card ≤ E.card - ((j : ℕ) + 1) := by
        have hlt_eq : (univ.filter fun i : Fin E.card ↦ j < i) =
            univ.filter fun i : Fin E.card ↦ (j : ℕ) + 1 ≤ (i : ℕ) ∧ (i : ℕ) < E.card := by
          ext i; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h ↦ ⟨Nat.succ_le_of_lt (Fin.lt_def.mp h), i.isLt⟩,
            fun h ↦ Fin.lt_def.mpr (Nat.lt_of_succ_le h.1)⟩
        refine (card_le_card hT_sub).trans_eq ?_
        rw [hlt_eq, card_filter_fin_Ico le_rfl]
      let φ : Fin E.card → Fin E.card := fun i ↦
        eF.symm ⟨f (eE i : ℕ), mem_image_of_mem f (eE i).2⟩
      have hφ_inj : Set.InjOn φ S := fun a _ b _ hab ↦ by
        have hval := congrArg Subtype.val (eF.symm.injective hab)
        exact eE.injective (Subtype.ext (hinj (eE a).2 (eE b).2 hval))
      have hφ_maps : ∀ i ∈ S, φ i ∈ T := fun i hi ↦ by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hle1 : (eE j : ℕ) ≤ (eE i : ℕ) := eE.monotone (mem_filter.mp hi).2
        have hval : (eF (φ i) : ℕ) = f (eE i : ℕ) :=
          congrArg Subtype.val (eF.apply_symm_apply ⟨f (eE i : ℕ), mem_image_of_mem f (eE i).2⟩)
        rw [hval]
        exact hle1.trans (hle _ (eE i).2)
      have hS_le_T : S.card ≤ T.card := card_le_card_of_injOn φ hφ_maps hφ_inj
      have hj_lt : (j : ℕ) < E.card := j.isLt
      omega
    dsimp only [g]
    simp only [hx, ↓reduceDIte, hj_symm]
    exact hj ▸ hge
  · refine ext fun y ↦ ⟨fun hy ↦ ?_, fun hyF ↦ ?_⟩
    · obtain ⟨x, hxE, rfl⟩ := mem_image.mp hy
      dsimp only [g]
      simp only [hxE, ↓reduceDIte]
      exact (eF (eE.symm ⟨x, hxE⟩)).2
    · let k := eF.symm ⟨y, hyF⟩
      let x : ℕ := (eE k : ℕ)
      have hxE : x ∈ E := (eE k).2
      refine mem_image.mpr ⟨x, hxE, ?_⟩
      dsimp only [g]
      simp only [hxE, ↓reduceDIte]
      have hk_eq : eE.symm ⟨x, hxE⟩ = k := eE.symm_apply_apply k
      rw [hk_eq]
      exact congrArg Subtype.val (eF.apply_symm_apply ⟨y, hyF⟩)

end RegularFamilies

/-! ### 2. Admissible families and Schreier convolution -/

section Convolution

/-- A `k`-tuple `E : Fin k → Finset ℕ` is `M`-admissible if it is a successive family of non-empty
finite sets bounded below elementwise by a strictly monotone tuple `m : Fin k → ℕ` whose range lies
in `M`. At `k = 0`, this reduces to `M ∅`. -/
def IsFamilyAdmissible (M : Finset ℕ → Prop) {k : ℕ} (E : Fin k → Finset ℕ) : Prop :=
  ∃ m : Fin k → ℕ,
    StrictMono m ∧ M (Finset.univ.image m) ∧ IsSuccessiveFamily k E ∧
      ∀ i, (E i).Nonempty ∧ ∀ x ∈ E i, m i ≤ x

/-- Definitional unfolding of `PaperLib.Finset.IsFamilyAdmissible`. -/
theorem isFamilyAdmissible_def {M : Finset ℕ → Prop} {k : ℕ} {E : Fin k → Finset ℕ} :
    IsFamilyAdmissible M E ↔
      ∃ m : Fin k → ℕ,
        StrictMono m ∧ M (Finset.univ.image m) ∧ IsSuccessiveFamily k E ∧
          ∀ i, (E i).Nonempty ∧ ∀ x ∈ E i, m i ≤ x := Iff.rfl

/-- At `k = 0`, `IsFamilyAdmissible M E` holds if and only if `M ∅`. -/
@[simp, grind =]
theorem isFamilyAdmissible_zero_iff {M : Finset ℕ → Prop} {E : Fin 0 → Finset ℕ} :
    IsFamilyAdmissible M E ↔ M ∅ := by
  refine ⟨fun ⟨_, _, hM, _, _⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · simpa using hM
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using h0,
      isSuccessiveFamily_iff.mpr fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Every `M`-admissible tuple is a successive family. -/
theorem IsFamilyAdmissible.isSuccessiveFamily {M : Finset ℕ → Prop} {k : ℕ}
    {E : Fin k → Finset ℕ} (hE : IsFamilyAdmissible M E) : IsSuccessiveFamily k E :=
  let ⟨_, _, _, hsucc, _⟩ := hE; hsucc

/-- Every block in an `M`-admissible tuple is non-empty. -/
theorem IsFamilyAdmissible.nonempty {M : Finset ℕ → Prop} {k : ℕ} {E : Fin k → Finset ℕ}
    (hE : IsFamilyAdmissible M E) (i : Fin k) : (E i).Nonempty :=
  let ⟨_, _, _, _, hall⟩ := hE; (hall i).1

/-- Monotonicity of `IsFamilyAdmissible` in the outer family `M`. -/
theorem IsFamilyAdmissible.mono {M₁ M₂ : Finset ℕ → Prop} (hsub : ∀ F, M₁ F → M₂ F)
    {k : ℕ} {E : Fin k → Finset ℕ} (hE : IsFamilyAdmissible M₁ E) :
    IsFamilyAdmissible M₂ E :=
  let ⟨m, hm, hM, hsucc, hall⟩ := hE
  ⟨m, hm, hsub _ hM, hsucc, hall⟩

private lemma strictMono_min'_of_isSuccessiveFamily {k : ℕ} {E : Fin k → Finset ℕ}
    (hne : ∀ i, (E i).Nonempty) (hsucc : IsSuccessiveFamily k E) :
    StrictMono fun i ↦ (E i).min' (hne i) := fun _ _ hij ↦
  (min'_le_max' _ (hne _)).trans_lt
    ((isSuccessivePair_iff_max'_lt_min' (hne _) (hne _)).mp (hsucc hij))

/-- When `M` is spreading and `E : Fin k → Finset ℕ` is a successive family of non-empty blocks,
`IsFamilyAdmissible M E` holds if and only if the set of block minima belongs to `M`. -/
theorem isFamilyAdmissible_iff_of_isSpreadingFamily {M : Finset ℕ → Prop}
    (hM : IsSpreadingFamily M) {k : ℕ} {E : Fin k → Finset ℕ}
    (hne : ∀ i, (E i).Nonempty) (hsucc : IsSuccessiveFamily k E) :
    IsFamilyAdmissible M E ↔ M (Finset.univ.image fun i ↦ (E i).min' (hne i)) := by
  classical
  constructor
  · rintro ⟨m, hm, hMm, -, hall⟩
    let g : Fin k → ℕ := fun i ↦ (E i).min' (hne i)
    have hg_mono : StrictMono g := strictMono_min'_of_isSuccessiveFamily hne hsucc
    let f : ℕ → ℕ := fun a ↦ if h : ∃ i : Fin k, m i = a then g (Classical.choose h) else a
    let S := Finset.univ.image m
    have hf_apply : ∀ i : Fin k, f (m i) = g i := fun i ↦ by
      have hex : ∃ j : Fin k, m j = m i := ⟨i, rfl⟩
      have hchoose : Classical.choose hex = i := hm.injective (Classical.choose_spec hex)
      simp only [f, hex, ↓reduceDIte, hchoose]
    have hinj : Set.InjOn f S := fun a ha b hb hab ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp ha)
      obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hb)
      rw [hf_apply i, hf_apply j] at hab
      rw [hg_mono.injective hab]
    have hle : ∀ a ∈ S, a ≤ f a := fun a ha ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      rw [hf_apply i]
      exact (hall i).2 _ (min'_mem _ (hne i))
    have himg : S.image f = Finset.univ.image g := by
      ext y; simp only [mem_image, mem_univ, true_and, S]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, h ▸ (hf_apply i).symm⟩,
        fun ⟨i, h⟩ ↦ ⟨m i, ⟨i, rfl⟩, (hf_apply i).trans h⟩⟩
    exact himg ▸ hM hinj hle hMm
  · intro hmin
    refine ⟨fun i ↦ (E i).min' (hne i), strictMono_min'_of_isSuccessiveFamily hne hsucc,
      hmin, hsucc, fun i ↦ ⟨hne i, fun x hx ↦ min'_le _ x hx⟩⟩

/-- Unconditional characterization of `IsFamilyAdmissible M E` when `M` is spreading. -/
theorem isFamilyAdmissible_iff_isSuccessiveFamily_of_isSpreadingFamily {M : Finset ℕ → Prop}
    (hM : IsSpreadingFamily M) {k : ℕ} {E : Fin k → Finset ℕ} :
    IsFamilyAdmissible M E ↔
      IsSuccessiveFamily k E ∧
        ∃ hne : ∀ i, (E i).Nonempty, M (Finset.univ.image fun i ↦ (E i).min' (hne i)) :=
  ⟨fun hE ↦ ⟨hE.isSuccessiveFamily, hE.nonempty,
      (isFamilyAdmissible_iff_of_isSpreadingFamily hM hE.nonempty hE.isSuccessiveFamily).mp hE⟩,
    fun ⟨hsucc, hne, hmin⟩ ↦
      (isFamilyAdmissible_iff_of_isSpreadingFamily hM hne hsucc).mpr hmin⟩

/-- The Schreier convolution `M * N` (`schreierConv M N E`): `E = ∅`, or `E` is the union of an
`M`-admissible `k`-tuple (`1 ≤ k`) of sets belonging to `N`. -/
def schreierConv (M N : Finset ℕ → Prop) (E : Finset ℕ) : Prop :=
  E = ∅ ∨ ∃ (k : ℕ) (Eᵢ : Fin k → Finset ℕ),
    1 ≤ k ∧ IsFamilyAdmissible M Eᵢ ∧ (∀ i, N (Eᵢ i)) ∧ Finset.univ.biUnion Eᵢ = E

/-- Definitional unfolding of `PaperLib.Finset.schreierConv`. -/
theorem schreierConv_def {M N : Finset ℕ → Prop} {E : Finset ℕ} :
    schreierConv M N E ↔
      E = ∅ ∨ ∃ (k : ℕ) (Eᵢ : Fin k → Finset ℕ),
        1 ≤ k ∧ IsFamilyAdmissible M Eᵢ ∧ (∀ i, N (Eᵢ i)) ∧ Finset.univ.biUnion Eᵢ = E :=
  Iff.rfl

/-- The empty finset belongs to `schreierConv M N` for any families `M` and `N`. -/
@[simp, grind ←]
theorem schreierConv_empty (M N : Finset ℕ → Prop) : schreierConv M N ∅ :=
  Or.inl rfl

/-- Monotonicity of `schreierConv` in both family arguments. -/
theorem schreierConv.mono {M₁ M₂ N₁ N₂ : Finset ℕ → Prop}
    (hM : ∀ F, M₁ F → M₂ F) (hN : ∀ F, N₁ F → N₂ F) {E : Finset ℕ}
    (hE : schreierConv M₁ N₁ E) : schreierConv M₂ N₂ E := by
  rcases hE with rfl | ⟨k, Eᵢ, hk, hadm, hNᵢ, hU⟩
  · exact schreierConv_empty M₂ N₂
  · exact Or.inr ⟨k, Eᵢ, hk, hadm.mono hM, fun i ↦ hN _ (hNᵢ i), hU⟩

/-- If `E ∈ N` is non-empty and `{E.min' hE} ∈ M`, then `E ∈ schreierConv M N`. -/
theorem schreierConv_of_mem_right {M N : Finset ℕ → Prop} {E : Finset ℕ} (hE : E.Nonempty)
    (hNE : N E) (hMmin : M {E.min' hE}) : schreierConv M N E := by
  refine Or.inr ⟨1, fun _ ↦ E, le_rfl, ⟨fun _ ↦ E.min' hE, fun i j hij ↦
    absurd (Subsingleton.elim i j) hij.ne, ?_,
    isSuccessiveFamily_iff.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne,
    fun _ ↦ ⟨hE, fun x hx ↦ min'_le E x hx⟩⟩, fun _ ↦ hNE, by ext; simp⟩
  simpa using hMmin

/-- If `E ∈ M` and every singleton `{x}` (`x ∈ E`) belongs to `N`, then `E ∈ schreierConv M N`. -/
theorem schreierConv_of_mem_left {M N : Finset ℕ → Prop} {E : Finset ℕ} (hME : M E)
    (hNsing : ∀ x ∈ E, N {x}) : schreierConv M N E := by
  by_cases hE : E.Nonempty
  · let k := E.card
    let e := E.orderEmbOfFin rfl
    refine Or.inr ⟨k, fun i ↦ {e i}, hE.card_pos,
      ⟨e, e.strictMono, ?_, isSuccessiveFamily_iff.mpr fun _ _ hij ↦ ?_,
        fun i ↦ ⟨singleton_nonempty _, fun x hx ↦ (mem_singleton.mp hx).ge⟩⟩,
      fun i ↦ hNsing _ (orderEmbOfFin_mem E rfl i), ?_⟩
    · simpa [e] using hME
    · simp only [isSuccessivePair_singleton_left, mem_singleton]
      rintro _ rfl
      exact e.strictMono hij
    · ext x; simp only [mem_biUnion, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨i, h⟩ ↦ h ▸ orderEmbOfFin_mem E rfl i, fun hx ↦
        let ⟨i, hi⟩ := exists_orderEmbOfFin_eq E hx; ⟨i, hi.symm⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp hE]; exact schreierConv_empty M N

/-- Hereditary closure of `schreierConv M N` when `M` and `N` are hereditary on non-empty
subsets. -/
theorem IsHereditaryFamily.schreierConv {M N : Finset ℕ → Prop}
    (hM : IsHereditaryFamily M) (hN : IsHereditaryFamily N) :
    IsHereditaryFamily (schreierConv M N) := by
  intro E F hFE hF hE
  rcases hE with rfl | ⟨k, Eᵢ, hk, hadm, hNᵢ, hU⟩
  · exact absurd (subset_empty.mp hFE) hF.ne_empty
  · obtain ⟨m, hm, hMm, hsucc, hall⟩ := hadm
    let I : Finset (Fin k) := univ.filter fun i ↦ (F ∩ Eᵢ i).Nonempty
    have hI_ne : I.Nonempty := by
      obtain ⟨x, hxF⟩ := hF
      have hxE : x ∈ univ.biUnion Eᵢ := hU.symm ▸ hFE hxF
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxE
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, ⟨x, mem_inter.mpr ⟨hxF, hxi⟩⟩⟩⟩
    let r := I.card
    let emb := I.orderEmbOfFin rfl
    let Fᵢ : Fin r → Finset ℕ := fun j ↦ F ∩ Eᵢ (emb j)
    let m' : Fin r → ℕ := fun j ↦ m (emb j)
    have hFᵢ_ne : ∀ j : Fin r, (Fᵢ j).Nonempty := fun j ↦
      (mem_filter.mp (orderEmbOfFin_mem I rfl j)).2
    have hsub_m : univ.image m' ⊆ univ.image m := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem m (mem_univ (emb j))
    refine Or.inr ⟨r, Fᵢ, hI_ne.card_pos, ⟨m', hm.comp emb.strictMono, ?_, ?_, fun j ↦ ⟨hFᵢ_ne j,
        fun x hx ↦ (hall (emb j)).2 x (mem_inter.mp hx).2⟩⟩,
      fun j ↦ hN inter_subset_right (hFᵢ_ne j) (hNᵢ (emb j)), ?_⟩
    · exact hM hsub_m ((univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hI_ne.card_pos)).image m')
        hMm
    · exact isSuccessiveFamily_iff.mpr fun j₁ j₂ hj ↦
        ((hsucc (emb.strictMono hj)).mono_left inter_subset_right).mono_right inter_subset_right
    · ext x; simp only [mem_biUnion, mem_univ, true_and, Fᵢ, mem_inter]
      constructor
      · rintro ⟨j, hxF, _⟩; exact hxF
      · intro hxF
        have hxE : x ∈ univ.biUnion Eᵢ := hU.symm ▸ hFE hxF
        obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxE
        have hiI : i ∈ I := mem_filter.mpr ⟨mem_univ _, ⟨x, mem_inter.mpr ⟨hxF, hxi⟩⟩⟩
        obtain ⟨j, hj⟩ := (Set.ext_iff.mp (range_orderEmbOfFin I rfl) i).mpr (mem_coe.mpr hiI)
        exact ⟨j, hxF, hj ▸ hxi⟩

/-- Full-hereditary closure of `schreierConv M N` when `M` and `N` are hereditary on non-empty
subsets. -/
theorem IsFullHereditaryFamily.schreierConv {M N : Finset ℕ → Prop}
    (hM : IsHereditaryFamily M) (hN : IsHereditaryFamily N) :
    IsFullHereditaryFamily (schreierConv M N) :=
  IsHereditaryFamily.isFullHereditaryFamily_of_empty (IsHereditaryFamily.schreierConv hM hN)
    (schreierConv_empty M N)

/-- Spreading closure of `schreierConv M N` whenever `N` is spreading. -/
theorem IsSpreadingFamily.schreierConv {M N : Finset ℕ → Prop} (hN : IsSpreadingFamily N) :
    IsSpreadingFamily (schreierConv M N) := by
  intro E f hinj hle hE
  rcases hE with rfl | ⟨k, Eᵢ, hk, hadm, hNᵢ, hU⟩
  · simp
  · obtain ⟨g, hg_mono, hg_le, hg_img⟩ := exists_strictMonoOn_image_eq_of_injOn hinj hle
    rw [← hg_img]
    obtain ⟨m, hm, hMm, hsucc, hall⟩ := hadm
    have hEᵢ_sub : ∀ i, Eᵢ i ⊆ E := fun i ↦ hU ▸ subset_biUnion_of_mem Eᵢ (mem_univ i)
    refine Or.inr ⟨k, fun i ↦ (Eᵢ i).image g, hk,
      ⟨m, hm, hMm, isSuccessiveFamily_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩,
      fun i ↦ hN (hg_mono.injOn.mono (hEᵢ_sub i)) (fun x hx ↦ hg_le x (hEᵢ_sub i hx)) (hNᵢ i), ?_⟩
    · refine isSuccessivePair_def.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp hy₂
      exact hg_mono (hEᵢ_sub i hx₁) (hEᵢ_sub j hx₂) (hsucc hij x₁ hx₁ x₂ hx₂)
    · refine ⟨(hall i).1.image g, fun y hy ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact ((hall i).2 x hx).trans (hg_le x (hEᵢ_sub i hx))
    · rw [← hU]; ext y; simp only [mem_image, mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩, fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩⟩

private lemma finSigmaFinEquiv_lt_iff {r : ℕ} {k : Fin r → ℕ} (p₁ p₂ : (j : Fin r) × Fin (k j)) :
    finSigmaFinEquiv p₁ < finSigmaFinEquiv p₂ ↔
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ (p₁.2 : ℕ) < (p₂.2 : ℕ)) := by
  rcases p₁ with ⟨j₁, s₁⟩
  rcases p₂ with ⟨j₂, s₂⟩
  simp only [Fin.lt_def, finSigmaFinEquiv_apply]
  have hsum_eq : ∀ c : Fin r,
      (∑ i : Fin c, k (Fin.castLE c.2.le i)) =
        ∑ i : Fin r, if i < c then k i else 0 := fun c ↦ by
    rw [← sum_filter]
    refine sum_bij (fun i _ ↦ Fin.castLE c.2.le i)
      (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.1, (mem_filter.mp hj).2⟩, mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_mono : ∀ {a b : Fin r}, a < b →
      ∑ i : Fin a, k (Fin.castLE a.2.le i) + k a ≤ ∑ i : Fin b, k (Fin.castLE b.2.le i) := by
    intro a b hab
    rw [hsum_eq a, hsum_eq b]
    have hsplit : (∑ i : Fin r, if i < a then k i else 0) + k a =
        ∑ i : Fin r, ((if i < a then k i else 0) + (if i = a then k i else 0)) := by
      rw [sum_add_distrib]; simp
    rw [hsplit]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases h1 : i < a <;> by_cases h2 : i = a <;> by_cases h3 : i < b
    · exact absurd h2 (Fin.ne_of_lt h1)
    · exact absurd h2 (Fin.ne_of_lt h1)
    · simp [h1, h2, h3]
    · exact absurd (h1.trans hab) h3
    · simp [h2, hab]
    · exact absurd (h2 ▸ hab) h3
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · have h1 := hsum_mono hlt
    have hs₁ : (s₁ : ℕ) < k j₁ := s₁.isLt
    have hlt_nat : (j₁ : ℕ) < (j₂ : ℕ) := hlt
    constructor
    · intro _; exact Or.inl hlt_nat
    · intro _; omega
  · subst heq
    simp
  · have h1 := hsum_mono hgt
    have hs₂ : (s₂ : ℕ) < k j₂ := s₂.isLt
    have hnot_lt : ¬ (j₁ : ℕ) < (j₂ : ℕ) := Nat.not_lt.mpr hgt.le
    have hne : j₁ ≠ j₂ := hgt.ne'
    constructor
    · intro h; omega
    · rintro (h | ⟨h, _⟩)
      · exact absurd h hnot_lt
      · exact absurd h hne

/-- Associativity of Schreier convolution whenever the middle family `M` is spreading. -/
theorem schreierConv_assoc {L M N : Finset ℕ → Prop} (hM : IsSpreadingFamily M) {F : Finset ℕ} :
    schreierConv L (schreierConv M N) F ↔ schreierConv (schreierConv L M) N F := by
  by_cases hFne : F.Nonempty
  · constructor
    · rintro (rfl | ⟨r, B, hr, hadmL, hMN, hUB⟩)
      · exact absurd rfl hFne.ne_empty
      · obtain ⟨p, hp, hLp, hsuccB, hallB⟩ := hadmL
        have hdecomp : ∀ j : Fin r, ∃ (k : ℕ) (E : Fin k → Finset ℕ),
            1 ≤ k ∧ IsFamilyAdmissible M E ∧ (∀ s, N (E s)) ∧ univ.biUnion E = B j := fun j ↦ by
          rcases hMN j with h0 | hdec
          · exact absurd h0 (hallB j).1.ne_empty
          · exact hdec
        let k : Fin r → ℕ := fun j ↦ Classical.choose (hdecomp j)
        let E : ∀ j : Fin r, Fin (k j) → Finset ℕ := fun j ↦
          Classical.choose (Classical.choose_spec (hdecomp j))
        have hk : ∀ j, 1 ≤ k j := fun j ↦
          (Classical.choose_spec (Classical.choose_spec (hdecomp j))).1
        have hE_adm : ∀ j, IsFamilyAdmissible M (E j) := fun j ↦
          (Classical.choose_spec (Classical.choose_spec (hdecomp j))).2.1
        have hE_N : ∀ j s, N (E j s) := fun j ↦
          (Classical.choose_spec (Classical.choose_spec (hdecomp j))).2.2.1
        have hE_U : ∀ j, univ.biUnion (E j) = B j := fun j ↦
          (Classical.choose_spec (Classical.choose_spec (hdecomp j))).2.2.2
        let K := ∑ j : Fin r, k j
        let j0 : Fin r := ⟨0, hr⟩
        have hK_pos : 1 ≤ K :=
          (hk j0).trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j0))
        let eqv := (finSigmaFinEquiv (m := r) (n := k)).symm
        let E' : Fin K → Finset ℕ := fun t ↦ E (eqv t).1 (eqv t).2
        have hE'_ne : ∀ t : Fin K, (E' t).Nonempty := fun t ↦ (hE_adm _).nonempty _
        let m' : Fin K → ℕ := fun t ↦ (E' t).min' (hE'_ne t)
        have hE'_succ : IsSuccessiveFamily K E' := isSuccessiveFamily_iff.mpr fun t₁ t₂ ht ↦ by
          have hlt :=
            (finSigmaFinEquiv_lt_iff (eqv t₁) (eqv t₂)).mp (by simpa [eqv] using ht)
          rcases hlt with hj | ⟨heq, hs⟩
          · refine ((hsuccB hj).mono_left ?_).mono_right ?_
            · dsimp only [E']; rw [← hE_U]; exact subset_biUnion_of_mem _ (mem_univ _)
            · dsimp only [E']; rw [← hE_U]; exact subset_biUnion_of_mem _ (mem_univ _)
          · have hpair := (hE_adm (eqv t₁).1).isSuccessiveFamily
              (show (eqv t₁).2 < Fin.cast (congrArg k heq.symm) (eqv t₂).2 by
                simpa [Fin.lt_def] using hs)
            dsimp only [E']
            rwa [← fin_family_cast E heq (eqv t₂).2]
        let A : Fin r → Finset ℕ := fun j ↦
          univ.image fun s : Fin (k j) ↦ (E j s).min' ((hE_adm j).nonempty s)
        have hA_ne : ∀ j, (A j).Nonempty := fun j ↦
          (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hk j))).image _
        have hA_M : ∀ j, M (A j) := fun j ↦
          (isFamilyAdmissible_iff_of_isSpreadingFamily hM (hE_adm j).nonempty
            (hE_adm j).isSuccessiveFamily).mp (hE_adm j)
        have hA_succ : IsSuccessiveFamily r A := isSuccessiveFamily_iff.mpr fun j₁ j₂ hj ↦
          isSuccessivePair_def.mpr fun x hx y hy ↦ by
            obtain ⟨s₁, _, rfl⟩ := mem_image.mp hx
            obtain ⟨s₂, _, rfl⟩ := mem_image.mp hy
            have hxB : (E j₁ s₁).min' ((hE_adm j₁).nonempty s₁) ∈ B j₁ := by
              rw [← hE_U]; exact mem_biUnion.mpr ⟨s₁, mem_univ _, min'_mem _ _⟩
            have hyB : (E j₂ s₂).min' ((hE_adm j₂).nonempty s₂) ∈ B j₂ := by
              rw [← hE_U]; exact mem_biUnion.mpr ⟨s₂, mem_univ _, min'_mem _ _⟩
            exact hsuccB hj _ hxB _ hyB
        have hA_admL : IsFamilyAdmissible L A :=
          ⟨p, hp, hLp, hA_succ, fun j ↦ ⟨hA_ne j, fun x hx ↦ by
            obtain ⟨s, _, rfl⟩ := mem_image.mp hx
            have hxB : (E j s).min' ((hE_adm j).nonempty s) ∈ B j := by
              rw [← hE_U]; exact mem_biUnion.mpr ⟨s, mem_univ _, min'_mem _ _⟩
            exact (hallB j).2 _ hxB⟩⟩
        have hLM_img : schreierConv L M (univ.image m') := by
          refine Or.inr ⟨r, A, hr, hA_admL, hA_M, ?_⟩
          ext x; simp only [mem_biUnion, mem_univ, true_and, A, mem_image, m', E']
          constructor
          · rintro ⟨j, s, rfl⟩
            refine ⟨finSigmaFinEquiv ⟨j, s⟩, min'_congr ?_ _ _⟩
            change (fun q : (a : Fin r) × Fin (k a) ↦ E q.1 q.2)
              (eqv (finSigmaFinEquiv ⟨j, s⟩)) = E j s
            rw [Equiv.symm_apply_apply]
          · rintro ⟨t, rfl⟩
            exact ⟨(eqv t).1, (eqv t).2, rfl⟩
        refine Or.inr ⟨K, E', hK_pos, ⟨m', strictMono_min'_of_isSuccessiveFamily hE'_ne hE'_succ,
          hLM_img, hE'_succ, fun t ↦ ⟨hE'_ne t, fun x hx ↦ min'_le _ x hx⟩⟩,
          fun t ↦ hE_N (eqv t).1 (eqv t).2, ?_⟩
        rw [← hUB]; ext x; simp only [mem_biUnion, mem_univ, true_and, E']
        refine ⟨fun ⟨t, hxt⟩ ↦
          ⟨(eqv t).1, by rw [← hE_U]; exact mem_biUnion.mpr ⟨(eqv t).2, mem_univ _, hxt⟩⟩,
          fun ⟨j, hxj⟩ ↦ ?_⟩
        rw [← hE_U] at hxj
        obtain ⟨s, _, hxs⟩ := mem_biUnion.mp hxj
        refine ⟨finSigmaFinEquiv ⟨j, s⟩, ?_⟩
        change x ∈ (fun q : (a : Fin r) × Fin (k a) ↦ E q.1 q.2) (eqv (finSigmaFinEquiv ⟨j, s⟩))
        rw [Equiv.symm_apply_apply]; exact hxs
    · rintro (rfl | ⟨k, E, hk, hadmLM, hN, hUE⟩)
      · exact absurd rfl hFne.ne_empty
      · obtain ⟨m, hm, hLM, hsuccE, hallE⟩ := hadmLM
        let S := univ.image m
        have hSne : S.Nonempty := (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image m
        rcases hLM with hS0 | ⟨r, A, hr, hadmL, hMA, hUA⟩
        · exact absurd hS0 hSne.ne_empty
        · obtain ⟨p, hp, hLp, hsuccA, hallA⟩ := hadmL
          let I : Fin r → Finset (Fin k) := fun j ↦ univ.filter fun i ↦ m i ∈ A j
          have hA_mem_S : ∀ j a, a ∈ A j → ∃ i, m i = a := fun j a ha ↦ by
            have haS : a ∈ univ.image m := by rw [← hUA]; exact mem_biUnion.mpr ⟨j, mem_univ j, ha⟩
            obtain ⟨i, _, hi⟩ := mem_image.mp haS
            exact ⟨i, hi⟩
          have hI_ne : ∀ j, (I j).Nonempty := fun j ↦ by
            obtain ⟨a, ha⟩ := (hallA j).1
            obtain ⟨i, rfl⟩ := hA_mem_S j a ha
            exact ⟨i, mem_filter.mpr ⟨mem_univ i, ha⟩⟩
          have hI_img : ∀ j, (I j).image m = A j := fun j ↦ by
            ext a; simp only [mem_image, I, mem_filter, mem_univ, true_and]
            refine ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun ha ↦ ?_⟩
            obtain ⟨i, rfl⟩ := hA_mem_S j a ha
            exact ⟨i, ha, rfl⟩
          let B : Fin r → Finset ℕ := fun j ↦ (I j).biUnion E
          have hB_ne : ∀ j, (B j).Nonempty := fun j ↦ by
            obtain ⟨i, hi⟩ := hI_ne j; obtain ⟨x, hx⟩ := (hallE i).1
            exact ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩
          have hB_succ : IsSuccessiveFamily r B := isSuccessiveFamily_iff.mpr fun j₁ j₂ hj ↦
            isSuccessivePair_def.mpr fun x hx y hy ↦ by
              obtain ⟨i₁, hi₁, hxi₁⟩ := mem_biUnion.mp hx
              obtain ⟨i₂, hi₂, hyi₂⟩ := mem_biUnion.mp hy
              exact hsuccE (hm.lt_iff_lt.mp
                (hsuccA hj _ (mem_filter.mp hi₁).2 _ (mem_filter.mp hi₂).2)) x hxi₁ y hyi₂
          have hB_adm : IsFamilyAdmissible L B :=
            ⟨p, hp, hLp, hB_succ, fun j ↦ ⟨hB_ne j, fun x hx ↦ by
              obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
              exact ((hallA j).2 (m i) (mem_filter.mp hi).2).trans ((hallE i).2 x hxi)⟩⟩
          have hB_MN : ∀ j, schreierConv M N (B j) := fun j ↦ by
            let kj := (I j).card
            let emb := (I j).orderEmbOfFin rfl
            refine Or.inr ⟨kj, fun s ↦ E (emb s), (hI_ne j).card_pos,
              ⟨fun s ↦ m (emb s), hm.comp emb.strictMono, ?_,
                isSuccessiveFamily_iff.mpr fun _ _ hs ↦ hsuccE (emb.strictMono hs),
                fun s ↦ ⟨(hallE _).1, (hallE _).2⟩⟩,
              fun s ↦ hN (emb s), ?_⟩
            · have himg : univ.image (fun s ↦ m (emb s)) = (I j).image m := by
                ext a; simp only [mem_image, mem_univ, true_and]
                exact ⟨fun ⟨s, hs⟩ ↦ ⟨emb s, orderEmbOfFin_mem (I j) rfl s, hs⟩,
                  fun ⟨i, hi, hia⟩ ↦
                    let ⟨s, hs⟩ := exists_orderEmbOfFin_eq (I j) hi; ⟨s, hs ▸ hia⟩⟩
              rw [himg, hI_img j]; exact hMA j
            · exact biUnion_orderEmbOfFin (I j) E
          refine Or.inr ⟨r, B, hr, hB_adm, hB_MN, ?_⟩
          rw [← hUE]; ext x; simp only [mem_biUnion, mem_univ, true_and, B]
          constructor
          · rintro ⟨j, i, _, hxi⟩; exact ⟨i, hxi⟩
          · rintro ⟨i, hxi⟩
            have hmi : m i ∈ univ.biUnion A := hUA.symm ▸ mem_image_of_mem m (mem_univ i)
            obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmi
            exact ⟨j, i, mem_filter.mpr ⟨mem_univ i, hj⟩, hxi⟩
  · rw [not_nonempty_iff_eq_empty.mp hFne]
    simp

end Convolution

/-! ### 3. Bounded-cardinality families `𝒜_m` and higher-order Schreier families `𝒮_n` -/

section CardLeAndHigherSchreier

/-- The bounded-cardinality family `𝒜_m`: finite sets `E : Finset ℕ` with `E.card ≤ m`. -/
@[expose]
def cardLeFamily (m : ℕ) (E : Finset ℕ) : Prop :=
  E.card ≤ m

/-- Computable decidability of `PaperLib.Finset.cardLeFamily`. -/
instance instDecidablePredCardLeFamily (m : ℕ) : DecidablePred (cardLeFamily m) := fun E ↦
  decidable_of_iff (E.card ≤ m) Iff.rfl

/-- Definitional unfolding of `PaperLib.Finset.cardLeFamily`. -/
theorem cardLeFamily_def {m : ℕ} {E : Finset ℕ} : cardLeFamily m E ↔ E.card ≤ m := Iff.rfl

/-- The empty finset belongs to `𝒜_m` for every `m : ℕ`. -/
@[simp, grind ←]
theorem cardLeFamily_empty (m : ℕ) : cardLeFamily m ∅ := by
  simp [cardLeFamily]

/-- Monotonicity of `cardLeFamily` in the cardinality bound `m`. -/
theorem cardLeFamily.mono {m n : ℕ} (hmn : m ≤ n) {E : Finset ℕ} (hE : cardLeFamily m E) :
    cardLeFamily n E :=
  hE.trans hmn

/-- `cardLeFamily m` is full-hereditary for every `m : ℕ`. -/
theorem isFullHereditaryFamily_cardLeFamily (m : ℕ) : IsFullHereditaryFamily (cardLeFamily m) :=
  fun hFE hE ↦ (card_le_card hFE).trans hE

/-- `cardLeFamily m` is hereditary for every `m : ℕ`. -/
theorem isHereditaryFamily_cardLeFamily (m : ℕ) : IsHereditaryFamily (cardLeFamily m) :=
  IsFullHereditaryFamily.isHereditaryFamily (isFullHereditaryFamily_cardLeFamily m)

/-- `cardLeFamily m` is spreading for every `m : ℕ`. -/
theorem isSpreadingFamily_cardLeFamily (m : ℕ) : IsSpreadingFamily (cardLeFamily m) :=
  fun hinj _ hE ↦ by simpa [cardLeFamily, card_image_of_injOn hinj] using hE

/-- For any successive family of non-empty blocks `E : Fin k → Finset ℕ`, `E` is
`cardLeFamily m`-admissible if and only if `k ≤ m`. -/
theorem isFamilyAdmissible_cardLeFamily_iff {m k : ℕ} {E : Fin k → Finset ℕ}
    (hne : ∀ i, (E i).Nonempty) (hsucc : IsSuccessiveFamily k E) :
    IsFamilyAdmissible (cardLeFamily m) E ↔ k ≤ m := by
  rw [isFamilyAdmissible_iff_of_isSpreadingFamily (isSpreadingFamily_cardLeFamily m) hne hsucc,
    cardLeFamily, card_image_of_injOn
      (strictMono_min'_of_isSuccessiveFamily hne hsucc).injective.injOn,
    card_univ, Fintype.card_fin]

/-- Characterization of `schreierConv (cardLeFamily m) N E`: either `E = ∅`, or `E` decomposes as
a union of `k` (`1 ≤ k ≤ m`) successive non-empty blocks belonging to `N`. -/
theorem schreierConv_cardLeFamily_iff {m : ℕ} {N : Finset ℕ → Prop} {E : Finset ℕ} :
    schreierConv (cardLeFamily m) N E ↔
      E = ∅ ∨ ∃ (k : ℕ) (Eᵢ : Fin k → Finset ℕ),
        1 ≤ k ∧ k ≤ m ∧ IsSuccessiveFamily k Eᵢ ∧ (∀ i, (Eᵢ i).Nonempty) ∧
          (∀ i, N (Eᵢ i)) ∧ Finset.univ.biUnion Eᵢ = E := by
  constructor
  · rintro (rfl | ⟨k, Eᵢ, hk, hadm, hNᵢ, hU⟩)
    · exact Or.inl rfl
    · have hkm := (isFamilyAdmissible_cardLeFamily_iff hadm.nonempty hadm.isSuccessiveFamily).mp
        hadm
      exact Or.inr ⟨k, Eᵢ, hk, hkm, hadm.isSuccessiveFamily, hadm.nonempty, hNᵢ, hU⟩
  · rintro (rfl | ⟨k, Eᵢ, hk, hkm, hsucc, hne, hNᵢ, hU⟩)
    · exact schreierConv_empty _ _
    · exact Or.inr ⟨k, Eᵢ, hk,
        (isFamilyAdmissible_cardLeFamily_iff hne hsucc).mpr hkm, hNᵢ, hU⟩

/-- The `n`-th Schreier family `𝒮_n` (`IsSchreierN n`): `𝒮_0` consists of `∅` and positive
singletons `{k}` (`1 ≤ k`), and `𝒮_{n+1} = ({∅} ∪ 𝒮) * 𝒮_n`. -/
def IsSchreierN : ℕ → Finset ℕ → Prop
  | 0, E => E = ∅ ∨ ∃ k : ℕ, 1 ≤ k ∧ E = {k}
  | n + 1, E => schreierConv (fun F ↦ F = ∅ ∨ IsSchreier F) (IsSchreierN n) E

/-- Definitional unfolding of `IsSchreierN 0`. -/
theorem isSchreierN_zero_iff {E : Finset ℕ} :
    IsSchreierN 0 E ↔ E = ∅ ∨ ∃ k : ℕ, 1 ≤ k ∧ E = {k} := Iff.rfl

/-- The empty finset belongs to `IsSchreierN n` for every `n : ℕ`. -/
@[simp, grind ←]
theorem isSchreierN_empty (n : ℕ) : IsSchreierN n ∅ := by
  cases n with
  | zero => exact Or.inl rfl
  | succ _ => exact schreierConv_empty _ _

/-- Every element of a set in `IsSchreierN n` is at least `1`. -/
theorem IsSchreierN.one_le_of_mem {n : ℕ} {F : Finset ℕ} (hF : IsSchreierN n F) {x : ℕ}
    (hx : x ∈ F) : 1 ≤ x := by
  induction n generalizing F with
  | zero =>
    rcases hF with rfl | ⟨k, hk, rfl⟩
    · exact absurd hx (notMem_empty _)
    · exact (mem_singleton.mp hx) ▸ hk
  | succ n ih =>
    rcases hF with rfl | ⟨_, Eᵢ, _, _, hN, rfl⟩
    · exact absurd hx (notMem_empty _)
    · obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      exact ih (hN i) hxi

/-- Every element of a set in `IsSchreierN n` is strictly positive. -/
theorem IsSchreierN.pos_of_mem {n : ℕ} {F : Finset ℕ} (hF : IsSchreierN n F) {x : ℕ}
    (hx : x ∈ F) : 0 < x :=
  hF.one_le_of_mem hx

/-- Zero never belongs to a set in `IsSchreierN n`. -/
theorem IsSchreierN.zero_notMem {n : ℕ} {F : Finset ℕ} (hF : IsSchreierN n F) : 0 ∉ F :=
  fun h0 ↦ Nat.not_lt_zero 0 (hF.pos_of_mem h0)

/-- Characterization of `IsSchreierN 1`: `IsSchreierN 1 F ↔ F = ∅ ∨ IsSchreier F`. -/
theorem isSchreierN_one_iff {F : Finset ℕ} : IsSchreierN 1 F ↔ F = ∅ ∨ IsSchreier F := by
  constructor
  · rintro (rfl | ⟨k, Eᵢ, hk, hadm, h0, rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨m, hm, hMm, hsucc, hall⟩ := hadm
      have hne_m : (univ.image m).Nonempty :=
        (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image m
      have hSm : IsSchreier (univ.image m) := hMm.resolve_left hne_m.ne_empty
      have hcard_m : (univ.image m).card = k := by
        rw [card_image_of_injOn hm.injective.injOn, card_univ, Fintype.card_fin]
      have ha : ∀ i : Fin k, ∃ a : ℕ, 1 ≤ a ∧ Eᵢ i = {a} := fun i ↦ by
        rcases h0 i with hemp | ⟨a, ha1, haeq⟩
        · exact absurd hemp (hall i).1.ne_empty
        · exact ⟨a, ha1, haeq⟩
      let a : Fin k → ℕ := fun i ↦ Classical.choose (ha i)
      have ha_eq : ∀ i, Eᵢ i = {a i} := fun i ↦ (Classical.choose_spec (ha i)).2
      have ha_mono : StrictMono a := fun i j hij ↦ by
        have hpair := hsucc hij
        rw [ha_eq i, ha_eq j, isSuccessivePair_singleton_left] at hpair
        exact hpair (a j) (mem_singleton_self _)
      have hU_eq : univ.biUnion Eᵢ = univ.image a := by
        ext x; simp only [mem_biUnion, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨i, hx⟩ ↦ ⟨i, (mem_singleton.mp (ha_eq i ▸ hx)).symm⟩,
          fun ⟨i, h⟩ ↦ ⟨i, ha_eq i ▸ mem_singleton.mpr h.symm⟩⟩
      refine Or.inr (isSchreier_iff_forall.mpr ⟨hU_eq ▸ ((univ_nonempty_iff.mpr
          (Fin.pos_iff_nonempty.mp hk)).image a), fun x hx ↦ ?_⟩)
      rw [hU_eq, card_image_of_injOn ha_mono.injective.injOn, card_univ, Fintype.card_fin]
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hU_eq ▸ hx)
      have hm_le_x : m i ≤ a i := (hall i).2 (a i) (ha_eq i ▸ mem_singleton_self _)
      exact (hcard_m ▸ hSm.card_le_of_mem (mem_image_of_mem m (mem_univ i))).trans hm_le_x
  · rintro (rfl | hS)
    · exact isSchreierN_empty 1
    · change schreierConv (fun F ↦ F = ∅ ∨ IsSchreier F) (IsSchreierN 0) F
      refine schreierConv_of_mem_left (Or.inr hS) fun x hx ↦ ?_
      exact Or.inr ⟨x, hS.one_le_of_mem hx, rfl⟩

/-- Every Schreier set belongs to `IsSchreierN 1`. -/
theorem IsSchreier.isSchreierN_one {F : Finset ℕ} (hF : IsSchreier F) : IsSchreierN 1 F :=
  isSchreierN_one_iff.mpr (Or.inr hF)

/-- Recursive characterization
`IsSchreierN (n + 1) F ↔ schreierConv (IsSchreierN 1) (IsSchreierN n) F`. -/
theorem isSchreierN_succ_iff {n : ℕ} {F : Finset ℕ} :
    IsSchreierN (n + 1) F ↔ schreierConv (IsSchreierN 1) (IsSchreierN n) F := by
  change schreierConv (fun G ↦ G = ∅ ∨ IsSchreier G) (IsSchreierN n) F ↔
    schreierConv (IsSchreierN 1) (IsSchreierN n) F
  exact ⟨fun h ↦ h.mono (fun _ ↦ isSchreierN_one_iff.mpr) (fun _ h ↦ h),
    fun h ↦ h.mono (fun _ ↦ isSchreierN_one_iff.mp) (fun _ h ↦ h)⟩

private theorem isHereditaryFamily_schreierOrEmpty :
    IsHereditaryFamily (fun F ↦ F = ∅ ∨ IsSchreier F) := by
  intro E F hFE hF hE
  rcases hE with rfl | hS
  · exact absurd (subset_empty.mp hFE) hF.ne_empty
  · exact Or.inr (hS.subset hFE hF)

private theorem isSpreadingFamily_schreierOrEmpty :
    IsSpreadingFamily (fun F ↦ F = ∅ ∨ IsSchreier F) := by
  intro E f hinj hle hE
  rcases hE with rfl | hS
  · simp
  · exact Or.inr (hS.image_of_injOn_of_le hinj hle)

/-- For every `n : ℕ`, `IsSchreierN n` is hereditary on non-empty subsets. -/
theorem IsSchreierN.isHereditaryFamily (n : ℕ) : IsHereditaryFamily (IsSchreierN n) := by
  induction n with
  | zero =>
    intro E F hFE hF hE
    rcases hE with rfl | ⟨k, hk, rfl⟩
    · exact absurd (subset_empty.mp hFE) hF.ne_empty
    · have hcard : 1 ≤ F.card := hF.card_pos
      obtain ⟨x, hx⟩ := hF
      have hx_eq : x = k := mem_singleton.mp (hFE hx)
      subst hx_eq
      have heq : F = {x} := eq_of_subset_of_card_le hFE (by simp [hcard])
      exact Or.inr ⟨x, hk, heq⟩
  | succ n ih =>
    exact isHereditaryFamily_schreierOrEmpty.schreierConv ih

/-- For every `n : ℕ`, `IsSchreierN n` is full-hereditary (closed under all subsets). -/
theorem IsSchreierN.isFullHereditaryFamily (n : ℕ) : IsFullHereditaryFamily (IsSchreierN n) :=
  IsHereditaryFamily.isFullHereditaryFamily_of_empty (IsSchreierN.isHereditaryFamily n)
    (isSchreierN_empty n)

/-- Subset closure of `IsSchreierN n`. -/
theorem IsSchreierN.subset {n : ℕ} {E F : Finset ℕ} (hF : IsSchreierN n F) (hEF : E ⊆ F) :
    IsSchreierN n E :=
  (IsSchreierN.isFullHereditaryFamily n) hEF hF

/-- For every `n : ℕ`, `IsSchreierN n` is spreading. -/
theorem IsSchreierN.isSpreadingFamily (n : ℕ) : IsSpreadingFamily (IsSchreierN n) := by
  induction n with
  | zero =>
    intro E f _ hle hE
    rcases hE with rfl | ⟨k, hk, rfl⟩
    · simp
    · simp only [image_singleton]
      exact Or.inr ⟨f k, hk.trans (hle k (mem_singleton_self k)), rfl⟩
  | succ n ih =>
    exact ih.schreierConv

/-- Upward-shift closure of `IsSchreierN n`. -/
theorem IsSchreierN.image_of_injOn_of_le {n : ℕ} {F : Finset ℕ} (hF : IsSchreierN n F)
    {f : ℕ → ℕ} (hinj : Set.InjOn f F) (hle : ∀ x ∈ F, x ≤ f x) :
    IsSchreierN n (F.image f) :=
  (IsSchreierN.isSpreadingFamily n) hinj hle hF

/-- Characterization of `IsFamilyAdmissible (IsSchreierN n) E` via block minima. -/
theorem isFamilyAdmissible_isSchreierN_iff {n k : ℕ} {E : Fin k → Finset ℕ}
    (hne : ∀ i, (E i).Nonempty) (hsucc : IsSuccessiveFamily k E) :
    IsFamilyAdmissible (IsSchreierN n) E ↔
      IsSchreierN n (Finset.univ.image fun i ↦ (E i).min' (hne i)) :=
  isFamilyAdmissible_iff_of_isSpreadingFamily (IsSchreierN.isSpreadingFamily n) hne hsucc

/-- Hierarchy monotonicity: if `n ≤ m`, then every set in `IsSchreierN n` belongs to
`IsSchreierN m`. -/
theorem IsSchreierN.mono {n m : ℕ} (hnm : n ≤ m) {F : Finset ℕ} (hF : IsSchreierN n F) :
    IsSchreierN m F := by
  induction hnm with
  | refl => exact hF
  | step _ ih =>
    by_cases hne : F.Nonempty
    · refine isSchreierN_succ_iff.mpr (schreierConv_of_mem_right hne ih ?_)
      exact isSchreierN_one_iff.mpr <| Or.inr <|
        isSchreier_singleton_iff.mpr (ih.one_le_of_mem (min'_mem F hne))
    · rw [not_nonempty_iff_eq_empty.mp hne]; exact isSchreierN_empty _

/-- A singleton `{k}` belongs to `IsSchreierN n` if and only if `1 ≤ k`. -/
@[simp, grind =]
theorem isSchreierN_singleton_iff {n k : ℕ} : IsSchreierN n {k} ↔ 1 ≤ k :=
  ⟨fun h ↦ h.one_le_of_mem (mem_singleton_self k),
    fun hk ↦ IsSchreierN.mono (Nat.zero_le n) (Or.inr ⟨k, hk, rfl⟩)⟩

/-- Left-unit law for `IsSchreierN 0`: `schreierConv (IsSchreierN 0) (IsSchreierN m)` coincides
with `IsSchreierN m`. -/
private theorem schreierConv_isSchreierN_zero {m : ℕ} {F : Finset ℕ} :
    schreierConv (IsSchreierN 0) (IsSchreierN m) F ↔ IsSchreierN m F := by
  constructor
  · rintro (rfl | ⟨k, Eᵢ, hk, hadm, hm, rfl⟩)
    · exact isSchreierN_empty m
    · obtain ⟨w, hw, h0w, _, _⟩ := hadm
      have hne : (univ.image w).Nonempty :=
        (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image w
      rcases h0w with h0 | ⟨a, _, haeq⟩
      · exact absurd h0 hne.ne_empty
      · have hcard : k = 1 := by
          have := congrArg Finset.card haeq
          rw [card_image_of_injOn hw.injective.injOn, card_univ, Fintype.card_fin,
            card_singleton] at this
          exact this
        subst hcard
        simpa using hm 0
  · intro hF
    by_cases hne : F.Nonempty
    · exact schreierConv_of_mem_right hne hF
        (isSchreierN_singleton_iff.mpr (hF.one_le_of_mem (min'_mem F hne)))
    · rw [not_nonempty_iff_eq_empty.mp hne]; exact schreierConv_empty _ _

/-- Semigroup law for higher-order Schreier families: `schreierConv (IsSchreierN n) (IsSchreierN m)`
coincides with `IsSchreierN (n + m)`. -/
theorem schreierConv_isSchreierN {n m : ℕ} {F : Finset ℕ} :
    schreierConv (IsSchreierN n) (IsSchreierN m) F ↔ IsSchreierN (n + m) F := by
  induction n generalizing F with
  | zero => simpa using schreierConv_isSchreierN_zero
  | succ n ih =>
    have hassoc := schreierConv_assoc (L := IsSchreierN 1) (M := IsSchreierN n)
      (N := IsSchreierN m) (IsSchreierN.isSpreadingFamily n) (F := F)
    have h1 : schreierConv (IsSchreierN (n + 1)) (IsSchreierN m) F ↔
        schreierConv (schreierConv (IsSchreierN 1) (IsSchreierN n)) (IsSchreierN m) F :=
      ⟨fun h ↦ h.mono (fun _ ↦ isSchreierN_succ_iff.mp) (fun _ h ↦ h),
        fun h ↦ h.mono (fun _ ↦ isSchreierN_succ_iff.mpr) (fun _ h ↦ h)⟩
    have h2 : schreierConv (IsSchreierN 1) (schreierConv (IsSchreierN n) (IsSchreierN m)) F ↔
        schreierConv (IsSchreierN 1) (IsSchreierN (n + m)) F :=
      ⟨fun h ↦ h.mono (fun _ h ↦ h) (fun _ ↦ ih.mp),
        fun h ↦ h.mono (fun _ h ↦ h) (fun _ ↦ ih.mpr)⟩
    rw [h1, ← hassoc, h2, ← isSchreierN_succ_iff, show n + 1 + m = n + m + 1 by omega]

/-- Equivalence between `IsSchreierN 2 F` and `F = ∅ ∨ IsSchreierConv F`. -/
theorem isSchreierN_two_iff_isSchreierConv {F : Finset ℕ} :
    IsSchreierN 2 F ↔ F = ∅ ∨ IsSchreierConv F := by
  constructor
  · intro hF
    rcases isSchreierN_succ_iff.mp hF with rfl | ⟨k, Eᵢ, hk, hadm, h1, rfl⟩
    · exact Or.inl rfl
    · have hS : ∀ i, IsSchreier (Eᵢ i) := fun i ↦
        (isSchreierN_one_iff.mp (h1 i)).resolve_left (hadm.nonempty i).ne_empty
      have hmin : IsSchreier (univ.image fun i ↦ (Eᵢ i).min' (hS i).nonempty) := by
        have hN1 := (isFamilyAdmissible_isSchreierN_iff (fun i ↦ (hS i).nonempty)
          hadm.isSuccessiveFamily).mp hadm
        have hne : (univ.image fun i ↦ (Eᵢ i).min' (hS i).nonempty).Nonempty :=
          (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image _
        exact (isSchreierN_one_iff.mp hN1).resolve_left hne.ne_empty
      exact Or.inr
        (isSchreierConv_def.mpr ⟨k, Eᵢ, hS, hadm.isSuccessiveFamily.pairwise_disjoint, rfl, hmin⟩)
  · rintro (rfl | hC)
    · exact isSchreierN_empty 2
    · obtain ⟨l, E, hS, hdisj, rfl, hminS⟩ := isSchreierConv_def.mp hC
      let minMap : Fin l → ℕ := fun i ↦ (E i).min' (hS i).nonempty
      have hmin_inj : Set.InjOn minMap (univ : Finset (Fin l)) := fun i _ j _ hij ↦ by
        by_contra hne
        have hdisj_ij := hdisj hne
        have hmin_eq : (E i).min' (hS i).nonempty = (E j).min' (hS j).nonempty := hij
        exact disjoint_left.mp hdisj_ij (min'_mem (E i) (hS i).nonempty)
          (hmin_eq ▸ min'_mem (E j) (hS j).nonempty)
      let M := univ.image minMap
      have hM_card : M.card = l := by
        rw [card_image_of_injOn hmin_inj, card_univ, Fintype.card_fin]
      have hM_ne : M.Nonempty := hminS.nonempty
      have hl_pos : 1 ≤ l := hM_card ▸ hM_ne.card_pos
      let eM := M.orderEmbOfFin hM_card
      have heM_mem : ∀ t : Fin l, ∃ i : Fin l, minMap i = eM t := fun t ↦
        let ⟨i, _, hi⟩ := mem_image.mp (orderEmbOfFin_mem M hM_card t)
        ⟨i, hi⟩
      let idx : Fin l → Fin l := fun t ↦ Classical.choose (heM_mem t)
      have hidx_min : ∀ t, minMap (idx t) = eM t := fun t ↦
        Classical.choose_spec (heM_mem t)
      have hidx_inj : Function.Injective idx := fun t₁ t₂ h ↦
        eM.injective (by rw [← hidx_min t₁, ← hidx_min t₂, h])
      have hidx_bij : Function.Bijective idx :=
        (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, rfl⟩
      let c : Fin l → ℕ := fun t ↦ (E (idx t)).card
      have hc_pos : ∀ t, 1 ≤ c t := fun t ↦ (hS (idx t)).nonempty.card_pos
      let p : ℕ → ℕ := fun r ↦ ∑ t : Fin l, if (t : ℕ) < r then c t else 0
      have hp_zero : p 0 = 0 := by simp [p]
      have hp_succ : ∀ t : Fin l, p ((t : ℕ) + 1) = p t + c t := fun t ↦ by
        simp only [p, Nat.lt_succ_iff_lt_or_eq]
        have hsplit : (∑ s : Fin l, if (s : ℕ) < (t : ℕ) ∨ (s : ℕ) = (t : ℕ) then c s else 0) =
            ∑ s : Fin l, ((if (s : ℕ) < (t : ℕ) then c s else 0) +
              (if s = t then c s else 0)) := by
          refine sum_congr rfl fun s _ ↦ ?_
          by_cases hlt : (s : ℕ) < (t : ℕ)
          · have hne : s ≠ t := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
            simp [hlt, hne]
          · by_cases heq : s = t
            · subst heq; simp
            · have hne_val : (s : ℕ) ≠ (t : ℕ) := fun h ↦ heq (Fin.ext h)
              simp [hlt, heq, hne_val]
        rw [hsplit, sum_add_distrib]
        simp
      have hp_mono : Monotone p := fun a b hab ↦ sum_le_sum fun t _ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.trans_le hab) h2
        · exact Nat.zero_le _
        · exact le_rfl
      let F := univ.biUnion E
      have hF_card : F.card = ∑ t : Fin l, c t := by
        rw [card_biUnion fun i _ j _ hij ↦ hdisj hij]
        exact (Equiv.ofBijective idx hidx_bij).sum_comp (fun i ↦ (E i).card) |>.symm
      have hp_top : p l = F.card := by
        rw [hF_card]; exact sum_congr rfl fun t _ ↦ by simp [t.isLt]
      let fEmb := F.orderEmbOfFin rfl
      let B : Fin l → Finset ℕ := fun t ↦
        (univ.filter fun u : Fin F.card ↦ p t ≤ (u : ℕ) ∧ (u : ℕ) < p ((t : ℕ) + 1)).image fEmb
      have hB_card : ∀ t : Fin l, (B t).card = c t := fun t ↦ by
        rw [card_image_of_injOn fEmb.injective.injOn,
          card_filter_fin_Ico (hp_top ▸ hp_mono t.isLt), hp_succ t]
        omega
      have hB_ne : ∀ t, (B t).Nonempty := fun t ↦ card_pos.mp ((hB_card t).symm ▸ hc_pos t)
      have hB_succ : IsSuccessiveFamily l B := isSuccessiveFamily_iff.mpr fun t₁ t₂ ht ↦
        isSuccessivePair_def.mpr fun x hx y hy ↦ by
          obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp hx
          obtain ⟨u₂, hu₂, rfl⟩ := mem_image.mp hy
          have h1 := (mem_filter.mp hu₁).2.2
          have h2 := (mem_filter.mp hu₂).2.1
          have hmono : p ((t₁ : ℕ) + 1) ≤ p t₂ := hp_mono (Nat.succ_le_of_lt ht)
          exact fEmb.strictMono (Fin.lt_def.mpr (by omega))
      have hB_ge : ∀ t, ∀ x ∈ B t, eM t ≤ x := fun t x hx ↦ by
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        have hpu : p t ≤ (u : ℕ) := (mem_filter.mp hu).2.1
        by_contra hlt
        have hlt' : fEmb u < eM t := Nat.lt_of_not_ge hlt
        let small := F.filter (· < eM t)
        have hsmall_sub :
            small ⊆ (univ.filter fun s : Fin l ↦ s < t).biUnion fun s ↦ E (idx s) := by
          intro y hy
          obtain ⟨hyF, hylt⟩ := mem_filter.mp hy
          obtain ⟨i, _, hyi⟩ := mem_biUnion.mp hyF
          obtain ⟨s, rfl⟩ := hidx_bij.2 i
          refine mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, ?_⟩, hyi⟩
          by_contra hs_ge
          have hge : t ≤ s := not_lt.mp hs_ge
          have he_le : eM t ≤ eM s := eM.monotone hge
          have hs_le_y : minMap (idx s) ≤ y := min'_le _ y hyi
          rw [hidx_min s] at hs_le_y
          omega
        have hsmall_le : small.card ≤ p t := by
          refine (card_le_card hsmall_sub).trans ((card_biUnion_le).trans_eq ?_)
          simp only [p]; rw [← sum_filter]; rfl
        have hlow_sub : (univ.filter fun v : Fin F.card ↦ v ≤ u).image fEmb ⊆ small := by
          intro y hy
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
          exact mem_filter.mpr ⟨orderEmbOfFin_mem F rfl v,
            (fEmb.monotone (mem_filter.mp hv).2).trans_lt hlt'⟩
        have hlow_card : ((univ.filter fun v : Fin F.card ↦ v ≤ u).image fEmb).card =
            (u : ℕ) + 1 := by
          rw [card_image_of_injOn fEmb.injective.injOn]
          have hIic : (univ.filter fun v : Fin F.card ↦ v ≤ u) =
              univ.filter fun v : Fin F.card ↦ 0 ≤ (v : ℕ) ∧ (v : ℕ) < (u : ℕ) + 1 := by
            ext v; simp only [mem_filter, mem_univ, true_and, Nat.zero_le, true_and]
            exact ⟨fun h ↦ Nat.lt_succ_of_le (Fin.le_def.mp h),
              fun h ↦ Fin.le_def.mpr (Nat.lt_succ_iff.mp h)⟩
          rw [hIic, card_filter_fin_Ico u.isLt, Nat.sub_zero]
        have hle_small := hlow_card ▸ card_le_card hlow_sub
        omega
      have hB_S : ∀ t, IsSchreierN 1 (B t) := fun t ↦
        isSchreierN_one_iff.mpr <| Or.inr <| isSchreier_iff_forall.mpr ⟨hB_ne t, fun x hx ↦ by
          rw [hB_card t]
          exact ((hS (idx t)).card_le_min'.trans_eq (hidx_min t)).trans (hB_ge t x hx)⟩
      have hB_adm : IsFamilyAdmissible (IsSchreierN 1) B := by
        refine ⟨eM, eM.strictMono, ?_, hB_succ, fun t ↦ ⟨hB_ne t, hB_ge t⟩⟩
        rw [image_orderEmbOfFin_univ]
        exact isSchreierN_one_iff.mpr (Or.inr hminS)
      have hB_U : univ.biUnion B = F := by
        ext x; simp only [mem_biUnion, mem_univ, true_and, B, mem_image]
        constructor
        · rintro ⟨t, u, _, rfl⟩; exact orderEmbOfFin_mem F rfl u
        · intro hxF
          obtain ⟨u, hu⟩ := (Set.ext_iff.mp (range_orderEmbOfFin F rfl) x).mpr (mem_coe.mpr hxF)
          have hu_lt : (u : ℕ) < p l := by rw [hp_top]; exact u.isLt
          let T := univ.filter fun t : Fin l ↦ (u : ℕ) < p ((t : ℕ) + 1)
          have hT_ne : T.Nonempty := ⟨⟨l - 1, Nat.sub_lt hl_pos Nat.zero_lt_one⟩,
            mem_filter.mpr ⟨mem_univ _, by
              simpa [Nat.sub_add_cancel hl_pos] using hu_lt⟩⟩
          let t0 := T.min' hT_ne
          have ht0_mem : t0 ∈ T := min'_mem T hT_ne
          have ht0_lt : (u : ℕ) < p ((t0 : ℕ) + 1) := (mem_filter.mp ht0_mem).2
          have ht0_ge : p t0 ≤ (u : ℕ) := by
            rcases Nat.eq_zero_or_pos (t0 : ℕ) with hz | hpos
            · rw [hz, hp_zero]; exact Nat.zero_le _
            · let tprev : Fin l := ⟨(t0 : ℕ) - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.zero_lt_one)
                t0.isLt⟩
              have htprev_not : tprev ∉ T := fun h ↦
                Nat.not_lt.mpr (min'_le T tprev h)
                  (Fin.lt_def.mpr (Nat.sub_lt hpos Nat.zero_lt_one))
              have hle := not_lt.mp fun hlt ↦ htprev_not (mem_filter.mpr ⟨mem_univ _, hlt⟩)
              rwa [show (tprev : ℕ) + 1 = (t0 : ℕ) by dsimp [tprev]; omega] at hle
          exact ⟨t0, u, mem_filter.mpr ⟨mem_univ _, ht0_ge, ht0_lt⟩, hu⟩
      exact isSchreierN_succ_iff.mpr (Or.inr ⟨l, B, hl_pos, hB_adm, hB_S, hB_U⟩)

end CardLeAndHigherSchreier

/-! ### 4. Main convolution-swapping theorem `𝒮_n * 𝒜_m ⊆ 𝒜_m * 𝒮_n` -/

section MainTheorem

private theorem schreierConv_isSchreierN_zero_cardLe_subset {m : ℕ} {E : Finset ℕ}
    (hE : schreierConv (IsSchreierN 0) (cardLeFamily m) E) :
    schreierConv (cardLeFamily m) (IsSchreierN 0) E := by
  rcases hE with rfl | ⟨k, B, hk, hadm, hcard, rfl⟩
  · exact schreierConv_empty _ _
  · obtain ⟨w, hw, h0w, _, hall⟩ := hadm
    have hne : (univ.image w).Nonempty :=
      (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image w
    rcases h0w with h0 | ⟨a, ha1, haeq⟩
    · exact absurd h0 hne.ne_empty
    · have hk1 : k = 1 := by
        have := congrArg Finset.card haeq
        rw [card_image_of_injOn hw.injective.injOn, card_univ, Fintype.card_fin,
          card_singleton] at this
        exact this
      subst hk1
      have hw0 : w 0 = a := by
        have hmem : w 0 ∈ ({a} : Finset ℕ) := haeq ▸ mem_image_of_mem w (mem_univ 0)
        exact mem_singleton.mp hmem
      have hunion : (univ.biUnion B) = B 0 := by ext; simp
      rw [hunion]
      have hB_pos : ∀ x ∈ B 0, 1 ≤ x := fun x hx ↦ ha1.trans (hw0 ▸ (hall 0).2 x hx)
      exact schreierConv_of_mem_left (hcard 0) fun x hx ↦
        isSchreierN_singleton_iff.mpr (hB_pos x hx)

private theorem schreierConv_isSchreierN_one_cardLe_subset {m : ℕ} {E : Finset ℕ}
    (hE : schreierConv (IsSchreierN 1) (cardLeFamily m) E) :
    schreierConv (cardLeFamily m) (IsSchreierN 1) E := by
  rcases hE with rfl | ⟨k, B, hk, hadm, hcard, hU⟩
  · exact schreierConv_empty _ _
  · have hB_ne : ∀ i, (B i).Nonempty := hadm.nonempty
    have hB_succ : IsSuccessiveFamily k B := hadm.isSuccessiveFamily
    have hmin_S : IsSchreierN 1 (univ.image fun i ↦ (B i).min' (hB_ne i)) :=
      (isFamilyAdmissible_isSchreierN_iff hB_ne hB_succ).mp hadm
    have hmin_ne : (univ.image fun i ↦ (B i).min' (hB_ne i)).Nonempty :=
      (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image _
    have hmin_sch : IsSchreier (univ.image fun i ↦ (B i).min' (hB_ne i)) :=
      (isSchreierN_one_iff.mp hmin_S).resolve_left hmin_ne.ne_empty
    have hmin_card : (univ.image fun i ↦ (B i).min' (hB_ne i)).card = k := by
      rw [card_image_of_injOn (strictMono_min'_of_isSuccessiveFamily hB_ne hB_succ).injective.injOn,
        card_univ, Fintype.card_fin]
    have hk_le_min : ∀ i : Fin k, k ≤ (B i).min' (hB_ne i) := fun i ↦
      hmin_card ▸ hmin_sch.card_le_of_mem (mem_image_of_mem _ (mem_univ i))
    let S : Fin m → Finset ℕ := fun j ↦
      univ.biUnion fun i : Fin k ↦
        if h : (j : ℕ) < (B i).card then {(B i).orderEmbOfFin rfl ⟨j, h⟩} else ∅
    have hS_U : univ.biUnion S = E := by
      rw [← hU]; ext x
      simp only [mem_biUnion, mem_univ, true_and, S]
      constructor
      · rintro ⟨j, i, hxi⟩
        split_ifs at hxi with hj
        · rw [mem_singleton.mp hxi]; exact ⟨i, orderEmbOfFin_mem (B i) rfl ⟨j, hj⟩⟩
        · exact absurd hxi (notMem_empty _)
      · rintro ⟨i, hxi⟩
        obtain ⟨t, ht⟩ := exists_orderEmbOfFin_eq (B i) hxi
        refine ⟨⟨t, t.isLt.trans_le (hcard i)⟩, i, ?_⟩
        simp only [t.isLt, ↓reduceDIte, mem_singleton, ht]
    have hS_sch : ∀ j : Fin m, (S j).Nonempty → IsSchreier (S j) := fun j hj ↦ by
      refine isSchreier_iff_forall.mpr ⟨hj, fun x hx ↦ ?_⟩
      simp only [S, mem_biUnion, mem_univ, true_and] at hx
      obtain ⟨i₀, hxi₀⟩ := hx
      split_ifs at hxi₀ with hj₀
      · have hx_mem : x ∈ B i₀ := (mem_singleton.mp hxi₀) ▸ orderEmbOfFin_mem (B i₀) rfl ⟨j, hj₀⟩
        have hk_le_x : k ≤ x := (hk_le_min i₀).trans (min'_le (B i₀) x hx_mem)
        let Ij := univ.filter fun i : Fin k ↦ (j : ℕ) < (B i).card
        have hS_sub : S j ⊆ Ij.attach.image fun u ↦
            (B u.1).orderEmbOfFin rfl ⟨j, (mem_filter.mp (show u.1 ∈ Ij from u.2)).2⟩ := by
          intro y hy
          simp only [S, mem_biUnion, mem_univ, true_and] at hy
          obtain ⟨i, hyi⟩ := hy
          split_ifs at hyi with hji
          · have hiIj : i ∈ Ij := mem_filter.mpr ⟨mem_univ i, hji⟩
            exact mem_image.mpr ⟨⟨i, hiIj⟩, mem_attach _ _, (mem_singleton.mp hyi).symm⟩
          · exact absurd hyi (notMem_empty _)
        have hS_card : (S j).card ≤ k :=
          (card_le_card hS_sub).trans <| (card_image_le).trans <| by
            rw [card_attach]; exact (card_filter_le _ _).trans_eq (card_fin k)
        exact hS_card.trans hk_le_x
      · exact absurd hxi₀ (notMem_empty _)
    let J := (univ : Finset (Fin m)).filter fun j ↦ (S j).Nonempty
    let rJ := J.card
    let eJ := J.orderEmbOfFin rfl
    have hKE : IsKSchreier m E := by
      refine isKSchreier_def.mpr ⟨rJ, fun t ↦ S (eJ t), (card_filter_le _ _).trans_eq (card_fin m),
        fun t ↦ hS_sch (eJ t) (mem_filter.mp (orderEmbOfFin_mem J rfl t)).2, ?_⟩
      rw [← hS_U, biUnion_orderEmbOfFin J S]
      ext x; simp only [J, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j, _, hxj⟩ ↦ ⟨j, hxj⟩, fun ⟨j, hxj⟩ ↦ ⟨j, ⟨x, hxj⟩, hxj⟩⟩
    obtain ⟨hposE, hremE⟩ := isKSchreier_iff.mp hKE
    have hpart := biUnion_schreierBlock_union_schreierRemainder m E
    rw [hremE, union_empty] at hpart
    let I := (Icc 1 m).filter fun i ↦ (schreierBlock i E).Nonempty
    have hI_ne : I.Nonempty := by
      obtain ⟨x, hx⟩ := hB_ne ⟨0, hk⟩
      have hxE : x ∈ E := hU ▸ mem_biUnion.mpr ⟨⟨0, hk⟩, mem_univ _, hx⟩
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hpart.symm ▸ hxE)
      exact ⟨i, mem_filter.mpr ⟨hi, ⟨x, hxi⟩⟩⟩
    let rI := I.card
    let eI := I.orderEmbOfFin rfl
    let C : Fin rI → Finset ℕ := fun t ↦ schreierBlock (eI t) E
    have hC_ne : ∀ t, (C t).Nonempty := fun t ↦ (mem_filter.mp (orderEmbOfFin_mem I rfl t)).2
    have hC_succ : IsSuccessiveFamily rI C := isSuccessiveFamily_iff.mpr fun t₁ t₂ ht ↦ by
      have hi₁ : 1 ≤ eI t₁ ∧ eI t₁ ≤ m :=
        mem_Icc.mp (mem_filter.mp (orderEmbOfFin_mem I rfl t₁)).1
      have hi₂ : 1 ≤ eI t₂ ∧ eI t₂ ≤ m :=
        mem_Icc.mp (mem_filter.mp (orderEmbOfFin_mem I rfl t₂)).1
      have hlt : eI t₁ < eI t₂ := eI.strictMono ht
      let j₁ : Fin m := ⟨eI t₁ - 1, by omega⟩
      let j₂ : Fin m := ⟨eI t₂ - 1, by omega⟩
      have hpair := (isSuccessiveFamily_schreierBlock m E)
        (show j₁ < j₂ from Fin.lt_def.mpr (by dsimp [j₁, j₂]; omega))
      have h1 : (j₁ : ℕ) + 1 = eI t₁ := by dsimp [j₁]; omega
      have h2 : (j₂ : ℕ) + 1 = eI t₂ := by dsimp [j₂]; omega
      dsimp only at hpair
      rw [h1, h2] at hpair
      exact hpair
    have hC_adm : IsFamilyAdmissible (cardLeFamily m) C :=
      (isFamilyAdmissible_cardLeFamily_iff hC_ne hC_succ).mpr
        ((card_filter_le _ _).trans_eq (Nat.card_Icc 1 m))
    have hC_S : ∀ t, IsSchreierN 1 (C t) := fun t ↦
      (isSchreier_schreierBlock_of_nonempty hposE (hC_ne t)).isSchreierN_one
    have hC_U : univ.biUnion C = E := by
      rw [← hpart]; dsimp only [C, rI, eI]; rw [biUnion_orderEmbOfFin I (fun i ↦ schreierBlock i E)]
      ext x; simp only [I, mem_biUnion, mem_filter]
      exact ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨i, hi.1, hxi⟩,
        fun ⟨i, hi, hxi⟩ ↦ ⟨i, ⟨hi, ⟨x, hxi⟩⟩, hxi⟩⟩
    exact Or.inr ⟨rI, C, hI_ne.card_pos, hC_adm, hC_S, hC_U⟩

/-- **Main Convolution-Swapping Theorem**: for all `n, m : ℕ`,
`schreierConv (IsSchreierN n) (cardLeFamily m) E` implies
`schreierConv (cardLeFamily m) (IsSchreierN n) E`. -/
theorem schreierConv_isSchreierN_cardLe_subset {n m : ℕ} {E : Finset ℕ}
    (hE : schreierConv (IsSchreierN n) (cardLeFamily m) E) :
    schreierConv (cardLeFamily m) (IsSchreierN n) E := by
  induction n generalizing E with
  | zero => exact schreierConv_isSchreierN_zero_cardLe_subset hE
  | succ n ih =>
    have hsplit : schreierConv (schreierConv (IsSchreierN n) (IsSchreierN 1)) (cardLeFamily m) E :=
      hE.mono (fun _ ↦ schreierConv_isSchreierN.mpr) (fun _ h ↦ h)
    have h1 := (schreierConv_assoc (IsSchreierN.isSpreadingFamily 1)).mpr hsplit
    have h2 : schreierConv (IsSchreierN n) (schreierConv (cardLeFamily m) (IsSchreierN 1)) E :=
      h1.mono (fun _ h ↦ h) (fun _ ↦ schreierConv_isSchreierN_one_cardLe_subset)
    have h3 := (schreierConv_assoc (isSpreadingFamily_cardLeFamily m)).mp h2
    have h4 : schreierConv (schreierConv (cardLeFamily m) (IsSchreierN n)) (IsSchreierN 1) E :=
      h3.mono (fun _ h ↦ ih h) (fun _ h ↦ h)
    have h5 := (schreierConv_assoc (IsSchreierN.isSpreadingFamily n)).mpr h4
    exact h5.mono (fun _ h ↦ h) (fun _ ↦ schreierConv_isSchreierN.mp)

/-- Successive-block union corollary: if `schreierConv (IsSchreierN n) (cardLeFamily m) E` and
`E.Nonempty`, then `E` decomposes as a successive family of `k` (`1 ≤ k ≤ m`) non-empty sets
belonging to `IsSchreierN n`. -/
theorem exists_isSuccessiveFamily_isSchreierN_of_conv_cardLe {n m : ℕ} {E : Finset ℕ}
    (hE : schreierConv (IsSchreierN n) (cardLeFamily m) E) (hne : E.Nonempty) :
    ∃ (k : ℕ) (Eᵢ : Fin k → Finset ℕ),
      1 ≤ k ∧ k ≤ m ∧ IsSuccessiveFamily k Eᵢ ∧ (∀ i, (Eᵢ i).Nonempty) ∧
        (∀ i, IsSchreierN n (Eᵢ i)) ∧ Finset.univ.biUnion Eᵢ = E := by
  rcases schreierConv_cardLeFamily_iff.mp (schreierConv_isSchreierN_cardLe_subset hE) with
    rfl | hdec
  · exact absurd rfl hne.ne_empty
  · exact hdec

/-- **Level-Climbing Criterion**: if `schreierConv (IsSchreierN n) (cardLeFamily m) E` and every
element `x ∈ E` satisfies `m ≤ x`, then `IsSchreierN (n + 1) E`. -/
theorem isSchreierN_succ_of_conv_cardLe {n m : ℕ} {E : Finset ℕ}
    (hE : schreierConv (IsSchreierN n) (cardLeFamily m) E) (hle : ∀ x ∈ E, m ≤ x) :
    IsSchreierN (n + 1) E := by
  rcases schreierConv_cardLeFamily_iff.mp (schreierConv_isSchreierN_cardLe_subset hE) with
    rfl | ⟨k, Eᵢ, hk, hkm, hsucc, hne, hSn, hU⟩
  · exact isSchreierN_empty (n + 1)
  · have hmin_S : IsSchreierN 1 (univ.image fun i ↦ (Eᵢ i).min' (hne i)) := by
      refine isSchreierN_one_iff.mpr <| Or.inr <| isSchreier_iff_forall.mpr ?_
      have himg_ne : (univ.image fun i ↦ (Eᵢ i).min' (hne i)).Nonempty :=
        (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image _
      refine ⟨himg_ne, fun y hy ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      have hcard : (univ.image fun i ↦ (Eᵢ i).min' (hne i)).card = k := by
        rw [card_image_of_injOn
            (strictMono_min'_of_isSuccessiveFamily hne hsucc).injective.injOn,
          card_univ, Fintype.card_fin]
      have hyE : (Eᵢ i).min' (hne i) ∈ E :=
        hU ▸ mem_biUnion.mpr ⟨i, mem_univ i, min'_mem (Eᵢ i) (hne i)⟩
      rw [hcard]
      exact hkm.trans (hle _ hyE)
    refine isSchreierN_succ_iff.mpr (Or.inr ⟨k, Eᵢ, hk, ?_, hSn, hU⟩)
    exact (isFamilyAdmissible_isSchreierN_iff hne hsucc).mpr hmin_S

/-! ### 5. Benchmark witnesses and sharpness -/

/-- Positive benchmark witness: `{2, 3, 4} ∈ IsSchreierN 2`. -/
theorem isSchreierN_two_two_three_four : IsSchreierN 2 {2, 3, 4} :=
  isSchreierN_two_iff_isSchreierConv.mpr (Or.inr isSchreierConv_two_three_four)

/-- Negative benchmark witness: `{2, 3, 4} ∉ IsSchreierN 1`. -/
theorem not_isSchreierN_one_two_three_four : ¬ IsSchreierN 1 {2, 3, 4} := fun h ↦ by
  rcases isSchreierN_one_iff.mp h with h0 | hS
  · exact insert_ne_empty 2 {3, 4} h0
  · exact not_isSchreier_two_three_four hS

/-- Concrete witness of `schreierConv (IsSchreierN 1) (cardLeFamily 2)` on `{3, 4, 5, 6, 7, 8}`
via the three successive pairs `{3, 4} < {5, 6} < {7, 8}` whose minima `{3, 5, 7}` form a Schreier
set. -/
private theorem schreierConv_isSchreierN_one_cardLe_two_witness :
    schreierConv (IsSchreierN 1) (cardLeFamily 2) {3, 4, 5, 6, 7, 8} := by
  let B : Fin 3 → Finset ℕ := fun i ↦
    if i = 0 then {3, 4} else if i = 1 then {5, 6} else {7, 8}
  have hB_ne : ∀ i : Fin 3, (B i).Nonempty := by decide
  have hB_succ : IsSuccessiveFamily 3 B := by decide
  have hB_card : ∀ i : Fin 3, cardLeFamily 2 (B i) := by decide
  have hB_U : univ.biUnion B = {3, 4, 5, 6, 7, 8} := by decide
  have hmin_eq : (univ.image fun i : Fin 3 ↦ (B i).min' (hB_ne i)) = {3, 5, 7} := by
    have h0 : (B 0).min' (hB_ne 0) = 3 := le_antisymm (min'_le _ 3 (by simp [B]))
      (le_min' _ _ _ fun x hx ↦ by simp [B] at hx; omega)
    have h1 : (B 1).min' (hB_ne 1) = 5 := le_antisymm (min'_le _ 5 (by simp [B]))
      (le_min' _ _ _ fun x hx ↦ by simp [B] at hx; omega)
    have h2 : (B 2).min' (hB_ne 2) = 7 := le_antisymm (min'_le _ 7 (by simp [B]))
      (le_min' _ _ _ fun x hx ↦ by simp [B] at hx; omega)
    ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases i with ⟨_ | _ | _ | i, hi_lt⟩
      · exact Or.inl (hi ▸ h0)
      · exact Or.inr (Or.inl (hi ▸ h1))
      · exact Or.inr (Or.inr (hi ▸ h2))
      · omega
    · rcases h with rfl | rfl | rfl
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  have hmin_S : IsSchreierN 1 (univ.image fun i : Fin 3 ↦ (B i).min' (hB_ne i)) := by
    rw [hmin_eq]; exact isSchreierN_one_iff.mpr (Or.inr (by decide))
  exact Or.inr ⟨3, B, by omega,
    (isFamilyAdmissible_isSchreierN_iff hB_ne hB_succ).mpr hmin_S, hB_card, hB_U⟩

/-- Level-climbing consequence on `{3, 4, 5, 6, 7, 8}`: it lies in `IsSchreierN 2` while failing
`IsSchreierN 1`. -/
theorem isSchreierN_two_three_to_eight_and_not_one :
    IsSchreierN 2 {3, 4, 5, 6, 7, 8} ∧ ¬ IsSchreierN 1 {3, 4, 5, 6, 7, 8} := by
  refine ⟨isSchreierN_succ_of_conv_cardLe schreierConv_isSchreierN_one_cardLe_two_witness
      (by decide), fun h ↦ ?_⟩
  rcases isSchreierN_one_iff.mp h with h0 | hS
  · exact insert_ne_empty 3 _ h0
  · exact absurd hS (by decide)

/-- Sharpness witness for the minimum lower bound `∀ x ∈ E, m ≤ x`: `{1, 2}` belongs to
`schreierConv (IsSchreierN 1) (cardLeFamily 2)`... -/
theorem schreierConv_isSchreierN_one_cardLe_two_one_two :
    schreierConv (IsSchreierN 1) (cardLeFamily 2) {1, 2} :=
  schreierConv_of_mem_right (insert_nonempty 1 {2}) (by decide)
    (isSchreierN_singleton_iff.mpr (by decide))

/-- ...yet `{1, 2}` does not belong to `IsSchreierN 2`, showing the hypothesis `∀ x ∈ E, m ≤ x`
cannot be omitted from `isSchreierN_succ_of_conv_cardLe`. -/
theorem not_isSchreierN_two_one_two : ¬ IsSchreierN 2 {1, 2} := fun h ↦ by
  rcases isSchreierN_two_iff_isSchreierConv.mp h with h0 | hC
  · exact insert_ne_empty 1 {2} h0
  · obtain ⟨l, E, hS, hdisj, hU, hminS⟩ := isSchreierConv_def.mp hC
    obtain ⟨i₁, _, hi₁⟩ := mem_biUnion.mp (hU.symm ▸ mem_insert_self 1 {2})
    obtain ⟨i₂, _, hi₂⟩ := mem_biUnion.mp (hU.symm ▸ mem_insert_of_mem (mem_singleton_self 2))
    have hE₁ : E i₁ = {1} := eq_singleton_iff_unique_mem.mpr ⟨hi₁, fun y hy ↦ by_contra fun hne ↦ by
      have hcard : ({1, y} : Finset ℕ).card ≤ (E i₁).card := card_le_card fun z hz ↦
        (mem_insert.mp hz).elim (· ▸ hi₁) (fun h ↦ (mem_singleton.mp h) ▸ hy)
      have h2 := card_pair (Ne.symm hne)
      have h1 := (hS i₁).card_le_of_mem hi₁
      omega⟩
    have hi_ne : i₁ ≠ i₂ := fun heq ↦ by rw [← heq, hE₁] at hi₂; simp at hi₂
    have hE₂ : E i₂ = {2} := eq_singleton_iff_unique_mem.mpr ⟨hi₂, fun y hy ↦ by
      have hy12 : y ∈ ({1, 2} : Finset ℕ) := hU ▸ mem_biUnion.mpr ⟨i₂, mem_univ i₂, hy⟩
      exact (mem_insert.mp hy12).elim
        (fun h1 ↦ absurd (disjoint_left.mp (hdisj hi_ne) hi₁ (h1 ▸ hy)) id) mem_singleton.mp⟩
    have hm1 : 1 ∈ univ.image fun i ↦ (E i).min' (hS i).nonempty :=
      mem_image.mpr ⟨i₁, mem_univ i₁, by simp [hE₁]⟩
    have hm2 : 2 ∈ univ.image fun i ↦ (E i).min' (hS i).nonempty :=
      mem_image.mpr ⟨i₂, mem_univ i₂, by simp [hE₂]⟩
    have hge : 2 ≤ (univ.image fun i ↦ (E i).min' (hS i).nonempty).card :=
      (card_pair (by decide : (1 : ℕ) ≠ 2)).symm ▸
        card_le_card (Finset.insert_subset_iff.mpr ⟨hm1, singleton_subset_iff.mpr hm2⟩)
    have hle := hminS.card_le_of_mem hm1
    omega

end MainTheorem

end PaperLib.Finset
