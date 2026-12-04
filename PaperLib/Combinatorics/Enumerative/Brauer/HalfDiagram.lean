module

public import TauCeti.Combinatorics.Brauer.Planar
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram

import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Glue

/-!
# Brauer Half-Diagrams, Defect Enumerations, and the Graham–Lehrer Cellular Equivalence

A **Brauer half-diagram** on `n` boundary points with `p` defects (`PaperLib.BrauerHalfDiagram n p`)
is an involution `σ : Equiv.Perm (Fin n)` with `p` fixed points (`B.defects`), pairing `B.arcPoints`
via `B.arcMatching`. Planar half-diagrams embed via `PaperLib.HalfDiagram.toBrauerHalfDiagram`.

Splitting an involution into its `p`-element defect set and complement matching
(`PaperLib.BrauerHalfDiagram.defectFiberEquiv`) gives
`brauerHalfCount (p + 2 * m) p = (p + 2 * m).choose p * (2 * m - 1)‼`, vanishing iff `n < p` or
`n - p` is odd, and summing over `0 ≤ p ≤ n` to the number of involutions of `Fin n`.

Cutting `D : TauCeti.BrauerDiagram k` horizontally yields
`(bottomHalf D, topHalf D, corePerm D)` with two-sided inverse `PaperLib.BrauerDiagram.glueHalf`
(`PaperLib.BrauerDiagram.cellularEquiv`), characterizing planar diagrams by planar halves and
`corePerm = 1` and proving the cellular stratum identity
`∑ p ∈ Finset.range (k + 1), brauerHalfCount k p ^ 2 * p ! = (2 * k - 1)‼`.

## Main definitions

* `PaperLib.BrauerHalfDiagram`,
  `PaperLib.brauerHalfCount`, `PaperLib.BrauerHalfDiagram.defects`,
  `PaperLib.BrauerHalfDiagram.arcPoints`, `PaperLib.BrauerHalfDiagram.arcMatching`,
  `PaperLib.BrauerHalfDiagram.zeroEquivPerfectMatching`,
  `PaperLib.HalfDiagram.toBrauerHalfDiagram`, `PaperLib.BrauerHalfDiagram.defectFiberEquiv`,
  `PaperLib.BrauerDiagram.bottomHalf`, `PaperLib.BrauerDiagram.topHalf`,
  `PaperLib.BrauerDiagram.corePerm`, `PaperLib.BrauerDiagram.glueHalf`,
  `PaperLib.BrauerDiagram.cellularEquiv`.

## Main results

* `PaperLib.BrauerHalfDiagram.selfUnique`, `PaperLib.brauerHalfCount_add_two_mul`,
  `PaperLib.brauerHalfCount_eq`, `PaperLib.brauerHalfCount_eq_zero_iff`,
  `PaperLib.sum_brauerHalfCount`.
* `PaperLib.BrauerDiagram.isPlanar_glueHalf_iff`,
  `PaperLib.BrauerDiagram.isPlanar_iff_halves_and_corePerm`,
  `PaperLib.card_brauerDiagram_propagatingNumber_eq`,
  `PaperLib.sum_brauerHalfCount_sq_mul_factorial`.

## References

* R. Brauer, *On Algebras Which are Connected with the Semisimple Continuous Groups*, Ann. of Math.
  **38** (1937), 857–872 (DOI: 10.2307/1968843).
* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. **123** (1996), 1–34
  (DOI: 10.1007/bf01232365).
* L. H. Kauffman and S. Lins, *Temperley–Lieb Recoupling Theory and Invariants of 3-Manifolds*,
  Princeton Univ. Press, 1994 (DOI: 10.1515/9781400882533).
-/

public section

open Equiv Finset
open scoped Nat

namespace PaperLib.Function

/-- On a finite type with decidable equality, `Function.Involutive` is decidable. -/
scoped instance instDecidableInvolutive {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) :
    Decidable (_root_.Function.Involutive f) :=
  inferInstanceAs (Decidable (∀ x, f (f x) = x))

end PaperLib.Function

namespace PaperLib

open TauCeti

/-! ### 1. Brauer Half-Diagrams, Defect Sets, and Planar Embedding -/

/-- A **Brauer half-diagram** on `n` boundary points with `p` defects: an involutive permutation of
`Fin n` with exactly `p` fixed points. -/
abbrev BrauerHalfDiagram (n p : ℕ) : Type :=
  {σ : Equiv.Perm (Fin n) // Function.Involutive σ ∧ #{x : Fin n | σ x = x} = p}

/-- Explicit decidable `Fintype` instance on `PaperLib.BrauerHalfDiagram n p`. -/
instance BrauerHalfDiagram.instFintype (n p : ℕ) : Fintype (BrauerHalfDiagram n p) :=
  let : ∀ σ : Equiv.Perm (Fin n), Decidable (_root_.Function.Involutive (⇑σ)) :=
    fun σ ↦ PaperLib.Function.instDecidableInvolutive (σ : Fin n → Fin n)
  Subtype.fintype fun σ : Equiv.Perm (Fin n) ↦
    Function.Involutive σ ∧ #{x : Fin n | σ x = x} = p

/-- The number of Brauer half-diagrams on `n` boundary points with `p` defects. -/
@[expose]
def brauerHalfCount (n p : ℕ) : ℕ := Fintype.card (BrauerHalfDiagram n p)

/-- `brauerHalfCount n p` is defined as `Fintype.card (BrauerHalfDiagram n p)`. -/
theorem brauerHalfCount_def (n p : ℕ) :
    brauerHalfCount n p = Fintype.card (BrauerHalfDiagram n p) := rfl

/-- The cardinality of `BrauerHalfDiagram n p` is `brauerHalfCount n p`. -/
@[simp]
theorem card_brauerHalfDiagram (n p : ℕ) :
    Fintype.card (BrauerHalfDiagram n p) = brauerHalfCount n p := rfl

namespace BrauerHalfDiagram

variable {n p : ℕ}

/-- Two Brauer half-diagrams with the same parameters agree iff their underlying permutations do. -/
@[ext (iff := false)]
theorem ext {B B' : BrauerHalfDiagram n p} (h : ∀ x, B.val x = B'.val x) : B = B' :=
  Subtype.ext (Equiv.ext h)

/-- Extensionality characterization of equality for `PaperLib.BrauerHalfDiagram`. -/
theorem ext_iff {B B' : BrauerHalfDiagram n p} : B = B' ↔ ∀ x, B.val x = B'.val x :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

/-- The permutation underlying a Brauer half-diagram is involutive. -/
theorem involutive (B : BrauerHalfDiagram n p) : Function.Involutive B.val := B.2.1

/-- Applying the underlying involution of a Brauer half-diagram twice returns the starting point. -/
@[simp, grind =]
theorem apply_apply (B : BrauerHalfDiagram n p) (x : Fin n) : B.val (B.val x) = x := B.2.1 x

/-- The **defect set** of `B`: the `Finset` of fixed points of `B.val`. -/
@[expose]
def defects (B : BrauerHalfDiagram n p) : Finset (Fin n) := Finset.univ.filter fun x ↦ B.val x = x

/-- `B.defects` is the filter of points fixed by `B.val`. -/
theorem defects_def (B : BrauerHalfDiagram n p) :
    B.defects = Finset.univ.filter (fun x ↦ B.val x = x) := rfl

/-- Membership characterization of `PaperLib.BrauerHalfDiagram.defects`. -/
@[simp, grind =]
theorem mem_defects (B : BrauerHalfDiagram n p) (x : Fin n) : x ∈ B.defects ↔ B.val x = x := by
  simp [defects]

/-- A Brauer half-diagram in `BrauerHalfDiagram n p` has `p` defects. -/
@[simp, grind =]
theorem card_defects (B : BrauerHalfDiagram n p) : B.defects.card = p := B.2.2

/-- The **arc points** of `B`: the complement of `B.defects`, paired into horizontal arcs. -/
@[expose]
def arcPoints (B : BrauerHalfDiagram n p) : Finset (Fin n) := B.defectsᶜ

/-- `B.arcPoints` is the complement of `B.defects`. -/
theorem arcPoints_def (B : BrauerHalfDiagram n p) : B.arcPoints = B.defectsᶜ := rfl

/-- Membership characterization of `PaperLib.BrauerHalfDiagram.arcPoints`. -/
@[simp]
theorem mem_arcPoints (B : BrauerHalfDiagram n p) (x : Fin n) : x ∈ B.arcPoints ↔ B.val x ≠ x := by
  simp [arcPoints]

/-- The **arc matching** induced by a Brauer half-diagram on the subtype of non-defect points. -/
@[expose]
def arcMatching (B : BrauerHalfDiagram n p) : PerfectMatching {x : Fin n // x ∉ B.defects} :=
  PerfectMatching.mk
    (B.val.subtypePerm fun x ↦ by
      rw [mem_defects, mem_defects, B.apply_apply]
      exact ⟨fun h hx ↦ h hx.symm, fun h hx ↦ h hx.symm⟩)
    (fun x ↦ Subtype.ext (B.apply_apply x.1))
    (fun x hx ↦ x.2 ((B.mem_defects x.1).mpr (congrArg Subtype.val hx)))

/-- Underlying evaluation formula for `PaperLib.BrauerHalfDiagram.arcMatching`. -/
@[simp]
theorem coe_arcMatching_apply (B : BrauerHalfDiagram n p) (x : {x : Fin n // x ∉ B.defects}) :
    ((B.arcMatching.val x : {x : Fin n // x ∉ B.defects}) : Fin n) = B.val x.1 := by
  rw [arcMatching, PerfectMatching.val_mk, Equiv.Perm.subtypePerm_apply]

/-- A Brauer half-diagram has at most as many defects as boundary points. -/
theorem defects_le (B : BrauerHalfDiagram n p) : p ≤ n := by
  rw [← B.card_defects]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- If `BrauerHalfDiagram n p` is nonempty, then `p ≤ n`. -/
theorem le_of_nonempty (h : Nonempty (BrauerHalfDiagram n p)) : p ≤ n :=
  let ⟨B⟩ := h; B.defects_le

/-- For any `B : BrauerHalfDiagram n p`, `n - p` is even since `B.arcMatching` pairs non-defects. -/
theorem even_sub_defects (B : BrauerHalfDiagram n p) : Even (n - p) := by
  have heven := even_card_of_nonempty_perfectMatching _ ⟨B.arcMatching⟩
  have hc : Fintype.card {x : Fin n // x ∉ B.defects} = (B.defectsᶜ : Finset (Fin n)).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm)
  rwa [hc, Finset.card_compl, Fintype.card_fin, B.card_defects] at heven

/-- A Brauer half-diagram with zero defects is equivalently a perfect matching of `Fin n`. -/
@[expose]
def zeroEquivPerfectMatching (n : ℕ) : BrauerHalfDiagram n 0 ≃ PerfectMatching (Fin n) where
  toFun B := ⟨B.1, isPerfectMatching_iff.mpr ⟨B.involutive, fun x hx ↦
    Finset.notMem_empty x (Finset.card_eq_zero.mp B.card_defects ▸ (B.mem_defects x).mpr hx)⟩⟩
  invFun M := ⟨M.1, M.2.involutive, Finset.card_eq_zero.mpr <|
    Finset.filter_eq_empty_iff.mpr fun x _ ↦ M.apply_ne x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying permutation formula for `PaperLib.BrauerHalfDiagram.zeroEquivPerfectMatching`. -/
@[simp]
theorem zeroEquivPerfectMatching_apply (n : ℕ) (B : BrauerHalfDiagram n 0) :
    (zeroEquivPerfectMatching n B).val = B.val := rfl

/-- Underlying permutation formula for the inverse of
`PaperLib.BrauerHalfDiagram.zeroEquivPerfectMatching`. -/
@[simp]
theorem zeroEquivPerfectMatching_symm_apply (n : ℕ) (M : PerfectMatching (Fin n)) :
    ((zeroEquivPerfectMatching n).symm M).val = M.val := rfl

/-- The all-defect Brauer half-diagram on `n` points, whose underlying permutation is `1`. -/
@[expose]
def id (n : ℕ) : BrauerHalfDiagram n n := ⟨1, fun _ ↦ rfl, by simp⟩

/-- The underlying permutation of the all-defect Brauer half-diagram is `1`. -/
@[simp, grind =]
theorem val_id (n : ℕ) : (BrauerHalfDiagram.id n).val = 1 := rfl

/-- There is a unique Brauer half-diagram on `n` points with `n` defects, namely `id n`. -/
@[expose, instance_reducible]
def selfUnique (n : ℕ) : Unique (BrauerHalfDiagram n n) where
  default := id n
  uniq B := ext fun x ↦ by
    rw [val_id, Perm.one_apply]
    have huniv := Finset.eq_univ_of_card _ (B.card_defects.trans (Fintype.card_fin n).symm)
    exact (B.mem_defects x).mp (huniv ▸ Finset.mem_univ x)

/-- `Unique` instance on `BrauerHalfDiagram n n`. -/
instance instUniqueSelf (n : ℕ) : Unique (BrauerHalfDiagram n n) := selfUnique n

/-- Left-to-right order isomorphism from `Fin p` to the defect subtype of `B`. -/
@[expose]
def defectOrderIso (B : BrauerHalfDiagram n p) : Fin p ≃o {x : Fin n // B.val x = x} :=
  Fintype.orderIsoFinOfCardEq _ ((Fintype.card_subtype _).trans B.2.2)

end BrauerHalfDiagram

namespace HalfDiagram

/-- Forget planarity and defect barriers of `HalfDiagram n p` to `BrauerHalfDiagram n p`. -/
@[expose]
def toBrauerHalfDiagram {n p : ℕ} (H : HalfDiagram n p) : BrauerHalfDiagram n p :=
  ⟨H.1, (Perm.isHalfDiagram_iff.mp H.2.1).1, H.2.2⟩

/-- `toBrauerHalfDiagram H` carries the same underlying permutation as `H`. -/
theorem toBrauerHalfDiagram_def {n p : ℕ} (H : HalfDiagram n p) :
    toBrauerHalfDiagram H = ⟨H.1, (Perm.isHalfDiagram_iff.mp H.2.1).1, H.2.2⟩ := rfl

/-- The underlying permutation of `toBrauerHalfDiagram H` equals `H.val`. -/
@[simp]
theorem val_toBrauerHalfDiagram {n p : ℕ} (H : HalfDiagram n p) :
    (toBrauerHalfDiagram H).val = H.val := rfl

/-- Forgetting planarity on half-diagrams is injective. -/
theorem toBrauerHalfDiagram_injective {n p : ℕ} :
    Function.Injective (toBrauerHalfDiagram (n := n) (p := p)) := fun H₁ H₂ h ↦
  Subtype.ext (by rw [← val_toBrauerHalfDiagram H₁, ← val_toBrauerHalfDiagram H₂, h])

/-- `B` arises from a planar `HalfDiagram` iff `B.1.IsHalfDiagram`. -/
theorem exists_toBrauerHalfDiagram_eq_iff {n p : ℕ} {B : BrauerHalfDiagram n p} :
    (∃ H : HalfDiagram n p, toBrauerHalfDiagram H = B) ↔ B.1.IsHalfDiagram :=
  ⟨fun ⟨H, hH⟩ ↦ hH ▸ H.2.1, fun hB ↦ ⟨⟨B.1, hB, B.2.2⟩, rfl⟩⟩

end HalfDiagram

/-- Planar half-diagrams are at most as numerous as Brauer half-diagrams. -/
theorem halfCount_le_brauerHalfCount (n p : ℕ) : halfCount n p ≤ brauerHalfCount n p := by
  rw [← card_halfDiagram, brauerHalfCount_def]
  exact Fintype.card_le_of_injective _ HalfDiagram.toBrauerHalfDiagram_injective

namespace BrauerHalfDiagram

/-- Positive planar witness in `BrauerHalfDiagram 3 1`: `Equiv.swap 0 1` leaves defect `2`. -/
theorem exists_brauerHalfDiagram_isHalfDiagram :
    ∃ B : BrauerHalfDiagram 3 1, B.1.IsHalfDiagram :=
  ⟨⟨Equiv.swap 0 1, fun x ↦ by fin_cases x <;> decide, by decide⟩, by decide⟩

/-- Negative planar witness in `BrauerHalfDiagram 3 1`: `Equiv.swap 0 2` jumps over defect `1`. -/
theorem exists_brauerHalfDiagram_not_isHalfDiagram :
    ∃ B : BrauerHalfDiagram 3 1, ¬ B.1.IsHalfDiagram :=
  ⟨⟨Equiv.swap 0 2, fun x ↦ by fin_cases x <;> decide, by decide⟩, by decide⟩

/-! ### 2. Exact Enumeration and Involution Decomposition of Brauer Half-Diagrams -/

private theorem involutive_ofSubtype {n : ℕ} {S : Finset (Fin n)}
    (M : PerfectMatching {x : Fin n // x ∉ S}) :
    Function.Involutive (Equiv.Perm.ofSubtype M.val) := fun x ↦ by
  by_cases hx : x ∉ S
  · rw [Equiv.Perm.ofSubtype_apply_of_mem M.val hx,
      Equiv.Perm.ofSubtype_apply_of_mem M.val (M.val ⟨x, hx⟩).2]
    exact congrArg Subtype.val (M.apply_apply ⟨x, hx⟩)
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem M.val hx,
      Equiv.Perm.ofSubtype_apply_of_not_mem M.val hx]

private theorem filter_ofSubtype_eq {n : ℕ} {S : Finset (Fin n)}
    (M : PerfectMatching {x : Fin n // x ∉ S}) :
    ({x : Fin n | (Equiv.Perm.ofSubtype M.val) x = x} : Finset (Fin n)) = S := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x ∈ S
  · simp [Equiv.Perm.ofSubtype_apply_of_not_mem M.val (not_not.mpr hx), hx]
  · rw [Equiv.Perm.ofSubtype_apply_of_mem M.val hx]
    exact ⟨fun h ↦ False.elim (M.apply_ne ⟨x, hx⟩ (Subtype.ext h)), fun h ↦ False.elim (hx h)⟩

private theorem sigma_mk_arcMatching_eq {n p : ℕ} (B : BrauerHalfDiagram n p)
    (S : Finset.powersetCard p (Finset.univ : Finset (Fin n)))
    (M : PerfectMatching {x : Fin n // x ∉ S.1}) (hS : B.defects = S.1)
    (hval : ∀ x (hx : x ∉ S.1), B.val x = (M.val ⟨x, hx⟩ : Fin n)) :
    (⟨⟨B.defects, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.card_defects⟩⟩,
        B.arcMatching⟩ :
      (S : Finset.powersetCard p (Finset.univ : Finset (Fin n))) ×
        PerfectMatching {x : Fin n // x ∉ S.1}) = ⟨S, M⟩ := by
  rcases S with ⟨S, hSp⟩; dsimp at hS M hval ⊢; subst hS; congr 1
  exact Subtype.ext <| Equiv.ext fun x ↦
    Subtype.ext ((B.coe_arcMatching_apply x).trans (hval x.1 x.2))

/-- **Involution decomposition of Brauer half-diagrams** into a `p`-element defect subset `S` and a
perfect matching on `{x : Fin n // x ∉ S}`. -/
@[expose]
def defectFiberEquiv (n p : ℕ) :
    BrauerHalfDiagram n p ≃
      (S : Finset.powersetCard p (Finset.univ : Finset (Fin n))) ×
        PerfectMatching {x : Fin n // x ∉ S.1} where
  toFun B :=
    ⟨⟨B.defects, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.card_defects⟩⟩, B.arcMatching⟩
  invFun P :=
    ⟨Equiv.Perm.ofSubtype P.2.val, by exact involutive_ofSubtype P.2, by
      exact (congrArg Finset.card (filter_ofSubtype_eq P.2)).trans
        (Finset.mem_powersetCard.mp P.1.2).2⟩
  left_inv B := ext fun x ↦ by
    change Equiv.Perm.ofSubtype B.arcMatching.val x = B.val x
    by_cases hx : x ∉ B.defects
    · rw [Equiv.Perm.ofSubtype_apply_of_mem B.arcMatching.val hx, coe_arcMatching_apply]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem B.arcMatching.val hx]
      exact ((B.mem_defects x).mp (not_not.mp hx)).symm
  right_inv P := by
    exact sigma_mk_arcMatching_eq _ P.1 P.2 (filter_ofSubtype_eq P.2)
      fun x hx ↦ Equiv.Perm.ofSubtype_apply_of_mem P.2.val hx

/-- Forward evaluation of `PaperLib.BrauerHalfDiagram.defectFiberEquiv`. -/
@[simp]
theorem defectFiberEquiv_apply {n p : ℕ} (B : BrauerHalfDiagram n p) :
    defectFiberEquiv n p B =
      ⟨⟨B.defects, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.card_defects⟩⟩,
        B.arcMatching⟩ := rfl

/-- Underlying permutation of the inverse of `PaperLib.BrauerHalfDiagram.defectFiberEquiv`. -/
@[simp]
theorem val_defectFiberEquiv_symm_apply {n p : ℕ}
    (P : (S : Finset.powersetCard p (Finset.univ : Finset (Fin n))) ×
      PerfectMatching {x : Fin n // x ∉ S.1}) :
    ((defectFiberEquiv n p).symm P).val = Equiv.Perm.ofSubtype P.2.val := rfl

end BrauerHalfDiagram

/-- There are no Brauer half-diagrams with more defects than boundary points. -/
theorem brauerHalfCount_eq_zero_of_lt {n p : ℕ} (h : n < p) : brauerHalfCount n p = 0 := by
  rw [brauerHalfCount_def]
  exact Fintype.card_eq_zero_iff.mpr ⟨fun B ↦ (not_le_of_gt h) B.defects_le⟩

/-- There are no Brauer half-diagrams when `n - p` is odd. -/
theorem brauerHalfCount_eq_zero_of_not_even {n p : ℕ} (h : ¬ Even (n - p)) :
    brauerHalfCount n p = 0 := by
  rw [brauerHalfCount_def]
  exact Fintype.card_eq_zero_iff.mpr ⟨fun B ↦ h B.even_sub_defects⟩

/-- **Exact count of Brauer half-diagrams with `p` defects and `m` arcs**. -/
theorem brauerHalfCount_add_two_mul (p m : ℕ) :
    brauerHalfCount (p + 2 * m) p = (p + 2 * m).choose p * (2 * m - 1)‼ := by
  rw [brauerHalfCount_def, Fintype.card_congr (BrauerHalfDiagram.defectFiberEquiv (p + 2 * m) p),
    Fintype.card_sigma]
  have hfiber (S : Finset.powersetCard p (Finset.univ : Finset (Fin (p + 2 * m)))) :
      Fintype.card (PerfectMatching {x : Fin (p + 2 * m) // x ∉ S.1}) = (2 * m - 1)‼ := by
    refine card_perfectMatching _ ?_
    have hS : S.1.card = p := (Finset.mem_powersetCard.mp S.2).2
    have hcard : Fintype.card {x : Fin (p + 2 * m) // x ∉ S.1} =
        (S.1ᶜ : Finset (Fin (p + 2 * m))).card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm)).trans
        (Fintype.card_coe _)
    rw [hcard, Finset.card_compl, Fintype.card_fin, hS]; omega
  simp [hfiber]

/-- Closed-form formula for `brauerHalfCount n p` for all `n, p : ℕ`. -/
theorem brauerHalfCount_eq (n p : ℕ) :
    brauerHalfCount n p = if p ≤ n ∧ Even (n - p) then n.choose p * (n - p - 1)‼ else 0 := by
  split_ifs with h
  · obtain ⟨hle, m, hm⟩ := h
    rw [show n - p = 2 * m by omega, show n = p + 2 * m by omega, brauerHalfCount_add_two_mul]
  · rcases not_and_or.mp h with hlt | hodd
    · exact brauerHalfCount_eq_zero_of_lt (not_le.mp hlt)
    · exact brauerHalfCount_eq_zero_of_not_even hodd

/-- `brauerHalfCount n p` vanishes if and only if `n < p` or `n - p` is not even. -/
theorem brauerHalfCount_eq_zero_iff {n p : ℕ} :
    brauerHalfCount n p = 0 ↔ n < p ∨ ¬ Even (n - p) := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ h.elim brauerHalfCount_eq_zero_of_lt brauerHalfCount_eq_zero_of_not_even⟩
  by_contra! h'
  obtain ⟨hle, m, hm⟩ := h'
  rw [show n = p + 2 * m by omega, brauerHalfCount_add_two_mul] at h
  exact (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.doubleFactorial_pos _)).ne' h

/-- There is a unique Brauer half-diagram on `n` points with `n` defects. -/
@[simp]
theorem brauerHalfCount_self (n : ℕ) : brauerHalfCount n n = 1 := by
  simpa using brauerHalfCount_add_two_mul n 0

/-- Defect-free Brauer half-diagrams on `2 * m` points are counted by `(2 * m - 1)‼`. -/
@[simp]
theorem brauerHalfCount_two_mul_zero (m : ℕ) : brauerHalfCount (2 * m) 0 = (2 * m - 1)‼ := by
  simpa using brauerHalfCount_add_two_mul 0 m

section
open scoped PaperLib.Function

/-- Summing `brauerHalfCount n p` over `0 ≤ p ≤ n` counts all involutions of `Fin n`. -/
theorem sum_brauerHalfCount (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), brauerHalfCount n p =
      Fintype.card {σ : Equiv.Perm (Fin n) // Function.Involutive σ} := by
  have hf : ∀ σ ∈ (Finset.univ : Finset {σ : Equiv.Perm (Fin n) // Function.Involutive σ}),
      (#{x : Fin n | σ.1 x = x}) ∈ Finset.range (n + 1) := fun σ _ ↦
    Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq (Fintype.card_fin n)
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hf]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [brauerHalfCount_def, ← Fintype.card_coe]
  exact (Fintype.card_congr
    { toFun := fun σ ↦ ⟨σ.1.1, σ.1.2, (Finset.mem_filter.mp σ.2).2⟩
      invFun := fun B ↦ ⟨⟨B.1, B.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).symm

end

/-! ### 3. Cutting and Gluing Brauer Diagrams along Through Strands -/

namespace BrauerDiagram

open TauCeti.BrauerDiagram

section Cut

variable {k : ℕ} (D : BrauerDiagram k)

/-- Flipping a Brauer diagram upside down preserves its propagating number. -/
@[simp]
theorem propagatingNumber_flip : D.flip.propagatingNumber = D.propagatingNumber := by
  rw [propagatingNumber_def, bottomThrough_flip, ← propagatingNumber_eq_card_topThrough]

private theorem bottomPartner_involutive :
    Function.Involutive (fun i : Fin k ↦
      if h : D.IsCap (Sum.inl i) then (D.val (Sum.inl i)).getLeft ((D.isCap_def _).mp h).2
      else i) := fun i ↦ by
  dsimp only
  by_cases h : D.IsCap (Sum.inl i)
  · have hinl : Sum.inl ((D.val (Sum.inl i)).getLeft ((D.isCap_def _).mp h).2) =
        D.val (Sum.inl i) := Sum.inl_getLeft _ _
    have h' : D.IsCap (Sum.inl ((D.val (Sum.inl i)).getLeft ((D.isCap_def _).mp h).2)) := by
      rw [hinl, D.isCap_val]; exact h
    rw [dite_eq_left h, dite_eq_left h']
    exact Sum.inl_injective (by rw [Sum.inl_getLeft, hinl, D.apply_apply])
  · rw [dite_eq_right h, dite_eq_right h]

private theorem bottomPartner_eq_self_iff (i : Fin k) :
    (if h : D.IsCap (Sum.inl i) then (D.val (Sum.inl i)).getLeft ((D.isCap_def _).mp h).2
      else i) = i ↔ D.IsThrough (Sum.inl i) := by
  refine ⟨fun heq ↦ ?_, fun ht ↦ dite_eq_right ((D.isCap_inl_iff i).not.mpr (not_not.mpr ht))⟩
  by_contra hnt
  have hc : D.IsCap (Sum.inl i) := (D.isCap_inl_iff i).mpr hnt
  rw [dite_eq_left hc] at heq
  exact D.apply_ne (Sum.inl i) (by rw [← Sum.inl_getLeft _ ((D.isCap_def _).mp hc).2, heq])

/-- The **bottom Brauer half-diagram** of `D`: fixes `D.bottomThrough` and pairs capped points. -/
@[expose]
def bottomHalf : BrauerHalfDiagram k D.propagatingNumber :=
  ⟨Function.Involutive.toPerm
      (fun i : Fin k ↦
        if h : D.IsCap (Sum.inl i) then (D.val (Sum.inl i)).getLeft ((D.isCap_def _).mp h).2 else i)
      (by exact bottomPartner_involutive D),
    by exact bottomPartner_involutive D, by
      rw [D.propagatingNumber_def]; congr 1; ext i; rw [Finset.mem_filter, D.mem_bottomThrough]
      exact ⟨fun ⟨_, h⟩ ↦ (bottomPartner_eq_self_iff D i).mp h,
        fun h ↦ ⟨Finset.mem_univ _, (bottomPartner_eq_self_iff D i).mpr h⟩⟩⟩

/-- Pointwise formula for `(bottomHalf D).val`. -/
theorem bottomHalf_def (i : Fin k) :
    (bottomHalf D).val i =
      if h : D.IsCap (Sum.inl i) then (D.val (Sum.inl i)).getLeft ((D.isCap_def _).mp h).2
      else i := rfl

/-- A bottom index `i` is fixed by `bottomHalf D` iff `Sum.inl i` lies on a through strand. -/
@[simp]
theorem bottomHalf_apply_eq_self_iff (i : Fin k) :
    (bottomHalf D).val i = i ↔ D.IsThrough (Sum.inl i) := bottomPartner_eq_self_iff D i

/-- When `Sum.inl i` is a bottom cap endpoint, `(bottomHalf D).val i` records its bottom partner. -/
@[simp]
theorem inl_bottomHalf_apply_of_isCap {i : Fin k} (h : D.IsCap (Sum.inl i)) :
    Sum.inl ((bottomHalf D).val i) = D.val (Sum.inl i) := by
  rw [bottomHalf_def, dite_eq_left h]; exact Sum.inl_getLeft _ _

/-- The defect set of `bottomHalf D` is `D.bottomThrough`. -/
@[simp]
theorem defects_bottomHalf : (bottomHalf D).defects = D.bottomThrough := by ext i; simp

/-- The **top Brauer half-diagram** of `D`: fixes `D.topThrough` and pairs cupped points. -/
@[expose]
def topHalf : BrauerHalfDiagram k D.propagatingNumber :=
  ⟨(bottomHalf D.flip).1, (bottomHalf D.flip).2.1,
    (bottomHalf D.flip).2.2.trans (propagatingNumber_flip D)⟩

/-- Reflecting `D` exchanges the bottom half with the top half. -/
@[simp]
theorem val_bottomHalf_flip : (bottomHalf D.flip).1 = (topHalf D).1 := rfl

/-- A top index `j` is fixed by `topHalf D` iff `Sum.inr j` lies on a through strand. -/
@[simp]
theorem topHalf_apply_eq_self_iff (j : Fin k) :
    (topHalf D).val j = j ↔ D.IsThrough (Sum.inr j) :=
  (bottomHalf_apply_eq_self_iff D.flip j).trans (D.isThrough_flip (Sum.inl j))

/-- When `Sum.inr j` is a top cup endpoint, `(topHalf D).val j` records its top partner. -/
@[simp]
theorem inr_topHalf_apply_of_isCup {j : Fin k} (h : D.IsCup (Sum.inr j)) :
    Sum.inr ((topHalf D).val j) = D.val (Sum.inr j) := by
  have h1 := congrArg Sum.swap (inl_bottomHalf_apply_of_isCap D.flip ((D.isCap_flip _).mpr h))
  simpa [D.flip_val_inl] using h1

/-- Pointwise formula for `(topHalf D).val`. -/
theorem topHalf_def (j : Fin k) :
    (topHalf D).val j =
      if h : D.IsCup (Sum.inr j) then (D.val (Sum.inr j)).getRight ((D.isCup_def _).mp h).2
      else j := by
  by_cases h : D.IsCup (Sum.inr j)
  · rw [dite_eq_left h]
    exact Sum.inr_injective ((inr_topHalf_apply_of_isCup D h).trans (Sum.inr_getRight _ _).symm)
  · rw [dite_eq_right h]
    exact (topHalf_apply_eq_self_iff D j).mpr (not_not.mp ((D.isCup_inr_iff j).not.mp h))

/-- The defect set of `topHalf D` is `D.topThrough`. -/
@[simp]
theorem defects_topHalf : (topHalf D).defects = D.topThrough := by ext j; simp

/-- Reflecting `D` exchanges the top half with the bottom half. -/
@[simp]
theorem val_topHalf_flip : (topHalf D.flip).1 = (bottomHalf D).1 := by
  rw [← val_bottomHalf_flip D.flip, D.flip_flip]

/-- Left-to-right order isomorphism from `Fin D.propagatingNumber` to bottom through endpoints. -/
@[expose]
def bottomThroughOrderIso : Fin D.propagatingNumber ≃o {i : Fin k // D.IsThrough (Sum.inl i)} :=
  Fintype.orderIsoFinOfCardEq _ <| by
    rw [D.propagatingNumber_def, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ D.mem_bottomThrough.symm)

/-- Left-to-right order isomorphism from `Fin D.propagatingNumber` to top through endpoints. -/
@[expose]
def topThroughOrderIso : Fin D.propagatingNumber ≃o {j : Fin k // D.IsThrough (Sum.inr j)} :=
  Fintype.orderIsoFinOfCardEq _ <| by
    rw [D.propagatingNumber_eq_card_topThrough, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ D.mem_topThrough.symm)

/-- The **core permutation** of `D`: transport of `D.throughEquiv` along `bottomThroughOrderIso`
and `topThroughOrderIso`. -/
@[expose]
def corePerm : Equiv.Perm (Fin D.propagatingNumber) :=
  ((bottomThroughOrderIso D).toEquiv.trans D.throughEquiv).trans
    (topThroughOrderIso D).toEquiv.symm

/-- `corePerm D` is the transport of `D.throughEquiv` along the through-endpoint orderings. -/
theorem corePerm_def :
    corePerm D =
      ((bottomThroughOrderIso D).toEquiv.trans D.throughEquiv).trans
        (topThroughOrderIso D).toEquiv.symm := rfl

/-- `corePerm D` intertwines the ordered bottom and top through endpoints via `D.throughEquiv`. -/
@[simp]
theorem topThroughOrderIso_corePerm (r : Fin D.propagatingNumber) :
    topThroughOrderIso D (corePerm D r) = D.throughEquiv (bottomThroughOrderIso D r) := by
  simp [corePerm]

private theorem throughEquiv_flip (i : {i : Fin k // D.flip.IsThrough (Sum.inl i)}) :
    (D.flip.throughEquiv i).1 =
      (D.throughEquiv.symm ⟨i.1, (D.isThrough_flip (Sum.inl i.1)).mp i.2⟩).1 := by
  apply Sum.inl_injective; rw [D.inl_throughEquiv_symm]
  have h1 := congrArg Sum.swap (D.flip_val_inl i.1)
  rw [← D.flip.inr_throughEquiv i, Sum.swap_inr, Sum.swap_swap] at h1; exact h1

/-- Reflecting a Brauer diagram inverts its core permutation, up to `finCongr`. -/
theorem corePerm_flip :
    corePerm D.flip = (finCongr (propagatingNumber_flip D)).symm.permCongr (corePerm D)⁻¹ := by
  let cIso : Fin D.flip.propagatingNumber ≃o Fin D.propagatingNumber :=
    Fin.castOrderIso (propagatingNumber_flip D)
  let eB : {i : Fin k // D.flip.IsThrough (Sum.inl i)} ≃o {j : Fin k // D.IsThrough (Sum.inr j)} :=
    ⟨⟨fun i ↦ ⟨i.1, (D.isThrough_flip _).mp i.2⟩, fun j ↦ ⟨j.1, (D.isThrough_flip _).mpr j.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let eT : {j : Fin k // D.flip.IsThrough (Sum.inr j)} ≃o {i : Fin k // D.IsThrough (Sum.inl i)} :=
    ⟨⟨fun j ↦ ⟨j.1, (D.isThrough_flip _).mp j.2⟩, fun i ↦ ⟨i.1, (D.isThrough_flip _).mpr i.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hB : bottomThroughOrderIso D.flip = cIso.trans ((topThroughOrderIso D).trans eB.symm) :=
    Subsingleton.elim _ _
  have hT : topThroughOrderIso D.flip = cIso.trans ((bottomThroughOrderIso D).trans eT.symm) :=
    Subsingleton.elim _ _
  refine Equiv.ext fun r ↦ ?_
  have hr : (eT (topThroughOrderIso D.flip (corePerm D.flip r))).1 =
      (bottomThroughOrderIso D ((corePerm D).symm (cIso r))).1 := by
    rw [topThroughOrderIso_corePerm D.flip]
    change (D.flip.throughEquiv (bottomThroughOrderIso D.flip r)).1 = _
    rw [throughEquiv_flip D]
    have hb : (⟨(bottomThroughOrderIso D.flip r).1,
        (D.isThrough_flip (Sum.inl _)).mp (bottomThroughOrderIso D.flip r).2⟩ :
        {j : Fin k // D.IsThrough (Sum.inr j)}) = topThroughOrderIso D (cIso r) := by
      change eB (bottomThroughOrderIso D.flip r) = _; rw [hB]; simp
    rw [hb]; congr 1; apply D.throughEquiv.injective; simp [corePerm]
  have hr' : bottomThroughOrderIso D (cIso (corePerm D.flip r)) =
      bottomThroughOrderIso D ((corePerm D).symm (cIso r)) :=
    Subtype.ext ((by rw [hT]; simp :
      (bottomThroughOrderIso D (cIso (corePerm D.flip r))).1 = _).trans hr)
  simpa [cIso, Perm.inv_def] using congrArg cIso.symm ((bottomThroughOrderIso D).injective hr')

end Cut

section Glue

variable {k p : ℕ}

private theorem glueFun_involutive (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    Function.Involutive (fun x : Fin k ⊕ Fin k ↦
      match x with
      | .inl i => if h : B.val i = i then
          .inr (T.defectOrderIso (π (B.defectOrderIso.symm ⟨i, h⟩))).1 else .inl (B.val i)
      | .inr j => if h : T.val j = j then
          .inl (B.defectOrderIso (π.symm (T.defectOrderIso.symm ⟨j, h⟩))).1
        else .inr (T.val j)) := by
  rintro (i | j) <;> dsimp only
  · by_cases hi : B.val i = i
    · simp [hi, (T.defectOrderIso (π (B.defectOrderIso.symm ⟨i, hi⟩))).2]
    · simp [hi, Ne.symm hi]
  · by_cases hj : T.val j = j
    · simp [hj, (B.defectOrderIso (π.symm (T.defectOrderIso.symm ⟨j, hj⟩))).2]
    · simp [hj, Ne.symm hj]

/-- **Glue two Brauer half-diagrams along a core permutation**: non-defects of `B` form bottom caps,
non-defects of `T` form top cups, and defect `r` of `B` matches defect `π r` of `T`. -/
@[expose]
def glueHalf (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    {D : BrauerDiagram k // D.propagatingNumber = p} :=
  let D : BrauerDiagram k :=
    PerfectMatching.mk
      (Function.Involutive.toPerm
        (fun x : Fin k ⊕ Fin k ↦
          match x with
          | .inl i => if h : B.val i = i then
              .inr (T.defectOrderIso (π (B.defectOrderIso.symm ⟨i, h⟩))).1 else .inl (B.val i)
          | .inr j => if h : T.val j = j then
              .inl (B.defectOrderIso (π.symm (T.defectOrderIso.symm ⟨j, h⟩))).1 else .inr (T.val j))
        (by exact glueFun_involutive B T π))
      (by exact glueFun_involutive B T π)
      (by rintro (i | j) <;> dsimp only [Function.Involutive.coe_toPerm] <;> split_ifs <;> simp_all)
  ⟨D, by
    rw [D.propagatingNumber_def]
    have hbt : D.bottomThrough = B.defects := by
      ext i
      rw [D.mem_bottomThrough, D.isThrough_def, PerfectMatching.val_mk,
        Function.Involutive.coe_toPerm, B.mem_defects]
      dsimp only; by_cases hi : B.val i = i <;> simp [hi]
    rw [hbt, B.card_defects]⟩

/-- Pointwise evaluation formula for `glueHalf B T π` on the boundary `Fin k ⊕ Fin k`. -/
theorem glueHalf_def (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) (x : Fin k ⊕ Fin k) :
    (glueHalf B T π).1.val x =
      match x with
      | .inl i => if h : B.val i = i then
          .inr (T.defectOrderIso (π (B.defectOrderIso.symm ⟨i, h⟩))).1 else .inl (B.val i)
      | .inr j => if h : T.val j = j then
          .inl (B.defectOrderIso (π.symm (T.defectOrderIso.symm ⟨j, h⟩))).1
        else .inr (T.val j) := by
  rw [glueHalf, PerfectMatching.val_mk, Function.Involutive.coe_toPerm]

/-- Bottom-boundary evaluation formula for `PaperLib.BrauerDiagram.glueHalf`. -/
@[simp]
theorem glueHalf_val_inl (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) (i : Fin k) :
    (glueHalf B T π).1.val (Sum.inl i) =
      if h : B.val i = i then Sum.inr (T.defectOrderIso (π (B.defectOrderIso.symm ⟨i, h⟩))).1
      else Sum.inl (B.val i) := glueHalf_def B T π (Sum.inl i)

/-- Top-boundary evaluation formula for `PaperLib.BrauerDiagram.glueHalf`. -/
@[simp]
theorem glueHalf_val_inr (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) (j : Fin k) :
    (glueHalf B T π).1.val (Sum.inr j) =
      if h : T.val j = j then Sum.inl (B.defectOrderIso (π.symm (T.defectOrderIso.symm ⟨j, h⟩))).1
      else Sum.inr (T.val j) := glueHalf_def B T π (Sum.inr j)

/-- Cutting the bottom half of `glueHalf B T π` recovers `B`. -/
@[simp]
theorem bottomHalf_glueHalf (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    (bottomHalf (glueHalf B T π).1).val = B.val := Equiv.ext fun i ↦ by
  by_cases hi : B.val i = i
  · have ht : (glueHalf B T π).1.IsThrough (Sum.inl i) := by
      rw [(glueHalf B T π).1.isThrough_def, glueHalf_val_inl, dite_eq_left hi]; simp
    rw [(bottomHalf_apply_eq_self_iff (glueHalf B T π).1 i).mpr ht, hi]
  · have hc : (glueHalf B T π).1.IsCap (Sum.inl i) := by
      rw [(glueHalf B T π).1.isCap_def, glueHalf_val_inl, dite_eq_right hi]; exact ⟨rfl, rfl⟩
    exact Sum.inl_injective <| by
      rw [inl_bottomHalf_apply_of_isCap (glueHalf B T π).1 hc, glueHalf_val_inl, dite_eq_right hi]

/-- Cutting the top half of `glueHalf B T π` recovers `T`. -/
@[simp]
theorem topHalf_glueHalf (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    (topHalf (glueHalf B T π).1).val = T.val := by
  have hflip : (glueHalf B T π).1.flip = (glueHalf T B π⁻¹).1 := Subtype.ext <| Equiv.ext fun x ↦ by
    rcases x with j | i
    · rw [flip_val_inl, glueHalf_val_inr, glueHalf_val_inl]
      by_cases hj : T.val j = j <;> simp [hj, Perm.inv_def]
    · rw [flip_val_inr, glueHalf_val_inl, glueHalf_val_inr]
      by_cases hi : B.val i = i <;> simp [hi, Perm.inv_def]
  rw [← val_bottomHalf_flip, hflip, bottomHalf_glueHalf]

/-- Extracting the core permutation of `glueHalf B T π` recovers `π` (up to `finCongr`). -/
@[simp]
theorem corePerm_glueHalf (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    (finCongr (glueHalf B T π).2).permCongr (corePerm (glueHalf B T π).1) = π := by
  set G := glueHalf B T π
  let cIso : Fin G.1.propagatingNumber ≃o Fin p := Fin.castOrderIso G.2
  let eB : {i : Fin k // G.1.IsThrough (Sum.inl i)} ≃o {i : Fin k // B.val i = i} :=
    ⟨⟨fun i ↦ ⟨i.1, by
        rw [← bottomHalf_glueHalf B T π]; exact (bottomHalf_apply_eq_self_iff G.1 i.1).mpr i.2⟩,
      fun i ↦ ⟨i.1, by
        rw [← bottomHalf_apply_eq_self_iff G.1 i.1, bottomHalf_glueHalf B T π]; exact i.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let eT : {j : Fin k // G.1.IsThrough (Sum.inr j)} ≃o {j : Fin k // T.val j = j} :=
    ⟨⟨fun j ↦ ⟨j.1, by
        rw [← topHalf_glueHalf B T π]; exact (topHalf_apply_eq_self_iff G.1 j.1).mpr j.2⟩,
      fun j ↦ ⟨j.1, by
        rw [← topHalf_apply_eq_self_iff G.1 j.1, topHalf_glueHalf B T π]; exact j.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hB : (bottomThroughOrderIso G.1).trans eB = cIso.trans B.defectOrderIso :=
    Subsingleton.elim _ _
  have hT : (topThroughOrderIso G.1).trans eT = cIso.trans T.defectOrderIso :=
    Subsingleton.elim _ _
  refine Equiv.ext fun r ↦ T.defectOrderIso.injective (Subtype.ext ?_)
  have h1 : (T.defectOrderIso ((finCongr G.2).permCongr (corePerm G.1) r)).1 =
      (eT (topThroughOrderIso G.1 (corePerm G.1 (cIso.symm r)))).1 := by
    simpa [cIso] using (congrArg (fun f : Fin G.1.propagatingNumber ≃o {j : Fin k // T.val j = j} ↦
      (f (corePerm G.1 (cIso.symm r))).1) hT).symm
  rw [h1, topThroughOrderIso_corePerm G.1]
  change (G.1.throughEquiv (bottomThroughOrderIso G.1 (cIso.symm r))).1 = _
  apply Sum.inr_injective
  rw [G.1.inr_throughEquiv, glueHalf_val_inl]
  have hb := congrArg (fun f : Fin G.1.propagatingNumber ≃o {i : Fin k // B.val i = i} ↦
    f (cIso.symm r)) hB
  have hb_prop : B.val (bottomThroughOrderIso G.1 (cIso.symm r)).1 =
      (bottomThroughOrderIso G.1 (cIso.symm r)).1 :=
    (eB (bottomThroughOrderIso G.1 (cIso.symm r))).2
  rw [dite_eq_left hb_prop]; congr 2
  have hb' : (⟨(bottomThroughOrderIso G.1 (cIso.symm r)).1, hb_prop⟩ :
      {i : Fin k // B.val i = i}) = B.defectOrderIso r :=
    Subtype.ext (by simpa [cIso, eB] using congrArg Subtype.val hb)
  rw [hb', OrderIso.symm_apply_apply]

end Glue

/-! ### 4. Graham–Lehrer Cellular Equivalence, Planarity Criterion, and Stratum Enumeration -/

private theorem glueHalf_cut {k : ℕ} (D : BrauerDiagram k) :
    (glueHalf (bottomHalf D) (topHalf D) (corePerm D)).1 = D := by
  let eB : {i : Fin k // D.IsThrough (Sum.inl i)} ≃o {i : Fin k // (bottomHalf D).val i = i} :=
    ⟨⟨fun i ↦ ⟨i.1, (bottomHalf_apply_eq_self_iff D i.1).mpr i.2⟩,
      fun i ↦ ⟨i.1, (bottomHalf_apply_eq_self_iff D i.1).mp i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Iff.rfl⟩
  let eT : {j : Fin k // D.IsThrough (Sum.inr j)} ≃o {j : Fin k // (topHalf D).val j = j} :=
    ⟨⟨fun j ↦ ⟨j.1, (topHalf_apply_eq_self_iff D j.1).mpr j.2⟩,
      fun j ↦ ⟨j.1, (topHalf_apply_eq_self_iff D j.1).mp j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hB : (bottomHalf D).defectOrderIso = (bottomThroughOrderIso D).trans eB :=
    Subsingleton.elim _ _
  have hT : (topHalf D).defectOrderIso = (topThroughOrderIso D).trans eT :=
    Subsingleton.elim _ _
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rcases x with i | j
  · rw [glueHalf_val_inl]
    by_cases hi : (bottomHalf D).val i = i
    · rw [dite_eq_left hi]
      have ht : D.IsThrough (Sum.inl i) := (bottomHalf_apply_eq_self_iff D i).mp hi
      have hr : bottomThroughOrderIso D ((bottomHalf D).defectOrderIso.symm ⟨i, hi⟩) = ⟨i, ht⟩ :=
        eB.injective (by
          change ((bottomThroughOrderIso D).trans eB) _ = ⟨i, hi⟩
          rw [← hB, OrderIso.apply_symm_apply])
      have htop : ((topHalf D).defectOrderIso
          (corePerm D ((bottomHalf D).defectOrderIso.symm ⟨i, hi⟩))).1 =
          (D.throughEquiv ⟨i, ht⟩).1 := by
        rw [hT]; change (topThroughOrderIso D (corePerm D _)).1 = _
        rw [topThroughOrderIso_corePerm D, hr]
      rw [htop, D.inr_throughEquiv]
    · rw [dite_eq_right hi]
      exact inl_bottomHalf_apply_of_isCap D ((D.isCap_inl_iff i).mpr fun ht ↦
        hi ((bottomHalf_apply_eq_self_iff D i).mpr ht))
  · rw [glueHalf_val_inr]
    by_cases hj : (topHalf D).val j = j
    · rw [dite_eq_left hj]
      have ht : D.IsThrough (Sum.inr j) := (topHalf_apply_eq_self_iff D j).mp hj
      have hs : topThroughOrderIso D ((topHalf D).defectOrderIso.symm ⟨j, hj⟩) = ⟨j, ht⟩ :=
        eT.injective (by
          change ((topThroughOrderIso D).trans eT) _ = ⟨j, hj⟩
          rw [← hT, OrderIso.apply_symm_apply])
      have hcore : bottomThroughOrderIso D
          ((corePerm D).symm ((topHalf D).defectOrderIso.symm ⟨j, hj⟩)) =
          D.throughEquiv.symm ⟨j, ht⟩ :=
        D.throughEquiv.injective (by
          rw [Equiv.apply_symm_apply, ← topThroughOrderIso_corePerm D, Equiv.apply_symm_apply, hs])
      have hbot : ((bottomHalf D).defectOrderIso
          ((corePerm D).symm ((topHalf D).defectOrderIso.symm ⟨j, hj⟩))).1 =
          (D.throughEquiv.symm ⟨j, ht⟩).1 := by
        rw [hB]; change (bottomThroughOrderIso D _).1 = _; rw [hcore]
      rw [hbot, D.inl_throughEquiv_symm]
    · rw [dite_eq_right hj]
      exact inr_topHalf_apply_of_isCup D ((D.isCup_inr_iff j).mpr fun ht ↦
        hj ((topHalf_apply_eq_self_iff D j).mpr ht))

/-- **Graham–Lehrer cellular equivalence** between Brauer diagrams on `k` strands with propagating
number `p` and cellular triples `(B, T, π)` in
`BrauerHalfDiagram k p × BrauerHalfDiagram k p × Equiv.Perm (Fin p)`. -/
@[expose]
def cellularEquiv (k p : ℕ) :
    {D : BrauerDiagram k // D.propagatingNumber = p} ≃
      BrauerHalfDiagram k p × BrauerHalfDiagram k p × Equiv.Perm (Fin p) where
  toFun D :=
    (⟨(bottomHalf D.1).1, (bottomHalf D.1).2.1, (bottomHalf D.1).2.2.trans D.2⟩,
     ⟨(topHalf D.1).1, (topHalf D.1).2.1, (topHalf D.1).2.2.trans D.2⟩,
     (finCongr D.2).permCongr (corePerm D.1))
  invFun P := glueHalf P.1 P.2.1 P.2.2
  left_inv D := by rcases D with ⟨D, rfl⟩; exact Subtype.ext (glueHalf_cut D)
  right_inv := fun ⟨B, T, π⟩ ↦ Prod.ext (Subtype.ext (bottomHalf_glueHalf B T π))
    (Prod.ext (Subtype.ext (topHalf_glueHalf B T π)) (corePerm_glueHalf B T π))

/-- Forward evaluation of `PaperLib.BrauerDiagram.cellularEquiv`. -/
@[simp]
theorem cellularEquiv_apply {k p : ℕ} (D : {D : BrauerDiagram k // D.propagatingNumber = p}) :
    cellularEquiv k p D =
      (⟨(bottomHalf D.1).1, (bottomHalf D.1).2.1, (bottomHalf D.1).2.2.trans D.2⟩,
       ⟨(topHalf D.1).1, (topHalf D.1).2.1, (topHalf D.1).2.2.trans D.2⟩,
       (finCongr D.2).permCongr (corePerm D.1)) := rfl

/-- Inverse evaluation of `PaperLib.BrauerDiagram.cellularEquiv` equals
`PaperLib.BrauerDiagram.glueHalf`. -/
@[simp]
theorem cellularEquiv_symm_apply {k p : ℕ}
    (P : BrauerHalfDiagram k p × BrauerHalfDiagram k p × Equiv.Perm (Fin p)) :
    (cellularEquiv k p).symm P = glueHalf P.1 P.2.1 P.2.2 := rfl

private theorem bottomHalf_toBrauerDiagram {k : ℕ} (x : TLDiagram k k) :
    (bottomHalf x.toBrauerDiagram).val = x.bottomHalf.val := Equiv.ext fun i ↦ by
  have hcast : finSumFinRevEquiv k k (k + k) rfl (Sum.inl i) = i.castAdd k := Fin.ext (by simp)
  have hpartner : finSumFinRevEquiv k k (k + k) rfl (x.toBrauerDiagram.val (Sum.inl i)) =
      x.matching.1.val (i.castAdd k) := by rw [← hcast, x.finSumFinRevEquiv_toBrauerDiagram_val]
  rw [TLDiagram.bottomHalf_apply]
  by_cases hcap : x.toBrauerDiagram.IsCap (Sum.inl i)
  · rcases hDest : x.toBrauerDiagram.val (Sum.inl i) with a | b
    · have hlt : (x.matching.1.val (i.castAdd k) : ℕ) < k := by
        rw [← hpartner, hDest, finSumFinRevEquiv_inl_val]; exact a.isLt
      rw [dite_eq_left hlt]
      have hinl := inl_bottomHalf_apply_of_isCap x.toBrauerDiagram hcap
      rw [hDest] at hinl
      have ha : (bottomHalf x.toBrauerDiagram).val i = a := Sum.inl_injective hinl
      have hval : (a : ℕ) = (x.matching.1.val (i.castAdd k) : ℕ) := by
        rw [← hpartner, hDest, finSumFinRevEquiv_inl_val]
      rw [ha]; exact Fin.ext hval
    · exfalso
      have hc := (x.toBrauerDiagram.isCap_def (Sum.inl i)).mp hcap; rw [hDest] at hc; simp at hc
  · have hthr : x.toBrauerDiagram.IsThrough (Sum.inl i) :=
      not_not.mp ((x.toBrauerDiagram.isCap_inl_iff i).not.mp hcap)
    rcases hDest : x.toBrauerDiagram.val (Sum.inl i) with a | b
    · exfalso
      have ht := (x.toBrauerDiagram.isThrough_def (Sum.inl i)).mp hthr; rw [hDest] at ht; simp at ht
    · have hnlt : ¬ (x.matching.1.val (i.castAdd k) : ℕ) < k := by
        rw [← hpartner, hDest, finSumFinRevEquiv_inr_val]; omega
      rw [dite_eq_right hnlt]
      exact (bottomHalf_apply_eq_self_iff x.toBrauerDiagram i).mpr hthr

private theorem isHalfDiagram_bottomHalf_of_isPlanar {k : ℕ} {D : BrauerDiagram k}
    (hD : D.IsPlanar) : (bottomHalf D).1.IsHalfDiagram := by
  obtain ⟨x, rfl⟩ := TLDiagram.exists_toBrauerDiagram_eq_iff.mpr hD
  rw [bottomHalf_toBrauerDiagram x]; exact x.bottomHalf.2.1

private theorem isHalfDiagram_topHalf_of_isPlanar {k : ℕ} {D : BrauerDiagram k}
    (hD : D.IsPlanar) : (topHalf D).1.IsHalfDiagram := by
  obtain ⟨x, rfl⟩ := TLDiagram.exists_toBrauerDiagram_eq_iff.mpr hD
  rw [← val_bottomHalf_flip]
  exact isHalfDiagram_bottomHalf_of_isPlanar
    (TLDiagram.toBrauerDiagram_verticalReflect x ▸ TLDiagram.isPlanar_toBrauerDiagram _)

private theorem corePerm_eq_one_of_isPlanar {k : ℕ} {D : BrauerDiagram k} (hD : D.IsPlanar) :
    corePerm D = 1 := by
  have hmono : StrictMono (corePerm D) := fun r s hrs ↦ by
    by_contra hle
    have hgt := (not_lt.mp hle).lt_of_ne fun he ↦ hrs.ne ((corePerm D).injective he.symm)
    have hltB := (bottomThroughOrderIso D).strictMono hrs
    have hgtT := (topThroughOrderIso D).strictMono hgt
    rw [topThroughOrderIso_corePerm D, topThroughOrderIso_corePerm D] at hgtT
    have hDi := (D.inr_throughEquiv (bottomThroughOrderIso D r)).symm
    have hDi' := (D.inr_throughEquiv (bottomThroughOrderIso D s)).symm
    refine (not_isPlanar_iff.mpr ⟨Sum.inl (bottomThroughOrderIso D r).1,
      Sum.inl (bottomThroughOrderIso D s).1, ?_, ?_, ?_⟩) hD
    · exact (finSumFinRevEquiv_inl_lt_inl_iff k k (k + k) rfl).mpr hltB
    · rw [hDi]; exact finSumFinRevEquiv_inl_lt_inr k k (k + k) rfl _ _
    · rw [hDi, hDi']; exact (finSumFinRevEquiv_inr_lt_inr_iff k k (k + k) rfl).mpr hgtT
  exact Equiv.ext fun r ↦ congrFun hmono.eq_id r

private theorem glueHalf_one_eq_brauerDiagramEquiv_glue {k p : ℕ} (HB HT : HalfDiagram k p) :
    (glueHalf (HalfDiagram.toBrauerHalfDiagram HB) (HalfDiagram.toBrauerHalfDiagram HT) 1).1 =
      (PlanarMatching.brauerDiagramEquiv k (HB.glue HT)).1 := by
  refine Subtype.ext (Equiv.ext fun y ↦ (finSumFinRevEquiv k k (k + k) rfl).injective ?_)
  rw [PlanarMatching.coe_brauerDiagramEquiv_apply, PerfectMatching.congr_val_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  have hDefIso : (HalfDiagram.toBrauerHalfDiagram HB).defectOrderIso.symm.trans
      (HalfDiagram.toBrauerHalfDiagram HT).defectOrderIso = HB.defectOrderIso HT :=
    Subsingleton.elim _ _
  rcases y with i | j
  · have hb : finSumFinRevEquiv k k (k + k) rfl (Sum.inl i) = i.castAdd k := Fin.ext (by simp)
    rw [hb, TauCeti.HalfDiagram.glue_apply_bottom, glueHalf_val_inl]
    by_cases hi : HB.val i = i
    · have hi' : (HalfDiagram.toBrauerHalfDiagram HB).val i = i := hi
      rw [dite_eq_left hi, dite_eq_left hi']
      have hval : ((HalfDiagram.toBrauerHalfDiagram HT).defectOrderIso
          ((1 : Perm (Fin p))
            ((HalfDiagram.toBrauerHalfDiagram HB).defectOrderIso.symm ⟨i, hi'⟩))).1 =
          (HB.defectOrderIso HT ⟨i, hi⟩).1 := by
        rw [Perm.one_apply]
        exact congrArg Subtype.val (congrArg (fun f : {x // HB.val x = x} ≃o {x // HT.val x = x} ↦
          f ⟨i, hi⟩) hDefIso)
      apply Fin.ext; simp only [finSumFinRevEquiv_inr_val, hval]
      have := (HB.defectOrderIso HT ⟨i, hi⟩).1.isLt; omega
    · have hi' : (HalfDiagram.toBrauerHalfDiagram HB).val i ≠ i := hi
      rw [dite_eq_right hi, dite_eq_right hi']; exact Fin.ext (by simp)
  · have ht : finSumFinRevEquiv k k (k + k) rfl (Sum.inr j) = ⟨k + k - 1 - j, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [ht, TauCeti.HalfDiagram.glue_apply_top, glueHalf_val_inr]
    by_cases hj : HT.val j = j
    · have hj' : (HalfDiagram.toBrauerHalfDiagram HT).val j = j := hj
      rw [dite_eq_left hj, dite_eq_left hj']
      have hSymm : (HalfDiagram.toBrauerHalfDiagram HT).defectOrderIso.symm.trans
          (HalfDiagram.toBrauerHalfDiagram HB).defectOrderIso = (HB.defectOrderIso HT).symm :=
        Subsingleton.elim _ _
      have hval : ((HalfDiagram.toBrauerHalfDiagram HB).defectOrderIso
          ((1 : Perm (Fin p)).symm
            ((HalfDiagram.toBrauerHalfDiagram HT).defectOrderIso.symm ⟨j, hj'⟩))).1 =
          ((HB.defectOrderIso HT).symm ⟨j, hj⟩).1 := by
        change ((HalfDiagram.toBrauerHalfDiagram HB).defectOrderIso
          ((HalfDiagram.toBrauerHalfDiagram HT).defectOrderIso.symm ⟨j, hj'⟩)).1 = _
        exact congrArg Subtype.val (congrArg (fun f : {x // HT.val x = x} ≃o {x // HB.val x = x} ↦
          f ⟨j, hj⟩) hSymm)
      apply Fin.ext; simp only [finSumFinRevEquiv_inl_val, Fin.val_castAdd]
      exact congrArg Fin.val hval
    · have hj' : (HalfDiagram.toBrauerHalfDiagram HT).val j ≠ j := hj
      rw [dite_eq_right hj, dite_eq_right hj']; apply Fin.ext
      simp only [finSumFinRevEquiv_inr_val, HalfDiagram.val_toBrauerHalfDiagram]
      have := (HT.val j).isLt; omega

/-- **Planarity criterion in cellular gluing coordinates**: `glueHalf B T π` is planar iff both
half-diagrams `B` and `T` are planar half-diagrams and `π = 1`. -/
theorem isPlanar_glueHalf_iff {k p : ℕ} (B T : BrauerHalfDiagram k p) (π : Equiv.Perm (Fin p)) :
    (glueHalf B T π).1.IsPlanar ↔ B.1.IsHalfDiagram ∧ T.1.IsHalfDiagram ∧ π = 1 := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hB := isHalfDiagram_bottomHalf_of_isPlanar hP
    have hT := isHalfDiagram_topHalf_of_isPlanar hP
    rw [bottomHalf_glueHalf] at hB; rw [topHalf_glueHalf] at hT
    refine ⟨hB, hT, ?_⟩
    rw [← corePerm_glueHalf B T π, corePerm_eq_one_of_isPlanar hP]; ext r; simp
  · rintro ⟨hB, hT, rfl⟩
    obtain ⟨HB, rfl⟩ := HalfDiagram.exists_toBrauerHalfDiagram_eq_iff.mpr hB
    obtain ⟨HT, rfl⟩ := HalfDiagram.exists_toBrauerHalfDiagram_eq_iff.mpr hT
    rw [glueHalf_one_eq_brauerDiagramEquiv_glue]
    exact (PlanarMatching.brauerDiagramEquiv k (HB.glue HT)).2

/-- **Cellular planarity criterion**: `D` is planar iff its bottom and top halves are planar
half-diagrams and `corePerm D = 1`. -/
theorem isPlanar_iff_halves_and_corePerm {k : ℕ} (D : BrauerDiagram k) :
    D.IsPlanar ↔ (bottomHalf D).1.IsHalfDiagram ∧ (topHalf D).1.IsHalfDiagram ∧ corePerm D = 1 := by
  conv_lhs => rw [← glueHalf_cut D]
  exact isPlanar_glueHalf_iff (bottomHalf D) (topHalf D) (corePerm D)

/-- Nontrivial witness on `3` strands: `permToBrauer (Equiv.swap 0 1)` has planar bottom and top
halves (`1`), yet `corePerm ≠ 1` and `¬ IsPlanar`. -/
theorem exists_brauerDiagram_corePerm_ne_one :
    ∃ D : BrauerDiagram 3,
      (bottomHalf D).1.IsHalfDiagram ∧ (topHalf D).1.IsHalfDiagram ∧
        corePerm D ≠ 1 ∧ ¬ D.IsPlanar := by
  have hb : (bottomHalf (permToBrauer (Equiv.swap 0 1 : Perm (Fin 3)))).1 = 1 :=
    Equiv.ext fun i ↦ (bottomHalf_apply_eq_self_iff (permToBrauer _) i).mpr
      (isThrough_permToBrauer _ (Sum.inl i))
  have ht : (topHalf (permToBrauer (Equiv.swap 0 1 : Perm (Fin 3)))).1 = 1 :=
    Equiv.ext fun j ↦ (topHalf_apply_eq_self_iff (permToBrauer _) j).mpr
      (isThrough_permToBrauer _ (Sum.inr j))
  have hbH : (bottomHalf (permToBrauer (Equiv.swap 0 1 : Perm (Fin 3)))).1.IsHalfDiagram := by
    rw [hb]; decide
  have htH : (topHalf (permToBrauer (Equiv.swap 0 1 : Perm (Fin 3)))).1.IsHalfDiagram := by
    rw [ht]; decide
  have hnp : ¬ (permToBrauer (Equiv.swap 0 1 : Perm (Fin 3))).IsPlanar := by
    rw [isPlanar_permToBrauer_iff]; decide
  exact ⟨permToBrauer (Equiv.swap 0 1), hbH, htH,
    fun hcore ↦ hnp ((isPlanar_iff_halves_and_corePerm _).mpr ⟨hbH, htH, hcore⟩), hnp⟩

end BrauerDiagram

/-- **Stratum cardinality**: `brauerHalfCount k p ^ 2 * p !` Brauer diagrams on `k` strands have
propagating number `p`. -/
theorem card_brauerDiagram_propagatingNumber_eq (k p : ℕ) :
    Fintype.card {D : BrauerDiagram k // D.propagatingNumber = p} =
      brauerHalfCount k p ^ 2 * p ! := by
  rw [Fintype.card_congr (BrauerDiagram.cellularEquiv k p), Fintype.card_prod, Fintype.card_prod,
    card_brauerHalfDiagram, Fintype.card_perm, Fintype.card_fin]
  ring

/-- **Graham–Lehrer cellular dimension identity**: summing `brauerHalfCount k p ^ 2 * p !` over
`0 ≤ p ≤ k` yields `(2 * k - 1)‼`. -/
theorem sum_brauerHalfCount_sq_mul_factorial (k : ℕ) :
    ∑ p ∈ Finset.range (k + 1), brauerHalfCount k p ^ 2 * p ! = (2 * k - 1)‼ := by
  have hf : ∀ D ∈ (Finset.univ : Finset (BrauerDiagram k)),
      D.propagatingNumber ∈ Finset.range (k + 1) := fun D _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le D.propagatingNumber_le)
  rw [← card_brauerDiagram k, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hf]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← card_brauerDiagram_propagatingNumber_eq k p, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun D ↦ ⟨D.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2⟩⟩
      invFun := fun D ↦ ⟨D.1, (Finset.mem_filter.mp D.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end PaperLib
