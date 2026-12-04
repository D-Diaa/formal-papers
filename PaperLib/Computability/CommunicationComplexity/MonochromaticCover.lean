module

public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Communication.AhoUllmanYannakakis
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monochromatic Rectangle Covers and Sign-Matrix Distinct Rows

A combinatorial rectangle `A ×ˢ B` is monochromatic for `f : X → Y → Z` when `f` is constant on
`A ×ˢ B`. The minimum monochromatic rectangle cover number `monochromaticCoverNumber f` counts the
fewest monochromatic rectangles needed to cover `X × Y` (allowing overlaps), proved here under
standard Lean axioms together with its exact relationship to nondeterministic `0`- and `1`-cover
numbers, protocol leaf partitions, rectangle averaging, and the `2 ^ rank` upper bound on distinct
rows and columns of `±1` sign matrices over fields.

## Main definitions

* `PaperLib.Communication.IsMonochromaticRectangle`: `f` is constant on `A ×ˢ B`.
* `PaperLib.Communication.IsMonochromaticCover`: a family of monochromatic rectangles covering all
  of `X × Y`.
* `PaperLib.Communication.monochromaticCoverNumber`: minimum number of monochromatic rectangles
  covering `X × Y`, valued in `ℕ∞`.

## Main results

* `PaperLib.Communication.monochromaticCoverNumber_bool_eq_add`: for Boolean `f`, the monochromatic
  cover number equals `C⁰(f) + C¹(f)`.
* `PaperLib.Communication.monochromaticCoverNumber_le_tilingNumber`: every monochromatic tiling
  gives a monochromatic cover of no greater size.
* `PaperLib.Communication.logb_monochromaticCoverNumber_le_ecomplexityFun`: `log₂ C(f) ≤ D(f)` on
  finite domains.
* `PaperLib.Communication.exists_monochromaticRectangle_card_ge`: by averaging, some monochromatic
  rectangle in an optimal cover has cardinality at least `|X| · |Y| / C(f)`.
* `PaperLib.Communication.card_image_signMatrix_le_two_pow_rank` and
  `PaperLib.Communication.card_rows_le_two_pow_rank_signMatrix`: a `±1` sign matrix of rank `r` over
  a field has at most `2 ^ r` distinct rows (and symmetrically at most `2 ^ r` distinct columns).

## References

* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  Chapter 2, Definition 2.1 and Proposition 2.2.
* A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020, Chapter 1, `doi:10.1017/9781108671644`.
-/

public section

namespace PaperLib.Communication

open Cslib.Communication Finset

section MonochromaticCover

variable {X Y Z X' Y' : Type*}

/-- A rectangle `A ×ˢ B` is monochromatic for `f` when `f` takes at most one value on `A ×ˢ B`. -/
@[expose]
def IsMonochromaticRectangle (f : X → Y → Z) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ x' ∈ A, ∀ y' ∈ B, f x y = f x' y'

/-- A rectangle with empty left side is vacuously monochromatic. -/
@[simp]
theorem isMonochromaticRectangle_empty_left (f : X → Y → Z) (B : Set Y) :
    IsMonochromaticRectangle f ∅ B :=
  fun _ hx ↦ hx.elim

/-- A rectangle with empty right side is vacuously monochromatic. -/
@[simp]
theorem isMonochromaticRectangle_empty_right (f : X → Y → Z) (A : Set X) :
    IsMonochromaticRectangle f A ∅ :=
  fun _ _ _ hy ↦ hy.elim

/-- Every singleton rectangle `{a} ×ˢ {b}` is monochromatic. -/
@[simp]
theorem isMonochromaticRectangle_singleton (f : X → Y → Z) (a : X) (b : Y) :
    IsMonochromaticRectangle f {a} {b} := by
  rintro _ rfl _ rfl _ rfl _ rfl
  rfl

/-- On a nonempty output alphabet `Z`, a rectangle is monochromatic iff some fixed output `z : Z`
is taken on all of `A ×ˢ B`. -/
theorem isMonochromaticRectangle_iff_exists [Nonempty Z] {f : X → Y → Z} {A : Set X} {B : Set Y} :
    IsMonochromaticRectangle f A B ↔ ∃ z : Z, ∀ x ∈ A, ∀ y ∈ B, f x y = z := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ x hx y hy x' hx' y' hy' ↦
    (hz x hx y hy).trans (hz x' hx' y' hy').symm⟩
  by_cases hne : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
    exact ⟨f x₀ y₀, fun x hx y hy ↦ h x hx y hy x₀ hx₀ y₀ hy₀⟩
  · refine ⟨Classical.arbitrary Z, fun x hx y hy ↦ (hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩).elim⟩

/-- Monochromaticity is preserved when shrinking either side of the rectangle. -/
theorem IsMonochromaticRectangle.mono {f : X → Y → Z} {A A' : Set X} {B B' : Set Y}
    (h : IsMonochromaticRectangle f A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsMonochromaticRectangle f A' B' :=
  fun x hx y hy x' hx' y' hy' ↦ h x (hA hx) y (hB hy) x' (hA hx') y' (hB hy')

/-- Pulling back a monochromatic rectangle along input maps yields a monochromatic rectangle. -/
theorem IsMonochromaticRectangle.preimage {f : X → Y → Z} {A : Set X} {B : Set Y}
    (h : IsMonochromaticRectangle f A B) (a : X' → X) (b : Y' → Y) :
    IsMonochromaticRectangle (fun x' y' ↦ f (a x') (b y')) (a ⁻¹' A) (b ⁻¹' B) :=
  fun _ hx _ hy _ hx' _ hy' ↦ h _ hx _ hy _ hx' _ hy'

/-- A family `C : κ → Set X × Set Y` of rectangles is a monochromatic cover of `f` when every
rectangle in `C` is monochromatic for `f` and their union covers `X × Y`. -/
@[expose]
def IsMonochromaticCover (f : X → Y → Z) {κ : Type*} (C : κ → Set X × Set Y) : Prop :=
  (∀ i, IsMonochromaticRectangle f (C i).1 (C i).2) ∧
    ∀ x y, ∃ i, x ∈ (C i).1 ∧ y ∈ (C i).2

/-- Reindexing a monochromatic cover along an injective map, padding unused indices with
`(∅, ∅)`. -/
theorem IsMonochromaticCover.of_embedding {f : X → Y → Z} {κ κ' : Type*}
    {C : κ → Set X × Set Y} (hC : IsMonochromaticCover f C) (e : κ ↪ κ') :
    IsMonochromaticCover f (Function.extend e C fun _ ↦ (∅, ∅)) := by
  refine ⟨fun j x hx y hy x' hx' y' hy' ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply] at hx hy hx' hy'
      exact hC.1 i x hx y hy x' hx' y' hy'
    · rw [Function.extend_apply' _ _ _ hj] at hx
      exact hx.elim
  · obtain ⟨i, hxy⟩ := hC.2 x y
    exact ⟨e i, by rwa [e.injective.extend_apply]⟩

/-- Minimum number of monochromatic rectangles needed to cover `X × Y`, or `⊤` if no finite
monochromatic cover exists. -/
noncomputable def monochromaticCoverNumber (f : X → Y → Z) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ C : Fin r → Set X × Set Y, IsMonochromaticCover f C}, (r.1 : ℕ∞)

/-- Any finite monochromatic cover indexed by `κ` bounds `monochromaticCoverNumber f` by `|κ|`. -/
theorem IsMonochromaticCover.monochromaticCoverNumber_le {f : X → Y → Z} {κ : Type*} [Fintype κ]
    {C : κ → Set X × Set Y} (hC : IsMonochromaticCover f C) :
    monochromaticCoverNumber f ≤ Fintype.card κ := by
  classical
  exact ENat.iInf_subtype_natCast_le (d := id)
    ⟨_, hC.of_embedding (Fintype.equivFin κ).toEmbedding⟩

/-- Lower bounds on `monochromaticCoverNumber f` are lower bounds on every finite cover. -/
theorem le_monochromaticCoverNumber_iff {f : X → Y → Z} {c : ℕ∞} :
    c ≤ monochromaticCoverNumber f ↔
      ∀ r (C : Fin r → Set X × Set Y), IsMonochromaticCover f C → c ≤ r :=
  (ENat.le_iInf_subtype_natCast_iff (d := id)).trans
    ⟨fun h r C hC ↦ h r ⟨C, hC⟩, fun h r ⟨C, hC⟩ ↦ h r C hC⟩

/-- `monochromaticCoverNumber f ≤ r` iff `f` admits a monochromatic cover of `r` rectangles. -/
theorem monochromaticCoverNumber_le_iff {f : X → Y → Z} {r : ℕ} :
    monochromaticCoverNumber f ≤ r ↔
      ∃ C : Fin r → Set X × Set Y, IsMonochromaticCover f C := by
  classical
  exact (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans
    ⟨fun ⟨_, ⟨C, hC⟩, hsr⟩ ↦ ⟨_, hC.of_embedding (Fin.castLEEmb hsr)⟩,
      fun ⟨C, hC⟩ ↦ ⟨r, ⟨C, hC⟩, le_rfl⟩⟩

/-- Pulling back inputs along `a : X' → X` and `b : Y' → Y` cannot increase the monochromatic
cover number. -/
theorem monochromaticCoverNumber_comap_le (f : X → Y → Z) (a : X' → X) (b : Y' → Y) :
    monochromaticCoverNumber (fun x' y' ↦ f (a x') (b y')) ≤ monochromaticCoverNumber f := by
  refine le_monochromaticCoverNumber_iff.mpr fun r C hC ↦ ?_
  have hpre : IsMonochromaticCover (fun x' y' ↦ f (a x') (b y'))
      (fun i : Fin r ↦ (a ⁻¹' (C i).1, b ⁻¹' (C i).2)) :=
    ⟨fun i ↦ (hC.1 i).preimage a b, fun x' y' ↦ hC.2 (a x') (b y')⟩
  simpa using hpre.monochromaticCoverNumber_le

/-- Every monochromatic rectangle partition `p` induces a monochromatic cover of the same size. -/
theorem isMonochromaticCover_of_partition (p : RectanglePartition X Y Z) :
    IsMonochromaticCover p.run (fun i ↦ (p.alice i, p.bob i)) :=
  ⟨fun _ _ hx _ hy _ hx' _ hy' ↦
      (p.run_eq_output hx hy).trans (p.run_eq_output hx' hy').symm,
    fun x y ↦ ⟨p.part x y, p.part_mem x y⟩⟩

/-- The monochromatic cover number is at most the disjoint tiling number `tilingNumber f`. -/
theorem monochromaticCoverNumber_le_tilingNumber (f : X → Y → Z) :
    monochromaticCoverNumber f ≤ tilingNumber f :=
  le_tilingNumber_iff.mpr fun p hp ↦ by
    subst hp
    simpa using (isMonochromaticCover_of_partition p).monochromaticCoverNumber_le

/-- A protocol `p` covers `X × Y` by at most `p.leafCount` monochromatic leaf rectangles. -/
theorem monochromaticCoverNumber_run_le_leafCount (p : Protocol X Y Z) :
    monochromaticCoverNumber p.run ≤ p.leafCount :=
  (monochromaticCoverNumber_le_tilingNumber p.run).trans p.tilingNumber_le_leafCount

/-- On finite input types, `monochromaticCoverNumber f` is finite and attained by a cover. -/
theorem exists_minimal_monochromaticCover [Finite X] [Finite Y] (f : X → Y → Z) :
    ∃ (r : ℕ) (C : Fin r → Set X × Set Y),
      IsMonochromaticCover f C ∧ (r : ℕ∞) = monochromaticCoverNumber f := by
  obtain ⟨p, hp, hpt⟩ := exists_minimal_tiling f
  have hfin : monochromaticCoverNumber f ≠ ⊤ :=
    ne_top_of_le_ne_top (hpt ▸ ENat.natCast_ne_top p.size)
      (monochromaticCoverNumber_le_tilingNumber f)
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨C, hC⟩ := monochromaticCoverNumber_le_iff.mp hr.ge
  exact ⟨r, C, hC, hr⟩

/-- On finite input types, `monochromaticCoverNumber f ≠ ⊤`. -/
theorem monochromaticCoverNumber_ne_top [Finite X] [Finite Y] (f : X → Y → Z) :
    monochromaticCoverNumber f ≠ ⊤ := by
  obtain ⟨r, _, _, hr⟩ := exists_minimal_monochromaticCover f
  exact hr ▸ ENat.natCast_ne_top r

/-- On nonempty input domains, every monochromatic cover uses at least one rectangle. -/
theorem one_le_monochromaticCoverNumber [Nonempty X] [Nonempty Y] (f : X → Y → Z) :
    (1 : ℕ∞) ≤ monochromaticCoverNumber f := by
  refine le_monochromaticCoverNumber_iff.mpr fun r C hC ↦ ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨i, -⟩ := hC.2 x₀ y₀
  exact_mod_cast Nat.succ_le_of_lt i.pos

/-- On finite nonempty input domains, `1 ≤ (monochromaticCoverNumber f).toNat`. -/
theorem monochromaticCoverNumber_toNat_pos [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Z) : 1 ≤ (monochromaticCoverNumber f).toNat := by
  obtain ⟨r, C, hC, hr⟩ := exists_minimal_monochromaticCover f
  have h1 : (1 : ℕ∞) ≤ r := hr.symm ▸ one_le_monochromaticCoverNumber f
  rw [← hr, ENat.toNat_natCast]
  exact_mod_cast h1

/-- Standard cover bound `log₂ C(f) ≤ D(f)` for functions on finite input types. -/
theorem logb_monochromaticCoverNumber_le_ecomplexityFun [Finite X] [Finite Y] [Nonempty Z]
    (f : X → Y → Z) :
    Real.logb 2 ((monochromaticCoverNumber f).toNat : ℝ) ≤
      ((Protocol.ecomplexityFun f).toNat : ℝ) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hfin_e : Protocol.ecomplexityFun f ≠ ⊤ := by
    obtain ⟨p, hp, _⟩ := exists_minimal_tiling f
    rw [← hp]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) p.ecomplexityFun_run_le
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin_e
  obtain ⟨p, hp_run, hp_depth⟩ := Protocol.ecomplexityFun_le_iff.mp hd.ge
  obtain ⟨r, _, _, hr⟩ := exists_minimal_monochromaticCover f
  have hr_le : r ≤ 2 ^ d := by
    have h1 : (r : ℕ∞) ≤ p.leafCount := by
      rw [hr, ← hp_run]
      exact monochromaticCoverNumber_run_le_leafCount p
    have h2 : r ≤ p.leafCount := by exact_mod_cast h1
    exact h2.trans
      (p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by norm_num) hp_depth))
  rw [← hr, ← hd, ENat.toNat_natCast, ENat.toNat_natCast]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · calc Real.logb 2 (r : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ d) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hr_pos) (by exact_mod_cast hr_le)
      _ = d := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Kushilevitz–Nisan Proposition 2.2**: for any Boolean function `f : X → Y → Bool`, the
monochromatic cover number equals the sum of the `false`-cover and `true`-cover numbers. -/
theorem monochromaticCoverNumber_bool_eq_add (f : X → Y → Bool) :
    monochromaticCoverNumber f =
      Nondeterministic.coverNumberFun false f Set.univ Set.univ +
        Nondeterministic.coverNumberFun true f Set.univ Set.univ := by
  classical
  refine le_antisymm ?_ ?_
  · by_cases htop : Nondeterministic.coverNumberFun false f Set.univ Set.univ = ⊤ ∨
        Nondeterministic.coverNumberFun true f Set.univ Set.univ = ⊤
    · rcases htop with h | h <;> simp [h]
    · push Not at htop
      obtain ⟨r₀, hr₀⟩ := ENat.ne_top_iff_exists.mp htop.1
      obtain ⟨r₁, hr₁⟩ := ENat.ne_top_iff_exists.mp htop.2
      obtain ⟨C₀, hC₀⟩ := Nondeterministic.coverNumberFun_le_iff.mp hr₀.ge
      obtain ⟨C₁, hC₁⟩ := Nondeterministic.coverNumberFun_le_iff.mp hr₁.ge
      obtain ⟨hm₀, hc₀⟩ := Nondeterministic.isCover_fun_iff.mp hC₀
      obtain ⟨hm₁, hc₁⟩ := Nondeterministic.isCover_fun_iff.mp hC₁
      let C : Fin r₀ ⊕ Fin r₁ → Set X × Set Y := Sum.elim C₀ C₁
      have hcov : IsMonochromaticCover f C := by
        refine ⟨?_, fun x y ↦ ?_⟩
        · rintro (i | i) x hx y hy x' hx' y' hy'
          · exact (hm₀ i x trivial hx y trivial hy).trans (hm₀ i x' trivial hx' y' trivial hy').symm
          · exact (hm₁ i x trivial hx y trivial hy).trans (hm₁ i x' trivial hx' y' trivial hy').symm
        · cases hxy : f x y
          · obtain ⟨i, hx, hy⟩ := hc₀ x trivial y trivial hxy
            exact ⟨Sum.inl i, hx, hy⟩
          · obtain ⟨i, hx, hy⟩ := hc₁ x trivial y trivial hxy
            exact ⟨Sum.inr i, hx, hy⟩
      calc monochromaticCoverNumber f ≤ Fintype.card (Fin r₀ ⊕ Fin r₁) :=
            hcov.monochromaticCoverNumber_le
        _ = (r₀ : ℕ∞) + r₁ := by simp
        _ = _ := by rw [hr₀, hr₁]
  · refine le_monochromaticCoverNumber_iff.mpr fun r C hC ↦ ?_
    let S₁ : Finset (Fin r) := univ.filter fun i ↦ ∃ x ∈ (C i).1, ∃ y ∈ (C i).2, f x y = true
    let S₀ : Finset (Fin r) := univ \ S₁
    have hcov₁ : Nondeterministic.IsCover true (fun x y b ↦ f x y = b) Set.univ Set.univ
        (fun i : S₁ ↦ C i.1) := by
      refine Nondeterministic.isCover_fun_iff.mpr ⟨fun ⟨i, hi⟩ x _ hx y _ hy ↦ ?_,
        fun x _ y _ hxy ↦ ?_⟩
      · simp only [S₁, mem_filter, mem_univ, true_and] at hi
        obtain ⟨x₀, hx₀, y₀, hy₀, htrue⟩ := hi
        exact (hC.1 i x hx y hy x₀ hx₀ y₀ hy₀).trans htrue
      · obtain ⟨i, hx, hy⟩ := hC.2 x y
        exact ⟨⟨i, mem_filter.mpr ⟨mem_univ i, x, hx, y, hy, hxy⟩⟩, hx, hy⟩
    have hcov₀ : Nondeterministic.IsCover false (fun x y b ↦ f x y = b) Set.univ Set.univ
        (fun i : S₀ ↦ C i.1) := by
      refine Nondeterministic.isCover_fun_iff.mpr ⟨fun ⟨i, hi⟩ x _ hx y _ hy ↦ ?_,
        fun x _ y _ hxy ↦ ?_⟩
      · simp only [S₀, S₁, mem_sdiff, mem_univ, true_and, mem_filter] at hi
        cases hval : f x y
        · rfl
        · exact (hi ⟨x, hx, y, hy, hval⟩).elim
      · obtain ⟨i, hx, hy⟩ := hC.2 x y
        refine ⟨⟨i, mem_sdiff.mpr ⟨mem_univ i, fun hi ↦ ?_⟩⟩, hx, hy⟩
        simp only [S₁, mem_filter, mem_univ, true_and] at hi
        obtain ⟨x₀, hx₀, y₀, hy₀, htrue⟩ := hi
        have := (hC.1 i x hx y hy x₀ hx₀ y₀ hy₀).symm.trans hxy
        rw [htrue] at this
        exact Bool.false_ne_true this.symm
    calc Nondeterministic.coverNumberFun false f Set.univ Set.univ +
          Nondeterministic.coverNumberFun true f Set.univ Set.univ
        ≤ (Fintype.card S₀ : ℕ∞) + Fintype.card S₁ :=
          add_le_add hcov₀.coverNumberFun_le hcov₁.coverNumberFun_le
      _ = ((#S₀ + #S₁ : ℕ) : ℕ∞) := by simp
      _ = r := by
          have hs : #S₀ + #S₁ = #(univ : Finset (Fin r)) :=
            card_sdiff_add_card_eq_card (subset_univ S₁)
          rw [hs, card_fin]

/-- **Averaging bound for monochromatic covers**: on finite nonempty input types `X` and `Y`, there
exists a monochromatic rectangle `A ×ˢ B` for `f` with
`Fintype.card X * Fintype.card Y ≤ (monochromaticCoverNumber f).toNat * (#A * #B)`. -/
theorem exists_monochromaticRectangle_card_ge [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Z) :
    ∃ (A : Finset X) (B : Finset Y),
      IsMonochromaticRectangle f (A : Set X) (B : Set Y) ∧
        Fintype.card X * Fintype.card Y ≤ (monochromaticCoverNumber f).toNat * (#A * #B) := by
  classical
  obtain ⟨r, C, hC, hr⟩ := exists_minimal_monochromaticCover f
  rw [← hr, ENat.toNat_natCast]
  have hr_pos : 0 < r := by
    have := monochromaticCoverNumber_toNat_pos f
    rw [← hr, ENat.toNat_natCast] at this
    omega
  let A (i : Fin r) : Finset X := univ.filter (· ∈ (C i).1)
  let B (i : Fin r) : Finset Y := univ.filter (· ∈ (C i).2)
  have huniv : (univ : Finset (X × Y)) ⊆ univ.biUnion fun i ↦ A i ×ˢ B i := by
    intro ⟨x, y⟩ _
    obtain ⟨i, hx, hy⟩ := hC.2 x y
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ x, hx⟩,
      mem_filter.mpr ⟨mem_univ y, hy⟩⟩⟩
  have hsum : Fintype.card X * Fintype.card Y ≤ ∑ i : Fin r, # (A i) * # (B i) := by
    calc Fintype.card X * Fintype.card Y
        = #(univ : Finset (X × Y)) := by simp [Fintype.card_prod]
      _ ≤ #(univ.biUnion fun i ↦ A i ×ˢ B i) := card_le_card huniv
      _ ≤ ∑ i : Fin r, #(A i ×ˢ B i) := card_biUnion_le
      _ = ∑ i : Fin r, #(A i) * #(B i) := by simp [card_product]
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := exists_max_image univ (fun i ↦ #(A i) * #(B i)) hne
  refine ⟨A i₀, B i₀, (hC.1 i₀).mono (fun x hx ↦ (mem_filter.mp hx).2)
    (fun y hy ↦ (mem_filter.mp hy).2), ?_⟩
  calc Fintype.card X * Fintype.card Y
      ≤ ∑ i : Fin r, #(A i) * #(B i) := hsum
    _ ≤ ∑ _i : Fin r, #(A i₀) * #(B i₀) := sum_le_sum fun i _ ↦ hi₀ i (mem_univ i)
    _ = r * (#(A i₀) * #(B i₀)) := by simp

end MonochromaticCover

section SignMatrixRows

/-- **Distinct rows of a `±1` sign matrix**: over any field `K`, `signMatrix K f` has at most
`2 ^ (signMatrix K f).rank` distinct rows. -/
theorem card_image_signMatrix_le_two_pow_rank {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Type*) [Field K] [DecidableEq (Y → K)] (f : X → Y → Bool) :
    #(univ.image (signMatrix K f)) ≤ 2 ^ (signMatrix K f).rank := by
  classical
  set M := signMatrix K f
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range M.col)
  have hbfin : b.Finite := (Set.finite_range _).subset hbsub
  let _ : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hbspan, finrank_span_set_eq_card hbli,
      Set.toFinset_card]
  choose c hc using fun v : b ↦ hbsub v.2
  have hdet : ∀ x x' : X, (∀ v : b, f x (c v) = f x' (c v)) → M x = M x' := by
    intro x x' h
    let φ : (X → K) →ₗ[K] K :=
      LinearMap.proj (R := K) (φ := fun _ : X ↦ K) x - LinearMap.proj x'
    have hb : b ⊆ LinearMap.ker φ := by
      intro w hw
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hw' : w = M.col (c ⟨w, hw⟩) := (hc ⟨w, hw⟩).symm
      rw [hw']
      simp [φ, M, h ⟨w, hw⟩]
    funext y
    have hy : M.col y ∈ LinearMap.ker φ :=
      Submodule.span_le.mpr hb (hbspan ▸ Submodule.subset_span (Set.mem_range_self y))
    rw [LinearMap.mem_ker] at hy
    simpa [φ, sub_eq_zero] using hy
  have hsurj : (univ.image M) ⊆
      (univ : Finset (b → Bool)).image
        (fun g : b → Bool ↦
          if h : ∃ x : X, ∀ v : b, f x (c v) = g v then M h.choose else fun _ ↦ 0) := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := mem_image.mp hr
    refine mem_image.mpr ⟨fun v ↦ f x (c v), mem_univ _, ?_⟩
    have hex : ∃ x' : X, ∀ v : b, f x' (c v) = f x (c v) := ⟨x, fun _ ↦ rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hdet hex.choose x hex.choose_spec
  calc #(univ.image M)
      ≤ #((univ : Finset (b → Bool)).image
          (fun g : b → Bool ↦
            if h : ∃ x : X, ∀ v : b, f x (c v) = g v then M h.choose else fun _ ↦ 0)) :=
        card_le_card hsurj
    _ ≤ #(univ : Finset (b → Bool)) := card_image_le
    _ = 2 ^ M.rank := by simp [hcard]

/-- Over any field `K` of characteristic not `2`, a Boolean function `f` has at most
`2 ^ (signMatrix K f).rank` distinct rows. -/
theorem card_rows_le_two_pow_rank_signMatrix {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Type*) [Field K] [NeZero (2 : K)] [DecidableEq (Y → Bool)] (f : X → Y → Bool) :
    #(univ.image f) ≤ 2 ^ (signMatrix K f).rank := by
  classical
  have hinj : Function.Injective (fun r : Y → Bool ↦ fun y ↦ if r y then (-1 : K) else 1) := by
    intro r₁ r₂ h
    funext y
    have hy := congrFun h y
    cases hr₁ : r₁ y <;> cases hr₂ : r₂ y
    · rfl
    · simp only [hr₁, hr₂, Bool.false_eq_true, ↓reduceIte] at hy
      exfalso
      apply two_ne_zero (α := K)
      linear_combination hy
    · simp only [hr₁, hr₂, Bool.false_eq_true, ↓reduceIte] at hy
      exfalso
      apply two_ne_zero (α := K)
      linear_combination -hy
    · rfl
  have himg : univ.image (signMatrix K f) =
      (univ.image f).image (fun r : Y → Bool ↦ fun y ↦ if r y then (-1 : K) else 1) := by
    rw [image_image]
    rfl
  rw [← card_image_of_injective (univ.image f) hinj, ← himg]
  exact card_image_signMatrix_le_two_pow_rank K f

/-- Over any field `K` of characteristic not `2`, a Boolean function `f` has at most
`2 ^ (signMatrix K f).rank` distinct columns. -/
theorem card_cols_le_two_pow_rank_signMatrix {X Y : Type*} [Finite X] [Fintype Y]
    (K : Type*) [Field K] [NeZero (2 : K)]
    [DecidableEq (X → Bool)] (f : X → Y → Bool) :
    #(univ.image fun y : Y ↦ fun x : X ↦ f x y) ≤ 2 ^ (signMatrix K f).rank := by
  let := Fintype.ofFinite X
  have htr : signMatrix K (fun y x ↦ f x y) = (signMatrix K f).transpose := rfl
  simpa only [htr, Matrix.rank_transpose] using
    card_rows_le_two_pow_rank_signMatrix K (fun y x ↦ f x y)

end SignMatrixRows

end PaperLib.Communication
