/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.SetTheory.Cardinal.CardinalInvariants.Basic
public import PaperLib.SetTheory.Ultrafilter.EllisIdempotentHindman

import PaperLib.Order.Filter.SelectiveFamily

/-!
# Ramsey Ultrafilters, Kunen–Booth Equivalences, Katětov Rigidity, and Covering Constructions

This module develops Ramsey ultrafilters on $\mathbb{N}$
(`PaperLib.SetTheory.Ultrafilter.IsRamseyUltrafilter`) and Rudin–Keisler minimal free ultrafilters
(`PaperLib.SetTheory.Ultrafilter.IsRudinKeislerMinimal`) on top of the ultrafilter hierarchy of
free, $p$-point, $q$-point, selective, and rapid ultrafilters, together with Katětov rigidity,
additive idempotent obstructions, and existence under $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$
and the Continuum Hypothesis. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.SetTheory.Ultrafilter.IsRamseyUltrafilter`: free ultrafilters on $\mathbb{N}$
  admitting a monochromatic member for every $2$-coloring of $[\mathbb{N}]^2$.
* `PaperLib.SetTheory.Ultrafilter.IsRudinKeislerMinimal`: free ultrafilters on $\mathbb{N}$
  minimal among free ultrafilters in the Rudin–Keisler preorder.

## Main results

* `PaperLib.SetTheory.Ultrafilter.isRamseyUltrafilter_iff_pair`,
  `PaperLib.SetTheory.Ultrafilter.isRamseyUltrafilter_iff_of_rudinKeislerEquiv`,
  `PaperLib.SetTheory.Ultrafilter.IsRamseyUltrafilter.exists_monochromatic_kSubset`: ordered-pair
  characterization, Rudin–Keisler equivalence invariance, Rowbottom's arbitrary-exponent
  monochromatic extension, and principal and Fubini-product non-Ramsey witnesses.
* `PaperLib.SetTheory.Ultrafilter.kunenBooth_ultrafilter_tfae`,
  `PaperLib.SetTheory.Ultrafilter.isRamseyUltrafilter_iff_selective_pPointQPoint`,
  `PaperLib.SetTheory.Ultrafilter.selectiveUltrafilter_implies_rkMinimal_strict`,
  `PaperLib.SetTheory.Ultrafilter.isSelective_iff_no_isFree_rudinKeislerLt`: the Kunen–Booth
  four-way equivalence among Ramsey, selective, $p$-point $\wedge$ $q$-point, and free
  Rudin–Keisler minimal ultrafilters, and strict Rudin–Keisler minimality.
* `PaperLib.SetTheory.Ultrafilter.katetov_three_coloring_partition`,
  `PaperLib.SetTheory.Ultrafilter.rudinKeisler_noFixedPoint_nonIdentityMap`,
  `PaperLib.SetTheory.Ultrafilter.not_isQPoint_of_idempotent_add`,
  `PaperLib.SetTheory.Ultrafilter.not_isSelective_of_idempotent_add`,
  `PaperLib.SetTheory.Ultrafilter.exists_isFree_idempotent_add_not_isQPoint`: Katětov rigidity
  and hyperfilter witnesses, and failure of $q$-point, selective, and Ramsey properties for
  additive idempotent ultrafilters.
* `PaperLib.SetTheory.Ultrafilter.exists_isSelective_of_covMeager_eq_continuum`,
  `PaperLib.SetTheory.Ultrafilter.exists_ramseyUltrafilter_of_continuum_eq_aleph_one`: Baire-space
  existence of selective and Ramsey ultrafilters from $\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$
  and the Continuum Hypothesis.

## References

* M. Katětov, *A theorem on mappings* (1967), Commentationes Mathematicae Universitatis Carolinae
  8(3), 431--433.
* D. Booth, *Ultrafilters on a countable set* (1970), Annals of Mathematical Logic 2(1), 1--24,
  Section 4.
* F. Rowbottom, *Some strong axioms of infinity incompatible with the axiom of constructibility*
  (1971), Annals of Mathematical Logic 3(1), 1--44.
* N. Hindman, *Finite sums from sequences within cells of a partition of N* (1974), Journal of
  Combinatorial Theory, Series A 17, 1--11, MR349574.
* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters* (1974), Grundlehren der
  mathematischen Wissenschaften 211, Springer-Verlag, Berlin, Chapter 9, ISBN 3-540-06604-7.
* T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line* (1995), A K Peters,
  Wellesley, MA, Chapter 4, ISBN 1-56881-044-X.
* T. Jech, *Set Theory* (2003), 3rd Millennium ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, Chapters 7 & 9, ISBN 3-540-44085-2.
* N. Hindman and D. Strauss, *Algebra in the Stone-Čech Compactification: Theory and Applications*
  (2012), 2nd ed., Walter de Gruyter, Berlin.

## Tags

ultrafilter, Ramsey ultrafilter, selective ultrafilter, Rudin-Keisler order, Kunen-Booth theorem,
Katetov rigidity, additive idempotent, Baire category, continuum hypothesis
-/

public section

open Ultrafilter Filter Set Cardinal Function
open scoped Cardinal

namespace PaperLib.SetTheory.Ultrafilter

/-! ### Section 1: Ramsey Ultrafilters and Higher-Exponent Extension -/

/-- An ultrafilter $U$ on $\mathbb{N}$ is a *Ramsey ultrafilter* if $U$ is free and every
$2$-coloring of $2$-element subsets of $\mathbb{N}$ admits a monochromatic set $H \in U$. -/
@[expose] def IsRamseyUltrafilter (U : Ultrafilter ℕ) : Prop :=
  U.IsFree ∧
    ∀ c : {s : Finset ℕ // s.card = 2} → Fin 2,
      ∃ H ∈ U, ∃ col : Fin 2, ∀ s : {s : Finset ℕ // s.card = 2}, (s.1 : Set ℕ) ⊆ H → c s = col

/-- Definitional unfolding of `IsRamseyUltrafilter`. -/
lemma isRamseyUltrafilter_def (U : Ultrafilter ℕ) :
    IsRamseyUltrafilter U =
      (U.IsFree ∧
        ∀ c : {s : Finset ℕ // s.card = 2} → Fin 2,
          ∃ H ∈ U, ∃ col : Fin 2,
            ∀ s : {s : Finset ℕ // s.card = 2}, (s.1 : Set ℕ) ⊆ H → c s = col) :=
  rfl

/-- Logical equivalence unfolding `IsRamseyUltrafilter`. -/
lemma isRamseyUltrafilter_iff {U : Ultrafilter ℕ} :
    IsRamseyUltrafilter U ↔
      U.IsFree ∧
        ∀ c : {s : Finset ℕ // s.card = 2} → Fin 2,
          ∃ H ∈ U, ∃ col : Fin 2,
            ∀ s : {s : Finset ℕ // s.card = 2}, (s.1 : Set ℕ) ⊆ H → c s = col :=
  Iff.rfl

/-- Every Ramsey ultrafilter on $\mathbb{N}$ is free (`Ultrafilter.IsFree`). -/
theorem IsRamseyUltrafilter.isFree {U : Ultrafilter ℕ} (hU : IsRamseyUltrafilter U) : U.IsFree :=
  hU.1

/-- Every Ramsey ultrafilter on $\mathbb{N}$ refines `Filter.cofinite`. -/
theorem IsRamseyUltrafilter.le_cofinite {U : Ultrafilter ℕ} (hU : IsRamseyUltrafilter U) :
    (U : Filter ℕ) ≤ Filter.cofinite :=
  (isFree_iff U).mp hU.1

private lemma pair_coe_subset {x y : ℕ} {H : Set ℕ} (hx : x ∈ H) (hy : y ∈ H) :
    (({x, y} : Finset ℕ) : Set ℕ) ⊆ H := by
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma pair_min'_eq_left {x y : ℕ} (hxy : x < y) :
    ({x, y} : Finset ℕ).min' (Finset.insert_nonempty x {y}) = x := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_insert_self x {y})
  · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega

private lemma pair_max'_eq_right {x y : ℕ} (hxy : x < y) :
    ({x, y} : Finset ℕ).max' (Finset.insert_nonempty x {y}) = y := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun z hz ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))

/-- Ordered-pair characterization of `IsRamseyUltrafilter`. -/
theorem isRamseyUltrafilter_iff_pair {U : Ultrafilter ℕ} :
    IsRamseyUltrafilter U ↔
      U.IsFree ∧
        ∀ c : ℕ → ℕ → Fin 2,
          ∃ H ∈ U, ∃ col : Fin 2, ∀ x ∈ H, ∀ y ∈ H, x < y → c x y = col := by
  classical
  rw [isRamseyUltrafilter_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · let c' : {s : Finset ℕ // s.card = 2} → Fin 2 := fun s ↦
      if hne : s.1.Nonempty then c (s.1.min' hne) (s.1.max' hne) else 0
    obtain ⟨H, hHU, col, hcol⟩ := h c'
    refine ⟨H, hHU, col, fun x hx y hy hxy ↦ ?_⟩
    have heq := hcol ⟨{x, y}, Finset.card_pair hxy.ne⟩ (pair_coe_subset hx hy)
    have hne : ({x, y} : Finset ℕ).Nonempty := Finset.insert_nonempty x {y}
    simpa only [c', dite_eq_left hne, pair_min'_eq_left hxy, pair_max'_eq_right hxy] using heq
  · let c' : ℕ → ℕ → Fin 2 := fun x y ↦
      if hne : x ≠ y then c ⟨{x, y}, Finset.card_pair hne⟩ else 0
    obtain ⟨H, hHU, col, hcol⟩ := h c'
    refine ⟨H, hHU, col, fun s hs ↦ ?_⟩
    rcases Finset.card_eq_two.mp s.2 with ⟨a, b, hab, hs_eq⟩
    have haH : a ∈ H := hs (by simp [hs_eq])
    have hbH : b ∈ H := hs (by simp [hs_eq])
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have h1 := hcol a haH b hbH hlt
      simp only [c', dite_eq_left hlt.ne] at h1
      rw [← h1]
      exact congrArg c (Subtype.ext hs_eq)
    · have h1 := hcol b hbH a haH hlt
      simp only [c', dite_eq_left hlt.ne] at h1
      rw [← h1]
      exact congrArg c (Subtype.ext (by rw [hs_eq, Finset.pair_comm]))

/-- Rudin–Keisler equivalence upward/downward transfer for `IsRamseyUltrafilter`. -/
theorem IsRamseyUltrafilter.of_rudinKeislerEquiv {U V : Ultrafilter ℕ}
    (hUV : U.RudinKeislerEquiv V) (hV : IsRamseyUltrafilter V) :
    IsRamseyUltrafilter U := by
  classical
  rcases rudinKeislerEquiv_iff.mp hUV with ⟨f, Y, hYV, hinj, hmap⟩
  refine ⟨(isFree_iff U).mpr (hUV.rudinKeislerLe_symm.le_cofinite hV.le_cofinite), fun c ↦ ?_⟩
  let c' : {t : Finset ℕ // t.card = 2} → Fin 2 := fun t ↦
    if h : (t.1.image f).card = 2 then c ⟨t.1.image f, h⟩ else 0
  obtain ⟨H₀, hH₀V, col, hcol⟩ := hV.2 c'
  let H₁ := H₀ ∩ Y
  have hH₁V : H₁ ∈ V := Filter.inter_mem hH₀V hYV
  have hHU : f '' H₁ ∈ U := by
    rw [← hmap, Ultrafilter.mem_map]
    exact Filter.mem_of_superset hH₁V (Set.subset_preimage_image f H₁)
  refine ⟨f '' H₁, hHU, col, fun s hs ↦ ?_⟩
  rcases Finset.card_eq_two.mp s.2 with ⟨a, b, hab, hs_eq⟩
  have ha_mem : a ∈ f '' H₁ := hs (by simp [hs_eq])
  have hb_mem : b ∈ f '' H₁ := hs (by simp [hs_eq])
  obtain ⟨x, hxH₁, hfx⟩ := ha_mem
  obtain ⟨y, hyH₁, hfy⟩ := hb_mem
  have hxy : x ≠ y := fun hEq ↦ hab (hfx.symm.trans ((congrArg f hEq).trans hfy))
  have himg : ({x, y} : Finset ℕ).image f = s.1 := by
    rw [hs_eq, Finset.image_insert, Finset.image_singleton, hfx, hfy]
  have himg_card : (({x, y} : Finset ℕ).image f).card = 2 := by rw [himg]; exact s.2
  have hres := hcol ⟨{x, y}, Finset.card_pair hxy⟩ (pair_coe_subset hxH₁.1 hyH₁.1)
  simp only [c', dite_eq_left himg_card] at hres
  rw [← hres]
  exact congrArg c (Subtype.ext himg.symm)

/-- Invariance of `IsRamseyUltrafilter` under `Ultrafilter.RudinKeislerEquiv`. -/
theorem isRamseyUltrafilter_iff_of_rudinKeislerEquiv {U V : Ultrafilter ℕ}
    (hUV : U.RudinKeislerEquiv V) :
    IsRamseyUltrafilter U ↔ IsRamseyUltrafilter V :=
  ⟨fun hU ↦ hU.of_rudinKeislerEquiv hUV.symm, fun hV ↦ hV.of_rudinKeislerEquiv hUV⟩

/-- Every Ramsey ultrafilter on $\mathbb{N}$ is selective (`Ultrafilter.IsSelective`). -/
theorem IsRamseyUltrafilter.isSelective {U : Ultrafilter ℕ} (hU : IsRamseyUltrafilter U) :
    U.IsSelective := by
  classical
  refine ⟨hU.le_cofinite, fun g ↦ ?_⟩
  let c : {s : Finset ℕ // s.card = 2} → Fin 2 := fun s ↦
    if (s.1.image g).card = 1 then 0 else 1
  obtain ⟨H, hHU, col, hcol⟩ := hU.2 c
  fin_cases col
  · left
    obtain ⟨x₀, hx₀H⟩ := Filter.nonempty_of_mem hHU
    refine Filter.isBoundedMod_iff.mpr ⟨g x₀, Filter.mem_of_superset hHU fun y hyH ↦ ?_⟩
    by_cases hyx : y = x₀
    · exact le_of_eq (congrArg g hyx)
    · have hc0 := hcol ⟨{x₀, y}, Finset.card_pair (Ne.symm hyx)⟩ (pair_coe_subset hx₀H hyH)
      have hcard1 : (({x₀, y} : Finset ℕ).image g).card = 1 := by
        by_contra hne
        simp only [c, ite_eq_right hne] at hc0
        exact absurd hc0 (by decide)
      rw [Finset.image_insert, Finset.image_singleton] at hcard1
      have hmem : g y ∈ ({g x₀} : Finset ℕ) := by
        by_contra hnotin
        have h2 : (insert (g x₀) {g y} : Finset ℕ).card = 2 :=
          Finset.card_pair (fun hEq ↦ hnotin (by simp [hEq]))
        omega
      rw [Finset.mem_singleton] at hmem
      exact le_of_eq hmem
  · right
    refine Filter.isInjMod_iff.mpr ⟨H, hHU, fun x hxH y hyH hgx ↦ ?_⟩
    by_contra hxy
    have hc1 := hcol ⟨{x, y}, Finset.card_pair hxy⟩ (pair_coe_subset hxH hyH)
    have hcard1 : (({x, y} : Finset ℕ).image g).card = 1 := by simp [hgx]
    simp only [c, ite_eq_left hcard1] at hc1
    exact absurd hc1 (by decide)

private lemma isPartition_Ico_nat {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : 0 < f 0) :
    Pairwise (Disjoint on fun m : ℕ ↦ Set.Ico (if m = 0 then 0 else f (m - 1)) (f m)) ∧
      (⋃ m : ℕ, Set.Ico (if m = 0 then 0 else f (m - 1)) (f m)) = Set.univ := by
  let lo : ℕ → ℕ := fun m ↦ if m = 0 then 0 else f (m - 1)
  have hgt_id : ∀ m : ℕ, m < f m := fun m ↦ by
    induction m with
    | zero => exact hf0
    | succ k ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (hf (Nat.lt_succ_self k))
  have hlt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ →
      Disjoint (Set.Ico (lo m₁) (f m₁)) (Set.Ico (lo m₂) (f m₂)) :=
    fun {m₁ m₂} h₁₂ ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
      have hle : f m₁ ≤ f d := hf.monotone (by omega : m₁ ≤ d)
      have hx_lt : x < f m₁ := hx₁.2
      have hx_ge : f d ≤ x := hx₂.1
      omega
  refine ⟨fun m₁ m₂ hne ↦ (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_⟩
  have hex : ∃ m : ℕ, x < f m := ⟨x, hgt_id x⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases hm0 : Nat.find hex = 0
  · simp [hm0]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    simpa [lo, hd] using Nat.le_of_not_lt (Nat.find_min hex (by omega))

private lemma exists_diagonal_mem_of_isSelective {U : Ultrafilter ℕ} (hU : U.IsSelective)
    {M : Set ℕ} (hMU : M ∈ U) {A : ℕ → Set ℕ} (hAU : ∀ x : ℕ, A x ∈ U) :
    ∃ H ∈ U, H ⊆ M ∧ ∀ x ∈ H, ∀ y ∈ H, x < y → y ∈ A x := by
  classical
  -- Step 1: Extract a pseudointersection `X₁ ⊆ M` and a rapidly growing interval partition `Q`.
  obtain ⟨X₀, hX₀U, hX₀fin⟩ := (isPPoint_iff_pseudointersection.mp hU.isPPoint).2 A hAU
  let X₁ : Set ℕ := X₀ ∩ M
  have hX₁U : X₁ ∈ U := Filter.inter_mem hX₀U hMU
  have hX₁fin : ∀ j : ℕ, (X₁ \ A j).Finite :=
    fun j ↦ (hX₀fin j).subset (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
  let E : ℕ → Set ℕ := fun b ↦ ⋃ j ∈ Finset.range b, (X₁ \ A j)
  have hEfin : ∀ b : ℕ, (E b).Finite :=
    fun b ↦ (Finset.range b).finite_toSet.biUnion fun j _ ↦ hX₁fin j
  let f : ℕ → ℕ := fun m ↦
    Nat.rec 1 (fun _ prev ↦ max (prev + 1) ((hEfin prev).toFinset.sup id + 1)) m
  have hf0 : 0 < f 0 := Nat.zero_lt_one
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (f k)) (le_max_left _ _)
  have hf_mem_A : ∀ {k x y : ℕ}, x < f k → y ∈ X₁ → f (k + 1) ≤ y → y ∈ A x :=
    fun {k x y} hxk hyX₁ hyf ↦ by
      by_contra hnotA
      have hyE : y ∈ E (f k) := Set.mem_biUnion (Finset.mem_range.mpr hxk) ⟨hyX₁, hnotA⟩
      have hle : y ≤ (hEfin (f k)).toFinset.sup id :=
        Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hEfin (f k))).mpr hyE)
      have hbound : (hEfin (f k)).toFinset.sup id + 1 ≤ f (k + 1) := le_max_right _ _
      omega
  -- Step 2: Apply selectivity to `Q` and split `Y = Y₀ ∩ X₁` by block parity.
  let Q : ℕ → Set ℕ := fun m ↦ Set.Ico (if m = 0 then 0 else f (m - 1)) (f m)
  obtain ⟨hQdisj, hQcov⟩ := isPartition_Ico_nat hf_strict hf0
  have hQnotMem : ∀ m : ℕ, Q m ∉ U := fun m ↦
    (isFree_iff_notMem_of_finite U).mp hU.isFree (Q m) (Set.finite_Ico _ _)
  obtain ⟨Y₀, hY₀U, hY₀sub⟩ :=
    ((isSelective_iff_partition.mp hU).2 Q hQdisj hQcov).resolve_left fun ⟨m, hm⟩ ↦
      hQnotMem m hm
  let Y : Set ℕ := Y₀ ∩ X₁
  have hYU : Y ∈ U := Filter.inter_mem hY₀U hX₁U
  let H₀ : Set ℕ := {y ∈ Y | ∃ m : ℕ, Even m ∧ y ∈ Q m}
  let H₁ : Set ℕ := {y ∈ Y | ∃ m : ℕ, Odd m ∧ y ∈ Q m}
  have hunion : Y ⊆ H₀ ∪ H₁ := fun y hyY ↦ by
    obtain ⟨m, hym⟩ := Set.mem_iUnion.mp (hQcov ▸ Set.mem_univ y)
    rcases Nat.even_or_odd m with hm | hm
    · exact Or.inl ⟨hyY, m, hm, hym⟩
    · exact Or.inr ⟨hyY, m, hm, hym⟩
  have hmem_union : H₀ ∪ H₁ ∈ U := Filter.mem_of_superset hYU hunion
  -- Step 3: Verify diagonal membership on whichever parity half lies in `U`.
  have hkey : ∀ {H : Set ℕ} {P : ℕ → Prop},
      (∀ y ∈ H, y ∈ Y ∧ ∃ m : ℕ, P m ∧ y ∈ Q m) →
      (∀ m₁ m₂ : ℕ, P m₁ → P m₂ → m₁ < m₂ → m₁ + 2 ≤ m₂) →
      H ⊆ M ∧ ∀ x ∈ H, ∀ y ∈ H, x < y → y ∈ A x := fun {H P} hH hpar ↦ by
    refine ⟨fun y hy ↦ (hH y hy).1.2.2, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨hxY, m₁, hPm₁, hxQ⟩ := hH x hx
    obtain ⟨hyY, m₂, hPm₂, hyQ⟩ := hH y hy
    have hm_lt : m₁ < m₂ := by
      by_contra! hm_le
      rcases lt_or_eq_of_le hm_le with hm₂₁ | hm_eq
      · have hm₁0 : m₁ ≠ 0 := by omega
        have hle_f : f m₂ ≤ f (m₁ - 1) := hf_strict.monotone (by omega : m₂ ≤ m₁ - 1)
        have hy_lt : y < f m₂ := hyQ.2
        have hx_ge : f (m₁ - 1) ≤ x := by
          simp only [Q, hm₁0, ↓reduceIte] at hxQ
          exact hxQ.1
        omega
      · exact absurd (hY₀sub m₁ ⟨hxY.1, hxQ⟩ ⟨hyY.1, hm_eq ▸ hyQ⟩) hxy.ne
    have hm_step : m₁ + 2 ≤ m₂ := hpar m₁ m₂ hPm₁ hPm₂ hm_lt
    have hm₂0 : m₂ ≠ 0 := by omega
    have hxf : x < f m₁ := hxQ.2
    have hfy : f (m₁ + 1) ≤ y := by
      have h1 : f (m₁ + 1) ≤ f (m₂ - 1) := hf_strict.monotone (by omega : m₁ + 1 ≤ m₂ - 1)
      have h2 : f (m₂ - 1) ≤ y := by
        simp only [Q, hm₂0, ↓reduceIte] at hyQ
        exact hyQ.1
      exact h1.trans h2
    exact hf_mem_A hxf hyY.2 hfy
  rcases Ultrafilter.union_mem_iff.mp hmem_union with h0 | h1
  · obtain ⟨hsub, hdiag⟩ := hkey (H := H₀) (P := Even) (fun _ hy ↦ hy)
      fun m₁ m₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hlt ↦ by omega
    exact ⟨H₀, h0, hsub, hdiag⟩
  · obtain ⟨hsub, hdiag⟩ := hkey (H := H₁) (P := Odd) (fun _ hy ↦ hy)
      fun m₁ m₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hlt ↦ by omega
    exact ⟨H₁, h1, hsub, hdiag⟩

/-- Every selective ultrafilter on $\mathbb{N}$ is a Ramsey ultrafilter. -/
theorem isRamseyUltrafilter_of_isSelective {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    IsRamseyUltrafilter U := by
  classical
  rw [isRamseyUltrafilter_iff_pair]
  refine ⟨hU.isFree, fun c ↦ ?_⟩
  let S0 : ℕ → Set ℕ := fun x ↦ {y : ℕ | x < y ∧ c x y = 0}
  have hex : ∀ x : ℕ, ∃ A : Set ℕ, ∃ col : Fin 2, A ∈ U ∧
      ∀ y ∈ A, x < y → c x y = col := fun x ↦ by
    rcases U.mem_or_compl_mem (S0 x) with h0 | h1
    · exact ⟨S0 x, 0, h0, fun _ hy _ ↦ hy.2⟩
    · refine ⟨(S0 x)ᶜ ∩ Set.Ioi x, 1,
        Filter.inter_mem h1 (hU.isFree.le_atTop (Filter.Ioi_mem_atTop x)), fun y hy hxy ↦ ?_⟩
      have hne0 : c x y ≠ 0 := fun h0 ↦ hy.1 ⟨hxy, h0⟩
      have h0 : (c x y).val ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
      have hlt : (c x y).val < 2 := (c x y).isLt
      exact Fin.ext (by change (c x y).val = 1; omega)
  choose A col hAU hAcol using hex
  let M₀ : Set ℕ := {x : ℕ | col x = 0}
  let M₁ : Set ℕ := {x : ℕ | col x = 1}
  have hunion : M₀ ∪ M₁ = Set.univ := by
    ext x
    simp only [M₀, M₁, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hlt : (col x).val < 2 := (col x).isLt
    rcases (by omega : (col x).val = 0 ∨ (col x).val = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hM_mem : M₀ ∈ U ∨ M₁ ∈ U :=
    Ultrafilter.union_mem_iff.mp (hunion ▸ Filter.univ_mem)
  obtain ⟨col₀, hM⟩ : ∃ col₀ : Fin 2, {x : ℕ | col x = col₀} ∈ U :=
    hM_mem.elim (fun hM₀ ↦ ⟨0, hM₀⟩) (fun hM₁ ↦ ⟨1, hM₁⟩)
  obtain ⟨H, hHU, hHM, hdiag⟩ := exists_diagonal_mem_of_isSelective hU hM hAU
  refine ⟨H, hHU, col₀, fun x hx y hy hxy ↦ ?_⟩
  have hxcol : col x = col₀ := hHM hx
  exact hxcol ▸ hAcol x y (hdiag x hx y hy hxy) hxy

private lemma exists_monochromatic_kSubset_of_isSelective {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    ∀ (n k : ℕ) (_ : 0 < k) (c : {s : Finset ℕ // s.card = n} → Fin k),
      ∃ H ∈ U, ∃ col : Fin k,
        ∀ s : {s : Finset ℕ // s.card = n}, (s.1 : Set ℕ) ⊆ H → c s = col := by
  classical
  intro n
  induction n with
  | zero =>
    intro k hk c
    refine ⟨Set.univ, Filter.univ_mem, c ⟨∅, rfl⟩, fun s _ ↦ ?_⟩
    exact congrArg c (Subtype.ext (Finset.card_eq_zero.mp s.2))
  | succ n ih =>
    intro k hk c
    -- Step 1: Fix the minimum element `a`, stabilize the induction-step coloring on `A a ∈ U`.
    let c_at : ℕ → {t : Finset ℕ // t.card = n} → Fin k := fun a t ↦
      if h : a ∉ t.1 then c ⟨insert a t.1, by rw [Finset.card_insert_of_notMem h, t.2]⟩
      else ⟨0, hk⟩
    have hstep : ∀ a : ℕ, ∃ A ∈ U, ∃ col : Fin k,
        ∀ t : {t : Finset ℕ // t.card = n}, (t.1 : Set ℕ) ⊆ A → c_at a t = col :=
      fun a ↦ ih k hk (c_at a)
    choose A hAU col hAcol using hstep
    -- Step 2: Stabilize the color `col a = col₀` on `M ∈ U` and diagonalize via selectivity.
    have hfin_cov : (⋃ j ∈ (Finset.univ : Finset (Fin k)), {a : ℕ | col a = j}) ∈ U := by
      have hEq : (⋃ j ∈ (Finset.univ : Finset (Fin k)), {a : ℕ | col a = j}) = Set.univ := by
        ext a
        simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, exists_true_left,
          Set.mem_univ, iff_true]
        exact ⟨col a, rfl⟩
      exact hEq ▸ Filter.univ_mem
    obtain ⟨col₀, -, hM⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff (Finset.univ.finite_toSet)).mp hfin_cov
    obtain ⟨H, hHU, hHM, hdiag⟩ := exists_diagonal_mem_of_isSelective hU hM hAU
    -- Step 3: Any `(n+1)`-subset of `H` drops its minimum `a` into `A a`.
    refine ⟨H, hHU, col₀, fun s hsH ↦ ?_⟩
    have hs_ne : s.1.Nonempty := Finset.card_pos.mp (by omega : 0 < s.1.card)
    let a := s.1.min' hs_ne
    let t := s.1.erase a
    have ha_mem : a ∈ s.1 := Finset.min'_mem s.1 hs_ne
    have haH : a ∈ H := hsH ha_mem
    have ht_card : t.card = n := by rw [Finset.card_erase_of_mem ha_mem, s.2]; omega
    have ha_notMem : a ∉ t := Finset.notMem_erase a s.1
    have ht_sub : (t : Set ℕ) ⊆ A a := by
      intro y hy
      have hy_s : y ∈ s.1 := Finset.mem_of_mem_erase hy
      have hy_H : y ∈ H := hsH hy_s
      have hlt : a < y := lt_of_le_of_ne (Finset.min'_le s.1 y hy_s)
        (Finset.ne_of_mem_erase hy).symm
      exact hdiag a haH y hy_H hlt
    have heq_cat : c_at a ⟨t, ht_card⟩ = col a := hAcol a ⟨t, ht_card⟩ ht_sub
    simp only [c_at, dite_eq_left ha_notMem] at heq_cat
    have hins : insert a t = s.1 := Finset.insert_erase ha_mem
    have hcol_eq : col a = col₀ := hHM haH
    calc
      c s = c ⟨insert a t, by rw [Finset.card_insert_of_notMem ha_notMem, ht_card]⟩ :=
        congrArg c (Subtype.ext hins.symm)
      _ = col a := heq_cat
      _ = col₀ := hcol_eq

/-- **Rowbottom's $[ℕ]^n$-Ramsey Extension**: if $U$ is a Ramsey ultrafilter on $\mathbb{N}$, then
for every exponent $n \in \mathbb{N}$ and every positive number of colors $k > 0$, every coloring
$c : [\mathbb{N}]^n \to \mathrm{Fin}\;k$ admits a monochromatic set $H \in U$. -/
theorem IsRamseyUltrafilter.exists_monochromatic_kSubset {U : Ultrafilter ℕ}
    (hU : IsRamseyUltrafilter U) (n k : ℕ) (hk : 0 < k)
    (c : {s : Finset ℕ // s.card = n} → Fin k) :
    ∃ H ∈ U, ∃ col : Fin k,
      ∀ s : {s : Finset ℕ // s.card = n}, (s.1 : Set ℕ) ⊆ H → c s = col :=
  exists_monochromatic_kSubset_of_isSelective hU.isSelective n k hk c

/-- Negative principal witness: no principal ultrafilter `pure n` is Ramsey. -/
theorem not_isRamseyUltrafilter_pure (n : ℕ) : ¬ IsRamseyUltrafilter (pure n : Ultrafilter ℕ) :=
  fun h ↦ not_isFree_pure n h.isFree

/-- Negative Fubini-product witness: no ultrafilter Rudin–Keisler equivalent to a Fubini product
$U \cdot V$ of two free ultrafilters on $\mathbb{N}$ is Ramsey. -/
theorem not_isRamseyUltrafilter_of_equiv_fubiniProd {U V W : Ultrafilter ℕ}
    (hU : U.IsFree) (hV : V.IsFree) (hW : W.RudinKeislerEquiv (U.fubiniProd V)) :
    ¬ IsRamseyUltrafilter W :=
  fun hR ↦ not_isSelective_of_equiv_fubiniProd ((isFree_iff U).mp hU) ((isFree_iff V).mp hV)
    hW hR.isSelective

/-- Negative Fubini-product witness on $\mathbb{N}$ via `Nat.pairEquiv`. -/
theorem not_isRamseyUltrafilter_fubiniProd {U V : Ultrafilter ℕ} (hU : U.IsFree) (hV : V.IsFree) :
    ¬ IsRamseyUltrafilter (Ultrafilter.map Nat.pairEquiv (U.fubiniProd V)) :=
  not_isRamseyUltrafilter_of_equiv_fubiniProd hU hV (RudinKeislerEquiv.of_equiv Nat.pairEquiv _)

/-- Unconditional witness (under standard Lean axioms): there exists a free non-Ramsey ultrafilter
on $\mathbb{N}$. -/
theorem exists_isFree_not_isRamseyUltrafilter :
    ∃ U : Ultrafilter ℕ, U.IsFree ∧ ¬ IsRamseyUltrafilter U :=
  let ⟨U, hfree, hnotSel⟩ := exists_isFree_and_not_isSelective
  ⟨U, hfree, fun hR ↦ hnotSel hR.isSelective⟩

/-! ### Section 2: Kunen–Booth Four-Way Equivalence and Strict Rudin–Keisler Minimality -/

/-- A free ultrafilter $U$ on $\mathbb{N}$ is *Rudin–Keisler minimal* if every free ultrafilter
$V \le_{\mathrm{RK}} U$ is Rudin–Keisler equivalent to $U$. -/
@[expose] def IsRudinKeislerMinimal (U : Ultrafilter ℕ) : Prop :=
  U.IsFree ∧ ∀ V : Ultrafilter ℕ, V.IsFree → V.RudinKeislerLe U → V.RudinKeislerEquiv U

/-- Definitional unfolding of `IsRudinKeislerMinimal`. -/
lemma isRudinKeislerMinimal_def (U : Ultrafilter ℕ) :
    IsRudinKeislerMinimal U =
      (U.IsFree ∧ ∀ V : Ultrafilter ℕ, V.IsFree → V.RudinKeislerLe U → V.RudinKeislerEquiv U) :=
  rfl

/-- Logical equivalence unfolding `IsRudinKeislerMinimal`. -/
lemma isRudinKeislerMinimal_iff {U : Ultrafilter ℕ} :
    IsRudinKeislerMinimal U ↔
      U.IsFree ∧ ∀ V : Ultrafilter ℕ, V.IsFree → V.RudinKeislerLe U → V.RudinKeislerEquiv U :=
  Iff.rfl

/-- Every Rudin–Keisler minimal free ultrafilter on $\mathbb{N}$ is free. -/
theorem IsRudinKeislerMinimal.isFree {U : Ultrafilter ℕ} (hU : IsRudinKeislerMinimal U) :
    U.IsFree :=
  hU.1

/-- Principal negative witness: no principal ultrafilter `pure n` is Rudin–Keisler minimal. -/
theorem not_isRudinKeislerMinimal_pure (n : ℕ) :
    ¬ IsRudinKeislerMinimal (pure n : Ultrafilter ℕ) :=
  fun h ↦ not_isFree_pure n h.isFree

/-- Every selective ultrafilter on $\mathbb{N}$ is Rudin–Keisler minimal among free ultrafilters. -/
theorem isRudinKeislerMinimal_of_isSelective {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    IsRudinKeislerMinimal U :=
  ⟨hU.isFree, fun V hV hVU ↦ hU.rudinKeislerMinimal ((isFree_iff V).mp hV) hVU⟩

/-- Every Rudin–Keisler minimal free ultrafilter on $\mathbb{N}$ is selective. -/
theorem isSelective_of_isRudinKeislerMinimal {U : Ultrafilter ℕ} (hU : IsRudinKeislerMinimal U) :
    U.IsSelective := by
  refine ⟨(isFree_iff U).mp hU.isFree, fun g ↦ ?_⟩
  let V := Ultrafilter.map g U
  rcases V.le_cofinite_or_eq_pure with hVcof | ⟨c, hVpure⟩
  · right
    have hVfree : V.IsFree := (isFree_iff V).mpr hVcof
    exact (rudinKeislerEquiv_map_iff_isInjMod g U).mp (hU.2 V hVfree (rudinKeislerLe_map g U))
  · left
    have hmem : ({c} : Set ℕ) ∈ V := by rw [hVpure]; exact Ultrafilter.mem_pure.mpr rfl
    rw [Ultrafilter.mem_map] at hmem
    exact Filter.isBoundedMod_iff.mpr ⟨c, Filter.mem_of_superset hmem fun x hx ↦
      le_of_eq (Set.mem_singleton_iff.mp hx)⟩

/-- **Kunen–Booth Four-Way Equivalence**: for any ultrafilter $U$ on $\mathbb{N}$, the following
four properties are equivalent:
1. $U$ is a Ramsey ultrafilter (`IsRamseyUltrafilter U`);
2. $U$ is selective (`U.IsSelective`);
3. $U$ is both a $p$-point and a $q$-point (`U.IsPPoint ∧ U.IsQPoint`);
4. $U$ is free and Rudin–Keisler minimal among free ultrafilters (`IsRudinKeislerMinimal U`). -/
theorem kunenBooth_ultrafilter_tfae (U : Ultrafilter ℕ) :
    List.TFAE
      [IsRamseyUltrafilter U,
       U.IsSelective,
       U.IsPPoint ∧ U.IsQPoint,
       IsRudinKeislerMinimal U] := by
  tfae_have 1 → 2 := IsRamseyUltrafilter.isSelective
  tfae_have 2 → 1 := isRamseyUltrafilter_of_isSelective
  tfae_have 2 ↔ 3 := isSelective_iff_isPPoint_and_isQPoint
  tfae_have 2 → 4 := isRudinKeislerMinimal_of_isSelective
  tfae_have 4 → 2 := isSelective_of_isRudinKeislerMinimal
  tfae_finish

/-- Equivalence between Ramsey, selective, and $p$-point $\wedge$ $q$-point ultrafilters on
$\mathbb{N}$. -/
theorem isRamseyUltrafilter_iff_selective_pPointQPoint (U : Ultrafilter ℕ) :
    IsRamseyUltrafilter U ↔ U.IsSelective ∧ U.IsPPoint ∧ U.IsQPoint := by
  have h12 := (kunenBooth_ultrafilter_tfae U).out 1 2
  have h23 := (kunenBooth_ultrafilter_tfae U).out 2 3
  exact ⟨fun hR ↦ let hS := h12.mp hR; ⟨hS, h23.mp hS⟩, fun ⟨hS, _⟩ ↦ h12.mpr hS⟩

/-- Equivalence between Ramsey ultrafilters and $p$-point $\wedge$ $q$-point ultrafilters on
$\mathbb{N}$. -/
theorem isRamseyUltrafilter_iff_pPoint_and_qPoint (U : Ultrafilter ℕ) :
    IsRamseyUltrafilter U ↔ U.IsPPoint ∧ U.IsQPoint :=
  (kunenBooth_ultrafilter_tfae U).out 1 3

/-- Equivalence between Ramsey and selective ultrafilters on $\mathbb{N}$. -/
theorem isRamseyUltrafilter_iff_isSelective (U : Ultrafilter ℕ) :
    IsRamseyUltrafilter U ↔ U.IsSelective :=
  (kunenBooth_ultrafilter_tfae U).out 1 2

/-- Equivalence between Ramsey and Rudin–Keisler minimal free ultrafilters on $\mathbb{N}$. -/
theorem isRamseyUltrafilter_iff_isRudinKeislerMinimal (U : Ultrafilter ℕ) :
    IsRamseyUltrafilter U ↔ IsRudinKeislerMinimal U :=
  (kunenBooth_ultrafilter_tfae U).out 1 4

/-- **Strict Rudin–Keisler Minimality of Selective Ultrafilters**: if $U$ is selective on
$\mathbb{N}$, then every ultrafilter $V <_{\mathrm{RK}} U$ is principal (and never free). -/
theorem selectiveUltrafilter_implies_rkMinimal_strict {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    ∀ V : Ultrafilter ℕ, V.RudinKeislerLt U → (∃ a : ℕ, V = pure a) ∧ ¬ V.IsFree := by
  intro V hVU
  rcases V.le_cofinite_or_eq_pure with hVcof | ⟨a, rfl⟩
  · exfalso
    exact hVU.not_rudinKeislerEquiv (hU.rudinKeislerMinimal hVcof hVU.rudinKeislerLe)
  · exact ⟨⟨a, rfl⟩, not_isFree_pure a⟩

/-- Converse strict-minimality characterization for free ultrafilters: a free ultrafilter $U$ on
$\mathbb{N}$ is selective if and only if no free ultrafilter lies strictly below $U$ in the
Rudin–Keisler order. -/
theorem isSelective_iff_no_isFree_rudinKeislerLt {U : Ultrafilter ℕ} (hU : U.IsFree) :
    U.IsSelective ↔ ∀ V : Ultrafilter ℕ, V.IsFree → ¬ V.RudinKeislerLt U := by
  refine ⟨fun hSel V hV hlt ↦ (selectiveUltrafilter_implies_rkMinimal_strict hSel V hlt).2 hV,
    fun hno ↦ ?_⟩
  have h42 : IsRudinKeislerMinimal U ↔ U.IsSelective := (kunenBooth_ultrafilter_tfae U).out 4 2
  refine h42.mp ⟨hU, fun V hV hle ↦ ?_⟩
  by_contra hneq
  exact hno V hV (rudinKeislerLt_iff_le_and_not_equiv.mpr ⟨hle, fun heq ↦ hneq heq⟩)

/-- Characterization of selectivity for free ultrafilters via strict Rudin–Keisler predecessors
being principal. -/
theorem isSelective_iff_forall_rudinKeislerLt_pure {U : Ultrafilter ℕ} (hU : U.IsFree) :
    U.IsSelective ↔ ∀ V : Ultrafilter ℕ, V.RudinKeislerLt U → ∃ a : ℕ, V = pure a := by
  rw [isSelective_iff_no_isFree_rudinKeislerLt hU]
  refine ⟨fun h V hVU ↦ ?_, fun h V hV hVU ↦ ?_⟩
  · rcases V.le_cofinite_or_eq_pure with hVcof | hpure
    · exact absurd hVU (h V ((isFree_iff V).mpr hVcof))
    · exact hpure
  · obtain ⟨a, ha⟩ := h V hVU
    exact not_isFree_pure a (ha ▸ hV)

/-! ### Section 3: Katětov 3-Coloring Rigidity and Additive Idempotent Obstructions -/

/-- **Katětov's 3-Coloring Partition**: for every endomorphism $f : \alpha \to \alpha$, the
non-fixed locus $\{x \in \alpha \mid f(x) \neq x\}$ decomposes into three pairwise disjoint subsets
$A_0, A_1, A_2$ each disjoint from its preimage under $f$. -/
theorem katetov_three_coloring_partition {α : Type*} (f : α → α) :
    ∃ A₀ A₁ A₂ : Set α,
      A₀ ∪ A₁ ∪ A₂ = {x : α | f x ≠ x} ∧
      Disjoint A₀ A₁ ∧ Disjoint A₀ A₂ ∧ Disjoint A₁ A₂ ∧
      A₀ ∩ f ⁻¹' A₀ = ∅ ∧ A₁ ∩ f ⁻¹' A₁ = ∅ ∧ A₂ ∩ f ⁻¹' A₂ = ∅ :=
  Ultrafilter.exists_three_disjoint_preimage_cover f

/-- An ultrafilter pushforward `Ultrafilter.map f U` equals $U$ if and only if the fixed-point
locus $\{x \in \alpha \mid f(x) = x\}$ belongs to $U$. -/
theorem rudinKeisler_map_eq_self_iff_fixedPoints_mem {α : Type*} (f : α → α) (U : Ultrafilter α) :
    Ultrafilter.map f U = U ↔ {x : α | f x = x} ∈ U :=
  (fixedPoints_mem_iff_map_eq_self f U).symm

/-- **Katětov–Rudin–Keisler Rigidity**: for any type $\alpha$, any ultrafilter $U$ on $\alpha$, and
any map $f : \alpha \to \alpha$ that is fixed-point-free on some member $A \in U$, the pushforward
`Ultrafilter.map f U` is distinct from $U$. -/
theorem rudinKeisler_noFixedPoint_nonIdentityMap {α : Type*} (U : Ultrafilter α) (f : α → α)
    (hf : ∃ A ∈ U, ∀ x ∈ A, f x ≠ x) :
    Ultrafilter.map f U ≠ U := by
  intro hmap
  obtain ⟨A, hAU, hAne⟩ := hf
  have hfix : {x : α | f x = x} ∈ U := (fixedPoints_mem_iff_map_eq_self f U).mpr hmap
  obtain ⟨x, hxA, hxf⟩ := Filter.nonempty_of_mem (Filter.inter_mem hAU hfix)
  exact hAne x hxA hxf

/-- Equivalent formulation of `rudinKeisler_noFixedPoint_nonIdentityMap`: if the fixed-point set
of $f$ does not belong to $U$, then `Ultrafilter.map f U ≠ U`. -/
theorem rudinKeisler_map_ne_self_of_fixedPoints_notMem {α : Type*} (U : Ultrafilter α) (f : α → α)
    (hf : {x : α | f x = x} ∉ U) :
    Ultrafilter.map f U ≠ U :=
  fun hmap ↦ hf ((fixedPoints_mem_iff_map_eq_self f U).mpr hmap)

/-- Direct Katětov witness on `Filter.hyperfilter ℕ`: pushing forward along `Nat.succ` yields a
distinct ultrafilter even though it is Rudin–Keisler equivalent to `Filter.hyperfilter ℕ`. -/
theorem map_succ_hyperfilter_ne_self :
    Ultrafilter.map Nat.succ (Filter.hyperfilter ℕ) ≠ Filter.hyperfilter ℕ :=
  rudinKeisler_noFixedPoint_nonIdentityMap (Filter.hyperfilter ℕ) Nat.succ
    ⟨Set.univ, Filter.univ_mem, fun n _ ↦ Nat.succ_ne_self n⟩

/-- The `Nat.succ` pushforward of `Filter.hyperfilter ℕ` is Rudin–Keisler equivalent to
`Filter.hyperfilter ℕ`. -/
theorem rudinKeislerEquiv_map_succ_hyperfilter :
    (Ultrafilter.map Nat.succ (Filter.hyperfilter ℕ)).RudinKeislerEquiv (Filter.hyperfilter ℕ) :=
  (rudinKeislerEquiv_map_iff_isInjMod Nat.succ (Filter.hyperfilter ℕ)).mpr
    (Filter.isInjMod_of_injective _ Nat.succ_injective)

/-- Second Katětov witness on `Filter.hyperfilter ℕ`: `n ↦ 2 * n` has only the fixed point `0`,
which lies outside the free ultrafilter `Filter.hyperfilter ℕ`, so the pushforward is distinct from
`Filter.hyperfilter ℕ` yet Rudin–Keisler equivalent to it. -/
theorem map_two_mul_hyperfilter_ne_self :
    Ultrafilter.map (fun n : ℕ ↦ 2 * n) (Filter.hyperfilter ℕ) ≠ Filter.hyperfilter ℕ :=
  rudinKeisler_noFixedPoint_nonIdentityMap (Filter.hyperfilter ℕ) (fun n : ℕ ↦ 2 * n)
    ⟨({0} : Set ℕ)ᶜ, Filter.hyperfilter_le_cofinite (by simp), fun n hn ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
      omega⟩

/-- Sharpness witness for `rudinKeisler_noFixedPoint_nonIdentityMap`: modifying `id` at `0` fixes
`Filter.hyperfilter ℕ` under pushforward because `{0}ᶜ ∈ Filter.hyperfilter ℕ`. -/
theorem map_update_zero_hyperfilter_eq_self :
    Ultrafilter.map (fun n : ℕ ↦ if n = 0 then 1 else n) (Filter.hyperfilter ℕ) =
      Filter.hyperfilter ℕ := by
  refine (fixedPoints_mem_iff_map_eq_self _ (Filter.hyperfilter ℕ)).mp ?_
  have hcof : ({0} : Set ℕ)ᶜ ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
    Filter.hyperfilter_le_cofinite (Filter.mem_cofinite.mpr (by simp))
  refine Filter.mem_of_superset hcof fun n hn ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
  simp [hn]

private lemma isFiniteNatPartition_dyadic :
    Filter.IsFiniteNatPartition
      (fun k : ℕ ↦ if k = 0 then ({0} : Set ℕ) else Set.Ico (2 ^ (k - 1)) (2 ^ k)) := by
  let I : ℕ → Set ℕ := fun k ↦ if k = 0 then ({0} : Set ℕ) else Set.Ico (2 ^ (k - 1)) (2 ^ k)
  have hfin : ∀ k : ℕ, (I k).Finite := fun k ↦ by
    dsimp only [I]
    split_ifs
    · exact Set.finite_singleton 0
    · exact Set.finite_Ico _ _
  have hlt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → Disjoint (I k₁) (I k₂) := fun {k₁ k₂} h₁₂ ↦ by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hk₂0 : k₂ ≠ 0 := by omega
    simp only [I, ite_eq_right hk₂0] at hx₂
    have hpow_ge : 1 ≤ 2 ^ (k₂ - 1) := Nat.one_le_pow (k₂ - 1) 2 (by omega)
    by_cases hk₁0 : k₁ = 0
    · simp only [I, ite_eq_left hk₁0, Set.mem_singleton_iff] at hx₁
      have : 2 ^ (k₂ - 1) ≤ x := hx₂.1
      omega
    · simp only [I, ite_eq_right hk₁0] at hx₁
      have hpow_mono : 2 ^ k₁ ≤ 2 ^ (k₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hx_lt : x < 2 ^ k₁ := hx₁.2
      have hx_ge : 2 ^ (k₂ - 1) ≤ x := hx₂.1
      omega
  have hcov : (⋃ k : ℕ, I k) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [I, hx0]⟩
    · refine ⟨Nat.log 2 x + 1, ?_⟩
      simp only [I, ite_eq_right (Nat.succ_ne_zero (Nat.log 2 x)), Nat.add_sub_cancel]
      exact ⟨Nat.pow_log_le_self 2 hx0, Nat.lt_pow_succ_log_self (by omega : 1 < 2) x⟩
  exact Filter.isFiniteNatPartition_iff.mpr ⟨hfin,
    fun k₁ k₂ hne ↦ (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm, hcov⟩

/-- **Additive Idempotents Fail to Be $q$-Points**: no free additive idempotent ultrafilter on
$\mathbb{N}$ (`PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e = e`) is a
$q$-point. -/
theorem not_isQPoint_of_idempotent_add {e : Ultrafilter ℕ} (he_free : e.IsFree)
    (he_idem : PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e = e) :
    ¬ e.IsQPoint := by
  intro he_q
  -- Step 1: Apply the q-point selector property to the dyadic interval partition `I`.
  let I : ℕ → Set ℕ := fun k ↦ if k = 0 then ({0} : Set ℕ) else Set.Ico (2 ^ (k - 1)) (2 ^ k)
  obtain ⟨X, hXe, hcard⟩ :=
    (isQPoint_iff_forall_finite_partition_selector.mp he_q).2 I isFiniteNatPartition_dyadic
  have hsub_sing : ∀ k : ℕ, (X ∩ I k).Subsingleton := fun k a ha b hb ↦
    (Set.ncard_le_one_iff ((isFiniteNatPartition_dyadic.1 k).subset Set.inter_subset_right)).mp
      (hcard k) ha hb
  -- Step 2: Refine by block parity to obtain `Z ∈ e` avoiding `x + y ∈ Z` for `x < y`.
  let X' := X ∩ ({0} : Set ℕ)ᶜ
  have hX'_mem : X' ∈ e := Filter.inter_mem hXe (he_free (by simp))
  let Z₀ : Set ℕ := {x ∈ X' | ∃ k : ℕ, Even k ∧ x ∈ I k}
  let Z₁ : Set ℕ := {x ∈ X' | ∃ k : ℕ, Odd k ∧ x ∈ I k}
  have hunion : X' ⊆ Z₀ ∪ Z₁ := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (isFiniteNatPartition_dyadic.2.2 ▸ Set.mem_univ x)
    rcases Nat.even_or_odd k with hk | hk
    · exact Or.inl ⟨hx, k, hk, hxk⟩
    · exact Or.inr ⟨hx, k, hk, hxk⟩
  have hZ_exists : ∃ Z ∈ e, ∀ x ∈ Z, ∀ y ∈ Z, x < y → x + y ∉ Z := by
    have check : ∀ {Z : Set ℕ} {P : ℕ → Prop},
        (∀ x ∈ Z, x ∈ X' ∧ ∃ k : ℕ, P k ∧ x ∈ I k) →
        (∀ k₁ k₂ : ℕ, P k₁ → P k₂ → k₁ < k₂ → k₁ + 2 ≤ k₂) →
        ∀ x ∈ Z, ∀ y ∈ Z, x < y → x + y ∉ Z := fun {Z P} hZ hpar x hx y hy hxy hsum ↦ by
      obtain ⟨hxX', k₁, -, hxk₁⟩ := hZ x hx
      obtain ⟨hyX', k₂, hPk₂, hyk₂⟩ := hZ y hy
      obtain ⟨hsX', k₃, hPk₃, hsk₃⟩ := hZ (x + y) hsum
      have hxpos : 0 < x := by
        have hx0 : x ≠ 0 := fun h0 ↦ hxX'.2 (Set.mem_singleton_iff.mpr h0)
        omega
      have hk₂0 : k₂ ≠ 0 := fun h0 ↦ by
        simp only [I, ite_eq_left h0, Set.mem_singleton_iff] at hyk₂
        omega
      have hk₃0 : k₃ ≠ 0 := fun h0 ↦ by
        simp only [I, ite_eq_left h0, Set.mem_singleton_iff] at hsk₃
        omega
      simp only [I, ite_eq_right hk₂0] at hyk₂
      simp only [I, ite_eq_right hk₃0] at hsk₃
      have hk_lt : k₂ < k₃ := by
        by_contra! hk_le
        rcases lt_or_eq_of_le hk_le with hk₃₂ | hk_eq
        · have hpow : 2 ^ k₃ ≤ 2 ^ (k₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : x + y < 2 ^ k₃ := hsk₃.2
          have h2 : 2 ^ (k₂ - 1) ≤ y := hyk₂.1
          omega
        · have hy_mem : y ∈ X ∩ I k₂ :=
            ⟨hyX'.1, by simp only [I, ite_eq_right hk₂0]; exact hyk₂⟩
          have hs_mem : x + y ∈ X ∩ I k₂ :=
            ⟨hsX'.1, by rw [← hk_eq]; simp only [I, ite_eq_right hk₃0]; exact hsk₃⟩
          have hEq : y = x + y := hsub_sing k₂ hy_mem hs_mem
          omega
      have hk_step : k₂ + 2 ≤ k₃ := hpar k₂ k₃ hPk₂ hPk₃ hk_lt
      have hpow_le : 2 ^ (k₂ + 1) ≤ 2 ^ (k₃ - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hsum_ge : 2 ^ (k₃ - 1) ≤ x + y := hsk₃.1
      have hpow_succ : 2 ^ (k₂ + 1) = 2 ^ k₂ + 2 ^ k₂ := by rw [Nat.pow_succ]; omega
      have hy_lt : y < 2 ^ k₂ := hyk₂.2
      omega
    rcases Ultrafilter.union_mem_iff.mp (Filter.mem_of_superset hX'_mem hunion) with h0 | h1
    · exact ⟨Z₀, h0, check (P := Even) (fun _ h ↦ h) fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ hlt ↦ by omega⟩
    · exact ⟨Z₁, h1, check (P := Odd) (fun _ h ↦ h) fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ hlt ↦ by omega⟩
  -- Step 3: Contradict additive idempotence `e + e = e` together with freeness of `e`.
  obtain ⟨Z, hZe, hno_sum⟩ := hZ_exists
  have hZ_star : {x : ℕ | {y : ℕ | x + y ∈ Z} ∈ e} ∈ e := by
    have hmem : Z ∈ PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e :=
      he_idem.symm ▸ hZe
    exact (PaperLib.SetTheory.Ultrafilter.mem_ultrafilterRightSemigroupAdd_iff e e Z).mp hmem
  obtain ⟨x, hxZ, hxStar⟩ := Filter.nonempty_of_mem (Filter.inter_mem hZe hZ_star)
  have htail : Set.Ioi x ∈ e := he_free.le_atTop (Filter.Ioi_mem_atTop x)
  obtain ⟨y, ⟨hy_sum, hyZ⟩, hxy⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hxStar hZe) htail)
  exact hno_sum x hxZ y hyZ hxy hy_sum

/-- No free additive idempotent ultrafilter on $\mathbb{N}$ is selective. -/
theorem not_isSelective_of_idempotent_add {e : Ultrafilter ℕ} (he_free : e.IsFree)
    (he_idem : PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e = e) :
    ¬ e.IsSelective :=
  fun hSel ↦ not_isQPoint_of_idempotent_add he_free he_idem hSel.isQPoint

/-- No free additive idempotent ultrafilter on $\mathbb{N}$ is Ramsey. -/
theorem not_isRamseyUltrafilter_of_idempotent_add {e : Ultrafilter ℕ} (he_free : e.IsFree)
    (he_idem : PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e = e) :
    ¬ IsRamseyUltrafilter e :=
  fun hR ↦ not_isSelective_of_idempotent_add he_free he_idem hR.isSelective

private lemma isFree_map_pnat_of_idempotent_add {e : Ultrafilter ℕ+}
    (he_idem : PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e = e) :
    (e.map PNat.val).IsFree := by
  have he_cof := PaperLib.SetTheory.Ultrafilter.idempotent_pnat_le_cofinite e he_idem
  refine (isFree_iff _).mpr fun s hs ↦ ?_
  rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
  exact he_cof (Filter.mem_cofinite.mpr ((Filter.mem_cofinite.mp hs).preimage
    PNat.coe_injective.injOn))

private lemma idempotent_add_map_pnat {e : Ultrafilter ℕ+}
    (he_idem : PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e = e) :
    PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd
      (e.map PNat.val) (e.map PNat.val) = e.map PNat.val := by
  rw [← PaperLib.SetTheory.Ultrafilter.map_ultrafilterRightSemigroupAdd PNat.val
    (fun x y ↦ PNat.add_coe x y) e e, he_idem]

/-- Pushforward of any additive idempotent ultrafilter on $\mathbb{N}^+$ to $\mathbb{N}$ is free
and fails to be a $q$-point, selective, or Ramsey. -/
theorem not_isQPoint_map_pnat_of_idempotent_add {e : Ultrafilter ℕ+}
    (he_idem : PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e = e) :
    ¬ (e.map PNat.val).IsQPoint ∧
      ¬ (e.map PNat.val).IsSelective ∧
      ¬ IsRamseyUltrafilter (e.map PNat.val) :=
  let hmap_free := isFree_map_pnat_of_idempotent_add he_idem
  let hmap_idem := idempotent_add_map_pnat he_idem
  ⟨not_isQPoint_of_idempotent_add hmap_free hmap_idem,
    not_isSelective_of_idempotent_add hmap_free hmap_idem,
    not_isRamseyUltrafilter_of_idempotent_add hmap_free hmap_idem⟩

/-- Unconditional witness (under standard Lean axioms) from `EllisIdempotentHindman`: there exists
a free additive idempotent ultrafilter on $\mathbb{N}$, and it is neither a $q$-point, nor
selective, nor Ramsey. -/
theorem exists_isFree_idempotent_add_not_isQPoint :
    ∃ e : Ultrafilter ℕ,
      e.IsFree ∧
      PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd e e = e ∧
      ¬ e.IsQPoint ∧
      ¬ e.IsSelective ∧
      ¬ IsRamseyUltrafilter e := by
  obtain ⟨e₀, he₀⟩ :=
    PaperLib.SetTheory.Ultrafilter.exists_ultrafilterRightSemigroupAdd_idempotent (S := ℕ+)
  exact ⟨e₀.map PNat.val, isFree_map_pnat_of_idempotent_add he₀, idempotent_add_map_pnat he₀,
    not_isQPoint_map_pnat_of_idempotent_add he₀⟩

/-! ### Section 4: Selective and Ramsey Ultrafilters under `cov(meager) = 𝔠` and `CH` -/

private lemma exists_stage_extension_of_covMeager_eq_continuum
    (hcov : PaperLib.Cardinal.Baire.covMeager = 𝔠)
    {ι : Type} (hι : #ι < 𝔠) (Fam : ι → Set ℕ)
    (hSFIP : ∀ s : Finset ι, (⋂ a ∈ s, Fam a).Infinite) (g : ℕ → ℕ) :
    ∃ X : Set ℕ,
      (∀ s : Finset ι, (X ∩ ⋂ a ∈ s, Fam a).Infinite) ∧
      ((∃ c : ℕ, ∀ y ∈ X, g y = c) ∨ Set.InjOn g X) := by
  classical
  -- Step 1: Take a constant fiber `g ⁻¹' {c}` if it preserves the strong FIP.
  by_cases hconst : ∃ c : ℕ, ∀ s : Finset ι, (g ⁻¹' {c} ∩ ⋂ a ∈ s, Fam a).Infinite
  · rcases hconst with ⟨c, hc⟩
    exact ⟨g ⁻¹' {c}, hc, Or.inl ⟨c, fun _ hy ↦ hy⟩⟩
  · -- Step 2: Otherwise every finite intersection has infinite `g`-image; parametrize selectors.
    have hg_inf : ∀ s : Finset ι, (g '' (⋂ a ∈ s, Fam a)).Infinite := by
      intro s hfin'
      have hbad : ∀ c : ℕ, ∃ sc : Finset ι, (g ⁻¹' {c} ∩ ⋂ a ∈ sc, Fam a).Finite := fun c ↦ by
        push Not at hconst
        exact hconst c
      choose sc hsc using hbad
      let s' : Finset ι := s ∪ hfin'.toFinset.biUnion sc
      have hsub : ⋂ a ∈ s', Fam a ⊆ ⋂ a ∈ s, Fam a :=
        Set.biInter_subset_biInter_left Finset.subset_union_left
      have hsub_c : ∀ c ∈ g '' (⋂ a ∈ s, Fam a),
          ⋂ a ∈ s', Fam a ⊆ ⋂ a ∈ sc c, Fam a := fun c hc ↦
        Set.biInter_subset_biInter_left
          (Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem sc
            (hfin'.mem_toFinset.mpr hc)))
      have hcov_s' : ⋂ a ∈ s', Fam a ⊆
          ⋃ c ∈ g '' (⋂ a ∈ s, Fam a), (g ⁻¹' {c} ∩ ⋂ a ∈ sc c, Fam a) := fun x hx ↦
        Set.mem_biUnion ⟨x, hsub hx, rfl⟩ ⟨rfl, hsub_c (g x) ⟨x, hsub hx, rfl⟩ hx⟩
      have hfin_s' : (⋂ a ∈ s', Fam a).Finite :=
        (hfin'.biUnion fun c _ ↦ hsc c).subset hcov_s'
      exact hSFIP s' hfin_s'
    have hπ_ex : ∀ c : ℕ, ∃ π : ℕ → ℕ,
        (c ∈ Set.range g → Set.range π = g ⁻¹' {c}) := fun c ↦ by
      by_cases hc : c ∈ Set.range g
      · obtain ⟨x, rfl⟩ := hc
        have hne : (g ⁻¹' {g x}).Nonempty := ⟨x, rfl⟩
        obtain ⟨π, hπ⟩ := (Set.to_countable (g ⁻¹' {g x})).exists_eq_range hne
        exact ⟨π, fun _ ↦ hπ.symm⟩
      · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hc⟩
    choose π hπ using hπ_ex
    let Xh : (ℕ → ℕ) → Set ℕ := fun h ↦ {n : ℕ | ∃ c ∈ Set.range g, π c (h c) = n}
    have hXh_inj : ∀ h : ℕ → ℕ, Set.InjOn g (Xh h) := by
      intro h x₁ ⟨c₁, hc₁, hx₁⟩ x₂ ⟨c₂, hc₂, hx₂⟩ hgx
      have hg₁ : g x₁ = c₁ := by
        have hx_mem : x₁ ∈ Set.range (π c₁) := ⟨h c₁, hx₁⟩
        rw [hπ c₁ hc₁] at hx_mem
        exact hx_mem
      have hg₂ : g x₂ = c₂ := by
        have hx_mem : x₂ ∈ Set.range (π c₂) := ⟨h c₂, hx₂⟩
        rw [hπ c₂ hc₂] at hx_mem
        exact hx_mem
      have hc_eq : c₁ = c₂ := hg₁.symm.trans (hgx.trans hg₂)
      subst hc_eq
      exact hx₁.symm.trans hx₂
    -- Step 3: Form open dense Baire-space sets enforcing unbounded intersections `Xh h ∩ ⋂ Fam`.
    let Uopen : Finset ι × ℕ → Set (ℕ → ℕ) := fun ⟨s, k⟩ ↦
      {h : ℕ → ℕ | ∃ n ∈ Xh h ∩ ⋂ a ∈ s, Fam a, k ≤ n}
    have hUopen : ∀ p : Finset ι × ℕ, IsOpen (Uopen p) := fun ⟨s, k⟩ ↦ by
      have hEq : Uopen ⟨s, k⟩ =
          ⋃ c ∈ Set.range g,
            (fun h : ℕ → ℕ ↦ h c) ⁻¹' {m : ℕ | π c m ∈ ⋂ a ∈ s, Fam a ∧ k ≤ π c m} := by
        ext h
        simp only [Uopen, Xh, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
          Set.mem_preimage]
        refine ⟨?_, ?_⟩
        · rintro ⟨n, ⟨⟨c, hc, rfl⟩, hnB⟩, hkn⟩
          exact ⟨c, hc, hnB, hkn⟩
        · rintro ⟨c, hc, hB, hkn⟩
          exact ⟨π c (h c), ⟨⟨c, hc, rfl⟩, hB⟩, hkn⟩
      rw [hEq]
      refine isOpen_biUnion fun c _ ↦ ?_
      exact (isOpen_discrete _).preimage (continuous_apply c)
    have hUdense : ∀ p : Finset ι × ℕ, Dense (Uopen p) := fun ⟨s, k⟩ ↦ by
      rw [dense_iff_inter_open]
      intro V hVo ⟨h₀, hh₀⟩
      obtain ⟨N, hcyl⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hVo hh₀
      have hB_inf : (g '' ((⋂ a ∈ s, Fam a) ∩ Set.Ici k)).Infinite := by
        intro hfin
        have hfin_lt : (g '' ((⋂ a ∈ s, Fam a) ∩ Set.Iio k)).Finite :=
          ((Set.finite_lt_nat k).subset Set.inter_subset_right).image g
        have hsub : g '' (⋂ a ∈ s, Fam a) ⊆
            g '' ((⋂ a ∈ s, Fam a) ∩ Set.Ici k) ∪ g '' ((⋂ a ∈ s, Fam a) ∩ Set.Iio k) := by
          rintro _ ⟨x, hx, rfl⟩
          by_cases hkx : k ≤ x
          · exact Or.inl ⟨x, ⟨hx, hkx⟩, rfl⟩
          · exact Or.inr ⟨x, ⟨hx, Nat.lt_of_not_ge hkx⟩, rfl⟩
        exact hg_inf s ((hfin.union hfin_lt).subset hsub)
      obtain ⟨c, ⟨n, ⟨hnB, hkn⟩, rfl⟩, hc_ge⟩ :=
        (hB_inf.sdiff (Finset.range N).finite_toSet).nonempty
      have hc_range : g n ∈ Set.range g := ⟨n, rfl⟩
      have hn_range : n ∈ Set.range (π (g n)) := by rw [hπ (g n) hc_range]; rfl
      obtain ⟨m, hm⟩ := hn_range
      let h' : ℕ → ℕ := Function.update h₀ (g n) m
      have hh'V : h' ∈ V := by
        apply hcyl
        rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.seqPrefix_eq_iff]
        intro i hi
        rw [Descriptive.length_seqPrefix] at hi
        have hic : i ≠ g n := by
          intro hEq
          rw [hEq] at hi
          exact hc_ge (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
        simp only [h', Function.update_of_ne hic, Descriptive.getElem_seqPrefix]
      have hh'U : h' ∈ Uopen ⟨s, k⟩ := by
        refine ⟨n, ⟨⟨g n, hc_range, ?_⟩, hnB⟩, hkn⟩
        simp only [h', Function.update_self, hm]
      exact ⟨h', hh'V, hh'U⟩
    -- Step 4: Since `#(Finset ι × ℕ) < 𝔠 = covMeager`, pick `h` in all `Uopen p`.
    have hclosed : ∀ p : Finset ι × ℕ, IsClosed (Uopen p)ᶜ :=
      fun p ↦ (hUopen p).isClosed_compl
    have hnd : ∀ p : Finset ι × ℕ, IsNowhereDense (Uopen p)ᶜ := fun p ↦ by
      rw [(hclosed p).isNowhereDense_iff, interior_compl, (hUdense p).closure_eq, compl_univ]
    have hfinset_lt : #(Finset ι) < 𝔠 := by
      by_cases hfin_i : Finite ι
      · have : Finite (Finset ι) := Finite.of_injective _ Finset.coe_injective
        exact (Cardinal.lt_aleph0_of_finite (Finset ι)).trans Cardinal.aleph0_lt_continuum
      · have : Infinite ι := not_finite_iff_infinite.mp hfin_i
        have hmk : #(Finset ι) = #ι := Cardinal.mk_finset_of_infinite ι
        exact hmk.symm ▸ hι
    have hprod_lt : #(Finset ι × ℕ) < 𝔠 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
      exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hfinset_lt
        Cardinal.aleph0_lt_continuum
    have hlt_cov : #(Finset ι × ℕ) < Cardinal.lift.{0, 0} PaperLib.Cardinal.Baire.covMeager := by
      rw [hcov, Cardinal.lift_id]
      exact hprod_lt
    have hne_univ :=
      PaperLib.Cardinal.Baire.iUnion_ne_univ_of_isClosed_isNowhereDense_of_mk_lt_covMeager
        hclosed hnd hlt_cov
    have hex_h : ∃ h : ℕ → ℕ, h ∉ ⋃ p : Finset ι × ℕ, (Uopen p)ᶜ := by
      by_contra! hall
      exact hne_univ (Set.eq_univ_of_forall hall)
    obtain ⟨h, hh⟩ := hex_h
    have hh_all : ∀ (s : Finset ι) (k : ℕ), ∃ n ∈ Xh h ∩ ⋂ a ∈ s, Fam a, k ≤ n := fun s k ↦
      Classical.byContradiction fun hnot ↦ hh (Set.mem_iUnion.mpr ⟨⟨s, k⟩, hnot⟩)
    refine ⟨Xh h, fun s ↦ Set.infinite_of_forall_exists_gt fun k ↦ ?_, Or.inr (hXh_inj h)⟩
    obtain ⟨n, hn, hkn⟩ := hh_all s (k + 1)
    exact ⟨n, hn, by omega⟩

/-- **Existence of Selective and Ramsey Ultrafilters under
$\mathrm{cov}(\mathcal{M}) = \mathfrak{c}$**:
if the covering number of the meagre ideal on Baire space equals the continuum, then there exists
an ultrafilter $U$ on $\mathbb{N}$ that is both Ramsey and selective. -/
theorem exists_isSelective_of_covMeager_eq_continuum
    (hcov : PaperLib.Cardinal.Baire.covMeager = 𝔠) :
    ∃ U : Ultrafilter ℕ, IsRamseyUltrafilter U ∧ U.IsSelective := by
  classical
  -- Step 1: Enumerate `ℕ → ℕ` in order type `T = 𝔠.ord.ToType`.
  let T : Type := (𝔠 : Cardinal.{0}).ord.ToType
  have hcard_baire : #(ℕ → ℕ) = (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.mk_pi]; simp
  have hcard_T : #T = (𝔠 : Cardinal.{0}) := Cardinal.mk_ord_toType 𝔠
  obtain ⟨e⟩ := Cardinal.eq.mp (hcard_T.trans hcard_baire.symm)
  have hlt_c : ∀ b : T, #(Set.Iio b) < 𝔠 := fun b ↦ by
    let o : Ordinal.{0} := (Ordinal.ToType.mk.symm b : Ordinal.{0})
    let emb : Set.Iio b → o.ToType := fun x ↦
      Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x.1 : Ordinal.{0}),
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.2⟩
    have hinj : Function.Injective emb := fun x₁ x₂ hEq ↦ by
      have h1 := congrArg (fun z : o.ToType ↦ (Ordinal.ToType.mk.symm z : Ordinal.{0})) hEq
      simp only [emb, OrderIso.symm_apply_apply] at h1
      exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h1))
    have hle : #(Set.Iio b) ≤ #o.ToType := Cardinal.mk_le_of_injective hinj
    have hlt_ord : o < (𝔠 : Cardinal.{0}).ord := (Ordinal.ToType.mk.symm b).2
    exact hle.trans_lt ((Cardinal.mk_toType o).symm ▸ Cardinal.lt_ord.mp hlt_ord)
  -- Step 2: Build a chain `X : T → Set ℕ` with the strong FIP handling every `e b`.
  let GoodBelow (b : T) (fam : Set.Iio b → Set ℕ) : Prop :=
    ∀ s : Finset (Set.Iio b), (⋂ a ∈ s, fam a).Infinite
  let step : ∀ (b : T), (∀ a < b, Set ℕ) → Set ℕ := fun b rec ↦
    let fam : Set.Iio b → Set ℕ := fun a ↦ rec a.1 a.2
    if hgood : GoodBelow b fam then
      (exists_stage_extension_of_covMeager_eq_continuum hcov (hlt_c b) fam hgood (e b)).choose
    else Set.univ
  let wfT : WellFounded (· < · : T → T → Prop) := IsWellOrder.wf
  let X : T → Set ℕ := WellFounded.fix wfT step
  have hchain : ∀ b : T,
      (∀ s : Finset T, (∀ a ∈ s, a ≤ b) → (⋂ a ∈ s, X a).Infinite) ∧
      ((∃ c : ℕ, ∀ y ∈ X b, e b y = c) ∨ Set.InjOn (e b) (X b)) := by
    intro b
    refine wfT.induction (C := fun b ↦
      (∀ s : Finset T, (∀ a ∈ s, a ≤ b) → (⋂ a ∈ s, X a).Infinite) ∧
      ((∃ c : ℕ, ∀ y ∈ X b, e b y = c) ∨ Set.InjOn (e b) (X b))) b fun b ih ↦ ?_
    let fam : Set.Iio b → Set ℕ := fun a ↦ X a.1
    have hgood : GoodBelow b fam := fun s ↦ by
      let s' : Finset T := s.image Subtype.val
      rcases s'.eq_empty_or_nonempty with hs'_empty | hs'_ne
      · have hs_empty : s = ∅ := Finset.image_eq_empty.mp hs'_empty
        simp [hs_empty, Set.infinite_univ]
      · let m := s'.max' hs'_ne
        have hm_mem : m ∈ s' := Finset.max'_mem s' hs'_ne
        obtain ⟨a₀, _, ha₀m⟩ := Finset.mem_image.mp hm_mem
        have hEq : (⋂ a ∈ s, fam a) = ⋂ x ∈ s', X x := by
          ext y
          simp only [Set.mem_iInter, Finset.mem_image, s', fam]
          exact ⟨fun h x ⟨a, has, hax⟩ ↦ hax ▸ h a has,
            fun h a has ↦ h a.1 ⟨a, has, rfl⟩⟩
        rw [hEq]
        exact (ih a₀.1 a₀.2).1 s' fun x hx ↦ ha₀m ▸ Finset.le_max' s' x hx
    have hstep_b : X b = step b (fun a _ ↦ X a) := WellFounded.fix_eq wfT step b
    dsimp only [step] at hstep_b
    rw [dite_eq_left hgood] at hstep_b
    have hspec :=
      (exists_stage_extension_of_covMeager_eq_continuum hcov (hlt_c b) fam hgood (e b)).choose_spec
    rw [← hstep_b] at hspec
    refine ⟨fun s hs ↦ ?_, hspec.2⟩
    let f_emb : ↥(s.erase b) ↪ Set.Iio b :=
      ⟨fun x ↦ ⟨x.1, lt_of_le_of_ne (hs x.1 (Finset.mem_of_mem_erase x.2))
        (Finset.ne_of_mem_erase x.2)⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Set.Iio b → T) h)⟩
    let s₀ : Finset (Set.Iio b) := (s.erase b).attach.map f_emb
    have hEq_s₀ : (⋂ a ∈ s.erase b, X a) = ⋂ a ∈ s₀, fam a := by
      ext y
      simp only [Set.mem_iInter, s₀, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists, fam, f_emb]
      refine ⟨fun h a ⟨x, hx, hax⟩ ↦ (congrArg Subtype.val hax) ▸ h x hx, fun h x hx ↦ ?_⟩
      exact h ⟨x, lt_of_le_of_ne (hs x (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase hx)⟩ ⟨x, hx, rfl⟩
    by_cases hb : b ∈ s
    · have hEq : (⋂ a ∈ s, X a) = X b ∩ ⋂ a ∈ s₀, fam a := by
        rw [← hEq_s₀]
        ext y
        simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨h b hb, fun a ⟨_, has⟩ ↦ h a has⟩, fun ⟨hyb, hy⟩ a has ↦
          if hab : a = b then hab ▸ hyb else hy a ⟨hab, has⟩⟩
      rw [hEq]
      exact hspec.1 s₀
    · have hEq : (⋂ a ∈ s, X a) = ⋂ a ∈ s₀, fam a := by
        rw [← hEq_s₀, Finset.erase_eq_of_notMem hb]
      rw [hEq]
      exact hgood s₀
  -- Step 3: Extend the cofinite-refining filter generated by `{X b}` to a selective ultrafilter.
  have hSFIP_all : ∀ s : Finset T, (⋂ a ∈ s, X a).Infinite := fun s ↦ by
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      exact Set.infinite_univ
    · let m := s.max' hs_ne
      exact (hchain m).1 s fun a ha ↦ Finset.le_max' s a ha
  let F : Filter ℕ :=
    { sets := {A : Set ℕ | ∃ s : Finset T, ((⋂ a ∈ s, X a) \ A).Finite}
      univ_sets := ⟨∅, by simp⟩
      sets_of_superset := fun {A B} ⟨s, hs⟩ hAB ↦
        ⟨s, hs.subset (Set.sdiff_subset_sdiff_right hAB)⟩
      inter_sets := fun {A B} ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ ⟨s₁ ∪ s₂, by
        have hsub : (⋂ a ∈ s₁ ∪ s₂, X a) \ (A ∩ B) ⊆
            ((⋂ a ∈ s₁, X a) \ A) ∪ ((⋂ a ∈ s₂, X a) \ B) := by
          intro x ⟨hx, hnot⟩
          have hx₁ : x ∈ ⋂ a ∈ s₁, X a :=
            Set.biInter_subset_biInter_left Finset.subset_union_left hx
          have hx₂ : x ∈ ⋂ a ∈ s₂, X a :=
            Set.biInter_subset_biInter_left Finset.subset_union_right hx
          by_cases hxA : x ∈ A
          · exact Or.inr ⟨hx₂, fun hxB ↦ hnot ⟨hxA, hxB⟩⟩
          · exact Or.inl ⟨hx₁, hxA⟩
        exact (hs₁.union hs₂).subset hsub⟩ }
  have hF_neBot : F.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hempty : (∅ : Set ℕ) ∈ F := hbot ▸ Filter.mem_bot
    rcases hempty with ⟨s, hs⟩
    exact hSFIP_all s (by simpa only [Set.sdiff_empty] using hs)
  have hF_cof : F ≤ Filter.cofinite := fun S hS ↦ ⟨∅, by
    simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ,
      ← Set.compl_eq_univ_sdiff] using Filter.mem_cofinite.mp hS⟩
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  have hU_sel : U.IsSelective := by
    refine ⟨hUF.trans hF_cof, fun g ↦ ?_⟩
    let b : T := e.symm g
    have hXb_F : X b ∈ F := ⟨{b}, by simp⟩
    have hXb_U : X b ∈ U := hUF hXb_F
    have hebg : e b = g := e.apply_symm_apply g
    rcases (hchain b).2 with ⟨c, hc⟩ | hinj
    · left
      exact Filter.isBoundedMod_iff.mpr ⟨c, Filter.mem_of_superset hXb_U fun y hy ↦
        le_of_eq (hebg ▸ hc y hy)⟩
    · right
      exact Filter.isInjMod_iff.mpr ⟨X b, hXb_U, hebg ▸ hinj⟩
  exact ⟨U, isRamseyUltrafilter_of_isSelective hU_sel, hU_sel⟩

/-- **Continuum Hypothesis Existence Corollary**: under $\mathfrak{c} = \aleph_1$, there exists a
Ramsey ultrafilter on $\mathbb{N}$. -/
theorem exists_ramseyUltrafilter_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, IsRamseyUltrafilter U := by
  have hcov : PaperLib.Cardinal.Baire.covMeager = 𝔠 :=
    le_antisymm PaperLib.Cardinal.Baire.covMeager_le_continuum
      (hCH ▸ PaperLib.Cardinal.Baire.aleph_one_le_covMeager)
  obtain ⟨U, hR, -⟩ := exists_isSelective_of_covMeager_eq_continuum hcov
  exact ⟨U, hR⟩

end PaperLib.SetTheory.Ultrafilter
