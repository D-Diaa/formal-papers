module

public import PaperLib.Logic.NonClassical.BasicHoop.Defs
public import PaperLib.Logic.Propositional.BasicLogic.Filter
public import Mathlib.Algebra.BigOperators.Group.List.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Zorn

/-!
# Maximal Filters, Generated Filters, Congruences, Radicals, and Hoop Filters

This module develops the filter, congruence, and radical theory of `BLAlgebra` and
`PaperLib.BasicHoop`. Building on `BLAlgebra.IsFilter` and `BLAlgebra.IsProperFilter` from
`PaperLib.Logic.Propositional.BasicLogic.Filter`, we define maximal filters
(`PaperLib.BLAlgebra.IsMaximalFilter`), generated filters (`PaperLib.BLAlgebra.filterGen`),
bundled BL-algebra congruences (`PaperLib.BLAlgebra.BLCon`), the radical
(`PaperLib.BLAlgebra.radical`), and filters on basic hoops (`PaperLib.BasicHoop.IsFilter`,
`PaperLib.BasicHoop.IsDeductiveFilter`, `PaperLib.BasicHoop.filterGen`).

We prove the principal-extension characterization of `PaperLib.BLAlgebra.filterGen (insert x F)`,
the nilpotency criterion for maximal filters, Zorn's existence theorem for maximal filter
supersets, the filter–congruence order isomorphism `PaperLib.BLAlgebra.filterOrderIsoCon`, the
algebraic characterization `a ∈ radical L ↔ ∀ n, ∃ k, (neg (a ^ n)) ^ k = 0` of the radical,
maximal-filter characterizations on Boolean algebras, ordinal-sum liftings
`PaperLib.BasicHoop.Lifting H`, and direct products `Bool × L` (exhibiting the `0`-free reduct of
`L` as a maximal filter of `Bool × L`), and the equivalence between order-multiplicative and
deductive filters on `PaperLib.BasicHoop`.

## Main declarations

- `PaperLib.BLAlgebra.IsMaximalFilter`, `PaperLib.BLEquiv.preimage_isMaximalFilter_iff`: maximal
  proper filters of a BL-algebra and their invariance under `BLEquiv`.
- `PaperLib.BLAlgebra.filterGen`, `PaperLib.BLAlgebra.IsFilter.mem_filterGen_insert_iff`,
  `PaperLib.BLAlgebra.IsProperFilter.isMaximalFilter_iff_forall_exists_pow_eq_zero`,
  `PaperLib.BLAlgebra.IsProperFilter.exists_maximal_superset`,
  `PaperLib.BLAlgebra.exists_isMaximalFilter`: generated filters, one-element filter extensions,
  maximal-filter criterion, and Zorn's lemma for maximal filters.
- `PaperLib.BLAlgebra.IsFilter.toZeroFreeSubreduct`: every filter of a BL-algebra as a `0`-free
  subreduct.
- `PaperLib.BLAlgebra.BLCon`, `PaperLib.BLAlgebra.BLCon.oneBlock`,
  `PaperLib.BLAlgebra.IsFilter.toBLCon`, `PaperLib.BLAlgebra.filterOrderIsoCon`: bundled BL-algebra
  congruences and the order isomorphism between filters and congruences.
- `PaperLib.BLAlgebra.radical`,
  `PaperLib.BLAlgebra.mem_radical_iff_forall_exists_pow_neg_pow_eq_zero`: intersection of all
  maximal filters and its equational nilpotency characterization.
- `PaperLib.BooleanAlgebra.isMaximalFilter_iff_mem_or_compl_mem`,
  `PaperLib.BooleanAlgebra.IsMaximalFilter.compl_mem_iff_not_mem`,
  `PaperLib.BooleanAlgebra.IsMaximalFilter.sup_mem_iff`: maximal filters (ultrafilters) of Boolean
  algebras.
- `PaperLib.BasicHoop.Lifting.isMaximalFilter_rangeSubreduct`,
  `PaperLib.BasicHoop.Lifting.eq_rangeSubreduct_of_isMaximalFilter`,
  `PaperLib.BasicHoop.Lifting.radical_eq_rangeSubreduct`: unique maximal filter and radical of
  `PaperLib.BasicHoop.Lifting H`.
- `PaperLib.BLAlgebra.trueSliceFilter`, `PaperLib.BLAlgebra.isMaximalFilter_trueSliceFilter`,
  `PaperLib.BLAlgebra.equivTrueSliceFilter`: maximal filter `{true} × L` in `Bool × L` and its hoop
  isomorphism with the `0`-free reduct of `L`.
- `PaperLib.BasicHoop.IsFilter`, `PaperLib.BasicHoop.IsDeductiveFilter`,
  `PaperLib.BasicHoop.isFilter_iff_isDeductiveFilter`, `PaperLib.BasicHoop.IsFilter.toSubhoop`,
  `PaperLib.BasicHoop.filterGen`, `PaperLib.BLAlgebra.isFilter_iff_basicHoop_isFilter`: filter
  theory on `PaperLib.BasicHoop` and compatibility with `BLAlgebra.IsFilter`.

## References

* P. Aglianò and F. Montagna, *Varieties of BL-algebras I: general properties*, Journal of Pure
  and Applied Algebra **181** (2003), 105–129, doi:10.1016/s0022-4049(02)00329-8.
* E. Turunen, *Boolean deductive systems of BL-algebras*, Archive for Mathematical Logic (2001),
  doi:10.1007/s001530100088.
* W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis **43**
  (2000), 233–257, doi:10.1007/s000120050156.
* U. Höhle, *Metamathematics of fuzzy logic*, Fuzzy Sets and Systems **132** (2002),
  doi:10.1016/s0165-0114(02)00356-1.
-/

public section

namespace PaperLib

private lemma list_prod_eq_pow_length {M : Type*} [CommMonoid M] {c : M} {l : List M}
    (hl : ∀ x ∈ l, x = c) : l.prod = c ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x = c := hl x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = c := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    rw [List.prod_cons, List.length_cons, ih hxs, hx, pow_succ']

section BLAlgebraMaximalAndGeneratedFilters

namespace BLAlgebra

variable {L : Type*} [BLAlgebra L]

/-- A subset `F` of a BL-algebra `L` is a maximal filter if it is a proper filter and no proper
filter strictly contains `F`. -/
@[expose]
def IsMaximalFilter (F : Set L) : Prop :=
  IsProperFilter F ∧ ∀ G : Set L, IsProperFilter G → F ⊆ G → G = F

/-- Unfolding characterization of `PaperLib.BLAlgebra.IsMaximalFilter`. -/
@[grind =]
lemma isMaximalFilter_iff {F : Set L} :
    IsMaximalFilter F ↔ IsProperFilter F ∧ ∀ G : Set L, IsProperFilter G → F ⊆ G → G = F :=
  Iff.rfl

/-- Every maximal filter of a BL-algebra is a proper filter. -/
lemma IsMaximalFilter.isProperFilter {F : Set L} (hF : IsMaximalFilter F) : IsProperFilter F := hF.1

/-- Every maximal filter of a BL-algebra is a filter. -/
lemma IsMaximalFilter.isFilter {F : Set L} (hF : IsMaximalFilter F) : IsFilter F := hF.1.isFilter

/-- Every maximal filter of a BL-algebra excludes `0`. -/
lemma IsMaximalFilter.zero_notMem {F : Set L} (hF : IsMaximalFilter F) : (0 : L) ∉ F :=
  hF.1.zero_notMem

/-- Any proper filter containing a maximal filter `F` is equal to `F`. -/
lemma IsMaximalFilter.eq_of_subset {F G : Set L} (hF : IsMaximalFilter F) (hG : IsProperFilter G)
    (hFG : F ⊆ G) : G = F := hF.2 G hG hFG

/-- Every filter of a BL-algebra is closed under natural-number powers `a ^ n`. -/
theorem IsFilter.pow_mem {F : Set L} (hF : IsFilter F) {a : L} (ha : a ∈ F) :
    ∀ n : ℕ, a ^ n ∈ F
  | 0 => by rw [pow_zero]; exact hF.one_mem
  | n + 1 => by rw [pow_succ]; exact hF.mul_mem (IsFilter.pow_mem hF ha n) ha

/-- Every filter of a BL-algebra is closed under finite list products. -/
theorem IsFilter.list_prod_mem {F : Set L} (hF : IsFilter F) {l : List L}
    (hl : ∀ x ∈ l, x ∈ F) : l.prod ∈ F := by
  induction l with
  | nil => exact hF.one_mem
  | cons x xs ih =>
    rw [List.prod_cons]
    exact hF.mul_mem (hl x List.mem_cons_self) (ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- The filter of a BL-algebra `L` generated by a subset `X ⊆ L`, consisting of all elements lying
above a finite product of elements of `X`. -/
@[expose]
def filterGen (X : Set L) : Set L :=
  {a : L | ∃ l : List L, (∀ x ∈ l, x ∈ X) ∧ l.prod ≤ a}

lemma filterGen_def (X : Set L) :
    filterGen X = {a : L | ∃ l : List L, (∀ x ∈ l, x ∈ X) ∧ l.prod ≤ a} := rfl

@[grind =]
lemma mem_filterGen_iff {X : Set L} {a : L} :
    a ∈ filterGen X ↔ ∃ l : List L, (∀ x ∈ l, x ∈ X) ∧ l.prod ≤ a := Iff.rfl

/-- Every subset `X` of a BL-algebra is contained in `BLAlgebra.filterGen X`. -/
theorem subset_filterGen (X : Set L) : X ⊆ filterGen X := fun x hx ↦
  ⟨[x], fun y hy ↦ by rw [List.mem_singleton.mp hy]; exact hx, by simp⟩

/-- For every subset `X` of a BL-algebra, `BLAlgebra.filterGen X` is a filter. -/
theorem isFilter_filterGen (X : Set L) : IsFilter (filterGen X) := by
  refine ⟨⟨[], by simp, by simp⟩, ?_, fun _ _ ⟨l, hl, hle⟩ hab ↦ ⟨l, hl, le_trans hle hab⟩⟩
  rintro a b ⟨l₁, hl₁, hle₁⟩ ⟨l₂, hl₂, hle₂⟩
  refine ⟨l₁ ++ l₂, fun x hx ↦ ?_, by rw [List.prod_append]; exact mul_le_mul hle₁ hle₂⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hl₁ x hx
  · exact hl₂ x hx

/-- A filter `F` contains `BLAlgebra.filterGen X` if and only if `F` contains `X`. -/
theorem filterGen_subset_iff {X F : Set L} (hF : IsFilter F) : filterGen X ⊆ F ↔ X ⊆ F :=
  ⟨(subset_filterGen X).trans, fun hXF _ ⟨_, hl, hle⟩ ↦
    hF.mem_of_le (IsFilter.list_prod_mem hF fun x hx ↦ hXF (hl x hx)) hle⟩

/-- `PaperLib.BLAlgebra.filterGen X` is the intersection of all filters of `L` containing `X`. -/
theorem filterGen_eq_sInter (X : Set L) :
    filterGen X = ⋂₀ {F : Set L | IsFilter F ∧ X ⊆ F} :=
  Set.Subset.antisymm (fun _ ha _ ⟨hF, hXF⟩ ↦ (filterGen_subset_iff hF).mpr hXF ha)
    (fun _ ha ↦ ha (filterGen X) ⟨isFilter_filterGen X, subset_filterGen X⟩)

/-- Filter generation `PaperLib.BLAlgebra.filterGen` is monotone with respect to set inclusion. -/
theorem filterGen_mono {X Y : Set L} (hXY : X ⊆ Y) : filterGen X ⊆ filterGen Y :=
  (filterGen_subset_iff (isFilter_filterGen Y)).mpr (hXY.trans (subset_filterGen Y))

/-- Every filter `F` of a BL-algebra equals the filter it generates: `filterGen F = F`. -/
theorem IsFilter.filterGen_eq {F : Set L} (hF : IsFilter F) : filterGen F = F :=
  Set.Subset.antisymm ((filterGen_subset_iff hF).mpr Set.Subset.rfl) (subset_filterGen F)

/-- Elements of the filter `filterGen (insert x F)` generated by a filter `F` and an element `x`
are precisely those bounding `f * x ^ n` from above for some `f ∈ F` and `n : ℕ`. -/
theorem IsFilter.mem_filterGen_insert_iff {F : Set L} (hF : IsFilter F) {x a : L} :
    a ∈ filterGen (insert x F) ↔ ∃ (f : L) (n : ℕ), f ∈ F ∧ f * x ^ n ≤ a := by
  constructor
  · rintro ⟨l, hl, hle⟩
    have hprod : ∀ l : List L, (∀ y ∈ l, y ∈ insert x F) →
        ∃ (f : L) (n : ℕ), f ∈ F ∧ f * x ^ n = l.prod := by
      intro l
      induction l with
      | nil =>
        intro _
        exact ⟨1, 0, hF.one_mem, by simp⟩
      | cons y ys ih =>
        intro hys
        rcases ih (fun z hz ↦ hys z (List.mem_cons_of_mem y hz)) with ⟨f, n, hf, hfn⟩
        rcases hys y List.mem_cons_self with rfl | hyF
        · refine ⟨f, n + 1, hf, ?_⟩
          rw [List.prod_cons, ← hfn, pow_succ', mul_left_comm]
        · refine ⟨y * f, n, hF.mul_mem hyF hf, ?_⟩
          rw [List.prod_cons, ← hfn, mul_assoc]
    rcases hprod l hl with ⟨f, n, hf, hfn⟩
    exact ⟨f, n, hf, hfn.trans_le hle⟩
  · rintro ⟨f, n, hf, hle⟩
    refine ⟨f :: List.replicate n x, fun y hy ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Set.mem_insert_of_mem x hf
      · rw [List.eq_of_mem_replicate hy]
        exact Set.mem_insert x F
    · rw [List.prod_cons, List.prod_replicate]
      exact hle

/-- A proper filter `F` of a BL-algebra is maximal if and only if every `x ∉ F` satisfies
`f * x ^ n = 0` for some `f ∈ F` and `n : ℕ`. -/
theorem IsProperFilter.isMaximalFilter_iff_forall_exists_pow_eq_zero {F : Set L}
    (hF : IsProperFilter F) :
    IsMaximalFilter F ↔ ∀ x : L, x ∉ F → ∃ (f : L) (n : ℕ), f ∈ F ∧ f * x ^ n = 0 := by
  constructor
  · intro hM x hx
    set G : Set L := filterGen (insert x F)
    have hFG : F ⊆ G := (Set.subset_insert x F).trans (subset_filterGen (insert x F))
    have hxG : x ∈ G := subset_filterGen (insert x F) (Set.mem_insert x F)
    have hne : G ≠ F := fun hGF ↦ hx (hGF ▸ hxG)
    have h0G : (0 : L) ∈ G := by
      by_contra h0
      exact hne (hM.eq_of_subset ⟨isFilter_filterGen (insert x F), h0⟩ hFG)
    rcases (IsFilter.mem_filterGen_insert_iff hF.isFilter).mp h0G with ⟨f, n, hf, hle⟩
    exact ⟨f, n, hf, BLAlgebra.le_zero_iff.mp hle⟩
  · intro h
    refine ⟨hF, fun G hG hFG ↦ Set.Subset.antisymm (fun x hxG ↦ ?_) hFG⟩
    by_contra hxF
    rcases h x hxF with ⟨f, n, hf, hfx⟩
    have h0G : (0 : L) ∈ G := by
      rw [← hfx]
      exact hG.isFilter.mul_mem (hFG hf) (IsFilter.pow_mem hG.isFilter hxG n)
    exact hG.zero_notMem h0G

/-- Zorn's lemma for BL-algebra filters: every proper filter `F` of a BL-algebra is contained in a
maximal filter. -/
theorem IsProperFilter.exists_maximal_superset {F : Set L} (hF : IsProperFilter F) :
    ∃ M : Set L, IsMaximalFilter M ∧ F ⊆ M := by
  let S : Set (Set L) := {G : Set L | IsProperFilter G ∧ F ⊆ G}
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    rcases hne with ⟨G₀, hG₀c⟩
    have hG₀ : IsProperFilter G₀ ∧ F ⊆ G₀ := hcS hG₀c
    refine ⟨⋃₀ c, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · exact Set.mem_sUnion.mpr ⟨G₀, hG₀c, hG₀.1.isFilter.one_mem⟩
    · rintro a b ⟨G₁, hG₁c, ha⟩ ⟨G₂, hG₂c, hb⟩
      rcases hc.total hG₁c hG₂c with h12 | h21
      · exact ⟨G₂, hG₂c, (hcS hG₂c).1.isFilter.mul_mem (h12 ha) hb⟩
      · exact ⟨G₁, hG₁c, (hcS hG₁c).1.isFilter.mul_mem ha (h21 hb)⟩
    · rintro a b ⟨G₁, hG₁c, ha⟩ hab
      exact ⟨G₁, hG₁c, (hcS hG₁c).1.isFilter.mem_of_le ha hab⟩
    · rintro ⟨G₁, hG₁c, h0⟩
      exact (hcS hG₁c).1.zero_notMem h0
    · exact hG₀.2.trans (Set.subset_sUnion_of_mem hG₀c)
  rcases zorn_subset_nonempty S hzorn F ⟨hF, Set.Subset.rfl⟩ with ⟨M, hFM, hMmax⟩
  have hMS : M ∈ S := hMmax.prop
  refine ⟨M, ⟨hMS.1, fun G hG hMG ↦ ?_⟩, hFM⟩
  have hGS : G ∈ S := ⟨hG, hFM.trans hMG⟩
  exact Set.Subset.antisymm (hMmax.le_of_ge hGS hMG) hMG

/-- Every nontrivial BL-algebra possesses at least one maximal filter. -/
theorem exists_isMaximalFilter [Nontrivial L] : ∃ M : Set L, IsMaximalFilter M :=
  let ⟨M, hM, _⟩ := IsProperFilter.exists_maximal_superset (isProperFilter_singleton_one (L := L))
  ⟨M, hM⟩

/-- Every filter `F` of a BL-algebra `L` forms a `0`-free subreduct of `L`. -/
@[expose]
def IsFilter.toZeroFreeSubreduct {F : Set L} (hF : IsFilter F) : ZeroFreeSubreduct L where
  carrier := F
  one_mem' := hF.one_mem
  mul_mem' ha hb := hF.mul_mem ha hb
  resid_mem' _ hb := hF.resid_mem_of_mem hb _

lemma IsFilter.toZeroFreeSubreduct_def {F : Set L} (hF : IsFilter F) :
    IsFilter.toZeroFreeSubreduct hF =
      ⟨F, hF.one_mem, fun ha hb ↦ hF.mul_mem ha hb, fun _ hb ↦ hF.resid_mem_of_mem hb _⟩ := rfl

@[simp, grind =] lemma IsFilter.mem_toZeroFreeSubreduct_iff {F : Set L} (hF : IsFilter F) {x : L} :
    x ∈ IsFilter.toZeroFreeSubreduct hF ↔ x ∈ F := Iff.rfl

@[simp, grind =] lemma IsFilter.coe_toZeroFreeSubreduct {F : Set L} (hF : IsFilter F) :
    (IsFilter.toZeroFreeSubreduct hF : Set L) = F := rfl

end BLAlgebra

namespace BLEquiv

variable {L M : Type*} [BLAlgebra L] [BLAlgebra M]

/-- Preimage along a BL-algebra isomorphism `e : BLEquiv L M` preserves and reflects maximal
filters. -/
theorem preimage_isMaximalFilter_iff (e : BLEquiv L M) {G : Set M} :
    BLAlgebra.IsMaximalFilter (e ⁻¹' G) ↔ BLAlgebra.IsMaximalFilter G := by
  constructor
  · intro h
    refine ⟨e.preimage_isProperFilter_iff.mp h.isProperFilter, fun H hH hGH ↦ ?_⟩
    have hpre : e ⁻¹' H = e ⁻¹' G :=
      h.eq_of_subset (e.preimage_isProperFilter_iff.mpr hH) (Set.preimage_mono hGH)
    ext y
    have hy := Set.ext_iff.mp hpre (e.symm y)
    simpa only [Set.mem_preimage, e.apply_symm_apply] using hy
  · intro h
    refine ⟨e.preimage_isProperFilter_iff.mpr h.isProperFilter, fun K hK heGK ↦ ?_⟩
    have hGsub : G ⊆ e.symm ⁻¹' K := fun y hy ↦ by
      have hmem : e.symm y ∈ e ⁻¹' G := by rw [Set.mem_preimage, e.apply_symm_apply]; exact hy
      exact heGK hmem
    have hsymm : e.symm ⁻¹' K = G :=
      h.eq_of_subset (e.symm.preimage_isProperFilter_iff.mpr hK) hGsub
    ext x
    have hx := Set.ext_iff.mp hsymm (e x)
    simpa only [Set.mem_preimage, e.symm_apply_apply] using hx

end BLEquiv

end BLAlgebraMaximalAndGeneratedFilters

section BLAlgebraCongruences

namespace BLAlgebra

/-- A congruence on a BL-algebra `L` is an equivalence relation `r` on `L` compatible with monoid
multiplication `*` and residuation `↠` (and hence automatically compatible with `⊓`, `⊔`, and
`neg`). -/
structure BLCon (L : Type*) [BLAlgebra L] extends Setoid L where
  /-- Compatibility of `r` with monoid multiplication `*`. -/
  mul' : ∀ ⦃a₁ a₂ b₁ b₂ : L⦄, r a₁ a₂ → r b₁ b₂ → r (a₁ * b₁) (a₂ * b₂)
  /-- Compatibility of `r` with residuation `↠`. -/
  resid' : ∀ ⦃a₁ a₂ b₁ b₂ : L⦄, r a₁ a₂ → r b₁ b₂ → r (a₁ ↠ b₁) (a₂ ↠ b₂)

/-- Underlying `Setoid` of a BL-algebra congruence. -/
add_decl_doc BLCon.toSetoid

namespace BLCon

variable {L : Type*} [BLAlgebra L]

/-- Two BL-algebra congruences are equal if their underlying binary relations are equivalent. -/
@[ext]
theorem ext {θ₁ θ₂ : BLCon L} (h : ∀ a b : L, θ₁.r a b ↔ θ₂.r a b) : θ₁ = θ₂ := by
  obtain ⟨s₁, _, _⟩ := θ₁
  obtain ⟨s₂, _, _⟩ := θ₂
  congr 1
  exact Setoid.ext h

/-- Partial order on `BLCon L` given by relation inclusion
`θ₁ ≤ θ₂ ↔ ∀ a b, θ₁.r a b → θ₂.r a b`. -/
instance instPartialOrder : PartialOrder (BLCon L) where
  le θ₁ θ₂ := ∀ a b : L, θ₁.r a b → θ₂.r a b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ a b h := h₂₃ a b (h₁₂ a b h)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun a b ↦ ⟨h₁₂ a b, h₂₁ a b⟩

@[grind =]
lemma le_iff {θ₁ θ₂ : BLCon L} : θ₁ ≤ θ₂ ↔ ∀ a b : L, θ₁.r a b → θ₂.r a b := Iff.rfl

lemma refl (θ : BLCon L) (a : L) : θ.r a a := θ.iseqv.refl a

lemma symm (θ : BLCon L) {a b : L} (h : θ.r a b) : θ.r b a := θ.iseqv.symm h

lemma trans (θ : BLCon L) {a b c : L} (h₁ : θ.r a b) (h₂ : θ.r b c) : θ.r a c :=
  θ.iseqv.trans h₁ h₂

lemma mul (θ : BLCon L) {a₁ a₂ b₁ b₂ : L} (ha : θ.r a₁ a₂) (hb : θ.r b₁ b₂) :
    θ.r (a₁ * b₁) (a₂ * b₂) := θ.mul' ha hb

lemma resid (θ : BLCon L) {a₁ a₂ b₁ b₂ : L} (ha : θ.r a₁ a₂) (hb : θ.r b₁ b₂) :
    θ.r (a₁ ↠ b₁) (a₂ ↠ b₂) := θ.resid' ha hb

/-- Every BL-algebra congruence automatically respects lattice meet `⊓`. -/
theorem inf (θ : BLCon L) {a₁ a₂ b₁ b₂ : L} (ha : θ.r a₁ a₂) (hb : θ.r b₁ b₂) :
    θ.r (a₁ ⊓ b₁) (a₂ ⊓ b₂) := by
  rw [inf_eq_mul_resid a₁ b₁, inf_eq_mul_resid a₂ b₂]
  exact θ.mul ha (θ.resid ha hb)

/-- Every BL-algebra congruence automatically respects lattice join `⊔`. -/
theorem sup (θ : BLCon L) {a₁ a₂ b₁ b₂ : L} (ha : θ.r a₁ a₂) (hb : θ.r b₁ b₂) :
    θ.r (a₁ ⊔ b₁) (a₂ ⊔ b₂) := by
  rw [sup_eq_resid_resid_inf a₁ b₁, sup_eq_resid_resid_inf a₂ b₂]
  exact θ.inf (θ.resid (θ.resid ha hb) hb) (θ.resid (θ.resid hb ha) ha)

/-- Every BL-algebra congruence automatically respects residual negation `neg`. -/
theorem neg (θ : BLCon L) {a₁ a₂ : L} (ha : θ.r a₁ a₂) :
    θ.r (BLAlgebra.neg a₁) (BLAlgebra.neg a₂) := by
  rw [neg_def, neg_def]
  exact θ.resid ha (θ.refl 0)

/-- The `1`-congruence class `{a ∈ L | θ.r a 1}` of a BL-algebra congruence `θ`. -/
@[expose]
def oneBlock (θ : BLCon L) : Set L := {a : L | θ.r a 1}

lemma oneBlock_def (θ : BLCon L) : θ.oneBlock = {a : L | θ.r a 1} := rfl

@[simp, grind =] lemma mem_oneBlock_iff {θ : BLCon L} {a : L} : a ∈ θ.oneBlock ↔ θ.r a 1 := Iff.rfl

/-- For every congruence `θ : BLCon L`, its `1`-block `θ.oneBlock` is a filter of `L`. -/
theorem isFilter_oneBlock (θ : BLCon L) : IsFilter θ.oneBlock := by
  refine ⟨θ.refl 1, ?_, ?_⟩
  · intro a b ha hb
    have hmul : θ.r (a * b) (1 * 1) := θ.mul ha hb
    rwa [one_mul] at hmul
  · intro a b ha hab
    have hres : θ.r (a ↠ b) (1 ↠ b) := θ.resid ha (θ.refl b)
    rw [le_iff_resid_eq_one.mp hab, one_resid] at hres
    exact θ.symm hres

/-- Every BL-algebra congruence `θ` coincides with the filter congruence induced by `θ.oneBlock`. -/
theorem r_iff_filterCongruence_oneBlock (θ : BLCon L) (a b : L) :
    θ.r a b ↔ filterCongruence θ.oneBlock a b := by
  constructor
  · intro hab
    refine ⟨?_, ?_⟩
    · have h := θ.resid hab (θ.refl b)
      rwa [resid_self] at h
    · have h := θ.resid (θ.refl b) hab
      rwa [resid_self] at h
  · rintro ⟨hab, hba⟩
    have h₁ : θ.r (a * (a ↠ b)) (a * 1) := θ.mul (θ.refl a) hab
    rw [← inf_eq_mul_resid, mul_one] at h₁
    have h₂ : θ.r (b * (b ↠ a)) (b * 1) := θ.mul (θ.refl b) hba
    rw [← inf_eq_mul_resid, mul_one, inf_comm] at h₂
    exact θ.trans (θ.symm h₁) h₂

end BLCon

variable {L : Type*} [BLAlgebra L]

/-- The bundled BL-algebra congruence `BLCon L` induced by a filter `F` via `filterCongruence F`. -/
@[expose]
def IsFilter.toBLCon {F : Set L} (hF : IsFilter F) : BLCon L where
  toSetoid := filterSetoid F hF
  mul' _ _ _ _ ha hb := hF.filterCongruence_mul ha hb
  resid' _ _ _ _ ha hb := hF.filterCongruence_resid ha hb

/-- The underlying relation of `IsFilter.toBLCon hF` is `BLAlgebra.filterCongruence F`. -/
@[simp]
lemma IsFilter.toBLCon_r {F : Set L} (hF : IsFilter F) (a b : L) :
    (IsFilter.toBLCon hF).r a b ↔ filterCongruence F a b := Iff.rfl

/-- The `1`-block of the congruence `IsFilter.toBLCon hF` recovers the filter `F`. -/
@[simp, grind =]
lemma IsFilter.oneBlock_toBLCon {F : Set L} (hF : IsFilter F) :
    (IsFilter.toBLCon hF).oneBlock = F :=
  Set.ext fun a ↦ hF.filterCongruence_one_iff a

/-- Rebuilding the congruence from the `1`-block `θ.oneBlock` recovers `θ`. -/
@[simp, grind =]
lemma BLCon.toBLCon_oneBlock (θ : BLCon L) : IsFilter.toBLCon θ.isFilter_oneBlock = θ :=
  BLCon.ext fun a b ↦ (θ.r_iff_filterCongruence_oneBlock a b).symm

variable (L) in
/-- Order isomorphism between the poset `{F : Set L // IsFilter F}` of filters of a BL-algebra `L`
and the poset `BLCon L` of congruences of `L`. -/
@[expose]
def filterOrderIsoCon : {F : Set L // IsFilter F} ≃o BLCon L where
  toFun F := IsFilter.toBLCon F.2
  invFun θ := ⟨θ.oneBlock, θ.isFilter_oneBlock⟩
  left_inv F := Subtype.ext (IsFilter.oneBlock_toBLCon F.2)
  right_inv θ := θ.toBLCon_oneBlock
  map_rel_iff' {F G} := by
    constructor
    · intro hle a ha
      exact (G.2.filterCongruence_one_iff a).mp (hle a 1 ((F.2.filterCongruence_one_iff a).mpr ha))
    · intro hsub a b hab
      exact ⟨hsub hab.1, hsub hab.2⟩

variable (L) in
lemma filterOrderIsoCon_def :
    filterOrderIsoCon L =
      { toFun := fun F ↦ IsFilter.toBLCon F.2
        invFun := fun θ ↦ ⟨θ.oneBlock, θ.isFilter_oneBlock⟩
        left_inv := fun F ↦ Subtype.ext (IsFilter.oneBlock_toBLCon F.2)
        right_inv := fun θ ↦ θ.toBLCon_oneBlock
        map_rel_iff' := (filterOrderIsoCon L).map_rel_iff' } := rfl

@[simp, grind =] lemma filterOrderIsoCon_apply (F : {F : Set L // IsFilter F}) :
    filterOrderIsoCon L F = IsFilter.toBLCon F.2 := rfl

@[simp, grind =] lemma filterOrderIsoCon_symm_apply (θ : BLCon L) :
    (filterOrderIsoCon L).symm θ = ⟨θ.oneBlock, θ.isFilter_oneBlock⟩ := rfl

end BLAlgebra

end BLAlgebraCongruences

section BLAlgebraRadical

namespace BLAlgebra

variable {L : Type*} [BLAlgebra L]

variable (L) in
/-- The radical of a BL-algebra `L` is the intersection of all maximal filters of `L`. -/
@[expose]
def radical : Set L := ⋂₀ {M : Set L | IsMaximalFilter M}

variable (L) in
lemma radical_def : radical L = ⋂₀ {M : Set L | IsMaximalFilter M} := rfl

@[grind =] lemma mem_radical_iff {a : L} :
    a ∈ radical L ↔ ∀ M : Set L, IsMaximalFilter M → a ∈ M := Iff.rfl

variable (L) in
/-- The radical of any BL-algebra `L` is a filter of `L`. -/
theorem isFilter_radical : IsFilter (radical L) :=
  ⟨fun _ hM ↦ hM.isFilter.one_mem,
    fun _ _ ha hb M hM ↦ hM.isFilter.mul_mem (ha M hM) (hb M hM),
    fun _ _ ha hab M hM ↦ hM.isFilter.mem_of_le (ha M hM) hab⟩

variable (L) in
/-- The radical of any nontrivial BL-algebra `L` is a proper filter of `L`. -/
theorem isProperFilter_radical [Nontrivial L] : IsProperFilter (radical L) :=
  ⟨isFilter_radical L, fun h0 ↦
    let ⟨M, hM⟩ := exists_isMaximalFilter (L := L)
    hM.zero_notMem (h0 M hM)⟩

/-- Algebraic characterization of the radical in any BL-algebra `L`: an element `a ∈ L` belongs to
`PaperLib.BLAlgebra.radical L` if and only if for every `n : ℕ` there exists `k : ℕ` such that
`(neg (a ^ n)) ^ k = 0`. -/
theorem mem_radical_iff_forall_exists_pow_neg_pow_eq_zero {a : L} :
    a ∈ radical L ↔ ∀ n : ℕ, ∃ k : ℕ, (neg (a ^ n)) ^ k = 0 := by
  constructor
  · intro ha n
    by_contra h
    push Not at h
    have hprop : IsProperFilter (filterGen {neg (a ^ n)}) := by
      refine ⟨isFilter_filterGen {neg (a ^ n)}, ?_⟩
      rintro ⟨l, hl, hle⟩
      have hprod : l.prod = (neg (a ^ n)) ^ l.length :=
        list_prod_eq_pow_length fun x hx ↦ Set.mem_singleton_iff.mp (hl x hx)
      rw [hprod] at hle
      exact h l.length (BLAlgebra.le_zero_iff.mp hle)
    rcases IsProperFilter.exists_maximal_superset hprop with ⟨M, hM, hFM⟩
    have hnegM : neg (a ^ n) ∈ M := hFM (subset_filterGen _ (Set.mem_singleton _))
    have haM : a ^ n ∈ M := IsFilter.pow_mem hM.isFilter (ha M hM) n
    have h0M : (0 : L) ∈ M := by
      rw [← mul_neg_self (a ^ n)]
      exact hM.isFilter.mul_mem haM hnegM
    exact hM.zero_notMem h0M
  · intro h M hM
    by_contra haM
    rcases (IsProperFilter.isMaximalFilter_iff_forall_exists_pow_eq_zero
      hM.isProperFilter).mp hM a haM with ⟨f, n, hfM, hfan⟩
    have hnegM : neg (a ^ n) ∈ M := hM.isFilter.mem_of_le hfM (le_neg_iff.mpr hfan)
    rcases h n with ⟨k, hk⟩
    have h0M : (0 : L) ∈ M := by
      rw [← hk]
      exact IsFilter.pow_mem hM.isFilter hnegM k
    exact hM.zero_notMem h0M

end BLAlgebra

end BLAlgebraRadical

section SpecialAlgebrasMaximalFilters

namespace BooleanAlgebra

/-- A proper filter `F` of a Boolean algebra `B` (viewed as a BL-algebra via
`BooleanAlgebra.toBLAlgebra B`) is maximal if and only if for every `a : B`, either `a ∈ F` or
`aᶜ ∈ F`. -/
theorem isMaximalFilter_iff_mem_or_compl_mem {B : Type*} [_root_.BooleanAlgebra B] {F : Set B}
    (hF : @BLAlgebra.IsProperFilter B (BooleanAlgebra.toBLAlgebra B) F) :
    @BLAlgebra.IsMaximalFilter B (BooleanAlgebra.toBLAlgebra B) F ↔
      ∀ a : B, a ∈ F ∨ aᶜ ∈ F := by
  let _ : BLAlgebra B := BooleanAlgebra.toBLAlgebra B
  rw [BLAlgebra.IsProperFilter.isMaximalFilter_iff_forall_exists_pow_eq_zero hF]
  have hpow : ∀ (a : B) (n : ℕ), a ^ (n + 1) = a := fun a n ↦ by
    induction n with
    | zero => exact pow_one a
    | succ k ih =>
      rw [pow_succ, ih]
      exact inf_idem a
  constructor
  · intro h a
    by_cases ha : a ∈ F
    · exact Or.inl ha
    · right
      rcases h a ha with ⟨f, n, hf, hfn⟩
      cases n with
      | zero =>
        rw [pow_zero, mul_one] at hfn
        exact False.elim (hF.zero_notMem (hfn ▸ hf))
      | succ k =>
        rw [hpow a k] at hfn
        have hle : f ≤ BLAlgebra.neg a := BLAlgebra.le_neg_iff.mpr hfn
        have hneg : BLAlgebra.neg a = aᶜ := himp_bot a
        exact hF.isFilter.mem_of_le hf (hneg ▸ hle)
  · intro h x hx
    rcases h x with hxF | hxcF
    · exact False.elim (hx hxF)
    · refine ⟨xᶜ, 1, hxcF, ?_⟩
      rw [pow_one]
      exact compl_inf_eq_bot (a := x)

namespace IsMaximalFilter

/-- In a maximal filter `F` of a Boolean algebra `B`, `aᶜ ∈ F` if and only if `a ∉ F`. -/
theorem compl_mem_iff_not_mem {B : Type*} [_root_.BooleanAlgebra B] {F : Set B}
    (hF : @BLAlgebra.IsMaximalFilter B (BooleanAlgebra.toBLAlgebra B) F) {a : B} :
    aᶜ ∈ F ↔ a ∉ F := by
  let _ : BLAlgebra B := BooleanAlgebra.toBLAlgebra B
  constructor
  · intro hca ha
    have h0 : (0 : B) ∈ F := by
      have hmul : a * aᶜ ∈ F := hF.isFilter.mul_mem ha hca
      have hbot : a * aᶜ = 0 := inf_compl_eq_bot (a := a)
      rwa [hbot] at hmul
    exact hF.zero_notMem h0
  · intro ha
    rcases (isMaximalFilter_iff_mem_or_compl_mem hF.isProperFilter).mp hF a with h | h
    · exact False.elim (ha h)
    · exact h

/-- Every maximal filter `F` of a Boolean algebra `B` is prime: `a ⊔ b ∈ F ↔ a ∈ F ∨ b ∈ F`. -/
theorem sup_mem_iff {B : Type*} [_root_.BooleanAlgebra B] {F : Set B}
    (hF : @BLAlgebra.IsMaximalFilter B (BooleanAlgebra.toBLAlgebra B) F) {a b : B} :
    a ⊔ b ∈ F ↔ a ∈ F ∨ b ∈ F := by
  let _ : BLAlgebra B := BooleanAlgebra.toBLAlgebra B
  constructor
  · intro hab
    by_contra hnot
    push Not at hnot
    have ha : aᶜ ∈ F := (compl_mem_iff_not_mem hF).mpr hnot.1
    have hb : bᶜ ∈ F := (compl_mem_iff_not_mem hF).mpr hnot.2
    have hcab : (a ⊔ b)ᶜ ∈ F := by
      rw [compl_sup]
      exact hF.isFilter.mul_mem ha hb
    exact (compl_mem_iff_not_mem hF).mp hcab hab
  · rintro (ha | hb)
    · exact hF.isFilter.sup_mem_left ha b
    · exact hF.isFilter.sup_mem_right a hb

end IsMaximalFilter

end BooleanAlgebra

namespace BasicHoop.Lifting

variable {H : Type*} [BasicHoop H]

/-- For every basic hoop `H`, the nonzero locus `Lifting.rangeSubreduct H` is a maximal filter of
the BL-algebra `Lifting H`. -/
theorem isMaximalFilter_rangeSubreduct :
    BLAlgebra.IsMaximalFilter (rangeSubreduct H : Set (Lifting H)) := by
  have hF : BLAlgebra.IsFilter (rangeSubreduct H : Set (Lifting H)) := by
    refine ⟨(rangeSubreduct H).one_mem, fun _ _ ha hb ↦ (rangeSubreduct H).mul_mem ha hb, ?_⟩
    intro a b ha hab
    rw [SetLike.mem_coe, mem_rangeSubreduct_iff] at ha ⊢
    intro hb0
    exact ha (BLAlgebra.le_zero_iff.mp (hb0 ▸ hab))
  refine ⟨⟨hF, zero_notMem_rangeSubreduct⟩,
    fun G hG hsub ↦ Set.Subset.antisymm (fun x hxG ↦ ?_) hsub⟩
  rw [SetLike.mem_coe, mem_rangeSubreduct_iff]
  intro hx0
  exact hG.zero_notMem (hx0 ▸ hxG)

/-- `Lifting.rangeSubreduct H` is the unique maximal filter of `Lifting H`. -/
theorem eq_rangeSubreduct_of_isMaximalFilter {M : Set (Lifting H)}
    (hM : BLAlgebra.IsMaximalFilter M) : M = (rangeSubreduct H : Set (Lifting H)) := by
  have hsub : M ⊆ (rangeSubreduct H : Set (Lifting H)) := fun x hxM ↦ by
    rw [SetLike.mem_coe, mem_rangeSubreduct_iff]
    intro hx0
    exact hM.zero_notMem (hx0 ▸ hxM)
  exact (hM.eq_of_subset isMaximalFilter_rangeSubreduct.isProperFilter hsub).symm

/-- The radical of `Lifting H` coincides with `Lifting.rangeSubreduct H`. -/
theorem radical_eq_rangeSubreduct :
    BLAlgebra.radical (Lifting H) = (rangeSubreduct H : Set (Lifting H)) := by
  ext x
  rw [BLAlgebra.mem_radical_iff]
  refine ⟨fun hx ↦ hx _ isMaximalFilter_rangeSubreduct, fun hx M hM ↦ ?_⟩
  rwa [eq_rangeSubreduct_of_isMaximalFilter hM]

end BasicHoop.Lifting

namespace BLAlgebra

/-- The slice `{true} × L = {p : Bool × L | p.1 = true}` inside `Bool × L`. -/
@[expose]
def trueSliceFilter (L : Type*) : Set (Bool × L) := {p : Bool × L | p.1 = true}

/-- Definitional unfolding of `PaperLib.BLAlgebra.trueSliceFilter L`. -/
lemma trueSliceFilter_def (L : Type*) :
    trueSliceFilter L = {p : Bool × L | p.1 = true} := rfl

/-- Membership in `PaperLib.BLAlgebra.trueSliceFilter L` holds if and only if the first coordinate
is `true`. -/
@[simp, grind =]
lemma mem_trueSliceFilter_iff {L : Type*} {p : Bool × L} :
    p ∈ trueSliceFilter L ↔ p.1 = true := Iff.rfl

/-- For every BL-algebra `L`, the slice `trueSliceFilter L = {true} × L` is a maximal filter of
`Bool × L`. -/
theorem isMaximalFilter_trueSliceFilter {L : Type*} [BLAlgebra L] :
    IsMaximalFilter (trueSliceFilter L) := by
  have hF : IsFilter (trueSliceFilter L) := by
    refine ⟨rfl, fun a b ha hb ↦ ?_, fun a b ha hab ↦ ?_⟩
    · change (a.1 && b.1) = true
      rw [ha, hb]
      rfl
    · have h1 : a.1 ≤ b.1 := hab.1
      rw [ha] at h1
      cases hb1 : b.1
      · rw [hb1] at h1
        exact absurd h1 (by decide)
      · exact hb1
  refine ⟨⟨hF, fun h ↦ Bool.false_ne_true h⟩,
    fun G hG hsub ↦ Set.Subset.antisymm (fun p hpG ↦ ?_) hsub⟩
  cases hp1 : p.1
  · exfalso
    have ht0 : ((true, (0 : L)) : Bool × L) ∈ G := hsub rfl
    have hprod : ((true, (0 : L)) : Bool × L) * p ∈ G := hG.isFilter.mul_mem ht0 hpG
    have hzero : ((true, (0 : L)) : Bool × L) * p = 0 :=
      _root_.Prod.ext (by change (true && p.1) = false; rw [hp1]; rfl) (zero_mul p.2)
    exact hG.zero_notMem (hzero ▸ hprod)
  · exact hp1

/-- Canonical hoop isomorphism between the `0`-free reduct `PaperLib.BLAlgebra.toBasicHoop L` of any
BL-algebra `L` and the `0`-free subreduct determined by the maximal filter `trueSliceFilter L` of
`Bool × L`. -/
@[expose]
def equivTrueSliceFilter (L : Type*) [BLAlgebra L] :
    @BasicHoop.Equiv L
      (IsFilter.toZeroFreeSubreduct (isMaximalFilter_trueSliceFilter (L := L)).isFilter)
      (BLAlgebra.toBasicHoop L) inferInstance :=
  @BasicHoop.Equiv.mk L
    (IsFilter.toZeroFreeSubreduct (isMaximalFilter_trueSliceFilter (L := L)).isFilter)
    (BLAlgebra.toBasicHoop L) inferInstance
    { toFun := fun a ↦ ⟨(true, a), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (_root_.Prod.ext p.2.symm rfl) }
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

lemma equivTrueSliceFilter_def (L : Type*) [BLAlgebra L] :
    equivTrueSliceFilter L =
      @BasicHoop.Equiv.mk L
        (IsFilter.toZeroFreeSubreduct (isMaximalFilter_trueSliceFilter (L := L)).isFilter)
        (BLAlgebra.toBasicHoop L) inferInstance
        { toFun := fun a ↦ ⟨(true, a), rfl⟩
          invFun := fun p ↦ p.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ Subtype.ext (_root_.Prod.ext p.2.symm rfl) }
        rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) := rfl

@[simp, grind =] lemma equivTrueSliceFilter_apply (L : Type*) [BLAlgebra L] (a : L) :
    equivTrueSliceFilter L a = ⟨(true, a), rfl⟩ := rfl

@[simp, grind =] lemma equivTrueSliceFilter_symm_apply (L : Type*) [BLAlgebra L]
    (p : IsFilter.toZeroFreeSubreduct (isMaximalFilter_trueSliceFilter (L := L)).isFilter) :
    (@BasicHoop.Equiv.symm L _ (BLAlgebra.toBasicHoop L) inferInstance
      (equivTrueSliceFilter L)) p = p.1.2 := rfl

end BLAlgebra

end SpecialAlgebrasMaximalFilters

section BasicHoopFilters

namespace BasicHoop

variable {H : Type*} [BasicHoop H]

/-- A subset `F` of a basic hoop `H` is a filter if `1 ∈ F`, `F` is closed under monoid
multiplication (`a ∈ F → b ∈ F → a * b ∈ F`), and `F` is upward closed
(`a ∈ F → a ≤ b → b ∈ F`). -/
@[expose]
def IsFilter (F : Set H) : Prop :=
  (1 : H) ∈ F ∧ (∀ ⦃a b : H⦄, a ∈ F → b ∈ F → a * b ∈ F) ∧ ∀ ⦃a b : H⦄, a ∈ F → a ≤ b → b ∈ F

@[grind =]
lemma isFilter_iff {F : Set H} :
    IsFilter F ↔ (1 : H) ∈ F ∧ (∀ ⦃a b : H⦄, a ∈ F → b ∈ F → a * b ∈ F) ∧
      ∀ ⦃a b : H⦄, a ∈ F → a ≤ b → b ∈ F := Iff.rfl

lemma IsFilter.one_mem {F : Set H} (hF : IsFilter F) : (1 : H) ∈ F := hF.1

lemma IsFilter.mul_mem {F : Set H} (hF : IsFilter F) {a b : H} (ha : a ∈ F) (hb : b ∈ F) :
    a * b ∈ F := hF.2.1 ha hb

lemma IsFilter.mem_of_le {F : Set H} (hF : IsFilter F) {a b : H} (ha : a ∈ F) (hab : a ≤ b) :
    b ∈ F := hF.2.2 ha hab

lemma IsFilter.mp {F : Set H} (hF : IsFilter F) {a b : H} (ha : a ∈ F) (hab : a ↠ b ∈ F) :
    b ∈ F := hF.mem_of_le (hF.mul_mem ha hab) (mul_resid_le a b)

/-- Every filter of a basic hoop is closed under lattice meet `⊓`. -/
theorem IsFilter.inf_mem {F : Set H} (hF : IsFilter F) {a b : H} (ha : a ∈ F) (hb : b ∈ F) :
    a ⊓ b ∈ F := hF.mem_of_le (hF.mul_mem ha hb) (mul_le_inf a b)

/-- In a filter `F` of a basic hoop, if `a ∈ F`, then `b ↠ a ∈ F` for every `b ∈ H`. -/
theorem IsFilter.resid_mem_of_mem {F : Set H} (hF : IsFilter F) {a : H} (ha : a ∈ F) (b : H) :
    b ↠ a ∈ F := hF.mem_of_le ha (le_resid a b)

/-- Every filter of a basic hoop is closed under natural-number powers `a ^ n`. -/
theorem IsFilter.pow_mem {F : Set H} (hF : IsFilter F) {a : H} (ha : a ∈ F) :
    ∀ n : ℕ, a ^ n ∈ F
  | 0 => by rw [pow_zero]; exact hF.one_mem
  | n + 1 => by rw [pow_succ]; exact hF.mul_mem (hF.pow_mem ha n) ha

/-- Every filter of a basic hoop is closed under finite list products. -/
theorem IsFilter.list_prod_mem {F : Set H} (hF : IsFilter F) {l : List H}
    (hl : ∀ x ∈ l, x ∈ F) : l.prod ∈ F := by
  induction l with
  | nil => exact hF.one_mem
  | cons x xs ih =>
    rw [List.prod_cons]
    exact hF.mul_mem (hl x List.mem_cons_self) (ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- A subset `F` of a basic hoop `H` is a deductive filter if `1 ∈ F` and `F` is closed under
modus ponens (`a ∈ F → a ↠ b ∈ F → b ∈ F`). -/
@[expose]
def IsDeductiveFilter (F : Set H) : Prop :=
  (1 : H) ∈ F ∧ ∀ ⦃a b : H⦄, a ∈ F → a ↠ b ∈ F → b ∈ F

@[grind =]
lemma isDeductiveFilter_iff {F : Set H} :
    IsDeductiveFilter F ↔ (1 : H) ∈ F ∧ ∀ ⦃a b : H⦄, a ∈ F → a ↠ b ∈ F → b ∈ F := Iff.rfl

lemma IsDeductiveFilter.one_mem {F : Set H} (hF : IsDeductiveFilter F) : (1 : H) ∈ F := hF.1

lemma IsDeductiveFilter.mp {F : Set H} (hF : IsDeductiveFilter F) {a b : H} (ha : a ∈ F)
    (hab : a ↠ b ∈ F) : b ∈ F := hF.2 ha hab

/-- A subset `F` of a basic hoop `H` is a filter if and only if it is a deductive filter. -/
theorem isFilter_iff_isDeductiveFilter {F : Set H} : IsFilter F ↔ IsDeductiveFilter F := by
  refine ⟨fun hF ↦ ⟨hF.one_mem, fun _ _ ha hab ↦ hF.mp ha hab⟩, fun ⟨h1, hmp⟩ ↦ ⟨h1, ?_, ?_⟩⟩
  · intro a b ha hb
    have hup : ∀ ⦃x y : H⦄, x ∈ F → x ≤ y → y ∈ F := fun x y hx hxy ↦
      hmp hx ((le_iff_resid_eq_one.mp hxy).symm ▸ h1)
    exact hmp ha (hup hb (le_resid_mul' b a))
  · exact fun _ _ ha hab ↦ hmp ha ((le_iff_resid_eq_one.mp hab).symm ▸ h1)

/-- Every filter `F` of a basic hoop `H` forms a subhoop `Subhoop H`. -/
@[expose]
def IsFilter.toSubhoop {F : Set H} (hF : IsFilter F) : Subhoop H where
  carrier := F
  one_mem' := hF.one_mem
  mul_mem' ha hb := hF.mul_mem ha hb
  resid_mem' _ hb := hF.resid_mem_of_mem hb _

lemma IsFilter.toSubhoop_def {F : Set H} (hF : IsFilter F) :
    hF.toSubhoop =
      ⟨F, hF.one_mem, fun ha hb ↦ hF.mul_mem ha hb, fun _ hb ↦ hF.resid_mem_of_mem hb _⟩ := rfl

@[simp, grind =] lemma IsFilter.mem_toSubhoop_iff {F : Set H} (hF : IsFilter F) {x : H} :
    x ∈ hF.toSubhoop ↔ x ∈ F := Iff.rfl

@[simp, grind =] lemma IsFilter.coe_toSubhoop {F : Set H} (hF : IsFilter F) :
    (hF.toSubhoop : Set H) = F := rfl

/-- The filter of a basic hoop `H` generated by a subset `X ⊆ H`. -/
@[expose]
def filterGen (X : Set H) : Set H :=
  {a : H | ∃ l : List H, (∀ x ∈ l, x ∈ X) ∧ l.prod ≤ a}

lemma filterGen_def (X : Set H) :
    filterGen X = {a : H | ∃ l : List H, (∀ x ∈ l, x ∈ X) ∧ l.prod ≤ a} := rfl

@[grind =] lemma mem_filterGen_iff {X : Set H} {a : H} :
    a ∈ filterGen X ↔ ∃ l : List H, (∀ x ∈ l, x ∈ X) ∧ l.prod ≤ a := Iff.rfl

/-- Every subset `X` of a basic hoop is contained in `PaperLib.BasicHoop.filterGen X`. -/
theorem subset_filterGen (X : Set H) : X ⊆ filterGen X := fun x hx ↦
  ⟨[x], fun y hy ↦ by rw [List.mem_singleton.mp hy]; exact hx, by simp⟩

/-- For every subset `X` of a basic hoop, `PaperLib.BasicHoop.filterGen X` is a filter. -/
theorem isFilter_filterGen (X : Set H) : IsFilter (filterGen X) := by
  refine ⟨⟨[], by simp, by simp⟩, ?_, fun _ _ ⟨l, hl, hle⟩ hab ↦ ⟨l, hl, le_trans hle hab⟩⟩
  rintro a b ⟨l₁, hl₁, hle₁⟩ ⟨l₂, hl₂, hle₂⟩
  refine ⟨l₁ ++ l₂, fun x hx ↦ ?_, by rw [List.prod_append]; exact mul_le_mul hle₁ hle₂⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hl₁ x hx
  · exact hl₂ x hx

/-- A basic-hoop filter `F` contains `PaperLib.BasicHoop.filterGen X` if and only if `F` contains
`X`. -/
theorem filterGen_subset_iff {X F : Set H} (hF : IsFilter F) : filterGen X ⊆ F ↔ X ⊆ F :=
  ⟨(subset_filterGen X).trans, fun hXF _ ⟨_, hl, hle⟩ ↦
    hF.mem_of_le (hF.list_prod_mem fun x hx ↦ hXF (hl x hx)) hle⟩

/-- `PaperLib.BasicHoop.filterGen X` is the intersection of all basic-hoop filters containing
`X`. -/
theorem filterGen_eq_sInter (X : Set H) :
    filterGen X = ⋂₀ {F : Set H | IsFilter F ∧ X ⊆ F} :=
  Set.Subset.antisymm (fun _ ha _ ⟨hF, hXF⟩ ↦ (filterGen_subset_iff hF).mpr hXF ha)
    (fun _ ha ↦ ha (filterGen X) ⟨isFilter_filterGen X, subset_filterGen X⟩)

/-- Filter generation on basic hoops is monotone with respect to set inclusion. -/
theorem filterGen_mono {X Y : Set H} (hXY : X ⊆ Y) : filterGen X ⊆ filterGen Y :=
  (filterGen_subset_iff (isFilter_filterGen Y)).mpr (hXY.trans (subset_filterGen Y))

/-- Every filter `F` of a basic hoop equals the filter it generates: `filterGen F = F`. -/
theorem IsFilter.filterGen_eq {F : Set H} (hF : IsFilter F) : filterGen F = F :=
  Set.Subset.antisymm ((filterGen_subset_iff hF).mpr Set.Subset.rfl) (subset_filterGen F)

end BasicHoop

namespace BLAlgebra

/-- Filter compatibility bridge: a subset `F` of a BL-algebra `L` is a `BLAlgebra` filter if and
only if it is a `BasicHoop` filter of `PaperLib.BLAlgebra.toBasicHoop L`. -/
theorem isFilter_iff_basicHoop_isFilter {L : Type*} [BLAlgebra L] {F : Set L} :
    BLAlgebra.IsFilter F ↔ @BasicHoop.IsFilter L (BLAlgebra.toBasicHoop L) F := Iff.rfl

end BLAlgebra

end BasicHoopFilters

section NonVacuityWitnesses

namespace BLAlgebra

/-- Concrete maximal filter witness on `Bool`: `{true}` is a maximal filter of `Bool`. -/
theorem isMaximalFilter_singleton_true : IsMaximalFilter ({true} : Set Bool) := by
  refine ⟨isProperFilter_singleton_one, fun G hG hsub ↦ Set.Subset.antisymm (fun x hxG ↦ ?_) hsub⟩
  cases x with
  | false => exact False.elim (hG.zero_notMem hxG)
  | true => rfl

/-- Concrete maximal filter witness on `Bool × TAlgebra TNorm.godel`: `trueSliceFilter` is a
maximal filter strictly between `{1}` and `Set.univ`. -/
theorem isMaximalFilter_trueSliceFilter_godel :
    IsMaximalFilter (trueSliceFilter (TAlgebra TNorm.godel)) ∧
      ((true, (0 : TAlgebra TNorm.godel)) : Bool × TAlgebra TNorm.godel) ∈
        trueSliceFilter (TAlgebra TNorm.godel) ∧
      ((true, (0 : TAlgebra TNorm.godel)) : Bool × TAlgebra TNorm.godel) ≠ 1 ∧
      ((false, (1 : TAlgebra TNorm.godel)) : Bool × TAlgebra TNorm.godel) ∉
        trueSliceFilter (TAlgebra TNorm.godel) :=
  ⟨isMaximalFilter_trueSliceFilter, rfl,
    fun h ↦ zero_ne_one_of_nontrivial (congrArg _root_.Prod.snd h), fun h ↦ Bool.false_ne_true h⟩

end BLAlgebra

namespace BasicHoop.Lifting

/-- Concrete maximal filter and nontrivial radical witness on
`Lifting ResiduatedLattice.NonposIntRL`: the nonzero locus `rangeSubreduct NonposIntRL` is a
maximal filter coinciding with the radical and strictly containing `{1}`. -/
theorem isMaximalFilter_and_radical_nonposIntRL :
    BLAlgebra.IsMaximalFilter
        (rangeSubreduct _root_.ResiduatedLattice.NonposIntRL :
          Set (Lifting _root_.ResiduatedLattice.NonposIntRL)) ∧
      BLAlgebra.radical (Lifting _root_.ResiduatedLattice.NonposIntRL) =
        (rangeSubreduct _root_.ResiduatedLattice.NonposIntRL :
          Set (Lifting _root_.ResiduatedLattice.NonposIntRL)) ∧
      ∃ x : Lifting _root_.ResiduatedLattice.NonposIntRL,
        x ∈ BLAlgebra.radical (Lifting _root_.ResiduatedLattice.NonposIntRL) ∧ x ≠ 1 := by
  let a : _root_.ResiduatedLattice.NonposIntRL := ⟨-1, by decide⟩
  refine ⟨isMaximalFilter_rangeSubreduct, radical_eq_rangeSubreduct, of a, ?_, ?_⟩
  · rw [radical_eq_rangeSubreduct, SetLike.mem_coe, mem_rangeSubreduct_iff]
    exact of_ne_zero a
  · rw [← of_one, ne_eq, of_eq_of_iff]
    intro h
    exact absurd (congrArg Subtype.val h) (by decide)

end BasicHoop.Lifting

end NonVacuityWitnesses

end PaperLib
