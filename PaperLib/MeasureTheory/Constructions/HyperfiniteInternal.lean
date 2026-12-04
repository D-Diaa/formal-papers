module

public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Sequential Ultrapowers, Hyperfinite Internal Sets, and Countable Saturation

This module develops the sequential ultrapower construction along `Filter.hyperfilter ℕ` for
arbitrary types `Hyperext X := Filter.Germ (Filter.hyperfilter ℕ) X` and hypernatural numbers
`Hypernat := Filter.Germ (Filter.hyperfilter ℕ) ℕ`, together with infinitesimal and infinite
hyperreals, internal sets, hyperfinite sets, well-defined internal cardinality, countable
saturation, and internal extrema and overflow/underflow principles on `Hypernat`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
without extra axioms or megatheorems.

## Main declarations

- Infinitesimal and infinite hyperreals: `Hyperreal.IsInfinitesimal`, `Hyperreal.IsInfinite`,
  `Hyperreal.isInfinitesimal_iff_mk_pos`, `Hyperreal.isInfinite_iff_mk_neg`,
  `Hyperreal.stdPart_eq_zero_of_isInfinitesimal`, `Hyperreal.isInfinitesimal_iff_stdPart_eq_zero`,
  `Hyperreal.IsInfinite.inv_isInfinitesimal`, `Hyperreal.IsInfinitesimal.add`,
  `Hyperreal.IsInfinitesimal.mul_of_not_isInfinite`, `Hyperreal.isInfinitesimal_sub_stdPart`.
- Sequential ultrapowers and internal sets: `MeasureTheory.HyperfiniteLoeb.Hyperext`,
  `MeasureTheory.HyperfiniteLoeb.Hypernat`, `MeasureTheory.HyperfiniteLoeb.Hyperext.ofSeq`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.coe`, `MeasureTheory.HyperfiniteLoeb.Hyperext.liftSeqMap`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.liftSeqEquiv`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.internalSet`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.IsInternal`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.eq_coe_of_mem_internalSet_const_finset`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.prodEquiv`.
- Hyperfinite sets and internal cardinality:
  `MeasureTheory.HyperfiniteLoeb.Hyperext.hyperfiniteSet`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.IsHyperfinite`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.internalCard`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.internalCard_union_add_inter`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.internalCard_image_of_injOn`,
  `MeasureTheory.HyperfiniteLoeb.Hyperext.internalCard_image_liftSeqEquiv`.
- Countable saturation: `MeasureTheory.HyperfiniteLoeb.exists_mem_iInter_of_isInternal`,
  `MeasureTheory.HyperfiniteLoeb.exists_mem_iInter_of_isHyperfinite_antitone`.
- Hypernatural infinitude, extrema, and overflow/underflow:
  `MeasureTheory.HyperfiniteLoeb.Hypernat.IsInfinite`,
  `MeasureTheory.HyperfiniteLoeb.Hypernat.isInfinite_or_exists_natCast`,
  `MeasureTheory.HyperfiniteLoeb.Hypernat.toHyperreal`,
  `MeasureTheory.HyperfiniteLoeb.Hypernat.exists_isLeast_of_isInternal`,
  `MeasureTheory.HyperfiniteLoeb.Hypernat.exists_isGreatest_of_isInternal_bddAbove`,
  `MeasureTheory.HyperfiniteLoeb.Hypernat.exists_nat_upper_bound_of_not_isInfinite`,
  `MeasureTheory.HyperfiniteLoeb.Hypernat.exists_nat_of_forall_isInfinite_mem`.
- Non-vacuity and sharpness witnesses:
  `MeasureTheory.HyperfiniteLoeb.hypernat_saturation_and_least_witness`,
  `MeasureTheory.HyperfiniteLoeb.exists_external_subset_hypernat`.
-/

public section

open Filter Set

/-! ### Infinitesimal and infinite hyperreals -/

namespace Hyperreal

/-- A hyperreal number `x` is infinitesimal if `|x| < δ` for every positive standard real `δ`. -/
def IsInfinitesimal (x : ℝ*) : Prop :=
  ∀ δ : ℝ, 0 < δ → |x| < (δ : ℝ*)

/-- A hyperreal number `x` is infinite if `(r : ℝ*) < |x|` for every standard real `r`. -/
def IsInfinite (x : ℝ*) : Prop :=
  ∀ r : ℝ, (r : ℝ*) < |x|

theorem isInfinitesimal_def (x : ℝ*) :
    IsInfinitesimal x ↔ ∀ δ : ℝ, 0 < δ → |x| < (δ : ℝ*) := Iff.rfl

theorem isInfinite_def (x : ℝ*) :
    IsInfinite x ↔ ∀ r : ℝ, (r : ℝ*) < |x| := Iff.rfl

/-- Characterization of infinitesimal hyperreals via positive Archimedean class. -/
theorem isInfinitesimal_iff_mk_pos {x : ℝ*} :
    IsInfinitesimal x ↔ 0 < ArchimedeanClass.mk x := by
  constructor
  · intro hx
    rw [← ArchimedeanClass.mk_one (R := ℝ*), ArchimedeanClass.mk_lt_mk]
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hnpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hlt : |x| < ((n : ℝ)⁻¹ : ℝ*) := hx _ hnpos
      have hn' : (0 : ℝ*) < (n : ℝ*) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hmul : (n : ℝ*) * |x| < (n : ℝ*) * ((n : ℝ)⁻¹ : ℝ*) :=
        mul_lt_mul_of_pos_left hlt hn'
      have hinv : (n : ℝ*) * ((n : ℝ)⁻¹ : ℝ*) = 1 := by
        have hn_cast : ((n : ℝ) : ℝ*) = (n : ℝ*) :=
          Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ rfl)
        rw [← hn_cast]
        exact mul_inv_cancel₀ (by exact_mod_cast hn_ne)
      rw [hinv] at hmul
      simpa [nsmul_eq_mul] using hmul
  · intro hmk δ hδ
    have hmk' : 0 < ArchimedeanClass.mk |x| := by rwa [ArchimedeanClass.mk_abs]
    simpa using ArchimedeanClass.lt_of_pos_of_archimedean Hyperreal.coeRingHom hmk' hδ

/-- Characterization of infinite hyperreals via negative Archimedean class. -/
theorem isInfinite_iff_mk_neg {x : ℝ*} :
    IsInfinite x ↔ ArchimedeanClass.mk x < 0 := by
  constructor
  · intro hx
    rw [← ArchimedeanClass.mk_one (R := ℝ*), ArchimedeanClass.mk_lt_mk]
    intro n
    have h : ((n : ℝ) : ℝ*) < |x| := hx n
    have hn : ((n : ℝ) : ℝ*) = (n : ℝ*) := map_natCast Hyperreal.coeRingHom n
    rw [hn] at h
    simpa [nsmul_eq_mul] using h
  · intro hmk r
    by_cases hr : r ≤ 0
    · have hxne : x ≠ 0 := by
        intro h0
        rw [h0, ArchimedeanClass.mk_zero] at hmk
        exact hmk.not_ge le_top
      exact (Hyperreal.coe_le_coe.mpr hr).trans_lt (by simpa using abs_pos.mpr hxne)
    · push Not at hr
      have hr' : ArchimedeanClass.mk (r : ℝ*) = 0 := Hyperreal.archimedeanClassMk_coe hr.ne'
      have hlt : ArchimedeanClass.mk |x| < ArchimedeanClass.mk (r : ℝ*) := by
        rw [ArchimedeanClass.mk_abs, hr']
        exact hmk
      exact ArchimedeanClass.lt_of_mk_lt_mk_of_nonneg hlt (abs_nonneg x)

private lemma mk_nonneg_of_not_isInfinite {x : ℝ*} (hfin : ¬ IsInfinite x) :
    0 ≤ ArchimedeanClass.mk x := by
  by_contra hlt
  push Not at hlt
  exact hfin (isInfinite_iff_mk_neg.mpr hlt)

/-- Infinitesimal hyperreals have standard part `0`. -/
theorem stdPart_eq_zero_of_isInfinitesimal {x : ℝ*} (hx : IsInfinitesimal x) :
    ArchimedeanClass.stdPart x = 0 :=
  ArchimedeanClass.stdPart_eq_zero.mpr (isInfinitesimal_iff_mk_pos.mp hx).ne'

/-- A finite (non-infinite) hyperreal is infinitesimal iff its standard part is `0`. -/
theorem isInfinitesimal_iff_stdPart_eq_zero {x : ℝ*} (hfin : ¬ IsInfinite x) :
    IsInfinitesimal x ↔ ArchimedeanClass.stdPart x = 0 := by
  rw [isInfinitesimal_iff_mk_pos, ArchimedeanClass.stdPart_eq_zero]
  have hge := mk_nonneg_of_not_isInfinite hfin
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne hge hne.symm⟩

/-- Zero is infinitesimal. -/
@[simp]
theorem isInfinitesimal_zero : IsInfinitesimal 0 := by
  intro δ hδ
  simpa using Hyperreal.coe_pos.mpr hδ

/-- The reciprocal of an infinite hyperreal is infinitesimal. -/
theorem IsInfinite.inv_isInfinitesimal {x : ℝ*} (hx : IsInfinite x) :
    IsInfinitesimal x⁻¹ := by
  intro δ hδ
  have hδ' : (0 : ℝ*) < (δ : ℝ*) := Hyperreal.coe_pos.mpr hδ
  have hinv_pos : (0 : ℝ*) < ((δ⁻¹ : ℝ) : ℝ*) := Hyperreal.coe_pos.mpr (inv_pos.mpr hδ)
  have hlt : ((δ⁻¹ : ℝ) : ℝ*) < |x| := hx δ⁻¹
  have hx_pos : 0 < |x| := hinv_pos.trans hlt
  have hprod : 1 < (δ : ℝ*) * |x| := by
    have hmul : (δ : ℝ*) * ((δ⁻¹ : ℝ) : ℝ*) < (δ : ℝ*) * |x| := mul_lt_mul_of_pos_left hlt hδ'
    have hcancel : (δ : ℝ*) * ((δ⁻¹ : ℝ) : ℝ*) = 1 := by
      rw [← Hyperreal.coe_mul, mul_inv_cancel₀ hδ.ne', Hyperreal.coe_one]
    rwa [hcancel] at hmul
  rw [abs_inv]
  have hinv_lt : 1 * |x|⁻¹ < ((δ : ℝ*) * |x|) * |x|⁻¹ :=
    mul_lt_mul_of_pos_right hprod (inv_pos.mpr hx_pos)
  rwa [one_mul, mul_inv_cancel_right₀ hx_pos.ne'] at hinv_lt

/-- Standard part of an infinite hyperreal is `0` (totalized default). -/
theorem IsInfinite.stdPart_eq_zero {x : ℝ*} (hx : IsInfinite x) :
    ArchimedeanClass.stdPart x = 0 :=
  ArchimedeanClass.stdPart_eq_zero.mpr (isInfinite_iff_mk_neg.mp hx).ne

/-- Negation preserves infinitesimals. -/
theorem IsInfinitesimal.neg {x : ℝ*} (hx : IsInfinitesimal x) : IsInfinitesimal (-x) := by
  intro δ hδ
  rw [abs_neg]
  exact hx δ hδ

@[simp]
theorem isInfinitesimal_neg {x : ℝ*} : IsInfinitesimal (-x) ↔ IsInfinitesimal x :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, IsInfinitesimal.neg⟩

/-- Sums of infinitesimals are infinitesimal. -/
theorem IsInfinitesimal.add {x y : ℝ*} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x + y) := by
  intro δ hδ
  have h2 : 0 < δ / 2 := half_pos hδ
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ < ((δ / 2 : ℝ) : ℝ*) + ((δ / 2 : ℝ) : ℝ*) := add_lt_add (hx _ h2) (hy _ h2)
    _ = (δ : ℝ*) := by rw [← Hyperreal.coe_add, add_halves]

/-- Differences of infinitesimals are infinitesimal. -/
theorem IsInfinitesimal.sub {x y : ℝ*} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Absolute value preserves infinitesimals. -/
theorem IsInfinitesimal.abs {x : ℝ*} (hx : IsInfinitesimal x) : IsInfinitesimal |x| := by
  intro δ hδ
  rw [abs_abs]
  exact hx δ hδ

@[simp]
theorem isInfinitesimal_abs {x : ℝ*} : IsInfinitesimal |x| ↔ IsInfinitesimal x :=
  ⟨fun h δ hδ ↦ by simpa only [abs_abs] using h δ hδ, IsInfinitesimal.abs⟩

/-- Any hyperreal dominated in absolute value by an infinitesimal is infinitesimal. -/
theorem IsInfinitesimal.of_abs_le {x y : ℝ*} (hle : |y| ≤ |x|) (hx : IsInfinitesimal x) :
    IsInfinitesimal y :=
  fun δ hδ ↦ hle.trans_lt (hx δ hδ)

/-- No standard real number is infinite in `ℝ*`. -/
@[simp]
theorem not_isInfinite_coe (r : ℝ) : ¬ IsInfinite (r : ℝ*) := by
  intro h
  have hlt := h |r|
  rw [Hyperreal.coe_abs] at hlt
  exact lt_irrefl _ hlt

/-- Any hyperreal bounded in absolute value by a standard real is not infinite. -/
theorem not_isInfinite_of_le_coe {x : ℝ*} {r : ℝ} (hle : |x| ≤ (r : ℝ*)) : ¬ IsInfinite x :=
  fun hx ↦ (hx r).not_ge hle

/-- The product of an infinitesimal hyperreal with a finite (non-infinite) hyperreal is
infinitesimal. -/
theorem IsInfinitesimal.mul_of_not_isInfinite {x y : ℝ*}
    (hx : IsInfinitesimal x) (hy : ¬ IsInfinite y) :
    IsInfinitesimal (x * y) := by
  rw [isInfinite_def] at hy
  push Not at hy
  rcases hy with ⟨r, hr⟩
  let M : ℝ := max r 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hM_pos' : (0 : ℝ*) < (M : ℝ*) := Hyperreal.coe_pos.mpr hM_pos
  have hyM : |y| ≤ (M : ℝ*) := hr.trans (Hyperreal.coe_le_coe.mpr (le_max_left r 1))
  intro δ hδ
  have hlt : |x| < ((δ / M : ℝ) : ℝ*) := hx (δ / M) (div_pos hδ hM_pos)
  calc |x * y| = |x| * |y| := abs_mul x y
    _ ≤ |x| * (M : ℝ*) := mul_le_mul_of_nonneg_left hyM (abs_nonneg x)
    _ < ((δ / M : ℝ) : ℝ*) * (M : ℝ*) := mul_lt_mul_of_pos_right hlt hM_pos'
    _ = (δ : ℝ*) := by rw [← Hyperreal.coe_mul, div_mul_cancel₀ δ hM_pos.ne']

/-- Every finite (non-infinite) hyperreal differs from its standard part by an infinitesimal. -/
theorem isInfinitesimal_sub_stdPart {x : ℝ*} (hx : ¬ IsInfinite x) :
    IsInfinitesimal (x - (ArchimedeanClass.stdPart x : ℝ*)) :=
  isInfinitesimal_iff_mk_pos.mpr
    (ArchimedeanClass.mk_sub_stdPart_pos Hyperreal.coeRingHom (mk_nonneg_of_not_isInfinite hx))

end Hyperreal

/-! ### Sequential ultrapowers, internal sets, and hyperfinite sets -/

namespace MeasureTheory.HyperfiniteLoeb

/-- The sequential ultrapower (nonstandard extension) of `X` along `Filter.hyperfilter ℕ`. -/
abbrev Hyperext (X : Type*) : Type _ :=
  Filter.Germ (hyperfilter ℕ : Filter ℕ) X

/-- The sequential hypernatural numbers along `Filter.hyperfilter ℕ`. -/
abbrev Hypernat : Type :=
  Filter.Germ (hyperfilter ℕ : Filter ℕ) ℕ

namespace Hyperext

/-- Construct an element of `Hyperext X` from a sequence `ℕ → X`. -/
noncomputable def ofSeq {X : Type*} (f : ℕ → X) : Hyperext X :=
  (f : Filter.Germ (hyperfilter ℕ : Filter ℕ) X)

/-- The canonical diagonal embedding of `X` into `Hyperext X`. -/
noncomputable def coe {X : Type*} (x : X) : Hyperext X :=
  Filter.Germ.const x

theorem ofSeq_def {X : Type*} (f : ℕ → X) :
    ofSeq f = (f : Filter.Germ (hyperfilter ℕ : Filter ℕ) X) := by
  unfold ofSeq; rfl

theorem coe_def {X : Type*} (x : X) :
    coe x = Filter.Germ.const x := by
  unfold coe; rfl

@[simp]
theorem ofSeq_const {X : Type*} (x : X) :
    ofSeq (fun _ ↦ x) = coe x := by
  rw [ofSeq_def, coe_def]; rfl

theorem ofSeq_surjective {X : Type*} : Function.Surjective (@ofSeq X) :=
  fun x ↦ Quot.exists_rep x

theorem ofSeq_eq_ofSeq {X : Type*} {f g : ℕ → X} :
    ofSeq f = ofSeq g ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = g n := by
  rw [ofSeq_def, ofSeq_def, Filter.Germ.coe_eq]
  rfl

@[simp]
theorem coe_inj {X : Type*} {x y : X} : coe x = coe y ↔ x = y := by
  rw [coe_def, coe_def, Filter.Germ.const_inj]

/-- Lift an index-dependent predicate `P : ℕ → X → Prop` to `Hyperext X`. -/
def liftSeqPred {X : Type*} (P : ℕ → X → Prop) (x : Hyperext X) : Prop :=
  Filter.Germ.liftOn x (fun f ↦ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P n (f n)) fun _ _ h ↦
    propext <| Filter.eventually_congr <| h.mono fun _ hn ↦ hn ▸ Iff.rfl

theorem liftSeqPred_def {X : Type*} (P : ℕ → X → Prop) (x : Hyperext X) :
    liftSeqPred P x =
      Filter.Germ.liftOn x (fun f ↦ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P n (f n))
        (fun _ _ h ↦ propext <| Filter.eventually_congr <| h.mono fun _ hn ↦ hn ▸ Iff.rfl) := by
  unfold liftSeqPred; rfl

@[simp]
theorem liftSeqPred_ofSeq {X : Type*} (P : ℕ → X → Prop) (f : ℕ → X) :
    liftSeqPred P (ofSeq f) ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P n (f n) := by
  rw [ofSeq_def, liftSeqPred_def]; rfl

/-- Lift a sequence of functions `g : ℕ → X → Y` coordinatewise to `Hyperext X → Hyperext Y`. -/
noncomputable def liftSeqMap {X Y : Type*} (g : ℕ → X → Y) (x : Hyperext X) : Hyperext Y :=
  Filter.Germ.liftOn x (fun f ↦ ofSeq (fun n ↦ g n (f n))) fun _ _ h ↦
    ofSeq_eq_ofSeq.mpr (h.mono fun n hn ↦ congrArg (g n) hn)

theorem liftSeqMap_def {X Y : Type*} (g : ℕ → X → Y) (x : Hyperext X) :
    liftSeqMap g x =
      Filter.Germ.liftOn x (fun f ↦ ofSeq (fun n ↦ g n (f n)))
        (fun _ _ h ↦ ofSeq_eq_ofSeq.mpr (h.mono fun n hn ↦ congrArg (g n) hn)) := by
  unfold liftSeqMap; rfl

@[simp]
theorem liftSeqMap_ofSeq {X Y : Type*} (g : ℕ → X → Y) (f : ℕ → X) :
    liftSeqMap g (ofSeq f) = ofSeq (fun n ↦ g n (f n)) := by
  rw [ofSeq_def, liftSeqMap_def]; rfl

/-- Lift a sequence of equivalences `e : ℕ → X ≃ Y` coordinatewise to `Hyperext X ≃ Hyperext Y`. -/
noncomputable def liftSeqEquiv {X Y : Type*} (e : ℕ → X ≃ Y) : Hyperext X ≃ Hyperext Y where
  toFun := liftSeqMap (fun n ↦ e n)
  invFun := liftSeqMap (fun n ↦ (e n).symm)
  left_inv x := by
    rcases ofSeq_surjective x with ⟨f, rfl⟩
    simp
  right_inv y := by
    rcases ofSeq_surjective y with ⟨g, rfl⟩
    simp

@[simp]
theorem liftSeqEquiv_ofSeq {X Y : Type*} (e : ℕ → X ≃ Y) (f : ℕ → X) :
    liftSeqEquiv e (ofSeq f) = ofSeq (fun n ↦ e n (f n)) := by
  unfold liftSeqEquiv; simp

@[simp]
theorem liftSeqEquiv_symm {X Y : Type*} (e : ℕ → X ≃ Y) :
    (liftSeqEquiv e).symm = liftSeqEquiv (fun n ↦ (e n).symm) := by
  unfold liftSeqEquiv; rfl

/-- Internal set represented by a sequence of sets `S : ℕ → Set X`. -/
def internalSet {X : Type*} (S : ℕ → Set X) : Set (Hyperext X) :=
  {x | liftSeqPred (fun n a ↦ a ∈ S n) x}

theorem internalSet_def {X : Type*} (S : ℕ → Set X) :
    internalSet S = {x | liftSeqPred (fun n a ↦ a ∈ S n) x} := by
  unfold internalSet; rfl

@[simp]
theorem mem_internalSet_ofSeq {X : Type*} (S : ℕ → Set X) (f : ℕ → X) :
    ofSeq f ∈ internalSet S ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ∈ S n := by
  rw [internalSet_def, Set.mem_ofPred_eq, liftSeqPred_ofSeq]

@[simp]
theorem mem_internalSet_coe {X : Type*} (S : ℕ → Set X) (x : X) :
    coe x ∈ internalSet S ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x ∈ S n := by
  rw [← ofSeq_const, mem_internalSet_ofSeq]

/-- Every element of a constant finite internal set `internalSet (fun _ ↦ F)` is standard. -/
theorem eq_coe_of_mem_internalSet_const_finset {X : Type*} (F : Finset X) {x : Hyperext X}
    (hx : x ∈ internalSet (fun _ ↦ (F : Set X))) :
    ∃ a ∈ F, x = coe a := by
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  rw [mem_internalSet_ofSeq] at hx
  by_contra hno
  push Not at hno
  have hnot : ∀ a ∈ (F : Set X), ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≠ a := by
    intro a ha
    have hne : ofSeq f ≠ ofSeq (fun _ ↦ a) := by simpa only [ofSeq_const] using hno a ha
    rw [ne_eq, ofSeq_eq_ofSeq] at hne
    exact ((hyperfilter ℕ).eventually_not).mpr hne
  have hall : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ (F : Set X), f n ≠ a :=
    (Filter.eventually_all_finite F.finite_toSet).mpr hnot
  have hbot : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), False :=
    (hx.and hall).mono fun n ⟨hfn, halln⟩ ↦ halln (f n) hfn rfl
  exact Filter.empty_notMem _ hbot

/-- Internal subsets of `Hyperext X`: sets of the form `internalSet S` for `S : ℕ → Set X`. -/
def IsInternal {X : Type*} (A : Set (Hyperext X)) : Prop :=
  ∃ S : ℕ → Set X, A = internalSet S

theorem isInternal_def {X : Type*} (A : Set (Hyperext X)) :
    IsInternal A ↔ ∃ S : ℕ → Set X, A = internalSet S := Iff.rfl

theorem isInternal_iff {X : Type*} {A : Set (Hyperext X)} :
    IsInternal A ↔
      ∃ S : ℕ → Set X,
        ∀ f : ℕ → X, ofSeq f ∈ A ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ∈ S n := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S, fun f ↦ mem_internalSet_ofSeq S f⟩
  · rintro ⟨S, hS⟩
    refine ⟨S, Set.ext fun x ↦ ?_⟩
    rcases ofSeq_surjective x with ⟨f, rfl⟩
    rw [mem_internalSet_ofSeq]
    exact hS f

theorem isInternal_internalSet {X : Type*} (S : ℕ → Set X) : IsInternal (internalSet S) :=
  ⟨S, rfl⟩

/-- Inclusion of internal sets is equivalent to `hyperfilter ℕ`-a.e. inclusion. -/
theorem internalSet_subset_iff {X : Type*} {S T : ℕ → Set X} :
    internalSet S ⊆ internalSet T ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), S n ⊆ T n := by
  constructor
  · intro hST
    by_contra hne
    have hnot : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (S n \ T n).Nonempty :=
      (((hyperfilter ℕ).eventually_not).mpr hne).mono fun _ hn ↦ Set.not_subset.mp hn
    have hX : Nonempty X := by
      let _ : (hyperfilter ℕ : Filter ℕ).NeBot := Ultrafilter.neBot (hyperfilter ℕ)
      rcases hnot.exists with ⟨_, a, _⟩
      exact ⟨a⟩
    classical
    let f : ℕ → X := fun n ↦
      if h : (S n \ T n).Nonempty then h.choose else Classical.arbitrary X
    have hfS : ofSeq f ∈ internalSet S := by
      rw [mem_internalSet_ofSeq]
      exact hnot.mono fun n hn ↦ by
        dsimp only [f]
        rw [dite_eq_left hn]
        exact hn.choose_spec.1
    have hfT : ofSeq f ∈ internalSet T := hST hfS
    rw [mem_internalSet_ofSeq] at hfT
    have hbot : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), False :=
      (hnot.and hfT).mono fun n ⟨hn, hfn⟩ ↦ by
        dsimp only [f] at hfn
        rw [dite_eq_left hn] at hfn
        exact hn.choose_spec.2 hfn
    exact Filter.empty_notMem _ hbot
  · intro h x hx
    rcases ofSeq_surjective x with ⟨f, rfl⟩
    rw [mem_internalSet_ofSeq] at hx ⊢
    exact (h.and hx).mono fun _ ⟨hsub, ha⟩ ↦ hsub ha

/-- Two sequences of sets represent the same internal set iff they agree `hyperfilter ℕ`-a.e. -/
theorem internalSet_eq_iff {X : Type*} {S T : ℕ → Set X} :
    internalSet S = internalSet T ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), S n = T n := by
  rw [Set.Subset.antisymm_iff, internalSet_subset_iff, internalSet_subset_iff,
    ← Filter.eventually_and]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ Set.Subset.antisymm_iff.symm)

/-- Nonemptiness of an internal set is equivalent to `hyperfilter ℕ`-a.e. nonemptiness. -/
theorem internalSet_nonempty_iff {X : Type*} {S : ℕ → Set X} :
    (internalSet S).Nonempty ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (S n).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    rcases ofSeq_surjective x with ⟨f, rfl⟩
    rw [mem_internalSet_ofSeq] at hx
    exact hx.mono fun _ hn ↦ ⟨_, hn⟩
  · intro h
    have hX : Nonempty X := by
      let _ : (hyperfilter ℕ : Filter ℕ).NeBot := Ultrafilter.neBot (hyperfilter ℕ)
      rcases h.exists with ⟨_, a, _⟩
      exact ⟨a⟩
    classical
    let f : ℕ → X := fun n ↦ if hn : (S n).Nonempty then hn.choose else Classical.arbitrary X
    refine ⟨ofSeq f, ?_⟩
    rw [mem_internalSet_ofSeq]
    exact h.mono fun n hn ↦ by
      dsimp only [f]
      rw [dite_eq_left hn]
      exact hn.choose_spec

theorem internalSet_empty {X : Type*} :
    internalSet (fun _ : ℕ ↦ (∅ : Set X)) = ∅ := by
  ext x
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  simp [(Ultrafilter.neBot (hyperfilter ℕ)).ne]

theorem internalSet_univ {X : Type*} :
    internalSet (fun _ : ℕ ↦ (Set.univ : Set X)) = Set.univ := by
  ext x
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  simp

theorem internalSet_compl {X : Type*} (S : ℕ → Set X) :
    (internalSet S)ᶜ = internalSet (fun n ↦ (S n)ᶜ) := by
  ext x
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  simp only [Set.mem_compl_iff, mem_internalSet_ofSeq]
  exact ((hyperfilter ℕ).eventually_not).symm

theorem internalSet_union {X : Type*} (S T : ℕ → Set X) :
    internalSet S ∪ internalSet T = internalSet (fun n ↦ S n ∪ T n) := by
  ext x
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  simp only [Set.mem_union, mem_internalSet_ofSeq]
  exact ((hyperfilter ℕ).eventually_or).symm

theorem internalSet_inter {X : Type*} (S T : ℕ → Set X) :
    internalSet S ∩ internalSet T = internalSet (fun n ↦ S n ∩ T n) := by
  ext x
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  simp only [Set.mem_inter_iff, mem_internalSet_ofSeq]
  exact Filter.eventually_and.symm

theorem internalSet_sdiff {X : Type*} (S T : ℕ → Set X) :
    internalSet S \ internalSet T = internalSet (fun n ↦ S n \ T n) := by
  rw [Set.sdiff_eq, internalSet_compl, internalSet_inter]
  rfl

/-- The empty set is internal. -/
theorem isInternal_empty {X : Type*} : IsInternal (∅ : Set (Hyperext X)) :=
  ⟨fun _ ↦ ∅, internalSet_empty.symm⟩

/-- `Set.univ` is internal. -/
theorem isInternal_univ {X : Type*} : IsInternal (Set.univ : Set (Hyperext X)) :=
  ⟨fun _ ↦ Set.univ, internalSet_univ.symm⟩

/-- Complements of internal sets are internal. -/
theorem IsInternal.compl {X : Type*} {A : Set (Hyperext X)} (hA : IsInternal A) :
    IsInternal Aᶜ := by
  rcases hA with ⟨S, rfl⟩
  exact ⟨fun n ↦ (S n)ᶜ, internalSet_compl S⟩

/-- Unions of internal sets are internal. -/
theorem IsInternal.union {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsInternal A) (hB : IsInternal B) : IsInternal (A ∪ B) := by
  rcases hA with ⟨S, rfl⟩
  rcases hB with ⟨T, rfl⟩
  exact ⟨fun n ↦ S n ∪ T n, internalSet_union S T⟩

/-- Intersections of internal sets are internal. -/
theorem IsInternal.inter {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsInternal A) (hB : IsInternal B) : IsInternal (A ∩ B) := by
  rcases hA with ⟨S, rfl⟩
  rcases hB with ⟨T, rfl⟩
  exact ⟨fun n ↦ S n ∩ T n, internalSet_inter S T⟩

/-- Set differences of internal sets are internal. -/
theorem IsInternal.sdiff {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsInternal A) (hB : IsInternal B) : IsInternal (A \ B) := by
  rcases hA with ⟨S, rfl⟩
  rcases hB with ⟨T, rfl⟩
  exact ⟨fun n ↦ S n \ T n, internalSet_sdiff S T⟩

/-- Finite unions of internal sets are internal. -/
theorem isInternal_biUnion_finset {X ι : Type*} (s : Finset ι)
    {A : ι → Set (Hyperext X)} (hA : ∀ i ∈ s, IsInternal (A i)) :
    IsInternal (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInternal_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Preimage of an internal set under `liftSeqMap g` is internal. -/
theorem IsInternal.preimage_liftSeqMap {X Y : Type*} (g : ℕ → X → Y) {A : Set (Hyperext Y)}
    (hA : IsInternal A) : IsInternal (liftSeqMap g ⁻¹' A) := by
  rcases hA with ⟨S, rfl⟩
  refine ⟨fun n ↦ g n ⁻¹' S n, Set.ext fun x ↦ ?_⟩
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  simp

/-- Preimage of an internal set under a lifted map `Filter.Germ.map g` is internal. -/
theorem IsInternal.preimage_map {X Y : Type*} (g : X → Y) {A : Set (Hyperext Y)}
    (hA : IsInternal A) : IsInternal (Filter.Germ.map g ⁻¹' A) := by
  have heq : Filter.Germ.map g = liftSeqMap (fun _ ↦ g) := by
    ext x
    rcases ofSeq_surjective x with ⟨f, rfl⟩
    rw [liftSeqMap_ofSeq, ofSeq_def, ofSeq_def]
    rfl
  rw [heq]
  exact hA.preimage_liftSeqMap (fun _ ↦ g)

/-- Canonical identification of `Hyperext (X × Y)` with `Hyperext X × Hyperext Y`. -/
noncomputable def prodEquiv {X Y : Type*} : Hyperext (X × Y) ≃ Hyperext X × Hyperext Y where
  toFun p := (p.map Prod.fst, p.map Prod.snd)
  invFun p := Filter.Germ.map₂ Prod.mk p.1 p.2
  left_inv p := by
    rcases ofSeq_surjective p with ⟨f, rfl⟩
    rw [ofSeq_def]; rfl
  right_inv p := by
    rcases p with ⟨x, y⟩
    rcases ofSeq_surjective x with ⟨fx, rfl⟩
    rcases ofSeq_surjective y with ⟨fy, rfl⟩
    rw [ofSeq_def, ofSeq_def]; rfl

@[simp]
theorem prodEquiv_ofSeq {X Y : Type*} (f : ℕ → X × Y) :
    prodEquiv (ofSeq f) = (ofSeq (fun n ↦ (f n).1), ofSeq (fun n ↦ (f n).2)) := by
  unfold prodEquiv; rw [ofSeq_def, ofSeq_def, ofSeq_def]; rfl

@[simp]
theorem prodEquiv_symm_ofSeq {X Y : Type*} (f : ℕ → X) (g : ℕ → Y) :
    prodEquiv.symm (ofSeq f, ofSeq g) = ofSeq (fun n ↦ (f n, g n)) := by
  unfold prodEquiv; rw [ofSeq_def, ofSeq_def, ofSeq_def]; rfl

/-- Product of internal sets (viewed in `Hyperext (X × Y)`) is internal. -/
theorem IsInternal.prod {X Y : Type*} {A : Set (Hyperext X)} {B : Set (Hyperext Y)}
    (hA : IsInternal A) (hB : IsInternal B) :
    IsInternal (prodEquiv ⁻¹' (A ×ˢ B)) := by
  rcases hA with ⟨S, rfl⟩
  rcases hB with ⟨T, rfl⟩
  refine ⟨fun n ↦ S n ×ˢ T n, Set.ext fun p ↦ ?_⟩
  rcases ofSeq_surjective p with ⟨f, rfl⟩
  simp only [Set.mem_preimage, Set.mem_prod, prodEquiv_ofSeq, mem_internalSet_ofSeq]
  exact Filter.eventually_and.symm

/-- Hyperfinite set represented by a sequence of `Finset`s `F : ℕ → Finset X`. -/
def hyperfiniteSet {X : Type*} (F : ℕ → Finset X) : Set (Hyperext X) :=
  internalSet (fun n ↦ (F n : Set X))

theorem hyperfiniteSet_def {X : Type*} (F : ℕ → Finset X) :
    hyperfiniteSet F = internalSet (fun n ↦ (F n : Set X)) := by
  unfold hyperfiniteSet; rfl

@[simp]
theorem mem_hyperfiniteSet_ofSeq {X : Type*} (F : ℕ → Finset X) (f : ℕ → X) :
    ofSeq f ∈ hyperfiniteSet F ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ∈ F n := by
  rw [hyperfiniteSet_def, mem_internalSet_ofSeq]
  rfl

@[simp]
theorem mem_hyperfiniteSet_coe {X : Type*} (F : ℕ → Finset X) (x : X) :
    coe x ∈ hyperfiniteSet F ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x ∈ F n := by
  rw [← ofSeq_const, mem_hyperfiniteSet_ofSeq]

/-- Hyperfinite subsets of `Hyperext X`: sets of the form `hyperfiniteSet F` for
`F : ℕ → Finset X`. -/
def IsHyperfinite {X : Type*} (A : Set (Hyperext X)) : Prop :=
  ∃ F : ℕ → Finset X, A = hyperfiniteSet F

theorem isHyperfinite_def {X : Type*} (A : Set (Hyperext X)) :
    IsHyperfinite A ↔ ∃ F : ℕ → Finset X, A = hyperfiniteSet F := Iff.rfl

theorem isHyperfinite_iff {X : Type*} {A : Set (Hyperext X)} :
    IsHyperfinite A ↔ ∃ F : ℕ → Finset X, A = hyperfiniteSet F := Iff.rfl

theorem isHyperfinite_hyperfiniteSet {X : Type*} (F : ℕ → Finset X) :
    IsHyperfinite (hyperfiniteSet F) := ⟨F, rfl⟩

/-- Every hyperfinite set is internal. -/
theorem IsHyperfinite.isInternal {X : Type*} {A : Set (Hyperext X)} (hA : IsHyperfinite A) :
    IsInternal A := by
  rcases hA with ⟨F, rfl⟩
  exact ⟨fun n ↦ (F n : Set X), hyperfiniteSet_def F⟩

/-- The empty set is hyperfinite. -/
theorem isHyperfinite_empty {X : Type*} : IsHyperfinite (∅ : Set (Hyperext X)) := by
  refine ⟨fun _ ↦ ∅, ?_⟩
  rw [hyperfiniteSet_def]
  simpa using internalSet_empty.symm

/-- Inclusion of hyperfinite sets is equivalent to `hyperfilter ℕ`-a.e. inclusion of `Finset`s. -/
theorem hyperfiniteSet_subset_iff {X : Type*} {F G : ℕ → Finset X} :
    hyperfiniteSet F ⊆ hyperfiniteSet G ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), F n ⊆ G n := by
  rw [hyperfiniteSet_def, hyperfiniteSet_def, internalSet_subset_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ Finset.coe_subset)

/-- Two `Finset` sequences representing the same hyperfinite set agree `hyperfilter ℕ`-a.e. -/
theorem hyperfiniteSet_eq_iff {X : Type*} {F G : ℕ → Finset X} :
    hyperfiniteSet F = hyperfiniteSet G ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), F n = G n := by
  rw [hyperfiniteSet_def, hyperfiniteSet_def, internalSet_eq_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ Finset.coe_inj)

/-- An internal subset of a hyperfinite set (expressed as intersection) is hyperfinite. -/
theorem IsHyperfinite.inter_isInternal {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsInternal B) : IsHyperfinite (A ∩ B) := by
  classical
  rcases hA with ⟨F, rfl⟩
  rcases hB with ⟨S, rfl⟩
  refine ⟨fun n ↦ (F n).filter (fun a ↦ a ∈ S n), ?_⟩
  ext x
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  simp only [Set.mem_inter_iff, mem_hyperfiniteSet_ofSeq, mem_internalSet_ofSeq, Finset.mem_filter]
  exact Filter.eventually_and.symm

/-- An internal subset of a hyperfinite set is hyperfinite. -/
theorem IsHyperfinite.subset_isInternal {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsInternal B) (hBA : B ⊆ A) : IsHyperfinite B := by
  rw [← Set.inter_eq_right.mpr hBA]
  exact hA.inter_isInternal hB

/-- Unions of hyperfinite sets are hyperfinite. -/
theorem IsHyperfinite.union {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsHyperfinite B) : IsHyperfinite (A ∪ B) := by
  classical
  rcases hA with ⟨F, rfl⟩
  rcases hB with ⟨G, rfl⟩
  refine ⟨fun n ↦ F n ∪ G n, ?_⟩
  ext x
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  simp only [Set.mem_union, mem_hyperfiniteSet_ofSeq, Finset.mem_union]
  exact ((hyperfilter ℕ).eventually_or).symm

/-- Finite unions of hyperfinite sets are hyperfinite. -/
theorem isHyperfinite_biUnion_finset {X ι : Type*} (s : Finset ι)
    {A : ι → Set (Hyperext X)} (hA : ∀ i ∈ s, IsHyperfinite (A i)) :
    IsHyperfinite (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHyperfinite_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Set difference of a hyperfinite set and an internal set is hyperfinite. -/
theorem IsHyperfinite.sdiff_isInternal {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsInternal B) : IsHyperfinite (A \ B) := by
  rw [Set.sdiff_eq]
  exact hA.inter_isInternal hB.compl

/-- Set difference of two hyperfinite sets is hyperfinite. -/
theorem IsHyperfinite.sdiff {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsHyperfinite B) : IsHyperfinite (A \ B) :=
  hA.sdiff_isInternal hB.isInternal

private lemma image_liftSeqMap_hyperfiniteSet {X Y : Type*} (g : ℕ → X → Y) (F : ℕ → Finset X) :
    liftSeqMap g '' hyperfiniteSet F =
      hyperfiniteSet (fun n ↦ @Finset.image X Y (Classical.decEq Y) (g n) (F n)) := by
  classical
  ext y
  rcases ofSeq_surjective y with ⟨h, rfl⟩
  simp only [Set.mem_image, mem_hyperfiniteSet_ofSeq, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hgx⟩
    rcases ofSeq_surjective x with ⟨f, rfl⟩
    rw [mem_hyperfiniteSet_ofSeq] at hx
    rw [liftSeqMap_ofSeq, ofSeq_eq_ofSeq] at hgx
    exact (hx.and hgx).mono fun n ⟨hfn, hgn⟩ ↦ ⟨f n, hfn, hgn⟩
  · intro hex
    have hX : Nonempty X := by
      let _ : (hyperfilter ℕ : Filter ℕ).NeBot := Ultrafilter.neBot (hyperfilter ℕ)
      rcases hex.exists with ⟨_, a, _, _⟩
      exact ⟨a⟩
    let f : ℕ → X := fun n ↦
      if hn : ∃ a ∈ F n, g n a = h n then hn.choose else Classical.arbitrary X
    refine ⟨ofSeq f, ?_, ?_⟩
    · rw [mem_hyperfiniteSet_ofSeq]
      exact hex.mono fun n hn ↦ by
        dsimp only [f]
        rw [dite_eq_left hn]
        exact hn.choose_spec.1
    · rw [liftSeqMap_ofSeq, ofSeq_eq_ofSeq]
      exact hex.mono fun n hn ↦ by
        dsimp only [f]
        rw [dite_eq_left hn]
        exact hn.choose_spec.2

private lemma germ_map_eq_liftSeqMap {X Y : Type*} (g : X → Y) :
    Filter.Germ.map g = liftSeqMap (fun _ ↦ g) := by
  ext x
  rcases ofSeq_surjective x with ⟨f, rfl⟩
  rw [liftSeqMap_ofSeq, ofSeq_def, ofSeq_def]
  rfl

/-- Image of a hyperfinite set under `liftSeqMap g` is hyperfinite. -/
theorem IsHyperfinite.image_liftSeqMap {X Y : Type*} (g : ℕ → X → Y) {A : Set (Hyperext X)}
    (hA : IsHyperfinite A) : IsHyperfinite (liftSeqMap g '' A) := by
  rcases hA with ⟨F, rfl⟩
  exact ⟨_, image_liftSeqMap_hyperfiniteSet g F⟩

/-- Image of a hyperfinite set under `liftSeqEquiv e` is hyperfinite. -/
theorem IsHyperfinite.image_liftSeqEquiv {X Y : Type*} (e : ℕ → X ≃ Y) {A : Set (Hyperext X)}
    (hA : IsHyperfinite A) : IsHyperfinite (liftSeqEquiv e '' A) :=
  hA.image_liftSeqMap (fun n ↦ e n)

/-- Image of a hyperfinite set under `Filter.Germ.map g` is hyperfinite. -/
theorem IsHyperfinite.image {X Y : Type*} (g : X → Y) {A : Set (Hyperext X)}
    (hA : IsHyperfinite A) : IsHyperfinite (Filter.Germ.map g '' A) := by
  rw [germ_map_eq_liftSeqMap]
  exact hA.image_liftSeqMap (fun _ ↦ g)

/-- Internal cardinality of a hyperfinite set, taking values in `Hypernat`. -/
noncomputable def internalCard {X : Type*} {A : Set (Hyperext X)} (hA : IsHyperfinite A) :
    Hypernat :=
  Hyperext.ofSeq (fun n ↦ (hA.choose n).card)

/-- `internalCard` is independent of the choice of representing sequence `F : ℕ → Finset X`. -/
theorem internalCard_eq_ofSeq {X : Type*} {A : Set (Hyperext X)} (hA : IsHyperfinite A)
    {F : ℕ → Finset X} (hF : A = hyperfiniteSet F) :
    internalCard hA = Hyperext.ofSeq (fun n ↦ (F n).card) := by
  have heq : hyperfiniteSet hA.choose = hyperfiniteSet F := hA.choose_spec.symm.trans hF
  have hae : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), hA.choose n = F n :=
    hyperfiniteSet_eq_iff.mp heq
  unfold internalCard
  exact ofSeq_eq_ofSeq.mpr (hae.mono fun _ hn ↦ congrArg Finset.card hn)

theorem internalCard_hyperfiniteSet {X : Type*} (F : ℕ → Finset X) :
    internalCard (isHyperfinite_hyperfiniteSet F) = Hyperext.ofSeq (fun n ↦ (F n).card) :=
  internalCard_eq_ofSeq _ rfl

/-- `internalCard` is proof-irrelevant and equal for equal hyperfinite sets. -/
theorem internalCard_congr {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsHyperfinite B) (hAB : A = B) :
    internalCard hA = internalCard hB := by
  subst hAB
  exact internalCard_eq_ofSeq hA hB.choose_spec

@[simp]
theorem internalCard_empty {X : Type*} :
    internalCard (isHyperfinite_empty (X := X)) = 0 := by
  have hemp : (∅ : Set (Hyperext X)) = hyperfiniteSet (fun _ ↦ ∅) := by
    rw [hyperfiniteSet_def]
    simpa using internalSet_empty.symm
  rw [internalCard_eq_ofSeq _ hemp]
  change ofSeq (fun _ ↦ (0 : ℕ)) = (0 : Hypernat)
  rw [ofSeq_def]
  rfl

/-- Internal cardinality vanishes iff the hyperfinite set is empty. -/
theorem internalCard_eq_zero_iff {X : Type*} {A : Set (Hyperext X)} (hA : IsHyperfinite A) :
    internalCard hA = 0 ↔ A = ∅ := by
  obtain ⟨F, hF⟩ := id hA
  rw [internalCard_eq_ofSeq hA hF, hF]
  have hzero : (0 : Hypernat) = ofSeq (fun _ ↦ 0) := by rw [ofSeq_def]; rfl
  rw [hzero, ofSeq_eq_ofSeq]
  have hemp : (∅ : Set (Hyperext X)) = hyperfiniteSet (fun _ ↦ ∅) := by
    rw [hyperfiniteSet_def]
    simpa using internalSet_empty.symm
  rw [hemp, hyperfiniteSet_eq_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ Finset.card_eq_zero)

/-- Internal cardinality is positive iff the hyperfinite set is nonempty. -/
theorem internalCard_pos_iff_nonempty {X : Type*} {A : Set (Hyperext X)} (hA : IsHyperfinite A) :
    0 < internalCard hA ↔ A.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, internalCard_eq_zero_iff, Set.nonempty_iff_ne_empty]

/-- Monotonicity of internal cardinality with respect to set inclusion. -/
theorem internalCard_mono {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsHyperfinite B) (hAB : A ⊆ B) :
    internalCard hA ≤ internalCard hB := by
  obtain ⟨F, hF⟩ := id hA
  obtain ⟨G, hG⟩ := id hB
  rw [internalCard_eq_ofSeq hA hF, internalCard_eq_ofSeq hB hG, ofSeq_def, ofSeq_def]
  rw [hF, hG] at hAB
  have hsub : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), F n ⊆ G n :=
    hyperfiniteSet_subset_iff.mp hAB
  exact Filter.Germ.coe_le.mpr (hsub.mono fun _ hn ↦ Finset.card_le_card hn)

/-- Inclusion-exclusion identity for internal cardinality of two hyperfinite sets. -/
theorem internalCard_union_add_inter {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsHyperfinite B) :
    internalCard (hA.union hB) + internalCard (hA.inter_isInternal hB.isInternal) =
      internalCard hA + internalCard hB := by
  classical
  obtain ⟨F, hF⟩ := id hA
  obtain ⟨G, hG⟩ := id hB
  have hU : A ∪ B = hyperfiniteSet (fun n ↦ F n ∪ G n) := by
    rw [hF, hG]
    ext x
    rcases ofSeq_surjective x with ⟨f, rfl⟩
    simp only [Set.mem_union, mem_hyperfiniteSet_ofSeq, Finset.mem_union]
    exact ((hyperfilter ℕ).eventually_or).symm
  have hI : A ∩ B = hyperfiniteSet (fun n ↦ F n ∩ G n) := by
    rw [hF, hG]
    ext x
    rcases ofSeq_surjective x with ⟨f, rfl⟩
    simp only [Set.mem_inter_iff, mem_hyperfiniteSet_ofSeq, Finset.mem_inter]
    exact Filter.eventually_and.symm
  rw [internalCard_eq_ofSeq (hA.union hB) hU,
    internalCard_eq_ofSeq (hA.inter_isInternal hB.isInternal) hI,
    internalCard_eq_ofSeq hA hF, internalCard_eq_ofSeq hB hG,
    ofSeq_def, ofSeq_def, ofSeq_def, ofSeq_def, ← Filter.Germ.coe_add, ← Filter.Germ.coe_add]
  exact Filter.Germ.coe_eq.mpr
    (Filter.Eventually.of_forall fun n ↦ Finset.card_union_add_card_inter (F n) (G n))

/-- Additive law for internal cardinality of disjoint hyperfinite sets. -/
theorem internalCard_union_of_disjoint {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsHyperfinite B) (hdisj : Disjoint A B) :
    internalCard (hA.union hB) = internalCard hA + internalCard hB := by
  have h := internalCard_union_add_inter hA hB
  have h0 : internalCard (hA.inter_isInternal hB.isInternal) = 0 :=
    (internalCard_eq_zero_iff _).mpr (Set.disjoint_iff_inter_eq_empty.mp hdisj)
  simpa [h0] using h

/-- Internal cardinality of a set difference when `B ⊆ A`. -/
theorem internalCard_sdiff {X : Type*} {A B : Set (Hyperext X)}
    (hA : IsHyperfinite A) (hB : IsHyperfinite B) (hBA : B ⊆ A) :
    internalCard (hA.sdiff hB) + internalCard hB = internalCard hA := by
  have hdisj : Disjoint (A \ B) B := disjoint_sdiff_self_left
  have hunion : (A \ B) ∪ B = A := Set.sdiff_union_of_subset hBA
  rw [← internalCard_union_of_disjoint (hA.sdiff hB) hB hdisj]
  exact internalCard_congr _ hA hunion

/-- Internal cardinality does not increase under `liftSeqMap g`. -/
theorem internalCard_image_liftSeqMap_le {X Y : Type*} (g : ℕ → X → Y) {A : Set (Hyperext X)}
    (hA : IsHyperfinite A) :
    internalCard (hA.image_liftSeqMap g) ≤ internalCard hA := by
  classical
  obtain ⟨F, hF⟩ := id hA
  have himg : liftSeqMap g '' A =
      hyperfiniteSet (fun n ↦ @Finset.image X Y (Classical.decEq Y) (g n) (F n)) := by
    rw [hF, image_liftSeqMap_hyperfiniteSet]
  rw [internalCard_eq_ofSeq (hA.image_liftSeqMap g) himg, internalCard_eq_ofSeq hA hF,
    ofSeq_def, ofSeq_def]
  exact Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun _ ↦ Finset.card_image_le)

/-- Internal cardinality does not increase under `Filter.Germ.map g`. -/
theorem internalCard_image_le {X Y : Type*} (g : X → Y) {A : Set (Hyperext X)}
    (hA : IsHyperfinite A) :
    internalCard (hA.image g) ≤ internalCard hA := by
  have heq : Filter.Germ.map g '' A = liftSeqMap (fun _ ↦ g) '' A := by
    rw [germ_map_eq_liftSeqMap]
  rw [internalCard_congr (hA.image g) (hA.image_liftSeqMap (fun _ ↦ g)) heq]
  exact internalCard_image_liftSeqMap_le (fun _ ↦ g) hA

/-- Coordinatewise injective lifted maps preserve internal cardinality. -/
theorem internalCard_image_of_injOn {X Y : Type*} (g : ℕ → X → Y)
    {A : Set (Hyperext X)} (hA : IsHyperfinite A) {F : ℕ → Finset X}
    (hF : A = hyperfiniteSet F) (hinj : ∀ n, Set.InjOn (g n) (F n)) :
    internalCard (hA.image_liftSeqMap g) = internalCard hA := by
  classical
  have himg : liftSeqMap g '' A =
      hyperfiniteSet (fun n ↦ @Finset.image X Y (Classical.decEq Y) (g n) (F n)) := by
    rw [hF, image_liftSeqMap_hyperfiniteSet]
  rw [internalCard_eq_ofSeq (hA.image_liftSeqMap g) himg, internalCard_eq_ofSeq hA hF]
  exact ofSeq_eq_ofSeq.mpr
    (Filter.Eventually.of_forall fun n ↦ Finset.card_image_of_injOn (hinj n))

/-- Lifted coordinatewise equivalences preserve internal cardinality. -/
@[simp]
theorem internalCard_image_liftSeqEquiv {X Y : Type*} (e : ℕ → X ≃ Y)
    {A : Set (Hyperext X)} (hA : IsHyperfinite A) :
    internalCard (hA.image_liftSeqEquiv e) = internalCard hA := by
  obtain ⟨F, hF⟩ := id hA
  exact internalCard_image_of_injOn (fun n ↦ e n) hA hF fun n ↦ (e n).injective.injOn

end Hyperext

/-! ### Countable saturation of internal sets -/

/-- Countable saturation for internal sets in `Hyperext X`: any sequence of internal sets whose
finite initial intersections are all nonempty has nonempty total intersection. -/
theorem exists_mem_iInter_of_isInternal {X : Type*} {B : ℕ → Set (Hyperext X)}
    (hB : ∀ k, Hyperext.IsInternal (B k))
    (hfin : ∀ m : ℕ, (⋂ k ≤ m, B k).Nonempty) :
    (⋂ k : ℕ, B k).Nonempty := by
  classical
  let S : ℕ → ℕ → Set X := fun k ↦ (hB k).choose
  have hS : ∀ k, B k = Hyperext.internalSet (S k) := fun k ↦ (hB k).choose_spec
  have hX : Nonempty X := by
    rcases hfin 0 with ⟨x, _⟩
    rcases Hyperext.ofSeq_surjective x with ⟨f, _⟩
    exact ⟨f 0⟩
  have hcap : ∀ m : ℕ,
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (⋂ k ≤ m, S k n).Nonempty := by
    intro m
    have heq : (⋂ k ≤ m, B k) = Hyperext.internalSet (fun n ↦ ⋂ k ≤ m, S k n) := by
      ext x
      rcases Hyperext.ofSeq_surjective x with ⟨f, rfl⟩
      simp only [Set.mem_iInter, Hyperext.mem_internalSet_ofSeq]
      have hfin_set : (Set.Iic m).Finite := Set.finite_Iic m
      have hiff : (∀ i ≤ m, Hyperext.ofSeq f ∈ B i) ↔
          ∀ i ∈ Set.Iic m, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ∈ S i n := by
        refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
        · have := h i hi; rwa [hS i, Hyperext.mem_internalSet_ofSeq] at this
        · rw [hS i, Hyperext.mem_internalSet_ofSeq]; exact h i hi
      rw [hiff, ← Filter.eventually_all_finite hfin_set]
      rfl
    have hne : (Hyperext.internalSet (fun n ↦ ⋂ k ≤ m, S k n)).Nonempty := by
      rw [← heq]
      exact hfin m
    exact Hyperext.internalSet_nonempty_iff.mp hne
  let P : ℕ → ℕ → Prop := fun n m ↦ (⋂ k ≤ m, S k n).Nonempty
  let maxIdx : ℕ → Option ℕ := fun n ↦
    let T := (Finset.range (n + 1)).filter (fun m ↦ P n m)
    if hT : T.Nonempty then some (T.max' hT) else none
  let f : ℕ → X := fun n ↦
    match maxIdx n with
    | some m => if hm : P n m then hm.choose else Classical.arbitrary X
    | none => Classical.arbitrary X
  refine ⟨Hyperext.ofSeq f, Set.mem_iInter.mpr fun k ↦ ?_⟩
  rw [hS k, Hyperext.mem_internalSet_ofSeq]
  have hge : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), k ≤ n :=
    Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop k)
  refine (hge.and (hcap k)).mono fun n ⟨hkn, hPn⟩ ↦ ?_
  let T := (Finset.range (n + 1)).filter (fun m ↦ P n m)
  have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hPn⟩
  have hTne : T.Nonempty := ⟨k, hkT⟩
  have hmax_mem : T.max' hTne ∈ T := Finset.max'_mem T hTne
  have hPmax : P n (T.max' hTne) := (Finset.mem_filter.mp hmax_mem).2
  have hk_le : k ≤ T.max' hTne := Finset.le_max' T k hkT
  have hf_eq : f n = hPmax.choose := by
    have hmaxIdx : maxIdx n = some (T.max' hTne) := by
      change (if hT : T.Nonempty then some (T.max' hT) else none) = some (T.max' hTne)
      exact dite_eq_left hTne
    dsimp only [f]
    rw [hmaxIdx]
    dsimp only
    exact dite_eq_left hPmax
  rw [hf_eq]
  have hmem := hPmax.choose_spec
  rw [Set.mem_iInter] at hmem
  exact Set.mem_iInter.mp (hmem k) hk_le

/-- Countable saturation specialized to an antitone sequence of nonempty hyperfinite sets. -/
theorem exists_mem_iInter_of_isHyperfinite_antitone {X : Type*} {B : ℕ → Set (Hyperext X)}
    (hB : ∀ k, Hyperext.IsHyperfinite (B k)) (hanti : Antitone B)
    (hne : ∀ k, (B k).Nonempty) :
    (⋂ k : ℕ, B k).Nonempty := by
  refine exists_mem_iInter_of_isInternal (fun k ↦ (hB k).isInternal) fun m ↦ ?_
  rcases hne m with ⟨x, hxm⟩
  exact ⟨x, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hkm ↦ hanti hkm hxm⟩

/-! ### Hypernatural numbers: infinitude, embedding, extrema, and overflow/underflow -/

namespace Hypernat

/-- A hypernatural number `N` is infinite if it strictly exceeds every standard natural number. -/
def IsInfinite (N : Hypernat) : Prop :=
  ∀ n : ℕ, (n : Hypernat) < N

theorem isInfinite_def (N : Hypernat) :
    IsInfinite N ↔ ∀ n : ℕ, (n : Hypernat) < N := Iff.rfl

private lemma coe_eq_natCast (n : ℕ) : Hyperext.coe n = (n : Hypernat) := by
  rw [Hyperext.coe_def]
  rfl

/-- Characterization of infinite hypernaturals via divergence along `hyperfilter ℕ`. -/
theorem isInfinite_ofSeq_iff {f : ℕ → ℕ} :
    IsInfinite (Hyperext.ofSeq f) ↔ Tendsto f (hyperfilter ℕ : Filter ℕ) atTop := by
  rw [isInfinite_def, Filter.tendsto_atTop]
  constructor
  · intro hf b
    have hlt : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), b < f k := by
      have h := hf b
      rw [← coe_eq_natCast, Hyperext.coe_def, Hyperext.ofSeq_def] at h
      exact Filter.Germ.coe_lt.mp h
    exact hlt.mono fun _ h ↦ h.le
  · intro hf n
    have hge : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), n + 1 ≤ f k := hf (n + 1)
    rw [← coe_eq_natCast, Hyperext.coe_def, Hyperext.ofSeq_def]
    exact Filter.Germ.coe_lt.mpr (hge.mono fun _ h ↦ Nat.lt_of_succ_le h)

/-- No standard natural number is infinite. -/
theorem not_isInfinite_natCast (n : ℕ) : ¬ IsInfinite (n : Hypernat) :=
  fun h ↦ (h n).false

/-- The diagonal sequence `id : ℕ → ℕ` defines an infinite hypernatural number. -/
theorem isInfinite_ofSeq_id : IsInfinite (Hyperext.ofSeq id) := by
  rw [isInfinite_ofSeq_iff]
  exact Nat.hyperfilter_le_atTop

/-- Every hypernatural number is either infinite or equal to a standard natural number. -/
theorem isInfinite_or_exists_natCast (N : Hypernat) :
    IsInfinite N ∨ ∃ n : ℕ, N = (n : Hypernat) := by
  by_cases hinf : IsInfinite N
  · exact Or.inl hinf
  · right
    rw [isInfinite_def] at hinf
    push Not at hinf
    rcases hinf with ⟨m, hm⟩
    have hmem : N ∈ Hyperext.internalSet (fun _ ↦ (Finset.range (m + 1) : Set ℕ)) := by
      rcases Hyperext.ofSeq_surjective N with ⟨f, rfl⟩
      rw [Hyperext.mem_internalSet_ofSeq]
      rw [← coe_eq_natCast, Hyperext.coe_def, Hyperext.ofSeq_def] at hm
      exact (Filter.Germ.coe_le.mp hm).mono fun _ hle ↦
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rcases Hyperext.eq_coe_of_mem_internalSet_const_finset (Finset.range (m + 1)) hmem with
      ⟨n, _, rfl⟩
    exact ⟨n, coe_eq_natCast n⟩

/-- Canonical order-preserving embedding `Hypernat → ℝ*`. -/
noncomputable def toHyperreal (N : Hypernat) : ℝ* :=
  Filter.Germ.map (Nat.cast : ℕ → ℝ) N

theorem toHyperreal_def (N : Hypernat) :
    toHyperreal N = Filter.Germ.map (Nat.cast : ℕ → ℝ) N := by
  unfold toHyperreal; rfl

@[simp]
theorem toHyperreal_ofSeq (f : ℕ → ℕ) :
    toHyperreal (Hyperext.ofSeq f) = Hyperreal.ofSeq (fun n ↦ (f n : ℝ)) := by
  rw [toHyperreal_def, Hyperext.ofSeq_def]; rfl

@[simp]
theorem toHyperreal_natCast (n : ℕ) : toHyperreal (n : Hypernat) = (n : ℝ*) := by
  rw [toHyperreal_def, ← coe_eq_natCast, Hyperext.coe_def, Filter.Germ.map_const,
    ← map_natCast Hyperreal.coeRingHom n]
  rfl

@[simp]
theorem toHyperreal_zero : toHyperreal 0 = 0 := by
  simpa using toHyperreal_natCast 0

@[simp]
theorem toHyperreal_add (M N : Hypernat) :
    toHyperreal (M + N) = toHyperreal M + toHyperreal N := by
  rcases Hyperext.ofSeq_surjective M with ⟨f, rfl⟩
  rcases Hyperext.ofSeq_surjective N with ⟨g, rfl⟩
  rw [toHyperreal_def, toHyperreal_ofSeq, toHyperreal_ofSeq, Hyperext.ofSeq_def,
    Hyperext.ofSeq_def, ← Filter.Germ.coe_add]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ Nat.cast_add _ _)

@[simp]
theorem toHyperreal_mul (M N : Hypernat) :
    toHyperreal (M * N) = toHyperreal M * toHyperreal N := by
  rcases Hyperext.ofSeq_surjective M with ⟨f, rfl⟩
  rcases Hyperext.ofSeq_surjective N with ⟨g, rfl⟩
  rw [toHyperreal_def, toHyperreal_ofSeq, toHyperreal_ofSeq, Hyperext.ofSeq_def,
    Hyperext.ofSeq_def, ← Filter.Germ.coe_mul]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ Nat.cast_mul _ _)

@[simp]
theorem toHyperreal_nonneg (N : Hypernat) : 0 ≤ toHyperreal N := by
  rcases Hyperext.ofSeq_surjective N with ⟨f, rfl⟩
  rw [toHyperreal_ofSeq]
  have hzero : (0 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ 0) := rfl
  rw [hzero, Hyperreal.ofSeq_le_ofSeq]
  exact Filter.Eventually.of_forall fun n ↦ Nat.cast_nonneg (f n)

@[simp]
theorem toHyperreal_le_iff {M N : Hypernat} :
    toHyperreal M ≤ toHyperreal N ↔ M ≤ N := by
  rcases Hyperext.ofSeq_surjective M with ⟨f, rfl⟩
  rcases Hyperext.ofSeq_surjective N with ⟨g, rfl⟩
  rw [toHyperreal_ofSeq, toHyperreal_ofSeq, Hyperreal.ofSeq_le_ofSeq,
    Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_le]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ Nat.cast_le)

@[simp]
theorem toHyperreal_lt_iff {M N : Hypernat} :
    toHyperreal M < toHyperreal N ↔ M < N := by
  rcases Hyperext.ofSeq_surjective M with ⟨f, rfl⟩
  rcases Hyperext.ofSeq_surjective N with ⟨g, rfl⟩
  rw [toHyperreal_ofSeq, toHyperreal_ofSeq, Hyperreal.ofSeq_lt_ofSeq,
    Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_lt]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ Nat.cast_lt)

@[simp]
theorem toHyperreal_pos_iff {N : Hypernat} :
    0 < toHyperreal N ↔ 0 < N := by
  simpa using (toHyperreal_lt_iff (M := 0) (N := N))

/-- The image of an infinite hypernatural in `ℝ*` is infinite. -/
theorem IsInfinite.toHyperreal_infinite {N : Hypernat} (hN : IsInfinite N) :
    Hyperreal.IsInfinite (toHyperreal N) := by
  intro r
  obtain ⟨m, hm⟩ := exists_nat_gt r
  have h1 : (r : ℝ*) < (m : ℝ*) := by
    have hm' : (r : ℝ*) < ((m : ℝ) : ℝ*) := Hyperreal.coe_lt_coe.mpr hm
    have hm_cast : ((m : ℝ) : ℝ*) = (m : ℝ*) :=
      Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ rfl)
    rwa [hm_cast] at hm'
  have h2 : (m : ℝ*) < toHyperreal N := by
    rw [← toHyperreal_natCast m]
    exact toHyperreal_lt_iff.mpr (hN m)
  rw [abs_of_nonneg (toHyperreal_nonneg N)]
  exact h1.trans h2

/-- The reciprocal of the real image of an infinite hypernatural is infinitesimal. -/
theorem IsInfinite.inv_toHyperreal_infinitesimal {N : Hypernat} (hN : IsInfinite N) :
    Hyperreal.IsInfinitesimal (toHyperreal N)⁻¹ :=
  hN.toHyperreal_infinite.inv_isInfinitesimal

/-- Internal least-number principle: every nonempty internal subset of `Hypernat` has a least
element. -/
theorem exists_isLeast_of_isInternal {A : Set Hypernat}
    (hA : Hyperext.IsInternal A) (hne : A.Nonempty) :
    ∃ M : Hypernat, IsLeast A M := by
  classical
  rcases hA with ⟨S, rfl⟩
  have hae : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ m, m ∈ S n :=
    Hyperext.internalSet_nonempty_iff.mp hne
  let g : ℕ → ℕ := fun n ↦ if hn : ∃ m, m ∈ S n then Nat.find hn else 0
  refine ⟨Hyperext.ofSeq g, ?_, ?_⟩
  · rw [Hyperext.mem_internalSet_ofSeq]
    exact hae.mono fun n hn ↦ by
      dsimp only [g]
      rw [dite_eq_left hn]
      exact Nat.find_spec hn
  · intro x hx
    rcases Hyperext.ofSeq_surjective x with ⟨f, rfl⟩
    rw [Hyperext.mem_internalSet_ofSeq] at hx
    rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def]
    exact Filter.Germ.coe_le.mpr <| (hae.and hx).mono fun n ⟨hn, hfn⟩ ↦ by
      dsimp only [g]
      rw [dite_eq_left hn]
      exact Nat.find_min' hn hfn

/-- Every nonempty bounded-above internal subset of `Hypernat` has a greatest element. -/
theorem exists_isGreatest_of_isInternal_bddAbove {A : Set Hypernat}
    (hA : Hyperext.IsInternal A) (hne : A.Nonempty) (hbdd : BddAbove A) :
    ∃ M : Hypernat, IsGreatest A M := by
  classical
  rcases hA with ⟨S, rfl⟩
  rcases hbdd with ⟨B, hB⟩
  rcases Hyperext.ofSeq_surjective B with ⟨b, rfl⟩
  have hae_ne : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (S n).Nonempty :=
    Hyperext.internalSet_nonempty_iff.mp hne
  have hae_bdd : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ m ∈ S n, m ≤ b n := by
    by_contra hnot_bdd
    have hex : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ m ∈ S n, b n < m := by
      refine (((hyperfilter ℕ).eventually_not).mpr hnot_bdd).mono fun n hn ↦ ?_
      push Not at hn
      exact hn
    let f : ℕ → ℕ := fun n ↦ if hn : ∃ m ∈ S n, b n < m then hn.choose else 0
    have hfS : Hyperext.ofSeq f ∈ Hyperext.internalSet S := by
      rw [Hyperext.mem_internalSet_ofSeq]
      exact hex.mono fun n hn ↦ by
        dsimp only [f]
        rw [dite_eq_left hn]
        exact hn.choose_spec.1
    have hle : Hyperext.ofSeq f ≤ Hyperext.ofSeq b := hB hfS
    rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def] at hle
    have hbot : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), False :=
      (hex.and (Filter.Germ.coe_le.mp hle)).mono fun n ⟨hn, hfb⟩ ↦ by
        dsimp only [f] at hfb
        rw [dite_eq_left hn] at hfb
        exact (hn.choose_spec.2).not_ge hfb
    exact Filter.empty_notMem _ hbot
  let Fn : ℕ → Finset ℕ := fun n ↦ (Finset.range (b n + 1)).filter (fun m ↦ m ∈ S n)
  have hFn_ne : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (Fn n).Nonempty :=
    (hae_ne.and hae_bdd).mono fun n ⟨⟨m, hm⟩, hle⟩ ↦
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle m hm)), hm⟩⟩
  let g : ℕ → ℕ := fun n ↦ if hn : (Fn n).Nonempty then (Fn n).max' hn else 0
  refine ⟨Hyperext.ofSeq g, ?_, ?_⟩
  · rw [Hyperext.mem_internalSet_ofSeq]
    exact hFn_ne.mono fun n hn ↦ by
      dsimp only [g]
      rw [dite_eq_left hn]
      exact (Finset.mem_filter.mp (Finset.max'_mem (Fn n) hn)).2
  · intro x hx
    rcases Hyperext.ofSeq_surjective x with ⟨f, rfl⟩
    rw [Hyperext.mem_internalSet_ofSeq] at hx
    rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def]
    exact Filter.Germ.coe_le.mpr <| ((hFn_ne.and hae_bdd).and hx).mono fun n ⟨⟨hn, hle⟩, hfn⟩ ↦ by
      dsimp only [g]
      rw [dite_eq_left hn]
      have hfFn : f n ∈ Fn n :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle (f n) hfn)), hfn⟩
      exact Finset.le_max' (Fn n) (f n) hfFn

/-- Overflow principle on `Hypernat`: every internal subset containing no infinite hypernatural is
bounded above by a standard natural number. -/
theorem exists_nat_upper_bound_of_not_isInfinite {A : Set Hypernat}
    (hA : Hyperext.IsInternal A) (hfin : ∀ N ∈ A, ¬ IsInfinite N) :
    ∃ w : ℕ, ∀ N ∈ A, N ≤ (w : Hypernat) := by
  by_contra hno
  push Not at hno
  let B : ℕ → Set Hypernat := fun k ↦ A ∩ Hyperext.internalSet (fun _ ↦ Set.Ioi k)
  have hB_int : ∀ k, Hyperext.IsInternal (B k) :=
    fun k ↦ hA.inter (Hyperext.isInternal_internalSet _)
  have hB_fin : ∀ m : ℕ, (⋂ k ≤ m, B k).Nonempty := by
    intro m
    rcases hno m with ⟨N, hNA, hmN⟩
    rcases Hyperext.ofSeq_surjective N with ⟨f, rfl⟩
    rw [← coe_eq_natCast, Hyperext.coe_def, Hyperext.ofSeq_def] at hmN
    have hgt : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), m < f n := Filter.Germ.coe_lt.mp hmN
    refine ⟨Hyperext.ofSeq f, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hkm ↦ ⟨hNA, ?_⟩⟩
    rw [Hyperext.mem_internalSet_ofSeq]
    exact hgt.mono fun _ hmn ↦ lt_of_le_of_lt hkm hmn
  rcases exists_mem_iInter_of_isInternal hB_int hB_fin with ⟨N₀, hN₀⟩
  have hN₀A : N₀ ∈ A := (Set.mem_iInter.mp hN₀ 0).1
  refine hfin N₀ hN₀A fun k ↦ ?_
  have hN₀k : N₀ ∈ Hyperext.internalSet (fun _ ↦ Set.Ioi k) := (Set.mem_iInter.mp hN₀ k).2
  rcases Hyperext.ofSeq_surjective N₀ with ⟨f, rfl⟩
  rw [Hyperext.mem_internalSet_ofSeq] at hN₀k
  rw [← coe_eq_natCast, Hyperext.coe_def, Hyperext.ofSeq_def]
  exact Filter.Germ.coe_lt.mpr hN₀k

/-- Underflow principle on `Hypernat`: every internal subset containing all infinite hypernaturals
contains all sufficiently large standard natural numbers. -/
theorem exists_nat_of_forall_isInfinite_mem {A : Set Hypernat}
    (hA : Hyperext.IsInternal A) (hinf : ∀ N : Hypernat, IsInfinite N → N ∈ A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (n : Hypernat) ∈ A := by
  have hcompl : ∀ N ∈ Aᶜ, ¬ IsInfinite N := fun N hN hNinf ↦ hN (hinf N hNinf)
  rcases exists_nat_upper_bound_of_not_isInfinite hA.compl hcompl with ⟨w, hw⟩
  refine ⟨w + 1, fun n hn ↦ ?_⟩
  by_contra hnA
  have hle : (n : Hypernat) ≤ (w : Hypernat) := hw (n : Hypernat) hnA
  rw [← coe_eq_natCast, ← coe_eq_natCast, Hyperext.coe_def, Hyperext.coe_def,
    Filter.Germ.const_le_iff] at hle
  omega

end Hypernat

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness for internal minima and countable saturation: the antitone family
of hyperfinite intervals `B k = [k, N]` (with infinite `N = [n ↦ n]`) has least element `k` at each
stage `k`, and its countable intersection is nonempty and consists of infinite hypernaturals. -/
theorem hypernat_saturation_and_least_witness :
    let B : ℕ → Set Hypernat := fun k ↦ Hyperext.hyperfiniteSet (fun n ↦ Finset.Ico k (n + 1))
    Antitone B ∧
      (∀ k, IsLeast (B k) (k : Hypernat)) ∧
      (⋂ k : ℕ, B k).Nonempty ∧
      ∀ N ∈ ⋂ k : ℕ, B k, Hypernat.IsInfinite N := by
  intro B
  have hanti : Antitone B := fun j k hjk ↦
    Hyperext.hyperfiniteSet_subset_iff.mpr <|
      Filter.Eventually.of_forall fun _ _ hm ↦
        Finset.mem_Ico.mpr ⟨hjk.trans (Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2⟩
  have hleast : ∀ k : ℕ, IsLeast (B k) (k : Hypernat) := by
    intro k
    have hk_eq : (k : Hypernat) = Hyperext.coe k := by rw [Hyperext.coe_def]; rfl
    refine ⟨?_, ?_⟩
    · rw [hk_eq, Hyperext.mem_hyperfiniteSet_coe]
      refine Filter.Eventually.mono (Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop k))
        fun n hkn ↦ ?_
      exact Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hkn⟩
    · intro x hx
      rcases Hyperext.ofSeq_surjective x with ⟨f, rfl⟩
      rw [Hyperext.mem_hyperfiniteSet_ofSeq] at hx
      rw [hk_eq, Hyperext.coe_def, Hyperext.ofSeq_def]
      exact Filter.Germ.coe_le.mpr (hx.mono fun _ hn ↦ (Finset.mem_Ico.mp hn).1)
  have hne : (⋂ k : ℕ, B k).Nonempty :=
    exists_mem_iInter_of_isHyperfinite_antitone
      (fun k ↦ Hyperext.isHyperfinite_hyperfiniteSet _) hanti
      (fun k ↦ ⟨(k : Hypernat), (hleast k).1⟩)
  refine ⟨hanti, hleast, hne, fun N hN m ↦ ?_⟩
  have hNm : N ∈ B (m + 1) := Set.mem_iInter.mp hN (m + 1)
  have hle : ((m + 1 : ℕ) : Hypernat) ≤ N := (hleast (m + 1)).2 hNm
  have hlt : (m : Hypernat) < ((m + 1 : ℕ) : Hypernat) := by
    change Filter.Germ.const m < Filter.Germ.const (m + 1)
    exact Filter.Germ.const_lt_iff.mpr (Nat.lt_succ_self m)
  exact hlt.trans_le hle

/-- Sharpness witness: the copy of the standard natural numbers inside `Hypernat` is not internal
(hence not hyperfinite). -/
theorem exists_external_subset_hypernat :
    ¬ Hyperext.IsInternal (Set.range (Hyperext.coe : ℕ → Hypernat)) := by
  rintro ⟨S, hS⟩
  have hmem : ∀ k : ℕ, Hyperext.coe k ∈ Hyperext.internalSet S := fun k ↦ by
    rw [← hS]; exact ⟨k, rfl⟩
  let B : ℕ → Set Hypernat := fun k ↦
    Hyperext.internalSet (fun n ↦ S n ∩ Set.Ici k)
  have hB_int : ∀ k, Hyperext.IsInternal (B k) := fun _ ↦ Hyperext.isInternal_internalSet _
  have hB_fin : ∀ m : ℕ, (⋂ k ≤ m, B k).Nonempty := by
    intro m
    refine ⟨Hyperext.coe m, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hkm ↦ ?_⟩
    rw [Hyperext.mem_internalSet_coe]
    have hm := (Hyperext.mem_internalSet_coe S m).mp (hmem m)
    exact hm.mono fun _ hn ↦ ⟨hn, hkm⟩
  rcases exists_mem_iInter_of_isInternal hB_int hB_fin with ⟨x, hx⟩
  have hxS : x ∈ Hyperext.internalSet S := by
    have hx0 := Set.mem_iInter.mp hx 0
    rcases Hyperext.ofSeq_surjective x with ⟨f, rfl⟩
    rw [Hyperext.mem_internalSet_ofSeq] at hx0 ⊢
    exact hx0.mono fun _ h ↦ h.1
  rw [← hS] at hxS
  rcases hxS with ⟨m, rfl⟩
  have hxm := Set.mem_iInter.mp hx (m + 1)
  rw [Hyperext.mem_internalSet_coe] at hxm
  have hbot : ∀ᶠ _ in (hyperfilter ℕ : Filter ℕ), False :=
    hxm.mono fun _ h ↦ Nat.not_succ_le_self m h.2
  exact Filter.empty_notMem _ hbot

end MeasureTheory.HyperfiniteLoeb
