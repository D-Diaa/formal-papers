module

public import PaperLib.AlgebraicGeometry.Fano.DegenerationsUnobstructedFano.ReflexiveMinkowski.DelPezzo
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Group.UniqueProds.TorsionFree

/-!
# Algebraic Laurent Mutations and Constant-Term Period Invariance

Classical constant-term period sequences, integral weight-slice decompositions, and
Coates--Corti--Galkin--Golyshev--Kasprzyk algebraic Laurent mutations on `AddMonoidAlgebra R M`
(`R[M]`), covering nonzerodivisor presentation uniqueness, dual `(-w, h)`-mutation involution,
shear-automorphism realization of pure-monomial mutations, invariance of zero-weight slices and
constant-term periods, and the mirror del Pezzo mutation between `ℙ¹ × ℙ¹` and `ℙ(1, 1, 2)`.

## Main declarations

* `PaperLib.AddMonoidAlgebra.constantTermPeriod`: classical constant-term period
  `n ↦ (f ^ n).coeff 0`.
* `PaperLib.AddMonoidAlgebra.weightSlice`, `PaperLib.AddMonoidAlgebra.HasWeightZero`: `k`-th
  `w`-weight slice `f_{[w = k]}` along `w : M →+ ℤ` and zero-weight predicate, bridged to
  `gradeBy`.
* `PaperLib.AddMonoidAlgebra.MutationPresentation`,
  `PaperLib.AddMonoidAlgebra.MutationPresentation.algebraicMutation`: bundled `(w, h)`-mutation
  presentations `c` of `f ∈ R[M]` and algebraic mutations `μ_{w, h}(c)`.
* `PaperLib.AddMonoidAlgebra.MutationPresentation.dual`,
  `PaperLib.AddMonoidAlgebra.shearAddEquiv`: reversed `(-w, h)`-mutation presentation with
  `(c.dual hh).algebraicMutation = f`, and shear automorphism `m ↦ m + w m • a` realizing
  pure-monomial mutations via `AddMonoidAlgebra.domCongr`.
* `PaperLib.AddMonoidAlgebra.MutationPresentation.weightSlice_zero_mul_pow_eq`,
  `PaperLib.AddMonoidAlgebra.MutationPresentation.constantTermPeriod_algebraicMutation`:
  mutation invariance of zero-weight slices `(φ * f ^ n)_{[w = 0]}` and constant-term periods.
* `PaperLib.AddMonoidAlgebra.diamondMirrorPoly`,
  `PaperLib.AddMonoidAlgebra.weightedP112MirrorPoly`, `PaperLib.AddMonoidAlgebra.p2MirrorPoly`,
  `PaperLib.AddMonoidAlgebra.diamondMutationPresentation`: mirror del Pezzo Laurent polynomials,
  `(w, 1 + x y)`-mutation, rational extreme-point vertices, period agreement
  (`1, 0, 4, 0, 36, ...`), and separation from `p2MirrorPoly` at `n = 3` (`6 ≠ 0`).
-/

public section

open _root_.AddMonoidAlgebra

noncomputable section
namespace PaperLib.AddMonoidAlgebra

private theorem finset_sum_coeff {ι R M : Type*} [Semiring R] (s : Finset ι)
    (f : ι → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, coeff_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-! ### 1. Constant-Term Periods and Weight-Slice Decompositions -/
section ConstantTermAndSlices
variable {R M : Type*} [Semiring R] [AddCommMonoid M]
/-- The classical constant-term period sequence `π_f(n) = coeff_0(f^n)` of `f ∈ R[M]`. -/
def constantTermPeriod (f : AddMonoidAlgebra R M) (n : ℕ) : R := (f ^ n).coeff 0

/-- Definitional unfolding of `constantTermPeriod`. -/
theorem constantTermPeriod_def (f : AddMonoidAlgebra R M) (n : ℕ) :
    constantTermPeriod f n = (f ^ n).coeff 0 := by rfl

/-- The zeroth constant-term period `constantTermPeriod f 0` equals `1`. -/
@[simp, grind =] theorem constantTermPeriod_zero (f : AddMonoidAlgebra R M) :
    constantTermPeriod f 0 = 1 := by simp [constantTermPeriod_def, one_def]

/-- The first constant-term period `constantTermPeriod f 1` equals `f.coeff 0`. -/
@[simp, grind =] theorem constantTermPeriod_one (f : AddMonoidAlgebra R M) :
    constantTermPeriod f 1 = f.coeff 0 := by simp [constantTermPeriod_def]

/-- Every positive constant-term period (`n ≠ 0`) of `0 : AddMonoidAlgebra R M` vanishes. -/
@[simp, grind =] theorem constantTermPeriod_zero_elem {n : ℕ} (hn : n ≠ 0) :
    constantTermPeriod (0 : AddMonoidAlgebra R M) n = 0 := by
  rw [constantTermPeriod_def, zero_pow hn, coeff_zero, Finsupp.zero_apply]

/-- The `k`-th `w`-weight slice `f_{[w = k]}` of `f : AddMonoidAlgebra R M` along `w : M →+ ℤ`. -/
def weightSlice (w : M →+ ℤ) (k : ℤ) (f : AddMonoidAlgebra R M) : AddMonoidAlgebra R M :=
  ofCoeff (f.coeff.filter (fun m ↦ w m = k))

/-- Definitional unfolding of `weightSlice` via `Finsupp.filter`. -/
theorem weightSlice_def (w : M →+ ℤ) (k : ℤ) (f : AddMonoidAlgebra R M) :
    weightSlice w k f = ofCoeff (f.coeff.filter (fun m ↦ w m = k)) := by rfl

/-- The `m`-th coefficient of `weightSlice w k f` is `f.coeff m` if `w m = k` and `0`
otherwise. -/
@[simp, grind =] theorem coeff_weightSlice (w : M →+ ℤ) (k : ℤ) (f : AddMonoidAlgebra R M)
    (m : M) : (weightSlice w k f).coeff m = if w m = k then f.coeff m else 0 := by
  simp [weightSlice_def, Finsupp.filter_apply]

/-- The support of `weightSlice w k f` consists of elements of `f.coeff.support` of `w`-weight
`k`. -/
@[simp, grind =] theorem support_weightSlice (w : M →+ ℤ) (k : ℤ) (f : AddMonoidAlgebra R M) :
    (weightSlice w k f).coeff.support = {m ∈ f.coeff.support | w m = k} := by rfl

/-- Every `w`-weight slice of `0 : AddMonoidAlgebra R M` is `0`. -/
@[simp, grind =] theorem weightSlice_zero (w : M →+ ℤ) (k : ℤ) :
    weightSlice w k (0 : AddMonoidAlgebra R M) = 0 := by ext m; simp

/-- Weight slicing distributes over addition in `AddMonoidAlgebra R M`. -/
@[simp, grind =] theorem weightSlice_add (w : M →+ ℤ) (k : ℤ) (f g : AddMonoidAlgebra R M) :
    weightSlice w k (f + g) = weightSlice w k f + weightSlice w k g := by
  ext m; simp [ite_add_zero]

/-- Weight slicing distributes over finite sums in `AddMonoidAlgebra R M`. -/
theorem weightSlice_sum {ι : Type*} (w : M →+ ℤ) (k : ℤ) (s : Finset ι)
    (f : ι → AddMonoidAlgebra R M) :
    weightSlice w k (∑ i ∈ s, f i) = ∑ i ∈ s, weightSlice w k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The `k`-th `w`-weight slice of `single m r` is `single m r` if `w m = k` and `0` otherwise. -/
@[simp, grind =] theorem weightSlice_single (w : M →+ ℤ) (k : ℤ) (m : M) (r : R) :
    weightSlice w k (single m r) = if w m = k then single m r else 0 := by
  ext x; by_cases hmk : w m = k
  · simp only [hmk, ↓reduceIte, coeff_weightSlice, coeff_single]
    by_cases hmx : m = x <;> [subst hmx; skip] <;> simp [*]
  · simp only [hmk, ↓reduceIte, coeff_weightSlice, coeff_zero, coeff_single, Finsupp.zero_apply]
    by_cases hmx : m = x <;> [subst hmx; skip] <;> simp [*]

/-- Iterated `w`-weight slicing is idempotent for `l = k` and vanishes for `l ≠ k`. -/
@[simp, grind =] theorem weightSlice_weightSlice (w : M →+ ℤ) (k l : ℤ)
    (f : AddMonoidAlgebra R M) :
    weightSlice w k (weightSlice w l f) = if l = k then weightSlice w l f else 0 := by
  ext m; by_cases hlk : l = k
  · subst hlk; by_cases hml : w m = l <;> simp [hml]
  · rw [ite_eq_right hlk, coeff_weightSlice, coeff_zero, Finsupp.zero_apply]
    by_cases hmk : w m = k
    · rw [ite_eq_left hmk, coeff_weightSlice, ite_eq_right fun h ↦ hlk (h.symm.trans hmk)]
    · exact ite_eq_right hmk

/-- Weight-slice reflection: `f_{[-w = l]} = f_{[w = -l]}`. -/
@[simp, grind =] theorem weightSlice_neg_hom (w : M →+ ℤ) (l : ℤ) (f : AddMonoidAlgebra R M) :
    weightSlice (-w) l f = weightSlice w (-l) f := by
  ext m; have heq : (-w m = l) ↔ (w m = -l) := by omega
  simp [heq]

/-- If every element of `f.coeff.support` has `w`-weight `k`, then `weightSlice w k f = f`. -/
theorem weightSlice_eq_self_of_supp_subset {w : M →+ ℤ} {k : ℤ} {f : AddMonoidAlgebra R M}
    (hf : ∀ m ∈ f.coeff.support, w m = k) : weightSlice w k f = f := by
  rw [← coeff_inj, weightSlice_def, coeff_ofCoeff, Finsupp.filter_eq_self_iff]
  exact fun m hm ↦ hf m (Finsupp.mem_support_iff.mpr hm)

/-- If no element of `f.coeff.support` has `w`-weight `k`, then `weightSlice w k f = 0`. -/
theorem weightSlice_eq_zero_of_supp_ne {w : M →+ ℤ} {k : ℤ} {f : AddMonoidAlgebra R M}
    (hf : ∀ m ∈ f.coeff.support, w m ≠ k) : weightSlice w k f = 0 := by
  rw [← coeff_inj, weightSlice_def, coeff_ofCoeff, coeff_zero, Finsupp.filter_eq_zero_iff]
  intro m hwm; by_contra hfm; exact hf m (Finsupp.mem_support_iff.mpr hfm) hwm

/-- If `k` does not lie in `f.coeff.support.image w`, then `weightSlice w k f = 0`. -/
theorem weightSlice_eq_zero_of_notMem_image {w : M →+ ℤ} {k : ℤ} {f : AddMonoidAlgebra R M}
    (hk : k ∉ f.coeff.support.image w) : weightSlice w k f = 0 :=
  weightSlice_eq_zero_of_supp_ne fun m hm hwm ↦ hk (Finset.mem_image.mpr ⟨m, hm, hwm⟩)

/-- Predicate stating that `h : AddMonoidAlgebra R M` is supported inside `ker w`. -/
def HasWeightZero (w : M →+ ℤ) (h : AddMonoidAlgebra R M) : Prop :=
  ∀ m ∈ h.coeff.support, w m = 0

/-- Unfolding characterization: `HasWeightZero w h` holds iff `w m = 0` on `h.coeff.support`. -/
@[grind =] theorem hasWeightZero_iff (w : M →+ ℤ) (h : AddMonoidAlgebra R M) :
    HasWeightZero w h ↔ ∀ m ∈ h.coeff.support, w m = 0 := by exact Iff.rfl

/-- `h` has `w`-weight zero if and only if `weightSlice w 0 h = h`. -/
theorem hasWeightZero_iff_weightSlice_eq_self (w : M →+ ℤ) (h : AddMonoidAlgebra R M) :
    HasWeightZero w h ↔ weightSlice w 0 h = h := by
  rw [hasWeightZero_iff, ← coeff_inj, weightSlice_def, coeff_ofCoeff, Finsupp.filter_eq_self_iff]
  simp

/-- The zero element `0 : AddMonoidAlgebra R M` has `w`-weight zero. -/
@[simp] theorem hasWeightZero_zero (w : M →+ ℤ) : HasWeightZero w (0 : AddMonoidAlgebra R M) := by
  simp [hasWeightZero_iff]

/-- The unit element `1 : AddMonoidAlgebra R M` has `w`-weight zero. -/
@[simp] theorem hasWeightZero_one (w : M →+ ℤ) : HasWeightZero w (1 : AddMonoidAlgebra R M) := by
  intro m hm
  obtain rfl : m = 0 := Finset.mem_singleton.mp (support_coeff_one_subset hm)
  exact map_zero w

/-- Having `(-w)`-weight zero is equivalent to having `w`-weight zero. -/
@[simp, grind =] theorem hasWeightZero_neg_hom_iff (w : M →+ ℤ) (h : AddMonoidAlgebra R M) :
    HasWeightZero (-w) h ↔ HasWeightZero w h := by simp [hasWeightZero_iff]

/-- Elements of `w`-weight zero are closed under addition. -/
theorem HasWeightZero.add {w : M →+ ℤ} {h₁ h₂ : AddMonoidAlgebra R M}
    (hh₁ : HasWeightZero w h₁) (hh₂ : HasWeightZero w h₂) : HasWeightZero w (h₁ + h₂) := by
  classical
  exact fun m hm ↦ (Finset.mem_union.mp (Finsupp.support_add hm)).elim (hh₁ m) (hh₂ m)

/-- A monomial `single a r` has `w`-weight zero whenever `w a = 0`. -/
theorem HasWeightZero.single {w : M →+ ℤ} {a : M} (ha : w a = 0) (r : R) :
    HasWeightZero w (single a r : AddMonoidAlgebra R M) := by
  intro m hm
  obtain rfl : m = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
  exact ha

private theorem supp_mul_weight {w : M →+ ℤ} {k₁ k₂ : ℤ} {f g : AddMonoidAlgebra R M}
    (hf : ∀ m ∈ f.coeff.support, w m = k₁) (hg : ∀ m ∈ g.coeff.support, w m = k₂) :
    ∀ m ∈ (f * g).coeff.support, w m = k₁ + k₂ := by
  classical
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  rw [map_add, hf m₁ hm₁, hg m₂ hm₂]

/-- Elements of `w`-weight zero are closed under multiplication. -/
theorem HasWeightZero.mul {w : M →+ ℤ} {h₁ h₂ : AddMonoidAlgebra R M}
    (hh₁ : HasWeightZero w h₁) (hh₂ : HasWeightZero w h₂) :
    HasWeightZero w (h₁ * h₂) := by
  intro m hm
  simpa using supp_mul_weight hh₁ hh₂ m hm

/-- Natural powers of an element of `w`-weight zero have `w`-weight zero. -/
theorem HasWeightZero.pow {w : M →+ ℤ} {h : AddMonoidAlgebra R M} (hh : HasWeightZero w h) :
    ∀ r : ℕ, HasWeightZero w (h ^ r)
  | 0 => hasWeightZero_one w
  | r + 1 => by rw [pow_succ]; exact (HasWeightZero.pow hh r).mul hh

/-- Finite weight-slice sum over any finite superset `S` of `f.coeff.support.image w`. -/
theorem sum_weightSlice_of_subset {w : M →+ ℤ} {f : AddMonoidAlgebra R M} {S : Finset ℤ}
    (hS : f.coeff.support.image w ⊆ S) : ∑ k ∈ S, weightSlice w k f = f := by
  ext m; rw [finset_sum_coeff]
  by_cases hfm : f.coeff m = 0
  · simp [hfm]
  · have hwm : w m ∈ S := hS (Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr hfm, rfl⟩)
    rw [Finset.sum_eq_single (w m) (fun k _ hk ↦ by simp [hk.symm]) (absurd hwm)]; simp

/-- Every `f : AddMonoidAlgebra R M` decomposes as `∑ k ∈ f.coeff.support.image w, f_{[w = k]}`. -/
theorem sum_weightSlice_eq_self (w : M →+ ℤ) (f : AddMonoidAlgebra R M) :
    ∑ k ∈ f.coeff.support.image w, weightSlice w k f = f :=
  sum_weightSlice_of_subset Finset.Subset.rfl

/-- Cauchy convolution formula for `(f * g)_{[w = k]}` over weight supersets `Sf` and `Sg`. -/
theorem weightSlice_mul_of_subset {w : M →+ ℤ} {f g : AddMonoidAlgebra R M}
    {Sf Sg : Finset ℤ} (hf : f.coeff.support.image w ⊆ Sf)
    (hg : g.coeff.support.image w ⊆ Sg) (k : ℤ) :
    weightSlice w k (f * g) =
      ∑ p ∈ (Sf ×ˢ Sg).filter (fun p ↦ p.1 + p.2 = k),
        weightSlice w p.1 f * weightSlice w p.2 g := by
  have hfg : f * g = ∑ p ∈ Sf ×ˢ Sg, weightSlice w p.1 f * weightSlice w p.2 g :=
    (congr_arg₂ (· * ·) (sum_weightSlice_of_subset hf).symm
      (sum_weightSlice_of_subset hg).symm).trans
      ((Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_product' _ _ _).symm)
  rw [hfg, weightSlice_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : ∀ m ∈ (weightSlice w p.1 f * weightSlice w p.2 g).coeff.support, w m = p.1 + p.2 :=
    supp_mul_weight (fun _ hm ↦ (Finset.mem_filter.mp hm).2)
      (fun _ hm ↦ (Finset.mem_filter.mp hm).2)
  split_ifs with hpk
  · exact weightSlice_eq_self_of_supp_subset fun m hm ↦ (hp m hm).trans hpk
  · exact weightSlice_eq_zero_of_supp_ne fun m hm hmk ↦ hpk ((hp m hm).symm.trans hmk)

/-- Cauchy convolution formula `(f * g)_{[w = k]} = ∑_{i + j = k} f_{[w = i]} * g_{[w = j]}`. -/
theorem weightSlice_mul (w : M →+ ℤ) (f g : AddMonoidAlgebra R M) (k : ℤ) :
    weightSlice w k (f * g) =
      ∑ p ∈ (f.coeff.support.image w ×ˢ g.coeff.support.image w).filter (fun p ↦ p.1 + p.2 = k),
        weightSlice w p.1 f * weightSlice w p.2 g :=
  weightSlice_mul_of_subset Finset.Subset.rfl Finset.Subset.rfl k

/-- Single-index Cauchy formula `(f * g)_{[w = k]} = ∑ i, f_{[w = i]} * g_{[w = k - i]}`. -/
theorem weightSlice_mul_eq_sum_sub (w : M →+ ℤ) (f g : AddMonoidAlgebra R M) (k : ℤ) :
    weightSlice w k (f * g) =
      ∑ i ∈ f.coeff.support.image w, weightSlice w i f * weightSlice w (k - i) g := by
  rw [weightSlice_mul]; symm
  refine Finset.sum_bij_ne_zero (fun i _ _ ↦ (i, k - i)) ?_
    (fun _ _ _ _ _ _ hpair ↦ (Prod.mk.inj hpair).1) ?_ (fun _ _ _ ↦ rfl)
  · intro i hi hne
    have hki : k - i ∈ g.coeff.support.image w := by
      by_contra hnot; exact right_ne_zero_of_mul hne (weightSlice_eq_zero_of_notMem_image hnot)
    simp [hi, hki]
  · rintro ⟨i, j⟩ hp hne
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain rfl : j = k - i := by omega
    exact ⟨i, hp.1.1, hne, rfl⟩

/-- Zero-weight slice linearity: `(h * u)_{[w = k]} = h * u_{[w = k]}` when `HasWeightZero w h`. -/
theorem HasWeightZero.weightSlice_mul {w : M →+ ℤ} {h : AddMonoidAlgebra R M}
    (hh : HasWeightZero w h) (u : AddMonoidAlgebra R M) (k : ℤ) :
    weightSlice w k (h * u) = h * weightSlice w k u := by
  have hhS : h.coeff.support.image w ⊆ {0} := fun i hi ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_singleton.mpr (hh m hm)
  rw [weightSlice_mul_of_subset hhS Finset.Subset.rfl k]
  have hfilter : (({0} : Finset ℤ) ×ˢ u.coeff.support.image w).filter (fun p ↦ p.1 + p.2 = k) =
      if k ∈ u.coeff.support.image w then {(0, k)} else ∅ := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    split_ifs with hk
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨⟨rfl, _⟩, _⟩ ↦ ⟨rfl, by omega⟩, fun ⟨rfl, rfl⟩ ↦ ⟨⟨rfl, hk⟩, by omega⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro ⟨rfl, hj⟩ hsum; rw [zero_add] at hsum; subst hsum; exact hk hj
  rw [hfilter]; split_ifs with hk
  · rw [Finset.sum_singleton, (hasWeightZero_iff_weightSlice_eq_self w h).mp hh]
  · rw [Finset.sum_empty, weightSlice_eq_zero_of_notMem_image hk, mul_zero]
end ConstantTermAndSlices
section GradingBridge
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M]
/-- Every `k`-th `w`-weight slice lies in `AddMonoidAlgebra.gradeBy R w k`. -/
theorem weightSlice_mem_gradeBy (w : M →+ ℤ) (k : ℤ) (f : AddMonoidAlgebra R M) :
    weightSlice w k f ∈ gradeBy R w k := by
  intro _ hm; exact (Finset.mem_filter.mp hm).2

/-- `HasWeightZero w h` coincides with membership in `AddMonoidAlgebra.gradeBy R w 0`. -/
@[grind =] theorem hasWeightZero_iff_mem_gradeBy (w : M →+ ℤ) (h : AddMonoidAlgebra R M) :
    HasWeightZero w h ↔ h ∈ gradeBy R w 0 := by exact Iff.rfl

variable (R) in
/-- Positive and negative witnesses for `HasWeightZero` on a nontrivial commutative semiring `R`. -/
theorem exists_hasWeightZero_and_not_hasWeightZero [Nontrivial R] :
    (∃ f : AddMonoidAlgebra R ℤ, f ≠ 0 ∧ HasWeightZero (AddMonoidHom.id ℤ) f) ∧
      ∃ g : AddMonoidAlgebra R ℤ, ¬HasWeightZero (AddMonoidHom.id ℤ) g := by
  refine ⟨⟨1, one_ne_zero, hasWeightZero_one _⟩, ⟨single 1 1, fun hg ↦ ?_⟩⟩
  have h10 : (1 : ℤ) = 0 := hg 1 (by simp [coeff_single])
  omega
end GradingBridge

/-! ### 2. Bundled Mutation Presentations, Uniqueness, Involution, and Shear Realization -/
section MutationPresentations
variable {R M : Type*} [Semiring R] [AddCommMonoid M]
/-- A bundled `(w, h)`-mutation presentation `c = (c_k)_{k ∈ ℤ}` of `f : AddMonoidAlgebra R M`. -/
@[ext]
structure MutationPresentation (w : M →+ ℤ) (h f : AddMonoidAlgebra R M) where
  /-- The finitely supported family `k ↦ c_k` of homogeneous slice factors. -/
  slice : ℤ →₀ AddMonoidAlgebra R M
  /-- Every nonzero monomial of `c_k` has `w`-weight `k`. -/
  supp_slice : ∀ k m, m ∈ (slice k).coeff.support → w m = k
  /-- Nonnegative `w`-weight slices of `f` equal `c_k` directly. -/
  slice_nonneg : ∀ k : ℤ, 0 ≤ k → weightSlice w k f = slice k
  /-- Strictly negative `w`-weight slices `f_{[w = -r]}` (`r ≥ 1`) factor as `h^r * c_{-r}`. -/
  slice_neg : ∀ r : ℕ, 1 ≤ r → weightSlice w (-(r : ℤ)) f = h ^ r * slice (-(r : ℤ))

namespace MutationPresentation
/-- Unified weight-slice formula `f_{[w = k]} = h^{(-k).toNat} * c_k` for all `k : ℤ`. -/
theorem weightSlice_eq_pow_mul_slice {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (c : MutationPresentation w h f) (k : ℤ) :
    weightSlice w k f = h ^ (-k).toNat * c.slice k := by
  by_cases hk : 0 ≤ k
  · rw [Int.toNat_of_nonpos (by omega), pow_zero, one_mul, c.slice_nonneg k hk]
  · push Not at hk
    have hr1 : 1 ≤ (-k).toNat := by omega
    have hkr : k = -((-k).toNat : ℤ) := by omega
    conv_lhs => rw [hkr]
    rw [c.slice_neg (-k).toNat hr1, ← hkr]

/-- Uniform finite-sum formula `∑ k ∈ c.slice.support, h^{(-k).toNat} * c.slice k = f`. -/
theorem sum_pow_mul_slice_eq_self {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (c : MutationPresentation w h f) :
    ∑ k ∈ c.slice.support, h ^ (-k).toNat * c.slice k = f := by
  classical
  let S : Finset ℤ := f.coeff.support.image w ∪ c.slice.support
  calc ∑ k ∈ c.slice.support, h ^ (-k).toNat * c.slice k
      = ∑ k ∈ S, h ^ (-k).toNat * c.slice k :=
          Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
            rw [Finsupp.notMem_support_iff.mp hk, mul_zero]
    _ = ∑ k ∈ S, weightSlice w k f :=
          Finset.sum_congr rfl fun k _ ↦ (c.weightSlice_eq_pow_mul_slice k).symm
    _ = f := sum_weightSlice_of_subset Finset.subset_union_left

/-- Finite presentation expansion `f = ∑_{k ≥ 0} c_k + ∑_{k < 0} h^{(-k).toNat} c_k`. -/
theorem sum_eq_self {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (c : MutationPresentation w h f) :
    f = ∑ k ∈ c.slice.support.filter (0 ≤ ·), c.slice k +
      ∑ k ∈ c.slice.support.filter (· < 0), h ^ (-k).toNat * c.slice k := by
  classical symm
  refine Eq.trans ?_ ((Finset.sum_filter_add_sum_filter_not c.slice.support (0 ≤ ·) _).trans
    c.sum_pow_mul_slice_eq_self)
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
    rw [Int.toNat_of_nonpos (by omega), pow_zero, one_mul]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp only [Finset.mem_filter, not_le]

/-- The algebraic Laurent mutation `μ_{w, h}(c) = ∑ k ∈ c.slice.support, h^{k.toNat} * c_k`. -/
def algebraicMutation {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (c : MutationPresentation w h f) : AddMonoidAlgebra R M :=
  c.slice.sum fun k ck ↦ h ^ k.toNat * ck

/-- Definitional unfolding of `MutationPresentation.algebraicMutation`. -/
theorem algebraicMutation_def {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (c : MutationPresentation w h f) :
    c.algebraicMutation = c.slice.sum fun k ck ↦ h ^ k.toNat * ck := by rfl

/-- Explicit decomposition `μ_{w, h}(c) = ∑_{k ≥ 1} h^k c_k + c_0 + ∑_{k < 0} c_k`. -/
theorem algebraicMutation_eq_pos_add_zero_add_neg {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (c : MutationPresentation w h f) :
    c.algebraicMutation =
      (∑ k ∈ c.slice.support.filter (1 ≤ ·), h ^ k.toNat * c.slice k) + c.slice 0 +
        ∑ k ∈ c.slice.support.filter (· < 0), c.slice k := by
  classical
  rw [algebraicMutation_def, Finsupp.sum,
    ← Finset.sum_filter_add_sum_filter_not c.slice.support (0 ≤ ·)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not (c.slice.support.filter (0 ≤ ·)) (1 ≤ ·)]
    rw [show (c.slice.support.filter (0 ≤ ·)).filter (1 ≤ ·) = c.slice.support.filter (1 ≤ ·) by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun hk ↦ ⟨hk.1.1, hk.2⟩, fun hk ↦ ⟨⟨hk.1, by omega⟩, hk.2⟩⟩,
      show (c.slice.support.filter (0 ≤ ·)).filter (fun k ↦ ¬1 ≤ k) =
          c.slice.support.filter (· = 0) by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun hk ↦ ⟨hk.1.1, by omega⟩, fun hk ↦ ⟨⟨hk.1, by omega⟩, by omega⟩⟩]
    congr 1; by_cases h0 : (0 : ℤ) ∈ c.slice.support
    · rw [show c.slice.support.filter (· = 0) = {0} by
        ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hk ↦ hk.2, fun hk ↦ ⟨hk ▸ h0, hk⟩⟩, Finset.sum_singleton]; simp
    · rw [show c.slice.support.filter (· = 0) = ∅ by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hk rfl; exact h0 hk, Finset.sum_empty, Finsupp.notMem_support_iff.mp h0]
  · rw [show c.slice.support.filter (fun k ↦ ¬0 ≤ k) = c.slice.support.filter (· < 0) by
      ext k; simp only [Finset.mem_filter, not_le]]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Int.toNat_of_nonpos (le_of_lt (Finset.mem_filter.mp hk).2), pow_zero, one_mul]

/-- Unified `w`-weight slice formula `(μ_{w, h}(c))_{[w = k]} = h^{k.toNat} * c_k`. -/
theorem weightSlice_algebraicMutation {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (hh : HasWeightZero w h) (c : MutationPresentation w h f) (k : ℤ) :
    weightSlice w k c.algebraicMutation = h ^ k.toNat * c.slice k := by
  classical
  rw [algebraicMutation_def, Finsupp.sum, weightSlice_sum]
  have hne : ∀ j, j ≠ k → weightSlice w k (h ^ j.toNat * c.slice j) = 0 := fun j hjk ↦
    weightSlice_eq_zero_of_supp_ne fun m hm ↦ by
      have hwj : w m = j := by simpa using supp_mul_weight (hh.pow j.toNat) (c.supp_slice j) m hm
      omega
  by_cases hks : k ∈ c.slice.support
  · rw [Finset.sum_eq_single k (fun j _ ↦ hne j) (absurd hks)]
    exact weightSlice_eq_self_of_supp_subset fun m hm ↦ by
      simpa using supp_mul_weight (hh.pow k.toNat) (c.supp_slice k) m hm
  · rw [Finsupp.notMem_support_iff.mp hks, mul_zero]
    exact Finset.sum_eq_zero fun j hj ↦ hne j fun heq ↦ hks (heq ▸ hj)

/-- For `k ≥ 0`, `(c.algebraicMutation)_{[w = k]} = h^{k.toNat} * c_k`. -/
theorem weightSlice_algebraicMutation_of_nonneg {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (hh : HasWeightZero w h) (c : MutationPresentation w h f) {k : ℤ} (hk : 0 ≤ k) :
    weightSlice w k c.algebraicMutation = h ^ k.toNat * c.slice k := by
  have hknat : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
  rw [← hknat, c.weightSlice_algebraicMutation hh (k.toNat : ℤ), Int.toNat_natCast]

/-- For `r : ℕ`, `(c.algebraicMutation)_{[w = r]} = h^r * c_r`. -/
@[simp, grind =] theorem weightSlice_algebraicMutation_natCast {w : M →+ ℤ}
    {h f : AddMonoidAlgebra R M} (hh : HasWeightZero w h) (c : MutationPresentation w h f)
    (r : ℕ) : weightSlice w (r : ℤ) c.algebraicMutation = h ^ r * c.slice (r : ℤ) := by
  simpa using c.weightSlice_algebraicMutation hh (r : ℤ)

/-- For `k < 0`, `(c.algebraicMutation)_{[w = k]} = c_k`. -/
theorem weightSlice_algebraicMutation_of_neg {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (hh : HasWeightZero w h) (c : MutationPresentation w h f) {k : ℤ} (hk : k < 0) :
    weightSlice w k c.algebraicMutation = c.slice k := by
  rw [c.weightSlice_algebraicMutation hh k, Int.toNat_of_nonpos (le_of_lt hk), pow_zero, one_mul]

/-- Dual `(-w, h)`-mutation presentation `c'` of `c.algebraicMutation` with `c'_l = c_{-l}`. -/
def dual {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (hh : HasWeightZero w h) (c : MutationPresentation w h f) :
    MutationPresentation (-w) h c.algebraicMutation where
  slice := c.slice.equivMapDomain (Equiv.neg ℤ)
  supp_slice l m hm := by
    rw [Finsupp.equivMapDomain_apply, Equiv.neg_symm, Equiv.neg_apply] at hm
    simp [c.supp_slice (-l) m hm]
  slice_nonneg l hl := by
    rw [weightSlice_neg_hom, Finsupp.equivMapDomain_apply, Equiv.neg_symm, Equiv.neg_apply]
    by_cases hl0 : l = 0
    · subst hl0; simpa using c.weightSlice_algebraicMutation hh 0
    · exact c.weightSlice_algebraicMutation_of_neg hh (by omega)
  slice_neg r hr := by
    rw [weightSlice_neg_hom, neg_neg, Finsupp.equivMapDomain_apply, Equiv.neg_symm,
      Equiv.neg_apply, neg_neg]
    simpa using c.weightSlice_algebraicMutation_of_nonneg hh (by omega : 0 ≤ (r : ℤ))

/-- The `l`-th slice of the dual presentation `c.dual hh` equals `c.slice (-l)`. -/
@[simp, grind =] theorem dual_slice_apply {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (hh : HasWeightZero w h) (c : MutationPresentation w h f) (l : ℤ) :
    (c.dual hh).slice l = c.slice (-l) := by simp [dual]

/-- Involutive duality of algebraic Laurent mutations: `(c.dual hh).algebraicMutation = f`. -/
@[simp, grind =] theorem algebraicMutation_dual {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (hh : HasWeightZero w h) (c : MutationPresentation w h f) :
    (c.dual hh).algebraicMutation = f := by
  classical
  have hsupp : (c.dual hh).slice.support = c.slice.support.map (Equiv.neg ℤ).toEmbedding := by
    ext l
    simp only [Finsupp.mem_support_iff, dual_slice_apply, Finset.mem_map_equiv, Equiv.neg_symm,
      Equiv.neg_apply]
  rw [algebraicMutation_def, Finsupp.sum]
  simp_rw [dual_slice_apply]
  rw [hsupp, Finset.sum_map]
  change ∑ k ∈ c.slice.support, h ^ (-k).toNat * c.slice (- -k) = f
  exact (Finset.sum_congr rfl fun k _ ↦ by rw [neg_neg]).trans c.sum_pow_mul_slice_eq_self
end MutationPresentation
end MutationPresentations
section Uniqueness
variable {R M : Type*} [CommRing R] [AddCommGroup M]
namespace MutationPresentation
/-- If `h` is a nonzerodivisor in `AddMonoidAlgebra R M`, any `f` admits at most one
`(w, h)`-mutation presentation (`c₁ = c₂`). -/
theorem eq_of_mem_nonZeroDivisors {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (hh : h ∈ nonZeroDivisors (AddMonoidAlgebra R M))
    (c₁ c₂ : MutationPresentation w h f) : c₁ = c₂ := by
  ext k : 2; by_cases hk : 0 ≤ k
  · rw [← c₁.slice_nonneg k hk, ← c₂.slice_nonneg k hk]
  · push Not at hk; let r : ℕ := (-k).toNat
    have hr1 : 1 ≤ r := by omega
    have hkr : k = -(r : ℤ) := by omega
    rw [hkr]
    have hsub : h ^ r * (c₁.slice (-(r : ℤ)) - c₂.slice (-(r : ℤ))) = 0 := by
      rw [mul_sub, ← c₁.slice_neg r hr1, ← c₂.slice_neg r hr1, sub_self]
    exact sub_eq_zero.mp ((Submonoid.pow_mem _ hh r).1 _ hsub)

/-- `Subsingleton` uniqueness of `(w, h)`-mutation presentations when `h` is a nonzerodivisor. -/
theorem subsingleton_of_mem_nonZeroDivisors {w : M →+ ℤ} {h f : AddMonoidAlgebra R M}
    (hh : h ∈ nonZeroDivisors (AddMonoidAlgebra R M)) :
    Subsingleton (MutationPresentation w h f) := ⟨eq_of_mem_nonZeroDivisors hh⟩

/-- Over an integral domain `R` and torsion-free abelian group `M`, any `h ≠ 0` gives unique
`(w, h)`-mutation presentations. -/
theorem eq_of_isDomain_of_ne_zero [IsDomain R] [IsAddTorsionFree M]
    {w : M →+ ℤ} {h f : AddMonoidAlgebra R M} (hh : h ≠ 0)
    (c₁ c₂ : MutationPresentation w h f) : c₁ = c₂ := by
  let _ : HasUniqueDiv M := IsAddTorsionFree.hasUniqueDiv
  exact eq_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hh) c₁ c₂

/-- `Subsingleton` uniqueness of `(w, h)`-mutation presentations over an integral domain `R` and
torsion-free abelian group `M` whenever `h ≠ 0`. -/
theorem subsingleton_of_isDomain_of_ne_zero [IsDomain R] [IsAddTorsionFree M]
    {w : M →+ ℤ} {h f : AddMonoidAlgebra R M} (hh : h ≠ 0) :
    Subsingleton (MutationPresentation w h f) := ⟨eq_of_isDomain_of_ne_zero hh⟩
end MutationPresentation
end Uniqueness
section ShearRealization
variable {R M : Type*} [CommSemiring R] [AddCommGroup M]
/-- The additive shear automorphism `τ_{w, a}(m) = m + w(m) • a` of `M` for `w a = 0`. -/
def shearAddEquiv (w : M →+ ℤ) {a : M} (ha : w a = 0) : M ≃+ M where
  toFun m := m + w m • a
  invFun m := m + w m • (-a)
  left_inv m := by simp [ha]
  right_inv m := by simp [ha]
  map_add' m₁ m₂ := by simp only [map_add, add_zsmul]; abel

/-- Evaluation formula for `shearAddEquiv w ha`: `τ_{w, a}(m) = m + w m • a`. -/
@[simp, grind =] theorem shearAddEquiv_apply (w : M →+ ℤ) {a : M} (ha : w a = 0) (m : M) :
    shearAddEquiv w ha m = m + w m • a := by rfl

/-- The inverse of `shearAddEquiv w ha` is the negated-direction shear `τ_{w, -a}`. -/
@[simp, grind =] theorem shearAddEquiv_symm (w : M →+ ℤ) {a : M} (ha : w a = 0) :
    (shearAddEquiv w ha).symm = shearAddEquiv w (a := -a) (by simp [ha]) := by ext m; rfl

/-- The shear automorphism along `a = 0` is the identity equivalence `AddEquiv.refl M`. -/
@[simp, grind =] theorem shearAddEquiv_zero (w : M →+ ℤ) :
    shearAddEquiv w (map_zero w) = AddEquiv.refl M := by ext m; simp

/-- The shear automorphism `shearAddEquiv w ha` preserves `w`-weights (`w (τ_{w, a} m) = w m`). -/
theorem weight_shearAddEquiv (w : M →+ ℤ) {a : M} (ha : w a = 0) (m : M) :
    w (shearAddEquiv w ha m) = w m := by simp [ha]

private theorem domCongr_shearAddEquiv_of_supp_eq {w : M →+ ℤ} {a : M} (ha : w a = 0)
    {u : AddMonoidAlgebra R M} {k : ℤ} (hu : ∀ m ∈ u.coeff.support, w m = k) :
    domCongr R R (shearAddEquiv w ha) u = single (k • a) 1 * u := by
  ext m
  rw [coeff_domCongr, shearAddEquiv_symm, shearAddEquiv_apply, zsmul_neg, ← sub_eq_add_neg,
    coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  by_cases hwm : w m = k
  · rw [hwm]
  · have h0 : ∀ x : M, w x ≠ k → u.coeff x = 0 := fun x hxk ↦ by
      by_contra hne; exact hxk (hu x (Finsupp.mem_support_iff.mpr hne))
    rw [h0 _ (by simp [ha, hwm]), h0 _ (by simp [ha, hwm])]

/-- Pure-monomial mutation (`h = single a 1` with `w a = 0`) is realized globally by
`AddMonoidAlgebra.domCongr R R (shearAddEquiv w ha)`. -/
theorem MutationPresentation.domCongr_shearAddEquiv_eq_algebraicMutation
    {w : M →+ ℤ} {a : M} (ha : w a = 0) {f : AddMonoidAlgebra R M}
    (c : MutationPresentation w (single a 1) f) :
    domCongr R R (shearAddEquiv w ha) f = c.algebraicMutation := by
  classical
  calc domCongr R R (shearAddEquiv w ha) f
      = ∑ k ∈ c.slice.support,
          domCongr R R (shearAddEquiv w ha) ((single a (1 : R)) ^ (-k).toNat * c.slice k) := by
          rw [← map_sum, c.sum_pow_mul_slice_eq_self]
    _ = ∑ k ∈ c.slice.support, (single a (1 : R)) ^ k.toNat * c.slice k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsupp_term :
              ∀ m ∈ ((single a (1 : R)) ^ (-k).toNat * c.slice k).coeff.support, w m = k :=
            fun m hm ↦ by
              simpa using
                supp_mul_weight ((HasWeightZero.single ha 1).pow (-k).toNat) (c.supp_slice k) m hm
          rw [domCongr_shearAddEquiv_of_supp_eq ha hsupp_term, single_pow, one_pow, single_pow,
            one_pow, ← mul_assoc, single_mul_single, one_mul]
          rw [show k • a + (-k).toNat • a = k.toNat • a by
            rw [← natCast_zsmul, ← natCast_zsmul, ← add_zsmul]; congr 1; omega]
    _ = c.algebraicMutation := by rw [c.algebraicMutation_def, Finsupp.sum]
end ShearRealization

/-! ### 3. Automorphism and Mutation Invariance of Constant-Term Periods -/
section PeriodInvariance
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M]
/-- Every additive automorphism `α : M ≃+ M` preserves `coeff 0` under `domCongr`. -/
theorem coeff_zero_domCongr (α : M ≃+ M) (f : AddMonoidAlgebra R M) :
    (domCongr R R α f).coeff 0 = f.coeff 0 := by rw [coeff_domCongr, map_zero]

/-- Constant-term period invariance under additive group automorphisms `α : M ≃+ M`. -/
@[simp, grind =] theorem constantTermPeriod_domCongr (α : M ≃+ M) (f : AddMonoidAlgebra R M)
    (n : ℕ) : constantTermPeriod (domCongr R R α f) n = constantTermPeriod f n := by
  rw [constantTermPeriod_def, ← map_pow, coeff_zero_domCongr, constantTermPeriod_def]

private theorem supp_prod_weight {ι : Type*} {w : M →+ ℤ} (s : Finset ι) (d : ι → ℤ)
    (a : ι → AddMonoidAlgebra R M) (ha : ∀ i ∈ s, ∀ m ∈ (a i).coeff.support, w m = d i) :
    ∀ m ∈ (∏ i ∈ s, a i).coeff.support, w m = ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro m hm; simp only [Finset.prod_empty, Finset.sum_empty] at hm ⊢
      obtain rfl : m = 0 := Finset.mem_singleton.mp (support_coeff_one_subset hm)
      exact map_zero w
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact supp_mul_weight (ha i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

/-- Zero-weight slice invariance under algebraic Laurent mutations:
`(φ * f^n)_{[w = 0]} = (φ * c.algebraicMutation^n)_{[w = 0]}`. -/
theorem MutationPresentation.weightSlice_zero_mul_pow_eq
    {w : M →+ ℤ} {h f : AddMonoidAlgebra R M} (hh : HasWeightZero w h)
    (c : MutationPresentation w h f) {φ : AddMonoidAlgebra R M} (hφ : HasWeightZero w φ)
    (n : ℕ) :
    weightSlice w 0 (φ * f ^ n) = weightSlice w 0 (φ * c.algebraicMutation ^ n) := by
  classical
  rw [hφ.weightSlice_mul, hφ.weightSlice_mul]; congr 1
  let g := c.algebraicMutation
  let S : Finset ℤ := f.coeff.support.image w ∪ (g.coeff.support.image w ∪ c.slice.support)
  have hf_pow : f ^ n = ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      ∏ j : Fin n, h ^ (-p j).toNat * c.slice (p j) :=
    (congr_arg (· ^ n) ((sum_weightSlice_of_subset Finset.subset_union_left).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ c.weightSlice_eq_pow_mul_slice k))).trans
      (Finset.sum_pow' _ _ _)
  have hg_pow : g ^ n = ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      ∏ j : Fin n, h ^ (p j).toNat * c.slice (p j) :=
    (congr_arg (· ^ n) ((sum_weightSlice_of_subset
        (Finset.subset_union_left.trans Finset.subset_union_right)).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ c.weightSlice_algebraicMutation hh k))).trans
      (Finset.sum_pow' _ _ _)
  rw [hf_pow, hg_pow, weightSlice_sum, weightSlice_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsupp_f : ∀ m ∈ (∏ j : Fin n, h ^ (-p j).toNat * c.slice (p j)).coeff.support,
      w m = ∑ j : Fin n, p j :=
    supp_prod_weight Finset.univ p _ fun j _ m hm ↦ by
      simpa using supp_mul_weight (hh.pow (-p j).toNat) (c.supp_slice (p j)) m hm
  have hsupp_g : ∀ m ∈ (∏ j : Fin n, h ^ (p j).toNat * c.slice (p j)).coeff.support,
      w m = ∑ j : Fin n, p j :=
    supp_prod_weight Finset.univ p _ fun j _ m hm ↦ by
      simpa using supp_mul_weight (hh.pow (p j).toNat) (c.supp_slice (p j)) m hm
  by_cases hp0 : ∑ j : Fin n, p j = 0
  · rw [weightSlice_eq_self_of_supp_subset fun m hm ↦ (hsupp_f m hm).trans hp0,
      weightSlice_eq_self_of_supp_subset fun m hm ↦ (hsupp_g m hm).trans hp0,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum]
    have hsum_diff : ((∑ j : Fin n, (p j).toNat : ℕ) : ℤ) - ((∑ j : Fin n, (-p j).toNat : ℕ) : ℤ) =
        ∑ j : Fin n, p j := by
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by omega
    rw [show ∑ j : Fin n, (-p j).toNat = ∑ j : Fin n, (p j).toNat by omega]
  · rw [weightSlice_eq_zero_of_supp_ne fun m hm h0 ↦ hp0 ((hsupp_f m hm).symm.trans h0),
      weightSlice_eq_zero_of_supp_ne fun m hm h0 ↦ hp0 ((hsupp_g m hm).symm.trans h0)]

/-- Constant-term period invariance under algebraic Laurent mutations:
`constantTermPeriod f n = constantTermPeriod c.algebraicMutation n` for all `n : ℕ`. -/
theorem MutationPresentation.constantTermPeriod_algebraicMutation
    {w : M →+ ℤ} {h f : AddMonoidAlgebra R M} (hh : HasWeightZero w h)
    (c : MutationPresentation w h f) (n : ℕ) :
    constantTermPeriod f n = constantTermPeriod c.algebraicMutation n := by
  have hslice := c.weightSlice_zero_mul_pow_eq hh (hasWeightZero_one w) n
  rw [one_mul, one_mul] at hslice
  simpa [constantTermPeriod_def, coeff_weightSlice, map_zero] using
    congr_arg (fun p ↦ p.coeff 0) hslice

/-- Coefficient-level form of mutation period invariance:
`(f^n).coeff 0 = (c.algebraicMutation^n).coeff 0` for all `n : ℕ`. -/
theorem MutationPresentation.coeff_zero_pow_algebraicMutation
    {w : M →+ ℤ} {h f : AddMonoidAlgebra R M} (hh : HasWeightZero w h)
    (c : MutationPresentation w h f) (n : ℕ) :
    (f ^ n).coeff 0 = (c.algebraicMutation ^ n).coeff 0 := by
  exact c.constantTermPeriod_algebraicMutation hh n
end PeriodInvariance

/-! ### 4. Mirror Del Pezzo Mutation Between `ℙ¹ × ℙ¹` and `ℙ(1, 1, 2)` and Separation from `ℙ²` -/
section MirrorDelPezzo
/-- Diagonal difference weight homomorphism `w(m₀, m₁) = m₀ - m₁` on `Fin 2 → ℤ`. -/
def delPezzoWeightHom : (Fin 2 → ℤ) →+ ℤ where
  toFun m := m 0 - m 1
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply]; omega

/-- Evaluation formula `delPezzoWeightHom m = m 0 - m 1`. -/
@[simp, grind =] theorem delPezzoWeightHom_apply (m : Fin 2 → ℤ) :
    delPezzoWeightHom m = m 0 - m 1 := by rfl

/-- Zero-weight slice factor `h = 1 + x y` (`1 + single ![1, 1] 1`) in `ℤ[ℤ²]`. -/
def delPezzoSliceFactor : AddMonoidAlgebra ℤ (Fin 2 → ℤ) := 1 + single ![1, 1] 1

/-- Definitional unfolding of `delPezzoSliceFactor`. -/
theorem delPezzoSliceFactor_def : delPezzoSliceFactor = 1 + single ![1, 1] 1 := by rfl

/-- The slice factor `delPezzoSliceFactor = 1 + x y` has `delPezzoWeightHom`-weight zero. -/
theorem hasWeightZero_delPezzoSliceFactor :
    HasWeightZero delPezzoWeightHom delPezzoSliceFactor := by
  rw [delPezzoSliceFactor_def]
  exact (hasWeightZero_one delPezzoWeightHom).add
    (HasWeightZero.single (by simp [delPezzoWeightHom_apply]) 1)

/-- The `ℙ¹ × ℙ¹` diamond mirror Laurent polynomial `f_⋄ = x + x⁻¹ + y + y⁻¹`. -/
def diamondMirrorPoly : AddMonoidAlgebra ℤ (Fin 2 → ℤ) :=
  single ![1, 0] 1 + single ![-1, 0] 1 + single ![0, 1] 1 + single ![0, -1] 1

/-- Definitional unfolding of `diamondMirrorPoly`. -/
theorem diamondMirrorPoly_def :
    diamondMirrorPoly =
      single ![1, 0] 1 + single ![-1, 0] 1 + single ![0, 1] 1 + single ![0, -1] 1 := by rfl

/-- The `ℙ(1, 1, 2)` triangular mirror Laurent polynomial `g_△ = x² y + 2 x + y⁻¹ + x⁻¹`. -/
def weightedP112MirrorPoly : AddMonoidAlgebra ℤ (Fin 2 → ℤ) :=
  single ![2, 1] 1 + single ![1, 0] 2 + single ![0, -1] 1 + single ![-1, 0] 1

/-- Definitional unfolding of `weightedP112MirrorPoly`. -/
theorem weightedP112MirrorPoly_def :
    weightedP112MirrorPoly =
      single ![2, 1] 1 + single ![1, 0] 2 + single ![0, -1] 1 + single ![-1, 0] 1 := by rfl

/-- The `ℙ²` mirror Laurent polynomial `f_{ℙ²} = x + y + x⁻¹ y⁻¹`. -/
def p2MirrorPoly : AddMonoidAlgebra ℤ (Fin 2 → ℤ) :=
  single ![1, 0] 1 + single ![0, 1] 1 + single ![-1, -1] 1

/-- Definitional unfolding of `p2MirrorPoly`. -/
theorem p2MirrorPoly_def :
    p2MirrorPoly = single ![1, 0] 1 + single ![0, 1] 1 + single ![-1, -1] 1 := by rfl

/-- Explicit `(delPezzoWeightHom, 1 + x y)`-mutation presentation of `diamondMirrorPoly` with
`c_1 = x + y⁻¹`, `c_{-1} = x⁻¹`, and `c_k = 0` for `k ∉ {1, -1}`. -/
def diamondMutationPresentation :
    MutationPresentation delPezzoWeightHom delPezzoSliceFactor diamondMirrorPoly where
  slice := Finsupp.single (1 : ℤ) (single ![1, 0] 1 + single ![0, -1] 1) +
    Finsupp.single (-1 : ℤ) (single ![-1, 0] 1)
  supp_slice k m hm := by
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hm
    by_cases hk1 : (1 : ℤ) = k
    · subst hk1; simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by omega, add_zero] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2 <;>
        (obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ‹_›); simp)
    · by_cases hkm1 : (-1 : ℤ) = k
      · subst hkm1; simp only [show (1 : ℤ) ≠ -1 by omega, ↓reduceIte, zero_add] at hm
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hm); simp
      · simp [hk1, hkm1] at hm
  slice_nonneg k hk := by
    rw [diamondMirrorPoly_def, weightSlice_add, weightSlice_add, weightSlice_add,
      weightSlice_single, weightSlice_single, weightSlice_single, weightSlice_single,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [delPezzoWeightHom_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hk1 : k = 1
    · subst hk1; simp [add_comm]
    · simp [show (1 : ℤ) ≠ k from Ne.symm hk1, show (-1 : ℤ) ≠ k by omega]
  slice_neg r hr := by
    rw [diamondMirrorPoly_def, weightSlice_add, weightSlice_add, weightSlice_add,
      weightSlice_single, weightSlice_single, weightSlice_single, weightSlice_single,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hr1 : r = 1
    · subst hr1
      simp only [Nat.cast_one, delPezzoWeightHom_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, zero_sub, sub_neg_eq_add, show (1 : ℤ) ≠ -1 by omega, ↓reduceIte, zero_add,
        add_zero, pow_one, delPezzoSliceFactor_def, add_mul, one_mul, single_mul_single]
      rw [show (![1, 1] : Fin 2 → ℤ) + ![-1, 0] = ![0, 1] by decide]
    · simp only [delPezzoWeightHom_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp [show (1 : ℤ) ≠ -(r : ℤ) by omega, show (-1 : ℤ) ≠ -(r : ℤ) by omega]

/-- Weight-`1` slice of `diamondMutationPresentation`: `x + y⁻¹`. -/
@[simp, grind =] theorem diamondMutationPresentation_slice_one :
    diamondMutationPresentation.slice 1 = single ![1, 0] 1 + single ![0, -1] 1 := by
  simp [diamondMutationPresentation]

/-- Weight-`(-1)` slice of `diamondMutationPresentation`: `x⁻¹`. -/
@[simp, grind =] theorem diamondMutationPresentation_slice_neg_one :
    diamondMutationPresentation.slice (-1) = single ![-1, 0] 1 := by
  simp [diamondMutationPresentation]

/-- Every slice of `diamondMutationPresentation` at weight `k ∉ {1, -1}` vanishes. -/
@[simp, grind =] theorem diamondMutationPresentation_slice_of_ne {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) : diamondMutationPresentation.slice k = 0 := by
  simp only [diamondMutationPresentation, Finsupp.add_apply, Finsupp.single_apply]
  rw [ite_eq_right (Ne.symm hk1), ite_eq_right (Ne.symm hkm1), add_zero]

/-- The algebraic mutation of `diamondMutationPresentation` along `(w, 1 + x y)` is
`weightedP112MirrorPoly = x² y + 2 x + y⁻¹ + x⁻¹`. -/
theorem algebraicMutation_diamondMutationPresentation :
    diamondMutationPresentation.algebraicMutation = weightedP112MirrorPoly := by
  rw [MutationPresentation.algebraicMutation_def, Finsupp.sum,
    Finset.sum_subset (s₂ := {1, -1}) (fun k hk ↦ by
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finsupp.mem_support_iff.mp hk (diamondMutationPresentation_slice_of_ne hnot.1 hnot.2))
      (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, mul_zero]),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Int.toNat_one, pow_one, diamondMutationPresentation_slice_one,
    show (-1 : ℤ).toNat = 0 by rfl, pow_zero, one_mul, diamondMutationPresentation_slice_neg_one,
    delPezzoSliceFactor_def, add_mul, mul_add, single_mul_single]
  rw [show (![1, 1] : Fin 2 → ℤ) + ![1, 0] = ![2, 1] by decide,
    show (![1, 1] : Fin 2 → ℤ) + ![0, -1] = ![1, 0] by decide, weightedP112MirrorPoly_def,
    show (single ![1, 0] 2 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) =
      single ![1, 0] 1 + single ![1, 0] 1 by rw [← single_add]; rfl]
  abel

/-- Explicit Newton support of `diamondMirrorPoly`: `{![1, 0], ![-1, 0], ![0, 1], ![0, -1]}`. -/
theorem support_diamondMirrorPoly :
    diamondMirrorPoly.coeff.support = {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} := by
  ext m
  simp only [diamondMirrorPoly_def, coeff_add, Finsupp.mem_support_iff, Finsupp.add_apply,
    coeff_single, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hm ↦ ?_, fun hm ↦ by rcases hm with rfl | rfl | rfl | rfl <;> decide⟩
  by_contra hnot; push Not at hnot
  simp [hnot.1.symm, hnot.2.1.symm, hnot.2.2.1.symm, hnot.2.2.2.symm] at hm

/-- Negative witness for `HasWeightZero`: `diamondMirrorPoly` does not have
`delPezzoWeightHom`-weight zero because `![1, 0]` lies in its support with weight `1 ≠ 0`. -/
theorem not_hasWeightZero_diamondMirrorPoly :
    ¬ HasWeightZero delPezzoWeightHom diamondMirrorPoly := fun h ↦ by
  have h10 : delPezzoWeightHom ![1, 0] = 0 := h ![1, 0] (by rw [support_diamondMirrorPoly]; simp)
  simp at h10

/-- The Newton support of `diamondMirrorPoly` has cardinality `4`. -/
theorem card_support_diamondMirrorPoly : diamondMirrorPoly.coeff.support.card = 4 := by
  rw [support_diamondMirrorPoly]; decide

/-- Every monomial in the Newton support of `diamondMirrorPoly` has coefficient `1`. -/
theorem coeff_diamondMirrorPoly_of_mem_support {m : Fin 2 → ℤ}
    (hm : m ∈ diamondMirrorPoly.coeff.support) : diamondMirrorPoly.coeff m = 1 := by
  rw [support_diamondMirrorPoly] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  simp only [diamondMirrorPoly_def, coeff_add, Finsupp.add_apply, coeff_single,
    Finsupp.single_apply]
  rcases hm with rfl | rfl | rfl | rfl <;> decide

/-- Explicit Newton support `{![2, 1], ![1, 0], ![0, -1], ![-1, 0]}` of
`weightedP112MirrorPoly`. -/
theorem support_weightedP112MirrorPoly :
    weightedP112MirrorPoly.coeff.support = {![2, 1], ![1, 0], ![0, -1], ![-1, 0]} := by
  ext m
  simp only [weightedP112MirrorPoly_def, coeff_add, Finsupp.mem_support_iff, Finsupp.add_apply,
    coeff_single, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hm ↦ ?_, fun hm ↦ by rcases hm with rfl | rfl | rfl | rfl <;> decide⟩
  by_contra hnot; push Not at hnot
  simp [hnot.1.symm, hnot.2.1.symm, hnot.2.2.1.symm, hnot.2.2.2.symm] at hm

/-- The edge midpoint `![1, 0]` of `weightedP112MirrorPoly` carries binomial coefficient `2`. -/
@[simp, grind =] theorem coeff_edgeMidpoint_weightedP112MirrorPoly :
    weightedP112MirrorPoly.coeff ![1, 0] = 2 := by
  simp only [weightedP112MirrorPoly_def, coeff_add, Finsupp.add_apply, coeff_single,
    Finsupp.single_apply]; decide

/-- The three vertices `{![2, 1], ![0, -1], ![-1, 0]}` of the `ℙ(1, 1, 2)` Newton triangle. -/
def weightedP112Vertices : Finset (Fin 2 → ℤ) := {![2, 1], ![0, -1], ![-1, 0]}

/-- Definitional unfolding of `weightedP112Vertices`. -/
theorem weightedP112Vertices_def : weightedP112Vertices = {![2, 1], ![0, -1], ![-1, 0]} := by rfl

/-- The `ℙ(1, 1, 2)` Newton vertex set `weightedP112Vertices` has cardinality `3`. -/
@[simp, grind =] theorem card_weightedP112Vertices : weightedP112Vertices.card = 3 := by
  rw [weightedP112Vertices_def]; decide

private theorem intToRatVec_pair (a b : ℤ) :
    AlgebraicGeometry.intToRatVec 2 ![a, b] = ![(a : ℚ), (b : ℚ)] := by
  ext i; fin_cases i <;> simp

/-- In `ℚ²`, `(1, 0)` is the exact midpoint of the vertices `(2, 1)` and `(0, -1)`. -/
theorem midpoint_weightedP112Vertices :
    midpoint ℚ (AlgebraicGeometry.intToRatVec 2 ![2, 1])
      (AlgebraicGeometry.intToRatVec 2 ![0, -1]) =
      AlgebraicGeometry.intToRatVec 2 ![1, 0] := by
  ext i; fin_cases i <;> simp [midpoint_eq_smul_add, invOf_eq_inv]

/-- The lattice point `(1, 0)` lies in the rational convex hull of `weightedP112Vertices`. -/
theorem edgeMidpoint_mem_convexHull_weightedP112Vertices :
    AlgebraicGeometry.intToRatVec 2 ![1, 0] ∈
      convexHull ℚ
        (AlgebraicGeometry.intToRatVec 2 '' (weightedP112Vertices : Set (Fin 2 → ℤ))) := by
  rw [← midpoint_weightedP112Vertices]
  exact segment_subset_convexHull
    (s := AlgebraicGeometry.intToRatVec 2 '' (weightedP112Vertices : Set (Fin 2 → ℤ)))
    ⟨![2, 1], by simp [weightedP112Vertices_def], rfl⟩
    ⟨![0, -1], by simp [weightedP112Vertices_def], rfl⟩ (midpoint_mem_segment _ _)

private theorem mem_extremePoints_finset_convexHull {s : Finset (Fin 2 → ℚ)} {x φ : Fin 2 → ℚ}
    (hxs : x ∈ s)
    (hstrict : ∀ y ∈ s, y ≠ x → φ 0 * y 0 + φ 1 * y 1 < φ 0 * x 0 + φ 1 * x 1) :
    x ∈ (convexHull ℚ (s : Set (Fin 2 → ℚ))).extremePoints ℚ := by
  have hys_le : ∀ y ∈ s, φ 0 * y 0 + φ 1 * y 1 ≤ φ 0 * x 0 + φ 1 * x 1 := fun y hy ↦ by
    by_cases hyx : y = x <;> [exact hyx ▸ le_rfl; exact le_of_lt (hstrict y hy hyx)]
  have hle : ∀ z ∈ convexHull ℚ (s : Set (Fin 2 → ℚ)),
      φ 0 * z 0 + φ 1 * z 1 ≤ φ 0 * x 0 + φ 1 * x 1 := fun z hz ↦ by
    refine convexHull_min (s := (s : Set (Fin 2 → ℚ)))
      (t := {z : Fin 2 → ℚ | φ 0 * z 0 + φ 1 * z 1 ≤ φ 0 * x 0 + φ 1 * x 1})
      (fun y hy ↦ hys_le y hy) (fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_) hz
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
    linarith [mul_le_mul_of_nonneg_left hz₁ ha, mul_le_mul_of_nonneg_left hz₂ hb,
      show (a + b) * (φ 0 * x 0 + φ 1 * x 1) = φ 0 * x 0 + φ 1 * x 1 by rw [hab, one_mul]]
  have heq_of_val : ∀ z ∈ convexHull ℚ (s : Set (Fin 2 → ℚ)),
      φ 0 * z 0 + φ 1 * z 1 = φ 0 * x 0 + φ 1 * x 1 → z = x := fun z hz hval ↦ by
    obtain ⟨w, hw0, hw1, hcm⟩ := Finset.mem_convexHull.mp hz
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm; subst hcm
    have hsum : ∑ y ∈ s, w y * ((φ 0 * x 0 + φ 1 * x 1) - (φ 0 * y 0 + φ 1 * y 1)) = 0 := by
      rw [show (∑ y ∈ s, w y • id y) 0 = ∑ y ∈ s, w y * y 0 by
          simp [Finset.sum_apply, smul_eq_mul],
        show (∑ y ∈ s, w y • id y) 1 = ∑ y ∈ s, w y * y 1 by
          simp [Finset.sum_apply, smul_eq_mul]] at hval
      calc ∑ y ∈ s, w y * ((φ 0 * x 0 + φ 1 * x 1) - (φ 0 * y 0 + φ 1 * y 1))
          = (∑ y ∈ s, w y) * (φ 0 * x 0 + φ 1 * x 1) -
              (φ 0 * ∑ y ∈ s, w y * y 0 + φ 1 * ∑ y ∈ s, w y * y 1) := by
            simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum, mul_add,
              Finset.sum_add_distrib, mul_left_comm]
        _ = 0 := by rw [hw1, hval]; ring
    have hterm_eq : ∀ y ∈ s, w y * ((φ 0 * x 0 + φ 1 * x 1) - (φ 0 * y 0 + φ 1 * y 1)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
        mul_nonneg (hw0 y hy) (sub_nonneg.mpr (hys_le y hy))).mp hsum
    have hwy : ∀ y ∈ s, y ≠ x → w y = 0 := fun y hy hyx ↦
      (mul_eq_zero.mp (hterm_eq y hy)).resolve_right (ne_of_gt (sub_pos.mpr (hstrict y hy hyx)))
    have hwx : w x = 1 := by
      rw [← hw1, Finset.sum_eq_single x (fun y hy hyx ↦ hwy y hy hyx) (absurd hxs)]
    rw [Finset.sum_eq_single x (fun y hy hyx ↦ by simp [hwy y hy hyx]) (absurd hxs)]
    simp [hwx]
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℚ _ hxs, fun z₁ hz₁ z₂ hz₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦
    heq_of_val z₁ hz₁ ?_⟩
  have hcomb0 : a * z₁ 0 + b * z₂ 0 = x 0 := congr_fun hcomb 0
  have hcomb1 : a * z₁ 1 + b * z₂ 1 = x 1 := congr_fun hcomb 1
  have hlin : a * (φ 0 * z₁ 0 + φ 1 * z₁ 1) + b * (φ 0 * z₂ 0 + φ 1 * z₂ 1) =
      (a + b) * (φ 0 * x 0 + φ 1 * x 1) := by rw [hab, one_mul, ← hcomb0, ← hcomb1]; ring
  by_contra hne
  linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne (hle z₁ hz₁) hne) ha,
    mul_le_mul_of_nonneg_left (hle z₂ hz₂) (le_of_lt hb)]

/-- The rational Newton polygon of `diamondMirrorPoly` equals
`PaperLib.AlgebraicGeometry.fanoDiamondPolytope` (`P_⋄`). -/
theorem convexHull_diamondMirrorPoly_eq_fanoDiamondPolytope :
    convexHull ℚ
      (_root_.AlgebraicGeometry.intToRatVec 2 ''
        (diamondMirrorPoly.coeff.support : Set (Fin 2 → ℤ))) =
      PaperLib.AlgebraicGeometry.fanoDiamondPolytope := by
  rw [support_diamondMirrorPoly, PaperLib.AlgebraicGeometry.fanoDiamondPolytope_def,
    _root_.AlgebraicGeometry.ratLatticePolytope_def]

private theorem image_support_diamondMirrorPoly :
    AlgebraicGeometry.intToRatVec 2 '' (diamondMirrorPoly.coeff.support : Set (Fin 2 → ℤ)) =
      ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Set (Fin 2 → ℚ)) := by
  rw [support_diamondMirrorPoly]; simp [intToRatVec_pair]

/-- Explicit `4`-vertex enumeration `{![1, 0], ![-1, 0], ![0, 1], ![0, -1]}` of the extreme points
of the rational Newton polygon of `diamondMirrorPoly`. -/
theorem extremePoints_convexHull_diamondMirrorPoly_eq :
    (convexHull ℚ (AlgebraicGeometry.intToRatVec 2 ''
      (diamondMirrorPoly.coeff.support : Set (Fin 2 → ℤ)))).extremePoints ℚ =
      ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Set (Fin 2 → ℚ)) := by
  let V : Finset (Fin 2 → ℚ) := {![1, 0], ![-1, 0], ![(0 : ℚ), 1], ![0, -1]}
  have hV : (V : Set (Fin 2 → ℚ)) = {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} := by simp [V]
  rw [image_support_diamondMirrorPoly, ← hV]
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun x hx ↦
    mem_extremePoints_finset_convexHull (φ := x) (Finset.mem_coe.mp hx) fun y hy hne ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, V] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

/-- Every element of the `4`-point Newton support of `diamondMirrorPoly` is an extreme point of its
rational Newton polygon `P_⋄`. -/
theorem extremePoints_convexHull_diamondMirrorPoly :
    (convexHull ℚ (AlgebraicGeometry.intToRatVec 2 ''
      (diamondMirrorPoly.coeff.support : Set (Fin 2 → ℤ)))).extremePoints ℚ =
      AlgebraicGeometry.intToRatVec 2 '' (diamondMirrorPoly.coeff.support : Set (Fin 2 → ℤ)) := by
  rw [extremePoints_convexHull_diamondMirrorPoly_eq, image_support_diamondMirrorPoly]

/-- The extreme points of the rational Newton polygon of `weightedP112MirrorPoly` are
precisely the `3` vertices `weightedP112Vertices = {![2, 1], ![0, -1], ![-1, 0]}`. -/
theorem extremePoints_convexHull_weightedP112MirrorPoly :
    (convexHull ℚ (AlgebraicGeometry.intToRatVec 2 ''
      (weightedP112MirrorPoly.coeff.support : Set (Fin 2 → ℤ)))).extremePoints ℚ =
      AlgebraicGeometry.intToRatVec 2 '' (weightedP112Vertices : Set (Fin 2 → ℤ)) := by
  rw [support_weightedP112MirrorPoly]
  let V : Finset (Fin 2 → ℚ) := {![2, 1], ![(0 : ℚ), -1], ![-1, 0]}
  have hV : (V : Set (Fin 2 → ℚ)) =
      AlgebraicGeometry.intToRatVec 2 '' (weightedP112Vertices : Set (Fin 2 → ℤ)) := by
    rw [weightedP112Vertices_def]; simp [V, intToRatVec_pair]
  have hconv :
      convexHull ℚ (AlgebraicGeometry.intToRatVec 2 ''
          ({![2, 1], ![1, 0], ![0, -1], ![-1, 0]} : Finset (Fin 2 → ℤ))) =
        convexHull ℚ (V : Set (Fin 2 → ℚ)) := by
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℚ _)) ?_
    · rintro _ ⟨m, hm, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        first | exact hV ▸ edgeMidpoint_mem_convexHull_weightedP112Vertices |
          exact subset_convexHull ℚ _ (by simp [V, intToRatVec_pair])
    · rw [hV]; refine convexHull_mono (Set.image_mono fun x hx ↦ ?_)
      simp only [Finset.mem_coe, weightedP112Vertices_def, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
  rw [hconv, ← hV]
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun x hx ↦
    mem_extremePoints_finset_convexHull (φ := if x = ![2, 1] then ![1, 1] else x)
      (Finset.mem_coe.mp hx) fun y hy hne ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, V] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

/-- Classical constant-term period agreement between `diamondMirrorPoly` and
`weightedP112MirrorPoly` at every order `n : ℕ`. -/
theorem constantTermPeriod_diamondMirrorPoly_eq_weightedP112MirrorPoly (n : ℕ) :
    constantTermPeriod diamondMirrorPoly n = constantTermPeriod weightedP112MirrorPoly n := by
  rw [← algebraicMutation_diamondMutationPresentation]
  exact diamondMutationPresentation.constantTermPeriod_algebraicMutation
    hasWeightZero_delPezzoSliceFactor n

private theorem vec2_add (a b c d : ℤ) :
    (![a, b] : Fin 2 → ℤ) + ![c, d] = ![a + c, b + d] := by ext i; fin_cases i <;> rfl

private theorem vec2_zero : (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl

private theorem single_two (m : Fin 2 → ℤ) :
    (single m 2 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) = single m 1 + single m 1 := by
  rw [← single_add]; rfl

private theorem diamondMirrorPoly_sq :
    diamondMirrorPoly ^ 2 =
      single 0 4 + single ![2, 0] 1 + single ![-2, 0] 1 + single ![0, 2] 1 + single ![0, -2] 1 +
        single ![1, 1] 2 + single ![1, -1] 2 + single ![-1, 1] 2 + single ![-1, -1] 2 := by
  simp only [diamondMirrorPoly_def, sq, add_mul, mul_add, single_mul_single, vec2_add]
  norm_num [vec2_zero]
  rw [show (single 0 4 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) = single 0 2 + single 0 2 by
    rw [← single_add]; rfl]
  simp only [single_two]; abel

private theorem p2MirrorPoly_sq :
    p2MirrorPoly ^ 2 = single ![2, 0] 1 + single ![0, 2] 1 + single ![-2, -2] 1 +
      single ![1, 1] 2 + single ![0, -1] 2 + single ![-1, 0] 2 := by
  simp only [p2MirrorPoly_def, sq, add_mul, mul_add, single_mul_single, vec2_add]; norm_num
  simp only [single_two]; abel

/-- The constant term `coeff 0` of `diamondMirrorPoly` vanishes. -/
@[simp, grind =] theorem coeff_zero_diamondMirrorPoly : diamondMirrorPoly.coeff 0 = 0 := by
  simp only [diamondMirrorPoly_def, coeff_add, Finsupp.add_apply, coeff_single,
    Finsupp.single_apply]; decide

/-- Initial constant-term period `π_{f_⋄}(0) = 1`. -/
theorem constantTermPeriod_diamondMirrorPoly_zero :
    constantTermPeriod diamondMirrorPoly 0 = 1 := constantTermPeriod_zero diamondMirrorPoly

/-- First constant-term period `π_{f_⋄}(1) = 0`. -/
theorem constantTermPeriod_diamondMirrorPoly_one :
    constantTermPeriod diamondMirrorPoly 1 = 0 := by simp

/-- Second constant-term period `π_{f_⋄}(2) = 4`. -/
@[simp, grind =] theorem constantTermPeriod_diamondMirrorPoly_two :
    constantTermPeriod diamondMirrorPoly 2 = 4 := by
  simp only [constantTermPeriod_def, diamondMirrorPoly_sq, coeff_add, Finsupp.add_apply,
    coeff_single, Finsupp.single_apply]; decide

/-- Third constant-term period `π_{f_⋄}(3) = 0`. -/
@[simp, grind =] theorem constantTermPeriod_diamondMirrorPoly_three :
    constantTermPeriod diamondMirrorPoly 3 = 0 := by
  rw [constantTermPeriod_def, pow_succ]; nth_rw 2 [diamondMirrorPoly_def]
  simp only [mul_add, coeff_add, Finsupp.add_apply, coeff_mul_single_apply, diamondMirrorPoly_sq,
    coeff_single, Finsupp.single_apply]; decide

/-- Fourth constant-term period `π_{f_⋄}(4) = 36`. -/
@[simp, grind =] theorem constantTermPeriod_diamondMirrorPoly_four :
    constantTermPeriod diamondMirrorPoly 4 = 36 := by
  rw [constantTermPeriod_def, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  nth_rw 2 [diamondMirrorPoly_sq]
  simp only [mul_add, coeff_add, Finsupp.add_apply, coeff_mul_single_apply, diamondMirrorPoly_sq,
    coeff_single, Finsupp.single_apply]; decide

/-- Third constant-term period `π_{f_{ℙ²}}(3) = 6` of the `ℙ²` mirror Laurent polynomial. -/
@[simp, grind =] theorem constantTermPeriod_p2MirrorPoly_three :
    constantTermPeriod p2MirrorPoly 3 = 6 := by
  rw [constantTermPeriod_def, pow_succ]; nth_rw 2 [p2MirrorPoly_def]
  simp only [mul_add, coeff_add, Finsupp.add_apply, coeff_mul_single_apply, p2MirrorPoly_sq,
    coeff_single, Finsupp.single_apply]; decide

/-- Strict third-period separation `π_{f_{ℙ²}}(3) = 6 ≠ 0 = π_{f_⋄}(3)`. -/
theorem constantTermPeriod_p2MirrorPoly_three_ne_diamondMirrorPoly :
    constantTermPeriod p2MirrorPoly 3 ≠ constantTermPeriod diamondMirrorPoly 3 := by
  rw [constantTermPeriod_p2MirrorPoly_three, constantTermPeriod_diamondMirrorPoly_three]; decide

/-- The classical constant-term period sequence of `p2MirrorPoly` is strictly distinct from that
of `diamondMirrorPoly`. -/
theorem constantTermPeriod_p2MirrorPoly_ne_diamondMirrorPoly :
    constantTermPeriod p2MirrorPoly ≠ constantTermPeriod diamondMirrorPoly := fun h ↦
  constantTermPeriod_p2MirrorPoly_three_ne_diamondMirrorPoly (congr_fun h 3)
end MirrorDelPezzo

end PaperLib.AddMonoidAlgebra
