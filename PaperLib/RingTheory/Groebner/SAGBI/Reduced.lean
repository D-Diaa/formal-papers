module

public import TauCeti.RingTheory.MvPolynomial.SAGBI.Monic
public import TauCeti.RingTheory.MvPolynomial.SAGBI.Subduction

import TauCeti.RingTheory.MvPolynomial.SAGBI.Criterion

/-!
# Reduced SAGBI Bases, Interreduction, and Uniqueness

Polynomial tails, leading monomial sets, interreduced and reduced sets, reduced SAGBI bases,
subduction-based interreduction and uniqueness across monomial orders, order-transfer criteria,
and injective-degree SAGBI criteria.

## Main declarations

- `MonomialOrder.tail`, `MonomialOrder.tail_def`, `MonomialOrder.leadingTerm_add_tail`,
  `MonomialOrder.degree_tail_lt_iff`: polynomial tails.
- `MonomialOrder.leadingMonomialSet`, `MonomialOrder.initialAlgebra_eq_adjoin_leadingMonomialSet`:
  leading monomial sets and initial algebra bridge.
- `MonomialOrder.IsInterreduced`, `MonomialOrder.IsReducedWithRespectTo`,
  `MonomialOrder.IsReducedSet`, `MonomialOrder.IsReducedSAGBIBasis`: reducedness predicates.
- `MonomialOrder.IsSAGBIBasis.eq_zero_of_mem_of_isReducedWithRespectTo`,
  `MonomialOrder.IsReducedSAGBIBasis.eq_of_initialAlgebra_eq`, `MonomialOrder.interreduceSet`,
  `MonomialOrder.reducedSAGBIBasis`, `MonomialOrder.isReducedSAGBIBasis_reducedSAGBIBasis`,
  `MonomialOrder.exists_unique_isReducedSAGBIBasis`: interreduction, existence, and uniqueness.
- `MonomialOrder.IsSAGBIBasis.of_forall_degree_eq`,
  `MonomialOrder.IsReducedSAGBIBasis.of_forall_degree_eq`,
  `MonomialOrder.IsReducedSAGBIBasis.of_forall_leadingTerm_eq`: order-transfer invariance.
- `MonomialOrder.isSAGBIBasis_range_of_injective_degree`,
  `MonomialOrder.isSAGBIBasis_pair_of_indep`: injective-degree SAGBI criterion.
-/

public section

namespace MonomialOrder

open MvPolynomial
open scoped MonomialOrder

universe u v w w'

/-! ### 1. Polynomial tails -/

section Tail

variable {σ : Type u} {R : Type v} (m : MonomialOrder.{u, w} σ) [CommRing R]

/-- The tail of a polynomial `f` with respect to a monomial order `m`, obtained by subtracting
its leading term. -/
@[expose]
noncomputable def tail (f : MvPolynomial σ R) : MvPolynomial σ R := f - m.leadingTerm f

variable {m}

/-- Definitional unfolding of `MonomialOrder.tail`. -/
theorem tail_def (f : MvPolynomial σ R) : m.tail f = f - m.leadingTerm f := rfl

@[simp, grind =] theorem tail_zero : m.tail (0 : MvPolynomial σ R) = 0 := by simp [tail_def]

@[simp] theorem tail_C (c : R) : m.tail (C c : MvPolynomial σ R) = 0 := by simp [tail_def]

@[simp] theorem tail_monomial (a : σ →₀ ℕ) (c : R) : m.tail (monomial a c) = 0 := by
  simp [tail_def]

@[simp] theorem tail_X (i : σ) : m.tail (X i : MvPolynomial σ R) = 0 := by simp [tail_def]

@[simp] theorem tail_leadingTerm (f : MvPolynomial σ R) : m.tail (m.leadingTerm f) = 0 := by
  simp [tail_def]

/-- Splitting `f` as its leading term plus its tail. -/
theorem leadingTerm_add_tail (f : MvPolynomial σ R) : m.leadingTerm f + m.tail f = f := by
  rw [tail_def, add_sub_cancel]

/-- Splitting `f` as its tail plus its leading term. -/
theorem tail_add_leadingTerm (f : MvPolynomial σ R) : m.tail f + m.leadingTerm f = f := by
  rw [tail_def, sub_add_cancel]

@[simp] theorem tail_neg (f : MvPolynomial σ R) : m.tail (-f) = -m.tail f := by
  simp [tail_def, sub_eq_add_neg, add_comm]

theorem tail_eq_zero_iff (f : MvPolynomial σ R) : m.tail f = 0 ↔ f = m.leadingTerm f :=
  sub_eq_zero

@[simp] theorem coeff_tail_degree (f : MvPolynomial σ R) : (m.tail f).coeff (m.degree f) = 0 := by
  classical
  simp [tail_def, leadingTerm, leadingCoeff]

theorem not_degree_mem_support_tail (f : MvPolynomial σ R) :
    m.degree f ∉ (m.tail f).support := by simp [mem_support_iff]

theorem coeff_tail_of_ne {f : MvPolynomial σ R} {a : σ →₀ ℕ} (ha : a ≠ m.degree f) :
    (m.tail f).coeff a = f.coeff a := by
  classical
  simp [tail_def, leadingTerm, ha.symm]

theorem mem_support_tail_iff {f : MvPolynomial σ R} {a : σ →₀ ℕ} :
    a ∈ (m.tail f).support ↔ a ∈ f.support ∧ a ≠ m.degree f := by
  rcases eq_or_ne a (m.degree f) with rfl | ha <;> simp [mem_support_iff, coeff_tail_of_ne, *]

theorem support_tail_subset (f : MvPolynomial σ R) : (m.tail f).support ⊆ f.support :=
  fun _ ha ↦ (mem_support_tail_iff.1 ha).1

theorem degree_tail_le (f : MvPolynomial σ R) : m.degree (m.tail f) ≼[m] m.degree f := by
  rw [tail_def]; exact m.degree_sub_leadingTerm_le f

/-- When the tail of `f` is nonzero, its leading exponent is strictly smaller than `m.degree f`. -/
theorem degree_tail_lt {f : MvPolynomial σ R} (h : m.tail f ≠ 0) :
    m.degree (m.tail f) ≺[m] m.degree f := by
  rw [tail_def] at h ⊢
  exact m.degree_sub_leadingTerm_lt_degree (m.degree_ne_zero_of_sub_leadingTerm_ne_zero h)

/-- The tail of `f` has strictly smaller leading exponent than `f` iff `m.degree f ≠ 0`. -/
theorem degree_tail_lt_iff (f : MvPolynomial σ R) :
    m.degree (m.tail f) ≺[m] m.degree f ↔ m.degree f ≠ 0 := by
  rw [tail_def]; exact m.degree_sub_leadingTerm_lt_iff

end Tail

/-! ### 2. Leading monomial sets and initial algebra bridge -/

section LeadingMonomialSet

variable {σ : Type u} (m : MonomialOrder.{u, w} σ)

/-- The set of coefficient-one leading monomials of nonzero elements of `G`. -/
@[expose]
noncomputable def leadingMonomialSet (R : Type v) [CommSemiring R]
    (G : Set (MvPolynomial σ R)) : Set (MvPolynomial σ R) :=
  (fun f ↦ monomial (m.degree f) (1 : R)) '' (G \ {0})

/-- Definitional unfolding of `MonomialOrder.leadingMonomialSet`. -/
theorem leadingMonomialSet_def (R : Type v) [CommSemiring R] (G : Set (MvPolynomial σ R)) :
    m.leadingMonomialSet R G = (fun f ↦ monomial (m.degree f) (1 : R)) '' (G \ {0}) := rfl

theorem mem_leadingMonomialSet_iff {R : Type v} [CommSemiring R] {G : Set (MvPolynomial σ R)}
    {p : MvPolynomial σ R} : p ∈ m.leadingMonomialSet R G ↔
      ∃ f ∈ G, f ≠ 0 ∧ monomial (m.degree f) (1 : R) = p := by
  simp [leadingMonomialSet_def, Set.mem_image, and_assoc]

@[simp] theorem leadingMonomialSet_empty (R : Type v) [CommSemiring R] :
    m.leadingMonomialSet R (∅ : Set (MvPolynomial σ R)) = ∅ := by simp [leadingMonomialSet_def]

@[simp] theorem leadingMonomialSet_sdiff_singleton_zero (R : Type v) [CommSemiring R]
    (G : Set (MvPolynomial σ R)) :
    m.leadingMonomialSet R (G \ {0}) = m.leadingMonomialSet R G := by simp [leadingMonomialSet_def]

theorem leadingMonomialSet_mono {m : MonomialOrder.{u, w} σ} {R : Type v} [CommSemiring R]
    {G H : Set (MvPolynomial σ R)} (hGH : G ⊆ H) :
    m.leadingMonomialSet R G ⊆ m.leadingMonomialSet R H :=
  Set.image_mono (Set.sdiff_subset_sdiff_left hGH)

section Field

variable {k : Type v} [Field k] {m}

/-- Over a field, the leading monomials of nonzero elements of `G` and the leading terms of `G`
generate the same `k`-subalgebra. -/
theorem adjoin_leadingMonomialSet_eq_adjoin_leadingTerm (G : Set (MvPolynomial σ k)) :
    Algebra.adjoin k (m.leadingMonomialSet k G) = Algebra.adjoin k (m.leadingTerm '' G) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨f, ⟨hfG, hf0⟩, rfl⟩
    exact (m.leadingTerm_mem_iff _ (m.leadingCoeff_ne_zero_iff.2 hf0).isUnit).1
      (Algebra.subset_adjoin ⟨f, hfG, rfl⟩)
  · rintro _ ⟨f, hfG, rfl⟩; rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · exact (m.leadingTerm_mem_iff _ (m.leadingCoeff_ne_zero_iff.2 hf0).isUnit).2
        (Algebra.subset_adjoin ⟨f, ⟨hfG, hf0⟩, rfl⟩)

/-- Over a field, the initial algebra of `A` is generated by `m.leadingMonomialSet k A`. -/
theorem initialAlgebra_eq_adjoin_leadingMonomialSet (A : Subalgebra k (MvPolynomial σ k)) :
    m.initialAlgebra A =
      Algebra.adjoin k (m.leadingMonomialSet k (A : Set (MvPolynomial σ k))) := by
  rw [initialAlgebra_def, adjoin_leadingMonomialSet_eq_adjoin_leadingTerm]

theorem monomial_one_mem_adjoin_leadingMonomialSet_iff {G : Set (MvPolynomial σ k)}
    {a : σ →₀ ℕ} : monomial a (1 : k) ∈ Algebra.adjoin k (m.leadingMonomialSet k G) ↔
      a ∈ AddSubmonoid.closure (m.degree '' (G \ {0})) := by
  rw [adjoin_leadingMonomialSet_eq_adjoin_leadingTerm, monomial_one_mem_adjoin_leadingTerm_iff]

end Field

@[simp] theorem initialAlgebra_bot (m : MonomialOrder.{u, w} σ) (R : Type v) [CommSemiring R] :
    m.initialAlgebra (⊥ : Subalgebra R (MvPolynomial σ R)) = ⊥ := by
  rw [initialAlgebra_def]; refine le_antisymm (Algebra.adjoin_le ?_) bot_le
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hf; simp

end LeadingMonomialSet

/-! ### 3. Interreduced sets, reduction, and reduced SAGBI bases -/

section Predicates

variable {σ : Type u} {k : Type v} [Field k] (m : MonomialOrder.{u, w} σ)

/-- A set `G` of polynomials is interreduced for `m` if `0 ∉ G` and no element of `G` has
leading monomial in the subalgebra generated by the leading terms of the remaining elements. -/
def IsInterreduced (G : Set (MvPolynomial σ k)) : Prop :=
  (0 : MvPolynomial σ k) ∉ G ∧
    ∀ f ∈ G, monomial (m.degree f) (1 : k) ∉ Algebra.adjoin k (m.leadingTerm '' (G \ {f}))

/-- A polynomial `f` is reduced with respect to `G` for `m` if no exponent in the support of `f`
lies in the additive submonoid generated by the leading exponents of nonzero elements of `G`. -/
def IsReducedWithRespectTo (f : MvPolynomial σ k) (G : Set (MvPolynomial σ k)) : Prop :=
  ∀ a ∈ f.support, a ∉ AddSubmonoid.closure (m.degree '' (G \ {0}))

/-- A set `G` of polynomials is reduced for `m` if it is interreduced, every element is monic,
and every element's tail is reduced with respect to `G`. -/
def IsReducedSet (G : Set (MvPolynomial σ k)) : Prop :=
  m.IsInterreduced G ∧ ∀ f ∈ G, m.Monic f ∧ m.IsReducedWithRespectTo (m.tail f) G

/-- A subset `G` of a subalgebra `A` is a reduced SAGBI basis of `A` for `m` if `G` is both a
SAGBI basis of `A` and a reduced set for `m`. -/
def IsReducedSAGBIBasis (G : Set (MvPolynomial σ k))
    (A : Subalgebra k (MvPolynomial σ k)) : Prop :=
  m.IsSAGBIBasis G A ∧ m.IsReducedSet G

variable {m} {f g : MvPolynomial σ k} {G H : Set (MvPolynomial σ k)}
  {A : Subalgebra k (MvPolynomial σ k)}

theorem isInterreduced_iff : m.IsInterreduced G ↔ (0 : MvPolynomial σ k) ∉ G ∧
    ∀ f ∈ G, monomial (m.degree f) (1 : k) ∉ Algebra.adjoin k (m.leadingTerm '' (G \ {f})) :=
  Iff.rfl

theorem isInterreduced_iff_degree_notMem_closure :
    m.IsInterreduced G ↔ (0 : MvPolynomial σ k) ∉ G ∧
      ∀ f ∈ G, m.degree f ∉ AddSubmonoid.closure (m.degree '' (G \ {f})) := by
  rw [isInterreduced_iff]; refine and_congr_right fun h0 ↦ forall₂_congr fun f _ ↦ ?_
  have hs : (G \ {f}) \ {0} = G \ {f} := Set.sdiff_singleton_eq_self fun h ↦ h0 h.1
  rw [monomial_one_mem_adjoin_leadingTerm_iff, hs]

theorem IsInterreduced.ne_zero (h : m.IsInterreduced G) (hf : f ∈ G) : f ≠ 0 :=
  fun h0 ↦ h.1 (h0 ▸ hf)

theorem IsInterreduced.degree_ne_zero (h : m.IsInterreduced G) (hf : f ∈ G) : m.degree f ≠ 0 :=
  fun hd ↦ h.2 f hf (by rw [hd, monomial_zero']; exact Subalgebra.one_mem _)

theorem IsInterreduced.degree_injective (h : m.IsInterreduced G) : Set.InjOn m.degree G := by
  intro f hf g hg hfg; by_contra hne
  exact (isInterreduced_iff_degree_notMem_closure.1 h).2 f hf
    (AddSubmonoid.subset_closure ⟨g, ⟨hg, fun hgf ↦ hne hgf.symm⟩, hfg.symm⟩)

theorem IsInterreduced.mono (h : m.IsInterreduced G) (hHG : H ⊆ G) : m.IsInterreduced H :=
  ⟨fun h0 ↦ h.1 (hHG h0), fun f hf hm ↦
    h.2 f (hHG hf) (Algebra.adjoin_mono (Set.image_mono (Set.sdiff_subset_sdiff_left hHG)) hm)⟩

@[simp] theorem isInterreduced_empty (m : MonomialOrder.{u, w} σ) :
    m.IsInterreduced (∅ : Set (MvPolynomial σ k)) :=
  ⟨Set.notMem_empty 0, fun _ h ↦ False.elim (Set.notMem_empty _ h)⟩

theorem isInterreduced_singleton_iff :
    m.IsInterreduced ({f} : Set (MvPolynomial σ k)) ↔ m.degree f ≠ 0 := by
  rw [isInterreduced_iff_degree_notMem_closure]
  refine ⟨fun h hd ↦ (h.2 f rfl) (by simp [hd]), fun hd ↦
    ⟨by simpa [eq_comm] using m.ne_zero_of_degree_ne_zero hd, fun g hg ↦ ?_⟩⟩
  obtain rfl : g = f := hg; simpa [Set.sdiff_self] using hd

@[simp] theorem isInterreduced_singleton_X (m : MonomialOrder.{u, w} σ) (i : σ) :
    m.IsInterreduced ({X i} : Set (MvPolynomial σ k)) := by
  rw [isInterreduced_singleton_iff, m.degree_X]; exact Finsupp.single_ne_zero.2 one_ne_zero

theorem isReducedWithRespectTo_iff : m.IsReducedWithRespectTo f G ↔
    ∀ a ∈ f.support, a ∉ AddSubmonoid.closure (m.degree '' (G \ {0})) := Iff.rfl

theorem isReducedWithRespectTo_iff_monomial_notMem_adjoin :
    m.IsReducedWithRespectTo f G ↔
      ∀ a ∈ f.support, monomial a (1 : k) ∉ Algebra.adjoin k (m.leadingTerm '' G) := by
  simp only [isReducedWithRespectTo_iff, monomial_one_mem_adjoin_leadingTerm_iff]

@[simp] theorem isReducedWithRespectTo_zero : m.IsReducedWithRespectTo (0 : MvPolynomial σ k) G :=
  by simp [isReducedWithRespectTo_iff]

theorem isReducedWithRespectTo_empty :
    m.IsReducedWithRespectTo f (∅ : Set (MvPolynomial σ k)) ↔ f.coeff 0 = 0 := by
  simp only [isReducedWithRespectTo_iff, Set.empty_sdiff, Set.image_empty,
    AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, mem_support_iff]
  exact ⟨fun h ↦ not_not.1 fun hc ↦ h 0 hc rfl, fun h a ha h0 ↦ ha (h0 ▸ h)⟩

theorem IsReducedWithRespectTo.add (hf : m.IsReducedWithRespectTo f G)
    (hg : m.IsReducedWithRespectTo g G) : m.IsReducedWithRespectTo (f + g) G := by
  classical
  intro a ha; exact (Finset.mem_union.1 (support_add ha)).elim (hf a) (hg a)

theorem IsReducedWithRespectTo.neg (hf : m.IsReducedWithRespectTo f G) :
    m.IsReducedWithRespectTo (-f) G := fun a ha ↦ hf a (by rwa [support_neg] at ha)

theorem IsReducedWithRespectTo.sub (hf : m.IsReducedWithRespectTo f G)
    (hg : m.IsReducedWithRespectTo g G) : m.IsReducedWithRespectTo (f - g) G :=
  (sub_eq_add_neg f g).symm ▸ hf.add hg.neg

theorem IsReducedWithRespectTo.smul (hf : m.IsReducedWithRespectTo f G) (c : k) :
    m.IsReducedWithRespectTo (c • f) G := fun a ha ↦ hf a (support_smul ha)

theorem IsReducedWithRespectTo.mono (h : m.IsReducedWithRespectTo f G) (hHG : H ⊆ G) :
    m.IsReducedWithRespectTo f H := fun a ha haH ↦
  h a ha (AddSubmonoid.closure_mono (Set.image_mono (Set.sdiff_subset_sdiff_left hHG)) haH)

theorem IsReducedWithRespectTo.congr_adjoin_leadingTerm {G₁ G₂ : Set (MvPolynomial σ k)}
    (hadj : Algebra.adjoin k (m.leadingTerm '' G₁) = Algebra.adjoin k (m.leadingTerm '' G₂)) :
    m.IsReducedWithRespectTo f G₁ ↔ m.IsReducedWithRespectTo f G₂ := by
  simp only [isReducedWithRespectTo_iff_monomial_notMem_adjoin, hadj]

/-- The remainder of any subduction certificate is reduced with respect to the range of the
divisor family. -/
theorem IsSubduction.isReducedWithRespectTo {ι : Type*} {b : ι → MvPolynomial σ k}
    {Q : MvPolynomial ι k} {r : MvPolynomial σ k} (h : m.IsSubduction b f Q r) :
    m.IsReducedWithRespectTo r (Set.range b) := by
  intro a ha haCl; apply h.irreducible a ha
  refine AddSubmonoid.closure_mono ?_ haCl
  rintro _ ⟨_, ⟨⟨i, rfl⟩, _⟩, rfl⟩; exact Set.mem_range_self i

theorem isReducedSet_iff : m.IsReducedSet G ↔ m.IsInterreduced G ∧
    ∀ f ∈ G, m.Monic f ∧ m.IsReducedWithRespectTo (m.tail f) G := Iff.rfl

theorem IsReducedSet.isInterreduced (h : m.IsReducedSet G) : m.IsInterreduced G := h.1

theorem IsReducedSet.monic (h : m.IsReducedSet G) (hf : f ∈ G) : m.Monic f := (h.2 f hf).1

theorem IsReducedSet.isReducedWithRespectTo_tail (h : m.IsReducedSet G) (hf : f ∈ G) :
    m.IsReducedWithRespectTo (m.tail f) G := (h.2 f hf).2

theorem IsReducedSet.ne_zero (h : m.IsReducedSet G) (hf : f ∈ G) : f ≠ 0 := h.1.ne_zero hf

theorem IsReducedSet.degree_ne_zero (h : m.IsReducedSet G) (hf : f ∈ G) : m.degree f ≠ 0 :=
  h.1.degree_ne_zero hf

theorem IsReducedSet.degree_injective (h : m.IsReducedSet G) : Set.InjOn m.degree G :=
  h.1.degree_injective

theorem IsReducedSet.mono (h : m.IsReducedSet G) (hHG : H ⊆ G) : m.IsReducedSet H :=
  ⟨h.1.mono hHG,
    fun _ hf ↦ ⟨h.monic (hHG hf), (h.isReducedWithRespectTo_tail (hHG hf)).mono hHG⟩⟩

@[simp] theorem isReducedSet_empty (m : MonomialOrder.{u, w} σ) :
    m.IsReducedSet (∅ : Set (MvPolynomial σ k)) :=
  ⟨m.isInterreduced_empty, fun _ h ↦ False.elim (Set.notMem_empty _ h)⟩

@[simp] theorem isReducedSet_singleton_X (m : MonomialOrder.{u, w} σ) (i : σ) :
    m.IsReducedSet ({X i} : Set (MvPolynomial σ k)) := by
  refine ⟨m.isInterreduced_singleton_X i, fun f hf ↦ ?_⟩; obtain rfl : f = X i := hf; simp

theorem isReducedSAGBIBasis_iff :
    m.IsReducedSAGBIBasis G A ↔ m.IsSAGBIBasis G A ∧ m.IsReducedSet G := Iff.rfl

theorem IsReducedSAGBIBasis.isSAGBIBasis (h : m.IsReducedSAGBIBasis G A) :
    m.IsSAGBIBasis G A := h.1

theorem IsReducedSAGBIBasis.isReducedSet (h : m.IsReducedSAGBIBasis G A) : m.IsReducedSet G := h.2

theorem IsReducedSAGBIBasis.isInterreduced (h : m.IsReducedSAGBIBasis G A) :
    m.IsInterreduced G := h.2.1

theorem IsReducedSAGBIBasis.subset (h : m.IsReducedSAGBIBasis G A) : G ⊆ A := h.1.subset

theorem IsReducedSAGBIBasis.adjoin_eq (h : m.IsReducedSAGBIBasis G A) :
    Algebra.adjoin k G = A := h.1.adjoin_eq

theorem IsReducedSAGBIBasis.monic (h : m.IsReducedSAGBIBasis G A) (hf : f ∈ G) :
    m.Monic f := h.2.monic hf

theorem IsReducedSAGBIBasis.ne_zero (h : m.IsReducedSAGBIBasis G A) (hf : f ∈ G) : f ≠ 0 :=
  h.2.ne_zero hf

theorem IsReducedSAGBIBasis.degree_ne_zero (h : m.IsReducedSAGBIBasis G A) (hf : f ∈ G) :
    m.degree f ≠ 0 := h.2.degree_ne_zero hf

theorem IsReducedSAGBIBasis.degree_injective (h : m.IsReducedSAGBIBasis G A) :
    Set.InjOn m.degree G := h.2.degree_injective

theorem IsReducedSAGBIBasis.isReducedWithRespectTo_tail (h : m.IsReducedSAGBIBasis G A)
    (hf : f ∈ G) : m.IsReducedWithRespectTo (m.tail f) G := h.2.isReducedWithRespectTo_tail hf

@[simp] theorem isReducedSAGBIBasis_empty_bot (m : MonomialOrder.{u, w} σ) :
    m.IsReducedSAGBIBasis (∅ : Set (MvPolynomial σ k)) ⊥ :=
  ⟨isSAGBIBasis_iff.2 ⟨Set.empty_subset _, by simp⟩, m.isReducedSet_empty⟩

end Predicates

/-! ### 4. Subduction-based uniqueness, interreduction, and existence -/

section SubductionTheory

variable {σ : Type u}

private def addIrreducibles (S : AddSubmonoid (σ →₀ ℕ)) : Set (σ →₀ ℕ) :=
  {a ∈ S | a ≠ 0 ∧ ∀ x ∈ S, ∀ y ∈ S, a = x + y → x = 0 ∨ y = 0}

private lemma mem_of_mem_closure_of_irreducible {S : AddSubmonoid (σ →₀ ℕ)}
    {T : Set (σ →₀ ℕ)} (hTS : AddSubmonoid.closure T ≤ S) {a : σ →₀ ℕ}
    (ha : a ∈ AddSubmonoid.closure T) (ha0 : a ≠ 0)
    (hirr : ∀ x ∈ S, ∀ y ∈ S, a = x + y → x = 0 ∨ y = 0) : a ∈ T := by
  induction ha using AddSubmonoid.closure_induction with
  | mem _ ht => exact ht
  | zero => exact absurd rfl ha0
  | add x y hx hy ihx ihy =>
    rcases hirr x (hTS hx) y (hTS hy) rfl with rfl | rfl
    · rw [zero_add] at ha0 hirr ⊢; exact ihy ha0 hirr
    · rw [add_zero] at ha0 hirr ⊢; exact ihx ha0 hirr

private lemma closure_addIrreducibles (S : AddSubmonoid (σ →₀ ℕ)) :
    AddSubmonoid.closure (addIrreducibles S) = S := by
  classical
  have hz (z : σ →₀ ℕ) : z.sum (fun _ n ↦ n) = 0 ↔ z = 0 := by
    simp [Finsupp.sum, Finset.sum_eq_zero_iff, Finsupp.ext_iff]
  refine le_antisymm (AddSubmonoid.closure_le.2 fun _ ha ↦ ha.1) fun a ha ↦ ?_
  induction hn : a.sum (fun _ n ↦ n) using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rcases eq_or_ne a 0 with rfl | ha0; · exact zero_mem _
    by_cases hirr : a ∈ addIrreducibles S; · exact AddSubmonoid.subset_closure hirr
    dsimp only [addIrreducibles, Set.mem_ofPred_eq] at hirr; push Not at hirr
    obtain ⟨x, hx, y, hy, hxy, hx0, hy0⟩ := hirr ha ha0
    have hsum : x.sum (fun _ n ↦ n) + y.sum (fun _ n ↦ n) = n :=
      hn ▸ hxy ▸ (Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl).symm
    have hxpos := Nat.pos_of_ne_zero fun h ↦ hx0 ((hz x).1 h)
    have hypos := Nat.pos_of_ne_zero fun h ↦ hy0 ((hz y).1 h)
    rw [hxy]; exact add_mem (ih _ (by omega) x hx rfl) (ih _ (by omega) y hy rfl)

private lemma addIrreducibles_subset_of_closure_eq {S : AddSubmonoid (σ →₀ ℕ)}
    {T : Set (σ →₀ ℕ)} (hT : AddSubmonoid.closure T = S) : addIrreducibles S ⊆ T :=
  fun _ ha ↦ mem_of_mem_closure_of_irreducible (le_of_eq hT) (hT.symm ▸ ha.1) ha.2.1 ha.2.2

private lemma eq_addIrreducibles_of_interreduced {S : AddSubmonoid (σ →₀ ℕ)}
    {B : Set (σ →₀ ℕ)} (hB : AddSubmonoid.closure B = S) (h0 : (0 : σ →₀ ℕ) ∉ B)
    (hint : ∀ b ∈ B, b ∉ AddSubmonoid.closure (B \ {b})) : B = addIrreducibles S := by
  refine Set.Subset.antisymm (fun b hb ↦ ⟨hB ▸ AddSubmonoid.subset_closure hb, fun hb0 ↦
    h0 (hb0 ▸ hb), fun x hx y hy hxy ↦ ?_⟩) (addIrreducibles_subset_of_closure_eq hB)
  have hsplit (z : σ →₀ ℕ) (hz : z ∈ AddSubmonoid.closure B) :
      z ∈ AddSubmonoid.closure (B \ {b}) ∨ ∃ r, z = b + r := by
    induction hz using AddSubmonoid.closure_induction with
    | mem t ht =>
      rcases eq_or_ne t b with rfl | htb
      · exact Or.inr ⟨0, (add_zero t).symm⟩
      · exact Or.inl (AddSubmonoid.subset_closure ⟨ht, htb⟩)
    | zero => exact Or.inl (zero_mem _)
    | add u v _ _ ihu ihv =>
      rcases ihu with hu' | ⟨r, rfl⟩
      · exact ihv.elim (fun hv' ↦ Or.inl (add_mem hu' hv'))
          fun ⟨r, hr⟩ ↦ Or.inr ⟨u + r, by rw [hr]; abel⟩
      · exact Or.inr ⟨r + v, add_assoc b r v⟩
  by_contra hxy0; rw [not_or] at hxy0
  have hx' : x ∈ AddSubmonoid.closure (B \ {b}) :=
    (hsplit x (hB.symm ▸ hx)).elim id fun ⟨_, hr⟩ ↦ absurd ((Finsupp.add_eq_zero_iff _ _).1
      (add_left_cancel (by rw [← add_assoc, ← hr, ← hxy, add_zero]))).2 hxy0.2
  have hy' : y ∈ AddSubmonoid.closure (B \ {b}) :=
    (hsplit y (hB.symm ▸ hy)).elim id fun ⟨_, hr⟩ ↦ absurd ((Finsupp.add_eq_zero_iff _ _).1
      (add_left_cancel (by rw [add_left_comm, ← hr, ← hxy, add_zero]))).1 hxy0.1
  have hxy_mem : x + y ∈ AddSubmonoid.closure (B \ {b}) := add_mem hx' hy'
  rw [← hxy] at hxy_mem
  exact hint b hb hxy_mem

variable {k : Type v} [Field k] {m : MonomialOrder.{u, w} σ} {f : MvPolynomial σ k}
  {B G G₁ G₂ : Set (MvPolynomial σ k)} {A : Subalgebra k (MvPolynomial σ k)}

private lemma sub_eq_tail_sub_tail {m₁ : MonomialOrder.{u, w} σ}
    {m₂ : MonomialOrder.{u, w'} σ} {g₁ g₂ : MvPolynomial σ k} (hm₁ : m₁.Monic g₁)
    (hm₂ : m₂.Monic g₂) (hdeg : m₂.degree g₂ = m₁.degree g₁) :
    g₁ - g₂ = m₁.tail g₁ - m₂.tail g₂ := by
  rw [tail_def, tail_def, leadingTerm, leadingTerm, hm₁.leadingCoeff_eq_one,
    hm₂.leadingCoeff_eq_one, hdeg]; abel

private lemma isInterreduced_of_injOn_degree_eq_addIrreducibles
    {S : AddSubmonoid (σ →₀ ℕ)} (h0 : (0 : MvPolynomial σ k) ∉ G)
    (hinj : Set.InjOn m.degree G) (himg : m.degree '' G = addIrreducibles S) :
    m.IsInterreduced G := by
  refine isInterreduced_iff_degree_notMem_closure.2 ⟨h0, fun g hg hmem ↦ ?_⟩
  have hsub : m.degree '' (G \ {g}) ⊆ ((S : Set (σ →₀ ℕ)) \ {0, m.degree g}) := by
    rintro _ ⟨x, ⟨hxG, hxg⟩, rfl⟩
    have hxa : m.degree x ∈ addIrreducibles S := himg ▸ ⟨x, hxG, rfl⟩
    exact ⟨hxa.1, fun h ↦ h.elim hxa.2.1 (fun he ↦ hxg (hinj hxG hg he))⟩
  have ha : m.degree g ∈ addIrreducibles S := himg ▸ ⟨g, hg, rfl⟩
  exact (mem_of_mem_closure_of_irreducible (AddSubmonoid.closure_le.2 Set.sdiff_subset)
    (AddSubmonoid.closure_mono hsub hmem) ha.2.1 ha.2.2).2 (Set.mem_insert_of_mem 0 rfl)

/-- For any SAGBI basis `B` of `A`, the additive closure of the leading exponents of nonzero
elements of `B` equals `m.leadingExponents A`. -/
theorem IsSAGBIBasis.closure_degree_eq (hB : m.IsSAGBIBasis B A) :
    AddSubmonoid.closure (m.degree '' (B \ {0})) = m.leadingExponents A := by
  ext a; rw [← monomial_one_mem_adjoin_leadingTerm_iff, hB.adjoin_leadingTerm,
    monomial_mem_initialAlgebra_iff]; simp [one_ne_zero]

/-- If `B` is a SAGBI basis of `A` and `f ∈ A` is reduced with respect to `B`, then `f = 0`. -/
theorem IsSAGBIBasis.eq_zero_of_mem_of_isReducedWithRespectTo (hB : m.IsSAGBIBasis B A)
    (hfA : f ∈ A) (hred : m.IsReducedWithRespectTo f B) : f = 0 := by
  by_contra hf0
  exact hred (m.degree f) (m.degree_mem_support hf0)
    ((isSAGBIBasis_iff_degree_mem_closure.1 hB).2 f hfA hf0)

private lemma IsReducedSAGBIBasis.degree_image_eq_addIrreducibles
    (hG : m.IsReducedSAGBIBasis G A) : m.degree '' G = addIrreducibles (m.leadingExponents A) := by
  refine eq_addIrreducibles_of_interreduced
    ((Set.sdiff_singleton_eq_self hG.isInterreduced.1) ▸ hG.isSAGBIBasis.closure_degree_eq)
    (fun ⟨g, hg, hdeg⟩ ↦ hG.degree_ne_zero hg hdeg) ?_
  rintro _ ⟨g, hg, rfl⟩ hmem
  have hsub : (m.degree '' G) \ {m.degree g} ⊆ m.degree '' (G \ {g}) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hne⟩
    exact ⟨x, ⟨hx, fun hxg ↦ hne (congrArg m.degree hxg)⟩, rfl⟩
  exact (isInterreduced_iff_degree_notMem_closure.1 hG.isInterreduced).2 g hg
    (AddSubmonoid.closure_mono hsub hmem)

private lemma IsReducedSAGBIBasis.subset_of_initialAlgebra_eq
    {m₁ : MonomialOrder.{u, w} σ} {m₂ : MonomialOrder.{u, w'} σ}
    {G₁ G₂ : Set (MvPolynomial σ k)} {A : Subalgebra k (MvPolynomial σ k)}
    (h₁ : m₁.IsReducedSAGBIBasis G₁ A) (h₂ : m₂.IsReducedSAGBIBasis G₂ A)
    (hinit : m₁.initialAlgebra A = m₂.initialAlgebra A) : G₁ ⊆ G₂ := by
  have hlexp : m₁.leadingExponents A = m₂.leadingExponents A := by
    ext a; simpa [monomial_mem_initialAlgebra_iff, one_ne_zero] using
      eq_iff_iff.1 (congrArg (monomial a (1 : k) ∈ ·) hinit)
  intro g₁ hg₁
  obtain ⟨g₂, hg₂, hg₂_deg⟩ : m₁.degree g₁ ∈ m₂.degree '' G₂ := by
    rw [h₂.degree_image_eq_addIrreducibles, ← hlexp, ← h₁.degree_image_eq_addIrreducibles]
    exact ⟨g₁, hg₁, rfl⟩
  have hred₂ : m₁.IsReducedWithRespectTo (m₂.tail g₂) G₁ := fun c hc hc₁ ↦
    h₂.isReducedWithRespectTo_tail hg₂ c hc
      (by rwa [h₁.isSAGBIBasis.closure_degree_eq, hlexp,
        ← h₂.isSAGBIBasis.closure_degree_eq] at hc₁)
  have hzero : g₁ - g₂ = 0 := h₁.isSAGBIBasis.eq_zero_of_mem_of_isReducedWithRespectTo
    (A.sub_mem (h₁.subset hg₁) (h₂.subset hg₂))
    ((sub_eq_tail_sub_tail (h₁.monic hg₁) (h₂.monic hg₂) hg₂_deg) ▸
      (h₁.isReducedWithRespectTo_tail hg₁).sub hred₂)
  rwa [sub_eq_zero.1 hzero]

/-- **Uniqueness across monomial orders.** Two reduced SAGBI bases of `A` with respect to
monomial orders `m₁` and `m₂` having the same initial algebra are equal as sets. -/
theorem IsReducedSAGBIBasis.eq_of_initialAlgebra_eq
    {m₁ : MonomialOrder.{u, w} σ} {m₂ : MonomialOrder.{u, w'} σ}
    {G₁ G₂ : Set (MvPolynomial σ k)} {A : Subalgebra k (MvPolynomial σ k)}
    (h₁ : m₁.IsReducedSAGBIBasis G₁ A) (h₂ : m₂.IsReducedSAGBIBasis G₂ A)
    (hinit : m₁.initialAlgebra A = m₂.initialAlgebra A) : G₁ = G₂ :=
  Set.Subset.antisymm (h₁.subset_of_initialAlgebra_eq h₂ hinit)
    (h₂.subset_of_initialAlgebra_eq h₁ hinit.symm)

/-- **Uniqueness of reduced SAGBI bases.** Any two reduced SAGBI bases of `A` for the same
monomial order are equal as sets. -/
theorem IsReducedSAGBIBasis.eq (h₁ : m.IsReducedSAGBIBasis G₁ A)
    (h₂ : m.IsReducedSAGBIBasis G₂ A) : G₁ = G₂ := h₁.eq_of_initialAlgebra_eq h₂ rfl

/-- Interreduction of a set `B`: keep one polynomial from `B \ {0}` for each irreducible element
of the additive monoid generated by the leading exponents of `B \ {0}`. -/
noncomputable def interreduceSet (m : MonomialOrder.{u, w} σ)
    (B : Set (MvPolynomial σ k)) : Set (MvPolynomial σ k) :=
  Set.range fun a :
      {a ∈ AddSubmonoid.closure (m.degree '' (B \ {0})) | a ≠ 0 ∧
        ∀ x ∈ AddSubmonoid.closure (m.degree '' (B \ {0})),
          ∀ y ∈ AddSubmonoid.closure (m.degree '' (B \ {0})),
            a = x + y → x = 0 ∨ y = 0} ↦
    Classical.choose (show ∃ f ∈ B, f ≠ 0 ∧ m.degree f = a.1 from by
      have ⟨z, hz⟩ := a; dsimp only at hz ⊢
      have haT : z ∈ m.degree '' (B \ {0}) := by
        induction hz.1 using AddSubmonoid.closure_induction with
        | mem _ hx => exact hx
        | zero => exact absurd rfl hz.2.1
        | add x y hx hy ihx ihy =>
          rcases hz.2.2 x hx y hy rfl with rfl | rfl
          · rw [zero_add] at hz ⊢; exact ihy ⟨hy, hz.2⟩
          · rw [add_zero] at hz ⊢; exact ihx ⟨hx, hz.2⟩
      obtain ⟨f, ⟨hfB, hf0⟩, hdeg⟩ := haT; exact ⟨f, hfB, hf0, hdeg⟩)

private lemma interreduceSet_props (B : Set (MvPolynomial σ k)) :
    m.interreduceSet B ⊆ B ∧ (0 : MvPolynomial σ k) ∉ m.interreduceSet B ∧
      Set.InjOn m.degree (m.interreduceSet B) ∧
      m.degree '' m.interreduceSet B =
        addIrreducibles (AddSubmonoid.closure (m.degree '' (B \ {0}))) := by
  have hex (a : addIrreducibles (AddSubmonoid.closure (m.degree '' (B \ {0})))) :
      ∃ f ∈ B, f ≠ 0 ∧ m.degree f = a.1 :=
    let ⟨f, ⟨hfB, hf0⟩, hdeg⟩ := addIrreducibles_subset_of_closure_eq rfl a.2
    ⟨f, hfB, hf0, hdeg⟩
  have hspec (a) := Classical.choose_spec (hex a)
  refine ⟨by rintro _ ⟨a, rfl⟩; exact (hspec a).1,
    by rintro ⟨a, ha⟩; exact (hspec a).2.1 ha, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hdeg
    exact congrArg (fun x ↦ Classical.choose (hex x))
      (Subtype.ext (by rw [← (hspec a).2.2, ← (hspec b).2.2, hdeg]))
  · ext d; refine ⟨?_, fun hd ↦ ⟨_, ⟨⟨d, hd⟩, rfl⟩, (hspec ⟨d, hd⟩).2.2⟩⟩
    rintro ⟨_, ⟨a, rfl⟩, rfl⟩; rw [(hspec a).2.2]; exact a.2

/-- Every element of `m.interreduceSet B` belongs to `B`. -/
theorem interreduceSet_subset (B : Set (MvPolynomial σ k)) : m.interreduceSet B ⊆ B :=
  (interreduceSet_props B).1

/-- Interreduction preserves finiteness. -/
theorem finite_interreduceSet (hB : B.Finite) : (m.interreduceSet B).Finite :=
  hB.subset (interreduceSet_subset B)

/-- The interreduction of any set `B` is interreduced. -/
theorem isInterreduced_interreduceSet (B : Set (MvPolynomial σ k)) :
    m.IsInterreduced (m.interreduceSet B) :=
  let ⟨_, h0, hinj, himg⟩ := interreduceSet_props B
  isInterreduced_of_injOn_degree_eq_addIrreducibles h0 hinj himg

/-- The leading terms of `m.interreduceSet B` generate the same subalgebra as those of `B`. -/
theorem adjoin_leadingTerm_interreduceSet (B : Set (MvPolynomial σ k)) :
    Algebra.adjoin k (m.leadingTerm '' m.interreduceSet B) =
      Algebra.adjoin k (m.leadingTerm '' B) := by
  have hprops := interreduceSet_props (m := m) B
  have hcl : AddSubmonoid.closure (m.degree '' (m.interreduceSet B \ {0})) =
      AddSubmonoid.closure (m.degree '' (B \ {0})) := by
    rw [Set.sdiff_singleton_eq_self hprops.2.1, hprops.2.2.2, closure_addIrreducibles]
  have hle {S₁ S₂ : Set (MvPolynomial σ k)}
      (h : AddSubmonoid.closure (m.degree '' (S₁ \ {0})) =
        AddSubmonoid.closure (m.degree '' (S₂ \ {0}))) :
      Algebra.adjoin k (m.leadingTerm '' S₁) ≤ Algebra.adjoin k (m.leadingTerm '' S₂) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨f, hf, rfl⟩; rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · exact leadingTerm_mem_adjoin_leadingTerm_iff.2
        (h ▸ AddSubmonoid.subset_closure ⟨f, ⟨hf, hf0⟩, rfl⟩)
  exact le_antisymm (hle hcl) (hle hcl.symm)

/-- The interreduction of a SAGBI basis of `A` is again a SAGBI basis of `A`. -/
theorem IsSAGBIBasis.interreduceSet (hB : m.IsSAGBIBasis B A) :
    m.IsSAGBIBasis (m.interreduceSet B) A :=
  isSAGBIBasis_iff.2 ⟨(interreduceSet_subset B).trans hB.subset,
    (adjoin_leadingTerm_interreduceSet B).trans hB.adjoin_leadingTerm⟩

/-- The interreduction of a SAGBI basis of `A` generates `A`. -/
theorem adjoin_interreduceSet_eq (hB : m.IsSAGBIBasis B A) :
    Algebra.adjoin k (m.interreduceSet B) = A := hB.interreduceSet.adjoin_eq

private lemma exists_reduced_elem (m : MonomialOrder.{u, w} σ)
    (A : Subalgebra k (MvPolynomial σ k)) {a : σ →₀ ℕ}
    (ha : a ∈ addIrreducibles (m.leadingExponents A)) :
    ∃ g ∈ A, g ≠ 0 ∧ m.degree g = a ∧ m.Monic g ∧
      ∀ c ∈ (m.tail g).support, c ∉ m.leadingExponents A := by
  classical
  obtain ⟨f₀, hf₀A, hf₀0, hdeg₀⟩ := m.mem_leadingExponents_iff.1 ha.1
  set f : MvPolynomial σ k := m.monicNormalize f₀
  have hf_deg : m.degree f = a := (degree_monicNormalize f₀).trans hdeg₀
  let b : {g : A // g.1 ≠ 0 ∧ m.degree g.1 ≺[m] a} → MvPolynomial σ k := fun g ↦ g.1.1
  obtain ⟨Q, r, hsub⟩ := m.exists_isSubduction (b := b) (fun g ↦ g.2.1) (m.tail f)
  let g : MvPolynomial σ k := monomial a (1 : k) + r
  have hfa : f = monomial a (1 : k) + (aeval b Q + r) := by
    rw [← hsub.eq_aeval_add]
    conv_lhs => rw [← m.leadingTerm_add_tail f, leadingTerm, hf_deg,
      (monic_monicNormalize hf₀0).leadingCoeff_eq_one]
  have hQmem : aeval b Q ∈ A := (Algebra.adjoin_le (Set.range_subset_iff.2 fun x ↦ x.1.2) :
    Algebra.adjoin k (Set.range b) ≤ A) (by rw [← aeval_range]; exact ⟨Q, rfl⟩)
  have hgA : g ∈ A := (show g = f - aeval b Q by dsimp [g]; rw [hfa]; ring) ▸
    A.sub_mem (monicNormalize_mem_iff.2 hf₀A) hQmem
  have hr_deg : m.degree r ≺[m] a :=
    hsub.degree_le.trans_lt (hf_deg ▸ (m.degree_tail_lt_iff f).2 (hf_deg.symm ▸ ha.2.1))
  have hr_lt : m.degree r ≺[m] m.degree (monomial a (1 : k)) := by
    rwa [m.degree_monomial, ite_eq_right one_ne_zero]
  have hg_deg : m.degree g = a := by
    simpa [g, add_comm, m.degree_monomial, one_ne_zero] using
      m.degree_add_eq_right_of_lt (f := r) (g := monomial a (1 : k)) hr_lt
  have hg_mon : m.Monic g := (monic_monomial_one).add_of_lt hr_lt
  refine ⟨g, hgA, hg_mon.ne_zero, hg_deg, hg_mon, fun c hc hcA ↦ ?_⟩
  have hgtail : m.tail g = r := by
    simp [g, tail_def, leadingTerm, hg_deg, hg_mon.leadingCoeff_eq_one]
  obtain ⟨h, hhA, hh0, hch⟩ := m.mem_leadingExponents_iff.1 hcA
  exact hsub.irreducible c (hgtail ▸ hc) (AddSubmonoid.subset_closure
    ⟨⟨⟨h, hhA⟩, hh0, hch ▸ (m.le_degree (hgtail ▸ hc)).trans_lt hr_deg⟩, hch⟩)

/-- The canonical reduced SAGBI basis of a subalgebra `A` for `m`, consisting of all monic
polynomials in `A` whose leading exponent is irreducible in `m.leadingExponents A` and whose tail
has support disjoint from `m.leadingExponents A`. -/
noncomputable def reducedSAGBIBasis (m : MonomialOrder.{u, w} σ)
    (A : Subalgebra k (MvPolynomial σ k)) : Set (MvPolynomial σ k) :=
  {g ∈ A | m.Monic g ∧ m.degree g ≠ 0 ∧
    (∀ x ∈ m.leadingExponents A, ∀ y ∈ m.leadingExponents A,
      m.degree g = x + y → x = 0 ∨ y = 0) ∧
    ∀ c ∈ (m.tail g).support, c ∉ m.leadingExponents A}

/-- `m.reducedSAGBIBasis A` is unconditionally a reduced SAGBI basis of `A` for `m`. -/
theorem isReducedSAGBIBasis_reducedSAGBIBasis (A : Subalgebra k (MvPolynomial σ k)) :
    m.IsReducedSAGBIBasis (m.reducedSAGBIBasis A) A := by
  set G := m.reducedSAGBIBasis A
  have h0 : (0 : MvPolynomial σ k) ∉ G := fun hg ↦ hg.2.1.ne_zero rfl
  have hinj : Set.InjOn m.degree G := by
    intro g₁ hg₁ g₂ hg₂ hdeg; by_contra hne
    have hdiff_ne : g₁ - g₂ ≠ 0 := sub_ne_zero.2 hne
    have hc := m.degree_mem_leadingExponents (A.sub_mem hg₁.1 hg₂.1) hdiff_ne
    have hsupp := m.degree_mem_support hdiff_ne
    rw [congrArg MvPolynomial.support (sub_eq_tail_sub_tail hg₁.2.1 hg₂.2.1 hdeg.symm)] at hsupp
    classical
    rcases Finset.mem_union.1 (support_sub σ _ _ hsupp) with h1 | h2 <;>
      [exact hg₁.2.2.2.2 _ h1 hc; exact hg₂.2.2.2.2 _ h2 hc]
  have himg : m.degree '' G = addIrreducibles (m.leadingExponents A) := by
    ext d; constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨m.degree_mem_leadingExponents hg.1 hg.2.1.ne_zero, hg.2.2.1, hg.2.2.2.1⟩
    · intro hd; obtain ⟨g, hgA, _, hdeg, hmon, htail⟩ := exists_reduced_elem m A hd
      exact ⟨g, ⟨hgA, hmon, hdeg ▸ hd.2.1,
        fun x hx y hy hxy ↦ hd.2.2 x hx y hy (hdeg ▸ hxy), htail⟩, hdeg⟩
  have hSAGBI : m.IsSAGBIBasis G A := by
    refine isSAGBIBasis_iff_degree_mem_closure.2 ⟨fun _ hg ↦ hg.1, fun f hf hf0 ↦ ?_⟩
    rw [Set.sdiff_singleton_eq_self h0, himg, closure_addIrreducibles]
    exact m.degree_mem_leadingExponents hf hf0
  refine ⟨hSAGBI, isInterreduced_of_injOn_degree_eq_addIrreducibles h0 hinj himg,
    fun g hg ↦ ⟨hg.2.1, fun c hc hcCl ↦ ?_⟩⟩
  rw [hSAGBI.closure_degree_eq] at hcCl; exact hg.2.2.2.2 c hc hcCl

/-- If `A` admits a finite SAGBI basis for `m`, then `m.reducedSAGBIBasis A` is finite. -/
theorem finite_reducedSAGBIBasis
    (h : ∃ B : Set (MvPolynomial σ k), B.Finite ∧ m.IsSAGBIBasis B A) :
    (m.reducedSAGBIBasis A).Finite := by
  obtain ⟨B, hBfin, hBA⟩ := h
  have hred := m.isReducedSAGBIBasis_reducedSAGBIBasis A
  have himg_sub : m.degree '' m.reducedSAGBIBasis A ⊆ m.degree '' B := by
    rw [hred.degree_image_eq_addIrreducibles]
    exact (addIrreducibles_subset_of_closure_eq hBA.closure_degree_eq).trans
      (Set.image_mono Set.sdiff_subset)
  exact Set.Finite.of_finite_image ((hBfin.image m.degree).subset himg_sub) hred.degree_injective

/-- Every `k`-subalgebra of `MvPolynomial σ k` has a unique reduced SAGBI basis for `m`. -/
theorem exists_unique_isReducedSAGBIBasis (m : MonomialOrder.{u, w} σ)
    (A : Subalgebra k (MvPolynomial σ k)) :
    ∃! G : Set (MvPolynomial σ k), m.IsReducedSAGBIBasis G A :=
  ⟨m.reducedSAGBIBasis A, m.isReducedSAGBIBasis_reducedSAGBIBasis A,
    fun _ hG ↦ hG.eq (m.isReducedSAGBIBasis_reducedSAGBIBasis A)⟩

end SubductionTheory

/-! ### 5. Invariance under agreement of leading terms or degrees -/

section LeadingTransfer

variable {σ : Type u} {k : Type v} [Field k] {G : Set (MvPolynomial σ k)}
  {A : Subalgebra k (MvPolynomial σ k)}

private lemma degree_eq_of_leadingTerm_eq {m₁ : MonomialOrder.{u, w} σ}
    {m₂ : MonomialOrder.{u, w'} σ} {g : MvPolynomial σ k}
    (hlt : m₂.leadingTerm g = m₁.leadingTerm g) : m₂.degree g = m₁.degree g := by
  classical
  rcases eq_or_ne g 0 with rfl | hg0; · simp
  have h := congrArg m₂.degree hlt
  rwa [m₂.degree_leadingTerm, leadingTerm, m₂.degree_monomial,
    ite_eq_right fun hc ↦ absurd hc (m₁.leadingCoeff_ne_zero_iff.2 hg0)] at h

/-- If two monomial orders agree on the leading exponents of every element of a SAGBI basis `G`
of `A`, then `G` is also a SAGBI basis of `A` for the second order. -/
theorem IsSAGBIBasis.of_forall_degree_eq {m₁ : MonomialOrder.{u, w} σ}
    {m₂ : MonomialOrder.{u, w'} σ} (h₁ : m₁.IsSAGBIBasis G A)
    (hdeg : ∀ g ∈ G, m₂.degree g = m₁.degree g) : m₂.IsSAGBIBasis G A := by
  classical
  refine isSAGBIBasis_iff_degree_mem_closure.2 ⟨h₁.subset, fun f hfA hf0 ↦ ?_⟩
  let b : ↥(G \ {0}) → MvPolynomial σ k := Subtype.val
  obtain ⟨Q, r, hsub⟩ := m₂.exists_isSubduction (b := b) (fun g ↦ g.2.2) f
  have hrA : r ∈ A :=
    (hsub.remainder_mem_iff fun _ ⟨g, hg⟩ ↦ hg ▸ h₁.subset g.2.1).2 hfA
  have hred₁ : m₁.IsReducedWithRespectTo r G := fun a ha haCl ↦ hsub.irreducible a ha
    (AddSubmonoid.closure_mono (by
      rintro _ ⟨g, ⟨hgG, hg0⟩, rfl⟩; exact ⟨⟨g, ⟨hgG, hg0⟩⟩, hdeg g hgG⟩) haCl)
  have hfQ : aeval b Q = f := by
    have h := hsub.eq_aeval_add
    rw [h₁.eq_zero_of_mem_of_isReducedWithRespectTo hrA hred₁, add_zero] at h; exact h.symm
  by_contra hnot
  have hcoeff0 : (aeval b Q).coeff (m₂.degree f) = 0 := by
    rw [Q.as_sum, map_sum, coeff_sum]; refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [← mul_one (Q.coeff u), ← C_mul_monomial, map_mul, aeval_C, algebraMap_eq, coeff_C_mul]
    have hne : Finsupp.linearCombination ℕ (m₂.degree ∘ b) u ≠ m₂.degree f := fun heq ↦
      hnot <| heq ▸ AddSubmonoid.closure_mono (by rintro _ ⟨g, rfl⟩; exact ⟨g.1, g.2, rfl⟩)
        (AddSubmonoid.mem_closure_range_iff.2 ⟨u, Finsupp.linearCombination_apply ℕ u⟩)
    have hlt : m₂.degree (aeval b (monomial u (1 : k))) ≺[m₂] m₂.degree f := by
      rw [m₂.degree_aeval_monomial_one_of_ne_zero fun g ↦ g.2.2]
      exact lt_of_le_of_ne (hsub.support_le u hu) (m₂.toSyn.injective.ne hne)
    rw [m₂.coeff_eq_zero_of_lt hlt, mul_zero]
  exact hf0 (m₂.coeff_degree_eq_zero_iff.1 (hfQ ▸ hcoeff0))

/-- If two monomial orders agree on the leading terms of every element of a SAGBI basis `G` of `A`,
then `G` is also a SAGBI basis of `A` for the second order. -/
theorem IsSAGBIBasis.of_forall_leadingTerm_eq {m₁ : MonomialOrder.{u, w} σ}
    {m₂ : MonomialOrder.{u, w'} σ} (h₁ : m₁.IsSAGBIBasis G A)
    (hlt : ∀ g ∈ G, m₂.leadingTerm g = m₁.leadingTerm g) : m₂.IsSAGBIBasis G A :=
  h₁.of_forall_degree_eq fun g hg ↦ degree_eq_of_leadingTerm_eq (hlt g hg)

/-- Interreduction is preserved when switching to a monomial order with the same leading exponents
on `G`. -/
theorem IsInterreduced.of_forall_degree_eq {m₁ : MonomialOrder.{u, w} σ}
    {m₂ : MonomialOrder.{u, w'} σ} (h₁ : m₁.IsInterreduced G)
    (hdeg : ∀ g ∈ G, m₂.degree g = m₁.degree g) : m₂.IsInterreduced G := by
  rw [isInterreduced_iff_degree_notMem_closure] at h₁ ⊢
  refine ⟨h₁.1, fun f hf ↦ ?_⟩
  rw [hdeg f hf, Set.image_congr fun g (hg : g ∈ G \ {f}) ↦ hdeg g hg.1]; exact h₁.2 f hf

/-- Being a reduced set is preserved when switching to a monomial order with the same leading
exponents on `G`. -/
theorem IsReducedSet.of_forall_degree_eq {m₁ : MonomialOrder.{u, w} σ}
    {m₂ : MonomialOrder.{u, w'} σ} (h₁ : m₁.IsReducedSet G)
    (hdeg : ∀ g ∈ G, m₂.degree g = m₁.degree g) : m₂.IsReducedSet G := by
  refine ⟨h₁.isInterreduced.of_forall_degree_eq hdeg, fun f hf ↦ ⟨?_, fun a ha ↦ ?_⟩⟩
  · rw [Monic, m₁.leadingCoeff_eq_of_degree_eq m₂ (hdeg f hf)]
    exact (h₁.monic hf).leadingCoeff_eq_one
  · have htail : m₂.tail f = m₁.tail f := by
      rw [tail_def, tail_def, m₁.leadingTerm_eq_of_degree_eq m₂ (hdeg f hf)]
    rw [htail] at ha; rw [Set.image_congr fun g (hg : g ∈ G \ {0}) ↦ hdeg g hg.1]
    exact h₁.isReducedWithRespectTo_tail hf a ha

/-- Being a reduced SAGBI basis is preserved when switching to a monomial order with the same
leading exponents on `G`. -/
theorem IsReducedSAGBIBasis.of_forall_degree_eq {m₁ : MonomialOrder.{u, w} σ}
    {m₂ : MonomialOrder.{u, w'} σ} (h₁ : m₁.IsReducedSAGBIBasis G A)
    (hdeg : ∀ g ∈ G, m₂.degree g = m₁.degree g) : m₂.IsReducedSAGBIBasis G A :=
  ⟨h₁.isSAGBIBasis.of_forall_degree_eq hdeg, h₁.isReducedSet.of_forall_degree_eq hdeg⟩

/-- Being a reduced SAGBI basis is preserved when switching to a monomial order with the same
leading terms on `G`. -/
theorem IsReducedSAGBIBasis.of_forall_leadingTerm_eq {m₁ : MonomialOrder.{u, w} σ}
    {m₂ : MonomialOrder.{u, w'} σ} (h₁ : m₁.IsReducedSAGBIBasis G A)
    (hlt : ∀ g ∈ G, m₂.leadingTerm g = m₁.leadingTerm g) : m₂.IsReducedSAGBIBasis G A :=
  h₁.of_forall_degree_eq fun g hg ↦ degree_eq_of_leadingTerm_eq (hlt g hg)

end LeadingTransfer

/-! ### 6. Injective-degree SAGBI criterion -/

section InjectiveDegree

variable {σ : Type u} {k : Type v} [Field k] {m : MonomialOrder.{u, w} σ}

/-- If the exponent linear combination map `u ↦ ∑ i, u i • m.degree (b i)` is injective, then
`Set.range b` is a SAGBI basis of the subalgebra it generates. -/
theorem isSAGBIBasis_range_of_injective_degree {ι : Type*} {b : ι → MvPolynomial σ k}
    (hinj : Function.Injective (Finsupp.linearCombination ℕ (m.degree ∘ b))) :
    m.IsSAGBIBasis (Set.range b) (Algebra.adjoin k (Set.range b)) := by
  have hb0 : ∀ i, b i ≠ 0 := fun i hi ↦ Finsupp.single_ne_zero.2 one_ne_zero
    (hinj (by rw [Finsupp.linearCombination_single, one_smul, Function.comp_apply, hi,
      m.degree_zero, map_zero]))
  let c : ι → MvPolynomial σ k := fun i ↦ m.monicNormalize (b i)
  have hc : ∀ i, m.Monic (c i) := fun i ↦ monic_monicNormalize (hb0 i)
  have hdeg : (fun i ↦ m.degree (c i)) = m.degree ∘ b :=
    funext fun i ↦ degree_monicNormalize _
  have hJ : TauCeti.toricIdeal k (fun i ↦ m.degree (c i)) =
      Ideal.span (Set.range fun j : Empty ↦
        monomial (Empty.elim j) (1 : k) - monomial (Empty.elim j) 1) := by
    rw [Set.range_eq_empty, Ideal.span_empty, TauCeti.toricIdeal_eq_span, Ideal.span_eq_bot]
    rintro _ ⟨u, v, huv, rfl⟩; rw [hdeg] at huv; rw [hinj huv, sub_self]
  have hc_sagbi := (isSAGBIBasis_range_iff_forall_exists_aeval_eq hc hJ).2 fun j ↦ Empty.elim j
  have hrange : Set.range c = m.monicNormalize '' Set.range b := by
    ext x; simp [c, Set.mem_range, Set.mem_image]
  rwa [hrange, adjoin_image_monicNormalize, isSAGBIBasis_image_monicNormalize_iff] at hc_sagbi

@[simp] theorem isReducedSAGBIBasis_singleton_X (m : MonomialOrder.{u, w} σ) (i : σ) :
    m.IsReducedSAGBIBasis ({X i} : Set (MvPolynomial σ k)) (Algebra.adjoin k {X i}) := by
  refine ⟨?_, m.isReducedSet_singleton_X i⟩
  rw [← Set.range_const (ι := Unit) (c := (X i : MvPolynomial σ k))]
  refine isSAGBIBasis_range_of_injective_degree fun u v huv ↦ Finsupp.ext fun _ ↦ ?_
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply] at huv
  simpa [Finsupp.sum_fintype, m.degree_X] using congrArg (· i) huv

/-- Two polynomials whose leading exponents have no nontrivial `ℕ`-linear relation form a SAGBI
basis of the subalgebra they generate. -/
theorem isSAGBIBasis_pair_of_indep {f g : MvPolynomial σ k}
    (hindep : ∀ a b : ℕ, a • m.degree f = b • m.degree g → a = 0 ∧ b = 0) :
    m.IsSAGBIBasis ({f, g} : Set (MvPolynomial σ k)) (Algebra.adjoin k {f, g}) := by
  have hrange : Set.range ![f, g] = ({f, g} : Set (MvPolynomial σ k)) := by
    ext x; simp [eq_comm, or_comm]
  rw [← hrange]
  refine isSAGBIBasis_range_of_injective_degree fun u v huv ↦ ?_
  have hcoord {a b c d : ℕ}
      (h : a • m.degree f + b • m.degree g = c • m.degree f + d • m.degree g) :
      a = c ∧ b = d := by
    wlog hac : c ≤ a generalizing a b c d
    · exact (this h.symm (le_of_not_ge hac)).imp Eq.symm Eq.symm
    obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le' hac
    have h1 : k₁ • m.degree f + b • m.degree g = d • m.degree g :=
      add_left_cancel (by rw [add_nsmul, add_assoc, add_left_comm] at h; exact h)
    rcases le_total b d with hbd | hdb
    · obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le' hbd; rw [add_nsmul] at h1
      obtain ⟨rfl, rfl⟩ := hindep k₁ k₂ (add_right_cancel h1); simp
    · obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le' hdb
      have h0 : k₁ • m.degree f + k₂ • m.degree g = 0 :=
        add_right_cancel (by rw [add_nsmul, ← add_assoc] at h1; exact h1.trans (zero_add _).symm)
      obtain ⟨hk₁, hk₂⟩ := (Finsupp.add_eq_zero_iff _ _).1 h0
      simp [(hindep k₁ 0 (by simpa using hk₁)).1, (hindep 0 k₂ (by simpa using hk₂.symm)).2]
  obtain ⟨h0, h1⟩ := hcoord (by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using huv)
  ext i; fin_cases i <;> assumption

end InjectiveDegree

/-! ### 7. Nontrivial witnesses on `MvPolynomial (Fin 2) ℚ` -/

section Witnesses

private lemma degree_X_sq (m : MonomialOrder.{0, w} (Fin 2)) (i : Fin 2) :
    m.degree (X i ^ 2 : MvPolynomial (Fin 2) ℚ) = Finsupp.single i 2 := by
  rw [m.degree_pow, m.degree_X, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma monomial_single_two_eq_X_sq (i : Fin 2) :
    monomial (Finsupp.single i 2) (1 : ℚ) = X i ^ 2 := by
  rw [X, monomial_pow, one_pow, Finsupp.smul_single', mul_one]

/-- Positive witness: `{X 0}` is a reduced SAGBI basis of `ℚ[X 0]` in `MvPolynomial (Fin 2) ℚ`
for every monomial order. -/
theorem isReducedSAGBIBasis_witness_singleton_X (m : MonomialOrder.{0, w} (Fin 2)) :
    m.IsReducedSAGBIBasis ({X 0} : Set (MvPolynomial (Fin 2) ℚ)) (Algebra.adjoin ℚ {X 0}) :=
  m.isReducedSAGBIBasis_singleton_X 0

/-- Negative interreduction witness: `{X 0, X 0 ^ 2}` is a SAGBI basis of `ℚ[X 0]` for every
monomial order, yet is not interreduced and hence not a reduced set. -/
theorem isSAGBIBasis_and_not_isInterreduced_witness (m : MonomialOrder.{0, w} (Fin 2)) :
    m.IsSAGBIBasis ({X 0, X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) (Algebra.adjoin ℚ {X 0}) ∧
      ¬ m.IsInterreduced ({X 0, X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) ∧
      ¬ m.IsReducedSet ({X 0, X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) := by
  have hne : (X 0 : MvPolynomial (Fin 2) ℚ) ≠ X 0 ^ 2 := fun h ↦ by
    simpa [X, monomial_pow, Finsupp.single_eq_single_iff] using
      congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) h
  have hsagbi : m.IsSAGBIBasis ({X 0, X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))
      (Algebra.adjoin ℚ {X 0}) :=
    (m.isReducedSAGBIBasis_singleton_X 0).isSAGBIBasis.mono
      (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) fun _ hx ↦
        hx.elim (· ▸ Algebra.subset_adjoin rfl) (· ▸ pow_mem (Algebra.subset_adjoin rfl) 2)
  have hnot_int : ¬ m.IsInterreduced ({X 0, X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) :=
    fun h ↦ by
      have hcl := (isInterreduced_iff_degree_notMem_closure.1 h).2 (X 0 ^ 2) (by simp)
      rw [m.degree_pow] at hcl
      have hx0 : m.degree (X 0 : MvPolynomial (Fin 2) ℚ) ∈ AddSubmonoid.closure (m.degree ''
          (({X 0, X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) \ {X 0 ^ 2})) :=
        AddSubmonoid.subset_closure ⟨X 0, ⟨by simp, hne⟩, rfl⟩
      exact hcl (nsmul_mem hx0 2)
  exact ⟨hsagbi, hnot_int, fun hr ↦ hnot_int hr.isInterreduced⟩

/-- Negative tail-reduction witness: in `{X 0 ^ 2 + X 0, X 0}`, the tail of `X 0 ^ 2 + X 0` is
`X 0`, which is not reduced with respect to the set for any monomial order. -/
theorem not_isReducedSet_witness_tail (m : MonomialOrder.{0, w} (Fin 2)) :
    ¬ m.IsReducedWithRespectTo (m.tail (X 0 ^ 2 + X 0 : MvPolynomial (Fin 2) ℚ))
        {X 0 ^ 2 + X 0, X 0} ∧
      ¬ m.IsReducedSet ({X 0 ^ 2 + X 0, X 0} : Set (MvPolynomial (Fin 2) ℚ)) := by
  have hlt : m.degree (X 0 : MvPolynomial (Fin 2) ℚ) ≺[m]
      m.degree (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
    rw [m.degree_X, degree_X_sq]
    exact lt_of_le_of_ne (m.toSyn_monotone fun i ↦ by fin_cases i <;> simp)
      (m.toSyn.injective.ne fun h ↦ by simpa using congrArg (· 0) h)
  have htail : m.tail (X 0 ^ 2 + X 0 : MvPolynomial (Fin 2) ℚ) = X 0 := by
    rw [tail_def, leadingTerm, m.degree_add_of_lt hlt, m.leadingCoeff_add_of_lt hlt,
      (m.monic_X.pow).leadingCoeff_eq_one, degree_X_sq, monomial_single_two_eq_X_sq,
      add_sub_cancel_left]
  have hnot_red : ¬ m.IsReducedWithRespectTo (m.tail (X 0 ^ 2 + X 0 : MvPolynomial (Fin 2) ℚ))
      {X 0 ^ 2 + X 0, X 0} := fun h ↦ by
    rw [htail] at h; exact h (Finsupp.single 0 1) (by simp [X, support_monomial])
      (AddSubmonoid.subset_closure ⟨X 0, ⟨by simp, X_ne_zero 0⟩, m.degree_X⟩)
  exact ⟨hnot_red, fun hr ↦ hnot_red (hr.isReducedWithRespectTo_tail (by simp))⟩

/-- Interreduced, monic, SAGBI, yet non-reduced witness under `MonomialOrder.lex`:
`{X 0 ^ 2 + X 1, X 1}` has independent leading exponents `(2, 0)` and `(0, 1)` and monic elements,
but the tail `X 1` of `X 0 ^ 2 + X 1` is reducible. -/
theorem isInterreduced_and_not_isReducedSet_witness_lex :
    let G : Set (MvPolynomial (Fin 2) ℚ) := {X 0 ^ 2 + X 1, X 1}
    MonomialOrder.lex.IsSAGBIBasis G (Algebra.adjoin ℚ G) ∧
      MonomialOrder.lex.IsInterreduced G ∧ (∀ g ∈ G, MonomialOrder.lex.Monic g) ∧
      ¬ MonomialOrder.lex.IsReducedSet G := by
  classical
  intro G
  have hlt : MonomialOrder.lex.degree (X 1 : MvPolynomial (Fin 2) ℚ) ≺[MonomialOrder.lex]
      MonomialOrder.lex.degree (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
    rw [MonomialOrder.lex.degree_X, degree_X_sq, MonomialOrder.lex_lt_iff]; exact ⟨0, by simp⟩
  have hdeg1 : MonomialOrder.lex.degree (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ) =
      Finsupp.single 0 2 := by rw [MonomialOrder.lex.degree_add_of_lt hlt, degree_X_sq]
  have hsagbi : MonomialOrder.lex.IsSAGBIBasis G (Algebra.adjoin ℚ G) :=
    isSAGBIBasis_pair_of_indep fun a b h ↦ by
      rw [hdeg1, MonomialOrder.lex.degree_X] at h
      exact ⟨by simpa using congrArg (· (0 : Fin 2)) h,
        by simpa using (congrArg (· (1 : Fin 2)) h).symm⟩
  have hmon1 : MonomialOrder.lex.Monic (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ) :=
    (MonomialOrder.lex.monic_X.pow).add_of_lt hlt
  have hinter : MonomialOrder.lex.IsInterreduced G := by
    refine isInterreduced_iff_degree_notMem_closure.2 ⟨?_, ?_⟩
    · rintro (h | h) <;> [exact hmon1.ne_zero h.symm; exact X_ne_zero 1 h.symm]
    · have hcoord : ∀ {p : MvPolynomial (Fin 2) ℚ} {i : Fin 2},
          (∀ y ∈ G \ {p}, (MonomialOrder.lex.degree y) i = 0) →
          ∀ z ∈ AddSubmonoid.closure (MonomialOrder.lex.degree '' (G \ {p})), z i = 0 := by
        intro p i h0 z hz; induction hz using AddSubmonoid.closure_induction with
        | mem _ h => rcases h with ⟨y, hy, rfl⟩; exact h0 y hy
        | zero => rfl
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
      rintro _ (rfl | rfl) hmem
      · have h := hcoord (i := 0) (fun y hy ↦ by
          obtain rfl : y = X 1 := hy.1.elim (fun he ↦ absurd he hy.2) id
          simp [MonomialOrder.lex.degree_X]) _ hmem
        simp [hdeg1] at h
      · have h := hcoord (i := 1) (fun y hy ↦ by
          obtain rfl : y = X 0 ^ 2 + X 1 := hy.1.elim id (fun he ↦ absurd he hy.2)
          simp [hdeg1]) _ hmem
        simp [MonomialOrder.lex.degree_X] at h
  have hnot_red : ¬ MonomialOrder.lex.IsReducedSet G := fun hr ↦ by
    have htail : MonomialOrder.lex.tail (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℚ) = X 1 := by
      rw [tail_def, leadingTerm, hmon1.leadingCoeff_eq_one, hdeg1, monomial_single_two_eq_X_sq,
        add_sub_cancel_left]
    have hred := hr.isReducedWithRespectTo_tail (Set.mem_insert (X 0 ^ 2 + X 1) _)
    rw [htail] at hred
    exact hred (Finsupp.single 1 1) (by simp [X, support_monomial]) (AddSubmonoid.subset_closure
      ⟨X 1, ⟨by simp [G], X_ne_zero 1⟩, MonomialOrder.lex.degree_X⟩)
  exact ⟨hsagbi, hinter,
    by rintro _ (rfl | rfl) <;> [exact hmon1; exact MonomialOrder.lex.monic_X], hnot_red⟩

/-- Negative monicity witness: `{(2 : ℚ) • X 0}` is an interreduced SAGBI basis of `ℚ[X 0]`
with reduced tail `0`, yet fails `IsReducedSet` because `(2 : ℚ) • X 0` is not monic. -/
theorem isSAGBIBasis_and_not_monic_witness (m : MonomialOrder.{0, w} (Fin 2)) :
    let G : Set (MvPolynomial (Fin 2) ℚ) := {(2 : ℚ) • X 0}
    m.IsSAGBIBasis G (Algebra.adjoin ℚ {X 0}) ∧ m.IsInterreduced G ∧
      ¬ m.Monic ((2 : ℚ) • (X 0 : MvPolynomial (Fin 2) ℚ)) ∧ ¬ m.IsReducedSet G := by
  intro G
  have hdeg : m.degree ((2 : ℚ) • X 0 : MvPolynomial (Fin 2) ℚ) = Finsupp.single 0 1 := by
    rw [m.degree_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
      m.degree_X]
  have hnot_mon : ¬ m.Monic ((2 : ℚ) • (X 0 : MvPolynomial (Fin 2) ℚ)) := by
    rw [Monic, leadingCoeff, hdeg, coeff_smul, ← m.degree_X (σ := Fin 2) (R := ℚ),
      m.monic_X.coeff_degree, smul_eq_mul, mul_one]; norm_num
  have hsagbi : m.IsSAGBIBasis G (Algebra.adjoin ℚ {X 0}) := by
    have hnorm : m.monicNormalize ((2 : ℚ) • X 0 : MvPolynomial (Fin 2) ℚ) = X 0 := by
      rw [monicNormalize_def, leadingCoeff, hdeg, coeff_smul,
        ← m.degree_X (σ := Fin 2) (R := ℚ), m.monic_X.coeff_degree, smul_eq_mul, mul_one,
        ← smul_eq_C_mul, smul_smul]; norm_num
    rw [← isSAGBIBasis_image_monicNormalize_iff,
      show m.monicNormalize '' G = {X 0} by simp [G, hnorm]]
    exact (m.isReducedSAGBIBasis_singleton_X 0).isSAGBIBasis
  exact ⟨hsagbi, (isInterreduced_singleton_iff.2 (hdeg ▸ Finsupp.single_ne_zero.2 one_ne_zero)),
    hnot_mon, fun hr ↦ hnot_mon (hr.monic rfl)⟩

end Witnesses

end MonomialOrder
