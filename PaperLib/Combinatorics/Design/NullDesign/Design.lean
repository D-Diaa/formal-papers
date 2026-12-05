module

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import PaperLib.Combinatorics.Design.NullDesign.Basic
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Null `t`-Designs, Ordered Null `t`-Designs, Antisymmetrizers, and Graver–Jurkat Pods

Permutation null `t`-designs and ordered null `t`-designs in `MonoidAlgebra R (Equiv.Perm σ)`
acting on `MvPolynomial σ R` via `PaperLib.MvPolynomial.permAlgebraHom` (from
`PaperLib.Combinatorics.Design.NullDesign.Basic`): squarefree and bounded-variable polynomial
submodules (reusing `MvPolynomial.squarefreeMonomial` from
`PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner`), monotonicity and low-strength
equivalences, fiber-sum and injective-weight characterizations of ordered null `t`-designs, support
localization and `Equiv.Perm.viaEmbeddingHom` pushforwards, subset antisymmetrizers
`TauCeti.antisymmetrizerOn` over arbitrary commutative rings, Graver–Jurkat disjoint-support
products and transposition pods, and sharpness witnesses.

## Main definitions

- `PaperLib.MvPolynomial.restrictVarsCard`: `R`-submodule of polynomials whose nonzero monomials
  each involve at most `t` distinct variables.
- `PaperLib.MvPolynomial.orderedDesignMonomial`: ordered test monomial
  `∏ i ∈ A, MvPolynomial.X i ^ (i.val + 1)` on `Fin n`.
- `PaperLib.MonoidAlgebra.IsNullDesign`: permutation null `t`-designs annihilating squarefree
  monomials of cardinality at most `t`.
- `PaperLib.MonoidAlgebra.IsOrderedNullDesign`: ordered null `t`-designs annihilating
  `PaperLib.MvPolynomial.restrictVarsCard σ R t`.
- `PaperLib.MonoidAlgebra.finTranspositionPod`: `m`-factor Graver–Jurkat transposition pod on
  `Fin n`.

## Main results

- `PaperLib.MvPolynomial.mem_span_squarefreeMonomial_of_mem_restrictDegree_one`: multilinear
  polynomials of total degree `≤ t` lie in the span of squarefree monomials of size `≤ t`.
- `PaperLib.MonoidAlgebra.isOrderedNullDesign_one_iff_isNullDesign`,
  `PaperLib.MonoidAlgebra.isOrderedNullDesign_iff_sum_coeff_filter_eq_zero`,
  `PaperLib.MonoidAlgebra.isOrderedNullDesign_iff_forall_prod_X_pow`,
  `PaperLib.MonoidAlgebra.isOrderedNullDesign_iff_forall_orderedDesignMonomial`: low-strength
  coincidence, fiber-sum, and injective-weight characterizations of ordered null `t`-designs.
- `PaperLib.MonoidAlgebra.IsNullDesign.mapDomain_viaEmbeddingHom`,
  `PaperLib.MonoidAlgebra.IsNullDesign.mapDomain_viaEmbeddingHom_of_card_le`,
  `PaperLib.MonoidAlgebra.IsOrderedNullDesign.mapDomain_viaEmbeddingHom`: persistence under
  injective pushforwards along `Equiv.Perm.viaEmbeddingHom`.
- `PaperLib.MonoidAlgebra.isNullDesign_antisymmetrizerOn`,
  `PaperLib.MonoidAlgebra.augmentation_evenPart_antisymmetrizerOn`: subset antisymmetrizers
  `TauCeti.antisymmetrizerOn` as universal null `t`-designs and even-part augmentations.
- `PaperLib.MonoidAlgebra.IsNullDesign.mul_of_disjoint`,
  `PaperLib.MonoidAlgebra.IsOrderedNullDesign.mul_of_disjoint`,
  `PaperLib.MonoidAlgebra.isOrderedNullDesign_finTranspositionPod`,
  `PaperLib.MonoidAlgebra.augmentation_evenPart_finTranspositionPod`: Graver–Jurkat
  disjoint-support product theorems and transposition pods.

## References

- T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, Cambridge University Press, 1999,
  ISBN 978-0-521-44432-3, DOI `10.1017/cbo9780511549533`.
- B. E. Sagan, *The Symmetric Group*, Graduate Texts in Mathematics, Springer, 2001,
  ISBN 978-1-4419-2869-6, DOI `10.1007/978-1-4757-6804-6`.
- J. E. Graver and W. B. Jurkat, *The module structure of integral designs*, J. Combin. Theory
  Ser. A **15** (1973), no. 1, 75–90, DOI `10.1016/0097-3165(73)90037-x`.
- P. Frankl and J. Pach, *On the Number of Sets in a Null t-Design*, European J. Combin. **4**
  (1983), no. 1, 21–23, DOI `10.1016/s0195-6698(83)80004-3`.
- S. Cho, *On the Support Size of Null Designs of Finite Ranked Posets*, Combinatorica **19**
  (1999), no. 4, 589–595, DOI `10.1007/s004939970009`.
-/

public section
/-! ### Squarefree Monomials, Bounded-Variable Submodules, and Ordered Test Monomials -/
namespace PaperLib.MvPolynomial
open _root_.MvPolynomial
section MonomialHelpers
variable {σ : Type*}
private theorem finsetSum_single_apply [DecidableEq σ] (A : Finset σ) (w : σ → ℕ) (j : σ) :
    (∑ i ∈ A, Finsupp.single i (w i)) j = if j ∈ A then w j else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    rcases eq_or_ne a j with rfl | hne
    · simp [ha]
    · simp [hne, Ne.symm hne]

private theorem support_finsetSum_single_subset (A : Finset σ) (w : σ → ℕ) :
    (∑ i ∈ A, Finsupp.single i (w i)).support ⊆ A := by
  classical
  intro j hj; rw [Finsupp.mem_support_iff, finsetSum_single_apply] at hj
  by_contra hnot; simp [hnot] at hj

private theorem support_finsetSum_single_eq_of_pos {A : Finset σ} {w : σ → ℕ}
    (hw : ∀ i ∈ A, 0 < w i) : (∑ i ∈ A, Finsupp.single i (w i)).support = A := by
  classical
  ext j; simp only [Finsupp.mem_support_iff, finsetSum_single_apply, ne_eq, ite_eq_right_iff,
    Classical.not_imp]
  exact ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, (hw j hj).ne'⟩⟩

private theorem prod_finset_X_pow_eq_monomial (R : Type*) [CommSemiring R] (A : Finset σ)
    (w : σ → ℕ) :
    (∏ i ∈ A, (X i : MvPolynomial σ R) ^ w i) = monomial (∑ i ∈ A, Finsupp.single i (w i)) 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.prod_insert ha, ih, X_pow_eq_monomial, Finset.sum_insert ha,
      monomial_mul_monomial, mul_one]

private theorem monomial_coeff_eq_smul {R : Type*} [CommSemiring R] (f : MvPolynomial σ R)
    (d : σ →₀ ℕ) : monomial d (f.coeff d) = f.coeff d • monomial d 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

private theorem vars_prod_X_pow_subset (R : Type*) [CommSemiring R] (A : Finset σ) (w : σ → ℕ) :
    (∏ i ∈ A, (X i : MvPolynomial σ R) ^ w i).vars ⊆ A := by
  rw [prod_finset_X_pow_eq_monomial]; by_cases h1 : (1 : R) = 0
  · simp [h1]
  · rw [vars_monomial h1]; exact support_finsetSum_single_subset A w
end MonomialHelpers

section SquarefreeMonomial
variable {σ τ R : Type*} [CommSemiring R]

/-- Renaming variables along `e : σ ↪ τ` maps `squarefreeMonomial R A` to `A.map e`. -/
theorem rename_squarefreeMonomial (e : σ ↪ τ) (A : Finset σ) :
    rename e (squarefreeMonomial R A) = squarefreeMonomial R (A.map e) := by
  simp [squarefreeMonomial_def, map_prod, Finset.prod_map]

/-- Renaming variables along an equivalence `e : σ ≃ τ` maps `squarefreeMonomial R A` to
`A.map e.toEmbedding`. -/
theorem rename_equiv_squarefreeMonomial (e : σ ≃ τ) (A : Finset σ) :
    rename e (squarefreeMonomial R A) = squarefreeMonomial R (A.map e.toEmbedding) :=
  rename_squarefreeMonomial e.toEmbedding A

/-- Every squarefree monomial has individual degree at most `1` in each variable. -/
theorem squarefreeMonomial_mem_restrictDegree_one (A : Finset σ) :
    squarefreeMonomial R A ∈ restrictDegree σ R 1 := by
  classical
  rw [squarefreeMonomial_eq_monomial R, restrictDegree, monomial_mem_restrictSupport]
  refine Or.inl fun j ↦ ?_; rw [finsetSum_single_apply]; split_ifs <;> omega

/-- The total degree of `squarefreeMonomial R A` is at most `A.card`. -/
theorem totalDegree_squarefreeMonomial_le (A : Finset σ) :
    (squarefreeMonomial R A).totalDegree ≤ A.card := by
  rw [squarefreeMonomial_def]
  calc (∏ i ∈ A, (X i : MvPolynomial σ R)).totalDegree
      ≤ ∑ i ∈ A, (X i : MvPolynomial σ R).totalDegree := totalDegree_finsetProd A X
    _ ≤ ∑ _i ∈ A, 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [X]; exact (totalDegree_monomial_le (Finsupp.single i 1) (1 : R)).trans (by simp)
    _ = A.card := by simp

/-- Over a nontrivial ring, the total degree of `squarefreeMonomial R A` equals `A.card`. -/
theorem totalDegree_squarefreeMonomial [Nontrivial R] (A : Finset σ) :
    (squarefreeMonomial R A).totalDegree = A.card := by
  classical
  rw [squarefreeMonomial_eq_monomial R, totalDegree_monomial _ one_ne_zero, Finsupp.sum,
    support_finsetSum_single_eq_of_pos (fun _ _ ↦ Nat.one_pos)]
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans (Finset.card_eq_sum_ones A).symm
  exact (finsetSum_single_apply A (fun _ ↦ 1) j).trans (ite_eq_left_of_eq_true _ _ (eq_true hj))

/-- The variables occurring in `squarefreeMonomial R A` are contained in `A`. -/
theorem vars_squarefreeMonomial_subset (A : Finset σ) : (squarefreeMonomial R A).vars ⊆ A := by
  simpa [squarefreeMonomial_def] using vars_prod_X_pow_subset R A (fun _ ↦ 1)

/-- Every multilinear polynomial `f ∈ restrictDegree σ R 1` of total degree at most `t` lies in the
`R`-span of squarefree monomials `squarefreeMonomial R A` with `A.card ≤ t`. -/
theorem mem_span_squarefreeMonomial_of_mem_restrictDegree_one {f : MvPolynomial σ R} {t : ℕ}
    (hf : f ∈ restrictDegree σ R 1) (ht : f.totalDegree ≤ t) :
    f ∈ Submodule.span R {g | ∃ A : Finset σ, A.card ≤ t ∧ g = squarefreeMonomial R A} := by
  rw [f.as_sum]; refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_eq : ∀ i ∈ d.support, d i = 1 := fun i hi ↦ by
    have hne := Finsupp.mem_support_iff.mp hi
    have hle := (mem_restrictDegree σ f 1).mp hf d hd i; omega
  have hcard : d.support.card ≤ t := by
    have hsum : d.support.card = (d.sum fun _ e ↦ e) := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun i hi ↦ (hd_eq i hi).symm
    exact hsum.trans_le ((le_totalDegree hd).trans ht)
  have hmon : monomial d (1 : R) = squarefreeMonomial R d.support := by
    rw [← prod_X_pow_eq_monomial, squarefreeMonomial_def]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hd_eq i hi, pow_one]
  rw [monomial_coeff_eq_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hcard, hmon⟩)
end SquarefreeMonomial

section RestrictVarsCard
/-- The `R`-submodule of polynomials in `MvPolynomial σ R` whose nonzero monomials each involve at
most `t` distinct variables. -/
noncomputable def restrictVarsCard (σ R : Type*) [CommSemiring R] (t : ℕ) :
    Submodule R (MvPolynomial σ R) := restrictSupport R {d : σ →₀ ℕ | d.support.card ≤ t}

/-- Explicit `restrictSupport` formula for `restrictVarsCard`. -/
theorem restrictVarsCard_def (σ R : Type*) [CommSemiring R] (t : ℕ) :
    restrictVarsCard σ R t = restrictSupport R {d : σ →₀ ℕ | d.support.card ≤ t} := by
  unfold restrictVarsCard; rfl

private theorem prod_X_pow_mem_restrictVarsCard (R : Type*) [CommSemiring R] {σ : Type*}
    {A : Finset σ} {t : ℕ} (w : σ → ℕ) (hA : A.card ≤ t) :
    (∏ i ∈ A, (X i : MvPolynomial σ R) ^ w i) ∈ restrictVarsCard σ R t := by
  rw [prod_finset_X_pow_eq_monomial, restrictVarsCard_def, monomial_mem_restrictSupport]
  exact Or.inl ((Finset.card_le_card (support_finsetSum_single_subset A w)).trans hA)

variable {σ τ R : Type*} [CommSemiring R]

/-- Membership characterization for `restrictVarsCard σ R t`. -/
@[grind =] theorem mem_restrictVarsCard {f : MvPolynomial σ R} {t : ℕ} :
    f ∈ restrictVarsCard σ R t ↔ ∀ d ∈ f.support, d.support.card ≤ t := by
  simp [restrictVarsCard_def, mem_restrictSupport_iff, Set.subset_def]

/-- Monotonicity of `restrictVarsCard` in the variable-count bound `t`. -/
theorem restrictVarsCard_mono {s t : ℕ} (h : s ≤ t) :
    restrictVarsCard σ R s ≤ restrictVarsCard σ R t :=
  AddMonoidAlgebra.supported_mono fun _ hd ↦ le_trans hd h

/-- Polynomials of total degree at most `t` involve at most `t` variables per monomial. -/
theorem restrictTotalDegree_le_restrictVarsCard (t : ℕ) :
    restrictTotalDegree σ R t ≤ restrictVarsCard σ R t :=
  AddMonoidAlgebra.supported_mono fun d hd ↦ by
    have hcard : d.support.card ≤ (d.sum fun _ e ↦ e) := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact hcard.trans hd

private theorem rename_mem_restrictVarsCard_of_fn (g : σ → τ) {f : MvPolynomial σ R} {t : ℕ}
    (hf : f ∈ restrictVarsCard σ R t) : rename g f ∈ restrictVarsCard τ R t := by
  classical
  rw [f.as_sum, map_sum]; refine Submodule.sum_mem _ fun d hd ↦ ?_
  rw [rename_monomial, restrictVarsCard_def, monomial_mem_restrictSupport]
  exact Or.inl <| (Finset.card_le_card Finsupp.mapDomain_support).trans <|
    Finset.card_image_le.trans (mem_restrictVarsCard.mp hf d hd)

/-- Renaming variables along an embedding preserves `restrictVarsCard`. -/
theorem rename_mem_restrictVarsCard (e : σ ↪ τ) {f : MvPolynomial σ R} {t : ℕ}
    (hf : f ∈ restrictVarsCard σ R t) : rename e f ∈ restrictVarsCard τ R t :=
  rename_mem_restrictVarsCard_of_fn e hf

/-- Renaming variables along an equivalence `e : σ ≃ τ` preserves `restrictVarsCard`
bidirectionally. -/
theorem rename_equiv_mem_restrictVarsCard_iff (e : σ ≃ τ) {f : MvPolynomial σ R} {t : ℕ} :
    rename e f ∈ restrictVarsCard τ R t ↔ f ∈ restrictVarsCard σ R t :=
  ⟨fun h ↦ by simpa using rename_mem_restrictVarsCard_of_fn e.symm h,
    rename_mem_restrictVarsCard_of_fn e⟩
end RestrictVarsCard

section OrderedDesignMonomial
/-- The ordered test monomial `∏ i ∈ A, X i ^ (i.val + 1)` in `MvPolynomial (Fin n) R`. -/
noncomputable def orderedDesignMonomial (R : Type*) [CommSemiring R] {n : ℕ}
    (A : Finset (Fin n)) : MvPolynomial (Fin n) R := ∏ i ∈ A, X i ^ (i.val + 1)

/-- Explicit product definition of `orderedDesignMonomial`. -/
theorem orderedDesignMonomial_def (R : Type*) [CommSemiring R] {n : ℕ} (A : Finset (Fin n)) :
    orderedDesignMonomial R A = ∏ i ∈ A, X i ^ (i.val + 1) := by
  unfold orderedDesignMonomial; rfl

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The ordered test monomial on the empty set is `1`. -/
@[simp] theorem orderedDesignMonomial_empty :
    orderedDesignMonomial R (∅ : Finset (Fin n)) = 1 := Finset.prod_empty

/-- `orderedDesignMonomial` maps disjoint unions to products. -/
theorem orderedDesignMonomial_union_of_disjoint {A B : Finset (Fin n)} (h : Disjoint A B) :
    orderedDesignMonomial R (A ∪ B) = orderedDesignMonomial R A * orderedDesignMonomial R B :=
  Finset.prod_union h

/-- Variables occurring in `orderedDesignMonomial R A` are contained in `A`. -/
theorem vars_orderedDesignMonomial_subset (A : Finset (Fin n)) :
    (orderedDesignMonomial R A).vars ⊆ A := by
  rw [orderedDesignMonomial_def]; exact vars_prod_X_pow_subset R A (fun i ↦ i.val + 1)

/-- Whenever `A.card ≤ t`, `orderedDesignMonomial R A` lies in `restrictVarsCard (Fin n) R t`. -/
theorem orderedDesignMonomial_mem_restrictVarsCard {A : Finset (Fin n)} {t : ℕ} (hA : A.card ≤ t) :
    orderedDesignMonomial R A ∈ restrictVarsCard (Fin n) R t := by
  rw [orderedDesignMonomial_def, prod_finset_X_pow_eq_monomial, restrictVarsCard_def,
    monomial_mem_restrictSupport]
  exact Or.inl ((Finset.card_le_card (support_finsetSum_single_subset A _)).trans hA)
end OrderedDesignMonomial
end PaperLib.MvPolynomial

/-! ### Null `t`-Designs, Ordered Null `t`-Designs, and Characterizations -/
namespace PaperLib.MonoidAlgebra
open _root_.MonoidAlgebra PaperLib.MvPolynomial
section DesignDefs
/-- An element `ν : MonoidAlgebra R (Equiv.Perm σ)` is a null `t`-design if it annihilates every
squarefree monomial `MvPolynomial.squarefreeMonomial R A` with `A.card ≤ t`. -/
def IsNullDesign {σ R : Type*} [CommSemiring R] (t : ℕ)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) : Prop :=
  ∀ A : Finset σ, A.card ≤ t →
    MvPolynomial.permAlgebraHom σ R ν (MvPolynomial.squarefreeMonomial R A) = 0

/-- Unfolding equivalence for `PaperLib.MonoidAlgebra.IsNullDesign`. -/
theorem isNullDesign_def {σ R : Type*} [CommSemiring R] (t : ℕ)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    IsNullDesign t ν ↔ ∀ A : Finset σ, A.card ≤ t →
      MvPolynomial.permAlgebraHom σ R ν (MvPolynomial.squarefreeMonomial R A) = 0 := Iff.rfl

/-- An element `ν : MonoidAlgebra R (Equiv.Perm σ)` is an ordered null `t`-design if it annihilates
the bounded-variable submodule `PaperLib.MvPolynomial.restrictVarsCard σ R t`. -/
def IsOrderedNullDesign {σ R : Type*} [CommSemiring R] (t : ℕ)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) : Prop :=
  ∀ f ∈ MvPolynomial.restrictVarsCard σ R t, MvPolynomial.permAlgebraHom σ R ν f = 0

/-- Unfolding equivalence for `PaperLib.MonoidAlgebra.IsOrderedNullDesign`. -/
theorem isOrderedNullDesign_def {σ R : Type*} [CommSemiring R] (t : ℕ)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    IsOrderedNullDesign t ν ↔
      ∀ f ∈ MvPolynomial.restrictVarsCard σ R t, MvPolynomial.permAlgebraHom σ R ν f = 0 := Iff.rfl
end DesignDefs

section DesignBasicSemiring
variable {σ R : Type*} [CommSemiring R]

/-- `0` is a null `t`-design for every `t`. -/
@[simp] theorem IsNullDesign.zero (t : ℕ) : IsNullDesign t (0 : MonoidAlgebra R (Equiv.Perm σ)) :=
  fun _ _ ↦ by simp

/-- The sum of two null `t`-designs is a null `t`-design. -/
theorem IsNullDesign.add {t : ℕ} {μ ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hμ : IsNullDesign t μ) (hν : IsNullDesign t ν) : IsNullDesign t (μ + ν) :=
  fun A hA ↦ by simp [map_add, hμ A hA, hν A hA]

/-- Scalar multiples of a null `t`-design are null `t`-designs. -/
theorem IsNullDesign.smul {t : ℕ} (c : R) {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hν : IsNullDesign t ν) : IsNullDesign t (c • ν) := fun A hA ↦ by simp [map_smul, hν A hA]

/-- Downward monotonicity of null `t`-designs in the strength `t`. -/
theorem IsNullDesign.mono {s t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hst : s ≤ t) (hν : IsNullDesign t ν) : IsNullDesign s ν := fun A hA ↦ hν A (hA.trans hst)

/-- `0` is an ordered null `t`-design for every `t`. -/
@[simp] theorem IsOrderedNullDesign.zero (t : ℕ) :
    IsOrderedNullDesign t (0 : MonoidAlgebra R (Equiv.Perm σ)) := fun _ _ ↦ by simp

/-- The sum of two ordered null `t`-designs is an ordered null `t`-design. -/
theorem IsOrderedNullDesign.add {t : ℕ} {μ ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hμ : IsOrderedNullDesign t μ) (hν : IsOrderedNullDesign t ν) : IsOrderedNullDesign t (μ + ν) :=
  fun f hf ↦ by simp [map_add, hμ f hf, hν f hf]

/-- Scalar multiples of an ordered null `t`-design are ordered null `t`-designs. -/
theorem IsOrderedNullDesign.smul {t : ℕ} (c : R) {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hν : IsOrderedNullDesign t ν) : IsOrderedNullDesign t (c • ν) :=
  fun f hf ↦ by simp [map_smul, hν f hf]

/-- Downward monotonicity of ordered null `t`-designs in the strength `t`. -/
theorem IsOrderedNullDesign.mono {s t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hst : s ≤ t) (hν : IsOrderedNullDesign t ν) : IsOrderedNullDesign s ν :=
  fun f hf ↦ hν f (MvPolynomial.restrictVarsCard_mono hst hf)

/-- Every ordered null `t`-design is a null `t`-design. -/
theorem IsOrderedNullDesign.isNullDesign {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (h : IsOrderedNullDesign t ν) : IsNullDesign t ν :=
  fun A hA ↦ h (MvPolynomial.squarefreeMonomial R A)
    (by simpa [MvPolynomial.squarefreeMonomial_def] using
      MvPolynomial.prod_X_pow_mem_restrictVarsCard R (fun _ ↦ 1) hA)

/-- A group-algebra element is a null `0`-design iff its augmentation is `0`. -/
@[simp] theorem isNullDesign_zero_iff {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    IsNullDesign 0 ν ↔ MonoidAlgebra.augmentation R (Equiv.Perm σ) ν = 0 := by
  refine ⟨fun h ↦ ?_, fun h A hA ↦ ?_⟩
  · have h0 := h ∅ (Nat.zero_le 0)
    rwa [MvPolynomial.squarefreeMonomial_empty R, MvPolynomial.permAlgebraHom_apply_one,
      MvPolynomial.C_eq_zero] at h0
  · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA), MvPolynomial.squarefreeMonomial_empty R,
      MvPolynomial.permAlgebraHom_apply_one, h, map_zero]

/-- A group-algebra element is an ordered null `0`-design iff its augmentation is `0`. -/
@[simp] theorem isOrderedNullDesign_zero_iff {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    IsOrderedNullDesign 0 ν ↔ MonoidAlgebra.augmentation R (Equiv.Perm σ) ν = 0 := by
  refine ⟨fun h ↦ isNullDesign_zero_iff.mp h.isNullDesign, fun h f hf ↦ ?_⟩
  have hdeg : f.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
    have hsupp : d.support = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (MvPolynomial.mem_restrictVarsCard.mp hf d hd))
    simp [Finsupp.sum, hsupp]
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg, MvPolynomial.permAlgebraHom_apply_C, h,
    zero_mul, map_zero]

/-- Every null `t`-design has augmentation `0`. -/
theorem IsNullDesign.augmentation_eq_zero {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (h : IsNullDesign t ν) : MonoidAlgebra.augmentation R (Equiv.Perm σ) ν = 0 :=
  isNullDesign_zero_iff.mp (h.mono (Nat.zero_le t))

/-- Every ordered null `t`-design has augmentation `0`. -/
theorem IsOrderedNullDesign.augmentation_eq_zero {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (h : IsOrderedNullDesign t ν) : MonoidAlgebra.augmentation R (Equiv.Perm σ) ν = 0 :=
  h.isNullDesign.augmentation_eq_zero

/-- A null `t`-design annihilates every multilinear polynomial `f ∈ restrictDegree σ R 1` of total
degree at most `t`. -/
theorem IsNullDesign.permAlgebraHom_eq_zero {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)}
    {f : MvPolynomial σ R} (hν : IsNullDesign t ν) (hf : f ∈ MvPolynomial.restrictDegree σ R 1)
    (ht : f.totalDegree ≤ t) : MvPolynomial.permAlgebraHom σ R ν f = 0 := by
  refine Submodule.span_induction
    (p := fun g _ ↦ MvPolynomial.permAlgebraHom σ R ν g = 0) ?_ (by simp) ?_ ?_
    (MvPolynomial.mem_span_squarefreeMonomial_of_mem_restrictDegree_one hf ht)
  · rintro _ ⟨A, hA, rfl⟩; exact hν A hA
  · intro g₁ g₂ _ _ ih₁ ih₂; simp [map_add, ih₁, ih₂]
  · intro c g _ ih; simp [map_smul, ih]

/-- `ν` is a null `t`-design iff it kills all `f ∈ restrictDegree σ R 1` of total degree `≤ t`. -/
theorem isNullDesign_iff_forall_mem_restrictDegree_one {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    IsNullDesign t ν ↔ ∀ f ∈ MvPolynomial.restrictDegree σ R 1, f.totalDegree ≤ t →
      MvPolynomial.permAlgebraHom σ R ν f = 0 :=
  ⟨fun hν _ hf ht ↦ hν.permAlgebraHom_eq_zero hf ht,
    fun h A hA ↦ h (MvPolynomial.squarefreeMonomial R A)
      (MvPolynomial.squarefreeMonomial_mem_restrictDegree_one A)
      ((MvPolynomial.totalDegree_squarefreeMonomial_le A).trans hA)⟩

private theorem permAlgebraHom_expand (k : ℕ) (α : MonoidAlgebra R (Equiv.Perm σ))
    (φ : MvPolynomial σ R) :
    MvPolynomial.permAlgebraHom σ R α (MvPolynomial.expand k φ) =
      MvPolynomial.expand k (MvPolynomial.permAlgebraHom σ R α φ) := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α β hα hβ => simp [map_add, hα, hβ]
  | single π c => simp [MvPolynomial.rename_expand]

/-- Ordered null `1`-designs and null `1`-designs coincide over every commutative semiring. -/
theorem isOrderedNullDesign_one_iff_isNullDesign {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    IsOrderedNullDesign 1 ν ↔ IsNullDesign 1 ν := by
  refine ⟨IsOrderedNullDesign.isNullDesign, fun hν f hf ↦ ?_⟩
  rw [f.as_sum, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [MvPolynomial.monomial_coeff_eq_smul, map_smul]
  suffices MvPolynomial.permAlgebraHom σ R ν (MvPolynomial.monomial d 1) = 0 by rw [this, smul_zero]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (MvPolynomial.mem_restrictVarsCard.mp hf d hd) with
    h0 | h1
  · rw [Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0), MvPolynomial.monomial_zero',
      map_one, ← MvPolynomial.squarefreeMonomial_empty R]; exact hν ∅ (Nat.zero_le 1)
  · rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
    have hd_single : d = Finsupp.single a (d a) := by
      ext j; rcases eq_or_ne j a with rfl | hne
      · simp
      · rw [Finsupp.notMem_support_iff.mp (by simp [ha, hne]), Finsupp.single_eq_of_ne hne]
    rw [hd_single, ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.expand_X, permAlgebraHom_expand,
      ← MvPolynomial.squarefreeMonomial_singleton R, hν {a} (by simp), map_zero]

private theorem coeff_permAlgebraHom_monomial_one [DecidableEq σ]
    (ν : MonoidAlgebra R (Equiv.Perm σ)) (d e : σ →₀ ℕ) :
    (MvPolynomial.permAlgebraHom σ R ν (MvPolynomial.monomial d 1)).coeff e =
      ∑ π ∈ ν.coeff.support.filter (fun π : Equiv.Perm σ ↦ d.mapDomain π = e), ν.coeff π := by
  rw [MvPolynomial.permAlgebraHom_eq_sum, Finsupp.sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_filter]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [MvPolynomial.rename_monomial, AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial,
    smul_eq_mul]; split_ifs <;> simp

private theorem mapDomain_finsetSum_single_eq_iff {A : Finset σ} {w : σ → ℕ}
    (hw_pos : ∀ i ∈ A, 0 < w i) (hw_inj : Set.InjOn w A) (π τ : Equiv.Perm σ) :
    (∑ i ∈ A, Finsupp.single i (w i)).mapDomain π =
        (∑ i ∈ A, Finsupp.single i (w i)).mapDomain τ ↔ ∀ i ∈ A, π i = τ i := by
  classical
  set d := ∑ i ∈ A, Finsupp.single i (w i); refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hval := congrArg (fun m : σ →₀ ℕ ↦ m (τ i)) h
    rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]
      at hval
    have hdi : d i = w i :=
      (MvPolynomial.finsetSum_single_apply A w i).trans (ite_eq_left_of_eq_true _ _ (eq_true hi))
    rw [hdi] at hval
    have hmem : π.symm (τ i) ∈ A := by
      by_contra hnot
      have h0 : d (π.symm (τ i)) = 0 := (MvPolynomial.finsetSum_single_apply A w _).trans
        (ite_eq_right_of_eq_false _ _ (eq_false hnot))
      exact (hw_pos i hi).ne' (h0 ▸ hval).symm
    have hdj : d (π.symm (τ i)) = w (π.symm (τ i)) :=
      (MvPolynomial.finsetSum_single_apply A w _).trans (ite_eq_left_of_eq_true _ _ (eq_true hmem))
    simpa using congrArg π (hw_inj hmem hi (hdj ▸ hval)).symm
  · rw [Finsupp.mapDomain, Finsupp.mapDomain]; exact Finsupp.sum_congr fun i hi ↦ by
      rw [h i (MvPolynomial.support_finsetSum_single_subset A w hi)]

private theorem sum_coeff_support_filter_eq_zero_of_prod_X_pow [DecidableEq σ]
    {ν : MonoidAlgebra R (Equiv.Perm σ)} {A : Finset σ} {w : σ → ℕ}
    (hw_pos : ∀ i ∈ A, 0 < w i) (hw_inj : Set.InjOn w A)
    (h0 : MvPolynomial.permAlgebraHom σ R ν
      (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial σ R) ^ w i) = 0) (τ : Equiv.Perm σ) :
    (∑ π ∈ ν.coeff.support.filter (fun π ↦ ∀ i ∈ A, π i = τ i), ν.coeff π) = 0 := by
  rw [MvPolynomial.prod_finset_X_pow_eq_monomial] at h0
  have hc := congrArg
    (fun p : MvPolynomial σ R ↦ p.coeff ((∑ i ∈ A, Finsupp.single i (w i)).mapDomain τ)) h0
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_permAlgebraHom_monomial_one] at hc
  refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).symm.trans hc
  ext π; simp only [Finset.mem_filter, mapDomain_finsetSum_single_eq_iff hw_pos hw_inj]

/-- `ν` is an ordered null `t`-design iff every partial-permutation fiber in `ν.coeff.support` over
subsets `A` with `A.card ≤ t` has coefficient sum `0`. -/
theorem isOrderedNullDesign_iff_sum_coeff_support_filter_eq_zero [DecidableEq σ] {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    IsOrderedNullDesign t ν ↔ ∀ A : Finset σ, A.card ≤ t → ∀ τ : Equiv.Perm σ,
      (∑ π ∈ ν.coeff.support.filter (fun π ↦ ∀ i ∈ A, π i = τ i), ν.coeff π) = 0 := by
  refine ⟨fun hν A hA τ ↦ ?_, fun hfiber f hf ↦ ?_⟩
  · let eA : A ≃ Fin A.card := A.equivFin
    let w : σ → ℕ := fun i ↦ if hi : i ∈ A then (eA ⟨i, hi⟩).val + 1 else 0
    have hw_inj : Set.InjOn w A := fun x hx y hy hxy ↦ by
      have hxA : x ∈ A := hx; have hyA : y ∈ A := hy
      have hx_eq : w x = (eA ⟨x, hxA⟩).val + 1 := dite_eq_left_of_eq_true (eq_true hxA)
      have hy_eq : w y = (eA ⟨y, hyA⟩).val + 1 := dite_eq_left_of_eq_true (eq_true hyA)
      rw [hx_eq, hy_eq] at hxy
      exact congrArg Subtype.val (eA.injective (Fin.ext (Nat.succ.inj hxy)))
    exact sum_coeff_support_filter_eq_zero_of_prod_X_pow (fun i hi ↦ by simp [w, hi]) hw_inj
      (hν _ (MvPolynomial.prod_X_pow_mem_restrictVarsCard R w hA)) τ
  · rw [f.as_sum, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [MvPolynomial.monomial_coeff_eq_smul, map_smul]
    suffices MvPolynomial.permAlgebraHom σ R ν (MvPolynomial.monomial d 1) = 0 by
      rw [this, smul_zero]
    refine MvPolynomial.ext _ _ fun e ↦ ?_
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_permAlgebraHom_monomial_one]
    set S := ν.coeff.support.filter (fun π : Equiv.Perm σ ↦ d.mapDomain π = e)
    let g : Equiv.Perm σ → (d.support → σ) := fun π x ↦ π x.1
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := S.image g)
      (fun π hπ ↦ Finset.mem_image_of_mem g hπ)]
    refine Finset.sum_eq_zero fun r hr ↦ ?_; rcases Finset.mem_image.mp hr with ⟨τ, hτS, rfl⟩
    have hτe : d.mapDomain τ = e := (Finset.mem_filter.mp hτS).2
    have hfilt : S.filter (fun π ↦ g π = g τ) =
        ν.coeff.support.filter (fun π ↦ ∀ i ∈ d.support, π i = τ i) := by
      ext π; simp only [S, Finset.mem_filter, g, funext_iff, Subtype.forall]
      refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
      rw [← hτe, Finsupp.mapDomain, Finsupp.mapDomain]
      exact Finsupp.sum_congr fun i hi ↦ by rw [h.2 i hi]
    rw [hfilt]; exact hfiber d.support (MvPolynomial.mem_restrictVarsCard.mp hf d hd) τ

/-- On finite `σ`, `ν` is an ordered null `t`-design iff every partial-permutation fiber sum over
`A.card ≤ t` vanishes. -/
theorem isOrderedNullDesign_iff_sum_coeff_filter_eq_zero [Fintype σ] [DecidableEq σ] {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    IsOrderedNullDesign t ν ↔ ∀ A : Finset σ, A.card ≤ t → ∀ τ : Equiv.Perm σ,
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm σ ↦ ∀ i ∈ A, π i = τ i), ν.coeff π) = 0 := by
  rw [isOrderedNullDesign_iff_sum_coeff_support_filter_eq_zero]
  have hsum (A : Finset σ) (τ : Equiv.Perm σ) :
      (∑ π ∈ ν.coeff.support.filter (fun π ↦ ∀ i ∈ A, π i = τ i), ν.coeff π) =
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm σ ↦ ∀ i ∈ A, π i = τ i), ν.coeff π := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finsupp.sum_fintype ν.coeff (fun π c ↦ if ∀ i ∈ A, π i = τ i then c else 0)
        (fun _ ↦ by simp), Finsupp.sum]
  have hdec (A : Finset σ) (τ : Equiv.Perm σ)
      (i₁ i₂ : DecidablePred fun π : Equiv.Perm σ ↦ ∀ i ∈ A, π i = τ i) :
      @Finset.filter _ _ i₁ ν.coeff.support = @Finset.filter _ _ i₂ ν.coeff.support :=
    Subsingleton.elim i₁ i₂ ▸ rfl
  refine ⟨fun h A hA τ ↦ (hsum A τ).symm.trans
      ((congrArg (∑ π ∈ ·, ν.coeff π) (hdec A τ _ _)).trans (h A hA τ)),
    fun h A hA τ ↦
      (congrArg (∑ π ∈ ·, ν.coeff π) (hdec A τ _ _)).trans ((hsum A τ).trans (h A hA τ))⟩

/-- For injective positive `w : σ → ℕ`, `ν` is an ordered null `t`-design iff `ν` kills
`∏ i ∈ A, X i ^ w i` whenever `A.card ≤ t`. -/
theorem isOrderedNullDesign_iff_forall_prod_X_pow {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)}
    {w : σ → ℕ} (hw_pos : ∀ i, 0 < w i) (hw_inj : Function.Injective w) :
    IsOrderedNullDesign t ν ↔ ∀ A : Finset σ, A.card ≤ t →
      MvPolynomial.permAlgebraHom σ R ν (∏ i ∈ A, MvPolynomial.X i ^ w i) = 0 := by
  classical
  refine ⟨fun hν A hA ↦ hν _ (MvPolynomial.prod_X_pow_mem_restrictVarsCard R w hA), fun h ↦ ?_⟩
  rw [isOrderedNullDesign_iff_sum_coeff_support_filter_eq_zero]
  exact fun A hA τ ↦ sum_coeff_support_filter_eq_zero_of_prod_X_pow (fun i _ ↦ hw_pos i)
    hw_inj.injOn (h A hA) τ

/-- On `Fin n`, `ν` is an ordered null `t`-design iff `ν` kills `orderedDesignMonomial R A` for all
`A.card ≤ t`. -/
theorem isOrderedNullDesign_iff_forall_orderedDesignMonomial {n t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm (Fin n))} :
    IsOrderedNullDesign t ν ↔ ∀ A : Finset (Fin n), A.card ≤ t →
      MvPolynomial.permAlgebraHom (Fin n) R ν (MvPolynomial.orderedDesignMonomial R A) = 0 :=
  isOrderedNullDesign_iff_forall_prod_X_pow (fun i ↦ Nat.succ_pos i.val)
    (fun _ _ h ↦ Fin.ext (Nat.succ.inj h))
end DesignBasicSemiring

section DesignBasicRing
variable {σ R : Type*} [CommRing R]
/-- Negation preserves null `t`-designs. -/
theorem IsNullDesign.neg {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)} (hν : IsNullDesign t ν) :
    IsNullDesign t (-ν) := fun A hA ↦ by simp [map_neg, hν A hA]

/-- Differences of null `t`-designs are null `t`-designs. -/
theorem IsNullDesign.sub {t : ℕ} {μ ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hμ : IsNullDesign t μ) (hν : IsNullDesign t ν) : IsNullDesign t (μ - ν) :=
  fun A hA ↦ by simp [map_sub, hμ A hA, hν A hA]

/-- Negation preserves ordered null `t`-designs. -/
theorem IsOrderedNullDesign.neg {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hν : IsOrderedNullDesign t ν) : IsOrderedNullDesign t (-ν) :=
  fun f hf ↦ by simp [map_neg, hν f hf]

/-- Differences of ordered null `t`-designs are ordered null `t`-designs. -/
theorem IsOrderedNullDesign.sub {t : ℕ} {μ ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hμ : IsOrderedNullDesign t μ) (hν : IsOrderedNullDesign t ν) :
    IsOrderedNullDesign t (μ - ν) := fun f hf ↦ by simp [map_sub, hμ f hf, hν f hf]

/-- Odd-part action of a null `t`-design negates its even-part action on multilinear polynomials of
total degree `≤ t`. -/
theorem IsNullDesign.permAlgebraHom_oddPart_eq_neg_evenPart [Fintype σ] [DecidableEq σ] {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} {f : MvPolynomial σ R}
    (hν : IsNullDesign t ν) (hf : f ∈ MvPolynomial.restrictDegree σ R 1)
    (ht : f.totalDegree ≤ t) :
    MvPolynomial.permAlgebraHom σ R (oddPart ν) f =
      -MvPolynomial.permAlgebraHom σ R (evenPart ν) f := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← LinearMap.add_apply, ← map_add, evenPart_add_oddPart]
  exact hν.permAlgebraHom_eq_zero hf ht

/-- Odd-part action of an ordered null `t`-design negates its even-part action on
`restrictVarsCard σ R t`. -/
theorem IsOrderedNullDesign.permAlgebraHom_oddPart_eq_neg_evenPart [Fintype σ] [DecidableEq σ]
    {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)} {f : MvPolynomial σ R}
    (hν : IsOrderedNullDesign t ν) (hf : f ∈ MvPolynomial.restrictVarsCard σ R t) :
    MvPolynomial.permAlgebraHom σ R (oddPart ν) f =
      -MvPolynomial.permAlgebraHom σ R (evenPart ν) f := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← LinearMap.add_apply, ← map_add, evenPart_add_oddPart]
  exact hν f hf
end DesignBasicRing

/-! ### Support Localization and Persistence Under Injective Pushforwards -/

section SupportLocalization
private theorem inter_union_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B) ∪ (A \ B) = A := by ext x; grind
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
/-- A null `t`-design `ν` annihilates `squarefreeMonomial R A` whenever `A` meets
`permPointSupport ν` in at most `t` points. -/
theorem IsNullDesign.permAlgebraHom_squarefreeMonomial_eq_zero_of_card_inter_le {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} (hν : IsNullDesign t ν) {A : Finset σ}
    (hA : (A ∩ permPointSupport ν).card ≤ t) :
    MvPolynomial.permAlgebraHom σ R ν (MvPolynomial.squarefreeMonomial R A) = 0 := by
  have hvars : Disjoint (MvPolynomial.squarefreeMonomial R (A \ permPointSupport ν)).vars
      (permPointSupport ν) :=
    Finset.sdiff_disjoint.mono_left (MvPolynomial.vars_squarefreeMonomial_subset _)
  rw [← inter_union_sdiff_eq A (permPointSupport ν),
    MvPolynomial.squarefreeMonomial_union R
      (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right),
    MvPolynomial.permAlgebraHom_mul_of_disjoint_vars hvars,
    hν (A ∩ permPointSupport ν) hA, zero_mul]

/-- An ordered null `t`-design `ν` annihilates `∏ i ∈ A, X i ^ w i` whenever `A` meets
`permPointSupport ν` in at most `t` points. -/
theorem IsOrderedNullDesign.permAlgebraHom_prod_X_pow_eq_zero_of_card_inter_le {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} (hν : IsOrderedNullDesign t ν) (w : σ → ℕ)
    {A : Finset σ} (hA : (A ∩ permPointSupport ν).card ≤ t) :
    MvPolynomial.permAlgebraHom σ R ν (∏ i ∈ A, MvPolynomial.X i ^ w i) = 0 := by
  have hvars :
      Disjoint (∏ i ∈ A \ permPointSupport ν, (MvPolynomial.X i : MvPolynomial σ R) ^ w i).vars
        (permPointSupport ν) :=
    Finset.sdiff_disjoint.mono_left (MvPolynomial.vars_prod_X_pow_subset R _ w)
  rw [← inter_union_sdiff_eq A (permPointSupport ν),
    Finset.prod_union (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right),
    MvPolynomial.permAlgebraHom_mul_of_disjoint_vars hvars,
    hν _ (MvPolynomial.prod_X_pow_mem_restrictVarsCard R w hA), zero_mul]

/-- An ordered null `t`-design `ν` annihilates any `f` whose nonzero monomials each meet
`permPointSupport ν` in at most `t` variables. -/
theorem IsOrderedNullDesign.permAlgebraHom_eq_zero_of_card_support_inter_le {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} (hν : IsOrderedNullDesign t ν) {f : MvPolynomial σ R}
    (hf : ∀ d ∈ f.support, (d.support ∩ permPointSupport ν).card ≤ t) :
    MvPolynomial.permAlgebraHom σ R ν f = 0 := by
  rw [f.as_sum, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [MvPolynomial.monomial_coeff_eq_smul, map_smul, ← MvPolynomial.prod_X_pow_eq_monomial,
    hν.permAlgebraHom_prod_X_pow_eq_zero_of_card_inter_le d (hf d hd), smul_zero]

/-- An ordered null `t`-design `ν` annihilates any `f` whose variable set meets
`permPointSupport ν` in at most `t` points. -/
theorem IsOrderedNullDesign.permAlgebraHom_eq_zero_of_card_vars_inter_le {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} (hν : IsOrderedNullDesign t ν) {f : MvPolynomial σ R}
    (hf : (f.vars ∩ permPointSupport ν).card ≤ t) :
    MvPolynomial.permAlgebraHom σ R ν f = 0 :=
  hν.permAlgebraHom_eq_zero_of_card_support_inter_le fun _ hd ↦
    (Finset.card_le_card (Finset.inter_subset_inter_right
      (MvPolynomial.support_subset_vars_of_mem_support hd))).trans hf
end SupportLocalization

section Pushforward
variable {σ τ R : Type*} [CommSemiring R]
private theorem permAlgebraHom_mapDomain_viaEmbeddingHom_mul_sdiff (e : σ ↪ τ)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) (p : MvPolynomial τ R) (C : Finset τ)
    (hC : ∀ y ∈ C, y ∉ Set.range e) (w : τ → ℕ) :
    MvPolynomial.permAlgebraHom τ R (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν)
        (p * ∏ y ∈ C, MvPolynomial.X y ^ w y) =
      MvPolynomial.permAlgebraHom τ R (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν) p *
        ∏ y ∈ C, MvPolynomial.X y ^ w y := by
  induction ν using MonoidAlgebra.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    rw [map_add, map_add, LinearMap.add_apply, hμ, hν, LinearMap.add_apply, add_mul]
  | single π c =>
    rw [mapDomainRingHom_apply, mapDomain_single, MvPolynomial.permAlgebraHom_single,
      MvPolynomial.permAlgebraHom_single, map_mul, smul_mul_assoc]
    congr 2; rw [map_prod]; refine Finset.prod_congr rfl fun y hy ↦ ?_
    rw [map_pow, MvPolynomial.rename_X, Equiv.Perm.viaEmbeddingHom_apply,
      Equiv.Perm.viaEmbedding_apply_of_notMem π e y (hC y hy)]

private theorem permAlgebraHom_mapDomain_viaEmbeddingHom_prod_X_pow (e : σ ↪ τ)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) (B : Finset τ) (w : τ → ℕ)
    (hkill : MvPolynomial.permAlgebraHom σ R ν
      (∏ x ∈ B.preimage e e.injective.injOn, MvPolynomial.X x ^ w (e x)) = 0) :
    MvPolynomial.permAlgebraHom τ R (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν)
      (∏ y ∈ B, MvPolynomial.X y ^ w y) = 0 := by
  classical
  set A : Finset σ := B.preimage e e.injective.injOn
  have hsub : A.map e ⊆ B := fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact Finset.mem_preimage.mp hx
  have hC : ∀ y ∈ B \ A.map e, y ∉ Set.range e := by
    rintro y hy ⟨x, rfl⟩
    exact (Finset.mem_sdiff.mp hy).2
      (Finset.mem_map_of_mem e (Finset.mem_preimage.mpr (Finset.mem_sdiff.mp hy).1))
  have hprod_map : (∏ y ∈ A.map e, (MvPolynomial.X y : MvPolynomial τ R) ^ w y) =
      MvPolynomial.rename e (∏ x ∈ A, (MvPolynomial.X x : MvPolynomial σ R) ^ w (e x)) := by
    simp [Finset.prod_map, map_prod]
  rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff,
    permAlgebraHom_mapDomain_viaEmbeddingHom_mul_sdiff e ν _ (B \ A.map e) hC w, hprod_map,
    MvPolynomial.permAlgebraHom_mapDomain_viaEmbeddingHom_rename, hkill, map_zero, zero_mul]

private theorem card_preimage_embedding_le (e : σ ↪ τ) (B : Finset τ) :
    (B.preimage e e.injective.injOn).card ≤ B.card := by
  rw [← Finset.card_map e]; refine Finset.card_le_card fun y hy ↦ ?_
  rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact Finset.mem_preimage.mp hx

/-- Pushing a null `t`-design forward along `Equiv.Perm.viaEmbeddingHom e` yields a null
`t`-design. -/
theorem IsNullDesign.mapDomain_viaEmbeddingHom (e : σ ↪ τ) {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} (hν : IsNullDesign t ν) :
    IsNullDesign t (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν) := fun B hB ↦ by
  simpa [MvPolynomial.squarefreeMonomial_def] using
    permAlgebraHom_mapDomain_viaEmbeddingHom_prod_X_pow e ν B (fun _ ↦ 1)
      (by simpa [MvPolynomial.squarefreeMonomial_def] using
        hν _ ((card_preimage_embedding_le e B).trans hB))

/-- Pushing `ν` forward along `Equiv.Perm.viaEmbeddingHom e` yields a null `t`-design iff `ν` is a
null `t`-design. -/
theorem isNullDesign_mapDomain_viaEmbeddingHom_iff (e : σ ↪ τ) {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    IsNullDesign t (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν) ↔ IsNullDesign t ν := by
  refine ⟨fun h A hA ↦ MvPolynomial.rename_injective _ e.injective ?_,
    IsNullDesign.mapDomain_viaEmbeddingHom e⟩
  rw [map_zero, ← MvPolynomial.permAlgebraHom_mapDomain_viaEmbeddingHom_rename,
    MvPolynomial.rename_squarefreeMonomial]; exact h (A.map e) (by simpa using hA)

/-- When `Fintype.card σ ≤ t`, pushing a null `t`-design `ν` on `σ` forward along `e : σ ↪ τ`
produces a null `s`-design on `τ` for every strength `s : ℕ`. -/
theorem IsNullDesign.mapDomain_viaEmbeddingHom_of_card_le [Fintype σ] (e : σ ↪ τ) {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} (ht : Fintype.card σ ≤ t) (hν : IsNullDesign t ν)
    (s : ℕ) : IsNullDesign s (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν) := fun B _ ↦ by
  simpa [MvPolynomial.squarefreeMonomial_def] using
    permAlgebraHom_mapDomain_viaEmbeddingHom_prod_X_pow e ν B (fun _ ↦ 1)
      (by simpa [MvPolynomial.squarefreeMonomial_def] using
        hν _ ((Finset.card_le_univ _).trans ht))

/-- Pushing an ordered null `t`-design forward along `Equiv.Perm.viaEmbeddingHom e` yields an
ordered null `t`-design. -/
theorem IsOrderedNullDesign.mapDomain_viaEmbeddingHom (e : σ ↪ τ) {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} (hν : IsOrderedNullDesign t ν) :
    IsOrderedNullDesign t (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν) := fun f hf ↦ by
  rw [f.as_sum, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [MvPolynomial.monomial_coeff_eq_smul, map_smul, ← MvPolynomial.prod_X_pow_eq_monomial]
  have hcard := (card_preimage_embedding_le e d.support).trans
    (MvPolynomial.mem_restrictVarsCard.mp hf d hd)
  rw [permAlgebraHom_mapDomain_viaEmbeddingHom_prod_X_pow e ν d.support d
    (hν _ (MvPolynomial.prod_X_pow_mem_restrictVarsCard R (fun x ↦ d (e x)) hcard)), smul_zero]

/-- Pushing `ν` forward along `Equiv.Perm.viaEmbeddingHom e` yields an ordered null `t`-design iff
`ν` is an ordered null `t`-design. -/
theorem isOrderedNullDesign_mapDomain_viaEmbeddingHom_iff (e : σ ↪ τ) {t : ℕ}
    {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    IsOrderedNullDesign t (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν) ↔
      IsOrderedNullDesign t ν := by
  refine ⟨fun h f hf ↦ MvPolynomial.rename_injective _ e.injective ?_,
    IsOrderedNullDesign.mapDomain_viaEmbeddingHom e⟩
  rw [map_zero, ← MvPolynomial.permAlgebraHom_mapDomain_viaEmbeddingHom_rename]
  exact h (MvPolynomial.rename e f) (MvPolynomial.rename_mem_restrictVarsCard e hf)
end Pushforward

/-! ### Subset Antisymmetrizers as Universal Null `t`-Designs -/

section Antisymmetrizer
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
private theorem swap_fixing_compl_and_map {X A : Finset σ} {a b : σ} (haX : a ∈ X) (hbX : b ∈ X)
    (hab : a ≠ b) (hiff : a ∈ A ↔ b ∈ A) :
    (∀ k ∉ X, Equiv.swap a b k = k) ∧ Equiv.swap a b * Equiv.swap a b = 1 ∧
      Equiv.Perm.sign (Equiv.swap a b) = -1 ∧ A.map (Equiv.swap a b).toEmbedding = A := by
  refine ⟨fun k hk ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ haX)) (fun h ↦ hk (h ▸ hbX)),
    Equiv.swap_mul_self a b, Equiv.Perm.sign_swap hab, ?_⟩
  ext x; simp only [Finset.mem_map_equiv]; rw [Equiv.symm_swap]
  rcases eq_or_ne x a with rfl | hxa
  · simpa using hiff.symm
  · rcases eq_or_ne x b with rfl | hxb
    · simpa using hiff
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem exists_swap_fixing_squarefreeMonomial_of_three_le_card {X : Finset σ}
    (hX : 3 ≤ X.card) (A : Finset σ) :
    ∃ τ₀ : Equiv.Perm σ, (∀ k ∉ X, τ₀ k = k) ∧ τ₀ * τ₀ = 1 ∧ Equiv.Perm.sign τ₀ = -1 ∧
      A.map τ₀.toEmbedding = A := by
  have hpart : X.card = (X ∩ A).card + (X \ A).card := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right), inter_union_sdiff_eq]
  rcases (by omega : 1 < (X ∩ A).card ∨ 1 < (X \ A).card) with h1 | h2
  · rcases Finset.one_lt_card_iff.mp h1 with ⟨a, b, ha, hb, hab⟩
    rcases Finset.mem_inter.mp ha with ⟨haX, haA⟩; rcases Finset.mem_inter.mp hb with ⟨hbX, hbA⟩
    exact ⟨Equiv.swap a b, swap_fixing_compl_and_map haX hbX hab (by simp [haA, hbA])⟩
  · rcases Finset.one_lt_card_iff.mp h2 with ⟨a, b, ha, hb, hab⟩
    rcases Finset.mem_sdiff.mp ha with ⟨haX, haA⟩; rcases Finset.mem_sdiff.mp hb with ⟨hbX, hbA⟩
    exact ⟨Equiv.swap a b, swap_fixing_compl_and_map haX hbX hab (by simp [haA, hbA])⟩

/-- Whenever `3 ≤ X.card`, `TauCeti.antisymmetrizerOn R X` annihilates every squarefree monomial
`MvPolynomial.squarefreeMonomial R A` over any commutative ring `R`. -/
theorem permAlgebraHom_antisymmetrizerOn_squarefreeMonomial_eq_zero {X : Finset σ}
    (hX : 3 ≤ X.card) (A : Finset σ) :
    MvPolynomial.permAlgebraHom σ R (TauCeti.antisymmetrizerOn R X)
      (MvPolynomial.squarefreeMonomial R A) = 0 := by
  rcases exists_swap_fixing_squarefreeMonomial_of_three_le_card hX A with
    ⟨τ₀, hτX, hτ_sq, hτ_sign, hτ_map⟩
  rw [MvPolynomial.permAlgebraHom_def, TauCeti.asAlgebraHom_antisymmetrizerOn_apply]
  refine Finset.sum_involution (fun π _ ↦ π * τ₀) ?_ ?_ ?_ ?_
  · intro π _
    have hfix : MvPolynomial.permRepresentation σ R τ₀ (MvPolynomial.squarefreeMonomial R A) =
        MvPolynomial.squarefreeMonomial R A := by
      rw [MvPolynomial.permRepresentation_apply, MvPolynomial.rename_equiv_squarefreeMonomial,
        hτ_map]
    have hact : MvPolynomial.permRepresentation σ R (π * τ₀)
        (MvPolynomial.squarefreeMonomial R A) =
        MvPolynomial.permRepresentation σ R π (MvPolynomial.squarefreeMonomial R A) := by
      rw [map_mul, mul_apply_eq_comp, hfix]
    have hsign : ((Equiv.Perm.sign (π * τ₀) : ℤ) : R) = -((Equiv.Perm.sign π : ℤ) : R) := by
      rw [map_mul, hτ_sign, mul_neg_one, Units.val_neg, Int.cast_neg]
    rw [hact, hsign, neg_smul, add_neg_cancel]
  · intro π _ _ hmul
    have h1 : τ₀ = 1 := mul_left_cancel (hmul.trans (mul_one π).symm)
    rw [h1, map_one] at hτ_sign; exact absurd hτ_sign (by decide)
  · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact fun k hk ↦ by rw [Equiv.Perm.mul_apply, hτX k hk, hπ k hk]
  · exact fun π _ ↦ by rw [mul_assoc, hτ_sq, mul_one]

/-- Whenever `3 ≤ X.card`, `TauCeti.antisymmetrizerOn R X` is a null `t`-design for every `t : ℕ`
over any commutative ring `R`. -/
theorem isNullDesign_antisymmetrizerOn {X : Finset σ} (hX : 3 ≤ X.card) (t : ℕ) :
    IsNullDesign t (TauCeti.antisymmetrizerOn R X) :=
  fun A _ ↦ permAlgebraHom_antisymmetrizerOn_squarefreeMonomial_eq_zero hX A

/-- Whenever `3 ≤ X.card`, `TauCeti.antisymmetrizerOn R X` is an ordered null `1`-design. -/
theorem isOrderedNullDesign_one_antisymmetrizerOn {X : Finset σ} (hX : 3 ≤ X.card) :
    IsOrderedNullDesign 1 (TauCeti.antisymmetrizerOn R X) :=
  isOrderedNullDesign_one_iff_isNullDesign.mpr (isNullDesign_antisymmetrizerOn hX 1)

/-- The even part of `TauCeti.antisymmetrizerOn R X` is the sum of all even permutations fixing
`Xᶜ` pointwise. -/
theorem evenPart_antisymmetrizerOn_eq_sum (X : Finset σ) :
    evenPart (TauCeti.antisymmetrizerOn R X) =
      ∑ π ∈ Finset.univ.filter
        (fun π : Equiv.Perm σ ↦ (∀ k ∉ X, π k = k) ∧ Equiv.Perm.sign π = 1),
        single π (1 : R) := by
  ext π; rw [coeff_evenPart, TauCeti.antisymmetrizerOn_coeff, coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hs : Equiv.Perm.sign π = 1 <;> by_cases hX : ∀ k ∉ X, π k = k <;> simp [hs, hX]

private theorem card_perm_fixing_compl_eq_factorial (X : Finset σ) :
    (Finset.univ.filter (fun π : Equiv.Perm σ ↦ ∀ k ∉ X, π k = k)).card = X.card.factorial := by
  have hbij : (Finset.univ : Finset (Equiv.Perm X)).card =
      (Finset.univ.filter (fun π : Equiv.Perm σ ↦ ∀ k ∉ X, π k = k)).card := by
    refine Finset.card_bij (fun π₀ _ ↦ Equiv.Perm.ofSubtype π₀) ?_
      (fun _ _ _ _ h ↦ Equiv.Perm.ofSubtype_injective h) ?_
    · intro π₀ _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun k hk ↦ Equiv.Perm.ofSubtype_apply_of_not_mem π₀ hk
    · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      have hmem : ∀ x, π x ∈ X ↔ x ∈ X := fun x ↦
        ⟨fun hπx ↦ by_contra fun hx ↦ hx ((hπ x hx) ▸ hπx),
          fun hx ↦ by_contra fun hπx ↦ hπx ((π.injective (hπ (π x) hπx)).symm ▸ hx)⟩
      exact ⟨π.subtypePerm hmem, Finset.mem_univ _,
        Equiv.Perm.ofSubtype_subtypePerm _ fun k hk ↦ by_contra fun hkX ↦ hk (hπ k hkX)⟩
  rw [← hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_coe]

/-- Whenever `2 ≤ X.card`, the even part of `TauCeti.antisymmetrizerOn R X` has augmentation
`(X.card.factorial / 2 : ℕ)` in `R`. -/
theorem augmentation_evenPart_antisymmetrizerOn {X : Finset σ} (hX : 2 ≤ X.card) :
    MonoidAlgebra.augmentation R (Equiv.Perm σ)
        (evenPart (TauCeti.antisymmetrizerOn R X)) = ((X.card.factorial / 2 : ℕ) : R) := by
  rw [evenPart_antisymmetrizerOn_eq_sum, map_sum]
  simp only [MonoidAlgebra.augmentation_single, Finset.sum_const, nsmul_one]; congr 1
  let S := Finset.univ.filter (fun π : Equiv.Perm σ ↦ ∀ k ∉ X, π k = k)
  set Seven := Finset.univ.filter
    (fun π : Equiv.Perm σ ↦ (∀ k ∉ X, π k = k) ∧ Equiv.Perm.sign π = 1)
  let Sodd := Finset.univ.filter
    (fun π : Equiv.Perm σ ↦ (∀ k ∉ X, π k = k) ∧ Equiv.Perm.sign π = -1)
  rcases Finset.one_lt_card_iff.mp (by omega : 1 < X.card) with ⟨a, b, ha, hb, hab⟩
  let τ₀ : Equiv.Perm σ := Equiv.swap a b
  have hτX : ∀ k ∉ X, τ₀ k = k := fun k hk ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ ha)) (fun h ↦ hk (h ▸ hb))
  have hτ_sign : Equiv.Perm.sign τ₀ = -1 := Equiv.Perm.sign_swap hab
  have hcard_eq : Seven.card = Sodd.card := by
    refine Finset.card_bij (fun π _ ↦ π * τ₀) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro π hπ; simp only [Seven, Sodd, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact ⟨fun k hk ↦ by rw [Equiv.Perm.mul_apply, hτX k hk, hπ.1 k hk],
        by rw [map_mul, hπ.2, hτ_sign, one_mul]⟩
    · intro π hπ; simp only [Seven, Sodd, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨π * τ₀, ⟨fun k hk ↦ by rw [Equiv.Perm.mul_apply, hτX k hk, hπ.1 k hk], ?_⟩,
        by rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
      rw [map_mul, hπ.2, hτ_sign]; decide
  have hdisj : Disjoint Seven Sodd := Finset.disjoint_left.mpr fun π h1 h2 ↦ by
    simp only [Seven, Sodd, Finset.mem_filter] at h1 h2
    exact absurd (h1.2.2.symm.trans h2.2.2) (by decide)
  have hunion : Seven ∪ Sodd = S := by
    ext π; simp only [Seven, Sodd, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
  have htot : X.card.factorial = 2 * Seven.card := by
    rw [← card_perm_fixing_compl_eq_factorial X, show _ = S.card from rfl, ← hunion,
      Finset.card_union_of_disjoint hdisj, ← hcard_eq, two_mul]
  rw [htot, Nat.mul_div_right _ zero_lt_two]

/-- When `X.card = 3`, the even part of `TauCeti.antisymmetrizerOn R X` has augmentation `3`. -/
theorem augmentation_evenPart_antisymmetrizerOn_three {X : Finset σ} (hX : X.card = 3) :
    MonoidAlgebra.augmentation R (Equiv.Perm σ)
        (evenPart (TauCeti.antisymmetrizerOn R X)) = 3 := by
  rw [augmentation_evenPart_antisymmetrizerOn (by omega), hX]
  have h3 : Nat.factorial 3 / 2 = 3 := by decide
  rw [h3, Nat.cast_ofNat]
end Antisymmetrizer

/-! ### Graver–Jurkat Disjoint-Support Product and Transposition Pods -/

section DisjointProduct
private theorem card_inter_le_or_le_of_disjoint {σ : Type*} [DecidableEq σ] {s t : ℕ}
    {S₁ S₂ A : Finset σ} (hdisj : Disjoint S₁ S₂) (hA : A.card ≤ s + t + 1) :
    (A ∩ S₂).card ≤ t ∨ (A ∩ S₁).card ≤ s := by
  have hsum : (A ∩ S₁).card + (A ∩ S₂).card ≤ s + t + 1 := by
    rw [← Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
    exact (Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans hA
  omega
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
/-- Graver–Jurkat disjoint-support product for null designs: disjoint null `s`- and `t`-designs
multiply to a null `(s + t + 1)`-design. -/
theorem IsNullDesign.mul_of_disjoint {s t : ℕ} {μ ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hμ : IsNullDesign s μ) (hν : IsNullDesign t ν)
    (hdisj : Disjoint (permPointSupport μ) (permPointSupport ν)) :
    IsNullDesign (s + t + 1) (μ * ν) := fun A hA ↦ by
  rcases card_inter_le_or_le_of_disjoint hdisj hA with h₂ | h₁
  · rw [map_mul, mul_apply_eq_comp,
      hν.permAlgebraHom_squarefreeMonomial_eq_zero_of_card_inter_le h₂, map_zero]
  · rw [mul_comm_of_disjoint_permPointSupport hdisj, map_mul, mul_apply_eq_comp,
      hμ.permAlgebraHom_squarefreeMonomial_eq_zero_of_card_inter_le h₁, map_zero]

/-- Graver–Jurkat disjoint-support product for ordered null designs: disjoint ordered null `s`- and
`t`-designs multiply to an ordered null `(s + t + 1)`-design. -/
theorem IsOrderedNullDesign.mul_of_disjoint {s t : ℕ} {μ ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hμ : IsOrderedNullDesign s μ) (hν : IsOrderedNullDesign t ν)
    (hdisj : Disjoint (permPointSupport μ) (permPointSupport ν)) :
    IsOrderedNullDesign (s + t + 1) (μ * ν) := fun f hf ↦ by
  rw [f.as_sum, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [MvPolynomial.monomial_coeff_eq_smul, map_smul, ← MvPolynomial.prod_X_pow_eq_monomial]
  rcases card_inter_le_or_le_of_disjoint hdisj (MvPolynomial.mem_restrictVarsCard.mp hf d hd) with
    h₂ | h₁
  · rw [map_mul, mul_apply_eq_comp,
      hν.permAlgebraHom_prod_X_pow_eq_zero_of_card_inter_le d h₂, map_zero, smul_zero]
  · rw [mul_comm_of_disjoint_permPointSupport hdisj, map_mul, mul_apply_eq_comp,
      hμ.permAlgebraHom_prod_X_pow_eq_zero_of_card_inter_le d h₁, map_zero, smul_zero]
end DisjointProduct

section TranspositionDifferenceAndPods
/-- `1 - single (Equiv.swap a b) 1` is an ordered null `0`-design. -/
theorem isOrderedNullDesign_zero_one_sub_swap {σ R : Type*} [DecidableEq σ] [CommRing R]
    (a b : σ) : IsOrderedNullDesign 0 (1 - single (Equiv.swap a b) (1 : R)) := by
  rw [isOrderedNullDesign_zero_iff, map_sub, map_one, MonoidAlgebra.augmentation_single,
    sub_self]

/-- `1 - single (Equiv.swap a b) 1` is a null `0`-design. -/
theorem isNullDesign_zero_one_sub_swap {σ R : Type*} [DecidableEq σ] [CommRing R] (a b : σ) :
    IsNullDesign 0 (1 - single (Equiv.swap a b) (1 : R)) :=
  (isOrderedNullDesign_zero_one_sub_swap a b).isNullDesign

/-- The point support of `1 - single (Equiv.swap a b) 1` is contained in `{a, b}`. -/
theorem permPointSupport_one_sub_swap_subset {σ R : Type*} [Fintype σ] [DecidableEq σ] [Ring R]
    (a b : σ) : permPointSupport (1 - single (Equiv.swap a b) (1 : R)) ⊆ {a, b} := by
  refine (permPointSupport_sub_subset 1 (single (Equiv.swap a b) (1 : R))).trans ?_
  rw [permPointSupport_one, Finset.empty_union]
  refine (permPointSupport_single_subset _ _).trans fun x hx ↦ ?_
  rw [Equiv.Perm.mem_support] at hx
  by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

/-- Right-multiplying a null `1`-design `ν` by a disjoint transposition factor
`1 - single (Equiv.swap a b) 1` upgrades `ν` to an ordered null `2`-design. -/
theorem IsNullDesign.isOrderedNullDesign_two_mul_one_sub_swap {σ R : Type*} [Fintype σ]
    [DecidableEq σ] [CommRing R] {ν : MonoidAlgebra R (Equiv.Perm σ)} {a b : σ}
    (hν : IsNullDesign 1 ν) (ha : a ∉ permPointSupport ν) (hb : b ∉ permPointSupport ν) :
    IsOrderedNullDesign 2 (ν * (1 - single (Equiv.swap a b) 1)) := by
  have hdisj : Disjoint (permPointSupport ν)
      (permPointSupport (1 - single (Equiv.swap a b) (1 : R))) :=
    (Finset.disjoint_right.mpr fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact ha
      · rw [Finset.mem_singleton.mp hxb]; exact hb).mono_right
      (permPointSupport_one_sub_swap_subset a b)
  exact (isOrderedNullDesign_one_iff_isNullDesign.mpr hν).mul_of_disjoint
    (isOrderedNullDesign_zero_one_sub_swap a b) hdisj

/-- Right-multiplying any null `t`-design `ν` by `1 - single (Equiv.swap a b) 1` (`a ≠ b`) doubles
the augmentation of `evenPart ν`. -/
theorem IsNullDesign.augmentation_evenPart_mul_one_sub_swap {σ R : Type*} [Fintype σ]
    [DecidableEq σ] [CommRing R] {t : ℕ} {ν : MonoidAlgebra R (Equiv.Perm σ)} {a b : σ}
    (hν : IsNullDesign t ν) (hab : a ≠ b) :
    MonoidAlgebra.augmentation R (Equiv.Perm σ)
        (evenPart (ν * (1 - single (Equiv.swap a b) 1))) =
      2 * MonoidAlgebra.augmentation R (Equiv.Perm σ) (evenPart ν) :=
  augmentation_evenPart_mul_one_sub_swap_of_augmentation_eq_zero hν.augmentation_eq_zero hab

/-- The `m`-factor Graver–Jurkat transposition pod on `Fin n` (`2 * m ≤ n`), defined as the ordered
product of `1 - single (Equiv.swap ⟨2 * k, _⟩ ⟨2 * k + 1, _⟩) 1` for `k : Fin m`. -/
noncomputable def finTranspositionPod (R : Type*) [Ring R] (n m : ℕ) (hm : 2 * m ≤ n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  (List.ofFn fun k : Fin m ↦
    (1 : MonoidAlgebra R (Equiv.Perm (Fin n))) -
      single (Equiv.swap ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩) 1).prod

/-- Explicit list-product formula for `finTranspositionPod`. -/
theorem finTranspositionPod_def (R : Type*) [Ring R] (n m : ℕ) (hm : 2 * m ≤ n) :
    finTranspositionPod R n m hm =
      (List.ofFn fun k : Fin m ↦
        (1 : MonoidAlgebra R (Equiv.Perm (Fin n))) -
          single (Equiv.swap ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩) 1).prod := by
  unfold finTranspositionPod; rfl

/-- The `0`-factor transposition pod is `1`. -/
@[simp] theorem finTranspositionPod_zero (R : Type*) [Ring R] (n : ℕ) (hm : 2 * 0 ≤ n) :
    finTranspositionPod R n 0 hm = 1 := by simp [finTranspositionPod_def]

/-- Inductive step splitting off the last transposition factor of `finTranspositionPod`. -/
theorem finTranspositionPod_succ (R : Type*) [Ring R] (n m : ℕ) (hm : 2 * (m + 1) ≤ n) :
    finTranspositionPod R n (m + 1) hm =
      finTranspositionPod R n m (by omega) *
        (1 - single (Equiv.swap ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩) 1) := by
  rw [finTranspositionPod_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, finTranspositionPod_def]; rfl

/-- The point support of `finTranspositionPod R n m hm` lies in `{x : Fin n | x.val < 2 * m}`. -/
theorem permPointSupport_finTranspositionPod_subset {R : Type*} [Ring R] (n m : ℕ)
    (hm : 2 * m ≤ n) :
    permPointSupport (finTranspositionPod R n m hm) ⊆
      Finset.univ.filter (fun x : Fin n ↦ x.val < 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [finTranspositionPod_succ]; refine (permPointSupport_mul_subset _ _).trans fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · have hlt : x.val < 2 * m := (Finset.mem_filter.mp (ih (by omega) hx₁)).2; omega
    · rcases Finset.mem_insert.mp
        (permPointSupport_one_sub_swap_subset (⟨2 * m, by omega⟩ : Fin n) ⟨2 * m + 1, by omega⟩
          hx₂) with rfl | hsingleton
      · simp
      · rw [Finset.mem_singleton.mp hsingleton]; simp; omega

/-- The `(t + 1)`-factor transposition pod on `Fin n` (`2 * t + 2 ≤ n`) is an ordered null
`t`-design over any commutative ring `R`. -/
theorem isOrderedNullDesign_finTranspositionPod {R : Type*} [CommRing R] (t n : ℕ)
    (hn : 2 * t + 2 ≤ n) : IsOrderedNullDesign t (finTranspositionPod R n (t + 1) hn) := by
  induction t with
  | zero =>
    rw [finTranspositionPod_succ, finTranspositionPod_zero, one_mul]
    exact isOrderedNullDesign_zero_one_sub_swap _ _
  | succ t ih =>
    rw [finTranspositionPod_succ]
    have hdisj : Disjoint (permPointSupport (finTranspositionPod R n (t + 1) (by omega)))
        (permPointSupport (1 - single (Equiv.swap (⟨2 * (t + 1), by omega⟩ : Fin n)
          ⟨2 * (t + 1) + 1, by omega⟩) (1 : R))) := by
      refine (Finset.disjoint_right.mpr fun x hx hmem ↦ ?_).mono
        (permPointSupport_finTranspositionPod_subset n (t + 1) (by omega))
        (permPointSupport_one_sub_swap_subset _ _)
      have hlt : x.val < 2 * (t + 1) := (Finset.mem_filter.mp hmem).2
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp at hlt
      · rw [Finset.mem_singleton.mp hx'] at hlt; simp at hlt
    exact (ih (by omega)).mul_of_disjoint (isOrderedNullDesign_zero_one_sub_swap _ _) hdisj

/-- The `(t + 1)`-factor transposition pod on `Fin n` (`2 * t + 2 ≤ n`) is a null `t`-design. -/
theorem isNullDesign_finTranspositionPod {R : Type*} [CommRing R] (t n : ℕ) (hn : 2 * t + 2 ≤ n) :
    IsNullDesign t (finTranspositionPod R n (t + 1) hn) :=
  (isOrderedNullDesign_finTranspositionPod t n hn).isNullDesign

/-- The even part of `finTranspositionPod R n (t + 1) hn` has augmentation `2 ^ t` in `R`. -/
theorem augmentation_evenPart_finTranspositionPod {R : Type*} [CommRing R] (t n : ℕ)
    (hn : 2 * t + 2 ≤ n) :
    MonoidAlgebra.augmentation R (Equiv.Perm (Fin n))
        (evenPart (finTranspositionPod R n (t + 1) hn)) = 2 ^ t := by
  induction t with
  | zero =>
    have hne : (⟨2 * 0, by omega⟩ : Fin n) ≠ ⟨2 * 0 + 1, by omega⟩ := fun h ↦ by
      simpa using congrArg Fin.val h
    rw [finTranspositionPod_succ, finTranspositionPod_zero, evenPart_mul_one_sub_swap 1 hne]; simp
  | succ t ih =>
    have hne : (⟨2 * (t + 1), by omega⟩ : Fin n) ≠ ⟨2 * (t + 1) + 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [finTranspositionPod_succ,
      (isNullDesign_finTranspositionPod t n (by omega)).augmentation_evenPart_mul_one_sub_swap hne,
      ih (by omega), pow_succ']
end TranspositionDifferenceAndPods

/-! ### Sharpness Evaluations and Non-Vacuity Witnesses -/

section Sharpness
/-- Acting by `1 - single (Equiv.swap a b) 1` on `X a` yields `X a - X b`. -/
theorem permAlgebraHom_one_sub_swap_X {σ R : Type*} [DecidableEq σ] [CommRing R] (a b : σ) :
    MvPolynomial.permAlgebraHom σ R (1 - single (Equiv.swap a b) (1 : R)) (MvPolynomial.X a) =
      MvPolynomial.X a - MvPolynomial.X b := by simp [map_sub]

/-- Over nontrivial `R`, `1 - single (Equiv.swap a b) 1` (`a ≠ b`) is not a null `1`-design. -/
theorem not_isNullDesign_one_one_sub_swap {σ R : Type*} [DecidableEq σ] [CommRing R] [Nontrivial R]
    {a b : σ} (hab : a ≠ b) : ¬ IsNullDesign 1 (1 - single (Equiv.swap a b) (1 : R)) := by
  intro h; have h0 := h {a} (by simp)
  rw [MvPolynomial.squarefreeMonomial_singleton R, permAlgebraHom_one_sub_swap_X] at h0
  have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single a 1)) h0
  have hne : Finsupp.single a 1 ≠ Finsupp.single b 1 :=
    (Finsupp.single_left_injective one_ne_zero).ne hab
  simp [MvPolynomial.coeff_X, hne, eq_comm] at hc

/-- On `Fin 2`, `1 - single (Equiv.swap 0 1) 1` over `ℤ` is not a null `1`-design. -/
theorem not_isNullDesign_one_one_sub_swap_fin_two :
    ¬ IsNullDesign 1 (1 - single (Equiv.swap (0 : Fin 2) 1) (1 : ℤ)) :=
  not_isNullDesign_one_one_sub_swap (by decide)

/-- On `Fin 3`, `1 - single (Equiv.swap 0 1) 1` over `ℤ` is not a null `1`-design. -/
theorem not_isNullDesign_one_one_sub_swap_fin_three :
    ¬ IsNullDesign 1 (1 - single (Equiv.swap (0 : Fin 3) 1) (1 : ℤ)) :=
  not_isNullDesign_one_one_sub_swap (by decide)

/-- On `Fin 3`, `TauCeti.antisymmetrizerOn R Finset.univ` maps `X 0 * X 1 ^ 2` to the Vandermonde
determinant `(X 1 - X 0) * (X 2 - X 0) * (X 2 - X 1)`. -/
theorem permAlgebraHom_antisymmetrizerOn_fin_three_X_mul_X_sq {R : Type*} [CommRing R] :
    MvPolynomial.permAlgebraHom (Fin 3) R
        (TauCeti.antisymmetrizerOn R (Finset.univ : Finset (Fin 3)))
        (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) =
      (MvPolynomial.X 1 - MvPolynomial.X 0) * (MvPolynomial.X 2 - MvPolynomial.X 0) *
        (MvPolynomial.X 2 - MvPolynomial.X 1) := by
  rw [MvPolynomial.permAlgebraHom_def, TauCeti.asAlgebraHom_antisymmetrizerOn_apply]
  let c₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have hfilter : ({σ : Equiv.Perm (Fin 3) | ∀ k ∉ (Finset.univ : Finset (Fin 3)), σ k = k} :
      Finset (Equiv.Perm (Fin 3))) =
      {1, c₁, c₂, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by decide
  rw [hfilter]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 ∧ Equiv.Perm.sign c₁ = 1 ∧
      Equiv.Perm.sign c₂ = 1 ∧ Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 ∧
      Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩
  simp only [hs1, hs2, hs3, hs4, hs5, hs6, Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, one_smul, neg_one_smul, MvPolynomial.permRepresentation_apply, map_mul, map_pow,
    MvPolynomial.rename_X]
  have hev : c₁ 0 = 1 ∧ c₁ 1 = 2 ∧ c₂ 0 = 2 ∧ c₂ 1 = 0 ∧
      (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 3) 1) 1 = 0 ∧
      (Equiv.swap (0 : Fin 3) 2) 0 = 2 ∧ (Equiv.swap (0 : Fin 3) 2) 1 = 1 ∧
      (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  rcases hev with ⟨ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5⟩
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5]
  ring

/-- Over nontrivial `R`, the full antisymmetrizer on `Fin 3` is not an ordered null `2`-design. -/
theorem not_isOrderedNullDesign_two_antisymmetrizerOn_univ_fin_three {R : Type*} [CommRing R]
    [Nontrivial R] :
    ¬ IsOrderedNullDesign 2 (TauCeti.antisymmetrizerOn R (Finset.univ : Finset (Fin 3))) := by
  intro h
  have hfib := (isOrderedNullDesign_iff_sum_coeff_filter_eq_zero.mp h) {0, 1} (by decide) 1
  have hsingleton : Finset.univ.filter
      (fun π : Equiv.Perm (Fin 3) ↦
        ∀ i ∈ ({0, 1} : Finset (Fin 3)), π i = (1 : Equiv.Perm (Fin 3)) i) = {1} := by decide
  have h1 : (∑ π ∈ ({1} : Finset (Equiv.Perm (Fin 3))),
      (TauCeti.antisymmetrizerOn R (Finset.univ : Finset (Fin 3))).coeff π) = 0 := by
    rwa [← hsingleton]
  simp [TauCeti.antisymmetrizerOn_coeff] at h1

/-- Over `ℤ`, the full antisymmetrizer on `Fin 3` is not an ordered null `2`-design. -/
theorem not_isOrderedNullDesign_two_antisymmetrizerOn_fin_three :
    ¬ IsOrderedNullDesign 2 (TauCeti.antisymmetrizerOn ℤ (Finset.univ : Finset (Fin 3))) :=
  not_isOrderedNullDesign_two_antisymmetrizerOn_univ_fin_three

/-- Multiplying `antisymmetrizerOn R {0, 1, 2}` on `Fin 5` by `1 - single (Equiv.swap 3 4) 1`
produces an ordered null `2`-design. -/
theorem isOrderedNullDesign_two_antisymmetrizerOn_mul_one_sub_swap_fin_five {R : Type*}
    [CommRing R] :
    IsOrderedNullDesign 2
      (TauCeti.antisymmetrizerOn R ({0, 1, 2} : Finset (Fin 5)) *
        (1 - single (Equiv.swap (3 : Fin 5) 4) 1)) := by
  have hcard : 3 ≤ ({0, 1, 2} : Finset (Fin 5)).card := by decide
  have hnotMem : ∀ x : Fin 5, x ∉ ({0, 1, 2} : Finset (Fin 5)) →
      x ∉ permPointSupport (TauCeti.antisymmetrizerOn R ({0, 1, 2} : Finset (Fin 5))) := by
    intro x hx; rw [mem_permPointSupport_iff]; rintro ⟨π, hπ, hmove⟩
    rw [Finsupp.mem_support_iff, TauCeti.antisymmetrizerOn_coeff] at hπ
    split_ifs at hπ with hfix
    · exact hmove (hfix x hx)
    · exact hπ rfl
  exact (isNullDesign_antisymmetrizerOn hcard 1).isOrderedNullDesign_two_mul_one_sub_swap
    (hnotMem 3 (by decide)) (hnotMem 4 (by decide))

/-- The even part of `antisymmetrizerOn R {0, 1, 2} * (1 - single (Equiv.swap 3 4) 1)` on `Fin 5`
has augmentation `6`. -/
theorem augmentation_evenPart_antisymmetrizerOn_mul_one_sub_swap_fin_five {R : Type*}
    [CommRing R] :
    MonoidAlgebra.augmentation R (Equiv.Perm (Fin 5))
        (evenPart (TauCeti.antisymmetrizerOn R ({0, 1, 2} : Finset (Fin 5)) *
          (1 - single (Equiv.swap (3 : Fin 5) 4) 1))) = 6 := by
  have hcard : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
  rw [(isNullDesign_antisymmetrizerOn (by omega : 3 ≤ ({0, 1, 2} : Finset (Fin 5)).card) 1)
      |>.augmentation_evenPart_mul_one_sub_swap (by decide),
    augmentation_evenPart_antisymmetrizerOn_three hcard]
  norm_num
end Sharpness
end PaperLib.MonoidAlgebra
