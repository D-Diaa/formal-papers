/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.LinearIndependent.Basic
public import TauCeti.LinearAlgebra.Pi

import TauCeti.LinearAlgebra.LinearIndependent.Coprod
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Injective Reindexing, Block Concatenations, Retracted Coproducts, and Filtration-Adapted Bases

This module develops four foundational constructions on linearly independent families and vector
spans extending `TauCeti.LinearAlgebra.LinearIndependent.{Basic,Fin,Coprod,Filtration}` under
standard Lean axioms:

1. **Subset and global reindexing**: equality of iterated-image and composed-family spans
   (`PaperLib.Submodule.span_image_image`), two-way reindexing criteria over nontrivial semirings
   (`PaperLib.LinearIndepOn.comp_iff`, `PaperLib.LinearIndependent.comp_iff`), the subset
   coordinate isomorphism `PaperLib.LinearIndepOn.repr`, and the explicit `R`-linear coordinate
   transport `PaperLib.LinearIndepOn.imageOfInjOnReprEquiv` intertwining
   `PaperLib.LinearIndepOn.repr` along `Equiv.Set.imageOfInjOn`.
2. **Finite tuple block concatenations**: three-block span decompositions
   (`PaperLib.Submodule.span_range_fin_append_right`,
   `PaperLib.Submodule.span_range_fin_append_left`), the explicit two-block coordinate isomorphism
   `PaperLib.LinearIndependent.finAppendReprEquiv` onto `(Fin p → R) × (Fin q → R)` together with
   its `Module.finrank` and `Module.rank` formulas under `[StrongRankCondition R]`, three-block
   associativity (`PaperLib.LinearIndependent.fin_append_assoc`), the five-condition three-block
   independence criterion (`PaperLib.LinearIndependent.fin_append_three`), and tail block deletion
   (`PaperLib.LinearIndependent.fin_append_tail`).
3. **Coproduct splittings from linear sections and retractions**: kernel containment and
   span-section disjointness (`PaperLib.Submodule.span_range_le_ker`,
   `PaperLib.Submodule.disjoint_span_range_range_of_retraction`), exact coproduct kernel
   decomposition (`PaperLib.LinearMap.ker_coprod_finsuppLinearCombination`), two-way injectivity
   criteria for arbitrary and finite index types
   (`PaperLib.LinearMap.injective_coprod_finsuppLinearCombination_iff`,
   `PaperLib.LinearMap.injective_coprod_linearCombination_iff`), submodule complementarity when
   `Submodule.span R (Set.range X) = LinearMap.ker D`
   (`PaperLib.Submodule.isCompl_span_range_range_of_span_eq_ker`), and explicit `R`-linear
   coproduct-section isomorphisms (`PaperLib.LinearIndependent.coprodSectionEquiv`,
   `PaperLib.LinearIndependent.fintypeCoprodSectionEquiv`).
4. **Filtration-adapted independent generating subfamilies**: relative Zorn-inductive extension from
   an initial independent subset `s₀ ⊆ t` across a finite monotone index filtration
   (`PaperLib.LinearIndepOn.exists_inter_span_eq_of_subset`), together with finite-ambient
   `Set.ncard` and `Finset.card` dimension and filtration step-increment identities.

## Main definitions

* `PaperLib.LinearIndepOn.imageOfInjOnReprEquiv`: explicit `R`-linear coordinate transport
  `(s →₀ R) ≃ₗ[R] (↥(f '' s) →₀ R)` induced by `Equiv.Set.imageOfInjOn`.
* `PaperLib.LinearIndepOn.repr`: canonical `R`-linear coordinate isomorphism
  `Submodule.span R (v '' s) ≃ₗ[R] (s →₀ R)` for `LinearIndepOn R v s`.
* `PaperLib.LinearIndependent.finAppendReprEquiv`: explicit block-coordinate isomorphism
  `Submodule.span R (Set.range (Fin.append x y)) ≃ₗ[R] (Fin p → R) × (Fin q → R)`.
* `PaperLib.LinearIndependent.coprodSectionEquiv`,
  `PaperLib.LinearIndependent.fintypeCoprodSectionEquiv`: explicit coproduct-section `R`-linear
  isomorphisms `((ι →₀ R) × B) ≃ₗ[R] E` and `((ι → R) × B) ≃ₗ[R] E`.

## Main results

* `PaperLib.Submodule.span_image_image`, `PaperLib.LinearIndepOn.comp_iff`,
  `PaperLib.LinearIndependent.comp_iff`, `PaperLib.LinearIndepOn.imageOfInjOnReprEquiv_repr`,
  `PaperLib.LinearIndepOn.imageOfInjOnReprEquiv_symm_repr`: iterated-image span identity, two-way
  subset and global reindexing characterizations, and coordinate-transport intertwining along
  `Equiv.Set.imageOfInjOn`.
* `PaperLib.Submodule.span_range_fin_append_right`,
  `PaperLib.Submodule.span_range_fin_append_left`,
  `PaperLib.LinearIndependent.finrank_span_range_fin_append`,
  `PaperLib.LinearIndependent.rank_span_range_fin_append`,
  `PaperLib.LinearIndependent.fin_append_assoc`, `PaperLib.LinearIndependent.fin_append_three`,
  `PaperLib.LinearIndependent.fin_append_tail`: three-block `Fin.append` span laws, rank/finrank
  formulas, associativity, three-block characterization, and first-block deletion.
* `PaperLib.Submodule.span_range_le_ker`,
  `PaperLib.Submodule.disjoint_span_range_range_of_retraction`,
  `PaperLib.LinearMap.ker_coprod_finsuppLinearCombination`,
  `PaperLib.LinearMap.injective_coprod_finsuppLinearCombination_iff`,
  `PaperLib.LinearMap.injective_coprod_linearCombination_iff`,
  `PaperLib.Submodule.isCompl_span_range_range_of_span_eq_ker`,
  `PaperLib.Submodule.span_range_sup_range_eq_top_of_span_eq_ker`,
  `PaperLib.Submodule.span_range_inf_range_eq_bot_of_span_eq_ker`,
  `PaperLib.LinearIndependent.sub_section_mem_span_of_span_eq_ker`: coproduct kernel
  decomposition, two-way injectivity criteria, and complementary submodule splitting.
* `PaperLib.LinearIndepOn.exists_inter_span_eq_of_subset`,
  `PaperLib.LinearIndepOn.ncard_eq_finrank_span`,
  `PaperLib.LinearIndepOn.ncard_inter_eq_finrank_span`,
  `PaperLib.LinearIndepOn.ncard_inter_sdiff_add_finrank_span`,
  `PaperLib.LinearIndepOn.exists_finset_inter_span_eq_of_subset`,
  `PaperLib.LinearIndepOn.card_eq_finrank_span`,
  `PaperLib.LinearIndepOn.card_inter_eq_finrank_span`,
  `PaperLib.LinearIndepOn.card_inter_sdiff_add_finrank_span`: relative filtration-adapted basis
  extension and finite-index dimension and step-increment identities.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics, Chapter
  II, §§1 and 7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Chapter III,
  §§1–4, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

linear independence, reindexing, tuple concatenation, linear section, filtration basis
-/

public section

namespace PaperLib

/-! ### 1. Span, linear independence, and coordinate transport under subset reindexing -/

section ReindexTransport

variable {ι ι' : Type*} (R : Type*) [Semiring R]

/-- Explicit $R$-linear coordinate-transport isomorphism $R^{(s)} \xrightarrow{\sim} R^{(f(s))}$
induced by a map $f : \iota \to \iota'$ injective on $s \subseteq \iota$ via
`Equiv.Set.imageOfInjOn f s hf`. -/
noncomputable def LinearIndepOn.imageOfInjOnReprEquiv {f : ι → ι'} {s : Set ι}
    (hf : Set.InjOn f s) : (s →₀ R) ≃ₗ[R] (↥(f '' s) →₀ R) :=
  Finsupp.domLCongr (Equiv.Set.imageOfInjOn f s hf)

/-- Explicit definition of `PaperLib.LinearIndepOn.imageOfInjOnReprEquiv` as `Finsupp.domLCongr`
along `Equiv.Set.imageOfInjOn f s hf`. -/
theorem LinearIndepOn.imageOfInjOnReprEquiv_def {f : ι → ι'} {s : Set ι} (hf : Set.InjOn f s) :
    LinearIndepOn.imageOfInjOnReprEquiv R hf =
      Finsupp.domLCongr (Equiv.Set.imageOfInjOn f s hf) := by
  rfl

variable {R}

/-- Forward evaluation of `PaperLib.LinearIndepOn.imageOfInjOnReprEquiv`: pushing coordinates
`c : s →₀ R` forward along `Equiv.Set.imageOfInjOn f s hf` evaluates at `y : f '' s` via its
preimage in `s`. -/
@[simp, grind =]
theorem LinearIndepOn.imageOfInjOnReprEquiv_apply {f : ι → ι'} {s : Set ι}
    (hf : Set.InjOn f s) (c : s →₀ R) (y : f '' s) :
    LinearIndepOn.imageOfInjOnReprEquiv R hf c y =
      c ((Equiv.Set.imageOfInjOn f s hf).symm y) := by
  simp [LinearIndepOn.imageOfInjOnReprEquiv]

/-- Inverse evaluation of `PaperLib.LinearIndepOn.imageOfInjOnReprEquiv`: pulling coordinates
`d : ↥(f '' s) →₀ R` back along `Equiv.Set.imageOfInjOn f s hf` evaluates at `x : s` via its image
in `f '' s`. -/
@[simp, grind =]
theorem LinearIndepOn.imageOfInjOnReprEquiv_symm_apply {f : ι → ι'} {s : Set ι}
    (hf : Set.InjOn f s) (d : ↥(f '' s) →₀ R) (x : s) :
    (LinearIndepOn.imageOfInjOnReprEquiv R hf).symm d x =
      d (Equiv.Set.imageOfInjOn f s hf x) := by
  simp [LinearIndepOn.imageOfInjOnReprEquiv]

end ReindexTransport

section ReindexSemiring

variable {ι ι' R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Over any semiring $R$ and left $R$-module $M$, the $R$-span of the iterated image $v(f(s))$
coincides with the $R$-span of the image $(v \circ f)(s)$. -/
theorem Submodule.span_image_image (v : ι' → M) (f : ι → ι') (s : Set ι) :
    Submodule.span R (v '' (f '' s)) = Submodule.span R ((v ∘ f) '' s) :=
  congrArg (Submodule.span R) (Set.image_image v f s)

/-- Canonical $R$-linear coordinate isomorphism
$\mathrm{span}_R(v(s)) \xrightarrow{\sim} R^{(s)}$ associated to a family $v : \iota \to M$ that is
$R$-linearly independent on $s \subseteq \iota$. -/
noncomputable def LinearIndepOn.repr {v : ι → M} {s : Set ι} (hv : LinearIndepOn R v s) :
    Submodule.span R (v '' s) ≃ₗ[R] (s →₀ R) :=
  (LinearEquiv.ofEq (Submodule.span R (v '' s))
      (Submodule.span R (Set.range (fun x : s ↦ v x)))
      (by rw [Set.image_eq_range])).trans
    hv.linearIndependent.linearCombinationEquiv.symm

/-- Explicit unfolding of `PaperLib.LinearIndepOn.repr` via `LinearEquiv.ofEq` and
`LinearIndependent.linearCombinationEquiv`. -/
theorem LinearIndepOn.repr_def {v : ι → M} {s : Set ι} (hv : LinearIndepOn R v s) :
    LinearIndepOn.repr hv =
      (LinearEquiv.ofEq (Submodule.span R (v '' s))
          (Submodule.span R (Set.range (fun x : s ↦ v x)))
          (by rw [Set.image_eq_range])).trans
        hv.linearIndependent.linearCombinationEquiv.symm := by
  rfl

/-- Forward evaluation of `PaperLib.LinearIndepOn.repr` agrees with `LinearIndependent.repr` on
the restricted family `fun x : s ↦ v x`. -/
@[simp, grind =]
theorem LinearIndepOn.repr_apply {v : ι → M} {s : Set ι} (hv : LinearIndepOn R v s)
    (x : Submodule.span R (v '' s)) :
    LinearIndepOn.repr hv x =
      hv.linearIndependent.repr ⟨x, by rw [← Set.image_eq_range]; exact x.2⟩ := by
  rfl

/-- Inverse evaluation of `PaperLib.LinearIndepOn.repr` in `M` computes the finitely supported
linear combination `Finsupp.linearCombination R (fun x : s ↦ v x) c`. -/
@[simp, grind =]
theorem LinearIndepOn.repr_symm_apply_coe {v : ι → M} {s : Set ι} (hv : LinearIndepOn R v s)
    (c : s →₀ R) :
    (((LinearIndepOn.repr hv).symm c : Submodule.span R (v '' s)) : M) =
      Finsupp.linearCombination R (fun x : s ↦ v x) c := by
  simp [LinearIndepOn.repr]

/-- Evaluating the finitely supported linear combination at `PaperLib.LinearIndepOn.repr hv x`
recovers `x`. -/
@[grind =]
theorem LinearIndepOn.linearCombination_repr {v : ι → M} {s : Set ι} (hv : LinearIndepOn R v s)
    (x : Submodule.span R (v '' s)) :
    Finsupp.linearCombination R (fun i : s ↦ v i) (LinearIndepOn.repr hv x) = x := by
  have h := congrArg Subtype.val ((LinearIndepOn.repr hv).symm_apply_apply x)
  rwa [LinearIndepOn.repr_symm_apply_coe] at h

/-- Uniqueness of subset coordinates: if $\sum_{i \in s} c_i \cdot v_i = x$ in $M$, then
`PaperLib.LinearIndepOn.repr hv x = c`. -/
theorem LinearIndepOn.repr_eq {v : ι → M} {s : Set ι} (hv : LinearIndepOn R v s)
    {c : s →₀ R} {x : Submodule.span R (v '' s)}
    (hc : Finsupp.linearCombination R (fun i : s ↦ v i) c = x) :
    LinearIndepOn.repr hv x = c := by
  apply (LinearIndepOn.repr hv).symm.injective
  ext
  rw [LinearIndepOn.repr_symm_apply_coe, LinearIndepOn.repr_symm_apply_coe,
    LinearIndepOn.linearCombination_repr hv, hc]

/-- Pushing finitely supported coordinates forward along `Equiv.Set.imageOfInjOn f s hf` preserves
linear combinations: $L_{v|_{f(s)}}(g_*(c)) = L_{(v \circ f)|_s}(c)$. -/
theorem LinearIndepOn.linearCombination_imageOfInjOnReprEquiv (v : ι' → M) {f : ι → ι'} {s : Set ι}
    (hf : Set.InjOn f s) (c : s →₀ R) :
    Finsupp.linearCombination R (fun y : f '' s ↦ v y)
        (LinearIndepOn.imageOfInjOnReprEquiv R hf c) =
      Finsupp.linearCombination R (fun x : s ↦ (v ∘ f) x) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single x a =>
    simp only [LinearIndepOn.imageOfInjOnReprEquiv, Finsupp.domLCongr_single,
      Finsupp.linearCombination_single]
    rfl

/-- The coordinate-transport isomorphism `PaperLib.LinearIndepOn.imageOfInjOnReprEquiv` canonically
intertwines the subset coordinate representation of $v \circ f$ on $s$ with that of $v$ on $f(s)$
along `PaperLib.Submodule.span_image_image`. -/
theorem LinearIndepOn.imageOfInjOnReprEquiv_repr {v : ι' → M} {f : ι → ι'} {s : Set ι}
    (hf : Set.InjOn f s) (h : LinearIndepOn R (v ∘ f) s)
    (x : Submodule.span R ((v ∘ f) '' s)) :
    LinearIndepOn.imageOfInjOnReprEquiv R hf (LinearIndepOn.repr h x) =
      LinearIndepOn.repr ((TauCeti.linearIndepOn_image_iff (R := R) v hf).mpr h)
        (LinearEquiv.ofEq _ _ (Submodule.span_image_image (R := R) v f s).symm x) := by
  symm
  apply LinearIndepOn.repr_eq
  rw [LinearIndepOn.linearCombination_imageOfInjOnReprEquiv, LinearIndepOn.linearCombination_repr]
  rfl

/-- Inverse intertwining identity expressing the subset coordinate representation of $v \circ f$ on
$s$ as the pullback of the subset coordinate representation of $v$ on $f(s)$ along
`Equiv.Set.imageOfInjOn f s hf`. -/
theorem LinearIndepOn.imageOfInjOnReprEquiv_symm_repr {v : ι' → M} {f : ι → ι'} {s : Set ι}
    (hf : Set.InjOn f s) (h : LinearIndepOn R v (f '' s))
    (y : Submodule.span R (v '' (f '' s))) :
    (LinearIndepOn.imageOfInjOnReprEquiv R hf).symm (LinearIndepOn.repr h y) =
      LinearIndepOn.repr ((TauCeti.linearIndepOn_image_iff (R := R) v hf).mp h)
        (LinearEquiv.ofEq _ _ (Submodule.span_image_image (R := R) v f s) y) := by
  apply (LinearIndepOn.imageOfInjOnReprEquiv R hf).injective
  rw [LinearEquiv.apply_symm_apply, LinearIndepOn.imageOfInjOnReprEquiv_repr]
  congr 1

end ReindexSemiring

section ReindexNontrivial

variable {ι ι' R M : Type*} [Semiring R] [Nontrivial R] [AddCommMonoid M] [Module R M]

/-- Over a nontrivial semiring $R$, a reindexed family $v \circ f$ is $R$-linearly independent on a
subset $s \subseteq \iota$ if and only if $f$ is injective on $s$ and $v$ is $R$-linearly
independent on $f(s)$. -/
theorem LinearIndepOn.comp_iff {v : ι' → M} {f : ι → ι'} {s : Set ι} :
    LinearIndepOn R (v ∘ f) s ↔ Set.InjOn f s ∧ LinearIndepOn R v (f '' s) := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, h⟩ ↦ (TauCeti.linearIndepOn_image_iff v hf).mp h⟩
  have hf : Set.InjOn f s := Set.injOn_iff_injective.mpr h.injective.of_comp
  exact ⟨hf, (TauCeti.linearIndepOn_image_iff v hf).mpr h⟩

/-- Over a nontrivial semiring $R$, a globally reindexed family $v \circ f : \iota \to M$ is
$R$-linearly independent if and only if $f : \iota \to \iota'$ is injective and $v$ is $R$-linearly
independent on $\mathrm{im}(f)$. -/
theorem LinearIndependent.comp_iff {v : ι' → M} {f : ι → ι'} :
    LinearIndependent R (v ∘ f) ↔ Function.Injective f ∧ LinearIndepOn R v (Set.range f) := by
  rw [← linearIndepOn_univ_iff, LinearIndepOn.comp_iff, Set.injOn_univ, Set.image_univ]

end ReindexNontrivial

/-! ### 2. Block concatenations of finite tuples -/

section FinAppendSemiring

variable {R V : Type*} {p q r : ℕ}

/-- Over any semiring $R$ and left $R$-module $V$, the span of a right-associated three-block
concatenation `Fin.append x (Fin.append y z)` equals the supremum of the spans of `x`, `y`, and
`z`. -/
theorem Submodule.span_range_fin_append_right [Semiring R] [AddCommMonoid V] [Module R V]
    (x : Fin p → V) (y : Fin q → V) (z : Fin r → V) :
    Submodule.span R (Set.range (Fin.append x (Fin.append y z))) =
      Submodule.span R (Set.range x) ⊔ Submodule.span R (Set.range y) ⊔
        Submodule.span R (Set.range z) := by
  rw [Submodule.span_range_fin_append, Submodule.span_range_fin_append, sup_assoc]

/-- Over any semiring $R$ and left $R$-module $V$, the span of a left-associated three-block
concatenation `Fin.append (Fin.append x y) z` equals the supremum of the spans of `x`, `y`, and
`z`. -/
theorem Submodule.span_range_fin_append_left [Semiring R] [AddCommMonoid V] [Module R V]
    (x : Fin p → V) (y : Fin q → V) (z : Fin r → V) :
    Submodule.span R (Set.range (Fin.append (Fin.append x y) z)) =
      Submodule.span R (Set.range x) ⊔ Submodule.span R (Set.range y) ⊔
        Submodule.span R (Set.range z) := by
  rw [Submodule.span_range_fin_append, Submodule.span_range_fin_append]

/-- Over any semiring $R$ and left $R$-module $V$, three-block tuple concatenation is associative
with respect to $R$-linear independence: `(x ++ y) ++ z` is $R$-linearly independent if and only if
`x ++ (y ++ z)` is $R$-linearly independent. -/
theorem LinearIndependent.fin_append_assoc [Semiring R] [AddCommMonoid V] [Module R V]
    {x : Fin p → V} {y : Fin q → V} {z : Fin r → V} :
    LinearIndependent R (Fin.append (Fin.append x y) z) ↔
      LinearIndependent R (Fin.append x (Fin.append y z)) := by
  rw [Fin.append_assoc]
  exact linearIndependent_equiv (R := R) (M := V) (Fin.castOrderIso (Nat.add_assoc p q r)).toEquiv

end FinAppendSemiring

section FinAppendRank

universe u v

variable {R : Type u} {V : Type v} {p q : ℕ}

/-- Over any semiring $R$ satisfying the strong rank condition, if the concatenation
`Fin.append x y` of $x : \mathrm{Fin}\,p \to V$ and $y : \mathrm{Fin}\,q \to V$ is $R$-linearly
independent, then $\mathrm{rank}_R\,\mathrm{span}_R(\mathrm{im}(x \mathbin{+\!+} y)) = p + q$. -/
theorem LinearIndependent.finrank_span_range_fin_append [Semiring R] [StrongRankCondition R]
    [AddCommMonoid V] [Module R V] {x : Fin p → V} {y : Fin q → V}
    (h : LinearIndependent R (Fin.append x y)) :
    Module.finrank R (Submodule.span R (Set.range (Fin.append x y))) = p + q := by
  simpa using finrank_span_eq_card h

/-- Cardinal-rank counterpart of `PaperLib.LinearIndependent.finrank_span_range_fin_append`: over
a semiring $R$ satisfying the strong rank condition, an $R$-linearly independent concatenation
`Fin.append x y` spans a submodule of cardinal rank $p + q$. -/
theorem LinearIndependent.rank_span_range_fin_append [Semiring R] [StrongRankCondition R]
    [AddCommMonoid V] [Module R V] {x : Fin p → V} {y : Fin q → V}
    (h : LinearIndependent R (Fin.append x y)) :
    Module.rank R (Submodule.span R (Set.range (Fin.append x y))) = p + q := by
  have h1 := congrArg Cardinal.lift.{0} (rank_span h)
  rw [Cardinal.mk_range_eq_of_injective h.injective, Cardinal.mk_fintype, Fintype.card_fin,
    Nat.cast_add, Cardinal.lift_add, Cardinal.lift_natCast, Cardinal.lift_natCast] at h1
  exact Cardinal.lift_inj.mp (h1.trans (by simp))

end FinAppendRank

section FinAppendRepr

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {p q r : ℕ}

namespace LinearIndependent

/-- Explicit $R$-linear block-coordinate isomorphism
$\mathrm{span}_R(\mathrm{im}(x \mathbin{+\!+} y)) \xrightarrow{\sim} R^p \times R^q$ induced by an
$R$-linearly independent concatenation `Fin.append x y`, whose inverse sends $(a, b)$ to
$\sum_{i=0}^{p-1} a_i \cdot x_i + \sum_{j=0}^{q-1} b_j \cdot y_j$. -/
noncomputable def finAppendReprEquiv {x : Fin p → V} {y : Fin q → V}
    (h : LinearIndependent R (Fin.append x y)) :
    Submodule.span R (Set.range (Fin.append x y)) ≃ₗ[R] (Fin p → R) × (Fin q → R) :=
  h.linearCombinationEquiv.symm.trans
    ((Finsupp.linearEquivFunOnFinite R R (Fin (p + q))).trans (LinearEquiv.piFinAppend R R p q))

/-- Explicit unfolding of `PaperLib.LinearIndependent.finAppendReprEquiv` as the composition of
`LinearIndependent.linearCombinationEquiv.symm`, `Finsupp.linearEquivFunOnFinite`, and
`LinearEquiv.piFinAppend`. -/
theorem finAppendReprEquiv_def {x : Fin p → V} {y : Fin q → V}
    (h : LinearIndependent R (Fin.append x y)) :
    finAppendReprEquiv h =
      h.linearCombinationEquiv.symm.trans
        ((Finsupp.linearEquivFunOnFinite R R (Fin (p + q))).trans
          (LinearEquiv.piFinAppend R R p q)) := by
  rfl

/-- Forward evaluation of `PaperLib.LinearIndependent.finAppendReprEquiv` splits the coordinates of
`v` into its `Fin p` prefix and `Fin q` suffix components. -/
@[simp, grind =]
theorem finAppendReprEquiv_apply {x : Fin p → V} {y : Fin q → V}
    (h : LinearIndependent R (Fin.append x y))
    (v : Submodule.span R (Set.range (Fin.append x y))) :
    finAppendReprEquiv h v =
      (fun i ↦ h.repr v (Fin.castAdd q i), fun j ↦ h.repr v (Fin.natAdd p j)) := by
  simp [finAppendReprEquiv, LinearIndependent.repr]

/-- Inverse evaluation of `PaperLib.LinearIndependent.finAppendReprEquiv` in `V` maps a pair of
coefficient tuples `(a, b)` to `∑ i, a i • x i + ∑ j, b j • y j`. -/
@[simp, grind =]
theorem finAppendReprEquiv_symm_apply_coe {x : Fin p → V} {y : Fin q → V}
    (h : LinearIndependent R (Fin.append x y)) (ab : (Fin p → R) × (Fin q → R)) :
    (((finAppendReprEquiv h).symm ab : Submodule.span R (Set.range (Fin.append x y))) : V) =
      ∑ i, ab.1 i • x i + ∑ j, ab.2 j • y j := by
  simp [finAppendReprEquiv, Finsupp.linearCombination_eq_fintype_linearCombination_apply,
    Fintype.linearCombination_apply, Fin.sum_univ_add]

/-- Removing the first block `x` of an $R$-linearly independent three-block concatenation
`Fin.append x (Fin.append y z)` preserves $R$-linear independence (complementing
`LinearIndependent.fin_append_left_append` and `LinearIndependent.fin_append_right_append`). -/
theorem fin_append_tail {x : Fin p → V} {y : Fin q → V} {z : Fin r → V}
    (h : LinearIndependent R (Fin.append x (Fin.append y z))) :
    LinearIndependent R (Fin.append y z) := by
  have hcomp : Fin.append x (Fin.append y z) ∘ Fin.natAdd p = Fin.append y z :=
    funext (Fin.append_right x (Fin.append y z))
  rw [← hcomp]
  exact h.comp (Fin.natAdd p) (fun _ _ hij ↦ by simpa [Fin.ext_iff] using hij)

end LinearIndependent

end FinAppendRepr

section FinAppendRing

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {p q r : ℕ}

/-- Over any ring $R$ and left $R$-module $V$, a three-block concatenation
`Fin.append x (Fin.append y z)` is $R$-linearly independent if and only if $x$, $y$, and $z$ are
each $R$-linearly independent, $\mathrm{span}_R(\mathrm{im}(x))$ is disjoint from
$\mathrm{span}_R(\mathrm{im}(y))$, and
$\mathrm{span}_R(\mathrm{im}(x)) \sqcup \mathrm{span}_R(\mathrm{im}(y))$ is disjoint from
$\mathrm{span}_R(\mathrm{im}(z))$. -/
theorem LinearIndependent.fin_append_three {x : Fin p → V} {y : Fin q → V} {z : Fin r → V} :
    LinearIndependent R (Fin.append x (Fin.append y z)) ↔
      LinearIndependent R x ∧ LinearIndependent R y ∧ LinearIndependent R z ∧
        Disjoint (Submodule.span R (Set.range x)) (Submodule.span R (Set.range y)) ∧
        Disjoint (Submodule.span R (Set.range x) ⊔ Submodule.span R (Set.range y))
          (Submodule.span R (Set.range z)) := by
  rw [← LinearIndependent.fin_append_assoc, TauCeti.linearIndependent_fin_append,
    TauCeti.linearIndependent_fin_append, Submodule.span_range_fin_append]
  tauto

end FinAppendRing

/-! ### 3. Coproduct decompositions from linear sections and retractions -/

section CoprodSectionSemiring

variable {R E B ι : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid B] [Module R B]

/-- If an $R$-linear map $D : E \to B$ annihilates every vector of a family $X : \iota \to E$, then
$\mathrm{span}_R(\mathrm{im}(X)) \le \ker(D)$. -/
theorem Submodule.span_range_le_ker {X : ι → E} {D : E →ₗ[R] B} (hdX : ∀ i, D (X i) = 0) :
    Submodule.span R (Set.range X) ≤ LinearMap.ker D :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr hdX)

/-- If an $R$-linear retraction $D : E \to B$ annihilates every vector of $X : \iota \to E$ and
satisfies $D(S(b)) = b$ for all $b \in B$, then $\mathrm{span}_R(\mathrm{im}(X))$ and
$\mathrm{im}(S)$ are disjoint submodules of $E$. -/
theorem Submodule.disjoint_span_range_range_of_retraction {X : ι → E} {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hdX : ∀ i, D (X i) = 0) (hdS : ∀ b, D (S b) = b) :
    Disjoint (Submodule.span R (Set.range X)) (LinearMap.range S) := by
  rw [Submodule.disjoint_def]
  rintro x hx ⟨b, rfl⟩
  have hb0 : b = 0 := by
    have hDx : D (S b) = 0 := Submodule.span_range_le_ker hdX hx
    rwa [hdS] at hDx
  simp [hb0]

/-- If an $R$-linear retraction $D : E \to B$ annihilates $X : \iota \to E$ and satisfies
$D(S(b)) = b$ for all $b \in B$, then the kernel of the coproduct homomorphism
`(Finsupp.linearCombination R X).coprod S` equals
`(LinearMap.ker (Finsupp.linearCombination R X)).prod ⊥`. -/
theorem LinearMap.ker_coprod_finsuppLinearCombination {X : ι → E} {S : B →ₗ[R] E} {D : E →ₗ[R] B}
    (hdX : ∀ i, D (X i) = 0) (hdS : ∀ b, D (S b) = b) :
    LinearMap.ker ((Finsupp.linearCombination R X).coprod S) =
      (LinearMap.ker (Finsupp.linearCombination R X)).prod ⊥ := by
  ext ⟨c, b⟩
  simp only [LinearMap.mem_ker, LinearMap.coprod_apply, Submodule.mem_prod, Submodule.mem_bot]
  refine ⟨fun h ↦ ?_, fun ⟨hc, hb⟩ ↦ by simp [hc, hb]⟩
  have hc_mem : Finsupp.linearCombination R X c ∈ LinearMap.ker D :=
    Submodule.span_range_le_ker hdX
      (Finsupp.range_linearCombination R (v := X) ▸ LinearMap.mem_range_self _ c)
  have hb : b = 0 := by
    have hD := congrArg D h
    rw [map_add, LinearMap.mem_ker.mp hc_mem, zero_add, hdS, map_zero] at hD
    exact hD
  subst hb
  simpa using h

end CoprodSectionSemiring

section CoprodSection

variable {R E B ι : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup B] [Module R B]

/-- Two-way injectivity criterion for retracted finitely-supported coproducts: when $D(X_i) = 0$ for
all $i$ and $D(S(b)) = b$ for all $b \in B$, the coproduct
`(Finsupp.linearCombination R X).coprod S` is injective if and only if $X$ is $R$-linearly
independent. -/
theorem LinearMap.injective_coprod_finsuppLinearCombination_iff {X : ι → E} {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hdX : ∀ i, D (X i) = 0) (hdS : ∀ b, D (S b) = b) :
    Function.Injective ((Finsupp.linearCombination R X).coprod S) ↔ LinearIndependent R X := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_finsuppLinearCombination hdX hdS,
    linearIndependent_iff_ker]
  constructor
  · intro h
    ext c
    simpa using Submodule.ext_iff.mp h (c, 0)
  · intro h
    rw [h]
    ext ⟨c, b⟩
    simp

/-- Finite-index two-way injectivity criterion extending
`LinearMap.injective_coprod_linearCombination`: when $\iota$ is finite, $D(X_i) = 0$ for all $i$,
and $D(S(b)) = b$ for all $b \in B$, the map `(Fintype.linearCombination R X).coprod S` is
injective if and only if $X$ is $R$-linearly independent. -/
theorem LinearMap.injective_coprod_linearCombination_iff [Fintype ι] {X : ι → E} {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hdX : ∀ i, D (X i) = 0) (hdS : ∀ b, D (S b) = b) :
    Function.Injective ((Fintype.linearCombination R X).coprod S) ↔ LinearIndependent R X := by
  refine ⟨fun hinj ↦ ?_, fun hX ↦ LinearMap.injective_coprod_linearCombination hX D hdX hdS⟩
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro a₁ a₂ ha
  have h : ((Fintype.linearCombination R X).coprod S) (a₁, 0) =
      ((Fintype.linearCombination R X).coprod S) (a₂, 0) := by
    simp [ha]
  exact congrArg Prod.fst (hinj h)

/-- If $\mathrm{span}_R(\mathrm{im}(X)) = \ker(D)$ and $D(S(b)) = b$ for all $b \in B$, then
$\mathrm{span}_R(\mathrm{im}(X))$ and $\mathrm{im}(S)$ are complementary $R$-submodules of $E$. -/
theorem Submodule.isCompl_span_range_range_of_span_eq_ker {X : ι → E} {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) :
    IsCompl (Submodule.span R (Set.range X)) (LinearMap.range S) := by
  have hdX : ∀ i, D (X i) = 0 := fun i ↦
    LinearMap.mem_ker.mp (hker ▸ Submodule.subset_span (Set.mem_range_self i))
  refine ⟨Submodule.disjoint_span_range_range_of_retraction hdX hdS, codisjoint_iff.mpr ?_⟩
  rw [eq_top_iff]
  intro e _
  refine Submodule.mem_sup.mpr ⟨e - S (D e), ?_, S (D e), LinearMap.mem_range_self S (D e),
    sub_add_cancel e (S (D e))⟩
  rw [hker, LinearMap.mem_ker, map_sub, hdS, sub_self]

/-- Internal sum form of `PaperLib.Submodule.isCompl_span_range_range_of_span_eq_ker`: when
$\mathrm{span}_R(\mathrm{im}(X)) = \ker(D)$ and $D \circ S = \mathrm{id}_B$, one has
$\mathrm{span}_R(\mathrm{im}(X)) \sqcup \mathrm{im}(S) = \top$. -/
theorem Submodule.span_range_sup_range_eq_top_of_span_eq_ker {X : ι → E} {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) :
    Submodule.span R (Set.range X) ⊔ LinearMap.range S = ⊤ :=
  (Submodule.isCompl_span_range_range_of_span_eq_ker hker hdS).sup_eq_top

/-- Trivial-intersection form of `PaperLib.Submodule.isCompl_span_range_range_of_span_eq_ker`: when
$\mathrm{span}_R(\mathrm{im}(X)) = \ker(D)$ and $D \circ S = \mathrm{id}_B$, one has
$\mathrm{span}_R(\mathrm{im}(X)) \sqcap \mathrm{im}(S) = \bot$. -/
theorem Submodule.span_range_inf_range_eq_bot_of_span_eq_ker {X : ι → E} {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) :
    Submodule.span R (Set.range X) ⊓ LinearMap.range S = ⊥ :=
  (Submodule.isCompl_span_range_range_of_span_eq_ker hker hdS).inf_eq_bot

namespace LinearIndependent

/-- Subtracting the section projection $S(D(e))$ from any $e \in E$ lands in
$\ker(D) = \mathrm{span}_R(\mathrm{im}(X))$. -/
theorem sub_section_mem_span_of_span_eq_ker {X : ι → E} {S : B →ₗ[R] E} {D : E →ₗ[R] B}
    (hker : Submodule.span R (Set.range X) = LinearMap.ker D) (hdS : ∀ b, D (S b) = b) (e : E) :
    e - S (D e) ∈ Submodule.span R (Set.range X) := by
  rw [hker, LinearMap.mem_ker, map_sub, hdS, sub_self]

/-- Explicit $R$-linear isomorphism $((ι →₀ R) × B) ≃ₗ[R] E$ associated to an $R$-linearly
independent family $X : \iota \to E$ spanning $\ker(D)$ and an $R$-linear section $S : B \to E$ of
$D : E \to B$, with forward map `(Finsupp.linearCombination R X).coprod S` and explicit inverse
`e ↦ (hX.repr ⟨e - S (D e), ...⟩, D e)`. -/
noncomputable def coprodSectionEquiv {X : ι → E} (hX : LinearIndependent R X) {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) :
    ((ι →₀ R) × B) ≃ₗ[R] E where
  toLinearMap := (Finsupp.linearCombination R X).coprod S
  invFun e := (hX.repr ⟨e - S (D e), sub_section_mem_span_of_span_eq_ker hker hdS e⟩, D e)
  left_inv := by
    rintro ⟨c, b⟩
    have hdX : ∀ i, D (X i) = 0 := fun i ↦
      LinearMap.mem_ker.mp (hker ▸ Submodule.subset_span (Set.mem_range_self i))
    have hDc : D (Finsupp.linearCombination R X c) = 0 :=
      Submodule.span_range_le_ker hdX
        (Finsupp.range_linearCombination R (v := X) ▸ LinearMap.mem_range_self _ c)
    have hD : D (Finsupp.linearCombination R X c + S b) = b := by
      rw [map_add, hDc, zero_add, hdS]
    ext1
    · apply hX.repr_eq
      simp [hD]
    · simpa using hD
  right_inv e := by
    simp [LinearMap.coprod_apply]

/-- Explicit characterization of the underlying linear map of
`PaperLib.LinearIndependent.coprodSectionEquiv`. -/
theorem coprodSectionEquiv_def {X : ι → E} (hX : LinearIndependent R X) {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) :
    (coprodSectionEquiv hX hker hdS).toLinearMap =
      (Finsupp.linearCombination R X).coprod S := by
  rfl

/-- Forward evaluation of `PaperLib.LinearIndependent.coprodSectionEquiv` maps `(c, b)` to
`Finsupp.linearCombination R X c + S b`. -/
@[simp, grind =]
theorem coprodSectionEquiv_apply {X : ι → E} (hX : LinearIndependent R X) {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) (cb : (ι →₀ R) × B) :
    coprodSectionEquiv hX hker hdS cb = Finsupp.linearCombination R X cb.1 + S cb.2 := by
  rfl

/-- Inverse evaluation of `PaperLib.LinearIndependent.coprodSectionEquiv` extracts the
`X`-coordinates of `e - S (D e)` together with `D e`. -/
@[simp, grind =]
theorem coprodSectionEquiv_symm_apply {X : ι → E} (hX : LinearIndependent R X) {S : B →ₗ[R] E}
    {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) (e : E) :
    (coprodSectionEquiv hX hker hdS).symm e =
      (hX.repr ⟨e - S (D e), sub_section_mem_span_of_span_eq_ker hker hdS e⟩, D e) := by
  rfl

/-- Finite-index counterpart of `PaperLib.LinearIndependent.coprodSectionEquiv`: when $\iota$ is a
`Fintype`, an $R$-linearly independent family $X : \iota \to E$ spanning $\ker(D)$ and an $R$-linear
section $S : B \to E$ of $D : E \to B$ induce an explicit $R$-linear isomorphism
`((ι → R) × B) ≃ₗ[R] E` sending $(a, b)$ to $\sum_{i \in \iota} a_i \cdot X_i + S(b)$. -/
noncomputable def fintypeCoprodSectionEquiv [Fintype ι] {X : ι → E} (hX : LinearIndependent R X)
    {S : B →ₗ[R] E} {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) :
    ((ι → R) × B) ≃ₗ[R] E :=
  (((Finsupp.linearEquivFunOnFinite R R ι).symm.prodCongr (LinearEquiv.refl R B)).trans
    (coprodSectionEquiv hX hker hdS))

/-- Explicit definition of `PaperLib.LinearIndependent.fintypeCoprodSectionEquiv` as the
precomposition of `PaperLib.LinearIndependent.coprodSectionEquiv` with
`(Finsupp.linearEquivFunOnFinite R R ι).symm × id_B`. -/
theorem fintypeCoprodSectionEquiv_def [Fintype ι] {X : ι → E} (hX : LinearIndependent R X)
    {S : B →ₗ[R] E} {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) :
    fintypeCoprodSectionEquiv hX hker hdS =
      (((Finsupp.linearEquivFunOnFinite R R ι).symm.prodCongr (LinearEquiv.refl R B)).trans
        (coprodSectionEquiv hX hker hdS)) := by
  rfl

/-- Forward evaluation of `PaperLib.LinearIndependent.fintypeCoprodSectionEquiv` maps `(a, b)` to
`∑ i, a i • X i + S b`. -/
@[simp, grind =]
theorem fintypeCoprodSectionEquiv_apply [Fintype ι] {X : ι → E} (hX : LinearIndependent R X)
    {S : B →ₗ[R] E} {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) (ab : (ι → R) × B) :
    fintypeCoprodSectionEquiv hX hker hdS ab = ∑ i, ab.1 i • X i + S ab.2 := by
  simp [fintypeCoprodSectionEquiv, coprodSectionEquiv,
    Finsupp.linearCombination_eq_fintype_linearCombination_apply, Fintype.linearCombination_apply]

/-- Inverse evaluation of `PaperLib.LinearIndependent.fintypeCoprodSectionEquiv` extracts the
`ι → R` coordinates of `e - S (D e)` together with `D e`. -/
@[simp, grind =]
theorem fintypeCoprodSectionEquiv_symm_apply [Fintype ι] {X : ι → E} (hX : LinearIndependent R X)
    {S : B →ₗ[R] E} {D : E →ₗ[R] B} (hker : Submodule.span R (Set.range X) = LinearMap.ker D)
    (hdS : ∀ b, D (S b) = b) (e : E) :
    (fintypeCoprodSectionEquiv hX hker hdS).symm e =
      (Finsupp.linearEquivFunOnFinite R R ι
          (hX.repr ⟨e - S (D e), sub_section_mem_span_of_span_eq_ker hker hdS e⟩),
        D e) := by
  rfl

end LinearIndependent

end CoprodSection

/-! ### 4. Independent generating subfamilies adapted to finite index filtrations -/

section FiltrationDivisionRing

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Relative Zorn-inductive basis extension along a finite monotone index filtration: given
$s_0 \subseteq t \subseteq \iota$ on which $v : \iota \to V$ is $K$-linearly independent and a
monotone family $s : \mathrm{Fin}\,n \to \mathcal{P}(\iota)$ satisfying
$s_0 \subseteq s(i) \subseteq t$ for every $i$, there exists a subset $b \subseteq t$ extending
$s_0$ on which $v$ is $K$-linearly independent such that $\mathrm{span}_K(v(b)) =
\mathrm{span}_K(v(t))$ and $\mathrm{span}_K(v(b \cap s(i))) = \mathrm{span}_K(v(s(i)))$ for every
$i$. -/
theorem LinearIndepOn.exists_inter_span_eq_of_subset (v : ι → V) {s₀ t : Set ι}
    (hs₀ : LinearIndepOn K v s₀) (hs₀t : s₀ ⊆ t) {n : ℕ} (s : Fin n → Set ι) (hs : Monotone s)
    (hs₀s : ∀ i, s₀ ⊆ s i) (hst : ∀ i, s i ⊆ t) :
    ∃ b ⊆ t, s₀ ⊆ b ∧ LinearIndepOn K v b ∧
      Submodule.span K (v '' b) = Submodule.span K (v '' t) ∧
      ∀ i, Submodule.span K (v '' (b ∩ s i)) = Submodule.span K (v '' s i) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨b, hbt, hs₀b, hbsp, hbi⟩ := exists_linearIndepOn_extension hs₀ hs₀t
    exact ⟨b, hbt, hs₀b, hbi,
      le_antisymm (Submodule.span_mono (Set.image_mono hbt)) (Submodule.span_le.mpr hbsp),
      fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨a, has, hs₀a, hai, hasp, ha⟩ := ih (hs₀s (Fin.last n))
      (fun i ↦ s i.castSucc) (hs.comp fun _ _ h ↦ h) (fun i ↦ hs₀s i.castSucc)
      (fun i ↦ hs (Fin.le_last i.castSucc))
    obtain ⟨b, hbt, hab, hbsp, hbi⟩ :=
      exists_linearIndepOn_extension hai (has.trans (hst (Fin.last n)))
    refine ⟨b, hbt, hs₀a.trans hab, hbi,
      le_antisymm (Submodule.span_mono (Set.image_mono hbt)) (Submodule.span_le.mpr hbsp),
      fun i ↦ ?_⟩
    refine le_antisymm (Submodule.span_mono (Set.image_mono Set.inter_subset_right)) ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [← hasp]
      exact Submodule.span_mono (Set.image_mono (Set.subset_inter hab has))
    · rw [← ha j]
      exact Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_left _ hab))

/-- When $t \subseteq \iota$ is finite (or more generally whenever $b \subseteq \iota$ satisfies
`LinearIndepOn K v b` and spans $\mathrm{span}_K(v(t))$), the natural cardinality `b.ncard` equals
$\dim_K \mathrm{span}_K(v(t))$. -/
theorem LinearIndepOn.ncard_eq_finrank_span {v : ι → V} {b t : Set ι} (hb : LinearIndepOn K v b)
    (hspan : Submodule.span K (v '' b) = Submodule.span K (v '' t)) :
    b.ncard = Module.finrank K (Submodule.span K (v '' t)) := by
  rw [← hspan, finrank_span_set_eq_ncard hb.id_image, hb.injOn.ncard_image]

/-- Stage dimension formula for an independent subset $b \subseteq \iota$ adapted to a family of
index sets $s : \mathrm{Fin}\,n \to \mathcal{P}(\iota)$: for every $i$, the natural cardinality
`(b ∩ s i).ncard` equals $\dim_K \mathrm{span}_K(v(s(i)))$. -/
theorem LinearIndepOn.ncard_inter_eq_finrank_span {v : ι → V} {n : ℕ} {s : Fin n → Set ι}
    {b : Set ι} (hb : LinearIndepOn K v b)
    (hbs : ∀ i, Submodule.span K (v '' (b ∩ s i)) = Submodule.span K (v '' s i)) (i : Fin n) :
    (b ∩ s i).ncard = Module.finrank K (Submodule.span K (v '' s i)) :=
  LinearIndepOn.ncard_eq_finrank_span (hb.mono Set.inter_subset_left) (hbs i)

/-- Filtration step-increment dimension formula: when $t \subseteq \iota$ is finite, $b \subseteq t$
is $K$-linearly independent for $v$ and spans each filtration stage $s(i)$ of a monotone family
$s : \mathrm{Fin}\,n \to \mathcal{P}(\iota)$, one has
$|b \cap (s(j) \setminus s(i))| + \dim_K \mathrm{span}_K(v(s(i))) =
\dim_K \mathrm{span}_K(v(s(j)))$ whenever $i \le j$. -/
theorem LinearIndepOn.ncard_inter_sdiff_add_finrank_span {v : ι → V} {n : ℕ} {s : Fin n → Set ι}
    (hs : Monotone s) {b t : Set ι} (ht : t.Finite) (hbt : b ⊆ t) (hb : LinearIndepOn K v b)
    (hbs : ∀ i, Submodule.span K (v '' (b ∩ s i)) = Submodule.span K (v '' s i))
    {i j : Fin n} (hij : i ≤ j) :
    (b ∩ (s j \ s i)).ncard + Module.finrank K (Submodule.span K (v '' s i)) =
      Module.finrank K (Submodule.span K (v '' s j)) := by
  have hbf : b.Finite := ht.subset hbt
  rw [← LinearIndepOn.ncard_inter_eq_finrank_span hb hbs i,
    ← LinearIndepOn.ncard_inter_eq_finrank_span hb hbs j]
  have hunion : b ∩ (s j \ s i) ∪ b ∩ s i = b ∩ s j := by
    rw [← Set.inter_union_distrib_left, Set.sdiff_union_of_subset (hs hij)]
  have hdisj : Disjoint (b ∩ (s j \ s i)) (b ∩ s i) :=
    Disjoint.inter_left' b (Disjoint.inter_right' b disjoint_sdiff_self_left)
  rw [← Set.ncard_union_eq hdisj (hbf.subset Set.inter_subset_left)
    (hbf.subset Set.inter_subset_left), hunion]

/-- `Finset` counterpart of `PaperLib.LinearIndepOn.exists_inter_span_eq_of_subset`: given finite
subsets $s_0 \subseteq t$ of $\iota$ with `LinearIndepOn K v s₀` and a monotone filtration
$s : \mathrm{Fin}\,n \to \mathrm{Finset}\,\iota$ with $s_0 \subseteq s(i) \subseteq t$, there exists
a `Finset` $b \subseteq t$ containing $s_0$ on which $v$ is $K$-linearly independent and whose
intersections span $v(t)$ and every $v(s(i))$. -/
theorem LinearIndepOn.exists_finset_inter_span_eq_of_subset [DecidableEq ι] (v : ι → V)
    {s₀ t : Finset ι} (hs₀ : LinearIndepOn K v (s₀ : Set ι)) (hs₀t : s₀ ⊆ t) {n : ℕ}
    (s : Fin n → Finset ι) (hs : Monotone s) (hs₀s : ∀ i, s₀ ⊆ s i) (hst : ∀ i, s i ⊆ t) :
    ∃ b ⊆ t, s₀ ⊆ b ∧ LinearIndepOn K v (b : Set ι) ∧
      Submodule.span K (v '' (b : Set ι)) = Submodule.span K (v '' (t : Set ι)) ∧
      ∀ i, Submodule.span K (v '' ((b ∩ s i : Finset ι) : Set ι)) =
        Submodule.span K (v '' (s i : Set ι)) := by
  obtain ⟨b, hbt, hs₀b, hbi, hbsp, hbs⟩ :=
    LinearIndepOn.exists_inter_span_eq_of_subset v hs₀ (Finset.coe_subset.mpr hs₀t)
      (fun i ↦ (s i : Set ι)) (fun _ _ h ↦ Finset.coe_subset.mpr (hs h))
      (fun i ↦ Finset.coe_subset.mpr (hs₀s i)) (fun i ↦ Finset.coe_subset.mpr (hst i))
  have hbf : b.Finite := t.finite_toSet.subset hbt
  refine ⟨hbf.toFinset, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩
  · rwa [← Finset.coe_subset, Set.Finite.coe_toFinset]
  · rwa [← Finset.coe_subset, Set.Finite.coe_toFinset]
  · rwa [Set.Finite.coe_toFinset]
  · rwa [Set.Finite.coe_toFinset]
  · rw [Finset.coe_inter, Set.Finite.coe_toFinset]
    exact hbs i

/-- `Finset.card` counterpart of `PaperLib.LinearIndepOn.ncard_eq_finrank_span`. -/
theorem LinearIndepOn.card_eq_finrank_span {v : ι → V} {b t : Finset ι}
    (hb : LinearIndepOn K v (b : Set ι))
    (hspan : Submodule.span K (v '' (b : Set ι)) = Submodule.span K (v '' (t : Set ι))) :
    b.card = Module.finrank K (Submodule.span K (v '' (t : Set ι))) := by
  rw [← Set.ncard_coe_finset, LinearIndepOn.ncard_eq_finrank_span hb hspan]

/-- `Finset.card` stage dimension formula for an adapted `Finset` basis `b`. -/
theorem LinearIndepOn.card_inter_eq_finrank_span [DecidableEq ι] {v : ι → V} {n : ℕ}
    {s : Fin n → Finset ι} {b : Finset ι} (hb : LinearIndepOn K v (b : Set ι))
    (hbs : ∀ i, Submodule.span K (v '' ((b ∩ s i : Finset ι) : Set ι)) =
      Submodule.span K (v '' (s i : Set ι)))
    (i : Fin n) :
    (b ∩ s i).card = Module.finrank K (Submodule.span K (v '' (s i : Set ι))) :=
  LinearIndepOn.card_eq_finrank_span (hb.mono (by simp)) (hbs i)

/-- `Finset.card` filtration step-increment dimension formula: for a monotone family
$s : \mathrm{Fin}\,n \to \mathrm{Finset}\,\iota$ and an adapted `Finset` $b$, one has
`#(b ∩ (s j \ s i)) + finrank K (span K (v '' s i)) = finrank K (span K (v '' s j))` for $i \le j$.
-/
theorem LinearIndepOn.card_inter_sdiff_add_finrank_span [DecidableEq ι] {v : ι → V} {n : ℕ}
    {s : Fin n → Finset ι} (hs : Monotone s) {b : Finset ι} (hb : LinearIndepOn K v (b : Set ι))
    (hbs : ∀ i, Submodule.span K (v '' ((b ∩ s i : Finset ι) : Set ι)) =
      Submodule.span K (v '' (s i : Set ι)))
    {i j : Fin n} (hij : i ≤ j) :
    (b ∩ (s j \ s i)).card + Module.finrank K (Submodule.span K (v '' (s i : Set ι))) =
      Module.finrank K (Submodule.span K (v '' (s j : Set ι))) := by
  have hbs' : ∀ k, Submodule.span K (v '' ((b : Set ι) ∩ (s k : Set ι))) =
      Submodule.span K (v '' (s k : Set ι)) := by
    intro k
    simpa [Finset.coe_inter] using hbs k
  have hncard := LinearIndepOn.ncard_inter_sdiff_add_finrank_span
    (fun _ _ h ↦ Finset.coe_subset.mpr (hs h)) b.finite_toSet subset_rfl hb hbs' hij
  rwa [← Finset.coe_sdiff, ← Finset.coe_inter, Set.ncard_coe_finset] at hncard

end FiltrationDivisionRing

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2 → ℚ` and `Fin 3 → ℚ` -/

section Witnesses

/-- Concrete positive witness for `PaperLib.LinearIndepOn.comp_iff`: reindexing the standard
basis of $\mathbb{Q}^3$ along `Fin.castSucc : Fin 2 → Fin 3` yields a $\mathbb{Q}$-linearly
independent family on `{0, 1} ⊆ Fin 2`. -/
private theorem LinearIndepOn.comp_rat_fin_three :
    LinearIndepOn ℚ
      ((Pi.basisFun ℚ (Fin 3) : Fin 3 → (Fin 3 → ℚ)) ∘ Fin.castSucc)
      ({0, 1} : Set (Fin 2)) :=
  ((Pi.basisFun ℚ (Fin 3)).linearIndependent.comp Fin.castSucc
    (Fin.castSucc_injective 2)).linearIndepOn _

/-- Concrete negative witness showing that injectivity on $s$ in `PaperLib.LinearIndepOn.comp_iff`
is indispensable: reindexing the standard basis of $\mathbb{Q}^2$ along the non-injective constant
map `Fin 2 → Fin 2` destroys $\mathbb{Q}$-linear independence on `Set.univ`. -/
private theorem LinearIndepOn.not_comp_const_rat_fin_two :
    ¬ LinearIndepOn ℚ
      ((Pi.basisFun ℚ (Fin 2) : Fin 2 → (Fin 2 → ℚ)) ∘ fun _ : Fin 2 ↦ (0 : Fin 2))
      (Set.univ : Set (Fin 2)) := by
  rw [linearIndepOn_univ_iff, LinearIndependent.comp_iff]
  rintro ⟨hinj, -⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj rfl)

/-- Concrete positive witness for `PaperLib.LinearIndependent.fin_append_three`: concatenating the
three standard basis blocks $e_0$, $e_1$, $e_2$ in $\mathbb{Q}^3$ forms a $\mathbb{Q}$-linearly
independent three-block tuple. -/
private theorem LinearIndependent.fin_append_rat_fin_three :
    LinearIndependent ℚ
      (Fin.append
        (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ))
        (Fin.append
          (fun _ : Fin 1 ↦ (Pi.single (1 : Fin 3) (1 : ℚ) : Fin 3 → ℚ))
          (fun _ : Fin 1 ↦ (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ)))) := by
  have heq :
      Fin.append
        (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ))
        (Fin.append
          (fun _ : Fin 1 ↦ (Pi.single (1 : Fin 3) (1 : ℚ) : Fin 3 → ℚ))
          (fun _ : Fin 1 ↦ (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ))) =
      (Pi.basisFun ℚ (Fin 3) : Fin 3 → (Fin 3 → ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.append, Fin.addCases, Pi.basisFun_apply]
  rw [heq]
  exact (Pi.basisFun ℚ (Fin 3)).linearIndependent

/-- Concrete negative witness showing that disjointness of block spans in
`TauCeti.linearIndependent_fin_append` is indispensable: concatenating two individually
$\mathbb{Q}$-linearly independent one-vector blocks with overlapping span in $\mathbb{Q}^2$ fails to
be $\mathbb{Q}$-linearly independent. -/
private theorem LinearIndependent.not_fin_append_overlap_rat_fin_two :
    ¬ LinearIndependent ℚ
      (Fin.append
        (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))
        (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))) := by
  intro h
  have hinj := h.injective
  have heq :
      Fin.append
        (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))
        (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)) 0 =
      Fin.append
        (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))
        (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)) 1 := by
    ext j
    fin_cases j <;> simp [Fin.append, Fin.addCases]
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj heq)

/-- Concrete positive witness for `PaperLib.LinearMap.injective_coprod_linearCombination_iff` on
$E = \mathbb{Q}^3$ and $B = \mathbb{Q}$: the first two coordinate vectors lie in the kernel of the
third-coordinate projection while `LinearMap.single` provides a linear section, making the coproduct
injective. -/
private theorem LinearMap.injective_coprod_rat_fin_three :
    Function.Injective
      ((Fintype.linearCombination ℚ
          (fun i : Fin 2 ↦ (Pi.single i.castSucc (1 : ℚ) : Fin 3 → ℚ))).coprod
        (LinearMap.single ℚ (fun _ : Fin 3 ↦ ℚ) 2)) := by
  refine (LinearMap.injective_coprod_linearCombination_iff (D := LinearMap.proj (2 : Fin 3))
    ?_ ?_).mpr ?_
  · intro i
    fin_cases i <;> simp
  · intro b
    simp
  · convert (Pi.basisFun ℚ (Fin 3)).linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 2)
      with i
    simp [Pi.basisFun_apply]

/-- Concrete negative witness for `PaperLib.LinearMap.injective_coprod_linearCombination_iff` on
$E = \mathbb{Q}^3$ and $B = \mathbb{Q}$: when the kernel family $X : \mathrm{Fin}\,2 \to
\mathbb{Q}^3$ is linearly dependent, the coproduct fails to be injective even though $D$ annihilates
$X$ and retracts $S$. -/
private theorem LinearMap.not_injective_coprod_dependent_rat_fin_three :
    ¬ Function.Injective
      ((Fintype.linearCombination ℚ
          (fun _ : Fin 2 ↦ (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ))).coprod
        (LinearMap.single ℚ (fun _ : Fin 3 ↦ ℚ) 2)) := by
  rw [LinearMap.injective_coprod_linearCombination_iff (D := LinearMap.proj (2 : Fin 3))
    (fun _ ↦ by simp) (fun _ ↦ by simp)]
  intro hX
  exact (by decide : (0 : Fin 2) ≠ 1) (hX.injective rfl)

/-- Concrete non-vacuity witness for `PaperLib.LinearIndepOn.exists_inter_span_eq_of_subset` and
`PaperLib.LinearIndepOn.ncard_inter_sdiff_add_finrank_span` on $\mathbb{Q}^3$ with initial seed
$s_0 = \{0\}$ and two-stage filtration $s(0) = \{0, 1\} \subseteq s(1) = \mathrm{univ}$. -/
private theorem LinearIndepOn.exists_adapted_basis_rat_fin_three :
    ∃ b ⊆ (Set.univ : Set (Fin 3)),
      ({0} : Set (Fin 3)) ⊆ b ∧
      LinearIndepOn ℚ (Pi.basisFun ℚ (Fin 3)) b ∧
      b.ncard = 3 ∧
      ∀ i : Fin 2,
        (b ∩ (if i = 0 then ({0, 1} : Set (Fin 3)) else Set.univ)).ncard =
          if i = 0 then 2 else 3 := by
  refine ⟨Set.univ, subset_rfl, Set.subset_univ _, ?_, ?_, ?_⟩
  · rw [linearIndepOn_univ_iff]
    exact (Pi.basisFun ℚ (Fin 3)).linearIndependent
  · simp [Set.ncard_univ]
  · intro i
    fin_cases i
    · simp [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
    · simp [Set.ncard_univ]

end Witnesses

end PaperLib
