module

public import Mathlib.Algebra.GradedMonoid
public import TauCeti.Algebra.DirectSum.Component

import TauCeti.Algebra.DirectSum.Internal

/-!
# Homogeneous Submodules and Component Projections

Given an internal direct-sum decomposition of a module `M` over a semiring `R` into submodules
`ℳ : ι → Submodule R M`, the component projections
`TauCeti.homogeneousComponent ℳ i : Module.End R M` form a pairwise commuting family of orthogonal
idempotents whose images recover `ℳ i`, whose
kernels equal the sum of the complementary pieces `⨆ j ≠ i, ℳ j`, and which sum over finite
support (or over a finite index type) to the identity on `M`.

We also establish the complete-lattice closure properties (`⊥`, `⊤`, `⊓`, `⊔`, `⨅`, `⨆`, `sInf`,
`sSup`) and homogeneous-span closure of `DirectSum.SetLike.IsHomogeneous` on submodules—noting that
lattice closure holds for `S`-submodules over any semiring `S` acting on `M` with no compatibility
between `S` and the additive decomposition `ℳ`—together with functoriality under degree-compatible
linear maps (`Submodule.isHomogeneous_map` and `Submodule.isHomogeneous_comap`), equivalent
characterizations (`Submodule.isHomogeneous_tfae`), and concrete positive and negative witnesses on
`ℤ × ℤ`.

## Main declarations

* `DirectSum.range_homogeneousComponent`: the range of the `i`-th component projection is `ℳ i`.
* `DirectSum.ker_homogeneousComponent`: the kernel of the `i`-th component projection is
  `⨆ j ≠ i, ℳ j`.
* `DirectSum.commute_homogeneousComponent`: any two component projections commute in
  `Module.End R M`.
* `DirectSum.sum_support_homogeneousComponent`: every element is the sum of its nonzero homogeneous
  component projections.
* `DirectSum.sum_homogeneousComponent_eq_id`: over a `Fintype` index type, the component
  projections sum to `LinearMap.id`.
* `DirectSum.sum_homogeneousComponent_apply`: pointwise completeness of component projections over
  a `Fintype` index type.
* `Submodule.isHomogeneous_bot`, `Submodule.isHomogeneous_top`, `Submodule.IsHomogeneous.inf`,
  `Submodule.IsHomogeneous.sup`, `Submodule.isHomogeneous_iInf`, `Submodule.isHomogeneous_iSup`,
  `Submodule.isHomogeneous_sInf`, `Submodule.isHomogeneous_sSup`: complete-lattice closure of
  homogeneous submodules over an arbitrary scalar semiring.
* `Submodule.isHomogeneous_span`: the submodule spanned by a set of homogeneous elements is
  homogeneous.
* `Submodule.isHomogeneous_map`, `Submodule.isHomogeneous_comap`: pushforward and injective-degree
  pullback of homogeneous submodules along degree-compatible linear maps.
* `Submodule.isHomogeneous_iff_mapsTo_homogeneousComponent`,
  `Submodule.isHomogeneous_iff_map_homogeneousComponent_le`,
  `Submodule.isHomogeneous_iff_iSup_inf_eq`,
  `Submodule.isHomogeneous_iff_exists_span_isHomogeneousElem`,
  `Submodule.isHomogeneous_tfae`: equivalent characterizations of homogeneous submodules.
* `DirectSum.instDecompositionCondRangeInlInr`, `DirectSum.coe_decompose_cond_inl_inr_true`,
  `DirectSum.coe_decompose_cond_inl_inr_false`: canonical `Bool`-indexed internal direct-sum
  decomposition of `M × N` into `LinearMap.range (LinearMap.inl R M N)` and
  `LinearMap.range (LinearMap.inr R M N)`.
* `Submodule.exists_nontrivial_isHomogeneous_prod_int`,
  `Submodule.exists_not_isHomogeneous_prod_int`: non-vacuity and non-tautology witnesses on
  `ℤ × ℤ`.
-/

public section

open scoped DirectSum

namespace DirectSum

section ComponentAlgebra

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- The image of the `i`-th homogeneous component projection is the `i`-th summand `ℳ i`. -/
@[simp]
theorem range_homogeneousComponent (i : ι) :
    LinearMap.range (TauCeti.homogeneousComponent ℳ i) = ℳ i := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact TauCeti.homogeneousComponent_mem ℳ i x
  · intro x hx
    exact ⟨x, TauCeti.homogeneousComponent_apply_of_mem ℳ hx⟩

/-- The kernel of the `i`-th homogeneous component projection is the supremum of all summands of
index `j ≠ i`. -/
@[simp]
theorem ker_homogeneousComponent (i : ι) :
    LinearMap.ker (TauCeti.homogeneousComponent ℳ i) = ⨆ j ≠ i, ℳ j := by
  apply le_antisymm
  · intro x hx
    classical
    have hxi : DirectSum.decompose ℳ x i = 0 := by
      apply Subtype.ext
      simpa only [LinearMap.mem_ker, TauCeti.homogeneousComponent_apply, ZeroMemClass.coe_zero]
        using hx
    rw [← sum_support_decompose ℳ x]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hji : j ≠ i := by
      rintro rfl
      exact (DFinsupp.mem_support_toFun _ _).mp hj hxi
    exact le_iSup₂ (f := fun k (_ : k ≠ i) ↦ ℳ k) j hji (decompose ℳ x j).property
  · exact iSup₂_le fun j hj x hx ↦
      LinearMap.mem_ker.mpr (TauCeti.homogeneousComponent_apply_of_mem_ne ℳ hx hj)

/-- Any two homogeneous component projections commute as endomorphisms of `M`. -/
theorem commute_homogeneousComponent (i j : ι) :
    Commute (TauCeti.homogeneousComponent ℳ i) (TauCeti.homogeneousComponent ℳ j) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  obtain rfl | hij := eq_or_ne i j
  · rfl
  · rw [TauCeti.homogeneousComponent_comp_of_ne ℳ hij,
      TauCeti.homogeneousComponent_comp_of_ne ℳ hij.symm]

/-- Every element `x : M` is the sum of its homogeneous component projections over the support of
`DirectSum.decompose ℳ x`. -/
theorem sum_support_homogeneousComponent [∀ i (a : ℳ i), Decidable (a ≠ 0)] (x : M) :
    ∑ i ∈ (decompose ℳ x).support, TauCeti.homogeneousComponent ℳ i x = x := by
  simp only [TauCeti.homogeneousComponent_apply]
  exact sum_support_decompose ℳ x

/-- Over a finite index type, evaluating the sum of all homogeneous component projections at `x`
recovers `x`. -/
theorem sum_homogeneousComponent_apply [Fintype ι] (x : M) :
    ∑ i : ι, TauCeti.homogeneousComponent ℳ i x = x := by
  classical
  conv_rhs => rw [← sum_support_homogeneousComponent ℳ x]
  symm
  refine Finset.sum_subset (Finset.subset_univ (decompose ℳ x).support) fun i _ hi ↦ ?_
  rw [TauCeti.homogeneousComponent_apply]
  have hi0 : decompose ℳ x i = 0 := DFinsupp.notMem_support_iff.mp hi
  exact congrArg (fun z : ℳ i ↦ (z : M)) hi0

/-- Over a finite index type, the homogeneous component projections sum to the identity
endomorphism of `M`. -/
@[simp]
theorem sum_homogeneousComponent_eq_id [Fintype ι] :
    ∑ i : ι, TauCeti.homogeneousComponent ℳ i = LinearMap.id := by
  ext x
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using sum_homogeneousComponent_apply ℳ x

end ComponentAlgebra

section ProdDecomposition

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A binary product `M × N` of `R`-modules decomposes internally over `Bool` into
`LinearMap.range (LinearMap.inl R M N)` (at `true`) and `LinearMap.range (LinearMap.inr R M N)`
(at `false`). -/
instance instDecompositionCondRangeInlInr :
    Decomposition fun b : Bool ↦
      cond b (LinearMap.range (LinearMap.inl R M N)) (LinearMap.range (LinearMap.inr R M N)) :=
  let ℳ : Bool → Submodule R (M × N) := fun b ↦
    cond b (LinearMap.range (LinearMap.inl R M N)) (LinearMap.range (LinearMap.inr R M N))
  Decomposition.ofLinearMap ℳ
    (lof R Bool (fun b ↦ ℳ b) true ∘ₗ (LinearMap.inl R M N).rangeRestrict ∘ₗ LinearMap.fst R M N +
      lof R Bool (fun b ↦ ℳ b) false ∘ₗ (LinearMap.inr R M N).rangeRestrict ∘ₗ LinearMap.snd R M N)
    (by
      ext x <;> simp [ℳ])
    (DirectSum.linearMap_ext R fun b ↦ by
      cases b <;>
        exact LinearMap.ext fun ⟨_, x, rfl⟩ ↦ DirectSum.ext fun c ↦ Subtype.ext <| by
          cases c <;> simp [ℳ, lof_eq_of, of_eq_of_ne])

/-- The `true`-component of the `Bool`-indexed decomposition of `M × N` projects onto `(x.1, 0)`. -/
@[simp]
theorem coe_decompose_cond_inl_inr_true (x : M × N) :
    (decompose (fun b : Bool ↦
      cond b (LinearMap.range (LinearMap.inl R M N))
        (LinearMap.range (LinearMap.inr R M N))) x true : M × N) = (x.1, 0) := by
  let ℳ : Bool → Submodule R (M × N) := fun b ↦
    cond b (LinearMap.range (LinearMap.inl R M N)) (LinearMap.range (LinearMap.inr R M N))
  have hx : x = LinearMap.inl R M N x.1 + LinearMap.inr R M N x.2 := by ext <;> simp
  conv_lhs => rw [hx]
  rw [decompose_add, add_apply, AddMemClass.coe_add,
    decompose_of_mem_same ℳ (show LinearMap.inl R M N x.1 ∈ ℳ true from ⟨x.1, rfl⟩),
    decompose_of_mem_ne ℳ (show LinearMap.inr R M N x.2 ∈ ℳ false from ⟨x.2, rfl⟩)
      Bool.false_ne_true]
  simp

/-- The `false`-component of the `Bool`-indexed decomposition of `M × N` projects onto
`(0, x.2)`. -/
@[simp]
theorem coe_decompose_cond_inl_inr_false (x : M × N) :
    (decompose (fun b : Bool ↦
      cond b (LinearMap.range (LinearMap.inl R M N))
        (LinearMap.range (LinearMap.inr R M N))) x false : M × N) = (0, x.2) := by
  let ℳ : Bool → Submodule R (M × N) := fun b ↦
    cond b (LinearMap.range (LinearMap.inl R M N)) (LinearMap.range (LinearMap.inr R M N))
  have hx : x = LinearMap.inl R M N x.1 + LinearMap.inr R M N x.2 := by ext <;> simp
  conv_lhs => rw [hx]
  rw [decompose_add, add_apply, AddMemClass.coe_add,
    decompose_of_mem_ne ℳ (show LinearMap.inl R M N x.1 ∈ ℳ true from ⟨x.1, rfl⟩)
      Bool.false_ne_true.symm,
    decompose_of_mem_same ℳ (show LinearMap.inr R M N x.2 ∈ ℳ false from ⟨x.2, rfl⟩)]
  simp

end ProdDecomposition

end DirectSum

namespace Submodule

section Lattice

variable {S M ι σ : Type*} [Semiring S] [AddCommMonoid M] [Module S M] [DecidableEq ι]
  [SetLike σ M] [AddSubmonoidClass σ M]

section BotTop

variable (ℳ : ι → σ) [DirectSum.Decomposition ℳ]

/-- The zero `S`-submodule `⊥` is homogeneous with respect to any additive decomposition of `M`. -/
@[simp]
theorem isHomogeneous_bot : DirectSum.SetLike.IsHomogeneous ℳ (⊥ : Submodule S M) := by
  intro i x hx
  rw [Submodule.mem_bot] at hx ⊢
  simp [hx]

/-- The improper `S`-submodule `⊤` is homogeneous with respect to any additive decomposition of
`M`. -/
@[simp]
theorem isHomogeneous_top : DirectSum.SetLike.IsHomogeneous ℳ (⊤ : Submodule S M) :=
  fun _ _ _ ↦ Submodule.mem_top

end BotTop

section Closure

variable {ℳ : ι → σ} [DirectSum.Decomposition ℳ]

/-- The intersection of two homogeneous `S`-submodules is homogeneous. -/
theorem IsHomogeneous.inf {U V : Submodule S M}
    (hU : DirectSum.SetLike.IsHomogeneous ℳ U) (hV : DirectSum.SetLike.IsHomogeneous ℳ V) :
    DirectSum.SetLike.IsHomogeneous ℳ (U ⊓ V) :=
  fun i _ hx ↦ ⟨hU i hx.1, hV i hx.2⟩

/-- The sum `U ⊔ V` of two homogeneous `S`-submodules is homogeneous, requiring no compatibility
between the `S`-action and the additive decomposition `ℳ`. -/
theorem IsHomogeneous.sup {U V : Submodule S M}
    (hU : DirectSum.SetLike.IsHomogeneous ℳ U) (hV : DirectSum.SetLike.IsHomogeneous ℳ V) :
    DirectSum.SetLike.IsHomogeneous ℳ (U ⊔ V) := by
  intro i w hw
  rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
  simpa only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add] using
    Submodule.add_mem_sup (hU i hu) (hV i hv)

/-- An indexed infimum of homogeneous `S`-submodules is homogeneous. -/
theorem isHomogeneous_iInf {α : Sort*} {U : α → Submodule S M}
    (hU : ∀ a, DirectSum.SetLike.IsHomogeneous ℳ (U a)) :
    DirectSum.SetLike.IsHomogeneous ℳ (⨅ a, U a) := by
  intro i x hx
  rw [Submodule.mem_iInf] at hx ⊢
  exact fun a ↦ hU a i (hx a)

/-- An indexed supremum of homogeneous `S`-submodules is homogeneous, requiring no compatibility
between the `S`-action and the additive decomposition `ℳ`. -/
theorem isHomogeneous_iSup {α : Sort*} {U : α → Submodule S M}
    (hU : ∀ a, DirectSum.SetLike.IsHomogeneous ℳ (U a)) :
    DirectSum.SetLike.IsHomogeneous ℳ (⨆ a, U a) := by
  intro i w hw
  refine Submodule.iSup_induction U
    (motive := fun x ↦ (DirectSum.decompose ℳ x i : M) ∈ ⨆ a, U a) hw
    (fun a x hx ↦ Submodule.mem_iSup_of_mem a (hU a i hx)) (by simp)
    (fun _ _ ihx ihy ↦ ?_)
  simpa only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add] using
    Submodule.add_mem (⨆ a, U a) ihx ihy

/-- The infimum `sInf ℐ` of a set of homogeneous `S`-submodules is homogeneous. -/
theorem isHomogeneous_sInf {ℐ : Set (Submodule S M)}
    (hℐ : ∀ U ∈ ℐ, DirectSum.SetLike.IsHomogeneous ℳ U) :
    DirectSum.SetLike.IsHomogeneous ℳ (sInf ℐ) := by
  rw [sInf_eq_iInf]
  exact isHomogeneous_iInf fun U ↦ isHomogeneous_iInf (hℐ U)

/-- The supremum `sSup ℐ` of a set of homogeneous `S`-submodules is homogeneous. -/
theorem isHomogeneous_sSup {ℐ : Set (Submodule S M)}
    (hℐ : ∀ U ∈ ℐ, DirectSum.SetLike.IsHomogeneous ℳ U) :
    DirectSum.SetLike.IsHomogeneous ℳ (sSup ℐ) := by
  rw [sSup_eq_iSup]
  exact isHomogeneous_iSup fun U ↦ isHomogeneous_iSup (hℐ U)

end Closure

end Lattice

section Span

variable {S M ι : Type*} [Semiring S] [AddCommMonoid M] [Module S M] [DecidableEq ι]
  {ℳ : ι → Submodule S M} [DirectSum.Decomposition ℳ]

/-- The `S`-submodule spanned by a set `X` of homogeneous elements of an `S`-submodule
decomposition `ℳ` is homogeneous. -/
theorem isHomogeneous_span {X : Set M} (hX : ∀ x ∈ X, SetLike.IsHomogeneousElem ℳ x) :
    DirectSum.SetLike.IsHomogeneous ℳ (Submodule.span S X) := by
  intro j w hw
  refine Submodule.span_induction
    (p := fun x _ ↦ (DirectSum.decompose ℳ x j : M) ∈ Submodule.span S X)
    (fun x hx ↦ ?_) (by simp) (fun x y _ _ ihx ihy ↦ ?_) (fun s x _ ih ↦ ?_) hw
  · obtain ⟨i, hi⟩ := hX x hx
    obtain rfl | hij := eq_or_ne i j
    · rw [DirectSum.decompose_of_mem_same ℳ hi]
      exact Submodule.subset_span hx
    · rw [DirectSum.decompose_of_mem_ne ℳ hi hij]
      exact zero_mem _
  · simpa only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add] using
      Submodule.add_mem (Submodule.span S X) ihx ihy
  · simpa only [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul] using
      Submodule.smul_mem _ s ih

end Span

section Functorial

variable {S M N ι κ σ τ : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
  [AddCommMonoid N] [Module S N] [DecidableEq ι] [DecidableEq κ]
  [SetLike σ M] [AddSubmonoidClass σ M] [SetLike τ N] [AddSubmonoidClass τ N]
  {ℳ : ι → σ} [DirectSum.Decomposition ℳ] {𝒩 : κ → τ} [DirectSum.Decomposition 𝒩]

/-- Pushforward of a homogeneous `S`-submodule along an `S`-linear map `f` sending each piece `ℳ i`
into `𝒩 (g i)`, with no injectivity requirement on `g`. -/
theorem isHomogeneous_map {f : M →ₗ[S] N} {g : ι → κ} {U : Submodule S M}
    (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 (g i)) (hU : DirectSum.SetLike.IsHomogeneous ℳ U) :
    DirectSum.SetLike.IsHomogeneous 𝒩 (U.map f) := by
  classical
  rintro k _ ⟨u, hu, rfl⟩
  have hsum := DirectSum.decompose_map_eq_sum ℳ 𝒩 f.toAddMonoidHom g hf u k
  simp only [LinearMap.toAddMonoidHom_coe] at hsum
  rw [hsum]
  exact sum_mem fun i _ ↦ Submodule.mem_map_of_mem (hU i hu)

/-- Pullback of a homogeneous `S`-submodule along an `S`-linear map `f` sending each piece `ℳ i`
into `𝒩 (g i)` for an injective degree map `g`. -/
theorem isHomogeneous_comap {f : M →ₗ[S] N} {g : ι → κ} {V : Submodule S N}
    (hg : Function.Injective g) (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 (g i))
    (hV : DirectSum.SetLike.IsHomogeneous 𝒩 V) :
    DirectSum.SetLike.IsHomogeneous ℳ (V.comap f) := by
  intro i u hu
  rw [Submodule.mem_comap] at hu ⊢
  have hshift := DirectSum.map_decompose_shift ℳ 𝒩 f.toAddMonoidHom g hg hf i u
  simp only [LinearMap.toAddMonoidHom_coe] at hshift
  rw [hshift]
  exact hV (g i) hu

end Functorial

section Characterizations

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

private theorem exists_span_isHomogeneousElem_of_iSup_inf_eq (ℳ : ι → Submodule R M)
    (U : Submodule R M) (h : (⨆ i, U ⊓ ℳ i) = U) :
    ∃ X : Set M, (∀ x ∈ X, SetLike.IsHomogeneousElem ℳ x) ∧ Submodule.span R X = U := by
  refine ⟨⋃ i, ((U ⊓ ℳ i : Submodule R M) : Set M), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hxi.2⟩
  · rw [Submodule.span_iUnion]
    simpa only [Submodule.span_eq] using h

variable [DecidableEq ι] (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] (U : Submodule R M)

/-- A submodule `U` is homogeneous if and only if every component projection maps `U` into `U`. -/
theorem isHomogeneous_iff_mapsTo_homogeneousComponent :
    DirectSum.SetLike.IsHomogeneous ℳ U ↔
      ∀ i, Set.MapsTo (TauCeti.homogeneousComponent ℳ i) U U := by
  simp only [DirectSum.SetLike.IsHomogeneous, Set.MapsTo, SetLike.mem_coe,
    TauCeti.homogeneousComponent_apply]

/-- A submodule `U` is homogeneous if and only if its submodule image under every component
projection is contained in `U`. -/
theorem isHomogeneous_iff_map_homogeneousComponent_le :
    DirectSum.SetLike.IsHomogeneous ℳ U ↔
      ∀ i, U.map (TauCeti.homogeneousComponent ℳ i) ≤ U := by
  rw [isHomogeneous_iff_mapsTo_homogeneousComponent]
  exact forall_congr' fun i ↦
    ⟨by rintro h _ ⟨x, hx, rfl⟩; exact h hx, fun h x hx ↦ h (mem_map_of_mem hx)⟩

private theorem iSup_inf_eq_of_isHomogeneous (hU : DirectSum.SetLike.IsHomogeneous ℳ U) :
    (⨆ i, U ⊓ ℳ i) = U := by
  refine le_antisymm (iSup_le fun _ ↦ inf_le_left) fun u hu ↦ ?_
  classical
  rw [← DirectSum.sum_support_decompose ℳ u]
  exact sum_mem fun i _ ↦ mem_iSup_of_mem i ⟨hU i hu, (DirectSum.decompose ℳ u i).property⟩

/-- A submodule `U` is homogeneous if and only if it equals the supremum of its intersections with
the summands `ℳ i`. -/
theorem isHomogeneous_iff_iSup_inf_eq :
    DirectSum.SetLike.IsHomogeneous ℳ U ↔ (⨆ i, U ⊓ ℳ i) = U :=
  ⟨iSup_inf_eq_of_isHomogeneous ℳ U, fun h ↦ by
    obtain ⟨X, hX, rfl⟩ := exists_span_isHomogeneousElem_of_iSup_inf_eq ℳ U h
    exact isHomogeneous_span hX⟩

/-- A submodule `U` is homogeneous if and only if it is spanned over `R` by a set of homogeneous
elements. -/
theorem isHomogeneous_iff_exists_span_isHomogeneousElem :
    DirectSum.SetLike.IsHomogeneous ℳ U ↔
      ∃ X : Set M, (∀ x ∈ X, SetLike.IsHomogeneousElem ℳ x) ∧ Submodule.span R X = U :=
  ⟨fun hU ↦ exists_span_isHomogeneousElem_of_iSup_inf_eq ℳ U (iSup_inf_eq_of_isHomogeneous ℳ U hU),
   fun ⟨_, hX, hspan⟩ ↦ hspan ▸ isHomogeneous_span hX⟩

/-- Equivalent characterizations of homogeneity for an `R`-submodule `U` of an internally
decomposed `R`-module `M`. -/
theorem isHomogeneous_tfae :
    List.TFAE
      [DirectSum.SetLike.IsHomogeneous ℳ U,
       ∀ i, Set.MapsTo (TauCeti.homogeneousComponent ℳ i) U U,
       ∀ i, U.map (TauCeti.homogeneousComponent ℳ i) ≤ U,
       (⨆ i, U ⊓ ℳ i) = U,
       ∃ X : Set M, (∀ x ∈ X, SetLike.IsHomogeneousElem ℳ x) ∧ Submodule.span R X = U] := by
  tfae_have 1 ↔ 2 := isHomogeneous_iff_mapsTo_homogeneousComponent ℳ U
  tfae_have 1 ↔ 3 := isHomogeneous_iff_map_homogeneousComponent_le ℳ U
  tfae_have 1 ↔ 4 := isHomogeneous_iff_iSup_inf_eq ℳ U
  tfae_have 1 ↔ 5 := isHomogeneous_iff_exists_span_isHomogeneousElem ℳ U
  tfae_finish

end Characterizations

section Witnesses

/-- On `ℤ × ℤ` decomposed along `Bool` into `ℤ × {0}` and `{0} × ℤ`, there exists a proper nonzero
homogeneous `ℤ`-submodule (namely `LinearMap.range (LinearMap.inl ℤ ℤ ℤ)`). -/
theorem exists_nontrivial_isHomogeneous_prod_int :
    ∃ U : Submodule ℤ (ℤ × ℤ),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧
        DirectSum.SetLike.IsHomogeneous
          (fun b : Bool ↦
            cond b (LinearMap.range (LinearMap.inl ℤ ℤ ℤ))
              (LinearMap.range (LinearMap.inr ℤ ℤ ℤ))) U := by
  refine ⟨LinearMap.range (LinearMap.inl ℤ ℤ ℤ), ?_, ?_, ?_⟩
  · intro hbot
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ LinearMap.range (LinearMap.inl ℤ ℤ ℤ) := ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · intro htop
    have hmem : ((0 : ℤ), (1 : ℤ)) ∈ (⊤ : Submodule ℤ (ℤ × ℤ)) := Submodule.mem_top
    rw [← htop] at hmem
    rcases hmem with ⟨a, ha⟩
    exact zero_ne_one (congrArg Prod.snd ha)
  · rintro (_ | _) _ ⟨a, rfl⟩
    · rw [DirectSum.coe_decompose_cond_inl_inr_false]
      exact Submodule.zero_mem _
    · rw [DirectSum.coe_decompose_cond_inl_inr_true]
      exact ⟨a, rfl⟩

/-- On `ℤ × ℤ` decomposed along `Bool` into `ℤ × {0}` and `{0} × ℤ`, the diagonal submodule
`Submodule.span ℤ {(1, 1)}` is not homogeneous. -/
theorem exists_not_isHomogeneous_prod_int :
    ∃ U : Submodule ℤ (ℤ × ℤ),
      ¬ DirectSum.SetLike.IsHomogeneous
          (fun b : Bool ↦
            cond b (LinearMap.range (LinearMap.inl ℤ ℤ ℤ))
              (LinearMap.range (LinearMap.inr ℤ ℤ ℤ))) U := by
  refine ⟨Submodule.span ℤ {((1 : ℤ), (1 : ℤ))}, fun h ↦ ?_⟩
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ Submodule.span ℤ {((1 : ℤ), (1 : ℤ))} := by
    simpa only [DirectSum.coe_decompose_cond_inl_inr_true] using
      h true (Submodule.subset_span rfl)
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨k, hk⟩
  have hk1 : k = 1 := by simpa using congrArg Prod.fst hk
  have hk0 : k = 0 := by simpa using congrArg Prod.snd hk
  exact one_ne_zero (hk1.symm.trans hk0)

end Witnesses

end Submodule
