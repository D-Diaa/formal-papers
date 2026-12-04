module

public import PaperLib.Algebra.DirectSum.Homogeneous
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

import PaperLib.Algebra.DirectSum.HomogeneousExtend
import TauCeti.LinearAlgebra.DirectSum.Complement
import TauCeti.LinearAlgebra.LinearMap.EqOn

/-!
# Homogeneous Submodule Complements, Degree-Preserving Projections, and Direct-Sum Duals

Let `R` be a semiring and `ι` an arbitrary index type with no additive or multiplicative structure
assumed on `ι`. Given an internal direct-sum decomposition `ℳ : ι → Submodule R M` of a left
`R`-module `M`, this module develops three foundational topics under standard Lean axioms:

1. **Degreewise lattice complementarity of homogeneous submodules**: for homogeneous submodules
   `U, W : Submodule R M`, disjointness (`Disjoint U W`), codisjointness (`Codisjoint U W`), and
   lattice complementarity (`IsCompl U W`) in `Submodule R M` are each equivalent to the
   corresponding condition on the pulled-back degree-`i` pieces `U.comap (ℳ i).subtype` and
   `W.comap (ℳ i).subtype` inside `Submodule R (ℳ i)` for every `i : ι` (with disjointness also
   characterized via ambient intersections `U ⊓ ℳ i` and `W ⊓ ℳ i`). A sharpness counterexample
   on `ℤ × ℤ` (`PaperLib.Submodule.exists_isCompl_not_codisjoint_comap_prod_int`) exhibits a
   homogeneous submodule and an inhomogeneous complement whose degree-`false` preimages are both `⊥`
   and fail `Codisjoint` and `IsCompl`.
2. **Degree preservation of complementary projections and homogeneous complements over division
   rings**: over a ring `R`, if `U` and `W` are complementary homogeneous submodules, the canonical
   projection `U.projectionOnto W hUW` sends each piece `ℳ i` into `ℳ i` and its ambient
   endomorphism `U.subtype ∘ₗ U.projectionOnto W hUW` commutes with every homogeneous component
   projection `TauCeti.homogeneousComponent ℳ i` in `Module.End R M`. Over a division ring `K`,
   every homogeneous subspace `U : Submodule K V` admits a homogeneous lattice complement `W`
   without any finiteness assumption on `V` or `ι`.
3. **Full product duals and restricted direct-sum duals**: over a commutative semiring `R` and an
   arbitrary index type `ι`, the algebraic dual `Module.Dual R (⨁ i, M i)` is `R`-linearly
   isomorphic to the full product `∀ i, Module.Dual R (M i)`
   (`PaperLib.DirectSum.dualLinearEquivPi`), and similarly
   `Module.Dual R N ≃ₗ[R] ∀ i, Module.Dual R (ℳ i)` for any internal decomposition
   (`PaperLib.DirectSum.decomposeDualLinearEquivPi`). The canonical restricted dual map
   `PaperLib.DirectSum.restrictedDualMap` is unconditionally injective, has range consisting
   precisely of functionals vanishing on all but finitely many summands, upgrades to an `R`-linear
   equivalence `PaperLib.DirectSum.restrictedDualEquiv` when `[Fintype ι]`, and fails to be
   surjective on `⨁ _ : ℕ, R` over every nontrivial commutative semiring `R` (witnessed by
   `PaperLib.DirectSum.sumDualNat`).

## Main definitions

* `PaperLib.DirectSum.dualLinearEquivPi`, `PaperLib.DirectSum.decomposeDualLinearEquivPi`: full
  product dual `R`-linear equivalences for external and internal direct sums.
* `PaperLib.DirectSum.restrictedDualMap`, `PaperLib.DirectSum.restrictedDualEquiv`: the canonical
  restricted dual homomorphism `(⨁ i, Module.Dual R (M i)) →ₗ[R] Module.Dual R (⨁ i, M i)` and
  its finite-index `R`-linear equivalence.
* `PaperLib.DirectSum.sumDualNat`: summation functional `⨁ _ : ℕ, R →ₗ[R] R` sending each
  finitely supported sequence to the sum of its coordinates.

## Main results

* `PaperLib.Submodule.IsHomogeneous.disjoint_iff_comap`,
  `PaperLib.Submodule.IsHomogeneous.disjoint_iff_inf`: degreewise characterizations of
  `Disjoint U W` for homogeneous submodules.
* `PaperLib.Submodule.IsHomogeneous.codisjoint_iff_comap`,
  `PaperLib.Submodule.IsHomogeneous.isCompl_iff_comap`: degreewise characterizations of
  `Codisjoint U W` and `IsCompl U W` for homogeneous submodules.
* `PaperLib.Submodule.exists_isCompl_not_codisjoint_comap_prod_int`: sharpness counterexample on
  `ℤ × ℤ` showing that homogeneity cannot be dropped in `codisjoint_iff_comap` or
  `isCompl_iff_comap`.
* `PaperLib.Submodule.IsHomogeneous.coe_projectionOnto_mem`,
  `PaperLib.Submodule.IsHomogeneous.mapsTo_subtype_comp_projectionOnto`,
  `PaperLib.Submodule.IsHomogeneous.commute_projectionOnto_homogeneousComponent`: degree
  preservation of complementary projections and commutation with `TauCeti.homogeneousComponent`.
* `PaperLib.Submodule.IsHomogeneous.exists_isCompl_isHomogeneous`: existence of homogeneous
  lattice complements over any division ring and arbitrary index type.
* `PaperLib.DirectSum.restrictedDualMap_injective`,
  `PaperLib.DirectSum.mem_range_restrictedDualMap_iff`: unconditional injectivity and
  finite-support range characterization of `PaperLib.DirectSum.restrictedDualMap`.
* `PaperLib.DirectSum.sumDualNat_notMem_range_restrictedDualMap`,
  `PaperLib.DirectSum.not_surjective_restrictedDualMap_nat`,
  `PaperLib.DirectSum.not_surjective_restrictedDualMap_nat_int`: infinite-index non-surjectivity
  witnesses for the restricted dual map.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  Sections 1–2, 7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Springer New York, NY, Ch. 1,
  Sections 1–2, doi:10.1007/978-1-4612-0525-8.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. III, Sections 1–4,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

direct sum, homogeneous submodule, lattice complement, projection, dual space, restricted dual
-/

public section

open scoped DirectSum

namespace PaperLib

namespace Submodule

section LatticeComplements

variable {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] {ℳ : ι → _root_.Submodule R M} [_root_.DirectSum.Decomposition ℳ]
  {U W : _root_.Submodule R M}

/-- Two homogeneous submodules `U` and `W` of an internally decomposed `R`-module `M` are disjoint
in `Submodule R M` if and only if their preimages `U.comap (ℳ i).subtype` and
`W.comap (ℳ i).subtype` are disjoint in `Submodule R (ℳ i)` for every `i : ι`. -/
theorem IsHomogeneous.disjoint_iff_comap
    (hU : U.IsHomogeneous ℳ) (hW : W.IsHomogeneous ℳ) :
    Disjoint U W ↔ ∀ i, Disjoint (U.comap (ℳ i).subtype) (W.comap (ℳ i).subtype) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [_root_.Submodule.disjoint_def] at h ⊢
    intro y hyU hyW
    exact Subtype.ext (h (y : M) hyU hyW)
  · rw [_root_.Submodule.disjoint_def]
    intro x hxU hxW
    apply (_root_.DirectSum.decompose ℳ).injective
    rw [_root_.DirectSum.decompose_zero]
    ext i
    have hi : _root_.DirectSum.decompose ℳ x i = 0 :=
      (_root_.Submodule.disjoint_def.mp (h i)) (_root_.DirectSum.decompose ℳ x i)
        (hU i hxU) (hW i hxW)
    rw [hi, _root_.DirectSum.zero_apply]

/-- Two homogeneous submodules `U` and `W` of an internally decomposed `R`-module `M` are disjoint
in `Submodule R M` if and only if their degree-`i` intersections `U ⊓ ℳ i` and `W ⊓ ℳ i` are
disjoint for every `i : ι`. -/
theorem IsHomogeneous.disjoint_iff_inf
    (hU : U.IsHomogeneous ℳ) (hW : W.IsHomogeneous ℳ) :
    Disjoint U W ↔ ∀ i, Disjoint (U ⊓ ℳ i) (W ⊓ ℳ i) := by
  rw [IsHomogeneous.disjoint_iff_comap hU hW]
  refine forall_congr' fun i ↦ ?_
  simp only [_root_.Submodule.disjoint_def]
  exact ⟨fun h x hxU hxW ↦ congrArg Subtype.val (h ⟨x, hxU.2⟩ hxU.1 hxW.1),
    fun h y hyU hyW ↦ Subtype.ext (h y ⟨hyU, y.2⟩ ⟨hyW, y.2⟩)⟩

/-- Two homogeneous submodules `U` and `W` of an internally decomposed `R`-module `M` are
codisjoint (`U ⊔ W = ⊤`) in `Submodule R M` if and only if their preimages `U.comap (ℳ i).subtype`
and `W.comap (ℳ i).subtype` are codisjoint in `Submodule R (ℳ i)` for every `i : ι`. -/
theorem IsHomogeneous.codisjoint_iff_comap
    (hU : U.IsHomogeneous ℳ) (hW : W.IsHomogeneous ℳ) :
    Codisjoint U W ↔ ∀ i, Codisjoint (U.comap (ℳ i).subtype) (W.comap (ℳ i).subtype) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [codisjoint_iff_le_sup] at h ⊢
    intro y _
    obtain ⟨u, hu, w, hw, huw⟩ := _root_.Submodule.mem_sup.mp
      (h (_root_.Submodule.mem_top : (y : M) ∈ ⊤))
    have hy : _root_.DirectSum.decompose ℳ (y : M) i =
        _root_.DirectSum.decompose ℳ u i + _root_.DirectSum.decompose ℳ w i := by
      rw [← _root_.DirectSum.add_apply, ← _root_.DirectSum.decompose_add, huw]
    have hy_self : _root_.DirectSum.decompose ℳ (y : M) i = y :=
      Subtype.ext (_root_.DirectSum.decompose_of_mem_same ℳ y.2)
    rw [hy_self] at hy
    exact _root_.Submodule.mem_sup.mpr ⟨_root_.DirectSum.decompose ℳ u i, hU i hu,
      _root_.DirectSum.decompose ℳ w i, hW i hw, hy.symm⟩
  · rw [codisjoint_iff_le_sup]
    intro x _
    classical
    rw [← _root_.DirectSum.sum_support_decompose ℳ x]
    refine _root_.Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨u, hu, w, hw, huw⟩ :=
      _root_.Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp (h i)
        (_root_.Submodule.mem_top : _root_.DirectSum.decompose ℳ x i ∈ ⊤))
    have hcoe : (_root_.DirectSum.decompose ℳ x i : M) = (u : M) + (w : M) :=
      congrArg Subtype.val huw.symm
    rw [hcoe]
    exact _root_.Submodule.add_mem_sup hu hw

/-- Two homogeneous submodules `U` and `W` of an internally decomposed `R`-module `M` are lattice
complements (`IsCompl U W`) in `Submodule R M` if and only if their preimages
`U.comap (ℳ i).subtype` and `W.comap (ℳ i).subtype` are lattice complements in
`Submodule R (ℳ i)` for every `i : ι`. -/
theorem IsHomogeneous.isCompl_iff_comap
    (hU : U.IsHomogeneous ℳ) (hW : W.IsHomogeneous ℳ) :
    IsCompl U W ↔ ∀ i, IsCompl (U.comap (ℳ i).subtype) (W.comap (ℳ i).subtype) := by
  simp_rw [isCompl_iff, IsHomogeneous.disjoint_iff_comap hU hW,
    IsHomogeneous.codisjoint_iff_comap hU hW, forall_and]

end LatticeComplements

section SharpnessWitness

/-- Sharpness of the homogeneity assumption in
`PaperLib.Submodule.IsHomogeneous.codisjoint_iff_comap` and
`PaperLib.Submodule.IsHomogeneous.isCompl_iff_comap`: on `ℤ × ℤ` internally decomposed over
`Bool` into `LinearMap.range (LinearMap.inl ℤ ℤ ℤ)` (at `true`) and
`LinearMap.range (LinearMap.inr ℤ ℤ ℤ)` (at `false`), the homogeneous first-coordinate submodule
`U = LinearMap.range (LinearMap.inl ℤ ℤ ℤ)` and the inhomogeneous diagonal submodule
`Δ = Submodule.span ℤ {(1, 1)}` satisfy `IsCompl U Δ`, whereas in degree `false` both `U.comap`
and `Δ.comap` equal `⊥` and fail `Codisjoint` and `IsCompl`. -/
theorem exists_isCompl_not_codisjoint_comap_prod_int :
    let ℳ : Bool → _root_.Submodule ℤ (ℤ × ℤ) := fun b ↦
      cond b (LinearMap.range (LinearMap.inl ℤ ℤ ℤ)) (LinearMap.range (LinearMap.inr ℤ ℤ ℤ))
    ∃ U Δ : _root_.Submodule ℤ (ℤ × ℤ),
      U.IsHomogeneous ℳ ∧
        ¬ Δ.IsHomogeneous ℳ ∧
        IsCompl U Δ ∧
        U.comap (ℳ false).subtype = ⊥ ∧
        Δ.comap (ℳ false).subtype = ⊥ ∧
        ¬ Codisjoint (U.comap (ℳ false).subtype) (Δ.comap (ℳ false).subtype) ∧
        ¬ IsCompl (U.comap (ℳ false).subtype) (Δ.comap (ℳ false).subtype) := by
  intro ℳ
  have hU_bot : (LinearMap.range (LinearMap.inl ℤ ℤ ℤ)).comap (ℳ false).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨_, b, rfl⟩ ⟨a, ha⟩
    have hb0 : b = 0 := (congrArg Prod.snd ha).symm
    subst hb0
    rfl
  have hΔ_bot : (_root_.Submodule.span ℤ {((1 : ℤ), (1 : ℤ))}).comap (ℳ false).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨_, b, rfl⟩ hspan
    rw [_root_.Submodule.mem_comap, _root_.Submodule.coe_subtype,
      _root_.Submodule.mem_span_singleton] at hspan
    rcases hspan with ⟨k, hk⟩
    have hk0 : k = 0 := by simpa using congrArg Prod.fst hk
    have hb0 : b = 0 := by simpa [hk0] using (congrArg Prod.snd hk).symm
    subst hb0
    rfl
  have hnot_cod :
      ¬ Codisjoint ((LinearMap.range (LinearMap.inl ℤ ℤ ℤ)).comap (ℳ false).subtype)
          ((_root_.Submodule.span ℤ {((1 : ℤ), (1 : ℤ))}).comap (ℳ false).subtype) := by
    intro hcod
    have hbot_top : (⊥ : _root_.Submodule ℤ (ℳ false)) = ⊤ := by
      simpa only [hU_bot, hΔ_bot, bot_sup_eq] using codisjoint_iff.mp hcod
    have h01 : (LinearMap.inr ℤ ℤ ℤ 1) ∈ ℳ false := ⟨1, rfl⟩
    have hmem : (⟨LinearMap.inr ℤ ℤ ℤ 1, h01⟩ : ℳ false) ∈ (⊥ : _root_.Submodule ℤ (ℳ false)) := by
      rw [hbot_top]
      exact _root_.Submodule.mem_top
    rw [_root_.Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg (fun z : ℳ false ↦ (z : ℤ × ℤ).2) hmem)
  refine ⟨LinearMap.range (LinearMap.inl ℤ ℤ ℤ), _root_.Submodule.span ℤ {((1 : ℤ), (1 : ℤ))},
    ?_, ?_, ?_, hU_bot, hΔ_bot, hnot_cod, fun hc ↦ hnot_cod hc.codisjoint⟩
  · rintro (_ | _) _ ⟨a, rfl⟩
    · rw [_root_.DirectSum.coe_decompose_cond_inl_inr_false]
      exact _root_.Submodule.zero_mem _
    · rw [_root_.DirectSum.coe_decompose_cond_inl_inr_true]
      exact ⟨a, rfl⟩
  · intro hΔ
    have hproj := hΔ true (_root_.Submodule.subset_span rfl)
    have hcoe : (_root_.DirectSum.decompose ℳ ((1 : ℤ), (1 : ℤ)) true : ℤ × ℤ) = (1, 0) :=
      _root_.DirectSum.coe_decompose_cond_inl_inr_true (1, 1)
    rw [hcoe, _root_.Submodule.mem_span_singleton] at hproj
    rcases hproj with ⟨k, hk⟩
    have hk1 : k = 1 := by simpa using congrArg Prod.fst hk
    have hk0 : k = 0 := by simpa using congrArg Prod.snd hk
    exact one_ne_zero (hk1.symm.trans hk0)
  · refine ⟨_root_.Submodule.disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
    · rintro ⟨a, b⟩ ⟨x, hx⟩ hspan
      rw [_root_.Submodule.mem_span_singleton] at hspan
      rcases hspan with ⟨k, hk⟩
      have hb0 : b = 0 := (congrArg Prod.snd hx).symm
      have hk0 : k = 0 := by simpa [hb0] using congrArg Prod.snd hk
      have ha0 : a = 0 := by simpa [hk0] using (congrArg Prod.fst hk).symm
      rw [ha0, hb0]
      rfl
    · rintro ⟨a, b⟩ _
      refine _root_.Submodule.mem_sup.mpr ⟨(a - b, 0), ⟨a - b, rfl⟩, (b, b), ?_, by ext <;> simp⟩
      rw [_root_.Submodule.mem_span_singleton]
      exact ⟨b, by ext <;> simp⟩

end SharpnessWitness

section ComplementaryProjection

variable {R ι M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [DecidableEq ι] {ℳ : ι → _root_.Submodule R M} [_root_.DirectSum.Decomposition ℳ]
  {U W : _root_.Submodule R M}

/-- Over a ring `R`, if `U` and `W` are complementary homogeneous submodules of an internally
decomposed `R`-module `M`, then the canonical linear projection `U.projectionOnto W hUW` sends every
element `x ∈ ℳ i` to an element of `U` whose ambient value lies in `ℳ i`. -/
theorem IsHomogeneous.coe_projectionOnto_mem
    (hU : U.IsHomogeneous ℳ) (hW : W.IsHomogeneous ℳ) (hUW : IsCompl U W)
    {i : ι} {x : M} (hx : x ∈ ℳ i) :
    (U.projectionOnto W hUW x : M) ∈ ℳ i := by
  have hcod := (IsHomogeneous.codisjoint_iff_comap hU hW).mp hUW.codisjoint i
  obtain ⟨u, hu, w, hw, huw⟩ := _root_.Submodule.mem_sup.mp
    (codisjoint_iff_le_sup.mp hcod (_root_.Submodule.mem_top : (⟨x, hx⟩ : ℳ i) ∈ ⊤))
  have hx_eq : x = (u : M) + (w : M) := congrArg Subtype.val huw.symm
  have huU : (u : M) ∈ U := hu
  have hwW : (w : M) ∈ W := hw
  rw [hx_eq, map_add, _root_.Submodule.coe_add,
    _root_.Submodule.projectionOnto_apply_of_mem_left hUW huU,
    _root_.Submodule.projectionOnto_apply_of_mem_right hUW hwW,
    ZeroMemClass.coe_zero, add_zero]
  exact u.2

/-- Over a ring `R`, if `U` and `W` are complementary homogeneous submodules of `M`, then the
idempotent projection endomorphism `U.subtype ∘ₗ U.projectionOnto W hUW` preserves every summand
`ℳ i`. -/
theorem IsHomogeneous.mapsTo_subtype_comp_projectionOnto
    (hU : U.IsHomogeneous ℳ) (hW : W.IsHomogeneous ℳ) (hUW : IsCompl U W) (i : ι) :
    Set.MapsTo (U.subtype ∘ₗ U.projectionOnto W hUW) (ℳ i) (ℳ i) :=
  fun _ hx ↦ IsHomogeneous.coe_projectionOnto_mem hU hW hUW hx

/-- Over a ring `R`, if `U` and `W` are complementary homogeneous submodules of `M`, then the
projection endomorphism `U.subtype ∘ₗ U.projectionOnto W hUW` commutes in `Module.End R M` with
every homogeneous component projection `TauCeti.homogeneousComponent ℳ i`. -/
theorem IsHomogeneous.commute_projectionOnto_homogeneousComponent
    (hU : U.IsHomogeneous ℳ) (hW : W.IsHomogeneous ℳ) (hUW : IsCompl U W) (i : ι) :
    Commute (U.subtype ∘ₗ U.projectionOnto W hUW) (TauCeti.homogeneousComponent ℳ i) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  refine LinearMap.ext_of_iSup_eq_top
    (_root_.DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top fun j x hx ↦ ?_
  have hpx : (U.projectionOnto W hUW x : M) ∈ ℳ j :=
    IsHomogeneous.coe_projectionOnto_mem hU hW hUW hx
  simp only [LinearMap.comp_apply, _root_.Submodule.coe_subtype]
  obtain rfl | hji := eq_or_ne j i
  · rw [TauCeti.homogeneousComponent_apply_of_mem ℳ hx,
      TauCeti.homogeneousComponent_apply_of_mem ℳ hpx]
  · rw [TauCeti.homogeneousComponent_apply_of_mem_ne ℳ hx hji, map_zero, ZeroMemClass.coe_zero,
      TauCeti.homogeneousComponent_apply_of_mem_ne ℳ hpx hji]

end ComplementaryProjection

section DivisionRingComplement

variable {K ι V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [DecidableEq ι] {𝒱 : ι → _root_.Submodule K V} [_root_.DirectSum.Decomposition 𝒱]
  {U : _root_.Submodule K V}

/-- Over a division ring `K` and an arbitrary index type `ι` (with no algebraic or finiteness
assumption on `ι` or `V`), every homogeneous subspace `U` of an internally decomposed `K`-vector
space `V` admits a homogeneous lattice complement `W : Submodule K V`. -/
theorem IsHomogeneous.exists_isCompl_isHomogeneous (hU : U.IsHomogeneous 𝒱) :
    ∃ W : _root_.Submodule K V, IsCompl U W ∧ W.IsHomogeneous 𝒱 := by
  obtain ⟨p, hp, hpdeg⟩ := U.exists_graded_retraction 𝒱 hU
  have hker : LinearMap.ker p = LinearMap.ker (U.subtype ∘ₗ p) := by
    ext x
    simp
  refine ⟨LinearMap.ker p, LinearMap.isCompl_of_proj hp, ?_⟩
  rw [_root_.Submodule.IsHomogeneous, hker]
  exact LinearMap.isHomogeneous_ker_of_mapsTo (U.subtype ∘ₗ p) 𝒱 fun i x hx ↦ hpdeg i x hx

end DivisionRingComplement

end Submodule

namespace DirectSum

section ExternalDual

variable (R : Type*) [CommSemiring R] {ι : Type*} (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

private theorem lof_congr_decidable (d₁ d₂ : DecidableEq ι) (i : ι) (m : M i) :
    @_root_.DirectSum.lof R _ ι M _ _ d₁ i m = @_root_.DirectSum.lof R _ ι M _ _ d₂ i m := by
  ext j
  by_cases h : j = i
  · subst h
    rw [@_root_.DirectSum.lof_apply R _ ι M _ _ d₁, @_root_.DirectSum.lof_apply R _ ι M _ _ d₂]
  · rw [_root_.DirectSum.lof_eq_of, _root_.DirectSum.lof_eq_of,
      @_root_.DirectSum.of_eq_of_ne ι M _ d₁ i j m h,
      @_root_.DirectSum.of_eq_of_ne ι M _ d₂ i j m h]

/-- The full direct-sum dual `R`-linear equivalence identifying `Module.Dual R (⨁ i, M i)` with
the product `∀ i, Module.Dual R (M i)` over any commutative semiring `R` and arbitrary index type
`ι`, sending a linear form `φ` to the family of restrictions `(φ ∘ₗ lof R ι M i)` and inversely
summing pointwise evaluations over the finite support of a direct-sum element. -/
noncomputable def dualLinearEquivPi : Module.Dual R (⨁ i, M i) ≃ₗ[R] ∀ i, Module.Dual R (M i) :=
  let _ : DecidableEq ι := Classical.decEq ι
  (_root_.DirectSum.toModuleLinearEquiv R R ι R).symm

/-- Evaluating `PaperLib.DirectSum.dualLinearEquivPi R M φ` at degree `i` yields the restriction
`φ ∘ₗ DirectSum.lof R ι M i`. -/
@[simp, grind =]
theorem dualLinearEquivPi_apply [d : DecidableEq ι] (φ : Module.Dual R (⨁ i, M i)) (i : ι) :
    dualLinearEquivPi R M φ i = φ.comp (_root_.DirectSum.lof R ι M i) := by
  change (let _ : DecidableEq ι := Classical.decEq ι
    (_root_.DirectSum.toModuleLinearEquiv R R ι R).symm φ i) = _
  dsimp only
  rw [@_root_.DirectSum.toModuleLinearEquiv_symm_apply R R ι _ _ M _ _ (Classical.decEq ι)
    R _ _ _ _ φ i]
  ext m
  simp only [LinearMap.comp_apply]
  rw [lof_congr_decidable R M (Classical.decEq ι) d i m]

/-- Evaluating `(PaperLib.DirectSum.dualLinearEquivPi R M).symm ψ` on a summand element
`DirectSum.lof R ι M i m` yields `ψ i m`. -/
@[simp, grind =]
theorem dualLinearEquivPi_symm_lof [d : DecidableEq ι]
    (ψ : ∀ i, Module.Dual R (M i)) (i : ι) (m : M i) :
    (dualLinearEquivPi R M).symm ψ (_root_.DirectSum.lof R ι M i m) = ψ i m := by
  change (let _ : DecidableEq ι := Classical.decEq ι
    (_root_.DirectSum.toModuleLinearEquiv R R ι R).symm.symm ψ)
    (_root_.DirectSum.lof R ι M i m) = ψ i m
  rw [← lof_congr_decidable R M (Classical.decEq ι) d i m]
  dsimp only
  rw [LinearEquiv.symm_symm,
    @_root_.DirectSum.toModuleLinearEquiv_apply R R ι _ _ M _ _ (Classical.decEq ι) R _ _ _ _ ψ,
    @_root_.DirectSum.toModule_lof R _ ι M _ _ (Classical.decEq ι) R _ _ ψ i m]

/-- Restricting `(PaperLib.DirectSum.dualLinearEquivPi R M).symm ψ` along
`DirectSum.lof R ι M i` recovers `ψ i`. -/
@[simp]
theorem dualLinearEquivPi_symm_comp_lof [DecidableEq ι]
    (ψ : ∀ i, Module.Dual R (M i)) (i : ι) :
    ((dualLinearEquivPi R M).symm ψ).comp (_root_.DirectSum.lof R ι M i) = ψ i := by
  rw [← dualLinearEquivPi_apply, (dualLinearEquivPi R M).apply_symm_apply]

/-- Evaluating `(PaperLib.DirectSum.dualLinearEquivPi R M).symm ψ` at `x : ⨁ i, M i` sums the
coordinate pairings `ψ i (x i)` over the finite support of `x`. -/
theorem dualLinearEquivPi_symm_apply [DecidableEq ι] [∀ (i : ι) (x : M i), Decidable (x ≠ 0)]
    (ψ : ∀ i, Module.Dual R (M i)) (x : ⨁ i, M i) :
    (dualLinearEquivPi R M).symm ψ x = ∑ i ∈ x.support, ψ i (x i) := by
  have hx : x = ∑ i ∈ x.support, _root_.DirectSum.lof R ι M i (x i) := by
    simpa only [_root_.DirectSum.lof_eq_of] using (_root_.DirectSum.sum_support_of x).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ dualLinearEquivPi_symm_lof R M ψ i (x i)

/-- The canonical restricted dual `R`-linear map `(⨁ i, Module.Dual R (M i)) →ₗ[R]
Module.Dual R (⨁ i, M i)`, defined by composing `(PaperLib.DirectSum.dualLinearEquivPi R M).symm`
with the canonical coordinate inclusion `DirectSum.coeFnLinearMap R`. -/
noncomputable def restrictedDualMap :
    (⨁ i, Module.Dual R (M i)) →ₗ[R] Module.Dual R (⨁ i, M i) :=
  (dualLinearEquivPi R M).symm.toLinearMap ∘ₗ _root_.DirectSum.coeFnLinearMap R

/-- Applying `PaperLib.DirectSum.dualLinearEquivPi R M` to
`PaperLib.DirectSum.restrictedDualMap R M ψ` recovers the underlying coordinate family of `ψ`. -/
@[simp]
theorem dualLinearEquivPi_restrictedDualMap (ψ : ⨁ i, Module.Dual R (M i)) :
    dualLinearEquivPi R M (restrictedDualMap R M ψ) = ψ :=
  (dualLinearEquivPi R M).apply_symm_apply ψ

/-- Evaluating `PaperLib.DirectSum.restrictedDualMap R M ψ` on a summand element
`DirectSum.lof R ι M i m` yields `ψ i m`. -/
@[simp, grind =]
theorem restrictedDualMap_apply_lof [DecidableEq ι]
    (ψ : ⨁ i, Module.Dual R (M i)) (i : ι) (m : M i) :
    restrictedDualMap R M ψ (_root_.DirectSum.lof R ι M i m) = ψ i m :=
  dualLinearEquivPi_symm_lof R M ψ i m

/-- Restricting `PaperLib.DirectSum.restrictedDualMap R M ψ` along `DirectSum.lof R ι M i` recovers
`ψ i`. -/
@[simp]
theorem restrictedDualMap_comp_lof [DecidableEq ι]
    (ψ : ⨁ i, Module.Dual R (M i)) (i : ι) :
    (restrictedDualMap R M ψ).comp (_root_.DirectSum.lof R ι M i) = ψ i :=
  dualLinearEquivPi_symm_comp_lof R M ψ i

/-- Evaluating `PaperLib.DirectSum.restrictedDualMap R M ψ` at `x : ⨁ i, M i` sums the coordinate
pairings `ψ i (x i)` over the finite support of `x`. -/
theorem restrictedDualMap_apply [DecidableEq ι] [∀ (i : ι) (x : M i), Decidable (x ≠ 0)]
    (ψ : ⨁ i, Module.Dual R (M i)) (x : ⨁ i, M i) :
    restrictedDualMap R M ψ x = ∑ i ∈ x.support, ψ i (x i) :=
  dualLinearEquivPi_symm_apply R M ψ x

/-- Evaluating `PaperLib.DirectSum.restrictedDualMap R M ψ` at `x : ⨁ i, M i` also equals the sum
of `ψ i (x i)` over the finite support of `ψ`. -/
theorem restrictedDualMap_apply_support_left [DecidableEq ι]
    [∀ (i : ι) (f : Module.Dual R (M i)), Decidable (f ≠ 0)]
    (ψ : ⨁ i, Module.Dual R (M i)) (x : ⨁ i, M i) :
    restrictedDualMap R M ψ x = ∑ i ∈ ψ.support, ψ i (x i) := by
  classical
  rw [restrictedDualMap_apply R M ψ x]
  have hsub1 : (x.support ∩ ψ.support) ⊆ x.support := Finset.inter_subset_left
  have hsub2 : (x.support ∩ ψ.support) ⊆ ψ.support := Finset.inter_subset_right
  rw [← Finset.sum_subset hsub1, ← Finset.sum_subset hsub2]
  · intro i hi hnot
    have hx0 : x i = 0 := by
      by_contra hne
      exact hnot (Finset.mem_inter.mpr ⟨(DFinsupp.mem_support_toFun x i).mpr hne, hi⟩)
    rw [hx0, map_zero]
  · intro i hi hnot
    have hψ0 : ψ i = 0 := by
      by_contra hne
      exact hnot (Finset.mem_inter.mpr ⟨hi, (DFinsupp.mem_support_toFun ψ i).mpr hne⟩)
    rw [hψ0, LinearMap.zero_apply]

/-- The restricted dual homomorphism `PaperLib.DirectSum.restrictedDualMap R M` is injective without
any finiteness, decidability, or cancellation assumption on `R` or `ι`. -/
theorem restrictedDualMap_injective : Function.Injective (restrictedDualMap R M) := by
  intro ψ₁ ψ₂ h
  have hpi := congrArg (dualLinearEquivPi R M) h
  rw [dualLinearEquivPi_restrictedDualMap, dualLinearEquivPi_restrictedDualMap] at hpi
  exact _root_.DirectSum.ext fun i ↦ congrFun hpi i

/-- A linear functional `φ : Module.Dual R (⨁ i, M i)` lies in the range of
`PaperLib.DirectSum.restrictedDualMap R M` if and only if the set of indices `i : ι` on which
`φ ∘ₗ lof R ι M i ≠ 0` is finite. -/
theorem mem_range_restrictedDualMap_iff [DecidableEq ι] {φ : Module.Dual R (⨁ i, M i)} :
    φ ∈ LinearMap.range (restrictedDualMap R M) ↔
      {i : ι | φ.comp (_root_.DirectSum.lof R ι M i) ≠ 0}.Finite := by
  refine ⟨?_, fun hfin ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩
    classical
    refine ψ.support.finite_toSet.subset fun i hi ↦ ?_
    rw [Finset.mem_coe, DFinsupp.mem_support_toFun]
    intro hψ0
    apply hi
    rw [restrictedDualMap_comp_lof, hψ0]
  · refine ⟨DFinsupp.mk hfin.toFinset fun i ↦ φ.comp (_root_.DirectSum.lof R ι M i.1), ?_⟩
    apply (dualLinearEquivPi R M).injective
    rw [dualLinearEquivPi_restrictedDualMap]
    funext i
    rw [dualLinearEquivPi_apply]
    by_cases hi : i ∈ hfin.toFinset
    · rw [DFinsupp.mk_of_mem hi]
    · rw [DFinsupp.mk_of_notMem hi]
      rw [Set.Finite.mem_toFinset] at hi
      exact (not_not.mp hi).symm

/-- Over a finite index type `[Fintype ι]`, the restricted dual map upgrades to an `R`-linear
equivalence `(⨁ i, Module.Dual R (M i)) ≃ₗ[R] Module.Dual R (⨁ i, M i)`. -/
noncomputable def restrictedDualEquiv [Fintype ι] :
    (⨁ i, Module.Dual R (M i)) ≃ₗ[R] Module.Dual R (⨁ i, M i) :=
  (_root_.DirectSum.linearEquivFunOnFintype R ι (fun i ↦ Module.Dual R (M i))).trans
    (dualLinearEquivPi R M).symm

/-- The underlying `R`-linear map of `PaperLib.DirectSum.restrictedDualEquiv R M` is
`PaperLib.DirectSum.restrictedDualMap R M`. -/
@[simp]
theorem coe_restrictedDualEquiv [Fintype ι] :
    (restrictedDualEquiv R M : (⨁ i, Module.Dual R (M i)) →ₗ[R] Module.Dual R (⨁ i, M i)) =
      restrictedDualMap R M := by
  rfl

/-- Applying `PaperLib.DirectSum.restrictedDualEquiv R M` to `ψ` agrees with
`PaperLib.DirectSum.restrictedDualMap R M ψ`. -/
@[simp]
theorem restrictedDualEquiv_apply [Fintype ι] (ψ : ⨁ i, Module.Dual R (M i)) :
    restrictedDualEquiv R M ψ = restrictedDualMap R M ψ := by
  rfl

/-- Evaluating `(PaperLib.DirectSum.restrictedDualEquiv R M).symm φ` at degree `i` yields the
restriction `φ ∘ₗ DirectSum.lof R ι M i`. -/
@[simp]
theorem restrictedDualEquiv_symm_apply [Fintype ι] [DecidableEq ι]
    (φ : Module.Dual R (⨁ i, M i)) (i : ι) :
    (restrictedDualEquiv R M).symm φ i = φ.comp (_root_.DirectSum.lof R ι M i) := by
  change dualLinearEquivPi R M φ i = φ.comp (_root_.DirectSum.lof R ι M i)
  exact dualLinearEquivPi_apply R M φ i

end ExternalDual

section InternalDual

variable {R ι N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
  [DecidableEq ι] (ℳ : ι → _root_.Submodule R N) [_root_.DirectSum.Decomposition ℳ]

/-- For an internally decomposed `R`-module `N` over a commutative semiring `R`, the algebraic dual
`Module.Dual R N` is `R`-linearly isomorphic to the product `∀ i, Module.Dual R (ℳ i)` via
restriction to each homogeneous piece `ℳ i`. -/
noncomputable def decomposeDualLinearEquivPi :
    Module.Dual R N ≃ₗ[R] ∀ i, Module.Dual R (ℳ i) :=
  (_root_.DirectSum.homogeneousExtendLinearEquiv R ℳ).symm

/-- Evaluating `PaperLib.DirectSum.decomposeDualLinearEquivPi ℳ φ` at degree `i` yields the
restriction `φ ∘ₗ (ℳ i).subtype`. -/
@[simp, grind =]
theorem decomposeDualLinearEquivPi_apply (φ : Module.Dual R N) (i : ι) :
    decomposeDualLinearEquivPi ℳ φ i = φ.comp (ℳ i).subtype := by
  change (_root_.DirectSum.homogeneousExtendLinearEquiv R ℳ).symm φ i = φ.comp (ℳ i).subtype
  rw [_root_.DirectSum.homogeneousExtendLinearEquiv_symm_apply]

/-- Evaluating `(PaperLib.DirectSum.decomposeDualLinearEquivPi ℳ).symm ψ` on a homogeneous element
`x ∈ ℳ i` yields `ψ i ⟨x, hx⟩`. -/
theorem decomposeDualLinearEquivPi_symm_apply_of_mem
    (ψ : ∀ i, Module.Dual R (ℳ i)) {i : ι} {x : N} (hx : x ∈ ℳ i) :
    (decomposeDualLinearEquivPi ℳ).symm ψ x = ψ i ⟨x, hx⟩ := by
  change (_root_.DirectSum.homogeneousExtendLinearEquiv R ℳ).symm.symm ψ x = ψ i ⟨x, hx⟩
  rw [LinearEquiv.symm_symm, _root_.DirectSum.homogeneousExtendLinearEquiv_apply,
    _root_.DirectSum.homogeneousExtend_of_mem ℳ ψ hx]

/-- Restricting `(PaperLib.DirectSum.decomposeDualLinearEquivPi ℳ).symm ψ` to the `i`-th
homogeneous piece `(ℳ i).subtype` recovers `ψ i`. -/
@[simp]
theorem decomposeDualLinearEquivPi_symm_comp_subtype
    (ψ : ∀ i, Module.Dual R (ℳ i)) (i : ι) :
    ((decomposeDualLinearEquivPi ℳ).symm ψ).comp (ℳ i).subtype = ψ i := by
  rw [← decomposeDualLinearEquivPi_apply, (decomposeDualLinearEquivPi ℳ).apply_symm_apply]

/-- Evaluating `(PaperLib.DirectSum.decomposeDualLinearEquivPi ℳ).symm ψ` at `x : N` sums the
piecewise evaluations `ψ i (_root_.DirectSum.decompose ℳ x i)` over the finite support of
`DirectSum.decompose ℳ x`. -/
theorem decomposeDualLinearEquivPi_symm_apply [∀ i (a : ℳ i), Decidable (a ≠ 0)]
    (ψ : ∀ i, Module.Dual R (ℳ i)) (x : N) :
    (decomposeDualLinearEquivPi ℳ).symm ψ x =
      ∑ i ∈ (_root_.DirectSum.decompose ℳ x).support, ψ i (_root_.DirectSum.decompose ℳ x i) := by
  conv_lhs => rw [← _root_.DirectSum.sum_support_decompose ℳ x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    decomposeDualLinearEquivPi_symm_apply_of_mem ℳ ψ (_root_.DirectSum.decompose ℳ x i).property

end InternalDual

section InfiniteDualWitness

variable (R : Type*) [CommSemiring R]

/-- The summation functional `⨁ _ : ℕ, R →ₗ[R] R` sending a finitely supported sequence `x` to the
sum of its coordinates `∑ n ∈ x.support, x n`. -/
def sumDualNat : Module.Dual R (⨁ _ : ℕ, R) :=
  _root_.DirectSum.toModule R ℕ R fun _ ↦ LinearMap.id

/-- Evaluating `PaperLib.DirectSum.sumDualNat R` on a summand generator
`DirectSum.lof R ℕ (fun _ ↦ R) n r` yields `r`. -/
@[simp, grind =]
theorem sumDualNat_lof (n : ℕ) (r : R) :
    sumDualNat R (_root_.DirectSum.lof R ℕ (fun _ ↦ R) n r) = r := by
  change _root_.DirectSum.toModule R ℕ R (fun _ ↦ LinearMap.id)
    (_root_.DirectSum.lof R ℕ (fun _ ↦ R) n r) = r
  rw [_root_.DirectSum.toModule_lof]
  rfl

/-- Restricting `PaperLib.DirectSum.sumDualNat R` along `DirectSum.lof R ℕ (fun _ ↦ R) n` yields
`LinearMap.id`. -/
@[simp]
theorem sumDualNat_comp_lof (n : ℕ) :
    (sumDualNat R).comp (_root_.DirectSum.lof R ℕ (fun _ ↦ R) n) = LinearMap.id :=
  LinearMap.ext fun r ↦ sumDualNat_lof R n r

/-- Evaluating `PaperLib.DirectSum.sumDualNat R` at `x : ⨁ _ : ℕ, R` sums the coordinates `x n`
over the finite support of `x`. -/
theorem sumDualNat_apply [∀ r : R, Decidable (r ≠ 0)] (x : ⨁ _ : ℕ, R) :
    sumDualNat R x = ∑ n ∈ x.support, x n := by
  have hx : x = ∑ n ∈ x.support, _root_.DirectSum.lof R ℕ (fun _ ↦ R) n (x n) := by
    simpa only [_root_.DirectSum.lof_eq_of] using (_root_.DirectSum.sum_support_of x).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ sumDualNat_lof R n (x n)

/-- Over any nontrivial commutative semiring `R`, the summation functional
`PaperLib.DirectSum.sumDualNat R` does not belong to the range of
`PaperLib.DirectSum.restrictedDualMap R (fun _ : ℕ ↦ R)`. -/
theorem sumDualNat_notMem_range_restrictedDualMap [Nontrivial R] :
    sumDualNat R ∉ LinearMap.range (restrictedDualMap R (fun _ : ℕ ↦ R)) := by
  rw [mem_range_restrictedDualMap_iff]
  have huniv : {n : ℕ | (sumDualNat R).comp (_root_.DirectSum.lof R ℕ (fun _ ↦ R) n) ≠ 0} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    intro h0
    have h1 := LinearMap.congr_fun h0 (1 : R)
    simp only [LinearMap.comp_apply, sumDualNat_lof, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  rw [huniv]
  exact Set.infinite_univ

/-- Over any nontrivial commutative semiring `R`, the restricted dual homomorphism on the countable
direct sum `⨁ _ : ℕ, R` is not surjective. -/
theorem not_surjective_restrictedDualMap_nat [Nontrivial R] :
    ¬ Function.Surjective (restrictedDualMap R (fun _ : ℕ ↦ R)) :=
  fun hsurj ↦ sumDualNat_notMem_range_restrictedDualMap R (hsurj (sumDualNat R))

/-- Concrete `ℤ` sharpness witness: the restricted dual map
`(⨁ _ : ℕ, Module.Dual ℤ ℤ) →ₗ[ℤ] Module.Dual ℤ (⨁ _ : ℕ, ℤ)` is not surjective. -/
theorem not_surjective_restrictedDualMap_nat_int :
    ¬ Function.Surjective (restrictedDualMap ℤ (fun _ : ℕ ↦ ℤ)) :=
  not_surjective_restrictedDualMap_nat ℤ

end InfiniteDualWitness

end DirectSum

-- Sanity check: evaluating `dualLinearEquivPi`, `restrictedDualEquiv`, and `sumDualNat` on `ℤ`.
example (φ : Module.Dual ℤ (⨁ _ : Fin 2, ℤ)) (i : Fin 2) :
    PaperLib.DirectSum.dualLinearEquivPi ℤ (fun _ : Fin 2 ↦ ℤ) φ i =
      φ.comp (DirectSum.lof ℤ (Fin 2) (fun _ : Fin 2 ↦ ℤ) i) :=
  PaperLib.DirectSum.dualLinearEquivPi_apply ℤ (fun _ : Fin 2 ↦ ℤ) φ i

example (φ : ⨁ _ : Fin 2, Module.Dual ℤ ℤ) :
    PaperLib.DirectSum.restrictedDualEquiv ℤ (fun _ : Fin 2 ↦ ℤ) φ =
      PaperLib.DirectSum.restrictedDualMap ℤ (fun _ : Fin 2 ↦ ℤ) φ :=
  PaperLib.DirectSum.restrictedDualEquiv_apply ℤ (fun _ : Fin 2 ↦ ℤ) φ

example (x : ⨁ _ : ℕ, ℤ) :
    PaperLib.DirectSum.sumDualNat ℤ x = ∑ n ∈ x.support, x n :=
  PaperLib.DirectSum.sumDualNat_apply ℤ x

end PaperLib
