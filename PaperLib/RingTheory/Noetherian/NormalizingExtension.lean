module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.MvPolynomial.Noetherian
import TauCeti.RingTheory.Noetherian.MulOpposite

/-!
# Finite Unit-Normalizing Extensions, Formanek–Jategaonkar Descent, and Finite-Index Group Rings

Given a ring homomorphism `φ : R →+* S` between associative unital rings, `φ` is a *finite
unit-normalizing extension* (`RingHom.IsFiniteUnitNormalizing`) if there exist `n : ℕ`, units
`u : Fin n → Sˣ`, and ring automorphisms `α : Fin n → R ≃+* R` such that
`(u i : S) * φ r = φ (α i r) * (u i : S)` for all `i, r` and every `s : S` decomposes as
`s = ∑ i, φ (c i) * (u i : S)`.

Following E. Formanek and A. V. Jategaonkar (1974), this module develops:

- **Calculus, symmetry, and module finiteness of finite unit-normalizing extensions**:
  characterizations over `[Fintype ι]` and `[Finite ι]` index types, identity and surjective
  homomorphisms, ring equivalences, pre- and post-composition with ring equivalences, opposite-ring
  duality, and left module finiteness of `S` over `R`.
- **Formanek–Jategaonkar module and ring descent**: for any left `S`-module `V` with compatible
  restricted `R`-action (`∀ r v, r • v = φ r • v`), `IsNoetherian S V ↔ IsNoetherian R V`, proved
  via maximal non-Noetherian quotients, Zorn's lemma on `S`-core-free `R`-submodules, and finite
  products of automorphism-twisted quotient modules, with `Module.compHom`, `IsScalarTower`,
  `RestrictScalars`, and left/right Noetherian ring ascent/descent specializations.
- **Finite-index subgroup ascent and descent over group rings**: for normal finite-index subgroups
  `N ≤ G`, `MonoidAlgebra.mapDomainRingHom R N.subtype` is an injective finite unit-normalizing
  extension; passing to Poincaré's normal core `H.normalCore` yields module and left/right ring
  Noetherian equivalences for any finite-index subgroup `H ≤ G`, unconditional augmentation
  descent, and finite-group Noetherian criteria.
- **Concrete noncommutative, group-ring, and non-vacuity witnesses**: `Matrix (Fin 2) (Fin 2) ℤ`,
  `MonoidAlgebra ℤ G` for `[Finite G]`, `MonoidAlgebra (MvPolynomial ℕ ℚ) G`, and active
  `[Nontrivial]` positive and negative witnesses for `RingHom.IsFiniteUnitNormalizing`.

## Main declarations

- `RingHom.IsFiniteUnitNormalizing`, `RingHom.isFiniteUnitNormalizing_def`,
  `RingHom.isFiniteUnitNormalizing_iff`
- `RingHom.IsFiniteUnitNormalizing.of_fintype`, `RingHom.IsFiniteUnitNormalizing.of_finite`,
  `RingHom.isFiniteUnitNormalizing_id`, `RingHom.isFiniteUnitNormalizing_of_surjective`,
  `RingEquiv.isFiniteUnitNormalizing`, `RingHom.IsFiniteUnitNormalizing.comp_ringEquiv`,
  `RingHom.IsFiniteUnitNormalizing.ringEquiv_comp`, `RingHom.IsFiniteUnitNormalizing.op`,
  `RingHom.isFiniteUnitNormalizing_op_iff`, `RingHom.IsFiniteUnitNormalizing.finite`
- `RingHom.IsFiniteUnitNormalizing.isNoetherian_iff`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherian_compHom_iff`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherian_iff_of_isScalarTower`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherian_restrictScalars_iff`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherianRing_codomain`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherianRing_domain_of_injective`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherianRing_iff_of_injective`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherianRing_mulOpposite_codomain`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherianRing_mulOpposite_domain_of_injective`,
  `RingHom.IsFiniteUnitNormalizing.isNoetherianRing_mulOpposite_iff_of_injective`
- `MonoidAlgebra.mapDomainRingHom_subtype_injective`,
  `MonoidAlgebra.isFiniteUnitNormalizing_mapDomainRingHom_subtype`,
  `MonoidAlgebra.isNoetherian_iff_of_finiteIndex`,
  `MonoidAlgebra.isNoetherian_compHom_iff_of_finiteIndex`,
  `MonoidAlgebra.isNoetherian_restrictScalars_iff_of_finiteIndex`,
  `MonoidAlgebra.isNoetherianRing_iff_of_finiteIndex`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_iff_of_finiteIndex`,
  `MonoidAlgebra.isNoetherianRing_of_isNoetherianRing_group`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_of_isNoetherianRing_group`,
  `MonoidAlgebra.isNoetherianRing_iff_of_finite`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_iff_of_finite`
- `Matrix.exists_mul_ne_mul_fin_two_int`, `Matrix.module_finite_fin_two_int`,
  `Matrix.faithfulSMul_fin_two_int`, `Matrix.isNoetherianRing_fin_two_int`,
  `Matrix.isNoetherianRing_mulOpposite_fin_two_int`,
  `MonoidAlgebra.isNoetherianRing_int_of_finite`,
  `MonoidAlgebra.isNoetherianRing_mulOpposite_int_of_finite`,
  `MonoidAlgebra.not_isNoetherianRing_mvPolynomial_nat_rat`,
  `MonoidAlgebra.not_isNoetherianRing_mulOpposite_mvPolynomial_nat_rat`,
  `Polynomial.not_isFiniteUnitNormalizing_C`,
  `RingHom.exists_isFiniteUnitNormalizing_int`,
  `RingHom.exists_isFiniteUnitNormalizing_zmod_two_groupRing`,
  `RingHom.exists_not_isFiniteUnitNormalizing_int`
-/

public section

/-! ### Finite unit-normalizing ring extensions -/

namespace RingHom

section Defs

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

/-- A ring homomorphism `φ : R →+* S` between associative unital rings is a *finite unit-normalizing
extension* if there exist `n : ℕ`, units `u : Fin n → Sˣ`, and ring automorphisms
`α : Fin n → R ≃+* R` such that `(u i : S) * φ r = φ (α i r) * (u i : S)` for all `i` and `r`, and
every `s : S` can be written as `∑ i, φ (c i) * (u i : S)` for some `c : Fin n → R`. -/
def IsFiniteUnitNormalizing (φ : R →+* S) : Prop :=
  ∃ n : ℕ, ∃ (u : Fin n → Sˣ) (α : Fin n → R ≃+* R),
    (∀ (i : Fin n) (r : R), (u i : S) * φ r = φ (α i r) * (u i : S)) ∧
    ∀ s : S, ∃ c : Fin n → R, s = ∑ i, φ (c i) * (u i : S)

/-- Definitional expansion of `RingHom.IsFiniteUnitNormalizing`. -/
theorem isFiniteUnitNormalizing_def (φ : R →+* S) :
    φ.IsFiniteUnitNormalizing ↔
      ∃ n : ℕ, ∃ (u : Fin n → Sˣ) (α : Fin n → R ≃+* R),
        (∀ (i : Fin n) (r : R), (u i : S) * φ r = φ (α i r) * (u i : S)) ∧
        ∀ s : S, ∃ c : Fin n → R, s = ∑ i, φ (c i) * (u i : S) :=
  Iff.rfl

/-- Equivalence characterization of `RingHom.IsFiniteUnitNormalizing` in terms of a finite
unit-normalizing generating family `(u, α)` over `Fin n`. -/
@[grind =]
theorem isFiniteUnitNormalizing_iff {φ : R →+* S} :
    φ.IsFiniteUnitNormalizing ↔
      ∃ n : ℕ, ∃ (u : Fin n → Sˣ) (α : Fin n → R ≃+* R),
        (∀ (i : Fin n) (r : R), (u i : S) * φ r = φ (α i r) * (u i : S)) ∧
        ∀ s : S, ∃ c : Fin n → R, s = ∑ i, φ (c i) * (u i : S) :=
  Iff.rfl

/-- Construct `RingHom.IsFiniteUnitNormalizing` from a unit-normalizing generating family indexed by
any `Fintype`. -/
theorem IsFiniteUnitNormalizing.of_fintype {ι : Type*} [Fintype ι] {φ : R →+* S}
    (u : ι → Sˣ) (α : ι → R ≃+* R)
    (hnorm : ∀ (i : ι) (r : R), (u i : S) * φ r = φ (α i r) * (u i : S))
    (hspan : ∀ s : S, ∃ c : ι → R, s = ∑ i, φ (c i) * (u i : S)) :
    φ.IsFiniteUnitNormalizing := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, u ∘ e.symm, α ∘ e.symm, fun i r ↦ hnorm (e.symm i) r, fun s ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hspan s
  exact ⟨c ∘ e.symm, Fintype.sum_equiv e (fun j ↦ φ (c j) * (u j : S))
    (fun i ↦ φ (c (e.symm i)) * (u (e.symm i) : S)) fun j ↦ by simp⟩

/-- Construct `RingHom.IsFiniteUnitNormalizing` from a unit-normalizing generating family indexed by
any `Finite` type `ι` via finite-finset linear combinations. -/
theorem IsFiniteUnitNormalizing.of_finite {ι : Type*} [_root_.Finite ι] {φ : R →+* S}
    (u : ι → Sˣ) (α : ι → R ≃+* R)
    (hnorm : ∀ (i : ι) (r : R), (u i : S) * φ r = φ (α i r) * (u i : S))
    (hspan : ∀ s : S, ∃ (f : Finset ι) (c : ι → R), s = ∑ i ∈ f, φ (c i) * (u i : S)) :
    φ.IsFiniteUnitNormalizing := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := _root_.Finite.exists_equiv_fin ι
  refine ⟨n, u ∘ e.symm, α ∘ e.symm, fun i r ↦ hnorm (e.symm i) r, fun s ↦ ?_⟩
  obtain ⟨f, c, rfl⟩ := hspan s
  refine ⟨fun i ↦ if e.symm i ∈ f then c (e.symm i) else 0, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ (f.map e.toEmbedding)) (by
    intro i _ hi
    have hnot : e.symm i ∉ f := fun hmem ↦ hi (Finset.mem_map.mpr ⟨e.symm i, hmem, by simp⟩)
    simp [hnot]), Finset.sum_map]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

/-- Every surjective ring homomorphism is a finite unit-normalizing extension. -/
theorem isFiniteUnitNormalizing_of_surjective {φ : R →+* S} (hφ : Function.Surjective φ) :
    φ.IsFiniteUnitNormalizing := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ RingEquiv.refl R, fun _ _ ↦ by simp, fun s ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hφ s
  exact ⟨fun _ ↦ r, by simp⟩

/-- The identity homomorphism on any ring is a finite unit-normalizing extension. -/
theorem isFiniteUnitNormalizing_id : (RingHom.id R).IsFiniteUnitNormalizing :=
  isFiniteUnitNormalizing_of_surjective Function.surjective_id

/-- Every ring isomorphism, viewed as a ring homomorphism, is a finite unit-normalizing
extension. -/
theorem _root_.RingEquiv.isFiniteUnitNormalizing (e : R ≃+* S) :
    e.toRingHom.IsFiniteUnitNormalizing :=
  isFiniteUnitNormalizing_of_surjective e.surjective

/-- Precomposing a finite unit-normalizing extension with a ring isomorphism on the domain preserves
`RingHom.IsFiniteUnitNormalizing`. -/
theorem IsFiniteUnitNormalizing.comp_ringEquiv {φ : R →+* S}
    (hφ : φ.IsFiniteUnitNormalizing) (e : T ≃+* R) :
    (φ.comp e.toRingHom).IsFiniteUnitNormalizing := by
  obtain ⟨n, u, α, hnorm, hspan⟩ := hφ
  refine ⟨n, u, fun i ↦ (e.trans (α i)).trans e.symm, fun i t ↦ by simpa using hnorm i (e t),
    fun s ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hspan s
  exact ⟨fun i ↦ e.symm (c i), by simp⟩

/-- Postcomposing a finite unit-normalizing extension with a ring isomorphism on the codomain
preserves `RingHom.IsFiniteUnitNormalizing`. -/
theorem IsFiniteUnitNormalizing.ringEquiv_comp {φ : R →+* S}
    (hφ : φ.IsFiniteUnitNormalizing) (e : S ≃+* T) :
    (e.toRingHom.comp φ).IsFiniteUnitNormalizing := by
  obtain ⟨n, u, α, hnorm, hspan⟩ := hφ
  refine ⟨n, fun i ↦ Units.map e.toMonoidHom (u i), α, fun i r ↦ ?_, fun t ↦ ?_⟩
  · change e (u i : S) * e (φ r) = e (φ (α i r)) * e (u i : S)
    rw [← map_mul, ← map_mul, hnorm i r]
  · obtain ⟨c, hc⟩ := hspan (e.symm t)
    exact ⟨c, by simpa [map_sum, map_mul] using congrArg e hc⟩

/-- Opposite-ring duality: if `φ : R →+* S` is a finite unit-normalizing extension, then its
opposite homomorphism `φ.op : Rᵐᵒᵖ →+* Sᵐᵒᵖ` is also a finite unit-normalizing extension. -/
theorem IsFiniteUnitNormalizing.op {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing) :
    φ.op.IsFiniteUnitNormalizing := by
  obtain ⟨n, u, α, hnorm, hspan⟩ := hφ
  let uop : Fin n → Sᵐᵒᵖˣ := fun i ↦
    ⟨MulOpposite.op (u i : S), MulOpposite.op ↑(u i)⁻¹,
      by rw [← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one],
      by rw [← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one]⟩
  refine ⟨n, uop, fun i ↦ (α i).symm.op, fun i r ↦ ?_, fun s ↦ ?_⟩
  · exact MulOpposite.unop_injective (by simpa [uop] using (hnorm i ((α i).symm r.unop)).symm)
  · obtain ⟨c, hc⟩ := hspan s.unop
    refine ⟨fun i ↦ MulOpposite.op ((α i).symm (c i)), ?_⟩
    have hsum : ∑ i, φ (c i) * (u i : S) =
        ∑ i, MulOpposite.unop (φ.op (MulOpposite.op ((α i).symm (c i))) * (uop i : Sᵐᵒᵖ)) :=
      Finset.sum_congr rfl fun i _ ↦ by simpa [uop] using (hnorm i ((α i).symm (c i))).symm
    simpa [map_sum] using congrArg (MulOpposite.opAddEquiv : S ≃+ Sᵐᵒᵖ) (hc.trans hsum)

/-- Opposite-ring equivalence: `φ.op` is a finite unit-normalizing extension if and only if `φ`
is. -/
theorem isFiniteUnitNormalizing_op_iff {φ : R →+* S} :
    φ.op.IsFiniteUnitNormalizing ↔ φ.IsFiniteUnitNormalizing := by
  refine ⟨fun hop ↦ ?_, IsFiniteUnitNormalizing.op⟩
  have hunop : φ.op.op.IsFiniteUnitNormalizing := hop.op
  let eR : R ≃+* Rᵐᵒᵖᵐᵒᵖ :=
    { MulOpposite.opAddEquiv.trans MulOpposite.opAddEquiv with
      map_mul' := fun _ _ ↦ rfl }
  let eS : Sᵐᵒᵖᵐᵒᵖ ≃+* S :=
    { MulOpposite.opAddEquiv.symm.trans MulOpposite.opAddEquiv.symm with
      map_mul' := fun _ _ ↦ rfl }
  have heq : (eS.toRingHom.comp φ.op.op).comp eR.toRingHom = φ := rfl
  rw [← heq]
  exact (hunop.ringEquiv_comp eS).comp_ringEquiv eR

/-- Every finite unit-normalizing extension `φ : R →+* S` makes `S` a finitely generated left
`R`-module whenever `R` acts on `S` via left multiplication by `φ`. -/
theorem IsFiniteUnitNormalizing.finite [Module R S] {φ : R →+* S}
    (hφ : φ.IsFiniteUnitNormalizing) (hsmul : ∀ (r : R) (s : S), r • s = φ r * s) :
    Module.Finite R S := by
  classical
  obtain ⟨n, u, _, _, hspan⟩ := hφ
  refine ⟨⟨Finset.univ.image fun i : Fin n ↦ (u i : S), eq_top_iff.mpr fun s _ ↦ ?_⟩⟩
  obtain ⟨c, rfl⟩ := hspan s
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← hsmul]
  exact Submodule.smul_mem _ (c i)
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

end Defs

/-! ### Formanek–Jategaonkar module and ring descent -/

section FormanekJategaonkar

private lemma isNoetherian_compHom_of_ringEquiv {R Q : Type*} [Ring R] [AddCommGroup Q]
    [Module R Q] (α : R ≃+* R) [IsNoetherian R Q] :
    @IsNoetherian R Q _ _ (Module.compHom Q α.toRingHom) := by
  have : RingHomSurjective α.toRingHom := ⟨α.surjective⟩
  let f : @LinearMap R R _ _ α.toRingHom Q Q _ _ (Module.compHom Q α.toRingHom) _ :=
    @LinearMap.mk R R _ _ α.toRingHom Q Q _ _ (Module.compHom Q α.toRingHom) _
      ⟨fun q ↦ q, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
  exact (@LinearMap.isNoetherian_iff_of_bijective R Q _ _ (Module.compHom Q α.toRingHom) R Q _ _ _
    α.toRingHom _ f Function.bijective_id).mpr inferInstance

private lemma directedOn_exists_ge_finset {α : Type*} [Preorder α] {C : Set α}
    (hCne : C.Nonempty) (hdir : DirectedOn (· ≤ ·) C) {ι : Type*} (s : Finset ι)
    (f : ι → α) (hf : ∀ i ∈ s, f i ∈ C) : ∃ z ∈ C, ∀ i ∈ s, f i ≤ z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z, hz⟩ := hCne
    exact ⟨z, hz, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | @insert a s _ ih =>
    obtain ⟨z₁, hz₁, hle₁⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨z, hz, haz, hz₁z⟩ := hdir (f a) (hf a (Finset.mem_insert_self a s)) z₁ hz₁
    refine ⟨z, hz, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact haz
    · exact (hle₁ i his).trans hz₁z

private def sCore {R S V : Type*} [Ring R] [Ring S] [AddCommGroup V] [Module R V] [Module S V]
    (N : Submodule R V) : Submodule S V where
  carrier := {x : V | ∀ s : S, s • x ∈ N}
  add_mem' {x y} hx hy s := by rw [smul_add]; exact N.add_mem (hx s) (hy s)
  zero_mem' s := by rw [smul_zero]; exact N.zero_mem
  smul_mem' c {x} hx s := by rw [smul_smul]; exact hx (s * c)

private lemma sCore_le {R S V : Type*} [Ring R] [Ring S] [AddCommGroup V]
    [Module R V] [Module S V] {N : Submodule R V} {x : V} (hx : x ∈ sCore (S := S) N) :
    x ∈ N := by simpa using hx 1

private lemma mem_sCore_iff_units {R S V : Type*} [Ring R] [Ring S] [AddCommGroup V]
    [Module R V] [Module S V] {φ : R →+* S} (hsmul : ∀ (r : R) (v : V), r • v = φ r • v)
    {n : ℕ} {u : Fin n → Sˣ} (hspan : ∀ s : S, ∃ c : Fin n → R, s = ∑ i, φ (c i) * (u i : S))
    {N : Submodule R V} {x : V} :
    x ∈ sCore (S := S) N ↔ ∀ i : Fin n, (u i : S) • x ∈ N := by
  refine ⟨fun hx i ↦ hx (u i), fun hx s ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hspan s
  rw [Finset.sum_smul]
  refine N.sum_mem fun i _ ↦ ?_
  rw [mul_smul, ← hsmul]
  exact N.smul_mem (c i) (hx i)

private def restrictSubmodule {R S V : Type*} [Ring R] [Ring S] [AddCommGroup V]
    [Module R V] [Module S V] {φ : R →+* S} (hsmul : ∀ (r : R) (v : V), r • v = φ r • v)
    (U : Submodule S V) : Submodule R V where
  carrier := U
  add_mem' := U.add_mem
  zero_mem' := U.zero_mem
  smul_mem' r {_} hx := by change r • _ ∈ U; rw [hsmul]; exact U.smul_mem (φ r) hx

private def restrictSubmoduleOrderEmbedding {R S V : Type*} [Ring R] [Ring S] [AddCommGroup V]
    [Module R V] [Module S V] {φ : R →+* S} (hsmul : ∀ (r : R) (v : V), r • v = φ r • v) :
    Submodule S V ↪o Submodule R V where
  toFun := restrictSubmodule hsmul
  inj' _ _ h := SetLike.ext fun x ↦ SetLike.ext_iff.mp h x
  map_rel_iff' := Iff.rfl

private lemma isNoetherian_compHom_of_isNoetherian {R S V : Type*} [Ring R] [Ring S]
    [AddCommGroup V] [Module S V] {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing)
    [IsNoetherian S V] : @IsNoetherian R V _ _ (Module.compHom V φ) := by
  obtain ⟨n, u, α, hnorm, hspan⟩ := hφ
  by_contra hnot
  let badSet : Set (Submodule S V) :=
    {U : Submodule S V | ¬ @IsNoetherian R (V ⧸ U) _ _ (Module.compHom (V ⧸ U) φ)}
  have hbad_nonempty : badSet.Nonempty := by
    refine ⟨⊥, fun hbot ↦ hnot ?_⟩
    let _ : Module R V := Module.compHom V φ
    let _ : Module R (V ⧸ (⊥ : Submodule S V)) := Module.compHom (V ⧸ (⊥ : Submodule S V)) φ
    let e : (V ⧸ (⊥ : Submodule S V)) ≃ₗ[R] V :=
      { (⊥ : Submodule S V).quotEquivOfEqBot rfl with
        map_smul' := fun r q ↦ by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl }
    exact @isNoetherian_of_linearEquiv R R (V ⧸ (⊥ : Submodule S V)) V _ _ _ _ _ _
      (RingHom.id R) (RingHom.id R) _ _ e hbot
  obtain ⟨U₀, hU₀_bad, hU₀_max⟩ := set_has_maximal_iff_noetherian.mpr inferInstance _ hbad_nonempty
  set Vbar := V ⧸ U₀
  let _ : Module R Vbar := Module.compHom Vbar φ
  have hsmul_Vbar : ∀ (r : R) (v : Vbar), r • v = φ r • v := fun _ _ ↦ rfl
  have hVbar_quot : ∀ K : Submodule S Vbar, K ≠ ⊥ →
      @IsNoetherian R (Vbar ⧸ K) _ _ (Module.compHom (Vbar ⧸ K) φ) := by
    intro K hK
    have hle : U₀ ≤ K.comap U₀.mkQ := fun x hx ↦ by
      simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero U₀).mpr hx]
    have hmap : (K.comap U₀.mkQ).map U₀.mkQ = K := Submodule.map_comap_eq_self
      (by rw [LinearMap.range_eq_top.mpr U₀.mkQ_surjective]; exact le_top)
    have hlt : U₀ < K.comap U₀.mkQ := lt_of_le_of_ne hle fun heq ↦ hK <| by
      rw [← hmap, ← heq, Submodule.mkQ_map_self]
    have hgood : @IsNoetherian R (V ⧸ K.comap U₀.mkQ) _ _
        (Module.compHom (V ⧸ K.comap U₀.mkQ) φ) :=
      by_contra fun hbad' ↦ hU₀_max (K.comap U₀.mkQ) hbad' hlt
    let _ : Module R (Vbar ⧸ K) := Module.compHom (Vbar ⧸ K) φ
    let _ : Module R (V ⧸ K.comap U₀.mkQ) := Module.compHom (V ⧸ K.comap U₀.mkQ) φ
    let eS : (Vbar ⧸ K) ≃ₗ[S] (V ⧸ K.comap U₀.mkQ) :=
      (Submodule.quotEquivOfEq K _ hmap.symm).trans
        (Submodule.quotientQuotientEquivQuotient U₀ (K.comap U₀.mkQ) hle)
    let eR : (V ⧸ K.comap U₀.mkQ) ≃ₗ[R] (Vbar ⧸ K) :=
      { eS.symm with map_smul' := fun r q ↦ eS.symm.map_smul (φ r) q }
    exact @isNoetherian_of_linearEquiv R R _ _ _ _ _ _ _ _
      (RingHom.id R) (RingHom.id R) _ _ eR hgood
  let ℰ : Set (Submodule R Vbar) := {N | sCore (S := S) N = ⊥}
  have hbot_mem : (⊥ : Submodule R Vbar) ∈ ℰ := by
    change sCore (S := S) (⊥ : Submodule R Vbar) = ⊥
    exact (Submodule.eq_bot_iff _).mpr fun _ hx ↦ sCore_le hx
  obtain ⟨N₀, hN₀_mem, hN₀_max⟩ := zorn_le₀ ℰ fun C hC hchain ↦ by
    by_cases hCne : C.Nonempty
    · refine ⟨sSup C, (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, fun _ hN ↦ le_sSup hN⟩
      rw [mem_sCore_iff_units hsmul_Vbar hspan] at hx
      have hmem_i : ∀ i : Fin n, ∃ N ∈ C, (u i : S) • x ∈ N := fun i ↦
        (Submodule.mem_sSup_of_directed hCne hchain.directedOn).mp (hx i)
      choose Ni hNi_mem hNi_x using hmem_i
      obtain ⟨Nmax, hNmax_C, hNmax_ge⟩ :=
        directedOn_exists_ge_finset hCne hchain.directedOn Finset.univ Ni fun i _ ↦ hNi_mem i
      have hx_core : x ∈ sCore (S := S) Nmax :=
        (mem_sCore_iff_units hsmul_Vbar hspan).mpr fun i ↦
          hNmax_ge i (Finset.mem_univ i) (hNi_x i)
      have hNmax_bot : sCore (S := S) Nmax = ⊥ := hC hNmax_C
      rwa [hNmax_bot, Submodule.mem_bot] at hx_core
    · rw [Set.not_nonempty_iff_eq_empty] at hCne
      exact ⟨⊥, hbot_mem, by simp [hCne]⟩
  set Q := Vbar ⧸ N₀
  have hQ_noeth : IsNoetherian R Q := by
    rw [← monotone_stabilizes_iff_noetherian]
    intro f
    let L : ℕ → Submodule R Vbar := fun k ↦ (f k).comap N₀.mkQ
    have hN₀_le : ∀ k, N₀ ≤ L k := fun k x hx ↦ by
      simp [L, Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero N₀).mpr hx]
    have hL_mono : Monotone L := fun _ _ hab ↦ Submodule.comap_mono (f.monotone hab)
    have hL_map : ∀ k, (L k).map N₀.mkQ = f k := fun k ↦ Submodule.map_comap_eq_self
      (by rw [LinearMap.range_eq_top.mpr N₀.mkQ_surjective]; exact le_top)
    by_cases hall : ∀ k, L k = N₀
    · exact ⟨0, fun m _ ↦ by rw [← hL_map 0, ← hL_map m, hall 0, hall m]⟩
    · push Not at hall
      obtain ⟨k₀, hk₀⟩ := hall
      have hk₀_lt : N₀ < L k₀ := lt_of_le_of_ne (hN₀_le k₀) hk₀.symm
      let K : Submodule S Vbar := sCore (S := S) (L k₀)
      have hK_ne : K ≠ ⊥ := fun hK_bot ↦ hk₀ (le_antisymm (hN₀_max hK_bot hk₀_lt.le) (hN₀_le k₀))
      have hVK_noeth := hVbar_quot K hK_ne
      let _ : Module R (Vbar ⧸ K) := Module.compHom (Vbar ⧸ K) φ
      let π : (Vbar ⧸ K) →ₗ[R] (Vbar ⧸ L k₀) :=
        { toFun := fun q ↦ Quotient.liftOn' q (L k₀).mkQ fun a b hab ↦ by
            rw [Submodule.quotientRel_def] at hab
            exact (Submodule.Quotient.eq (L k₀)).mpr (sCore_le hab)
          map_add' := fun a b ↦ by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K a
            obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K b; rfl
          map_smul' := fun r a ↦ by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K a; rfl }
      have hπ_surj : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L k₀) q
        exact ⟨Submodule.Quotient.mk x, rfl⟩
      have hVL_noeth : IsNoetherian R (Vbar ⧸ L k₀) :=
        @isNoetherian_of_surjective R R (Vbar ⧸ K) (Vbar ⧸ L k₀) _ _ _ _ _ _ (RingHom.id R) _ π
          hπ_surj hVK_noeth
      let g : ℕ →o Submodule R (Vbar ⧸ L k₀) :=
        { toFun := fun k ↦ (L (k₀ + k)).map (L k₀).mkQ
          monotone' := fun _ _ hab ↦ Submodule.map_mono (hL_mono (Nat.add_le_add_left hab k₀)) }
      obtain ⟨k₁, hk₁⟩ := monotone_stabilizes_iff_noetherian.mpr hVL_noeth g
      refine ⟨k₀ + k₁, fun m hm ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hmap_eq : (L (k₀ + k₁)).map (L k₀).mkQ = (L (k₀ + (k₁ + d))).map (L k₀).mkQ :=
        hk₁ (k₁ + d) (Nat.le_add_right k₁ d)
      have hsup1 : L (k₀ + k₁) ⊔ LinearMap.ker (L k₀).mkQ = L (k₀ + k₁) := by
        rw [Submodule.ker_mkQ, sup_eq_left]; exact hL_mono (Nat.le_add_right k₀ k₁)
      have hsup2 : L (k₀ + k₁ + d) ⊔ LinearMap.ker (L k₀).mkQ = L (k₀ + k₁ + d) := by
        rw [Submodule.ker_mkQ, sup_eq_left]; exact hL_mono (by omega)
      have hcomap : ((L (k₀ + k₁)).map (L k₀).mkQ).comap (L k₀).mkQ =
          ((L (k₀ + k₁ + d)).map (L k₀).mkQ).comap (L k₀).mkQ := by rw [Nat.add_assoc, hmap_eq]
      rw [Submodule.comap_map_eq, Submodule.comap_map_eq, hsup1, hsup2] at hcomap
      rw [← hL_map (k₀ + k₁), ← hL_map (k₀ + k₁ + d), hcomap]
  let mPi : Module R (Fin n → Q) :=
    @Pi.module (Fin n) (fun _ ↦ Q) R _ _ (fun i ↦ Module.compHom Q (α i).toRingHom)
  have hPi_noeth : @IsNoetherian R (Fin n → Q) _ _ mPi :=
    @isNoetherian_pi R _ (Fin n) _ (fun _ ↦ Q) _ (fun i ↦ Module.compHom Q (α i).toRingHom)
      fun i ↦ isNoetherian_compHom_of_ringEquiv (α i)
  let Δ : @LinearMap R R _ _ (RingHom.id R) Vbar (Fin n → Q) _ _ _ mPi :=
    @LinearMap.mk R R _ _ (RingHom.id R) Vbar (Fin n → Q) _ _ _ mPi
      ⟨fun x i ↦ N₀.mkQ ((u i : S) • x), fun x y ↦ funext fun i ↦ by rw [smul_add, map_add]; rfl⟩
      fun r x ↦ funext fun i ↦ by
        change N₀.mkQ ((u i : S) • (φ r • x)) = α i r • N₀.mkQ ((u i : S) • x)
        rw [← mul_smul, hnorm i r, mul_smul, ← hsmul_Vbar, map_smul]
  have hΔ_inj : Function.Injective Δ := fun x y hxy ↦ sub_eq_zero.mp <| by
    have hx_core : x - y ∈ sCore (S := S) N₀ :=
      (mem_sCore_iff_units hsmul_Vbar hspan).mpr fun i ↦ by
        rw [smul_sub]
        exact (Submodule.Quotient.eq N₀).mp (congrFun hxy i)
    have hN₀_bot : sCore (S := S) N₀ = ⊥ := hN₀_mem
    rwa [hN₀_bot, Submodule.mem_bot] at hx_core
  exact hU₀_bad (@isNoetherian_of_injective R R Vbar (Fin n → Q) _ _ _ _ _ mPi hPi_noeth
    (RingHom.id R) (RingHom.id R) _ _ Δ hΔ_inj)

private lemma isNoetherian_congr_smul {R V : Type*} [Semiring R] [AddCommMonoid V]
    (m₁ m₂ : Module R V)
    (hsmul : ∀ (r : R) (v : V), @HSMul.hSMul R V V (@instHSMul R V m₁.toSMul) r v =
      @HSMul.hSMul R V V (@instHSMul R V m₂.toSMul) r v) :
    @IsNoetherian R V _ _ m₁ ↔ @IsNoetherian R V _ _ m₂ := by
  let f : @LinearMap R R _ _ (RingHom.id R) V V _ _ m₁ m₂ :=
    @LinearMap.mk R R _ _ (RingHom.id R) V V _ _ m₁ m₂ ⟨fun v ↦ v, fun _ _ ↦ rfl⟩ hsmul
  exact @LinearMap.isNoetherian_iff_of_bijective R V _ _ m₁ R V _ _ m₂ (RingHom.id R) _ f
    Function.bijective_id

/-- **Formanek–Jategaonkar theorem** for finite unit-normalizing extensions: if `φ : R →+* S` is a
finite unit-normalizing extension of associative unital rings and `V` is a left `S`-module with
compatible restricted `R`-action (`∀ r v, r • v = φ r • v`), then `V` is Noetherian over `S` if and
only if `V` is Noetherian over `R`. -/
theorem IsFiniteUnitNormalizing.isNoetherian_iff {R S V : Type*} [Ring R] [Ring S]
    [AddCommGroup V] [Module R V] [Module S V] {φ : R →+* S}
    (hφ : φ.IsFiniteUnitNormalizing) (hsmul : ∀ (r : R) (v : V), r • v = φ r • v) :
    IsNoetherian S V ↔ IsNoetherian R V := by
  refine ⟨fun hSV ↦ ?_, fun hRV ↦ ?_⟩
  · have hcomp : @IsNoetherian R V _ _ (Module.compHom V φ) :=
      isNoetherian_compHom_of_isNoetherian hφ
    exact (isNoetherian_congr_smul (Module.compHom V φ) ‹Module R V›
      fun r v ↦ (hsmul r v).symm).mp hcomp
  · have hwf : WellFoundedGT (Submodule R V) := hRV.wf
    exact isNoetherian_mk (restrictSubmoduleOrderEmbedding hsmul).wellFoundedGT

/-- `Module.compHom` specialization of the Formanek–Jategaonkar theorem requiring only a left
`S`-module structure on `V`. -/
theorem IsFiniteUnitNormalizing.isNoetherian_compHom_iff {R S V : Type*} [Ring R] [Ring S]
    [AddCommGroup V] [Module S V] {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing) :
    IsNoetherian S V ↔ @IsNoetherian R V _ _ (Module.compHom V φ) := by
  let _ : Module R V := Module.compHom V φ
  exact hφ.isNoetherian_iff fun _ _ ↦ rfl

/-- Scalar-tower specialization of the Formanek–Jategaonkar theorem over a commutative base ring
`R` and an `R`-algebra `S`. -/
theorem IsFiniteUnitNormalizing.isNoetherian_iff_of_isScalarTower {R S V : Type*}
    [CommRing R] [Ring S] [Algebra R S] [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] (hφ : (algebraMap R S).IsFiniteUnitNormalizing) :
    IsNoetherian S V ↔ IsNoetherian R V :=
  hφ.isNoetherian_iff fun r v ↦ (algebraMap_smul S r v).symm

/-- `RestrictScalars` specialization of the Formanek–Jategaonkar theorem over a commutative base
ring `R` and an `R`-algebra `S`. -/
theorem IsFiniteUnitNormalizing.isNoetherian_restrictScalars_iff {R S V : Type*}
    [CommRing R] [Ring S] [Algebra R S] [AddCommGroup V] [Module S V]
    (hφ : (algebraMap R S).IsFiniteUnitNormalizing) :
    IsNoetherian S V ↔ IsNoetherian R (RestrictScalars R S V) :=
  hφ.isNoetherian_compHom_iff

/-- Left Noetherian ring ascent along a finite unit-normalizing extension `φ : R →+* S`. -/
theorem IsFiniteUnitNormalizing.isNoetherianRing_codomain {R S : Type*} [Ring R] [Ring S]
    {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing) [IsNoetherianRing R] :
    IsNoetherianRing S := by
  let _ : Module R S := Module.compHom S φ
  have hfin : Module.Finite R S := hφ.finite fun _ _ ↦ rfl
  exact (hφ.isNoetherian_compHom_iff (V := S)).mpr (isNoetherian_of_isNoetherianRing_of_finite R S)

/-- Injective left Noetherian ring descent along a finite unit-normalizing extension `φ : R →+* S`:
if `S` is left Noetherian and `φ` is injective, then `R` is left Noetherian. -/
theorem IsFiniteUnitNormalizing.isNoetherianRing_domain_of_injective {R S : Type*}
    [Ring R] [Ring S] {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing)
    (hinj : Function.Injective φ) [IsNoetherianRing S] :
    IsNoetherianRing R := by
  have hRS : @IsNoetherian R S _ _ (Module.compHom S φ) :=
    (hφ.isNoetherian_compHom_iff (V := S)).mp inferInstance
  let _ : Module R S := Module.compHom S φ
  let f : R →ₗ[R] S :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := fun r x ↦ φ.map_mul r x }
  exact @isNoetherian_of_injective R R R S _ _ _ _ _ _ hRS
    (RingHom.id R) (RingHom.id R) _ _ f hinj

/-- Left Noetherian ring equivalence along an injective finite unit-normalizing extension
`φ : R →+* S`. -/
theorem IsFiniteUnitNormalizing.isNoetherianRing_iff_of_injective {R S : Type*}
    [Ring R] [Ring S] {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing)
    (hinj : Function.Injective φ) :
    IsNoetherianRing S ↔ IsNoetherianRing R :=
  ⟨fun _ ↦ hφ.isNoetherianRing_domain_of_injective hinj,
    fun _ ↦ hφ.isNoetherianRing_codomain⟩

/-- Right Noetherian ring ascent along a finite unit-normalizing extension `φ : R →+* S`. -/
theorem IsFiniteUnitNormalizing.isNoetherianRing_mulOpposite_codomain {R S : Type*}
    [Ring R] [Ring S] {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing) [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherianRing Sᵐᵒᵖ :=
  hφ.op.isNoetherianRing_codomain

/-- Injective right Noetherian ring descent along a finite unit-normalizing extension
`φ : R →+* S`. -/
theorem IsFiniteUnitNormalizing.isNoetherianRing_mulOpposite_domain_of_injective {R S : Type*}
    [Ring R] [Ring S] {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing)
    (hinj : Function.Injective φ) [IsNoetherianRing Sᵐᵒᵖ] :
    IsNoetherianRing Rᵐᵒᵖ :=
  hφ.op.isNoetherianRing_domain_of_injective fun _ _ hab ↦
    MulOpposite.unop_injective (hinj (congrArg MulOpposite.unop hab))

/-- Right Noetherian ring equivalence along an injective finite unit-normalizing extension
`φ : R →+* S`. -/
theorem IsFiniteUnitNormalizing.isNoetherianRing_mulOpposite_iff_of_injective {R S : Type*}
    [Ring R] [Ring S] {φ : R →+* S} (hφ : φ.IsFiniteUnitNormalizing)
    (hinj : Function.Injective φ) :
    IsNoetherianRing Sᵐᵒᵖ ↔ IsNoetherianRing Rᵐᵒᵖ :=
  ⟨fun _ ↦ hφ.isNoetherianRing_mulOpposite_domain_of_injective hinj,
    fun _ ↦ hφ.isNoetherianRing_mulOpposite_codomain⟩

end FormanekJategaonkar

end RingHom

/-! ### Finite-index subgroup ascent and descent over group rings -/

namespace MonoidAlgebra

section GroupRings

/-- For any subgroup `H ≤ G`, the canonical inclusion `MonoidAlgebra R H →+* MonoidAlgebra R G`
induced by `H.subtype` is injective. -/
theorem mapDomainRingHom_subtype_injective {R G : Type*} [Semiring R] [Group G]
    (H : Subgroup G) : Function.Injective (mapDomainRingHom R H.subtype) :=
  mapDomain_injective H.subtype_injective

/-- For any normal subgroup `N ⊴ G` of finite index, the canonical group-ring inclusion
`MonoidAlgebra R N →+* MonoidAlgebra R G` is a finite unit-normalizing extension. -/
theorem isFiniteUnitNormalizing_mapDomainRingHom_subtype {R G : Type*} [Ring R] [Group G]
    (N : Subgroup G) [hN : N.Normal] [N.FiniteIndex] :
    (mapDomainRingHom R N.subtype).IsFiniteUnitNormalizing := by
  classical
  let _ : Fintype (G ⧸ N) := Subgroup.fintypeQuotientOfFiniteIndex
  choose rep hrep using (QuotientGroup.mk_surjective : Function.Surjective (QuotientGroup.mk :
    G → G ⧸ N))
  let u : G ⧸ N → (MonoidAlgebra R G)ˣ := fun q ↦
    ⟨of R G (rep q), of R G (rep q)⁻¹,
      by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
  let α : G ⧸ N → MonoidAlgebra R N ≃+* MonoidAlgebra R N := fun q ↦
    mapDomainRingEquiv R (MulAut.conjNormal (rep q))
  refine RingHom.IsFiniteUnitNormalizing.of_fintype u α (fun q x ↦ ?_) (fun s ↦ ?_)
  · refine Finsupp.induction_linear (motive := fun f ↦
      (u q : MonoidAlgebra R G) * mapDomainRingHom R N.subtype (ofCoeff f) =
        mapDomainRingHom R N.subtype (α q (ofCoeff f)) * (u q : MonoidAlgebra R G))
      x.coeff (by simp) (fun f g hf hg ↦ ?_) (fun n r ↦ ?_)
    · rw [ofCoeff_add, map_add, map_add, map_add, mul_add, add_mul, hf, hg]
    · change single (rep q) 1 * mapDomainRingHom R N.subtype (single n r) =
        mapDomainRingHom R N.subtype
          (mapDomainRingEquiv R (MulAut.conjNormal (rep q)) (single n r)) * single (rep q) 1
      simp only [mapDomainRingHom_apply, mapDomainRingEquiv_single, mapDomain_single,
        single_mul_single, one_mul, mul_one, Subgroup.coe_subtype, MulAut.conjNormal_apply]
      rw [inv_mul_cancel_right]
  · refine Finsupp.induction_linear (motive := fun f ↦ ∃ c : G ⧸ N → MonoidAlgebra R N,
      ofCoeff f = ∑ q, mapDomainRingHom R N.subtype (c q) * (u q : MonoidAlgebra R G))
      s.coeff ⟨0, by simp⟩ (fun f g ⟨cf, hcf⟩ ⟨cg, hcg⟩ ↦ ?_) (fun g r ↦ ?_)
    · refine ⟨cf + cg, ?_⟩
      rw [ofCoeff_add, hcf, hcg, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.add_apply, map_add, add_mul]
    · set q : G ⧸ N := QuotientGroup.mk g
      set t : G := rep q
      have hmem' : t⁻¹ * g ∈ N := QuotientGroup.eq.mp (hrep q)
      have hn_mem : g * t⁻¹ ∈ N := by simpa [mul_assoc] using hN.conj_mem (t⁻¹ * g) hmem' t
      let c : G ⧸ N → MonoidAlgebra R N := Pi.single q (single ⟨g * t⁻¹, hn_mem⟩ r)
      refine ⟨c, ?_⟩
      rw [Fintype.sum_eq_single q fun q' hq' ↦ by simp [c, Pi.single_eq_of_ne hq']]
      change single g r = mapDomainRingHom R N.subtype (c q) * single t 1
      simp only [c, Pi.single_eq_same, mapDomainRingHom_apply, mapDomain_single, single_mul_single,
        mul_one]
      exact congrArg (single · r) (inv_mul_cancel_right g t).symm

private lemma isFiniteUnitNormalizing_normalCore_subgroupOf {R G : Type*} [Ring R] [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    (mapDomainRingHom R (H.normalCore.subgroupOf H).subtype).IsFiniteUnitNormalizing := by
  have : (H.normalCore.subgroupOf H).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer H.normalCore_le).mpr
      Subgroup.le_normalizer_of_normal
  exact isFiniteUnitNormalizing_mapDomainRingHom_subtype (H.normalCore.subgroupOf H)

/-- `Module.compHom` version of finite-index subgroup ascent and descent over group rings: for any
associative unital ring `R`, group `G`, subgroup `H ≤ G` of finite index, and left
`MonoidAlgebra R G`-module `V`, `V` is Noetherian over `MonoidAlgebra R G` if and only if `V` is
Noetherian over `MonoidAlgebra R H` via `mapDomainRingHom R H.subtype`. -/
theorem isNoetherian_compHom_iff_of_finiteIndex {R G V : Type*} [Ring R] [Group G]
    (H : Subgroup G) [H.FiniteIndex] [AddCommGroup V] [Module (MonoidAlgebra R G) V] :
    IsNoetherian (MonoidAlgebra R G) V ↔
      @IsNoetherian (MonoidAlgebra R H) V _ _
        (Module.compHom V (mapDomainRingHom R H.subtype)) := by
  have hNG := isFiniteUnitNormalizing_mapDomainRingHom_subtype (R := R) H.normalCore
  have hKH := isFiniteUnitNormalizing_normalCore_subgroupOf (R := R) H
  let eAlg : MonoidAlgebra R H.normalCore ≃+* MonoidAlgebra R (H.normalCore.subgroupOf H) :=
    mapDomainRingEquiv R (Subgroup.subgroupOfEquivOfLe H.normalCore_le).symm
  have hNH_eq : ∀ x : MonoidAlgebra R H.normalCore,
      mapDomainRingHom R H.subtype
        (mapDomainRingHom R (H.normalCore.subgroupOf H).subtype (eAlg x)) =
        mapDomainRingHom R H.normalCore.subtype x := fun x ↦ by
    change ((mapDomainRingHom R H.subtype).comp
      ((mapDomainRingHom R (H.normalCore.subgroupOf H).subtype).comp eAlg.toRingHom)) x =
      mapDomainRingHom R H.normalCore.subtype x
    congr 1
    rw [toRingHom_mapDomainRingEquiv, ← mapDomainRingHom_comp, ← mapDomainRingHom_comp]
    congr 1
  have h1 : IsNoetherian (MonoidAlgebra R G) V ↔
      @IsNoetherian (MonoidAlgebra R H.normalCore) V _ _
        (Module.compHom V (mapDomainRingHom R H.normalCore.subtype)) :=
    hNG.isNoetherian_compHom_iff
  let _ : Module (MonoidAlgebra R H) V := Module.compHom V (mapDomainRingHom R H.subtype)
  have h2 : IsNoetherian (MonoidAlgebra R H) V ↔
      @IsNoetherian (MonoidAlgebra R H.normalCore) V _ _
        (Module.compHom V
          ((mapDomainRingHom R (H.normalCore.subgroupOf H).subtype).comp eAlg.toRingHom)) :=
    (hKH.comp_ringEquiv eAlg).isNoetherian_compHom_iff
  let m₁ : Module (MonoidAlgebra R H.normalCore) V :=
    @Module.compHom (MonoidAlgebra R H) (MonoidAlgebra R H.normalCore) V _ _
      (Module.compHom V (mapDomainRingHom R H.subtype)) _
      ((mapDomainRingHom R (H.normalCore.subgroupOf H).subtype).comp eAlg.toRingHom)
  let m₂ : Module (MonoidAlgebra R H.normalCore) V :=
    Module.compHom V (mapDomainRingHom R H.normalCore.subtype)
  have hcongr : @IsNoetherian (MonoidAlgebra R H.normalCore) V _ _ m₁ ↔
      @IsNoetherian (MonoidAlgebra R H.normalCore) V _ _ m₂ := by
    let f : @LinearMap (MonoidAlgebra R H.normalCore) (MonoidAlgebra R H.normalCore) _ _
        (RingHom.id _) V V _ _ m₁ m₂ :=
      @LinearMap.mk (MonoidAlgebra R H.normalCore) (MonoidAlgebra R H.normalCore) _ _
        (RingHom.id _) V V _ _ m₁ m₂ ⟨fun v ↦ v, fun _ _ ↦ rfl⟩
        fun x v ↦ congrArg (· • v) (hNH_eq x)
    exact @LinearMap.isNoetherian_iff_of_bijective
      (MonoidAlgebra R H.normalCore) V _ _ m₁ (MonoidAlgebra R H.normalCore) V _ _ m₂
      (RingHom.id _) _ f Function.bijective_id
  exact h1.trans (hcongr.symm.trans h2.symm)

/-- Finite-index subgroup ascent and descent for left `MonoidAlgebra R G`-modules with any
compatible `MonoidAlgebra R H`-module structure. -/
theorem isNoetherian_iff_of_finiteIndex {R G V : Type*} [Ring R] [Group G]
    (H : Subgroup G) [H.FiniteIndex] [AddCommGroup V]
    [mH : Module (MonoidAlgebra R H) V] [Module (MonoidAlgebra R G) V]
    (hsmul : ∀ (x : MonoidAlgebra R H) (v : V), x • v = mapDomainRingHom R H.subtype x • v) :
    IsNoetherian (MonoidAlgebra R G) V ↔ IsNoetherian (MonoidAlgebra R H) V := by
  rw [isNoetherian_compHom_iff_of_finiteIndex (R := R) H]
  let m₁ : Module (MonoidAlgebra R H) V := Module.compHom V (mapDomainRingHom R H.subtype)
  let f : @LinearMap (MonoidAlgebra R H) (MonoidAlgebra R H) _ _ (RingHom.id _) V V _ _ m₁ mH :=
    @LinearMap.mk (MonoidAlgebra R H) (MonoidAlgebra R H) _ _ (RingHom.id _) V V _ _ m₁ mH
      ⟨fun v ↦ v, fun _ _ ↦ rfl⟩ fun x v ↦ (hsmul x v).symm
  exact @LinearMap.isNoetherian_iff_of_bijective
    (MonoidAlgebra R H) V _ _ m₁ (MonoidAlgebra R H) V _ _ mH (RingHom.id _) _ f
    Function.bijective_id

/-- `RestrictScalars` specialization of finite-index subgroup ascent and descent over commutative
group rings, requiring only `[Module (MonoidAlgebra R G) V]`. -/
theorem isNoetherian_restrictScalars_iff_of_finiteIndex {R G V : Type*} [CommRing R] [CommGroup G]
    (H : Subgroup G) [H.FiniteIndex] [AddCommGroup V] [Module (MonoidAlgebra R G) V] :
    let _ : Algebra (MonoidAlgebra R H) (MonoidAlgebra R G) :=
      (mapDomainRingHom R H.subtype).toAlgebra
    IsNoetherian (MonoidAlgebra R G) V ↔
      IsNoetherian (MonoidAlgebra R H)
        (RestrictScalars (MonoidAlgebra R H) (MonoidAlgebra R G) V) := by
  let _ : Algebra (MonoidAlgebra R H) (MonoidAlgebra R G) :=
    (mapDomainRingHom R H.subtype).toAlgebra
  exact isNoetherian_compHom_iff_of_finiteIndex H

/-- For any associative unital ring `R`, group `G`, and subgroup `H ≤ G` of finite index,
`MonoidAlgebra R G` is left Noetherian if and only if `MonoidAlgebra R H` is left Noetherian. -/
theorem isNoetherianRing_iff_of_finiteIndex {R G : Type*} [Ring R] [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    IsNoetherianRing (MonoidAlgebra R G) ↔ IsNoetherianRing (MonoidAlgebra R H) := by
  have hNG := isFiniteUnitNormalizing_mapDomainRingHom_subtype (R := R) H.normalCore
  have hKH := isFiniteUnitNormalizing_normalCore_subgroupOf (R := R) H
  let eKN := mapDomainRingEquiv R (Subgroup.subgroupOfEquivOfLe H.normalCore_le)
  have hGN :=
    hNG.isNoetherianRing_iff_of_injective (mapDomainRingHom_subtype_injective H.normalCore)
  have hHK := hKH.isNoetherianRing_iff_of_injective
    (mapDomainRingHom_subtype_injective (H.normalCore.subgroupOf H))
  have hKN : IsNoetherianRing (MonoidAlgebra R H.normalCore) ↔
      IsNoetherianRing (MonoidAlgebra R (H.normalCore.subgroupOf H)) :=
    ⟨fun _ ↦ isNoetherianRing_of_ringEquiv _ eKN.symm,
      fun _ ↦ isNoetherianRing_of_ringEquiv _ eKN⟩
  exact hGN.trans (hKN.trans hHK.symm)

/-- Right Noetherian ring equivalence for group rings over a finite-index subgroup `H ≤ G`. -/
theorem isNoetherianRing_mulOpposite_iff_of_finiteIndex {R G : Type*} [Ring R] [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ ↔ IsNoetherianRing (MonoidAlgebra R H)ᵐᵒᵖ := by
  have hNG := isFiniteUnitNormalizing_mapDomainRingHom_subtype (R := R) H.normalCore
  have hKH := isFiniteUnitNormalizing_normalCore_subgroupOf (R := R) H
  let eKN := (mapDomainRingEquiv R (Subgroup.subgroupOfEquivOfLe H.normalCore_le)).op
  have hGN := hNG.isNoetherianRing_mulOpposite_iff_of_injective
    (mapDomainRingHom_subtype_injective H.normalCore)
  have hHK := hKH.isNoetherianRing_mulOpposite_iff_of_injective
    (mapDomainRingHom_subtype_injective (H.normalCore.subgroupOf H))
  have hKN : IsNoetherianRing (MonoidAlgebra R H.normalCore)ᵐᵒᵖ ↔
      IsNoetherianRing (MonoidAlgebra R (H.normalCore.subgroupOf H))ᵐᵒᵖ :=
    ⟨fun _ ↦ isNoetherianRing_of_ringEquiv _ eKN.symm,
      fun _ ↦ isNoetherianRing_of_ringEquiv _ eKN⟩
  exact hGN.trans (hKN.trans hHK.symm)

/-- Unconditional augmentation descent: for any associative unital ring `R` and group `G`, if the
group ring `MonoidAlgebra R G` is left Noetherian, then `R` is left Noetherian. -/
theorem isNoetherianRing_of_isNoetherianRing_group {R G : Type*} [Ring R] [Group G]
    [IsNoetherianRing (MonoidAlgebra R G)] : IsNoetherianRing R := by
  let ε : MonoidAlgebra R G →+* R :=
    liftNCRingHom (RingHom.id R) (1 : G →* R) fun _ _ ↦ Commute.one_right _
  exact isNoetherianRing_of_surjective (MonoidAlgebra R G) R ε fun r ↦ ⟨single 1 r, by simp [ε]⟩

/-- Unconditional right Noetherian augmentation descent: for any associative unital ring `R` and
group `G`, if `(MonoidAlgebra R G)ᵐᵒᵖ` is left Noetherian, then `Rᵐᵒᵖ` is left Noetherian. -/
theorem isNoetherianRing_mulOpposite_of_isNoetherianRing_group {R G : Type*} [Ring R] [Group G]
    [IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ] : IsNoetherianRing Rᵐᵒᵖ := by
  let ε : (MonoidAlgebra R G)ᵐᵒᵖ →+* Rᵐᵒᵖ :=
    (liftNCRingHom (RingHom.id R) (1 : G →* R) fun _ _ ↦ Commute.one_right _).op
  exact isNoetherianRing_of_surjective (MonoidAlgebra R G)ᵐᵒᵖ Rᵐᵒᵖ ε fun r ↦
    ⟨MulOpposite.op (single 1 r.unop), MulOpposite.unop_injective (by simp [ε])⟩

/-- Over a finite group `G`, the group ring `MonoidAlgebra R G` is left Noetherian if and only if
the coefficient ring `R` is left Noetherian. -/
@[simp]
theorem isNoetherianRing_iff_of_finite {R G : Type*} [Ring R] [Group G] [_root_.Finite G] :
    IsNoetherianRing (MonoidAlgebra R G) ↔ IsNoetherianRing R := by
  rw [isNoetherianRing_iff_of_finiteIndex (⊥ : Subgroup G)]
  let e : MonoidAlgebra R (⊥ : Subgroup G) ≃+* R := uniqueRingEquiv (⊥ : Subgroup G)
  exact ⟨fun _ ↦ isNoetherianRing_of_ringEquiv _ e, fun _ ↦ isNoetherianRing_of_ringEquiv _ e.symm⟩

/-- Over a finite group `G`, the group ring `MonoidAlgebra R G` is right Noetherian (i.e.
`(MonoidAlgebra R G)ᵐᵒᵖ` is left Noetherian) if and only if `R` is right Noetherian. -/
@[simp]
theorem isNoetherianRing_mulOpposite_iff_of_finite {R G : Type*} [Ring R] [Group G]
    [_root_.Finite G] :
    IsNoetherianRing (MonoidAlgebra R G)ᵐᵒᵖ ↔ IsNoetherianRing Rᵐᵒᵖ := by
  rw [isNoetherianRing_mulOpposite_iff_of_finiteIndex (⊥ : Subgroup G)]
  let e := (uniqueRingEquiv (R := R) (⊥ : Subgroup G)).op
  exact ⟨fun _ ↦ isNoetherianRing_of_ringEquiv _ e, fun _ ↦ isNoetherianRing_of_ringEquiv _ e.symm⟩

end GroupRings

end MonoidAlgebra

/-! ### Concrete noncommutative, group-ring, and non-vacuity witnesses -/

section Witnesses

/-- `Matrix (Fin 2) (Fin 2) ℤ` is noncommutative, witnessed by the elementary matrices `E₀₁` and
`E₁₀`. -/
theorem Matrix.exists_mul_ne_mul_fin_two_int :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, fun h ↦ ?_⟩
  have h00 := congrArg (fun M ↦ M 0 0) h
  simp [A, B, Matrix.mul_apply] at h00

/-- `Matrix (Fin 2) (Fin 2) ℤ` is finitely generated as a `ℤ`-module. -/
theorem Matrix.module_finite_fin_two_int : Module.Finite ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  inferInstance

/-- `ℤ` acts faithfully on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem Matrix.faithfulSMul_fin_two_int : FaithfulSMul ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨fun hab ↦ by simpa using congrArg (fun M ↦ M 0 0) (hab 1)⟩

/-- `Matrix (Fin 2) (Fin 2) ℤ` is left Noetherian. -/
theorem Matrix.isNoetherianRing_fin_two_int : IsNoetherianRing (Matrix (Fin 2) (Fin 2) ℤ) :=
  IsNoetherianRing.of_finite ℤ (Matrix (Fin 2) (Fin 2) ℤ)

/-- `Matrix (Fin 2) (Fin 2) ℤ` is right Noetherian. -/
theorem Matrix.isNoetherianRing_mulOpposite_fin_two_int :
    IsNoetherianRing (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ :=
  IsNoetherianRing.of_finite ℤ (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ

/-- For every finite group `G`, the integral group ring `MonoidAlgebra ℤ G` is left Noetherian. -/
theorem MonoidAlgebra.isNoetherianRing_int_of_finite {G : Type*} [Group G] [_root_.Finite G] :
    IsNoetherianRing (MonoidAlgebra ℤ G) :=
  MonoidAlgebra.isNoetherianRing_iff_of_finite.mpr inferInstance

/-- For every finite group `G`, the integral group ring `MonoidAlgebra ℤ G` is right Noetherian. -/
theorem MonoidAlgebra.isNoetherianRing_mulOpposite_int_of_finite {G : Type*} [Group G]
    [_root_.Finite G] : IsNoetherianRing (MonoidAlgebra ℤ G)ᵐᵒᵖ :=
  MonoidAlgebra.isNoetherianRing_mulOpposite_iff_of_finite.mpr inferInstance

/-- Over the non-Noetherian polynomial ring `MvPolynomial ℕ ℚ` in infinitely many variables, the
group ring `MonoidAlgebra (MvPolynomial ℕ ℚ) G` is never left Noetherian for any group `G`. -/
theorem MonoidAlgebra.not_isNoetherianRing_mvPolynomial_nat_rat {G : Type*} [Group G] :
    ¬ IsNoetherianRing (MonoidAlgebra (MvPolynomial ℕ ℚ) G) := fun _ ↦
  not_finite_iff_infinite.mpr inferInstance (MvPolynomial.isNoetherianRing_iff.mp
    (MonoidAlgebra.isNoetherianRing_of_isNoetherianRing_group (R := MvPolynomial ℕ ℚ) (G := G))).2

/-- Over `MvPolynomial ℕ ℚ`, the group ring `MonoidAlgebra (MvPolynomial ℕ ℚ) G` is never right
Noetherian for any group `G`. -/
theorem MonoidAlgebra.not_isNoetherianRing_mulOpposite_mvPolynomial_nat_rat {G : Type*} [Group G] :
    ¬ IsNoetherianRing (MonoidAlgebra (MvPolynomial ℕ ℚ) G)ᵐᵒᵖ := fun _ ↦ by
  have hop := MonoidAlgebra.isNoetherianRing_mulOpposite_of_isNoetherianRing_group
    (R := MvPolynomial ℕ ℚ) (G := G)
  exact not_finite_iff_infinite.mpr inferInstance (MvPolynomial.isNoetherianRing_iff.mp
    (isNoetherianRing_of_ringEquiv _ (RingEquiv.toOpposite (MvPolynomial ℕ ℚ)).symm)).2

/-- Over any nontrivial commutative ring `R`, the constant-polynomial embedding
`Polynomial.C : R →+* Polynomial R` is not a finite unit-normalizing extension, because
`Polynomial R` is not finitely generated as an `R`-module. -/
theorem Polynomial.not_isFiniteUnitNormalizing_C {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ (Polynomial.C : R →+* Polynomial R).IsFiniteUnitNormalizing := by
  intro hC
  obtain ⟨s, hs⟩ := (hC.finite fun r _ ↦ Polynomial.smul_eq_C_mul r).fg_top
  classical
  let d : ℕ := s.sup Polynomial.natDegree
  have hmem : (Polynomial.X ^ (d + 1) : Polynomial R) ∈
      Submodule.span R (s : Set (Polynomial R)) := by rw [hs]; trivial
  have hdeg_le : ∀ p ∈ Submodule.span R (s : Set (Polynomial R)), p.natDegree ≤ d := fun p hp ↦
    Submodule.span_induction (fun q hq ↦ Finset.le_sup (Finset.mem_coe.mp hq))
      (by simp) (fun a b _ _ ha hb ↦ (Polynomial.natDegree_add_le a b).trans (max_le ha hb))
      (fun r a _ ha ↦ (Polynomial.natDegree_smul_le r a).trans ha) hp
  have hbad := hdeg_le (Polynomial.X ^ (d + 1)) hmem
  rw [Polynomial.natDegree_X_pow] at hbad
  exact Nat.not_succ_le_self d hbad

/-- Active `[Nontrivial]` positive witness: `RingHom.id ℤ : ℤ →+* ℤ` is a finite unit-normalizing
extension on a nontrivial ring. -/
theorem RingHom.exists_isFiniteUnitNormalizing_int :
    ∃ φ : ℤ →+* ℤ, φ.IsFiniteUnitNormalizing :=
  ⟨RingHom.id ℤ, RingHom.isFiniteUnitNormalizing_id⟩

/-- Non-surjective `[Nontrivial]` positive witness: the inclusion of the trivial-subgroup group ring
into `MonoidAlgebra ℤ (Multiplicative (ZMod 2))` is a proper injective finite unit-normalizing
extension. -/
theorem RingHom.exists_isFiniteUnitNormalizing_zmod_two_groupRing :
    ∃ φ : MonoidAlgebra ℤ (⊥ : Subgroup (Multiplicative (ZMod 2))) →+*
        MonoidAlgebra ℤ (Multiplicative (ZMod 2)),
      Function.Injective φ ∧ ¬ Function.Surjective φ ∧ φ.IsFiniteUnitNormalizing := by
  let H : Subgroup (Multiplicative (ZMod 2)) := ⊥
  refine ⟨MonoidAlgebra.mapDomainRingHom ℤ H.subtype,
    MonoidAlgebra.mapDomainRingHom_subtype_injective H, ?_,
    MonoidAlgebra.isFiniteUnitNormalizing_mapDomainRingHom_subtype H⟩
  intro hsurj
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  obtain ⟨x, hx⟩ := hsurj (MonoidAlgebra.single g 1)
  have hcoeff := congrArg (fun y ↦ y.coeff g) hx
  have hg_ne : g ≠ 1 := fun heq ↦
    one_ne_zero (congrArg (Multiplicative.toAdd : Multiplicative (ZMod 2) → ZMod 2) heq)
  have hzero : (MonoidAlgebra.mapDomainRingHom ℤ H.subtype x).coeff g = 0 := by
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain]
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨⟨_, hh⟩, rfl⟩
    exact hg_ne (Subgroup.mem_bot.mp hh)
  rw [hzero, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
  exact zero_ne_one hcoeff

/-- Active `[Nontrivial]` negative witness: `Polynomial.C : ℤ →+* Polynomial ℤ` is an injective
homomorphism between nontrivial rings that is not a finite unit-normalizing extension. -/
theorem RingHom.exists_not_isFiniteUnitNormalizing_int :
    ∃ φ : ℤ →+* Polynomial ℤ, Function.Injective φ ∧ ¬ φ.IsFiniteUnitNormalizing :=
  ⟨Polynomial.C, Polynomial.C_injective, Polynomial.not_isFiniteUnitNormalizing_C⟩

end Witnesses

end
