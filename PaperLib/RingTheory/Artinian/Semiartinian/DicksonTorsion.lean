module

public import PaperLib.RingTheory.Artinian.Semiartinian.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Dickson Torsion Submodule and Dickson Splitting Properties

The Dickson torsion submodule `PaperLib.Module.dicksonTorsion R M` of a left `R`-module `M` is the
supremum of all semiartinian submodules of `M` (the torsion radical of the localizing Serre
subcategory of semiartinian left `R`-modules). A module `M` has the **Dickson splitting
property** (`PaperLib.Module.HasDicksonSplitting R M`) if `PaperLib.Module.dicksonTorsion R M` is
a direct summand of `M`. A ring `R` has `PaperLib.Ring.HasLeftDicksonSplitting R` (resp.
`PaperLib.Ring.HasCyclicLeftDicksonSplitting R`) if every left `R`-module in the same universe
(resp. every cyclic quotient `R ⧸ I`) has Dickson splitting.

## Main declarations

- **Dickson torsion**: `PaperLib.Module.dicksonTorsion` (`_def`, `le_dicksonTorsion`,
  `dicksonTorsion_le`, `dicksonTorsion_le_iff`, `instIsSemiartinianDicksonTorsion`,
  `le_dicksonTorsion_iff_isSemiartinian`, `mem_dicksonTorsion_iff_isSemiartinian_span`,
  `dicksonTorsion_eq_top_iff`, `dicksonTorsion_eq_top`, `socle_le_dicksonTorsion`,
  `dicksonTorsion_eq_bot_iff_socle_eq_bot`, `loewyNat_le_dicksonTorsion`,
  `loewyOmega_le_dicksonTorsion`).
- **Radical & uniqueness**: `PaperLib.Module.socle_quotient_dicksonTorsion_eq_bot`,
  `PaperLib.Module.dicksonTorsion_quotient_dicksonTorsion_eq_bot`,
  `PaperLib.Module.eq_dicksonTorsion_of_isSemiartinian_of_socle_quotient_eq_bot`,
  `PaperLib.Module.eq_dicksonTorsion_of_isCompl`,
  `PaperLib.Module.eq_dicksonTorsion_of_isCompl_of_dicksonTorsion_eq_bot`.
- **Functoriality & change of rings**: `PaperLib.Module.map_dicksonTorsion_le`,
  `PaperLib.Module.dicksonTorsion_le_comap`, `PaperLib.Module.isFullyInvariant_dicksonTorsion`,
  `PaperLib.Module.map_dicksonTorsion_linearEquiv`,
  `PaperLib.Module.comap_subtype_dicksonTorsion`, `PaperLib.Module.map_subtype_dicksonTorsion`,
  `PaperLib.Module.map_subtype_dicksonTorsion_dicksonTorsion`,
  `PaperLib.Module.dicksonTorsion_prod`, `PaperLib.Module.mem_dicksonTorsion_prod_iff`,
  `PaperLib.Module.dicksonTorsion_compHom_of_surjective`,
  `PaperLib.Module.mem_dicksonTorsion_compHom_iff_of_surjective`.
- **Splitting properties**: `PaperLib.Module.HasDicksonSplitting` (`_def`, `of_isSemiartinian`,
  `of_dicksonTorsion_eq_bot`, `of_socle_eq_bot`, `of_linearEquiv`, `_iff_of_linearEquiv`, `prod`,
  `hasDicksonSplitting_compHom_iff_of_surjective`), `PaperLib.Ring.HasLeftDicksonSplitting`
  (`_def`, `hasDicksonSplitting`, `hasCyclicLeftDicksonSplitting`, `of_isSemiartinian`,
  `of_surjective`, `of_ringEquiv`, `_iff_of_ringEquiv`),
  `PaperLib.Ring.HasCyclicLeftDicksonSplitting` (`_def`, `hasDicksonSplitting_of_cyclic`,
  `_iff_forall_cyclic`, `of_surjective`, `of_ringEquiv`, `_iff_of_ringEquiv`).
- **Witnesses**: `PaperLib.Module.dicksonTorsion_zmod_two_eq_top`,
  `PaperLib.Module.dicksonTorsion_int_eq_bot`, `PaperLib.Module.mem_dicksonTorsion_int_iff`,
  `PaperLib.Ring.hasLeftDicksonSplitting_of_divisionRing`,
  `PaperLib.Ring.hasLeftDicksonSplitting_rat`,
  `PaperLib.Ring.hasCyclicLeftDicksonSplitting_int`,
  `PaperLib.Ring.not_hasLeftDicksonSplitting_int`.

## References

- S. E. Dickson, *A Torsion Theory for Abelian Categories*, Trans. Amer. Math. Soc. 121 (1966),
  223–235, DOI `10.1090/s0002-9947-1966-0191935-0`.
- B. Stenström, *Rings of Quotients*, Grundlehren der mathematischen Wissenschaften 217,
  Springer, 1975, DOI `10.1007/978-3-642-66066-5`.
- F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer, 1992, DOI `10.1007/978-1-4612-4418-9`.
- C. C. Faith, *Lectures on Injective Modules and Quotient Rings*, Lecture Notes in Mathematics 49,
  Springer, 1967, DOI `10.1007/bfb0074319`.
-/

public section

universe u v w

namespace PaperLib

/-! ### Section 1: The Dickson torsion submodule -/

namespace Module

section Basic

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- The **Dickson torsion submodule** of a left `R`-module `M`: the supremum of all semiartinian
submodules of `M`. -/
@[expose]
def dicksonTorsion : Submodule R M :=
  sSup {N : Submodule R M | IsSemiartinian R N}

/-- Definitional formula for `PaperLib.Module.dicksonTorsion`. -/
theorem dicksonTorsion_def :
    dicksonTorsion R M = sSup {N : Submodule R M | IsSemiartinian R N} := rfl

variable {R M}

/-- Every semiartinian submodule of `M` is contained in `dicksonTorsion R M`. -/
theorem le_dicksonTorsion {N : Submodule R M} (hN : IsSemiartinian R N) :
    N ≤ dicksonTorsion R M := le_sSup hN

/-- A submodule containing every semiartinian submodule contains `dicksonTorsion R M`. -/
theorem dicksonTorsion_le {N : Submodule R M}
    (h : ∀ K : Submodule R M, IsSemiartinian R K → K ≤ N) : dicksonTorsion R M ≤ N := sSup_le h

/-- `dicksonTorsion R M ≤ N` if and only if every semiartinian submodule of `M` lies in `N`. -/
theorem dicksonTorsion_le_iff {N : Submodule R M} :
    dicksonTorsion R M ≤ N ↔ ∀ K : Submodule R M, IsSemiartinian R K → K ≤ N :=
  ⟨fun h _ hK ↦ (le_dicksonTorsion hK).trans h, dicksonTorsion_le⟩

/-- The Dickson torsion submodule `dicksonTorsion R M` is itself semiartinian. -/
instance instIsSemiartinianDicksonTorsion : IsSemiartinian R (dicksonTorsion R M) :=
  isSemiartinian_sSup _ fun _ hN ↦ hN

/-- A submodule `N` of `M` lies in `dicksonTorsion R M` if and only if `N` is semiartinian. -/
theorem le_dicksonTorsion_iff_isSemiartinian {N : Submodule R M} :
    N ≤ dicksonTorsion R M ↔ IsSemiartinian R N :=
  ⟨fun h ↦ IsSemiartinian.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h),
    le_dicksonTorsion⟩

/-- An element `x : M` lies in `dicksonTorsion R M` iff its cyclic span is semiartinian. -/
theorem mem_dicksonTorsion_iff_isSemiartinian_span {x : M} :
    x ∈ dicksonTorsion R M ↔ IsSemiartinian R (Submodule.span R {x}) := by
  rw [← Submodule.span_singleton_le_iff_mem, le_dicksonTorsion_iff_isSemiartinian]

/-- `dicksonTorsion R M = ⊤` if and only if `M` is semiartinian. -/
theorem dicksonTorsion_eq_top_iff : dicksonTorsion R M = ⊤ ↔ IsSemiartinian R M := by
  rw [← top_le_iff, le_dicksonTorsion_iff_isSemiartinian,
    isSemiartinian_iff_of_linearEquiv Submodule.topEquiv]

/-- The Dickson torsion submodule of a semiartinian module is `⊤`. -/
@[simp]
theorem dicksonTorsion_eq_top [IsSemiartinian R M] : dicksonTorsion R M = ⊤ :=
  dicksonTorsion_eq_top_iff.mpr inferInstance

variable (R M) in
/-- The socle `TauCeti.socle R M` is contained in `dicksonTorsion R M`. -/
theorem socle_le_dicksonTorsion : TauCeti.socle R M ≤ dicksonTorsion R M :=
  le_dicksonTorsion inferInstance

/-- `dicksonTorsion R M = ⊥` if and only if `TauCeti.socle R M = ⊥`. -/
theorem dicksonTorsion_eq_bot_iff_socle_eq_bot :
    dicksonTorsion R M = ⊥ ↔ TauCeti.socle R M = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp (h ▸ socle_le_dicksonTorsion R M),
    fun hsoc ↦ by_contra fun hne ↦ ?_⟩
  have : Nontrivial (dicksonTorsion R M) := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hmap := TauCeti.map_subtype_socle (dicksonTorsion R M)
  rw [hsoc, inf_bot_eq] at hmap
  exact IsSemiartinian.socle_ne_bot_of_nontrivial (R := R) (M := dicksonTorsion R M)
    (Submodule.map_injective_of_injective (dicksonTorsion R M).subtype_injective
      (by simpa using hmap))

variable (R M) in
/-- Every finite Loewy submodule `loewyNat R M n` is contained in `dicksonTorsion R M`. -/
theorem loewyNat_le_dicksonTorsion (n : ℕ) : loewyNat R M n ≤ dicksonTorsion R M := by
  refine le_dicksonTorsion (IsSemiartinian.of_hasFiniteLoewyLength ⟨n, ?_⟩)
  rw [← comap_loewyNat_of_injective (loewyNat R M n).subtype (loewyNat R M n).subtype_injective n]
  exact Submodule.comap_subtype_self _

variable (R M) in
/-- The `ω`-th Loewy submodule `loewyOmega R M` is contained in `dicksonTorsion R M`. -/
theorem loewyOmega_le_dicksonTorsion : loewyOmega R M ≤ dicksonTorsion R M :=
  loewyOmega_def R M ▸ iSup_le (loewyNat_le_dicksonTorsion R M)

end Basic

/-! ### Section 2: Functoriality, radical property, and characterizations -/

section Functoriality

variable {R : Type u} {M : Type v} {M' : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- Every `R`-linear map `f : M →ₗ[R] M'` maps `dicksonTorsion R M` into `dicksonTorsion R M'`. -/
theorem map_dicksonTorsion_le (f : M →ₗ[R] M') :
    (dicksonTorsion R M).map f ≤ dicksonTorsion R M' := by
  rw [← LinearMap.range_domRestrict]
  exact le_dicksonTorsion (IsSemiartinian.of_surjective
    (f.domRestrict (dicksonTorsion R M)).rangeRestrict
    (f.domRestrict (dicksonTorsion R M)).surjective_rangeRestrict)

/-- Every `R`-linear map `f` satisfies `dicksonTorsion R M ≤ (dicksonTorsion R M').comap f`. -/
theorem dicksonTorsion_le_comap (f : M →ₗ[R] M') :
    dicksonTorsion R M ≤ (dicksonTorsion R M').comap f :=
  Submodule.map_le_iff_le_comap.mp (map_dicksonTorsion_le f)

variable (R M) in
/-- The Dickson torsion submodule is a fully invariant submodule of `M`. -/
theorem isFullyInvariant_dicksonTorsion : (dicksonTorsion R M).IsFullyInvariant :=
  fun f ↦ dicksonTorsion_le_comap f

/-- Every `R`-linear equivalence `e` maps `dicksonTorsion R M` onto `dicksonTorsion R M'`. -/
@[simp]
theorem map_dicksonTorsion_linearEquiv (e : M ≃ₗ[R] M') :
    (dicksonTorsion R M).map (e : M →ₗ[R] M') = dicksonTorsion R M' := by
  refine le_antisymm (map_dicksonTorsion_le (e : M →ₗ[R] M')) ?_
  have h := Submodule.map_mono (f := (e : M →ₗ[R] M'))
    (map_dicksonTorsion_le (e.symm : M' →ₗ[R] M))
  rwa [← Submodule.map_comp, e.comp_symm, Submodule.map_id] at h

/-- Pulling back `dicksonTorsion R M` along `N.subtype` recovers `dicksonTorsion R N`. -/
@[simp]
theorem comap_subtype_dicksonTorsion (N : Submodule R M) :
    (dicksonTorsion R M).comap N.subtype = dicksonTorsion R N := by
  refine le_antisymm ?_ (dicksonTorsion_le_comap N.subtype)
  rw [le_dicksonTorsion_iff_isSemiartinian]
  refine IsSemiartinian.of_injective
    ((N.subtype.comp ((dicksonTorsion R M).comap N.subtype).subtype).codRestrict
      (dicksonTorsion R M) fun x ↦ Submodule.mem_comap.mp x.2) fun x y hxy ↦ ?_
  exact Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val hxy))

/-- For every submodule `N`, `(dicksonTorsion R N).map N.subtype = N ⊓ dicksonTorsion R M`. -/
theorem map_subtype_dicksonTorsion (N : Submodule R M) :
    (dicksonTorsion R N).map N.subtype = N ⊓ dicksonTorsion R M := by
  rw [← comap_subtype_dicksonTorsion, Submodule.map_comap_subtype]

variable (R M) in
/-- Idempotence of `dicksonTorsion`: the image of `dicksonTorsion R (dicksonTorsion R M)` in `M`
equals `dicksonTorsion R M`. -/
theorem map_subtype_dicksonTorsion_dicksonTorsion :
    (dicksonTorsion R (dicksonTorsion R M)).map (dicksonTorsion R M).subtype =
      dicksonTorsion R M := by
  rw [dicksonTorsion_eq_top (M := dicksonTorsion R M), Submodule.map_subtype_top]

variable (R M) in
/-- The quotient `M ⧸ dicksonTorsion R M` has zero socle. -/
@[simp]
theorem socle_quotient_dicksonTorsion_eq_bot :
    TauCeti.socle R (M ⧸ dicksonTorsion R M) = ⊥ := by
  let T : Submodule R M := dicksonTorsion R M
  let L : Submodule R M := Submodule.loewyStep T
  have : IsSemiartinian R (T.comap L.subtype) := IsSemiartinian.of_linearEquiv
    ((Submodule.comap_equiv_self_of_inj_of_le L.subtype_injective
      (by simpa using Submodule.le_loewyStep T)).symm)
  have : IsSemisimpleModule R (L ⧸ T.comap L.subtype) :=
    Submodule.isSemisimpleModule_quotient_loewyStep T
  have hLle : L ≤ T := le_dicksonTorsion
    (IsSemiartinian.of_submodule_and_quotient (N := T.comap L.subtype))
  rw [eq_bot_iff]; intro y hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T y
  exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero T).mpr (hLle hy))

variable (R M) in
/-- Radical property: the Dickson torsion of `M ⧸ dicksonTorsion R M` is `⊥`. -/
@[simp]
theorem dicksonTorsion_quotient_dicksonTorsion_eq_bot :
    dicksonTorsion R (M ⧸ dicksonTorsion R M) = ⊥ :=
  dicksonTorsion_eq_bot_iff_socle_eq_bot.mpr (socle_quotient_dicksonTorsion_eq_bot R M)

/-- Uniqueness of `dicksonTorsion`: if `N` is semiartinian and `M ⧸ N` has zero socle, then
`N = dicksonTorsion R M`. -/
theorem eq_dicksonTorsion_of_isSemiartinian_of_socle_quotient_eq_bot {N : Submodule R M}
    (hN : IsSemiartinian R N) (hQ : TauCeti.socle R (M ⧸ N) = ⊥) : N = dicksonTorsion R M := by
  refine le_antisymm (le_dicksonTorsion hN) fun x hx ↦ ?_
  have hmap : (dicksonTorsion R M).map N.mkQ = ⊥ :=
    le_bot_iff.mp ((dicksonTorsion_eq_bot_iff_socle_eq_bot.mpr hQ) ▸ map_dicksonTorsion_le N.mkQ)
  exact (Submodule.Quotient.mk_eq_zero N).mp
    ((Submodule.mem_bot R).mp (hmap ▸ Submodule.mem_map_of_mem hx))

/-- If `IsCompl N X` with `N` semiartinian and `TauCeti.socle R X = ⊥`, `N = dicksonTorsion R M`. -/
theorem eq_dicksonTorsion_of_isCompl {N X : Submodule R M} (hNX : IsCompl N X)
    (hN : IsSemiartinian R N) (hX : TauCeti.socle R X = ⊥) : N = dicksonTorsion R M := by
  refine eq_dicksonTorsion_of_isSemiartinian_of_socle_quotient_eq_bot hN ?_
  have hmap := TauCeti.socle_map_equiv (Submodule.quotientEquivOfIsCompl N X hNX).symm
  rw [hX, Submodule.map_bot] at hmap; exact hmap.symm

/-- If `IsCompl N X`, `N` semiartinian, and `dicksonTorsion R X = ⊥`, `N = dicksonTorsion R M`. -/
theorem eq_dicksonTorsion_of_isCompl_of_dicksonTorsion_eq_bot {N X : Submodule R M}
    (hNX : IsCompl N X) (hN : IsSemiartinian R N) (hX : dicksonTorsion R X = ⊥) :
    N = dicksonTorsion R M :=
  eq_dicksonTorsion_of_isCompl hNX hN (dicksonTorsion_eq_bot_iff_socle_eq_bot.mp hX)

variable (R M M') in
/-- The Dickson torsion of `M × M'` is `(dicksonTorsion R M).prod (dicksonTorsion R M')`. -/
@[simp]
theorem dicksonTorsion_prod :
    dicksonTorsion R (M × M') = (dicksonTorsion R M).prod (dicksonTorsion R M') := by
  ext ⟨x, y⟩; simp only [Submodule.mem_prod]
  refine ⟨fun h ↦ ⟨map_dicksonTorsion_le (LinearMap.fst R M M') ⟨(x, y), h, rfl⟩,
    map_dicksonTorsion_le (LinearMap.snd R M M') ⟨(x, y), h, rfl⟩⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  simpa using add_mem (map_dicksonTorsion_le (LinearMap.inl R M M') ⟨x, hx, rfl⟩)
    (map_dicksonTorsion_le (LinearMap.inr R M M') ⟨y, hy, rfl⟩)

/-- Membership in `dicksonTorsion R (M × M')` holds coordinatewise. -/
theorem mem_dicksonTorsion_prod_iff {x : M × M'} :
    x ∈ dicksonTorsion R (M × M') ↔ x.1 ∈ dicksonTorsion R M ∧ x.2 ∈ dicksonTorsion R M' := by
  rw [dicksonTorsion_prod, Submodule.mem_prod]

end Functoriality

section ChangeOfRings

variable {R : Type u} {S : Type v} {M : Type w} [Ring R] [Ring S] [AddCommGroup M]
variable [Module R M] [Module S M]

private lemma orderIso_dicksonTorsion_of_surjective (f : R →+* S) (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), r • m = f r • m) :
    have : RingHomSurjective f := ⟨hf⟩
    let l : M →ₛₗ[f] M := { AddMonoidHom.id M with map_smul' := fun r m ↦ hsmul r m }
    Submodule.orderIsoMapComapOfBijective l Function.bijective_id (dicksonTorsion R M) =
      dicksonTorsion S M := by
  intro _ l
  let e : Submodule R M ≃o Submodule S M :=
    Submodule.orderIsoMapComapOfBijective l Function.bijective_id
  have hsem : ∀ N : Submodule R M, IsSemiartinian R N ↔ IsSemiartinian S (e N) := fun N ↦ by
    have hmem : ∀ x : M, x ∈ N ↔ x ∈ e N := fun _ ↦ by simp [e, l]
    let : Module R (e N) := _root_.Module.compHom (e N) f
    let φ : N ≃ₗ[R] e N :=
      { toFun := fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩, invFun := fun y ↦ ⟨y.1, (hmem y.1).mpr y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun r x ↦ Subtype.ext (hsmul r x.1) }
    exact (isSemiartinian_iff_of_linearEquiv φ).trans
      (isSemiartinian_iff_of_surjective f hf fun _ _ ↦ rfl)
  rw [dicksonTorsion_def, dicksonTorsion_def, map_sSup e]; congr 1; ext K
  exact ⟨fun ⟨N, hN, hNK⟩ ↦ hNK ▸ (hsem N).mp hN, fun hK ↦
    ⟨e.symm K, (hsem (e.symm K)).mpr ((e.apply_symm_apply K).symm ▸ hK), e.apply_symm_apply K⟩⟩

/-- Restriction of scalars along a surjective `f : R →+* S` preserves `dicksonTorsion` as a set. -/
theorem dicksonTorsion_compHom_of_surjective (f : R →+* S) (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), r • m = f r • m) :
    (dicksonTorsion R M : Set M) = (dicksonTorsion S M : Set M) := by
  have : RingHomSurjective f := ⟨hf⟩
  have h := orderIso_dicksonTorsion_of_surjective (M := M) f hf hsmul
  ext x; change x ∈ dicksonTorsion R M ↔ x ∈ dicksonTorsion S M; rw [← h]; simp

/-- Under restriction of scalars along a surjective `f : R →+* S`, membership in `dicksonTorsion`
is unchanged. -/
theorem mem_dicksonTorsion_compHom_iff_of_surjective (f : R →+* S) (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), r • m = f r • m) {x : M} :
    x ∈ dicksonTorsion R M ↔ x ∈ dicksonTorsion S M :=
  Set.ext_iff.mp (dicksonTorsion_compHom_of_surjective (M := M) f hf hsmul) x

end ChangeOfRings

/-! ### Section 3: Module Dickson splitting -/

section HasDicksonSplitting

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- A left `R`-module `M` has **Dickson splitting** if `dicksonTorsion R M` is a direct summand. -/
@[expose]
def HasDicksonSplitting : Prop := ∃ X : Submodule R M, IsCompl (dicksonTorsion R M) X

/-- Definitional characterization of `PaperLib.Module.HasDicksonSplitting`. -/
theorem hasDicksonSplitting_def :
    HasDicksonSplitting R M ↔ ∃ X : Submodule R M, IsCompl (dicksonTorsion R M) X := Iff.rfl

variable {R M}

/-- Every semiartinian module has Dickson splitting (with complement `⊥`). -/
theorem HasDicksonSplitting.of_isSemiartinian [IsSemiartinian R M] : HasDicksonSplitting R M :=
  ⟨⊥, by rw [dicksonTorsion_eq_top]; exact isCompl_top_bot⟩

/-- Every module with zero Dickson torsion has Dickson splitting (with complement `⊤`). -/
theorem HasDicksonSplitting.of_dicksonTorsion_eq_bot (h : dicksonTorsion R M = ⊥) :
    HasDicksonSplitting R M := ⟨⊤, by rw [h]; exact isCompl_bot_top⟩

/-- Every module with zero socle has Dickson splitting (with complement `⊤`). -/
theorem HasDicksonSplitting.of_socle_eq_bot (h : TauCeti.socle R M = ⊥) :
    HasDicksonSplitting R M :=
  .of_dicksonTorsion_eq_bot (dicksonTorsion_eq_bot_iff_socle_eq_bot.mpr h)

private lemma isCompl_orderIso {α β : Type*} [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) {a b : α} (h : IsCompl a b) : IsCompl (e a) (e b) :=
  ⟨disjoint_iff.mpr (by rw [← map_inf, h.inf_eq_bot, map_bot]),
    codisjoint_iff.mpr (by rw [← map_sup, h.sup_eq_top, map_top])⟩

/-- Dickson splitting transfers along `R`-linear equivalences. -/
theorem HasDicksonSplitting.of_linearEquiv {M' : Type w} [AddCommGroup M'] [Module R M']
    (h : HasDicksonSplitting R M) (e : M ≃ₗ[R] M') : HasDicksonSplitting R M' :=
  let ⟨X, hX⟩ := h
  ⟨Submodule.orderIsoMapComap e X,
    (map_dicksonTorsion_linearEquiv e : Submodule.orderIsoMapComap e _ = _) ▸
      isCompl_orderIso (Submodule.orderIsoMapComap e) hX⟩

/-- Dickson splitting is preserved by `R`-linear equivalences. -/
theorem hasDicksonSplitting_iff_of_linearEquiv {M' : Type w} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') : HasDicksonSplitting R M ↔ HasDicksonSplitting R M' :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Dickson splitting is closed under binary products. -/
theorem HasDicksonSplitting.prod {M' : Type w} [AddCommGroup M'] [Module R M']
    (hM : HasDicksonSplitting R M) (hM' : HasDicksonSplitting R M') :
    HasDicksonSplitting R (M × M') := by
  obtain ⟨X, hX⟩ := hM; obtain ⟨Y, hY⟩ := hM'
  refine ⟨X.prod Y, ?_⟩; rw [dicksonTorsion_prod]
  refine ⟨Submodule.disjoint_def.mpr fun ⟨a, b⟩ hab hXY ↦
    Prod.ext (Submodule.disjoint_def.mp hX.disjoint a hab.1 hXY.1)
      (Submodule.disjoint_def.mp hY.disjoint b hab.2 hXY.2),
    codisjoint_iff.mpr (top_unique fun ⟨a, b⟩ _ ↦ ?_)⟩
  obtain ⟨t₁, ht₁, x₁, hx₁, rfl⟩ :=
    Submodule.mem_sup.mp (hX.sup_eq_top ▸ Submodule.mem_top : a ∈ dicksonTorsion R M ⊔ X)
  obtain ⟨t₂, ht₂, y₂, hy₂, rfl⟩ :=
    Submodule.mem_sup.mp (hY.sup_eq_top ▸ Submodule.mem_top : b ∈ dicksonTorsion R M' ⊔ Y)
  exact Submodule.mem_sup.mpr ⟨(t₁, t₂), ⟨ht₁, ht₂⟩, (x₁, y₂), ⟨hx₁, hy₂⟩, rfl⟩

/-- Restriction of scalars along a surjective `f : R →+* S` preserves and reflects Dickson
splitting. -/
theorem hasDicksonSplitting_compHom_iff_of_surjective {S : Type*} [Ring S]
    {N : Type w} [AddCommGroup N] [Module R N] [Module S N] (f : R →+* S)
    (hf : Function.Surjective f) (hsmul : ∀ (r : R) (n : N), r • n = f r • n) :
    HasDicksonSplitting R N ↔ HasDicksonSplitting S N := by
  have : RingHomSurjective f := ⟨hf⟩
  let l : N →ₛₗ[f] N := { AddMonoidHom.id N with map_smul' := fun r n ↦ hsmul r n }
  let e : Submodule R N ≃o Submodule S N :=
    Submodule.orderIsoMapComapOfBijective l Function.bijective_id
  have hT : e (dicksonTorsion R N) = dicksonTorsion S N :=
    orderIso_dicksonTorsion_of_surjective (M := N) f hf hsmul
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨e X, hT ▸ isCompl_orderIso e hX⟩, fun ⟨Y, hY⟩ ↦ ⟨e.symm Y, ?_⟩⟩
  exact (by rw [← hT, e.symm_apply_apply] : e.symm (dicksonTorsion S N) = dicksonTorsion R N) ▸
    isCompl_orderIso e.symm hY

end HasDicksonSplitting

end Module

/-! ### Section 4: Ring-level Dickson splitting properties -/

namespace Ring

section RingDicksonSplitting

variable (R : Type u) [Ring R]

/-- A ring `R` has the **left Dickson splitting property** if every left `R`-module in the same
universe has Dickson splitting. -/
@[expose]
def HasLeftDicksonSplitting : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.HasDicksonSplitting R M

/-- Definitional characterization of `PaperLib.Ring.HasLeftDicksonSplitting`. -/
theorem hasLeftDicksonSplitting_def :
    HasLeftDicksonSplitting R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.HasDicksonSplitting R M := Iff.rfl

/-- A ring `R` has the **cyclic left Dickson splitting property** if every cyclic left `R`-module
`R ⧸ I` (for a left ideal `I : Ideal R`) has Dickson splitting. -/
@[expose]
def HasCyclicLeftDicksonSplitting : Prop :=
  ∀ I : Ideal R, Module.HasDicksonSplitting R (R ⧸ I)

/-- Definitional characterization of `PaperLib.Ring.HasCyclicLeftDicksonSplitting`. -/
theorem hasCyclicLeftDicksonSplitting_def :
    HasCyclicLeftDicksonSplitting R ↔ ∀ I : Ideal R, Module.HasDicksonSplitting R (R ⧸ I) := Iff.rfl

variable {R}

/-- Unpacking `HasLeftDicksonSplitting` on a specific left `R`-module `M`. -/
theorem HasLeftDicksonSplitting.hasDicksonSplitting (hR : HasLeftDicksonSplitting R)
    (M : Type u) [AddCommGroup M] [Module R M] : Module.HasDicksonSplitting R M := hR M

/-- Every ring with left Dickson splitting has cyclic left Dickson splitting. -/
theorem HasLeftDicksonSplitting.hasCyclicLeftDicksonSplitting (hR : HasLeftDicksonSplitting R) :
    HasCyclicLeftDicksonSplitting R := fun I ↦ hR (R ⧸ I)

/-- If `R` has cyclic left Dickson splitting, then every cyclic left `R`-module in any universe
has Dickson splitting. -/
theorem HasCyclicLeftDicksonSplitting.hasDicksonSplitting_of_cyclic
    (hR : HasCyclicLeftDicksonSplitting R) {M : Type v} [AddCommGroup M] [Module R M]
    (hcyc : ∃ x : M, Submodule.span R {x} = ⊤) : Module.HasDicksonSplitting R M := by
  obtain ⟨x, hx⟩ := hcyc
  let φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M x
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range, hx]
  exact (hR (LinearMap.ker φ)).of_linearEquiv (φ.quotKerEquivOfSurjective hφ)

/-- `HasCyclicLeftDicksonSplitting R` is equivalent to every cyclic left `R`-module in universe
`u` having Dickson splitting. -/
theorem hasCyclicLeftDicksonSplitting_iff_forall_cyclic :
    HasCyclicLeftDicksonSplitting R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        (∃ x : M, Submodule.span R {x} = ⊤) → Module.HasDicksonSplitting R M := by
  refine ⟨fun hR M _ _ hcyc ↦ hR.hasDicksonSplitting_of_cyclic hcyc, fun h I ↦ h (R ⧸ I) ?_⟩
  refine ⟨I.mkQ 1, top_unique fun y _ ↦ ?_⟩
  obtain ⟨r, rfl⟩ := I.mkQ_surjective y
  have hreq : r • I.mkQ 1 = I.mkQ r := by rw [← map_smul, smul_eq_mul, mul_one]
  exact hreq ▸ Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)

/-- Converse of Dickson's conjecture: every left semiartinian ring has left Dickson splitting. -/
theorem HasLeftDicksonSplitting.of_isSemiartinian [Module.IsSemiartinian R R] :
    HasLeftDicksonSplitting R := fun M _ _ ↦
  have : Module.IsSemiartinian R M := Module.isSemiartinian_of_isSemiartinian_ring
  .of_isSemiartinian

/-- Left Dickson splitting transfers along surjective ring homomorphisms. -/
theorem HasLeftDicksonSplitting.of_surjective {S : Type u} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hR : HasLeftDicksonSplitting R) : HasLeftDicksonSplitting S :=
  fun M _ _ ↦
    let : Module R M := _root_.Module.compHom M f
    (Module.hasDicksonSplitting_compHom_iff_of_surjective (N := M) f hf fun _ _ ↦ rfl).mp (hR M)

/-- Cyclic left Dickson splitting transfers along surjective ring homomorphisms. -/
theorem HasCyclicLeftDicksonSplitting.of_surjective {S : Type v} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hR : HasCyclicLeftDicksonSplitting R) :
    HasCyclicLeftDicksonSplitting S := fun J ↦ by
  let : Module R (S ⧸ J) := _root_.Module.compHom (S ⧸ J) f
  refine (Module.hasDicksonSplitting_compHom_iff_of_surjective (N := S ⧸ J) f hf
    fun _ _ ↦ rfl).mp ?_
  refine hR.hasDicksonSplitting_of_cyclic ⟨J.mkQ 1, top_unique fun y _ ↦ ?_⟩
  obtain ⟨s, rfl⟩ := J.mkQ_surjective y; obtain ⟨r, rfl⟩ := hf s
  have hreq : r • J.mkQ 1 = J.mkQ (f r) := by
    change f r • J.mkQ 1 = J.mkQ (f r); rw [← map_smul, smul_eq_mul, mul_one]
  exact hreq ▸ Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)

/-- Left Dickson splitting transfers along ring equivalences. -/
theorem HasLeftDicksonSplitting.of_ringEquiv {S : Type u} [Ring S] (e : R ≃+* S)
    (hR : HasLeftDicksonSplitting R) : HasLeftDicksonSplitting S :=
  hR.of_surjective e.toRingHom e.surjective

/-- Left Dickson splitting is invariant under ring equivalences. -/
theorem hasLeftDicksonSplitting_iff_of_ringEquiv {S : Type u} [Ring S] (e : R ≃+* S) :
    HasLeftDicksonSplitting R ↔ HasLeftDicksonSplitting S :=
  ⟨fun h ↦ h.of_ringEquiv e, fun h ↦ h.of_ringEquiv e.symm⟩

/-- Cyclic left Dickson splitting transfers along ring equivalences. -/
theorem HasCyclicLeftDicksonSplitting.of_ringEquiv {S : Type v} [Ring S] (e : R ≃+* S)
    (hR : HasCyclicLeftDicksonSplitting R) : HasCyclicLeftDicksonSplitting S :=
  hR.of_surjective e.toRingHom e.surjective

/-- Cyclic left Dickson splitting is invariant under ring equivalences. -/
theorem hasCyclicLeftDicksonSplitting_iff_of_ringEquiv {S : Type v} [Ring S] (e : R ≃+* S) :
    HasCyclicLeftDicksonSplitting R ↔ HasCyclicLeftDicksonSplitting S :=
  ⟨fun h ↦ h.of_ringEquiv e, fun h ↦ h.of_ringEquiv e.symm⟩

end RingDicksonSplitting

end Ring

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

namespace Module

/-- The finite cyclic `ℤ`-module `ZMod 2` equals its own Dickson torsion submodule. -/
theorem dicksonTorsion_zmod_two_eq_top : dicksonTorsion ℤ (ZMod 2) = ⊤ :=
  have : IsSemiartinian ℤ (ZMod 2) := isSemiartinian_zmod_two
  dicksonTorsion_eq_top

/-- The regular `ℤ`-module `ℤ` has zero Dickson torsion submodule. -/
@[simp]
theorem dicksonTorsion_int_eq_bot : dicksonTorsion ℤ ℤ = ⊥ :=
  dicksonTorsion_eq_bot_iff_socle_eq_bot.mpr TauCeti.socle_int

end Module

namespace Ring

/-- Every division ring has the left Dickson splitting property. -/
theorem hasLeftDicksonSplitting_of_divisionRing (D : Type u) [DivisionRing D] :
    HasLeftDicksonSplitting D := .of_isSemiartinian

/-- The field `ℚ` has the left Dickson splitting property. -/
theorem hasLeftDicksonSplitting_rat : HasLeftDicksonSplitting ℚ :=
  hasLeftDicksonSplitting_of_divisionRing ℚ

end Ring

namespace Module

private lemma mem_dicksonTorsion_int_of_zsmul_eq_zero {M : Type*} [AddCommGroup M]
    {t : M} {m : ℕ} (hm : 0 < m) (hmt : (m : ℤ) • t = 0) : t ∈ dicksonTorsion ℤ M := by
  rw [mem_dicksonTorsion_iff_isSemiartinian_span]
  let g : Fin m → Submodule.span ℤ {t} := fun k ↦
    ⟨(k.1 : ℤ) • t, Submodule.smul_mem _ (k.1 : ℤ) (Submodule.mem_span_singleton_self t)⟩
  have hg : Function.Surjective g := fun ⟨y, hy⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hm0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hrem_nn : 0 ≤ c % (m : ℤ) := Int.emod_nonneg c (ne_of_gt hm0)
    have hrem_lt : (c % (m : ℤ)).toNat < m := by have := Int.emod_lt_of_pos c hm0; omega
    refine ⟨⟨(c % (m : ℤ)).toNat, hrem_lt⟩, Subtype.ext ?_⟩
    change ((c % (m : ℤ)).toNat : ℤ) • t = c • t
    rw [Int.toNat_of_nonneg hrem_nn]
    conv_rhs => rw [← Int.mul_ediv_add_emod c m]
    rw [add_smul, mul_comm, mul_smul, hmt, smul_zero, zero_add]
  have : Finite (Submodule.span ℤ {t}) := Finite.of_surjective g hg
  have : IsArtinian ℤ (Submodule.span ℤ {t}) := isArtinian_of_finite
  exact IsSemiartinian.of_isArtinian

private lemma exists_pos_zsmul_eq_zero_of_mem_dicksonTorsion_int {M : Type*} [AddCommGroup M]
    {t : M} (ht : t ∈ dicksonTorsion ℤ M) : ∃ m : ℕ, 0 < m ∧ (m : ℤ) • t = 0 := by
  by_contra h; push Not at h
  let f : ℤ →ₗ[ℤ] dicksonTorsion ℤ M :=
    (LinearMap.toSpanSingleton ℤ M t).codRestrict _ fun a ↦ Submodule.smul_mem _ a ht
  have hf : Function.Injective f := fun a b hab ↦ by_contra fun hne ↦ by
    have hval : a • t = b • t := congr_arg Subtype.val hab
    have hsub : (a - b) • t = 0 := by rw [sub_smul, hval, sub_self]
    refine h (a - b).natAbs (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) ?_
    rcases Int.natAbs_eq (a - b) with h1 | h1
    · rw [← h1]; exact hsub
    · rw [(by omega : ((a - b).natAbs : ℤ) = -(a - b)), neg_smul, hsub, neg_zero]
  exact not_isSemiartinian_int (IsSemiartinian.of_injective f hf)

/-- An element `t` of an abelian group `M` lies in `dicksonTorsion ℤ M` if and only if
`(m : ℤ) • t = 0` for some positive natural number `m`. -/
theorem mem_dicksonTorsion_int_iff {M : Type*} [AddCommGroup M] {t : M} :
    t ∈ dicksonTorsion ℤ M ↔ ∃ m : ℕ, 0 < m ∧ (m : ℤ) • t = 0 :=
  ⟨exists_pos_zsmul_eq_zero_of_mem_dicksonTorsion_int,
    fun ⟨_, hm, hmt⟩ ↦ mem_dicksonTorsion_int_of_zsmul_eq_zero hm hmt⟩

end Module

namespace Ring

/-- The ring `ℤ` satisfies the cyclic left Dickson splitting property. -/
theorem hasCyclicLeftDicksonSplitting_int : HasCyclicLeftDicksonSplitting ℤ := fun I ↦ by
  by_cases hI : I = ⊥
  · let e : ℤ ≃ₗ[ℤ] (ℤ ⧸ I) := (Submodule.quotEquivOfEqBot I hI).symm
    exact .of_dicksonTorsion_eq_bot (by
      rw [← Module.map_dicksonTorsion_linearEquiv e, Module.dicksonTorsion_int_eq_bot,
        Submodule.map_bot])
  · obtain ⟨n, hnI, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hmI : (n.natAbs : ℤ) ∈ I :=
      (Int.natAbs_eq n).elim (· ▸ hnI) fun _ ↦ (by omega : (n.natAbs : ℤ) = -n) ▸ neg_mem hnI
    have h1 : I.mkQ 1 ∈ Module.dicksonTorsion ℤ (ℤ ⧸ I) :=
      Module.mem_dicksonTorsion_int_iff.mpr ⟨n.natAbs, Int.natAbs_pos.mpr hn0, by
        rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hmI⟩
    have : Module.IsSemiartinian ℤ (ℤ ⧸ I) := Module.dicksonTorsion_eq_top_iff.mp <|
      top_unique fun y _ ↦ by
        obtain ⟨r, rfl⟩ := I.mkQ_surjective y
        exact (by rw [← map_smul, smul_eq_mul, mul_one] : r • I.mkQ 1 = I.mkQ r) ▸
          Submodule.smul_mem _ r h1
    exact .of_isSemiartinian

/-- The ring `ℤ` does not have the left Dickson splitting property: the Dickson torsion submodule
of `∀ n : ℕ, ZMod (2 ^ (2 * n + 1))` does not split off as a direct summand. -/
theorem not_hasLeftDicksonSplitting_int : ¬ HasLeftDicksonSplitting ℤ := fun hZ ↦ by
  let M := ∀ n : ℕ, ZMod (2 ^ (2 * n + 1))
  obtain ⟨X, hX⟩ := hZ M
  let x : M := fun n ↦ ((2 ^ n : ℕ) : ZMod (2 ^ (2 * n + 1)))
  have hx_not : x ∉ Module.dicksonTorsion ℤ M := fun hxT ↦ by
    obtain ⟨m, hm, hmx⟩ := Module.mem_dicksonTorsion_int_iff.mp hxT
    have h0 : (m : ℤ) • x m = 0 := congr_fun hmx m
    have hcoord : ((m * 2 ^ m : ℕ) : ZMod (2 ^ (2 * m + 1))) = 0 := by
      simpa [x, zsmul_eq_mul, Nat.cast_mul] using h0
    have hdvd : 2 ^ (m + 1) * 2 ^ m ∣ m * 2 ^ m := by
      rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcoord
    have hle : 2 ^ (m + 1) ≤ m := Nat.le_of_dvd hm
      ((Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (by positivity))).mp hdvd)
    have hlt : m < 2 ^ (m + 1) :=
      lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))
    omega
  obtain ⟨t, ht, y, hy, hxy⟩ :=
    Submodule.mem_sup.mp (hX.sup_eq_top ▸ Submodule.mem_top : x ∈ Module.dicksonTorsion ℤ M ⊔ X)
  have hy0 : y = 0 := funext fun n ↦ by
    let k : ℕ := 2 * n + 1
    let z : M := fun i ↦ if i < k then 0 else ((2 ^ (i - k) : ℕ) : ZMod (2 ^ (2 * i + 1)))
    let tk : M := x - ((2 ^ k : ℕ) : ℤ) • z
    have htk : tk ∈ Module.dicksonTorsion ℤ M :=
      Module.mem_dicksonTorsion_int_iff.mpr ⟨2 ^ (2 * k), by positivity, funext fun i ↦
        show ((2 ^ (2 * k) : ℕ) : ℤ) • tk i = 0 by
          by_cases hik : i < k
          · have htki : tk i = ((2 ^ i : ℕ) : ZMod (2 ^ (2 * i + 1))) := by
              change x i - ((2 ^ k : ℕ) : ℤ) • z i = _; simp [x, z, hik]
            rw [htki, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
              ← pow_add]
            exact Nat.pow_dvd_pow 2 (by omega)
          · have htki : tk i = 0 := by
              change x i - ((2 ^ k : ℕ) : ℤ) • z i = 0
              simp only [x, z, hik, ↓reduceIte, zsmul_eq_mul, Int.cast_natCast]
              rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hik), sub_self]
            rw [htki, smul_zero]⟩
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Submodule.mem_sup.mp (hX.sup_eq_top ▸ Submodule.mem_top : z ∈ Module.dicksonTorsion ℤ M ⊔ X)
    have hdiff_eq : y - ((2 ^ k : ℕ) : ℤ) • v = tk + ((2 ^ k : ℕ) : ℤ) • u - t := by
      have h1 : t + y = tk + (((2 ^ k : ℕ) : ℤ) • u + ((2 ^ k : ℕ) : ℤ) • v) := by
        rw [← smul_add, huv, hxy]; simp [tk]
      have h2 : (y - ((2 ^ k : ℕ) : ℤ) • v) - (tk + ((2 ^ k : ℕ) : ℤ) • u - t) =
          (t + y) - (tk + (((2 ^ k : ℕ) : ℤ) • u + ((2 ^ k : ℕ) : ℤ) • v)) := by abel
      rw [← sub_eq_zero, h2, h1, sub_self]
    have hyeq : y = ((2 ^ k : ℕ) : ℤ) • v := sub_eq_zero.mp (Submodule.disjoint_def.mp hX.disjoint _
      (hdiff_eq ▸ sub_mem (add_mem htk (Submodule.smul_mem _ _ hu)) ht)
      (sub_mem hy (Submodule.smul_mem _ _ hv)))
    have hcoord : y n = ((2 ^ k : ℕ) : ℤ) • v n := congr_fun hyeq n
    have hzero : ((2 ^ k : ℕ) : ZMod (2 ^ (2 * n + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    rw [hcoord, zsmul_eq_mul, Int.cast_natCast, hzero, zero_mul]; rfl
  rw [hy0, add_zero] at hxy; exact hx_not (hxy ▸ ht)

end Ring

end PaperLib
