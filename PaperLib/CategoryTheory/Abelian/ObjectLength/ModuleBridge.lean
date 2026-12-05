module

public import PaperLib.CategoryTheory.Abelian.ObjectLength.Socle
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

import Mathlib.Data.ZMod.Basic

/-!
# Module-Category Length, Socle, and Radical Bridges and Separating Witnesses

Building on `PaperLib.CategoryTheory.Abelian.ObjectLength.Socle`, this module establishes the
agreement between categorical object length, socle, radical, top quotient, and uniseriality in
`ModuleCat R` and their module-theoretic counterparts, together with concrete separating witnesses
over `ZMod 4`, `ℚ × ℚ`, and `ℤ`.

## Main declarations

* `ModuleCat.instCompleteLatticeSubobject`, `ModuleCat.objectLength_eq_length`,
  `ModuleCat.isFiniteLengthObject_iff`, `ModuleCat.subobjectModule_socle`,
  `ModuleCat.subobjectModule_radical`, `ModuleCat.topQuotientIso`,
  `ModuleCat.isUniserialObject_iff`: bridges between categorical and module-theoretic invariants in
  `ModuleCat R`.
* `ModuleCat.zmod_four_submodule_eq`, `ModuleCat.objectLength_zmod_four`,
  `ModuleCat.isUniserialObject_zmod_four`, `ModuleCat.socle_rat_prod`,
  `ModuleCat.jacobson_rat_prod`, `ModuleCat.not_isUniserialObject_rat_prod`,
  `ModuleCat.not_isFiniteLengthObject_int`: concrete separating witnesses.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits ZeroObject

/-! ### Module-category bridges and concrete separating witnesses -/

namespace ModuleCat

section Bridges

variable {R : Type u} [Ring R]

/- Global instance: `Subobject.instCompleteLattice.{v}` specialized to `ModuleCat.{v} R` fixes the
universe parameter `w = v` so `CompleteLattice (Subobject M)` synthesizes without universe
ambiguity and is definitionally equal to `Subobject.instCompleteLattice.{v}`. -/
/-- For every ring `R` and `M : ModuleCat.{v} R`, `Subobject M` is a complete lattice. -/
noncomputable instance instCompleteLatticeSubobject (M : ModuleCat.{v} R) :
    CompleteLattice (Subobject M) :=
  Subobject.instCompleteLattice.{v}

/-- For every `M : ModuleCat.{v} R`, `objectLength M` coincides with `Module.length R M`. -/
@[simp, grind =]
theorem objectLength_eq_length (M : ModuleCat.{v} R) :
    objectLength M = Module.length R M := by
  apply WithBot.coe_injective
  rw [coe_objectLength, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso (ModuleCat.subobjectModule M)

/-- An object `M : ModuleCat.{v} R` has finite categorical length if and only if `M` has finite
module length (`IsFiniteLength R M`). -/
@[simp, grind =]
theorem isFiniteLengthObject_iff (M : ModuleCat.{v} R) :
    IsFiniteLengthObject M ↔ IsFiniteLength R M := by
  rw [CategoryTheory.isFiniteLengthObject_iff, isArtinianObject_iff, isNoetherianObject_iff,
    isFiniteLength_iff_isNoetherian_isArtinian, and_comm]

/-- Under `ModuleCat.subobjectModule M`, `Subobject.socle M` maps to `TauCeti.socle R M`. -/
@[simp, grind =]
theorem subobjectModule_socle (M : ModuleCat.{v} R) :
    ModuleCat.subobjectModule M (Subobject.socle M) = TauCeti.socle R M := by
  rw [Subobject.socle_def, TauCeti.socle_eq_sSup_isAtom]
  have hmap := OrderIso.map_sSup (ModuleCat.subobjectModule M) {S : Subobject M | IsAtom S}
  refine hmap.trans (le_antisymm ?_ ?_)
  · refine iSup₂_le fun S hS ↦ le_sSup ?_
    exact (OrderIso.isAtom_iff (ModuleCat.subobjectModule M) S).mpr hS
  · refine sSup_le fun N hN ↦ ?_
    have hA : IsAtom ((ModuleCat.subobjectModule M).symm N) :=
      (OrderIso.isAtom_iff (ModuleCat.subobjectModule M).symm N).mpr hN
    exact ((ModuleCat.subobjectModule M).apply_symm_apply N).symm.le.trans
      (le_biSup (f := ModuleCat.subobjectModule M) hA)

/-- Under `ModuleCat.subobjectModule M`, `Subobject.radical M` maps to `Module.jacobson R M`. -/
@[simp, grind =]
theorem subobjectModule_radical (M : ModuleCat.{v} R) :
    ModuleCat.subobjectModule M (Subobject.radical M) = Module.jacobson R M := by
  rw [Subobject.radical_eq_orderRadical]
  exact (OrderIso.map_radical (ModuleCat.subobjectModule M)).trans
    (TauCeti.Module.jacobson_eq_radical R M).symm

/-- Canonical isomorphism between `topQuotient M` and `ModuleCat.of R (Module.topQuotient R M)`. -/
noncomputable def topQuotientIso (M : ModuleCat.{v} R) :
    topQuotient M ≅ ModuleCat.of R (Module.topQuotient R M) :=
  cokernelIsoRangeQuotient (Subobject.radical M).arrow ≪≫
    LinearEquiv.toModuleIso (Submodule.quotEquivOfEq _ _ (subobjectModule_radical M))

/-- Definitional formula for `ModuleCat.topQuotientIso M`. -/
theorem topQuotientIso_def (M : ModuleCat.{v} R) :
    topQuotientIso M = cokernelIsoRangeQuotient (Subobject.radical M).arrow ≪≫
      LinearEquiv.toModuleIso (Submodule.quotEquivOfEq _ _ (subobjectModule_radical M)) :=
  rfl

/-- `(topQuotientIso M).hom` intertwines `cokernel.π` with `(Module.jacobson R M).mkQ`. -/
@[simp, grind =]
theorem cokernel_π_topQuotientIso_hom (M : ModuleCat.{v} R) :
    cokernel.π (Subobject.radical M).arrow ≫ (topQuotientIso M).hom =
      ModuleCat.ofHom (Module.jacobson R M).mkQ := by
  rw [topQuotientIso_def, Iso.trans_hom, ← Category.assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  ext x
  rfl

/-- `(topQuotientIso M).inv` intertwines `(Module.jacobson R M).mkQ` with `cokernel.π`. -/
@[simp, grind =]
theorem mkQ_topQuotientIso_inv (M : ModuleCat.{v} R) :
    ModuleCat.ofHom (Module.jacobson R M).mkQ ≫ (topQuotientIso M).inv =
      cokernel.π (Subobject.radical M).arrow :=
  (Iso.comp_inv_eq (topQuotientIso M)).mpr (cokernel_π_topQuotientIso_hom M).symm

/-- `M : ModuleCat.{v} R` is categorically uniserial if and only if `Module.IsUniserial R M`. -/
@[simp, grind =]
theorem isUniserialObject_iff (M : ModuleCat.{v} R) :
    IsUniserialObject M ↔ Module.IsUniserial R M := by
  rw [CategoryTheory.isUniserialObject_iff, Module.isUniserial_iff]
  exact ⟨fun h U V ↦ (h ((ModuleCat.subobjectModule M).symm U)
      ((ModuleCat.subobjectModule M).symm V)).imp
        (ModuleCat.subobjectModule M).symm.le_iff_le.mp
        (ModuleCat.subobjectModule M).symm.le_iff_le.mp,
    fun h U V ↦ (h (ModuleCat.subobjectModule M U) (ModuleCat.subobjectModule M V)).imp
      (ModuleCat.subobjectModule M).le_iff_le.mp (ModuleCat.subobjectModule M).le_iff_le.mp⟩

end Bridges

section ConcreteWitnesses

/-- Classification of submodules of the regular `ZMod 4`-module `ZMod 4`. -/
theorem zmod_four_submodule_eq (N : Submodule (ZMod 4) (ZMod 4)) :
    N = ⊥ ∨ N = Ideal.span {(2 : ZMod 4)} ∨ N = ⊤ := by
  by_cases h1 : (1 : ZMod 4) ∈ N
  · exact Or.inr (Or.inr (eq_top_iff.mpr fun x _ ↦ by simpa using N.smul_mem x h1))
  · by_cases h3 : (3 : ZMod 4) ∈ N
    · have h9 : (3 : ZMod 4) • (3 : ZMod 4) ∈ N := N.smul_mem 3 h3
      exact (h1 ((by decide : (3 : ZMod 4) • (3 : ZMod 4) = 1) ▸ h9)).elim
    · by_cases h2 : (2 : ZMod 4) ∈ N
      · refine Or.inr (Or.inl (le_antisymm (fun x hx ↦ ?_)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2))))
        fin_cases x
        exacts [zero_mem _, (h1 hx).elim, Ideal.mem_span_singleton_self 2, (h3 hx).elim]
      · refine Or.inl ((Submodule.eq_bot_iff N).mpr fun x hx ↦ ?_)
        fin_cases x
        exacts [rfl, (h1 hx).elim, (h2 hx).elim, (h3 hx).elim]

/-- In `ZMod 4`, `⊥ < Ideal.span {2}`. -/
theorem zmod_four_bot_lt_span_two :
    (⊥ : Submodule (ZMod 4) (ZMod 4)) < Ideal.span {(2 : ZMod 4)} := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have h2 : (2 : ZMod 4) ∈ (⊥ : Submodule (ZMod 4) (ZMod 4)) :=
    h ▸ Ideal.mem_span_singleton_self 2
  rw [Submodule.mem_bot] at h2; revert h2; decide

/-- In `ZMod 4`, `Ideal.span {2} < ⊤`. -/
theorem zmod_four_span_two_lt_top :
    Ideal.span {(2 : ZMod 4)} < (⊤ : Submodule (ZMod 4) (ZMod 4)) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h.symm ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
  revert c hc; decide

private lemma zmod_four_isAtom_iff (N : Submodule (ZMod 4) (ZMod 4)) :
    IsAtom N ↔ N = Ideal.span {(2 : ZMod 4)} := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases zmod_four_submodule_eq N with rfl | rfl | rfl
    exacts [(hA.1 rfl).elim, rfl,
      False.elim (zmod_four_bot_lt_span_two.ne' (hA.2 _ zmod_four_span_two_lt_top))]
  · rintro rfl
    refine ⟨zmod_four_bot_lt_span_two.ne', fun M hM ↦ ?_⟩
    rcases zmod_four_submodule_eq M with rfl | rfl | rfl
    exacts [rfl, (hM.ne rfl).elim, (not_lt_of_gt zmod_four_span_two_lt_top hM).elim]

private lemma zmod_four_isCoatom_iff (N : Submodule (ZMod 4) (ZMod 4)) :
    IsCoatom N ↔ N = Ideal.span {(2 : ZMod 4)} := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · rcases zmod_four_submodule_eq N with rfl | rfl | rfl
    exacts [False.elim (zmod_four_span_two_lt_top.ne (hC.2 _ zmod_four_bot_lt_span_two)), rfl,
      (hC.1 rfl).elim]
  · rintro rfl
    refine ⟨zmod_four_span_two_lt_top.ne, fun M hM ↦ ?_⟩
    rcases zmod_four_submodule_eq M with rfl | rfl | rfl
    exacts [(not_lt_of_gt zmod_four_bot_lt_span_two hM).elim, (hM.ne rfl).elim, rfl]

/-- Under `ModuleCat.subobjectModule`, the categorical socle of `ModuleCat.of (ZMod 4) (ZMod 4)`
equals `Ideal.span {2}`. -/
theorem subobjectModule_socle_zmod_four :
    ModuleCat.subobjectModule (ModuleCat.of (ZMod 4) (ZMod 4))
      (Subobject.socle (ModuleCat.of (ZMod 4) (ZMod 4))) = Ideal.span {(2 : ZMod 4)} := by
  have hset : {S : Submodule (ZMod 4) (ZMod 4) | IsAtom S} = {Ideal.span {(2 : ZMod 4)}} := by
    ext N; simp [zmod_four_isAtom_iff]
  rw [ModuleCat.subobjectModule_socle, TauCeti.socle_eq_sSup_isAtom, hset, sSup_singleton]

/-- The Jacobson radical of the regular `ZMod 4`-module `ZMod 4` is `Ideal.span {2}`. -/
theorem jacobson_zmod_four : Module.jacobson (ZMod 4) (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  have hset : {M : Submodule (ZMod 4) (ZMod 4) | IsCoatom M} = {Ideal.span {(2 : ZMod 4)}} := by
    ext N; simp [zmod_four_isCoatom_iff]
  rw [Module.jacobson_def, hset, sInf_singleton]

/-- For the regular `ZMod 4`-module `ZMod 4`, the socle equals the Jacobson radical. -/
theorem socle_eq_jacobson_zmod_four :
    TauCeti.socle (ZMod 4) (ZMod 4) = Module.jacobson (ZMod 4) (ZMod 4) := by
  rw [← ModuleCat.subobjectModule_socle (ModuleCat.of (ZMod 4) (ZMod 4)),
    subobjectModule_socle_zmod_four, jacobson_zmod_four]

/-- `ModuleCat.of (ZMod 4) (ZMod 4)` has finite categorical length. -/
scoped instance isFiniteLengthObject_zmod_four :
    IsFiniteLengthObject (ModuleCat.of (ZMod 4) (ZMod 4)) :=
  ⟨(isArtinianObject_iff _).mpr (isArtinian_of_finite (R := ZMod 4) (M := ZMod 4)),
    (isNoetherianObject_iff _).mpr (isNoetherian_of_finite (R := ZMod 4) (M := ZMod 4))⟩

/-- `ModuleCat.of (ZMod 4) (ZMod 4)` has Jordan–Hölder object length `2`. -/
theorem objectLength_zmod_four : objectLength (ModuleCat.of (ZMod 4) (ZMod 4)) = 2 := by
  let s : CompositionSeries (Submodule (ZMod 4) (ZMod 4)) :=
    { length := 2, toFun := ![⊥, Ideal.span {(2 : ZMod 4)}, ⊤]
      step := fun i ↦ by
        fin_cases i
        · refine ⟨zmod_four_bot_lt_span_two, fun N h₁ h₂ ↦ ?_⟩
          rcases zmod_four_submodule_eq N with rfl | rfl | rfl
          exacts [h₁.ne rfl, h₂.ne rfl, not_lt_of_gt zmod_four_span_two_lt_top h₂]
        · refine ⟨zmod_four_span_two_lt_top, fun N h₁ h₂ ↦ ?_⟩
          rcases zmod_four_submodule_eq N with rfl | rfl | rfl
          exacts [not_lt_of_gt zmod_four_bot_lt_span_two h₁, h₁.ne rfl, h₂.ne rfl] }
  rw [objectLength_eq_length, ← Module.length_compositionSeries s rfl rfl]; rfl

/-- `ModuleCat.of (ZMod 4) (ZMod 4)` is categorically uniserial. -/
scoped instance isUniserialObject_zmod_four :
    IsUniserialObject (ModuleCat.of (ZMod 4) (ZMod 4)) := by
  rw [isUniserialObject_iff, Module.isUniserial_iff]
  intro U V
  rcases zmod_four_submodule_eq U with rfl | rfl | rfl
  · exact Or.inl bot_le
  · rcases zmod_four_submodule_eq V with rfl | rfl | rfl
    exacts [Or.inr bot_le, Or.inl le_rfl, Or.inl le_top]
  · exact Or.inr le_top

/-- `ModuleCat.of (ZMod 4) (ZMod 4)` is colocal. -/
theorem isColocalObject_zmod_four : IsColocalObject (ModuleCat.of (ZMod 4) (ZMod 4)) :=
  have : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)
  isColocalObject_of_isArtinianObject_of_isUniserialObject fun h ↦
    not_subsingleton (ZMod 4) (ModuleCat.isZero_of_iff_subsingleton.mp h)

/-- `ModuleCat.of (ZMod 4) (ZMod 4)` is local. -/
theorem isLocalObject_zmod_four : IsLocalObject (ModuleCat.of (ZMod 4) (ZMod 4)) :=
  have : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)
  isLocalObject_of_isNoetherianObject_of_isUniserialObject fun h ↦
    not_subsingleton (ZMod 4) (ModuleCat.isZero_of_iff_subsingleton.mp h)

/-- In `ℚ`-modules, `ℚ × ℚ` has socle equal to `⊤`. -/
theorem socle_rat_prod : TauCeti.socle ℚ (ℚ × ℚ) = ⊤ :=
  TauCeti.socle_eq_top

/-- In `ℚ`-modules, `ℚ × ℚ` has Jacobson radical equal to `⊥`. -/
theorem jacobson_rat_prod : Module.jacobson ℚ (ℚ × ℚ) = ⊥ := by
  have hQ : Module.jacobson ℚ ℚ = ⊥ := by
    have hset : {M : Submodule ℚ ℚ | IsCoatom M} = {⊥} := by
      ext N; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hC ↦ (eq_bot_or_eq_top N).resolve_right hC.1, ?_⟩
      rintro rfl; exact ⟨bot_ne_top, fun M hM ↦ (eq_bot_or_eq_top M).resolve_left hM.ne'⟩
    rw [Module.jacobson_def, hset, sInf_singleton]
  let he : (ℚ × ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun p := ![p.1, p.2], invFun f := (f 0, f 1),
      map_add' _ _ := by ext i; fin_cases i <;> rfl,
      map_smul' _ _ := by ext i; fin_cases i <;> rfl,
      left_inv _ := rfl, right_inv f := by ext i; fin_cases i <;> rfl }
  exact Module.jacobson_eq_bot_of_injective he.toLinearMap he.injective
    (Module.jacobson_pi_eq_bot ℚ (fun _ : Fin 2 ↦ ℚ) fun _ ↦ hQ)

private def ratFstSubmodule : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)

private def ratSndSubmodule : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)

private lemma ratFstSubmodule_ne_bot : ratFstSubmodule ≠ ⊥ := fun h ↦ by
  have hmem : ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) := h ▸ by simp [ratFstSubmodule]
  simp at hmem

private lemma ratSndSubmodule_ne_bot : ratSndSubmodule ≠ ⊥ := fun h ↦ by
  have hmem : ((0 : ℚ), (1 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) := h ▸ by simp [ratSndSubmodule]
  simp at hmem

private lemma ratFstSubmodule_ne_top : ratFstSubmodule ≠ ⊤ := fun h ↦ by
  have hmem : ((0 : ℚ), (1 : ℚ)) ∈ ratFstSubmodule := h.symm ▸ Submodule.mem_top
  simp [ratFstSubmodule] at hmem

private lemma ratSndSubmodule_ne_top : ratSndSubmodule ≠ ⊤ := fun h ↦ by
  have hmem : ((1 : ℚ), (0 : ℚ)) ∈ ratSndSubmodule := h.symm ▸ Submodule.mem_top
  simp [ratSndSubmodule] at hmem

/-- `ModuleCat.of ℚ (ℚ × ℚ)` is not uniserial. -/
theorem not_isUniserialObject_rat_prod : ¬ IsUniserialObject (ModuleCat.of ℚ (ℚ × ℚ)) := by
  rw [isUniserialObject_iff, Module.isUniserial_iff]
  intro h
  rcases h ratFstSubmodule ratSndSubmodule with h₁₂ | h₂₁
  · have hmem : ((1 : ℚ), (0 : ℚ)) ∈ ratSndSubmodule := h₁₂ (by simp [ratFstSubmodule])
    simp [ratSndSubmodule] at hmem
  · have hmem : ((0 : ℚ), (1 : ℚ)) ∈ ratFstSubmodule := h₂₁ (by simp [ratSndSubmodule])
    simp [ratFstSubmodule] at hmem

/-- `ModuleCat.of ℚ (ℚ × ℚ)` is not colocal. -/
theorem not_isColocalObject_rat_prod : ¬ IsColocalObject (ModuleCat.of ℚ (ℚ × ℚ)) := by
  rintro ⟨_, S, hS, hmin⟩
  let Φ := ModuleCat.subobjectModule (ModuleCat.of ℚ (ℚ × ℚ))
  have h₁ : Φ S ≤ ratFstSubmodule := by
    simpa using Φ.monotone (hmin (Φ.symm ratFstSubmodule) fun h ↦
      ratFstSubmodule_ne_bot (by simpa using congrArg Φ h))
  have h₂ : Φ S ≤ ratSndSubmodule := by
    simpa using Φ.monotone (hmin (Φ.symm ratSndSubmodule) fun h ↦
      ratSndSubmodule_ne_bot (by simpa using congrArg Φ h))
  exact ((OrderIso.isAtom_iff Φ S).mpr hS).1
    ((Submodule.eq_bot_iff (Φ S)).mpr fun x hx ↦ Prod.ext (h₂ hx) (h₁ hx))

/-- `ModuleCat.of ℚ (ℚ × ℚ)` is not local. -/
theorem not_isLocalObject_rat_prod : ¬ IsLocalObject (ModuleCat.of ℚ (ℚ × ℚ)) := by
  rintro ⟨_, M, hM, hmax⟩
  let Φ := ModuleCat.subobjectModule (ModuleCat.of ℚ (ℚ × ℚ))
  have h₁ : ratFstSubmodule ≤ Φ M := by
    simpa using Φ.monotone (hmax (Φ.symm ratFstSubmodule) fun h ↦
      ratFstSubmodule_ne_top (by simpa using congrArg Φ h))
  have h₂ : ratSndSubmodule ≤ Φ M := by
    simpa using Φ.monotone (hmax (Φ.symm ratSndSubmodule) fun h ↦
      ratSndSubmodule_ne_top (by simpa using congrArg Φ h))
  refine ((OrderIso.isCoatom_iff Φ M).mpr hM).1 (eq_top_iff.mpr fun x _ ↦ ?_)
  have hx : x = (x.1, 0) + (0, x.2) := by ext <;> simp
  rw [hx]
  exact (Φ M).add_mem (h₁ (by simp [ratFstSubmodule])) (h₂ (by simp [ratSndSubmodule]))

/-- `ModuleCat.of ℤ ℤ` does not have finite categorical length. -/
theorem not_isFiniteLengthObject_int : ¬ IsFiniteLengthObject (ModuleCat.of ℤ ℤ) :=
  fun h ↦ not_isArtinianObject_int h.isArtinianObject

end ConcreteWitnesses

end ModuleCat
