module

public import PaperLib.RepresentationTheory.CharacterTable.Constituents
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic

import PaperLib.RepresentationTheory.Character.Center
import TauCeti.Algebra.MonoidAlgebra.Twisted.Finite
import TauCeti.RepresentationTheory.Induction.Clifford.Multiplicity
import TauCeti.RepresentationTheory.Induction.Clifford.Orbit.Index

/-!
# Schur Projective and Clifford–Ito Relative Degree Divisibility

Over an algebraically closed field `k` of characteristic zero, this module establishes Schur's
projective degree divisibility and Clifford–Ito relative degree divisibility across normal
subgroups, building on `Representation.finrank_dvd_index_of_le_center` from
`PaperLib.RepresentationTheory.Character.Center`:

1. **Schur's projective degree divisibility**:
   for every finite-dimensional irreducible projective representation `ρ : G → V ≃ₗ[k] V` of a
   finite group `G` over `k` (universe-polymorphic in `{k G V : Type*}`),
   `Module.finrank k V ∣ Nat.card G`. Rescaling the factor set into `rootsOfUnity (Nat.card G) k`
   via `TauCeti.IsFactorSet.exists_rescale_pow_card_eq_one` yields a finite central extension
   `γ.Extension` of `G` by `rootsOfUnity (Nat.card G) k` on which the rescaled projective
   representation linearizes to an irreducible ordinary representation, and central-index
   divisibility applied to the central kernel subgroup of index `Nat.card G` yields the
   divisibility.
2. **Clifford–Ito relative degree divisibility**:
   for a normal subgroup `N ⊴ G`, a simple representation `W : FDRep k G`, and a simple
   constituent `V : FDRep k N` over which `W` lies (`W.LiesOver N.subtype V`),
   `Module.finrank k V ∣ Module.finrank k W`,
   `Module.finrank k W ∣ N.index * Module.finrank k V`, and
   `(Module.finrank k W / Module.finrank k V) ∣ N.index`, together with `∃ f, f ≠ 0` morphism
   and complex character-constituent formulations.
3. **Concrete witness**:
   a central-index divisibility witness on `DihedralGroup 4` exhibiting a faithful simple
   two-dimensional complex representation `W` satisfying
   `(Subgroup.center (DihedralGroup 4)).index = 4` and `Module.finrank ℂ W ∣ 4`.

## Main declarations

* `TauCeti.IsProjectiveRep.finrank_dvd_card`:
  Schur's degree divisibility `Module.finrank k V ∣ Nat.card G` for finite-dimensional irreducible
  projective representations in arbitrary universes.
* `FDRep.clifford_finrank_dvd_index_mul_finrank`,
  `FDRep.clifford_finrank_div_dvd_index`,
  `FDRep.clifford_finrank_dvd_index_mul_finrank_of_hom`,
  `FDRep.clifford_character_degree_dvd_index_mul`:
  Clifford–Ito relative degree divisibility for normal subgroups in `FDRep` and complex character
  constituent form.
* `FDRep.exists_dihedralGroupFour_central_index_divisibility_witness`:
  concrete witness on `DihedralGroup 4`.
-/

public section

open Module (finrank)

/-! ### 1. Schur's Projective Degree Divisibility -/

namespace TauCeti.IsProjectiveRep

open TauCeti

section ProjectiveDegree

attribute [local instance] trivialMulDistribMulAction

/-- **Schur's projective degree divisibility**: over an algebraically closed field `k` of
characteristic zero, the dimension of every finite-dimensional irreducible projective representation
of a finite group `G` divides `Nat.card G`. Fully universe-polymorphic in `{k G V : Type*}`. -/
theorem finrank_dvd_card {k G V : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} (hρ : TauCeti.IsProjectiveRep ρ α)
    (hirr : IsIrreducibleProjectiveRep ρ) :
    finrank k V ∣ Nat.card G := by
  classical
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have _ : IsFactorSet α := hρ.isFactorSet
  obtain ⟨c, hc1, hpow⟩ := IsFactorSet.exists_rescale_pow_card_eq_one α
  let ρ' : G → V ≃ₗ[k] V := fun g ↦ (ρ g).trans (LinearEquiv.smulOfUnit (c g))
  let β : G → G → kˣ := fun g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * α g₁ g₂
  have hρ' : TauCeti.IsProjectiveRep ρ' β := hρ.rescale c hc1
  have hirr' : IsIrreducibleProjectiveRep ρ' :=
    (isIrreducibleProjectiveRep_rescale_iff ρ c).mpr hirr
  let γ : FactorSet G (rootsOfUnity (Nat.card G) k) :=
    hρ'.isFactorSet.toRootsOfUnityFactorSet hpow
  let f : rootsOfUnity (Nat.card G) k →*[G] kˣ :=
    { (rootsOfUnity (Nat.card G) k).subtype with map_smul' _ _ := rfl }
  have hγ_map : Function.curry ⇑(γ.map f) = β := by
    funext g₁ g₂
    rw [Function.curry_apply, FactorSet.map_apply]
    exact hρ'.isFactorSet.coe_toRootsOfUnityFactorSet_apply hpow (g₁, g₂)
  have hρ'' : TauCeti.IsProjectiveRep ρ' (Function.curry ⇑(γ.map f)) := hγ_map ▸ hρ'
  let π : Representation k γ.Extension V :=
    (hρ''.linearizationRepresentation trivialMulDistribMulAction_smul).comp (γ.mapExtension f)
  have hπ_apply (x : γ.Extension) (v : V) : π x v = ((x.left : kˣ) : k) • ρ' x.right v := by
    simp only [π, MonoidHom.comp_apply, TauCeti.IsProjectiveRep.linearizationRepresentation_apply,
      FactorSet.mapExtension_left, FactorSet.mapExtension_right]
    rfl
  have hπ_irr : π.IsIrreducible := by
    have : Nontrivial V := hirr'.nontrivial
    refine ⟨fun W ↦ ?_⟩
    have hW_proj : IsProjectiveSubmodule ρ' W.toSubmodule := by
      rw [isProjectiveSubmodule_iff]
      intro g w hw
      have hmem := W.apply_mem_toSubmodule ⟨1, g⟩ hw
      simpa [hπ_apply] using hmem
    rcases hirr'.eq_bot_or_eq_top hW_proj with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (h.trans Subrepresentation.toSubmodule_bot.symm))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (h.trans Subrepresentation.toSubmodule_top.symm))
  let A : Subgroup γ.Extension := (FactorSet.inl γ).range
  have hA_center : A ≤ Subgroup.center γ.Extension :=
    FactorSet.inl_range_le_center γ trivialMulDistribMulAction_smul
  have hA_index : A.index = Nat.card G := by
    rw [Subgroup.index_eq_card]
    have hker : A = (FactorSet.rightHom γ).ker := FactorSet.range_inl_eq_ker_rightHom γ
    rw [hker]
    exact Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective (FactorSet.rightHom γ)
        (FactorSet.rightHom_surjective γ)).toEquiv
  simpa only [hA_index] using
    Representation.finrank_dvd_index_of_le_center π hA_center

end ProjectiveDegree

end TauCeti.IsProjectiveRep

/-! ### 2. Clifford–Ito Relative Degree Divisibility -/

namespace FDRep

open CategoryTheory TauCeti

section CliffordIto

/-- Over an algebraically closed field of characteristic zero, if `U` is a simple representation of
the inertia group `inertia V` lying over a simple representation `V` of `N`, then
`Module.finrank k U = e * Module.finrank k V` for some `e ∣ N.relIndex (inertia V)`. -/
private theorem exists_mul_finrank_eq_of_liesOver_inertia
    {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (V : FDRep k N) [Simple V] (U : FDRep k (inertia V)) [Simple U]
    (hU : U.LiesOver (Subgroup.inclusion (le_inertia V)) V) :
    ∃ e : ℕ, Module.finrank k U = e * Module.finrank k V ∧ e ∣ N.relIndex (inertia V) := by
  have hV_irr : Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
  have _ : Nontrivial V := hV_irr.nontrivial
  have hU_irr : Representation.IsIrreducible U.ρ := FDRep.isIrreducible_of_simple U
  have hScalar : ∀ f : V ⟶ V, ∃ c : k, c • 𝟙 V = f := fun f ↦ by
    obtain ⟨c, hc⟩ := CategoryTheory.endomorphism_simple_eq_smul_id k f
    exact ⟨c, hc⟩
  obtain ⟨ρ, β, hExt⟩ := exists_isProjectiveInertiaExtension V hScalar
  obtain ⟨f, hf⟩ := liesOver_iff.mp hU
  let φ : Representation.IntertwiningMap V.ρ (U.ρ.comp (Subgroup.inclusion (le_inertia V))) :=
    ((FDRep.forget₂HomLinearEquiv _ _).symm f).hom
  have hφ : φ ≠ 0 := fun h0 ↦ hf <| by
    apply Action.Hom.ext
    ext x
    exact DFunLike.congr_fun h0 x
  let X := Representation.IntertwiningMap V.ρ (U.ρ.comp (Subgroup.inclusion (le_inertia V)))
  let eqv := hExt.tensorRepEquiv U.ρ hφ
  have hfinX : FiniteDimensional k X :=
    Module.Finite.of_injective
      ({ toFun := Representation.IntertwiningMap.toLinearMap
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : X →ₗ[k] (V →ₗ[k] U))
      fun _ _ h ↦ Representation.IntertwiningMap.ext h
  have hU_dim : finrank k U = finrank k X * finrank k V := by
    rw [← eqv.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct, mul_comm]
  have hirrX : IsIrreducibleProjectiveRep (hExt.homAction U.ρ) := by
    rw [isIrreducibleProjectiveRep_iff]
    refine ⟨⟨φ, 0, hφ⟩, fun p hp ↦ ?_⟩
    exact hExt.eq_bot_or_eq_top_of_homAction_mem U.ρ hφ p (isProjectiveSubmodule_iff.mp hp)
  have hdvd : finrank k X ∣ Nat.card (inertia V ⧸ N.subgroupOf (inertia V)) :=
    TauCeti.IsProjectiveRep.finrank_dvd_card (hExt.isProjectiveRep_homAction U.ρ) hirrX
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex] at hdvd
  exact ⟨finrank k X, hU_dim, hdvd⟩

/-- Conjugation by `t : G` maps the `σ`-isotypic component of `Res_N W` into the
`conjSubrep W.ρ t σ`-isotypic component. -/
private theorem asModuleConjEquiv_mem_isotypicComponent_conjSubrep
    {k G : Type*} [Field k] [Group G] {N : Subgroup G} [N.Normal] (W : FDRep k G)
    (σ : Subrepresentation (W.ρ.comp N.subtype)) (t : G)
    {x : Representation.asModule (W.ρ.comp N.subtype)}
    (hx : x ∈ isotypicComponent (MonoidAlgebra k N)
      (Representation.asModule (W.ρ.comp N.subtype)) σ.asSubmodule) :
    Representation.asModuleConjEquiv (N := N) W.ρ t x ∈
      isotypicComponent (MonoidAlgebra k N)
        (Representation.asModule (W.ρ.comp N.subtype))
        (_root_.Representation.conjSubrep W.ρ t σ).asSubmodule := by
  let ρN : Representation k N W := W.ρ.comp N.subtype
  let φt := Representation.asModuleConjEquiv (N := N) W.ρ t
  have hmem_conj_iff (R : Subrepresentation ρN) (y : ρN.asModule) :
      φt y ∈ (_root_.Representation.conjSubrep W.ρ t R).asSubmodule ↔ y ∈ R.asSubmodule := by
    have h1 : ρN.asModuleEquiv (φt y) = W.ρ t (ρN.asModuleEquiv y) :=
      Representation.asModuleConjEquiv_apply (N := N) W.ρ t y
    have hL : φt y ∈ (_root_.Representation.conjSubrep W.ρ t R).asSubmodule ↔
        ρN.asModuleEquiv (φt y) ∈ _root_.Representation.conjSubrep W.ρ t R :=
      Subrepresentation.mem_asSubmodule_iff
        (σ := _root_.Representation.conjSubrep W.ρ t R) (v := ρN.asModuleEquiv (φt y))
    have hR : y ∈ R.asSubmodule ↔ ρN.asModuleEquiv y ∈ R :=
      Subrepresentation.mem_asSubmodule_iff (σ := R) (v := ρN.asModuleEquiv y)
    rw [hL, hR, _root_.Representation.mem_conjSubrep_iff, h1, Representation.inv_self_apply]
  have hmem_symm_iff (R : Subrepresentation ρN) (y : ρN.asModule) :
      φt.symm y ∈ R.asSubmodule ↔
        y ∈ (_root_.Representation.conjSubrep W.ρ t R).asSubmodule := by
    have h := hmem_conj_iff R (φt.symm y)
    rw [φt.apply_symm_apply] at h
    exact h.symm
  have hx' : x ∈ sSup {S : Submodule (MonoidAlgebra k N) ρN.asModule |
      Nonempty (S ≃ₗ[MonoidAlgebra k N] σ.asSubmodule)} := hx
  rw [sSup_eq_iSup'] at hx'
  refine Submodule.iSup_induction _ (motive := fun z ↦ φt z ∈ _) hx' ?_ ?_ ?_
  · rintro ⟨S, ⟨eS⟩⟩ z hz
    let S_rep : Subrepresentation ρN :=
      Subrepresentation.subrepresentationSubmoduleOrderIso.symm S
    have heq_sub : S_rep.asSubmodule = S :=
      Subrepresentation.subrepresentationSubmoduleOrderIso.apply_symm_apply S
    have hz_S : z ∈ S_rep.asSubmodule := heq_sub.symm ▸ hz
    have hconj_mem :
        φt z ∈ (_root_.Representation.conjSubrep W.ρ t S_rep).asSubmodule :=
      (hmem_conj_iff S_rep z).mpr hz_S
    let e : S_rep.asSubmodule ≃ₗ[MonoidAlgebra k N] σ.asSubmodule :=
      (LinearEquiv.ofEq _ _ heq_sub).trans eS
    have h1_smul (r : MonoidAlgebra k N) (y : ρN.asModule) :
        φt (r • y) = MonoidAlgebra.conjNormalAlgAut k k N t r • φt y :=
      Representation.asModuleConjEquiv_smul (N := N) W.ρ t r y
    have hsymm_smul (r : MonoidAlgebra k N) (y : ρN.asModule) :
        φt.symm (r • y) =
          (MonoidAlgebra.conjNormalAlgAut k k N t).symm r • φt.symm y := by
      apply φt.injective
      rw [φt.apply_symm_apply, h1_smul, AlgEquiv.apply_symm_apply, φt.apply_symm_apply]
    let eConj : (_root_.Representation.conjSubrep W.ρ t S_rep).asSubmodule
        ≃ₗ[MonoidAlgebra k N] (_root_.Representation.conjSubrep W.ρ t σ).asSubmodule :=
      { toFun := fun y ↦
          ⟨φt (e ⟨φt.symm y.1, (hmem_symm_iff S_rep y.1).mpr y.2⟩).1,
            (hmem_conj_iff σ _).mpr (e _).2⟩
        invFun := fun y ↦
          ⟨φt (e.symm ⟨φt.symm y.1, (hmem_symm_iff σ y.1).mpr y.2⟩).1,
            (hmem_conj_iff S_rep _).mpr (e.symm _).2⟩
        map_add' := fun a b ↦ Subtype.ext <| by
          have hadd :
              (⟨φt.symm (a.1 + b.1),
                (hmem_symm_iff S_rep _).mpr (Submodule.add_mem _ a.2 b.2)⟩ :
                  S_rep.asSubmodule) =
              ⟨φt.symm a.1, (hmem_symm_iff S_rep a.1).mpr a.2⟩ +
                ⟨φt.symm b.1, (hmem_symm_iff S_rep b.1).mpr b.2⟩ :=
            Subtype.ext (map_add φt.symm a.1 b.1)
          change φt (e ⟨φt.symm (a.1 + b.1), _⟩).1 =
            φt (e ⟨φt.symm a.1, _⟩).1 + φt (e ⟨φt.symm b.1, _⟩).1
          rw [hadd, map_add, Submodule.coe_add, map_add]
        map_smul' := fun r a ↦ Subtype.ext <| by
          have hsub_smul :
              (⟨φt.symm (r • a.1),
                (hmem_symm_iff S_rep _).mpr (Submodule.smul_mem _ r a.2)⟩ :
                  S_rep.asSubmodule) =
              (MonoidAlgebra.conjNormalAlgAut k k N t).symm r •
                ⟨φt.symm a.1, (hmem_symm_iff S_rep a.1).mpr a.2⟩ := by
            apply Subtype.ext
            exact hsymm_smul r a.1
          change φt (e ⟨φt.symm (r • a.1), _⟩).1 =
            r • φt (e ⟨φt.symm a.1, _⟩).1
          rw [hsub_smul, map_smul, Submodule.coe_smul, h1_smul, AlgEquiv.apply_symm_apply]
        left_inv := fun a ↦ Subtype.ext (by simp)
        right_inv := fun a ↦ Subtype.ext (by simp) }
    have hsub_le : (_root_.Representation.conjSubrep W.ρ t S_rep).asSubmodule ≤
        isotypicComponent (MonoidAlgebra k N) ρN.asModule
          (_root_.Representation.conjSubrep W.ρ t σ).asSubmodule := by
      rw [← eConj.isotypicComponent_eq]
      exact Submodule.le_isotypicComponent _
    exact hsub_le hconj_mem
  · simp
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- If `W` is irreducible and `M_rep` is an `inertia V`-subrepresentation of `W` satisfying
`finrank k W = (inertia V).index * finrank k M_rep.toSubmodule`, then `M_rep` is irreducible. -/
private theorem isIrreducible_of_finrank_eq_index_mul
    {k G : Type*} [Field k] [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (W : FDRep k G) [Simple W] (V : FDRep k N)
    (M_rep : Subrepresentation (W.ρ.comp (inertia V).subtype))
    (hdim : finrank k W = (inertia V).index * finrank k M_rep.toSubmodule) :
    M_rep.toRepresentation.IsIrreducible := by
  classical
  have hW_irr : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  have hM_pos : 0 < finrank k M_rep.toSubmodule := by
    have hW_pos : 0 < finrank k W := hW_irr.finrank_pos
    by_contra h0
    have hzero : finrank k M_rep.toSubmodule = 0 := by omega
    rw [hzero, mul_zero] at hdim
    omega
  have _ : Nontrivial M_rep.toSubmodule := Module.nontrivial_of_finrank_pos hM_pos
  refine ⟨fun S ↦ (eq_or_ne S ⊥).imp_right fun hS_ne ↦ ?_⟩
  let S_W : Submodule k W := S.toSubmodule.map M_rep.toSubmodule.subtype
  have hS_W_finrank : finrank k S_W = finrank k S.toSubmodule := by
    have hinj : Function.Injective (M_rep.toSubmodule.subtype.comp S.toSubmodule.subtype) :=
      Subtype.val_injective.comp Subtype.val_injective
    have hrange :
        LinearMap.range (M_rep.toSubmodule.subtype.comp S.toSubmodule.subtype) = S_W := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.1, y.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    rw [← hrange]
    exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm
  have hS_W_ne_bot : S_W ≠ ⊥ := by
    intro hbot
    apply hS_ne
    refine Subrepresentation.toSubmodule_injective (Submodule.eq_bot_iff _ |>.mpr fun x hx ↦ ?_)
    have hx' : (x : W) ∈ S_W := ⟨x, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx'
    exact Subtype.ext hx'
  have hS_W_stable : ∀ (t : inertia V), ∀ w ∈ S_W, W.ρ (t : G) w ∈ S_W := by
    rintro t _ ⟨x, hx, rfl⟩
    exact ⟨M_rep.toRepresentation t x, S.apply_mem_toSubmodule t hx, rfl⟩
  let spanG : Submodule k W := ⨆ q : G ⧸ inertia V, S_W.map (W.ρ (Quotient.out q))
  have hspanG_stable : ∀ (g : G), ∀ w ∈ spanG, W.ρ g w ∈ spanG := by
    intro g w hw
    refine Submodule.iSup_induction _ (motive := fun x ↦ W.ρ g x ∈ spanG) hw ?_ ?_ ?_
    · rintro q _ ⟨x, hx, rfl⟩
      let q' : G ⧸ inertia V := QuotientGroup.mk (g * Quotient.out q)
      have ht_mem : (Quotient.out q')⁻¹ * (g * Quotient.out q) ∈ inertia V := by
        rw [← QuotientGroup.eq]
        exact QuotientGroup.out_eq' q'
      let t : inertia V := ⟨(Quotient.out q')⁻¹ * (g * Quotient.out q), ht_mem⟩
      have hmul : g * Quotient.out q = Quotient.out q' * (t : G) := by
        simp [t]
      have hval : W.ρ g (W.ρ (Quotient.out q) x) =
          W.ρ (Quotient.out q') (W.ρ (t : G) x) := by
        rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp]
      rw [hval]
      exact Submodule.mem_iSup_of_mem q' ⟨W.ρ (t : G) x, hS_W_stable t x hx, rfl⟩
    · simp
    · intro x y hx hy
      rw [map_add]
      exact spanG.add_mem hx hy
  let spanG_rep : Subrepresentation W.ρ := ⟨spanG, fun g _ hw ↦ hspanG_stable g _ hw⟩
  have hspanG_ne_bot : spanG_rep ≠ ⊥ := by
    intro hbot
    apply hS_W_ne_bot
    rw [Submodule.eq_bot_iff]
    intro w hw
    let q1 : G ⧸ inertia V := QuotientGroup.mk (1 : G)
    have hmem : W.ρ (Quotient.out q1) w ∈ spanG_rep.toSubmodule :=
      Submodule.mem_iSup_of_mem q1 ⟨w, hw, rfl⟩
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    have hinv := congrArg (W.ρ (Quotient.out q1)⁻¹) hmem
    simpa using hinv
  have hspanG_top : spanG = ⊤ := by
    have htop := (hW_irr.eq_bot_or_eq_top spanG_rep).resolve_left hspanG_ne_bot
    exact congrArg Subrepresentation.toSubmodule htop
  have hW_le : finrank k W ≤ (inertia V).index * finrank k S.toSubmodule := by
    let _ : Fintype (G ⧸ inertia V) := Fintype.ofFinite _
    let sumMap : ((q : G ⧸ inertia V) → S_W) →ₗ[k] W :=
      { toFun := fun f ↦ ∑ q : G ⧸ inertia V, W.ρ (Quotient.out q) (f q)
        map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by simp [Finset.smul_sum] }
    have hsurj : Function.Surjective sumMap := by
      rw [← LinearMap.range_eq_top, ← top_le_iff, ← hspanG_top]
      refine iSup_le fun q _ ⟨x, hx, hxq⟩ ↦ ?_
      refine ⟨Function.update 0 q ⟨x, hx⟩, ?_⟩
      simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single q]
      · simp [hxq]
      · intro q' _ hq'
        simp [Function.update_of_ne hq']
      · intro h
        exact absurd (Finset.mem_univ q) h
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hS_W_finrank] at hle
    exact hle
  have hS_ge : finrank k M_rep.toSubmodule ≤ finrank k S.toSubmodule := by
    have hidx_pos : 0 < (inertia V).index := Subgroup.index_pos
    rw [hdim] at hW_le
    exact Nat.le_of_mul_le_mul_left hW_le hidx_pos
  exact Subrepresentation.toSubmodule_injective
    (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hS_ge))

/-- For a simple `W : FDRep k G` and a simple `V : FDRep k N` over which `W` lies, there exists a
simple `U : FDRep k (inertia V)` lying over `V` with `finrank k W = (inertia V).index * finrank k U`
(universe-polymorphic in `k` and `G`). -/
private theorem exists_simple_inertia_finrank_eq
    {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (W : FDRep k G) [Simple W] (V : FDRep k N) [Simple V]
    (hV : W.LiesOver N.subtype V) :
    ∃ (U : FDRep k (inertia V)) (_ : Simple U),
      U.LiesOver (Subgroup.inclusion (le_inertia V)) V ∧
      finrank k W = (inertia V).index * finrank k U := by
  classical
  have hW_irr : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  have hV_irr : Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
  obtain ⟨f, hf⟩ := liesOver_iff.mp hV
  let fInt : Representation.IntertwiningMap V.ρ (W.ρ.comp N.subtype) :=
    ((FDRep.forget₂HomLinearEquiv _ _).symm f).hom
  have hfInt : fInt ≠ 0 := fun h0 ↦ hf <| by
    apply Action.Hom.ext
    ext x
    exact DFunLike.congr_fun h0 x
  have hf_inj : Function.Injective fInt :=
    (hV_irr.injective_or_eq_zero fInt).resolve_right hfInt
  have hf_inter (n : N) (v : V) : fInt (V.ρ n v) = W.ρ (n : G) (fInt v) :=
    Representation.IntertwiningMap.isIntertwining _ _ fInt n v
  let σ : Subrepresentation (W.ρ.comp N.subtype) :=
    { toSubmodule := LinearMap.range fInt.toLinearMap
      apply_mem_toSubmodule := by
        rintro n _ ⟨v, rfl⟩
        exact ⟨V.ρ n v, hf_inter n v⟩ }
  let eVσ : Representation.Equiv V.ρ σ.toRepresentation :=
    Representation.Equiv.mk
      (LinearEquiv.ofInjective fInt.toLinearMap hf_inj)
      fun n ↦ LinearMap.ext fun v ↦ Subtype.ext (hf_inter n v)
  have hσ_iso : Nonempty (V ≅ FDRep.of σ.toRepresentation) :=
    nonempty_fdRepIso_iff.mpr ⟨eVσ⟩
  have hσ_irr : σ.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv eVσ.toLinearEquiv
      (fun n v ↦ DFunLike.congr_fun (eVσ.toIntertwiningMap.isIntertwining' n) v) hV_irr
  have hσ_atom : IsAtom σ := by
    rw [← Subrepresentation.isSimpleModule_asSubmodule_iff,
      ← σ.asModuleEquivAsSubmodule.isSimpleModule_iff,
      ← Representation.irreducible_iff_isSimpleModule_asModule]
    exact hσ_irr
  have hinertia_eq : inertia (FDRep.of σ.toRepresentation) = inertia V :=
    (inertia_congr hσ_iso.some).symm
  let ρN : Representation k N W := W.ρ.comp N.subtype
  let M_iso : Submodule (MonoidAlgebra k N) ρN.asModule :=
    isotypicComponent (MonoidAlgebra k N) ρN.asModule σ.asSubmodule
  let M_sub : Submodule k W :=
    (M_iso.restrictScalars k).comap ρN.asModuleEquiv.symm.toLinearMap
  have hM_stable : ∀ (t : inertia V), ∀ w ∈ M_sub, W.ρ (t : G) w ∈ M_sub := by
    intro t w hw
    have ht : (t : G) ∈ inertia (FDRep.of σ.toRepresentation) := hinertia_eq.symm ▸ t.2
    have hcomp_eq :
        Representation.conjSubrepIsotypicComponent W.ρ σ hσ_atom (t : G) =
          Representation.conjSubrepIsotypicComponent W.ρ σ hσ_atom 1 := by
      rw [Representation.conjSubrepIsotypicComponent_eq_iff W.ρ σ hσ_atom]
      simpa using ht
    have hsub_eq :
        isotypicComponent (MonoidAlgebra k N) ρN.asModule
            (_root_.Representation.conjSubrep W.ρ (t : G) σ).asSubmodule = M_iso := by
      have h1 := congrArg Subtype.val hcomp_eq
      simp only [Representation.coe_conjSubrepIsotypicComponent] at h1
      rw [_root_.Representation.conjSubrep_one] at h1
      exact h1
    have hmem := asModuleConjEquiv_mem_isotypicComponent_conjSubrep W σ (t : G)
      (x := ρN.asModuleEquiv.symm w) hw
    have hact : Representation.asModuleConjEquiv (N := N) W.ρ (t : G) (ρN.asModuleEquiv.symm w) =
        ρN.asModuleEquiv.symm (W.ρ (t : G) w) :=
      Representation.asModuleConjEquiv_apply (N := N) W.ρ (t : G) (ρN.asModuleEquiv.symm w)
    rw [hsub_eq, hact] at hmem
    exact hmem
  let M_rep : Subrepresentation (W.ρ.comp (inertia V).subtype) :=
    { toSubmodule := M_sub
      apply_mem_toSubmodule := fun t _ hw ↦ hM_stable t _ hw }
  have hW_eq_index_mul : finrank k W = (inertia V).index * finrank k M_rep.toSubmodule := by
    have _ : IsSemisimpleModule (MonoidAlgebra k N) ρN.asModule :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
        (_root_.Representation.isSemisimpleRepresentation_comp_subtype W.ρ)
    have _ : IsNoetherian (MonoidAlgebra k N) ρN.asModule :=
      isNoetherian_of_tower k inferInstance
    let _ : Fintype (isotypicComponents (MonoidAlgebra k N) ρN.asModule) := Fintype.ofFinite _
    let _ : Fintype (G ⧸ inertia (FDRep.of σ.toRepresentation)) := Fintype.ofFinite _
    have hM_eq_iso : finrank k M_rep.toSubmodule = finrank k M_iso := by
      let eMI : M_rep.toSubmodule ≃ₗ[k] M_iso :=
        { toFun := fun x ↦ ⟨ρN.asModuleEquiv.symm x.1, x.2⟩
          invFun := fun x ↦ ⟨ρN.asModuleEquiv x.1, by
            change ρN.asModuleEquiv.symm (ρN.asModuleEquiv x.1) ∈ M_iso
            rw [ρN.asModuleEquiv.symm_apply_apply]
            exact x.2⟩
          left_inv := fun x ↦ Subtype.ext (ρN.asModuleEquiv.apply_symm_apply x.1)
          right_inv := fun x ↦ Subtype.ext (ρN.asModuleEquiv.symm_apply_apply x.1)
          map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
      exact eMI.finrank_eq
    have hcomp_dim (c : isotypicComponents (MonoidAlgebra k N) ρN.asModule) :
        finrank k c.1 = finrank k M_iso := by
      let q := Representation.isotypicComponentsEquivQuotientInertia W.ρ σ hσ_atom c
      have hq : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq' q
      have hc : c = Representation.conjSubrepIsotypicComponent W.ρ σ hσ_atom (Quotient.out q) := by
        calc
          c = (Representation.isotypicComponentsEquivQuotientInertia W.ρ σ hσ_atom).symm q :=
            ((Representation.isotypicComponentsEquivQuotientInertia W.ρ σ hσ_atom).symm_apply_apply
              c).symm
          _ = (Representation.isotypicComponentsEquivQuotientInertia W.ρ σ hσ_atom).symm
                (QuotientGroup.mk (Quotient.out q)) := by rw [hq]
          _ = Representation.conjSubrepIsotypicComponent W.ρ σ hσ_atom (Quotient.out q) :=
            Representation.isotypicComponentsEquivQuotientInertia_symm_mk W.ρ σ hσ_atom
              (Quotient.out q)
      have _ : IsSimpleModule (MonoidAlgebra k N) σ.asSubmodule :=
        Subrepresentation.isSimpleModule_asSubmodule_iff.mpr hσ_atom
      have _ : FiniteDimensional k σ.asSubmodule :=
        Module.Finite.of_injective (σ.asSubmodule.subtype.restrictScalars k) Subtype.val_injective
      let g := Quotient.out q
      have hτ_atom : IsAtom (_root_.Representation.conjSubrep W.ρ g σ) :=
        _root_.Representation.isAtom_conjSubrep_iff.mpr hσ_atom
      have _ : IsSimpleModule (MonoidAlgebra k N)
          (_root_.Representation.conjSubrep W.ρ g σ).asSubmodule :=
        Subrepresentation.isSimpleModule_asSubmodule_iff.mpr hτ_atom
      have _ : FiniteDimensional k (_root_.Representation.conjSubrep W.ρ g σ).asSubmodule :=
        Module.Finite.of_injective
          ((_root_.Representation.conjSubrep W.ρ g σ).asSubmodule.subtype.restrictScalars k)
          Subtype.val_injective
      obtain ⟨eM⟩ := TauCeti.nonempty_linearEquiv_isotypicComponent (k := k)
        (A := MonoidAlgebra k N) (M := ρN.asModule) (S := σ.asSubmodule)
      obtain ⟨eC⟩ := TauCeti.nonempty_linearEquiv_isotypicComponent (k := k)
        (A := MonoidAlgebra k N) (M := ρN.asModule)
        (S := (_root_.Representation.conjSubrep W.ρ g σ).asSubmodule)
      rw [hc, Representation.coe_conjSubrepIsotypicComponent,
        (eC.restrictScalars k).finrank_eq, (eM.restrictScalars k).finrank_eq,
        Module.finrank_pi_fintype, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
        Representation.finrank_linearMap_conjSubrep W.ρ g σ,
        Representation.finrank_asSubmodule_conjSubrep W.ρ g σ]
    have _ (c : isotypicComponents (MonoidAlgebra k N) ρN.asModule) :
        FiniteDimensional k c.1 :=
      Module.Finite.of_injective (c.1.subtype.restrictScalars k) Subtype.val_injective
    let eIso1 : ρN.asModule ≃ₗ[MonoidAlgebra k N]
        (c : isotypicComponents (MonoidAlgebra k N) ρN.asModule) → c.1 :=
      IsSemisimpleModule.linearEquivIsotypicComponents (MonoidAlgebra k N) ρN.asModule ≪≫ₗ
        DFinsupp.linearEquivFunOnFintype
    let eIso : W ≃ₗ[k] (c : isotypicComponents (MonoidAlgebra k N) ρN.asModule) → c.1 :=
      ρN.asModuleEquiv.symm.trans (eIso1.restrictScalars k)
    have h1 := eIso.finrank_eq
    rw [Module.finrank_pi_fintype] at h1
    simp_rw [hcomp_dim] at h1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Representation.card_isotypicComponents_eq_inertia_index W.ρ σ hσ_atom, hinertia_eq] at h1
    rw [hM_eq_iso]
    exact h1
  have hM_irr : M_rep.toRepresentation.IsIrreducible :=
    isIrreducible_of_finrank_eq_index_mul W V M_rep hW_eq_index_mul
  let U : FDRep k (inertia V) := FDRep.of M_rep.toRepresentation
  have hU_simple : Simple U := (FDRep.simple_iff_isIrreducible U).mpr (by
    change M_rep.toRepresentation.IsIrreducible
    exact hM_irr)
  have hU_lies : U.LiesOver (Subgroup.inclusion (le_inertia V)) V := by
    have hf_range : ∀ v : V, fInt v ∈ M_sub := fun v ↦ by
      have hmem_σ : ρN.asModuleEquiv.symm (fInt v) ∈ σ.asSubmodule :=
        ⟨v, rfl⟩
      exact Submodule.le_isotypicComponent σ.asSubmodule hmem_σ
    let gInt : Representation.IntertwiningMap V.ρ (U.ρ.comp (Subgroup.inclusion (le_inertia V))) :=
      { toFun := fun v ↦ ⟨fInt v, hf_range v⟩
        map_add' := fun x y ↦ Subtype.ext (map_add fInt x y)
        map_smul' := fun c x ↦ Subtype.ext (map_smul fInt c x)
        isIntertwining' := fun n ↦ LinearMap.ext fun v ↦ Subtype.ext (hf_inter n v) }
    refine liesOver_iff.mpr ⟨FDRep.forget₂HomLinearEquiv _ _ (Rep.ofHom gInt), fun h0 ↦ hfInt ?_⟩
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)
    have hv := ConcreteCategory.congr_hom h0 v
    exact congrArg Subtype.val hv
  exact ⟨U, hU_simple, hU_lies, hW_eq_index_mul⟩

section MainCliffordIto

variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
  {N : Subgroup G} [N.Normal]

/-- **Clifford–Ito relative degree divisibility** (`LiesOver` form):
for a normal subgroup `N ⊴ G` of a finite group `G`, an algebraically closed field `k` of
characteristic zero, a simple `W : FDRep k G`, and a simple `V : FDRep k N` over which `W` lies,
`Module.finrank k V ∣ Module.finrank k W` and
`Module.finrank k W ∣ N.index * Module.finrank k V`. -/
theorem clifford_finrank_dvd_index_mul_finrank
    (W : FDRep k G) [Simple W] (V : FDRep k N) [Simple V]
    (hV : W.LiesOver N.subtype V) :
    finrank k V ∣ finrank k W ∧ finrank k W ∣ N.index * finrank k V := by
  obtain ⟨U, hU_simple, hU_lies, hW_U⟩ := exists_simple_inertia_finrank_eq W V hV
  obtain ⟨e, hU_dim, he_dvd⟩ := exists_mul_finrank_eq_of_liesOver_inertia V U hU_lies
  have hW_dim : finrank k W = (e * (inertia V).index) * finrank k V := by
    rw [hW_U, hU_dim]
    ring
  have hprod_dvd : e * (inertia V).index ∣ N.index := by
    rw [← Subgroup.relIndex_mul_index (le_inertia V)]
    exact Nat.mul_dvd_mul_right he_dvd (inertia V).index
  refine ⟨⟨e * (inertia V).index, by rw [hW_dim, mul_comm]⟩, ?_⟩
  rw [hW_dim]
  exact Nat.mul_dvd_mul_right hprod_dvd (finrank k V)

/-- **Clifford–Ito quotient degree divisibility**: under the hypotheses of
`FDRep.clifford_finrank_dvd_index_mul_finrank`, the ratio
`Module.finrank k W / Module.finrank k V` divides `N.index`. -/
theorem clifford_finrank_div_dvd_index
    (W : FDRep k G) [Simple W] (V : FDRep k N) [Simple V]
    (hV : W.LiesOver N.subtype V) :
    (finrank k W / finrank k V) ∣ N.index := by
  have hV_pos : 0 < finrank k V := (FDRep.isIrreducible_of_simple V).finrank_pos
  obtain ⟨hdvd1, hdvd2⟩ := clifford_finrank_dvd_index_mul_finrank W V hV
  obtain ⟨q, hq⟩ := hdvd1
  rw [hq, Nat.mul_div_cancel_left q hV_pos]
  rw [hq, mul_comm (finrank k V) q] at hdvd2
  exact (Nat.mul_dvd_mul_iff_right hV_pos).mp hdvd2

/-- **Clifford–Ito relative degree divisibility** (nonzero-morphism form):
if `V : FDRep k N` admits a nonzero morphism into `Subgroup.resFDRep N W`, then
`Module.finrank k V ∣ Module.finrank k W` and
`Module.finrank k W ∣ N.index * Module.finrank k V`. -/
theorem clifford_finrank_dvd_index_mul_finrank_of_hom
    (W : FDRep k G) [Simple W] (V : FDRep k N) [Simple V]
    (hV : ∃ f : V ⟶ Subgroup.resFDRep N W, f ≠ 0) :
    finrank k V ∣ finrank k W ∧ finrank k W ∣ N.index * finrank k V :=
  clifford_finrank_dvd_index_mul_finrank W V (liesOver_iff.mpr hV)

end MainCliffordIto

section CharacterConstituent

variable {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]

/-- **Clifford–Ito relative degree divisibility** (complex character-constituent form):
if `W : FDRep ℂ G` is simple, `V : FDRep ℂ N` is simple, and `V.character` belongs to
`TauCeti.irreducibleConstituents ℂ (Subgroup.resFDRep N W).character`, then
`Module.finrank ℂ V ∣ Module.finrank ℂ W`,
`Module.finrank ℂ W ∣ N.index * Module.finrank ℂ V`, and
`(Module.finrank ℂ W / Module.finrank ℂ V) ∣ N.index`. -/
theorem clifford_character_degree_dvd_index_mul [Fintype N]
    (W : FDRep ℂ G) [Simple W] (V : FDRep ℂ N) [Simple V]
    (hV : V.character ∈ irreducibleConstituents ℂ (Subgroup.resFDRep N W).character) :
    finrank ℂ V ∣ finrank ℂ W ∧
      finrank ℂ W ∣ N.index * finrank ℂ V ∧
      (finrank ℂ W / finrank ℂ V) ∣ N.index := by
  have hmem := (mem_irreducibleConstituents_character_iff_finrank (Subgroup.resFDRep N W)
    (FDRep.character_mem_irreducibleCharacters V)).mp hV
  obtain ⟨V', hV'_simple, hchar_eq, hpos⟩ := hmem
  have _ : Simple V' := hV'_simple
  have hlies' : W.LiesOver N.subtype V' :=
    have _ : Nontrivial (V' ⟶ Subgroup.resFDRep N W) := Module.nontrivial_of_finrank_pos hpos
    FDRep.liesOver_iff.mpr (exists_ne 0)
  have hdim_eq : finrank ℂ V' = finrank ℂ V := by
    have h1 := congrFun hchar_eq 1
    rw [FDRep.char_one, FDRep.char_one] at h1
    exact_mod_cast h1
  obtain ⟨h1, h2⟩ := clifford_finrank_dvd_index_mul_finrank W V' hlies'
  have h3 := clifford_finrank_div_dvd_index W V' hlies'
  rw [hdim_eq] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end CharacterConstituent

end CliffordIto

/-! ### 3. Concrete Witness on `DihedralGroup 4` -/

section Witness

/-- **Concrete central-index divisibility witness on `DihedralGroup 4`**:
the center of `DihedralGroup 4` has index `4`, and the faithful two-dimensional irreducible complex
representation `FDRep.of (irreducibleRepresentation ℂ i)` has degree `2` dividing
`(Subgroup.center (DihedralGroup 4)).index = 4`. -/
theorem exists_dihedralGroupFour_central_index_divisibility_witness :
    ∃ W : FDRep ℂ (DihedralGroup 4), CategoryTheory.Simple W ∧
      W.ρ.ker = ⊥ ∧
      finrank ℂ W = 2 ∧
      (Subgroup.center (DihedralGroup 4)).index = 4 ∧
      finrank ℂ W ∣ (Subgroup.center (DihedralGroup 4)).index := by
  obtain ⟨i, hdeg, hker, -⟩ :=
    exists_irreducibleRepresentation_dihedralGroupFour_ker_lt_scalarCenter
  let W : FDRep ℂ (DihedralGroup 4) := FDRep.of (irreducibleRepresentation ℂ i)
  have hW_simple : CategoryTheory.Simple W :=
    (FDRep.simple_iff_isIrreducible W).mpr (by
      change (irreducibleRepresentation ℂ i).IsIrreducible
      infer_instance)
  have hW_dim : finrank ℂ W = 2 := by
    have h1 : finrank ℂ W = characterDegree ℂ i := by
      have hc := W.char_one
      rw [FDRep.character_of, character_irreducibleRepresentation, irreducibleCharacter_one] at hc
      exact_mod_cast hc.symm
    exact h1.trans hdeg
  have hZ_eq :
      Subgroup.center (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) :=
    DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide)
  have hcardZ : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
    rw [hZ_eq, Nat.card_zpowers]
    have h1 : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 := by decide
    have h2 : (DihedralGroup.r (2 : ZMod 4)) ≠ 1 := by decide
    exact orderOf_eq_prime h1 h2
  have hZ_index : (Subgroup.center (DihedralGroup 4)).index = 4 := by
    have hmul := Subgroup.index_mul_card (Subgroup.center (DihedralGroup 4))
    have hcardD4 : Nat.card (DihedralGroup 4) = 8 := by
      rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    rw [hcardZ, hcardD4] at hmul
    omega
  exact ⟨W, hW_simple, hker, hW_dim, hZ_index, FDRep.finrank_dvd_index_center W⟩

end Witness

end FDRep
