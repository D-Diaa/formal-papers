module

public import PaperLib.Condensed.Solid.Stability.DiscreteSolid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Category.LightProfinite.Sequence

/-!
# Solid Condensed Abelian Groups: Concrete Witnesses and Null-Sequence Extensions

This module constructs concrete, non-zero solid condensed abelian groups (`ℤ`, `ℤ/nℤ`,
`ℤ_p = lim_n ℤ/p^nℤ`, and `∏_ℕ ℤ`) and establishes unique extension and vanishing lemmas for
solidification on the convergent-sequence profinite space `ℕ∪{∞}`.

## Main results

* **Concrete solid abelian groups & non-vacuity witnesses**: discrete `ℤ` (`discreteInt`),
  finite cyclic groups `ℤ/nℤ` (`discreteZMod`), `p`-adic integers `ℤ_p = lim_n ℤ/p^nℤ`
  (`pAdicCondensedInt`), and `∏_ℕ ℤ` (`prodNatDiscreteInt`), each proved solid and non-zero.
* **Null-sequence map extensions**: unique solid extension of maps and sections on the convergent
  sequence profinite space `ℕ∪{∞}` (`nullSeqMap_extends_uniquely_to_solid`,
  `nullSeqSection_extends_uniquely_to_solid`, `nullSeqSolidExtend_comp_infty`,
  `isSolid_nullSeqSolid`).
-/

public section

universe u v

open CategoryTheory Limits Opposite Condensed PaperLib.Condensed.AbExactness

namespace Condensed.SolidStability

noncomputable section

section ConcreteWitnesses

private def lcEval0 {R : Type (u + 1)} [Ring R] {M : ModuleCat.{u + 1} R} {T : CompHaus.{u}}
    (x : ((CondensedMod.LocallyConstant.functor R).obj M).obj.obj ⟨T⟩) (t : T) : M :=
  let f : LocallyConstant T M := x
  f t

/-- Transport an additive commutative group `A : Type v` to
`ModuleCat.{max (u + 1) v} (ULift.{max (u + 1) v} ℤ)`. -/
@[expose] def uliftAbMod (A : Type v) [AddCommGroup A] :
    ModuleCat.{max (u + 1) v} (ULift.{max (u + 1) v} ℤ) :=
  let _ : Module (ULift.{max (u + 1) v} ℤ) (ULift.{max (u + 1) v} A) :=
    { smul := fun r a ↦ ULift.up (r.down • a.down)
      one_smul := fun a ↦ by cases a; simp
      mul_smul := fun r s a ↦ by cases a; exact congr_arg ULift.up (mul_smul r.down s.down _)
      smul_zero := fun r ↦ congr_arg ULift.up (smul_zero r.down)
      smul_add := fun r a b ↦ congr_arg ULift.up (smul_add r.down a.down b.down)
      add_smul := fun r s a ↦ congr_arg ULift.up (add_smul r.down s.down a.down)
      zero_smul := fun a ↦ congr_arg ULift.up (zero_smul ℤ a.down) }
  ModuleCat.of.{max (u + 1) v} (ULift.{max (u + 1) v} ℤ) (ULift.{max (u + 1) v} A)

/-- Transport an additive group homomorphism `A →+ B` to
`ModuleCat.{max (u + 1) v} (ULift.{max (u + 1) v} ℤ)`. -/
@[expose] def uliftAbHom {A B : Type v} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    uliftAbMod.{u, v} A ⟶ uliftAbMod.{u, v} B :=
  ModuleCat.ofHom
    { toFun := fun a ↦ ULift.up (f a.down)
      map_add' := fun a b ↦ congr_arg ULift.up (f.map_add a.down b.down)
      map_smul' := fun r a ↦ congr_arg ULift.up (map_zsmul f r.down a.down) }

private lemma lcFunctor_not_isZero (A : Type) [AddCommGroup A] [Nontrivial A] :
    ¬ IsZero ((CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj
      (uliftAbMod.{u, 0} A)) := by
  intro hz
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have h10 :
      (𝟙 ((CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj
        (uliftAbMod.{u, 0} A))) = 0 :=
    hz.eq_of_src _ _
  let pt : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  let oneSec : ((CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj
      (uliftAbMod.{u, 0} A)).obj.obj ⟨pt⟩ :=
    LocallyConstant.const pt (ULift.up a : uliftAbMod.{u, 0} A)
  have heq : a = 0 := congr_arg
    (fun φ : (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj
        (uliftAbMod.{u, 0} A) ⟶ _ ↦
      (lcEval0 (M := uliftAbMod.{u, 0} A) (φ.hom.app ⟨pt⟩ oneSec) PUnit.unit :
        ULift.{u + 1} A).down) h10
  exact ha heq

/-- Discrete condensed abelian group `ℤ` in `CondensedAb.{u}`. -/
def discreteInt : CondensedAb.{u} :=
  (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj (uliftAbMod.{u, 0} ℤ)

/-- Discrete `ℤ` is a solid condensed abelian group. -/
theorem isSolid_discreteInt : CondensedMod.IsSolid (ULift.{u + 1} ℤ) discreteInt.{u} :=
  isSolid_discrete_bridge (ULift.{u + 1} ℤ) (uliftAbMod.{u, 0} ℤ)

/-- Discrete `ℤ` is non-zero in `CondensedAb.{u}` (non-vacuity witness). -/
theorem discreteInt_not_isZero : ¬ IsZero discreteInt.{u} := lcFunctor_not_isZero.{u} ℤ

/-- Discrete condensed finite cyclic group `ℤ/nℤ` in `CondensedAb.{u}`. -/
def discreteZMod (n : ℕ) : CondensedAb.{u} :=
  (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj (uliftAbMod.{u, 0} (ZMod n))

/-- Every discrete condensed finite cyclic group `ℤ/nℤ` is solid. -/
theorem isSolid_discreteZMod (n : ℕ) :
    CondensedMod.IsSolid (ULift.{u + 1} ℤ) (discreteZMod.{u} n) :=
  isSolid_discrete_bridge (ULift.{u + 1} ℤ) (uliftAbMod.{u, 0} (ZMod n))

/-- For `n > 1`, discrete `ℤ/nℤ` is non-zero in `CondensedAb.{u}`. -/
theorem discreteZMod_not_isZero {n : ℕ} (hn : 1 < n) : ¬ IsZero (discreteZMod.{u} n) :=
  have : Fact (1 < n) := ⟨hn⟩
  lcFunctor_not_isZero.{u} (ZMod n)

/-- The inverse system `n ↦ ℤ/p^nℤ` indexed by `ℕᵒᵖ` in `ModuleCat.{u + 1} (ULift.{u + 1} ℤ)`. -/
@[expose] def pAdicQuotientDiagram (p : ℕ) :
    ℕᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} ℤ) where
  obj n := uliftAbMod.{u, 0} (ZMod (p ^ n.unop))
  map {n m} f :=
    uliftAbHom.{u, 0}
      (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ m.unop))).toAddMonoidHom
  map_id n := by
    ext x
    change ULift.up (ZMod.castHom (pow_dvd_pow p (le_refl n.unop)) (ZMod (p ^ n.unop)) x.down) = x
    rw [ZMod.castHom_self]
    rfl
  map_comp {n m k} f g := by
    ext x
    have h1 := pow_dvd_pow p (leOfHom g.unop)
    have h2 := pow_dvd_pow p (leOfHom f.unop)
    have h3 := pow_dvd_pow p (leOfHom (f ≫ g).unop)
    change ULift.up (ZMod.castHom h3 (ZMod (p ^ k.unop)) x.down) =
      ULift.up (ZMod.castHom h1 (ZMod (p ^ k.unop)) (ZMod.castHom h2 (ZMod (p ^ m.unop)) x.down))
    congr 1
    exact (RingHom.congr_fun (ZMod.castHom_comp h1 h2) x.down).symm

@[simp]
lemma pAdicQuotientDiagram_obj (p : ℕ) (n : ℕᵒᵖ) :
    (pAdicQuotientDiagram.{u} p).obj n = uliftAbMod.{u, 0} (ZMod (p ^ n.unop)) := rfl

@[simp]
lemma pAdicQuotientDiagram_map (p : ℕ) {n m : ℕᵒᵖ} (f : n ⟶ m) :
    (pAdicQuotientDiagram.{u} p).map f =
      uliftAbHom.{u, 0}
        (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ m.unop))).toAddMonoidHom :=
  rfl

/-- The condensed `p`-adic integers `ℤ_p = lim_n Discrete(ℤ/p^nℤ)` in `CondensedAb.{u}`. -/
def pAdicCondensedInt (p : ℕ) : CondensedAb.{u} :=
  let _ : HasLimitsOfSize.{0, 0} CondensedAb.{u} :=
    hasLimitsOfSizeShrink.{0, 0, u + 1, u + 1} CondensedAb.{u}
  limit (pAdicQuotientDiagram.{u} p ⋙ CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ))

/-- The condensed `p`-adic integers `ℤ_p = lim_n Discrete(ℤ/p^nℤ)` are solid. -/
theorem isSolid_pAdicCondensedInt (p : ℕ) :
    CondensedMod.IsSolid (ULift.{u + 1} ℤ) (pAdicCondensedInt.{u} p) :=
  let _ : HasLimitsOfSize.{0, 0} CondensedAb.{u} :=
    hasLimitsOfSizeShrink.{0, 0, u + 1, u + 1} CondensedAb.{u}
  isSolid_cofilteredLimit_discrete (ULift.{u + 1} ℤ) (pAdicQuotientDiagram.{u} p)

/-- For every `p > 1`, the condensed `p`-adic integers `ℤ_p` are non-zero (non-vacuity witness). -/
theorem pAdicCondensedInt_not_isZero {p : ℕ} (hp : 1 < p) :
    ¬ IsZero (pAdicCondensedInt.{u} p) := by
  have : Fact (1 < p) := ⟨hp⟩
  let _ : HasLimitsOfSize.{0, 0} CondensedAb.{u} :=
    hasLimitsOfSizeShrink.{0, 0, u + 1, u + 1} CondensedAb.{u}
  intro hz
  let D := pAdicQuotientDiagram.{u} p ⋙ CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)
  let oneCone : Cone D :=
    { pt := (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj (uliftAbMod.{u, 0} ℤ)
      π :=
        { app := fun n ↦ (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).map
            (uliftAbHom.{u, 0} (Int.castAddHom (ZMod (p ^ n.unop))) :
              uliftAbMod.{u, 0} ℤ ⟶ (pAdicQuotientDiagram.{u} p).obj n)
          naturality := fun {n m} f ↦ by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map, D,
              Functor.comp_obj, Functor.comp_map, pAdicQuotientDiagram]
            rw [Category.id_comp, ← Functor.map_comp]
            congr 1
            refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
            change ULift.up ((y.down : ZMod (p ^ m.unop))) =
              ULift.up (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ m.unop))
                (y.down : ZMod (p ^ n.unop)))
            congr 1
            rw [map_intCast] } }
  have hproj :
      limit.lift D oneCone ≫ limit.π D (Opposite.op 1) =
      (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).map
        (uliftAbHom.{u, 0} (Int.castAddHom (ZMod (p ^ 1))) :
          uliftAbMod.{u, 0} ℤ ⟶ (pAdicQuotientDiagram.{u} p).obj (Opposite.op 1)) :=
    limit.lift_π oneCone (Opposite.op 1)
  have hzlim : limit.lift D oneCone = 0 := hz.eq_of_tgt (limit.lift D oneCone) 0
  rw [hzlim, zero_comp] at hproj
  let pt : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  let oneSec : oneCone.pt.obj.obj ⟨pt⟩ :=
    LocallyConstant.const pt (ULift.up (1 : ℤ) : uliftAbMod.{u, 0} ℤ)
  have heq := congr_arg
    (fun φ : oneCone.pt ⟶ (CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).obj
      (uliftAbMod.{u, 0} (ZMod (p ^ 1))) ↦
      (lcEval0 (M := uliftAbMod.{u, 0} (ZMod (p ^ 1))) (φ.hom.app ⟨pt⟩ oneSec)
        PUnit.unit : ULift.{u + 1} (ZMod (p ^ 1))).down) hproj
  have h1 : (0 : ZMod (p ^ 1)) = (1 : ZMod (p ^ 1)) := by
    have hL : (lcEval0 (M := uliftAbMod.{u, 0} (ZMod (p ^ 1)))
        ((0 : oneCone.pt ⟶ _).hom.app ⟨pt⟩ oneSec) PUnit.unit :
        ULift.{u + 1} (ZMod (p ^ 1))).down = 0 := rfl
    have hR : (lcEval0 (M := uliftAbMod.{u, 0} (ZMod (p ^ 1)))
        (((CondensedMod.LocallyConstant.functor (ULift.{u + 1} ℤ)).map
          (uliftAbHom.{u, 0} (Int.castAddHom (ZMod (p ^ 1))))).hom.app ⟨pt⟩ oneSec) PUnit.unit :
        ULift.{u + 1} (ZMod (p ^ 1))).down = 1 :=
      Int.cast_one
    exact hL.symm.trans (heq.trans hR)
  have : Fact (1 < p ^ 1) := by simpa [pow_one] using ‹Fact (1 < p)›
  exact zero_ne_one h1

/-- The countable product `∏_ℕ ℤ` in `CondensedAb.{u}`. -/
def prodNatDiscreteInt : CondensedAb.{u} := ∏ᶜ (fun _ : ULift.{u + 1} ℕ ↦ discreteInt.{u})

/-- The countable product `∏_ℕ ℤ` is a solid condensed abelian group. -/
theorem isSolid_prodNatDiscreteInt :
    CondensedMod.IsSolid (ULift.{u + 1} ℤ) prodNatDiscreteInt.{u} :=
  isSolid_prod (fun _ : ULift.{u + 1} ℕ ↦ discreteInt.{u}) (fun _ ↦ isSolid_discreteInt.{u})

/-- The countable product `∏_ℕ ℤ` is non-zero in `CondensedAb.{u}` (non-vacuity witness). -/
theorem prodNatDiscreteInt_not_isZero : ¬ IsZero prodNatDiscreteInt.{u} := by
  intro hz
  have hret : Retract discreteInt.{u} prodNatDiscreteInt.{u} :=
    { i := Pi.lift fun _ : ULift.{u + 1} ℕ ↦ 𝟙 discreteInt.{u}
      r := Pi.π (fun _ : ULift.{u + 1} ℕ ↦ discreteInt.{u}) (ULift.up 0)
      retract := limit.lift_π _ (Discrete.mk (ULift.up 0)) }
  have h10 : (𝟙 discreteInt.{u} : discreteInt.{u} ⟶ discreteInt.{u}) = 0 := by
    rw [← hret.retract, hz.eq_of_tgt hret.i 0, zero_comp]
  exact discreteInt_not_isZero.{u} ((IsZero.iff_id_eq_zero discreteInt.{u}).mpr h10)

end ConcreteWitnesses

section NullSeqExtensions

open LightProfinite OnePoint

/-- The convergent-sequence profinite space `ℕ∪{∞}` viewed in `Profinite.{0}`. -/
@[expose] def natUnionInftyProfinite : Profinite.{0} := lightToProfinite.obj ℕ∪{∞}

/-- The solidification morphism `R[ℕ∪{∞}] ⟶ R[ℕ∪{∞}]^\solid` on the null-sequence profinite
space `ℕ∪{∞}`. -/
@[expose] def nullSeqSolidification (R : Type 1) [Ring R] :
    (profiniteFree R).obj natUnionInftyProfinite ⟶
      (profiniteSolid R).obj natUnionInftyProfinite :=
  (profiniteSolidification R).app natUnionInftyProfinite

lemma nullSeqSolidification_def (R : Type 1) [Ring R] :
    nullSeqSolidification R = (profiniteSolidification R).app natUnionInftyProfinite := rfl

/-- The morphism `R[*] ⟶ R[ℕ∪{∞}]` picking out the limit point `∞ ∈ ℕ∪{∞}`. -/
@[expose] def nullSeqPointInfty (R : Type 1) [Ring R] :
    (profiniteFree R).obj (Profinite.of PUnit.{1}) ⟶
      (profiniteFree R).obj natUnionInftyProfinite :=
  (profiniteFree R).map (CompHausLike.ofHom _ ⟨fun _ ↦ (∞ : OnePoint ℕ), continuous_const⟩)

lemma nullSeqPointInfty_def (R : Type 1) [Ring R] :
    nullSeqPointInfty R =
      (profiniteFree R).map
        (CompHausLike.ofHom _ ⟨fun _ ↦ (∞ : OnePoint ℕ), continuous_const⟩) := rfl

/-- Every morphism `g : R[ℕ∪{∞}] ⟶ A` into a solid condensed `R`-module `A` extends uniquely
across `R[ℕ∪{∞}] ⟶ R[ℕ∪{∞}]^\solid`. -/
theorem nullSeqMap_extends_uniquely_to_solid {R : Type 1} [Ring R]
    (A : CondensedMod.{0} R) [CondensedMod.IsSolid R A]
    (g : (profiniteFree R).obj natUnionInftyProfinite ⟶ A) :
    ∃! f : (profiniteSolid R).obj natUnionInftyProfinite ⟶ A,
      nullSeqSolidification R ≫ f = g :=
  (isSolid_iff_existsUnique A).mp inferInstance natUnionInftyProfinite g

/-- Every section `x ∈ A(ℕ∪{∞})` of a solid condensed `R`-module `A` corresponds to a unique
morphism `R[ℕ∪{∞}]^\solid ⟶ A` whose restriction to `R[ℕ∪{∞}]` realizes `x`. -/
theorem nullSeqSection_extends_uniquely_to_solid {R : Type 1} [Ring R]
    (A : CondensedMod.{0} R) [CondensedMod.IsSolid R A]
    (x : A.obj.obj ⟨profiniteToCompHaus.obj natUnionInftyProfinite⟩) :
    ∃! f : (profiniteSolid R).obj natUnionInftyProfinite ⟶ A,
      solidSectionEquiv A natUnionInftyProfinite f = x :=
  ⟨(solidSectionEquiv A natUnionInftyProfinite).symm x,
   (solidSectionEquiv A natUnionInftyProfinite).apply_symm_apply x,
   fun _ hf ↦ (solidSectionEquiv A natUnionInftyProfinite).injective
     (hf.trans ((solidSectionEquiv A natUnionInftyProfinite).apply_symm_apply x).symm)⟩

/-- If a morphism `g : R[ℕ∪{∞}] ⟶ A` into a solid module vanishes on the limit point `∞`, then
its unique solid extension `solidLift A natUnionInftyProfinite g : R[ℕ∪{∞}]^\solid ⟶ A` also
vanishes on the composite `R[*] ⟶ R[ℕ∪{∞}] ⟶ R[ℕ∪{∞}]^\solid`. -/
lemma nullSeqSolidExtend_comp_infty {R : Type 1} [Ring R]
    (A : CondensedMod.{0} R) [CondensedMod.IsSolid R A]
    (g : (profiniteFree R).obj natUnionInftyProfinite ⟶ A)
    (hg : nullSeqPointInfty R ≫ g = 0) :
    (nullSeqPointInfty R ≫ nullSeqSolidification R) ≫
      solidLift A natUnionInftyProfinite g = 0 := by
  rw [Category.assoc]
  change nullSeqPointInfty R ≫
    ((profiniteSolidification R).app natUnionInftyProfinite ≫
      solidLift A natUnionInftyProfinite g) = 0
  rw [solidification_comp_solidLift, hg]

/-- The solidified free module `R[ℕ∪{∞}]^\solid` on the null-sequence space is itself solid. -/
theorem isSolid_nullSeqSolid (R : Type 1) [Ring R] :
    CondensedMod.IsSolid R ((profiniteSolid R).obj natUnionInftyProfinite) :=
  isSolid_profiniteSolid R natUnionInftyProfinite

end NullSeqExtensions

end

end Condensed.SolidStability
