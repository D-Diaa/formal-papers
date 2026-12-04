/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.RepresentationType.Brenner
public import TauCeti.RepresentationTheory.Quiver.OneLoop.FiniteRepType

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.CategoryTheory.PathCategory.MorphismProperty
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteRepType
import TauCeti.RepresentationTheory.Quiver.OneLoop.Classification

/-!
# Base Wildness, Base Tameness, and Finite-Field Sharpness

This module proves the concrete base cases and sharpness witnesses building on
`PaperLib.RepresentationTheory.RepresentationType.Brenner` under standard Lean axioms:

1. **Unconditional wildness of base quivers** (`TwoLoop`, `Kronecker (Fin 3)`):
   - `isWildQuiver_twoLoop`: `TwoLoop` is wild over **every** field `k`.
   - `isWildQuiver_threeKronecker`: `Kronecker (Fin 3)` is wild over **every** field `k`
     (via Ringel's functor).
2. **Base tameness and finite-field sharpness**:
   - `isAtMostTameQuiver_of_isFiniteRepType`: every quiver of finite representation type over `k`
     is at most tame over `k`.
   - `isTameQuiver_oneLoop`: over any algebraically closed field `k`, `OneLoop` (`Ã₀`) is tame
     (its finite-dimensional indecomposables of dimension `n` are exhausted by the cyclic
     Jordan-block family `X·Iₙ + Nₙ`).
   - `isAtMostTameQuiver_of_finite_field` and
     `isTameQuiver_and_isWildQuiver_threeKronecker_of_finite`: over any finite field `k`, every
     finite quiver is at most tame, so `Kronecker (Fin 3)` is simultaneously tame and wild over
     every finite field (showing algebraic closedness cannot be omitted from tame/wild exclusivity).
-/

@[expose] public section

namespace RepresentationType

open TauCeti CategoryTheory CategoryTheory.Limits
open scoped BigOperators ModuleCat Polynomial

universe u v w

/-- The `2`-loop quiver `TauCeti.Quiver.TwoLoop` is **wild** over every field `k` (via the
canonical equivalence `ModuleCat (FreeAlgebra k (Fin 2)) ≃ QuiverRep k TwoLoop`). -/
theorem isWildQuiver_twoLoop (k : Type u) [Field k] : IsWildQuiver k Quiver.TwoLoop := by
  let E := FreeAlgebra.twoLoopPathAlgebraAlgEquiv k
  let R : ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ ModuleCat.{u} (pathAlgebra k Quiver.TwoLoop) :=
    algRestrictFunctor E.symm.toAlgHom
  let F : ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ QuiverRep.{u, 0, 0, u} k Quiver.TwoLoop :=
    R ⋙ quiverRepFunctor k Quiver.TwoLoop
  have hR_add : R.Additive :=
    { map_add := fun {_ _ f g} ↦ ModuleCat.hom_ext (LinearMap.ext fun (m : AlgRestrictMod _ _) ↦ by
        change AlgRestrictMod.mk (f.hom m.val + g.hom m.val) =
          AlgRestrictMod.mk ((f + g).hom m.val)
        rfl) }
  have hR_faith : R.Faithful :=
    { map_injective := fun {_ _ f g} hfg ↦
        ModuleCat.hom_ext (LinearMap.ext fun m ↦
          congrArg (fun φ : R.obj _ ⟶ R.obj _ ↦ (φ.hom (⟨m⟩ : AlgRestrictMod _ _)).val) hfg) }
  have hR_full : R.Full :=
    ⟨fun {M N} φ ↦
      ⟨ModuleCat.ofHom
        { toFun := fun m ↦ (φ.hom (⟨m⟩ : AlgRestrictMod E.symm.toAlgHom.toRingHom M)).val
          map_add' := fun x y ↦
            congrArg AlgRestrictMod.val (φ.hom.map_add (⟨x⟩ : AlgRestrictMod _ _) ⟨y⟩)
          map_smul' := fun r m ↦ by
            have h := congrArg AlgRestrictMod.val
              (φ.hom.map_smul (E r) (⟨m⟩ : AlgRestrictMod E.symm.toAlgHom.toRingHom M))
            change (φ.hom (⟨E.symm (E r) • m⟩ : AlgRestrictMod _ _)).val =
              E.symm (E r) • (φ.hom (⟨m⟩ : AlgRestrictMod _ _)).val at h
            simpa using h },
        ModuleCat.hom_ext (LinearMap.ext fun (m : AlgRestrictMod _ _) ↦ rfl)⟩⟩
  have hQ_full : (quiverRepFunctor.{u, 0, 0, u} k Quiver.TwoLoop).Full :=
    (quiverRepFunctorFullyFaithful k Quiver.TwoLoop).full
  have hQ_faith : (quiverRepFunctor.{u, 0, 0, u} k Quiver.TwoLoop).Faithful :=
    (quiverRepFunctorFullyFaithful k Quiver.TwoLoop).faithful
  have hQ_add : (quiverRepFunctor.{u, 0, 0, u} k Quiver.TwoLoop).Additive := inferInstance
  have hF_full : F.Full := inferInstance
  have hF_faith : F.Faithful := inferInstance
  have hF_add : F.Additive := inferInstance
  have hF_ff : F.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful F
  have _ : F.PreservesZeroMorphisms := inferInstance
  refine ⟨F, ?_⟩
  refine
    { additive := hF_add
      exact := fun S hS ↦ ?_
      preserves_finDim := fun M hM ↦ ?_
      preserves_indecomposable := fun M _ hMind ↦
        F.indecomposable_obj_of_map_bijective hMind (hF_ff.map_bijective M _)
      reflects_iso := fun M N _ _ ⟨e⟩ ↦ ⟨hF_ff.preimageIso e⟩ }
  · have hexS : Function.Exact (R.map S.f).hom (R.map S.g).hom := by
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
      intro (y : AlgRestrictMod E.symm.toAlgHom.toRingHom S.X₂)
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := (hex y.val).mp (congrArg AlgRestrictMod.val hy)
        exact ⟨(⟨x⟩ : AlgRestrictMod E.symm.toAlgHom.toRingHom S.X₁), congrArg AlgRestrictMod.mk hx⟩
      · rintro ⟨x, rfl⟩
        exact AlgRestrictMod.ext ((hex (S.f.hom x.val)).mpr ⟨x.val, rfl⟩)
    have hinjS : Function.Injective (R.map S.f).hom :=
      fun (x : AlgRestrictMod E.symm.toAlgHom.toRingHom S.X₁)
          (y : AlgRestrictMod E.symm.toAlgHom.toRingHom S.X₁) hxy ↦
        congrArg AlgRestrictMod.mk (hS.moduleCat_injective_f (congrArg AlgRestrictMod.val hxy))
    have hsurjS : Function.Surjective (R.map S.g).hom :=
      fun (z : AlgRestrictMod E.symm.toAlgHom.toRingHom S.X₃) ↦ by
        obtain ⟨w, hw⟩ := hS.moduleCat_surjective_g z.val
        exact ⟨(⟨w⟩ : AlgRestrictMod E.symm.toAlgHom.toRingHom S.X₂), congrArg AlgRestrictMod.mk hw⟩
    have hSR : (S.map R).ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map R)).mpr hexS
        mono_f := (ModuleCat.mono_iff_injective (R.map S.f)).mpr hinjS
        epi_g := (ModuleCat.epi_iff_surjective (R.map S.g)).mpr hsurjS }
    rw [ShortComplex.map_comp]
    exact hSR.map_of_exact (quiverRepFunctor k Quiver.TwoLoop)
  · have hfdR : FiniteDimensional k (R.obj M) := by
      let _ : Module k (R.obj M) :=
        Module.compHom (R.obj M) (algebraMap k (pathAlgebra k Quiver.TwoLoop))
      refine Module.Finite.equiv (LinearEquiv.ofBijective
        ({ toFun := fun m ↦ (⟨m⟩ : AlgRestrictMod E.symm.toAlgHom.toRingHom M)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun c m ↦ by
             change (⟨c • m⟩ : AlgRestrictMod E.symm.toAlgHom.toRingHom M) =
               ⟨E.symm (algebraMap k (pathAlgebra k Quiver.TwoLoop) c) • m⟩
             have hc : E.symm (algebraMap k (pathAlgebra k Quiver.TwoLoop) c) =
                 algebraMap k (FreeAlgebra k (Fin 2)) c :=
               E.symm.commutes c
             rw [hc, algebraMap_smul] } :
          (M : Type u) →ₗ[k] R.obj M)
        ⟨fun _ _ h ↦ congrArg AlgRestrictMod.val h,
         fun (m : AlgRestrictMod E.symm.toAlgHom.toRingHom M) ↦ ⟨m.val, rfl⟩⟩)
    exact isFinDim_quiverRepFunctor_obj k Quiver.TwoLoop (R.obj M) hfdR

/-- The `3`-Kronecker quiver `TauCeti.Quiver.Kronecker (Fin 3)` is **wild** over every field `k`
(via Ringel's functor `TauCeti.Quiver.Kronecker.ringelFunctor k`). -/
theorem isWildQuiver_threeKronecker (k : Type u) [Field k] :
    IsWildQuiver k (Quiver.Kronecker (Fin 3)) := by
  let F := Quiver.Kronecker.ringelFunctor k
  have hF_ff := Quiver.Kronecker.ringelFunctorFullyFaithful k
  let _ := Quiver.Kronecker.ringelFunctor_additive k
  refine ⟨F, ?_⟩
  refine
    { additive := Quiver.Kronecker.ringelFunctor_additive k
      exact := fun S hS ↦ (Quiver.Kronecker.ringelFunctor_shortExact_iff S).mpr hS
      preserves_finDim := fun M hM ↦ isFinDim_iff.mpr fun v ↦ by
        cases v <;> exact hM
      preserves_indecomposable := fun M _ hMind ↦
        F.indecomposable_obj_of_map_bijective hMind (hF_ff.map_bijective M _)
      reflects_iso := fun M N _ _ ⟨e⟩ ↦ ⟨hF_ff.preimageIso e⟩ }

/-- Every quiver of finite representation type over `k` is at most tame over `k`. -/
theorem isAtMostTameQuiver_of_isFiniteRepType {k : Type u} {Q : Type v} [Field k]
    [_root_.Quiver.{w} Q] (h : IsFiniteRepType.{u, v, w, u} k Q) :
    IsAtMostTameQuiver.{u, v, w} k Q := by
  intro d
  refine ⟨0, Fin.elim0, ?_⟩
  rw [isFiniteRepType_iff] at h
  exact Set.toFinite _

/-- Over an algebraically closed field `k`, the one-loop quiver `TauCeti.Quiver.OneLoop` is
**tame** (its finite-dimensional indecomposables of dimension `n` are exhausted by the single
Jordan-block family `Jₙ(X) = X·Iₙ + Nₙ`). -/
theorem isTameQuiver_oneLoop (k : Type u) [Field k] [IsAlgClosed k] :
    IsTameQuiver.{u, 0, 0} k Quiver.OneLoop := by
  refine ⟨not_isFiniteRepType_oneLoop k, fun d ↦ ?_⟩
  let n := d Quiver.OneLoop.vertex
  by_cases hn : n = 0
  · refine ⟨0, Fin.elim0, ?_⟩
    refine Set.finite_empty.subset fun X hX ↦ ?_
    have hfd := ((fromSkeleton _).obj X).property.1
    have hind := ((fromSkeleton _).obj X).property.2
    have hdim0 : dimVector ((fromSkeleton _).obj X).obj = 0 := by
      funext v; cases v; exact (congrFun hX.1 Quiver.OneLoop.vertex).trans hn
    exact hind.1 (isZero_of_dimVector_eq_zero (fun v ↦ isFinDim_iff.mp hfd v) hdim0)
  · let F : OneParamRepFamily k Quiver.OneLoop d :=
      { arrowMap := fun {_ _} _ ↦
          { toFun := fun v p ↦
              Polynomial.X * v p +
                if h : (p : ℕ) + 1 < n then v ⟨(p : ℕ) + 1, h⟩ else 0
            map_add' := fun v w ↦ funext fun p ↦ by
              change Polynomial.X * (v p + w p) +
                (if h : (p : ℕ) + 1 < n then (v + w) ⟨(p : ℕ) + 1, h⟩ else 0) =
                (Polynomial.X * v p +
                  if h : (p : ℕ) + 1 < n then v ⟨(p : ℕ) + 1, h⟩ else 0) +
                (Polynomial.X * w p +
                  if h : (p : ℕ) + 1 < n then w ⟨(p : ℕ) + 1, h⟩ else 0)
              split_ifs <;> simp <;> ring
            map_smul' := fun c v ↦ funext fun p ↦ by
              change Polynomial.X * (c * v p) +
                (if h : (p : ℕ) + 1 < n then c * v ⟨(p : ℕ) + 1, h⟩ else 0) =
                c * (Polynomial.X * v p +
                  if h : (p : ℕ) + 1 < n then v ⟨(p : ℕ) + 1, h⟩ else 0)
              split_ifs <;> ring } }
    refine ⟨1, fun _ ↦ F, ?_⟩
    refine Set.finite_empty.subset fun X hX ↦ ?_
    exfalso
    have hfd : IsFinDim k Quiver.OneLoop ((fromSkeleton _).obj X).obj :=
      ((fromSkeleton _).obj X).property.1
    have hind : Indecomposable ((fromSkeleton _).obj X).obj :=
      ((fromSkeleton _).obj X).property.2
    obtain ⟨a, m, hmpos, hmdim, e, he⟩ :=
      QuiverRep.exists_oneLoop_equiv_jordanBlock (k := k)
        (M := ((fromSkeleton _).obj X).obj) hfd hind
    have hmn : m = n := by
      have hd := congrFun hX.1 Quiver.OneLoop.vertex
      exact hmdim.trans hd
    have hn_pos : 0 < n := hmn ▸ hmpos
    let e0 : (((fromSkeleton _).obj X).obj.obj Quiver.OneLoop.vertex : Type u) ≃ₗ[k]
        AdjoinRoot ((Polynomial.X - Polynomial.C a) ^ n) :=
      hmn ▸ e
    have he0 : ∀ x, e0 ((((fromSkeleton _).obj X).obj.map
          (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom x) =
        AdjoinRoot.root ((Polynomial.X - Polynomial.C a) ^ n) * e0 x := by
      subst hmn; exact he
    let q : k[X] := (Polynomial.X - Polynomial.C a) ^ n
    have hq_monic : q.Monic := (Polynomial.monic_X_sub_C a).pow n
    have hq_deg : q.natDegree = n := by simp [q]
    have hfinQ : FiniteDimensional k (AdjoinRoot q) := hq_monic.finite_adjoinRoot
    let basisJ : Fin n → AdjoinRoot q := fun i ↦
      AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) ^ (n - 1 - (i : ℕ)))
    have hbasis_li : LinearIndependent k basisJ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hpoly : AdjoinRoot.mk q (∑ i : Fin n, Polynomial.C (c i) *
          (Polynomial.X - Polynomial.C a) ^ (n - 1 - (i : ℕ))) = 0 := by
        simpa [basisJ, map_sum, map_mul, AdjoinRoot.mk_C, Algebra.smul_def] using hc
      let S : k[X] := ∑ i : Fin n, Polynomial.C (c i) *
        (Polynomial.X - Polynomial.C a) ^ (n - 1 - (i : ℕ))
      have hdegq : q.degree = (n : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_deg]
      have hdegS : S.degree < (n : WithBot ℕ) := by
        have hle : S.degree ≤
            Finset.univ.sup (fun i : Fin n ↦
              (Polynomial.C (c i) * (Polynomial.X - Polynomial.C a) ^ (n - 1 - (i : ℕ))).degree) :=
          Polynomial.degree_sum_le _ _
        refine hle.trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ ?_
        have hd1 : (Polynomial.C (c i) *
            (Polynomial.X - Polynomial.C a) ^ (n - 1 - (i : ℕ))).degree ≤
            ((n - 1 - (i : ℕ) : ℕ) : WithBot ℕ) := by
          have h1 : (Polynomial.C (c i)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
          have hmon_i : ((Polynomial.X - Polynomial.C a) ^ (n - 1 - (i : ℕ))).Monic :=
            (Polynomial.monic_X_sub_C a).pow _
          have h2 : ((Polynomial.X - Polynomial.C a) ^ (n - 1 - (i : ℕ))).degree =
              ((n - 1 - (i : ℕ) : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hmon_i.ne_zero,
              Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          refine (Polynomial.degree_mul_le _ _).trans ?_
          rw [h2]
          have h3 : (Polynomial.C (c i)).degree + ((n - 1 - (i : ℕ) : ℕ) : WithBot ℕ) ≤
              0 + ((n - 1 - (i : ℕ) : ℕ) : WithBot ℕ) :=
            add_le_add_left h1 _
          have h0 : (0 : WithBot ℕ) + ((n - 1 - (i : ℕ) : ℕ) : WithBot ℕ) =
              ((n - 1 - (i : ℕ) : ℕ) : WithBot ℕ) :=
            zero_add (((n - 1 - (i : ℕ) : ℕ) : WithBot ℕ))
          exact le_trans h3 (le_of_eq h0)
        have hlt_n : n - 1 - (i : ℕ) < n := by
          have hi := i.isLt
          omega
        exact lt_of_le_of_lt hd1 (WithBot.coe_lt_coe.mpr hlt_n)
      have hS0 : S = 0 := by
        rw [AdjoinRoot.mk_eq_zero] at hpoly
        have hlt : S.degree < q.degree := hdegq ▸ hdegS
        exact Polynomial.eq_zero_of_dvd_of_degree_lt hpoly hlt
      have hS_shift : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (n - 1 - (i : ℕ))) = 0 := by
        have hcomp : S.comp (Polynomial.X + Polynomial.C a) = 0 := by
          rw [hS0, Polynomial.zero_comp]
        have hcomp_eq : S.comp (Polynomial.X + Polynomial.C a) =
            ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (n - 1 - (i : ℕ)) := by
          simp only [S, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        exact hcomp_eq ▸ hcomp
      intro i
      have hcoeff := congrArg (fun p : k[X] ↦ p.coeff (n - 1 - (i : ℕ))) hS_shift
      have hsum_coeff : ∀ (t : Finset (Fin n)) (f' : Fin n → k[X]),
          (∑ j ∈ t, f' j).coeff (n - 1 - (i : ℕ)) =
            ∑ j ∈ t, (f' j).coeff (n - 1 - (i : ℕ)) := fun t f' ↦ by
        induction t using Finset.induction with
        | empty => simp
        | @insert j s hjs ih =>
          rw [Finset.sum_insert hjs, Finset.sum_insert hjs, Polynomial.coeff_add, ih]
      rw [hsum_coeff Finset.univ _, Polynomial.coeff_zero] at hcoeff
      have hterm : ∀ j : Fin n, (Polynomial.C (c j) * Polynomial.X ^ (n - 1 - (j : ℕ))).coeff
          (n - 1 - (i : ℕ)) = if j = i then c i else 0 := by
        intro j
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        · have hne : n - 1 - (i : ℕ) ≠ n - 1 - (j : ℕ) := fun heq ↦
            hji (Fin.ext (by omega))
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hji h).elim)]
      simp_rw [hterm] at hcoeff
      simpa using hcoeff
    have hbasis_sp : Submodule.span k (Set.range basisJ) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hbasis_li, Fintype.card_fin,
        (AdjoinRoot.powerBasis (hq_monic.ne_zero)).finrank, AdjoinRoot.powerBasis_dim, hq_deg]
    let bJ : Module.Basis (Fin n) k (AdjoinRoot q) := Module.Basis.mk hbasis_li hbasis_sp.ge
    let eJ : (Fin n → k) ≃ₗ[k] AdjoinRoot q :=
      (Finsupp.linearEquivFunOnFinite k k (Fin n)).symm.trans bJ.repr.symm
    have heJ_basis : ∀ p : Fin n, eJ (Pi.single p 1) = basisJ p := fun p ↦ by
      simp only [eJ, LinearEquiv.trans_apply]
      have h1 : (Finsupp.linearEquivFunOnFinite k k (Fin n)).symm (Pi.single p 1) =
          Finsupp.single p (1 : k) := by
        ext q'
        simp [Finsupp.linearEquivFunOnFinite_symm_single]
      rw [h1, bJ.repr_symm_single, Module.Basis.mk_apply, one_smul]
    have haction : ∀ v : Fin n → k,
        eJ (((F.specialize a).map (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom v) =
          AdjoinRoot.root q * eJ v := by
      have hsingle : ∀ s : Fin n,
          eJ (((F.specialize a).map (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom
            (Pi.single s (1 : k))) = AdjoinRoot.root q * eJ (Pi.single s (1 : k)) := by
        intro s
        have hF_eval : ∀ r : Fin n,
            (((F.specialize a).map (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom
              (Pi.single s (1 : k))) r =
              a * (if r = s then (1 : k) else 0) +
                (if h : (r : ℕ) + 1 < n then
                  (if ⟨(r : ℕ) + 1, h⟩ = s then (1 : k) else 0) else 0) := by
          intro r
          change (F.evalArrow a Quiver.OneLoop.loop).hom (Pi.single s (1 : k)) r = _
          rw [OneParamRepFamily.evalArrow_apply, Finset.sum_eq_single s]
          · simp only [F, Pi.single_apply, LinearMap.coe_mk, AddHom.coe_mk,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
            split_ifs with hrs hrs2 hr1 hnext hnext2
            all_goals simp_all [Fin.ext_iff]
          · intro t _ hts
            simp [hts]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        have hvec : (((F.specialize a).map (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom
              (Pi.single s (1 : k))) =
            (a • (Pi.single s (1 : k) : Fin n → k) +
              if hs : 0 < (s : ℕ) then
                (Pi.single (⟨(s : ℕ) - 1, by omega⟩ : Fin n) (1 : k) : Fin n → k)
              else 0) := by
          funext r
          rw [hF_eval r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          congr 1
          by_cases hs0 : 0 < (s : ℕ)
          · have hif : (if hs : 0 < (s : ℕ) then
                (Pi.single (⟨(s : ℕ) - 1, by omega⟩ : Fin n) (1 : k) : Fin n → k) else 0) =
                Pi.single (⟨(s : ℕ) - 1, by omega⟩ : Fin n) (1 : k) :=
              dite_eq_left_iff.mpr (fun h ↦ (h hs0).elim)
            rw [hif, Pi.single_apply]
            by_cases hr1 : (r : ℕ) + 1 < n
            · rw [dite_eq_left hr1]
              have heq : (⟨(r : ℕ) + 1, hr1⟩ : Fin n) = s ↔ r = ⟨(s : ℕ) - 1, by omega⟩ := by
                simp only [Fin.ext_iff]
                omega
              simp_rw [heq]
            · rw [dite_eq_right hr1]
              have hne : r ≠ ⟨(s : ℕ) - 1, by omega⟩ := by
                intro h; apply hr1; have hv := congrArg Fin.val h; simp at hv; omega
              rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
          · have hif : (if hs : 0 < (s : ℕ) then
                (Pi.single (⟨(s : ℕ) - 1, by omega⟩ : Fin n) (1 : k) : Fin n → k) else 0) = 0 :=
              dite_eq_right_iff.mpr (fun h ↦ (hs0 h).elim)
            rw [hif, Pi.zero_apply]
            split_ifs with hr1 hnext
            · exfalso; have hv := congrArg Fin.val hnext; simp at hv; omega
            · rfl
            · rfl
        rw [hvec, map_add, map_smul, heJ_basis s]
        by_cases hs : 0 < (s : ℕ)
        · have hite : (if hs' : 0 < (s : ℕ) then
              (Pi.single (⟨(s : ℕ) - 1, by omega⟩ : Fin n) (1 : k) : Fin n → k) else 0) =
              Pi.single (⟨(s : ℕ) - 1, by omega⟩ : Fin n) (1 : k) :=
            dite_eq_left_iff.mpr (fun h ↦ (h hs).elim)
          rw [hite, heJ_basis ⟨(s : ℕ) - 1, by omega⟩]
          have heq1 : (n - 1 - ((⟨(s : ℕ) - 1, by omega⟩ : Fin n) : ℕ)) =
              (n - 1 - (s : ℕ)) + 1 := by simp; omega
          simp only [basisJ, heq1, pow_succ', ← AdjoinRoot.mk_X]
          have hsub : AdjoinRoot.root q - AdjoinRoot.mk q (Polynomial.C a) =
              AdjoinRoot.mk q (Polynomial.X - Polynomial.C a) := by
            rw [map_sub, AdjoinRoot.mk_X]
          have hcalc : AdjoinRoot.root q *
                AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) ^ (n - 1 - (s : ℕ))) =
              AdjoinRoot.mk q (Polynomial.C a) *
                AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) ^ (n - 1 - (s : ℕ))) +
              AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) *
                (Polynomial.X - Polynomial.C a) ^ (n - 1 - (s : ℕ))) := by
            rw [map_mul, ← hsub]
            ring
          simpa [AdjoinRoot.mk_C, Algebra.smul_def] using hcalc.symm
        · have hs0 : (s : ℕ) = 0 := by omega
          have hite : (if hs' : 0 < (s : ℕ) then
              (Pi.single (⟨(s : ℕ) - 1, by omega⟩ : Fin n) (1 : k) : Fin n → k) else 0) = 0 :=
            dite_eq_right_iff.mpr (fun h ↦ (hs h).elim)
          rw [hite, map_zero, add_zero]
          simp only [basisJ, hs0, Nat.sub_zero]
          have hkill : AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) *
              (Polynomial.X - Polynomial.C a) ^ (n - 1)) = 0 := by
            have hp : (Polynomial.X - Polynomial.C a) *
                (Polynomial.X - Polynomial.C a) ^ (n - 1) = q := by
              rw [← pow_succ', Nat.sub_add_cancel hn_pos]
            rw [hp, AdjoinRoot.mk_self]
          have hsub : AdjoinRoot.root q - AdjoinRoot.mk q (Polynomial.C a) =
              AdjoinRoot.mk q (Polynomial.X - Polynomial.C a) := by
            rw [map_sub, AdjoinRoot.mk_X]
          calc a • AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) ^ (n - 1))
              = AdjoinRoot.mk q (Polynomial.C a) *
                  AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) ^ (n - 1)) +
                AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) *
                  (Polynomial.X - Polynomial.C a) ^ (n - 1)) := by
                  rw [hkill, add_zero, AdjoinRoot.mk_C, Algebra.smul_def]; rfl
            _ = AdjoinRoot.root q *
                  AdjoinRoot.mk q ((Polynomial.X - Polynomial.C a) ^ (n - 1)) := by
                  rw [map_mul, ← hsub]; ring
      intro v
      have hv : v = ∑ s : Fin n, v s • (Pi.single s (1 : k) : Fin n → k) := by
        funext r; simp [Finset.sum_apply, Pi.single_apply]
      let f : (Fin n → k) →ₗ[k] AdjoinRoot q :=
        eJ.toLinearMap.comp ((F.specialize a).map (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom
      have hf : ∀ u, f u = eJ (((F.specialize a).map
          (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom u) := fun _ ↦ rfl
      have hlhs : eJ (((F.specialize a).map (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom v) =
          ∑ s : Fin n, v s • eJ (((F.specialize a).map
            (Quiver.Hom.toPath Quiver.OneLoop.loop)).hom (Pi.single s (1 : k))) := by
        rw [← hf v]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ (map_smul f (v s) _).trans (congrArg (v s • ·) (hf _))
      have hrhs : AdjoinRoot.root q * eJ v =
          ∑ s : Fin n, v s • (AdjoinRoot.root q * eJ (Pi.single s (1 : k))) := by
        have h1 : eJ v = ∑ s : Fin n, v s • eJ (Pi.single s (1 : k)) := by
          conv_lhs => rw [hv]
          rw [map_sum]
          exact Finset.sum_congr rfl fun s _ ↦ map_smul eJ (v s) _
        rw [h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ mul_smul_comm _ _ _
      rw [hlhs, hrhs]
      exact Finset.sum_congr rfl fun s _ ↦ congrArg (v s • ·) (hsingle s)
    let compEquiv : (((fromSkeleton _).obj X).obj.obj
        (Quiver.OneLoop.vertex : Paths Quiver.OneLoop) : Type u) ≃ₗ[k]
        ((F.specialize a).obj (Quiver.OneLoop.vertex : Paths Quiver.OneLoop) : Type u) :=
      e0.trans eJ.symm
    let iso : ((fromSkeleton _).obj X).obj ≅ F.specialize a :=
      Paths.liftNatIso
        (fun v ↦ match v with | Quiver.OneLoop.vertex => compEquiv.toModuleIso)
        (fun {u v} loop' ↦ by
          cases u; cases v
          obtain rfl := Subsingleton.elim loop' Quiver.OneLoop.loop
          refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
          change compEquiv ((((fromSkeleton _).obj X).obj.map
            Quiver.OneLoop.loop.toPath).hom z) =
            ((F.specialize a).map Quiver.OneLoop.loop.toPath).hom (compEquiv z)
          apply eJ.injective
          have hL : (compEquiv ((((fromSkeleton _).obj X).obj.map
              Quiver.OneLoop.loop.toPath).hom z) : Fin n → k) =
              eJ.symm (e0 ((((fromSkeleton _).obj X).obj.map
                Quiver.OneLoop.loop.toPath).hom z)) := rfl
          have hR : (compEquiv z : Fin n → k) = eJ.symm (e0 z) := rfl
          rw [hL, hR, eJ.apply_symm_apply, he0 z, haction (eJ.symm (e0 z)), eJ.apply_symm_apply])
    exact hX.2 ⟨0, a, ⟨iso⟩⟩

/-- **Sharpness of algebraic closedness in tame/wild exclusivity**: over any finite field `k`,
every finite quiver `Q` is at most tame (`IsAtMostTameQuiver k Q`), because for each dimension
vector `d` there are only finitely many isomorphism classes of representations of dimension `d`.
In particular, `Kronecker (Fin 3)` is both `IsTameQuiver` and `IsWildQuiver` over every finite
field `k`. -/
theorem isAtMostTameQuiver_of_finite_field {k : Type u} {Q : Type v} [Field k] [Finite k]
    [_root_.Quiver.{w} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] :
    IsAtMostTameQuiver.{u, v, w} k Q := by
  classical
  have hfK : Fintype k := Fintype.ofFinite k
  have hfQ : Fintype Q := Fintype.ofFinite Q
  intro d
  refine ⟨0, Fin.elim0, ?_⟩
  let Carrier := (i : Q) → (j : Q) → (i ⟶ j) →
    ((Fin (d i) → k) →ₗ[k] (Fin (d j) → k))
  have hfinHom : ∀ (i j : Q), Finite ((Fin (d i) → k) →ₗ[k] (Fin (d j) → k)) := fun i j ↦
    Finite.of_injective (fun f : (Fin (d i) → k) →ₗ[k] (Fin (d j) → k) ↦ (f : _ → _))
      DFunLike.coe_injective
  have hfinC : Finite Carrier := inferInstance
  let toRep : Carrier → QuiverRep.{u, v, w, u} k Q := fun c ↦
    Paths.lift
      { obj := fun i ↦ ModuleCat.of k (Fin (d i) → k)
        map := fun {i j} e ↦ ModuleCat.ofHom (c i j e) }
  let S := {X : Skeleton (ObjectProperty.FullSubcategory
      (fun M : QuiverRep.{u, v, w, u} k Q ↦ IsFinDim k Q M ∧ Indecomposable M)) |
    dimVector ((fromSkeleton _).obj X).obj = d ∧
      ¬ ∃ (s : Fin 0) (c : k),
        Nonempty (((fromSkeleton _).obj X).obj ≅
          OneParamRepFamily.specialize (d := d) (Fin.elim0 s) c)}
  have hsub : ∀ X ∈ S, ∃ c : Carrier,
      Nonempty (((fromSkeleton _).obj X).obj ≅ toRep c) := by
    intro X hX
    let M := ((fromSkeleton _).obj X).obj
    have hdim : ∀ i : Q, Module.finrank k (M.obj ((Paths.of Q).obj i)) = d i := fun i ↦ by
      simpa [dimVector_apply] using congrFun hX.1 i
    have hex_eq : ∀ i : Q, Nonempty (M.obj ((Paths.of Q).obj i) ≃ₗ[k] (Fin (d i) → k)) :=
      fun i ↦ by
        have hfin : FiniteDimensional k (M.obj ((Paths.of Q).obj i)) :=
          isFinDim_iff.mp ((fromSkeleton _).obj X).property.1 ((Paths.of Q).obj i)
        let b := Module.finBasis k (M.obj ((Paths.of Q).obj i))
        exact ⟨b.equivFun.trans (LinearEquiv.piCongrLeft' k (fun _ ↦ k) (finCongr (hdim i)))⟩
    let e : ∀ i : Q, (M.obj ((Paths.of Q).obj i) : Type u) ≃ₗ[k] (Fin (d i) → k) :=
      fun i ↦ Classical.choice (hex_eq i)
    let c : Carrier := fun i j arr ↦
      (e j).toLinearMap.comp (((M.map arr.toPath).hom).comp (e i).symm.toLinearMap)
    refine ⟨c, ⟨Paths.liftNatIso (fun i ↦ (e i).toModuleIso) (fun {i j} arr ↦ ?_)⟩⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : M.obj ((Paths.of Q).obj i)) ↦ ?_)
    have hback : (e i).symm ((e i) x) = x := (e i).symm_apply_apply x
    exact congrArg (fun y ↦ (e j) ((M.map arr.toPath).hom y)) hback.symm
  let chooseWitness : S → Carrier := fun X ↦ (hsub X.1 X.2).choose
  have hinj : Function.Injective chooseWitness := by
    intro X₁ X₂ heq
    have hiso₁ : Nonempty (((fromSkeleton _).obj X₁.1).obj ≅ toRep (chooseWitness X₁)) :=
      (hsub X₁.1 X₁.2).choose_spec
    have hiso₂ : Nonempty (((fromSkeleton _).obj X₂.1).obj ≅ toRep (chooseWitness X₂)) :=
      (hsub X₂.1 X₂.2).choose_spec
    rw [heq] at hiso₁
    obtain ⟨i₁⟩ := hiso₁
    obtain ⟨i₂⟩ := hiso₂
    have hiso : Nonempty (((fromSkeleton _).obj X₁.1).obj ≅ ((fromSkeleton _).obj X₂.1).obj) :=
      ⟨i₁ ≪≫ i₂.symm⟩
    have hsk : X₁.1 = X₂.1 := by
      have h12 := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
        (fun M : QuiverRep.{u, v, w, u} k Q ↦ IsFinDim k Q M ∧ Indecomposable M)
        ((fromSkeleton _).obj X₁.1).property ((fromSkeleton _).obj X₂.1).property).mpr hiso
      rwa [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at h12
    exact Subtype.ext hsk
  have hfinS : Finite S := Finite.of_injective chooseWitness hinj
  exact Set.toFinite S

/-- Over any finite field `k`, `TauCeti.Quiver.Kronecker (Fin 3)` is **both** tame and wild. -/
theorem isTameQuiver_and_isWildQuiver_threeKronecker_of_finite (k : Type u) [Field k] [Finite k] :
    IsTameQuiver.{u, 0, 0} k (Quiver.Kronecker (Fin 3)) ∧
      IsWildQuiver.{u, 0, 0} k (Quiver.Kronecker (Fin 3)) :=
  ⟨⟨(isWildQuiver_threeKronecker k).not_isFiniteRepType, isAtMostTameQuiver_of_finite_field⟩,
    isWildQuiver_threeKronecker k⟩

end RepresentationType
