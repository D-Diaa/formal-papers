/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteBaseChange

import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Generic Constant-Field Tower and Transcendence Avoidance on Double Function Fields

Over an algebraically closed base field `Ω` and a one-variable algebraic function field `F / Ω`
of genus `g`, this module builds on `RoquetteBaseChange` to construct:

1. The `n`-step generic constant-field tower `genericStage hF n`, yielding `g` algebraically
   independent generic points `genericPlace hF g j` and the generic nonspecial divisor
   `genericDivisor hF g` of degree `g` and Riemann–Roch dimension `1`.
2. **Transcendence avoidance (`not_linearlyEquiv_constBaseDivisor_of_card_lt`)**: no divisor
   defined over an algebraically closed intermediate field of transcendence degree `< g` over `Ω`
   can be linearly equivalent to `genericDivisor hF g`.

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann, 1948.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators Cardinal IntermediateField TensorProduct

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

/-! ### 3. The `n`-Step Generic Constant-Field Tower and Transcendence Avoidance -/

/-- A stage `K` in the iterated generic constant-field tower over `Ω`. -/
structure GenericStage (Ω : Type u) [Field Ω] where
  /-- Algebraically closed constant field at this tower stage. -/
  K : Type u
  [fieldK : Field K]
  [algClosedK : IsAlgClosed K]
  [algΩK : Algebra Ω K]

attribute [instance] GenericStage.fieldK GenericStage.algClosedK GenericStage.algΩK

section GenericTower

variable {Ω F K : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field F] [Algebra Ω F] [Field K] [IsAlgClosed K] [Algebra Ω K]

/-- The `n`-th stage of the iterated generic constant-field tower for `F / Ω`. -/
noncomputable def genericStage (hF : IsFunctionField Ω F) : ℕ → GenericStage Ω
  | 0 => ⟨Ω⟩
  | n + 1 =>
    let S := genericStage hF n
    have _ : IsDomain (S.K ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := S.K) hF
    let Kn1 := AlgebraicClosure (DoubleField Ω S.K F)
    let _ : Algebra Ω Kn1 :=
      ((algebraMap (DoubleField Ω S.K F) Kn1).comp (algebraMap Ω (DoubleField Ω S.K F))).toAlgebra
    ⟨Kn1⟩

/-- Transition embedding `(genericStage hF n).K →ₐ[Ω] (genericStage hF (n + 1)).K`. -/
noncomputable def stageEmbed (hF : IsFunctionField Ω F) (n : ℕ) :
    (genericStage hF n).K →ₐ[Ω] (genericStage hF (n + 1)).K := by
  let S := genericStage hF n
  have _ : IsDomain (S.K ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := S.K) hF
  let Kn1 := AlgebraicClosure (DoubleField Ω S.K F)
  exact
    { (algebraMap (DoubleField Ω S.K F) Kn1).comp (algebraMap S.K (DoubleField Ω S.K F)) with
      commutes' := fun c ↦ by
        change algebraMap (DoubleField Ω S.K F) Kn1 (algebraMap S.K _ (algebraMap Ω S.K c)) =
          algebraMap (DoubleField Ω S.K F) Kn1 (algebraMap Ω _ c)
        rw [← IsScalarTower.algebraMap_apply Ω S.K (DoubleField Ω S.K F)] }

/-- Generic point embedding `F →ₐ[Ω] (genericStage hF (n + 1)).K`. -/
noncomputable def stageGenHom (hF : IsFunctionField Ω F) (n : ℕ) :
    F →ₐ[Ω] (genericStage hF (n + 1)).K := by
  let S := genericStage hF n
  have _ : IsDomain (S.K ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := S.K) hF
  let Kn1 := AlgebraicClosure (DoubleField Ω S.K F)
  exact
    { (algebraMap (DoubleField Ω S.K F) Kn1).comp (includeRightDF Ω S.K F).toRingHom with
      commutes' := fun c ↦ by
        change algebraMap (DoubleField Ω S.K F) Kn1 (includeRightDF Ω S.K F (algebraMap Ω F c)) =
          algebraMap (DoubleField Ω S.K F) Kn1 (algebraMap Ω _ c)
        exact congrArg (algebraMap (DoubleField Ω S.K F) Kn1)
          ((includeRightDF Ω S.K F).commutes c) }

/-- Composed transition embedding `(genericStage hF m).K →ₐ[Ω] (genericStage hF n).K` for
`m ≤ n`. -/
noncomputable def stageEmbedLe (hF : IsFunctionField Ω F) :
    ∀ {m n : ℕ}, m ≤ n → (genericStage hF m).K →ₐ[Ω] (genericStage hF n).K
  | _, 0, h => (Nat.eq_zero_of_le_zero h) ▸ AlgHom.id Ω _
  | m, n + 1, h =>
    if heq : m = n + 1 then heq ▸ AlgHom.id Ω _
    else (stageEmbed hF n).comp (stageEmbedLe hF (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

@[simp]
theorem stageEmbedLe_refl (hF : IsFunctionField Ω F) (n : ℕ) :
    stageEmbedLe hF (le_refl n) = AlgHom.id Ω (genericStage hF n).K := by
  cases n with
  | zero => rfl
  | succ n => simp [stageEmbedLe]

theorem stageEmbedLe_succ_right (hF : IsFunctionField Ω F) {m n : ℕ} (h : m ≤ n) :
    stageEmbedLe hF (Nat.le_succ_of_le h) = (stageEmbed hF n).comp (stageEmbedLe hF h) := by
  have hne : m ≠ n + 1 := by omega
  simp [stageEmbedLe, hne]

/-- The `j`-th generic point `genericPlace hF n j` at stage `n` (`j < n`). -/
noncomputable def genericPlace (hF : IsFunctionField Ω F) (n : ℕ)
    [IsDomain ((genericStage hF n).K ⊗[Ω] F)] (j : Fin n) :
    Place (genericStage hF n).K (DoubleField Ω (genericStage hF n).K F) :=
  pointPlace hF ((stageEmbedLe hF (Nat.succ_le_of_lt j.2)).comp (stageGenHom hF j.1))

/-- The `j`-th generic coordinate `x_j ∈ (genericStage hF n).K` for `t ∈ F`. -/
noncomputable def genericCoord (hF : IsFunctionField Ω F) (n : ℕ) (t : F) (j : Fin n) :
    (genericStage hF n).K :=
  stageEmbedLe hF (Nat.succ_le_of_lt j.2) (stageGenHom hF j.1 t)

/-- The generic divisor `B_n = ∑_{j < n} genericPlace hF n j` at stage `n`. -/
noncomputable def genericDivisor (hF : IsFunctionField Ω F) (n : ℕ)
    [IsDomain ((genericStage hF n).K ⊗[Ω] F)] :
    Divisor (genericStage hF n).K (DoubleField Ω (genericStage hF n).K F) :=
  ∑ j : Fin n, WeilDivisor.ofPoint (genericPlace hF n j)

theorem weilDivisor_coeff_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → WeilDivisor α)
    (x : α) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]

theorem coeff_genericDivisor_constPlace (hF : IsFunctionField Ω F) (n : ℕ)
    [IsDomain ((genericStage hF n).K ⊗[Ω] F)] (Q : Place Ω F) :
    (genericDivisor hF n).coeff (constPlace (genericStage hF n).K hF Q) = 0 := by
  rw [genericDivisor, weilDivisor_coeff_finset_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact WeilDivisor.coeff_ofPoint_of_ne fun heq ↦
    pointPlace_not_mem_range_constPlace hF _ ⟨Q, heq⟩

theorem genericDivisor_nonneg (hF : IsFunctionField Ω F) (n : ℕ)
    [IsDomain ((genericStage hF n).K ⊗[Ω] F)] : 0 ≤ genericDivisor hF n :=
  Finset.sum_nonneg fun j _ ↦ WeilDivisor.ofPoint_nonneg (genericPlace hF n j)

theorem degree_genericDivisor (hF : IsFunctionField Ω F) (n : ℕ)
    [IsDomain ((genericStage hF n).K ⊗[Ω] F)] :
    Divisor.degree (genericDivisor hF n) = n := by
  rw [genericDivisor, map_sum]
  have h1 : ∀ j : Fin n, Divisor.degree (WeilDivisor.ofPoint (genericPlace hF n j)) = 1 := fun j ↦
    by
      rw [Divisor.degree_ofPoint,
        place_degree_eq_one (isFunctionField_doubleField (K := (genericStage hF n).K) hF)]
      rfl
  simp [h1]

theorem genericPlace_not_mem_range_constPlace (hF : IsFunctionField Ω F) (n : ℕ)
    [IsDomain ((genericStage hF n).K ⊗[Ω] F)] (j : Fin n) :
    genericPlace hF n j ∉ Set.range (constPlace (genericStage hF n).K hF) :=
  pointPlace_not_mem_range_constPlace hF _

theorem includeRightDF_mem_integers_genericPlace (hF : IsFunctionField Ω F) (n : ℕ)
    [IsDomain ((genericStage hF n).K ⊗[Ω] F)] (j : Fin n) (x : F) :
    includeRightDF Ω (genericStage hF n).K F x ∈ (genericPlace hF n j).integers := by
  rw [genericPlace]
  exact includeRightDF_mem_integers_pointPlace hF _ x

theorem evalAtPlace_genericPlace_includeRight (hF : IsFunctionField Ω F) (n : ℕ)
    [IsDomain ((genericStage hF n).K ⊗[Ω] F)] (j : Fin n) (x : F) :
    evalAtPlace (isFunctionField_doubleField (K := (genericStage hF n).K) hF)
      (genericPlace hF n j)
      ⟨includeRightDF Ω (genericStage hF n).K F x,
        includeRightDF_mem_integers_genericPlace hF n j x⟩ = genericCoord hF n x j := by
  unfold genericPlace genericCoord
  exact evalAtPlace_pointPlace_includeRight hF _ x

theorem transcendental_stageGenHom (hF : IsFunctionField Ω F) {t : F} (ht : Transcendental Ω t)
    (n : ℕ) :
    let _ := (stageEmbed hF n).toRingHom.toAlgebra
    Transcendental (genericStage hF n).K (stageGenHom hF n t) := by
  let S := genericStage hF n
  have _ : IsDomain (S.K ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := S.K) hF
  let _ := (stageEmbed hF n).toRingHom.toAlgebra
  rw [transcendental_iff]
  intro p hp
  apply transcendental_iff.mp (transcendental_includeRightDF (K := S.K) ht) p
  apply (algebraMap (DoubleField Ω S.K F) (AlgebraicClosure (DoubleField Ω S.K F))).injective
  rw [map_zero]
  have h1 : algebraMap (DoubleField Ω S.K F) (AlgebraicClosure (DoubleField Ω S.K F))
      (Polynomial.aeval (includeRightDF Ω S.K F t) p) =
      Polynomial.aeval (stageGenHom hF n t) p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  exact h1.trans hp

theorem algebraicIndependent_genericCoord (hF : IsFunctionField Ω F) {t : F}
    (ht : Transcendental Ω t) (n : ℕ) :
    AlgebraicIndependent Ω (genericCoord hF n t) := by
  induction n with
  | zero =>
    exact algebraicIndependent_empty_type_iff.mpr
      (algebraMap Ω (genericStage hF 0).K).injective
  | succ n ih =>
    let K_n := (genericStage hF n).K
    let K_n1 := (genericStage hF (n + 1)).K
    let _ : Algebra K_n K_n1 := (stageEmbed hF n).toRingHom.toAlgebra
    have _ : IsScalarTower Ω K_n K_n1 :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((stageEmbed hF n).commutes c).symm
    have htr : Transcendental K_n (stageGenHom hF n t) := transcendental_stageGenHom hF ht n
    have hsum : AlgebraicIndependent Ω
        (Sum.elim ![stageGenHom hF n t] (algebraMap K_n K_n1 ∘ genericCoord hF n t)) :=
      AlgebraicIndependent.sumElim_comp ih (algebraicIndependent_iff_transcendental.mpr htr)
    let e : Fin (n + 1) → Fin 1 ⊕ Fin n := Fin.lastCases (Sum.inl 0) Sum.inr
    have he_inj : Function.Injective e := by
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
        simp [e] at hij
      · refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
        · simp [e] at hij
        · simp only [e, Fin.lastCases_castSucc, Sum.inr.injEq] at hij
          exact congrArg Fin.castSucc hij
    have hcomp : Sum.elim ![stageGenHom hF n t] (algebraMap K_n K_n1 ∘ genericCoord hF n t) ∘ e =
        genericCoord hF (n + 1) t := by
      funext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [e, genericCoord, stageEmbedLe_refl]
      · simp only [Function.comp_apply, e, Fin.lastCases_castSucc, Sum.elim_inr, genericCoord]
        change stageEmbed hF n (stageEmbedLe hF (Nat.succ_le_of_lt j'.2) (stageGenHom hF j'.1 t)) =
          stageEmbedLe hF (Nat.succ_le_of_lt j'.castSucc.2) (stageGenHom hF j'.1 t)
        rw [show Nat.succ_le_of_lt j'.castSucc.2 = Nat.le_succ_of_le (Nat.succ_le_of_lt j'.2)
          from rfl, stageEmbedLe_succ_right, AlgHom.comp_apply]
    rw [← hcomp]
    exact hsum.comp e he_inj

theorem dim_canonical_sub_genericDivisor (hF : IsFunctionField Ω F) {W : Divisor Ω F}
    (hW : W.IsRiemannRochDivisor (genus Ω F)) :
    ∀ (n : ℕ) [IsDomain ((genericStage hF n).K ⊗[Ω] F)], n ≤ genus Ω F →
      (constConorm (genericStage hF n).K hF W - genericDivisor hF n).dim = genus Ω F - n
  | 0, _, _ => by
    have h0 : genericDivisor hF 0 = 0 := by simp [genericDivisor]
    rw [h0, sub_zero, Nat.sub_zero, dim_constConorm,
      hW.dim_eq hF isIntegrallyClosedIn_of_isAlgClosed]
  | n + 1, _, hn => by
    let K_n := (genericStage hF n).K
    let K_n1 := (genericStage hF (n + 1)).K
    have _ : IsDomain (K_n ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := K_n) hF
    let _ : Algebra K_n K_n1 := (stageEmbed hF n).toRingHom.toAlgebra
    have _ : IsScalarTower Ω K_n K_n1 :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((stageEmbed hF n).commutes c).symm
    have _ : IsDomain (K_n1 ⊗[K_n] DoubleField Ω K_n F) :=
      isDomain_tensorProduct_of_isAlgClosed (K := K_n1) (isFunctionField_doubleField (K := K_n) hF)
    have hIH : (constConorm K_n hF W - genericDivisor hF n).dim = genus Ω F - n :=
      dim_canonical_sub_genericDivisor hF hW n (Nat.le_of_succ_le hn)
    let D_prev : Divisor K_n1 (DoubleField Ω K_n1 F) :=
      constBaseDivisor (K₁ := K_n) (K₂ := K_n1) hF (constConorm K_n hF W - genericDivisor hF n)
    let P_new : Place K_n1 (DoubleField Ω K_n1 F) := genericPlace hF (n + 1) (Fin.last n)
    have hD_split : constConorm K_n1 hF W - genericDivisor hF (n + 1) =
        D_prev - WeilDivisor.ofPoint P_new := by
      have hB : constBaseDivisor (K₁ := K_n) (K₂ := K_n1) hF (genericDivisor hF n) =
          ∑ j : Fin n, WeilDivisor.ofPoint (genericPlace hF (n + 1) j.castSucc) := by
        rw [genericDivisor, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [constBaseDivisor_ofPoint, genericPlace, constBasePlace_pointPlace, genericPlace]
        congr 2; ext x
        change stageEmbed hF n (stageEmbedLe hF (Nat.succ_le_of_lt j.2) (stageGenHom hF j.1 x)) =
          stageEmbedLe hF (Nat.succ_le_of_lt j.castSucc.2) (stageGenHom hF j.1 x)
        rw [show Nat.succ_le_of_lt j.castSucc.2 = Nat.le_succ_of_le (Nat.succ_le_of_lt j.2)
          from rfl, stageEmbedLe_succ_right, AlgHom.comp_apply]
      have hsum : genericDivisor hF (n + 1) =
          (∑ j : Fin n, WeilDivisor.ofPoint (genericPlace hF (n + 1) j.castSucc)) +
            WeilDivisor.ofPoint P_new := by
        rw [genericDivisor, Fin.sum_univ_castSucc]
      simp only [D_prev, map_sub, constBaseDivisor_constConorm, hB, hsum]; abel
    have hdim_prev : D_prev.dim = genus Ω F - n := by
      rw [dim_constBaseDivisor, hIH]
    have hle : D_prev - WeilDivisor.ofPoint P_new ≤ D_prev := by
      intro v
      change (D_prev - WeilDivisor.ofPoint P_new).coeff v ≤ D_prev.coeff v
      rw [WeilDivisor.coeff_sub]
      have := WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg P_new) v; omega
    have hstep_ge : (D_prev.dim : ℤ) ≤ (D_prev - WeilDivisor.ofPoint P_new).dim + 1 := by
      have h1 := Divisor.dim_le_dim_add_degree_sub
        (isFunctionField_doubleField (K := K_n1) hF) hle
      have hdeg : Divisor.degree D_prev - Divisor.degree (D_prev - WeilDivisor.ofPoint P_new) = 1 :=
        by
          rw [map_sub, Divisor.degree_ofPoint,
            place_degree_eq_one (isFunctionField_doubleField (K := K_n1) hF) P_new]
          ring
      omega
    have hP_not_base : P_new ∉ Set.range (constBasePlace (K₁ := K_n) (K₂ := K_n1) hF) := by
      rintro ⟨Q₁, hQ₁⟩
      obtain ⟨t, ht⟩ := hF.exists_transcendental
      have hmem_new : includeRightDF Ω K_n1 F t ∈ P_new.integers :=
        includeRightDF_mem_integers_genericPlace hF (n + 1) (Fin.last n) t
      obtain ⟨c₁, hc₁⟩ := evalAtPlace_constBasePlace_includeRight (K₁ := K_n) (K₂ := K_n1) hF Q₁
        hQ₁ t hmem_new
      have hgen_eq : stageGenHom hF n t = stageEmbed hF n c₁ := by
        have h1 := evalAtPlace_genericPlace_includeRight hF (n + 1) (Fin.last n) t
        simp only [genericCoord, Fin.val_last, stageEmbedLe_refl, AlgHom.id_apply] at h1
        exact h1.symm.trans hc₁.symm
      exact transcendental_stageGenHom hF ht n (by
        rw [hgen_eq]; exact isAlgebraic_algebraMap c₁)
    have hstep_lt : (D_prev - WeilDivisor.ofPoint P_new).dim < D_prev.dim := by
      have h1_le : 1 ≤ (constConorm K_n hF W - genericDivisor hF n).dim := by omega
      have hne_bot := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot
        (isFunctionField_doubleField (K := K_n) hF) _).mp h1_le
      obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
      let u' : DoubleField Ω K_n1 F :=
        constBaseMap (F := F) (IsScalarTower.toAlgHom Ω K_n K_n1) u
      have hu'_ne : u' ≠ 0 := (map_ne_zero _).mpr hu_ne
      have hE_nonneg : 0 ≤ Divisor.principal (isFunctionField_doubleField (K := K_n) hF)
          (Units.mk0 u hu_ne) + (constConorm K_n hF W - genericDivisor hF n) := fun v ↦ by
        change 0 ≤ (Divisor.principal _ _ + _).coeff v
        rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
        have h1 := mem_riemannRochSpace_iff.mp hu_mem v
        rw [v.valuation_eq_exp_neg_ord hu_ne, WithZero.exp_le_exp] at h1
        omega
      have hdiv_u' : Divisor.principal (isFunctionField_doubleField (K := K_n1) hF)
            (Units.mk0 u' hu'_ne) + D_prev =
          constBaseDivisor (K₁ := K_n) (K₂ := K_n1) hF
            (Divisor.principal (isFunctionField_doubleField (K := K_n) hF) (Units.mk0 u hu_ne) +
              (constConorm K_n hF W - genericDivisor hF n)) := by
        rw [map_add, constBaseDivisor_principal]
        congr 1; exact congrArg _ (Units.ext rfl)
      have hu'_mem : u' ∈ riemannRochSpace D_prev := by
        rw [mem_riemannRochSpace_iff]
        intro v
        rw [v.valuation_eq_exp_neg_ord hu'_ne, WithZero.exp_le_exp]
        have h2 : 0 ≤ (Divisor.principal (isFunctionField_doubleField (K := K_n1) hF)
            (Units.mk0 u' hu'_ne) + D_prev).coeff v := by
          rw [hdiv_u']
          exact constBaseDivisor_nonneg (K₁ := K_n) (K₂ := K_n1) hF hE_nonneg v
        rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0] at h2
        omega
      have hu'_not : u' ∉ riemannRochSpace (D_prev - WeilDivisor.ofPoint P_new) := by
        intro hmem
        have h1 := mem_riemannRochSpace_iff.mp hmem P_new
        rw [P_new.valuation_eq_exp_neg_ord hu'_ne, WithZero.exp_le_exp, WeilDivisor.coeff_sub,
          WeilDivisor.coeff_ofPoint_self] at h1
        have hcoeff0 : (Divisor.principal (isFunctionField_doubleField (K := K_n1) hF)
            (Units.mk0 u' hu'_ne) + D_prev).coeff P_new = 0 := by
          rw [hdiv_u']
          exact coeff_constBaseDivisor_of_not_mem_range hF _ hP_not_base
        rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0] at hcoeff0
        omega
      have hlt_sub : riemannRochSpace (D_prev - WeilDivisor.ofPoint P_new) <
          riemannRochSpace D_prev :=
        lt_of_le_of_ne (riemannRochSpace_mono hle) fun heq ↦ hu'_not (heq ▸ hu'_mem)
      have _ : FiniteDimensional K_n1 (riemannRochSpace D_prev) :=
        finiteDimensional_riemannRochSpace (isFunctionField_doubleField (K := K_n1) hF) D_prev
      rw [Divisor.dim_def, Divisor.dim_def]
      exact Submodule.finrank_lt_finrank_of_lt hlt_sub
    rw [hD_split]; omega

/-- The generic divisor `genericDivisor hF (genus Ω F)` is nonspecial: `ℓ(B_gen) = 1`. -/
theorem dim_genericDivisor_eq_one (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)] :
    (genericDivisor hF (genus Ω F)).dim = 1 := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF isIntegrallyClosedIn_of_isAlgClosed
  have hWg := isRiemannRochDivisor_constConorm (K := (genericStage hF (genus Ω F)).K) hF hW
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hWg (genericDivisor hF (genus Ω F))
  have hvan := dim_canonical_sub_genericDivisor hF hW (genus Ω F) (le_refl _)
  rw [Nat.sub_self] at hvan
  rw [degree_genericDivisor, hvan] at hRR
  omega

/-- The relative algebraic closure of `Ω(S)` inside an algebraically closed field `K / Ω`. -/
noncomputable def algClosureSubfield (S : Finset K) : IntermediateField Ω K :=
  (algebraicClosure (IntermediateField.adjoin Ω (S : Set K)) K).restrictScalars Ω

instance isAlgClosed_algClosureSubfield (S : Finset K) :
    IsAlgClosed (algClosureSubfield (Ω := Ω) S) :=
  (algebraicClosure.isAlgClosure (IntermediateField.adjoin Ω (S : Set K)) K).isAlgClosed

omit [IsAlgClosed Ω] [IsAlgClosed K] in
theorem mem_algClosureSubfield {S : Finset K} {x : K} (hx : x ∈ S) :
    x ∈ algClosureSubfield (Ω := Ω) S :=
  (algebraicClosure (IntermediateField.adjoin Ω (S : Set K)) K).algebraMap_mem
    ⟨x, IntermediateField.subset_adjoin Ω (S : Set K) hx⟩

omit [IsAlgClosed Ω] [IsAlgClosed K] in
theorem trdeg_algClosureSubfield_le (S : Finset K) :
    Algebra.trdeg Ω (algClosureSubfield (Ω := Ω) S) ≤ (S.card : Cardinal) := by
  let L₀ : IntermediateField Ω K := IntermediateField.adjoin Ω (S : Set K)
  let K_S : IntermediateField Ω K := algClosureSubfield (Ω := Ω) S
  let s' : Set K_S := {x : K_S | (x : K) ∈ (S : Set K)}
  let iS : Algebra.adjoin Ω s' →ₐ[Ω] Algebra.adjoin Ω (S : Set K) :=
    AlgHom.codRestrict
      ((IsScalarTower.toAlgHom Ω K_S K).comp (Subalgebra.val (Algebra.adjoin Ω s')))
      (Algebra.adjoin Ω (S : Set K)) fun ⟨x, hx⟩ ↦
        Algebra.adjoin_induction (fun y hy ↦ Algebra.subset_adjoin hy)
          (fun c ↦ (Algebra.adjoin Ω (S : Set K)).algebraMap_mem c)
          (fun _ _ _ _ ha hb ↦ add_mem ha hb)
          (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hx
  have hiS_bij : Function.Bijective iS := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hval : ((a : K_S) : K) = ((b : K_S) : K) :=
        congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) hab
      exact Subtype.ext (Subtype.ext hval)
    · refine Algebra.adjoin_induction
        (fun z hz ↦ ⟨⟨⟨z, mem_algClosureSubfield hz⟩, Algebra.subset_adjoin hz⟩, rfl⟩)
        (fun c ↦ ⟨algebraMap Ω _ c, Subtype.ext (by simp [iS])⟩)
        (fun z₁ z₂ hz₁ hz₂ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, Subtype.ext (by
          have ha' : ((a : K_S) : K) = z₁ :=
            congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) ha
          have hb' : ((b : K_S) : K) = z₂ :=
            congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) hb
          change ((a : K_S) : K) + ((b : K_S) : K) = z₁ + z₂
          rw [ha', hb'])⟩)
        (fun z₁ z₂ hz₁ hz₂ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, Subtype.ext (by
          have ha' : ((a : K_S) : K) = z₁ :=
            congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) ha
          have hb' : ((b : K_S) : K) = z₂ :=
            congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) hb
          change ((a : K_S) : K) * ((b : K_S) : K) = z₁ * z₂
          rw [ha', hb'])⟩) hy
  let eR : Algebra.adjoin Ω s' ≃ₐ[Ω] Algebra.adjoin Ω (S : Set K) :=
    AlgEquiv.ofBijective iS hiS_bij
  have halg_s' : Algebra.IsAlgebraic (Algebra.adjoin Ω s') K_S := by
    refine ⟨fun x ↦ ?_⟩
    have hx_L₀ : IsAlgebraic L₀ (x : K) := mem_algebraicClosure_iff.mp x.2
    have hx_R : IsAlgebraic (Algebra.adjoin Ω (S : Set K)) (x : K) :=
      (IntermediateField.isAlgebraic_adjoin_iff (F := Ω) (s := (S : Set K)) (S := K)).mp hx_L₀
    obtain ⟨p, hp0, hp⟩ := hx_R
    refine ⟨p.map eR.symm.toRingHom, ?_, ?_⟩
    · intro h0
      exact hp0 (Polynomial.map_injective _ eR.symm.injective
        (h0.trans (Polynomial.map_zero _).symm))
    · apply Subtype.val_injective
      change K_S.val.toRingHom (Polynomial.aeval x (p.map eR.symm.toRingHom)) = 0
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
      have hcomp : K_S.val.toRingHom.comp
          ((algebraMap (Algebra.adjoin Ω s') K_S).comp eR.symm.toRingHom) =
          algebraMap (Algebra.adjoin Ω (S : Set K)) K := RingHom.ext fun a ↦
        congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) (eR.apply_symm_apply a)
      rw [hcomp]
      exact hp
  have h1 : Algebra.trdeg Ω K_S ≤ #s' := Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω s'
  have h2 : #s' ≤ #(S : Set K) :=
    Cardinal.mk_le_of_injective (f := fun x : s' ↦ (⟨(x.1 : K), x.2⟩ : (S : Set K)))
      fun a b h ↦ by
        have h' : ((a : K_S) : K) = ((b : K_S) : K) :=
          congrArg (fun y : (S : Set K) ↦ (y : K)) h
        exact Subtype.ext (Subtype.ext h')
  exact (h1.trans h2).trans (by simp)

theorem not_linearlyEquiv_constBaseDivisor_of_trdeg_lt (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    {K₁ : Type u} [Field K₁] [IsAlgClosed K₁] [Algebra Ω K₁]
    [Algebra K₁ (genericStage hF (genus Ω F)).K]
    [IsScalarTower Ω K₁ (genericStage hF (genus Ω F)).K]
    (htr : Algebra.trdeg Ω K₁ < (genus Ω F : Cardinal.{u}))
    [IsDomain (K₁ ⊗[Ω] F)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[K₁] DoubleField Ω K₁ F)]
    (D₀ : Divisor K₁ (DoubleField Ω K₁ F))
    (z : (DoubleField Ω (genericStage hF (genus Ω F)).K F)ˣ) :
    genericDivisor hF (genus Ω F) ≠
      Divisor.principal (isFunctionField_doubleField hF) z +
        constBaseDivisor (K₁ := K₁) (K₂ := (genericStage hF (genus Ω F)).K) hF D₀ := by
  intro heq
  let K₂ := (genericStage hF (genus Ω F)).K
  let hEK := isFunctionField_doubleField (K := K₂) hF
  let hEK₁ := isFunctionField_doubleField (K := K₁) hF
  let B := genericDivisor hF (genus Ω F)
  have hdimB : B.dim = 1 := dim_genericDivisor_eq_one hF
  have hlin : (Place.orderSystem hEK).LinearlyEquivalent
      (constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF D₀) B :=
    (Divisor.linearlyEquivalent_iff hEK).mpr ⟨z⁻¹, by
      rw [Divisor.principal_inv]
      change -Divisor.principal hEK z = constBaseDivisor hF D₀ - genericDivisor hF (genus Ω F)
      rw [heq]; abel⟩
  have hdimD₀ : D₀.dim = 1 := by
    rw [← dim_constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF D₀,
      Divisor.dim_eq_of_linearlyEquivalent hEK hlin, hdimB]
  have hne_bot := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hEK₁ D₀).mp (by omega)
  obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  let E₀ : Divisor K₁ (DoubleField Ω K₁ F) := Divisor.principal hEK₁ (Units.mk0 u hu_ne) + D₀
  have hE₀_nonneg : 0 ≤ E₀ := fun v ↦ by
    change 0 ≤ (Divisor.principal hEK₁ (Units.mk0 u hu_ne) + D₀).coeff v
    rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
    have h1 := mem_riemannRochSpace_iff.mp hu_mem v
    rw [v.valuation_eq_exp_neg_ord hu_ne, WithZero.exp_le_exp] at h1
    omega
  let u' : (DoubleField Ω K₂ F)ˣ :=
    Units.map (constBaseMap (F := F)
      (IsScalarTower.toAlgHom Ω K₁ K₂)).toRingHom.toMonoidHom
      (Units.mk0 u hu_ne)
  have hE'_eq : constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF E₀ =
      B + Divisor.principal hEK (u' * z⁻¹) := by
    have hcp := constBaseDivisor_principal (K₁ := K₁) (K₂ := K₂) hF (Units.mk0 u hu_ne)
    rw [show E₀ = Divisor.principal hEK₁ (Units.mk0 u hu_ne) + D₀ from rfl, map_add, hcp,
      Divisor.principal_mul, Divisor.principal_inv]
    change Divisor.principal hEK u' + constBaseDivisor hF D₀ =
      genericDivisor hF (genus Ω F) + (Divisor.principal hEK u' + -Divisor.principal hEK z)
    rw [heq]; abel
  have hE'_nn : 0 ≤ constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF E₀ :=
    constBaseDivisor_nonneg (K₁ := K₁) (K₂ := K₂) hF hE₀_nonneg
  have hBE : constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF E₀ = B :=
    eq_of_nonneg_of_principal_add_of_dim_eq_one hEK (genericDivisor_nonneg hF (genus Ω F))
      hE'_nn hdimB hE'_eq
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  have hmem_K₁ : ∀ j : Fin (genus Ω F),
      ∃ c₁ : K₁, algebraMap K₁ K₂ c₁ = genericCoord hF (genus Ω F) t j := fun j ↦ by
    have hpos : 1 ≤ B.coeff (genericPlace hF (genus Ω F) j) := by
      have h1 : (WeilDivisor.ofPoint (genericPlace hF (genus Ω F) j)).coeff
            (genericPlace hF (genus Ω F) j) ≤ B.coeff (genericPlace hF (genus Ω F) j) := by
        change _ ≤ (∑ i, WeilDivisor.ofPoint (genericPlace hF (genus Ω F) i)).coeff _
        rw [weilDivisor_coeff_finset_sum]
        exact Finset.single_le_sum (f := fun i : Fin (genus Ω F) ↦
          (WeilDivisor.ofPoint (genericPlace hF (genus Ω F) i)).coeff
            (genericPlace hF (genus Ω F) j))
          (fun i _ ↦ WeilDivisor.ofPoint_nonneg _ _) (Finset.mem_univ j)
      rwa [WeilDivisor.coeff_ofPoint_self] at h1
    have hrange : genericPlace hF (genus Ω F) j ∈
        Set.range (constBasePlace (K₁ := K₁) (K₂ := K₂) hF) := by
      by_contra hnot
      have h0 : (constBaseDivisor (K₁ := K₁) (K₂ := K₂) hF E₀).coeff
          (genericPlace hF (genus Ω F) j) = 0 :=
        coeff_constBaseDivisor_of_not_mem_range hF E₀ hnot
      rw [hBE] at h0; omega
    rcases hrange with ⟨Q₁, hQ₁⟩
    have hmem_new : includeRightDF Ω K₂ F t ∈ (genericPlace hF (genus Ω F) j).integers :=
      includeRightDF_mem_integers_genericPlace hF (genus Ω F) j t
    obtain ⟨c₁, hc₁⟩ := evalAtPlace_constBasePlace_includeRight (K₁ := K₁) (K₂ := K₂) hF Q₁ hQ₁ t
      hmem_new
    rw [evalAtPlace_genericPlace_includeRight] at hc₁
    exact ⟨c₁, hc₁⟩
  choose fcoord hfcoord using hmem_K₁
  have hind : AlgebraicIndependent Ω fcoord := by
    have h1 := algebraicIndependent_genericCoord hF ht (genus Ω F)
    have hfun : (IsScalarTower.toAlgHom Ω K₁ K₂) ∘ fcoord = genericCoord hF (genus Ω F) t :=
      funext hfcoord
    exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom Ω K₁ K₂) (by rwa [hfun])
  have hle_tr : (genus Ω F : Cardinal.{u}) ≤ Algebra.trdeg Ω K₁ := by
    have h := hind.lift_cardinalMk_le_trdeg
    rwa [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
  exact not_lt_of_ge hle_tr htr

/-- **Transcendence avoidance**: the generic divisor `genericDivisor hF (genus Ω F)` is not
linearly equivalent to any divisor defined over `algClosureSubfield S` when `S.card < genus Ω F`.
-/
theorem not_linearlyEquiv_constBaseDivisor_of_card_lt (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    (S : Finset (genericStage hF (genus Ω F)).K) (hcard : S.card < genus Ω F)
    [IsDomain ((algClosureSubfield (Ω := Ω) S) ⊗[Ω] F)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[algClosureSubfield (Ω := Ω) S]
      DoubleField Ω (algClosureSubfield (Ω := Ω) S) F)]
    (D₀ : Divisor (algClosureSubfield (Ω := Ω) S)
      (DoubleField Ω (algClosureSubfield (Ω := Ω) S) F))
    (z : (DoubleField Ω (genericStage hF (genus Ω F)).K F)ˣ) :
    genericDivisor hF (genus Ω F) ≠
      Divisor.principal (isFunctionField_doubleField hF) z +
        constBaseDivisor (K₁ := algClosureSubfield (Ω := Ω) S)
          (K₂ := (genericStage hF (genus Ω F)).K) hF D₀ :=
  not_linearlyEquiv_constBaseDivisor_of_trdeg_lt hF (K₁ := algClosureSubfield (Ω := Ω) S)
    ((trdeg_algClosureSubfield_le (Ω := Ω) S).trans_lt (Nat.cast_lt.mpr hcard)) D₀ z

end GenericTower


section BaseChangeTrace

variable {Ω M F K : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field M] [Algebra Ω M] [Field F] [Algebra Ω F]
  [Field K] [IsAlgClosed K] [Algebra Ω K]

/-! ### 1. Constant-Field Base Change of `algFinrank` and Graph Rosati Trace -/

omit [IsAlgClosed Ω] [IsAlgClosed K] in
/-- For any algebraically closed `K / Ω` and any `f : F →ₐ[Ω] M`, the induced double-field
embedding `doubleMapRight (M := K) f` has the same degree as `f`. -/
theorem algFinrank_doubleMapRight_field (hF : IsFunctionField Ω F) (hM : IsFunctionField Ω M)
    [IsDomain (K ⊗[Ω] F)] [IsDomain (K ⊗[Ω] M)] (f : F →ₐ[Ω] M) :
    algFinrank (doubleMapRight (M := K) f) = algFinrank f := by
  classical
  let _ := f.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hM f
  let α := doubleMapRight (M := K) f
  let _ := α.toRingHom.toAlgebra
  have _ : IsScalarTower K (DoubleField Ω K F) (DoubleField Ω K M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := K) hF)
    (isFunctionField_doubleField (K := K) hM) α
  let b := Module.finBasis F M
  let v : Fin (Module.finrank F M) → DoubleField Ω K M := fun i ↦ includeRightDF Ω K M (b i)
  have hv_li : LinearIndependent (DoubleField Ω K F) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i₀
    -- Clear denominators in `DoubleField Ω K F = FractionRing (K ⊗[Ω] F)`.
    have hex : ∀ i : Fin (Module.finrank F M),
        ∃ (num : K ⊗[Ω] F) (den : nonZeroDivisors (K ⊗[Ω] F)),
          g i = algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) num /
            algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) den.1 := fun i ↦ by
      obtain ⟨num, den, hden_mem, hden⟩ := IsFractionRing.div_surjective (A := K ⊗[Ω] F) (g i)
      exact ⟨num, ⟨den, hden_mem⟩, hden.symm⟩
    choose num den hden using hex
    let D : nonZeroDivisors (K ⊗[Ω] F) := ∏ i : Fin (Module.finrank F M), den i
    have hD_ne : algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) D.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (K ⊗[Ω] F) (DoubleField Ω K F))).mpr
        (nonZeroDivisors.ne_zero D.2)
    let r : Fin (Module.finrank F M) → K ⊗[Ω] F :=
      fun i ↦ num i * ∏ j ∈ Finset.univ.erase i, (den j).1
    have hr_eq : ∀ i, algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) (r i) =
        algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) D.1 * g i := fun i ↦ by
      have hden_ne : algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) (den i).1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (K ⊗[Ω] F) (DoubleField Ω K F))).mpr
          (nonZeroDivisors.ne_zero (den i).2)
      have hprod : D.1 = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 := by
        rw [show D = ∏ j : Fin (Module.finrank F M), den j from rfl,
          show (∏ j : Fin (Module.finrank F M), den j).1 =
            ∏ j : Fin (Module.finrank F M), (den j).1 from
              map_prod (nonZeroDivisors (K ⊗[Ω] F)).subtype _ _]
        exact (Finset.mul_prod_erase Finset.univ (fun j ↦ (den j).1) (Finset.mem_univ i)).symm
      rw [hden i, hprod, map_mul, map_mul]
      field_simp [hden_ne]
    have hsum_ten : ∑ i : Fin (Module.finrank F M),
        Algebra.TensorProduct.map (AlgHom.id Ω K) f (r i) * ((1 : K) ⊗ₜ[Ω] b i) = 0 := by
      apply IsFractionRing.injective (K ⊗[Ω] M) (DoubleField Ω K M)
      rw [map_zero, map_sum]
      have hterm : ∀ i, algebraMap (K ⊗[Ω] M) (DoubleField Ω K M)
            (Algebra.TensorProduct.map (AlgHom.id Ω K) f (r i) * ((1 : K) ⊗ₜ[Ω] b i)) =
          α (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) D.1) * (g i • v i) := fun i ↦ by
        rw [map_mul, show algebraMap (K ⊗[Ω] M) (DoubleField Ω K M) ((1 : K) ⊗ₜ[Ω] b i) = v i
          from by rw [algebraMap_tmul_eq, map_one, one_mul]]
        have hαr : algebraMap (K ⊗[Ω] M) (DoubleField Ω K M)
            (Algebra.TensorProduct.map (AlgHom.id Ω K) f (r i)) =
            α (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) (r i)) := by
          induction r i using TensorProduct.inductionOn with
          | tmul k x =>
            change algebraMap (K ⊗[Ω] M) _ (k ⊗ₜ[Ω] f x) = _
            rw [doubleMapRight_algebraMap_tmul]
          | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        rw [hαr, hr_eq i, map_mul, Algebra.smul_def, mul_assoc]
        rfl
      simp_rw [hterm, ← Finset.mul_sum, hg, mul_zero]
    let eK := Module.Basis.ofVectorSpace Ω K
    have hr0 : ∀ i, r i = 0 := by
      let L : ∀ (_idx : _), (K ⊗[Ω] M) →ₗ[Ω] M := fun idx ↦
        TensorProduct.lift
          { toFun := fun k ↦
              { toFun := fun m ↦ (eK.repr k idx) • m
                map_add' := fun m₁ m₂ ↦ smul_add _ _ _
                map_smul' := fun c m ↦ by simp only [RingHom.id_apply]; rw [smul_comm] }
            map_add' := fun k₁ k₂ ↦ LinearMap.ext fun m ↦ by
              simp only [map_add, Finsupp.add_apply, add_smul, LinearMap.coe_mk, AddHom.coe_mk,
                LinearMap.add_apply]
            map_smul' := fun c k ↦ LinearMap.ext fun m ↦ by
              change (eK.repr (c • k) idx) • m = c • ((eK.repr k idx) • m)
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }
      let LF : ∀ (_idx : _), (K ⊗[Ω] F) →ₗ[Ω] F := fun idx ↦
        TensorProduct.lift
          { toFun := fun k ↦
              { toFun := fun x ↦ (eK.repr k idx) • x
                map_add' := fun x₁ x₂ ↦ smul_add _ _ _
                map_smul' := fun c x ↦ by simp only [RingHom.id_apply]; rw [smul_comm] }
            map_add' := fun k₁ k₂ ↦ LinearMap.ext fun x ↦ by
              simp only [map_add, Finsupp.add_apply, add_smul, LinearMap.coe_mk, AddHom.coe_mk,
                LinearMap.add_apply]
            map_smul' := fun c k ↦ LinearMap.ext fun x ↦ by
              change (eK.repr (c • k) idx) • x = c • ((eK.repr k idx) • x)
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }
      have hL_eq : ∀ idx (t : K ⊗[Ω] F) (m : M),
          L idx (Algebra.TensorProduct.map (AlgHom.id Ω K) f t * ((1 : K) ⊗ₜ[Ω] m)) =
            f (LF idx t) * m := fun idx t m ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul k x =>
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          change eK.repr k idx • (f x * m) = f (eK.repr k idx • x) * m
          rw [map_smul, smul_mul_assoc]
        | add _ _ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
      have hLF0 : ∀ idx i, LF idx (r i) = 0 := fun idx ↦ by
        have h0 := congrArg (L idx) hsum_ten
        rw [map_zero, map_sum] at h0
        simp_rw [hL_eq idx] at h0
        exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ LF idx (r i))
          (by
            have h0' : ∑ i, LF idx (r i) • b i = 0 := by
              simpa only [Algebra.smul_def] using show ∑ i, algebraMap F M (LF idx (r i)) * b i = 0
                from h0
            exact h0')
      intro i
      -- Every `r i ∈ K ⊗[Ω] F` with all `LF idx (r i) = 0` is `0`.
      let eF := Module.Basis.ofVectorSpace Ω F
      obtain ⟨c, hc⟩ := exists_finsupp_tmul_basis (M := K) eF (r i)
      rw [hc, Finsupp.sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hcj : c j = 0 := by
        apply eK.repr.injective; ext idx
        rw [map_zero, Finsupp.zero_apply]
        have h0 := congrArg (fun x : F ↦ eF.repr x j) (hLF0 idx i)
        rw [map_zero, Finsupp.zero_apply, hc, Finsupp.sum, map_sum, map_sum,
          show (∑ x ∈ c.support, eF.repr (LF idx (c x ⊗ₜ[Ω] eF x))) j =
            ∑ x ∈ c.support, eF.repr (LF idx (c x ⊗ₜ[Ω] eF x)) j from
              map_sum (Finsupp.applyAddHom j) _ _] at h0
        have hterm : ∀ j' ∈ c.support,
            eF.repr (LF idx (c j' ⊗ₜ[Ω] eF j')) j =
              if j' = j then eK.repr (c j) idx else 0 := fun j' _ ↦ by
          change eF.repr (eK.repr (c j') idx • eF j') j = _
          rw [map_smul, Finsupp.smul_apply, eF.repr_self, Finsupp.single_apply, smul_eq_mul]
          split_ifs with h
          · subst h; rw [mul_one]
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
        by_cases hj : j ∈ c.support
        · rwa [ite_eq_left hj] at h0
        · rw [Finsupp.notMem_support_iff.mp hj, map_zero, Finsupp.zero_apply]
      rw [hcj, TensorProduct.zero_tmul]
    have hD_mul := hr_eq i₀
    rw [hr0 i₀, map_zero] at hD_mul
    exact (mul_eq_zero.mp hD_mul.symm).resolve_left hD_ne
  have hv_sp : Submodule.span (DoubleField Ω K F) (Set.range v) = ⊤ := by
    let V : Submodule (DoubleField Ω K F) (DoubleField Ω K M) :=
      Submodule.span (DoubleField Ω K F) (Set.range v)
    have h1_mem : (1 : DoubleField Ω K M) ∈ V := by
      have h1 : (1 : M) = ∑ i, b.repr 1 i • b i := (b.sum_repr 1).symm
      have h1' : (1 : DoubleField Ω K M) = ∑ i, includeRightDF Ω K F (b.repr 1 i) • v i := by
        conv_lhs => rw [← map_one (includeRightDF Ω K M), h1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        change includeRightDF Ω K M (f (b.repr 1 i)) * v i =
          α (includeRightDF Ω K F (b.repr 1 i)) * v i
        rw [doubleMapRight_includeRight]
      rw [h1']
      exact sum_mem fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
    let S : Subalgebra (DoubleField Ω K F) (DoubleField Ω K M) :=
      { carrier := (V : Set (DoubleField Ω K M))
        add_mem' := fun hx hy ↦ V.add_mem hx hy
        zero_mem' := V.zero_mem
        one_mem' := h1_mem
        algebraMap_mem' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact V.smul_mem c h1_mem
        mul_mem' := fun {x y} hx hy ↦ by
          refine Submodule.span_induction (fun a ha ↦ ?_) (by simp [V.zero_mem])
            (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact V.add_mem h₁ h₂)
            (fun c _ _ h₁ ↦ by rw [smul_mul_assoc]; exact V.smul_mem c h₁) hx
          rcases ha with ⟨i, rfl⟩
          refine Submodule.span_induction (fun a' ha' ↦ ?_) (by simp [V.zero_mem])
            (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact V.add_mem h₁ h₂)
            (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact V.smul_mem c h₁) hy
          rcases ha' with ⟨j, rfl⟩
          have hmul : b i * b j = ∑ l, b.repr (b i * b j) l • b l := (b.sum_repr _).symm
          have hmul' : v i * v j = ∑ l, includeRightDF Ω K F (b.repr (b i * b j) l) • v l := by
            change includeRightDF Ω K M (b i) * includeRightDF Ω K M (b j) = _
            conv_lhs => rw [← map_mul, hmul]
            rw [map_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Algebra.smul_def, map_mul, Algebra.smul_def]
            change includeRightDF Ω K M (f (b.repr (b i * b j) l)) * v l =
              α (includeRightDF Ω K F (b.repr (b i * b j) l)) * v l
            rw [doubleMapRight_includeRight]
          rw [hmul']
          exact sum_mem fun l _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨l, rfl⟩) }
    have _ : FiniteDimensional (DoubleField Ω K F) S :=
      FiniteDimensional.span_of_finite (DoubleField Ω K F) (Set.finite_range v)
    have hinv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx ↦ by
      by_cases hx0 : x = 0
      · subst hx0; simp [zero_mem]
      · let lmul : S →ₗ[DoubleField Ω K F] S :=
          { toFun := fun y ↦ ⟨x * y.1, S.mul_mem hx y.2⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add x y₁.1 y₂.1)
            map_smul' := fun c y ↦ Subtype.ext (mul_smul_comm c x y.1) }
        have hlmul_inj : Function.Injective lmul := fun y₁ y₂ h ↦ Subtype.ext <|
          mul_left_cancel₀ hx0 (congrArg Subtype.val h)
        obtain ⟨⟨y, hy⟩, hxy⟩ := LinearMap.injective_iff_surjective.mp hlmul_inj ⟨1, S.one_mem⟩
        have hy_eq : y = x⁻¹ := by
          have h1 : x * y = 1 := congrArg Subtype.val hxy
          rw [← one_mul y, ← inv_mul_cancel₀ hx0, mul_assoc, h1, mul_one]
        exact hy_eq ▸ hy
    have hten : ∀ r : K ⊗[Ω] M, algebraMap (K ⊗[Ω] M) (DoubleField Ω K M) r ∈ S := fun r ↦ by
      induction r using TensorProduct.inductionOn with
      | tmul k m =>
        rw [algebraMap_tmul_eq]
        have hm : m = ∑ i, b.repr m i • b i := (b.sum_repr m).symm
        have hm' : algebraMap K (DoubleField Ω K M) k * includeRightDF Ω K M m =
            ∑ i, (algebraMap K (DoubleField Ω K F) k * includeRightDF Ω K F (b.repr m i)) • v i :=
          by
            conv_lhs => rw [hm]
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Algebra.smul_def, map_mul, Algebra.smul_def, map_mul]
            change algebraMap K _ k * (includeRightDF Ω K M (f (b.repr m i)) * v i) =
              (α (algebraMap K _ k) * α (includeRightDF Ω K F (b.repr m i))) * v i
            rw [doubleMapRight_includeRight, α.commutes k, mul_assoc]
        rw [hm']
        exact sum_mem fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
      | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    rw [eq_top_iff]; intro z _
    obtain ⟨num, den, _, hdiv⟩ := IsFractionRing.div_surjective (A := K ⊗[Ω] M) z
    rw [← hdiv, div_eq_mul_inv]
    exact S.mul_mem (hten num) (hinv _ (hten den))
  let bDF : Module.Basis (Fin (Module.finrank F M)) (DoubleField Ω K F) (DoubleField Ω K M) :=
    Module.Basis.mk hv_li hv_sp.ge
  change Module.finrank (DoubleField Ω K F) (DoubleField Ω K M) = Module.finrank F M
  rw [Module.finrank_eq_card_basis bDF, Fintype.card_fin]

private theorem graphPlace_inj (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] {f h : F →ₐ[Ω] M} (heq : graphPlace hM hF h = graphPlace hM hF f) :
    h = f := by
  have h1 := (graphPlace_eq_iff hM hF h (graphPlace hM hF h)).mp rfl
  have h2 := (graphPlace_eq_iff hM hF f (graphPlace hM hF h)).mp heq
  exact AlgHom.ext fun x ↦ (PrimeCorrField.leftHom (graphPlace hM hF h)).injective <|
    (AlgHom.congr_fun h1 x).symm.trans (AlgHom.congr_fun h2 x)

omit [IsAlgClosed K] in
theorem placeRestrictAlgHom_doubleMapRight_constPlace (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] M)] [IsDomain (K ⊗[Ω] F)]
    (φ : F →ₐ[Ω] M) (P₀ : Place Ω M) :
    placeRestrictAlgHom (isFunctionField_doubleField (K := K) hF)
      (isFunctionField_doubleField (K := K) hM) (doubleMapRight (M := K) φ)
      (constPlace K hM P₀) = constPlace K hF (placeRestrictAlgHom hF hM φ P₀) := by
  let hMg := isFunctionField_doubleField (K := K) hM
  let hFg := isFunctionField_doubleField (K := K) hF
  let Q₀ := placeRestrictAlgHom hF hM φ P₀
  let Q := placeRestrictAlgHom hFg hMg (doubleMapRight (M := K) φ) (constPlace K hM P₀)
  let _ := (doubleMapRight (M := K) φ).toRingHom.toAlgebra
  have _ : IsScalarTower K (DoubleField Ω K F) (DoubleField Ω K M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := K) φ).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hFg hMg (doubleMapRight (M := K) φ)
  obtain ⟨z, _hz_ne, hz_ord⟩ := Q₀.exists_ne_zero_ord_eq (-1)
  have hnot : includeRightDF Ω K F z ∉ Q.integers := by
    intro hmem
    have hmemM : includeRightDF Ω K M (φ z) ∈ (constPlace K hM P₀).integers := by
      have h1 := (Place.mem_integers_restrict_iff (k := K) (F := DoubleField Ω K F)
        (constPlace K hM P₀) (includeRightDF Ω K F z)).mp hmem
      change doubleMapRight (M := K) φ (includeRightDF Ω K F z) ∈ _ at h1
      rwa [doubleMapRight_includeRight] at h1
    have hordM : 0 ≤ P₀.ord (φ z) := by
      have := (constPlace K hM P₀).mem_integers_iff_ord_nonneg.mp hmemM
      rwa [constPlace_ord_includeRight] at this
    have hφ_int : φ z ∈ P₀.integers := P₀.mem_integers_iff_ord_nonneg.mpr hordM
    have hz_int : z ∈ Q₀.integers := by
      let _ := φ.toRingHom.toAlgebra
      have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
      have _ := finiteDimensional_of_isFunctionField hF hM φ
      exact (Place.mem_integers_restrict_iff (k := Ω) (F := F) P₀ z).mpr hφ_int
    have := Q₀.mem_integers_iff_ord_nonneg.mp hz_int; omega
  obtain ⟨Q₁, hQ₁⟩ := exists_constPlace_eq_of_not_mem_integers hF hnot
  have hQ₁_eq : Q₁ = Q₀ := by
    refine Place.eq_of_integers_le fun x hx ↦ ?_
    have hxK : includeRightDF Ω K F x ∈ Q.integers := by
      rw [hQ₁]
      exact (constPlace K hF Q₁).mem_integers_iff_ord_nonneg.mpr <| by
        rw [constPlace_ord_includeRight]; exact Q₁.mem_integers_iff_ord_nonneg.mp hx
    have hmemM : includeRightDF Ω K M (φ x) ∈ (constPlace K hM P₀).integers := by
      have h1 := (Place.mem_integers_restrict_iff (k := K) (F := DoubleField Ω K F)
        (constPlace K hM P₀) (includeRightDF Ω K F x)).mp hxK
      change doubleMapRight (M := K) φ (includeRightDF Ω K F x) ∈ _ at h1
      rwa [doubleMapRight_includeRight] at h1
    have hφ_int : φ x ∈ P₀.integers := P₀.mem_integers_iff_ord_nonneg.mpr <| by
      have := (constPlace K hM P₀).mem_integers_iff_ord_nonneg.mp hmemM
      rwa [constPlace_ord_includeRight] at this
    let _ := φ.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hM φ
    exact (Place.mem_integers_restrict_iff (k := Ω) (F := F) P₀ x).mpr hφ_int
  exact hQ₁.trans (congrArg (constPlace K hF) hQ₁_eq)

/-- Local intersection multiplicity of `Γ_f` with `Γ_h` (`h ≠ f`) at `P : Place Ω M`. -/
theorem localGraphInter_ofPoint_graphPlace_eq_ord (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] {f h : F →ₐ[Ω] M} (hne : h ≠ f)
    (P : Place Ω M) :
    (placeRestrictAlgHom hF hM h P ≠ placeRestrictAlgHom hF hM f P →
      localGraphInter hM hF f P (WeilDivisor.ofPoint (graphPlace hM hF h).1) = 0) ∧
    (placeRestrictAlgHom hF hM h P = placeRestrictAlgHom hF hM f P → ∀ {u : F},
      (placeRestrictAlgHom hF hM f P).ord u = 1 →
      localGraphInter hM hF f P (WeilDivisor.ofPoint (graphPlace hM hF h).1) =
        P.ord (h u - f u)) := by
  classical
  let Γh := graphPlace hM hF h
  let hE := PrimeCorrField.isFunctionField Γh hM hF
  have hΓ_ne : Γh ≠ graphPlace hM hF f := fun heq ↦ hne (graphPlace_inj hM hF heq)
  let e : PrimeCorrField Γh ≃ₐ[Ω] M :=
    { (graphResidueEquiv hM hF h).toRingEquiv with
      commutes' := fun c ↦ (graphResidueEquiv hM hF h).commutes (algebraMap Ω M c) }
  have hL : PrimeCorrField.leftHom Γh = e.symm.toAlgHom := AlgHom.ext fun m ↦ e.injective (by
    change e (PrimeCorrField.leftHom Γh m) = e (e.symm m); rw [AlgEquiv.apply_symm_apply]
    exact (graphResidueEquiv hM hF h).commutes m)
  have hR : PrimeCorrField.rightHom Γh = e.symm.toAlgHom.comp h :=
    AlgHom.ext fun x ↦ e.injective (by
    change e (PrimeCorrField.rightHom Γh x) = e (e.symm (h x)); rw [AlgEquiv.apply_symm_apply]
    have hΓ := (graphPlace_eq_iff hM hF h Γh).mp rfl
    rw [AlgHom.congr_fun hΓ x, AlgHom.comp_apply]
    exact (graphResidueEquiv hM hF h).commutes (h x))
  let w₀ : Place Ω (PrimeCorrField Γh) := Place.mapEquiv e.symm P
  have hw₀_L : placeRestrictAlgHom hM hE (PrimeCorrField.leftHom Γh) w₀ = P := by
    let _ := (PrimeCorrField.leftHom Γh).toRingHom.toAlgebra
    have _ : IsScalarTower Ω M (PrimeCorrField Γh) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom Γh).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hM hE (PrimeCorrField.leftHom Γh)
    refine Place.eq_of_integers_le fun m hm ↦ ?_
    have h1 := (Place.mem_integers_restrict_iff (k := Ω) (F := M) w₀ m).mp hm
    change PrimeCorrField.leftHom Γh m ∈ (Place.mapEquiv e.symm P).integers at h1
    rw [hL, Place.mem_integers_iff, Place.mapEquiv_apply, Place.valuation_map, AlgEquiv.symm_symm,
      show e (e.symm.toAlgHom m) = m from e.apply_symm_apply m] at h1
    exact P.mem_integers_iff.mpr h1
  have hw₀_R : placeRestrictAlgHom hF hE (PrimeCorrField.rightHom Γh) w₀ =
      placeRestrictAlgHom hF hM h P := by
    rw [hR, placeRestrictAlgHom_comp hF hM hE h e.symm.toAlgHom w₀, ← hL, hw₀_L]
  have hw_uniq : ∀ w : Place Ω (PrimeCorrField Γh),
      placeRestrictAlgHom hM hE (PrimeCorrField.leftHom Γh) w = P → w = w₀ := fun w hw ↦ by
    let _ := (PrimeCorrField.leftHom Γh).toRingHom.toAlgebra
    have _ : IsScalarTower Ω M (PrimeCorrField Γh) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom Γh).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hM hE (PrimeCorrField.leftHom Γh)
    refine Place.eq_of_integers_le fun y hy ↦ ?_
    have h1 : PrimeCorrField.leftHom Γh (e y) = y := by
      rw [hL]; exact e.symm_apply_apply y
    have h2 : e y ∈ P.integers := by
      rw [← hw]
      exact (Place.mem_integers_restrict_iff (k := Ω) (F := M) w (e y)).mpr (h1.symm ▸ hy)
    rw [Place.mem_integers_iff]
    change (Place.mapEquiv e.symm P).valuation y ≤ 1
    rw [Place.mapEquiv_apply, Place.valuation_map, AlgEquiv.symm_symm]
    exact P.mem_integers_iff.mp h2
  have hlgi : localGraphInter hM hF f P (WeilDivisor.ofPoint Γh.1) =
      primePlaceInter hM hF f Γh w₀ := by
    rw [localGraphInter_ofPoint_nonConst]
    exact finsum_eq_single _ (⟨w₀, hw₀_L⟩ : {w : Place Ω (PrimeCorrField Γh) //
      placeRestrictAlgHom hM hE (PrimeCorrField.leftHom Γh) w = P}) fun w hwne ↦
        absurd (Subtype.ext (hw_uniq w.1 w.2)) hwne
  refine ⟨fun hQne ↦ ?_, fun hQ u hu ↦ ?_⟩
  · rw [hlgi]
    exact primePlaceInter_eq_zero_of_ne hM hF f Γh w₀ (by rw [hw₀_R, hw₀_L]; exact hQne)
  · rw [hlgi, primePlaceInter_eq_of_uniformizer hM hF f hΓ_ne w₀ (by rw [hw₀_R, hw₀_L]; exact hQ)
      (by rw [hw₀_L]; exact hu)]
    rw [hR, hL, AlgHom.comp_apply]
    change (Place.mapEquiv e.symm P).ord (e.symm (h u) - e.symm (f u)) = P.ord (h u - f u)
    rw [← map_sub, Place.mapEquiv_apply, Place.ord_map, AlgEquiv.symm_symm, e.apply_symm_apply]

/-- Base-change invariance of `graphInter` between two distinct graphs `Γ_f` and `Γ_h`. -/
theorem graphInter_ofPoint_graphPlace_baseChange (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (K ⊗[Ω] M)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω K M) ⊗[K] (DoubleField Ω K F))] {f h : F →ₐ[Ω] M} (hne : h ≠ f) :
    graphInter (isFunctionField_doubleField (K := K) hM) (isFunctionField_doubleField (K := K) hF)
      (doubleMapRight (M := K) f)
      (WeilDivisor.ofPoint (graphPlace (isFunctionField_doubleField (K := K) hM)
        (isFunctionField_doubleField (K := K) hF) (doubleMapRight (M := K) h)).1) =
      graphInter hM hF f (WeilDivisor.ofPoint (graphPlace hM hF h).1) := by
  classical
  let hMg := isFunctionField_doubleField (K := K) hM
  let hFg := isFunctionField_doubleField (K := K) hF
  let fg := doubleMapRight (M := K) f
  let hg := doubleMapRight (M := K) h
  have hne_g : hg ≠ fg := fun heq ↦ hne (AlgHom.ext fun x ↦ by
    have hx := AlgHom.congr_fun heq (includeRightDF Ω K F x)
    rw [doubleMapRight_includeRight, doubleMapRight_includeRight] at hx
    exact (includeRightDF Ω K M).injective hx)
  have hcoeff_g : (WeilDivisor.ofPoint (graphPlace hMg hFg hg).1).coeff (graphPlace hMg hFg fg).1 =
      0 :=
    WeilDivisor.coeff_ofPoint_of_ne fun heq ↦
      hne_g (graphPlace_inj hMg hFg (Subtype.ext heq.symm))
  have hcoeff : (WeilDivisor.ofPoint (graphPlace hM hF h).1).coeff (graphPlace hM hF f).1 = 0 :=
    WeilDivisor.coeff_ofPoint_of_ne fun heq ↦
      hne (graphPlace_inj hM hF (Subtype.ext heq.symm))
  rw [graphInter_eq_finsum_of_coeff_eq_zero hMg hFg fg hcoeff_g,
    graphInter_eq_finsum_of_coeff_eq_zero hM hF f hcoeff]
  have hsupp_range : ∀ P : Place K (DoubleField Ω K M),
      localGraphInter hMg hFg fg P (WeilDivisor.ofPoint (graphPlace hMg hFg hg).1) ≠ 0 →
        P ∈ Set.range (constPlace K hM) := by
    intro P hP
    have hQ : placeRestrictAlgHom hFg hMg hg P = placeRestrictAlgHom hFg hMg fg P := by
      by_contra hQne
      exact hP ((localGraphInter_ofPoint_graphPlace_eq_ord hMg hFg hne_g P).1 hQne)
    obtain ⟨x, hx⟩ : ∃ x : F, h x ≠ f x := by
      by_contra hall; push Not at hall; exact hne (AlgHom.ext hall)
    have hne_sub : h x - f x ≠ 0 := sub_ne_zero.mpr hx
    by_cases hx_int : includeRightDF Ω K F x ∈ (placeRestrictAlgHom hFg hMg fg P).integers
    · obtain ⟨u, hu⟩ := Place.exists_isUniformizer (placeRestrictAlgHom hFg hMg fg P)
      have hu1 : (placeRestrictAlgHom hFg hMg fg P).ord u = 1 :=
        (placeRestrictAlgHom hFg hMg fg P).isUniformizer_iff_ord_eq_one.mp hu
      have hle := ord_sub_uniformizer_le_and_eq hFg hMg hg fg P hQ rfl hne_g hu1
      have hval := hle.2.2 (includeRightDF Ω K F x) hx_int
      have hlt1 : P.valuation (includeRightDF Ω K M (h x - f x)) < 1 := by
        rw [map_sub, ← doubleMapRight_includeRight (M := K) h x,
          ← doubleMapRight_includeRight (M := K) f x]
        exact hval.trans_lt ((P.valuation_lt_one_iff_ord_pos hle.1).mpr hle.2.1)
      have hnot : includeRightDF Ω K M (h x - f x)⁻¹ ∉ P.integers := by
        rw [Place.mem_integers_iff, map_inv₀, map_inv₀, inv_le_one_iff₀]; push Not
        refine ⟨zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr hne_sub)), hlt1⟩
      obtain ⟨P₀, hP₀⟩ := exists_constPlace_eq_of_not_mem_integers hM hnot
      exact ⟨P₀, hP₀.symm⟩
    · have hnot : includeRightDF Ω K M (f x) ∉ P.integers := by
        intro hmem
        apply hx_int
        let _ := fg.toRingHom.toAlgebra
        have _ : IsScalarTower K (DoubleField Ω K F) (DoubleField Ω K M) :=
          IsScalarTower.of_algebraMap_eq fun c ↦ (fg.commutes c).symm
        have _ := finiteDimensional_of_isFunctionField hFg hMg fg
        refine (Place.mem_integers_restrict_iff (k := K) (F := DoubleField Ω K F) P _).mpr ?_
        change fg (includeRightDF Ω K F x) ∈ P.integers
        rwa [doubleMapRight_includeRight]
      obtain ⟨P₀, hP₀⟩ := exists_constPlace_eq_of_not_mem_integers hM hnot
      exact ⟨P₀, hP₀.symm⟩
  have hval_eq : ∀ P₀ : Place Ω M,
      localGraphInter hMg hFg fg (constPlace K hM P₀)
          (WeilDivisor.ofPoint (graphPlace hMg hFg hg).1) =
        localGraphInter hM hF f P₀ (WeilDivisor.ofPoint (graphPlace hM hF h).1) := fun P₀ ↦ by
    have hf_res := placeRestrictAlgHom_doubleMapRight_constPlace (K := K) hM hF f P₀
    have hh_res := placeRestrictAlgHom_doubleMapRight_constPlace (K := K) hM hF h P₀
    by_cases hQ : placeRestrictAlgHom hF hM h P₀ = placeRestrictAlgHom hF hM f P₀
    · have hQg : placeRestrictAlgHom hFg hMg hg (constPlace K hM P₀) =
          placeRestrictAlgHom hFg hMg fg (constPlace K hM P₀) := by
        rw [hh_res, hf_res, hQ]
      obtain ⟨u, hu⟩ := Place.exists_isUniformizer (placeRestrictAlgHom hF hM f P₀)
      have hu1 : (placeRestrictAlgHom hF hM f P₀).ord u = 1 :=
        (placeRestrictAlgHom hF hM f P₀).isUniformizer_iff_ord_eq_one.mp hu
      have hu1_g : (placeRestrictAlgHom hFg hMg fg (constPlace K hM P₀)).ord
          (includeRightDF Ω K F u) = 1 := by
        rw [hf_res, constPlace_ord_includeRight, hu1]
      rw [(localGraphInter_ofPoint_graphPlace_eq_ord hMg hFg hne_g (constPlace K hM P₀)).2
          hQg hu1_g,
        (localGraphInter_ofPoint_graphPlace_eq_ord hM hF hne P₀).2 hQ hu1,
        doubleMapRight_includeRight, doubleMapRight_includeRight, ← map_sub,
        constPlace_ord_includeRight]
    · have hQne_g : placeRestrictAlgHom hFg hMg hg (constPlace K hM P₀) ≠
          placeRestrictAlgHom hFg hMg fg (constPlace K hM P₀) := by
        intro heq; rw [hh_res, hf_res] at heq; exact hQ (constPlace_injective hF heq)
      rw [(localGraphInter_ofPoint_graphPlace_eq_ord hMg hFg hne_g (constPlace K hM P₀)).1 hQne_g,
        (localGraphInter_ofPoint_graphPlace_eq_ord hM hF hne P₀).1 hQ]
  let S₀ :=
    (finite_support_localGraphInter hM hF f (WeilDivisor.ofPoint (graphPlace hM hF h).1)).toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := S₀.image (constPlace K hM)) fun P hP ↦ ?_,
    finsum_eq_sum_of_support_subset _ (s := S₀) fun P₀ hP₀ ↦ (Set.Finite.mem_toFinset _).mpr hP₀,
    Finset.sum_image fun _ _ _ _ heq ↦ constPlace_injective hM heq]
  · exact Finset.sum_congr rfl fun P₀ _ ↦ hval_eq P₀
  · obtain ⟨P₀, rfl⟩ := hsupp_range P hP
    refine Finset.mem_image.mpr ⟨P₀, (Set.Finite.mem_toFinset _).mpr ?_, rfl⟩
    change localGraphInter hM hF f P₀ _ ≠ 0
    rw [← hval_eq P₀]; exact hP

/-- Base-change invariance of `rosatiTrace (Γ_f^T ∘ Γ_h)` under constant-field extension `Ω ⊆ K`. -/
theorem rosatiTrace_baseChange_graph (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] M)]
    [IsDomain (K ⊗[Ω] M)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω K M) ⊗[K] (DoubleField Ω K F))]
    [IsDomain ((DoubleField Ω K F) ⊗[K] (DoubleField Ω K M))]
    [IsDomain ((DoubleField Ω K M) ⊗[K] (DoubleField Ω K M))]
    (f h : F →ₐ[Ω] M) :
    let hMg := isFunctionField_doubleField (K := K) hM
    let hFg := isFunctionField_doubleField (K := K) hF
    rosatiTrace hMg (compCorr hMg hFg hMg
        (transpose hMg hFg (graphCorr hMg hFg (doubleMapRight (M := K) f)))
        (graphCorr hMg hFg (doubleMapRight (M := K) h))) =
      rosatiTrace hM (compCorr hM hF hM
        (transpose hM hF (graphCorr hM hF f)) (graphCorr hM hF h)) := by
  dsimp only
  let hMg := isFunctionField_doubleField (K := K) hM
  let hFg := isFunctionField_doubleField (K := K) hF
  by_cases hfh : h = f
  · rw [hfh, rosatiTrace_transpose_graph_mul_graph hMg hFg,
      rosatiTrace_transpose_graph_mul_graph hM hF,
      algFinrank_doubleMapRight_field hF hM f, genus_doubleField (K := K) hF]
  · have htr_g := rosatiTrace_comp_transpose_graph hMg hFg (doubleMapRight (M := K) f)
      (WeilDivisor.ofPoint (graphPlace hMg hFg (doubleMapRight (M := K) h)).1)
    have htr := rosatiTrace_comp_transpose_graph hM hF f
      (WeilDivisor.ofPoint (graphPlace hM hF h).1)
    rw [← graphCorr_def] at htr_g htr
    rw [htr_g, htr, Divisor.degree_ofPoint, Divisor.degree_ofPoint, graphPlace_degree,
      graphPlace_degree, algFinrank_doubleMapRight_field hF hM f,
      graphInter_ofPoint_graphPlace_baseChange hM hF hfh]
    have hdeg_sw : ∀ {Ω' M' F' : Type u} [Field Ω'] [IsAlgClosed Ω'] [Field M'] [Algebra Ω' M']
        [Field F'] [Algebra Ω' F'] (hM' : IsFunctionField Ω' M') (hF' : IsFunctionField Ω' F')
        [IsDomain (M' ⊗[Ω'] F')] [IsDomain (F' ⊗[Ω'] M')] (φ : F' →ₐ[Ω'] M'),
        Divisor.degree (transposeDiv hM' hF' (WeilDivisor.ofPoint (graphPlace hM' hF' φ).1)) =
          (algFinrank φ : ℤ) := fun {Ω' M' F'} _ _ _ _ _ _ hM' hF' _ _ φ ↦ by
      have _ : IsDomain (M' ⊗[Ω'] M') := isDomain_tensorProduct_of_isAlgClosed (K := M') hM'
      have h1 := rosatiTrace_comp_transpose_graph hM' hF' φ
        (WeilDivisor.ofPoint (graphPlace hM' hF' φ).1)
      rw [← graphCorr_def, rosatiTrace_transpose_graph_mul_graph, Divisor.degree_ofPoint,
        graphPlace_degree, graphInter_ofPoint_graphPlace] at h1
      push_cast at h1; linarith
    rw [hdeg_sw hMg hFg, hdeg_sw hM hF, algFinrank_doubleMapRight_field hF hM h]

end BaseChangeTrace

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
