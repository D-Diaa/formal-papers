module

public import PaperLib.NumberTheory.LocalField.MatrixCohomology
public import PaperLib.RepresentationTheory.Semilinear.Descent
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.Algebra.SMulDistribClass
public import TauCeti.NumberTheory.LocalField.Different.Trace
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Reduction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.NumberTheory.LocalField.Frobenius
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Contraction
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Lang–Steinberg Surjectivity over `𝒪[Breve F]`

This module proves Lang–Steinberg surjectivity for `GL m 𝒪[Breve F]`, where `Breve F` is the
completion of the maximal unramified extension of a nonarchimedean local field `F`, entirely under
standard Lean axioms.

-/

public section

open ValuativeRel IsLocalRing TauCeti.MaxUnramifiedCompletion

namespace Matrix.GeneralLinearGroup

section BreveLangSteinberg

open scoped Topology Uniformity

private lemma isUnit_det_of_sub_one_mem {R m : Type*} [CommRing R] [IsLocalRing R]
    [Fintype m] [DecidableEq m] {k : ℕ} (hk : 1 ≤ k) (M : Matrix m m R)
    (hM : ∀ i j, (M - 1) i j ∈ maximalIdeal R ^ k) : IsUnit M.det := by
  have hres : (residue R).mapMatrix M = 1 := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    have h0 : residue R ((M - 1) i j) = 0 :=
      (residue_eq_zero_iff _).mpr (Ideal.pow_le_self (Nat.ne_of_gt hk) (hM i j))
    rw [Matrix.sub_apply, RingHom.map_sub, sub_eq_zero] at h0
    rw [h0, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  exact (residue_ne_zero_iff_isUnit M.det).mp
    (by rw [RingHom.map_det, hres, Matrix.det_one]; exact one_ne_zero)

private noncomputable def liftGLResidue {R m : Type*} [CommRing R] [IsLocalRing R]
    [Fintype m] [DecidableEq m] (Xbar : GL m (ResidueField R)) : GL m R :=
  let liftM : m → m → R := fun i j ↦
    Classical.choose (residue_surjective (R := R) ((Xbar : Matrix m m _) i j))
  mk'' (Matrix.of liftM) ((residue_ne_zero_iff_isUnit _).mp (by
    have hres : (residue R).mapMatrix (Matrix.of liftM) = (Xbar : Matrix m m _) := by
      ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      exact Classical.choose_spec
        (residue_surjective (R := R) ((Xbar : Matrix m m (ResidueField R)) i j))
    change residue R (Matrix.of liftM).det ≠ 0
    rw [RingHom.map_det, hres]; exact det_ne_zero Xbar))

private lemma map_liftGLResidue {R m : Type*} [CommRing R] [IsLocalRing R]
    [Fintype m] [DecidableEq m] (Xbar : GL m (ResidueField R)) :
    map (residue R) (liftGLResidue Xbar) = Xbar :=
  ext fun i j ↦ Classical.choose_spec
    (residue_surjective (R := R) ((Xbar : Matrix m m (ResidueField R)) i j))

private lemma mat_mul_mem_ideal_pow {R m : Type*} [CommRing R] [Fintype m] (I : Ideal R)
    {k l : ℕ} (A B : Matrix m m R) (hA : ∀ i j, A i j ∈ I ^ k) (hB : ∀ i j, B i j ∈ I ^ l) :
    ∀ i j, (A * B) i j ∈ I ^ (k + l) := fun i j ↦ by
  rw [Matrix.mul_apply, pow_add]
  exact Submodule.sum_mem _ fun r _ ↦ Ideal.mul_mem_mul (hA i r) (hB r j)

private lemma mul_sub_one_mem_pow {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (I : Ideal R) {n : ℕ} (hn : 1 ≤ n) (U W : GL m R)
    (hU : ∀ i j, ((U : Matrix m m R) - 1) i j ∈ I ^ n)
    (hW : ∀ i j, ((W : Matrix m m R) - 1) i j ∈ I ^ n) :
    ∀ i j, (((U * W : GL m R) : Matrix m m R) - 1) i j ∈ I ^ n := fun i j ↦ by
  rw [coe_mul, show (U : Matrix m m R) * W - 1 =
      ((U : Matrix m m R) - 1) + ((W : Matrix m m R) - 1) +
      ((U : Matrix m m R) - 1) * ((W : Matrix m m R) - 1) by noncomm_ring,
    Matrix.add_apply, Matrix.add_apply]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hU i j) (hW i j))
    (Ideal.pow_le_pow_right (by omega) (mat_mul_mem_ideal_pow I _ _ hU hW i j))

private lemma map_residue_coboundary_sub_one_mem {R m : Type*} [CommRing R] [IsLocalRing R]
    [Fintype m] [DecidableEq m] (σ : R →+* R) (σbar : ResidueField R →+* ResidueField R)
    (hcomm : σbar.comp (residue R) = (residue R).comp σ)
    (A : GL m R) (Xbar : GL m (ResidueField R))
    (hXbar : map (residue R) A = Xbar⁻¹ * map σbar Xbar) :
    let X₀ := liftGLResidue Xbar
    ∀ i j, (((X₀ * A * (map σ X₀)⁻¹ : GL m R) : Matrix m m R) - 1) i j ∈ maximalIdeal R ^ 1 := by
  intro X₀ i j; rw [pow_one, ← residue_eq_zero_iff (R := R)]
  have hres_d : map (residue R) (X₀ * A * (map σ X₀)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_liftGLResidue, ← MonoidHom.comp_apply, ← map_comp,
      ← hcomm, map_comp, MonoidHom.comp_apply, map_liftGLResidue, hXbar]; group
  have h0 : ((map (residue R) (X₀ * A * (map σ X₀)⁻¹) : GL m (ResidueField R)) :
      Matrix m m (ResidueField R)) i j = (1 : Matrix m m (ResidueField R)) i j := by
    rw [hres_d]; rfl
  rw [GeneralLinearGroup.map_apply] at h0
  change residue R (((X₀ * A * (map σ X₀)⁻¹ : GL m R) : Matrix m m R) i j -
    (1 : Matrix m m R) i j) = 0
  rw [RingHom.map_sub, h0, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma frobenius_vle_iff (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (x y : Breve F) :
    TauCeti.MaxUnramifiedCompletion.frobenius F x ≤ᵥ
      TauCeti.MaxUnramifiedCompletion.frobenius F y ↔ x ≤ᵥ y :=
  (TauCeti.MaxUnramifiedCompletion.frobenius F : Breve F →+* Breve F
    ).map_vle_map_iff_of_continuous continuous_frobenius x y

private lemma frobenius_mem_integer {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {x : Breve F} (hx : x ∈ 𝒪[Breve F]) :
    TauCeti.MaxUnramifiedCompletion.frobenius F x ∈ 𝒪[Breve F] := by
  rw [Valuation.mem_integer_iff, ← (valuation (Breve F)).vle_one_iff] at hx ⊢
  simpa using (frobenius_vle_iff F x 1).mpr hx

private lemma frobenius_symm_mem_integer {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {x : Breve F} (hx : x ∈ 𝒪[Breve F]) :
    (TauCeti.MaxUnramifiedCompletion.frobenius F).symm x ∈ 𝒪[Breve F] := by
  rw [Valuation.mem_integer_iff, ← (valuation (Breve F)).vle_one_iff] at hx ⊢
  rw [← frobenius_vle_iff F ((TauCeti.MaxUnramifiedCompletion.frobenius F).symm x) 1]
  simpa using hx

/-- The arithmetic Frobenius automorphism of `Breve F` restricted to `𝒪[Breve F]`. -/
noncomputable def breveFrobeniusIntegerEquiv (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : 𝒪[Breve F] ≃ₐ[𝒪[F]] 𝒪[Breve F] where
  toFun x := ⟨TauCeti.MaxUnramifiedCompletion.frobenius F (x : Breve F), frobenius_mem_integer x.2⟩
  invFun x := ⟨(TauCeti.MaxUnramifiedCompletion.frobenius F).symm (x : Breve F),
    frobenius_symm_mem_integer x.2⟩
  left_inv _ := Subtype.ext ((TauCeti.MaxUnramifiedCompletion.frobenius F).symm_apply_apply _)
  right_inv _ := Subtype.ext ((TauCeti.MaxUnramifiedCompletion.frobenius F).apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul (TauCeti.MaxUnramifiedCompletion.frobenius F) _ _)
  map_add' _ _ := Subtype.ext (map_add (TauCeti.MaxUnramifiedCompletion.frobenius F) _ _)
  commutes' r := Subtype.ext (by
    change TauCeti.MaxUnramifiedCompletion.frobenius F (algebraMap 𝒪[F] 𝒪[Breve F] r : Breve F) =
      (algebraMap 𝒪[F] 𝒪[Breve F] r : Breve F)
    rw [Valuation.HasExtension.val_algebraMap, AlgEquiv.commutes])

/-- Coercing `breveFrobeniusIntegerEquiv F x` to `Breve F` gives `frobenius F x`. -/
@[simp]
theorem coe_breveFrobeniusIntegerEquiv {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x : 𝒪[Breve F]) :
    (breveFrobeniusIntegerEquiv F x : Breve F) =
      TauCeti.MaxUnramifiedCompletion.frobenius F (x : Breve F) := by rfl

/-- Coercing `(breveFrobeniusIntegerEquiv F).symm x` to `Breve F` gives `frobenius.symm x`. -/
@[simp]
theorem coe_breveFrobeniusIntegerEquiv_symm {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x : 𝒪[Breve F]) :
    ((breveFrobeniusIntegerEquiv F).symm x : Breve F) =
      (TauCeti.MaxUnramifiedCompletion.frobenius F).symm (x : Breve F) := by rfl

private lemma maximalIdeal_breve_eq_span {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π₀ : 𝒪[F]} (hπ₀ : Irreducible π₀) :
    𝓂[Breve F] = Ideal.span {algebraMap 𝒪[F] 𝒪[Breve F] π₀} := by
  let π := algebraMap 𝒪[F] 𝒪[Breve F] π₀
  have hπ : Irreducible π := Irreducible.algebraMap_integer_breve hπ₀
  refine le_antisymm (fun x hx ↦ Ideal.mem_span_singleton.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit))
  have hxnu : ¬IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp hx
  exact (ValuationRing.dvd_total x π).elim (fun h ↦ ((hπ.dvd_iff.mp h).resolve_left hxnu).dvd) id

private lemma isAlgebraic_residue_unramified {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (u : 𝒪[Unramified F]) :
    IsAlgebraic 𝓀[F] (residue 𝒪[Breve F] (algebraMap 𝒪[Unramified F] 𝒪[Breve F] u)) := by
  let uB : 𝒪[Breve F] := algebraMap 𝒪[Unramified F] 𝒪[Breve F] u
  have huB : (uB : Breve F) = ((u : Unramified F) : Breve F) := by
    dsimp [uB]
    rw [Valuation.HasExtension.val_algebraMap, UniformSpace.Completion.algebraMap_def,
      Algebra.algebraMap_self, RingHom.id_apply]
  obtain ⟨f, -, huL⟩ := TauCeti.mem_maximalUnramifiedExtension_iff.mp (u : Unramified F).2
  let L := TauCeti.unramifiedExtension F (AlgebraicClosure F) f
  let _ := TauCeti.finiteIntermediateFieldValuativeRel F (AlgebraicClosure F) L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension F (AlgebraicClosure F) L
  let _ := TauCeti.finiteIntermediateFieldTopology F (AlgebraicClosure F) L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField F (AlgebraicClosure F) L
  have _ : Finite 𝓀[L] := inferInstance; have _ : Module.Finite 𝓀[F] 𝓀[L] := .of_finite
  let j : L →ₐ[F] Unramified F := IntermediateField.inclusion
    (TauCeti.unramifiedExtension_le_maximalUnramifiedExtension F (AlgebraicClosure F) f)
  let uL : L := ⟨(u : Unramified F), huL⟩
  have huL_int : uL ∈ 𝒪[L] := by
    let _ := j.toAlgebra; have _ := j.valuativeExtension
    rw [Valuation.mem_integer_iff, ← (valuation L).vle_one_iff,
      ← ValuativeExtension.vle_iff_vle (A := L) (B := Unramified F), map_one,
      (valuation (Unramified F)).vle_one_iff]; exact (Valuation.mem_integer_iff _ _).mp u.2
  let ιL : L →ₐ[F] Breve F := (IsScalarTower.toAlgHom F (Unramified F) (Breve F)).comp j
  have him : ιL.residueFieldHom (residue 𝒪[L] ⟨uL, huL_int⟩) = residue 𝒪[Breve F] uB := by
    rw [AlgHom.residueFieldHom_residue]
    exact congrArg (residue 𝒪[Breve F]) (Subtype.ext (by
      rw [huB, AlgHom.coe_integerRingHom_apply]; rfl))
  rw [← him]
  exact ((Algebra.IsAlgebraic.of_finite 𝓀[F] 𝓀[L]).isAlgebraic _).algHom ιL.residueFieldHom

private lemma residue_breveFrobenius_eq_pow {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (x : 𝒪[Breve F]) :
    residue 𝒪[Breve F] (breveFrobeniusIntegerEquiv F x) =
      (residue 𝒪[Breve F] x) ^ Nat.card 𝓀[F] := by
  rw [show breveFrobeniusIntegerEquiv F x = integerFrobenius F x from
    Subtype.ext ((coe_breveFrobeniusIntegerEquiv x).trans (coe_integerFrobenius_apply x).symm)]
  exact residue_integerFrobenius x

private lemma isAlgebraic_residueField_breve {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Algebra.IsAlgebraic 𝓀[F] 𝓀[Breve F] := ⟨fun a ↦ by
  obtain ⟨z, rfl⟩ :=
    (UniformSpace.Completion.algebraMap_residueField_bijective (K := Unramified F)).2 a
  obtain ⟨u, rfl⟩ := residue_surjective z
  rw [ValuativeExtension.residueField_algebraMap_residue]
  exact isAlgebraic_residue_unramified u⟩

private lemma isAlgClosed_residueField_breve {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    IsAlgClosed 𝓀[Breve F] :=
  inferInstance

private lemma cong_step_of_residue_eq_pow {O m : Type*} [CommRing O] [IsLocalRing O]
    [Fintype m] [DecidableEq m] (σ : O →+* O) {q : ℕ} (hq : 2 ≤ q)
    (hres_alg : IsAlgClosed (ResidueField O))
    (hres_frob : ∀ x : O, residue O (σ x) = (residue O x) ^ q)
    (π : O) (hπ_span : maximalIdeal O = Ideal.span {π}) (hσπ : σ π = π)
    {k : ℕ} (hk : 1 ≤ k) (D : GL m O)
    (hDk : ∀ i j, ((D : Matrix m m O) - 1) i j ∈ maximalIdeal O ^ k) :
    ∃ W : GL m O, (∀ i j, ((W : Matrix m m O) - 1) i j ∈ maximalIdeal O ^ k) ∧
      ∀ i j, (((W * D * (map σ W)⁻¹ : GL m O) : Matrix m m O) - 1) i j ∈
        maximalIdeal O ^ (k + 1) := by
  classical
  choose E₀ hE using fun i j ↦ show ∃ e : O, ((D : Matrix m m O) - 1) i j = π ^ k * e from by
    have hm := hDk i j; rwa [hπ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  let E : Matrix m m O := Matrix.of E₀
  have hD_eq : (D : Matrix m m O) = 1 + π ^ k • E := by
    ext i j; simp [E, sub_eq_iff_eq_add.mp (hE i j), add_comm]
  have hroot : ∀ i j : m, ∃ bbar : ResidueField O,
      bbar + residue O (E i j) - bbar ^ q = 0 := fun i j ↦ by
    let f : Polynomial (ResidueField O) :=
      Polynomial.X ^ q - (Polynomial.X + Polynomial.C (residue O (E i j)))
    have hlt : (Polynomial.X + Polynomial.C (residue O (E i j))).natDegree <
        (Polynomial.X ^ q : Polynomial (ResidueField O)).natDegree := by
      rw [Polynomial.natDegree_X_pow]; exact lt_of_le_of_lt ((Polynomial.natDegree_add_le _ _).trans
        (max_le Polynomial.natDegree_X_le (by simp))) (by omega)
    obtain ⟨bbar, hb⟩ := IsAlgClosed.exists_root f (ne_of_gt
      (Polynomial.natDegree_pos_iff_degree_pos.mp
        (by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
            omega)))
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hb; exact ⟨bbar, by linear_combination -hb⟩
  choose bbar hbbar using hroot
  choose B_ent hB_ent using fun i j ↦ residue_surjective (R := O) (bbar i j)
  let B : Matrix m m O := Matrix.of B_ent
  have hW_mem : ∀ i j, ((1 + π ^ k • B) - 1) i j ∈ maximalIdeal O ^ k := fun i j ↦ by
    simp only [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, hπ_span,
      Ideal.span_singleton_pow]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let W : GL m O := mk'' (1 + π ^ k • B) (isUnit_det_of_sub_one_mem hk _ hW_mem)
  refine ⟨W, by simpa [W] using hW_mem, fun i j ↦ ?_⟩; let σW : GL m O := map σ W
  have hσW_eq : (σW : Matrix m m O) = 1 + π ^ k • B.map σ := by
    ext a b; change σ ((1 + π ^ k • B) a b) = (1 + π ^ k • B.map σ) a b
    rw [Matrix.add_apply, Matrix.add_apply, map_add, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul, map_pow, hσπ, Matrix.map_apply]
    congr 1; rw [Matrix.one_apply]; split_ifs <;> simp
  have hdiff : (W : Matrix m m O) * (D : Matrix m m O) - (σW : Matrix m m O) =
      π ^ k • (B + E - B.map σ) + π ^ (k + k) • (B * E) := by
    rw [show (W : Matrix m m O) = 1 + π ^ k • B from rfl, hD_eq, hσW_eq, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_add, smul_add, smul_sub]; abel
  have hdiff_mem : ∀ a b, ((W : Matrix m m O) * (D : Matrix m m O) -
      (σW : Matrix m m O)) a b ∈ maximalIdeal O ^ (k + 1) := fun a b ↦ by
    rw [hdiff, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hcob : B a b + E a b - σ (B a b) ∈ maximalIdeal O := by
      dsimp only [B]; rw [← residue_eq_zero_iff, map_sub, map_add, hres_frob, Matrix.of_apply,
        hB_ent a b]; exact hbbar a b
    have hπ_mem : π ∈ maximalIdeal O := hπ_span ▸ Ideal.subset_span rfl
    refine Submodule.add_mem _ ?_ (Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hπ_mem (k + k))))
    rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ_mem k) hcob
  rw [show (((W * D * σW⁻¹ : GL m O) : Matrix m m O) - 1) = ((W : Matrix m m O) *
      (D : Matrix m m O) - (σW : Matrix m m O)) * ((σW⁻¹ : GL m O) : Matrix m m O) from by
    rw [coe_mul, coe_mul, Matrix.sub_mul, Matrix.mul_assoc,
      show (σW : Matrix m m O) * ((σW⁻¹ : GL m O) : Matrix m m O) = 1 from by
        rw [← coe_mul, mul_inv_cancel, coe_one]], Matrix.mul_apply]
  exact Submodule.sum_mem _ fun r _ ↦ Ideal.mul_mem_right _ _ (hdiff_mem i r)

private lemma complete_henselian_lang_steinberg {B m : Type*} [Field B] [ValuativeRel B]
    [UniformSpace B] [IsUniformAddGroup B] [IsValuativeTopology B] [CompleteSpace B] [T2Space B]
    [MulArchimedean (ValueGroupWithZero B)] [IsLocalRing 𝒪[B]] [Fintype m] [DecidableEq m]
    (σB : B →+* B) (hσ_cont : Continuous σB) (σ : 𝒪[B] →+* 𝒪[B])
    (hσ_coe : ∀ x : 𝒪[B], (σ x : B) = σB (x : B)) {q : ℕ} (hq : 2 ≤ q)
    (hres_alg : IsAlgClosed 𝓀[B])
    (hres_frob : ∀ x : 𝒪[B], residue 𝒪[B] (σ x) = (residue 𝒪[B] x) ^ q)
    (π : 𝒪[B]) (hπ_ne : (π : B) ≠ 0) (hπ_span : 𝓂[B] = Ideal.span {π}) (hσπ : σ π = π)
    (D₁ : GL m 𝒪[B]) (hD₁ : ∀ i j, ((D₁ : Matrix m m 𝒪[B]) - 1) i j ∈ 𝓂[B] ^ 1) :
    ∃ Y : GL m 𝒪[B], Y * D₁ * (map σ Y)⁻¹ = 1 := by
  classical
  let stepRec : ∀ t : ℕ, { p : GL m 𝒪[B] × GL m 𝒪[B] //
      (∀ i j, ((p.1 : Matrix m m 𝒪[B]) - 1) i j ∈ 𝓂[B] ^ 1) ∧
      (∀ i j, ((p.2 : Matrix m m 𝒪[B]) - 1) i j ∈ 𝓂[B] ^ t) ∧
      (∀ i j, (((p.1 * D₁ * (map σ p.1)⁻¹ : GL m 𝒪[B]) : Matrix m m 𝒪[B]) - 1) i j ∈
        𝓂[B] ^ (t + 1)) } := fun t ↦ by
    induction t with
    | zero => exact ⟨(1, 1), by simp, by simp, by simpa using hD₁⟩
    | succ t ih =>
      rcases ih with ⟨⟨Wt, _⟩, hW1, _, hWt⟩
      have hex := cong_step_of_residue_eq_pow σ hq hres_alg hres_frob π hπ_span hσπ
        (Nat.succ_pos t) (Wt * D₁ * (map σ Wt)⁻¹) hWt
      let U := Classical.choose hex; have hU := Classical.choose_spec hex
      refine ⟨(U * Wt, U), mul_sub_one_mem_pow 𝓂[B] (le_refl 1) U Wt
          (fun a b ↦ Ideal.pow_le_pow_right (Nat.succ_pos t) (hU.1 a b)) hW1, hU.1, fun i j ↦ ?_⟩
      rw [show ((U * Wt) * D₁ * (map σ (U * Wt))⁻¹ : GL m 𝒪[B]) =
          U * (Wt * D₁ * (map σ Wt)⁻¹) * (map σ U)⁻¹ by
        simp only [map_mul, _root_.mul_inv_rev, mul_assoc]]; exact hU.2 i j
  have hπ_lt : valuation B (π : B) < 1 :=
    ((IsLocalRing.mem_maximalIdeal π).trans Valuation.Integer.not_isUnit_iff_valuation_lt_one).mp
      (hπ_span ▸ Ideal.subset_span rfl)
  have hval_pow : ∀ {k : ℕ} {z : 𝒪[B]}, z ∈ 𝓂[B] ^ k →
      valuation B (z : B) ≤ valuation B (π : B) ^ k := fun {k z} hz ↦ by
    rw [hπ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
    obtain ⟨q₀, rfl⟩ := hz; rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).mp q₀.2)
  let xseq : ℕ → m × m → B := fun t ij ↦ (((stepRec t).1.1 : Matrix m m 𝒪[B]) ij.1 ij.2 : B)
  have hstep_diff : ∀ t ij, valuation B (xseq (t + 1) ij - xseq t ij) ≤
      valuation B (π : B) ^ (t + 1) := fun t ij ↦ by
    refine hval_pow (?_ : (((stepRec (t + 1)).1.1 : Matrix m m 𝒪[B]) -
        ((stepRec t).1.1 : Matrix m m 𝒪[B])) ij.1 ij.2 ∈ 𝓂[B] ^ (t + 1))
    have hstep : (stepRec (t + 1)).1.1 = (stepRec (t + 1)).1.2 * (stepRec t).1.1 := rfl
    rw [show ((stepRec (t + 1)).1.1 : Matrix m m 𝒪[B]) - ((stepRec t).1.1 : Matrix m m 𝒪[B]) =
        (((stepRec (t + 1)).1.2 : Matrix m m 𝒪[B]) - 1) * ((stepRec t).1.1 : Matrix m m 𝒪[B]) by
      rw [hstep, coe_mul, Matrix.sub_mul, Matrix.one_mul], Matrix.mul_apply]
    exact Submodule.sum_mem _ fun r _ ↦ Ideal.mul_mem_right _ _ ((stepRec (t + 1)).2.2.1 ij.1 r)
  have hcauchy : ∀ ij : m × m, CauchySeq (fun t ↦ xseq t ij) := fun ij ↦ by
    have h𝓤 : (𝓤 B).HasBasis (fun _ ↦ True)
        fun γ : (ValueGroupWithZero B)ˣ ↦ {p : B × B | valuation B (p.2 - p.1) < ↑γ} := by
      rw [uniformity_eq_comap_nhds_zero]; exact (IsValuativeTopology.hasBasis_nhds_zero B).comap _
    refine h𝓤.cauchySeq_iff.mpr fun γ _ ↦ ?_; obtain ⟨N, hN⟩ := exists_pow_lt₀ hπ_lt γ
    have hbound : ∀ t k, valuation B (xseq (t + k) ij - xseq t ij) ≤
        valuation B (π : B) ^ (t + 1) := fun t k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show xseq (t + (k + 1)) ij - xseq t ij =
          (xseq (t + k + 1) ij - xseq (t + k) ij) + (xseq (t + k) ij - xseq t ij) by
          rw [← Nat.add_assoc]; abel]
        exact Valuation.map_add_le _ ((hstep_diff (t + k) ij).trans
          (pow_le_pow_right_of_le_one' hπ_lt.le (by omega))) ih
    have htail : ∀ a b, N ≤ a → a ≤ b → valuation B (xseq b ij - xseq a ij) < γ :=
      fun a b ha hab ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        exact lt_of_le_of_lt ((hbound a k).trans (pow_le_pow_right_of_le_one' hπ_lt.le (by omega)))
          hN
    refine ⟨N, fun a ha b hb ↦ (le_total a b).elim (htail a b ha) fun hba ↦ ?_⟩
    rw [Set.mem_ofPred_eq, Valuation.map_sub_swap]; exact htail b a hb hba
  choose ylim hylim using fun ij : m × m ↦ cauchySeq_tendsto_of_complete (hcauchy ij)
  have hy_mem : ∀ ij : m × m, ylim ij ∈ 𝒪[B] := fun ij ↦
    (Valuation.isClosed_integer (v := valuation B)).mem_of_tendsto (hylim ij)
      (Filter.Eventually.of_forall fun t ↦ ((stepRec t).1.1 : Matrix m m 𝒪[B]) ij.1 ij.2 |>.2)
  let Ym : Matrix m m 𝒪[B] := Matrix.of fun i j ↦ ⟨ylim (i, j), hy_mem (i, j)⟩
  have hYm1 : ∀ i j, (Ym - 1) i j ∈ 𝓂[B] ^ 1 := fun i j ↦ by
    have hq_lim := (Valuation.isClosed_integer (v := valuation B)).mem_of_tendsto
      (((hylim (i, j)).sub tendsto_const_nhds).mul tendsto_const_nhds)
      (Filter.Eventually.of_forall fun t ↦ by
        obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp
          (by rw [← hπ_span, ← pow_one 𝓂[B]]; exact (stepRec t).2.1 i j)
        have hs : xseq t (i, j) - ((1 : Matrix m m 𝒪[B]) i j : B) = (π : B) * (q₀ : B) := by
          simpa [xseq, AddSubgroupClass.coe_sub, MulMemClass.coe_mul] using
            congrArg (fun z : 𝒪[B] ↦ (z : B)) hq₀
        rw [hs, mul_comm (π : B), mul_assoc, mul_inv_cancel₀ hπ_ne, mul_one]; exact q₀.2)
    rw [pow_one, hπ_span, Ideal.mem_span_singleton]
    refine ⟨⟨_, hq_lim⟩, Subtype.ext (by
      rw [Matrix.sub_apply, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
      change ylim (i, j) - ((1 : Matrix m m 𝒪[B]) i j : B) = _; field_simp [hπ_ne])⟩
  let Y : GL m 𝒪[B] := mk'' Ym (isUnit_det_of_sub_one_mem (le_refl 1) Ym hYm1)
  refine ⟨Y, ?_⟩
  suffices hzero : ∀ i j, (((Y : Matrix m m 𝒪[B]) * (D₁ : Matrix m m 𝒪[B]) -
      (map σ Y : Matrix m m 𝒪[B])) i j : B) = 0 by
    have hmul : (Y : Matrix m m 𝒪[B]) * (D₁ : Matrix m m 𝒪[B]) = (map σ Y : Matrix m m 𝒪[B]) :=
      sub_eq_zero.mp (Matrix.ext fun i j ↦ Subtype.coe_injective (hzero i j))
    ext1; rw [coe_mul, coe_mul, hmul, ← coe_mul, mul_inv_cancel, coe_one]
  intro i j
  let Fseq : ℕ → Matrix m m 𝒪[B] := fun t ↦ ((stepRec t).1.1 : Matrix m m 𝒪[B]) *
    (D₁ : Matrix m m 𝒪[B]) - (map σ (stepRec t).1.1 : Matrix m m 𝒪[B])
  have hcoe_sum : ∀ f : m → 𝒪[B], ((∑ r, f r : 𝒪[B]) : B) = ∑ r, (f r : B) :=
    fun f ↦ map_sum 𝒪[B].subtype f Finset.univ
  have hlim₁ : Filter.Tendsto (fun t ↦ (Fseq t i j : B)) Filter.atTop
      (𝓝 (((Y : Matrix m m 𝒪[B]) * (D₁ : Matrix m m 𝒪[B]) -
        (map σ Y : Matrix m m 𝒪[B])) i j : B)) := by
    have hY_ent : ∀ a b : m, ((Y : Matrix m m 𝒪[B]) a b : B) = ylim (a, b) := fun _ _ ↦ rfl
    have hmul_lim := tendsto_finsetSum Finset.univ fun r (_ : r ∈ Finset.univ) ↦
      (hylim (i, r)).mul (tendsto_const_nhds (x := ((D₁ : Matrix m m 𝒪[B]) r j : B)))
    simpa only [Fseq, Matrix.sub_apply, Matrix.mul_apply, AddSubgroupClass.coe_sub, hcoe_sum,
      MulMemClass.coe_mul, GeneralLinearGroup.map_apply, Matrix.map_apply, hσ_coe, xseq, hY_ent,
      Function.comp_def] using hmul_lim.sub ((hσ_cont.tendsto _).comp (hylim (i, j)))
  have hlim₀ : Filter.Tendsto (fun t ↦ (Fseq t i j : B)) Filter.atTop (𝓝 0) := by
    refine ((IsValuativeTopology.hasBasis_nhds_zero B).tendsto_right_iff).mpr fun γ _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_pow_lt₀ hπ_lt γ; refine Filter.eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
    have hmem : Fseq t i j ∈ 𝓂[B] ^ (t + 1) := by
      rw [show Fseq t = ((((stepRec t).1.1 * D₁ * (map σ (stepRec t).1.1)⁻¹ : GL m 𝒪[B]) :
          Matrix m m 𝒪[B]) - 1) * (map σ (stepRec t).1.1 : Matrix m m 𝒪[B]) from by
        rw [Matrix.sub_mul, Matrix.one_mul, ← coe_mul,
          show (stepRec t).1.1 * D₁ * (map σ (stepRec t).1.1)⁻¹ * map σ (stepRec t).1.1 =
            (stepRec t).1.1 * D₁ by group, coe_mul], Matrix.mul_apply]
      exact Submodule.sum_mem _ fun r _ ↦ Ideal.mul_mem_right _ _ ((stepRec t).2.2.2 i r)
    exact lt_of_le_of_lt ((hval_pow hmem).trans (pow_le_pow_right_of_le_one' hπ_lt.le (by omega)))
      hN
  exact tendsto_nhds_unique hlim₁ hlim₀

private lemma lang_step_combine {G : Type*} [Group G] (φ : G →* G) (A X₀ Y : G)
    (hY : Y * (X₀ * A * (φ X₀)⁻¹) * (φ Y)⁻¹ = 1) : (Y * X₀)⁻¹ * φ (Y * X₀) = A := by
  have h1 : X₀ * A * (φ X₀)⁻¹ = Y⁻¹ * φ Y := by
    calc X₀ * A * (φ X₀)⁻¹ = Y⁻¹ * (Y * (X₀ * A * (φ X₀)⁻¹) * (φ Y)⁻¹) * φ Y := by group
      _ = Y⁻¹ * φ Y := by rw [hY, mul_one]
  rw [_root_.mul_inv_rev, map_mul, mul_assoc, ← mul_assoc Y⁻¹, ← h1]; group

private lemma lang_steinberg_complete_dvr {B m 𝔽 : Type*} [Field B] [ValuativeRel B]
    [UniformSpace B] [IsUniformAddGroup B] [IsValuativeTopology B] [CompleteSpace B] [T2Space B]
    [MulArchimedean (ValueGroupWithZero B)] [IsLocalRing 𝒪[B]] [Fintype m] [DecidableEq m]
    [Field 𝔽] [Finite 𝔽] [Algebra 𝔽 𝓀[B]] [Algebra.IsAlgebraic 𝔽 𝓀[B]] [IsAlgClosed 𝓀[B]]
    {r : ℕ} (hr : 0 < r) (σB : B →+* B) (hσ_cont : Continuous σB) (σ : 𝒪[B] →+* 𝒪[B])
    (hσ_coe : ∀ x : 𝒪[B], (σ x : B) = σB (x : B))
    (hres_frob : ∀ x : 𝒪[B], residue 𝒪[B] (σ x) = (residue 𝒪[B] x) ^ (Nat.card 𝔽 ^ r))
    (π : 𝒪[B]) (hπ_ne : (π : B) ≠ 0) (hπ_span : 𝓂[B] = Ideal.span {π}) (hσπ : σ π = π)
    (A : GL m 𝒪[B]) : ∃ X : GL m 𝒪[B], X⁻¹ * map σ X = A := by
  classical
  let _ : Fintype 𝔽 := Fintype.ofFinite 𝔽; let res : 𝒪[B] →+* 𝓀[B] := residue 𝒪[B]
  let φ : 𝓀[B] →+* 𝓀[B] := ((FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 𝓀[B] ^ r :
    𝓀[B] ≃ₐ[𝔽] 𝓀[B]) : 𝓀[B] →+* 𝓀[B])
  obtain ⟨Xbar, hXbar, -⟩ := lang_steinberg_pow (𝔽 := 𝔽) (Ω := 𝓀[B]) hr (map res A)
  let X₀ : GL m 𝒪[B] := liftGLResidue Xbar
  have hφ_pow : ∀ k (y : 𝓀[B]),
      (FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 𝓀[B] ^ k) y = y ^ (Nat.card 𝔽 ^ k) :=
    Nat.rec (fun _ ↦ by simp) fun _ ih y ↦ by
      rw [pow_succ', AlgEquiv.mul_apply, ih,
        congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic 𝔽 𝓀[B]) _,
        Fintype.card_eq_nat_card, ← pow_mul, ← pow_succ]
  have hres_comm : φ.comp res = res.comp σ :=
    RingHom.ext fun x ↦ (hφ_pow r (res x)).trans (hres_frob x).symm
  obtain ⟨Y, hY⟩ := complete_henselian_lang_steinberg σB hσ_cont σ hσ_coe
    (Nat.succ_le_of_lt (one_lt_pow₀ (Finite.one_lt_card (α := 𝔽)) hr.ne')) inferInstance
    hres_frob π hπ_ne hπ_span hσπ (X₀ * A * (map σ X₀)⁻¹)
    (map_residue_coboundary_sub_one_mem σ φ hres_comm A Xbar hXbar.symm)
  exact ⟨Y * X₀, lang_step_combine (map σ) A X₀ Y hY⟩

private lemma ringEquiv_pow_apply {R : Type*} [Ring R] (e : R ≃+* R) (k : ℕ) (x : R) :
    (e ^ k) x = (e^[k]) x :=
  Nat.rec rfl (fun _ ih ↦ by rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl) k

private lemma ringEquiv_pow_coe {O B : Type*} [CommRing O] [Ring B] (coe : O →+* B)
    (fO : O ≃+* O) (fB : B ≃+* B) (hcoe : ∀ x : O, coe (fO x) = fB (coe x))
    (r : ℕ) (x : O) :
    coe ((fO ^ r) x) = (fB ^ r) (coe x) := by
  have hpowO : ∀ k (y : O), (fO ^ k) y = (fO^[k]) y :=
    Nat.rec (fun _ ↦ rfl) fun _ ih _ ↦ by rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl
  have hpowB : ∀ k (y : B), (fB ^ k) y = (fB^[k]) y :=
    Nat.rec (fun _ ↦ rfl) fun _ ih _ ↦ by rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl
  rw [hpowO, hpowB]
  induction r with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hcoe _).trans (congrArg fB ih)

private lemma ringEquiv_pow_residue {O : Type*} [CommRing O] [IsLocalRing O]
    (f : O ≃+* O) (q r : ℕ)
    (hf : ∀ x : O, residue O (f x) = (residue O x) ^ q) (x : O) :
    residue O ((f ^ r) x) = (residue O x) ^ (q ^ r) := by
  have hpow : ∀ k (y : O), (f ^ k) y = (f^[k]) y :=
    Nat.rec (fun _ ↦ rfl) fun _ ih _ ↦ by rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl
  rw [hpow]
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hf ((⇑f)^[k] x)).trans (by rw [ih, ← pow_mul, ← pow_succ])

private lemma algEquiv_pow_commutes {R O : Type*} [CommRing R] [CommRing O] [Algebra R O]
    (fO : O ≃ₐ[R] O) (r : ℕ) (π₀ : R) :
    (fO.toRingEquiv ^ r) (algebraMap R O π₀) = algebraMap R O π₀ := by
  have hpow : ∀ k (y : O), (fO.toRingEquiv ^ k) y = (fO.toRingEquiv^[k]) y :=
    Nat.rec (fun _ ↦ rfl) fun _ ih _ ↦ by rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl
  rw [hpow]
  induction r with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ih]; exact fO.commutes π₀

private lemma continuous_breveFrobenius_pow (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) :
    Continuous (((TauCeti.MaxUnramifiedCompletion.frobenius F).toRingEquiv ^ r :
      Breve F ≃+* Breve F) : Breve F → Breve F) := by
  rw [show ⇑((TauCeti.MaxUnramifiedCompletion.frobenius F).toRingEquiv ^ r) =
      (⇑(TauCeti.MaxUnramifiedCompletion.frobenius F).toRingEquiv)^[r] from
    funext (ringEquiv_pow_apply _ r)]
  exact continuous_frobenius.iterate r

private lemma coe_breveFrobenius_pow (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) (x : 𝒪[Breve F]) :
    (((breveFrobeniusIntegerEquiv F).toRingEquiv ^ r) x : Breve F) =
      ((TauCeti.MaxUnramifiedCompletion.frobenius F).toRingEquiv ^ r) (x : Breve F) :=
  ringEquiv_pow_coe (𝒪[Breve F].subtype) (breveFrobeniusIntegerEquiv F).toRingEquiv
    (TauCeti.MaxUnramifiedCompletion.frobenius F).toRingEquiv
    (coe_breveFrobeniusIntegerEquiv (F := F)) r x

private lemma residue_breveFrobenius_pow (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) (x : 𝒪[Breve F]) :
    residue 𝒪[Breve F] (((breveFrobeniusIntegerEquiv F).toRingEquiv ^ r) x) =
      (residue 𝒪[Breve F] x) ^ (Nat.card 𝓀[F] ^ r) :=
  ringEquiv_pow_residue (breveFrobeniusIntegerEquiv F).toRingEquiv (Nat.card 𝓀[F]) r
    residue_breveFrobenius_eq_pow x

private theorem lang_steinberg_breve_pow_of_localRing {F m : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m]
    {r : ℕ} (hr : 0 < r) (π₀ : 𝒪[F]) (hπ₀ : Irreducible π₀)
    (A : GL m 𝒪[Breve F]) :
    ∃ X : GL m 𝒪[Breve F], X⁻¹ * map (((breveFrobeniusIntegerEquiv F).toRingEquiv ^ r :
      𝒪[Breve F] ≃+* 𝒪[Breve F]).toRingHom) X = A := by
  have h1 : Algebra.IsAlgebraic 𝓀[F] 𝓀[Breve F] := isAlgebraic_residueField_breve
  have h2 : IsAlgClosed 𝓀[Breve F] := isAlgClosed_residueField_breve
  let fB : Breve F →+* Breve F :=
    ((TauCeti.MaxUnramifiedCompletion.frobenius F).toRingEquiv ^ r : Breve F ≃+* Breve F).toRingHom
  let fO : 𝒪[Breve F] →+* 𝒪[Breve F] :=
    ((breveFrobeniusIntegerEquiv F).toRingEquiv ^ r : 𝒪[Breve F] ≃+* 𝒪[Breve F]).toRingHom
  exact lang_steinberg_complete_dvr (B := Breve F) (𝔽 := 𝓀[F]) hr fB
    (continuous_breveFrobenius_pow F r) fO (coe_breveFrobenius_pow F r)
    (residue_breveFrobenius_pow F r) (algebraMap 𝒪[F] 𝒪[Breve F] π₀)
    (Subtype.coe_injective.ne (Irreducible.algebraMap_integer_breve hπ₀).ne_zero)
    (maximalIdeal_breve_eq_span hπ₀) (algEquiv_pow_commutes (breveFrobeniusIntegerEquiv F) r π₀) A

/-- **Iterated Lang–Steinberg surjectivity over `𝒪[Breve F]`**: for any nonarchimedean local
field `F`, `r > 0`, and finite `m`, every `A : GL m 𝒪[Breve F]` splits as
`X⁻¹ * map (((breveFrobeniusIntegerEquiv F).toRingEquiv ^ r).toRingHom) X`. -/
theorem lang_steinberg_breve_pow {F m : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] {r : ℕ} (hr : 0 < r)
    (A : GL m 𝒪[Breve F]) :
    ∃ X : GL m 𝒪[Breve F], X⁻¹ * map (((breveFrobeniusIntegerEquiv F).toRingEquiv ^ r :
      𝒪[Breve F] ≃+* 𝒪[Breve F]).toRingHom) X = A := by
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[F])
  exact lang_steinberg_breve_pow_of_localRing hr π₀ hπ₀ A

/-- Lang–Steinberg surjectivity over `𝒪[Breve F]` (`r = 1`). -/
theorem lang_steinberg_breve {F m : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m] (A : GL m 𝒪[Breve F]) :
    ∃ X : GL m 𝒪[Breve F], X⁻¹ * map (breveFrobeniusIntegerEquiv F).toRingHom X = A := by
  simpa using lang_steinberg_breve_pow (r := 1) one_pos A

/-- Iterated contragredient Lang–Steinberg surjectivity over `𝒪[Breve F]` (`r > 0`). -/
theorem lang_steinberg_breve_mul_inv_pow {F m : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m]
    {r : ℕ} (hr : 0 < r) (A : GL m 𝒪[Breve F]) :
    ∃ Y : GL m 𝒪[Breve F], Y * (map (((breveFrobeniusIntegerEquiv F).toRingEquiv ^ r :
      𝒪[Breve F] ≃+* 𝒪[Breve F]).toRingHom) Y)⁻¹ = A := by
  obtain ⟨X, hX⟩ := lang_steinberg_breve_pow hr A; exact ⟨X⁻¹, by simpa [map_inv] using hX⟩

/-- Contragredient Lang–Steinberg surjectivity over `𝒪[Breve F]` (`r = 1`). -/
theorem lang_steinberg_breve_mul_inv {F m : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype m] [DecidableEq m]
    (A : GL m 𝒪[Breve F]) :
    ∃ Y : GL m 𝒪[Breve F], Y * (map (breveFrobeniusIntegerEquiv F).toRingHom Y)⁻¹ = A := by
  simpa using lang_steinberg_breve_mul_inv_pow (r := 1) one_pos A

end BreveLangSteinberg

end Matrix.GeneralLinearGroup
