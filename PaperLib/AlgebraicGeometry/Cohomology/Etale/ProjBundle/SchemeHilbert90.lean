/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LerayComparison.EdgeMap
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LerayComparison.SliceLocalization
public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import PaperLib.AlgebraicGeometry.Picard.Affine
public import PaperLib.AlgebraicGeometry.Picard.Cech
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
import TauCeti.CategoryTheory.Abelian.RightDerived
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Comparison
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.LongExactSequence
import TauCeti.CategoryTheory.Sites.Units
import TauCeti.Topology.Sheaves.Cech.LocallyZero
import TauCeti.Topology.Sheaves.Cech.Skyscraper
import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Godement
import TauCeti.Topology.Sheaves.InjectiveImage
/-! # Scheme Hilbert 90, Small-Étale Leray Five-Term Sequence, and Generic-Point Acyclicity -/
public section
noncomputable section
open CategoryTheory Limits Opposite Abelian AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry PaperLib.AlgebraicGeometry.Cohomology
open scoped _root_.AlgebraicGeometry.Scheme TensorProduct
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
private abbrev crHom := @CommRingCat.ofHom.{u}
private abbrev abHom := @AddCommGrpCat.ofHom.{u}
private abbrev abExt := @AddCommGrpCat.hom_ext.{u}
private abbrev ccApp := @ConcreteCategory.comp_apply
private abbrev ccHom := @ConcreteCategory.congr_hom
private abbrev Ab := AddCommGrpCat.{u}
private abbrev grpSh := @abelianSheafToGrpSheaf
private abbrev grpEq := @abelianSheafToGrpSheafObjEquiv
private abbrev hMk := @MorphismProperty.Over.homMk
private abbrev etMk := @Scheme.Etale.mk
private abbrev slRes := @smallEtaleSliceRestrict.{u}
private abbrev slObj := @smallEtaleSliceRestrict_obj_obj.{u}
private abbrev injSeq := @TauCeti.injectiveCokernelSequence
private abbrev injSeqSE := @TauCeti.injectiveCokernelSequence_shortExact
private abbrev čCoh (X : TopCat.{u}) := TauCeti.Topology.cechCohomology X AddCommGrpCat.{u}
private abbrev sH := @Sheaf.H.map
private abbrev sδ := @Sheaf.H.δ
private abbrev sLE := @Sheaf.H.lerayEdge
private abbrev cSq := @ShortComplex.cokernelSequence
/-! ### 1. Faithfully Flat 1-Cocycle Descent and `R¹ ε_{X,*} 𝔾_m = 0` -/
section FaithfullyFlatCocycle
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
private def cocP12 : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B) :=
  Algebra.TensorProduct.map (AlgHom.id R B) Algebra.TensorProduct.includeLeft
private def cocP23 : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B) := Algebra.TensorProduct.includeRight
private def cocP13 : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B) :=
  Algebra.TensorProduct.map (AlgHom.id R B) Algebra.TensorProduct.includeRight
private lemma lmul'_eq_one_of_cocycle {u : (B ⊗[R] B)ˣ}
    (hu : cocP12 (R := R) (u : B ⊗[R] B) * cocP23 (R := R) (u : B ⊗[R] B) =
      cocP13 (R := R) (u : B ⊗[R] B)) :
    Algebra.TensorProduct.lmul' R (S := B) (u : B ⊗[R] B) = 1 := by
  let μ := Algebra.TensorProduct.lmul' R (S := B)
  let μ₃ : B ⊗[R] (B ⊗[R] B) →ₐ[R] B := μ.comp (Algebra.TensorProduct.map (AlgHom.id R B) μ)
  have h12 : μ₃.comp (cocP12 (R := R)) = μ := by
    apply Algebra.TensorProduct.ext <;> ext x <;> simp [μ₃, μ, cocP12]
  have h23 : μ₃.comp (cocP23 (R := R)) = μ := by
    apply Algebra.TensorProduct.ext <;> ext x <;> simp [μ₃, μ, cocP23]
  have h13 : μ₃.comp (cocP13 (R := R)) = μ := by
    apply Algebra.TensorProduct.ext <;> ext x <;> simp [μ₃, μ, cocP13]
  have hsq : μ (u : B ⊗[R] B) * μ (u : B ⊗[R] B) = μ (u : B ⊗[R] B) := by
    have h := congrArg μ₃ hu; rw [map_mul] at h
    simpa only [← AlgHom.comp_apply, h12, h23, h13] using h
  exact (u.isUnit.map μ.toRingHom).mul_left_cancel (hsq.trans (mul_one _).symm)
private theorem exists_notMem_and_cocycle_trivial [Module.FaithfullyFlat R B] (u : (B ⊗[R] B)ˣ)
    (hu : cocP12 (R := R) (u : B ⊗[R] B) * cocP23 (R := R) (u : B ⊗[R] B) =
      cocP13 (R := R) (u : B ⊗[R] B))
    (𝔭 : PrimeSpectrum R) :
    ∃ (f : R) (_ : f ∉ 𝔭.asIdeal) (m : B),
      (1 : B) ⊗ₜ[R] m = (u : B ⊗[R] B) * (m ⊗ₜ[R] (1 : B)) ∧
        ∃ c : B, c * m = algebraMap R B f := by
  let μ := Algebra.TensorProduct.lmul' R (S := B)
  let θ : B →ₗ[R] B ⊗[R] B := (LinearMap.mulLeft R (u : B ⊗[R] B)).comp
    (Algebra.TensorProduct.includeLeft (R := R) (A := B)).toLinearMap
  have hθ_counit (b : B) : μ (θ b) = b := by
    change μ ((u : B ⊗[R] B) * (b ⊗ₜ[R] (1 : B))) = b
    rw [map_mul, lmul'_eq_one_of_cocycle hu, one_mul]; simp [μ]
  let d : B →ₗ[R] B ⊗[R] B := θ - (Algebra.TensorProduct.includeRight (R := R) (A := B)).toLinearMap
  let M : Submodule R B := LinearMap.ker d; let φM : B ⊗[R] M →ₗ[B] B :=
    { toFun z := μ (M.subtype.lTensor B z), map_add' _ _ := by simp
      map_smul' b z := by
        simp only [RingHom.id_apply, smul_eq_mul]
        induction z using TensorProduct.inductionOn with
        | tmul a m => simp [TensorProduct.smul_tmul', mul_assoc, μ]
        | add _ _ ih₁ ih₂ => simp [smul_add, map_add, mul_add, ih₁, ih₂] }
  have hθ_φM (z : B ⊗[R] M) : θ (φM z) = M.subtype.lTensor B z := by
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      have hm : θ (m : B) = (1 : B) ⊗ₜ[R] (m : B) := sub_eq_zero.mp m.2
      change (u : B ⊗[R] B) * ((a * (m : B)) ⊗ₜ[R] (1 : B)) = a ⊗ₜ[R] (m : B)
      calc (u : B ⊗[R] B) * ((a * (m : B)) ⊗ₜ[R] (1 : B))
          = (a ⊗ₜ[R] (1 : B)) * ((u : B ⊗[R] B) * ((m : B) ⊗ₜ[R] (1 : B))) := by
              rw [← mul_assoc, mul_comm (a ⊗ₜ[R] (1 : B)), mul_assoc,
                Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        _ = (a ⊗ₜ[R] (1 : B)) * ((1 : B) ⊗ₜ[R] (m : B)) := congrArg ((a ⊗ₜ[R] (1 : B)) * ·) hm
        _ = a ⊗ₜ[R] (m : B) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have hφM_bij : Function.Bijective φM := by
    refine ⟨fun _ _ h ↦ Module.Flat.lTensor_preserves_injective_linearMap M.subtype
      Subtype.val_injective (by rw [← hθ_φM, ← hθ_φM, h]), fun b ↦ ?_⟩
    have hd_lT (y : B ⊗[R] B) : d.lTensor B y =
        cocP23 (R := R) (u : B ⊗[R] B) * cocP12 (R := R) y - cocP13 (R := R) y := by
      induction y using TensorProduct.inductionOn with
      | tmul a c =>
        change a ⊗ₜ[R] ((u : B ⊗[R] B) * (c ⊗ₜ[R] (1 : B)) - (1 : B) ⊗ₜ[R] c) = _
        rw [TensorProduct.tmul_sub]; congr 1
        change a ⊗ₜ[R] ((u : B ⊗[R] B) * (c ⊗ₜ[R] (1 : B))) =
          ((1 : B) ⊗ₜ[R] (u : B ⊗[R] B)) * (a ⊗ₜ[R] (c ⊗ₜ[R] (1 : B)))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add _ _ ih₁ ih₂ => simp only [map_add, mul_add, ih₁, ih₂]; abel
    have h0 : d.lTensor B (θ b) = 0 := by
      rw [hd_lT, sub_eq_zero]
      change cocP23 (R := R) (u : B ⊗[R] B) * cocP12 (R := R) ((u : B ⊗[R] B) * (b ⊗ₜ[R] (1 : B))) =
        cocP13 (R := R) ((u : B ⊗[R] B) * (b ⊗ₜ[R] (1 : B))); rw [map_mul, map_mul, ← hu]
      change cocP23 (R := R) (u : B ⊗[R] B) * (cocP12 (R := R) (u : B ⊗[R] B) *
          (b ⊗ₜ[R] ((1 : B) ⊗ₜ[R] (1 : B)))) = cocP12 (R := R) (u : B ⊗[R] B) *
          cocP23 (R := R) (u : B ⊗[R] B) * (b ⊗ₜ[R] ((1 : B) ⊗ₜ[R] (1 : B))); ring
    obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map d) (θ b)).mp h0
    exact ⟨z, (Function.LeftInverse.injective hθ_counit) ((hθ_φM z).trans hz)⟩
  let eM : B ⊗[R] M ≃ₗ[B] B := LinearEquiv.ofBijective φM hφM_bij
  obtain ⟨z₁, hz₁⟩ := hφM_bij.2 (1 : B)
  have hgen (z : B ⊗[R] M) : ∃ (n : ℕ) (bs : Fin n → B) (ms : Fin n → M),
      φM z = ∑ i, bs i * (ms i : B) := by
    induction z using TensorProduct.inductionOn with
    | tmul b m => exact ⟨1, fun _ ↦ b, fun _ ↦ m, by simp [φM, μ]⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨n₁, b₁, m₁, h₁⟩ := ih₁; obtain ⟨n₂, b₂, m₂, h₂⟩ := ih₂
      exact ⟨n₁ + n₂, Fin.append b₁ b₂, Fin.append m₁ m₂, by
        rw [map_add, h₁, h₂, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
  obtain ⟨n, bs, ms, hbm⟩ := hgen z₁; have hsum1 : ∑ i : Fin n, bs i * (ms i : B) = 1 :=
    hbm.symm.trans hz₁
  obtain ⟨𝔮, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := B) 𝔭
  have _ : 𝔮.asIdeal.LiesOver 𝔭.asIdeal :=
    ⟨by rw [Ideal.under_def]; exact congrArg PrimeSpectrum.asIdeal hq.symm⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin n, (ms j : B) ∉ 𝔮.asIdeal := by
    by_contra! hall; exact 𝔮.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hsum1 ▸ 𝔮.asIdeal.sum_mem fun i _ ↦ 𝔮.asIdeal.mul_mem_left (bs i) (hall i)))
  let Rₚ := Localization.AtPrime 𝔭.asIdeal; let Bq := Localization.AtPrime 𝔮.asIdeal
  have hmap : 𝔭.asIdeal.primeCompl ≤ 𝔮.asIdeal.primeCompl.comap (algebraMap R B) :=
    fun _ hx hmem ↦ hx (by rw [← congrArg PrimeSpectrum.asIdeal hq]; exact hmem)
  let mapLocal : Rₚ →+* Bq := IsLocalization.map (M := 𝔭.asIdeal.primeCompl)
    (T := 𝔮.asIdeal.primeCompl) Bq (algebraMap R B) hmap
  let _ : Algebra Rₚ Bq := mapLocal.toAlgebra
  have _ : IsScalarTower R Rₚ Bq := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R Bq r = mapLocal (algebraMap R Rₚ r)
    rw [IsScalarTower.algebraMap_apply R B Bq r]
    exact (IsLocalization.map_eq (S := Rₚ) (Q := Bq) hmap r).symm
  have _ : Module.FaithfullyFlat Rₚ Bq := inferInstance; let g : Rₚ →ₗ[Rₚ] Rₚ ⊗[R] M :=
    { toFun r := r ⊗ₜ[R] ms j, map_add' r₁ r₂ := TensorProduct.add_tmul r₁ r₂ (ms j)
      map_smul' _ _ := by simp [TensorProduct.smul_tmul'] }
  have hg_surj : Function.Surjective g := by
    rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective Rₚ Bq g]
    let e₁ := TensorProduct.AlgebraTensorModule.cancelBaseChange R Rₚ Bq Bq M
    let e₂ := (TensorProduct.AlgebraTensorModule.cancelBaseChange R B Bq Bq M).symm
    let eC := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Bq Bq) eM
    let eR := TensorProduct.AlgebraTensorModule.rid B Bq Bq
    let E : Bq ⊗[Rₚ] (Rₚ ⊗[R] M) ≃ₗ[Bq] Bq := e₁ ≪≫ₗ e₂ ≪≫ₗ eC ≪≫ₗ eR
    have hE (b : Bq) : E (g.lTensor Bq (b ⊗ₜ[Rₚ] (1 : Rₚ))) = b * algebraMap B Bq (ms j : B) := by
      have h1 : e₁ (b ⊗ₜ[Rₚ] ((1 : Rₚ) ⊗ₜ[R] ms j)) = b ⊗ₜ[R] ms j := by simp [e₁]
      have h2 : e₂ (b ⊗ₜ[R] ms j) = b ⊗ₜ[B] ((1 : B) ⊗ₜ[R] ms j) := e₂.symm.injective (by simp [e₂])
      have h3 : eC (b ⊗ₜ[B] ((1 : B) ⊗ₜ[R] ms j)) = b ⊗ₜ[B] (ms j : B) := by
        change b ⊗ₜ[B] φM ((1 : B) ⊗ₜ[R] ms j) = _; simp [φM, μ]
      change eR (eC (e₂ (e₁ (b ⊗ₜ[Rₚ] ((1 : Rₚ) ⊗ₜ[R] ms j))))) = _
      rw [h1, h2, h3, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]
    obtain ⟨u_j, hu_j⟩ := IsLocalization.map_units Bq (⟨(ms j : B), hj⟩ : 𝔮.asIdeal.primeCompl)
    exact fun w ↦ ⟨(E w * (↑u_j⁻¹ : Bq)) ⊗ₜ[Rₚ] (1 : Rₚ), E.injective <| by
      rw [hE, ← hu_j, mul_assoc, Units.inv_mul, mul_one]⟩
  have hrel (i : Fin n) :
      ∃ (t : R) (_ : t ∉ 𝔭.asIdeal) (a : R), t • (ms i : B) = a • (ms j : B) := by
    obtain ⟨x, hx⟩ := hg_surj ((1 : Rₚ) ⊗ₜ[R] ms i)
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj 𝔭.asIdeal.primeCompl x
    have hsm : (algebraMap R Rₚ (s : R) * x) ⊗ₜ[R] ms j = algebraMap R Rₚ (s : R) ⊗ₜ[R] ms i := by
      have h1 : algebraMap R Rₚ (s : R) • (x ⊗ₜ[R] ms j) =
          algebraMap R Rₚ (s : R) • ((1 : Rₚ) ⊗ₜ[R] ms i) := congrArg _ hx
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h1
    rw [mul_comm, hxs] at hsm; have heq : (1 : Localization 𝔭.asIdeal.primeCompl) ⊗ₜ[R] (a • ms j) =
        (1 : Localization 𝔭.asIdeal.primeCompl) ⊗ₜ[R] ((s : R) • ms i) := by
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, Algebra.smul_def,
        Algebra.smul_def, mul_one, mul_one]; exact hsm
    have hmk : LocalizedModule.mk (a • ms j) (1 : 𝔭.asIdeal.primeCompl) =
        LocalizedModule.mk ((s : R) • ms i) (1 : 𝔭.asIdeal.primeCompl) := by
      simpa only [LocalizedModule.equivTensorProduct_symm_apply_tmul_one] using
        congrArg (LocalizedModule.equivTensorProduct 𝔭.asIdeal.primeCompl M).symm heq
    obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp hmk; simp only [one_smul] at ht
    exact ⟨(t : R) * (s : R), 𝔭.asIdeal.primeCompl.mul_mem t.2 s.2, (t : R) * a, by
      simpa only [Submonoid.smul_def, Submodule.coe_smul, mul_smul] using
        congrArg Subtype.val ht.symm⟩
  choose ts hts ta hta using hrel; let f : R := ∏ i : Fin n, ts i
  let r : Fin n → R := fun i ↦ (∏ k ∈ Finset.univ.erase i, ts k) * ta i
  have hfr (i : Fin n) : f • (ms i : B) = r i • (ms j : B) := by
    dsimp only [f, r]
    rw [← Finset.prod_erase_mul Finset.univ ts (Finset.mem_univ i), mul_smul, hta i, ← mul_smul]
  refine ⟨f, Submonoid.prod_mem 𝔭.asIdeal.primeCompl fun i _ ↦ hts i, (ms j : B),
    (sub_eq_zero.mp (ms j).2).symm, ∑ i : Fin n, bs i * algebraMap R B (r i), ?_⟩
  calc _ = ∑ i : Fin n, algebraMap R B f * (bs i * (ms i : B)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, ← Algebra.smul_def, ← hfr i, Algebra.smul_def]; ring
    _ = algebraMap R B f := by rw [← Finset.mul_sum, hsum1, mul_one]
end FaithfullyFlatCocycle
section SmallEtaleTorsorDescent
private lemma isLocalization_away_pi_single {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)]
    (k : Fin n) :
    let _ : Algebra (∀ i, A i) (A k) := (Pi.evalRingHom A k).toAlgebra
    IsLocalization.Away (Pi.single k (1 : A k) : ∀ i, A i) (A k) := by
  classical
  let _ : Algebra (∀ i, A i) (A k) := (Pi.evalRingHom A k).toAlgebra
  refine IsLocalization.Away.mk (Pi.single k (1 : A k)) (by simp [algebraMap])
    (fun z ↦ ⟨0, Pi.single k z, by simp [algebraMap]⟩) fun x y hxy ↦ ⟨1, ?_⟩
  ext i; by_cases hi : i = k
  · subst hi; simpa [algebraMap] using hxy
  · simp [Pi.single_eq_of_ne hi]
private lemma subsingleton_sheaf_of_isEmpty {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type u)) (U : S.Etale) (hU : IsEmpty U.left) :
    Subsingleton (F.obj.obj (op U)) := by
  have hbot : (⊥ : Sieve U) ∈ S.smallEtaleTopology U := by
    have h0 : Sieve.ofArrows (Y := fun i : PEmpty.{u + 1} ↦ PEmpty.elim i)
        (fun i : PEmpty.{u + 1} ↦ PEmpty.elim i) = (⊥ : Sieve U) := by
      ext V f; simp only [Sieve.bot_apply, iff_false]
      rintro ⟨_, _, _, ⟨i⟩, _⟩; exact PEmpty.elim i
    rw [← h0, Scheme.ofArrows_mem_smallEtaleTopology_iff]; ext x; exact (hU.false x).elim
  exact ⟨fun _ _ ↦ (((isSheaf_iff_isSheaf_of_type _ _).mp F.property).isSeparated
    ⊥ hbot).ext fun _ _ hf ↦ False.elim hf⟩
private lemma exists_section_spec_pi {R : Type u} [CommRing R]
    (F : Sheaf (Spec (.of R)).smallEtaleTopology (Type u))
    {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)]
    (α : ∀ i, CommRingCat.of R ⟶ CommRingCat.of (A i)) [∀ i, Etale (Spec.map (α i))]
    (s : ∀ i, F.obj.obj (op (Scheme.Etale.mk (Spec.map (α i))))) :
    let φ : CommRingCat.of R ⟶ CommRingCat.of (∀ i : Fin n, A i) :=
      CommRingCat.ofHom (RingHom.pi fun i ↦ (α i).hom)
    ∃ (_ : Etale (Spec.map φ)), Nonempty (F.obj.obj (op (Scheme.Etale.mk (Spec.map φ)))) := by
  classical
  let B := ∀ i : Fin n, A i
  let φ : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom (RingHom.pi fun i ↦ (α i).hom)
  let π (i : Fin n) : CommRingCat.of B ⟶ CommRingCat.of (A i) :=
    CommRingCat.ofHom (Pi.evalRingHom A i)
  have hcomp (i : Fin n) : Spec.map (π i) ≫ Spec.map φ = Spec.map (α i) := by
    rw [← Spec.map_comp]; rfl
  have hopen (i : Fin n) : IsOpenImmersion (Spec.map (π i)) := by
    let _ : Algebra B (A i) := (Pi.evalRingHom A i).toAlgebra
    have _ := isLocalization_away_pi_single A i
    exact IsOpenImmersion.of_isLocalization (Pi.single i (1 : A i) : B)
  have hrange (i : Fin n) : Set.range (Spec.map (π i)) =
      (PrimeSpectrum.basicOpen (Pi.single i (1 : A i) : B) : Set (PrimeSpectrum B)) := by
    let _ : Algebra B (A i) := (Pi.evalRingHom A i).toAlgebra
    have _ := isLocalization_away_pi_single A i
    exact PrimeSpectrum.localization_away_comap_range (A i) (Pi.single i (1 : A i) : B)
  have hcov : ⋃ i : Fin n, Set.range (Spec.map (π i)) = Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hsum1 : ∑ i : Fin n, (Pi.single i (1 : A i) : B) = 1 := by ext j; simp [Finset.sum_apply]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (Pi.single i (1 : A i) : B) ∉ p.asIdeal := by
      by_contra! hall; exact p.isPrime.ne_top
        ((Ideal.eq_top_iff_one _).mpr (hsum1 ▸ p.asIdeal.sum_mem fun i _ ↦ hall i))
    exact ⟨i, (hrange i).symm ▸ hi⟩
  have het : Etale (Spec.map φ) := by
    let _ (i : Fin n) : Algebra R (A i) := (α i).hom.toAlgebra
    have _ (i : Fin n) : Algebra.Etale R (A i) :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance)
    have hpi : Algebra.Etale R B := inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hpi)
  refine ⟨het, ?_⟩
  let U : (Spec (.of R)).Etale := Scheme.Etale.mk (Spec.map φ)
  let V (i : Fin n) : (Spec (.of R)).Etale := Scheme.Etale.mk (Spec.map (α i))
  let g (i : Fin n) : V i ⟶ U := MorphismProperty.Over.homMk (Spec.map (π i)) (hcomp i)
  have hSmem : Sieve.ofArrows V g ∈ (Spec (.of R)).smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    change ⋃ i : Fin n, Set.range (Spec.map (π i)) = Set.univ; exact hcov
  have hpres := (Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate (Presieve.ofArrows V g)).mpr
      (((isSheaf_iff_isSheaf_of_type _ _).mp F.property) (Sieve.ofArrows V g) hSmem))
  obtain ⟨t, -, -⟩ := hpres s fun i₁ i₂ Z h₁ h₂ hcomm ↦ by
    by_cases heq : i₁ = i₂
    · subst heq; have _ := hopen i₁
      have _ : Mono (g i₁).left := inferInstanceAs (Mono (Spec.map (π i₁)))
      rw [(Scheme.Etale.forget _).map_injective (Over.OverMorphism.ext
        ((cancel_mono (g i₁).left).mp (congrArg (fun k ↦ k.left) hcomm)))]
    · have hemp : IsEmpty Z.left := ⟨fun z ↦ by
        have hL : (h₁ ≫ g i₁).left z = (h₂ ≫ g i₂).left z :=
          congrArg (fun k : Z ⟶ U ↦ k.left z) hcomm
        have h1 : (h₁ ≫ g i₁).left z ∈ Set.range (Spec.map (π i₁)) := ⟨h₁.left z, rfl⟩
        have h2 : (h₁ ≫ g i₁).left z ∈ Set.range (Spec.map (π i₂)) := hL ▸ ⟨h₂.left z, rfl⟩
        rw [hrange i₁] at h1; rw [hrange i₂] at h2
        have hmul0 : (Pi.single i₁ (1 : A i₁) : B) * (Pi.single i₂ (1 : A i₂) : B) = 0 := by
          ext k; by_cases hk : k = i₁
          · subst hk; simp [Pi.single_eq_of_ne heq]
          · simp [Pi.single_eq_of_ne hk]
        have hmem0 : (0 : B) ∈ ((h₁ ≫ g i₁).left z).asIdeal := Ideal.zero_mem _
        rw [← hmul0] at hmem0; exact (((h₁ ≫ g i₁).left z).isPrime.mem_or_mem hmem0).elim h1 h2⟩
      exact @Subsingleton.elim _ (subsingleton_sheaf_of_isEmpty F Z hemp) _ _
  exact ⟨t⟩
private def smallEtaleGmUnitEquiv {S : Scheme.{u}} (U : S.Etale) :
    ((grpSh S.smallEtaleTopology).obj S.smallEtaleGm).obj.obj (op U) ≃* Γ(U.left, ⊤)ˣ :=
  (grpEq S.smallEtaleGm (op U)).symm.trans
    (show Multiplicative (S.smallEtaleGm.obj.obj (op U)) ≃* Γ(U.left, ⊤)ˣ from
      { toFun x := (x.toAdd : Additive Γ(U.left, ⊤)ˣ).toMul
        invFun u := .ofAdd (Additive.ofMul u : Additive Γ(U.left, ⊤)ˣ)
        left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl })
private def specGmEquiv {S : Scheme.{u}} {A : Type u} [CommRing A] {h : Spec (.of A) ⟶ S}
    [Etale h] : ((grpSh S.smallEtaleTopology).obj S.smallEtaleGm).obj.obj (op (etMk h)) ≃* Aˣ :=
  (smallEtaleGmUnitEquiv (etMk h)).trans
    (Units.mapEquiv (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.toMulEquiv)
private lemma smallEtaleGmUnitEquiv_map {S : Scheme.{u}} {U V : S.Etale} (f : V ⟶ U)
    (g : ((grpSh S.smallEtaleTopology).obj S.smallEtaleGm).obj.obj (op U)) :
    smallEtaleGmUnitEquiv V (((grpSh S.smallEtaleTopology).obj S.smallEtaleGm).obj.map f.op g) =
      Units.map f.left.appTop.hom.toMonoidHom (smallEtaleGmUnitEquiv U g) := by
  obtain ⟨g₀, rfl⟩ := (grpEq S.smallEtaleGm (op U)).surjective g
  rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
  simp only [smallEtaleGmUnitEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  apply Units.ext; rfl
private lemma specGmEquiv_map {S : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    {hA : Spec (.of A) ⟶ S} {hB : Spec (.of B) ⟶ S} [Etale hA] [Etale hB]
    (q : CommRingCat.of A ⟶ CommRingCat.of B) (f : (etMk hB : S.Etale) ⟶ etMk hA)
    (hf : f.left = Spec.map q)
    (g : ((grpSh S.smallEtaleTopology).obj S.smallEtaleGm).obj.obj (op (etMk hA))) :
    (specGmEquiv (((grpSh S.smallEtaleTopology).obj S.smallEtaleGm).obj.map f.op g) : B) =
      q.hom (specGmEquiv g : A) := by
  have hsq : (Spec.map q).appTop ≫ (Scheme.ΓSpecIso (.of B)).hom =
      (Scheme.ΓSpecIso (.of A)).hom ≫ q := by
    rw [← cancel_epi (Scheme.ΓSpecIso (.of A)).inv, Iso.inv_hom_id_assoc,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have hm := congrArg Units.val (smallEtaleGmUnitEquiv_map f g)
  change (Scheme.ΓSpecIso (.of B)).hom.hom (smallEtaleGmUnitEquiv (etMk hB) _).1 =
    q.hom ((Scheme.ΓSpecIso (.of A)).hom.hom (smallEtaleGmUnitEquiv (etMk hA) g).1)
  rw [hm]; change ((f.left.appTop ≫ (Scheme.ΓSpecIso (.of B)).hom).hom _) =
    (((Scheme.ΓSpecIso (.of A)).hom ≫ q).hom _); rw [hf]
  exact congrArg (fun k : Γ(Spec (.of A), ⊤) ⟶ CommRingCat.of B ↦
    k.hom (smallEtaleGmUnitEquiv (etMk hA) g).1) hsq
private theorem exists_basicOpen_section_of_faithfullyFlat_section {R B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
    (P : Sheaf.Torsor ((grpSh (Spec (.of R)).smallEtaleTopology).obj (Spec (.of R)).smallEtaleGm))
    (x : Spec (.of R)) [hetB : Etale (Spec.map (crHom (algebraMap R B)))]
    (sB : P.sheaf.obj.obj (op (etMk (Spec.map (crHom (algebraMap R B))))))
    (hsurjB : Function.Surjective (Spec.map (crHom (algebraMap R B)))) :
    ∃ (f : R) (_ : f ∉ x.asIdeal)
      (_ : Etale (Spec.map (crHom (algebraMap R (Localization.Away f))))),
      Nonempty (P.sheaf.obj.obj (op (etMk (Spec.map (crHom
        (algebraMap R (Localization.Away f))))))) := by
  let S := Spec (.of R); let φ : CommRingCat.of R ⟶ .of B := crHom (algebraMap R B)
  let UB : S.Etale := etMk (Spec.map φ)
  let φ₂ : CommRingCat.of R ⟶ .of (B ⊗[R] B) := crHom (algebraMap R (B ⊗[R] B))
  let ι₁ : CommRingCat.of B ⟶ .of (B ⊗[R] B) := crHom Algebra.TensorProduct.includeLeftRingHom
  let ι₂ : CommRingCat.of B ⟶ .of (B ⊗[R] B) :=
    crHom (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := B)).toRingHom
  have hι₁ : Spec.map ι₁ ≫ Spec.map φ = Spec.map φ₂ := by rw [← Spec.map_comp]; rfl
  have hι₂ : Spec.map ι₂ ≫ Spec.map φ = Spec.map φ₂ := by
    rw [← Spec.map_comp]; apply congrArg Spec.map; ext r
    change (1 : B) ⊗ₜ[R] algebraMap R B r = algebraMap R (B ⊗[R] B) r
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
    exact (Algebra.algebraMap_eq_smul_one r).symm
  let ePB := pullbackSpecIso R B B; have het₂ : Etale (Spec.map φ₂) := by
    have hfac : ePB.inv ≫ pullback.fst (Spec.map φ) (Spec.map φ) ≫ Spec.map φ = Spec.map φ₂ := by
      rw [← Category.assoc, pullbackSpecIso_inv_fst]; exact hι₁
    rw [← hfac]; infer_instance
  let U₂ : S.Etale := etMk (Spec.map φ₂)
  let p₁ : U₂ ⟶ UB := hMk (Spec.map ι₁) hι₁; let p₂ : U₂ ⟶ UB := hMk (Spec.map ι₂) hι₂
  let G := (grpSh S.smallEtaleTopology).obj S.smallEtaleGm
  obtain ⟨gU, hgU⟩ := MulAction.exists_smul_eq (G.obj.obj (op U₂))
    (P.sheaf.obj.map p₁.op sB) (P.sheaf.obj.map p₂.op sB)
  let u : (B ⊗[R] B)ˣ := specGmEquiv gU; let B₃ := B ⊗[R] (B ⊗[R] B)
  let φ₃ : CommRingCat.of R ⟶ .of B₃ := crHom (algebraMap R B₃)
  let q₁₂ : CommRingCat.of (B ⊗[R] B) ⟶ .of B₃ := crHom (cocP12 (R := R)).toRingHom
  let q₂₃ : CommRingCat.of (B ⊗[R] B) ⟶ .of B₃ := crHom (cocP23 (R := R)).toRingHom
  let q₁₃ : CommRingCat.of (B ⊗[R] B) ⟶ .of B₃ := crHom (cocP13 (R := R)).toRingHom
  have hq (q : B ⊗[R] B →ₐ[R] B₃) : Spec.map (crHom q.toRingHom) ≫ Spec.map φ₂ = Spec.map φ₃ := by
    rw [← Spec.map_comp]; apply congrArg Spec.map; ext r; simp [φ₂, φ₃]
  let ePB₃ := pullbackSpecIso R B (B ⊗[R] B); have het₃ : Etale (Spec.map φ₃) := by
    have hfac : ePB₃.inv ≫ pullback.snd (Spec.map φ) (Spec.map φ₂) ≫ Spec.map φ₂ = Spec.map φ₃ := by
      rw [← Category.assoc, pullbackSpecIso_inv_snd]; exact hq (cocP23 (R := R))
    rw [← hfac]; infer_instance
  let U₃ : S.Etale := etMk (Spec.map φ₃)
  let m₁₂ : U₃ ⟶ U₂ := hMk (Spec.map q₁₂) (hq _); let m₂₃ : U₃ ⟶ U₂ := hMk (Spec.map q₂₃) (hq _)
  let m₁₃ : U₃ ⟶ U₂ := hMk (Spec.map q₁₃) (hq _)
  have mkEq {f₁ f₂ : U₃ ⟶ UB} (h : f₁.left = f₂.left) : f₁ = f₂ :=
    (Scheme.Etale.forget _).map_injective (Over.OverMorphism.ext h)
  have hm1 : m₁₂ ≫ p₁ = m₁₃ ≫ p₁ := mkEq (by
    change Spec.map q₁₂ ≫ Spec.map ι₁ = Spec.map q₁₃ ≫ Spec.map ι₁
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (by ext b; simp [q₁₂, q₁₃, ι₁, cocP12, cocP13]))
  have hm2 : m₁₂ ≫ p₂ = m₂₃ ≫ p₁ := mkEq (by
    change Spec.map q₁₂ ≫ Spec.map ι₂ = Spec.map q₂₃ ≫ Spec.map ι₁
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (by ext b; simp [q₁₂, q₂₃, ι₁, ι₂, cocP12, cocP23]))
  have hm3 : m₂₃ ≫ p₂ = m₁₃ ≫ p₂ := mkEq (by
    change Spec.map q₂₃ ≫ Spec.map ι₂ = Spec.map q₁₃ ≫ Spec.map ι₂
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (by ext b; simp [q₂₃, q₁₃, ι₂, cocP23, cocP13]))
  have hmap {A₀ B₀ : S.Etale} (f₀ : A₀ ⟶ B₀) (h₀ : B₀ ⟶ UB) :
      P.sheaf.obj.map f₀.op (P.sheaf.obj.map h₀.op sB) = P.sheaf.obj.map (f₀ ≫ h₀).op sB := by
    rw [op_comp, Functor.map_comp]; rfl
  have hcoc_grp : G.obj.map m₂₃.op gU * G.obj.map m₁₂.op gU = G.obj.map m₁₃.op gU := by
    apply P.smul_left_injective (P.sheaf.obj.map (m₁₃ ≫ p₁).op sB); dsimp only; rw [mul_smul]
    have h12 := congrArg (P.sheaf.obj.map m₁₂.op) hgU
    have h23 := congrArg (P.sheaf.obj.map m₂₃.op) hgU
    have h13 := congrArg (P.sheaf.obj.map m₁₃.op) hgU; rw [P.map_smul, hmap, hmap] at h12 h23 h13
    conv_lhs => rw [← hm1, h12, hm2, h23, hm3, ← h13]
  have hu_coc : cocP12 (R := R) (u : B ⊗[R] B) * cocP23 (R := R) (u : B ⊗[R] B) =
      cocP13 (R := R) (u : B ⊗[R] B) := by
    have h := congrArg (fun z ↦ (specGmEquiv z : B₃)) hcoc_grp
    rw [map_mul, Units.val_mul, specGmEquiv_map q₂₃ m₂₃ rfl gU, specGmEquiv_map q₁₂ m₁₂ rfl gU,
      specGmEquiv_map q₁₃ m₁₃ rfl gU] at h; exact (mul_comm _ _).trans h
  obtain ⟨f, hf, m, hm_coc, c, hcm⟩ := exists_notMem_and_cocycle_trivial u hu_coc x
  let Rf := Localization.Away f; let Bf := Localization.Away (algebraMap R B f)
  let ιRf : CommRingCat.of R ⟶ .of Rf := crHom (algebraMap R Rf)
  have _ : IsOpenImmersion (Spec.map ιRf) := IsOpenImmersion.of_isLocalization f
  have hetRf : Etale (Spec.map ιRf) := inferInstance; refine ⟨f, hf, hetRf, ?_⟩
  let ιBf : CommRingCat.of B ⟶ .of Bf := crHom (algebraMap B Bf)
  let φf : CommRingCat.of Rf ⟶ .of Bf := crHom (IsLocalization.Away.map Rf Bf (algebraMap R B) f)
  have hsqf : ιRf ≫ φf = φ ≫ ιBf := by
    ext r
    change IsLocalization.Away.map Rf Bf (algebraMap R B) f (algebraMap R Rf r) =
      algebraMap B Bf (algebraMap R B r)
    simp only [IsLocalization.Away.map, IsLocalization.map_eq]
  have _ : IsOpenImmersion (Spec.map ιBf) := IsOpenImmersion.of_isLocalization (algebraMap R B f)
  have _ : Etale (Spec.map (φ ≫ ιBf)) := by rw [Spec.map_comp]; infer_instance
  let URf : S.Etale := etMk (Spec.map ιRf); let UBf : S.Etale := etMk (Spec.map (φ ≫ ιBf))
  let rB : UBf ⟶ UB := hMk (Spec.map ιBf) (by
    change Spec.map ιBf ≫ Spec.map φ = Spec.map (φ ≫ ιBf); rw [Spec.map_comp])
  let πf : UBf ⟶ URf := hMk (Spec.map φf) (by
    change Spec.map φf ≫ Spec.map ιRf = Spec.map (φ ≫ ιBf); rw [← Spec.map_comp, hsqf])
  obtain ⟨mU, hmU⟩ : IsUnit (algebraMap B Bf m) := by
    have hfU := IsLocalization.Away.algebraMap_isUnit (S := Bf) (algebraMap R B f)
    rw [← congrArg (algebraMap B Bf) hcm, map_mul] at hfU; exact isUnit_of_mul_isUnit_right hfU
  let mG : G.obj.obj (op UBf) := specGmEquiv.symm mU
  let s' : P.sheaf.obj.obj (op UBf) := mG⁻¹ • P.sheaf.obj.map rB.op sB
  have hsurj_πf : Set.range πf.left = Set.univ := by
    ext y; simp only [Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨zB, hzB⟩ := hsurjB (Spec.map ιRf y)
    have hfz : algebraMap R B f ∉ zB.asIdeal := by
      have hyf : Spec.map ιRf y ∈ Set.range (PrimeSpectrum.comap (algebraMap R Rf)) := ⟨y, rfl⟩
      rw [PrimeSpectrum.localization_away_comap_range Rf f] at hyf
      change f ∉ (Spec.map ιRf y).asIdeal at hyf
      rwa [← (congrArg PrimeSpectrum.asIdeal hzB : zB.asIdeal.comap φ.hom = _)] at hyf
    have hmem : zB ∈ Set.range (PrimeSpectrum.comap (algebraMap B Bf)) := by
      rw [PrimeSpectrum.localization_away_comap_range Bf (algebraMap R B f)]; exact hfz
    obtain ⟨w, hw⟩ := hmem; refine ⟨w, (Spec.map ιRf).isOpenEmbedding.injective ?_⟩
    have h1 := congrArg (fun k : Spec (.of Bf) ⟶ S ↦ k w)
      (show Spec.map φf ≫ Spec.map ιRf = Spec.map ιBf ≫ Spec.map φ by
        rw [← Spec.map_comp, hsqf, Spec.map_comp])
    exact h1.trans ((congrArg (Spec.map φ) hw).trans hzB)
  have hcov_πf : Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ UBf) (fun _ ↦ πf) ∈
      S.smallEtaleTopology URf := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]; ext y; simp [hsurj_πf]
  have hdesc {Z : S.Etale} (a b : Z ⟶ UBf) : P.sheaf.obj.map a.op s' = P.sheaf.obj.map b.op s' := by
    have habS : (a ≫ rB).left ≫ Spec.map (crHom (algebraMap R B)) =
        (b ≫ rB).left ≫ Spec.map (crHom (algebraMap R B)) :=
      (Over.w ((Scheme.Etale.forget S).map (a ≫ rB))).trans
        (Over.w ((Scheme.Etale.forget S).map (b ≫ rB))).symm
    let kS := pullback.lift (a ≫ rB).left (b ≫ rB).left habS ≫ ePB.hom
    have hk1 : kS ≫ Spec.map ι₁ = (a ≫ rB).left := (Category.assoc _ ePB.hom _).trans <|
      (congrArg (pullback.lift _ _ habS ≫ ·) (pullbackSpecIso_hom_fst R B B)).trans
        (pullback.lift_fst _ _ _)
    have hk2 : kS ≫ Spec.map ι₂ = (b ≫ rB).left := (Category.assoc _ ePB.hom _).trans <|
      (congrArg (pullback.lift _ _ habS ≫ ·) (pullbackSpecIso_hom_snd R B B)).trans
        (pullback.lift_snd _ _ _)
    let k : Z ⟶ U₂ := hMk kS (by
      change kS ≫ Spec.map φ₂ = Z.hom
      rw [← hι₁, ← Category.assoc, hk1]; exact Over.w ((Scheme.Etale.forget S).map (a ≫ rB)))
    have hkp1 : k ≫ p₁ = a ≫ rB := (Scheme.Etale.forget _).map_injective (Over.OverMorphism.ext hk1)
    have hkp2 : k ≫ p₂ = b ≫ rB := (Scheme.Etale.forget _).map_injective (Over.OverMorphism.ext hk2)
    have hgu_k := congrArg (P.sheaf.obj.map k.op) hgU
    rw [P.map_smul, hmap, hmap, hkp1, hkp2] at hgu_k
    rw [P.map_smul, P.map_smul, hmap, hmap, ← hgu_k, ← mul_smul]
    congr 1; apply (smallEtaleGmUnitEquiv Z).injective
    let eΓBf := Scheme.ΓSpecIso (.of Bf); let eΓ₂ := Scheme.ΓSpecIso (.of (B ⊗[R] B))
    have h1 : eΓBf.inv.hom (mU : Bf) =
        (Spec.map ιBf).appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom m) := by
      rw [hmU]; exact congrArg (fun h : CommRingCat.of B ⟶ _ ↦ h.hom m)
        (Scheme.ΓSpecIso_inv_naturality ιBf)
    have hEq_m : (a.left.appTop.hom (eΓBf.inv.hom (mU : Bf))) *
        (k.left.appTop.hom (eΓ₂.inv.hom (u : B ⊗[R] B))) =
        b.left.appTop.hom (eΓBf.inv.hom (mU : Bf)) := by
      have hside (c : Z ⟶ UBf) (p : U₂ ⟶ UB) (ι : CommRingCat.of B ⟶ .of (B ⊗[R] B))
          (hp : k ≫ p = c ≫ rB) (hι : p.left = Spec.map ι) :
          c.left.appTop.hom (eΓBf.inv.hom (mU : Bf)) =
            k.left.appTop.hom (eΓ₂.inv.hom (ι.hom m)) := by
        rw [h1]
        change ((Spec.map ιBf).appTop ≫ c.left.appTop).hom ((Scheme.ΓSpecIso (.of B)).inv.hom m) = _
        rw [show (Spec.map ιBf).appTop ≫ c.left.appTop = (c ≫ rB).left.appTop from rfl, ← hp,
          show (k ≫ p).left.appTop = (Spec.map ι).appTop ≫ k.left.appTop by rw [← hι]; rfl]
        exact congrArg k.left.appTop.hom (congrArg (fun h : CommRingCat.of B ⟶ _ ↦ h.hom m)
          (Scheme.ΓSpecIso_inv_naturality ι).symm)
      have hmul : k.left.appTop.hom (eΓ₂.inv.hom (m ⊗ₜ[R] (1 : B))) *
          k.left.appTop.hom (eΓ₂.inv.hom (u : B ⊗[R] B)) =
          k.left.appTop.hom (eΓ₂.inv.hom ((1 : B) ⊗ₜ[R] m)) :=
        (map_mul k.left.appTop.hom _ _).symm.trans <| congrArg k.left.appTop.hom <|
          (map_mul eΓ₂.inv.hom _ _).symm.trans <| congrArg eΓ₂.inv.hom <|
            (mul_comm _ _).trans hm_coc.symm
      exact (congrArg (· * _) (hside a p₁ ι₁ hkp1 rfl)).trans
        (hmul.trans (hside b p₂ ι₂ hkp2 rfl).symm)
    let ma := Units.map a.left.appTop.hom.toMonoidHom (Units.map eΓBf.inv.hom.toMonoidHom mU)
    let mb := Units.map b.left.appTop.hom.toMonoidHom (Units.map eΓBf.inv.hom.toMonoidHom mU)
    let uk := Units.map k.left.appTop.hom.toMonoidHom (Units.map eΓ₂.inv.hom.toMonoidHom u)
    have hU' : ma⁻¹ = mb⁻¹ * uk := mul_right_cancel (b := ma) (by
      rw [inv_mul_cancel, mul_right_comm, mul_assoc, (Units.ext hEq_m : ma * uk = mb),
        inv_mul_cancel])
    have hmG : smallEtaleGmUnitEquiv UBf mG = Units.map eΓBf.inv.hom.toMonoidHom mU := by
      dsimp only [mG, UBf, specGmEquiv]; rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
      apply Units.ext; rfl
    have hgU_inv : smallEtaleGmUnitEquiv U₂ gU = Units.map eΓ₂.inv.hom.toMonoidHom u := by
      apply Units.ext; change _ = (eΓ₂.hom ≫ eΓ₂.inv).hom _; rw [Iso.hom_inv_id]; rfl
    have hm_map (c : Z ⟶ UBf) : smallEtaleGmUnitEquiv Z (G.obj.map c.op mG⁻¹) =
        (Units.map c.left.appTop.hom.toMonoidHom (Units.map eΓBf.inv.hom.toMonoidHom mU))⁻¹ :=
      (smallEtaleGmUnitEquiv_map (S := S) c mG⁻¹).trans <| (congrArg _
        ((map_inv (smallEtaleGmUnitEquiv UBf) mG).trans (congrArg Inv.inv hmG))).trans (map_inv ..)
    exact (hm_map a).trans <| hU'.trans <|
      (congrArg₂ (· * ·) (hm_map b).symm ((smallEtaleGmUnitEquiv_map (S := S) k gU).trans
        (congrArg _ hgU_inv)).symm).trans (map_mul (smallEtaleGmUnitEquiv Z) _ _).symm
  have hpres := (Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate (Presieve.ofArrows (fun _ : PUnit.{u + 1} ↦ UBf)
        (fun _ ↦ πf))).mpr (((isSheaf_iff_isSheaf_of_type _ _).mp P.sheaf.property) _ hcov_πf))
  obtain ⟨t, -, -⟩ := hpres (fun _ ↦ s') fun _ _ _ h₁ h₂ _ ↦ hdesc h₁ h₂; exact ⟨t⟩
private theorem exists_basicOpen_section_of_torsor_spec {R : Type u} [CommRing R]
    (P : Sheaf.Torsor ((grpSh (Spec (.of R)).smallEtaleTopology).obj (Spec (.of R)).smallEtaleGm))
    (x : Spec (.of R)) :
    ∃ (f : R) (_ : f ∉ x.asIdeal)
      (_ : Etale (Spec.map (crHom (algebraMap R (Localization.Away f))))),
      Nonempty (P.sheaf.obj.obj (op (etMk (Spec.map (crHom
        (algebraMap R (Localization.Away f))))))) := by
  classical
  let S := Spec (.of R)
  have haff (y : S) : ∃ (A : Type u) (_ : CommRing A) (α : CommRingCat.of R ⟶ .of A)
      (_ : Etale (Spec.map α)), y ∈ Set.range (Spec.map α) ∧
        Nonempty (P.sheaf.obj.obj (op (etMk (Spec.map α)))) := by
    obtain ⟨Y, fY, u, ⟨⟨W, ⟨sW⟩⟩, ⟨c⟩⟩, hu⟩ :=
      (Scheme.mem_smallEtaleTopology_iff _).mp (P.coversTop (etMk (𝟙 S))) y
    obtain ⟨j, v, hv⟩ := Y.left.affineCover.exists_eq u
    let A : Type u := Γ(Y.left.affineCover.X j, ⊤)
    let eSpec : Y.left.affineCover.X j ≅ Spec (.of A) := (Y.left.affineCover.X j).isoSpec
    let gA : Spec (.of A) ⟶ S := eSpec.inv ≫ Y.left.affineCover.f j ≫ Y.hom
    have hgA : Etale gA := inferInstance; let α : CommRingCat.of R ⟶ .of A := Spec.preimage gA
    have hα : Spec.map α = gA := Spec.map_preimage gA
    have hetα : Etale (Spec.map α) := hα.symm ▸ hgA; let eA : (etMk (Spec.map α) : S.Etale) ⟶ Y :=
      hMk (eSpec.inv ≫ Y.left.affineCover.f j) ((Category.assoc _ _ _).trans hα.symm)
    have hfY : fY.left = Y.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w fY)
    exact ⟨A, inferInstance, α, hetα, ⟨eSpec.hom v, by
        change (Spec.map α) (eSpec.hom v) = y; rw [hα]
        change Y.hom (Y.left.affineCover.f j ((eSpec.hom ≫ eSpec.inv) v)) = y
        rw [Iso.hom_inv_id]; exact (congrArg Y.hom hv).trans (hfY ▸ hu)⟩,
      ⟨P.sheaf.obj.map (eA ≫ c).op sW⟩⟩
  choose A hRingA α hetA hyA hsA using haff
  obtain ⟨t, ht⟩ := (isCompact_univ (X := S)).elim_finite_subcover
    (fun y : S ↦ Set.range (Spec.map (α y)))
    (fun y ↦ (Scheme.Hom.isOpenMap (Spec.map (α y))).isOpen_range)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyA y⟩)
  let eFin := t.equivFin; let n := t.card; let Af (i : Fin n) := A (eFin.symm i).1
  let _ (i : Fin n) : CommRing (Af i) := hRingA (eFin.symm i).1
  let αf (i : Fin n) : CommRingCat.of R ⟶ .of (Af i) := α (eFin.symm i).1
  have _ (i : Fin n) : Etale (Spec.map (αf i)) := hetA (eFin.symm i).1; let B := ∀ i : Fin n, Af i
  let φ : CommRingCat.of R ⟶ .of B := crHom (RingHom.pi fun i ↦ (αf i).hom)
  obtain ⟨hetB, ⟨sB⟩⟩ := exists_section_spec_pi P.sheaf Af αf fun i ↦ (hsA (eFin.symm i).1).some
  let : Algebra R B := φ.hom.toAlgebra; have hsurjB : Function.Surjective (Spec.map φ) := fun y ↦ by
    obtain ⟨z, hzt, w, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht (Set.mem_univ y)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (eFin.symm i).1 = z :=
      ⟨eFin ⟨z, hzt⟩, congrArg Subtype.val (eFin.symm_apply_apply ⟨z, hzt⟩)⟩
    subst hi
    have hc : Spec.map (crHom (Pi.evalRingHom Af i)) ≫ Spec.map φ = Spec.map (αf i) := by
      rw [← Spec.map_comp]; rfl
    exact ⟨Spec.map (crHom (Pi.evalRingHom Af i)) w,
      congrArg (fun k : Spec (.of (Af i)) ⟶ S ↦ k w) hc⟩
  have : Module.FaithfullyFlat R B := RingHom.faithfullyFlat_algebraMap_iff.mp
    ((flat_and_surjective_SpecMap_iff φ).mp ⟨inferInstance, ⟨hsurjB⟩⟩)
  exact exists_basicOpen_section_of_faithfullyFlat_section (B := B) (hetB := hetB) P x sB hsurjB
private def smallEtaleSliceRestrictGmIso (X : Scheme.{u}) (U : X.Etale) :
    (slRes X U Ab.{u}).obj X.smallEtaleGm ≅ U.left.smallEtaleGm :=
  let hobj (V : U.left.Etaleᵒᵖ) : ((slRes X U Ab.{u}).obj X.smallEtaleGm).obj.obj V =
      U.left.smallEtaleGm.obj.obj V := slObj X U X.smallEtaleGm V
  let e := NatIso.ofComponents (fun V ↦ eqToIso (hobj V)) fun {V₁ V₂} φ ↦ by
    change ((slRes X U Ab.{u}).obj X.smallEtaleGm).obj.map φ ≫ eqToHom (hobj V₂) =
      eqToHom (hobj V₁) ≫ U.left.smallEtaleGm.obj.map φ
    rw [smallEtaleSliceRestrict_obj_map]; refine (Category.assoc _ _ _).trans ?_
    exact congrArg (eqToHom _ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans
        (Category.comp_id _)))
  { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩, hom_inv_id := Sheaf.hom_ext e.hom_inv_id
    inv_hom_id := Sheaf.hom_ext e.inv_hom_id }
/-- **Vanishing of `R¹ ε_{X,*} 𝔾_m`** from `X.smallEtaleTopology` to the Zariski site of `X`. -/
theorem isZero_higherDirectImage_one_smallEtaleGm (X : Scheme.{u}) :
    IsZero ((X.opensToEtale.sheafHigherDirectImage AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology 1).obj X.smallEtaleGm) := by
  let _ : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    TopCat.hasSheafify_addCommGrpCat X.toTopCat
  let _ : (X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).Additive :=
    Functor.additive_of_preserves_binary_products _
  let S := injSeq X.smallEtaleGm; have hS : S.ShortExact := injSeqSE X.smallEtaleGm
  change IsZero (((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).rightDerived 1).obj S.X₁)
  rw [← (X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).epi_map_g_iff_isZero_rightDerived_one hS,
    ← Sheaf.isLocallySurjective_iff_epi']
  refine ⟨fun {U} q ↦ ?_⟩; let U' : X.Opens := U; rw [Opens.mem_grothendieckTopology]; intro x hxU
  obtain ⟨_, ⟨W, hWaff, rfl⟩, hxW, hWU⟩ :=
    X.isBasis_affineOpens.mem_nhds_iff.mp (U'.isOpen.mem_nhds hxU)
  let W' : X.Opens := W; have hWU' : W' ≤ U' := hWU
  let R := Γ(X, W'); let eW : W'.toScheme ≅ Spec (.of R) := hWaff.isoSpec
  let h : Spec (.of R) ⟶ X := eW.inv ≫ W'.ι; let Uh : X.Etale := etMk h
  let Res := slRes X Uh Ab.{u}
  have _ : PreservesFiniteLimits Res :=
    comp_preservesFiniteLimits _ (X.etaleSliceSheafEquiv Uh Ab.{u}).inverse
  have _ : PreservesFiniteColimits Res :=
    comp_preservesFiniteColimits _ (X.etaleSliceSheafEquiv Uh Ab.{u}).inverse
  have _ : Res.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_comp
    (X.smallEtaleTopology.overPullback Ab.{u} Uh) (X.etaleSliceSheafEquiv Uh Ab.{u}).inverse
  have _ : Res.Additive := Functor.additive_of_preserves_binary_products Res
  let eGm := smallEtaleSliceRestrictGmIso X Uh
  let S' : ShortComplex (Sheaf (Spec (.of R)).smallEtaleTopology Ab.{u}) :=
    ShortComplex.mk (eGm.inv ≫ Res.map S.f) (Res.map S.g) (by
      change eGm.inv ≫ (Res.map S.f ≫ Res.map S.g) = 0
      rw [← Res.map_comp, S.zero, Res.map_zero, comp_zero])
  have hS' : S'.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := S.map Res) (S₂ := S') eGm (Iso.refl _) (Iso.refl _)
      (by simp [S']) (by simp [S'])) (hS.map_of_exact Res)
  let toU (T : Uh.left.Etale) : etMk (T.hom ≫ Uh.hom) ⟶ X.opensToEtale.obj U' :=
    hMk (T.hom ≫ eW.inv ≫ X.homOfLE hWU')
      ((Category.assoc T.hom (eW.inv ≫ X.homOfLE hWU') U'.ι).trans <| congrArg (T.hom ≫ ·)
        ((Category.assoc eW.inv (X.homOfLE hWU') U'.ι).trans <|
          congrArg (eW.inv ≫ ·) (Scheme.homOfLE_ι X hWU')))
  have hmapS₃ {A₀ B₀ : X.Etale} (f₀ : A₀ ⟶ B₀) (g₀ : B₀ ⟶ X.opensToEtale.obj U') :
      S.X₃.obj.map f₀.op (S.X₃.obj.map g₀.op q) = S.X₃.obj.map (f₀ ≫ g₀).op q := by
    rw [op_comp, Functor.map_comp]; rfl
  let qSec : (((grpSh (Spec (.of R)).smallEtaleTopology).obj S'.X₃).obj ⋙ forget GrpCat).sections :=
    ⟨fun T ↦ grpEq S'.X₃ T (.ofAdd
        ((eqToIso (slObj X Uh S.X₃ T)).inv (S.X₃.obj.map (toU T.unop).op q))),
      fun {T₁ T₂} φ ↦ by
        change ((grpSh (Spec (.of R)).smallEtaleTopology).obj S'.X₃).obj.map φ
          (grpEq S'.X₃ T₁ _) = _
        rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
        apply congrArg (grpEq S'.X₃ T₂ ∘ Multiplicative.ofAdd)
        change (Res.obj S.X₃).obj.map φ ((eqToIso (slObj X Uh S.X₃ T₁)).inv
          (S.X₃.obj.map (toU T₁.unop).op q)) = _
        dsimp only [Res, eqToIso]; rw [smallEtaleSliceRestrict_obj_map X Uh S.X₃ φ, ccApp, ccApp,
          ← ccApp (eqToHom (slObj X Uh S.X₃ T₁).symm) (eqToHom (slObj X Uh S.X₃ T₁)),
          eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]
        congr 1; refine (hmapS₃ _ _).trans (congrArg (fun m ↦ S.X₃.obj.map (Quiver.Hom.op m) q) ?_)
        exact (Scheme.Etale.forget _).map_injective (Over.OverMorphism.ext <|
          (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ eW.inv ≫ X.homOfLE hWU')
            (Over.w ((Scheme.Etale.forget _).map φ.unop)))⟩
  obtain ⟨f, hf, hetf, ⟨sP⟩⟩ :=
    exists_basicOpen_section_of_torsor_spec (hS'.isGroupExtension.lifts qSec) (eW.hom ⟨x, hxW⟩)
  let ιf : Spec (.of (Localization.Away f)) ⟶ Spec (.of R) :=
    Spec.map (crHom (algebraMap R (Localization.Away f)))
  have : IsOpenImmersion ιf := IsOpenImmersion.of_isLocalization f; let Tf := etMk ιf
  have : Etale (Tf.hom ≫ Uh.hom) := inferInstanceAs (Etale (ιf ≫ h))
  let yG := hS'.isGroupExtension.liftsObjEquiv qSec (op Tf) sP
  let y₀ : (Res.obj S.X₂).obj.obj (op Tf) := ((grpEq S'.X₂ (op Tf)).symm yG.1).toAdd
  let y : S.X₂.obj.obj (op (etMk (Tf.hom ≫ Uh.hom))) := (eqToIso (slObj X Uh S.X₂ (op Tf))).hom y₀
  have hy : S.g.hom.app (op (etMk (Tf.hom ≫ Uh.hom))) y = S.X₃.obj.map (toU Tf).op q := by
    have hmapG : ((grpSh (Spec (.of R)).smallEtaleTopology).map S'.g).hom.app (op Tf) yG.1 =
        grpEq S'.X₃ (op Tf) (.ofAdd ((Res.map S.g).hom.app (op Tf) y₀)) := by
      have hy1 : yG.1 = grpEq S'.X₂ (op Tf) (.ofAdd y₀) := by simp [y₀]
      rw [hy1]; exact abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv S'.g _ _
    have hres : (Res.map S.g).hom.app (op Tf) y₀ =
        (eqToIso (slObj X Uh S.X₃ (op Tf))).inv (S.X₃.obj.map (toU Tf).op q) :=
      congrArg Multiplicative.toAdd ((grpEq S'.X₃ (op Tf)).injective (hmapG.symm.trans yG.2))
    let e2 := eqToHom (slObj X Uh S.X₂ (op Tf)); let e3 := eqToHom (slObj X Uh S.X₃ (op Tf))
    let e3' := eqToHom (slObj X Uh S.X₃ (op Tf)).symm
    have htr : e3' ≫ e3 = 𝟙 _ := (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
    have hmor : e2 ≫ S.g.hom.app (op (etMk (Tf.hom ≫ Uh.hom))) =
        (Res.map S.g).hom.app (op Tf) ≫ e3 :=
      (Category.comp_id _).symm.trans <| (congrArg (_ ≫ ·) htr.symm).trans <|
        (Category.assoc _ e3' e3).symm.trans <|
          (congrArg (· ≫ e3) (Category.assoc e2 _ e3')).trans <|
            congrArg (· ≫ e3) (smallEtaleSliceRestrict_map_hom_app X Uh S.g (op Tf)).symm
    exact (ccApp e2 _ y₀).symm.trans <| (ccHom hmor y₀).trans <|
      (ccApp ((Res.map S.g).hom.app (op Tf)) e3 y₀).trans <| (congrArg e3 hres).trans <|
        (ccApp e3' e3 _).symm.trans <| (ccHom htr _).trans (ConcreteCategory.id_apply _)
  let jV : Spec (.of (Localization.Away f)) ⟶ X := ιf ≫ h; let V : X.Opens := jV.opensRange
  have hVU : V ≤ U' := by rintro z ⟨w, rfl⟩; exact hWU' (eW.inv (ιf w)).2
  have hxV : x ∈ V := by
    have hf' : eW.hom ⟨x, hxW⟩ ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) := hf
    obtain ⟨w, hw⟩ :=
      (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).symm ▸ hf'
    refine ⟨w, ?_⟩
    change W'.ι (eW.inv (PrimeSpectrum.comap (algebraMap R (Localization.Away f)) w)) = x
    rw [hw]; change W'.ι ((eW.hom ≫ eW.inv) ⟨x, hxW⟩) = x; rw [eW.hom_inv_id]; rfl
  let eV : X.opensToEtale.obj V ⟶ etMk (Tf.hom ≫ Uh.hom) :=
    hMk jV.isoOpensRange.inv jV.isoOpensRange_inv_comp
  refine ⟨V, homOfLE hVU, ⟨S.X₂.obj.map eV.op y, ?_⟩, hxV⟩
  change S.g.hom.app (op (X.opensToEtale.obj V)) (S.X₂.obj.map eV.op y) =
    S.X₃.obj.map (X.opensToEtale.map (homOfLE hVU)).op q
  rw [← ccApp, S.g.hom.naturality eV.op, ccApp, hy]
  refine (hmapS₃ eV (toU Tf)).trans (congrArg (fun m ↦ S.X₃.obj.map (Quiver.Hom.op m) q) ?_)
  exact (Scheme.Etale.forget _).map_injective (Over.OverMorphism.ext <| (cancel_mono U'.ι).mp <| by
    change (jV.isoOpensRange.inv ≫ (ιf ≫ eW.inv ≫ X.homOfLE hWU')) ≫ U'.ι = X.homOfLE hVU ≫ U'.ι
    rw [Category.assoc, Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    exact (Category.assoc _ _ _).symm.trans jV.isoOpensRange_inv_comp)
/-- **Zariski-to-étale comparison**: `H¹_Zar(X, ε_{X,*} 𝔾_m) ≃+ H¹_ét(X, 𝔾_m)` for every `X`. -/
@[expose] def zariskiToEtaleLerayEdgeGmOneAddEquiv (X : Scheme.{u}) :
    ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj X.smallEtaleGm).H 1 ≃+
      X.smallEtaleGm.H 1 :=
  AddEquiv.ofBijective (zariskiToEtaleLerayEdge X X.smallEtaleGm 1)
    (zariskiToEtaleLerayEdge_bijective_of_isZero_higherDirectImage X fun q hq ↦ by
      obtain rfl : q = 0 := Nat.lt_one_iff.mp hq; exact isZero_higherDirectImage_one_smallEtaleGm X)
/-- Evaluation of `zariskiToEtaleLerayEdgeGmOneAddEquiv` agrees with `zariskiToEtaleLerayEdge`. -/
@[simp] theorem zariskiToEtaleLerayEdgeGmOneAddEquiv_apply (X : Scheme.{u})
    (x : ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj X.smallEtaleGm).H 1) :
    zariskiToEtaleLerayEdgeGmOneAddEquiv X x = zariskiToEtaleLerayEdge X X.smallEtaleGm 1 x := rfl
end SmallEtaleTorsorDescent
/-! ### 2. Zariski `H¹(X, 𝒪_X^×) ≃+ Pic(X)` and Scheme Hilbert 90 -/
section ZariskiPicardAndHilbert90
private abbrev TopSh (X : TopCat.{u}) := TopCat.Sheaf AddCommGrpCat.{u} X
private abbrev ptCov (X : TopCat.{u}) := TauCeti.Topology.PointOpenCover.toFormalCoproduct (X := X)
private abbrev zariskiGmSheaf (X : Scheme.{u}) : TopSh X.toTopCat :=
  (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf
private def smallEtaleToOpensGmIso (X : Scheme.{u}) :
    (X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj X.smallEtaleGm ≅ zariskiGmSheaf X :=
  let e : ((X.smallEtaleToOpensPushforward Ab.{u}).obj X.smallEtaleGm).obj ≅
      (zariskiGmSheaf X).obj :=
    NatIso.ofComponents (fun U ↦ CommRingCat.additiveUnits.mapIso (Scheme.Opens.topIso U.unop))
      fun {U V} i ↦ by
        let U' : X.Opens := U.unop; let V' : X.Opens := V.unop
        apply abExt; ext (x : Additive Γ(U', ⊤)ˣ); apply Additive.toMul.injective; apply Units.ext
        change ((X.homOfLE i.unop.le).appTop ≫ V'.topIso.hom).hom (x.toMul : Γ(U', ⊤)) =
          (U'.topIso.hom ≫ X.presheaf.map i).hom (x.toMul : Γ(U', ⊤))
        refine congrArg (fun k : Γ(U', ⊤) ⟶ Γ(X, V') ↦ k.hom (x.toMul : Γ(U', ⊤))) ?_
        rw [X.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
        exact (X.presheaf.map_comp _ _).symm.trans
          ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _))
  { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩, hom_inv_id := Sheaf.hom_ext e.hom_inv_id
    inv_hom_id := Sheaf.hom_ext e.inv_hom_id }
private lemma isZero_cechCohomology_succ_of_injective {X : TopCat.{u}} (I : TopSh X) [Injective I]
    (n : ℕ) : IsZero ((čCoh X (n + 1)).obj I.obj) := by
  classical
  let G := (TauCeti.Topology.godement AddCommGrpCat.{u} X).obj I
  have hG : IsZero ((čCoh X (n + 1)).obj G.obj) :=
    (IsZero.iff_id_eq_zero _).mpr <| TauCeti.CategoryTheory.cechCohomology_obj_hom_ext fun U ↦ by
      let Fs (x : X) := skyscraperPresheaf x (I.presheaf.stalk x)
      have hQ := TauCeti.CategoryTheory.quasiIso_cechAugmentation_pi U.opens isTerminalTop Fs
        fun x ↦ TauCeti.Topology.quasiIso_cechAugmentation_skyscraperPresheaf x _ U.opens
          (U.mem_opens x)
      have hZ := (((TauCeti.CategoryTheory.quasiIso_cechAugmentation_iff U.opens isTerminalTop
        (∏ᶜ Fs)).mp hQ).2 n).isZero_homology
      exact (hZ.of_iso <| HomologicalComplex.homologyMapIso ((cechComplexFunctor U.opens).mapIso
        (PreservesProduct.iso (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          fun x ↦ (skyscraperSheafFunctor x).obj (I.presheaf.stalk x))) (n + 1)).eq_of_src _ _
  let tG := (TauCeti.Topology.toGodement AddCommGrpCat.{u} X).app I
  have : Mono tG := TauCeti.Topology.mono_toGodement_app AddCommGrpCat.{u} X I
  let r := Injective.factorThru (𝟙 I) tG
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  have h1 : (čCoh X (n + 1)).map tG.hom ≫ (čCoh X (n + 1)).map r.hom =
      𝟙 ((čCoh X (n + 1)).obj I.obj) := by
    rw [← Functor.map_comp]; change (čCoh X (n + 1)).map (tG ≫ r).hom = _
    rw [Injective.comp_factorThru]; exact CategoryTheory.Functor.map_id _ _
  rw [← h1, hG.eq_of_tgt ((čCoh X (n + 1)).map tG.hom) 0, zero_comp]
private lemma hS₁_cech {X : TopCat.{u}} (F : TopSh X) (U : TauCeti.Topology.PointOpenCover X) :
    (F.injectiveImageSequence.map (cechComplexFunctor U.opens)).ShortExact :=
  TauCeti.CategoryTheory.shortExact_map_cechComplexFunctor _ _ fun _ _ ↦
    F.injectiveImageSequence_map_shortExact _
private lemma isIso_cechZero_image_ι {X : TopCat.{u}} (F : TopSh X) :
    IsIso ((čCoh X 0).map (Limits.image.ι (cokernel.π (Injective.ι F)).hom)) := by
  let S₂ := cSq (Limits.image.ι (cokernel.π (Injective.ι F)).hom)
  have hS₂ (U : TauCeti.Topology.PointOpenCover X) :
      (S₂.map (cechComplexFunctor U.opens)).ShortExact :=
    TauCeti.CategoryTheory.shortExact_map_cechComplexFunctor _ _ fun _ _ ↦
      (TauCeti.cokernelSequence_shortExact _).map_of_exact _
  have hlocC : IsZero ((čCoh X 0).obj S₂.X₃) :=
    TauCeti.Topology.isZero_cechCohomology_zero_obj_of_locally_eq_zero S₂.X₃ fun W s x hx ↦ by
      obtain ⟨q, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (S₂.g.app (op W))).mp inferInstance s
      obtain ⟨V, -, hxV, hVW, t, ht⟩ := TopCat.Sheaf.exists_mem_lift_of_epi (B := Set.univ)
        (fun _ _ V _ x hx ↦ ⟨V, trivial, hx, le_rfl⟩) (cokernel.π (Injective.ι F))
        (Set.mem_univ W) q x hx
      refine ⟨V, hVW, hxV, ?_⟩; rw [← NatTrans.naturality_apply]
      have hcomp : (cokernel.π (Injective.ι F)).hom ≫ S₂.g = 0 := by
        rw [← Limits.image.fac (cokernel.π (Injective.ι F)).hom]
        dsimp only [S₂, cSq, ShortComplex.cokernelSequence]
        rw [Category.assoc, cokernel.condition, comp_zero]; rfl
      exact (congrArg (S₂.g.app (op V)) ht).symm.trans (ccHom (NatTrans.congr_app hcomp (op V)) t)
  have hM : Mono ((čCoh X 0).map S₂.f) :=
    TauCeti.CategoryTheory.mono_cechCohomology_map_zero (ptCov X) (fun _ _ h ↦ h) hS₂
  have hE : Epi ((čCoh X 0).map S₂.f) := (ShortComplex.exact_iff_epi _ (hlocC.eq_zero_of_tgt _)).mp
    (TauCeti.CategoryTheory.cechCohomology_exact₂ (ptCov X) (fun _ _ h ↦ h) hS₂ 0)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ hM hE
private def cechZeroCokernelIso {X : TopCat.{u}} (F : TopSh X) :
    AddCommGrpCat.of ((injSeq F).X₃.H 0) ≅ (čCoh X 0).obj F.injectiveImageSequence.X₃ :=
  have := isIso_cechZero_image_ι F
  (Sheaf.H.equiv₀ (injSeq F).X₃ (IsTerminal.ofUnique (⊤ : Opens X))).toAddCommGrpIso ≪≫
    TauCeti.Topology.cechCohomologyZeroIso (injSeq F).X₃ ≪≫
      (asIso ((čCoh X 0).map (Limits.image.ι (cokernel.π (Injective.ι F)).hom))).symm
private def cechCohomologyOneIsoData {X : TopCat.{u}} (F : TopSh X) :
    let δC := TauCeti.CategoryTheory.cechCohomologyδ (ptCov X) (fun _ _ h ↦ h) (hS₁_cech F) 0
    { e : (čCoh X 1).obj F.obj ≅ AddCommGrpCat.of (F.H 1) //
        (cechZeroCokernelIso F).hom ≫ δC ≫ e.hom = abHom (sδ (injSeqSE F) 0 1 rfl) ∧ Epi δC } := by
  intro δC; let S := injSeq F; have hS : S.ShortExact := injSeqSE F
  let S₁ := F.injectiveImageSequence; have := isIso_cechZero_image_ι F
  let eGQ := asIso ((čCoh X 0).map (Limits.image.ι (cokernel.π (Injective.ι F)).hom))
  have hEpiδC : Epi δC := (ShortComplex.exact_iff_epi _
      ((isZero_cechCohomology_succ_of_injective (Injective.under F) 0).eq_zero_of_tgt _)).mp
      (TauCeti.CategoryTheory.cechCohomology_exact₁ (ptCov X) (fun _ _ h ↦ h) (hS₁_cech F) 0)
  let g0 : AddCommGrpCat.of (S.X₂.H 0) ⟶ AddCommGrpCat.of (S.X₃.H 0) := abHom (sH S.g 0)
  let eI : AddCommGrpCat.of (S.X₂.H 0) ≅ (čCoh X 0).obj S.X₂.obj :=
    (Sheaf.H.equiv₀ S.X₂ (IsTerminal.ofUnique (⊤ : Opens X))).toAddCommGrpIso ≪≫
      TauCeti.Topology.cechCohomologyZeroIso S.X₂
  let eQ := cechZeroCokernelIso F
  have hcomm : g0 ≫ eQ.hom = eI.hom ≫ (čCoh X 0).map S₁.g := by
    rw [← cancel_mono eGQ.hom, Category.assoc, Category.assoc]
    dsimp only [eQ, cechZeroCokernelIso, eI, eGQ, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, asIso_inv, asIso_hom, IsIso.inv_hom_id, Category.comp_id,
      ← (čCoh X 0).map_comp, Limits.image.fac]
    change g0 ≫ (Sheaf.H.equiv₀ S.X₃ (IsTerminal.ofUnique ⊤)).toAddCommGrpIso.hom ≫
        (TauCeti.Topology.cechCohomologyZeroIso S.X₃).hom =
      ((Sheaf.H.equiv₀ S.X₂ (IsTerminal.ofUnique ⊤)).toAddCommGrpIso.hom ≫
        (TauCeti.Topology.cechCohomologyZeroIso S.X₂).hom) ≫ (čCoh X 0).map S.g.hom
    rw [Category.assoc, ← TauCeti.Topology.cechCohomologyZeroIso_hom_naturality _ S.g,
      ← Category.assoc]
    apply abExt; ext x; exact congrArg (TauCeti.Topology.cechCohomologyZeroIso S.X₃).hom
      (Sheaf.H.equiv₀_naturality (IsTerminal.ofUnique (⊤ : Opens X)) S.g x).symm
  let C1 := ShortComplex.mk g0 (eQ.hom ≫ δC) (by
    rw [← Category.assoc, hcomm, Category.assoc,
      TauCeti.CategoryTheory.cechCohomology_comp_δ, comp_zero])
  let C0 := ShortComplex.mk ((čCoh X 0).map S₁.g) δC
    (TauCeti.CategoryTheory.cechCohomology_comp_δ (ptCov X) (fun _ _ h ↦ h) (hS₁_cech F) 0)
  have hC1 : C1.Exact := ShortComplex.exact_of_iso
    (ShortComplex.isoMk (S₁ := C1) (S₂ := C0) eI eQ (Iso.refl _) hcomm.symm (by simp [C1, C0])).symm
    (TauCeti.CategoryTheory.cechCohomology_exact₃ (ptCov X) (fun _ _ h ↦ h) (hS₁_cech F) 0)
  have _ : Epi C1.g := epi_comp eQ.hom δC
  let C2 := ShortComplex.mk g0 (abHom (sδ hS 0 1 rfl)) (by
    apply abExt; ext x; exact congr($((Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1) x))
  have hC2 : C2.Exact := (ShortComplex.ab_exact_iff C2).mpr fun y hy ↦
    Sheaf.H.longSequence_exact₃ hS y rfl hy
  have _ : Epi C2.g := (AddCommGrpCat.epi_iff_surjective C2.g).mpr fun z ↦
    Sheaf.H.longSequence_exact₁ hS z (Subsingleton.elim (α := S.X₂.H 1) _ _) rfl
  exact ⟨IsColimit.coconePointUniqueUpToIso hC1.gIsCokernel hC2.gIsCokernel,
    (Category.assoc eQ.hom δC _).symm.trans (IsColimit.comp_coconePointUniqueUpToIso_hom
      hC1.gIsCokernel hC2.gIsCokernel WalkingParallelPair.one), hEpiδC⟩
/-- **Degree-one Čech–sheaf cohomology comparison**: `ČH¹(X, F) ≅ H¹(X, F)`. -/
def cechCohomologyOneIsoSheafH {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 1).obj F.obj ≅
      AddCommGrpCat.of (F.H 1) := (cechCohomologyOneIsoData F).1
/-- Sheaf-morphism naturality of `cechCohomologyOneIsoSheafH`. -/
theorem cechCohomologyOneIsoSheafH_naturality {X : TopCat.{u}}
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 1).map φ.hom ≫
        (cechCohomologyOneIsoSheafH G).hom =
      (cechCohomologyOneIsoSheafH F).hom ≫ AddCommGrpCat.ofHom (Sheaf.H.map φ 1) := by
  let Φ := TauCeti.injectiveCokernelSequenceMap φ
  have hΦ₁ : Φ.τ₁ = φ := TauCeti.injectiveCokernelSequenceMap_τ₁ φ; rw [← hΦ₁]
  let sq : Arrow.mk (cokernel.π (Injective.ι F)).hom ⟶ Arrow.mk (cokernel.π (Injective.ι G)).hom :=
    Arrow.homMk' Φ.τ₂.hom Φ.τ₃.hom (congrArg (fun f ↦ f.hom) Φ.comm₂₃)
  let Φ₁ : F.injectiveImageSequence ⟶ G.injectiveImageSequence :=
    { τ₁ := Φ.τ₁.hom, τ₂ := Φ.τ₂.hom, τ₃ := Limits.image.map sq
      comm₁₂ := congrArg (fun f ↦ f.hom) Φ.comm₁₂, comm₂₃ := (Limits.image.factor_map sq).symm }
  have := isIso_cechZero_image_ι F; have := isIso_cechZero_image_ι G
  have heQ : abHom (sH Φ.τ₃ 0) ≫ (cechZeroCokernelIso G).hom =
      (cechZeroCokernelIso F).hom ≫ (čCoh X 0).map Φ₁.τ₃ := by
    rw [← cancel_mono ((čCoh X 0).map (Limits.image.ι (cokernel.π (Injective.ι G)).hom))]
    dsimp only [cechZeroCokernelIso, Iso.trans_hom, Iso.symm_hom, Φ₁]
    rw [Category.assoc, Category.assoc, Category.assoc, asIso_inv, IsIso.inv_hom_id,
      Category.comp_id, Category.assoc, ← (čCoh X 0).map_comp,
      show Limits.image.map sq ≫ Limits.image.ι (cokernel.π (Injective.ι G)).hom =
        Limits.image.ι (cokernel.π (Injective.ι F)).hom ≫ Φ.τ₃.hom from Limits.image.map_ι sq,
      (čCoh X 0).map_comp, Category.assoc, Category.assoc, asIso_inv, IsIso.inv_hom_id_assoc,
      ← TauCeti.Topology.cechCohomologyZeroIso_hom_naturality _ Φ.τ₃, ← Category.assoc]
    apply abExt; ext x; exact congrArg (TauCeti.Topology.cechCohomologyZeroIso (injSeq G).X₃).hom
      (Sheaf.H.equiv₀_naturality (IsTerminal.ofUnique (⊤ : Opens X)) Φ.τ₃ x).symm
  obtain ⟨hcompF, _⟩ := (cechCohomologyOneIsoData F).2
  obtain ⟨hcompG, _⟩ := (cechCohomologyOneIsoData G).2
  let δF := TauCeti.CategoryTheory.cechCohomologyδ (ptCov X) (fun _ _ h ↦ h) (hS₁_cech F) 0
  have _ : Epi ((cechZeroCokernelIso F).hom ≫ δF) := epi_comp _ _
  rw [← cancel_epi ((cechZeroCokernelIso F).hom ≫ δF), Category.assoc, Category.assoc,
    show (cechCohomologyOneIsoSheafH F).hom = (cechCohomologyOneIsoData F).1.hom from rfl,
    reassoc_of% hcompF, show (cechCohomologyOneIsoSheafH G).hom = (cechCohomologyOneIsoData G).1.hom
      from rfl, reassoc_of% (TauCeti.CategoryTheory.cechCohomologyδ_naturality (ptCov X)
        (fun _ _ h ↦ h) (hS₁_cech F) (hS₁_cech G) Φ₁ 0),
    ← Category.assoc, ← heQ, Category.assoc, hcompG]
  apply abExt; ext x; exact Sheaf.H.δ_naturality 0 1 rfl (injSeqSE F) (injSeqSE G) Φ x
/-- **Zariski Picard–cohomology**: `H¹_Zar(X, ε_{X,*} 𝔾_m) ≃+ Additive (LineBundleClass X)`. -/
def zariskiH1GmEquivPic (X : Scheme.{u}) :
    ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj X.smallEtaleGm).H 1 ≃+
      Additive (LineBundleClass X) :=
  let eH : ((X.smallEtaleToOpensPushforward Ab).obj X.smallEtaleGm).H 1 ≃+
      (zariskiGmSheaf X).H 1 :=
    { toFun := sH (smallEtaleToOpensGmIso X).hom 1, invFun := sH (smallEtaleToOpensGmIso X).inv 1
      left_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv x := by rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := map_add _ }
  eH.trans (((cechCohomologyOneIsoSheafH (zariskiGmSheaf X)).symm.addCommGroupIsoToAddEquiv).trans
    (AlgebraicGeometry.cechCohomologyOneUnitsAddEquivPic X))
/-- **Scheme Hilbert 90 (SGA 4 IX / Milne III Prop. 4.9)**: `H¹_ét(X, 𝔾_m) ≃+ Pic(X)`. -/
@[expose] def schemeHilbert90 (X : Scheme.{u}) :
    X.smallEtaleGm.H 1 ≃+ Additive (LineBundleClass X) :=
  (zariskiToEtaleLerayEdgeGmOneAddEquiv X).symm.trans (zariskiH1GmEquivPic X)
/-- Compatibility of `schemeHilbert90` with the Zariski-to-étale Leray edge map. -/
theorem schemeHilbert90_zariskiToEtaleLerayEdge (X : Scheme.{u})
    (x : ((X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj X.smallEtaleGm).H 1) :
    schemeHilbert90 X (zariskiToEtaleLerayEdge X X.smallEtaleGm 1 x) = zariskiH1GmEquivPic X x :=
  congrArg (zariskiH1GmEquivPic X) ((zariskiToEtaleLerayEdgeGmOneAddEquiv X).symm_apply_apply x)
/-- **Local-ring Hilbert 90**: `H¹_ét(Spec A, 𝔾_m) = 0` for every commutative local ring `A`. -/
theorem subsingleton_H1_smallEtaleGm_spec_of_isLocalRing (A : Type u) [CommRing A]
    [IsLocalRing A] : Subsingleton ((Spec (.of A)).smallEtaleGm.H 1) :=
  (schemeHilbert90 (Spec (.of A))).injective.subsingleton
/-- **Discrete-scheme Hilbert 90**: `H¹_ét(X, 𝔾_m) = 0` for every discrete scheme `X`. -/
theorem subsingleton_H1_smallEtaleGm_of_discreteTopology (X : Scheme.{u}) [DiscreteTopology X] :
    Subsingleton (X.smallEtaleGm.H 1) := (schemeHilbert90 X).injective.subsingleton
end ZariskiPicardAndHilbert90
/-! ### 3. Small-Étale Leray Five-Term Exact Sequence and Generic-Point Acyclicity -/
section LerayFiveTerm
variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
  {pb : Sheaf J AddCommGrpCat.{u} ⥤ Sheaf K AddCommGrpCat.{u}} [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{u} ⥤ Sheaf J AddCommGrpCat.{u}} (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift ℤ))))
private def rightDerivedOneIsoCokernel {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    [Abelian 𝒜] [Abelian ℬ] [HasInjectiveResolutions 𝒜]
    (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
    {S : ShortComplex 𝒜} (hS : S.ShortExact) [Injective S.X₂] :
    (G.rightDerived 1).obj S.X₁ ≅ cokernel (G.map S.g) :=
  let R := injectiveResolution S.X₃
  let K := (G.mapHomologicalComplex _).obj (R.ofShortExact hS).cocomplex
  let T₀ := ShortComplex.mk (G.map R.ι₀) (K.sc' 0 1 2).g (by
    change G.map R.ι₀ ≫ G.map (R.cocomplex.d 0 1) = 0; rw [← G.map_comp]; simp)
  have hT₀ : T₀.Exact := R.exact_ι₀.map_of_mono_of_preservesKernel G inferInstance inferInstance
  have _ : Mono T₀.f := inferInstanceAs (Mono (G.map R.ι₀))
  have hIso : IsIso (kernel.lift T₀.g T₀.f T₀.zero) :=
    @isIso_of_mono_of_epi _ _ _ _ _ _ inferInstance hT₀.epi_kernelLift
  let k : G.obj S.X₃ ≅ kernel (K.sc' 0 1 2).g := @asIso _ _ _ _ (kernel.lift T₀.g T₀.f T₀.zero) hIso
  (R.ofShortExact hS).isoRightDerivedObj G 1 ≪≫
    HomologicalComplex.homologyIsoSc' K 0 1 2 (by simp) (by simp) ≪≫
    ShortComplex.homologyIsoCokernelLift (K.sc' 0 1 2) ≪≫
    cokernel.mapIso (kernel.lift (K.sc' 0 1 2).g (K.sc' 0 1 2).f (K.sc' 0 1 2).zero) (G.map S.g)
      (Iso.refl (G.obj S.X₂)) k.symm (by
        apply (cancel_mono k.hom).mp; refine (Category.assoc _ k.inv k.hom).trans ?_
        rw [k.inv_hom_id, Category.comp_id]; apply (cancel_mono (kernel.ι _)).mp
        exact (kernel.lift_ι (K.sc' 0 1 2).g (K.sc' 0 1 2).f (K.sc' 0 1 2).zero).trans <|
          (G.map_comp S.g R.ι₀).trans <|
            (congrArg (G.map S.g ≫ ·) (kernel.lift_ι T₀.g T₀.f T₀.zero).symm).trans <|
              (Category.assoc (G.map S.g) k.hom (kernel.ι _)).symm.trans <|
              congrArg (· ≫ kernel.ι _) (congrArg (· ≫ k.hom) (Category.id_comp (G.map S.g)).symm))
private lemma rightDerivedOneIsoCokernel_inv_factor {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    [Abelian 𝒜] [Abelian ℬ] [HasInjectiveResolutions 𝒜]
    (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
    {S : ShortComplex 𝒜} (hS : S.ShortExact) [Injective S.X₂] :
    let R := injectiveResolution S.X₃
    let K := (G.mapHomologicalComplex _).obj (R.ofShortExact hS).cocomplex
    ∃ α : G.obj S.X₃ ⟶ K.cycles 1, α ≫ K.iCycles 1 = G.map R.ι₀ ∧
      cokernel.π (G.map S.g) ≫ (rightDerivedOneIsoCokernel G hS).inv =
        α ≫ K.homologyπ 1 ≫ ((R.ofShortExact hS).isoRightDerivedObj G 1).inv := by
  intro R K
  let hData := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' 0 1 2)
  let kl := kernel.lift (K.sc' 0 1 2).g (G.map R.ι₀) (by
    change G.map R.ι₀ ≫ G.map (R.cocomplex.d 0 1) = 0; rw [← G.map_comp]; simp)
  refine ⟨kl ≫ hData.cyclesIso.inv ≫ (K.cyclesIsoSc' 0 1 2 (by simp) (by simp)).inv, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles,
      ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles]; exact kernel.lift_ι _ _ _
  · dsimp only [rightDerivedOneIsoCokernel, Iso.trans_inv, cokernel.mapIso, cokernel.map,
      Iso.symm_inv, asIso_hom]
    rw [Category.assoc, Category.assoc, cokernel.π_desc_assoc, Category.assoc]
    change kl ≫ hData.π ≫ hData.homologyIso.inv ≫ _ = _
    rw [reassoc_of% ShortComplex.LeftHomologyData.π_comp_homologyIso_inv,
      HomologicalComplex.π_homologyIsoSc'_inv_assoc, Category.assoc, Category.assoc]
private lemma res_ι_f_zero {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {Z : 𝒜}
    (I : InjectiveResolution Z) : I.ι.f 0 = I.ι₀ := by
  have h := ((CochainComplex.fromSingle₀Equiv _ _).symm_apply_apply I.ι).symm
  rw [I.fromSingle₀Equiv_ι] at h; rw [h]
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
private lemma rightDerivedOneIsoCokernel_inv_naturality {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    [Abelian 𝒜] [Abelian ℬ] [HasInjectiveResolutions 𝒜]
    (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
    {S₁ S₂ : ShortComplex 𝒜} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    [Injective S₁.X₂] [Injective S₂.X₂] (Φ : S₁ ⟶ S₂) :
    cokernel.π (G.map S₁.g) ≫ (rightDerivedOneIsoCokernel G hS₁).inv ≫
        (G.rightDerived 1).map Φ.τ₁ =
      G.map Φ.τ₃ ≫ cokernel.π (G.map S₂.g) ≫ (rightDerivedOneIsoCokernel G hS₂).inv := by
  let R₁ := injectiveResolution S₁.X₃; let R₂ := injectiveResolution S₂.X₃
  let I₁ := R₁.ofShortExact hS₁; let I₂ := R₂.ofShortExact hS₂
  let ψ₀ := InjectiveResolution.desc Φ.τ₃ R₂ R₁
  have hψ₀ : R₁.ι₀ ≫ ψ₀.f 0 = Φ.τ₃ ≫ R₂.ι₀ := by
    rw [← res_ι_f_zero R₁, ← res_ι_f_zero R₂]; exact InjectiveResolution.desc_commutes_zero _ R₂ R₁
  let ψ : I₁.cocomplex ⟶ I₂.cocomplex :=
    { f := fun | 0 => Φ.τ₂ | n + 1 => ψ₀.f n
      comm' i j hij := by
        obtain rfl : i + 1 = j := hij
        cases i with
        | zero =>
          change Φ.τ₂ ≫ S₂.g ≫ R₂.ι₀ = (S₁.g ≫ R₁.ι₀) ≫ ψ₀.f 0
          rw [← Category.assoc, Φ.comm₂₃, Category.assoc, ← hψ₀, Category.assoc]
        | succ n => exact ψ₀.comm n (n + 1) }
  have hcomm : I₁.ι.f 0 ≫ ψ.f 0 = Φ.τ₁ ≫ I₂.ι.f 0 := by
    dsimp only [ψ]
    rw [res_ι_f_zero I₁, res_ι_f_zero I₂, InjectiveResolution.ofShortExact_ι₀,
      InjectiveResolution.ofShortExact_ι₀]; exact Φ.comm₁₂.symm
  obtain ⟨α₁, hα₁_i, hα₁⟩ := rightDerivedOneIsoCokernel_inv_factor G hS₁
  obtain ⟨α₂, hα₂_i, hα₂⟩ := rightDerivedOneIsoCokernel_inv_factor G hS₂
  let Gψ := (G.mapHomologicalComplex _).map ψ
  have hcyc : α₁ ≫ HomologicalComplex.cyclesMap Gψ 1 = G.map Φ.τ₃ ≫ α₂ := by
    apply (cancel_mono (((G.mapHomologicalComplex _).obj I₂.cocomplex).iCycles 1)).mp
    rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
      hα₁_i, hα₂_i]
    change G.map R₁.ι₀ ≫ G.map (ψ₀.f 0) = G.map Φ.τ₃ ≫ G.map R₂.ι₀
    rw [← G.map_comp, ← G.map_comp, hψ₀]
  rw [reassoc_of% hα₁, InjectiveResolution.isoRightDerivedObj_inv_naturality Φ.τ₁ I₁ I₂ ψ hcomm G 1]
  dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
  rw [HomologicalComplex.homologyπ_naturality_assoc, reassoc_of% hcyc, ← hα₂]
private def lerayCokernelSeq [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab) : ShortComplex (Sheaf J Ab) :=
  { X₁ := cokernel (pf.map (injSeq F).f), X₂ := pf.obj (injSeq F).X₃
    X₃ := (pf.rightDerived 1).obj F
    f := cokernel.desc (pf.map (injSeq F).f) (pf.map (injSeq F).g) (by
      rw [← pf.map_comp, (injSeq F).zero, pf.map_zero])
    g := cokernel.π (pf.map (injSeq F).g) ≫ (rightDerivedOneIsoCokernel pf (injSeqSE F)).inv
    zero := by
      rw [← cancel_epi (cokernel.π (pf.map (injSeq F).f)), ← Category.assoc, ← Category.assoc,
        cokernel.π_desc, cokernel.condition, zero_comp, comp_zero] }
omit [HasExt (Sheaf J Ab)] [HasExt (Sheaf K Ab)] in
private lemma lerayCokernelSeq_shortExact [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab) :
    (lerayCokernelSeq (pf := pf) F).ShortExact := by
  let S := injSeq F; have hS := injSeqSE F
  let g₃ := cokernel.desc (pf.map S.f) (pf.map S.g) (by rw [← pf.map_comp, S.zero, pf.map_zero])
  have _ : Mono g₃ :=
    (hS.exact.map_of_mono_of_preservesKernel pf hS.mono_f inferInstance).mono_cokernelDesc
  let e := rightDerivedOneIsoCokernel pf hS
  have h0 : g₃ ≫ cokernel.π (pf.map S.g) = 0 := by
    rw [← cancel_epi (cokernel.π (pf.map S.f)), ← Category.assoc, cokernel.π_desc,
      cokernel.condition, comp_zero]
  have hcok : IsColimit (CokernelCofork.ofπ (cokernel.π (pf.map S.g)) h0) :=
    CokernelCofork.IsColimit.ofπ _ h0 (fun s hs ↦ cokernel.desc (pf.map S.g) s (by
        have hfac : cokernel.π (pf.map S.f) ≫ g₃ = pf.map S.g := cokernel.π_desc _ _ _
        rw [← hfac, Category.assoc, hs, comp_zero])) (fun _ _ ↦ cokernel.π_desc _ _ _)
      (fun _ _ _ hm ↦ by rw [← cancel_epi (cokernel.π (pf.map S.g)), hm, cokernel.π_desc])
  let eC : cokernel g₃ ≅ (pf.rightDerived 1).obj F :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hcok ≪≫ e.symm
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := cSq g₃)
    (S₂ := lerayCokernelSeq (pf := pf) F) (Iso.refl _) (Iso.refl _) eC
    (by change 𝟙 _ ≫ g₃ = g₃ ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
    (by
      change 𝟙 _ ≫ cokernel.π (pf.map S.g) ≫ e.inv = cokernel.π g₃ ≫
        (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hcok).hom ≫ e.inv
      rw [Category.id_comp, ← Category.assoc]
      exact congrArg (· ≫ e.inv) (IsColimit.comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit _) hcok WalkingParallelPair.one).symm))
    { exact := ShortComplex.cokernelSequence_exact g₃, mono_f := inferInstance }
private lemma lerayFiveTerm_wellDef [IsIso c] [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab)
    (y : (injSeq F).X₃.H 0) (hy : sδ (injSeqSE F) 0 1 rfl y = 0) :
    sH (lerayCokernelSeq (pf := pf) F).g 0
      ((AddEquiv.ofBijective (sLE adj c (injSeq F).X₃ 0)
        (Sheaf.H.lerayEdge_zero_bijective adj c _)).symm y) = 0 := by
  let S := injSeq F; have hS := injSeqSE F
  let eQ₀ := AddEquiv.ofBijective (sLE adj c S.X₃ 0) (Sheaf.H.lerayEdge_zero_bijective adj c S.X₃)
  obtain ⟨z, hz⟩ := (Sheaf.H.exact_map_δ hS 0 1 rfl y).mp hy
  obtain ⟨z', rfl⟩ := (Sheaf.H.lerayEdge_zero_bijective adj c S.X₂).2 z
  have h1 : eQ₀.symm y = sH (pf.map S.g) 0 z' := eQ₀.injective <| by
    rw [AddEquiv.apply_symm_apply]
    exact hz.symm.trans (Sheaf.H.lerayEdge_naturality adj c S.g z').symm
  have h0 : pf.map S.g ≫ (lerayCokernelSeq (pf := pf) F).g = 0 := by
    have hfac : cokernel.π (pf.map S.f) ≫ (lerayCokernelSeq (pf := pf) F).f = pf.map S.g :=
      cokernel.π_desc _ _ _
    rw [← hfac]; exact (Category.assoc _ _ _).trans ((congrArg (cokernel.π (pf.map S.f) ≫ ·)
      (lerayCokernelSeq (pf := pf) F).zero).trans comp_zero)
  change sH (lerayCokernelSeq (pf := pf) F).g 0 (eQ₀.symm y) = 0; rw [h1]
  exact (Sheaf.H.map_comp_apply (pf.map S.g) (lerayCokernelSeq (pf := pf) F).g z').symm.trans
    (by rw [h0, Sheaf.H.map_apply, Ext.mk₀_zero, Ext.comp_zero])
/-- **Degree-one edge-to-`H⁰(R¹)` map** `H¹(D, F) →+ H⁰(C, R¹ pf F)` in the Leray sequence. -/
def lerayFiveTermMap [IsIso c] [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    [pf.Additive] [PreservesFiniteLimits pf]
    (F : Sheaf K AddCommGrpCat.{u}) : F.H 1 →+ ((pf.rightDerived 1).obj F).H 0 := by
  let S := injSeq F; have hS := injSeqSE F
  let eQ₀ := AddEquiv.ofBijective (sLE adj c S.X₃ 0) (Sheaf.H.lerayEdge_zero_bijective adj c S.X₃)
  let ψ : S.X₃.H 0 →+ ((pf.rightDerived 1).obj F).H 0 :=
    (sH (lerayCokernelSeq (pf := pf) F).g 0).comp eQ₀.symm.toAddMonoidHom
  have hsurj : Function.Surjective (sδ hS 0 1 rfl) :=
    Sheaf.H.δ_surjective hS 0 1 rfl (inferInstanceAs (Subsingleton (S.X₂.H 1)))
  exact
    { toFun x := ψ (Classical.choose (hsurj x))
      map_zero' := lerayFiveTerm_wellDef adj c F _ (Classical.choose_spec (hsurj 0))
      map_add' x₁ x₂ := by
        have hsub : sδ hS 0 1 rfl (Classical.choose (hsurj (x₁ + x₂)) -
              (Classical.choose (hsurj x₁) + Classical.choose (hsurj x₂))) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (hsurj _), Classical.choose_spec (hsurj _),
            Classical.choose_spec (hsurj _), sub_self]
        have := lerayFiveTerm_wellDef adj c F _ hsub
        change ψ _ = 0 at this; rw [map_sub, map_add, sub_eq_zero] at this; exact this }
private lemma lerayFiveTermMap_δ [IsIso c] [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab) (y : (pf.obj (injSeq F).X₃).H 0) :
    lerayFiveTermMap adj c F (sδ (injSeqSE F) 0 1 rfl (sLE adj c _ 0 y)) =
      sH (lerayCokernelSeq (pf := pf) F).g 0 y := by
  let S := injSeq F; have hS := injSeqSE F
  let eQ₀ := AddEquiv.ofBijective (sLE adj c S.X₃ 0) (Sheaf.H.lerayEdge_zero_bijective adj c S.X₃)
  have hsurj : Function.Surjective (sδ hS 0 1 rfl) :=
    Sheaf.H.δ_surjective hS 0 1 rfl (inferInstanceAs (Subsingleton (S.X₂.H 1)))
  have hsub : sδ hS 0 1 rfl (Classical.choose (hsurj (sδ hS 0 1 rfl (eQ₀ y))) - eQ₀ y) = 0 := by
    rw [map_sub, Classical.choose_spec (hsurj _), sub_self]
  have h0 := lerayFiveTerm_wellDef adj c F _ hsub; rw [map_sub, AddEquiv.symm_apply_apply] at h0
  exact sub_eq_zero.mp ((map_sub (sH (lerayCokernelSeq (pf := pf) F).g 0) _ y).symm.trans h0)
/-- Sheaf-morphism naturality of `lerayFiveTermMap`. -/
theorem lerayFiveTermMap_naturality [IsIso c] [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    [pf.Additive] [PreservesFiniteLimits pf]
    {F G : Sheaf K AddCommGrpCat.{u}} (φ : F ⟶ G) (x : F.H 1) :
    lerayFiveTermMap adj c G (Sheaf.H.map φ 1 x) =
      Sheaf.H.map ((pf.rightDerived 1).map φ) 0 (lerayFiveTermMap adj c F x) := by
  let Φ := TauCeti.injectiveCokernelSequenceMap φ
  have hΦ₁ : Φ.τ₁ = φ := TauCeti.injectiveCokernelSequenceMap_τ₁ φ; rw [← hΦ₁]
  obtain ⟨y, rfl⟩ := Sheaf.H.δ_surjective (injSeqSE F) 0 1 rfl inferInstance x
  obtain ⟨y', rfl⟩ := (Sheaf.H.lerayEdge_zero_bijective adj c _).2 y
  rw [← Sheaf.H.δ_naturality 0 1 rfl (injSeqSE F) (injSeqSE G) Φ,
    ← Sheaf.H.lerayEdge_naturality adj c Φ.τ₃, lerayFiveTermMap_δ, lerayFiveTermMap_δ]
  exact (Sheaf.H.map_comp_apply (pf.map Φ.τ₃) (lerayCokernelSeq (pf := pf) G).g y').symm.trans <|
    (congrArg (fun m ↦ Sheaf.H.map m 0 y') (by
      dsimp only [lerayCokernelSeq]; rw [Category.assoc]
      exact (rightDerivedOneIsoCokernel_inv_naturality pf (injSeqSE F) (injSeqSE G) Φ).symm)).trans
      (Sheaf.H.map_comp_apply (lerayCokernelSeq (pf := pf) F).g ((pf.rightDerived 1).map Φ.τ₁) y')
/-- **Transgression** `d₂ : H⁰(C, R¹ pf F) →+ H²(C, pf F)` in the five-term Leray sequence. -/
def lerayTransgression [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    [pf.Additive] [PreservesFiniteLimits pf]
    (F : Sheaf K AddCommGrpCat.{u}) : ((pf.rightDerived 1).obj F).H 0 →+ (pf.obj F).H 2 := by
  let S := injSeq F; let T := ShortComplex.cokernelSequence (pf.map S.f)
  have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
  exact (Sheaf.H.δ hT 1 2 rfl).comp (Sheaf.H.δ (lerayCokernelSeq_shortExact (pf := pf) F) 0 1 rfl)
omit [HasExt (Sheaf K AddCommGrpCat.{u})] in
/-- Sheaf-morphism naturality of `lerayTransgression`. -/
theorem lerayTransgression_naturality [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    [pf.Additive] [PreservesFiniteLimits pf]
    {F G : Sheaf K AddCommGrpCat.{u}} (φ : F ⟶ G) (z : ((pf.rightDerived 1).obj F).H 0) :
    lerayTransgression (pf := pf) G (Sheaf.H.map ((pf.rightDerived 1).map φ) 0 z) =
      Sheaf.H.map (pf.map φ) 2 (lerayTransgression (pf := pf) F z) := by
  let Φ := TauCeti.injectiveCokernelSequenceMap φ; let S₁ := injSeq F; let S₂ := injSeq G
  have hΦ₁ : Φ.τ₁ = φ := TauCeti.injectiveCokernelSequenceMap_τ₁ φ; rw [← hΦ₁]
  have h12 : pf.map S₁.f ≫ pf.map Φ.τ₂ = pf.map Φ.τ₁ ≫ pf.map S₂.f := by
    rw [← pf.map_comp, ← pf.map_comp, Φ.comm₁₂]
  let τC : cokernel (pf.map S₁.f) ⟶ cokernel (pf.map S₂.f) :=
    cokernel.map (pf.map S₁.f) (pf.map S₂.f) (pf.map Φ.τ₁) (pf.map Φ.τ₂) h12
  let ΦT : cSq (pf.map S₁.f) ⟶ cSq (pf.map S₂.f) :=
    { τ₁ := pf.map Φ.τ₁, τ₂ := pf.map Φ.τ₂, τ₃ := τC, comm₁₂ := h12.symm,
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  let ΦU : lerayCokernelSeq (pf := pf) F ⟶ lerayCokernelSeq (pf := pf) G :=
    { τ₁ := τC, τ₂ := pf.map Φ.τ₃, τ₃ := (pf.rightDerived 1).map Φ.τ₁
      comm₁₂ := (cancel_epi (cokernel.π (pf.map S₁.f))).mp (by
        dsimp only [lerayCokernelSeq, τC, cokernel.map]
        rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc,
          ← pf.map_comp, ← pf.map_comp, Φ.comm₂₃])
      comm₂₃ := by
        dsimp only [lerayCokernelSeq]; rw [Category.assoc]
        exact (rightDerivedOneIsoCokernel_inv_naturality pf (injSeqSE F) (injSeqSE G) Φ).symm }
  exact (congrArg (Sheaf.H.δ { exact := ShortComplex.cokernelSequence_exact (pf.map S₂.f) } 1 2 rfl)
    (Sheaf.H.δ_naturality 0 1 rfl (lerayCokernelSeq_shortExact (pf := pf) F)
      (lerayCokernelSeq_shortExact (pf := pf) G) ΦU z)).trans
    (Sheaf.H.δ_naturality 1 2 rfl { exact := ShortComplex.cokernelSequence_exact (pf.map S₁.f) }
      { exact := ShortComplex.cokernelSequence_exact (pf.map S₂.f) } ΦT _)
private lemma lerayEdge_δ_cokernelSequence [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (w : (ShortComplex.cokernelSequence (pf.map (injSeq F).f)).X₃.H n₀) :
    let S := injSeq F; let hS := injSeqSE F; let T := ShortComplex.cokernelSequence (pf.map S.f)
    let hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
    Sheaf.H.lerayEdge adj c F n₁ (Sheaf.H.δ hT n₀ n₁ h w) =
      Sheaf.H.δ hS n₀ n₁ h (Sheaf.H.lerayEdge adj c S.X₃ n₀
        (Sheaf.H.map (lerayCokernelSeq (pf := pf) F).f n₀ w)) := by
  intro S hS T hT; let g₃ : T.X₃ ⟶ pf.obj S.X₃ := (lerayCokernelSeq (pf := pf) F).f
  have hfac_g₃ : T.g ≫ g₃ = pf.map S.g := cokernel.π_desc _ _ _
  let φ : T.map pb ⟶ S :=
    { τ₁ := adj.counit.app S.X₁, τ₂ := adj.counit.app S.X₂, τ₃ := pb.map g₃ ≫ adj.counit.app S.X₃
      comm₁₂ := (adj.counit.naturality S.f).symm
      comm₂₃ := by
        change adj.counit.app S.X₂ ≫ S.g = pb.map T.g ≫ pb.map g₃ ≫ adj.counit.app S.X₃
        rw [← pb.map_comp_assoc, hfac_g₃]; exact (adj.counit.naturality S.g).symm }
  exact (Sheaf.H.lerayEdge_apply adj c (Sheaf.H.δ hT n₀ n₁ h w)).trans <|
    (Sheaf.H.map_pullback_δ pb c hT hS φ n₀ n₁ h w).trans <| congrArg (Sheaf.H.δ hS n₀ n₁ h) <|
      (Sheaf.H.map_comp_apply (pb.map g₃) (adj.counit.app S.X₃) _).trans <|
        (congrArg (Sheaf.H.map (adj.counit.app S.X₃) n₀)
          (Sheaf.H.pullback_naturality pb c g₃ w).symm).trans
          (Sheaf.H.lerayEdge_apply adj c (Sheaf.H.map g₃ n₀ w)).symm
private lemma lerayFiveTerm_exact_one_lift [IsIso c] [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab) (y' : (pf.obj (injSeq F).X₃).H 0)
    (a : (pf.obj F).H 1) (ha : Sheaf.H.lerayEdge adj c F 1 a =
      Sheaf.H.δ (injSeqSE F) 0 1 rfl (Sheaf.H.lerayEdge adj c (injSeq F).X₃ 0 y')) :
    ∃ w, Sheaf.H.map (lerayCokernelSeq (pf := pf) F).f 0 w = y' := by
  let S := injSeq F; let T := ShortComplex.cokernelSequence (pf.map S.f); have hS := injSeqSE F
  have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
  let g₃ : T.X₃ ⟶ pf.obj S.X₃ := (lerayCokernelSeq (pf := pf) F).f
  have hfac_g₃ : T.g ≫ g₃ = pf.map S.g := cokernel.π_desc _ _ _
  have hT1 : Subsingleton (T.X₂.H 1) := Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 0
  obtain ⟨w, hw⟩ := Sheaf.H.δ_surjective hT 0 1 rfl hT1 a
  have hwa : Sheaf.H.lerayEdge adj c F 1 (Sheaf.H.δ hT 0 1 rfl w) =
      Sheaf.H.δ hS 0 1 rfl (Sheaf.H.lerayEdge adj c S.X₃ 0 y') :=
    (congrArg (Sheaf.H.lerayEdge adj c F 1) hw).trans ha
  have h0 : sδ hS 0 1 rfl (sLE adj c S.X₃ 0 (sH g₃ 0 w - y')) = 0 := by
    rw [map_sub, map_sub]
    exact (congrArg (· - _) (lerayEdge_δ_cokernelSequence adj c F 0 1 rfl w).symm).trans
      (sub_eq_zero.mpr hwa)
  obtain ⟨t, ht⟩ := (Sheaf.H.exact_map_δ hS 0 1 rfl _).mp h0
  obtain ⟨t', ht'⟩ := (Sheaf.H.lerayEdge_zero_bijective adj c S.X₂).2 t
  have h1 : sLE adj c S.X₃ 0 (sH g₃ 0 (w - sH T.g 0 t')) =
      sLE adj c S.X₃ 0 (sH g₃ 0 w) - sLE adj c S.X₃ 0 (sH g₃ 0 (sH T.g 0 t')) :=
    (congrArg (sLE adj c S.X₃ 0) (map_sub (sH g₃ 0) w _)).trans (map_sub (sLE adj c S.X₃ 0) _ _)
  have h2 : sLE adj c S.X₃ 0 (sH g₃ 0 (sH T.g 0 t')) =
      sLE adj c S.X₃ 0 (sH g₃ 0 w) - sLE adj c S.X₃ 0 y' :=
    (congrArg (sLE adj c S.X₃ 0) ((Sheaf.H.map_comp_apply T.g g₃ t').symm.trans
      (congrArg (fun m ↦ sH m 0 t') hfac_g₃))).trans <|
      (Sheaf.H.lerayEdge_naturality adj c S.g t').trans <|
        (congrArg (sH S.g 0) ht').trans <| ht.trans (map_sub _ _ _)
  exact ⟨w - sH T.g 0 t', (Sheaf.H.lerayEdge_zero_bijective adj c S.X₃).1 <| h1.trans <|
    (congrArg (sLE adj c S.X₃ 0 (sH g₃ 0 w) - ·) h2).trans (sub_sub_cancel ..)⟩
private lemma lerayFiveTerm_exact_one [IsIso c] [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab) :
    Function.Exact (sLE adj c F 1) (lerayFiveTermMap adj c F) := by
  let S := injSeq F; let T := cSq (pf.map S.f); have hS := injSeqSE F
  have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
  have hU := lerayCokernelSeq_shortExact (pf := pf) F; intro x
  obtain ⟨y, rfl⟩ := Sheaf.H.δ_surjective hS 0 1 rfl inferInstance x
  obtain ⟨y', hy'⟩ := (Sheaf.H.lerayEdge_zero_bijective adj c S.X₃).2 y
  rw [← hy', lerayFiveTermMap_δ]
  exact (Sheaf.H.exact_map_map hU 0 y').trans ⟨fun ⟨w, hw⟩ ↦ ⟨sδ hT 0 1 rfl w,
      (lerayEdge_δ_cokernelSequence adj c F 0 1 rfl w).trans
        (congrArg (fun u ↦ sδ hS 0 1 rfl (sLE adj c S.X₃ 0 u)) hw)⟩,
    fun ⟨a, ha⟩ ↦ lerayFiveTerm_exact_one_lift adj c F y' a ha⟩
private lemma lerayFiveTerm_exact_two [IsIso c] [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab) :
    Function.Exact (lerayFiveTermMap adj c F) (lerayTransgression (pf := pf) F) := by
  let S := injSeq F; let T := cSq (pf.map S.f); have hS := injSeqSE F
  have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
  have hU := lerayCokernelSeq_shortExact (pf := pf) F; let δT := sδ hT 1 2 rfl
  have hδT1 : Function.Bijective δT := Sheaf.H.δ_bijective hT 1 2 rfl
    (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 0)
    (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 1)
  intro z; change δT (sδ hU 0 1 rfl z) = 0 ↔ _
  exact (map_eq_zero_iff δT hδT1.1).trans <| (Sheaf.H.exact_map_δ hU 0 1 rfl z).trans
    ⟨fun ⟨y', hy'⟩ ↦ ⟨sδ hS 0 1 rfl (sLE adj c S.X₃ 0 y'),
      (lerayFiveTermMap_δ adj c F y').trans hy'⟩, fun ⟨x, hx⟩ ↦ by
        obtain ⟨y, rfl⟩ := Sheaf.H.δ_surjective hS 0 1 rfl inferInstance x
        obtain ⟨y', rfl⟩ := (Sheaf.H.lerayEdge_zero_bijective adj c _).2 y
        exact ⟨y', (lerayFiveTermMap_δ adj c F y').symm.trans hx⟩⟩
private lemma lerayFiveTerm_exact_three [IsIso c] [EnoughInjectives (Sheaf K Ab)]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K Ab) :
    Function.Exact (lerayTransgression (pf := pf) F) (sLE adj c F 2) := by
  let S := injSeq F; let T := cSq (pf.map S.f); have hS := injSeqSE F
  have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
  have hU := lerayCokernelSeq_shortExact (pf := pf) F; let δT := sδ hT 1 2 rfl
  have hδT1 : Function.Bijective δT := Sheaf.H.δ_bijective hT 1 2 rfl
    (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 0)
    (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 1)
  have hδS1 := Sheaf.H.δ_bijective hS 1 2 rfl inferInstance inferInstance
  intro α; obtain ⟨β, hβ⟩ := hδT1.2 α; have hα : sLE adj c F 2 α = sδ hS 1 2 rfl
      (sLE adj c S.X₃ 1 (sH (lerayCokernelSeq (pf := pf) F).f 1 β)) :=
    (congrArg (sLE adj c F 2) hβ.symm).trans (lerayEdge_δ_cokernelSequence adj c F 1 2 rfl β)
  rw [hα]
  refine (map_eq_zero_iff (sδ hS 1 2 rfl) hδS1.1).trans <|
    (map_eq_zero_iff (sLE adj c S.X₃ 1) (Sheaf.H.lerayEdge_one_injective adj c S.X₃)).trans <|
      (Sheaf.H.exact_δ_map hU 0 1 rfl β).trans (Iff.intro ?_ ?_)
  · rintro ⟨z, hz⟩; exact ⟨z, (congrArg δT hz).trans hβ⟩
  · rintro ⟨z, hz⟩; exact ⟨z, hδT1.1 (hz.trans hβ.symm)⟩
/-- **Five-term Leray exact sequence**: `0 → H¹(pf F) → H¹(F) → H⁰(R¹ pf F) → H²(pf F) → H²(F)`. -/
theorem exact_lerayFiveTerm [IsIso c] [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    [pf.Additive] [PreservesFiniteLimits pf] (F : Sheaf K AddCommGrpCat.{u}) :
    Function.Injective (Sheaf.H.lerayEdge adj c F 1) ∧
      Function.Exact (Sheaf.H.lerayEdge adj c F 1) (lerayFiveTermMap adj c F) ∧
      Function.Exact (lerayFiveTermMap adj c F) (lerayTransgression (pf := pf) F) ∧
      Function.Exact (lerayTransgression (pf := pf) F) (Sheaf.H.lerayEdge adj c F 2) :=
  ⟨Sheaf.H.lerayEdge_one_injective adj c F, lerayFiveTerm_exact_one adj c F,
    lerayFiveTerm_exact_two adj c F, lerayFiveTerm_exact_three adj c F⟩
private instance instAdditiveSmallEtalePushforward {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (f.smallEtalePushforward AddCommGrpCat.{u}).Additive :=
  (f.smallEtaleAdjunction AddCommGrpCat.{u}).right_adjoint_additive
private lemma eqToHom_functor_map {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    {F₁ F₂ : 𝒜 ⥤ ℬ} (h : F₁ = F₂) {X Y : 𝒜} (φ : X ⟶ Y) :
    F₁.map φ ≫ eqToHom (congrArg (fun H ↦ H.obj Y) h) =
      eqToHom (congrArg (fun H ↦ H.obj X) h) ≫ F₂.map φ := by subst h; simp
/-- **Degree-one small-étale Leray map** `H¹_ét(X, F) →+ H⁰_ét(Y, R¹ f_* F)` for `f : X ⟶ Y`. -/
def smallEtaleLerayFiveTermMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    F.H 1 →+ ((f.smallEtaleHigherDirectImage 1).obj F).H 0 :=
  (Sheaf.H.map (eqToHom (congrArg (fun H ↦ H.obj F) (f.smallEtaleHigherDirectImage_def 1).symm))
    0).comp (lerayFiveTermMap (f.smallEtaleAdjunction AddCommGrpCat.{u})
      f.smallEtaleConstantSheafComparison F)
/-- Sheaf-morphism naturality of `smallEtaleLerayFiveTermMap`. -/
theorem smallEtaleLerayFiveTermMap_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (x : F.H 1) :
    smallEtaleLerayFiveTermMap f G (Sheaf.H.map φ 1 x) =
      Sheaf.H.map ((f.smallEtaleHigherDirectImage 1).map φ) 0
        (smallEtaleLerayFiveTermMap f F x) :=
  (congrArg (Sheaf.H.map _ 0) (lerayFiveTermMap_naturality (f.smallEtaleAdjunction Ab.{u})
      f.smallEtaleConstantSheafComparison φ x)).trans <|
    (Sheaf.H.map_comp_apply _ _ _).symm.trans <|
      (congrArg (fun m ↦ Sheaf.H.map m 0 _)
        (eqToHom_functor_map (f.smallEtaleHigherDirectImage_def 1).symm φ)).trans
        (Sheaf.H.map_comp_apply _ _ _)
/-- **Small-étale Leray transgression** `d₂ : H⁰_ét(Y, R¹ f_* F) →+ H²_ét(Y, f_* F)`. -/
def smallEtaleLerayTransgression {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((f.smallEtaleHigherDirectImage 1).obj F).H 0 →+
      ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F).H 2 :=
  (lerayTransgression (pf := f.smallEtalePushforward AddCommGrpCat.{u}) F).comp
    (Sheaf.H.map (eqToHom (congrArg (fun H ↦ H.obj F) (f.smallEtaleHigherDirectImage_def 1))) 0)
/-- Sheaf-morphism naturality of `smallEtaleLerayTransgression`. -/
theorem smallEtaleLerayTransgression_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (z : ((f.smallEtaleHigherDirectImage 1).obj F).H 0) :
    smallEtaleLerayTransgression f G (Sheaf.H.map ((f.smallEtaleHigherDirectImage 1).map φ) 0 z) =
      Sheaf.H.map ((f.smallEtalePushforward AddCommGrpCat.{u}).map φ) 2
        (smallEtaleLerayTransgression f F z) :=
  (congrArg (lerayTransgression (pf := f.smallEtalePushforward AddCommGrpCat.{u}) G)
      ((Sheaf.H.map_comp_apply _ _ z).symm.trans <|
        (congrArg (fun m ↦ Sheaf.H.map m 0 z)
          (eqToHom_functor_map (f.smallEtaleHigherDirectImage_def 1) φ)).trans
          (Sheaf.H.map_comp_apply _ _ z))).trans
    (lerayTransgression_naturality (pf := f.smallEtalePushforward AddCommGrpCat.{u}) φ _)
/-- **Small-étale Leray five-term sequence**: `0 → H¹(f_* F) → H¹(F) → H⁰(R¹ f_* F) → H² → H²`. -/
theorem exact_smallEtaleLerayFiveTerm {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Injective (f.smallEtaleLerayEdge F 1) ∧
      Function.Exact (f.smallEtaleLerayEdge F 1) (smallEtaleLerayFiveTermMap f F) ∧
      Function.Exact (smallEtaleLerayFiveTermMap f F) (smallEtaleLerayTransgression f F) ∧
      Function.Exact (smallEtaleLerayTransgression f F) (f.smallEtaleLerayEdge F 2) := by
  have h5 := exact_lerayFiveTerm (f.smallEtaleAdjunction Ab) f.smallEtaleConstantSheafComparison F
  let hEq : ((f.smallEtalePushforward Ab).rightDerived 1).obj F =
      (f.smallEtaleHigherDirectImage 1).obj F :=
    congrArg (fun H ↦ H.obj F) (f.smallEtaleHigherDirectImage_def 1).symm
  let e : (((f.smallEtalePushforward Ab).rightDerived 1).obj F).H 0 ≃+
      ((f.smallEtaleHigherDirectImage 1).obj F).H 0 :=
    { toFun := sH (eqToHom hEq) 0, invFun := sH (eqToHom hEq.symm) 0
      left_inv x := by simp [← Sheaf.H.map_comp_apply]
      right_inv x := by simp [← Sheaf.H.map_comp_apply]
      map_add' := map_add _ }
  refine ⟨by rw [f.smallEtaleLerayEdge_def]; exact h5.1, fun x ↦ ?_, fun z ↦ ?_, fun α ↦ ?_⟩
  · rw [f.smallEtaleLerayEdge_def]; exact e.map_eq_zero_iff.trans (h5.2.1 x)
  · exact (h5.2.2.1 (e.symm z)).trans
      ⟨fun ⟨x, hx⟩ ↦ ⟨x, e.symm.injective ((e.symm_apply_apply _).trans hx)⟩,
       fun ⟨x, hx⟩ ↦ ⟨x, (e.symm_apply_apply _).symm.trans (congrArg e.symm hx)⟩⟩
  · rw [f.smallEtaleLerayEdge_def, h5.2.2.2 α]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨e z, by
      change lerayTransgression (pf := f.smallEtalePushforward Ab) F (e.symm (e z)) = α
      rwa [e.symm_apply_apply]⟩, fun ⟨z, hz⟩ ↦ ⟨e.symm z, hz⟩⟩
/-- **Small-étale Leray edge injectivity** when `R^{q+1} f_* F = 0` for `q + 1 < n`. -/
theorem smallEtaleLerayEdge_injective_of_isZero_higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (hF : ∀ q, q + 1 < n → IsZero ((f.smallEtaleHigherDirectImage (q + 1)).obj F)) :
    Function.Injective (f.smallEtaleLerayEdge F n) := by
  rw [f.smallEtaleLerayEdge_def]; exact Sheaf.H.lerayEdge_injective_of_isZero_rightDerived
    (f.smallEtaleAdjunction Ab) f.smallEtaleConstantSheafComparison fun q hq ↦
      (congrArg (fun H ↦ IsZero (H.obj F)) (f.smallEtaleHigherDirectImage_def (q + 1))).mp (hF q hq)
/-- **Small-étale Leray edge isomorphism** when `R^{q+1} f_* F = 0` for `q < n`. -/
theorem smallEtaleLerayEdge_bijective_of_isZero_higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (hF : ∀ q < n, IsZero ((f.smallEtaleHigherDirectImage (q + 1)).obj F)) :
    Function.Bijective (f.smallEtaleLerayEdge F n) := by
  rw [f.smallEtaleLerayEdge_def]; exact Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived
    (f.smallEtaleAdjunction Ab) f.smallEtaleConstantSheafComparison fun q hq ↦
      (congrArg (fun H ↦ IsZero (H.obj F)) (f.smallEtaleHigherDirectImage_def (q + 1))).mp (hF q hq)
/-- Every scheme étale over `Spec K` for a field `K` has discrete underlying topological space. -/
theorem discreteTopology_of_etale_spec_field {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [Etale f] : DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]; intro x
  obtain ⟨j, u, rfl⟩ := X.affineCover.exists_eq x; let A : Type u := Γ(X.affineCover.X j, ⊤)
  let eSpec := (X.affineCover.X j).isoSpec; let gA : Spec (.of A) ⟶ Spec (.of K) :=
    eSpec.inv ≫ X.affineCover.f j ≫ f; have hgA : Etale gA := inferInstance
  let α : CommRingCat.of K ⟶ .of A := Spec.preimage gA
  have hα : Spec.map α = gA := Spec.map_preimage gA; let _ : Algebra K A := α.hom.toAlgebra
  have _ : Algebra.Etale K A :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (hα.symm ▸ hgA))
  have _ : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free (R := K) (S := A)
  have _ : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  have _ : DiscreteTopology (PrimeSpectrum A) := inferInstance
  have hopen : IsOpen ({u} : Set (X.affineCover.X j)) := by
    have h2 : eSpec.hom ⁻¹' ({eSpec.hom u} : Set (Spec (.of A))) = {u} := by
      ext y; simp [eSpec.hom.isOpenEmbedding.injective.eq_iff]
    exact h2 ▸ (isOpen_discrete _).preimage eSpec.hom.continuous
  simpa only [Set.image_singleton] using (X.affineCover.f j).isOpenEmbedding.isOpenMap _ hopen
/-- Canonical morphism from the generic point `Spec C.functionField ⟶ C` of an integral scheme. -/
@[expose] def genericPointHom (C : Scheme.{u}) [IsIntegral C] : Spec C.functionField ⟶ C :=
  C.fromSpecStalk (genericPoint C)
/-- **Generic-point `R¹ j_* 𝔾_m = 0`**: for `j : Spec K(C) ⟶ C` of an integral scheme `C`. -/
theorem isZero_higherDirectImage_one_genericPoint_gm (C : Scheme.{u}) [IsIntegral C] :
    IsZero (((genericPointHom C).smallEtaleHigherDirectImage 1).obj
      (Spec C.functionField).smallEtaleGm) := by
  let j := genericPointHom C; let G := (Spec C.functionField).smallEtaleGm
  rw [j.smallEtaleHigherDirectImage_def 1]
  refine IsZero.of_iso ?_ (j.smallEtaleBaseChange.sheafHigherDirectImageObjIsoSheafify
    C.smallEtaleTopology (Spec C.functionField).smallEtaleTopology G 1)
  have hzero : IsZero (j.smallEtaleBaseChange.op ⋙ G.cohomologyPresheaf 1) := by
    refine Functor.isZero _ fun U ↦ ?_; let V := j.smallEtaleBaseChange.obj U.unop
    have _ : DiscreteTopology V.left := discreteTopology_of_etale_spec_field V.hom
    have _ := subsingleton_H1_smallEtaleGm_of_discreteTopology V.left
    have _ : Subsingleton (((slRes (Spec C.functionField) V Ab.{u}).obj G).H 1) :=
      Function.Injective.subsingleton (f := Sheaf.H.map (smallEtaleSliceRestrictGmIso _ V).hom 1)
        fun a b h ↦ by
          have := congrArg (Sheaf.H.map (smallEtaleSliceRestrictGmIso _ V).inv 1) h
          simpa [← Sheaf.H.map_comp_apply] using this
    have _ : Subsingleton ((j.smallEtaleBaseChange.op ⋙ G.cohomologyPresheaf 1).obj U) :=
      (smallEtaleH'AddEquivSliceH (Spec C.functionField) V G 1).injective.subsingleton
    exact AddCommGrpCat.isZero_of_subsingleton _
  exact (presheafToSheaf C.smallEtaleTopology Ab.{u}).map_isZero hzero
/-- **Generic-point `H¹` vanishing and `H²` injectivity** for `j_* 𝔾_{m,K(C)}` on integral `C`. -/
theorem subsingleton_H1_and_injective_H2_genericPoint_gm (C : Scheme.{u}) [IsIntegral C] :
    Subsingleton ((((genericPointHom C).smallEtalePushforward AddCommGrpCat.{u}).obj
      (Spec C.functionField).smallEtaleGm).H 1) ∧
      Function.Injective ((genericPointHom C).smallEtaleLerayEdge
        (Spec C.functionField).smallEtaleGm 2) := by
  let j := genericPointHom C; let G := (Spec C.functionField).smallEtaleGm
  have _ : Subsingleton (G.H 1) := subsingleton_H1_smallEtaleGm_spec_of_isLocalRing C.functionField
  refine ⟨(j.injective_smallEtaleLerayEdge_one G).subsingleton, ?_⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := ((exact_smallEtaleLerayFiveTerm j G).2.2.2 x).mp hx
  have _ := Sheaf.subsingleton_H_of_isZero (isZero_higherDirectImage_one_genericPoint_gm C) 0
  rw [Subsingleton.elim z 0, map_zero]
end LerayFiveTerm
/-! ### 4. Closed Ground Witnesses and Drop-One-Hypothesis Sharpness -/
/-- **Ground witness (`Spec ℤ`)**: `H¹_ét(Spec ℤ, 𝔾_m) = 0`. -/
theorem subsingleton_H1_smallEtaleGm_spec_int : Subsingleton ((Spec (.of ℤ)).smallEtaleGm.H 1) := by
  have _ := LineBundleClass.subsingleton_spec_int; exact (schemeHilbert90 _).injective.subsingleton
/-- **Ground witness (`𝔸¹_k`)**: `H¹_ét(Spec k[t], 𝔾_m) = 0` for every field `k`. -/
theorem subsingleton_H1_smallEtaleGm_affineLine (k : Type u) [Field k] :
    Subsingleton ((Spec (.of (Polynomial k))).smallEtaleGm.H 1) := by
  classical
  let _ : GCDMonoid (Polynomial k) := EuclideanDomain.gcdMonoid (Polynomial k)
  have _ := LineBundleClass.subsingleton_spec_of_isGCDMonoid (Polynomial k)
  exact (schemeHilbert90 (Spec (.of (Polynomial k)))).injective.subsingleton
/-- **Ground witness (`ℙ¹_k`)**: `H¹_ét(ℙ¹_k, 𝔾_m) ≃+ ℤ` for every field `k`. -/
@[expose] def projectiveLineH1GmEquivInt (k : Type u) [Field k] :
    (projectiveLine k).smallEtaleGm.H 1 ≃+ ℤ :=
  (schemeHilbert90 (projectiveLine k)).trans (projectiveLine.picardDegreeEquiv k)
/-- **Sharpness (`ℙ¹_ℚ`)**: dropping affine/local allows nontrivial `H¹_ét(X, 𝔾_m) ≃+ ℤ`. -/
theorem nontrivial_H1_smallEtaleGm_projectiveLine_rat :
    Nontrivial ((projectiveLine ℚ).smallEtaleGm.H 1) :=
  (projectiveLineH1GmEquivInt ℚ).symm.injective.nontrivial
/-- **Sharpness (`Spec ℤ[√-5]`)**: dropping local/UFD yields nontrivial `H¹_ét(X, 𝔾_m)`. -/
theorem nontrivial_H1_smallEtaleGm_spec_zsqrtd_neg_five :
    Nontrivial ((Spec (.of (Zsqrtd (-5)))).smallEtaleGm.H 1) := by
  have _ := LineBundleClass.nontrivial_spec_zsqrtd_neg_five
  exact (schemeHilbert90 _).symm.injective.nontrivial
/-- **Sharpness (`μ_2` over `Spec ℚ`)**: `H¹_Zar(Spec ℚ, ε_* μ_2) → H¹_ét(Spec ℚ, μ_2)` not surj. -/
theorem not_surjective_zariskiToEtaleLerayEdge_one_mu_two_spec_rat :
    ¬ Function.Surjective (zariskiToEtaleLerayEdge (Spec (.of ℚ))
      ((Spec (.of ℚ)).smallEtaleMu 2) 1) := not_surjective_zariskiToEtaleLerayEdge_one_mu_two_rat
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
