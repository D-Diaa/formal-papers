/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import PaperLib.NumberTheory.GaloisDeformation.PresentationDefectBound
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.WilesNumericalBound
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.CohenMacaulay.Quotient
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
/-!
# Wiles–Lenstra–Diamond Complete-Intersection Reducedness and Framed Specialization
Proves complete-intersection reducedness for `R = 𝒪⟦X₁, …, X_g⟧ / (f₁, …, f_r)` over a DVR `𝒪`
(in particular `ℤ_[ℓ]`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* **§1**: `r ≤ g → r = g`, regular sequences, uniformizer regularity, `Module.Free`, `Module.Flat`,
  power-series CI, and unconditional local CI.
* **§2**: `R[1/ϖ] → R` reducedness descent, `R ≃ₐ[𝒪] T_m`, zero cotangent-length loss, `ℤ_[ℓ]`.
* **§3**: Framed specialization `R^□ ↠ R^□ / (T₁, …, T_f)` and exact cotangent splitting.
* **§4**: Closed `0`-binder `ℤ_[11]` ground witnesses and drop-one sharpness counterexamples.
Paired 1-to-1
(`\\label{psr:sec-main}`). References: Wiles (1995), Taylor–Wiles (1995), Diamond (1997),
Lenstra (1995), Matsumura (1986).
-/
public section
noncomputable section
namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.PowerSeriesReducedness
universe u
open scoped BigOperators Pointwise nonZeroDivisors
open Ideal IsLocalRing MvPowerSeries RingTheory.Sequence
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem liftₐ mkₐ)
open NumberTheory.GaloisDeformation.PresentationDefectBound
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CiWilesLenstra
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.WilesNumericalBound
/-! ### Section 1: Krull-Dimension Forcing and Complete-Intersection Flatness over DVRs -/
private lemma ofList_ofFn_eq_span {A : Type*} [CommRing A] {n : ℕ} (v : Fin n → A) :
    Ideal.ofList (List.ofFn v) = Ideal.span (Set.range v) := by
  rw [Ideal.ofList]; congr 1; ext x; simp
private lemma mem_maximalIdeal_of_constantCoeff_eq_zero {R : Type*} [CommRing R] [IsLocalRing R]
    {g : ℕ} {f : MvPowerSeries (Fin g) R} (hf0 : constantCoeff f = 0) :
    f ∈ maximalIdeal (MvPowerSeries (Fin g) R) := by
  rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, hf0]; exact zero_mem _
private lemma isRegular_of_krullDim_add_length {A : Type*} [CommRing A] [IsRegularLocalRing A]
    (rs : List A) (hmem : ∀ x ∈ rs, x ∈ maximalIdeal A)
    (hdim : ringKrullDim (A ⧸ Ideal.ofList rs) + rs.length = ringKrullDim A) : IsRegular A rs := by
  have hCM : Module.IsCohenMacaulay A A := TauCeti.IsRegularLocalRing.isCohenMacaulay
  refine (hCM.isRegular_iff_supportDim_add_length_eq_supportDim rs hmem).mpr ?_
  rwa [smul_eq_mul, Ideal.mul_top, Module.supportDim_quotient_eq_ringKrullDim,
    Module.supportDim_self_eq_ringKrullDim]
/-- Over a local ring `R`, any quotient of `R⟦X₁, …, X_g⟧` by constant-term-free relations is
a local ring (`\label{psr:thm-local-quot}`). -/
theorem isLocalRing_quot_of_constantCoeff_eq_zero {R : Type*} [CommRing R] [IsLocalRing R]
    {g r : ℕ} (rels : Fin r → MvPowerSeries (Fin g) R)
    (h0 : ∀ i : Fin r, constantCoeff (rels i) = 0) :
    IsLocalRing (MvPowerSeries (Fin g) R ⧸ Ideal.span (Set.range rels)) :=
  IsLocalRing.isLocalRing_quotient (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦
    hi ▸ mem_maximalIdeal_of_constantCoeff_eq_zero (h0 i))
private lemma span_range_cast_eq {A : Type*} [CommRing A] {r g : ℕ} (h : r = g)
    (rels : Fin r → A) :
    Ideal.span (Set.range fun i : Fin g ↦ rels (Fin.cast h.symm i)) =
      Ideal.span (Set.range rels) := by subst h; rfl
section OverDVR
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
/-- Over a DVR `𝒪`, a module-finite quotient `R = 𝒪⟦X₁, …, X_g⟧ / (rels)` has Krull dimension `1`
(`\label{psr:thm-dim-one}`). -/
theorem ringKrullDim_quot_eq_one_of_finite {g r : ℕ}
    (rels : Fin r → MvPowerSeries (Fin g) 𝒪) (h0 : ∀ i : Fin r, constantCoeff (rels i) = 0)
    [Module.Finite 𝒪 (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels))] :
    ringKrullDim (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)) = 1 := by
  let R := MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)
  have _ : FaithfulSMul 𝒪 R :=
    (faithfulSMul_iff_algebraMap_injective 𝒪 R).mpr (hullAugment_splits_inj rels h0).2
  have _ : Algebra.IsIntegral 𝒪 R := Algebra.IsIntegral.of_finite 𝒪 R
  rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := 𝒪) (S := R),
    IsDiscreteValuationRing.ringKrullDim_eq_one 𝒪]
/-- Over a DVR `𝒪`, a module `M` on which a uniformizer `ϖ` is `M`-regular is torsion-free. -/
theorem isTorsionFree_of_isSMulRegular_uniformizer {M : Type*} [AddCommGroup M] [Module 𝒪 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (hreg : IsSMulRegular M ϖ) : Module.IsTorsionFree 𝒪 M :=
  Module.isTorsionFree_iff_smul_eq_zero.mpr fun a m ham ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact Or.inl rfl
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
      exact Or.inr ((hreg.pow n) ((by
        simpa only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul, smul_zero] using
          congrArg ((↑u⁻¹ : 𝒪) • ·) ham : ϖ ^ n • m = 0).trans (smul_zero _).symm))
section DVRPres
variable {g r : ℕ} (rels : Fin r → MvPowerSeries (Fin g) 𝒪) (hrg : r ≤ g)
variable (h0 : ∀ i : Fin r, constantCoeff (rels i) = 0)
variable [hfin : Module.Finite 𝒪 (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels))]
include hrg h0 hfin
/-- **Krull-Dimension Balance Forcing** (`\label{psr:thm-force-eq-reg}`): if `r ≤ g`,
`constantCoeff (rels i) = 0`, and `R = 𝒪⟦X₁, …, X_g⟧ / (rels)` is module-finite over a DVR `𝒪`,
then `r = g` and `List.ofFn rels` is an `𝒪⟦X₁, …, X_g⟧`-regular sequence. -/
theorem eq_and_isRegular_of_le_of_finite :
    r = g ∧ IsRegular (MvPowerSeries (Fin g) 𝒪) (List.ofFn rels) := by
  let S := MvPowerSeries (Fin g) 𝒪
  have _ : IsRegularLocalRing S := MvPowerSeries.isRegularLocalRing_fin g 𝒪
  have hdimS : ringKrullDim S = ((g + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPowerSeries.ringKrullDim_fin_eq_add, IsDiscreteValuationRing.ringKrullDim_eq_one 𝒪]
    norm_cast; omega
  have hmem : ∀ x ∈ List.ofFn rels, x ∈ maximalIdeal S := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact mem_maximalIdeal_of_constantCoeff_eq_zero (h0 i)
  have hdimQ : ringKrullDim (S ⧸ Ideal.ofList (List.ofFn rels)) = 1 := by
    rw [ofList_ofFn_eq_span]; exact ringKrullDim_quot_eq_one_of_finite rels h0
  have hle := Module.supportDim_le_supportDim_quotient_add_length (M := S) (List.ofFn rels) hmem
  rw [Module.supportDim_self_eq_ringKrullDim, smul_eq_mul, Ideal.mul_top,
    Module.supportDim_quotient_eq_ringKrullDim, hdimS, hdimQ, List.length_ofFn] at hle
  have hnat : g + 1 ≤ 1 + r := by
    exact_mod_cast (by simpa only [Nat.cast_add, Nat.cast_one] using hle :
      ((g + 1 : ℕ) : WithBot ℕ∞) ≤ ((1 + r : ℕ) : WithBot ℕ∞))
  have hrg_eq : r = g := le_antisymm hrg (by omega)
  exact ⟨hrg_eq, isRegular_of_krullDim_add_length _ hmem <| by
    rw [hdimQ, hdimS, List.length_ofFn, hrg_eq]; norm_cast; omega⟩
/-- Appending the uniformizer `C ϖ` to `List.ofFn rels` produces a full system of parameters, hence
an `𝒪⟦X₁, …, X_g⟧`-regular sequence (`\label{psr:thm-reg-append-unif}`). -/
theorem isRegular_append_uniformizer_of_le_of_finite {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    IsRegular (MvPowerSeries (Fin g) 𝒪) (List.ofFn rels ++ [C ϖ]) := by
  let S := MvPowerSeries (Fin g) 𝒪; let J := Ideal.span (Set.range rels); let R := S ⧸ J
  have hrg_eq : r = g := (eq_and_isRegular_of_le_of_finite rels hrg h0).1
  have _ : IsRegularLocalRing S := MvPowerSeries.isRegularLocalRing_fin g 𝒪
  let rs := List.ofFn rels ++ [C ϖ]
  have hmem : ∀ x ∈ rs, x ∈ maximalIdeal S := fun x hx ↦ by
    rw [List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
    rcases hx with ⟨i, rfl⟩ | rfl
    · exact mem_maximalIdeal_of_constantCoeff_eq_zero (h0 i)
    · rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, MvPowerSeries.constantCoeff_C,
        hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ
  have hofList : Ideal.ofList rs = J ⊔ Ideal.span {C ϖ} := by
    rw [Ideal.ofList_append, ofList_ofFn_eq_span, Ideal.ofList_singleton]
  have hne_top : Ideal.ofList rs ≠ ⊤ := fun htop ↦ by
    have h1 : constantCoeff (1 : S) ∈ Ideal.span {ϖ} :=
      (show Ideal.ofList rs ≤ Ideal.comap (constantCoeff : S →+* 𝒪) (Ideal.span {ϖ}) by
        rw [hofList]; exact sup_le (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
          rw [← hi, SetLike.mem_coe, Ideal.mem_comap, h0 i]; exact zero_mem _)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr <| by
            rw [SetLike.mem_coe, Ideal.mem_comap, MvPowerSeries.constantCoeff_C]
            exact Ideal.mem_span_singleton_self ϖ)))
        (htop ▸ (Submodule.mem_top : (1 : S) ∈ (⊤ : Ideal S)))
    rw [map_one] at h1
    exact (PrincipalIdealRing.isMaximal_of_irreducible hϖ).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let _ : Nontrivial (S ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  have _ : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let k := 𝒪 ⧸ Ideal.span {ϖ}; let _ : Field k := Ideal.Quotient.field (Ideal.span {ϖ})
  let _ : Algebra k (S ⧸ Ideal.ofList rs) :=
    (Ideal.Quotient.lift (Ideal.span {ϖ}) ((mk (Ideal.ofList rs)).comp C) fun _ ha ↦
      ((Ideal.span_le (I := RingHom.ker ((mk (Ideal.ofList rs)).comp C))).mpr
        (Set.singleton_subset_iff.mpr <| by
          change mk (Ideal.ofList rs) (C ϖ) = 0; rw [eq_zero_iff_mem, hofList]
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) ha).toAlgebra
  have hJle : J ≤ Ideal.ofList rs := hofList ▸ le_sup_left
  have _ : Module.Finite 𝒪 (S ⧸ Ideal.ofList rs) := Module.Finite.of_surjective
    ({ toFun := Ideal.Quotient.factor hJle, map_add' := map_add _
       map_smul' := fun _ x ↦ by obtain ⟨_, rfl⟩ := mk_surjective x; rw [RingHom.id_apply]; rfl } :
      R →ₗ[𝒪] (S ⧸ Ideal.ofList rs)) (Ideal.Quotient.factor_surjective hJle)
  have _ : IsScalarTower 𝒪 k (S ⧸ Ideal.ofList rs) := IsScalarTower.of_algebraMap_eq' (by ext; rfl)
  have _ : Module.Finite k (S ⧸ Ideal.ofList rs) := Module.Finite.of_restrictScalars_finite 𝒪 k _
  have _ : Algebra.IsIntegral k (S ⧸ Ideal.ofList rs) := Algebra.IsIntegral.of_finite k _
  have hdim0 : ringKrullDim (S ⧸ Ideal.ofList rs) = 0 := le_antisymm
    ((TauCeti.ringKrullDim_le_of_isIntegral (R := k) (S := S ⧸ Ideal.ofList rs)).trans
      (ringKrullDim_eq_zero_of_isField (Field.toIsField k)).le) ringKrullDim_nonneg_of_nontrivial
  exact isRegular_of_krullDim_add_length rs hmem <| by
    rw [hdim0, zero_add, MvPowerSeries.ringKrullDim_fin_eq_add,
      IsDiscreteValuationRing.ringKrullDim_eq_one 𝒪, List.length_append, List.length_ofFn,
      List.length_singleton, hrg_eq]; norm_cast; omega
/-- Uniformizer regularity `IsSMulRegular R (algebraMap 𝒪 R ϖ)` and `IsSMulRegular R ϖ`
(`\label{psr:thm-unif-regular}`). -/
theorem isSMulRegular_uniformizer_of_le_of_finite {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    let R := MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)
    IsSMulRegular R (algebraMap 𝒪 R ϖ) ∧ IsSMulRegular R ϖ := by
  intro R; let S := MvPowerSeries (Fin g) 𝒪; let J := Ideal.span (Set.range rels)
  have hsmulQ : IsSMulRegular (S ⧸ Ideal.ofList (List.ofFn rels) • (⊤ : Submodule S S)) (C ϖ) :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mp
      ((RingTheory.Sequence.isWeaklyRegular_append_iff S (List.ofFn rels) [C ϖ]).mp
        (isRegular_append_uniformizer_of_le_of_finite rels hrg h0 hϖ).toIsWeaklyRegular).2
  let e : R ≃ₗ[S] (S ⧸ Ideal.ofList (List.ofFn rels) • (⊤ : Submodule S S)) :=
    Submodule.quotEquivOfEq J _ (by rw [ofList_ofFn_eq_span, smul_eq_mul, Ideal.mul_top])
  have hregAlg : IsSMulRegular R (algebraMap 𝒪 R ϖ) := fun x y hxy ↦
    e.injective (hsmulQ (by
      simpa only [map_smul] using congrArg e (show (C ϖ : S) • x = (C ϖ : S) • y by
        dsimp only at hxy ⊢
        rw [Algebra.smul_def (R := S) (A := R), Algebra.smul_def (R := S) (A := R)]; exact hxy)))
  exact ⟨hregAlg, fun _ _ hxy ↦ hregAlg (by
    dsimp only at hxy ⊢
    rwa [Algebra.smul_def (R := 𝒪) (A := R), Algebra.smul_def (R := 𝒪) (A := R)] at hxy)⟩
/-- **Complete-Intersection Freeness and Flatness over DVRs** (`\label{psr:thm-ci-free-flat}`):
if `r ≤ g`, `constantCoeff (rels i) = 0`, and `R = 𝒪⟦X₁, …, X_g⟧ / (rels)` is module-finite over
a DVR `𝒪`, then `r = g`, `R` is torsion-free, finite free, flat, and a power-series CI. -/
theorem finite_free_flat_ci_of_le_of_finite :
    let R := MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)
    r = g ∧ IsRegular (MvPowerSeries (Fin g) 𝒪) (List.ofFn rels) ∧
      Module.IsTorsionFree 𝒪 R ∧ Module.Free 𝒪 R ∧ Module.Flat 𝒪 R ∧
      Algebra.IsPowerSeriesCompleteIntersection 𝒪 R := by
  intro R; obtain ⟨hrg_eq, hreg⟩ := eq_and_isRegular_of_le_of_finite rels hrg h0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have htf := isTorsionFree_of_isSMulRegular_uniformizer hϖ
    (isSMulRegular_uniformizer_of_le_of_finite rels hrg h0 hϖ).2
  have hfree : Module.Free 𝒪 R := Module.free_of_finite_type_torsion_free'
  have hflat : Module.Flat 𝒪 R := Module.Flat.of_free
  let rels' : Fin g → MvPowerSeries (Fin g) 𝒪 := fun i ↦ rels (Fin.cast hrg_eq.symm i)
  exact ⟨hrg_eq, hreg, htf, hfree, hflat, ⟨inferInstance, hflat, g, rels',
    (show List.ofFn rels' = List.ofFn rels by subst hrg_eq; rfl) ▸ hreg,
    ⟨Ideal.quotientEquivAlgOfEq 𝒪 (span_range_cast_eq hrg_eq rels)⟩⟩⟩
/-- Over any DVR `𝒪` (without completeness), `R = 𝒪⟦X₁, …, X_g⟧ / (rels)` (`r ≤ g`) is LCI. -/
theorem isLocalCompleteIntersection_of_le_of_finite :
    let _ : IsLocalRing (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)) :=
      isLocalRing_quot_of_constantCoeff_eq_zero rels h0
    IsLocalRing.IsCompleteIntersection (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)) := by
  let S := MvPowerSeries (Fin g) 𝒪; let J := Ideal.span (Set.range rels); let R := S ⧸ J
  let _ : IsLocalRing R := isLocalRing_quot_of_constantCoeff_eq_zero rels h0
  have _ : IsNoetherianRing R := IsNoetherianRing.of_finite 𝒪 R
  have _ : IsRegularLocalRing S := MvPowerSeries.isRegularLocalRing_fin g 𝒪
  let Shat := AdicCompletion (maximalIdeal S) S
  have _ : IsRegularLocalRing Shat :=
    (TauCeti.AdicCompletion.isRegularLocalRing_iff (R := S)).mpr ‹_›
  have _ : Module.FaithfullyFlat S Shat := AdicCompletion.faithfullyFlat_of_isLocalRing S
  let rshat := (List.ofFn rels).map (algebraMap S Shat); let Jhat := J.map (algebraMap S Shat)
  have hJhat_eq : Jhat = Ideal.ofList rshat := by
    dsimp only [Jhat, J]; rw [Ideal.ofList, Ideal.map_span]; congr 1; ext x; simp [rshat]
  have hmaxS : (maximalIdeal S).map (algebraMap S Shat) = maximalIdeal Shat :=
    AdicCompletion.maximalIdeal_eq_map.symm
  have hmemhat : ∀ x ∈ rshat, x ∈ maximalIdeal Shat := fun _ hx ↦ by
    obtain ⟨_, hy, rfl⟩ := List.mem_map.mp hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact hmaxS ▸ Ideal.mem_map_of_mem _ (mem_maximalIdeal_of_constantCoeff_eq_zero (h0 i))
  have _ : IsLocalRing (Shat ⧸ Jhat) :=
    IsLocalRing.isLocalRing_quotient (hJhat_eq ▸ Ideal.span_le.mpr fun _ hx ↦ hmemhat _ hx)
  have hmaxR := IsLocalRing.map_maximalIdeal_of_surjective (mk J) mk_surjective
  have hmaxQ := IsLocalRing.map_maximalIdeal_of_surjective (mk Jhat) mk_surjective
  let f : R →ₐ[S] (Shat ⧸ Jhat) := liftₐ J ((mkₐ S Jhat).comp (Algebra.ofId S Shat)) fun _ hx ↦
    eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  have hf_max : maximalIdeal R ≤ (maximalIdeal (Shat ⧸ Jhat)).comap f := by
    rw [← hmaxR, Ideal.map_le_iff_le_comap]
    exact fun _ hs ↦ hmaxQ ▸ Ideal.mem_map_of_mem _ (hmaxS ▸ Ideal.mem_map_of_mem _ hs)
  have hbij : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap ((maximalIdeal (Shat ⧸ Jhat)) ^ n)
      f.toRingHom ((Ideal.pow_right_mono hf_max n).trans (Ideal.le_comap_pow _ n))) := fun n ↦
    ⟨Ideal.quotientMap_injective' fun r hr ↦ by
      obtain ⟨s, rfl⟩ := mk_surjective r
      change mk Jhat (algebraMap S Shat s) ∈ (maximalIdeal (Shat ⧸ Jhat)) ^ n at hr
      rw [← hmaxQ, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup, ← hmaxS, ← Ideal.map_pow,
        ← Ideal.map_sup, sup_comm] at hr
      have hmk := Ideal.mem_map_of_mem (mk J)
        ((Ideal.comap_map_eq_self_of_faithfullyFlat (B := Shat) (J ⊔ (maximalIdeal S) ^ n)).le hr)
      rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow, hmaxR] at hmk,
     fun z ↦ by
      obtain ⟨q, rfl⟩ := mk_surjective z; obtain ⟨x, rfl⟩ := mk_surjective q
      obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
        (IsNoetherian.noetherian (maximalIdeal S)) n x
      refine ⟨mk _ (mk J y), (Ideal.Quotient.eq.mpr ?_).symm⟩
      change mk Jhat x - mk Jhat (algebraMap S Shat y) ∈ (maximalIdeal (Shat ⧸ Jhat)) ^ n
      rw [← map_sub, ← hmaxQ, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (by rwa [← hmaxS, ← Ideal.map_pow])⟩
  have _ : Module.Finite Shat (Shat ⧸ Jhat) :=
    Module.Finite.of_surjective (mkₐ Shat Jhat).toLinearMap mk_surjective
  have _ : IsAdicComplete (maximalIdeal (Shat ⧸ Jhat)) (Shat ⧸ Jhat) :=
    IsAdicComplete.of_finite_of_isLocalRing Shat (Shat ⧸ Jhat)
  let eHat : AdicCompletion (maximalIdeal R) R ≃+* (Shat ⧸ Ideal.ofList rshat) :=
    (AlgEquiv.ofBijective (AdicCompletion.mapₐ f hf_max)
      (AdicCompletion.mapₐ_bijective f hf_max hbij)).toRingEquiv.trans
        ((AdicCompletion.ofAlgEquiv (maximalIdeal (Shat ⧸ Jhat))).symm.toRingEquiv.trans
          (Ideal.quotEquivOfEq hJhat_eq))
  exact ⟨inferInstance, Shat, inferInstance, inferInstance, rshat,
    isRegular_of_krullDim_add_length rshat hmemhat <| by
      rw [ringKrullDim_eq_of_ringEquiv eHat.symm, TauCeti.AdicCompletion.ringKrullDim_eq,
        ringKrullDim_quot_eq_one_of_finite rels h0, TauCeti.AdicCompletion.ringKrullDim_eq,
        MvPowerSeries.ringKrullDim_fin_eq_add, IsDiscreteValuationRing.ringKrullDim_eq_one 𝒪,
        List.length_map, List.length_ofFn, (eq_and_isRegular_of_le_of_finite rels hrg h0).1],
    ⟨eHat⟩⟩
end DVRPres
end OverDVR
/-! ### Section 2: Generic-Fiber Reducedness Descent, `R ≃ₐ[𝒪] T_m`, and Zero Cotangent Loss -/
/-- Functorial localization ring homomorphism `R[1/a] →+* T[1/φ(a)]` induced by `φ : R →+* T`. -/
@[expose] def awayMap {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T) (a : R) :
    Localization.Away a →+* Localization.Away (φ a) :=
  IsLocalization.Away.map (Localization.Away a) (Localization.Away (φ a)) φ a
/-- Evaluation of `awayMap φ a` on fractions `r / a^n`. -/
@[simp] theorem awayMap_mk' {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T) (a r : R)
    (n : ℕ) :
    awayMap φ a (IsLocalization.mk' (Localization.Away a) r
        (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) =
      IsLocalization.mk' (Localization.Away (φ a)) (φ r)
        (⟨(φ a) ^ n, n, rfl⟩ : Submonoid.powers (φ a)) := by
  simp only [awayMap, IsLocalization.Away.map, IsLocalization.map_mk']
  congr 1; exact Subtype.ext (map_pow φ a n)
/-- Surjectivity of `awayMap φ a` when `φ : R ↠ T` is surjective. -/
theorem awayMap_surjective {R T : Type*} [CommRing R] [CommRing T] {φ : R →+* T}
    (hφ : Function.Surjective φ) (a : R) : Function.Surjective (awayMap φ a) :=
  (IsLocalization.Away.map_surjective_iff ..).mpr fun y ↦ let ⟨r, hr⟩ := hφ y; ⟨r, 0, by simp [hr]⟩
/-- Injectivity of `awayMap` induced by a ring isomorphism `e : R ≃+* T`. -/
theorem awayMap_injective_of_ringEquiv {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) (a : R) : Function.Injective (awayMap e.toRingHom a) :=
  (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) z
    rw [awayMap_mk', IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨_, t, rfl⟩, ht⟩ := hz; dsimp only at ht; rw [← map_pow, ← map_mul] at ht
    exact (IsLocalization.mk'_eq_zero_iff _ _).mpr
      ⟨⟨a ^ t, t, rfl⟩, e.injective (ht.trans (map_zero e).symm)⟩
private theorem isReduced_away_of_isReduced {R : Type*} [CommRing R] [IsReduced R] (a : R) :
    IsReduced (Localization.Away a) := ⟨fun z ⟨m, hzm⟩ ↦ by
  rcases m with _ | m
  · rw [pow_zero] at hzm; rw [← mul_one z, hzm, mul_zero]
  · obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) z
    obtain ⟨⟨_, t, rfl⟩, ht⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp
      (by rwa [← IsLocalization.mk'_pow] at hzm : IsLocalization.mk' (Localization.Away a)
        (r ^ (m + 1)) ((⟨a ^ k, k, rfl⟩ : Submonoid.powers a) ^ (m + 1)) = 0)
    exact (IsLocalization.mk'_eq_zero_iff _ _).mpr ⟨⟨a ^ t, t, rfl⟩, IsReduced.eq_zero _
      ⟨m + 1, by rw [mul_pow, pow_succ, mul_assoc, ht, mul_zero]⟩⟩⟩
private theorem bijective_of_awayMap_injective_of_isSMulRegular {R T : Type*} [CommRing R]
    [CommRing T] {φ : R →+* T} {a : R} (hsurj : Function.Surjective φ)
    (hinj : Function.Injective (awayMap φ a)) (hreg : IsSMulRegular R a) :
    Function.Bijective φ := ⟨fun x y hxy ↦ sub_eq_zero.mp <| by
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq a ((hinj (by
    simp only [awayMap, IsLocalization.Away.map, IsLocalization.map_eq, map_sub, hxy, sub_self,
      map_zero] : awayMap φ a (algebraMap R _ (x - y)) = awayMap φ a 0)).trans (map_zero _).symm)
  exact (hreg.pow n) (by simpa [smul_eq_mul] using hn), hsurj⟩
/-- **Generic-Fiber Reducedness Descent** (`\label{psr:thm-reduced-descent}`): if `a : R` is
`R`-regular and `R[1/a]` is reduced, then `R` itself is reduced. -/
theorem isReduced_of_isReduced_away_of_isSMulRegular {R : Type*} [CommRing R] {a : R}
    (hreg : IsSMulRegular R a) [IsReduced (Localization.Away a)] : IsReduced R :=
  ⟨fun x ⟨m, hxm⟩ ↦ by
    have h0 : algebraMap R (Localization.Away a) x = algebraMap R (Localization.Away a) 0 := by
      rw [map_zero]; exact IsReduced.eq_zero _ ⟨m, by rw [← map_pow, hxm, map_zero]⟩
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq a h0
    exact (hreg.pow n) (by simpa [smul_eq_mul] using hn)⟩
/-- If `awayMap φ a : R[1/a] →+* T[1/φ(a)]` is injective and `T[1/φ(a)]` is reduced, then
`R[1/a]` is reduced. -/
theorem isReduced_away_of_awayMap_injective {R T : Type*} [CommRing R] [CommRing T]
    {φ : R →+* T} {a : R} (hinj : Function.Injective (awayMap φ a))
    [IsReduced (Localization.Away (φ a))] : IsReduced (Localization.Away a) :=
  ⟨fun _ ⟨m, hzm⟩ ↦ hinj <| by
    rw [map_zero]; exact IsReduced.eq_zero _ ⟨m, by rw [← map_pow, hzm, map_zero]⟩⟩
section ReducedAugHom
variable {𝒪 R : Type*} [CommRing 𝒪] [IsReduced 𝒪] [CommRing R] [Algebra 𝒪 R]
/-- Canonical augmentation `R^red := R ⧸ nilradical R →ₐ[𝒪] 𝒪` (`\label{psr:def-red-aug}`). -/
@[expose] def reducedAugmentAlgHom (π : R →ₐ[𝒪] 𝒪) : (R ⧸ nilradical R) →ₐ[𝒪] 𝒪 :=
  liftₐ (nilradical R) π fun _ hx ↦ by
    obtain ⟨n, hn⟩ := mem_nilradical.mp hx
    exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩
/-- Compatibility of `reducedAugmentAlgHom π` with the canonical projection `R ↠ R^red`. -/
@[simp] theorem reducedAugmentAlgHom_comp_mk (π : R →ₐ[𝒪] 𝒪) :
    (reducedAugmentAlgHom π).comp (mkₐ 𝒪 (nilradical R)) = π := AlgHom.ext fun _ ↦ rfl
/-- Pointwise evaluation of `reducedAugmentAlgHom π` on quotient classes. -/
@[simp] theorem reducedAugmentAlgHom_mk (π : R →ₐ[𝒪] 𝒪) (r : R) :
    reducedAugmentAlgHom π (mk (nilradical R) r) = π r := rfl
end ReducedAugHom
/-- When `R` is reduced, `R →ₐ[𝒪] R ⧸ nilradical R` is an `𝒪`-algebra isomorphism. -/
@[expose] def equivReducedOfIsReduced (𝒪 R : Type*) [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R]
    [IsReduced R] : R ≃ₐ[𝒪] (R ⧸ nilradical R) :=
  AlgEquiv.ofBijective (mkₐ 𝒪 (nilradical R))
    ⟨fun _ _ hxy ↦ sub_eq_zero.mp <| IsReduced.eq_zero _ (mem_nilradical.mp <|
      eq_zero_iff_mem.mp (by rw [map_sub, sub_eq_zero]; exact hxy)), mk_surjective⟩
/-- Evaluation of `equivReducedOfIsReduced 𝒪 R` is the canonical projection `mk (nilradical R)`. -/
@[simp] theorem equivReducedOfIsReduced_apply {𝒪 R : Type*} [CommRing 𝒪] [CommRing R]
    [Algebra 𝒪 R] [IsReduced R] (r : R) :
    equivReducedOfIsReduced 𝒪 R r = mk (nilradical R) r := rfl
section AugCotEquiv
variable {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R] [CommRing T] [Algebra 𝒪 R] [Algebra 𝒪 T]
/-- Functorial cotangent isomorphism induced by `e : R ≃ₐ[𝒪] T`. -/
@[expose] def augCotangentEquivOfAlgEquiv (e : R ≃ₐ[𝒪] T) (π_T : T →ₐ[𝒪] 𝒪) :
    (heckeAugIdeal (π_T.comp e.toAlgHom)).Cotangent ≃ₗ[𝒪] (heckeAugIdeal π_T).Cotangent :=
  LinearEquiv.ofBijective (augCotangentMap e.toAlgHom π_T) ⟨fun x y hxy ↦ by
    obtain ⟨u, rfl⟩ := (heckeAugIdeal (π_T.comp e.toAlgHom)).toCotangent_surjective x
    obtain ⟨v, rfl⟩ := (heckeAugIdeal (π_T.comp e.toAlgHom)).toCotangent_surjective y
    rw [augCotangentMap_toCotangent, augCotangentMap_toCotangent, ← sub_eq_zero, ← map_sub,
      Ideal.toCotangent_eq_zero] at hxy
    change e u.1 - e v.1 ∈ (heckeAugIdeal π_T) ^ 2 at hxy; rw [← map_sub] at hxy
    have hmap : (heckeAugIdeal π_T).map e.symm.toRingHom = heckeAugIdeal (π_T.comp e.toAlgHom) :=
      le_antisymm (Ideal.map_le_iff_le_comap.mpr fun t ht ↦ by
          change π_T (e (e.symm t)) = 0; rw [e.apply_symm_apply]; exact ht)
        (fun r hr ↦ by rw [← e.symm_apply_apply r]; exact Ideal.mem_map_of_mem _ hr)
    have hpre := Ideal.mem_map_of_mem e.symm.toRingHom hxy; rw [Ideal.map_pow, hmap] at hpre
    change e.symm (e (u.1 - v.1)) ∈ _ at hpre; rw [e.symm_apply_apply] at hpre
    rw [← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero]; exact hpre,
    augCotangentMap_surjective e.surjective π_T⟩
/-- Underlying linear map of `augCotangentEquivOfAlgEquiv` is `augCotangentMap e.toAlgHom π_T`. -/
@[simp] theorem augCotangentEquivOfAlgEquiv_toLinearMap (e : R ≃ₐ[𝒪] T) (π_T : T →ₐ[𝒪] 𝒪) :
    (augCotangentEquivOfAlgEquiv e π_T).toLinearMap = augCotangentMap e.toAlgHom π_T := rfl
/-- Evaluation of `augCotangentEquivOfAlgEquiv` on cotangent classes. -/
@[simp] theorem augCotangentEquivOfAlgEquiv_toCotangent (e : R ≃ₐ[𝒪] T) (π_T : T →ₐ[𝒪] 𝒪)
    (u : heckeAugIdeal (π_T.comp e.toAlgHom)) :
    augCotangentEquivOfAlgEquiv e π_T ((heckeAugIdeal (π_T.comp e.toAlgHom)).toCotangent u) =
      (heckeAugIdeal π_T).toCotangent ⟨e u.1, u.2⟩ := rfl
end AugCotEquiv
section ReducedCotEquiv
variable {𝒪 R : Type*} [CommRing 𝒪] [IsReduced 𝒪] [CommRing R] [Algebra 𝒪 R] [IsReduced R]
/-- **Zero Cotangent-Length Loss under Reducedness** (`\label{psr:thm-zero-cot-loss}`):
when `[IsReduced R]`, `R ↠ R^red` induces an `𝒪`-linear cotangent isomorphism. -/
@[expose] def cotangentEquivReducedOfIsReduced (π : R →ₐ[𝒪] 𝒪) :
    (heckeAugIdeal π).Cotangent ≃ₗ[𝒪] (heckeAugIdeal (reducedAugmentAlgHom π)).Cotangent :=
  let I := heckeAugIdeal π; let I_red := heckeAugIdeal (reducedAugmentAlgHom π)
  LinearEquiv.ofBijective (Submodule.liftQ ((I • ⊤ : Submodule R I).restrictScalars 𝒪)
      ((I_red.toCotangent.restrictScalars 𝒪).comp
        ({ toFun := fun u ↦ ⟨mk (nilradical R) u.1, u.2⟩
           map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
           map_smul' := fun c u ↦ Subtype.ext (map_smul (mkₐ 𝒪 (nilradical R)) c u.1) } :
          I →ₗ[𝒪] I_red))
      fun _ hz ↦ LinearMap.mem_ker.mpr <| Submodule.smul_induction_on
        ((Submodule.restrictScalars_mem ..).mp hz) (fun r hr y _ ↦ by
          change I_red.toCotangent ⟨mk (nilradical R) (r * y.1), _⟩ = 0
          rw [Ideal.toCotangent_eq_zero]; change mk (nilradical R) (r * y.1) ∈ I_red ^ 2
          rw [map_mul, pow_two]; exact Ideal.mul_mem_mul hr y.2)
          (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]) : I.Cotangent →ₗ[𝒪] I_red.Cotangent)
    ⟨fun x y hxy ↦ by
      obtain ⟨u, rfl⟩ := I.toCotangent_surjective x; obtain ⟨v, rfl⟩ := I.toCotangent_surjective y
      change I_red.toCotangent ⟨mk _ u.1, u.2⟩ = I_red.toCotangent ⟨mk _ v.1, v.2⟩ at hxy
      rw [← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero] at hxy
      change mk (nilradical R) u.1 - mk (nilradical R) v.1 ∈ I_red ^ 2 at hxy; rw [← map_sub] at hxy
      have hmap : I.map (equivReducedOfIsReduced 𝒪 R).toRingHom = I_red :=
        le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hr ↦ hr) fun q hq ↦ by
          obtain ⟨r, rfl⟩ := mk_surjective q; exact Ideal.mem_map_of_mem _ hq
      rw [← hmap, ← Ideal.map_pow] at hxy
      obtain ⟨_, hw, hwEq⟩ := (Ideal.mem_map_iff_of_surjective _ mk_surjective).mp hxy
      change I.toCotangent u = I.toCotangent v
      rw [← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero]; change u.1 - v.1 ∈ I ^ 2
      exact ((equivReducedOfIsReduced 𝒪 R).injective hwEq.symm) ▸ hw,
     fun y ↦ by
      obtain ⟨v, rfl⟩ := I_red.toCotangent_surjective y; obtain ⟨r, hr⟩ := mk_surjective v.1
      exact ⟨I.toCotangent ⟨r, by change reducedAugmentAlgHom π (mk _ r) = 0; rw [hr]; exact v.2⟩,
        congrArg I_red.toCotangent (Subtype.ext hr)⟩⟩
/-- Evaluation of `cotangentEquivReducedOfIsReduced` on cotangent classes. -/
@[simp] theorem cotangentEquivReducedOfIsReduced_toCotangent (π : R →ₐ[𝒪] 𝒪)
    (u : heckeAugIdeal π) :
    cotangentEquivReducedOfIsReduced π ((heckeAugIdeal π).toCotangent u) =
      (heckeAugIdeal (reducedAugmentAlgHom π)).toCotangent ⟨mk (nilradical R) u.1, u.2⟩ := rfl
/-- Exact zero cotangent-length loss under `[IsReduced R]`. -/
theorem cotangent_length_eq_reduced_of_isReduced (π : R →ₐ[𝒪] 𝒪) :
    Module.length 𝒪 (heckeAugIdeal π).Cotangent =
      Module.length 𝒪 (heckeAugIdeal (reducedAugmentAlgHom π)).Cotangent :=
  (cotangentEquivReducedOfIsReduced π).length_eq
end ReducedCotEquiv
section MasterDVRReducedness
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
/-- **Wiles–Lenstra–Diamond Complete-Intersection Reducedness over a DVR**
(`\label{psr:thm-dvr-ci-reduced}`). -/
theorem wiles_diamond_ci_reducedness_of_dvr_presentation {g r : ℕ}
    (rels : Fin r → MvPowerSeries (Fin g) 𝒪) (hrg : r ≤ g)
    (h0 : ∀ i : Fin r, constantCoeff (rels i) = 0)
    [Module.Finite 𝒪 (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels))]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    [IsReduced (Localization.Away
      (algebraMap 𝒪 (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)) ϖ))] :
    let R := MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)
    let _ : IsLocalRing R := isLocalRing_quot_of_constantCoeff_eq_zero rels h0
    let lamR : R →ₐ[𝒪] 𝒪 := hullAugmentAlgHom rels h0
    r = g ∧ IsRegular (MvPowerSeries (Fin g) 𝒪) (List.ofFn rels) ∧
      IsSMulRegular R (algebraMap 𝒪 R ϖ) ∧ IsSMulRegular R ϖ ∧
      Module.IsTorsionFree 𝒪 R ∧ Module.Free 𝒪 R ∧ Module.Flat 𝒪 R ∧
      Algebra.IsPowerSeriesCompleteIntersection 𝒪 R ∧ IsLocalRing.IsCompleteIntersection R ∧
      IsReduced R ∧
      Module.length 𝒪 (heckeAugIdeal lamR).Cotangent =
        Module.length 𝒪 (heckeAugIdeal (reducedAugmentAlgHom lamR)).Cotangent := by
  intro R _ lamR
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := finite_free_flat_ci_of_le_of_finite rels hrg h0
  obtain ⟨h7, h8⟩ := isSMulRegular_uniformizer_of_le_of_finite rels hrg h0 hϖ
  have _ : IsReduced R := isReduced_of_isReduced_away_of_isSMulRegular h7
  exact ⟨h1, h2, h7, h8, h3, h4, h5, h6, isLocalCompleteIntersection_of_le_of_finite rels hrg h0,
    ‹_›, cotangent_length_eq_reduced_of_isReduced lamR⟩
/-- **Wiles–Lenstra–Diamond `R ≃ₐ[𝒪] T_m` and Complete-Intersection Reducedness**
(`\label{psr:thm-dvr-ci-hecke-iso}`). -/
theorem wiles_diamond_ci_reducedness_and_hecke_iso {g r : ℕ}
    (rels : Fin r → MvPowerSeries (Fin g) 𝒪) (hrg : r ≤ g)
    (h0 : ∀ i : Fin r, constantCoeff (rels i) = 0)
    [Module.Finite 𝒪 (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels))]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {T_m : Type*} [CommRing T_m] [Algebra 𝒪 T_m]
    (φ : (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)) →ₐ[𝒪] T_m)
    (hφ_surj : Function.Surjective φ)
    (haway_inj : Function.Injective (awayMap φ.toRingHom
      (algebraMap 𝒪 (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)) ϖ)))
    [IsReduced (Localization.Away (φ (algebraMap 𝒪
      (MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)) ϖ)))] :
    let R := MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range rels)
    let _ : IsLocalRing R := isLocalRing_quot_of_constantCoeff_eq_zero rels h0
    let lamR : R →ₐ[𝒪] 𝒪 := hullAugmentAlgHom rels h0
    r = g ∧ IsRegular (MvPowerSeries (Fin g) 𝒪) (List.ofFn rels) ∧
      IsSMulRegular R (algebraMap 𝒪 R ϖ) ∧ IsSMulRegular R ϖ ∧
      Module.IsTorsionFree 𝒪 R ∧ Module.Free 𝒪 R ∧ Module.Flat 𝒪 R ∧
      Algebra.IsPowerSeriesCompleteIntersection 𝒪 R ∧ IsLocalRing.IsCompleteIntersection R ∧
      IsReduced R ∧ Function.Bijective φ ∧ Nonempty (R ≃ₐ[𝒪] T_m) ∧
      Module.Finite 𝒪 T_m ∧ Module.Flat 𝒪 T_m ∧
      IsReduced T_m ∧ Algebra.IsPowerSeriesCompleteIntersection 𝒪 T_m ∧
      Module.length 𝒪 (heckeAugIdeal lamR).Cotangent =
        Module.length 𝒪 (heckeAugIdeal (reducedAugmentAlgHom lamR)).Cotangent := by
  intro R _ lamR
  have _ : IsReduced (Localization.Away (algebraMap 𝒪 R ϖ)) :=
    isReduced_away_of_awayMap_injective haway_inj
  obtain ⟨hrg_eq, hreg, hregAlg, hregS, htf, hfree, hflat, hCI, hLocCI, hred, hcot⟩ :=
    wiles_diamond_ci_reducedness_of_dvr_presentation rels hrg h0 hϖ
  have hbij := bijective_of_awayMap_injective_of_isSMulRegular hφ_surj haway_inj hregAlg
  let eRT : R ≃ₐ[𝒪] T_m := AlgEquiv.ofBijective φ hbij
  exact ⟨hrg_eq, hreg, hregAlg, hregS, htf, hfree, hflat, hCI, hLocCI, hred, hbij, ⟨eRT⟩,
    Module.Finite.equiv eRT.toLinearEquiv,
    @Module.Flat.of_free 𝒪 T_m _ _ _ (Module.Free.of_equiv eRT.toLinearEquiv),
    ⟨fun t ⟨m, htm⟩ ↦ by
      rw [← eRT.apply_symm_apply t, ← map_pow] at htm
      rw [← eRT.apply_symm_apply t,
        hred.eq_zero _ ⟨m, eRT.injective (htm.trans (map_zero eRT).symm)⟩, map_zero]⟩,
    @Algebra.IsPowerSeriesCompleteIntersection.of_algEquiv 𝒪 R _ _ _ _ _ _ hCI eRT, hcot⟩
end MasterDVRReducedness
section PadicSpecialization
variable (ℓ : ℕ) [Fact ℓ.Prime]
/-- **`ℤ_[ℓ]` Wiles–Lenstra–Diamond CI Reducedness Theorem** (`\label{psr:thm-padic-ci-red}`). -/
theorem wiles_diamond_padic_ci_reducedness {g r : ℕ}
    (rels : Fin r → MvPowerSeries (Fin g) ℤ_[ℓ]) (hrg : r ≤ g)
    (h0 : ∀ i : Fin r, constantCoeff (rels i) = 0)
    [Module.Finite ℤ_[ℓ] (MvPowerSeries (Fin g) ℤ_[ℓ] ⧸ Ideal.span (Set.range rels))]
    [IsReduced (Localization.Away
      (algebraMap ℤ_[ℓ] (MvPowerSeries (Fin g) ℤ_[ℓ] ⧸ Ideal.span (Set.range rels)) (ℓ : ℤ_[ℓ])))] :
    let R := MvPowerSeries (Fin g) ℤ_[ℓ] ⧸ Ideal.span (Set.range rels)
    let _ : IsLocalRing R := isLocalRing_quot_of_constantCoeff_eq_zero rels h0
    let lamR : R →ₐ[ℤ_[ℓ]] ℤ_[ℓ] := hullAugmentAlgHom rels h0
    r = g ∧ IsRegular (MvPowerSeries (Fin g) ℤ_[ℓ]) (List.ofFn rels) ∧
      IsSMulRegular R (algebraMap ℤ_[ℓ] R (ℓ : ℤ_[ℓ])) ∧ IsSMulRegular R (ℓ : ℤ_[ℓ]) ∧
      Module.IsTorsionFree ℤ_[ℓ] R ∧ Module.Free ℤ_[ℓ] R ∧ Module.Flat ℤ_[ℓ] R ∧
      Algebra.IsPowerSeriesCompleteIntersection ℤ_[ℓ] R ∧
      IsLocalRing.IsCompleteIntersection R ∧ IsReduced R ∧
      Module.length ℤ_[ℓ] (heckeAugIdeal lamR).Cotangent =
        Module.length ℤ_[ℓ] (heckeAugIdeal (reducedAugmentAlgHom lamR)).Cotangent := by
  intro R _ lamR; exact wiles_diamond_ci_reducedness_of_dvr_presentation rels hrg h0
    (PadicInt.irreducible_p (p := ℓ))
/-- **`ℤ_[ℓ]` Wiles–Lenstra–Diamond `R ≃ₐ[ℤ_[ℓ]] T_m` Theorem**
(`\label{psr:thm-padic-ci-hecke}`). -/
theorem wiles_diamond_padic_ci_reducedness_hecke_iso {g r : ℕ}
    (rels : Fin r → MvPowerSeries (Fin g) ℤ_[ℓ]) (hrg : r ≤ g)
    (h0 : ∀ i : Fin r, constantCoeff (rels i) = 0)
    [Module.Finite ℤ_[ℓ] (MvPowerSeries (Fin g) ℤ_[ℓ] ⧸ Ideal.span (Set.range rels))]
    {T_m : Type*} [CommRing T_m] [Algebra ℤ_[ℓ] T_m]
    (φ : (MvPowerSeries (Fin g) ℤ_[ℓ] ⧸ Ideal.span (Set.range rels)) →ₐ[ℤ_[ℓ]] T_m)
    (hφ_surj : Function.Surjective φ)
    (haway_inj : Function.Injective (awayMap φ.toRingHom
      (algebraMap ℤ_[ℓ] (MvPowerSeries (Fin g) ℤ_[ℓ] ⧸ Ideal.span (Set.range rels)) (ℓ : ℤ_[ℓ]))))
    [IsReduced (Localization.Away (φ (algebraMap ℤ_[ℓ]
      (MvPowerSeries (Fin g) ℤ_[ℓ] ⧸ Ideal.span (Set.range rels)) (ℓ : ℤ_[ℓ]))))] :
    let R := MvPowerSeries (Fin g) ℤ_[ℓ] ⧸ Ideal.span (Set.range rels)
    let _ : IsLocalRing R := isLocalRing_quot_of_constantCoeff_eq_zero rels h0
    let lamR : R →ₐ[ℤ_[ℓ]] ℤ_[ℓ] := hullAugmentAlgHom rels h0
    r = g ∧ IsRegular (MvPowerSeries (Fin g) ℤ_[ℓ]) (List.ofFn rels) ∧
      IsSMulRegular R (algebraMap ℤ_[ℓ] R (ℓ : ℤ_[ℓ])) ∧ IsSMulRegular R (ℓ : ℤ_[ℓ]) ∧
      Module.IsTorsionFree ℤ_[ℓ] R ∧ Module.Free ℤ_[ℓ] R ∧ Module.Flat ℤ_[ℓ] R ∧
      Algebra.IsPowerSeriesCompleteIntersection ℤ_[ℓ] R ∧ IsLocalRing.IsCompleteIntersection R ∧
      IsReduced R ∧ Function.Bijective φ ∧ Nonempty (R ≃ₐ[ℤ_[ℓ]] T_m) ∧
      Module.Finite ℤ_[ℓ] T_m ∧ Module.Flat ℤ_[ℓ] T_m ∧
      IsReduced T_m ∧ Algebra.IsPowerSeriesCompleteIntersection ℤ_[ℓ] T_m ∧
      Module.length ℤ_[ℓ] (heckeAugIdeal lamR).Cotangent =
        Module.length ℤ_[ℓ] (heckeAugIdeal (reducedAugmentAlgHom lamR)).Cotangent := by
  intro R _ lamR
  exact wiles_diamond_ci_reducedness_and_hecke_iso rels hrg h0
    (PadicInt.irreducible_p (p := ℓ)) φ hφ_surj haway_inj
end PadicSpecialization
/-! ### Section 3: Framed-Variable Specialization Lemma -/
section GeneralBase
/-- Specialization `𝒪⟦X₁, …, X_g, T₁, …, T_f⟧ →ₐ[𝒪] 𝒪⟦X₁, …, X_g⟧` setting framing variables
`T₁, …, T_f` to zero (`\label{psr:def-kill-framing}`). -/
@[expose] def killFramingVars (𝒪 : Type*) [CommRing 𝒪] (g f : ℕ) :
    MvPowerSeries (Fin (g + f)) 𝒪 →ₐ[𝒪] MvPowerSeries (Fin g) 𝒪 :=
  MvPowerSeries.killCompl (Fin.castAddEmb f)
/-- Framing-variable ideal `(T₁, …, T_f)` in `𝒪⟦X₁, …, X_g, T₁, …, T_f⟧`. -/
@[expose] def framingVarIdeal (𝒪 : Type*) [CommRing 𝒪] (g f : ℕ) :
    Ideal (MvPowerSeries (Fin (g + f)) 𝒪) :=
  Ideal.span (Set.range fun j : Fin f ↦ (X (Fin.natAddEmb g j) : MvPowerSeries (Fin (g + f)) 𝒪))
variable {𝒪 : Type u} [CommRing 𝒪]
/-- `killFramingVars 𝒪 g f` preserves vanishing constant coefficients. -/
@[simp] theorem constantCoeff_killFramingVars {g f : ℕ} (s : MvPowerSeries (Fin (g + f)) 𝒪) :
    constantCoeff (killFramingVars 𝒪 g f s) = constantCoeff s := by
  change coeff 0 (MvPowerSeries.killCompl (Fin.castAddEmb f) s) = coeff 0 s
  rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]
/-- `killFramingVars 𝒪 g f` is surjective with right inverse `rename (Fin.castAddEmb f)`. -/
theorem killFramingVars_surjective (g f : ℕ) :
    Function.Surjective (killFramingVars 𝒪 g f) := fun ψ ↦
  ⟨MvPowerSeries.rename (Fin.castAddEmb f) ψ, MvPowerSeries.killCompl_rename_app ψ⟩
@[simp] theorem killFramingVars_X_castAdd {g f : ℕ} (i : Fin g) :
    killFramingVars 𝒪 g f (X (Fin.castAdd f i)) = X i := MvPowerSeries.killCompl_X i
@[simp] theorem killFramingVars_X_natAdd {g f : ℕ} (j : Fin f) :
    killFramingVars 𝒪 g f (X (Fin.natAdd g j)) = 0 :=
  MvPowerSeries.killCompl_X_eq_zero fun ⟨_, hi⟩ ↦ by
    have := congrArg Fin.val hi; simp at this; omega
theorem killFramingVars_X_castAddEmb {g f : ℕ} (i : Fin g) :
    killFramingVars 𝒪 g f (X (Fin.castAddEmb f i)) = X i := killFramingVars_X_castAdd i
theorem killFramingVars_X_natAddEmb {g f : ℕ} (j : Fin f) :
    killFramingVars 𝒪 g f (X (Fin.natAddEmb g j)) = 0 := killFramingVars_X_natAdd j
/-- Kernel of `killFramingVars 𝒪 g f` is precisely `framingVarIdeal 𝒪 g f`. -/
theorem ker_killFramingVars (g f : ℕ) :
    RingHom.ker (killFramingVars 𝒪 g f).toRingHom = framingVarIdeal 𝒪 g f := by
  classical
  refine le_antisymm (fun φ hφ ↦ ?_) (Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸
    killFramingVars_X_natAdd j)
  rw [RingHom.mem_ker] at hφ
  have hzero : ∀ m : Fin (g + f) →₀ ℕ, (∀ j : Fin f, m (Fin.natAddEmb g j) = 0) → coeff m φ = 0 :=
    fun m hm ↦ by
      let m' := Finsupp.comapDomain (Fin.castAddEmb f) m (Fin.castAddEmb f).injective.injOn
      have heq : Finsupp.embDomain (Fin.castAddEmb f) m' = m := Finsupp.ext <| Fin.addCases
        (fun i ↦ by rw [show Fin.castAdd f i = Fin.castAddEmb f i from rfl,
          Finsupp.embDomain_apply_self]; exact Finsupp.comapDomain_apply _ _ _ _)
        (fun j ↦ by rw [show Fin.natAdd g j = Fin.natAddEmb g j from rfl,
          Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨_, hi⟩ ↦ by
            have := congrArg Fin.val hi; simp at this; omega, hm j])
      have hc : coeff m' (MvPowerSeries.killCompl (Fin.castAddEmb f) φ) = 0 :=
        congrArg (coeff m') hφ
      rwa [MvPowerSeries.coeff_killCompl, heq] at hc
  let ψ : Fin f → MvPowerSeries (Fin (g + f)) 𝒪 := fun j m ↦
    if ∀ j' < j, m (Fin.natAddEmb g j') = 0 then coeff (m + Finsupp.single (Fin.natAddEmb g j) 1) φ
    else 0
  have hle_iff : ∀ (i : Fin (g + f)) (m : Fin (g + f) →₀ ℕ), Finsupp.single i 1 ≤ m ↔ m i ≠ 0 :=
    fun i m ↦ ⟨fun h ↦ Nat.one_le_iff_ne_zero.mp (by simpa using Finsupp.le_def.mp h i),
      fun h k ↦ by
        rw [Finsupp.single_apply]; split_ifs with hik
        · subst hik; omega
        · exact Nat.zero_le _⟩
  have hcoeffX : ∀ (i : Fin (g + f)) (s : MvPowerSeries (Fin (g + f)) 𝒪) (m),
      coeff m (X i * s) = if m i ≠ 0 then coeff (m - Finsupp.single i 1) s else 0 := fun i s m ↦ by
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    by_cases h : m i ≠ 0 <;> simp [h, hle_iff i m]
  rw [show φ = ∑ j : Fin f, X (Fin.natAddEmb g j) * ψ j by
    ext m; rw [map_sum]
    by_cases hall : ∀ j : Fin f, m (Fin.natAddEmb g j) = 0
    · rw [hzero m hall]
      exact (Finset.sum_eq_zero fun j _ ↦ by
        rw [hcoeffX, ite_eq_right fun h ↦ absurd (hall j) h]).symm
    · push Not at hall
      let S := Finset.univ.filter fun j : Fin f ↦ m (Fin.natAddEmb g j) ≠ 0
      have hS : S.Nonempty := ⟨hall.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hall.choose_spec⟩⟩
      let j₀ := S.min' hS
      have hj₀_ne : m (Fin.natAddEmb g j₀) ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hj₀_min : ∀ j' < j₀, m (Fin.natAddEmb g j') = 0 := fun j' hj' ↦ by_contra fun hne ↦
        not_le_of_gt hj' (Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      symm; rw [Finset.sum_eq_single j₀]
      · rw [hcoeffX, ite_eq_left_iff.mpr fun h ↦ absurd hj₀_ne h]
        change (if ∀ j' < j₀, _ then coeff (_ + _) φ else 0) = coeff m φ
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun j' hj' ↦ by
            rw [Finsupp.tsub_apply, hj₀_min j' hj', Nat.zero_sub]) h,
          tsub_add_cancel_of_le ((hle_iff _ m).mpr hj₀_ne)]
      · intro j _ hjne; rw [hcoeffX]
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · rw [hj₀_min j hlt]; simp
        · split_ifs with hne
          · exact ite_eq_right fun hall' ↦ absurd (by
              have h0 := hall' j₀ hgt
              rwa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (fun h ↦
                (ne_of_lt hgt) ((Fin.natAddEmb g).injective h)), Nat.sub_zero] at h0) hj₀_ne
          · rfl
      · exact fun h ↦ absurd (Finset.mem_univ j₀) h]
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right (ψ j) _ (Ideal.subset_span ⟨j, rfl⟩)
/-- Ideal of `R^□` generated by the `f` framing variables (`\label{psr:def-framed-ideal}`). -/
@[expose] def framedVarIdeal {g f r : ℕ} (rels_fr : Fin r → MvPowerSeries (Fin (g + f)) 𝒪) :
    Ideal (MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) :=
  (framingVarIdeal 𝒪 g f).map (mk (Ideal.span (Set.range rels_fr)))
/-- **Framed-Variable Specialization Isomorphism** (`\label{psr:def-framed-spec-equiv}`):
`R^□ / (T₁, …, T_f) ≃ₐ[𝒪] 𝒪⟦X₁, …, X_g⟧ / (killFramingVars ∘ rels_fr)`. -/
@[expose] def framedSpecializationEquiv {g f r : ℕ}
    (rels_fr : Fin r → MvPowerSeries (Fin (g + f)) 𝒪) :
    ((MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) ⧸
        framedVarIdeal rels_fr) ≃ₐ[𝒪]
      (MvPowerSeries (Fin g) 𝒪 ⧸
        Ideal.span (Set.range (killFramingVars 𝒪 g f ∘ rels_fr))) := by
  let J_fr := Ideal.span (Set.range rels_fr)
  let J_spec := Ideal.span (Set.range (killFramingVars 𝒪 g f ∘ rels_fr))
  let ψ := (mkₐ 𝒪 J_spec).comp (killFramingVars 𝒪 g f)
  have hker_ψ : RingHom.ker ψ.toRingHom = J_fr ⊔ framingVarIdeal 𝒪 g f := by
    have hmap : J_fr.map (killFramingVars 𝒪 g f).toRingHom = J_spec := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    ext s; rw [RingHom.mem_ker]
    change mk J_spec (killFramingVars 𝒪 g f s) = 0 ↔ s ∈ J_fr ⊔ framingVarIdeal 𝒪 g f
    rw [eq_zero_iff_mem, ← ker_killFramingVars g f]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · obtain ⟨y, hyJ, hyEq⟩ := (Ideal.mem_map_iff_of_surjective _
        (killFramingVars_surjective g f)).mp (hmap.symm ▸ hs)
      exact (show y + (s - y) = s by ring) ▸ Submodule.add_mem_sup hyJ
        (by rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr hyEq.symm)
    · rw [Submodule.mem_sup] at hs; obtain ⟨y, hyJ, z, hzK, rfl⟩ := hs
      rw [map_add, show killFramingVars 𝒪 g f z = 0 from RingHom.mem_ker.mp hzK, add_zero]
      exact hmap ▸ Ideal.mem_map_of_mem _ hyJ
  exact ((Ideal.quotientEquivAlgOfEq 𝒪 (show framedVarIdeal rels_fr =
      (J_fr ⊔ framingVarIdeal 𝒪 g f).map (mk J_fr) by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]; rfl)).trans
    (DoubleQuot.quotQuotEquivQuotOfLEₐ 𝒪 le_sup_left)).trans
      ((Ideal.quotientEquivAlgOfEq 𝒪 hker_ψ.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective
          (mk_surjective.comp (killFramingVars_surjective g f))))
/-- Action of `framedSpecializationEquiv` on double-quotient classes. -/
@[simp] theorem framedSpecializationEquiv_mk_mk {g f r : ℕ}
    (rels_fr : Fin r → MvPowerSeries (Fin (g + f)) 𝒪) (s : MvPowerSeries (Fin (g + f)) 𝒪) :
    framedSpecializationEquiv rels_fr (mk (framedVarIdeal rels_fr)
        (mk (Ideal.span (Set.range rels_fr)) s)) =
      mk (Ideal.span (Set.range (killFramingVars 𝒪 g f ∘ rels_fr)))
        (killFramingVars 𝒪 g f s) := rfl
section FramedAug
variable {g f r : ℕ} (rels_fr : Fin r → MvPowerSeries (Fin (g + f)) 𝒪)
variable (h0 : ∀ i : Fin r, constantCoeff (rels_fr i) = 0)
/-- Canonical augmentation on `R^□ / (T₁, …, T_f)` transported along `framedSpecializationEquiv`. -/
@[expose] def framedSpecAugmentAlgHom :
    ((MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) ⧸
        framedVarIdeal rels_fr) →ₐ[𝒪] 𝒪 :=
  (hullAugmentAlgHom (killFramingVars 𝒪 g f ∘ rels_fr) fun i ↦ by
    change constantCoeff (killFramingVars 𝒪 g f (rels_fr i)) = 0
    rw [constantCoeff_killFramingVars, h0 i]).comp (framedSpecializationEquiv rels_fr).toAlgHom
/-- Pointwise evaluation of `framedSpecAugmentAlgHom` on quotient classes. -/
@[simp] theorem framedSpecAugmentAlgHom_mk
    (x : MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) :
    framedSpecAugmentAlgHom rels_fr h0 (mk (framedVarIdeal rels_fr) x) =
      hullAugmentAlgHom rels_fr h0 x := by
  obtain ⟨s, rfl⟩ := mk_surjective x; exact constantCoeff_killFramingVars s
/-- Compatibility of `framedSpecAugmentAlgHom` with `hullAugmentAlgHom rels_fr h0`. -/
@[simp] theorem framedSpecAugmentAlgHom_comp_mk :
    (framedSpecAugmentAlgHom rels_fr h0).comp (mkₐ 𝒪 (framedVarIdeal rels_fr)) =
      hullAugmentAlgHom rels_fr h0 :=
  AlgHom.ext fun x ↦ framedSpecAugmentAlgHom_mk rels_fr h0 x
/-- **Framed-Specialization Cotangent Surjectivity** (`\label{psr:thm-framed-cot-surj}`). -/
theorem framed_specialization_cotangent_surj :
    let R_spec := (MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) ⧸
      framedVarIdeal rels_fr
    Function.Surjective (augCotangentMap (𝒪 := 𝒪) (T := R_spec) (mkₐ 𝒪 (framedVarIdeal rels_fr))
        (framedSpecAugmentAlgHom rels_fr h0)) ∧
      Module.length 𝒪
          (heckeAugIdeal (𝒪 := 𝒪) (𝕋 := R_spec) (framedSpecAugmentAlgHom rels_fr h0)).Cotangent ≤
        Module.length 𝒪 (heckeAugIdeal (hullAugmentAlgHom rels_fr h0)).Cotangent := by
  intro R_spec
  have hsurj := augCotangentMap_surjective (𝒪 := 𝒪) (T := R_spec)
    (φ := mkₐ 𝒪 (framedVarIdeal rels_fr)) mk_surjective (framedSpecAugmentAlgHom rels_fr h0)
  have hle := Module.length_le_of_surjective _ hsurj
  rw [framedSpecAugmentAlgHom_comp_mk] at hle; exact ⟨hsurj, hle⟩
end FramedAug
private lemma linPart_mul_of_right_constantCoeff_zero {g : ℕ}
    (u v : MvPowerSeries (Fin g) 𝒪) (hv0 : constantCoeff v = 0) (j : Fin g) :
    coeff (Finsupp.single j 1) (u * v) = constantCoeff u * coeff (Finsupp.single j 1) v := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, Finsupp.single j 1)]
  · rfl
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = Finsupp.single j 1 := Finset.mem_antidiagonal.mp hab
    have hsum_at : ∀ k, a k + b k = (Finsupp.single j 1) k := fun k ↦
      congrArg (fun m : Fin g →₀ ℕ ↦ m k) hsum
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (by have := hsum_at j; simp at this; omega : b j ≤ 1) with hb0 | hb1
    · have hb_zero : b = 0 := Finsupp.ext fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; exact hb0
        · have := hsum_at k; rw [Finsupp.single_eq_of_ne hkj] at this; simp; omega
      rw [hb_zero]; change coeff a u * constantCoeff v = 0; rw [hv0, mul_zero]
    · have ha_zero : a = 0 := Finsupp.ext fun k ↦ by
        have := hsum_at k; by_cases hkj : k = j
        · subst hkj; rw [Finsupp.single_eq_same] at this; simp; omega
        · rw [Finsupp.single_eq_of_ne hkj] at this; simp; omega
      exact (hne (Prod.ext ha_zero (by simpa [ha_zero] using hsum))).elim
  · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (zero_add _))).elim
private lemma span_linPart_eq_range {g r : ℕ} (rels : Fin r → MvPowerSeries (Fin g) 𝒪)
    (h0 : ∀ i : Fin r, constantCoeff (rels i) = 0) :
    let J := Ideal.span (Set.range rels)
    let linPart : MvPowerSeries (Fin g) 𝒪 →ₗ[𝒪] (Fin g → 𝒪) :=
      LinearMap.pi fun j : Fin g ↦ coeff (Finsupp.single j 1)
    ((RingHom.ker (mkₐ 𝒪 J).toRingHom).restrictScalars 𝒪).map linPart =
      Submodule.span 𝒪 (Set.range fun i : Fin r ↦ linPart (rels i)) := by
  intro J linPart
  have hJ0 : ∀ s ∈ J, constantCoeff s = 0 := fun _ hs ↦
    (Ideal.span_le (I := RingHom.ker constantCoeff)).mpr (by rintro _ ⟨i, rfl⟩; exact h0 i) hs
  rw [show RingHom.ker (mkₐ 𝒪 J).toRingHom = J from Ideal.mk_ker]
  refine le_antisymm (fun _ ⟨s, hs, hse⟩ ↦ hse ▸ Submodule.span_induction
    (fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨i, rfl⟩) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun u x hx ih ↦ by
      rw [show linPart (u • x) = constantCoeff u • linPart x from funext fun j ↦
        linPart_mul_of_right_constantCoeff_zero u x (hJ0 x hx) j]
      exact Submodule.smul_mem _ _ ih) hs)
    (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨rels i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩)
/-- Relations lifted from unframed power series via `MvPowerSeries.rename (Fin.castAddEmb f)`
automatically have zero linear part in every framing variable. -/
theorem coeff_framingVar_rename_castAdd_eq_zero {g f : ℕ}
    (s : MvPowerSeries (Fin g) 𝒪) (j : Fin f) :
    coeff (Finsupp.single (Fin.natAddEmb g j) 1)
      (MvPowerSeries.rename (Fin.castAddEmb f) s) = 0 :=
  MvPowerSeries.coeff_rename_eq_zero (f := Fin.castAddEmb f) s fun ⟨_, hm⟩ ↦ by
    have hval := congrArg (fun d : Fin (g + f) →₀ ℕ ↦ d (Fin.natAddEmb g j)) hm
    rw [Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range] at hval
    · exact absurd hval (by decide)
    · rintro ⟨_, hi⟩; have hv := congrArg Fin.val hi; simp at hv; omega
section CotSplit
variable {g f r : ℕ} (rels_fr : Fin r → MvPowerSeries (Fin (g + f)) 𝒪)
variable (h0 : ∀ i : Fin r, constantCoeff (rels_fr i) = 0)
private lemma framingVarIdeal_mem_sq_of_linPart_eq_zero
    {t : MvPowerSeries (Fin (g + f)) 𝒪} (ht : t ∈ framingVarIdeal 𝒪 g f)
    (hlin : ∀ j : Fin f, coeff (Finsupp.single (Fin.natAddEmb g j) 1) t = 0) :
    mk (Ideal.span (Set.range rels_fr)) t ∈
      (heckeAugIdeal (hullAugmentAlgHom rels_fr h0)) ^ 2 := by
  obtain ⟨ψ, hψ⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
  have hψ0 : ∀ k : Fin f, constantCoeff (ψ k) = 0 := fun k ↦ by
    have hc := congrArg (coeff (Finsupp.single (Fin.natAddEmb g k) 1)) hψ.symm
    rw [hlin k, map_sum, Finset.sum_eq_single k] at hc
    · rw [linPart_mul_of_right_constantCoeff_zero _ _ (MvPowerSeries.constantCoeff_X _),
        MvPowerSeries.coeff_index_single_self_X, mul_one] at hc; exact hc.symm
    · intro j _ hjk
      rw [linPart_mul_of_right_constantCoeff_zero _ _ (MvPowerSeries.constantCoeff_X _),
        MvPowerSeries.coeff_X, ite_eq_right fun h ↦ absurd ((Fin.natAddEmb g).injective
          (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) h).symm) hjk, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  rw [← hψ, map_sum]; refine Ideal.sum_mem _ fun k _ ↦ by
    rw [map_mul, pow_two]; exact Ideal.mul_mem_mul (hψ0 k) (MvPowerSeries.constantCoeff_X _)
variable (hlin_fr : ∀ (i : Fin r) (j : Fin f),
  coeff (Finsupp.single (Fin.natAddEmb g j) 1) (rels_fr i) = 0)
/-- **Exact Framed Cotangent Splitting** (`\label{psr:thm-framed-cot-split}`): when every framed
relation `rels_fr i` has zero linear part in the framing variables, `Cotangent(R^□)` splits as
`Cotangent(R^□ / (T₁, …, T_f)) × (Fin f → 𝒪)`. -/
@[expose] def framedSpecializationCotangentSplit :
    (heckeAugIdeal (hullAugmentAlgHom rels_fr h0)).Cotangent ≃ₗ[𝒪]
      (heckeAugIdeal (𝒪 := 𝒪)
        (𝕋 := (MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) ⧸
          framedVarIdeal rels_fr)
        (framedSpecAugmentAlgHom rels_fr h0)).Cotangent × (Fin f → 𝒪) :=
  let liftCot : ∀ {R M : Type u} [CommRing R] [Algebra 𝒪 R] [AddCommGroup M] [Module 𝒪 M]
      (I : Ideal R) (g : I →ₗ[𝒪] M),
      (∀ (a : R) (_ : a ∈ I) (y : I), g ⟨a * y.1, I.mul_mem_left a y.2⟩ = 0) →
      I.Cotangent →ₗ[𝒪] M := fun {R _} _ _ _ _ I g hg ↦
    Submodule.liftQ ((I • ⊤ : Submodule R I).restrictScalars 𝒪) g fun _ hz ↦
      LinearMap.mem_ker.mpr <| Submodule.smul_induction_on
        ((Submodule.restrictScalars_mem ..).mp hz) (fun a ha y _ ↦ hg a ha y)
        fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]
  let mkCot : ∀ {A B : Type u} [CommRing A] [Algebra 𝒪 A] [CommRing B] [Algebra 𝒪 B]
      (f : A →ₐ[𝒪] B) (I : Ideal A) (J : Ideal B) (hIJ : ∀ x ∈ I, f x ∈ J),
      I.Cotangent →ₗ[𝒪] J.Cotangent := fun {A B} _ _ _ _ f I J hIJ ↦
    liftCot I ({
      toFun := fun u ↦ J.toCotangent ⟨f u.1, hIJ u.1 u.2⟩
      map_add' := fun u v ↦ (congrArg J.toCotangent
        (Subtype.ext (map_add f u.1 v.1))).trans (map_add J.toCotangent _ _)
      map_smul' := fun c u ↦ (congrArg J.toCotangent (Subtype.ext ((map_smul f c u.1).trans
          (Algebra.smul_def c (f u.1))) : (⟨f (c • u.1),
            hIJ _ ((I.restrictScalars 𝒪).smul_mem c u.2)⟩ : J) =
          algebraMap 𝒪 B c • ⟨f u.1, hIJ u.1 u.2⟩)).trans
        ((J.toCotangent.map_smul (algebraMap 𝒪 B c) _).trans
          (IsScalarTower.algebraMap_smul B c _)) } : I →ₗ[𝒪] J.Cotangent) fun a ha y ↦
      (Ideal.toCotangent_eq_zero J _).mpr <| by
        change f (a * y.1) ∈ J ^ 2; rw [map_mul, pow_two]
        exact Ideal.mul_mem_mul (hIJ a ha) (hIJ y.1 y.2)
  let J_fr := hullRelationIdeal rels_fr; let I_fr := heckeAugIdeal (hullAugmentAlgHom rels_fr h0)
  let R_spec := (MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) ⧸
    framedVarIdeal rels_fr
  let I_sp := heckeAugIdeal (𝒪 := 𝒪) (𝕋 := R_spec) (framedSpecAugmentAlgHom rels_fr h0)
  let fwd₁ : I_fr.Cotangent →ₗ[𝒪] I_sp.Cotangent :=
    @mkCot (MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) R_spec
      (Ideal.Quotient.commRing _) (Ideal.Quotient.algebra 𝒪)
      (Ideal.Quotient.commRing _) (Ideal.Quotient.algebra 𝒪)
      (mkₐ 𝒪 (framedVarIdeal rels_fr)) I_fr I_sp fun x hx ↦
        (framedSpecAugmentAlgHom_mk rels_fr h0 x).trans hx
  let linFrS : MvPowerSeries (Fin (g + f)) 𝒪 →ₗ[𝒪] (Fin f → 𝒪) :=
    LinearMap.pi fun j : Fin f ↦ coeff (Finsupp.single (Fin.natAddEmb g j) 1)
  let linFrR : (MvPowerSeries (Fin (g + f)) 𝒪 ⧸ J_fr) →ₗ[𝒪] (Fin f → 𝒪) :=
    Submodule.liftQ (J_fr.restrictScalars 𝒪) linFrS fun _ hs ↦ LinearMap.mem_ker.mpr <|
      Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ funext (hlin_fr i)) (map_zero _)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]) (fun u z hz ih ↦ funext fun j ↦ by
          have hz0 : constantCoeff z = 0 := (Ideal.span_le (I := RingHom.ker constantCoeff)).mpr
            (by rintro _ ⟨i, rfl⟩; exact h0 i) hz
          rw [smul_eq_mul, LinearMap.pi_apply, linPart_mul_of_right_constantCoeff_zero u z hz0,
            show coeff (Finsupp.single (Fin.natAddEmb g j) 1) z = 0 from congrFun ih j,
            mul_zero]; rfl) hs
  let fwd₂ : I_fr.Cotangent →ₗ[𝒪] (Fin f → 𝒪) :=
    liftCot I_fr (linFrR.comp (I_fr.subtype.restrictScalars 𝒪)) fun a ha y ↦ by
      obtain ⟨u, rfl⟩ := mk_surjective a; obtain ⟨v, hv⟩ := mk_surjective y.1
      change linFrR (mk J_fr u * y.1) = 0; rw [← hv, ← map_mul]
      exact funext fun j ↦ by
        change coeff (Finsupp.single (Fin.natAddEmb g j) 1) (u * v) = 0
        rw [linPart_mul_of_right_constantCoeff_zero u v (by have := y.2; rwa [← hv] at this),
          show constantCoeff u = 0 from ha, zero_mul]
  LinearEquiv.ofBijective (LinearMap.prod fwd₁ fwd₂)
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨u, rfl⟩ := I_fr.toCotangent_surjective x
    let I_fr' : Ideal (MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) := I_fr
    let u' : MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr) := u.1
    have hI_sp : I_sp = I_fr'.map (mk (framedVarIdeal rels_fr)) := le_antisymm (fun q hq ↦ by
        obtain ⟨r, rfl⟩ := mk_surjective q
        exact Ideal.mem_map_of_mem _ ((framedSpecAugmentAlgHom_mk rels_fr h0 r).symm.trans hq))
      (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ (framedSpecAugmentAlgHom_mk rels_fr h0 r).trans hr)
    have hspec_sq : mk (framedVarIdeal rels_fr) u' ∈ I_sp ^ 2 :=
      (Ideal.toCotangent_eq_zero _ _).mp (congrArg Prod.fst hx)
    obtain ⟨y, hy2, z, hzF, hyz⟩ := Submodule.mem_sup.mp ((fun {A : Type _} [CommRing A]
        (K I : Ideal A) (x : A) (h : mk K x ∈ I.map (mk K) ^ 2) ↦ show x ∈ I ^ 2 ⊔ K by
      rw [← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup] at h; exact h)
      (framedVarIdeal rels_fr) I_fr' u' (by rw [hI_sp] at hspec_sq; exact hspec_sq))
    obtain ⟨t, htF, rfl⟩ := (Ideal.mem_map_iff_of_surjective
      (mk (Ideal.span (Set.range rels_fr))) mk_surjective).mp hzF
    let y' : MvPowerSeries (Fin (g + f)) 𝒪 ⧸ J_fr := y
    have hlin_y : linFrR y' = 0 :=
      (congrArg fwd₂ ((Ideal.toCotangent_eq_zero I_fr
        ⟨y', Ideal.pow_le_self (by decide) hy2⟩).mpr hy2)).trans (map_zero fwd₂)
    have hlin_t : linFrS t = 0 := by
      change linFrR (mk J_fr t) = 0; rw [show mk J_fr t = u.1 - y' from eq_sub_of_add_eq' hyz,
        map_sub, show linFrR u.1 = 0 from congrArg Prod.snd hx, hlin_y, sub_zero]
    exact (Ideal.toCotangent_eq_zero _ _).mpr <| by
      rw [← show y' + mk J_fr t = u.1 from hyz]; exact add_mem (hy2 : y' ∈ I_fr ^ 2)
        (framingVarIdeal_mem_sq_of_linPart_eq_zero rels_fr h0 htF (fun j ↦ congrFun hlin_t j)),
    fun ⟨y, w⟩ ↦ by
      obtain ⟨v, rfl⟩ := I_sp.toCotangent_surjective y; obtain ⟨r, hr⟩ := mk_surjective v.1
      let r' : MvPowerSeries (Fin (g + f)) 𝒪 ⧸ J_fr := r
      let d : Fin f → 𝒪 := fun j ↦ linFrR r' j - w j
      let fd : MvPowerSeries (Fin (g + f)) 𝒪 :=
        ∑ j : Fin f, C (d j) * (X (Fin.natAddEmb g j) : MvPowerSeries (Fin (g + f)) 𝒪)
      refine ⟨I_fr.toCotangent ⟨r' - mk J_fr fd, sub_mem
        ((framedSpecAugmentAlgHom_mk rels_fr h0 r).symm.trans (hr ▸ v.2))
        (show constantCoeff fd = 0 by
          rw [map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [constantCoeff_X])⟩,
        Prod.ext (congrArg I_sp.toCotangent (Subtype.ext <| by
          change mk (framedVarIdeal rels_fr) (r - mk (Ideal.span (Set.range rels_fr)) fd) = v.1
          have hfd_mem : mk (Ideal.span (Set.range rels_fr)) fd ∈ framedVarIdeal rels_fr :=
            Ideal.mem_map_of_mem _ (Ideal.sum_mem (framingVarIdeal 𝒪 g f) fun j _ ↦
              Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
          rw [map_sub, hr, eq_zero_iff_mem.mpr hfd_mem, sub_zero]))
        (funext fun j ↦ by
          change linFrR (r' - mk J_fr fd) j = w j; rw [map_sub, Pi.sub_apply]
          have hlin_fd : linFrS fd j = d j := by
            change coeff (Finsupp.single (Fin.natAddEmb g j) 1) fd = d j
            rw [map_sum, Finset.sum_eq_single j]
            · rw [coeff_C_mul, coeff_index_single_self_X, mul_one]
            · intro k _ hkj; rw [coeff_C_mul, coeff_X, ite_eq_right fun h ↦ absurd
                ((Fin.natAddEmb g).injective (Finsupp.single_left_injective
                  (by decide : (1 : ℕ) ≠ 0) h).symm) hkj, mul_zero]
            · exact fun h ↦ absurd (Finset.mem_univ j) h
          change linFrR r' j - linFrS fd j = w j; rw [hlin_fd]; simp [d])⟩⟩
/-- First projection of `framedSpecializationCotangentSplit` is the framing-quotient map. -/
@[simp] theorem framedSpecializationCotangentSplit_fst
    (u : heckeAugIdeal (hullAugmentAlgHom rels_fr h0)) :
    (framedSpecializationCotangentSplit rels_fr h0 hlin_fr
        ((heckeAugIdeal (hullAugmentAlgHom rels_fr h0)).toCotangent u)).1 =
      (heckeAugIdeal (𝒪 := 𝒪)
        (𝕋 := (MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) ⧸
          framedVarIdeal rels_fr)
        (framedSpecAugmentAlgHom rels_fr h0)).toCotangent
        ⟨mk (framedVarIdeal rels_fr) u.1,
          (framedSpecAugmentAlgHom_mk rels_fr h0 u.1).trans u.2⟩ := rfl
/-- Second projection of `framedSpecializationCotangentSplit` reads framing linear coefficients. -/
@[simp] theorem framedSpecializationCotangentSplit_snd
    (s : MvPowerSeries (Fin (g + f)) 𝒪)
    (hs : mk (Ideal.span (Set.range rels_fr)) s ∈ heckeAugIdeal (hullAugmentAlgHom rels_fr h0))
    (j : Fin f) :
    (framedSpecializationCotangentSplit rels_fr h0 hlin_fr
        ((heckeAugIdeal (hullAugmentAlgHom rels_fr h0)).toCotangent ⟨mk _ s, hs⟩)).2 j =
      coeff (Finsupp.single (Fin.natAddEmb g j) 1) s := rfl
end CotSplit
end GeneralBase
section OverDVRFramed
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
/-- **Framed-Variable Specialization Complete-Intersection & Reducedness Theorem**
(`\label{psr:thm-framed-spec-ci}`). -/
theorem framed_specialization_ci_reducedness {g f r : ℕ}
    (rels_fr : Fin r → MvPowerSeries (Fin (g + f)) 𝒪) (hrg : r ≤ g)
    (h0 : ∀ i : Fin r, constantCoeff (rels_fr i) = 0)
    [Module.Finite 𝒪
      ((MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) ⧸
        framedVarIdeal rels_fr)]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    [IsReduced (Localization.Away (@algebraMap 𝒪
      ((MvPowerSeries (Fin (g + f)) 𝒪 ⧸ Ideal.span (Set.range rels_fr)) ⧸
        framedVarIdeal rels_fr) _ (Ideal.Quotient.semiring _) _ ϖ))] :
    let S_fr := MvPowerSeries (Fin (g + f)) 𝒪; let J_fr := Ideal.span (Set.range rels_fr)
    let R_fr := S_fr ⧸ J_fr; let R_spec := R_fr ⧸ framedVarIdeal rels_fr
    let lamSpec := framedSpecAugmentAlgHom rels_fr h0
    r = g ∧
      IsRegular S_fr (List.ofFn rels_fr ++ List.ofFn fun j : Fin f ↦ X (Fin.natAddEmb g j)) ∧
      IsRegular S_fr (List.ofFn rels_fr) ∧
      IsRegular R_fr (List.ofFn fun j : Fin f ↦ mk J_fr (X (Fin.natAddEmb g j))) ∧
      IsSMulRegular R_spec (@algebraMap 𝒪 R_spec _ (Ideal.Quotient.semiring _) _ ϖ) ∧
      Module.Free 𝒪 R_spec ∧ Module.Flat 𝒪 R_spec ∧
      Algebra.IsPowerSeriesCompleteIntersection 𝒪 R_spec ∧ IsReduced R_spec ∧
      Module.length 𝒪 (heckeAugIdeal (𝒪 := 𝒪) (𝕋 := R_spec) lamSpec).Cotangent =
        Module.length 𝒪
          (heckeAugIdeal (reducedAugmentAlgHom (𝒪 := 𝒪) (R := R_spec) lamSpec)).Cotangent := by
  intro S_fr J_fr R_fr R_spec lamSpec
  let specRels := killFramingVars 𝒪 g f ∘ rels_fr
  let R_unfr := MvPowerSeries (Fin g) 𝒪 ⧸ Ideal.span (Set.range specRels)
  let eSpec : R_spec ≃ₐ[𝒪] R_unfr := framedSpecializationEquiv rels_fr
  have h0_spec : ∀ i : Fin r, constantCoeff (specRels i) = 0 := fun i ↦
    (constantCoeff_killFramingVars (rels_fr i)).trans (h0 i)
  have _ : Module.Finite 𝒪 R_unfr := Module.Finite.equiv eSpec.toLinearEquiv
  have _ : IsReduced (Localization.Away
      (eSpec.symm.toRingEquiv.toRingHom (algebraMap 𝒪 R_unfr ϖ))) := by
    change IsReduced (Localization.Away (eSpec.symm (algebraMap 𝒪 R_unfr ϖ)))
    rw [eSpec.symm.commutes]; infer_instance
  have _ : IsReduced (Localization.Away (algebraMap 𝒪 R_unfr ϖ)) :=
    isReduced_away_of_awayMap_injective
      (awayMap_injective_of_ringEquiv (T := R_spec) eSpec.symm.toRingEquiv _)
  obtain ⟨hrg_eq, _, hregU, _, _, _, _, hCIU, _, hredU, _⟩ :=
    wiles_diamond_ci_reducedness_of_dvr_presentation specRels hrg h0_spec hϖ
  have hfreeS : Module.Free 𝒪 R_spec := Module.Free.of_equiv eSpec.symm.toLinearEquiv
  have hredS : IsReduced R_spec := ⟨fun x ⟨m, hxm⟩ ↦ eSpec.injective <| by
    rw [map_zero]; exact hredU.eq_zero _ ⟨m, by rw [← map_pow, hxm, map_zero]⟩⟩
  have _ : IsRegularLocalRing S_fr := MvPowerSeries.isRegularLocalRing_fin (g + f) 𝒪
  let rs_fr : List S_fr := List.ofFn fun j : Fin f ↦ (X (Fin.natAddEmb g j) : S_fr)
  have hmem_all : ∀ x ∈ List.ofFn rels_fr ++ rs_fr, x ∈ maximalIdeal S_fr := fun _ hx ↦ by
    rw [List.mem_append, List.mem_ofFn, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨_, rfl⟩
    · exact mem_maximalIdeal_of_constantCoeff_eq_zero (h0 i)
    · exact mem_maximalIdeal_of_constantCoeff_eq_zero (MvPowerSeries.constantCoeff_X _)
  let eTot : (S_fr ⧸ (J_fr ⊔ framingVarIdeal 𝒪 g f)) ≃ₐ[𝒪] R_unfr :=
    (DoubleQuot.quotQuotEquivQuotOfLEₐ 𝒪 (le_sup_left : J_fr ≤ J_fr ⊔ framingVarIdeal 𝒪 g f)).symm
      |>.trans ((Ideal.quotientEquivAlgOfEq 𝒪 (show (J_fr ⊔ framingVarIdeal 𝒪 g f).map (mk J_fr) =
        framedVarIdeal rels_fr by rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]; rfl))
        |>.trans eSpec)
  have hreg_all : IsRegular S_fr (List.ofFn rels_fr ++ rs_fr) :=
    isRegular_of_krullDim_add_length _ hmem_all <| by
      rw [show Ideal.ofList (List.ofFn rels_fr ++ rs_fr) = J_fr ⊔ framingVarIdeal 𝒪 g f by
          rw [Ideal.ofList_append, ofList_ofFn_eq_span, ofList_ofFn_eq_span]; rfl,
        ringKrullDim_eq_of_ringEquiv eTot.toRingEquiv,
        ringKrullDim_quot_eq_one_of_finite specRels h0_spec, MvPowerSeries.ringKrullDim_fin_eq_add,
        IsDiscreteValuationRing.ringKrullDim_eq_one 𝒪, List.length_append, List.length_ofFn,
        List.length_ofFn, hrg_eq]
  have hw_split := (RingTheory.Sequence.isWeaklyRegular_append_iff S_fr (List.ofFn rels_fr)
    rs_fr).mp hreg_all.toIsWeaklyRegular
  let eRfr : R_fr ≃ₗ[S_fr] (S_fr ⧸ Ideal.ofList (List.ofFn rels_fr) • (⊤ : Submodule S_fr S_fr)) :=
    Submodule.quotEquivOfEq J_fr _ (by rw [ofList_ofFn_eq_span, smul_eq_mul, Ideal.mul_top])
  have _ : IsLocalRing R_fr := isLocalRing_quot_of_constantCoeff_eq_zero rels_fr h0
  refine ⟨hrg_eq, hreg_all, (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
      fun x hx ↦ hmem_all x (List.mem_append_left _ hx)).mpr hw_split.1,
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal fun _ hx hu ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have h0j : hullAugmentAlgHom rels_fr h0 (mk J_fr (X (Fin.natAddEmb g j))) = 0 :=
        MvPowerSeries.constantCoeff_X _
      exact not_isUnit_zero (h0j ▸ hu.map (hullAugmentAlgHom rels_fr h0).toRingHom)).mpr
      (by rw [show (List.ofFn fun j : Fin f ↦ mk J_fr (X (Fin.natAddEmb g j))) =
            rs_fr.map (algebraMap S_fr R_fr) by rw [List.map_ofFn]; rfl]
          exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff R_fr R_fr rs_fr).mpr
            ((eRfr.isWeaklyRegular_congr rs_fr).mpr hw_split.2)),
    fun _ _ hxy ↦ eSpec.injective <| hregU <| by
      simpa only [smul_eq_mul, map_mul, eSpec.commutes] using congrArg eSpec hxy,
    hfreeS, Module.Flat.of_free,
    @Algebra.IsPowerSeriesCompleteIntersection.of_algEquiv 𝒪 R_unfr _ _ _ _ _ _ hCIU eSpec.symm,
    hredS, @cotangent_length_eq_reduced_of_isReduced 𝒪 R_spec inferInstance inferInstance
      (Ideal.Quotient.commRing _) inferInstance ⟨fun x hx ↦ hredS.eq_zero x hx⟩ lamSpec⟩
end OverDVRFramed
/-! ### Section 4: Closed Ground Realizations and Drop-One Sharpness Counterexamples -/
private lemma mvPowerSeries_decomp_deg2 {R : Type*} [CommRing R] (g : MvPowerSeries (Fin 1) R) :
    ∃ q : MvPowerSeries (Fin 1) R,
      g = C (constantCoeff g) + C (coeff (Finsupp.single 0 1) g) * X 0 + X 0 ^ 2 * q := by
  let q : MvPowerSeries (Fin 1) R := fun m ↦ coeff (m + Finsupp.single 0 2) g
  refine ⟨q, ?_⟩; ext m
  rw [map_add, map_add, coeff_C, coeff_C_mul, coeff_X, X_pow_eq, coeff_monomial_mul]
  have hsingle : ∀ k : ℕ, m 0 = k → m = Finsupp.single 0 k := fun k hk ↦ Finsupp.ext fun i ↦ by
    fin_cases i; simp [hk]
  rcases hm : m 0 with _ | _ | k
  · have hm0 : m = 0 := by simpa using hsingle 0 hm
    subst hm0; simp [show (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 from fun h ↦ by
        have := Finsupp.ext_iff.mp h 0; simp at this,
      show ¬ Finsupp.single (0 : Fin 1) 2 ≤ 0 from fun h ↦ by
        have := Finsupp.le_def.mp h 0; simp at this]
  · rw [hsingle 1 hm]; simp [show ¬ Finsupp.single (0 : Fin 1) 2 ≤ Finsupp.single 0 1 from
      fun h ↦ by have := Finsupp.le_def.mp h 0; simp at this]
  · have hle : Finsupp.single (0 : Fin 1) 2 ≤ m := fun i ↦ by fin_cases i; simp [hm]
    simp only [show m ≠ 0 from fun h ↦ by subst h; simp at hm,
      show m ≠ Finsupp.single 0 1 from fun h ↦ by subst h; simp at hm,
      ↓reduceIte, zero_add, mul_zero, hle, one_mul, q]
    exact (congrArg (fun d ↦ coeff d g) (tsub_add_cancel_of_le hle)).symm
private lemma ne_zero_of_span_one_of_length_eq_one {𝒪 R : Type*} [CommRing 𝒪] [CommRing R]
    [Algebra 𝒪 R] (π : R →ₐ[𝒪] 𝒪) {x : R}
    (hspan : ∀ y : R, ∃ a b : 𝒪, y = algebraMap 𝒪 R a + algebraMap 𝒪 R b * x)
    (hlen : Module.length 𝒪 (heckeAugIdeal π).Cotangent = 1) : x ≠ 0 := fun hx0 ↦ by
  have h0len : Module.length 𝒪 (heckeAugIdeal π).Cotangent = 0 :=
    Module.length_eq_zero_iff.mpr ⟨fun u v ↦ by
      obtain ⟨a, rfl⟩ := (heckeAugIdeal π).toCotangent_surjective u
      obtain ⟨b, rfl⟩ := (heckeAugIdeal π).toCotangent_surjective v
      have hz : ∀ w : heckeAugIdeal π, w.1 = 0 := fun w ↦ by
        obtain ⟨c, _, hcd⟩ := hspan w.1; rw [hx0, mul_zero, add_zero] at hcd
        have hc : π (algebraMap 𝒪 R c) = 0 := hcd ▸ w.2
        rw [π.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hc; rw [hcd, hc, map_zero]
      exact congrArg _ (Subtype.ext ((hz a).trans (hz b).symm))⟩
  rw [h0len] at hlen; exact zero_ne_one hlen
/-- **Closed 0-Binder Ground Witness 1 (`ℤ_[11]⟦X₀⟧ / (X₀² - 11 X₀)`)**
(`\label{psr:thm-ground-unframed}`). -/
theorem ground_padic11_ci_reducedness :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let rels : Fin 1 → MvPowerSeries (Fin 1) ℤ_[11] := fun _ ↦ X 0 ^ 2 - C (11 : ℤ_[11]) * X 0
    let R := MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range rels)
    have h0 : ∀ i : Fin 1, constantCoeff (rels i) = 0 := fun _ ↦ by simp [rels, sq]
    let lamR : R →ₐ[ℤ_[11]] ℤ_[11] := hullAugmentAlgHom rels h0
    let _ : IsLocalRing R := isLocalRing_quot_of_constantCoeff_eq_zero rels h0
    ∃ (_ : Module.Finite ℤ_[11] R) (_ : IsReduced (Localization.Away
        (algebraMap ℤ_[11] R (11 : ℤ_[11])))),
      IsRegular (MvPowerSeries (Fin 1) ℤ_[11]) (List.ofFn rels) ∧
      IsSMulRegular R (algebraMap ℤ_[11] R (11 : ℤ_[11])) ∧
      Module.Free ℤ_[11] R ∧ Module.Flat ℤ_[11] R ∧
      Algebra.IsPowerSeriesCompleteIntersection ℤ_[11] R ∧
      IsLocalRing.IsCompleteIntersection R ∧ IsReduced R ∧
      Module.length ℤ_[11] (heckeAugIdeal lamR).Cotangent = 1 ∧
      Module.length ℤ_[11] (heckeAugIdeal (reducedAugmentAlgHom lamR)).Cotangent = 1 := by
  intro _ rels R h0 lamR _; let J := Ideal.span (Set.range rels); let x : R := mk J (X 0)
  have h1 := padic_congruence_rankTwo_completeIntersection 11 (d := 1) le_rfl; dsimp only at h1
  rw [show (fun _ : Fin 1 ↦ (X 0 : MvPowerSeries (Fin 1) ℤ_[11]) ^ 2 -
      C (((11 : ℕ) : ℤ_[11]) ^ 1) * X 0) = rels from funext fun _ ↦ by simp [rels]] at h1
  obtain ⟨hfinR, _, _, π_A, hπX, _, _, _, hlen1, _, _⟩ := h1
  have hxsq_alg : mk J (X 0 ^ 2) = algebraMap ℤ_[11] R (11 : ℤ_[11]) * x := by
    have hrel : mk J (X 0 ^ 2 - C (11 : ℤ_[11]) * X 0) = 0 :=
      eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
    rwa [map_sub, map_mul, sub_eq_zero] at hrel
  have htop : Submodule.span ℤ_[11] ({1, x} : Set R) = ⊤ := eq_top_iff.mpr <|
    Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian ⊤)
      (le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal (R := ℤ_[11])).symm) fun y _ ↦ by
      obtain ⟨g, rfl⟩ := mk_surjective y; obtain ⟨q, hdecomp⟩ := mvPowerSeries_decomp_deg2 g
      rw [show mk J g = (constantCoeff g • (1 : R) + coeff (Finsupp.single 0 1) g • x) +
          (11 : ℤ_[11]) • (x * mk J q) by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_add, map_mul, map_mul, hxsq_alg]
        change algebraMap ℤ_[11] R _ + algebraMap ℤ_[11] R _ * x +
          algebraMap ℤ_[11] R (11 : ℤ_[11]) * x * mk J q = _
        simp only [Algebra.smul_def (R := ℤ_[11]) (A := R), mul_one]; ring]
      exact Submodule.add_mem_sup
        (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem_smul ((PadicInt.irreducible_p (p := 11)).maximalIdeal_eq ▸
          Ideal.mem_span_singleton_self ((11 : ℕ) : ℤ_[11])) Submodule.mem_top)
  have hspan11 : ∀ y : R, ∃ a b : ℤ_[11], y = algebraMap ℤ_[11] R a + algebraMap ℤ_[11] R b * x :=
    fun y ↦ by
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (htop ▸ Submodule.mem_top : y ∈ _)
      exact ⟨a, b, by rw [← hab]; simp only [Algebra.smul_def (R := ℤ_[11]) (A := R), mul_one]⟩
  rw [← (show lamR = π_A by
    ext y; obtain ⟨a, b, rfl⟩ := hspan11 y
    rw [map_add, map_add, map_mul, map_mul, lamR.commutes, lamR.commutes, π_A.commutes,
      π_A.commutes, show lamR x = 0 from MvPowerSeries.constantCoeff_X 0, hπX, mul_zero]),
    Nat.cast_one] at hlen1
  have hx_ne := ne_zero_of_span_one_of_length_eq_one lamR hspan11 hlen1
  have htf := isTorsionFree_of_isSMulRegular_uniformizer (PadicInt.irreducible_p (p := 11))
    (isSMulRegular_uniformizer_of_le_of_finite rels le_rfl h0 (PadicInt.irreducible_p (p := 11))).2
  have hxpow : ∀ n : ℕ, x ^ (n + 1) = ((11 : ℤ_[11]) ^ n) • x := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_assoc, show x * x = (11 : ℤ_[11]) • x by
        simpa only [sq, map_mul, Algebra.smul_def (R := ℤ_[11]) (A := R)] using hxsq_alg,
        smul_smul, pow_succ]
  have hredR : IsReduced R := ⟨fun y ⟨m, hym⟩ ↦ by
    rcases m with _ | k
    · rw [pow_zero] at hym; exact (zero_ne_one (α := R) hym.symm).elim
    · obtain ⟨a, b, rfl⟩ := hspan11 y
      have ha0 : a = 0 := eq_zero_of_pow_eq_zero <| by
        have hm := congrArg lamR hym
        rwa [map_pow, map_add, map_mul, lamR.commutes, lamR.commutes,
          show lamR x = 0 from MvPowerSeries.constantCoeff_X 0, mul_zero, add_zero, map_zero] at hm
      subst ha0; simp only [map_zero, zero_add] at hym ⊢
      have hmul : (b ^ (k + 1) * (11 : ℤ_[11]) ^ k) • x = 0 := by
        rw [mul_pow, ← map_pow, hxpow k] at hym
        simpa only [Algebra.smul_def (R := ℤ_[11]) (A := R), map_mul, mul_assoc] using hym
      rw [eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((Module.isTorsionFree_iff_smul_eq_zero.mp
        htf _ _ hmul).resolve_right hx_ne)).resolve_right
        (pow_ne_zero k (PadicInt.irreducible_p (p := 11)).ne_zero)), map_zero, zero_mul]⟩
  have hredAway := isReduced_away_of_isReduced (algebraMap ℤ_[11] R (11 : ℤ_[11]))
  obtain ⟨_, hreg, hregAlg, _, _, hfree, hflat, hCI, hLocCI, hred, hcotEq⟩ :=
    wiles_diamond_padic_ci_reducedness 11 rels le_rfl h0
  exact ⟨hfinR, hredAway, hreg, hregAlg, hfree, hflat, hCI, hLocCI, hred, hlen1,
    hcotEq.symm.trans hlen1⟩
/-- **Closed 0-Binder Ground Witness 2 (Framed Specialization over `ℤ_[11]`)**
(`\label{psr:thm-ground-framed}`). -/
theorem ground_padic11_framed_specialization :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let rels_fr : Fin 1 → MvPowerSeries (Fin (1 + 1)) ℤ_[11] := fun _ ↦
      X (Fin.castAddEmb 1 0) ^ 2 - C (11 : ℤ_[11]) * X (Fin.castAddEmb 1 0) +
        X (Fin.natAddEmb 1 0) ^ 2
    have h0 : ∀ i : Fin 1, constantCoeff (rels_fr i) = 0 := fun _ ↦ by simp [rels_fr, sq]
    let J_fr := Ideal.span (Set.range rels_fr)
    let R_fr := MvPowerSeries (Fin (1 + 1)) ℤ_[11] ⧸ J_fr
    let R_spec := R_fr ⧸ framedVarIdeal rels_fr
    ∃ (_ : Module.Finite ℤ_[11] R_spec),
      IsRegular (MvPowerSeries (Fin (1 + 1)) ℤ_[11]) (List.ofFn rels_fr) ∧
      IsRegular R_fr (List.ofFn fun j : Fin 1 ↦ mk J_fr (X (Fin.natAddEmb 1 j))) ∧
      Module.Free ℤ_[11] R_spec ∧ Module.Flat ℤ_[11] R_spec ∧
      Algebra.IsPowerSeriesCompleteIntersection ℤ_[11] R_spec ∧ IsReduced R_spec ∧
      Nonempty ((heckeAugIdeal (hullAugmentAlgHom rels_fr h0)).Cotangent ≃ₗ[ℤ_[11]]
        (heckeAugIdeal (𝒪 := ℤ_[11]) (𝕋 := R_spec)
          (framedSpecAugmentAlgHom rels_fr h0)).Cotangent × (Fin 1 → ℤ_[11])) ∧
      Module.length ℤ_[11]
        (heckeAugIdeal (𝒪 := ℤ_[11]) (𝕋 := R_spec)
          (framedSpecAugmentAlgHom rels_fr h0)).Cotangent = 1 := by
  intro _ rels_fr h0 J_fr R_fr R_spec
  let rels₀ : Fin 1 → MvPowerSeries (Fin 1) ℤ_[11] := fun _ ↦ X 0 ^ 2 - C (11 : ℤ_[11]) * X 0
  have hspec_eq : killFramingVars ℤ_[11] 1 1 ∘ rels_fr = rels₀ := funext fun i ↦ by
    fin_cases i; dsimp only [Function.comp_apply, rels_fr, rels₀]
    rw [map_add, map_sub, map_pow, map_mul, map_pow, killFramingVars_X_castAddEmb,
      killFramingVars_X_natAddEmb, show killFramingVars ℤ_[11] 1 1 (C (11 : ℤ_[11])) = C 11 from
        MvPowerSeries.killCompl_C (11 : ℤ_[11]), zero_pow (by decide), add_zero]
  obtain ⟨_, hredAway₀, _, _, _, _, _, _, _, hlen₀, _⟩ := ground_padic11_ci_reducedness
  let eSpec : R_spec ≃ₐ[ℤ_[11]] (MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range rels₀)) :=
    (framedSpecializationEquiv rels_fr).trans (Ideal.quotientEquivAlgOfEq ℤ_[11] (by rw [hspec_eq]))
  have hfinS : Module.Finite ℤ_[11] R_spec := Module.Finite.equiv eSpec.symm.toLinearEquiv
  let a : R_spec := @algebraMap ℤ_[11] R_spec _ (Ideal.Quotient.semiring _) _ (11 : ℤ_[11])
  have _ : IsReduced (Localization.Away (eSpec.toRingEquiv.toRingHom a)) := by
    change IsReduced (Localization.Away (eSpec a)); rw [eSpec.commutes]; exact hredAway₀
  have _ : IsReduced (Localization.Away a) := isReduced_away_of_awayMap_injective
    (awayMap_injective_of_ringEquiv (R := R_spec) eSpec.toRingEquiv a)
  obtain ⟨_, _, hregFr, hregVars, _, hfreeS, hflatS, hCIS, hredS, _⟩ :=
    framed_specialization_ci_reducedness rels_fr le_rfl h0 (PadicInt.irreducible_p (p := 11))
  have hlin_fr : ∀ (i j : Fin 1),
      coeff (Finsupp.single (Fin.natAddEmb 1 j) 1) (rels_fr i) = 0 := fun i j ↦ by
    fin_cases i; fin_cases j; change coeff (Finsupp.single (1 : Fin 2) 1)
      ((X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[11]) ^ 2 - C (11 : ℤ_[11]) * X 0 + X 1 ^ 2) = 0
    have hne : ∀ k n, k ≠ (1 : Fin 2) ∨ n ≠ 1 → Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single k n :=
      fun k n hkn h ↦ by
        have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
        rcases eq_or_ne k 1 with rfl | hk
        · simp at h1; exact (hkn.resolve_left (by simp)) h1.symm
        · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk.symm] at h1; exact one_ne_zero h1
    simp [coeff_X_pow, coeff_C_mul, coeff_X, hne 0 2 (Or.inl (by decide)),
      hne 0 1 (Or.inl (by decide)), hne 1 2 (Or.inr (by decide))]
  let π₀ : (MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range rels₀)) →ₐ[ℤ_[11]] ℤ_[11] :=
    hullAugmentAlgHom rels₀ (fun _ ↦ by simp [rels₀, sq])
  exact ⟨hfinS, hregFr, hregVars, hfreeS, hflatS, hCIS, hredS,
    ⟨framedSpecializationCotangentSplit rels_fr h0 hlin_fr⟩, by
      rw [← (show π₀.comp eSpec.toAlgHom = framedSpecAugmentAlgHom rels_fr h0 by
        ext x; obtain ⟨y, rfl⟩ := mk_surjective x; obtain ⟨s, rfl⟩ := mk_surjective y; rfl),
        (augCotangentEquivOfAlgEquiv (R := R_spec) eSpec π₀).length_eq]; exact hlen₀⟩
/-- **Drop-One Sharpness Counterexample 1 (`r = 2 > g = 1`)** (`\label{psr:thm-sharpness-r-gt-g}`):
`R_bad = ℤ_[11]⟦X₀⟧ / (11 X₀, X₀²)` fails regularity, freeness, reducedness, and zero cotangent
loss (`1 ≠ 0`). -/
theorem sharpness_drop_r_le_g_nonreduced_cotangent_loss :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let rels : Fin 2 → MvPowerSeries (Fin 1) ℤ_[11] := ![C (11 : ℤ_[11]) * X 0, X 0 ^ 2]
    let R := MvPowerSeries (Fin 1) ℤ_[11] ⧸ Ideal.span (Set.range rels)
    have h0 : ∀ i : Fin 2, constantCoeff (rels i) = 0 := fun i ↦ by fin_cases i <;> simp [rels, sq]
    let π : R →ₐ[ℤ_[11]] ℤ_[11] := hullAugmentAlgHom rels h0
    ¬ (2 ≤ 1) ∧ IsLocalRing R ∧ Module.Finite ℤ_[11] R ∧
      IsReduced (Localization.Away (algebraMap ℤ_[11] R (11 : ℤ_[11]))) ∧
      Function.Surjective π ∧
      Function.Bijective (awayMap π.toRingHom (algebraMap ℤ_[11] R (11 : ℤ_[11]))) ∧
      ¬ IsSMulRegular R (algebraMap ℤ_[11] R (11 : ℤ_[11])) ∧
      ¬ Module.Free ℤ_[11] R ∧ ¬ IsReduced R ∧ ¬ Function.Bijective π ∧
      Module.length ℤ_[11] (heckeAugIdeal π).Cotangent = 1 ∧
      Module.length ℤ_[11] (heckeAugIdeal (reducedAugmentAlgHom π)).Cotangent = 0 := by
  classical
  intro _ rels R h0 π; let J := Ideal.span (Set.range rels); let x : R := mk J (X 0)
  have h11x : algebraMap ℤ_[11] R (11 : ℤ_[11]) * x = 0 :=
    (map_mul (mk J) _ _).symm.trans (eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩))
  have hxsq : x * x = 0 := by
    rw [← map_mul, ← sq]; exact eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
  have hspan : ∀ y : R, ∃ a b : ℤ_[11], y = algebraMap ℤ_[11] R a + algebraMap ℤ_[11] R b * x :=
    fun y ↦ by
      obtain ⟨g, rfl⟩ := mk_surjective y; obtain ⟨_, hd⟩ := mvPowerSeries_decomp_deg2 g
      refine ⟨constantCoeff g, coeff (Finsupp.single 0 1) g, ?_⟩; conv_lhs => rw [hd]
      rw [map_add, map_add, map_mul, map_mul,
        show mk J (X 0 ^ 2) = 0 from eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩),
        zero_mul, add_zero]; rfl
  have hfin : Module.Finite ℤ_[11] R := Module.finite_def.mpr ⟨{1, x},
    Submodule.eq_top_iff'.mpr fun y ↦ by
      obtain ⟨a, b, rfl⟩ := hspan y
      rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair (R := ℤ_[11])]
      exact ⟨a, b, by simp only [Algebra.smul_def (R := ℤ_[11]) (A := R), mul_one]⟩⟩
  have hcot_bad : Module.length ℤ_[11] (heckeAugIdeal π).Cotangent = 1 := by
    let linPart : MvPowerSeries (Fin 1) ℤ_[11] →ₗ[ℤ_[11]] (Fin 1 → ℤ_[11]) :=
      LinearMap.pi fun j : Fin 1 ↦ coeff (Finsupp.single j 1)
    have h0_lin : linPart (rels 0) = fun _ : Fin 1 ↦ (11 : ℤ_[11]) := funext fun j ↦ by
      fin_cases j; change coeff (Finsupp.single (0 : Fin 1) 1) (C (11 : ℤ_[11]) * X 0) = 11
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_self_X, mul_one]
    have hN_eq : ((RingHom.ker (mkₐ ℤ_[11] J).toRingHom).restrictScalars ℤ_[11]).map linPart =
        Submodule.span ℤ_[11] {fun _ : Fin 1 ↦ (11 : ℤ_[11])} := by
      rw [span_linPart_eq_range rels h0]
      exact le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
          subst hi; fin_cases i
          · exact Submodule.subset_span (Set.mem_singleton_iff.mpr h0_lin)
          · change linPart (rels 1) ∈ _
            rw [show linPart (rels 1) = 0 from funext fun j ↦ by
              fin_cases j; change coeff (Finsupp.single (0 : Fin 1) 1)
                (X 0 ^ 2 : MvPowerSeries (Fin 1) ℤ_[11]) = 0
              rw [MvPowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
                have := Finsupp.ext_iff.mp h 0; simp at this)]]
            exact zero_mem _)
        (Submodule.span_le.mpr fun _ h ↦
          (Set.mem_singleton_iff.mp h) ▸ Submodule.subset_span ⟨0, h0_lin⟩)
    rw [((augCotangentEquivQuotLinPart (mkₐ ℤ_[11] J) mk_surjective π
        (fun j ↦ MvPowerSeries.constantCoeff_X j)).trans
      ((Submodule.quotEquivOfEq _ _ hN_eq).trans (Submodule.Quotient.equiv _ (maximalIdeal ℤ_[11])
        (LinearEquiv.funUnique (Fin 1) ℤ_[11] ℤ_[11]) (by
          rw [Submodule.map_span, Set.image_singleton,
            (PadicInt.irreducible_p (p := 11)).maximalIdeal_eq]; rfl)))).length_eq,
      ← pow_one (maximalIdeal ℤ_[11]), IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
      Nat.cast_one]
  have hx_ne := ne_zero_of_span_one_of_length_eq_one π hspan hcot_bad
  have hπ_surj : Function.Surjective π := fun a ↦ ⟨algebraMap ℤ_[11] R a, π.commutes a⟩
  have hπ_ab : ∀ a b : ℤ_[11], π (algebraMap ℤ_[11] R a + algebraMap ℤ_[11] R b * x) = a :=
    fun _ _ ↦ by
      rw [map_add, map_mul, π.commutes, π.commutes,
        show π x = 0 from MvPowerSeries.constantCoeff_X 0, mul_zero, add_zero]; rfl
  have haway_bij : Function.Bijective (awayMap π.toRingHom (algebraMap ℤ_[11] R (11 : ℤ_[11]))) :=
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      obtain ⟨⟨r, ⟨_, _, rfl⟩⟩, rfl⟩ :=
        IsLocalization.mk'_surjective (Submonoid.powers (algebraMap ℤ_[11] R (11 : ℤ_[11]))) z
      obtain ⟨a, b, rfl⟩ := hspan r; rw [awayMap_mk', IsLocalization.mk'_eq_zero_iff] at hz
      obtain ⟨⟨_, t, rfl⟩, ht⟩ := hz; dsimp only at ht
      change π (algebraMap ℤ_[11] R 11) ^ t * π (algebraMap ℤ_[11] R a + _ * x) = 0 at ht
      rw [π.commutes, hπ_ab] at ht
      have ha0 := (mul_eq_zero.mp ht).resolve_left
        (pow_ne_zero t (PadicInt.irreducible_p (p := 11)).ne_zero)
      rw [ha0, map_zero, zero_add, IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨algebraMap ℤ_[11] R (11 : ℤ_[11]), 1, pow_one _⟩, by
        rw [mul_left_comm, h11x, mul_zero]⟩, awayMap_surjective hπ_surj _⟩
  exact ⟨by decide, isLocalRing_quot_of_constantCoeff_eq_zero rels h0, hfin,
    (let _ := isReduced_away_of_isReduced (π (algebraMap ℤ_[11] R (11 : ℤ_[11])))
     isReduced_away_of_awayMap_injective haway_bij.1),
    hπ_surj, haway_bij, fun hreg ↦ hx_ne (hreg (h11x.trans (mul_zero _).symm)),
    fun _ ↦ hx_ne ((Module.isTorsionFree_iff_smul_eq_zero.mp
      (inferInstance : Module.IsTorsionFree ℤ_[11] R) 11 x
      (by simpa only [Algebra.smul_def (R := ℤ_[11]) (A := R)] using h11x)).resolve_left
      (PadicInt.irreducible_p (p := 11)).ne_zero),
    fun hred ↦ hx_ne (IsReduced.eq_zero x ⟨2, by rw [sq, hxsq]⟩),
    fun hbij ↦ hx_ne (hbij.1 ((show π x = 0 from MvPowerSeries.constantCoeff_X 0).trans
      (map_zero π).symm)), hcot_bad, Module.length_eq_zero_iff.mpr ⟨fun u v ↦ by
      obtain ⟨a, rfl⟩ := (heckeAugIdeal (reducedAugmentAlgHom π)).toCotangent_surjective u
      obtain ⟨b, rfl⟩ := (heckeAugIdeal (reducedAugmentAlgHom π)).toCotangent_surjective v
      exact congrArg _ (Subtype.ext (((injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨y, rfl⟩ := mk_surjective q; obtain ⟨c, d, rfl⟩ := hspan y
        change π (algebraMap ℤ_[11] R c + algebraMap ℤ_[11] R d * x) = 0 at hq
        rw [hπ_ab] at hq; rw [hq, map_zero, zero_add, eq_zero_iff_mem]
        exact mem_nilradical.mpr ⟨2, by rw [mul_pow, sq x, hxsq, mul_zero]⟩)
        (a.2.trans b.2.symm)))⟩⟩
private lemma card_upperTriangular_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = Nat.choose n 2 + n := by
  induction n with
  | zero => decide
  | succ m ih =>
    let e : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} ≃
        {p : Fin m × Fin m // p.1 ≤ p.2} ⊕ Fin (m + 1) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ if h : j.val < m then
          Sum.inl ⟨(⟨i.val, lt_of_le_of_lt hij h⟩, ⟨j.val, h⟩), hij⟩ else Sum.inr i
        invFun := Sum.elim (fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨(i.castSucc, j.castSucc), hij⟩)
          (fun i ↦ ⟨(i, Fin.last m), Fin.le_last i⟩)
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases h : j.val < m
          · simp [h]
          · have hj : j = Fin.last m := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
            subst hj; simp
        right_inv := fun | Sum.inl ⟨⟨_, j⟩, _⟩ => by simp [j.isLt] | Sum.inr _ => by simp }
    have hch : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, hch, Nat.choose_one_right]
    omega
private lemma finrank_symmAdjointSubmod_anyChar (n : ℕ) (k : Type u) [Field k] :
    Module.finrank k (symmAdjointSubmod n k) = Nat.choose n 2 + n := by
  let e : symmAdjointSubmod n k ≃ₗ[k] ({p : Fin n × Fin n // p.1 ≤ p.2} → k) :=
    { toFun := fun X p ↦ X.1 p.1.1 p.1.2
      invFun := fun v ↦ ⟨Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩
          else v ⟨(j, i), le_of_not_ge h⟩, Matrix.ext fun i j ↦ by
        change (if h : j ≤ i then v ⟨(j, i), h⟩ else v ⟨(i, j), le_of_not_ge h⟩) =
          if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h.le, not_le_of_gt h]
        · simp
        · simp [h.le, not_le_of_gt h]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun X ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        change (if h : i ≤ j then X.1 i j else X.1 j i) = X.1 i j
        split_ifs
        · rfl
        · exact congrFun (congrFun X.2 i) j)
      right_inv := fun _ ↦ funext fun ⟨⟨_, _⟩, hij⟩ ↦ by simp [hij] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, card_upperTriangular_fin]
private lemma evenPolarization_balance_neg.{u_F, u_k} (F : Type u_F) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : Type u_k} [Field k] {n : ℕ} (hn : 1 ≤ n) :
    (Module.finrank ℚ F * Nat.choose n 2 : ℤ) - (evenArchTotalFinrank F n k : ℤ) =
        -(Module.finrank ℚ F * n : ℤ) ∧
      (Module.finrank ℚ F * Nat.choose n 2 : ℤ) - (evenArchTotalFinrank F n k : ℤ) < 0 := by
  have heq : (Module.finrank ℚ F * Nat.choose n 2 : ℤ) - (evenArchTotalFinrank F n k : ℤ) =
      -(Module.finrank ℚ F * n : ℤ) := by
    rw [show evenArchTotalFinrank F n k = Module.finrank ℚ F * (Nat.choose n 2 + n) by
      change ∑ _v : NumberField.InfinitePlace F, Module.finrank k (symmAdjointSubmod n k) = _
      rw [Finset.sum_const, Finset.card_univ, card_infinitePlace_totallyReal F, smul_eq_mul,
        finrank_symmAdjointSubmod_anyChar]]; push_cast; ring
  exact ⟨heq, heq ▸ neg_lt_zero.mpr (mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
    (Nat.cast_pos.mpr (by omega)))⟩
/-- **Drop-One Sharpness Counterexample 2 (Even-Polarization Presentation Defect `r > g`)**
(`\label{psr:thm-sharpness-even-pol}`): under even polarization on any totally real `F` in rank
`n ≥ 1` over any field `k` (including characteristic `2`), balance is `-[F : ℚ] · n < 0`. -/
theorem sharpness_evenPolarization_breaks_ci_balance.{u_F, u_k} :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    (∀ (F : Type u_F) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        {k : Type u_k} [Field k] {n : ℕ} (_hn : 1 ≤ n),
      (Module.finrank ℚ F * Nat.choose n 2 : ℤ) - (evenArchTotalFinrank F n k : ℤ) =
          -(Module.finrank ℚ F * n : ℤ) ∧
        (Module.finrank ℚ F * Nat.choose n 2 : ℤ) - (evenArchTotalFinrank F n k : ℤ) < 0) ∧
    (Module.finrank ℚ ℚ * Nat.choose 3 2 : ℤ) - (evenArchTotalFinrank ℚ 3 (ZMod 11) : ℤ) = -3 := by
  intro _
  exact ⟨fun F _ _ _ _ _ _ hn ↦ evenPolarization_balance_neg F hn,
    by simpa [Module.finrank_self] using (evenPolarization_balance_neg ℚ (k := ZMod 11) (n := 3)
      (by decide)).1⟩
end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.PowerSeriesReducedness
end
