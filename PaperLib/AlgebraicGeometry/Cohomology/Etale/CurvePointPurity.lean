/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveGmVanishing
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveHilbertPullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import PaperLib.AlgebraicGeometry.Cohomology.Etale.LerayComparison.SliceLocalization
import PaperLib.AlgebraicGeometry.Picard.Affine
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.RingTheory.KrullDimension.Equidimensional
import TauCeti.RingTheory.RegularLocalRing.Basic
/-! # Closed-Point Cohomological Purity and Punctured-Curve Gysin Sequence
Establishes local closed-point cohomological purity `H^q_x(C, μ_n) = 0` (`q ≠ 2`) and
`H²_x(C, μ_n) ≃+ ℤ/nℤ`, together with the punctured-curve Gysin exact sequence for smooth integral
curves `C / Ω` over an algebraically closed field `Ω` and `IsUnit (n : Ω)` (SGA 4 XVI; Milne,
*Étale Cohomology*, Ch. VI).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory TauCeti.Topology
open PaperLib.AlgebraicGeometry.Cohomology PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped TensorProduct
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
private abbrev Ab := AddCommGrpCat.{u}
private lemma isUnit_nat_globalSections_pp {Ω : Type u} [Field Ω] {X : Scheme.{u}}
    [X.Over (Spec (.of Ω))] {n : ℕ} (hn : IsUnit (n : Ω)) : IsUnit (n : Γ(X, ⊤)) := by
  simpa only [map_natCast] using
    hn.map ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (X ↘ Spec (.of Ω)).appTop).hom
private lemma smallEtalePowHom_eq_nsmul_pp (X : Scheme.{u}) (n : ℕ) :
    X.smallEtalePowHom n = n • 𝟙 X.smallEtaleGm := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro u
  erw [X.smallEtalePowHom_app_apply n U.unop u]
  have hns : ((n • 𝟙 X.smallEtaleGm).hom.app U).hom u = n • u := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, show (k • 𝟙 X.smallEtaleGm + 𝟙 X.smallEtaleGm).hom =
          (k • 𝟙 X.smallEtaleGm).hom + (𝟙 X.smallEtaleGm : _ ⟶ _).hom from
          (sheafToPresheaf _ _).map_add,
        NatTrans.app_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ih, succ_nsmul]; rfl
  rw [hns]; apply Additive.toMul.injective
  rw [toMul_ofMul]; exact (toMul_nsmul (α := Γ(U.unop.left, ⊤)ˣ) n u).symm
/-! ### Section 3: Closed-Point Cohomological Purity and Punctured-Curve Gysin Sequence -/
section ClosedPointPurityAndGysin
private lemma associated_prime_pow_of_mul_eq_pow {M : Type*} [CommMonoidWithZero M]
    [IsCancelMulZero M] {p : M} (hp : Prime p) :
    ∀ {k : ℕ} {a b : M}, a * b = p ^ k → ∃ r ≤ k, Associated a (p ^ r)
  | 0, _, b, h => ⟨0, le_rfl, by
      rw [pow_zero]
      exact associated_one_iff_isUnit.mpr (IsUnit.of_mul_eq_one b (by simpa using h))⟩
  | k + 1, a, b, h => by
    rcases hp.dvd_or_dvd (h ▸ dvd_pow_self p (Nat.succ_ne_zero k)) with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · have h' : a' * b = p ^ k := mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, h, pow_succ'])
      obtain ⟨r, hr, ha'⟩ := associated_prime_pow_of_mul_eq_pow hp h'
      exact ⟨r + 1, Nat.succ_le_succ hr, by rw [pow_succ']; exact Associated.mul_left p ha'⟩
    · have h' : a * b' = p ^ k := mul_left_cancel₀ hp.ne_zero (by rw [mul_left_comm, h, pow_succ'])
      obtain ⟨r, hr, ha⟩ := associated_prime_pow_of_mul_eq_pow hp h'
      exact ⟨r, hr.trans (Nat.le_succ k), ha⟩
private lemma away_units_exact {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [IsDedekindDomain R] (π : R) (hπ : Prime π) [IsLocalization.Away π R'] :
    Function.Injective (Units.map (algebraMap R R').toMonoidHom) ∧
      ∃ val : Additive R'ˣ →+ ℤ, Function.Surjective val ∧
        Function.Exact (Units.map (algebraMap R R').toMonoidHom).toAdditive val := by
  have hS : Submonoid.powers π ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
  have hinj : Function.Injective (algebraMap R R') := IsLocalization.injective R' hS
  have _ : IsDomain R' :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers π) (S := R') hS
  let uπ : R'ˣ := (IsLocalization.Away.algebraMap_isUnit (S := R') π).unit
  have huπ : (uπ : R') = algebraMap R R' π :=
    (IsLocalization.Away.algebraMap_isUnit (S := R') π).unit_spec
  have hunit_inj : Function.Injective (Units.map (algebraMap R R').toMonoidHom) :=
    fun _ _ h ↦ Units.ext (hinj (congrArg Units.val h))
  have hex_rep (u : R'ˣ) : ∃ (v : Rˣ) (z : ℤ), u =
      Units.map (algebraMap R R').toMonoidHom v * uπ ^ z := by
    obtain ⟨⟨a, s₁⟩, ha⟩ := IsLocalization.surj (Submonoid.powers π) (u : R')
    obtain ⟨m, hm⟩ := s₁.2
    obtain ⟨⟨b, s₂⟩, hb⟩ := IsLocalization.surj (Submonoid.powers π) ((u⁻¹ : R'ˣ) : R')
    obtain ⟨n, hn⟩ := s₂.2
    have ha' : (u : R') * algebraMap R R' (π ^ m) = algebraMap R R' a := by simpa [hm] using ha
    have hb' : ((u⁻¹ : R'ˣ) : R') * algebraMap R R' (π ^ n) = algebraMap R R' b := by
      simpa [hn] using hb
    have hab : a * b = π ^ (m + n) := hinj <| by
      rw [map_mul, ← ha', ← hb', pow_add, map_mul, mul_mul_mul_comm, Units.mul_inv, one_mul]
    obtain ⟨r, -, v, hv⟩ := associated_prime_pow_of_mul_eq_pow hπ hab
    refine ⟨v⁻¹, (r : ℤ) - m, Units.ext <| mul_right_cancel₀ (uπ ^ m).isUnit.ne_zero ?_⟩
    have hpow (k : ℕ) : ((uπ ^ k : R'ˣ) : R') = algebraMap R R' (π ^ k) := by
      rw [Units.val_pow_eq_pow_val, huπ, map_pow]
    have hsub : uπ ^ ((r : ℤ) - m) * uπ ^ m = uπ ^ r := by
      rw [← zpow_natCast uπ m, ← zpow_add, sub_add_cancel, zpow_natCast]
    calc (u : R') * (uπ ^ m : R'ˣ) = algebraMap R R' a := by rw [hpow, ha']
      _ = algebraMap R R' ((v⁻¹ : Rˣ) : R) * algebraMap R R' (π ^ r) := by
          rw [← map_mul, ← hv]; simp [mul_comm]
      _ = ((Units.map (algebraMap R R').toMonoidHom v⁻¹ * uπ ^ ((r : ℤ) - m) : R'ˣ) : R') *
            (uπ ^ m : R'ˣ) := by rw [Units.val_mul, mul_assoc, ← Units.val_mul, hsub, hpow]; rfl
  have hrep_uniq {v₁ v₂ : Rˣ} {z₁ z₂ : ℤ}
      (heq : Units.map (algebraMap R R').toMonoidHom v₁ * uπ ^ z₁ =
        Units.map (algebraMap R R').toMonoidHom v₂ * uπ ^ z₂) : z₁ = z₂ := by
    have hlt_abs {w₁ w₂ : Rˣ} {a b : ℤ} (hab : a < b)
        (h : Units.map (algebraMap R R').toMonoidHom w₁ * uπ ^ a =
          Units.map (algebraMap R R').toMonoidHom w₂ * uπ ^ b) : False := by
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab.le)
      have hk0 : 0 < k := by omega
      have h1 : Units.map (algebraMap R R').toMonoidHom w₁ =
          Units.map (algebraMap R R').toMonoidHom w₂ * uπ ^ k := by
        have := congrArg (· * uπ ^ (-a)) h
        simp only [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at this
        rwa [← sub_eq_add_neg, hk, zpow_natCast] at this
      have hr : (w₁ : R) = (w₂ : R) * π ^ k := hinj <| by
        simpa [Units.val_pow_eq_pow_val, huπ, map_pow] using congrArg Units.val h1
      exact hπ.not_isUnit (isUnit_of_dvd_unit ⟨(w₂ : R) * π ^ (k - 1), by
        rw [hr, mul_comm π ((w₂ : R) * _), mul_assoc, ← pow_succ, Nat.sub_one_add_one hk0.ne']⟩
        w₁.isUnit)
    by_contra hne
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt_abs h heq) (fun h ↦ hlt_abs h heq.symm)
  let valFun (u : R'ˣ) : ℤ := (hex_rep u).choose_spec.choose
  have hval_spec (u : R'ˣ) : ∃ v : Rˣ,
      u = Units.map (algebraMap R R').toMonoidHom v * uπ ^ valFun u :=
    ⟨(hex_rep u).choose, (hex_rep u).choose_spec.choose_spec⟩
  have hval_eq {u : R'ˣ} {v : Rˣ} {z : ℤ}
      (h : u = Units.map (algebraMap R R').toMonoidHom v * uπ ^ z) : valFun u = z :=
    let ⟨_, hv'⟩ := hval_spec u; hrep_uniq (hv'.symm.trans h)
  let valHom : Additive R'ˣ →+ ℤ :=
    { toFun u := valFun (Additive.toMul u), map_zero' := hval_eq (v := 1) (z := 0) (by simp)
      map_add' u₁ u₂ := by
        obtain ⟨v₁, hv₁⟩ := hval_spec (Additive.toMul u₁)
        obtain ⟨v₂, hv₂⟩ := hval_spec (Additive.toMul u₂)
        exact hval_eq (v := v₁ * v₂) (by
          change Additive.toMul u₁ * Additive.toMul u₂ = _; conv_lhs => rw [hv₁, hv₂]
          rw [map_mul, zpow_add]; exact mul_mul_mul_comm _ _ _ _) }
  refine ⟨hunit_inj, valHom, fun z ↦ ⟨Additive.ofMul (uπ ^ z), hval_eq (v := 1) (by simp)⟩,
    fun u ↦ ⟨fun h0 ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ hval_eq (v := Additive.toMul v) (z := 0) (by simp)⟩⟩
  obtain ⟨v, hv⟩ := hval_spec (Additive.toMul u)
  rw [show valFun (Additive.toMul u) = 0 from h0, zpow_zero, mul_one] at hv
  exact ⟨Additive.ofMul v, Additive.toMul.injective hv.symm⟩
private lemma away_pic_bijective {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [IsDedekindDomain R] (π : R) (hπ : Prime π) [IsLocalization.Away π R'] :
    Function.Bijective (CommRing.Pic.mapAlgebra R R') := by
  have hS : Submonoid.powers π ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
  have hinj : Function.Injective (algebraMap R R') := IsLocalization.injective R' hS
  have _ : FaithfulSMul R R' := (faithfulSMul_iff_algebraMap_injective R R').mpr hinj
  have _ : IsDomain R' :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers π) (S := R') hS
  have _ : Module.Flat R R' := IsLocalization.flat R' (Submonoid.powers π)
  let uπ : R'ˣ := (IsLocalization.Away.algebraMap_isUnit (S := R') π).unit
  have huπ : (uπ : R') = algebraMap R R' π :=
    (IsLocalization.Away.algebraMap_isUnit (S := R') π).unit_spec
  have hpow (k : ℕ) : (uπ : R') ^ k = algebraMap R R' (π ^ k) := by rw [huπ, map_pow]
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro c hc
    have hc' : c ∈ CommRing.relPic R R' := hc
    rw [← Submodule.range_unitsToPic R R'] at hc'; obtain ⟨I, rfl⟩ := hc'
    have hclear (M : Submodule R R') (hfg : M.FG) :
        ∃ N : ℕ, ∀ x ∈ M, (uπ : R') ^ N * x ∈ Set.range (algebraMap R R') := by
      obtain ⟨S, rfl⟩ := hfg
      have hex (x : R') : ∃ k : ℕ, (uπ : R') ^ k * x ∈ Set.range (algebraMap R R') := by
        obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers π) x; obtain ⟨k, hk⟩ := s.2
        exact ⟨k, a, by rw [mul_comm, hpow, show π ^ k = s.1 from hk, ha]⟩
      let N := S.sup (fun x ↦ (hex x).choose)
      refine ⟨N, fun x hx ↦ Submodule.span_induction (fun y hy ↦ ?_) ⟨0, by simp⟩
        (fun y z _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb, mul_add]⟩)
        (fun r y _ ⟨a, ha⟩ ↦ ⟨r * a, by rw [map_mul, ha, Algebra.smul_def]; ring⟩) hx⟩
      obtain ⟨a, ha⟩ := (hex y).choose_spec
      have hle : (hex y).choose ≤ N := Finset.le_sup (f := fun x ↦ (hex x).choose) hy
      exact ⟨π ^ (N - (hex y).choose) * a, by
        rw [map_mul, ha, ← mul_assoc, ← hpow, ← pow_add, Nat.sub_add_cancel hle]⟩
    obtain ⟨N₁, hN₁⟩ := hclear I.1 (Module.Finite.fg_top (R := R) (M := I.1) |> fun h ↦ by
      simpa using h.map I.1.subtype)
    obtain ⟨N₂, hN₂⟩ := hclear (I⁻¹).1 (Module.Finite.fg_top (R := R) (M := (I⁻¹).1) |> fun h ↦ by
      simpa using h.map (I⁻¹).1.subtype)
    let fAlg : R →ₗ[R] R' := (Algebra.ofId R R').toLinearMap
    let J₁ : Ideal R := (Submodule.span R {(uπ : R') ^ N₁} * I.1).comap fAlg
    let J₂ : Ideal R := (Submodule.span R {(uπ : R') ^ N₂} * (I⁻¹).1).comap fAlg
    have hmap_eq (M : Submodule R R') (N : ℕ)
        (hN : ∀ x ∈ M, (uπ : R') ^ N * x ∈ Set.range (algebraMap R R')) :
        Submodule.map fAlg ((Submodule.span R {(uπ : R') ^ N} * M).comap fAlg) =
          Submodule.span R {(uπ : R') ^ N} * M := by
      refine le_antisymm (Submodule.map_comap_le _ _) (Submodule.mul_le.mpr fun a ha b hb ↦ ?_)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha; obtain ⟨c, hc⟩ := hN b hb
      refine ⟨r * c, ?_, by
        change algebraMap R R' (r * c) = _; rw [map_mul, hc, Algebra.smul_def, mul_assoc]⟩
      change algebraMap R R' (r * c) ∈ Submodule.span R {(uπ : R') ^ N} * M
      rw [map_mul, hc, ← Algebra.smul_def, ← smul_mul_assoc]
      exact Submodule.mul_mem_mul (Submodule.smul_mem (Submodule.span R {(uπ : R') ^ N}) r
        (Submodule.mem_span_singleton_self ((uπ : R') ^ N))) hb
    have hmul_map (A B : Ideal R) :
        Submodule.map fAlg (A * B) = Submodule.map fAlg A * Submodule.map fAlg B := by
      refine le_antisymm ?_ (Submodule.mul_le.mpr fun _ ⟨a, ha, h1⟩ _ ⟨b, hb, h2⟩ ↦
        ⟨a * b, Submodule.mul_mem_mul ha hb, h1 ▸ h2 ▸ map_mul (algebraMap R R') a b⟩)
      rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]; intro a ha b hb
      change algebraMap R R' (a * b) ∈ Submodule.map fAlg A * Submodule.map fAlg B
      rw [map_mul]; exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha)
        (Submodule.mem_map_of_mem hb)
    have hmul : J₁ * J₂ = Ideal.span {π} ^ (N₁ + N₂) :=
      Submodule.map_injective_of_injective (f := fAlg) hinj <| by
        rw [hmul_map, hmap_eq I.1 N₁ hN₁, hmap_eq (I⁻¹).1 N₂ hN₂, mul_mul_mul_comm,
          Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_add,
          show I.1 * (I⁻¹).1 = 1 from I.mul_inv, mul_one, Ideal.span_singleton_pow,
          Submodule.map_span, Set.image_singleton]
        change Submodule.span R {(uπ : R') ^ (N₁ + N₂)} =
          Submodule.span R {algebraMap R R' (π ^ (N₁ + N₂))}; rw [hpow]
    obtain ⟨r, -, uJ, huJ⟩ := associated_prime_pow_of_mul_eq_pow
      (Ideal.prime_span_singleton_iff.mpr hπ) hmul
    have hJ₁ : J₁ = Ideal.span {π ^ r} := by
      rw [← Ideal.span_singleton_pow, ← huJ, Ideal.isUnit_iff.mp uJ.isUnit, Ideal.mul_top]
    have hI_span : I.1 = Submodule.span R {((uπ ^ ((r : ℤ) - N₁) : R'ˣ) : R')} := by
      have hspan : Submodule.span R {(uπ : R') ^ N₁} * I.1 = Submodule.span R {(uπ : R') ^ r} := by
        rw [← hmap_eq I.1 N₁ hN₁, show ((Submodule.span R {(uπ : R') ^ N₁} * I.1).comap fAlg) =
            J₁ from rfl, hJ₁, Submodule.map_span, Set.image_singleton]
        change Submodule.span R {algebraMap R R' (π ^ r)} = _; rw [hpow]
      have h2 := congrArg (Submodule.span R {(((uπ ^ N₁)⁻¹ : R'ˣ) : R')} * ·) hspan
      have hinv1 : (((uπ ^ N₁)⁻¹ : R'ˣ) : R') * (uπ : R') ^ N₁ = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hinv2 : (((uπ ^ N₁)⁻¹ : R'ˣ) : R') * (uπ : R') ^ r =
          ((uπ ^ ((r : ℤ) - N₁) : R'ˣ) : R') := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast uπ r,
          ← zpow_natCast uπ N₁, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
      rw [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, hinv1,
        ← Submodule.one_eq_span, one_mul, Submodule.span_mul_span, Set.singleton_mul_singleton,
        hinv2] at h2; exact h2
    change I ∈ (Submodule.unitsToPic R R').ker
    rw [Submodule.ker_unitsToPic]; exact ⟨uπ ^ ((r : ℤ) - N₁), Units.ext hI_span.symm⟩
  · intro c; obtain ⟨J, ⟨eJ⟩⟩ := Module.Invertible.exists_linearEquiv_ideal R' c
    have hJ0 : J ≠ ⊥ := fun h0 ↦
      have _ : Subsingleton c := eJ.toEquiv.subsingleton_congr.mpr (by rw [h0]; infer_instance)
      have _ : Subsingleton R' :=
        (Module.Invertible.linearEquiv R' c).toEquiv.subsingleton_congr.mp inferInstance
      zero_ne_one (Subsingleton.elim (0 : R') 1)
    let I : Ideal R := J.under R
    have hI0 : I ≠ ⊥ := fun h0 ↦ hJ0 <| by
      rw [← IsLocalization.map_under (Submonoid.powers π) R' J, show J.under R = ⊥ from h0,
        Ideal.map_bot]
    let K := FractionRing R; let fI : FractionalIdeal (nonZeroDivisors R) K := I
    have hunit_sub : IsUnit fI.coeToSubmodule := IsUnit.of_mul_eq_one (fI⁻¹).coeToSubmodule <| by
      rw [← FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeIdeal_mul_inv I hI0,
        FractionalIdeal.coeToSubmodule_one]
    have _ : Module.Invertible R I := Module.Invertible.congr
      (Submodule.equivMapOfInjective (Algebra.linearMap R K)
        (FaithfulSMul.algebraMap_injective R K) I ≪≫ₗ
        LinearEquiv.ofEq _ (hunit_sub.unit : (Submodule R K)ˣ).1
          (by rw [hunit_sub.unit_spec]; rfl)).symm
    let mulI : R' ⊗[R] I →ₗ[R'] R' :=
      (TensorProduct.AlgebraTensorModule.rid R R' R').toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor R' R' I.subtype
    have hmul_inj : Function.Injective mulI :=
      (TensorProduct.AlgebraTensorModule.rid R R' R').injective.comp <|
        (funext fun x ↦ TensorProduct.inductionOn x (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by
          rw [map_add, map_add, h₁, h₂] : (TensorProduct.AlgebraTensorModule.lTensor R' R'
            I.subtype : R' ⊗[R] I → R' ⊗[R] R) = I.subtype.lTensor R') ▸
          Module.Flat.lTensor_preserves_injective_linearMap (M := R') I.subtype I.subtype_injective
    have hmul_rng : LinearMap.range mulI = J := by
      rw [← IsLocalization.map_under (Submonoid.powers π) R' J]
      refine le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ TensorProduct.inductionOn
        (motive := fun x ↦ mulI x ∈ I.map (algebraMap R R')) x (fun r' a ↦ by
          simp only [mulI, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
            LinearEquiv.coe_toLinearMap, TensorProduct.AlgebraTensorModule.rid_tmul,
            Submodule.coe_subtype, Algebra.smul_def, mul_comm]
          exact Ideal.mul_mem_left _ r' (Ideal.mem_map_of_mem _ a.2))
        fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂) ?_
      rw [Ideal.map, Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩; exact ⟨1 ⊗ₜ[R] ⟨a, ha⟩, by simp [mulI, Algebra.smul_def]⟩
    refine ⟨CommRing.Pic.mk R I, ?_⟩; rw [CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_iff]
    exact ⟨TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R' R')
      (CommRing.Pic.mk.linearEquiv R I) ≪≫ₗ
      LinearEquiv.ofInjective mulI hmul_inj ≪≫ₗ LinearEquiv.ofEq _ _ hmul_rng ≪≫ₗ eJ.symm⟩
private lemma exists_principal_affine_nbhd {Ω : Type u} [Field Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (x : C) (hx : IsClosed ({x} : Set C)) :
    ∃ (V : C.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (π : Γ(C, V)),
      IsDedekindDomain Γ(C, V) ∧ Prime π ∧
        V ⊓ ⟨{x}ᶜ, hx.isOpen_compl⟩ = C.basicOpen π ∧
        Nonempty (C.basicOpen π : C.Opens) := by
  classical
  obtain ⟨V₀, hV₀, hxV₀, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : C.Opens)) trivial
  have _ : Nonempty V₀ := ⟨⟨x, hxV₀⟩⟩; have _ : IsAffine (V₀ : Scheme) := hV₀
  let _ : (V₀ : Scheme).Over (Spec (.of Ω)) := ⟨V₀.ι ≫ (C ↘ Spec (.of Ω))⟩
  have _ : SmoothOfRelativeDimension 1 ((V₀ : Scheme) ↘ Spec (.of Ω)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (V₀.ι ≫ (C ↘ Spec (.of Ω))))
  have _ : Smooth ((V₀ : Scheme) ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
  have _ : IsLocallyNoetherian (V₀ : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian ((V₀ : Scheme) ↘ Spec (.of Ω))
  have _ : IsNoetherianRing Γ(C, V₀) :=
    have _ : IsNoetherianRing Γ((V₀ : Scheme), ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top (V₀ : Scheme)⟩
    isNoetherianRing_of_ringEquiv Γ((V₀ : Scheme), ⊤) V₀.topIso.commRingCatIsoToRingEquiv
  have hringV₀ : ringKrullDim Γ(C, V₀) = 1 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Γ(C, V₀))).symm.trans <|
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso hV₀.isoSpec)).isHomeomorph
        |>.topologicalKrullDim_eq.symm.trans
          (topologicalKrullDim_eq_of_smoothOfRelativeDimension ((V₀ : Scheme) ↘ Spec (.of Ω)))
  have hDed0 : IsDedekindDomain Γ(C, V₀) := by
    rw [isDedekindDomain_iff_isDiscreteValuationRing_atPrime]
    refine ⟨inferInstance, fun p hp0 hp ↦ ?_⟩
    let y : (V₀ : Scheme) := hV₀.isoSpec.inv ⟨p, hp⟩
    have _ : IsRegularLocalRing ((V₀ : Scheme).presheaf.stalk y) :=
      isRegularLocalRing_stalk_of_smooth ((V₀ : Scheme) ↘ Spec (.of Ω)) y
    have _ : IsIso (hV₀.isoSpec.inv.stalkMap ⟨p, hp⟩) :=
      ((isIso_iff_isIso_stalkMap hV₀.isoSpec.inv).mp hV₀.isoSpec.isIso_inv).2 ⟨p, hp⟩
    have _ : IsRegularLocalRing (Localization.AtPrime p) := IsRegularLocalRing.of_ringEquiv
      ((StructureSheaf.stalkIso Γ(C, V₀) ⟨p, hp⟩).toRingEquiv.trans
        (asIso (hV₀.isoSpec.inv.stalkMap ⟨p, hp⟩)).commRingCatIsoToRingEquiv.symm).symm
    have hle : (p.height : WithBot ℕ∞) ≤ 1 := hringV₀ ▸ Ideal.height_le_ringKrullDim_of_isPrime
    have hpos : 0 < p.height := by
      rw [PrimeSpectrum.height_eq_orderHeight (⟨p, hp⟩ : PrimeSpectrum Γ(C, V₀)), Order.height_pos]
      exact fun hmin ↦ hp0 (le_antisymm (hmin (show (⟨⊥, Ideal.isPrime_bot⟩ :
        PrimeSpectrum Γ(C, V₀)) ≤ ⟨p, hp⟩ from bot_le)) bot_le)
    have hht : p.height = 1 := le_antisymm (by exact_mod_cast hle) (Order.succ_le_of_lt hpos)
    exact IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr <| by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hht]; rfl
  let p : PrimeSpectrum Γ(C, V₀) := hV₀.isoSpec.hom ⟨x, hxV₀⟩
  have hp_max : p.asIdeal.IsMaximal := hV₀.primeIdealOf_isMaximal_of_isClosed ⟨x, hxV₀⟩ hx
  have hp_ne : p.asIdeal ≠ ⊥ := fun h0 ↦
    have _ : Subsingleton (PrimeSpectrum Γ(C, V₀)) := ⟨fun q₁ q₂ ↦ PrimeSpectrum.ext <|
      (hp_max.eq_of_le q₁.isPrime.ne_top (h0 ▸ bot_le)).symm.trans
        (hp_max.eq_of_le q₂.isPrime.ne_top (h0 ▸ bot_le))⟩
    zero_ne_one ((Order.krullDim_eq_zero : ringKrullDim Γ(C, V₀) = 0).symm.trans hringV₀)
  have _ : IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) :=
    (isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mp hDed0).2 p.asIdeal hp_ne p.isPrime
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime p.asIdeal)
  obtain ⟨⟨π₀, s₀⟩, hs₀⟩ := IsLocalization.surj p.asIdeal.primeCompl ϖ
  have hπ₀_irr : Irreducible (algebraMap Γ(C, V₀) (Localization.AtPrime p.asIdeal) π₀) :=
    Associated.irreducible ⟨(IsLocalization.map_units _ s₀).unit, hs₀⟩ hϖ
  have hπ₀_mem : π₀ ∈ p.asIdeal := by
    by_contra hnot; exact hπ₀_irr.not_isUnit (IsLocalization.map_units
      (Localization.AtPrime p.asIdeal) (⟨π₀, hnot⟩ : p.asIdeal.primeCompl))
  have hmax_eq : IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) =
      Ideal.span {algebraMap Γ(C, V₀) (Localization.AtPrime p.asIdeal) π₀} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ₀_irr
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian p.asIdeal
  have hex_clr (a : Γ(C, V₀)) (ha : a ∈ p.asIdeal) :
      ∃ t ∈ p.asIdeal.primeCompl, ∃ b : Γ(C, V₀), t * a = b * π₀ := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp <| by
      rw [← hmax_eq, ← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal
        (Localization.AtPrime p.asIdeal)]; exact Ideal.mem_map_of_mem _ ha
    obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj p.asIdeal.primeCompl q
    exact ⟨t.1, t.2, b, IsLocalization.injective (Localization.AtPrime p.asIdeal)
      p.asIdeal.primeCompl_le_nonZeroDivisors <| by
        rw [map_mul, map_mul, ← hq, mul_left_comm, ← ht]; ring⟩
  let t : Γ(C, V₀) := ∏ a ∈ S, if ha : a ∈ p.asIdeal then (hex_clr a ha).choose else 1
  have ht_not : t ∉ p.asIdeal := Submonoid.prod_mem p.asIdeal.primeCompl fun a _ ↦ by
    split_ifs with ha; exacts [(hex_clr a ha).choose_spec.1, one_mem _]
  have ht0 : t ≠ 0 := fun h0 ↦ ht_not (h0 ▸ zero_mem _)
  let V : C.Opens := C.basicOpen t; have hV : IsAffineOpen V := hV₀.basicOpen t
  have hV_le : V ≤ V₀ := C.basicOpen_le t
  have hfrom_pt {W : C.Opens} (hW : IsAffineOpen W) (y : C) (hyW : y ∈ W) :
      hW.fromSpec.base (hW.isoSpec.hom ⟨y, hyW⟩) = y :=
    (Scheme.Hom.comp_apply hW.isoSpec.hom hW.fromSpec ⟨y, hyW⟩).symm.trans <| by
      rw [IsAffineOpen.isoSpec_hom_fromSpec]; rfl
  have hxV : x ∈ V := by rw [← hfrom_pt hV₀ x hxV₀]; change hV₀.isoSpec.hom ⟨x, hxV₀⟩ ∈
      hV₀.fromSpec ⁻¹ᵁ C.basicOpen t; rw [hV₀.fromSpec_preimage_basicOpen t]; exact ht_not
  have _ : Nonempty V := ⟨⟨x, hxV⟩⟩; have hlocV : IsLocalization.Away t Γ(C, V) :=
    hV₀.isLocalization_basicOpen t
  let _ : Algebra Γ(C, V₀) Γ(C, V) := (C.presheaf.map (homOfLE hV_le).op).hom.toAlgebra
  have hDedV : IsDedekindDomain Γ(C, V) := IsLocalization.isDedekindDomain Γ(C, V₀)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ht0)) Γ(C, V)
  let π : Γ(C, V) := algebraMap Γ(C, V₀) Γ(C, V) π₀
  let pV : PrimeSpectrum Γ(C, V) := hV.isoSpec.hom ⟨x, hxV⟩
  have hpV_max : pV.asIdeal.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed ⟨x, hxV⟩ hx
  have hpV_under : pV.asIdeal.under Γ(C, V₀) = p.asIdeal := by
    have hcomm : Spec.map (C.presheaf.map (homOfLE hV_le).op) ≫ hV₀.fromSpec = hV.fromSpec := by
      apply (cancel_epi hV.isoSpec.hom).mp
      rw [← Category.assoc, hV.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map,
        Category.assoc, ← hV₀.isoSpec_hom, IsAffineOpen.isoSpec_hom_fromSpec, C.homOfLE_ι,
        IsAffineOpen.toSpecΓ_fromSpec]
    exact congrArg PrimeSpectrum.asIdeal <| hV₀.fromSpec.isOpenEmbedding.injective <| by
      change (Spec.map (C.presheaf.map (homOfLE hV_le).op) ≫ hV₀.fromSpec).base pV = _
      rw [hcomm]; exact (hfrom_pt hV x hxV).trans (hfrom_pt hV₀ x hxV₀).symm
  have hpV_span : pV.asIdeal = Ideal.span {π} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem pV.asIdeal).mpr <| by
      rw [← Ideal.mem_under, hpV_under]; exact hπ₀_mem)
    rw [← IsLocalization.map_under (Submonoid.powers t) Γ(C, V) pV.asIdeal, hpV_under, ← hS,
      Ideal.map_span, Ideal.span_le]
    rintro _ ⟨a, haS, rfl⟩; have ha : a ∈ p.asIdeal := hS ▸ Ideal.subset_span haS
    obtain ⟨_, b, hab⟩ := (hex_clr a ha).choose_spec
    have hdvd : (hex_clr a ha).choose ∣ t := by
      simpa only [ha, ↓reduceDIte] using
        Finset.dvd_prod_of_mem (fun a ↦ if ha : a ∈ p.asIdeal then (hex_clr a ha).choose else 1) haS
    obtain ⟨u, hu⟩ := isUnit_of_dvd_unit (map_dvd (algebraMap Γ(C, V₀) Γ(C, V)) hdvd)
      (IsLocalization.Away.algebraMap_isUnit t)
    change _ ∈ Ideal.span {π}; rw [Ideal.mem_span_singleton]
    refine ⟨(u⁻¹ : Γ(C, V)ˣ) * algebraMap Γ(C, V₀) Γ(C, V) b,
      mul_left_cancel₀ u.isUnit.ne_zero ?_⟩
    rw [← mul_assoc, mul_comm (u : Γ(C, V)) π, mul_assoc, ← mul_assoc (u : Γ(C, V)),
      Units.mul_inv, one_mul, mul_comm π, hu, ← map_mul, hab, map_mul]
  have hπ0 : π ≠ 0 := fun h0 ↦ hp_ne <| by
    rw [← hpV_under, hpV_span, h0, Ideal.span_singleton_zero, Ideal.under_def,
      Ideal.comap_bot_of_injective _ (IsLocalization.injective Γ(C, V)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ht0)))]
  have hopen_eq : V ⊓ ⟨{x}ᶜ, hx.isOpen_compl⟩ = C.basicOpen π := by
    ext y; refine ⟨fun ⟨hyV, hyx⟩ ↦ ?_, fun hy ↦ ⟨C.basicOpen_le π hy, fun hyx ↦ ?_⟩⟩
    · let q : PrimeSpectrum Γ(C, V) := hV.isoSpec.hom ⟨y, hyV⟩
      rw [← hfrom_pt hV y hyV]; change q ∈ hV.fromSpec ⁻¹ᵁ C.basicOpen π
      rw [hV.fromSpec_preimage_basicOpen π]; intro hmem
      have heq : q = pV := PrimeSpectrum.ext (hpV_max.eq_of_le q.isPrime.ne_top
        (by rw [hpV_span, Ideal.span_singleton_le_iff_mem]; exact hmem)).symm
      exact hyx ((hfrom_pt hV y hyV).symm.trans ((congrArg hV.fromSpec.base heq).trans
        (hfrom_pt hV x hxV)))
    · subst hyx; rw [← hfrom_pt hV y hxV] at hy
      have hy' : pV ∈ hV.fromSpec ⁻¹ᵁ C.basicOpen π := hy
      rw [hV.fromSpec_preimage_basicOpen π] at hy'
      exact hy' (hpV_span ▸ Ideal.subset_span (Set.mem_singleton π))
  exact ⟨V, hV, hxV, π, hDedV, (Ideal.span_singleton_prime hπ0).mp (hpV_span ▸ pV.isPrime),
    hopen_eq, ⟨⟨hV.fromSpec.base ⟨⊥, Ideal.isPrime_bot⟩, by
      change (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(C, V)) ∈ hV.fromSpec ⁻¹ᵁ C.basicOpen π
      rw [hV.fromSpec_preimage_basicOpen π]; exact hπ0⟩⟩⟩
/-- Open inclusions induce monomorphisms in the small étale site `C.Etale`. -/
theorem mono_opensToEtale_map (C : Scheme.{u}) {U V : C.Opens} (h : U ≤ V) :
    Mono (C.opensToEtale.map (homOfLE h)) := by
  have hmono_left : Mono ((Scheme.Etale.forget C).map (C.opensToEtale.map (homOfLE h))).left :=
    inferInstanceAs (Mono (C.homOfLE h))
  have _ : Mono ((Scheme.Etale.forget C).map (C.opensToEtale.map (homOfLE h))) :=
    @Over.mono_of_mono_left _ _ _ _ _ ((Scheme.Etale.forget C).map (C.opensToEtale.map (homOfLE h)))
      hmono_left
  exact ⟨fun g₁ g₂ heq ↦ (Scheme.Etale.forgetFullyFaithful C).map_injective <|
    (cancel_mono ((Scheme.Etale.forget C).map (C.opensToEtale.map (homOfLE h)))).mp <| by
      rw [← Functor.map_comp, ← Functor.map_comp, heq]⟩
private def smallEtaleSliceRestrictGmIso (C : Scheme.{u}) (U : C.Etale) :
    (smallEtaleSliceRestrict C U Ab).obj C.smallEtaleGm ≅ U.left.smallEtaleGm :=
  let hobj (W : U.left.Etaleᵒᵖ) := smallEtaleSliceRestrict_obj_obj C U C.smallEtaleGm W
  let e : ((smallEtaleSliceRestrict C U Ab).obj C.smallEtaleGm).obj ≅ U.left.smallEtaleGm.obj :=
    NatIso.ofComponents (fun W ↦ eqToIso (hobj W)) fun {W₁ W₂} φ ↦ by
      change ((smallEtaleSliceRestrict C U Ab).obj C.smallEtaleGm).obj.map φ ≫
          eqToHom (hobj W₂) = eqToHom (hobj W₁) ≫ U.left.smallEtaleGm.obj.map φ
      rw [smallEtaleSliceRestrict_obj_map]
      exact (Category.assoc _ _ _).trans <| congrArg (eqToHom _ ≫ ·) <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
          ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans (Category.comp_id _)
  { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩
    hom_inv_id := Sheaf.hom_ext e.hom_inv_id, inv_hom_id := Sheaf.hom_ext e.inv_hom_id }
private def baseChangeCompForgetIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).smallEtaleBaseChange ⋙ Scheme.Etale.forget X ≅
      (g.smallEtaleBaseChange ⋙ f.smallEtaleBaseChange) ⋙ Scheme.Etale.forget X :=
  (f ≫ g).smallEtaleBaseChangeCompForgetIso ≪≫
    Functor.isoWhiskerLeft (Scheme.Etale.forget Z) (Over.pullbackComp f g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight g.smallEtaleBaseChangeCompForgetIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ f.smallEtaleBaseChangeCompForgetIso.symm ≪≫
    (Functor.associator _ _ _).symm
private def baseChangeCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).smallEtaleBaseChange ≅ g.smallEtaleBaseChange ⋙ f.smallEtaleBaseChange :=
  ((Scheme.Etale.forgetFullyFaithful X).whiskeringRight Z.Etale).preimageIso
    (baseChangeCompForgetIso f g)
private def baseChangeCompIsoOfEq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (heq : f ≫ g = h) :
    h.smallEtaleBaseChange ≅ g.smallEtaleBaseChange ⋙ f.smallEtaleBaseChange := by
  subst heq; exact baseChangeCompIso f g
private lemma baseChangeCompIsoOfEq_proj {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (heq : f ≫ g = h) (W : Z.Etale) :
    ((baseChangeCompIsoOfEq heq).inv.app W).left ≫
        (Comma.leftIso (h.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫
        pullback.fst ((Scheme.Etale.forget Z).obj W).hom h =
      (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (g.smallEtaleBaseChange.obj W))).hom ≫
        pullback.fst ((Scheme.Etale.forget Y).obj (g.smallEtaleBaseChange.obj W)).hom f ≫
        (Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫
        pullback.fst ((Scheme.Etale.forget Z).obj W).hom g := by
  subst heq; dsimp only [baseChangeCompIsoOfEq]
  have h1 : ((baseChangeCompIso f g).inv.app W).left ≫
      (Comma.leftIso ((f ≫ g).smallEtaleBaseChangeCompForgetIso.app W)).hom =
      (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (g.smallEtaleBaseChange.obj W))).hom ≫
        ((Over.pullback f).map (g.smallEtaleBaseChangeCompForgetIso.hom.app W)).left ≫
        ((Over.pullbackComp f g).inv.app ((Scheme.Etale.forget Z).obj W)).left := by
    let ff := (Scheme.Etale.forgetFullyFaithful X).whiskeringRight Z.Etale
    have hm : ((baseChangeCompIso f g).inv.app W).left =
        ((baseChangeCompForgetIso f g).inv.app W).left :=
      congrArg (fun η ↦ (η.app W).left) (ff.map_preimage (baseChangeCompForgetIso f g).inv)
    simp only [baseChangeCompForgetIso, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerRight_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Category.id_comp, Category.comp_id, Over.comp_left] at hm
    have hinv : ((f ≫ g).smallEtaleBaseChangeCompForgetIso.inv.app W).left ≫
        (Comma.leftIso ((f ≫ g).smallEtaleBaseChangeCompForgetIso.app W)).hom = 𝟙 _ := by
      change ((f ≫ g).smallEtaleBaseChangeCompForgetIso.inv.app W ≫
        (f ≫ g).smallEtaleBaseChangeCompForgetIso.hom.app W).left = 𝟙 _
      rw [Iso.inv_hom_id_app]; rfl
    exact (congrArg (· ≫ _) hm).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) hinv).trans <| (Category.comp_id _).trans (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  have h2 : ((Over.pullbackComp f g).inv.app ((Scheme.Etale.forget Z).obj W)).left ≫
      pullback.fst ((Scheme.Etale.forget Z).obj W).hom (f ≫ g) =
      pullback.fst (pullback.snd ((Scheme.Etale.forget Z).obj W).hom g) f ≫
        pullback.fst ((Scheme.Etale.forget Z).obj W).hom g := by
    have hc := congrArg CommaMorphism.left <|
      conjugateEquiv_counit ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g))
        (Over.mapPullbackAdj (f ≫ g)) (Over.mapComp f g).hom ((Scheme.Etale.forget Z).obj W)
    exact hc.trans (Category.id_comp _)
  refine (congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)))
  change pullback.lift (pullback.fst _ f ≫
      (Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app W)).hom)
      (pullback.snd _ f) _ ≫ pullback.fst _ f = _
  exact pullback.lift_fst _ _ _
private def baseChangeTermIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.Etale.mk (𝟙 X) ≅ f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 Y)) :=
  (Scheme.Etale.forgetFullyFaithful X).preimageIso <|
    (Over.isoMk (@asIso _ _ _ _ (pullback.snd (𝟙 Y) f)
        (IsPullback.of_hasPullback (𝟙 Y) f).isIso_snd_of_isIso) (Category.comp_id _)).symm ≪≫
      (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk (𝟙 Y))).symm
private abbrev etaleHom {C : Scheme.{u}} (W : C.Etale) : W.left ⟶ C := W.hom
private lemma smallEtaleSliceRestrict_comp_sheafToPresheaf {C : Scheme.{u}} (W : C.Etale) :
    smallEtaleSliceRestrict C W Ab ⋙ sheafToPresheaf W.left.smallEtaleTopology Ab =
      sheafToPresheaf C.smallEtaleTopology Ab ⋙
        (Functor.whiskeringLeft W.left.Etaleᵒᵖ C.Etaleᵒᵖ Ab).obj
          (C.etaleLocalizationFunctor W ⋙ Over.forget W).op := by
  have h1 : ((C.etaleLocalizationEquiv W).sheafCongr W.left.smallEtaleTopology
      (C.smallEtaleTopology.over W) Ab).inverse ⋙ sheafToPresheaf W.left.smallEtaleTopology Ab =
    sheafToPresheaf (C.smallEtaleTopology.over W) Ab ⋙
      (Functor.whiskeringLeft W.left.Etaleᵒᵖ (Over W)ᵒᵖ Ab).obj
        (C.etaleLocalizationEquiv W).functor.op := rfl
  rw [smallEtaleSliceRestrict_def, C.etaleSliceSheafEquiv_def, Functor.assoc, h1,
    C.etaleLocalizationEquiv_functor]; rfl
private def smallEtaleSliceDiag {C : Scheme.{u}} (W : C.Etale) :
    Scheme.Etale.mk (𝟙 W.left) ⟶ (etaleHom W).smallEtaleBaseChange.obj W :=
  MorphismProperty.Over.homMk
    (pullback.lift (𝟙 W.left) (𝟙 W.left) rfl ≫
      (Comma.leftIso ((etaleHom W).smallEtaleBaseChangeCompForgetIso.app W)).inv)
    (by
      change (pullback.lift (𝟙 W.left) (𝟙 W.left) rfl ≫ _) ≫ _ = 𝟙 W.left
      have hw : (Comma.leftIso ((etaleHom W).smallEtaleBaseChangeCompForgetIso.app W)).inv ≫
          ((etaleHom W).smallEtaleBaseChange.obj W).hom = pullback.snd (etaleHom W) (etaleHom W) :=
        Over.w ((etaleHom W).smallEtaleBaseChangeCompForgetIso.inv.app W)
      exact (Category.assoc _ _ _).trans <|
        (congrArg (pullback.lift (𝟙 W.left) (𝟙 W.left) rfl ≫ ·) hw).trans (pullback.lift_snd _ _ _))
private def smallEtaleSliceBaseAdj {C : Scheme.{u}} (W : C.Etale) :
    C.etaleLocalizationFunctor W ⋙ Over.forget W ⊣ (etaleHom W).smallEtaleBaseChange :=
  (Over.mapPullbackAdj (etaleHom W)).restrictFullyFaithful
    (L := C.etaleLocalizationFunctor W ⋙ Over.forget W) (R := (etaleHom W).smallEtaleBaseChange)
    (Scheme.Etale.forgetFullyFaithful W.left) (Scheme.Etale.forgetFullyFaithful C)
    (Iso.refl _) (etaleHom W).smallEtaleBaseChangeCompForgetIso.symm
private lemma smallEtaleSliceBaseAdj_counit_left {C : Scheme.{u}} (W : C.Etale) (Z : C.Etale) :
    ((smallEtaleSliceBaseAdj W).counit.app Z).left =
      (Comma.leftIso ((etaleHom W).smallEtaleBaseChangeCompForgetIso.app Z)).hom ≫
        pullback.fst ((Scheme.Etale.forget C).obj Z).hom (etaleHom W) := by
  have h1 := congrArg CommaMorphism.left
    ((Over.mapPullbackAdj (etaleHom W)).map_restrictFullyFaithful_counit_app
      (L := C.etaleLocalizationFunctor W ⋙ Over.forget W) (R := (etaleHom W).smallEtaleBaseChange)
      (Scheme.Etale.forgetFullyFaithful W.left) (Scheme.Etale.forgetFullyFaithful C)
      (Iso.refl _) (etaleHom W).smallEtaleBaseChangeCompForgetIso.symm Z)
  change ((smallEtaleSliceBaseAdj W).counit.app Z).left = _ at h1
  rw [h1]; simp only [Iso.refl_inv, NatTrans.id_app, Iso.symm_inv]; rfl
private def smallEtaleSliceRestrictAdj {C : Scheme.{u}} (W : C.Etale) :
    smallEtaleSliceRestrict C W Ab ⊣ (etaleHom W).smallEtalePushforward Ab :=
  ((smallEtaleSliceBaseAdj W).op.whiskerLeft Ab).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf C.smallEtaleTopology Ab)
    (fullyFaithfulSheafToPresheaf W.left.smallEtaleTopology Ab)
    (eqToIso (smallEtaleSliceRestrict_comp_sheafToPresheaf W).symm)
    ((etaleHom W).smallEtaleBaseChange.sheafPushforwardContinuousCompSheafToPresheafIso
      Ab C.smallEtaleTopology W.left.smallEtaleTopology).symm
private lemma smallEtaleSliceRestrictAdj_unit_app {C : Scheme.{u}} (W : C.Etale)
    (G : Sheaf C.smallEtaleTopology Ab) (Z : C.Etaleᵒᵖ) :
    ((smallEtaleSliceRestrictAdj W).unit.app G).hom.app Z =
      G.obj.map ((smallEtaleSliceBaseAdj W).counit.app Z.unop).op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj C W G
          (op ((etaleHom W).smallEtaleBaseChange.obj Z.unop))).symm := by
  let wAdj := (smallEtaleSliceBaseAdj W).op.whiskerLeft Ab
  have hm := congrArg (fun η ↦ η.app Z)
    (wAdj.map_restrictFullyFaithful_unit_app
      (fullyFaithfulSheafToPresheaf C.smallEtaleTopology Ab)
      (fullyFaithfulSheafToPresheaf W.left.smallEtaleTopology Ab)
      (eqToIso (smallEtaleSliceRestrict_comp_sheafToPresheaf W).symm)
      ((etaleHom W).smallEtaleBaseChange.sheafPushforwardContinuousCompSheafToPresheafIso
        Ab C.smallEtaleTopology W.left.smallEtaleTopology).symm G)
  have heq_app : ((eqToIso (smallEtaleSliceRestrict_comp_sheafToPresheaf W).symm).hom.app G).app
      ((etaleHom W).smallEtaleBaseChange.op.obj Z) =
      eqToHom (smallEtaleSliceRestrict_obj_obj C W G
        (op ((etaleHom W).smallEtaleBaseChange.obj Z.unop))).symm := by
    simp only [eqToIso.hom, eqToHom_app]; rfl
  have hw_unit : (wAdj.unit.app G.obj).app Z =
      G.obj.map ((smallEtaleSliceBaseAdj W).counit.app Z.unop).op := by
    dsimp only [wAdj, Adjunction.whiskerLeft]
    simp only [NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Category.id_comp, Category.comp_id]; rfl
  refine hm.trans ?_
  change (wAdj.unit.app G.obj).app Z ≫
      ((eqToIso (smallEtaleSliceRestrict_comp_sheafToPresheaf W).symm).hom.app G).app
        ((etaleHom W).smallEtaleBaseChange.op.obj Z) ≫ 𝟙 _ = _
  rw [Category.comp_id, hw_unit, heq_app]; rfl
private lemma smallEtaleH'_pullback_diag_isIso {C : Scheme.{u}} (W : C.Etale)
    (F : Sheaf C.smallEtaleTopology Ab) (n : ℕ) :
    have _ : ((etaleHom W).smallEtaleBaseChange.sheafPushforwardContinuous Ab
        C.smallEtaleTopology W.left.smallEtaleTopology).IsRightAdjoint :=
      (etaleHom W).instIsRightAdjointSmallEtalePushforward Ab
    have _ : PreservesFiniteLimits ((etaleHom W).smallEtaleBaseChange.sheafPullback Ab
        C.smallEtaleTopology W.left.smallEtaleTopology) :=
      inferInstanceAs (PreservesFiniteLimits ((etaleHom W).smallEtalePullback Ab))
    IsIso (Sheaf.H'.pullback ((etaleHom W).smallEtaleBaseChange.sheafPullback Ab
        C.smallEtaleTopology W.left.smallEtaleTopology)
      ((etaleHom W).smallEtaleBaseChange.freeYonedaSheafToSheafPullback
        C.smallEtaleTopology W.left.smallEtaleTopology) F n (smallEtaleSliceDiag W)) := by
  intro _ _; let T : W.left.Etale := Scheme.Etale.mk (𝟙 W.left); let ψ := smallEtaleSliceDiag W
  let eC := Comma.leftIso ((etaleHom W).smallEtaleBaseChangeCompForgetIso.app W)
  let adj_R := smallEtaleSliceRestrictAdj W
  let adj_pb := (etaleHom W).smallEtaleBaseChange.sheafAdjunctionContinuous Ab
    C.smallEtaleTopology W.left.smallEtaleTopology
  let e_g : smallEtaleSliceRestrict C W Ab ≅
      (etaleHom W).smallEtaleBaseChange.sheafPullback Ab
        C.smallEtaleTopology W.left.smallEtaleTopology := Adjunction.leftAdjointUniq adj_R adj_pb
  have _ : (C.smallEtaleTopology.overPullback Ab W).IsRightAdjoint :=
    instIsRightAdjointOverPullbackSmallEtaleTopology C W
  have _ : PreservesFiniteLimits ((Over.forget W).sheafPullback Ab
      (C.smallEtaleTopology.over W) C.smallEtaleTopology) :=
    instPreservesFiniteLimitsOverForgetSheafPullbackSmallEtaleTopology C W
  let adj_O : (Over.forget W).sheafPullback Ab (C.smallEtaleTopology.over W) C.smallEtaleTopology ⊣
      C.smallEtaleTopology.overPullback Ab W := (Over.forget W).sheafAdjunctionContinuous Ab _ _
  let L_W := (C.etaleSliceSheafEquiv W Ab).functor ⋙
    (Over.forget W).sheafPullback Ab (C.smallEtaleTopology.over W) C.smallEtaleTopology
  let adj_W : L_W ⊣ smallEtaleSliceRestrict C W Ab :=
    (C.etaleSliceSheafEquiv W Ab).toAdjunction.comp adj_O
  let adj_g := adj_W.ofNatIsoRight e_g
  have _ : PreservesFiniteLimits L_W := inferInstance
  have _ : PreservesColimitsOfSize.{0, 0} L_W := adj_W.leftAdjoint_preservesColimits.{0, 0}
  have _ : PreservesFiniteColimits L_W := PreservesColimitsOfSize.preservesFiniteColimits L_W
  have hR0 : (smallEtaleSliceRestrict C W Ab).PreservesZeroMorphisms :=
    ⟨fun X Y ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun V ↦ by
      rw [smallEtaleSliceRestrict_map_hom_app]
      change eqToHom _ ≫ (0 : X.obj.obj _ ⟶ Y.obj.obj _) ≫ eqToHom _ = 0
      rw [Limits.zero_comp, Limits.comp_zero]⟩
  have _ : L_W.PreservesZeroMorphisms := ⟨fun X Y ↦ (adj_W.homEquiv X (L_W.obj Y)).injective <| by
    rw [← Category.comp_id (L_W.map 0), adj_W.homEquiv_naturality_left, Limits.zero_comp,
      adj_W.homEquiv_unit, hR0.map_zero, Limits.comp_zero]⟩
  have _ : L_W.Additive := Functor.additive_of_preserves_binary_products L_W
  let c_g := (etaleHom W).smallEtaleBaseChange.freeYonedaSheafToSheafPullback
    C.smallEtaleTopology W.left.smallEtaleTopology
  let α := (adj_g.homEquiv _ _).symm ((freeYonedaSheafFunctor W.left.smallEtaleTopology).map ψ ≫
    c_g.app W)
  have hα_iso : IsIso α := by
    rw [isIso_iff_coyoneda_map_bijective]; intro G
    let eT0 : (C.etaleLocalizationFunctor W ⋙ Over.forget W).obj T ≅ W :=
      MorphismProperty.Over.isoMk (Iso.refl W.left) (Category.id_comp (etaleHom W)).symm
    let iso_G : G.obj.obj (op W) ≅ ((smallEtaleSliceRestrict C W Ab).obj G).obj.obj (op T) :=
      G.obj.mapIso eT0.op ≪≫ (eqToIso (smallEtaleSliceRestrict_obj_obj C W G (op T))).symm
    have hcomm : (fun h ↦ freeYonedaSheafSectionsEquiv W.left.smallEtaleTopology T _
        (adj_g.homEquiv _ _ (α ≫ h))) =
        (fun h ↦ ((e_g.hom.app G).hom.app (op T))
          (iso_G.hom (freeYonedaSheafSectionsEquiv C.smallEtaleTopology W G h))) :=
      funext fun h ↦ by
      rw [adj_g.homEquiv_naturality_right α h, Equiv.apply_symm_apply, Category.assoc,
        freeYonedaSheafSectionsEquiv_naturality_left,
        freeYonedaSheafSectionsEquiv_naturality_right]
      have hcg : freeYonedaSheafSectionsEquiv W.left.smallEtaleTopology
          ((etaleHom W).smallEtaleBaseChange.obj W)
          (((etaleHom W).smallEtaleBaseChange.sheafPullback Ab C.smallEtaleTopology
            W.left.smallEtaleTopology).obj ((freeYonedaSheafFunctor C.smallEtaleTopology).obj W))
            (c_g.app W) =
          (((etaleHom W).smallEtaleBaseChange.sheafAdjunctionContinuous Ab C.smallEtaleTopology
            W.left.smallEtaleTopology).unit.app
              ((freeYonedaSheafFunctor C.smallEtaleTopology).obj W)).hom.app (op W)
            (freeYonedaSheafSectionsEquiv C.smallEtaleTopology W _ (𝟙 _)) :=
        Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
          C.smallEtaleTopology W.left.smallEtaleTopology (etaleHom W).smallEtaleBaseChange W
      have hnat_u : (((etaleHom W).smallEtaleBaseChange.sheafPullback Ab C.smallEtaleTopology
            W.left.smallEtaleTopology).map h).hom.app
              (op ((etaleHom W).smallEtaleBaseChange.obj W))
            ((((etaleHom W).smallEtaleBaseChange.sheafAdjunctionContinuous Ab C.smallEtaleTopology
              W.left.smallEtaleTopology).unit.app
                ((freeYonedaSheafFunctor C.smallEtaleTopology).obj W)).hom.app (op W)
              (freeYonedaSheafSectionsEquiv C.smallEtaleTopology W _ (𝟙 _))) =
          (adj_pb.unit.app G).hom.app (op W)
            (freeYonedaSheafSectionsEquiv C.smallEtaleTopology W G h) :=
        (Functor.sheafAdjunctionContinuous_unit_app_hom_app_freeYonedaSheafSectionsEquiv
          C.smallEtaleTopology W.left.smallEtaleTopology (etaleHom W).smallEtaleBaseChange h).symm
      rw [hcg, hnat_u]
      let uR : G.obj.obj (op W) ⟶ ((smallEtaleSliceRestrict C W Ab).obj G).obj.obj
          (op ((etaleHom W).smallEtaleBaseChange.obj W)) := (adj_R.unit.app G).hom.app (op W)
      have hunit : (adj_pb.unit.app G).hom.app (op W) = uR ≫
            (e_g.hom.app G).hom.app (op ((etaleHom W).smallEtaleBaseChange.obj W)) :=
        (congrArg (fun η ↦ η.hom.app (op W))
          (Adjunction.unit_leftAdjointUniq_hom_app adj_R adj_pb G)).symm
      refine (congrArg ((((etaleHom W).smallEtaleBaseChange.sheafPullback Ab C.smallEtaleTopology
        W.left.smallEtaleTopology).obj G).obj.map ψ.op) ((ConcreteCategory.congr_hom hunit _).trans
          (ConcreteCategory.comp_apply uR _ _))).trans <|
        (NatTrans.naturality_apply (e_g.hom.app G).hom ψ.op _).symm.trans (congrArg _ ?_)
      have hdiag : (C.etaleLocalizationFunctor W ⋙ Over.forget W).map ψ ≫
          (smallEtaleSliceBaseAdj W).counit.app W = eT0.hom := by
        apply (Scheme.Etale.forgetFullyFaithful C).map_injective; ext1
        change (pullback.lift (𝟙 W.left) (𝟙 W.left) rfl ≫ eC.inv) ≫
          ((smallEtaleSliceBaseAdj W).counit.app W).left = 𝟙 W.left
        exact (congrArg (_ ≫ ·) (smallEtaleSliceBaseAdj_counit_left W W)).trans <|
          (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc eC _)).trans (pullback.lift_fst _ _ _)
      have hsec : uR ≫ ((smallEtaleSliceRestrict C W Ab).obj G).obj.map ψ.op = iso_G.hom := by
        have hmid : eqToHom (smallEtaleSliceRestrict_obj_obj C W G
              (op ((etaleHom W).smallEtaleBaseChange.obj W))).symm ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj C W G
              (op ((etaleHom W).smallEtaleBaseChange.obj W))) ≫
            G.obj.map (((C.etaleLocalizationFunctor W).map ψ).left).op ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj C W G (op T)).symm =
            G.obj.map (((C.etaleLocalizationFunctor W).map ψ).left).op ≫
            eqToHom (smallEtaleSliceRestrict_obj_obj C W G (op T)).symm :=
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ _) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans
              (Category.id_comp _)
        exact (congrArg₂ (· ≫ ·) (smallEtaleSliceRestrictAdj_unit_app W G (op W))
          (smallEtaleSliceRestrict_obj_map C W G ψ.op)).trans <|
          (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hmid).trans <|
          (Category.assoc _ _ _).symm.trans <|
            congrArg (· ≫ _) ((G.obj.map_comp _ _).symm.trans <|
              congrArg G.obj.map (op_comp.symm.trans (congrArg op hdiag)))
      exact ConcreteCategory.congr_hom hsec _
    have hbi : Function.Bijective
        (fun h : (freeYonedaSheafFunctor C.smallEtaleTopology).obj W ⟶ G ↦
          freeYonedaSheafSectionsEquiv W.left.smallEtaleTopology T _
            (adj_g.homEquiv _ G (α ≫ h))) := by
      rw [hcomm]
      have _ : IsIso ((e_g.hom.app G).hom.app (op T)) :=
        (((sheafToPresheaf _ _).mapIso (e_g.app G)).app (op T)).isIso_hom
      exact ((asIso ((e_g.hom.app G).hom.app (op T))).addCommGroupIsoToAddEquiv.bijective).comp <|
        (iso_G.addCommGroupIsoToAddEquiv.bijective).comp
          (freeYonedaSheafSectionsEquiv C.smallEtaleTopology W G).bijective
    exact (Function.Bijective.of_comp_iff' ((freeYonedaSheafSectionsEquiv W.left.smallEtaleTopology
      T _).bijective.comp (adj_g.homEquiv _ G).bijective) _).mp hbi
  let pb := (etaleHom W).smallEtaleBaseChange.sheafPullback Ab C.smallEtaleTopology
    W.left.smallEtaleTopology
  have hfac : ∀ x : F.H' n W,
      Sheaf.H'.pullback pb c_g F n ψ x =
        adj_g.extEquiv ((TauCeti.extAddEquivOfIso (asIso α) (Iso.refl F) n).symm x) := fun x ↦ by
    let xE : Abelian.Ext ((freeYonedaSheafFunctor C.smallEtaleTopology).obj W) F n := x
    have hsymm : (TauCeti.extAddEquivOfIso (asIso α) (Iso.refl F) n).symm xE =
        (Abelian.Ext.mk₀ α).comp xE (zero_add n) :=
      (TauCeti.extAddEquivOfIso (asIso α) (Iso.refl F) n).injective <| by
        rw [AddEquiv.apply_symm_apply, TauCeti.extAddEquivOfIso_apply, Iso.refl_hom,
          Abelian.Ext.comp_mk₀_id,
          ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (zero_add n),
          Abelian.Ext.mk₀_comp_mk₀, asIso_inv, IsIso.inv_hom_id, Abelian.Ext.mk₀_id_comp]
    have hnat := adj_g.extEquiv_naturality_right (Abelian.Ext.mk₀ α) xE (zero_add n)
    have hmk : adj_g.extEquiv (Abelian.Ext.mk₀ α) =
        Abelian.Ext.mk₀ ((freeYonedaSheafFunctor W.left.smallEtaleTopology).map ψ ≫ c_g.app W) :=
      (adj_g.extEquiv_mk₀ α).trans (congrArg Abelian.Ext.mk₀ (Equiv.apply_symm_apply _ _))
    exact (Sheaf.H'.pullback_apply pb c_g F n ψ x).trans <|
      (congrArg (·.comp (xE.mapExactFunctor pb) (zero_add n)) hmk.symm).trans <|
        hnat.symm.trans (congrArg adj_g.extEquiv hsymm.symm)
  have heq_fn : (Sheaf.H'.pullback pb c_g F n ψ : _ → _) =
      adj_g.extEquiv ∘ (TauCeti.extAddEquivOfIso (asIso α) (Iso.refl F) n).symm := funext hfac
  exact (AddEquiv.ofBijective _ (heq_fn ▸ adj_g.extEquiv.bijective.comp
    (TauCeti.extAddEquivOfIso (asIso α) (Iso.refl F) n).symm.bijective)).toAddCommGrpIso.isIso_hom
private lemma isIso_smallEtalePullHom_gm_of_isOpenImmersion {C : Scheme.{u}} (W : C.Etale) :
    IsIso (((etaleHom W).smallEtaleAdjunction Ab).homEquiv _ _ |>.symm
      (smallEtaleGmPushHom (etaleHom W))) := by
  let adj_R := smallEtaleSliceRestrictAdj W
  let e_g : smallEtaleSliceRestrict C W Ab ≅ (etaleHom W).smallEtalePullback Ab :=
    Adjunction.leftAdjointUniq adj_R ((etaleHom W).smallEtaleAdjunction Ab)
  let τ := smallEtaleSliceRestrictGmIso C W
  have heq : e_g.hom.app C.smallEtaleGm ≫
      (((etaleHom W).smallEtaleAdjunction Ab).homEquiv _ _).symm
        (smallEtaleGmPushHom (etaleHom W)) = τ.hom := by
    apply (adj_R.homEquiv _ _).injective
    have hL : adj_R.homEquiv _ _ (e_g.hom.app C.smallEtaleGm ≫
        (((etaleHom W).smallEtaleAdjunction Ab).homEquiv _ _).symm
          (smallEtaleGmPushHom (etaleHom W))) = smallEtaleGmPushHom (etaleHom W) := by
      rw [adj_R.homEquiv_unit, Functor.map_comp, ← Category.assoc,
        Adjunction.unit_leftAdjointUniq_hom_app,
        ← ((etaleHom W).smallEtaleAdjunction Ab).homEquiv_unit, Equiv.apply_symm_apply]
    rw [hL, adj_R.homEquiv_unit]; apply Sheaf.hom_ext; apply NatTrans.ext; funext Z
    have hτ_Z : (((etaleHom W).smallEtalePushforward Ab).map τ.hom).hom.app Z =
        eqToHom (smallEtaleSliceRestrict_obj_obj C W C.smallEtaleGm
          (op ((etaleHom W).smallEtaleBaseChange.obj Z.unop))) := rfl
    change (smallEtaleGmPushHom (etaleHom W)).hom.app Z =
      (adj_R.unit.app C.smallEtaleGm).hom.app Z ≫
        (((etaleHom W).smallEtalePushforward Ab).map τ.hom).hom.app Z
    rw [smallEtaleSliceRestrictAdj_unit_app, hτ_Z]
    have hcancel : (C.smallEtaleGm.obj.map ((smallEtaleSliceBaseAdj W).counit.app Z.unop).op ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj C W C.smallEtaleGm
          (op ((etaleHom W).smallEtaleBaseChange.obj Z.unop))).symm) ≫
        eqToHom (smallEtaleSliceRestrict_obj_obj C W C.smallEtaleGm
          (op ((etaleHom W).smallEtaleBaseChange.obj Z.unop))) =
        C.smallEtaleGm.obj.map ((smallEtaleSliceBaseAdj W).counit.app Z.unop).op :=
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans
          (Category.comp_id _)
    refine Eq.trans ?_ hcancel.symm
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
    apply Additive.toMul.injective; apply Units.ext
    exact (congrArg (fun φ : ((etaleHom W).smallEtaleBaseChange.obj Z.unop).left ⟶ Z.unop.left ↦
      φ.appTop.hom (Additive.toMul s).val) (smallEtaleSliceBaseAdj_counit_left W Z.unop)).symm
  have _ : IsIso τ.hom := τ.isIso_hom
  have _ : IsIso (e_g.hom.app C.smallEtaleGm) := (e_g.app C.smallEtaleGm).isIso_hom
  have _ : IsIso (e_g.hom.app C.smallEtaleGm ≫
      (((etaleHom W).smallEtaleAdjunction Ab).homEquiv _ _).symm
        (smallEtaleGmPushHom (etaleHom W))) := heq ▸ inferInstance
  exact IsIso.of_isIso_comp_left (e_g.hom.app C.smallEtaleGm) _
private def smallEtaleCompPushIso {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (heq : f ≫ g = h) :
    h.smallEtalePushforward Ab ≅ f.smallEtalePushforward Ab ⋙ g.smallEtalePushforward Ab :=
  NatIso.ofComponents (fun F ↦
    let e : ((h.smallEtalePushforward Ab).obj F).obj ≅
        ((f.smallEtalePushforward Ab ⋙ g.smallEtalePushforward Ab).obj F).obj :=
      NatIso.ofComponents (fun W : Z.Etaleᵒᵖ ↦ F.obj.mapIso
        ((baseChangeCompIsoOfEq heq).symm.app W.unop).op)
        fun {W₁ W₂} φ ↦ by
          change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
          rw [← Functor.map_comp, ← Functor.map_comp]; congr 1; apply Quiver.Hom.unop_inj
          exact ((baseChangeCompIsoOfEq heq).inv.naturality φ.unop).symm
    { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩, hom_inv_id := Sheaf.hom_ext e.hom_inv_id,
      inv_hom_id := Sheaf.hom_ext e.inv_hom_id })
    fun {F₁ F₂} η ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun W ↦
      (η.hom.naturality ((baseChangeCompIsoOfEq heq).inv.app W.unop).op).symm
private def smallEtaleCompPbIso {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (heq : f ≫ g = h) :
    g.smallEtalePullback Ab ⋙ f.smallEtalePullback Ab ≅ h.smallEtalePullback Ab :=
  Adjunction.leftAdjointUniq ((g.smallEtaleAdjunction Ab).comp (f.smallEtaleAdjunction Ab))
    ((h.smallEtaleAdjunction Ab).ofNatIsoRight (smallEtaleCompPushIso heq))
private lemma smallEtaleGm_map_val {X : Scheme.{u}} {U V : X.Etale} (φ : U ⟶ V)
    (s : X.smallEtaleGm.obj.obj (op V)) :
    (Additive.toMul (X.smallEtaleGm.obj.map φ.op s)).val =
      φ.left.appTop.hom (Additive.toMul s).val := rfl
private lemma smallEtaleGmPushHom_val {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Etaleᵒᵖ)
    (s : Y.smallEtaleGm.obj.obj W) :
    (Additive.toMul ((smallEtaleGmPushHom f).hom.app W s)).val =
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app W.unop)).hom ≫
        pullback.fst ((Scheme.Etale.forget Y).obj W.unop).hom f).appTop.hom
          (Additive.toMul s).val := rfl
private lemma smallEtaleCompPb_γ_compat {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (heq : f ≫ g = h) :
    (f.smallEtalePullback Ab).map (smallEtalePullHom g (smallEtaleGmPushHom g)) ≫
        smallEtalePullHom f (smallEtaleGmPushHom f) =
      (smallEtaleCompPbIso heq).hom.app Z.smallEtaleGm ≫
        smallEtalePullHom h (smallEtaleGmPushHom h) := by
  let γg := ((g.smallEtaleAdjunction Ab).homEquiv _ _).symm (smallEtaleGmPushHom g)
  let γf := ((f.smallEtaleAdjunction Ab).homEquiv _ _).symm (smallEtaleGmPushHom f)
  let γh := ((h.smallEtaleAdjunction Ab).homEquiv _ _).symm (smallEtaleGmPushHom h)
  change (f.smallEtalePullback Ab).map γg ≫ γf =
    (smallEtaleCompPbIso heq).hom.app Z.smallEtaleGm ≫ γh
  apply ((g.smallEtaleAdjunction Ab).comp (f.smallEtaleAdjunction Ab)).homEquiv _ _ |>.injective
  have h1 : (((g.smallEtaleAdjunction Ab).comp (f.smallEtaleAdjunction Ab)).homEquiv _ _)
      ((f.smallEtalePullback Ab).map γg ≫ γf) =
      smallEtaleGmPushHom g ≫ (g.smallEtalePushforward Ab).map (smallEtaleGmPushHom f) := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
      Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have h2 : (((g.smallEtaleAdjunction Ab).comp (f.smallEtaleAdjunction Ab)).homEquiv _ _)
      ((smallEtaleCompPbIso heq).hom.app Z.smallEtaleGm ≫ γh) =
      smallEtaleGmPushHom h ≫ (smallEtaleCompPushIso heq).hom.app X.smallEtaleGm := by
    dsimp only [smallEtaleCompPbIso]
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      Adjunction.unit_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
      Adjunction.homEquiv_ofNatIsoRight_apply, Equiv.apply_symm_apply]
  rw [h1, h2]; apply Sheaf.hom_ext; apply NatTrans.ext; funext W
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  have hL : ((g.smallEtalePushforward Ab).map (smallEtaleGmPushHom f)).hom.app W =
      (smallEtaleGmPushHom f).hom.app (op (g.smallEtaleBaseChange.obj W.unop)) := rfl
  have hR : ((smallEtaleCompPushIso heq).hom.app X.smallEtaleGm).hom.app W =
      X.smallEtaleGm.obj.map ((baseChangeCompIsoOfEq heq).inv.app W.unop).op := rfl
  rw [hL, hR]; apply Additive.toMul.injective; apply Units.ext
  let p_g := (Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app W.unop)).hom ≫
    pullback.fst ((Scheme.Etale.forget Z).obj W.unop).hom g
  let p_f := (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app
    (g.smallEtaleBaseChange.obj W.unop))).hom ≫
    pullback.fst ((Scheme.Etale.forget Y).obj (g.smallEtaleBaseChange.obj W.unop)).hom f
  let p_h := (Comma.leftIso (h.smallEtaleBaseChangeCompForgetIso.app W.unop)).hom ≫
    pullback.fst ((Scheme.Etale.forget Z).obj W.unop).hom h
  let p_inv := ((baseChangeCompIsoOfEq heq).inv.app W.unop).left
  have hpr : p_inv ≫ p_h = p_f ≫ p_g :=
    (baseChangeCompIsoOfEq_proj heq W.unop).trans (Category.assoc _ _ _).symm
  have happ : p_g.appTop ≫ p_f.appTop = p_h.appTop ≫ p_inv.appTop :=
    (Scheme.Hom.comp_appTop p_f p_g).symm.trans <|
      (congrArg Scheme.Hom.appTop hpr.symm).trans (Scheme.Hom.comp_appTop p_inv p_h)
  have hval : p_f.appTop.hom (p_g.appTop.hom (Additive.toMul s).val) =
      p_inv.appTop.hom (p_h.appTop.hom (Additive.toMul s).val) :=
    (ConcreteCategory.comp_apply p_g.appTop p_f.appTop _).symm.trans <|
      (ConcreteCategory.congr_hom happ (Additive.toMul s).val).trans
        (ConcreteCategory.comp_apply p_h.appTop p_inv.appTop _)
  exact (smallEtaleGmPushHom_val f _ _).trans <|
    (congrArg p_f.appTop.hom (smallEtaleGmPushHom_val g W s)).trans <|
    hval.trans <|
    (congrArg p_inv.appTop.hom (smallEtaleGmPushHom_val h W s).symm).trans
      (smallEtaleGm_map_val _ _).symm
private lemma smallEtaleCompPb_src_compat {C : Scheme.{u}} {V V' : C.Opens} (hV'V : V' ≤ V) :
    let U := C.opensToEtale.obj V; let U' := C.opensToEtale.obj V'
    have _ : (V.ι.smallEtaleBaseChange.sheafPushforwardContinuous Ab
        C.smallEtaleTopology (V : Scheme).smallEtaleTopology).IsRightAdjoint :=
      V.ι.instIsRightAdjointSmallEtalePushforward Ab
    have _ : (V'.ι.smallEtaleBaseChange.sheafPushforwardContinuous Ab
        C.smallEtaleTopology (V' : Scheme).smallEtaleTopology).IsRightAdjoint :=
      V'.ι.instIsRightAdjointSmallEtalePushforward Ab
    let hT_V := Scheme.Etale.mkIdTerminal (V : Scheme)
    let hT_V' := Scheme.Etale.mkIdTerminal (V' : Scheme)
    hT_V'.freeYonedaSheafIsoConstant.inv ≫
        (freeYonedaSheafFunctor (V' : Scheme).smallEtaleTopology).map
          (smallEtaleSliceDiag U' ≫
            V'.ι.smallEtaleBaseChange.map (C.opensToEtale.map (homOfLE hV'V))) ≫
        (V'.ι.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
          C.smallEtaleTopology (V' : Scheme).smallEtaleTopology).app U =
      smallEtaleConstComp (C.homOfLE hV'V) ≫ ((C.homOfLE hV'V).smallEtalePullback Ab).map
          (hT_V.freeYonedaSheafIsoConstant.inv ≫
            (freeYonedaSheafFunctor (V : Scheme).smallEtaleTopology).map (smallEtaleSliceDiag U) ≫
            (V.ι.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
              C.smallEtaleTopology (V : Scheme).smallEtaleTopology).app U) ≫
        (smallEtaleCompPbIso (C.homOfLE_ι hV'V)).hom.app
          ((freeYonedaSheafFunctor C.smallEtaleTopology).obj U) := by
  intro U U' _ _ hT_V hT_V'
  let i' : U' ⟶ U := C.opensToEtale.map (homOfLE hV'V)
  let f : (V : Scheme) ⟶ C := V.ι; let f' : (V' : Scheme) ⟶ C := V'.ι
  let j : (V' : Scheme) ⟶ (V : Scheme) := C.homOfLE hV'V; have hjf : j ≫ f = f' := C.homOfLE_ι hV'V
  let ψV : Scheme.Etale.mk (𝟙 (V : Scheme)) ⟶ f.smallEtaleBaseChange.obj U := smallEtaleSliceDiag U
  let ψV' : Scheme.Etale.mk (𝟙 (V' : Scheme)) ⟶ f'.smallEtaleBaseChange.obj U' :=
    smallEtaleSliceDiag U'
  let eCompPush := smallEtaleCompPushIso hjf; let eCompPb := smallEtaleCompPbIso hjf
  let ZU := (freeYonedaSheafFunctor C.smallEtaleTopology).obj U
  let sV : (constantSheaf (V : Scheme).smallEtaleTopology Ab).obj (.of (ULift ℤ)) ⟶
      (f.smallEtalePullback Ab).obj ZU :=
    hT_V.freeYonedaSheafIsoConstant.inv ≫
      (freeYonedaSheafFunctor (V : Scheme).smallEtaleTopology).map ψV ≫
      (f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
        C.smallEtaleTopology (V : Scheme).smallEtaleTopology).app U
  let sV' : (constantSheaf (V' : Scheme).smallEtaleTopology Ab).obj (.of (ULift ℤ)) ⟶
      (f'.smallEtalePullback Ab).obj ZU :=
    hT_V'.freeYonedaSheafIsoConstant.inv ≫
      (freeYonedaSheafFunctor (V' : Scheme).smallEtaleTopology).map
        (ψV' ≫ f'.smallEtaleBaseChange.map i') ≫
      (f'.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
        C.smallEtaleTopology (V' : Scheme).smallEtaleTopology).app U
  have _ : j.smallEtaleBaseChange.Final := CategoryTheory.final_of_representablyFlat _
  have _ : (j.smallEtaleBaseChange.sheafPushforwardContinuous Ab (V : Scheme).smallEtaleTopology
      (V' : Scheme).smallEtaleTopology).IsRightAdjoint :=
    j.instIsRightAdjointSmallEtalePushforward Ab
  have _ : PreservesFiniteLimits (j.smallEtaleBaseChange.sheafPullback Ab
      (V : Scheme).smallEtaleTopology (V' : Scheme).smallEtaleTopology) :=
    inferInstanceAs (PreservesFiniteLimits (j.smallEtalePullback Ab))
  apply (Abelian.Ext.addEquiv₀ (X := (constantSheaf (V' : Scheme).smallEtaleTopology Ab).obj
    (.of (ULift ℤ)))).symm.injective
  apply (Sheaf.H.equiv₀ ((f'.smallEtalePullback Ab).obj ZU) hT_V').injective
  let u0 : ((f'.smallEtalePullback Ab).obj ZU).obj.obj (op (f'.smallEtaleBaseChange.obj U)) :=
    ((f'.smallEtaleAdjunction Ab).unit.app ZU).hom.app (op U)
      (freeYonedaSheafSectionsEquiv C.smallEtaleTopology U ZU (𝟙 ZU))
  let u0V : ((f.smallEtalePullback Ab).obj ZU).obj.obj (op (f.smallEtaleBaseChange.obj U)) :=
    ((f.smallEtaleAdjunction Ab).unit.app ZU).hom.app (op U)
      (freeYonedaSheafSectionsEquiv C.smallEtaleTopology U ZU (𝟙 ZU))
  have h0L : Sheaf.H.equiv₀ ((f'.smallEtalePullback Ab).obj ZU) hT_V' (Abelian.Ext.mk₀ sV') =
      ((f'.smallEtalePullback Ab).obj ZU).obj.map (ψV' ≫ f'.smallEtaleBaseChange.map i').op u0 := by
    rw [Sheaf.H.equiv₀, AddEquiv.trans_apply, AddEquiv.trans_apply,
      ← Abelian.Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]
    have hinv := IsTerminal.freeYonedaSheafSectionsEquiv_inv_comp hT_V'
      ((f'.smallEtalePullback Ab).obj ZU)
      ((freeYonedaSheafFunctor (V' : Scheme).smallEtaleTopology).map
        (ψV' ≫ f'.smallEtaleBaseChange.map i') ≫
        (f'.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
          C.smallEtaleTopology (V' : Scheme).smallEtaleTopology).app U)
    have hpull_eq : freeYonedaSheafSectionsEquiv (V' : Scheme).smallEtaleTopology
        (f'.smallEtaleBaseChange.obj U) ((f'.smallEtalePullback Ab).obj ZU)
        ((f'.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
          C.smallEtaleTopology (V' : Scheme).smallEtaleTopology).app U) = u0 := by
      dsimp only [u0]; rw [f'.smallEtaleAdjunction_def Ab]
      exact Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
        C.smallEtaleTopology (V' : Scheme).smallEtaleTopology f'.smallEtaleBaseChange U
    exact hinv.trans <| (freeYonedaSheafSectionsEquiv_naturality_left _ _ _ _).trans <|
      congrArg (((f'.smallEtalePullback Ab).obj ZU).obj.map _) hpull_eq
  let eT := baseChangeTermIso j
  have huT : IsTerminal (j.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 (V : Scheme)))) :=
    hT_V'.ofIso eT
  have h0R : Sheaf.H.equiv₀ ((f'.smallEtalePullback Ab).obj ZU) hT_V'
      (Abelian.Ext.mk₀ (smallEtaleConstComp j ≫ (j.smallEtalePullback Ab).map sV ≫
        eCompPb.hom.app ZU)) =
      (eCompPb.hom.app ZU).hom.app (op (Scheme.Etale.mk (𝟙 (V' : Scheme))))
        (((j.smallEtalePullback Ab).obj ((f.smallEtalePullback Ab).obj ZU)).obj.map eT.hom.op
          (((j.smallEtaleAdjunction Ab).unit.app ((f.smallEtalePullback Ab).obj ZU)).hom.app
            (op (Scheme.Etale.mk (𝟙 (V : Scheme))))
            (((f.smallEtalePullback Ab).obj ZU).obj.map ψV.op u0V))) := by
    have hm := Sheaf.H.equiv₀_pullback_sheafPullback
      (J := (V : Scheme).smallEtaleTopology) (K := (V' : Scheme).smallEtaleTopology)
      j.smallEtaleBaseChange hT_V huT ((f.smallEtalePullback Ab).obj ZU) (Abelian.Ext.mk₀ sV)
    rw [← j.smallEtaleAdjunction_def Ab] at hm
    have hnat := Sheaf.H.equiv₀_naturality hT_V' (eCompPb.hom.app ZU)
      (Sheaf.H.pullback (j.smallEtalePullback Ab) (smallEtaleConstComp j)
        ((f.smallEtalePullback Ab).obj ZU) 0 (Abelian.Ext.mk₀ sV))
    have hcomp_eq : Abelian.Ext.mk₀ (smallEtaleConstComp j ≫
          (j.smallEtalePullback Ab).map sV ≫ eCompPb.hom.app ZU) =
        Sheaf.H.map (eCompPb.hom.app ZU) 0
          (Sheaf.H.pullback (j.smallEtalePullback Ab) (smallEtaleConstComp j)
            ((f.smallEtalePullback Ab).obj ZU) 0 (Abelian.Ext.mk₀ sV)) := by
      rw [Sheaf.H.map_apply, Sheaf.H.pullback_apply, Abelian.Ext.mapExactFunctor_mk₀,
        Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀, Category.assoc]
    have htr (y : ((j.smallEtalePullback Ab).obj ((f.smallEtalePullback Ab).obj ZU)).H 0) :
        Sheaf.H.equiv₀ ((j.smallEtalePullback Ab).obj ((f.smallEtalePullback Ab).obj ZU)) hT_V' y =
          ((j.smallEtalePullback Ab).obj ((f.smallEtalePullback Ab).obj ZU)).obj.map eT.hom.op
            (Sheaf.H.equiv₀ _ huT y) :=
      ConcreteCategory.congr_hom
        ((toSheafify (V' : Scheme).smallEtaleTopology _ ≫ (Abelian.Ext.addEquiv₀ y).hom).naturality
          eT.hom.op) (ULift.up 1)
    have h0V : Sheaf.H.equiv₀ ((f.smallEtalePullback Ab).obj ZU) hT_V (Abelian.Ext.mk₀ sV) =
        ((f.smallEtalePullback Ab).obj ZU).obj.map ψV.op u0V := by
      rw [Sheaf.H.equiv₀, AddEquiv.trans_apply, AddEquiv.trans_apply,
        ← Abelian.Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]
      have hinvV := IsTerminal.freeYonedaSheafSectionsEquiv_inv_comp hT_V
        ((f.smallEtalePullback Ab).obj ZU)
        ((freeYonedaSheafFunctor (V : Scheme).smallEtaleTopology).map ψV ≫
          (f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
            C.smallEtaleTopology (V : Scheme).smallEtaleTopology).app U)
      have hpull_eqV : freeYonedaSheafSectionsEquiv (V : Scheme).smallEtaleTopology
          (f.smallEtaleBaseChange.obj U) ((f.smallEtalePullback Ab).obj ZU)
          ((f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback
            C.smallEtaleTopology (V : Scheme).smallEtaleTopology).app U) = u0V := by
        dsimp only [u0V]; rw [f.smallEtaleAdjunction_def Ab]
        exact Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
          C.smallEtaleTopology (V : Scheme).smallEtaleTopology f.smallEtaleBaseChange U
      exact hinvV.trans <| (freeYonedaSheafSectionsEquiv_naturality_left _ _ _ _).trans <|
        congrArg (((f.smallEtalePullback Ab).obj ZU).obj.map _) hpull_eqV
    exact (congrArg (Sheaf.H.equiv₀ _ hT_V') hcomp_eq).trans <|
      hnat.symm.trans <| congrArg ((eCompPb.hom.app ZU).hom.app _) <|
        (htr _).trans <| congrArg _ <| hm.trans <| congrArg _ h0V
  refine h0L.trans (Eq.trans ?_ h0R.symm)
  have hu := congrArg (fun η ↦ η.hom.app (op U)
      (freeYonedaSheafSectionsEquiv C.smallEtaleTopology U ZU (𝟙 ZU)))
    (Adjunction.unit_leftAdjointUniq_hom_app
      ((f.smallEtaleAdjunction Ab).comp (j.smallEtaleAdjunction Ab))
      ((f'.smallEtaleAdjunction Ab).ofNatIsoRight eCompPush) ZU)
  have hmor_eq : (eT.hom ≫ j.smallEtaleBaseChange.map ψV) ≫
      (baseChangeCompIsoOfEq hjf).inv.app U = ψV' ≫ f'.smallEtaleBaseChange.map i' := by
    apply (Scheme.Etale.forgetFullyFaithful (V' : Scheme)).map_injective; ext1
    have _ : Mono ((Scheme.Etale.forget C).obj U).hom := inferInstanceAs (Mono V.ι)
    have _ : Mono ((f'.smallEtaleBaseChange.obj U).hom) := by
      have hw := Over.w (f'.smallEtaleBaseChangeCompForgetIso.hom.app U)
      have _ : Mono ((Scheme.Etale.forget C ⋙ Over.pullback f').obj U).hom :=
        inferInstanceAs (Mono (pullback.snd ((Scheme.Etale.forget C).obj U).hom f'))
      change Mono ((f'.smallEtaleBaseChange ⋙ Scheme.Etale.forget (V' : Scheme)).obj U).hom
      rw [← hw]; exact mono_comp _ _
    exact (cancel_mono ((f'.smallEtaleBaseChange.obj U).hom)).mp <|
      (Over.w ((Scheme.Etale.forget (V' : Scheme)).map
        ((eT.hom ≫ j.smallEtaleBaseChange.map ψV) ≫ (baseChangeCompIsoOfEq hjf).inv.app U))).trans
        (Over.w ((Scheme.Etale.forget (V' : Scheme)).map
          (ψV' ≫ f'.smallEtaleBaseChange.map i'))).symm
  rw [← hmor_eq, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  have hu' : ((f'.smallEtalePullback Ab).obj ZU).obj.map
      ((baseChangeCompIsoOfEq hjf).inv.app U).op u0 =
      (eCompPb.hom.app ZU).hom.app
        (op (j.smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj U)))
        (((j.smallEtaleAdjunction Ab).unit.app ((f.smallEtalePullback Ab).obj ZU)).hom.app
          (op (f.smallEtaleBaseChange.obj U)) u0V) := by
    have hu0 : ((f'.smallEtaleAdjunction Ab).unit.app ZU ≫
        eCompPush.hom.app ((f'.smallEtalePullback Ab).obj ZU)).hom.app (op U)
          (freeYonedaSheafSectionsEquiv C.smallEtaleTopology U ZU (𝟙 ZU)) =
        (((f.smallEtaleAdjunction Ab).unit.app ZU ≫
          (f.smallEtalePushforward Ab).map ((j.smallEtaleAdjunction Ab).unit.app
            ((f.smallEtalePullback Ab).obj ZU))) ≫
          (j.smallEtalePushforward Ab ⋙ f.smallEtalePushforward Ab).map
            (eCompPb.hom.app ZU)).hom.app (op U)
          (freeYonedaSheafSectionsEquiv C.smallEtaleTopology U ZU (𝟙 ZU)) := hu.symm
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at hu0
    exact hu0
  rw [hu']
  refine (NatTrans.naturality_apply (eCompPb.hom.app ZU).hom
    (eT.hom ≫ j.smallEtaleBaseChange.map ψV).op _).symm.trans (congrArg _ ?_)
  let Fjf := ((j.smallEtalePullback Ab).obj ((f.smallEtalePullback Ab).obj ZU)).obj
  let uJ := (j.smallEtaleAdjunction Ab).unit.app ((f.smallEtalePullback Ab).obj ZU)
  refine (ConcreteCategory.congr_hom
    ((congrArg Fjf.map op_comp).trans
      (Fjf.map_comp (j.smallEtaleBaseChange.map ψV).op eT.hom.op)) _).trans <|
    (ConcreteCategory.comp_apply _ _ _).trans <| congrArg (Fjf.map eT.hom.op) <|
      (NatTrans.naturality_apply uJ.hom ψV.op u0V).symm

private lemma smallEtaleGm_opens_map_bijective_of_pic {C : Scheme.{u}} {V V' : C.Opens}
    (hV'V : V' ≤ V) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (hpic : Function.Bijective
      (CommRing.Pic.mapRingHom (C.presheaf.map (homOfLE hV'V).op).hom)) :
    Function.Bijective
      ((C.smallEtaleGm.cohomologyPresheaf 1).map (C.opensToEtale.map (homOfLE hV'V)).op) := by
  let U := C.opensToEtale.obj V; let U' := C.opensToEtale.obj V'
  let i' : U' ⟶ U := C.opensToEtale.map (homOfLE hV'V)
  let f : (V : Scheme) ⟶ C := V.ι; let f' : (V' : Scheme) ⟶ C := V'.ι
  let j : (V' : Scheme) ⟶ (V : Scheme) := C.homOfLE hV'V; have hjf : j ≫ f = f' := C.homOfLE_ι hV'V
  have hpull_bij : Function.Bijective (smallEtaleGmCohomologyPullback j 1) := by
    have hpic_j : Function.Bijective (LineBundleClass.pullback j) := by
      have hsq : LineBundleClass.pullback j ∘ (LineBundleClass.pullback hV.isoSpec.hom ∘
            specPicMulEquiv Γ(C, V)) = (LineBundleClass.pullback hV'.isoSpec.hom ∘
            specPicMulEquiv Γ(C, V')) ∘
            CommRing.Pic.mapRingHom (C.presheaf.map (homOfLE hV'V).op).hom := funext fun c ↦ by
        simp only [Function.comp_apply, ← pullback_specPicMulEquiv, LineBundleClass.pullback_comp]
        rw [hV.isoSpec_hom, hV'.isoSpec_hom, show j = C.homOfLE hV'V from rfl,
          ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map V' V hV'V]
      have hpb {X Y : Scheme.{u}} (e : X ≅ Y) :
          Function.Bijective (LineBundleClass.pullback e.hom) :=
        Function.bijective_iff_has_inverse.mpr ⟨LineBundleClass.pullback e.inv,
          fun a ↦ by rw [LineBundleClass.pullback_comp, e.inv_hom_id, LineBundleClass.pullback_id],
          fun a ↦ by rw [LineBundleClass.pullback_comp, e.hom_inv_id, LineBundleClass.pullback_id]⟩
      exact (Function.Bijective.of_comp_iff _
        ((hpb hV.isoSpec).comp (specPicMulEquiv Γ(C, V)).bijective)).mp
        (hsq ▸ ((hpb hV'.isoSpec).comp (specPicMulEquiv Γ(C, V')).bijective).comp hpic)
    have hcomm : (etaleH1GmEquivPic (V' : Scheme)) ∘ smallEtaleGmCohomologyPullback j 1 =
        (fun a ↦ Additive.ofMul (LineBundleClass.pullback j a.toMul)) ∘
          (etaleH1GmEquivPic (V : Scheme)) := funext (etaleH1GmEquivPic_pullback j)
    refine (Function.Bijective.of_comp_iff' (etaleH1GmEquivPic (V' : Scheme)).bijective _).mp ?_
    rw [hcomm]; exact (Additive.ofMul.bijective.comp (hpic_j.comp Additive.toMul.bijective)).comp
      (etaleH1GmEquivPic (V : Scheme)).bijective
  let JC := C.smallEtaleTopology; let JV := (V : Scheme).smallEtaleTopology
  let JV' := (V' : Scheme).smallEtaleTopology
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous Ab JC JV).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward Ab
  have _ : (f'.smallEtaleBaseChange.sheafPushforwardContinuous Ab JC JV').IsRightAdjoint :=
    f'.instIsRightAdjointSmallEtalePushforward Ab
  have _ : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback Ab JC JV) :=
    inferInstanceAs (PreservesFiniteLimits (f.smallEtalePullback Ab))
  have _ : PreservesFiniteLimits (f'.smallEtaleBaseChange.sheafPullback Ab JC JV') :=
    inferInstanceAs (PreservesFiniteLimits (f'.smallEtalePullback Ab))
  let pb := f.smallEtaleBaseChange.sheafPullback Ab JC JV
  let pb' := f'.smallEtaleBaseChange.sheafPullback Ab JC JV'
  let c_f := f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback JC JV
  let c_f' := f'.smallEtaleBaseChange.freeYonedaSheafToSheafPullback JC JV'
  let ψV : Scheme.Etale.mk (𝟙 (V : Scheme)) ⟶ f.smallEtaleBaseChange.obj U := smallEtaleSliceDiag U
  let ψV' : Scheme.Etale.mk (𝟙 (V' : Scheme)) ⟶ f'.smallEtaleBaseChange.obj U' :=
    smallEtaleSliceDiag U'
  let pbF := Sheaf.H'.pullback pb c_f C.smallEtaleGm 1 ψV
  let pbF' := Sheaf.H'.pullback pb' c_f' C.smallEtaleGm 1 ψV'
  have _ : IsIso pbF := smallEtaleH'_pullback_diag_isIso U C.smallEtaleGm 1
  have _ : IsIso pbF' := smallEtaleH'_pullback_diag_isIso U' C.smallEtaleGm 1
  let hT_V := Scheme.Etale.mkIdTerminal (V : Scheme)
  let hT_V' := Scheme.Etale.mkIdTerminal (V' : Scheme)
  let γf := smallEtalePullHom f (smallEtaleGmPushHom f)
  let γf' := smallEtalePullHom f' (smallEtaleGmPushHom f')
  let γj := smallEtalePullHom j (smallEtaleGmPushHom j)
  have _ : IsIso γf := isIso_smallEtalePullHom_gm_of_isOpenImmersion U
  have _ : IsIso γf' := isIso_smallEtalePullHom_gm_of_isOpenImmersion U'
  let lhsIso : C.smallEtaleGm.H' 1 U ≃+ (V : Scheme).smallEtaleGm.H 1 :=
    ((asIso pbF ≪≫ ((f.smallEtalePullback Ab).obj C.smallEtaleGm).cohomologyPresheafObjIsoH 1 hT_V)
      ≪≫ (Sheaf.functorH JV 1).mapIso (asIso γf)).addCommGroupIsoToAddEquiv
  let rhsIso : C.smallEtaleGm.H' 1 U' ≃+ (V' : Scheme).smallEtaleGm.H 1 :=
    ((asIso pbF' ≪≫
      ((f'.smallEtalePullback Ab).obj C.smallEtaleGm).cohomologyPresheafObjIsoH 1 hT_V')
      ≪≫ (Sheaf.functorH JV' 1).mapIso (asIso γf')).addCommGroupIsoToAddEquiv
  have hsq_H1 : ∀ x : C.smallEtaleGm.H' 1 U,
      rhsIso (((C.smallEtaleGm.cohomologyPresheaf 1).map i'.op) x) =
        smallEtaleGmCohomologyPullback j 1 (lhsIso x) := fun x ↦ by
    let xE : Abelian.Ext ((freeYonedaSheafFunctor JC).obj U) C.smallEtaleGm 1 := x
    let tV : (freeYonedaSheafFunctor JV).obj (Scheme.Etale.mk (𝟙 (V : Scheme))) ⟶
        (f.smallEtalePullback Ab).obj ((freeYonedaSheafFunctor JC).obj U) :=
      (freeYonedaSheafFunctor JV).map ψV ≫ c_f.app U
    let tV' : (freeYonedaSheafFunctor JV').obj (Scheme.Etale.mk (𝟙 (V' : Scheme))) ⟶
        (f'.smallEtalePullback Ab).obj ((freeYonedaSheafFunctor JC).obj U) :=
      (freeYonedaSheafFunctor JV').map (ψV' ≫ f'.smallEtaleBaseChange.map i') ≫ c_f'.app U
    let sV : (constantSheaf JV Ab).obj (.of (ULift ℤ)) ⟶
        (f.smallEtalePullback Ab).obj ((freeYonedaSheafFunctor JC).obj U) :=
      hT_V.freeYonedaSheafIsoConstant.inv ≫ tV
    let sV' : (constantSheaf JV' Ab).obj (.of (ULift ℤ)) ⟶
        (f'.smallEtalePullback Ab).obj ((freeYonedaSheafFunctor JC).obj U) :=
      hT_V'.freeYonedaSheafIsoConstant.inv ≫ tV'
    have hmap_pb := (ConcreteCategory.comp_apply _ _ x).symm.trans <|
      ConcreteCategory.congr_hom (Sheaf.H'.map_comp_pullback pb' c_f' C.smallEtaleGm 1 i' ψV') x
    have hL : rhsIso (((C.smallEtaleGm.cohomologyPresheaf 1).map i'.op) x) =
        ((Abelian.Ext.mk₀ sV').comp (xE.mapExactFunctor (f'.smallEtalePullback Ab))
          (zero_add 1)).comp (Abelian.Ext.mk₀ γf') (add_zero 1) :=
      (congrArg (Sheaf.H.map γf' 1)
        (Sheaf.cohomologyPresheafObjIsoH_hom_apply (pb'.obj C.smallEtaleGm) 1 hT_V' _)).trans <|
      (congrArg (fun z ↦ Sheaf.H.map γf' 1 ((Abelian.Ext.mk₀ _).comp z (zero_add 1)))
        (hmap_pb.trans (Sheaf.H'.pullback_apply pb' c_f' C.smallEtaleGm 1 _ x))).trans <|
      (Sheaf.H.map_apply γf' _).trans <|
        congrArg (fun w : Abelian.Ext _ _ 1 ↦ w.comp (Abelian.Ext.mk₀ γf') (add_zero 1)) <|
        (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ hT_V'.freeYonedaSheafIsoConstant.inv)
          (Abelian.Ext.mk₀ tV') (xE.mapExactFunctor (f'.smallEtalePullback Ab))
          (zero_add 0) (zero_add 1) (zero_add 1)).symm.trans <|
          congrArg (fun z : Abelian.Ext _ _ 0 ↦
            z.comp (xE.mapExactFunctor (f'.smallEtalePullback Ab)) (zero_add 1))
            (Abelian.Ext.mk₀_comp_mk₀ hT_V'.freeYonedaSheafIsoConstant.inv tV')
    have hlhs : lhsIso x = Sheaf.H.map γf 1
        ((Abelian.Ext.mk₀ sV).comp (xE.mapExactFunctor (f.smallEtalePullback Ab))
          (zero_add 1)) :=
      (congrArg (Sheaf.H.map γf 1)
        (Sheaf.cohomologyPresheafObjIsoH_hom_apply (pb.obj C.smallEtaleGm) 1 hT_V _)).trans <|
      (congrArg (fun z ↦ Sheaf.H.map γf 1 ((Abelian.Ext.mk₀ _).comp z (zero_add 1)))
        (Sheaf.H'.pullback_apply pb c_f C.smallEtaleGm 1 ψV x)).trans <|
      congrArg (Sheaf.H.map γf 1) <|
        (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ hT_V.freeYonedaSheafIsoConstant.inv)
          (Abelian.Ext.mk₀ tV) (xE.mapExactFunctor (f.smallEtalePullback Ab))
          (zero_add 0) (zero_add 1) (zero_add 1)).symm.trans <|
          congrArg (fun z : Abelian.Ext _ _ 0 ↦
            z.comp (xE.mapExactFunctor (f.smallEtalePullback Ab)) (zero_add 1))
            (Abelian.Ext.mk₀_comp_mk₀ hT_V.freeYonedaSheafIsoConstant.inv tV)
    have hR : smallEtaleGmCohomologyPullback j 1 (lhsIso x) =
        ((Abelian.Ext.mk₀ (smallEtaleConstComp j ≫ (j.smallEtalePullback Ab).map sV ≫
          (smallEtaleCompPbIso hjf).hom.app ((freeYonedaSheafFunctor JC).obj U)))
            |>.comp (xE.mapExactFunctor (f'.smallEtalePullback Ab)) (zero_add 1)).comp
              (Abelian.Ext.mk₀ γf') (add_zero 1) := by
      change Sheaf.H.map γj 1
        (Sheaf.H.pullback (j.smallEtalePullback Ab) (smallEtaleConstComp j) _ 1 (lhsIso x)) = _
      rw [hlhs, Sheaf.H.pullback_naturality, ← Sheaf.H.map_comp_apply,
        smallEtaleCompPb_γ_compat hjf, Sheaf.H.map_comp_apply, Sheaf.H.map_apply,
        Sheaf.H.map_apply, Sheaf.H.pullback_apply, Abelian.Ext.mapExactFunctor_comp,
        Abelian.Ext.mapExactFunctor_mk₀,
        ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        Abelian.Ext.mk₀_comp_mk₀,
        Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (add_zero 1),
        ← Abelian.Ext.comp_mapExactFunctor,
        Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp xE (smallEtaleCompPbIso hjf).hom,
        ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        Abelian.Ext.mk₀_comp_mk₀, Category.assoc]
    exact hL.trans <| (congrArg (fun φ ↦ ((Abelian.Ext.mk₀ φ).comp
      (xE.mapExactFunctor (f'.smallEtalePullback Ab)) (zero_add 1)).comp
      (Abelian.Ext.mk₀ γf') (add_zero 1)) (smallEtaleCompPb_src_compat hV'V)).trans hR.symm
  have heq_f : (rhsIso : _ → _) ∘ ((C.smallEtaleGm.cohomologyPresheaf 1).map i'.op) =
      (smallEtaleGmCohomologyPullback j 1) ∘ lhsIso := funext hsq_H1
  exact (Function.Bijective.of_comp_iff' rhsIso.bijective _).mp
    (heq_f ▸ hpull_bij.comp lhsIso.bijective)
private lemma smallEtaleGm_H'_subsingleton_of_ge_two {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] {V : C.Opens} (hV : IsAffineOpen V)
    [Nonempty V] {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (C.smallEtaleGm.H' q (C.opensToEtale.obj V)) := by
  let W := C.opensToEtale.obj V
  have _ : IsAffine W.left := hV
  have _ : IsIntegral W.left := inferInstanceAs (IsIntegral (V : Scheme))
  let _ : W.left.Over (Spec (.of Ω)) := ⟨W.hom ≫ (C ↘ Spec (.of Ω))⟩
  have _ : SmoothOfRelativeDimension 1 (W.left ↘ Spec (.of Ω)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (V.ι ≫ (C ↘ Spec (.of Ω))))
  exact ((smallEtaleH'OpensAddEquivSliceH C V C.smallEtaleGm q).trans
    ((Sheaf.functorH W.left.smallEtaleTopology q).mapIso
      (smallEtaleSliceRestrictGmIso C W)).addCommGroupIsoToAddEquiv).toEquiv.subsingleton_congr.mpr
        (curve_smallEtaleH_Gm_subsingleton_of_ge_two Ω hq)
private lemma isIso_relativeFreeYoneda_excision (C : Scheme.{u}) {V U : C.Opens}
    (hcov : V ⊔ U = ⊤) :
    let V' := V ⊓ U; let i' := C.opensToEtale.map (homOfLE (inf_le_left : V' ≤ V))
    let i := C.opensToEtale.map (homOfLE (le_top : U ≤ ⊤))
    let a := C.opensToEtale.map (homOfLE (inf_le_right : V' ≤ U))
    let b := C.opensToEtale.map (homOfLE (le_top : V ≤ ⊤))
    IsIso (TauCeti.CategoryTheory.relativeFreeYonedaSheafMap C.smallEtaleTopology i' i a b
      (by dsimp only [i', i, a, b]; rw [← Functor.map_comp, ← Functor.map_comp]; rfl)) := by
  intro V' i' i a b; rw [isIso_relativeFreeYonedaSheafMap_iff]; intro F s hs
  let Fz : TopCat.Sheaf Ab C.toTopCat := (C.smallEtaleToOpensPushforward Ab).obj F
  let cov : Fin 2 → C.Opens := ![V, U]
  have hsup : (⊤ : C.Opens) ≤ iSup cov := by
    rw [← hcov, sup_le_iff]; exact ⟨le_iSup cov 0, le_iSup cov 1⟩
  let sf : ∀ k : Fin 2, Fz.obj.obj (op (cov k)) := fun | ⟨0, _⟩ => s | ⟨1, _⟩ => 0
  have hcompat : TopCat.Presheaf.IsCompatible Fz.obj cov sf := fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂
    · rfl
    · exact (show F.obj.map i'.op s = 0 from hs).trans (F.obj.map a.op).hom.map_zero.symm
    · have hfac : C.opensToEtale.map (homOfLE (inf_le_right : U ⊓ V ≤ V)) =
          C.opensToEtale.map (eqToHom (inf_comm U V)) ≫ i' := by rw [← Functor.map_comp]; rfl
      change F.obj.map _ (0 : F.obj.obj (op (C.opensToEtale.obj U))) =
        F.obj.map (C.opensToEtale.map (homOfLE (inf_le_right : U ⊓ V ≤ V))).op s
      rw [hfac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
        show F.obj.map i'.op s = 0 from hs]
      exact (F.obj.map _).hom.map_zero.trans (F.obj.map _).hom.map_zero.symm
    · rfl
  obtain ⟨t, ht, huniq⟩ := Fz.existsUnique_gluing' (U := cov) (⊤ : C.Opens)
    (fun _ ↦ homOfLE le_top) hsup sf hcompat
  refine ⟨t, ⟨ht 1, ht 0⟩, fun t' ⟨ht'1, ht'0⟩ ↦ huniq t' fun k ↦ by fin_cases k <;> assumption⟩
private lemma curve_point_purity_gm {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (x : C) (hx : IsClosed ({x} : Set C)) :
    let U : C.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
    let i := C.opensToEtale.map (homOfLE (le_top : U ≤ ⊤))
    Subsingleton (C.smallEtaleGm.relativeH' i 0) ∧
      Nonempty (C.smallEtaleGm.relativeH' i 1 ≃+ ℤ) ∧
      ∀ q ≥ 2, Subsingleton (C.smallEtaleGm.relativeH' i q) := by
  intro U i
  obtain ⟨V, hV, hxV, π, hDed, hπ, hVU, hneV'⟩ := exists_principal_affine_nbhd (Ω := Ω) C x hx
  let V' : C.Opens := V ⊓ U; have hV'_eq : V' = C.basicOpen π := hVU
  have hV' : IsAffineOpen V' := hV'_eq ▸ hV.basicOpen π
  have _ : Nonempty V := ⟨⟨x, hxV⟩⟩; have _ : Nonempty V' := hV'_eq ▸ hneV'
  have hcov : V ⊔ U = ⊤ := eq_top_iff.mpr fun y _ ↦
    (eq_or_ne y x).elim (fun h ↦ Or.inl (h ▸ hxV)) Or.inr
  let i' := C.opensToEtale.map (homOfLE (inf_le_left : V' ≤ V))
  let a := C.opensToEtale.map (homOfLE (inf_le_right : V' ≤ U))
  let b := C.opensToEtale.map (homOfLE (le_top : V ≤ ⊤))
  have _ : Mono i' := mono_opensToEtale_map C inf_le_left
  have hw_sq : i' ≫ b = a ≫ i := by
    dsimp only [i', i, a, b]; rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  have _ : IsIso (relativeFreeYonedaSheafMap C.smallEtaleTopology i' i a b hw_sq) :=
    isIso_relativeFreeYoneda_excision C hcov
  let exc (q : ℕ) : C.smallEtaleGm.relativeH' i q ≃+ C.smallEtaleGm.relativeH' i' q :=
    Sheaf.relativeH'.mapAddEquiv C.smallEtaleGm i i' a b hw_sq q
  let _ : Algebra Γ(C, V) Γ(C, V') :=
    (C.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op).hom.toAlgebra
  have hloc : IsLocalization.Away π Γ(C, V') := by
    have _ : IsLocalization.Away π Γ(C, C.basicOpen π) := hV.isLocalization_basicOpen π
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers π) <|
      AlgEquiv.ofRingEquiv (f := (C.presheaf.mapIso (eqToIso hVU).op).commRingCatIsoToRingEquiv)
        fun r ↦ by
          change (C.presheaf.map (homOfLE (C.basicOpen_le π)).op ≫
            C.presheaf.map (eqToHom hVU).op).hom r =
            (C.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op).hom r
          rw [← Functor.map_comp]; rfl
  obtain ⟨hinj_u, val, hval_surj, hval_ex⟩ := away_units_exact (R := Γ(C, V)) (R' := Γ(C, V')) π hπ
  have hH1_bij : Function.Bijective ((C.smallEtaleGm.cohomologyPresheaf 1).map i'.op) :=
    smallEtaleGm_opens_map_bijective_of_pic inf_le_left hV hV' <| by
      rw [show (C.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op).hom =
        algebraMap Γ(C, V) Γ(C, V') from rfl, CommRing.Pic.mapRingHom_algebraMap]
      exact away_pic_bijective (R := Γ(C, V)) (R' := Γ(C, V')) π hπ
  let eTopV : C.smallEtaleGm.obj.obj (op (C.opensToEtale.obj V)) ≃+ Additive Γ(C, V)ˣ :=
    (Units.mapEquiv V.topIso.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive
  let eTopV' : C.smallEtaleGm.obj.obj (op (C.opensToEtale.obj V')) ≃+ Additive Γ(C, V')ˣ :=
    (Units.mapEquiv V'.topIso.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive
  have htop_comm (s : C.smallEtaleGm.obj.obj (op (C.opensToEtale.obj V))) :
      eTopV' (C.smallEtaleGm.obj.map i'.op s) =
        (Units.map (algebraMap Γ(C, V) Γ(C, V')).toMonoidHom).toAdditive (eTopV s) := by
    apply Additive.toMul.injective; apply Units.ext
    have hring_eq : (C.homOfLE (inf_le_left : V' ≤ V)).appTop ≫ V'.topIso.hom =
        V.topIso.hom ≫ C.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op := by
      rw [C.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
      exact (C.presheaf.map_comp _ _).symm.trans <|
        (congrArg C.presheaf.map (Subsingleton.elim _ _)).trans (C.presheaf.map_comp _ _)
    exact ConcreteCategory.congr_hom hring_eq (Additive.toMul s).val
  have h0 : Subsingleton (C.smallEtaleGm.relativeH' i' 0) :=
    (Sheaf.relativeH'.zeroEquiv C.smallEtaleGm i').toEquiv.subsingleton_congr.mpr <|
      subsingleton_of_forall_eq 0 fun ⟨s, hs⟩ ↦ Subtype.ext <| eTopV.injective <|
        Additive.toMul.injective <| hinj_u <| Additive.ofMul.injective <| by
          have h1 := congrArg eTopV' (show C.smallEtaleGm.obj.map i'.op s = 0 from hs)
          rw [htop_comm, map_zero] at h1; exact h1.trans (by simp)
  have h1 : Nonempty (C.smallEtaleGm.relativeH' i' 1 ≃+ ℤ) := by
    let δ0 := Sheaf.relativeH'.δ C.smallEtaleGm i' (show 1 + 0 = 1 by rfl)
    have hδ0_surj : Function.Surjective δ0 := fun y ↦
      (Sheaf.relativeH'.exact_δ_toH' C.smallEtaleGm i' (show 1 + 0 = 1 by rfl) y).mp <|
        hH1_bij.1 (by rw [map_zero]; exact (Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map
          C.smallEtaleGm i' 1).apply_apply_eq_zero y)
    let e0V := cohomologyZeroSectionsEquiv C.smallEtaleGm (C.opensToEtale.obj V)
    let e0V' := cohomologyZeroSectionsEquiv C.smallEtaleGm (C.opensToEtale.obj V')
    let valTop : C.smallEtaleGm.H' 0 (C.opensToEtale.obj V') →+ ℤ :=
      val.comp (eTopV'.toAddMonoidHom.comp e0V'.toAddMonoidHom)
    have hker : δ0.ker = valTop.ker := by
      ext z; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
      change δ0 z = 0 ↔ val (eTopV' (e0V' z)) = 0; refine ⟨fun hz ↦ ?_, fun hv ↦ ?_⟩
      · obtain ⟨w, rfl⟩ := (Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ C.smallEtaleGm i'
          (show 1 + 0 = 1 by rfl) z).mp hz
        rw [cohomologyZeroSectionsEquiv_naturality_left C.smallEtaleGm i' w, htop_comm]
        exact (hval_ex _).mpr ⟨eTopV (e0V w), rfl⟩
      · obtain ⟨s, hs⟩ := (hval_ex (eTopV' (e0V' z))).mp hv
        have hz_eq : z = (C.smallEtaleGm.cohomologyPresheaf 0).map i'.op
            (e0V.symm (eTopV.symm s)) := e0V'.injective <| eTopV'.injective <| by
          rw [cohomologyZeroSectionsEquiv_naturality_left, AddEquiv.apply_symm_apply, htop_comm,
            AddEquiv.apply_symm_apply]; exact hs.symm
        rw [hz_eq]; exact (Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ C.smallEtaleGm i'
          (show 1 + 0 = 1 by rfl)).apply_apply_eq_zero _
    exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective δ0 hδ0_surj).symm.trans <|
      (QuotientAddGroup.quotientAddEquivOfEq hker).trans <|
        QuotientAddGroup.quotientKerEquivOfSurjective valTop
          (hval_surj.comp (eTopV'.surjective.comp e0V'.surjective))⟩
  have hge2 (q : ℕ) (hq : 2 ≤ q) : Subsingleton (C.smallEtaleGm.relativeH' i' q) := by
    rcases eq_or_lt_of_le hq with rfl | hgt
    · have _ := smallEtaleGm_H'_subsingleton_of_ge_two hV le_rfl (Ω := Ω)
      refine subsingleton_of_forall_eq 0 fun y ↦ ?_
      obtain ⟨z, rfl⟩ := (Sheaf.relativeH'.exact_δ_toH' C.smallEtaleGm i'
        (show 1 + 1 = 2 by rfl) y).mp (Subsingleton.elim _ _)
      obtain ⟨w, rfl⟩ := hH1_bij.2 z
      exact (Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ C.smallEtaleGm i'
        (show 1 + 1 = 2 by rfl)).apply_apply_eq_zero w
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 + 2 := ⟨q - 3, by omega⟩
      exact Sheaf.relativeH'.subsingleton_add_two C.smallEtaleGm i'
        (smallEtaleGm_H'_subsingleton_of_ge_two hV' (by omega) (Ω := Ω))
        (smallEtaleGm_H'_subsingleton_of_ge_two hV (by omega) (Ω := Ω))
  exact ⟨(exc 0).toEquiv.subsingleton_congr.mpr h0, ⟨(exc 1).trans h1.some⟩,
    fun q hq ↦ (exc q).toEquiv.subsingleton_congr.mpr (hge2 q hq)⟩
private lemma ext_mk₀_nsmul {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasExt.{u} 𝒞]
    {X Y : 𝒞} (f : X ⟶ Y) : ∀ n : ℕ, Abelian.Ext.mk₀ (n • f) = n • Abelian.Ext.mk₀ f
  | 0 => by simp
  | n + 1 => by rw [succ_nsmul, Abelian.Ext.mk₀_add, ext_mk₀_nsmul f n, succ_nsmul]
/-- **Closed-point cohomological purity on smooth curves**: for every closed point `x` of a smooth
integral curve `C / Ω` over an algebraically closed field `Ω` and every `IsUnit (n : Ω)`,
`H^q_x(C, μ_n) = 0` for `q ≠ 2` and `H²_x(C, μ_n) ≃+ ℤ/nℤ`. -/
theorem curve_point_purity_iso (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
    (x : C) (hx : IsClosed ({x} : Set C)) (n : ℕ) (hn : IsUnit (n : Ω)) :
    let U : C.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
    let i : C.opensToEtale.obj U ⟶ C.opensToEtale.obj ⊤ := C.opensToEtale.map (homOfLE le_top)
    (∀ q, q ≠ 2 → Subsingleton ((C.smallEtaleMu n).relativeH' i q)) ∧
      Nonempty ((C.smallEtaleMu n).relativeH' i 2 ≃+ ZMod n) := by
  intro U i; have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨h0, ⟨e1⟩, hge2⟩ := curve_point_purity_gm (Ω := Ω) C x hx
  have hS := Scheme.shortExact_smallEtaleKummerShortComplex C n (isUnit_nat_globalSections_pp hn)
  let Z := TauCeti.CategoryTheory.relativeFreeYonedaSheaf C.smallEtaleTopology i
  let fMap (q : ℕ) : (C.smallEtaleMu n).relativeH' i q →+ C.smallEtaleGm.relativeH' i q :=
    Abelian.Ext.postcomp (Abelian.Ext.mk₀ (C.smallEtaleKummerShortComplex n).f) Z (add_zero q)
  let gMap (q : ℕ) : C.smallEtaleGm.relativeH' i q →+ C.smallEtaleGm.relativeH' i q :=
    Abelian.Ext.postcomp (Abelian.Ext.mk₀ (C.smallEtaleKummerShortComplex n).g) Z (add_zero q)
  let δMap (q : ℕ) : C.smallEtaleGm.relativeH' i q →+ (C.smallEtaleMu n).relativeH' i (q + 1) :=
    Abelian.Ext.postcomp hS.extClass Z rfl
  have hpow_nsmul (q : ℕ) (y : C.smallEtaleGm.relativeH' i q) : gMap q y = n • y := by
    change (y.precomp C.smallEtaleGm (add_zero q)) (Abelian.Ext.mk₀ (C.smallEtalePowHom n)) = n • y
    rw [smallEtalePowHom_eq_nsmul_pp C n, ext_mk₀_nsmul, map_nsmul]
    change n • (y.comp (Abelian.Ext.mk₀ (𝟙 _)) (add_zero q)) = n • y; rw [Abelian.Ext.comp_mk₀_id]
  have hmul_inj : Function.Injective (gMap 1) := fun a b hab ↦ by
    rw [hpow_nsmul, hpow_nsmul] at hab; have h1 := congrArg e1 hab
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h1
    exact e1.injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn0) h1)
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · rcases q with _ | _ | _ | k
    · refine subsingleton_of_forall_eq 0 fun y ↦ ?_
      have hinj : Function.Injective (fMap 0) := fun a b hab ↦ by
        have _ : Mono (C.smallEtaleKummerShortComplex n).f := hS.mono_f
        exact Abelian.Ext.addEquiv₀.injective <| (cancel_mono _).mp (by
          simpa [fMap, TauCeti.ext_addEquiv₀_comp_mk₀] using congrArg Abelian.Ext.addEquiv₀ hab)
      exact hinj ((h0.elim (fMap 0 y) 0).trans (map_zero (fMap 0)).symm)
    · refine subsingleton_of_forall_eq 0 fun y ↦ ?_
      have hzero : fMap 1 y = 0 := hmul_inj <| by
        rw [map_zero]; exact (TauCeti.exact_postcomp hS Z 1).apply_apply_eq_zero y
      obtain ⟨w, hw⟩ := (TauCeti.exact_postcomp₁ hS Z 0 1 rfl y).mp hzero
      have hw0 : w = 0 := h0.elim w 0; exact hw.symm.trans (by rw [hw0, map_zero]; rfl)
    · exact absurd rfl hq
    · refine subsingleton_of_forall_eq 0 fun y ↦ ?_
      obtain ⟨w, hw⟩ := (TauCeti.exact_postcomp₁ hS Z (k + 2) (k + 3) rfl y).mp
        ((hge2 (k + 3) (by omega)).elim _ _)
      have hw0 : w = 0 := (hge2 (k + 2) (by omega)).elim w 0
      exact hw.symm.trans (by rw [hw0, map_zero]; rfl)
  · have hδ1_surj : Function.Surjective (δMap 1) := fun y ↦
      (TauCeti.exact_postcomp₁ hS Z 1 2 rfl y).mp ((hge2 2 le_rfl).elim _ _)
    let πZ : C.smallEtaleGm.relativeH' i 1 →+ ZMod n :=
      (Int.castAddHom (ZMod n)).comp e1.toAddMonoidHom
    have hker : (δMap 1).ker = πZ.ker := by
      ext z; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
      have hex : δMap 1 z = 0 ↔ ∃ w, gMap 1 w = z := TauCeti.exact_postcomp₃ hS Z 1 2 rfl z
      change δMap 1 z = 0 ↔ (e1 z : ZMod n) = 0; rw [hex, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨e1 w, by rw [← hw, hpow_nsmul, map_nsmul, nsmul_eq_mul]⟩,
        fun ⟨k, hk⟩ ↦ ⟨e1.symm k, by rw [hpow_nsmul]; exact e1.injective (by
          rw [map_nsmul, nsmul_eq_mul, AddEquiv.apply_symm_apply, hk])⟩⟩
    exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective (δMap 1) hδ1_surj).symm.trans <|
      (QuotientAddGroup.quotientAddEquivOfEq hker).trans <|
        QuotientAddGroup.quotientKerEquivOfSurjective πZ
          (ZMod.intCast_surjective.comp e1.surjective)⟩
/-- **Punctured-curve Gysin exact sequence**: for a closed point `x` of a smooth integral curve
`C / Ω`, `U = C \ {x}`, and `IsUnit (n : Ω)`, relative cohomology `H²_x(C, μ_n) ≃+ ℤ/nℤ` sits in
the exact Gysin sequence `H⁰(C) ≃ H⁰(U)` and
`0 → H¹(C, μ_n) → H¹(U, μ_n) → H²_x(C, μ_n) → H²(C, μ_n) → H²(U, μ_n) → 0`. -/
theorem puncturedCurve_gysin_exact (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
    (x : C) (hx : IsClosed ({x} : Set C)) (n : ℕ) (hn : IsUnit (n : Ω)) :
    let U : C.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
    let i : C.opensToEtale.obj U ⟶ C.opensToEtale.obj ⊤ := C.opensToEtale.map (homOfLE le_top)
    have _ : Mono i := mono_opensToEtale_map C le_top
    let F := C.smallEtaleMu n
    Function.Bijective ((F.cohomologyPresheaf 0).map i.op) ∧
      Function.Injective ((F.cohomologyPresheaf 1).map i.op) ∧
      Function.Exact ((F.cohomologyPresheaf 1).map i.op)
        (Sheaf.relativeH'.δ F i (show 1 + 1 = 2 by rfl)) ∧
      Function.Exact (Sheaf.relativeH'.δ F i (show 1 + 1 = 2 by rfl))
        (Sheaf.relativeH'.toH' F i 2) ∧
      Function.Exact (Sheaf.relativeH'.toH' F i 2) ((F.cohomologyPresheaf 2).map i.op) ∧
      Function.Surjective ((F.cohomologyPresheaf 2).map i.op) ∧
      Nonempty (F.relativeH' i 2 ≃+ ZMod n) := by
  intro U i _ F
  obtain ⟨hvan, hiso⟩ := curve_point_purity_iso Ω C x hx n hn
  have h0 := hvan 0 (by omega); have h1 := hvan 1 (by omega); have h3 := hvan 3 (by omega)
  have hinj (q : ℕ) (hq : Subsingleton (F.relativeH' i q)) :
      Function.Injective ((F.cohomologyPresheaf q).map i.op) := fun a b hab ↦ by
    obtain ⟨w, hw⟩ := (Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map F i q (a - b)).mp
      (by rw [map_sub, hab, sub_self])
    rw [hq.elim w 0, map_zero] at hw; exact sub_eq_zero.mp hw.symm
  refine ⟨⟨hinj 0 h0, fun y ↦ (Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ F i
      (show 1 + 0 = 1 by rfl) y).mp (h1.elim _ _)⟩, hinj 1 h1,
    Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ F i (show 1 + 1 = 2 by rfl),
    Sheaf.relativeH'.exact_δ_toH' F i (show 1 + 1 = 2 by rfl),
    Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map F i 2, fun y ↦
      (Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ F i (show 1 + 2 = 3 by rfl) y).mp
        (h3.elim _ _), hiso⟩
end ClosedPointPurityAndGysin
end PaperLib.AlgebraicGeometry.Cohomology.Etale
