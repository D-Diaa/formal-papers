module

public import PaperLib.RingTheory.CohenMacaulay.EagonNorthcott.Complex
public import PaperLib.RingTheory.CohenMacaulay.PerfectModule
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import TauCeti.RingTheory.CohenMacaulay.Height
public import TauCeti.RingTheory.SerreCondition.Normal

import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Witness
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Localization.Module

/-!
# Peskine–Szpiro Acyclicity and the Eagon–Northcott Theorem

This module proves the Peskine–Szpiro acyclicity lemma for bounded complexes of finite free
modules over Noetherian local rings, derives the Eagon–Northcott height bound and
exactness/perfection/Cohen–Macaulay/unmixedness theorem over Cohen–Macaulay rings using the
Eagon–Northcott complex `PaperLib.RingTheory.CohenMacaulay.EagonNorthcott.Complex`, records
the Serre `(R₁)` + Cohen–Macaulay normality and radicality bridge, and provides concrete `2 × 3`
polynomial matrix witnesses.

## Main declarations

* `IsLocalRing.exact_of_localizedModule_exact_of_le_depth`: Peskine–Szpiro acyclicity lemma for
  bounded complexes of finite free modules over a Noetherian local ring.
* `projectiveDimension_quotient_le_of_exact_projective`: bounded projective resolution yields
  `pd_R(F 0 ⧸ im d_0) ≤ s`.
* `Matrix.height_le_of_mem_minimalPrimes_minorsIdeal`, `Matrix.eagonNorthcott_exact`,
  `Matrix.height_minorsIdeal_eq`, `Matrix.isPerfect_minorsIdeal`,
  `Matrix.isCohenMacaulay_quotient_minorsIdeal`, `Matrix.isUnmixed_minorsIdeal`: the
  Eagon–Northcott theorems over Cohen–Macaulay rings.
* `TauCeti.Ring.IsCohenMacaulay.satisfiesSerreS`,
  `TauCeti.Ring.IsCohenMacaulay.isReduced_and_normal_of_satisfiesSerreR_one`,
  `Ideal.isRadical_of_isCohenMacaulay_quotient_of_satisfiesSerreR_one`: Serre `(R₁)` +
  Cohen–Macaulay bridge.
* `Matrix.eagonNorthcott_positive_witness_rat`, `Matrix.eagonNorthcott_negative_witness_rat`:
  concrete `2 × 3` polynomial matrix witnesses over `ℚ[X₀, X₁]`.
-/

@[expose] public section

universe u v

open CategoryTheory IsLocalRing

/-! ### 1. Peskine–Szpiro acyclicity lemma and bounded free resolutions -/

section PeskineSzpiro

private lemma depth_pos_of_submodule_free {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {F : Type v} [AddCommGroup F] [Module R F] [Small.{v} R]
    [Module.Finite R F] [Module.Free R F] (K : Submodule R F)
    (hR : 1 ≤ depth (ModuleCat.of R R)) : 1 ≤ depth (ModuleCat.of R K) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [depth_eq_top_of_subsingleton]; exact le_top
  have : Nontrivial F := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne K; exact ⟨⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h)⟩⟩
  rw [Order.one_le_iff_ne_zero, Ne, depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes]
  intro hmem
  have hdepthF : depth (ModuleCat.of R F) = 0 :=
    depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mpr
      (associatedPrimes.subset_of_injective K.injective_subtype hmem)
  rw [depth_eq_depth_self_of_free F] at hdepthF
  exact (Order.one_le_iff_ne_zero.mp hR) hdepthF

private lemma depth_eq_zero_of_localized_subsingleton {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R] [Nontrivial M]
    (hloc : ∀ (Q : Ideal R) [Q.IsPrime], Q ≠ maximalIdeal R →
      Subsingleton (LocalizedModule Q.primeCompl M)) :
    depth (ModuleCat.of R M) = 0 := by
  rw [depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes]
  obtain ⟨Q, hQ⟩ := associatedPrimes.nonempty R M
  have hQp : Q.IsPrime := hQ.isPrime
  by_cases hQm : Q = maximalIdeal R
  · exact hQm ▸ hQ
  · have := hloc Q hQm
    have h0 := TauCeti.depth_localizedModule_eq_zero_iff.mpr hQ
    rw [depth_eq_top_of_subsingleton] at h0; exact (ENat.top_ne_zero h0).elim

private lemma subsingleton_quotient_of_localized_exact {R : Type u} [CommRing R]
    {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (Q : Ideal R) [Q.IsPrime]
    (hex : Function.Exact (LocalizedModule.map Q.primeCompl f)
      (LocalizedModule.map Q.primeCompl g)) :
    Subsingleton (LocalizedModule Q.primeCompl
      (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)) := by
  refine Subsingleton.intro fun x y ↦ ?_
  suffices ∀ z : LocalizedModule Q.primeCompl
      (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype), z = 0 by
    rw [this x, this y]
  intro z; induction z using LocalizedModule.induction_on with | h q s =>
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a', ha'⟩ := (hex (LocalizedModule.mk b.1 s)).mp (by
    rw [LocalizedModule.map_mk, LinearMap.mem_ker.mp b.2, LocalizedModule.zero_mk])
  induction a' using LocalizedModule.induction_on with | h a t =>
  rw [LocalizedModule.map_mk] at ha'
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp ha'
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  refine ⟨u * t, ?_⟩
  simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul, smul_zero,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, Submodule.coe_smul]
  refine ⟨(u : R) • (s : R) • a, ?_⟩
  rw [map_smul, map_smul, show (u : R) • (s : R) • f a = (u : R) • (t : R) • b.1 by
    simpa only [Submonoid.smul_def] using hu, mul_smul]

private lemma subsingleton_ker_localized_of_inj {R : Type u} [CommRing R]
    {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (Q : Ideal R) [Q.IsPrime]
    (hinj : Function.Injective (LocalizedModule.map Q.primeCompl f)) :
    Subsingleton (LocalizedModule Q.primeCompl (LinearMap.ker f)) := by
  refine Subsingleton.intro fun x y ↦ ?_
  suffices ∀ z : LocalizedModule Q.primeCompl (LinearMap.ker f), z = 0 by rw [this x, this y]
  intro z; induction z using LocalizedModule.induction_on with | h v u =>
  have hmk0 : LocalizedModule.mk v.1 u = (0 : LocalizedModule Q.primeCompl A) := hinj <| by
    rw [LocalizedModule.map_mk, LinearMap.mem_ker.mp v.2, LocalizedModule.zero_mk, map_zero]
  rw [← LocalizedModule.zero_mk 1] at hmk0
  obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp hmk0
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  exact ⟨c, Subtype.ext (by
    simpa only [Submonoid.smul_def, one_smul, smul_zero, Submodule.coe_smul,
      ZeroMemClass.coe_zero] using hc)⟩

/-- **Peskine–Szpiro acyclicity lemma.** Let `(R, 𝔪)` be a Noetherian local ring and let
`0 → F_s → F_{s-1} → ⋯ → F_1 → F_0` be a bounded complex of finite free `R`-modules with
`s ≤ depth R`. If the localization of the complex at every non-maximal prime `Q ≠ 𝔪` is exact in
all positive degrees `1 ≤ k ≤ s` (meaning `d_{s-1}` is injective and `im d_k = ker d_{k-1}` for
`1 ≤ k < s`), then the complex itself is exact in all positive degrees. -/
theorem IsLocalRing.exact_of_localizedModule_exact_of_le_depth {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R] {s : ℕ}
    {F : Fin (s + 1) → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Finite R (F i)] [∀ i, Module.Free R (F i)]
    (d : ∀ k : Fin s, F k.succ →ₗ[R] F k.castSucc)
    (hcomp : ∀ (k : ℕ) (hk : k + 1 < s),
      (d ⟨k, Nat.lt_of_succ_lt hk⟩).comp (d ⟨k + 1, hk⟩) = 0)
    (hdepth : (s : ℕ∞) ≤ depth (ModuleCat.of R R))
    (hloc_inj : ∀ (Q : Ideal R) [Q.IsPrime], Q ≠ maximalIdeal R →
      ∀ (hs : 0 < s), Function.Injective
        (LocalizedModule.map Q.primeCompl (d ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩)))
    (hloc_exact : ∀ (Q : Ideal R) [Q.IsPrime], Q ≠ maximalIdeal R →
      ∀ (k : ℕ) (hk : k + 1 < s),
        Function.Exact (LocalizedModule.map Q.primeCompl (d ⟨k + 1, hk⟩))
          (LocalizedModule.map Q.primeCompl (d ⟨k, Nat.lt_of_succ_lt hk⟩))) :
    (∀ (hs : 0 < s), Function.Injective (d ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩)) ∧
    (∀ (k : ℕ) (hk : k + 1 < s),
      Function.Exact (d ⟨k + 1, hk⟩) (d ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  have hmain : ∀ t : ℕ, t ≤ s →
      (∀ (j : ℕ), s - t ≤ j → ∀ (hjs : j < s),
        (j + 1 = s → Function.Injective (d ⟨j, hjs⟩)) ∧
        (∀ (hnext : j + 1 < s), Function.Exact (d ⟨j + 1, hnext⟩) (d ⟨j, hjs⟩))) ∧
      (0 < t → ∀ (hs : s - t < s),
        depth (ModuleCat.of R R) - (t - 1 : ℕ) ≤
          depth (ModuleCat.of R (LinearMap.range (d ⟨s - t, hs⟩)))) := by
    intro t; induction t with
    | zero =>
      exact fun _ ↦ ⟨fun _ hj hjs ↦ absurd (hj.trans_lt hjs) (by simp),
        fun ht _ ↦ absurd ht (Nat.lt_irrefl 0)⟩
    | succ t ih =>
      intro hts; obtain ⟨ih_ex, ih_depth⟩ := ih (Nat.le_of_succ_le hts)
      set k : ℕ := s - (t + 1); have hks : k < s := by omega
      have hR1 : 1 ≤ depth (ModuleCat.of R R) :=
        le_trans (by exact_mod_cast (by omega : 1 ≤ s)) hdepth
      have hdep_eq : ∀ {i j : Fin s}, i = j → depth (ModuleCat.of R (LinearMap.range (d i))) =
          depth (ModuleCat.of R (LinearMap.range (d j))) := fun h ↦ h ▸ rfl
      have hex_k :
          (k + 1 = s → Function.Injective (d ⟨k, hks⟩)) ∧
          (∀ (hnext : k + 1 < s), Function.Exact (d ⟨k + 1, hnext⟩) (d ⟨k, hks⟩)) := by
        constructor
        · intro hlast; rw [← LinearMap.ker_eq_bot]; by_contra hker_ne
          have : Nontrivial (LinearMap.ker (d ⟨k, hks⟩)) :=
            Submodule.nontrivial_iff_ne_bot.mpr hker_ne
          have hdep0 : depth (ModuleCat.of R (LinearMap.ker (d ⟨k, hks⟩))) = 0 :=
            depth_eq_zero_of_localized_subsingleton fun Q _ hQm ↦
              subsingleton_ker_localized_of_inj (d ⟨k, hks⟩) Q (by
                have hk_eq : (⟨s - 1, Nat.sub_lt (by omega) one_pos⟩ : Fin s) = ⟨k, hks⟩ :=
                  Fin.ext (show s - 1 = k by omega)
                exact hk_eq ▸ hloc_inj Q hQm (by omega))
          have hdep1 := depth_pos_of_submodule_free (LinearMap.ker (d ⟨k, hks⟩)) hR1
          rw [hdep0] at hdep1; exact absurd hdep1 (by decide)
        · intro hnext
          have hrange_le : LinearMap.range (d ⟨k + 1, hnext⟩) ≤ LinearMap.ker (d ⟨k, hks⟩) := by
            rintro _ ⟨x, rfl⟩; exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (hcomp k hnext) x)
          let K := LinearMap.ker (d ⟨k, hks⟩)
          let B : Submodule R K := (LinearMap.range (d ⟨k + 1, hnext⟩)).comap K.subtype
          let H := K ⧸ B
          suffices Subsingleton H by
            rw [LinearMap.exact_iff]; refine le_antisymm (fun x hx ↦ ?_) hrange_le
            have h0 : (Submodule.Quotient.mk ⟨x, hx⟩ : H) = 0 := Subsingleton.elim _ _
            rwa [Submodule.Quotient.mk_eq_zero] at h0
          by_contra hnt_not
          have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hnt_not
          have hdepH : depth (ModuleCat.of R H) = 0 :=
            depth_eq_zero_of_localized_subsingleton fun Q _ hQm ↦
              subsingleton_quotient_of_localized_exact (d ⟨k + 1, hnext⟩) (d ⟨k, hks⟩)
                Q (hloc_exact Q hQm k hnext)
          have hBeq : depth (ModuleCat.of R B) =
              depth (ModuleCat.of R (LinearMap.range (d ⟨s - t, by omega⟩))) :=
            (depth_eq_of_linearEquiv (M := ModuleCat.of R B)
              (M' := ModuleCat.of R (LinearMap.range (d ⟨k + 1, hnext⟩)))
              { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hrange_le y.2⟩, y.2⟩
                left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
                map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).trans
              (hdep_eq (Fin.ext (show k + 1 = s - t by omega)))
          have hdepB : 2 ≤ depth (ModuleCat.of R B) := by
            rw [hBeq]; refine le_trans ?_ (ih_depth (by omega) (by omega))
            have hs_ge : ((t + 1 : ℕ) : ℕ∞) ≤ depth (ModuleCat.of R R) :=
              le_trans (by exact_mod_cast hts) hdepth
            cases hD : depth (ModuleCat.of R R) with
            | top => rw [ENat.top_sub_natCast]; exact le_top
            | coe n => rw [hD] at hs_ge; have : t + 1 ≤ n := by exact_mod_cast hs_ge
                       norm_cast; omega
          have hses := depth_min_snd_fst_sub_one_le_trd_of_exact B.subtype B.mkQ
            (LinearMap.exact_subtype_mkQ B) B.injective_subtype B.mkQ_surjective
          rw [hdepH] at hses
          have h1le : (1 : ℕ∞) ≤ depth (ModuleCat.of R K) ⊓ (depth (ModuleCat.of R B) - 1) := by
            refine le_inf (depth_pos_of_submodule_free K hR1) ?_
            cases hDb : depth (ModuleCat.of R B) with
            | top => rw [ENat.top_sub_one]; exact le_top
            | coe n => rw [hDb] at hdepB; have : 2 ≤ n := by exact_mod_cast hdepB
                       norm_cast; omega
          exact absurd (h1le.trans hses) (by decide)
      have hdepth_k : depth (ModuleCat.of R R) - (t : ℕ) ≤
          depth (ModuleCat.of R (LinearMap.range (d ⟨k, hks⟩))) := by
        rcases subsingleton_or_nontrivial (LinearMap.range (d ⟨k, hks⟩)) with _ | _
        · rw [depth_eq_top_of_subsingleton (ModuleCat.of R (LinearMap.range (d ⟨k, hks⟩)))]
          exact le_top
        have : Nontrivial (F (⟨k, hks⟩ : Fin s).succ) := by
          obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, hyz⟩ := exists_pair_ne (LinearMap.range (d ⟨k, hks⟩))
          exact ⟨⟨a, b, fun h ↦ hyz (Subtype.ext (h ▸ rfl))⟩⟩
        have hses := depth_min_snd_fst_sub_one_le_trd_of_exact
          (LinearMap.ker (d ⟨k, hks⟩)).subtype (d ⟨k, hks⟩).rangeRestrict
          (fun x ↦ by simp [LinearMap.mem_ker, Subtype.ext_iff])
          (LinearMap.ker (d ⟨k, hks⟩)).injective_subtype (LinearMap.surjective_rangeRestrict _)
        rw [depth_eq_depth_self_of_free _] at hses
        by_cases hlast : k + 1 = s
        · have : Subsingleton (LinearMap.ker (d ⟨k, hks⟩)) :=
            Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr (hex_k.1 hlast))
          rw [depth_eq_top_of_subsingleton (ModuleCat.of R (LinearMap.ker (d ⟨k, hks⟩))),
            ENat.top_sub_one, inf_of_le_left le_top] at hses
          exact le_trans tsub_le_self hses
        · have hnext : k + 1 < s := by omega
          have hdep_ker : depth (ModuleCat.of R R) - ((t - 1 : ℕ) : ℕ∞) ≤
              depth (ModuleCat.of R (LinearMap.ker (d ⟨k, hks⟩))) := by
            have heq : depth (ModuleCat.of R (LinearMap.ker (d ⟨k, hks⟩))) =
                depth (ModuleCat.of R (LinearMap.range (d ⟨s - t, by omega⟩))) :=
              (depth_eq_of_linearEquiv
                (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp (hex_k.2 hnext)))).trans
                (hdep_eq (i := ⟨k + 1, hnext⟩) (j := ⟨s - t, by omega⟩)
                  (Fin.ext (show k + 1 = s - t by omega)))
            rw [heq]; exact ih_depth (by omega) (by omega)
          refine le_trans (le_inf tsub_le_self ?_) hses
          cases hD : depth (ModuleCat.of R R) with
          | top => rw [hD, ENat.top_sub_natCast, top_le_iff] at hdep_ker
                   rw [hdep_ker, ENat.top_sub_one]; exact le_top
          | coe n =>
            rw [hD] at hdep_ker
            cases hK : depth (ModuleCat.of R (LinearMap.ker (d ⟨k, hks⟩))) with
            | top => rw [ENat.top_sub_one]; exact le_top
            | coe m => rw [hK] at hdep_ker; have : n - (t - 1) ≤ m := by exact_mod_cast hdep_ker
                       norm_cast; omega
      exact ⟨fun j hj hjs ↦ if hjk : j = k then hjk ▸ hex_k else ih_ex j (by omega) hjs,
        fun _ _ ↦ by simpa using hdepth_k⟩
  obtain ⟨hall, _⟩ := hmain s le_rfl
  exact ⟨fun hs ↦ (hall (s - 1) (by omega) (Nat.sub_lt hs one_pos)).1 (by omega),
    fun k hk ↦ (hall k (by omega) (Nat.lt_of_succ_lt hk)).2 hk⟩

private lemma hasProjectiveDimensionLE_quotient_of_exact_projective {R : Type u} [CommRing R]
    [Small.{v} R] (m : ℕ) :
    ∀ {F : Fin (m + 1) → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
      [∀ i, Module.Projective R (F i)] (d : ∀ k : Fin m, F k.succ →ₗ[R] F k.castSucc),
      (∀ (hm : 0 < m), Function.Injective (d ⟨m - 1, Nat.sub_lt hm one_pos⟩)) →
      (∀ (k : ℕ) (hk : k + 1 < m),
        Function.Exact (d ⟨k + 1, hk⟩) (d ⟨k, Nat.lt_of_succ_lt hk⟩)) →
      ∀ (hm : 0 < m),
        HasProjectiveDimensionLE (ModuleCat.of R (F 0 ⧸ LinearMap.range (d ⟨0, hm⟩))) m := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ hm; exact absurd hm (Nat.lt_irrefl 0)
  | succ m ih =>
    intro F _ _ _ d hinj hex _
    let d0 := d ⟨0, Nat.succ_pos m⟩
    have hker_le : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range d0)) m := by
      cases m with
      | zero =>
        have : Module.Projective R (LinearMap.range d0) :=
          Module.Projective.of_equiv (LinearEquiv.ofInjective d0 (hinj Nat.zero_lt_one))
        exact projective_iff_hasProjectiveDimensionLT_one.mp
          (ModuleCat.projective_of_categoryTheory_projective _)
      | succ m =>
        have := ih (F := fun i ↦ F i.succ) (d := fun k ↦ d k.succ)
          (fun _ ↦ hinj (Nat.succ_pos _)) (fun k hk ↦ hex (k + 1) (Nat.succ_lt_succ hk))
          (Nat.succ_pos m)
        have hker0 : LinearMap.ker d0.rangeRestrict =
            LinearMap.range (d ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩) := by
          rw [LinearMap.ker_rangeRestrict]
          exact LinearMap.exact_iff.mp (hex 0 (Nat.succ_lt_succ (Nat.succ_pos m)))
        exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
          (M := ModuleCat.of R (F (0 : Fin (m + 2)).succ ⧸
            LinearMap.range (d (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).succ)))
          (N := ModuleCat.of R (LinearMap.range d0))
          ((Submodule.quotEquivOfEq _ _ hker0.symm).trans
            (d0.rangeRestrict.quotKerEquivOfSurjective (LinearMap.surjective_rangeRestrict _)))
          (m + 1)
    let π := (LinearMap.range d0).mkQ
    have hker_le' : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker π)) m :=
      ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := ModuleCat.of R (LinearMap.range d0))
        (N := ModuleCat.of R (LinearMap.ker π))
        (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _).symm) m
    exact ((LinearMap.shortExact_shortComplexKer (Submodule.mkQ_surjective (LinearMap.range d0))
      ).hasProjectiveDimensionLT_X₃_iff m
      (ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (F 0)))).mpr hker_le'

/-- **Projective dimension bound from a finite projective resolution.** If
`0 → F_s → ⋯ → F_1 → F_0` is an exact complex of projective `R`-modules (exact at all positive
degrees `1 ≤ k ≤ s`), then `F_0 ⧸ im d_0` has projective dimension at most `s`. -/
theorem projectiveDimension_quotient_le_of_exact_projective {R : Type u} [CommRing R] [Small.{v} R]
    {s : ℕ} {F : Fin (s + 1) → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, Module.Projective R (F i)] (d : ∀ k : Fin s, F k.succ →ₗ[R] F k.castSucc)
    (hinj : ∀ (hs : 0 < s), Function.Injective (d ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩))
    (hex : ∀ (k : ℕ) (hk : k + 1 < s),
      Function.Exact (d ⟨k + 1, hk⟩) (d ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    ∀ (hs : 0 < s),
      projectiveDimension (ModuleCat.of R (F 0 ⧸ LinearMap.range (d ⟨0, hs⟩))) ≤ s := fun hs ↦
  (projectiveDimension_le_iff _ s).mpr
    (hasProjectiveDimensionLE_quotient_of_exact_projective s d hinj hex hs)

end PeskineSzpiro


namespace Matrix

/-! ### Section 3: The Eagon–Northcott theorem -/

section MainTheorems

private lemma range_enDiffZero_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {r n : ℕ} (M : Matrix (Fin r) (Fin n) R) :
    LinearMap.range (enDiffZero (M.map f)) = Ideal.map f (LinearMap.range (enDiffZero M)) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; rw [enDiffZero_def]
    refine Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ (v p) ?_
    have hdet : ((M.map f).submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1))).det =
        f ((M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1))).det) :=
      (RingHom.map_det f (M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1)))).symm
    rw [hdet]; exact Ideal.mem_map_of_mem f ⟨Pi.single p 1, by simp [enDiffZero_single]⟩
  · rw [Ideal.map_le_iff_le_comap]; rintro _ ⟨v, rfl⟩
    change f (enDiffZero M v) ∈ LinearMap.range (enDiffZero (M.map f))
    refine ⟨fun p ↦ f (v p), ?_⟩
    rw [enDiffZero_def, enDiffZero_def, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul]; congr 1
    exact (RingHom.map_det f (M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1)))).symm

private lemma minorsIdeal_map_eq {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {r n : ℕ} (M : Matrix (Fin r) (Fin n) R) :
    (LinearMap.range (M.map f)ᵀ.mulVecLin).minorsIdeal r =
      ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).map f := by
  rw [← range_enDiffZero, ← range_enDiffZero, range_enDiffZero_map]

private lemma en_exact_of_not_minorsIdeal_le_prime {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (P : Ideal R) [P.IsPrime]
    (hnot : ¬ (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r ≤ P) :
    (∀ k : ℕ, Function.Exact (enDiff (M.map (algebraMap R (Localization.AtPrime P))) (k + 1))
        (enDiff (M.map (algebraMap R (Localization.AtPrime P))) k)) ∧
      (r ≤ n → Function.Injective
        (enDiff (M.map (algebraMap R (Localization.AtPrime P))) (n - r))) := by
  rw [← range_enDiffZero] at hnot
  have hex : ∃ p : ENIndex r n 1,
      (M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1))).det ∉ P := by
    by_contra hall; push Not at hall
    refine hnot ?_; rintro _ ⟨v, rfl⟩; rw [enDiffZero_def]
    exact P.sum_mem fun p _ ↦ P.mul_mem_left (v p) (hall p)
  obtain ⟨p, hp⟩ := hex
  let c : Fin r → Fin n := p.1.1.orderEmbOfFin (by simpa using p.2.1)
  have hu : IsUnit ((M.map (algebraMap R (Localization.AtPrime P))).submatrix id c).det := by
    have hdet : ((M.map (algebraMap R (Localization.AtPrime P))).submatrix id c).det =
        algebraMap R (Localization.AtPrime P) (M.submatrix id c).det :=
      (RingHom.map_det (algebraMap R (Localization.AtPrime P)) (M.submatrix id c)).symm
    rw [hdet]
    exact IsLocalization.map_units (Localization.AtPrime P)
      (⟨(M.submatrix id c).det, hp⟩ : P.primeCompl)
  exact exact_enDiff_of_isUnit_det_submatrix (M.map (algebraMap R (Localization.AtPrime P))) c hu

private lemma eagonNorthcott_exact_local {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R)
    (hdepth : ((n - r + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R R))
    (hloc : ∀ (Q : Ideal R) [Q.IsPrime], Q ≠ IsLocalRing.maximalIdeal R →
      (∀ k : ℕ, Function.Exact (LocalizedModule.map Q.primeCompl (enDiff M (k + 1)))
          (LocalizedModule.map Q.primeCompl (enDiff M k))) ∧
        Function.Injective (LocalizedModule.map Q.primeCompl (enDiff M (n - r)))) :
    Function.Injective (enDiff M (n - r)) ∧
      ∀ k : Fin (n - r), Function.Exact (enDiff M (k.1 + 1)) (enDiff M k.1) := by
  let s := n - r + 1
  have hps := IsLocalRing.exact_of_localizedModule_exact_of_le_depth (R := R) (s := s)
    (F := fun i : Fin (s + 1) ↦ ENModule R r n i.1)
    (d := fun k : Fin s ↦ enDiff M k.1)
    (fun k _ ↦ enDiff_comp_enDiff M k) hdepth
    (fun Q _ hQ _ ↦ (hloc Q hQ).2) (fun Q _ hQ k _ ↦ (hloc Q hQ).1 k)
  exact ⟨hps.1 (Nat.succ_pos _), fun k ↦ hps.2 k.1 (by omega)⟩

private lemma comap_le_of_isPrime_atPrime {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime]
    (Q : Ideal (Localization.AtPrime P)) [Q.IsPrime] :
    Q.comap (algebraMap R (Localization.AtPrime P)) ≤ P :=
  (Ideal.comap_mono (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))).trans_eq
    (Localization.AtPrime.under_maximalIdeal (I := P))

private lemma comap_lt_of_lt_maximalIdeal {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime]
    (Q : Ideal (Localization.AtPrime P)) [Q.IsPrime]
    (hQne : Q ≠ IsLocalRing.maximalIdeal (Localization.AtPrime P)) :
    Q.comap (algebraMap R (Localization.AtPrime P)) < P :=
  lt_of_le_of_ne (comap_le_of_isPrime_atPrime P Q) fun heq ↦
    hQne ((Localization.AtPrime.eq_maximalIdeal_iff_under_eq (I := P)).mp heq)

/-- **Eagon–Northcott height bound.** Let `R` be a Noetherian Cohen–Macaulay ring and `M` an
`r × n` matrix over `R` with `r ≤ n`. Every minimal prime `P` over the ideal `I_r(M)` of
`r × r` minors of `M` satisfies `ht(P) ≤ n - r + 1`. -/
theorem height_le_of_mem_minimalPrimes_minorsIdeal {R : Type u} [CommRing R]
    [TauCeti.Ring.IsCohenMacaulay R] {r n : ℕ} (hrn : r ≤ n)
    (M : Matrix (Fin r) (Fin n) R) {P : Ideal R}
    (hP : P ∈ ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).minimalPrimes) :
    P.height ≤ n - r + 1 := by
  have : P.IsPrime := hP.1.1
  by_cases hle : ((n - r + 1 : ℕ) : ℕ∞) ≤ P.height
  · let Rp := Localization.AtPrime P
    let f := algebraMap R Rp
    let Mp := M.map f
    let I := (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r
    let Ip := I.map f
    have hCMp : Module.IsCohenMacaulay Rp Rp :=
      TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization P
    have hdepRp : IsLocalRing.depth (ModuleCat.of Rp Rp) = P.height := by
      have h1 := hCMp.depth_eq
      rw [Module.supportDim_self_eq_ringKrullDim,
        IsLocalization.AtPrime.ringKrullDim_eq_height P Rp] at h1
      exact WithBot.coe_injective h1
    have hloc : ∀ (Q : Ideal Rp) [Q.IsPrime], Q ≠ IsLocalRing.maximalIdeal Rp →
        (∀ k : ℕ, Function.Exact (LocalizedModule.map Q.primeCompl (enDiff Mp (k + 1)))
            (LocalizedModule.map Q.primeCompl (enDiff Mp k))) ∧
          Function.Injective (LocalizedModule.map Q.primeCompl (enDiff Mp (n - r))) := by
      intro Q _ hQne
      have hqlt : Q.comap f < P := comap_lt_of_lt_maximalIdeal P Q hQne
      have hnotI : ¬ I ≤ Q.comap f := fun hle' ↦
        (not_le_of_gt hqlt) (hP.2 ⟨Ideal.IsPrime.comap f, hle'⟩ hqlt.le)
      have hnotIp : ¬ (LinearMap.range Mpᵀ.mulVecLin).minorsIdeal r ≤ Q := by
        rw [minorsIdeal_map_eq, Ideal.map_le_iff_le_comap]; exact hnotI
      obtain ⟨hex, hinj⟩ := en_exact_of_not_minorsIdeal_le_prime Mp Q hnotIp
      exact ⟨fun k ↦ (exact_localizedModule_enDiff_iff Q.primeCompl Mp k).mpr (hex k),
        (injective_localizedModule_enDiff_iff Q.primeCompl Mp (n - r)).mpr (hinj hrn)⟩
    obtain ⟨hinj, hex⟩ := eagonNorthcott_exact_local Mp (hdepRp ▸ hle) hloc
    let s := n - r + 1
    have hpd : projectiveDimension (ModuleCat.of Rp (Rp ⧸ Ip)) ≤ s := by
      have hpd' := projectiveDimension_quotient_le_of_exact_projective (R := Rp) (s := s)
        (F := fun i : Fin (s + 1) ↦ ENModule Rp r n i.1)
        (d := fun k : Fin s ↦ enDiff Mp k.1)
        (fun _ ↦ hinj) (fun k hk ↦ hex ⟨k, by omega⟩) (Nat.succ_pos _)
      have heq : LinearMap.range (enDiff Mp 0) = Ip := by
        rw [enDiff_zero, range_enDiffZero, minorsIdeal_map_eq]
      exact (ModuleCat.projectiveDimension_eq_of_linearEquiv
        (M := ModuleCat.of Rp (Rp ⧸ Ip))
        (N := ModuleCat.of Rp (ENModule Rp r n 0 ⧸ LinearMap.range (enDiff Mp 0)))
        (Submodule.quotEquivOfEq _ _ heq.symm)).trans_le hpd'
    have hIp_le_max : Ip ≤ IsLocalRing.maximalIdeal Rp := by
      rw [Ideal.map_le_iff_le_comap, ← Ideal.under_def, Localization.AtPrime.under_maximalIdeal]
      exact hP.1.2
    have hIp_ne : Ip ≠ ⊤ := fun htop ↦
      (IsLocalRing.maximalIdeal.isMaximal Rp).ne_top (top_le_iff.mp (htop ▸ hIp_le_max))
    have hpd_ne : projectiveDimension (ModuleCat.of Rp (Rp ⧸ Ip)) ≠ ⊤ := fun htop ↦
      (ENat.natCast_ne_top s) (WithBot.coe_injective (top_le_iff.mp (htop ▸ hpd)))
    have hgr_le : (Ip.depth (ModuleCat.of Rp Rp) : WithBot ℕ∞) ≤ s :=
      (Ideal.depth_self_le_projectiveDimension_quotient hIp_ne hpd_ne).trans hpd
    have hht_eq : Ip.height = P.height := by
      have huniq : ∀ Q : Ideal Rp, Q.IsPrime → Ip ≤ Q → Q = IsLocalRing.maximalIdeal Rp := by
        intro Q _ hQle
        have hqle : Q.comap f ≤ P := comap_le_of_isPrime_atPrime P Q
        have hqeq : Q.comap f = P := le_antisymm hqle (hP.2 ⟨Ideal.IsPrime.comap f,
          Ideal.map_le_iff_le_comap.mp hQle⟩ hqle)
        exact (Localization.AtPrime.eq_maximalIdeal_iff_under_eq (I := P)).mp hqeq
      have hmin : Ip.minimalPrimes = {IsLocalRing.maximalIdeal Rp} := by
        ext Q; simp only [Set.mem_singleton_iff]
        refine ⟨fun hQ ↦ huniq Q hQ.1.1 hQ.1.2, fun hQ ↦ ?_⟩
        subst hQ; exact ⟨⟨inferInstance, hIp_le_max⟩, fun J hJ _ ↦ (huniq J hJ.1 hJ.2).ge⟩
      rw [Ideal.height_eq_inf_minimalPrimes, hmin, iInf_singleton]
      exact WithBot.coe_injective ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := Rp)).trans
        (IsLocalization.AtPrime.ringKrullDim_eq_height P Rp))
    have hgr_ht : Ip.depth (ModuleCat.of Rp Rp) = Ip.height :=
      TauCeti.Ring.IsCohenMacaulay.grade_eq_height Ip
    rw [hgr_ht, hht_eq] at hgr_le
    exact WithBot.coe_le_coe.mp hgr_le
  · exact le_of_lt (not_le.mp hle)

private lemma exact_localizedModule_of_not_annihilator_le {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hcomp : g.comp f = 0) {q : Ideal R} [q.IsPrime]
    (hnot : ¬ Module.annihilator R (LinearMap.ker g ⧸
      (LinearMap.range f).comap (LinearMap.ker g).subtype) ≤ q) :
    Function.Exact (LocalizedModule.map q.primeCompl f) (LocalizedModule.map q.primeCompl g) := by
  have ⟨t, ht_ann, ht_q⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  intro y
  refine ⟨fun hy ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ by
    induction a using LocalizedModule.induction_on with | h x s =>
    have hgf : g (f x) = 0 := LinearMap.congr_fun hcomp x
    rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hgf, LocalizedModule.zero_mk]⟩
  induction y using LocalizedModule.induction_on with | h b s =>
  rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : q.primeCompl)] at hy
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hy
  simp only [smul_zero, one_smul, Submonoid.smul_def] at hu
  have hker : (u : R) • b ∈ LinearMap.ker g := by rw [LinearMap.mem_ker, map_smul, hu]
  have hq0 : (t • Submodule.Quotient.mk (⟨(u : R) • b, hker⟩ : LinearMap.ker g) :
      LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) = 0 :=
    Module.mem_annihilator.mp ht_ann _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq0
  obtain ⟨a, ha⟩ := hq0
  let t' : q.primeCompl := ⟨t, ht_q⟩
  refine ⟨LocalizedModule.mk a (t' * u * s), ?_⟩
  rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul]
  have ha' : f a = t • (u : R) • b := ha
  rw [ha', ← mul_smul, ← mul_smul]
  congr 1; change (s : R) * t * (u : R) = t * (u : R) * (s : R); ring

private lemma injective_localizedModule_of_not_annihilator_le {R : Type u} [CommRing R]
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) {q : Ideal R} [q.IsPrime]
    (hnot : ¬ Module.annihilator R (LinearMap.ker f) ≤ q) :
    Function.Injective (LocalizedModule.map q.primeCompl f) := by
  have ⟨t, ht_ann, ht_q⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using LocalizedModule.induction_on with | h a s =>
  rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : q.primeCompl)] at hz
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hz
  simp only [smul_zero, one_smul, Submonoid.smul_def] at hu
  have hker : (u : R) • a ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, map_smul, hu]
  have ht0 : t • (⟨(u : R) • a, hker⟩ : LinearMap.ker f) = 0 :=
    Module.mem_annihilator.mp ht_ann _
  rw [← LocalizedModule.zero_mk (1 : q.primeCompl), LocalizedModule.mk_eq]
  let t' : q.primeCompl := ⟨t, ht_q⟩
  refine ⟨t' * u, ?_⟩
  simp only [smul_zero, one_smul, Submonoid.smul_def, mul_smul]
  exact congrArg Subtype.val ht0

private lemma exists_mem_annihilator_of_localizedModule_exact {R : Type u} [CommRing R]
    [IsNoetherianRing R] {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R B] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    {P : Ideal R} [P.IsPrime]
    (hex : Function.Exact (LocalizedModule.map P.primeCompl f)
      (LocalizedModule.map P.primeCompl g)) :
    ¬ Module.annihilator R (LinearMap.ker g ⧸
      (LinearMap.range f).comap (LinearMap.ker g).subtype) ≤ P := by
  classical
  let H := LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := H)
  have hall : ∀ h : H, ∃ u : P.primeCompl, (u : R) • h = 0 := fun h ↦ by
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    obtain ⟨z, hz⟩ := (hex (LocalizedModule.mk b 1)).mp (by
      rw [LocalizedModule.map_mk, LinearMap.mem_ker.mp hb, LocalizedModule.zero_mk])
    induction z using LocalizedModule.induction_on with | h a s =>
    rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨u * s, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨(u : R) • a, ?_⟩
    have hu' : (u : R) • f a = (u : R) • (s : R) • b := by
      simpa [Submonoid.smul_def, one_smul] using hu
    simpa [map_smul, Submonoid.coe_mul, mul_smul] using hu'
  choose u hu using hall
  let t : P.primeCompl := ∏ x ∈ S, u x
  intro hle
  refine t.2 (hle (Module.mem_annihilator.mpr fun h ↦ ?_))
  have hmem : h ∈ Submodule.span R (S : Set H) := hS.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (fun x hx ↦ ?_) (smul_zero _)
    (fun x y _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [smul_comm, hx, smul_zero]) hmem
  have hprod : (t : R) = ((∏ y ∈ S.erase x, u y : P.primeCompl) : R) * (u x : R) := by
    rw [← Submonoid.coe_mul, Finset.prod_erase_mul S u hx]
  rw [hprod, mul_smul, hu x, smul_zero]

private lemma exists_mem_annihilator_of_localizedModule_injective {R : Type u} [CommRing R]
    [IsNoetherianRing R] {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Module.Finite R A] (f : A →ₗ[R] B) {P : Ideal R} [P.IsPrime]
    (hinj : Function.Injective (LocalizedModule.map P.primeCompl f)) :
    ¬ Module.annihilator R (LinearMap.ker f) ≤ P := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := LinearMap.ker f)
  have hall : ∀ h : LinearMap.ker f, ∃ u : P.primeCompl, (u : R) • h = 0 := fun ⟨a, ha⟩ ↦ by
    have h0 : LocalizedModule.mk a (1 : P.primeCompl) = 0 := hinj
      (by rw [LocalizedModule.map_mk, LinearMap.mem_ker.mp ha, LocalizedModule.zero_mk, map_zero])
    rw [← LocalizedModule.zero_mk (1 : P.primeCompl)] at h0
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h0
    exact ⟨u, Subtype.ext (by simpa [Submonoid.smul_def, one_smul] using hu)⟩
  choose u hu using hall
  let t : P.primeCompl := ∏ x ∈ S, u x
  intro hle
  refine t.2 (hle (Module.mem_annihilator.mpr fun h ↦ ?_))
  have hmem : h ∈ Submodule.span R (S : Set (LinearMap.ker f)) := hS.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (fun x hx ↦ ?_) (smul_zero _)
    (fun x y _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [smul_comm, hx, smul_zero]) hmem
  have hprod : (t : R) = ((∏ y ∈ S.erase x, u y : P.primeCompl) : R) * (u x : R) := by
    rw [← Submonoid.coe_mul, Finset.prod_erase_mul S u hx]
  rw [hprod, mul_smul, hu x, smul_zero]

/-- **Global exactness of the Eagon–Northcott complex.** Let `R` be a Noetherian Cohen–Macaulay
ring and `M` an `r × n` matrix over `R` with `r ≤ n`. If the ideal `I_r(M)` of `r × r` minors
of `M` achieves the maximal height `n - r + 1 ≤ ht(I_r(M))`, then the Eagon–Northcott complex
`E_•(M)` is globally exact at all positive degrees (forming a finite free resolution of
`R ⧸ I_r(M)` of length `n - r + 1`). -/
theorem eagonNorthcott_exact {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]
    {r n : ℕ} (hrn : r ≤ n) (M : Matrix (Fin r) (Fin n) R)
    (hht : ((n - r + 1 : ℕ) : ℕ∞) ≤ ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).height) :
    Function.Injective (enDiff M (n - r)) ∧
      ∀ k : Fin (n - r), Function.Exact (enDiff M (k.1 + 1)) (enDiff M k.1) := by
  let I := (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r
  let Jtop : Ideal R := Module.annihilator R (LinearMap.ker (enDiff M (n - r)))
  let Jmid : Fin (n - r) → Ideal R := fun k ↦
    Module.annihilator R (LinearMap.ker (enDiff M k.1) ⧸
      (LinearMap.range (enDiff M (k.1 + 1))).comap (LinearMap.ker (enDiff M k.1)).subtype)
  let J : Ideal R := Jtop ⊓ ⨅ k : Fin (n - r), Jmid k
  have hJ_top : J = ⊤ := by
    by_contra hJne
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hJne
    have : P.IsPrime := hP.1.1
    let Rp := Localization.AtPrime P
    let f := algebraMap R Rp
    let Mp := M.map f
    have hnot_exact_P : ¬ ((∀ k : ℕ,
        Function.Exact (LocalizedModule.map P.primeCompl (enDiff M (k + 1)))
          (LocalizedModule.map P.primeCompl (enDiff M k))) ∧
        Function.Injective (LocalizedModule.map P.primeCompl (enDiff M (n - r)))) := by
      rintro ⟨hexP, hinjP⟩
      have h1 : ¬ Jtop ≤ P :=
        exists_mem_annihilator_of_localizedModule_injective (enDiff M (n - r)) hinjP
      have h2 : ∀ k : Fin (n - r), ¬ Jmid k ≤ P := fun k ↦
        exists_mem_annihilator_of_localizedModule_exact (enDiff M (k.1 + 1)) (enDiff M k.1)
          (hexP k.1)
      have ⟨t0, ht0J, ht0P⟩ := IsConcreteLE.not_le_iff_exists.mp h1
      choose tk htkJ htkP using fun k ↦ IsConcreteLE.not_le_iff_exists.mp (h2 k)
      have hprod_mem : t0 * ∏ k : Fin (n - r), tk k ∈ J := by
        refine Ideal.mem_inf.mpr ⟨Jtop.mul_mem_right _ ht0J, Ideal.mem_iInf.mpr fun k ↦ ?_⟩
        rw [← Finset.mul_prod_erase Finset.univ tk (Finset.mem_univ k), ← mul_assoc]
        exact (Jmid k).mul_mem_right _ ((Jmid k).mul_mem_left t0 (htkJ k))
      have hprod_notP : t0 * ∏ k : Fin (n - r), tk k ∉ P :=
        P.primeCompl.mul_mem ht0P (P.primeCompl.prod_mem fun k _ ↦ htkP k)
      exact hprod_notP (hP.1.2 hprod_mem)
    have hIP : I ≤ P := by
      by_contra hnotIP
      obtain ⟨hex, hinj⟩ := en_exact_of_not_minorsIdeal_le_prime M P hnotIP
      exact hnot_exact_P ⟨fun k ↦ (exact_localizedModule_enDiff_iff P.primeCompl M k).mpr (hex k),
        (injective_localizedModule_enDiff_iff P.primeCompl M (n - r)).mpr (hinj hrn)⟩
    have hdepRp : ((n - r + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of Rp Rp) := by
      have h1 := (TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization P).depth_eq
      rw [Module.supportDim_self_eq_ringKrullDim,
        IsLocalization.AtPrime.ringKrullDim_eq_height P Rp] at h1
      have hdep_eq : IsLocalRing.depth (ModuleCat.of Rp Rp) = P.height := WithBot.coe_injective h1
      rw [hdep_eq]; exact hht.trans (Ideal.height_mono hIP)
    have hloc : ∀ (Q : Ideal Rp) [Q.IsPrime], Q ≠ IsLocalRing.maximalIdeal Rp →
        (∀ k : ℕ, Function.Exact (LocalizedModule.map Q.primeCompl (enDiff Mp (k + 1)))
            (LocalizedModule.map Q.primeCompl (enDiff Mp k))) ∧
          Function.Injective (LocalizedModule.map Q.primeCompl (enDiff Mp (n - r))) := by
      intro Q _ hQne
      have hqlt : Q.comap f < P := comap_lt_of_lt_maximalIdeal P Q hQne
      have hnotJ : ¬ J ≤ Q.comap f := fun hle' ↦
        (not_le_of_gt hqlt) (hP.2 ⟨Ideal.IsPrime.comap f, hle'⟩ hqlt.le)
      have hq_not_top : ¬ Jtop ≤ Q.comap f := fun h ↦ hnotJ (inf_le_left.trans h)
      have hq_not_mid : ∀ k : Fin (n - r), ¬ Jmid k ≤ Q.comap f := fun k h ↦
        hnotJ (inf_le_right.trans ((iInf_le _ k).trans h))
      have : (Q.comap f).IsPrime := Ideal.IsPrime.comap f
      let eQ : Localization.AtPrime (Q.comap f) ≃ₐ[R] Localization.AtPrime Q :=
        IsLocalization.localizationLocalizationAtPrimeIsoLocalization P.primeCompl Q
      let Rq := Localization.AtPrime (Q.comap f)
      have hMq_eq : (M.map (algebraMap R Rq)).map eQ.toRingHom =
          Mp.map (algebraMap Rp (Localization.AtPrime Q)) := by
        ext i j; simp only [Mp, f, Matrix.map_apply]
        exact eQ.commutes (M i j)
      have hex_q : ∀ k : Fin (n - r), Function.Exact
          (enDiff (M.map (algebraMap R Rq)) (k.1 + 1)) (enDiff (M.map (algebraMap R Rq)) k.1) :=
        fun k ↦ (exact_localizedModule_enDiff_iff (Q.comap f).primeCompl M k.1).mp
          (exact_localizedModule_of_not_annihilator_le _ _
            (enDiff_comp_enDiff M k.1) (hq_not_mid k))
      have hinj_q : Function.Injective (enDiff (M.map (algebraMap R Rq)) (n - r)) :=
        (injective_localizedModule_enDiff_iff (Q.comap f).primeCompl M (n - r)).mp
          (injective_localizedModule_of_not_annihilator_le _ hq_not_top)
      have hEmpty_gt : ∀ k : ℕ, n - r < k → IsEmpty (ENIndex r n (k + 1)) := fun k hk ↦ ⟨fun p ↦ by
        have hle := Finset.card_le_univ p.1.1; rw [Fintype.card_fin] at hle; have := p.2.1; omega⟩
      have hex_q_all : ∀ k : ℕ, Function.Exact
          (enDiff (M.map (algebraMap R Rq)) (k + 1)) (enDiff (M.map (algebraMap R Rq)) k) := by
        intro k
        by_cases hk : k < n - r
        · exact hex_q ⟨k, hk⟩
        · by_cases heq : k = n - r
          · subst heq; intro y
            refine ⟨fun hy ↦ ⟨0, by
                rw [map_zero]; exact (hinj_q (hy.trans (map_zero _).symm)).symm⟩,
              fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff _ _) w⟩
          · intro y; have := hEmpty_gt k (by omega)
            exact ⟨fun _ ↦ ⟨0, funext fun p ↦ (IsEmpty.false p).elim⟩,
              fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff _ _) w⟩
      let eMap : ∀ k, ENModule Rq r n k ≃ ENModule (Localization.AtPrime Q) r n k
        | 0 => eQ.toEquiv
        | _ + 1 => Equiv.piCongrRight fun _ ↦ eQ.toEquiv
      have hcomm : ∀ k (v : ENModule Rq r n (k + 1)),
          eMap k (enDiff (M.map (algebraMap R Rq)) k v) =
            enDiff (Mp.map (algebraMap Rp (Localization.AtPrime Q))) k (eMap (k + 1) v) := by
        intro k v; rw [← hMq_eq]
        cases k with
        | zero =>
          change eQ (enDiffZero _ v) = enDiffZero _ (fun p ↦ eQ (v p))
          rw [enDiffZero_def, enDiffZero_def, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_mul]; congr 1
          exact RingHom.map_det eQ.toRingHom ((M.map (algebraMap R Rq)).submatrix id
            (p.1.1.orderEmbOfFin (by simpa using p.2.1)))
        | succ k' =>
          ext q; change eQ (enDiffSucc _ k' v q) = enDiffSucc _ k' (fun p ↦ eQ (v p)) q
          rw [enDiffSucc_def, enDiffSucc_def, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_mul]; congr 1
          simp only [enDiffCoeff_def, map_sum, apply_ite eQ, map_zero, map_mul, map_intCast,
            Matrix.map_apply]; rfl
      have hzero : ∀ k, eMap k 0 = 0 := fun k ↦ by
        cases k <;> [exact map_zero eQ; exact funext fun _ ↦ map_zero eQ]
      refine ⟨fun k ↦ (exact_localizedModule_enDiff_iff (S := Localization.AtPrime Q)
            Q.primeCompl Mp k).mpr fun y ↦ ?_,
        (injective_localizedModule_enDiff_iff (S := Localization.AtPrime Q)
            Q.primeCompl Mp (n - r)).mpr fun x y hxy ↦ ?_⟩
      · refine ⟨fun hy ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff _ k) w⟩
        obtain ⟨w, hw⟩ := (hex_q_all k ((eMap (k + 1)).symm y)).mp ((eMap k).injective (by
          rw [hcomm, Equiv.apply_symm_apply, hy, hzero]))
        exact ⟨eMap (k + 2) w, by rw [← hcomm, hw, Equiv.apply_symm_apply]⟩
      · exact (eMap (n - r + 1)).symm.injective (hinj_q ((eMap (n - r)).injective (by
          rw [hcomm, hcomm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy])))
    obtain ⟨hinjRp, hexRp⟩ := eagonNorthcott_exact_local Mp hdepRp hloc
    have hEmpty_gt : ∀ k : ℕ, n - r < k → IsEmpty (ENIndex r n (k + 1)) := fun k hk ↦ ⟨fun p ↦ by
      have hle := Finset.card_le_univ p.1.1; rw [Fintype.card_fin] at hle; have := p.2.1; omega⟩
    refine hnot_exact_P
      ⟨fun k ↦ (exact_localizedModule_enDiff_iff (S := Rp) P.primeCompl M k).mpr ?_,
        (injective_localizedModule_enDiff_iff (S := Rp) P.primeCompl M (n - r)).mpr hinjRp⟩
    by_cases hk : k < n - r
    · exact hexRp ⟨k, hk⟩
    · by_cases heq : k = n - r
      · subst heq; intro y
        refine ⟨fun hy ↦ ⟨0, by rw [map_zero]; exact (hinjRp (hy.trans (map_zero _).symm)).symm⟩,
          fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff _ _) w⟩
      · intro y; have := hEmpty_gt k (by omega)
        exact ⟨fun _ ↦ ⟨0, funext fun p ↦ (IsEmpty.false p).elim⟩,
          fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff _ _) w⟩
  have h1_mem : (1 : R) ∈ J := hJ_top.symm ▸ Submodule.mem_top
  refine ⟨(injective_iff_map_eq_zero (enDiff M (n - r))).mpr fun x hx ↦ ?_, fun k y ↦
    ⟨fun hy ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff M k.1) w⟩⟩
  · have h0 := Module.mem_annihilator.mp (Ideal.mem_inf.mp h1_mem).1 ⟨x, hx⟩
    simpa using congrArg Subtype.val h0
  · have h0 := Module.mem_annihilator.mp (Ideal.mem_iInf.mp (Ideal.mem_inf.mp h1_mem).2 k)
      (Submodule.Quotient.mk ⟨y, hy⟩)
    rw [one_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    exact h0

/-- **Height equality for maximal-height determinantal ideals.** Under the hypotheses of the
Eagon–Northcott theorem (`I_r(M) ≠ ⊤` and `n - r + 1 ≤ ht(I_r(M))`), the height equals
`n - r + 1`. -/
theorem height_minorsIdeal_eq {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]
    {r n : ℕ} (hrn : r ≤ n) (M : Matrix (Fin r) (Fin n) R)
    (hI : (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r ≠ ⊤)
    (hht : ((n - r + 1 : ℕ) : ℕ∞) ≤ ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).height) :
    ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).height = n - r + 1 := by
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hI
  exact le_antisymm ((Ideal.height_mono hP.1.2).trans
    (height_le_of_mem_minimalPrimes_minorsIdeal hrn M hP)) hht

/-- **Eagon–Northcott perfection theorem.** Over a Noetherian Cohen–Macaulay ring `R`, if the ideal
`I_r(M)` of `r × r` minors of an `r × n` matrix `M` (`r ≤ n`) is proper and has height at
least `n - r + 1`, then `I_r(M)` is a perfect ideal of grade and height `n - r + 1`. -/
theorem isPerfect_minorsIdeal {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]
    {r n : ℕ} (hrn : r ≤ n) (M : Matrix (Fin r) (Fin n) R)
    (hI : (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r ≠ ⊤)
    (hht : ((n - r + 1 : ℕ) : ℕ∞) ≤ ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).height) :
    ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).IsPerfect := by
  let I := (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r
  let s := n - r + 1
  obtain ⟨hinj, hex⟩ := eagonNorthcott_exact hrn M hht
  have hpd_le : projectiveDimension (ModuleCat.of R (R ⧸ I)) ≤ s := by
    have hpd' := projectiveDimension_quotient_le_of_exact_projective (R := R) (s := s)
      (F := fun i : Fin (s + 1) ↦ ENModule R r n i.1)
      (d := fun k : Fin s ↦ enDiff M k.1)
      (fun _ ↦ hinj) (fun k hk ↦ hex ⟨k, by omega⟩) (Nat.succ_pos _)
    have heq : LinearMap.range (enDiff M 0) = I := by rw [enDiff_zero, range_enDiffZero]
    exact (ModuleCat.projectiveDimension_eq_of_linearEquiv
      (M := ModuleCat.of R (R ⧸ I))
      (N := ModuleCat.of R (ENModule R r n 0 ⧸ LinearMap.range (enDiff M 0)))
      (Submodule.quotEquivOfEq _ _ heq.symm)).trans_le hpd'
  have hpd_ne : projectiveDimension (ModuleCat.of R (R ⧸ I)) ≠ ⊤ := fun htop ↦
    (ENat.natCast_ne_top s) (WithBot.coe_injective (top_le_iff.mp (htop ▸ hpd_le)))
  have hgr_eq : I.depth (ModuleCat.of R R) = s :=
    (TauCeti.Ring.IsCohenMacaulay.grade_eq_height I).trans (height_minorsIdeal_eq hrn M hI hht)
  have hgr_le : (I.depth (ModuleCat.of R R) : WithBot ℕ∞) ≤
      projectiveDimension (ModuleCat.of R (R ⧸ I)) :=
    Ideal.depth_self_le_projectiveDimension_quotient hI hpd_ne
  have hpd_eq : projectiveDimension (ModuleCat.of R (R ⧸ I)) = s :=
    le_antisymm hpd_le (by rwa [hgr_eq] at hgr_le)
  exact Ideal.isPerfect_iff.mpr ⟨hI, hpd_ne, by rw [hgr_eq, hpd_eq]; rfl⟩

/-- **Cohen–Macaulay quotient of a maximal-height determinantal ideal.** Under the hypotheses of
the Eagon–Northcott theorem, the quotient ring `R ⧸ I_r(M)` is Cohen–Macaulay. -/
theorem isCohenMacaulay_quotient_minorsIdeal {R : Type u} [CommRing R]
    [TauCeti.Ring.IsCohenMacaulay R] {r n : ℕ} (hrn : r ≤ n) (M : Matrix (Fin r) (Fin n) R)
    (hI : (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r ≠ ⊤)
    (hht : ((n - r + 1 : ℕ) : ℕ∞) ≤ ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).height) :
    TauCeti.Ring.IsCohenMacaulay (R ⧸ (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r) :=
  (isPerfect_minorsIdeal hrn M hI hht).isCohenMacaulay_quotient

/-- **Unmixedness of a maximal-height determinantal ideal.** Under the hypotheses of the
Eagon–Northcott theorem, `I_r(M)` is unmixed (every associated prime is minimal and has height
`n - r + 1`). -/
theorem isUnmixed_minorsIdeal {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]
    {r n : ℕ} (hrn : r ≤ n) (M : Matrix (Fin r) (Fin n) R)
    (hI : (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r ≠ ⊤)
    (hht : ((n - r + 1 : ℕ) : ℕ∞) ≤ ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).height) :
    ((LinearMap.range Mᵀ.mulVecLin).minorsIdeal r).IsUnmixed :=
  (isPerfect_minorsIdeal hrn M hI hht).isUnmixed

end MainTheorems

end Matrix

/-! ### Section 4: Serre `(R₁)` + Cohen–Macaulay ⇒ reduced and normal -/

section SerreBridge

/-- Every Noetherian Cohen–Macaulay ring satisfies Serre's condition `(S_k)` for all `k : ℕ`. -/
theorem TauCeti.Ring.IsCohenMacaulay.satisfiesSerreS {A : Type u} [CommRing A]
    [hCM : TauCeti.Ring.IsCohenMacaulay A] (k : ℕ) : Module.SatisfiesSerreS k A A :=
  (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hCM) k

/-- A Noetherian Cohen–Macaulay ring satisfying Serre's regularity condition `(R₁)` is reduced and
normal (every localization at a prime is an integrally closed domain). -/
theorem TauCeti.Ring.IsCohenMacaulay.isReduced_and_normal_of_satisfiesSerreR_one {A : Type u}
    [CommRing A] [TauCeti.Ring.IsCohenMacaulay A] (hR1 : Ring.SatisfiesSerreR 1 A) :
    IsReduced A ∧ ∀ (P : Ideal A) [P.IsPrime],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) :=
  ⟨TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mpr
      ⟨hR1.mono zero_le_one, TauCeti.Ring.IsCohenMacaulay.satisfiesSerreS 1⟩,
    TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two
      |>.mpr ⟨hR1, TauCeti.Ring.IsCohenMacaulay.satisfiesSerreS 2⟩⟩

/-- If `R ⧸ I` is a Noetherian Cohen–Macaulay ring satisfying Serre's condition `(R₁)`, then `I` is
a radical ideal (`I.IsRadical`, equivalently `I.radical = I`). -/
theorem Ideal.isRadical_of_isCohenMacaulay_quotient_of_satisfiesSerreR_one {R : Type u}
    [CommRing R] {I : Ideal R} [TauCeti.Ring.IsCohenMacaulay (R ⧸ I)]
    (hR1 : Ring.SatisfiesSerreR 1 (R ⧸ I)) : I.IsRadical :=
  (Ideal.isRadical_iff_quotient_reduced I).mpr
    (TauCeti.Ring.IsCohenMacaulay.isReduced_and_normal_of_satisfiesSerreR_one hR1).1

end SerreBridge

/-! ### Section 5: Concrete `2 × 3` determinantal witnesses -/

section Witnesses

private lemma height_eq_of_radical_eq {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I.radical = J) : I.height = J.height := by
  have hmin : I.minimalPrimes = J.minimalPrimes := by
    rw [← h]; ext P
    exact ⟨fun ⟨⟨hP, hIP⟩, hm⟩ ↦ ⟨⟨hP, hP.radical_le_iff.mpr hIP⟩,
        fun Q ⟨hQ, hIQ⟩ hQP ↦ hm ⟨hQ, hQ.radical_le_iff.mp hIQ⟩ hQP⟩,
      fun ⟨⟨hP, hIP⟩, hm⟩ ↦ ⟨⟨hP, hP.radical_le_iff.mp hIP⟩,
        fun Q ⟨hQ, hIQ⟩ hQP ↦ hm ⟨hQ, hQ.radical_le_iff.mpr hIQ⟩ hQP⟩⟩
  rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes, hmin]

private lemma orderEmbOfFin_pair_eq {a b : Fin 3} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin 3)).card = 2) :
    ({a, b} : Finset (Fin 3)).orderEmbOfFin hcard 0 = a ∧
      ({a, b} : Finset (Fin 3)).orderEmbOfFin hcard 1 = b := by
  have hm0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 3)) hcard 0
  have hm1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 3)) hcard 1
  have hlt :=
    (({a, b} : Finset (Fin 3)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hlt.ne
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt; exact absurd (lt_trans hlt hab) (lt_irrefl _)
  · exact absurd (h0.trans h1.symm) hlt.ne

private noncomputable def enWitnessMatPos :
    Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 2) ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then MvPolynomial.X 0
    else if i = 0 ∧ j = 1 then MvPolynomial.X 1
    else if i = 1 ∧ j = 1 then MvPolynomial.X 0
    else if i = 1 ∧ j = 2 then MvPolynomial.X 1
    else 0

/-- **Positive Eagon–Northcott witness.** Over `R = ℚ[X₀, X₁]`, the `2 × 3` matrix
`[[X₀, X₁, 0], [0, X₀, X₁]]` has `2`-minors ideal `(X₀², X₀ X₁, X₁²)` of maximal height
`2 = 3 - 2 + 1`, which is therefore perfect, unmixed, and defines a Cohen–Macaulay quotient. -/
theorem Matrix.eagonNorthcott_positive_witness_rat :
    ∃ M : Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 2) ℚ),
      M 0 0 = MvPolynomial.X 0 ∧ M 0 1 = MvPolynomial.X 1 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = MvPolynomial.X 0 ∧ M 1 2 = MvPolynomial.X 1 ∧
      (LinearMap.range M.transpose.mulVecLin).minorsIdeal 2 =
        Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
          MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) ∧
      ((LinearMap.range M.transpose.mulVecLin).minorsIdeal 2).height = 2 ∧
      ((LinearMap.range M.transpose.mulVecLin).minorsIdeal 2).IsPerfect ∧
      TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 2) ℚ ⧸ (LinearMap.range M.transpose.mulVecLin).minorsIdeal 2) ∧
      ((LinearMap.range M.transpose.mulVecLin).minorsIdeal 2).IsUnmixed := by
  let R := MvPolynomial (Fin 2) ℚ
  let M : Matrix (Fin 2) (Fin 3) R := enWitnessMatPos
  refine ⟨M, by simp [M, enWitnessMatPos], by simp [M, enWitnessMatPos],
    by simp [M, enWitnessMatPos], by simp [M, enWitnessMatPos], by simp [M, enWitnessMatPos],
    by simp [M, enWitnessMatPos], ?_⟩
  let I := (LinearMap.range M.transpose.mulVecLin).minorsIdeal 2
  let x0 : R := MvPolynomial.X 0; let x1 : R := MvPolynomial.X 1
  have hI_eq : I = Ideal.span {x0 ^ 2, x0 * x1, x1 ^ 2} := by
    rw [show I = LinearMap.range (Matrix.enDiffZero M) from (Matrix.range_enDiffZero M).symm]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; rw [Matrix.enDiffZero_def]
      refine Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ (v p) ?_
      let e := p.1.1.orderEmbOfFin (by simpa using p.2.1)
      have hlt : e 0 < e 1 := e.strictMono (by decide)
      have hdet : (M.submatrix id e).det =
          M 0 (e 0) * M 1 (e 1) - M 0 (e 1) * M 1 (e 0) := by
        simp [Matrix.det_fin_two, Matrix.submatrix_apply]
      rw [hdet]
      have h0 := (e 0).2; have h1 := (e 1).2
      have h01 : (e 0).1 < (e 1).1 := hlt
      rcases (show (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) ∨
          (e 0 = 1 ∧ e 1 = 2) by
        rcases Fin.eq_zero_or_eq_succ (e 0) with h | ⟨a, h⟩
        · rcases Fin.eq_zero_or_eq_succ (e 1) with h' | ⟨b, h'⟩
          · omega
          · fin_cases b <;> [exact Or.inl ⟨h, h'⟩; exact Or.inr (Or.inl ⟨h, h'⟩)]
        · fin_cases a
          · rcases Fin.eq_zero_or_eq_succ (e 1) with h' | ⟨b, h'⟩
            · omega
            · fin_cases b <;> [omega; exact Or.inr (Or.inr ⟨h, h'⟩)]
          · omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : M 0 (e 0) * M 1 (e 1) - M 0 (e 1) * M 1 (e 0) = x0 ^ 2 := by
          simp [M, enWitnessMatPos, ha, hb, x0, sq]
        rw [this]; exact Ideal.subset_span (by simp)
      · have : M 0 (e 0) * M 1 (e 1) - M 0 (e 1) * M 1 (e 0) = x0 * x1 := by
          simp [M, enWitnessMatPos, ha, hb, x0, x1]
        rw [this]; exact Ideal.subset_span (by simp)
      · have : M 0 (e 0) * M 1 (e 1) - M 0 (e 1) * M 1 (e 0) = x1 ^ 2 := by
          simp [M, enWitnessMatPos, ha, hb, x1, sq]
        rw [this]; exact Ideal.subset_span (by simp)
    · rw [Ideal.span_le]; intro g hg
      have hmem_det : ∀ (s : Finset (Fin 3)) (hs : s.card = 2),
          (M.submatrix id (s.orderEmbOfFin hs)).det ∈ LinearMap.range (Matrix.enDiffZero M) :=
        fun s hs ↦ ⟨Pi.single ⟨(s, 0), ⟨hs, by simp⟩⟩ 1, by simp [Matrix.enDiffZero_single]⟩
      rcases hg with rfl | rfl | rfl
      · have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
        convert hmem_det {0, 1} h01 using 1
        obtain ⟨he0, he1⟩ := orderEmbOfFin_pair_eq (by decide) h01
        simp [Matrix.det_fin_two, Matrix.submatrix_apply, he0, he1, M, enWitnessMatPos, x0, sq]
      · have h02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
        convert hmem_det {0, 2} h02 using 1
        obtain ⟨he0, he1⟩ := orderEmbOfFin_pair_eq (by decide) h02
        simp [Matrix.det_fin_two, Matrix.submatrix_apply, he0, he1, M, enWitnessMatPos, x0, x1]
      · have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
        convert hmem_det {1, 2} h12 using 1
        obtain ⟨he0, he1⟩ := orderEmbOfFin_pair_eq (by decide) h12
        simp [Matrix.det_fin_two, Matrix.submatrix_apply, he0, he1, M, enWitnessMatPos, x1, sq]
  let m₀ : Ideal R := Ideal.span {x0, x1}
  obtain ⟨hm₀_ne, _, hm₀_dep, _⟩ := MvPolynomial.isPerfect_span_X_zero_X_one_rat
  have hm₀_ht : m₀.height = 2 :=
    (TauCeti.Ring.IsCohenMacaulay.grade_eq_height m₀).symm.trans hm₀_dep
  have hm₀_prime : m₀.IsPrime := by
    have hker : RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℚ)) = m₀ := by
      apply le_antisymm
      · intro p hp; rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq] at hp
        rw [MvPolynomial.as_sum p]; refine Ideal.sum_mem _ fun d _ ↦ ?_
        by_cases hd0 : d = 0
        · subst hd0; simp [hp]
        · obtain ⟨i, hi⟩ : ∃ i : Fin 2, 0 < d i := by
            by_contra hall; push Not at hall
            exact hd0 (Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (hall i))
          have hfac : MvPolynomial.monomial d (p.coeff d) =
              MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d) *
                MvPolynomial.X i := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
              tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
          rw [hfac]; refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
          fin_cases i <;> simp [x0, x1]
      · rw [Ideal.span_le]; rintro _ (rfl | rfl) <;>
          exact RingHom.mem_ker.mpr (MvPolynomial.constantCoeff_X (R := ℚ) _)
    rw [← hker]; exact RingHom.ker_isPrime _
  have hrad : I.radical = m₀ := by
    apply le_antisymm
    · rw [hm₀_prime.radical_le_iff, hI_eq, Ideal.span_le]
      rintro g (rfl | rfl | rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [Ideal.span_le]; rintro g (rfl | rfl)
      · exact ⟨2, by rw [hI_eq]; exact Ideal.subset_span (by simp)⟩
      · exact ⟨2, by rw [hI_eq]; exact Ideal.subset_span (by simp)⟩
  have hI_ht : I.height = 2 := (height_eq_of_radical_eq hrad).trans hm₀_ht
  have hI_ne : I ≠ ⊤ := fun htop ↦ by
    rw [htop, Ideal.radical_top] at hrad; exact hm₀_ne hrad.symm
  have hI_ge : ((3 - 2 + 1 : ℕ) : ℕ∞) ≤ I.height := by rw [hI_ht]; rfl
  exact ⟨hI_eq, hI_ht, Matrix.isPerfect_minorsIdeal (by decide) M hI_ne hI_ge,
    Matrix.isCohenMacaulay_quotient_minorsIdeal (by decide) M hI_ne hI_ge,
    Matrix.isUnmixed_minorsIdeal (by decide) M hI_ne hI_ge⟩

private noncomputable def enWitnessMatNeg :
    Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 2) ℚ) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then MvPolynomial.X 0
    else if i = 1 ∧ j = 1 then MvPolynomial.X 0
    else 0

/-- **Negative (degenerate) Eagon–Northcott witness.** Over `R = ℚ[X₀, X₁]`, the `2 × 3` matrix
`[[X₀, 0, 0], [0, X₀, 0]]` has `2`-minors ideal `(X₀²)` of height `1 < 2 = 3 - 2 + 1`, showing
that the height hypothesis `n - r + 1 ≤ ht(I_r(M))` in the Eagon–Northcott theorem is nontrivial. -/
theorem Matrix.eagonNorthcott_negative_witness_rat :
    ∃ M : Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 2) ℚ),
      M 0 0 = MvPolynomial.X 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = MvPolynomial.X 0 ∧ M 1 2 = 0 ∧
      (LinearMap.range M.transpose.mulVecLin).minorsIdeal 2 =
        Ideal.span ({MvPolynomial.X 0 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) ∧
      ((LinearMap.range M.transpose.mulVecLin).minorsIdeal 2).height = 1 ∧
      ((LinearMap.range M.transpose.mulVecLin).minorsIdeal 2).height < (3 - 2 + 1 : ℕ) := by
  let R := MvPolynomial (Fin 2) ℚ
  let M : Matrix (Fin 2) (Fin 3) R := enWitnessMatNeg
  refine ⟨M, by simp [M, enWitnessMatNeg], by simp [M, enWitnessMatNeg],
    by simp [M, enWitnessMatNeg], by simp [M, enWitnessMatNeg], by simp [M, enWitnessMatNeg],
    by simp [M, enWitnessMatNeg], ?_⟩
  let I := (LinearMap.range M.transpose.mulVecLin).minorsIdeal 2
  let x0 : R := MvPolynomial.X 0
  have hI_eq : I = Ideal.span {x0 ^ 2} := by
    rw [show I = LinearMap.range (Matrix.enDiffZero M) from (Matrix.range_enDiffZero M).symm]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; rw [Matrix.enDiffZero_def]
      refine Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ (v p) ?_
      let e := p.1.1.orderEmbOfFin (by simpa using p.2.1)
      have h0 := (e 0).2; have h1 := (e 1).2
      have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
      have hdet : (M.submatrix id e).det = M 0 (e 0) * M 1 (e 1) - M 0 (e 1) * M 1 (e 0) := by
        simp [Matrix.det_fin_two, Matrix.submatrix_apply]
      rw [hdet]
      rcases (show (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) ∨
          (e 0 = 1 ∧ e 1 = 2) by
        rcases Fin.eq_zero_or_eq_succ (e 0) with h | ⟨a, h⟩
        · rcases Fin.eq_zero_or_eq_succ (e 1) with h' | ⟨b, h'⟩
          · omega
          · fin_cases b <;> [exact Or.inl ⟨h, h'⟩; exact Or.inr (Or.inl ⟨h, h'⟩)]
        · fin_cases a
          · rcases Fin.eq_zero_or_eq_succ (e 1) with h' | ⟨b, h'⟩
            · omega
            · fin_cases b <;> [omega; exact Or.inr (Or.inr ⟨h, h'⟩)]
          · omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : M 0 (e 0) * M 1 (e 1) - M 0 (e 1) * M 1 (e 0) = x0 ^ 2 := by
          simp [M, enWitnessMatNeg, ha, hb, x0, sq]
        rw [this]; exact Ideal.subset_span (by simp)
      · have : M 0 (e 0) * M 1 (e 1) - M 0 (e 1) * M 1 (e 0) = 0 := by
          simp [M, enWitnessMatNeg, ha, hb]
        rw [this]; exact Ideal.zero_mem _
      · have : M 0 (e 0) * M 1 (e 1) - M 0 (e 1) * M 1 (e 0) = 0 := by
          simp [M, enWitnessMatNeg, ha, hb]
        rw [this]; exact Ideal.zero_mem _
    · rw [Ideal.span_le]; rintro _ rfl
      have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      refine ⟨Pi.single ⟨({0, 1}, 0), ⟨h01, by simp⟩⟩ 1, ?_⟩
      obtain ⟨he0, he1⟩ := orderEmbOfFin_pair_eq (by decide) h01
      simp [Matrix.enDiffZero_single, Matrix.det_fin_two, Matrix.submatrix_apply, he0, he1,
        M, enWitnessMatNeg, x0, sq]
  have hx0_prime : (Ideal.span {x0}).IsPrime := by
    let φ : R →+* Polynomial ℚ :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i = 0 then 0 else Polynomial.X)
    have hker : RingHom.ker φ = Ideal.span {x0} := by
      apply le_antisymm
      · intro p hp; rw [RingHom.mem_ker] at hp
        rw [MvPolynomial.as_sum p]; refine Ideal.sum_mem _ fun d _ ↦ ?_
        by_cases hd0 : d 0 = 0
        · have hcoeff : p.coeff d = 0 := by
            have hc := congrArg (fun q : Polynomial ℚ ↦ q.coeff (d 1)) hp
            rw [Polynomial.coeff_zero] at hc
            change (Polynomial.lcoeff ℚ (d 1)) (MvPolynomial.eval₂ Polynomial.C
              (fun i : Fin 2 ↦ if i = 0 then 0 else Polynomial.X) p) = 0 at hc
            rw [MvPolynomial.eval₂_eq', map_sum] at hc
            change ∑ e ∈ p.support, (Polynomial.C (p.coeff e) * ∏ i : Fin 2,
              (if i = 0 then (0 : Polynomial ℚ) else Polynomial.X) ^ e i).coeff (d 1) = 0 at hc
            rw [Finset.sum_eq_single d] at hc
            · have hprod : ∏ i : Fin 2, (if i = 0 then (0 : Polynomial ℚ) else Polynomial.X) ^ d i =
                  Polynomial.X ^ d 1 := by
                rw [Fin.prod_univ_two]; simp [hd0]
              rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hc
              exact hc
            · intro e _ hne
              by_cases he0 : e 0 = 0
              · have h1ne : e 1 ≠ d 1 := fun h1 ↦ hne (Finsupp.ext fun i ↦ by
                  fin_cases i <;> [exact he0.trans hd0.symm; exact h1])
                have hprod : ∏ i : Fin 2, (if i = 0 then (0 : Polynomial ℚ) else Polynomial.X) ^
                    e i = Polynomial.X ^ e 1 := by
                  rw [Fin.prod_univ_two]; simp [he0]
                rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  ite_eq_right_iff.mpr fun h ↦ absurd h.symm h1ne, mul_zero]
              · have hprod : ∏ i : Fin 2, (if i = 0 then (0 : Polynomial ℚ) else Polynomial.X) ^
                    e i = 0 := by
                  rw [Fin.prod_univ_two]; simp [zero_pow he0]
                rw [hprod, mul_zero, Polynomial.coeff_zero]
            · intro hdnot; exfalso; exact hdnot (by simp_all)
          simp [hcoeff]
        · have hpos : 0 < d 0 := Nat.pos_of_ne_zero hd0
          have hfac : MvPolynomial.monomial d (p.coeff d) =
              MvPolynomial.monomial (d - Finsupp.single 0 1) (p.coeff d) * x0 := by
            rw [show x0 = MvPolynomial.X 0 from rfl, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, mul_one,
              tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)]
          rw [hfac]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [Ideal.span_le]; rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.X 0) = 0
        rw [MvPolynomial.eval₂_X]; rfl
    rw [← hker]; exact RingHom.ker_isPrime φ
  have hrad : I.radical = Ideal.span {x0} := by
    apply le_antisymm
    · rw [hx0_prime.radical_le_iff, hI_eq, Ideal.span_le]; rintro _ rfl
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le]; rintro _ rfl
      exact ⟨2, by rw [hI_eq]; exact Ideal.subset_span rfl⟩
  have hht1 : (Ideal.span {x0}).height = 1 := by
    have hreg : RingTheory.Sequence.IsRegular R [x0] :=
      ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff R x0).mpr
        (IsSMulRegular.of_ne_zero (MvPolynomial.X_ne_zero 0)),
        fun htop ↦ hx0_prime.ne_top (by
          rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at htop; exact htop.symm)⟩
    have hdep := Ideal.depth_ofList_eq_length_of_isRegular hreg
    rw [Ideal.ofList_singleton] at hdep
    exact (TauCeti.Ring.IsCohenMacaulay.grade_eq_height (Ideal.span {x0})).symm.trans hdep
  have hI_ht : I.height = 1 := (height_eq_of_radical_eq hrad).trans hht1
  exact ⟨hI_eq, hI_ht, by rw [hI_ht]; decide⟩

end Witnesses
