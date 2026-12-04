/-
Copyright (c) 2026 Formal Papers Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Project
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import PaperLib.RingTheory.FilteredAlgebra.Gabber.Completion
public import PaperLib.RingTheory.FilteredAlgebra.Gabber.Critical

import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Extended Rees Deformation for Gabber's Involutivity Theorem

This module provides the local-algebraic bridge from a `CentralDeformation A C` to
`LocalDeformation` and constructs the extended Rees central deformation associated to a weighted
filtration:

1. General helpers: `isNoetherianRing_of_nilpotent_quot` (a commutative ring `C` with a nilpotent
   element `u` whose quotient `C ⧸ (u)` is Noetherian is itself Noetherian) and
   `length_lt_top_and_pow_ann_of_minimalPrime` (every minimal prime `𝔭` of `Ann_C(N)` has finite
   positive localized length `ℓ` and satisfies `𝔪_𝔭^ℓ • N_𝔭 = 0`).
2. `CentralDeformation.toLocalDeformation`: packages the `s`-adic completion at a minimal prime `𝔭`
   violating coisotropicity into a `LocalDeformation` structure.
3. Extended Rees algebra `extReesSubalg`, quotient `extReesQuot`, central deformation
   `extReesDeformation`, and finitely generated extended Rees module `extReesMod` associated to
   weights `(p, q)` with `1 ≤ q` and `2 * q < p`.

## References

* O. Gabber, *The integrability of the characteristic variety*, Amer. J. Math. **103**
  (1981), no. 3, 445--468, Theorem I & §II (DOI: `10.2307/2374101`).
-/

public section

namespace PaperLib.Gabber

universe u

/-! ### 1. General Noetherian and Local-Length Helpers -/

/-- If `C` is a commutative ring, `u : C` satisfies `u ^ d = 0`, and `C ⧸ Ideal.span {u}` is
Noetherian, then `C` is Noetherian. -/
theorem isNoetherianRing_of_nilpotent_quot {C : Type u} [CommRing C] (u : C) {d : ℕ}
    (hud : u ^ d = 0) (hQ : IsNoetherianRing (C ⧸ Ideal.span {u})) : IsNoetherianRing C := by
  have hQ_mod : IsNoetherian C (C ⧸ Ideal.span {u}) := by
    refine ⟨fun N ↦ ?_⟩
    let N' : Submodule (C ⧸ Ideal.span {u}) (C ⧸ Ideal.span {u}) :=
      { carrier := N
        add_mem' := N.add_mem
        zero_mem' := N.zero_mem
        smul_mem' := fun c x hx ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          exact N.smul_mem r hx }
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian N'
    refine ⟨S, ?_⟩
    ext x
    have hx : x ∈ N ↔ x ∈ N' := Iff.rfl
    rw [hx, ← hS]
    constructor
    · intro h
      refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
        (fun a b _ _ ha hb ↦ add_mem ha hb) (fun r y _ hy ↦ ?_) h
      exact Submodule.smul_mem _ (Ideal.Quotient.mk _ r) hy
    · intro h
      refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
        (fun a b _ _ ha hb ↦ add_mem ha hb) (fun c y _ hy ↦ ?_) h
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact Submodule.smul_mem _ r hy
  have hpow : ∀ k : ℕ, IsNoetherian C (C ⧸ Ideal.span {u ^ k}) := by
    intro k; induction k with
    | zero =>
      have hsub : Subsingleton (C ⧸ Ideal.span {u ^ 0}) := by
        rw [pow_zero, Ideal.span_singleton_one]
        exact Ideal.Quotient.subsingleton_iff.mpr rfl
      exact inferInstance
    | succ k ih =>
      have hle : Ideal.span {u ^ (k + 1)} ≤ Ideal.span {u ^ k} := by
        rw [Ideal.span_singleton_le_span_singleton, pow_succ]
        exact dvd_mul_right _ _
      let π : (C ⧸ Ideal.span {u ^ (k + 1)}) →ₗ[C] (C ⧸ Ideal.span {u ^ k}) :=
        Submodule.factor hle
      have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
      let φ : (C ⧸ Ideal.span {u}) →ₗ[C] LinearMap.ker π :=
        Submodule.liftQ (Ideal.span {u})
          { toFun := fun r ↦ ⟨Ideal.Quotient.mk (Ideal.span {u ^ (k + 1)}) (u ^ k * r), by
              rw [LinearMap.mem_ker]
              change Ideal.Quotient.mk (Ideal.span {u ^ k}) (u ^ k * r) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)⟩
            map_add' := fun a b ↦ Subtype.ext (by
              change Ideal.Quotient.mk (Ideal.span {u ^ (k + 1)}) (u ^ k * (a + b)) =
                Ideal.Quotient.mk (Ideal.span {u ^ (k + 1)}) (u ^ k * a) +
                Ideal.Quotient.mk (Ideal.span {u ^ (k + 1)}) (u ^ k * b)
              rw [mul_add, map_add])
            map_smul' := fun r x ↦ Subtype.ext (by
              simp only [RingHom.id_apply, smul_eq_mul]
              change Ideal.Quotient.mk _ (u ^ k * (r * x)) =
                r • Ideal.Quotient.mk _ (u ^ k * x)
              rw [← mul_assoc, mul_comm (u ^ k) r, mul_assoc]
              rfl) }
          (by
            intro r hr
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            change Ideal.Quotient.mk (Ideal.span {u ^ (k + 1)}) (u ^ k * r) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            rw [Ideal.mem_span_singleton] at hr ⊢
            obtain ⟨c, rfl⟩ := hr
            exact ⟨c, by rw [pow_succ]; ring⟩)
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨x, hx⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [LinearMap.mem_ker] at hx
        change Ideal.Quotient.mk (Ideal.span {u ^ k}) r = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        exact ⟨Ideal.Quotient.mk _ c, Subtype.ext rfl⟩
      have hker_noeth : IsNoetherian C (LinearMap.ker π) :=
        isNoetherian_of_surjective φ (LinearMap.range_eq_top.mpr hφ_surj)
      have hquot_noeth : IsNoetherian C ((C ⧸ Ideal.span {u ^ (k + 1)}) ⧸ LinearMap.ker π) :=
        isNoetherian_of_linearEquiv (LinearMap.quotKerEquivOfSurjective π hπ_surj).symm
      exact (isNoetherian_iff_submodule_quotient (LinearMap.ker π)).mpr ⟨hker_noeth, hquot_noeth⟩
  have hd_noeth : IsNoetherian C (C ⧸ Ideal.span {u ^ d}) := hpow d
  rw [hud, Ideal.span_singleton_zero] at hd_noeth
  let e : (C ⧸ (⊥ : Ideal C)) ≃ₗ[C] C := Submodule.quotEquivOfEqBot ⊥ rfl
  exact isNoetherian_of_linearEquiv e

private theorem moduleFinite_localizedModule {C N : Type u} [CommRing C]
    [AddCommGroup N] [Module C N] [Module.Finite C N] (𝔭 : Ideal C) [𝔭.IsPrime] :
    Module.Finite (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl N) := by
  let R := Localization.AtPrime 𝔭
  let Np := LocalizedModule 𝔭.primeCompl N
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := C) (M := N)
  let img : Set Np := (fun x : N ↦ LocalizedModule.mk x (1 : 𝔭.primeCompl)) '' (S : Set N)
  have hspan_top : Submodule.span R img = ⊤ := by
    rw [eq_top_iff]
    intro y _
    induction y using LocalizedModule.induction_on with
    | h m s =>
      have hm : m ∈ Submodule.span C (S : Set N) := by rw [hS]; trivial
      have h1 : LocalizedModule.mk m (1 : 𝔭.primeCompl) ∈ Submodule.span R img := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · intro x hx
          exact Submodule.subset_span ⟨x, hx, rfl⟩
        · rw [LocalizedModule.zero_mk]; exact zero_mem _
        · intro a b _ _ ha hb
          have : LocalizedModule.mk (a + b) (1 : 𝔭.primeCompl) =
              LocalizedModule.mk a 1 + LocalizedModule.mk b 1 := by
            rw [LocalizedModule.mk_add_mk]; simp
          rw [this]; exact add_mem ha hb
        · intro c x _ hx
          have : LocalizedModule.mk (c • x) (1 : 𝔭.primeCompl) =
              algebraMap C R c • LocalizedModule.mk x 1 := by
            rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]
          rw [this]; exact Submodule.smul_mem _ _ hx
      have hms : LocalizedModule.mk m s =
          Localization.mk 1 s • LocalizedModule.mk m (1 : 𝔭.primeCompl) := by
        rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
      rw [hms]
      exact Submodule.smul_mem _ _ h1
  exact Module.Finite.of_fg_top (hspan_top ▸ Submodule.fg_span (S.finite_toSet.image _))

/-- For a Noetherian ring `C`, finitely generated `C`-module `N`, and minimal prime `𝔭` of
`Ann_C(N)`, the localization `N_𝔭` has finite positive length `ℓ : ℕ`, and `𝔪_𝔭^ℓ` kills `N_𝔭`. -/
theorem length_lt_top_and_pow_ann_of_minimalPrime {C N : Type u} [CommRing C]
    [IsNoetherianRing C] [AddCommGroup N] [Module C N] [Module.Finite C N]
    (𝔭 : Ideal C) (h𝔭 : 𝔭 ∈ (Module.annihilator C N).minimalPrimes) :
    have _ : 𝔭.IsPrime := h𝔭.1.1
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧
      Module.length (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl N) = ℓ ∧
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) ^ ℓ •
        (⊤ : Submodule (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl N)) = ⊥ := by
  have h𝔭_prime : 𝔭.IsPrime := h𝔭.1.1
  let R := Localization.AtPrime 𝔭
  let Np := LocalizedModule 𝔭.primeCompl N
  let 𝔪 := IsLocalRing.maximalIdeal R
  have _ : IsNoetherianRing R := IsLocalization.isNoetherianRing 𝔭.primeCompl R inferInstance
  have hfin_Np : Module.Finite R Np := moduleFinite_localizedModule 𝔭
  -- `Np` is nontrivial since `Ann_C(N) ≤ 𝔭` and `N` is finitely generated.
  have hnt : Nontrivial Np := by
    by_contra hnot
    have hsub : Subsingleton Np := not_nontrivial_iff_subsingleton.mp hnot
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := C) (M := N)
    have hkill : ∀ z ∈ S, ∃ s : 𝔭.primeCompl, s.1 • z = 0 := fun z _ ↦ by
      have h0 : LocalizedModule.mk z (1 : 𝔭.primeCompl) = LocalizedModule.mk 0 1 :=
        Subsingleton.elim _ _
      rw [LocalizedModule.mk_eq] at h0
      obtain ⟨s, hs⟩ := h0
      exact ⟨s, by simpa [Submonoid.smul_def] using hs⟩
    choose s hs using hkill
    let sprod : 𝔭.primeCompl := ∏ z ∈ S.attach, s z.1 z.2
    have hs_ann : sprod.1 ∈ Module.annihilator C N := by
      rw [Module.mem_annihilator]
      intro m
      have hm : m ∈ Submodule.span C (S : Set N) := by rw [hS]; trivial
      refine Submodule.span_induction (p := fun m _ ↦ sprod.1 • m = 0) ?_ ?_ ?_ ?_ hm
      · intro z hz
        obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun x : {x // x ∈ S} ↦ s x.1 x.2)
          (Finset.mem_attach S ⟨z, hz⟩)
        dsimp only [sprod]
        rw [ht, Submonoid.coe_mul, mul_comm, mul_smul, hs z hz, smul_zero]
      · exact smul_zero _
      · intro a b _ _ ha hb; rw [smul_add, ha, hb, add_zero]
      · intro c a _ ha; rw [smul_smul, mul_comm _ c, ← smul_smul, ha, smul_zero]
    exact sprod.2 (h𝔭.1.2 hs_ann)
  -- Every prime `Q` of `R` containing `Ann_R(Np)` equals `𝔪`.
  have hrad : (Module.annihilator R Np).radical = 𝔪 := by
    rw [Ideal.radical_eq_sInf]
    refine le_antisymm ?_ ?_
    · refine sInf_le ⟨?_, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
      intro r hr
      by_contra hrnot
      have hu : IsUnit r := (IsLocalRing.notMem_maximalIdeal).mp hrnot
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨x, hx⟩ := exists_ne (0 : Np)
      have h0 : (u : R) • x = 0 := Module.mem_annihilator.mp hr x
      have hx0 : x = 0 := by
        have := congrArg (fun z ↦ ((u⁻¹ : Units R) : R) • z) h0
        simpa [smul_smul] using this
      exact hx hx0
    · refine le_sInf ?_
      rintro Q ⟨hQ_ge, hQ_prime⟩
      have hcomap_prime : (Q.under C).IsPrime :=
        (IsLocalization.isPrime_iff_isPrime_disjoint 𝔭.primeCompl R Q).mp hQ_prime |>.1
      have hcomap_disj : Disjoint (𝔭.primeCompl : Set C) (Q.under C : Set C) :=
        (IsLocalization.isPrime_iff_isPrime_disjoint 𝔭.primeCompl R Q).mp hQ_prime |>.2
      have hcomap_le : Q.under C ≤ 𝔭 := fun r hr ↦ by
        by_contra hrnot
        exact Set.disjoint_left.mp hcomap_disj hrnot hr
      have hann_le : Module.annihilator C N ≤ Q.under C := fun r hr ↦ by
        apply hQ_ge
        rw [Module.mem_annihilator]
        intro y
        induction y using LocalizedModule.induction_on with
        | h m s =>
          rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul,
            Module.mem_annihilator.mp hr m, LocalizedModule.zero_mk]
      have hcomap_eq : Q.under C = 𝔭 :=
        le_antisymm hcomap_le (h𝔭.2 ⟨hcomap_prime, hann_le⟩ hcomap_le)
      have hQ_eq : Q = 𝔪 := by
        rw [← IsLocalization.map_under 𝔭.primeCompl R Q, hcomap_eq]
        exact (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 R)
      exact hQ_eq.ge
  -- Since `R` is Noetherian, `𝔪 ^ k ≤ Ann_R(Np)` for some `k`.
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hrad.ge
    (hrad.symm ▸ IsNoetherian.noetherian 𝔪)
  -- Any finitely generated `R`-module killed by `𝔪 ^ m` has finite length.
  have hfin_len : ∀ (m : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      𝔪 ^ m ≤ Module.annihilator R M → Module.length R M < ⊤ := by
    intro m; induction m with
    | zero =>
      intro M _ _ _ hm
      have hsub : Subsingleton M := by
        refine ⟨fun a b ↦ ?_⟩
        have h1 : (1 : R) ∈ Module.annihilator R M :=
          hm (by rw [pow_zero, Ideal.one_eq_top]; trivial)
        have ha := Module.mem_annihilator.mp h1 a
        have hb := Module.mem_annihilator.mp h1 b
        simp only [one_smul] at ha hb
        rw [ha, hb]
      rw [Module.length_eq_zero_iff.mpr hsub]
      exact ENat.natCast_lt_top 0
    | succ m ih =>
      intro M _ _ _ hm
      let N1 : Submodule R M := 𝔪 • ⊤
      have _ : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
      have _ : Module.Finite R N1 := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N1)
      have hN1_ann : 𝔪 ^ m ≤ Module.annihilator R N1 := by
        intro r hr
        rw [Module.mem_annihilator]
        rintro ⟨x, hx⟩
        apply Subtype.ext
        change r • x = 0
        refine Submodule.smul_induction_on (p := fun y ↦ r • y = 0) hx ?_ ?_
        · intro a ha y _
          rw [smul_smul]
          have hram : r * a ∈ 𝔪 ^ (m + 1) := by
            rw [pow_succ]; exact Ideal.mul_mem_mul hr ha
          exact Module.mem_annihilator.mp (hm hram) y
        · intro u v hu hv; rw [smul_add, hu, hv, add_zero]
      have hlen1 : Module.length R N1 < ⊤ := ih N1 hN1_ann
      -- `M ⧸ N1` is a finite-dimensional vector space over the residue field `R ⧸ 𝔪`.
      let κ := IsLocalRing.ResidueField R
      let Q := M ⧸ N1
      let liftκ : κ → R := fun c ↦ (IsLocalRing.residue_surjective c).choose
      have hliftκ : ∀ c : κ, IsLocalRing.residue R (liftκ c) = c := fun c ↦
        (IsLocalRing.residue_surjective c).choose_spec
      have hmk_smul_eq : ∀ (r : R) (x : M), r ∈ 𝔪 →
          r • (Submodule.Quotient.mk (p := N1) x : Q) = 0 := fun r x hr ↦ by
        change Submodule.Quotient.mk (p := N1) (r • x) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul hr trivial
      let _ : Module κ Q :=
        { smul := fun c q ↦ liftκ c • q
          one_smul := fun q ↦ by
            have h1 : liftκ 1 - 1 ∈ 𝔪 := by
              rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, hliftκ 1, sub_self]
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N1 q
            change liftκ 1 • (Submodule.Quotient.mk x : Q) = Submodule.Quotient.mk x
            rw [← sub_eq_zero]
            have hsub : liftκ 1 • (Submodule.Quotient.mk x : Q) - Submodule.Quotient.mk x =
                (liftκ 1 - 1) • (Submodule.Quotient.mk x : Q) := by rw [sub_smul, one_smul]
            rw [hsub]; exact hmk_smul_eq _ x h1
          mul_smul := fun c₁ c₂ q ↦ by
            have hdiff : liftκ (c₁ * c₂) - liftκ c₁ * liftκ c₂ ∈ 𝔪 := by
              rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, hliftκ, hliftκ, hliftκ,
                sub_self]
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N1 q
            change liftκ (c₁ * c₂) • (Submodule.Quotient.mk x : Q) =
              liftκ c₁ • (liftκ c₂ • (Submodule.Quotient.mk x : Q))
            rw [← sub_eq_zero, ← mul_smul, ← sub_smul]
            exact hmk_smul_eq _ x hdiff
          smul_zero := fun c ↦ smul_zero (liftκ c)
          smul_add := fun c q₁ q₂ ↦ smul_add (liftκ c) q₁ q₂
          add_smul := fun c₁ c₂ q ↦ by
            have hdiff : liftκ (c₁ + c₂) - (liftκ c₁ + liftκ c₂) ∈ 𝔪 := by
              rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_add, hliftκ, hliftκ, hliftκ,
                sub_self]
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N1 q
            change liftκ (c₁ + c₂) • (Submodule.Quotient.mk x : Q) =
              liftκ c₁ • (Submodule.Quotient.mk x : Q) + liftκ c₂ • (Submodule.Quotient.mk x : Q)
            rw [← sub_eq_zero, ← add_smul, ← sub_smul]
            exact hmk_smul_eq _ x hdiff
          zero_smul := fun q ↦ by
            have h0 : liftκ 0 ∈ 𝔪 := by
              rw [← IsLocalRing.residue_eq_zero_iff]; exact hliftκ 0
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N1 q
            exact hmk_smul_eq _ x h0 }
      have hsmul_res : ∀ (r : R) (q : Q), IsLocalRing.residue R r • q = r • q := fun r q ↦ by
        have hdiff : liftκ (IsLocalRing.residue R r) - r ∈ 𝔪 := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hliftκ, sub_self]
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N1 q
        change liftκ (IsLocalRing.residue R r) • (Submodule.Quotient.mk x : Q) =
          r • (Submodule.Quotient.mk x : Q)
        rw [← sub_eq_zero, ← sub_smul]
        exact hmk_smul_eq _ x hdiff
      have _ : Module.Finite κ Q := by
        obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
        let imgQ : Set Q := (Submodule.Quotient.mk (p := N1)) '' (S : Set M)
        have hspanQ : Submodule.span κ imgQ = ⊤ := by
          rw [eq_top_iff]
          intro q _
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N1 q
          have hx : x ∈ Submodule.span R (S : Set M) := by rw [hS]; trivial
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · intro y hy; exact Submodule.subset_span ⟨y, hy, rfl⟩
          · exact zero_mem _
          · intro a b _ _ ha hb; rw [Submodule.Quotient.mk_add]; exact add_mem ha hb
          · intro r y _ hy
            rw [Submodule.Quotient.mk_smul, ← hsmul_res r]
            exact Submodule.smul_mem _ _ hy
        exact Module.Finite.of_fg_top (hspanQ ▸ Submodule.fg_span (S.finite_toSet.image _))
      have hlenQ_eq : Module.length R Q = Module.length κ Q := by
        have _ : RingHomSurjective (IsLocalRing.residue R) := ⟨IsLocalRing.residue_surjective⟩
        let idS : Q →ₛₗ[IsLocalRing.residue R] Q :=
          { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun r q ↦ (hsmul_res r q).symm }
        rw [Module.length, Module.length, WithBot.unbot_inj]
        exact Order.krullDim_eq_of_orderIso
          (Submodule.orderIsoMapComapOfBijective idS Function.bijective_id)
      have hlenQ : Module.length R Q < ⊤ := by
        rw [hlenQ_eq, Module.length_eq_finrank κ Q]
        exact ENat.natCast_lt_top _
      have hadd := Module.length_eq_add_of_exact N1.subtype N1.mkQ
        N1.injective_subtype (Submodule.mkQ_surjective N1) (LinearMap.exact_subtype_mkQ N1)
      rw [hadd]
      exact WithTop.add_lt_top.mpr ⟨hlen1, hlenQ⟩
  have hlen_lt : Module.length R Np < ⊤ := hfin_len k Np hk
  lift Module.length R Np to ℕ using hlen_lt.ne with ℓ hℓ
  have hℓ_pos : 1 ≤ ℓ := by
    have hpos : (0 : ℕ∞) < (ℓ : ℕ∞) := by rw [hℓ]; exact Module.length_pos
    exact_mod_cast hpos
  -- Show `𝔪 ^ ℓ • ⊤ = ⊥` via length drop + Nakayama.
  have hpow_bot : 𝔪 ^ ℓ • (⊤ : Submodule R Np) = ⊥ := by
    have _ : IsNoetherian R Np := isNoetherian_of_isNoetherianRing_of_finite R Np
    let V : ℕ → Submodule R Np := fun n ↦ 𝔪 ^ n • ⊤
    have hanti : ∀ n, V (n + 1) ≤ V n := fun n ↦ by
      dsimp only [V]
      rw [pow_succ', Submodule.mul_smul]
      exact Submodule.smul_le_right
    have hnak : ∀ n, V (n + 1) = V n → V n = ⊥ := fun n hEq ↦ by
      have hle : V n ≤ 𝔪 • V n := le_of_eq <| by
        calc V n = V (n + 1) := hEq.symm
          _ = 𝔪 • V n := by dsimp only [V]; rw [pow_succ', Submodule.mul_smul]
      have hjac : 𝔪 ≤ Ring.jacobson R := by
        rw [Ring.jacobson_eq_sInf_isMaximal]
        exact le_sInf fun J hJ ↦ (IsLocalRing.eq_maximalIdeal hJ).ge
      exact Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 (V n)
        (IsNoetherian.noetherian (V n)) hle hjac
    have hdrop : ∀ n, V n = ⊥ ∨ Module.length R (V n) + (n : ℕ∞) ≤ (ℓ : ℕ∞) := by
      intro n; induction n with
      | zero =>
        right
        have hV0 : V 0 = ⊤ := by dsimp only [V]; simp
        rw [hV0, Nat.cast_zero, add_zero, (Submodule.topEquiv (R := R) (M := Np)).length_eq]
        exact hℓ.ge
      | succ n ih =>
        rcases ih with hbot | hle
        · left; exact eq_bot_iff.mpr ((hanti n).trans hbot.le)
        · by_cases hEq : V (n + 1) = V n
          · left; rw [hEq]; exact hnak n hEq
          · right
            let incl : V (n + 1) →ₗ[R] V n := Submodule.inclusion (hanti n)
            have hincl_inj : Function.Injective incl := Submodule.inclusion_injective (hanti n)
            let Qn := V n ⧸ LinearMap.range incl
            have hadd := Module.length_eq_add_of_exact incl (LinearMap.range incl).mkQ
              hincl_inj (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range incl)
            have hQn_nt : Nontrivial Qn := by
              have hne : LinearMap.range incl ≠ ⊤ := by
                intro htop
                apply hEq
                refine le_antisymm (hanti n) fun x hx ↦ ?_
                have : (⟨x, hx⟩ : V n) ∈ LinearMap.range incl := htop ▸ trivial
                obtain ⟨⟨y, hy⟩, hyx⟩ := this
                have hyx' : y = x := congrArg Subtype.val hyx
                exact hyx' ▸ hy
              exact Submodule.Quotient.nontrivial_iff.mpr hne
            have hQn_ge1 : (1 : ℕ∞) ≤ Module.length R Qn :=
              Order.one_le_iff_pos.mpr Module.length_pos
            have hsum : Module.length R (V (n + 1)) + 1 ≤ Module.length R (V n) := by
              rw [hadd]; exact add_le_add le_rfl hQn_ge1
            calc Module.length R (V (n + 1)) + ((n + 1 : ℕ) : ℕ∞)
                = (Module.length R (V (n + 1)) + 1) + (n : ℕ∞) := by push_cast; ring
              _ ≤ Module.length R (V n) + (n : ℕ∞) := add_le_add hsum le_rfl
              _ ≤ (ℓ : ℕ∞) := hle
    rcases hdrop ℓ with hbot | hle
    · exact hbot
    · have hlen0 : Module.length R (V ℓ) = 0 := by
        by_contra hne0
        have hpos : (1 : ℕ∞) ≤ Module.length R (V ℓ) :=
          Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
        have h1 : (1 : ℕ∞) + (ℓ : ℕ∞) ≤ (ℓ : ℕ∞) := (add_le_add hpos le_rfl).trans hle
        have h2 : ((1 + ℓ : ℕ) : ℕ∞) ≤ (ℓ : ℕ∞) := by simpa [Nat.cast_add] using h1
        have h3 : 1 + ℓ ≤ ℓ := by exact_mod_cast h2
        omega
      have hsub : Subsingleton (V ℓ) := Module.length_eq_zero_iff.mp hlen0
      rw [eq_bot_iff]
      intro x hx
      exact (Submodule.mem_bot R).mpr
        (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : V ℓ) 0))
  exact ⟨ℓ, hℓ_pos, hℓ.symm, hpow_bot⟩

/-! ### 2. Constructing `LocalDeformation` from `CentralDeformation` + `Completion` -/

namespace CentralDeformation

/-- Package the `s`-adic completion of `(D, M)` at a minimal prime `𝔭` violating coisotropicity
into a `LocalDeformation` structure with `L.ℓ = ℓ`. -/
noncomputable def toLocalDeformation {A C M : Type u} [Ring A] [Algebra ℚ A] [CommRing C]
    [IsNoetherianRing C] (D : CentralDeformation A C)
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hsM : ∀ m : M, D.s • m = 0 → m = 0)
    (𝔭 : Ideal C) (h𝔭 : 𝔭 ∈ (Module.annihilator C (D.ModTrunc M 0)).minimalPrimes)
    {ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ)
    (hℓ_eq : have _ : 𝔭.IsPrime := h𝔭.1.1
      Module.length (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0)) = ℓ)
    (hpow_bot : have _ : 𝔭.IsPrime := h𝔭.1.1
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) ^ ℓ •
        (⊤ : Submodule (Localization.AtPrime 𝔭)
          (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0))) = ⊥)
    {x y : C} (hx : x ∈ 𝔭) (hy : y ∈ 𝔭) (hxy : D.bracket x y ∉ 𝔭) :
    LocalDeformation.{u} :=
  have _ : 𝔭.IsPrime := h𝔭.1.1
  let R := D.Completion 𝔭
  let Cp := Localization.AtPrime 𝔭
  let κ := IsLocalRing.ResidueField Cp
  let ρ : R →+* κ := (IsLocalRing.residue Cp).comp (D.completionToLoc 𝔭)
  have _ : IsNoetherianRing Cp := IsLocalization.isNoetherianRing 𝔭.primeCompl Cp inferInstance
  have hchar : CharZero κ :=
    ⟨fun m n h ↦ Nat.cast_injective <|
      (ρ.comp (algebraMap ℚ R)).injective (by simpa using h)⟩
  have hρ_surj : Function.Surjective ρ :=
    (IsLocalRing.residue_surjective).comp (D.completionToLoc_surj 𝔭)
  have hρ_s : ρ (D.completionS 𝔭) = 0 := by
    change IsLocalRing.residue Cp (D.completionToLoc 𝔭 (D.completionS 𝔭)) = 0
    have hs0 : D.completionToLoc 𝔭 (D.completionS 𝔭) = 0 :=
      (D.ker_completionToLoc 𝔭 _).mpr ⟨1, (mul_one _).symm⟩
    rw [hs0, map_zero]
  let fg_m := IsNoetherian.noetherian (IsLocalRing.maximalIdeal Cp)
  let S : Finset Cp := fg_m.choose
  have hS : Ideal.span (S : Set Cp) = IsLocalRing.maximalIdeal Cp := fg_m.choose_spec
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let gen : Fin S.card → R := fun i ↦ (D.completionToLoc_surj 𝔭 (eS i).1).choose
  have hgen_toLoc : ∀ i, D.completionToLoc 𝔭 (gen i) = (eS i).1 := fun i ↦
    (D.completionToLoc_surj 𝔭 (eS i).1).choose_spec
  have hgen_mem : ∀ i, ρ (gen i) = 0 := fun i ↦ by
    change IsLocalRing.residue Cp (D.completionToLoc 𝔭 (gen i)) = 0
    rw [hgen_toLoc i, IsLocalRing.residue_eq_zero_iff, ← hS]
    exact Ideal.subset_span (eS i).2
  have hgen_span : ∀ r : R, ρ r = 0 →
      ∃ (c : Fin S.card → R) (w : R), r = (∑ i, c i * gen i) + D.completionS 𝔭 * w := by
    intro r hr
    have hmem : D.completionToLoc 𝔭 r ∈ Submodule.span Cp (S : Set Cp) := by
      change D.completionToLoc 𝔭 r ∈ Ideal.span (S : Set Cp)
      rw [hS, ← IsLocalRing.residue_eq_zero_iff]; exact hr
    rw [Submodule.mem_span_finset] at hmem
    obtain ⟨f, _, hf⟩ := hmem
    let c : Fin S.card → R := fun i ↦ (D.completionToLoc_surj 𝔭 (f (eS i).1)).choose
    have hc : ∀ i, D.completionToLoc 𝔭 (c i) = f (eS i).1 := fun i ↦
      (D.completionToLoc_surj 𝔭 (f (eS i).1)).choose_spec
    have hdiff : D.completionToLoc 𝔭 (r - ∑ i, c i * gen i) = 0 := by
      rw [map_sub, map_sum, ← hf]
      simp_rw [map_mul, hc, hgen_toLoc]
      have hsum : ∑ i : Fin S.card, f (eS i).1 * (eS i).1 = ∑ g ∈ S, f g • g := by
        rw [← Finset.sum_attach S (fun g ↦ f g • g)]
        exact Fintype.sum_equiv eS _ _ fun i ↦ rfl
      rw [hsum, sub_self]
    obtain ⟨w, hw⟩ := (D.ker_completionToLoc 𝔭 _).mp hdiff
    exact ⟨c, w, eq_add_of_sub_eq' hw⟩
  have _ : Module.Finite C (D.ModTrunc M 0) := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := A) (M := M)
    refine Module.Finite.of_fg_top ?_
    have hspan : Submodule.span C (D.mkModTrunc M 0 '' (T : Set M)) = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨u, rfl⟩ := D.mkModTrunc_surj (M := M) 0 y
      have hu : u ∈ Submodule.span A (T : Set M) := by rw [hT]; trivial
      obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hu
      rw [← hc, map_sum]
      refine sum_mem fun t ht ↦ ?_
      rw [← D.modTruncZero_smul_C]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
    exact hspan ▸ Submodule.fg_span (T.finite_toSet.image _)
  have hfin_loc : Module.Finite Cp (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0)) :=
    moduleFinite_localizedModule 𝔭
  have hfin_MC : Module.Finite R (D.ModCompletion 𝔭 M) :=
    D.moduleFinite_modCompletion 𝔭 hsM hfin_loc
  have hlen_eq' : Module.length R
      (D.ModCompletion 𝔭 M ⧸
        centralSmulSubmodule R (D.completionS 𝔭) (D.completionS_central 𝔭)
          (D.ModCompletion 𝔭 M)) = ℓ := by
    have heq_sub : centralSmulSubmodule R (D.completionS 𝔭) (D.completionS_central 𝔭)
        (D.ModCompletion 𝔭 M) = D.completionSSubmodule 𝔭 (M := M) := by
      ext m; rw [mem_centralSmulSubmodule_iff, D.mem_completionSSubmodule_iff]
    rw [heq_sub, D.length_modCompletion_quot_s 𝔭 hsM, hℓ_eq]
  have hI1_pow : ∀ (f : Fin ℓ → R), (∀ i, ρ (f i) = 0) →
      ∀ m : D.ModCompletion 𝔭 M, ∃ m' : D.ModCompletion 𝔭 M,
        (List.ofFn f).prod • m = D.completionS 𝔭 • m' := by
    intro f hf m
    rw [← D.ker_modCompletionToLoc 𝔭 hsM, D.modCompletionToLoc_smul]
    have hprod_mem : D.completionToLoc 𝔭 (List.ofFn f).prod ∈
        (IsLocalRing.maximalIdeal Cp) ^ ℓ := by
      have hind : ∀ (k : ℕ) (g : Fin k → R), (∀ i, ρ (g i) = 0) →
          D.completionToLoc 𝔭 (List.ofFn g).prod ∈ (IsLocalRing.maximalIdeal Cp) ^ k := by
        intro k; induction k with
        | zero => intro g _; simp
        | succ k ih =>
          intro g hg
          rw [List.ofFn_succ, List.prod_cons, map_mul, pow_succ']
          have h0 : D.completionToLoc 𝔭 (g 0) ∈ IsLocalRing.maximalIdeal Cp :=
            (IsLocalRing.residue_eq_zero_iff _).mp (hg 0)
          exact Ideal.mul_mem_mul h0 (ih _ fun i ↦ hg i.succ)
      exact hind ℓ f hf
    have hmem : D.completionToLoc 𝔭 (List.ofFn f).prod • D.modCompletionToLoc 𝔭 m ∈
        (⊥ : Submodule Cp (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0))) := by
      rw [← hpow_bot]
      exact Submodule.smul_mem_smul hprod_mem trivial
    exact (Submodule.mem_bot _).mp hmem
  let a0 : A := (D.π_surj x).choose
  let b0 : A := (D.π_surj y).choose
  have ha0 : D.π a0 = x := (D.π_surj x).choose_spec
  have hb0 : D.π b0 = y := (D.π_surj y).choose_spec
  let c0 : A := D.commDiv a0 b0
  have hcomm_abc : a0 * b0 - b0 * a0 = D.s * c0 := (D.s_mul_commDiv a0 b0).symm
  have hc0 : D.π c0 = D.bracket x y := by
    rw [← ha0, ← hb0, D.bracket_π a0 b0 c0 hcomm_abc]
  { R := R
    instRing := inferInstance
    instAlgRat := inferInstance
    s := D.completionS 𝔭
    s_central := D.completionS_central 𝔭
    s_reg := D.completion_s_regular 𝔭
    κ := κ
    instField := inferInstance
    instCharZero := hchar
    ρ := ρ
    ρ_surj := hρ_surj
    ρ_s := hρ_s
    comm_mem_s := D.completion_commutator_mem_s 𝔭
    numGen := S.card
    gen := gen
    gen_mem := hgen_mem
    gen_span := hgen_span
    M := D.ModCompletion 𝔭 M
    instAddCommGroup := inferInstance
    instModule := inferInstance
    instFinite := hfin_MC
    s_reg_M := D.modCompletion_s_regular 𝔭 hsM
    ℓ := ℓ
    ℓ_pos := hℓ_pos
    length_quot_s := hlen_eq'
    I1_pow_smul := hI1_pow
    a := D.toCompletion 𝔭 a0
    b := D.toCompletion 𝔭 b0
    c := D.toCompletion 𝔭 c0
    ρ_a := by
      change IsLocalRing.residue Cp (D.completionToLoc 𝔭 (D.toCompletion 𝔭 a0)) = 0
      rw [D.completionToLoc_toCompletion, ha0, IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 Cp) ▸ Ideal.mem_map_of_mem _ hx
    ρ_b := by
      change IsLocalRing.residue Cp (D.completionToLoc 𝔭 (D.toCompletion 𝔭 b0)) = 0
      rw [D.completionToLoc_toCompletion, hb0, IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 Cp) ▸ Ideal.mem_map_of_mem _ hy
    comm_ab := by
      rw [← map_mul, ← map_mul, ← map_sub, hcomm_abc, map_mul, D.toCompletion_s]
    ρ_c_ne := by
      intro h0
      change IsLocalRing.residue Cp (D.completionToLoc 𝔭 (D.toCompletion 𝔭 c0)) = 0 at h0
      rw [D.completionToLoc_toCompletion, hc0, IsLocalRing.residue_eq_zero_iff,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 Cp] at h0
      have hcomap : (Ideal.map (algebraMap C Cp) 𝔭).under C = 𝔭 :=
        IsLocalization.under_map_of_isPrime_disjoint 𝔭.primeCompl Cp h𝔭.1.1 disjoint_compl_left
      exact hxy (hcomap ▸ h0) }

/-- The length field of `toLocalDeformation` equals `ℓ`. -/
@[simp]
theorem toLocalDeformation_ℓ {A C M : Type u} [Ring A] [Algebra ℚ A] [CommRing C]
    [IsNoetherianRing C] (D : CentralDeformation A C)
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hsM : ∀ m : M, D.s • m = 0 → m = 0)
    (𝔭 : Ideal C) (h𝔭 : 𝔭 ∈ (Module.annihilator C (D.ModTrunc M 0)).minimalPrimes)
    {ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ)
    (hℓ_eq : have _ : 𝔭.IsPrime := h𝔭.1.1
      Module.length (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0)) = ℓ)
    (hpow_bot : have _ : 𝔭.IsPrime := h𝔭.1.1
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) ^ ℓ •
        (⊤ : Submodule (Localization.AtPrime 𝔭)
          (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0))) = ⊥)
    {x y : C} (hx : x ∈ 𝔭) (hy : y ∈ 𝔭) (hxy : D.bracket x y ∉ 𝔭) :
    (D.toLocalDeformation hsM 𝔭 h𝔭 hℓ_pos hℓ_eq hpow_bot hx hy hxy).ℓ = ℓ := by
  unfold toLocalDeformation; rfl

end CentralDeformation

/-! ### 3. Extended Rees Central Deformation from `LocalDeformation` -/

namespace LocalDeformation

section ExtRees

variable (L : LocalDeformation.{u}) (p q : ℕ)

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private theorem directSum_finset_sum_apply {ι : Type*} {β : ℕ → Type*}
    [∀ i, AddCommMonoid (β i)] (s : Finset ι) (f : ι → DirectSum ℕ β) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n :=
  map_sum (DFinsupp.evalAddMonoidHom (β := β) n) f s

/-- Extended Rees `ℚ`-subalgebra `Ã' = ⊕_{k ∈ ℤ} G_{p,q}(-k) u^k ⊆ AddMonoidAlgebra L.R ℤ`. -/
noncomputable def extReesSubalg : Subalgebra ℚ (AddMonoidAlgebra L.R ℤ) where
  carrier := { f | ∀ k : ℤ, f.coeff k ∈ L.G p q (-k) }
  mul_mem' {f g} hf hg k := by
    rw [AddMonoidAlgebra.mul_def]
    simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      finsupp_finset_sum_apply]
    refine sum_mem fun a _ ↦ sum_mem fun b _ ↦ ?_
    by_cases hab : a + b = k
    · subst hab
      rw [Finsupp.single_eq_same]
      have hmul := L.G_mul_le p q (-a) (-b) (Submodule.mul_mem_mul (hf a) (hg b))
      simpa [neg_add, add_comm] using hmul
    · rw [Finsupp.single_eq_of_ne (Ne.symm hab)]
      exact zero_mem _
  one_mem' k := by
    change (AddMonoidAlgebra.single (0 : ℤ) (1 : L.R)).coeff k ∈ L.G p q (-k)
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hk : k = 0
    · subst hk; rw [neg_zero, L.G_of_nonpos p q le_rfl]; trivial
    · rw [Finsupp.single_eq_of_ne hk]; exact zero_mem _
  add_mem' {f g} hf hg k := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf k) (hg k)
  zero_mem' k := by rw [AddMonoidAlgebra.coeff_zero]; exact zero_mem _
  algebraMap_mem' c k := by
    change (AddMonoidAlgebra.single (0 : ℤ) (algebraMap ℚ L.R c)).coeff k ∈ L.G p q (-k)
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hk : k = 0
    · subst hk; rw [neg_zero, L.G_of_nonpos p q le_rfl]; trivial
    · rw [Finsupp.single_eq_of_ne hk]; exact zero_mem _

/-- Every degree-`k` coefficient of an element of `extReesSubalg` lies in `G p q (-k)`. -/
theorem extReesSubalg_coeff_mem (f : L.extReesSubalg p q) (k : ℤ) :
    f.1.coeff k ∈ L.G p q (-k) :=
  f.2 k

/-- Helper: single term `r u^k` in `extReesSubalg L p q`. -/
noncomputable def extSingle (k : ℤ) (r : L.R) (hr : r ∈ L.G p q (-k)) : L.extReesSubalg p q :=
  ⟨AddMonoidAlgebra.single k r, fun j ↦ by
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hkj : k = j
    · subst hkj; simpa using hr
    · rw [Finsupp.single_eq_of_ne (Ne.symm hkj)]; exact zero_mem _⟩

/-- Underlying `AddMonoidAlgebra` value of `extSingle`. -/
@[simp]
theorem extSingle_coe (k : ℤ) (r : L.R) (hr : r ∈ L.G p q (-k)) :
    (L.extSingle p q k r hr : AddMonoidAlgebra L.R ℤ) = AddMonoidAlgebra.single k r := by
  unfold extSingle; rfl

/-- The deformation parameter `u = 1 · u^1` in `extReesSubalg L p q`. -/
noncomputable def extU : L.extReesSubalg p q :=
  L.extSingle p q 1 1 (by rw [L.G_of_nonpos p q (by omega)]; trivial)

/-- Value of `extSingle` times `extSingle`. -/
theorem extSingle_mul (k₁ k₂ : ℤ) (r₁ r₂ : L.R) (h₁ : r₁ ∈ L.G p q (-k₁))
    (h₂ : r₂ ∈ L.G p q (-k₂)) :
    L.extSingle p q k₁ r₁ h₁ * L.extSingle p q k₂ r₂ h₂ =
      L.extSingle p q (k₁ + k₂) (r₁ * r₂) (by
        have hm := L.G_mul_le p q (-k₁) (-k₂) (Submodule.mul_mem_mul h₁ h₂)
        simpa [neg_add, add_comm] using hm) := by
  apply Subtype.ext
  change (L.extSingle p q k₁ r₁ h₁ : AddMonoidAlgebra L.R ℤ) *
      (L.extSingle p q k₂ r₂ h₂ : AddMonoidAlgebra L.R ℤ) =
    (L.extSingle p q (k₁ + k₂) (r₁ * r₂) _ : AddMonoidAlgebra L.R ℤ)
  rw [extSingle_coe, extSingle_coe, extSingle_coe, AddMonoidAlgebra.single_mul_single]

/-- `(extU p q) ^ m = extSingle m 1`. -/
theorem extU_pow (m : ℕ) :
    (L.extU p q) ^ m =
      L.extSingle p q (m : ℤ) 1 (by rw [L.G_of_nonpos p q (by omega)]; trivial) := by
  induction m with
  | zero =>
    apply Subtype.ext
    change (1 : AddMonoidAlgebra L.R ℤ) = (L.extSingle p q (0 : ℤ) 1 _ : AddMonoidAlgebra L.R ℤ)
    rw [extSingle_coe, AddMonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, ih, extU, L.extSingle_mul]
    apply Subtype.ext
    rw [extSingle_coe, extSingle_coe, mul_one, Nat.cast_add, Nat.cast_one]

/-- Multiplication by `(extU p q) ^ m` shifts coordinates by `+m`. -/
theorem extU_pow_mul_apply (m : ℕ) (f : L.extReesSubalg p q) (k : ℤ) :
    ((L.extU p q ^ m * f : L.extReesSubalg p q) : AddMonoidAlgebra L.R ℤ).coeff k =
      f.1.coeff (k - (m : ℤ)) := by
  rw [L.extU_pow]
  change (AddMonoidAlgebra.single (m : ℤ) (1 : L.R) * f.1).coeff k = f.1.coeff (k - (m : ℤ))
  rw [AddMonoidAlgebra.mul_def, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    finsupp_finset_sum_apply, one_mul]
  by_cases hmem : k - (m : ℤ) ∈ f.1.coeff.support
  · rw [Finset.sum_eq_single (k - (m : ℤ))]
    · rw [add_sub_cancel, Finsupp.single_eq_same]
    · intro b _ hb
      rw [Finsupp.single_eq_of_ne (by omega)]
    · intro h; exact absurd hmem h
  · have h0 : f.1.coeff (k - (m : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : k ≠ (m : ℤ) + b := fun heq ↦ hmem (by rwa [heq, add_sub_cancel_left])
    rw [Finsupp.single_eq_of_ne hne]

/-- `extU` is central in `extReesSubalg`. -/
theorem extU_central (f : L.extReesSubalg p q) :
    L.extU p q * f = f * L.extU p q := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
  change (AddMonoidAlgebra.single (1 : ℤ) (1 : L.R) * f.1).coeff k =
    (f.1 * AddMonoidAlgebra.single (1 : ℤ) (1 : L.R)).coeff k
  rw [AddMonoidAlgebra.mul_def, AddMonoidAlgebra.mul_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    finsupp_finset_sum_apply, one_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h0 : (1 : L.R) = 0
  · have htriv : ∀ r : L.R, r = 0 := fun r ↦ by rw [← mul_one r, h0, mul_zero]
    simp [htriv]
  · have h1 : (Finsupp.single (1 : ℤ) (1 : L.R)).support = {1} := by
      ext j; simp [h0]
    rw [h1, Finset.sum_singleton, Finsupp.single_eq_same, mul_one, add_comm]

/-- Powers of `extU` are central. -/
theorem extU_pow_central (m : ℕ) (f : L.extReesSubalg p q) :
    L.extU p q ^ m * f = f * L.extU p q ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, L.extU_central, ← mul_assoc, ih, mul_assoc]

/-- Powers of `extU` are regular on `extReesSubalg`. -/
theorem extU_pow_reg (m : ℕ) {f : L.extReesSubalg p q}
    (h : L.extU p q ^ m * f = 0) : f = 0 := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
  have hk := congrArg (fun g : L.extReesSubalg p q ↦ g.1.coeff (k + (m : ℤ))) h
  rw [L.extU_pow_mul_apply, add_sub_cancel_right] at hk
  exact hk

/-- Divisibility by `(extU p q) ^ m` in `extReesSubalg`. -/
theorem extU_pow_dvd_iff (m : ℕ) (f : L.extReesSubalg p q) :
    (∃ g : L.extReesSubalg p q, f = L.extU p q ^ m * g) ↔
      ∀ k : ℤ, f.1.coeff k ∈ L.G p q ((m : ℤ) - k) := by
  constructor
  · rintro ⟨g, rfl⟩ k
    rw [L.extU_pow_mul_apply]
    have hg := g.2 (k - (m : ℤ))
    simpa [sub_eq_add_neg, add_comm] using hg
  · intro hf
    let g0 : AddMonoidAlgebra L.R ℤ :=
      AddMonoidAlgebra.ofCoeff (f.1.coeff.mapDomain (fun j ↦ j - (m : ℤ)))
    have hg0_apply : ∀ k : ℤ, g0.coeff k = f.1.coeff (k + (m : ℤ)) := fun k ↦ by
      have hinj : Function.Injective (fun j : ℤ ↦ j - (m : ℤ)) := sub_left_injective
      have h1 : g0.coeff ((k + (m : ℤ)) - (m : ℤ)) = f.1.coeff (k + (m : ℤ)) :=
        Finsupp.mapDomain_apply_of_injective hinj f.1.coeff (k + (m : ℤ))
      simpa using h1
    let g : L.extReesSubalg p q := ⟨g0, fun k ↦ by
      rw [hg0_apply]
      have h1 := hf (k + (m : ℤ))
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using h1⟩
    refine ⟨g, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_))⟩
    rw [L.extU_pow_mul_apply, hg0_apply, sub_add_cancel]

/-- Commutators in `extReesSubalg L p q` are divisible by `extU ^ (p - 2 * q)` when `2 * q < p`. -/
theorem extRees_comm_dvd {p q : ℕ} (hpq : 2 * q < p) (f g : L.extReesSubalg p q) :
    ∃ h : L.extReesSubalg p q, f * g - g * f = L.extU p q ^ (p - 2 * q) * h := by
  rw [L.extU_pow_dvd_iff]
  intro k
  change (f.1 * g.1 - g.1 * f.1).coeff k ∈ L.G p q (((p - 2 * q : ℕ) : ℤ) - k)
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.mul_def,
    AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    finsupp_finset_sum_apply]
  have hswap : (∑ b ∈ g.1.coeff.support, ∑ a ∈ f.1.coeff.support,
      (Finsupp.single (b + a) (g.1.coeff b * f.1.coeff a)) k) =
      ∑ a ∈ f.1.coeff.support, ∑ b ∈ g.1.coeff.support,
      (Finsupp.single (a + b) (g.1.coeff b * f.1.coeff a)) k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [add_comm]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine sum_mem fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun b _ ↦ ?_
  by_cases hab : a + b = k
  · subst hab
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have hc := L.comm_mem_G p q (-a) (-b) (f.2 a) (g.2 b)
    exact L.G_antitone p q (by omega) hc
  · rw [Finsupp.single_eq_of_ne (Ne.symm hab), Finsupp.single_eq_of_ne (Ne.symm hab), sub_self]
    exact zero_mem _

/-- Congruence `a ≈ b ↔ ∃ c, a - b = extU ^ (p - 2 * q) * c` on `extReesSubalg`. -/
noncomputable def extReesCon {p q : ℕ} : RingCon (L.extReesSubalg p q) where
  r a b := ∃ c : L.extReesSubalg p q, a - b = L.extU p q ^ (p - 2 * q) * c
  iseqv :=
    ⟨fun a ↦ ⟨0, by simp⟩,
     fun ⟨c, hc⟩ ↦ ⟨-c, by rw [mul_neg, ← hc, neg_sub]⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [mul_add, ← h₁, ← h₂]; abel⟩⟩
  add' := by
    rintro a₁ a₂ b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ + c₂, by rw [mul_add, ← h₁, ← h₂]; abel⟩
  mul' := by
    rintro a₁ a₂ b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ * b₁ + a₂ * c₂, ?_⟩
    calc a₁ * b₁ - a₂ * b₂
        = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by rw [sub_mul, mul_sub]; abel
      _ = L.extU p q ^ (p - 2 * q) * c₁ * b₁ + a₂ * (L.extU p q ^ (p - 2 * q) * c₂) := by
          rw [h₁, h₂]
      _ = L.extU p q ^ (p - 2 * q) * (c₁ * b₁ + a₂ * c₂) := by
          rw [mul_add, ← mul_assoc a₂, ← L.extU_pow_central, mul_assoc, mul_assoc]

/-- Quotient ring `C' = Ã' / u^{p - 2q} Ã'`. -/
abbrev extReesQuot (p q : ℕ) : Type u := (L.extReesCon (p := p) (q := q)).Quotient

/-- Commutative ring structure on `C' = extReesQuot p q` when `2 * q < p`. -/
@[expose, instance_reducible]
noncomputable def commRingExtReesQuot {p q : ℕ} (hpq : 2 * q < p) :
    CommRing (L.extReesQuot p q) :=
  { (inferInstance : Ring (L.extReesQuot p q)) with
    mul_comm := fun x y ↦ by
      obtain ⟨a, rfl⟩ := (L.extReesCon (p := p) (q := q)).mk'_surjective x
      obtain ⟨b, rfl⟩ := (L.extReesCon (p := p) (q := q)).mk'_surjective y
      rw [← map_mul, ← map_mul]
      exact (RingCon.eq _).mpr (L.extRees_comm_dvd hpq a b) }

/-- Quotient homomorphism `π' : Ã' →+* C'`. -/
noncomputable def extReesMk {p q : ℕ} :
    L.extReesSubalg p q →+* L.extReesQuot p q :=
  (L.extReesCon (p := p) (q := q)).mk'

private theorem extReesSum_apply {p q : ℕ} (h : L.extReesSubalg p q) (n : ℕ) :
    (∑ k ∈ h.1.coeff.support,
      if hk : k ≤ 0 then
        DirectSum.of (L.GrR p q) (-k).toNat
          (L.mkGrR p q (-k).toNat ⟨h.1.coeff k, by
            have h1 := h.2 k
            have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
            rwa [h2]⟩)
      else 0) n =
    L.mkGrR p q n ⟨h.1.coeff (-(n : ℤ)), by simpa using h.2 (-(n : ℤ))⟩ := by
  rw [directSum_finset_sum_apply]
  by_cases hmem : -(n : ℤ) ∈ h.1.coeff.support
  · rw [Finset.sum_eq_single (-(n : ℤ))]
    · have hle : -(n : ℤ) ≤ 0 := by omega
      simp only [hle, ↓reduceDIte]
      have htn : (-(-(n : ℤ))).toNat = n := by simp
      have hof : ∀ {i j : ℕ} (heq : i = j) (x : L.GrR p q i),
          (DirectSum.of (L.GrR p q) i x) j = heq ▸ x := by
        rintro i _ rfl x; exact DirectSum.of_eq_same i x
      have hmk : ∀ {i j : ℕ} (heq : i = j) (r : L.R) (hr : r ∈ L.G p q i),
          heq ▸ L.mkGrR p q i ⟨r, hr⟩ = L.mkGrR p q j ⟨r, heq ▸ hr⟩ := by
        rintro i _ rfl r hr; rfl
      rw [hof htn, hmk htn]
    · intro k _ hkn
      split_ifs with hkle
      · exact DirectSum.of_eq_of_ne (-k).toNat n _ (by omega)
      · rfl
    · intro habs; exact absurd hmem habs
  · have h0 : h.1.coeff (-(n : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hmem
    have hR0 : L.mkGrR p q n ⟨h.1.coeff (-(n : ℤ)), by simpa using h.2 (-(n : ℤ))⟩ = 0 := by
      rw [L.mkGrR_eq_zero_iff]; dsimp only; rw [h0]; exact zero_mem _
    rw [hR0]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≠ -(n : ℤ) := fun heq ↦ hmem (heq ▸ hk)
    split_ifs with hkle
    · exact DirectSum.of_eq_of_ne (-k).toNat n _ (by omega)
    · rfl

/-- Surjective ring homomorphism `π_u : C' →+* GrRing p q` sending `f mod s'` to
`∑_{n : ℕ} DirectSum.of _ n (mkGrR ⟨f.coeff (-n), _⟩)`. -/
noncomputable def extReesToGrRing {p q : ℕ} (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    L.extReesQuot p q →+* L.GrRing p q :=
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  let raw : L.extReesSubalg p q →+* L.GrRing p q :=
    { toFun := fun f ↦
        ∑ k ∈ f.1.coeff.support,
          if hk : k ≤ 0 then
            DirectSum.of (L.GrR p q) (-k).toNat
              (L.mkGrR p q (-k).toNat ⟨f.1.coeff k, by
                have h1 := f.2 k
                have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
                rwa [h2]⟩)
          else 0
      map_zero' := by
        change ∑ k ∈ (0 : AddMonoidAlgebra L.R ℤ).coeff.support, _ = 0
        rw [AddMonoidAlgebra.coeff_zero]; simp
      map_one' := by
        ext n
        rw [L.extReesSum_apply, L.grRing_one]
        have h1 : ((1 : L.extReesSubalg p q).1).coeff = Finsupp.single (0 : ℤ) (1 : L.R) := by
          change (AddMonoidAlgebra.single (0 : ℤ) (1 : L.R)).coeff = _
          exact AddMonoidAlgebra.coeff_single 0 1
        by_cases hn : n = 0
        · subst hn
          rw [DirectSum.of_eq_same]
          congr 1; apply Subtype.ext
          change (1 : L.extReesSubalg p q).1.coeff (-(0 : ℕ) : ℤ) = 1
          rw [Nat.cast_zero, neg_zero, h1, Finsupp.single_eq_same]
        · rw [DirectSum.of_eq_of_ne 0 n _ hn, L.mkGrR_eq_zero_iff]
          dsimp only
          rw [h1, Finsupp.single_eq_of_ne (by omega)]
          exact zero_mem _
      map_add' := fun f g ↦ by
        ext n
        rw [DFinsupp.add_apply, L.extReesSum_apply, L.extReesSum_apply, L.extReesSum_apply,
          ← map_add]
        congr 1
      map_mul' := fun f g ↦ by
        ext n
        rw [L.extReesSum_apply, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [directSum_finset_sum_apply]
        simp_rw [directSum_finset_sum_apply]
        have hfg_apply : (f * g).1.coeff (-(n : ℤ)) =
            ∑ a ∈ f.1.coeff.support, ∑ b ∈ g.1.coeff.support,
              if a + b = -(n : ℤ) then f.1.coeff a * g.1.coeff b else 0 := by
          change (f.1 * g.1).coeff (-(n : ℤ)) = _
          rw [AddMonoidAlgebra.mul_def]
          simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
            finsupp_finset_sum_apply]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hab : a + b = -(n : ℤ)
          · simp only [hab, ↓reduceIte, Finsupp.single_eq_same]
          · simp only [hab, ↓reduceIte, Finsupp.single_eq_of_ne (Ne.symm hab)]
        have hmk_sum : L.mkGrR p q n
            ⟨(f * g).1.coeff (-(n : ℤ)), by simpa using (f * g).2 (-(n : ℤ))⟩ =
            ∑ a ∈ f.1.coeff.support, ∑ b ∈ g.1.coeff.support,
              if hab : a + b = -(n : ℤ) then
                L.mkGrR p q n ⟨f.1.coeff a * g.1.coeff b, by
                  have h1 := L.G_mul_le p q (-a) (-b) (Submodule.mul_mem_mul (f.2 a) (g.2 b))
                  exact L.G_antitone p q (by omega) h1⟩
              else 0 := by
          have hsub_eq : (⟨(f * g).1.coeff (-(n : ℤ)),
              by simpa using (f * g).2 (-(n : ℤ))⟩ : L.G p q n) =
              ∑ a ∈ f.1.coeff.support, ∑ b ∈ g.1.coeff.support,
                if hab : a + b = -(n : ℤ) then
                  (⟨f.1.coeff a * g.1.coeff b, by
                    have h1 := L.G_mul_le p q (-a) (-b) (Submodule.mul_mem_mul (f.2 a) (g.2 b))
                    exact L.G_antitone p q (by omega) h1⟩ : L.G p q n)
                else 0 := by
            apply Subtype.ext
            change (f * g).1.coeff (-(n : ℤ)) = Submodule.subtype (L.G p q n) _
            rw [hfg_apply, map_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            split_ifs <;> rfl
          rw [hsub_eq, map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> simp
        rw [hmk_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases ha : a ≤ 0
        · by_cases hb : b ≤ 0
          · simp only [ha, hb, ↓reduceDIte, L.grRing_of_mul_of, L.grRMul_mk]
            by_cases hab : a + b = -(n : ℤ)
            · simp only [hab, ↓reduceDIte]
              have hdeg : (-a).toNat + (-b).toNat = n := by omega
              have hof : ∀ {i j : ℕ} (heq : i = j) (x : L.GrR p q i),
                  (DirectSum.of (L.GrR p q) i x) j = heq ▸ x := by
                rintro i _ rfl x; exact DirectSum.of_eq_same i x
              have hmk : ∀ {i j : ℕ} (heq : i = j) (r : L.R) (hr : r ∈ L.G p q i),
                  heq ▸ L.mkGrR p q i ⟨r, hr⟩ = L.mkGrR p q j ⟨r, heq ▸ hr⟩ := by
                rintro i _ rfl r hr; rfl
              rw [hof hdeg, hmk hdeg]
            · simp only [hab, ↓reduceDIte]
              have hne : (-a).toNat + (-b).toNat ≠ n := by omega
              exact (DirectSum.of_eq_of_ne _ n _ hne.symm).symm
          · simp only [ha, hb, ↓reduceDIte, mul_zero, DFinsupp.zero_apply]
            by_cases hab : a + b = -(n : ℤ)
            · simp only [hab, ↓reduceDIte, L.mkGrR_eq_zero_iff]
              exact L.G_antitone p q (by omega) (L.G_mul_right p q (-a) (f.2 a) (g.1.coeff b))
            · simp only [hab, ↓reduceDIte]
        · simp only [ha, ↓reduceDIte, zero_mul, DFinsupp.zero_apply]
          by_cases hab : a + b = -(n : ℤ)
          · simp only [hab, ↓reduceDIte, L.mkGrR_eq_zero_iff]
            have hf0 : f.1.coeff a ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
            have h1 := L.G_mul_le p q 0 (-b) (Submodule.mul_mem_mul hf0 (g.2 b))
            exact L.G_antitone p q (by omega) h1
          · simp only [hab, ↓reduceDIte] }
  (L.extReesCon (p := p) (q := q)).lift raw (by
    rintro a b ⟨c, hc⟩
    change raw a = raw b
    rw [← sub_eq_zero, ← map_sub, hc]
    ext n
    exact (L.extReesSum_apply (L.extU p q ^ (p - 2 * q) * c) n).trans (by
      rw [DFinsupp.zero_apply, L.mkGrR_eq_zero_iff]
      dsimp only
      rw [L.extU_pow_mul_apply]
      exact L.G_antitone p q (by omega) (c.2 (-(n : ℤ) - ((p - 2 * q : ℕ) : ℤ)))) )

/-- Coordinate formula for `extReesToGrRing (extReesMk f)`. -/
theorem extReesToGrRing_mk_apply {p q : ℕ} (hpq : 2 * q < p)
    (f : L.extReesSubalg p q) (n : ℕ) :
    (L.extReesToGrRing hpq (L.extReesMk f)) n =
      L.mkGrR p q n ⟨f.1.coeff (-(n : ℤ)), by simpa using f.2 (-(n : ℤ))⟩ :=
  L.extReesSum_apply f n

/-- Value of `extReesToGrRing` on a single term `extSingle (-n) r`. -/
theorem extReesToGrRing_single_neg {p q : ℕ} (hpq : 2 * q < p) (n : ℕ) (r : L.R)
    (hr : r ∈ L.G p q n) :
    L.extReesToGrRing hpq (L.extReesMk (L.extSingle p q (-(n : ℤ)) r (by simpa using hr))) =
      DirectSum.of (L.GrR p q) n (L.mkGrR p q n ⟨r, hr⟩) := by
  ext m
  rw [L.extReesToGrRing_mk_apply]
  by_cases hnm : n = m
  · subst hnm
    simp only [extSingle_coe, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      DirectSum.of_eq_same]
  · have hne : (-(m : ℤ)) ≠ (-(n : ℤ)) := by omega
    rw [DirectSum.of_eq_of_ne n m _ (Ne.symm hnm), L.mkGrR_eq_zero_iff]
    change (AddMonoidAlgebra.single (-(n : ℤ)) r).coeff (-(m : ℤ)) ∈ _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    exact zero_mem _

/-- `extReesToGrRing` is surjective. -/
theorem extReesToGrRing_surj {p q : ℕ} (hpq : 2 * q < p) :
    Function.Surjective (L.extReesToGrRing hpq) := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨x₁, rfl⟩ := ih₁; obtain ⟨x₂, rfl⟩ := ih₂
    exact ⟨x₁ + x₂, map_add _ _ _⟩
  | of n y =>
    obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨L.extReesMk (L.extSingle p q (-(n : ℤ)) r (by simpa using hr)),
      L.extReesToGrRing_single_neg hpq n r hr⟩

/-- Kernel of `extReesToGrRing` is `Ideal.span {extReesMk (extU p q)}`. -/
theorem ker_extReesToGrRing {p q : ℕ} (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    RingHom.ker (L.extReesToGrRing hpq) = Ideal.span {L.extReesMk (L.extU p q)} := by
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  ext x
  obtain ⟨f, rfl⟩ := (L.extReesCon (p := p) (q := q)).mk'_surjective x
  change L.extReesMk f ∈ RingHom.ker (L.extReesToGrRing hpq) ↔
    L.extReesMk f ∈ Ideal.span {L.extReesMk (L.extU p q)}
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h0
    have hf_dvd : ∀ k : ℤ, f.1.coeff k ∈ L.G p q ((1 : ℕ) - k) := by
      intro k
      by_cases hk : k ≤ 0
      · have hn := congrArg (fun z : L.GrRing p q ↦ z (-k).toNat) h0
        rw [L.extReesToGrRing_mk_apply, DFinsupp.zero_apply, L.mkGrR_eq_zero_iff] at hn
        dsimp only at hn
        have htn : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        have hnk : -(((-k).toNat : ℤ)) = k := by omega
        rw [hnk] at hn
        exact L.G_antitone p q (by omega) hn
      · rw [L.G_of_nonpos p q (by omega)]; trivial
    obtain ⟨g, hg⟩ := (L.extU_pow_dvd_iff p q 1 f).mpr hf_dvd
    rw [pow_one] at hg
    exact ⟨L.extReesMk g, by rw [hg, map_mul]⟩
  · rintro ⟨y, hy⟩
    have h1 : L.extReesToGrRing hpq (L.extReesMk (L.extU p q)) = 0 := by
      ext n
      rw [L.extReesToGrRing_mk_apply, DFinsupp.zero_apply, L.mkGrR_eq_zero_iff]
      change (AddMonoidAlgebra.single (1 : ℤ) (1 : L.R)).coeff (-(n : ℤ)) ∈ _
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega)]
      exact zero_mem _
    rw [hy, map_mul, h1, zero_mul]

/-- `C' = extReesQuot p q` is Noetherian whenever `1 ≤ q` and `2 * q < p`. -/
theorem isNoetherianRing_extReesQuot {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    IsNoetherianRing (L.extReesQuot p q) := by
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  have _ : IsNoetherianRing (L.GrRing p q) := L.isNoetherianRing_grRing hq hpq
  let e : (L.extReesQuot p q ⧸ Ideal.span {L.extReesMk (L.extU p q)}) ≃+* L.GrRing p q :=
    (Ideal.quotEquivOfEq (L.ker_extReesToGrRing hpq).symm).trans
      (RingHom.quotientKerEquivOfSurjective (L.extReesToGrRing_surj hpq))
  have hQ : IsNoetherianRing (L.extReesQuot p q ⧸ Ideal.span {L.extReesMk (L.extU p q)}) :=
    isNoetherianRing_of_ringEquiv (L.GrRing p q) e.symm
  have hud : (L.extReesMk (L.extU p q)) ^ (p - 2 * q) = 0 := by
    rw [← map_pow]
    exact (RingCon.eq _).mpr ⟨1, by simp⟩
  exact isNoetherianRing_of_nilpotent_quot (L.extReesMk (L.extU p q)) hud hQ

/-- The `CentralDeformation` structure on `(extReesSubalg L p q, extReesQuot L p q)`. -/
noncomputable def extReesDeformation {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    @CentralDeformation (L.extReesSubalg p q) (L.extReesQuot p q) _ _
      (L.commRingExtReesQuot hpq) (L.isNoetherianRing_extReesQuot hq hpq) :=
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
  @CentralDeformation.mk (L.extReesSubalg p q) (L.extReesQuot p q) _ _
    (L.commRingExtReesQuot hpq) (L.isNoetherianRing_extReesQuot hq hpq)
    (L.extU p q ^ (p - 2 * q))
    (L.extU_pow_central p q (p - 2 * q))
    (fun _ h ↦ L.extU_pow_reg p q (p - 2 * q) h)
    L.extReesMk
    (L.extReesCon (p := p) (q := q)).mk'_surjective
    (fun a ↦ by
      rw [← map_zero (L.extReesMk (p := p) (q := q))]
      change (a : L.extReesQuot p q) = ((0 : L.extReesSubalg p q) : L.extReesQuot p q) ↔ _
      rw [RingCon.eq]
      change (∃ c, a - 0 = L.extU p q ^ (p - 2 * q) * c) ↔ _
      simp only [sub_zero])

/-- `s` field of `extReesDeformation`. -/
theorem extReesDeformation_s {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    @CentralDeformation.s _ _ _ _ (L.commRingExtReesQuot hpq)
      (L.isNoetherianRing_extReesQuot hq hpq) (L.extReesDeformation hq hpq) =
      L.extU p q ^ (p - 2 * q) := by
  unfold extReesDeformation; rfl

/-- `π` field of `extReesDeformation`. -/
theorem extReesDeformation_π {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    @CentralDeformation.π _ _ _ _ (L.commRingExtReesQuot hpq)
      (L.isNoetherianRing_extReesQuot hq hpq) (L.extReesDeformation hq hpq) =
      L.extReesMk (p := p) (q := q) := by
  unfold extReesDeformation; rfl

/-- Extended Rees module `M̃' = ⊕_{k ∈ ℤ} GM_{p,q}(-k) u^k ⊆ ℤ →₀ L.M`. -/
def extReesModAddSubgroup : AddSubgroup (ℤ →₀ L.M) where
  carrier := { m | ∀ k : ℤ, m k ∈ L.GM p q (-k) }
  add_mem' ha hb k := add_mem (ha k) (hb k)
  zero_mem' _ := zero_mem _
  neg_mem' ha k := neg_mem (ha k)

/-- Carrier type of the extended Rees module `M̃'`. -/
abbrev extReesMod (p q : ℕ) : Type u := L.extReesModAddSubgroup p q

/-- Every degree-`k` coefficient of an element of `extReesMod` lies in `GM p q (-k)`. -/
theorem extReesMod_coeff_mem (m : L.extReesMod p q) (k : ℤ) :
    m.1 k ∈ L.GM p q (-k) :=
  m.2 k

/-- Single term `x u^k` in `extReesMod L p q`. -/
noncomputable def extModSingle (k : ℤ) (x : L.M) (hx : x ∈ L.GM p q (-k)) : L.extReesMod p q :=
  ⟨Finsupp.single k x, fun j ↦ by
    by_cases hkj : k = j
    · subst hkj; simpa using hx
    · rw [Finsupp.single_eq_of_ne (Ne.symm hkj)]; exact zero_mem _⟩

/-- Underlying `Finsupp` value of `extModSingle`. -/
@[simp]
theorem extModSingle_coe (k : ℤ) (x : L.M) (hx : x ∈ L.GM p q (-k)) :
    (L.extModSingle p q k x hx : ℤ →₀ L.M) = Finsupp.single k x := by
  unfold extModSingle; rfl

/-- Convolution action of `extReesSubalg L p q` on `extReesMod L p q`. -/
@[instance_reducible]
noncomputable def extReesModModule : Module (L.extReesSubalg p q) (L.extReesMod p q) where
  smul f m :=
    ⟨f.1.coeff.sum fun a r ↦ m.1.sum fun b x ↦ Finsupp.single (a + b) (r • x), fun k ↦ by
      simp only [Finsupp.sum_apply]
      refine sum_mem fun a _ ↦ sum_mem fun b _ ↦ ?_
      dsimp only
      by_cases hab : a + b = k
      · subst hab
        rw [Finsupp.single_eq_same]
        have hm := L.smul_mem_GM p q (f.2 a) (m.2 b)
        simpa [neg_add, add_comm] using hm
      · rw [Finsupp.single_eq_of_ne (Ne.symm hab)]; exact zero_mem _⟩
  one_smul m := by
    apply Subtype.ext; ext k
    change ((AddMonoidAlgebra.single (0 : ℤ) (1 : L.R)).coeff.sum fun a r ↦
      m.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) k = m.1 k
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp only [Finsupp.sum, finsupp_finset_sum_apply, zero_add, one_smul]
    by_cases hmem : k ∈ m.1.support
    · rw [Finset.sum_eq_single k]
      · rw [Finsupp.single_eq_same]
      · intro b _ hb; rw [Finsupp.single_eq_of_ne (Ne.symm hb)]
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hne : k ≠ b := fun heq ↦ hmem (heq ▸ hb)
      rw [Finsupp.single_eq_of_ne hne]
  mul_smul f g m := by
    apply Subtype.ext; ext k
    change ((f.1 * g.1).coeff.sum fun a r ↦
      m.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) k =
      (f.1.coeff.sum fun a r ↦ (g.1.coeff.sum fun b s ↦ m.1.sum fun c x ↦
        Finsupp.single (b + c) (s • x)).sum fun d y ↦ Finsupp.single (a + d) (r • y)) k
    rw [AddMonoidAlgebra.mul_def]
    have hcoeff_mul : (f.1.coeff.sum fun m₁ r₁ ↦
        g.1.coeff.sum fun m₂ r₂ ↦ AddMonoidAlgebra.single (m₁ + m₂) (r₁ * r₂)).coeff =
        f.1.coeff.sum fun m₁ r₁ ↦
          g.1.coeff.sum fun m₂ r₂ ↦ Finsupp.single (m₁ + m₂) (r₁ * r₂) := by
      simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
    rw [hcoeff_mul]
    have haddL : ∀ (a : ℤ) (r₁ r₂ : L.R),
        (m.1.sum fun b x ↦ Finsupp.single (a + b) ((r₁ + r₂) • x)) =
        (m.1.sum fun b x ↦ Finsupp.single (a + b) (r₁ • x)) +
        (m.1.sum fun b x ↦ Finsupp.single (a + b) (r₂ • x)) := fun a r₁ r₂ ↦ by
      ext j; simp [Finsupp.sum, add_smul, Finset.sum_add_distrib]
    have hzeroL : ∀ (a : ℤ),
        (m.1.sum fun b x ↦ Finsupp.single (a + b) ((0 : L.R) • x)) = 0 := fun a ↦ by simp
    rw [Finsupp.sum_sum_index hzeroL haddL]
    have hL : ∀ (a : ℤ) (r : L.R), ((g.1.coeff.sum fun b s ↦ Finsupp.single (a + b) (r * s)).sum
        fun d t ↦ m.1.sum fun c x ↦ Finsupp.single (d + c) (t • x)) =
        g.1.coeff.sum fun b s ↦ m.1.sum fun c x ↦ Finsupp.single (a + b + c) ((r * s) • x) :=
      fun a r ↦ by
        rw [Finsupp.sum_sum_index hzeroL haddL]
        refine Finsupp.sum_congr fun b _ ↦ ?_
        rw [Finsupp.sum_single_index (hzeroL _)]
    simp_rw [hL]
    have hR : ∀ (a : ℤ) (r : L.R), ((g.1.coeff.sum fun b s ↦ m.1.sum fun c x ↦
        Finsupp.single (b + c) (s • x)).sum fun d y ↦ Finsupp.single (a + d) (r • y)) =
        g.1.coeff.sum fun b s ↦ m.1.sum fun c x ↦ Finsupp.single (a + (b + c)) (r • s • x) :=
      fun a r ↦ by
        have h0 : ∀ d : ℤ, Finsupp.single (a + d) (r • (0 : L.M)) = 0 := fun _ ↦ by simp
        have ha : ∀ (d : ℤ) (y₁ y₂ : L.M),
            Finsupp.single (a + d) (r • (y₁ + y₂)) =
              Finsupp.single (a + d) (r • y₁) + Finsupp.single (a + d) (r • y₂) :=
          fun _ _ _ ↦ by rw [smul_add, Finsupp.single_add]
        rw [Finsupp.sum_sum_index h0 ha]
        refine Finsupp.sum_congr fun b _ ↦ ?_
        rw [Finsupp.sum_sum_index h0 ha]
        refine Finsupp.sum_congr fun c _ ↦ ?_
        rw [Finsupp.sum_single_index (h0 _)]
    simp_rw [hR]
    simp only [Finsupp.sum, finsupp_finset_sum_apply, add_assoc, mul_smul]
  smul_zero f := by
    apply Subtype.ext; ext k
    change (f.1.coeff.sum fun a r ↦
      (0 : ℤ →₀ L.M).sum fun b x ↦ Finsupp.single (a + b) (r • x)) k = 0
    simp
  smul_add f m₁ m₂ := by
    apply Subtype.ext; ext k
    change (f.1.coeff.sum fun a r ↦
      (m₁.1 + m₂.1).sum fun b x ↦ Finsupp.single (a + b) (r • x)) k =
      (f.1.coeff.sum fun a r ↦ m₁.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) k +
      (f.1.coeff.sum fun a r ↦ m₂.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) k
    have hinner : ∀ (a : ℤ) (r : L.R),
        ((m₁.1 + m₂.1).sum fun b x ↦ Finsupp.single (a + b) (r • x)) =
        (m₁.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) +
        (m₂.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) := fun a r ↦
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [smul_add, Finsupp.single_add])
    simp_rw [hinner]
    simp [Finsupp.sum, finsupp_finset_sum_apply, Finset.sum_add_distrib]
  add_smul f g m := by
    apply Subtype.ext; ext k
    change ((f.1 + g.1).coeff.sum fun a r ↦
      m.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) k = _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun a r₁ r₂ ↦ by
      ext j; simp [Finsupp.sum, add_smul, Finset.sum_add_distrib])]
    rfl
  zero_smul m := by
    apply Subtype.ext; ext k
    change ((0 : AddMonoidAlgebra L.R ℤ).coeff.sum fun a r ↦
      m.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) k = 0
    rw [AddMonoidAlgebra.coeff_zero]; simp

/-- Coordinate formula for the `extReesSubalg`-action on `extReesMod`. -/
theorem extReesMod_smul_apply (f : L.extReesSubalg p q) (m : L.extReesMod p q) (k : ℤ) :
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    (f • m).1 k = ∑ a ∈ f.1.coeff.support, ∑ b ∈ m.1.support,
      if a + b = k then f.1.coeff a • m.1 b else 0 := by
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  change (f.1.coeff.sum fun a r ↦ m.1.sum fun b x ↦ Finsupp.single (a + b) (r • x)) k = _
  simp only [Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only
  by_cases hab : a + b = k
  · simp only [hab, ↓reduceIte, Finsupp.single_eq_same]
  · simp only [hab, ↓reduceIte, Finsupp.single_eq_of_ne (Ne.symm hab)]

/-- Action of `extSingle` on `extModSingle`. -/
theorem extSingle_smul_extModSingle (k₁ k₂ : ℤ) (r : L.R) (hr : r ∈ L.G p q (-k₁))
    (x : L.M) (hx : x ∈ L.GM p q (-k₂)) :
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    L.extSingle p q k₁ r hr • L.extModSingle p q k₂ x hx =
      L.extModSingle p q (k₁ + k₂) (r • x) (by
        have hm := L.smul_mem_GM p q hr hx
        simpa [neg_add, add_comm] using hm) := by
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  apply Subtype.ext; ext j
  change ((AddMonoidAlgebra.single k₁ r).coeff.sum fun a c ↦
    (Finsupp.single k₂ x).sum fun b y ↦ Finsupp.single (a + b) (c • y)) j = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  rfl

/-- Action of `(extU p q) ^ m` on `extReesMod` shifts coordinates by `+m`. -/
theorem extU_pow_smul_apply (m : ℕ) (x : L.extReesMod p q) (k : ℤ) :
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    ((L.extU p q ^ m • x : L.extReesMod p q) : ℤ →₀ L.M) k = x.1 (k - (m : ℤ)) := by
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  rw [L.extU_pow]
  change ((AddMonoidAlgebra.single (m : ℤ) (1 : L.R)).coeff.sum fun a r ↦
    x.1.sum fun b y ↦ Finsupp.single (a + b) (r • y)) k = x.1 (k - (m : ℤ))
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp only [Finsupp.sum, finsupp_finset_sum_apply, one_smul]
  by_cases hmem : k - (m : ℤ) ∈ x.1.support
  · rw [Finset.sum_eq_single (k - (m : ℤ))]
    · rw [add_sub_cancel, Finsupp.single_eq_same]
    · intro b _ hb; rw [Finsupp.single_eq_of_ne (by omega)]
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finsupp.single_eq_of_ne (fun heq ↦ hmem (by rwa [heq, add_sub_cancel_left]))]

/-- Powers of `extU` are regular on `extReesMod`. -/
theorem extU_pow_smul_reg (m : ℕ) {x : L.extReesMod p q} :
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    L.extU p q ^ m • x = 0 → x = 0 := by
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  dsimp only
  intro h
  apply Subtype.ext; ext k
  have hk := congrArg (fun y : L.extReesMod p q ↦ y.1 (k + (m : ℤ))) h
  rw [L.extU_pow_smul_apply, add_sub_cancel_right] at hk
  exact hk

/-- Divisibility of `x : extReesMod` by `(extU p q) ^ m`. -/
theorem extU_pow_smul_dvd_iff (m : ℕ) (x : L.extReesMod p q) :
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    (∃ y : L.extReesMod p q, x = L.extU p q ^ m • y) ↔
      ∀ k : ℤ, x.1 k ∈ L.GM p q ((m : ℤ) - k) := by
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  constructor
  · rintro ⟨y, rfl⟩ k
    rw [L.extU_pow_smul_apply]
    have hy := y.2 (k - (m : ℤ))
    simpa [sub_eq_add_neg, add_comm] using hy
  · intro hx
    let y0 : ℤ →₀ L.M := x.1.mapDomain (fun j ↦ j - (m : ℤ))
    have hy0_apply : ∀ k : ℤ, y0 k = x.1 (k + (m : ℤ)) := fun k ↦ by
      have hinj : Function.Injective (fun j : ℤ ↦ j - (m : ℤ)) := sub_left_injective
      simpa using Finsupp.mapDomain_apply_of_injective hinj x.1 (k + (m : ℤ))
    let y : L.extReesMod p q := ⟨y0, fun k ↦ by
      rw [hy0_apply]
      have h1 := hx (k + (m : ℤ))
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using h1⟩
    refine ⟨y, Subtype.ext (Finsupp.ext fun k ↦ ?_)⟩
    rw [L.extU_pow_smul_apply, hy0_apply, sub_add_cancel]

/-- `extReesMod L p q` is finitely generated over `extReesSubalg L p q`. -/
theorem moduleFinite_extReesMod :
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    Module.Finite (L.extReesSubalg p q) (L.extReesMod p q) := by
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := L.R) (M := L.M)
  let gen : L.M → L.extReesMod p q := fun w ↦
    L.extModSingle p q 0 w (by rw [neg_zero, L.GM_of_nonpos p q le_rfl]; trivial)
  have hspan_top : Submodule.span (L.extReesSubalg p q) (gen '' (S : Set L.M)) = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hm_sum : m = ∑ k ∈ m.1.support, L.extModSingle p q k (m.1 k) (m.2 k) := by
      apply Subtype.ext
      change m.1 = (AddSubgroup.subtype _ (∑ k ∈ m.1.support, L.extModSingle p q k (m.1 k) (m.2 k)))
      rw [map_sum]
      exact (Finsupp.sum_single m.1).symm
    rw [hm_sum]
    refine sum_mem fun k _ ↦ ?_
    have hk_mem : m.1 k ∈ L.G p q (-k) • (⊤ : Submodule L.R L.M) := m.2 k
    have hrec : ∃ hv : m.1 k ∈ L.GM p q (-k),
        L.extModSingle p q k (m.1 k) hv ∈
          Submodule.span (L.extReesSubalg p q) (gen '' (S : Set L.M)) := by
      refine Submodule.smul_induction_on hk_mem ?_ ?_
      · intro r hr w _
        have hw : w ∈ Submodule.span L.R (S : Set L.M) := by rw [hS]; trivial
        obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hw
        have hrw : r • w ∈ L.GM p q (-k) := by
          have h1 := L.smul_mem_GM p q hr (show w ∈ L.GM p q 0 by
            rw [L.GM_of_nonpos p q le_rfl]; trivial)
          simpa using h1
        refine ⟨hrw, ?_⟩
        have heq : L.extModSingle p q k (r • w) hrw =
            ∑ x ∈ S, L.extSingle p q k (r * c x) (L.G_mul_right p q (-k) hr (c x)) • gen x := by
          apply Subtype.ext
          change (L.extModSingle p q k (r • w) hrw).1 =
            AddSubgroup.subtype _ (∑ x ∈ S,
              L.extSingle p q k (r * c x) (L.G_mul_right p q (-k) hr (c x)) • gen x)
          rw [map_sum]
          have hterm : ∀ x ∈ S,
              AddSubgroup.subtype _
                (L.extSingle p q k (r * c x) (L.G_mul_right p q (-k) hr (c x)) • gen x) =
                Finsupp.single k ((r * c x) • x) := fun x _ ↦ by
            change (L.extSingle p q k (r * c x) (L.G_mul_right p q (-k) hr (c x)) • gen x).1 = _
            rw [L.extSingle_smul_extModSingle]
            simp [extModSingle_coe]
          have hsum_single : ∑ x ∈ S, Finsupp.single k ((r * c x) • x) =
              Finsupp.single k (∑ x ∈ S, (r * c x) • x) :=
            (map_sum (Finsupp.singleAddHom k) (fun x ↦ (r * c x) • x) S).symm
          rw [Finset.sum_congr rfl hterm, hsum_single, extModSingle_coe, ← hc, Finset.smul_sum]
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ (mul_smul r (c x) x).symm
        rw [heq]
        exact sum_mem fun x hx ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      · rintro v₁ v₂ ⟨hv₁, h1⟩ ⟨hv₂, h2⟩
        refine ⟨add_mem hv₁ hv₂, ?_⟩
        have heq : L.extModSingle p q k (v₁ + v₂) (add_mem hv₁ hv₂) =
            L.extModSingle p q k v₁ hv₁ + L.extModSingle p q k v₂ hv₂ := by
          apply Subtype.ext; ext j; simp [extModSingle_coe, Finsupp.single_add]
        rw [heq]
        exact add_mem h1 h2
    exact hrec.2
  exact Module.Finite.of_fg_top (hspan_top ▸ Submodule.fg_span (S.finite_toSet.image gen))

end ExtRees

end LocalDeformation

end PaperLib.Gabber
