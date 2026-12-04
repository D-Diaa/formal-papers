/-
Copyright (c) 2026 Formal Papers Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Project
-/
module

public import PaperLib.RingTheory.FilteredAlgebra.Gabber.Deformation

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Gabber's Involutivity Theorem for Central Deformations

This module completes the strong-induction proof of Gabber's involutivity theorem for any
`CentralDeformation A C` and finitely generated `A`-module `M` on which `s` is regular:

1. **Mod-`u` comparison and length multiplication**: for `D' = L.extReesDeformation hq hpq` and
   `𝔮' = 𝔮.comap (L.extReesToGrRing hpq)`, we establish
   `𝔮' ∈ (Module.annihilator C' (D'.ModTrunc M' 0)).minimalPrimes` and
   `Module.length C'_{𝔮'} (D'.ModTrunc M' 0)_{𝔮'} = (p - 2 * q) * Lq < L.ℓ`.
2. **Extended Rees bracket formulas and Poisson Leibniz chain rule**: for lifts of polynomials
   `P ∈ (κ[T])[X]` to `C'`,
   `π_u (D'.bracket (liftPoly2 P x̂) z) = P'(π_u x̂) * π_u (D'.bracket x̂ z)`
   while `π_u (D'.bracket â b̂) = grS p q * grC ∉ 𝔮`.
3. **Strong induction on `ℓ` (`gabber_central_deformation`)**: every minimal prime of
   `Ann_C(D.ModTrunc M 0)` is coisotropic for `D.bracket`, and consequently the radical
   `(Module.annihilator C (D.ModTrunc M 0)).radical` is coisotropic for `D.bracket`.

## References

* O. Gabber, *The integrability of the characteristic variety*, Amer. J. Math. **103**
  (1981), no. 3, 445--468, Theorem I & §II (DOI: `10.2307/2374101`).
-/

public section

namespace PaperLib.Gabber

open scoped CentralDeformation

universe u

namespace LocalDeformation

/-! ### 1. Mod-`u` Reduction of `extReesMod` to `GrMod` and Length Multiplication -/

section LengthMul

variable (L : LocalDeformation.{u})

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private theorem directSum_finset_sum_apply {ι : Type*} {β : ℕ → Type*}
    [∀ i, AddCommMonoid (β i)] (s : Finset ι) (f : ι → DirectSum ℕ β) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n :=
  map_sum (DFinsupp.evalAddMonoidHom (β := β) n) f s

/-- Surjective additive homomorphism `extReesMod L p q →+ L.GrMod p q` reducing modulo `extU`. -/
private noncomputable def extReesModToGrModRaw {p q : ℕ} :
    L.extReesMod p q →+ L.GrMod p q where
  toFun m :=
    ∑ k ∈ m.1.support,
      if hk : k ≤ 0 then
        DirectSum.of (L.GrM p q) (-k).toNat
          (L.mkGrM p q (-k).toNat ⟨m.1 k, by
            have h1 := L.extReesMod_coeff_mem p q m k
            have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
            rwa [h2]⟩)
      else 0
  map_zero' := by simp
  map_add' m₁ m₂ := by
    let S := m₁.1.support ∪ m₂.1.support
    have hsum_eq : ∀ (h : L.extReesMod p q), h.1.support ⊆ S →
        (∑ k ∈ h.1.support,
          if hk : k ≤ 0 then
            DirectSum.of (L.GrM p q) (-k).toNat
              (L.mkGrM p q (-k).toNat ⟨h.1 k, by
                have h1 := L.extReesMod_coeff_mem p q h k
                have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
                rwa [h2]⟩)
          else 0) =
        ∑ k ∈ S,
          if hk : k ≤ 0 then
            DirectSum.of (L.GrM p q) (-k).toNat
              (L.mkGrM p q (-k).toNat ⟨h.1 k, by
                have h1 := L.extReesMod_coeff_mem p q h k
                have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
                rwa [h2]⟩)
          else 0 := fun h hsub ↦ by
      refine Finset.sum_subset hsub fun k _ hk ↦ ?_
      have hk0 : h.1 k = 0 := Finsupp.notMem_support_iff.mp hk
      split_ifs with hkle
      · have hzero : L.mkGrM p q (-k).toNat ⟨h.1 k, by
            have h1 := L.extReesMod_coeff_mem p q h k
            have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
            rwa [h2]⟩ = 0 := by
          rw [L.mkGrM_eq_zero_iff]; dsimp only; rw [hk0]; exact zero_mem _
        rw [hzero, map_zero]
      · rfl
    rw [hsum_eq (m₁ + m₂) Finsupp.support_add, hsum_eq m₁ Finset.subset_union_left,
      hsum_eq m₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [← map_add]; congr 1
    · simp

/-- Coordinate formula for `extReesModToGrModRaw`. -/
private theorem extReesModToGrModRaw_apply {p q : ℕ} (m : L.extReesMod p q) (n : ℕ) :
    (L.extReesModToGrModRaw m) n =
      L.mkGrM p q n ⟨m.1 (-(n : ℤ)), by simpa using L.extReesMod_coeff_mem p q m (-(n : ℤ))⟩ := by
  change (∑ k ∈ m.1.support,
    if hk : k ≤ 0 then
      DirectSum.of (L.GrM p q) (-k).toNat
        (L.mkGrM p q (-k).toNat ⟨m.1 k, by
          have h1 := L.extReesMod_coeff_mem p q m k
          have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          rwa [h2]⟩)
    else 0) n = _
  rw [directSum_finset_sum_apply]
  by_cases hmem : -(n : ℤ) ∈ m.1.support
  · rw [Finset.sum_eq_single (-(n : ℤ))]
    · have hle : -(n : ℤ) ≤ 0 := by omega
      simp only [hle, ↓reduceDIte]
      have htn : (-(-(n : ℤ))).toNat = n := by simp
      have hof : ∀ {i j : ℕ} (heq : i = j) (x : L.GrM p q i),
          (DirectSum.of (L.GrM p q) i x) j = heq ▸ x := by
        rintro i _ rfl x; exact DirectSum.of_eq_same i x
      have hmk : ∀ {i j : ℕ} (heq : i = j) (x : L.M) (hx : x ∈ L.GM p q i),
          heq ▸ L.mkGrM p q i ⟨x, hx⟩ = L.mkGrM p q j ⟨x, heq ▸ hx⟩ := by
        rintro i _ rfl x hx; rfl
      rw [hof htn, hmk htn]
    · intro k _ hkn
      split_ifs with hkle
      · exact DirectSum.of_eq_of_ne (-k).toNat n _ (by omega)
      · rfl
    · intro habs; exact absurd hmem habs
  · have h0 : m.1 (-(n : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hmem
    have hM0 : L.mkGrM p q n ⟨m.1 (-(n : ℤ)),
        by simpa using L.extReesMod_coeff_mem p q m (-(n : ℤ))⟩ = 0 := by
      rw [L.mkGrM_eq_zero_iff]; dsimp only; rw [h0]; exact zero_mem _
    rw [hM0]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≠ -(n : ℤ) := fun heq ↦ hmem (heq ▸ hk)
    split_ifs with hkle
    · exact DirectSum.of_eq_of_ne (-k).toNat n _ (by omega)
    · rfl

/-- Value of `extReesModToGrModRaw` on a single term `extModSingle (-n) x`. -/
private theorem extReesModToGrModRaw_single_neg {p q : ℕ} (n : ℕ) (x : L.M)
    (hx : x ∈ L.GM p q n) :
    L.extReesModToGrModRaw (L.extModSingle p q (-(n : ℤ)) x (by simpa using hx)) =
      DirectSum.of (L.GrM p q) n (L.mkGrM p q n ⟨x, hx⟩) := by
  ext m
  rw [L.extReesModToGrModRaw_apply]
  by_cases hnm : n = m
  · subst hnm
    simp only [extModSingle_coe, Finsupp.single_eq_same, DirectSum.of_eq_same]
  · have hne : (-(n : ℤ)) ≠ (-(m : ℤ)) := by omega
    rw [DirectSum.of_eq_of_ne n m _ (Ne.symm hnm), L.mkGrM_eq_zero_iff]
    dsimp only
    rw [extModSingle_coe, Finsupp.single_eq_of_ne hne.symm]
    exact zero_mem _

/-- `extReesModToGrModRaw` is surjective. -/
private theorem extReesModToGrModRaw_surj {p q : ℕ} :
    Function.Surjective (L.extReesModToGrModRaw (p := p) (q := q)) := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨m₁, rfl⟩ := ih₁; obtain ⟨m₂, rfl⟩ := ih₂
    exact ⟨m₁ + m₂, map_add _ _ _⟩
  | of n y =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨L.extModSingle p q (-(n : ℤ)) x (by simpa using hx),
      L.extReesModToGrModRaw_single_neg n x hx⟩

/-- `extReesModToGrModRaw` is semilinear over `extReesToGrRing ∘ extReesMk`. -/
private theorem extReesModToGrModRaw_smul {p q : ℕ} (hpq : 2 * q < p)
    (f : L.extReesSubalg p q) (m : L.extReesMod p q) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    L.extReesModToGrModRaw (f • m) =
      L.extReesToGrRing hpq (L.extReesMk f) • L.extReesModToGrModRaw m := by
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  ext n
  rw [L.extReesModToGrModRaw_apply]
  have hf_sum : L.extReesToGrRing hpq (L.extReesMk f) =
      ∑ a ∈ f.1.coeff.support,
        if ha : a ≤ 0 then
          DirectSum.of (L.GrR p q) (-a).toNat
            (L.mkGrR p q (-a).toNat ⟨f.1.coeff a, by
              have h1 := L.extReesSubalg_coeff_mem p q f a
              have h2 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
              rwa [h2]⟩)
        else 0 := by
    ext k
    rw [L.extReesToGrRing_mk_apply, directSum_finset_sum_apply]
    by_cases hmem : -(k : ℤ) ∈ f.1.coeff.support
    · rw [Finset.sum_eq_single (-(k : ℤ))]
      · have hle : -(k : ℤ) ≤ 0 := by omega
        simp only [hle, ↓reduceDIte]
        have htn : (-(-(k : ℤ))).toNat = k := by simp
        have hof : ∀ {i j : ℕ} (heq : i = j) (x : L.GrR p q i),
            (DirectSum.of (L.GrR p q) i x) j = heq ▸ x := by
          rintro i _ rfl x; exact DirectSum.of_eq_same i x
        have hmk : ∀ {i j : ℕ} (heq : i = j) (r : L.R) (hr : r ∈ L.G p q i),
            heq ▸ L.mkGrR p q i ⟨r, hr⟩ = L.mkGrR p q j ⟨r, heq ▸ hr⟩ := by
          rintro i _ rfl r hr; rfl
        rw [hof htn, hmk htn]
      · intro a _ hak
        split_ifs with ha
        · exact DirectSum.of_eq_of_ne (-a).toNat k _ (by omega)
        · rfl
      · intro habs; exact absurd hmem habs
    · have h0 : f.1.coeff (-(k : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hmem
      have hR0 : L.mkGrR p q k ⟨f.1.coeff (-(k : ℤ)),
          by simpa using L.extReesSubalg_coeff_mem p q f (-(k : ℤ))⟩ = 0 := by
        rw [L.mkGrR_eq_zero_iff]; dsimp only; rw [h0]; exact zero_mem _
      rw [hR0]
      symm
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hak : a ≠ -(k : ℤ) := fun heq ↦ hmem (heq ▸ ha)
      split_ifs with hale
      · exact DirectSum.of_eq_of_ne (-a).toNat k _ (by omega)
      · rfl
  have hm_sum : L.extReesModToGrModRaw m =
      ∑ b ∈ m.1.support,
        if hb : b ≤ 0 then
          DirectSum.of (L.GrM p q) (-b).toNat
            (L.mkGrM p q (-b).toNat ⟨m.1 b, by
              have h1 := L.extReesMod_coeff_mem p q m b
              have h2 : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
              rwa [h2]⟩)
        else 0 := rfl
  rw [hf_sum, hm_sum, Finset.sum_smul]
  simp_rw [Finset.smul_sum]
  rw [directSum_finset_sum_apply]
  simp_rw [directSum_finset_sum_apply]
  have hfm_apply : (f • m).1 (-(n : ℤ)) =
      ∑ a ∈ f.1.coeff.support, ∑ b ∈ m.1.support,
        if a + b = -(n : ℤ) then f.1.coeff a • m.1 b else 0 :=
    L.extReesMod_smul_apply p q f m (-(n : ℤ))
  have hmk_sum : L.mkGrM p q n ⟨(f • m).1 (-(n : ℤ)),
        by simpa using L.extReesMod_coeff_mem p q (f • m) (-(n : ℤ))⟩ =
      ∑ a ∈ f.1.coeff.support, ∑ b ∈ m.1.support,
        if hab : a + b = -(n : ℤ) then
          L.mkGrM p q n ⟨f.1.coeff a • m.1 b, by
            have h1 := L.smul_mem_GM p q (L.extReesSubalg_coeff_mem p q f a)
              (L.extReesMod_coeff_mem p q m b)
            exact L.GM_antitone p q (by omega) h1⟩
        else 0 := by
    have hsub_eq : (⟨(f • m).1 (-(n : ℤ)),
          by simpa using L.extReesMod_coeff_mem p q (f • m) (-(n : ℤ))⟩ : L.GM p q n) =
        ∑ a ∈ f.1.coeff.support, ∑ b ∈ m.1.support,
          if hab : a + b = -(n : ℤ) then
            (⟨f.1.coeff a • m.1 b, by
              have h1 := L.smul_mem_GM p q (L.extReesSubalg_coeff_mem p q f a)
                (L.extReesMod_coeff_mem p q m b)
              exact L.GM_antitone p q (by omega) h1⟩ : L.GM p q n)
          else 0 := by
      apply Subtype.ext
      change (f • m).1 (-(n : ℤ)) = Submodule.subtype (L.GM p q n) _
      rw [hfm_apply, map_sum]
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
    · simp only [ha, hb, ↓reduceDIte, L.grMod_of_smul_of, L.grMSmul_mk]
      by_cases hab : a + b = -(n : ℤ)
      · simp only [hab, ↓reduceDIte]
        have hdeg : (-a).toNat + (-b).toNat = n := by omega
        have hof : ∀ {i j : ℕ} (heq : i = j) (x : L.GrM p q i),
            (DirectSum.of (L.GrM p q) i x) j = heq ▸ x := by
          rintro i _ rfl x; exact DirectSum.of_eq_same i x
        have hmk : ∀ {i j : ℕ} (heq : i = j) (x : L.M) (hx : x ∈ L.GM p q i),
            heq ▸ L.mkGrM p q i ⟨x, hx⟩ = L.mkGrM p q j ⟨x, heq ▸ hx⟩ := by
          rintro i _ rfl x hx; rfl
        rw [hof hdeg, hmk hdeg]
      · simp only [hab, ↓reduceDIte]
        have hne : (-a).toNat + (-b).toNat ≠ n := by omega
        exact (DirectSum.of_eq_of_ne _ n _ hne.symm).symm
    · simp only [ha, hb, ↓reduceDIte, smul_zero, DFinsupp.zero_apply]
      by_cases hab : a + b = -(n : ℤ)
      · simp only [hab, ↓reduceDIte, L.mkGrM_eq_zero_iff]
        have hm0 : m.1 b ∈ L.GM p q 0 := by rw [L.GM_of_nonpos p q le_rfl]; trivial
        have h1 := L.smul_mem_GM p q (L.extReesSubalg_coeff_mem p q f a) hm0
        exact L.GM_antitone p q (by omega) h1
      · simp only [hab, ↓reduceDIte]
  · simp only [ha, ↓reduceDIte, zero_smul, DFinsupp.zero_apply]
    by_cases hab : a + b = -(n : ℤ)
    · simp only [hab, ↓reduceDIte, L.mkGrM_eq_zero_iff]
      have hf0 : f.1.coeff a ∈ L.G p q 0 := by rw [L.G_of_nonpos p q le_rfl]; trivial
      have h1 := L.smul_mem_GM p q hf0 (L.extReesMod_coeff_mem p q m b)
      exact L.GM_antitone p q (by omega) h1
    · simp only [hab, ↓reduceDIte]

/-- Kernel of `extReesModToGrModRaw` is precisely `extU • extReesMod`. -/
private theorem extReesModToGrModRaw_eq_zero_iff {p q : ℕ} (m : L.extReesMod p q) :
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    L.extReesModToGrModRaw m = 0 ↔ ∃ y : L.extReesMod p q, m = L.extU p q • y := by
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  dsimp only
  have h1 : (∃ y : L.extReesMod p q, m = L.extU p q • y) ↔
      ∀ k : ℤ, m.1 k ∈ L.GM p q ((1 : ℕ) - k) := by
    simpa [pow_one] using L.extU_pow_smul_dvd_iff p q 1 m
  rw [h1]
  constructor
  · intro h0 k
    by_cases hk : k ≤ 0
    · have hn := congrArg (fun z : L.GrMod p q ↦ z (-k).toNat) h0
      rw [L.extReesModToGrModRaw_apply, DFinsupp.zero_apply, L.mkGrM_eq_zero_iff] at hn
      dsimp only at hn
      have htn : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hnk : -(((-k).toNat : ℤ)) = k := by omega
      rw [hnk] at hn
      exact L.GM_antitone p q (by omega) hn
    · rw [L.GM_of_nonpos p q (by omega)]; trivial
  · intro hm
    ext n
    rw [L.extReesModToGrModRaw_apply, DFinsupp.zero_apply, L.mkGrM_eq_zero_iff]
    exact L.GM_antitone p q (by omega) (hm (-(n : ℤ)))

/-- Abstract Part A: if `π_u : C' →+* R'` is surjective with `ker π_u = span {u'}` and `u'^d' = 0`,
and `φ : N →+ M` is surjective, `π_u`-semilinear, with `ker φ = u' • N`, then pulling back a
minimal prime `𝔮` of `Ann_{R'}(M)` along `π_u` yields a minimal prime of `Ann_{C'}(N)`. -/
private theorem minimalPrime_comap_of_nilpotent {C' R' N M : Type u} [CommRing C'] [CommRing R']
    [AddCommGroup N] [Module C' N] [AddCommGroup M] [Module R' M]
    (π_u : C' →+* R') (u' : C') (d' : ℕ)
    (hu'_pow : u' ^ d' = 0) (hker_πu : RingHom.ker π_u = Ideal.span {u'})
    (hsurj_πu : Function.Surjective π_u)
    (φ : N →+ M) (hφ_surj : Function.Surjective φ)
    (hφ_smul : ∀ (c : C') (x : N), φ (c • x) = π_u c • φ x)
    (hφ_eq_zero : ∀ x : N, φ x = 0 ↔ ∃ y : N, x = u' • y)
    (𝔮 : Ideal R') (h𝔮 : 𝔮 ∈ (Module.annihilator R' M).minimalPrimes) :
    𝔮.comap π_u ∈ (Module.annihilator C' N).minimalPrimes := by
  let 𝔮' : Ideal C' := 𝔮.comap π_u
  have h𝔮_prime : 𝔮.IsPrime := h𝔮.1.1
  have h𝔮'_prime : 𝔮'.IsPrime := Ideal.IsPrime.comap π_u
  have hAnn_le : Module.annihilator C' N ≤ 𝔮' := by
    intro c hc
    change π_u c ∈ 𝔮
    refine h𝔮.1.2 (Module.mem_annihilator.mpr fun z ↦ ?_)
    obtain ⟨x, rfl⟩ := hφ_surj z
    rw [← hφ_smul, Module.mem_annihilator.mp hc x, map_zero]
  refine ⟨⟨h𝔮'_prime, hAnn_le⟩, fun 𝔭' ⟨h𝔭'_prime, hAnn_p'⟩ hle ↦ ?_⟩
  have hu'_mem : u' ∈ 𝔭' := h𝔭'_prime.mem_of_pow_mem d' (hu'_pow.symm ▸ 𝔭'.zero_mem)
  have hker_le : RingHom.ker π_u ≤ 𝔭' := by
    rw [hker_πu, Ideal.span_singleton_le_iff_mem]; exact hu'_mem
  let 𝔭 : Ideal R' := 𝔭'.map π_u
  have hcomap_p : 𝔭.comap π_u = 𝔭' := Ideal.comap_map_of_surjective' π_u hsurj_πu 𝔭' |>.trans
    (sup_eq_left.mpr hker_le)
  have h𝔭_prime : 𝔭.IsPrime := Ideal.map_isPrime_of_surjective hsurj_πu hker_le
  have hAnnG_le : Module.annihilator R' M ≤ 𝔭 := by
    intro a ha
    obtain ⟨c, rfl⟩ := hsurj_πu a
    have hc_pow : c ^ d' ∈ Module.annihilator C' N := by
      rw [Module.mem_annihilator]
      have hstep : ∀ (k : ℕ) (x : N), ∃ y : N, c ^ k • x = u' ^ k • y := by
        intro k
        induction k with
        | zero => intro x; exact ⟨x, by simp⟩
        | succ k ih =>
          intro x
          obtain ⟨y, hy⟩ := ih x
          have hcy0 : φ (c • y) = 0 := by rw [hφ_smul, Module.mem_annihilator.mp ha]
          obtain ⟨z, hz⟩ := (hφ_eq_zero (c • y)).mp hcy0
          refine ⟨z, ?_⟩
          rw [pow_succ', mul_smul, hy, smul_comm, hz, ← mul_smul, ← pow_succ]
      intro x
      obtain ⟨y, hy⟩ := hstep d' x
      rw [hy, hu'_pow, zero_smul]
    have hc_mem : c ∈ 𝔭' := h𝔭'_prime.mem_of_pow_mem d' (hAnn_p' hc_pow)
    exact Ideal.mem_map_of_mem π_u hc_mem
  have h𝔭_le_𝔮 : 𝔭 ≤ 𝔮 := Ideal.map_le_iff_le_comap.mpr hle
  have h𝔮_le_𝔭 : 𝔮 ≤ 𝔭 := h𝔮.2 ⟨h𝔭_prime, hAnnG_le⟩ h𝔭_le_𝔮
  rw [← hcomap_p]
  exact Ideal.comap_mono h𝔮_le_𝔭

/-- Abstract Part B1: base length comparison `length_{C'_{𝔮'}}(N_{𝔮'} / u' N_{𝔮'}) =
length_{R'_𝔮}(M_𝔮)` via an explicit `OrderIso` of submodule lattices. -/
private theorem length_mod_u_eq_quot {C' R' N M : Type u} [CommRing C'] [CommRing R']
    [AddCommGroup N] [Module C' N] [AddCommGroup M] [Module R' M]
    (π_u : C' →+* R') (u' : C') (hker_πu : RingHom.ker π_u = Ideal.span {u'})
    (hsurj_πu : Function.Surjective π_u)
    (φ : N →+ M) (hφ_surj : Function.Surjective φ)
    (hφ_smul : ∀ (c : C') (x : N), φ (c • x) = π_u c • φ x)
    (hφ_eq_zero : ∀ x : N, φ x = 0 ↔ ∃ y : N, x = u' • y)
    (𝔮 : Ideal R') [h𝔮_prime : 𝔮.IsPrime] :
    have _ : (𝔮.comap π_u).IsPrime := Ideal.IsPrime.comap π_u
    let Cp := Localization.AtPrime (𝔮.comap π_u)
    let Np := LocalizedModule (𝔮.comap π_u).primeCompl N
    let up : Cp := algebraMap C' Cp u'
    Module.length Cp (Np ⧸ LinearMap.range (LinearMap.lsmul Cp Np (up ^ 1))) =
      Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl M) := by
  let 𝔮' : Ideal C' := 𝔮.comap π_u
  have h𝔮'_prime : 𝔮'.IsPrime := Ideal.IsPrime.comap π_u
  let Cp := Localization.AtPrime 𝔮'
  let Gp := Localization.AtPrime 𝔮
  let Np := LocalizedModule 𝔮'.primeCompl N
  let Mp := LocalizedModule 𝔮.primeCompl M
  let up : Cp := algebraMap C' Cp u'
  let L1 : Submodule Cp Np := LinearMap.range (LinearMap.lsmul Cp Np (up ^ 1))
  have hmap_sub : 𝔮'.primeCompl ≤ Submonoid.comap π_u 𝔮.primeCompl := fun y hy ↦ hy
  let π_loc : Cp →+* Gp := IsLocalization.map Gp π_u hmap_sub
  have hπ_loc_surj : Function.Surjective π_loc := fun z ↦ by
    induction z using Localization.induction_on with
    | H a_t =>
      rcases a_t with ⟨a, t⟩
      obtain ⟨c, rfl⟩ := hsurj_πu a
      obtain ⟨s, hs⟩ := hsurj_πu t.1
      have hs' : s ∈ 𝔮'.primeCompl := fun hmem ↦ t.2 (by rw [← hs]; exact hmem)
      refine ⟨Localization.mk c ⟨s, hs'⟩, ?_⟩
      rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
      dsimp only [π_loc]
      rw [IsLocalization.map_mk' hmap_sub]
      congr 1; exact Subtype.ext hs
  let ψ_raw : Np → Mp := fun x ↦
    LocalizedModule.liftOn x
      (fun a ↦ LocalizedModule.mk (φ a.1) ⟨π_u a.2.1, a.2.2⟩)
      (fun ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h ↦ by
        rcases h with ⟨v, hv⟩
        rw [LocalizedModule.mk_eq]
        refine ⟨⟨π_u v.1, v.2⟩, ?_⟩
        simp only [Submonoid.smul_def] at hv ⊢
        have hmap := congrArg φ hv
        simpa only [hφ_smul] using hmap)
  have hψ_add : ∀ x₁ x₂, ψ_raw (x₁ + x₂) = ψ_raw x₁ + ψ_raw x₂ := fun x₁ x₂ ↦ by
    induction x₁ using LocalizedModule.induction_on with
    | h m₁ s₁ =>
      induction x₂ using LocalizedModule.induction_on with
      | h m₂ s₂ =>
        rw [LocalizedModule.mk_add_mk]
        change LocalizedModule.mk (φ (s₂.1 • m₁ + s₁.1 • m₂)) ⟨π_u (s₁.1 * s₂.1), _⟩ =
          LocalizedModule.mk (φ m₁) ⟨π_u s₁.1, s₁.2⟩ +
          LocalizedModule.mk (φ m₂) ⟨π_u s₂.1, s₂.2⟩
        rw [LocalizedModule.mk_add_mk, map_add, hφ_smul, hφ_smul]
        congr 1; exact Subtype.ext (map_mul _ _ _)
  have hψ_smul : ∀ (c : Cp) (x : Np), ψ_raw (c • x) = π_loc c • ψ_raw x := fun c x ↦ by
    induction c using Localization.induction_on with
    | H r_t =>
      rcases r_t with ⟨r, t⟩
      induction x using LocalizedModule.induction_on with
      | h m s =>
        rw [LocalizedModule.mk_smul_mk]
        change LocalizedModule.mk (φ (r • m)) ⟨π_u (t.1 * s.1), _⟩ =
          π_loc (Localization.mk r t) • LocalizedModule.mk (φ m) ⟨π_u s.1, s.2⟩
        have hmap : π_loc (Localization.mk r t) = Localization.mk (π_u r) ⟨π_u t.1, t.2⟩ := by
          rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
          exact IsLocalization.map_mk' hmap_sub r t
        rw [hmap, LocalizedModule.mk_smul_mk, hφ_smul]
        congr 1; exact Subtype.ext (map_mul _ _ _)
  have hψ_surj : Function.Surjective ψ_raw := fun y ↦ by
    induction y using LocalizedModule.induction_on with
    | h z t =>
      obtain ⟨x, rfl⟩ := hφ_surj z
      obtain ⟨s, hs⟩ := hsurj_πu t.1
      have hs' : s ∈ 𝔮'.primeCompl := fun hmem ↦ t.2 (by rw [← hs]; exact hmem)
      refine ⟨LocalizedModule.mk x ⟨s, hs'⟩, ?_⟩
      change LocalizedModule.mk (φ x) ⟨π_u s, _⟩ = LocalizedModule.mk (φ x) t
      congr 1; exact Subtype.ext hs
  have hψ_ker : ∀ x : Np, ψ_raw x = 0 ↔ x ∈ L1 := fun x ↦ by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change LocalizedModule.mk (φ m) ⟨π_u s.1, s.2⟩ = 0 ↔ LocalizedModule.mk m s ∈ L1
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      constructor
      · rintro ⟨t, ht⟩
        simp only [Submonoid.smul_def, one_smul, smul_zero] at ht
        obtain ⟨v, hv⟩ := hsurj_πu t.1
        have hv' : v ∈ 𝔮'.primeCompl := fun hmem ↦ t.2 (by rw [← hv]; exact hmem)
        have h0 : φ (v • m) = 0 := by rw [hφ_smul, hv]; exact ht
        obtain ⟨y, hy⟩ := (hφ_eq_zero (v • m)).mp h0
        refine ⟨LocalizedModule.mk y (⟨v, hv'⟩ * s), ?_⟩
        change up ^ 1 • LocalizedModule.mk y (⟨v, hv'⟩ * s) = LocalizedModule.mk m s
        dsimp only [up]
        rw [pow_one, ← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul,
          LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, mul_smul]
        rw [← hy, smul_comm]
      · rintro ⟨y, hy⟩
        have h0 : ψ_raw (LocalizedModule.mk m s) = 0 := by
          rw [← hy]
          change ψ_raw (up ^ 1 • y) = 0
          rw [hψ_smul, pow_one]
          have hup0 : π_loc up = 0 := by
            dsimp only [π_loc, up]
            rw [IsLocalization.map_eq hmap_sub]
            have hu0 : π_u u' = 0 := by
              rw [← RingHom.mem_ker, hker_πu]; exact Ideal.subset_span rfl
            rw [hu0, map_zero]
          rw [hup0, zero_smul]
        change LocalizedModule.mk (φ m) ⟨π_u s.1, s.2⟩ = 0 at h0
        rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
        exact h0
  let ψ : (Np ⧸ L1) → Mp :=
    Quotient.lift ψ_raw (fun x₁ x₂ h ↦ by
      have hsub : x₁ - x₂ ∈ L1 := (Submodule.quotientRel_def _).mp h
      have h0 : ψ_raw (x₁ - x₂) = 0 := (hψ_ker _).mpr hsub
      have hadd := hψ_add (x₁ - x₂) x₂
      rw [sub_add_cancel, h0, zero_add] at hadd
      exact hadd)
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      rw [Submodule.Quotient.eq, ← hψ_ker]
      have hadd := hψ_add (x₁ - x₂) x₂
      rw [sub_add_cancel] at hadd
      have heq : ψ_raw x₁ = ψ_raw x₂ := h
      rw [heq] at hadd
      exact add_right_cancel (b := ψ_raw x₂) (by rw [zero_add]; exact hadd.symm)
    · obtain ⟨x, rfl⟩ := hψ_surj y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hψ_add' : ∀ q₁ q₂, ψ (q₁ + q₂) = ψ q₁ + ψ q₂ := fun q₁ q₂ ↦ by
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    exact hψ_add x₁ x₂
  have hψ_smul' : ∀ (c : Cp) (q : Np ⧸ L1), ψ (c • q) = π_loc c • ψ q := fun c q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact hψ_smul c x
  have hψ_zero' : ψ 0 = 0 := by
    have h := hψ_smul' 0 0; simpa only [zero_smul, map_zero] using h
  let fwdSub : Submodule Cp (Np ⧸ L1) → Submodule Gp Mp := fun S ↦
    { carrier := ψ '' S
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, S.add_mem ha hb, hψ_add' a b⟩
      zero_mem' := ⟨0, S.zero_mem, hψ_zero'⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        obtain ⟨c', rfl⟩ := hπ_loc_surj c
        exact ⟨c' • a, S.smul_mem c' ha, hψ_smul' c' a⟩ }
  let bwdSub : Submodule Gp Mp → Submodule Cp (Np ⧸ L1) := fun T ↦
    { carrier := ψ ⁻¹' T
      add_mem' := fun ha hb ↦ by
        change ψ (_ + _) ∈ T; rw [hψ_add']; exact T.add_mem ha hb
      zero_mem' := by change ψ 0 ∈ T; rw [hψ_zero']; exact T.zero_mem
      smul_mem' := fun c _ ha ↦ by
        change ψ (c • _) ∈ T; rw [hψ_smul']; exact T.smul_mem (π_loc c) ha }
  let eSub : Submodule Cp (Np ⧸ L1) ≃o Submodule Gp Mp :=
    { toFun := fwdSub
      invFun := bwdSub
      left_inv := fun S ↦ by
        ext x
        constructor
        · rintro ⟨y, hy, hxy⟩; exact (hψ_bij.1 hxy) ▸ hy
        · intro hx; exact ⟨x, hx, rfl⟩
      right_inv := fun T ↦ by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          obtain ⟨x, rfl⟩ := hψ_bij.2 y
          exact ⟨x, hy, rfl⟩
      map_rel_iff' := fun {S₁ S₂} ↦ by
        constructor
        · intro h x hx
          rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hxy⟩
          exact (hψ_bij.1 hxy) ▸ hy
        · rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso eSub

/-- Abstract Part B2: nilpotent filtration length formula `length(N_{𝔮'}) = d' * length(N_{𝔮'}/u')`
under `u' ^ d' = 0` and the cancellation law `r < d' → u'^r • x = u'^(r+1) • y → x ∈ u' • N`. -/
private theorem length_nilpotent_u_mul {C' N : Type u} [CommRing C']
    [AddCommGroup N] [Module C' N] (u' : C') (d' : ℕ)
    (hu'_pow : u' ^ d' = 0)
    (hu_cancel : ∀ {r : ℕ}, r < d' → ∀ (x y : N),
      u' ^ r • x = u' ^ (r + 1) • y → ∃ z : N, x = u' • z)
    (𝔮' : Ideal C') [h𝔮'_prime : 𝔮'.IsPrime] :
    let Cp := Localization.AtPrime 𝔮'
    let Np := LocalizedModule 𝔮'.primeCompl N
    let up : Cp := algebraMap C' Cp u'
    Module.length Cp Np =
      (d' : ℕ) * Module.length Cp (Np ⧸ LinearMap.range (LinearMap.lsmul Cp Np (up ^ 1))) := by
  let Cp := Localization.AtPrime 𝔮'
  let Np := LocalizedModule 𝔮'.primeCompl N
  let up : Cp := algebraMap C' Cp u'
  let Lsub : ℕ → Submodule Cp Np := fun r ↦ LinearMap.range (LinearMap.lsmul Cp Np (up ^ r))
  have hLsub_zero : Lsub 0 = ⊤ := by
    ext x; simp only [Lsub, pow_zero, LinearMap.mem_range, LinearMap.lsmul_apply, one_smul,
      Submodule.mem_top, iff_true]
    exact ⟨x, rfl⟩
  have hLsub_d' : Lsub d' = ⊥ := by
    ext x
    simp only [Lsub, LinearMap.mem_range, LinearMap.lsmul_apply, Submodule.mem_bot]
    have hup_d' : up ^ d' = 0 := by rw [← map_pow, hu'_pow, map_zero]
    rw [hup_d']
    constructor
    · rintro ⟨y, rfl⟩; exact zero_smul _ _
    · rintro rfl; exact ⟨0, zero_smul _ _⟩
  have hLsub_anti : ∀ r, Lsub (r + 1) ≤ Lsub r := fun r x ⟨y, hy⟩ ↦
    ⟨up • y, by
      dsimp only [LinearMap.lsmul_apply] at hy ⊢
      rw [← hy, ← mul_smul, ← pow_succ]⟩
  have hquot_iso : ∀ r < d',
      Module.length Cp (Lsub r ⧸ (Lsub (r + 1)).comap (Lsub r).subtype) =
        Module.length Cp (Np ⧸ Lsub 1) := by
    intro r hr
    let g : Np →ₗ[Cp] Lsub r :=
      { toFun := fun x ↦ ⟨up ^ r • x, ⟨x, rfl⟩⟩
        map_add' := fun x y ↦ by apply Subtype.ext; exact smul_add _ x y
        map_smul' := fun c x ↦ by
          apply Subtype.ext
          simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
          exact smul_comm _ c x }
    let f : Np →ₗ[Cp] (Lsub r ⧸ (Lsub (r + 1)).comap (Lsub r).subtype) :=
      (Submodule.mkQ _).comp g
    have hf_surj : Function.Surjective f := fun qx ↦ by
      obtain ⟨⟨x, ⟨y, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ qx
      exact ⟨y, rfl⟩
    have hf_ker : LinearMap.ker f = Lsub 1 := by
      ext x
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (g x) = 0 ↔ x ∈ Lsub 1
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨y, hy⟩
        induction x using LocalizedModule.induction_on with
        | h m s =>
          induction y using LocalizedModule.induction_on with
          | h m' t =>
            have hup_smul : ∀ (k : ℕ) (w : N) (v : 𝔮'.primeCompl),
                up ^ k • LocalizedModule.mk w v =
                  LocalizedModule.mk (u' ^ k • w) v := fun k w v ↦ by
              rw [← map_pow, ← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk,
                one_mul]
            change up ^ (r + 1) • LocalizedModule.mk m' t = up ^ r • LocalizedModule.mk m s at hy
            rw [hup_smul (r + 1) m' t, hup_smul r m s, LocalizedModule.mk_eq] at hy
            rcases hy with ⟨v, hv⟩
            have hv' : u' ^ r • ((v.1 * t.1) • m) = u' ^ (r + 1) • ((v.1 * s.1) • m') := by
              simp only [Submonoid.smul_def] at hv
              calc u' ^ r • ((v.1 * t.1) • m)
                  = v.1 • t.1 • (u' ^ r • m) := by
                    rw [← mul_smul, ← mul_smul, ← mul_smul]; congr 1; ring
                _ = v.1 • s.1 • (u' ^ (r + 1) • m') := hv.symm
                _ = u' ^ (r + 1) • ((v.1 * s.1) • m') := by
                  rw [← mul_smul, ← mul_smul, ← mul_smul]; congr 1; ring
            obtain ⟨z, hz⟩ := hu_cancel hr _ _ hv'
            refine ⟨LocalizedModule.mk z (v * t * s), ?_⟩
            change up ^ 1 • LocalizedModule.mk z (v * t * s) = LocalizedModule.mk m s
            rw [hup_smul 1 z (v * t * s), pow_one, LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul]
            rw [mul_comm (v.1 * t.1) s.1, mul_smul s.1 (v.1 * t.1), hz]
      · rintro ⟨y, rfl⟩
        exact ⟨y, by change up ^ (r + 1) • y = up ^ r • (up ^ 1 • y); rw [pow_one, ← mul_smul,
          ← pow_succ]⟩
    let e := (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans
      (f.quotKerEquivOfSurjective hf_surj)
    exact (LinearEquiv.length_eq e).symm
  have hlen_rem : ∀ k ≤ d',
      Module.length Cp (Lsub (d' - k)) = (k : ℕ) * Module.length Cp (Np ⧸ Lsub 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hLsub_d', Nat.cast_zero, zero_mul]
      exact Module.length_eq_zero_iff.mpr inferInstance
    | succ k ih =>
      intro hk
      have hlt : d' - (k + 1) < d' := by omega
      have hsucc : d' - (k + 1) + 1 = d' - k := by omega
      let S_big := Lsub (d' - (k + 1))
      let S_small : Submodule Cp S_big := (Lsub (d' - (k + 1) + 1)).comap S_big.subtype
      have hinj : Function.Injective S_small.subtype := Submodule.injective_subtype _
      have hsurj : Function.Surjective (Submodule.mkQ S_small) := Submodule.mkQ_surjective _
      have hexact : Function.Exact S_small.subtype (Submodule.mkQ S_small) :=
        LinearMap.exact_subtype_mkQ S_small
      have hadd := Module.length_eq_add_of_exact S_small.subtype (Submodule.mkQ S_small)
        hinj hsurj hexact
      have hsmall_iso : S_small ≃ₗ[Cp] Lsub (d' - k) := by
        rw [← hsucc]
        exact Submodule.comapSubtypeEquivOfLe (hLsub_anti (d' - (k + 1)))
      have hlen_small : Module.length Cp S_small = (k : ℕ) * Module.length Cp (Np ⧸ Lsub 1) := by
        rw [LinearEquiv.length_eq hsmall_iso, ih (by omega)]
      have hlen_quot : Module.length Cp (S_big ⧸ S_small) = Module.length Cp (Np ⧸ Lsub 1) :=
        hquot_iso (d' - (k + 1)) hlt
      rw [hadd, hlen_small, hlen_quot, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have htop_len : Module.length Cp Np = Module.length Cp (Lsub 0) := by
    rw [hLsub_zero]
    exact (LinearEquiv.length_eq Submodule.topEquiv).symm
  dsimp only
  rw [htop_len, ← Nat.sub_self d']
  exact hlen_rem d' le_rfl

/-- Minimal prime and localized length formula for `D' = extReesDeformation hq hpq` on `extReesMod`:
for `𝔮' = 𝔮.comap (extReesToGrRing hpq)`, `𝔮'` is a minimal prime of `Ann_{C'}(D'.ModTrunc M' 0)`
and its localized length equals `(p - 2 * q) * length_{GrRing_𝔮}(GrMod_𝔮)`. -/
theorem extReesPrime_and_length {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    let D' := L.extReesDeformation hq hpq
    ∀ (𝔮 : Ideal (L.GrRing p q))
      (h𝔮 : 𝔮 ∈ (Module.annihilator (L.GrRing p q) (L.GrMod p q)).minimalPrimes),
      let 𝔮' : Ideal (L.extReesQuot p q) := 𝔮.comap (L.extReesToGrRing hpq)
      have _ : 𝔮.IsPrime := h𝔮.1.1
      have _ : 𝔮'.IsPrime := Ideal.IsPrime.comap (L.extReesToGrRing hpq)
      𝔮' ∈ (Module.annihilator (L.extReesQuot p q)
        (D'.ModTrunc (L.extReesMod p q) 0)).minimalPrimes ∧
      Module.length (Localization.AtPrime 𝔮')
        (LocalizedModule 𝔮'.primeCompl (D'.ModTrunc (L.extReesMod p q) 0)) =
        (p - 2 * q : ℕ) *
          Module.length (Localization.AtPrime 𝔮)
            (LocalizedModule 𝔮.primeCompl (L.GrMod p q)) := by
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
  let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
  let D' := L.extReesDeformation hq hpq
  dsimp only
  intro 𝔮 h𝔮
  let C' := L.extReesQuot p q
  let M' := L.extReesMod p q
  let N := D'.ModTrunc M' 0
  let π_u : C' →+* L.GrRing p q := L.extReesToGrRing hpq
  let u' : C' := L.extReesMk (L.extU p q)
  let d' : ℕ := p - 2 * q
  have hd'_pos : 1 ≤ d' := by omega
  have h𝔮_prime : 𝔮.IsPrime := h𝔮.1.1
  have hu'_pow : u' ^ d' = 0 := by
    change (L.extReesMk (L.extU p q)) ^ (p - 2 * q) = 0
    rw [← map_pow, ← L.extReesDeformation_π hq hpq, D'.ker_π]
    exact ⟨1, by rw [mul_one, L.extReesDeformation_s hq hpq]⟩
  have hker_πu : RingHom.ker π_u = Ideal.span {u'} := L.ker_extReesToGrRing hpq
  have hsurj_πu : Function.Surjective π_u := L.extReesToGrRing_surj hpq
  have hu'_eq : u' = D'.π (L.extU p q) := by
    rw [L.extReesDeformation_π hq hpq]
  have hiff_raw : ∀ m : M',
      L.extReesModToGrModRaw m = 0 ↔ ∃ y : M', m = L.extU p q • y := fun m ↦
    L.extReesModToGrModRaw_eq_zero_iff m
  -- Descend `extReesModToGrModRaw` to `φ : N →+ L.GrMod p q`.
  let φ_fun : N → L.GrMod p q := fun x ↦
    L.extReesModToGrModRaw (D'.mkModTrunc_surj (M := M') 0 x).choose
  have hφ_mk_fun : ∀ m : M', φ_fun (D'.mkModTrunc M' 0 m) = L.extReesModToGrModRaw m := fun m ↦ by
    have hspec := (D'.mkModTrunc_surj (M := M') 0 (D'.mkModTrunc M' 0 m)).choose_spec
    have hsub : D'.mkModTrunc M' 0
        ((D'.mkModTrunc_surj (M := M') 0 (D'.mkModTrunc M' 0 m)).choose - m) = 0 := by
      rw [map_sub, hspec, sub_self]
    obtain ⟨y, hy⟩ := (D'.mkModTrunc_eq_zero_iff (M := M') 0).mp hsub
    have hzero : L.extReesModToGrModRaw
        ((D'.mkModTrunc_surj (M := M') 0 (D'.mkModTrunc M' 0 m)).choose - m) = 0 := by
      rw [hiff_raw]
      have hsd : D'.s = L.extU p q ^ d' := L.extReesDeformation_s hq hpq
      have hpow : L.extU p q ^ d' = L.extU p q * L.extU p q ^ (d' - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd'_pos]
      refine ⟨L.extU p q ^ (d' - 1) • y, ?_⟩
      rw [hy, pow_one, hsd, hpow, mul_smul]
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  let φ : N →+ L.GrMod p q :=
    { toFun := φ_fun
      map_zero' := by rw [← map_zero (D'.mkModTrunc M' 0), hφ_mk_fun, map_zero]
      map_add' := fun x y ↦ by
        obtain ⟨m₁, rfl⟩ := D'.mkModTrunc_surj (M := M') 0 x
        obtain ⟨m₂, rfl⟩ := D'.mkModTrunc_surj (M := M') 0 y
        rw [← map_add, hφ_mk_fun, hφ_mk_fun, hφ_mk_fun, map_add] }
  have hφ_mk : ∀ m : M', φ (D'.mkModTrunc M' 0 m) = L.extReesModToGrModRaw m := hφ_mk_fun
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨m, rfl⟩ := L.extReesModToGrModRaw_surj (p := p) (q := q) z
    exact ⟨D'.mkModTrunc M' 0 m, hφ_mk m⟩
  have hφ_smul : ∀ (c : C') (x : N), φ (c • x) = π_u c • φ x := fun c x ↦ by
    obtain ⟨f, rfl⟩ := D'.π_surj c
    obtain ⟨m, rfl⟩ := D'.mkModTrunc_surj (M := M') 0 x
    rw [D'.modTruncZero_smul_C f m, hφ_mk, hφ_mk, L.extReesDeformation_π hq hpq]
    exact L.extReesModToGrModRaw_smul hpq f m
  have hφ_eq_zero : ∀ x : N, φ x = 0 ↔ ∃ y : N, x = u' • y := fun x ↦ by
    obtain ⟨m, rfl⟩ := D'.mkModTrunc_surj (M := M') 0 x
    rw [hφ_mk, hiff_raw]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨D'.mkModTrunc M' 0 y, ?_⟩
      rw [hu'_eq, D'.modTruncZero_smul_C]
    · rintro ⟨y, hy⟩
      obtain ⟨y0, rfl⟩ := D'.mkModTrunc_surj (M := M') 0 y
      have hsub : D'.mkModTrunc M' 0 (m - L.extU p q • y0) = 0 := by
        rw [map_sub, hy, hu'_eq, D'.modTruncZero_smul_C, sub_self]
      rw [D'.mkModTrunc_eq_zero_iff] at hsub
      rcases hsub with ⟨z, hz⟩
      have hsd : D'.s = L.extU p q ^ d' := L.extReesDeformation_s hq hpq
      have hpow : L.extU p q ^ d' = L.extU p q * L.extU p q ^ (d' - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd'_pos]
      refine ⟨y0 + L.extU p q ^ (d' - 1) • z, ?_⟩
      rw [smul_add, ← mul_smul, ← hpow, ← hsd, ← pow_one D'.s, ← hz]
      abel
  have hu_cancel : ∀ {r : ℕ}, r < d' → ∀ (x y : N),
      u' ^ r • x = u' ^ (r + 1) • y → ∃ z : N, x = u' • z := by
    intro r hr x y hxy
    obtain ⟨m, rfl⟩ := D'.mkModTrunc_surj (M := M') 0 x
    obtain ⟨m', rfl⟩ := D'.mkModTrunc_surj (M := M') 0 y
    have hact : ∀ (k : ℕ) (w : M'),
        u' ^ k • D'.mkModTrunc M' 0 w = D'.mkModTrunc M' 0 (L.extU p q ^ k • w) := fun k w ↦ by
      have hπk : u' ^ k = D'.π (L.extU p q ^ k) := by rw [map_pow, hu'_eq]
      rw [hπk, D'.modTruncZero_smul_C]
    rw [hact r m, hact (r + 1) m'] at hxy
    have hsub : D'.mkModTrunc M' 0 (L.extU p q ^ r • m - L.extU p q ^ (r + 1) • m') = 0 := by
      rw [map_sub, hxy, sub_self]
    rw [D'.mkModTrunc_eq_zero_iff] at hsub
    rcases hsub with ⟨z, hz⟩
    have hsd : D'.s = L.extU p q ^ d' := L.extReesDeformation_s hq hpq
    have hsplit : L.extU p q ^ d' = L.extU p q ^ r * L.extU p q ^ (d' - r) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hr)]
    have hsplit2 : L.extU p q ^ (d' - r) = L.extU p q * L.extU p q ^ (d' - r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have heq : L.extU p q ^ r • (m - L.extU p q • (m' + L.extU p q ^ (d' - r - 1) • z)) = 0 := by
      rw [smul_sub, smul_add, smul_add, ← mul_smul, ← pow_succ, ← mul_smul, ← mul_smul, mul_assoc,
        ← hsplit2, ← hsplit, ← hsd, ← pow_one D'.s, ← hz]
      abel
    have hm0 := L.extU_pow_smul_reg p q r heq
    refine ⟨D'.mkModTrunc M' 0 (m' + L.extU p q ^ (d' - r - 1) • z), ?_⟩
    have hm_eq : m = L.extU p q • (m' + L.extU p q ^ (d' - r - 1) • z) := sub_eq_zero.mp hm0
    rw [hm_eq, hu'_eq, D'.modTruncZero_smul_C]
  have h𝔮'_prime : (𝔮.comap π_u).IsPrime := Ideal.IsPrime.comap π_u
  refine ⟨minimalPrime_comap_of_nilpotent π_u u' d' hu'_pow hker_πu hsurj_πu φ hφ_surj hφ_smul
      hφ_eq_zero 𝔮 h𝔮, ?_⟩
  rw [length_nilpotent_u_mul u' d' hu'_pow hu_cancel (𝔮.comap π_u),
    length_mod_u_eq_quot π_u u' hker_πu hsurj_πu φ hφ_surj hφ_smul hφ_eq_zero 𝔮]

end LengthMul

/-! ### 2. Extended Rees Bracket Formulas and Poisson Leibniz Chain Rule -/

section ChainRule

variable (L : LocalDeformation.{u})

/-- `D'.bracket 1 z = 0` for any `CentralDeformation`. -/
private theorem bracket_one_left {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C]
    [IsNoetherianRing C] (D : CentralDeformation A C) (z : C) : D.bracket 1 z = 0 := by
  obtain ⟨b, rfl⟩ := D.π_surj z
  rw [← map_one D.π]
  have h := D.bracket_π 1 b 0 (by simp)
  simpa using h

/-- Power rule for `D.bracket`: `D.bracket (x ^ n) z = n * x ^ (n - 1) * D.bracket x z`. -/
private theorem bracket_pow_left {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C]
    [IsNoetherianRing C] (D : CentralDeformation A C) (x z : C) (n : ℕ) :
    D.bracket (x ^ n) z = (n : C) * x ^ (n - 1) * D.bracket x z := by
  induction n with
  | zero =>
    rw [pow_zero, bracket_one_left]; simp
  | succ n ih =>
    rw [pow_succ, D.bracket_mul_left, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- Finite-sum linearity on the left for `D.bracket`. -/
private theorem bracket_sum_left {A C : Type u} {ι : Type*} [Ring A] [Algebra ℚ A] [CommRing C]
    [IsNoetherianRing C] (D : CentralDeformation A C) (s : Finset ι) (f : ι → C) (z : C) :
    D.bracket (∑ i ∈ s, f i) z = ∑ i ∈ s, D.bracket (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.bracket_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, D.bracket_add_left, ih, Finset.sum_insert ha]

/-- Degree-0 single terms have vanishing Poisson bracket modulo `u` (`ker (extReesToGrRing)`). -/
private theorem extRees_bracket_single_zero_mem_ker {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p)
    (r : L.R) (z : L.extReesQuot p q) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
    let D' := L.extReesDeformation hq hpq
    let r0 : L.extReesQuot p q :=
      L.extReesMk (L.extSingle p q 0 r (by rw [neg_zero, L.G_of_nonpos p q le_rfl]; trivial))
    L.extReesToGrRing hpq (D'.bracket r0 z) = 0 := by
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
  let D' := L.extReesDeformation hq hpq
  dsimp only
  obtain ⟨f, rfl⟩ := D'.π_surj z
  let g0 : L.extReesSubalg p q :=
    L.extSingle p q 0 r (by rw [neg_zero, L.G_of_nonpos p q le_rfl]; trivial)
  have hcomm_div : ∃ h : L.extReesSubalg p q,
      g0 * f - f * g0 = L.extU p q ^ (p - 2 * q + 1) * h := by
    rw [L.extU_pow_dvd_iff]
    intro k
    change (g0.1 * f.1 - f.1 * g0.1).coeff k ∈ L.G p q (((p - 2 * q + 1 : ℕ) : ℤ) - k)
    have hval : (g0.1 * f.1 - f.1 * g0.1).coeff k = r * f.1.coeff k - f.1.coeff k * r := by
      have hL : (g0.1 * f.1).coeff k = r * f.1.coeff k := by
        rw [AddMonoidAlgebra.mul_def]
        simp only [g0, extSingle_coe, AddMonoidAlgebra.coeff_single]
        rw [Finsupp.sum_single_index (by simp)]
        simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
          finsupp_finset_sum_apply, zero_add]
        by_cases hm : k ∈ f.1.coeff.support
        · rw [Finset.sum_eq_single k (fun b _ hb ↦ Finsupp.single_eq_of_ne (Ne.symm hb))
            (fun h ↦ absurd hm h), Finsupp.single_eq_same]
        · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]
          exact Finset.sum_eq_zero fun b hb ↦ Finsupp.single_eq_of_ne (fun h ↦ hm (h ▸ hb))
      have hR : (f.1 * g0.1).coeff k = f.1.coeff k * r := by
        rw [AddMonoidAlgebra.mul_def]
        simp only [g0, extSingle_coe, AddMonoidAlgebra.coeff_single]
        have hinner : ∀ (a : ℤ) (s : L.R),
            ((Finsupp.single (0 : ℤ) r).sum fun b t ↦
              AddMonoidAlgebra.single (a + b) (s * t)) =
            AddMonoidAlgebra.single a (s * r) := fun a s ↦ by
          rw [Finsupp.sum_single_index (by simp), add_zero]
        simp_rw [hinner]
        simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
          finsupp_finset_sum_apply]
        by_cases hm : k ∈ f.1.coeff.support
        · rw [Finset.sum_eq_single k (fun a _ ha ↦ Finsupp.single_eq_of_ne (Ne.symm ha))
            (fun h ↦ absurd hm h), Finsupp.single_eq_same]
        · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
          exact Finset.sum_eq_zero fun a ha ↦ Finsupp.single_eq_of_ne (fun h ↦ hm (h ▸ ha))
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hL, hR]
    rw [hval]
    have hcomm := L.comm_mem_G_left p q (-k) r (L.extReesSubalg_coeff_mem p q f k)
    exact L.G_antitone p q (by omega) hcomm
  obtain ⟨h, hh⟩ := hcomm_div
  have hbr : D'.bracket (D'.π g0) (D'.π f) = D'.π (L.extU p q * h) := by
    apply D'.bracket_π g0 f (L.extU p q * h)
    rw [hh, L.extReesDeformation_s hq hpq, pow_succ, mul_assoc]
  have hπ_eq : D'.π = L.extReesMk (p := p) (q := q) := L.extReesDeformation_π hq hpq
  rw [hπ_eq] at hbr
  have hπu : L.extReesToGrRing hpq (L.extReesMk (L.extU p q)) = 0 := by
    rw [← RingHom.mem_ker, L.ker_extReesToGrRing hpq]; exact Ideal.subset_span rfl
  change L.extReesToGrRing hpq (D'.bracket (L.extReesMk g0) (D'.π f)) = 0
  rw [hπ_eq, hbr, map_mul, map_mul, hπu, zero_mul]

/-- The central element `ŝ = extReesMk (extSingle (-p) L.s)` has zero Poisson bracket with
every element of `extReesQuot`. -/
private theorem extRees_bracket_s_left {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p)
    (z : L.extReesQuot p q) :
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
    let D' := L.extReesDeformation hq hpq
    let s0 : L.extReesQuot p q :=
      L.extReesMk (L.extSingle p q (-(p : ℤ)) L.s (by simpa using L.s_pow_mem_G p q 1))
    D'.bracket s0 z = 0 := by
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
  let D' := L.extReesDeformation hq hpq
  dsimp only
  obtain ⟨f, rfl⟩ := D'.π_surj z
  let gs : L.extReesSubalg p q :=
    L.extSingle p q (-(p : ℤ)) L.s (by simpa using L.s_pow_mem_G p q 1)
  have hcomm : gs * f - f * gs = D'.s * 0 := by
    rw [mul_zero, sub_eq_zero]
    apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
    change (gs.1 * f.1).coeff k = (f.1 * gs.1).coeff k
    rw [AddMonoidAlgebra.mul_def, AddMonoidAlgebra.mul_def]
    simp only [gs, extSingle_coe, AddMonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp)]
    have hinner : ∀ (a : ℤ) (r : L.R),
        ((Finsupp.single (-(p : ℤ)) L.s).sum fun b t ↦
          AddMonoidAlgebra.single (a + b) (r * t)) =
        AddMonoidAlgebra.single (a + -(p : ℤ)) (r * L.s) := fun a r ↦ by
      rw [Finsupp.sum_single_index (by simp)]
    simp_rw [hinner]
    simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [add_comm, L.s_central]
  have h := D'.bracket_π gs f 0 hcomm
  change D'.bracket (L.extReesMk gs) (D'.π f) = 0
  rw [← L.extReesDeformation_π hq hpq]
  simpa using h

/-- Bracket of the lifts `â` and `b̂` projects under `extReesToGrRing` to `grS p q * grC`. -/
private theorem extRees_bracket_a_b {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
    let D' := L.extReesDeformation hq hpq
    let aHat : L.extReesQuot p q :=
      L.extReesMk (L.extSingle p q (-(q : ℤ)) L.a (by simpa using L.I1_le_G p q L.ρ_a))
    let bHat : L.extReesQuot p q :=
      L.extReesMk (L.extSingle p q (-(q : ℤ)) L.b (by simpa using L.I1_le_G p q L.ρ_b))
    L.extReesToGrRing hpq (D'.bracket aHat bHat) =
      L.grS p q * DirectSum.of (L.GrR p q) 0
        (L.mkGrR p q 0 ⟨L.c, by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩) := by
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
  let D' := L.extReesDeformation hq hpq
  dsimp only
  let ga : L.extReesSubalg p q :=
    L.extSingle p q (-(q : ℤ)) L.a (by simpa using L.I1_le_G p q L.ρ_a)
  let gb : L.extReesSubalg p q :=
    L.extSingle p q (-(q : ℤ)) L.b (by simpa using L.I1_le_G p q L.ρ_b)
  have hs_mem : L.s ∈ L.G p q p := by simpa using L.s_pow_mem_G p q 1
  have hsc : L.s * L.c ∈ L.G p q p := L.G_mul_right p q p hs_mem L.c
  let gsc : L.extReesSubalg p q := L.extSingle p q (-(p : ℤ)) (L.s * L.c) (by simpa using hsc)
  have hcomm : ga * gb - gb * ga = D'.s * gsc := by
    rw [L.extReesDeformation_s hq hpq, L.extU_pow, L.extSingle_mul, L.extSingle_mul,
      L.extSingle_mul]
    apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
    change ((L.extSingle p q (-(q : ℤ) + -(q : ℤ)) (L.a * L.b) _ : AddMonoidAlgebra L.R ℤ) -
      (L.extSingle p q (-(q : ℤ) + -(q : ℤ)) (L.b * L.a) _ : AddMonoidAlgebra L.R ℤ)).coeff k =
      (L.extSingle p q (((p - 2 * q : ℕ) : ℤ) + -(p : ℤ)) (1 * (L.s * L.c)) _ :
        AddMonoidAlgebra L.R ℤ).coeff k
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, extSingle_coe, extSingle_coe, extSingle_coe,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      one_mul]
    have hdeg1 : (-(q : ℤ) + -(q : ℤ)) = ((p - 2 * q : ℕ) : ℤ) + -(p : ℤ) := by omega
    rw [← hdeg1]
    by_cases hk : -(q : ℤ) + -(q : ℤ) = k
    · subst hk
      simp only [Finsupp.single_eq_same, L.comm_ab]
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hk), sub_self]
  have hbr : D'.bracket (D'.π ga) (D'.π gb) = D'.π gsc := D'.bracket_π ga gb gsc hcomm
  rw [L.extReesDeformation_π hq hpq] at hbr
  change L.extReesToGrRing hpq (D'.bracket (L.extReesMk ga) (L.extReesMk gb)) = _
  rw [hbr, L.extReesToGrRing_single_neg hpq p (L.s * L.c) hsc]
  change DirectSum.of (L.GrR p q) p (L.mkGrR p q p ⟨L.s * L.c, hsc⟩) =
    DirectSum.of (L.GrR p q) p (L.mkGrR p q p ⟨L.s, hs_mem⟩) *
      DirectSum.of (L.GrR p q) 0
        (L.mkGrR p q 0 ⟨L.c, by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩)
  rw [L.grRing_of_mul_of, L.grRMul_mk]
  rfl

/-- Contradiction from coisotropicity of `𝔮'` on `extReesQuot` for a critical slope `(p, q, 𝔮)`:
combining separability of `grA p q` and `grB p q` over `κ[T]` with the Poisson Leibniz chain rule
forces `grS p q * grC ∈ 𝔮`, contradicting `grS p q ∉ 𝔮` and `L.ρ L.c ≠ 0`. -/
theorem not_coisotropic_extReesPrime {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p) :
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
    let D' := L.extReesDeformation hq hpq
    ∀ (𝔮 : Ideal (L.GrRing p q)), 𝔮.IsPrime → L.grS p q ∉ 𝔮 →
      (∀ x : L.GrRing p q, ∃ P : Polynomial (Polynomial L.κ),
        P.eval₂ (L.polyToGrRing p q hq (by omega)) x ∈ 𝔮 ∧
        P.derivative.eval₂ (L.polyToGrRing p q hq (by omega)) x ∉ 𝔮) →
      let 𝔮' : Ideal (L.extReesQuot p q) := 𝔮.comap (L.extReesToGrRing hpq)
      ¬ (∀ x ∈ 𝔮', ∀ y ∈ 𝔮', D'.bracket x y ∈ 𝔮') := by
  classical
  let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
  let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
  have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
  let D' := L.extReesDeformation hq hpq
  dsimp only
  intro 𝔮 h𝔮 hgrS hsep hcois
  let C' := L.extReesQuot p q
  let π_u : C' →+* L.GrRing p q := L.extReesToGrRing hpq
  let 𝔮' : Ideal C' := 𝔮.comap π_u
  have hs_mem : L.s ∈ L.G p q p := by simpa using L.s_pow_mem_G p q 1
  have ha_mem : L.a ∈ L.G p q q := L.I1_le_G p q L.ρ_a
  have hb_mem : L.b ∈ L.G p q q := L.I1_le_G p q L.ρ_b
  let sHat : C' := L.extReesMk (L.extSingle p q (-(p : ℤ)) L.s (by simpa using hs_mem))
  let aHat : C' := L.extReesMk (L.extSingle p q (-(q : ℤ)) L.a (by simpa using ha_mem))
  let bHat : C' := L.extReesMk (L.extSingle p q (-(q : ℤ)) L.b (by simpa using hb_mem))
  have hsHat : π_u sHat = L.grS p q := L.extReesToGrRing_single_neg hpq p L.s hs_mem
  have haHat : π_u aHat = L.grA p q := L.extReesToGrRing_single_neg hpq q L.a ha_mem
  have hbHat : π_u bHat = L.grB p q := L.extReesToGrRing_single_neg hpq q L.b hb_mem
  -- Pick a section `sec : L.κ → L.R` of `L.ρ : L.R →+* L.κ` and lift `Polynomial L.κ` to `C'`.
  let sec : L.κ → L.R := fun c ↦ (L.ρ_surj c).choose
  have hsec : ∀ c : L.κ, L.ρ (sec c) = c := fun c ↦ (L.ρ_surj c).choose_spec
  let liftKappa : L.κ → C' := fun c ↦
    L.extReesMk (L.extSingle p q 0 (sec c) (by rw [neg_zero, L.G_of_nonpos p q le_rfl]; trivial))
  have hπ_liftKappa : ∀ c : L.κ,
      π_u (liftKappa c) = L.polyToGrRing p q hq (by omega) (Polynomial.C c) := fun c ↦ by
    change L.extReesToGrRing hpq (L.extReesMk (L.extSingle p q (-(0 : ℕ) : ℤ) (sec c) _)) = _
    rw [L.extReesToGrRing_single_neg hpq 0 (sec c)
      (by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial)]
    conv_rhs => rw [L.polyToGrRing_C, ← hsec c, L.kappaToGrRing_rho hq (sec c)]
  let liftPoly1 : Polynomial L.κ → C' := fun Q ↦
    Q.sum fun i c ↦ liftKappa c * sHat ^ i
  have hπ_liftPoly1 : ∀ Q : Polynomial L.κ,
      π_u (liftPoly1 Q) = L.polyToGrRing p q hq (by omega) Q := fun Q ↦ by
    dsimp only [liftPoly1]
    rw [Polynomial.sum_def, map_sum]
    conv_rhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, hπ_liftKappa, hsHat, map_mul, map_pow, L.polyToGrRing_X]
  have hbr_liftPoly1 : ∀ (Q : Polynomial L.κ) (z : C'), π_u (D'.bracket (liftPoly1 Q) z) = 0 := by
    intro Q z
    dsimp only [liftPoly1]
    rw [Polynomial.sum_def, bracket_sum_left, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [D'.bracket_mul_left, map_add, map_mul, map_mul]
    have hs_pow : D'.bracket (sHat ^ i) z = 0 := by
      rw [bracket_pow_left, L.extRees_bracket_s_left hq hpq z, mul_zero]
    have hk0 : π_u (D'.bracket (liftKappa (Q.coeff i)) z) = 0 :=
      L.extRees_bracket_single_zero_mem_ker hq hpq (sec (Q.coeff i)) z
    rw [hs_pow, map_zero, mul_zero, zero_add, hk0, zero_mul]
  -- Lift `P : Polynomial (Polynomial L.κ)` evaluated at `x̂ : C'`.
  let liftPoly2 : Polynomial (Polynomial L.κ) → C' → C' := fun P xHat ↦
    P.sum fun n Q ↦ liftPoly1 Q * xHat ^ n
  have hπ_liftPoly2 : ∀ (P : Polynomial (Polynomial L.κ)) (xHat : C'),
      π_u (liftPoly2 P xHat) = P.eval₂ (L.polyToGrRing p q hq (by omega)) (π_u xHat) := by
    intro P xHat
    dsimp only [liftPoly2]
    rw [Polynomial.sum_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, map_pow, hπ_liftPoly1]
  have hchain : ∀ (P : Polynomial (Polynomial L.κ)) (xHat z : C'),
      π_u (D'.bracket (liftPoly2 P xHat) z) =
        P.derivative.eval₂ (L.polyToGrRing p q hq (by omega)) (π_u xHat) *
          π_u (D'.bracket xHat z) := by
    intro P xHat z
    dsimp only [liftPoly2]
    rw [Polynomial.sum_def, bracket_sum_left, map_sum]
    have hterm : ∀ n ∈ P.support,
        π_u (D'.bracket (liftPoly1 (P.coeff n) * xHat ^ n) z) =
          (L.polyToGrRing p q hq (by omega) (P.coeff n) * (n : L.GrRing p q) *
            (π_u xHat) ^ (n - 1)) * π_u (D'.bracket xHat z) := fun n _ ↦ by
      rw [D'.bracket_mul_left, map_add, map_mul, map_mul, hbr_liftPoly1, zero_mul, add_zero,
        bracket_pow_left, map_mul, map_mul, map_natCast, map_pow, hπ_liftPoly1]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    clear hterm
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have hsup : (p₁ + p₂).support ⊆ p₁.support ∪ p₂.support := Polynomial.support_add
      have hpad : ∀ (P₀ : Polynomial (Polynomial L.κ)) (S : Finset ℕ), P₀.support ⊆ S →
          (∑ n ∈ P₀.support, L.polyToGrRing p q hq (by omega) (P₀.coeff n) * (n : L.GrRing p q) *
            (π_u xHat) ^ (n - 1)) =
          ∑ n ∈ S, L.polyToGrRing p q hq (by omega) (P₀.coeff n) * (n : L.GrRing p q) *
            (π_u xHat) ^ (n - 1) := fun P₀ S hS ↦
        Finset.sum_subset hS fun n _ hn ↦ by
          rw [Polynomial.notMem_support_iff.mp hn, map_zero, zero_mul, zero_mul]
      rw [hpad (p₁ + p₂) (p₁.support ∪ p₂.support) hsup,
        Polynomial.derivative_add, Polynomial.eval₂_add, ← ih₁, ← ih₂,
        hpad p₁ (p₁.support ∪ p₂.support) Finset.subset_union_left,
        hpad p₂ (p₁.support ∪ p₂.support) Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.coeff_add, map_add]; ring
    | monomial n Q =>
      by_cases hQ : Q = 0
      · subst hQ; simp
      · rw [Polynomial.support_monomial n hQ, Finset.sum_singleton, Polynomial.coeff_monomial_same,
          Polynomial.derivative_monomial, Polynomial.eval₂_monomial, map_mul, map_natCast]
  -- Apply separability to `grA p q` and `grB p q`.
  obtain ⟨Pa, hPa_mem, hPa'_not⟩ := hsep (L.grA p q)
  obtain ⟨Pb, hPb_mem, hPb'_not⟩ := hsep (L.grB p q)
  let Fa : C' := liftPoly2 Pa aHat
  let Fb : C' := liftPoly2 Pb bHat
  have hFa : Fa ∈ 𝔮' := by
    change π_u (liftPoly2 Pa aHat) ∈ 𝔮
    rwa [hπ_liftPoly2, haHat]
  have hFb : Fb ∈ 𝔮' := by
    change π_u (liftPoly2 Pb bHat) ∈ 𝔮
    rwa [hπ_liftPoly2, hbHat]
  have hbr_mem : π_u (D'.bracket Fa Fb) ∈ 𝔮 := hcois Fa hFa Fb hFb
  have hbr_eval : π_u (D'.bracket Fa Fb) =
      Pa.derivative.eval₂ (L.polyToGrRing p q hq (by omega)) (L.grA p q) *
        (Pb.derivative.eval₂ (L.polyToGrRing p q hq (by omega)) (L.grB p q) *
          π_u (D'.bracket aHat bHat)) := by
    rw [hchain Pa aHat Fb, haHat]
    congr 1
    rw [D'.bracket_skew aHat Fb, map_neg, hchain Pb bHat aHat, hbHat, D'.bracket_skew bHat aHat,
      map_neg, mul_neg, neg_neg]
  rw [hbr_eval] at hbr_mem
  have h1 : Pb.derivative.eval₂ (L.polyToGrRing p q hq (by omega)) (L.grB p q) *
      π_u (D'.bracket aHat bHat) ∈ 𝔮 :=
    (h𝔮.mem_or_mem hbr_mem).resolve_left hPa'_not
  have h2 : π_u (D'.bracket aHat bHat) ∈ 𝔮 :=
    (h𝔮.mem_or_mem h1).resolve_left hPb'_not
  rw [L.extRees_bracket_a_b hq hpq] at h2
  -- Show `grC` is invertible in `GrRing p q`, contradicting `grS p q ∉ 𝔮`.
  obtain ⟨c', hc'⟩ := L.ρ_surj (L.ρ L.c)⁻¹
  have hcc'_sub : L.c * c' - 1 ∈ L.G p q 1 := by
    have hker : L.c * c' - 1 ∈ L.I1 := by
      change L.ρ (L.c * c' - 1) = 0
      rw [map_sub, map_mul, hc', map_one, mul_inv_cancel₀ L.ρ_c_ne, sub_self]
    exact L.G_antitone p q (by omega) (L.I1_le_G p q hker)
  let grC' : L.GrRing p q := DirectSum.of (L.GrR p q) 0
    (L.mkGrR p q 0 ⟨c', by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩)
  have hgrC_mul : DirectSum.of (L.GrR p q) 0
        (L.mkGrR p q 0 ⟨L.c, by rw [Nat.cast_zero, L.G_of_nonpos p q le_rfl]; trivial⟩) *
        grC' = 1 := by
    rw [L.grRing_of_mul_of, L.grRMul_mk, L.grRing_one]
    congr 1
    exact (Submodule.Quotient.eq _).mpr (by simpa [sub_eq_add_neg] using hcc'_sub)
  have hgrS_mem : L.grS p q ∈ 𝔮 := by
    have hm := 𝔮.mul_mem_right grC' h2
    rwa [mul_assoc, hgrC_mul, mul_one] at hm
  exact hgrS hgrS_mem

end ChainRule

end LocalDeformation

/-! ### 3. Strong Induction: Gabber's Involutivity Theorem for Central Deformations -/

section MainInduction

private theorem moduleFinite_modTruncZero {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C]
    [IsNoetherianRing C] (D : CentralDeformation A C)
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite C (D.ModTrunc M 0) := by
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

/-- **Strong-induction core of Gabber's Involutivity Theorem**: for every `ℓ : ℕ`, every
`CentralDeformation A C`, every finitely generated `A`-module `M` on which `D.s` is regular, and
every minimal prime `𝔭` of `Ann_C(D.ModTrunc M 0)` with localized length `ℓ`, `𝔭` is coisotropic
for `D.bracket`. -/
private theorem minimalPrime_coisotropic_of_length :
    ∀ (ℓ : ℕ) {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C] [Algebra ℚ C]
      [IsNoetherianRing C] (D : CentralDeformation A C)
      (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
      (∀ m : M, D.s • m = 0 → m = 0) →
      ∀ (𝔭 : Ideal C) (h𝔭 : 𝔭 ∈ (Module.annihilator C (D.ModTrunc M 0)).minimalPrimes),
      have _ : 𝔭.IsPrime := h𝔭.1.1
      Module.length (Localization.AtPrime 𝔭)
        (LocalizedModule 𝔭.primeCompl (D.ModTrunc M 0)) = ℓ →
      ∀ x ∈ 𝔭, ∀ y ∈ 𝔭, D.bracket x y ∈ 𝔭 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro A C _ _ _ _ _ D M _ _ _ hsM 𝔭 h𝔭 h𝔭_prime hlen x hx y hy
    by_contra hxy
    have _ : Module.Finite C (D.ModTrunc M 0) := moduleFinite_modTruncZero D M
    obtain ⟨ℓ', hℓ'_pos, hlen', hpow_bot⟩ :=
      length_lt_top_and_pow_ann_of_minimalPrime (C := C) (N := D.ModTrunc M 0) 𝔭 h𝔭
    have hℓ_eq : ℓ = ℓ' := by
      have hcast : (ℓ : ℕ∞) = (ℓ' : ℕ∞) := hlen.symm.trans hlen'
      exact Nat.cast_injective hcast
    subst hℓ_eq
    let L : LocalDeformation.{u} :=
      D.toLocalDeformation (M := M) hsM 𝔭 h𝔭 hℓ'_pos hlen hpow_bot hx hy hxy
    obtain ⟨p, q, hq, hpq, _, 𝔮, h𝔮, _, hgrS, _, ⟨Lq, hLq_pos, hLq_le, hLq_len⟩, hsep⟩ :=
      L.exists_critical_slope
    let _ : CommRing (L.GrRing p q) := L.commRingGrRing hpq
    let _ : CommRing (L.extReesQuot p q) := L.commRingExtReesQuot hpq
    have _ : IsNoetherianRing (L.extReesQuot p q) := L.isNoetherianRing_extReesQuot hq hpq
    let _ : Module (L.extReesSubalg p q) (L.extReesMod p q) := L.extReesModModule p q
    have _ : Module.Finite (L.extReesSubalg p q) (L.extReesMod p q) := L.moduleFinite_extReesMod p q
    let D' := L.extReesDeformation hq hpq
    have h𝔮_prime : 𝔮.IsPrime := h𝔮.1.1
    let 𝔮' : Ideal (L.extReesQuot p q) := 𝔮.comap (L.extReesToGrRing hpq)
    have h𝔮'_prime : 𝔮'.IsPrime := Ideal.IsPrime.comap (L.extReesToGrRing hpq)
    obtain ⟨h𝔮'_min, hlen_ext⟩ := L.extReesPrime_and_length hq hpq 𝔮 h𝔮
    have hlen_nat : Module.length (Localization.AtPrime 𝔮')
        (LocalizedModule 𝔮'.primeCompl (D'.ModTrunc (L.extReesMod p q) 0)) =
        (((p - 2 * q) * Lq : ℕ) : ℕ∞) := by
      rw [hlen_ext, hLq_len, Nat.cast_mul]
    have hlt_ℓ : (p - 2 * q) * Lq < ℓ := by
      have h1 : p - 2 * q < p := by omega
      have h2 : (p - 2 * q) * Lq < p * Lq := Nat.mul_lt_mul_of_pos_right h1 hLq_pos
      have h3 : p * Lq = Lq * p := Nat.mul_comm p Lq
      have hLℓ : L.ℓ = ℓ := D.toLocalDeformation_ℓ (M := M) hsM 𝔭 h𝔭 hℓ'_pos hlen hpow_bot hx hy hxy
      omega
    have hsM' : ∀ m : L.extReesMod p q, D'.s • m = 0 → m = 0 := fun m hm ↦ by
      rw [L.extReesDeformation_s hq hpq] at hm
      exact L.extU_pow_smul_reg p q (p - 2 * q) hm
    have hcois : ∀ a ∈ 𝔮', ∀ b ∈ 𝔮', D'.bracket a b ∈ 𝔮' :=
      ih ((p - 2 * q) * Lq) hlt_ℓ D' (L.extReesMod p q) hsM' 𝔮' h𝔮'_min hlen_nat
    exact L.not_coisotropic_extReesPrime hq hpq 𝔮 h𝔮_prime hgrS hsep hcois

/-- **Gabber's Involutivity Theorem for Central Deformations**: for any `CentralDeformation A C`
(with `C` Noetherian and `ℚ`-algebras `A, C`) and any finitely generated `A`-module `M` on which
`D.s` is regular, the radical of `Ann_C(D.ModTrunc M 0)` is coisotropic for `D.bracket`. -/
theorem gabber_central_deformation {A C : Type u} [Ring A] [Algebra ℚ A] [CommRing C] [Algebra ℚ C]
    [IsNoetherianRing C] (D : CentralDeformation A C)
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hsM : ∀ m : M, D.s • m = 0 → m = 0) :
    ∀ x ∈ (Module.annihilator C (D.ModTrunc M 0)).radical,
      ∀ y ∈ (Module.annihilator C (D.ModTrunc M 0)).radical,
        D.bracket x y ∈ (Module.annihilator C (D.ModTrunc M 0)).radical := by
  intro x hx y hy
  have _ : Module.Finite C (D.ModTrunc M 0) := moduleFinite_modTruncZero D M
  rw [Ideal.radical_eq_sInf] at hx hy ⊢
  rw [Submodule.mem_sInf]
  rintro P ⟨hAnn, hP_prime⟩
  obtain ⟨𝔭, h𝔭_min, h𝔭_le⟩ := Ideal.exists_minimalPrimes_le hAnn
  have h𝔭_prime : 𝔭.IsPrime := h𝔭_min.1.1
  have hx𝔭 : x ∈ 𝔭 := (Submodule.mem_sInf.mp hx) 𝔭 ⟨h𝔭_min.1.2, h𝔭_prime⟩
  have hy𝔭 : y ∈ 𝔭 := (Submodule.mem_sInf.mp hy) 𝔭 ⟨h𝔭_min.1.2, h𝔭_prime⟩
  obtain ⟨ℓ, _, hlen, _⟩ :=
    length_lt_top_and_pow_ann_of_minimalPrime (C := C) (N := D.ModTrunc M 0) 𝔭 h𝔭_min
  exact h𝔭_le (minimalPrime_coisotropic_of_length ℓ D M hsM 𝔭 h𝔭_min hlen x hx𝔭 y hy𝔭)

end MainInduction

end PaperLib.Gabber
