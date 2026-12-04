/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.Pseudorepresentation
public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.PaskunasBlock.FrickeVogt
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.NumberTheory.LocalField.Generation.AbsoluteGaloisGroup
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.PowerSeries.AdicComplete

/-!
# Universal Fixed-Determinant Pseudodeformation Ring of `G_{ℚ_p}`

This module constructs the complete Noetherian local universal fixed-determinant two-dimensional
pseudodeformation ring `(Rps, resMap, Puniv)` of `G_{ℚ_p}` for any prime `p`, nonarchimedean
local field `L`, locally constant residual pseudorepresentation `P₀ : Pseudorep G_{ℚ_p} 𝓀[L]`,
and continuous determinant lift `ζ : G_{ℚ_p} →ₜ* 𝒪[L]ˣ` lifting `P₀.det`.

The construction uses:
1. Topological 3-generation of `G_{ℚ_p}`
   (`TauCeti.exists_finset_card_eq_finrank_add_two_absoluteGaloisGroup`) and the Fricke–Vogt
   7-word closure theorem (`FrickeVogt.lean`);
2. A 7-variable formal power series algebra `S` over `𝒪[L]` built by iterating `PowerSeries`,
   inheriting `IsLocalRing`, `IsNoetherianRing`, `IsAdicComplete`, and the nilpotent evaluation
   universal property;
3. The family of admissible Artinian quotients `S ⧸ J`, Artinian minima `I_k` modulo
   `𝔪_S^(k+1)`, Mittag-Leffler lifting for `I = ⋂_k I_k`, and adic inverse-limit assembly of
   `Puniv` over `Rps = S ⧸ I`.

## Main declarations
* `PadicLanglands.exists_universal_fixedDet_pseudodeformation_ring`
-/

@[expose] public section

open scoped ValuativeRel
open TauCeti.Deformation

namespace PadicLanglands

/-! ### 1. One-Variable Nilpotent Power Series Evaluation and Iterated Formal Power Series -/

section NilpotentPowerSeries

variable {Λ R A : Type*} [CommRing Λ] [CommRing R] [CommRing A] [Algebra Λ R] [Algebra Λ A]

private lemma pow_eq_zero_of_ge {a : A} {N k : ℕ} (ha : a ^ N = 0) (hk : N ≤ k) : a ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, ha, zero_mul]

/-- Algebraic evaluation `R⟦X⟧ →ₐ[Λ] A` extending `φ : R →ₐ[Λ] A` at a nilpotent element `a ∈ A`
satisfying `a ^ N = 0`, using cutoff `N + 2`. -/
private noncomputable def evalNilpotentOne (φ : R →ₐ[Λ] A) (a : A) (N : ℕ) (ha : a ^ N = 0) :
    PowerSeries R →ₐ[Λ] A where
  toFun f := ∑ k ∈ Finset.range (N + 2), φ (PowerSeries.coeff k f) * a ^ k
  map_one' := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [PowerSeries.coeff_one, hk0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
  map_mul' f g := by
    have hcoeff : ∀ k ∈ Finset.range (N + 2),
        φ (PowerSeries.coeff k (f * g)) * a ^ k =
          ∑ ij ∈ Finset.antidiagonal k,
            (φ (PowerSeries.coeff ij.1 f) * a ^ ij.1) *
              (φ (PowerSeries.coeff ij.2 g) * a ^ ij.2) := fun k _ ↦ by
      rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [map_mul, ← hij, pow_add]
      ring
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hsub : (Finset.range (N + 2)).biUnion Finset.antidiagonal ⊆
        Finset.range (N + 2) ×ˢ Finset.range (N + 2) := by
      intro ij hij
      rw [Finset.mem_biUnion] at hij
      rcases hij with ⟨k, hk, hijk⟩
      rw [Finset.mem_antidiagonal] at hijk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦
      Finset.disjoint_left.mpr fun ij h1 h2 ↦
        hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2)))]
    refine Finset.sum_subset hsub fun ij hij hnot ↦ ?_
    have hge : N + 2 ≤ ij.1 + ij.2 := by
      by_contra hlt
      apply hnot
      rw [Finset.mem_biUnion]
      exact ⟨ij.1 + ij.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩
    have hpow : a ^ (ij.1 + ij.2) = 0 := pow_eq_zero_of_ge ha (by omega)
    calc (φ (PowerSeries.coeff ij.1 f) * a ^ ij.1) * (φ (PowerSeries.coeff ij.2 g) * a ^ ij.2)
        = φ (PowerSeries.coeff ij.1 f) * φ (PowerSeries.coeff ij.2 g) * a ^ (ij.1 + ij.2) := by
          rw [pow_add]; ring
      _ = 0 := by rw [hpow, mul_zero]
  map_zero' := by simp
  map_add' f g := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  commutes' r := by
    rw [Finset.sum_eq_single 0]
    · simp [PowerSeries.algebraMap_apply]
    · intro k _ hk0
      simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, hk0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

private lemma evalNilpotentOne_X (φ : R →ₐ[Λ] A) (a : A) (N : ℕ) (ha : a ^ N = 0) :
    evalNilpotentOne φ a N ha PowerSeries.X = a := by
  change ∑ k ∈ Finset.range (N + 2), φ (PowerSeries.coeff k PowerSeries.X) * a ^ k = a
  rw [Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro k _ hk1
    simp [PowerSeries.coeff_X, hk1]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma evalNilpotentOne_C (φ : R →ₐ[Λ] A) (a : A) (N : ℕ) (ha : a ^ N = 0) (r : R) :
    evalNilpotentOne φ a N ha (PowerSeries.C r) = φ r := by
  change ∑ k ∈ Finset.range (N + 2), φ (PowerSeries.coeff k (PowerSeries.C r)) * a ^ k = φ r
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro k _ hk0
    simp [PowerSeries.coeff_C, hk0]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

private lemma evalNilpotentOne_unique (φ : R →ₐ[Λ] A) (a : A) (N : ℕ) (ha : a ^ N = 0)
    (ψ : PowerSeries R →ₐ[Λ] A) (hC : ∀ r : R, ψ (PowerSeries.C r) = φ r)
    (hX : ψ PowerSeries.X = a) :
    ψ = evalNilpotentOne φ a N ha := by
  ext f
  have htrunc : ∀ p : Polynomial R,
      ψ (p : PowerSeries R) = Polynomial.eval₂ φ.toRingHom a p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.coe_add, map_add, Polynomial.eval₂_add, hp, hq]
    | monomial m r =>
      rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow,
        hC, hX, Polynomial.eval₂_monomial]
      rfl
  conv_lhs => rw [PowerSeries.eq_X_pow_mul_shift_add_trunc (N + 2) f]
  rw [map_add, map_mul, map_pow, hX, pow_eq_zero_of_ge ha (by omega), zero_mul, zero_add, htrunc,
    PowerSeries.eval₂_trunc_eq_sum_range]
  rfl

end NilpotentPowerSeries

section FormalPowerRing

/-- Inductive existence of an `n`-variable complete Noetherian local formal power series
`Λ`-algebra augmented over `k`, with the nilpotent evaluation universal property. -/
private theorem exists_formalPowerSeriesRing (Λ k : Type) [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [Field k] [Algebra Λ k] (hres : Function.Surjective (algebraMap Λ k)) (n : ℕ) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra Λ S) (_ : IsLocalRing S)
      (_ : IsNoetherianRing S) (_ : IsAdicComplete (IsLocalRing.maximalIdeal S) S)
      (aug : S →ₐ[Λ] k) (x : Fin n → S),
      Function.Surjective aug ∧ (∀ i, aug (x i) = 0) ∧
      ∀ (A : Type) [CommRing A] [Algebra Λ A] (a : Fin n → A) (N : ℕ),
        (∀ i, a i ^ N = 0) → ∃! φ : S →ₐ[Λ] A, ∀ i, φ (x i) = a i := by
  induction n with
  | zero =>
    refine ⟨Λ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Algebra.ofId Λ k, Fin.elim0, hres, fun i ↦ Fin.elim0 i, fun A _ _ a _ _ ↦ ?_⟩
    refine ⟨Algebra.ofId Λ A, fun i ↦ Fin.elim0 i, fun ψ _ ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨S, _, _, _, _, _, aug, x, hsurj, hx0, huniv⟩ := ih
    let cc : PowerSeries S →ₐ[Λ] S :=
      { PowerSeries.constantCoeff with
        commutes' := fun r ↦ by simp [PowerSeries.algebraMap_apply] }
    let aug' : PowerSeries S →ₐ[Λ] k := aug.comp cc
    let x' : Fin (n + 1) → PowerSeries S := Fin.cons PowerSeries.X (fun i ↦ PowerSeries.C (x i))
    have hsurj' : Function.Surjective aug' := fun c ↦ by
      obtain ⟨s, rfl⟩ := hsurj c
      exact ⟨PowerSeries.C s, by simp [aug', cc]⟩
    have hx0' : ∀ i : Fin (n + 1), aug' (x' i) = 0 := fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [aug', cc, x']
      · simp [aug', cc, x', hx0 j]
    refine ⟨PowerSeries S, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, aug', x', hsurj', hx0', fun A _ _ a N ha ↦ ?_⟩
    obtain ⟨φ₀, hφ₀, hφ₀uniq⟩ := huniv A (a ∘ Fin.succ) N (fun i ↦ ha (Fin.succ i))
    let φ : PowerSeries S →ₐ[Λ] A := evalNilpotentOne φ₀ (a 0) N (ha 0)
    refine ⟨φ, fun i ↦ ?_, fun ψ hψ ↦ ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact evalNilpotentOne_X φ₀ (a 0) N (ha 0)
      · simpa [x', φ] using (evalNilpotentOne_C φ₀ (a 0) N (ha 0) (x j)).trans (hφ₀ j)
    · let cHom : S →ₐ[Λ] PowerSeries S :=
        { PowerSeries.C with
          commutes' := fun r ↦ by simp [PowerSeries.algebraMap_apply] }
      have hψC : ψ.comp cHom = φ₀ := hφ₀uniq (ψ.comp cHom) fun j ↦ by
        simpa [cHom, x'] using hψ (Fin.succ j)
      have hC : ∀ s : S, ψ (PowerSeries.C s) = φ₀ s := fun s ↦ by
        simpa [cHom] using congrArg (fun f : S →ₐ[Λ] A ↦ f s) hψC
      have hX : ψ PowerSeries.X = a 0 := by simpa [x'] using hψ 0
      exact evalNilpotentOne_unique φ₀ (a 0) N (ha 0) ψ hC hX

end FormalPowerRing

/-! ### 2. Local Quotients, Adic Completeness, and Local Field Helpers -/

section LocalQuotientHelpers

private lemma isAdicComplete_ringOfIntegers (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    IsAdicComplete 𝓂[L] 𝒪[L] where
  toIsHausdorff := inferInstance
  prec' f hf := by
    let S : ℕ → Set 𝒪[L] := fun n ↦ (f n + ·) '' ((𝓂[L] ^ n : Ideal 𝒪[L]) : Set 𝒪[L])
    have hS : ∀ n, S (n + 1) ⊆ S n := fun n x hx ↦ by
      rcases hx with ⟨y, hy, rfl⟩
      have hdiff : f (n + 1) - f n ∈ 𝓂[L] ^ n := by
        have h := (hf n.le_succ).symm
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
        exact h
      refine ⟨(f (n + 1) - f n) + y, add_mem hdiff (Ideal.pow_le_pow_right n.le_succ hy), ?_⟩
      ring
    have hclosed : ∀ n, IsClosed (S n) := fun n ↦ by
      have hc : IsClosed ((𝓂[L] ^ n : Ideal 𝒪[L]) : Set 𝒪[L]) :=
        (𝓂[L] ^ n).toAddSubgroup.isClosed_of_isOpen (IsLocalRing.isOpen_maximalIdeal_pow 𝒪[L] n)
      simpa [S] using (Homeomorph.addLeft (f n)).isClosed_image.mpr hc
    have hne : ∀ n, (S n).Nonempty := fun n ↦ ⟨f n, 0, (𝓂[L] ^ n).zero_mem, add_zero _⟩
    obtain ⟨y, hy⟩ := (hclosed 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S hS hne hclosed
    refine ⟨y, fun n ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := Set.mem_iInter.mp hy n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hsub : f n - y = -z := by linear_combination hzy
    rw [hsub]
    exact neg_mem hz

private lemma exists_three_topological_generators (p : ℕ) [Fact p.Prime] :
    ∃ g : Fin 3 → Field.absoluteGaloisGroup ℚ_[p],
      (Subgroup.closure (Set.range g)).topologicalClosure = ⊤ := by
  obtain ⟨s, hcard, hs⟩ :=
    TauCeti.exists_finset_card_eq_finrank_add_two_absoluteGaloisGroup p ℚ_[p]
  have hcard3 : s.card = 3 := by rw [CommSemiring.finrank_self] at hcard; exact hcard
  let e : Fin 3 ≃ s := (finCongr hcard3.symm).trans s.equivFin.symm
  refine ⟨fun i ↦ (e i).1, ?_⟩
  have hrange :
      Set.range (fun i : Fin 3 ↦ (e i).1) = (s : Set (Field.absoluteGaloisGroup ℚ_[p])) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  rwa [hrange]

private lemma map_maximalIdeal_of_surj {S T : Type*} [CommRing S] [IsLocalRing S]
    [CommRing T] [IsLocalRing T] (f : S →+* T) (hf : Function.Surjective f) :
    (IsLocalRing.maximalIdeal S).map f = IsLocalRing.maximalIdeal T := by
  have hloc : IsLocalHom f := IsLocalHom.of_surjective f hf
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    exact fun hu ↦ hx (isUnit_of_map_unit f x hu)
  · intro y hy
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ IsLocalRing.maximalIdeal S := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      exact fun hu ↦ hy (hu.map f)
    exact Ideal.mem_map_of_mem f hx

private lemma isArtinianRing_quotient_of_pow_le {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] {J : Ideal S} (hJ : J ≤ IsLocalRing.maximalIdeal S)
    {n : ℕ} (hn : IsLocalRing.maximalIdeal S ^ n ≤ J) :
    IsArtinianRing (S ⧸ J) := by
  have hne : J ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top hJ
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (S ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
  refine ⟨n, ?_⟩
  rw [← map_maximalIdeal_of_surj (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact hn

private lemma isAdicComplete_quotient_local {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
    {I : Ideal S} (hI : I ≤ IsLocalRing.maximalIdeal S) :
    let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top hI)
    let _ : IsLocalRing (S ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    IsAdicComplete (IsLocalRing.maximalIdeal (S ⧸ I)) (S ⧸ I) := by
  intro _ _
  have : Module.Finite S (S ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ S I).toLinearMap Ideal.Quotient.mk_surjective
  have hcompS : IsAdicComplete (IsLocalRing.maximalIdeal S) (S ⧸ I) :=
    IsAdicComplete.of_finite (IsLocalRing.maximalIdeal S) (S ⧸ I)
  have hmap : (IsLocalRing.maximalIdeal S).map (algebraMap S (S ⧸ I)) =
      IsLocalRing.maximalIdeal (S ⧸ I) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact map_maximalIdeal_of_surj (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [← hmap]
  exact (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal S) (S ⧸ I)).mpr hcompS

private def pseudorep_prod {G A B : Type*} [Monoid G] [CommRing A] [CommRing B]
    (P₁ : GaloisDeformation.Pseudorep G A) (P₂ : GaloisDeformation.Pseudorep G B) :
    GaloisDeformation.Pseudorep G (A × B) where
  trace g := (P₁.trace g, P₂.trace g)
  det := P₁.det.prod P₂.det
  trace_one := Prod.ext P₁.trace_one P₂.trace_one
  trace_mul_comm g h := Prod.ext (P₁.trace_mul_comm g h) (P₂.trace_mul_comm g h)
  cayley_hamilton_trace g h :=
    Prod.ext (P₁.cayley_hamilton_trace g h) (P₂.cayley_hamilton_trace g h)
  trace_trilinear g h l := Prod.ext (P₁.trace_trilinear g h l) (P₂.trace_trilinear g h l)

private lemma exists_pseudorep_pullback_injective {G A B : Type*} [Monoid G] [TopologicalSpace G]
    [CommRing A] [CommRing B] (ι : A →+* B) (hι : Function.Injective ι)
    (PB : GaloisDeformation.Pseudorep G B)
    (hPBtr : IsLocallyConstant PB.trace) (hPBdet : IsLocallyConstant PB.det)
    (htr : ∀ g : G, ∃ a : A, ι a = PB.trace g)
    (hdet : ∃ D : G →* A, ∀ g : G, ι (D g) = PB.det g) :
    ∃ PA : GaloisDeformation.Pseudorep G A,
      PA.map ι = PB ∧ IsLocallyConstant PA.trace ∧ IsLocallyConstant PA.det ∧
      ∀ D : G →* A, (∀ g, ι (D g) = PB.det g) → PA.det = D := by
  choose t ht using htr
  obtain ⟨D, hD⟩ := hdet
  let PA : GaloisDeformation.Pseudorep G A :=
    { trace := t
      det := D
      trace_one := hι (by rw [ht 1, map_ofNat, PB.trace_one])
      trace_mul_comm := fun g h ↦ hι (by rw [ht, ht, PB.trace_mul_comm])
      cayley_hamilton_trace := fun g h ↦ hι (by
        simp only [map_add, map_sub, map_mul, map_zero, ht, hD]
        exact PB.cayley_hamilton_trace g h)
      trace_trilinear := fun g h l ↦ hι (by
        simp only [map_add, map_sub, map_mul, ht]
        exact PB.trace_trilinear g h l) }
  have hmap : PA.map ι = PB := by
    ext g
    · exact ht g
    · exact hD g
  have hlc_tr : IsLocallyConstant PA.trace := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro a
    have hfib : PA.trace ⁻¹' {a} = PB.trace ⁻¹' {ι a} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← ht g]; exact congrArg ι h, fun h ↦ hι ((ht g).trans h)⟩
    rw [hfib]
    exact hPBtr.isOpen_fiber (ι a)
  have hlc_det : IsLocallyConstant PA.det := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro a
    have hfib : (PA.det : G → A) ⁻¹' {a} = (PB.det : G → B) ⁻¹' {ι a} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← hD g]; exact congrArg ι h, fun h ↦ hι ((hD g).trans h)⟩
    rw [hfib]
    exact hPBdet.isOpen_fiber (ι a)
  refine ⟨PA, hmap, hlc_tr, hlc_det, fun D' hD' ↦ ?_⟩
  ext g
  exact hι ((hD g).trans (hD' g).symm)

end LocalQuotientHelpers

/-! ### 3. Construction of the Universal Fixed-Determinant Pseudodeformation Ring -/

section UniversalConstruction

/-- **Universal fixed-determinant two-dimensional pseudodeformation ring of `G_{ℚ_p}`**:
for any prime `p`, nonarchimedean local field `L`, locally constant residual pseudorepresentation
`P₀`, and continuous determinant lift `ζ : G_{ℚ_p} →ₜ* 𝒪[L]ˣ`, there exists a complete
Noetherian local `𝒪[L]`-algebra `(Rps, resMap, Puniv)` representing continuous fixed-determinant
pseudodeformations of `(P₀, ζ)` on `ArtinLocalAlg 𝒪[L] 𝓀[L]`. -/
theorem exists_universal_fixedDet_pseudodeformation_ring
    (p : ℕ) [Fact p.Prime]
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (P₀ : GaloisDeformation.Pseudorep (Field.absoluteGaloisGroup ℚ_[p]) 𝓀[L])
    (hP₀ : IsLocallyConstant P₀.trace ∧ IsLocallyConstant P₀.det)
    (ζ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* 𝒪[L]ˣ)
    (hζ : ((IsLocalRing.residue 𝒪[L]).toMonoidHom.comp (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom =
      P₀.det) :
    ∃ (Rps : Type) (_ : CommRing Rps) (_ : Algebra 𝒪[L] Rps)
      (resMap : Rps →ₐ[𝒪[L]] 𝓀[L])
      (Puniv : GaloisDeformation.Pseudorep (Field.absoluteGaloisGroup ℚ_[p]) Rps),
      IsNoetherianRing Rps ∧
      (∃ (_ : IsLocalRing Rps), IsAdicComplete (IsLocalRing.maximalIdeal Rps) Rps) ∧
      Puniv.map resMap.toRingHom = P₀ ∧
      Puniv.det = ((algebraMap 𝒪[L] Rps).toMonoidHom.comp (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom ∧
      (∀ (A : ArtinLocalAlg 𝒪[L] 𝓀[L]) (φ : Rps →ₐ[𝒪[L]] A.obj.left),
        A.augmentation.comp φ = resMap →
        IsLocallyConstant (Puniv.map φ.toRingHom).trace ∧
          IsLocallyConstant (Puniv.map φ.toRingHom).det) ∧
      ∀ (A : ArtinLocalAlg 𝒪[L] 𝓀[L]) (D : GaloisDeformation.Pseudodeformation P₀ A),
        (IsLocallyConstant D.toPseudorep.trace ∧ IsLocallyConstant D.toPseudorep.det) →
        D.toPseudorep.det =
          ((algebraMap 𝒪[L] A.obj.left).toMonoidHom.comp (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom →
        ∃! φ : Rps →ₐ[𝒪[L]] A.obj.left,
          A.augmentation.comp φ = resMap ∧ Puniv.map φ.toRingHom = D.toPseudorep := by
  let G := Field.absoluteGaloisGroup ℚ_[p]
  have hcompO : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪[L]) 𝒪[L] :=
    isAdicComplete_ringOfIntegers L
  have hresSurj : Function.Surjective (algebraMap 𝒪[L] 𝓀[L]) := IsLocalRing.residue_surjective
  obtain ⟨g, hg⟩ := exists_three_topological_generators p
  let H : Subgroup G := Subgroup.closure (Set.range g)
  let w : Fin 7 → G := frickeWord g
  choose t₀ ht₀ using fun i : Fin 7 ↦ hresSurj (P₀.trace (w i))
  obtain ⟨S, _, _, _, _, _, augS, xS, haugSurj, hxS0, hunivS⟩ :=
    exists_formalPowerSeriesRing 𝒪[L] 𝓀[L] hresSurj 7
  have hkerAugS : RingHom.ker augS.toRingHom = IsLocalRing.maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective augS.toRingHom haugSurj)
  let sGen : Fin 7 → S := fun i ↦ algebraMap 𝒪[L] S (t₀ i) + xS i
  have haugGen : ∀ i : Fin 7, augS (sGen i) = P₀.trace (w i) := fun i ↦ by
    change augS (algebraMap 𝒪[L] S (t₀ i) + xS i) = P₀.trace (w i)
    rw [map_add, augS.commutes, hxS0 i, add_zero, ht₀ i]
  -- Admissible ideals `J ⊆ S`: open-Artinian quotients carrying a continuous fixed-det lift
  -- whose traces on the 7 Fricke–Vogt words are the classes of `sGen i`.
  let IsAdm (J : Ideal S) : Prop :=
    (∃ n : ℕ, IsLocalRing.maximalIdeal S ^ n ≤ J) ∧
    J ≤ IsLocalRing.maximalIdeal S ∧
    ∃ P : GaloisDeformation.Pseudorep G (S ⧸ J),
      IsLocallyConstant P.trace ∧ IsLocallyConstant P.det ∧
      P.det = ((algebraMap 𝒪[L] (S ⧸ J)).toMonoidHom.comp (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom ∧
      ∀ i : Fin 7, P.trace (w i) = Ideal.Quotient.mk J (sGen i)
  -- Uniqueness of the witness on any admissible quotient `S ⧸ J`.
  have hAdmUniq : ∀ {J : Ideal S} {P₁ P₂ : GaloisDeformation.Pseudorep G (S ⧸ J)},
      IsLocallyConstant P₁.trace → IsLocallyConstant P₂.trace →
      P₁.det = P₂.det → (∀ i : Fin 7, P₁.trace (w i) = P₂.trace (w i)) → P₁ = P₂ := by
    intro J P₁ P₂ h1 h2 hdet hw
    have htr : P₁.trace = P₂.trace :=
      eq_of_isLocallyConstant_of_dense_subgroup hg h1 h2
        (pseudorep_trace_eq_of_frickeWord hdet hw)
    ext x
    · exact congrFun htr x
    · exact congrArg (fun f : G →* S ⧸ J ↦ f x) hdet
  -- Admissibility of `maximalIdeal S`.
  have hAdmMax : IsAdm (IsLocalRing.maximalIdeal S) := by
    refine ⟨⟨1, by simp⟩, le_rfl, ?_⟩
    let e : (S ⧸ IsLocalRing.maximalIdeal S) ≃ₐ[𝒪[L]] 𝓀[L] :=
      (Ideal.quotientEquivAlgOfEq 𝒪[L] hkerAugS.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective haugSurj)
    let Pmax : GaloisDeformation.Pseudorep G (S ⧸ IsLocalRing.maximalIdeal S) :=
      P₀.map e.symm.toRingHom
    have hdetMax : Pmax.det =
        ((algebraMap 𝒪[L] (S ⧸ IsLocalRing.maximalIdeal S)).toMonoidHom.comp
          (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom := by
      ext x
      apply e.injective
      change e (e.symm (P₀.det x)) = e (algebraMap 𝒪[L] _ (ζ x : 𝒪[L]))
      rw [e.apply_symm_apply, e.commutes]
      exact (congrArg (fun f : G →* 𝓀[L] ↦ f x) hζ).symm
    have hwMax : ∀ i : Fin 7, Pmax.trace (w i) = Ideal.Quotient.mk _ (sGen i) := fun i ↦ by
      apply e.injective
      change e (e.symm (P₀.trace (w i))) = e (Ideal.Quotient.mk _ (sGen i))
      rw [e.apply_symm_apply]
      have hemk : ∀ s : S, e (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) s) = augS s :=
        fun s ↦ rfl
      rw [hemk, haugGen i]
    exact ⟨Pmax, hP₀.1.comp e.symm, hP₀.2.comp e.symm, hdetMax, hwMax⟩
  -- Upward closure of admissible ideals below `maximalIdeal S`.
  have hAdmMono : ∀ {J₁ J₂ : Ideal S}, IsAdm J₁ → J₁ ≤ J₂ → J₂ ≤ IsLocalRing.maximalIdeal S →
      IsAdm J₂ := by
    rintro J₁ J₂ ⟨⟨n, hn⟩, -, P₁, h1tr, h1det, h1ζ, h1w⟩ h12 h2max
    let f : S ⧸ J₁ →+* S ⧸ J₂ := Ideal.Quotient.factor h12
    have hfacO : ∀ c : 𝒪[L], f (algebraMap 𝒪[L] (S ⧸ J₁) c) = algebraMap 𝒪[L] (S ⧸ J₂) c :=
      fun _ ↦ rfl
    refine ⟨⟨n, hn.trans h12⟩, h2max, P₁.map f, h1tr.comp f, h1det.comp f, ?_, fun i ↦ ?_⟩
    · ext x
      have hx := congrArg f (congrArg (fun d : G →* S ⧸ J₁ ↦ d x) h1ζ)
      simpa [f, hfacO] using hx
    · simpa [f] using congrArg f (h1w i)
  -- Closure of admissible ideals under binary intersection `J₁ ⊓ J₂`.
  have hAdmInf : ∀ {J₁ J₂ : Ideal S}, IsAdm J₁ → IsAdm J₂ → IsAdm (J₁ ⊓ J₂) := by
    rintro J₁ J₂ ⟨⟨n₁, hn₁⟩, h1max, P₁, h1tr, h1det, h1ζ, h1w⟩
      ⟨⟨n₂, hn₂⟩, -, P₂, h2tr, h2det, h2ζ, h2w⟩
    refine ⟨⟨max n₁ n₂, le_inf
      ((Ideal.pow_le_pow_right (le_max_left n₁ n₂)).trans hn₁)
      ((Ideal.pow_le_pow_right (le_max_right n₁ n₂)).trans hn₂)⟩, inf_le_left.trans h1max, ?_⟩
    let P12 : GaloisDeformation.Pseudorep G ((S ⧸ J₁) × (S ⧸ J₂)) := pseudorep_prod P₁ P₂
    have h12tr : IsLocallyConstant P12.trace := h1tr.prodMk h2tr
    have h12det : IsLocallyConstant P12.det := h1det.prodMk h2det
    let Δ : S →ₐ[𝒪[L]] (S ⧸ J₁) × (S ⧸ J₂) :=
      AlgHom.prod (Ideal.Quotient.mkₐ 𝒪[L] J₁) (Ideal.Quotient.mkₐ 𝒪[L] J₂)
    have hkerΔ : RingHom.ker Δ.toRingHom = J₁ ⊓ J₂ := by
      ext s
      simp [Δ, Ideal.Quotient.eq_zero_iff_mem]
    let ι : S ⧸ (J₁ ⊓ J₂) →ₐ[𝒪[L]] (S ⧸ J₁) × (S ⧸ J₂) :=
      Ideal.Quotient.liftₐ (J₁ ⊓ J₂) Δ fun s hs ↦ by
        rw [← hkerΔ] at hs; exact hs
    have hιinj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hkerΔ]
      exact hq
    have hdetVal : ∀ y : G, P12.det y = algebraMap 𝒪[L] _ (ζ y : 𝒪[L]) := fun y ↦ by
      refine Prod.ext ?_ ?_
      · exact congrArg (fun f : G →* S ⧸ J₁ ↦ f y) h1ζ
      · exact congrArg (fun f : G →* S ⧸ J₂ ↦ f y) h2ζ
    have htrRan : ∀ y : G, ∃ a : S ⧸ (J₁ ⊓ J₂), ι a = P12.trace y := by
      have hsub : Algebra.adjoin 𝒪[L] (Set.range (P12.trace ∘ w)) ≤ ι.range := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact ⟨Ideal.Quotient.mk (J₁ ⊓ J₂) (sGen i),
          Prod.ext (h1w i).symm (h2w i).symm⟩
      have hH : ∀ y ∈ H, P12.trace y ∈ (ι.range : Set ((S ⧸ J₁) × (S ⧸ J₂))) := fun y hy ↦
        hsub (pseudorep_trace_mem_adjoin_frickeWord P12
          (fun z ↦ ⟨(ζ z : 𝒪[L]), (hdetVal z).symm⟩) y hy)
      intro y
      exact mem_of_isLocallyConstant_of_dense_subgroup hg h12tr hH y
    let Dinf : G →* S ⧸ (J₁ ⊓ J₂) :=
      ((algebraMap 𝒪[L] (S ⧸ (J₁ ⊓ J₂))).toMonoidHom.comp (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom
    have hDinf : ∀ y : G, ι (Dinf y) = P12.det y := fun y ↦ by
      rw [hdetVal y]
      exact ι.commutes (ζ y : 𝒪[L])
    obtain ⟨Pinf, hPinfMap, hPinfTr, hPinfDet, hPinfDetEq⟩ :=
      exists_pseudorep_pullback_injective ι.toRingHom hιinj P12 h12tr h12det htrRan ⟨Dinf, hDinf⟩
    refine ⟨Pinf, hPinfTr, hPinfDet, hPinfDetEq Dinf hDinf, fun i ↦ hιinj ?_⟩
    have h1 := congrArg (fun P : GaloisDeformation.Pseudorep G _ ↦ P.trace (w i)) hPinfMap
    exact h1.trans (Prod.ext (h1w i) (h2w i))
  -- For each `k : ℕ`, choose the least admissible ideal `Ik k` containing
  -- `maximalIdeal S ^ (k + 1)`.
  have hExistsMin : ∀ k : ℕ, ∃ J : Ideal S,
      IsAdm J ∧ IsLocalRing.maximalIdeal S ^ (k + 1) ≤ J ∧
      ∀ J' : Ideal S, IsAdm J' → IsLocalRing.maximalIdeal S ^ (k + 1) ≤ J' → J ≤ J' := by
    intro k
    let K : Ideal S := IsLocalRing.maximalIdeal S ^ (k + 1)
    have hKmax : K ≤ IsLocalRing.maximalIdeal S := Ideal.pow_le_self (Nat.succ_ne_zero k)
    have : IsArtinianRing (S ⧸ K) := isArtinianRing_quotient_of_pow_le hKmax le_rfl
    let ℬ : Set (Ideal (S ⧸ K)) :=
      { Q | ∃ J : Ideal S, IsAdm J ∧ K ≤ J ∧ J.map (Ideal.Quotient.mk K) = Q }
    have hℬne : ℬ.Nonempty := ⟨(IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk K),
      IsLocalRing.maximalIdeal S, hAdmMax, hKmax, rfl⟩
    obtain ⟨Q₀, ⟨J₀, hJ₀adm, hKJ₀, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal ℬ hℬne
    refine ⟨J₀, hJ₀adm, hKJ₀, fun J' hJ'adm hKJ' ↦ ?_⟩
    have hinfAdm : IsAdm (J₀ ⊓ J') := hAdmInf hJ₀adm hJ'adm
    have hKinf : K ≤ J₀ ⊓ J' := le_inf hKJ₀ hKJ'
    have hle : (J₀ ⊓ J').map (Ideal.Quotient.mk K) ≤ J₀.map (Ideal.Quotient.mk K) :=
      Ideal.map_mono inf_le_left
    have heqMap : (J₀ ⊓ J').map (Ideal.Quotient.mk K) = J₀.map (Ideal.Quotient.mk K) := by
      by_contra hne
      exact hmin _ ⟨J₀ ⊓ J', hinfAdm, hKinf, rfl⟩ (lt_of_le_of_ne hle hne)
    have hcomap : ∀ {A : Ideal S}, K ≤ A →
        (A.map (Ideal.Quotient.mk K)).comap (Ideal.Quotient.mk K) = A := fun {A} hKA ↦ by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      change A ⊔ RingHom.ker (Ideal.Quotient.mk K) = A
      rw [Ideal.mk_ker, sup_eq_left.mpr hKA]
    have hinfEq : J₀ ⊓ J' = J₀ := by
      rw [← hcomap hKinf, heqMap, hcomap hKJ₀]
    exact inf_eq_left.mp hinfEq
  choose Ik hIkAdm hIkPow hIkLeast using hExistsMin
  have hIkAnti : ∀ k : ℕ, Ik (k + 1) ≤ Ik k := fun k ↦
    hIkLeast (k + 1) (Ik k) (hIkAdm k)
      ((Ideal.pow_le_pow_right (Nat.le_succ (k + 1))).trans (hIkPow k))
  have hIkAntiLe : ∀ {m n : ℕ}, m ≤ n → Ik n ≤ Ik m := fun {m n} hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hIkAnti (m + d)).trans ih
  have hIkSup : ∀ k : ℕ, Ik (k + 1) ⊔ IsLocalRing.maximalIdeal S ^ (k + 1) = Ik k := fun k ↦ by
    refine le_antisymm (sup_le (hIkAnti k) (hIkPow k)) ?_
    have hsupMax : Ik (k + 1) ⊔ IsLocalRing.maximalIdeal S ^ (k + 1) ≤ IsLocalRing.maximalIdeal S :=
      sup_le (hIkAdm (k + 1)).2.1 (Ideal.pow_le_self (Nat.succ_ne_zero k))
    have hsupAdm : IsAdm (Ik (k + 1) ⊔ IsLocalRing.maximalIdeal S ^ (k + 1)) :=
      hAdmMono (hIkAdm (k + 1)) le_sup_left hsupMax
    exact hIkLeast k _ hsupAdm le_sup_right
  -- Define `I := ⨅ k, Ik k` and prove the Mittag-Leffler identity `I ⊔ 𝔪_S^(k+1) = Ik k`.
  let I : Ideal S := ⨅ k : ℕ, Ik k
  have hImax : I ≤ IsLocalRing.maximalIdeal S := (iInf_le Ik 0).trans (hIkAdm 0).2.1
  have hISup : ∀ k : ℕ, I ⊔ IsLocalRing.maximalIdeal S ^ (k + 1) = Ik k := fun k ↦ by
    refine le_antisymm (sup_le (iInf_le Ik k) (hIkPow k)) fun x hx ↦ ?_
    have hstep : ∀ n : ℕ, ∀ z : S, z ∈ Ik (k + n) →
        ∃ z' ∈ Ik (k + n + 1), z' - z ∈ IsLocalRing.maximalIdeal S ^ (k + n + 1) := by
      intro n z hz
      rw [← hIkSup (k + n), Submodule.mem_sup] at hz
      rcases hz with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, by simpa using neg_mem hb⟩
    let stepPair : (n : ℕ) → { z : S // z ∈ Ik (k + n) } → { z : S // z ∈ Ik (k + (n + 1)) } :=
      fun n z ↦ ⟨Classical.choose (hstep n z.1 z.2), (Classical.choose_spec (hstep n z.1 z.2)).1⟩
    let seqSub : (n : ℕ) → { z : S // z ∈ Ik (k + n) } := fun n ↦
      Nat.rec ⟨x, hx⟩ stepPair n
    let seq : ℕ → S := fun n ↦ (seqSub n).1
    have hseqMem : ∀ n : ℕ, seq n ∈ Ik (k + n) := fun n ↦ (seqSub n).2
    have hseqZero : seq 0 = x := rfl
    have hseqDiff : ∀ n : ℕ,
        seq (n + 1) - seq n ∈ IsLocalRing.maximalIdeal S ^ (k + n + 1) := fun n ↦
      (Classical.choose_spec (hstep n (seqSub n).1 (seqSub n).2)).2
    let f : ℕ → S := fun m ↦ if k ≤ m then seq (m - k) else x
    have hf_ge : ∀ n : ℕ, f (k + n) = seq n := fun n ↦ by
      simp [f]
    have hfCauchy : ∀ {m n : ℕ}, m ≤ n →
        f m ≡ f n [SMOD (IsLocalRing.maximalIdeal S ^ m • (⊤ : Submodule S S))] := by
      have hsucc : ∀ m : ℕ, f (m + 1) - f m ∈ IsLocalRing.maximalIdeal S ^ m := fun m ↦ by
        by_cases hkm : k ≤ m
        · have hkm1 : k ≤ m + 1 := by omega
          have heq : m + 1 - k = (m - k) + 1 := by omega
          have hfm : f m = seq (m - k) := by simp [f, hkm]
          have hfm1 : f (m + 1) = seq ((m - k) + 1) := by simp [f, hkm1, heq]
          rw [hfm, hfm1]
          have hpow := hseqDiff (m - k)
          have hidx : k + (m - k) + 1 = m + 1 := by omega
          rw [hidx] at hpow
          exact Ideal.pow_le_pow_right (Nat.le_succ m) hpow
        · by_cases hkm1 : k ≤ m + 1
          · have heq : m + 1 - k = 0 := by omega
            have hfm : f m = x := by simp [f, hkm]
            have hfm1 : f (m + 1) = x := by simp [f, hkm1, heq, hseqZero]
            rw [hfm, hfm1, sub_self]
            exact (IsLocalRing.maximalIdeal S ^ m).zero_mem
          · have hfm : f m = x := by simp [f, hkm]
            have hfm1 : f (m + 1) = x := by simp [f, hkm1]
            rw [hfm, hfm1, sub_self]
            exact (IsLocalRing.maximalIdeal S ^ m).zero_mem
      intro m n hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep' : f (m + d + 1) - f (m + d) ∈ IsLocalRing.maximalIdeal S ^ m :=
          Ideal.pow_le_pow_right (Nat.le_add_right m d) (hsucc (m + d))
        have heq : f m - f (m + (d + 1)) = (f m - f (m + d)) - (f (m + d + 1) - f (m + d)) := by
          rw [← add_assoc]; ring
        rw [heq]
        exact sub_mem ih hstep'
    obtain ⟨y, hy⟩ :=
      (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal S) S).prec hfCauchy
    have hyMem : ∀ m : ℕ, f m - y ∈ IsLocalRing.maximalIdeal S ^ m := fun m ↦ by
      have hm := hy m
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hm
      exact hm
    have hyI : y ∈ I := by
      rw [Ideal.mem_iInf]
      intro j
      have h1 : f (k + (j + 1)) - y ∈ IsLocalRing.maximalIdeal S ^ (k + j + 1) := by
        simpa [add_assoc] using hyMem (k + (j + 1))
      have h2 : f (k + (j + 1)) ∈ Ik (k + j) := by
        rw [hf_ge]
        exact hIkAnti (k + j) (hseqMem (j + 1))
      have h3 : y ∈ Ik (k + j) := by
        have hpow : f (k + (j + 1)) - y ∈ Ik (k + j) := hIkPow (k + j) h1
        have heq : y = f (k + (j + 1)) - (f (k + (j + 1)) - y) := by ring
        rw [heq]
        exact sub_mem h2 hpow
      exact hIkAntiLe (Nat.le_add_left j k) h3
    have hxy : x - y ∈ IsLocalRing.maximalIdeal S ^ (k + 1) := by
      have h1 : f (k + 1) - y ∈ IsLocalRing.maximalIdeal S ^ (k + 1) := hyMem (k + 1)
      have h2 : seq 1 - x ∈ IsLocalRing.maximalIdeal S ^ (k + 1) := by
        simpa [hseqZero] using hseqDiff 0
      have hfk1 : f (k + 1) = seq 1 := hf_ge 1
      rw [hfk1] at h1
      have heq : x - y = seq 1 - y - (seq 1 - x) := by ring
      rw [heq]
      exact sub_mem h1 h2
    rw [Submodule.mem_sup]
    exact ⟨y, hyI, x - y, hxy, by ring⟩
  -- Build `Rps := S ⧸ I` with its local, Noetherian, complete, and augmentation structures.
  let Rps : Type := S ⧸ I
  have hIne : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top hImax
  have : Nontrivial Rps := Ideal.Quotient.nontrivial_iff.mpr hIne
  have : IsLocalRing Rps :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hCompRps : IsAdicComplete (IsLocalRing.maximalIdeal Rps) Rps :=
    isAdicComplete_quotient_local hImax
  let resMap : Rps →ₐ[𝒪[L]] 𝓀[L] :=
    Ideal.Quotient.liftₐ I augS fun s hs ↦ by
      have : s ∈ RingHom.ker augS.toRingHom := by rw [hkerAugS]; exact hImax hs
      exact this
  have hresMapSurj : Function.Surjective resMap := fun c ↦ by
    obtain ⟨s, rfl⟩ := haugSurj c
    exact ⟨Ideal.Quotient.mk I s, rfl⟩
  have hkerResMap : RingHom.ker resMap.toRingHom = IsLocalRing.maximalIdeal Rps :=
    IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective resMap.toRingHom hresMapSurj)
  -- Projections `π k : Rps →+* S ⧸ Ik k` with kernel `maximalIdeal Rps ^ (k + 1)`.
  let π : (k : ℕ) → Rps →+* S ⧸ Ik k := fun k ↦ Ideal.Quotient.factor (iInf_le Ik k)
  have hπSurj : ∀ k : ℕ, Function.Surjective (π k) := fun k ↦
    Ideal.Quotient.factor_surjective (iInf_le Ik k)
  have hkerπ : ∀ k : ℕ, RingHom.ker (π k) = IsLocalRing.maximalIdeal Rps ^ (k + 1) := fun k ↦ by
    have hmapM : (IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk I) =
        IsLocalRing.maximalIdeal Rps :=
      map_maximalIdeal_of_surj (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    rw [← hmapM, ← Ideal.map_pow]
    ext q
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (Ik k) s = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hISup k, Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective]
    constructor
    · intro hs
      rw [Submodule.mem_sup] at hs
      rcases hs with ⟨a, ha, b, hb, rfl⟩
      refine ⟨b, hb, ?_⟩
      rw [Ideal.Quotient.eq]
      have : b - (a + b) = -a := by ring
      rw [this]
      exact neg_mem ha
    · rintro ⟨b, hb, hbq⟩
      rw [Ideal.Quotient.eq] at hbq
      rw [Submodule.mem_sup]
      refine ⟨s - b, neg_mem_iff.mp (by simpa using hbq), b, hb, by ring⟩
  -- Choose the compatible admissible pseudorepresentations `Pk k` over `S ⧸ Ik k`.
  choose Pk hPkTr hPkDet hPkζ hPkw using fun k : ℕ ↦ (hIkAdm k).2.2
  have hPkCompat : ∀ k : ℕ,
      (Pk (k + 1)).map (Ideal.Quotient.factor (hIkAnti k)) = Pk k := fun k ↦ by
    have hfacO : ∀ c : 𝒪[L],
        Ideal.Quotient.factor (hIkAnti k) (algebraMap 𝒪[L] (S ⧸ Ik (k + 1)) c) =
          algebraMap 𝒪[L] (S ⧸ Ik k) c := fun _ ↦ rfl
    refine hAdmUniq ((hPkTr (k + 1)).comp _) (hPkTr k) ?_ fun i ↦ ?_
    · ext x
      have h1 := congrArg (Ideal.Quotient.factor (hIkAnti k))
        (congrArg (fun d : G →* S ⧸ Ik (k + 1) ↦ d x) (hPkζ (k + 1)))
      have h2 := congrArg (fun d : G →* S ⧸ Ik k ↦ d x) (hPkζ k)
      simpa [hfacO] using h1.trans h2.symm
    · simpa using (congrArg (Ideal.Quotient.factor (hIkAnti k)) (hPkw (k + 1) i)).trans
        (hPkw k i).symm
  -- Assemble `Tuniv : G → Rps` by adic precompleteness of `Rps`.
  have hExistsT : ∀ x : G, ∃ r : Rps, ∀ k : ℕ, π k r = (Pk k).trace x := by
    intro x
    choose lift hlift using fun k : ℕ ↦ hπSurj k ((Pk k).trace x)
    let f : ℕ → Rps := fun m ↦ if m = 0 then 0 else lift (m - 1)
    have hfCauchy : ∀ {m n : ℕ}, m ≤ n →
        f m ≡ f n [SMOD (IsLocalRing.maximalIdeal Rps ^ m • (⊤ : Submodule Rps Rps))] := by
      have hsucc : ∀ m : ℕ, f (m + 1) - f m ∈ IsLocalRing.maximalIdeal Rps ^ m := fun m ↦ by
        cases m with
        | zero => simp
        | succ m =>
          have hfm : f (m + 1) = lift m := by simp [f]
          have hfm1 : f (m + 2) = lift (m + 1) := by simp [f]
          rw [hfm, hfm1]
          have hmem : lift (m + 1) - lift m ∈ RingHom.ker (π m) := by
            rw [RingHom.mem_ker, map_sub, sub_eq_zero, hlift m]
            have hfac : (Ideal.Quotient.factor (hIkAnti m)).comp (π (m + 1)) = π m := by
              ext s; rfl
            rw [← hfac, RingHom.comp_apply, hlift (m + 1)]
            exact congrArg (fun P : GaloisDeformation.Pseudorep G _ ↦ P.trace x) (hPkCompat m)
          rw [hkerπ m] at hmem
          exact hmem
      intro m n hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep' : f (m + d + 1) - f (m + d) ∈ IsLocalRing.maximalIdeal Rps ^ m :=
          Ideal.pow_le_pow_right (Nat.le_add_right m d) (hsucc (m + d))
        have heq : f m - f (m + (d + 1)) = (f m - f (m + d)) - (f (m + d + 1) - f (m + d)) := by
          rw [← add_assoc]; ring
        rw [heq]
        exact sub_mem ih hstep'
    obtain ⟨r, hr⟩ := hCompRps.toIsPrecomplete.prec hfCauchy
    refine ⟨r, fun k ↦ ?_⟩
    have hk := hr (k + 1)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← hkerπ k, RingHom.mem_ker, map_sub,
      sub_eq_zero] at hk
    have hfk : f (k + 1) = lift k := by simp [f]
    rw [hfk, hlift k] at hk
    exact hk.symm
  choose Tuniv hTuniv using hExistsT
  have hHausπ : ∀ a b : Rps, (∀ k : ℕ, π k a = π k b) → a = b := fun a b hab ↦ by
    apply (IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal Rps)).mpr
    intro n
    cases n with
    | zero => simp [SModEq.sub_mem]
    | succ n =>
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← hkerπ n, RingHom.mem_ker, map_sub,
        sub_eq_zero]
      exact hab n
  let Duniv : G →* Rps :=
    ((algebraMap 𝒪[L] Rps).toMonoidHom.comp (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom
  have hπDet : ∀ (k : ℕ) (x : G), π k (Duniv x) = (Pk k).det x := fun k x ↦ by
    have hfacO : ∀ c : 𝒪[L], π k (algebraMap 𝒪[L] Rps c) = algebraMap 𝒪[L] (S ⧸ Ik k) c :=
      fun _ ↦ rfl
    have hx := congrArg (fun d : G →* S ⧸ Ik k ↦ d x) (hPkζ k)
    simpa [Duniv, hfacO] using hx.symm
  let Puniv : GaloisDeformation.Pseudorep G Rps :=
    { trace := Tuniv
      det := Duniv
      trace_one := hHausπ _ _ fun k ↦ by rw [hTuniv 1 k, (Pk k).trace_one, map_ofNat]
      trace_mul_comm := fun a b ↦ hHausπ _ _ fun k ↦ by
        rw [hTuniv (a * b) k, hTuniv (b * a) k, (Pk k).trace_mul_comm]
      cayley_hamilton_trace := fun a b ↦ hHausπ _ _ fun k ↦ by
        simp only [map_add, map_sub, map_mul, map_zero, hTuniv _ k, hπDet k]
        exact (Pk k).cayley_hamilton_trace a b
      trace_trilinear := fun a b c ↦ hHausπ _ _ fun k ↦ by
        simp only [map_add, map_sub, map_mul, hTuniv _ k]
        exact (Pk k).trace_trilinear a b c }
  have hPunivMapπ : ∀ k : ℕ, Puniv.map (π k) = Pk k := fun k ↦ by
    ext x
    · exact hTuniv x k
    · exact hπDet k x
  have hPunivW : ∀ i : Fin 7, Puniv.trace (w i) = Ideal.Quotient.mk I (sGen i) := fun i ↦
    hHausπ _ _ fun k ↦ (hTuniv (w i) k).trans (hPkw k i)
  -- Verify `Puniv.map resMap.toRingHom = P₀`.
  have hPunivRes : Puniv.map resMap.toRingHom = P₀ := by
    let res0 : S ⧸ Ik 0 →+* 𝓀[L] :=
      Ideal.Quotient.lift (Ik 0) augS.toRingHom fun s hs ↦ by
        have : s ∈ RingHom.ker augS.toRingHom := by rw [hkerAugS]; exact (hIkAdm 0).2.1 hs
        exact this
    have hfac0 : res0.comp (π 0) = resMap.toRingHom := by
      ext s; rfl
    have hP0map : (Pk 0).map res0 = P₀ := by
      have hdet0 : ((Pk 0).map res0).det = P₀.det := by
        ext x
        have hx := congrArg res0 (congrArg (fun d : G →* S ⧸ Ik 0 ↦ d x) (hPkζ 0))
        have hresO : ∀ c : 𝒪[L], res0 (algebraMap 𝒪[L] (S ⧸ Ik 0) c) =
            IsLocalRing.residue 𝒪[L] c := fun c ↦ by
          change augS (algebraMap 𝒪[L] S c) = algebraMap 𝒪[L] 𝓀[L] c
          exact augS.commutes c
        have h1 : res0 ((Pk 0).det x) = IsLocalRing.residue 𝒪[L] (ζ x : 𝒪[L]) := by
          simpa [hresO] using hx
        exact h1.trans (congrArg (fun f : G →* 𝓀[L] ↦ f x) hζ)
      have hw0 : ∀ i : Fin 7, ((Pk 0).map res0).trace (w i) = P₀.trace (w i) := fun i ↦ by
        change res0 ((Pk 0).trace (w i)) = P₀.trace (w i)
        rw [hPkw 0 i]
        exact haugGen i
      have htr0 : ((Pk 0).map res0).trace = P₀.trace :=
        eq_of_isLocallyConstant_of_dense_subgroup hg ((hPkTr 0).comp res0) hP₀.1
          (pseudorep_trace_eq_of_frickeWord hdet0 hw0)
      ext x
      · exact congrFun htr0 x
      · exact congrArg (fun f : G →* 𝓀[L] ↦ f x) hdet0
    rw [← hfac0, ← GaloisDeformation.Pseudorep.map_comp, hPunivMapπ 0, hP0map]
  -- Verify local constancy for every Artinian specialization `φ : Rps →ₐ[𝒪[L]] A`.
  have hArtinLC : ∀ (A : ArtinLocalAlg 𝒪[L] 𝓀[L]) (φ : Rps →ₐ[𝒪[L]] A.obj.left),
      A.augmentation.comp φ = resMap →
      IsLocallyConstant (Puniv.map φ.toRingHom).trace ∧
        IsLocallyConstant (Puniv.map φ.toRingHom).det := by
    intro A φ hφaug
    obtain ⟨N, hN⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A.obj.left).mp inferInstance
    have hkerLe : IsLocalRing.maximalIdeal Rps ^ (N + 1) ≤ RingHom.ker φ.toRingHom := by
      have hmLe : IsLocalRing.maximalIdeal Rps ≤
          (IsLocalRing.maximalIdeal A.obj.left).comap φ.toRingHom := by
        intro r hr
        rw [Ideal.mem_comap, ← ArtinLocalAlg.ker_augmentation, RingHom.mem_ker]
        have h1 := congrArg (fun f : Rps →ₐ[𝒪[L]] 𝓀[L] ↦ f r) hφaug
        rw [← hkerResMap, RingHom.mem_ker] at hr
        exact h1.trans hr
      have hpow1 : IsLocalRing.maximalIdeal Rps ^ N ≤ RingHom.ker φ.toRingHom := by
        intro r hr
        rw [RingHom.mem_ker]
        have hmem : φ r ∈ IsLocalRing.maximalIdeal A.obj.left ^ N :=
          Ideal.le_comap_pow φ.toRingHom N (Ideal.pow_right_mono hmLe N hr)
        rw [hN, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      exact (Ideal.pow_le_pow_right (Nat.le_succ N)).trans hpow1
    have hfacN : ∃ ψ : S ⧸ Ik N →+* A.obj.left, ψ.comp (π N) = φ.toRingHom := by
      let ψ : S ⧸ Ik N →+* A.obj.left :=
        Ideal.Quotient.lift (Ik N) (φ.toRingHom.comp (Ideal.Quotient.mk I)) fun s hs ↦ by
          have hs' : Ideal.Quotient.mk I s ∈ RingHom.ker (π N) := by
            rw [RingHom.mem_ker]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
          rw [hkerπ N] at hs'
          exact hkerLe hs'
      refine ⟨ψ, ?_⟩
      ext s
      rfl
    obtain ⟨ψ, hψ⟩ := hfacN
    rw [← hψ, ← GaloisDeformation.Pseudorep.map_comp, hPunivMapπ N]
    exact ⟨(hPkTr N).comp ψ, (hPkDet N).comp ψ⟩
  -- Verify universal property for every `A : ArtinLocalAlg 𝒪[L] 𝓀[L]` and `D`.
  have hUnivProp : ∀ (A : ArtinLocalAlg 𝒪[L] 𝓀[L]) (D : GaloisDeformation.Pseudodeformation P₀ A),
      (IsLocallyConstant D.toPseudorep.trace ∧ IsLocallyConstant D.toPseudorep.det) →
      D.toPseudorep.det =
        ((algebraMap 𝒪[L] A.obj.left).toMonoidHom.comp (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom →
      ∃! φ : Rps →ₐ[𝒪[L]] A.obj.left,
        A.augmentation.comp φ = resMap ∧ Puniv.map φ.toRingHom = D.toPseudorep := by
    intro A D hDlc hDdet
    obtain ⟨N, hN⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A.obj.left).mp inferInstance
    let a : Fin 7 → A.obj.left := fun i ↦
      D.toPseudorep.trace (w i) - algebraMap 𝒪[L] A.obj.left (t₀ i)
    have haMem : ∀ i : Fin 7, a i ∈ IsLocalRing.maximalIdeal A.obj.left := fun i ↦ by
      rw [← ArtinLocalAlg.ker_augmentation, RingHom.mem_ker]
      change A.augmentation (D.toPseudorep.trace (w i) - algebraMap 𝒪[L] A.obj.left (t₀ i)) = 0
      rw [map_sub, AlgHom.commutes, ht₀ i]
      have hred :=
        congrArg (fun P : GaloisDeformation.Pseudorep G 𝓀[L] ↦ P.trace (w i)) D.map_augmentation
      exact sub_eq_zero.mpr hred
    have haPow : ∀ i : Fin 7, a i ^ N = 0 := fun i ↦ by
      have hmem : a i ^ N ∈ IsLocalRing.maximalIdeal A.obj.left ^ N :=
        Ideal.pow_mem_pow (haMem i) N
      rw [hN, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    obtain ⟨φS, hφSx, hφSuniq⟩ := hunivS A.obj.left a N haPow
    have hφSaug : A.augmentation.comp φS = augS := by
      obtain ⟨_, _, huniqK⟩ := hunivS 𝓀[L] (fun _ ↦ (0 : 𝓀[L])) 1 (fun _ ↦ pow_one 0)
      have h1 : A.augmentation.comp φS = _ := huniqK (A.augmentation.comp φS) fun i ↦ by
        rw [AlgHom.comp_apply, hφSx i]
        exact (ArtinLocalAlg.augmentation_eq_zero_iff).mpr (haMem i)
      have h2 : augS = _ := huniqK augS hxS0
      exact h1.trans h2.symm
    let J : Ideal S := RingHom.ker φS.toRingHom
    have hJmax : J ≤ IsLocalRing.maximalIdeal S := by
      intro s hs
      rw [← hkerAugS, RingHom.mem_ker]
      have h1 := congrArg (fun f : S →ₐ[𝒪[L]] 𝓀[L] ↦ f s) hφSaug
      change augS s = 0
      rw [← h1, AlgHom.comp_apply]
      have hs0 : φS s = 0 := hs
      rw [hs0, map_zero]
    have hJpow : IsLocalRing.maximalIdeal S ^ (N + 1) ≤ J := by
      have hmLe : IsLocalRing.maximalIdeal S ≤
          (IsLocalRing.maximalIdeal A.obj.left).comap φS.toRingHom := by
        intro s hs
        rw [Ideal.mem_comap, ← ArtinLocalAlg.ker_augmentation, RingHom.mem_ker]
        have h1 := congrArg (fun f : S →ₐ[𝒪[L]] 𝓀[L] ↦ f s) hφSaug
        rw [← hkerAugS, RingHom.mem_ker] at hs
        exact h1.trans hs
      have hpowN : IsLocalRing.maximalIdeal S ^ N ≤ J := fun s hs ↦ by
        rw [RingHom.mem_ker]
        have hmem : φS s ∈ IsLocalRing.maximalIdeal A.obj.left ^ N :=
          Ideal.le_comap_pow φS.toRingHom N (Ideal.pow_right_mono hmLe N hs)
        rw [hN, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      exact (Ideal.pow_le_pow_right (Nat.le_succ N)).trans hpowN
    have hφSGen : ∀ i : Fin 7, φS (sGen i) = D.toPseudorep.trace (w i) := fun i ↦ by
      simp [sGen, hφSx i, a]
    -- Show `J = ker φS` is admissible by pulling `D.toPseudorep` back along `S ⧸ J ↪ A`.
    have hJadm : IsAdm J := by
      refine ⟨⟨N + 1, hJpow⟩, hJmax, ?_⟩
      let ι : S ⧸ J →ₐ[𝒪[L]] A.obj.left := Ideal.Quotient.liftₐ J φS fun _ hs ↦ hs
      have hιinj : Function.Injective ι := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
      have hdetVal : ∀ y : G, D.toPseudorep.det y = algebraMap 𝒪[L] A.obj.left (ζ y : 𝒪[L]) :=
        fun y ↦ congrArg (fun d : G →* A.obj.left ↦ d y) hDdet
      have htrRan : ∀ y : G, ∃ q : S ⧸ J, ι q = D.toPseudorep.trace y := by
        have hsub : Algebra.adjoin 𝒪[L] (Set.range (D.toPseudorep.trace ∘ w)) ≤ ι.range := by
          rw [Algebra.adjoin_le_iff]
          rintro _ ⟨i, rfl⟩
          exact ⟨Ideal.Quotient.mk J (sGen i), hφSGen i⟩
        have hH : ∀ y ∈ H, D.toPseudorep.trace y ∈ (ι.range : Set A.obj.left) := fun y hy ↦
          hsub (pseudorep_trace_mem_adjoin_frickeWord D.toPseudorep
            (fun z ↦ ⟨(ζ z : 𝒪[L]), (hdetVal z).symm⟩) y hy)
        intro y
        exact mem_of_isLocallyConstant_of_dense_subgroup hg hDlc.1 hH y
      let DJ : G →* S ⧸ J :=
        ((algebraMap 𝒪[L] (S ⧸ J)).toMonoidHom.comp (Units.coeHom 𝒪[L])).comp ζ.toMonoidHom
      have hDJ : ∀ y : G, ι (DJ y) = D.toPseudorep.det y := fun y ↦ by
        rw [hdetVal y]
        exact ι.commutes (ζ y : 𝒪[L])
      obtain ⟨PJ, hPJmap, hPJtr, hPJdet, hPJdetEq⟩ :=
        exists_pseudorep_pullback_injective ι.toRingHom hιinj D.toPseudorep hDlc.1 hDlc.2
          htrRan ⟨DJ, hDJ⟩
      refine ⟨PJ, hPJtr, hPJdet, hPJdetEq DJ hDJ, fun i ↦ hιinj ?_⟩
      have h1 := congrArg (fun P : GaloisDeformation.Pseudorep G A.obj.left ↦ P.trace (w i)) hPJmap
      exact h1.trans (hφSGen i).symm
    have hIJ : I ≤ J := (iInf_le Ik N).trans (hIkLeast N J hJadm hJpow)
    let φ : Rps →ₐ[𝒪[L]] A.obj.left := Ideal.Quotient.liftₐ I φS fun s hs ↦ hIJ hs
    have hφaug : A.augmentation.comp φ = resMap := by
      ext q
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact congrArg (fun f : S →ₐ[𝒪[L]] 𝓀[L] ↦ f s) hφSaug
    have hφP : Puniv.map φ.toRingHom = D.toPseudorep := by
      have hdetEq : (Puniv.map φ.toRingHom).det = D.toPseudorep.det := by
        rw [hDdet]
        ext x
        exact φ.commutes (ζ x : 𝒪[L])
      have hwEq : ∀ i : Fin 7, (Puniv.map φ.toRingHom).trace (w i) = D.toPseudorep.trace (w i) :=
        fun i ↦ by
          change φ (Puniv.trace (w i)) = D.toPseudorep.trace (w i)
          rw [hPunivW i]
          exact hφSGen i
      have htrEq : (Puniv.map φ.toRingHom).trace = D.toPseudorep.trace :=
        eq_of_isLocallyConstant_of_dense_subgroup hg (hArtinLC A φ hφaug).1 hDlc.1
          (pseudorep_trace_eq_of_frickeWord hdetEq hwEq)
      ext x
      · exact congrFun htrEq x
      · exact congrArg (fun d : G →* A.obj.left ↦ d x) hdetEq
    refine ⟨φ, ⟨hφaug, hφP⟩, fun ψ ⟨_, hψP⟩ ↦ ?_⟩
    have hψComp : ψ.comp (Ideal.Quotient.mkₐ 𝒪[L] I) = φS := hφSuniq _ fun i ↦ by
      have hwψ := congrArg (fun P : GaloisDeformation.Pseudorep G A.obj.left ↦ P.trace (w i)) hψP
      change ψ (Puniv.trace (w i)) = D.toPseudorep.trace (w i) at hwψ
      rw [hPunivW i] at hwψ
      change ψ (Ideal.Quotient.mk I (xS i)) = D.toPseudorep.trace (w i) -
        algebraMap 𝒪[L] A.obj.left (t₀ i)
      have hx : Ideal.Quotient.mk I (xS i) =
          Ideal.Quotient.mk I (sGen i) - algebraMap 𝒪[L] Rps (t₀ i) := by
        change Ideal.Quotient.mk I (xS i) =
          Ideal.Quotient.mk I (algebraMap 𝒪[L] S (t₀ i) + xS i) -
            Ideal.Quotient.mk I (algebraMap 𝒪[L] S (t₀ i))
        rw [map_add, add_sub_cancel_left]
      rw [hx, map_sub, hwψ, ψ.commutes]
    ext q
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (fun f : S →ₐ[𝒪[L]] A.obj.left ↦ f s) hψComp
  exact ⟨Rps, inferInstance, inferInstance, resMap, Puniv, inferInstance,
    ⟨inferInstance, hCompRps⟩, hPunivRes, rfl, hArtinLC, hUnivProp⟩

end UniversalConstruction

end PadicLanglands
