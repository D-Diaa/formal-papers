/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LocalHypersurfaceChain
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TauMonotonicity
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveDelta
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CharacteristicPolyhedron
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Sum

/-!
# Complete Local Ring Bridge for 3-Dimensional Blowup Chains

This module provides the local-algebra bridge from affine blowup charts on 3-dimensional regular
local rings `(S, 𝔪)` to their `𝔪`-adic completions `Ŝ := AdicCompletion (maximalIdeal S) S`:

1. Adic completion functoriality, Krull intersection, Cauchy power series, and height-2 regular
   primes (`adicCompletionMap`, `exists_cauchy_power_series`, `isPrime_and_height_span_pair`).
2. Directrix & parameter alignment (`finrank_directrix_initialForm_unit_mul`,
   `finrank_directrix_initialForm_adicCompletion`,
   `exists_linForm_pow_of_finrank_directrix_eq_one`,
   `initialForm_eq_X2_of_finrank_one_of_not_diagSolv`,
   `exists_aligned_params_of_finrank_eq_one`, `exists_aligned_params_of_finrank_eq_two`,
   `span_uz_eq_of_isHironakaPrepared_mem_pow`).
3. Lifting point-blowup and curve-blowup affine charts to arbitrary formal parameters on `Ŝ`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial TauCeti.Localization

namespace AlgebraicGeometry

section AdicBridge

variable {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']

theorem completeChain_localHom_le_comap [IsLocalRing S] [IsLocalRing S']
    (φ : S →+* S') [IsLocalHom φ] :
    maximalIdeal S ≤ (maximalIdeal S').comap φ.toIntAlgHom :=
  fun x hx ↦ (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
    (IsLocalRing.mem_maximalIdeal _).mp hx (isUnit_of_map_unit φ x hu)

/-- Induced ring homomorphism between maximal-ideal adic completions for any local homomorphism
`φ : S →+* S'` of local rings. -/
noncomputable def completeChainAdicMap [IsLocalRing S] [IsLocalRing S']
    (φ : S →+* S') [IsLocalHom φ] :
    AdicCompletion (maximalIdeal S) S →+* AdicCompletion (maximalIdeal S') S' :=
  (AdicCompletion.mapₐ (I := maximalIdeal S) (I' := maximalIdeal S')
    φ.toIntAlgHom (completeChain_localHom_le_comap φ)).toRingHom

@[simp]
theorem completeChainAdicMap_of [IsLocalRing S] [IsLocalRing S']
    (φ : S →+* S') [IsLocalHom φ] (x : S) :
    completeChainAdicMap φ (algebraMap S (AdicCompletion (maximalIdeal S) S) x) =
      algebraMap S' (AdicCompletion (maximalIdeal S') S') (φ x) :=
  AdicCompletion.mapₐ_of (I := maximalIdeal S) (I' := maximalIdeal S')
    φ.toIntAlgHom (completeChain_localHom_le_comap φ) x

@[simp]
theorem completeChainAdicMap_comp [IsLocalRing S] [IsLocalRing S'] [IsLocalRing S'']
    (ψ : S' →+* S'') (φ : S →+* S') [IsLocalHom ψ] [IsLocalHom φ] :
    completeChainAdicMap (ψ.comp φ) =
      (completeChainAdicMap ψ).comp (completeChainAdicMap φ) := by
  ext1 x
  exact (AdicCompletion.mapₐ_mapₐ (I := maximalIdeal S) (I' := maximalIdeal S')
    (I'' := maximalIdeal S'') ψ.toIntAlgHom (completeChain_localHom_le_comap ψ)
    φ.toIntAlgHom (completeChain_localHom_le_comap φ) x).symm

/-- `completeChainAdicMap φ` is a local homomorphism whenever `φ` is a local homomorphism. -/
theorem completeChainAdicMap_isLocalHom [IsLocalRing S] [IsLocalRing S']
    [IsNoetherianRing S] [IsNoetherianRing S'] (φ : S →+* S') [IsLocalHom φ] :
    IsLocalHom (completeChainAdicMap φ) := by
  refine ⟨fun x hx ↦ ?_⟩
  rw [← notMem_maximalIdeal] at hx ⊢
  intro hxm
  apply hx
  have hm : maximalIdeal (AdicCompletion (maximalIdeal S) S) =
      Ideal.map (algebraMap S (AdicCompletion (maximalIdeal S) S)) (maximalIdeal S) :=
    AdicCompletion.maximalIdeal_eq_map (R := S)
  have hm' : maximalIdeal (AdicCompletion (maximalIdeal S') S') =
      Ideal.map (algebraMap S' (AdicCompletion (maximalIdeal S') S')) (maximalIdeal S') :=
    AdicCompletion.maximalIdeal_eq_map (R := S')
  have hle : Ideal.map (completeChainAdicMap φ)
        (maximalIdeal (AdicCompletion (maximalIdeal S) S)) ≤
      maximalIdeal (AdicCompletion (maximalIdeal S') S') := by
    rw [hm, Ideal.map_map, hm']
    have hcomp : (completeChainAdicMap φ).comp (algebraMap S _) = (algebraMap S' _).comp φ := by
      ext1 y; exact completeChainAdicMap_of φ y
    rw [hcomp, ← Ideal.map_map]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr (completeChain_localHom_le_comap φ))
  exact hle (Ideal.mem_map_of_mem _ hxm)

/-- Krull intersection for `IsAdicComplete (maximalIdeal S) S`: elements agreeing modulo every
power of `maximalIdeal S` are equal. -/
theorem eq_of_sub_mem_maximalIdeal_pow_all [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    {x y : S} (h : ∀ k : ℕ, x - y ∈ maximalIdeal S ^ k) : x = y := by
  refine sub_eq_zero.mp (IsHausdorff.haus (I := maximalIdeal S) (M := S) inferInstance (x - y)
    fun k ↦ ?_)
  rw [SModEq.zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
  exact h k

private lemma adic_limit_aux [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (seq : ℕ → S) (hdiff : ∀ {i j : ℕ}, i ≤ j → seq j - seq i ∈ maximalIdeal S ^ i) :
    ∃ L : S, ∀ k : ℕ, L - seq k ∈ maximalIdeal S ^ k := by
  have hcauchy : ∀ {i j : ℕ}, i ≤ j →
      seq i ≡ seq j [SMOD (maximalIdeal S ^ i • (⊤ : Submodule S S))] := fun hij ↦ by
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
    simpa [neg_sub] using neg_mem (hdiff hij)
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (I := maximalIdeal S) (M := S) inferInstance (f := seq) hcauchy
  refine ⟨L, fun k ↦ ?_⟩
  have hk := hL k
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id] at hk
  simpa [neg_sub] using neg_mem hk

/-- Convergent formal power series `L = ∑_{j ≥ 0} c j * u^(j + 1)` in a complete local ring,
with exact remainder factorization modulo `u^(N + 1)` for every `N`. -/
theorem exists_cauchy_power_series [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    {u : S} (hu : u ∈ maximalIdeal S) (c : ℕ → S) :
    ∃ L : S, ∀ N : ℕ, ∃ t : S,
      L = (∑ j ∈ Finset.range N, c j * u ^ (j + 1)) + u ^ (N + 1) * t := by
  have htail (N : ℕ) : ∃ T : S,
      ∀ M : ℕ, T - ∑ j ∈ Finset.range M, c (N + j) * u ^ j ∈ maximalIdeal S ^ M := by
    refine adic_limit_aux (fun M ↦ ∑ j ∈ Finset.range M, c (N + j) * u ^ j) fun {i j} hij ↦ ?_
    have hsplit : ∑ k ∈ Finset.range j, c (N + k) * u ^ k -
        ∑ k ∈ Finset.range i, c (N + k) * u ^ k =
        ∑ k ∈ Finset.Ico i j, c (N + k) * u ^ k := by
      rw [← Finset.sum_range_add_sum_Ico _ hij, add_sub_cancel_left]
    rw [hsplit]
    refine Ideal.sum_mem _ fun k hk ↦ ?_
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1
      (Ideal.pow_mem_pow hu k))
  choose tail htail_spec using htail
  refine ⟨u * tail 0, fun N ↦ ⟨tail N, ?_⟩⟩
  refine eq_of_sub_mem_maximalIdeal_pow_all fun k ↦ ?_
  have h1 := htail_spec 0 (N + k)
  have h2 := htail_spec N k
  have hsum_split : ∑ j ∈ Finset.range (N + k), c (0 + j) * u ^ j =
      (∑ j ∈ Finset.range N, c j * u ^ j) +
        u ^ N * ∑ j ∈ Finset.range k, c (N + j) * u ^ j := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by simp
    · refine Finset.sum_congr rfl fun j _ ↦ by simp only [zero_add, pow_add]; ring
  have hid : u * tail 0 - ((∑ j ∈ Finset.range N, c j * u ^ (j + 1)) + u ^ (N + 1) * tail N) =
      u * (tail 0 - ∑ j ∈ Finset.range (N + k), c (0 + j) * u ^ j) -
        u ^ (N + 1) * (tail N - ∑ j ∈ Finset.range k, c (N + j) * u ^ j) := by
    rw [hsum_split, mul_sub, mul_add, Finset.mul_sum]
    have hmul : ∑ j ∈ Finset.range N, u * (c j * u ^ j) =
        ∑ j ∈ Finset.range N, c j * u ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hmul, pow_succ]; ring
  rw [hid]
  exact sub_mem
    (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_add_left k N) h1))
    (Ideal.mul_mem_left _ _ h2)

/-- In a 3-dimensional regular local ring with regular system of parameters `(u, v, z)`,
`Ideal.span {v, z}` is a prime ideal of height `2`. -/
theorem isPrime_and_height_span_pair [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    (Ideal.span ({v, z} : Set S)).IsPrime ∧ (Ideal.span ({v, z} : Set S)).height = 2 := by
  classical
  have hsp' : Ideal.span ({v, z, u} : Set S) = maximalIdeal S := by
    rw [show ({v, z, u} : Set S) = {u, v, z} by ext x; simp; tauto, hspan]
  obtain ⟨hregD, _, _⟩ := quotient_pair_regular_dvr hdim hsp'
  have _ : IsRegularLocalRing (S ⧸ Ideal.span ({v, z} : Set S)) := hregD
  have hprime : (Ideal.span ({v, z} : Set S)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  refine ⟨hprime, le_antisymm ?_ ?_⟩
  · have hle := Ideal.height_span_le_card_of_span_ne_top (s := ({v, z} : Finset S))
      (by simpa [Finset.coe_pair] using hprime.ne_top)
    rw [Finset.coe_pair] at hle
    exact hle.trans (by exact_mod_cast Finset.card_le_two)
  · have hv_prime : Prime v := prime_param_of_span_eq_maximalIdeal hdim
      (by rw [show ({u, z, v} : Set S) = {u, v, z} by ext x; simp; tauto, hspan])
    have hpv : (Ideal.span ({v} : Set S)).IsPrime :=
      (Ideal.span_singleton_prime hv_prime.ne_zero).mpr hv_prime
    have hbot_lt : (⊥ : Ideal S) < Ideal.span {v} :=
      lt_of_le_of_ne bot_le fun h ↦ hv_prime.ne_zero
        (Ideal.mem_bot.mp (h ▸ Ideal.subset_span rfl))
    have hv_lt : Ideal.span ({v} : Set S) < Ideal.span ({v, z} : Set S) := by
      refine lt_of_le_of_ne (Ideal.span_mono (by simp)) fun heq ↦ ?_
      have hcard : (maximalIdeal S).spanFinrank ≤ 2 := by
        have h1 : maximalIdeal S = Ideal.span ({u, v} : Set S) := by
          rw [← hspan]
          refine le_antisymm (Ideal.span_le.mpr ?_)
            (Ideal.span_mono (by intro y hy; simp only [Set.mem_insert_iff,
              Set.mem_singleton_iff] at hy ⊢; tauto))
          intro y hy; rcases hy with rfl | rfl | hy
          · exact Ideal.subset_span (by simp)
          · exact Ideal.subset_span (by simp)
          · rw [Set.mem_singleton_iff] at hy; rw [hy]
            exact Ideal.span_mono (by intro t ht; simp_all)
              (heq ▸ Ideal.subset_span (by simp) : z ∈ Ideal.span ({v} : Set S))
        rw [h1]
        have h2 := Submodule.spanFinrank_span_le_ncard_of_finite (R := S)
          (Finset.finite_toSet ({u, v} : Finset S))
        rw [Set.ncard_coe_finset, Finset.coe_pair] at h2
        exact h2.trans (Finset.card_le_two (a := u) (b := v))
      have h3 := spanFinrank_maximalIdeal_eq_three hdim; omega
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hv_lt
    rw [Ideal.height_bot, zero_add] at h1
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ (Ideal.span ({v} : Set S)).height + 1 := by gcongr
      _ ≤ (Ideal.span ({v, z} : Set S)).height := h2

end AdicBridge
section DirectrixAndPrepared
variable {S : Type u} [CommRing S]
private lemma linForm_eq {R : Type*} [CommSemiring R] (L : Fin 3 → R) :
    lipLinF L = ∑ i : Fin 3, C (L i) * X i := rfl

private lemma exists_lift_homog [IsLocalRing S] {m : ℕ}
    (F : MvPolynomial (Fin 3) (ResidueField S)) (hF : F.IsHomogeneous m) :
    ∃ P : MvPolynomial (Fin 3) S, P.IsHomogeneous m ∧ MvPolynomial.map (residue S) P = F := by
  classical
  refine ⟨∑ s ∈ F.support, monomial s (residueSection S (F.coeff s)),
    IsHomogeneous.sum _ _ _ fun s hs ↦ isHomogeneous_monomial (R := S)
      (residueSection S (F.coeff s))
      (by rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hs)), ?_⟩
  rw [map_sum]; conv_rhs => rw [F.as_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [map_monomial, residue_residueSection]

/-- Initial form of `e * f` for a unit `e : Sˣ` equals `C (residue S e) * initialForm f`. -/
theorem initialForm_unit_mul [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ} {f : S}
    (hf : f ∈ maximalIdeal S ^ m) (e : Sˣ) :
    initialForm hdim hspan m (Ideal.mul_mem_left _ (e : S) hf) =
      C (residue S (e : S)) * initialForm hdim hspan m hf := by
  obtain ⟨P, hP_hom, hP_lift⟩ :=
    exists_lift_homog (initialForm hdim hspan m hf) (initialForm_isHomogeneous hdim hspan m hf)
  have hsub : f - eval (paramTuple u v z) P ∈ maximalIdeal S ^ (m + 1) :=
    sub_eval_lift_mem_pow_succ hdim hspan hf hP_hom hP_lift
  have hCP_hom : (C (e : S) * P).IsHomogeneous m := by
    simpa using (isHomogeneous_C (Fin 3) (e : S)).mul hP_hom
  have hsub' : (e : S) * f - eval (paramTuple u v z) (C (e : S) * P) ∈
      maximalIdeal S ^ (m + 1) := by
    rw [map_mul, eval_C, ← mul_sub]; exact Ideal.mul_mem_left _ _ hsub
  rw [initialForm_eq_of_sub_eval_mem hdim hspan (Ideal.mul_mem_left _ (e : S) hf) hCP_hom hsub',
    map_mul, map_C, hP_lift]

/-- Multiplying `f ∈ 𝔪^m` by a unit preserves `Module.finrank (ResidueField S) (directrix _)`. -/
theorem finrank_directrix_initialForm_unit_mul [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ} {f : S}
    (hf : f ∈ maximalIdeal S ^ m) (e : Sˣ) :
    Module.finrank (ResidueField S)
        (directrix (initialForm hdim hspan m (Ideal.mul_mem_left _ (e : S) hf))) =
      Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) := by
  rw [initialForm_unit_mul hdim hspan hf e]
  have hne : residue S (e : S) ≠ 0 := fun h0 ↦
    (mem_maximalIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) e.isUnit
  exact finrank_directrix_C_mul hne (initialForm hdim hspan m hf)

/-- Completion preserves `Module.finrank (ResidueField _) (directrix (initialForm _))`. -/
theorem finrank_directrix_initialForm_adicCompletion [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m) :
    let Ŝ := AdicCompletion (maximalIdeal S) S
    let ι : S →+* Ŝ := algebraMap S Ŝ
    have hdim_c : ringKrullDim Ŝ = 3 := (TauCeti.AdicCompletion.ringKrullDim_eq (R := S)).trans hdim
    have hspan_c : Ideal.span {ι u, ι v, ι z} = maximalIdeal Ŝ := by
      have hm : maximalIdeal Ŝ = Ideal.map ι (maximalIdeal S) :=
        AdicCompletion.maximalIdeal_eq_map (R := S)
      rw [hm, ← congrArg (Ideal.map ι) hspan, Ideal.map_span]
      congr 1; ext x; simp
    have hf_c : ι f ∈ maximalIdeal Ŝ ^ m := by
      have hm : maximalIdeal Ŝ = Ideal.map ι (maximalIdeal S) :=
        AdicCompletion.maximalIdeal_eq_map (R := S)
      rw [hm, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem ι hf
    Module.finrank (ResidueField Ŝ) (directrix (initialForm hdim_c hspan_c m hf_c)) =
      Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) := by
  intro Ŝ ι hdim_c hspan_c hf_c
  let e : ResidueField S ≃+* ResidueField Ŝ :=
    RingEquiv.ofBijective (ResidueField.map ι)
      (AdicCompletion.residueField_map_bijective S)
  obtain ⟨P, hP_hom, hP_lift⟩ :=
    exists_lift_homog (initialForm hdim hspan m hf) (initialForm_isHomogeneous hdim hspan m hf)
  have hsub : f - eval (paramTuple u v z) P ∈ maximalIdeal S ^ (m + 1) :=
    sub_eval_lift_mem_pow_succ hdim hspan hf hP_hom hP_lift
  have hP_c_hom : (MvPolynomial.map ι P).IsHomogeneous m := hP_hom.map ι
  have hsub_c : ι f - eval (paramTuple (ι u) (ι v) (ι z)) (MvPolynomial.map ι P) ∈
      maximalIdeal Ŝ ^ (m + 1) := by
    have hev : ∀ Q : MvPolynomial (Fin 3) S,
        eval (paramTuple (ι u) (ι v) (ι z)) (MvPolynomial.map ι Q) =
          ι (eval (paramTuple u v z) Q) := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, map_X, map_mul, eval_X, map_mul, eval_X, map_mul, hp]
        congr 1; fin_cases k <;> rfl
    have hm : maximalIdeal Ŝ = Ideal.map ι (maximalIdeal S) :=
      AdicCompletion.maximalIdeal_eq_map (R := S)
    rw [hev P, ← map_sub, hm, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem ι hsub
  have hinit_c : initialForm hdim_c hspan_c m hf_c =
      MvPolynomial.map e.toRingHom (initialForm hdim hspan m hf) := by
    rw [initialForm_eq_of_sub_eval_mem hdim_c hspan_c hf_c hP_c_hom hsub_c, ← hP_lift,
      MvPolynomial.map_map, MvPolynomial.map_map]
    congr 1
  rw [hinit_c]
  exact finrank_directrix_map_ringEquiv e (initialForm hdim hspan m hf)

/-- Any nonzero homogeneous polynomial `F` of degree `m` in 3 variables with
`Module.finrank k (directrix F) = 1` is a nonzero scalar multiple of the `m`-th power of a
nonzero linear form. -/
theorem exists_linForm_pow_of_finrank_directrix_eq_one {k : Type*} [Field k]
    {F : MvPolynomial (Fin 3) k} {m : ℕ} (hF : F.IsHomogeneous m) (hF0 : F ≠ 0)
    (h1 : Module.finrank k (directrix F) = 1) :
    ∃ (c : k) (L : Fin 3 → k), c ≠ 0 ∧ L ≠ 0 ∧ F = C c * (lipLinF L) ^ m := by
  let b := Module.finBasisOfFinrankEq k (directrix F) h1
  let v : directrix F := b 0
  have hL0 : v.1 ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  have hmem_adj : F ∈ Algebra.adjoin k ({lipLinF v.1} : Set (MvPolynomial (Fin 3) k)) := by
    have hadj := (mem_adjoin_linForm_iff (W := directrix F) F).mpr (le_refl _)
    refine Algebra.adjoin_le ?_ hadj
    rintro _ ⟨w, hw, rfl⟩
    have hrep := b.sum_repr ⟨w, hw⟩; rw [Fin.sum_univ_one] at hrep
    let a := b.repr ⟨w, hw⟩ 0
    have hw_eq : w = a • v.1 := congrArg Subtype.val hrep.symm
    have hlin : lipLinF (a • v.1) = C a * lipLinF v.1 := by
      rw [linForm_eq, linForm_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    rw [hw_eq, hlin, ← algebraMap_eq]
    exact Subalgebra.mul_mem _
      ((Algebra.adjoin k ({lipLinF v.1} : Set (MvPolynomial (Fin 3) k))).algebraMap_mem a)
      (Algebra.subset_adjoin (Set.mem_singleton _))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_adj
  obtain ⟨p, hp⟩ := hmem_adj
  change Polynomial.aeval (lipLinF v.1) p = F at hp
  have hterm_hom (i : ℕ) : (C (p.coeff i) * lipLinF v.1 ^ i).IsHomogeneous i := by
    simpa using (isHomogeneous_C (Fin 3) (p.coeff i)).mul ((linForm_isHomogeneous v.1).pow i)
  refine ⟨p.coeff m, v.1, ?_, hL0, ?_⟩
  · intro hc0; apply hF0; ext s; rw [AddMonoidAlgebra.coeff_zero]
    by_cases hdeg : s.degree = m
    · rw [← hp, p.as_sum_range, map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
        mul_one]
      by_cases him : i = m
      · subst him; simp [hc0]
      · exact (hterm_hom i).coeff_eq_zero (by rw [hdeg]; exact Ne.symm him)
    · exact hF.coeff_eq_zero hdeg
  · ext s
    by_cases hdeg : s.degree = m
    · conv_lhs => rw [← hp, p.as_sum_range, map_sum, coeff_sum]
      by_cases hm_mem : m ∈ Finset.range (p.natDegree + 1)
      · rw [Finset.sum_eq_single m]
        · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            MvPolynomial.smul_eq_C_mul, mul_one]
        · intro i _ him
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            MvPolynomial.smul_eq_C_mul, mul_one]
          exact (hterm_hom i).coeff_eq_zero (by rw [hdeg]; exact Ne.symm him)
        · intro hnot; exact absurd hm_mem hnot
      · have hcm : p.coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hm_mem; omega)
        rw [hcm, map_zero, zero_mul, AddMonoidAlgebra.coeff_zero]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i ≠ m := fun h ↦ hm_mem (h ▸ hi)
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one]
        exact (hterm_hom i).coeff_eq_zero (by rw [hdeg]; exact Ne.symm him)
    · rw [hF.coeff_eq_zero hdeg, (hterm_hom m).coeff_eq_zero hdeg]

/-- At weight `(1, 1)`, `weightedInitialForm` agrees with `initialForm`. -/
theorem weightedInitialForm_one_one_eq_initialForm [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m) :
    weightedInitialForm hdim hspan zero_lt_one zero_lt_one m (f := f)
        (by rwa [weightedIdeal_one_one_eq_pow, hspan]) =
      initialForm hdim hspan m hf := by
  obtain ⟨P, hP_hom, hP_lift⟩ :=
    exists_lift_homog (initialForm hdim hspan m hf) (initialForm_isHomogeneous hdim hspan m hf)
  have hsub : f - eval (paramTuple u v z) P ∈ weightedIdealGT u v z 1 1 (m : ℚ) := by
    refine weightedIdeal_le_weightedIdealGT_of_lt u v z 1 1
      (by norm_cast; omega : (m : ℚ) < (m + 1 : ℕ)) ?_
    rw [weightedIdeal_one_one_eq_pow, hspan]
    exact sub_eval_lift_mem_pow_succ hdim hspan hf hP_hom hP_lift
  have hP_wt : ∀ s ∈ P.support, monomialWeight 1 1 s = (m : ℚ) := fun s hs ↦ by
    have hdeg : s.degree = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hP_hom (mem_support_iff.mp hs)
    rw [monomialWeight_def]
    have hsum : s 0 + s 1 + s 2 = m := by
      rw [← hdeg, Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_three]
    have hq : (s 0 : ℚ) * 1 + (s 1 : ℚ) * 1 + (s 2 : ℚ) = ((s 0 + s 1 + s 2 : ℕ) : ℚ) := by
      push_cast; ring
    exact hq.trans (congrArg Nat.cast hsum)
  rw [weightedInitialForm_eq_of_sub_mem hdim hspan zero_lt_one zero_lt_one m
    (by rwa [weightedIdeal_one_one_eq_pow, hspan]) hP_wt hsub, hP_lift]

/-- If `dim Dir(in_m(f)) = 1`, `taylorCoeff (0, 0, m) ≠ 0`, and `¬ IsDiagonalSolvable`, then
`initialForm hdim hspan m hf = C c * X 2 ^ m` with `c ≠ 0`. -/
theorem initialForm_eq_X2_of_finrank_one_of_not_diagSolv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) {f : S} (hf : f ∈ maximalIdeal S ^ m)
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0)
    (h1 : Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) = 1)
    (hnd : ¬ IsDiagonalSolvable hdim hspan f m) :
    ∃ c : ResidueField S, c ≠ 0 ∧ initialForm hdim hspan m hf = C c * X 2 ^ m := by
  have hF_hom := initialForm_isHomogeneous hdim hspan m hf
  have hwin_eq := weightedInitialForm_one_one_eq_initialForm hdim hspan hf
  have hcoeff_eq : ∀ s : Fin 3 →₀ ℕ, s 0 + s 1 + s 2 = m →
      (initialForm hdim hspan m hf).coeff s = taylorCoeff hdim hspan f s := fun s hs ↦ by
    have hc := coeff_weightedInitialForm hdim hspan zero_lt_one zero_lt_one m
      (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s
    rw [hwin_eq] at hc
    have hwt : monomialWeight 1 1 s = (m : ℚ) := by
      rw [monomialWeight_def]
      have hq : (s 0 : ℚ) * 1 + (s 1 : ℚ) * 1 + (s 2 : ℚ) = ((s 0 + s 1 + s 2 : ℕ) : ℚ) := by
        push_cast; ring
      exact hq.trans (congrArg Nat.cast hs)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hwt h] at hc
    exact hc
  have hF0 : initialForm hdim hspan m hf ≠ 0 := fun h0 ↦ hreg <| by
    have := hcoeff_eq (Finsupp.single 2 m) (by simp)
    rw [h0, AddMonoidAlgebra.coeff_zero] at this; exact this.symm
  obtain ⟨c, L, hc0, _, hFL⟩ := exists_linForm_pow_of_finrank_directrix_eq_one hF_hom hF0 h1
  have heval_single (i : Fin 3) :
      (C c * (lipLinF L) ^ m).coeff (Finsupp.single i m) = c * L i ^ m := by
    rw [coeff_C_mul]; congr 1
    let ev : MvPolynomial (Fin 3) (ResidueField S) →ₐ[ResidueField S] Polynomial (ResidueField S) :=
      aeval (fun j : Fin 3 ↦ if j = i then Polynomial.X else 0)
    have hev_lin : ev (lipLinF L) = Polynomial.C (L i) * Polynomial.X := by
      rw [linForm_eq, map_sum, Finset.sum_eq_single i]
      · simp [ev]
      · intro j _ hji; simp [ev, hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hev_pow : ev ((lipLinF L) ^ m) = Polynomial.C (L i ^ m) * Polynomial.X ^ m := by
      rw [map_pow, hev_lin, mul_pow, Polynomial.C_pow]
    have hev_coeff :
        (ev ((lipLinF L) ^ m)).coeff m = ((lipLinF L) ^ m).coeff (Finsupp.single i m) := by
      conv_lhs => rw [((lipLinF L) ^ m).as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm (s : Fin 3 →₀ ℕ) :
          (ev (monomial s (((lipLinF L) ^ m).coeff s))).coeff m =
            if s = Finsupp.single i m then ((lipLinF L) ^ m).coeff s else 0 := by
        rw [monomial_eq, map_mul, aeval_C,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
        by_cases hother : ∀ j : Fin 3, j ≠ i → s j = 0
        · have hs_eq : s = Finsupp.single i (s i) := by
            ext j; by_cases hji : j = i
            · subst hji; simp
            · simp [hother j hji, hji]
          have hprod : ∏ j : Fin 3, ev (X j ^ s j) = Polynomial.X ^ s i := by
            rw [Finset.prod_eq_single i]
            · simp [ev]
            · intro j _ hji; simp [hother j hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hprod]
          change (Polynomial.C ((lipLinF L ^ m).coeff s) * Polynomial.X ^ s i).coeff m = _
          rw [Polynomial.coeff_C_mul_X_pow]
          by_cases hsi : s i = m
          · have h1 : s = Finsupp.single i m := hs_eq.trans (by rw [hsi])
            simp [h1]
          · have h1 : s ≠ Finsupp.single i m := fun h ↦ hsi (by rw [h]; simp)
            simp [Ne.symm hsi, h1]
        · push Not at hother
          obtain ⟨j, hji, hsj⟩ := hother
          have hprod0 : ∏ r : Fin 3, ev (X r ^ s r) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ev, hji, zero_pow hsj])
          have hne_s : s ≠ Finsupp.single i m := fun h ↦
            hsj (by rw [h, Finsupp.single_eq_of_ne hji])
          rw [hprod0, mul_zero, Polynomial.coeff_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne_s]
      rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
      by_cases hmem : Finsupp.single i m ∈ ((lipLinF L) ^ m).support
      · rw [Finset.sum_eq_single (Finsupp.single i m)]
        · simp
        · intro s _ hs; simp [hs]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero fun s hs ↦ by
          simp [show s ≠ Finsupp.single i m from fun heq ↦ hmem (heq ▸ hs)]]
        exact (notMem_support_iff.mp hmem).symm
    rw [← hev_coeff, hev_pow, Polynomial.coeff_C_mul_X_pow]; simp
  have hL2_ne : L 2 ≠ 0 := by
    intro h0; apply hreg
    rw [← hcoeff_eq (Finsupp.single 2 m) (by simp), hFL, heval_single 2, h0,
      zero_pow (by omega : m ≠ 0), mul_zero]
  have hL01 : L 0 = 0 ∧ L 1 = 0 := by
    by_contra hne
    have hδ1 : deltaInv hdim hspan f m = ((1 : ℕ) : WithTop ℚ) := by
      refine le_antisymm ?_ (by simpa using one_le_deltaInv hdim hspan hf)
      have hsingle_le (i : Fin 3) (hi2 : i ≠ 2) (hLi : L i ≠ 0) :
          deltaInv hdim hspan f m ≤ ((1 : ℕ) : WithTop ℚ) := by
        have hsum_i : (Finsupp.single i m) 0 + (Finsupp.single i m) 1 +
            (Finsupp.single i m) 2 = m := by fin_cases i <;> simp
        have htc : taylorCoeff hdim hspan f (Finsupp.single i m) ≠ 0 := by
          rw [← hcoeff_eq (Finsupp.single i m) hsum_i, hFL, heval_single i]
          exact mul_ne_zero hc0 (pow_ne_zero m hLi)
        have hmem : projPoint m (Finsupp.single i m) ∈ polyhedronPoints hdim hspan f m :=
          ⟨Finsupp.single i m, by rw [Finsupp.single_eq_of_ne hi2.symm]; omega, htc, rfl⟩
        have hle := deltaInv_le_projPoint_sum hdim hspan f m hmem
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsum : (projPoint m (Finsupp.single i m)).1 +
            (projPoint m (Finsupp.single i m)).2 = 1 := by
          rw [projPoint_fst_eq, projPoint_snd_eq]
          fin_cases i
          · simp [div_self hm0]
          · simp [div_self hm0]
          · exact absurd rfl hi2
        simpa [hsum] using hle
      by_cases h0 : L 0 ≠ 0
      · exact hsingle_le 0 (by decide) h0
      · push Not at h0; exact hsingle_le 1 (by decide) fun h1' ↦ hne ⟨h0, h1'⟩
    apply hnd
    let P2 : MvPolynomial (Fin 2) (ResidueField S) :=
      C (L 0 * (L 2)⁻¹) * X 0 + C (L 1 * (L 2)⁻¹) * X 1
    have hP2_hom : P2.IsHomogeneous 1 := by
      have h0 : (C (L 0 * (L 2)⁻¹) * X 0 : MvPolynomial (Fin 2) (ResidueField S)).IsHomogeneous 1 :=
        by simpa using (isHomogeneous_C (Fin 2) (L 0 * (L 2)⁻¹)).mul (isHomogeneous_X _ 0)
      have h1 : (C (L 1 * (L 2)⁻¹) * X 1 : MvPolynomial (Fin 2) (ResidueField S)).IsHomogeneous 1 :=
        by simpa using (isHomogeneous_C (Fin 2) (L 1 * (L 2)⁻¹)).mul (isHomogeneous_X _ 1)
      exact h0.add h1
    refine ⟨1, le_refl 1, hδ1, P2, c * L 2 ^ m, hP2_hom, ?_⟩
    have hinv1 : ((1 : ℕ) : ℚ)⁻¹ = 1 := by norm_num
    have hwin1 : weightedInitialForm hdim hspan
        (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < 1)))
        (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < 1))) m
        ((le_deltaInv_iff_mem_weightedIdeal hdim hspan f m
          (Nat.cast_pos.mpr (by omega : 0 < 1))).mp (le_of_eq hδ1.symm)) =
        initialForm hdim hspan m hf := by
      simpa [hinv1] using hwin_eq
    rw [hwin1, hFL]
    have hlin_fac : lipLinF L = C (L 2) * (X 2 + rename Fin.castSucc P2) := by
      rw [linForm_eq, Fin.sum_univ_three]
      dsimp only [P2]
      rw [map_add (rename Fin.castSucc), map_mul (rename Fin.castSucc),
        map_mul (rename Fin.castSucc), rename_C, rename_C, rename_X, rename_X,
        Fin.castSucc_zero, Fin.castSucc_one]
      have h0' : L 2 * (L 0 * (L 2)⁻¹) = L 0 := by field_simp [hL2_ne]
      have h1' : L 2 * (L 1 * (L 2)⁻¹) = L 1 := by field_simp [hL2_ne]
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, h0', h1']; ring
    rw [hlin_fac, mul_pow, ← mul_assoc, ← map_pow C, ← map_mul C]
  refine ⟨c * L 2 ^ m, mul_ne_zero hc0 (pow_ne_zero m hL2_ne), ?_⟩
  rw [hFL, linForm_eq, Fin.sum_univ_three, hL01.1, hL01.2]
  simp [mul_pow, mul_assoc, map_mul, map_pow]

/-- Lifting an invertible 3×3 matrix over `ResidueField S` to a new regular system of parameters
on `S`, transforming `initialForm` linearly. -/
private lemma exists_params_of_matrix [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (A : Matrix (Fin 3) (Fin 3) (ResidueField S)) (hA : IsUnit A.det) :
    ∃ (u' v' z' : S) (hspan' : Ideal.span {u', v', z'} = maximalIdeal S),
      ∀ {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m),
        initialForm hdim hspan' m hf =
          aeval (fun k : Fin 3 ↦ ∑ i : Fin 3, C (A⁻¹ k i) * X i)
            (initialForm hdim hspan m hf) := by
  let A_S : Matrix (Fin 3) (Fin 3) S := Matrix.of fun i j ↦ residueSection S (A i j)
  have hdet_res : residue S A_S.det = A.det := by
    rw [RingHom.map_det (residue S) A_S]
    congr 1; ext i j; exact residue_residueSection (A i j)
  have hdet_unit : IsUnit A_S.det := by
    rw [← notMem_maximalIdeal]
    intro hm
    exact hA.ne_zero (hdet_res ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  let B_S : Matrix (Fin 3) (Fin 3) S := A_S⁻¹
  have hBA : B_S * A_S = 1 := Matrix.nonsing_inv_mul A_S hdet_unit
  have hB_res : ∀ k i : Fin 3, residue S (B_S k i) = A⁻¹ k i := by
    let B_k : Matrix (Fin 3) (Fin 3) (ResidueField S) := B_S.map (residue S)
    have hmul_k : B_k * A = 1 := by
      have h1 := congrArg (Matrix.map · (residue S)) hBA
      rw [Matrix.map_mul, Matrix.map_one (residue S) (map_zero _) (map_one _)] at h1
      have hA_map : A_S.map (residue S) = A := by
        ext i j; exact residue_residueSection (A i j)
      rwa [hA_map] at h1
    have hBeq : B_k = A⁻¹ := by
      calc B_k = B_k * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
        _ = (B_k * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = A⁻¹ := by rw [hmul_k, Matrix.one_mul]
    intro k i; exact congrFun (congrFun hBeq k) i
  let y : Fin 3 → S := fun i ↦ ∑ j : Fin 3, A_S i j * paramTuple u v z j
  have hy_mem (i : Fin 3) : y i ∈ maximalIdeal S :=
    Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _
      (span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩)
  have hx_eq (k : Fin 3) : paramTuple u v z k = ∑ i : Fin 3, B_S k i * y i := by
    have h1 : ∑ i : Fin 3, B_S k i * y i =
        ∑ j : Fin 3, (∑ i : Fin 3, B_S k i * A_S i j) * paramTuple u v z j := by
      simp_rw [y, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, Finset.sum_eq_single k]
    · have hkk : (B_S * A_S) k k = 1 := by rw [hBA]; simp
      rw [Matrix.mul_apply] at hkk; rw [hkk, one_mul]
    · intro j _ hjk
      have hkj : (B_S * A_S) k j = 0 := by rw [hBA]; simp [Ne.symm hjk]
      rw [Matrix.mul_apply] at hkj; rw [hkj, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hspan' : Ideal.span {y 0, y 1, y 2} = maximalIdeal S := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ (rfl | rfl | rfl) <;> exact hy_mem _
    · rw [← span_range_paramTuple hspan, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [hx_eq k]
      refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      fin_cases i <;> simp
  refine ⟨y 0, y 1, y 2, hspan', fun {m f} hf ↦ ?_⟩
  obtain ⟨P, hP_hom, hP_lift⟩ :=
    exists_lift_homog (initialForm hdim hspan m hf) (initialForm_isHomogeneous hdim hspan m hf)
  let Q : MvPolynomial (Fin 3) S :=
    aeval (fun k : Fin 3 ↦ ∑ i : Fin 3, C (B_S k i) * X i) P
  have hQ_hom : Q.IsHomogeneous m := by
    dsimp only [Q]
    rw [P.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    have hdeg : s.degree = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hP_hom (mem_support_iff.mp hs)
    rw [monomial_eq, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
      mul_one, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    have hlin_hom (k : Fin 3) :
        (∑ i : Fin 3, C (B_S k i) * X i : MvPolynomial (Fin 3) S).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun i _ ↦ by
        simpa using (isHomogeneous_C (Fin 3) (B_S k i)).mul (isHomogeneous_X S i)
    have hprod_hom : (∏ k : Fin 3, (∑ i : Fin 3, C (B_S k i) * X i) ^ s k).IsHomogeneous
        (∑ k : Fin 3, s k) := by
      rw [Fin.prod_univ_three, show ∑ k : Fin 3, s k = s 0 + s 1 + s 2 from Fin.sum_univ_three s]
      have h0 := (hlin_hom 0).pow (s 0); have h1 := (hlin_hom 1).pow (s 1)
      have h2 := (hlin_hom 2).pow (s 2); rw [one_mul] at h0 h1 h2
      exact (h0.mul h1).mul h2
    have hsum_eq : ∑ k : Fin 3, s k = m := by
      rw [← hdeg, Finsupp.degree_apply]
      exact (Finset.sum_subset (Finset.subset_univ s.support)
        (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)).symm
    rw [hsum_eq] at hprod_hom
    simpa [map_pow, aeval_X] using (isHomogeneous_C (Fin 3) (P.coeff s)).mul hprod_hom
  have heval_Q : eval (paramTuple (y 0) (y 1) (y 2)) Q = eval (paramTuple u v z) P := by
    have hall : ∀ R : MvPolynomial (Fin 3) S,
        eval (paramTuple (y 0) (y 1) (y 2))
            (aeval (fun k : Fin 3 ↦ ∑ i : Fin 3, C (B_S k i) * X i) R) =
          eval (paramTuple u v z) R := fun R ↦ by
      induction R using MvPolynomial.induction_on with
      | C r => simp only [aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
          mul_one, eval_C]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, aeval_X, map_mul, map_mul, eval_X, hp]; congr 1
        rw [map_sum, hx_eq k]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, eval_C, eval_X]; fin_cases i <;> rfl
    exact hall P
  have hsub : f - eval (paramTuple (y 0) (y 1) (y 2)) Q ∈ maximalIdeal S ^ (m + 1) := by
    rw [heval_Q]; exact sub_eval_lift_mem_pow_succ hdim hspan hf hP_hom hP_lift
  rw [initialForm_eq_of_sub_eval_mem hdim hspan' hf hQ_hom hsub, ← hP_lift]
  have hmap_Q : ∀ R : MvPolynomial (Fin 3) S,
      MvPolynomial.map (residue S)
          (aeval (fun k : Fin 3 ↦ ∑ i : Fin 3, C (B_S k i) * X i) R) =
        aeval (fun k : Fin 3 ↦ ∑ i : Fin 3, C (A⁻¹ k i) * X i)
          (MvPolynomial.map (residue S) R) := fun R ↦ by
    induction R using MvPolynomial.induction_on with
    | C r => simp only [aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
        mul_one, map_C]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, aeval_X, map_mul, map_mul, map_X, map_mul, aeval_X, hp]; congr 1
      simp only [map_sum, map_mul, map_C, map_X, hB_res]
  exact hmap_Q P

private lemma aeval_inv_linForm {k : Type*} [Field k]
    (A : Matrix (Fin 3) (Fin 3) k) (hA : IsUnit A.det) (r : Fin 3) :
    aeval (fun j : Fin 3 ↦ ∑ i : Fin 3, C (A⁻¹ j i) * X i) (lipLinF (A r)) = X r := by
  rw [linForm_eq, map_sum]
  have hsum : ∑ j : Fin 3, aeval (fun j' : Fin 3 ↦ ∑ i : Fin 3, C (A⁻¹ j' i) * X i)
      (C (A r j) * X j) = ∑ i : Fin 3, C ((A * A⁻¹) r i) * X i := by
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
  rw [hsum, Matrix.mul_nonsing_inv A hA, Finset.sum_eq_single r]
  · simp
  · intro i _ hir; simp [Ne.symm hir]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Parameter alignment for `dim Dir = 1`: change regular system of parameters so
`initialForm hdim hspan' m hf = C c * X 2 ^ m` with `c ≠ 0`. -/
theorem exists_aligned_params_of_finrank_eq_one [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m)
    (hF0 : initialForm hdim hspan m hf ≠ 0)
    (h1 : Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) = 1) :
    ∃ (u' v' z' : S) (hspan' : Ideal.span {u', v', z'} = maximalIdeal S) (c : ResidueField S),
      c ≠ 0 ∧ initialForm hdim hspan' m hf = C c * X 2 ^ m := by
  let k := ResidueField S
  obtain ⟨c, L, hc0, hL0, hFL⟩ := exists_linForm_pow_of_finrank_directrix_eq_one
    (initialForm_isHomogeneous hdim hspan m hf) hF0 h1
  have hex_mat : ∃ A : Matrix (Fin 3) (Fin 3) k, IsUnit A.det ∧ A 2 = L := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hL0
    fin_cases i₀
    · refine ⟨Matrix.of ![Pi.single 1 1, Pi.single 2 1, L], ?_, rfl⟩
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa using hi₀
    · refine ⟨Matrix.of ![Pi.single 0 1, Pi.single 2 1, L], ?_, rfl⟩
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa using neg_ne_zero.mpr hi₀
    · refine ⟨Matrix.of ![Pi.single 0 1, Pi.single 1 1, L], ?_, rfl⟩
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa using hi₀
  obtain ⟨A, hA_unit, hA2⟩ := hex_mat
  obtain ⟨u', v', z', hspan', hinit'⟩ := exists_params_of_matrix hdim hspan A hA_unit
  refine ⟨u', v', z', hspan', c, hc0, ?_⟩
  rw [hinit' hf, hFL, map_mul, map_pow, aeval_C, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.smul_eq_C_mul, mul_one, ← hA2, aeval_inv_linForm A hA_unit 2]

/-- Parameter alignment for `dim Dir = 2`: change regular system of parameters so
`directrix (initialForm hdim hspan' m hf) = Submodule.span (ResidueField S) {e₁, e₂}`. -/
theorem exists_aligned_params_of_finrank_eq_two [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {f : S} (hf : f ∈ maximalIdeal S ^ m)
    (h2 : Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) = 2) :
    ∃ (u' v' z' : S) (hspan' : Ideal.span {u', v', z'} = maximalIdeal S),
      directrix (initialForm hdim hspan' m hf) =
        Submodule.span (ResidueField S) ({Pi.single 1 1, Pi.single 2 1} :
          Set (Fin 3 → ResidueField S)) := by
  let k := ResidueField S
  let W := directrix (initialForm hdim hspan m hf)
  let bW := Module.finBasisOfFinrankEq k W h2
  let v₁ : Fin 3 → k := (bW 0).1
  let v₂ : Fin 3 → k := (bW 1).1
  have hv_li : LinearIndependent k ![v₁, v₂] := by
    have hli := bW.linearIndependent.map' W.subtype W.ker_subtype
    convert hli using 1; ext i; fin_cases i <;> rfl
  have hex_mat : ∃ A : Matrix (Fin 3) (Fin 3) k, IsUnit A.det ∧ A 1 = v₁ ∧ A 2 = v₂ := by
    let m₀ := v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1
    let m₁ := v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0
    let m₂ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
    have hne : m₀ ≠ 0 ∨ m₁ ≠ 0 ∨ m₂ ≠ 0 := by
      by_contra h; push Not at h
      obtain ⟨hm₀, hm₁, hm₂⟩ := h
      have hv1_ne : v₁ ≠ 0 := fun h0 ↦ (bW.ne_zero 0) (Subtype.ext h0)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv1_ne
      have hdep : v₂ j • v₁ + (-v₁ j) • v₂ = 0 := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        dsimp only [m₀, m₁, m₂] at hm₀ hm₁ hm₂
        have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hj3 with rfl | rfl | rfl <;> rcases hi3 with rfl | rfl | rfl
        case inl.inl | inr.inl.inr.inl | inr.inr.inr.inr => ring
        case inl.inr.inl => linear_combination -hm₂
        case inl.inr.inr => linear_combination -hm₁
        case inr.inl.inl => linear_combination hm₂
        case inr.inl.inr.inr => linear_combination -hm₀
        case inr.inr.inl => linear_combination hm₁
        case inr.inr.inr.inl => linear_combination hm₀
      have h0 := Fintype.linearIndependent_iff.mp hv_li ![v₂ j, -v₁ j] (by
        rw [Fin.sum_univ_two]; exact hdep) 1
      exact hj (neg_eq_zero.mp h0)
    rcases hne with hm₀ | hm₁ | hm₂
    · refine ⟨Matrix.of ![Pi.single 0 1, v₁, v₂], ?_, rfl, rfl⟩
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa [m₀] using hm₀
    · refine ⟨Matrix.of ![Pi.single 1 1, v₁, v₂], ?_, rfl, rfl⟩
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
      intro h0; apply hm₁; dsimp only [m₁]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)] at h0
      linear_combination -h0
    · refine ⟨Matrix.of ![Pi.single 2 1, v₁, v₂], ?_, rfl, rfl⟩
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa [m₂] using hm₂
  obtain ⟨A, hA_unit, hA1, hA2⟩ := hex_mat
  obtain ⟨u', v', z', hspan', hinit'⟩ := exists_params_of_matrix hdim hspan A hA_unit
  refine ⟨u', v', z', hspan', ?_⟩
  let W' := Submodule.span k ({Pi.single 1 1, Pi.single 2 1} : Set (Fin 3 → k))
  have hle : directrix (initialForm hdim hspan' m hf) ≤ W' := by
    rw [← mem_adjoin_linForm_iff, hinit' hf]
    have hmemW := (mem_adjoin_linForm_iff (W := W) (initialForm hdim hspan m hf)).mpr (le_refl _)
    have him : aeval (fun r : Fin 3 ↦ ∑ i : Fin 3, C (A⁻¹ r i) * X i)
        (initialForm hdim hspan m hf) ∈
        Subalgebra.map (aeval (fun r : Fin 3 ↦ ∑ i : Fin 3, C (A⁻¹ r i) * X i))
          (Algebra.adjoin k (lipLinF '' (W : Set (Fin 3 → k)))) := ⟨_, hmemW, rfl⟩
    rw [AlgHom.map_adjoin] at him
    refine Algebra.adjoin_mono ?_ him
    rintro _ ⟨_, ⟨L, hLW, rfl⟩, rfl⟩
    have hL_span : L = (bW.repr ⟨L, hLW⟩ 0) • v₁ + (bW.repr ⟨L, hLW⟩ 1) • v₂ := by
      have hrep := bW.sum_repr ⟨L, hLW⟩; rw [Fin.sum_univ_two] at hrep
      exact congrArg Subtype.val hrep.symm
    let α := bW.repr ⟨L, hLW⟩ 0; let β := bW.repr ⟨L, hLW⟩ 1
    have hlinL : lipLinF L = C α * lipLinF (A 1) + C β * lipLinF (A 2) := by
      rw [hL_span, ← hA1, ← hA2, linForm_eq, linForm_eq, linForm_eq,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]; ring
    rw [hlinL, map_add, map_mul, map_mul, aeval_C, aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, mul_one, mul_one,
      aeval_inv_linForm A hA_unit 1, aeval_inv_linForm A hA_unit 2]
    refine ⟨α • Pi.single 1 1 + β • Pi.single 2 1,
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_⟩
    rw [linForm_eq, Fin.sum_univ_three]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hfin_W' : Module.finrank k W' = 2 := by
    have hli : LinearIndependent k (fun i : Fin 2 ↦
        if i = 0 then (Pi.single 1 (1 : k) : Fin 3 → k) else Pi.single 2 1) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      rw [Fin.sum_univ_two] at hg
      fin_cases i
      · simpa using congrFun hg 1
      · simpa using congrFun hg 2
    have hsp : W' = Submodule.span k (Set.range (fun i : Fin 2 ↦
        if i = 0 then (Pi.single 1 (1 : k) : Fin 3 → k) else Pi.single 2 1)) := by
      dsimp only [W']; congr 1; ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
      · rintro (h | h)
        · exact Or.inl (by simpa using h.symm)
        · exact Or.inr (by simpa using h.symm)
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hfin_dir : Module.finrank k (directrix (initialForm hdim hspan' m hf)) = 2 :=
    (finrank_directrix_initialForm_eq_of_span_eq hdim hspan' hspan hf).trans h2
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_dir.trans hfin_W'.symm)

private lemma notMem_span_uv_sup_sq_pow_of_initialForm_X2 [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) {f : S} (hf : f ∈ maximalIdeal S ^ m)
    {c : ResidueField S} (hc : c ≠ 0)
    (hinit : initialForm hdim hspan m hf = C c * X 2 ^ m) :
    f ∉ (Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S ^ 2) ^ m := by
  intro hfm'
  have hpow_le : ∀ k : ℕ, 1 ≤ k → (Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S ^ 2) ^ k ≤
      Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S ^ (k + 1) := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [pow_succ]; refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (ih (Nat.succ_pos k) hx)
        obtain ⟨d, hd, e, he, rfl⟩ := Submodule.mem_sup.mp hy
        rw [show (a + b) * (d + e) = (a * (d + e) + b * d) + b * e by ring]
        refine add_mem (Ideal.mem_sup_left (add_mem (Ideal.mul_mem_right _ _ ha)
          (Ideal.mul_mem_left _ _ hd))) (Ideal.mem_sup_right ?_)
        have hbe : b * e ∈ maximalIdeal S ^ (k + 2 + 2) := by
          rw [pow_add]; exact Ideal.mul_mem_mul hb he
        exact Ideal.pow_le_pow_right (by omega) hbe
  obtain ⟨g, hg_uv, r, hr_pow, hfg⟩ := Submodule.mem_sup.mp (hpow_le m hm hfm')
  have hP_hom : (C (residueSection S c) * X 2 ^ m : MvPolynomial (Fin 3) S).IsHomogeneous m := by
    simpa using (isHomogeneous_C (Fin 3) (residueSection S c)).mul ((isHomogeneous_X S 2).pow m)
  have hP_lift : MvPolynomial.map (residue S)
      (C (residueSection S c) * X 2 ^ m : MvPolynomial (Fin 3) S) =
      initialForm hdim hspan m hf := by
    rw [hinit, map_mul, map_C, residue_residueSection, map_pow, map_X]
  have hsub : residueSection S c * z ^ m - f ∈ maximalIdeal S ^ (m + 1) := by
    have h1 := sub_eval_lift_mem_pow_succ hdim hspan hf hP_hom hP_lift
    have hev : eval (paramTuple u v z)
        (C (residueSection S c) * X 2 ^ m : MvPolynomial (Fin 3) S) =
        residueSection S c * z ^ m := by simp [paramTuple_two]
    rw [hev] at h1
    simpa [neg_sub] using neg_mem h1
  have hcz : residueSection S c * z ^ m ∈
      Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S ^ (m + 1) := by
    rw [show residueSection S c * z ^ m = (residueSection S c * z ^ m - f) + (g + r) by
      rw [← hfg]; ring]
    exact add_mem (Ideal.mem_sup_right hsub) (add_mem (Ideal.mem_sup_left hg_uv)
      (Ideal.mem_sup_right hr_pow))
  obtain ⟨hregD, hz_bar_ne, hz_bar_span⟩ := quotient_pair_regular_dvr hdim hspan
  have _ : IsRegularLocalRing (S ⧸ Ideal.span ({u, v} : Set S)) := hregD
  let π := Ideal.Quotient.mk (Ideal.span ({u, v} : Set S))
  have hπ_mem : π (residueSection S c * z ^ m) ∈
      maximalIdeal (S ⧸ Ideal.span ({u, v} : Set S)) ^ (m + 1) := by
    obtain ⟨w1, hw1, w2, hw2, heq⟩ := Submodule.mem_sup.mp hcz
    rw [← heq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hw1, zero_add]
    have hmap_m : Ideal.map π (maximalIdeal S) ≤
        maximalIdeal (S ⧸ Ideal.span ({u, v} : Set S)) := by
      rw [Ideal.map_le_iff_le_comap]; intro x hx
      rw [Ideal.mem_comap, mem_maximalIdeal]; rintro ⟨u_q, hu_q⟩
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u_q⁻¹ : S ⧸ Ideal.span ({u, v} : Set S))
      have hxy1 : x * y - 1 ∈ Ideal.span ({u, v} : Set S) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
        change π x * Ideal.Quotient.mk _ y - 1 = 0
        rw [← hu_q, hy, Units.mul_inv, sub_self]
      have hle_m : Ideal.span ({u, v} : Set S) ≤ maximalIdeal S := Ideal.span_le.mpr (by
        intro t ht; rcases ht with ht | ht
        · rw [ht]; exact hspan ▸ Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff] at ht; rw [ht]; exact hspan ▸ Ideal.subset_span (by simp))
      exact (maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr
        (by simpa using sub_mem (Ideal.mul_mem_right y _ hx) (hle_m hxy1)))
    have hpow_m : Ideal.map π (maximalIdeal S ^ (m + 1)) ≤
        maximalIdeal (S ⧸ Ideal.span ({u, v} : Set S)) ^ (m + 1) := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hmap_m (m + 1)
    exact hpow_m (Ideal.mem_map_of_mem π hw2)
  rw [← hz_bar_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hπ_mem
  obtain ⟨t, ht⟩ := hπ_mem
  rw [map_mul, map_pow, pow_succ, mul_assoc] at ht
  have hunit_c : IsUnit (π (residueSection S c)) :=
    (notMem_maximalIdeal.mp fun hcm ↦ hc (by
      rw [← residue_residueSection c]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hcm)).map π
  have hzt : π (residueSection S c) = π z * t :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show π z ^ m * (π (residueSection S c) - π z * t) = 0 by
      linear_combination ht)).resolve_left (pow_ne_zero m hz_bar_ne))
  exact (mem_maximalIdeal _).mp
    (hzt ▸ Ideal.mul_mem_right t _ (hz_bar_span ▸ Ideal.subset_span rfl)) hunit_c

private lemma weightedIdeal_one_pow_le (u v z : S) (α β : ℚ) (n : ℕ) :
    (weightedIdeal u v z α β 1) ^ n ≤ weightedIdeal u v z α β (n : ℚ) := by
  induction n with
  | zero =>
    rw [pow_zero]; simp only [Nat.cast_zero]
    rw [Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    simpa using monomial_mem_weightedIdeal u v z (α := α) (β := β) (r := 0)
      (i := 0) (j := 0) (l := 0) (by norm_num)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    exact (Ideal.mul_mono ih (le_refl _)).trans (weightedIdeal_mul_le u v z α β n 1)

/-- If `(u, v, z)` is Hironaka-prepared for `(f, m)` with `in_m(f) = C c * X 2 ^ m` (`c ≠ 0`),
and `p = Ideal.span {u, z₁}` (`Ideal.span {u, v, z₁} = maximalIdeal S`) satisfies `f ∈ p ^ m`,
then `p = Ideal.span {u, z}`. -/
theorem span_uz_eq_of_isHironakaPrepared_mem_pow [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z₁ : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan₁ : Ideal.span {u, v, z₁} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) {f : S} (hf : f ∈ maximalIdeal S ^ m)
    {c : ResidueField S} (hc : c ≠ 0)
    (hinit : initialForm hdim hspan m hf = C c * X 2 ^ m)
    (hprep : IsHironakaPrepared hdim hspan f m)
    (hfm : f ∈ Ideal.span ({u, z₁} : Set S) ^ m) :
    Ideal.span ({u, z₁} : Set S) = Ideal.span ({u, z} : Set S) := by
  have hz₁_m : z₁ ∈ maximalIdeal S := hspan₁ ▸ Ideal.subset_span (by simp)
  rw [← hspan] at hz₁_m
  obtain ⟨α, β, γ, hz₁_eq⟩ := mem_span_triple_iff.mp hz₁_m
  have hγ_unit : IsUnit γ := by
    rw [← notMem_maximalIdeal]; intro hγm
    have hle : Ideal.span ({u, z₁} : Set S) ≤ Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S ^ 2 := by
      refine Ideal.span_le.mpr ?_; intro x hx
      rcases hx with rfl | hx
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · rw [Set.mem_singleton_iff] at hx; rw [hx, ← hz₁_eq, add_assoc]
        exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
          (add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
            (Ideal.mem_sup_right (by
              rw [sq]; exact Ideal.mul_mem_mul hγm (hspan ▸ Ideal.subset_span (by simp)))))
    exact notMem_span_uv_sup_sq_pow_of_initialForm_X2 hdim hspan hm hf hc hinit
      ((Ideal.pow_right_mono hle m) hfm)
  let γu := hγ_unit.unit
  have hγu_inv : (↑γu⁻¹ : S) * γ = 1 := by simp [γu]
  have hγu_mul : γ * (↑γu⁻¹ : S) = 1 := by simp [γu]
  let z₂ : S := z + (↑γu⁻¹ * β) * v
  have hz₂_eq : z₂ = ↑γu⁻¹ * z₁ - (↑γu⁻¹ * α) * u := by
    dsimp only [z₂]; rw [← hz₁_eq]; linear_combination -z * hγu_inv
  have hspan_p : Ideal.span ({u, z₁} : Set S) = Ideal.span ({u, z₂} : Set S) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro x hx; rcases hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hx; rw [hx]
        have h1 : z₁ = γ * z₂ + α * u := by
          rw [hz₂_eq]; linear_combination -(z₁ - α * u) * hγu_mul
        rw [h1]
        exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · intro x hx; rcases hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hx; rw [hx, hz₂_eq]
        exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  by_cases hz₂_mem : z₂ ∈ Ideal.span ({u, z} : Set S)
  · rw [hspan_p]
    refine le_antisymm (Ideal.span_le.mpr (by
      intro x hx; rcases hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hz₂_mem))
      (Ideal.span_le.mpr ?_)
    intro x hx; rcases hx with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx; rw [hx]
      obtain ⟨r₁, t₁, hrt⟩ := Ideal.mem_span_pair.mp hz₂_mem
      have hzt : z * (1 - t₁) ∈ Ideal.span ({u, v} : Set S) := by
        have h1 : z * (1 - t₁) = r₁ * u - (↑γu⁻¹ * β) * v := by
          dsimp only [z₂] at hrt; linear_combination -hrt
        rw [h1]; exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      have h1mt : 1 - t₁ ∈ maximalIdeal S := by
        obtain ⟨hregD, hz_bar_ne, _⟩ := quotient_pair_regular_dvr hdim hspan
        have _ : IsRegularLocalRing (S ⧸ Ideal.span ({u, v} : Set S)) := hregD
        have hmul0 : Ideal.Quotient.mk (Ideal.span ({u, v} : Set S)) z *
            Ideal.Quotient.mk (Ideal.span ({u, v} : Set S)) (1 - t₁) = 0 := by
          rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hzt
        exact (Ideal.span_le.mpr (by
          intro y hy; rcases hy with rfl | hy
          · exact hspan ▸ Ideal.subset_span (by simp)
          · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hspan ▸ Ideal.subset_span (by simp)))
          (Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp hmul0).resolve_left hz_bar_ne))
      have ht₁_u : IsUnit t₁ := by
        rw [← notMem_maximalIdeal]; intro ht₁m
        exact (maximalIdeal.isMaximal S).ne_top
          ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem h1mt ht₁m))
      have ht₁_inv : (↑ht₁_u.unit⁻¹ : S) * t₁ = 1 := by simp
      have hz_eq : z = ↑ht₁_u.unit⁻¹ * (z₂ - r₁ * u) := by
        linear_combination -z * ht₁_inv + (↑ht₁_u.unit⁻¹ : S) * hrt
      rw [hz_eq]
      exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
  · exfalso
    have hsp_uzv : Ideal.span ({u, z, v} : Set S) = maximalIdeal S := by
      rw [show ({u, z, v} : Set S) = {u, v, z} by ext x; simp; tauto, hspan]
    obtain ⟨hregD, _, hv_bar_span⟩ := quotient_pair_regular_dvr hdim hsp_uzv
    have _ : IsRegularLocalRing (S ⧸ Ideal.span ({u, z} : Set S)) := hregD
    let D := S ⧸ Ideal.span ({u, z} : Set S)
    let πD : S →+* D := Ideal.Quotient.mk (Ideal.span ({u, z} : Set S))
    have hπD_mem : ∀ x ∈ maximalIdeal S, πD x ∈ maximalIdeal D := fun x hx ↦ by
      rw [mem_maximalIdeal]; rintro ⟨u_q, hu_q⟩
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u_q⁻¹ : D)
      have hxy1 : x * y - 1 ∈ Ideal.span ({u, z} : Set S) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
        change πD x * Ideal.Quotient.mk _ y - 1 = 0
        rw [← hu_q, hy, Units.mul_inv, sub_self]
      have hle_m : Ideal.span ({u, z} : Set S) ≤ maximalIdeal S := Ideal.span_le.mpr (by
        intro t ht; rcases ht with ht | ht
        · rw [ht]; exact hspan ▸ Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff] at ht; rw [ht]; exact hspan ▸ Ideal.subset_span (by simp))
      exact (maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr
        (by simpa using sub_mem (Ideal.mul_mem_right y _ hx) (hle_m hxy1)))
    have hz₂_bar_ne : πD z₂ ≠ 0 := fun h0 ↦ hz₂_mem (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨b, hb_def⟩ : ∃ b : ℕ, b = ordMax (πD z₂) := ⟨_, rfl⟩
    have hb_ge1 : 1 ≤ b := by
      rw [hb_def]
      have hz₂_m : z₂ ∈ maximalIdeal S := by
        dsimp only [z₂]
        exact add_mem (hspan ▸ Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (hspan ▸ Ideal.subset_span (by simp)))
      have hπz₂_m : πD z₂ ∈ maximalIdeal D ^ 1 := by rw [pow_one]; exact hπD_mem z₂ hz₂_m
      exact (le_ordMax_iff hz₂_bar_ne 1).mpr hπz₂_m
    have hmem_vb : πD z₂ ∈ Ideal.span ({πD v} : Set D) ^ b := by
      rw [hb_def, hv_bar_span]; exact mem_maximalIdeal_pow_ordMax hz₂_bar_ne
    have hnot_vb1 : πD z₂ ∉ Ideal.span ({πD v} : Set D) ^ (b + 1) := by
      rw [hb_def, hv_bar_span]; exact notMem_maximalIdeal_pow_ordMax_succ hz₂_bar_ne
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_vb
    obtain ⟨c_bar, hc_bar⟩ := hmem_vb
    obtain ⟨c_b, hc_b⟩ := Ideal.Quotient.mk_surjective c_bar
    have hcb_unit : IsUnit c_b := by
      rw [← notMem_maximalIdeal]; intro hcbm; apply hnot_vb1
      have hπcb : πD c_b ∈ Ideal.span ({πD v} : Set D) := hv_bar_span.symm ▸ hπD_mem c_b hcbm
      rw [hc_bar, ← hc_b, Ideal.span_singleton_pow, pow_succ]
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hπcb
      change πD v ^ b * πD c_b ∈ Ideal.span {πD v ^ b * πD v}
      rw [ht]; exact Ideal.mem_span_singleton.mpr ⟨t, by ring⟩
    have hdiff_uz : z₂ - c_b * v ^ b ∈ Ideal.span ({u, z} : Set S) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow]
      change πD z₂ - πD c_b * πD v ^ b = 0
      rw [hc_bar, ← hc_b]; change πD v ^ b * πD c_b - πD c_b * πD v ^ b = 0; ring
    obtain ⟨r₁, t₁, hrt⟩ := Ideal.mem_span_pair.mp hdiff_uz
    have hzt : z * (1 - t₁) ∈ Ideal.span ({u, v} : Set S) := by
      have hv_pow : v ^ b ∈ Ideal.span ({u, v} : Set S) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        rw [hk, pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have h1 : z * (1 - t₁) = r₁ * u + c_b * v ^ b - (↑γu⁻¹ * β) * v := by
        dsimp only [z₂] at hrt; linear_combination -hrt
      rw [h1]; exact sub_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ hv_pow)) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    have ht₁_u : IsUnit t₁ := by
      obtain ⟨hregUV, hz_bar_ne, _⟩ := quotient_pair_regular_dvr hdim hspan
      have _ : IsRegularLocalRing (S ⧸ Ideal.span ({u, v} : Set S)) := hregUV
      have hmul0 : Ideal.Quotient.mk (Ideal.span ({u, v} : Set S)) z *
          Ideal.Quotient.mk (Ideal.span ({u, v} : Set S)) (1 - t₁) = 0 := by
        rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hzt
      have h1mt : 1 - t₁ ∈ maximalIdeal S :=
        (Ideal.span_le.mpr (by
          intro y hy; rcases hy with rfl | hy
          · exact hspan ▸ Ideal.subset_span (by simp)
          · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hspan ▸ Ideal.subset_span (by simp)))
          (Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp hmul0).resolve_left hz_bar_ne))
      rw [← notMem_maximalIdeal]; intro ht₁m
      exact (maximalIdeal.isMaximal S).ne_top
        ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem h1mt ht₁m))
    have ht₁_inv : (↑ht₁_u.unit⁻¹ : S) * t₁ = 1 := by simp
    have ht₁_mul : t₁ * (↑ht₁_u.unit⁻¹ : S) = 1 := by simp
    let lam_S : S := ↑ht₁_u.unit⁻¹ * c_b
    have hlam_res : residue S lam_S ≠ 0 := fun h0 ↦
      (mem_maximalIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        (ht₁_u.unit⁻¹.isUnit.mul hcb_unit)
    let z₃ : S := z + lam_S * v ^ b
    have hz₃_eq : z₃ = ↑ht₁_u.unit⁻¹ * (z₂ - r₁ * u) := by
      dsimp only [z₃, lam_S]
      linear_combination -z * ht₁_inv + (↑ht₁_u.unit⁻¹ : S) * hrt
    have hp_eq3 : Ideal.span ({u, z₁} : Set S) = Ideal.span ({u, z₃} : Set S) := by
      rw [hspan_p]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · intro x hx; rcases hx with rfl | hx
        · exact Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff] at hx; rw [hx]
          have h1 : z₂ = t₁ * z₃ + r₁ * u := by
            rw [hz₃_eq]; linear_combination -(z₂ - r₁ * u) * ht₁_mul
          rw [h1]; exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · intro x hx; rcases hx with rfl | hx
        · exact Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff] at hx; rw [hx, hz₃_eq]
          exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    have hfm3 : f ∈ Ideal.span ({u, z₃} : Set S) ^ m := hp_eq3 ▸ hfm
    obtain ⟨a, ha_eq⟩ := exists_homog_expansion_pair m hfm3
    have hb_ge2 : 2 ≤ b := by
      by_contra hlt; have hb1 : b = 1 := by omega
      have hz₃_1 : z₃ = z + lam_S * v := by dsimp only [z₃]; rw [hb1, pow_one]
      let P_S : MvPolynomial (Fin 3) S :=
        ∑ k : Fin (m + 1), C (a k) * X 0 ^ (m - k.1) * (X 2 + C lam_S * X 1) ^ k.1
      have hPS_hom : P_S.IsHomogeneous m := by
        refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
        have hlin : (X 2 + C lam_S * X 1 : MvPolynomial (Fin 3) S).IsHomogeneous 1 :=
          (isHomogeneous_X S 2).add (by
            simpa using (isHomogeneous_C (Fin 3) lam_S).mul (isHomogeneous_X S 1))
        have h1 := ((isHomogeneous_C (Fin 3) (a k)).mul ((isHomogeneous_X S 0).pow (m - k.1))).mul
          (hlin.pow k.1)
        simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)] using h1
      have hPS_eval : eval (paramTuple u v z) P_S = f := by
        rw [ha_eq, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ by simp [hz₃_1]
      have hinit_eq := initialForm_eq_of_sub_eval_mem hdim hspan hf hPS_hom
        (by rw [hPS_eval, sub_self]; exact zero_mem _)
      rw [hinit] at hinit_eq
      let ev0 : MvPolynomial (Fin 3) (ResidueField S) →ₐ[ResidueField S]
          MvPolynomial (Fin 2) (ResidueField S) := aeval ![0, X 0, X 1]
      have hev_eq := congrArg ev0 hinit_eq
      have hlhs : ev0 (C c * X 2 ^ m) = C c * X 1 ^ m := by simp [ev0]
      have hrhs : ev0 (MvPolynomial.map (residue S) P_S) =
          C (residue S (a (Fin.last m))) * (X 1 + C (residue S lam_S) * X 0) ^ m := by
        dsimp only [P_S]; rw [map_sum, map_sum, Finset.sum_eq_single (Fin.last m)]
        · simp [ev0]
        · intro k _ hk
          have hne : m - k.1 ≠ 0 := by have := k.2; intro h; apply hk; ext; simp; omega
          simp [ev0, zero_pow hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hlhs, hrhs] at hev_eq
      have hc_last : residue S (a (Fin.last m)) = c := by
        have h := congrArg (aeval ![0, (1 : ResidueField S)]) hev_eq
        simpa [one_pow] using h.symm
      have hzero : c * residue S lam_S ^ m = 0 := by
        have h := congrArg (aeval ![(1 : ResidueField S), 0]) hev_eq
        rw [hc_last] at h
        have h1 : (0 : ResidueField S) ^ m = 0 := zero_pow (by omega)
        have h3 : (aeval ![(1 : ResidueField S), 0])
            (C c * X 1 ^ m : MvPolynomial (Fin 2) (ResidueField S)) = 0 := by
          simp [h1]
        have h4 : (aeval ![(1 : ResidueField S), 0])
            (C c * (X 1 + C (residue S lam_S) * X 0) ^ m :
              MvPolynomial (Fin 2) (ResidueField S)) = c * residue S lam_S ^ m := by
          simp
        rw [h3, h4] at h; exact h.symm
      exact mul_ne_zero hc (pow_ne_zero m hlam_res) hzero
    have hα : (0 : ℚ) < 1 := zero_lt_one
    have hβ : (0 : ℚ) < 1 / (b : ℚ) := by positivity
    have hw : (0 : ℚ) * 1 + (b : ℚ) * (1 / (b : ℚ)) = 1 := by
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hb0]; ring
    have hu_w : u ∈ weightedIdeal u v z 1 (1 / (b : ℚ)) 1 := by
      simpa using monomial_mem_weightedIdeal u v z (α := 1) (β := 1 / (b : ℚ)) (r := 1)
        (i := 1) (j := 0) (l := 0) (by norm_num)
    have hz₃_w : z₃ ∈ weightedIdeal u v z 1 (1 / (b : ℚ)) 1 := by
      dsimp only [z₃]
      refine add_mem ?_ (Ideal.mul_mem_left _ _ ?_)
      · simpa using monomial_mem_weightedIdeal u v z (α := 1) (β := 1 / (b : ℚ)) (r := 1)
          (i := 0) (j := 0) (l := 1) (by norm_num)
      · simpa using monomial_mem_weightedIdeal u v z (α := 1) (β := 1 / (b : ℚ)) (r := 1)
          (i := 0) (j := b) (l := 0) (by linarith [hw])
    have hf_w : f ∈ weightedIdeal u v z 1 (1 / (b : ℚ)) (m : ℚ) :=
      ((Ideal.pow_right_mono (Ideal.span_le.mpr (by
        intro y hy; rcases hy with rfl | hy
        · exact hu_w
        · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hz₃_w)) m).trans
        (weightedIdeal_one_pow_le u v z 1 (1 / (b : ℚ)) m)) hfm3
    have ha_res : (∀ k : Fin (m + 1), k.1 < m → a k ∈ maximalIdeal S) ∧
        residue S (a (Fin.last m)) = c := by
      let P0 : MvPolynomial (Fin 3) S := ∑ k : Fin (m + 1), C (a k) * X 0 ^ (m - k.1) * X 2 ^ k.1
      have hP0_hom : P0.IsHomogeneous m := by
        refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
        have h1 := ((isHomogeneous_C (Fin 3) (a k)).mul ((isHomogeneous_X S 0).pow (m - k.1))).mul
          ((isHomogeneous_X S 2).pow k.1)
        simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)] using h1
      have hsub0 : f - eval (paramTuple u v z) P0 ∈ maximalIdeal S ^ (m + 1) := by
        rw [ha_eq, map_sum, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun k _ ↦ ?_
        simp only [map_mul, eval_C, map_pow, eval_X, paramTuple_zero, paramTuple_two, ← mul_sub]
        have hdiff_z : z₃ ^ k.1 - z ^ k.1 ∈ maximalIdeal S ^ (k.1 + 1) := by
          have hz3_sub : z₃ - z ∈ maximalIdeal S ^ 2 := by
            dsimp only [z₃]; rw [add_sub_cancel_left]
            exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hb_ge2
              (Ideal.pow_mem_pow (hspan ▸ Ideal.subset_span (by simp)) b))
          obtain ⟨kv, hkv⟩ : ∃ kv, kv = k.1 := ⟨_, rfl⟩
          rw [← hkv]
          rcases kv with _ | k'
          · simp
          · have hsum_eq : z₃ ^ (k' + 1) - z ^ (k' + 1) =
                (z₃ - z) * ∑ i ∈ Finset.range (k' + 1), z₃ ^ i * z ^ (k' - i) := by
              rw [mul_comm]; exact (geom_sum₂_mul z₃ z (k' + 1)).symm
            rw [hsum_eq]
            have hsum_mem : ∑ i ∈ Finset.range (k' + 1), z₃ ^ i * z ^ (k' - i) ∈
                maximalIdeal S ^ k' := by
              refine Ideal.sum_mem _ fun i hi ↦ ?_
              have hik : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hz3m : z₃ ∈ maximalIdeal S := by
                dsimp only [z₃]
                have hvb_m : v ^ b ∈ maximalIdeal S := by
                  have h1 : v ^ b ∈ maximalIdeal S ^ 1 := Ideal.pow_le_pow_right (by omega : 1 ≤ b)
                    (Ideal.pow_mem_pow (hspan ▸ Ideal.subset_span (by simp)) b)
                  simpa using h1
                exact add_mem (hspan ▸ Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ hvb_m)
              have hsplit : maximalIdeal S ^ i * maximalIdeal S ^ (k' - i) =
                  maximalIdeal S ^ k' := by rw [← pow_add, Nat.add_sub_cancel' hik]
              exact hsplit ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hz3m i)
                (Ideal.pow_mem_pow (hspan ▸ Ideal.subset_span (by simp)) (k' - i))
            have hsplit2 : maximalIdeal S ^ 2 * maximalIdeal S ^ k' =
                maximalIdeal S ^ (k' + 1 + 1) := by
              rw [← pow_add, show 2 + k' = k' + 1 + 1 by omega]
            exact hsplit2 ▸ Ideal.mul_mem_mul hz3_sub hsum_mem
        have hmul : a k * (u ^ (m - k.1) * (z₃ ^ k.1 - z ^ k.1)) ∈ maximalIdeal S ^ (m + 1) := by
          have hsplit3 : maximalIdeal S ^ (m - k.1) * maximalIdeal S ^ (k.1 + 1) =
              maximalIdeal S ^ (m + 1) := by
            rw [← pow_add, show (m - k.1) + (k.1 + 1) = m + 1 by have := k.2; omega]
          exact Ideal.mul_mem_left _ _ (hsplit3 ▸ Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (hspan ▸ Ideal.subset_span (by simp)) (m - k.1)) hdiff_z)
        simpa [mul_assoc] using hmul
      have hinit0 := initialForm_eq_of_sub_eval_mem hdim hspan hf hP0_hom hsub0
      rw [hinit] at hinit0
      have hcoeff_k (k : Fin (m + 1)) : residue S (a k) = if k.1 = m then c else 0 := by
        let s : Fin 3 →₀ ℕ := Finsupp.single 0 (m - k.1) + Finsupp.single 2 k.1
        have hc_eq := congrArg (fun p : MvPolynomial (Fin 3) (ResidueField S) ↦ p.coeff s) hinit0
        have hlhs : (C c * X 2 ^ m : MvPolynomial (Fin 3) (ResidueField S)).coeff s =
            if k.1 = m then c else 0 := by
          rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
          by_cases hkm : k.1 = m
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h,
              ite_eq_left_iff.mpr fun h ↦ absurd (by simp [s, hkm]) h, mul_one]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm,
              ite_eq_right_iff.mpr fun h ↦ absurd (by
                have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simpa [s] using this.symm) hkm,
              mul_zero]
        have hrhs : (MvPolynomial.map (residue S) P0).coeff s = residue S (a k) := by
          dsimp only [P0]; rw [map_sum, coeff_sum, Finset.sum_eq_single k]
          · rw [map_mul, map_mul, map_C, map_pow, map_pow, map_X, map_X,
              X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, mul_one,
              coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
          · intro j _ hjk
            rw [map_mul, map_mul, map_C, map_pow, map_pow, map_X, map_X,
              X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, mul_one,
              coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr, mul_zero]
            intro h; exfalso; apply hjk; ext
            have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simpa [s] using this
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hlhs, hrhs] at hc_eq; exact hc_eq.symm
      exact ⟨fun k hk ↦ Ideal.Quotient.eq_zero_iff_mem.mp (by
          change residue S (a k) = 0; rw [hcoeff_k k]; simp [Nat.ne_of_lt hk]),
        by simpa using hcoeff_k (Fin.last m)⟩
    have hm_gt : maximalIdeal S ≤ weightedIdealGT u v z 1 (1 / (b : ℚ)) 0 := by
      rw [← hspan, Ideal.span_le]; intro y hy
      rcases hy with hy | hy | hy
      · rw [hy]; simpa using monomial_mem_weightedIdealGT u v z (α := 1) (β := 1 / (b : ℚ))
          (r := 0) (i := 1) (j := 0) (l := 0) (by norm_num)
      · rw [hy]; simpa using monomial_mem_weightedIdealGT u v z (α := 1) (β := 1 / (b : ℚ))
          (r := 0) (i := 0) (j := 1) (l := 0) (by positivity)
      · rw [Set.mem_singleton_iff] at hy; rw [hy]
        simpa using monomial_mem_weightedIdealGT u v z (α := 1) (β := 1 / (b : ℚ)) (r := 0)
          (i := 0) (j := 0) (l := 1) (by norm_num)
    let Qw : MvPolynomial (Fin 3) S := C (a (Fin.last m)) * (X 2 + C lam_S * X 1 ^ b) ^ m
    have hQw_wt : ∀ s ∈ Qw.support, monomialWeight 1 (1 / (b : ℚ)) s = (m : ℚ) := fun s hs ↦ by
      have hterm : Qw = ∑ k ∈ Finset.range (m + 1),
          C (a (Fin.last m) * (m.choose k : S) * lam_S ^ (m - k)) *
            monomial (Finsupp.single (1 : Fin 3) (b * (m - k)) +
              Finsupp.single (2 : Fin 3) k) 1 := by
        dsimp only [Qw]; rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial]
        have hmul_m : monomial (Finsupp.single (2 : Fin 3) k) (1 : S) *
            monomial (Finsupp.single (1 : Fin 3) (b * (m - k))) 1 =
            monomial (Finsupp.single (1 : Fin 3) (b * (m - k)) +
              Finsupp.single (2 : Fin 3) k) 1 := by
          rw [monomial_mul_monomial, mul_one, add_comm]
        have hmul_c : (C (a (Fin.last m) * (m.choose k : S) * lam_S ^ (m - k)) :
            MvPolynomial (Fin 3) S) =
            C (a (Fin.last m)) * C (m.choose k : S) * C (lam_S ^ (m - k)) := by
          rw [map_mul, map_mul]
        rw [hmul_c, ← hmul_m, ← map_pow C, ← map_natCast C]; ring
      rw [hterm] at hs
      obtain ⟨k, hk, hsk⟩ := Finset.mem_biUnion.mp (support_sum hs)
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hs_eq : s = Finsupp.single (1 : Fin 3) (b * (m - k)) + Finsupp.single (2 : Fin 3) k := by
        have h1 : (C (a (Fin.last m) * (m.choose k : S) * lam_S ^ (m - k)) *
            monomial (Finsupp.single (1 : Fin 3) (b * (m - k)) +
              Finsupp.single (2 : Fin 3) k) (1 : S)).coeff s ≠ 0 :=
          mem_support_iff.mp hsk
        rw [coeff_C_mul, coeff_monomial] at h1
        by_contra hne
        exact h1 (by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero])
      rw [hs_eq, monomialWeight_def]
      have hs0 : (Finsupp.single (1 : Fin 3) (b * (m - k)) +
          Finsupp.single (2 : Fin 3) k) 0 = 0 := by simp
      have hs1 : (Finsupp.single (1 : Fin 3) (b * (m - k)) +
          Finsupp.single (2 : Fin 3) k) 1 = b * (m - k) := by simp
      have hs2 : (Finsupp.single (1 : Fin 3) (b * (m - k)) +
          Finsupp.single (2 : Fin 3) k) 2 = k := by simp
      rw [hs0, hs1, hs2, Nat.cast_zero, zero_mul, zero_add, Nat.cast_mul, Nat.cast_sub hkm]
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hb0]; ring
    have hsub_w : f - eval (paramTuple u v z) Qw ∈
        weightedIdealGT u v z 1 (1 / (b : ℚ)) (m : ℚ) := by
      have hev_Qw : eval (paramTuple u v z) Qw = a (Fin.last m) * z₃ ^ m := by
        dsimp only [Qw, z₃]; simp
      rw [hev_Qw, ha_eq, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right]
      refine Ideal.sum_mem _ fun k _ ↦ ?_
      have hu_pow : u ^ (m - k.1) * z₃ ^ k.1 ∈ weightedIdeal u v z 1 (1 / (b : ℚ)) (m : ℚ) := by
        have hsplit : (weightedIdeal u v z 1 (1 / (b : ℚ)) 1) ^ (m - k.1) *
            (weightedIdeal u v z 1 (1 / (b : ℚ)) 1) ^ k.1 =
            (weightedIdeal u v z 1 (1 / (b : ℚ)) 1) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt k.2)]
        exact weightedIdeal_one_pow_le u v z 1 (1 / (b : ℚ)) m
          (hsplit ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hu_w _) (Ideal.pow_mem_pow hz₃_w _))
      have hmul_gt := weightedIdeal_mul_weightedIdealGT_le u v z 1 (1 / (b : ℚ)) (m : ℚ) (0 : ℚ)
        (Ideal.mul_mem_mul hu_pow (hm_gt (ha_res.1 k.castSucc k.2)))
      simpa [mul_assoc, mul_comm] using hmul_gt
    have hwin_w := weightedInitialForm_eq_of_sub_mem hdim hspan hα hβ m hf_w hQw_wt hsub_w
    exact hprep.2 0 b (by omega) ⟨1, 1 / (b : ℚ), hα, hβ, hw, hf_w, c, residue S lam_S, hc,
      hlam_res, by
        rw [hwin_w]; dsimp only [Qw]
        rw [map_mul, map_C, ha_res.2, map_pow, map_add, map_X, map_mul, map_C, map_pow]; simp⟩
/-- For a regular height-2 curve prime `p` (`IsRegularLocalRing (S ⧸ p)`, `dim (S ⧸ p) = 1`)
containing `u` with `f ∈ p ^ m` and `in_m(f) = C c * X 2 ^ m` (`c ≠ 0`), `p = Ideal.span {u, z₁}`
for some `z₁` with `Ideal.span {u, v, z₁} = maximalIdeal S`. -/
theorem exists_param_pair_of_regular_curve [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {p : Ideal S} [IsRegularLocalRing (S ⧸ p)] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    (hu_p : u ∈ p) {m : ℕ} (hm : 1 ≤ m) {f : S} (hf : f ∈ maximalIdeal S ^ m)
    {c : ResidueField S} (hc : c ≠ 0)
    (hinit : initialForm hdim hspan m hf = C c * X 2 ^ m)
    (hfm : f ∈ p ^ m) :
    ∃ z₁ : S, p = Ideal.span {u, z₁} ∧ Ideal.span {u, v, z₁} = maximalIdeal S := by
  classical
  obtain ⟨x₀, x₂, x₁, hspan_x, hp_eq⟩ :=
    exists_regularSystem_of_isRegularLocalRing_quotient_dim3 hdim p hp_dim
  have hu_in : u ∈ Ideal.span ({x₀, x₁} : Set S) := hp_eq ▸ hu_p
  obtain ⟨a₀, a₁, hu_eq⟩ := Ideal.mem_span_pair.mp hu_in
  have hu_not_sq : u ∉ maximalIdeal S ^ 2 := notMem_maximalIdeal_sq_of_span_three hdim hspan
  have hunit_or : IsUnit a₀ ∨ IsUnit a₁ := by
    by_contra h; push Not at h; apply hu_not_sq; rw [← hu_eq, sq]
    exact add_mem
      (Ideal.mul_mem_mul ((mem_maximalIdeal _).mpr h.1) (hspan_x ▸ Ideal.subset_span (by simp)))
      (Ideal.mul_mem_mul ((mem_maximalIdeal _).mpr h.2) (hspan_x ▸ Ideal.subset_span (by simp)))
  have hswap_gen : ∀ {g₀ g₁ c₀ c₁ : S}, Ideal.span {g₀, x₂, g₁} = maximalIdeal S →
      p = Ideal.span {g₀, g₁} → c₀ * g₀ + c₁ * g₁ = u → IsUnit c₀ →
      p = Ideal.span {u, g₁} ∧ Ideal.span {u, x₂, g₁} = maximalIdeal S := by
    intro g₀ g₁ c₀ c₁ hsp hpg heq hc₀
    have hc₀_inv : (↑hc₀.unit⁻¹ : S) * c₀ = 1 := by simp
    have hg₀_eq : g₀ = ↑hc₀.unit⁻¹ * (u - c₁ * g₁) := by
      linear_combination -g₀ * hc₀_inv + (↑hc₀.unit⁻¹ : S) * heq
    refine ⟨?_, ?_⟩
    · rw [hpg]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · intro y hy; rcases hy with hy | hy
        · rw [hy, hg₀_eq]; exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Ideal.subset_span (by simp)
      · intro y hy; rcases hy with hy | hy
        · rw [hy, ← heq]; exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Ideal.subset_span (by simp)
    · rw [← hsp]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · intro y hy; rcases hy with hy | hy | hy
        · rw [hy, ← heq]; exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        · rw [hy]; exact Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Ideal.subset_span (by simp)
      · intro y hy; rcases hy with hy | hy | hy
        · rw [hy, hg₀_eq]; exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span (by simp))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        · rw [hy]; exact Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Ideal.subset_span (by simp)
  have hex_z₁ : ∃ z₁ : S, p = Ideal.span {u, z₁} ∧ Ideal.span {u, x₂, z₁} = maximalIdeal S := by
    rcases hunit_or with ha₀ | ha₁
    · exact ⟨x₁, hswap_gen hspan_x hp_eq hu_eq ha₀⟩
    · have hsp' : Ideal.span {x₁, x₂, x₀} = maximalIdeal S := by
        rw [show ({x₁, x₂, x₀} : Set S) = {x₀, x₂, x₁} by ext t; simp; tauto, hspan_x]
      have hp' : p = Ideal.span {x₁, x₀} := by
        rw [hp_eq, show ({x₁, x₀} : Set S) = {x₀, x₁} by ext t; simp; tauto]
      exact ⟨x₀, hswap_gen hsp' hp' (by rw [add_comm]; exact hu_eq) ha₁⟩
  obtain ⟨z₁, hp1, hspan_x2⟩ := hex_z₁
  refine ⟨z₁, hp1, ?_⟩
  have hv_m : v ∈ Ideal.span ({u, x₂, z₁} : Set S) :=
    hspan_x2.symm ▸ (hspan ▸ Ideal.subset_span (by simp))
  obtain ⟨r_u, r_x, r_z, hv_eq⟩ := mem_span_triple_iff.mp hv_m
  have hnot_span_two : ∀ a b : S, maximalIdeal S ≠ Ideal.span {a, b} := fun a b heq ↦ by
    have hcard : (maximalIdeal S).spanFinrank ≤ 2 := by
      rw [heq]
      have h2 := Submodule.spanFinrank_span_le_ncard_of_finite (R := S)
        (Finset.finite_toSet ({a, b} : Finset S))
      rw [Set.ncard_coe_finset, Finset.coe_pair] at h2
      exact h2.trans (Finset.card_le_two (a := a) (b := b))
    have h3 := spanFinrank_maximalIdeal_eq_three hdim; omega
  have hrx_unit : IsUnit r_x := by
    rw [← notMem_maximalIdeal]; intro hrxm
    have hv_in : v ∈ p ⊔ maximalIdeal S ^ 2 := by
      rw [← hv_eq, hp1]
      exact add_mem
        (add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
          (Ideal.mem_sup_right (by
            rw [sq]; exact Ideal.mul_mem_mul hrxm (hspan_x2 ▸ Ideal.subset_span (by simp)))))
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    have hz₁_m : z₁ ∈ Ideal.span ({u, v, z} : Set S) :=
      hspan.symm ▸ (hspan_x2 ▸ Ideal.subset_span (by simp))
    obtain ⟨b_u, b_v, b_z, hz₁_eq⟩ := mem_span_triple_iff.mp hz₁_m
    have hbz_not_u : ¬ IsUnit b_z := fun hbz ↦ by
      obtain ⟨w1, hw1, w2, hw2, hvw⟩ := Submodule.mem_sup.mp hv_in
      rw [hp1, Ideal.mem_span_pair] at hw1; obtain ⟨c_u, c_z, rfl⟩ := hw1
      have hrel : (c_z * b_z) * z + (c_u + c_z * b_u) * u + (c_z * b_v - 1) * v ∈
          maximalIdeal S ^ 2 := by
        have h1 : (c_z * b_z) * z + (c_u + c_z * b_u) * u + (c_z * b_v - 1) * v = -w2 := by
          linear_combination hvw + c_z * hz₁_eq
        rw [h1]; exact neg_mem hw2
      have hcz_m : c_z ∈ maximalIdeal S := by
        by_contra hcz_u
        have hcb_unit : IsUnit (c_z * b_z) := (notMem_maximalIdeal.mp hcz_u).mul hbz
        have hcb_inv : (↑hcb_unit.unit⁻¹ : S) * (c_z * b_z) = 1 := by simp
        have hz_in : z ∈ Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S ^ 2 := by
          have : z = ↑hcb_unit.unit⁻¹ *
              (((c_z * b_z) * z + (c_u + c_z * b_u) * u + (c_z * b_v - 1) * v) -
                (c_u + c_z * b_u) * u - (c_z * b_v - 1) * v) := by
            linear_combination -z * hcb_inv
          rw [this]
          exact Ideal.mul_mem_left _ _ (sub_mem (sub_mem (Ideal.mem_sup_right hrel)
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))))
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))))
        have hle_m : maximalIdeal S ≤ Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S ^ 2 := by
          conv_lhs => rw [← hspan]
          rw [Ideal.span_le]; intro y hy
          rcases hy with hy | hy | hy
          · rw [hy]; exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
          · rw [hy]; exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
          · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hz_in
        refine hnot_span_two u v (le_antisymm ?_ (Ideal.span_le.mpr (by
          intro y hy; rcases hy with hy | hy
          · rw [hy]; exact hspan ▸ Ideal.subset_span (by simp)
          · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hspan ▸ Ideal.subset_span (by simp))))
        exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
          (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
          (by simpa [smul_eq_mul, sq] using hle_m)
      have hv_in_u : v ∈ Ideal.span ({u, z} : Set S) ⊔ maximalIdeal S ^ 2 := by
        have h1 : v = c_u * u + (c_z * z₁ + w2) := by linear_combination -hvw
        rw [h1]
        refine add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
          (Ideal.mem_sup_right (add_mem ?_ hw2))
        rw [sq]; exact Ideal.mul_mem_mul hcz_m (hspan_x2 ▸ Ideal.subset_span (by simp))
      have hle_m : maximalIdeal S ≤ Ideal.span ({u, z} : Set S) ⊔ maximalIdeal S ^ 2 := by
        conv_lhs => rw [← hspan]
        rw [Ideal.span_le]; intro y hy
        rcases hy with hy | hy | hy
        · rw [hy]; exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · rw [hy]; exact hv_in_u
        · rw [Set.mem_singleton_iff] at hy; rw [hy]
          exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      refine hnot_span_two u z (le_antisymm ?_ (Ideal.span_le.mpr (by
        intro y hy; rcases hy with hy | hy
        · rw [hy]; exact hspan ▸ Ideal.subset_span (by simp)
        · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hspan ▸ Ideal.subset_span (by simp))))
      exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
        (by simpa [smul_eq_mul, sq] using hle_m)
    have hle : p ≤ Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S ^ 2 := by
      rw [hp1, Ideal.span_le]; intro y hy
      rcases hy with hy | hy
      · rw [hy]; exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · rw [Set.mem_singleton_iff] at hy; rw [hy, ← hz₁_eq, add_assoc]
        exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
          (add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
            (Ideal.mem_sup_right (by
              rw [sq]; exact Ideal.mul_mem_mul ((mem_maximalIdeal _).mpr hbz_not_u)
                (hspan ▸ Ideal.subset_span (by simp)))))
    exact notMem_span_uv_sup_sq_pow_of_initialForm_X2 hdim hspan hm hf hc hinit
      ((Ideal.pow_right_mono hle m) hfm)
  have hrx_inv : (↑hrx_unit.unit⁻¹ : S) * r_x = 1 := by simp
  rw [← hspan_x2]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro y hy; rcases hy with hy | hy | hy
    · rw [hy]; exact Ideal.subset_span (by simp)
    · rw [hy]; exact hv_m
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Ideal.subset_span (by simp)
  · intro y hy; rcases hy with hy | hy | hy
    · rw [hy]; exact Ideal.subset_span (by simp)
    · rw [hy, show x₂ = ↑hrx_unit.unit⁻¹ * (v - r_u * u - r_z * z₁) by
        linear_combination -x₂ * hrx_inv + (↑hrx_unit.unit⁻¹ : S) * hv_eq]
      exact Ideal.mul_mem_left _ _ (sub_mem (sub_mem (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Ideal.subset_span (by simp)
end DirectrixAndPrepared
end AlgebraicGeometry
