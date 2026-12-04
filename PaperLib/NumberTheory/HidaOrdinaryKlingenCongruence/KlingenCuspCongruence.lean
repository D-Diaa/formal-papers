/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HidaOrdinaryKlingenCongruence.CongruenceModuleDuality
public import PaperLib.RingTheory.Iwasawa.HeightOneLocalization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.Module
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.Length

/-!
# Ribet–Wiles–Skinner–Urban Cusp-Form Lifting and Height-One Eisenstein Congruences

This module establishes the abstract algebraic mechanism producing cuspidal Eisenstein congruences
and Iwasawa characteristic-ideal divisibilities from boundary-vanishing Eisenstein eigenforms:

1. **Cusp-form lifting and congruence ideal containment**: given a $T$-equivariant short exact
   sequence $0 \to S \xrightarrow{\iota} M \xrightarrow{\mathrm{res}} C \to 0$, a surjective
   cuspidal
   Hecke projection $\pi_S : T \twoheadrightarrow T_S$, a character $\chi : T \to_R R$, and a
   $\chi$-eigenform $E \in M$ whose boundary satisfies $\mathrm{res}(E) \in J \cdot C$,
   `HidaOrdinary.exists_cuspForm_sub_mem_smul_top` lifts $E$ modulo $J$ to a cusp form $f \in S$
   with $\iota(f) - E \in J \cdot M$. When an $R$-linear functional $a_0 : M \to_R R$ is primitive
   modulo $J$ at $E$ (`IsUnit (Ideal.Quotient.mk J (a₀ E))`), `HidaOrdinary.cuspFormLiftCongruence`
   proves `heckeCongruenceIdeal π_S χ ≤ J` and `HidaOrdinary.cuspEisensteinQuotientSurj` constructs
   a surjective $R$-algebra map $(T_S / I_S) \twoheadrightarrow R / J$. Under principal
   torsion-freeness on $C$, `HidaOrdinary.cuspForm_heckeCongruence_of_span_singleton` yields the
   internal congruence $\pi_S(t) \cdot f - \chi(t) \cdot f \in (L) \cdot S$.
2. **Ordinary eigenvector lifting**: `HidaOrdinary.adicOrdinaryProjector_eq_self_of_unit_smul`
   proves that any $u$-eigenvector with unit eigenvalue $\alpha \in R^\times$ lies in
   `adicOrdinarySubmodule I u`.
3. **Skinner–Urban Proposition 12.4 (height-one length and characteristic-ideal bounds)**:
   combining `eisensteinQuotientAlgEquiv` with height-one localization at DVR primes and
   `TauCeti.Iwasawa.charIdeal_le_span_singleton_iff_length`,
   `HidaOrdinary.heightOneLength_cuspidalEisenstein_ge` proves
   $\mathrm{ord}_P(L_{\mathrm{Eis}}) \le \mathrm{length}_{A_P}((T_S / I_S)_P)$, and
   `HidaOrdinary.charIdeal_cuspidalEisenstein_le` deduces
   $\mathrm{char}_A(T_S / I_S) \le (L_{\mathrm{Eis}})$ over any Noetherian UFD $A$.
4. **Concrete nontrivial witness**: realizes the exact sequence on the congruence lattice
   $M = \{(x, y) \in \mathbb{Z}^2 \mid p \mid x - y\}$ with $E = (p, 0)$ and primitive functional
   $a_0(x, y) = (x - y)/p$.
-/

public section

namespace HidaOrdinary

/-! ### 1. Cusp-form lifting from boundary vanishing modulo `J` -/

section CuspFormLifting

private lemma linearMap_mem_smul_top {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (J : Ideal R) (f : M →ₗ[R] N)
    {x : M} (hx : x ∈ J • (⊤ : Submodule R M)) :
    f x ∈ J • (⊤ : Submodule R N) := by
  refine Submodule.smul_induction_on hx (fun r hr _ _ ↦ ?_) (fun _ _ ha hb ↦ ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

private lemma exists_lift_of_mem_smul_top {R M C : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup C] [Module R C] (J : Ideal R) (res : M →ₗ[R] C)
    (hres : Function.Surjective res) {c : C} (hc : c ∈ J • (⊤ : Submodule R C)) :
    ∃ w ∈ J • (⊤ : Submodule R M), res w = c := by
  refine Submodule.smul_induction_on hc (fun r hr y _ ↦ ?_) (fun _ _ ha hb ↦ ?_)
  · obtain ⟨m, rfl⟩ := hres y
    exact ⟨r • m, Submodule.smul_mem_smul hr trivial, map_smul res r m⟩
  · rcases ha with ⟨w₁, hw₁, rfl⟩
    rcases hb with ⟨w₂, hw₂, rfl⟩
    exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, map_add res w₁ w₂⟩

private lemma exists_smul_eq_of_mem_span_singleton_smul_top {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {L : R} {x : M}
    (hx : x ∈ Ideal.span {L} • (⊤ : Submodule R M)) : ∃ m : M, L • m = x := by
  refine Submodule.smul_induction_on hx (fun r hr m _ ↦ ?_) (fun _ _ ha hb ↦ ?_)
  · rcases Ideal.mem_span_singleton.mp hr with ⟨a, rfl⟩
    exact ⟨a • m, by rw [mul_smul, smul_comm L a m]⟩
  · rcases ha with ⟨m₁, rfl⟩
    rcases hb with ⟨m₂, rfl⟩
    exact ⟨m₁ + m₂, smul_add L m₁ m₂⟩

/-- **Cusp-form lift modulo `J`**: for an exact sequence `0 → S →ι→ M →res→ C → 0` and any
`E ∈ M` whose boundary satisfies `res E ∈ J • ⊤_C`, there exists a cusp form `f ∈ S` such that
`ι f - E ∈ J • ⊤_M`. -/
theorem exists_cuspForm_sub_mem_smul_top {R T S M C : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup S] [Module T S]
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M] [AddCommGroup C]
    [Module R C] [Module T C] [IsScalarTower R T C] (ι : S →ₗ[T] M) (res : M →ₗ[T] C)
    (hres : Function.Surjective res) (hex : Function.Exact ι res) {J : Ideal R} {E : M}
    (hresE : res E ∈ J • (⊤ : Submodule R C)) :
    ∃ f : S, ι f - E ∈ J • (⊤ : Submodule R M) := by
  obtain ⟨w, hw, hweq⟩ := exists_lift_of_mem_smul_top J (res.restrictScalars R) hres hresE
  change res w = res E at hweq
  have hker : res (E - w) = 0 := by rw [map_sub, hweq, sub_self]
  obtain ⟨f, hf⟩ := (hex (E - w)).mp hker
  refine ⟨f, ?_⟩
  have hdiff : ι f - E = -w := by rw [hf]; abel
  rw [hdiff]
  exact Submodule.neg_mem _ hw

/-- Companion to `exists_cuspForm_sub_mem_smul_top` tracking any `R`-linear functional
`a₀ : M →ₗ[R] R`: `a₀ (ι f) - a₀ E ∈ J`. -/
theorem exists_cuspForm_a₀_congr {R T S M C : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup S] [Module T S] [AddCommGroup M]
    [Module R M] [Module T M] [IsScalarTower R T M] [AddCommGroup C] [Module R C] [Module T C]
    [IsScalarTower R T C] (ι : S →ₗ[T] M) (res : M →ₗ[T] C)
    (hres : Function.Surjective res) (hex : Function.Exact ι res) {J : Ideal R} {E : M}
    (hresE : res E ∈ J • (⊤ : Submodule R C)) (a₀ : M →ₗ[R] R) :
    ∃ f : S, ι f - E ∈ J • (⊤ : Submodule R M) ∧ a₀ (ι f) - a₀ E ∈ J := by
  obtain ⟨f, hf⟩ := exists_cuspForm_sub_mem_smul_top ι res hres hex hresE
  refine ⟨f, hf, ?_⟩
  rw [← map_sub]
  have hmem := linearMap_mem_smul_top J a₀ hf
  simpa [smul_eq_mul, Ideal.smul_top_eq_map] using hmem

/-- Principal-ideal lift identity: when `res E ∈ (L) • ⊤_C`, there exist `f ∈ S` and `e' ∈ M`
such that `E - L • e' = ι f`. -/
theorem exists_cuspForm_sub_eq_neg_smul_of_mem_span_singleton {R T S M C : Type*} [CommRing R]
    [CommRing T] [Algebra R T] [AddCommGroup S] [Module T S]
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M] [AddCommGroup C]
    [Module R C] [Module T C] [IsScalarTower R T C] (ι : S →ₗ[T] M) (res : M →ₗ[T] C)
    (hres : Function.Surjective res) (hex : Function.Exact ι res) {L : R} {E : M}
    (hresE : res E ∈ Ideal.span {L} • (⊤ : Submodule R C)) :
    ∃ (f : S) (e' : M), E - L • e' = ι f := by
  obtain ⟨f, hf⟩ := exists_cuspForm_sub_mem_smul_top ι res hres hex hresE
  obtain ⟨e', he'⟩ := exists_smul_eq_of_mem_span_singleton_smul_top hf
  refine ⟨f, -e', ?_⟩
  rw [smul_neg, sub_neg_eq_add, he', add_sub_cancel]

/-- Principal torsion-free intersection lemma: if `L` is `C`-regular (e.g. `L ≠ 0` when `R`
is a domain and `C` is `R`-torsion-free), then `(L) • M ∩ ι(S) = ι((L) • S)`. -/
theorem range_inter_span_singleton_smul_eq_map {R T S M C : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M] [AddCommGroup C]
    [Module R C] [Module T C] [IsScalarTower R T C] (ι : S →ₗ[T] M)
    (res : M →ₗ[T] C) (hex : Function.Exact ι res) {L : R} (hreg : IsSMulRegular C L) :
    (Ideal.span {L} • (⊤ : Submodule R M)) ⊓ LinearMap.range (ι.restrictScalars R) =
      (Ideal.span {L} • (⊤ : Submodule R S)).map (ι.restrictScalars R) := by
  apply le_antisymm
  · rintro x ⟨hx_smul, s, rfl⟩
    obtain ⟨m, hm⟩ := exists_smul_eq_of_mem_span_singleton_smul_top hx_smul
    change L • m = ι s at hm
    have hres_m : res m = 0 := by
      apply hreg
      change L • res m = L • 0
      rw [smul_zero, ← algebraMap_smul T L (res m), ← map_smul, algebraMap_smul, hm]
      exact hex.apply_apply_eq_zero s
    obtain ⟨s', hs'⟩ := (hex m).mp hres_m
    refine ⟨L • s', Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial, ?_⟩
    change ι (L • s') = ι s
    rw [← algebraMap_smul T L s', map_smul, algebraMap_smul, hs', hm]
  · refine le_inf (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rcases Submodule.mem_map.mp hx with ⟨s, hs, rfl⟩
      exact linearMap_mem_smul_top (Ideal.span {L}) (ι.restrictScalars R) hs
    · rcases Submodule.mem_map.mp hx with ⟨s, _, rfl⟩
      exact ⟨s, rfl⟩

/-- **Cuspidal eigenform congruence modulo `L`**: when `ι` is injective, `L` is `C`-regular, and
`ι f - E ∈ (L) • M` for a `χ`-eigenform `E`, the lifted cusp form `f` satisfies
`π_S t • f - χ t • f ∈ (L) • S` for all `t : T`. -/
theorem cuspForm_heckeCongruence_of_span_singleton {R T T_S S M C : Type*} [CommRing R]
    [CommRing T] [Algebra R T] [CommRing T_S] [Algebra R T_S] (π_S : T →ₐ[R] T_S)
    (χ : T →ₐ[R] R) [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]
    [Module T_S S] (hact : ∀ (t : T) (x : S), π_S t • x = t • x)
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M] [AddCommGroup C]
    [Module R C] [Module T C] [IsScalarTower R T C] (ι : S →ₗ[T] M) (hι : Function.Injective ι)
    (res : M →ₗ[T] C) (hex : Function.Exact ι res) {L : R} (hreg : IsSMulRegular C L) {E : M}
    (hE : ∀ t : T, t • E = χ t • E) {f : S}
    (hf : ι f - E ∈ Ideal.span {L} • (⊤ : Submodule R M)) (t : T) :
    π_S t • f - χ t • f ∈ Ideal.span {L} • (⊤ : Submodule R S) := by
  have hmem : (ι.restrictScalars R) (π_S t • f - χ t • f) ∈
      (Ideal.span {L} • (⊤ : Submodule R M)) ⊓ LinearMap.range (ι.restrictScalars R) := by
    refine ⟨?_, ⟨π_S t • f - χ t • f, rfl⟩⟩
    have heq : (ι.restrictScalars R) (π_S t • f - χ t • f) =
        t • (ι f - E) - χ t • (ι f - E) := by
      change ι (π_S t • f - χ t • f) = _
      rw [map_sub, hact t f, map_smul, ← algebraMap_smul T (χ t) f, map_smul,
        algebraMap_smul, smul_sub, smul_sub, hE t]
      abel
    rw [heq]
    have ht1 : t • (ι f - E) ∈ Ideal.span {L} • (⊤ : Submodule R M) := by
      obtain ⟨m, hm⟩ := exists_smul_eq_of_mem_span_singleton_smul_top hf
      rw [← hm, ← smul_comm]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
    have ht2 : χ t • (ι f - E) ∈ Ideal.span {L} • (⊤ : Submodule R M) :=
      Submodule.smul_mem _ (χ t) hf
    exact Submodule.sub_mem _ ht1 ht2
  rw [range_inter_span_singleton_smul_eq_map ι res hex hreg, Submodule.mem_map] at hmem
  rcases hmem with ⟨s, hs, hs_eq⟩
  have hseq : s = π_S t • f - χ t • f := hι hs_eq
  rwa [← hseq]

/-- **Ribet–Wiles–Skinner–Urban Cusp-Form Lifting Theorem**: if `0 → S →ι→ M →res→ C → 0` is an
exact sequence of `T`-modules, `T_S` acts on `S` compatibly along `π_S : T →ₐ[R] T_S`, `E ∈ M`
is a `χ`-eigenform with boundary vanishing modulo `J : Ideal R`, and `a₀ : M →ₗ[R] R` is primitive
modulo `J` at `E` (`IsUnit (Ideal.Quotient.mk J (a₀ E))`), then:
1. there exists a cusp form `f ∈ S` congruent to `E` modulo `J` with `a₀ (ι f) - a₀ E ∈ J` and
   `IsUnit (Ideal.Quotient.mk J (a₀ (ι f)))`;
2. `heckeCongruenceIdeal π_S χ ≤ J`. -/
theorem cuspFormLiftCongruence {R T T_S S M C : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [CommRing T_S] [Algebra R T_S] (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R)
    [AddCommGroup S] [Module T S] [Module T_S S]
    (hact : ∀ (t : T) (x : S), π_S t • x = t • x)
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M] [AddCommGroup C]
    [Module R C] [Module T C] [IsScalarTower R T C] (ι : S →ₗ[T] M) (res : M →ₗ[T] C)
    (hres : Function.Surjective res) (hex : Function.Exact ι res) {J : Ideal R} {E : M}
    (hE : ∀ t : T, t • E = χ t • E) (hresE : res E ∈ J • (⊤ : Submodule R C))
    (a₀ : M →ₗ[R] R) (ha₀ : IsUnit (Ideal.Quotient.mk J (a₀ E))) :
    (∃ f : S, ι f - E ∈ J • (⊤ : Submodule R M) ∧ a₀ (ι f) - a₀ E ∈ J ∧
        IsUnit (Ideal.Quotient.mk J (a₀ (ι f)))) ∧
      heckeCongruenceIdeal π_S χ ≤ J := by
  obtain ⟨f, hf_sub, hf_a₀⟩ := exists_cuspForm_a₀_congr ι res hres hex hresE a₀
  have hunit_f : IsUnit (Ideal.Quotient.mk J (a₀ (ι f))) := by
    have hq : Ideal.Quotient.mk J (a₀ (ι f)) = Ideal.Quotient.mk J (a₀ E) :=
      Ideal.Quotient.eq.mpr hf_a₀
    rwa [hq]
  refine ⟨⟨f, hf_sub, hf_a₀, hunit_f⟩, ?_⟩
  intro r hr
  obtain ⟨t, ht_ker, rfl⟩ := (mem_heckeCongruenceIdeal_iff π_S χ).mp hr
  have htf : t • (ι f) = 0 := by
    rw [← map_smul, ← hact t f, ht_ker, zero_smul, map_zero]
  have hmem_E : -(χ t • E) ∈ J • (⊤ : Submodule R M) := by
    have hdiff : -(χ t • E) = t • (ι f - E) := by
      rw [smul_sub, htf, zero_sub, hE t]
    rw [hdiff]
    let φt : M →ₗ[R] M := Algebra.lsmul R R M t
    change φt (ι f - E) ∈ J • (⊤ : Submodule R M)
    exact linearMap_mem_smul_top J φt hf_sub
  have ha₀_mem : -(χ t * a₀ E) ∈ J := by
    have h1 : a₀ (-(χ t • E)) = -(χ t * a₀ E) := by
      rw [map_neg, map_smul, smul_eq_mul]
    rw [← h1]
    have hmem := linearMap_mem_smul_top J a₀ hmem_E
    simpa [smul_eq_mul, Ideal.smul_top_eq_map] using hmem
  rw [← Ideal.Quotient.eq_zero_iff_mem] at ha₀_mem ⊢
  have hmul : Ideal.Quotient.mk J (χ t) * Ideal.Quotient.mk J (a₀ E) = 0 := by
    rw [← map_mul, ← neg_eq_zero, ← map_neg]
    exact ha₀_mem
  exact (IsUnit.mul_left_eq_zero ha₀).mp hmul

/-- Surjective `R`-algebra homomorphism `(T_S ⧸ cuspidalEisensteinIdeal π_S χ) →ₐ[R] (R ⧸ J)`
obtained by combining `eisensteinQuotientAlgEquiv` with `heckeCongruenceIdeal π_S χ ≤ J`. -/
noncomputable def cuspEisensteinQuotientSurj {R T T_S : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CommRing T_S] [Algebra R T_S] (π_S : T →ₐ[R] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[R] R) {J : Ideal R}
    (hle : heckeCongruenceIdeal π_S χ ≤ J) :
    (T_S ⧸ cuspidalEisensteinIdeal π_S χ) →ₐ[R] (R ⧸ J) :=
  (Ideal.Quotient.factorₐ R hle).comp (eisensteinQuotientAlgEquiv π_S hπ χ).toAlgHom

/-- Definitional expansion of `cuspEisensteinQuotientSurj`. -/
theorem cuspEisensteinQuotientSurj_def {R T T_S : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CommRing T_S] [Algebra R T_S] (π_S : T →ₐ[R] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[R] R) {J : Ideal R}
    (hle : heckeCongruenceIdeal π_S χ ≤ J) :
    cuspEisensteinQuotientSurj π_S hπ χ hle =
      (Ideal.Quotient.factorₐ R hle).comp (eisensteinQuotientAlgEquiv π_S hπ χ).toAlgHom := by
  rw [cuspEisensteinQuotientSurj]

/-- `cuspEisensteinQuotientSurj` is surjective. -/
theorem cuspEisensteinQuotientSurj_surjective {R T T_S : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CommRing T_S] [Algebra R T_S] (π_S : T →ₐ[R] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[R] R) {J : Ideal R}
    (hle : heckeCongruenceIdeal π_S χ ≤ J) :
    Function.Surjective (cuspEisensteinQuotientSurj π_S hπ χ hle) :=
  (Ideal.Quotient.factor_surjective hle).comp (eisensteinQuotientAlgEquiv π_S hπ χ).surjective

@[simp]
theorem cuspEisensteinQuotientSurj_mk {R T T_S : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CommRing T_S] [Algebra R T_S] (π_S : T →ₐ[R] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[R] R) {J : Ideal R}
    (hle : heckeCongruenceIdeal π_S χ ≤ J) (t : T) :
    cuspEisensteinQuotientSurj π_S hπ χ hle (Ideal.Quotient.mk _ (π_S t)) =
      Ideal.Quotient.mk J (χ t) := by
  rw [cuspEisensteinQuotientSurj, AlgHom.comp_apply]
  change Ideal.Quotient.factorₐ R hle
      (eisensteinQuotientAlgEquiv π_S hπ χ (Ideal.Quotient.mk _ (π_S t))) = _
  rw [eisensteinQuotientAlgEquiv_mk]
  rfl

end CuspFormLifting

/-! ### 2. Ordinary eigenvector lifting -/

section OrdinaryEigenvector

/-- **Ordinary eigenvector lift**: if `u E = α • E` with `IsUnit α`, then `E` is fixed by Hida's
algebraic ordinary projector (`adicOrdinaryProjector I u E = E`). -/
theorem adicOrdinaryProjector_eq_self_of_unit_smul {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsAdicComplete I M] (u : M →ₗ[R] M) {E : M} {α : R} (hα : IsUnit α)
    (huE : u E = α • E) :
    adicOrdinaryProjector I u E = E := by
  rw [← sub_eq_zero, ← Submodule.mem_bot R, ← (inferInstance : IsHausdorff I M).iInf_pow_smul,
    Submodule.mem_iInf]
  intro n
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
    mkQ_adicOrdinaryProjector, sub_eq_zero]
  have _ := finite_quotient_pow_smul_top I M n
  have hpow : ∀ k : ℕ, (u ^ k) E = α ^ k • E := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change u ((u ^ k) E) = _
      rw [ih, map_smul, huE, smul_smul, ← pow_succ]
  set c := Nat.card (M ⧸ (I ^ n • (⊤ : Submodule R M)))
  let mulα : (M ⧸ (I ^ n • (⊤ : Submodule R M))) → (M ⧸ (I ^ n • (⊤ : Submodule R M))) :=
    fun q ↦ α • q
  have hmulα_pow : ∀ k : ℕ, (mulα^[k]) ((I ^ n • (⊤ : Submodule R M)).mkQ E) =
      (I ^ n • (⊤ : Submodule R M)).mkQ (α ^ k • E) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
      change α • (I ^ n • (⊤ : Submodule R M)).mkQ (α ^ k • E) = _
      rw [← map_smul]
  rcases hα with ⟨uα, rfl⟩
  have hrange : ∀ m : ℕ, ∃ y : M ⧸ (I ^ n • (⊤ : Submodule R M)),
      (mulα^[m]) y = (I ^ n • (⊤ : Submodule R M)).mkQ E := fun m ↦ by
    refine ⟨((uα⁻¹ : Rˣ) : R) ^ m • (I ^ n • (⊤ : Submodule R M)).mkQ E, ?_⟩
    have hiter : ∀ (k : ℕ) (q : M ⧸ (I ^ n • (⊤ : Submodule R M))),
        (mulα^[k]) q = (uα : R) ^ k • q := fun k q ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ']
        change (uα : R) • ((uα : R) ^ k • q) = _
        rw [smul_smul]
    rw [hiter m, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]
  rw [hpow (Nat.factorial c), ← hmulα_pow (Nat.factorial c)]
  exact iterate_factorial_eq_self_of_mem_range_pow mulα hrange

/-- Membership formulation of `adicOrdinaryProjector_eq_self_of_unit_smul`. -/
theorem mem_adicOrdinarySubmodule_of_unit_smul {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsAdicComplete I M] (u : M →ₗ[R] M) {E : M} {α : R} (hα : IsUnit α)
    (huE : u E = α • E) :
    E ∈ adicOrdinarySubmodule I u :=
  (mem_adicOrdinarySubmodule_iff I u).mpr
    (adicOrdinaryProjector_eq_self_of_unit_smul I u hα huE)

/-- `adicOrdinaryHeckeSubmodule` formulation of `adicOrdinaryProjector_eq_self_of_unit_smul`. -/
theorem mem_adicOrdinaryHeckeSubmodule_of_unit_smul {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] {T M : Type*} [CommRing T] [Algebra R T] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [IsAdicComplete I M] [Module T M] [IsScalarTower R T M]
    (u : M →ₗ[R] M) (hu : ∀ (t : T) (x : M), t • u x = u (t • x)) {E : M} {α : R}
    (hα : IsUnit α) (huE : u E = α • E) :
    E ∈ adicOrdinaryHeckeSubmodule I u hu :=
  (mem_adicOrdinaryHeckeSubmodule_iff I u hu).mpr
    (adicOrdinaryProjector_eq_self_of_unit_smul I u hα huE)

end OrdinaryEigenvector

/-! ### 3. Skinner–Urban Proposition 12.4: height-one length and `char_A(T_S / I_S)` -/

section HeightOneCongruence

/-- Under surjective `π_S : T →ₐ[A] T_S`, contracting `cuspidalEisensteinIdeal π_S χ` to `A`
equals `heckeCongruenceIdeal π_S χ`. -/
theorem comap_cuspidalEisensteinIdeal_eq_heckeCongruenceIdeal {A T T_S : Type*} [CommRing A]
    [CommRing T] [Algebra A T] [CommRing T_S] [Algebra A T_S] (π_S : T →ₐ[A] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[A] A) :
    (cuspidalEisensteinIdeal π_S χ).comap (algebraMap A T_S) = heckeCongruenceIdeal π_S χ := by
  ext a
  rw [Ideal.mem_comap, mem_cuspidalEisensteinIdeal_iff π_S hπ χ, mem_heckeCongruenceIdeal_iff]
  constructor
  · rintro ⟨t, hχt, hπt⟩
    refine ⟨algebraMap A T a - t, ?_, ?_⟩
    · rw [map_sub, π_S.commutes a, hπt, sub_self]
    · rw [map_sub, χ.commutes a, hχt, Algebra.algebraMap_self, RingHom.id_apply, sub_zero]
  · rintro ⟨t, hπt, hχt⟩
    refine ⟨algebraMap A T a - t, ?_, ?_⟩
    · rw [map_sub, χ.commutes a, hχt, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    · rw [map_sub, π_S.commutes a, hπt, sub_zero]

/-- `T_S ⧸ cuspidalEisensteinIdeal π_S χ` is cyclic (hence finitely generated) over `A`. -/
theorem moduleFinite_cuspidalEisensteinQuotient {A T T_S : Type*} [CommRing A] [CommRing T]
    [Algebra A T] [CommRing T_S] [Algebra A T_S] (π_S : T →ₐ[A] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[A] A) :
    Module.Finite A (T_S ⧸ cuspidalEisensteinIdeal π_S χ) := by
  refine Module.Finite.of_surjective
    ((eisensteinQuotientAlgEquiv π_S hπ χ).toLinearEquiv.symm.toLinearMap.comp
      ((heckeCongruenceIdeal π_S χ).mkQ : A →ₗ[A] (A ⧸ heckeCongruenceIdeal π_S χ))) ?_
  exact (eisensteinQuotientAlgEquiv π_S hπ χ).toLinearEquiv.symm.surjective.comp
    (Submodule.mkQ_surjective _)

/-- Whenever `∃ t : T, π_S t = 0 ∧ χ t ≠ 0` over a domain `A`, `T_S ⧸ cuspidalEisensteinIdeal π_S χ`
is `A`-torsion. -/
theorem isTorsion_cuspidalEisensteinQuotient_of_exists_ker_ne_zero {A T T_S : Type*} [CommRing A]
    [IsDomain A] [CommRing T] [Algebra A T] [CommRing T_S] [Algebra A T_S] (π_S : T →ₐ[A] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[A] A)
    (hnt : ∃ t : T, π_S t = 0 ∧ χ t ≠ 0) :
    Module.IsTorsion A (T_S ⧸ cuspidalEisensteinIdeal π_S χ) := by
  obtain ⟨t₀, hπt₀, hχt₀⟩ := hnt
  have hr : χ t₀ ∈ heckeCongruenceIdeal π_S χ :=
    (mem_heckeCongruenceIdeal_iff π_S χ).mpr ⟨t₀, hπt₀, rfl⟩
  intro x
  refine ⟨⟨χ t₀, mem_nonZeroDivisors_of_ne_zero hχt₀⟩, ?_⟩
  rw [Submonoid.smul_def]
  apply (eisensteinQuotientAlgEquiv π_S hπ χ).injective
  rw [map_smul, map_zero]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eisensteinQuotientAlgEquiv π_S hπ χ x)
  rw [← ha, Algebra.smul_def]
  change Ideal.Quotient.mk (heckeCongruenceIdeal π_S χ) (χ t₀) *
    Ideal.Quotient.mk (heckeCongruenceIdeal π_S χ) a = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact (heckeCongruenceIdeal π_S χ).mul_mem_right a hr

/-- For a prime `P : Ideal A` whose localization `A_P` is a DVR,
`ord_P(I) ≤ length_{A_P}((A / I)_P)` for every ideal `I : Ideal A`. -/
theorem le_length_localizedModule_quotient_of_le_heightOneIdealOrder {A : Type*} [CommRing A]
    (P : Ideal A) [P.IsPrime] [IsDomain (Localization.AtPrime P)]
    [IsDiscreteValuationRing (Localization.AtPrime P)] (E_A : Ideal A) :
    TauCeti.Iwasawa.heightOneIdealOrder P E_A ≤
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (A ⧸ E_A)) := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
  rw [TauCeti.Iwasawa.le_heightOneIdealOrder_iff] at hm
  let A_P := Localization.AtPrime P
  let M_m := IsLocalRing.maximalIdeal A_P ^ m
  let φ : A →ₗ[A] (A_P ⧸ M_m) :=
    { toFun := fun a ↦ Ideal.Quotient.mk M_m (algebraMap A A_P a)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, map_mul, Algebra.smul_def]
        rfl }
  have hE_le : E_A ≤ LinearMap.ker φ := by
    intro a ha
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk M_m (algebraMap A A_P a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hm (Ideal.mem_map_of_mem _ ha)
  let ψ : (A ⧸ E_A) →ₗ[A] (A_P ⧸ M_m) := Submodule.liftQ E_A φ hE_le
  have hunit : ∀ s : P.primeCompl, IsUnit (algebraMap A (Module.End A (A_P ⧸ M_m)) s.1) := by
    intro s
    have hmap : algebraMap A (Module.End A (A_P ⧸ M_m)) s.1 =
        Algebra.lsmul A A (A_P ⧸ M_m) (algebraMap A A_P s.1) := by
      ext z
      change (s : A) • z = algebraMap A A_P (s : A) • z
      rw [algebraMap_smul]
    rw [hmap]
    exact (IsLocalization.map_units A_P s).map (Algebra.lsmul A A (A_P ⧸ M_m)).toMonoidHom
  let ψ_P_A : LocalizedModule P.primeCompl (A ⧸ E_A) →ₗ[A] (A_P ⧸ M_m) :=
    IsLocalizedModule.lift P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl (A ⧸ E_A)) ψ hunit
  let ψ_P : LocalizedModule P.primeCompl (A ⧸ E_A) →ₗ[A_P] (A_P ⧸ M_m) :=
    ψ_P_A.extendScalarsOfIsLocalization P.primeCompl A_P
  have hsurj : Function.Surjective ψ_P := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    refine ⟨LocalizedModule.mk (Ideal.Quotient.mk E_A a) s, ?_⟩
    change ψ_P_A (LocalizedModule.mk (Ideal.Quotient.mk E_A a) s) = _
    have hmkeq : (s : A) • LocalizedModule.mk (Ideal.Quotient.mk E_A a) s =
        LocalizedModule.mkLinearMap P.primeCompl (A ⧸ E_A) (Ideal.Quotient.mk E_A a) := by
      rw [LocalizedModule.smul'_mk]
      exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def, smul_comm]⟩
    have h1 : (s : A) • ψ_P_A (LocalizedModule.mk (Ideal.Quotient.mk E_A a) s) =
        ψ (Ideal.Quotient.mk E_A a) := by
      rw [← ψ_P_A.map_smul, hmkeq]
      exact IsLocalizedModule.lift_apply P.primeCompl
        (LocalizedModule.mkLinearMap P.primeCompl (A ⧸ E_A)) ψ hunit _
    have h2 : (s : A) • Ideal.Quotient.mk M_m (IsLocalization.mk' A_P a s) =
        ψ (Ideal.Quotient.mk E_A a) := by
      rw [← algebraMap_smul A_P (s : A), Algebra.smul_def]
      change Ideal.Quotient.mk M_m (algebraMap A A_P (s : A)) *
        Ideal.Quotient.mk M_m (IsLocalization.mk' A_P a s) = _
      rw [← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
      rfl
    let u := (IsLocalization.map_units A_P s).unit
    have hsmul : ((u⁻¹ : A_Pˣ) : A_P) •
        ((s : A) • ψ_P_A (LocalizedModule.mk (Ideal.Quotient.mk E_A a) s)) =
        ((u⁻¹ : A_Pˣ) : A_P) • ((s : A) • Ideal.Quotient.mk M_m (IsLocalization.mk' A_P a s)) :=
      congrArg ((((u⁻¹ : A_Pˣ) : A_P) • ·)) (h1.trans h2.symm)
    rw [← algebraMap_smul A_P (s : A), ← algebraMap_smul A_P (s : A), smul_smul, smul_smul]
      at hsmul
    have hu_eq : ((u⁻¹ : A_Pˣ) : A_P) * algebraMap A A_P (s : A) = 1 := u.inv_mul
    rw [hu_eq, one_smul, one_smul] at hsmul
    exact hsmul
  have hlen := Module.length_le_of_surjective ψ_P hsurj
  rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal A_P m] at hlen
  exact hlen

/-- **Skinner–Urban Proposition 12.4 (height-one local length bound)**:
Over a Noetherian integrally closed domain `A`, for an exact sequence
`0 → S →ι→ M →res→ C → 0` of `T`-modules, surjective `π_S : T →ₐ[A] T_S` acting on `S`
compatibly, a `χ`-eigenform `E ∈ M`, a boundary divisor `L_Eis : A` with
`res E ∈ (L_Eis) • ⊤_C`, and a height-one prime `P` admitting an `A`-linear functional
`l : M →ₗ[A] A_P` with `l E ∉ m_P`, we have
`ord_P(L_Eis) ≤ length_{A_P}((T_S ⧸ cuspidalEisensteinIdeal π_S χ)_P)`. -/
theorem heightOneLength_cuspidalEisenstein_ge {A T T_S S M C : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [CommRing T] [Algebra A T] [CommRing T_S]
    [Algebra A T_S] (π_S : T →ₐ[A] T_S) (hπ : Function.Surjective π_S) (χ : T →ₐ[A] A)
    [AddCommGroup S] [Module T S] [Module T_S S]
    (hact : ∀ (t : T) (x : S), π_S t • x = t • x)
    [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M] [AddCommGroup C]
    [Module A C] [Module T C] [IsScalarTower A T C] (ι : S →ₗ[T] M) (res : M →ₗ[T] C)
    (hres : Function.Surjective res) (hex : Function.Exact ι res) {L_Eis : A} {E : M}
    (hE : ∀ t : T, t • E = χ t • E)
    (hresE : res E ∈ Ideal.span {L_Eis} • (⊤ : Submodule A C)) (P : Ideal A) [P.IsPrime]
    (hP_ht : P.height = 1) (l : M →ₗ[A] Localization.AtPrime P)
    (hlE : l E ∉ IsLocalRing.maximalIdeal (Localization.AtPrime P)) :
    TauCeti.Iwasawa.heightOneOrder P L_Eis ≤
      Module.length (Localization.AtPrime P)
        (LocalizedModule P.primeCompl (T_S ⧸ cuspidalEisensteinIdeal π_S χ)) := by
  have hdvr : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hP_ht _
  obtain ⟨f, e', hmem⟩ := exists_cuspForm_sub_eq_neg_smul_of_mem_span_singleton ι res hres hex hresE
  have hord : TauCeti.Iwasawa.heightOneOrder P L_Eis ≤
      TauCeti.Iwasawa.heightOneIdealOrder P (heckeCongruenceIdeal π_S χ) := by
    refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
    rcases m with _ | m
    · exact zero_le
    · rw [TauCeti.Iwasawa.le_heightOneOrder_iff] at hm
      rw [TauCeti.Iwasawa.le_heightOneIdealOrder_iff, Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap]
      obtain ⟨t, ht_ker, rfl⟩ := (mem_heckeCongruenceIdeal_iff π_S χ).mp hr
      have htf : t • (ι f) = 0 := by
        rw [← map_smul, ← hact t f, ht_ker, zero_smul, map_zero]
      have hre_eq : χ t • E = L_Eis • (t • e') := by
        have h1 : t • (E - L_Eis • e') = t • ι f := congrArg (t • ·) hmem
        rw [htf, smul_sub, hE t, ← algebraMap_smul T L_Eis e',
          smul_comm t (algebraMap A T L_Eis) e',
          algebraMap_smul, sub_eq_zero] at h1
        exact h1
      have hl_mem : l E * algebraMap A (Localization.AtPrime P) (χ t) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ (m + 1) := by
        rw [mul_comm, ← Algebra.smul_def, ← l.map_smul, hre_eq, l.map_smul, Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ hm
      exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalRing.notMem_maximalIdeal.mp hlE)).mp hl_mem
  have hlen_A := @le_length_localizedModule_quotient_of_le_heightOneIdealOrder A _ P _ _ hdvr
    (heckeCongruenceIdeal π_S χ)
  let eq_loc :
      LocalizedModule P.primeCompl (T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≃ₗ[Localization.AtPrime P]
        LocalizedModule P.primeCompl (A ⧸ heckeCongruenceIdeal π_S χ) :=
    LinearEquiv.ofBijective
      (LocalizedModule.map P.primeCompl
        (eisensteinQuotientAlgEquiv π_S hπ χ).toLinearEquiv.toLinearMap)
      ⟨IsLocalizedModule.map_injective P.primeCompl _ _ _
          (eisensteinQuotientAlgEquiv π_S hπ χ).toLinearEquiv.injective,
       IsLocalizedModule.map_surjective P.primeCompl _ _ _
          (eisensteinQuotientAlgEquiv π_S hπ χ).toLinearEquiv.surjective⟩
  have hlen_eq : Module.length (Localization.AtPrime P)
        (LocalizedModule P.primeCompl (T_S ⧸ cuspidalEisensteinIdeal π_S χ)) =
      Module.length (Localization.AtPrime P)
        (LocalizedModule P.primeCompl (A ⧸ heckeCongruenceIdeal π_S χ)) :=
    LinearMap.length_eq_of_bijective eq_loc.toLinearMap eq_loc.bijective
  exact hord.trans (hlen_A.trans hlen_eq.symm.le)

/-- **Skinner–Urban Proposition 12.4 (global characteristic-ideal divisibility)**:
Over a Noetherian UFD `A`, if `L_Eis ≠ 0`, `∃ t : T, π_S t = 0 ∧ χ t ≠ 0` (making `T_S ⧸ I_S`
`A`-torsion), `res E ∈ (L_Eis) • ⊤_C`, and every height-one prime `𝔭` containing `L_Eis` admits
an `A`-linear functional `l : M →ₗ[A] A_𝔭` non-vanishing modulo `m_𝔭` at `E`, then
`char_A(T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≤ Ideal.span {L_Eis}`. -/
theorem charIdeal_cuspidalEisenstein_le {A T T_S S M C : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    [CommRing T] [Algebra A T] [CommRing T_S] [Algebra A T_S] (π_S : T →ₐ[A] T_S)
    (hπ : Function.Surjective π_S) (χ : T →ₐ[A] A) [AddCommGroup S] [Module T S] [Module T_S S]
    (hact : ∀ (t : T) (x : S), π_S t • x = t • x) [AddCommGroup M] [Module A M] [Module T M]
    [IsScalarTower A T M] [AddCommGroup C] [Module A C] [Module T C] [IsScalarTower A T C]
    (ι : S →ₗ[T] M) (res : M →ₗ[T] C) (hres : Function.Surjective res)
    (hex : Function.Exact ι res) {L_Eis : A} (hL : L_Eis ≠ 0) {E : M}
    (hE : ∀ t : T, t • E = χ t • E) (hresE : res E ∈ Ideal.span {L_Eis} • (⊤ : Submodule A C))
    (hnt : ∃ t : T, π_S t = 0 ∧ χ t ≠ 0)
    (hcoprime : ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      ∃ l : M →ₗ[A] Localization.AtPrime 𝔭.asIdeal,
        l E ∉ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭.asIdeal)) :
    TauCeti.Iwasawa.charIdeal A (T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≤ Ideal.span {L_Eis} := by
  have hfin : Module.Finite A (T_S ⧸ cuspidalEisensteinIdeal π_S χ) :=
    moduleFinite_cuspidalEisensteinQuotient π_S hπ χ
  have htor : Module.IsTorsion A (T_S ⧸ cuspidalEisensteinIdeal π_S χ) :=
    isTorsion_cuspidalEisensteinQuotient_of_exists_ker_ne_zero π_S hπ χ hnt
  rw [@TauCeti.Iwasawa.charIdeal_le_span_singleton_iff_length A _ _ _ _
    (T_S ⧸ cuspidalEisensteinIdeal π_S χ) _ _ hfin htor L_Eis hL]
  intro 𝔭 h𝔭
  by_cases hmem : L_Eis ∈ 𝔭.asIdeal
  · obtain ⟨l, hlE⟩ := hcoprime 𝔭 h𝔭 hmem
    exact heightOneLength_cuspidalEisenstein_ge π_S hπ χ hact ι res hres hex hE hresE
      𝔭.asIdeal h𝔭 l hlE
  · have hzero : TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis = 0 :=
      (TauCeti.Iwasawa.heightOneOrder_eq_zero_iff 𝔭.asIdeal L_Eis).mpr hmem
    rw [hzero]
    exact zero_le

/-- **Primitive coefficient ideal** $C_0(E) \trianglelefteq A$ generated by all $A$-linear
evaluations $l(E)$ as $l$ ranges over $\mathrm{Hom}_A(M, A)$. -/
def primitiveCoeffIdeal (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] (E : M) :
    Ideal A :=
  Ideal.span (Set.range fun l : M →ₗ[A] A ↦ l E)

/-- Definitional expansion of `primitiveCoeffIdeal`. -/
theorem primitiveCoeffIdeal_def (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    (E : M) :
    primitiveCoeffIdeal A M E = Ideal.span (Set.range fun l : M →ₗ[A] A ↦ l E) := by
  rw [primitiveCoeffIdeal]

/-- Every $A$-linear evaluation `l E` belongs to `primitiveCoeffIdeal A M E`. -/
theorem eval_mem_primitiveCoeffIdeal {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (l : M →ₗ[A] A) (E : M) :
    l E ∈ primitiveCoeffIdeal A M E := by
  rw [primitiveCoeffIdeal_def]
  exact Ideal.subset_span ⟨l, rfl⟩

/-- **Skinner–Urban Proposition 12.4 via `primitiveCoeffIdeal`**: if `C₀(E)` is not contained in
any height-one prime containing `L_Eis`, then
`char_A(T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≤ Ideal.span {L_Eis}`. -/
theorem charIdeal_cuspidalEisenstein_le_of_primitiveCoeffIdeal {A T T_S S M C : Type*}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    [CommRing T] [Algebra A T] [CommRing T_S] [Algebra A T_S]
    (π_S : T →ₐ[A] T_S) (hπ : Function.Surjective π_S) (χ : T →ₐ[A] A) [AddCommGroup S]
    [Module T S] [Module T_S S] (hact : ∀ (t : T) (x : S), π_S t • x = t • x)
    [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M] [AddCommGroup C]
    [Module A C] [Module T C] [IsScalarTower A T C] (ι : S →ₗ[T] M) (res : M →ₗ[T] C)
    (hres : Function.Surjective res) (hex : Function.Exact ι res) {L_Eis : A} (hL : L_Eis ≠ 0)
    {E : M} (hE : ∀ t : T, t • E = χ t • E)
    (hresE : res E ∈ Ideal.span {L_Eis} • (⊤ : Submodule A C))
    (hnt : ∃ t : T, π_S t = 0 ∧ χ t ≠ 0)
    (hprim : ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      ¬ primitiveCoeffIdeal A M E ≤ 𝔭.asIdeal) :
    TauCeti.Iwasawa.charIdeal A (T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≤ Ideal.span {L_Eis} := by
  refine charIdeal_cuspidalEisenstein_le π_S hπ χ hact ι res hres hex hL hE hresE hnt
    fun 𝔭 h𝔭 hmem ↦ ?_
  have hnot := hprim 𝔭 h𝔭 hmem
  rw [primitiveCoeffIdeal_def, Ideal.span_le] at hnot
  obtain ⟨r, ⟨l, rfl⟩, hl⟩ := Set.not_subset.mp hnot
  have hl' : l E ∈ 𝔭.asIdeal.primeCompl := hl
  refine ⟨(Algebra.linearMap A (Localization.AtPrime 𝔭.asIdeal)).comp l, ?_⟩
  exact IsLocalRing.notMem_maximalIdeal.mpr
    (IsLocalization.map_units (Localization.AtPrime 𝔭.asIdeal) ⟨l E, hl'⟩)

/-- Coprime-ideal version of `charIdeal_cuspidalEisenstein_le_of_primitiveCoeffIdeal`: if
`IsCoprime (primitiveCoeffIdeal A M E) (Ideal.span {L_Eis})`, then
`char_A(T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≤ Ideal.span {L_Eis}`. -/
theorem charIdeal_cuspidalEisenstein_le_of_isCoprime_primitiveCoeffIdeal {A T T_S S M C : Type*}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    [CommRing T] [Algebra A T] [CommRing T_S] [Algebra A T_S]
    (π_S : T →ₐ[A] T_S) (hπ : Function.Surjective π_S) (χ : T →ₐ[A] A) [AddCommGroup S]
    [Module T S] [Module T_S S] (hact : ∀ (t : T) (x : S), π_S t • x = t • x)
    [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M] [AddCommGroup C]
    [Module A C] [Module T C] [IsScalarTower A T C] (ι : S →ₗ[T] M) (res : M →ₗ[T] C)
    (hres : Function.Surjective res) (hex : Function.Exact ι res) {L_Eis : A} (hL : L_Eis ≠ 0)
    {E : M} (hE : ∀ t : T, t • E = χ t • E)
    (hresE : res E ∈ Ideal.span {L_Eis} • (⊤ : Submodule A C))
    (hnt : ∃ t : T, π_S t = 0 ∧ χ t ≠ 0)
    (hcop : IsCoprime (primitiveCoeffIdeal A M E) (Ideal.span {L_Eis})) :
    TauCeti.Iwasawa.charIdeal A (T_S ⧸ cuspidalEisensteinIdeal π_S χ) ≤ Ideal.span {L_Eis} := by
  refine charIdeal_cuspidalEisenstein_le_of_primitiveCoeffIdeal π_S hπ χ hact ι res hres hex hL hE
    hresE hnt fun 𝔭 _ hmem hle ↦ ?_
  have hsup : primitiveCoeffIdeal A M E ⊔ Ideal.span {L_Eis} ≤ 𝔭.asIdeal :=
    sup_le hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  rw [Ideal.isCoprime_iff_sup_eq.mp hcop] at hsup
  exact 𝔭.isPrime.ne_top (top_le_iff.mp hsup)

end HeightOneCongruence

/-! ### 4. Concrete `[Nontrivial]` cusp-form lifting witness over `ℤ` -/

section Witness

private def localizationEvalMap {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    {M : Type*} [AddCommGroup M] [Module A M] (a₀ : M →ₗ[A] A) :
    M →ₗ[A] Localization.AtPrime P :=
  (Algebra.linearMap A (Localization.AtPrime P)).comp a₀

/-- **Non-vacuity witness for cusp-form lifting and height-one Eisenstein divisibility**:
for every prime `p`, on `M = intCongruenceSubmodule p ⊆ ℤ × ℤ` acted upon by
`T = intCongruenceFiberSubring p`, with boundary `res(x, y) = x` onto `C = ℤ` (`χ((a, b)) = a`),
cuspidal kernel `S = ker(res)` (`π_S((a, b)) = b`), eigenform `E = (p, 0) ∈ M`, and primitive
functional `a₀(x, y) = (x - y) / p`:
1. `0 → S → M → C → 0` is exact, `res E = p ∈ (p) • C`, and `a₀ E = 1`;
2. `cuspFormLiftCongruence` gives `heckeCongruenceIdeal π_S χ ≤ Ideal.span {p}`;
3. `charIdeal_cuspidalEisenstein_le` gives `char_ℤ(ℤ ⧸ cuspidalEisensteinIdeal π_S χ) ≤ (p)`. -/
theorem cuspFormLift_int_witness (p : ℕ) [Fact p.Prime] :
    let T := intCongruenceFiberSubring (p : ℤ)
    let π_S : T →ₐ[ℤ] ℤ := { toRingHom := (RingHom.snd ℤ ℤ).comp T.subtype, commutes' :=
      fun _ ↦ rfl }
    let χ : T →ₐ[ℤ] ℤ := { toRingHom := (RingHom.fst ℤ ℤ).comp T.subtype, commutes' := fun _ ↦ rfl }
    Nontrivial (ℤ ⧸ cuspidalEisensteinIdeal π_S χ) ∧
      heckeCongruenceIdeal π_S χ ≤ Ideal.span {(p : ℤ)} ∧
      TauCeti.Iwasawa.charIdeal ℤ (ℤ ⧸ cuspidalEisensteinIdeal π_S χ) ≤ Ideal.span {(p : ℤ)} := by
  dsimp only
  let T := intCongruenceFiberSubring (p : ℤ)
  let π_S : T →ₐ[ℤ] ℤ := { toRingHom := (RingHom.snd ℤ ℤ).comp T.subtype, commutes' := fun _ ↦ rfl }
  let χ : T →ₐ[ℤ] ℤ := { toRingHom := (RingHom.fst ℤ ℤ).comp T.subtype, commutes' := fun _ ↦ rfl }
  let M := intCongruenceSubmodule (p : ℤ)
  have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℤ) ≠ 0 := hp_pos.ne'
  let instTM : Module T M :=
    { smul := fun t m ↦ ⟨(t.1.1 * m.1.1, t.1.2 * m.1.2),
        (mem_intCongruenceSubmodule_iff _).mpr (by
          rcases (mem_intCongruenceFiberSubring_iff _).mp t.2 with ⟨u, hu⟩
          rcases (mem_intCongruenceSubmodule_iff _).mp m.2 with ⟨v, hv⟩
          exact ⟨t.1.1 * v + u * m.1.2, by dsimp; linear_combination t.1.1 * hv + m.1.2 * hu⟩)⟩
      one_smul := fun m ↦ Subtype.ext (Prod.ext (one_mul _) (one_mul _))
      mul_smul := fun s t m ↦ Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
      smul_zero := fun t ↦ Subtype.ext (Prod.ext (mul_zero _) (mul_zero _))
      smul_add := fun t a b ↦ Subtype.ext (Prod.ext (mul_add _ _ _) (mul_add _ _ _))
      add_smul := fun s t m ↦ Subtype.ext (Prod.ext (add_mul _ _ _) (add_mul _ _ _))
      zero_smul := fun m ↦ Subtype.ext (Prod.ext (zero_mul _) (zero_mul _)) }
  have htowerM : @IsScalarTower ℤ T M _ instTM.toSMul _ :=
    ⟨fun r t m ↦ Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))⟩
  let instTC : Module T ℤ := Module.compHom ℤ χ.toRingHom
  have htowerC : @IsScalarTower ℤ T ℤ _ instTC.toSMul _ :=
    ⟨fun r t z ↦ by
      change (χ ((r : ℤ) • t) * z) = r * (χ t * z)
      rw [map_smul, smul_eq_mul, mul_assoc]⟩
  let res : @LinearMap T T _ _ (RingHom.id T) M ℤ _ _ instTM instTC :=
    { toFun := fun m ↦ m.1.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres : Function.Surjective res := fun c ↦
    ⟨⟨(c, c), (mem_intCongruenceSubmodule_iff _).mpr ⟨0, by dsimp; ring⟩⟩, rfl⟩
  let S_sub : @Submodule T M _ _ instTM :=
    { carrier := {m : M | m.1.1 = 0}
      add_mem' := fun {a b} ha hb ↦ by change a.1.1 + b.1.1 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun t {a} ha ↦ by change t.1.1 * a.1.1 = 0; rw [ha, mul_zero] }
  let instTS : Module T S_sub := @Submodule.module T M _ _ instTM S_sub
  let instZS : Module ℤ S_sub := @Submodule.module ℤ M _ _ inferInstance (S_sub.restrictScalars ℤ)
  let ι : @LinearMap T T _ _ (RingHom.id T) S_sub M _ _ instTS instTM :=
    @Submodule.subtype T M _ _ instTM S_sub
  have hex : Function.Exact ι res := fun m ↦
    ⟨fun hm ↦ ⟨⟨m, hm⟩, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.2⟩
  let instT_S_S : Module ℤ S_sub := instZS
  have hact : ∀ (t : T) (x : S_sub),
      @SMul.smul ℤ S_sub instT_S_S.toSMul (π_S t) x = @SMul.smul T S_sub instTS.toSMul t x := by
    intro t x
    have hx0 : x.1.1.1 = 0 := x.2
    apply Subtype.ext
    apply Subtype.ext
    ext
    · change π_S t * x.1.1.1 = t.1.1 * x.1.1.1
      rw [hx0, mul_zero, mul_zero]
    · rfl
  let E : M := ⟨((p : ℤ), 0), (mem_intCongruenceSubmodule_iff _).mpr ⟨1, by dsimp; ring⟩⟩
  have hE : ∀ t : T, @SMul.smul T M instTM.toSMul t E = χ t • E := fun t ↦
    Subtype.ext (Prod.ext rfl (by change t.1.2 * 0 = t.1.1 * 0; ring))
  have hresE : res E ∈ Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ ℤ) := by
    rw [Submodule.ideal_span_singleton_smul]
    exact Submodule.mem_map.mpr ⟨1, trivial, mul_one (p : ℤ)⟩
  let a₀ : M →ₗ[ℤ] ℤ :=
    { toFun := fun m ↦ (m.1.1 - m.1.2) / (p : ℤ)
      map_add' := fun a b ↦ by
        rcases (mem_intCongruenceSubmodule_iff _).mp a.2 with ⟨u, hu⟩
        rcases (mem_intCongruenceSubmodule_iff _).mp b.2 with ⟨v, hv⟩
        dsimp at hu hv ⊢
        rw [show (a.1.1 + b.1.1 - (a.1.2 + b.1.2)) = (p : ℤ) * (u + v) by
          linear_combination hu + hv, hu, hv]
        rw [Int.mul_ediv_cancel_left _ hp_ne, Int.mul_ediv_cancel_left _ hp_ne,
          Int.mul_ediv_cancel_left _ hp_ne]
      map_smul' := fun r a ↦ by
        rcases (mem_intCongruenceSubmodule_iff _).mp a.2 with ⟨u, hu⟩
        dsimp at hu ⊢
        rw [show r * a.1.1 - r * a.1.2 = (p : ℤ) * (r * u) by linear_combination r * hu, hu]
        rw [Int.mul_ediv_cancel_left _ hp_ne, Int.mul_ediv_cancel_left _ hp_ne] }
  have ha₀E : a₀ E = 1 := by
    change ((p : ℤ) - 0) / (p : ℤ) = 1
    rw [sub_zero, Int.ediv_self hp_ne]
  have hunitE : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) (a₀ E)) := by
    rw [ha₀E, map_one]
    exact isUnit_one
  have hπ_surj : Function.Surjective π_S := fun a ↦
    ⟨⟨(a, a), (mem_intCongruenceFiberSubring_iff _).mpr ⟨0, by dsimp; ring⟩⟩, rfl⟩
  have hlift := @cuspFormLiftCongruence ℤ T ℤ S_sub M ℤ _ _ _ _ _ π_S χ
    _ instTS instT_S_S hact _ _ instTM htowerM _ _ instTC htowerC
    ι res hres hex (Ideal.span {(p : ℤ)}) E hE hresE a₀ hunitE
  have hI_eis : cuspidalEisensteinIdeal π_S χ = Ideal.span {(p : ℤ)} := by
    ext a
    rw [mem_cuspidalEisensteinIdeal_iff π_S hπ_surj χ, Ideal.mem_span_singleton]
    refine ⟨fun ⟨⟨⟨x, y⟩, hmem⟩, hx, hy⟩ ↦ ?_,
      fun ha ↦ ⟨⟨(0, a), (mem_intCongruenceFiberSubring_iff _).mpr ⟨-(a / p), by
        dsimp
        rw [mul_neg, Int.mul_ediv_cancel' ha, zero_sub]⟩⟩, rfl, rfl⟩⟩
    rcases (mem_intCongruenceFiberSubring_iff _).mp hmem with ⟨u, hu⟩
    change x = 0 at hx
    change y = a at hy
    subst hx hy
    exact ⟨-u, by dsimp at hu; linear_combination -hu⟩
  have hnt_zmod : Nontrivial (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit
        (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop)))
  have hnt_eis : Nontrivial (ℤ ⧸ cuspidalEisensteinIdeal π_S χ) :=
    @Equiv.nontrivial _ _ (Ideal.quotEquivOfEq hI_eis).toEquiv hnt_zmod
  have hker_nz : ∃ t : T, π_S t = 0 ∧ χ t ≠ 0 :=
    ⟨⟨((p : ℤ), 0), (mem_intCongruenceFiberSubring_iff _).mpr ⟨1, by dsimp; ring⟩⟩, rfl, hp_ne⟩
  have hchar := @charIdeal_cuspidalEisenstein_le ℤ T ℤ S_sub M ℤ _ _ _ _ _ _ _ _
    π_S hπ_surj χ _ instTS instT_S_S hact _ _ instTM htowerM _ _ instTC htowerC
    ι res hres hex (p : ℤ) hp_ne E hE hresE hker_nz fun 𝔭 _ _ ↦ by
      refine ⟨localizationEvalMap 𝔭.asIdeal a₀, fun hmem ↦ ?_⟩
      have hlE : localizationEvalMap 𝔭.asIdeal a₀ E = 1 := by
        change algebraMap ℤ (Localization.AtPrime 𝔭.asIdeal) (a₀ E) = 1
        rw [ha₀E, map_one]
      rw [hlE] at hmem
      exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one hmem
  exact ⟨hnt_eis, hlift.2, hchar⟩

end Witness

end HidaOrdinary
