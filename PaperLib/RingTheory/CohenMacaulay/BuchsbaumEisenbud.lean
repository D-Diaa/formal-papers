module

public import PaperLib.RingTheory.CohenMacaulay.PerfectModule
public import PaperLib.RingTheory.Depth.Exact
public import PaperLib.RingTheory.Depth.Grade
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import TauCeti.RingTheory.FittingIdeal.Matrix

import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Peskine–Szpiro Acyclicity Lemma and Buchsbaum–Eisenbud Acyclicity Criterion

This file establishes the Peskine–Szpiro acyclicity lemma for bounded complexes of finite modules
over a Noetherian local ring and the Buchsbaum–Eisenbud acyclicity criterion for length-3 finite
free complexes over a Noetherian commutative ring, together with perfection and Cohen–Macaulay
consequences and nontrivial positive/negative witnesses.

## Main declarations

* `IsLocalRing.ker_eq_bot_of_one_le_depth`: length-1 Peskine–Szpiro acyclicity lemma.
* `IsLocalRing.exact_two_of_depth_ge_of_depth_homology_eq_zero`: Peskine–Szpiro acyclicity lemma
  for a length-2 complex `0 → M₂ → M₁ → M₀` over a local ring.
* `IsLocalRing.exact_of_depth_ge_of_depth_homology_eq_zero`: Peskine–Szpiro acyclicity lemma for a
  length-3 complex `0 → M₃ → M₂ → M₁ → M₀` over a local ring.
* `IsLocalRing.exact_of_depth_ge_of_localized_exact`: punctured-spectrum form of the
  Peskine–Szpiro acyclicity lemma (exactness after localizing at all non-maximal primes).
* `RingTheory.buchsbaumEisenbud_exact_of_depth_minorsIdeal`: Buchsbaum–Eisenbud acyclicity
  criterion for a length-3 complex of finite free `R`-modules over a Noetherian ring `R`.
* `RingTheory.buchsbaumEisenbud_exact_matrix`: matrix form of the Buchsbaum–Eisenbud criterion
  stated via `Ideal.span` of `r × r` submatrix determinants.
* `RingTheory.hasProjectiveDimensionLE_quotient_of_buchsbaumEisenbud`: cyclic projective dimension
  bound `pd_R(R ⧸ I) ≤ 3` from a length-3 Buchsbaum–Eisenbud resolution.
* `RingTheory.isPerfect_of_buchsbaumEisenbud`: perfection of `I = LinearMap.range d₁` under the
  Buchsbaum–Eisenbud hypotheses with `grade I ≥ 3`.
* `RingTheory.isCohenMacaulay_quotient_of_buchsbaumEisenbud`: Cohen–Macaulayness of `R ⧸ I` when
  `R` is Cohen–Macaulay.
* `RingTheory.isPerfect_of_buchsbaumEisenbud_matrix`: matrix wrapper producing
  acyclicity, `pd ≤ 3`, and perfection of `I`.
* `RingTheory.koszulLengthThree_acyclic_and_isPerfect_rat`: positive witness on the length-3
  Koszul complex for `(X₀, X₁, X₂)` in `ℚ[X₀, X₁, X₂]`.
* `RingTheory.buchsbaumEisenbud_grade_sharpness_witness_rat`: negative sharpness witness showing
  failure of acyclicity when the rank condition holds but the grade condition fails.
-/

@[expose] public section

open CategoryTheory

universe u

/-! ### 1. Peskine–Szpiro Acyclicity Lemma -/

namespace IsLocalRing

section ExactHelpers

variable {R : Type u} [CommRing R]

private lemma exact_subtype_mkQ' {M : Type u} [AddCommGroup M] [Module R M] (K : Submodule R M) :
    Function.Exact K.subtype K.mkQ := fun x ↦ by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

private lemma exact_subtype_ker_rangeRestrict {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (d : A →ₗ[R] B) :
    Function.Exact (LinearMap.ker d).subtype d.rangeRestrict := fun x ↦ by
  rw [Subtype.ext_iff]
  change d x = 0 ↔ x ∈ Set.range (LinearMap.ker d).subtype
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

private lemma subsingleton_localizedModule_ker_of_injective_map {A B : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (S : Submonoid R) (d : A →ₗ[R] B) (hinj : Function.Injective (LocalizedModule.map S d)) :
    Subsingleton (LocalizedModule S (LinearMap.ker d)) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ ?_
  induction z using LocalizedModule.induction_on with | h x s =>
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  have h0 : LocalizedModule.mk x.1 s = LocalizedModule.mk 0 1 := hinj <| by
    rw [LocalizedModule.map_mk, LinearMap.mem_ker.mp x.2, LocalizedModule.zero_mk,
      LocalizedModule.zero_mk, map_zero]
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h0
  exact ⟨u, Subtype.ext (by simpa using hu)⟩

private lemma subsingleton_localizedModule_homology_of_exact_map {A B C : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (S : Submonoid R) (d₂ : A →ₗ[R] B) (d₁ : B →ₗ[R] C)
    (hex : Function.Exact (LocalizedModule.map S d₂) (LocalizedModule.map S d₁)) :
    Subsingleton (LocalizedModule S
      (LinearMap.ker d₁ ⧸ (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype)) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ ?_
  induction z using LocalizedModule.induction_on with | h q s =>
  induction q using Submodule.Quotient.induction_on with | H x =>
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  have hker : LocalizedModule.map S d₁ (LocalizedModule.mk x.1 s) = 0 := by
    rw [LocalizedModule.map_mk, LinearMap.mem_ker.mp x.2, LocalizedModule.zero_mk]
  obtain ⟨w, hw⟩ := (hex _).mp hker
  induction w using LocalizedModule.induction_on with | h a t =>
  rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hw
  obtain ⟨u, hu⟩ := hw
  refine ⟨u * t, ?_⟩
  simp only [one_smul, smul_zero, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.coe_smul_of_tower, LinearMap.mem_range]
  refine ⟨(u.1 * s.1) • a, ?_⟩
  rw [map_smul, mul_smul]
  simpa [Submonoid.smul_def, mul_smul] using hu

end ExactHelpers

section PeskineSzpiro

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- If `d : A →ₗ[R] B` satisfies `depth A ≥ 1` and `ker d` is trivial or of depth `0`, then
`ker d = ⊥`. -/
theorem ker_eq_bot_of_one_le_depth {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (d : A →ₗ[R] B) (hA : 1 ≤ depth (ModuleCat.of R A))
    (hker : Subsingleton (LinearMap.ker d) ∨ depth (ModuleCat.of R (LinearMap.ker d)) = 0) :
    LinearMap.ker d = ⊥ := by
  rcases hker with hsub | h0
  · exact le_bot_iff.mp fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker d) 0)
  · exfalso
    have hlt : depth (ModuleCat.of R (LinearMap.ker d)) < depth (ModuleCat.of R A) :=
      h0 ▸ lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hA
    have hsc := depth_fst_eq_succ_of_fst_lt_of_exact (LinearMap.ker d).subtype
      (LinearMap.ker d).mkQ (exact_subtype_mkQ' (LinearMap.ker d))
      (LinearMap.ker d).subtype_injective (Submodule.mkQ_surjective _) hlt
    rw [h0] at hsc
    exact (by simp : ∀ z : ℕ∞, z + 1 ≠ 0) _ hsc.symm

private lemma ker_eq_range_of_two_le_depth_range {M₂ M₁ M₀ : Type u}
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₀] [Module R M₀]
    (d₂ : M₂ →ₗ[R] M₁) (d₁ : M₁ →ₗ[R] M₀) (hcomp : d₁.comp d₂ = 0)
    (him₂ : 2 ≤ depth (ModuleCat.of R (LinearMap.range d₂)))
    (hdepth₁ : 1 ≤ depth (ModuleCat.of R M₁))
    (hH₁ : Subsingleton (LinearMap.ker d₁ ⧸ (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype) ∨
      depth (ModuleCat.of R
        (LinearMap.ker d₁ ⧸ (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype)) = 0) :
    LinearMap.ker d₁ = LinearMap.range d₂ := by
  have hle_kr : LinearMap.range d₂ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun hcomp x
  let K : Submodule R (LinearMap.ker d₁) := (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype
  let eK : K ≃ₗ[R] LinearMap.range d₂ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hle_kr y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdepth_K : 2 ≤ depth (ModuleCat.of R K) := by
    rwa [depth_eq_of_linearEquiv eK]
  have hdepth_ker₁ : 1 ≤ depth (ModuleCat.of R (LinearMap.ker d₁)) := by
    refine le_trans (le_inf hdepth₁ ?_)
      (depth_min_snd_trd_add_one_le_fst_of_exact (LinearMap.ker d₁).subtype d₁.rangeRestrict
        (exact_subtype_ker_rangeRestrict d₁) (LinearMap.ker d₁).subtype_injective
        d₁.surjective_rangeRestrict)
    cases depth (ModuleCat.of R (LinearMap.range d₁)) with
    | top => simp
    | coe n => norm_cast; omega
  have hdepth_H₁ : 1 ≤ depth (ModuleCat.of R (LinearMap.ker d₁ ⧸ K)) := by
    refine le_trans (le_inf hdepth_ker₁ ?_)
      (depth_min_snd_fst_sub_one_le_trd_of_exact K.subtype K.mkQ (exact_subtype_mkQ' K)
        K.subtype_injective (Submodule.mkQ_surjective K))
    cases h : depth (ModuleCat.of R K) with
    | top => simp
    | coe n =>
      rw [h] at hdepth_K
      have hn : 2 ≤ n := by exact_mod_cast hdepth_K
      change (1 : ℕ∞) ≤ (n : ℕ∞) - (1 : ℕ)
      rw [← ENat.natCast_sub]
      exact_mod_cast Nat.le_sub_of_add_le hn
  rcases hH₁ with hsub | h0
  · refine le_antisymm (fun x hx ↦ ?_) hle_kr
    exact (Submodule.Quotient.mk_eq_zero K).mp (Subsingleton.elim (K.mkQ ⟨x, hx⟩) 0)
  · exact False.elim (not_le_of_gt (by decide : (0 : ℕ∞) < 1) (h0 ▸ hdepth_H₁))

/-- **Peskine–Szpiro Acyclicity Lemma (length 2).** Over a local ring `R`, if
`0 → M₂ →[d₂] M₁ →[d₁] M₀` is a complex of `R`-modules with `depth M₂ ≥ 2`, `depth M₁ ≥ 1`, and
each homology module `H₂ = ker d₂` and `H₁ = ker d₁ ⧸ range d₂` is trivial or has depth `0`, then
`ker d₂ = ⊥` and `ker d₁ = range d₂`. -/
theorem exact_two_of_depth_ge_of_depth_homology_eq_zero
    {M₂ M₁ M₀ : Type u}
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₀] [Module R M₀]
    (d₂ : M₂ →ₗ[R] M₁) (d₁ : M₁ →ₗ[R] M₀) (hcomp : d₁.comp d₂ = 0)
    (hdepth₂ : 2 ≤ depth (ModuleCat.of R M₂))
    (hdepth₁ : 1 ≤ depth (ModuleCat.of R M₁))
    (hH₂ : Subsingleton (LinearMap.ker d₂) ∨ depth (ModuleCat.of R (LinearMap.ker d₂)) = 0)
    (hH₁ : Subsingleton (LinearMap.ker d₁ ⧸ (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype) ∨
      depth (ModuleCat.of R
        (LinearMap.ker d₁ ⧸ (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype)) = 0) :
    LinearMap.ker d₂ = ⊥ ∧ LinearMap.ker d₁ = LinearMap.range d₂ := by
  have hker₂ : LinearMap.ker d₂ = ⊥ :=
    ker_eq_bot_of_one_le_depth d₂ (le_trans (by decide : (1 : ℕ∞) ≤ 2) hdepth₂) hH₂
  have him₂ : 2 ≤ depth (ModuleCat.of R (LinearMap.range d₂)) := by
    rwa [depth_eq_of_linearEquiv (LinearEquiv.ofInjective d₂ (LinearMap.ker_eq_bot.mp hker₂)).symm]
  exact ⟨hker₂, ker_eq_range_of_two_le_depth_range d₂ d₁ hcomp him₂ hdepth₁ hH₁⟩

/-- **Peskine–Szpiro Acyclicity Lemma (length 3).** Over a local ring `R`, if
`0 → M₃ →[d₃] M₂ →[d₂] M₁ →[d₁] M₀` is a complex of `R`-modules with `depth M_i ≥ i` for
`i = 1, 2, 3`, and each homology module `H_i` (`i = 1, 2, 3`) is trivial or has depth `0`, then
`ker d₃ = ⊥`, `ker d₂ = range d₃`, and `ker d₁ = range d₂`. -/
theorem exact_of_depth_ge_of_depth_homology_eq_zero
    {M₃ M₂ M₁ M₀ : Type u}
    [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₀] [Module R M₀]
    (d₃ : M₃ →ₗ[R] M₂) (d₂ : M₂ →ₗ[R] M₁) (d₁ : M₁ →ₗ[R] M₀)
    (hcomp₂ : d₂.comp d₃ = 0) (hcomp₁ : d₁.comp d₂ = 0)
    (hdepth₃ : 3 ≤ depth (ModuleCat.of R M₃))
    (hdepth₂ : 2 ≤ depth (ModuleCat.of R M₂))
    (hdepth₁ : 1 ≤ depth (ModuleCat.of R M₁))
    (hH₃ : Subsingleton (LinearMap.ker d₃) ∨ depth (ModuleCat.of R (LinearMap.ker d₃)) = 0)
    (hH₂ : Subsingleton (LinearMap.ker d₂ ⧸ (LinearMap.range d₃).comap (LinearMap.ker d₂).subtype) ∨
      depth (ModuleCat.of R
        (LinearMap.ker d₂ ⧸ (LinearMap.range d₃).comap (LinearMap.ker d₂).subtype)) = 0)
    (hH₁ : Subsingleton (LinearMap.ker d₁ ⧸ (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype) ∨
      depth (ModuleCat.of R
        (LinearMap.ker d₁ ⧸ (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype)) = 0) :
    LinearMap.ker d₃ = ⊥ ∧ LinearMap.ker d₂ = LinearMap.range d₃ ∧
      LinearMap.ker d₁ = LinearMap.range d₂ := by
  obtain ⟨hker₃, hker₂⟩ := exact_two_of_depth_ge_of_depth_homology_eq_zero d₃ d₂ hcomp₂
    (le_trans (by decide : (2 : ℕ∞) ≤ 3) hdepth₃)
    (le_trans (by decide : (1 : ℕ∞) ≤ 2) hdepth₂) hH₃ hH₂
  have hex₂ : Function.Exact d₃ d₂.rangeRestrict := fun x ↦ by
    rw [Subtype.ext_iff]
    change x ∈ LinearMap.ker d₂ ↔ x ∈ LinearMap.range d₃
    rw [hker₂]
  have him₂ : 2 ≤ depth (ModuleCat.of R (LinearMap.range d₂)) := by
    refine le_trans (le_inf hdepth₂ ?_)
      (depth_min_snd_fst_sub_one_le_trd_of_exact d₃ d₂.rangeRestrict hex₂
        (LinearMap.ker_eq_bot.mp hker₃) d₂.surjective_rangeRestrict)
    cases h : depth (ModuleCat.of R M₃) with
    | top => simp
    | coe n =>
      rw [h] at hdepth₃
      have hn : 3 ≤ n := by exact_mod_cast hdepth₃
      change (2 : ℕ∞) ≤ (n : ℕ∞) - (1 : ℕ)
      rw [← ENat.natCast_sub]
      exact_mod_cast Nat.le_sub_of_add_le hn
  exact ⟨hker₃, hker₂, ker_eq_range_of_two_le_depth_range d₂ d₁ hcomp₁ him₂ hdepth₁ hH₁⟩

private theorem subsingleton_or_depth_eq_zero_of_forall_lt_maximal [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    (hloc : ∀ (q : Ideal R) [q.IsPrime], q < maximalIdeal R →
      Subsingleton (LocalizedModule q.primeCompl M)) :
    Subsingleton M ∨ depth (ModuleCat.of R M) = 0 := by
  by_cases hM : Subsingleton M
  · exact Or.inl hM
  · right
    have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    obtain ⟨q, hq⟩ := associatedPrimes.nonempty R M
    have hq_prime : q.IsPrime := hq.isPrime
    have hq_le : q ≤ maximalIdeal R := le_maximalIdeal hq_prime.ne_top
    have hq_eq : q = maximalIdeal R := by
      refine le_antisymm hq_le (by_contra fun hnot ↦ ?_)
      have hlt : q < maximalIdeal R := lt_of_le_of_ne hq_le fun h ↦ hnot h.ge
      have := hloc q hlt
      exact not_isAssociatedPrime_of_subsingleton
        (Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hq)
    exact depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mpr (hq_eq ▸ hq)

/-- **Peskine–Szpiro Acyclicity Lemma (punctured-spectrum form).** Over a Noetherian local ring
`(R, 𝔪)`, a length-3 complex `0 → M₃ → M₂ → M₁ → M₀` of `R`-modules with `depth M_i ≥ i`
(`i = 1, 2, 3`) that becomes exact after localizing at every non-maximal prime `q < 𝔪` is exact. -/
theorem exact_of_depth_ge_of_localized_exact [IsNoetherianRing R]
    {M₃ M₂ M₁ M₀ : Type u}
    [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₀] [Module R M₀]
    (d₃ : M₃ →ₗ[R] M₂) (d₂ : M₂ →ₗ[R] M₁) (d₁ : M₁ →ₗ[R] M₀)
    (hcomp₂ : d₂.comp d₃ = 0) (hcomp₁ : d₁.comp d₂ = 0)
    (hdepth₃ : 3 ≤ depth (ModuleCat.of R M₃))
    (hdepth₂ : 2 ≤ depth (ModuleCat.of R M₂))
    (hdepth₁ : 1 ≤ depth (ModuleCat.of R M₁))
    (hloc : ∀ (q : Ideal R) [q.IsPrime], q < maximalIdeal R →
      Function.Injective (LocalizedModule.map q.primeCompl d₃) ∧
      Function.Exact (LocalizedModule.map q.primeCompl d₃) (LocalizedModule.map q.primeCompl d₂) ∧
      Function.Exact (LocalizedModule.map q.primeCompl d₂) (LocalizedModule.map q.primeCompl d₁)) :
    LinearMap.ker d₃ = ⊥ ∧ LinearMap.ker d₂ = LinearMap.range d₃ ∧
      LinearMap.ker d₁ = LinearMap.range d₂ :=
  exact_of_depth_ge_of_depth_homology_eq_zero d₃ d₂ d₁ hcomp₂ hcomp₁ hdepth₃ hdepth₂ hdepth₁
    (subsingleton_or_depth_eq_zero_of_forall_lt_maximal fun q _ hq ↦
      subsingleton_localizedModule_ker_of_injective_map q.primeCompl d₃ (hloc q hq).1)
    (subsingleton_or_depth_eq_zero_of_forall_lt_maximal fun q _ hq ↦
      subsingleton_localizedModule_homology_of_exact_map q.primeCompl d₃ d₂ (hloc q hq).2.1)
    (subsingleton_or_depth_eq_zero_of_forall_lt_maximal fun q _ hq ↦
      subsingleton_localizedModule_homology_of_exact_map q.primeCompl d₂ d₁ (hloc q hq).2.2)

end PeskineSzpiro

end IsLocalRing

/-! ### 2. Splitting Free Maps with Unit Minors over a Local Ring -/

namespace RingTheory

section SplittingHelpers

variable {S : Type u} [CommRing S]

private lemma range_induced_eq_range {r k m n : ℕ}
    (φ : (Fin r → S) →ₗ[S] (Fin m → S)) (d : (Fin m → S) →ₗ[S] (Fin n → S))
    (hcomp : d.comp φ = 0) (e : (Fin m → S) ≃ₗ[S] (Fin r → S) × (Fin k → S))
    (he : ∀ x, e (φ x) = (x, 0)) :
    LinearMap.range (d.comp (e.symm.toLinearMap.comp (LinearMap.inr S (Fin r → S) (Fin k → S)))) =
      LinearMap.range d := by
  refine le_antisymm (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨v, rfl⟩
  let u := (e v).1
  let w := (e v).2
  have hv : v = φ u + e.symm (0, w) := e.injective <| by
    rw [map_add, he, e.apply_symm_apply]; ext <;> simp [u, w]
  refine ⟨w, ?_⟩
  change d (e.symm (0, w)) = d v
  rw [hv, map_add, show d (φ u) = 0 from LinearMap.congr_fun hcomp u, zero_add]

private lemma ker_eq_range_iff_ker_induced_eq_bot {r k m n : ℕ}
    (φ : (Fin r → S) →ₗ[S] (Fin m → S)) (d : (Fin m → S) →ₗ[S] (Fin n → S))
    (hcomp : d.comp φ = 0) (e : (Fin m → S) ≃ₗ[S] (Fin r → S) × (Fin k → S))
    (he : ∀ x, e (φ x) = (x, 0)) :
    LinearMap.ker d = LinearMap.range φ ↔ LinearMap.ker
      (d.comp (e.symm.toLinearMap.comp (LinearMap.inr S (Fin r → S) (Fin k → S)))) = ⊥ := by
  let d' := d.comp (e.symm.toLinearMap.comp (LinearMap.inr S (Fin r → S) (Fin k → S)))
  constructor
  · intro hex
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨u, hu⟩ : e.symm (0, w) ∈ LinearMap.range φ := hex ▸ hw
    have h0 : (u, (0 : Fin k → S)) = (0, w) := by rw [← he u, hu, e.apply_symm_apply]
    exact (Prod.mk.inj h0).2.symm
  · intro hbot
    refine le_antisymm (fun v hv ↦ ?_) (by rintro _ ⟨u, rfl⟩; exact LinearMap.congr_fun hcomp u)
    let u := (e v).1
    let w := (e v).2
    have hv_eq : v = φ u + e.symm (0, w) := e.injective <| by
      rw [map_add, he, e.apply_symm_apply]; ext <;> simp [u, w]
    have hw : w ∈ LinearMap.ker d' := by
      change d (e.symm (0, w)) = 0
      have hdv : d v = 0 := hv
      rwa [hv_eq, map_add, show d (φ u) = 0 from LinearMap.congr_fun hcomp u, zero_add] at hdv
    have hw0 : w = 0 := (Submodule.mem_bot S).mp (hbot ▸ hw)
    exact ⟨u, by rw [hv_eq, hw0, show ((0 : Fin r → S), (0 : Fin k → S)) = 0 from rfl,
      map_zero, add_zero]⟩

private lemma exists_unit_row_submatrix [IsLocalRing S] {r m : ℕ}
    (A : Matrix (Fin m) (Fin r) S) (htop : (LinearMap.range A.mulVecLin).minorsIdeal r = ⊤) :
    ∃ row : Fin r → Fin m, Function.Injective row ∧
      IsUnit (A.submatrix row id).det := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix] at htop
  have hunit : ∃ rc : (Fin r → Fin m) × (Fin r → Fin r), IsUnit (A.submatrix rc.1 rc.2).det := by
    by_contra hnone
    push Not at hnone
    have hle : Ideal.span (Set.range fun rc : (Fin r → Fin m) × (Fin r → Fin r) ↦
        (A.submatrix rc.1 rc.2).det) ≤ IsLocalRing.maximalIdeal S :=
      Ideal.span_le.mpr fun _ ⟨rc, hrc⟩ ↦ hrc ▸ (IsLocalRing.mem_maximalIdeal _).mpr (hnone rc)
    exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (htop ▸ hle))
  obtain ⟨⟨row, col⟩, hdet⟩ := hunit
  have hrow_inj : Function.Injective row := fun i j hij ↦ by_contra fun hne ↦ by
    have h0 : (A.submatrix row col).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun l ↦ congrFun (congrArg A hij) (col l))
    exact not_isUnit_zero (h0 ▸ hdet)
  have hcol_inj : Function.Injective col := fun i j hij ↦ by_contra fun hne ↦ by
    have h0 : (A.submatrix row col).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun l ↦ congrArg (A (row l)) hij)
    exact not_isUnit_zero (h0 ▸ hdet)
  let eCol : Fin r ≃ Fin r := Equiv.ofBijective col (Finite.injective_iff_bijective.mp hcol_inj)
  have heq : A.submatrix row col = (A.submatrix row id).submatrix id eCol := rfl
  rw [heq, Matrix.det_permute' eCol] at hdet
  exact ⟨row, hrow_inj, isUnit_of_mul_isUnit_right hdet⟩

private theorem exists_split_equiv_of_minorsIdeal_eq_top [IsLocalRing S] {r k m : ℕ}
    (hm : m = r + k) (φ : (Fin r → S) →ₗ[S] (Fin m → S))
    (htop : (LinearMap.range φ).minorsIdeal r = ⊤) :
    ∃ e : (Fin m → S) ≃ₗ[S] (Fin r → S) × (Fin k → S), ∀ x, e (φ x) = (x, 0) := by
  classical
  let A : Matrix (Fin m) (Fin r) S := LinearMap.toMatrix' φ
  have hφ : φ = A.mulVecLin := (Matrix.toLin'_toMatrix' φ).symm
  obtain ⟨row, hrow_inj, hdet_id⟩ := exists_unit_row_submatrix A (hφ ▸ htop)
  let img : Finset (Fin m) := Finset.image row Finset.univ
  let s : Finset (Fin m) := Finset.univ \ img
  have hcard_s : s.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ img), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hrow_inj, Finset.card_univ, Fintype.card_fin]
    omega
  let eS : Fin k ≃ {i : Fin m // i ∈ s} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_s])).symm
  let fσ : Fin r ⊕ Fin k → Fin m := Sum.elim row (fun j ↦ (eS j).1)
  have hfσ_inj : Function.Injective fσ := by
    rintro (i | j) (i' | j') hab
    · exact congrArg Sum.inl (hrow_inj hab)
    · exfalso
      have hmem : row i ∈ s := by change fσ (Sum.inl i) ∈ s; rw [hab]; exact (eS j').2
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exfalso
      have hmem : row i' ∈ s := by change fσ (Sum.inl i') ∈ s; rw [← hab]; exact (eS j).2
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i'))
    · exact congrArg Sum.inr (eS.injective (Subtype.ext hab))
  let σ : Fin r ⊕ Fin k ≃ Fin m := Equiv.ofBijective fσ
    ((Fintype.bijective_iff_injective_and_card fσ).mpr ⟨hfσ_inj, by simp [hm]⟩)
  let reidx : (Fin m → S) ≃ₗ[S] (Fin r → S) × (Fin k → S) :=
    { toFun := fun v ↦ (fun i ↦ v (row i), fun j ↦ v (eS j).1)
      invFun := fun p i ↦ Sum.elim p.1 p.2 (σ.symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun i ↦ by
        have hσ : fσ (σ.symm i) = i := σ.apply_symm_apply i
        dsimp only
        cases h : σ.symm i with
        | inl a => rw [h] at hσ; exact congrArg v hσ
        | inr b => rw [h] at hσ; exact congrArg v hσ
      right_inv := fun ⟨v₁, v₂⟩ ↦ Prod.ext
        (funext fun i ↦ by
          have h : σ.symm (row i) = Sum.inl i := σ.injective (by simp [σ, fσ])
          simp [h])
        (funext fun j ↦ by
          have h : σ.symm (eS j).1 = Sum.inr j := σ.injective (by simp [σ, fσ])
          simp [h]) }
  let P : Matrix (Fin r) (Fin r) S := A.submatrix row id
  let Q : Matrix (Fin k) (Fin r) S := A.submatrix (fun j ↦ (eS j).1) id
  have hP_inv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet_id
  have hP_mul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet_id
  let shear : ((Fin r → S) × (Fin k → S)) ≃ₗ[S] ((Fin r → S) × (Fin k → S)) :=
    { toFun := fun p ↦ (P⁻¹.mulVec p.1, p.2 - Q.mulVec (P⁻¹.mulVec p.1))
      invFun := fun q ↦ (P.mulVec q.1, q.2 + Q.mulVec q.1)
      map_add' := fun p₁ p₂ ↦ Prod.ext (by
          change P⁻¹.mulVec (p₁.1 + p₂.1) = P⁻¹.mulVec p₁.1 + P⁻¹.mulVec p₂.1
          exact Matrix.mulVec_add _ _ _) <| by
        change (p₁.2 + p₂.2) - Q.mulVec (P⁻¹.mulVec (p₁.1 + p₂.1)) =
          (p₁.2 - Q.mulVec (P⁻¹.mulVec p₁.1)) + (p₂.2 - Q.mulVec (P⁻¹.mulVec p₂.1))
        rw [Matrix.mulVec_add, Matrix.mulVec_add]; abel
      map_smul' := fun c p ↦ Prod.ext (by
          change P⁻¹.mulVec (c • p.1) = c • P⁻¹.mulVec p.1
          exact Matrix.mulVec_smul _ _ _) <| by
        change c • p.2 - Q.mulVec (P⁻¹.mulVec (c • p.1)) =
          c • (p.2 - Q.mulVec (P⁻¹.mulVec p.1))
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub]
      left_inv := fun ⟨u, w⟩ ↦ Prod.ext
        (by dsimp only; rw [Matrix.mulVec_mulVec, hP_mul, Matrix.one_mulVec])
        (by dsimp only; rw [sub_add_cancel])
      right_inv := fun ⟨u, w⟩ ↦ Prod.ext
        (by dsimp only; rw [Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec])
        (by
          dsimp only
          have h1 : P⁻¹.mulVec (P.mulVec u) = u := by
            rw [Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec]
          rw [h1, add_sub_cancel_right]) }
  refine ⟨reidx.trans shear, fun x ↦ ?_⟩
  have h1 : (reidx (φ x)).1 = P.mulVec x := by rw [hφ]; rfl
  have h2 : (reidx (φ x)).2 = Q.mulVec x := by rw [hφ]; rfl
  refine Prod.ext ?_ ?_
  · change P⁻¹.mulVec (reidx (φ x)).1 = x
    rw [h1, Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec]
  · change (reidx (φ x)).2 - Q.mulVec (P⁻¹.mulVec (reidx (φ x)).1) = 0
    have hPx : P⁻¹.mulVec (P.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec]
    rw [h1, h2, hPx, sub_self]

private lemma ker_eq_bot_of_minorsIdeal_eq_top [IsLocalRing S] {r m : ℕ}
    (φ : (Fin r → S) →ₗ[S] (Fin m → S)) (htop : (LinearMap.range φ).minorsIdeal r = ⊤) :
    LinearMap.ker φ = ⊥ := by
  let A : Matrix (Fin m) (Fin r) S := LinearMap.toMatrix' φ
  have hφ : φ = A.mulVecLin := (Matrix.toLin'_toMatrix' φ).symm
  obtain ⟨row, -, hdet_id⟩ := exists_unit_row_submatrix A (hφ ▸ htop)
  let P : Matrix (Fin r) (Fin r) S := A.submatrix row id
  rw [eq_bot_iff]
  intro x hx
  have hPx : P.mulVec x = 0 := funext fun i ↦ by
    have h0 : A.mulVec x (row i) = 0 := congrFun (hφ ▸ hx : A.mulVecLin x = 0) (row i)
    exact h0
  have hmul : P⁻¹.mulVec (P.mulVec x) = 0 := by rw [hPx, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet_id, Matrix.one_mulVec] at hmul

end SplittingHelpers

/-! ### 3. Base Change and Localization Plumbing for Finite Free Complexes -/

section LocalizationPlumbing

variable {R : Type u} [CommRing R]

private noncomputable def mapFreeLinearMap (S : Type u) [CommRing S] [Algebra R S] {n m : ℕ}
    (d : (Fin n → R) →ₗ[R] (Fin m → R)) : (Fin n → S) →ₗ[S] (Fin m → S) :=
  ((LinearMap.toMatrix' d).map (algebraMap R S)).mulVecLin

private def compLeftAlgMap (S : Type u) [CommRing S] [Algebra R S] (n : ℕ) :
    (Fin n → R) →ₗ[R] (Fin n → S) :=
  (Algebra.linearMap R S).compLeft (Fin n)

private lemma isLocalizedModule_compLeftAlgMap (T : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization T S] (n : ℕ) :
    IsLocalizedModule T (compLeftAlgMap (R := R) S n) :=
  (isLocalizedModule_iff_isBaseChange T S _).mpr
    (IsBaseChange.finitePow (Fin n) (IsBaseChange.linearMap R S))

private lemma mapFreeLinearMap_comp_compLeftAlgMap (S : Type u) [CommRing S] [Algebra R S]
    {n m : ℕ} (d : (Fin n → R) →ₗ[R] (Fin m → R)) (v : Fin n → R) :
    mapFreeLinearMap S d (compLeftAlgMap S n v) = compLeftAlgMap S m (d v) := by
  ext i
  have hd : d v = (LinearMap.toMatrix' d).mulVec v :=
    (LinearMap.congr_fun (Matrix.toLin'_toMatrix' d) v).symm
  change ((LinearMap.toMatrix' d).map (algebraMap R S)).mulVec (fun j ↦ algebraMap R S (v j)) i =
    algebraMap R S (d v i)
  rw [hd, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.map_apply]

private lemma mapFreeLinearMap_comp (S : Type u) [CommRing S] [Algebra R S] {n m l : ℕ}
    (d₁ : (Fin m → R) →ₗ[R] (Fin l → R)) (d₂ : (Fin n → R) →ₗ[R] (Fin m → R)) :
    (mapFreeLinearMap S d₁).comp (mapFreeLinearMap S d₂) = mapFreeLinearMap S (d₁.comp d₂) := by
  unfold mapFreeLinearMap
  rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp]

private lemma mapFreeLinearMap_zero (S : Type u) [CommRing S] [Algebra R S] {n m : ℕ} :
    mapFreeLinearMap S (0 : (Fin n → R) →ₗ[R] (Fin m → R)) = 0 := by
  ext v i; simp [mapFreeLinearMap]

private lemma localizedModule_iso_commute_mapFree (T : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] {n m : ℕ} (d : (Fin n → R) →ₗ[R] (Fin m → R))
    [IsLocalizedModule T (compLeftAlgMap (R := R) S n)]
    [IsLocalizedModule T (compLeftAlgMap (R := R) S m)] :
    ∀ x : LocalizedModule T (Fin n → R),
      IsLocalizedModule.iso T (compLeftAlgMap S m) (LocalizedModule.map T d x) =
        mapFreeLinearMap S d (IsLocalizedModule.iso T (compLeftAlgMap S n) x) := by
  have hm : (mapFreeLinearMap S d).restrictScalars R =
      IsLocalizedModule.map T (compLeftAlgMap S n) (compLeftAlgMap S m) d := by
    refine IsLocalizedModule.ext T (compLeftAlgMap S n)
      (IsLocalizedModule.map_units (compLeftAlgMap S m)) (LinearMap.ext fun v ↦ ?_)
    exact (mapFreeLinearMap_comp_compLeftAlgMap S d v).trans
      (LinearMap.congr_fun
        (IsLocalizedModule.map_comp T (compLeftAlgMap S n) (compLeftAlgMap S m) d) v).symm
  have hcomm := IsLocalizedModule.map_iso_commute T (compLeftAlgMap S n) (compLeftAlgMap S m) d
  intro x
  have hx := LinearMap.congr_fun hcomm x
  rw [← hm] at hx
  exact hx.symm

private lemma exact_localizedModule_map_iff_exact_mapFreeLinearMap (T : Submonoid R) (S : Type u)
    [CommRing S] [Algebra R S] [IsLocalization T S] {n m l : ℕ}
    (d₂ : (Fin n → R) →ₗ[R] (Fin m → R)) (d₁ : (Fin m → R) →ₗ[R] (Fin l → R)) :
    Function.Exact (LocalizedModule.map T d₂) (LocalizedModule.map T d₁) ↔
      Function.Exact (mapFreeLinearMap S d₂) (mapFreeLinearMap S d₁) := by
  let _ := isLocalizedModule_compLeftAlgMap T S n
  let _ := isLocalizedModule_compLeftAlgMap T S m
  let _ := isLocalizedModule_compLeftAlgMap T S l
  let eₙ := IsLocalizedModule.iso T (compLeftAlgMap (R := R) S n)
  let eₘ := IsLocalizedModule.iso T (compLeftAlgMap (R := R) S m)
  let eₗ := IsLocalizedModule.iso T (compLeftAlgMap (R := R) S l)
  have hc₂ := localizedModule_iso_commute_mapFree T S d₂
  have hc₁ := localizedModule_iso_commute_mapFree T S d₁
  constructor
  · intro hex y
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hker : LocalizedModule.map T d₁ (eₘ.symm y) = 0 :=
        eₗ.injective (by rw [hc₁, eₘ.apply_symm_apply, hy, map_zero])
      obtain ⟨x, hx⟩ := (hex (eₘ.symm y)).mp hker
      exact ⟨eₙ x, by rw [← hc₂ x, hx, eₘ.apply_symm_apply]⟩
    · subst hx
      have h0 : LocalizedModule.map T d₁ (LocalizedModule.map T d₂ (eₙ.symm x)) = 0 :=
        (hex _).mpr ⟨eₙ.symm x, rfl⟩
      have h1 : eₗ (LocalizedModule.map T d₁ (LocalizedModule.map T d₂ (eₙ.symm x))) =
          mapFreeLinearMap S d₁ (eₘ (LocalizedModule.map T d₂ (eₙ.symm x))) := hc₁ _
      rw [h0, map_zero, hc₂, eₙ.apply_symm_apply] at h1
      exact h1.symm
  · intro hex y
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hker : mapFreeLinearMap S d₁ (eₘ y) = 0 := by rw [← hc₁, hy, map_zero]
      obtain ⟨x, hx⟩ := (hex (eₘ y)).mp hker
      exact ⟨eₙ.symm x, eₘ.injective (by rw [hc₂, eₙ.apply_symm_apply, hx])⟩
    · subst hx
      exact eₗ.injective (by rw [hc₁, hc₂, (hex _).mpr ⟨eₙ x, rfl⟩, map_zero])

private lemma injective_localizedModule_map_iff_injective_mapFreeLinearMap (T : Submonoid R)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization T S] {n m : ℕ}
    (d : (Fin n → R) →ₗ[R] (Fin m → R)) :
    Function.Injective (LocalizedModule.map T d) ↔ Function.Injective (mapFreeLinearMap S d) := by
  let _ := isLocalizedModule_compLeftAlgMap T S n
  let _ := isLocalizedModule_compLeftAlgMap T S m
  let eₙ := IsLocalizedModule.iso T (compLeftAlgMap (R := R) S n)
  let eₘ := IsLocalizedModule.iso T (compLeftAlgMap (R := R) S m)
  have hc := localizedModule_iso_commute_mapFree T S d
  refine ⟨fun hinj x y hxy ↦ eₙ.symm.injective <| hinj <| eₘ.injective ?_,
    fun hinj x y hxy ↦ eₙ.injective <| hinj ?_⟩
  · rw [hc, hc, eₙ.apply_symm_apply, eₙ.apply_symm_apply, hxy]
  · rw [← hc, ← hc, hxy]

private lemma minorsIdeal_range_mapFreeLinearMap (S : Type u) [CommRing S] [Algebra R S]
    {n m : ℕ} (d : (Fin n → R) →ₗ[R] (Fin m → R)) (p : ℕ) :
    (LinearMap.range (mapFreeLinearMap S d)).minorsIdeal p =
      ((LinearMap.range d).minorsIdeal p).map (algebraMap R S) := by
  let A : Matrix (Fin m) (Fin n) R := LinearMap.toMatrix' d
  have hd : d = A.mulVecLin := (Matrix.toLin'_toMatrix' d).symm
  have hS : mapFreeLinearMap S d = (A.map (algebraMap R S)).mulVecLin := rfl
  rw [hS, Matrix.minorsIdeal_range_eq_span_det_submatrix, hd,
    Matrix.minorsIdeal_range_eq_span_det_submatrix, Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image]
  have hdet_map : ∀ rc : (Fin p → Fin m) × (Fin p → Fin n),
      algebraMap R S (A.submatrix rc.1 rc.2).det =
        ((A.map (algebraMap R S)).submatrix rc.1 rc.2).det := fun rc ↦ by
    rw [RingHom.map_det]
    rfl
  exact ⟨fun ⟨rc, hrc⟩ ↦ ⟨(A.submatrix rc.1 rc.2).det, ⟨rc, rfl⟩, (hdet_map rc).trans hrc⟩,
    fun ⟨_, ⟨rc, hrc⟩, hx⟩ ↦ ⟨rc, (hdet_map rc).symm.trans (hrc.symm ▸ hx)⟩⟩

end LocalizationPlumbing

/-! ### 4. Buchsbaum–Eisenbud Acyclicity Criterion (1973) -/

section BuchsbaumEisenbud

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private lemma subsingleton_localized_ker_induced {S : Type u} [CommRing S] {r k m n : ℕ}
    (q : Ideal S) [q.IsPrime] (φ : (Fin r → S) →ₗ[S] (Fin m → S))
    (d : (Fin m → S) →ₗ[S] (Fin n → S)) (e : (Fin m → S) ≃ₗ[S] (Fin r → S) × (Fin k → S))
    (he : ∀ x, e (φ x) = (x, 0))
    (hex : Function.Exact (LocalizedModule.map q.primeCompl φ)
      (LocalizedModule.map q.primeCompl d)) :
    Subsingleton (LocalizedModule q.primeCompl
      (LinearMap.ker (d.comp (e.symm.toLinearMap.comp
        (LinearMap.inr S (Fin r → S) (Fin k → S)))))) := by
  let d' := d.comp (e.symm.toLinearMap.comp (LinearMap.inr S (Fin r → S) (Fin k → S)))
  let H := LinearMap.ker d ⧸ (LinearMap.range φ).comap (LinearMap.ker d).subtype
  have _ : Subsingleton (LocalizedModule q.primeCompl H) :=
    IsLocalRing.subsingleton_localizedModule_homology_of_exact_map q.primeCompl φ d hex
  let ι : LinearMap.ker d' →ₗ[S] H :=
    { toFun := fun w ↦ Submodule.Quotient.mk ⟨e.symm (0, w.1), w.2⟩
      map_add' := fun w₁ w₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext
        change e.symm (0, w₁.1 + w₂.1) = e.symm (0, w₁.1) + e.symm (0, w₂.1)
        rw [← map_add]; simp
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        change e.symm (0, c • w.1) = c • e.symm (0, w.1)
        rw [← map_smul]; simp }
  have hι : Function.Injective ι := fun w₁ w₂ h ↦ by
    have hsub : ι (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have hmem : e.symm (0, (w₁ - w₂).1) ∈ LinearMap.range φ :=
      (Submodule.Quotient.mk_eq_zero ((LinearMap.range φ).comap (LinearMap.ker d).subtype)).mp hsub
    obtain ⟨u, hu⟩ := hmem
    have heq : (u, (0 : Fin k → S)) = (0, (w₁ - w₂).1) := by rw [← he u, hu, e.apply_symm_apply]
    exact sub_eq_zero.mp (Subtype.ext (Prod.mk.inj heq).2.symm)
  exact (LocalizedModule.map_injective q.primeCompl ι hι).subsingleton

private theorem local_buchsbaumEisenbud_step
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {f₀ f₁ f₂ f₃ r₁ r₂ r₃ : ℕ}
    (hf₃ : f₃ = r₃) (hf₂ : f₂ = r₃ + r₂) (hf₁ : f₁ = r₂ + r₁)
    (d₃ : (Fin f₃ → S) →ₗ[S] (Fin f₂ → S))
    (d₂ : (Fin f₂ → S) →ₗ[S] (Fin f₁ → S))
    (d₁ : (Fin f₁ → S) →ₗ[S] (Fin f₀ → S))
    (hcomp₂ : d₂.comp d₃ = 0) (hcomp₁ : d₁.comp d₂ = 0)
    (hloc : ∀ (q : Ideal S) [q.IsPrime], q < IsLocalRing.maximalIdeal S →
      Function.Injective (LocalizedModule.map q.primeCompl d₃) ∧
      Function.Exact (LocalizedModule.map q.primeCompl d₃) (LocalizedModule.map q.primeCompl d₂) ∧
      Function.Exact (LocalizedModule.map q.primeCompl d₂) (LocalizedModule.map q.primeCompl d₁))
    (hm₃ : IsLocalRing.depth (ModuleCat.of S S) < 3 → (LinearMap.range d₃).minorsIdeal r₃ = ⊤)
    (hm₂ : IsLocalRing.depth (ModuleCat.of S S) < 2 → (LinearMap.range d₂).minorsIdeal r₂ = ⊤)
    (hm₁ : IsLocalRing.depth (ModuleCat.of S S) < 1 → (LinearMap.range d₁).minorsIdeal r₁ = ⊤) :
    LinearMap.ker d₃ = ⊥ ∧ LinearMap.ker d₂ = LinearMap.range d₃ ∧
      LinearMap.ker d₁ = LinearMap.range d₂ := by
  subst hf₃
  have hfree_depth : ∀ n : ℕ, IsLocalRing.depth (ModuleCat.of S S) ≤
      IsLocalRing.depth (ModuleCat.of S (Fin n → S)) := fun n ↦ by
    cases n with
    | zero =>
      rw [IsLocalRing.depth_eq_top_of_subsingleton (ModuleCat.of S (Fin 0 → S))]
      exact le_top
    | succ k =>
      exact (IsLocalRing.depth_eq_depth_self_of_free (Fin (k + 1) → S)).ge
  have hdepth_ne_top : IsLocalRing.depth (ModuleCat.of S S) ≠ ⊤ :=
    fun h ↦ not_subsingleton S ((IsLocalRing.depth_eq_top_iff (ModuleCat.of S S)).mp h)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hdepth_ne_top
  by_cases hd3 : 3 ≤ d
  · have hge3 : (3 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of S S) := hd ▸ by exact_mod_cast hd3
    exact IsLocalRing.exact_of_depth_ge_of_localized_exact d₃ d₂ d₁ hcomp₂ hcomp₁
      (hge3.trans (hfree_depth f₃))
      ((by decide : (2 : ℕ∞) ≤ 3).trans (hge3.trans (hfree_depth f₂)))
      ((by decide : (1 : ℕ∞) ≤ 3).trans (hge3.trans (hfree_depth f₁))) hloc
  · have hlt3 : IsLocalRing.depth (ModuleCat.of S S) < 3 :=
      hd ▸ by exact_mod_cast (show d < 3 by omega)
    obtain ⟨e₂, he₂⟩ := exists_split_equiv_of_minorsIdeal_eq_top hf₂ d₃ (hm₃ hlt3)
    have hker₃ : LinearMap.ker d₃ = ⊥ := le_bot_iff.mp fun x hx ↦
      (Prod.mk.inj (show (x, (0 : Fin r₂ → S)) = 0 by rw [← he₂ x, hx, map_zero])).1
    let d₂' : (Fin r₂ → S) →ₗ[S] (Fin f₁ → S) :=
      d₂.comp (e₂.symm.toLinearMap.comp (LinearMap.inr S (Fin f₃ → S) (Fin r₂ → S)))
    have hrange_d₂' : LinearMap.range d₂' = LinearMap.range d₂ :=
      range_induced_eq_range d₃ d₂ hcomp₂ e₂ he₂
    have hcomp₁' : d₁.comp d₂' = 0 := LinearMap.ext fun w ↦ LinearMap.congr_fun hcomp₁ _
    by_cases hd2 : 2 ≤ d
    · have hge2 : (2 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of S S) := hd ▸ by exact_mod_cast hd2
      have hH₂' := IsLocalRing.subsingleton_or_depth_eq_zero_of_forall_lt_maximal fun q _ hq ↦
        subsingleton_localized_ker_induced q d₃ d₂ e₂ he₂ (hloc q hq).2.1
      have hH₁' : Subsingleton
          (LinearMap.ker d₁ ⧸ (LinearMap.range d₂').comap (LinearMap.ker d₁).subtype) ∨
          IsLocalRing.depth (ModuleCat.of S
            (LinearMap.ker d₁ ⧸ (LinearMap.range d₂').comap (LinearMap.ker d₁).subtype)) = 0 := by
        rw [hrange_d₂']
        exact IsLocalRing.subsingleton_or_depth_eq_zero_of_forall_lt_maximal fun q _ hq ↦
          IsLocalRing.subsingleton_localizedModule_homology_of_exact_map q.primeCompl d₂ d₁
            (hloc q hq).2.2
      obtain ⟨hker₂', hker₁'⟩ := IsLocalRing.exact_two_of_depth_ge_of_depth_homology_eq_zero
        d₂' d₁ hcomp₁' (hge2.trans (hfree_depth r₂))
        ((by decide : (1 : ℕ∞) ≤ 2).trans (hge2.trans (hfree_depth f₁))) hH₂' hH₁'
      exact ⟨hker₃, (ker_eq_range_iff_ker_induced_eq_bot d₃ d₂ hcomp₂ e₂ he₂).mpr hker₂',
        hrange_d₂' ▸ hker₁'⟩
    · have hlt2 : IsLocalRing.depth (ModuleCat.of S S) < 2 :=
        hd ▸ by exact_mod_cast (show d < 2 by omega)
      obtain ⟨e₁, he₁⟩ := exists_split_equiv_of_minorsIdeal_eq_top hf₁ d₂'
        (hrange_d₂'.symm ▸ hm₂ hlt2)
      have hker₂' : LinearMap.ker d₂' = ⊥ := le_bot_iff.mp fun w hw ↦
        (Prod.mk.inj (show (w, (0 : Fin r₁ → S)) = 0 by rw [← he₁ w, hw, map_zero])).1
      have hker₂ : LinearMap.ker d₂ = LinearMap.range d₃ :=
        (ker_eq_range_iff_ker_induced_eq_bot d₃ d₂ hcomp₂ e₂ he₂).mpr hker₂'
      let d₁' : (Fin r₁ → S) →ₗ[S] (Fin f₀ → S) :=
        d₁.comp (e₁.symm.toLinearMap.comp (LinearMap.inr S (Fin r₂ → S) (Fin r₁ → S)))
      have hrange_d₁' : LinearMap.range d₁' = LinearMap.range d₁ :=
        range_induced_eq_range d₂' d₁ hcomp₁' e₁ he₁
      refine ⟨hker₃, hker₂, ?_⟩
      rw [← hrange_d₂', ker_eq_range_iff_ker_induced_eq_bot d₂' d₁ hcomp₁' e₁ he₁]
      by_cases hd1 : 1 ≤ d
      · have hge1 : (1 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of S S) := hd ▸ by exact_mod_cast hd1
        have hH₁' := IsLocalRing.subsingleton_or_depth_eq_zero_of_forall_lt_maximal fun q _ hq ↦ by
          have hex_d₂' : Function.Exact (LocalizedModule.map q.primeCompl d₂')
              (LocalizedModule.map q.primeCompl d₁) := fun z ↦ by
            refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
            · obtain ⟨v, hv⟩ := ((hloc q hq).2.2 z).mp hz
              induction v using LocalizedModule.induction_on with | h x s =>
              have hx : d₂ x ∈ LinearMap.range d₂' := hrange_d₂'.symm ▸ ⟨x, rfl⟩
              obtain ⟨w, hw⟩ := hx
              exact ⟨LocalizedModule.mk w s, by rw [LocalizedModule.map_mk, hw,
                ← LocalizedModule.map_mk, hv]⟩
            · subst hw
              induction w using LocalizedModule.induction_on with | h x s =>
              rw [LocalizedModule.map_mk, LocalizedModule.map_mk,
                show d₁ (d₂' x) = 0 from LinearMap.congr_fun hcomp₁' x, LocalizedModule.zero_mk]
          exact subsingleton_localized_ker_induced q d₂' d₁ e₁ he₁ hex_d₂'
        exact IsLocalRing.ker_eq_bot_of_one_le_depth d₁' (hge1.trans (hfree_depth r₁)) hH₁'
      · have hlt1 : IsLocalRing.depth (ModuleCat.of S S) < 1 :=
          hd ▸ by exact_mod_cast (show d < 1 by omega)
        exact ker_eq_bot_of_minorsIdeal_eq_top d₁' (hrange_d₁'.symm ▸ hm₁ hlt1)

/-- **Buchsbaum–Eisenbud Acyclicity Criterion (1973, length 3).** Let `R` be a Noetherian
commutative ring and `0 → R^{f₃} →[d₃] R^{f₂} →[d₂] R^{f₁} →[d₁] R^{f₀}` a complex of finite free
`R`-modules. If there exist `r₁, r₂, r₃ : ℕ` with `f₃ = r₃`, `f₂ = r₃ + r₂`, `f₁ = r₂ + r₁` such
that `3 ≤ grade I_{r₃}(d₃)`, `2 ≤ grade I_{r₂}(d₂)`, and `1 ≤ grade I_{r₁}(d₁)`, then the complex
is acyclic (`ker d₃ = ⊥`, `ker d₂ = range d₃`, and `ker d₁ = range d₂`). -/
theorem buchsbaumEisenbud_exact_of_depth_minorsIdeal
    {f₀ f₁ f₂ f₃ r₁ r₂ r₃ : ℕ}
    (hf₃ : f₃ = r₃) (hf₂ : f₂ = r₃ + r₂) (hf₁ : f₁ = r₂ + r₁)
    (d₃ : (Fin f₃ → R) →ₗ[R] (Fin f₂ → R))
    (d₂ : (Fin f₂ → R) →ₗ[R] (Fin f₁ → R))
    (d₁ : (Fin f₁ → R) →ₗ[R] (Fin f₀ → R))
    (hcomp₂ : d₂.comp d₃ = 0) (hcomp₁ : d₁.comp d₂ = 0)
    (hgrade₃ : 3 ≤ ((LinearMap.range d₃).minorsIdeal r₃).depth (ModuleCat.of R R))
    (hgrade₂ : 2 ≤ ((LinearMap.range d₂).minorsIdeal r₂).depth (ModuleCat.of R R))
    (hgrade₁ : 1 ≤ ((LinearMap.range d₁).minorsIdeal r₁).depth (ModuleCat.of R R)) :
    LinearMap.ker d₃ = ⊥ ∧ LinearMap.ker d₂ = LinearMap.range d₃ ∧
      LinearMap.ker d₁ = LinearMap.range d₂ := by
  have hminors_top : ∀ {I : Ideal R} {k : ℕ}, (k : ℕ∞) ≤ I.depth (ModuleCat.of R R) →
      ∀ (p : Ideal R) [p.IsPrime],
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) < k →
      I.map (algebraMap R (Localization.AtPrime p)) = ⊤ := fun {I k} hI p _ hlt ↦ by
    by_contra hne
    have hle := Ideal.map_le_iff_le_comap.mp (IsLocalRing.le_maximalIdeal hne)
    have hIp : I ≤ p := hle.trans_eq (Localization.AtPrime.under_maximalIdeal (I := p))
    have hk := (Ideal.le_depth_iff_forall_prime I (ModuleCat.of R R)).mp hI p hIp
    rw [Ideal.depth_localizedModule_self p] at hk
    exact not_lt_of_ge hk hlt
  have hlocal : ∀ (n : ℕ) (p : Ideal R) [p.IsPrime], p.height = n →
      Function.Injective (LocalizedModule.map p.primeCompl d₃) ∧
      Function.Exact (LocalizedModule.map p.primeCompl d₃) (LocalizedModule.map p.primeCompl d₂) ∧
      Function.Exact (LocalizedModule.map p.primeCompl d₂)
        (LocalizedModule.map p.primeCompl d₁) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p _ hht
      let S := Localization.AtPrime p
      let d₃S := mapFreeLinearMap S d₃
      let d₂S := mapFreeLinearMap S d₂
      let d₁S := mapFreeLinearMap S d₁
      have hcomp₂S : d₂S.comp d₃S = 0 := by
        rw [mapFreeLinearMap_comp, hcomp₂, mapFreeLinearMap_zero]
      have hcomp₁S : d₁S.comp d₂S = 0 := by
        rw [mapFreeLinearMap_comp, hcomp₁, mapFreeLinearMap_zero]
      have hloc_S : ∀ (q : Ideal S) [q.IsPrime], q < IsLocalRing.maximalIdeal S →
          Function.Injective (LocalizedModule.map q.primeCompl d₃S) ∧
          Function.Exact (LocalizedModule.map q.primeCompl d₃S)
            (LocalizedModule.map q.primeCompl d₂S) ∧
          Function.Exact (LocalizedModule.map q.primeCompl d₂S)
            (LocalizedModule.map q.primeCompl d₁S) := by
        intro q _ hq_lt
        let q₀ : Ideal R := q.comap (algebraMap R S)
        have : q₀.IsPrime := Ideal.IsPrime.comap (algebraMap R S)
        have hq₀_lt : q₀ < p := by
          have hord := (IsLocalization.AtPrime.orderIsoOfPrime S p).lt_iff_lt
            (x := ⟨q, inferInstance⟩)
            (y := ⟨IsLocalRing.maximalIdeal S, (IsLocalRing.maximalIdeal.isMaximal S).isPrime⟩)
          exact lt_of_lt_of_eq (hord.mpr hq_lt) (Localization.AtPrime.under_maximalIdeal (I := p))
        have hht_lt : q₀.height < p.height := Ideal.height_strict_mono_of_isPrime_of_isPrime hq₀_lt
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := q₀))
        have hmn : m < n := by rw [← hm, hht] at hht_lt; exact_mod_cast hht_lt
        obtain ⟨hinj₀, hex₂₀, hex₁₀⟩ := ih m hmn q₀ hm.symm
        let T := Localization.AtPrime q
        have : IsLocalization.AtPrime T q₀ :=
          IsLocalization.isLocalization_isLocalization_atPrime_isLocalization p.primeCompl T q
        have htower : ∀ {a b : ℕ} (d : (Fin a → R) →ₗ[R] (Fin b → R)),
            mapFreeLinearMap T (mapFreeLinearMap S d) = mapFreeLinearMap T d := fun d ↦ by
          unfold mapFreeLinearMap
          congr 1
          rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin', Matrix.map_map]
          ext i j
          exact (IsScalarTower.algebraMap_apply R S T _).symm
        have hinjT := (injective_localizedModule_map_iff_injective_mapFreeLinearMap
          q₀.primeCompl T d₃).mp hinj₀
        have hex₂T := (exact_localizedModule_map_iff_exact_mapFreeLinearMap
          q₀.primeCompl T d₃ d₂).mp hex₂₀
        have hex₁T := (exact_localizedModule_map_iff_exact_mapFreeLinearMap
          q₀.primeCompl T d₂ d₁).mp hex₁₀
        rw [← htower d₃] at hinjT hex₂T
        rw [← htower d₂] at hex₂T hex₁T
        rw [← htower d₁] at hex₁T
        exact ⟨(injective_localizedModule_map_iff_injective_mapFreeLinearMap
            q.primeCompl T d₃S).mpr hinjT,
          (exact_localizedModule_map_iff_exact_mapFreeLinearMap q.primeCompl T d₃S d₂S).mpr hex₂T,
          (exact_localizedModule_map_iff_exact_mapFreeLinearMap q.primeCompl T d₂S d₁S).mpr hex₁T⟩
      obtain ⟨hk₃, hk₂, hk₁⟩ := local_buchsbaumEisenbud_step hf₃ hf₂ hf₁ d₃S d₂S d₁S
        hcomp₂S hcomp₁S hloc_S
        (fun hlt ↦ (minorsIdeal_range_mapFreeLinearMap S d₃ r₃).trans (hminors_top hgrade₃ p hlt))
        (fun hlt ↦ (minorsIdeal_range_mapFreeLinearMap S d₂ r₂).trans (hminors_top hgrade₂ p hlt))
        (fun hlt ↦ (minorsIdeal_range_mapFreeLinearMap S d₁ r₁).trans (hminors_top hgrade₁ p hlt))
      exact ⟨(injective_localizedModule_map_iff_injective_mapFreeLinearMap p.primeCompl S d₃).mpr
          (LinearMap.ker_eq_bot.mp hk₃),
        (exact_localizedModule_map_iff_exact_mapFreeLinearMap p.primeCompl S d₃ d₂).mpr
          (LinearMap.exact_iff.mpr hk₂),
        (exact_localizedModule_map_iff_exact_mapFreeLinearMap p.primeCompl S d₂ d₁).mpr
          (LinearMap.exact_iff.mpr hk₁)⟩
  have hmax : ∀ (m : Ideal R) [m.IsMaximal],
      Function.Injective (LocalizedModule.map m.primeCompl d₃) ∧
      Function.Exact (LocalizedModule.map m.primeCompl d₃) (LocalizedModule.map m.primeCompl d₂) ∧
      Function.Exact (LocalizedModule.map m.primeCompl d₂) (LocalizedModule.map m.primeCompl d₁) :=
    fun m _ ↦ by
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := m))
      exact hlocal n m hn.symm
  exact ⟨LinearMap.ker_eq_bot.mpr (injective_of_localized_maximal d₃ fun m _ ↦ (hmax m).1),
    LinearMap.exact_iff.mp (exact_of_localized_maximal d₃ d₂ fun m _ ↦ (hmax m).2.1),
    LinearMap.exact_iff.mp (exact_of_localized_maximal d₂ d₁ fun m _ ↦ (hmax m).2.2)⟩

/-- **Matrix form of the Buchsbaum–Eisenbud Acyclicity Criterion.** Given matrices
`M₃ : Matrix (Fin f₂) (Fin f₃) R`, `M₂ : Matrix (Fin f₁) (Fin f₂) R`,
`M₁ : Matrix (Fin f₀) (Fin f₁) R` over a Noetherian commutative ring `R` satisfying `M₂ * M₃ = 0`,
`M₁ * M₂ = 0`, `f₃ = r₃`, `f₂ = r₃ + r₂`, `f₁ = r₂ + r₁`, and the grade inequalities `≥ 3, 2, 1`
on the ideals generated by all `r_i × r_i` submatrix determinants, the free complex is acyclic. -/
theorem buchsbaumEisenbud_exact_matrix
    {f₀ f₁ f₂ f₃ r₁ r₂ r₃ : ℕ}
    (hf₃ : f₃ = r₃) (hf₂ : f₂ = r₃ + r₂) (hf₁ : f₁ = r₂ + r₁)
    (M₃ : Matrix (Fin f₂) (Fin f₃) R)
    (M₂ : Matrix (Fin f₁) (Fin f₂) R)
    (M₁ : Matrix (Fin f₀) (Fin f₁) R)
    (hcomp₂ : M₂ * M₃ = 0) (hcomp₁ : M₁ * M₂ = 0)
    (hgrade₃ : 3 ≤ (Ideal.span (Set.range fun rc : (Fin r₃ → Fin f₂) × (Fin r₃ → Fin f₃) ↦
      (M₃.submatrix rc.1 rc.2).det)).depth (ModuleCat.of R R))
    (hgrade₂ : 2 ≤ (Ideal.span (Set.range fun rc : (Fin r₂ → Fin f₁) × (Fin r₂ → Fin f₂) ↦
      (M₂.submatrix rc.1 rc.2).det)).depth (ModuleCat.of R R))
    (hgrade₁ : 1 ≤ (Ideal.span (Set.range fun rc : (Fin r₁ → Fin f₀) × (Fin r₁ → Fin f₁) ↦
      (M₁.submatrix rc.1 rc.2).det)).depth (ModuleCat.of R R)) :
    LinearMap.ker M₃.mulVecLin = ⊥ ∧
      LinearMap.ker M₂.mulVecLin = LinearMap.range M₃.mulVecLin ∧
      LinearMap.ker M₁.mulVecLin = LinearMap.range M₂.mulVecLin :=
  buchsbaumEisenbud_exact_of_depth_minorsIdeal hf₃ hf₂ hf₁
    M₃.mulVecLin M₂.mulVecLin M₁.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, hcomp₂, Matrix.mulVecLin_zero])
    (by rw [← Matrix.mulVecLin_mul, hcomp₁, Matrix.mulVecLin_zero])
    (by rwa [Matrix.minorsIdeal_range_eq_span_det_submatrix])
    (by rwa [Matrix.minorsIdeal_range_eq_span_det_submatrix])
    (by rwa [Matrix.minorsIdeal_range_eq_span_det_submatrix])

end BuchsbaumEisenbud

/-! ### 5. Projective Dimension, Perfection, and Cohen–Macaulay Consequences -/

section PerfectionConsequences

variable {R : Type u} [CommRing R]

private lemma hasProjectiveDimensionLE_succ_of_shortExact {A P Q : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] (f : A →ₗ[R] P) (g : P →ₗ[R] Q)
    (hex : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (n : ℕ) [HasProjectiveDimensionLE (ModuleCat.of R A) n] :
    HasProjectiveDimensionLE (ModuleCat.of R Q) (n + 1) := by
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g (LinearMap.ext hex.apply_apply_eq_zero)) hex hf hg
  exact (hS.hasProjectiveDimensionLT_X₃_iff n
    ((IsProjective.iff_projective (P := P)).mp inferInstance)).mpr inferInstance

private lemma hasProjectiveDimensionLE_three_of_exact
    {P₃ P₂ P₁ P₀ Q : Type u}
    [AddCommGroup P₃] [Module R P₃] [Module.Projective R P₃]
    [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂]
    [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
    [AddCommGroup P₀] [Module R P₀] [Module.Projective R P₀]
    [AddCommGroup Q] [Module R Q]
    (d₃ : P₃ →ₗ[R] P₂) (d₂ : P₂ →ₗ[R] P₁) (d₁ : P₁ →ₗ[R] P₀) (π : P₀ →ₗ[R] Q)
    (hker₃ : LinearMap.ker d₃ = ⊥) (hker₂ : LinearMap.ker d₂ = LinearMap.range d₃)
    (hker₁ : LinearMap.ker d₁ = LinearMap.range d₂) (hkerπ : LinearMap.ker π = LinearMap.range d₁)
    (hπ : Function.Surjective π) :
    HasProjectiveDimensionLE (ModuleCat.of R Q) 3 := by
  have : HasProjectiveDimensionLE (ModuleCat.of R P₃) 0 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (P := P₃)).mp inferInstance)
  have hex₂ : Function.Exact d₃ d₂.rangeRestrict := fun x ↦ by
    rw [Subtype.ext_iff]; change x ∈ LinearMap.ker d₂ ↔ x ∈ LinearMap.range d₃; rw [hker₂]
  have : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range d₂)) 1 :=
    hasProjectiveDimensionLE_succ_of_shortExact d₃ d₂.rangeRestrict hex₂
      (LinearMap.ker_eq_bot.mp hker₃) d₂.surjective_rangeRestrict 0
  have hex₁ : Function.Exact (LinearMap.range d₂).subtype d₁.rangeRestrict := fun x ↦ by
    rw [Subtype.ext_iff]
    change x ∈ LinearMap.ker d₁ ↔ x ∈ Set.range (LinearMap.range d₂).subtype
    rw [hker₁]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range d₁)) 2 :=
    hasProjectiveDimensionLE_succ_of_shortExact (LinearMap.range d₂).subtype d₁.rangeRestrict
      hex₁ (LinearMap.range d₂).subtype_injective d₁.surjective_rangeRestrict 1
  have hex₀ : Function.Exact (LinearMap.range d₁).subtype π := fun x ↦ by
    change x ∈ LinearMap.ker π ↔ x ∈ Set.range (LinearMap.range d₁).subtype
    rw [hkerπ]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  exact hasProjectiveDimensionLE_succ_of_shortExact (LinearMap.range d₁).subtype π
    hex₀ (LinearMap.range d₁).subtype_injective hπ 2

/-- Given a length-3 free complex `0 → R^{f₃} →[d₃] R^{f₂} →[d₂] R^{f₁} →[d₁] R` over a Noetherian
ring `R` satisfying `f₃ = r₃`, `f₂ = r₃ + r₂`, `f₁ = r₂ + 1`, `3 ≤ grade I_{r₃}(d₃)`,
`2 ≤ grade I_{r₂}(d₂)`, and `1 ≤ grade (range d₁)`, the quotient `R ⧸ range d₁` has projective
dimension at most `3`. -/
theorem hasProjectiveDimensionLE_quotient_of_buchsbaumEisenbud [IsNoetherianRing R]
    {f₁ f₂ f₃ r₂ r₃ : ℕ}
    (hf₃ : f₃ = r₃) (hf₂ : f₂ = r₃ + r₂) (hf₁ : f₁ = r₂ + 1)
    (d₃ : (Fin f₃ → R) →ₗ[R] (Fin f₂ → R))
    (d₂ : (Fin f₂ → R) →ₗ[R] (Fin f₁ → R))
    (d₁ : (Fin f₁ → R) →ₗ[R] R)
    (hcomp₂ : d₂.comp d₃ = 0) (hcomp₁ : d₁.comp d₂ = 0)
    (hgrade₃ : 3 ≤ ((LinearMap.range d₃).minorsIdeal r₃).depth (ModuleCat.of R R))
    (hgrade₂ : 2 ≤ ((LinearMap.range d₂).minorsIdeal r₂).depth (ModuleCat.of R R))
    (hgrade₁ : 1 ≤ Ideal.depth (LinearMap.range d₁) (ModuleCat.of R R)) :
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ (LinearMap.range d₁ : Ideal R))) 3 := by
  let e₀ : R ≃ₗ[R] (Fin 1 → R) := (LinearEquiv.funUnique (Fin 1) R R).symm
  let d₁' : (Fin f₁ → R) →ₗ[R] (Fin 1 → R) := e₀.toLinearMap.comp d₁
  have hcomp₁' : d₁'.comp d₂ = 0 := LinearMap.ext fun x ↦ by
    have hx : d₁ (d₂ x) = 0 := LinearMap.congr_fun hcomp₁ x
    simp [d₁', hx]
  have hmin₁ : (LinearMap.range d₁').minorsIdeal 1 = (LinearMap.range d₁ : Ideal R) := by
    rw [LinearMap.range_comp, Submodule.minorsIdeal_map_equiv, Ideal.minorsIdeal_one]
  obtain ⟨hker₃, hker₂, hker₁'⟩ := buchsbaumEisenbud_exact_of_depth_minorsIdeal
    (r₁ := 1) hf₃ hf₂ hf₁ d₃ d₂ d₁' hcomp₂ hcomp₁' hgrade₃ hgrade₂ (hmin₁.symm ▸ hgrade₁)
  have hker₁ : LinearMap.ker d₁ = LinearMap.range d₂ := by
    rw [← hker₁']; ext x; simp [d₁']
  exact hasProjectiveDimensionLE_three_of_exact d₃ d₂ d₁
    (Ideal.Quotient.mkₐ R (LinearMap.range d₁ : Ideal R)).toLinearMap hker₃ hker₂ hker₁
    (by ext x; exact Ideal.Quotient.eq_zero_iff_mem) Ideal.Quotient.mk_surjective

/-- **Perfection from a length-3 Buchsbaum–Eisenbud resolution.** If `I = range d₁` is a proper
ideal of grade at least `3` in a Noetherian commutative ring `R` sitting at the end of a length-3
free complex satisfying the Buchsbaum–Eisenbud rank and grade hypotheses, then `I` is perfect
(with `grade I = pd_R(R ⧸ I) = 3`). -/
theorem isPerfect_of_buchsbaumEisenbud [IsNoetherianRing R]
    {f₁ f₂ f₃ r₂ r₃ : ℕ}
    (hf₃ : f₃ = r₃) (hf₂ : f₂ = r₃ + r₂) (hf₁ : f₁ = r₂ + 1)
    (d₃ : (Fin f₃ → R) →ₗ[R] (Fin f₂ → R))
    (d₂ : (Fin f₂ → R) →ₗ[R] (Fin f₁ → R))
    (d₁ : (Fin f₁ → R) →ₗ[R] R)
    (hcomp₂ : d₂.comp d₃ = 0) (hcomp₁ : d₁.comp d₂ = 0)
    (hne : (LinearMap.range d₁ : Ideal R) ≠ ⊤)
    (hgrade₃ : 3 ≤ ((LinearMap.range d₃).minorsIdeal r₃).depth (ModuleCat.of R R))
    (hgrade₂ : 2 ≤ ((LinearMap.range d₂).minorsIdeal r₂).depth (ModuleCat.of R R))
    (hgrade₁ : 3 ≤ Ideal.depth (LinearMap.range d₁) (ModuleCat.of R R)) :
    Ideal.IsPerfect (LinearMap.range d₁) := by
  let I : Ideal R := LinearMap.range d₁
  have hpd_inst : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) 3 :=
    hasProjectiveDimensionLE_quotient_of_buchsbaumEisenbud hf₃ hf₂ hf₁ d₃ d₂ d₁ hcomp₂ hcomp₁
      hgrade₃ hgrade₂ ((by decide : (1 : ℕ∞) ≤ 3).trans hgrade₁)
  have hpd_le : projectiveDimension (ModuleCat.of R (R ⧸ I)) ≤ (3 : ℕ) :=
    (projectiveDimension_le_iff _ 3).mpr hpd_inst
  have hpd_ne : projectiveDimension (ModuleCat.of R (R ⧸ I)) ≠ ⊤ :=
    (hpd_le.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 3))).ne
  exact Ideal.isPerfect_iff.mpr ⟨hne, hpd_ne,
    le_antisymm (Ideal.depth_self_le_projectiveDimension_quotient hne hpd_ne)
      (hpd_le.trans (WithBot.coe_le_coe.mpr hgrade₁))⟩

/-- **Cohen–Macaulayness from a length-3 Buchsbaum–Eisenbud resolution.** Over a Cohen–Macaulay
ring `R`, if `I = range d₁` is a proper ideal of grade at least `3` resolved by a length-3 free
complex satisfying the Buchsbaum–Eisenbud hypotheses, then `R ⧸ I` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_quotient_of_buchsbaumEisenbud [TauCeti.Ring.IsCohenMacaulay R]
    {f₁ f₂ f₃ r₂ r₃ : ℕ}
    (hf₃ : f₃ = r₃) (hf₂ : f₂ = r₃ + r₂) (hf₁ : f₁ = r₂ + 1)
    (d₃ : (Fin f₃ → R) →ₗ[R] (Fin f₂ → R))
    (d₂ : (Fin f₂ → R) →ₗ[R] (Fin f₁ → R))
    (d₁ : (Fin f₁ → R) →ₗ[R] R)
    (hcomp₂ : d₂.comp d₃ = 0) (hcomp₁ : d₁.comp d₂ = 0)
    (hne : (LinearMap.range d₁ : Ideal R) ≠ ⊤)
    (hgrade₃ : 3 ≤ ((LinearMap.range d₃).minorsIdeal r₃).depth (ModuleCat.of R R))
    (hgrade₂ : 2 ≤ ((LinearMap.range d₂).minorsIdeal r₂).depth (ModuleCat.of R R))
    (hgrade₁ : 3 ≤ Ideal.depth (LinearMap.range d₁) (ModuleCat.of R R)) :
    TauCeti.Ring.IsCohenMacaulay (R ⧸ (LinearMap.range d₁ : Ideal R)) :=
  (isPerfect_of_buchsbaumEisenbud hf₃ hf₂ hf₁ d₃ d₂ d₁ hcomp₂ hcomp₁ hne
    hgrade₃ hgrade₂ hgrade₁).isCohenMacaulay_quotient

/-- Matrix wrapper for Buchsbaum–Eisenbud perfection: given `M₁ : Matrix (Fin 1) (Fin f₁) R`,
`M₂ : Matrix (Fin f₁) (Fin f₂) R`, `M₃ : Matrix (Fin f₂) (Fin f₃) R` with
`I = Ideal.span (Set.range (M₁ 0)) ≠ ⊤`, `M₂ * M₃ = 0`, `M₁ * M₂ = 0`, ranks `f₃ = r₃`,
`f₂ = r₃ + r₂`, `f₁ = r₂ + 1`, `3 ≤ grade I_{r₃}(M₃)`, `2 ≤ grade I_{r₂}(M₂)`, and `3 ≤ grade I`,
the free complex resolves `R ⧸ I`, `pd_R(R ⧸ I) ≤ 3`, and `I` is perfect. -/
theorem isPerfect_of_buchsbaumEisenbud_matrix [IsNoetherianRing R]
    {f₁ f₂ f₃ r₂ r₃ : ℕ}
    (hf₃ : f₃ = r₃) (hf₂ : f₂ = r₃ + r₂) (hf₁ : f₁ = r₂ + 1)
    (M₃ : Matrix (Fin f₂) (Fin f₃) R)
    (M₂ : Matrix (Fin f₁) (Fin f₂) R)
    (M₁ : Matrix (Fin 1) (Fin f₁) R)
    (hcomp₂ : M₂ * M₃ = 0) (hcomp₁ : M₁ * M₂ = 0)
    (hne : Ideal.span (Set.range (M₁ 0)) ≠ ⊤)
    (hgrade₃ : 3 ≤ (Ideal.span (Set.range fun rc : (Fin r₃ → Fin f₂) × (Fin r₃ → Fin f₃) ↦
      (M₃.submatrix rc.1 rc.2).det)).depth (ModuleCat.of R R))
    (hgrade₂ : 2 ≤ (Ideal.span (Set.range fun rc : (Fin r₂ → Fin f₁) × (Fin r₂ → Fin f₂) ↦
      (M₂.submatrix rc.1 rc.2).det)).depth (ModuleCat.of R R))
    (hgrade₁ : 3 ≤ (Ideal.span (Set.range (M₁ 0))).depth (ModuleCat.of R R)) :
    LinearMap.ker M₃.mulVecLin = ⊥ ∧
      LinearMap.ker M₂.mulVecLin = LinearMap.range M₃.mulVecLin ∧
      LinearMap.ker M₁.mulVecLin = LinearMap.range M₂.mulVecLin ∧
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ Ideal.span (Set.range (M₁ 0)))) 3 ∧
      (Ideal.span (Set.range (M₁ 0))).IsPerfect := by
  let d₁ : (Fin f₁ → R) →ₗ[R] R := (LinearMap.proj (0 : Fin 1)).comp M₁.mulVecLin
  have hrange : (LinearMap.range d₁ : Ideal R) = Ideal.span (Set.range (M₁ 0)) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · rintro _ ⟨v, rfl⟩
      change (∑ j : Fin f₁, M₁ 0 j * v j) ∈ Ideal.span (Set.range (M₁ 0))
      exact Submodule.sum_mem _ fun j _ ↦
        mul_comm (M₁ 0 j) (v j) ▸ Ideal.mul_mem_left _ (v j) (Ideal.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      classical
      refine ⟨Pi.single j 1, ?_⟩
      change M₁.mulVec (Pi.single j 1) 0 = M₁ 0 j
      simp
  have hmin₁ : (Ideal.span (Set.range fun rc : (Fin 1 → Fin 1) × (Fin 1 → Fin f₁) ↦
      (M₁.submatrix rc.1 rc.2).det)) = Ideal.span (Set.range (M₁ 0)) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨⟨r, c⟩, rfl⟩
      have hr : r 0 = 0 := Subsingleton.elim _ _
      simpa [hr] using Ideal.subset_span (s := Set.range (M₁ 0)) ⟨c 0, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨((fun _ ↦ 0), (fun _ ↦ j)), by simp⟩
  have hcomp₂' : M₂.mulVecLin.comp M₃.mulVecLin = 0 := by
    rw [← Matrix.mulVecLin_mul, hcomp₂, Matrix.mulVecLin_zero]
  have hcomp₁' : d₁.comp M₂.mulVecLin = 0 := by
    change (LinearMap.proj 0).comp (M₁.mulVecLin.comp M₂.mulVecLin) = 0
    rw [← Matrix.mulVecLin_mul, hcomp₁, Matrix.mulVecLin_zero, LinearMap.comp_zero]
  obtain ⟨hk₃, hk₂, hk₁⟩ := buchsbaumEisenbud_exact_matrix (r₁ := 1) hf₃ hf₂ hf₁ M₃ M₂ M₁
    hcomp₂ hcomp₁ hgrade₃ hgrade₂ (hmin₁.symm ▸ ((by decide : (1 : ℕ∞) ≤ 3).trans hgrade₁))
  have hm₃ : 3 ≤ ((LinearMap.range M₃.mulVecLin).minorsIdeal r₃).depth (ModuleCat.of R R) := by
    rwa [Matrix.minorsIdeal_range_eq_span_det_submatrix]
  have hm₂ : 2 ≤ ((LinearMap.range M₂.mulVecLin).minorsIdeal r₂).depth (ModuleCat.of R R) := by
    rwa [Matrix.minorsIdeal_range_eq_span_det_submatrix]
  have hpd := hasProjectiveDimensionLE_quotient_of_buchsbaumEisenbud hf₃ hf₂ hf₁
    M₃.mulVecLin M₂.mulVecLin d₁ hcomp₂' hcomp₁' hm₃ hm₂
    (hrange.symm ▸ ((by decide : (1 : ℕ∞) ≤ 3).trans hgrade₁))
  have hperf := isPerfect_of_buchsbaumEisenbud hf₃ hf₂ hf₁
    M₃.mulVecLin M₂.mulVecLin d₁ hcomp₂' hcomp₁' (hrange.symm ▸ hne) hm₃ hm₂
    (hrange.symm ▸ hgrade₁)
  exact ⟨hk₃, hk₂, hk₁, hrange ▸ hpd, hrange ▸ hperf⟩

end PerfectionConsequences

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

open MvPolynomial

/-- Positive witness: the length-3 Koszul complex for `(X₀, X₁, X₂)` in `R = ℚ[X₀, X₁, X₂]`
satisfies the Buchsbaum–Eisenbud rank and grade hypotheses (`f₃ = 1, f₂ = 3, f₁ = 3, f₀ = 1`,
`r₃ = 1, r₂ = 2, r₁ = 1`), hence is acyclic, `pd_R(R ⧸ (X₀, X₁, X₂)) ≤ 3`, `(X₀, X₁, X₂)` is
perfect, and `R ⧸ (X₀, X₁, X₂)` is Cohen–Macaulay. -/
theorem koszulLengthThree_acyclic_and_isPerfect_rat :
    let R := MvPolynomial (Fin 3) ℚ
    let M₃ : Matrix (Fin 3) (Fin 1) R :=
      Matrix.of fun i _ ↦ match i.1 with | 0 => X 2 | 1 => -X 1 | _ => X 0
    let M₂ : Matrix (Fin 3) (Fin 3) R :=
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => -X 1 | 0, 1 => -X 2
        | 1, 0 => X 0  | 1, 2 => -X 2
        | 2, 1 => X 0  | 2, 2 => X 1
        | _, _ => 0
    let M₁ : Matrix (Fin 1) (Fin 3) R := Matrix.of fun _ j ↦ X j
    let I : Ideal R := Ideal.span (Set.range (M₁ 0))
    LinearMap.ker M₃.mulVecLin = ⊥ ∧
      LinearMap.ker M₂.mulVecLin = LinearMap.range M₃.mulVecLin ∧
      LinearMap.ker M₁.mulVecLin = LinearMap.range M₂.mulVecLin ∧
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) 3 ∧
      I.IsPerfect ∧
      TauCeti.Ring.IsCohenMacaulay (R ⧸ I) := by
  intro R M₃ M₂ M₁ I
  have hcomp₂ : M₂ * M₃ = 0 := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [M₂, M₃, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_three,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring
  have hcomp₁ : M₁ * M₂ = 0 := Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j <;>
      simp only [M₁, M₂, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_three,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring
  let m₀ : Ideal R := Ideal.ofList ([X (0 : Fin 3), X 1, X 2] : List R)
  have hreg : Sequence.IsRegular R ([X (0 : Fin 3), X 1, X 2] : List R) := by
    simpa using MvPolynomial.isRegular_map_X (R := ℚ) ([0, 1, 2] : List (Fin 3)) (by decide)
  have hm₀_depth : m₀.depth (ModuleCat.of R R) = 3 := by
    simpa [m₀] using Ideal.depth_ofList_eq_length_of_isRegular hreg
  have hm₀_le : ∀ J : Ideal R, X (0 : Fin 3) ∈ J → X (1 : Fin 3) ∈ J → X (2 : Fin 3) ∈ J →
      m₀ ≤ J := fun J h0 h1 h2 ↦ by
    refine Ideal.span_le.mpr ?_
    rintro _ hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hI_eq : I = m₀ := le_antisymm
    (Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ by
      fin_cases j <;> exact Ideal.subset_span (by simp [M₁]))
    (hm₀_le I (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
      (Ideal.subset_span ⟨2, rfl⟩))
  have hne : I ≠ ⊤ := fun htop ↦ by
    have hle : I ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 3 → ℚ)) :=
      hI_eq ▸ hm₀_le _ (by simp [RingHom.mem_ker]) (by simp [RingHom.mem_ker])
        (by simp [RingHom.mem_ker])
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    have h0 : MvPolynomial.eval (0 : Fin 3 → ℚ) (1 : R) = 0 := hle h1
    simp at h0
  have hgrade₃ : 3 ≤ (Ideal.span (Set.range fun rc : (Fin 1 → Fin 3) × (Fin 1 → Fin 1) ↦
      (M₃.submatrix rc.1 rc.2).det)).depth (ModuleCat.of R R) := by
    rw [← hm₀_depth]
    refine Ideal.depth_mono (hm₀_le _ ?_ ?_ ?_) _
    · exact Ideal.subset_span ⟨(fun _ ↦ 2, fun _ ↦ 0), by simp [M₃]⟩
    · exact neg_neg (X (1 : Fin 3) : R) ▸ Submodule.neg_mem _
        (Ideal.subset_span ⟨(fun _ ↦ 1, fun _ ↦ 0), by simp [M₃]⟩)
    · exact Ideal.subset_span ⟨(fun _ ↦ 0, fun _ ↦ 0), by simp [M₃]⟩
  have hgrade₂ : 2 ≤ (Ideal.span (Set.range fun rc : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) ↦
      (M₂.submatrix rc.1 rc.2).det)).depth (ModuleCat.of R R) := by
    have hrad : m₀ ≤ (Ideal.span (Set.range fun rc : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) ↦
        (M₂.submatrix rc.1 rc.2).det)).radical := by
      refine hm₀_le _ ⟨2, ?_⟩ ⟨2, ?_⟩ ⟨2, ?_⟩
      · refine Ideal.subset_span ⟨(![1, 2], ![0, 1]), ?_⟩
        simp only [M₂, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
      · rw [show (X (1 : Fin 3) : R) ^ 2 = -(-(X 1 ^ 2)) by ring]
        refine Submodule.neg_mem _ (Ideal.subset_span ⟨(![0, 2], ![0, 2]), ?_⟩)
        simp only [M₂, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_two]; ring
      · refine Ideal.subset_span ⟨(![0, 1], ![1, 2]), ?_⟩
        simp only [M₂, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    exact (by decide : (2 : ℕ∞) ≤ 3).trans <| by
      rw [← Ideal.depth_radical, ← hm₀_depth]; exact Ideal.depth_mono hrad _
  have hgrade₁ : 3 ≤ I.depth (ModuleCat.of R R) := by rw [hI_eq, hm₀_depth]
  obtain ⟨h1, h2, h3, hpd, hperf⟩ := isPerfect_of_buchsbaumEisenbud_matrix
    (r₂ := 2) (r₃ := 1) rfl rfl rfl M₃ M₂ M₁ hcomp₂ hcomp₁ hne hgrade₃ hgrade₂ hgrade₁
  exact ⟨h1, h2, h3, hpd, hperf, hperf.isCohenMacaulay_quotient⟩

/-- Negative sharpness witness: over `R = ℚ[X₀, X₁]`, the length-3 free complex with ranks
`f₃ = 1, f₂ = 2, f₁ = 2, f₀ = 1` (`r₃ = 1, r₂ = 1, r₁ = 1`) given by `M₃ = (X₀, 0)ᵀ`,
`M₂` having `(0, 1)`-entry `X₀` and zeros elsewhere, and `M₁ = (0, X₁)` satisfies `M₂ * M₃ = 0` and
`M₁ * M₂ = 0` and the Buchsbaum–Eisenbud rank condition, yet fails the grade condition
(`grade I₁(M₃) = 1 < 3`) and is not acyclic (`ker M₂ ≠ range M₃`). -/
theorem buchsbaumEisenbud_grade_sharpness_witness_rat :
    let R := MvPolynomial (Fin 2) ℚ
    let M₃ : Matrix (Fin 2) (Fin 1) R :=
      Matrix.of fun i _ ↦ match i.1 with | 0 => X 0 | _ => 0
    let M₂ : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun i j ↦ match i.1, j.1 with | 0, 1 => X 0 | _, _ => 0
    let M₁ : Matrix (Fin 1) (Fin 2) R :=
      Matrix.of fun _ j ↦ match j.1 with | 1 => X 1 | _ => 0
    M₂ * M₃ = 0 ∧ M₁ * M₂ = 0 ∧
      ((LinearMap.range M₃.mulVecLin).minorsIdeal 1).depth (ModuleCat.of R R) = 1 ∧
      LinearMap.ker M₂.mulVecLin ≠ LinearMap.range M₃.mulVecLin := by
  intro R M₃ M₂ M₁
  have hcomp₂ : M₂ * M₃ = 0 := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [M₂, M₃, Matrix.mul_apply, Fin.sum_univ_two]
  have hcomp₁ : M₁ * M₂ = 0 := Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j <;> simp [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hmin₃ : (LinearMap.range M₃.mulVecLin).minorsIdeal 1 =
      Ideal.span ({X (0 : Fin 2)} : Set R) := by
    rw [Matrix.minorsIdeal_range_eq_span_det_submatrix]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨⟨r, c⟩, rfl⟩
      obtain h0 | h1 : r 0 = 0 ∨ r 0 = 1 := by generalize r 0 = i; fin_cases i <;> simp
      · simp [M₃, h0]
      · simp [M₃, h1]
    · rintro _ rfl
      exact Ideal.subset_span ⟨(fun _ ↦ 0, fun _ ↦ 0), by simp [M₃]⟩
  refine ⟨hcomp₂, hcomp₁, hmin₃ ▸ MvPolynomial.depth_span_X (0 : Fin 2), fun heq ↦ ?_⟩
  have hmem : (![1, 0] : Fin 2 → R) ∈ LinearMap.ker M₂.mulVecLin := by
    rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [M₂, Matrix.mulVec, dotProduct]
  obtain ⟨u, hu⟩ := heq ▸ hmem
  have h0 : X (0 : Fin 2) * u 0 = 1 := by
    simpa [M₃, Matrix.mulVec, dotProduct] using congrFun hu 0
  simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) h0

end Witnesses

end RingTheory

