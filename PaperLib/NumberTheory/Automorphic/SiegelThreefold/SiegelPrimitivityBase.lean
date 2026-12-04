/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DVR Content Extraction, Fourier Primitivity, and Constant-Term Congruence Depth

Develops the foundational algebraic content-extraction, strict Fourier-coefficient primitivity,
and constant-term congruence-depth machinery for integral genus-$2$ Siegel modular forms over a
discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **DVR Valuation, Exact Content Extraction, and Strict Primitivity**:
   defines the normalized DVR valuation `fourierPrimVal hϖ x : ℕ∞`, proves unit factorization
   `x = ϖ ^ v * u`, divisibility equivalence `ϖ ^ n ∣ x ↔ n ≤ v_ϖ(x)`, Krull intersection, and
   exact unique content extraction `F = ϖ ^ v • F₀` with certified `v < ⊤` and strictly primitive
   `F₀` (`∃ t₀ ∈ S, IsUnit (eval F₀ t₀)`) on any $\varpi$-saturated Sturm-determined Fourier
   lattice. Specializes to integral sublattices `V_K ∩ 𝒪⟦Λ₂⁺⟧` of formal genus-$2$ Siegel
   $q$-expansions, proving automatic $\varpi$-saturation and Sturm content extraction.
2. **Constant-Term Valuation $\to$ Cuspidal Congruence-Depth Lower Bound**:
   for an integral modular form module `M` with surjective constant-term map `ct : M →ₗ[𝒪] 𝒪`
   (`ct E_bdy = 1`, `S_cusp = ker ct`), Hecke operators `T_q` preserving `S_cusp`, and a primitive
   Hecke eigenform `E ∈ M \ ϖ M` with `ct E ∈ Ideal.span {ϖ ^ e}` (`e ≥ 1`), proves that:
   - `f_cusp = E - ct E • E_bdy ∈ S_cusp` reduces to a strictly nonzero element
     `f̄ ≠ 0` in `S_cusp ⧸ (Ideal.span {ϖ ^ e} • ⊤)`,
   - `M ⧸ (S_cusp ⊔ 𝒪·E) ≃ₗ[𝒪] 𝒪 ⧸ Ideal.span {ct E}` has `Module.length 𝒪 ≥ e`
     (and `< ⊤` whenever `ct E ≠ 0`),
   - `T_q(f_cusp) ≡ λ_E(T_q) • f_cusp (mod ϖ ^ e • S_cusp)` for all `q`,
   - over free `S_cusp`, `λ_E mod ϖ ^ e` descends to a surjective `𝒪`-algebra congruence
     homomorphism `φ̄ : (𝕋 ⧸ Ann_𝕋(S_cusp)) →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e})`.

## Main definitions

* `fourierPrimVal`, `fourierPrimMinVal`, `FourierPrimIsPrimitive`: DVR valuation in `ℕ∞`,
  minimal valuation over a finite Sturm set `S`, and strict primitivity predicate.
* `fourierPrimIntegralLattice`, `fourierPrimSiegelEval`: saturated $\mathcal{O}$-integral
  sublattice $V_K \cap \mathcal{O}\llbracket \Lambda_2^+ \rrbracket$ and its evaluation map.
* `siegelPrimCuspApprox`, `siegelPrimCuspHeckeRestrict`, `siegelPrimCongruenceQuotEquiv`:
  canonical cuspidal approximation $f_{\mathrm{cusp}} = E - \mathrm{ct}(E) E_{\mathrm{bdy}}$,
  restricted cuspidal Hecke action, and quotient isomorphism
  $M / (S_{\mathrm{cusp}} + \mathcal{O} E) \simeq \mathcal{O} / (\mathrm{ct}(E))$.

## Main results

* `fourierPrim_content_extract`, `fourierPrim_integralLattice_saturated`,
  `fourierPrim_siegelQExp_integralLattice_extract`: exact unique DVR content extraction
  $F = \varpi^v \cdot F_0$ with strictly primitive $F_0$ and certified $v < \infty$.
* `siegelPrim_not_mem_smul_of_unit_coeff`, `fourierPrim_not_mem_smul_of_isPrimitive`:
  unit-coefficient primitivity criterion.
* `siegelPrim_eisenstein_congruence_depth`, `siegelPrim_cuspidal_hecke_congruenceHom`:
  nonzero cuspidal reduction $\bar{f} \ne 0$, exact quotient colength lower bound $\ge e$,
  mod-$\varpi^e$ cuspidal Hecke congruence, and surjective cuspidal congruence homomorphism.

## References

* J.-P. Serre, *Formes modulaires et fonctions zêta $p$-adiques*, in *Modular Functions of One
  Variable III*, Lecture Notes in Math. **350**, Springer, Berlin, 1973, 191--268.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse Math. Grenzgeb.
  (3) **22**, Springer, Berlin, 1990.
* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. Éc. Norm. Supér.
  (4) **19** (1986), 231--273.
* E. Urban, *Selmer groups and the Eisenstein--Klingen ideal*, Duke Math. J. **106** (2001),
  485--525.
-/

public section

noncomputable section

open IsDiscreteValuationRing
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. DVR Valuation, Content Extraction, and Strict Primitivity on Sturm-Determined Lattices -/

section DvrContentExtraction

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- Normalized DVR valuation `v_ϖ(x) ∈ ℕ∞` with respect to a uniformizer `ϖ` (`Irreducible ϖ`),
taking value `⊤` at `0` and the unique natural exponent `n` with `(x) = (ϖ^n)` when `x ≠ 0`. -/
@[expose]
def fourierPrimVal {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : 𝒪) : ℕ∞ :=
  let _ := Classical.dec (x = 0)
  if hx : x = 0 then ⊤
  else ((ideal_eq_span_pow_irreducible (mt Ideal.span_singleton_eq_bot.mp hx) hϖ).choose : ℕ∞)

/-- Valuation of `0` is `⊤`. -/
@[simp]
theorem fourierPrim_val_zero {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    fourierPrimVal hϖ 0 = ⊤ := by
  classical
  simp [fourierPrimVal]

/-- `fourierPrimVal hϖ x < ⊤` holds if and only if `x ≠ 0`. -/
theorem fourierPrim_val_lt_top_iff {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : 𝒪) :
    fourierPrimVal hϖ x < ⊤ ↔ x ≠ 0 := by
  classical
  by_cases hx : x = 0
  · subst hx
    simp [fourierPrimVal]
  · simp [fourierPrimVal, hx, ENat.natCast_lt_top]

/-- `Ideal.span {x} = Ideal.span {ϖ ^ (fourierPrimVal hϖ x).toNat}` for every nonzero `x : 𝒪`. -/
theorem fourierPrim_span_eq_pow_toNat {ϖ : 𝒪} (hϖ : Irreducible ϖ) {x : 𝒪} (hx : x ≠ 0) :
    Ideal.span {x} = Ideal.span {ϖ ^ (fourierPrimVal hϖ x).toNat} := by
  classical
  have hv : fourierPrimVal hϖ x =
      ((ideal_eq_span_pow_irreducible (mt Ideal.span_singleton_eq_bot.mp hx) hϖ).choose : ℕ∞) := by
    simp [fourierPrimVal, hx]
  rw [hv, ENat.toNat_natCast]
  exact (ideal_eq_span_pow_irreducible (mt Ideal.span_singleton_eq_bot.mp hx) hϖ).choose_spec

private theorem dvr_span_pow_inj {ϖ : 𝒪} (hϖ : Irreducible ϖ) {a b : ℕ}
    (h : Ideal.span {ϖ ^ a} = Ideal.span {ϖ ^ b}) : a = b := by
  have hmax : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} :=
    (irreducible_iff_uniformizer ϖ).mp hϖ
  have ha : Ideal.span {ϖ ^ a} = IsLocalRing.maximalIdeal 𝒪 ^ a := by
    rw [hmax, Ideal.span_singleton_pow]
  have hb : Ideal.span {ϖ ^ b} = IsLocalRing.maximalIdeal 𝒪 ^ b := by
    rw [hmax, Ideal.span_singleton_pow]
  have hlen := (Submodule.quotEquivOfEq _ _ (ha.symm.trans (h.trans hb))).length_eq
  rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 a, dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 b,
    dvr_length_quot_maximalIdeal 𝒪, mul_one, mul_one, ENat.natCast_inj] at hlen
  exact hlen

/-- Exact unit factorization `x = ϖ ^ v * u` for nonzero `x : 𝒪` at `v = (v_ϖ(x)).toNat`. -/
theorem fourierPrim_exists_unit_mul {ϖ : 𝒪} (hϖ : Irreducible ϖ) {x : 𝒪} (hx : x ≠ 0) :
    ∃ u : 𝒪ˣ, x = ϖ ^ (fourierPrimVal hϖ x).toNat * (u : 𝒪) := by
  have hsp := fourierPrim_span_eq_pow_toNat hϖ hx
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hsp.symm
  exact ⟨u, hu.symm⟩

/-- Characterization of `fourierPrimVal hϖ x = (n : ℕ∞)` via `x = ϖ ^ n * u` with `u : 𝒪ˣ`. -/
theorem fourierPrim_val_eq_coe_iff {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : 𝒪) (n : ℕ) :
    fourierPrimVal hϖ x = (n : ℕ∞) ↔ ∃ u : 𝒪ˣ, x = ϖ ^ n * (u : 𝒪) := by
  constructor
  · intro hv
    have hx : x ≠ 0 := (fourierPrim_val_lt_top_iff hϖ x).mp (hv ▸ ENat.natCast_lt_top n)
    obtain ⟨u, hu⟩ := fourierPrim_exists_unit_mul hϖ hx
    rw [hv, ENat.toNat_natCast] at hu
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩
    have hx : ϖ ^ n * (u : 𝒪) ≠ 0 := mul_ne_zero (pow_ne_zero n hϖ.ne_zero) u.ne_zero
    have hsp1 := fourierPrim_span_eq_pow_toNat hϖ hx
    have hsp2 : Ideal.span {ϖ ^ n * (u : 𝒪)} = Ideal.span {ϖ ^ n} :=
      Ideal.span_singleton_mul_right_unit u.isUnit (ϖ ^ n)
    have hnat : (fourierPrimVal hϖ (ϖ ^ n * (u : 𝒪))).toNat = n :=
      dvr_span_pow_inj hϖ (hsp1.symm.trans hsp2)
    have hlt : fourierPrimVal hϖ (ϖ ^ n * (u : 𝒪)) ≠ ⊤ :=
      ((fourierPrim_val_lt_top_iff hϖ _).mpr hx).ne
    rw [← ENat.natCast_toNat hlt, hnat]

/-- Divisibility by `ϖ ^ n` is equivalent to `(n : ℕ∞) ≤ fourierPrimVal hϖ x`. -/
theorem fourierPrim_pow_dvd_iff {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : 𝒪) (n : ℕ) :
    ϖ ^ n ∣ x ↔ (n : ℕ∞) ≤ fourierPrimVal hϖ x := by
  by_cases hx : x = 0
  · subst hx
    simp [fourierPrim_val_zero]
  · have hlt : fourierPrimVal hϖ x ≠ ⊤ := ((fourierPrim_val_lt_top_iff hϖ x).mpr hx).ne
    set k := (fourierPrimVal hϖ x).toNat
    have hk_eq : fourierPrimVal hϖ x = (k : ℕ∞) := (ENat.natCast_toNat hlt).symm
    have hsp := fourierPrim_span_eq_pow_toNat hϖ hx
    have hmax : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} :=
      (irreducible_iff_uniformizer ϖ).mp hϖ
    rw [hk_eq, ENat.natCast_le_natCast, ← Ideal.span_singleton_le_span_singleton, hsp]
    have h1 : Ideal.span {ϖ ^ k} = IsLocalRing.maximalIdeal 𝒪 ^ k := by
      rw [hmax, Ideal.span_singleton_pow]
    have h2 : Ideal.span {ϖ ^ n} = IsLocalRing.maximalIdeal 𝒪 ^ n := by
      rw [hmax, Ideal.span_singleton_pow]
    rw [h1, h2, dvr_ideal_le_iff_length_quot_ge,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 n,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k,
      dvr_length_quot_maximalIdeal 𝒪, mul_one, mul_one, ENat.natCast_le_natCast]

/-- Valuation zero is equivalent to being a unit. -/
theorem fourierPrim_val_eq_zero_iff {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : 𝒪) :
    fourierPrimVal hϖ x = 0 ↔ IsUnit x := by
  have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
  rw [h0, fourierPrim_val_eq_coe_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rw [pow_zero, one_mul]
    exact u.isUnit
  · intro hu
    exact ⟨hu.unit, by rw [pow_zero, one_mul, hu.unit_spec]⟩

private theorem fourierPrim_not_mem_span_iff_isUnit {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : 𝒪) :
    x ∉ Ideal.span {ϖ} ↔ IsUnit x := by
  rw [← (irreducible_iff_uniformizer ϖ).mp hϖ, IsLocalRing.notMem_maximalIdeal]

/-- Scaling by `ϖ ^ n` shifts `fourierPrimVal` by `n`. -/
theorem fourierPrim_val_pow_mul {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) (x : 𝒪) :
    fourierPrimVal hϖ (ϖ ^ n * x) = (n : ℕ∞) + fourierPrimVal hϖ x := by
  by_cases hx : x = 0
  · subst hx
    simp [fourierPrim_val_zero]
  · obtain ⟨u, hu⟩ := fourierPrim_exists_unit_mul hϖ hx
    have hlt : fourierPrimVal hϖ x ≠ ⊤ := ((fourierPrim_val_lt_top_iff hϖ x).mpr hx).ne
    set k := (fourierPrimVal hϖ x).toNat
    have hk_eq : fourierPrimVal hϖ x = (k : ℕ∞) := (ENat.natCast_toNat hlt).symm
    have hmul : ϖ ^ n * x = ϖ ^ (n + k) * (u : 𝒪) := by
      rw [hu, pow_add, mul_assoc]
    rw [hk_eq, ← Nat.cast_add, fourierPrim_val_eq_coe_iff]
    exact ⟨u, hmul⟩

/-- Krull intersection in a DVR: if `ϖ ^ n ∣ x` for every `n : ℕ`, then `x = 0`. -/
theorem fourierPrim_eq_zero_of_forall_pow_dvd {ϖ : 𝒪} (hϖ : Irreducible ϖ) {x : 𝒪}
    (hdvd : ∀ n : ℕ, ϖ ^ n ∣ x) : x = 0 := by
  by_contra hx
  have hlt : fourierPrimVal hϖ x ≠ ⊤ := ((fourierPrim_val_lt_top_iff hϖ x).mpr hx).ne
  set k := (fourierPrimVal hϖ x).toNat
  have hle := (fourierPrim_pow_dvd_iff hϖ x (k + 1)).mp (hdvd (k + 1))
  rw [← ENat.natCast_toNat hlt, ENat.natCast_le_natCast] at hle
  omega

/-- Minimal DVR valuation `min_{t ∈ S} v_ϖ(eval F t)` of a Fourier expansion `F : M` over a finite
Sturm determining set `S : Finset T`. -/
@[expose]
def fourierPrimMinVal {T M : Type*} [AddCommGroup M] [Module 𝒪 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (eval : M →ₗ[𝒪] (T → 𝒪)) (S : Finset T) (F : M) : ℕ∞ :=
  S.inf (fun t ↦ fourierPrimVal hϖ (eval F t))

/-- Strict primitivity predicate on a Sturm-determined Fourier lattice: at least one coefficient
in `S` lies outside `Ideal.span {ϖ}` (equivalently is a unit in `𝒪ˣ`). -/
@[expose]
def FourierPrimIsPrimitive {T M : Type*} [AddCommGroup M] [Module 𝒪 M]
    (ϖ : 𝒪) (eval : M →ₗ[𝒪] (T → 𝒪)) (S : Finset T) (F : M) : Prop :=
  ∃ t ∈ S, eval F t ∉ Ideal.span {ϖ}

/-- Strict primitivity is equivalent to having a unit Fourier coefficient in `S`. -/
theorem fourierPrim_isPrimitive_iff_exists_unit {T M : Type*} [AddCommGroup M] [Module 𝒪 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (eval : M →ₗ[𝒪] (T → 𝒪)) (S : Finset T) (F : M) :
    FourierPrimIsPrimitive ϖ eval S F ↔ ∃ t ∈ S, IsUnit (eval F t) := by
  refine ⟨fun ⟨t, ht, hnot⟩ ↦ ⟨t, ht, (fourierPrim_not_mem_span_iff_isUnit hϖ _).mp hnot⟩,
    fun ⟨t, ht, hu⟩ ↦ ⟨t, ht, (fourierPrim_not_mem_span_iff_isUnit hϖ _).mpr hu⟩⟩

/-- Any element `F : M` with a unit `𝒪`-linear coordinate lies outside `Ideal.span {ϖ} • ⊤`. -/
theorem siegelPrim_not_mem_smul_of_unit_coeff {M : Type*} [AddCommGroup M] [Module 𝒪 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (coeff : M →ₗ[𝒪] 𝒪) {F : M} (hu : IsUnit (coeff F)) :
    F ∉ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 M) := by
  intro hmem
  rw [Submodule.ideal_span_singleton_smul] at hmem
  rcases (Submodule.mem_smul_pointwise_iff_exists F ϖ ⊤).mp hmem with ⟨G, -, hG⟩
  have hc : coeff F = ϖ * coeff G := by
    rw [← hG, map_smul, smul_eq_mul]
  have hmem_span : coeff F ∈ Ideal.span {ϖ} := Ideal.mem_span_singleton.mpr ⟨coeff G, hc⟩
  exact (fourierPrim_not_mem_span_iff_isUnit hϖ (coeff F)).mpr hu hmem_span

/-- Every strictly primitive element `F` of a Fourier lattice lies outside `Ideal.span {ϖ} • ⊤`. -/
theorem fourierPrim_not_mem_smul_of_isPrimitive {T M : Type*} [AddCommGroup M] [Module 𝒪 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (eval : M →ₗ[𝒪] (T → 𝒪)) (S : Finset T) {F : M}
    (hprim : FourierPrimIsPrimitive ϖ eval S F) :
    F ∉ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 M) := by
  obtain ⟨t, -, hu⟩ := (fourierPrim_isPrimitive_iff_exists_unit hϖ eval S F).mp hprim
  exact siegelPrim_not_mem_smul_of_unit_coeff hϖ ((LinearMap.proj t).comp eval) hu

/-- **Exact DVR Content Extraction & Strict Primitivity Theorem**:
given a DVR `𝒪` with uniformizer `ϖ`, an `𝒪`-module `M` of formal Fourier expansions with
evaluation `eval : M →ₗ[𝒪] (T → 𝒪)`, a finite Sturm determining set `S : Finset T` on which
`eval` is injective (`hSturm`), and `ϖ`-saturation on `S` (`hSat`), every nonzero `F : M` has
strictly finite minimal valuation `v = fourierPrimMinVal hϖ eval S F < ⊤` and factors **uniquely**
as `F = ϖ ^ v.toNat • F₀` with `F₀ : M` strictly primitive (`∃ t₀ ∈ S, IsUnit (eval F₀ t₀)`). -/
theorem fourierPrim_content_extract {T M : Type*} [AddCommGroup M] [Module 𝒪 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (eval : M →ₗ[𝒪] (T → 𝒪)) (S : Finset T)
    (hSturm : ∀ F : M, (∀ t ∈ S, eval F t = 0) → F = 0)
    (hSat : ∀ F : M, (∀ t ∈ S, ϖ ∣ eval F t) → ∃ G : M, F = ϖ • G)
    {F : M} (hF : F ≠ 0) :
    let v_enat := fourierPrimMinVal hϖ eval S F
    v_enat < ⊤ ∧
      ∃ F₀ : M,
        F = ϖ ^ v_enat.toNat • F₀ ∧
        FourierPrimIsPrimitive ϖ eval S F₀ ∧
        (∃ t₀ ∈ S, IsUnit (eval F₀ t₀)) ∧
        ∀ (v' : ℕ) (F₀' : M), F = ϖ ^ v' • F₀' →
          FourierPrimIsPrimitive ϖ eval S F₀' → v' = v_enat.toNat ∧ F₀' = F₀ := by
  classical
  have hne_coeff : ∃ t ∈ S, eval F t ≠ 0 := by
    by_contra! hall
    exact hF (hSturm F hall)
  obtain ⟨t_nz, ht_nz, hval_nz⟩ := hne_coeff
  have hS_ne : S.Nonempty := ⟨t_nz, ht_nz⟩
  have hmin_lt : fourierPrimMinVal hϖ eval S F < ⊤ := by
    refine lt_of_le_of_lt (Finset.inf_le ht_nz) ?_
    exact (fourierPrim_val_lt_top_iff hϖ _).mpr hval_nz
  obtain ⟨t₀, ht₀, hmin_eq⟩ :
      ∃ t₀ ∈ S, fourierPrimVal hϖ (eval F t₀) = fourierPrimMinVal hϖ eval S F := by
    obtain ⟨t₀, ht₀, hle⟩ := Finset.exists_min_image S (fun t ↦ fourierPrimVal hϖ (eval F t)) hS_ne
    refine ⟨t₀, ht₀, le_antisymm ?_ (Finset.inf_le ht₀)⟩
    exact Finset.le_inf hle
  set v : ℕ := (fourierPrimMinVal hϖ eval S F).toNat
  have hv_cast : (v : ℕ∞) = fourierPrimMinVal hϖ eval S F := ENat.natCast_toNat hmin_lt.ne
  have hpow_dvd : ∀ t ∈ S, ϖ ^ v ∣ eval F t := fun t ht ↦ by
    rw [fourierPrim_pow_dvd_iff hϖ, hv_cast]
    exact Finset.inf_le ht
  have hcancel_smul : ∀ (c : 𝒪) (x y : M), c ≠ 0 → c • x = c • y → x = y := by
    intro c x y hc hxy
    rw [← sub_eq_zero]
    apply hSturm (x - y)
    intro t _
    have hev : c * eval x t = c * eval y t := by
      have := congrFun (congrArg eval hxy) t
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using this
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact mul_left_cancel₀ hc hev
  have hex_div : ∀ n : ℕ, ∀ G : M, (∀ t ∈ S, ϖ ^ n ∣ eval G t) → ∃ H : M, G = ϖ ^ n • H := by
    intro n
    induction n with
    | zero =>
      intro G _
      exact ⟨G, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro G hG
      have h1 : ∀ t ∈ S, ϖ ∣ eval G t := fun t ht ↦
        dvd_trans ⟨ϖ ^ n, by rw [pow_succ']⟩ (hG t ht)
      obtain ⟨G₁, hG₁⟩ := hSat G h1
      have hG₁_dvd : ∀ t ∈ S, ϖ ^ n ∣ eval G₁ t := fun t ht ↦ by
        obtain ⟨c, hc⟩ := hG t ht
        have heq : ϖ * eval G₁ t = ϖ * (ϖ ^ n * c) := by
          have hstep : eval G t = ϖ * eval G₁ t := by
            rw [hG₁, map_smul, Pi.smul_apply, smul_eq_mul]
          rw [← hstep, hc, pow_succ', mul_assoc]
        exact ⟨c, mul_left_cancel₀ hϖ.ne_zero heq⟩
      obtain ⟨H, hH⟩ := ih G₁ hG₁_dvd
      refine ⟨H, ?_⟩
      rw [hG₁, hH, smul_smul, ← pow_succ']
  obtain ⟨F₀, hF₀⟩ := hex_div v F hpow_dvd
  have ht₀_val : fourierPrimVal hϖ (eval F₀ t₀) = 0 := by
    have hev : eval F t₀ = ϖ ^ v * eval F₀ t₀ := by
      rw [hF₀, map_smul, Pi.smul_apply, smul_eq_mul]
    have hv_eq : (v : ℕ∞) + fourierPrimVal hϖ (eval F₀ t₀) = (v : ℕ∞) := by
      rw [← fourierPrim_val_pow_mul hϖ v (eval F₀ t₀), ← hev, hmin_eq, ← hv_cast]
    cases h : fourierPrimVal hϖ (eval F₀ t₀) with
    | top =>
      rw [h, add_top] at hv_eq
      exact absurd hv_eq (ENat.natCast_ne_top v).symm
    | coe a =>
      rw [h, ← Nat.cast_add, ENat.natCast_inj] at hv_eq
      have ha : a = 0 := by omega
      simp [ha]
  have ht₀_unit : IsUnit (eval F₀ t₀) := (fourierPrim_val_eq_zero_iff hϖ _).mp ht₀_val
  have hprim : FourierPrimIsPrimitive ϖ eval S F₀ :=
    (fourierPrim_isPrimitive_iff_exists_unit hϖ eval S F₀).mpr ⟨t₀, ht₀, ht₀_unit⟩
  refine ⟨hmin_lt, F₀, hF₀, hprim, ⟨t₀, ht₀, ht₀_unit⟩, ?_⟩
  intro v' F₀' hF₀' hprim'
  obtain ⟨t₁, ht₁, ht₁_unit⟩ := (fourierPrim_isPrimitive_iff_exists_unit hϖ eval S F₀').mp hprim'
  have ht₁_val : fourierPrimVal hϖ (eval F₀' t₁) = 0 :=
    (fourierPrim_val_eq_zero_iff hϖ _).mpr ht₁_unit
  have hv_le_v' : v ≤ v' := by
    have h1 : (v : ℕ∞) ≤ fourierPrimVal hϖ (eval F t₁) := by
      rw [hv_cast]
      exact Finset.inf_le ht₁
    have h2 : eval F t₁ = ϖ ^ v' * eval F₀' t₁ := by
      rw [hF₀', map_smul, Pi.smul_apply, smul_eq_mul]
    rw [h2, fourierPrim_val_pow_mul hϖ v', ht₁_val, add_zero, ENat.natCast_le_natCast] at h1
    exact h1
  have hv'_le_v : v' ≤ v := by
    have h2 : eval F t₀ = ϖ ^ v' * eval F₀' t₀ := by
      rw [hF₀', map_smul, Pi.smul_apply, smul_eq_mul]
    have h1 : (v' : ℕ∞) ≤ fourierPrimVal hϖ (eval F t₀) := by
      rw [h2, fourierPrim_val_pow_mul hϖ v']
      exact le_self_add
    rw [hmin_eq, ← hv_cast, ENat.natCast_le_natCast] at h1
    exact h1
  have hv_eq : v' = v := le_antisymm hv'_le_v hv_le_v'
  subst hv_eq
  refine ⟨rfl, hcancel_smul (ϖ ^ v) F₀' F₀ (pow_ne_zero v hϖ.ne_zero) (hF₀'.symm.trans hF₀)⟩

/-- Integral $\mathcal{O}$-lattice `V ∩ 𝒪⟦Λ₂⁺⟧` inside `SiegelQExp 𝒪` cut out by a $K$-subspace
`V : Submodule K (SiegelQExp K)` along an algebra map `𝒪 → K`. -/
@[expose]
def fourierPrimIntegralLattice {K : Type*} [Field K] [Algebra 𝒪 K]
    (V : Submodule K (SiegelQExp K)) : Submodule 𝒪 (SiegelQExp 𝒪) where
  carrier := { F | SiegelQExp.map (algebraMap 𝒪 K) F ∈ V }
  add_mem' {F G} hF hG := by
    change SiegelQExp.map (algebraMap 𝒪 K) (F + G) ∈ V
    rw [map_add]
    exact V.add_mem hF hG
  zero_mem' := by
    change SiegelQExp.map (algebraMap 𝒪 K) 0 ∈ V
    rw [map_zero]
    exact V.zero_mem
  smul_mem' c {F} hF := by
    change SiegelQExp.map (algebraMap 𝒪 K) (c • F) ∈ V
    have hsm : SiegelQExp.map (algebraMap 𝒪 K) (c • F) =
        algebraMap 𝒪 K c • SiegelQExp.map (algebraMap 𝒪 K) F := by
      ext T
      simp [SiegelQExp.coeff_map, SiegelQExp.coeff_smul]
    rw [hsm]
    exact V.smul_mem (algebraMap 𝒪 K c) hF

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] in
/-- Every integral Siegel $q$-expansion lattice `V ∩ 𝒪⟦Λ₂⁺⟧` is automatically `ϖ`-saturated
inside `SiegelQExp 𝒪` whenever `algebraMap 𝒪 K` is injective and `ϖ ≠ 0`. -/
theorem fourierPrim_integralLattice_saturated {K : Type*} [Field K] [Algebra 𝒪 K]
    (hinj : Function.Injective (algebraMap 𝒪 K)) (V : Submodule K (SiegelQExp K))
    {ϖ : 𝒪} (hϖ_ne : ϖ ≠ 0) {F : SiegelQExp 𝒪}
    (hF : F ∈ fourierPrimIntegralLattice (𝒪 := 𝒪) V) {G : SiegelQExp 𝒪} (hFG : F = ϖ • G) :
    G ∈ fourierPrimIntegralLattice (𝒪 := 𝒪) V := by
  change SiegelQExp.map (algebraMap 𝒪 K) G ∈ V
  have hϖK : algebraMap 𝒪 K ϖ ≠ 0 := fun h0 ↦ hϖ_ne (hinj (h0.trans (map_zero _).symm))
  have hmap : SiegelQExp.map (algebraMap 𝒪 K) F =
      algebraMap 𝒪 K ϖ • SiegelQExp.map (algebraMap 𝒪 K) G := by
    ext T
    rw [hFG]
    simp [SiegelQExp.coeff_map, SiegelQExp.coeff_smul]
  have hG_eq : SiegelQExp.map (algebraMap 𝒪 K) G =
      (algebraMap 𝒪 K ϖ)⁻¹ • SiegelQExp.map (algebraMap 𝒪 K) F := by
    rw [hmap, smul_smul, inv_mul_cancel₀ hϖK, one_smul]
  rw [hG_eq]
  exact V.smul_mem (algebraMap 𝒪 K ϖ)⁻¹ hF

/-- Evaluation of elements of a `SiegelQExp 𝒪` submodule as functions `HalfIntSym2Pos → 𝒪`. -/
@[expose]
def fourierPrimSiegelEval (L : Submodule 𝒪 (SiegelQExp 𝒪)) :
    L →ₗ[𝒪] (HalfIntSym2Pos → 𝒪) where
  toFun F T := F.1.coeff T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Genus-$2$ Siegel $q$-Expansion Lattice Content Extraction**:
for any $K$-subspace `V : Submodule K (SiegelQExp K)` (with injective `𝒪 ↪ K`) and any finite
mod-`ϖ` Sturm determining set `S : Finset HalfIntSym2Pos` on `L = fourierPrimIntegralLattice V`,
every nonzero `F ∈ L` has strictly finite minimal valuation `v < ⊤` on `S` and factors uniquely as
`F = ϖ ^ v.toNat • F₀` with `F₀ ∈ L` and `∃ t₀ ∈ S, IsUnit (F₀.1.coeff t₀)`. -/
theorem fourierPrim_siegelQExp_integralLattice_extract {K : Type*} [Field K] [Algebra 𝒪 K]
    (hinj : Function.Injective (algebraMap 𝒪 K)) (V : Submodule K (SiegelQExp K))
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (S : Finset HalfIntSym2Pos)
    (hSturmMod : ∀ F : fourierPrimIntegralLattice (𝒪 := 𝒪) V,
      (∀ t ∈ S, F.1.coeff t ∈ Ideal.span {ϖ}) →
        ∀ t : HalfIntSym2Pos, F.1.coeff t ∈ Ideal.span {ϖ})
    {F : fourierPrimIntegralLattice (𝒪 := 𝒪) V} (hF : F ≠ 0) :
    let L := fourierPrimIntegralLattice (𝒪 := 𝒪) V
    let eval := fourierPrimSiegelEval L
    let v_enat := fourierPrimMinVal hϖ eval S F
    v_enat < ⊤ ∧
      ∃ F₀ : L,
        F = ϖ ^ v_enat.toNat • F₀ ∧
        FourierPrimIsPrimitive ϖ eval S F₀ ∧
        (∃ t₀ ∈ S, IsUnit (F₀.1.coeff t₀)) ∧
        ∀ (v' : ℕ) (F₀' : L), F = ϖ ^ v' • F₀' →
          FourierPrimIsPrimitive ϖ eval S F₀' → v' = v_enat.toNat ∧ F₀' = F₀ := by
  let L := fourierPrimIntegralLattice (𝒪 := 𝒪) V
  let eval := fourierPrimSiegelEval L
  have hSat : ∀ G : L, (∀ t ∈ S, ϖ ∣ eval G t) → ∃ H : L, G = ϖ • H := by
    intro G hG
    have hall : ∀ t : HalfIntSym2Pos, ϖ ∣ G.1.coeff t := fun t ↦
      Ideal.mem_span_singleton.mp
        (hSturmMod G (fun s hs ↦ Ideal.mem_span_singleton.mpr (hG s hs)) t)
    let Hq : SiegelQExp 𝒪 := ⟨fun t ↦ (hall t).choose⟩
    have hGH : G.1 = ϖ • Hq := by
      ext t
      exact (hall t).choose_spec
    have hH_mem : Hq ∈ L := fourierPrim_integralLattice_saturated hinj V hϖ.ne_zero G.2 hGH
    exact ⟨⟨Hq, hH_mem⟩, Subtype.ext hGH⟩
  have hSturm : ∀ G : L, (∀ t ∈ S, eval G t = 0) → G = 0 := by
    intro G hG
    have hdvd_all : ∀ n : ℕ, ∃ H : L, G = ϖ ^ n • H := by
      intro n
      induction n with
      | zero => exact ⟨G, by rw [pow_zero, one_smul]⟩
      | succ n ih =>
        obtain ⟨H, hH⟩ := ih
        have hH_zero : ∀ t ∈ S, eval H t = 0 := fun t ht ↦ by
          have h0 : ϖ ^ n * eval H t = 0 := by
            have := hG t ht
            rwa [hH, map_smul, Pi.smul_apply, smul_eq_mul] at this
          exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hϖ.ne_zero)
        obtain ⟨H', hH'⟩ := hSat H (fun t ht ↦ by rw [hH_zero t ht]; exact dvd_zero ϖ)
        refine ⟨H', ?_⟩
        rw [hH, hH', smul_smul, ← pow_succ]
    apply Subtype.ext
    ext T
    apply fourierPrim_eq_zero_of_forall_pow_dvd hϖ
    intro n
    obtain ⟨H, hH⟩ := hdvd_all n
    refine ⟨H.1.coeff T, ?_⟩
    have := congrArg (fun X : L ↦ X.1.coeff T) hH
    simpa [SiegelQExp.coeff_smul] using this
  exact fourierPrim_content_extract hϖ eval S hSturm hSat hF

end DvrContentExtraction

/-! ### 2. Constant-Term Valuation and Cuspidal Congruence-Depth Lower Bound -/

section ConstantTermCongruenceDepth

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

/-- Canonical cuspidal approximation `f_cusp = E - ct(E) • E_bdy ∈ ker ct` attached to a boundary
section `E_bdy` (`ct E_bdy = 1`). -/
@[expose]
def siegelPrimCuspApprox {M : Type*} [AddCommGroup M] [Module 𝒪 M]
    (ct : M →ₗ[𝒪] 𝒪) (E_bdy E : M) (hE_bdy : ct E_bdy = 1) : LinearMap.ker ct :=
  ⟨E - ct E • E_bdy, by
    rw [LinearMap.mem_ker, map_sub, map_smul, hE_bdy, smul_eq_mul, mul_one, sub_self]⟩

/-- Restriction of a `ker ct`-preserving Hecke endomorphism `T : M →ₗ[𝒪] M` to `LinearMap.ker ct`.
-/
@[expose]
def siegelPrimCuspHeckeRestrict {M : Type*} [AddCommGroup M] [Module 𝒪 M]
    (ct : M →ₗ[𝒪] 𝒪) (T : M →ₗ[𝒪] M)
    (hT : ∀ s ∈ LinearMap.ker ct, T s ∈ LinearMap.ker ct) :
    LinearMap.ker ct →ₗ[𝒪] LinearMap.ker ct where
  toFun s := ⟨T s.1, hT s.1 s.2⟩
  map_add' x y := Subtype.ext (map_add T x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul T c x.1)

/-- Canonical `𝒪`-linear isomorphism `M ⧸ (ker ct ⊔ 𝒪·E) ≃ₗ[𝒪] 𝒪 ⧸ Ideal.span {ct E}` whenever
`ct` is surjective (witnessed by `ct E_bdy = 1`). -/
def siegelPrimCongruenceQuotEquiv {M : Type*} [AddCommGroup M] [Module 𝒪 M]
    (ct : M →ₗ[𝒪] 𝒪) (E_bdy E : M) (hE_bdy : ct E_bdy = 1) :
    (M ⧸ (LinearMap.ker ct ⊔ Submodule.span 𝒪 {E})) ≃ₗ[𝒪] (𝒪 ⧸ Ideal.span {ct E}) :=
  let qMap : M →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ct E}) :=
    (Submodule.mkQ (Ideal.span {ct E})).comp ct
  have hsurj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨r • E_bdy, ?_⟩
    change Submodule.Quotient.mk (ct (r • E_bdy)) = Submodule.Quotient.mk r
    rw [map_smul, hE_bdy, smul_eq_mul, mul_one]
  have hker : LinearMap.ker qMap = LinearMap.ker ct ⊔ Submodule.span 𝒪 {E} := by
    ext x
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (ct x) = (0 : 𝒪 ⧸ Ideal.span {ct E}) ↔
      x ∈ LinearMap.ker ct ⊔ Submodule.span 𝒪 {E}
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨x - a • E, ?_, a • E, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
        sub_add_cancel x (a • E)⟩
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, ha, mul_comm, sub_self]
    · rintro ⟨s, hs, y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hs0 : ct s = 0 := hs
      rw [map_add, hs0, zero_add, map_smul, smul_eq_mul, mul_comm]
      exact ⟨a, rfl⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective qMap hsurj)

/-- **Primitive Eisenstein Congruence-Depth Theorem**:
let `ct : M →ₗ[𝒪] 𝒪` be a surjective constant-term map (`ct E_bdy = 1`) with cuspidal kernel
`S_cusp = ker ct`, let `T : ι → M →ₗ[𝒪] M` be Hecke operators preserving `S_cusp`, and let
`E ∈ M` be a primitive Hecke eigenform (`E ∉ Ideal.span {ϖ} • ⊤`, `∀ q, T q E = λ_E q • E`)
with `ct E ∈ Ideal.span {ϖ ^ e}` (`1 ≤ e`). Then for `f_cusp = E - ct E • E_bdy ∈ S_cusp`:
1. `f_cusp ∉ Ideal.span {ϖ} • ⊤` in `S_cusp`, so its reduction `f̄` in
   `S_cusp ⧸ (Ideal.span {ϖ ^ e} • ⊤)` is **strictly nonzero** (`f̄ ≠ 0`), and
   `E - (f_cusp : M) ∈ Ideal.span {ϖ ^ e} • ⊤`.
2. `Module.length 𝒪 (M ⧸ (S_cusp ⊔ 𝒪·E)) ≥ (e : ℕ∞)` (and `< ⊤` whenever `ct E ≠ 0`).
3. `S_cusp` carries a genuine Hecke congruence modulo `ϖ ^ e` with `λ_E`:
   `∀ q, siegelPrimCuspHeckeRestrict ct (T q) (hT q) f_cusp - λ_E q • f_cusp ∈
     Ideal.span {ϖ ^ e} • ⊤`. -/
theorem siegelPrim_eisenstein_congruence_depth {M ι : Type*} [AddCommGroup M] [Module 𝒪 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (ct : M →ₗ[𝒪] 𝒪) (E_bdy E : M) (hE_bdy : ct E_bdy = 1)
    {e : ℕ} (he : 1 ≤ e) (hct : ct E ∈ Ideal.span {ϖ ^ e})
    (hprim : E ∉ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 M))
    (T : ι → M →ₗ[𝒪] M) (hT : ∀ q, ∀ s ∈ LinearMap.ker ct, T q s ∈ LinearMap.ker ct)
    (lamE : ι → 𝒪) (hEig : ∀ q, T q E = lamE q • E) :
    let S_cusp := LinearMap.ker ct
    let f_cusp : S_cusp := siegelPrimCuspApprox ct E_bdy E hE_bdy
    f_cusp ∉ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 S_cusp) ∧
      (Submodule.Quotient.mk f_cusp :
        S_cusp ⧸ (Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 S_cusp))) ≠ 0 ∧
      E - (f_cusp : M) ∈ Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 M) ∧
      (e : ℕ∞) ≤ Module.length 𝒪 (M ⧸ (S_cusp ⊔ Submodule.span 𝒪 {E})) ∧
      (ct E ≠ 0 → Module.length 𝒪 (M ⧸ (S_cusp ⊔ Submodule.span 𝒪 {E})) < ⊤) ∧
      ∀ q : ι,
        siegelPrimCuspHeckeRestrict ct (T q) (hT q) f_cusp - lamE q • f_cusp ∈
          Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 S_cusp) := by
  let S_cusp := LinearMap.ker ct
  let f_cusp : S_cusp := siegelPrimCuspApprox ct E_bdy E hE_bdy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hct
  have hmax : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} :=
    (irreducible_iff_uniformizer ϖ).mp hϖ
  have hpow_le : Ideal.span {ϖ ^ e} ≤ Ideal.span {ϖ} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self ϖ (by omega)
  have hf_not_ϖ : f_cusp ∉ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 S_cusp) := by
    intro hmem
    rw [Submodule.ideal_span_singleton_smul] at hmem
    rcases (Submodule.mem_smul_pointwise_iff_exists f_cusp ϖ ⊤).mp hmem with ⟨g, -, hg⟩
    have hg_val : E - ct E • E_bdy = ϖ • g.1 := congrArg Subtype.val hg.symm
    have hE_eq : E = ϖ • (g.1 + (ϖ ^ (e - 1) * c) • E_bdy) := by
      have hpe : ϖ ^ e = ϖ * ϖ ^ (e - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel he]
      calc
        E = (E - ct E • E_bdy) + ct E • E_bdy := (sub_add_cancel E _).symm
        _ = ϖ • g.1 + (ϖ * (ϖ ^ (e - 1) * c)) • E_bdy := by
            rw [hg_val, hc, hpe, mul_assoc]
        _ = ϖ • (g.1 + (ϖ ^ (e - 1) * c) • E_bdy) := by
            rw [smul_add, mul_smul]
    apply hprim
    rw [Submodule.ideal_span_singleton_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists E ϖ ⊤).mpr
      ⟨g.1 + (ϖ ^ (e - 1) * c) • E_bdy, trivial, hE_eq.symm⟩
  have hf_bar_ne : (Submodule.Quotient.mk f_cusp :
      S_cusp ⧸ (Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 S_cusp))) ≠ 0 := by
    intro h0
    have hmem : f_cusp ∈ Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 S_cusp) :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    exact hf_not_ϖ (Submodule.smul_mono_left hpow_le hmem)
  have hdiff_mem : E - (f_cusp : M) ∈ Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 M) := by
    have hsub : E - (f_cusp : M) = ϖ ^ e • (c • E_bdy) := by
      change E - (E - ct E • E_bdy) = ϖ ^ e • (c • E_bdy)
      rw [sub_sub_cancel, hc, mul_smul]
    rw [Submodule.ideal_span_singleton_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists (E - (f_cusp : M)) (ϖ ^ e) ⊤).mpr
      ⟨c • E_bdy, trivial, hsub.symm⟩
  have hlen_eq : Module.length 𝒪 (M ⧸ (S_cusp ⊔ Submodule.span 𝒪 {E})) =
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {ct E}) :=
    (siegelPrimCongruenceQuotEquiv ct E_bdy E hE_bdy).length_eq
  have hlen_ge : (e : ℕ∞) ≤ Module.length 𝒪 (M ⧸ (S_cusp ⊔ Submodule.span 𝒪 {E})) := by
    rw [hlen_eq]
    have hle_ideal : Ideal.span {ct E} ≤ Ideal.span {ϖ ^ e} :=
      (Ideal.span_singleton_le_iff_mem _).mpr hct
    have hlen_pe : Module.length 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ e}) = (e : ℕ∞) := by
      have hpe : Ideal.span {ϖ ^ e} = IsLocalRing.maximalIdeal 𝒪 ^ e := by
        rw [hmax, Ideal.span_singleton_pow]
      rw [(Submodule.quotEquivOfEq _ _ hpe).length_eq,
        dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 e, dvr_length_quot_maximalIdeal 𝒪, mul_one]
    rw [← hlen_pe]
    exact dvr_ideal_le_iff_length_quot_ge.mp hle_ideal
  have hlen_lt : ct E ≠ 0 → Module.length 𝒪 (M ⧸ (S_cusp ⊔ Submodule.span 𝒪 {E})) < ⊤ := by
    intro hct0
    rw [hlen_eq]
    have hsp := fourierPrim_span_eq_pow_toNat hϖ hct0
    set k := (fourierPrimVal hϖ (ct E)).toNat
    have hmax_k : Ideal.span {ct E} = IsLocalRing.maximalIdeal 𝒪 ^ k := by
      rw [hsp, hmax, Ideal.span_singleton_pow]
    rw [(Submodule.quotEquivOfEq _ _ hmax_k).length_eq,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k, dvr_length_quot_maximalIdeal 𝒪, mul_one]
    exact ENat.natCast_lt_top k
  have hhecke_cong : ∀ q : ι,
      siegelPrimCuspHeckeRestrict ct (T q) (hT q) f_cusp - lamE q • f_cusp ∈
        Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 S_cusp) := by
    intro q
    by_cases hct0 : ct E = 0
    · have hf_val : (f_cusp : M) = E := by
        change E - ct E • E_bdy = E
        rw [hct0, zero_smul, sub_zero]
      have hzero : siegelPrimCuspHeckeRestrict ct (T q) (hT q) f_cusp - lamE q • f_cusp = 0 := by
        apply Subtype.ext
        change T q (f_cusp : M) - lamE q • (f_cusp : M) = 0
        rw [hf_val, hEig q, sub_self]
      rw [hzero]
      exact Submodule.zero_mem _
    · have hval_eq : (siegelPrimCuspHeckeRestrict ct (T q) (hT q) f_cusp - lamE q • f_cusp).1 =
          ct E • (lamE q • E_bdy - T q E_bdy) := by
        change T q (E - ct E • E_bdy) - lamE q • (E - ct E • E_bdy) = _
        rw [map_sub, map_smul, hEig q, smul_sub, smul_comm (lamE q) (ct E) E_bdy, smul_sub]
        abel
      have hw_ker : lamE q • E_bdy - T q E_bdy ∈ S_cusp := by
        have hker_lhs : ct ((siegelPrimCuspHeckeRestrict ct (T q) (hT q) f_cusp -
            lamE q • f_cusp).1) = 0 :=
          (siegelPrimCuspHeckeRestrict ct (T q) (hT q) f_cusp - lamE q • f_cusp).2
        rw [hval_eq, map_smul, smul_eq_mul] at hker_lhs
        exact (mul_eq_zero.mp hker_lhs).resolve_left hct0
      let w : S_cusp := ⟨lamE q • E_bdy - T q E_bdy, hw_ker⟩
      have hsub_eq : siegelPrimCuspHeckeRestrict ct (T q) (hT q) f_cusp - lamE q • f_cusp =
          ϖ ^ e • (c • w) := by
        apply Subtype.ext
        rw [hval_eq, hc, mul_smul]
        rfl
      rw [Submodule.ideal_span_singleton_smul]
      exact (Submodule.mem_smul_pointwise_iff_exists _ (ϖ ^ e) ⊤).mpr
        ⟨c • w, trivial, hsub_eq.symm⟩
  exact ⟨hf_not_ϖ, hf_bar_ne, hdiff_mem, hlen_ge, hlen_lt, hhecke_cong⟩

/-- **Cuspidal Hecke Algebra Surjective Congruence Homomorphism**:
over a DVR `𝒪` with uniformizer `ϖ`, if `S_cusp` is a free `𝒪`-module equipped with a compatible
action of a commutative `𝒪`-Hecke algebra `𝕋` and a primitive element `f_cusp ∈ S_cusp`
(`f_cusp ∉ Ideal.span {ϖ} • ⊤`) satisfying `t • f_cusp - λ_E t • f_cusp ∈ Ideal.span {ϖ ^ e} • ⊤`
for all `t : 𝕋`, then:
1. `Module.annihilator 𝕋 S_cusp ≤ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {ϖ ^ e})).comp λ_E)`,
2. `λ_E mod ϖ ^ e` descends to a **surjective** `𝒪`-algebra homomorphism
   `φ̄ : (𝕋 ⧸ Module.annihilator 𝕋 S_cusp) →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e})`,
3. If `(heckeAugIdeal λ_E).annihilator ≤ Module.annihilator 𝕋 S_cusp`, then the Wiles--Hida
   congruence ideal satisfies `hidaCongruenceIdeal λ_E ≤ Ideal.span {ϖ ^ e}` and
   `(e : ℕ∞) ≤ Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal λ_E)`. -/
theorem siegelPrim_cuspidal_hecke_congruenceHom {S_cusp 𝕋 : Type*}
    [AddCommGroup S_cusp] [Module 𝒪 S_cusp] [Module.Free 𝒪 S_cusp]
    [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module 𝕋 S_cusp]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (e : ℕ) (lamE : 𝕋 →ₐ[𝒪] 𝒪)
    {f_cusp : S_cusp} (hf_prim : f_cusp ∉ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 S_cusp))
    (hcong : ∀ t : 𝕋, t • f_cusp - lamE t • f_cusp ∈
      Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 S_cusp)) :
    (∀ t ∈ Module.annihilator 𝕋 S_cusp, lamE t ∈ Ideal.span {ϖ ^ e}) ∧
      (∃ φbar : (𝕋 ⧸ Module.annihilator 𝕋 S_cusp) →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e}),
        Function.Surjective φbar ∧
        ∀ t : 𝕋, φbar (Ideal.Quotient.mk (Module.annihilator 𝕋 S_cusp) t) =
          Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) (lamE t)) ∧
      ((heckeAugIdeal lamE).annihilator ≤ Module.annihilator 𝕋 S_cusp →
        hidaCongruenceIdeal lamE ≤ Ideal.span {ϖ ^ e} ∧
        (e : ℕ∞) ≤ Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lamE)) := by
  classical
  let b := Module.Free.chooseBasis 𝒪 S_cusp
  have hex_unit_coord : ∃ j₀, IsUnit (b.repr f_cusp j₀) := by
    by_contra! hall
    apply hf_prim
    rw [Submodule.ideal_span_singleton_smul]
    have hmem_ϖ : ∀ j, ϖ ∣ b.repr f_cusp j := fun j ↦ by
      have hnot_u : ¬ IsUnit (b.repr f_cusp j) := hall j
      have hmem : b.repr f_cusp j ∈ Ideal.span {ϖ} := by
        by_contra hnot
        exact hnot_u ((fourierPrim_not_mem_span_iff_isUnit hϖ _).mp hnot)
      exact Ideal.mem_span_singleton.mp hmem
    let g : S_cusp := ∑ j ∈ (b.repr f_cusp).support, (hmem_ϖ j).choose • b j
    refine (Submodule.mem_smul_pointwise_iff_exists f_cusp ϖ ⊤).mpr ⟨g, trivial, ?_⟩
    have hsum : f_cusp = ∑ j ∈ (b.repr f_cusp).support, b.repr f_cusp j • b j := by
      have h1 := (b.linearCombination_repr f_cusp).symm
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using h1
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← (hmem_ϖ j).choose_spec]
  obtain ⟨j₀, hu₀⟩ := hex_unit_coord
  have hann_le : ∀ t ∈ Module.annihilator 𝕋 S_cusp, lamE t ∈ Ideal.span {ϖ ^ e} := by
    intro t ht
    have ht0 : t • f_cusp = 0 := Module.mem_annihilator.mp ht f_cusp
    have hc := hcong t
    rw [ht0, zero_sub, Submodule.neg_mem_iff, Submodule.ideal_span_singleton_smul] at hc
    rcases (Submodule.mem_smul_pointwise_iff_exists (lamE t • f_cusp) (ϖ ^ e) ⊤).mp hc with
      ⟨g, -, hg⟩
    have hcoord : lamE t * b.repr f_cusp j₀ = ϖ ^ e * b.repr g j₀ := by
      have := congrArg (fun x : S_cusp ↦ b.repr x j₀) hg.symm
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using this
    obtain ⟨u, hu⟩ := hu₀
    refine Ideal.mem_span_singleton.mpr ⟨b.repr g j₀ * ((u⁻¹ : 𝒪ˣ) : 𝒪), ?_⟩
    calc
      lamE t = (lamE t * (u : 𝒪)) * ((u⁻¹ : 𝒪ˣ) : 𝒪) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (ϖ ^ e * b.repr g j₀) * ((u⁻¹ : 𝒪ˣ) : 𝒪) := by rw [hu, hcoord]
      _ = ϖ ^ e * (b.repr g j₀ * ((u⁻¹ : 𝒪ˣ) : 𝒪)) := by ring
  let qComp : 𝕋 →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e}) :=
    (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {ϖ ^ e})).comp lamE
  have hker_le : Module.annihilator 𝕋 S_cusp ≤ RingHom.ker qComp.toRingHom := by
    intro t ht
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) (lamE t) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hann_le t ht)
  let φbar : (𝕋 ⧸ Module.annihilator 𝕋 S_cusp) →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e}) :=
    Ideal.Quotient.liftₐ (Module.annihilator 𝕋 S_cusp) qComp hker_le
  have hφ_surj : Function.Surjective φbar := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Ideal.Quotient.mk (Module.annihilator 𝕋 S_cusp) (algebraMap 𝒪 𝕋 r), ?_⟩
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) (lamE (algebraMap 𝒪 𝕋 r)) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) r
    rw [lamE.commutes]
    rfl
  have hhida : (heckeAugIdeal lamE).annihilator ≤ Module.annihilator 𝕋 S_cusp →
      hidaCongruenceIdeal lamE ≤ Ideal.span {ϖ ^ e} ∧
      (e : ℕ∞) ≤ Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lamE) := by
    intro hle
    have hinc : hidaCongruenceIdeal lamE ≤ Ideal.span {ϖ ^ e} := by
      rw [hidaCongruenceIdeal_eq_map, Ideal.map_le_iff_le_comap]
      intro t ht
      exact hann_le t (hle ht)
    have hmax : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} :=
      (irreducible_iff_uniformizer ϖ).mp hϖ
    have hpe : Ideal.span {ϖ ^ e} = IsLocalRing.maximalIdeal 𝒪 ^ e := by
      rw [hmax, Ideal.span_singleton_pow]
    have hlen_e : Module.length 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ e}) = (e : ℕ∞) := by
      rw [(Submodule.quotEquivOfEq _ _ hpe).length_eq,
        dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 e, dvr_length_quot_maximalIdeal 𝒪, mul_one]
    exact ⟨hinc, hlen_e ▸ dvr_ideal_le_iff_length_quot_ge.mp hinc⟩
  exact ⟨hann_le, ⟨φbar, hφ_surj, fun _ ↦ rfl⟩, hhida⟩

end ConstantTermCongruenceDepth

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
