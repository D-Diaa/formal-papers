module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.ModulatedDecay
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SAdelicGroup
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SThetaSum
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SchwartzBruhat

import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.SUnits.Lattice

/-!
# Asymptotic Behavior of `S`-Adelic Theta Sums as `|g|_{F,S} → 0+`

For a number field `F` and a finite set `S` of finite places of `F` (so that the place set
comprises all archimedean places of `F` together with `S`), this module exports the `S`-unit
summation operators `Φ_{F,S}(f)` and `Φ_{F,S,ω}(f)` on `GL₁(𝔸_{F,S})` and on the `S`-idele class
group `J_{F,S} = GL₁(𝔸_{F,S}) / O_{F,S}ˣ`, and establishes their asymptotic behavior as the
`S`-idelic norm `|g|_{F,S} → 0+` by lattice point-counting in the `S`-unit lattice.

## Main definitions

* `NumberField.AdelicTheta.SUnitDecay.sIdeleClassNormOneHaar`: the normalized Borel probability
  Haar measure on the compact norm-one `S`-idele class group `J_{F,S}¹`.
* `NumberField.AdelicTheta.SUnitDecay.sThetaSum` and
  `NumberField.AdelicTheta.SUnitDecay.sThetaSumClass`: the `S`-unit summation operator
  `Φ_{F,S}(f)(g) = ∑_{u ∈ O_{F,S}ˣ} f(u g)` on `GL₁(𝔸_{F,S})` and its descent to `J_{F,S}`.
* `NumberField.AdelicTheta.SUnitDecay.sThetaSumCharClass` and
  `NumberField.AdelicTheta.SUnitDecay.sThetaSumChar`: the character-averaged operator
  `Φ_{F,S,ω}(f)(g) = ∫_{J_{F,S}¹} Φ_{F,S}(f)(g h) ω(h)⁻¹ dh` for any continuous character
  `ω : J_{F,S}¹ →ₜ* ℂˣ`.

## Main results

* `NumberField.AdelicTheta.SUnitDecay.summable_norm_sThetaSum`,
  `NumberField.AdelicTheta.SUnitDecay.continuous_sThetaSum`,
  `NumberField.AdelicTheta.SUnitDecay.continuous_sThetaSumClass`, and
  `NumberField.AdelicTheta.SUnitDecay.integrable_sThetaSumClass_mul_inv_char`: absolute
  convergence, continuity, `O_{F,S}ˣ`-invariance, and Bochner integrability of the
  character-twisted integrand.
* `NumberField.AdelicTheta.SUnitDecay.exists_norm_sThetaSum_le_polylog` and
  `NumberField.AdelicTheta.SUnitDecay.exists_norm_sThetaSum_rapid_decay`: polylogarithmic upper
  bound in `log |g|_{F,S}` near `0+` and super-polynomial decay as `|g|_{F,S} → +∞`.
* `NumberField.AdelicTheta.SUnitDecay.exists_norm_sThetaSum_mul_rpow_half_le` and
  `NumberField.AdelicTheta.SUnitDecay.exists_norm_sThetaSumChar_mul_rpow_half_le`: global uniform
  norm-power bounds `|Φ_{F,S}(f)(g) · |g|_{F,S}^{ε/2}| ≤ A_ε` and
  `|Φ_{F,S,ω}(f)(g) · |g|_{F,S}^{ε/2}| ≤ A_ε` (uniform in `ω`).
* `NumberField.AdelicTheta.SUnitDecay.exists_section_norm_sThetaSum_mul_rpow_le`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_sSup_section_sThetaSum_mul_rpow_zero`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_rpow_mul_sThetaSum_zero`, and
  `NumberField.AdelicTheta.SUnitDecay.isLittleO_rpow_mul_sThetaSum_one`: along any continuous
  homomorphic section `τ` of `|·|_{F,S}`, `|Φ_{F,S}(f)(τ(t) g) t^ε| ≤ A_ε t^{ε/2}` uniformly in
  `g ∈ GL₁(𝔸_{F,S})¹`, yielding `|g|_{F,S}^ε Φ_{F,S}(f)(g) = o_ε(1)` as `|g|_{F,S} → 0+`.
* `NumberField.AdelicTheta.SUnitDecay.exists_section_norm_sThetaSumChar_mul_rpow_le`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_sSup_section_sThetaSumChar_mul_rpow_zero`,
  `NumberField.AdelicTheta.SUnitDecay.tendsto_rpow_mul_sThetaSumChar_zero`, and
  `NumberField.AdelicTheta.SUnitDecay.isLittleO_rpow_mul_sThetaSumChar_one`: the analogous section
  bound, uniform fiber-supremum decay, and `|g|_{F,S}^ε Φ_{F,S,ω}(f)(g) = o_ε(1)` asymptotic for
  every continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ` via Haar integration over compact `J_{F,S}¹`.
* `NumberField.AdelicTheta.SUnitDecay.not_tendsto_sThetaSum_stdTestFunction_zero`,
  `NumberField.AdelicTheta.SUnitDecay.unbounded_sThetaSum_stdTestFunction_of_nonempty`, and
  `NumberField.AdelicTheta.SUnitDecay.sharpness_rat_empty_and_singleton`: non-vacuity and sharpness
  witnesses showing that `ε > 0` cannot be relaxed to `ε = 0` for any number field `F` and `S`
  (and that `Φ_{F,S}(stdTestFunction)` is unbounded as `|g|_{F,S} → 0+` whenever `S` is nonempty,
  instantiated concretely on `ℚ` with `S = ∅` and `S = {v₂}`).
-/

public section
noncomputable section

open Filter Finset IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
open scoped Asymptotics NNReal Topology

-- Infinite places carry no computable real/complex decidability; matching Mathlib's `mixedSpace`
-- instances supplies `Fintype` on subtypes of `InfinitePlace F`, and hence the `NormedAddCommGroup`
-- instance on `mixedSpace F`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField.AdelicTheta.SUnitDecay

variable {F : Type*} [Field F] [NumberField F]

/-! ### Asymptotic decay of `S`-unit theta sums as `|g|_{F,S} → 0+` -/

section AsymptoticDecay

/-- Uniform norm-power section bound: for every `f ∈ 𝒮(𝔸_{F,S})` and `ε > 0`, there exists `A ≥ 0`
(depending only on `f` and `ε`) such that for every continuous homomorphic section
`τ : ℝ≥0ˣ →ₜ* GL₁(𝔸_{F,S})` of `|·|_{F,S}`, every `t ∈ ℝ≥0ˣ`, and every `g ∈ GL₁(𝔸_{F,S})¹`,
`‖Φ_{F,S}(f)(τ(t) g) · t^ε‖ ≤ A · t^{ε/2}`. -/
theorem exists_section_norm_sThetaSum_mul_rpow_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S),
      Function.RightInverse τ (sIdeleNorm (F := F) (S := S)) →
      ∀ (t : ℝ≥0ˣ) (g : sIdeleNormOne F S),
        ‖sThetaSum f (τ t * (g : SIdeleGroup F S)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖ ≤
          A * ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
  obtain ⟨A, hA, hbound⟩ := exists_norm_sThetaSum_mul_rpow_half_le f hε
  refine ⟨A, hA, fun τ hτ t g ↦ ?_⟩
  have hsec : ∀ (t' : ℝ≥0ˣ) (h : normOneSubgroup (sIdeleNorm (F := F) (S := S))),
      ‖sThetaSum f (τ t' * (h : SIdeleGroup F S)) * ((((t' : ℝ≥0) : ℝ) ^ (ε / 2) : ℝ) : ℂ)‖ ≤ A :=
    norm_section_mul_rpow_le_of_global_bound (sIdeleNorm (F := F) (S := S)) τ hτ hbound
  exact norm_mul_rpow_le_mul_rpow_half (sIdeleNorm (F := F) (S := S)) τ hsec t
    ⟨g.1, (mem_normOneSubgroup_iff _).mpr ((mem_sIdeleNormOne_iff).mp g.2)⟩

/-- Uniform fiber-supremum decay along any continuous homomorphic section `τ`:
`sup_{g ∈ GL₁(𝔸_{F,S})¹} ‖Φ_{F,S}(f)(τ(t) g) · t^ε‖ → 0` as `t → 0+`. -/
theorem tendsto_sSup_section_sThetaSum_mul_rpow_zero {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (hτ : Function.RightInverse τ (sIdeleNorm (F := F) (S := S))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun g : sIdeleNormOne F S ↦
          ‖sThetaSum f (τ t * (g : SIdeleGroup F S)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖))
      posRealZeroPlusFilter (𝓝 0) := by
  obtain ⟨A, _, hbound⟩ := exists_norm_sThetaSum_mul_rpow_half_le f hε
  have hsec :=
    norm_section_mul_rpow_le_of_global_bound (sIdeleNorm (F := F) (S := S)) τ hτ hbound
  have ht := tendsto_sSup_section_mul_rpow_zero (sIdeleNorm (F := F) (S := S)) τ hε hsec
  have hfn :
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun h : normOneSubgroup (sIdeleNorm (F := F) (S := S)) ↦
          ‖sThetaSum f (τ t * (h : SIdeleGroup F S)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖)) =
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun g : sIdeleNormOne F S ↦
          ‖sThetaSum f (τ t * (g : SIdeleGroup F S)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖)) := by
    funext t
    congr 1
    ext x
    constructor
    · rintro ⟨⟨h, hh⟩, rfl⟩
      exact ⟨⟨h, (mem_sIdeleNormOne_iff).mpr ((mem_normOneSubgroup_iff _).mp hh)⟩, rfl⟩
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨⟨g, (mem_normOneSubgroup_iff _).mpr ((mem_sIdeleNormOne_iff).mp hg)⟩, rfl⟩
  exact hfn ▸ ht

/-- Convergence form of small-norm decay for unaveraged `S`-unit theta sums: for every
`f ∈ 𝒮(𝔸_{F,S})` and `ε > 0`, `|g|_{F,S}^ε Φ_{F,S}(f)(g) → 0` as `|g|_{F,S} → 0+`. -/
theorem tendsto_rpow_mul_sThetaSum_zero {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun g : SIdeleGroup F S ↦
        ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSum f g)
      (normZeroPlusFilter (sIdeleNorm (F := F) (S := S))) (𝓝 0) := by
  obtain ⟨A, _, hbound⟩ := exists_norm_sThetaSum_mul_rpow_half_le f hε
  exact tendsto_rpow_mul_zero_of_half_bound (sIdeleNorm (F := F) (S := S)) hε hbound

/-- Little-o small-norm asymptotic for unaveraged `S`-unit theta sums: for every `f ∈ 𝒮(𝔸_{F,S})`
and `ε > 0`, `|g|_{F,S}^ε Φ_{F,S}(f)(g) = o_ε(1)` as `|g|_{F,S} → 0+`. -/
theorem isLittleO_rpow_mul_sThetaSum_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    (fun g : SIdeleGroup F S ↦
      ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSum f g)
      =o[normZeroPlusFilter (sIdeleNorm (F := F) (S := S))] (fun _ : SIdeleGroup F S ↦ (1 : ℂ)) :=
  (Asymptotics.isLittleO_one_iff (F := ℂ)).mpr (tendsto_rpow_mul_sThetaSum_zero f hε)

/-- Small-norm decay on `J_{F,S}` for unaveraged `S`-unit theta sums:
`|c|_{F,S}^ε Φ_{F,S}(f)(c) → 0` as `|c|_{F,S} → 0+`. -/
theorem tendsto_rpow_mul_sThetaSumClass_zero {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun c : SIdeleClassGroup F S ↦
        ((((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSumClass f c)
      (normZeroPlusFilter (sIdeleClassNorm (F := F) (S := S))) (𝓝 0) := by
  obtain ⟨A, _, hbound⟩ := exists_norm_sThetaSumClass_mul_rpow_half_le f hε
  exact tendsto_rpow_mul_zero_of_half_bound (sIdeleClassNorm (F := F) (S := S)) hε hbound

/-- Little-o formulation on `J_{F,S}` for `Φ_{F,S}(f)`. -/
theorem isLittleO_rpow_mul_sThetaSumClass_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    (fun c : SIdeleClassGroup F S ↦
      ((((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSumClass f c)
      =o[normZeroPlusFilter (sIdeleClassNorm (F := F) (S := S))]
        (fun _ : SIdeleClassGroup F S ↦ (1 : ℂ)) :=
  (Asymptotics.isLittleO_one_iff (F := ℂ)).mpr (tendsto_rpow_mul_sThetaSumClass_zero f hε)

/-- Integrated section bound for `Φ_{F,S,ω}(f)` on `J_{F,S}`, obtained by integrating the
unaveraged section norm-power bound over the compact Hausdorff abelian group `J_{F,S}¹`, with `A`
independent of `ω`, `τ`, and `h`. -/
theorem exists_section_norm_sThetaSumCharClass_mul_rpow_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
      (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S),
      Function.RightInverse τ (sIdeleClassNorm (F := F) (S := S)) →
      ∀ (t : ℝ≥0ˣ) (h : sIdeleClassNormOne F S),
        ‖sThetaSumCharClass f ω (τ t * (h : SIdeleClassGroup F S)) *
          ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖ ≤ A * ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
  obtain ⟨A, hA, hbound⟩ := exists_norm_sThetaSumCharClass_mul_rpow_half_le f hε
  refine ⟨A, hA, fun ω τ hτ t h ↦ ?_⟩
  have hsec :=
    norm_section_mul_rpow_le_of_global_bound (sIdeleClassNorm (F := F) (S := S)) τ hτ (hbound ω)
  exact norm_mul_rpow_le_mul_rpow_half (sIdeleClassNorm (F := F) (S := S)) τ hsec t
    ⟨h.1, (mem_normOneSubgroup_iff _).mpr ((mem_sIdeleClassNormOne_iff).mp h.2)⟩

/-- Integrated section bound for `Φ_{F,S,ω}(f)` on `GL₁(𝔸_{F,S})` (uniform in `ω`, `τ`, `g`). -/
theorem exists_section_norm_sThetaSumChar_mul_rpow_le {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ (0 : ℝ), ∀ (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
      (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S),
      Function.RightInverse τ (sIdeleNorm (F := F) (S := S)) →
      ∀ (t : ℝ≥0ˣ) (g : sIdeleNormOne F S),
        ‖sThetaSumChar f ω (τ t * (g : SIdeleGroup F S)) *
          ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖ ≤ A * ((t : ℝ≥0) : ℝ) ^ (ε / 2) := by
  obtain ⟨A, hA, hbound⟩ := exists_norm_sThetaSumChar_mul_rpow_half_le f hε
  refine ⟨A, hA, fun ω τ hτ t g ↦ ?_⟩
  have hsec :=
    norm_section_mul_rpow_le_of_global_bound (sIdeleNorm (F := F) (S := S)) τ hτ (hbound ω)
  exact norm_mul_rpow_le_mul_rpow_half (sIdeleNorm (F := F) (S := S)) τ hsec t
    ⟨g.1, (mem_normOneSubgroup_iff _).mpr ((mem_sIdeleNormOne_iff).mp g.2)⟩

/-- Uniform fiber-supremum decay along any continuous homomorphic section `τ` on `GL₁(𝔸_{F,S})`
for the character-averaged operator `Φ_{F,S,ω}(f)`. -/
theorem tendsto_sSup_section_sThetaSumChar_mul_rpow_zero {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (hτ : Function.RightInverse τ (sIdeleNorm (F := F) (S := S))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun g : sIdeleNormOne F S ↦
          ‖sThetaSumChar f ω (τ t * (g : SIdeleGroup F S)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖))
      posRealZeroPlusFilter (𝓝 0) := by
  obtain ⟨A, _, hbound⟩ := exists_norm_sThetaSumChar_mul_rpow_half_le f hε
  have hsec :=
    norm_section_mul_rpow_le_of_global_bound (sIdeleNorm (F := F) (S := S)) τ hτ (hbound ω)
  have ht := tendsto_sSup_section_mul_rpow_zero (sIdeleNorm (F := F) (S := S)) τ hε hsec
  have hfn :
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun h : normOneSubgroup (sIdeleNorm (F := F) (S := S)) ↦
          ‖sThetaSumChar f ω (τ t * (h : SIdeleGroup F S)) * ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖)) =
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun g : sIdeleNormOne F S ↦
          ‖sThetaSumChar f ω (τ t * (g : SIdeleGroup F S)) *
            ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖)) := by
    funext t
    congr 1
    ext x
    constructor
    · rintro ⟨⟨h, hh⟩, rfl⟩
      exact ⟨⟨h, (mem_sIdeleNormOne_iff).mpr ((mem_normOneSubgroup_iff _).mp hh)⟩, rfl⟩
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨⟨g, (mem_normOneSubgroup_iff _).mpr ((mem_sIdeleNormOne_iff).mp hg)⟩, rfl⟩
  exact hfn ▸ ht

/-- Uniform fiber-supremum decay along any continuous homomorphic section `τ` on `J_{F,S}`
for the character-averaged operator `Φ_{F,S,ω}(f)`. -/
theorem tendsto_sSup_section_sThetaSumCharClass_mul_rpow_zero
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S)
    (hτ : Function.RightInverse τ (sIdeleClassNorm (F := F) (S := S))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun h : sIdeleClassNormOne F S ↦
          ‖sThetaSumCharClass f ω (τ t * (h : SIdeleClassGroup F S)) *
            ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖))
      posRealZeroPlusFilter (𝓝 0) := by
  obtain ⟨A, _, hbound⟩ := exists_norm_sThetaSumCharClass_mul_rpow_half_le f hε
  have hsec :=
    norm_section_mul_rpow_le_of_global_bound (sIdeleClassNorm (F := F) (S := S)) τ hτ (hbound ω)
  have ht := tendsto_sSup_section_mul_rpow_zero (sIdeleClassNorm (F := F) (S := S)) τ hε hsec
  have hfn :
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun h : normOneSubgroup (sIdeleClassNorm (F := F) (S := S)) ↦
          ‖sThetaSumCharClass f ω (τ t * (h : SIdeleClassGroup F S)) *
            ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖)) =
      (fun t : ℝ≥0ˣ ↦
        sSup (Set.range fun h : sIdeleClassNormOne F S ↦
          ‖sThetaSumCharClass f ω (τ t * (h : SIdeleClassGroup F S)) *
            ((((t : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ)‖)) := by
    funext t
    congr 1
    ext x
    constructor
    · rintro ⟨⟨h, hh⟩, rfl⟩
      exact ⟨⟨h, (mem_sIdeleClassNormOne_iff).mpr ((mem_normOneSubgroup_iff _).mp hh)⟩, rfl⟩
    · rintro ⟨⟨h, hh⟩, rfl⟩
      exact ⟨⟨h, (mem_normOneSubgroup_iff _).mpr ((mem_sIdeleClassNormOne_iff).mp hh)⟩, rfl⟩
  exact hfn ▸ ht

/-- Convergence form of small-norm decay for character-averaged `S`-unit theta sums: for every
`f ∈ 𝒮(𝔸_{F,S})`, every continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`, and every `ε > 0`,
`|g|_{F,S}^ε Φ_{F,S,ω}(f)(g) → 0` as `|g|_{F,S} → 0+`. -/
theorem tendsto_rpow_mul_sThetaSumChar_zero {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun g : SIdeleGroup F S ↦
        ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSumChar f ω g)
      (normZeroPlusFilter (sIdeleNorm (F := F) (S := S))) (𝓝 0) := by
  obtain ⟨A, _, hbound⟩ := exists_norm_sThetaSumChar_mul_rpow_half_le f hε
  exact tendsto_rpow_mul_zero_of_half_bound (sIdeleNorm (F := F) (S := S)) hε (hbound ω)

/-- Little-o small-norm asymptotic for character-averaged `S`-unit theta sums: for every
`f ∈ 𝒮(𝔸_{F,S})`, every continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`, and every `ε > 0`,
`|g|_{F,S}^ε Φ_{F,S,ω}(f)(g) = o_ε(1)` as `|g|_{F,S} → 0+`. -/
theorem isLittleO_rpow_mul_sThetaSumChar_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) {ε : ℝ} (hε : 0 < ε) :
    (fun g : SIdeleGroup F S ↦
      ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSumChar f ω g)
      =o[normZeroPlusFilter (sIdeleNorm (F := F) (S := S))] (fun _ : SIdeleGroup F S ↦ (1 : ℂ)) :=
  (Asymptotics.isLittleO_one_iff (F := ℂ)).mpr (tendsto_rpow_mul_sThetaSumChar_zero f ω hε)

/-- Small-norm decay on `J_{F,S}` for character-averaged `S`-unit theta sums:
`|c|_{F,S}^ε Φ_{F,S,ω}(f)(c) → 0` as `|c|_{F,S} → 0+`. -/
theorem tendsto_rpow_mul_sThetaSumCharClass_zero {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun c : SIdeleClassGroup F S ↦
        ((((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSumCharClass f ω c)
      (normZeroPlusFilter (sIdeleClassNorm (F := F) (S := S))) (𝓝 0) := by
  obtain ⟨A, _, hbound⟩ := exists_norm_sThetaSumCharClass_mul_rpow_half_le f hε
  exact tendsto_rpow_mul_zero_of_half_bound (sIdeleClassNorm (F := F) (S := S)) hε (hbound ω)

/-- Little-o formulation on `J_{F,S}` for `Φ_{F,S,ω}(f)`. -/
theorem isLittleO_rpow_mul_sThetaSumCharClass_one {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) (ω : sIdeleClassNormOne F S →ₜ* ℂˣ) {ε : ℝ} (hε : 0 < ε) :
    (fun c : SIdeleClassGroup F S ↦
      ((((sIdeleClassNorm c : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSumCharClass f ω c)
      =o[normZeroPlusFilter (sIdeleClassNorm (F := F) (S := S))]
        (fun _ : SIdeleClassGroup F S ↦ (1 : ℂ)) :=
  (Asymptotics.isLittleO_one_iff (F := ℂ)).mpr (tendsto_rpow_mul_sThetaSumCharClass_zero f ω hε)

/-- Combined small-norm little-o asymptotic: for every `f ∈ 𝒮(𝔸_{F,S})` and `ε > 0`, both
`|g|_{F,S}^ε Φ_{F,S}(f)(g)` and `|g|_{F,S}^ε Φ_{F,S,ω}(f)(g)` (for every continuous character
`ω : J_{F,S}¹ →ₜ* ℂˣ`) are `o_ε(1)` as `|g|_{F,S} → 0+`. -/
theorem sThetaSum_and_sThetaSumChar_isLittleO {S : Finset (HeightOneSpectrum (𝓞 F))}
    (f : SSchwartzSpace F S) {ε : ℝ} (hε : 0 < ε) :
    ((fun g : SIdeleGroup F S ↦
        ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSum f g)
        =o[normZeroPlusFilter (sIdeleNorm (F := F) (S := S))] (fun _ : SIdeleGroup F S ↦ (1 : ℂ))) ∧
      ∀ ω : sIdeleClassNormOne F S →ₜ* ℂˣ,
        (fun g : SIdeleGroup F S ↦
          ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSumChar f ω g)
          =o[normZeroPlusFilter (sIdeleNorm (F := F) (S := S))]
            (fun _ : SIdeleGroup F S ↦ (1 : ℂ)) :=
  ⟨isLittleO_rpow_mul_sThetaSum_one f hε, fun ω ↦ isLittleO_rpow_mul_sThetaSumChar_one f ω hε⟩

end AsymptoticDecay

/-! ### Non-vacuity and sharpness witnesses -/

section Sharpness

omit [NumberField F] in
private lemma normAtPlace_homeomorphMixedSpace (w : InfinitePlace F) (x : InfiniteAdeleRing F) :
    mixedEmbedding.normAtPlace w (InfiniteAdeleRing.homeomorphMixedSpace F x) = ‖x w‖ := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw,
      InfiniteAdeleRing.homeomorphMixedSpace_apply, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) (x w)
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw,
      InfiniteAdeleRing.homeomorphMixedSpace_apply, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) (x w)

private lemma re_sThetaSum_stdTestFunction_eq_tsum {S : Finset (HeightOneSpectrum (𝓞 F))}
    (g : SIdeleGroup F S) :
    (sThetaSum (stdTestFunction F S) g).re =
      ∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        (sSchwartzEval (stdTestFunction F S)
          ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)).re := by
  rw [sThetaSum_def]
  exact Complex.reCLM.map_tsum (summable_sThetaSum (stdTestFunction F S) g)

private lemma summable_re_sThetaSum_stdTestFunction {S : Finset (HeightOneSpectrum (𝓞 F))}
    (g : SIdeleGroup F S) :
    Summable (fun u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      (sSchwartzEval (stdTestFunction F S)
        ((sUnitEmbedding u * g : SIdeleGroup F S) : SAdeleRing F S)).re) :=
  Complex.reCLM.summable (summable_sThetaSum (stdTestFunction F S) g)

private lemma stdTestFunction_re_ge_exp_neg_pi_card {S : Finset (HeightOneSpectrum (𝓞 F))}
    {x : SAdeleRing F S}
    (hinf : ∀ w : InfinitePlace F, ‖x.1 w‖ ≤ 1)
    (hfin : ∀ v : S, x.2 v ∈ v.1.adicCompletionIntegers F) :
    Real.exp (-Real.pi * (Fintype.card (InfinitePlace F) : ℝ)) ≤
      (sSchwartzEval (stdTestFunction F S) x).re := by
  rw [sSchwartzEval_stdTestFunction_of_forall_mem S hfin, TauCeti.LFunctions.archGaussian_apply,
    Complex.ofReal_re]
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ w : InfinitePlace F,
      (1 : ℝ) * mixedEmbedding.normAtPlace w (InfiniteAdeleRing.homeomorphMixedSpace F x.1) ^ 2 ≤
        (Fintype.card (InfinitePlace F) : ℝ) := by
    calc ∑ w : InfinitePlace F,
          (1 : ℝ) * mixedEmbedding.normAtPlace w (InfiniteAdeleRing.homeomorphMixedSpace F x.1) ^ 2
        ≤ ∑ _w : InfinitePlace F, (1 : ℝ) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [one_mul, normAtPlace_homeomorphMixedSpace]
          have h0 : 0 ≤ ‖x.1 w‖ := norm_nonneg _
          have h1 : ‖x.1 w‖ ≤ 1 := hinf w
          nlinarith
      _ = (Fintype.card (InfinitePlace F) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  nlinarith [Real.pi_pos]

/-- **Sharpness of `ε > 0` for every number field `F` and finite set `S`**: the standard test
function `stdTestFunction F S ∈ 𝒮(𝔸_{F,S})` has `Φ_{F,S}(stdTestFunction)` bounded below by
`exp(-π · #InfinitePlace F) > 0` along `sIdeleNormSection w t` for all `0 < t ≤ 1`, and hence
does not tend to `0` as `|g|_{F,S} → 0+`. -/
theorem not_tendsto_sThetaSum_stdTestFunction_zero (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ¬ Tendsto (sThetaSum (stdTestFunction F S))
        (normZeroPlusFilter (sIdeleNorm (F := F) (S := S))) (𝓝 0) := by
  intro htend
  let c₀ : ℝ := Real.exp (-Real.pi * (Fintype.card (InfinitePlace F) : ℝ))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  obtain ⟨η, hη_pos, hη⟩ :=
    (tendsto_normZeroPlusFilter_nhds_zero_iff (sIdeleNorm (F := F) (S := S))
      (sThetaSum (stdTestFunction F S))).mp htend c₀ hc₀_pos
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let tReal : ℝ := min 1 (η / 2)
  have htReal_pos : 0 < tReal := lt_min zero_lt_one (half_pos hη_pos)
  have htReal_le_one : tReal ≤ 1 := min_le_left _ _
  have htReal_lt_η : tReal < η := (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  let t : ℝ≥0ˣ := Units.mk0 ⟨tReal, htReal_pos.le⟩ (NNReal.coe_ne_zero.mp htReal_pos.ne')
  have ht_coe : ((t : ℝ≥0) : ℝ) = tReal := rfl
  let g : SIdeleGroup F S := sIdeleNormSection (F := F) (S := S) w t
  have hnorm_g : ((sIdeleNorm g : ℝ≥0) : ℝ) < η := by
    simpa only [g, sIdeleNorm_sIdeleNormSection, ht_coe] using htReal_lt_η
  have hlt : ‖sThetaSum (stdTestFunction F S) g‖ < c₀ := hη g hnorm_g
  have hinf_le : ∀ w' : InfinitePlace F, ‖(g : SAdeleRing F S).1 w'‖ ≤ 1 := by
    intro w'
    by_cases hw' : w' = w
    · subst hw'
      have hcoord : (g : SAdeleRing F S).1 w' = completionNormSection w' t := by
        rw [← coe_sIdeleInfiniteCoord]
        simp [g]
      rw [hcoord]
      have hpow : ‖(completionNormSection w' t : w'.Completion)‖ ^ w'.mult ≤ 1 := by
        have hval := completionNormalizedAbsValue_completionNormSection w' t
        rw [completionNormalizedAbsValue_apply] at hval
        rw [hval, ht_coe]
        exact htReal_le_one
      have hmult_ne : w'.mult ≠ 0 := w'.mult_ne_zero
      by_contra hgt
      push Not at hgt
      have hpow_gt : (1 : ℝ) < ‖(completionNormSection w' t : w'.Completion)‖ ^ w'.mult :=
        one_lt_pow₀ hgt hmult_ne
      linarith
    · have hcoord : (g : SAdeleRing F S).1 w' = 1 := by
        rw [← coe_sIdeleInfiniteCoord]
        simp [g, hw']
      rw [hcoord, norm_one]
  have hfin_mem : ∀ v : S, (g : SAdeleRing F S).2 v ∈ v.1.adicCompletionIntegers F := by
    intro v
    have hcoord : (g : SAdeleRing F S).2 v = 1 := by
      rw [← coe_sIdeleFiniteCoord]
      simp [g]
    rw [hcoord]
    exact one_mem _
  have hge_term : c₀ ≤ (sSchwartzEval (stdTestFunction F S)
      ((sUnitEmbedding (1 : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) * g :
        SIdeleGroup F S) : SAdeleRing F S)).re := by
    rw [map_one, one_mul]
    exact stdTestFunction_re_ge_exp_neg_pi_card hinf_le hfin_mem
  have hterm_le_re : (sSchwartzEval (stdTestFunction F S)
      ((sUnitEmbedding (1 : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) * g :
        SIdeleGroup F S) : SAdeleRing F S)).re ≤ (sThetaSum (stdTestFunction F S) g).re := by
    rw [re_sThetaSum_stdTestFunction_eq_tsum]
    exact (summable_re_sThetaSum_stdTestFunction g).le_tsum 1
      (fun u _ ↦ sSchwartzEval_stdTestFunction_re_nonneg S _)
  have hge : c₀ ≤ ‖sThetaSum (stdTestFunction F S) g‖ :=
    (hge_term.trans hterm_le_re).trans (Complex.re_le_norm _)
  linarith

/-- Unboundedness as `|g|_{F,S} → 0+` whenever `S` is nonempty: for every number field `F` and
every nonempty finite set `S` of finite places, `Φ_{F,S}(stdTestFunction F S)` is unbounded on
arbitrarily small `|g|_{F,S} > 0` (so the strict positivity `ε > 0` in the small-norm decay
estimate is sharp even for `O(1)`). -/
theorem unbounded_sThetaSum_stdTestFunction_of_nonempty
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : S.Nonempty) :
    ∀ (M : ℝ) (η : ℝ), 0 < η →
      ∃ g : SIdeleGroup F S,
        ((sIdeleNorm g : ℝ≥0) : ℝ) < η ∧ M < ‖sThetaSum (stdTestFunction F S) g‖ := by
  classical
  obtain ⟨R, hR_nonneg, happrox⟩ :=
    TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le (K := F) S
  let nInf : ℝ := (Fintype.card (InfinitePlace F) : ℝ)
  have hnInf_pos : 0 < nInf := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hS_ge_one : (1 : ℝ) ≤ (#S : ℝ) := by
    exact_mod_cast hS.card_pos
  let T : ℝ := nInf * (R + 1)
  have hT_ge : R + 1 ≤ T := by
    have hnInf_ge : (1 : ℝ) ≤ nInf := by
      simpa [nInf] using (Nat.one_le_cast (α := ℝ)).mpr (Nat.succ_le_of_lt Fintype.card_pos)
    nlinarith [hR_nonneg]
  let x_inf : InfinitePlace F → ℝ := fun _ ↦ ((#S : ℝ) * T) / nInf
  let x_fin : HeightOneSpectrum (𝓞 F) → ℝ := fun _ ↦ -T
  have hsum_zero : (∑ w : InfinitePlace F, x_inf w) + ∑ v ∈ S, x_fin v = 0 := by
    simp only [x_inf, x_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : nInf * ((#S : ℝ) * T / nInf) = (#S : ℝ) * T := mul_div_cancel₀ _ hnInf_pos.ne'
    change nInf * ((#S : ℝ) * T / nInf) + (#S : ℝ) * (-T) = 0
    linarith
  obtain ⟨u, hu_inf, hu_fin⟩ := happrox x_inf x_fin hsum_zero
  have hu_gt_one : ∀ w : InfinitePlace F, 1 < w ((u : Fˣ) : F) := by
    intro w
    have hw := (abs_le.mp (hu_inf w)).1
    have hx_ge : R + 1 ≤ x_inf w := by
      have heq : x_inf w = (#S : ℝ) * (R + 1) := by
        simp only [x_inf, T]
        field_simp [hnInf_pos.ne']
      rw [heq]
      nlinarith [hR_nonneg, hS_ge_one]
    have hlog_pos : 0 < (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) := by linarith
    have hmult_pos : (0 : ℝ) < (w.mult : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero w.mult_ne_zero)
    have hlog_w_pos : 0 < Real.log (w ((u : Fˣ) : F)) := pos_of_mul_pos_right hlog_pos hmult_pos.le
    exact (Real.log_pos_iff (InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero).le).mp hlog_w_pos
  have hu_fin_le_one : ∀ v : S, FinitePlace.mk v.1 ((u : Fˣ) : F) ≤ 1 := by
    intro v
    have hv := (abs_le.mp (hu_fin v.1 v.2)).2
    have hlog_neg : Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ 0 := by
      simp only [x_fin] at hv
      linarith
    exact (Real.log_nonpos_iff (FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero).le).mp hlog_neg
  let ρ : ℝ := ∏ w : InfinitePlace F, (completionNormalizedAbsValue w
    (sIdeleInfiniteCoord w (sUnitEmbedding u)))⁻¹
  have hρ_pos : 0 < ρ := Finset.prod_pos fun w _ ↦ inv_pos.mpr <| by
    rw [completionNormalizedAbsValue_apply, norm_sIdeleInfiniteCoord_sUnitEmbedding]
    exact pow_pos (InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero) _
  have hρ_lt_one : ρ < 1 := by
    have hfactor : ∀ w : InfinitePlace F,
        (completionNormalizedAbsValue w (sIdeleInfiniteCoord w (sUnitEmbedding u)))⁻¹ < 1 := by
      intro w
      rw [completionNormalizedAbsValue_apply, norm_sIdeleInfiniteCoord_sUnitEmbedding]
      have hgt : 1 < w ((u : Fˣ) : F) ^ w.mult := one_lt_pow₀ (hu_gt_one w) w.mult_ne_zero
      exact inv_lt_one_of_one_lt₀ hgt
    have hnonneg : ∀ w : InfinitePlace F,
        0 ≤ (completionNormalizedAbsValue w (sIdeleInfiniteCoord w (sUnitEmbedding u)))⁻¹ := by
      intro w
      rw [completionNormalizedAbsValue_apply, norm_sIdeleInfiniteCoord_sUnitEmbedding]
      positivity
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
    dsimp only [ρ]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
    have hrest_le : ∏ w ∈ Finset.univ.erase w₀,
        (completionNormalizedAbsValue w (sIdeleInfiniteCoord w (sUnitEmbedding u)))⁻¹ ≤ 1 :=
      Finset.prod_le_one₀ (fun w _ ↦ hnonneg w) (fun w _ ↦ (hfactor w).le)
    have hrest_nonneg : 0 ≤ ∏ w ∈ Finset.univ.erase w₀,
        (completionNormalizedAbsValue w (sIdeleInfiniteCoord w (sUnitEmbedding u)))⁻¹ :=
      Finset.prod_nonneg fun w _ ↦ hnonneg w
    have hw₀_lt := hfactor w₀
    have hw₀_nonneg := hnonneg w₀
    nlinarith
  let c₀ : ℝ := Real.exp (-Real.pi * nInf)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  intro M η hη_pos
  obtain ⟨N₁, hN₁⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt_one).eventually_lt_const hη_pos).exists
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (M / c₀)
  let N : ℕ := max N₁ N₂
  have hρN_lt : ρ ^ N < η := by
    have hle : ρ ^ N ≤ ρ ^ N₁ := pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le (le_max_left _ _)
    exact hle.trans_lt hN₁
  have hMN_lt : M < ((N + 1 : ℕ) : ℝ) * c₀ := by
    have hN₂_le : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hgt : M / c₀ < ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact (div_lt_iff₀ hc₀_pos).mp hgt
  let gN : SIdeleGroup F S :=
    Units.mk
      (fun w : InfinitePlace F ↦ ((sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion)⁻¹) ^ N,
       fun _ : S ↦ (1 : _))
      (fun w : InfinitePlace F ↦ (sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion) ^ N,
       fun _ : S ↦ (1 : _))
      (by
        refine Prod.ext (funext fun w ↦ ?_) (funext fun _ ↦ one_mul _)
        change ((sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion)⁻¹) ^ N *
            (sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion) ^ N = 1
        rw [inv_pow, inv_mul_cancel₀
          (pow_ne_zero N (sIdeleInfiniteCoord w (sUnitEmbedding u)).ne_zero)])
      (by
        refine Prod.ext (funext fun w ↦ ?_) (funext fun _ ↦ one_mul _)
        change (sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion) ^ N *
            ((sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion)⁻¹) ^ N = 1
        rw [inv_pow, mul_inv_cancel₀
          (pow_ne_zero N (sIdeleInfiniteCoord w (sUnitEmbedding u)).ne_zero)])
  have hnorm_gN : ((sIdeleNorm gN : ℝ≥0) : ℝ) = ρ ^ N := by
    rw [coe_sIdeleNorm]
    have hfin1 : ∏ v : S, ‖(sIdeleFiniteCoord v gN : v.1.adicCompletion F)‖ = 1 :=
      Finset.prod_eq_one fun v _ ↦ by
        rw [coe_sIdeleFiniteCoord]
        exact norm_one
    rw [hfin1, mul_one, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [coe_sIdeleInfiniteCoord]
    change completionNormalizedAbsValue w
        (((sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion)⁻¹) ^ N) =
      (completionNormalizedAbsValue w (sIdeleInfiniteCoord w (sUnitEmbedding u)))⁻¹ ^ N
    simp only [completionNormalizedAbsValue_apply, norm_pow, norm_inv, ← inv_pow, ← pow_mul,
      mul_comm N w.mult]
  have hinj_pow : Function.Injective (fun k : ℕ ↦ u ^ k) := by
    intro k₁ k₂ hk
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hk' : u ^ k₁ = u ^ k₂ := hk
    have h1 : (((u ^ k₁ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) =
        (((u ^ k₂ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : Fˣ) : F) :=
      congrArg (fun x : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦ ((x : Fˣ) : F)) hk'
    have hw_eq := congrArg w₀ h1
    simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, map_pow] at hw_eq
    have hst : StrictMono (fun k : ℕ ↦ w₀ ((u : Fˣ) : F) ^ k) := by
      intro a b hab
      exact pow_lt_pow_right₀ (hu_gt_one w₀) hab
    exact hst.injective hw_eq
  let Tset : Finset ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
    (Finset.range (N + 1)).image (fun k : ℕ ↦ u ^ k)
  have hcard_T : Tset.card = N + 1 := by
    rw [Finset.card_image_of_injective _ hinj_pow, Finset.card_range]
  have hterm_ge : ∀ x ∈ Tset,
      c₀ ≤ (sSchwartzEval (stdTestFunction F S)
        ((sUnitEmbedding x * gN : SIdeleGroup F S) : SAdeleRing F S)).re := by
    intro x hx
    obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hx
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hinf_le : ∀ w : InfinitePlace F,
        ‖((sUnitEmbedding (u ^ k) * gN : SIdeleGroup F S) : SAdeleRing F S).1 w‖ ≤ 1 := by
      intro w
      have hcoord :
          ((sUnitEmbedding (u ^ k) * gN : SIdeleGroup F S) : SAdeleRing F S).1 w =
            (sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion) ^ k *
              ((sIdeleInfiniteCoord w (sUnitEmbedding u) : w.Completion)⁻¹) ^ N := by
        rw [← coe_sIdeleInfiniteCoord, map_mul, Units.val_mul, map_pow, map_pow,
          Units.val_pow_eq_pow_val, coe_sIdeleInfiniteCoord w gN]
      rw [hcoord, norm_mul, norm_pow, norm_pow, norm_inv,
        norm_sIdeleInfiniteCoord_sUnitEmbedding, inv_pow]
      have hpos : 0 < w ((u : Fˣ) : F) ^ N := pow_pos (InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero) N
      have hpow_le : w ((u : Fˣ) : F) ^ k ≤ w ((u : Fˣ) : F) ^ N :=
        pow_le_pow_right₀ (hu_gt_one w).le hk_le
      calc w ((u : Fˣ) : F) ^ k * (w ((u : Fˣ) : F) ^ N)⁻¹
          ≤ w ((u : Fˣ) : F) ^ N * (w ((u : Fˣ) : F) ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hpos.le)
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    have hfin_mem : ∀ v : S,
        ((sUnitEmbedding (u ^ k) * gN : SIdeleGroup F S) : SAdeleRing F S).2 v ∈
          v.1.adicCompletionIntegers F := by
      intro v
      have hcoord :
          ((sUnitEmbedding (u ^ k) * gN : SIdeleGroup F S) : SAdeleRing F S).2 v =
            algebraMap F (v.1.adicCompletion F) (((u ^ k : _) : Fˣ) : F) := by
        rw [← coe_sIdeleFiniteCoord, map_mul, Units.val_mul]
        have hgN_v : (sIdeleFiniteCoord v gN : v.1.adicCompletion F) = 1 :=
          coe_sIdeleFiniteCoord v gN
        rw [hgN_v, mul_one, coe_sIdeleFiniteCoord_sUnitEmbedding]
      rw [hcoord, ← FinitePlace.mk_apply_le_one_iff_algebraMap_mem]
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, map_pow]
      exact pow_le_one₀ (FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero).le (hu_fin_le_one v)
    exact stdTestFunction_re_ge_exp_neg_pi_card hinf_le hfin_mem
  have hsum_le : ((N + 1 : ℕ) : ℝ) * c₀ ≤ (sThetaSum (stdTestFunction F S) gN).re := by
    rw [re_sThetaSum_stdTestFunction_eq_tsum]
    have h1 : ((N + 1 : ℕ) : ℝ) * c₀ ≤
        ∑ x ∈ Tset, (sSchwartzEval (stdTestFunction F S)
          ((sUnitEmbedding x * gN : SIdeleGroup F S) : SAdeleRing F S)).re := by
      calc ((N + 1 : ℕ) : ℝ) * c₀ = ∑ _x ∈ Tset, c₀ := by
            rw [Finset.sum_const, hcard_T, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Tset, (sSchwartzEval (stdTestFunction F S)
              ((sUnitEmbedding x * gN : SIdeleGroup F S) : SAdeleRing F S)).re :=
            Finset.sum_le_sum hterm_ge
    exact h1.trans <| (summable_re_sThetaSum_stdTestFunction gN).sum_le_tsum Tset
      (fun u' _ ↦ sSchwartzEval_stdTestFunction_re_nonneg S _)
  refine ⟨gN, ?_, ?_⟩
  · rw [hnorm_gN]
    exact hρN_lt
  · exact hMN_lt.trans_le (hsum_le.trans (Complex.re_le_norm _))

/-- On `F = ℚ` with `S = ∅`, the compact norm-one `S`-idele class group `J_{ℚ,∅}¹` is trivial. -/
theorem subsingleton_sIdeleClassNormOne_rat_empty :
    Subsingleton (sIdeleClassNormOne ℚ ∅) := by
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  suffices htriv : ∀ c : sIdeleClassNormOne ℚ ∅, (c : SIdeleClassGroup ℚ ∅) = 1 from
    (htriv a).trans (htriv b).symm
  intro c
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (c : SIdeleClassGroup ℚ ∅)
  rw [← hg]
  have hg1 : sIdeleNorm g = 1 := by
    have hc1 : sIdeleClassNorm (c : SIdeleClassGroup ℚ ∅) = 1 :=
      (mem_sIdeleClassNormOne_iff).mp c.2
    rw [← hg, sIdeleClassNorm_mk] at hc1
    exact hc1
  let w : InfinitePlace ℚ := default
  have hw_real : w.IsReal := InfinitePlace.isReal_iff.mpr <| by
    ext q
    simp [InfinitePlace.embedding]
  have hnorm_w : ‖(sIdeleInfiniteCoord w g : w.Completion)‖ = 1 := by
    have hcoe := congrArg (fun x : ℝ≥0ˣ ↦ ((x : ℝ≥0) : ℝ)) hg1
    have hfin1 : ∏ v : (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
        ‖(sIdeleFiniteCoord v g : v.1.adicCompletion ℚ)‖ = 1 :=
      Finset.prod_eq_one fun v _ ↦ (Finset.notMem_empty v.1 v.2).elim
    rw [coe_sIdeleNorm, Units.val_one, NNReal.coe_one,
      Finset.prod_eq_single w (fun w' _ hw' ↦ (hw' (Subsingleton.elim w' w)).elim)
        (fun h ↦ (h (Finset.mem_univ w)).elim),
      hfin1, mul_one, completionNormalizedAbsValue_of_isReal w hw_real] at hcoe
    exact hcoe
  let e : w.Completion →+* ℝ := Completion.extensionEmbeddingOfIsReal hw_real
  have he_abs : |e (sIdeleInfiniteCoord w g : w.Completion)| = 1 := by
    have hnorm := (Completion.isometry_extensionEmbeddingOfIsReal hw_real).norm_map_of_map_zero
      (map_zero _) (sIdeleInfiniteCoord w g : w.Completion)
    simpa only [Real.norm_eq_abs, hnorm_w] using hnorm
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp he_abs with hpos | hneg
  · have hg_eq : g = 1 := by
      refine sIdeleGroup_ext (fun w' ↦ ?_) (fun v ↦ (Finset.notMem_empty v.1 v.2).elim)
      rw [Subsingleton.elim w' w]
      apply Units.ext
      apply (Completion.isometry_extensionEmbeddingOfIsReal hw_real).injective
      change e (sIdeleInfiniteCoord w g : w.Completion) =
        e (sIdeleInfiniteCoord w (1 : SIdeleGroup ℚ ∅))
      rw [hpos, map_one, Units.val_one, map_one]
    rw [hg_eq, QuotientGroup.mk_one]
  · have hneg1_mem : (-1 : ℚˣ) ∈ ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
      intro v _
      change v.valuation ℚ ((-1 : ℚˣ) : ℚ) = 1
      rw [Units.val_neg, Units.val_one, Valuation.map_neg, map_one]
    let uNeg : ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := ⟨-1, hneg1_mem⟩
    have hg_eq : g = sUnitEmbedding uNeg := by
      refine sIdeleGroup_ext (fun w' ↦ ?_) (fun v ↦ (Finset.notMem_empty v.1 v.2).elim)
      rw [Subsingleton.elim w' w]
      apply Units.ext
      apply (Completion.isometry_extensionEmbeddingOfIsReal hw_real).injective
      change e (sIdeleInfiniteCoord w g : w.Completion) =
        e (sIdeleInfiniteCoord w (sUnitEmbedding uNeg))
      rw [coe_sIdeleInfiniteCoord_sUnitEmbedding]
      have hu : ((uNeg : ℚˣ) : ℚ) = (-1 : ℚ) := rfl
      rw [hu, map_neg, map_one, map_neg, map_one, hneg]
    rw [hg_eq, QuotientGroup.eq_one_iff, mem_sUnitSubgroup_iff]
    exact ⟨uNeg, rfl⟩

/-- Concrete prime place of `ℚ` above `2` as an element of `HeightOneSpectrum (𝓞 ℚ)`. -/
def ratTwoPlace : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩

/-- **Concrete non-vacuity and sharpness witness on `ℚ`**:
1. For `S = ∅`, `Φ_{ℚ,∅}(stdTestFunction)` and `Φ_{ℚ,∅,1}(stdTestFunction)` both fail to tend to
   `0` as `|g|_{ℚ,∅} → 0+`, while `|g|_{ℚ,∅}^ε Φ_{ℚ,∅}(stdTestFunction) = o(1)` and
   `|g|_{ℚ,∅}^ε Φ_{ℚ,∅,1}(stdTestFunction) = o(1)` for every `ε > 0`.
2. For `S = {v₂}`, `Φ_{ℚ,{v₂}}(stdTestFunction)` is genuinely unbounded on arbitrarily small
   `|g|_{ℚ,{v₂}} > 0`, while `|g|_{ℚ,{v₂}}^ε Φ_{ℚ,{v₂}}(stdTestFunction) = o(1)` for every
   `ε > 0`. -/
theorem sharpness_rat_empty_and_singleton :
    (¬ Tendsto (sThetaSum (stdTestFunction ℚ ∅))
        (normZeroPlusFilter (sIdeleNorm (F := ℚ) (S := ∅))) (𝓝 0)) ∧
    (¬ Tendsto (sThetaSumChar (stdTestFunction ℚ ∅) 1)
        (normZeroPlusFilter (sIdeleNorm (F := ℚ) (S := ∅))) (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      ((fun g : SIdeleGroup ℚ ∅ ↦
          ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSum (stdTestFunction ℚ ∅) g)
          =o[normZeroPlusFilter (sIdeleNorm (F := ℚ) (S := ∅))] (fun _ ↦ (1 : ℂ))) ∧
      ((fun g : SIdeleGroup ℚ ∅ ↦
          ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) * sThetaSumChar (stdTestFunction ℚ ∅) 1 g)
          =o[normZeroPlusFilter (sIdeleNorm (F := ℚ) (S := ∅))] (fun _ ↦ (1 : ℂ)))) ∧
    (∀ (M η : ℝ), 0 < η →
      ∃ g : SIdeleGroup ℚ {ratTwoPlace},
        ((sIdeleNorm g : ℝ≥0) : ℝ) < η ∧
          M < ‖sThetaSum (stdTestFunction ℚ {ratTwoPlace}) g‖) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun g : SIdeleGroup ℚ {ratTwoPlace} ↦
        ((((sIdeleNorm g : ℝ≥0) : ℝ) ^ ε : ℝ) : ℂ) *
          sThetaSum (stdTestFunction ℚ {ratTwoPlace}) g)
        =o[normZeroPlusFilter (sIdeleNorm (F := ℚ) (S := {ratTwoPlace}))] (fun _ ↦ (1 : ℂ))) := by
  have hchar_eq : sThetaSumChar (stdTestFunction ℚ ∅) 1 = sThetaSum (stdTestFunction ℚ ∅) := by
    funext g
    have : Subsingleton (sIdeleClassNormOne ℚ ∅) := subsingleton_sIdeleClassNormOne_rat_empty
    let _ : MeasurableSpace (sIdeleClassNormOne ℚ ∅) := borel (sIdeleClassNormOne ℚ ∅)
    have hconst : (fun h : sIdeleClassNormOne ℚ ∅ ↦
        sThetaSumClass (stdTestFunction ℚ ∅)
            ((g : SIdeleClassGroup ℚ ∅) * (h : SIdeleClassGroup ℚ ∅)) *
          (((1 : sIdeleClassNormOne ℚ ∅ →ₜ* ℂˣ) h : ℂ)⁻¹)) =
        fun _ ↦ sThetaSum (stdTestFunction ℚ ∅) g := by
      funext h
      have h1 : h = 1 := Subsingleton.elim h 1
      subst h1
      simp
    rw [sThetaSumChar_eq_sThetaSumCharClass, sThetaSumCharClass_def, hconst,
      integral_const, sIdeleClassNormOneHaar_real_univ ∅, one_smul]
  refine ⟨not_tendsto_sThetaSum_stdTestFunction_zero ∅, ?_,
    fun ε hε ↦ ⟨isLittleO_rpow_mul_sThetaSum_one _ hε,
      isLittleO_rpow_mul_sThetaSumChar_one _ 1 hε⟩,
    unbounded_sThetaSum_stdTestFunction_of_nonempty (Finset.singleton_nonempty ratTwoPlace),
    fun ε hε ↦ isLittleO_rpow_mul_sThetaSum_one _ hε⟩
  rw [hchar_eq]
  exact not_tendsto_sThetaSum_stdTestFunction_zero ∅

end Sharpness

end NumberField.AdelicTheta.SUnitDecay
