/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_5.QuotientHaar
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_5.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic

/-!
# Homogeneous global adelic theta-function operators

For a number field `K` and a continuous unitary character `ω : C_K¹ → Circle` of the compact
norm-one idele class group `C_K¹ = IdeleClassGroup.normOne K`, this module constructs the
`ω`-homogeneous global adelic theta-function operator

`Φ_{K,ω} : 𝓢(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)`

given by averaging the global adelic theta-function `Φ_K(f)(g) = ∑_{ξ ∈ Kˣ} f(ξ g)` over `C_K¹`
against a Haar measure `μ₁`:

`Φ_{K,ω}(f)(g) := ∫_{h ∈ C_K¹} Φ_K(f)(h g) ω(h) dμ₁(h)`.

When `μ₁` is induced from a Haar measure `μ` on `GL₁(𝔸_K)¹` and counting measure on `Kˣ` via the
explicit relatively compact fundamental domain `E_K¹ ⊂ GL₁(𝔸_K)¹`, we prove the full unfolding
identity and absolute convergence / continuity theory:

1. **Absolute convergence, continuity, and homogeneity of the unfolded integral**: for every
   `f ∈ 𝓢(𝔸_K)` and `g ∈ 𝕀_K`, letting `ω̃ : GL₁(𝔸_K)¹ → Circle` be the pullback of `ω` along the
   quotient map `GL₁(𝔸_K)¹ → C_K¹`, the integral
   `∫_{h ∈ GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)`
   converges absolutely, defines a continuous `Kˣ`-invariant function of `g ∈ 𝕀_K`, and is
   `ω̃`-homogeneous under left translation by `GL₁(𝔸_K)¹`.
2. **Unfolding identity**: as functions of `g ∈ 𝕀_K`,
   `Φ_{K,ω}(f)(mk g) = ∫_{h ∈ GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)`;
   in particular `Φ_{K,ω}(f)` is continuous on `C_K` and `ω`-homogeneous under left translation
   by `C_K¹`.
3. **Descent and radial trivialization to `C(C_K / C_K¹, ℂ)`**: for `ω = 1`, `Φ_{K,1}(f)` descends
   canonically to `C(C_K / C_K¹, ℂ) ≃ C(ℝ>0, ℂ)`. For a general character `ω` and any infinite
   place `w`, pulling back along the norm section `ideleClassNormSection K w` gives a `ℂ`-linear
   operator `𝓢(𝔸_K) →ₗ[ℂ] C(C_K / C_K¹, ℂ)` from which `Φ_{K,ω}(f)` is uniquely recovered via the
   splitting `C_K ≃ C_K¹ × ℝ>0`.
4. **Non-vacuity**: for every number field `K` (and concretely for `K = ℚ`), the standard adelic
   Gaussian `f₀` has strictly positive real part under `Φ_{K,1}`, witnessing non-vanishing of the
   operators on genuine intended-domain objects.

## Main definitions

* `NumberField.AdelicTheta.NormOneChar`: continuous characters `ω : C_K¹ →ₜ* Circle`.
* `NumberField.AdelicTheta.NormOneChar.lift`: pullback `ω̃ : GL₁(𝔸_K)¹ →ₜ* Circle`.
* `NumberField.AdelicTheta.NormOneChar.ofHeckeCharacter`: restriction of any `HeckeCharacter K`
  to `C_K¹` (valued in `Circle` by compactness of `C_K¹`).
* `NumberField.AdelicTheta.IsCharHomogeneous` and `NumberField.AdelicTheta.IsLiftCharHomogeneous`:
  `ω`-homogeneity predicates under left translation by `C_K¹` and `GL₁(𝔸_K)¹`.
* `NumberField.AdelicTheta.adelicHomogThetaFun`, `NumberField.AdelicTheta.adelicHomogTheta`, and
  `NumberField.AdelicTheta.adelicHomogThetaOp`: the `ℂ`-linear operator
  `Φ_{K,ω} : 𝓢(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)`.
* `NumberField.AdelicTheta.adelicHomogThetaUnfolded`: the unfolded integral
  `∫_{GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)`.
* `NumberField.AdelicTheta.adelicHomogThetaQuotientOp` and
  `NumberField.AdelicTheta.adelicHomogThetaRadialOp`: descended and radially trivialized operators
  `𝓢(𝔸_K) →ₗ[ℂ] C(C_K / C_K¹, ℂ)`.

## Main results

* `NumberField.AdelicTheta.integrable_adelicHomogThetaIntegrand`: absolute convergence of
  `∫_{GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)`.
* `NumberField.AdelicTheta.continuous_adelicHomogThetaUnfolded`: continuity of the unfolded
  integral in `g ∈ 𝕀_K` via dominated convergence.
* `NumberField.AdelicTheta.isLiftCharHomogeneous_adelicHomogThetaUnfolded`: `ω̃`-homogeneity of
  the unfolded integral under left translation by `GL₁(𝔸_K)¹`.
* `NumberField.AdelicTheta.adelicHomogTheta_mk_eq_unfolded`: the unfolding identity
  `Φ_{K,ω}(f)(mk g) = ∫_{GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)`.
* `NumberField.AdelicTheta.adelicHomogTheta_mk_eq_unfolded_of_measure_eq`: unfolding identity for
  any Haar measures `μ₁` on `C_K¹` and `μ` on `GL₁(𝔸_K)¹` with `μ (E_K¹) = μ₁ Set.univ`.
* `NumberField.AdelicTheta.isCharHomogeneous_adelicHomogTheta`: `ω`-homogeneity of `Φ_{K,ω}(f)`.
* `NumberField.AdelicTheta.adelicHomogTheta_eq_mul_radialOp`: reconstruction of `Φ_{K,ω}(f)` from
  its radial restriction on `C_K / C_K¹`.
* `NumberField.AdelicTheta.adelicHomogTheta_one_standardAdelicGaussian_re_pos`: positivity of
  `Φ_{K,1}(f₀)` for the standard adelic Gaussian.
-/

public section
noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields MeasureTheory Filter Topology Set
open scoped NNReal ENNReal Pointwise

namespace NumberField.AdelicTheta

variable (K : Type*) [Field K] [NumberField K]

/-! ### Continuous characters of `C_K¹` and their lifts to `GL₁(𝔸_K)¹` -/

/-- A continuous unitary character `ω : C_K¹ → U(1)` of the compact norm-one idele class group
`C_K¹`. -/
abbrev NormOneChar := ContinuousMonoidHom (IdeleClassGroup.normOne K) Circle

variable {K}

namespace NormOneChar

/-- The pullback `ω̃ : GL₁(𝔸_K)¹ → U(1)` of a character `ω ∈ (C_K¹)̂` along the quotient
homomorphism `GL₁(𝔸_K)¹ → C_K¹`. -/
def lift (ω : NormOneChar K) : ContinuousMonoidHom (ideleNormOne K) Circle :=
  ω.comp (normOneQuotientHom K)

@[simp]
theorem lift_apply (ω : NormOneChar K) (h : ideleNormOne K) :
    ω.lift h = ω (normOneQuotientHom K h) := by
  rw [lift]
  rfl

/-- The pulled-back character `ω̃` is trivial on principal norm-one ideles `Kˣ`. -/
theorem lift_unitEmbeddingNormOne (ω : NormOneChar K) (ξ : Kˣ) :
    ω.lift (unitEmbeddingNormOne K ξ) = 1 := by
  have hker : normOneQuotientHom K (unitEmbeddingNormOne K ξ) = 1 := by
    change (normOneQuotientHom K).toMonoidHom (unitEmbeddingNormOne K ξ) = 1
    rw [← MonoidHom.mem_ker, ker_normOneQuotientHom K, mem_principalNormOneSubgroup_iff]
    exact ⟨ξ, (coe_unitEmbeddingNormOne ξ).symm⟩
  rw [lift_apply, hker, map_one]

/-- The pulled-back character `ω̃` is invariant under multiplication by `Kˣ`. -/
theorem lift_unitEmbeddingNormOne_mul (ω : NormOneChar K) (ξ : Kˣ) (h : ideleNormOne K) :
    ω.lift (unitEmbeddingNormOne K ξ * h) = ω.lift h := by
  rw [map_mul, lift_unitEmbeddingNormOne, one_mul]

/-- Every value of `ω : C_K¹ → Circle` has unit complex norm. -/
theorem norm_coe_apply (ω : NormOneChar K) (c : IdeleClassGroup.normOne K) :
    ‖(ω c : ℂ)‖ = 1 :=
  Circle.norm_coe (ω c)

/-- Every value of `ω̃ : GL₁(𝔸_K)¹ → Circle` has unit complex norm. -/
theorem norm_coe_lift_apply (ω : NormOneChar K) (h : ideleNormOne K) :
    ‖(ω.lift h : ℂ)‖ = 1 :=
  Circle.norm_coe (ω.lift h)

/-- Every `HeckeCharacter K` takes values in the unit circle on the compact subgroup `C_K¹`. -/
theorem norm_heckeCharacter_apply_eq_one (χ : HeckeCharacter K) (c : IdeleClassGroup.normOne K) :
    ‖((χ (c : IdeleClassGroup (𝓞 K) K) : ℂˣ) : ℂ)‖ = 1 := by
  let g : IdeleClassGroup.normOne K → ℝ :=
    fun x ↦ ‖((χ (x : IdeleClassGroup (𝓞 K) K) : ℂˣ) : ℂ)‖
  have hg_cont : Continuous g :=
    continuous_norm.comp <| Units.continuous_val.comp <|
      χ.continuous.comp continuous_subtype_val
  obtain ⟨B, hB⟩ := (isCompact_univ.image hg_cont).bddAbove
  have hg_pow : ∀ (x : IdeleClassGroup.normOne K) (n : ℕ), g x ^ n ≤ B := fun x n ↦ by
    have hpow : g (x ^ n) = g x ^ n := by
      simp only [g, Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val, norm_pow]
    rw [← hpow]
    exact hB ⟨x ^ n, Set.mem_univ _, rfl⟩
  have hle : g c ≤ 1 := by
    by_contra hgt
    have h1 : 1 < g c := lt_of_not_ge hgt
    have hlim := tendsto_pow_atTop_atTop_of_one_lt h1
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp hlim (B + 1)).exists
    exact absurd (hg_pow c m) (not_le.mpr (by linarith))
  have hge : 1 ≤ g c := by
    have hinv_le : g c⁻¹ ≤ 1 := by
      by_contra hgt
      have h1 : 1 < g c⁻¹ := lt_of_not_ge hgt
      have hlim := tendsto_pow_atTop_atTop_of_one_lt h1
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp hlim (B + 1)).exists
      exact absurd (hg_pow c⁻¹ m) (not_le.mpr (by linarith))
    have hprod : g c * g c⁻¹ = 1 := by
      simp only [g, Subgroup.coe_inv, map_inv, ← norm_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, norm_one]
    have hpos : 0 < g c := norm_pos_iff.mpr (Units.ne_zero _)
    nlinarith
  exact le_antisymm hle hge

/-- Restricting any `HeckeCharacter K` to the compact subgroup `C_K¹` yields a `NormOneChar K`. -/
def ofHeckeCharacter (χ : HeckeCharacter K) : NormOneChar K where
  toMonoidHom :=
    { toFun := fun c ↦
        ⟨((χ (c : IdeleClassGroup (𝓞 K) K) : ℂˣ) : ℂ),
          mem_sphere_zero_iff_norm.mpr (norm_heckeCharacter_apply_eq_one χ c)⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun a b ↦ by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, map_mul, Units.val_mul]
        rfl }
  continuous_toFun :=
    Continuous.subtype_mk
      (Units.continuous_val.comp (χ.continuous.comp continuous_subtype_val)) _

@[simp]
theorem coe_ofHeckeCharacter_apply (χ : HeckeCharacter K) (c : IdeleClassGroup.normOne K) :
    ((ofHeckeCharacter χ c : Circle) : ℂ) = ((χ (c : IdeleClassGroup (𝓞 K) K) : ℂˣ) : ℂ) := by
  rw [ofHeckeCharacter]
  rfl

end NormOneChar

/-! ### `ω`-homogeneity predicates -/

/-- A function `F : C_K → ℂ` is **`ω`-homogeneous** under the continuous left-translation action
`(L_{h₀} F)(g) = F(h₀⁻¹ g)` of `C_K¹` if `F(h₀⁻¹ g) = ω(h₀) F(g)` for all `h₀ ∈ C_K¹`,
`g ∈ C_K`. -/
def IsCharHomogeneous (ω : NormOneChar K) (F : IdeleClassGroup (𝓞 K) K → ℂ) : Prop :=
  ∀ (h₀ : IdeleClassGroup.normOne K) (g : IdeleClassGroup (𝓞 K) K),
    F (((h₀⁻¹ : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * g) = (ω h₀ : ℂ) * F g

/-- Equivalent formulation of `ω`-homogeneity via direct left multiplication:
`F(h₀ g) = ω(h₀)⁻¹ F(g)`. -/
theorem isCharHomogeneous_iff_mul_left (ω : NormOneChar K) (F : IdeleClassGroup (𝓞 K) K → ℂ) :
    IsCharHomogeneous ω F ↔
      ∀ (h₀ : IdeleClassGroup.normOne K) (g : IdeleClassGroup (𝓞 K) K),
        F ((h₀ : IdeleClassGroup (𝓞 K) K) * g) = (ω h₀ : ℂ)⁻¹ * F g := by
  constructor
  · intro h h₀ g
    have hinv := h h₀⁻¹ g
    simp only [inv_inv, map_inv, Circle.coe_inv_eq_conj] at hinv
    rw [hinv, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  · intro h h₀ g
    have hinv := h h₀⁻¹ g
    rw [map_inv, Circle.coe_inv, inv_inv] at hinv
    exact hinv

/-- A function `F : 𝕀_K → ℂ` is **`ω̃`-homogeneous** under left translation by `GL₁(𝔸_K)¹` if
`F(h₀⁻¹ g) = ω̃(h₀) F(g)` for all `h₀ ∈ GL₁(𝔸_K)¹`, `g ∈ 𝕀_K`. -/
def IsLiftCharHomogeneous (ω : NormOneChar K) (F : IdeleGroup (𝓞 K) K → ℂ) : Prop :=
  ∀ (h₀ : ideleNormOne K) (g : IdeleGroup (𝓞 K) K),
    F (((h₀⁻¹ : ideleNormOne K) : IdeleGroup (𝓞 K) K) * g) = (ω.lift h₀ : ℂ) * F g

/-- Equivalent formulation of `ω̃`-homogeneity via direct left multiplication:
`F(h₀ g) = ω̃(h₀)⁻¹ F(g)`. -/
theorem isLiftCharHomogeneous_iff_mul_left (ω : NormOneChar K) (F : IdeleGroup (𝓞 K) K → ℂ) :
    IsLiftCharHomogeneous ω F ↔
      ∀ (h₀ : ideleNormOne K) (g : IdeleGroup (𝓞 K) K),
        F ((h₀ : IdeleGroup (𝓞 K) K) * g) = (ω.lift h₀ : ℂ)⁻¹ * F g := by
  constructor
  · intro h h₀ g
    have hinv := h h₀⁻¹ g
    rw [inv_inv, map_inv, Circle.coe_inv] at hinv
    exact hinv
  · intro h h₀ g
    have hinv := h h₀⁻¹ g
    rw [map_inv, Circle.coe_inv, inv_inv] at hinv
    exact hinv

/-! ### The homogeneous global adelic theta-function operator `Φ_{K,ω}` -/

section Definition

variable [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]

/-- Pointwise formula for the **`ω`-homogeneous global adelic theta-function**:
`Φ_{K,ω}(f)(g) := ∫_{h ∈ C_K¹} Φ_K(f)(h g) ω(h) dμ₁(h)`. -/
def adelicHomogThetaFun (μ₁ : Measure (IdeleClassGroup.normOne K))
    (ω : NormOneChar K) (f : adelicSchwartz K) (g : IdeleClassGroup (𝓞 K) K) : ℂ :=
  ∫ h : IdeleClassGroup.normOne K,
    adelicTheta f ((h : IdeleClassGroup (𝓞 K) K) * g) * (ω h : ℂ) ∂μ₁

omit [BorelSpace (IdeleClassGroup.normOne K)] in
/-- Unfolding formula for `adelicHomogThetaFun`. -/
theorem adelicHomogThetaFun_def (μ₁ : Measure (IdeleClassGroup.normOne K))
    (ω : NormOneChar K) (f : adelicSchwartz K) (g : IdeleClassGroup (𝓞 K) K) :
    adelicHomogThetaFun μ₁ ω f g =
      ∫ h : IdeleClassGroup.normOne K,
        adelicTheta f ((h : IdeleClassGroup (𝓞 K) K) * g) * (ω h : ℂ) ∂μ₁ := by
  rw [adelicHomogThetaFun]

/-- For every finite Borel measure `μ₁` on compact `C_K¹`, the integrand `h ↦ Φ_K(f)(h g) ω(h)`
is continuous and therefore integrable on `C_K¹`. -/
theorem integrable_adelicTheta_mul_char (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] (ω : NormOneChar K) (f : adelicSchwartz K)
    (g : IdeleClassGroup (𝓞 K) K) :
    Integrable (fun h : IdeleClassGroup.normOne K ↦
      adelicTheta f ((h : IdeleClassGroup (𝓞 K) K) * g) * (ω h : ℂ)) μ₁ := by
  have hcont : Continuous (fun h : IdeleClassGroup.normOne K ↦
      adelicTheta f ((h : IdeleClassGroup (𝓞 K) K) * g) * (ω h : ℂ)) :=
    ((adelicTheta f).continuous.comp (continuous_subtype_val.mul continuous_const)).mul
      (continuous_subtype_val.comp ω.continuous)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [BorelSpace (IdeleClassGroup.normOne K)] in
/-- `Φ_{K,ω}(0)(g) = 0`. -/
@[simp]
theorem adelicHomogThetaFun_zero (μ₁ : Measure (IdeleClassGroup.normOne K))
    (ω : NormOneChar K) (g : IdeleClassGroup (𝓞 K) K) :
    adelicHomogThetaFun μ₁ ω 0 g = 0 := by
  have hzero : ∀ c : IdeleClassGroup (𝓞 K) K, adelicTheta (0 : adelicSchwartz K) c = 0 := by
    intro c
    have := congrArg (fun F : C(IdeleClassGroup (𝓞 K) K, ℂ) ↦ F c)
      (map_zero (adelicThetaOp K))
    simpa [adelicThetaOp_apply] using this
  simp [adelicHomogThetaFun, hzero]

/-- Additivity of `Φ_{K,ω}(f)(g)` in `f ∈ 𝓢(𝔸_K)`. -/
theorem adelicHomogThetaFun_add (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (ω : NormOneChar K) (f₁ f₂ : adelicSchwartz K) (g : IdeleClassGroup (𝓞 K) K) :
    adelicHomogThetaFun μ₁ ω (f₁ + f₂) g =
      adelicHomogThetaFun μ₁ ω f₁ g + adelicHomogThetaFun μ₁ ω f₂ g := by
  have hadd : ∀ c : IdeleClassGroup (𝓞 K) K,
      adelicTheta (f₁ + f₂) c = adelicTheta f₁ c + adelicTheta f₂ c := fun c ↦ by
    have := congrArg (fun F : C(IdeleClassGroup (𝓞 K) K, ℂ) ↦ F c)
      (map_add (adelicThetaOp K) f₁ f₂)
    simpa [adelicThetaOp_apply] using this
  simp only [adelicHomogThetaFun, hadd, add_mul]
  exact integral_add (integrable_adelicTheta_mul_char μ₁ ω f₁ g)
    (integrable_adelicTheta_mul_char μ₁ ω f₂ g)

omit [BorelSpace (IdeleClassGroup.normOne K)] in
/-- `ℂ`-homogeneity of `Φ_{K,ω}(f)(g)` in `f ∈ 𝓢(𝔸_K)`. -/
theorem adelicHomogThetaFun_smul (μ₁ : Measure (IdeleClassGroup.normOne K))
    (ω : NormOneChar K) (a : ℂ) (f : adelicSchwartz K) (g : IdeleClassGroup (𝓞 K) K) :
    adelicHomogThetaFun μ₁ ω (a • f) g = a * adelicHomogThetaFun μ₁ ω f g := by
  have hsmul : ∀ c : IdeleClassGroup (𝓞 K) K,
      adelicTheta (a • f) c = a * adelicTheta f c := fun c ↦ by
    have h := congrArg (fun F : C(IdeleClassGroup (𝓞 K) K, ℂ) ↦ F c)
      ((adelicThetaOp K).map_smul a f)
    simpa only [adelicThetaOp_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] using h
  simp only [adelicHomogThetaFun, hsmul, mul_assoc]
  exact integral_const_mul a _

/-- **Continuity of `Φ_{K,ω}(f)` on `C_K`** for any finite Borel measure `μ₁` on `C_K¹`. -/
theorem continuous_adelicHomogThetaFun (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] (ω : NormOneChar K) (f : adelicSchwartz K) :
    Continuous (adelicHomogThetaFun μ₁ ω f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨S, hS_comp, hS_nhds⟩ := exists_compact_mem_nhds g₀
  -- The image of the compact set `C_K¹ × S` under `(h, g) ↦ ‖Φ_K(f)(h g)‖` is bounded above.
  have hprod_comp : IsCompact ((Set.univ : Set (IdeleClassGroup.normOne K)) ×ˢ S) :=
    isCompact_univ.prod hS_comp
  have hnorm_cont : Continuous (fun p : IdeleClassGroup.normOne K × IdeleClassGroup (𝓞 K) K ↦
      ‖adelicTheta f ((p.1 : IdeleClassGroup (𝓞 K) K) * p.2)‖) :=
    continuous_norm.comp <| (adelicTheta f).continuous.comp <|
      (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  obtain ⟨C₀, hC₀⟩ := (hprod_comp.image hnorm_cont).bddAbove
  let C : ℝ := max C₀ 0
  refine continuousAt_of_dominated (bound := fun _ : IdeleClassGroup.normOne K ↦ C) ?_ ?_
    (integrable_const C) ?_
  · refine Filter.Eventually.of_forall fun g ↦ ?_
    exact (integrable_adelicTheta_mul_char μ₁ ω f g).aestronglyMeasurable
  · filter_upwards [hS_nhds] with g hg
    refine Filter.Eventually.of_forall fun h ↦ ?_
    rw [norm_mul, NormOneChar.norm_coe_apply, mul_one]
    exact (hC₀ ⟨(h, g), ⟨Set.mem_univ _, hg⟩, rfl⟩).trans (le_max_left C₀ 0)
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    exact (((adelicTheta f).continuous.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousAt

/-- **`ω`-homogeneity of `Φ_{K,ω}(f)`** under left translation by `C_K¹` for any left-invariant
measure `μ₁` on `C_K¹`: `Φ_{K,ω}(f)(h₀⁻¹ g) = ω(h₀) Φ_{K,ω}(f)(g)`. -/
theorem isCharHomogeneous_adelicHomogThetaFun (μ₁ : Measure (IdeleClassGroup.normOne K))
    [μ₁.IsMulLeftInvariant] (ω : NormOneChar K) (f : adelicSchwartz K) :
    IsCharHomogeneous ω (adelicHomogThetaFun μ₁ ω f) := by
  intro h₀ g
  rw [adelicHomogThetaFun, adelicHomogThetaFun, ← integral_const_mul]
  rw [← integral_mul_left_eq_self (μ := μ₁)
    (fun h : IdeleClassGroup.normOne K ↦
      adelicTheta f ((h : IdeleClassGroup (𝓞 K) K) *
        (((h₀⁻¹ : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * g)) * (ω h : ℂ)) h₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have hmul : (((h₀ * h : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K)) *
      (((h₀⁻¹ : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * g) =
      (h : IdeleClassGroup (𝓞 K) K) * g := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [mul_comm (h₀ : IdeleClassGroup (𝓞 K) K) (h : IdeleClassGroup (𝓞 K) K), mul_assoc,
      ← mul_assoc (h₀ : IdeleClassGroup (𝓞 K) K), mul_inv_cancel, one_mul]
  have hωmul : ω (h₀ * h) = ω h₀ * ω h := map_mul ω h₀ h
  rw [hmul, hωmul, Circle.coe_mul]
  ring

/-- The **`ω`-homogeneous global adelic theta-function** `Φ_{K,ω}(f) ∈ C(C_K, ℂ)`. -/
def adelicHomogTheta (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (ω : NormOneChar K) (f : adelicSchwartz K) : C(IdeleClassGroup (𝓞 K) K, ℂ) where
  toFun := adelicHomogThetaFun μ₁ ω f
  continuous_toFun := continuous_adelicHomogThetaFun μ₁ ω f

@[simp]
theorem adelicHomogTheta_apply (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (ω : NormOneChar K) (f : adelicSchwartz K) (g : IdeleClassGroup (𝓞 K) K) :
    adelicHomogTheta μ₁ ω f g =
      ∫ h : IdeleClassGroup.normOne K,
        adelicTheta f ((h : IdeleClassGroup (𝓞 K) K) * g) * (ω h : ℂ) ∂μ₁ := by
  change adelicHomogThetaFun μ₁ ω f g = _
  rw [adelicHomogThetaFun]

/-- `Φ_{K,ω}(f)` is `ω`-homogeneous under left translation by `C_K¹`. -/
theorem isCharHomogeneous_adelicHomogTheta (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] (ω : NormOneChar K) (f : adelicSchwartz K) :
    IsCharHomogeneous ω (adelicHomogTheta μ₁ ω f) :=
  isCharHomogeneous_adelicHomogThetaFun μ₁ ω f

/-- Direct left-translation formula: `Φ_{K,ω}(f)(h₀ g) = ω(h₀)⁻¹ Φ_{K,ω}(f)(g)`. -/
theorem adelicHomogTheta_mul_left (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] (ω : NormOneChar K) (f : adelicSchwartz K)
    (h₀ : IdeleClassGroup.normOne K) (g : IdeleClassGroup (𝓞 K) K) :
    adelicHomogTheta μ₁ ω f ((h₀ : IdeleClassGroup (𝓞 K) K) * g) =
      (ω h₀ : ℂ)⁻¹ * adelicHomogTheta μ₁ ω f g :=
  (isCharHomogeneous_iff_mul_left ω _).mp
    (isCharHomogeneous_adelicHomogTheta μ₁ ω f) h₀ g

variable (K) in
/-- The `ℂ`-linear homogeneous global adelic theta-function operator
`Φ_{K,ω} : 𝓢(𝔸_K) →ₗ[ℂ] C(C_K, ℂ)`. -/
def adelicHomogThetaOp (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (ω : NormOneChar K) : adelicSchwartz K →ₗ[ℂ] C(IdeleClassGroup (𝓞 K) K, ℂ) where
  toFun := adelicHomogTheta μ₁ ω
  map_add' f₁ f₂ := by
    ext g
    exact adelicHomogThetaFun_add μ₁ ω f₁ f₂ g
  map_smul' a f := by
    ext g
    exact adelicHomogThetaFun_smul μ₁ ω a f g

@[simp]
theorem adelicHomogThetaOp_apply (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (ω : NormOneChar K) (f : adelicSchwartz K) :
    adelicHomogThetaOp K μ₁ ω f = adelicHomogTheta μ₁ ω f := by
  rw [adelicHomogThetaOp]
  rfl

end Definition

/-! ### Unfolding over `GL₁(𝔸_K)¹`, absolute convergence, and continuity -/

section Unfolding

variable [MeasurableSpace (ideleNormOne K)] [BorelSpace (ideleNormOne K)]
variable [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]

omit [BorelSpace (ideleNormOne K)]
  [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- The unfolded integral on `GL₁(𝔸_K)¹`:
`g ↦ ∫_{h ∈ GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)`. -/
def adelicHomogThetaUnfolded (μ : Measure (ideleNormOne K)) (ω : NormOneChar K)
    (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) : ℂ :=
  ∫ h : ideleNormOne K,
    (f : AdeleRing (𝓞 K) K → ℂ)
      (((h : IdeleGroup (𝓞 K) K) * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
      (ω.lift h : ℂ) ∂μ

omit [BorelSpace (ideleNormOne K)]
  [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- Unfolding formula for `adelicHomogThetaUnfolded`. -/
theorem adelicHomogThetaUnfolded_def (μ : Measure (ideleNormOne K)) (ω : NormOneChar K)
    (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicHomogThetaUnfolded μ ω f g =
      ∫ h : ideleNormOne K,
        (f : AdeleRing (𝓞 K) K → ℂ)
          (((h : IdeleGroup (𝓞 K) K) * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
          (ω.lift h : ℂ) ∂μ := by
  rw [adelicHomogThetaUnfolded]

/-- **Quotient vs. fundamental-domain norm integral**:
the Lebesgue integral of `h ↦ ‖f(h g) ω̃(h)‖ₑ` over `GL₁(𝔸_K)¹` equals both the integral of
`c ↦ ∑_{ξ ∈ Kˣ} |f(ξ c g)|` over `C_K¹` against the induced Haar measure and the integral of
`h ↦ ∑_{ξ ∈ Kˣ} |f(ξ h g)|` over `E_K¹`. -/
theorem lintegral_adelicHomogThetaIntegrand_eq (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] (ω : NormOneChar K) (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    (∫⁻ h : ideleNormOne K,
        ‖(f : AdeleRing (𝓞 K) K → ℂ)
          (((h : IdeleGroup (𝓞 K) K) * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
          (ω.lift h : ℂ)‖ₑ ∂μ =
      ∫⁻ c : IdeleClassGroup.normOne K,
        ENNReal.ofReal (adelicThetaNorm f
          ((c : IdeleClassGroup (𝓞 K) K) * QuotientGroup.mk g))
        ∂(inducedNormOneClassMeasure K μ)) ∧
    (∫⁻ c : IdeleClassGroup.normOne K,
        ENNReal.ofReal (adelicThetaNorm f
          ((c : IdeleClassGroup (𝓞 K) K) * QuotientGroup.mk g))
        ∂(inducedNormOneClassMeasure K μ) =
      ∫⁻ h in ideleNormOneFundamentalDomain K,
        ENNReal.ofReal (adelicThetaNormIdele f ((h : IdeleGroup (𝓞 K) K) * g)) ∂μ) := by
  have hF_cont : Continuous (fun h : ideleNormOne K ↦
      (f : AdeleRing (𝓞 K) K → ℂ)
        (((h : IdeleGroup (𝓞 K) K) * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
        (ω.lift h : ℂ)) :=
    ((continuous_of_mem_adelicSchwartz f.2).comp
      (Units.continuous_val.comp (continuous_subtype_val.mul continuous_const))).mul
      (continuous_subtype_val.comp ω.lift.continuous)
  have hk_cont : Continuous (fun c : IdeleClassGroup.normOne K ↦
      ENNReal.ofReal (adelicThetaNorm f
        ((c : IdeleClassGroup (𝓞 K) K) * QuotientGroup.mk g))) :=
    ENNReal.continuous_ofReal.comp <|
      (adelicThetaNorm f).continuous.comp (continuous_subtype_val.mul continuous_const)
  have hsum : ∀ h : ideleNormOne K,
      ENNReal.ofReal (adelicThetaNorm f
          (((normOneQuotientHom K h : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) *
            QuotientGroup.mk g)) =
        ∑' ξ : Kˣ,
          ‖(f : AdeleRing (𝓞 K) K → ℂ)
            ((((unitEmbeddingNormOne K ξ * h : ideleNormOne K) : IdeleGroup (𝓞 K) K) * g :
              IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
            (ω.lift (unitEmbeddingNormOne K ξ * h) : ℂ)‖ₑ := by
    intro h
    have hmk : (((normOneQuotientHom K h : IdeleClassGroup.normOne K) :
          IdeleClassGroup (𝓞 K) K) * QuotientGroup.mk g) =
        QuotientGroup.mk ((h : IdeleGroup (𝓞 K) K) * g) := by
      rw [coe_normOneQuotientHom, ← QuotientGroup.mk_mul]
    rw [hmk, adelicThetaNorm_mk, adelicThetaNormIdele_def,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_adelicThetaTerm f _)]
    refine tsum_congr fun ξ ↦ ?_
    rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm,
      NormOneChar.norm_coe_lift_apply, ENNReal.ofReal_one, mul_one,
      Subgroup.coe_mul, coe_unitEmbeddingNormOne, mul_assoc]
  constructor
  · exact lintegral_ideleNormOne_eq_lintegral_inducedNormOneClassMeasure K μ
      hF_cont.measurable.eNorm hk_cont.measurable hsum
  · rw [lintegral_inducedNormOneClassMeasure K μ hk_cont.measurable]
    refine setLIntegral_congr_fun (measurableSet_ideleNormOneFundamentalDomain K) fun h _ ↦ ?_
    have hmk : (((normOneQuotientHom K h : IdeleClassGroup.normOne K) :
          IdeleClassGroup (𝓞 K) K) * QuotientGroup.mk g) =
        QuotientGroup.mk ((h : IdeleGroup (𝓞 K) K) * g) := by
      rw [coe_normOneQuotientHom, ← QuotientGroup.mk_mul]
    rw [hmk, adelicThetaNorm_mk]

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- **Absolute convergence of the unfolded integral**: for every `f ∈ 𝓢(𝔸_K)`, `ω ∈ (C_K¹)̂`,
`g ∈ 𝕀_K`, and left-invariant measure `μ` on `GL₁(𝔸_K)¹` finite on compacts, the integrand
`h ↦ f(h g) ω̃(h)` is integrable on `GL₁(𝔸_K)¹`. -/
theorem integrable_adelicHomogThetaIntegrand (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (ω : NormOneChar K) (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Integrable (fun h : ideleNormOne K ↦
      (f : AdeleRing (𝓞 K) K → ℂ)
        (((h : IdeleGroup (𝓞 K) K) * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
        (ω.lift h : ℂ)) μ := by
  let _ : MeasurableSpace (IdeleClassGroup.normOne K) := borel (IdeleClassGroup.normOne K)
  have _ : BorelSpace (IdeleClassGroup.normOne K) := ⟨rfl⟩
  have hcont : Continuous (fun h : ideleNormOne K ↦
      (f : AdeleRing (𝓞 K) K → ℂ)
        (((h : IdeleGroup (𝓞 K) K) * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
        (ω.lift h : ℂ)) :=
    ((continuous_of_mem_adelicSchwartz f.2).comp
      (Units.continuous_val.comp (continuous_subtype_val.mul continuous_const))).mul
      (continuous_subtype_val.comp ω.lift.continuous)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, (lintegral_adelicHomogThetaIntegrand_eq μ ω f g).1,
    (lintegral_adelicHomogThetaIntegrand_eq μ ω f g).2]
  -- `h ↦ adelicThetaNormIdele f (h * g)` is continuous, hence bounded on compact `closure E_K¹`.
  have hθ_cont : Continuous (fun h : ideleNormOne K ↦
      adelicThetaNormIdele f ((h : IdeleGroup (𝓞 K) K) * g)) :=
    (continuous_adelicThetaNormIdele f).comp (continuous_subtype_val.mul continuous_const)
  obtain ⟨C₀, hC₀⟩ :=
    ((isCompact_closure_ideleNormOneFundamentalDomain K).image hθ_cont).bddAbove
  let C : ℝ := max C₀ 0
  calc ∫⁻ h in ideleNormOneFundamentalDomain K,
        ENNReal.ofReal (adelicThetaNormIdele f ((h : IdeleGroup (𝓞 K) K) * g)) ∂μ
      ≤ ∫⁻ _ in ideleNormOneFundamentalDomain K, ENNReal.ofReal C ∂μ := by
        refine setLIntegral_mono' (measurableSet_ideleNormOneFundamentalDomain K) fun h hh ↦ ?_
        exact ENNReal.ofReal_le_ofReal
          ((hC₀ ⟨h, subset_closure hh, rfl⟩).trans (le_max_left C₀ 0))
    _ = ENNReal.ofReal C * μ (ideleNormOneFundamentalDomain K) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top <|
        lt_of_le_of_lt (measure_mono subset_closure)
          (isCompact_closure_ideleNormOneFundamentalDomain K).measure_lt_top

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- **Continuity of the unfolded integral**: for every `f ∈ 𝓢(𝔸_K)`, `ω ∈ (C_K¹)̂`, and
left-invariant measure `μ` on `GL₁(𝔸_K)¹` finite on compacts, the unfolded integral
`g ↦ ∫_{GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)` is continuous on `𝕀_K` (proved via Dominated Convergence
using the uniform fractional-ideal majorant on `closure E_K¹ · S`). -/
theorem continuous_adelicHomogThetaUnfolded (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (ω : NormOneChar K) (f : adelicSchwartz K) :
    Continuous (adelicHomogThetaUnfolded μ ω f) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨S, hS_comp, hS_nhds⟩ := exists_compact_mem_nhds g₀
  -- Build the compact subset `T = (closure E_K¹) · S ⊆ 𝕀_K`.
  let Ebar : Set (IdeleGroup (𝓞 K) K) :=
    Subtype.val '' closure (ideleNormOneFundamentalDomain K)
  have hEbar_comp : IsCompact Ebar :=
    (isCompact_closure_ideleNormOneFundamentalDomain K).image continuous_subtype_val
  let T : Set (IdeleGroup (𝓞 K) K) :=
    (fun p : IdeleGroup (𝓞 K) K × IdeleGroup (𝓞 K) K ↦ p.1 * p.2) '' (Ebar ×ˢ S)
  have hT_comp : IsCompact T := (hEbar_comp.prod hS_comp).image continuous_mul
  obtain ⟨M, hM_sum, hM_nonneg, hM_bound⟩ :=
    exists_uniform_dominator_adelicSchwartz f hT_comp
  refine continuousAt_of_dominated (bound := fundamentalDomainDomination K M) ?_ ?_
    (integrable_fundamentalDomainDomination K μ hM_nonneg hM_sum) ?_
  · refine Filter.Eventually.of_forall fun g ↦ ?_
    exact (((continuous_of_mem_adelicSchwartz f.2).comp
      (Units.continuous_val.comp (continuous_subtype_val.mul continuous_const))).mul
      (continuous_subtype_val.comp ω.lift.continuous)).aestronglyMeasurable
  · filter_upwards [hS_nhds] with g hg
    refine Filter.Eventually.of_forall fun h ↦ ?_
    refine norm_le_fundamentalDomainDomination (E := ℂ) K (F := fun x : ideleNormOne K ↦
      (f : AdeleRing (𝓞 K) K → ℂ)
        (((x : IdeleGroup (𝓞 K) K) * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
        (ω.lift x : ℂ)) (fun ξ e he ↦ ?_) h
    rw [norm_mul, NormOneChar.norm_coe_lift_apply, mul_one,
      Subgroup.coe_mul, coe_unitEmbeddingNormOne, mul_assoc]
    have heg_mem : ((e : IdeleGroup (𝓞 K) K) * g) ∈ T :=
      ⟨((e : IdeleGroup (𝓞 K) K), g), ⟨⟨e, subset_closure he, rfl⟩, hg⟩, rfl⟩
    exact hM_bound ((e : IdeleGroup (𝓞 K) K) * g) heg_mem ξ
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    exact (((continuous_of_mem_adelicSchwartz f.2).comp
      (Units.continuous_val.comp (continuous_const.mul continuous_id))).mul
      continuous_const).continuousAt

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- **`ω̃`-homogeneity of the unfolded integral**: the unfolded integral is `ω̃`-homogeneous under
left translation by `GL₁(𝔸_K)¹`. -/
theorem isLiftCharHomogeneous_adelicHomogThetaUnfolded (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] (ω : NormOneChar K) (f : adelicSchwartz K) :
    IsLiftCharHomogeneous ω (adelicHomogThetaUnfolded μ ω f) := by
  intro h₀ g
  rw [adelicHomogThetaUnfolded, adelicHomogThetaUnfolded, ← integral_const_mul]
  rw [← integral_mul_left_eq_self (μ := μ)
    (fun h : ideleNormOne K ↦
      (f : AdeleRing (𝓞 K) K → ℂ)
        (((h : IdeleGroup (𝓞 K) K) *
          (((h₀⁻¹ : ideleNormOne K) : IdeleGroup (𝓞 K) K) * g) : IdeleGroup (𝓞 K) K) :
          AdeleRing (𝓞 K) K) * (ω.lift h : ℂ)) h₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have hmul : (((h₀ * h : ideleNormOne K) : IdeleGroup (𝓞 K) K) *
      (((h₀⁻¹ : ideleNormOne K) : IdeleGroup (𝓞 K) K) * g)) =
      (h : IdeleGroup (𝓞 K) K) * g := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [mul_comm (h₀ : IdeleGroup (𝓞 K) K) (h : IdeleGroup (𝓞 K) K), mul_assoc,
      ← mul_assoc (h₀ : IdeleGroup (𝓞 K) K), mul_inv_cancel, one_mul]
  rw [hmul, map_mul, Circle.coe_mul]
  ring

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- The unfolded integral is invariant under left multiplication by principal ideles `Kˣ`. -/
theorem adelicHomogThetaUnfolded_unitEmbedding_mul (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] (ω : NormOneChar K) (f : adelicSchwartz K) (ξ : Kˣ)
    (g : IdeleGroup (𝓞 K) K) :
    adelicHomogThetaUnfolded μ ω f (IdeleGroup.unitEmbedding (𝓞 K) K ξ * g) =
      adelicHomogThetaUnfolded μ ω f g := by
  have hhom := (isLiftCharHomogeneous_iff_mul_left ω _).mp
    (isLiftCharHomogeneous_adelicHomogThetaUnfolded μ ω f) (unitEmbeddingNormOne K ξ) g
  rw [coe_unitEmbeddingNormOne, NormOneChar.lift_unitEmbeddingNormOne,
    Circle.coe_one, inv_one, one_mul] at hhom
  exact hhom

/-- **Unfolding identity for the homogeneous adelic theta-function**: for every `f ∈ 𝓢(𝔸_K)`,
`ω ∈ (C_K¹)̂`, `g ∈ 𝕀_K`, and left-invariant measure `μ` on `GL₁(𝔸_K)¹` finite on compacts,
letting `μ₁` be the induced measure on `C_K¹`,
`Φ_{K,ω}(f)(mk g) = ∫_{h ∈ GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)`. -/
theorem adelicHomogTheta_mk_eq_unfolded (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (ω : NormOneChar K) (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicHomogThetaFun (inducedNormOneClassMeasure K μ) ω f (QuotientGroup.mk g) =
      adelicHomogThetaUnfolded μ ω f g := by
  have hF_int := integrable_adelicHomogThetaIntegrand μ ω f g
  have hΦ_cont : Continuous (fun c : IdeleClassGroup.normOne K ↦
      adelicTheta f ((c : IdeleClassGroup (𝓞 K) K) * QuotientGroup.mk g) * (ω c : ℂ)) :=
    ((adelicTheta f).continuous.comp (continuous_subtype_val.mul continuous_const)).mul
      (continuous_subtype_val.comp ω.continuous)
  have hsum : ∀ h : ideleNormOne K,
      HasSum
        (fun ξ : Kˣ ↦
          (f : AdeleRing (𝓞 K) K → ℂ)
            ((((unitEmbeddingNormOne K ξ * h : ideleNormOne K) : IdeleGroup (𝓞 K) K) * g :
              IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) *
            (ω.lift (unitEmbeddingNormOne K ξ * h) : ℂ))
        (adelicTheta f (((normOneQuotientHom K h : IdeleClassGroup.normOne K) :
          IdeleClassGroup (𝓞 K) K) * QuotientGroup.mk g) * (ω (normOneQuotientHom K h) : ℂ)) := by
    intro h
    have hmk : (((normOneQuotientHom K h : IdeleClassGroup.normOne K) :
          IdeleClassGroup (𝓞 K) K) * QuotientGroup.mk g) =
        QuotientGroup.mk ((h : IdeleGroup (𝓞 K) K) * g) := by
      rw [coe_normOneQuotientHom, ← QuotientGroup.mk_mul]
    rw [hmk, adelicTheta_mk, adelicThetaIdele_def]
    have hbase : HasSum
        (fun ξ : Kˣ ↦
          (f : AdeleRing (𝓞 K) K → ℂ)
            ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * ((h : IdeleGroup (𝓞 K) K) * g) :
              IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))
        (∑' ξ : Kˣ,
          (f : AdeleRing (𝓞 K) K → ℂ)
            ((IdeleGroup.unitEmbedding (𝓞 K) K ξ * ((h : IdeleGroup (𝓞 K) K) * g) :
              IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) :=
      (summable_adelicThetaTerm f ((h : IdeleGroup (𝓞 K) K) * g)).hasSum
    have hmul := hbase.mul_right (ω (normOneQuotientHom K h) : ℂ)
    refine hmul.congr_fun fun ξ ↦ ?_
    rw [NormOneChar.lift_unitEmbeddingNormOne_mul, NormOneChar.lift_apply,
      Subgroup.coe_mul, coe_unitEmbeddingNormOne, mul_assoc]
  exact (integral_ideleNormOne_eq_integral_inducedNormOneClassMeasure K μ hF_int
    hΦ_cont.aestronglyMeasurable hsum).symm

/-- **Unfolding identity for matched Haar measures**: for any Haar measure `μ₁` on `C_K¹` and Haar
measure `μ` on `GL₁(𝔸_K)¹` whose fundamental-domain volume `μ (E_K¹)` equals `μ₁ Set.univ`, we
have `Φ_{K,ω}(f)(mk g) = ∫_{GL₁(𝔸_K)¹} f(h g) ω̃(h) dμ(h)`. -/
theorem adelicHomogTheta_mk_eq_unfolded_of_measure_eq
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (μ : Measure (ideleNormOne K)) [μ.IsHaarMeasure]
    (hvol : μ (ideleNormOneFundamentalDomain K) = μ₁ Set.univ)
    (ω : NormOneChar K) (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicHomogTheta μ₁ ω f (QuotientGroup.mk g) = adelicHomogThetaUnfolded μ ω f g := by
  have _ : (inducedNormOneClassMeasure K μ).IsHaarMeasure :=
    isHaarMeasure_inducedNormOneClassMeasure K μ
  have hmeas : inducedNormOneClassMeasure K μ = μ₁ :=
    haarMeasure_normOne_eq_of_univ_eq (by rw [inducedNormOneClassMeasure_univ, hvol])
  rw [adelicHomogTheta_apply, ← hmeas]
  exact adelicHomogTheta_mk_eq_unfolded μ ω f g

end Unfolding

/-! ### Descent and radial trivialization to `C(C_K / C_K¹, ℂ)` -/

section QuotientDescent

variable [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]

/-- For the trivial character `ω = 1`, `Φ_{K,1}(f)` is `C_K¹`-invariant and therefore descends
canonically to a continuous function on the quotient `C_K / C_K¹`. -/
def adelicHomogThetaQuotient (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] (f : adelicSchwartz K) :
    C(IdeleClassGroup (𝓞 K) K ⧸ IdeleClassGroup.normOne K, ℂ) where
  toFun := Quotient.lift (adelicHomogTheta μ₁ 1 f) fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ IdeleClassGroup.normOne K :=
      (QuotientGroup.leftRel_apply).mp hab
    let h₀ : IdeleClassGroup.normOne K := ⟨a⁻¹ * b, hmem⟩
    have hb : (h₀ : IdeleClassGroup (𝓞 K) K) * a = b := by
      change (a⁻¹ * b) * a = b
      rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    have hinv := adelicHomogTheta_mul_left μ₁ 1 f h₀ a
    rw [hb] at hinv
    simpa using hinv.symm
  continuous_toFun := by
    rw [(QuotientGroup.isQuotientMap_mk (N := IdeleClassGroup.normOne K)).continuous_iff]
    exact (adelicHomogTheta μ₁ 1 f).continuous

@[simp]
theorem adelicHomogThetaQuotient_mk (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] (f : adelicSchwartz K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelicHomogThetaQuotient μ₁ f (QuotientGroup.mk c) = adelicHomogTheta μ₁ 1 f c := by
  rw [adelicHomogThetaQuotient]
  rfl

variable (K) in
/-- The `ℂ`-linear operator `Φ_{K,1} : 𝓢(𝔸_K) →ₗ[ℂ] C(C_K / C_K¹, ℂ)` for the trivial
character. -/
def adelicHomogThetaQuotientOp (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] :
    adelicSchwartz K →ₗ[ℂ] C(IdeleClassGroup (𝓞 K) K ⧸ IdeleClassGroup.normOne K, ℂ) where
  toFun := adelicHomogThetaQuotient μ₁
  map_add' f₁ f₂ := by
    ext q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    rw [ContinuousMap.add_apply, adelicHomogThetaQuotient_mk, adelicHomogThetaQuotient_mk,
      adelicHomogThetaQuotient_mk]
    exact adelicHomogThetaFun_add μ₁ 1 f₁ f₂ c
  map_smul' a f := by
    ext q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    rw [RingHom.id_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      adelicHomogThetaQuotient_mk, adelicHomogThetaQuotient_mk]
    exact adelicHomogThetaFun_smul μ₁ 1 a f c

@[simp]
theorem adelicHomogThetaQuotientOp_apply (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] (f : adelicSchwartz K) :
    adelicHomogThetaQuotientOp K μ₁ f = adelicHomogThetaQuotient μ₁ f := by
  rw [adelicHomogThetaQuotientOp]
  rfl

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- The continuous radial section `C_K / C_K¹ → C_K` determined by an infinite place `w`, obtained
by composing `quotientNormOneEquiv K : C_K / C_K¹ ≃ₜ* ℝ>0` with
`ideleClassNormSection K w : ℝ>0 →ₜ* C_K`. -/
def quotientNormOneSection (w : InfinitePlace K) :
    C(IdeleClassGroup (𝓞 K) K ⧸ IdeleClassGroup.normOne K, IdeleClassGroup (𝓞 K) K) :=
  ⟨fun q ↦ ideleClassNormSection K w (quotientNormOneEquiv K q),
    (ideleClassNormSection K w).continuous.comp (quotientNormOneEquiv K).continuous⟩

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
@[simp]
theorem quotientNormOneSection_mk (w : InfinitePlace K) (c : IdeleClassGroup (𝓞 K) K) :
    quotientNormOneSection w (QuotientGroup.mk c) =
      ideleClassNormSection K w (ideleClassNorm c) := by
  change ideleClassNormSection K w (quotientNormOneEquiv K (QuotientGroup.mk c)) = _
  rw [quotientNormOneEquiv_mk]

variable (K) in
/-- **Radial trivialization of `Φ_{K,ω}` onto `C(C_K / C_K¹, ℂ)`**: for any character `ω ∈ (C_K¹)̂`
and any infinite place `w`, pulling `Φ_{K,ω}(f)` back along `quotientNormOneSection w` yields a
`ℂ`-linear operator `𝓢(𝔸_K) →ₗ[ℂ] C(C_K / C_K¹, ℂ)`. -/
def adelicHomogThetaRadialOp (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (ω : NormOneChar K) (w : InfinitePlace K) :
    adelicSchwartz K →ₗ[ℂ] C(IdeleClassGroup (𝓞 K) K ⧸ IdeleClassGroup.normOne K, ℂ) where
  toFun f := (adelicHomogTheta μ₁ ω f).comp (quotientNormOneSection w)
  map_add' f₁ f₂ := by
    ext q
    exact adelicHomogThetaFun_add μ₁ ω f₁ f₂ (quotientNormOneSection w q)
  map_smul' a f := by
    ext q
    exact adelicHomogThetaFun_smul μ₁ ω a f (quotientNormOneSection w q)

@[simp]
theorem adelicHomogThetaRadialOp_apply (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] (ω : NormOneChar K) (w : InfinitePlace K)
    (f : adelicSchwartz K) (q : IdeleClassGroup (𝓞 K) K ⧸ IdeleClassGroup.normOne K) :
    adelicHomogThetaRadialOp K μ₁ ω w f q =
      adelicHomogTheta μ₁ ω f (quotientNormOneSection w q) := by
  rw [adelicHomogThetaRadialOp]
  rfl

/-- **Exact reconstruction of `Φ_{K,ω}(f)` from its radial restriction on `C_K / C_K¹`**: under
the splitting `normOneProdEquiv w : C_K ≃ₜ* C_K¹ × ℝ>0`, every value of `Φ_{K,ω}(f)` is uniquely
determined by `adelicHomogThetaRadialOp K μ₁ ω w f` and the character `ω`. -/
theorem adelicHomogTheta_eq_mul_radialOp (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] (ω : NormOneChar K) (w : InfinitePlace K)
    (f : adelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicHomogTheta μ₁ ω f c =
      (ω (normOneProdEquiv w c).1 : ℂ)⁻¹ *
        adelicHomogThetaRadialOp K μ₁ ω w f (QuotientGroup.mk c) := by
  have hsplit : c = ((normOneProdEquiv w c).1 : IdeleClassGroup (𝓞 K) K) *
      ideleClassNormSection K w (ideleClassNorm c) := by
    rw [coe_normOneProdEquiv_fst, inv_mul_cancel_right]
  rw [adelicHomogThetaRadialOp_apply, quotientNormOneSection_mk]
  conv_lhs => rw [hsplit]
  exact adelicHomogTheta_mul_left μ₁ ω f (normOneProdEquiv w c).1 _

/-- For `ω = 1`, the radial trivialization at any infinite place `w` agrees with the canonical
quotient operator `adelicHomogThetaQuotientOp`. -/
theorem adelicHomogThetaRadialOp_one_eq_quotientOp (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] (w : InfinitePlace K) (f : adelicSchwartz K) :
    adelicHomogThetaRadialOp K μ₁ 1 w f = adelicHomogThetaQuotientOp K μ₁ f := by
  ext q
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  have hrec := adelicHomogTheta_eq_mul_radialOp μ₁ 1 w f c
  simpa [adelicHomogThetaQuotientOp_apply, adelicHomogThetaQuotient_mk] using hrec.symm

end QuotientDescent

/-! ### Non-vacuity and non-vanishing on genuine number fields -/

section NonVacuity

variable [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]

/-- For any number field `K`, any Haar measure `μ₁` on `C_K¹`, and any `c ∈ C_K`, the trivial
homogeneous theta-function of the standard adelic Gaussian `f₀` has strictly positive real part. -/
theorem adelicHomogTheta_one_standardAdelicGaussian_re_pos
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (c : IdeleClassGroup (𝓞 K) K) :
    0 < (adelicHomogTheta μ₁ 1 (standardAdelicGaussian K) c).re := by
  have hcont_re : Continuous (fun h : IdeleClassGroup.normOne K ↦
      (adelicTheta (standardAdelicGaussian K) ((h : IdeleClassGroup (𝓞 K) K) * c)).re) :=
    Complex.continuous_re.comp <|
      (adelicTheta (standardAdelicGaussian K)).continuous.comp
        (continuous_subtype_val.mul continuous_const)
  have hpos_pt : ∀ h : IdeleClassGroup.normOne K,
      0 < (adelicTheta (standardAdelicGaussian K) ((h : IdeleClassGroup (𝓞 K) K) * c)).re :=
    fun h ↦ adelicTheta_standardAdelicGaussian_re_pos _
  -- By compactness of `C_K¹`, the continuous strictly positive function attains a positive minimum.
  obtain ⟨h₀, _, hh₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_re.continuousOn
  set m : ℝ :=
    (adelicTheta (standardAdelicGaussian K) ((h₀ : IdeleClassGroup (𝓞 K) K) * c)).re
  have hm_pos : 0 < m := hpos_pt h₀
  have hone : ∀ h : IdeleClassGroup.normOne K, ((1 : NormOneChar K) h : ℂ) = 1 := fun _ ↦
    Circle.coe_one
  have hre_eq : (adelicHomogTheta μ₁ 1 (standardAdelicGaussian K) c).re =
      ∫ h : IdeleClassGroup.normOne K,
        (adelicTheta (standardAdelicGaussian K) ((h : IdeleClassGroup (𝓞 K) K) * c)).re ∂μ₁ := by
    rw [adelicHomogTheta_apply]
    simp_rw [hone, mul_one]
    have hint : Integrable (fun h : IdeleClassGroup.normOne K ↦
        adelicTheta (standardAdelicGaussian K) ((h : IdeleClassGroup (𝓞 K) K) * c)) μ₁ := by
      have h0 := integrable_adelicTheta_mul_char μ₁ 1 (standardAdelicGaussian K) c
      simpa only [hone, mul_one] using h0
    exact (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre_eq]
  have hle : ∫ _ : IdeleClassGroup.normOne K, m ∂μ₁ ≤
      ∫ h : IdeleClassGroup.normOne K,
        (adelicTheta (standardAdelicGaussian K) ((h : IdeleClassGroup (𝓞 K) K) * c)).re ∂μ₁ :=
    integral_mono (integrable_const m)
      (hcont_re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun h ↦ hh₀ (Set.mem_univ h))
  rw [integral_const, smul_eq_mul] at hle
  have hvol_pos : 0 < μ₁.real Set.univ := by
    rw [Measure.real]
    exact ENNReal.toReal_pos
      (IsOpen.measure_ne_zero μ₁ isOpen_univ Set.univ_nonempty)
      (measure_ne_top μ₁ Set.univ)
  exact lt_of_lt_of_le (mul_pos hvol_pos hm_pos) hle

/-- The homogeneous theta-function operator `Φ_{K,1}` is nonzero for every number field `K` and
Haar measure `μ₁` on `C_K¹`. -/
theorem adelicHomogThetaOp_one_ne_zero (μ₁ : Measure (IdeleClassGroup.normOne K))
    [μ₁.IsHaarMeasure] :
    adelicHomogThetaOp K μ₁ 1 ≠ 0 := by
  intro h0
  have hval := congrArg (fun T ↦ (T (standardAdelicGaussian K) 1).re) h0
  simp only [LinearMap.zero_apply, ContinuousMap.zero_apply, Complex.zero_re] at hval
  exact (adelicHomogTheta_one_standardAdelicGaussian_re_pos μ₁ 1).ne' hval

/-- The descended quotient operator `Φ_{K,1} : 𝓢(𝔸_K) →ₗ[ℂ] C(C_K / C_K¹, ℂ)` is nonzero. -/
theorem adelicHomogThetaQuotientOp_ne_zero (μ₁ : Measure (IdeleClassGroup.normOne K))
    [μ₁.IsHaarMeasure] :
    adelicHomogThetaQuotientOp K μ₁ ≠ 0 := by
  intro h0
  have hval := congrArg (fun T ↦ (T (standardAdelicGaussian K) (QuotientGroup.mk 1)).re) h0
  simp only [LinearMap.zero_apply, ContinuousMap.zero_apply, Complex.zero_re,
    adelicHomogThetaQuotientOp_apply, adelicHomogThetaQuotient_mk] at hval
  exact (adelicHomogTheta_one_standardAdelicGaussian_re_pos μ₁ 1).ne' hval

/-- Concrete non-vacuity witness on `K = ℚ`: with the canonical normalized Haar measure on
`GL₁(𝔸_ℚ)¹` and its induced probability Haar measure on `C_ℚ¹`, the unfolding identity holds and
evaluates to a strictly positive real value on the standard adelic Gaussian at `g = 1`. -/
theorem rational_unfolding_nonvacuity_witness :
    let _ : MeasurableSpace (ideleNormOne ℚ) := borel (ideleNormOne ℚ)
    let _ : BorelSpace (ideleNormOne ℚ) := ⟨rfl⟩
    let _ : MeasurableSpace (IdeleClassGroup.normOne ℚ) := borel (IdeleClassGroup.normOne ℚ)
    let _ : BorelSpace (IdeleClassGroup.normOne ℚ) := ⟨rfl⟩
    let μ := canonicalNormOneHaar ℚ
    let μ₁ := inducedNormOneClassMeasure ℚ μ
    let _ : IsFiniteMeasure μ₁ := isFiniteMeasure_inducedNormOneClassMeasure ℚ μ
    μ₁ Set.univ = 1 ∧
      adelicHomogTheta μ₁ 1 (standardAdelicGaussian ℚ) (QuotientGroup.mk 1) =
        adelicHomogThetaUnfolded μ 1 (standardAdelicGaussian ℚ) 1 ∧
      0 < (adelicHomogThetaUnfolded μ 1 (standardAdelicGaussian ℚ) 1).re := by
  let _ : MeasurableSpace (ideleNormOne ℚ) := borel (ideleNormOne ℚ)
  have _ : BorelSpace (ideleNormOne ℚ) := ⟨rfl⟩
  let _ : MeasurableSpace (IdeleClassGroup.normOne ℚ) := borel (IdeleClassGroup.normOne ℚ)
  have _ : BorelSpace (IdeleClassGroup.normOne ℚ) := ⟨rfl⟩
  let μ := canonicalNormOneHaar ℚ
  let μ₁ := inducedNormOneClassMeasure ℚ μ
  have _ : μ₁.IsHaarMeasure := isHaarMeasure_inducedNormOneClassMeasure ℚ μ
  have _ : IsFiniteMeasure μ₁ := isFiniteMeasure_inducedNormOneClassMeasure ℚ μ
  have hunfold : adelicHomogTheta μ₁ 1 (standardAdelicGaussian ℚ) (QuotientGroup.mk 1) =
      adelicHomogThetaUnfolded μ 1 (standardAdelicGaussian ℚ) 1 :=
    adelicHomogTheta_mk_eq_unfolded μ 1 (standardAdelicGaussian ℚ) 1
  refine ⟨inducedNormOneClassMeasure_canonicalNormOneHaar_univ ℚ, hunfold, ?_⟩
  rw [← hunfold]
  exact adelicHomogTheta_one_standardAdelicGaussian_re_pos μ₁ (QuotientGroup.mk 1)

end NonVacuity

end NumberField.AdelicTheta
