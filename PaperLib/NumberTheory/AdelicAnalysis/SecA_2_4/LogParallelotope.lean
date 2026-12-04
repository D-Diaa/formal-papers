/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.NumberTheory.NumberField.SUnits.Lattice
public import TauCeti.NumberTheory.NumberField.Units.Torsion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.SInteger.Power
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_4.Additive

/-!
# The `S`-logarithmic map, fundamental parallelotope, and torsion argument sector

Let `K` be a number field and `S` a finite set of finite places of `K` (together with all
Archimedean places). This file develops the three ingredients used to construct the fundamental
domain `E_{S,0}` for the multiplicative `𝒪_{K,S}ˣ`-action on `GL_1(A_{K,S})¹`:

1. **The `S`-idele group `GL_1(A_{K,S})`, its norm, and its logarithmic map `L_S`**:
   `SIdeleGroup K S := (SAdeleRing K S)ˣ`, the continuous `S`-idelic norm
   `sIdeleNorm : SIdeleGroup K S →* ℝ≥0ˣ`, the norm-one subgroup `sIdeleNormOne K S`, and the
   continuous logarithmic homomorphism
   `sIdeleLog : SIdeleGroup K S → (InfinitePlace K ⊕ S) → ℝ`,
   `g ↦ (log |g_v|_v)_{v ∈ S_∞ ∪ S}`.
   We prove that `sIdeleLog` is proper (preimages of compact sets are compact).

2. **The sum-zero hyperplane `H_S` and the fundamental parallelotope `P_S`**:
   The hyperplane `sLogHyperplane K S := {x : (InfinitePlace K ⊕ S) → ℝ | ∑ v, x v = 0}` is
   linearly homeomorphic to `TauCeti.NumberField.SUnit.logSpace S` via omitting Mathlib's
   distinguished infinite place `w₀`. Given any fundamental system `ε` of `S`-units, the
   logarithms `L_S(ε_i)` form an `ℝ`-basis of `H_S` spanning the full `S`-unit lattice. Its
   half-open fundamental parallelotope
   `sLogParallelotope hε := ZSpan.fundamentalDomain (sLogBasisOfIsFundSystem hε)`
   tiles `H_S` uniquely by translates of `L_S(𝒪_{K,S}ˣ)`, has compact closure, and has nonempty
   interior in `H_S` (including in the rank-zero case `H_S = {0}`).

3. **Torsion of `𝒪_{K,S}ˣ` and the positive argument `[0, 2π)` at an Archimedean place `v₀`**:
   The torsion subgroup of `𝒪_{K,S}ˣ` coincides with the roots of unity `μ_K` of `K` and has
   cardinality `w_K = NumberField.Units.torsionOrder K`. Defining `posArg z ∈ [0, 2π)` by
   shifting negative values of `Complex.arg z ∈ (-π, π]` by `+ 2π`, we prove that for every
   Archimedean place `v₀` (real or complex) and every `u ∈ v₀.Completionˣ`, there exists a
   unique torsion `S`-unit `ζ ∈ CommGroup.torsion (S.unit K)` such that
   `posArg (extensionEmbedding v₀ (algebraMap K v₀.Completion ζ * u)) ∈ [0, 2π / w_K)`.
   We also record an open nonempty sector in `v₀.Completionˣ` whose elements satisfy this
   condition, supplying the interior point of `E_{S,0}`.
-/

public section
noncomputable section

open Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
  TauCeti.NumberField.SUnit
open scoped NNReal Real

namespace NumberField.AdelicAnalysis

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-! ### The `S`-idele group, its norm, and its logarithmic map -/

/-- The `S`-idele group `GL_1(A_{K,S}) = (A_{K,S})ˣ` of a number field `K`. -/
abbrev SIdeleGroup :=
  (SAdeleRing K S)ˣ

/-- The infinite coordinate of an `S`-idele at an Archimedean place `w`. -/
def sIdeleInfiniteCoord (w : InfinitePlace K) : SIdeleGroup K S →* w.Completionˣ :=
  Units.map <| (Pi.evalMonoidHom (fun w' : InfinitePlace K ↦ w'.Completion) w).comp
    (MonoidHom.fst (InfiniteAdeleRing K) ((v : S) → v.1.adicCompletion K))

/-- The finite coordinate of an `S`-idele at a finite place `v ∈ S`. -/
def sIdeleFiniteCoord (v : S) : SIdeleGroup K S →* (v.1.adicCompletion K)ˣ :=
  Units.map <| (Pi.evalMonoidHom (fun v' : S ↦ v'.1.adicCompletion K) v).comp
    (MonoidHom.snd (InfiniteAdeleRing K) ((v' : S) → v'.1.adicCompletion K))

@[simp]
theorem coe_sIdeleInfiniteCoord (w : InfinitePlace K) (g : SIdeleGroup K S) :
    (sIdeleInfiniteCoord K S w g : w.Completion) = (g : SAdeleRing K S).1 w := by
  simp [sIdeleInfiniteCoord]

@[simp]
theorem coe_sIdeleFiniteCoord (v : S) (g : SIdeleGroup K S) :
    (sIdeleFiniteCoord K S v g : v.1.adicCompletion K) = (g : SAdeleRing K S).2 v := by
  simp [sIdeleFiniteCoord]

/-- Coordinatewise extensionality for `S`-ideles. -/
@[ext]
theorem sIdeleGroup_ext {g₁ g₂ : SIdeleGroup K S}
    (hinf : ∀ w : InfinitePlace K, sIdeleInfiniteCoord K S w g₁ = sIdeleInfiniteCoord K S w g₂)
    (hfin : ∀ v : S, sIdeleFiniteCoord K S v g₁ = sIdeleFiniteCoord K S v g₂) : g₁ = g₂ := by
  refine Units.ext (Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_))
  · simpa [coe_sIdeleInfiniteCoord] using congrArg Units.val (hinf w)
  · simpa [coe_sIdeleFiniteCoord] using congrArg Units.val (hfin v)

/-- Coordinatewise topological group isomorphism identifying `GL_1(A_{K,S})` with
`(∏_{w | ∞} K_wˣ) × (∏_{v ∈ S} K_vˣ)`. -/
def sIdeleGroupCoordEquiv :
    SIdeleGroup K S ≃ₜ*
      (∀ w : InfinitePlace K, w.Completionˣ) × (∀ v : S, (v.1.adicCompletion K)ˣ) where
  toMulEquiv := MulEquiv.prodUnits.trans (MulEquiv.prodCongr MulEquiv.piUnits MulEquiv.piUnits)
  continuous_toFun :=
    (ContinuousMulEquiv.piUnits.continuous.prodMap
      ContinuousMulEquiv.piUnits.continuous).comp Homeomorph.prodUnits.continuous
  continuous_invFun :=
    Homeomorph.prodUnits.symm.continuous.comp
      (ContinuousMulEquiv.piUnits.symm.continuous.prodMap
        ContinuousMulEquiv.piUnits.symm.continuous)

@[simp]
theorem sIdeleGroupCoordEquiv_apply_fst (g : SIdeleGroup K S) (w : InfinitePlace K) :
    (sIdeleGroupCoordEquiv K S g).1 w = sIdeleInfiniteCoord K S w g := by
  ext
  rfl

@[simp]
theorem sIdeleGroupCoordEquiv_apply_snd (g : SIdeleGroup K S) (v : S) :
    (sIdeleGroupCoordEquiv K S g).2 v = sIdeleFiniteCoord K S v g := by
  ext
  rfl

@[continuity, fun_prop]
theorem continuous_sIdeleInfiniteCoord (w : InfinitePlace K) :
    Continuous (sIdeleInfiniteCoord K S w) := by
  have h : (sIdeleInfiniteCoord K S w : SIdeleGroup K S → w.Completionˣ) =
      (fun p ↦ p.1 w) ∘ sIdeleGroupCoordEquiv K S :=
    funext fun g ↦ (sIdeleGroupCoordEquiv_apply_fst K S g w).symm
  rw [h]
  exact ((continuous_apply w).comp continuous_fst).comp (sIdeleGroupCoordEquiv K S).continuous

@[continuity, fun_prop]
theorem continuous_sIdeleFiniteCoord (v : S) :
    Continuous (sIdeleFiniteCoord K S v) := by
  have h : (sIdeleFiniteCoord K S v : SIdeleGroup K S → (v.1.adicCompletion K)ˣ) =
      (fun p ↦ p.2 v) ∘ sIdeleGroupCoordEquiv K S :=
    funext fun g ↦ (sIdeleGroupCoordEquiv_apply_snd K S g v).symm
  rw [h]
  exact ((continuous_apply v).comp continuous_snd).comp (sIdeleGroupCoordEquiv K S).continuous

/-- The `S`-idelic norm `|g|_S = (∏_{w | ∞} |g_w|_w) · (∏_{v ∈ S} ‖g_v‖_v)` on `GL_1(A_{K,S})`. -/
def sIdeleNormAux (g : SIdeleGroup K S) : ℝ :=
  (∏ w : InfinitePlace K, completionNormalizedAbsValue w (sIdeleInfiniteCoord K S w g)) *
    ∏ v : S, ‖(sIdeleFiniteCoord K S v g : v.1.adicCompletion K)‖

theorem sIdeleNormAux_def (g : SIdeleGroup K S) :
    sIdeleNormAux K S g =
      (∏ w : InfinitePlace K, completionNormalizedAbsValue w (sIdeleInfiniteCoord K S w g)) *
        ∏ v : S, ‖(sIdeleFiniteCoord K S v g : v.1.adicCompletion K)‖ := by
  rfl

theorem sIdeleNormAux_pos (g : SIdeleGroup K S) : 0 < sIdeleNormAux K S g := by
  refine mul_pos (Finset.prod_pos fun w _ ↦ ?_) (Finset.prod_pos fun v _ ↦ ?_)
  · rw [completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr (sIdeleInfiniteCoord K S w g).ne_zero) _
  · exact norm_pos_iff.mpr (sIdeleFiniteCoord K S v g).ne_zero

theorem sIdeleNormAux_one : sIdeleNormAux K S 1 = 1 := by
  simp [sIdeleNormAux]

theorem sIdeleNormAux_mul (g₁ g₂ : SIdeleGroup K S) :
    sIdeleNormAux K S (g₁ * g₂) = sIdeleNormAux K S g₁ * sIdeleNormAux K S g₂ := by
  simp only [sIdeleNormAux, map_mul, Units.val_mul, norm_mul, Finset.prod_mul_distrib]
  ring

/-- The bundled `S`-idelic norm homomorphism `GL_1(A_{K,S}) →* ℝ≥0ˣ`. -/
def sIdeleNorm : SIdeleGroup K S →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun g := (sIdeleNormAux K S g).toNNReal
      map_one' := by simp [sIdeleNormAux_one]
      map_mul' g₁ g₂ := by
        rw [sIdeleNormAux_mul, Real.toNNReal_mul (sIdeleNormAux_pos K S g₁).le] }

theorem coe_sIdeleNorm (g : SIdeleGroup K S) :
    ((sIdeleNorm K S g : ℝ≥0) : ℝ) = sIdeleNormAux K S g :=
  Real.coe_toNNReal _ (sIdeleNormAux_pos K S g).le

@[continuity, fun_prop]
theorem continuous_sIdeleNormAux : Continuous (sIdeleNormAux K S) := by
  refine Continuous.mul (continuous_finsetProd _ fun w _ ↦ ?_)
    (continuous_finsetProd _ fun v _ ↦ ?_)
  · exact (continuous_completionNormalizedAbsValue w).comp
      (Units.continuous_val.comp (continuous_sIdeleInfiniteCoord K S w))
  · exact continuous_norm.comp
      (Units.continuous_val.comp (continuous_sIdeleFiniteCoord K S v))

@[continuity, fun_prop]
theorem continuous_sIdeleNorm : Continuous (sIdeleNorm K S) := by
  have h : Continuous fun g : SIdeleGroup K S ↦ (sIdeleNorm K S g : ℝ≥0) :=
    continuous_real_toNNReal.comp (continuous_sIdeleNormAux K S)
  exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun g ↦ by simp⟩

/-- The norm-one `S`-idele subgroup `GL_1(A_{K,S})¹ := ker(sIdeleNorm K S)`. -/
def sIdeleNormOne : Subgroup (SIdeleGroup K S) :=
  (sIdeleNorm K S).ker

@[simp]
theorem mem_sIdeleNormOne_iff {g : SIdeleGroup K S} :
    g ∈ sIdeleNormOne K S ↔ sIdeleNorm K S g = 1 :=
  Iff.rfl

theorem mem_sIdeleNormOne_iff_aux {g : SIdeleGroup K S} :
    g ∈ sIdeleNormOne K S ↔ sIdeleNormAux K S g = 1 := by
  rw [mem_sIdeleNormOne_iff, ← Units.val_inj, ← NNReal.coe_inj, coe_sIdeleNorm, Units.val_one,
    NNReal.coe_one]

theorem isClosed_sIdeleNormOne :
    IsClosed (sIdeleNormOne K S : Set (SIdeleGroup K S)) :=
  isClosed_singleton.preimage (continuous_sIdeleNorm K S)

/-- The diagonal embedding of the `S`-units `𝒪_{K,S}ˣ` into `GL_1(A_{K,S})`. -/
def sUnitEmbedding :
    (S : Set (HeightOneSpectrum (𝓞 K))).unit K →* SIdeleGroup K S :=
  (Units.map (sAdeleDiag K S).toMonoidHom).comp
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).subtype

theorem coe_sUnitEmbedding_infinite (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (w : InfinitePlace K) :
    (sIdeleInfiniteCoord K S w (sUnitEmbedding K S ξ) : w.Completion) =
      algebraMap K w.Completion ((ξ : Kˣ) : K) := by
  rw [coe_sIdeleInfiniteCoord]
  change (sAdeleDiag K S ((ξ : Kˣ) : K)).1 w = _
  rw [sAdeleDiag_fst]
  rfl

theorem coe_sUnitEmbedding_finite (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (v : S) :
    (sIdeleFiniteCoord K S v (sUnitEmbedding K S ξ) : v.1.adicCompletion K) =
      algebraMap K (v.1.adicCompletion K) ((ξ : Kˣ) : K) := by
  rw [coe_sIdeleFiniteCoord]
  change (sAdeleDiag K S ((ξ : Kˣ) : K)).2 v = _
  rw [sAdeleDiag_snd]

theorem sUnitEmbedding_injective : Function.Injective (sUnitEmbedding K S) := by
  intro ξ₁ ξ₂ h
  apply Subtype.ext
  apply Units.ext
  apply sAdeleDiag_injective K S
  simpa [sUnitEmbedding] using congrArg Units.val h

/-! ### The `S`-logarithmic map `L_S : GL_1(A_{K,S}) → ℝ^{S_∞ ∪ S}` (eq. A.2.4.6–A.2.4.7) -/

/-- The `S`-logarithmic map `L_S : GL_1(A_{K,S}) → ℝ^{S_∞ ∪ S}`,
`L_S(g) = (log |g_v|_v)_{v ∈ S_∞ ∪ S}`, bundled as an additive homomorphism from
`Additive (SIdeleGroup K S)`. -/
def sIdeleLog : Additive (SIdeleGroup K S) →+ ((InfinitePlace K ⊕ S) → ℝ) where
  toFun g := Sum.elim
    (fun w ↦ Real.log (completionNormalizedAbsValue w (sIdeleInfiniteCoord K S w g.toMul)))
    (fun v ↦ Real.log ‖(sIdeleFiniteCoord K S v g.toMul : v.1.adicCompletion K)‖)
  map_zero' := by
    ext p
    cases p <;> simp
  map_add' g₁ g₂ := by
    ext p
    cases p with
    | inl w =>
      simp only [Sum.elim_inl, toMul_add, map_mul, Units.val_mul, Pi.add_apply]
      exact Real.log_mul
        ((map_ne_zero _).mpr (sIdeleInfiniteCoord K S w g₁.toMul).ne_zero)
        ((map_ne_zero _).mpr (sIdeleInfiniteCoord K S w g₂.toMul).ne_zero)
    | inr v =>
      simp only [Sum.elim_inr, toMul_add, map_mul, Units.val_mul, norm_mul, Pi.add_apply]
      exact Real.log_mul
        (norm_ne_zero_iff.mpr (sIdeleFiniteCoord K S v g₁.toMul).ne_zero)
        (norm_ne_zero_iff.mpr (sIdeleFiniteCoord K S v g₂.toMul).ne_zero)

@[simp]
theorem sIdeleLog_apply_inl (g : SIdeleGroup K S) (w : InfinitePlace K) :
    sIdeleLog K S (Additive.ofMul g) (Sum.inl w) =
      Real.log (completionNormalizedAbsValue w (sIdeleInfiniteCoord K S w g)) := by
  simp [sIdeleLog]

@[simp]
theorem sIdeleLog_apply_inr (g : SIdeleGroup K S) (v : S) :
    sIdeleLog K S (Additive.ofMul g) (Sum.inr v) =
      Real.log ‖(sIdeleFiniteCoord K S v g : v.1.adicCompletion K)‖ := by
  simp [sIdeleLog]

@[continuity, fun_prop]
theorem continuous_sIdeleLog : Continuous (sIdeleLog K S) := by
  refine continuous_pi fun p ↦ ?_
  cases p with
  | inl w =>
    refine Continuous.log ?_ fun g ↦ (map_ne_zero _).mpr (sIdeleInfiniteCoord K S w g.toMul).ne_zero
    exact (continuous_completionNormalizedAbsValue w).comp
      (Units.continuous_val.comp ((continuous_sIdeleInfiniteCoord K S w).comp continuous_toMul))
  | inr v =>
    refine Continuous.log ?_ fun g ↦ norm_ne_zero_iff.mpr (sIdeleFiniteCoord K S v g.toMul).ne_zero
    exact continuous_norm.comp
      (Units.continuous_val.comp ((continuous_sIdeleFiniteCoord K S v).comp continuous_toMul))

/-- The sum of the coordinates of `L_S(g)` is `log |g|_S`. -/
theorem sum_sIdeleLog (g : SIdeleGroup K S) :
    ∑ p : InfinitePlace K ⊕ S, sIdeleLog K S (Additive.ofMul g) p =
      Real.log (sIdeleNormAux K S g) := by
  rw [Fintype.sum_sum_type]
  simp only [sIdeleLog_apply_inl, sIdeleLog_apply_inr, sIdeleNormAux]
  rw [Real.log_mul
    (Finset.prod_ne_zero_iff.mpr fun w _ ↦
      (map_ne_zero _).mpr (sIdeleInfiniteCoord K S w g).ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦
      norm_ne_zero_iff.mpr (sIdeleFiniteCoord K S v g).ne_zero),
    Real.log_prod fun w _ ↦ (map_ne_zero _).mpr (sIdeleInfiniteCoord K S w g).ne_zero,
    Real.log_prod fun v _ ↦ norm_ne_zero_iff.mpr (sIdeleFiniteCoord K S v g).ne_zero]

/-- An `S`-idele has norm one if and only if the coordinates of `L_S(g)` sum to zero. -/
theorem mem_sIdeleNormOne_iff_sum_sIdeleLog_eq_zero {g : SIdeleGroup K S} :
    g ∈ sIdeleNormOne K S ↔
      ∑ p : InfinitePlace K ⊕ S, sIdeleLog K S (Additive.ofMul g) p = 0 := by
  rw [mem_sIdeleNormOne_iff_aux, sum_sIdeleLog]
  exact ⟨fun h ↦ by rw [h, Real.log_one],
    fun h ↦ Real.eq_one_of_pos_of_log_eq_zero (sIdeleNormAux_pos K S g) h⟩

/-- On an `S`-unit `ξ ∈ 𝒪_{K,S}ˣ`, the `S`-logarithmic coordinates are the weighted local
logarithms of `ξ`. -/
theorem sIdeleLog_sUnitEmbedding_inl (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (w : InfinitePlace K) :
    sIdeleLog K S (Additive.ofMul (sUnitEmbedding K S ξ)) (Sum.inl w) =
      w.mult * Real.log (w ((ξ : Kˣ) : K)) := by
  rw [sIdeleLog_apply_inl, coe_sUnitEmbedding_infinite, completionNormalizedAbsValue_algebraMap,
    Real.log_pow]

theorem sIdeleLog_sUnitEmbedding_inr (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (v : S) :
    sIdeleLog K S (Additive.ofMul (sUnitEmbedding K S ξ)) (Sum.inr v) =
      Real.log (FinitePlace.mk v.1 ((ξ : Kˣ) : K)) := by
  rw [sIdeleLog_apply_inr, coe_sUnitEmbedding_finite]
  congr 1

/-- Every `S`-unit embeds into the norm-one `S`-idele subgroup `GL_1(A_{K,S})¹` by the product
formula. -/
theorem sUnitEmbedding_mem_sIdeleNormOne (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    sUnitEmbedding K S ξ ∈ sIdeleNormOne K S := by
  rw [mem_sIdeleNormOne_iff_sum_sIdeleLog_eq_zero, Fintype.sum_sum_type]
  simp only [sIdeleLog_sUnitEmbedding_inl, sIdeleLog_sUnitEmbedding_inr]
  exact sum_mult_mul_log_add_sum_log_finitePlace S ξ

/-- The embedding of the `S`-units `𝒪_{K,S}ˣ` into `GL_1(A_{K,S})¹`. -/
def sUnitNormOneEmbedding :
    (S : Set (HeightOneSpectrum (𝓞 K))).unit K →* sIdeleNormOne K S :=
  (sUnitEmbedding K S).codRestrict (sIdeleNormOne K S) (sUnitEmbedding_mem_sIdeleNormOne K S)

@[simp]
theorem coe_sUnitNormOneEmbedding (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    (sUnitNormOneEmbedding K S ξ : SIdeleGroup K S) = sUnitEmbedding K S ξ := by
  simp [sUnitNormOneEmbedding]

theorem sUnitNormOneEmbedding_injective : Function.Injective (sUnitNormOneEmbedding K S) := by
  intro ξ₁ ξ₂ h
  exact sUnitEmbedding_injective K S (congrArg Subtype.val h)

/-! ### Properness of `L_S`: compact preimages -/

omit [NumberField K] in
/-- A closed annulus `{u ∈ K_wˣ | r₁ ≤ |u|_w ≤ r₂}` with `0 < r₁` is compact in `K_wˣ`. -/
private theorem isCompact_annulus_infinite (w : InfinitePlace K) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    IsCompact {u : w.Completionˣ |
      r₁ ≤ completionNormalizedAbsValue w u ∧ completionNormalizedAbsValue w u ≤ r₂} := by
  have hcomp_ball (R : ℝ) : IsCompact {x : w.Completion | ‖x‖ ≤ R} := by
    by_cases hw : w.IsReal
    · let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
      have he0 : e 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
      have heq : {x : w.Completion | ‖x‖ ≤ R} = e ⁻¹' Metric.closedBall 0 R := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        rw [e.isometry.norm_map_of_map_zero he0]
      rw [heq]
      exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : ℝ) R)
    · let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw)
      have he0 : e 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw))
      have heq : {x : w.Completion | ‖x‖ ≤ R} = e ⁻¹' Metric.closedBall 0 R := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        rw [e.isometry.norm_map_of_map_zero he0]
      rw [heq]
      exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : ℂ) R)
  have hcomp_val : IsCompact {x : w.Completion |
      r₁ ≤ completionNormalizedAbsValue w x ∧ completionNormalizedAbsValue w x ≤ r₂} := by
    refine (hcomp_ball (max 1 r₂)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_completionNormalizedAbsValue w)).inter
        (isClosed_le (continuous_completionNormalizedAbsValue w) continuous_const)) fun x hx ↦ ?_
    have h1 : ‖x‖ ^ w.mult ≤ r₂ := by
      simpa only [completionNormalizedAbsValue_apply] using hx.2
    by_cases hx1 : ‖x‖ ≤ 1
    · exact hx1.trans (le_max_left 1 r₂)
    · push Not at hx1
      exact ((le_self_pow₀ hx1.le w.mult_ne_zero).trans h1).trans (le_max_right 1 r₂)
  have hcomp_inv : IsCompact {x : w.Completion |
      r₂⁻¹ ≤ completionNormalizedAbsValue w x ∧ completionNormalizedAbsValue w x ≤ r₁⁻¹} := by
    refine (hcomp_ball (max 1 r₁⁻¹)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_completionNormalizedAbsValue w)).inter
        (isClosed_le (continuous_completionNormalizedAbsValue w) continuous_const)) fun x hx ↦ ?_
    have h1 : ‖x‖ ^ w.mult ≤ r₁⁻¹ := by
      simpa only [completionNormalizedAbsValue_apply] using hx.2
    by_cases hx1 : ‖x‖ ≤ 1
    · exact hx1.trans (le_max_left 1 r₁⁻¹)
    · push Not at hx1
      exact ((le_self_pow₀ hx1.le w.mult_ne_zero).trans h1).trans (le_max_right 1 r₁⁻¹)
  have hclosed : IsClosed {u : w.Completionˣ |
      r₁ ≤ completionNormalizedAbsValue w u ∧ completionNormalizedAbsValue w u ≤ r₂} :=
    (isClosed_le continuous_const
      ((continuous_completionNormalizedAbsValue w).comp Units.continuous_val)).inter
      (isClosed_le ((continuous_completionNormalizedAbsValue w).comp Units.continuous_val)
        continuous_const)
  have hsub : {u : w.Completionˣ |
      r₁ ≤ completionNormalizedAbsValue w u ∧ completionNormalizedAbsValue w u ≤ r₂} ⊆
      Units.embedProduct w.Completion ⁻¹'
        ({x : w.Completion |
          r₁ ≤ completionNormalizedAbsValue w x ∧ completionNormalizedAbsValue w x ≤ r₂} ×ˢ
        (MulOpposite.opHomeomorph.symm ⁻¹'
          {x : w.Completion |
            r₂⁻¹ ≤ completionNormalizedAbsValue w x ∧
              completionNormalizedAbsValue w x ≤ r₁⁻¹})) := by
    intro u hu
    refine ⟨hu, ?_⟩
    change r₂⁻¹ ≤ completionNormalizedAbsValue w (u⁻¹ : w.Completionˣ) ∧
      completionNormalizedAbsValue w (u⁻¹ : w.Completionˣ) ≤ r₁⁻¹
    have hmul : completionNormalizedAbsValue w u *
        completionNormalizedAbsValue w (u⁻¹ : w.Completionˣ) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hpos : 0 < completionNormalizedAbsValue w u := hr₁.trans_le hu.1
    have hinv : completionNormalizedAbsValue w (u⁻¹ : w.Completionˣ) =
        (completionNormalizedAbsValue w u)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    rw [hinv]
    exact ⟨inv_anti₀ hpos hu.2, inv_anti₀ hr₁ hu.1⟩
  exact (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hcomp_val.prod
      (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hcomp_inv))).of_isClosed_subset
    hclosed hsub

/-- A closed annulus `{u ∈ K_vˣ | r₁ ≤ ‖u‖_v ≤ r₂}` with `0 < r₁` is compact in `K_vˣ`. -/
private theorem isCompact_annulus_finite (v : HeightOneSpectrum (𝓞 K)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    IsCompact {u : (v.adicCompletion K)ˣ |
      r₁ ≤ ‖(u : v.adicCompletion K)‖ ∧ ‖(u : v.adicCompletion K)‖ ≤ r₂} := by
  have hcomp_ball (R : ℝ) : IsCompact {x : v.adicCompletion K | ‖x‖ ≤ R} := by
    have hcompactO : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
      have : CompactSpace (v.adicCompletionIntegers K) := v.compactSpace_adicCompletionIntegers
      exact isCompact_iff_compactSpace.mpr inferInstance
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 1)
    obtain ⟨ϖ, hϖ⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (n : ℤ))
    have hϖ0 : ϖ ≠ 0 := (Valued.v).ne_zero_iff.mp (hϖ ▸ WithZero.exp_ne_zero)
    have hnorm_ϖ : ‖ϖ‖ = (v.asIdeal.absNorm : ℝ) ^ (n : ℤ) := by
      rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hϖ0, hϖ, WithZero.log_exp]
    have htwo : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      have h1 : 1 < v.asIdeal.absNorm := by
        exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal v
      exact_mod_cast h1
    have hle : R ≤ ‖ϖ‖ := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self.le
      have h2 : (2 : ℝ) ^ n ≤ (v.asIdeal.absNorm : ℝ) ^ n :=
        pow_le_pow_left₀ (by norm_num) htwo n
      rw [hnorm_ϖ, zpow_natCast]
      linarith [le_max_left R 1, hn, h1, h2]
    have hsub : {x : v.adicCompletion K | ‖x‖ ≤ R} ⊆
        (fun y ↦ ϖ * y) '' (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
      intro x hx
      refine ⟨ϖ⁻¹ * x, ?_, mul_inv_cancel_left₀ hϖ0 x⟩
      change ϖ⁻¹ * x ∈ v.adicCompletionIntegers K
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have hnorm_le : ‖ϖ⁻¹ * x‖ ≤ 1 := by
        rw [norm_mul, norm_inv]
        have hϖ_pos : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ0
        rw [inv_mul_le_iff₀ hϖ_pos, mul_one]
        exact hx.trans hle
      have hnorm_def : ‖ϖ⁻¹ * x‖ =
          ((WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v))
            (Valued.v (ϖ⁻¹ * x)) : ℝ) := FinitePlace.norm_def v (ϖ⁻¹ * x)
      rw [hnorm_def] at hnorm_le
      exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp
        (by exact_mod_cast hnorm_le)
    exact (hcompactO.image (continuous_const.mul continuous_id)).of_isClosed_subset
      (isClosed_le continuous_norm continuous_const) hsub
  have hcomp_val : IsCompact {x : v.adicCompletion K | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} :=
    (hcomp_ball r₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun _ hx ↦ hx.2)
  have hcomp_inv : IsCompact {x : v.adicCompletion K | r₂⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r₁⁻¹} :=
    (hcomp_ball r₁⁻¹).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun _ hx ↦ hx.2)
  have hclosed : IsClosed {u : (v.adicCompletion K)ˣ |
      r₁ ≤ ‖(u : v.adicCompletion K)‖ ∧ ‖(u : v.adicCompletion K)‖ ≤ r₂} :=
    (isClosed_le continuous_const (continuous_norm.comp Units.continuous_val)).inter
      (isClosed_le (continuous_norm.comp Units.continuous_val) continuous_const)
  have hsub : {u : (v.adicCompletion K)ˣ |
      r₁ ≤ ‖(u : v.adicCompletion K)‖ ∧ ‖(u : v.adicCompletion K)‖ ≤ r₂} ⊆
      Units.embedProduct (v.adicCompletion K) ⁻¹'
        ({x : v.adicCompletion K | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} ×ˢ
        (MulOpposite.opHomeomorph.symm ⁻¹'
          {x : v.adicCompletion K | r₂⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r₁⁻¹})) := by
    intro u hu
    refine ⟨hu, ?_⟩
    change r₂⁻¹ ≤ ‖((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ ∧
      ‖((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ ≤ r₁⁻¹
    have hmul : ‖(u : v.adicCompletion K)‖ *
        ‖((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1 := by
      rw [← norm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, norm_one]
    have hpos : 0 < ‖(u : v.adicCompletion K)‖ := hr₁.trans_le hu.1
    have hinv : ‖((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ =
        ‖(u : v.adicCompletion K)‖⁻¹ := eq_inv_of_mul_eq_one_right hmul
    rw [hinv]
    exact ⟨inv_anti₀ hpos hu.2, inv_anti₀ hr₁ hu.1⟩
  exact (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hcomp_val.prod
      (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hcomp_inv))).of_isClosed_subset
    hclosed hsub

/-- **Properness of `L_S`**: the preimage of any compact set in `ℝ^{S_∞ ∪ S}` under `L_S` is
compact in `GL_1(A_{K,S})`. -/
theorem isCompact_preimage_sIdeleLog {C : Set ((InfinitePlace K ⊕ S) → ℝ)} (hC : IsCompact C) :
    IsCompact ((fun g : SIdeleGroup K S ↦ sIdeleLog K S (Additive.ofMul g)) ⁻¹' C) := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hcomp_prod : IsCompact
      ((Set.univ.pi fun w : InfinitePlace K ↦
          {u : w.Completionˣ | Real.exp (-R) ≤ completionNormalizedAbsValue w u ∧
            completionNormalizedAbsValue w u ≤ Real.exp R}) ×ˢ
        (Set.univ.pi fun v : S ↦
          {u : (v.1.adicCompletion K)ˣ | Real.exp (-R) ≤ ‖(u : v.1.adicCompletion K)‖ ∧
            ‖(u : v.1.adicCompletion K)‖ ≤ Real.exp R})) :=
    (isCompact_univ_pi fun w ↦ isCompact_annulus_infinite K w (Real.exp_pos (-R))).prod
      (isCompact_univ_pi fun v ↦ isCompact_annulus_finite K v.1 (Real.exp_pos (-R)))
  have hbox : IsCompact (sIdeleGroupCoordEquiv K S ⁻¹' _) :=
    (sIdeleGroupCoordEquiv K S).toHomeomorph.isCompact_preimage.mpr hcomp_prod
  refine hbox.of_isClosed_subset
    (hC.isClosed.preimage ((continuous_sIdeleLog K S).comp continuous_ofMul)) fun g hg ↦ ?_
  have hgR : ‖sIdeleLog K S (Additive.ofMul g)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hg
  refine ⟨fun w _ ↦ ?_, fun v _ ↦ ?_⟩
  · have hcoord :
        |Real.log (completionNormalizedAbsValue w (sIdeleInfiniteCoord K S w g))| ≤ R := by
      have h := norm_le_pi_norm (sIdeleLog K S (Additive.ofMul g)) (Sum.inl w)
      simpa [Real.norm_eq_abs] using h.trans hgR
    rw [abs_le] at hcoord
    have hpos : 0 < completionNormalizedAbsValue w (sIdeleInfiniteCoord K S w g) := by
      rw [completionNormalizedAbsValue_apply]
      exact pow_pos (norm_pos_iff.mpr (sIdeleInfiniteCoord K S w g).ne_zero) _
    have h1 := Real.exp_le_exp.mpr hcoord.1
    have h2 := Real.exp_le_exp.mpr hcoord.2
    rw [Real.exp_log hpos] at h1 h2
    exact ⟨h1, h2⟩
  · have hcoord : |Real.log ‖(sIdeleFiniteCoord K S v g : v.1.adicCompletion K)‖| ≤ R := by
      have h := norm_le_pi_norm (sIdeleLog K S (Additive.ofMul g)) (Sum.inr v)
      simpa [Real.norm_eq_abs] using h.trans hgR
    rw [abs_le] at hcoord
    have hpos : 0 < ‖(sIdeleFiniteCoord K S v g : v.1.adicCompletion K)‖ :=
      norm_pos_iff.mpr (sIdeleFiniteCoord K S v g).ne_zero
    have h1 := Real.exp_le_exp.mpr hcoord.1
    have h2 := Real.exp_le_exp.mpr hcoord.2
    rw [Real.exp_log hpos] at h1 h2
    exact ⟨h1, h2⟩

/-! ### The sum-zero hyperplane `H_S` and the fundamental parallelotope `P_S` (eq. A.2.4.8) -/

/-- The sum-zero hyperplane `H_S = {x ∈ ℝ^{S_∞ ∪ S} | ∑_{v ∈ S_∞ ∪ S} x_v = 0}`. -/
def sLogHyperplane : Submodule ℝ ((InfinitePlace K ⊕ S) → ℝ) where
  carrier := {x | ∑ p : InfinitePlace K ⊕ S, x p = 0}
  add_mem' {x y} hx hy := by
    change ∑ p, (x p + y p) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by
    change ∑ _ : InfinitePlace K ⊕ S, (0 : ℝ) = 0
    simp
  smul_mem' c {x} hx := by
    change ∑ p, c * x p = 0
    rw [← Finset.mul_sum, hx, mul_zero]

@[simp]
theorem mem_sLogHyperplane_iff {x : (InfinitePlace K ⊕ S) → ℝ} :
    x ∈ sLogHyperplane K S ↔ ∑ p : InfinitePlace K ⊕ S, x p = 0 :=
  Iff.rfl

/-- The restriction of `L_S` to `GL_1(A_{K,S})¹`, landing in the sum-zero hyperplane `H_S`. -/
def sIdeleLogNormOne : Additive (sIdeleNormOne K S) →+ sLogHyperplane K S where
  toFun g := ⟨sIdeleLog K S (Additive.ofMul g.toMul.1),
    mem_sIdeleNormOne_iff_sum_sIdeleLog_eq_zero K S |>.mp g.toMul.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' g₁ g₂ := Subtype.ext (by simp [ofMul_mul])

@[simp]
theorem coe_sIdeleLogNormOne (g : sIdeleNormOne K S) :
    (sIdeleLogNormOne K S (Additive.ofMul g) : (InfinitePlace K ⊕ S) → ℝ) =
      sIdeleLog K S (Additive.ofMul (g : SIdeleGroup K S)) := by
  simp [sIdeleLogNormOne]

@[continuity, fun_prop]
theorem continuous_sIdeleLogNormOne : Continuous (sIdeleLogNormOne K S) :=
  Continuous.subtype_mk
    ((continuous_sIdeleLog K S).comp
      (continuous_ofMul.comp (continuous_subtype_val.comp continuous_toMul))) _

/-- Preimages of compact subsets of `H_S` under `sIdeleLogNormOne` are compact in
`GL_1(A_{K,S})¹`. -/
theorem isCompact_preimage_sIdeleLogNormOne {C : Set (sLogHyperplane K S)} (hC : IsCompact C) :
    IsCompact ((fun g : sIdeleNormOne K S ↦ sIdeleLogNormOne K S (Additive.ofMul g)) ⁻¹' C) := by
  have hC' : IsCompact ((Subtype.val : sLogHyperplane K S → (InfinitePlace K ⊕ S) → ℝ) '' C) :=
    hC.image continuous_subtype_val
  have hpre := isCompact_preimage_sIdeleLog K S hC'
  refine Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
  have heq : (Subtype.val : sIdeleNormOne K S → SIdeleGroup K S) ''
      ((fun g : sIdeleNormOne K S ↦ sIdeleLogNormOne K S (Additive.ofMul g)) ⁻¹' C) =
      ((fun g : SIdeleGroup K S ↦ sIdeleLog K S (Additive.ofMul g)) ⁻¹'
        ((Subtype.val : sLogHyperplane K S → _) '' C)) ∩ (sIdeleNormOne K S : Set _) := by
    ext g
    constructor
    · rintro ⟨⟨g, hg⟩, hmem, rfl⟩
      exact ⟨⟨sIdeleLogNormOne K S (Additive.ofMul ⟨g, hg⟩), hmem, rfl⟩, hg⟩
    · rintro ⟨⟨⟨y, hy⟩, hmem, heqy⟩, hg⟩
      refine ⟨⟨g, hg⟩, ?_, rfl⟩
      have hlog : sIdeleLogNormOne K S (Additive.ofMul ⟨g, hg⟩) = ⟨y, hy⟩ :=
        Subtype.ext heqy.symm
      simpa only [Set.mem_preimage, hlog] using hmem
  rw [heq]
  exact hpre.inter_right (isClosed_sIdeleNormOne K S)

/-- The linear equivalence identifying `H_S` with `TauCeti.NumberField.SUnit.logSpace S` by
forgetting the distinguished infinite place `w₀` (whose coordinate is minus the sum of the
others). -/
def sLogHyperplaneEquiv : sLogHyperplane K S ≃ₗ[ℝ] logSpace S := by
  classical
  exact
    { toFun := fun x ↦ Sum.elim (fun w ↦ x.1 (Sum.inl w.1)) (fun v ↦ x.1 (Sum.inr v))
      map_add' := fun x y ↦ by ext p; cases p <;> rfl
      map_smul' := fun c x ↦ by ext p; cases p <;> rfl
      invFun := fun y ↦
        ⟨Sum.elim
          (fun w : InfinitePlace K ↦ if hw : w = w₀ then -∑ p, y p else y (Sum.inl ⟨w, hw⟩))
          (fun v : S ↦ y (Sum.inr v)), by
          rw [mem_sLogHyperplane_iff, Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ (K := K)),
            dite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
          have hsub :
              ∑ w : {w : InfinitePlace K // w ≠ w₀},
                  (if hw : w.1 = w₀ then -∑ p, y p else y (Sum.inl ⟨w.1, hw⟩)) =
                ∑ w : {w : InfinitePlace K // w ≠ w₀}, y (Sum.inl w) :=
            Fintype.sum_congr _ _ fun w ↦ by simp [w.2]
          rw [hsub, Fintype.sum_sum_type]
          ring⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        ext p
        cases p with
        | inl w =>
          by_cases hw : w = w₀
          · subst hw
            have hx := x.2
            rw [mem_sLogHyperplane_iff, Fintype.sum_sum_type,
              Fintype.sum_eq_add_sum_subtype_ne _ (w₀ (K := K))] at hx
            simp only [Sum.elim_inl, dite_true, Fintype.sum_sum_type, Sum.elim_inr]
            linarith
          · simp [hw]
        | inr v => simp
      right_inv := fun y ↦ by
        ext p
        cases p with
        | inl w => simp [w.2]
        | inr v => simp }

/-- Under `sLogHyperplaneEquiv`, `L_S` of an `S`-unit becomes
`TauCeti.NumberField.SUnit.logEmbedding`. -/
@[simp]
theorem sLogHyperplaneEquiv_sIdeleLogNormOne_sUnit
    (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    sLogHyperplaneEquiv K S
      (sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ))) =
      logEmbedding S (Additive.ofMul ξ) := by
  ext p
  cases p with
  | inl w =>
    change sIdeleLog K S (Additive.ofMul (sUnitEmbedding K S ξ)) (Sum.inl w.1) = _
    rw [sIdeleLog_sUnitEmbedding_inl, logEmbedding_apply_inl]
  | inr v =>
    change sIdeleLog K S (Additive.ofMul (sUnitEmbedding K S ξ)) (Sum.inr v) = _
    rw [sIdeleLog_sUnitEmbedding_inr, logEmbedding_apply_inr]

/-- The full `S`-unit lattice `L_S(𝒪_{K,S}ˣ)` inside the sum-zero hyperplane `H_S`. -/
def sLogUnitLattice : Submodule ℤ (sLogHyperplane K S) :=
  ((sIdeleLogNormOne K S).comp (sUnitNormOneEmbedding K S).toAdditive).toIntLinearMap.range

/-- Under the `ℤ`-linear restriction of `sLogHyperplaneEquiv`, `sLogUnitLattice K S` maps onto
`TauCeti.NumberField.SUnit.unitLattice S`. -/
theorem map_sLogHyperplaneEquiv_sLogUnitLattice :
    (sLogUnitLattice K S).map ((sLogHyperplaneEquiv K S).toLinearMap.restrictScalars ℤ) =
      unitLattice S := by
  ext y
  rw [Submodule.mem_map, mem_unitLattice_iff]
  constructor
  · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩
    refine ⟨ξ.toMul, ?_⟩
    simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      MonoidHom.toAdditive_apply_apply, ofMul_toMul] using
      (sLogHyperplaneEquiv_sIdeleLogNormOne_sUnit K S ξ.toMul).symm
  · rintro ⟨ξ, rfl⟩
    refine ⟨sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ)),
      ⟨Additive.ofMul ξ, rfl⟩, ?_⟩
    simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe] using
      sLogHyperplaneEquiv_sIdeleLogNormOne_sUnit K S ξ

/-- The `ℝ`-basis of the sum-zero hyperplane `H_S` given by the logarithms `L_S(ε_i)` of a
fundamental system `ε` of `S`-units. -/
def sLogBasisOfIsFundSystem {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) :
    Module.Basis ι ℝ (sLogHyperplane K S) := by
  classical
  exact ((basisOfIsFundSystem hε).ofZLatticeBasis ℝ (unitLattice S)).map
    (sLogHyperplaneEquiv K S).symm

@[simp]
theorem sLogBasisOfIsFundSystem_apply {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) (i : ι) :
    sLogBasisOfIsFundSystem K S hε i =
      sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S (ε i))) := by
  apply (sLogHyperplaneEquiv K S).injective
  rw [sLogHyperplaneEquiv_sIdeleLogNormOne_sUnit]
  simp [sLogBasisOfIsFundSystem]

/-- The `ℤ`-span of `sLogBasisOfIsFundSystem K S hε` is the full `S`-unit lattice
`sLogUnitLattice K S`. -/
theorem span_sLogBasisOfIsFundSystem {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) :
    Submodule.span ℤ (Set.range (sLogBasisOfIsFundSystem K S hε)) = sLogUnitLattice K S := by
  classical
  let f := (sLogHyperplaneEquiv K S).toLinearMap.restrictScalars ℤ
  have hf : Function.Injective f := (sLogHyperplaneEquiv K S).injective
  apply Submodule.map_injective_of_injective hf
  rw [map_sLogHyperplaneEquiv_sLogUnitLattice, Submodule.map_span]
  have hrange : f '' Set.range (sLogBasisOfIsFundSystem K S hε) =
      Set.range ((basisOfIsFundSystem hε).ofZLatticeBasis ℝ (unitLattice S)) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simp [f, sLogBasisOfIsFundSystem]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨sLogBasisOfIsFundSystem K S hε i, ⟨i, rfl⟩, by simp [f, sLogBasisOfIsFundSystem]⟩
  rw [hrange]
  exact Module.Basis.ofZLatticeBasis_span ℝ (unitLattice S) (basisOfIsFundSystem hε)

/-- **Definition A.2.4.3 (eq. A.2.4.8)**: the fundamental parallelotope
`P_S = ∑_i [0, 1) L_S(ε_i) ⊂ H_S` associated to a fundamental system `ε` of `S`-units. -/
def sLogParallelotope {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) :
    Set (sLogHyperplane K S) :=
  ZSpan.fundamentalDomain (sLogBasisOfIsFundSystem K S hε)

/-- Explicit coordinate characterization: `x ∈ P_S` iff all its coordinates in the basis
`{L_S(ε_i)}` lie in `[0, 1)`. -/
theorem mem_sLogParallelotope_iff {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    {x : sLogHyperplane K S} :
    x ∈ sLogParallelotope K S hε ↔
      ∀ i : ι, (sLogBasisOfIsFundSystem K S hε).repr x i ∈ Set.Ico (0 : ℝ) 1 := by
  rfl

/-- The parallelotope `P_S` is relatively compact in `H_S`. -/
theorem isCompact_closure_sLogParallelotope {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) :
    IsCompact (closure (sLogParallelotope K S hε)) := by
  have : Finite ι := hε.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (ZSpan.fundamentalDomain_isBounded (sLogBasisOfIsFundSystem K S hε)).isCompact_closure

/-- The parallelotope `P_S` has nonempty interior in `H_S` (containing the center
`∑_i (1/2) L_S(ε_i)`). -/
theorem nonempty_interior_sLogParallelotope {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) :
    (interior (sLogParallelotope K S hε)).Nonempty := by
  have : Finite ι := hε.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let b := sLogBasisOfIsFundSystem K S hε
  let U : Set (sLogHyperplane K S) := {x | ∀ i : ι, b.repr x i ∈ Set.Ioo (0 : ℝ) 1}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : ι, (fun x : sLogHyperplane K S ↦ b.repr x i) ⁻¹' Set.Ioo 0 1 := by
      ext x
      simp [U]
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage ?_
    exact LinearMap.continuous_of_finiteDimensional (b.coord i)
  have hU_sub : U ⊆ sLogParallelotope K S hε := fun x hx i ↦
    ⟨(hx i).1.le, (hx i).2⟩
  refine ⟨b.equivFun.symm (fun _ ↦ (1 / 2 : ℝ)), mem_interior.mpr ⟨U, hU_sub, hU_open, fun i ↦ ?_⟩⟩
  change (b.equivFun (b.equivFun.symm (fun _ ↦ (1 / 2 : ℝ)))) i ∈ Set.Ioo (0 : ℝ) 1
  rw [LinearEquiv.apply_symm_apply]
  norm_num

/-- Every vector `x ∈ H_S` has a translate `L_S(ξ) + x ∈ P_S` by an `S`-unit `ξ`. -/
theorem exists_add_sUnitLog_mem_sLogParallelotope {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (x : sLogHyperplane K S) :
    ∃ ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ)) + x ∈
        sLogParallelotope K S hε := by
  have : Finite ι := hε.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨⟨v, hv⟩, hmem, -⟩ :=
    ZSpan.exist_unique_vadd_mem_fundamentalDomain (sLogBasisOfIsFundSystem K S hε) x
  rw [span_sLogBasisOfIsFundSystem K S hε] at hv
  obtain ⟨ξ, hξ⟩ := hv
  refine ⟨ξ.toMul, ?_⟩
  have heq : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ.toMul)) + x =
      (⟨v, span_sLogBasisOfIsFundSystem K S hε ▸ ⟨ξ, hξ⟩⟩ :
        Submodule.span ℤ (Set.range (sLogBasisOfIsFundSystem K S hε))) +ᵥ x := by
    change _ = v + x
    rw [← hξ]
    rfl
  exact heq.symm ▸ hmem

/-- If two `S`-unit translates `L_S(ξ₁) + x` and `L_S(ξ₂) + x` both lie in `P_S`, then
`ξ₁ * ξ₂⁻¹` is a torsion `S`-unit. -/
theorem mul_inv_mem_torsion_of_add_sUnitLog_mem_sLogParallelotope {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    {x : sLogHyperplane K S} {ξ₁ ξ₂ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (h₁ : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₁)) + x ∈
      sLogParallelotope K S hε)
    (h₂ : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₂)) + x ∈
      sLogParallelotope K S hε) :
    ξ₁ * ξ₂⁻¹ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) := by
  have : Finite ι := hε.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let b := sLogBasisOfIsFundSystem K S hε
  have hv₁ : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₁)) ∈
      Submodule.span ℤ (Set.range b) := by
    rw [span_sLogBasisOfIsFundSystem K S hε]
    exact ⟨Additive.ofMul ξ₁, rfl⟩
  have hv₂ : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₂)) ∈
      Submodule.span ℤ (Set.range b) := by
    rw [span_sLogBasisOfIsFundSystem K S hε]
    exact ⟨Additive.ofMul ξ₂, rfl⟩
  have huniq := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  have hmem₁ : (⟨sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₁)), hv₁⟩ :
      Submodule.span ℤ (Set.range b)) +ᵥ x ∈ ZSpan.fundamentalDomain b := h₁
  have hmem₂ : (⟨sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₂)), hv₂⟩ :
      Submodule.span ℤ (Set.range b)) +ᵥ x ∈ ZSpan.fundamentalDomain b := h₂
  have heq : sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₁)) =
      sIdeleLogNormOne K S (Additive.ofMul (sUnitNormOneEmbedding K S ξ₂)) :=
    congrArg Subtype.val (huniq.unique hmem₁ hmem₂)
  rw [← logEmbedding_eq_zero_iff S, ← sLogHyperplaneEquiv_sIdeleLogNormOne_sUnit K S,
    map_mul, map_inv, ofMul_mul, ofMul_inv, map_add, map_neg, heq, add_neg_cancel, map_zero]

/-! ### Torsion of `𝒪_{K,S}ˣ` and the positive argument `[0, 2π)` at an Archimedean place `v₀` -/

/-- Every torsion `S`-unit is an ordinary unit of `𝓞 K`: roots of unity have trivial valuation at
every finite place. -/
theorem torsion_sUnit_mem_unit_empty {ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hξ : ξ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
    (ξ : Kˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K := by
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hξ
  obtain ⟨n, hn, hpow⟩ := hξ
  have hpowK : (ξ : Kˣ) ^ n = 1 := by
    simpa [Subgroup.coe_pow] using congrArg Subtype.val hpow
  exact (Set.pow_mem_unit_iff (∅ : Set (HeightOneSpectrum (𝓞 K))) K hn.ne').mp
    (hpowK ▸ one_mem _)

/-- The canonical isomorphism between `NumberField.Units.torsion K` and
`CommGroup.torsion (S.unit K)`: `μ(𝒪_{K,S}ˣ) = μ_K`. -/
def torsionEquivSUnitTorsion :
    NumberField.Units.torsion K ≃*
      CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) where
  toFun ζ :=
    ⟨TauCeti.SUnit.unitOfUnits (S : Set (HeightOneSpectrum (𝓞 K))) K ζ.1, by
      rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      have hζ := (CommGroup.mem_torsion _).mp ζ.2
      rw [isOfFinOrder_iff_pow_eq_one] at hζ
      obtain ⟨n, hn, hpow⟩ := hζ
      exact ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩⟩
  map_mul' ζ₁ ζ₂ := Subtype.ext (map_mul _ _ _)
  invFun ζ :=
    ⟨Set.unitEmptyEquivUnits K ⟨(ζ.1 : Kˣ), torsion_sUnit_mem_unit_empty K S ζ.2⟩, by
      rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      have hζ := (CommGroup.mem_torsion _).mp ζ.2
      rw [isOfFinOrder_iff_pow_eq_one] at hζ
      obtain ⟨n, hn, hpow⟩ := hζ
      refine ⟨n, hn, ?_⟩
      apply (Set.unitEmptyEquivUnits K).symm.injective
      rw [map_pow, MulEquiv.symm_apply_apply, map_one]
      apply Subtype.ext
      simpa [Subgroup.coe_pow] using congrArg Subtype.val hpow⟩
  left_inv ζ := by
    apply Subtype.ext
    apply Units.ext
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [Set.algebraMap_unitEmptyEquivUnits_apply]
    exact TauCeti.SUnit.val_unitOfUnits _ K ζ.1
  right_inv ζ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    rw [TauCeti.SUnit.val_unitOfUnits, Set.algebraMap_unitEmptyEquivUnits_apply]

@[simp]
theorem val_torsionEquivSUnitTorsion (ζ : NumberField.Units.torsion K) :
    (((torsionEquivSUnitTorsion K S ζ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) : Kˣ) : K) =
      algebraMap (𝓞 K) K ((ζ : (𝓞 K)ˣ) : 𝓞 K) :=
  TauCeti.SUnit.val_unitOfUnits _ K ζ.1

/-- The torsion subgroup of `𝒪_{K,S}ˣ` is finite of cardinality `w_K = torsionOrder K`. -/
instance finite_torsion_sUnit :
    Finite (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :=
  Finite.of_equiv (NumberField.Units.torsion K) (torsionEquivSUnitTorsion K S).toEquiv

theorem natCard_torsion_sUnit :
    Nat.card (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) =
      NumberField.Units.torsionOrder K :=
  (Nat.card_congr (torsionEquivSUnitTorsion K S).toEquiv).symm

/-- The positive argument `posArg z ∈ [0, 2π)` of a complex number `z`, obtained from Mathlib's
`Complex.arg z ∈ (-π, π]` by adding `2π` whenever `arg z < 0`. -/
def posArg (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * π

theorem posArg_mem_Ico (z : ℂ) : posArg z ∈ Set.Ico 0 (2 * π) := by
  have hmem := Complex.arg_mem_Ioc z
  rw [posArg]
  split_ifs with h
  · exact ⟨h, by linarith [hmem.2, Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith [hmem.1], by linarith⟩

theorem posArg_eq_toIcoMod (z : ℂ) :
    posArg z = toIcoMod Real.two_pi_pos 0 (Complex.arg z) := by
  have hmem := Complex.arg_mem_Ioc z
  rw [posArg]
  split_ifs with h
  · symm
    exact toIcoMod_eq_self Real.two_pi_pos |>.mpr ⟨h, by linarith [hmem.2, Real.pi_pos]⟩
  · push Not at h
    symm
    rw [toIcoMod_eq_iff Real.two_pi_pos]
    refine ⟨⟨by linarith [hmem.1], by linarith⟩, ⟨-1, ?_⟩⟩
    simp

@[simp]
theorem posArg_one : posArg 1 = 0 := by
  simp [posArg]

@[simp]
theorem posArg_neg_one : posArg (-1) = π := by
  simp [posArg, Real.pi_pos.le]

theorem posArg_ofReal_of_pos {x : ℝ} (hx : 0 < x) : posArg (x : ℂ) = 0 := by
  simp [posArg, Complex.arg_ofReal_of_nonneg hx.le]

theorem posArg_ofReal_of_neg {x : ℝ} (hx : x < 0) : posArg (x : ℂ) = π := by
  simp [posArg, Complex.arg_ofReal_of_neg hx, Real.pi_pos.le]

theorem posArg_exp_mul_I {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    posArg (Complex.exp (θ * Complex.I)) = θ := by
  rw [posArg_eq_toIcoMod, Complex.arg_exp_mul_I]
  have hmod : ((toIcoMod Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-π) θ) : ℝ) : Real.Angle) =
      (θ : Real.Angle) := by
    rw [Real.Angle.coe_toIcoMod, Real.Angle.coe_toIocMod]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hmod
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-π) θ)
  have hdiff_gt : -(2 * π) < toIcoMod Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-π) θ) - θ := by
    linarith [h1.1, hθ.2]
  have hdiff_lt : toIcoMod Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-π) θ) - θ < 2 * π := by
    linarith [h1.2, hθ.1]
  have hk0 : k = 0 := by
    by_contra hkne
    have h1k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have habs : |toIcoMod Real.two_pi_pos 0 (toIocMod Real.two_pi_pos (-π) θ) - θ| < 2 * π :=
      abs_lt.mpr ⟨hdiff_gt, hdiff_lt⟩
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at habs
    nlinarith [Real.two_pi_pos]
  subst hk0
  simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact hk

theorem posArg_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    posArg (z * w) = toIcoMod Real.two_pi_pos 0 (posArg z + posArg w) := by
  rw [posArg_eq_toIcoMod, posArg_eq_toIcoMod z, posArg_eq_toIcoMod w]
  have hangle : ((Complex.arg (z * w) : ℝ) : Real.Angle) =
      ((toIcoMod Real.two_pi_pos 0 (Complex.arg z) +
        toIcoMod Real.two_pi_pos 0 (Complex.arg w) : ℝ) : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle hz hw, Real.Angle.coe_add, Real.Angle.coe_toIcoMod,
      Real.Angle.coe_toIcoMod]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle
  have hshift : Complex.arg (z * w) =
      (toIcoMod Real.two_pi_pos 0 (Complex.arg z) +
        toIcoMod Real.two_pi_pos 0 (Complex.arg w)) + k • (2 * π) := by
    simp only [zsmul_eq_mul]
    linarith
  rw [hshift, toIcoMod_add_zsmul]

/-- The image of the torsion `S`-units under `extensionEmbedding v₀` consists precisely of the
`w_K`-th roots of unity `exp (2π i k / w_K)` for `0 ≤ k < w_K`. -/
theorem range_extensionEmbedding_torsion_sUnit (v₀ : InfinitePlace K) :
    (fun ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ↦
      InfinitePlace.Completion.extensionEmbedding v₀
        (algebraMap K v₀.Completion ((ζ.1 : Kˣ) : K))) '' Set.univ =
      {z : ℂ | ∃ k : Fin (NumberField.Units.torsionOrder K),
        z = Complex.exp (2 * π * Complex.I * ((k : ℝ) / NumberField.Units.torsionOrder K))} := by
  set w := NumberField.Units.torsionOrder K
  have hw_pos : 0 < w := NumberField.Units.torsionOrder_pos K
  have hw_ne : w ≠ 0 := hw_pos.ne'
  obtain ⟨ζ₀, hζ₀⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := K)
  let emb : K →+* ℂ := (InfinitePlace.Completion.extensionEmbedding v₀).comp
    (algebraMap K v₀.Completion)
  have hprim : IsPrimitiveRoot (emb ζ₀) w := hζ₀.map_of_injective emb.injective
  have hpow_mem (ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
      (emb ((ζ.1 : Kˣ) : K)) ^ w = 1 := by
    let u := (torsionEquivSUnitTorsion K S).symm ζ
    have hu : ((ζ.1 : Kˣ) : K) = algebraMap (𝓞 K) K ((u : (𝓞 K)ˣ) : 𝓞 K) := by
      have h := val_torsionEquivSUnitTorsion K S u
      simpa [u] using h
    rw [hu, ← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val,
      NumberField.Units.pow_torsionOrder_eq_one K u.2, Units.val_one, map_one, map_one]
  ext z
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, rfl⟩
    have hzpow : (emb ((ζ.1 : Kˣ) : K)) ^ w = 1 := hpow_mem ζ
    have hprim_exp : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / w)) w :=
      Complex.isPrimitiveRoot_exp w hw_ne
    obtain ⟨k, hk, hkeq⟩ := hprim_exp.eq_pow_of_pow_eq_one hzpow
    refine ⟨⟨k, hk⟩, ?_⟩
    change emb ((ζ.1 : Kˣ) : K) = _
    rw [← hkeq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rintro ⟨k, rfl⟩
    have hzpow : (Complex.exp (2 * π * Complex.I * ((k : ℝ) / w))) ^ w = 1 := by
      rw [← Complex.exp_nat_mul]
      have hmul : (w : ℂ) * (2 * π * Complex.I * (((k : ℕ) : ℝ) / w)) =
          ((k : ℕ) : ℂ) * (2 * π * Complex.I) := by
        have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw_ne
        push_cast
        field_simp [hwC]
      rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    obtain ⟨m, -, hmeq⟩ := hprim.eq_pow_of_pow_eq_one hzpow
    have hζ₀_ne : ζ₀ ≠ 0 := hζ₀.ne_zero hw_ne
    have hζ₀_unit : Units.mk0 ζ₀ hζ₀_ne ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K := by
      refine (Set.pow_mem_unit_iff _ K hw_ne).mp ?_
      have h1 : (Units.mk0 ζ₀ hζ₀_ne) ^ w = 1 := Units.ext (by simpa using hζ₀.pow_eq_one)
      exact h1 ▸ one_mem _
    let u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K := ⟨Units.mk0 ζ₀ hζ₀_ne, hζ₀_unit⟩
    have hu_tors : u ^ m ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) := by
      rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      refine ⟨w, hw_pos, ?_⟩
      apply Subtype.ext
      apply Units.ext
      have h1 : (ζ₀ ^ m) ^ w = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow]
      simpa [u, Subgroup.coe_pow] using h1
    refine ⟨⟨u ^ m, hu_tors⟩, ?_⟩
    simpa [emb, u, Subgroup.coe_pow, map_pow] using hmeq

/-- **Unique torsion representative in the argument sector `[0, 2π / w_K)`**: for any Archimedean
place `v₀` (real or complex) and any unit `u ∈ K_{v₀}ˣ`, there is a unique torsion `S`-unit
`ζ ∈ μ(𝒪_{K,S}ˣ)` such that
`posArg (extensionEmbedding v₀ (algebraMap K v₀.Completion ζ * u)) ∈ [0, 2π / w_K)`. -/
theorem existsUnique_torsion_sUnit_posArg_mem_Ico (v₀ : InfinitePlace K) (u : v₀.Completionˣ) :
    ∃! ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K),
      posArg (InfinitePlace.Completion.extensionEmbedding v₀
        (algebraMap K v₀.Completion ((ζ.1 : Kˣ) : K) * (u : v₀.Completion))) ∈
          Set.Ico 0 (2 * π / NumberField.Units.torsionOrder K) := by
  set w := NumberField.Units.torsionOrder K
  have hw_pos : 0 < w := NumberField.Units.torsionOrder_pos K
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw_pos
  set step : ℝ := 2 * π / w
  have hstep_pos : 0 < step := div_pos Real.two_pi_pos hwR
  let z : ℂ := InfinitePlace.Completion.extensionEmbedding v₀ (u : v₀.Completion)
  have hz : z ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  set θ : ℝ := posArg z
  have hθ : θ ∈ Set.Ico 0 (2 * π) := posArg_mem_Ico z
  let q : ℕ := ⌊θ / step⌋₊
  have hq_lt : q < w := by
    rw [Nat.floor_lt (div_nonneg hθ.1 hstep_pos.le)]
    rw [div_lt_iff₀ hstep_pos]
    have hwstep : (w : ℝ) * step = 2 * π := by
      dsimp [step]
      field_simp [hwR.ne']
    linarith [hθ.2]
  let k : Fin w := ⟨(w - q) % w, Nat.mod_lt _ hw_pos⟩
  have hk_range : Complex.exp (2 * π * Complex.I * ((k : ℝ) / w)) ∈
      (fun ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ↦
        InfinitePlace.Completion.extensionEmbedding v₀
          (algebraMap K v₀.Completion ((ζ.1 : Kˣ) : K))) '' Set.univ := by
    rw [range_extensionEmbedding_torsion_sUnit K S v₀]
    exact ⟨k, rfl⟩
  obtain ⟨ζ₀, -, hζ₀_raw⟩ := hk_range
  have hζ₀ : InfinitePlace.Completion.extensionEmbedding v₀
      (algebraMap K v₀.Completion ((ζ₀.1 : Kˣ) : K)) =
      Complex.exp (2 * π * Complex.I * ((k : ℝ) / w)) := hζ₀_raw
  have hpos_ζ (ζ : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
      ∃ m : Fin w,
        InfinitePlace.Completion.extensionEmbedding v₀
          (algebraMap K v₀.Completion ((ζ.1 : Kˣ) : K)) =
          Complex.exp (2 * π * Complex.I * ((m : ℝ) / w)) := by
    have hm : InfinitePlace.Completion.extensionEmbedding v₀
        (algebraMap K v₀.Completion ((ζ.1 : Kˣ) : K)) ∈
        (fun ζ' : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ↦
          InfinitePlace.Completion.extensionEmbedding v₀
            (algebraMap K v₀.Completion ((ζ'.1 : Kˣ) : K))) '' Set.univ :=
      ⟨ζ, Set.mem_univ _, rfl⟩
    rw [range_extensionEmbedding_torsion_sUnit K S v₀] at hm
    exact hm
  have harg_formula (m : Fin w) :
      posArg (Complex.exp (2 * π * Complex.I * ((m : ℝ) / w))) = (m : ℝ) * step := by
    have hm_lt : (m : ℝ) < w := Nat.cast_lt.mpr m.2
    have hm_Ico : (m : ℝ) * step ∈ Set.Ico 0 (2 * π) := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hstep_pos.le, ?_⟩
      calc (m : ℝ) * step < (w : ℝ) * step := mul_lt_mul_of_pos_right hm_lt hstep_pos
        _ = 2 * π := by dsimp [step]; field_simp [hwR.ne']
    have heq : 2 * π * Complex.I * ((m : ℝ) / w) = (((m : ℝ) * step : ℝ) : ℂ) * Complex.I := by
      dsimp [step]
      push_cast
      ring
    rw [heq, posArg_exp_mul_I hm_Ico]
  have hk_val : toIcoMod Real.two_pi_pos 0 ((k : ℝ) * step + θ) ∈ Set.Ico 0 step := by
    have hq_le : (q : ℝ) * step ≤ θ :=
      (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hθ.1 hstep_pos.le))
    have hq_gt : θ < ((q : ℝ) + 1) * step :=
      (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one (θ / step))
    have hstep_le : step ≤ 2 * π :=
      div_le_self Real.two_pi_pos.le (by exact_mod_cast hw_pos)
    have hmod_val : (k : ℝ) * step + θ =
        (θ - (q : ℝ) * step) + (if q = 0 then (0 : ℤ) else 1) • (2 * π) := by
      by_cases hq0 : q = 0
      · simp [k, hq0]
      · have hmod : (w - q) % w = w - q :=
          Nat.mod_eq_of_lt (Nat.sub_lt hw_pos (Nat.pos_of_ne_zero hq0))
        have hcast : ((k : ℕ) : ℝ) = (w : ℝ) - (q : ℝ) := by
          change (((w - q) % w : ℕ) : ℝ) = _
          rw [hmod, Nat.cast_sub hq_lt.le]
        rw [hcast, ite_eq_right hq0, one_zsmul]
        have hwstep : (w : ℝ) * step = 2 * π := by dsimp [step]; field_simp [hwR.ne']
        linarith
    rw [hmod_val, toIcoMod_add_zsmul,
      (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩
  refine ⟨ζ₀, ?_, ?_⟩
  · dsimp only
    rw [map_mul, hζ₀, posArg_mul (Complex.exp_ne_zero _) hz, harg_formula k]
    exact hk_val
  · intro ζ hζ
    obtain ⟨m, hm⟩ := hpos_ζ ζ
    have hζ_val : toIcoMod Real.two_pi_pos 0 ((m : ℝ) * step + θ) ∈ Set.Ico 0 step := by
      rw [map_mul, hm, posArg_mul (Complex.exp_ne_zero _) hz, harg_formula m] at hζ
      exact hζ
    have hdiff_lt :
        |toIcoMod Real.two_pi_pos 0 ((m : ℝ) * step + θ) -
          toIcoMod Real.two_pi_pos 0 ((k : ℝ) * step + θ)| < step :=
      abs_lt.mpr ⟨by linarith [hζ_val.1, hk_val.2], by linarith [hζ_val.2, hk_val.1]⟩
    have hangle :
        ((toIcoMod Real.two_pi_pos 0 ((m : ℝ) * step + θ) -
          toIcoMod Real.two_pi_pos 0 ((k : ℝ) * step + θ) : ℝ) : Real.Angle) =
        (((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * step : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_toIcoMod, Real.Angle.coe_toIcoMod,
        ← Real.Angle.coe_sub]
      congr 1
      push_cast
      ring
    obtain ⟨t, ht⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle
    have hwstep : (w : ℝ) * step = 2 * π := by dsimp [step]; field_simp [hwR.ne']
    have hmul_eq :
        toIcoMod Real.two_pi_pos 0 ((m : ℝ) * step + θ) -
          toIcoMod Real.two_pi_pos 0 ((k : ℝ) * step + θ) =
        ((((m : ℤ) - (k : ℤ) + t * (w : ℤ) : ℤ) : ℝ) * step) := by
      have h1 : toIcoMod Real.two_pi_pos 0 ((m : ℝ) * step + θ) -
          toIcoMod Real.two_pi_pos 0 ((k : ℝ) * step + θ) =
          (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * step + 2 * π * (t : ℝ) := by linarith
      rw [h1, ← hwstep]
      push_cast
      ring
    rw [hmul_eq, abs_mul, abs_of_pos hstep_pos] at hdiff_lt
    have hint_lt : |(((m : ℤ) - (k : ℤ) + t * (w : ℤ) : ℤ) : ℝ)| < 1 := by
      have h' : |(((m : ℤ) - (k : ℤ) + t * (w : ℤ) : ℤ) : ℝ)| * step < 1 * step := by
        simpa only [one_mul] using hdiff_lt
      exact lt_of_mul_lt_mul_right h' hstep_pos.le
    have hint0 : (m : ℤ) - (k : ℤ) + t * (w : ℤ) = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(((m : ℤ) - (k : ℤ) + t * (w : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      linarith
    have hmk : m = k := by
      apply Fin.ext
      have hdvd : (w : ℤ) ∣ (m : ℤ) - (k : ℤ) := ⟨-t, by linarith⟩
      have hlt : |(m : ℤ) - (k : ℤ)| < (w : ℤ) := by
        rw [abs_lt]
        have hm' : (m : ℤ) < w := Int.ofNat_lt.mpr m.2
        have hk' : (k : ℤ) < w := Int.ofNat_lt.mpr k.2
        omega
      have h0 : (m : ℤ) - (k : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
      omega
    have hemb : InfinitePlace.Completion.extensionEmbedding v₀
        (algebraMap K v₀.Completion ((ζ.1 : Kˣ) : K)) =
        InfinitePlace.Completion.extensionEmbedding v₀
          (algebraMap K v₀.Completion ((ζ₀.1 : Kˣ) : K)) := by
      rw [hm, hζ₀, hmk]
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact (algebraMap K v₀.Completion).injective
      ((InfinitePlace.Completion.extensionEmbedding v₀).injective hemb)

/-- An open subset of `v₀.Completionˣ` contained in `{u | posArg (ι_{v₀}(u)) ∈ [0, 2π / w_K)}`
containing a unit of arbitrary positive normalized absolute value `t > 0`. This witnesses
nonempty interior of `E_{S,0}` uniformly for both real and complex `v₀`. -/
theorem exists_open_argSector_subset (v₀ : InfinitePlace K) :
    ∃ U : Set v₀.Completionˣ, IsOpen U ∧
      (∀ u ∈ U, posArg (InfinitePlace.Completion.extensionEmbedding v₀ (u : v₀.Completion)) ∈
        Set.Ico 0 (2 * π / NumberField.Units.torsionOrder K)) ∧
      (∀ t : ℝ, 0 < t → ∃ u ∈ U, completionNormalizedAbsValue v₀ u = t) := by
  set w := NumberField.Units.torsionOrder K
  have hw_pos : 0 < w := NumberField.Units.torsionOrder_pos K
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw_pos
  by_cases hv : v₀.IsReal
  · have hw2 : w = 2 := TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal hv
    let U : Set v₀.Completionˣ :=
      {u | 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (u : v₀.Completion)}
    refine ⟨U, ?_, ?_, ?_⟩
    · refine isOpen_lt continuous_const ?_
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).continuous.comp
        Units.continuous_val
    · intro u hu
      have hreal : InfinitePlace.Completion.extensionEmbedding v₀ (u : v₀.Completion) =
          (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (u : v₀.Completion) : ℂ) :=
        (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _).symm
      rw [hreal, posArg_ofReal_of_pos hu, hw2]
      exact ⟨le_rfl, by positivity⟩
    · intro t ht
      have ht_nn : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 := by
        intro h
        exact ht.ne' (congrArg NNReal.toReal h)
      let u := completionNormSection v₀ (Units.mk0 ⟨t, ht.le⟩ ht_nn)
      refine ⟨u, ?_, ?_⟩
      · change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (u : v₀.Completion)
        rw [coe_completionNormSection, InfinitePlace.Completion.extensionEmbeddingOfIsReal_ofReal]
        exact NNReal.coe_pos.mpr (NNReal.rpow_pos (show (0 : ℝ≥0) < ⟨t, ht.le⟩ from ht))
      · rw [completionNormalizedAbsValue_completionNormSection]
        rfl
  · have hvC : v₀.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    have hw2 : 2 ≤ w := by
      have hneg_ne : (-1 : (𝓞 K)ˣ) ≠ 1 := by
        intro h
        have h1 : ((-1 : 𝓞 K) : K) = (1 : K) := congrArg (fun u : (𝓞 K)ˣ ↦ (u : K)) h
        norm_num at h1
      have hneg_mem : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
        rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
        exact ⟨2, by norm_num, by norm_num⟩
      have hcard : 2 ≤ Nat.card (NumberField.Units.torsion K) := by
        classical
        let _ := Fintype.ofFinite (NumberField.Units.torsion K)
        rw [Nat.card_eq_fintype_card]
        have h1 : (1 : NumberField.Units.torsion K) ≠ ⟨-1, hneg_mem⟩ := by
          intro h
          exact hneg_ne (congrArg Subtype.val h).symm
        exact Fintype.one_lt_card_iff.mpr ⟨_, _, h1⟩
      exact hcard
    let f : v₀.Completionˣ → ℂ := fun u ↦
      InfinitePlace.Completion.extensionEmbedding v₀ (u : v₀.Completion)
    have hf_cont : Continuous f :=
      (InfinitePlace.Completion.isometry_extensionEmbedding v₀).continuous.comp Units.continuous_val
    let U : Set v₀.Completionˣ :=
      {u | 0 < (f u).im ∧ Complex.arg (f u) < 2 * π / w}
    refine ⟨U, ?_, ?_, ?_⟩
    · have h1 : IsOpen {u : v₀.Completionˣ | 0 < (f u).im} :=
        isOpen_lt continuous_const (Complex.continuous_im.comp hf_cont)
      rw [isOpen_iff_mem_nhds]
      intro u hu
      have hslit : f u ∈ Complex.slitPlane := Or.inr hu.1.ne'
      have hcont_arg : ContinuousAt (fun x : v₀.Completionˣ ↦ Complex.arg (f x)) u :=
        (Complex.continuousAt_arg hslit).comp hf_cont.continuousAt
      have hmem1 : {x : v₀.Completionˣ | 0 < (f x).im} ∈ nhds u := h1.mem_nhds hu.1
      have hmem2 : {x : v₀.Completionˣ | Complex.arg (f x) < 2 * π / w} ∈ nhds u :=
        hcont_arg.preimage_mem_nhds (isOpen_Iio.mem_nhds hu.2)
      exact Filter.inter_mem hmem1 hmem2
    · intro u hu
      have harg_pos : 0 < Complex.arg (f u) := by
        have hnn : 0 ≤ Complex.arg (f u) := Complex.arg_nonneg_iff.mpr hu.1.le
        refine lt_of_le_of_ne hnn fun h0 ↦ ?_
        have him := (Complex.arg_eq_zero_iff.mp h0.symm).2
        linarith [hu.1]
      have hpos : posArg (f u) = Complex.arg (f u) := by
        simp [posArg, harg_pos.le]
      rw [show InfinitePlace.Completion.extensionEmbedding v₀ (u : v₀.Completion) = f u from rfl,
        hpos]
      exact ⟨harg_pos.le, hu.2⟩
    · intro t ht
      let θ : ℝ := π / w
      have hθ_pos : 0 < θ := div_pos Real.pi_pos hwR
      have hθ_lt_pi : θ < π := by
        have hw1 : (1 : ℝ) < w := by exact_mod_cast (lt_of_lt_of_le one_lt_two hw2)
        exact div_lt_self Real.pi_pos hw1
      have hθ_lt : θ < 2 * π / w := by
        dsimp [θ]
        exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hwR
      let r : ℝ := t ^ ((1 : ℝ) / 2)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos ht _
      let z0 : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
      have hz0_ne : z0 ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hvC
      let u0 : v₀.Completionˣ := Units.mk0 (e.symm z0) ((map_ne_zero e.symm).mpr hz0_ne)
      have hfu0 : f u0 = z0 := by
        change InfinitePlace.Completion.extensionEmbedding v₀ (e.symm z0) = z0
        rw [← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hvC]
        exact e.apply_symm_apply z0
      refine ⟨u0, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [hfu0]
          have him : z0.im = r * Real.sin θ := by
            simp [z0, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
              Complex.cos_ofReal_im, Complex.sin_ofReal_im]
          rw [him]
          exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)
        · rw [hfu0]
          have harg_z0 : Complex.arg z0 = θ := by
            rw [show z0 = (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) by
              simp [z0, Complex.exp_mul_I]]
            exact Complex.arg_mul_cos_add_sin_mul_I hr_pos ⟨by linarith [Real.pi_pos], hθ_lt_pi.le⟩
          rw [harg_z0]
          exact hθ_lt
      · rw [completionNormalizedAbsValue_of_isComplex v₀ hvC,
          ← (InfinitePlace.Completion.isometry_extensionEmbedding v₀).norm_map_of_map_zero
            (map_zero _)]
        change ‖f u0‖ ^ 2 = t
        rw [hfu0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        norm_num

end NumberField.AdelicAnalysis
