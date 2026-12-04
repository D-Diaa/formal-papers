/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicFourier
public import PaperLib.NumberTheory.AdelicTheta.AdelicHarmonic
public import PaperLib.NumberTheory.AdelicTheta.OneParamSubgroup
public import PaperLib.NumberTheory.AdelicTheta.SchwartzBruhat
public import PaperLib.NumberTheory.AdelicTheta.WeilUnfolding

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Global Adelic Theta Functions and Estimates over the Idele Classes

For a number field `K` and a global adelic Schwartz–Bruhat function `f : AdelicSchwartz K`, this
module defines the global adelic theta series on the idele group `IdeleGroup (𝓞 K) K` and on the
idele class group `IdeleClassGroup (𝓞 K) K`:

`adelicTheta f c = ∑' x : Kˣ, f (x * g)` (for any lift `g` of `c`),

establishes the global theta functional equation via global adelic Poisson summation, constructs
uniform summable majorants on bounded subsets of `AdelicSchwartz K`, and proves all five parts of
the estimates over the idele classes:

1. Continuity of `adelicThetaIdele f` and `adelicTheta f`.
2. Rapid decay as `‖c‖ → +∞` and asymptotic expansion as `‖c‖ → 0`.
3. Differentiation and `C^∞` smoothness along every continuous one-parameter subgroup
   `γ : OneParamSubgroup K`.
4. Exponential decay in `|log ‖c‖|` when `f 0 = 0` and `adelicFourier f 0 = 0`.
5. Uniformity of all estimates (including along one-parameter derivatives) on bounded subsets
   `B : Set (AdelicSchwartz K)`.
-/

public section
noncomputable section

open Filter IsDedekindDomain Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open scoped NNReal SchwartzMap nonZeroDivisors NumberField.AdeleRing
  NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsRealTE {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplexTE {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Global Adelic Theta Series on Ideles and Idele Classes -/

section BasicTheta

/-- The global adelic theta series on the idele group `IdeleGroup (𝓞 K) K`, summing `f (x * g)`
over nonzero global elements `x : Kˣ`. -/
def adelicThetaIdele (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) : ℂ :=
  ∑' x : Kˣ, f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K))

/-- Definitional expansion of `adelicThetaIdele f g`. -/
theorem adelicThetaIdele_def (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele f g =
      ∑' x : Kˣ, f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K)) := by
  rw [adelicThetaIdele]

/-- Absolute summability of the global adelic theta series on `IdeleGroup (𝓞 K) K`. -/
theorem summable_norm_adelicThetaIdele (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Summable (fun x : Kˣ ↦
      ‖f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K))‖) :=
  (summable_norm_adelicSchwartz_mul f g).comp_injective Units.val_injective

/-- Summability of the global adelic theta series on `IdeleGroup (𝓞 K) K`. -/
theorem summable_adelicThetaIdele (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    Summable (fun x : Kˣ ↦
      f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K))) :=
  (summable_norm_adelicThetaIdele f g).of_norm

/-- Right idele action equivariance of `adelicThetaIdele`. -/
theorem adelicThetaIdele_mulAction (f : AdelicSchwartz K) (g h : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele (f.mulAction h) g = adelicThetaIdele f (g * h) := by
  rw [adelicThetaIdele_def, adelicThetaIdele_def]
  refine tsum_congr fun x ↦ ?_
  rw [AdelicSchwartz.mulAction_apply, Units.val_mul, mul_assoc]

/-- Left invariance of `adelicThetaIdele` under principal ideles `Kˣ`. -/
theorem adelicThetaIdele_mul_unitEmbedding (f : AdelicSchwartz K) (x : Kˣ)
    (g : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele f (IdeleGroup.unitEmbedding (𝓞 K) K x * g) = adelicThetaIdele f g := by
  rw [adelicThetaIdele_def, adelicThetaIdele_def]
  let e : Kˣ ≃ Kˣ := Equiv.mulRight x
  have hcongr : ∀ y : Kˣ,
      f (algebraMap K (AdeleRing (𝓞 K) K) (y : K) *
        ((IdeleGroup.unitEmbedding (𝓞 K) K x * g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) =
      f (algebraMap K (AdeleRing (𝓞 K) K) ((e y : Kˣ) : K) * (g : AdeleRing (𝓞 K) K)) := by
    intro y
    rw [Units.val_mul, IdeleGroup.val_unitEmbedding_apply, ← mul_assoc, ← map_mul]
    rfl
  simp_rw [hcongr]
  exact Equiv.tsum_eq e (fun z : Kˣ ↦
    f (algebraMap K (AdeleRing (𝓞 K) K) (z : K) * (g : AdeleRing (𝓞 K) K)))

/-- Decomposition of the full `K`-sum into `f 0` plus `adelicThetaIdele f g`. -/
theorem adelicThetaIdele_eq_tsum_sub_zero (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    ∑' x : K, f (algebraMap K (AdeleRing (𝓞 K) K) x * (g : AdeleRing (𝓞 K) K)) =
      f 0 + adelicThetaIdele f g := by
  classical
  let φ : K → ℂ := fun x ↦ f (algebraMap K (AdeleRing (𝓞 K) K) x * (g : AdeleRing (𝓞 K) K))
  have hsum : Summable φ := summable_adelicSchwartz_mul f g
  have hsplit := hsum.tsum_eq_add_tsum_ite (0 : K)
  have h0 : φ 0 = f 0 := by simp [φ]
  have hrest : ∑' x : K, (if x = 0 then (0 : ℂ) else φ x) = adelicThetaIdele f g := by
    have hind : (fun x : K ↦ if x = 0 then (0 : ℂ) else φ x) =
        ({x : K | x ≠ 0}).indicator φ := by
      ext x
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    rw [hind, ← tsum_subtype ({x : K | x ≠ 0}) φ]
    exact (Equiv.tsum_eq (unitsEquivNeZero (G₀ := K)) (fun y : {x : K // x ≠ 0} ↦ φ y.1)).symm
  simpa only [φ, h0, hrest] using hsplit

/-- **Global Theta Functional Equation on `IdeleGroup (𝓞 K) K`**. -/
theorem adelicThetaIdele_functional_eq (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicThetaIdele f g -
        ((((ideleNorm g : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicFourier f 0 - f 0) =
      (((ideleNorm g : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicThetaIdele (adelicFourier f) g⁻¹ := by
  have h := adelic_poisson_summation f g
  rw [adelicThetaIdele_eq_tsum_sub_zero f g,
    adelicThetaIdele_eq_tsum_sub_zero (adelicFourier f) g⁻¹] at h
  linear_combination h

/-- The global adelic theta function on the idele class group `IdeleClassGroup (𝓞 K) K`,
descending `adelicThetaIdele f` along the quotient by principal ideles `Kˣ`. -/
def adelicTheta (f : AdelicSchwartz K) : IdeleClassGroup (𝓞 K) K → ℂ :=
  Quotient.lift (adelicThetaIdele f) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
      QuotientGroup.leftRel_apply.mp hrel
    obtain ⟨x, hx⟩ := hmem
    have hg₂ : g₂ = IdeleGroup.unitEmbedding (𝓞 K) K x * g₁ := by
      rw [mul_comm, hx, mul_inv_cancel_left]
    rw [hg₂, adelicThetaIdele_mul_unitEmbedding]

/-- Evaluating `adelicTheta f` on a quotient class `(g : IdeleClassGroup (𝓞 K) K)` yields
`adelicThetaIdele f g`. -/
@[simp]
theorem adelicTheta_mk (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    adelicTheta f (g : IdeleClassGroup (𝓞 K) K) = adelicThetaIdele f g := by
  rw [adelicTheta]
  rfl

/-- `adelicTheta` maps `0` to `0`. -/
@[simp]
theorem adelicTheta_zero : adelicTheta (0 : AdelicSchwartz K) = 0 := by
  ext c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  simp [adelicThetaIdele]

/-- `adelicTheta` preserves addition. -/
@[simp]
theorem adelicTheta_add (f₁ f₂ : AdelicSchwartz K) :
    adelicTheta (f₁ + f₂) = adelicTheta f₁ + adelicTheta f₂ := by
  ext c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  simp only [Pi.add_apply, adelicTheta_mk, adelicThetaIdele, AdelicSchwartz.add_apply]
  exact (summable_adelicThetaIdele f₁ g).tsum_add (summable_adelicThetaIdele f₂ g)

/-- `adelicTheta` preserves negation. -/
@[simp]
theorem adelicTheta_neg (f : AdelicSchwartz K) :
    adelicTheta (-f) = -adelicTheta f := by
  ext c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  simp only [Pi.neg_apply, adelicTheta_mk, adelicThetaIdele, AdelicSchwartz.neg_apply]
  exact tsum_neg

/-- `adelicTheta` preserves subtraction. -/
@[simp]
theorem adelicTheta_sub (f₁ f₂ : AdelicSchwartz K) :
    adelicTheta (f₁ - f₂) = adelicTheta f₁ - adelicTheta f₂ := by
  rw [sub_eq_add_neg, adelicTheta_add, adelicTheta_neg, sub_eq_add_neg]

/-- `adelicTheta` commutes with complex scalar multiplication. -/
@[simp]
theorem adelicTheta_smul (a : ℂ) (f : AdelicSchwartz K) :
    adelicTheta (a • f) = a • adelicTheta f := by
  ext c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  simp only [Pi.smul_apply, smul_eq_mul, adelicTheta_mk, adelicThetaIdele,
    AdelicSchwartz.smul_apply]
  exact tsum_mul_left

/-- Right idele action equivariance of `adelicTheta`. -/
theorem adelicTheta_mulAction (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K)
    (h : IdeleGroup (𝓞 K) K) :
    adelicTheta (f.mulAction h) c = adelicTheta f (c * (h : IdeleClassGroup (𝓞 K) K)) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_mul, adelicTheta_mk, adelicTheta_mk, adelicThetaIdele_mulAction]

variable (K) in
/-- The global adelic theta map as a `ℂ`-linear map
`AdelicSchwartz K →ₗ[ℂ] (IdeleClassGroup (𝓞 K) K → ℂ)`. -/
def adelicThetaLM : AdelicSchwartz K →ₗ[ℂ] (IdeleClassGroup (𝓞 K) K → ℂ) where
  toFun := adelicTheta
  map_add' := adelicTheta_add
  map_smul' := adelicTheta_smul

/-- **Global Theta Functional Equation on `IdeleClassGroup (𝓞 K) K`**. -/
theorem adelicTheta_functional_eq (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta f c -
        ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicFourier f 0 - f 0) =
      (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicTheta (adelicFourier f) c⁻¹ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_inv, adelicTheta_mk, adelicTheta_mk, ideleClassNorm_mk]
  exact adelicThetaIdele_functional_eq f g

end BasicTheta

/-! ### 2. Uniform Summable Majorants on Bounded Subsets -/

section Majorants

private lemma idealLattice_norm_pos_lower_bound (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Kˣ, (x : K) ∈ (J : Set K) → δ ≤ ‖mixedEmbedding K (x : K)‖ := by
  obtain ⟨δ₀, hδ₀, hinner⟩ := exists_pos_le_mixedInner (idealLattice K J)
  let N : ℝ := (Fintype.card (InfinitePlace K) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := InfinitePlace K))
  refine ⟨Real.sqrt (δ₀ / N), Real.sqrt_pos.mpr (div_pos hδ₀ hN_pos), fun x hx ↦ ?_⟩
  have hmem : mixedEmbedding K (x : K) ∈ idealLattice K J :=
    (mem_idealLattice K J).mpr ⟨x, hx, rfl⟩
  have hne : (⟨mixedEmbedding K (x : K), hmem⟩ : idealLattice K J) ≠ 0 := by
    intro h0
    have h0' : mixedEmbedding K (x : K) = 0 := congrArg Subtype.val h0
    exact x.ne_zero (mixedEmbedding_injective K (by rw [h0', map_zero]))
  have hδ : δ₀ ≤ mixedInner K (mixedEmbedding K (x : K)) (mixedEmbedding K (x : K)) :=
    hinner ⟨mixedEmbedding K (x : K), hmem⟩ hne
  have hsum_le : mixedInner K (mixedEmbedding K (x : K)) (mixedEmbedding K (x : K)) ≤
      N * ‖mixedEmbedding K (x : K)‖ ^ 2 := by
    rw [mixedInner_self_eq_sum]
    have hle_norm (w : InfinitePlace K) :
        normAtPlace w (mixedEmbedding K (x : K)) ≤ ‖mixedEmbedding K (x : K)‖ := by
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun v : InfinitePlace K ↦ normAtPlace v (mixedEmbedding K (x : K)))
        (Finset.mem_univ w)
    calc ∑ w : InfinitePlace K, normAtPlace w (mixedEmbedding K (x : K)) ^ 2
        ≤ ∑ _w : InfinitePlace K, ‖mixedEmbedding K (x : K)‖ ^ 2 :=
          Finset.sum_le_sum fun w _ ↦
            pow_le_pow_left₀ (normAtPlace_nonneg w _) (hle_norm w) 2
      _ = N * ‖mixedEmbedding K (x : K)‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : δ₀ / N ≤ ‖mixedEmbedding K (x : K)‖ ^ 2 :=
    (div_le_iff₀ hN_pos).mpr (by linarith)
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

private lemma summable_ideal_inv_norm_pow (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ r : ℕ, 0 < r ∧
      Summable (fun x : Kˣ ↦
        (J : Set K).indicator (fun q : K ↦ ‖mixedEmbedding K q‖⁻¹ ^ r) (x : K)) := by
  let r : ℕ := Module.finrank ℤ (idealLattice K J) + 1
  refine ⟨r, Nat.succ_pos _, ?_⟩
  have hlat : Summable (fun v : idealLattice K J ↦ ‖(v : mixedSpace K)‖⁻¹ ^ r) :=
    ZLattice.summable_norm_pow_inv (idealLattice K J) r (Nat.lt_succ_self _)
  let e : (J : Set K) ≃ idealLattice K J :=
    Equiv.ofBijective
      (fun a ↦ ⟨mixedEmbedding K a.1, (mem_idealLattice K J).mpr ⟨a.1, a.2, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h)),
        fun y ↦ by
          obtain ⟨a, ha, hya⟩ := (mem_idealLattice K J).mp y.2
          exact ⟨⟨a, ha⟩, Subtype.ext hya⟩⟩
  have hsub : Summable (fun a : (J : Set K) ↦ ‖mixedEmbedding K a.1‖⁻¹ ^ r) :=
    e.summable_iff.mpr hlat
  have hind : Summable (fun q : K ↦
      (J : Set K).indicator (fun q : K ↦ ‖mixedEmbedding K q‖⁻¹ ^ r) q) :=
    summable_subtype_iff_indicator.mp hsub
  exact hind.comp_injective Units.val_injective

omit [NumberField K] in
private lemma mul_mixedSpaceOfRealSpace_const (r : ℝ) (v : mixedSpace K) :
    v * mixedSpaceOfRealSpace (fun _ ↦ r) = r • v := by
  ext w
  · simp [mixedSpaceOfRealSpace_apply, mul_comm]
  · simp [mixedSpaceOfRealSpace_apply, Complex.real_smul, mul_comm]

/-- **Key Uniform Summable Majorant on Bounded Sets**: for any bounded set `B ⊆ AdelicSchwartz K`
and any decay order `N : ℕ`, there exists a nonnegative summable function `M : Kˣ → ℝ` dominating
`‖f (x * radialIdele K t)‖ * t ^ N` uniformly for all `f ∈ B`, all `t ≥ 1`, and all `x : Kˣ`. -/
theorem exists_uniform_summable_majorant_radialIdele {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ M : Kˣ → ℝ, Summable M ∧ (∀ x : Kˣ, 0 ≤ M x) ∧
      ∀ f ∈ B, ∀ t : ℝ≥0ˣ, 1 ≤ ((t : ℝ≥0) : ℝ) → ∀ x : Kˣ,
        ‖f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
            (radialIdele K t : AdeleRing (𝓞 K) K))‖ ≤
          (((t : ℝ≥0) : ℝ)⁻¹ ^ N) * M x := by
  obtain ⟨I, J, hlev, hsem⟩ := hB
  obtain ⟨δ, hδ_pos, hδ⟩ := idealLattice_norm_pos_lower_bound (K := K) J
  obtain ⟨r, -, hsum_inv⟩ := summable_ideal_inv_norm_pow (K := K) J
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let k : ℕ := d * N + r
  obtain ⟨C₀, hC₀⟩ := hsem k 0
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hC (f : AdelicSchwartz K) (hf : f ∈ B) (a : FiniteAdeleRing (𝓞 K) K) :
      SchwartzMap.seminorm ℝ k 0 (f.archSlice a) ≤ C :=
    (hC₀ f hf a).trans (le_max_left _ _)
  let M : Kˣ → ℝ := fun x ↦
    (C * δ⁻¹ ^ (d * N)) *
      (J : Set K).indicator (fun q : K ↦ ‖mixedEmbedding K q‖⁻¹ ^ r) (x : K)
  refine ⟨M, hsum_inv.mul_left _, fun x ↦ ?_, fun f hf t ht x ↦ ?_⟩
  · refine mul_nonneg (by positivity) ?_
    by_cases hx : (x : K) ∈ (J : Set K)
    · rw [Set.indicator_of_mem hx]; positivity
    · rw [Set.indicator_of_notMem hx]
  · have ht_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := lt_of_lt_of_le zero_lt_one ht
    have hfin_eq : (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
        (radialIdele K t : AdeleRing (𝓞 K) K)).2 =
        algebraMap K (FiniteAdeleRing (𝓞 K) K) (x : K) := by
      change (algebraMap K (AdeleRing (𝓞 K) K) (x : K)).2 *
        (radialIdele K t : AdeleRing (𝓞 K) K).2 = _
      rw [← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_radialIdele, Units.val_one, mul_one,
        AdeleRing.algebraMap_snd_def]
    by_cases hxJ : (x : K) ∈ (J : Set K)
    · let s : ℝ := ((t : ℝ≥0) : ℝ) ^ ((d : ℝ)⁻¹)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
      have hs_ge_one : 1 ≤ s := Real.one_le_rpow ht (inv_nonneg.mpr hd_real_pos.le)
      have hinf_eq : InfiniteAdeleRing.ringEquiv_mixedSpace K
          ((algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
            (radialIdele K t : AdeleRing (𝓞 K) K)).1) =
          s • mixedEmbedding K (x : K) := by
        change InfiniteAdeleRing.ringEquiv_mixedSpace K
          ((algebraMap K (AdeleRing (𝓞 K) K) (x : K)).1 *
            (radialIdele K t : AdeleRing (𝓞 K) K).1) = _
        rw [map_mul, AdeleRing.algebraMap_fst_def,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
          ringEquiv_mixedSpace_radialIdele, mul_mixedSpaceOfRealSpace_const]
      have hf_eq : f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          (radialIdele K t : AdeleRing (𝓞 K) K)) =
          f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) (x : K))
            (s • mixedEmbedding K (x : K)) := by
        rw [← hinf_eq, AdelicSchwartz.archSlice_apply, ← hfin_eq, Prod.mk.eta]
      rw [hf_eq]
      have hsemi := SchwartzMap.le_seminorm ℝ k 0
        (f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) (x : K)))
        (s • mixedEmbedding K (x : K))
      rw [norm_iteratedFDeriv_zero] at hsemi
      have hleC : ‖s • mixedEmbedding K (x : K)‖ ^ k *
          ‖f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) (x : K))
            (s • mixedEmbedding K (x : K))‖ ≤ C :=
        hsemi.trans (hC f hf _)
      have hnorm_smul : ‖s • mixedEmbedding K (x : K)‖ = s * ‖mixedEmbedding K (x : K)‖ := by
        rw [_root_.norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      have hnorm_x_pos : 0 < ‖mixedEmbedding K (x : K)‖ := lt_of_lt_of_le hδ_pos (hδ x hxJ)
      have hprod_pos : 0 < ‖s • mixedEmbedding K (x : K)‖ ^ k := by
        rw [hnorm_smul]; positivity
      have hsd : s ^ d = ((t : ℝ≥0) : ℝ) := by
        dsimp only [s]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
          inv_mul_cancel₀ hd_real_pos.ne', Real.rpow_one]
      have hsk_ge : ((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖mixedEmbedding K (x : K)‖ ^ r) ≤
          ‖s • mixedEmbedding K (x : K)‖ ^ k := by
        rw [hnorm_smul, mul_pow, pow_add, pow_add, pow_mul s d N, hsd]
        have h1 : δ ^ (d * N) ≤ ‖mixedEmbedding K (x : K)‖ ^ (d * N) :=
          pow_le_pow_left₀ hδ_pos.le (hδ x hxJ) _
        have h2 : (1 : ℝ) ≤ s ^ r := one_le_pow₀ hs_ge_one
        calc ((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖mixedEmbedding K (x : K)‖ ^ r)
            = ((t : ℝ≥0) : ℝ) ^ N * 1 *
                (δ ^ (d * N) * ‖mixedEmbedding K (x : K)‖ ^ r) := by ring
          _ ≤ ((t : ℝ≥0) : ℝ) ^ N * s ^ r *
                (‖mixedEmbedding K (x : K)‖ ^ (d * N) * ‖mixedEmbedding K (x : K)‖ ^ r) := by
              gcongr
      have hden_pos :
          0 < ((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖mixedEmbedding K (x : K)‖ ^ r) := by
        positivity
      have hbound : ‖f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) (x : K))
          (s • mixedEmbedding K (x : K))‖ ≤
          C / (((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖mixedEmbedding K (x : K)‖ ^ r)) := by
        rw [le_div_iff₀ hden_pos]
        calc ‖f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) (x : K))
              (s • mixedEmbedding K (x : K))‖ *
              (((t : ℝ≥0) : ℝ) ^ N * (δ ^ (d * N) * ‖mixedEmbedding K (x : K)‖ ^ r))
            ≤ ‖f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) (x : K))
                (s • mixedEmbedding K (x : K))‖ * ‖s • mixedEmbedding K (x : K)‖ ^ k :=
              mul_le_mul_of_nonneg_left hsk_ge (norm_nonneg _)
          _ = ‖s • mixedEmbedding K (x : K)‖ ^ k *
              ‖f.archSlice (algebraMap K (FiniteAdeleRing (𝓞 K) K) (x : K))
                (s • mixedEmbedding K (x : K))‖ := mul_comm _ _
          _ ≤ C := hleC
      refine hbound.trans_eq ?_
      dsimp only [M]
      rw [Set.indicator_of_mem hxJ, div_eq_mul_inv, mul_inv, mul_inv, inv_pow, inv_pow, inv_pow]
      ring
    · have hnot : (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          (radialIdele K t : AdeleRing (𝓞 K) K)).2 ∉ finiteIdealSubgroup K J := by
        rw [hfin_eq, algebraMap_mem_finiteIdealSubgroup_iff]
        exact hxJ
      rw [(hlev f hf).2.1 _ hnot, norm_zero]
      dsimp only [M]
      rw [Set.indicator_of_notMem hxJ, mul_zero, mul_zero]

/-- **Uniform Summable Majorant on Compact Families of Ideles**: for any bounded set
`B ⊆ AdelicSchwartz K` and any compact set `W ⊆ IdeleGroup (𝓞 K) K`, there exists a nonnegative
summable function `M : Kˣ → ℝ` dominating `‖f (x * g)‖` for all `f ∈ B`, `g ∈ W`, and `x : Kˣ`. -/
theorem exists_uniform_summable_majorant_of_isCompact {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) {W : Set (IdeleGroup (𝓞 K) K)} (hW : IsCompact W) :
    ∃ M : Kˣ → ℝ, Summable M ∧ (∀ x : Kˣ, 0 ≤ M x) ∧
      ∀ f ∈ B, ∀ g ∈ W, ∀ x : Kˣ,
        ‖f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K))‖ ≤ M x := by
  have hB' := AdelicSchwartz.isBounded_image_mulAction_of_isCompact hW hB
  obtain ⟨M, hMsum, hMnn, hMle⟩ := exists_uniform_summable_majorant_radialIdele hB' 0
  refine ⟨M, hMsum, hMnn, fun f hf g hg x ↦ ?_⟩
  have h := hMle (f.mulAction g) ⟨(g, f), ⟨hg, hf⟩, rfl⟩ 1 (by simp) x
  simpa [AdelicSchwartz.mulAction_apply] using h

variable (K) in
/-- **Compact Norm-One Lifting Lemma**: there exists a compact subset `W ⊆ IdeleGroup (𝓞 K) K`
such that every idele class `c : IdeleClassGroup (𝓞 K) K` admits a representative
`w * radialIdele K (ideleClassNorm c)` with `w ∈ W` and `ideleNorm w = 1`. -/
theorem exists_isCompact_lift_normOne :
    ∃ W : Set (IdeleGroup (𝓞 K) K), IsCompact W ∧
      ∀ c : IdeleClassGroup (𝓞 K) K, ∃ w ∈ W, ideleNorm w = 1 ∧
        c = ((w * radialIdele K (ideleClassNorm c) : IdeleGroup (𝓞 K) K) :
          IdeleClassGroup (𝓞 K) K) := by
  obtain ⟨W₁, hW₁, hsub⟩ := exists_isCompact_superset_torsionFundSet K
  refine ⟨Subtype.val '' W₁, hW₁.image continuous_subtype_val, fun c ↦ ?_⟩
  let t : ℝ≥0ˣ := ideleClassNorm c
  let rt : IdeleClassGroup (𝓞 K) K := (radialIdele K t : IdeleClassGroup (𝓞 K) K)
  have hc1_mem : c * rt⁻¹ ∈ IdeleClassGroup.normOne K := by
    rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv]
    change ideleClassNorm c * (ideleClassNorm (radialIdele K t : IdeleClassGroup (𝓞 K) K))⁻¹ = 1
    rw [ideleClassNorm_mk, ideleNorm_radialIdele, mul_inv_cancel]
  obtain ⟨y, hy⟩ := normOneProj_surjective K ⟨c * rt⁻¹, hc1_mem⟩
  have hcard : Nat.card {x : Kˣ | principalToNormOne K x * y ∈ torsionFundSet K} =
      NumberField.Units.torsionOrder K := natCard_orbitHits_torsionFundSet K y
  have hne : {x : Kˣ | principalToNormOne K x * y ∈ torsionFundSet K}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : Nat.card {x : Kˣ | principalToNormOne K x * y ∈ torsionFundSet K} = 0 := by
      rw [hemp]; simp
    exact NumberField.Units.torsionOrder_ne_zero K (hcard.symm.trans h0)
  obtain ⟨x, hx⟩ := hne
  let w : IdeleNormOne K := principalToNormOne K x * y
  have hwW : w.1 ∈ Subtype.val '' W₁ := ⟨w, hsub hx, rfl⟩
  have hmk : ((w.1 : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) = c * rt⁻¹ := by
    have hp : normOneProj K w = normOneProj K y := by
      change normOneProj K (principalToNormOne K x * y) = _
      rw [map_mul]
      have h1 : normOneProj K (principalToNormOne K x) = 1 := by
        apply Subtype.ext
        rw [coe_normOneProj, coe_principalToNormOne, OneMemClass.coe_one,
          QuotientGroup.eq_one_iff]
        exact ⟨x, rfl⟩
      rw [h1, one_mul]
    have hval := congrArg Subtype.val (hp.trans hy)
    simpa [coe_normOneProj] using hval
  refine ⟨w.1, hwW, w.2, ?_⟩
  rw [QuotientGroup.mk_mul, hmk]
  change c = c * rt⁻¹ * rt
  rw [mul_assoc, inv_mul_cancel, mul_one]

end Majorants

/-! ### 3. Continuity on Ideles and Idele Classes -/

section Continuity

/-- **Continuity on `IdeleGroup (𝓞 K) K`**: for every `f : AdelicSchwartz K`,
`adelicThetaIdele f` is continuous on the idele group. -/
theorem continuous_adelicThetaIdele (f : AdelicSchwartz K) :
    Continuous (adelicThetaIdele f) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨M, hMsum, -, hMle⟩ := exists_uniform_summable_majorant_of_isCompact
    (AdelicSchwartz.isBounded_singleton f) hW_comp
  have hcontOn : ContinuousOn (adelicThetaIdele f) W := by
    refine continuousOn_tsum (fun x ↦ ?_) hMsum (fun x g hg ↦ hMle f rfl g hg x)
    exact (f.continuous.comp (continuous_const.mul Units.continuous_val)).continuousOn
  exact hcontOn.continuousAt hW_nhds

/-- **Continuity on `IdeleClassGroup (𝓞 K) K`**: for every `f : AdelicSchwartz K`,
`adelicTheta f` is continuous on the idele class group. -/
theorem continuous_adelicTheta (f : AdelicSchwartz K) :
    Continuous (adelicTheta f) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_adelicThetaIdele f)

end Continuity

/-! ### 4. Uniform Decay and Asymptotics -/

section Estimates

/-- **Uniform Rapid Decay as `‖c‖ → +∞`**: on any bounded subset `B ⊆ AdelicSchwartz K`,
for every `N : ℕ` there exists `C > 0` such that `‖adelicTheta f c‖ ≤ C * ‖c‖ ^ (-N)` for all
`f ∈ B` and all `c` with `‖c‖ ≥ 1`. -/
theorem exists_uniform_norm_adelicTheta_le_of_one_le {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖adelicTheta f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨W, hW_comp, hW_lift⟩ := exists_isCompact_lift_normOne K
  have hB' := AdelicSchwartz.isBounded_image_mulAction_of_isCompact hW_comp hB
  obtain ⟨M, hMsum, hMnn, hMle⟩ := exists_uniform_summable_majorant_radialIdele hB' N
  let C : ℝ := (∑' x : Kˣ, M x) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑' x : Kˣ, M x := tsum_nonneg hMnn
    linarith
  refine ⟨C, hC_pos, fun f hf c hc ↦ ?_⟩
  obtain ⟨w, hwW, -, hce⟩ := hW_lift c
  have htheta : adelicTheta f c = adelicThetaIdele (f.mulAction w)
      (radialIdele K (ideleClassNorm c)) := by
    conv_lhs => rw [hce]
    rw [adelicTheta_mk, adelicThetaIdele_mulAction, mul_comm]
  rw [htheta]
  have hterm (x : Kˣ) :
      ‖(f.mulAction w) (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          (radialIdele K (ideleClassNorm c) : AdeleRing (𝓞 K) K))‖ ≤
        (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ ^ N) * M x :=
    hMle (f.mulAction w) ⟨(w, f), ⟨hwW, hf⟩, rfl⟩ (ideleClassNorm c) hc x
  have hbound : ‖adelicThetaIdele (f.mulAction w) (radialIdele K (ideleClassNorm c))‖ ≤
      ∑' x : Kˣ, ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ ^ N) * M x) := by
    refine (norm_tsum_le_tsum_norm (summable_norm_adelicThetaIdele _ _)).trans ?_
    exact (summable_norm_adelicThetaIdele _ _).tsum_le_tsum hterm (hMsum.mul_left _)
  rw [tsum_mul_left] at hbound
  have hzpow : (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ ^ N) =
      ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hzpow] at hbound
  have hpos : 0 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) :=
    zpow_nonneg (coe_ideleClassNorm_pos c).le _
  calc ‖adelicThetaIdele (f.mulAction w) (radialIdele K (ideleClassNorm c))‖
      ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) * ∑' x : Kˣ, M x := hbound
    _ = (∑' x : Kˣ, M x) * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := mul_comm _ _
    _ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos

/-- **Uniform Asymptotics as `‖c‖ → 0`**: on any bounded subset `B ⊆ AdelicSchwartz K`,
for every `N : ℕ` there exists `C > 0` such that
`‖adelicTheta f c - (‖c‖⁻¹ * adelicFourier f 0 - f 0)‖ ≤ C * ‖c‖ ^ N` for all `f ∈ B` and all `c`
with `‖c‖ ≤ 1`. -/
theorem exists_uniform_norm_adelicTheta_sub_asymptotic_le_of_le_one {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 →
        ‖adelicTheta f c -
            ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicFourier f 0 - f 0)‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
  have hBhat := isBounded_adelicFourier_image hB
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicTheta_le_of_one_le hBhat (N + 1)
  refine ⟨C, hC_pos, fun f hf c hc ↦ ?_⟩
  rw [adelicTheta_functional_eq f c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
  have hinv_eq : ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) = ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  have hinv_ge : 1 ≤ ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) := by
    rw [hinv_eq]
    exact (one_le_inv₀ hpos).mpr hc
  have hbound := hC (adelicFourier f) ⟨f, hf, rfl⟩ c⁻¹ hinv_ge
  rw [abs_of_pos hpos]
  calc ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ * ‖adelicTheta (adelicFourier f) c⁻¹‖
      ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ *
          (C * ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) ^ (-((N + 1 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
    _ = C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
        rw [hinv_eq, zpow_neg, zpow_natCast, inv_pow, inv_inv, pow_succ']
        field_simp [hpos.ne']

/-- **Rapid Decay as `‖c‖ → +∞`** (single-function version). -/
theorem exists_norm_adelicTheta_le_of_one_le (f : AdelicSchwartz K) (N : ℕ) :
    ∃ C > 0, ∀ c : IdeleClassGroup (𝓞 K) K,
      1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖adelicTheta f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_uniform_norm_adelicTheta_le_of_one_le (AdelicSchwartz.isBounded_singleton f) N
  exact ⟨C, hC_pos, fun c hc ↦ hC f rfl c hc⟩

/-- **Asymptotics as `‖c‖ → 0`** (single-function version). -/
theorem exists_norm_adelicTheta_sub_asymptotic_le_of_le_one (f : AdelicSchwartz K) (N : ℕ) :
    ∃ C > 0, ∀ c : IdeleClassGroup (𝓞 K) K,
      ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 →
        ‖adelicTheta f c -
            ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicFourier f 0 - f 0)‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicTheta_sub_asymptotic_le_of_le_one
    (AdelicSchwartz.isBounded_singleton f) N
  exact ⟨C, hC_pos, fun c hc ↦ hC f rfl c hc⟩

/-- **Uniform Exponential Decay** when `f 0 = 0` and `adelicFourier f 0 = 0` for all `f ∈ B`:
for every `N : ℕ` there exists `C > 0` such that
`‖adelicTheta f c‖ ≤ C * Real.exp (-N * |log ‖c‖|)` for all `f ∈ B` and all `c`. -/
theorem exists_uniform_norm_adelicTheta_le_exp_neg {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B)
    (hvan : ∀ f ∈ B, f 0 = 0 ∧ adelicFourier f 0 = 0) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ‖adelicTheta f c‖ ≤ C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_uniform_norm_adelicTheta_le_of_one_le hB N
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_uniform_norm_adelicTheta_sub_asymptotic_le_of_le_one hB N
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun f hf c ↦ ?_⟩
  have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
  by_cases hc : 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)
  · have hlog_nn : 0 ≤ posRealLog (ideleClassNorm c) := by
      rw [posRealLog_eq_realLog]; exact Real.log_nonneg hc
    have hexp : Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) =
        ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
      rw [abs_of_nonneg hlog_nn, posRealLog_eq_realLog, neg_mul, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hpos, zpow_neg, zpow_natCast]
    rw [hexp]
    exact (hC₁ f hf c hc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  · have hle : ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 := le_of_not_ge hc
    have hlog_np : posRealLog (ideleClassNorm c) ≤ 0 := by
      rw [posRealLog_eq_realLog]; exact Real.log_nonpos hpos.le hle
    have hexp : Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) =
        ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
      rw [abs_of_nonpos hlog_np, posRealLog_eq_realLog,
        show -(N : ℝ) * -Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) =
          (N : ℝ) * Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) by ring,
        Real.exp_nat_mul, Real.exp_log hpos]
    have h0 : adelicTheta f c -
        ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicFourier f 0 - f 0) =
        adelicTheta f c := by
      rw [(hvan f hf).1, (hvan f hf).2]; ring
    rw [hexp, ← h0]
    exact (hC₂ f hf c hle).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hpos.le _))

/-- **Exponential Decay** when `f 0 = 0` and `adelicFourier f 0 = 0`
(single-function version). -/
theorem exists_norm_adelicTheta_le_exp_neg (f : AdelicSchwartz K)
    (hf0 : f 0 = 0) (hfhat0 : adelicFourier f 0 = 0) (N : ℕ) :
    ∃ C > 0, ∀ c : IdeleClassGroup (𝓞 K) K,
      ‖adelicTheta f c‖ ≤ C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicTheta_le_exp_neg
    (AdelicSchwartz.isBounded_singleton f)
    (fun g hg ↦ by rw [Set.mem_singleton_iff.mp hg]; exact ⟨hf0, hfhat0⟩) N
  exact ⟨C, hC_pos, fun c ↦ hC f rfl c⟩

end Estimates

/-! ### 5. Differentiation Along One-Parameter Subgroups -/

section Differentiation

/-- **Differentiation on `IdeleGroup (𝓞 K) K` along a continuous one-parameter subgroup**:
the derivative of `t ↦ adelicThetaIdele f (g * γ (exp t))` at `u` equals
`adelicThetaIdele (oneParamDeriv γ f) (g * γ (exp u))`. -/
theorem hasDerivAt_adelicThetaIdele_oneParamSubgroup (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (g : IdeleGroup (𝓞 K) K) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ adelicThetaIdele f (g * γ (posRealExp t)))
      (adelicThetaIdele (oneParamDeriv γ f) (g * γ (posRealExp u))) u := by
  let s : Set ℝ := Metric.ball u 1
  let Kset : Set ℝ := Metric.closedBall u 1
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_preconn : IsPreconnected s := (convex_ball u 1).isPreconnected
  have hu_mem : u ∈ s := Metric.mem_ball_self zero_lt_one
  let W : Set (IdeleGroup (𝓞 K) K) := (fun t : ℝ ↦ g * γ (posRealExp t)) '' Kset
  have hW_comp : IsCompact W :=
    (isCompact_closedBall u 1).image
      (continuous_const.mul (γ.continuous.comp continuous_posRealExp))
  obtain ⟨M, hMsum, -, hMle⟩ := exists_uniform_summable_majorant_of_isCompact
    (AdelicSchwartz.isBounded_singleton (oneParamDeriv γ f)) hW_comp
  have hterm (x : Kˣ) (t : ℝ) (_ht : t ∈ s) :
      HasDerivAt
        (fun τ : ℝ ↦ f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          ((g * γ (posRealExp τ) : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)))
        (oneParamDeriv γ f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          ((g * γ (posRealExp t) : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))) t := by
    have hfun :
        (fun τ : ℝ ↦ f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          ((g * γ (posRealExp τ) : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))) =
        (fun τ : ℝ ↦ f ((γ (posRealExp τ) : AdeleRing (𝓞 K) K) *
          (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K)))) := by
      ext τ
      rw [Units.val_mul]
      congr 1
      ring
    rw [hfun]
    have harg : (γ (posRealExp t) : AdeleRing (𝓞 K) K) *
        (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K)) =
        algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          ((g * γ (posRealExp t) : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) := by
      rw [Units.val_mul]
      ring
    rw [← harg]
    exact hasDerivAt_comp_oneParamSubgroup γ f _ t
  have hbound (x : Kˣ) (t : ℝ) (ht : t ∈ s) :
      ‖oneParamDeriv γ f (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
        ((g * γ (posRealExp t) : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K))‖ ≤ M x :=
    hMle (oneParamDeriv γ f) rfl (g * γ (posRealExp t))
      ⟨t, Metric.ball_subset_closedBall ht, rfl⟩ x
  exact hasDerivAt_tsum_of_isPreconnected hMsum hs_open hs_preconn hterm hbound hu_mem
    (summable_adelicThetaIdele f (g * γ (posRealExp u))) hu_mem

/-- **Differentiation on `IdeleClassGroup (𝓞 K) K` along a continuous one-parameter subgroup**. -/
theorem hasDerivAt_adelicTheta_oneParamSubgroup (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ adelicTheta f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K)))
      (adelicTheta (oneParamDeriv γ f)
        (c * (γ (posRealExp u) : IdeleClassGroup (𝓞 K) K))) u := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  have hfun :
      (fun t : ℝ ↦ adelicTheta f ((g : IdeleClassGroup (𝓞 K) K) *
        (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) =
      fun t : ℝ ↦ adelicThetaIdele f (g * γ (posRealExp t)) :=
    funext fun t ↦ by rw [← QuotientGroup.mk_mul, adelicTheta_mk]
  rw [hfun, ← QuotientGroup.mk_mul, adelicTheta_mk]
  exact hasDerivAt_adelicThetaIdele_oneParamSubgroup γ f g u

/-- Evaluating the derivative along `γ` at `t = 0`. -/
theorem deriv_adelicTheta_oneParamSubgroup_zero (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    deriv (fun t : ℝ ↦ adelicTheta f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) 0 =
      adelicTheta (oneParamDeriv γ f) c := by
  simpa [posRealExp_zero] using (hasDerivAt_adelicTheta_oneParamSubgroup γ f c 0).deriv

/-- **Iterated Derivatives Along a One-Parameter Subgroup**: the `k`-th derivative of
`t ↦ adelicTheta f (c * γ (exp t))` is `adelicTheta ((oneParamDerivLM γ ^ k) f) (c * γ (exp u))`. -/
theorem iteratedDeriv_adelicTheta_oneParamSubgroup (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) (k : ℕ) (u : ℝ) :
    iteratedDeriv k
        (fun t : ℝ ↦ adelicTheta f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) u =
      adelicTheta ((oneParamDerivLM γ ^ k) f)
        (c * (γ (posRealExp u) : IdeleClassGroup (𝓞 K) K)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun t : ℝ ↦ adelicTheta f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) =
        fun t : ℝ ↦ adelicTheta (oneParamDeriv γ f)
          (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K)) from
        funext fun t ↦ (hasDerivAt_adelicTheta_oneParamSubgroup γ f c t).deriv,
      ih (oneParamDeriv γ f), pow_succ, mul_apply_eq_comp, oneParamDerivLM_apply]

/-- **Smoothness in Archimedean Directions**: for every continuous one-parameter subgroup `γ`,
the map `t ↦ adelicTheta f (c * γ (exp t))` is `C^∞`. -/
theorem contDiff_adelicTheta_oneParamSubgroup (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ adelicTheta f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rw [show iteratedDeriv m
      (fun t : ℝ ↦ adelicTheta f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) =
      fun u : ℝ ↦ adelicTheta ((oneParamDerivLM γ ^ m) f)
        (c * (γ (posRealExp u) : IdeleClassGroup (𝓞 K) K)) from
    funext fun u ↦ iteratedDeriv_adelicTheta_oneParamSubgroup γ f c m u]
  exact fun u ↦ (hasDerivAt_adelicTheta_oneParamSubgroup γ _ c u).differentiableAt

end Differentiation

/-! ### 6. Packaged Uniform Estimates and Derivatives on Bounded Sets -/

section UniformPackaged

/-- Iterated infinitesimal derivations `oneParamDerivLM γ ^ k` preserve boundedness of sets in
`AdelicSchwartz K`. -/
theorem isBounded_oneParamDerivLM_pow_image (γ : OneParamSubgroup K) (k : ℕ)
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B) :
    AdelicSchwartz.IsBounded ((oneParamDerivLM γ ^ k) '' B) := by
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    have hcomp : ((oneParamDerivLM γ ^ (k + 1)) '' B) =
        oneParamDeriv γ '' ((oneParamDerivLM γ ^ k) '' B) := by
      ext h
      simp only [Set.mem_image, pow_succ', mul_apply_eq_comp, oneParamDerivLM_apply]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨(oneParamDerivLM γ ^ k) f, ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨f, hf, rfl⟩
    rw [hcomp]
    exact isBounded_oneParamDeriv_image γ ih

/-- **Uniform Estimates for One-Parameter Derivatives as `‖c‖ → +∞`**: for every bounded
`B ⊆ AdelicSchwartz K`, every `γ : OneParamSubgroup K`, every `k : ℕ`, and every `N : ℕ`, the
`k`-th derivative along `γ` satisfies rapid decay as `‖c‖ → +∞` uniformly for `f ∈ B`. -/
theorem exists_uniform_norm_adelicTheta_oneParamDeriv_pow_le_of_one_le
    (γ : OneParamSubgroup K) (k : ℕ) {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖adelicTheta ((oneParamDerivLM γ ^ k) f) c‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicTheta_le_of_one_le
    (isBounded_oneParamDerivLM_pow_image γ k hB) N
  exact ⟨C, hC_pos, fun f hf c hc ↦ hC _ ⟨f, hf, rfl⟩ c hc⟩

/-- **Uniform Asymptotics for One-Parameter Derivatives as `‖c‖ → 0`**: for every bounded
`B ⊆ AdelicSchwartz K`, every `γ : OneParamSubgroup K`, every `k : ℕ`, and every `N : ℕ`, the
`k`-th derivative along `γ` satisfies its asymptotic expansion as `‖c‖ → 0` uniformly on `B`. -/
theorem exists_uniform_norm_adelicTheta_oneParamDeriv_pow_sub_asymptotic_le_of_le_one
    (γ : OneParamSubgroup K) (k : ℕ) {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 →
        ‖adelicTheta ((oneParamDerivLM γ ^ k) f) c -
            ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) *
                adelicFourier ((oneParamDerivLM γ ^ k) f) 0 -
              (oneParamDerivLM γ ^ k) f 0)‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicTheta_sub_asymptotic_le_of_le_one
    (isBounded_oneParamDerivLM_pow_image γ k hB) N
  exact ⟨C, hC_pos, fun f hf c hc ↦ hC _ ⟨f, hf, rfl⟩ c hc⟩

/-- Any positive iterate `oneParamDerivLM γ ^ k` (`k ≥ 1`) vanishes at `0`. -/
theorem oneParamDerivLM_pow_apply_zero (γ : OneParamSubgroup K) (k : ℕ)
    (hk : 1 ≤ k) (f : AdelicSchwartz K) :
    (oneParamDerivLM γ ^ k) f 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ', mul_apply_eq_comp, oneParamDerivLM_apply]
  exact oneParamDeriv_apply_zero γ _

/-- Value at `0` of the global adelic Fourier transform of `(oneParamDerivLM γ ^ k) f`. -/
theorem adelicFourier_oneParamDerivLM_pow_zero (γ : OneParamSubgroup K) (k : ℕ)
    (f : AdelicSchwartz K) :
    adelicFourier ((oneParamDerivLM γ ^ k) f) 0 =
      (-(posRealLog (ideleNorm (γ (posRealExp 1))) : ℂ)) ^ k * adelicFourier f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, oneParamDerivLM_apply,
      adelicFourier_oneParamDeriv_zero, ih, pow_succ', mul_assoc]

/-- **Uniform Exponential Decay for One-Parameter Derivatives (`k ≥ 1`)**: for any bounded
`B ⊆ AdelicSchwartz K` whose elements satisfy `adelicFourier f 0 = 0`, any `γ : OneParamSubgroup K`,
any `k ≥ 1`, and any `N : ℕ`, the `k`-th derivative along `γ` decays exponentially in `|log ‖c‖|`
uniformly for `f ∈ B`. -/
theorem exists_uniform_norm_adelicTheta_oneParamDeriv_pow_le_exp_neg
    (γ : OneParamSubgroup K) {k : ℕ} (hk : 1 ≤ k) {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (hhat0 : ∀ f ∈ B, adelicFourier f 0 = 0) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ‖adelicTheta ((oneParamDerivLM γ ^ k) f) c‖ ≤
        C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) := by
  have hvan : ∀ g ∈ (oneParamDerivLM γ ^ k) '' B, g 0 = 0 ∧ adelicFourier g 0 = 0 := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨oneParamDerivLM_pow_apply_zero γ k hk f, ?_⟩
    rw [adelicFourier_oneParamDerivLM_pow_zero, hhat0 f hf, mul_zero]
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicTheta_le_exp_neg
    (isBounded_oneParamDerivLM_pow_image γ k hB) hvan N
  exact ⟨C, hC_pos, fun f hf c ↦ hC _ ⟨f, hf, rfl⟩ c⟩

/-- **Packaged Uniformity with Logarithmic Threshold `T > 0`**: for any bounded set
`B ⊆ AdelicSchwartz K` and any `N : ℕ`, there exist `C > 0` and `T > 0` such that uniformly for
all `f ∈ B`:
1. `‖adelicTheta f c‖ ≤ C * ‖c‖ ^ (-N)` whenever `posRealLog (ideleClassNorm c) > T`;
2. `‖adelicTheta f c - (‖c‖⁻¹ * adelicFourier f 0 - f 0)‖ ≤ C * ‖c‖ ^ N` whenever
   `posRealLog (ideleClassNorm c⁻¹) > T`;
3. if `f 0 = 0` and `adelicFourier f 0 = 0` for all `f ∈ B`, then
   `‖adelicTheta f c‖ ≤ C * Real.exp (-N * |posRealLog (ideleClassNorm c)|)` whenever
   `|posRealLog (ideleClassNorm c)| > T`. -/
theorem exists_uniform_estimates_threshold {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∃ T > 0,
      (∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
        T < posRealLog (ideleClassNorm c) →
          ‖adelicTheta f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ))) ∧
      (∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
        T < posRealLog (ideleClassNorm c⁻¹) →
          ‖adelicTheta f c -
              ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicFourier f 0 - f 0)‖ ≤
            C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N) ∧
      ((∀ f ∈ B, f 0 = 0 ∧ adelicFourier f 0 = 0) →
        ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
          T < |posRealLog (ideleClassNorm c)| →
            ‖adelicTheta f c‖ ≤
              C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_uniform_norm_adelicTheta_le_of_one_le hB N
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_uniform_norm_adelicTheta_sub_asymptotic_le_of_le_one hB N
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, 1, zero_lt_one, ?_, ?_, ?_⟩
  · intro f hf c hT
    have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
    have hc : 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) := by
      have hlog : 0 ≤ Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) := by
        rw [← posRealLog_eq_realLog]; linarith
      rw [← Real.exp_log hpos]
      exact Real.one_le_exp hlog
    exact (hC₁ f hf c hc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  · intro f hf c hT
    have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
    have hc : ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 := by
      have hlog : Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 0 := by
        have h1 : posRealLog (ideleClassNorm c⁻¹) = -posRealLog (ideleClassNorm c) := by
          rw [map_inv, posRealLog_inv]
        rw [← posRealLog_eq_realLog]
        linarith
      rw [← Real.exp_log hpos]
      exact Real.exp_le_one_iff.mpr hlog
    exact (hC₂ f hf c hc).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hpos.le _))
  · intro hvan f hf c _
    have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
    by_cases hc : 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)
    · have hlog_nn : 0 ≤ posRealLog (ideleClassNorm c) := by
        rw [posRealLog_eq_realLog]; exact Real.log_nonneg hc
      have hexp : Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) =
          ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
        rw [abs_of_nonneg hlog_nn, posRealLog_eq_realLog, neg_mul, Real.exp_neg, Real.exp_nat_mul,
          Real.exp_log hpos, zpow_neg, zpow_natCast]
      rw [hexp]
      exact (hC₁ f hf c hc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
    · have hle : ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 := le_of_not_ge hc
      have hlog_np : posRealLog (ideleClassNorm c) ≤ 0 := by
        rw [posRealLog_eq_realLog]; exact Real.log_nonpos hpos.le hle
      have hexp : Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) =
          ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
        rw [abs_of_nonpos hlog_np, posRealLog_eq_realLog,
          show -(N : ℝ) * -Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) =
            (N : ℝ) * Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) by ring,
          Real.exp_nat_mul, Real.exp_log hpos]
      have h0 : adelicTheta f c -
          ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicFourier f 0 - f 0) =
          adelicTheta f c := by
        rw [(hvan f hf).1, (hvan f hf).2]; ring
      rw [hexp, ← h0]
      exact (hC₂ f hf c hle).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hpos.le _))

end UniformPackaged

end NumberField.AdelicTheta.Global
