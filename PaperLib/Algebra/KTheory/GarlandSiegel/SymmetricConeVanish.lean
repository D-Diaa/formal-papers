/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.ReverseConeStokes
public import PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology

import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Degree-Two Continuous Cohomology Vanishing for Special Linear Groups

Building on `ReverseConeStokes`, `KazhdanFactorGap`, `BochnerProductCohomology`, and TauCeti
invariant orthogonal complements (under standard Lean axioms), this module proves:
1. Unconditional vanishing of continuous unitary Hilbert `2`-cocycles on `SL(N, ℝ)` and `SL(N, ℂ)`
   for `12 ≤ N` (`second_vanish_real`, `second_vanish_complex`).
2. Assembly of the factor-level vanishing packages `factor_vanish_real` and
   `factor_vanish_complex` (`HasFactorVanish (SL (Fin N) ℝ)` and
   `HasFactorVanish (SL (Fin N) ℂ)` for `12 ≤ N`), together with a ground witness
   `ground_symmetric_cone` at `N = 12`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothCocycleForm
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeGeometry
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeIntegral
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot
open PaperLib.Algebra.KTheory.GarlandSiegel.KazhdanFactorGap
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothHodgeInvert
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothKernelCocycle
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothCocycleForm
open PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeIntegral
open PaperLib.Algebra.KTheory.GarlandSiegel.GeodesicConeStokes
open PaperLib.Algebra.KTheory.GarlandSiegel.ReverseConeStokes

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SymmetricConeVanish

section VanishingHelpers

private theorem isClosed_invariants {G W : Type} [Group G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ G W) :
    IsClosed (ρ.invariants : Set W) := by
  have heq : (ρ.invariants : Set W) =
      ⋂ g : G, (fun v : W ↦ ρ g v - v) ⁻¹' ({0} : Set W) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    rfl
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_singleton.preimage ((ρ g).continuous.sub continuous_id)

private theorem symLie_val_sum {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → SymLie 𝕜 N) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, SymLie.val_add, ih]

private theorem trivial_form_two_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ V}
    (hω : ω ∈ formTwoSub (ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) V)) :
    ω = 0 := by
  let B : SymLie 𝕜 N →ₗ[ℝ] SymLie 𝕜 N →ₗ[ℝ] V :=
    { toFun := fun X ↦
        { toFun := fun Y ↦
            ∑ a, ∑ b, (inner ℝ X (symBasis 𝕜 N a) * inner ℝ Y (symBasis 𝕜 N b)) • ω (a, b)
          map_add' := fun Y₁ Y₂ ↦ by
            simp_rw [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r Y ↦ by
            simp_rw [inner_smul_left, RCLike.conj_to_real, mul_left_comm, mul_smul,
              ← Finset.smul_sum]
            rfl }
      map_add' := fun X₁ X₂ ↦ by
        ext Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left, add_mul,
          add_smul, Finset.sum_add_distrib]
      map_smul' := fun r X ↦ by
        ext Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          inner_smul_left, RCLike.conj_to_real, mul_assoc, mul_smul, ← Finset.smul_sum] }
  have halt : ∀ X : SymLie 𝕜 N, B X X = 0 := fun X ↦ by
    have hneg : B X X = -B X X := by
      change (∑ a, ∑ b, (inner ℝ X (symBasis 𝕜 N a) * inner ℝ X (symBasis 𝕜 N b)) • ω (a, b)) =
        -(∑ a, ∑ b, (inner ℝ X (symBasis 𝕜 N a) * inner ℝ X (symBasis 𝕜 N b)) • ω (a, b))
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      conv_lhs => rw [hω.1 a b, smul_neg, mul_comm]
    have h2 : (2 : ℝ) • B X X = 0 := by
      rw [two_smul]
      conv_lhs =>
        rhs
        rw [hneg]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hinv : ∀ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
      (X Y : SymLie 𝕜 N), B (conjSym k hk X) (conjSym k hk Y) = B X Y := fun k hk X Y ↦ by
    have hcoord : ∀ (Z : SymLie 𝕜 N) (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
        inner ℝ (conjSym k hk Z) (symBasis 𝕜 N a) =
          ∑ p, inner ℝ Z (symBasis 𝕜 N p) * conjMat k hk p a := fun Z a ↦ by
      have hZ : Z = ∑ p, inner ℝ Z (symBasis 𝕜 N p) • symBasis 𝕜 N p := by
        have hs := (symBasis 𝕜 N).sum_repr' Z
        conv_lhs => rw [← hs]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [real_inner_comm]
      have hc_lin : conjSym k hk (∑ p, inner ℝ Z (symBasis 𝕜 N p) • symBasis 𝕜 N p) =
          ∑ p, inner ℝ Z (symBasis 𝕜 N p) • conjSym k hk (symBasis 𝕜 N p) := by
        apply SymLie.ext
        rw [conjSym_val, symLie_val_sum, symLie_val_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [SymLie.val_smul, SymLie.val_smul, conjSym_val, Matrix.mul_smul, Matrix.smul_mul]
      conv_lhs => rw [hZ, hc_lin]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [real_inner_smul_left, conj_mat_def]
    symm
    change (∑ p, ∑ q, (inner ℝ X (symBasis 𝕜 N p) * inner ℝ Y (symBasis 𝕜 N q)) • ω (p, q)) =
      ∑ a, ∑ b, (inner ℝ (conjSym k hk X) (symBasis 𝕜 N a) *
        inner ℝ (conjSym k hk Y) (symBasis 𝕜 N b)) • ω (a, b)
    have hstep1 : ∑ p, ∑ q, (inner ℝ X (symBasis 𝕜 N p) * inner ℝ Y (symBasis 𝕜 N q)) • ω (p, q) =
        ∑ p, ∑ q, ∑ a, ∑ b, ((inner ℝ X (symBasis 𝕜 N p) * conjMat k hk p a) *
          (inner ℝ Y (symBasis 𝕜 N q) * conjMat k hk q b)) • ω (a, b) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have heq := hω.2 k hk p q
      change ω (p, q) = ∑ a, ∑ b, (conjMat k hk p a * conjMat k hk q b) • ω (a, b) at heq
      rw [heq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    have hstep2 : ∑ a, ∑ b, (inner ℝ (conjSym k hk X) (symBasis 𝕜 N a) *
          inner ℝ (conjSym k hk Y) (symBasis 𝕜 N b)) • ω (a, b) =
        ∑ a, ∑ b, ∑ p, ∑ q, ((inner ℝ X (symBasis 𝕜 N p) * conjMat k hk p a) *
          (inner ℝ Y (symBasis 𝕜 N q) * conjMat k hk q b)) • ω (a, b) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hcoord X a, hcoord Y b, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_smul]
    rw [hstep1, hstep2]
    calc ∑ p, ∑ q, ∑ a, ∑ b, ((inner ℝ X (symBasis 𝕜 N p) * conjMat k hk p a) *
            (inner ℝ Y (symBasis 𝕜 N q) * conjMat k hk q b)) • ω (a, b)
        = ∑ p, ∑ a, ∑ q, ∑ b, ((inner ℝ X (symBasis 𝕜 N p) * conjMat k hk p a) *
            (inner ℝ Y (symBasis 𝕜 N q) * conjMat k hk q b)) • ω (a, b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ p, ∑ q, ∑ b, ((inner ℝ X (symBasis 𝕜 N p) * conjMat k hk p a) *
            (inner ℝ Y (symBasis 𝕜 N q) * conjMat k hk q b)) • ω (a, b) := Finset.sum_comm
      _ = ∑ a, ∑ p, ∑ b, ∑ q, ((inner ℝ X (symBasis 𝕜 N p) * conjMat k hk p a) *
            (inner ℝ Y (symBasis 𝕜 N q) * conjMat k hk q b)) • ω (a, b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ p, ∑ q, ((inner ℝ X (symBasis 𝕜 N p) * conjMat k hk p a) *
            (inner ℝ Y (symBasis 𝕜 N q) * conjMat k hk q b)) • ω (a, b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  ext ⟨a, b⟩
  have hzero := inv_alt_zero hN B halt hinv (symBasis 𝕜 N a) (symBasis 𝕜 N b)
  have heval : B (symBasis 𝕜 N a) (symBasis 𝕜 N b) = ω (a, b) := by
    change ∑ p, ∑ q, (inner ℝ (symBasis 𝕜 N a) (symBasis 𝕜 N p) *
        inner ℝ (symBasis 𝕜 N b) (symBasis 𝕜 N q)) • ω (p, q) = ω (a, b)
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [orthonormal_iff_ite.mp (symBasis 𝕜 N).orthonormal, ↓reduceIte, mul_one, one_smul]
      · intro q _ hqb
        simp only [orthonormal_iff_ite.mp (symBasis 𝕜 N).orthonormal, Ne.symm hqb, ↓reduceIte,
          mul_zero, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro p _ hpa
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp only [orthonormal_iff_ite.mp (symBasis 𝕜 N).orthonormal, Ne.symm hpa, ↓reduceIte,
        zero_mul, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← heval, hzero]
  rfl

private theorem prim_of_hom_cobdry {G W : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ G W} {γ : G × G → W} {F : G × G → W}
    (hF_cont : Continuous F) (hF_equiv : ∀ g a b, F (g * a, g * b) = ρ g (F (a, b)))
    (hF_cob : ∀ x y z, homCocycle ρ γ x y z = homCobdry F x y z) :
    ∃ Φ : G → W, Continuous Φ ∧ ∀ g h : G, γ (g, h) = repCobdry ρ Φ (g, h) := by
  refine ⟨fun g ↦ F (1, g), hF_cont.comp ((continuous_const (y := (1 : G))).prodMk continuous_id),
    fun g h ↦ ?_⟩
  have hc := hF_cob 1 g (g * h)
  rw [homCocycle_apply, homCobdry_apply] at hc
  rw [repCobdry_apply]
  have h1 : (1 : G)⁻¹ * g = g := by rw [inv_one, one_mul]
  have h2 : g⁻¹ * (g * h) = h := inv_mul_cancel_left g h
  rw [rep_one_apply, h1, h2] at hc
  have heq : F (g, g * h) = ρ g (F (1, h)) := by
    have he := hF_equiv g 1 h
    rwa [mul_one] at he
  rw [heq] at hc
  exact hc

private theorem second_vanish_core {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hHodge : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
      [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
      (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
      {π : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) V},
      π.IsUnitary → π.IsJointlyContinuous → π.invariants = ⊥ →
      ∀ {ω : PiLp 2 fun _ :
        Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ V},
      ω ∈ formTwoSub π → IsDiffTwo π ω → extTwo π ω = 0 →
      ∃ (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ V)
        (ηs : ℕ → PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ V),
        η ∈ formOneSub π ∧ (∀ n, ηs n ∈ formOneSub π ∧ IsGardingOne μ π (ηs n)) ∧
        Tendsto ηs atTop (𝓝 η) ∧ Tendsto (fun n ↦ extOne π (ηs n)) atTop (𝓝 ω))
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) :
    ∃ Φ : Matrix.SpecialLinearGroup (Fin N) 𝕜 → W, Continuous Φ ∧
      ∀ g h : Matrix.SpecialLinearGroup (Fin N) 𝕜, γ (g, h) = repCobdry ρ Φ (g, h) := by
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜) := borel _
  have _ : BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜) := ⟨rfl⟩
  let μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜) := Measure.haar
  let I : Submodule ℝ W := ρ.invariants
  have hI_closed : IsClosed (I : Set W) := isClosed_invariants ρ
  have _ : CompleteSpace ↥I := hI_closed.completeSpace_coe
  have _ : CompleteSpace ↥Iᗮ := I.isClosed_orthogonal.completeSpace_coe
  have hI_inv : ∀ (g : Matrix.SpecialLinearGroup (Fin N) 𝕜), ∀ v ∈ I, ρ g v ∈ I :=
    fun g v hv ↦ by
      rw [hv g]
      exact hv
  let P : W →L[ℝ] W := I.starProjection
  have hP_comm : ∀ g v, P (ρ g v) = ρ g (P v) :=
    fun g v ↦ hunit.starProjection_apply_comm hI_inv g v
  let ρI : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) ↥I :=
    ContRepresentation.trivial ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) ↥I
  have hscI : ρI.IsJointlyContinuous := ContRepresentation.isJointlyContinuous_trivial
  let γI : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → ↥I :=
    fun p ↦ ⟨P (γ p), I.starProjection_apply_mem (γ p)⟩
  have hγI_cont : Continuous γI := continuous_induced_rng.mpr (P.continuous.comp hγ_cont)
  have hγI_coc : IsRepCocycle ρI γI := fun g₁ g₂ g₃ ↦ by
    apply Subtype.ext
    change P (γ (g₂, g₃)) - P (γ (g₁ * g₂, g₃)) + P (γ (g₁, g₂ * g₃)) - P (γ (g₁, g₂)) = 0
    have hfix : ρ g₁ (P (γ (g₂, g₃))) = P (γ (g₂, g₃)) := (I.starProjection_apply_mem _) g₁
    have hcoc := congrArg P (hγ_coc g₁ g₂ g₃)
    rw [map_sub, map_add, map_sub, map_zero, hP_comm, hfix] at hcoc
    exact hcoc
  let ρ0 : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) ↥Iᗮ :=
    hunit.invariantsOrthogonal
  have hunit0 : ρ0.IsUnitary := hunit.isUnitary_invariantsOrthogonal
  have hsc0 : ρ0.IsJointlyContinuous := by
    rw [ContRepresentation.isJointlyContinuous_iff]
    refine continuous_induced_rng.mpr ?_
    have hfun : (Subtype.val ∘ fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × ↥Iᗮ ↦ ρ0 p.1 p.2) =
        fun p ↦ ρ p.1 p.2.1 := funext fun p ↦ hunit.coe_invariantsOrthogonal_apply p.1 p.2
    rw [hfun]
    exact hsc.continuous_comp continuous_fst (continuous_subtype_val.comp continuous_snd)
  let γ0 : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → ↥Iᗮ :=
    fun p ↦ ⟨γ p - P (γ p), I.sub_starProjection_mem_orthogonal (γ p)⟩
  have hγ0_cont : Continuous γ0 :=
    continuous_induced_rng.mpr (hγ_cont.sub (P.continuous.comp hγ_cont))
  have hγ0_coc : IsRepCocycle ρ0 γ0 := fun g₁ g₂ g₃ ↦ by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_zero]
    dsimp only [ρ0]
    rw [hunit.coe_invariantsOrthogonal_apply]
    change ρ g₁ (γ (g₂, g₃) - P (γ (g₂, g₃))) - (γ (g₁ * g₂, g₃) - P (γ (g₁ * g₂, g₃))) +
      (γ (g₁, g₂ * g₃) - P (γ (g₁, g₂ * g₃))) - (γ (g₁, g₂) - P (γ (g₁, g₂))) = 0
    rw [map_sub, ← hP_comm]
    have h1 := hγ_coc g₁ g₂ g₃
    have h2 := congrArg P h1
    rw [map_sub, map_add, map_sub, map_zero] at h2
    calc ρ g₁ (γ (g₂, g₃)) - P (ρ g₁ (γ (g₂, g₃))) - (γ (g₁ * g₂, g₃) - P (γ (g₁ * g₂, g₃))) +
          (γ (g₁, g₂ * g₃) - P (γ (g₁, g₂ * g₃))) - (γ (g₁, g₂) - P (γ (g₁, g₂)))
        = (ρ g₁ (γ (g₂, g₃)) - γ (g₁ * g₂, g₃) + γ (g₁, g₂ * g₃) - γ (g₁, g₂)) -
          (P (ρ g₁ (γ (g₂, g₃))) - P (γ (g₁ * g₂, g₃)) + P (γ (g₁, g₂ * g₃)) - P (γ (g₁, g₂))) :=
          by abel
      _ = 0 := by rw [h1, h2, sub_self]
  have hΦI : ∃ ΦI : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ↥I, Continuous ΦI ∧
      ∀ g h, γI (g, h) = repCobdry ρI ΦI (g, h) := by
    have hform0 : cocycleForm μ ρI γI = 0 :=
      trivial_form_two_zero hN (cocycleForm_mem μ hscI hγI_cont hγI_coc)
    let FI := fun p ↦ -coneEdge μ ρI γI p - smoothHomotopy μ ρI γI p
    refine prim_of_hom_cobdry (F := FI)
      ((cone_edge_cont μ hscI hγI_cont).neg.sub (smoothHomotopy_cont μ hscI hγI_cont))
      (fun g a b ↦ by
        dsimp only [FI]
        rw [cone_edge_equiv μ hscI hγI_cont, smoothHomotopy_equiv μ hscI hγI_cont, map_sub,
          map_neg])
      (fun x y z ↦ ?_)
    have hfwd := forward_cone_stokes μ hscI hγI_cont hγI_coc x y z
    rw [hform0, cone_form_zero] at hfwd
    have hcoh := smooth_cohom μ hscI hγI_cont hγI_coc x y z
    have hsm : smoothCocycle μ ρI γI x y z = -homCobdry (coneEdge μ ρI γI) x y z :=
      eq_neg_of_add_eq_zero_left hfwd
    rw [hsm] at hcoh
    rw [homCobdry_apply, homCobdry_apply] at hcoh
    rw [homCobdry_apply]
    dsimp only [FI]
    calc homCocycle ρI γI x y z
        = (-(coneEdge μ ρI γI (y, z) - coneEdge μ ρI γI (x, z) +
            coneEdge μ ρI γI (x, y))) -
          ((-(coneEdge μ ρI γI (y, z) - coneEdge μ ρI γI (x, z) +
            coneEdge μ ρI γI (x, y))) - homCocycle ρI γI x y z) := by abel
      _ = (-coneEdge μ ρI γI (y, z) - smoothHomotopy μ ρI γI (y, z)) -
          (-coneEdge μ ρI γI (x, z) - smoothHomotopy μ ρI γI (x, z)) +
          (-coneEdge μ ρI γI (x, y) - smoothHomotopy μ ρI γI (x, y)) := by
          rw [hcoh]
          abel
  have hΦ0 : ∃ Φ0 : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ↥Iᗮ, Continuous Φ0 ∧
      ∀ g h, γ0 (g, h) = repCobdry ρ0 Φ0 (g, h) := by
    obtain ⟨η, ηs, _, hηs_mem, hη_tend, hd_tend⟩ := hHodge ↥Iᗮ μ hunit0 hsc0
      hunit.invariants_invariantsOrthogonal
      (cocycleForm_mem μ hsc0 hγ0_cont hγ0_coc)
      (cocycleForm_diff μ hsc0 hγ0_cont hγ0_coc)
      (cocycleForm_closed μ hsc0 hγ0_cont hγ0_coc)
    have hlim : ∀ x y z, coneFormInt ρ0 (cocycleForm μ ρ0 γ0) x y z =
        homCobdry (geoLineInt ρ0 η) x y z := fun x y z ↦ by
      have h1 : Tendsto (fun n ↦ coneFormInt ρ0 (extOne ρ0 (ηs n)) x y z) atTop
          (𝓝 (coneFormInt ρ0 (cocycleForm μ ρ0 γ0) x y z)) :=
        cone_form_tendsto hunit0 hsc0 hd_tend x y z
      have h2 : Tendsto (fun n ↦ homCobdry (geoLineInt ρ0 (ηs n)) x y z) atTop
          (𝓝 (homCobdry (geoLineInt ρ0 η) x y z)) := by
        simp_rw [homCobdry_apply]
        exact ((geo_line_tendsto hunit0 hsc0 hη_tend (y, z)).sub
          (geo_line_tendsto hunit0 hsc0 hη_tend (x, z))).add
          (geo_line_tendsto hunit0 hsc0 hη_tend (x, y))
      have heq_n : (fun n ↦ coneFormInt ρ0 (extOne ρ0 (ηs n)) x y z) =
          fun n ↦ homCobdry (geoLineInt ρ0 (ηs n)) x y z :=
        funext fun n ↦ reverse_cone_stokes μ hunit0 hsc0 (hηs_mem n).1 (hηs_mem n).2 x y z
      rw [heq_n] at h1
      exact tendsto_nhds_unique h1 h2
    let F0 := fun p ↦ geoLineInt ρ0 η p - coneEdge μ ρ0 γ0 p - smoothHomotopy μ ρ0 γ0 p
    refine prim_of_hom_cobdry (F := F0)
      (((geo_line_cont hsc0 η).sub (cone_edge_cont μ hsc0 hγ0_cont)).sub
        (smoothHomotopy_cont μ hsc0 hγ0_cont))
      (fun g a b ↦ by
        dsimp only [F0]
        rw [geo_line_equiv hsc0 η, cone_edge_equiv μ hsc0 hγ0_cont,
          smoothHomotopy_equiv μ hsc0 hγ0_cont, map_sub, map_sub])
      (fun x y z ↦ ?_)
    have hfwd := forward_cone_stokes μ hsc0 hγ0_cont hγ0_coc x y z
    rw [hlim x y z] at hfwd
    have hcoh := smooth_cohom μ hsc0 hγ0_cont hγ0_coc x y z
    rw [homCobdry_apply, homCobdry_apply] at hfwd
    rw [homCobdry_apply] at hcoh ⊢
    dsimp only [F0]
    have hsm : smoothCocycle μ ρ0 γ0 x y z =
        (geoLineInt ρ0 η (y, z) - geoLineInt ρ0 η (x, z) + geoLineInt ρ0 η (x, y)) -
        (coneEdge μ ρ0 γ0 (y, z) - coneEdge μ ρ0 γ0 (x, z) + coneEdge μ ρ0 γ0 (x, y)) :=
      eq_sub_of_add_eq hfwd
    rw [hsm] at hcoh
    calc homCocycle ρ0 γ0 x y z
        = ((geoLineInt ρ0 η (y, z) - geoLineInt ρ0 η (x, z) + geoLineInt ρ0 η (x, y)) -
           (coneEdge μ ρ0 γ0 (y, z) - coneEdge μ ρ0 γ0 (x, z) + coneEdge μ ρ0 γ0 (x, y))) -
          (((geoLineInt ρ0 η (y, z) - geoLineInt ρ0 η (x, z) + geoLineInt ρ0 η (x, y)) -
            (coneEdge μ ρ0 γ0 (y, z) - coneEdge μ ρ0 γ0 (x, z) + coneEdge μ ρ0 γ0 (x, y))) -
           homCocycle ρ0 γ0 x y z) := by abel
      _ = (geoLineInt ρ0 η (y, z) - coneEdge μ ρ0 γ0 (y, z) - smoothHomotopy μ ρ0 γ0 (y, z)) -
          (geoLineInt ρ0 η (x, z) - coneEdge μ ρ0 γ0 (x, z) - smoothHomotopy μ ρ0 γ0 (x, z)) +
          (geoLineInt ρ0 η (x, y) - coneEdge μ ρ0 γ0 (x, y) - smoothHomotopy μ ρ0 γ0 (x, y)) := by
          rw [hcoh]
          abel
  obtain ⟨ΦI, hΦI_cont, hΦI_cob⟩ := hΦI
  obtain ⟨Φ0, hΦ0_cont, hΦ0_cob⟩ := hΦ0
  refine ⟨fun g ↦ (ΦI g : W) + (Φ0 g : W),
    (continuous_subtype_val.comp hΦI_cont).add (continuous_subtype_val.comp hΦ0_cont),
    fun g h ↦ ?_⟩
  have h1 := congrArg Subtype.val (hΦI_cob g h)
  have h2 := congrArg Subtype.val (hΦ0_cob g h)
  rw [repCobdry_apply] at h1 h2 ⊢
  have hfix : ρ g (ΦI h : W) = (ΦI h : W) := (ΦI h).2 g
  have hadd : γ (g, h) = (γI (g, h) : W) + (γ0 (g, h) : W) := by
    change γ (g, h) = P (γ (g, h)) + (γ (g, h) - P (γ (g, h)))
    abel
  rw [hadd, h1, h2, map_add, hfix]
  simp only [Submodule.coe_sub, Submodule.coe_add]
  dsimp only [ρ0]
  rw [hunit.coe_invariantsOrthogonal_apply]
  change (ΦI h : W) - (ΦI (g * h) : W) + (ΦI g : W) +
      (ρ g (Φ0 h : W) - (Φ0 (g * h) : W) + (Φ0 g : W)) =
    (ΦI h : W) + ρ g (Φ0 h : W) - ((ΦI (g * h) : W) + (Φ0 (g * h) : W)) +
      ((ΦI g : W) + (Φ0 g : W))
  abel

end VanishingHelpers

/-- **Degree-Two Continuous Cohomology Vanishing for `SL(N, ℝ)` (`12 ≤ N`)**
(`\label{thm:gs-scv-vanish}`). -/
theorem second_vanish_real {N : ℕ} (hN : 12 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℝ) W)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (γ : Matrix.SpecialLinearGroup (Fin N) ℝ × Matrix.SpecialLinearGroup (Fin N) ℝ → W)
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) :
    ∃ Φ : Matrix.SpecialLinearGroup (Fin N) ℝ → W, Continuous Φ ∧
      ∀ g h : Matrix.SpecialLinearGroup (Fin N) ℝ, γ (g, h) = repCobdry ρ Φ (g, h) :=
  second_vanish_core (by omega) ρ hunit hsc
    (fun _ _ _ _ _ _ μ _ _ hu hs hi _ hm hd hc ↦ hodge_prim_real hN μ hu hs hi hm hd hc)
    γ hγ_cont hγ_coc

/-- **Degree-Two Continuous Cohomology Vanishing for `SL(N, ℂ)` (`12 ≤ N`)**
(`\label{thm:gs-scv-vanish}`). -/
theorem second_vanish_complex {N : ℕ} (hN : 12 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℂ) W)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (γ : Matrix.SpecialLinearGroup (Fin N) ℂ × Matrix.SpecialLinearGroup (Fin N) ℂ → W)
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) :
    ∃ Φ : Matrix.SpecialLinearGroup (Fin N) ℂ → W, Continuous Φ ∧
      ∀ g h : Matrix.SpecialLinearGroup (Fin N) ℂ, γ (g, h) = repCobdry ρ Φ (g, h) :=
  second_vanish_core (by omega) ρ hunit hsc
    (fun _ _ _ _ _ _ μ _ _ hu hs hi _ hm hd hc ↦ hodge_prim_complex hN μ hu hs hi hm hd hc)
    γ hγ_cont hγ_coc

/-- Factor vanishing package `HasFactorVanish (SL (Fin N) ℝ)` for `12 ≤ N`
(`\label{prop:gs-scv-ground}`). -/
theorem factor_vanish_real {N : ℕ} (hN : 12 ≤ N) :
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℝ) where
  homTrivial φ g := hom_trivial_sl (by omega) φ g
  firstVanish ρ hunit hsc hinv := first_vanish_sl (by omega) ρ hunit hsc hinv
  secondVanish ρ hunit hsc γ hγ_cont hγ_coc _ :=
    second_vanish_real hN ρ hunit hsc γ hγ_cont hγ_coc

/-- Factor vanishing package `HasFactorVanish (SL (Fin N) ℂ)` for `12 ≤ N`
(`\label{prop:gs-scv-ground}`). -/
theorem factor_vanish_complex {N : ℕ} (hN : 12 ≤ N) :
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℂ) where
  homTrivial φ g := hom_trivial_sl (by omega) φ g
  firstVanish ρ hunit hsc hinv := first_vanish_sl (by omega) ρ hunit hsc hinv
  secondVanish ρ hunit hsc γ hγ_cont hγ_coc _ :=
    second_vanish_complex hN ρ hunit hsc γ hγ_cont hγ_coc

/-- Ground realization instantiating `factor_vanish_real` and `factor_vanish_complex` at `N = 12`
(`\label{prop:gs-scv-ground}`). -/
theorem ground_symmetric_cone :
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin 12) ℝ) ∧
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin 12) ℂ) :=
  ⟨factor_vanish_real le_rfl, factor_vanish_complex le_rfl⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SymmetricConeVanish
