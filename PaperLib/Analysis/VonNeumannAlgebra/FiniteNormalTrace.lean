/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.PredualExt
public import PaperLib.Analysis.VonNeumannAlgebra.TypeClasses

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.Zorn
import PaperLib.Analysis.NormedSpace.RyllNardzewski
import PaperLib.Analysis.VonNeumannAlgebra.CentralTypeDecomposition
import PaperLib.Analysis.VonNeumannAlgebra.PredualOrder
import PaperLib.Analysis.VonNeumannAlgebra.ProperlyInfiniteHalving
import PaperLib.Analysis.VonNeumannAlgebra.TypeII1

/-!
# Existence of Normal Tracial States on Finite Von Neumann Algebras

This module proves (under standard Lean axioms) the existence of a normal tracial state on every
nonzero finite concrete von Neumann algebra `M : VonNeumannAlgebra H`:
1. On every concrete Type $\mathrm{II}_1$ von Neumann algebra
   (`PaperLib.VonNeumannAlgebra.exists_normalTracialState_of_isTypeII1`), following Yeadon's
   fixed-point proof via Akemann weak compactness on $M_{*,\mathrm{sa}}$, the Ryll--Nardzewski
   fixed-point theorem on a corner $e M_0 e$, and extension to $M$ via a compatible dyadic
   matrix-unit tower.
2. On every arbitrary nonzero finite concrete von Neumann algebra
   (`PaperLib.VonNeumannAlgebra.exists_normalTracialState_of_isFinite`), via the Kadison--Ringrose
   central type decomposition into Type $\mathrm{I}_n$ ($n \ge 1$) and Type $\mathrm{II}_1$
   direct summands together with normal center-valued traces on Type $\mathrm{I}_n$ algebras.

## Main results

* `PaperLib.VonNeumannAlgebra.exists_normalTracialState_of_isTypeII1`: every concrete Type
  $\mathrm{II}_1$ von Neumann algebra admits a normal tracial state.
* `PaperLib.VonNeumannAlgebra.exists_normalTracialState_of_isFinite`: every nonzero finite
  concrete von Neumann algebra admits a normal tracial state.
## References
* F. J. Yeadon, *A new proof of the existence of a trace in a finite von Neumann algebra*,
  Bull. Amer. Math. Soc. **77** (1971), 257--260, DOI `10.1090/S0002-9904-1971-12699-X`.
* R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
  Academic Press / AMS, 1986/1997, Chapter 8, DOI `10.1090/gsm/016`.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapter V,
  DOI `10.1007/978-1-4612-6188-9`.
-/
open scoped ComplexOrder ENNReal InnerProductSpace NNReal lp
open Filter Topology TauCeti StarProjection
namespace PaperLib.VonNeumannAlgebra
open _root_.VonNeumannAlgebra
public section
universe u
section Helpers
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma isStarProjection_one {M : VonNeumannAlgebra H} : IsStarProjection (1 : M) :=
  ⟨by change (1 : M) * 1 = 1; exact one_mul 1, by change star (1 : M) = 1; exact star_one M⟩
private lemma projLe_one {M : VonNeumannAlgebra H} {p : M} : ProjLe p (1 : M) := by
  rw [projLe_iff, mul_one]
private lemma star_conj_nonneg {M : VonNeumannAlgebra H} {b x : M} (hx : 0 ≤ x) :
    0 ≤ star b * x * b := by
  simpa only [mul_assoc] using star_left_conjugate_nonneg hx b
private lemma nonneg_of_isStarProjection_cornerEmbed {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) {x : M} (hx : 0 ≤ x) :
    (0 : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) ≤
      ⟨compressOp p.1 x.1,
        compressOp_mem_cornerVonNeumannAlgebra p.2 (isStarProjection_coe hp) x.2⟩ := by
  refine Subtype.coe_le_coe.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun u ↦ ?_⟩))
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    have hx_sym : (x : H →L[ℂ] H).IsSymmetric :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hx)).isSymmetric
    change ⟪compressOp p.1 x.1 u, v⟫_ℂ = ⟪u, compressOp p.1 x.1 v⟫_ℂ
    rw [compressOp_apply, compressOp_apply, ← inner_conj_symm _ v,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_conj_symm,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hx_sym (u : H) (v : H)
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, compressOp_apply,
      ← Complex.conj_re, inner_conj_symm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).re_inner_nonneg_right (u : H)
private noncomputable def cornerProj {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p) :
    M →ₗ[ℂ] cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp) where
  toFun x := ⟨compressOp p.1 x.1,
    compressOp_mem_cornerVonNeumannAlgebra p.2 (isStarProjection_coe hp) x.2⟩
  map_add' x y := Subtype.ext (by ext u; simp [compressOp_apply])
  map_smul' c x := Subtype.ext (by ext u; simp [compressOp_apply])
private lemma cornerEmbed_cornerProj {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    (x : M) :
    cornerEmbed M p.2 (isStarProjection_coe hp) (cornerProj hp x) = p * x * p :=
  Subtype.ext (liftCornerOp_compressOp (isStarProjection_coe hp) x.1)
private lemma cornerProj_cornerEmbed {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    (y : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) :
    cornerProj hp (cornerEmbed M p.2 (isStarProjection_coe hp) y) = y :=
  Subtype.ext (compressOp_liftCornerOp p.1 y.1)
private lemma cornerProj_one {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p) :
    cornerProj hp 1 = 1 := by
  apply Subtype.ext; ext u
  change ((cornerSubspace p.1).orthogonalProjectionOnto ((1 : H →L[ℂ] H) (u : H)) : H) = (u : H)
  simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
private lemma cornerProj_mul_of_corner {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    {x y : M} (hx : p * x * p = x) (hy : p * y * p = y) :
    cornerProj hp (x * y) = cornerProj hp x * cornerProj hp y := by
  apply cornerEmbed_injective M p.2 (isStarProjection_coe hp)
  have hm : cornerEmbed M p.2 (isStarProjection_coe hp) (cornerProj hp x * cornerProj hp y) =
      cornerEmbed M p.2 (isStarProjection_coe hp) (cornerProj hp x) *
      cornerEmbed M p.2 (isStarProjection_coe hp) (cornerProj hp y) :=
    Subtype.ext (liftCornerOp_mul p.1 _ _)
  rw [hm, cornerEmbed_cornerProj, cornerEmbed_cornerProj, cornerEmbed_cornerProj, hx, hy]
  have hpx : p * x = x := by rw [← hx, ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq, hx]
  have hyp : y * p = y := by rw [← hy, mul_assoc (p * y) p p, hp.isIdempotentElem.eq, hy]
  rw [← mul_assoc p x y, hpx, mul_assoc x y p, hyp]
private lemma cornerProj_star {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p)
    (x : M) : cornerProj hp (star x) = star (cornerProj hp x) := by
  apply cornerEmbed_injective M p.2 (isStarProjection_coe hp)
  have hs : cornerEmbed M p.2 (isStarProjection_coe hp) (star (cornerProj hp x)) =
      star (cornerEmbed M p.2 (isStarProjection_coe hp) (cornerProj hp x)) :=
    Subtype.ext (liftCornerOp_star p.1 _)
  rw [hs, cornerEmbed_cornerProj, cornerEmbed_cornerProj, star_mul, star_mul,
    hp.isSelfAdjoint.star_eq, ← mul_assoc]
private lemma cornerProj_mul_of_central {M : VonNeumannAlgebra H} {z : M}
    (hz : IsCentralStarProjection z) (x y : M) :
    cornerProj hz.isStarProjection (x * y) =
      cornerProj hz.isStarProjection x * cornerProj hz.isStarProjection y := by
  apply cornerEmbed_injective M z.2 (isStarProjection_coe hz.isStarProjection)
  let ι := cornerEmbed M z.2 (isStarProjection_coe hz.isStarProjection)
  have hmul : ι (cornerProj hz.isStarProjection x * cornerProj hz.isStarProjection y) =
      ι (cornerProj hz.isStarProjection x) * ι (cornerProj hz.isStarProjection y) :=
    Subtype.ext (liftCornerOp_mul z.1 _ _)
  rw [hmul, cornerEmbed_cornerProj, cornerEmbed_cornerProj, cornerEmbed_cornerProj]
  have hzz := hz.isStarProjection.isIdempotentElem.eq
  have h1 : z * (x * y) * z = z * x * y := by
    rw [mul_assoc z (x * y) z, hz.mul_comm (x * y), ← mul_assoc, hzz, mul_assoc]
  have hzx (a : M) : z * a * z = z * a := by rw [mul_assoc, hz.mul_comm a, ← mul_assoc, hzz]
  have h2 : (z * x * z) * (z * y * z) = z * x * y := by
    rw [hzx x, hzx y, mul_assoc, ← mul_assoc x z y, hz.mul_comm x, ← mul_assoc, ← mul_assoc, hzz]
  exact h1.trans h2.symm
omit [CompleteSpace H] in
private lemma memℓp_coe_cornerSubspace {p : H →L[ℂ] H}
    (u : lp (fun _ : ℕ ↦ cornerSubspace p) 2) :
    Memℓp (fun n : ℕ ↦ ((u n : cornerSubspace p) : H)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp]; simpa [Submodule.norm_coe] using (lp.memℓp u).summable hp
private lemma memℓp_orthogonalProjectionOnto {p : H →L[ℂ] H} (u : lp (fun _ : ℕ ↦ H) 2) :
    Memℓp (fun n : ℕ ↦ (cornerSubspace p).orthogonalProjectionOnto (u n)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) ((lp.memℓp u).summable hp)
  have hnorm : ‖(cornerSubspace p).orthogonalProjectionOnto (u n)‖ ≤ ‖u n‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
    exact (Submodule.norm_starProjection_apply_le _ _).trans_eq (by simp)
  rw [show (2 : ℝ≥0∞).toReal = 2 by simp, Real.rpow_two, Real.rpow_two]
  nlinarith [norm_nonneg ((cornerSubspace p).orthogonalProjectionOnto (u n)), norm_nonneg (u n)]
private lemma exists_vrep {M : VonNeumannAlgebra H} (ω : NormalPositiveFunctional M) :
    ∃ ξ η : lp (fun _ : ℕ ↦ H) 2, ∀ x : M, ω x = ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ := by
  let f : Predual M :=
    ⟨ω.toStrongDual, funext (fun x ↦ (ω.toStrongDual_apply x).symm) ▸ ω.isUltraweakContinuous⟩
  obtain ⟨ξ, η, hrep⟩ := Predual.exists_vectorSeries_eq (M := M) f
  exact ⟨ξ, η, fun x ↦ (ω.toStrongDual_apply x).symm.trans (hrep x)⟩
private lemma isUltraweakContinuous_comp_cornerProj {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p)
    (ω : NormalPositiveFunctional (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))) :
    M.IsUltraweakContinuousFunctional (fun x : M ↦ ω (cornerProj hp x)) := by
  obtain ⟨ξ', η', hrep⟩ := exists_vrep ω
  let ξ : lp (fun _ : ℕ ↦ H) 2 := ⟨fun n ↦ (ξ' n : H), memℓp_coe_cornerSubspace ξ'⟩
  let η : lp (fun _ : ℕ ↦ H) 2 := ⟨fun n ↦ (η' n : H), memℓp_coe_cornerSubspace η'⟩
  have heq : (fun x : M ↦ ω (cornerProj hp x)) = fun x : M ↦ vectorSeriesFunctional M ξ η x := by
    ext x
    rw [vectorSeriesFunctional_apply, hrep (cornerProj hp x)]
    refine tsum_congr fun n ↦ ?_
    change ⟪η' n, compressOp p.1 x.1 (ξ' n)⟫_ℂ = ⟪(η' n : H), x.1 (ξ' n : H)⟫_ℂ
    rw [compressOp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [heq]
  exact isUltraweakContinuousFunctional_vectorSeriesFunctional M ξ η
private lemma isUltraweakContinuous_comp_cornerEmbed {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (ω : NormalPositiveFunctional M) :
    (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)).IsUltraweakContinuousFunctional
      (fun y ↦ ω (cornerEmbed M p.2 (isStarProjection_coe hp) y)) := by
  let C := cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)
  obtain ⟨ξ, η, hrep⟩ := exists_vrep ω
  let ξ' : lp (fun _ : ℕ ↦ cornerSubspace p.1) 2 :=
    ⟨fun n ↦ (cornerSubspace p.1).orthogonalProjectionOnto (ξ n), memℓp_orthogonalProjectionOnto ξ⟩
  let η' : lp (fun _ : ℕ ↦ cornerSubspace p.1) 2 :=
    ⟨fun n ↦ (cornerSubspace p.1).orthogonalProjectionOnto (η n), memℓp_orthogonalProjectionOnto η⟩
  have heq : (fun y : C ↦ ω (cornerEmbed M p.2 (isStarProjection_coe hp) y)) =
      fun y : C ↦ vectorSeriesFunctional C ξ' η' y := by
    ext y
    rw [vectorSeriesFunctional_apply, hrep (cornerEmbed M p.2 (isStarProjection_coe hp) y)]
    refine tsum_congr fun n ↦ ?_
    change ⟪η n, liftCornerOp p.1 y.1 (ξ n)⟫_ℂ =
      ⟪(cornerSubspace p.1).orthogonalProjectionOnto (η n),
        y.1 ((cornerSubspace p.1).orthogonalProjectionOnto (ξ n))⟫_ℂ
    calc ⟪(η n : H), liftCornerOp p.1 y.1 (ξ n)⟫_ℂ
        = starRingEnd ℂ
            ⟪(y.1 ((cornerSubspace p.1).orthogonalProjectionOnto (ξ n)) : H), (η n : H)⟫_ℂ := by
            rw [liftCornerOp_apply, inner_conj_symm]
      _ = starRingEnd ℂ ⟪y.1 ((cornerSubspace p.1).orthogonalProjectionOnto (ξ n)),
            (cornerSubspace p.1).orthogonalProjectionOnto (η n)⟫_ℂ := by
            rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      _ = ⟪(cornerSubspace p.1).orthogonalProjectionOnto (η n),
            y.1 ((cornerSubspace p.1).orthogonalProjectionOnto (ξ n))⟫_ℂ := inner_conj_symm _ _
  rw [heq]
  exact isUltraweakContinuousFunctional_vectorSeriesFunctional C ξ' η'
private noncomputable def normalPositiveFunctional_comp_cornerProj {M : VonNeumannAlgebra H}
    {p : M} (hp : IsStarProjection p)
    (ω : NormalPositiveFunctional (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))) :
    NormalPositiveFunctional M where
  toPositiveLinearMap := PositiveLinearMap.mk₀
    { toFun := fun x ↦ ω (cornerProj hp x)
      map_add' := fun x y ↦ by rw [map_add, ω.apply_add]
      map_smul' := fun c x ↦ by rw [map_smul, ω.apply_smul, RingHom.id_apply, smul_eq_mul] }
    fun x hx ↦ ω.apply_nonneg (nonneg_of_isStarProjection_cornerEmbed hp hx)
  isUltraweakContinuous' := isUltraweakContinuous_comp_cornerProj hp ω
private noncomputable def normalPositiveFunctional_comp_cornerEmbed {M : VonNeumannAlgebra H}
    {p : M} (hp : IsStarProjection p) (ω : NormalPositiveFunctional M) :
    NormalPositiveFunctional (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)) where
  toPositiveLinearMap := PositiveLinearMap.mk₀
    { toFun := fun y ↦ ω (cornerEmbed M p.2 (isStarProjection_coe hp) y)
      map_add' := fun y₁ y₂ ↦ by
        rw [show cornerEmbed M p.2 (isStarProjection_coe hp) (y₁ + y₂) =
          cornerEmbed M p.2 (isStarProjection_coe hp) y₁ +
          cornerEmbed M p.2 (isStarProjection_coe hp) y₂ from
          Subtype.ext (liftCornerOp_add p.1 y₁.1 y₂.1), ω.apply_add]
      map_smul' := fun c y ↦ by
        rw [show cornerEmbed M p.2 (isStarProjection_coe hp) (c • y) =
          c • cornerEmbed M p.2 (isStarProjection_coe hp) y from
          Subtype.ext (liftCornerOp_smul p.1 c y.1), ω.apply_smul, RingHom.id_apply, smul_eq_mul] }
    fun y hy ↦ ω.apply_nonneg <| Subtype.coe_le_coe.mp <|
      ContinuousLinearMap.nonneg_iff_isPositive.mpr <|
      ContinuousLinearMap.isPositive_def'.mpr ⟨by
        rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
        intro u v
        have hy_sym := (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (Subtype.coe_le_coe.mpr hy)).isSymmetric
        change ⟪liftCornerOp p.1 y.1 u, v⟫_ℂ = ⟪u, liftCornerOp p.1 y.1 v⟫_ℂ
        calc ⟪liftCornerOp p.1 y.1 u, v⟫_ℂ
            = ⟪y.1 ((cornerSubspace p.1).orthogonalProjectionOnto u),
                (cornerSubspace p.1).orthogonalProjectionOnto v⟫_ℂ := by
                rw [liftCornerOp_apply, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
          _ = ⟪(cornerSubspace p.1).orthogonalProjectionOnto u,
                y.1 ((cornerSubspace p.1).orthogonalProjectionOnto v)⟫_ℂ := hy_sym _ _
          _ = ⟪u, liftCornerOp p.1 y.1 v⟫_ℂ := by
                rw [liftCornerOp_apply, ← inner_conj_symm,
                  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_conj_symm],
        fun u ↦ by
        rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex]
        change 0 ≤ (⟪liftCornerOp p.1 y.1 u, u⟫_ℂ).re
        rw [liftCornerOp_apply, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
        exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (Subtype.coe_le_coe.mpr hy)).re_inner_nonneg_left _⟩
  isUltraweakContinuous' := isUltraweakContinuous_comp_cornerEmbed hp ω
private lemma isStarProjection_cornerEmbed_iff {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) {y : cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)} :
    IsStarProjection (cornerEmbed M p.2 (isStarProjection_coe hp) y) ↔ IsStarProjection y := by
  let ι := cornerEmbed M p.2 (isStarProjection_coe hp)
  have hinj := cornerEmbed_injective M p.2 (isStarProjection_coe hp)
  exact ⟨fun h ↦ ⟨hinj (by simpa [map_mul] using h.isIdempotentElem.eq),
      hinj (by simpa [map_star] using h.isSelfAdjoint.star_eq)⟩,
    fun h ↦ ⟨by change ι y * ι y = ι y; rw [← map_mul, h.isIdempotentElem.eq],
      by change star (ι y) = ι y; rw [← map_star, h.isSelfAdjoint.star_eq]⟩⟩
private lemma exists_maximal_orth_proj_set {M : VonNeumannAlgebra H} (P : M → Prop)
    (hP : ∀ {p : M}, P p → IsStarProjection p) :
    ∃ S : Set M, (∀ p ∈ S, P p) ∧ (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁ * p₂ = 0) ∧
      ∀ q : M, P q → (∀ p ∈ S, p * q = 0) → q ∈ S := by
  let ℱ : Set (Set M) := {S | (∀ p ∈ S, P p) ∧ (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁ * p₂ = 0)}
  obtain ⟨S, hS_max⟩ : ∃ S, Maximal (· ∈ ℱ) S :=
    zorn_subset ℱ fun ch hch hchain ↦ ⟨⋃₀ ch, ⟨fun p ⟨T, hTc, hpT⟩ ↦ (hch hTc).1 p hpT, by
      rintro p₁ ⟨T₁, hT₁c, hp₁⟩ p₂ ⟨T₂, hT₂c, hp₂⟩ hne
      rcases hchain.total hT₁c hT₂c with h12 | h21
      · exact (hch hT₂c).2 p₁ (h12 hp₁) p₂ hp₂ hne
      · exact (hch hT₁c).2 p₁ hp₁ p₂ (h21 hp₂) hne⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  refine ⟨S, hS_max.prop.1, hS_max.prop.2, fun q hq horth ↦ ?_⟩
  have hins : insert q S ∈ ℱ := ⟨fun p hp ↦ hp.elim (fun h ↦ h ▸ hq) (hS_max.prop.1 p), by
    rintro p₁ (rfl | hp₁) p₂ (rfl | hp₂) hne
    · exact absurd rfl hne
    · exact mul_eq_zero_symm_of_isStarProjection
        (hP (hS_max.prop.1 p₂ hp₂)) (hP hq) (horth p₂ hp₂)
    · exact horth p₁ hp₁
    · exact hS_max.prop.2 p₁ hp₁ p₂ hp₂ hne⟩
  exact (hS_max.eq_of_subset hins (Set.subset_insert q S)) ▸ Set.mem_insert q S
private lemma re_le_of_proj_le {M : VonNeumannAlgebra H}
    (ω φ : NormalPositiveFunctional M)
    (hr_le : ∀ r : M, IsStarProjection r → (ω r).re ≤ (φ r).re)
    {x : M} (hx : 0 ≤ x) : (ω x).re ≤ (φ x).re := by
  let C := ‖(x : H →L[ℂ] H)‖ + 1
  have hC : 0 < C := by positivity
  have hle : x ≤ (C : ℂ) • (1 : M) := by
    have hx_sa :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hx)).isSelfAdjoint
    have h2 : algebraMap ℝ (H →L[ℂ] H) ‖(x : H →L[ℂ] H)‖ ≤ algebraMap ℝ (H →L[ℂ] H) C := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_nonneg,
        ← sub_smul]
      exact smul_nonneg (by linarith) zero_le_one
    refine Subtype.coe_le_coe.mp ((hx_sa.le_algebraMap_norm_self.trans h2).trans_eq ?_)
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]; rfl
  refine ge_of_tendsto (by
      simpa using tendsto_const_nhds.add (((tendsto_const_nhds (x := C)).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).mul_const
          (φ 1).re)) (Eventually.of_forall fun M₀ ↦ ?_)
  let N := M₀ + 1
  have hN : 0 < N := Nat.succ_pos M₀
  obtain ⟨hsand_lo, hsand_hi⟩ := spectral_sandwich hx hC hle hN
  let p : ℕ → M := fun k ↦ spectralProjGt x hx ((k : ℝ) * C / N)
  have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hω_hi : (ω x).re ≤ (C / N) * (ω (p 0)).re +
      (C / N) * ∑ k ∈ Finset.Ico 1 N, (ω (p k)).re := by
    have h1 := (Complex.nonneg_iff.mp (ω.apply_nonneg (sub_nonneg.mpr hsand_hi))).1
    rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at h1
    have hsum : (∑ k ∈ Finset.range N, p k) = p 0 + ∑ k ∈ Finset.Ico 1 N, p k := by
      rw [hrange, Finset.sum_insert (by simp)]
    rw [hsum, ω.apply_add, map_sum, Complex.add_re, Complex.re_sum, mul_add] at h1
    simpa [p, mul_zero, zero_div] using h1
  have hpk_le : ∑ k ∈ Finset.Ico 1 N, (ω (p k)).re ≤ ∑ k ∈ Finset.Ico 1 N, (φ (p k)).re :=
    Finset.sum_le_sum fun k _ ↦ hr_le (p k) (isStarProjection_spectralProjGt x hx _)
  have hφ_lo : (C / N) * ∑ k ∈ Finset.Ico 1 N, (φ (p k)).re ≤ (φ x).re := by
    have h1 := (Complex.nonneg_iff.mp (φ.apply_nonneg (sub_nonneg.mpr hsand_lo))).1
    rwa [map_sub, map_smul, map_sum, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_sum, sub_nonneg] at h1
  have hCN0 : 0 ≤ C / N := by positivity
  have hp0_le : (ω (p 0)).re ≤ (φ 1).re := by
    have hp0_le1 : p 0 ≤ 1 := by
      rw [← sub_nonneg]
      exact (projLe_one.isStarProjection_sub (isStarProjection_spectralProjGt x hx _)
        isStarProjection_one).nonneg
    have h1 := (Complex.nonneg_iff.mp (φ.apply_nonneg (sub_nonneg.mpr hp0_le1))).1
    rw [map_sub, Complex.sub_re, sub_nonneg] at h1
    exact (hr_le (p 0) (isStarProjection_spectralProjGt x hx _)).trans h1
  calc (ω x).re ≤ (C / N) * (ω (p 0)).re + (C / N) * ∑ k ∈ Finset.Ico 1 N, (ω (p k)).re := hω_hi
    _ ≤ (C / N) * (φ 1).re + (C / N) * ∑ k ∈ Finset.Ico 1 N, (φ (p k)).re :=
        add_le_add (mul_le_mul_of_nonneg_left hp0_le hCN0) (mul_le_mul_of_nonneg_left hpk_le hCN0)
    _ ≤ (C / N) * (φ 1).re + (φ x).re := add_le_add le_rfl hφ_lo
    _ = (φ x).re + C / ((M₀ : ℝ) + 1) * (φ 1).re := by dsimp [N]; push_cast; ring
private lemma map_mul_comm_of_star_mul_self {M : VonNeumannAlgebra H}
    (τ : M →ₗ[ℂ] ℂ) (hss : ∀ z : M, τ (star z * z) = τ (z * star z)) (x y : M) :
    τ (x * y) = τ (y * x) := by
  let Δ : M → ℂ := fun z ↦ τ (star z * z) - τ (z * star z)
  have hΔ (z : M) : Δ z = 0 := sub_eq_zero.mpr (hss z)
  let g (a b : M) : ℂ := τ (a * b) - τ (b * a)
  have h1 : g (star x) (star y) + g y x = 0 := by
    have h0 := congrArg (· / 2) (show Δ (x + star y) - Δ (x - star y) = 0 by
      rw [hΔ, hΔ, sub_self])
    have hlin : (Δ (x + star y) - Δ (x - star y)) / 2 = g (star x) (star y) + g y x := by
      dsimp only [Δ, g]
      simp only [star_add, star_sub, star_star, add_mul, mul_add, sub_mul, mul_sub,
        map_add, map_sub]; ring
    rwa [hlin, zero_div] at h0
  have h2 : g (star x) (star y) - g y x = 0 := by
    have h0 := congrArg (· / (2 * Complex.I))
      (show Δ (x + Complex.I • star y) - Δ (x - Complex.I • star y) = 0 by rw [hΔ, hΔ, sub_self])
    have hlin : (Δ (x + Complex.I • star y) - Δ (x - Complex.I • star y)) / (2 * Complex.I) =
        g (star x) (star y) - g y x := by
      dsimp only [Δ, g]
      simp only [star_add, star_sub, star_smul, star_star, Complex.star_def, Complex.conj_I,
        neg_smul, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        map_add, map_sub, map_smul, smul_eq_mul, neg_mul, mul_neg, map_neg, sub_neg_eq_add]
      field_simp [Complex.I_ne_zero]; ring
    rwa [hlin, zero_div] at h0
  exact (sub_eq_zero.mp (by linear_combination (h1 - h2) / 2)).symm
end Helpers
section SupportCorner
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma exists_supportCorner_faithful {M : VonNeumannAlgebra H}
    (ψ₀ : NormalPositiveFunctional M) (hpos : 0 < (ψ₀ 1).re) :
    ∃ (s : M) (hs : IsStarProjection s), s ≠ 0 ∧
      ∃ ψ : NormalPositiveFunctional (cornerVonNeumannAlgebra M s.2 (isStarProjection_coe hs)),
        ψ 1 = 1 ∧
        (∀ r : cornerVonNeumannAlgebra M s.2 (isStarProjection_coe hs),
          IsStarProjection r → ψ r = 0 → r = 0) ∧
        ∀ x : cornerVonNeumannAlgebra M s.2 (isStarProjection_coe hs),
          ψ x = (((ψ₀ s).re)⁻¹ : ℂ) * ψ₀ (cornerEmbed M s.2 (isStarProjection_coe hs) x) := by
  obtain ⟨S, hS_mem, hS_orth, hS_max⟩ := exists_maximal_orth_proj_set
    (fun p : M ↦ p ≠ 0 ∧ IsStarProjection p ∧ ψ₀ p = 0) fun h ↦ h.2.1
  let p₀ := projSupFamily (Subtype.val : ↥S → M)
  have hp₀ : IsStarProjection p₀ := isStarProjection_projSupFamily _
  have hp₀_zero : ψ₀ p₀ = 0 := by
    have hsum := IsCompletelyAdditiveOnProj.hasSum ψ₀.isCompletelyAdditiveOnProj
      (Subtype.val : ↥S → M) (fun s ↦ (hS_mem s.1 s.2).2.1)
      fun s₁ s₂ hne ↦ hS_orth s₁.1 s₁.2 s₂.1 s₂.2 (fun h ↦ hne (Subtype.ext h))
    have hzero : (fun s : ↥S ↦ (ψ₀.toPositiveLinearMap s.1).re) = 0 := funext fun s ↦ by
      change (ψ₀ s.1).re = 0
      rw [(hS_mem s.1 s.2).2.2, Complex.zero_re]
    rw [hzero] at hsum
    have hre : (ψ₀ p₀).re = 0 := hsum.unique hasSum_zero
    have him : (ψ₀ p₀).im = 0 := (Complex.nonneg_iff.mp (ψ₀.apply_nonneg hp₀.nonneg)).2.symm
    exact Complex.ext hre him
  let s := 1 - p₀
  have hp₀_le : ProjLe p₀ (1 : M) := projLe_one
  have hs : IsStarProjection s := hp₀_le.isStarProjection_sub hp₀ isStarProjection_one
  have hψs_eq : ψ₀ s = ψ₀ 1 := by
    change ψ₀ (1 - p₀) = ψ₀ 1
    rw [map_sub, hp₀_zero, sub_zero]
  have hψs_pos : 0 < (ψ₀ s).re := hψs_eq ▸ hpos
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    rw [hs0, ψ₀.apply_zero, Complex.zero_re] at hψs_pos
    exact lt_irrefl 0 hψs_pos
  let c : ℝ≥0 := ⟨(ψ₀ s).re⁻¹, inv_nonneg.mpr hψs_pos.le⟩
  let ψ : NormalPositiveFunctional (cornerVonNeumannAlgebra M s.2 (isStarProjection_coe hs)) :=
    c • normalPositiveFunctional_comp_cornerEmbed hs ψ₀
  refine ⟨s, hs, hs_ne, ψ, ?_, ?_, fun x ↦ by
    rw [NormalPositiveFunctional.smul_apply]
    change (((c : ℝ≥0) : ℝ) : ℂ) * ψ₀ (cornerEmbed M s.2 (isStarProjection_coe hs) x) = _
    change (((ψ₀ s).re⁻¹ : ℝ) : ℂ) * ψ₀ (cornerEmbed M s.2 (isStarProjection_coe hs) x) = _
    rw [Complex.ofReal_inv]⟩
  · have h1 : cornerEmbed M s.2 (isStarProjection_coe hs) 1 = s :=
      Subtype.ext (liftCornerOp_one (isStarProjection_coe hs))
    change (c : ℂ) * ψ₀ (cornerEmbed M s.2 (isStarProjection_coe hs) 1) = 1
    rw [h1, ← ψ₀.coe_re_apply_of_nonneg hs.nonneg]
    change (((ψ₀ s).re⁻¹ : ℝ) : ℂ) * ((ψ₀ s).re : ℂ) = 1
    exact_mod_cast inv_mul_cancel₀ hψs_pos.ne'
  · intro r hr hψr
    let q := cornerEmbed M s.2 (isStarProjection_coe hs) r
    have hq_proj : IsStarProjection q := (isStarProjection_cornerEmbed_iff hs).mpr hr
    have hq_zero : ψ₀ q = 0 := by
      have hmul : (c : ℂ) * ψ₀ q = 0 := hψr
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hψs_pos.ne')
      exact (mul_eq_zero.mp hmul).resolve_left hc0
    have hq_le_s : ProjLe q s := by
      rw [projLe_iff]
      exact Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe hs) r.1).2
    have hq_orth : ∀ p ∈ S, p * q = 0 := fun p hpS ↦ by
      have hp_le : ProjLe p p₀ := projLe_projSupFamily (Subtype.val : ↥S → M)
        (fun t ↦ (hS_mem t.1 t.2).2.1) ⟨p, hpS⟩
      have hps : p * s = 0 := by
        change p * (1 - p₀) = 0
        rw [mul_sub, mul_one, hp_le.mul_eq, sub_self]
      rw [← hq_le_s.mul_eq_right hq_proj hs, ← mul_assoc, hps, zero_mul]
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hmem := hS_max q ⟨hq_ne, hq_proj, hq_zero⟩ hq_orth
      exact hq_ne (by simpa [hq_proj.isIdempotentElem.eq] using hq_orth q hmem)
    exact cornerEmbed_injective M s.2 (isStarProjection_coe hs) (hq0.trans (map_zero _).symm)
end SupportCorner
section YeadonCornerTrace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
@[ext] private structure ProjPair (M : Type*) where
  left : M
  right : M
private noncomputable def toSelfAdjointPredual {M : VonNeumannAlgebra H}
    (ω : NormalPositiveFunctional M) : SelfAdjointPredual M where
  toPredual := ⟨ω.toStrongDual,
    ω.isUltraweakContinuous.congr fun x ↦ (ω.toStrongDual_apply x.toElem).symm⟩
  map_star' x := by simpa [NormalPositiveFunctional.toStrongDual_apply] using ω.apply_star x
private lemma toSelfAdjointPredual_nonneg {M : VonNeumannAlgebra H}
    (ω : NormalPositiveFunctional M) : (0 : SelfAdjointPredual M) ≤ toSelfAdjointPredual ω :=
  SelfAdjointPredual.nonneg_iff.mpr fun x hx ↦ by
    simpa [toSelfAdjointPredual, NormalPositiveFunctional.toStrongDual_apply] using
      ω.re_apply_nonneg hx
private noncomputable def ofNonnegSelfAdjointPredual {M : VonNeumannAlgebra H}
    {f : SelfAdjointPredual M} (hf : (0 : SelfAdjointPredual M) ≤ f) :
    NormalPositiveFunctional M where
  toPositiveLinearMap := PositiveLinearMap.mk₀ f.toPredual.toStrongDual.toLinearMap fun x hx ↦ by
    have hx_sa : star x = x := Subtype.ext
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr hx)).isSelfAdjoint.star_eq
    have him : (f.toPredual.toStrongDual x).im = 0 := by
      have h := f.map_star' x
      rwa [hx_sa, Complex.star_def, eq_comm, Complex.conj_eq_iff_im] at h
    exact Complex.nonneg_iff.mpr ⟨SelfAdjointPredual.nonneg_iff.mp hf x hx, him.symm⟩
  isUltraweakContinuous' := f.toPredual.isUltraweakContinuous
private lemma unitaryConj_norm_le {M : VonNeumannAlgebra H} (u : unitary M) :
    ‖(u : M)‖ ≤ 1 := by
  have hsq : ‖((u : M) : H →L[ℂ] H)‖ * ‖((u : M) : H →L[ℂ] H)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self]
    rw [show star ((u : M) : H →L[ℂ] H) * ((u : M) : H →L[ℂ] H) = (1 : H →L[ℂ] H) from
      congrArg Subtype.val (Unitary.mem_iff.mp u.prop).1]
    exact ContinuousLinearMap.norm_id_le
  change ‖((u : M) : H →L[ℂ] H)‖ ≤ 1
  nlinarith [norm_nonneg ((u : M) : H →L[ℂ] H)]
private noncomputable def unitaryConjPredual {M : VonNeumannAlgebra H} (u : unitary M)
    (f : SelfAdjointPredual M) : SelfAdjointPredual M where
  toPredual :=
    { toStrongDual := LinearMap.mkContinuous
        { toFun := fun x ↦ f.toPredual.toStrongDual (star (u : M) * x * (u : M))
          map_add' := fun x y ↦ by simp [mul_add, add_mul]
          map_smul' := fun c x ↦ by simp }
        ‖f‖
        fun x ↦ by
          calc ‖f.toPredual.toStrongDual (star (u : M) * x * (u : M))‖
              ≤ ‖f‖ * ‖star (u : M) * x * (u : M)‖ := f.toPredual.toStrongDual.le_opNorm _
            _ ≤ ‖f‖ * (‖star (u : M) * x‖ * ‖(u : M)‖) :=
                mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg f)
            _ ≤ ‖f‖ * (‖star (u : M)‖ * ‖x‖ * ‖(u : M)‖) := by
                gcongr; exact norm_mul_le _ _
            _ ≤ ‖f‖ * (1 * ‖x‖ * 1) := by
                gcongr
                · rw [norm_star]; exact unitaryConj_norm_le u
                · exact unitaryConj_norm_le u
            _ = ‖f‖ * ‖x‖ := by ring
      isUltraweakContinuous := by
        let conjOp := (continuous_mul_const (Ultraweak.ofElem (u : M))).comp
          (continuous_const_mul (Ultraweak.ofElem (star (u : M))))
        exact (f.toPredual.isUltraweakContinuous.comp conjOp).congr fun x ↦ by
          change f.toPredual.toStrongDual
            ((Ultraweak.ofElem (star (u : M)) * x * Ultraweak.ofElem (u : M)).toElem) = _
          simp only [Ultraweak.toElem_mul]; rfl }
  map_star' x := by
    change f.toPredual.toStrongDual (star (u : M) * star x * (u : M)) =
      star (f.toPredual.toStrongDual (star (u : M) * x * (u : M)))
    rw [← f.map_star' (star (u : M) * x * (u : M)), star_mul, star_mul, star_star, mul_assoc]
private lemma unitaryConjPredual_apply {M : VonNeumannAlgebra H} (u : unitary M)
    (f : SelfAdjointPredual M) (x : M) :
    (unitaryConjPredual u f).toPredual.toStrongDual x =
      f.toPredual.toStrongDual (star (u : M) * x * (u : M)) := rfl
private lemma norm_unitaryConjPredual_le {M : VonNeumannAlgebra H} (u : unitary M)
    (f : SelfAdjointPredual M) : ‖unitaryConjPredual u f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ by
    change ‖f.toPredual.toStrongDual (star (u : M) * x * (u : M))‖ ≤ ‖f‖ * ‖x‖
    calc ‖f.toPredual.toStrongDual (star (u : M) * x * (u : M))‖
        ≤ ‖f‖ * ‖star (u : M) * x * (u : M)‖ := f.toPredual.toStrongDual.le_opNorm _
      _ ≤ ‖f‖ * (‖star (u : M)‖ * ‖x‖ * ‖(u : M)‖) := by
          gcongr; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖f‖ * (1 * ‖x‖ * 1) := by
          gcongr
          · rw [norm_star]; exact unitaryConj_norm_le u
          · exact unitaryConj_norm_le u
      _ = ‖f‖ * ‖x‖ := by ring
private lemma unitaryConjPredual_left_inv {M : VonNeumannAlgebra H} (u : unitary M)
    (f : SelfAdjointPredual M) : unitaryConjPredual u⁻¹ (unitaryConjPredual u f) = f := by
  refine SelfAdjointPredual.ext (Predual.ext (ContinuousLinearMap.ext fun x ↦ ?_))
  have hinv : ((u⁻¹ : unitary M) : M) = star (u : M) := rfl
  rw [unitaryConjPredual_apply, unitaryConjPredual_apply, hinv, star_star, ← mul_assoc,
    ← mul_assoc, (Unitary.mem_iff.mp u.prop).1, one_mul, mul_assoc,
    (Unitary.mem_iff.mp u.prop).1, mul_one]
private noncomputable def unitaryConjEquiv {M : VonNeumannAlgebra H} (u : unitary M) :
    SelfAdjointPredual M ≃ₗᵢ[ℝ] SelfAdjointPredual M where
  toFun := unitaryConjPredual u
  invFun := unitaryConjPredual u⁻¹
  left_inv := unitaryConjPredual_left_inv u
  right_inv f := by
    refine SelfAdjointPredual.ext (Predual.ext (ContinuousLinearMap.ext fun x ↦ ?_))
    have hinv : ((u⁻¹ : unitary M) : M) = star (u : M) := rfl
    rw [unitaryConjPredual_apply, unitaryConjPredual_apply, hinv, star_star, ← mul_assoc,
      ← mul_assoc, (Unitary.mem_iff.mp u.prop).2, one_mul, mul_assoc,
      (Unitary.mem_iff.mp u.prop).2, mul_one]
  map_add' _ _ := SelfAdjointPredual.ext (Predual.ext (ContinuousLinearMap.ext fun _ ↦ by
    simp [unitaryConjPredual_apply]))
  map_smul' _ _ := SelfAdjointPredual.ext (Predual.ext (ContinuousLinearMap.ext fun _ ↦ by
    simp [unitaryConjPredual_apply]; rfl))
  norm_map' f := le_antisymm (norm_unitaryConjPredual_le u f) <| by
    calc ‖f‖ = ‖unitaryConjPredual u⁻¹ (unitaryConjPredual u f)‖ := by
          rw [unitaryConjPredual_left_inv]
      _ ≤ ‖unitaryConjPredual u f‖ := norm_unitaryConjPredual_le u⁻¹ _
private noncomputable def unitaryConjRep (M : VonNeumannAlgebra H) :
    unitary M →* (SelfAdjointPredual M ≃ᵃⁱ[ℝ] SelfAdjointPredual M) where
  toFun u := (unitaryConjEquiv u).toAffineIsometryEquiv
  map_one' := by
    apply AffineIsometryEquiv.ext; intro f; apply SelfAdjointPredual.ext; apply Predual.ext
    apply ContinuousLinearMap.ext; intro x; simp [unitaryConjEquiv, unitaryConjPredual_apply]
  map_mul' u v := by
    apply AffineIsometryEquiv.ext; intro f; apply SelfAdjointPredual.ext; apply Predual.ext
    apply ContinuousLinearMap.ext; intro x
    change (unitaryConjPredual (u * v) f).toPredual.toStrongDual x =
      (unitaryConjPredual u (unitaryConjPredual v f)).toPredual.toStrongDual x
    have hmul : ((u * v : unitary M) : M) = (u : M) * (v : M) := rfl
    rw [unitaryConjPredual_apply, unitaryConjPredual_apply, unitaryConjPredual_apply, hmul,
      star_mul]; simp only [mul_assoc]
private lemma continuous_weak_linearIsometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃ₗᵢ[ℝ] E) :
    Continuous (fun y : WeakSpace ℝ E ↦ toWeakSpace ℝ E (T ((toWeakSpace ℝ E).symm y))) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun Φ ↦ ?_
  have hcomp : (fun y : WeakSpace ℝ E ↦
      (topDualPairing ℝ E).flip (toWeakSpace ℝ E (T ((toWeakSpace ℝ E).symm y))) Φ) =
      fun y : WeakSpace ℝ E ↦
        (topDualPairing ℝ E).flip y (Φ.comp T.toLinearIsometry.toContinuousLinearMap) := by
    ext y; rfl
  rw [hcomp]
  exact WeakBilin.eval_continuous _ _
private lemma exists_normalTracial_of_dominated {M : VonNeumannAlgebra H}
    (φ ψ₁ : NormalPositiveFunctional M) (hφ_pos : 0 < (φ 1).re)
    (hproj_le : ∀ (u : unitary M) (r : M), IsStarProjection r →
      (φ (star (u : M) * r * (u : M))).re ≤ 2 * (ψ₁ r).re) :
    ∃ τ : NormalPositiveFunctional M, 0 < (τ 1).re ∧ ∀ x y : M, τ (x * y) = τ (y * x) := by
  let ρ := unitaryConjRep M
  let φ_sa := toSelfAdjointPredual φ
  let ψ_sa := toSelfAdjointPredual ψ₁
  let B : Set (SelfAdjointPredual M) := Set.Icc 0 ((2 : ℝ) • ψ_sa)
  have hB_comp : IsCompact (toWeakSpace ℝ (SelfAdjointPredual M) '' B) :=
    isCompact_toWeakSpace_Icc_selfAdjointPredual M 0 ((2 : ℝ) • ψ_sa)
  let O : Set (SelfAdjointPredual M) := Set.range (fun u : unitary M ↦ ρ u φ_sa)
  have hO_sub : O ⊆ B := by
    rintro _ ⟨u, rfl⟩
    refine ⟨SelfAdjointPredual.nonneg_iff.mpr fun x hx ↦ ?_,
      SelfAdjointPredual.le_iff.mpr fun x hx ↦ ?_⟩
    · change 0 ≤ ((unitaryConjPredual u φ_sa).toPredual.toStrongDual x).re
      rw [unitaryConjPredual_apply]
      change 0 ≤ (φ.toStrongDual (star (u : M) * x * (u : M))).re
      rw [NormalPositiveFunctional.toStrongDual_apply]
      exact φ.re_apply_nonneg (star_conj_nonneg hx)
    · change ((unitaryConjPredual u φ_sa).toPredual.toStrongDual x).re ≤
        (((2 : ℝ) • ψ_sa).toPredual.toStrongDual x).re
      have h2 : (((2 : ℝ) • ψ_sa).toPredual.toStrongDual x).re = (2 : ℝ) * (ψ₁ x).re := by
        change ((2 : ℝ) • ψ₁.toStrongDual x).re = _
        rw [NormalPositiveFunctional.toStrongDual_apply, Complex.real_smul, Complex.re_ofReal_mul]
      rw [unitaryConjPredual_apply, h2]
      change (φ.toStrongDual (star (u : M) * x * (u : M))).re ≤ (2 : ℝ) * (ψ₁ x).re
      rw [NormalPositiveFunctional.toStrongDual_apply]
      have h := re_le_of_proj_le (φ.conj (u : M)) ((2 : ℝ≥0) • ψ₁) (fun r hr ↦ by
        rw [NormalPositiveFunctional.conj_apply, NormalPositiveFunctional.smul_apply,
          NNReal.coe_ofNat, Complex.re_ofReal_mul]
        exact hproj_le u r hr) hx
      simpa [NormalPositiveFunctional.conj_apply, NormalPositiveFunctional.smul_apply,
        Complex.re_ofReal_mul] using h
  let K₀ : Set (SelfAdjointPredual M) := convexHull ℝ O
  have hK₀_sub : K₀ ⊆ B := convexHull_min hO_sub (convex_Icc _ _)
  let w := toWeakSpace ℝ (SelfAdjointPredual M)
  let W₀ : Set (WeakSpace ℝ (SelfAdjointPredual M)) := w '' K₀
  let K : Set (SelfAdjointPredual M) := w ⁻¹' closure W₀
  have hK_sub_B : K ⊆ B := fun _ hf ↦
    let ⟨g, hgB, hwg⟩ := hB_comp.isClosed.closure_subset_iff.mpr (Set.image_mono hK₀_sub) hf
    (w.injective hwg) ▸ hgB
  have hK_ne : K.Nonempty := by
    have hφO : φ_sa ∈ O := ⟨1, by dsimp only; rw [map_one]; rfl⟩
    have hmem0 : w φ_sa ∈ W₀ := ⟨φ_sa, subset_convexHull ℝ O hφO, rfl⟩
    exact ⟨φ_sa, subset_closure (s := W₀) hmem0⟩
  have hK_conv : Convex ℝ K :=
    ((convex_convexHull ℝ O).linear_image w.toLinearMap).closure.linear_preimage w.toLinearMap
  have hK_comp : IsCompact (w '' K) := by
    rw [Set.image_preimage_eq _ w.surjective]
    exact hB_comp.of_isClosed_subset isClosed_closure
      (hB_comp.isClosed.closure_subset_iff.mpr (Set.image_mono hK₀_sub))
  have hK_inv : ∀ u : unitary M, ∀ f ∈ K, ρ u f ∈ K := fun u f hf ↦ by
    change w (ρ u f) ∈ closure W₀
    let Tu : WeakSpace ℝ (SelfAdjointPredual M) → WeakSpace ℝ (SelfAdjointPredual M) :=
      fun y ↦ w (unitaryConjEquiv u (w.symm y))
    have himg : Tu '' W₀ ⊆ closure W₀ := by
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine subset_closure ⟨unitaryConjEquiv u g, ?_, by simp [Tu]⟩
      have hconv_img : (unitaryConjEquiv u).toLinearMap '' K₀ ⊆ K₀ := by
        dsimp only [K₀]
        rw [(unitaryConjEquiv u).toLinearMap.image_convexHull O]
        exact convexHull_mono <| by
          rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
          exact ⟨u * v, by
            change ρ (u * v) φ_sa = unitaryConjEquiv u (ρ v φ_sa)
            rw [map_mul]; rfl⟩
      exact hconv_img ⟨g, hg, rfl⟩
    have hmem : Tu (w f) ∈ closure W₀ :=
      (image_closure_subset_closure_image
        (continuous_weak_linearIsometry (unitaryConjEquiv u))).trans
        (closure_minimal himg isClosed_closure) ⟨w f, hf, rfl⟩
    simpa [Tu, ρ, unitaryConjRep] using hmem
  obtain ⟨τ₁_sa, hτ₁K, hτ₁_fix⟩ :=
    NormedSpace.ryllNardzewski_fixedPoint hK_ne hK_conv hK_comp ρ hK_inv
  let ev₁ : StrongDual ℝ (SelfAdjointPredual M) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (f.toPredual.toStrongDual 1).re
        map_add' := fun f₁ f₂ ↦ by simp
        map_smul' := fun r f ↦ by
          change (((r : ℂ) * f.toPredual.toStrongDual 1).re) = r * (f.toPredual.toStrongDual 1).re
          rw [Complex.re_ofReal_mul] }
      1 fun f ↦ (Complex.abs_re_le_norm _).trans <|
        (f.toPredual.toStrongDual.le_opNorm (1 : M)).trans <| by
          rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have hev₁_O : ∀ f ∈ O, ev₁ f = (φ 1).re := by
    rintro _ ⟨u, rfl⟩
    dsimp only [ev₁, ρ, unitaryConjRep, unitaryConjEquiv]
    change ((unitaryConjPredual u φ_sa).toPredual.toStrongDual 1).re = (φ 1).re
    rw [unitaryConjPredual_apply, mul_one, (Unitary.mem_iff.mp u.prop).1]
    change (φ.toStrongDual 1).re = (φ 1).re
    rw [NormalPositiveFunctional.toStrongDual_apply]
  have hev₁_K₀ : ∀ f ∈ K₀, ev₁ f = (φ 1).re := fun f hf ↦ by
    refine convexHull_min (s := O) (t := {g : SelfAdjointPredual M | ev₁ g = (φ 1).re})
      hev₁_O ?_ hf
    intro g₁ hg₁ g₂ hg₂ a b _ _ hab
    change ev₁ (a • g₁ + b • g₂) = (φ 1).re
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hg₁, hg₂]
    linear_combination (φ 1).re * hab
  have hev₁_K : ∀ f ∈ K, ev₁ f = (φ 1).re := fun _ hf ↦
    (isClosed_eq (WeakBilin.eval_continuous _ ev₁) continuous_const).closure_subset_iff.mpr
      (by rintro _ ⟨g, hg, rfl⟩; exact hev₁_K₀ g hg) hf
  let τ₁ := ofNonnegSelfAdjointPredual (hK_sub_B hτ₁K).1
  have hτ₁_pos : 0 < (τ₁ 1).re := by
    change 0 < ev₁ τ₁_sa; rw [hev₁_K τ₁_sa hτ₁K]; exact hφ_pos
  have hτ₁_unitary (u : unitary M) (x : M) : τ₁ (star (u : M) * x * (u : M)) = τ₁ x :=
    congrArg (fun f : SelfAdjointPredual M ↦ f.toPredual.toStrongDual x) (hτ₁_fix u)
  have hτ₁_tr : ∀ x y : M, τ₁ (x * y) = τ₁ (y * x) := by
    intro x y
    have hspan : x ∈ Submodule.span ℂ (unitary M : Set M) := by
      rw [CStarAlgebra.span_unitary M]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ ↦ τ₁ (z * y) = τ₁ (y * z))
      (fun u hu ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ by simp [add_mul, mul_add, ha, hb])
      (fun c a _ ha ↦ by simp [ha]) hspan
    let u' : unitary M := ⟨u, hu⟩
    have h1 := hτ₁_unitary u' (u * y)
    rw [← mul_assoc (star (u' : M)) u y, (Unitary.mem_iff.mp hu).1, one_mul] at h1
    exact h1.symm
  exact ⟨τ₁, hτ₁_pos, hτ₁_tr⟩
private lemma isStarProjection_unitary_conj {M : VonNeumannAlgebra H}
    {r : M} (hr : IsStarProjection r) (u : unitary M) :
    IsStarProjection (star (u : M) * r * (u : M)) :=
  ⟨by change (star (u : M) * r * (u : M)) * (star (u : M) * r * (u : M)) =
        star (u : M) * r * (u : M)
      calc star (u : M) * r * (u : M) * (star (u : M) * r * (u : M))
          = star (u : M) * r * ((u : M) * star (u : M)) * r * (u : M) := by simp only [mul_assoc]
        _ = star (u : M) * (r * r) * (u : M) := by
              rw [(Unitary.mem_iff.mp u.prop).2, mul_one]; simp only [mul_assoc]
        _ = star (u : M) * r * (u : M) := by rw [hr.isIdempotentElem.eq],
    by change star (star (u : M) * r * (u : M)) = star (u : M) * r * (u : M)
       rw [star_mul, star_mul, star_star, hr.isSelfAdjoint.star_eq, mul_assoc]⟩
private lemma isStarProjection_conj_by_partialIsometry {M : VonNeumannAlgebra H}
    {v e₀ r : M} (hr : IsStarProjection r) (hv : star v * v = e₀) (her : e₀ * r = r) :
    IsStarProjection (v * r * star v) :=
  ⟨by calc (v * r * star v) * (v * r * star v)
        = v * r * ((star v * v) * r) * star v := by simp only [mul_assoc]
      _ = v * (r * r) * star v := by rw [hv, her]; simp only [mul_assoc]
      _ = v * r * star v := by rw [hr.isIdempotentElem.eq],
    by change star (v * r * star v) = v * r * star v
       rw [star_mul, star_mul, star_star, hr.isSelfAdjoint.star_eq, ← mul_assoc]⟩
private lemma mvne_corner_conj {M₀ : VonNeumannAlgebra H} {e₀ v : M₀} (he₀ : IsStarProjection e₀)
    (hv : star v * v = e₀)
    {u₀ : cornerVonNeumannAlgebra M₀ e₀.2 (isStarProjection_coe he₀)} (hu : u₀ * star u₀ = 1)
    {r : cornerVonNeumannAlgebra M₀ e₀.2 (isStarProjection_coe he₀)} (hr : IsStarProjection r) :
    MurrayVonNeumannEquiv
      (v * cornerEmbed M₀ e₀.2 (isStarProjection_coe he₀) (star u₀ * r * u₀) * star v)
      (cornerEmbed M₀ e₀.2 (isStarProjection_coe he₀) r) := by
  let ι := cornerEmbed M₀ e₀.2 (isStarProjection_coe he₀)
  have hι_mul (a b : cornerVonNeumannAlgebra M₀ e₀.2 (isStarProjection_coe he₀)) :
      ι (a * b) = ι a * ι b := Subtype.ext (liftCornerOp_mul e₀.1 a.1 b.1)
  have hι_star (a : cornerVonNeumannAlgebra M₀ e₀.2 (isStarProjection_coe he₀)) :
      ι (star a) = star (ι a) := Subtype.ext (liftCornerOp_star e₀.1 a.1)
  have hst : star (ι (r * u₀)) = ι (star u₀ * r) := by
    rw [← hι_star, star_mul, hr.isSelfAdjoint.star_eq]
  have hw_star : star (ι (r * u₀) * star v) = v * ι (star u₀ * r) := by
    rw [star_mul, star_star, hst]
  refine ⟨ι (r * u₀) * star v, ?_, ?_⟩
  · calc star (ι (r * u₀) * star v) * (ι (r * u₀) * star v)
        = v * (ι (star u₀ * r) * ι (r * u₀)) * star v := by rw [hw_star]; simp only [mul_assoc]
      _ = v * ι (star u₀ * (r * r) * u₀) * star v :=
            congrArg (fun a ↦ v * a * star v) <|
              (hι_mul _ _).symm.trans (congrArg ι (by simp only [mul_assoc]))
      _ = v * ι (star u₀ * r * u₀) * star v :=
            congrArg (fun x ↦ v * ι (star u₀ * x * u₀) * star v) hr.isIdempotentElem.eq
  · calc (ι (r * u₀) * star v) * star (ι (r * u₀) * star v)
        = ι (r * u₀) * ((star v * v) * ι (star u₀ * r)) := by rw [hw_star]; simp only [mul_assoc]
      _ = ι (r * u₀) * (e₀ * ι (star u₀ * r)) := congrArg (fun x ↦ ι (r * u₀) * (x * _)) hv
      _ = ι (r * (u₀ * star u₀) * r) := by
            have hme : e₀ * ι (star u₀ * r) = ι (star u₀ * r) :=
              Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he₀) _).1
            exact (congrArg (ι (r * u₀) * ·) hme).trans <|
              (hι_mul _ _).symm.trans (congrArg ι (by simp only [mul_assoc]))
      _ = ι r := congrArg ι <|
            ((congrArg (fun x ↦ r * x * r) hu).trans (congrArg (· * r) (mul_one r))).trans
              hr.isIdempotentElem.eq
private lemma exists_corner_unitary_dominated {M₀ : VonNeumannAlgebra H}
    (hM₀_fin : M₀.IsFinite) (ψ : NormalPositiveFunctional M₀) (hψ_one : ψ 1 = 1)
    (hψ_faith : ∀ r : M₀, IsStarProjection r → ψ r = 0 → r = 0) :
    ∃ (e₀ : M₀) (he₀ : IsStarProjection e₀), e₀ ≠ 0 ∧
      ∃ φ ψ₁ : NormalPositiveFunctional
          (cornerVonNeumannAlgebra M₀ e₀.2 (isStarProjection_coe he₀)),
        0 < (φ 1).re ∧
        ∀ (u : unitary (cornerVonNeumannAlgebra M₀ e₀.2 (isStarProjection_coe he₀)))
          (r : cornerVonNeumannAlgebra M₀ e₀.2 (isStarProjection_coe he₀)),
          IsStarProjection r → (φ (star (u : _) * r * (u : _))).re ≤ 2 * (ψ₁ r).re := by
  let ℱ : Set (Set (ProjPair M₀)) :=
    {S | (∀ x ∈ S, IsStarProjection x.left ∧ IsStarProjection x.right ∧ x.left ≠ 0 ∧
        MurrayVonNeumannEquiv x.left x.right ∧ 2 * (ψ x.right).re < (ψ x.left).re) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.left * y.left = 0 ∧ x.right * y.right = 0)}
  obtain ⟨S, hS_max⟩ : ∃ S, Maximal (· ∈ ℱ) S :=
    zorn_subset ℱ fun ch hch hchain ↦ ⟨⋃₀ ch, ⟨fun x ⟨T, hTc, hxT⟩ ↦ (hch hTc).1 x hxT, by
      rintro x ⟨T₁, hT₁c, hx⟩ y ⟨T₂, hT₂c, hy⟩ hxy
      rcases hchain.total hT₁c hT₂c with h12 | h21
      · exact (hch hT₂c).2 x (h12 hx) y hy hxy
      · exact (hch hT₁c).2 x hx y (h21 hy) hxy⟩, fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let P : M₀ := projSupFamily (fun x : ↥S ↦ x.1.left)
  let Q : M₀ := projSupFamily (fun x : ↥S ↦ x.1.right)
  have hP : IsStarProjection P := isStarProjection_projSupFamily _
  have hQ : IsStarProjection Q := isStarProjection_projSupFamily _
  have hPQ : MurrayVonNeumannEquiv P Q :=
    murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl ↥S)
      (fun x ↦ (hS_max.prop.1 x.1 x.2).1) (fun x ↦ (hS_max.prop.1 x.1 x.2).2.1)
      (fun x y hne ↦ (hS_max.prop.2 x.1 x.2 y.1 y.2 (fun h ↦ hne (Subtype.ext h))).1)
      (fun x y hne ↦ (hS_max.prop.2 x.1 x.2 y.1 y.2 (fun h ↦ hne (Subtype.ext h))).2)
      (fun x ↦ (hS_max.prop.1 x.1 x.2).2.2.2.1)
  have h1PQ : MurrayVonNeumannEquiv (1 - P) (1 - Q) :=
    murrayVonNeumannEquiv_sub_of_isFiniteProjection_general
      (isFinite_iff.mp hM₀_fin) isStarProjection_one hP hQ projLe_one projLe_one
      (murrayVonNeumannEquiv_refl isStarProjection_one) hPQ
  have hP_sum : HasSum (fun x : ↥S ↦ (ψ x.1.left).re) (ψ P).re :=
    IsCompletelyAdditiveOnProj.hasSum ψ.isCompletelyAdditiveOnProj (fun x : ↥S ↦ x.1.left)
      (fun x ↦ (hS_max.prop.1 x.1 x.2).1)
      fun x y hne ↦ (hS_max.prop.2 x.1 x.2 y.1 y.2 (fun h ↦ hne (Subtype.ext h))).1
  have hQ_sum : HasSum (fun x : ↥S ↦ (ψ x.1.right).re) (ψ Q).re :=
    IsCompletelyAdditiveOnProj.hasSum ψ.isCompletelyAdditiveOnProj (fun x : ↥S ↦ x.1.right)
      (fun x ↦ (hS_max.prop.1 x.1 x.2).2.1)
      fun x y hne ↦ (hS_max.prop.2 x.1 x.2 y.1 y.2 (fun h ↦ hne (Subtype.ext h))).2
  have h2Q_le_P : 2 * (ψ Q).re ≤ (ψ P).re :=
    le_of_tendsto_of_tendsto' (hQ_sum.const_mul 2) hP_sum fun F ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦ (hS_max.prop.1 x.1 x.2).2.2.2.2.le
  have hP_le_one : (ψ P).re ≤ 1 := by
    have hre := ψ.re_apply_nonneg (projLe_one.isStarProjection_sub hP isStarProjection_one).nonneg
    rw [map_sub, hψ_one, Complex.sub_re, Complex.one_re, sub_nonneg] at hre; exact hre
  have h1Q_pos : 0 < (ψ (1 - Q)).re := by
    rw [map_sub, hψ_one, Complex.sub_re, Complex.one_re]; linarith only [h2Q_le_P, hP_le_one]
  let e₀ : M₀ := 1 - Q
  have he₀ : IsStarProjection e₀ := projLe_one.isStarProjection_sub hQ isStarProjection_one
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 : ψ e₀ = 0 := by rw [h, ψ.apply_zero]
    rw [show (1 : M₀) - Q = e₀ from rfl, h0, Complex.zero_re] at h1Q_pos
    exact lt_irrefl 0 h1Q_pos
  have h1P : IsStarProjection (1 - P) := projLe_one.isStarProjection_sub hP isStarProjection_one
  have h1P_ne : 1 - P ≠ 0 := fun h ↦ by
    rw [h, murrayVonNeumannEquiv_zero_left_iff he₀] at h1PQ; exact he₀_ne h1PQ
  have h1P_pos : 0 < (ψ (1 - P)).re := by
    refine lt_of_le_of_ne (ψ.re_apply_nonneg h1P.nonneg) fun h0 ↦ h1P_ne ?_
    exact hψ_faith (1 - P) h1P (Complex.ext h0.symm
      (Complex.nonneg_iff.mp (ψ.apply_nonneg h1P.nonneg)).2.symm)
  let v := h1PQ.symm.normalizedWitness
  have hv_star_v : star v * v = e₀ := h1PQ.symm.star_normalizedWitness_mul_self he₀ h1P
  have hv_v_star : v * star v = 1 - P := h1PQ.symm.normalizedWitness_mul_star_self he₀ h1P
  have hv_left : (1 - P) * v = v := h1PQ.symm.left_mul_normalizedWitness h1P
  let ι := cornerEmbed M₀ e₀.2 (isStarProjection_coe he₀)
  let φ := normalPositiveFunctional_comp_cornerEmbed he₀ (ψ.conj (star v))
  let ψ₁ := normalPositiveFunctional_comp_cornerEmbed he₀ ψ
  refine ⟨e₀, he₀, he₀_ne, φ, ψ₁, ?_, fun u r hr ↦ ?_⟩
  · have hφ_eq : φ 1 = ψ (star (star v) * ι 1 * star v) := by
      change (ψ.conj (star v)) (ι 1) = _; rw [NormalPositiveFunctional.conj_apply]
    have hι1 : ι 1 = e₀ := Subtype.ext (liftCornerOp_one (isStarProjection_coe he₀))
    rw [hφ_eq, star_star, hι1, h1PQ.symm.normalizedWitness_mul_right he₀, hv_v_star]
    exact h1P_pos
  · by_contra hnot
    have hlt : 2 * (ψ₁ r).re < (φ (star (u : _) * r * (u : _))).re := lt_of_not_ge hnot
    let r' := star (u : _) * r * (u : _)
    have hr' : IsStarProjection r' := isStarProjection_unitary_conj hr u
    let p' : M₀ := v * ι r' * star v; let q' : M₀ := ι r
    have hq'_proj : IsStarProjection q' := (isStarProjection_cornerEmbed_iff he₀).mpr hr
    have hιr'_proj : IsStarProjection (ι r') := (isStarProjection_cornerEmbed_iff he₀).mpr hr'
    have hιr'_mul : e₀ * ι r' = ι r' :=
      Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he₀) r'.1).1
    have hιr_mul : ι r * e₀ = ι r :=
      Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he₀) r.1).2
    have hp'_proj : IsStarProjection p' :=
      isStarProjection_conj_by_partialIsometry hιr'_proj hv_star_v hιr'_mul
    have hp'_le : ProjLe p' (1 - P) := by
      rw [projLe_iff]
      have hsv : star v * (1 - P) = star v := by
        simpa [star_mul, h1P.isSelfAdjoint.star_eq] using congrArg star hv_left
      calc p' * (1 - P) = v * ι r' * (star v * (1 - P)) := by simp only [p', mul_assoc]
        _ = p' := by rw [hsv]
    have hq'_le : ProjLe q' e₀ := projLe_iff.mpr hιr_mul
    have hφr' : φ r' = ψ p' := by
      change (ψ.conj (star v)) (ι r') = _
      rw [NormalPositiveFunctional.conj_apply, star_star]
    have hψ₁r : ψ₁ r = ψ q' := rfl
    have hlt' : 2 * (ψ q').re < (ψ p').re := by rwa [← hφr', ← hψ₁r]
    have hp'_ne : p' ≠ 0 := by
      have hp'_pos : 0 < (ψ p').re := lt_of_le_of_lt
        (mul_nonneg (by norm_num) (ψ.re_apply_nonneg hq'_proj.nonneg)) hlt'
      intro h0; rw [h0, ψ.apply_zero, Complex.zero_re] at hp'_pos; exact lt_irrefl 0 hp'_pos
    have hp'_equiv_q' : MurrayVonNeumannEquiv p' q' :=
      mvne_corner_conj he₀ hv_star_v (Unitary.mem_iff.mp u.prop).2 hr
    have horth_S : ∀ x ∈ S, p' * x.left = 0 ∧ q' * x.right = 0 := fun x hxS ↦ by
      have hxl_le : ProjLe x.left P :=
        projLe_projSupFamily (fun y : ↥S ↦ y.1.left) (fun y ↦ (hS_max.prop.1 y.1 y.2).1) ⟨x, hxS⟩
      have hxr_le : ProjLe x.right Q :=
        projLe_projSupFamily (fun y : ↥S ↦ y.1.right) (fun y ↦ (hS_max.prop.1 y.1 y.2).2.1) ⟨x, hxS⟩
      refine ⟨?_, ?_⟩
      · have h1 : (1 - P) * x.left = 0 := by
          rw [sub_mul, one_mul, hxl_le.mul_eq_right (hS_max.prop.1 x hxS).1 hP, sub_self]
        rw [← hp'_le.mul_eq, mul_assoc, h1, mul_zero]
      · have h1 : e₀ * x.right = 0 := by
          change (1 - Q) * x.right = 0
          rw [sub_mul, one_mul, hxr_le.mul_eq_right (hS_max.prop.1 x hxS).2.1 hQ, sub_self]
        rw [← hq'_le.mul_eq, mul_assoc, h1, mul_zero]
    let pair' : ProjPair M₀ := ⟨p', q'⟩
    have hpair'_not_mem : pair' ∉ S := fun hmem ↦ hp'_ne (by
      simpa [pair', hp'_proj.isIdempotentElem.eq] using (horth_S pair' hmem).1)
    have hins : insert pair' S ∈ ℱ := by
      refine ⟨fun x hx ↦ hx.elim (fun h ↦ h ▸ ⟨hp'_proj, hq'_proj, hp'_ne, hp'_equiv_q', hlt'⟩)
          (hS_max.prop.1 x), ?_⟩
      rintro x (rfl | hx) y (rfl | hy) hne
      · exact absurd rfl hne
      · exact horth_S y hy
      · exact ⟨mul_eq_zero_symm_of_isStarProjection hp'_proj (hS_max.prop.1 x hx).1
            (horth_S x hx).1,
          mul_eq_zero_symm_of_isStarProjection hq'_proj (hS_max.prop.1 x hx).2.1
            (horth_S x hx).2⟩
      · exact hS_max.prop.2 x hx y hy hne
    exact hpair'_not_mem ((hS_max.eq_of_subset hins (Set.subset_insert pair' S)) ▸
      Set.mem_insert pair' S)
private lemma corner_double_collapse {M : VonNeumannAlgebra H} {s : M} (hs : IsStarProjection s)
    {e₀ : cornerVonNeumannAlgebra M s.2 (isStarProjection_coe hs)} (he₀ : IsStarProjection e₀)
    (he₀_ne : e₀ ≠ 0)
    (τ₁ : NormalPositiveFunctional
      (cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M s.2 (isStarProjection_coe hs))
        e₀.2 (isStarProjection_coe he₀)))
    (hτ₁_pos : 0 < (τ₁ 1).re) (hτ₁_tr : ∀ x y, τ₁ (x * y) = τ₁ (y * x)) :
    ∃ (e : M) (he : IsStarProjection e), e ≠ 0 ∧
      ∃ τ : NormalPositiveFunctional (cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he)),
        0 < (τ 1).re ∧ ∀ x y, τ (x * y) = τ (y * x) := by
  let M₀ := cornerVonNeumannAlgebra M s.2 (isStarProjection_coe hs)
  let ι := cornerEmbed M₀ e₀.2 (isStarProjection_coe he₀)
  let e : M := cornerEmbed M s.2 (isStarProjection_coe hs) e₀
  have he : IsStarProjection e := (isStarProjection_cornerEmbed_iff hs).mpr he₀
  have he_ne : e ≠ 0 := fun h0 ↦ he₀_ne (cornerEmbed_injective M s.2 (isStarProjection_coe hs)
    (h0.trans (map_zero _).symm))
  let C_e := cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he)
  let τ' : NormalPositiveFunctional C_e :=
    normalPositiveFunctional_comp_cornerEmbed he
      (normalPositiveFunctional_comp_cornerProj hs
        (normalPositiveFunctional_comp_cornerProj he₀ τ₁))
  have hs_e : s * e = e := Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe hs) e₀.1).1
  have he_s : e * s = e := Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe hs) e₀.1).2
  have hs_embed (z : C_e) :
      s * cornerEmbed M e.2 (isStarProjection_coe he) z * s =
        cornerEmbed M e.2 (isStarProjection_coe he) z := by
    have ez : e * cornerEmbed M e.2 (isStarProjection_coe he) z =
        cornerEmbed M e.2 (isStarProjection_coe he) z :=
      Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he) z.1).1
    have ze : cornerEmbed M e.2 (isStarProjection_coe he) z * e =
        cornerEmbed M e.2 (isStarProjection_coe he) z :=
      Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he) z.1).2
    calc s * cornerEmbed M e.2 (isStarProjection_coe he) z * s
        = s * (e * cornerEmbed M e.2 (isStarProjection_coe he) z * e) * s := by rw [ez, ze]
      _ = (s * e) * cornerEmbed M e.2 (isStarProjection_coe he) z * (e * s) := by
          simp only [mul_assoc]
      _ = cornerEmbed M e.2 (isStarProjection_coe he) z := by rw [hs_e, he_s, ez, ze]
  have hι_img (y : C_e) :
      ι (cornerProj he₀ (cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) y))) =
        cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) y) := by
    rw [cornerEmbed_cornerProj]; apply cornerEmbed_injective M s.2 (isStarProjection_coe hs)
    have hι_s_mul (a b : M₀) : cornerEmbed M s.2 (isStarProjection_coe hs) (a * b) =
        cornerEmbed M s.2 (isStarProjection_coe hs) a *
          cornerEmbed M s.2 (isStarProjection_coe hs) b :=
      Subtype.ext (liftCornerOp_mul s.1 a.1 b.1)
    have hm_s : cornerEmbed M s.2 (isStarProjection_coe hs)
          (e₀ * cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) y) * e₀) =
        e * cornerEmbed M s.2 (isStarProjection_coe hs)
          (cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) y)) * e := by
      rw [hι_s_mul, hι_s_mul]
    have hey1 : e * cornerEmbed M e.2 (isStarProjection_coe he) y =
        cornerEmbed M e.2 (isStarProjection_coe he) y :=
      Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he) y.1).1
    have hey2 : cornerEmbed M e.2 (isStarProjection_coe he) y * e =
        cornerEmbed M e.2 (isStarProjection_coe he) y :=
      Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he) y.1).2
    rw [hm_s, cornerEmbed_cornerProj, hs_embed y, hey1, hey2]
  have hτ'_app (z : C_e) : τ' z = τ₁ (cornerProj he₀ (cornerProj hs
      (cornerEmbed M e.2 (isStarProjection_coe he) z))) := rfl
  refine ⟨e, he, he_ne, τ', ?_, ?_⟩
  · have h1e : cornerEmbed M e.2 (isStarProjection_coe he) 1 = e :=
      Subtype.ext (liftCornerOp_one (isStarProjection_coe he))
    have hpe : cornerProj hs e = e₀ := cornerProj_cornerEmbed hs e₀
    have hι1 : ι 1 = e₀ := Subtype.ext (liftCornerOp_one (isStarProjection_coe he₀))
    have hp0 : cornerProj he₀ e₀ = 1 :=
      (congrArg (cornerProj he₀) hι1.symm).trans (cornerProj_cornerEmbed he₀ 1)
    have h1 : cornerProj he₀ (cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) 1)) = 1 :=
      (congrArg (fun x ↦ cornerProj he₀ (cornerProj hs x)) h1e).trans
        ((congrArg (cornerProj he₀) hpe).trans hp0)
    have hτ1 : τ' 1 = τ₁ 1 := (hτ'_app 1).trans (congrArg τ₁ h1)
    rwa [hτ1]
  · have he₀_proj (y : C_e) :
        e₀ * cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) y) * e₀ =
          cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) y) :=
      (cornerEmbed_cornerProj he₀ _).symm.trans (hι_img y)
    intro x y
    have hm_e (a b : C_e) : cornerEmbed M e.2 (isStarProjection_coe he) (a * b) =
        cornerEmbed M e.2 (isStarProjection_coe he) a *
          cornerEmbed M e.2 (isStarProjection_coe he) b :=
      Subtype.ext (liftCornerOp_mul e.1 a.1 b.1)
    have hmul (a b : C_e) : cornerProj he₀ (cornerProj hs
        (cornerEmbed M e.2 (isStarProjection_coe he) (a * b))) =
        cornerProj he₀ (cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) a)) *
        cornerProj he₀ (cornerProj hs (cornerEmbed M e.2 (isStarProjection_coe he) b)) :=
      (congrArg (fun z ↦ cornerProj he₀ (cornerProj hs z)) (hm_e a b)).trans <|
        (congrArg (cornerProj he₀) (cornerProj_mul_of_corner hs (hs_embed a) (hs_embed b))).trans
          (cornerProj_mul_of_corner he₀ (he₀_proj a) (he₀_proj b))
    exact (hτ'_app (x * y)).trans <| (congrArg τ₁ (hmul x y)).trans <|
      (hτ₁_tr _ _).trans <| (congrArg τ₁ (hmul y x)).symm.trans (hτ'_app (y * x)).symm
private lemma exists_corner_normalTracialFunctional {M : VonNeumannAlgebra H}
    (hM : M.IsFinite) (hne : (1 : M) ≠ 0) :
    ∃ (e : M) (he : IsStarProjection e), e ≠ 0 ∧
      ∃ τ : NormalPositiveFunctional (cornerVonNeumannAlgebra M e.2 (isStarProjection_coe he)),
        0 < (τ 1).re ∧ ∀ x y, τ (x * y) = τ (y * x) := by
  have hH_nt : Nontrivial H := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hne (Subtype.ext (ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _))
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H); let ψ₀ := NormalPositiveFunctional.vectorFunctional M ξ₀
  have hψ₀_pos : 0 < (ψ₀ 1).re := by
    rw [NormalPositiveFunctional.vectorFunctional_apply]
    change 0 < (⟪ξ₀, (1 : H →L[ℂ] H) ξ₀⟫_ℂ).re
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]; norm_cast
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ₀)
  obtain ⟨s, hs, _, ψ, hψ_one, hψ_faith, _⟩ := exists_supportCorner_faithful ψ₀ hψ₀_pos
  obtain ⟨e₀, he₀, he₀_ne, φ, ψ₁, hφ_pos, hproj_le⟩ :=
    exists_corner_unitary_dominated (hM.cornerVonNeumannAlgebra hs) ψ hψ_one hψ_faith
  obtain ⟨τ₁, hτ₁_pos, hτ₁_tr⟩ := exists_normalTracial_of_dominated φ ψ₁ hφ_pos hproj_le
  exact corner_double_collapse hs he₀ he₀_ne τ₁ hτ₁_pos hτ₁_tr
end YeadonCornerTrace
section TypeII1Trace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma dyadic_zero_zero_split {M : VonNeumannAlgebra H}
    {E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (_hE_mul : ∀ k i j p q, E k i j * E k p q = if j = p then E k i q else 0)
    (hE_compat : ∀ k X, matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X)
    (k : ℕ) :
    E k ⟨0, pow_pos (by norm_num) k⟩ ⟨0, pow_pos (by norm_num) k⟩ =
      E (k + 1) ⟨0, pow_pos (by norm_num) (k + 1)⟩ ⟨0, pow_pos (by norm_num) (k + 1)⟩ +
        E (k + 1) ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩
          ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩ := by
  let z0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  let X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ := Matrix.single z0 z0 1
  have hL : matrixUnitsMap (E k) X = E k z0 z0 := by
    rw [show X = Matrix.single z0 z0 1 from rfl, matrixUnitsMap_single, one_smul]
  have hR : matrixUnitsMap (E (k + 1)) (matrixDoubling k X) =
      E (k + 1) ⟨0, pow_pos (by norm_num) (k + 1)⟩ ⟨0, pow_pos (by norm_num) (k + 1)⟩ +
        E (k + 1) ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩
          ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩ := by
    rw [matrixUnitsMap_matrixDoubling, show X = Matrix.single z0 z0 1 from rfl,
      matrixUnitsMap_single, one_smul]
    dsimp only [coarsenMatrixUnitsLe]
    have hpow : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
    let e2 : Fin 2 ≃ Fin (2 ^ (k + 1 - k)) := finCongr (by simp [hpow])
    rw [← Equiv.sum_comp e2, Fin.sum_univ_two]
    have h0 : finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
        (dyadicEquiv k (k + 1 - k) (z0, e2 0)) =
        ⟨0, pow_pos (by norm_num) (k + 1)⟩ := by
      apply Fin.ext; simp [dyadicEquiv_val, z0, e2]
    have h1 : finCongr (by rw [Nat.add_sub_of_le (Nat.le_succ k)])
        (dyadicEquiv k (k + 1 - k) (z0, e2 1)) =
        ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩ := by
      apply Fin.ext; simp [dyadicEquiv_val, z0, e2]
    rw [h0, h1]
  rw [← hL, ← hE_compat k X, hR]
private lemma exists_faithful_tracial_subcorner {M : VonNeumannAlgebra H}
    (hM_fin : M.IsFinite) (hne : (1 : M) ≠ 0) :
    ∃ e' : M, IsStarProjection e' ∧ e' ≠ 0 ∧
      ∃ τ' : NormalPositiveFunctional M,
        (∀ q : M, IsStarProjection q → ProjLe q e' → τ' q = 0 → q = 0) ∧
        (∀ a : M, e' * a * e' = a → τ' (star a * a) = τ' (a * star a)) := by
  obtain ⟨e₁, he₁, _, τ₁, hτ₁_pos, hτ₁_tr⟩ := exists_corner_normalTracialFunctional hM_fin hne
  obtain ⟨s, hs, hs_ne, τ₂, _, hτ₂_faith, hτ₂_eq⟩ := exists_supportCorner_faithful τ₁ hτ₁_pos
  let C₁ := cornerVonNeumannAlgebra M e₁.2 (isStarProjection_coe he₁)
  let C₂ := cornerVonNeumannAlgebra C₁ s.2 (isStarProjection_coe hs)
  let ι₁ := cornerEmbed M e₁.2 (isStarProjection_coe he₁)
  let ι₂ := cornerEmbed C₁ s.2 (isStarProjection_coe hs)
  let e' : M := ι₁ (ι₂ 1)
  have he' : IsStarProjection e' :=
    (isStarProjection_cornerEmbed_iff he₁).mpr ((isStarProjection_cornerEmbed_iff hs).mpr
      isStarProjection_one)
  have hι₁s : ι₁ s = e' :=
    (congrArg ι₁ (Subtype.ext (liftCornerOp_one (isStarProjection_coe hs)) : ι₂ (1 : C₂) = s)).symm
  have he'_ne : e' ≠ 0 := fun h0 ↦ hs_ne (cornerEmbed_injective M e₁.2 (isStarProjection_coe he₁)
    ((hι₁s.trans h0).trans (map_zero _).symm))
  let τ' : NormalPositiveFunctional M :=
    normalPositiveFunctional_comp_cornerProj he₁ (normalPositiveFunctional_comp_cornerProj hs τ₂)
  have h1 : e₁ * e' = e' := Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he₁) _).1
  have h2 : e' * e₁ = e' := Subtype.ext (mul_liftCornerOp_eq (isStarProjection_coe he₁) _).2
  have hz_e₁ : ∀ z : M, e' * z * e' = z → e₁ * z * e₁ = z := fun z hz ↦ by
    calc e₁ * z * e₁ = e₁ * (e' * z * e') * e₁ := by rw [hz]
      _ = (e₁ * e') * z * (e' * e₁) := by simp only [mul_assoc]
      _ = e' * z * e' := by rw [h1, h2]
      _ = z := hz
  have hz_s : ∀ z : M, e' * z * e' = z →
      s * cornerProj he₁ z * s = cornerProj he₁ z := fun z hz ↦ by
    apply cornerEmbed_injective M e₁.2 (isStarProjection_coe he₁)
    have hι₁_mul (a b : C₁) : ι₁ (a * b) = ι₁ a * ι₁ b :=
      Subtype.ext (liftCornerOp_mul e₁.1 a.1 b.1)
    have hm : ι₁ (s * cornerProj he₁ z * s) = ι₁ s * ι₁ (cornerProj he₁ z) * ι₁ s := by
      rw [hι₁_mul, hι₁_mul]
    rw [hm, cornerEmbed_cornerProj, hz_e₁ z hz, hι₁s]; exact hz
  have hproj_recover : ∀ z : M, e' * z * e' = z →
      ι₁ (ι₂ (cornerProj hs (cornerProj he₁ z))) = z := fun z hz ↦ by
    rw [cornerEmbed_cornerProj, hz_s z hz, cornerEmbed_cornerProj, hz_e₁ z hz]
  have hτ'_def (x : M) : τ' x = τ₂ (cornerProj hs (cornerProj he₁ x)) := rfl
  refine ⟨e', he', he'_ne, τ', ?_, ?_⟩
  · intro q hq hqe hτq
    have hιq₂ := hproj_recover q (by rw [hqe.mul_eq_right hq he', hqe.mul_eq])
    have hq₂_proj : IsStarProjection (cornerProj hs (cornerProj he₁ q)) :=
      (isStarProjection_cornerEmbed_iff hs).mp ((isStarProjection_cornerEmbed_iff he₁).mp
        (by rwa [hιq₂]))
    have hq₂_zero : cornerProj hs (cornerProj he₁ q) = 0 :=
      hτ₂_faith _ hq₂_proj (by rwa [← hτ'_def q])
    have hzero : ι₁ (ι₂ 0) = 0 := Subtype.ext (by
      ext u
      change liftCornerOp e₁.1
        (liftCornerOp s.1 (0 : cornerSubspace s.1 →L[ℂ] cornerSubspace s.1)) u = 0
      simp)
    exact hιq₂.symm.trans ((congrArg (fun x ↦ ι₁ (ι₂ x)) hq₂_zero).trans hzero)
  · intro a ha
    have hsa : e' * star a * e' = star a := by
      simpa [star_mul, he'.isSelfAdjoint.star_eq, mul_assoc] using congrArg star ha
    have ha_e₁ := hz_e₁ a ha; have hsa_e₁ := hz_e₁ (star a) hsa
    have ha_s := hz_s a ha; have hsa_s := hz_s (star a) hsa
    have hm1 : cornerProj he₁ (star a * a) = cornerProj he₁ (star a) * cornerProj he₁ a :=
      cornerProj_mul_of_corner he₁ hsa_e₁ ha_e₁
    have hm2 : cornerProj he₁ (a * star a) = cornerProj he₁ a * cornerProj he₁ (star a) :=
      cornerProj_mul_of_corner he₁ ha_e₁ hsa_e₁
    let b := cornerProj hs (cornerProj he₁ a)
    have hst_b : cornerProj hs (cornerProj he₁ (star a)) = star b :=
      (congrArg (cornerProj hs) (cornerProj_star he₁ a)).trans (cornerProj_star hs _)
    have h1 : cornerProj hs (cornerProj he₁ (star a * a)) = star b * b :=
      (congrArg (cornerProj hs) hm1).trans
        ((cornerProj_mul_of_corner hs hsa_s ha_s).trans (congrArg (· * b) hst_b))
    have h2 : cornerProj hs (cornerProj he₁ (a * star a)) = b * star b :=
      (congrArg (cornerProj hs) hm2).trans
        ((cornerProj_mul_of_corner hs ha_s hsa_s).trans (congrArg (b * ·) hst_b))
    have hι₂_mul (x y : C₂) : ι₂ (x * y) = ι₂ x * ι₂ y := Subtype.ext (liftCornerOp_mul s.1 x.1 y.1)
    calc τ' (star a * a) = τ₂ (star b * b) := (hτ'_def _).trans (congrArg τ₂ h1)
      _ = ((τ₁ s).re : ℂ)⁻¹ * τ₁ (ι₂ (star b) * ι₂ b) :=
            (hτ₂_eq _).trans (congrArg (((τ₁ s).re : ℂ)⁻¹ * τ₁ ·) (hι₂_mul _ _))
      _ = ((τ₁ s).re : ℂ)⁻¹ * τ₁ (ι₂ b * ι₂ (star b)) := congrArg _ (hτ₁_tr _ _)
      _ = τ₂ (b * star b) :=
            ((hτ₂_eq _).trans (congrArg (((τ₁ s).re : ℂ)⁻¹ * τ₁ ·) (hι₂_mul _ _))).symm
      _ = τ' (a * star a) := ((hτ'_def _).trans (congrArg τ₂ h2)).symm
/-- **Yeadon's theorem (Type $\mathrm{II}_1$ case)**: every concrete Type $\mathrm{II}_1$ von
Neumann algebra admits a normal tracial state. -/
theorem exists_normalTracialState_of_isTypeII1 {M : VonNeumannAlgebra H}
    (hM : M.IsTypeII1) :
    ∃ τ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M,
      τ 1 = 1 ∧ ∀ x y : M, τ (x * y) = τ (y * x) := by
  obtain ⟨e', he', he'_ne, τ', hτ'_faith, hτ'_tr⟩ :=
    exists_faithful_tracial_subcorner hM.isFinite hM.one_ne_zero
  obtain ⟨E, hE_star, hE_mul, hE_sum, hE_compat⟩ :=
    exists_dyadic_matrixUnits_of_isTypeII1 hM
  let p : ℕ → M := fun k ↦ E k ⟨0, pow_pos (by norm_num) k⟩ ⟨0, pow_pos (by norm_num) k⟩
  have hp_proj : ∀ k, IsStarProjection (p k) := fun k ↦
    ⟨by change E k _ _ * E k _ _ = E k _ _; simp [hE_mul], hE_star k _ _⟩
  have hcomp : ∀ k : ℕ, ∃ z : M, IsCentralStarProjection z ∧
      MurrayVonNeumannSubequiv (z * p k) (z * e') ∧
      MurrayVonNeumannSubequiv ((1 - z) * e') ((1 - z) * p k) :=
    fun k ↦ generalized_projection_comparison M (hp_proj k) he'
  choose z hz_cent hz_le hz_ge using hcomp
  have hz_ne : ∃ k : ℕ, z k ≠ 0 := by
    by_contra hall
    push Not at hall
    have he'_sub : ∀ k : ℕ, MurrayVonNeumannSubequiv e' (p k) := fun k ↦ by
      simpa [hall k] using hz_ge k
    let r : ℕ → M := fun k ↦
      E (k + 1) ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩
        ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩
    have hr_proj : ∀ k, IsStarProjection (r k) := fun k ↦
      ⟨by change E (k + 1) _ _ * E (k + 1) _ _ = E (k + 1) _ _; simp [hE_mul],
        hE_star (k + 1) _ _⟩
    have hsplit : ∀ k, p k = p (k + 1) + r k := fun k ↦
      dyadic_zero_zero_split hE_mul hE_compat k
    have hpr_orth : ∀ k, p (k + 1) * r k = 0 := fun k ↦ by
      have h01 : (⟨0, pow_pos (by norm_num) (k + 1)⟩ : Fin (2 ^ (k + 1))) ≠
          ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩ := by simp [Fin.ext_iff]
      simpa [p, r, h01] using hE_mul (k + 1)
        ⟨0, pow_pos (by norm_num) (k + 1)⟩ ⟨0, pow_pos (by norm_num) (k + 1)⟩
        ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩
        ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩
    have hp_mono : ∀ j k, j ≤ k → ProjLe (p k) (p j) := fun j k hjk ↦ by
      induction hjk with
      | refl => exact projLe_refl (hp_proj j)
      | @step m _ ih =>
          have hm : ProjLe (p (m + 1)) (p m) := by
            rw [projLe_iff, hsplit m, mul_add, (hp_proj (m + 1)).isIdempotentElem.eq,
              hpr_orth m, add_zero]
          exact hm.trans ih
    have hr_le_p : ∀ k, ProjLe (r k) (p k) := fun k ↦ by
      rw [projLe_iff, hsplit k, mul_add,
        mul_eq_zero_symm_of_isStarProjection (hp_proj (k + 1)) (hr_proj k) (hpr_orth k),
        (hr_proj k).isIdempotentElem.eq, zero_add]
    have hr_orth : ∀ j k, j ≠ k → r j * r k = 0 := by
      suffices hlt : ∀ j k, j < k → r j * r k = 0 from fun j k hne ↦ by
        rcases lt_or_gt_of_ne hne with h | h
        · exact hlt j k h
        · exact mul_eq_zero_symm_of_isStarProjection (hr_proj k) (hr_proj j) (hlt k j h)
      intro j k hjk
      have hrk_le : ProjLe (r k) (p (j + 1)) := (hr_le_p k).trans (hp_mono (j + 1) k hjk)
      have hpr_j : r j * p (j + 1) = 0 :=
        mul_eq_zero_symm_of_isStarProjection (hp_proj (j + 1)) (hr_proj j) (hpr_orth j)
      rw [← hrk_le.mul_eq_right (hr_proj k) (hp_proj (j + 1)), ← mul_assoc, hpr_j, zero_mul]
    have hp_equiv_r : ∀ k, MurrayVonNeumannEquiv (p (k + 1)) (r k) := fun k ↦
      ⟨E (k + 1) ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)⟩
          ⟨0, pow_pos (by norm_num) (k + 1)⟩,
        by rw [hE_star]; simp [p, hE_mul], by rw [hE_star]; simp [r, hE_mul]⟩
    have he'_sub_r : ∀ k, MurrayVonNeumannSubequiv e' (r k) := fun k ↦
      MurrayVonNeumannSubequiv.trans he' (hp_proj (k + 1)) (he'_sub (k + 1))
        ⟨r k, hr_proj k, projLe_refl (hr_proj k), hp_equiv_r k⟩
    let f : ℕ → M := fun k ↦ (he'_sub_r k).subproj
    have hf_proj : ∀ k, IsStarProjection (f k) := fun k ↦ (he'_sub_r k).isStarProjection_subproj
    have hf_le : ∀ k, ProjLe (f k) (r k) := fun k ↦ (he'_sub_r k).projLe_subproj
    have hf_eq : ∀ k, MurrayVonNeumannEquiv e' (f k) := fun k ↦
      (he'_sub_r k).murrayVonNeumannEquiv_subproj
    have hf_orth : ∀ j k, j ≠ k → f j * f k = 0 := fun j k hne ↦ by
      rw [← (hf_le j).mul_eq, ← (hf_le k).mul_eq_right (hf_proj k) (hr_proj k),
        mul_assoc, ← mul_assoc (r j), hr_orth j k hne, zero_mul, mul_zero]
    let F : M := projSupFamily f
    let F' : M := projSupFamily (fun k ↦ f (k + 1))
    have hF_proj : IsStarProjection F := isStarProjection_projSupFamily f
    have hF'_proj : IsStarProjection F' := isStarProjection_projSupFamily _
    have hFF' : MurrayVonNeumannEquiv F F' :=
      murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl ℕ) hf_proj (fun k ↦ hf_proj (k + 1))
        hf_orth (fun j k hne ↦ hf_orth (j + 1) (k + 1) (by omega))
        fun k ↦ (hf_eq k).symm.trans (hf_proj k) he' (hf_proj (k + 1)) (hf_eq (k + 1))
    have hF'_le : ProjLe F' F := projSupFamily_projLe (fun k ↦ hf_proj (k + 1)) hF_proj
      fun k ↦ projLe_projSupFamily f hf_proj (k + 1)
    have hF'_eq : F' = F :=
      (hM.isFinite.isFiniteProjection hF_proj).eq_of_projLe_of_equiv hF'_proj hF'_le hFF'
    have hf0_zero : f 0 = 0 := by
      have h1 : F' * f 0 = 0 := projSupFamily_mul_eq_zero (fun k ↦ hf_proj (k + 1)) (hf_proj 0)
        fun k ↦ hf_orth (k + 1) 0 (Nat.succ_ne_zero k)
      have h0 : ProjLe (f 0) F := projLe_projSupFamily f hf_proj 0
      rw [← h0.mul_eq, ← hF'_eq]
      exact mul_eq_zero_symm_of_isStarProjection hF'_proj (hf_proj 0) h1
    exact he'_ne ((murrayVonNeumannEquiv_zero_right_iff he').mp (hf0_zero ▸ hf_eq 0))
  obtain ⟨k, hzk_ne⟩ := hz_ne
  let z₀ := z k
  have hz₀ : IsCentralStarProjection z₀ := hz_cent k
  have hz₀_le := hz_le k
  let q₀ := hz₀_le.subproj
  have hq₀_proj : IsStarProjection q₀ := hz₀_le.isStarProjection_subproj
  have hq₀_le_e' : ProjLe q₀ e' :=
    hz₀_le.projLe_subproj.trans (projLe_iff.mpr (by rw [mul_assoc, he'.isIdempotentElem.eq]))
  have hzkp_equiv_q₀ : MurrayVonNeumannEquiv (z₀ * p k) q₀ := hz₀_le.murrayVonNeumannEquiv_subproj
  have hzkp_ne : z₀ * p k ≠ 0 := fun h0 ↦ hzk_ne <| by
    have hzero : ∀ i : Fin (2 ^ k), z₀ * E k i i = 0 := fun i ↦
      hz₀.cstar_mul_eq_zero_of_murrayVonNeumannEquiv ⟨E k i ⟨0, pow_pos (by norm_num) k⟩,
        by rw [hE_star]; simp [p, hE_mul], by rw [hE_star]; simp [hE_mul]⟩ h0
    calc z₀ = z₀ * 1 := (mul_one z₀).symm
      _ = z₀ * ∑ i : Fin (2 ^ k), E k i i := by rw [hE_sum k]
      _ = ∑ i : Fin (2 ^ k), z₀ * E k i i := Finset.mul_sum _ _ _
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦
    hzkp_ne ((murrayVonNeumannEquiv_zero_right_iff (hz₀.isStarProjection_mul (hp_proj k))).mp
      (h0 ▸ hzkp_equiv_q₀))
  have hq₀_pos : 0 < (τ' q₀).re := by
    refine lt_of_le_of_ne (τ'.re_apply_nonneg hq₀_proj.nonneg) fun h0 ↦ hq₀_ne ?_
    exact hτ'_faith q₀ hq₀_proj hq₀_le_e' (Complex.ext h0.symm
      (Complex.nonneg_iff.mp (τ'.apply_nonneg hq₀_proj.nonneg)).2.symm)
  let w₀ := hzkp_equiv_q₀.normalizedWitness
  have hw₀_star : star w₀ * w₀ = z₀ * p k :=
    hzkp_equiv_q₀.star_normalizedWitness_mul_self (hz₀.isStarProjection_mul (hp_proj k)) hq₀_proj
  have hw₀_mul : w₀ * star w₀ = q₀ :=
    hzkp_equiv_q₀.normalizedWitness_mul_star_self (hz₀.isStarProjection_mul (hp_proj k)) hq₀_proj
  have hw₀_left : q₀ * w₀ = w₀ := hzkp_equiv_q₀.left_mul_normalizedWitness hq₀_proj
  have hw₀_right : w₀ * (z₀ * p k) = w₀ :=
    hzkp_equiv_q₀.normalizedWitness_mul_right (hz₀.isStarProjection_mul (hp_proj k))
  let i0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  let w : Fin (2 ^ k) → M := fun i ↦ w₀ * (z₀ * E k i0 i)
  have hw_star : ∀ i, star (w i) * w i = z₀ * E k i i := fun i ↦ by
    have hsz : star z₀ = z₀ := hz₀.1.isSelfAdjoint.star_eq
    have hz_comm (a b : M) : a * (z₀ * b) = z₀ * (a * b) := by
      rw [← mul_assoc, hz₀.2 a, mul_assoc]
    calc star (w₀ * (z₀ * E k i0 i)) * (w₀ * (z₀ * E k i0 i))
        = ((E k i i0 * z₀) * (star w₀ * w₀)) * (z₀ * E k i0 i) := by
            rw [star_mul, star_mul, hsz, hE_star]
            rw [mul_assoc (E k i i0 * z₀) (star w₀) (w₀ * (z₀ * E k i0 i)),
              ← mul_assoc (star w₀) w₀ (z₀ * E k i0 i),
              ← mul_assoc (E k i i0 * z₀) (star w₀ * w₀) (z₀ * E k i0 i)]
      _ = (E k i i0 * (z₀ * (z₀ * p k))) * (z₀ * E k i0 i) := by
            rw [hw₀_star, mul_assoc (E k i i0) z₀ (z₀ * p k)]
      _ = (E k i i0 * (z₀ * p k)) * (z₀ * E k i0 i) := by
            rw [← mul_assoc z₀ z₀ (p k), hz₀.1.isIdempotentElem.eq]
      _ = z₀ * ((z₀ * (E k i i0 * p k)) * E k i0 i) := by
            rw [hz_comm (E k i i0 * (z₀ * p k)) (E k i0 i), hz_comm (E k i i0) (p k)]
      _ = z₀ * (E k i i0 * E k i0 i0 * E k i0 i) := by
            rw [mul_assoc z₀ (E k i i0 * p k) (E k i0 i), ← mul_assoc z₀ z₀,
              hz₀.1.isIdempotentElem.eq]
      _ = z₀ * E k i i := by simp [hE_mul]
  have hw_mul : ∀ i, w i * star (w i) = q₀ := fun i ↦ by
    have hsz : star z₀ = z₀ := hz₀.1.isSelfAdjoint.star_eq
    calc w i * star (w i)
        = w₀ * (z₀ * (E k i0 i * E k i i0) * z₀) * star w₀ := by
            dsimp only [w]; rw [star_mul, star_mul, hsz, hE_star]; simp only [mul_assoc]
      _ = w₀ * (z₀ * p k) * star w₀ := by
            rw [hE_mul k i0 i i i0]; simp only [↓reduceIte]
            rw [mul_assoc z₀ (p k) z₀, hz₀.2 (p k), ← mul_assoc z₀ z₀ (p k),
              hz₀.1.isIdempotentElem.eq]
      _ = q₀ := by rw [hw₀_right, hw₀_mul]
  have hw_e' (i : Fin (2 ^ k)) : e' * w i = w i := by
    dsimp only [w]
    calc e' * (w₀ * (z₀ * E k i0 i)) = e' * ((q₀ * w₀) * (z₀ * E k i0 i)) := by rw [hw₀_left]
      _ = ((e' * q₀) * w₀) * (z₀ * E k i0 i) := by
            rw [← mul_assoc e' (q₀ * w₀), ← mul_assoc e' q₀ w₀]
      _ = w₀ * (z₀ * E k i0 i) := by rw [hq₀_le_e'.mul_eq_right hq₀_proj he', hw₀_left]
  have hw_z (i : Fin (2 ^ k)) : w i * z₀ = w i := by
    dsimp only [w]
    rw [mul_assoc w₀ (z₀ * E k i0 i) z₀, mul_assoc z₀ (E k i0 i) z₀, hz₀.2 (E k i0 i),
      ← mul_assoc z₀ z₀ (E k i0 i), hz₀.1.isIdempotentElem.eq]
  have hz_sum : ∑ j : Fin (2 ^ k), star (w j) * w j = z₀ := by
    simp_rw [hw_star, ← Finset.mul_sum, hE_sum k, mul_one]
  let τtilde : NormalPositiveFunctional M := ∑ i : Fin (2 ^ k), τ'.conj (star (w i))
  have hτtilde_apply (x : M) : τtilde x = ∑ i : Fin (2 ^ k), τ' (w i * x * star (w i)) := by
    have hsum_apply (S : Finset (Fin (2 ^ k))) (g : Fin (2 ^ k) → NormalPositiveFunctional M) :
        (∑ i ∈ S, g i) x = ∑ i ∈ S, g i x := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simpa [τtilde, star_star] using hsum_apply Finset.univ fun i ↦ τ'.conj (star (w i))
  have hτtilde_pos : 0 < (τtilde 1).re := by
    rw [hτtilde_apply 1]
    simp_rw [mul_one, hw_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr (pow_pos (by norm_num) k)) hq₀_pos
  have hτtilde_ss : ∀ x : M, τtilde (star x * x) = τtilde (x * star x) := fun x ↦ by
    have hstep (i j : Fin (2 ^ k)) : e' * (w j * x * star (w i)) * e' = w j * x * star (w i) := by
      have hsi : star (w i) * e' = star (w i) := by
        simpa [star_mul, he'.isSelfAdjoint.star_eq] using congrArg star (hw_e' i)
      calc e' * (w j * x * star (w i)) * e' = (e' * w j) * x * (star (w i) * e') := by
            simp only [mul_assoc]
        _ = w j * x * star (w i) := by rw [hw_e' j, hsi]
    calc τtilde (star x * x)
        = ∑ i : Fin (2 ^ k), τ' ((w i * z₀) * (star x * x) * star (w i)) := by
            rw [hτtilde_apply]; simp_rw [hw_z]
      _ = ∑ i : Fin (2 ^ k), τ' (w i * star x * (∑ j : Fin (2 ^ k), star (w j) * w j) *
            x * star (w i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ congrArg τ' ?_
            rw [hz_sum, mul_assoc (w i) z₀, ← mul_assoc z₀ (star x) x, ← hz₀.2 (star x)]
            simp only [mul_assoc]
      _ = ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
            τ' (star (w j * x * star (w i)) * (w j * x * star (w i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ congrArg τ' ?_
            simp only [star_mul, star_star, mul_assoc]
      _ = ∑ j : Fin (2 ^ k), ∑ i : Fin (2 ^ k),
            τ' (w j * x * (star (w i) * w i) * star x * star (w j)) := by
            simp_rw [fun i j ↦ hτ'_tr _ (hstep i j)]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg τ' ?_
            simp only [star_mul, star_star, mul_assoc]
      _ = ∑ j : Fin (2 ^ k), τ' ((w j * z₀) * (x * star x) * star (w j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← map_sum]; congr 1
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hz_sum, mul_assoc (w j) z₀,
              ← mul_assoc z₀ x (star x), ← hz₀.2 x]
            simp only [mul_assoc]
      _ = τtilde (x * star x) := by simp_rw [hw_z]; exact (hτtilde_apply _).symm
  have hτtilde_tr : ∀ x y : M, τtilde (x * y) = τtilde (y * x) :=
    map_mul_comm_of_star_mul_self τtilde.toPositiveLinearMap.toLinearMap hτtilde_ss
  let c : ℝ≥0 := ⟨(τtilde 1).re⁻¹, inv_nonneg.mpr hτtilde_pos.le⟩
  refine ⟨c • τtilde, ?_, fun x y ↦ ?_⟩
  · have hre : ((τtilde 1).re : ℂ) = τtilde 1 :=
      Complex.ext rfl (Complex.nonneg_iff.mp (τtilde.apply_nonneg isStarProjection_one.nonneg)).2
    change (c : ℂ) * τtilde 1 = 1; rw [← hre]
    change (((τtilde 1).re⁻¹ : ℝ) : ℂ) * ((τtilde 1).re : ℂ) = 1
    exact_mod_cast inv_mul_cancel₀ hτtilde_pos.ne'
  · change (c : ℂ) * τtilde (x * y) = (c : ℂ) * τtilde (y * x); rw [hτtilde_tr x y]
end TypeII1Trace
section FiniteTrace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def centerVectorMap {M : VonNeumannAlgebra H}
    {T : M →ₗ[ℂ] M.center} (hT : IsCenterValuedTrace M T) (ξ : H) : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪ξ, ((T x : M.center) : H →L[ℂ] H) ξ⟫_ℂ
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun c x ↦ by simp [map_smul] }
    fun x hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr (hT.map_nonneg hx))).inner_nonneg_right ξ
private lemma centerVectorMap_apply {M : VonNeumannAlgebra H}
    {T : M →ₗ[ℂ] M.center} (hT : IsCenterValuedTrace M T) (ξ : H) (x : M) :
    centerVectorMap hT ξ x = ⟪ξ, ((T x : M.center) : H →L[ℂ] H) ξ⟫_ℂ := rfl
private lemma isCompletelyAdditiveOnProj_centerVector {M : VonNeumannAlgebra H}
    {T : M →ₗ[ℂ] M.center} (hT : IsCenterValuedTrace M T) (ξ : H) :
    M.IsCompletelyAdditiveOnProj (centerVectorMap hT ξ) := by
  intro ι p hp horth; classical
  let ω := centerVectorMap hT ξ; let q : Finset ι → M := fun F ↦ ∑ i ∈ F, p i
  have hq_proj (F : Finset ι) : IsStarProjection (q F) :=
    isStarProjection_finset_sum F p (fun i _ ↦ hp i) (fun i _ j _ hij ↦ horth i j hij)
  have hq_sub {F₁ F₂ : Finset ι} (hsub : F₁ ⊆ F₂) : ProjLe (q F₁) (q F₂) := by
    rw [projLe_iff]; dsimp only [q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
      (fun hni ↦ absurd (hsub hi) hni), (hp i).isIdempotentElem.eq]
  have hq_le {F₁ F₂ : Finset ι} (hsub : F₁ ⊆ F₂) : q F₁ ≤ q F₂ :=
    sub_nonneg.mp ((hq_sub hsub).isStarProjection_sub (hq_proj F₁) (hq_proj F₂)).nonneg
  let S' : Set M.center := Set.range fun F : Finset ι ↦ T (q F)
  have hS'_ne : S'.Nonempty := ⟨T (q ∅), ∅, rfl⟩
  have hS'_sa : ∀ s ∈ S', IsSelfAdjoint s := by
    rintro _ ⟨F, rfl⟩; exact IsSelfAdjoint.of_nonneg (hT.isStarProjection_map_nonneg (hq_proj F))
  have hS'_dir : DirectedOn (· ≤ ·) S' := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩; exact ⟨T (q (F₁ ∪ F₂)), ⟨F₁ ∪ F₂, rfl⟩,
      hT.map_mono (hq_le Finset.subset_union_left), hT.map_mono (hq_le Finset.subset_union_right)⟩
  have hS'_bdd : BddAbove S' := ⟨1, by
    rintro _ ⟨F, rfl⟩; rw [← hT.map_one]
    exact hT.map_mono (sub_nonneg.mp
      ((projLe_one.isStarProjection_sub (hq_proj F) isStarProjection_one).nonneg))⟩
  obtain ⟨c, hc_lub⟩ := exists_isLUB_of_directedOn_of_bddAbove hS'_ne hS'_sa hS'_dir hS'_bdd
  have hq_sup (F : Finset ι) : ProjLe (q F) (projSupFamily p) := by
    rw [projLe_iff]; dsimp only [q]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (projLe_projSupFamily p hp i).mul_eq
  have hT_sup : T (projSupFamily p) ≤ c := by
    refine hT.map_sup_le (S := Set.range q) ⟨q ∅, ∅, rfl⟩
      (by rintro _ ⟨F, rfl⟩; exact hq_proj F)
      (by rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩; exact ⟨q (F₁ ∪ F₂), ⟨F₁ ∪ F₂, rfl⟩,
            hq_sub Finset.subset_union_left, hq_sub Finset.subset_union_right⟩)
      (isStarProjection_projSupFamily p) (by rintro _ ⟨F, rfl⟩; exact hq_sup F)
      (fun r hr hub ↦ projSupFamily_projLe hp hr fun i ↦ by simpa [q] using hub (q {i}) ⟨{i}, rfl⟩)
      (by rintro _ ⟨F, rfl⟩; exact hc_lub.1.1 ⟨F, rfl⟩)
  let ω_c := NormalPositiveFunctional.vectorFunctional M.center ξ
  have hsup := ω_c.map_isLUB_of_directedOn hS'_ne
    (by rintro _ ⟨F, rfl⟩; exact hT.isStarProjection_map_nonneg (hq_proj F)) hS'_dir hc_lub.1
  have hle_L (F : Finset ι) : ∑ i ∈ F, (ω (p i)).re ≤ (ω (projSupFamily p)).re := by
    rw [show ∑ i ∈ F, (ω (p i)).re = (ω (q F)).re by simp [ω, q, map_sum, Complex.re_sum],
      ← sub_nonneg, ← Complex.sub_re, ← map_sub]
    have hq_le_sup : q F ≤ projSupFamily p := sub_nonneg.mp
      ((hq_sup F).isStarProjection_sub (hq_proj F) (isStarProjection_projSupFamily p)).nonneg
    exact (Complex.nonneg_iff.mp (ω.map_nonneg (sub_nonneg.mpr hq_le_sup))).1
  have hsup_le : (ω (projSupFamily p)).re ≤ ⨆ F : Finset ι, ∑ i ∈ F, (ω (p i)).re := by
    have h1 : (ω (projSupFamily p)).re ≤ (ω_c c).re := by
      have h2 := (Complex.nonneg_iff.mp (ω_c.apply_nonneg (sub_nonneg.mpr hT_sup))).1
      rw [map_sub, Complex.sub_re, sub_nonneg] at h2
      simpa only [ω, centerVectorMap_apply, ω_c, NormalPositiveFunctional.vectorFunctional_apply]
        using h2
    have h_eq (F : Finset ι) : (ω_c (T (q F))).re = ∑ i ∈ F, (ω (p i)).re := by
      rw [show (ω_c (T (q F))).re = (ω (q F)).re from by
        simp [ω, centerVectorMap_apply, ω_c, NormalPositiveFunctional.vectorFunctional_apply]]
      simp [ω, q, map_sum, Complex.re_sum]
    refine h1.trans_eq (hsup.trans (ciSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_))
    · rintro ⟨_, F, rfl⟩; rw [h_eq F]
      exact le_ciSup ⟨(ω (projSupFamily p)).re, by rintro _ ⟨F', rfl⟩; exact hle_L F'⟩ F
    · intro w hw
      obtain ⟨F, hF⟩ : ∃ F : Finset ι, w < ∑ i ∈ F, (ω (p i)).re := by
        by_contra! hall; exact not_le.mpr hw (ciSup_le hall)
      exact ⟨⟨T (q F), F, rfl⟩, by rw [h_eq F]; exact hF⟩
  let L := (ω (projSupFamily p)).re
  change Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, (ω (p i)).re) Filter.atTop (𝓝 L)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Finset ι, L - ε < ∑ i ∈ F₀, (ω (p i)).re := by
    by_contra! h; linarith [hsup_le, ciSup_le h]
  refine ⟨F₀, fun F hF ↦ ?_⟩
  have hmono : ∑ i ∈ F₀, (ω (p i)).re ≤ ∑ i ∈ F, (ω (p i)).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hF fun i _ _ ↦
      (Complex.nonneg_iff.mp (ω.map_nonneg (hp i).nonneg)).1
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle_L F)), sub_lt_iff_lt_add']
  linarith
private lemma exists_normalTracialState_of_typeIn_summand {M : VonNeumannAlgebra H}
    {z : M} (hz : IsCentralStarProjection z) (hzn : z ≠ 0) {n : ℕ}
    (htype : (cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)).IsTypeIn (n + 1)) :
    ∃ τ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M,
      τ 1 = 1 ∧ ∀ x y : M, τ (x * y) = τ (y * x) := by
  let C := cornerVonNeumannAlgebra M z.2 (isStarProjection_coe hz.1)
  obtain ⟨T, hT⟩ := htype.exists_isCenterValuedTrace
  have hC_nt : Nontrivial (cornerSubspace z.1) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    apply hzn; apply Subtype.ext; ext v
    have hv_mem : z.1 v ∈ cornerSubspace z.1 := by
      rw [mem_cornerSubspace_iff]
      exact congrArg (fun op : M ↦ op.1 v) hz.1.isIdempotentElem.eq
    exact congrArg Subtype.val (Subsingleton.elim ⟨z.1 v, hv_mem⟩ 0)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : cornerSubspace z.1)
  let ξ₀ : cornerSubspace z.1 := (‖v₀‖⁻¹ : ℂ) • v₀
  have hξ₀_norm : ‖ξ₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  let τ₀ : NormalPositiveFunctional C :=
    ⟨centerVectorMap hT ξ₀, isUltraweakContinuousFunctional_of_completelyAdditive_proj
      (isCompletelyAdditiveOnProj_centerVector hT ξ₀)⟩
  refine ⟨normalPositiveFunctional_comp_cornerProj hz.1 τ₀, ?_, fun x y ↦ ?_⟩
  · change (centerVectorMap hT ξ₀ (cornerProj hz.1 1)) = 1
    rw [centerVectorMap_apply, cornerProj_one, hT.map_one]
    change ⟪ξ₀, (1 : cornerSubspace z.1 →L[ℂ] cornerSubspace z.1) ξ₀⟫_ℂ = 1
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ₀_norm]; norm_num
  · change centerVectorMap hT ξ₀ (cornerProj hz.1 (x * y)) =
      centerVectorMap hT ξ₀ (cornerProj hz.1 (y * x))
    rw [centerVectorMap_apply, centerVectorMap_apply, cornerProj_mul_of_central hz,
      cornerProj_mul_of_central hz, hT.map_mul_comm]
/-- **Existence of a normal tracial state on every nonzero finite von Neumann algebra**: every
finite concrete von Neumann algebra `M : VonNeumannAlgebra H` with `1 ≠ 0` admits a normal
positive functional `τ` satisfying `τ 1 = 1` and `τ (x * y) = τ (y * x)` for all `x, y : M`. -/
theorem exists_normalTracialState_of_isFinite {M : VonNeumannAlgebra H}
    (hM : M.IsFinite) (hne : (1 : M) ≠ 0) :
    ∃ τ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M,
      τ 1 = 1 ∧ ∀ x y : M, τ (x * y) = τ (y * x) := by
  obtain ⟨zI, zII1, zInf, _, hsum, hzI_type, hzII1_type, hzInf_type⟩ :=
    exists_central_type_decomposition M
  have hzInf_zero : (zInf : M) = 0 := by
    by_contra h; exact (hzInf_type h).not_isFinite (hM.cornerVonNeumannAlgebra zInf.2.1)
  by_cases hII1 : (zII1 : M) ≠ 0
  · obtain ⟨τ₀, hτ₀_one, hτ₀_tr⟩ := exists_normalTracialState_of_isTypeII1 (hzII1_type hII1)
    refine ⟨normalPositiveFunctional_comp_cornerProj zII1.2.1 τ₀, ?_, fun x y ↦ ?_⟩
    · change τ₀ (cornerProj zII1.2.1 1) = 1; rw [cornerProj_one, hτ₀_one]
    · change τ₀ (cornerProj zII1.2.1 (x * y)) = τ₀ (cornerProj zII1.2.1 (y * x))
      rw [cornerProj_mul_of_central zII1.2, cornerProj_mul_of_central zII1.2]; exact hτ₀_tr _ _
  · have hsup_one : projSupFamily (fun n ↦ (zI n : M)) = 1 := by
      simpa [hzInf_zero, not_not.mp hII1] using hsum
    have hex_n : ∃ n : ℕ, (zI n : M) ≠ 0 := by
      by_contra hall; push Not at hall
      have hle : ProjLe (projSupFamily fun n ↦ (zI n : M)) (0 : M) :=
        projSupFamily_projLe (fun n ↦ (zI n).2.1) (.zero M) fun n ↦ by
          rw [hall n]; exact projLe_refl (.zero M)
      exact hne (hsup_one.symm.trans (Eq.symm (by simpa [projLe_iff] using hle)))
    obtain ⟨n, hzn_ne⟩ := hex_n
    exact exists_normalTracialState_of_typeIn_summand (zI n).2 hzn_ne (hzI_type n hzn_ne)
end FiniteTrace
example : let M : VonNeumannAlgebra ℂ := ⊤
    ∃ τ : _root_.VonNeumannAlgebra.NormalPositiveFunctional M,
      τ 1 = 1 ∧ ∀ x y : M, τ (x * y) = τ (y * x) := by
  let M : VonNeumannAlgebra ℂ := ⊤
  have hM_fin : M.IsFinite := by
    rw [isFinite_iff, StarProjection.isFiniteProjection_iff]
    refine ⟨isStarProjection_one, fun q _ _ ⟨v, hv1, hv2⟩ ↦ ?_⟩
    have hcomm : (v * star v : M) = star v * v := Subtype.ext <| ContinuousLinearMap.ext fun w ↦ by
      have h1 (f : ℂ →L[ℂ] ℂ) (x : ℂ) : f x = x * f 1 := by simpa using f.map_smul x 1
      change v.1 (v.1.adjoint w) = v.1.adjoint (v.1 w)
      rw [h1 v.1.adjoint w, h1 v.1, h1 v.1 w, h1 v.1.adjoint (w * v.1 1)]; ring
    rw [← hv2, hcomm, hv1]
  exact exists_normalTracialState_of_isFinite hM_fin fun h ↦ by simpa using congrArg (·.1 (1 : ℂ)) h
end
end PaperLib.VonNeumannAlgebra
