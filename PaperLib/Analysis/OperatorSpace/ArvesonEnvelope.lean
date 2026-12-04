module

public import PaperLib.Analysis.OperatorSpace.IrreducibleSystem
public import Mathlib.Analysis.CStarAlgebra.Hom

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import TauCeti.Analysis.InnerProductSpace.RankOne

/-!
# Arveson's Finite-Dimensional C⋆-Envelope Theorem and Witnesses

This module proves Arveson's finite-dimensional C⋆-envelope theorem for irreducibly acting
concrete operator subsystems on finite-dimensional complex Hilbert spaces, together with
non-degenerate `ℂ²` witnesses:

1. **Idempotent rigidity**: if `H` is finite-dimensional and `S.ActsIrreducibly`, then every
   unital completely positive idempotent on `S.cstarClosure` fixing `S` pointwise is the identity
   (`idempotent_eq_id_of_actsIrreducibly`).
2. **Inclusion into `S.cstarClosure`**: `subtypeToCStarClosure` is a C⋆-extension of `S`
   (`isCStarExtension_subtypeToCStarClosure`).
3. **Arveson's C⋆-envelope theorem**: if `H` is finite-dimensional and `S.ActsIrreducibly`, then
   `S.subtypeToCStarClosure` satisfies Hamana's C⋆-envelope universal property
   (`isCStarEnvelope_of_actsIrreducibly`), and every C⋆-extension of `S` admits a unique surjective
   unital `⋆`-homomorphism onto `S.cstarClosure` fixing `S`
   (`exists_unique_starAlgHom_of_actsIrreducibly`).
4. **Concrete witnesses on `EuclideanSpace ℂ (Fin 2)`**: the 2×2 Toeplitz operator subsystem
   `toeplitzCLMFinTwo` generates `B(ℂ²)`, acts irreducibly, and has trivial multiplier algebra
   `⊥`, whereas the scalar subsystem `ℂ · 1` fails to act irreducibly
   (`not_actsIrreducibly_scalarFinTwo`).

## Main declarations

- `OperatorSubsystem.idempotent_eq_id_of_actsIrreducibly`.
- `OperatorSubsystem.subtypeToCStarClosure`,
  `OperatorSubsystem.isCStarExtension_subtypeToCStarClosure`,
  `OperatorSubsystem.isCStarEnvelope_of_actsIrreducibly`,
  `OperatorSubsystem.exists_unique_starAlgHom_of_actsIrreducibly`.
- `OperatorSubsystem.toeplitzCLMFinTwo`, `OperatorSubsystem.cstarClosure_toeplitzCLMFinTwo`,
  `OperatorSubsystem.actsIrreducibly_toeplitzCLMFinTwo`,
  `OperatorSubsystem.multiplierAlgebra_toeplitzCLMFinTwo_eq_bot`,
  `OperatorSubsystem.not_actsIrreducibly_scalarFinTwo`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule InnerProductSpace Matrix
  OperatorSubsystem Topology

namespace OperatorSubsystem

section Helpers

private lemma algebraMap_real_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {x y : ℝ} (hxy : x ≤ y) : algebraMap ℝ A x ≤ algebraMap ℝ A y := by
  refine sub_nonneg.mp ?_
  rw [← map_sub, ← Real.mul_self_sqrt (sub_nonneg.mpr hxy), map_mul]
  have hst : star (algebraMap ℝ A (Real.sqrt (y - x))) = algebraMap ℝ A (Real.sqrt (y - x)) := by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]
  simpa [hst] using star_mul_self_nonneg (algebraMap ℝ A (Real.sqrt (y - x)))

private lemma nonneg_of_map_nonneg_of_injective {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f) {a : A} (hfa : 0 ≤ f a) : 0 ≤ a := by
  have hsa_fa : IsSelfAdjoint (f a) := .of_nonneg hfa
  have hsa : IsSelfAdjoint a := hf (by rw [map_star, hsa_fa.star_eq])
  set r : ℝ := ‖a‖
  have hr_nonneg : 0 ≤ r := norm_nonneg a
  have hnorm_fa : ‖f a‖ = r := NonUnitalStarAlgHom.norm_map f hf a
  have hfa_le_r : f a ≤ algebraMap ℝ B r := by
    rw [← hnorm_fa]; exact hsa_fa.le_algebraMap_norm_self
  have hf1_sa : IsSelfAdjoint (f 1) := by
    change star (f 1) = f 1; rw [← map_star, star_one]
  have hf1_mul : f 1 * f 1 = f 1 := by rw [← map_mul, one_mul]
  have hf1_fa : f 1 * f a * f 1 = f a := by rw [← map_mul, ← map_mul, one_mul, mul_one]
  have hfa_le : f a ≤ r • f 1 := by
    have hc := star_left_conjugate_le_conjugate hfa_le_r (f 1)
    rwa [hf1_sa.star_eq, hf1_fa, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, hf1_mul] at hc
  have hsub_nonneg : 0 ≤ r • f 1 - f a := sub_nonneg.mpr hfa_le
  have hsub_le : r • f 1 - f a ≤ r • f 1 := sub_le_self _ hfa
  have hf1_norm_le : ‖f 1‖ ≤ 1 := by
    rw [NonUnitalStarAlgHom.norm_map f hf 1]
    rcases subsingleton_or_nontrivial A with _ | _
    · rw [Subsingleton.elim (1 : A) 0, norm_zero]; exact zero_le_one
    · simp
  have hnorm_sub : ‖r • f 1 - f a‖ ≤ r := by
    calc ‖r • f 1 - f a‖ ≤ ‖r • f 1‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hsub_le hsub_nonneg
      _ = r * ‖f 1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hf1_norm_le hr_nonneg
      _ = r := mul_one r
  have hf_sub : f (r • (1 : A) - a) = r • f 1 - f a := by
    rw [map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul]
  have hnorm_a : ‖r • (1 : A) - a‖ ≤ r := by
    rwa [← NonUnitalStarAlgHom.norm_map f hf, hf_sub]
  have hsa_sub : IsSelfAdjoint (r • (1 : A) - a) := by
    refine IsSelfAdjoint.sub ?_ hsa
    rw [isSelfAdjoint_iff, star_smul, star_trivial, star_one]
  have hle : r • (1 : A) - a ≤ r • (1 : A) := by
    calc r • (1 : A) - a ≤ algebraMap ℝ A ‖r • (1 : A) - a‖ := hsa_sub.le_algebraMap_norm_self
      _ ≤ algebraMap ℝ A r := algebraMap_real_le hnorm_a
      _ = r • (1 : A) := Algebra.algebraMap_eq_smul_one r
  have h1 : r • (1 : A) ≤ r • (1 : A) + a := by
    simpa [sub_add_cancel] using add_le_add_right hle a
  simpa using add_le_add_left h1 (-(r • (1 : A)))

private lemma map_nonneg_of_nonUnitalStarAlgHom {A B : Type*}
    [NonUnitalRing A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [PartialOrder B] [StarOrderedRing B] [Module ℂ B]
    (f : A →⋆ₙₐ[ℂ] B) {a : A} (ha : 0 ≤ a) : 0 ≤ f a := by
  rw [StarOrderedRing.nonneg_iff] at ha ⊢
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨s, rfl⟩
    exact AddSubmonoid.subset_closure ⟨f s, by rw [map_mul, map_star]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

private lemma map_cstarMatrix_nonneg_iff_of_injective {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f) {n : Type*} [Fintype n]
    (M : CStarMatrix n n A) : 0 ≤ M.map f ↔ 0 ≤ M := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ map_nonneg (CStarMatrix.mapₙₐ (n := n) f) h⟩
  have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := n) f) := fun X Y hXY ↦ by
    ext i j; exact hf (CStarMatrix.ext_iff.mpr hXY i j)
  exact nonneg_of_map_nonneg_of_injective (CStarMatrix.mapₙₐ (n := n) f) hinj h

private lemma starProjection_range_eq_of_isStarProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : H →L[ℂ] H} (hp : IsStarProjection p)
    [CompleteSpace (LinearMap.range p.toLinearMap)] :
    (LinearMap.range p.toLinearMap).starProjection = p := by
  let L : Submodule ℂ H := LinearMap.range p.toLinearMap
  have hp_idem : ∀ x : H, p (p x) = p x := DFunLike.congr_fun hp.isIdempotentElem.eq
  have hp_adj : p.adjoint = p := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq]
  ext x
  have hmem : p x ∈ L := ⟨x, rfl⟩
  have horth : x - p x ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    change ⟪p z, x - p x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hp_adj, map_sub, hp_idem, sub_self,
      inner_zero_right]
  have h1 : L.starProjection (p x) = p x := Submodule.starProjection_eq_self_iff.mpr hmem
  have h2 : L.starProjection (x - p x) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff L).mpr horth
  calc L.starProjection x = L.starProjection (p x + (x - p x)) := by rw [add_sub_cancel]
    _ = L.starProjection (p x) + L.starProjection (x - p x) := map_add _ _ _
    _ = p x := by rw [h1, h2, add_zero]

private lemma isClosed_range_of_isStarProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsClosed (LinearMap.range p.toLinearMap : Set H) := by
  have heq : (LinearMap.range p.toLinearMap : Set H) = {x : H | p x = x} := by
    ext x; refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
    rintro ⟨y, rfl⟩; exact DFunLike.congr_fun hp.isIdempotentElem.eq y
  rw [heq]
  exact isClosed_eq p.continuous continuous_id

end Helpers

/-! ### Section 1: Idempotent Rigidity and Arveson's Finite-Dimensional C⋆-Envelope Theorem -/

section ArvesonEnvelope

universe u w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Idempotent rigidity for irreducibly acting operator systems**: if `H` is finite-dimensional
and `S.ActsIrreducibly`, then every unital completely positive idempotent
`Ψ : S.cstarClosure →CP S.cstarClosure` fixing `S` pointwise equals the identity. -/
theorem idempotent_eq_id_of_actsIrreducibly [FiniteDimensional ℂ H]
    {S : OperatorSubsystem (H →L[ℂ] H)} (hS : S.ActsIrreducibly)
    (Ψ : S.cstarClosure →CP S.cstarClosure) (hΨ1 : Ψ 1 = 1)
    (hidem : ∀ c : S.cstarClosure, Ψ (Ψ c) = Ψ c)
    (hfix : ∀ s : S, Ψ ⟨s.1, S.subset_cstarClosure s.2⟩ = ⟨s.1, S.subset_cstarClosure s.2⟩)
    (c : S.cstarClosure) : Ψ c = c := by
  let W : StarSubalgebra ℂ S.cstarClosure :=
    { carrier := {a : S.cstarClosure | ∀ x : S.cstarClosure,
        Ψ x = 0 → Ψ (a * x) = 0 ∧ Ψ (x * a) = 0}
      mul_mem' := fun ha hb x hx ↦
        ⟨by rw [mul_assoc]; exact (ha _ (hb x hx).1).1,
         by rw [← mul_assoc]; exact (hb _ (ha x hx).2).2⟩
      one_mem' := fun x hx ↦ by simp [hx]
      add_mem' := fun ha hb x hx ↦
        ⟨by rw [add_mul, map_add, (ha x hx).1, (hb x hx).1, add_zero],
         by rw [mul_add, map_add, (ha x hx).2, (hb x hx).2, add_zero]⟩
      zero_mem' := fun x _ ↦ by simp
      algebraMap_mem' := fun r x hx ↦
        ⟨by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, hx, smul_zero],
         by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, hx, smul_zero]⟩
      star_mem' := fun {a} ha x hx ↦ by
        have hmap_star : ∀ y : S.cstarClosure, Ψ (star y) = star (Ψ y) := fun y ↦
          LinearMap.map_star_of_cstarMatrix_fin_two (Ψ : S.cstarClosure →ₗ[ℂ] S.cstarClosure)
            (fun M hM ↦ Ψ.map_cstarMatrix_nonneg M hM) y
        have hxstar : Ψ (star x) = 0 := by rw [hmap_star, hx, star_zero]
        refine ⟨?_, ?_⟩
        · have h := congrArg star (ha (star x) hxstar).2
          rwa [← hmap_star, star_mul, star_star, star_zero] at h
        · have h := congrArg star (ha (star x) hxstar).1
          rwa [← hmap_star, star_mul, star_star, star_zero] at h }
  have hW_top : W = ⊤ := by
    let W_H : StarSubalgebra ℂ (H →L[ℂ] H) := W.map S.cstarClosure.subtype
    have _ : FiniteDimensional ℂ W_H.toSubmodule :=
      FiniteDimensional.of_injective W_H.toSubmodule.subtype Subtype.val_injective
    have hW_H_closed : IsClosed (W_H : Set (H →L[ℂ] H)) :=
      W_H.toSubmodule.isClosed_of_finiteDimensional
    have hSW : (S : Set (H →L[ℂ] H)) ⊆ W_H := fun s hs ↦
      ⟨⟨s, S.subset_cstarClosure hs⟩,
       fun x hx ↦ Ψ.map_mul_eq_zero_of_idempotent hΨ1 hidem (hfix ⟨s, hs⟩) hx, rfl⟩
    have hle := S.cstarClosure_minimal hSW hW_H_closed
    exact top_unique fun a _ ↦ by
      obtain ⟨b, hbW, hba⟩ := hle a.2
      exact Subtype.ext hba ▸ hbW
  let I : TwoSidedIdeal S.cstarVonNeumannAlgebra :=
    TwoSidedIdeal.mk' {x : S.cstarVonNeumannAlgebra | Ψ ⟨x.1, x.2⟩ = 0}
      (show Ψ (⟨0, (0 : S.cstarVonNeumannAlgebra).2⟩ : S.cstarClosure) = 0 from map_zero Ψ)
      (fun {x y} hx hy ↦ show Ψ (⟨x.1, x.2⟩ + ⟨y.1, y.2⟩) = 0 by
        rw [map_add, show Ψ ⟨x.1, x.2⟩ = 0 from hx, show Ψ ⟨y.1, y.2⟩ = 0 from hy, add_zero])
      (fun {x} hx ↦ show Ψ (-⟨x.1, x.2⟩) = 0 by
        rw [map_neg, show Ψ ⟨x.1, x.2⟩ = 0 from hx, neg_zero])
      (fun {a x} hx ↦ ((hW_top.symm ▸ trivial : (⟨a.1, a.2⟩ : S.cstarClosure) ∈ W)
        ⟨x.1, x.2⟩ hx).1)
      (fun {x a} hx ↦ ((hW_top.symm ▸ trivial : (⟨a.1, a.2⟩ : S.cstarClosure) ∈ W)
        ⟨x.1, x.2⟩ hx).2)
  obtain ⟨z, hz_center, hz_proj, hz_ker⟩ :=
    VonNeumannAlgebra.exists_centralProj_of_twoSidedIdeal S.cstarVonNeumannAlgebra I
  have hz_mem : z ∈ S.cstarClosure := S.cstarVonNeumannAlgebra.center_le hz_center
  have hker_iff : ∀ a : S.cstarClosure, Ψ a = 0 ↔ (a : H →L[ℂ] H) * z = 0 := fun a ↦ by
    have h := hz_ker ⟨a.1, a.2⟩
    simpa [I, TwoSidedIdeal.mem_mk'] using h
  let zC : S.cstarClosure := ⟨z, hz_mem⟩
  have hΨ_mul_z : ∀ a : S.cstarClosure, Ψ (a * zC) = Ψ a := fun a ↦ by
    have h0 : ((a - a * zC : S.cstarClosure) : H →L[ℂ] H) * z = 0 := by
      change (a.1 - a.1 * z) * z = 0
      rw [sub_mul, mul_assoc, hz_proj.isIdempotentElem.eq, sub_self]
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact (hker_iff _).mpr h0)).symm
  have hz_eq_one : z = 1 := by
    by_contra hz_ne_one
    have hz_ne_zero : z ≠ 0 := by
      intro hz0
      have h10 : Ψ 1 = 0 := (hker_iff 1).mpr (by simp [hz0])
      rw [hΨ1] at h10
      have h10H : (1 : H →L[ℂ] H) = 0 := congrArg Subtype.val h10
      exact hz_ne_one (hz0.trans h10H.symm)
    let L : Submodule ℂ H := LinearMap.range z.toLinearMap
    have hL_closed : IsClosed (L : Set H) := isClosed_range_of_isStarProjection hz_proj
    have _ : CompleteSpace L := hL_closed.completeSpace_coe
    have hL_starProj : L.starProjection = z := starProjection_range_eq_of_isStarProjection hz_proj
    have hL_red : S.IsReducingSubspace L := by
      rw [isReducingSubspace_iff_commute_starProjection, hL_starProj]
      intro s hs
      exact VonNeumannAlgebra.mul_comm_of_mem_center hz_center (S.subset_cstarClosure hs)
    have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ hz_ne_zero <| by
      rw [← hL_starProj]
      ext x
      have h0 : L.starProjection x ∈ (⊥ : Submodule ℂ H) :=
        hbot ▸ Submodule.starProjection_apply_mem L x
      exact (Submodule.mem_bot ℂ).mp h0
    have hL_ne_top : L ≠ ⊤ := fun htop ↦ hz_ne_one <| by
      rw [← hL_starProj]
      ext x
      have hmem : x ∈ L := htop.symm ▸ trivial
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    have hcoe : IsCompleteOrderEmbedding (S.restrictSubspace L hL_red) := by
      intro k M
      refine ⟨fun hM ↦ S.isCompletelyPositive_restrictSubspace L hL_red k M hM, fun hML ↦ ?_⟩
      let _ : CompleteSpace L := hL_closed.completeSpace_coe
      let ι : (L →L[ℂ] L) →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
        { toFun := fun T ↦ (L.subtypeL.comp T).comp L.orthogonalProjectionOnto
          map_zero' := by ext x; simp
          map_add' := fun T₁ T₂ ↦ by ext x; simp
          map_smul' := fun c T ↦ by ext x; simp
          map_mul' := fun T₁ T₂ ↦ by
            ext x
            change (T₁ (T₂ (L.orthogonalProjectionOnto x)) : H) =
              (T₁ (L.orthogonalProjectionOnto (T₂ (L.orthogonalProjectionOnto x) : H)) : H)
            rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
          map_star' := fun T ↦ by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
            refine (ContinuousLinearMap.eq_adjoint_iff
              ((L.subtypeL.comp T.adjoint).comp L.orthogonalProjectionOnto)
              ((L.subtypeL.comp T).comp L.orthogonalProjectionOnto)).mpr fun x y ↦ ?_
            change ⟪(T.adjoint (L.orthogonalProjectionOnto x) : H), y⟫_ℂ =
              ⟪x, (T (L.orthogonalProjectionOnto y) : H)⟫_ℂ
            calc ⟪(T.adjoint (L.orthogonalProjectionOnto x) : H), y⟫_ℂ
                = ⟪L.starProjection (T.adjoint (L.orthogonalProjectionOnto x) : H), y⟫_ℂ := by
                    rw [Submodule.starProjection_eq_self_iff.mpr (T.adjoint _).2]
              _ = ⟪(T.adjoint (L.orthogonalProjectionOnto x) : H), L.starProjection y⟫_ℂ :=
                    Submodule.inner_starProjection_left_eq_right L _ y
              _ = ⟪T.adjoint (L.orthogonalProjectionOnto x), L.orthogonalProjectionOnto y⟫_ℂ := rfl
              _ = ⟪L.orthogonalProjectionOnto x, T (L.orthogonalProjectionOnto y)⟫_ℂ :=
                    ContinuousLinearMap.adjoint_inner_left T _ _
              _ = ⟪L.starProjection x, (T (L.orthogonalProjectionOnto y) : H)⟫_ℂ := rfl
              _ = ⟪x, L.starProjection (T (L.orthogonalProjectionOnto y) : H)⟫_ℂ :=
                    Submodule.inner_starProjection_left_eq_right L x _
              _ = ⟪x, (T (L.orthogonalProjectionOnto y) : H)⟫_ℂ := by
                    rw [Submodule.starProjection_eq_self_iff.mpr (T _).2] }
      have hι_restrict : ∀ s : S,
          ι (S.restrictSubspaceCLM L hL_red s) = s.1 * z := fun s ↦ by
        ext x
        change (s.1 (L.starProjection x)) = s.1 (z x)
        rw [hL_starProj]
      let Mz : CStarMatrix (Fin k) (Fin k) S.cstarClosure :=
        M.map fun s ↦ ⟨s.1, S.subset_cstarClosure s.2⟩ * zC
      have hMz_val : Mz.map S.cstarClosure.subtype.toNonUnitalStarAlgHom =
          CStarMatrix.mapₙₐ ι ((M.map (S.restrictSubspace L hL_red)).map
            (⊤ : OperatorSubsystem (L →L[ℂ] L)).subtype) := by
        refine CStarMatrix.ext fun i j ↦ ?_
        exact (hι_restrict (M i j)).symm
      have hMz_nonneg : 0 ≤ Mz :=
        (map_cstarMatrix_nonneg_iff_of_injective S.cstarClosure.subtype.toNonUnitalStarAlgHom
          Subtype.coe_injective (n := Fin k) Mz).mp
          (hMz_val ▸ map_nonneg_of_nonUnitalStarAlgHom (CStarMatrix.mapₙₐ ι) hML)
      have hΨMz : Mz.map Ψ = M.map fun s ↦ ⟨s.1, S.subset_cstarClosure s.2⟩ := by
        refine CStarMatrix.ext fun i j ↦ ?_
        simp [Mz, hΨ_mul_z, hfix]
      have hMc_nonneg : 0 ≤ M.map fun s : S ↦
          (⟨s.1, S.subset_cstarClosure s.2⟩ : S.cstarClosure) :=
        hΨMz ▸ Ψ.map_cstarMatrix_nonneg Mz hMz_nonneg
      have hval : (M.map fun s : S ↦ (⟨s.1, S.subset_cstarClosure s.2⟩ : S.cstarClosure)).map
          S.cstarClosure.subtype.toNonUnitalStarAlgHom = M.map S.subtype := by
        refine CStarMatrix.ext fun i j ↦ rfl
      rw [← hval]
      exact map_nonneg_of_nonUnitalStarAlgHom
        (CStarMatrix.mapₙₐ S.cstarClosure.subtype.toNonUnitalStarAlgHom) hMc_nonneg
    exact (actsIrreducibly_iff_not_isCompleteOrderEmbedding.mp hS)
      L hL_red hL_ne_bot hL_ne_top hcoe
  have hinj : ∀ a : S.cstarClosure, Ψ a = 0 → a = 0 := fun a ha ↦ by
    apply Subtype.ext
    have h := (hker_iff a).mp ha
    rwa [hz_eq_one, mul_one] at h
  exact (sub_eq_zero.mp (hinj (c - Ψ c) (by rw [map_sub, hidem, sub_self]))).symm

/-- Coordinatewise finite-dimensional Arveson extension into a finite-dimensional concrete
von Neumann algebra `M : VonNeumannAlgebra H`. -/
private theorem exists_cp_extension_into_finiteDim_vN [FiniteDimensional ℂ H]
    (M : VonNeumannAlgebra H) {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (E : OperatorSubsystem B) (Φ : E →ₗ[ℂ] M.toStarSubalgebra)
    (hΦ : ∀ (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) E),
      0 ≤ X.map E.subtype → 0 ≤ X.map Φ) :
    ∃ Ψ : B →CP M.toStarSubalgebra, ∀ x : E, Ψ (x : B) = Φ x := by
  classical
  obtain ⟨k, α, n, U, hαn, hM, -, -⟩ :=
    VonNeumannAlgebra.exists_spatialDecomposition_of_finiteDimensional M
  let toMat : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) →L[ℂ] EuclideanSpace ℂ (Fin (α i))) ≃⋆ₐ[ℂ]
        CStarMatrix (Fin (α i)) (Fin (α i)) ℂ := fun i ↦
    (continuousLinearMapStarAlgEquivCStarMatrix (EuclideanSpace ℂ (Fin (α i)))).trans
      (CStarMatrix.reindexₐ ℂ ℂ (finCongr (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := α i))))
  let fromBlocks : (∀ i : Fin k, CStarMatrix (Fin (α i)) (Fin (α i)) ℂ) →⋆ₐ[ℂ]
      M.toStarSubalgebra :=
    { toFun := fun f ↦
        ⟨(VonNeumannAlgebra.conjStarAlgEquiv U).symm
          (VonNeumannAlgebra.blockDiagOp k α n fun i ↦
            ((toMat i).symm (f i)).rTensor (EuclideanSpace ℂ (Fin (n i)))),
          (hM _).mpr ⟨fun i ↦ (toMat i).symm (f i),
            (VonNeumannAlgebra.conjStarAlgEquiv U).apply_symm_apply _⟩⟩
      map_one' := Subtype.ext <| by
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm _ = 1
        simp [VonNeumannAlgebra.blockDiagOp_one]
      map_mul' := fun f g ↦ Subtype.ext <| by
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm _ =
          (VonNeumannAlgebra.conjStarAlgEquiv U).symm _ *
          (VonNeumannAlgebra.conjStarAlgEquiv U).symm _
        rw [← map_mul, VonNeumannAlgebra.blockDiagOp_mul]
        congr 2; funext i; simp [ContinuousLinearMap.rTensor_mul]
      map_zero' := Subtype.ext <| by
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm _ = 0
        simp [VonNeumannAlgebra.blockDiagOp_zero]
      map_add' := fun f g ↦ Subtype.ext <| by
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm _ =
          (VonNeumannAlgebra.conjStarAlgEquiv U).symm _ +
          (VonNeumannAlgebra.conjStarAlgEquiv U).symm _
        rw [← map_add, VonNeumannAlgebra.blockDiagOp_add]
        congr 2; funext i; simp
      commutes' := fun c ↦ Subtype.ext <| by
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm
          (VonNeumannAlgebra.blockDiagOp k α n fun i ↦
            ((toMat i).symm ((algebraMap ℂ (∀ j : Fin k,
              CStarMatrix (Fin (α j)) (Fin (α j)) ℂ) c) i)).rTensor
                (EuclideanSpace ℂ (Fin (n i)))) =
          algebraMap ℂ (H →L[ℂ] H) c
        rw [Algebra.algebraMap_eq_smul_one]
        have heq0 : (fun i : Fin k ↦
            ((toMat i).symm ((c • (1 : ∀ j : Fin k,
              CStarMatrix (Fin (α j)) (Fin (α j)) ℂ)) i)).rTensor
                (EuclideanSpace ℂ (Fin (n i)))) =
            fun i : Fin k ↦ c • 1 := by
          funext i
          simp only [Pi.smul_apply, Pi.one_apply, map_smul, map_one,
            ContinuousLinearMap.rTensor_smul, ContinuousLinearMap.rTensor_one]
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm
          (VonNeumannAlgebra.blockDiagOp k α n fun i ↦
            ((toMat i).symm ((c • (1 : ∀ j : Fin k,
              CStarMatrix (Fin (α j)) (Fin (α j)) ℂ)) i)).rTensor
                (EuclideanSpace ℂ (Fin (n i)))) =
          c • (1 : H →L[ℂ] H)
        rw [heq0, ← VonNeumannAlgebra.blockDiagOp_smul, VonNeumannAlgebra.blockDiagOp_one,
          map_smul, map_one]
      map_star' := fun f ↦ Subtype.ext <| by
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm _ =
          star ((VonNeumannAlgebra.conjStarAlgEquiv U).symm _)
        rw [← map_star, VonNeumannAlgebra.blockDiagOp_star]
        congr 2; funext i
        rw [Pi.star_apply, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor] }
  have hfromBlocks_bij : Function.Bijective fromBlocks := by
    refine ⟨fun f g hfg ↦ ?_, fun a ↦ ?_⟩
    · have hdiag : VonNeumannAlgebra.blockDiagOp k α n
          (fun i ↦ ((toMat i).symm (f i)).rTensor (EuclideanSpace ℂ (Fin (n i)))) =
          VonNeumannAlgebra.blockDiagOp k α n
            (fun i ↦ ((toMat i).symm (g i)).rTensor (EuclideanSpace ℂ (Fin (n i)))) :=
        (VonNeumannAlgebra.conjStarAlgEquiv U).symm.injective (congrArg Subtype.val hfg)
      funext i
      have hi := congrFun (VonNeumannAlgebra.blockDiagOp_injective k α n hdiag) i
      apply (toMat i).symm.injective
      refine ContinuousLinearMap.ext fun x ↦ ?_
      let e0 : EuclideanSpace ℂ (Fin (n i)) :=
        EuclideanSpace.basisFun (Fin (n i)) ℂ ⟨0, (hαn i).2⟩
      have hv := DFunLike.congr_fun hi (x ⊗ₜ[ℂ] e0)
      rw [ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.rTensor_tmul] at hv
      have hsub : (((toMat i).symm (f i) x - (toMat i).symm (g i) x) ⊗ₜ[ℂ] e0) = 0 := by
        rw [TensorProduct.sub_tmul, sub_eq_zero]; exact hv
      have hnn := congrArg (fun z ↦ ⟪z, z⟫_ℂ) hsub
      rw [TensorProduct.inner_tmul, orthonormal_iff_ite.mp
        (EuclideanSpace.basisFun (Fin (n i)) ℂ).orthonormal] at hnn
      simp only [↓reduceIte, mul_one, inner_zero_right] at hnn
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hnn)
    · obtain ⟨A, hA⟩ := (hM a.1).mp a.2
      refine ⟨fun i ↦ toMat i (A i), Subtype.ext ?_⟩
      change (VonNeumannAlgebra.conjStarAlgEquiv U).symm _ = a.1
      simp only [StarAlgEquiv.symm_apply_apply]
      rw [← hA, StarAlgEquiv.symm_apply_apply]
  let eBlk : M.toStarSubalgebra ≃⋆ₐ[ℂ] ∀ i : Fin k, CStarMatrix (Fin (α i)) (Fin (α i)) ℂ :=
    (StarAlgEquiv.ofBijective fromBlocks hfromBlocks_bij).symm
  have hex : ∀ i : Fin k, ∃ Ψi : B →CP CStarMatrix (Fin (α i)) (Fin (α i)) ℂ,
      ∀ x : E, Ψi (x : B) = eBlk (Φ x) i := fun i ↦ by
    let evi : (∀ j : Fin k, CStarMatrix (Fin (α j)) (Fin (α j)) ℂ) →⋆ₐ[ℂ]
        CStarMatrix (Fin (α i)) (Fin (α i)) ℂ :=
      Pi.evalStarAlgHom ℂ (fun j ↦ CStarMatrix (Fin (α j)) (Fin (α j)) ℂ) i
    let Φi : E →ₗ[ℂ] CStarMatrix (Fin (α i)) (Fin (α i)) ℂ :=
      (evi.comp eBlk.toStarAlgHom).toAlgHom.toLinearMap.comp Φ
    refine exists_completelyPositive_extension_cstarMatrix E Φi fun m X hX ↦ ?_
    have heq : X.map Φi = CStarMatrix.mapₙₐ
        (evi.comp eBlk.toStarAlgHom).toNonUnitalStarAlgHom (X.map Φ) := by ext p q; rfl
    rw [heq]
    let f₀ : M.toStarSubalgebra →⋆ₙₐ[ℂ] CStarMatrix (Fin (α i)) (Fin (α i)) ℂ :=
      (evi.comp eBlk.toStarAlgHom).toNonUnitalStarAlgHom
    exact map_nonneg_of_nonUnitalStarAlgHom (CStarMatrix.mapₙₐ f₀) (hΦ m X hX)
  choose Ψi hΨi using hex
  let Ψ : B →CP M.toStarSubalgebra :=
    { toLinearMap :=
        { toFun := fun b ↦ eBlk.symm (fun i ↦ Ψi i b)
          map_add' := fun b₁ b₂ ↦ by
            rw [← map_add]; congr 1; funext i; exact map_add (Ψi i) b₁ b₂
          map_smul' := fun c b ↦ by
            simp only [RingHom.id_apply, ← map_smul]; congr 1; funext i
            exact map_smul (Ψi i) c b }
      map_cstarMatrix_nonneg' := fun m X hX ↦ by
        let evalH : ∀ i : Fin k, M.toStarSubalgebra →⋆ₙₐ[ℂ]
            CStarMatrix (Fin (α i)) (Fin (α i)) ℂ := fun i ↦
          ((Pi.evalStarAlgHom ℂ (fun j ↦ CStarMatrix (Fin (α j)) (Fin (α j)) ℂ) i).comp
            eBlk.toStarAlgHom).toNonUnitalStarAlgHom
        have hpi : ∀ i : Fin k, 0 ≤ CStarMatrix.mapₙₐ (n := Fin m) (evalH i)
            (X.map fun b ↦ eBlk.symm (fun j ↦ Ψi j b)) := fun i ↦ by
          have heq : CStarMatrix.mapₙₐ (n := Fin m) (evalH i)
              (X.map fun b ↦ eBlk.symm (fun j ↦ Ψi j b)) = X.map (Ψi i) := by
            refine CStarMatrix.ext fun p q ↦ ?_
            simp [evalH]
          rw [heq]; exact (Ψi i).map_cstarMatrix_nonneg X hX
        let fMat : CStarMatrix (Fin m) (Fin m) M.toStarSubalgebra →⋆ₙₐ[ℂ]
            (∀ i : Fin k, CStarMatrix (Fin m) (Fin m)
              (CStarMatrix (Fin (α i)) (Fin (α i)) ℂ)) :=
          { toFun := fun Z i ↦ CStarMatrix.mapₙₐ (n := Fin m) (evalH i) Z
            map_zero' := funext fun i ↦ map_zero (CStarMatrix.mapₙₐ (n := Fin m) (evalH i))
            map_add' := fun Y Z ↦
              funext fun i ↦ map_add (CStarMatrix.mapₙₐ (n := Fin m) (evalH i)) Y Z
            map_smul' := fun c Z ↦
              funext fun i ↦ map_smul (CStarMatrix.mapₙₐ (n := Fin m) (evalH i)) c Z
            map_mul' := fun Y Z ↦
              funext fun i ↦ map_mul (CStarMatrix.mapₙₐ (n := Fin m) (evalH i)) Y Z
            map_star' := fun Z ↦
              funext fun i ↦ map_star (CStarMatrix.mapₙₐ (n := Fin m) (evalH i)) Z }
        have hfMat_inj : Function.Injective fMat := fun Y Z hYZ ↦ by
          refine CStarMatrix.ext fun p q ↦ eBlk.injective (funext fun i ↦ ?_)
          exact CStarMatrix.ext_iff.mpr (congrFun hYZ i) p q
        exact nonneg_of_map_nonneg_of_injective fMat hfMat_inj (Pi.le_def.mpr hpi) }
  refine ⟨Ψ, fun x ↦ ?_⟩
  change eBlk.symm (fun i ↦ Ψi i (x : B)) = Φ x
  have : (fun i ↦ Ψi i (x : B)) = eBlk (Φ x) := funext fun i ↦ hΨi i x
  rw [this, eBlk.symm_apply_apply]

/-- The canonical inclusion `S →ₗ[ℂ] (⊤ : OperatorSubsystem S.cstarClosure)` of an operator
subsystem into its generated C⋆-algebra. -/
def subtypeToCStarClosure (S : OperatorSubsystem (H →L[ℂ] H)) :
    S →ₗ[ℂ] (⊤ : OperatorSubsystem S.cstarClosure) where
  toFun s := ⟨⟨s.1, S.subset_cstarClosure s.2⟩, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem coe_subtypeToCStarClosure (S : OperatorSubsystem (H →L[ℂ] H)) (s : S) :
    ((S.subtypeToCStarClosure s : S.cstarClosure) : H →L[ℂ] H) = s.1 := rfl

/-- The canonical inclusion `S.subtypeToCStarClosure` is unital. -/
theorem isUnital_subtypeToCStarClosure (S : OperatorSubsystem (H →L[ℂ] H)) :
    IsUnital S.subtypeToCStarClosure := rfl

/-- The canonical inclusion `S.subtypeToCStarClosure` is a complete order embedding. -/
theorem isCompleteOrderEmbedding_subtypeToCStarClosure (S : OperatorSubsystem (H →L[ℂ] H)) :
    IsCompleteOrderEmbedding S.subtypeToCStarClosure := fun k M ↦ by
  have heq : ((M.map S.subtypeToCStarClosure).map
      (⊤ : OperatorSubsystem S.cstarClosure).subtype).map
      S.cstarClosure.subtype.toNonUnitalStarAlgHom = M.map S.subtype := by ext i j; rfl
  rw [← heq]
  exact map_cstarMatrix_nonneg_iff_of_injective S.cstarClosure.subtype.toNonUnitalStarAlgHom
    Subtype.coe_injective ((M.map S.subtypeToCStarClosure).map
      (⊤ : OperatorSubsystem S.cstarClosure).subtype)

/-- The inclusion `S.subtypeToCStarClosure` is a C⋆-extension of `S`. -/
theorem isCStarExtension_subtypeToCStarClosure (S : OperatorSubsystem (H →L[ℂ] H)) :
    IsCStarExtension S S.subtypeToCStarClosure := by
  refine ⟨S.isUnital_subtypeToCStarClosure, S.isCompleteOrderEmbedding_subtypeToCStarClosure, ?_⟩
  let A := (StarAlgebra.adjoin ℂ
    (Set.range fun x : S ↦ (S.subtypeToCStarClosure x : S.cstarClosure))).topologicalClosure
  have hcl : IsClosed (A.map S.cstarClosure.subtype : Set (H →L[ℂ] H)) := by
    have heq : (A.map S.cstarClosure.subtype : Set (H →L[ℂ] H)) =
        Subtype.val '' (A : Set S.cstarClosure) := rfl
    rw [heq]
    exact S.isClosed_cstarClosure.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      (StarSubalgebra.isClosed_topologicalClosure _)
  have hsub : (S : Set (H →L[ℂ] H)) ⊆ A.map S.cstarClosure.subtype := fun s hs ↦
    ⟨⟨s, S.subset_cstarClosure hs⟩,
      StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨⟨s, hs⟩, rfl⟩), rfl⟩
  have hle := S.cstarClosure_minimal hsub hcl
  exact top_unique fun c _ ↦ by
    obtain ⟨a, haA, hac⟩ := hle c.2
    exact Subtype.ext hac ▸ haA

private theorem exists_cp_extension_into_cstarClosure [FiniteDimensional ℂ H]
    (S : OperatorSubsystem (H →L[ℂ] H)) {B : Type w} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (E : OperatorSubsystem B) (Φ : E →ₗ[ℂ] S.cstarClosure)
    (hΦ : ∀ (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) E),
      0 ≤ X.map E.subtype → 0 ≤ X.map Φ) :
    ∃ Ψ : B →CP S.cstarClosure, ∀ x : E, Ψ (x : B) = Φ x :=
  exists_cp_extension_into_finiteDim_vN S.cstarVonNeumannAlgebra E Φ hΦ

/-- **Arveson's finite-dimensional C⋆-envelope theorem**: if `H` is finite-dimensional and
`S : OperatorSubsystem (H →L[ℂ] H)` acts irreducibly, then `S.cstarClosure` (with inclusion
`S.subtypeToCStarClosure`) satisfies Hamana's C⋆-envelope universal property at every universe
level. -/
theorem isCStarEnvelope_of_actsIrreducibly [FiniteDimensional ℂ H]
    {S : OperatorSubsystem (H →L[ℂ] H)} (hS : S.ActsIrreducibly) :
    IsCStarEnvelope.{u, u, w} S S.subtypeToCStarClosure := by
  refine ⟨S.isCStarExtension_subtypeToCStarClosure, fun B _ _ _ φ hφ1 hφS ↦ ?_⟩
  let φS : S →ₗ[ℂ] B := (φ : S.cstarClosure →ₗ[ℂ] B).comp
    ((⊤ : OperatorSubsystem S.cstarClosure).subtype.comp S.subtypeToCStarClosure)
  have hφS_inj : Function.Injective φS := fun _ _ hxy ↦ hφS.injective (Subtype.ext hxy)
  have hmap_star : ∀ c : S.cstarClosure, φ (star c) = star (φ c) := fun c ↦
    LinearMap.map_star_of_cstarMatrix_fin_two (φ : S.cstarClosure →ₗ[ℂ] B)
      (fun M hM ↦ φ.map_cstarMatrix_nonneg M hM) c
  let EB : OperatorSubsystem B :=
    { carrier := LinearMap.range φS
      one_mem' := ⟨1, by
        change φ ⟨(1 : H →L[ℂ] H), S.subset_cstarClosure S.one_mem'⟩ = 1
        exact hφ1⟩
      star_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨star x, hmap_star ⟨x.1, S.subset_cstarClosure x.2⟩⟩ }
  let eqv : S ≃ₗ[ℂ] EB := LinearEquiv.ofBijective φS.rangeRestrict
    ⟨fun _ _ h ↦ hφS_inj (congrArg Subtype.val h), φS.surjective_rangeRestrict⟩
  let ψ₀ : EB →ₗ[ℂ] S.cstarClosure :=
    ((⊤ : OperatorSubsystem S.cstarClosure).subtype.comp S.subtypeToCStarClosure).comp
      eqv.symm.toLinearMap
  have hψ₀_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) EB),
      0 ≤ M.map EB.subtype → 0 ≤ M.map ψ₀ := fun k M hM ↦ by
    let N : CStarMatrix (Fin k) (Fin k) S := M.map eqv.symm
    have hN_map : (N.map ((mapTop (φ : S.cstarClosure →ₗ[ℂ] B)).comp S.subtypeToCStarClosure)).map
        (⊤ : OperatorSubsystem B).subtype = M.map EB.subtype := by
      refine CStarMatrix.ext fun i j ↦ ?_
      exact congrArg Subtype.val (eqv.apply_symm_apply (M i j))
    have hN_pos : 0 ≤ N.map S.subtype := (hφS k N).mpr (by rw [hN_map]; exact hM)
    have hMψ : M.map ψ₀ = (N.map S.subtypeToCStarClosure).map
        (⊤ : OperatorSubsystem S.cstarClosure).subtype := by
      refine CStarMatrix.ext fun i j ↦ rfl
    rw [hMψ]
    exact (S.isCompleteOrderEmbedding_subtypeToCStarClosure k N).mp hN_pos
  obtain ⟨Θ, hΘ⟩ := exists_cp_extension_into_cstarClosure S EB ψ₀ hψ₀_cp
  have hΘφS : ∀ s : S,
      Θ (φ ⟨s.1, S.subset_cstarClosure s.2⟩) = ⟨s.1, S.subset_cstarClosure s.2⟩ := fun s ↦ by
    have hmem : φ ⟨s.1, S.subset_cstarClosure s.2⟩ ∈ EB := ⟨s, rfl⟩
    have h : Θ (φ ⟨s.1, S.subset_cstarClosure s.2⟩) =
        ψ₀ ⟨φ ⟨s.1, S.subset_cstarClosure s.2⟩, hmem⟩ :=
      hΘ ⟨φ ⟨s.1, S.subset_cstarClosure s.2⟩, hmem⟩
    have hinv : eqv.symm ⟨φ ⟨s.1, S.subset_cstarClosure s.2⟩, hmem⟩ = s :=
      eqv.symm_apply_apply s
    calc Θ (φ ⟨s.1, S.subset_cstarClosure s.2⟩) =
          ψ₀ ⟨φ ⟨s.1, S.subset_cstarClosure s.2⟩, hmem⟩ := h
      _ = ⟨s.1, S.subset_cstarClosure s.2⟩ := by
          change ((⊤ : OperatorSubsystem S.cstarClosure).subtype
            (S.subtypeToCStarClosure (eqv.symm ⟨φ ⟨s.1, S.subset_cstarClosure s.2⟩, hmem⟩))) = _
          rw [hinv]; rfl
  let Φ : S.cstarClosure →CP S.cstarClosure :=
    { toLinearMap := Θ.toLinearMap.comp (φ : S.cstarClosure →ₗ[ℂ] B)
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have heq : M.map (Θ.toLinearMap.comp (φ : S.cstarClosure →ₗ[ℂ] B)) =
            (M.map φ).map Θ := by refine CStarMatrix.ext fun i j ↦ rfl
        rw [heq]; exact Θ.map_cstarMatrix_nonneg _ (φ.map_cstarMatrix_nonneg M hM) }
  have hΦ1 : Φ 1 = 1 := by
    change Θ (φ (1 : S.cstarClosure)) = 1
    exact hΘφS 1
  have _ : FiniteDimensional ℂ S.cstarClosure :=
    FiniteDimensional.of_injective S.cstarClosure.toSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  obtain ⟨Ψ, hΨ1, hΨidem, hΦΨ, hΨfix⟩ := Φ.exists_idempotent_cesaro_cluster hΦ1
  have hΨid : ∀ c : S.cstarClosure, Ψ c = c :=
    idempotent_eq_id_of_actsIrreducibly hS Ψ hΨ1 hΨidem fun s ↦ hΨfix _ (hΘφS s)
  have hΦid : ∀ c : S.cstarClosure, Φ c = c := fun c ↦ by have h := hΦΨ c; rwa [hΨid c] at h
  intro k M
  refine ⟨fun hM ↦ isCompletelyPositive_mapTop φ k M hM, fun hMφ ↦ ?_⟩
  have h1 : (M.map (⊤ : OperatorSubsystem S.cstarClosure).subtype).map φ =
      (M.map (mapTop (φ : S.cstarClosure →ₗ[ℂ] B))).map (⊤ : OperatorSubsystem B).subtype := by
    refine CStarMatrix.ext fun i j ↦ rfl
  have h2 : ((M.map (⊤ : OperatorSubsystem S.cstarClosure).subtype).map φ).map Θ =
      M.map (⊤ : OperatorSubsystem S.cstarClosure).subtype := by
    refine CStarMatrix.ext fun i j ↦ ?_
    change Φ (M i j : S.cstarClosure) = (M i j : S.cstarClosure)
    exact hΦid _
  rw [← h2]; exact Θ.map_cstarMatrix_nonneg _ (by rw [h1]; exact hMφ)

private theorem exists_cp_lift_of_injective_rep [FiniteDimensional ℂ H]
    (S : OperatorSubsystem (H →L[ℂ] H))
    {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem B)) (hφ1 : IsUnital φ)
    (hφcoe : IsCompleteOrderEmbedding φ)
    {H_B : Type w} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (ρ : B →⋆ₐ[ℂ] (H_B →L[ℂ] H_B)) (hρ_inj : Function.Injective ρ) :
    ∃ (phiTilde : S.cstarClosure →CP (H_B →L[ℂ] H_B))
      (thetaHat : (H_B →L[ℂ] H_B) →CP S.cstarClosure),
      phiTilde 1 = 1 ∧
      (∀ s : S, phiTilde ⟨s.1, S.subset_cstarClosure s.2⟩ = ρ (φ s : B)) ∧
      (∀ s : S, thetaHat (ρ (φ s : B)) = ⟨s.1, S.subset_cstarClosure s.2⟩) := by
  let S_sub : Submodule ℂ S.cstarClosure :=
    LinearMap.range ((⊤ : OperatorSubsystem S.cstarClosure).subtype.comp S.subtypeToCStarClosure)
  have hS_sub_os : PaperLib.Submodule.IsOperatorSystem S_sub :=
    ⟨⟨1, rfl⟩, by rintro _ ⟨s, rfl⟩; exact ⟨star s, rfl⟩⟩
  let eqvS : S ≃ₗ[ℂ] S_sub := LinearEquiv.ofBijective
    (((⊤ : OperatorSubsystem S.cstarClosure).subtype.comp S.subtypeToCStarClosure).rangeRestrict)
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z : S_sub ↦ (z.1 : H →L[ℂ] H)) h),
     LinearMap.surjective_rangeRestrict _⟩
  let φ_H : S_sub →ₗ[ℂ] (H_B →L[ℂ] H_B) :=
    (ρ.toAlgHom.toLinearMap.comp ((⊤ : OperatorSubsystem B).subtype.comp φ)).comp
      eqvS.symm.toLinearMap
  have hφ_H_cp : PaperLib.Submodule.IsCompletelyPositiveOn S_sub φ_H := fun k M hM ↦ by
    let MS : CStarMatrix (Fin k) (Fin k) S := M.map eqvS.symm
    have hMS_pos : 0 ≤ MS.map S.subtype := by
      have heq : (M.map S_sub.subtype).map S.cstarClosure.subtype.toNonUnitalStarAlgHom =
          MS.map S.subtype := by
        refine CStarMatrix.ext fun i j ↦ ?_
        have h := congrArg (fun z : S_sub ↦ (z.1 : H →L[ℂ] H)) (eqvS.apply_symm_apply (M i j))
        exact h.symm
      rw [← heq]
      exact map_nonneg_of_nonUnitalStarAlgHom
        (CStarMatrix.mapₙₐ S.cstarClosure.subtype.toNonUnitalStarAlgHom) hM
    have hMB_pos : 0 ≤ (MS.map φ).map (⊤ : OperatorSubsystem B).subtype :=
      (hφcoe k MS).mp hMS_pos
    have heq : M.map φ_H = CStarMatrix.mapₙₐ ρ.toNonUnitalStarAlgHom
        ((MS.map φ).map (⊤ : OperatorSubsystem B).subtype) := by
      refine CStarMatrix.ext fun i j ↦ rfl
    rw [heq]
    exact map_nonneg_of_nonUnitalStarAlgHom (CStarMatrix.mapₙₐ ρ.toNonUnitalStarAlgHom) hMB_pos
  obtain ⟨phiTilde, hphiTilde_ext⟩ :=
    PaperLib.Submodule.exists_cp_extension_hilbert S_sub hS_sub_os φ_H hφ_H_cp
  have hphiTilde_S : ∀ s : S, phiTilde ⟨s.1, S.subset_cstarClosure s.2⟩ = ρ (φ s : B) :=
    fun s ↦ by
      have h := hphiTilde_ext (eqvS s)
      have hinv : eqvS.symm (eqvS s) = s := eqvS.symm_apply_apply s
      change phiTilde (eqvS s : S.cstarClosure) = ρ (φ s : B)
      rw [h]
      change ρ.toAlgHom.toLinearMap ((⊤ : OperatorSubsystem B).subtype (φ (eqvS.symm (eqvS s)))) =
        _
      rw [hinv]; rfl
  have hphiTilde1 : phiTilde 1 = 1 := by
    have h1 : (1 : S.cstarClosure) = ⟨((1 : S) : H →L[ℂ] H), S.subset_cstarClosure (1 : S).2⟩ := rfl
    rw [h1, hphiTilde_S 1, show φ 1 = 1 from hφ1]
    exact map_one ρ
  let φS_H : S →ₗ[ℂ] (H_B →L[ℂ] H_B) :=
    ρ.toAlgHom.toLinearMap.comp ((⊤ : OperatorSubsystem B).subtype.comp φ)
  have hφS_H_inj : Function.Injective φS_H := fun _ _ hxy ↦
    hφcoe.injective (Subtype.ext (hρ_inj hxy))
  let E_H : OperatorSubsystem (H_B →L[ℂ] H_B) :=
    { carrier := LinearMap.range φS_H
      one_mem' := ⟨1, by
        change ρ (φ 1 : B) = 1
        rw [show φ 1 = 1 from hφ1]
        exact map_one ρ⟩
      star_mem' := by
        rintro _ ⟨s, rfl⟩
        exact ⟨star s, by
          change ρ (φ (star s) : B) = star (ρ (φ s : B))
          have hstar : (φ (star s) : B) = star (φ s : B) :=
            congrArg Subtype.val (hφcoe.isCompletelyPositive.isPositive.map_star s)
          rw [hstar, map_star]⟩ }
  let eqvH : S ≃ₗ[ℂ] E_H := LinearEquiv.ofBijective φS_H.rangeRestrict
    ⟨fun _ _ h ↦ hφS_H_inj (congrArg Subtype.val h), φS_H.surjective_rangeRestrict⟩
  let ψ₀ : E_H →ₗ[ℂ] S.cstarClosure :=
    ((⊤ : OperatorSubsystem S.cstarClosure).subtype.comp S.subtypeToCStarClosure).comp
      eqvH.symm.toLinearMap
  have hψ₀_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) E_H),
      0 ≤ M.map E_H.subtype → 0 ≤ M.map ψ₀ := fun k M hM ↦ by
    let MS : CStarMatrix (Fin k) (Fin k) S := M.map eqvH.symm
    have hM_eq : ((MS.map φ).map (⊤ : OperatorSubsystem B).subtype).map ρ.toNonUnitalStarAlgHom =
        M.map E_H.subtype := by
      refine CStarMatrix.ext fun i j ↦ ?_
      exact congrArg Subtype.val (eqvH.apply_symm_apply (M i j))
    have hMB_pos : 0 ≤ (MS.map φ).map (⊤ : OperatorSubsystem B).subtype := by
      refine (map_cstarMatrix_nonneg_iff_of_injective ρ.toNonUnitalStarAlgHom hρ_inj _).mp ?_
      rw [hM_eq]
      exact hM
    have hMS_pos : 0 ≤ MS.map S.subtype := (hφcoe k MS).mpr hMB_pos
    have hMψ : M.map ψ₀ = (MS.map S.subtypeToCStarClosure).map
        (⊤ : OperatorSubsystem S.cstarClosure).subtype := by
      refine CStarMatrix.ext fun i j ↦ rfl
    rw [hMψ]
    exact (S.isCompleteOrderEmbedding_subtypeToCStarClosure k MS).mp hMS_pos
  obtain ⟨thetaHat, hthetaHat⟩ := exists_cp_extension_into_cstarClosure S E_H ψ₀ hψ₀_cp
  have hthetaHat_S : ∀ s : S, thetaHat (ρ (φ s : B)) = ⟨s.1, S.subset_cstarClosure s.2⟩ :=
    fun s ↦ by
      have hmem : ρ (φ s : B) ∈ E_H := ⟨s, rfl⟩
      have h : thetaHat (ρ (φ s : B)) = ψ₀ ⟨ρ (φ s : B), hmem⟩ :=
        hthetaHat ⟨ρ (φ s : B), hmem⟩
      have hinv : eqvH.symm ⟨ρ (φ s : B), hmem⟩ = s := eqvH.symm_apply_apply s
      calc thetaHat (ρ (φ s : B)) = ψ₀ ⟨ρ (φ s : B), hmem⟩ := h
        _ = ⟨s.1, S.subset_cstarClosure s.2⟩ := by
            change ((⊤ : OperatorSubsystem S.cstarClosure).subtype
              (S.subtypeToCStarClosure (eqvH.symm ⟨ρ (φ s : B), hmem⟩))) = _
            rw [hinv]; rfl
  exact ⟨phiTilde, thetaHat, hphiTilde1, hphiTilde_S, hthetaHat_S⟩

private theorem exists_unique_starAlgHom_of_injective_rep [FiniteDimensional ℂ H]
    {S : OperatorSubsystem (H →L[ℂ] H)} (hS : S.ActsIrreducibly)
    {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem B)) (hφ1 : IsUnital φ)
    (hφcoe : IsCompleteOrderEmbedding φ)
    (hgen : (StarAlgebra.adjoin ℂ (Set.range fun x : S ↦ (φ x : B))).topologicalClosure = ⊤)
    {H_B : Type w} [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (ρ : B →⋆ₐ[ℂ] (H_B →L[ℂ] H_B)) (hρ_inj : Function.Injective ρ) :
    ∃! π : B →⋆ₐ[ℂ] S.cstarClosure,
      Function.Surjective π ∧ ∀ x : S, (π (φ x) : H →L[ℂ] H) = x := by
  obtain ⟨phiTilde, thetaHat, hphiTilde1, hphiTilde_S, hthetaHat_S⟩ :=
    exists_cp_lift_of_injective_rep S φ hφ1 hφcoe ρ hρ_inj
  let Φ : S.cstarClosure →CP S.cstarClosure :=
    { toLinearMap := thetaHat.toLinearMap.comp phiTilde.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have heq : M.map (thetaHat.toLinearMap.comp phiTilde.toLinearMap) =
            (M.map phiTilde).map thetaHat := by refine CStarMatrix.ext fun i j ↦ rfl
        rw [heq]; exact thetaHat.map_cstarMatrix_nonneg _ (phiTilde.map_cstarMatrix_nonneg M hM) }
  have hΦ_S : ∀ s : S, Φ ⟨s.1, S.subset_cstarClosure s.2⟩ = ⟨s.1, S.subset_cstarClosure s.2⟩ :=
    fun s ↦ by change thetaHat (phiTilde ⟨s.1, S.subset_cstarClosure s.2⟩) = _
               rw [hphiTilde_S, hthetaHat_S]
  have hΦ1 : Φ 1 = 1 := by
    change thetaHat (phiTilde (1 : S.cstarClosure)) = 1
    exact hΦ_S 1
  have _ : FiniteDimensional ℂ S.cstarClosure :=
    FiniteDimensional.of_injective S.cstarClosure.toSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  obtain ⟨Ψ, hΨ1, hΨidem, hΦΨ, hΨfix⟩ := Φ.exists_idempotent_cesaro_cluster hΦ1
  have hΨid : ∀ c : S.cstarClosure, Ψ c = c :=
    idempotent_eq_id_of_actsIrreducibly hS Ψ hΨ1 hΨidem fun s ↦ hΨfix _ (hΦ_S s)
  have hΦid : ∀ c : S.cstarClosure, thetaHat (phiTilde c) = c := fun c ↦ by
    have h := hΦΨ c; rwa [hΨid c] at h
  let Θ_B : B →CP (H →L[ℂ] H) :=
    { toLinearMap := (S.cstarClosure.subtype.toAlgHom.toLinearMap.comp thetaHat.toLinearMap).comp
        ρ.toAlgHom.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have heq : M.map ((S.cstarClosure.subtype.toAlgHom.toLinearMap.comp
            thetaHat.toLinearMap).comp ρ.toAlgHom.toLinearMap) =
            CStarMatrix.mapₙₐ S.cstarClosure.subtype.toNonUnitalStarAlgHom
              ((CStarMatrix.mapₙₐ ρ.toNonUnitalStarAlgHom M).map thetaHat) := by
          refine CStarMatrix.ext fun i j ↦ rfl
        rw [heq]
        exact map_nonneg_of_nonUnitalStarAlgHom _
          (thetaHat.map_cstarMatrix_nonneg _ (map_nonneg_of_nonUnitalStarAlgHom _ hM)) }
  have hΘ_B1 : Θ_B 1 = 1 := by
    change (thetaHat (ρ 1) : H →L[ℂ] H) = 1
    rw [map_one, ← hphiTilde1, hΦid 1]; rfl
  have hΘ_B_S : ∀ s : S, Θ_B (φ s : B) = s.1 := fun s ↦ by
    change (thetaHat (ρ (φ s : B)) : H →L[ℂ] H) = s.1; rw [hthetaHat_S]
  have hmult_S : ∀ s : S, (φ s : B) ∈ Θ_B.starMultiplicativeDomain hΘ_B1 := fun s ↦ by
    have hstep : ∀ t : S, Θ_B (star (φ t : B) * (φ t : B)) =
        star (Θ_B (φ t : B)) * Θ_B (φ t : B) := fun t ↦ by
      set b : B := (φ t : B)
      set c : S.cstarClosure := ⟨t.1, S.subset_cstarClosure t.2⟩
      have hlb : star (Θ_B b) * Θ_B b ≤ Θ_B (star b * b) := Θ_B.star_map_mul_map_le hΘ_B1 b
      have hks : star (phiTilde c) * phiTilde c ≤ phiTilde (star c * c) :=
        phiTilde.star_map_mul_map_le hphiTilde1 c
      rw [hphiTilde_S t, ← map_star, ← map_mul] at hks
      have hub_sub : thetaHat (ρ (star b * b)) ≤ star c * c := by
        have hm := OrderHomClass.mono thetaHat hks
        rwa [hΦid (star c * c)] at hm
      have hub : Θ_B (star b * b) ≤ star (Θ_B b) * Θ_B b := by
        change (thetaHat (ρ (star b * b)) : H →L[ℂ] H) ≤ star (Θ_B b) * Θ_B b
        rw [hΘ_B_S t]
        exact hub_sub
      exact le_antisymm hub hlb
    rw [CompletelyPositiveMap.mem_starMultiplicativeDomain_iff]
    refine ⟨hstep s, ?_⟩
    have h := hstep (star s)
    have hstar : (φ (star s) : B) = star (φ s : B) :=
      congrArg Subtype.val (hφcoe.isCompletelyPositive.isPositive.map_star s)
    rw [hstar, star_star, Θ_B.map_star_eq, star_star] at h
    exact h
  have hdom_closed : IsClosed (Θ_B.starMultiplicativeDomain hΘ_B1 : Set B) := by
    have heq : (Θ_B.starMultiplicativeDomain hΘ_B1 : Set B) =
        {b : B | Θ_B (star b * b) = star (Θ_B b) * Θ_B b} ∩
        {b : B | Θ_B (b * star b) = Θ_B b * star (Θ_B b)} := by
      ext b; simp
    rw [heq]
    exact (isClosed_eq (Θ_B.continuous.comp (continuous_star.mul continuous_id))
      ((continuous_star.comp Θ_B.continuous).mul Θ_B.continuous)).inter
      (isClosed_eq (Θ_B.continuous.comp (continuous_id.mul continuous_star))
        (Θ_B.continuous.mul (continuous_star.comp Θ_B.continuous)))
  have hdom_top : Θ_B.starMultiplicativeDomain hΘ_B1 = ⊤ :=
    top_unique <| hgen ▸ StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le <| by rintro _ ⟨s, rfl⟩; exact hmult_S s) hdom_closed
  have hΘ_B_mul : ∀ b₁ b₂ : B, Θ_B (b₁ * b₂) = Θ_B b₁ * Θ_B b₂ := fun b₁ b₂ ↦ by
    have hb₂ : b₂ ∈ Θ_B.starMultiplicativeDomain hΘ_B1 := by rw [hdom_top]; trivial
    exact (Θ_B.map_star_mul_self_eq_iff_forall_map_mul hΘ_B1 b₂).mp
      ((Θ_B.mem_starMultiplicativeDomain_iff hΘ_B1 b₂).mp hb₂).1 b₁
  let π : B →⋆ₐ[ℂ] S.cstarClosure :=
    { toFun := fun b ↦ thetaHat (ρ b)
      map_one' := Subtype.ext hΘ_B1
      map_mul' := fun b₁ b₂ ↦ Subtype.ext (hΘ_B_mul b₁ b₂)
      map_zero' := Subtype.ext (by
        change (thetaHat (ρ 0) : H →L[ℂ] H) = 0; rw [map_zero, map_zero]; rfl)
      map_add' := fun b₁ b₂ ↦ Subtype.ext (by
        change (thetaHat (ρ (b₁ + b₂)) : H →L[ℂ] H) =
          (thetaHat (ρ b₁) : H →L[ℂ] H) + (thetaHat (ρ b₂) : H →L[ℂ] H)
        rw [map_add, map_add]; rfl)
      commutes' := fun c ↦ Subtype.ext <| by
        change Θ_B (algebraMap ℂ B c) = algebraMap ℂ (H →L[ℂ] H) c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hΘ_B1]
      map_star' := fun b ↦ Subtype.ext (Θ_B.map_star_eq b) }
  have hπ_S : ∀ x : S, (π (φ x) : H →L[ℂ] H) = x := fun x ↦ hΘ_B_S x
  have hπ_surj : Function.Surjective π := by
    let R_H : StarSubalgebra ℂ (H →L[ℂ] H) := π.range.map S.cstarClosure.subtype
    have _ : FiniteDimensional ℂ R_H.toSubmodule :=
      FiniteDimensional.of_injective R_H.toSubmodule.subtype Subtype.val_injective
    have hR_closed : IsClosed (R_H : Set (H →L[ℂ] H)) :=
      R_H.toSubmodule.isClosed_of_finiteDimensional
    have hSR : (S : Set (H →L[ℂ] H)) ⊆ R_H := fun s hs ↦
      ⟨π (φ ⟨s, hs⟩), ⟨φ ⟨s, hs⟩, rfl⟩, hπ_S ⟨s, hs⟩⟩
    have hle := S.cstarClosure_minimal hSR hR_closed
    intro c
    obtain ⟨a, ⟨b, rfl⟩, hba⟩ := hle c.2
    exact ⟨b, Subtype.ext hba⟩
  refine ⟨π, ⟨hπ_surj, hπ_S⟩, fun π' ⟨_, hπ'_S⟩ ↦ ?_⟩
  let EqA : StarSubalgebra ℂ B :=
    { carrier := {b : B | π' b = π b}
      mul_mem' := fun ha hb ↦ by
        change π' (_ * _) = π (_ * _)
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by change π' 1 = π 1; rw [map_one, map_one]
      add_mem' := fun ha hb ↦ by
        change π' (_ + _) = π (_ + _)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by change π' 0 = π 0; rw [map_zero, map_zero]
      algebraMap_mem' := fun c ↦ by
        change π' (algebraMap ℂ B c) = π (algebraMap ℂ B c)
        rw [AlgHomClass.commutes, AlgHomClass.commutes]
      star_mem' := fun ha ↦ by
        change π' (star _) = π (star _)
        rw [map_star, map_star, ha] }
  have hEqA_closed : IsClosed (EqA : Set B) :=
    isClosed_eq
      (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π').continuous
      (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π).continuous
  have hEqA_top : EqA = ⊤ :=
    top_unique <| hgen ▸ StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le <| by
        rintro _ ⟨s, rfl⟩; exact Subtype.ext ((hπ'_S s).trans (hπ_S s).symm)) hEqA_closed
  exact StarAlgHom.ext fun b ↦ (hEqA_top.symm ▸ trivial : b ∈ EqA)

/-- **Universal surjective `⋆`-homomorphism from any C⋆-extension**: if `H` is finite-dimensional,
`S.ActsIrreducibly`, and `(B, φ)` is any C⋆-extension of `S`, then there exists a unique surjective
unital `⋆`-algebra homomorphism `π : B →⋆ₐ[ℂ] S.cstarClosure` satisfying `(π (φ x) : H →L[ℂ] H) = x`
for all `x : S`. -/
theorem exists_unique_starAlgHom_of_actsIrreducibly [FiniteDimensional ℂ H]
    {S : OperatorSubsystem (H →L[ℂ] H)} (hS : S.ActsIrreducibly)
    {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem B)) (hφ1 : IsUnital φ)
    (hφcoe : IsCompleteOrderEmbedding φ)
    (hgen : (StarAlgebra.adjoin ℂ (Set.range fun x : S ↦ (φ x : B))).topologicalClosure = ⊤) :
    ∃! π : B →⋆ₐ[ℂ] S.cstarClosure,
      Function.Surjective π ∧ ∀ x : S, (π (φ x) : H →L[ℂ] H) = x :=
  exists_unique_starAlgHom_of_injective_rep hS φ hφ1 hφcoe hgen
    (CStarAlgebra.unitalGelfandNaimarkRep B) (CStarAlgebra.injective_unitalGelfandNaimarkRep B)

end ArvesonEnvelope

/-! ### Section 2: Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- The $2 \times 2$ Toeplitz concrete operator subsystem on `EuclideanSpace ℂ (Fin 2)`:
operators whose diagonal matrix entries in the standard orthonormal basis coincide. -/
def toeplitzCLMFinTwo :
    OperatorSubsystem (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  carrier :=
    { carrier := {T | ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0,
          T (EuclideanSpace.basisFun (Fin 2) ℂ 0)⟫_ℂ =
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ 1,
          T (EuclideanSpace.basisFun (Fin 2) ℂ 1)⟫_ℂ}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, add_apply, inner_add_right] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply,
          inner_smul_right] at ha ⊢
        rw [ha] }
  one_mem' := by simp
  star_mem' := fun {T} hT ↦ by
    change ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0,
        T.adjoint (EuclideanSpace.basisFun (Fin 2) ℂ 0)⟫_ℂ =
      ⟪EuclideanSpace.basisFun (Fin 2) ℂ 1,
        T.adjoint (EuclideanSpace.basisFun (Fin 2) ℂ 1)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm _ (EuclideanSpace.basisFun (Fin 2) ℂ 0),
      ← inner_conj_symm _ (EuclideanSpace.basisFun (Fin 2) ℂ 1)]
    exact congrArg (starRingEnd ℂ) hT

@[simp, grind =] theorem mem_toeplitzCLMFinTwo
    {T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} :
    T ∈ toeplitzCLMFinTwo ↔
      ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0, T (EuclideanSpace.basisFun (Fin 2) ℂ 0)⟫_ℂ =
      ⟪EuclideanSpace.basisFun (Fin 2) ℂ 1, T (EuclideanSpace.basisFun (Fin 2) ℂ 1)⟫_ℂ := Iff.rfl

/-- `toeplitzCLMFinTwo` generates all of `B(ℂ²)` as a C⋆-algebra. -/
theorem cstarClosure_toeplitzCLMFinTwo : toeplitzCLMFinTwo.cstarClosure = ⊤ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let E : Fin 2 → Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun i j ↦ InnerProductSpace.rankOne ℂ (b i) (b j)
  have hE_apply : ∀ i j k : Fin 2, E i j (b k) = if j = k then b i else 0 := fun i j k ↦ by
    simp [E, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
  have hE_mul : ∀ i j k l : Fin 2, E i j * E k l = if j = k then E i l else 0 := fun i j k l ↦ by
    apply ContinuousLinearMap.coe_inj.mp
    refine b.toBasis.ext fun m ↦ ?_
    change E i j (E k l (b m)) = (if j = k then E i l else 0) (b m)
    rw [hE_apply]
    by_cases hlm : l = m
    · subst hlm
      simp only [↓reduceIte, hE_apply]
      by_cases hjk : j = k <;> simp [hjk, hE_apply]
    · simp only [hlm, ↓reduceIte, map_zero]
      by_cases hjk : j = k <;> simp [hjk, hE_apply, hlm]
  have hE01 : E 0 1 ∈ toeplitzCLMFinTwo := by
    rw [mem_toeplitzCLMFinTwo, hE_apply, hE_apply]
    simp only [one_ne_zero, ↓reduceIte, inner_zero_right]
    exact (b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)).symm
  have hE10 : E 1 0 ∈ toeplitzCLMFinTwo := by
    rw [mem_toeplitzCLMFinTwo, hE_apply, hE_apply]
    simp only [zero_ne_one, ↓reduceIte, inner_zero_right]
    exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have hE00 : E 0 0 ∈ toeplitzCLMFinTwo.cstarClosure := by
    have h : E 0 1 * E 1 0 = E 0 0 := by rw [hE_mul]; simp
    rw [← h]
    exact toeplitzCLMFinTwo.cstarClosure.mul_mem (toeplitzCLMFinTwo.subset_cstarClosure hE01)
      (toeplitzCLMFinTwo.subset_cstarClosure hE10)
  have hE11 : E 1 1 ∈ toeplitzCLMFinTwo.cstarClosure := by
    have h : E 1 0 * E 0 1 = E 1 1 := by rw [hE_mul]; simp
    rw [← h]
    exact toeplitzCLMFinTwo.cstarClosure.mul_mem (toeplitzCLMFinTwo.subset_cstarClosure hE10)
      (toeplitzCLMFinTwo.subset_cstarClosure hE01)
  have hE_mem : ∀ i j : Fin 2, E i j ∈ toeplitzCLMFinTwo.cstarClosure := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact hE00
    · exact toeplitzCLMFinTwo.subset_cstarClosure hE01
    · exact toeplitzCLMFinTwo.subset_cstarClosure hE10
    · exact hE11
  refine top_unique fun T _ ↦ ?_
  have hexp : T = ∑ i : Fin 2, ∑ j : Fin 2, ⟪b i, T (b j)⟫_ℂ • E i j := by
    apply ContinuousLinearMap.coe_inj.mp
    refine b.toBasis.ext fun k ↦ ?_
    have hr := (b.sum_repr' (T (b k))).symm
    have hev : (∑ i : Fin 2, ∑ j : Fin 2, ⟪b i, T (b j)⟫_ℂ • E i j) (b k) =
        ∑ i : Fin 2, ⟪b i, T (b k)⟫_ℂ • b i := by
      simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, hE_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases k <;> simp
    exact hr.trans hev.symm
  rw [hexp]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ SMulMemClass.smul_mem _ (hE_mem i j)

/-- Positive witness: `toeplitzCLMFinTwo` acts irreducibly on `EuclideanSpace ℂ (Fin 2)`. -/
theorem actsIrreducibly_toeplitzCLMFinTwo : toeplitzCLMFinTwo.ActsIrreducibly :=
  actsIrreducibly_of_cstarClosure_eq_top cstarClosure_toeplitzCLMFinTwo

/-- The concrete multiplier algebra of `toeplitzCLMFinTwo` consists solely of scalar multiples of
the identity (`⊥`). -/
theorem multiplierAlgebra_toeplitzCLMFinTwo_eq_bot :
    toeplitzCLMFinTwo.multiplierAlgebra = ⊥ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let E : Fin 2 → Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun i j ↦ InnerProductSpace.rankOne ℂ (b i) (b j)
  have hE_apply : ∀ i j k : Fin 2, E i j (b k) = if j = k then b i else 0 := fun i j k ↦ by
    simp [E, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
  have hE01 : E 0 1 ∈ toeplitzCLMFinTwo := by
    rw [mem_toeplitzCLMFinTwo, hE_apply, hE_apply]
    simp only [one_ne_zero, ↓reduceIte, inner_zero_right]
    exact (b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)).symm
  have hE10 : E 1 0 ∈ toeplitzCLMFinTwo := by
    rw [mem_toeplitzCLMFinTwo, hE_apply, hE_apply]
    simp only [zero_ne_one, ↓reduceIte, inner_zero_right]
    exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  refine le_antisymm (fun a ha ↦ ?_) bot_le
  have haS : a ∈ toeplitzCLMFinTwo := toeplitzCLMFinTwo.multiplierAlgebra_subset_carrier ha
  have h00_11 : ⟪b 0, a (b 0)⟫_ℂ = ⟪b 1, a (b 1)⟫_ℂ := mem_toeplitzCLMFinTwo.mp haS
  have h10_zero : ⟪b 1, a (b 0)⟫_ℂ = 0 := by
    have h := mem_toeplitzCLMFinTwo.mp (ha.2.1 (E 0 1) hE01)
    change ⟪b 0, a (E 0 1 (b 0))⟫_ℂ = ⟪b 1, a (E 0 1 (b 1))⟫_ℂ at h
    rw [hE_apply, hE_apply] at h; simpa using h.symm
  have h01_zero : ⟪b 0, a (b 1)⟫_ℂ = 0 := by
    have h := mem_toeplitzCLMFinTwo.mp (ha.2.1 (E 1 0) hE10)
    change ⟪b 0, a (E 1 0 (b 0))⟫_ℂ = ⟪b 1, a (E 1 0 (b 1))⟫_ℂ at h
    rw [hE_apply, hE_apply] at h; simpa using h
  refine StarSubalgebra.mem_bot.mpr ⟨⟪b 0, a (b 0)⟫_ℂ, ?_⟩
  apply ContinuousLinearMap.coe_inj.mp
  refine b.toBasis.ext fun k ↦ ?_
  change (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    ⟪b 0, a (b 0)⟫_ℂ) (b k) = a (b k)
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    ← b.sum_repr' (a (b k)), Fin.sum_univ_two]
  fin_cases k
  · simp [h10_zero]
  · simp [h01_zero, h00_11]

/-- Negative witness: the scalar operator subsystem `ℂ · 1` on `EuclideanSpace ℂ (Fin 2)` does not
act irreducibly. -/
theorem not_actsIrreducibly_scalarFinTwo :
    ¬ (ofStarSubalgebra (⊥ : StarSubalgebra ℂ
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))).ActsIrreducibly := by
  let S := ofStarSubalgebra (⊥ : StarSubalgebra ℂ
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let L : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {b 0}
  have hL_closed : IsClosed (L : Set (EuclideanSpace ℂ (Fin 2))) := L.isClosed_of_finiteDimensional
  have : CompleteSpace L := hL_closed.completeSpace_coe
  have hL_red : S.IsReducingSubspace L := by
    rw [isReducingSubspace_iff_commute_starProjection]
    intro s hs
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hs
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Commute.one_right _).smul_right c
  have hb0_ne : b 0 ≠ 0 := b.orthonormal.ne_zero 0
  have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ hb0_ne <| by
    have : b 0 ∈ (⊥ : Submodule ℂ _) := hbot ▸ Submodule.subset_span rfl
    simpa using this
  have hL_ne_top : L ≠ ⊤ := fun htop ↦ by
    have hmem : b 1 ∈ L := htop.symm ▸ trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h := congrArg (fun v ↦ ⟪b 1, v⟫_ℂ) hc
    rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal] at h
    simp at h
  have hcoe : IsCompleteOrderEmbedding (S.restrictSubspace L hL_red) := by
    intro k M
    refine ⟨fun hM ↦ S.isCompletelyPositive_restrictSubspace L hL_red k M hM, fun hML ↦ ?_⟩
    have hscalar : ∀ i j : Fin k, ∃ c : ℂ,
        ((M i j : S) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        algebraMap ℂ _ c := fun i j ↦ by
      obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.mp (M i j).2
      exact ⟨c, hc.symm⟩
    choose C hC using hscalar
    let algMapH : ℂ →⋆ₐ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      { toAlgHom := Algebra.ofId ℂ _
        map_star' := fun c ↦ by
          change algebraMap ℂ _ (star c) = star (algebraMap ℂ _ c)
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one] }
    let algMapL : ℂ →⋆ₐ[ℂ] (L →L[ℂ] L) :=
      { toAlgHom := Algebra.ofId ℂ _
        map_star' := fun c ↦ by
          change algebraMap ℂ _ (star c) = star (algebraMap ℂ _ c)
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one] }
    have hM_eq : M.map S.subtype =
        (CStarMatrix.ofMatrix (Matrix.of C)).map algMapH.toNonUnitalStarAlgHom := by
      refine CStarMatrix.ext fun i j ↦ ?_
      exact hC i j
    have hML_eq : (M.map (S.restrictSubspace L hL_red)).map
        (⊤ : OperatorSubsystem (L →L[ℂ] L)).subtype =
        (CStarMatrix.ofMatrix (Matrix.of C)).map algMapL.toNonUnitalStarAlgHom := by
      refine CStarMatrix.ext fun i j ↦ ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      have h1 : (((M.map (S.restrictSubspace L hL_red)).map
          (⊤ : OperatorSubsystem (L →L[ℂ] L)).subtype i j) x : EuclideanSpace ℂ (Fin 2)) =
          ((M i j : S) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
            (x : EuclideanSpace ℂ (Fin 2)) := rfl
      rw [h1, hC i j]
      simp [algMapL, Algebra.algebraMap_eq_smul_one]
    have hinj : Function.Injective algMapL.toNonUnitalStarAlgHom := by
      intro c₁ c₂ h
      have h1 : (c₁ • (1 : L →L[ℂ] L)) = c₂ • (1 : L →L[ℂ] L) := by
        simpa [algMapL, Algebra.algebraMap_eq_smul_one] using h
      have h2 := congrArg (fun T : L →L[ℂ] L ↦
        (T ⟨b 0, Submodule.subset_span rfl⟩ : EuclideanSpace ℂ (Fin 2))) h1
      simpa [smul_left_inj hb0_ne] using h2
    have hC_pos : 0 ≤ (CStarMatrix.ofMatrix (Matrix.of C) : CStarMatrix (Fin k) (Fin k) ℂ) :=
      (map_cstarMatrix_nonneg_iff_of_injective algMapL.toNonUnitalStarAlgHom hinj _).mp
        (hML_eq.symm ▸ hML)
    rw [hM_eq]
    exact map_nonneg_of_nonUnitalStarAlgHom (CStarMatrix.mapₙₐ algMapH.toNonUnitalStarAlgHom) hC_pos
  intro hS
  exact (actsIrreducibly_iff_not_isCompleteOrderEmbedding.mp hS)
    L hL_red hL_ne_bot hL_ne_top hcoe

end ConcreteWitnesses

end OperatorSubsystem

