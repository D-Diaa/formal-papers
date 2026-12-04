/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.LinearRelation.Extension
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Linear Relations on Hilbert Spaces: GKN Theory and Regularity Domains

This module proves Shi's Glazman–Krein–Naimark (GKN) characterization of self-adjoint extensions
for closed Hermitian linear relations with finite equal deficiency indices, and Behrndt–Hassi–
de Snoo local constancy of deficiency subspaces and indices on the regularity domain `Γ(T)` and
on `ℂ \ [γ, ∞)` for lower-semibounded relations.

## Main results

* `PaperLib.LinearRelation.isSelfAdjointRel_extension_iff_exists_isGKNSet`,
  `PaperLib.LinearRelation.isSelfAdjointRel_extension_iff_exists_isGKNSet_of_finrank`:
  Shi's GKN theorem.
* `PaperLib.LinearRelation.deficiencySubspace_nonempty_linearEquiv_of_norm_sub_lt`,
  `PaperLib.LinearRelation.isLocallyConstant_rank_deficiencySubspace`,
  `PaperLib.LinearRelation.isLocallyConstant_deficiencyIndex`,
  `PaperLib.LinearRelation.rank_deficiencySubspace_eq_on_compl_Ici`,
  `PaperLib.LinearRelation.deficiencyIndex_eq_on_compl_Ici`: Behrndt–Hassi–de Snoo regularity
  theory.

## References

* R. F. Arens, *Operational calculus of linear relations*, Pacific J. Math. 11 (1961), 9–23.
* J. Behrndt, S. Hassi, and H. de Snoo, *Boundary Value Problems, Weyl Functions, and
  Differential Operators*, Birkhäuser (2020).
* V. A. Derkach and M. M. Malamud, *Generalized resolvents and the boundary value problems for
  Hermitian operators with gaps*, J. Funct. Anal. 95 (1991), 1–95.
* A. Dijksma and H. S. V. de Snoo, *Self-adjoint extensions of symmetric subspaces*, Pacific J.
  Math. 54 (1974), 71–100.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012).
* Y. Shi, *The Glazman–Krein–Naimark theory for Hermitian subspaces*, J. Operator Theory 68 (2012),
  241–256.
-/

public section

noncomputable section

open Complex TopologicalSpace
open scoped InnerProductSpace ComplexConjugate Cardinal Topology ENNReal

namespace PaperLib.LinearRelation

private lemma deficiencyPlus_eq_deficiencySubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : Submodule ℂ (H × H)) :
    deficiencyPlus T = deficiencySubspace T Complex.I := by ext u; simp

private lemma deficiencyMinus_eq_deficiencySubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : Submodule ℂ (H × H)) :
    deficiencyMinus T = deficiencySubspace T (-Complex.I) := by ext u; simp
/-! ### Shi's GKN characterization theorem -/

section ShiGKN

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma deficiencyMinus_eq_of_forall_boundaryForm_eq_zero {T : Submodule ℂ (H × H)}
    (hT : IsHermitian T) {d : ℕ} (U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T)
    {t : Fin d → T} {u : Fin d → deficiencyPlus T} {β : Fin d → H × H}
    (hβ_eq : ∀ j : Fin d, β j = (t j : H × H) + ((u j : H), Complex.I • (u j : H)) +
      ((U (u j) : H), (-Complex.I) • (U (u j) : H)))
    (hspan : Submodule.span ℂ (Set.range (fun j ↦ U (u j))) = ⊤)
    {t₀ : H × H} {u₀ v₀ : H} (ht₀ : t₀ ∈ T) (hu₀ : u₀ ∈ deficiencyPlus T)
    (hv₀ : v₀ ∈ deficiencyMinus T)
    (hbf : ∀ j : Fin d, boundaryForm (𝕜 := ℂ)
      (t₀ + (u₀, Complex.I • u₀) + (v₀, (-Complex.I) • v₀)) (β j) = 0) :
    v₀ = (U ⟨u₀, hu₀⟩ : H) := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  have hdiff : (⟨v₀, hv₀⟩ : deficiencyMinus T) - U ⟨u₀, hu₀⟩ = 0 := by
    rw [← Submodule.mem_bot ℂ, ← Submodule.top_orthogonal_eq_bot, ← hspan,
      Submodule.mem_orthogonal]
    intro w hw; obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
    rw [Finsupp.sum_fintype c (fun j a ↦ a • U (u j)) (fun _ ↦ zero_smul ℂ _), sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [inner_smul_left]
    have hbj := hbf j
    rw [boundaryForm_decomp hT ht₀ hu₀ hv₀ (t j).2 (u j).2 (U (u j)).2 rfl (hβ_eq j)] at hbj
    have hin : ⟪(U (u j) : H), v₀⟫_ℂ - ⟪(u j : H), u₀⟫_ℂ = 0 :=
      (mul_eq_zero.mp hbj).resolve_left h2I
    have hinner : ⟪U (u j), (⟨v₀, hv₀⟩ : deficiencyMinus T) - U ⟨u₀, hu₀⟩⟫_ℂ = 0 := by
      rw [inner_sub_right]
      change ⟪(U (u j) : H), v₀⟫_ℂ - ⟪U (u j), U ⟨u₀, hu₀⟩⟫_ℂ = 0
      rw [U.inner_map_map]; exact hin
    rw [hinner, mul_zero]
  exact congrArg Subtype.val (sub_eq_zero.mp hdiff)

/-- **Shi's GKN characterization theorem.** Let `T` be a closed Hermitian linear relation on a
complex Hilbert space `H` with finite equal deficiency indices `d_+ = d_- = d`. Then a relation
`T₁` is a self-adjoint extension of `T` if and only if there exists a GKN-set `β : Fin d → H × H`
for `{T, T†}` such that `T₁ = gknExtension T β`. -/
theorem isSelfAdjointRel_extension_iff_exists_isGKNSet {T : Submodule ℂ (H × H)}
    (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) {d : ℕ}
    (hplus : Module.rank ℂ (deficiencyPlus T) = d)
    (hminus : Module.rank ℂ (deficiencyMinus T) = d) (T₁ : Submodule ℂ (H × H)) :
    (T ≤ T₁ ∧ IsSelfAdjointRel T₁) ↔
      ∃ β : Fin d → H × H, IsGKNSet T β ∧ T₁ = gknExtension T β := by
  let _ : FiniteDimensional ℂ (deficiencyPlus T) := FiniteDimensional.of_rank_eq_nat hplus
  let _ : FiniteDimensional ℂ (deficiencyMinus T) := FiniteDimensional.of_rank_eq_nat hminus
  have hfp : Module.finrank ℂ (deficiencyPlus T) = d := Module.finrank_eq_of_rank_eq hplus
  have hfm : Module.finrank ℂ (deficiencyMinus T) = d := Module.finrank_eq_of_rank_eq hminus
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  constructor
  · rintro ⟨hTT₁, hT₁⟩
    obtain ⟨U, rfl⟩ := exists_unitaryExtension_of_isSelfAdjointRel hcl hT hTT₁ hT₁
    let b0 := stdOrthonormalBasis ℂ (deficiencyPlus T)
    let e : Fin d → deficiencyPlus T := fun j ↦ b0 (Fin.cast hfp.symm j)
    let β : Fin d → H × H := fun j ↦
      ((e j : H), Complex.I • (e j : H)) + ((U (e j) : H), (-Complex.I) • (U (e j) : H))
    have hβ_eq : ∀ j : Fin d, β j = ((0 : T) : H × H) + ((e j : H), Complex.I • (e j : H)) +
        ((U (e j) : H), (-Complex.I) • (U (e j) : H)) := fun j ↦ by ext <;> simp [β]
    refine ⟨β, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      exact T.adjoint.add_mem (mem_deficiencyPlus_iff.mp (e j).2)
        (mem_deficiencyMinus_iff.mp (U (e j)).2)
    · intro c hc
      let u : deficiencyPlus T := ∑ j : Fin d, c j • e j
      have hsum : (∑ j : Fin d, c j • β j) =
          (0 : H × H) + ((u : H), Complex.I • (u : H)) +
            ((U u : H), (-Complex.I) • (U u : H)) := by
        simp only [β, u, smul_add, Finset.sum_add_distrib, map_sum, map_smul,
          Submodule.coe_sum, SetLike.val_smul, Finset.smul_sum]
        ext <;> simp [Prod.fst_sum, Prod.snd_sum, smul_smul, mul_comm]
      obtain ⟨p, -, hp_uniq⟩ :=
        existsUnique_decomp_adjoint hcl hT ⟨_, (isHermitian_def T).mp hT hc⟩
      have hp1 : p = (⟨_, hc⟩, 0, 0) := (hp_uniq ⟨⟨_, hc⟩, 0, 0⟩ (by ext <;> simp)).symm
      have hp2 : p = (0, u, U u) := (hp_uniq ⟨0, u, U u⟩ hsum).symm
      have hu0 : u = 0 :=
        congrArg (fun q : T × deficiencyPlus T × deficiencyMinus T ↦ q.2.1) (hp2.symm.trans hp1)
      have hlin : LinearIndependent ℂ e :=
        b0.toBasis.linearIndependent.comp _ (Fin.cast_injective hfp.symm)
      exact funext ((Fintype.linearIndependent_iff.mp hlin) c hu0)
    · intro j k
      rw [boundaryForm_decomp hT T.zero_mem (e j).2 (U (e j)).2 T.zero_mem (e k).2 (U (e k)).2
        (hβ_eq j) (hβ_eq k)]
      have hin : ⟪(U (e k) : H), (U (e j) : H)⟫_ℂ = ⟪(e k : H), (e j : H)⟫_ℂ :=
        U.inner_map_map (e k) (e j)
      rw [hin, sub_self, mul_zero]
    · ext γ; rw [mem_gknExtension_iff]
      constructor
      · intro hγ; obtain ⟨t, u, rfl⟩ := mem_unitaryExtension_iff.mp hγ
        refine ⟨unitaryExtension_le_adjoint hT U (mem_unitaryExtension_iff.mpr ⟨t, u, rfl⟩),
          fun j ↦ ?_⟩
        rw [boundaryForm_decomp hT t.2 u.2 (U u).2 T.zero_mem (e j).2 (U (e j)).2 rfl (hβ_eq j)]
        have hin : ⟪(U (e j) : H), (U u : H)⟫_ℂ = ⟪(e j : H), (u : H)⟫_ℂ :=
          U.inner_map_map (e j) u
        rw [hin, sub_self, mul_zero]
      · rintro ⟨hγ, hbf⟩
        obtain ⟨t, u, v, ht, hu, hv, rfl, -, -, -⟩ :=
          exists_decomp_adjoint_orthogonal hcl hT hγ
        have hspan : Submodule.span ℂ (Set.range (fun j ↦ U (e j))) = ⊤ := by
          have hb_span : Submodule.span ℂ (Set.range e) = ⊤ := by
            rw [show Set.range e = Set.range b0 by
              ext x; simp only [Set.mem_range, e]
              exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.cast hfp j, by simpa using hj⟩⟩]
            exact b0.toBasis.span_eq
          rw [show (fun j ↦ U (e j)) = U.toLinearMap ∘ e from rfl, Set.range_comp,
            ← Submodule.map_span, hb_span, Submodule.map_top, LinearMap.range_eq_top]
          exact U.surjective
        have hv_eq :=
          deficiencyMinus_eq_of_forall_boundaryForm_eq_zero hT U hβ_eq hspan ht hu hv hbf
        exact mem_unitaryExtension_iff.mpr ⟨⟨t, ht⟩, ⟨u, hu⟩, by rw [hv_eq]⟩
  · rintro ⟨β, ⟨hβ_adj, hβ_ind, hβ_iso⟩, rfl⟩
    have hdecomp : ∀ j : Fin d, ∃ (t : T) (u : deficiencyPlus T) (v : deficiencyMinus T),
        β j = (t : H × H) + ((u : H), Complex.I • (u : H)) +
          ((v : H), (-Complex.I) • (v : H)) :=
      fun j ↦ let ⟨t, u, v, ht, hu, hv, heq, _⟩ :=
        exists_decomp_adjoint_orthogonal hcl hT (hβ_adj j)
        ⟨⟨t, ht⟩, ⟨u, hu⟩, ⟨v, hv⟩, heq⟩
    let t : Fin d → T := fun j ↦ (hdecomp j).choose
    let u : Fin d → deficiencyPlus T := fun j ↦ (hdecomp j).choose_spec.choose
    let v : Fin d → deficiencyMinus T := fun j ↦ (hdecomp j).choose_spec.choose_spec.choose
    have hβ_eq : ∀ j : Fin d, β j = (t j : H × H) + ((u j : H), Complex.I • (u j : H)) +
        ((v j : H), (-Complex.I) • (v j : H)) :=
      fun j ↦ (hdecomp j).choose_spec.choose_spec.choose_spec
    have hinner_uv : ∀ j k : Fin d, ⟪v j, v k⟫_ℂ = ⟪u j, u k⟫_ℂ := fun j k ↦ by
      have hbf := hβ_iso k j
      rw [boundaryForm_decomp hT (t k).2 (u k).2 (v k).2 (t j).2 (u j).2 (v j).2
        (hβ_eq k) (hβ_eq j)] at hbf
      exact sub_eq_zero.mp ((mul_eq_zero.mp hbf).resolve_left h2I)
    have hnorm_sum : ∀ c : Fin d → ℂ,
        ‖∑ j : Fin d, c j • v j‖ ^ 2 = ‖∑ j : Fin d, c j • u j‖ ^ 2 := fun c ↦ by
      have hin : ⟪∑ j : Fin d, c j • v j, ∑ k : Fin d, c k • v k⟫_ℂ =
          ⟪∑ j : Fin d, c j • u j, ∑ k : Fin d, c k • u k⟫_ℂ := by
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner_uv]
      have hre := congrArg RCLike.re hin
      rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
      exact hre
    have hu_ind : LinearIndependent ℂ u := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hv0 : ∑ j : Fin d, c j • v j = 0 := by
        have hn := hnorm_sum c; rw [hc, norm_zero, zero_pow (by norm_num)] at hn
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      have hmemT : (∑ j : Fin d, c j • β j) ∈ T := by
        have heq : (∑ j : Fin d, c j • β j) = ∑ j : Fin d, c j • (t j : H × H) := by
          calc (∑ j : Fin d, c j • β j)
              = (∑ j : Fin d, c j • (t j : H × H)) +
                  (((∑ j : Fin d, c j • u j : deficiencyPlus T) : H),
                    Complex.I • ((∑ j : Fin d, c j • u j : deficiencyPlus T) : H)) +
                  (((∑ j : Fin d, c j • v j : deficiencyMinus T) : H),
                    (-Complex.I) • ((∑ j : Fin d, c j • v j : deficiencyMinus T) : H)) := by
                simp only [hβ_eq, smul_add, Finset.sum_add_distrib, Submodule.coe_sum,
                  SetLike.val_smul, Finset.smul_sum]
                ext <;> simp [Prod.fst_sum, Prod.snd_sum, smul_smul, mul_comm]
            _ = ∑ j : Fin d, c j • (t j : H × H) := by rw [hc, hv0]; ext <;> simp
        rw [heq]; exact T.sum_mem fun j _ ↦ T.smul_mem (c j) (t j).2
      exact congrFun (hβ_ind c hmemT)
    have hv_ind : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hu0 : ∑ j : Fin d, c j • u j = 0 := by
        have hn := hnorm_sum c; rw [hc, norm_zero, zero_pow (by norm_num), eq_comm] at hn
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      exact Fintype.linearIndependent_iff.mp hu_ind c hu0
    let bu := basisOfLinearIndependentOfCardEqFinrank' u hu_ind (by simp [hfp])
    let bv := basisOfLinearIndependentOfCardEqFinrank' v hv_ind (by simp [hfm])
    have hbu : ∀ j : Fin d, bu j = u j := fun j ↦ by simp [bu]
    have hbv : ∀ j : Fin d, bv j = v j := fun j ↦ by simp [bv]
    let U₀ : deficiencyPlus T →ₗ[ℂ] deficiencyMinus T := bu.constr ℂ v
    have hU₀_apply : ∀ j : Fin d, U₀ (u j) = v j := fun j ↦ by
      rw [← hbu j]; exact bu.constr_basis ℂ v j
    have hU₀_norm : ∀ x : deficiencyPlus T, ‖U₀ x‖ = ‖x‖ := fun x ↦ by
      obtain ⟨c, rfl⟩ : ∃ c : Fin d → ℂ, ∑ j : Fin d, c j • u j = x :=
        ⟨fun j ↦ bu.repr x j, by simpa [hbu] using bu.sum_repr x⟩
      have hU_eq : U₀ (∑ j : Fin d, c j • u j) = ∑ j : Fin d, c j • v j := by
        simp only [map_sum, map_smul, hU₀_apply]
      rw [hU_eq]; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_sum c)
    have hU₀_surj : Function.Surjective U₀ := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← bv.span_eq, Submodule.span_le]
      rintro y ⟨j, rfl⟩; exact ⟨u j, by rw [hU₀_apply, hbv]⟩
    let U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T :=
      LinearIsometryEquiv.ofSurjective { toLinearMap := U₀, norm_map' := hU₀_norm } hU₀_surj
    have hβ_eq' : ∀ j : Fin d, β j = (t j : H × H) + ((u j : H), Complex.I • (u j : H)) +
        ((U (u j) : H), (-Complex.I) • (U (u j) : H)) := fun j ↦ by
      rw [hβ_eq j]; have hvj : v j = U (u j) := (hU₀_apply j).symm; rw [hvj]
    have hspan : Submodule.span ℂ (Set.range (fun j ↦ U (u j))) = ⊤ := by
      rw [show (fun j ↦ U (u j)) = (bv : Fin d → deficiencyMinus T) from
        funext fun j ↦ (hU₀_apply j).trans (hbv j).symm]
      exact bv.span_eq
    have hgkn_eq : gknExtension T β = unitaryExtension T U := by
      ext γ; rw [mem_gknExtension_iff, mem_unitaryExtension_iff]
      constructor
      · rintro ⟨hγ, hbf⟩
        obtain ⟨t₀, u₀, v₀, ht₀, hu₀, hv₀, rfl, -, -, -⟩ :=
          exists_decomp_adjoint_orthogonal hcl hT hγ
        have hv_eq := deficiencyMinus_eq_of_forall_boundaryForm_eq_zero hT U hβ_eq' hspan
          ht₀ hu₀ hv₀ hbf
        exact ⟨⟨t₀, ht₀⟩, ⟨u₀, hu₀⟩, by rw [hv_eq]⟩
      · rintro ⟨t₀, u₀, rfl⟩
        refine ⟨unitaryExtension_le_adjoint hT U (mem_unitaryExtension_iff.mpr ⟨t₀, u₀, rfl⟩),
          fun j ↦ ?_⟩
        rw [boundaryForm_decomp hT t₀.2 u₀.2 (U u₀).2 (t j).2 (u j).2 (U (u j)).2 rfl (hβ_eq' j)]
        have hin : ⟪(U (u j) : H), (U u₀ : H)⟫_ℂ = ⟪(u j : H), (u₀ : H)⟫_ℂ :=
          U.inner_map_map (u j) u₀
        rw [hin, sub_self, mul_zero]
    rw [hgkn_eq]
    exact ⟨le_unitaryExtension T U, isSelfAdjointRel_unitaryExtension hcl hT U⟩

/-- **Shi's GKN characterization theorem (finrank form).** Corollary of
`isSelfAdjointRel_extension_iff_exists_isGKNSet` under explicit `FiniteDimensional` instances
and `deficiencyIndexPlus T = d ∧ deficiencyIndexMinus T = d`. -/
theorem isSelfAdjointRel_extension_iff_exists_isGKNSet_of_finrank {T : Submodule ℂ (H × H)}
    (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) {d : ℕ}
    [FiniteDimensional ℂ (deficiencyPlus T)] [FiniteDimensional ℂ (deficiencyMinus T)]
    (hplus : deficiencyIndexPlus T = d) (hminus : deficiencyIndexMinus T = d)
    (T₁ : Submodule ℂ (H × H)) :
    (T ≤ T₁ ∧ IsSelfAdjointRel T₁) ↔
      ∃ β : Fin d → H × H, IsGKNSet T β ∧ T₁ = gknExtension T β := by
  have hrp : Module.rank ℂ (deficiencyPlus T) = d := by
    rw [← Module.finrank_eq_rank]; exact congrArg Nat.cast hplus
  have hrm : Module.rank ℂ (deficiencyMinus T) = d := by
    rw [← Module.finrank_eq_rank]; exact congrArg Nat.cast hminus
  exact isSelfAdjointRel_extension_iff_exists_isGKNSet hcl hT hrp hrm T₁

end ShiGKN

/-! ### Behrndt–Hassi–de Snoo regularity domain and constant deficiency indices -/

section RegularityDomain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_sub_starProjection_le {K : Submodule ℂ H} [K.HasOrthogonalProjection] (w : H) :
    ‖w - K.starProjection w‖ ≤ ‖w‖ := by
  rw [← K.starProjection_orthogonal_val w]; exact Kᗮ.norm_starProjection_apply_le w

private lemma topologicalClosure_orthogonal_eq (K : Submodule ℂ H) :
    K.topologicalClosureᗮ = Kᗮ := by
  refine le_antisymm (Submodule.orthogonal_le K.le_topologicalClosure) fun x hx ↦ ?_
  rw [Submodule.mem_orthogonal']; intro y hy
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy
  exact (isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset_iff.mpr
    (fun w hw ↦ (Submodule.mem_orthogonal' K x).mp hx w hw) hy

private lemma starProjection_norm_le_of_forall_inner_le {R : Submodule ℂ H}
    [R.HasOrthogonalProjection] {K : Submodule ℂ H} (hK : R = K.topologicalClosure)
    {C : ℝ} (hC : 0 ≤ C) (m : H) (hbound : ∀ y ∈ K, ‖⟪y, m⟫_ℂ‖ ≤ C * ‖y‖ * ‖m‖) :
    ‖R.starProjection m‖ ≤ C * ‖m‖ := by
  by_cases hp0 : ‖R.starProjection m‖ = 0
  · rw [hp0]; exact mul_nonneg hC (norm_nonneg m)
  have hp_pos : 0 < ‖R.starProjection m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
  have hR_bound : ∀ y ∈ R, ‖⟪y, m⟫_ℂ‖ ≤ C * ‖y‖ * ‖m‖ := fun y hy ↦ by
    rw [hK, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy
    have hcont : Continuous (fun w : H ↦ C * ‖w‖ * ‖m‖ - ‖⟪w, m⟫_ℂ‖) :=
      ((continuous_const.mul continuous_norm).mul continuous_const).sub
        (continuous_norm.comp (continuous_id.inner continuous_const))
    exact sub_nonneg.mp (Set.mem_Ici.mp ((isClosed_Ici.preimage hcont).closure_subset_iff.mpr
      (fun w hw ↦ sub_nonneg.mpr (hbound w hw)) hy))
  have horth : ⟪R.starProjection m, m - R.starProjection m⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (R.starProjection_inner_eq_zero m _ (R.starProjection_apply_mem m))
  have hin : ⟪R.starProjection m, R.starProjection m⟫_ℂ = ⟪R.starProjection m, m⟫_ℂ := by
    rw [inner_sub_right, sub_eq_zero] at horth; exact horth.symm
  have hin_re : ‖R.starProjection m‖ ^ 2 = Complex.re ⟪R.starProjection m, m⟫_ℂ := by
    simpa [inner_self_eq_norm_sq, ← Complex.ofReal_pow] using congrArg Complex.re hin
  have hsq : ‖R.starProjection m‖ ^ 2 ≤ C * ‖R.starProjection m‖ * ‖m‖ := by
    rw [hin_re]
    exact (Complex.re_le_norm _).trans
      (hR_bound (R.starProjection m) (R.starProjection_apply_mem m))
  exact le_of_mul_le_mul_right (by nlinarith) hp_pos

private lemma starProjection_ran_shift_bound [CompleteSpace H] (T : Submodule ℂ (H × H))
    (z₁ z₂ : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hcoer : ∀ x x' : H, (x, x') ∈ T → ‖x‖ ≤ C * ‖x' - z₁ • x‖)
    {m : H} (hm : m ∈ (ran (shift T z₂)).topologicalClosureᗮ) :
    ‖(ran (shift T z₁)).topologicalClosure.starProjection m‖ ≤ (‖z₁ - z₂‖ * C) * ‖m‖ := by
  let K₁ := ran (shift T z₁); let R₁ := K₁.topologicalClosure
  let _ : CompleteSpace R₁ := K₁.isClosed_topologicalClosure.completeSpace_coe
  let _ : R₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R₁
  refine starProjection_norm_le_of_forall_inner_le rfl (by positivity) m fun y₁ hy₁ ↦ ?_
  obtain ⟨x, hx⟩ := mem_ran_iff.mp hy₁; rw [mem_shift_iff] at hx
  let x' := y₁ + z₁ • x
  have hy₂_mem : x' - z₂ • x ∈ ran (shift T z₂) :=
    mem_ran_iff.mpr ⟨x, pair_sub_mem_shift_iff.mpr hx⟩
  have hy₂_orth : ⟪x' - z₂ • x, m⟫_ℂ = 0 := inner_eq_zero_symm.mp
    ((Submodule.mem_orthogonal' _ m).mp hm _ ((ran (shift T z₂)).le_topologicalClosure hy₂_mem))
  have hin_eq : ⟪y₁, m⟫_ℂ = ⟪(z₂ - z₁) • x, m⟫_ℂ := by
    have heq : y₁ = (x' - z₂ • x) + (z₂ - z₁) • x := by simp only [x', sub_smul]; abel
    rw [heq, inner_add_left, hy₂_orth, zero_add]
  have hx_le : ‖x‖ ≤ C * ‖y₁‖ := by simpa [x'] using hcoer x x' hx
  calc ‖⟪y₁, m⟫_ℂ‖ = ‖⟪(z₂ - z₁) • x, m⟫_ℂ‖ := by rw [hin_eq]
    _ ≤ ‖(z₂ - z₁) • x‖ * ‖m‖ := norm_inner_le_norm _ _
    _ = ‖z₁ - z₂‖ * ‖x‖ * ‖m‖ := by rw [norm_smul, norm_sub_rev]
    _ ≤ ‖z₁ - z₂‖ * (C * ‖y₁‖) * ‖m‖ := by gcongr
    _ = (‖z₁ - z₂‖ * C) * ‖y₁‖ * ‖m‖ := by ring

private lemma opNorm_id_sub_projComp_lt {M M' : Submodule ℂ H}
    (P Q Q' : H →L[ℂ] H) (hQ : Q = ContinuousLinearMap.id ℂ H - P)
    (hQ'_self : ∀ m ∈ M, Q' m = m) (hQ'_contr : ∀ w : H, ‖Q' w‖ ≤ ‖w‖)
    {r : ℝ} (hr_nonneg : 0 ≤ r) (hr_lt : r < 1) (hP_bound : ∀ m ∈ M, ‖P m‖ ≤ r * ‖m‖)
    (A : M →L[ℂ] M') (B : M' →L[ℂ] M) (hBA : ∀ m : M, ((B (A m) : M) : H) = Q' (Q m)) :
    ‖ContinuousLinearMap.id ℂ M - B.comp A‖ < 1 := by
  have hle : ‖ContinuousLinearMap.id ℂ M - B.comp A‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound _ hr_nonneg fun m ↦ ?_
    have h1 : Q' (m : H) - Q' (P m) = Q' (Q m) := by rw [← map_sub, hQ]; rfl
    have hval : ((ContinuousLinearMap.id ℂ M - B.comp A) m : H) = Q' (P m) := by
      calc ((ContinuousLinearMap.id ℂ M - B.comp A) m : H)
          = (m : H) - ((B (A m) : M) : H) := rfl
        _ = Q' (m : H) - Q' (Q m) := by rw [hBA m, hQ'_self m m.2]
        _ = Q' (P m) := by rw [← h1]; abel
    change ‖((ContinuousLinearMap.id ℂ M - B.comp A) m : H)‖ ≤ r * ‖m‖
    rw [hval]; exact (hQ'_contr _).trans (hP_bound m m.2)
  exact hle.trans_lt hr_lt

/-- **Local constancy of deficiency subspaces on `Γ(T)`.** If `z₀ ∈ Γ(T)` has coercivity
constant `c > 0` and `‖z - z₀‖ < c / 3`, then `M_{z̄}(T)` and `M_{z̄₀}(T)` are linearly
isomorphic via orthogonal projections and Neumann series inversion. -/
theorem deficiencySubspace_nonempty_linearEquiv_of_norm_sub_lt [CompleteSpace H]
    {T : Submodule ℂ (H × H)} {z₀ z : ℂ} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x x' : H, (x, x') ∈ T → c * ‖x‖ ≤ ‖x' - z₀ • x‖)
    (hz : ‖z - z₀‖ < c / 3) :
    Nonempty ((deficiencySubspace T (starRingEnd ℂ z)) ≃ₗ[ℂ]
      (deficiencySubspace T (starRingEnd ℂ z₀))) := by
  let R₀ : Submodule ℂ H := (ran (shift T z₀)).topologicalClosure
  let R : Submodule ℂ H := (ran (shift T z)).topologicalClosure
  let _ : CompleteSpace R₀ := (ran (shift T z₀)).isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace R := (ran (shift T z)).isClosed_topologicalClosure.completeSpace_coe
  let _ : R₀.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R₀
  let _ : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
  have hM₀_eq : deficiencySubspace T (starRingEnd ℂ z₀) = R₀ᗮ := by
    rw [deficiencySubspace_def, Complex.conj_conj, topologicalClosure_orthogonal_eq]
  have hM_eq : deficiencySubspace T (starRingEnd ℂ z) = Rᗮ := by
    rw [deficiencySubspace_def, Complex.conj_conj, topologicalClosure_orthogonal_eq]
  let M₀ := deficiencySubspace T (starRingEnd ℂ z₀)
  let M := deficiencySubspace T (starRingEnd ℂ z)
  let _ : CompleteSpace M₀ :=
    (isClosed_deficiencySubspace T (starRingEnd ℂ z₀)).completeSpace_coe
  let _ : CompleteSpace M :=
    (isClosed_deficiencySubspace T (starRingEnd ℂ z)).completeSpace_coe
  let P₀ : H →L[ℂ] H := R₀.starProjection; let P : H →L[ℂ] H := R.starProjection
  let Q₀ : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - P₀
  let Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - P
  have hQ₀_mem : ∀ w : H, Q₀ w ∈ M₀ := fun w ↦ by
    simp only [M₀, hM₀_eq]; exact R₀.sub_starProjection_mem_orthogonal w
  have hQ_mem : ∀ w : H, Q w ∈ M := fun w ↦ by
    simp only [M, hM_eq]; exact R.sub_starProjection_mem_orthogonal w
  have hQ₀_self : ∀ m₀ ∈ M₀, Q₀ m₀ = m₀ := fun m₀ hm₀ ↦ by
    simp only [M₀, hM₀_eq] at hm₀
    simp [Q₀, P₀, (Submodule.starProjection_apply_eq_zero_iff R₀).mpr hm₀]
  have hQ_self : ∀ m ∈ M, Q m = m := fun m hm ↦ by
    simp only [M, hM_eq] at hm
    simp [Q, P, (Submodule.starProjection_apply_eq_zero_iff R).mpr hm]
  have hcoer_z₀ : ∀ x x' : H, (x, x') ∈ T → ‖x‖ ≤ (1 / c) * ‖x' - z₀ • x‖ := fun x x' hx ↦ by
    have h1 := hcoer x x' hx
    calc ‖x‖ = (1 / c) * (c * ‖x‖) := by field_simp
      _ ≤ (1 / c) * ‖x' - z₀ • x‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcoer_z : ∀ x x' : H, (x, x') ∈ T → ‖x‖ ≤ (3 / (2 * c)) * ‖x' - z • x‖ := fun x x' hx ↦ by
    have h1 := hcoer x x' hx
    have htri : ‖x' - z₀ • x‖ ≤ ‖x' - z • x‖ + ‖z - z₀‖ * ‖x‖ := by
      have heq : x' - z₀ • x = (x' - z • x) + (z - z₀) • x := by simp only [sub_smul]; abel
      rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_smul])
    have h2 : (2 * c / 3) * ‖x‖ ≤ ‖x' - z • x‖ := by
      have hsub : (c - ‖z - z₀‖) * ‖x‖ ≤ ‖x' - z • x‖ := by linarith
      nlinarith [norm_nonneg x, hsub]
    calc ‖x‖ = (3 / (2 * c)) * ((2 * c / 3) * ‖x‖) := by field_simp
      _ ≤ (3 / (2 * c)) * ‖x' - z • x‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hP₀_bound : ∀ m ∈ M, ‖P₀ m‖ ≤ (‖z₀ - z‖ * (1 / c)) * ‖m‖ := fun m hm ↦ by
    simp only [M, hM_eq] at hm
    exact starProjection_ran_shift_bound T z₀ z (by positivity) hcoer_z₀ hm
  have hP_bound : ∀ m₀ ∈ M₀, ‖P m₀‖ ≤ (‖z - z₀‖ * (3 / (2 * c))) * ‖m₀‖ := fun m₀ hm₀ ↦ by
    simp only [M₀, hM₀_eq] at hm₀
    exact starProjection_ran_shift_bound T z z₀ (by positivity) hcoer_z hm₀
  let A : M →L[ℂ] M₀ :=
    { toLinearMap :=
        { toFun := fun m ↦ ⟨Q₀ m, hQ₀_mem m⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
      cont := (Q₀.continuous.comp continuous_subtype_val).subtype_mk _ }
  let B : M₀ →L[ℂ] M :=
    { toLinearMap :=
        { toFun := fun m₀ ↦ ⟨Q m₀, hQ_mem m₀⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
      cont := (Q.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hr1 : ‖z₀ - z‖ * (1 / c) < 1 := by
    rw [norm_sub_rev]
    calc ‖z - z₀‖ * (1 / c) < (c / 3) * (1 / c) := by gcongr
      _ = 1 / 3 := by field_simp
      _ < 1 := by norm_num
  have hr2 : ‖z - z₀‖ * (3 / (2 * c)) < 1 := by
    calc ‖z - z₀‖ * (3 / (2 * c)) < (c / 3) * (3 / (2 * c)) := by gcongr
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hBA_norm : ‖ContinuousLinearMap.id ℂ M - B.comp A‖ < 1 :=
    opNorm_id_sub_projComp_lt P₀ Q₀ Q rfl hQ_self norm_sub_starProjection_le (by positivity) hr1
      hP₀_bound A B (fun _ ↦ rfl)
  have hAB_norm : ‖ContinuousLinearMap.id ℂ M₀ - A.comp B‖ < 1 :=
    opNorm_id_sub_projComp_lt P Q Q₀ rfl hQ₀_self norm_sub_starProjection_le (by positivity) hr2
      hP_bound B A (fun _ ↦ rfl)
  let uBA := Units.oneSub (1 - B.comp A) hBA_norm; let uAB := Units.oneSub (1 - A.comp B) hAB_norm
  have huBA : (uBA : M →L[ℂ] M) = B.comp A := by simp [uBA]
  have huAB : (uAB : M₀ →L[ℂ] M₀) = A.comp B := by simp [uAB]
  have hA_inj : Function.Injective A := fun m₁ m₂ hm ↦ by
    have h1 : (uBA : M →L[ℂ] M) m₁ = (uBA : M →L[ℂ] M) m₂ := by simpa [huBA] using congrArg B hm
    have h2 : (((uBA⁻¹ * uBA : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)) m₁ =
        (((uBA⁻¹ * uBA : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)) m₂ :=
      congrArg ((uBA⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) h1
    simpa using h2
  have hA_surj : Function.Surjective A := fun m₀ ↦ by
    refine ⟨B (((uAB⁻¹ : (M₀ →L[ℂ] M₀)ˣ) : M₀ →L[ℂ] M₀) m₀), ?_⟩
    have h1 : (A.comp B) (((uAB⁻¹ : (M₀ →L[ℂ] M₀)ˣ) : M₀ →L[ℂ] M₀) m₀) =
        (((uAB : (M₀ →L[ℂ] M₀)ˣ) : M₀ →L[ℂ] M₀) *
          ((uAB⁻¹ : (M₀ →L[ℂ] M₀)ˣ) : M₀ →L[ℂ] M₀)) m₀ := by rw [huAB]; rfl
    simpa using h1
  exact ⟨LinearEquiv.ofBijective A.toLinearMap ⟨hA_inj, hA_surj⟩⟩

/-- For a Hermitian relation `T`, `z̄ ∈ Γ(T)` if and only if `z ∈ Γ(T)`. -/
theorem conj_mem_regularityDomain_iff {T : Submodule ℂ (H × H)} (hT : IsHermitian T) {z : ℂ} :
    starRingEnd ℂ z ∈ regularityDomain T ↔ z ∈ regularityDomain T := by
  have hnorm : ∀ w : ℂ, ∀ x x' : H, (x, x') ∈ T →
      ‖x' - (starRingEnd ℂ w) • x‖ = ‖x' - w • x‖ := fun w x x' hx ↦ by
    have him : Complex.im ⟪x, x'⟫_ℂ = 0 := hT.im_inner_eq_zero hx
    have hconj : starRingEnd ℂ ⟪x', x⟫_ℂ = ⟪x', x⟫_ℂ := by
      rw [Complex.conj_eq_iff_im, ← inner_conj_symm, Complex.conj_im, him, neg_zero]
    have hre : RCLike.re ⟪x', (starRingEnd ℂ w) • x⟫_ℂ = RCLike.re ⟪x', w • x⟫_ℂ := by
      change Complex.re ⟪x', (starRingEnd ℂ w) • x⟫_ℂ = Complex.re ⟪x', w • x⟫_ℂ
      rw [inner_smul_right, inner_smul_right, ← Complex.conj_re (w * ⟪x', x⟫_ℂ), map_mul, hconj]
    have hsq : ‖x' - (starRingEnd ℂ w) • x‖ ^ 2 = ‖x' - w • x‖ ^ 2 := by
      rw [@norm_sub_sq ℂ H _ _ _ x' ((starRingEnd ℂ w) • x),
        @norm_sub_sq ℂ H _ _ _ x' (w • x), norm_smul, norm_smul, Complex.norm_conj, hre]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  simp only [mem_regularityDomain_iff]
  constructor <;> rintro ⟨c, hc, hcoer⟩ <;> refine ⟨c, hc, fun x x' hx ↦ ?_⟩
  · rw [← hnorm z x x' hx]; exact hcoer x x' hx
  · rw [hnorm z x x' hx]; exact hcoer x x' hx

private lemma eventually_nonempty_linearEquiv_regularityDomain [CompleteSpace H]
    (T : Submodule ℂ (H × H)) (z₀ : regularityDomain T) :
    ∀ᶠ z : regularityDomain T in 𝓝 z₀,
      Nonempty ((deficiencySubspace T (starRingEnd ℂ z)) ≃ₗ[ℂ]
        (deficiencySubspace T (starRingEnd ℂ z₀))) := by
  obtain ⟨z₀, hz₀⟩ := z₀; obtain ⟨c, hc, hcoer⟩ := mem_regularityDomain_iff.mp hz₀
  have hmem : {z : regularityDomain T | ‖(z : ℂ) - z₀‖ < c / 3} ∈
      𝓝 (⟨z₀, hz₀⟩ : regularityDomain T) := by
    rw [nhds_subtype, Filter.mem_comap]
    refine ⟨Metric.ball z₀ (c / 3), Metric.ball_mem_nhds z₀ (by positivity), fun z hz ↦ ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  filter_upwards [hmem] with z hz
  exact deficiencySubspace_nonempty_linearEquiv_of_norm_sub_lt hc hcoer hz

/-- Local constancy of `z ↦ Module.rank ℂ (deficiencySubspace T (starRingEnd ℂ z))` on `Γ(T)`.
-/
theorem isLocallyConstant_rank_deficiencySubspace_conj [CompleteSpace H]
    (T : Submodule ℂ (H × H)) :
    IsLocallyConstant
      (fun z : regularityDomain T ↦ Module.rank ℂ (deficiencySubspace T (starRingEnd ℂ z))) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro z₀
  filter_upwards [eventually_nonempty_linearEquiv_regularityDomain T z₀] with z ⟨e⟩
  exact e.rank_eq

/-- Local constancy of `z ↦ deficiencyIndex T (starRingEnd ℂ z)` on `Γ(T)`. -/
theorem isLocallyConstant_deficiencyIndex_conj [CompleteSpace H] (T : Submodule ℂ (H × H)) :
    IsLocallyConstant
      (fun z : regularityDomain T ↦ deficiencyIndex T (starRingEnd ℂ z)) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro z₀
  filter_upwards [eventually_nonempty_linearEquiv_regularityDomain T z₀] with z ⟨e⟩
  exact e.finrank_eq

/-- Local constancy of `z ↦ Module.rank ℂ (deficiencySubspace T z)` on `Γ(T)` for Hermitian `T`.
-/
theorem isLocallyConstant_rank_deficiencySubspace [CompleteSpace H]
    {T : Submodule ℂ (H × H)} (hT : IsHermitian T) :
    IsLocallyConstant
      (fun z : regularityDomain T ↦ Module.rank ℂ (deficiencySubspace T z)) := by
  let g : regularityDomain T → regularityDomain T :=
    fun z ↦ ⟨starRingEnd ℂ z.1, (conj_mem_regularityDomain_iff hT).mpr z.2⟩
  have hg : Continuous g := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  have hfun : (fun z : regularityDomain T ↦ Module.rank ℂ (deficiencySubspace T z)) =
      (fun z : regularityDomain T ↦
        Module.rank ℂ (deficiencySubspace T (starRingEnd ℂ z))) ∘ g :=
    funext fun z ↦ by dsimp [g]; rw [Complex.conj_conj]
  rw [hfun]; exact (isLocallyConstant_rank_deficiencySubspace_conj T).comp_continuous hg

/-- Local constancy of `z ↦ deficiencyIndex T z` on `Γ(T)` for Hermitian `T`. -/
theorem isLocallyConstant_deficiencyIndex [CompleteSpace H]
    {T : Submodule ℂ (H × H)} (hT : IsHermitian T) :
    IsLocallyConstant (fun z : regularityDomain T ↦ deficiencyIndex T z) := by
  let g : regularityDomain T → regularityDomain T :=
    fun z ↦ ⟨starRingEnd ℂ z.1, (conj_mem_regularityDomain_iff hT).mpr z.2⟩
  have hg : Continuous g := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  have hfun : (fun z : regularityDomain T ↦ deficiencyIndex T z) =
      (fun z : regularityDomain T ↦ deficiencyIndex T (starRingEnd ℂ z)) ∘ g :=
    funext fun z ↦ by dsimp only [g, Function.comp_apply]; rw [Complex.conj_conj]
  rw [hfun]; exact (isLocallyConstant_deficiencyIndex_conj T).comp_continuous hg

private lemma isPathConnected_compl_Ici (γ : ℝ) :
    IsPathConnected {z : ℂ | z.im ≠ 0 ∨ z.re < γ} := by
  let S : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ z.re < γ}
  let p₀ : ℂ := -((|γ| + 1 : ℝ) : ℂ)
  have hp₀_re : p₀.re < γ := by
    simp only [p₀, Complex.neg_re, Complex.ofReal_re]; linarith [neg_abs_le γ]
  refine ⟨p₀, Or.inr hp₀_re, fun z hz ↦ ?_⟩
  have hseg_cont : ∀ a b : ℂ, ContinuousOn (fun t : ℝ ↦ (1 - t) • a + t • b) (Set.Icc 0 1) :=
    fun a b ↦ ((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)).continuousOn
  have hseg_re : ∀ a b : ℂ, a.re < γ → b.re < γ → JoinedIn S a b := fun a b ha hb ↦ by
    refine JoinedIn.ofLine (hseg_cont a b) (by simp) (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩; refine Or.inr ?_
    have hre : ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := by simp [Complex.real_smul]
    rw [hre]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using ha
    · have h1 : (1 - t) * a.re ≤ (1 - t) * γ :=
        mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr ht.2)
      have h2 : t * b.re < t * γ := mul_lt_mul_of_pos_left hb ht0
      linarith
  rcases hz with him | hre
  · let z₁ : ℂ := ⟨p₀.re, z.im⟩
    refine (hseg_re p₀ z₁ hp₀_re hp₀_re).trans ?_
    refine JoinedIn.ofLine (hseg_cont z₁ z) (by simp) (by simp) ?_
    rintro _ ⟨t, _, rfl⟩; refine Or.inl ?_
    have him_eq : ((1 - t) • z₁ + t • z).im = z.im := by
      simp [z₁, Complex.real_smul]; ring
    rwa [him_eq]
  · exact hseg_re p₀ z hp₀_re hre

/-- **Behrndt–Hassi–de Snoo constancy of deficiency subspaces on `ℂ \ [γ, ∞)`.** For a Hermitian
relation `T` bounded from below by `γ : ℝ`, `Module.rank ℂ (deficiencySubspace T z)` is constant
for all `z ∈ ℂ \ [γ, ∞)`. -/
theorem rank_deficiencySubspace_eq_on_compl_Ici [CompleteSpace H]
    {T : Submodule ℂ (H × H)} (hT : IsHermitian T) {γ : ℝ} (hlow : IsLowerBounded T γ)
    {z₁ z₂ : ℂ} (hz₁ : z₁.im ≠ 0 ∨ z₁.re < γ) (hz₂ : z₂.im ≠ 0 ∨ z₂.re < γ) :
    Module.rank ℂ (deficiencySubspace T z₁) = Module.rank ℂ (deficiencySubspace T z₂) := by
  let S : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ z.re < γ}
  have hsub : S ⊆ regularityDomain T :=
    fun z hz ↦ mem_regularityDomain_of_isLowerBounded hT hlow hz
  let _ : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_Ici γ)
  let ι : S → regularityDomain T := fun z ↦ ⟨z.1, hsub z.2⟩
  have hloc := (isLocallyConstant_rank_deficiencySubspace hT).comp_continuous
    (continuous_subtype_val.subtype_mk _ : Continuous ι)
  exact hloc.apply_eq_of_preconnectedSpace ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩

/-- **Behrndt–Hassi–de Snoo constancy of deficiency indices on `ℂ \ [γ, ∞)`.** For a Hermitian
relation `T` bounded from below by `γ : ℝ`, `deficiencyIndex T z` is constant for all
`z ∈ ℂ \ [γ, ∞)`. -/
theorem deficiencyIndex_eq_on_compl_Ici [CompleteSpace H]
    {T : Submodule ℂ (H × H)} (hT : IsHermitian T) {γ : ℝ} (hlow : IsLowerBounded T γ)
    {z₁ z₂ : ℂ} (hz₁ : z₁.im ≠ 0 ∨ z₁.re < γ) (hz₂ : z₂.im ≠ 0 ∨ z₂.re < γ) :
    deficiencyIndex T z₁ = deficiencyIndex T z₂ := by
  let S : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ z.re < γ}
  have hsub : S ⊆ regularityDomain T :=
    fun z hz ↦ mem_regularityDomain_of_isLowerBounded hT hlow hz
  let _ : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_Ici γ)
  let ι : S → regularityDomain T := fun z ↦ ⟨z.1, hsub z.2⟩
  have hloc := (isLocallyConstant_deficiencyIndex hT).comp_continuous
    (continuous_subtype_val.subtype_mk _ : Continuous ι)
  exact hloc.apply_eq_of_preconnectedSpace ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩

end RegularityDomain

/-! ### Concrete witnesses on `EuclideanSpace ℂ (Fin 2)` and `ℓ²(ℕ)` -/

section Witnesses

/-- Non-trivial witness on `EuclideanSpace ℂ (Fin 2)`: there exists a closed Hermitian relation `T`
with `T ≠ ⊥`, `T ≠ T†`, deficiency indices `d_+ = d_- = 1`, and an explicit GKN-set `β` yielding
a self-adjoint extension `gknExtension T β`. -/
private theorem exists_closedHermitian_deficiencyIndex_one_gkn_euclideanSpace :
    ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))
      (β : Fin 1 → EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      T ≠ ⊥ ∧ T ≠ T.adjoint ∧
      IsClosed (T : Set (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) ∧
      IsHermitian T ∧
      deficiencyIndexPlus T = 1 ∧ deficiencyIndexMinus T = 1 ∧
      IsGKNSet T β ∧ T ≤ gknExtension T β ∧ IsSelfAdjointRel (gknExtension T β) := by
  let E₂ := EuclideanSpace ℂ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : E₂ := EuclideanSpace.single 1 (1 : ℂ)
  let T : Submodule ℂ (E₂ × E₂) := Submodule.span ℂ {(e₀, (0 : E₂))}
  have hon : Orthonormal ℂ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℂ)) :=
    EuclideanSpace.orthonormal_single
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := hon.2 (by decide)
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hon.norm_eq_one 1]; simp
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : E₂ ↦ x 0) h; simp [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun x : E₂ ↦ x 1) h; simp [e₁] at h1
  have hT_ne_bot : T ≠ ⊥ := fun h ↦ by
    have hmem : (e₀, (0 : E₂)) ∈ (⊥ : Submodule ℂ (E₂ × E₂)) := h ▸ Submodule.subset_span rfl
    exact he₀_ne (congrArg Prod.fst ((Submodule.mem_bot ℂ).mp hmem))
  have hT_closed : IsClosed (T : Set (E₂ × E₂)) := Submodule.isClosed_of_finiteDimensional T
  have hT_herm : IsHermitian T := by
    rw [isHermitian_iff_boundaryForm]; rintro p hp q hq
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hp
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hq
    simp [boundaryForm_def]
  have hadj_iff : ∀ y y' : E₂, (y, y') ∈ T.adjoint ↔ y' 0 = 0 := fun y y' ↦ by
    rw [mem_adjoint_iff_forall_boundaryForm]
    refine ⟨fun h ↦ ?_, fun hy0 p hp ↦ ?_⟩
    · have h0 := h (e₀, 0) (Submodule.subset_span rfl)
      rw [boundaryForm_apply, inner_zero_right, sub_zero, EuclideanSpace.inner_single_right,
        one_mul, map_eq_zero] at h0
      exact h0
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
      rw [boundaryForm_apply]
      have hin : ⟪y', c • e₀⟫_ℂ = 0 := by
        rw [inner_smul_right, EuclideanSpace.inner_single_right, hy0, map_zero, mul_zero, mul_zero]
      simp [hin]
  have hT_ne_adj : T ≠ T.adjoint := fun h ↦ by
    have hadj_mem : (e₁, (0 : E₂)) ∈ T.adjoint := (hadj_iff e₁ 0).mpr rfl
    rw [← h] at hadj_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hadj_mem
    have h1 := congrArg (fun p : E₂ × E₂ ↦ ⟪p.1, e₁⟫_ℂ) hc
    simp only [Prod.smul_fst, inner_smul_left, h01, mul_zero, h11] at h1
    exact zero_ne_one h1
  have hspan_e₁ : ∀ u : E₂, u 0 = 0 → u ∈ Submodule.span ℂ {e₁} := fun u hu0 ↦ by
    rw [Submodule.mem_span_singleton]; refine ⟨u 1, ?_⟩
    ext i; fin_cases i
    · dsimp [e₁]; rw [PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne (by decide),
        smul_zero, hu0]
    · dsimp [e₁]; rw [PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
  have hplus_eq : deficiencyPlus T = Submodule.span ℂ {e₁} := by
    ext u; rw [mem_deficiencyPlus_iff, hadj_iff]
    refine ⟨fun hu ↦ hspan_e₁ u ((mul_eq_zero.mp hu).resolve_left Complex.I_ne_zero), fun hu ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    dsimp [e₁]; rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.ofLp_single]; simp
  have hminus_eq : deficiencyMinus T = Submodule.span ℂ {e₁} := by
    ext v; rw [mem_deficiencyMinus_iff, hadj_iff]
    refine ⟨fun hv ↦
      hspan_e₁ v ((mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)),
      fun hv ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    dsimp [e₁]; rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.ofLp_single]; simp
  have hrank_p : Module.rank ℂ (deficiencyPlus T) = (1 : ℕ) := by
    rw [hplus_eq, ← Module.finrank_eq_rank, finrank_span_singleton he₁_ne, Nat.cast_one]
  have hrank_m : Module.rank ℂ (deficiencyMinus T) = (1 : ℕ) := by
    rw [hminus_eq, ← Module.finrank_eq_rank, finrank_span_singleton he₁_ne, Nat.cast_one]
  let β : Fin 1 → E₂ × E₂ := fun _ ↦ (e₁, 0)
  have hβ : IsGKNSet T β := by
    refine ⟨fun _ ↦ (hadj_iff e₁ 0).mpr rfl, fun c hc ↦ ?_, fun _ _ ↦ ?_⟩
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hc
      have h1 := congrArg (fun p : E₂ × E₂ ↦ ⟪p.1, e₁⟫_ℂ) ha
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Prod.smul_fst, inner_smul_left, β, h11, mul_one, h01, mul_zero] at h1
      have hc0 : c 0 = 0 := star_eq_zero.mp (by simpa using h1.symm)
      ext j; fin_cases j; exact hc0
    · simp [β, boundaryForm_def]
  obtain ⟨hle, hsa⟩ :=
    (isSelfAdjointRel_extension_iff_exists_isGKNSet hT_closed hT_herm hrank_p hrank_m
      (gknExtension T β)).mpr ⟨β, hβ, rfl⟩
  exact ⟨T, β, hT_ne_bot, hT_ne_adj, hT_closed, hT_herm,
    Module.finrank_eq_of_rank_eq hrank_p, Module.finrank_eq_of_rank_eq hrank_m, hβ, hle, hsa⟩

section L2Witnesses

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private def rightShiftFun (x : SeqHilbert) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

private lemma memℓp_rightShift (x : SeqHilbert) : Memℓp (rightShiftFun x) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp, ← summable_nat_add_iff 1]
  exact (lp.memℓp x).summable hp

private def rightShift : SeqHilbert →ₗᵢ[ℂ] SeqHilbert where
  toLinearMap :=
    { toFun := fun x ↦ ⟨rightShiftFun x, memℓp_rightShift x⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        rw [lp.coeFn_add, Pi.add_apply]; cases n <;> simp [rightShiftFun]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply]; cases n <;> simp [rightShiftFun] }
  norm_map' := fun x ↦ by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hsq : ‖(⟨rightShiftFun x, memℓp_rightShift x⟩ : SeqHilbert)‖ ^
        (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
      have hsum : Summable
          (fun n : ℕ ↦ ‖(⟨rightShiftFun x, memℓp_rightShift x⟩ : SeqHilbert) n‖ ^
            (2 : ℝ≥0∞).toReal) :=
        (lp.memℓp _).summable hp
      rw [Summable.tsum_eq_zero_add hsum]
      simp [rightShiftFun]
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by simp)).mp hsq

/-- Non-trivial witness on `ℓ²(ℕ)` (`lp (fun _ : ℕ ↦ ℂ) 2`) with `d_+ = d_- = 1` and an
explicit GKN-set yielding a self-adjoint extension. -/
private theorem exists_closedHermitian_deficiencyIndex_one_gkn_l2 :
    ∃ (T : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2))
      (β : Fin 1 → lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      T ≠ ⊥ ∧ T ≠ T.adjoint ∧
      IsClosed (T : Set (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsHermitian T ∧
      deficiencyIndexPlus T = 1 ∧ deficiencyIndexMinus T = 1 ∧
      IsGKNSet T β ∧ T ≤ gknExtension T β ∧ IsSelfAdjointRel (gknExtension T β) := by
  let e₀ : SeqHilbert := lp.single 2 0 (1 : ℂ)
  let e₁ : SeqHilbert := lp.single 2 1 (1 : ℂ)
  let L₀ : Submodule ℂ SeqHilbert := Submodule.span ℂ {e₀}
  let D₀ : Submodule ℂ SeqHilbert := L₀ᗮ
  let T : Submodule ℂ (SeqHilbert × SeqHilbert) := D₀.prod ⊥
  have hD₀_iff : ∀ x : SeqHilbert, x ∈ D₀ ↔ x 0 = 0 := fun x ↦ by
    rw [Submodule.mem_orthogonal']
    refine ⟨fun h ↦ ?_, fun hx0 y hy ↦ ?_⟩
    · have h0 := h e₀ (Submodule.subset_span rfl); simpa [e₀, lp.inner_single_right] using h0
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      dsimp [e₀]; rw [inner_smul_right, lp.inner_single_right, hx0, inner_zero_left, mul_zero]
  have he₁_mem : (e₁, (0 : SeqHilbert)) ∈ T := by
    rw [Submodule.mem_prod, hD₀_iff, Submodule.mem_bot]; exact ⟨by simp [e₁], rfl⟩
  have hT_ne_bot : T ≠ ⊥ := fun h ↦ by
    have h0 := congrArg (fun p : SeqHilbert × SeqHilbert ↦ p.1 1)
      ((Submodule.mem_bot ℂ).mp (h ▸ he₁_mem))
    simp [e₁] at h0
  have hT_closed : IsClosed (T : Set (SeqHilbert × SeqHilbert)) := by
    change IsClosed ((D₀ : Set SeqHilbert) ×ˢ ({(0 : SeqHilbert)} : Set SeqHilbert))
    exact L₀.isClosed_orthogonal.prod isClosed_singleton
  have hT_herm : IsHermitian T := by
    rw [isHermitian_iff_boundaryForm]; rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
    rw [Submodule.mem_prod, Submodule.mem_bot] at hx hy; dsimp only at hx hy
    rw [hx.2, hy.2, boundaryForm_apply, inner_zero_left, inner_zero_right, sub_zero]
  let _ : L₀.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ SeqHilbert _ _ _ L₀
      (Submodule.isClosed_of_finiteDimensional L₀).completeSpace_coe
  have hadj_iff : ∀ y y' : SeqHilbert, (y, y') ∈ T.adjoint ↔ y' ∈ L₀ := fun y y' ↦ by
    rw [mem_adjoint_iff_forall_boundaryForm]
    refine ⟨fun h ↦ ?_, fun hy' ⟨x, x'⟩ hx ↦ ?_⟩
    · rw [← L₀.orthogonal_orthogonal, Submodule.mem_orthogonal]; intro x hx
      have h0 := h (x, 0) (Submodule.mem_prod.mpr ⟨hx, rfl⟩)
      rwa [boundaryForm_apply, inner_zero_right, sub_zero, inner_eq_zero_symm] at h0
    · rw [Submodule.mem_prod, Submodule.mem_bot] at hx; dsimp only at hx
      rw [hx.2, boundaryForm_apply, inner_zero_right, sub_zero]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' L₀ x).mp hx.1 y' hy')
  have hT_ne_adj : T ≠ T.adjoint := fun h ↦ by
    have hadj_mem : (e₀, (0 : SeqHilbert)) ∈ T.adjoint := (hadj_iff e₀ 0).mpr L₀.zero_mem
    rw [← h] at hadj_mem
    have h0 : e₀ 0 = 0 := (hD₀_iff e₀).mp (Submodule.mem_prod.mp hadj_mem).1
    simp [e₀] at h0
  have hplus_eq : deficiencyPlus T = L₀ := by
    ext u; rw [mem_deficiencyPlus_iff, hadj_iff]
    exact ⟨fun hu ↦ by
      have hsm := L₀.smul_mem (-Complex.I) hu
      simpa [smul_smul, Complex.I_sq] using hsm, fun hu ↦ L₀.smul_mem Complex.I hu⟩
  have hminus_eq : deficiencyMinus T = L₀ := by
    ext v; rw [mem_deficiencyMinus_iff, hadj_iff]
    exact ⟨fun hv ↦ by
      have hsm := L₀.smul_mem Complex.I hv
      simpa [smul_smul, Complex.I_sq] using hsm, fun hv ↦ L₀.smul_mem (-Complex.I) hv⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : SeqHilbert ↦ x 0) h; simp [e₀] at h0
  have hrank_p : Module.rank ℂ (deficiencyPlus T) = (1 : ℕ) := by
    rw [hplus_eq, ← Module.finrank_eq_rank, finrank_span_singleton he₀_ne, Nat.cast_one]
  have hrank_m : Module.rank ℂ (deficiencyMinus T) = (1 : ℕ) := by
    rw [hminus_eq, ← Module.finrank_eq_rank, finrank_span_singleton he₀_ne, Nat.cast_one]
  let β : Fin 1 → SeqHilbert × SeqHilbert := fun _ ↦ (e₀, 0)
  have hβ : IsGKNSet T β := by
    refine ⟨fun _ ↦ (hadj_iff e₀ 0).mpr L₀.zero_mem, fun c hc ↦ ?_, fun _ _ ↦ ?_⟩
    · have hc0 : (c 0 • e₀) 0 = 0 := (hD₀_iff (c 0 • e₀)).mp (by
        simpa [β] using (Submodule.mem_prod.mp hc).1)
      have hc0' : c 0 = 0 := by simpa [e₀] using hc0
      ext j; fin_cases j; exact hc0'
    · simp [β, boundaryForm_def]
  obtain ⟨hle, hsa⟩ :=
    (isSelfAdjointRel_extension_iff_exists_isGKNSet hT_closed hT_herm hrank_p hrank_m
      (gknExtension T β)).mpr ⟨β, hβ, rfl⟩
  exact ⟨T, β, hT_ne_bot, hT_ne_adj, hT_closed, hT_herm,
    Module.finrank_eq_of_rank_eq hrank_p, Module.finrank_eq_of_rank_eq hrank_m, hβ, hle, hsa⟩

/-- Non-trivial witness on `ℓ²(ℕ)` (`lp (fun _ : ℕ ↦ ℂ) 2`) with `d_+ = 0 ≠ 1 = d_-` admitting
no self-adjoint extension. -/
private theorem exists_closedHermitian_ne_deficiency_no_extension_l2 :
    ∃ T : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      T ≠ ⊥ ∧ T ≠ T.adjoint ∧
      IsClosed (T : Set (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsHermitian T ∧
      deficiencyIndexPlus T = 0 ∧ deficiencyIndexMinus T = 1 ∧
      ¬ ∃ T₁ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
        T ≤ T₁ ∧ IsSelfAdjointRel T₁ := by
  let rs : SeqHilbert →ₗ[ℂ] SeqHilbert := LinearIsometry.toLinearMap rightShift
  let φ : SeqHilbert →ₗ[ℂ] SeqHilbert × SeqHilbert :=
    (LinearMap.id - rs).prod (Complex.I • (LinearMap.id + rs))
  let T : Submodule ℂ (SeqHilbert × SeqHilbert) := LinearMap.range φ
  let e₀ : SeqHilbert := lp.single 2 0 (1 : ℂ)
  have hφ : ∀ z : SeqHilbert, φ z = (z - rightShift z, Complex.I • (z + rightShift z)) :=
    fun _ ↦ rfl
  have hT_ne_bot : T ≠ ⊥ := fun h ↦ by
    have hmem : φ e₀ ∈ (⊥ : Submodule ℂ (SeqHilbert × SeqHilbert)) := h ▸ ⟨e₀, rfl⟩
    have h0 := congrArg (fun p : SeqHilbert × SeqHilbert ↦ p.1 0) ((Submodule.mem_bot ℂ).mp hmem)
    have hrs : rightShift e₀ 0 = 0 := rfl
    simp [hφ, e₀, hrs] at h0
  have hT_closed : IsClosed (T : Set (SeqHilbert × SeqHilbert)) := by
    rw [← isSeqClosed_iff_isClosed]; rintro un ⟨y, y'⟩ hun hlim; choose xn hxn using hun
    have hfst : ∀ n, xn n - rightShift (xn n) = (un n).1 :=
      fun n ↦ congrArg Prod.fst (hxn n)
    have hsnd : ∀ n, Complex.I • (xn n + rightShift (xn n)) = (un n).2 :=
      fun n ↦ congrArg Prod.snd (hxn n)
    have h1 : Filter.Tendsto (fun n ↦ xn n - rightShift (xn n)) Filter.atTop (𝓝 y) := by
      simp_rw [hfst]; exact continuous_fst.continuousAt.tendsto.comp hlim
    have h2 : Filter.Tendsto (fun n ↦ Complex.I • (xn n + rightShift (xn n)))
        Filter.atTop (𝓝 y') := by
      simp_rw [hsnd]; exact continuous_snd.continuousAt.tendsto.comp hlim
    let x : SeqHilbert := (1 / 2 : ℂ) • (y + (-Complex.I) • y')
    have hx_lim : Filter.Tendsto xn Filter.atTop (𝓝 x) := by
      have hsum := (h1.add (h2.const_smul (-Complex.I))).const_smul (1 / 2 : ℂ)
      refine hsum.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      have hI : (-Complex.I) * Complex.I = 1 := by linear_combination -Complex.I_sq
      have hadd : (xn n - rightShift (xn n)) + (xn n + rightShift (xn n)) =
          (2 : ℂ) • xn n := by rw [two_smul]; abel
      rw [smul_smul, hI, one_smul, hadd, smul_smul]; norm_num
    have hφ_cont : Continuous φ :=
      (continuous_id.sub rightShift.continuous).prodMk
        (continuous_const.smul (continuous_id.add rightShift.continuous))
    have hφ_lim : Filter.Tendsto (fun n ↦ φ (xn n)) Filter.atTop (𝓝 (φ x)) :=
      hφ_cont.continuousAt.tendsto.comp hx_lim
    have hφ_lim' : Filter.Tendsto (fun n ↦ φ (xn n)) Filter.atTop (𝓝 (y, y')) :=
      hlim.congr' (Filter.Eventually.of_forall fun n ↦ (hxn n).symm)
    exact ⟨x, (tendsto_nhds_unique hφ_lim' hφ_lim).symm⟩
  have hT_herm : IsHermitian T := by
    rw [isHermitian_iff_boundaryForm]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hφ x, hφ y, boundaryForm_apply]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_I, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, rightShift.inner_map_map]
    ring
  have hbf_plus : ∀ (x u : SeqHilbert),
      boundaryForm (𝕜 := ℂ) (φ x) (u, Complex.I • u) = -2 * Complex.I * ⟪u, x⟫_ℂ := fun x u ↦ by
    rw [hφ x, boundaryForm_apply]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_I, inner_sub_right, inner_add_right]
    ring
  have hbf_minus : ∀ (x v : SeqHilbert),
      boundaryForm (𝕜 := ℂ) (φ x) (v, (-Complex.I) • v) =
        -2 * Complex.I * ⟪v, rightShift x⟫_ℂ := fun x v ↦ by
    rw [hφ x, boundaryForm_apply]
    simp only [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
      inner_sub_right, inner_add_right]
    ring
  have h2I : (-2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  have hplus_eq : deficiencyPlus T = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    rw [mem_deficiencyPlus_iff, mem_adjoint_iff_forall_boundaryForm] at hu
    have h0 := hu (φ u) ⟨u, rfl⟩
    rw [hbf_plus u u, mul_eq_zero, or_iff_right h2I, inner_self_eq_zero] at h0; exact h0
  have hminus_eq : deficiencyMinus T = Submodule.span ℂ {e₀} := by
    ext v
    rw [mem_deficiencyMinus_iff, mem_adjoint_iff_forall_boundaryForm, Submodule.mem_span_singleton]
    constructor
    · intro hv; refine ⟨v 0, lp.ext <| funext fun n ↦ ?_⟩
      cases n with
      | zero => simp [e₀]
      | succ n =>
        have h0 := hv (φ (lp.single 2 n (1 : ℂ))) ⟨lp.single 2 n (1 : ℂ), rfl⟩
        rw [hbf_minus, mul_eq_zero, or_iff_right h2I] at h0
        have hrs : rightShift (lp.single 2 n (1 : ℂ)) =
            (lp.single 2 (n + 1) (1 : ℂ) : SeqHilbert) :=
          lp.ext <| funext fun k ↦ by
            cases k <;> simp [rightShift, rightShiftFun, Pi.single_apply]
        rw [hrs, lp.inner_single_right] at h0
        simp at h0
        simp [e₀, h0]
    · rintro ⟨c, rfl⟩ _ ⟨x, rfl⟩
      rw [hbf_minus, inner_smul_left, lp.inner_single_left]
      have hrs0 : rightShift x 0 = 0 := rfl; simp [hrs0]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : SeqHilbert ↦ x 0) h; simp [e₀] at h0
  have hidx_p : deficiencyIndexPlus T = 0 := by
    rw [deficiencyIndexPlus_def, deficiencyIndex_def, ← deficiencyPlus_eq_deficiencySubspace,
      hplus_eq, finrank_bot]
  have hidx_m : deficiencyIndexMinus T = 1 := by
    rw [deficiencyIndexMinus_def, deficiencyIndex_def, ← deficiencyMinus_eq_deficiencySubspace,
      hminus_eq, finrank_span_singleton he₀_ne]
  let _ : FiniteDimensional ℂ (deficiencyPlus T) := by rw [hplus_eq]; infer_instance
  let _ : FiniteDimensional ℂ (deficiencyMinus T) := by rw [hminus_eq]; infer_instance
  have hno_ext : ¬ ∃ T₁ : Submodule ℂ (SeqHilbert × SeqHilbert), T ≤ T₁ ∧ IsSelfAdjointRel T₁ := by
    rw [exists_isSelfAdjointRel_extension_iff_finrank hT_closed hT_herm, hidx_p, hidx_m]; norm_num
  have hT_ne_adj : T ≠ T.adjoint := fun h ↦
    hno_ext ⟨T, le_rfl, (isSelfAdjointRel_def (T := T)).mpr h.symm⟩
  exact ⟨T, hT_ne_bot, hT_ne_adj, hT_closed, hT_herm, hidx_p, hidx_m, hno_ext⟩

end L2Witnesses

end Witnesses

end PaperLib.LinearRelation

end
