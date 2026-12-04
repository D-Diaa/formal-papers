/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.GeneralizedSecondQuant

/-!
# Weyl-Shift Laws and Hilbert-Basis Expansions for Generalized Second Quantization

Weyl-shift conjugation of `SymmetricFock.dGammaGen` and orthonormal Hilbert-basis expansions for
`SymmetricFock.genCreateOp`, `SymmetricFock.genAnnihilOp`, `SymmetricFock.dGammaBounded`, and
`SymmetricFock.dGammaGen` on `SymmetricFock.SymFock H`:

1. **Weyl-shift domain invariance & conjugation of `dGammaGen`**: preservation of
   `(numberOp (H := H)).domain` under `weylShift η` and `(weylShift η).symm`, the real-part
   identity `inner_qMap_self_eq_re_inner_qMapAdjoint`, and the repaired Weyl-shift formula
   `weylShift_dGammaGen_weylShift_symm` (plus `weylOp_symm_dGammaGen_weylOp`).
2. **Hilbert-basis expansions for generalized field operators**: unconditional `HasSum` expansions
   `hasSum_genCreateOp_hilbertBasis` and `hasSum_genAnnihilOp_hilbertBasis`.
3. **Hilbert-basis expansion for `dGammaBounded`**: rank-one factorization `dGammaBounded_rankOne`
   and strong convergence of finite-basis double sums `tendsto_dGammaBounded_hilbertBasis`.
4. **Hilbert-basis expansions for `dGammaGen`**: split-basis strong convergence
   `tendsto_dGammaGen_splitHilbertBasis` for arbitrary admissible `T` via `splitBasisVec`, and
   arbitrary-basis convergence `tendsto_dGammaGen_hilbertBasis_of_mem_traceClass` when `T` is
   trace class.
5. **Concrete non-vacuity witness**: `dGammaGen_weylShift_complex_witness` on `H = ℂ`.

## Main declarations

* `SymmetricFock.weylShift_mem_numberOp_domain`, `SymmetricFock.weylShift_symm_mem_numberOp_domain`
* `SymmetricFock.inner_qMap_self_eq_re_inner_qMapAdjoint`,
  `SymmetricFock.weylShift_dGammaGen_weylShift_symm`, `SymmetricFock.weylOp_symm_dGammaGen_weylOp`
* `SymmetricFock.hasSum_genCreateOp_hilbertBasis`, `SymmetricFock.hasSum_genAnnihilOp_hilbertBasis`
* `SymmetricFock.dGammaBounded_rankOne`, `SymmetricFock.tendsto_dGammaBounded_hilbertBasis`
* `SymmetricFock.splitBasisVec`, `SymmetricFock.splitBasisVec_def`,
  `SymmetricFock.splitBasisVec_false`, `SymmetricFock.splitBasisVec_true`,
  `SymmetricFock.tendsto_dGammaGen_splitHilbertBasis`,
  `SymmetricFock.tendsto_dGammaGen_hilbertBasis_of_mem_traceClass`
* `SymmetricFock.dGammaGen_weylShift_complex_witness`
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Set Submodule Topology
open PaperLib.InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace lp TensorProduct Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

/-! ### 1. Weyl-Shift Domain Invariance and Conjugation of `dGammaGen` -/

section WeylShiftDomain
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `weylShift η` preserves `(numberOp (H := H)).domain`. -/
theorem weylShift_mem_numberOp_domain (η : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    weylShift η Ψ ∈ (numberOp (H := H)).domain := by
  rw [weylShift_apply, weylOp_symm]
  exact weylOp_mem_numberOp_domain (-η) hΨ

/-- `(weylShift η).symm` preserves `(numberOp (H := H)).domain`. -/
theorem weylShift_symm_mem_numberOp_domain (η : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    (weylShift η).symm Ψ ∈ (numberOp (H := H)).domain := by
  rw [weylShift_symm]
  exact weylOp_mem_numberOp_domain η hΨ

end WeylShiftDomain

section WeylShiftDGammaGen
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For self-adjoint `T`, the diagonal quadratic form `⟪qMap J η, T (qMap J η)⟫_ℂ` is real and
equals `Re ⟪η, qMapAdjoint J (T (qMap J η))⟫_ℂ`. -/
theorem inner_qMap_self_eq_re_inner_qMapAdjoint {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT_sa : IsSelfAdjoint T) (η : H) :
    ⟪qMap J η, T (qMap J η)⟫_ℂ = (((⟪η, qMapAdjoint J (T (qMap J η))⟫_ℂ).re : ℝ) : ℂ) := by
  have hsym : starRingEnd ℂ ⟪qMap J η, T (qMap J η)⟫_ℂ = ⟪qMap J η, T (qMap J η)⟫_ℂ := by
    rw [inner_conj_symm]
    exact hT_sa.isSymmetric (qMap J η) (qMap J η)
  rw [(Complex.conj_eq_iff_re.mp hsym).symm, re_inner_qMap_eq hJ η (T (qMap J η))]

omit [CompleteSpace H] in
private lemma eq_of_formalAdjoint_expVec {L₁ L₂ : (numberOp (H := H)).domain → SymFock H}
    {L₁' L₂' : H → SymFock H}
    (h1 : ∀ (v : H) (Ψ : (numberOp (H := H)).domain), ⟪L₁ Ψ, expVec v⟫_ℂ = ⟪Ψ.1, L₁' v⟫_ℂ)
    (h2 : ∀ (v : H) (Ψ : (numberOp (H := H)).domain), ⟪L₂ Ψ, expVec v⟫_ℂ = ⟪Ψ.1, L₂' v⟫_ℂ)
    (hmat : ∀ v u : H,
      ⟪expVec v, L₁ ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
        ⟪expVec v, L₂ ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ)
    (Ψ : (numberOp (H := H)).domain) : L₁ Ψ = L₂ Ψ := by
  have hadj : ∀ v : H, L₁' v = L₂' v := fun v ↦ eq_of_forall_inner_expVec_right fun u ↦ by
    calc ⟪L₁' v, expVec u⟫_ℂ = starRingEnd ℂ ⟪expVec u, L₁' v⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪L₁ ⟨expVec u, expVec_mem_numberOp_domain u⟩, expVec v⟫_ℂ := by
          rw [← h1 v ⟨expVec u, expVec_mem_numberOp_domain u⟩]
      _ = ⟪expVec v, L₁ ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ := inner_conj_symm _ _
      _ = ⟪expVec v, L₂ ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ := hmat v u
      _ = starRingEnd ℂ ⟪L₂ ⟨expVec u, expVec_mem_numberOp_domain u⟩, expVec v⟫_ℂ :=
          (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪expVec u, L₂' v⟫_ℂ := by
          rw [h2 v ⟨expVec u, expVec_mem_numberOp_domain u⟩]
      _ = ⟪L₂' v, expVec u⟫_ℂ := inner_conj_symm _ _
  exact eq_of_forall_inner_expVec_right fun v ↦ by rw [h1 v Ψ, h2 v Ψ, hadj v]

/-- **Weyl shift of generalized second quantization** for a self-adjoint admissible `T`:
`weylShift η ∘ dGammaGen J T hT y ∘ (weylShift η).symm =`
`dGammaGen J T hT (y + (1 / 2) q_J^* T q_J η) + (Re ⟪η, q_J^* T q_J η⟫ + 4 Re ⟪η, y⟫) I`
on `(numberOp (H := H)).domain`. -/
theorem weylShift_dGammaGen_weylShift_symm {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T)
    (hT_sa : IsSelfAdjoint T) (y η : H) (Ψ : (numberOp (H := H)).domain) :
    weylShift η (dGammaGen J T hT y
      ⟨(weylShift η).symm (Ψ : SymFock H), weylShift_symm_mem_numberOp_domain η Ψ.2⟩) =
      dGammaGen J T hT (y + (1 / 2 : ℂ) • qMapAdjoint J (T (qMap J η))) Ψ +
        ((((⟪η, qMapAdjoint J (T (qMap J η))⟫_ℂ).re + 4 * (⟪η, y⟫_ℂ).re : ℝ) : ℂ)) •
          (Ψ : SymFock H) := by
  let y' : H := y + (1 / 2 : ℂ) • qMapAdjoint J (T (qMap J η))
  let c : ℂ := (((⟪η, qMapAdjoint J (T (qMap J η))⟫_ℂ).re + 4 * (⟪η, y⟫_ℂ).re : ℝ) : ℂ)
  let L₁ : (numberOp (H := H)).domain → SymFock H := fun Φ ↦
    weylShift η (dGammaGen J T hT y
      ⟨(weylShift η).symm (Φ : SymFock H), weylShift_symm_mem_numberOp_domain η Φ.2⟩)
  let L₂ : (numberOp (H := H)).domain → SymFock H := fun Φ ↦
    dGammaGen J T hT y' Φ + c • (Φ : SymFock H)
  let L₁' : H → SymFock H := fun v ↦ L₁ ⟨expVec v, expVec_mem_numberOp_domain v⟩
  let L₂' : H → SymFock H := fun v ↦ L₂ ⟨expVec v, expVec_mem_numberOp_domain v⟩
  refine eq_of_formalAdjoint_expVec (L₁ := L₁) (L₂ := L₂) (L₁' := L₁') (L₂' := L₂')
    (fun v Φ ↦ by
      let WΦ : (numberOp (H := H)).domain :=
        ⟨(weylShift η).symm (Φ : SymFock H), weylShift_symm_mem_numberOp_domain η Φ.2⟩
      let Wv : (numberOp (H := H)).domain :=
        ⟨(weylShift η).symm (expVec v),
          weylShift_symm_mem_numberOp_domain η (expVec_mem_numberOp_domain v)⟩
      calc ⟪L₁ Φ, expVec v⟫_ℂ
          = ⟪(weylShift η).symm (weylShift η (dGammaGen J T hT y WΦ)),
              (weylShift η).symm (expVec v)⟫_ℂ := ((weylShift η).symm.inner_map_map _ _).symm
        _ = ⟪dGammaGen J T hT y WΦ, (Wv : SymFock H)⟫_ℂ := by rw [(weylShift η).symm_apply_apply]
        _ = ⟪(WΦ : SymFock H), dGammaGen J T hT y Wv⟫_ℂ :=
            dGammaGen_isFormalAdjoint J hT hT_sa y WΦ Wv
        _ = ⟪weylShift η ((weylShift η).symm (Φ : SymFock H)),
              weylShift η (dGammaGen J T hT y Wv)⟫_ℂ := ((weylShift η).inner_map_map _ _).symm
        _ = ⟪(Φ : SymFock H), L₁' v⟫_ℂ := by rw [(weylShift η).apply_symm_apply]; rfl)
    (fun v Φ ↦ by
      have hc : starRingEnd ℂ c = c := Complex.conj_ofReal _
      change ⟪dGammaGen J T hT y' Φ + c • (Φ : SymFock H), expVec v⟫_ℂ = _
      rw [inner_add_left, inner_smul_left,
        dGammaGen_isFormalAdjoint J hT hT_sa y' Φ ⟨expVec v, expVec_mem_numberOp_domain v⟩,
        hc, ← inner_smul_right, ← inner_add_right]; rfl)
    (fun v u ↦ by
      have hw : ∀ w : H, (weylShift η).symm (expVec w) = weylScalar η w • expVec (w + η) :=
        fun w ↦ by rw [weylShift_symm, weylOp_expVec, weylScalar_def]
      have hLHS1 : ⟪expVec v, L₁ ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
          ⟪(weylShift η).symm (expVec v), dGammaGen J T hT y
            ⟨(weylShift η).symm (expVec u),
              weylShift_symm_mem_numberOp_domain η (expVec_mem_numberOp_domain u)⟩⟫_ℂ := by
        dsimp only [L₁]
        rw [((weylShift η).symm.inner_map_map (expVec v) _).symm, (weylShift η).symm_apply_apply]
      have hW' : (⟨(weylShift η).symm (expVec u),
          weylShift_symm_mem_numberOp_domain η (expVec_mem_numberOp_domain u)⟩ :
          (dGammaGen J T hT y).domain) =
          weylScalar η u • ⟨expVec (u + η), expVec_mem_numberOp_domain (u + η)⟩ :=
        Subtype.ext (hw u)
      have hLHS2 : ⟪expVec v, L₁ ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
          starRingEnd ℂ (weylScalar η v) * weylScalar η u *
            ⟪expVec (v + η),
              dGammaGen J T hT y ⟨expVec (u + η), expVec_mem_numberOp_domain _⟩⟫_ℂ := by
        rw [hLHS1, hW', (dGammaGen J T hT y).map_smul, hw v, inner_smul_left, inner_smul_right]
        ring
      have hsplit1 : WithLp.toLp 2 (v + η, J (u + η)) = WithLp.toLp 2 (v, J u) + qMap J η := by
        rw [qMap_apply]; exact WithLp.ofLp_injective 2 <| Prod.ext rfl (map_add J u η)
      have hsplit2 : WithLp.toLp 2 (u + η, J (v + η)) = WithLp.toLp 2 (u, J v) + qMap J η := by
        rw [qMap_apply]; exact WithLp.ofLp_injective 2 <| Prod.ext rfl (map_add J v η)
      let F : WithLp 2 (H × H) := T (qMap J η)
      have hcross1 : ⟪WithLp.toLp 2 (v, J u), F⟫_ℂ = ⟪v, F.fst⟫_ℂ + ⟪J F.snd, u⟫_ℂ := by
        rw [WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, hJ.inner_left F.snd u]
      have hcross2 : ⟪qMap J η, T (WithLp.toLp 2 (u, J v))⟫_ℂ = ⟪F.fst, u⟫_ℂ + ⟪v, J F.snd⟫_ℂ := by
        have hF : (T†) (qMap J η) = F := by rw [hT_sa.adjoint_eq]
        rw [← ContinuousLinearMap.adjoint_inner_left T, hF, WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
        rw [← inner_conjLinearIsometryEquiv J (J v) F.snd, hJ.apply_apply]
      have hcross_sum : ⟪WithLp.toLp 2 (v, J u), F⟫_ℂ + ⟪qMap J η, T (WithLp.toLp 2 (u, J v))⟫_ℂ =
          ⟪v, qMapAdjoint J F⟫_ℂ + ⟪qMapAdjoint J F, u⟫_ℂ := by
        rw [hcross1, hcross2, qMapAdjoint_apply, inner_add_right, inner_add_left]; ring
      have hdiag : ⟪qMap J η, T (qMap J η)⟫_ℂ = (((⟪η, qMapAdjoint J F⟫_ℂ).re : ℝ) : ℂ) :=
        inner_qMap_self_eq_re_inner_qMapAdjoint hJ hT_sa η
      have hquad : ⟪WithLp.toLp 2 (v + η, J (u + η)), T (WithLp.toLp 2 (u + η, J (v + η)))⟫_ℂ =
          ⟪WithLp.toLp 2 (v, J u), T (WithLp.toLp 2 (u, J v))⟫_ℂ +
            ⟪v, qMapAdjoint J F⟫_ℂ + ⟪qMapAdjoint J F, u⟫_ℂ +
            (((⟪η, qMapAdjoint J F⟫_ℂ).re : ℝ) : ℂ) := by
        rw [hsplit1, hsplit2, map_add, inner_add_left, inner_add_right, inner_add_right, hdiag]
        linear_combination hcross_sum
      have hy_exp : 2 * ⟪v + η, y⟫_ℂ + 2 * ⟪y, u + η⟫_ℂ =
          2 * ⟪v, y⟫_ℂ + 2 * ⟪y, u⟫_ℂ + ((4 * (⟪η, y⟫_ℂ).re : ℝ) : ℂ) := by
        rw [inner_add_left, inner_add_right]
        have hre : ⟪η, y⟫_ℂ + ⟪y, η⟫_ℂ = ((2 * (⟪η, y⟫_ℂ).re : ℝ) : ℂ) := by
          rw [← inner_conj_symm y η, Complex.add_conj]
        push_cast at hre ⊢; linear_combination 2 * hre
      have hy'_v : 2 * ⟪v, y'⟫_ℂ = 2 * ⟪v, y⟫_ℂ + ⟪v, qMapAdjoint J F⟫_ℂ := by
        simp only [y', inner_add_right, inner_smul_right]; ring
      have hy'_u : 2 * ⟪y', u⟫_ℂ = 2 * ⟪y, u⟫_ℂ + ⟪qMapAdjoint J F, u⟫_ℂ := by
        simp only [y', inner_add_left, inner_smul_left, map_div₀, map_one, map_ofNat]; ring
      have hk := weylScalar_kernel_eq η v u
      rw [hLHS2, inner_expVec_dGammaGen_expVec_of_isConjugation hJ T hT y (v + η) (u + η)]
      have hLHS3 : starRingEnd ℂ (weylScalar η v) * weylScalar η u *
          ((⟪WithLp.toLp 2 (v + η, J (u + η)), T (WithLp.toLp 2 (u + η, J (v + η)))⟫_ℂ +
            T.blockEntry22.operatorTrace + 2 * ⟪v + η, y⟫_ℂ + 2 * ⟪y, u + η⟫_ℂ) *
            Complex.exp ⟪v + η, u + η⟫_ℂ) =
          (⟪WithLp.toLp 2 (v + η, J (u + η)), T (WithLp.toLp 2 (u + η, J (v + η)))⟫_ℂ +
            T.blockEntry22.operatorTrace + 2 * ⟪v + η, y⟫_ℂ + 2 * ⟪y, u + η⟫_ℂ) *
            Complex.exp ⟪v, u⟫_ℂ := by
        calc _ = (starRingEnd ℂ (weylScalar η v) * weylScalar η u * Complex.exp ⟪v + η, u + η⟫_ℂ) *
              (⟪WithLp.toLp 2 (v + η, J (u + η)), T (WithLp.toLp 2 (u + η, J (v + η)))⟫_ℂ +
                T.blockEntry22.operatorTrace + 2 * ⟪v + η, y⟫_ℂ + 2 * ⟪y, u + η⟫_ℂ) := by ring
          _ = _ := by rw [hk]; ring
      have hRHS : ⟪expVec v, L₂ ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
          (⟪WithLp.toLp 2 (v, J u), T (WithLp.toLp 2 (u, J v))⟫_ℂ +
            T.blockEntry22.operatorTrace + 2 * ⟪v, y'⟫_ℂ + 2 * ⟪y', u⟫_ℂ) *
            Complex.exp ⟪v, u⟫_ℂ + c * Complex.exp ⟪v, u⟫_ℂ := by
        have hdg := inner_expVec_dGammaGen_expVec_of_isConjugation hJ T hT y' v u
        have hsplit : ⟪expVec v, L₂ ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
            ⟪expVec v, dGammaGen J T hT y' ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ +
              c * ⟪expVec v, expVec u⟫_ℂ := by
          dsimp only [L₂]
          rw [inner_add_right, inner_smul_right]
          rfl
        rw [hsplit, hdg, inner_expVec]
      rw [hLHS3, hRHS, hquad, add_assoc _ (2 * ⟪v + η, y⟫_ℂ), hy_exp, hy'_v, hy'_u]
      simp only [c, F]; push_cast; ring) Ψ

/-- Equivalent `(weylOp η).symm ∘ dGammaGen J T hT y ∘ weylOp η` formulation of the Weyl shift law.
-/
theorem weylOp_symm_dGammaGen_weylOp {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T)
    (hT_sa : IsSelfAdjoint T) (y η : H) (Ψ : (numberOp (H := H)).domain) :
    (weylOp η).symm (dGammaGen J T hT y
      ⟨weylOp η (Ψ : SymFock H), weylOp_mem_numberOp_domain η Ψ.2⟩) =
      dGammaGen J T hT (y + (1 / 2 : ℂ) • qMapAdjoint J (T (qMap J η))) Ψ +
        ((((⟪η, qMapAdjoint J (T (qMap J η))⟫_ℂ).re + 4 * (⟪η, y⟫_ℂ).re : ℝ) : ℂ)) •
          (Ψ : SymFock H) := by
  let WΨ : (numberOp (H := H)).domain :=
    ⟨(weylShift η).symm (Ψ : SymFock H), weylShift_symm_mem_numberOp_domain η Ψ.2⟩
  let WΨ' : (numberOp (H := H)).domain :=
    ⟨weylOp η (Ψ : SymFock H), weylOp_mem_numberOp_domain η Ψ.2⟩
  have hsub : WΨ = WΨ' := Subtype.ext (DFunLike.congr_fun (weylShift_symm η) (Ψ : SymFock H))
  have h := weylShift_dGammaGen_weylShift_symm hJ hT hT_sa y η Ψ
  rw [weylShift_apply] at h
  exact (congrArg (fun x : (numberOp (H := H)).domain ↦
    (weylOp η).symm (dGammaGen J T hT y x)) hsub).symm.trans h

end WeylShiftDGammaGen

/-! ### 2. Hilbert-Basis Expansions for Generalized Field Operators -/

section GeneralizedFieldBasis
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unconditional Hilbert-basis expansion for `genCreateOp`:
`genCreateOp J F Ψ = ∑' i, ⟪bF i, F⟫_ℂ • genCreateOp J (bF i) Ψ`. -/
theorem hasSum_genCreateOp_hilbertBasis {κ : Type*} (J : H ≃ₗᵢ⋆[ℂ] H)
    (bF : HilbertBasis κ ℂ (WithLp 2 (H × H))) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    HasSum (fun i : κ ↦ ⟪bF i, F⟫_ℂ • genCreateOp J (bF i) Ψ) (genCreateOp J F Ψ) := by
  let L : WithLp 2 (H × H) →L[ℂ] SymFock H :=
    LinearMap.mkContinuous
      { toFun G := genCreateOp J G Ψ
        map_add' G₁ G₂ := genCreateOp_add J G₁ G₂ Ψ
        map_smul' c G := genCreateOp_smul J c G Ψ }
      (Real.sqrt 2 * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖)
      (fun G ↦ by
        change ‖genCreateOp J G Ψ‖ ≤ _
        simpa [mul_comm, mul_assoc] using norm_genCreateOp_le J G Ψ)
  have hsum := (bF.hasSum_repr F).mapL L
  refine hsum.congr_fun fun i ↦ ?_
  change ⟪bF i, F⟫_ℂ • genCreateOp J (bF i) Ψ = L (bF.repr F i • bF i)
  rw [L.map_smul, bF.repr_apply_apply]; rfl

/-- Unconditional Hilbert-basis expansion for `genAnnihilOp`:
`genAnnihilOp J F Ψ = ∑' i, ⟪F, bF i⟫_ℂ • genAnnihilOp J (bF i) Ψ`. -/
theorem hasSum_genAnnihilOp_hilbertBasis {κ : Type*} (J : H ≃ₗᵢ⋆[ℂ] H)
    (bF : HilbertBasis κ ℂ (WithLp 2 (H × H))) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    HasSum (fun i : κ ↦ ⟪F, bF i⟫_ℂ • genAnnihilOp J (bF i) Ψ) (genAnnihilOp J F Ψ) := by
  let L : WithLp 2 (H × H) →L[ℝ] SymFock H :=
    LinearMap.mkContinuous
      { toFun G := genAnnihilOp J G Ψ
        map_add' G₁ G₂ := genAnnihilOp_add J G₁ G₂ Ψ
        map_smul' r G := by
          change genAnnihilOp J ((r : ℂ) • G) Ψ = (r : ℂ) • genAnnihilOp J G Ψ
          rw [genAnnihilOp_smul, Complex.conj_ofReal] }
      (Real.sqrt 2 * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖)
      (fun G ↦ by
        change ‖genAnnihilOp J G Ψ‖ ≤ _
        simpa [mul_comm, mul_assoc] using norm_genAnnihilOp_le J G Ψ)
  have hsum := (bF.hasSum_repr F).mapL L
  refine hsum.congr_fun fun i ↦ ?_
  change ⟪F, bF i⟫_ℂ • genAnnihilOp J (bF i) Ψ = genAnnihilOp J (bF.repr F i • bF i) Ψ
  rw [genAnnihilOp_smul, bF.repr_apply_apply, inner_conj_symm]

end GeneralizedFieldBasis

/-! ### 3. Hilbert-Basis Expansion for Bounded Second Quantization `dGammaBounded` -/

section DGammaBoundedBasis
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma dirDerivPurePow_smul (n : ℕ) (h : H) (c : ℂ) (f : H) :
    TensorPow.dirDerivPurePow n h (c • f) = c • TensorPow.dirDerivPurePow n h f := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [TensorPow.dirDerivPurePow_succ, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      map_smul, ih, smul_add]

private lemma dGammaSector_smul (c : ℂ) (A : H →L[ℂ] H) (n : ℕ) :
    dGammaSector n (c • A) = c • dGammaSector n A := by
  cases n with
  | zero => rw [dGammaSector_zero, dGammaSector_zero, smul_zero]
  | succ m =>
    refine ext_symSector_clm fun h ↦ Subtype.ext ?_
    simp only [dGammaSector_symPow, smul_apply, Submodule.coe_smul, coe_dirDerivSymPow]
    exact dirDerivPurePow_smul (m + 1) h c (A h)

private lemma dGammaBounded_add (A B : H →L[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded (A + B) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      dGammaBounded A ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
        dGammaBounded B ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ :=
  lp.ext <| funext fun n ↦ by
    rw [dGammaBounded_apply, lp.coeFn_add, Pi.add_apply, dGammaBounded_apply, dGammaBounded_apply,
      dGammaSector_add, add_apply]

private lemma dGammaBounded_smul (c : ℂ) (A : H →L[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded (c • A) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      c • dGammaBounded A ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ :=
  lp.ext <| funext fun n ↦ by
    rw [dGammaBounded_apply, lp.coeFn_smul, Pi.smul_apply, dGammaBounded_apply,
      dGammaSector_smul, smul_apply]

private lemma dGammaBounded_zero (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded (0 : H →L[ℂ] H) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ = 0 := by
  have h := dGammaBounded_smul (0 : ℂ) (0 : H →L[ℂ] H) Ψ
  rwa [zero_smul, zero_smul] at h

private lemma dGammaBounded_finset_sum {α : Type*} (s : Finset α) (A : α → H →L[ℂ] H)
    (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded (∑ i ∈ s, A i) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      ∑ i ∈ s, dGammaBounded (A i) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, dGammaBounded_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dGammaBounded_add, ih]

private lemma dGammaSector_rankOne (m : ℕ) (f g : H) :
    dGammaSector (m + 1) (rankOne ℂ f g) = createSector m f ∘L annihilSector m g := by
  refine ext_symSector_clm fun h ↦ ?_
  rw [ContinuousLinearMap.comp_apply, annihilSector_symPow, map_smul, createSector_symPow,
    smul_smul, dGammaSector_symPow]
  have hdir : dirDerivSymPow (m + 1) h ((rankOne ℂ f g) h) =
      ⟪g, h⟫_ℂ • dirDerivSymPow (m + 1) h f := Subtype.ext <| by
    simp only [coe_dirDerivSymPow, rankOne_apply, Submodule.coe_smul]
    exact dirDerivPurePow_smul (m + 1) h ⟪g, h⟫_ℂ f
  have hmul : ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast
    exact mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [hdir]; congr 1
  calc ⟪g, h⟫_ℂ = ⟪g, h⟫_ℂ * (((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ)) := (mul_one _).symm.trans (by rw [hmul])
    _ = _ := by ring

/-- On rank-one operators `|f⟩⟨g|`, `dGammaBounded` factors as `a^*(f) a(g)` on
`(numberOp (H := H)).domain`. -/
theorem dGammaBounded_rankOne (f g : H) (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded (rankOne ℂ f g) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      createOp f ⟨annihilOp g ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
        annihilOp_mem_numberOpSqrt_domain g Ψ.2⟩ := by
  let Φ : (numberOpSqrt (H := H)).domain :=
    ⟨annihilOp g ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
      annihilOp_mem_numberOpSqrt_domain g Ψ.2⟩
  refine lp.ext <| funext fun n ↦ ?_
  cases n with
  | zero =>
    rw [dGammaBounded_apply, dGammaSector_zero, zero_apply]
    exact (createOp_apply_zero f Φ).symm
  | succ m =>
    rw [dGammaBounded_apply, dGammaSector_rankOne, ContinuousLinearMap.comp_apply]
    exact (createOp_apply_succ f Φ m).symm

private def basisProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (S : Finset ι) : E →L[ℂ] E :=
  ∑ i ∈ S, rankOne ℂ (b i) (b i)

private lemma basisProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (S : Finset ι) (x : E) :
    basisProj b S x = ∑ i ∈ S, ⟪b i, x⟫_ℂ • b i := by
  simp [basisProj, rankOne_apply]

private lemma norm_basisProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (S : Finset ι) : ‖basisProj b S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), basisProj_apply]
  have hsq : ((‖∑ i ∈ S, ⟪b i, x⟫_ℂ • b i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hself : ((‖∑ i ∈ S, ⟪b i, x⟫_ℂ • b i‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ i ∈ S, ⟪b i, x⟫_ℂ • b i, ∑ i ∈ S, ⟪b i, x⟫_ℂ • b i⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hself, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i
      (fun j _ hj ↦ by
        rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (Ne.symm hj), mul_zero, mul_zero])
      (fun hni ↦ absurd hi hni)]
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp only [one_pow, RCLike.ofReal_one, mul_one, Complex.conj_mul', Complex.ofReal_pow]
  have hreal : ‖∑ i ∈ S, ⟪b i, x⟫_ℂ • b i‖ ^ 2 = ∑ i ∈ S, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    exact_mod_cast hsq
  have hs : Summable fun i : ι ↦ ‖b.repr x i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (b.repr x)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hnorm_repr : ∑' i : ι, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h, b.repr.norm_map]
  rw [hreal]
  calc ∑ i ∈ S, ‖⟪b i, x⟫_ℂ‖ ^ 2
      = ∑ i ∈ S, ‖b.repr x i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [b.repr_apply_apply]
    _ ≤ ∑' i : ι, ‖b.repr x i‖ ^ 2 := hs.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
    _ = ‖x‖ ^ 2 := hnorm_repr

private lemma tendsto_basisProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (b : HilbertBasis ι ℂ E) (x : E) :
    Tendsto (fun S : Finset ι ↦ basisProj b S x) atTop (𝓝 x) :=
  (b.hasSum_repr x).congr fun S ↦ by
    rw [basisProj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change b.repr x i • b i = ⟪b i, x⟫_ℂ • b i; rw [b.repr_apply_apply]

private lemma basisProj_comp_comp_basisProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) (S : Finset ι) :
    basisProj b S ∘L T ∘L basisProj b S =
      ∑ i ∈ S, ∑ j ∈ S, ⟪b i, T (b j)⟫_ℂ • rankOne ℂ (b i) (b j) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, basisProj_apply, map_sum, map_smul,
    sum_apply, smul_apply, rankOne_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

private lemma opNorm_basisProj_comp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} (b : HilbertBasis ι ℂ E) (B : E →L[ℂ] E) (S : Finset ι) :
    ‖basisProj b S ∘L B ∘L basisProj b S‖ ≤ ‖B‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_basisProj_le b S)).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_basisProj_le b S))))

private lemma tendsto_comp_basisProj_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) (x : E) :
    Tendsto (fun S : Finset ι ↦ (basisProj b S ∘L T ∘L basisProj b S) x) atTop (𝓝 (T x)) := by
  have h1 : Tendsto (fun S : Finset ι ↦ basisProj b S (T (basisProj b S x) - T x)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have ht : Tendsto (fun S : Finset ι ↦ 1 * ‖T (basisProj b S x) - T x‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
        ((T.continuous.tendsto x).comp (tendsto_basisProj_apply b x))).const_mul 1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_) ht
    exact ((basisProj b S).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_basisProj_le b S) (norm_nonneg _))
  have h12 : Tendsto (fun S : Finset ι ↦
      basisProj b S (T (basisProj b S x) - T x) + basisProj b S (T x)) atTop (𝓝 (T x)) := by
    simpa using h1.add (tendsto_basisProj_apply b (T x))
  refine h12.congr fun S ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, map_sub, sub_add_cancel]

private lemma norm_derivPow_apply_le (A : H →L[ℂ] H) (m : ℕ) {M : ℝ}
    (hA : (m + 1 : ℝ) * ‖A‖ ≤ M) (v : TensorPow H (m + 1)) :
    ‖TensorPow.derivPow A (m + 1) v‖ ≤ M * ‖v‖ := by
  have h := TensorPow.norm_derivPow_le A (m + 1)
  push_cast at h
  exact ((TensorPow.derivPow A (m + 1)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h.trans hA) (norm_nonneg v))

private lemma tendsto_derivPow_apply {α : Type*} {l : Filter α} {F : α → H →L[ℂ] H}
    {B : H →L[ℂ] H} {C : ℝ} (hF_norm : ∀ a, ‖F a‖ ≤ C)
    (hF_lim : ∀ x : H, Tendsto (fun a ↦ F a x) l (𝓝 (B x))) :
    ∀ (n : ℕ) (ψ : TensorPow H n),
      Tendsto (fun a ↦ TensorPow.derivPow (F a) n ψ) l (𝓝 (TensorPow.derivPow B n ψ))
  | 0, _ => by simp [tendsto_const_nhds]
  | m + 1, ψ => by
    have ih := fun χ : TensorPow H m ↦ tendsto_derivPow_apply hF_norm hF_lim m χ
    let S : Submodule ℂ (TensorPow H (m + 1)) :=
      { carrier := {χ | Tendsto (fun a ↦ TensorPow.derivPow (F a) (m + 1) χ) l
          (𝓝 (TensorPow.derivPow B (m + 1) χ))}
        zero_mem' := by simp [tendsto_const_nhds]
        add_mem' := fun {a b} ha hb ↦ by
          dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
          simpa only [map_add] using ha.add hb
        smul_mem' := fun c {a} ha ↦ by
          dsimp only [Set.mem_ofPred_eq] at ha ⊢
          simpa only [map_smul] using ha.const_smul c }
    have hmem (χ : TensorPow H (m + 1)) :
        χ ∈ S ↔ Tendsto (fun a ↦ TensorPow.derivPow (F a) (m + 1) χ) l
          (𝓝 (TensorPow.derivPow B (m + 1) χ)) := Iff.rfl
    have hcl : IsClosed (S : Set (TensorPow H (m + 1))) := by
      rw [← closure_subset_iff_isClosed]; intro χ hχ
      rw [SetLike.mem_coe, hmem, Metric.tendsto_nhds]; intro ε hε
      let M : ℝ := max ((m + 1 : ℝ) * C) ((m + 1 : ℝ) * ‖B‖) + 1
      have hM : 0 < M := by
        have hB : 0 ≤ (m + 1 : ℝ) * ‖B‖ := by positivity
        linarith [le_max_right ((m + 1 : ℝ) * C) ((m + 1 : ℝ) * ‖B‖)]
      obtain ⟨ξ, hξS, hdist⟩ := Metric.mem_closure_iff.mp hχ (ε / (3 * M)) (by positivity)
      rw [dist_eq_norm] at hdist
      filter_upwards [(Metric.tendsto_nhds.mp ((hmem ξ).mp hξS)) (ε / 3) (by positivity)] with a ha
      rw [dist_eq_norm] at ha ⊢
      have h1 : ‖TensorPow.derivPow (F a) (m + 1) (χ - ξ)‖ ≤ M * ‖χ - ξ‖ := by
        refine norm_derivPow_apply_le (F a) m ?_ _
        have hna := mul_le_mul_of_nonneg_left (hF_norm a) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
        linarith [le_max_left ((m + 1 : ℝ) * C) ((m + 1 : ℝ) * ‖B‖)]
      have h2 : ‖TensorPow.derivPow B (m + 1) (ξ - χ)‖ ≤ M * ‖χ - ξ‖ :=
        (norm_derivPow_apply_le B m (M := M)
          (by linarith [le_max_right ((m + 1 : ℝ) * C) ((m + 1 : ℝ) * ‖B‖)]) _).trans_eq
          (by rw [norm_sub_rev])
      have hsub : TensorPow.derivPow (F a) (m + 1) χ - TensorPow.derivPow B (m + 1) χ =
          TensorPow.derivPow (F a) (m + 1) (χ - ξ) +
            (TensorPow.derivPow (F a) (m + 1) ξ - TensorPow.derivPow B (m + 1) ξ) +
            TensorPow.derivPow B (m + 1) (ξ - χ) := by
        rw [map_sub, map_sub]; abel
      have htri : ‖TensorPow.derivPow (F a) (m + 1) χ - TensorPow.derivPow B (m + 1) χ‖ ≤
          M * ‖χ - ξ‖ +
            ‖TensorPow.derivPow (F a) (m + 1) ξ - TensorPow.derivPow B (m + 1) ξ‖ +
            M * ‖χ - ξ‖ := by
        rw [hsub]
        exact (norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add h1 le_rfl)) h2)
      have hMdist : M * ‖χ - ξ‖ < ε / 3 :=
        (mul_lt_mul_of_pos_left hdist hM).trans_eq (by field_simp [hM.ne'])
      linarith
    have htmul (v : H) (ξ : TensorPow H m) : TensorPow.succIncl m (v ⊗ₜ[ℂ] ξ) ∈ S := by
      rw [hmem]
      let f₁ : H → TensorPow H (m + 1) := fun w ↦ TensorPow.succIncl m (w ⊗ₜ[ℂ] ξ)
      let f₂ : TensorPow H m → TensorPow H (m + 1) := fun χ ↦ TensorPow.succIncl m (v ⊗ₜ[ℂ] χ)
      have hf₁ : Continuous f₁ := (TensorPow.succIncl m).continuous.comp
        ((TensorProduct.mkL ℂ H (TensorPow H m)).continuous₂.comp
          (continuous_id.prodMk continuous_const))
      have hf₂ : Continuous f₂ := (TensorPow.succIncl m).continuous.comp
        ((TensorProduct.mkL ℂ H (TensorPow H m)).continuous₂.comp
          (continuous_const.prodMk continuous_id))
      have hfun : (fun a ↦ TensorPow.derivPow (F a) (m + 1) (TensorPow.succIncl m (v ⊗ₜ[ℂ] ξ))) =
          fun a ↦ f₁ (F a v) + f₂ (TensorPow.derivPow (F a) m ξ) := funext fun a ↦
        TensorPow.derivPow_succ_tmul (F a) m v ξ
      rw [hfun, TensorPow.derivPow_succ_tmul]
      exact ((hf₁.tendsto (B v)).comp (hF_lim v)).add ((hf₂.tendsto _).comp (ih ξ))
    have hrng : Set.range (TensorPow.succIncl (H := H) m) ⊆ (S : Set (TensorPow H (m + 1))) := by
      rintro _ ⟨x, rfl⟩
      exact TensorProduct.inductionOn x (fun v ξ ↦ htmul v ξ)
        (fun x y hx hy ↦ by rw [map_add]; exact S.add_mem hx hy)
    exact hcl.closure_subset_iff.mpr hrng (TensorPow.denseRange_succIncl m ψ)

private lemma tendsto_finset_sum' {α ι E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset ι) {f : ι → α → E} {g : ι → E} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_dGammaSector_apply_le (m : ℕ) (A : H →L[ℂ] H) {M : ℝ}
    (hA : ‖A‖ ≤ M) (ψ : SymSector H m) :
    ‖dGammaSector m A ψ‖ ≤ M * ((m : ℝ) * ‖ψ‖) :=
  ((dGammaSector m A).le_opNorm ψ).trans
    ((mul_le_mul_of_nonneg_right
      ((norm_dGammaSector_le m A).trans (mul_le_mul_of_nonneg_left hA (by positivity)))
      (norm_nonneg ψ)).trans_eq (by ring))

private lemma tendsto_dGammaBounded_of_tendsto_sot {α : Type*} {l : Filter α}
    {F : α → H →L[ℂ] H} {B : H →L[ℂ] H} {C : ℝ} (hF_norm : ∀ a, ‖F a‖ ≤ C)
    (hF_lim : ∀ x : H, Tendsto (fun a ↦ F a x) l (𝓝 (B x)))
    (Ψ : (numberOp (H := H)).domain) :
    Tendsto (fun a ↦ dGammaBounded (F a) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩)
      l (𝓝 (dGammaBounded B ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max C ‖B‖ + 1
  have hM : 0 < M := by linarith [norm_nonneg B, le_max_right C ‖B‖]
  have hs_dom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2) :=
    (mem_numberOp_domain_iff _).mp Ψ.2
  have htend_tail : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2)) :=
    hs_dom.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend_tail) (ε ^ 2 / (8 * M ^ 2)) (by positivity))
  have hN_tail : (2 * M) ^ 2 * ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (k + N)‖ ^ 2 <
      ε ^ 2 / 2 := by
    have hsplit := hs_dom.sum_add_tsum_nat_add N
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
      rw [← hsplit, add_sub_cancel_left]; exact tsum_nonneg fun _ ↦ by positivity),
      ← hsplit, add_sub_cancel_left] at hdist
    exact (mul_lt_mul_of_pos_left hdist (by positivity : 0 < (2 * M) ^ 2)).trans_eq
      (by field_simp [hM.ne']; norm_num)
  have hsec : ∀ n : ℕ, Tendsto (fun a ↦ ‖dGammaSector n (F a) ((Ψ : SymFock H) n) -
      dGammaSector n B ((Ψ : SymFock H) n)‖ ^ 2) l (𝓝 0) := fun n ↦ by
    have h1 : Tendsto (fun a ↦ dGammaSector n (F a) ((Ψ : SymFock H) n)) l
        (𝓝 (dGammaSector n B ((Ψ : SymFock H) n))) := by
      rw [tendsto_subtype_rng]
      exact tendsto_derivPow_apply hF_norm hF_lim n ((Ψ : SymFock H) n)
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h1).pow 2
  have hhead : Tendsto (fun a ↦ ∑ n ∈ Finset.range N,
      ‖dGammaSector n (F a) ((Ψ : SymFock H) n) -
        dGammaSector n B ((Ψ : SymFock H) n)‖ ^ 2) l (𝓝 0) := by
    simpa using tendsto_finset_sum' (Finset.range N) fun n _ ↦ hsec n
  filter_upwards [(Metric.tendsto_nhds.mp hhead) (ε ^ 2 / 2) (by positivity)] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at ha
  rw [dist_eq_norm]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  let Ξa := dGammaBounded (F a) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩
  let ΞB := dGammaBounded B ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩
  have hnorm_sq : ‖Ξa - ΞB‖ ^ 2 = ∑' n : ℕ, ‖(Ξa - ΞB) n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Ξa - ΞB)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hs_diff : Summable (fun n : ℕ ↦ ‖(Ξa - ΞB) n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (Ξa - ΞB)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have htail_bd : ∀ k : ℕ, ‖(Ξa - ΞB) (k + N)‖ ^ 2 ≤
      (2 * M) ^ 2 * (((k + N : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (k + N)‖ ^ 2) := fun k ↦ by
    have hFa : ‖F a‖ ≤ M := (hF_norm a).trans (le_trans (le_max_left C ‖B‖) (by linarith))
    have hB : ‖B‖ ≤ M := le_trans (le_max_right C ‖B‖) (by linarith)
    have h1 := norm_dGammaSector_apply_le (k + N) (F a) hFa ((Ψ : SymFock H) (k + N))
    have h2 := norm_dGammaSector_apply_le (k + N) B hB ((Ψ : SymFock H) (k + N))
    have hsub : ‖(Ξa - ΞB) (k + N)‖ ≤ 2 * M * (((k + N : ℕ) : ℝ) * ‖(Ψ : SymFock H) (k + N)‖) := by
      rw [lp.coeFn_sub, Pi.sub_apply, dGammaBounded_apply, dGammaBounded_apply]
      exact (norm_sub_le _ _).trans (by linarith)
    exact (pow_le_pow_left₀ (norm_nonneg _) hsub 2).trans_eq (by ring)
  have htsum_tail : (∑' k : ℕ, ‖(Ξa - ΞB) (k + N)‖ ^ 2) ≤
      (2 * M) ^ 2 * ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (k + N)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum htail_bd ((summable_nat_add_iff N).mpr hs_diff)
      (((summable_nat_add_iff N).mpr hs_dom).mul_left _)
  have hhead_eq : ∑ n ∈ Finset.range N, ‖(Ξa - ΞB) n‖ ^ 2 =
      ∑ n ∈ Finset.range N,
        ‖dGammaSector n (F a) ((Ψ : SymFock H) n) - dGammaSector n B ((Ψ : SymFock H) n)‖ ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, dGammaBounded_apply, dGammaBounded_apply]
  rw [hnorm_sq, ← hs_diff.sum_add_tsum_nat_add N, hhead_eq]
  linarith [ha, hN_tail, htsum_tail]

/-- **Hilbert-basis expansion for bounded second quantization `dGammaBounded`**:
`∑ i ∈ S, ∑ j ∈ S, ⟪b i, B (b j)⟫_ℂ • a^*(b i) a(b j) Ψ → dGammaBounded B Ψ` along `atTop`. -/
theorem tendsto_dGammaBounded_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    (B : H →L[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, ∑ j ∈ S, ⟪b i, B (b j)⟫_ℂ •
        createOp (b i) ⟨annihilOp (b j) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
          annihilOp_mem_numberOpSqrt_domain (b j) Ψ.2⟩)
      atTop (𝓝 (dGammaBounded B ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain B Ψ.2⟩)) := by
  have hlim := tendsto_dGammaBounded_of_tendsto_sot
    (F := fun S : Finset ι ↦ basisProj b S ∘L B ∘L basisProj b S) (B := B) (C := ‖B‖)
    (fun S ↦ opNorm_basisProj_comp_le b B S) (fun x ↦ tendsto_comp_basisProj_comp b B x) Ψ
  refine hlim.congr fun S ↦ ?_
  rw [basisProj_comp_comp_basisProj b B S, dGammaBounded_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dGammaBounded_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dGammaBounded_smul, dGammaBounded_rankOne]

end DGammaBoundedBasis

/-! ### 4. Hilbert-Basis Expansions for Generalized Second Quantization `dGammaGen` -/

section DGammaGenBasis
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Split Hilbert-basis vectors `(b i, 0)` (at `(false, i)`) and `(0, b i)` (at `(true, i)`)
in `WithLp 2 (H × H)` indexed by `Bool × ι`. -/
def splitBasisVec {ι : Type*} (b : HilbertBasis ι ℂ H) (p : Bool × ι) : WithLp 2 (H × H) :=
  Bool.rec (WithLp.toLp 2 (b p.2, (0 : H))) (WithLp.toLp 2 ((0 : H), b p.2)) p.1

/-- Definitional formula for `SymmetricFock.splitBasisVec`. -/
theorem splitBasisVec_def {ι : Type*} (b : HilbertBasis ι ℂ H) (p : Bool × ι) :
    splitBasisVec b p =
      Bool.rec (WithLp.toLp 2 (b p.2, (0 : H))) (WithLp.toLp 2 ((0 : H), b p.2)) p.1 := by rfl

/-- Evaluation of `splitBasisVec` on `(false, i)`. -/
@[simp, grind =] theorem splitBasisVec_false {ι : Type*} (b : HilbertBasis ι ℂ H) (i : ι) :
    splitBasisVec b (false, i) = WithLp.toLp 2 (b i, (0 : H)) := by rfl

/-- Evaluation of `splitBasisVec` on `(true, i)`. -/
@[simp, grind =] theorem splitBasisVec_true {ι : Type*} (b : HilbertBasis ι ℂ H) (i : ι) :
    splitBasisVec b (true, i) = WithLp.toLp 2 ((0 : H), b i) := by rfl

end DGammaGenBasis

section DGammaGenBasisComplete
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma antiConjOp_sub (J : H ≃ₗᵢ⋆[ℂ] H) (A B : H →L[ℂ] H) :
    antiConjOp J (A - B) = antiConjOp J A - antiConjOp J B := by
  ext x; simp [antiConjOp_apply]

private lemma norm_fstL_le_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ‖WithLp.fstL 2 ℂ E F‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul, WithLp.fstL_apply] using WithLp.norm_fst_le E x

private lemma norm_sndL_le_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ‖WithLp.sndL 2 ℂ E F‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul, WithLp.sndL_apply] using WithLp.norm_snd_le E x

private lemma norm_inlL_le_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ‖WithLp.inlL 2 ℂ E F‖ ≤ 1 := by
  simpa only [WithLp.toContinuousLinearMap_inlLi] using
    (WithLp.inlLi 2 ℂ E F).norm_toContinuousLinearMap_le

private lemma norm_inrL_le_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ‖WithLp.inrL 2 ℂ E F‖ ≤ 1 := by
  simpa only [WithLp.toContinuousLinearMap_inrLi] using
    (WithLp.inrLi 2 ℂ E F).norm_toContinuousLinearMap_le

private lemma pairCreateOp_congr_op {J : H ≃ₗᵢ⋆[ℂ] H} {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) (h : A = B)
    (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J A hA Ψ = pairCreateOp J B hB Ψ := by subst h; rfl

private lemma pairAnnihilOp_congr_op {J : H ≃ₗᵢ⋆[ℂ] H} {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) (h : A = B)
    (Ψ : (numberOp (H := H)).domain) :
    pairAnnihilOp J A hA Ψ = pairAnnihilOp J B hB Ψ := by subst h; rfl

private lemma dGammaGen_congr_op (J : H ≃ₗᵢ⋆[ℂ] H)
    {S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hS : IsGenSecondQuantAdmissible S) (hT : IsGenSecondQuantAdmissible T) (h : S = T)
    (y : H) (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J S hS y Ψ = dGammaGen J T hT y Ψ := by subst h; rfl

private lemma isGenSecondQuantAdmissible_finset_sum {α : Type*} (s : Finset α)
    (A : α → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hA : ∀ a, IsGenSecondQuantAdmissible (A a)) :
    IsGenSecondQuantAdmissible (∑ a ∈ s, A a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isGenSecondQuantAdmissible_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a).add ih

private lemma dGammaGen_finset_sum_zero {α : Type*} (J : H ≃ₗᵢ⋆[ℂ] H) (s : Finset α)
    (A : α → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hA : ∀ a, IsGenSecondQuantAdmissible (A a))
    (hSum : IsGenSecondQuantAdmissible (∑ a ∈ s, A a)) (Ψ : (numberOp (H := H)).domain) :
    (∑ a ∈ s, dGammaGen J (A a) (hA a) 0 Ψ) = dGammaGen J (∑ a ∈ s, A a) hSum 0 Ψ := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact (dGammaGen_congr_op J hSum isGenSecondQuantAdmissible_zero Finset.sum_empty 0 Ψ).trans
      (dGammaGen_zero J Ψ) |>.symm
  | insert a s ha ih =>
    have hs_adm := isGenSecondQuantAdmissible_finset_sum s A hA
    rw [Finset.sum_insert ha, ih hs_adm]
    have hadd := dGammaGen_add J (hA a) hs_adm 0 0 Ψ
    rw [add_zero] at hadd
    rw [← hadd]
    exact dGammaGen_congr_op J _ hSum (Finset.sum_insert ha).symm 0 Ψ

private lemma sum_rankOne_comp_comp_sum_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {κ : Type*} (e : κ → E) (U : Finset κ) (T : E →L[ℂ] E) :
    (∑ p ∈ U, rankOne ℂ (e p) (e p)) ∘L T ∘L (∑ q ∈ U, rankOne ℂ (e q) (e q)) =
      ∑ p ∈ U, ∑ q ∈ U, ⟪e p, T (e q)⟫_ℂ • rankOne ℂ (e p) (e q) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, rankOne_apply, map_sum,
    map_smul, smul_smul]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]

private lemma dGammaGen_basis_quad_sum_eq {κ : Type*} (J : H ≃ₗᵢ⋆[ℂ] H)
    (e : κ → WithLp 2 (H × H)) (U : Finset κ)
    (T Q : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hQ : Q = ∑ p ∈ U, rankOne ℂ (e p) (e p))
    (hQT : IsGenSecondQuantAdmissible (Q ∘L T ∘L Q)) (Ψ : (numberOp (H := H)).domain) :
    (∑ p ∈ U, ∑ q ∈ U, ⟪e p, T (e q)⟫_ℂ •
        genCreateOp J (e p) ⟨genAnnihilOp J (e q)
            ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
          genAnnihilOp_mem_numberOpSqrt_domain J (e q) Ψ.2⟩) =
      dGammaGen J (Q ∘L T ∘L Q) hQT 0 Ψ := by
  have hsum_op : Q ∘L T ∘L Q =
      ∑ p ∈ U, ∑ q ∈ U, ⟪e p, T (e q)⟫_ℂ • rankOne ℂ (e p) (e q) :=
    hQ ▸ sum_rankOne_comp_comp_sum_rankOne e U T
  have hadm1 : ∀ p q, IsGenSecondQuantAdmissible (⟪e p, T (e q)⟫_ℂ • rankOne ℂ (e p) (e q)) :=
    fun p q ↦ (isGenSecondQuantAdmissible_rankOne (e p) (e q)).smul _
  have hadm2 : ∀ p, IsGenSecondQuantAdmissible
      (∑ q ∈ U, ⟪e p, T (e q)⟫_ℂ • rankOne ℂ (e p) (e q)) :=
    fun p ↦ isGenSecondQuantAdmissible_finset_sum U _ (hadm1 p)
  have h1 : (∑ p ∈ U, ∑ q ∈ U, ⟪e p, T (e q)⟫_ℂ •
        genCreateOp J (e p) ⟨genAnnihilOp J (e q)
            ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
          genAnnihilOp_mem_numberOpSqrt_domain J (e q) Ψ.2⟩) =
      ∑ p ∈ U, ∑ q ∈ U, dGammaGen J (⟪e p, T (e q)⟫_ℂ • rankOne ℂ (e p) (e q))
        (hadm1 p q) 0 Ψ :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [dGammaGen_smul_zero J _ (isGenSecondQuantAdmissible_rankOne (e p) (e q)) Ψ,
        dGammaGen_rankOne_zero_pair]
  have h2 : ∀ p ∈ U,
      (∑ q ∈ U, dGammaGen J (⟪e p, T (e q)⟫_ℂ • rankOne ℂ (e p) (e q)) (hadm1 p q) 0 Ψ) =
      dGammaGen J (∑ q ∈ U, ⟪e p, T (e q)⟫_ℂ • rankOne ℂ (e p) (e q)) (hadm2 p) 0 Ψ :=
    fun p _ ↦ dGammaGen_finset_sum_zero J U _ (hadm1 p) (hadm2 p) Ψ
  rw [h1, Finset.sum_congr rfl h2,
    dGammaGen_finset_sum_zero J U _ hadm2 (isGenSecondQuantAdmissible_finset_sum U _ hadm2) Ψ]
  exact dGammaGen_congr_op J _ hQT hsum_op.symm 0 Ψ

omit [CompleteSpace H] in
private lemma sum_genCreateOp_eq {κ : Type*} (J : H ≃ₗᵢ⋆[ℂ] H) (e : κ → WithLp 2 (H × H))
    (U : Finset κ) (F : WithLp 2 (H × H)) (Ψs : (numberOpSqrt (H := H)).domain) :
    (∑ p ∈ U, ⟪e p, F⟫_ℂ • genCreateOp J (e p) Ψs) =
      genCreateOp J ((∑ p ∈ U, rankOne ℂ (e p) (e p)) F) Ψs := by
  classical
  induction U using Finset.induction with
  | empty =>
    have h0 := genCreateOp_smul J (0 : ℂ) F Ψs
    rw [zero_smul, zero_smul] at h0
    rw [Finset.sum_empty, Finset.sum_empty, zero_apply, h0]
  | insert p U hp ih =>
    rw [Finset.sum_insert hp, ih, Finset.sum_insert hp, add_apply, sum_apply,
      rankOne_apply, genCreateOp_add, genCreateOp_smul]

omit [CompleteSpace H] in
private lemma sum_genAnnihilOp_eq {κ : Type*} (J : H ≃ₗᵢ⋆[ℂ] H) (e : κ → WithLp 2 (H × H))
    (U : Finset κ) (F : WithLp 2 (H × H)) (Ψs : (numberOpSqrt (H := H)).domain) :
    (∑ p ∈ U, ⟪F, e p⟫_ℂ • genAnnihilOp J (e p) Ψs) =
      genAnnihilOp J ((∑ p ∈ U, rankOne ℂ (e p) (e p)) F) Ψs := by
  classical
  induction U using Finset.induction with
  | empty =>
    have h0 := genAnnihilOp_smul J (0 : ℂ) F Ψs
    rw [zero_smul, map_zero, zero_smul] at h0
    rw [Finset.sum_empty, Finset.sum_empty, zero_apply, h0]
  | insert p U hp ih =>
    rw [Finset.sum_insert hp, ih, Finset.sum_insert hp, add_apply, sum_apply,
      rankOne_apply, genAnnihilOp_add, genAnnihilOp_smul, inner_conj_symm]

omit [CompleteSpace H] in
private lemma dGammaGen_basis_lin_sum_eq {κ : Type*} (J : H ≃ₗᵢ⋆[ℂ] H)
    (e : κ → WithLp 2 (H × H)) (U : Finset κ) (F : WithLp 2 (H × H))
    (Q : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hQ : Q = ∑ p ∈ U, rankOne ℂ (e p) (e p)) (Ψ : (numberOp (H := H)).domain) :
    (∑ p ∈ U,
        (⟪e p, F⟫_ℂ • genCreateOp J (e p) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
          ⟪F, e p⟫_ℂ • genAnnihilOp J (e p) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩)) =
      genCreateOp J (Q F) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
        genAnnihilOp J (Q F) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ := by
  let Ψs : (numberOpSqrt (H := H)).domain := ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
  change (∑ p ∈ U, (⟪e p, F⟫_ℂ • genCreateOp J (e p) Ψs +
      ⟪F, e p⟫_ℂ • genAnnihilOp J (e p) Ψs)) =
    genCreateOp J (Q F) Ψs + genAnnihilOp J (Q F) Ψs
  rw [Finset.sum_add_distrib, sum_genCreateOp_eq, sum_genAnnihilOp_eq, ← hQ]

private lemma basisProj_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type*} (b : HilbertBasis ι ℂ E) (S : Finset ι) :
    (basisProj b S)† = basisProj b S := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp only [basisProj_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hilbertSchmidtNorm_comp_comp_le_of_opNorm_le_one {E F G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {L : G →L[ℂ] K} {M : F →L[ℂ] G} {R : E →L[ℂ] F}
    (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hM : M.IsHilbertSchmidt) :
    (L ∘L M ∘L R).hilbertSchmidtNorm ≤ M.hilbertSchmidtNorm := by
  let c := (exists_hilbertBasis ℂ F).choose_spec.choose
  calc (L ∘L M ∘L R).hilbertSchmidtNorm
      ≤ ‖L‖ * M.hilbertSchmidtNorm * ‖R‖ :=
        hilbertSchmidtNorm_comp_comp_le L M R c (hM.hilbertSchmidtEnergy_ne_top c)
    _ ≤ 1 * M.hilbertSchmidtNorm * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (hilbertSchmidtNorm_nonneg M)) hR
          (norm_nonneg R) (mul_nonneg zero_le_one (hilbertSchmidtNorm_nonneg M))
    _ = M.hilbertSchmidtNorm := by ring

private lemma tendsto_hilbertSchmidtNorm_basisProj_sub_id_left {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ι ℂ F) {R : E →L[ℂ] F} (hR : R.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦
      ((basisProj b S - ContinuousLinearMap.id ℂ F) ∘L R).hilbertSchmidtNorm) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let D : Finset ι → F →L[ℂ] F := fun S ↦ basisProj b S - ContinuousLinearMap.id ℂ F
  have hD₁ : ∀ S, ‖D S‖ ≤ 2 := fun S ↦ (norm_sub_le _ _).trans
    ((add_le_add (norm_basisProj_le b S) ContinuousLinearMap.norm_id_le).trans (by norm_num))
  let ιE := (exists_hilbertBasis ℂ E).choose
  let c := (exists_hilbertBasis ℂ E).choose_spec.choose
  have hs : Summable fun i ↦ ‖R (c i)‖ ^ 2 := hR.summable_norm_sq_apply c
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hs.hasSum) (ε ^ 2 / 8) (by positivity))
  have htail : (∑' i : ↑(F₀ : Set ιE)ᶜ, ‖R (c ↑i)‖ ^ 2) < ε ^ 2 / 8 := by
    have hsp := hs.sum_add_tsum_compl (s := F₀)
    have h0 := hF₀ F₀ le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
      rw [← hsp, add_sub_cancel_left]; exact tsum_nonneg fun _ ↦ sq_nonneg _),
      ← hsp, add_sub_cancel_left] at h0
    exact h0
  have hhead_lim : Tendsto (fun S : Finset ι ↦ ∑ i ∈ F₀, ‖D S (R (c i))‖ ^ 2) atTop (𝓝 0) := by
    simpa [D] using tendsto_finset_sum' F₀ fun i _ ↦
      (tendsto_zero_iff_norm_tendsto_zero.mp
        (by simpa using (tendsto_basisProj_apply b (R (c i))).sub_const (R (c i)))).pow 2
  filter_upwards [(Metric.tendsto_nhds.mp hhead_lim) (ε ^ 2 / 2) (by positivity)] with S hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hilbertSchmidtNorm_nonneg _)]
  refine (sq_lt_sq₀ (hilbertSchmidtNorm_nonneg _) hε.le).mp ?_
  have hDR := hR.comp_left (D S)
  have hle_tail : (∑' i : ↑(F₀ : Set ιE)ᶜ, ‖(D S ∘L R) (c ↑i)‖ ^ 2) ≤
      4 * ∑' i : ↑(F₀ : Set ιE)ᶜ, ‖R (c ↑i)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun i ↦ by
      have h1 := ((D S).le_opNorm (R (c ↑i))).trans
        (mul_le_mul_of_nonneg_right (hD₁ S) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring))
      ((hDR.summable_norm_sq_apply c).subtype _) ((hs.subtype _).mul_left _)
  rw [← hDR.tsum_norm_sq_apply c, ← (hDR.summable_norm_sq_apply c).sum_add_tsum_compl (s := F₀)]
  simp only [ContinuousLinearMap.comp_apply] at hle_tail ⊢
  linarith

private lemma tendsto_hilbertSchmidtNorm_comp_basisProj_sub_id_right {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (b : HilbertBasis ι ℂ E) {R : E →L[ℂ] F} (hR : R.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦
      (R ∘L (basisProj b S - ContinuousLinearMap.id ℂ E)).hilbertSchmidtNorm) atTop (𝓝 0) := by
  have hid : ((ContinuousLinearMap.id ℂ E)† : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun _ _ ↦ rfl).symm
  have heq : (fun S : Finset ι ↦
        (R ∘L (basisProj b S - ContinuousLinearMap.id ℂ E)).hilbertSchmidtNorm) =
      fun S ↦ ((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L R†).hilbertSchmidtNorm :=
    funext fun S ↦ by
      rw [← hilbertSchmidtNorm_adjoint (R ∘L _), adjoint_comp, map_sub, basisProj_adjoint, hid]
  rw [heq]
  exact tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b hR.adjoint

private lemma tendsto_hilbertSchmidtNorm_basisProj_sub_zero {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) {R : E →L[ℂ] E} (hR : R.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦ (basisProj b S ∘L R ∘L basisProj b S - R).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  let cE := (exists_hilbertBasis ℂ E).choose_spec.choose
  have hlim : Tendsto (fun S : Finset ι ↦
      ((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L R).hilbertSchmidtNorm +
        (R ∘L (basisProj b S - ContinuousLinearMap.id ℂ E)).hilbertSchmidtNorm) atTop (𝓝 0) := by
    simpa using (tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b hR).add
      (tendsto_hilbertSchmidtNorm_comp_basisProj_sub_id_right b hR)
  refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_) hlim
  have hsplit : basisProj b S ∘L R ∘L basisProj b S - R =
      ((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L R) ∘L basisProj b S +
        R ∘L (basisProj b S - ContinuousLinearMap.id ℂ E) := by ext x; simp
  have hA : (((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L R) ∘L
      basisProj b S).IsHilbertSchmidt := (hR.comp_left _).comp_right _
  have htri : (basisProj b S ∘L R ∘L basisProj b S - R).hilbertSchmidtNorm ≤
      (((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L R) ∘L basisProj b S).hilbertSchmidtNorm +
        (R ∘L (basisProj b S - ContinuousLinearMap.id ℂ E)).hilbertSchmidtNorm := by
    rw [hsplit]
    exact hilbertSchmidtNorm_add_le _ _ cE (hA.hilbertSchmidtEnergy_ne_top cE)
  have hcomp : (((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L R) ∘L
        basisProj b S).hilbertSchmidtNorm ≤
      ((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L R).hilbertSchmidtNorm := by
    have hc := hilbertSchmidtNorm_comp_comp_le_of_opNorm_le_one
      (L := ContinuousLinearMap.id ℂ E) ContinuousLinearMap.norm_id_le
      (norm_basisProj_le b S) (hR.comp_left (basisProj b S - ContinuousLinearMap.id ℂ E))
    rwa [ContinuousLinearMap.id_comp] at hc
  linarith

private lemma tendsto_nuclearENorm_toReal_basisProj_sub_zero {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}
    (hT_tc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule) :
    Tendsto (fun S : Finset ι ↦ (basisProj b S ∘L T ∘L basisProj b S - T).nuclearENorm.toReal)
      atTop (𝓝 0) := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT_tc
  have h1 := tendsto_hilbertSchmidtNorm_basisProj_sub_id_left b hS₂.adjoint
  have h2 := tendsto_hilbertSchmidtNorm_comp_basisProj_sub_id_right b hS₁
  have hlim : Tendsto (fun S : Finset ι ↦
      ((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L (S₂†)).hilbertSchmidtNorm *
          S₁.hilbertSchmidtNorm +
        (S₂†).hilbertSchmidtNorm *
          (S₁ ∘L (basisProj b S - ContinuousLinearMap.id ℂ E)).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
    simpa using (h1.mul_const S₁.hilbertSchmidtNorm).add (h2.const_mul (S₂†).hilbertSchmidtNorm)
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_) hlim
  have hsplit : basisProj b S ∘L (S₂† ∘L S₁) ∘L basisProj b S - S₂† ∘L S₁ =
      ((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L (S₂†)) ∘L (S₁ ∘L basisProj b S) +
        S₂† ∘L (S₁ ∘L (basisProj b S - ContinuousLinearMap.id ℂ E)) := by ext x; simp
  have hS1Q : (S₁ ∘L basisProj b S).hilbertSchmidtNorm ≤ S₁.hilbertSchmidtNorm := by
    have hc := hilbertSchmidtNorm_comp_comp_le_of_opNorm_le_one
      (L := ContinuousLinearMap.id ℂ _) ContinuousLinearMap.norm_id_le (norm_basisProj_le b S) hS₁
    rwa [ContinuousLinearMap.id_comp] at hc
  have ht1_nn : 0 ≤ ((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L (S₂†)).hilbertSchmidtNorm *
      S₁.hilbertSchmidtNorm :=
    mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
  have ht2_nn : 0 ≤ (S₂†).hilbertSchmidtNorm *
      (S₁ ∘L (basisProj b S - ContinuousLinearMap.id ℂ E)).hilbertSchmidtNorm :=
    mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)
  have hne1 : (((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L (S₂†)) ∘L
        (S₁ ∘L basisProj b S)).nuclearENorm ≤
      ENNReal.ofReal (((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L (S₂†)).hilbertSchmidtNorm *
        S₁.hilbertSchmidtNorm) :=
    ((hS₂.adjoint.comp_left _).nuclearENorm_comp_le_ofReal (hS₁.comp_right _)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS1Q (hilbertSchmidtNorm_nonneg _)))
  have hne2 := hS₂.adjoint.nuclearENorm_comp_le_ofReal
    (hS₁.comp_right (basisProj b S - ContinuousLinearMap.id ℂ E))
  have hne_all : (basisProj b S ∘L (S₂† ∘L S₁) ∘L basisProj b S - S₂† ∘L S₁).nuclearENorm ≤
      ENNReal.ofReal (((basisProj b S - ContinuousLinearMap.id ℂ E) ∘L (S₂†)).hilbertSchmidtNorm *
          S₁.hilbertSchmidtNorm +
        (S₂†).hilbertSchmidtNorm *
          (S₁ ∘L (basisProj b S - ContinuousLinearMap.id ℂ E)).hilbertSchmidtNorm) := by
    rw [hsplit, ENNReal.ofReal_add ht1_nn ht2_nn]
    exact (nuclearENorm_add_le _ _).trans (add_le_add hne1 hne2)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hne_all).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg ht1_nn ht2_nn))

omit [CompleteSpace H] in
private lemma tendsto_genCreateOp_add_genAnnihilOp_qMap {α : Type*} {l : Filter α}
    {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) {G : α → WithLp 2 (H × H)} {y : H}
    (hG : Tendsto G l (𝓝 (qMap J y))) (Ψ : (numberOp (H := H)).domain) :
    Tendsto (fun a ↦
        genCreateOp J (G a) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
          genAnnihilOp J (G a) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩)
      l (𝓝 ((2 : ℂ) • fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩)) := by
  let Ψs : (numberOpSqrt (H := H)).domain := ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
  let C : ℝ := 2 * Real.sqrt 2 * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψs)‖
  have hC_lim : Tendsto (fun a ↦ C * ‖G a - qMap J y‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hG).const_mul C
  have hlim_eq : (2 : ℂ) • fieldOp y Ψs = genCreateOp J (qMap J y) Ψs +
      genAnnihilOp J (qMap J y) Ψs := by
    have h1 : genCreateOp J (qMap J y) Ψs = fieldOp y Ψs := by
      rw [genCreateOp_apply, fieldOp_apply, qMap_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        hJ.apply_apply]
    have h2 : genAnnihilOp J (qMap J y) Ψs = fieldOp y Ψs := by
      rw [genAnnihilOp_apply, fieldOp_apply, qMap_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        hJ.apply_apply, add_comm]
    rw [h1, h2, two_smul]
  have h_Ψs : Tendsto (fun a ↦ genCreateOp J (G a) Ψs + genAnnihilOp J (G a) Ψs)
      l (𝓝 ((2 : ℂ) • fieldOp y Ψs)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hC_lim
    have hsub : (genCreateOp J (G a) Ψs + genAnnihilOp J (G a) Ψs) - (2 : ℂ) • fieldOp y Ψs =
        genCreateOp J (G a - qMap J y) Ψs + genAnnihilOp J (G a - qMap J y) Ψs := by
      rw [hlim_eq]
      have hc := genCreateOp_add J (G a - qMap J y) (qMap J y) Ψs
      have ha := genAnnihilOp_add J (G a - qMap J y) (qMap J y) Ψs
      rw [sub_add_cancel] at hc ha
      rw [hc, ha]; abel
    rw [hsub]
    calc ‖genCreateOp J (G a - qMap J y) Ψs + genAnnihilOp J (G a - qMap J y) Ψs‖
        ≤ ‖genCreateOp J (G a - qMap J y) Ψs‖ + ‖genAnnihilOp J (G a - qMap J y) Ψs‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt 2 * ‖G a - qMap J y‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψs)‖ +
          Real.sqrt 2 * ‖G a - qMap J y‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψs)‖ :=
          add_le_add (norm_genCreateOp_le J _ Ψs) (norm_genAnnihilOp_le J _ Ψs)
      _ = C * ‖G a - qMap J y‖ := by dsimp [C]; ring
  exact h_Ψs.congr' (Eventually.of_forall fun _ ↦ rfl)

omit [CompleteSpace H] in
private lemma splitProj_eq_blockOp {ι : Type*} (b : HilbertBasis ι ℂ H) (S : Finset ι) :
    (∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S,
        rankOne ℂ (splitBasisVec b p) (splitBasisVec b p)) =
      blockOp (basisProj b S) 0 0 (basisProj b S) := by
  ext x
  rw [sum_apply, Finset.sum_product, Fintype.sum_bool]
  simp only [rankOne_apply, splitBasisVec_false, splitBasisVec_true, blockOp_apply, zero_apply,
    add_zero, zero_add]
  have h1 : (∑ i ∈ S, ⟪WithLp.toLp 2 (b i, (0 : H)), x⟫_ℂ • WithLp.toLp 2 (b i, (0 : H))) =
      WithLp.toLp 2 (basisProj b S x.fst, (0 : H)) :=
    WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [Prod.fst_sum, basisProj_apply, WithLp.prod_inner_apply])
      (by simp [Prod.snd_sum])
  have h2 : (∑ i ∈ S, ⟪WithLp.toLp 2 ((0 : H), b i), x⟫_ℂ • WithLp.toLp 2 ((0 : H), b i)) =
      WithLp.toLp 2 ((0 : H), basisProj b S x.snd) :=
    WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [Prod.fst_sum])
      (by simp [Prod.snd_sum, basisProj_apply, WithLp.prod_inner_apply])
  rw [h2, h1]
  exact WithLp.ofLp_injective 2 <| Prod.ext (zero_add _) (add_zero _)

private lemma norm_pairCreateOp_sub_le (J : H ≃ₗᵢ⋆[ℂ] H) {K₁ K₂ : H →L[ℂ] H}
    (h₁ : K₁.IsHilbertSchmidt) (h₂ : K₂.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    ‖pairCreateOp J K₁ h₁ Ψ - pairCreateOp J K₂ h₂ Ψ‖ ≤
      3 * (K₁ - K₂).hilbertSchmidtNorm * (‖numberOp Ψ‖ + ‖(Ψ : SymFock H)‖) := by
  have heq : pairCreateOp J K₁ h₁ Ψ - pairCreateOp J K₂ h₂ Ψ =
      pairCreateOp J (K₁ - K₂) (h₁.sub h₂) Ψ := by
    have hadd := pairCreateOp_add J (h₁.sub h₂) h₂ Ψ
    rw [pairCreateOp_congr_op ((h₁.sub h₂).add h₂) h₁ (sub_add_cancel K₁ K₂) Ψ] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [heq]
  exact norm_pairCreateOp_le J (K₁ - K₂) (h₁.sub h₂) Ψ

private lemma norm_pairAnnihilOp_sub_le (J : H ≃ₗᵢ⋆[ℂ] H) {K₁ K₂ : H →L[ℂ] H}
    (h₁ : K₁.IsHilbertSchmidt) (h₂ : K₂.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    ‖pairAnnihilOp J K₁ h₁ Ψ - pairAnnihilOp J K₂ h₂ Ψ‖ ≤
      (K₁ - K₂).hilbertSchmidtNorm * ‖numberOp Ψ‖ := by
  have heq : pairAnnihilOp J K₁ h₁ Ψ - pairAnnihilOp J K₂ h₂ Ψ =
      pairAnnihilOp J (K₁ - K₂) (h₁.sub h₂) Ψ := by
    have hadd := pairAnnihilOp_add J (h₁.sub h₂) h₂ Ψ
    rw [pairAnnihilOp_congr_op ((h₁.sub h₂).add h₂) h₁ (sub_add_cancel K₁ K₂) Ψ] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [heq]
  exact norm_pairAnnihilOp_le J (K₁ - K₂) (h₁.sub h₂) Ψ

private lemma tendsto_dGammaGen_approx {α : Type*} {l : Filter α} {J : H ≃ₗᵢ⋆[ℂ] H}
    (hJ : IsConjugation J) {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hT : IsGenSecondQuantAdmissible T) (y : H) (Ψ : (numberOp (H := H)).domain)
    {A : α → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hA_adm : ∀ a, IsGenSecondQuantAdmissible (A a)) {G : α → WithLp 2 (H × H)}
    {C₁ C₂ : ℝ} (h11_norm : ∀ a, ‖(A a).blockEntry11‖ ≤ C₁)
    (h11_lim : ∀ x : H, Tendsto (fun a ↦ (A a).blockEntry11 x) l (𝓝 (T.blockEntry11 x)))
    (h12_hs : Tendsto (fun a ↦ ((A a).blockEntry12 - T.blockEntry12).hilbertSchmidtNorm) l (𝓝 0))
    (h21_hs : Tendsto (fun a ↦ ((A a).blockEntry21 - T.blockEntry21).hilbertSchmidtNorm) l (𝓝 0))
    (h22_norm : ∀ a, ‖(A a).blockEntry22‖ ≤ C₂)
    (h22_nuc : Tendsto (fun a ↦ ((A a).blockEntry22 - T.blockEntry22).nuclearENorm.toReal)
      l (𝓝 0))
    (hG : Tendsto G l (𝓝 (qMap J y))) :
    Tendsto (fun a ↦ dGammaGen J (A a) (hA_adm a) 0 Ψ +
        (genCreateOp J (G a) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
          genAnnihilOp J (G a) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩))
      l (𝓝 (dGammaGen J T hT y Ψ)) := by
  have hterm1 := tendsto_dGammaBounded_of_tendsto_sot h11_norm h11_lim Ψ
  have hterm2 : Tendsto (fun a ↦ pairCreateOp J (A a).blockEntry12
      (hA_adm a).isHilbertSchmidt_blockEntry12 Ψ) l
      (𝓝 (pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ norm_pairCreateOp_sub_le J _ hT.isHilbertSchmidt_blockEntry12 Ψ)
      (by simpa using (h12_hs.const_mul 3).mul_const (‖numberOp Ψ‖ + ‖(Ψ : SymFock H)‖))
  have hterm3 : Tendsto (fun a ↦ pairAnnihilOp J (A a).blockEntry21
      (hA_adm a).isHilbertSchmidt_blockEntry21 Ψ) l
      (𝓝 (pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ norm_pairAnnihilOp_sub_le J _ hT.isHilbertSchmidt_blockEntry21 Ψ)
      (by simpa using h21_hs.mul_const ‖numberOp Ψ‖)
  have h22_op : ∀ x : H, Tendsto (fun a ↦ antiConjOp J (((A a).blockEntry22)†) x)
      l (𝓝 (antiConjOp J (T.blockEntry22†) x)) := fun x ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
      (by simpa using h22_nuc.mul_const ‖x‖)
    rw [show antiConjOp J (((A a).blockEntry22)†) x - antiConjOp J (T.blockEntry22†) x =
      antiConjOp J (((A a).blockEntry22 - T.blockEntry22)†) x by
      rw [← sub_apply, ← antiConjOp_sub, ← map_sub]]
    refine ((antiConjOp J _).le_opNorm x).trans ?_
    rw [norm_antiConjOp, ContinuousLinearMap.adjoint.norm_map]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
    have hn : ((A a).blockEntry22 - T.blockEntry22).nuclearENorm ≠ ∞ := by
      have hsub := ((hA_adm a).sub hT).mem_traceClass_blockEntry22
      rw [show (A a - T).blockEntry22 = (A a).blockEntry22 - T.blockEntry22 from by ext z; simp]
        at hsub
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hsub
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp <| by
      simpa [ofReal_norm, ENNReal.ofReal_toReal hn] using
        enorm_le_nuclearENorm ((A a).blockEntry22 - T.blockEntry22)
  have hterm4 := tendsto_dGammaBounded_of_tendsto_sot
    (F := fun a ↦ antiConjOp J (((A a).blockEntry22)†))
    (B := antiConjOp J (T.blockEntry22†)) (C := C₂)
    (fun a ↦ by rw [norm_antiConjOp, ContinuousLinearMap.adjoint.norm_map]; exact h22_norm a)
    h22_op Ψ
  have htr_lim : Tendsto (fun a ↦ (A a).blockEntry22.operatorTrace)
      l (𝓝 T.blockEntry22.operatorTrace) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) h22_nuc
    have hsub := ((hA_adm a).sub hT).mem_traceClass_blockEntry22
    rw [show (A a - T).blockEntry22 = (A a).blockEntry22 - T.blockEntry22 from by ext z; simp]
      at hsub
    have hadd := operatorTrace_add_of_mem_traceClass hsub hT.mem_traceClass_blockEntry22
    rw [sub_add_cancel] at hadd
    rw [← eq_sub_of_add_eq hadd.symm]
    exact norm_operatorTrace_le_nuclearENorm hsub
  have hsum := (((hterm1.add hterm2).add hterm3).add hterm4).add
    (htr_lim.smul_const (Ψ : SymFock H)) |>.add (tendsto_genCreateOp_add_genAnnihilOp_qMap hJ hG Ψ)
  rw [← dGammaGen_apply J T hT y Ψ] at hsum
  refine hsum.congr' (Eventually.of_forall fun a ↦ ?_)
  dsimp only
  have hdg := dGammaGen_apply J (A a) (hA_adm a) 0 Ψ
  have hf0 : fieldOp (0 : H) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ = 0 :=
    norm_le_zero_iff.mp (by
      simpa only [norm_zero, mul_zero, zero_mul] using norm_fieldOp_le (0 : H) _)
  rw [hf0, smul_zero, add_zero] at hdg
  rw [hdg]

/-- **Split Hilbert-basis expansion for `dGammaGen`**: for any admissible operator `T`,
displacement `y`, and orthonormal Hilbert basis `b` of `H`, the finite-cutoff quadratic and linear
sums over `splitBasisVec b` converge strongly to `dGammaGen J T hT y Ψ` on `(numberOp).domain`. -/
theorem tendsto_dGammaGen_splitHilbertBasis {ι : Type*} (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : IsConjugation J) (b : HilbertBasis ι ℂ H)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T)
    (y : H) (Ψ : (numberOp (H := H)).domain) :
    Tendsto (fun S : Finset ι ↦
        (∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S,
          ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ S,
            ⟪splitBasisVec b p, T (splitBasisVec b q)⟫_ℂ •
              genCreateOp J (splitBasisVec b p)
                ⟨genAnnihilOp J (splitBasisVec b q)
                    ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
                  genAnnihilOp_mem_numberOpSqrt_domain J (splitBasisVec b q) Ψ.2⟩) +
          ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ S,
            (⟪splitBasisVec b p, qMap J y⟫_ℂ •
              genCreateOp J (splitBasisVec b p)
                ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
            ⟪qMap J y, splitBasisVec b p⟫_ℂ •
              genAnnihilOp J (splitBasisVec b p)
                ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩))
      atTop (𝓝 (dGammaGen J T hT y Ψ)) := by
  let Q : Finset ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    fun S ↦ blockOp (basisProj b S) 0 0 (basisProj b S)
  have hcomp : ∀ S : Finset ι, Q S ∘L T ∘L Q S =
      blockOp (basisProj b S ∘L T.blockEntry11 ∘L basisProj b S)
        (basisProj b S ∘L T.blockEntry12 ∘L basisProj b S)
        (basisProj b S ∘L T.blockEntry21 ∘L basisProj b S)
        (basisProj b S ∘L T.blockEntry22 ∘L basisProj b S) := fun S ↦ by
    conv_lhs => rw [← blockOp_blockEntries T, blockOp_comp_blockOp, blockOp_comp_blockOp]
    simp
  have hQ_adm : ∀ S : Finset ι, IsGenSecondQuantAdmissible (Q S ∘L T ∘L Q S) := fun S ↦ by
    rw [hcomp S, isGenSecondQuantAdmissible_blockOp_iff]
    refine ⟨(hT.isHilbertSchmidt_blockEntry12.comp_left _).comp_right _,
      (hT.isHilbertSchmidt_blockEntry21.comp_left _).comp_right _, ?_⟩
    obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
      exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT.mem_traceClass_blockEntry22
    rw [hfac, show basisProj b S ∘L (S₂† ∘L S₁) ∘L basisProj b S =
      (basisProj b S ∘L S₂†) ∘L (S₁ ∘L basisProj b S) by ext x; simp]
    exact (hS₂.adjoint.comp_left _).comp_mem_traceClass (hS₁.comp_right _)
  have hQ_y : Tendsto (fun S : Finset ι ↦ Q S (qMap J y)) atTop (𝓝 (qMap J y)) := by
    rw [qMap_apply]
    exact ((WithLp.prod_continuous_toLp 2 H H).continuousAt.tendsto.comp
      ((tendsto_basisProj_apply b y).prodMk_nhds (tendsto_basisProj_apply b (J y)))).congr'
      (Eventually.of_forall fun S ↦ by simp [Q])
  have h_all := tendsto_dGammaGen_approx hJ hT y Ψ hQ_adm
    (C₁ := ‖T.blockEntry11‖) (C₂ := ‖T.blockEntry22‖)
    (fun S ↦ by rw [hcomp S, blockEntry11_blockOp]; exact opNorm_basisProj_comp_le b _ S)
    (fun x ↦ (tendsto_comp_basisProj_comp b T.blockEntry11 x).congr fun S ↦ by
      rw [hcomp S, blockEntry11_blockOp])
    ((tendsto_hilbertSchmidtNorm_basisProj_sub_zero b hT.isHilbertSchmidt_blockEntry12).congr
      fun S ↦ by rw [hcomp S, blockEntry12_blockOp])
    ((tendsto_hilbertSchmidtNorm_basisProj_sub_zero b hT.isHilbertSchmidt_blockEntry21).congr
      fun S ↦ by rw [hcomp S, blockEntry21_blockOp])
    (fun S ↦ by rw [hcomp S, blockEntry22_blockOp]; exact opNorm_basisProj_comp_le b _ S)
    ((tendsto_nuclearENorm_toReal_basisProj_sub_zero b hT.mem_traceClass_blockEntry22).congr
      fun S ↦ by rw [hcomp S, blockEntry22_blockOp])
    hQ_y
  refine h_all.congr fun S ↦ ?_
  rw [dGammaGen_basis_quad_sum_eq J (splitBasisVec b) ((Finset.univ : Finset Bool) ×ˢ S) T (Q S)
      (splitProj_eq_blockOp b S).symm (hQ_adm S) Ψ,
    dGammaGen_basis_lin_sum_eq J (splitBasisVec b) ((Finset.univ : Finset Bool) ×ˢ S) (qMap J y)
      (Q S) (splitProj_eq_blockOp b S).symm Ψ]

/-- **General Hilbert-basis expansion for `dGammaGen`**: for any trace-class operator `T` on
`WithLp 2 (H × H)`, displacement `y`, and orthonormal Hilbert basis `bF` of `WithLp 2 (H × H)`,
the finite-cutoff quadratic and linear sums over `bF` converge strongly to `dGammaGen J T hT y Ψ`
on `(numberOp).domain`. -/
theorem tendsto_dGammaGen_hilbertBasis_of_mem_traceClass {κ : Type*} (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : IsConjugation J) (bF : HilbertBasis κ ℂ (WithLp 2 (H × H)))
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hT_tc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (WithLp 2 (H × H)) (WithLp 2 (H × H))).finiteSubmodule)
    (hT : IsGenSecondQuantAdmissible T) (y : H) (Ψ : (numberOp (H := H)).domain) :
    Tendsto (fun S : Finset κ ↦
        (∑ p ∈ S, ∑ q ∈ S,
          ⟪bF p, T (bF q)⟫_ℂ •
            genCreateOp J (bF p)
              ⟨genAnnihilOp J (bF q) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
                genAnnihilOp_mem_numberOpSqrt_domain J (bF q) Ψ.2⟩) +
          ∑ p ∈ S,
            (⟪bF p, qMap J y⟫_ℂ •
              genCreateOp J (bF p) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
            ⟪qMap J y, bF p⟫_ℂ •
              genAnnihilOp J (bF p) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩))
      atTop (𝓝 (dGammaGen J T hT y Ψ)) := by
  let Q : Finset κ → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := fun S ↦ basisProj bF S
  have hQ_tc : ∀ S : Finset κ, (Q S ∘L T ∘L Q S) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (WithLp 2 (H × H)) (WithLp 2 (H × H))).finiteSubmodule := fun S ↦ by
    obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
      exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT_tc
    rw [hfac, show Q S ∘L (S₂† ∘L S₁) ∘L Q S = (Q S ∘L S₂†) ∘L (S₁ ∘L Q S) by ext x; simp]
    exact (hS₂.adjoint.comp_left _).comp_mem_traceClass (hS₁.comp_right _)
  have hQ_adm : ∀ S : Finset κ, IsGenSecondQuantAdmissible (Q S ∘L T ∘L Q S) :=
    fun S ↦ isGenSecondQuantAdmissible_of_mem_traceClass (hQ_tc S)
  have hT_nuc := tendsto_nuclearENorm_toReal_basisProj_sub_zero bF hT_tc
  have hT_hs : T.IsHilbertSchmidt := by
    obtain ⟨S₁, S₂, hS₁, _, rfl, -, -, -⟩ :=
      exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT_tc
    exact hS₁.comp_left (S₂†)
  have hT_hs_lim := tendsto_hilbertSchmidtNorm_basisProj_sub_zero bF hT_hs
  have h12_hs : Tendsto (fun S : Finset κ ↦
      ((Q S ∘L T ∘L Q S).blockEntry12 - T.blockEntry12).hilbertSchmidtNorm) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_) hT_hs_lim
    rw [show (Q S ∘L T ∘L Q S).blockEntry12 - T.blockEntry12 =
      WithLp.fstL 2 ℂ H H ∘L (Q S ∘L T ∘L Q S - T) ∘L WithLp.inrL 2 ℂ H H by ext x; simp]
    exact hilbertSchmidtNorm_comp_comp_le_of_opNorm_le_one norm_fstL_le_one norm_inrL_le_one
      (((hT_hs.comp_left _).comp_right _).sub hT_hs)
  have h21_hs : Tendsto (fun S : Finset κ ↦
      ((Q S ∘L T ∘L Q S).blockEntry21 - T.blockEntry21).hilbertSchmidtNorm) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_) hT_hs_lim
    rw [show (Q S ∘L T ∘L Q S).blockEntry21 - T.blockEntry21 =
      WithLp.sndL 2 ℂ H H ∘L (Q S ∘L T ∘L Q S - T) ∘L WithLp.inlL 2 ℂ H H by ext x; simp]
    exact hilbertSchmidtNorm_comp_comp_le_of_opNorm_le_one norm_sndL_le_one norm_inlL_le_one
      (((hT_hs.comp_left _).comp_right _).sub hT_hs)
  have h22_nuc : Tendsto (fun S : Finset κ ↦
      ((Q S ∘L T ∘L Q S).blockEntry22 - T.blockEntry22).nuclearENorm.toReal) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_) hT_nuc
    rw [show (Q S ∘L T ∘L Q S).blockEntry22 - T.blockEntry22 =
      WithLp.sndL 2 ℂ H H ∘L (Q S ∘L T ∘L Q S - T) ∘L WithLp.inrL 2 ℂ H H by ext x; simp]
    have hne : (WithLp.sndL 2 ℂ H H ∘L (Q S ∘L T ∘L Q S - T) ∘L WithLp.inrL 2 ℂ H H).nuclearENorm ≤
        (Q S ∘L T ∘L Q S - T).nuclearENorm := by
      refine (nuclearENorm_comp_comp_le _ _ _).trans ?_
      have h1 : ‖WithLp.sndL 2 ℂ H H‖ₑ ≤ 1 := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr norm_sndL_le_one
      have h2 : ‖WithLp.inrL 2 ℂ H H‖ₑ ≤ 1 := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr norm_inrL_le_one
      exact (mul_le_mul' (mul_le_mul' h1 le_rfl) h2).trans_eq (by rw [one_mul, mul_one])
    have hfin : (Q S ∘L T ∘L Q S - T).nuclearENorm ≠ ∞ := by
      have hsub := Submodule.sub_mem _ (hQ_tc S) hT_tc
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hsub
    exact ENNReal.toReal_mono hfin hne
  have h_all := tendsto_dGammaGen_approx hJ hT y Ψ hQ_adm (C₁ := ‖T‖) (C₂ := ‖T‖)
    (fun S ↦ (ContinuousLinearMap.opNorm_blockEntry11_le _).trans (opNorm_basisProj_comp_le bF T S))
    (fun x ↦ ((WithLp.fstL 2 ℂ H H).continuous.tendsto _).comp
      (tendsto_comp_basisProj_comp bF T (WithLp.inlL 2 ℂ H H x)))
    h12_hs h21_hs
    (fun S ↦ (ContinuousLinearMap.opNorm_blockEntry22_le _).trans (opNorm_basisProj_comp_le bF T S))
    h22_nuc (tendsto_basisProj_apply bF (qMap J y))
  refine h_all.congr fun S ↦ ?_
  rw [dGammaGen_basis_quad_sum_eq J bF S T (Q S) rfl (hQ_adm S) Ψ,
    dGammaGen_basis_lin_sum_eq J bF S (qMap J y) (Q S) rfl Ψ]

end DGammaGenBasisComplete

/-! ### 5. Concrete Non-Vacuity Witness on `ℂ` -/

section ConcreteWitness

private lemma dGammaBounded_vacuum {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) :
    dGammaBounded A ⟨vacuum, numberOp_domain_le_dGammaBounded_domain A vacuum_mem_numberOp_domain⟩ =
      0 := by
  refine lp.ext <| funext fun n ↦ ?_
  rw [dGammaBounded_apply, lp.coeFn_zero, Pi.zero_apply]
  cases n with
  | zero => rw [dGammaSector_zero, zero_apply]
  | succ m =>
    change dGammaSector (m + 1) A ((vacuum : SymFock H) (m + 1)) = 0
    rw [vacuum_succ, map_zero]

/-- Concrete non-vacuity witness on `H = ℂ` with `J = complexConjEquiv`,
`T = ContinuousLinearMap.id ℂ (WithLp 2 (ℂ × ℂ))`, `y = 1`, `η = 1`, and `Ψ = vacuum`:
the Weyl shift produces `7 • vacuum + 4 • createOp 1 vacuum`, shifting the vacuum expectation
from `1` to `7`. -/
theorem dGammaGen_weylShift_complex_witness :
    let T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
      ContinuousLinearMap.id ℂ (WithLp 2 (ℂ × ℂ))
    let hT : IsGenSecondQuantAdmissible T := by
      have hid : T = blockOp (1 : ℂ →L[ℂ] ℂ) 0 0 1 := blockOp_one.symm
      rw [hid, isGenSecondQuantAdmissible_blockOp_iff]
      refine ⟨isHilbertSchmidt_zero, isHilbertSchmidt_zero, ?_⟩
      have h1 : (1 : ℂ →L[ℂ] ℂ) = rankOne ℂ (1 : ℂ) (1 : ℂ) := by ext; simp
      rw [h1]
      exact rankOne_mem_traceClass (1 : ℂ) (1 : ℂ)
    let Ψ₀ : (numberOp (H := ℂ)).domain := ⟨vacuum, vacuum_mem_numberOp_domain⟩
    weylShift (1 : ℂ) (dGammaGen complexConjEquiv T hT (1 : ℂ)
        ⟨(weylShift (1 : ℂ)).symm (vacuum : SymFock ℂ),
          weylShift_symm_mem_numberOp_domain (1 : ℂ) vacuum_mem_numberOp_domain⟩) =
      (7 : ℂ) • (vacuum : SymFock ℂ) +
        (4 : ℂ) • createOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ ∧
    ⟪(vacuum : SymFock ℂ),
      weylShift (1 : ℂ) (dGammaGen complexConjEquiv T hT (1 : ℂ)
        ⟨(weylShift (1 : ℂ)).symm (vacuum : SymFock ℂ),
          weylShift_symm_mem_numberOp_domain (1 : ℂ) vacuum_mem_numberOp_domain⟩)⟫_ℂ = 7 ∧
    ⟪(vacuum : SymFock ℂ), dGammaGen complexConjEquiv T hT (1 : ℂ) Ψ₀⟫_ℂ = 1 := by
  intro T hT Ψ₀
  have hT_sa : IsSelfAdjoint T := IsSelfAdjoint.one _
  have hTq : T (qMap complexConjEquiv (1 : ℂ)) = WithLp.toLp 2 ((1 : ℂ), (1 : ℂ)) := by
    simp [T, qMap_apply]
  have hqadj : qMapAdjoint complexConjEquiv (T (qMap complexConjEquiv (1 : ℂ))) = (2 : ℂ) := by
    rw [hTq, qMapAdjoint_apply]; norm_num
  have h12 : T.blockEntry12 = 0 := by ext; rfl
  have h21 : T.blockEntry21 = 0 := by ext; rfl
  have htr : T.blockEntry22.operatorTrace = 1 := by
    rw [show T.blockEntry22 = 1 by ext; rfl, operatorTrace_complex_eq_apply_one]; rfl
  have hp12 : pairCreateOp complexConjEquiv T.blockEntry12
      hT.isHilbertSchmidt_blockEntry12 Ψ₀ = 0 := by
    rw [pairCreateOp_congr_op _ isHilbertSchmidt_zero h12 Ψ₀, pairCreateOp_zero]
  have hp21 : pairAnnihilOp complexConjEquiv T.blockEntry21
      hT.isHilbertSchmidt_blockEntry21 Ψ₀ = 0 := by
    rw [pairAnnihilOp_congr_op _ isHilbertSchmidt_zero h21 Ψ₀, pairAnnihilOp_zero]
  let v₀ : (numberOpSqrt (H := ℂ)).domain := ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩
  have hcr2 : createOp (2 : ℂ) v₀ = (2 : ℂ) • createOp (1 : ℂ) v₀ := by
    refine lp.ext <| funext fun n ↦ ?_
    cases n with
    | zero => exact (smul_zero (2 : ℂ)).symm
    | succ m =>
      change createSector m (2 : ℂ) ((vacuum : SymFock ℂ) m) =
        (2 : ℂ) • createSector m (1 : ℂ) ((vacuum : SymFock ℂ) m)
      conv_lhs => rw [show (2 : ℂ) = (2 : ℂ) • (1 : ℂ) by simp, createSector_smul_vec]
      rw [smul_apply]
  have hf : ∀ w : ℂ, (2 : ℂ) • fieldOp w v₀ = (2 : ℂ) • createOp w v₀ := fun w ↦ by
    have han : annihilOp w v₀ = 0 := by simpa using annihilOp_vacuum w
    rw [fieldOp_apply, han, add_zero]
  have heval_unshifted : dGammaGen complexConjEquiv T hT (1 : ℂ) Ψ₀ =
      (1 : ℂ) • (vacuum : SymFock ℂ) + (2 : ℂ) • createOp (1 : ℂ) v₀ := by
    rw [dGammaGen_apply, dGammaBounded_vacuum, zero_add, hp12, zero_add, hp21, zero_add,
      dGammaBounded_vacuum, zero_add, htr]
    change (1 : ℂ) • (vacuum : SymFock ℂ) + (2 : ℂ) • fieldOp (1 : ℂ) v₀ = _
    rw [hf]
  have heval_shifted : weylShift (1 : ℂ) (dGammaGen complexConjEquiv T hT (1 : ℂ)
      ⟨(weylShift (1 : ℂ)).symm (vacuum : SymFock ℂ),
        weylShift_symm_mem_numberOp_domain (1 : ℂ) vacuum_mem_numberOp_domain⟩) =
      (7 : ℂ) • (vacuum : SymFock ℂ) + (4 : ℂ) • createOp (1 : ℂ) v₀ := by
    have hws := weylShift_dGammaGen_weylShift_symm isConjugation_complexConjEquiv hT hT_sa
      (1 : ℂ) (1 : ℂ) Ψ₀
    rw [hqadj, show (1 : ℂ) + (1 / 2 : ℂ) • (2 : ℂ) = (2 : ℂ) by norm_num,
      show (((⟪(1 : ℂ), (2 : ℂ)⟫_ℂ).re + 4 * (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ).re : ℝ) : ℂ) = (6 : ℂ) by
        norm_num] at hws
    have hd2 : dGammaGen complexConjEquiv T hT (2 : ℂ) Ψ₀ =
        (1 : ℂ) • (vacuum : SymFock ℂ) + (4 : ℂ) • createOp (1 : ℂ) v₀ := by
      rw [dGammaGen_apply, dGammaBounded_vacuum, zero_add, hp12, zero_add, hp21, zero_add,
        dGammaBounded_vacuum, zero_add, htr]
      change (1 : ℂ) • (vacuum : SymFock ℂ) + (2 : ℂ) • fieldOp (2 : ℂ) v₀ = _
      rw [hf, hcr2, smul_smul]; norm_num
    rw [hws, hd2]
    change (1 : ℂ) • (vacuum : SymFock ℂ) + (4 : ℂ) • createOp (1 : ℂ) v₀ +
        (6 : ℂ) • (vacuum : SymFock ℂ) = _
    rw [add_right_comm, ← add_smul]; norm_num
  have hinner_cr : ⟪(vacuum : SymFock ℂ), createOp (1 : ℂ) v₀⟫_ℂ = 0 := by
    have han : annihilOp (1 : ℂ) v₀ = 0 := by simpa using annihilOp_vacuum (1 : ℂ)
    have h := (inner_annihilOp_eq_inner_createOp (1 : ℂ) v₀ v₀).symm
    rwa [han, inner_zero_left] at h
  refine ⟨heval_shifted, ?_, ?_⟩
  · rw [heval_shifted, inner_add_right, inner_smul_right, inner_smul_right, inner_vacuum_self,
      hinner_cr]; norm_num
  · rw [heval_unshifted, inner_add_right, inner_smul_right, inner_smul_right, inner_vacuum_self,
      hinner_cr]; norm_num

end ConcreteWitness

end SymmetricFock

end
