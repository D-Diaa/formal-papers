/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.PairOperators

/-!
# Generalized Second Quantization on Bosonic Symmetric Fock Space

Basis-independent generalized second quantization $\mathrm{d}\Gamma_J[T, y]$ on
`SymmetricFock.SymFock H` over a complex Hilbert space `H` with antiunitary
`J : H ≃ₗᵢ⋆[ℂ] H`:

1. **Definition and domain properties (`dGammaGen`, `dGammaGenLinear`)**: operator on
   $\mathcal{D}(\mathcal{N})$, linearity in $(T, y)$, higher domain stability
   $\mathcal{D}(\mathcal{N}^{(k+2)/2}) \to \mathcal{D}(\mathcal{N}^{k/2})$, formal adjointness,
   and coherent-vector matrix elements (`inner_expVec_dGammaGen_expVec`).
2. **Identifications**: equality with `dGammaBounded` on upper-left blocks
   (`dGammaGen_block11_zero`), rank-one products $A_J^\star(F) A_J(G)$
   (`dGammaGen_rankOne_zero_pair`, `dGammaGen_rankOne_zero`), and squared field operators
   $\Phi_S(g)^2$ (`dGammaGen_rankOne_qMap_zero`).

Weyl-shift laws and Hilbert-basis expansions live in
`PaperLib.Analysis.SymmetricFock.GeneralizedSecondQuantWeyl`.

## Main declarations

* `SymmetricFock.dGammaGenLinear`, `SymmetricFock.dGammaGen`, `SymmetricFock.dGammaGen_domain`,
  `SymmetricFock.dGammaGen_apply`, `SymmetricFock.dGammaGen_apply_of_isConjugation`
* `SymmetricFock.dGammaGen_zero`, `SymmetricFock.dGammaGen_add`,
  `SymmetricFock.dGammaGen_smul_zero`, `SymmetricFock.dGammaGen_mem_numberOpPowDomain`,
  `SymmetricFock.inner_dGammaGen_eq_inner_dGammaGen_adjoint`,
  `SymmetricFock.dGammaGen_isFormalAdjoint`, `SymmetricFock.inner_expVec_dGammaGen_expVec`,
  `SymmetricFock.inner_expVec_dGammaGen_expVec_of_isConjugation`
* `SymmetricFock.dGammaGen_block11_zero`, `SymmetricFock.dGammaGen_rankOne_zero_pair`,
  `SymmetricFock.dGammaGen_rankOne_zero`, `SymmetricFock.dGammaGen_rankOne_qMap_zero`
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Set Submodule Topology
open PaperLib.InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace lp TensorProduct Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

private lemma blockEntry11_add {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry11 = S.blockEntry11 + T.blockEntry11 := by ext x; simp

private lemma blockEntry12_add {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry12 = S.blockEntry12 + T.blockEntry12 := by ext x; simp

private lemma blockEntry21_add {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry21 = S.blockEntry21 + T.blockEntry21 := by ext x; simp

private lemma blockEntry22_add {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry22 = S.blockEntry22 + T.blockEntry22 := by ext x; simp

private lemma blockEntry11_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry11 = c • T.blockEntry11 := by ext x; simp

private lemma blockEntry12_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry12 = c • T.blockEntry12 := by ext x; simp

private lemma blockEntry21_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry21 = c • T.blockEntry21 := by ext x; simp

private lemma blockEntry22_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry22 = c • T.blockEntry22 := by ext x; simp

private lemma blockEntry11_adjoint {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry11 = T.blockEntry11† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp, blockEntry11_blockOp]

private lemma blockEntry12_adjoint {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry12 = T.blockEntry21† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp, blockEntry12_blockOp]

private lemma blockEntry21_adjoint {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry21 = T.blockEntry12† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp, blockEntry21_blockOp]

private lemma blockEntry22_adjoint {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry22 = T.blockEntry22† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp, blockEntry22_blockOp]

private lemma blockEntry22_rankOne {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F G : WithLp 2 (H × H)) :
    (rankOne ℂ F G).blockEntry22 = rankOne ℂ F.snd G.snd := by
  ext x; simp [rankOne_apply, WithLp.prod_inner_apply]

private lemma pairAnnihilOp_congr_op {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : H ≃ₗᵢ⋆[ℂ] H} {A B : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    (hB : B.IsHilbertSchmidt) (h : A = B) (Ψ : (numberOp (H := H)).domain) :
    pairAnnihilOp J A hA Ψ = pairAnnihilOp J B hB Ψ := by subst h; rfl

private lemma pairCreateOp_congr_op {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : H ≃ₗᵢ⋆[ℂ] H} {A B : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    (hB : B.IsHilbertSchmidt) (h : A = B) (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J A hA Ψ = pairCreateOp J B hB Ψ := by subst h; rfl

private lemma dGammaBounded_congr_op {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} (h : A = B) (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded A ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain A Ψ.2⟩ =
      dGammaBounded B ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain B Ψ.2⟩ := by subst h; rfl

/-! ### 3. Generalized Second Quantization `dGammaGen`, Identifications, and Formal Adjoint -/

section DGammaGen
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Linear map on `(numberOp (H := H)).domain` underlying `dGammaGen`. -/
def dGammaGenLinear (J : H ≃ₗᵢ⋆[ℂ] H) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hT : IsGenSecondQuantAdmissible T) (y : H) : (numberOp (H := H)).domain →ₗ[ℂ] SymFock H where
  toFun Ψ :=
    dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
      pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ +
      pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ +
      dGammaBounded (antiConjOp J (T.blockEntry22†))
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
      T.blockEntry22.operatorTrace • Ψ.1 +
      (2 : ℂ) • fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
  map_add' Ψ Φ := by
    have h1 : dGammaBounded T.blockEntry11
        ⟨(Ψ + Φ).1, numberOp_domain_le_dGammaBounded_domain _ (Ψ + Φ).2⟩ =
        dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
        dGammaBounded T.blockEntry11 ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain _ Φ.2⟩ :=
      (dGammaBounded T.blockEntry11).map_add
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩
        ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain _ Φ.2⟩
    have h4 : dGammaBounded (antiConjOp J (T.blockEntry22†))
        ⟨(Ψ + Φ).1, numberOp_domain_le_dGammaBounded_domain _ (Ψ + Φ).2⟩ =
        dGammaBounded (antiConjOp J (T.blockEntry22†))
          ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
        dGammaBounded (antiConjOp J (T.blockEntry22†))
          ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain _ Φ.2⟩ :=
      (dGammaBounded (antiConjOp J (T.blockEntry22†))).map_add
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩
        ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain _ Φ.2⟩
    have h6 : fieldOp y ⟨(Ψ + Φ).1, numberOp_domain_le_numberOpSqrt_domain (Ψ + Φ).2⟩ =
        fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
        fieldOp y ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩ :=
      (fieldOp y).map_add
        ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
        ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩
    have h2 : pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 (Ψ + Φ) =
        pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ +
          pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Φ :=
      (pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12).map_add Ψ Φ
    have h3 : pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 (Ψ + Φ) =
        pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ +
          pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Φ :=
      (pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21).map_add Ψ Φ
    calc dGammaBounded T.blockEntry11
          ⟨(Ψ + Φ).1, numberOp_domain_le_dGammaBounded_domain _ (Ψ + Φ).2⟩ +
          pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 (Ψ + Φ) +
          pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 (Ψ + Φ) +
          dGammaBounded (antiConjOp J (T.blockEntry22†))
            ⟨(Ψ + Φ).1, numberOp_domain_le_dGammaBounded_domain _ (Ψ + Φ).2⟩ +
          T.blockEntry22.operatorTrace • (Ψ + Φ).1 +
          (2 : ℂ) • fieldOp y ⟨(Ψ + Φ).1, numberOp_domain_le_numberOpSqrt_domain (Ψ + Φ).2⟩
        = (dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
            dGammaBounded T.blockEntry11 ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain _ Φ.2⟩) +
          (pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ +
            pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Φ) +
          (pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ +
            pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Φ) +
          (dGammaBounded (antiConjOp J (T.blockEntry22†))
              ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
            dGammaBounded (antiConjOp J (T.blockEntry22†))
              ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain _ Φ.2⟩) +
          (T.blockEntry22.operatorTrace • Ψ.1 + T.blockEntry22.operatorTrace • Φ.1) +
          ((2 : ℂ) • fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
            (2 : ℂ) • fieldOp y ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩) := by
          rw [h1, h2, h3, h4, h6, Submodule.coe_add, smul_add, smul_add]
      _ = _ := by abel
  map_smul' c Ψ := by
    have h1 : dGammaBounded T.blockEntry11
        ⟨(c • Ψ).1, numberOp_domain_le_dGammaBounded_domain _ (c • Ψ).2⟩ =
        c • dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ :=
      (dGammaBounded T.blockEntry11).map_smul c
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩
    have h4 : dGammaBounded (antiConjOp J (T.blockEntry22†))
        ⟨(c • Ψ).1, numberOp_domain_le_dGammaBounded_domain _ (c • Ψ).2⟩ =
        c • dGammaBounded (antiConjOp J (T.blockEntry22†))
          ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ :=
      (dGammaBounded (antiConjOp J (T.blockEntry22†))).map_smul c
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩
    have h6 : fieldOp y ⟨(c • Ψ).1, numberOp_domain_le_numberOpSqrt_domain (c • Ψ).2⟩ =
        c • fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ :=
      (fieldOp y).map_smul c ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩
    have h2 : pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 (c • Ψ) =
        c • pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ :=
      (pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12).map_smul c Ψ
    have h3 : pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 (c • Ψ) =
        c • pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ :=
      (pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21).map_smul c Ψ
    calc dGammaBounded T.blockEntry11
          ⟨(c • Ψ).1, numberOp_domain_le_dGammaBounded_domain _ (c • Ψ).2⟩ +
          pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 (c • Ψ) +
          pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 (c • Ψ) +
          dGammaBounded (antiConjOp J (T.blockEntry22†))
            ⟨(c • Ψ).1, numberOp_domain_le_dGammaBounded_domain _ (c • Ψ).2⟩ +
          T.blockEntry22.operatorTrace • (c • Ψ).1 +
          (2 : ℂ) • fieldOp y ⟨(c • Ψ).1, numberOp_domain_le_numberOpSqrt_domain (c • Ψ).2⟩
        = c • dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
          c • pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ +
          c • pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ +
          c • dGammaBounded (antiConjOp J (T.blockEntry22†))
            ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
          c • (T.blockEntry22.operatorTrace • Ψ.1) +
          c • ((2 : ℂ) • fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩) := by
          rw [h1, h2, h3, h4, h6, Submodule.coe_smul, smul_comm c _ Ψ.1, smul_comm c (2 : ℂ)]
      _ = _ := by
          simp only [RingHom.id_apply, smul_add]

/-- Generalized second quantization $\mathrm{d}\Gamma_J[T, y]$ on $\mathcal{D}(\mathcal{N})$ for an
admissible doubled-space operator `T` and displacement `y : H`. -/
@[expose] def dGammaGen (J : H ≃ₗᵢ⋆[ℂ] H) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hT : IsGenSecondQuantAdmissible T) (y : H) : SymFock H →ₗ.[ℂ] SymFock H :=
  ⟨(numberOp (H := H)).domain, dGammaGenLinear J T hT y⟩

@[simp, grind =] theorem dGammaGen_domain (J : H ≃ₗᵢ⋆[ℂ] H)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T) (y : H) :
    (dGammaGen J T hT y).domain = (numberOp (H := H)).domain := by rfl

theorem dGammaGen_apply (J : H ≃ₗᵢ⋆[ℂ] H) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hT : IsGenSecondQuantAdmissible T) (y : H) (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J T hT y Ψ =
      dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
      pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ +
      pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ +
      dGammaBounded (antiConjOp J (T.blockEntry22†))
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
      T.blockEntry22.operatorTrace • Ψ.1 +
      (2 : ℂ) • fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ := by rfl

theorem dGammaGen_apply_of_isConjugation {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T) (y : H)
    (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J T hT y Ψ =
      dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
      pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ +
      pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ +
      dGammaBounded (conjOp J (T.blockEntry22†))
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
      T.blockEntry22.operatorTrace • Ψ.1 +
      (2 : ℂ) • fieldOp y ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ := by
  rw [dGammaGen_apply, antiConjOp_eq_conjOp hJ]

omit [CompleteSpace H] in
private lemma dGammaBounded_zero_op (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded (0 : H →L[ℂ] H) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ = 0 :=
  lp.ext <| funext fun n ↦ by
    rw [dGammaBounded_apply, lp.coeFn_zero, Pi.zero_apply]
    have h0 : dGammaSector n (0 : H →L[ℂ] H) = 0 := by
      cases n with
      | zero => exact dGammaSector_zero (0 : H →L[ℂ] H)
      | succ m =>
        refine ext_symSector_clm fun g ↦ ?_
        have hne : (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
        have hcr : createSector m ((0 : H →L[ℂ] H) g) (symPow m g) = 0 := by
          rw [zero_apply, createSector_zero_vec, zero_apply]
        rw [dGammaSector_symPow, zero_apply, zero_apply]
        have heq := createSector_symPow m ((0 : H →L[ℂ] H) g) g
        rw [hcr, eq_comm, smul_eq_zero] at heq
        exact heq.resolve_left hne
    rw [h0, zero_apply]

omit [CompleteSpace H] in
private lemma dGammaBounded_add_op (A B : H →L[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded (A + B) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      dGammaBounded A ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
        dGammaBounded B ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ :=
  lp.ext <| funext fun n ↦ by
    rw [dGammaBounded_apply, lp.coeFn_add, Pi.add_apply, dGammaBounded_apply, dGammaBounded_apply,
      dGammaSector_add, add_apply]

omit [CompleteSpace H] in
private lemma dGammaBounded_smul_op (c : ℂ) (A : H →L[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    dGammaBounded (c • A) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      c • dGammaBounded A ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ := by
  have hsec : ∀ n : ℕ, dGammaSector n (c • A) = c • dGammaSector n A := fun n ↦ by
    cases n with
    | zero => rw [dGammaSector_zero, dGammaSector_zero, smul_zero]
    | succ m =>
      refine ext_symSector_clm fun g ↦ ?_
      rw [dGammaSector_symPow, smul_apply, smul_apply, dGammaSector_symPow]
      have hne : (((Real.sqrt (m + 1 : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      have hcr : createSector m (c • A g) (symPow m g) = c • createSector m (A g) (symPow m g) := by
        rw [createSector_smul_vec, smul_apply]
      rw [createSector_symPow, createSector_symPow, smul_comm c] at hcr
      exact (smul_right_inj hne).mp hcr
  exact lp.ext <| funext fun n ↦ by
    rw [dGammaBounded_apply, lp.coeFn_smul, Pi.smul_apply, dGammaBounded_apply, hsec n, smul_apply]

omit [CompleteSpace H] in
private lemma fieldOp_zero_vec (Ψ : (numberOpSqrt (H := H)).domain) : fieldOp (0 : H) Ψ = 0 :=
  lp.ext <| funext fun n ↦ by
    change (createOp (0 : H) Ψ + annihilOp (0 : H) Ψ) n = 0
    rw [lp.coeFn_add, Pi.add_apply]
    match n with
    | 0 => change (0 : SymSector H 0) + annihilSector 0 (0 : H) _ = 0; simp [annihilSector_zero_vec]
    | m + 1 =>
      change createSector m (0 : H) _ + annihilSector (m + 1) (0 : H) _ = 0
      simp [createSector_zero_vec, annihilSector_zero_vec]

omit [CompleteSpace H] in
private lemma fieldOp_add_vec (y₁ y₂ : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    fieldOp (y₁ + y₂) Ψ = fieldOp y₁ Ψ + fieldOp y₂ Ψ :=
  lp.ext <| funext fun n ↦ by
    change (createOp (y₁ + y₂) Ψ + annihilOp (y₁ + y₂) Ψ) n =
      (createOp y₁ Ψ + annihilOp y₁ Ψ + (createOp y₂ Ψ + annihilOp y₂ Ψ)) n
    simp only [lp.coeFn_add, Pi.add_apply]
    match n with
    | 0 =>
      change 0 + annihilSector 0 (y₁ + y₂) _ = 0 + annihilSector 0 y₁ _ + (0 + annihilSector 0 y₂ _)
      rw [annihilSector_add_vec, add_apply]; abel
    | m + 1 =>
      change createSector m (y₁ + y₂) _ + annihilSector (m + 1) (y₁ + y₂) _ =
        createSector m y₁ _ + annihilSector (m + 1) y₁ _ +
          (createSector m y₂ _ + annihilSector (m + 1) y₂ _)
      rw [createSector_add_vec, annihilSector_add_vec, add_apply, add_apply]; abel

@[simp] theorem dGammaGen_zero (J : H ≃ₗᵢ⋆[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J 0 isGenSecondQuantAdmissible_zero 0 Ψ = 0 := by
  have h01 : (0 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 = 0 := by ext x; simp
  have h02 : (0 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 = 0 := by ext x; simp
  have h03 : (0 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21 = 0 := by ext x; simp
  have h04 : (0 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 = 0 := by ext x; simp
  have hf0 : fieldOp (0 : H) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ = 0 :=
    fieldOp_zero_vec _
  have h22 : antiConjOp J ((0 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22†) = 0 := by
    rw [h04, map_zero, antiConjOp_zero]
  rw [dGammaGen_apply, dGammaBounded_congr_op h01 Ψ, dGammaBounded_zero_op Ψ,
    pairCreateOp_congr_op _ isHilbertSchmidt_zero h02 Ψ, pairCreateOp_zero,
    pairAnnihilOp_congr_op _ isHilbertSchmidt_zero h03 Ψ, pairAnnihilOp_zero,
    dGammaBounded_congr_op h22 Ψ, dGammaBounded_zero_op Ψ, h04, operatorTrace_zero, zero_smul,
    hf0, smul_zero]; simp

theorem dGammaGen_add (J : H ≃ₗᵢ⋆[ℂ] H) {S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hS : IsGenSecondQuantAdmissible S) (hT : IsGenSecondQuantAdmissible T) (y₁ y₂ : H)
    (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J (S + T) (hS.add hT) (y₁ + y₂) Ψ =
      dGammaGen J S hS y₁ Ψ + dGammaGen J T hT y₂ Ψ := by
  have hd11 : dGammaBounded (S + T).blockEntry11
      ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      dGammaBounded S.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
      dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ := by
    rw [dGammaBounded_congr_op (blockEntry11_add S T) Ψ]
    exact dGammaBounded_add_op S.blockEntry11 T.blockEntry11 Ψ
  have hp12 : pairCreateOp J (S + T).blockEntry12 (hS.add hT).isHilbertSchmidt_blockEntry12 Ψ =
      pairCreateOp J S.blockEntry12 hS.isHilbertSchmidt_blockEntry12 Ψ +
      pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ := by
    rw [pairCreateOp_congr_op _
      (hS.isHilbertSchmidt_blockEntry12.add hT.isHilbertSchmidt_blockEntry12)
      (blockEntry12_add S T) Ψ, pairCreateOp_add]
  have hp21 : pairAnnihilOp J (S + T).blockEntry21 (hS.add hT).isHilbertSchmidt_blockEntry21 Ψ =
      pairAnnihilOp J S.blockEntry21 hS.isHilbertSchmidt_blockEntry21 Ψ +
      pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ := by
    rw [pairAnnihilOp_congr_op _
      (hS.isHilbertSchmidt_blockEntry21.add hT.isHilbertSchmidt_blockEntry21)
      (blockEntry21_add S T) Ψ, pairAnnihilOp_add]
  have h22_eq : antiConjOp J ((S + T).blockEntry22†) =
      antiConjOp J (S.blockEntry22†) + antiConjOp J (T.blockEntry22†) := by
    rw [blockEntry22_add, map_add, antiConjOp_add]
  have hd22 : dGammaBounded (antiConjOp J ((S + T).blockEntry22†))
      ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      dGammaBounded (antiConjOp J (S.blockEntry22†))
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ +
      dGammaBounded (antiConjOp J (T.blockEntry22†))
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ := by
    rw [dGammaBounded_congr_op h22_eq Ψ]; exact dGammaBounded_add_op _ _ Ψ
  have htr : (S + T).blockEntry22.operatorTrace =
      S.blockEntry22.operatorTrace + T.blockEntry22.operatorTrace := by
    rw [blockEntry22_add, operatorTrace_add_of_mem_traceClass hS.mem_traceClass_blockEntry22
      hT.mem_traceClass_blockEntry22]
  have hfld : fieldOp (y₁ + y₂) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ =
      fieldOp y₁ ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ +
      fieldOp y₂ ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ := fieldOp_add_vec y₁ y₂ _
  rw [dGammaGen_apply, dGammaGen_apply, dGammaGen_apply, hd11, hp12, hp21, hd22, htr, hfld,
    add_smul, smul_add]; abel

theorem dGammaGen_smul_zero (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T)
    (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J (c • T) (hT.smul c) 0 Ψ = c • dGammaGen J T hT 0 Ψ := by
  have hf0 : fieldOp (0 : H) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ = 0 :=
    fieldOp_zero_vec _
  have hd11 : dGammaBounded (c • T).blockEntry11
      ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      c • dGammaBounded T.blockEntry11 ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ := by
    rw [dGammaBounded_congr_op (blockEntry11_smul c T) Ψ]
    exact dGammaBounded_smul_op c T.blockEntry11 Ψ
  have hp12 : pairCreateOp J (c • T).blockEntry12 (hT.smul c).isHilbertSchmidt_blockEntry12 Ψ =
      c • pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Ψ := by
    rw [pairCreateOp_congr_op _ (hT.isHilbertSchmidt_blockEntry12.smul c) (blockEntry12_smul c T) Ψ,
      pairCreateOp_smul]
  have hp21 : pairAnnihilOp J (c • T).blockEntry21 (hT.smul c).isHilbertSchmidt_blockEntry21 Ψ =
      c • pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Ψ := by
    rw [pairAnnihilOp_congr_op _ (hT.isHilbertSchmidt_blockEntry21.smul c)
      (blockEntry21_smul c T) Ψ, pairAnnihilOp_smul]
  have h22_eq : antiConjOp J ((c • T).blockEntry22†) = c • antiConjOp J (T.blockEntry22†) := by
    rw [blockEntry22_smul, map_smulₛₗ, antiConjOp_smul, Complex.conj_conj]
  have hd22 : dGammaBounded (antiConjOp J ((c • T).blockEntry22†))
      ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ =
      c • dGammaBounded (antiConjOp J (T.blockEntry22†))
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩ := by
    rw [dGammaBounded_congr_op h22_eq Ψ]; exact dGammaBounded_smul_op c _ Ψ
  rw [dGammaGen_apply, dGammaGen_apply, hf0, smul_zero, add_zero, add_zero, hd11, hp12, hp21, hd22,
    blockEntry22_smul, operatorTrace_smul, mul_smul, smul_add, smul_add, smul_add, smul_add]

theorem dGammaGen_mem_numberOpPowDomain (k : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T) (y : H)
    {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain (k + 2)) :
    dGammaGen J T hT y ⟨Ψ, numberOpPowDomain_le_numberOp (by omega) hΨ⟩ ∈
      numberOpPowDomain k := by
  have heq : dGammaGen J T hT y ⟨Ψ, numberOpPowDomain_le_numberOp (by omega) hΨ⟩ =
      dGammaBounded T.blockEntry11 ⟨Ψ,
        numberOp_domain_le_dGammaBounded_domain _ (numberOpPowDomain_le_numberOp (by omega) hΨ)⟩ +
      pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12
        ⟨Ψ, numberOpPowDomain_le_numberOp (by omega) hΨ⟩ +
      pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21
        ⟨Ψ, numberOpPowDomain_le_numberOp (by omega) hΨ⟩ +
      dGammaBounded (antiConjOp J (T.blockEntry22†)) ⟨Ψ,
        numberOp_domain_le_dGammaBounded_domain _ (numberOpPowDomain_le_numberOp (by omega) hΨ)⟩ +
      T.blockEntry22.operatorTrace • Ψ +
      (2 : ℂ) • fieldOp y ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain
        (numberOpPowDomain_le_numberOp (by omega) hΨ)⟩ := rfl
  change _ ∈ numberOpPowDomain k
  rw [heq]
  have hfld : fieldOp y ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain
      (numberOpPowDomain_le_numberOp (by omega) hΨ)⟩ ∈ numberOpPowDomain k := by
    have hfa : fieldOp y ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain
        (numberOpPowDomain_le_numberOp (by omega) hΨ)⟩ =
        createOp y ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain
          (numberOpPowDomain_le_numberOp (by omega) hΨ)⟩ +
        annihilOp y ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain
          (numberOpPowDomain_le_numberOp (by omega) hΨ)⟩ := rfl
    rw [hfa]
    exact (numberOpPowDomain k).add_mem
      (numberOpPowDomain_antitone (Nat.le_succ k) (createOp_mem_numberOpPowDomain (k + 1) y hΨ))
      (numberOpPowDomain_antitone (Nat.le_succ k) (annihilOp_mem_numberOpPowDomain (k + 1) y hΨ))
  exact (numberOpPowDomain k).add_mem ((numberOpPowDomain k).add_mem
    ((numberOpPowDomain k).add_mem ((numberOpPowDomain k).add_mem ((numberOpPowDomain k).add_mem
      (dGammaBounded_mem_numberOpPowDomain k T.blockEntry11 hΨ)
      (pairCreateOp_mem_numberOpPowDomain k J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 hΨ))
      (pairAnnihilOp_mem_numberOpPowDomain k J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 hΨ))
      (dGammaBounded_mem_numberOpPowDomain k (antiConjOp J (T.blockEntry22†)) hΨ))
    ((numberOpPowDomain k).smul_mem _ (numberOpPowDomain_antitone (by omega) hΨ)))
    ((numberOpPowDomain k).smul_mem _ hfld)

private lemma inner_dGammaBounded_eq_inner_adjoint (A : H →L[ℂ] H)
    (Φ Ψ : (numberOp (H := H)).domain) :
    ⟪dGammaBounded A ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain A Φ.2⟩, Ψ.1⟫_ℂ =
      ⟪Φ.1, dGammaBounded (A†) ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain (A†) Ψ.2⟩⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun n ↦ by
    rw [dGammaBounded_apply, dGammaBounded_apply, ← dGammaSector_adjoint n A]
    exact (ContinuousLinearMap.adjoint_inner_right (dGammaSector n A) (Φ.1 n) (Ψ.1 n)).symm

theorem inner_dGammaGen_eq_inner_dGammaGen_adjoint (J : H ≃ₗᵢ⋆[ℂ] H)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T) (y : H)
    (Φ Ψ : (numberOp (H := H)).domain) :
    ⟪dGammaGen J T hT y Φ, (Ψ : SymFock H)⟫_ℂ =
      ⟪(Φ : SymFock H), dGammaGen J (T†) hT.adjoint y Ψ⟫_ℂ := by
  rw [dGammaGen_apply, dGammaGen_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have h1 : ⟪dGammaBounded T.blockEntry11 ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain _ Φ.2⟩,
      Ψ.1⟫_ℂ = ⟪Φ.1, dGammaBounded (T†).blockEntry11
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩⟫_ℂ := by
    rw [inner_dGammaBounded_eq_inner_adjoint T.blockEntry11 Φ Ψ,
      dGammaBounded_congr_op (blockEntry11_adjoint T).symm Ψ]
  have h2 : ⟪pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12 Φ, Ψ.1⟫_ℂ =
      ⟪Φ.1, pairAnnihilOp J (T†).blockEntry21 hT.adjoint.isHilbertSchmidt_blockEntry21 Ψ⟫_ℂ := by
    rw [inner_pairCreateOp_eq_inner_pairAnnihilOp,
      pairAnnihilOp_congr_op hT.isHilbertSchmidt_blockEntry12.adjoint
        hT.adjoint.isHilbertSchmidt_blockEntry21 (blockEntry21_adjoint T).symm Ψ]
  have h3 : ⟪pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21 Φ, Ψ.1⟫_ℂ =
      ⟪Φ.1, pairCreateOp J (T†).blockEntry12 hT.adjoint.isHilbertSchmidt_blockEntry12 Ψ⟫_ℂ := by
    rw [inner_pairAnnihilOp_eq_inner_pairCreateOp,
      pairCreateOp_congr_op hT.isHilbertSchmidt_blockEntry21.adjoint
        hT.adjoint.isHilbertSchmidt_blockEntry12 (blockEntry12_adjoint T).symm Ψ]
  have h4_op : (antiConjOp J (T.blockEntry22†))† = antiConjOp J ((T†).blockEntry22†) := by
    rw [antiConjOp_adjoint, blockEntry22_adjoint]
  have h4 : ⟪dGammaBounded (antiConjOp J (T.blockEntry22†))
      ⟨Φ.1, numberOp_domain_le_dGammaBounded_domain _ Φ.2⟩, Ψ.1⟫_ℂ =
      ⟪Φ.1, dGammaBounded (antiConjOp J ((T†).blockEntry22†))
        ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain _ Ψ.2⟩⟫_ℂ := by
    rw [inner_dGammaBounded_eq_inner_adjoint (antiConjOp J (T.blockEntry22†)) Φ Ψ,
      dGammaBounded_congr_op h4_op Ψ]
  have h5 : starRingEnd ℂ T.blockEntry22.operatorTrace = (T†).blockEntry22.operatorTrace := by
    rw [blockEntry22_adjoint, operatorTrace_adjoint, RCLike.star_def]
  rw [h1, h2, h3, h4, h5, fieldOp_isSymmetric y ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩
    ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩]; simp only [map_ofNat]; ring

theorem dGammaGen_isFormalAdjoint (J : H ≃ₗᵢ⋆[ℂ] H)
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsGenSecondQuantAdmissible T)
    (hT_sa : IsSelfAdjoint T) (y : H) :
    (dGammaGen J T hT y).IsFormalAdjoint (dGammaGen J T hT y) := fun Φ Ψ ↦ by
  have heq := inner_dGammaGen_eq_inner_dGammaGen_adjoint J T hT y Φ Ψ
  have hcongr : ∀ {S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
      (hS : IsGenSecondQuantAdmissible S), S = T → dGammaGen J S hS y Ψ = dGammaGen J T hT y Ψ := by
    rintro _ _ rfl; rfl
  rwa [hcongr hT.adjoint hT_sa.adjoint_eq] at heq

omit [CompleteSpace H] in
private lemma inner_expVec_createOp_eq (y v u : H) :
    ⟪expVec v, createOp y ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
      ⟪v, y⟫_ℂ * Complex.exp ⟪v, u⟫_ℂ := by
  have hadj : ⟪expVec v, createOp y ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
      ⟪annihilOp y ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩, expVec u⟫_ℂ := by
    simpa using (inner_annihilOp_eq_inner_createOp y
      ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩
      ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩).symm
  rw [hadj, annihilOp_expVec, inner_smul_left, inner_expVec, inner_conj_symm]

omit [CompleteSpace H] in
private lemma inner_createOp_expVec_eq (y v u : H) :
    ⟪createOp y ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩, expVec u⟫_ℂ =
      ⟪y, u⟫_ℂ * Complex.exp ⟪v, u⟫_ℂ := by
  have hc : ⟪createOp y ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩, expVec u⟫_ℂ =
      starRingEnd ℂ ⟪expVec u, createOp y ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩⟫_ℂ :=
    (inner_conj_symm _ _).symm
  have hvu : starRingEnd ℂ ⟪expVec u, expVec v⟫_ℂ = ⟪expVec v, expVec u⟫_ℂ := inner_conj_symm _ _
  rw [hc, inner_expVec_createOp_eq y u v, map_mul, inner_conj_symm, ← inner_expVec u v,
    hvu, inner_expVec]

theorem inner_expVec_dGammaGen_expVec (J : H ≃ₗᵢ⋆[ℂ] H)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T) (y v u : H) :
    ⟪expVec v, dGammaGen J T hT y ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
      (⟪WithLp.toLp 2 (v, J.symm u), T (WithLp.toLp 2 (u, J.symm v))⟫_ℂ +
        T.blockEntry22.operatorTrace + 2 * ⟪v, y⟫_ℂ + 2 * ⟪y, u⟫_ℂ) *
        Complex.exp ⟪v, u⟫_ℂ := by
  have h1 : ⟪expVec v, dGammaGen J T hT y ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
      ⟪expVec v, dGammaBounded T.blockEntry11 ⟨expVec u, numberOp_domain_le_dGammaBounded_domain _
          (expVec_mem_numberOp_domain u)⟩ +
        pairCreateOp J T.blockEntry12 hT.isHilbertSchmidt_blockEntry12
          ⟨expVec u, expVec_mem_numberOp_domain u⟩ +
        pairAnnihilOp J T.blockEntry21 hT.isHilbertSchmidt_blockEntry21
          ⟨expVec u, expVec_mem_numberOp_domain u⟩ +
        dGammaBounded (antiConjOp J (T.blockEntry22†)) ⟨expVec u,
          numberOp_domain_le_dGammaBounded_domain _ (expVec_mem_numberOp_domain u)⟩ +
        T.blockEntry22.operatorTrace • expVec u +
        (2 : ℂ) • fieldOp y ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ := rfl
  rw [h1]
  simp only [inner_add_right, inner_smul_right, inner_expVec_dGammaBounded_expVec,
    inner_expVec_pairCreateOp_expVec, inner_expVec_pairAnnihilOp_expVec, inner_expVec]
  have h22 : ⟪v, antiConjOp J (T.blockEntry22†) u⟫_ℂ =
      ⟪J.symm u, T.blockEntry22 (J.symm v)⟫_ℂ := by
    calc ⟪v, antiConjOp J (T.blockEntry22†) u⟫_ℂ
        = ⟪J (J.symm v), J ((T.blockEntry22†) (J.symm u))⟫_ℂ := by
          rw [antiConjOp_apply, J.apply_symm_apply]
      _ = ⟪(T.blockEntry22†) (J.symm u), J.symm v⟫_ℂ := inner_conjLinearIsometryEquiv J _ _
      _ = ⟪J.symm u, T.blockEntry22 (J.symm v)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
  have hfld : ⟪expVec v, fieldOp y ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
      (⟪v, y⟫_ℂ + ⟪y, u⟫_ℂ) * Complex.exp ⟪v, u⟫_ℂ := by
    have ha : ⟪expVec v, annihilOp y ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
        ⟪y, u⟫_ℂ * Complex.exp ⟪v, u⟫_ℂ := by
      rw [annihilOp_expVec, inner_smul_right, inner_expVec]
    change ⟪expVec v, createOp y ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩ +
        annihilOp y ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ = _
    rw [inner_add_right, inner_expVec_createOp_eq y v u, ha, add_mul]
  have hT_exp : ⟪WithLp.toLp 2 (v, J.symm u), T (WithLp.toLp 2 (u, J.symm v))⟫_ℂ =
      ⟪v, T.blockEntry11 u⟫_ℂ + ⟪v, T.blockEntry12 (J.symm v)⟫_ℂ +
        ⟪J.symm u, T.blockEntry21 u⟫_ℂ + ⟪J.symm u, T.blockEntry22 (J.symm v)⟫_ℂ := by
    conv_lhs => rw [← blockOp_blockEntries T, inner_blockOp_apply]
    rfl
  rw [h22, hfld, hT_exp]; ring

theorem inner_expVec_dGammaGen_expVec_of_isConjugation {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hT : IsGenSecondQuantAdmissible T) (y v u : H) :
    ⟪expVec v, dGammaGen J T hT y ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
      (⟪WithLp.toLp 2 (v, J u), T (WithLp.toLp 2 (u, J v))⟫_ℂ +
        T.blockEntry22.operatorTrace + 2 * ⟪v, y⟫_ℂ + 2 * ⟪y, u⟫_ℂ) *
        Complex.exp ⟪v, u⟫_ℂ := by
  simpa [hJ.symm_eq] using inner_expVec_dGammaGen_expVec J T hT y v u

theorem dGammaGen_block11_zero (J : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H)
    (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J (blockOp A 0 0 0) (isGenSecondQuantAdmissible_block11 A) 0 Ψ =
      dGammaBounded A ⟨Ψ.1, numberOp_domain_le_dGammaBounded_domain A Ψ.2⟩ := by
  have hf0 : fieldOp (0 : H) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩ = 0 :=
    fieldOp_zero_vec _
  have h22 : antiConjOp J (((blockOp A 0 0 0).blockEntry22)†) = 0 := by
    rw [blockEntry22_blockOp, map_zero, antiConjOp_zero]
  rw [dGammaGen_apply,
    dGammaBounded_congr_op (blockEntry11_blockOp A 0 0 0) Ψ,
    pairCreateOp_congr_op _ isHilbertSchmidt_zero (blockEntry12_blockOp A 0 0 0) Ψ,
    pairCreateOp_zero,
    pairAnnihilOp_congr_op _ isHilbertSchmidt_zero (blockEntry21_blockOp A 0 0 0) Ψ,
    pairAnnihilOp_zero,
    dGammaBounded_congr_op h22 Ψ, dGammaBounded_zero_op Ψ,
    blockEntry22_blockOp, operatorTrace_zero, zero_smul, hf0, smul_zero]
  simp only [add_zero]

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

omit [CompleteSpace H] in
private lemma inner_genAnnihilOp_expVec_eq (J : H ≃ₗᵢ⋆[ℂ] H) (F G : WithLp 2 (H × H)) (v u : H) :
    ⟪genAnnihilOp J F ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
      genAnnihilOp J G ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
      (⟪WithLp.toLp 2 (v, J.symm u), F⟫_ℂ * ⟪G, WithLp.toLp 2 (u, J.symm v)⟫_ℂ +
        ⟪G.snd, F.snd⟫_ℂ) * Complex.exp ⟪v, u⟫_ℂ := by
  have hga (X : WithLp 2 (H × H)) (w : H) :
      genAnnihilOp J X ⟨expVec w, expVec_mem_numberOpSqrt_domain w⟩ =
        ⟪X.fst, w⟫_ℂ • expVec w +
          createOp (J X.snd) ⟨expVec w, expVec_mem_numberOpSqrt_domain w⟩ := by
    change annihilOp X.fst ⟨expVec w, expVec_mem_numberOpSqrt_domain w⟩ +
      createOp (J X.snd) ⟨expVec w, expVec_mem_numberOpSqrt_domain w⟩ = _
    rw [annihilOp_expVec]
  rw [hga F v, hga G u, inner_add_left, inner_add_right, inner_add_right]
  have hca : ⟪createOp (J F.snd) ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
      ⟪G.fst, u⟫_ℂ • expVec u⟫_ℂ = ⟪J F.snd, u⟫_ℂ * ⟪G.fst, u⟫_ℂ * Complex.exp ⟪v, u⟫_ℂ := by
    rw [inner_smul_right, inner_createOp_expVec_eq (J F.snd) v u]; ring
  have hac : ⟪⟪F.fst, v⟫_ℂ • expVec v,
      createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
      ⟪v, F.fst⟫_ℂ * ⟪v, J G.snd⟫_ℂ * Complex.exp ⟪v, u⟫_ℂ := by
    rw [inner_smul_left, inner_conj_symm, inner_expVec_createOp_eq (J G.snd) v u]; ring
  have hcc : ⟪createOp (J F.snd) ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
      createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
      (⟪v, J G.snd⟫_ℂ * ⟪J F.snd, u⟫_ℂ + ⟪G.snd, F.snd⟫_ℂ) * Complex.exp ⟪v, u⟫_ℂ := by
    have hstep : annihilOp (J F.snd)
        ⟨createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
          createOp_mem_numberOpSqrt_domain (J G.snd) (expVec_mem_numberOp_domain u)⟩ =
        createOp (J G.snd)
          ⟨annihilOp (J F.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
            annihilOp_mem_numberOpSqrt_domain (J F.snd) (expVec_mem_numberOp_domain u)⟩ +
        ⟪J F.snd, J G.snd⟫_ℂ • expVec u :=
      (sub_eq_iff_eq_add.mp (annihilOp_createOp_sub_createOp_annihilOp (J F.snd) (J G.snd)
        (expVec_mem_numberOp_domain u))).trans (add_comm _ _)
    have ha1 : ⟪createOp (J F.snd) ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
        createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
        ⟪expVec v, annihilOp (J F.snd)
          ⟨createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
            createOp_mem_numberOpSqrt_domain (J G.snd) (expVec_mem_numberOp_domain u)⟩⟫_ℂ := by
      have ha : ⟪annihilOp (J F.snd)
            ⟨createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
              createOp_mem_numberOpSqrt_domain (J G.snd) (expVec_mem_numberOp_domain u)⟩,
            expVec v⟫_ℂ =
          ⟪createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
            createOp (J F.snd) ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩⟫_ℂ := by
        simpa using inner_annihilOp_eq_inner_createOp (J F.snd)
          ⟨createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
            createOp_mem_numberOpSqrt_domain (J G.snd) (expVec_mem_numberOp_domain u)⟩
          ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩
      have hsym : ⟪createOp (J F.snd) ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
            createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ =
          starRingEnd ℂ ⟪createOp (J G.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
            createOp (J F.snd) ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩⟫_ℂ :=
        (inner_conj_symm _ _).symm
      rw [hsym, ← ha, inner_conj_symm]
    have ha2 : ⟪expVec v, createOp (J G.snd)
          ⟨annihilOp (J F.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
            annihilOp_mem_numberOpSqrt_domain (J F.snd) (expVec_mem_numberOp_domain u)⟩⟫_ℂ =
        ⟪annihilOp (J G.snd) ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
          annihilOp (J F.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ := by
      simpa using (inner_annihilOp_eq_inner_createOp (J G.snd)
        ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩
        ⟨annihilOp (J F.snd) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
          annihilOp_mem_numberOpSqrt_domain (J F.snd) (expVec_mem_numberOp_domain u)⟩).symm
    rw [ha1, hstep, inner_add_right, ha2, annihilOp_expVec, annihilOp_expVec, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_expVec, inner_conj_symm,
      inner_conjLinearIsometryEquiv]; ring
  have hi1 : ⟪WithLp.toLp 2 (v, J.symm u), F⟫_ℂ = ⟪v, F.fst⟫_ℂ + ⟪J F.snd, u⟫_ℂ := by
    rw [WithLp.prod_inner_apply]; congr 1
    calc ⟪J.symm u, F.snd⟫_ℂ = ⟪J F.snd, J (J.symm u)⟫_ℂ :=
          (inner_conjLinearIsometryEquiv J _ _).symm
      _ = ⟪J F.snd, u⟫_ℂ := by rw [J.apply_symm_apply]
  have hi2 : ⟪G, WithLp.toLp 2 (u, J.symm v)⟫_ℂ = ⟪G.fst, u⟫_ℂ + ⟪v, J G.snd⟫_ℂ := by
    rw [WithLp.prod_inner_apply]; congr 1
    calc ⟪G.snd, J.symm v⟫_ℂ = ⟪J (J.symm v), J G.snd⟫_ℂ :=
          (inner_conjLinearIsometryEquiv J _ _).symm
      _ = ⟪v, J G.snd⟫_ℂ := by rw [J.apply_symm_apply]
  rw [hca, hac, hcc, hi1, hi2, inner_smul_left, inner_smul_right, inner_expVec, inner_conj_symm]
  ring

theorem dGammaGen_rankOne_zero_pair (J : H ≃ₗᵢ⋆[ℂ] H) (F G : WithLp 2 (H × H))
    (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J (rankOne ℂ F G) (isGenSecondQuantAdmissible_rankOne F G) 0 Ψ =
      genCreateOp J F ⟨genAnnihilOp J G ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
        genAnnihilOp_mem_numberOpSqrt_domain J G Ψ.2⟩ := by
  let L₁ : (numberOp (H := H)).domain → SymFock H :=
    fun Φ ↦ dGammaGen J (rankOne ℂ F G) (isGenSecondQuantAdmissible_rankOne F G) 0 Φ
  let L₂ : (numberOp (H := H)).domain → SymFock H := fun Φ ↦
    genCreateOp J F ⟨genAnnihilOp J G ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩,
      genAnnihilOp_mem_numberOpSqrt_domain J G Φ.2⟩
  let L₁' : H → SymFock H := fun v ↦
    dGammaGen J ((rankOne ℂ F G)†) (isGenSecondQuantAdmissible_rankOne F G).adjoint 0
      ⟨expVec v, expVec_mem_numberOp_domain v⟩
  let L₂' : H → SymFock H := fun v ↦
    genCreateOp J G ⟨genAnnihilOp J F ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
      genAnnihilOp_mem_numberOpSqrt_domain J F (expVec_mem_numberOp_domain v)⟩
  refine eq_of_formalAdjoint_expVec (L₁ := L₁) (L₂ := L₂) (L₁' := L₁') (L₂' := L₂')
    (fun v Φ ↦ inner_dGammaGen_eq_inner_dGammaGen_adjoint J _ _ 0 Φ
      ⟨expVec v, expVec_mem_numberOp_domain v⟩)
    (fun v Φ ↦ by
      have ha1 : ⟪expVec v, L₂ Φ⟫_ℂ =
          ⟪genAnnihilOp J F ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
            genAnnihilOp J G ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩⟫_ℂ :=
        (inner_genAnnihilOp_eq_inner_genCreateOp J F
          ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩
          ⟨genAnnihilOp J G ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩,
            genAnnihilOp_mem_numberOpSqrt_domain J G Φ.2⟩).symm
      have ha2 : ⟪genAnnihilOp J G ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩,
            genAnnihilOp J F ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩⟫_ℂ = ⟪Φ.1, L₂' v⟫_ℂ :=
        inner_genAnnihilOp_eq_inner_genCreateOp J G
          ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩
          ⟨genAnnihilOp J F ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
            genAnnihilOp_mem_numberOpSqrt_domain J F (expVec_mem_numberOp_domain v)⟩
      calc ⟪L₂ Φ, expVec v⟫_ℂ = starRingEnd ℂ ⟪expVec v, L₂ Φ⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪genAnnihilOp J F ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
              genAnnihilOp J G ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩⟫_ℂ := by
            rw [ha1]
        _ = ⟪genAnnihilOp J G ⟨Φ.1, numberOp_domain_le_numberOpSqrt_domain Φ.2⟩,
              genAnnihilOp J F ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩⟫_ℂ :=
            inner_conj_symm _ _
        _ = ⟪Φ.1, L₂' v⟫_ℂ := ha2)
    (fun v u ↦ by
      have ha : ⟪expVec v, genCreateOp J F
          ⟨genAnnihilOp J G ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
            genAnnihilOp_mem_numberOpSqrt_domain J G (expVec_mem_numberOp_domain u)⟩⟫_ℂ =
          ⟪genAnnihilOp J F ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩,
            genAnnihilOp J G ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩⟫_ℂ :=
        (inner_genAnnihilOp_eq_inner_genCreateOp J F
          ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩
          ⟨genAnnihilOp J G ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
            genAnnihilOp_mem_numberOpSqrt_domain J G (expVec_mem_numberOp_domain u)⟩).symm
      change ⟪expVec v, dGammaGen J (rankOne ℂ F G) (isGenSecondQuantAdmissible_rankOne F G) 0
          ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ = _
      rw [inner_expVec_dGammaGen_expVec, rankOne_apply, inner_smul_right, blockEntry22_rankOne,
        operatorTrace_rankOne, inner_zero_right, inner_zero_left, ha,
        inner_genAnnihilOp_expVec_eq]; ring) Ψ

theorem dGammaGen_rankOne_zero (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J (rankOne ℂ F F) (isGenSecondQuantAdmissible_rankOne F F) 0 Ψ =
      genCreateOp J F ⟨genAnnihilOp J F ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
        genAnnihilOp_mem_numberOpSqrt_domain J F Ψ.2⟩ :=
  dGammaGen_rankOne_zero_pair J F F Ψ

omit [CompleteSpace H] in
private lemma genCreateOp_qMap_apply {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (g : H)
    (Φ : (numberOpSqrt (H := H)).domain) :
    genCreateOp J (qMap J g) Φ = fieldOp g Φ := by
  rw [genCreateOp_apply, fieldOp_apply, qMap_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    hJ.apply_apply]

omit [CompleteSpace H] in
private lemma genAnnihilOp_qMap_apply {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (g : H)
    (Φ : (numberOpSqrt (H := H)).domain) :
    genAnnihilOp J (qMap J g) Φ = fieldOp g Φ := by
  rw [genAnnihilOp_apply, fieldOp_apply, qMap_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    hJ.apply_apply, add_comm]

theorem dGammaGen_rankOne_qMap_zero {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (g : H)
    (Ψ : (numberOp (H := H)).domain) :
    dGammaGen J (rankOne ℂ (qMap J g) (qMap J g))
      (isGenSecondQuantAdmissible_rankOne (qMap J g) (qMap J g)) 0 Ψ =
      fieldOp g ⟨fieldOp g ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
        fieldOp_mem_numberOpSqrt_domain g Ψ.2⟩ := by
  rw [dGammaGen_rankOne_zero]
  have heq : ∀ {a b : (numberOpSqrt (H := H)).domain}, (a : SymFock H) = (b : SymFock H) →
      genCreateOp J (qMap J g) a = fieldOp g b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    obtain rfl : a = b := h
    exact genCreateOp_qMap_apply hJ g ⟨a, ha⟩
  exact heq (genAnnihilOp_qMap_apply hJ g _)
end DGammaGen

end SymmetricFock

end
