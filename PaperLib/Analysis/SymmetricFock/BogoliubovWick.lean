/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.ShaleStinespring

/-!
# Bogoliubov–Vacuum Wick Theorem and Gaussian Expectation Identities

Bogoliubov–vacuum expectation identities on `SymmetricFock.SymFock H` for
`SymmetricFock.bogoliubovUnitary`:

1. **Bogoliubov–vacuum two-point contraction (`bogoliubovVacuumPair`)**: definition
   `bogoliubovVacuumPair B F₁ F₂ = vacuumPair J (B.toBlockOp F₁) (B.toBlockOp F₂)` and explicit
   block-entry inner-product expansion `bogoliubovVacuumPair_eq_inner`.
2. **Bogoliubov–Vacuum Wick Theorem**: arbitrary odd- and even-order vacuum expectation identities
   (`inner_bogoliubovUnitary_symm_vacuum_genAnnihilProd_odd`,
   `inner_bogoliubovUnitary_symm_vacuum_genAnnihilProd_even`), together with explicit 1-, 2-, 3-,
   and 4-point specialization formulas
   (`inner_bogoliubovUnitary_symm_vacuum_genAnnihilOp_{one,two,three,four}`).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Set Submodule Topology
open PaperLib.InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace lp NNReal

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

section BogoliubovWick

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma genAnnihilProd_congr_val (J : H ≃ₗᵢ⋆[ℂ] H) (n : ℕ)
    (F : Fin n → WithLp 2 (H × H)) {Ψ Φ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain n)
    (hΦ : Φ ∈ numberOpPowDomain n) (h : Ψ = Φ) :
    genAnnihilProd J n F ⟨Ψ, hΨ⟩ = genAnnihilProd J n F ⟨Φ, hΦ⟩ := by
  subst h; rfl

/-- Bogoliubov-transformed vacuum two-point contraction:
`vacuumPair J (B.toBlockOp F₁) (B.toBlockOp F₂)`. -/
def bogoliubovVacuumPair {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F₁ F₂ : WithLp 2 (H × H)) : ℂ :=
  vacuumPair J (B.toBlockOp F₁) (B.toBlockOp F₂)

/-- Definitional formula for `bogoliubovVacuumPair`. -/
theorem bogoliubovVacuumPair_def {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F₁ F₂ : WithLp 2 (H × H)) :
    bogoliubovVacuumPair B F₁ F₂ = vacuumPair J (B.toBlockOp F₁) (B.toBlockOp F₂) := by rfl

/-- Explicit block-entry expansion for `bogoliubovVacuumPair B F₁ F₂`. -/
theorem bogoliubovVacuumPair_eq_inner {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F₁ F₂ : WithLp 2 (H × H)) :
    bogoliubovVacuumPair B F₁ F₂ =
      ⟪F₁.fst, (B.U†) (J (B.V F₂.fst))⟫_ℂ + ⟪F₁.fst, (B.U†) (B.U (J F₂.snd))⟫_ℂ +
        ⟪F₁.snd, J ((B.V†) (B.V F₂.fst))⟫_ℂ + ⟪F₁.snd, J ((B.V†) (J (B.U (J F₂.snd))))⟫_ℂ := by
  rw [bogoliubovVacuumPair_def, vacuumPair_def, B.toBlockOp_apply, B.toBlockOp_apply]
  have hc1 : ⟪B.U F₁.fst, J (B.V F₂.fst)⟫_ℂ = ⟪F₁.fst, (B.U†) (J (B.V F₂.fst))⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have hc2 : ⟪B.U F₁.fst, J (conjOp J B.U F₂.snd)⟫_ℂ = ⟪F₁.fst, (B.U†) (B.U (J F₂.snd))⟫_ℂ := by
    rw [conjOp_apply, hJ.apply_apply]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have hc3 : ⟪conjOp J B.V F₁.snd, J (B.V F₂.fst)⟫_ℂ = ⟪F₁.snd, J ((B.V†) (B.V F₂.fst))⟫_ℂ := by
    calc ⟪conjOp J B.V F₁.snd, J (B.V F₂.fst)⟫_ℂ
        = ⟪J (B.V (J F₁.snd)), J (B.V F₂.fst)⟫_ℂ := by rw [conjOp_apply]
      _ = ⟪B.V F₂.fst, B.V (J F₁.snd)⟫_ℂ := inner_conjLinearIsometryEquiv J _ _
      _ = ⟪(B.V†) (B.V F₂.fst), J F₁.snd⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪J (J ((B.V†) (B.V F₂.fst))), J F₁.snd⟫_ℂ := by rw [hJ.apply_apply]
      _ = ⟪F₁.snd, J ((B.V†) (B.V F₂.fst))⟫_ℂ := inner_conjLinearIsometryEquiv J _ _
  have hc4 : ⟪conjOp J B.V F₁.snd, J (conjOp J B.U F₂.snd)⟫_ℂ =
      ⟪F₁.snd, J ((B.V†) (J (B.U (J F₂.snd))))⟫_ℂ := by
    calc ⟪conjOp J B.V F₁.snd, J (conjOp J B.U F₂.snd)⟫_ℂ
        = ⟪J (B.V (J F₁.snd)), B.U (J F₂.snd)⟫_ℂ := by
            rw [conjOp_apply, conjOp_apply, hJ.apply_apply]
      _ = ⟪J (B.U (J F₂.snd)), B.V (J F₁.snd)⟫_ℂ := hJ.inner_left _ _
      _ = ⟪(B.V†) (J (B.U (J F₂.snd))), J F₁.snd⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪J (J ((B.V†) (J (B.U (J F₂.snd))))), J F₁.snd⟫_ℂ := by rw [hJ.apply_apply]
      _ = ⟪F₁.snd, J ((B.V†) (J (B.U (J F₂.snd))))⟫_ℂ := inner_conjLinearIsometryEquiv J _ _
  simp only [conjOp_apply, hJ.apply_apply] at hc2 hc3 hc4
  simp [hJ.apply_apply, hc1, hc2, hc3, hc4]
  ring

omit [CompleteSpace H] in
private lemma genAnnihilOp_congr_arg (J : H ≃ₗᵢ⋆[ℂ] H) {F G : WithLp 2 (H × H)}
    (hFG : F = G) {x y : SymFock H} (hx : x ∈ (genAnnihilOp J F).domain)
    (hy : y ∈ (genAnnihilOp J G).domain) (hxy : x = y) :
    (genAnnihilOp J F ⟨x, hx⟩ : SymFock H) = genAnnihilOp J G ⟨y, hy⟩ := by
  subst hFG hxy; rfl

private lemma bogoliubovUnitary_symm_genAnnihilProd {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) :
    ∀ (n : ℕ) (F : Fin n → WithLp 2 (H × H)) (Ψ : SymFock H)
      (hΨ : Ψ ∈ numberOpPowDomain n)
      (hUΨ : bogoliubovUnitary B Ψ ∈ numberOpPowDomain n),
      bogoliubovUnitary B (genAnnihilProd J n F ⟨Ψ, hΨ⟩) =
        genAnnihilProd J n (fun i ↦ B.toBlockOp (F i)) ⟨bogoliubovUnitary B Ψ, hUΨ⟩
  | 0, F, Ψ, hΨ, hUΨ => by
    rw [genAnnihilProd_zero, genAnnihilProd_zero]
  | n + 1, F, Ψ, hΨ, hUΨ => by
    rw [genAnnihilProd_succ, genAnnihilProd_succ]
    have hΨ_tail : Ψ ∈ numberOpPowDomain n := numberOpPowDomain_antitone (Nat.le_succ n) hΨ
    have hUΨ_tail : bogoliubovUnitary B Ψ ∈ numberOpPowDomain n :=
      numberOpPowDomain_antitone (Nat.le_succ n) hUΨ
    have ih := bogoliubovUnitary_symm_genAnnihilProd B n (F ∘ Fin.succ) Ψ hΨ_tail hUΨ_tail
    have htail_dom : genAnnihilProd J n (F ∘ Fin.succ) ⟨Ψ, hΨ_tail⟩ ∈
        (numberOpSqrt (H := H)).domain :=
      genAnnihilProd_mem_numberOpSqrt_domain J n _ hΨ
    have hU_tail_dom : bogoliubovUnitary B (genAnnihilProd J n (F ∘ Fin.succ) ⟨Ψ, hΨ_tail⟩) ∈
        (numberOpSqrt (H := H)).domain :=
      bogoliubovUnitary_mem_numberOpSqrt_domain B htail_dom
    have hconj := bogoliubovUnitary_genAnnihilOp B (F 0)
      ⟨bogoliubovUnitary B (genAnnihilProd J n (F ∘ Fin.succ) ⟨Ψ, hΨ_tail⟩), hU_tail_dom⟩
    have h1 : bogoliubovUnitary B
        (genAnnihilOp J (F 0) ⟨genAnnihilProd J n (F ∘ Fin.succ) ⟨Ψ, hΨ_tail⟩, htail_dom⟩) =
        bogoliubovUnitary B (genAnnihilOp J (F 0)
          ⟨(bogoliubovUnitary B).symm
            (bogoliubovUnitary B (genAnnihilProd J n (F ∘ Fin.succ) ⟨Ψ, hΨ_tail⟩)),
            bogoliubovUnitary_symm_mem_numberOpSqrt_domain B hU_tail_dom⟩) :=
      congrArg (bogoliubovUnitary B)
        (genAnnihilOp_congr_arg J rfl _ _ ((bogoliubovUnitary B).symm_apply_apply _).symm)
    refine h1.trans (hconj.trans ?_)
    exact genAnnihilOp_congr_arg J rfl _ _ ih

private lemma bogoliubovUnitary_symm_genAnnihilProd_vacuum {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (n : ℕ) (F : Fin n → WithLp 2 (H × H)) :
    bogoliubovUnitary B
        (genAnnihilProd J n F ⟨(bogoliubovUnitary B).symm vacuum,
          bogoliubovUnitary_symm_mem_numberOpPowDomain n B (vacuum_mem_numberOpPowDomain n)⟩) =
      genAnnihilProd J n (fun i ↦ B.toBlockOp (F i))
        ⟨vacuum, vacuum_mem_numberOpPowDomain n⟩ := by
  have h1 := bogoliubovUnitary_symm_genAnnihilProd B n F ((bogoliubovUnitary B).symm vacuum)
    (bogoliubovUnitary_symm_mem_numberOpPowDomain n B (vacuum_mem_numberOpPowDomain n))
    (by rw [(bogoliubovUnitary B).apply_symm_apply]; exact vacuum_mem_numberOpPowDomain n)
  exact h1.trans (genAnnihilProd_congr_val J n (fun i ↦ B.toBlockOp (F i)) _
    (vacuum_mem_numberOpPowDomain n) ((bogoliubovUnitary B).apply_symm_apply _))

/-- **Odd-order Bogoliubov–vacuum Wick theorem**: all odd-order expectations of generalized
annihilation products in `Ψ = (bogoliubovUnitary B).symm vacuum` vanish. -/
theorem inner_bogoliubovUnitary_symm_vacuum_genAnnihilProd_odd {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (m : ℕ)
    (F : Fin (2 * m + 1) → WithLp 2 (H × H)) :
    ⟪(bogoliubovUnitary B).symm (vacuum : SymFock H),
      genAnnihilProd J (2 * m + 1) F ⟨(bogoliubovUnitary B).symm vacuum,
        bogoliubovUnitary_symm_mem_numberOpPowDomain (2 * m + 1) B
          (vacuum_mem_numberOpPowDomain (2 * m + 1))⟩⟫_ℂ = 0 := by
  calc ⟪(bogoliubovUnitary B).symm (vacuum : SymFock H),
        genAnnihilProd J (2 * m + 1) F _⟫_ℂ
      = ⟪bogoliubovUnitary B ((bogoliubovUnitary B).symm (vacuum : SymFock H)),
          bogoliubovUnitary B (genAnnihilProd J (2 * m + 1) F _)⟫_ℂ :=
          ((bogoliubovUnitary B).inner_map_map _ _).symm
    _ = ⟪(vacuum : SymFock H),
          genAnnihilProd J (2 * m + 1) (fun i ↦ B.toBlockOp (F i))
            ⟨vacuum, vacuum_mem_numberOpPowDomain (2 * m + 1)⟩⟫_ℂ := by
          rw [(bogoliubovUnitary B).apply_symm_apply, bogoliubovUnitary_symm_genAnnihilProd_vacuum]
    _ = 0 := inner_vacuum_genAnnihilProd_odd J m (fun i ↦ B.toBlockOp (F i))

/-- **Even-order Bogoliubov–vacuum Wick theorem**: expectations of even-order products of
generalized annihilation operators in `Ψ = (bogoliubovUnitary B).symm vacuum` decompose as the sum
over `Pairings m` of products of `bogoliubovVacuumPair B (F (σ (2j))) (F (σ (2j+1)))`. -/
theorem inner_bogoliubovUnitary_symm_vacuum_genAnnihilProd_even {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (m : ℕ)
    (F : Fin (2 * m) → WithLp 2 (H × H)) :
    ⟪(bogoliubovUnitary B).symm (vacuum : SymFock H),
      genAnnihilProd J (2 * m) F ⟨(bogoliubovUnitary B).symm vacuum,
        bogoliubovUnitary_symm_mem_numberOpPowDomain (2 * m) B
          (vacuum_mem_numberOpPowDomain (2 * m))⟩⟫_ℂ =
      ∑ σ ∈ Pairings m, ∏ j : Fin m,
        bogoliubovVacuumPair B (F (σ ⟨2 * j.1, by omega⟩)) (F (σ ⟨2 * j.1 + 1, by omega⟩)) := by
  calc ⟪(bogoliubovUnitary B).symm (vacuum : SymFock H),
        genAnnihilProd J (2 * m) F _⟫_ℂ
      = ⟪bogoliubovUnitary B ((bogoliubovUnitary B).symm (vacuum : SymFock H)),
          bogoliubovUnitary B (genAnnihilProd J (2 * m) F _)⟫_ℂ :=
          ((bogoliubovUnitary B).inner_map_map _ _).symm
    _ = ⟪(vacuum : SymFock H),
          genAnnihilProd J (2 * m) (fun i ↦ B.toBlockOp (F i))
            ⟨vacuum, vacuum_mem_numberOpPowDomain (2 * m)⟩⟫_ℂ := by
          rw [(bogoliubovUnitary B).apply_symm_apply, bogoliubovUnitary_symm_genAnnihilProd_vacuum]
    _ = ∑ σ ∈ Pairings m, ∏ j : Fin m,
          bogoliubovVacuumPair B (F (σ ⟨2 * j.1, by omega⟩)) (F (σ ⟨2 * j.1 + 1, by omega⟩)) :=
          inner_vacuum_genAnnihilProd_even J m (fun i ↦ B.toBlockOp (F i))

/-- **1-point Bogoliubov–vacuum expectation** vanishes. -/
theorem inner_bogoliubovUnitary_symm_vacuum_genAnnihilOp_one {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (F : WithLp 2 (H × H)) :
    ⟪(bogoliubovUnitary B).symm (vacuum : SymFock H),
      genAnnihilOp J F ⟨(bogoliubovUnitary B).symm vacuum,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B
          vacuum_mem_numberOpSqrt_domain⟩⟫_ℂ = 0 := by
  have h1 := inner_bogoliubovUnitary_symm_vacuum_genAnnihilProd_odd B 0 (fun _ ↦ F)
  refine Eq.trans ?_ h1
  congr 1; symm
  rw [genAnnihilProd_succ]
  exact genAnnihilOp_congr_arg J rfl _ _ (genAnnihilProd_zero J _ _)

/-- **2-point Bogoliubov–vacuum expectation**:
`⟪U_B^* Ω, A_J(F₁) A_J(F₂) U_B^* Ω⟫_ℂ = bogoliubovVacuumPair B F₁ F₂`. -/
theorem inner_bogoliubovUnitary_symm_vacuum_genAnnihilOp_two {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (F₁ F₂ : WithLp 2 (H × H)) :
    ⟪(bogoliubovUnitary B).symm (vacuum : SymFock H),
      genAnnihilOp J F₁ ⟨genAnnihilOp J F₂ ⟨(bogoliubovUnitary B).symm vacuum,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B vacuum_mem_numberOpSqrt_domain⟩,
        genAnnihilOp_mem_numberOpSqrt_domain J F₂
          (bogoliubovUnitary_symm_mem_numberOp_domain B vacuum_mem_numberOp_domain)⟩⟫_ℂ =
      bogoliubovVacuumPair B F₁ F₂ := by
  let U := bogoliubovUnitary B
  let Ψs : (numberOpSqrt (H := H)).domain :=
    ⟨U.symm vacuum, bogoliubovUnitary_symm_mem_numberOpSqrt_domain B vacuum_mem_numberOpSqrt_domain⟩
  have hΨ₂ : U.symm (vacuum : SymFock H) ∈ (numberOp (H := H)).domain :=
    bogoliubovUnitary_symm_mem_numberOp_domain B vacuum_mem_numberOp_domain
  let Φ : (numberOpSqrt (H := H)).domain :=
    ⟨genAnnihilOp J F₂ Ψs, genAnnihilOp_mem_numberOpSqrt_domain J F₂ hΨ₂⟩
  have hU_Φ : U Φ.1 = genAnnihilOp J (B.toBlockOp F₂) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ := by
    have hconj := bogoliubovUnitary_genAnnihilOp B F₂ ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩
    exact (congrArg (fun x ↦ U (genAnnihilOp J F₂ x))
      (Subtype.ext rfl : Ψs = ⟨U.symm vacuum, bogoliubovUnitary_symm_mem_numberOpSqrt_domain B
        vacuum_mem_numberOpSqrt_domain⟩)).trans hconj
  have hU_Φ_dom : U Φ.1 ∈ (numberOpSqrt (H := H)).domain :=
    bogoliubovUnitary_mem_numberOpSqrt_domain B Φ.2
  have h1 : U (genAnnihilOp J F₁ Φ) =
      genAnnihilOp J (B.toBlockOp F₁) ⟨U Φ.1, hU_Φ_dom⟩ :=
    (congrArg U (genAnnihilOp_congr_arg J rfl _ _ (U.symm_apply_apply Φ.1).symm)).trans
      (bogoliubovUnitary_genAnnihilOp B F₁ ⟨U Φ.1, hU_Φ_dom⟩)
  calc ⟪U.symm (vacuum : SymFock H), genAnnihilOp J F₁ Φ⟫_ℂ
      = ⟪U (U.symm (vacuum : SymFock H)), U (genAnnihilOp J F₁ Φ)⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪(vacuum : SymFock H), genAnnihilOp J (B.toBlockOp F₁) ⟨U Φ.1, hU_Φ_dom⟩⟫_ℂ := by
        rw [U.apply_symm_apply, h1]
    _ = ⟪(vacuum : SymFock H), genAnnihilOp J (B.toBlockOp F₁)
          ⟨genAnnihilOp J (B.toBlockOp F₂) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩,
            genAnnihilOp_mem_numberOpSqrt_domain J (B.toBlockOp F₂)
              vacuum_mem_numberOp_domain⟩⟫_ℂ := by
        congr 2; exact Subtype.ext hU_Φ
    _ = bogoliubovVacuumPair B F₁ F₂ := inner_vacuum_genAnnihilOp_two J _ _

omit [CompleteSpace H] in
private lemma genAnnihilProd_three_eq (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ F₃ : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain 3) :
    genAnnihilProd J 3 ![F₁, F₂, F₃] ⟨Ψ, hΨ⟩ =
      genAnnihilOp J F₁ ⟨genAnnihilOp J F₂ ⟨genAnnihilOp J F₃
        ⟨Ψ, numberOpPowDomain_le_numberOpSqrt (by omega) hΨ⟩,
        numberOpPowDomain_le_numberOpSqrt (by omega)
          (genAnnihilOp_mem_numberOpPowDomain 2 J F₃ hΨ)⟩,
        numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸
          genAnnihilOp_mem_numberOpPowDomain 1 J F₂
            (genAnnihilOp_mem_numberOpPowDomain 2 J F₃ hΨ)⟩ := by
  rw [genAnnihilProd_succ]; refine genAnnihilOp_congr_arg J rfl _ _ ?_
  rw [genAnnihilProd_succ]; refine genAnnihilOp_congr_arg J rfl _ _ ?_
  rw [genAnnihilProd_succ]; refine genAnnihilOp_congr_arg J rfl _ _ ?_
  exact genAnnihilProd_zero J _ _

omit [CompleteSpace H] in
private lemma genAnnihilProd_four_eq (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ F₃ F₄ : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain 4) :
    genAnnihilProd J 4 ![F₁, F₂, F₃, F₄] ⟨Ψ, hΨ⟩ =
      genAnnihilOp J F₁ ⟨genAnnihilOp J F₂ ⟨genAnnihilOp J F₃
        ⟨genAnnihilOp J F₄ ⟨Ψ, numberOpPowDomain_le_numberOpSqrt (by omega) hΨ⟩,
          numberOpPowDomain_le_numberOpSqrt (by omega)
            (genAnnihilOp_mem_numberOpPowDomain 3 J F₄ hΨ)⟩,
        numberOpPowDomain_le_numberOpSqrt (by omega)
          (genAnnihilOp_mem_numberOpPowDomain 2 J F₃
            (genAnnihilOp_mem_numberOpPowDomain 3 J F₄ hΨ))⟩,
        numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸
          genAnnihilOp_mem_numberOpPowDomain 1 J F₂
            (genAnnihilOp_mem_numberOpPowDomain 2 J F₃
              (genAnnihilOp_mem_numberOpPowDomain 3 J F₄ hΨ))⟩ := by
  rw [genAnnihilProd_succ]; refine genAnnihilOp_congr_arg J rfl _ _ ?_
  rw [genAnnihilProd_succ]; refine genAnnihilOp_congr_arg J rfl _ _ ?_
  rw [genAnnihilProd_succ]; refine genAnnihilOp_congr_arg J rfl _ _ ?_
  rw [genAnnihilProd_succ]; refine genAnnihilOp_congr_arg J rfl _ _ ?_
  exact genAnnihilProd_zero J _ _

/-- **3-point Bogoliubov–vacuum expectation** vanishes. -/
theorem inner_bogoliubovUnitary_symm_vacuum_genAnnihilOp_three {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (F₁ F₂ F₃ : WithLp 2 (H × H)) :
    ⟪(bogoliubovUnitary B).symm (vacuum : SymFock H),
      genAnnihilOp J F₁ ⟨genAnnihilOp J F₂ ⟨genAnnihilOp J F₃ ⟨(bogoliubovUnitary B).symm vacuum,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B vacuum_mem_numberOpSqrt_domain⟩,
        numberOpPowDomain_le_numberOpSqrt (by omega)
          (genAnnihilOp_mem_numberOpPowDomain 2 J F₃
            (bogoliubovUnitary_symm_mem_numberOpPowDomain 3 B (vacuum_mem_numberOpPowDomain 3)))⟩,
        numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸
          genAnnihilOp_mem_numberOpPowDomain 1 J F₂
            (genAnnihilOp_mem_numberOpPowDomain 2 J F₃
              (bogoliubovUnitary_symm_mem_numberOpPowDomain 3 B
                (vacuum_mem_numberOpPowDomain 3)))⟩⟫_ℂ = 0 := by
  have h1 := inner_bogoliubovUnitary_symm_vacuum_genAnnihilProd_odd B 1 ![F₁, F₂, F₃]
  refine Eq.trans ?_ h1
  congr 1; symm
  exact genAnnihilProd_three_eq J F₁ F₂ F₃
    (bogoliubovUnitary_symm_mem_numberOpPowDomain 3 B (vacuum_mem_numberOpPowDomain 3))

/-- **4-point Bogoliubov–vacuum Wick identity**. -/
theorem inner_bogoliubovUnitary_symm_vacuum_genAnnihilOp_four {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (F₁ F₂ F₃ F₄ : WithLp 2 (H × H)) :
    ⟪(bogoliubovUnitary B).symm (vacuum : SymFock H),
      genAnnihilOp J F₁ ⟨genAnnihilOp J F₂ ⟨genAnnihilOp J F₃
        ⟨genAnnihilOp J F₄ ⟨(bogoliubovUnitary B).symm vacuum,
          bogoliubovUnitary_symm_mem_numberOpSqrt_domain B vacuum_mem_numberOpSqrt_domain⟩,
          numberOpPowDomain_le_numberOpSqrt (by omega)
            (genAnnihilOp_mem_numberOpPowDomain 3 J F₄
              (bogoliubovUnitary_symm_mem_numberOpPowDomain 4 B
                (vacuum_mem_numberOpPowDomain 4)))⟩,
        numberOpPowDomain_le_numberOpSqrt (by omega)
          (genAnnihilOp_mem_numberOpPowDomain 2 J F₃
            (genAnnihilOp_mem_numberOpPowDomain 3 J F₄
              (bogoliubovUnitary_symm_mem_numberOpPowDomain 4 B
                (vacuum_mem_numberOpPowDomain 4))))⟩,
        numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸
          genAnnihilOp_mem_numberOpPowDomain 1 J F₂
            (genAnnihilOp_mem_numberOpPowDomain 2 J F₃
              (genAnnihilOp_mem_numberOpPowDomain 3 J F₄
                (bogoliubovUnitary_symm_mem_numberOpPowDomain 4 B
                  (vacuum_mem_numberOpPowDomain 4))))⟩⟫_ℂ =
      bogoliubovVacuumPair B F₁ F₂ * bogoliubovVacuumPair B F₃ F₄ +
        bogoliubovVacuumPair B F₁ F₃ * bogoliubovVacuumPair B F₂ F₄ +
        bogoliubovVacuumPair B F₁ F₄ * bogoliubovVacuumPair B F₂ F₃ := by
  let U := bogoliubovUnitary B
  let F : Fin 4 → WithLp 2 (H × H) := ![F₁, F₂, F₃, F₄]
  have h4 := genAnnihilProd_four_eq J F₁ F₂ F₃ F₄
    (bogoliubovUnitary_symm_mem_numberOpPowDomain 4 B (vacuum_mem_numberOpPowDomain 4))
  have hB : (fun i ↦ B.toBlockOp (F i)) =
      ![B.toBlockOp F₁, B.toBlockOp F₂, B.toBlockOp F₃, B.toBlockOp F₄] := by
    ext i; fin_cases i <;> rfl
  have hB_prod : genAnnihilProd J 4 (fun i ↦ B.toBlockOp (F i))
        ⟨vacuum, vacuum_mem_numberOpPowDomain 4⟩ =
      genAnnihilProd J 4 ![B.toBlockOp F₁, B.toBlockOp F₂, B.toBlockOp F₃, B.toBlockOp F₄]
        ⟨vacuum, vacuum_mem_numberOpPowDomain 4⟩ := by
    congr 1
  calc ⟪U.symm (vacuum : SymFock H), _⟫_ℂ
      = ⟪U.symm (vacuum : SymFock H), genAnnihilProd J 4 F _⟫_ℂ := by congr 1; exact h4.symm
    _ = ⟪U (U.symm (vacuum : SymFock H)), U (genAnnihilProd J 4 F _)⟫_ℂ :=
        (U.inner_map_map _ _).symm
    _ = ⟪(vacuum : SymFock H),
          genAnnihilProd J 4 (fun i ↦ B.toBlockOp (F i))
            ⟨vacuum, vacuum_mem_numberOpPowDomain 4⟩⟫_ℂ := by
        rw [U.apply_symm_apply, bogoliubovUnitary_symm_genAnnihilProd_vacuum]
    _ = ⟪(vacuum : SymFock H), genAnnihilOp J (B.toBlockOp F₁)
          ⟨genAnnihilOp J (B.toBlockOp F₂) ⟨genAnnihilOp J (B.toBlockOp F₃)
            ⟨genAnnihilOp J (B.toBlockOp F₄) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩,
              numberOpPowDomain_le_numberOpSqrt (by omega)
                (genAnnihilOp_mem_numberOpPowDomain 3 J (B.toBlockOp F₄)
                  (vacuum_mem_numberOpPowDomain 4))⟩,
            numberOpPowDomain_le_numberOpSqrt (by omega)
              (genAnnihilOp_mem_numberOpPowDomain 2 J (B.toBlockOp F₃)
                (genAnnihilOp_mem_numberOpPowDomain 3 J (B.toBlockOp F₄)
                  (vacuum_mem_numberOpPowDomain 4)))⟩,
          numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸
            genAnnihilOp_mem_numberOpPowDomain 1 J (B.toBlockOp F₂)
              (genAnnihilOp_mem_numberOpPowDomain 2 J (B.toBlockOp F₃)
                (genAnnihilOp_mem_numberOpPowDomain 3 J (B.toBlockOp F₄)
                  (vacuum_mem_numberOpPowDomain 4)))⟩⟫_ℂ := by
        congr 1
        exact hB_prod.trans (genAnnihilProd_four_eq J (B.toBlockOp F₁) (B.toBlockOp F₂)
          (B.toBlockOp F₃) (B.toBlockOp F₄) (vacuum_mem_numberOpPowDomain 4))
    _ = _ := inner_vacuum_genAnnihilOp_four J _ _ _ _

/-- Concrete Bogoliubov-vacuum Wick witness on `H = ℂ` with $V = 1$, $U = \sqrt{2}$, $F = (1, 0)$:
`bogoliubovVacuumPair B F F = √2`. -/
theorem bogoliubovWick_complex_witness :
    let B := BogoliubovMap.ofPosComm complexConjEquiv isConjugation_complexConjEquiv
      (1 : ℂ →L[ℂ] ℂ) isHilbertSchmidt_id_complex zero_le_one
      isConjugation_complexConjEquiv.conjOp_one
    let F : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))
    bogoliubovVacuumPair B F F = ((Real.sqrt 2 : ℝ) : ℂ) ∧
      ⟪(bogoliubovUnitary B).symm (vacuum : SymFock ℂ),
        genAnnihilOp complexConjEquiv F ⟨genAnnihilOp complexConjEquiv F
          ⟨(bogoliubovUnitary B).symm vacuum,
            bogoliubovUnitary_symm_mem_numberOpSqrt_domain B vacuum_mem_numberOpSqrt_domain⟩,
          genAnnihilOp_mem_numberOpSqrt_domain complexConjEquiv F
            (bogoliubovUnitary_symm_mem_numberOp_domain B vacuum_mem_numberOp_domain)⟩⟫_ℂ =
        ((Real.sqrt 2 : ℝ) : ℂ) := by
  intro B F
  have hpair : bogoliubovVacuumPair B F F = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [bogoliubovVacuumPair_eq_inner]
    have hU : B.U (1 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      have h2 : (1 : ℂ →L[ℂ] ℂ) + (1 : ℂ →L[ℂ] ℂ) ∘L (1 : ℂ →L[ℂ] ℂ) =
          ((2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
        ext; simp; norm_num
      have hsq : CFC.sqrt ((1 : ℂ →L[ℂ] ℂ) + (1 : ℂ →L[ℂ] ℂ) ∘L (1 : ℂ →L[ℂ] ℂ)) =
          ((Real.sqrt 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
        have ha : (0 : ℂ →L[ℂ] ℂ) ≤
            (1 : ℂ →L[ℂ] ℂ) + (1 : ℂ →L[ℂ] ℂ) ∘L (1 : ℂ →L[ℂ] ℂ) := by
          rw [h2]
          exact show (0 : ℂ →L[ℂ] ℂ) ≤ (2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) from
            smul_nonneg (by positivity) zero_le_one
        have hb : (0 : ℂ →L[ℂ] ℂ) ≤ ((Real.sqrt 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) :=
          show (0 : ℂ →L[ℂ] ℂ) ≤ (Real.sqrt 2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) from
            smul_nonneg (Real.sqrt_nonneg 2) zero_le_one
        refine (CFC.sqrt_eq_iff _ _ ha hb).mpr ?_
        ext; simp; norm_cast; simp
      rw [BogoliubovMap.ofPosComm_U, hsq]
      simp [Algebra.smul_def]
    have hU_adj : B.U† = B.U := by
      rw [BogoliubovMap.ofPosComm_U]
      exact (CFC.sqrt_nonneg _).isSelfAdjoint.adjoint_eq
    have hV : B.V = (1 : ℂ →L[ℂ] ℂ) :=
      BogoliubovMap.ofPosComm_V (H := ℂ) (J := complexConjEquiv)
        (hJ := isConjugation_complexConjEquiv) (1 : ℂ →L[ℂ] ℂ) _ _ _
    simp [F, hV, hU_adj, hU]
  exact ⟨hpair, (inner_bogoliubovUnitary_symm_vacuum_genAnnihilOp_two B F F).trans hpair⟩

end BogoliubovWick

end SymmetricFock

end
