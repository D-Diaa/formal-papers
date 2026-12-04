/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Billiard.AnisotropicTransfer.CurvePairing

/-!
# Anisotropic Banach Seminorms and Branch Transfer Estimates for Dispersing Billiards

This module formalizes weak, strong-stable, strong-unstable, and combined anisotropic Banach
pairing sets and seminorms (in both positive-temperature polynomial and zero-temperature logarithmic
regimes) on families of stable curve graphs, their nonnegativity, scalar homogeneity, rescaling
and weak-versus-strong dominance bounds, basepoint pullback splitting, and weak and strong-stable
branch transfer operator inequalities on
`PaperLib.Dynamics.Billiard.AnisotropicTransfer.CurvePairing`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.weakPairingSet`, `PaperLib.Dynamics.weakSeminorm`,
  `PaperLib.Dynamics.strongStablePosPairingSet`, `PaperLib.Dynamics.strongStablePosSeminorm`,
  `PaperLib.Dynamics.strongStableZeroPairingSet`, `PaperLib.Dynamics.strongStableZeroSeminorm`,
  `PaperLib.Dynamics.strongUnstablePosPairingSet`, `PaperLib.Dynamics.strongUnstablePosSeminorm`,
  `PaperLib.Dynamics.strongUnstableZeroPairingSet`, `PaperLib.Dynamics.strongUnstableZeroSeminorm`,
  `PaperLib.Dynamics.anisotropicPosSeminorm`, `PaperLib.Dynamics.anisotropicZeroSeminorm`:
  anisotropic Banach pairing sets and seminorms on families of stable curve graphs.

## Main results

- `PaperLib.Dynamics.weakSeminorm_nonneg`, `PaperLib.Dynamics.strongStablePosSeminorm_nonneg`,
  `PaperLib.Dynamics.strongStableZeroSeminorm_nonneg`,
  `PaperLib.Dynamics.strongUnstablePosSeminorm_nonneg`,
  `PaperLib.Dynamics.strongUnstableZeroSeminorm_nonneg`,
  `PaperLib.Dynamics.anisotropicPosSeminorm_nonneg`,
  `PaperLib.Dynamics.anisotropicZeroSeminorm_nonneg`: nonnegativity of all anisotropic seminorms.
- `PaperLib.Dynamics.weakSeminorm_zero`, `PaperLib.Dynamics.weakSeminorm_const_mul`,
  `PaperLib.Dynamics.strongStablePosSeminorm_const_mul`,
  `PaperLib.Dynamics.strongStableZeroSeminorm_const_mul`,
  `PaperLib.Dynamics.strongUnstablePosSeminorm_const_mul`,
  `PaperLib.Dynamics.strongUnstableZeroSeminorm_const_mul`,
  `PaperLib.Dynamics.anisotropicPosSeminorm_const_mul`,
  `PaperLib.Dynamics.anisotropicZeroSeminorm_const_mul`: vanishing at $0$ and scalar homogeneity.
- `PaperLib.Dynamics.abs_curvePairing_le_weakSeminorm`,
  `PaperLib.Dynamics.abs_curvePairing_le_strongStablePosSeminorm`,
  `PaperLib.Dynamics.weakSeminorm_le_strongStablePosSeminorm`,
  `PaperLib.Dynamics.weakSeminorm_branchTransferOp_le`,
  `PaperLib.Dynamics.abs_curvePairing_pulledBackTestFn_le`,
  `PaperLib.Dynamics.strongStablePosSeminorm_branchTransferOp_le`: rescaling bounds, weak-vs-strong
  dominance, basepoint pullback splitting, and branch transfer operator inequalities.

## References

* M. F. Demers and H.-K. Zhang, *Spectral analysis of the transfer operator for the Lorentz gas*,
  J. Mod. Dyn. 5 (2011), no. 4, 665–709, doi:10.3934/jmd.2011.5.665.
* M. F. Demers and H.-K. Zhang, *Spectral analysis of hyperbolic systems with singularities*,
  Nonlinearity 27 (2014), no. 3, 379–433, doi:10.1088/0951-7715/27/3/379.
* V. Baladi, M. F. Demers, and C. Liverani, *Exponential decay of correlations for finite horizon
  Sinai billiard flows*, Invent. Math. 211 (2018), no. 1, 39–177, doi:10.1007/s00222-017-0745-1.
* N. Chernov and R. Markarian, *Chaotic Billiards*, Math. Surveys Monogr. 127, Amer. Math. Soc.,
  2006, doi:10.1090/surv/127.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge Univ. Press, 1995, doi:10.1017/cbo9780511809187.

## Tags

dispersing billiards, anisotropic Banach space, transfer operator, seminorm
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Anisotropic Banach pairing sets and seminorms -/

section AnisotropicSeminorms

/-- Pairing set for the weak seminorm $|f|_w$. -/
@[expose] def weakPairingSet (𝒲 : Set StableCurve) (α : ℝ) (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ W ∈ 𝒲, ∃ ψ : ℝ → ℝ, IsAdmissibleTestFn α W ψ ∧ v = |curvePairing W f ψ|}

/-- Definitional set formula for `PaperLib.Dynamics.weakPairingSet`. -/
lemma weakPairingSet_def (𝒲 : Set StableCurve) (α : ℝ) (f : ℝ × ℝ → ℝ) :
    weakPairingSet 𝒲 α f =
      {v : ℝ | ∃ W ∈ 𝒲, ∃ ψ : ℝ → ℝ, IsAdmissibleTestFn α W ψ ∧ v = |curvePairing W f ψ|} := rfl

/-- Weak anisotropic seminorm $|f|_w$. -/
@[expose] noncomputable def weakSeminorm (𝒲 : Set StableCurve) (α : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (weakPairingSet 𝒲 α f)

/-- Definitional supremum formula for `PaperLib.Dynamics.weakSeminorm`. -/
lemma weakSeminorm_def (𝒲 : Set StableCurve) (α : ℝ) (f : ℝ × ℝ → ℝ) :
    weakSeminorm 𝒲 α f = sSup (weakPairingSet 𝒲 α f) := rfl

/-- Pairing set for the positive-temperature strong stable seminorm $\|f\|_s^{(+)}$. -/
@[expose] def strongStablePosPairingSet (𝒲 : Set StableCurve) (β p : ℝ)
    (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ W ∈ 𝒲, ∃ ψ : ℝ → ℝ, IsAdmissibleTestFn β W ψ ∧
    v = (curveLenWeightPos p |W.b - W.a|)⁻¹ * |curvePairing W f ψ|}

/-- Definitional set formula for `PaperLib.Dynamics.strongStablePosPairingSet`. -/
lemma strongStablePosPairingSet_def (𝒲 : Set StableCurve) (β p : ℝ) (f : ℝ × ℝ → ℝ) :
    strongStablePosPairingSet 𝒲 β p f =
      {v : ℝ | ∃ W ∈ 𝒲, ∃ ψ : ℝ → ℝ, IsAdmissibleTestFn β W ψ ∧
        v = (curveLenWeightPos p |W.b - W.a|)⁻¹ * |curvePairing W f ψ|} := rfl

/-- Positive-temperature strong stable seminorm $\|f\|_s^{(+)}$. -/
@[expose] noncomputable def strongStablePosSeminorm (𝒲 : Set StableCurve) (β p : ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (strongStablePosPairingSet 𝒲 β p f)

/-- Definitional supremum formula for `PaperLib.Dynamics.strongStablePosSeminorm`. -/
lemma strongStablePosSeminorm_def (𝒲 : Set StableCurve) (β p : ℝ) (f : ℝ × ℝ → ℝ) :
    strongStablePosSeminorm 𝒲 β p f = sSup (strongStablePosPairingSet 𝒲 β p f) := rfl

/-- Pairing set for the zero-temperature strong stable seminorm $\|f\|_s^{(0)}$. -/
@[expose] def strongStableZeroPairingSet (𝒲 : Set StableCurve) (β γ : ℝ)
    (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ W ∈ 𝒲, ∃ ψ : ℝ → ℝ, IsAdmissibleTestFn β W ψ ∧
    v = (curveLenWeightZero γ |W.b - W.a|)⁻¹ * |curvePairing W f ψ|}

/-- Definitional set formula for `PaperLib.Dynamics.strongStableZeroPairingSet`. -/
lemma strongStableZeroPairingSet_def (𝒲 : Set StableCurve) (β γ : ℝ) (f : ℝ × ℝ → ℝ) :
    strongStableZeroPairingSet 𝒲 β γ f =
      {v : ℝ | ∃ W ∈ 𝒲, ∃ ψ : ℝ → ℝ, IsAdmissibleTestFn β W ψ ∧
        v = (curveLenWeightZero γ |W.b - W.a|)⁻¹ * |curvePairing W f ψ|} := rfl

/-- Zero-temperature strong stable seminorm $\|f\|_s^{(0)}$. -/
@[expose] noncomputable def strongStableZeroSeminorm (𝒲 : Set StableCurve) (β γ : ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (strongStableZeroPairingSet 𝒲 β γ f)

/-- Definitional supremum formula for `PaperLib.Dynamics.strongStableZeroSeminorm`. -/
lemma strongStableZeroSeminorm_def (𝒲 : Set StableCurve) (β γ : ℝ) (f : ℝ × ℝ → ℝ) :
    strongStableZeroSeminorm 𝒲 β γ f = sSup (strongStableZeroPairingSet 𝒲 β γ f) := rfl

/-- Pairing set for the positive-temperature strong unstable seminorm $\|f\|_u^{(+)}$. -/
@[expose] def strongUnstablePosPairingSet (𝒲 : Set StableCurve) (α γ : ℝ)
    (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ W₁ ∈ 𝒲, ∃ W₂ ∈ 𝒲, 0 < stableCurveDist W₁ W₂ ∧
    ∃ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ ∧
      v = unstableModulusPos γ (stableCurveDist W₁ W₂) *
        |curvePairing W₁ f ψ₁ - curvePairing W₂ f ψ₂|}

/-- Definitional set formula for `PaperLib.Dynamics.strongUnstablePosPairingSet`. -/
lemma strongUnstablePosPairingSet_def (𝒲 : Set StableCurve) (α γ : ℝ) (f : ℝ × ℝ → ℝ) :
    strongUnstablePosPairingSet 𝒲 α γ f =
      {v : ℝ | ∃ W₁ ∈ 𝒲, ∃ W₂ ∈ 𝒲, 0 < stableCurveDist W₁ W₂ ∧
        ∃ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ ∧
          v = unstableModulusPos γ (stableCurveDist W₁ W₂) *
            |curvePairing W₁ f ψ₁ - curvePairing W₂ f ψ₂|} := rfl

/-- Positive-temperature strong unstable seminorm $\|f\|_u^{(+)}$. -/
@[expose] noncomputable def strongUnstablePosSeminorm (𝒲 : Set StableCurve) (α γ : ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (strongUnstablePosPairingSet 𝒲 α γ f)

/-- Definitional supremum formula for `PaperLib.Dynamics.strongUnstablePosSeminorm`. -/
lemma strongUnstablePosSeminorm_def (𝒲 : Set StableCurve) (α γ : ℝ) (f : ℝ × ℝ → ℝ) :
    strongUnstablePosSeminorm 𝒲 α γ f = sSup (strongUnstablePosPairingSet 𝒲 α γ f) := rfl

/-- Pairing set for the zero-temperature strong unstable seminorm $\|f\|_u^{(0)}$. -/
@[expose] def strongUnstableZeroPairingSet (𝒲 : Set StableCurve) (α ς : ℝ)
    (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ W₁ ∈ 𝒲, ∃ W₂ ∈ 𝒲, 0 < stableCurveDist W₁ W₂ ∧
    ∃ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ ∧
      v = unstableModulusZero ς (stableCurveDist W₁ W₂) *
        |curvePairing W₁ f ψ₁ - curvePairing W₂ f ψ₂|}

/-- Definitional set formula for `PaperLib.Dynamics.strongUnstableZeroPairingSet`. -/
lemma strongUnstableZeroPairingSet_def (𝒲 : Set StableCurve) (α ς : ℝ) (f : ℝ × ℝ → ℝ) :
    strongUnstableZeroPairingSet 𝒲 α ς f =
      {v : ℝ | ∃ W₁ ∈ 𝒲, ∃ W₂ ∈ 𝒲, 0 < stableCurveDist W₁ W₂ ∧
        ∃ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ ∧
          v = unstableModulusZero ς (stableCurveDist W₁ W₂) *
            |curvePairing W₁ f ψ₁ - curvePairing W₂ f ψ₂|} := rfl

/-- Zero-temperature strong unstable seminorm $\|f\|_u^{(0)}$. -/
@[expose] noncomputable def strongUnstableZeroSeminorm (𝒲 : Set StableCurve) (α ς : ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (strongUnstableZeroPairingSet 𝒲 α ς f)

/-- Definitional supremum formula for `PaperLib.Dynamics.strongUnstableZeroSeminorm`. -/
lemma strongUnstableZeroSeminorm_def (𝒲 : Set StableCurve) (α ς : ℝ) (f : ℝ × ℝ → ℝ) :
    strongUnstableZeroSeminorm 𝒲 α ς f = sSup (strongUnstableZeroPairingSet 𝒲 α ς f) := rfl

/-- Combined positive-temperature anisotropic Banach seminorm
$\|f\|_{\mathcal{B}}^{(+)} = \|f\|_s^{(+)} + c_u \|f\|_u^{(+)}$. -/
@[expose] noncomputable def anisotropicPosSeminorm (𝒲 : Set StableCurve) (α β p γ cu : ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ :=
  strongStablePosSeminorm 𝒲 β p f + cu * strongUnstablePosSeminorm 𝒲 α γ f

/-- Definitional sum formula for `PaperLib.Dynamics.anisotropicPosSeminorm`. -/
lemma anisotropicPosSeminorm_def (𝒲 : Set StableCurve) (α β p γ cu : ℝ) (f : ℝ × ℝ → ℝ) :
    anisotropicPosSeminorm 𝒲 α β p γ cu f =
      strongStablePosSeminorm 𝒲 β p f + cu * strongUnstablePosSeminorm 𝒲 α γ f := rfl

/-- Combined zero-temperature anisotropic Banach seminorm
$\|f\|_{\mathcal{B}}^{(0)} = \|f\|_s^{(0)} + \|f\|_u^{(0)}$. -/
@[expose] noncomputable def anisotropicZeroSeminorm (𝒲 : Set StableCurve) (α β γ ς : ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ :=
  strongStableZeroSeminorm 𝒲 β γ f + strongUnstableZeroSeminorm 𝒲 α ς f

/-- Definitional sum formula for `PaperLib.Dynamics.anisotropicZeroSeminorm`. -/
lemma anisotropicZeroSeminorm_def (𝒲 : Set StableCurve) (α β γ ς : ℝ) (f : ℝ × ℝ → ℝ) :
    anisotropicZeroSeminorm 𝒲 α β γ ς f =
      strongStableZeroSeminorm 𝒲 β γ f + strongUnstableZeroSeminorm 𝒲 α ς f := rfl

private lemma sSup_eq_zero_of_subset_zero {S : Set ℝ} (hS : S ⊆ {0}) : sSup S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Real.sSup_empty
  · exact le_antisymm (csSup_le hne fun x hx ↦ (Set.mem_singleton_iff.mp (hS hx)).le)
      (Real.sSup_nonneg fun x hx ↦ (Set.mem_singleton_iff.mp (hS hx)).ge)

open scoped Pointwise in
private lemma sSup_singleWeighted_const_mul (𝒲 : Set StableCurve) (β : ℝ)
    (wt : StableCurve → ℝ) (c : ℝ) (f : ℝ × ℝ → ℝ) :
    sSup {v : ℝ | ∃ W ∈ 𝒲, ∃ ψ : ℝ → ℝ, IsAdmissibleTestFn β W ψ ∧
        v = wt W * |curvePairing W (fun x ↦ c * f x) ψ|} =
      |c| * sSup {v : ℝ | ∃ W ∈ 𝒲, ∃ ψ : ℝ → ℝ, IsAdmissibleTestFn β W ψ ∧
        v = wt W * |curvePairing W f ψ|} := by
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨W, hW, ψ, hψ, rfl⟩
    exact ⟨_, ⟨W, hW, ψ, hψ, rfl⟩, by rw [curvePairing_const_mul_left, abs_mul]; ring⟩
  · rintro ⟨_, ⟨W, hW, ψ, hψ, rfl⟩, rfl⟩
    exact ⟨W, hW, ψ, hψ, by rw [curvePairing_const_mul_left, abs_mul]; ring⟩

open scoped Pointwise in
private lemma sSup_pairWeighted_const_mul (𝒲 : Set StableCurve) (α : ℝ)
    (md : ℝ → ℝ) (c : ℝ) (f : ℝ × ℝ → ℝ) :
    sSup {v : ℝ | ∃ W₁ ∈ 𝒲, ∃ W₂ ∈ 𝒲, 0 < stableCurveDist W₁ W₂ ∧
        ∃ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ ∧
          v = md (stableCurveDist W₁ W₂) *
            |curvePairing W₁ (fun x ↦ c * f x) ψ₁ - curvePairing W₂ (fun x ↦ c * f x) ψ₂|} =
      |c| * sSup {v : ℝ | ∃ W₁ ∈ 𝒲, ∃ W₂ ∈ 𝒲, 0 < stableCurveDist W₁ W₂ ∧
        ∃ ψ₁ ψ₂ : ℝ → ℝ, IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ ∧
          v = md (stableCurveDist W₁ W₂) * |curvePairing W₁ f ψ₁ - curvePairing W₂ f ψ₂|} := by
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨W₁, hW₁, W₂, hW₂, hd, ψ₁, ψ₂, hpair, rfl⟩
    refine ⟨_, ⟨W₁, hW₁, W₂, hW₂, hd, ψ₁, ψ₂, hpair, rfl⟩, ?_⟩
    rw [curvePairing_const_mul_left, curvePairing_const_mul_left, ← mul_sub, abs_mul]; ring
  · rintro ⟨_, ⟨W₁, hW₁, W₂, hW₂, hd, ψ₁, ψ₂, hpair, rfl⟩, rfl⟩
    refine ⟨W₁, hW₁, W₂, hW₂, hd, ψ₁, ψ₂, hpair, ?_⟩
    rw [curvePairing_const_mul_left, curvePairing_const_mul_left, ← mul_sub, abs_mul]; ring

/-- Nonnegativity of `PaperLib.Dynamics.weakSeminorm`. -/
theorem weakSeminorm_nonneg (𝒲 : Set StableCurve) (α : ℝ) (f : ℝ × ℝ → ℝ) :
    0 ≤ weakSeminorm 𝒲 α f :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Nonnegativity of `PaperLib.Dynamics.strongStablePosSeminorm`. -/
theorem strongStablePosSeminorm_nonneg (𝒲 : Set StableCurve) (β p : ℝ) (f : ℝ × ℝ → ℝ) :
    0 ≤ strongStablePosSeminorm 𝒲 β p f :=
  Real.sSup_nonneg fun _ ⟨W, _, _, _, h⟩ ↦ h ▸ mul_nonneg
    (inv_nonneg.mpr (curveLenWeightPos_def p |W.b - W.a| ▸ Real.rpow_nonneg (abs_nonneg _) _))
    (abs_nonneg _)

/-- Nonnegativity of `PaperLib.Dynamics.strongStableZeroSeminorm`. -/
theorem strongStableZeroSeminorm_nonneg (𝒲 : Set StableCurve) (β γ : ℝ) (f : ℝ × ℝ → ℝ) :
    0 ≤ strongStableZeroSeminorm 𝒲 β γ f :=
  Real.sSup_nonneg fun _ ⟨W, _, _, _, h⟩ ↦ h ▸ mul_nonneg
    (inv_nonneg.mpr (curveLenWeightZero_def γ |W.b - W.a| ▸ Real.rpow_nonneg (abs_nonneg _) _))
    (abs_nonneg _)

/-- Nonnegativity of `PaperLib.Dynamics.strongUnstablePosSeminorm`. -/
theorem strongUnstablePosSeminorm_nonneg (𝒲 : Set StableCurve) (α γ : ℝ) (f : ℝ × ℝ → ℝ) :
    0 ≤ strongUnstablePosSeminorm 𝒲 α γ f :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hd, _, _, _, h⟩ ↦
    h ▸ mul_nonneg (unstableModulusPos_pos γ hd).le (abs_nonneg _)

/-- Nonnegativity of `PaperLib.Dynamics.strongUnstableZeroSeminorm`. -/
theorem strongUnstableZeroSeminorm_nonneg (𝒲 : Set StableCurve) (α ς : ℝ) (f : ℝ × ℝ → ℝ) :
    0 ≤ strongUnstableZeroSeminorm 𝒲 α ς f :=
  Real.sSup_nonneg fun _ ⟨W₁, _, W₂, _, _, _, _, _, h⟩ ↦
    h ▸ mul_nonneg (unstableModulusZero_nonneg ς (stableCurveDist W₁ W₂)) (abs_nonneg _)

/-- Nonnegativity of `PaperLib.Dynamics.anisotropicPosSeminorm` when $c_u \ge 0$. -/
theorem anisotropicPosSeminorm_nonneg (𝒲 : Set StableCurve) (α β p γ : ℝ) {cu : ℝ}
    (hcu : 0 ≤ cu) (f : ℝ × ℝ → ℝ) : 0 ≤ anisotropicPosSeminorm 𝒲 α β p γ cu f :=
  add_nonneg (strongStablePosSeminorm_nonneg 𝒲 β p f)
    (mul_nonneg hcu (strongUnstablePosSeminorm_nonneg 𝒲 α γ f))

/-- Nonnegativity of `PaperLib.Dynamics.anisotropicZeroSeminorm`. -/
theorem anisotropicZeroSeminorm_nonneg (𝒲 : Set StableCurve) (α β γ ς : ℝ) (f : ℝ × ℝ → ℝ) :
    0 ≤ anisotropicZeroSeminorm 𝒲 α β γ ς f :=
  add_nonneg (strongStableZeroSeminorm_nonneg 𝒲 β γ f)
    (strongUnstableZeroSeminorm_nonneg 𝒲 α ς f)

/-- Vanishing $|0|_w = 0$ of the weak seminorm on the zero observable. -/
@[simp, grind =]
theorem weakSeminorm_zero (𝒲 : Set StableCurve) (α : ℝ) : weakSeminorm 𝒲 α 0 = 0 :=
  sSup_eq_zero_of_subset_zero fun _ ⟨_, _, _, _, h⟩ ↦ by simp [h]

/-- Scalar homogeneity $|c f|_w = |c|\,|f|_w$. -/
theorem weakSeminorm_const_mul (𝒲 : Set StableCurve) (α c : ℝ) (f : ℝ × ℝ → ℝ) :
    weakSeminorm 𝒲 α (fun x ↦ c * f x) = |c| * weakSeminorm 𝒲 α f := by
  simpa only [weakSeminorm_def, weakPairingSet_def, one_mul] using
    sSup_singleWeighted_const_mul 𝒲 α (fun _ ↦ 1) c f

/-- Scalar homogeneity $\|c f\|_s^{(+)} = |c|\,\|f\|_s^{(+)}$. -/
theorem strongStablePosSeminorm_const_mul (𝒲 : Set StableCurve) (β p c : ℝ) (f : ℝ × ℝ → ℝ) :
    strongStablePosSeminorm 𝒲 β p (fun x ↦ c * f x) = |c| * strongStablePosSeminorm 𝒲 β p f :=
  sSup_singleWeighted_const_mul 𝒲 β (fun W ↦ (curveLenWeightPos p |W.b - W.a|)⁻¹) c f

/-- Scalar homogeneity $\|c f\|_s^{(0)} = |c|\,\|f\|_s^{(0)}$. -/
theorem strongStableZeroSeminorm_const_mul (𝒲 : Set StableCurve) (β γ c : ℝ) (f : ℝ × ℝ → ℝ) :
    strongStableZeroSeminorm 𝒲 β γ (fun x ↦ c * f x) = |c| * strongStableZeroSeminorm 𝒲 β γ f :=
  sSup_singleWeighted_const_mul 𝒲 β (fun W ↦ (curveLenWeightZero γ |W.b - W.a|)⁻¹) c f

/-- Scalar homogeneity $\|c f\|_u^{(+)} = |c|\,\|f\|_u^{(+)}$. -/
theorem strongUnstablePosSeminorm_const_mul (𝒲 : Set StableCurve) (α γ c : ℝ) (f : ℝ × ℝ → ℝ) :
    strongUnstablePosSeminorm 𝒲 α γ (fun x ↦ c * f x) = |c| * strongUnstablePosSeminorm 𝒲 α γ f :=
  sSup_pairWeighted_const_mul 𝒲 α (unstableModulusPos γ) c f

/-- Scalar homogeneity $\|c f\|_u^{(0)} = |c|\,\|f\|_u^{(0)}$. -/
theorem strongUnstableZeroSeminorm_const_mul (𝒲 : Set StableCurve) (α ς c : ℝ) (f : ℝ × ℝ → ℝ) :
    strongUnstableZeroSeminorm 𝒲 α ς (fun x ↦ c * f x) =
      |c| * strongUnstableZeroSeminorm 𝒲 α ς f :=
  sSup_pairWeighted_const_mul 𝒲 α (unstableModulusZero ς) c f

/-- Scalar homogeneity $\|c f\|_{\mathcal{B}}^{(+)} = |c|\,\|f\|_{\mathcal{B}}^{(+)}$. -/
theorem anisotropicPosSeminorm_const_mul (𝒲 : Set StableCurve) (α β p γ cu c : ℝ)
    (f : ℝ × ℝ → ℝ) :
    anisotropicPosSeminorm 𝒲 α β p γ cu (fun x ↦ c * f x) =
      |c| * anisotropicPosSeminorm 𝒲 α β p γ cu f := by
  rw [anisotropicPosSeminorm_def, anisotropicPosSeminorm_def,
    strongStablePosSeminorm_const_mul, strongUnstablePosSeminorm_const_mul]; ring

/-- Scalar homogeneity $\|c f\|_{\mathcal{B}}^{(0)} = |c|\,\|f\|_{\mathcal{B}}^{(0)}$. -/
theorem anisotropicZeroSeminorm_const_mul (𝒲 : Set StableCurve) (α β γ ς c : ℝ)
    (f : ℝ × ℝ → ℝ) :
    anisotropicZeroSeminorm 𝒲 α β γ ς (fun x ↦ c * f x) =
      |c| * anisotropicZeroSeminorm 𝒲 α β γ ς f := by
  rw [anisotropicZeroSeminorm_def, anisotropicZeroSeminorm_def,
    strongStableZeroSeminorm_const_mul, strongUnstableZeroSeminorm_const_mul]; ring

private lemma curvePairing_eq_zero_of_abs_le_zero {W : StableCurve} (hab : W.a ≤ W.b)
    (f : ℝ × ℝ → ℝ) {ψ : ℝ → ℝ} (hψ : ∀ r ∈ W.interval, |ψ r| ≤ 0) :
    curvePairing W f ψ = 0 := by
  rw [curvePairing_def]
  have hcongr : ∀ r ∈ Set.uIcc W.a W.b,
      f (r, W.profile r) * ψ r * W.arclengthDensity r = 0 := by
    intro r hr
    rw [Set.uIcc_of_le hab, ← StableCurve.interval_eq_Icc] at hr
    have h0 : ψ r = 0 := abs_eq_zero.mp (le_antisymm (hψ r hr) (abs_nonneg _))
    simp [h0]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Rescaling weak bound: if $W \in \mathcal{W}$ ($a_W \le b_W$), the weak pairing set is bounded
above, and continuous $\psi$ on $I_W$ has supremum and $\alpha$-Hölder bounds $\le C$, then
$|\langle f, \psi \rangle_W| \le C |f|_w$. -/
theorem abs_curvePairing_le_weakSeminorm {𝒲 : Set StableCurve} {α C : ℝ} {W : StableCurve}
    {f : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} (hW : W ∈ 𝒲) (hab : W.a ≤ W.b)
    (hbdd : BddAbove (weakPairingSet 𝒲 α f)) (hcont : ContinuousOn ψ W.interval)
    (hsup : ∀ r ∈ W.interval, |ψ r| ≤ C)
    (hhold : ∀ r ∈ W.interval, ∀ s ∈ W.interval, |ψ r - ψ s| ≤ C * |r - s| ^ α) :
    |curvePairing W f ψ| ≤ C * weakSeminorm 𝒲 α f := by
  have ha_mem : W.a ∈ W.interval := (StableCurve.mem_interval_iff W W.a).mpr ⟨le_refl _, hab⟩
  rcases eq_or_lt_of_le ((abs_nonneg _).trans (hsup W.a ha_mem)) with rfl | hC_pos
  · simp [curvePairing_eq_zero_of_abs_le_zero hab f hsup]
  · have hmem : |curvePairing W f (fun r ↦ C⁻¹ * ψ r)| ∈ weakPairingSet 𝒲 α f :=
      ⟨W, hW, _, isAdmissibleTestFn_inv_mul hC_pos hcont hsup hhold, rfl⟩
    have hle : C⁻¹ * |curvePairing W f ψ| ≤ weakSeminorm 𝒲 α f := by
      simpa only [weakSeminorm_def, curvePairing_const_mul_right, abs_mul,
        abs_of_pos (inv_pos.mpr hC_pos)] using le_csSup hbdd hmem
    exact (mul_inv_cancel_left₀ hC_pos.ne' |curvePairing W f ψ|).symm.trans_le
      (mul_le_mul_of_nonneg_left hle hC_pos.le)

/-- Rescaling strong-stable bound: if $W \in \mathcal{W}$ ($a_W < b_W$), the positive-temperature
strong-stable pairing set is bounded above, and continuous $\psi$ on $I_W$ has supremum and
$\beta$-Hölder bounds $\le C$, then
$|\langle f, \psi \rangle_W| \le C |b_W - a_W|^{1 / p} \|f\|_s^{(+)}$. -/
theorem abs_curvePairing_le_strongStablePosSeminorm {𝒲 : Set StableCurve} {β p C : ℝ}
    {W : StableCurve} {f : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} (hW : W ∈ 𝒲) (hab : W.a < W.b)
    (hbdd : BddAbove (strongStablePosPairingSet 𝒲 β p f)) (hcont : ContinuousOn ψ W.interval)
    (hsup : ∀ r ∈ W.interval, |ψ r| ≤ C)
    (hhold : ∀ r ∈ W.interval, ∀ s ∈ W.interval, |ψ r - ψ s| ≤ C * |r - s| ^ β) :
    |curvePairing W f ψ| ≤ C * |W.b - W.a| ^ (1 / p) * strongStablePosSeminorm 𝒲 β p f := by
  have ha_mem : W.a ∈ W.interval := (StableCurve.mem_interval_iff W W.a).mpr ⟨le_refl _, hab.le⟩
  rcases eq_or_lt_of_le ((abs_nonneg _).trans (hsup W.a ha_mem)) with rfl | hC_pos
  · simp [curvePairing_eq_zero_of_abs_le_zero hab.le f hsup]
  · have hmem : (curveLenWeightPos p |W.b - W.a|)⁻¹ *
        |curvePairing W f (fun r ↦ C⁻¹ * ψ r)| ∈ strongStablePosPairingSet 𝒲 β p f :=
      ⟨W, hW, _, isAdmissibleTestFn_inv_mul hC_pos hcont hsup hhold, rfl⟩
    have hw_pos : 0 < |W.b - W.a| ^ (1 / p) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hab.ne')) (1 / p)
    have hle : (|W.b - W.a| ^ (1 / p))⁻¹ * (C⁻¹ * |curvePairing W f ψ|) ≤
        strongStablePosSeminorm 𝒲 β p f := by
      simpa only [strongStablePosSeminorm_def, curveLenWeightPos_def, curvePairing_const_mul_right,
        abs_mul, abs_of_pos (inv_pos.mpr hC_pos)] using le_csSup hbdd hmem
    have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hC_pos hw_pos).le
    calc
      |curvePairing W f ψ| = (C * |W.b - W.a| ^ (1 / p)) *
          ((|W.b - W.a| ^ (1 / p))⁻¹ * (C⁻¹ * |curvePairing W f ψ|)) := by
        have hC_ne : C ≠ 0 := hC_pos.ne'
        have hw_ne : |W.b - W.a| ^ (1 / p) ≠ 0 := hw_pos.ne'
        field_simp
      _ ≤ C * |W.b - W.a| ^ (1 / p) * strongStablePosSeminorm 𝒲 β p f := hmul

/-- Dominance $|f|_w \le \|f\|_s^{(+)}$ when $0 < b_W - a_W \le 1$ across $\mathcal{W}$,
$p > 0$, and $0 < \beta \le \alpha$. -/
theorem weakSeminorm_le_strongStablePosSeminorm {𝒲 : Set StableCurve}
    {α β p : ℝ} (hp : 0 < p) (hβ : 0 < β) (hβα : β ≤ α)
    (hlen : ∀ W ∈ 𝒲, 0 < W.b - W.a ∧ W.b - W.a ≤ 1)
    {f : ℝ × ℝ → ℝ} (hbdd : BddAbove (strongStablePosPairingSet 𝒲 β p f)) :
    weakSeminorm 𝒲 α f ≤ strongStablePosSeminorm 𝒲 β p f := by
  rcases (weakPairingSet 𝒲 α f).eq_empty_or_nonempty with hemp | hne
  · rw [weakSeminorm_def, hemp, Real.sSup_empty]
    exact strongStablePosSeminorm_nonneg 𝒲 β p f
  · refine csSup_le hne ?_
    rintro _ ⟨W, hW, ψ, hψ, rfl⟩
    obtain ⟨hlen0, hlen1⟩ := hlen W hW
    have hadmβ : IsAdmissibleTestFn β W ψ := by
      rw [isAdmissibleTestFn_iff] at hψ ⊢
      refine ⟨hψ.1, hψ.2.1, fun r hr s hs ↦ (hψ.2.2 r hr s hs).trans ?_⟩
      rw [StableCurve.mem_interval_iff] at hr hs
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
        (abs_le.mpr ⟨by linarith, by linarith⟩) hβ.le hβα
    have hw_pos : 0 < curveLenWeightPos p |W.b - W.a| := by
      rw [curveLenWeightPos_def, abs_of_pos hlen0]; exact Real.rpow_pos_of_pos hlen0 _
    have hw_le1 : curveLenWeightPos p |W.b - W.a| ≤ 1 := by
      rw [curveLenWeightPos_def, abs_of_pos hlen0]
      exact Real.rpow_le_one hlen0.le hlen1 (div_nonneg zero_le_one hp.le)
    calc
      |curvePairing W f ψ| = 1 * |curvePairing W f ψ| := (one_mul _).symm
      _ ≤ (curveLenWeightPos p |W.b - W.a|)⁻¹ * |curvePairing W f ψ| :=
        mul_le_mul_of_nonneg_right ((one_le_inv₀ hw_pos).mpr hw_le1) (abs_nonneg _)
      _ ≤ strongStablePosSeminorm 𝒲 β p f := le_csSup hbdd ⟨W, hW, ψ, hadmβ, rfl⟩

/-- Weak transfer-operator bound $|\mathcal{L}_t f|_w \le C_w |f|_w$ from branch pullback Hölder
weights summing to at most $C_w$. -/
theorem weakSeminorm_branchTransferOp_le {ι : Type*} (I : Finset ι)
    {𝒲 : Set StableCurve} {α t Cw : ℝ} (hCw : 0 ≤ Cw)
    {Wpre : StableCurve → ι → StableCurve}
    {Tinv : ι → ℝ × ℝ → ℝ × ℝ} {Js : ι → ℝ × ℝ → ℝ}
    {g g' ginv : StableCurve → ι → ℝ → ℝ}
    {ω : StableCurve → (ℝ → ℝ) → ι → ℝ} {f : ℝ × ℝ → ℝ}
    (hbdd : BddAbove (weakPairingSet 𝒲 α f))
    (hWpre : ∀ W ∈ 𝒲, ∀ i ∈ I, Wpre W i ∈ 𝒲)
    (hpb : ∀ W ∈ 𝒲, ∀ i ∈ I,
      IsSmoothCurvePullback W (Wpre W i) (Tinv i) (Js i) (g W i) (g' W i) (ginv W i))
    (hf : ∀ W ∈ 𝒲, ∀ i ∈ I,
      ContinuousOn (fun s ↦ f (s, (Wpre W i).profile s)) (Wpre W i).interval)
    (hsup : ∀ W ∈ 𝒲, ∀ ψ : ℝ → ℝ, IsAdmissibleTestFn α W ψ → ∀ i ∈ I,
      ∀ s ∈ (Wpre W i).interval,
        |pulledBackTestFn W (Wpre W i) (Js i) t (g' W i) (ginv W i) ψ s| ≤ ω W ψ i)
    (hhold : ∀ W ∈ 𝒲, ∀ ψ : ℝ → ℝ, IsAdmissibleTestFn α W ψ → ∀ i ∈ I,
      ∀ s₁ ∈ (Wpre W i).interval, ∀ s₂ ∈ (Wpre W i).interval,
        |pulledBackTestFn W (Wpre W i) (Js i) t (g' W i) (ginv W i) ψ s₁ -
          pulledBackTestFn W (Wpre W i) (Js i) t (g' W i) (ginv W i) ψ s₂| ≤
            ω W ψ i * |s₁ - s₂| ^ α)
    (hsum : ∀ W ∈ 𝒲, ∀ ψ : ℝ → ℝ, IsAdmissibleTestFn α W ψ → (∑ i ∈ I, ω W ψ i) ≤ Cw) :
    weakSeminorm 𝒲 α (branchTransferOp I Tinv Js t f) ≤ Cw * weakSeminorm 𝒲 α f := by
  rcases (weakPairingSet 𝒲 α (branchTransferOp I Tinv Js t f)).eq_empty_or_nonempty with hemp | hne
  · rw [weakSeminorm_def, hemp, Real.sSup_empty]
    exact mul_nonneg hCw (weakSeminorm_nonneg 𝒲 α f)
  · refine csSup_le hne ?_
    rintro _ ⟨W, hW, ψ, hψ, rfl⟩
    have hψ_cont : ContinuousOn ψ W.interval := ((isAdmissibleTestFn_iff α W ψ).mp hψ).1
    rw [curvePairing_branchTransferOp_eq_sum I t (hpb W hW) (hf W hW) hψ_cont]
    calc
      |∑ i ∈ I, curvePairing (Wpre W i) f
          (pulledBackTestFn W (Wpre W i) (Js i) t (g' W i) (ginv W i) ψ)| ≤
        ∑ i ∈ I, |curvePairing (Wpre W i) f
          (pulledBackTestFn W (Wpre W i) (Js i) t (g' W i) (ginv W i) ψ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, ω W ψ i * weakSeminorm 𝒲 α f :=
        Finset.sum_le_sum fun i hi ↦ abs_curvePairing_le_weakSeminorm (hWpre W hW i hi)
          (hpb W hW i hi).2.1.a_lt_b.le hbdd
          (continuousOn_pulledBackTestFn t (hpb W hW i hi) hψ_cont)
          (hsup W hW ψ hψ i hi) (hhold W hW ψ hψ i hi)
      _ = (∑ i ∈ I, ω W ψ i) * weakSeminorm 𝒲 α f := (Finset.sum_mul _ _ _).symm
      _ ≤ Cw * weakSeminorm 𝒲 α f :=
        mul_le_mul_of_nonneg_right (hsum W hW ψ hψ) (weakSeminorm_nonneg 𝒲 α f)

/-- Basepoint pullback splitting at $s_0 = a_{W_{\mathrm{pre}}}$: for $0 < \beta \le \alpha$,
subtracting $\psi(g^{-1}(a_{W_{\mathrm{pre}}})) \widetilde{1}_B(s)$ bounds
$|\langle f, \widetilde{\psi}_B \rangle_{W_{\mathrm{pre}}}|$ by
$(M + H)\lambda^\beta |b_{W_{\mathrm{pre}}} - a_{W_{\mathrm{pre}}}|^{1/p}\|f\|_s^{(+)} +
(M + H)|f|_w$. -/
theorem abs_curvePairing_pulledBackTestFn_le {𝒲 : Set StableCurve}
    {α β p t lam M H : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {W Wpre : StableCurve} (hWpre_mem : Wpre ∈ 𝒲)
    {Tinv : ℝ × ℝ → ℝ × ℝ} {Js : ℝ × ℝ → ℝ} {g g' ginv : ℝ → ℝ}
    (hpb : IsSmoothCurvePullback W Wpre Tinv Js g g' ginv)
    (hlen : Wpre.b - Wpre.a ≤ 1) (hlam : 0 ≤ lam)
    (hlip : ∀ s₁ ∈ Wpre.interval, ∀ s₂ ∈ Wpre.interval, |ginv s₁ - ginv s₂| ≤ lam * |s₁ - s₂|)
    (hM0 : 0 ≤ M) (hH0 : 0 ≤ H)
    (hJM : ∀ s ∈ Wpre.interval,
      |pulledBackTestFn W Wpre Js t g' ginv (fun _ ↦ 1) s| ≤ M)
    (hJH : ∀ s₁ ∈ Wpre.interval, ∀ s₂ ∈ Wpre.interval,
      |pulledBackTestFn W Wpre Js t g' ginv (fun _ ↦ 1) s₁ -
        pulledBackTestFn W Wpre Js t g' ginv (fun _ ↦ 1) s₂| ≤ H * |s₁ - s₂| ^ α)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn (fun s ↦ f (s, Wpre.profile s)) Wpre.interval)
    (hbdd_w : BddAbove (weakPairingSet 𝒲 α f))
    (hbdd_s : BddAbove (strongStablePosPairingSet 𝒲 β p f))
    {ψ : ℝ → ℝ} (hψ : IsAdmissibleTestFn β W ψ) :
    |curvePairing Wpre f (pulledBackTestFn W Wpre Js t g' ginv ψ)| ≤
      (M + H) * lam ^ β * |Wpre.b - Wpre.a| ^ (1 / p) * strongStablePosSeminorm 𝒲 β p f +
        (M + H) * weakSeminorm 𝒲 α f := by
  have hWpre : IsAdaptedStableCurve Wpre := hpb.2.1
  have hginv_cont : ContinuousOn ginv Wpre.interval := hpb.2.2.2.2.2.2.2.1
  have hmaps_inv : Set.MapsTo ginv Wpre.interval W.interval := hpb.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hψ_cont, hψ_sup, hψ_hold⟩ := (isAdmissibleTestFn_iff β W ψ).mp hψ
  let J : ℝ → ℝ := pulledBackTestFn W Wpre Js t g' ginv (fun _ ↦ 1)
  have hJ_cont : ContinuousOn J Wpre.interval :=
    continuousOn_pulledBackTestFn t hpb continuousOn_const
  let s₀ : ℝ := Wpre.a
  have hs₀ : s₀ ∈ Wpre.interval :=
    (StableCurve.mem_interval_iff Wpre s₀).mpr ⟨le_refl _, hWpre.a_lt_b.le⟩
  let ψOsc : ℝ → ℝ := fun s ↦ J s * (ψ (ginv s) - ψ (ginv s₀))
  let ψBase : ℝ → ℝ := fun s ↦ ψ (ginv s₀) * J s
  have hsplit : pulledBackTestFn W Wpre Js t g' ginv ψ = ψOsc + ψBase := by
    ext s; rw [pulledBackTestFn_eq_unit_mul]; dsimp [Pi.add_apply, ψOsc, ψBase, J]; ring
  have hψOsc_cont : ContinuousOn ψOsc Wpre.interval :=
    hJ_cont.mul ((hψ_cont.comp hginv_cont hmaps_inv).sub continuousOn_const)
  have hψBase_cont : ContinuousOn ψBase Wpre.interval := continuousOn_const.mul hJ_cont
  have hint_of : ∀ {φ : ℝ → ℝ}, ContinuousOn φ Wpre.interval → IntervalIntegrable
      (fun s ↦ f (s, Wpre.profile s) * φ s * Wpre.arclengthDensity s)
      MeasureTheory.volume Wpre.a Wpre.b := fun hφ ↦
    (StableCurve.interval_eq_Icc Wpre ▸
      ((hf.mul hφ).mul hWpre.continuousOn_arclengthDensity)).intervalIntegrable_of_Icc
        hWpre.a_lt_b.le
  have hint_osc := hint_of hψOsc_cont
  have hint_base := hint_of hψBase_cont
  have hdiff_bound : ∀ u ∈ Wpre.interval, ∀ v ∈ Wpre.interval,
      |ψ (ginv u) - ψ (ginv v)| ≤ lam ^ β * |u - v| ^ β := fun u hu v hv ↦
    (hψ_hold _ (hmaps_inv hu) _ (hmaps_inv hv)).trans
      ((Real.rpow_le_rpow (abs_nonneg _) (hlip u hu v hv) hβ.le).trans_eq
        (Real.mul_rpow hlam (abs_nonneg _)))
  have hosc_base : ∀ s ∈ Wpre.interval, |ψ (ginv s) - ψ (ginv s₀)| ≤ lam ^ β := by
    intro s hs
    have hsI := (StableCurve.mem_interval_iff Wpre s).mp hs
    have hdist1 : |s - s₀| ≤ 1 := abs_le.mpr ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    exact (hdiff_bound s hs s₀ hs₀).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one (abs_nonneg _) hdist1 hβ.le)
        (Real.rpow_nonneg hlam β)).trans_eq (mul_one _))
  have hbound_osc : |curvePairing Wpre f ψOsc| ≤
      (M + H) * lam ^ β * |Wpre.b - Wpre.a| ^ (1 / p) * strongStablePosSeminorm 𝒲 β p f := by
    refine abs_curvePairing_le_strongStablePosSeminorm hWpre_mem hWpre.a_lt_b hbdd_s hψOsc_cont
      (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ ↦ ?_)
    · rw [abs_mul]
      exact (mul_le_mul (hJM s hs) (hosc_base s hs) (abs_nonneg _) hM0).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hlam β))
    · have hdecomp : ψOsc s₁ - ψOsc s₂ =
          J s₁ * (ψ (ginv s₁) - ψ (ginv s₂)) + (J s₁ - J s₂) * (ψ (ginv s₂) - ψ (ginv s₀)) := by
        dsimp [ψOsc]; ring
      have hs1I := (StableCurve.mem_interval_iff Wpre s₁).mp hs₁
      have hs2I := (StableCurve.mem_interval_iff Wpre s₂).mp hs₂
      have hs12_1 : |s₁ - s₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ht1 : |J s₁ * (ψ (ginv s₁) - ψ (ginv s₂))| ≤ M * (lam ^ β * |s₁ - s₂| ^ β) := by
        rw [abs_mul]
        exact mul_le_mul (hJM s₁ hs₁) (hdiff_bound s₁ hs₁ s₂ hs₂) (abs_nonneg _) hM0
      have ht2 : |(J s₁ - J s₂) * (ψ (ginv s₂) - ψ (ginv s₀))| ≤
          (H * |s₁ - s₂| ^ β) * lam ^ β := by
        rw [abs_mul]
        have hJa : |J s₁ - J s₂| ≤ H * |s₁ - s₂| ^ β :=
          (hJH s₁ hs₁ s₂ hs₂).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hs12_1 hβ.le hβα) hH0)
        exact mul_le_mul hJa (hosc_base s₂ hs₂) (abs_nonneg _)
          (mul_nonneg hH0 (Real.rpow_nonneg (abs_nonneg _) β))
      rw [hdecomp]
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hbound_base : |curvePairing Wpre f ψBase| ≤ (M + H) * weakSeminorm 𝒲 α f := by
    have hψ0_le1 : |ψ (ginv s₀)| ≤ 1 := hψ_sup _ (hmaps_inv hs₀)
    refine abs_curvePairing_le_weakSeminorm hWpre_mem hWpre.a_lt_b.le hbdd_w hψBase_cont
      (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ ↦ ?_)
    · rw [abs_mul]
      exact (mul_le_mul hψ0_le1 (hJM s hs) (abs_nonneg _) zero_le_one).trans (by linarith)
    · rw [show ψBase s₁ - ψBase s₂ = ψ (ginv s₀) * (J s₁ - J s₂) by dsimp [ψBase]; ring, abs_mul]
      calc
        |ψ (ginv s₀)| * |J s₁ - J s₂| ≤ 1 * (H * |s₁ - s₂| ^ α) :=
          mul_le_mul hψ0_le1 (hJH s₁ hs₁ s₂ hs₂) (abs_nonneg _) zero_le_one
        _ = H * |s₁ - s₂| ^ α := one_mul _
        _ ≤ (M + H) * |s₁ - s₂| ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) α)
  rw [hsplit, curvePairing_add_right Wpre hint_osc hint_base]
  exact (abs_add_le _ _).trans (add_le_add hbound_osc hbound_base)

/-- Strong-stable operator inequality $\|\mathcal{L}_t f\|_s^{(+)} \le \Theta_s \|f\|_s^{(+)} +
C_w |f|_w$ deduced from the basepoint pullback splitting across branches for
$0 < \beta \le \alpha$. -/
theorem strongStablePosSeminorm_branchTransferOp_le {ι : Type*} (I : Finset ι)
    {𝒲 : Set StableCurve} {α β p t Θs Cw : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    (hΘs : 0 ≤ Θs) (hCw : 0 ≤ Cw)
    {Wpre : StableCurve → ι → StableCurve}
    {Tinv : ι → ℝ × ℝ → ℝ × ℝ} {Js : ι → ℝ × ℝ → ℝ}
    {g g' ginv : StableCurve → ι → ℝ → ℝ}
    {lam M H : StableCurve → ι → ℝ} {f : ℝ × ℝ → ℝ}
    (hbdd_w : BddAbove (weakPairingSet 𝒲 α f))
    (hbdd_s : BddAbove (strongStablePosPairingSet 𝒲 β p f))
    (hWpre : ∀ W ∈ 𝒲, ∀ i ∈ I, Wpre W i ∈ 𝒲)
    (hpb : ∀ W ∈ 𝒲, ∀ i ∈ I,
      IsSmoothCurvePullback W (Wpre W i) (Tinv i) (Js i) (g W i) (g' W i) (ginv W i))
    (hlen_pre : ∀ W ∈ 𝒲, ∀ i ∈ I, (Wpre W i).b - (Wpre W i).a ≤ 1)
    (hlam : ∀ W ∈ 𝒲, ∀ i ∈ I, 0 ≤ lam W i)
    (hlip : ∀ W ∈ 𝒲, ∀ i ∈ I, ∀ s₁ ∈ (Wpre W i).interval, ∀ s₂ ∈ (Wpre W i).interval,
      |ginv W i s₁ - ginv W i s₂| ≤ lam W i * |s₁ - s₂|)
    (hM0 : ∀ W ∈ 𝒲, ∀ i ∈ I, 0 ≤ M W i) (hH0 : ∀ W ∈ 𝒲, ∀ i ∈ I, 0 ≤ H W i)
    (hJM : ∀ W ∈ 𝒲, ∀ i ∈ I, ∀ s ∈ (Wpre W i).interval,
      |pulledBackTestFn W (Wpre W i) (Js i) t (g' W i) (ginv W i) (fun _ ↦ 1) s| ≤ M W i)
    (hJH : ∀ W ∈ 𝒲, ∀ i ∈ I, ∀ s₁ ∈ (Wpre W i).interval, ∀ s₂ ∈ (Wpre W i).interval,
      |pulledBackTestFn W (Wpre W i) (Js i) t (g' W i) (ginv W i) (fun _ ↦ 1) s₁ -
        pulledBackTestFn W (Wpre W i) (Js i) t (g' W i) (ginv W i) (fun _ ↦ 1) s₂| ≤
          H W i * |s₁ - s₂| ^ α)
    (hf : ∀ W ∈ 𝒲, ∀ i ∈ I,
      ContinuousOn (fun s ↦ f (s, (Wpre W i).profile s)) (Wpre W i).interval)
    (hΘ_bound : ∀ W ∈ 𝒲,
      (|W.b - W.a| ^ (1 / p))⁻¹ *
        (∑ i ∈ I, (M W i + H W i) * (lam W i) ^ β * |(Wpre W i).b - (Wpre W i).a| ^ (1 / p)) ≤
          Θs)
    (hCw_bound : ∀ W ∈ 𝒲, (|W.b - W.a| ^ (1 / p))⁻¹ * (∑ i ∈ I, (M W i + H W i)) ≤ Cw) :
    strongStablePosSeminorm 𝒲 β p (branchTransferOp I Tinv Js t f) ≤
      Θs * strongStablePosSeminorm 𝒲 β p f + Cw * weakSeminorm 𝒲 α f := by
  rcases (strongStablePosPairingSet 𝒲 β p (branchTransferOp I Tinv Js t f)).eq_empty_or_nonempty
      with hemp | hne
  · rw [strongStablePosSeminorm_def, hemp, Real.sSup_empty]
    exact add_nonneg (mul_nonneg hΘs (strongStablePosSeminorm_nonneg 𝒲 β p f))
      (mul_nonneg hCw (weakSeminorm_nonneg 𝒲 α f))
  · refine csSup_le hne ?_
    rintro _ ⟨W, hW, ψ, hψ, rfl⟩
    have hψ_cont : ContinuousOn ψ W.interval := ((isAdmissibleTestFn_iff β W ψ).mp hψ).1
    have hw_inv0 : 0 ≤ (|W.b - W.a| ^ (1 / p))⁻¹ :=
      inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _)
    rw [curveLenWeightPos_def,
      curvePairing_branchTransferOp_eq_sum I t (hpb W hW) (hf W hW) hψ_cont]
    have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi ↦ abs_curvePairing_pulledBackTestFn_le hβ hβα
        (hWpre W hW i hi) (hpb W hW i hi) (hlen_pre W hW i hi) (hlam W hW i hi)
        (hlip W hW i hi) (hM0 W hW i hi) (hH0 W hW i hi) (hJM W hW i hi) (hJH W hW i hi)
        (hf W hW i hi) hbdd_w hbdd_s hψ)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_le
    refine (mul_le_mul_of_nonneg_left hsum_le hw_inv0).trans ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (hΘ_bound W hW) (strongStablePosSeminorm_nonneg 𝒲 β p f))
      (mul_le_mul_of_nonneg_right (hCw_bound W hW) (weakSeminorm_nonneg 𝒲 α f))

end AnisotropicSeminorms

section SanityChecks

private lemma abs_curvePairing_flat_one_le {b : ℝ} (hb0 : 0 ≤ b) {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleTestFn α (flatStableCurve b) ψ) :
    |curvePairing (flatStableCurve b) (fun _ ↦ 1) ψ| ≤ 2 * b := by
  have hψ1 := ((isAdmissibleTestFn_iff α (flatStableCurve b) ψ).mp hψ).2.1
  have hpair := abs_curvePairing_le (W := flatStableCurve b) (f := fun _ ↦ 1) (M := 1) (Cψ := 1)
    hb0 (fun _ _ ↦ by simp) (fun _ _ ↦ by norm_num) hψ1
  simp only [flatStableCurve_slopeBound, flatStableCurve_b, flatStableCurve_a, sub_zero,
    one_mul] at hpair
  have hsq : Real.sqrt (1 + 1 ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  nlinarith

private lemma bddAbove_weak_flatStableCurveSet_one (α : ℝ) :
    BddAbove (weakPairingSet flatStableCurveSet α (fun _ ↦ 1)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨W, hW, ψ, hψ, rfl⟩
  rw [mem_flatStableCurveSet_iff] at hW
  rcases hW with rfl | rfl
  · exact (abs_curvePairing_flat_one_le (by norm_num) hψ).trans (by norm_num)
  · exact (abs_curvePairing_flat_one_le (by norm_num) hψ).trans (by norm_num)

private lemma bddAbove_strongStablePos_flatStableCurveSet_one (β : ℝ) :
    BddAbove (strongStablePosPairingSet flatStableCurveSet β 1 (fun _ ↦ 1)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨W, hW, ψ, hψ, rfl⟩
  rw [mem_flatStableCurveSet_iff] at hW
  rcases hW with rfl | rfl
  · rw [flatStableCurve_b, flatStableCurve_a, sub_zero, curveLenWeightPos_one_left,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hp := abs_curvePairing_flat_one_le (by norm_num : (0 : ℝ) ≤ 1 / 4) hψ
    linarith
  · rw [flatStableCurve_b, flatStableCurve_a, sub_zero, curveLenWeightPos_one_left,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hp := abs_curvePairing_flat_one_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hψ
    linarith

example :
    weakSeminorm flatStableCurveSet (1 / 2) (fun _ ↦ 1) ≤
      strongStablePosSeminorm flatStableCurveSet (1 / 4) 1 (fun _ ↦ 1) := by
  refine weakSeminorm_le_strongStablePosSeminorm (by norm_num) (by norm_num) (by norm_num)
    (fun W hW ↦ ?_) (bddAbove_strongStablePos_flatStableCurveSet_one (1 / 4))
  rw [mem_flatStableCurveSet_iff] at hW
  rcases hW with rfl | rfl <;> norm_num

example :
    |curvePairing (flatStableCurve (1 / 4)) (fun _ ↦ 1)
      (pulledBackTestFn (flatStableCurve (1 / 2)) (flatStableCurve (1 / 4))
        (fun _ ↦ (1 / 4 : ℝ)) 0 (fun _ ↦ 1 / 2) (fun s ↦ 2 * s) (fun _ ↦ 1))| ≤
      ((1 / 2 : ℝ) + 0) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        |(flatStableCurve (1 / 4)).b - (flatStableCurve (1 / 4)).a| ^ (1 / (1 : ℝ)) *
        strongStablePosSeminorm flatStableCurveSet (1 / 4) 1 (fun _ ↦ 1) +
      ((1 / 2 : ℝ) + 0) * weakSeminorm flatStableCurveSet (1 / 2) (fun _ ↦ 1) := by
  have hpb : IsSmoothCurvePullback (flatStableCurve (1 / 2)) (flatStableCurve (1 / 4))
      (fun p ↦ (p.1 / 2, p.2)) (fun _ ↦ (1 / 4 : ℝ))
      (fun r ↦ r / 2) (fun _ ↦ 1 / 2) (fun s ↦ 2 * s) := by
    simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      isSmoothCurvePullback_flat_half (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 4)
  have hJ : ∀ s, pulledBackTestFn (flatStableCurve (1 / 2)) (flatStableCurve (1 / 4))
      (fun _ ↦ (1 / 4 : ℝ)) 0 (fun _ ↦ 1 / 2) (fun s ↦ 2 * s) (fun _ ↦ 1) s = 1 / 2 := by
    intro s; simp [pulledBackTestFn_def]; norm_num
  refine abs_curvePairing_pulledBackTestFn_le (by norm_num) (by norm_num)
    ((mem_flatStableCurveSet_iff _).mpr (Or.inl rfl)) hpb (by norm_num) (by norm_num)
    (fun s₁ _ s₂ _ ↦ by
      rw [show (2 : ℝ) * s₁ - 2 * s₂ = 2 * (s₁ - s₂) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    (by norm_num) (le_refl 0)
    (fun s _ ↦ by rw [hJ s]; norm_num)
    (fun s₁ _ s₂ _ ↦ by rw [hJ s₁, hJ s₂, sub_self, abs_zero, zero_mul])
    continuousOn_const (bddAbove_weak_flatStableCurveSet_one (1 / 2))
    (bddAbove_strongStablePos_flatStableCurveSet_one (1 / 4)) (isAdmissibleTestFn_const_one _ _)

example :
    strongStablePosSeminorm {flatStableCurve (1 / 2)} (1 / 4) 1
      (branchTransferOp ({()} : Finset Unit) (fun _ p ↦ p) (fun _ _ ↦ 1 / 4) 0 (fun _ ↦ 1)) ≤
      (1 / 4 : ℝ) * strongStablePosSeminorm {flatStableCurve (1 / 2)} (1 / 4) 1 (fun _ ↦ 1) +
        (1 / 2 : ℝ) * weakSeminorm {flatStableCurve (1 / 2)} (1 / 2) (fun _ ↦ 1) := by
  let W₀ : StableCurve := flatStableCurve (1 / 2)
  have hW₀ : IsAdaptedStableCurve W₀ := isAdaptedStableCurve_flatStableCurve (by norm_num)
  have hpb : IsSmoothCurvePullback W₀ W₀ id (fun _ ↦ (1 / 4 : ℝ)) id (fun _ ↦ 1) id := by
    refine ⟨hW₀, hW₀, rfl, rfl, fun r _ ↦ (hasDerivAt_id r).hasDerivWithinAt,
      continuousOn_const, fun _ _ ↦ zero_lt_one, continuousOn_id, Set.mapsTo_id _,
      Set.mapsTo_id _, fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuousOn_const, fun _ _ ↦ by norm_num⟩
  have hJ : ∀ s, pulledBackTestFn W₀ W₀ (fun _ ↦ (1 / 4 : ℝ)) 0
      (fun _ ↦ 1) id (fun _ ↦ 1) s = 1 / 4 := by
    intro s; simp [pulledBackTestFn_def, W₀]
  have hbw : BddAbove (weakPairingSet {W₀} (1 / 2) (fun _ ↦ 1)) := by
    refine (bddAbove_weak_flatStableCurveSet_one (1 / 2)).mono ?_
    rintro _ ⟨W, hW, ψ, hψ, rfl⟩
    exact ⟨W, (mem_flatStableCurveSet_iff W).mpr (Or.inr (Set.mem_singleton_iff.mp hW)),
      ψ, hψ, rfl⟩
  have hbs : BddAbove (strongStablePosPairingSet {W₀} (1 / 4) 1 (fun _ ↦ 1)) := by
    refine (bddAbove_strongStablePos_flatStableCurveSet_one (1 / 4)).mono ?_
    rintro _ ⟨W, hW, ψ, hψ, rfl⟩
    exact ⟨W, (mem_flatStableCurveSet_iff W).mpr (Or.inr (Set.mem_singleton_iff.mp hW)),
      ψ, hψ, rfl⟩
  refine strongStablePosSeminorm_branchTransferOp_le ({()} : Finset Unit)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Wpre := fun W _ ↦ W) (g := fun _ _ ↦ id) (g' := fun _ _ _ ↦ 1) (ginv := fun _ _ ↦ id)
    (lam := fun _ _ ↦ 1) (M := fun _ _ ↦ 1 / 4) (H := fun _ _ ↦ 0)
    hbw hbs (fun W hW _ _ ↦ hW)
    (fun W hW _ _ ↦ by rw [Set.mem_singleton_iff.mp hW]; exact hpb)
    (fun W hW _ _ ↦ by rw [Set.mem_singleton_iff.mp hW]; simp; norm_num)
    (fun _ _ _ _ ↦ zero_le_one)
    (fun _ _ _ _ s₁ _ s₂ _ ↦ by simp)
    (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ _ ↦ le_refl 0)
    (fun W hW _ _ s _ ↦ by rw [Set.mem_singleton_iff.mp hW, hJ s]; norm_num)
    (fun W hW _ _ s₁ _ s₂ _ ↦ by
      rw [Set.mem_singleton_iff.mp hW, hJ s₁, hJ s₂, sub_self, abs_zero, zero_mul])
    (fun _ _ _ _ ↦ continuousOn_const)
    (fun W hW ↦ by
      rw [Set.mem_singleton_iff.mp hW]
      simp only [Finset.sum_singleton, add_zero, Real.rpow_one, div_one,
        flatStableCurve_b, flatStableCurve_a, sub_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num)
    (fun W hW ↦ by
      rw [Set.mem_singleton_iff.mp hW]
      simp only [Finset.sum_singleton, add_zero, div_one, Real.rpow_one,
        flatStableCurve_b, flatStableCurve_a, sub_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num)

end SanityChecks

end PaperLib.Dynamics
