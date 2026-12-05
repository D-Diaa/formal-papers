module

public import PaperLib.Analysis.Ultradifferentiable.BMTWeight
public import PaperLib.Analysis.Ultradifferentiable.PeriodicRoumieu.Torus
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Periodic Roumieu Banach Step Spaces and Compact Bonding Maps

Banach step spaces `RoumieuBanach ω n k` at scale `λ_k = k + 1` on `PeriodicTorus n`,
completeness (`CompleteSpace`), superlinear Young conjugate step separation
`tendsto_youngConjugate_step_diff_atTop`, and compactness of the canonical inclusion
`roumieuStepMap hω n k` via Arzelà–Ascoli (`isCompactOperator_roumieuStepMap`).
-/

open Complex Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Ultradifferentiable

@[expose] public section

/-! ### 3. Banach Step Spaces $\mathcal{E}_{\{\omega\}, k}(\mathbb{T}^n)$ and Compact Maps -/

section BanachStepSpaces

/-- Matrix-sequence bridge
`bmtMatrixSeq ω lam m = Real.exp (lam⁻¹ * youngConjugate ω (m * lam))`. -/
theorem bmtMatrixSeq_eq_exp_youngConjugate (ω : ℝ → ℝ) (lam : ℝ) (m : ℕ) :
    bmtMatrixSeq ω lam m = Real.exp (lam⁻¹ * youngConjugate ω ((m : ℝ) * lam)) := by
  rw [bmtMatrixSeq_def, youngConjugate_eq_bmtYoungConj, mul_comm lam (m : ℝ)]

/-- Roumieu derivative bound at scale `λ > 0` with constant `C ≥ 0`
(expressed via `Ultradifferentiable.bmtMatrixSeq`). -/
def HasRoumieuBound (ω : ℝ → ℝ) {n : ℕ} (lam : ℝ) (f : PeriodicTorus n → ℂ) (C : ℝ) : Prop :=
  0 < lam ∧ IsSmoothTorus f ∧ 0 ≤ C ∧
    ∀ (α : MultiIndex n) (x : Fin n → ℝ),
      ‖partialDerivVec ℝ α (torusLift f) x‖ ≤ C * bmtMatrixSeq ω lam α.degree

theorem hasRoumieuBound_def (ω : ℝ → ℝ) {n : ℕ} (lam : ℝ) (f : PeriodicTorus n → ℂ) (C : ℝ) :
    HasRoumieuBound ω lam f C = (0 < lam ∧ IsSmoothTorus f ∧ 0 ≤ C ∧
      ∀ (α : MultiIndex n) (x : Fin n → ℝ),
        ‖partialDerivVec ℝ α (torusLift f) x‖ ≤ C * bmtMatrixSeq ω lam α.degree) := rfl

@[simp, grind =]
theorem hasRoumieuBound_iff (ω : ℝ → ℝ) {n : ℕ} (lam : ℝ) (f : PeriodicTorus n → ℂ) (C : ℝ) :
    HasRoumieuBound ω lam f C ↔ 0 < lam ∧ IsSmoothTorus f ∧ 0 ≤ C ∧
      ∀ (α : MultiIndex n) (x : Fin n → ℝ),
        ‖partialDerivVec ℝ α (torusLift f) x‖ ≤
          C * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) := by
  simp only [HasRoumieuBound, bmtMatrixSeq_eq_exp_youngConjugate]

theorem roumieu_exp_mono {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁)
    (hle : lam₁ ≤ lam₂) (m : ℕ) :
    lam₁⁻¹ * youngConjugate ω (m * lam₁) ≤ lam₂⁻¹ * youngConjugate ω (m * lam₂) := by
  have h2 : 0 < lam₂ := h1.trans_le hle
  rcases m with _ | m
  · simp only [Nat.cast_zero, zero_mul, youngConjugate_zero hω]
    exact mul_le_mul_of_nonpos_right (inv_anti₀ h1 hle) (neg_nonpos.mpr (hω.nonneg zero_le_one))
  · have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hmono := youngConjugate_div_mono hω (mul_pos hm h1) (mul_le_mul_of_nonneg_left hle hm.le)
    have hrew (lam : ℝ) (hl : lam ≠ 0) :
        youngConjugate ω (((m + 1 : ℕ) : ℝ) * lam) / (((m + 1 : ℕ) : ℝ) * lam) =
          ((m + 1 : ℕ) : ℝ)⁻¹ * (lam⁻¹ * youngConjugate ω (((m + 1 : ℕ) : ℝ) * lam)) := by
      field_simp [hm.ne', hl]
    rw [hrew lam₁ h1.ne', hrew lam₂ h2.ne'] at hmono
    exact le_of_mul_le_mul_left hmono (inv_pos.mpr hm)

theorem HasRoumieuBound.mono_lam {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ} {lam₁ lam₂ C : ℝ}
    {f : PeriodicTorus n → ℂ} (hf : HasRoumieuBound ω lam₁ f C) (hle : lam₁ ≤ lam₂) :
    HasRoumieuBound ω lam₂ f C := by
  refine ⟨hf.1.trans_le hle, hf.2.1, hf.2.2.1, fun α x ↦ ?_⟩
  have h1 := hf.2.2.2 α x
  rw [bmtMatrixSeq_eq_exp_youngConjugate] at h1 ⊢
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (roumieu_exp_mono hω hf.1 hle α.degree)) hf.2.2.1)

theorem hasRoumieuBound_zero (ω : ℝ → ℝ) {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    HasRoumieuBound ω lam (0 : PeriodicTorus n → ℂ) 0 :=
  ⟨hlam, isSmoothTorus_zero, le_rfl, fun α x ↦ by
    change ‖partialDerivVec ℝ α (0 : (Fin n → ℝ) → ℂ) x‖ ≤ _; simp⟩

theorem HasRoumieuBound.add {ω : ℝ → ℝ} {n : ℕ} {lam Cf Cg : ℝ} {f g : PeriodicTorus n → ℂ}
    (hf : HasRoumieuBound ω lam f Cf) (hg : HasRoumieuBound ω lam g Cg) :
    HasRoumieuBound ω lam (f + g) (Cf + Cg) := by
  refine ⟨hf.1, hf.2.1.add hg.2.1, add_nonneg hf.2.2.1 hg.2.2.1, fun α x ↦ ?_⟩
  change ‖partialDerivVec ℝ α (torusLift f + torusLift g) x‖ ≤ _
  rw [partialDerivVec_add (hf.2.1.contDiffAt.of_le (by simp))
    (hg.2.1.contDiffAt.of_le (by simp)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2.2 α x) (hg.2.2.2 α x))

theorem HasRoumieuBound.neg {ω : ℝ → ℝ} {n : ℕ} {lam C : ℝ} {f : PeriodicTorus n → ℂ}
    (hf : HasRoumieuBound ω lam f C) : HasRoumieuBound ω lam (-f) C := by
  refine ⟨hf.1, hf.2.1.neg, hf.2.2.1, fun α x ↦ ?_⟩
  change ‖partialDerivVec ℝ α (-torusLift f) x‖ ≤ _
  rw [partialDerivVec_neg, norm_neg]; exact hf.2.2.2 α x

theorem HasRoumieuBound.smul {ω : ℝ → ℝ} {n : ℕ} {lam C : ℝ} {f : PeriodicTorus n → ℂ}
    (c : ℂ) (hf : HasRoumieuBound ω lam f C) :
    HasRoumieuBound ω lam (c • f) (‖c‖ * C) := by
  refine ⟨hf.1, hf.2.1.smul c, mul_nonneg (norm_nonneg c) hf.2.2.1, fun α x ↦ ?_⟩
  let L : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hsmul : partialDerivVec ℝ α (torusLift (c • f)) x =
      c • partialDerivVec ℝ α (torusLift f) x :=
    partialDerivVec_comp_clm L α (hf.2.1.contDiffAt.of_le (by simp))
  rw [hsmul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2.2.2 α x) (norm_nonneg c)

/-- Weighted Roumieu norm at scale `λ`: `inf {C ≥ 0 | HasRoumieuBound ω λ f C}`. -/
noncomputable def roumieuNorm (ω : ℝ → ℝ) {n : ℕ} (lam : ℝ) (f : PeriodicTorus n → ℂ) : ℝ :=
  sInf {C : ℝ | HasRoumieuBound ω lam f C}

theorem roumieuNorm_nonneg {ω : ℝ → ℝ} {n : ℕ} (lam : ℝ) (f : PeriodicTorus n → ℂ) :
    0 ≤ roumieuNorm ω lam f := by
  by_cases hne : {C : ℝ | HasRoumieuBound ω lam f C}.Nonempty
  · exact le_csInf hne fun _ hC ↦ hC.2.2.1
  · rw [roumieuNorm, Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]

theorem hasRoumieuBound_roumieuNorm {ω : ℝ → ℝ} {n : ℕ} {lam : ℝ} {f : PeriodicTorus n → ℂ}
    (hf : ∃ C, HasRoumieuBound ω lam f C) :
    HasRoumieuBound ω lam f (roumieuNorm ω lam f) := by
  rcases hf with ⟨C₀, hC₀⟩
  refine ⟨hC₀.1, hC₀.2.1, roumieuNorm_nonneg lam f, fun α x ↦ ?_⟩
  rw [bmtMatrixSeq_eq_exp_youngConjugate]
  have hw : 0 < Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) := Real.exp_pos _
  rw [← div_le_iff₀ hw]
  exact le_csInf ⟨C₀, hC₀⟩ fun C hC ↦ (div_le_iff₀ hw).2
    (by simpa only [bmtMatrixSeq_eq_exp_youngConjugate] using hC.2.2.2 α x)

theorem roumieuNorm_le_of_bound {ω : ℝ → ℝ} {n : ℕ} {lam C : ℝ} {f : PeriodicTorus n → ℂ}
    (hf : HasRoumieuBound ω lam f C) : roumieuNorm ω lam f ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.2.2.1⟩ hf

theorem roumieuNorm_zero {ω : ℝ → ℝ} {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    roumieuNorm ω lam (0 : PeriodicTorus n → ℂ) = 0 :=
  le_antisymm (roumieuNorm_le_of_bound (hasRoumieuBound_zero ω hlam)) (roumieuNorm_nonneg _ _)

theorem roumieuNorm_smul {ω : ℝ → ℝ} {n : ℕ} {lam : ℝ} {f : PeriodicTorus n → ℂ} (c : ℂ)
    (hf : ∃ C, HasRoumieuBound ω lam f C) :
    roumieuNorm ω lam (c • f) = ‖c‖ * roumieuNorm ω lam f := by
  by_cases hc : c = 0
  · subst hc; rcases hf with ⟨_, hC⟩; simp [roumieuNorm_zero hC.1]
  · refine le_antisymm (roumieuNorm_le_of_bound ((hasRoumieuBound_roumieuNorm hf).smul c)) ?_
    have hcf : ∃ C, HasRoumieuBound ω lam (c • f) C := ⟨_, (hasRoumieuBound_roumieuNorm hf).smul c⟩
    have hinv := roumieuNorm_le_of_bound ((hasRoumieuBound_roumieuNorm hcf).smul c⁻¹)
    rw [inv_smul_smul₀ hc, norm_inv, ← div_eq_inv_mul] at hinv
    rw [mul_comm]; exact (le_div_iff₀ (norm_pos_iff.2 hc)).1 hinv

/-- Banach step space $\mathcal{E}_{\{\omega\}, k}(\mathbb{T}^n)$ at scale $\lambda_k = k + 1$. -/
def RoumieuBanach (ω : ℝ → ℝ) (n k : ℕ) : Type :=
  {f : PeriodicTorus n → ℂ // ∃ C, HasRoumieuBound ω (k + 1 : ℝ) f C}

namespace RoumieuBanach

variable {ω : ℝ → ℝ} {n k : ℕ}

instance : CoeFun (RoumieuBanach ω n k) (fun _ ↦ PeriodicTorus n → ℂ) := ⟨Subtype.val⟩

@[ext]
theorem ext {f g : RoumieuBanach ω n k} (h : (f : PeriodicTorus n → ℂ) = g) : f = g := Subtype.ext h

instance : Zero (RoumieuBanach ω n k) := ⟨⟨0, 0, hasRoumieuBound_zero ω (by positivity)⟩⟩

instance : Inhabited (RoumieuBanach ω n k) := ⟨0⟩

instance : Add (RoumieuBanach ω n k) :=
  ⟨fun f g ↦ ⟨f.1 + g.1, let ⟨Cf, hf⟩ := f.2; let ⟨Cg, hg⟩ := g.2; ⟨Cf + Cg, hf.add hg⟩⟩⟩

instance : Neg (RoumieuBanach ω n k) := ⟨fun f ↦ ⟨-f.1, let ⟨C, hf⟩ := f.2; ⟨C, hf.neg⟩⟩⟩

instance : Sub (RoumieuBanach ω n k) :=
  ⟨fun f g ↦ ⟨f.1 - g.1, let ⟨Cf, hf⟩ := f.2; let ⟨Cg, hg⟩ := g.2
    ⟨Cf + Cg, by simpa only [sub_eq_add_neg] using hf.add hg.neg⟩⟩⟩

instance : SMul ℂ (RoumieuBanach ω n k) :=
  ⟨fun c f ↦ ⟨c • f.1, let ⟨C, hf⟩ := f.2; ⟨‖c‖ * C, hf.smul c⟩⟩⟩

instance : SMul ℝ (RoumieuBanach ω n k) := ⟨fun r f ↦ (r : ℂ) • f⟩

instance : AddCommGroup (RoumieuBanach ω n k) where
  add_assoc a b c := ext (add_assoc a.1 b.1 c.1); zero_add a := ext (zero_add a.1)
  add_zero a := ext (add_zero a.1); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.1); add_comm a b := ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.1 b.1)

instance : Module ℂ (RoumieuBanach ω n k) where
  one_smul a := ext (one_smul ℂ a.1); mul_smul c d a := ext (mul_smul c d a.1)
  smul_zero c := ext (smul_zero c); smul_add c a b := ext (smul_add c a.1 b.1)
  add_smul c d a := ext (add_smul c d a.1); zero_smul a := ext (zero_smul ℂ a.1)

instance : Module ℝ (RoumieuBanach ω n k) where
  one_smul a := ext (by change ((1 : ℝ) : ℂ) • a.1 = a.1; simp)
  mul_smul r s a := ext (by
    change ((r * s : ℝ) : ℂ) • a.1 = (r : ℂ) • ((s : ℂ) • a.1); simp [mul_smul])
  smul_zero r := ext (by change (r : ℂ) • (0 : PeriodicTorus n → ℂ) = 0; simp)
  smul_add r a b := ext (by
    change (r : ℂ) • (a.1 + b.1) = (r : ℂ) • a.1 + (r : ℂ) • b.1; simp [smul_add])
  add_smul r s a := ext (by
    change ((r + s : ℝ) : ℂ) • a.1 = (r : ℂ) • a.1 + (s : ℂ) • a.1; simp [add_smul])
  zero_smul a := ext (by change ((0 : ℝ) : ℂ) • a.1 = 0; simp)

instance : IsScalarTower ℝ ℂ (RoumieuBanach ω n k) :=
  ⟨fun r c a ↦ ext (by change ((r • c : ℂ) • a.1) = (r : ℂ) • (c • a.1); simp [mul_smul])⟩

@[simp] theorem coe_neg (f : RoumieuBanach ω n k) :
    ((-f : RoumieuBanach ω n k) : PeriodicTorus n → ℂ) = -f.1 := rfl

@[simp] theorem coe_sub (f g : RoumieuBanach ω n k) :
    ((f - g : RoumieuBanach ω n k) : PeriodicTorus n → ℂ) = f.1 - g.1 := rfl

noncomputable instance : Norm (RoumieuBanach ω n k) := ⟨fun f ↦ roumieuNorm ω (k + 1 : ℝ) f.1⟩

theorem hasRoumieuBound_norm (f : RoumieuBanach ω n k) :
    HasRoumieuBound ω (k + 1 : ℝ) f.1 ‖f‖ := hasRoumieuBound_roumieuNorm f.2

theorem norm_partialDerivVec_le (f : RoumieuBanach ω n k) (α : MultiIndex n) (x : Fin n → ℝ) :
    ‖partialDerivVec ℝ α (torusLift f.1) x‖ ≤
      ‖f‖ * Real.exp ((k + 1 : ℝ)⁻¹ * youngConjugate ω (α.degree * (k + 1 : ℝ))) := by
  simpa only [bmtMatrixSeq_eq_exp_youngConjugate] using (hasRoumieuBound_norm f).2.2.2 α x

theorem norm_apply_le (hω : IsBMTWeight ω) (f : RoumieuBanach ω n k) (z : PeriodicTorus n) :
    ‖f.1 z‖ ≤ ‖f‖ := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe z
  have h := norm_partialDerivVec_le f 0 x
  rw [partialDerivVec_zero, torusLift_apply, MultiIndex.degree_zero, Nat.cast_zero, zero_mul,
    youngConjugate_zero hω] at h
  have hexp : Real.exp ((k + 1 : ℝ)⁻¹ * (-ω 1)) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (hω.nonneg zero_le_one)))
  exact h.trans (mul_le_of_le_one_right (roumieuNorm_nonneg _ _) hexp)

noncomputable instance : NormedAddCommGroup (RoumieuBanach ω n k) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ roumieuNorm ω (k + 1 : ℝ) f.1
      map_zero' := roumieuNorm_zero (by positivity)
      add_le' := fun f g ↦ roumieuNorm_le_of_bound
        ((hasRoumieuBound_roumieuNorm f.2).add (hasRoumieuBound_roumieuNorm g.2))
      neg' := fun f ↦ le_antisymm
        (roumieuNorm_le_of_bound (hasRoumieuBound_roumieuNorm f.2).neg)
        (by simpa [coe_neg, neg_neg] using
          roumieuNorm_le_of_bound (hasRoumieuBound_roumieuNorm (-f).2).neg)
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        ext z; obtain ⟨x, rfl⟩ := surjective_torusCoe z
        have hbd := (hasRoumieuBound_roumieuNorm f.2).2.2.2 0 x
        rw [hf, zero_mul, partialDerivVec_zero, torusLift_apply] at hbd
        exact norm_le_zero_iff.1 hbd }

noncomputable instance : NormedSpace ℂ (RoumieuBanach ω n k) where
  norm_smul_le c f := le_of_eq (roumieuNorm_smul c f.2)

private lemma hasFDerivAt_of_iteratedFDeriv_tendstoUniformly {n j : ℕ}
    {u : ℕ → (Fin n → ℝ) → ℂ} (hu : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (u p))
    {Dj : (Fin n → ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Fin n → ℝ) ℂ}
    {Dj1 : (Fin n → ℝ) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ Fin n → ℝ) ℂ}
    (hDj : TendstoUniformly (fun p x ↦ iteratedFDeriv ℝ j (u p) x) Dj atTop)
    (hDj1 : TendstoUniformly (fun p x ↦ iteratedFDeriv ℝ (j + 1) (u p) x) Dj1 atTop)
    (x : Fin n → ℝ) :
    HasFDerivAt Dj
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Fin n → ℝ) ℂ) (Dj1 x)) x := by
  let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Fin n → ℝ) ℂ
  have hUnif : TendstoUniformly
      (fun p y ↦ L (iteratedFDeriv ℝ (j + 1) (u p) y)) (fun y ↦ L (Dj1 y)) atTop :=
    L.isometry.uniformContinuous.comp_tendstoUniformly hDj1
  exact hasFDerivAt_of_tendstoUniformly
    (f := fun p y ↦ iteratedFDeriv ℝ j (u p) y)
    (f' := fun p y ↦ L (iteratedFDeriv ℝ (j + 1) (u p) y))
    hUnif
    (fun p y ↦ by
      have hfd := ((hu p).differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top j)) y).hasFDerivAt
      simpa [fderiv_iteratedFDeriv, L] using hfd)
    (fun y ↦ hDj.tendsto_at y) x

/-- Completeness of `RoumieuBanach ω n k`. -/
instance instCompleteSpace : CompleteSpace (RoumieuBanach ω n k) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    let w : ℕ → ℝ := fun j ↦ Real.exp ((k + 1 : ℝ)⁻¹ * youngConjugate ω (j * (k + 1 : ℝ)))
    have hw_pos (j : ℕ) : 0 < w j := Real.exp_pos _
    have hiter_cauchy (j : ℕ) : UniformCauchySeqOn
        (fun p (x : Fin n → ℝ) ↦ iteratedFDeriv ℝ j (torusLift (f p).1) x) atTop Set.univ := by
      rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf (ε / (((n : ℝ) ^ j + 1) * w j))
        (div_pos hε (by positivity))
      refine ⟨N, fun p hp q hq x _ ↦ ?_⟩
      have hdiff : iteratedFDeriv ℝ j (torusLift (f p).1) x -
          iteratedFDeriv ℝ j (torusLift (f q).1) x =
          iteratedFDeriv ℝ j (torusLift (f p - f q).1) x := by
        let fp : PeriodicTorus n → ℂ := (f p).1
        let fq : PeriodicTorus n → ℂ := (f q).1
        have hp' : ContDiffAt ℝ (⊤ : ℕ∞) (torusLift fp) x :=
          (f p).2.choose_spec.2.1.contDiffAt (x := x)
        have hq' : ContDiffAt ℝ (⊤ : ℕ∞) (torusLift fq) x :=
          (f q).2.choose_spec.2.1.contDiffAt (x := x)
        have hpq : torusLift (f p - f q).1 = torusLift fp + (fun y ↦ -torusLift fq y) :=
          funext fun y ↦ sub_eq_add_neg _ _
        change iteratedFDeriv ℝ j (torusLift fp) x - iteratedFDeriv ℝ j (torusLift fq) x = _
        rw [hpq, iteratedFDeriv_add_apply (hp'.of_le (WithTop.coe_le_coe.2 le_top))
          (hq'.of_le (WithTop.coe_le_coe.2 le_top)).neg,
          show (fun y ↦ -torusLift fq y) = -torusLift fq from rfl, iteratedFDeriv_neg_apply]
        abel
      rw [dist_eq_norm, hdiff]
      have hbd := norm_iteratedFDeriv_le_of_partialDerivVec (j := j)
        (f p - f q).2.choose_spec.2.1
        (B := ‖f p - f q‖ * w j) (mul_nonneg (norm_nonneg _) (hw_pos j).le)
        (fun α hα ↦ by rw [← hα]; exact (f p - f q).norm_partialDerivVec_le α x)
      have hdist : ‖f p - f q‖ < ε / (((n : ℝ) ^ j + 1) * w j) := by
        simpa [dist_eq_norm] using hN p hp q hq
      refine hbd.trans_lt ?_
      calc (n : ℝ) ^ j * (‖f p - f q‖ * w j)
          ≤ ((n : ℝ) ^ j + 1) * (‖f p - f q‖ * w j) := by gcongr; linarith
        _ < ((n : ℝ) ^ j + 1) * (ε / (((n : ℝ) ^ j + 1) * w j) * w j) := by gcongr
        _ = ε := by field_simp [(by positivity : ((n : ℝ) ^ j + 1) ≠ 0), (hw_pos j).ne']
    have hlim_ex (j : ℕ) : ∃ D : (Fin n → ℝ) →
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Fin n → ℝ) ℂ,
        TendstoUniformly (fun p (x : Fin n → ℝ) ↦
          iteratedFDeriv ℝ j (torusLift (f p).1) x) D atTop := by
      have hpt (x : Fin n → ℝ) : CauchySeq (fun p ↦ iteratedFDeriv ℝ j (torusLift (f p).1) x) :=
        Metric.cauchySeq_iff.2 fun ε hε ↦
          let ⟨N, hN⟩ := (Metric.uniformCauchySeqOn_iff.1 (hiter_cauchy j)) ε hε
          ⟨N, fun p hp q hq ↦ hN p hp q hq x (Set.mem_univ x)⟩
      choose D hD using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
      exact ⟨D, tendstoUniformlyOn_univ.1
        ((hiter_cauchy j).tendstoUniformlyOn_of_tendsto fun x _ ↦ hD x)⟩
    choose D hD using hlim_ex
    let g0 : (Fin n → ℝ) → ℂ := fun x ↦ D 0 x Fin.elim0
    have hg0_unif : TendstoUniformly (fun p ↦ torusLift (f p).1) g0 atTop := by
      let L0 := (continuousMultilinearCurryFin0 ℝ (Fin n → ℝ) ℂ).toContinuousLinearEquiv
      have h0 := (L0.toContinuousLinearMap.lipschitzWith.uniformContinuous.comp_tendstoUniformly
        (hD 0)).tendstoUniformlyOn (s := Set.univ)
      have h0_eq : (⇑L0.toContinuousLinearMap ∘ D 0) = g0 := funext fun x ↦ by
        simp [L0, g0]; congr 1
      rw [← h0_eq]
      exact tendstoUniformlyOn_univ.1
        (h0.congr (F' := fun p ↦ torusLift (f p).1)
          (Eventually.of_forall fun p x _ ↦ by simp [L0]))
    have hg0_per : ∀ m : Fin n → ℤ,
        Function.Periodic g0 (fun i ↦ (m i : ℝ) * (2 * Real.pi)) := fun m x ↦ by
      have ht1 := hg0_unif.tendsto_at (x + fun i ↦ (m i : ℝ) * (2 * Real.pi))
      have heq : (fun p ↦ torusLift (f p).1 (x + fun i ↦ (m i : ℝ) * (2 * Real.pi))) =
          fun p ↦ torusLift (f p).1 x := funext fun p ↦ periodic_torusLift (f p).1 m x
      rw [heq] at ht1; exact tendsto_nhds_unique ht1 (hg0_unif.tendsto_at x)
    obtain ⟨gFun, _, hgFun_eq⟩ := exists_continuous_descend_of_periodic
      (hg0_unif.continuous (Eventually.of_forall fun p ↦
        ContDiff.continuous (f p).2.choose_spec.2.1).frequently) hg0_per
    have hgFun_lift : torusLift gFun = g0 := funext hgFun_eq
    have hD_fderiv (j : ℕ) (x : Fin n → ℝ) : HasFDerivAt (D j)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Fin n → ℝ) ℂ)
          (D (j + 1) x)) x :=
      hasFDerivAt_of_iteratedFDeriv_tendstoUniformly
        (fun p ↦ (f p).2.choose_spec.2.1) (hD j) (hD (j + 1)) x
    have hD_eq (j : ℕ) : iteratedFDeriv ℝ j g0 = D j := by
      induction j with
      | zero => ext x v; simp [g0, iteratedFDeriv_zero_apply, Subsingleton.elim v Fin.elim0]
      | succ j ih =>
        ext x v; rw [iteratedFDeriv_succ_apply_left, ih, (hD_fderiv j x).fderiv,
          continuousMultilinearCurryLeftEquiv_apply]
        exact congrArg (D (j + 1) x) (Fin.cons_self_tail v)
    have hg_smooth : IsSmoothTorus gFun := by
      rw [isSmoothTorus_iff, hgFun_lift, contDiff_infty]
      exact fun _ ↦ contDiff_of_differentiable_iteratedFDeriv fun j _ x ↦
        hD_eq j ▸ (hD_fderiv j x).differentiableAt
    have hpd_lim (α : MultiIndex n) (x : Fin n → ℝ) :
        Tendsto (fun p ↦ partialDerivVec ℝ α (torusLift (f p).1) x) atTop
          (𝓝 (partialDerivVec ℝ α (torusLift gFun) x)) := by
      have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin n → ℝ) ℂ
        (fun r ↦ Pi.single (α.coordFun r) 1)).continuous.tendsto (D α.degree x)).comp
          ((hD α.degree).tendsto_at x)
      simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply, partialDerivVec_def,
        ← hD_eq α.degree, hgFun_lift] using h1
    have hsub (α : MultiIndex n) (x : Fin n → ℝ) (h1 h2 : (Fin n → ℝ) → ℂ)
        (hh1 : ContDiff ℝ (⊤ : ℕ∞) h1) (hh2 : ContDiff ℝ (⊤ : ℕ∞) h2) :
        partialDerivVec ℝ α (h1 - h2) x =
          partialDerivVec ℝ α h1 x - partialDerivVec ℝ α h2 x := by
      have heq : h1 - h2 = h1 + (fun y ↦ -h2 y) := funext fun y ↦ sub_eq_add_neg _ _
      rw [heq, partialDerivVec_add (hh1.contDiffAt.of_le (by simp))
        (hh2.contDiffAt.of_le (by simp)).neg,
        show (fun y ↦ -h2 y) = -h2 from rfl, partialDerivVec_neg, sub_eq_add_neg]
    have hbound_tail : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ p ≥ N, ∀ (α : MultiIndex n) (x : Fin n → ℝ),
        ‖partialDerivVec ℝ α (torusLift (f p).1 - torusLift gFun) x‖ ≤ ε * w α.degree := by
      intro ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf ε hε
      refine ⟨N, fun p hp α x ↦ ?_⟩
      have ht_eq (q : ℕ) : partialDerivVec ℝ α (torusLift (f p).1 - torusLift (f q).1) x =
          partialDerivVec ℝ α (torusLift (f p).1) x -
            partialDerivVec ℝ α (torusLift (f q).1) x :=
        hsub α x _ _ (f p).2.choose_spec.2.1 (f q).2.choose_spec.2.1
      have hlim_eq : partialDerivVec ℝ α (torusLift (f p).1 - torusLift gFun) x =
          partialDerivVec ℝ α (torusLift (f p).1) x -
            partialDerivVec ℝ α (torusLift gFun) x :=
        hsub α x _ _ (f p).2.choose_spec.2.1 hg_smooth
      have ht : Tendsto (fun q ↦ ‖partialDerivVec ℝ α (torusLift (f p).1 - torusLift (f q).1) x‖)
          atTop (𝓝 ‖partialDerivVec ℝ α (torusLift (f p).1 - torusLift gFun) x‖) := by
        simp_rw [ht_eq, hlim_eq]
        exact (tendsto_const_nhds.sub (hpd_lim α x)).norm
      refine le_of_tendsto ht (eventually_atTop.2 ⟨N, fun q hq ↦ ?_⟩)
      have hbd1 : ‖partialDerivVec ℝ α (torusLift (f p).1 - torusLift (f q).1) x‖ ≤
          ‖f p - f q‖ * w α.degree :=
        (f p - f q).norm_partialDerivVec_le α x
      exact hbd1.trans (mul_le_mul_of_nonneg_right
        (by simpa [dist_eq_norm] using (hN p hp q hq).le) (hw_pos _).le)
    obtain ⟨N₀, hN₀⟩ := hbound_tail 1 zero_lt_one
    have hg_mem : ∃ C, HasRoumieuBound ω (k + 1 : ℝ) gFun C := by
      refine ⟨‖f N₀‖ + 1, by positivity, hg_smooth, by positivity, fun α x ↦ ?_⟩
      have hsplit : partialDerivVec ℝ α (torusLift gFun) x =
          partialDerivVec ℝ α (torusLift (f N₀).1) x -
            partialDerivVec ℝ α (torusLift (f N₀).1 - torusLift gFun) x := by
        rw [hsub α x _ _ (f N₀).2.choose_spec.2.1 hg_smooth]; ring
      rw [hsplit, bmtMatrixSeq_eq_exp_youngConjugate]
      exact (norm_sub_le _ _).trans (by
        linarith [(f N₀).norm_partialDerivVec_le α x, hN₀ N₀ le_rfl α x])
    let gLim : RoumieuBanach ω n k := ⟨gFun, hg_mem⟩
    refine ⟨gLim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hbound_tail (ε / 2) (half_pos hε)
    refine ⟨N, fun p hp ↦ ?_⟩
    rw [dist_eq_norm]
    have hbd_diff : HasRoumieuBound ω (k + 1 : ℝ) (f p - gLim).1 (ε / 2) :=
      ⟨by positivity, (f p - gLim).2.choose_spec.2.1, (half_pos hε).le, fun α x ↦ by
        have hlt : torusLift (f p - gLim).1 = torusLift (f p).1 - torusLift gFun := rfl
        rw [hlt, bmtMatrixSeq_eq_exp_youngConjugate]; simpa only [w] using hN p hp α x⟩
    exact (roumieuNorm_le_of_bound hbd_diff).trans_lt (half_lt_self hε)

end RoumieuBanach

/-- Superlinear separation between consecutive Young conjugate weights. -/
theorem tendsto_youngConjugate_step_diff_atTop {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (k : ℕ) :
    Tendsto (fun m : ℕ ↦
      (k + 2 : ℝ)⁻¹ * youngConjugate ω (m * (k + 2 : ℝ)) -
        (k + 1 : ℝ)⁻¹ * youngConjugate ω (m * (k + 1 : ℝ))) atTop atTop := by
  let a : ℝ := (k : ℝ) + 1; let b : ℝ := (k : ℝ) + 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  let r : ℝ := b / a
  have hr1 : 1 < r := by dsimp [r, a, b]; rw [one_lt_div ha]; linarith
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨S₀, hS₀⟩ := tendsto_atTop_atTop.1 hω.tendsto_atTop ((M * b + r) / (r - 1))
  obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.1 (tendsto_youngConjugate_div_atTop hω)
    (max (Real.log (max S₀ 1)) 0 + 1)
  refine ⟨Nat.ceil ((max T₀ 1) / a) + 1, fun m hm ↦ ?_⟩
  let t : ℝ := (m : ℝ) * a
  have ht : max T₀ 1 ≤ t := (div_le_iff₀ ha).1 ((Nat.le_ceil _).trans
    (by exact_mod_cast (show Nat.ceil ((max T₀ 1) / a) ≤ m by omega)))
  have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) ht
  have hlt := sub_one_lt (youngConjugate ω t)
  rw [youngConjugate_def] at hlt
  obtain ⟨_, ⟨s, hs, rfl⟩, hs_lt⟩ := exists_lt_of_lt_csSup (youngConjugate_nonempty ω t) hlt
  rw [← youngConjugate_def] at hs_lt
  have hdiff := le_youngConjugate hω hs (r * t)
  have hmul_r := mul_lt_mul_of_pos_left hs_lt (zero_lt_one.trans hr1)
  have hs_div : youngConjugate ω t / t - 1 / t < s := by
    have hωs : 0 ≤ ω (Real.exp s) := hω.nonneg (Real.exp_pos s).le
    have h2 := div_lt_div_of_pos_right (show youngConjugate ω t - 1 < s * t by linarith) ht_pos
    rwa [sub_div, mul_div_cancel_right₀ _ ht_pos.ne'] at h2
  have h1t : 1 / t ≤ 1 := div_le_one_of_le₀ (le_trans (le_max_right _ _) ht) ht_pos.le
  have hs_ge : Real.log (max S₀ 1) ≤ s := by
    have hT := hT₀ t ((le_max_left T₀ 1).trans ht)
    exact (le_max_left _ _).trans ((by linarith : max (Real.log (max S₀ 1)) 0 ≤
      youngConjugate ω t / t - 1 / t).trans hs_div.le)
  have hexp_ge : S₀ ≤ Real.exp s := (le_max_left S₀ 1).trans (by
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right S₀ 1))]
    exact Real.exp_le_exp.mpr hs_ge)
  have hprod_ge : M * b ≤ (r - 1) * ω (Real.exp s) - r := by
    have := (div_le_iff₀' (sub_pos.mpr hr1)).1 (hS₀ (Real.exp s) hexp_ge); linarith
  have hdiv := div_le_div_of_nonneg_right (by linarith : M * b ≤
    youngConjugate ω (r * t) - r * youngConjugate ω t) hb.le
  have hrt : r * t = (m : ℝ) * b := by dsimp [r, t]; field_simp [ha.ne']
  have hrb : r / b = a⁻¹ := by dsimp [r]; field_simp [ha.ne', hb.ne']
  calc M = (M * b) / b := by field_simp [hb.ne']
    _ ≤ (youngConjugate ω (r * t) - r * youngConjugate ω t) / b := hdiv
    _ = (k + 2 : ℝ)⁻¹ * youngConjugate ω (m * (k + 2 : ℝ)) -
          (k + 1 : ℝ)⁻¹ * youngConjugate ω (m * (k + 1 : ℝ)) := by
        rw [sub_div, mul_div_right_comm r _ b, hrb, hrt, div_eq_inv_mul (youngConjugate ω _) b]

/-- Continuous linear inclusion `RoumieuBanach ω n k →L[ℂ] RoumieuBanach ω n (k + 1)`. -/
noncomputable def roumieuStepMap {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (n k : ℕ) :
    RoumieuBanach ω n k →L[ℂ] RoumieuBanach ω n (k + 1) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.1, let ⟨C, hf⟩ := f.2; ⟨C, hf.mono_lam hω (by push_cast; linarith)⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul]; exact roumieuNorm_le_of_bound ((RoumieuBanach.hasRoumieuBound_norm
        f).mono_lam hω (by push_cast; linarith)))

@[simp]
theorem coe_roumieuStepMap {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (n k : ℕ)
    (f : RoumieuBanach ω n k) : (roumieuStepMap hω n k f : PeriodicTorus n → ℂ) = f.1 := rfl

theorem roumieuStepMap_injective {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (n k : ℕ) :
    Function.Injective (roumieuStepMap hω n k) := fun _ _ h ↦
  RoumieuBanach.ext (congrArg (fun g : RoumieuBanach ω n (k + 1) ↦ (g : PeriodicTorus n → ℂ)) h)

/-- Compactness of `roumieuStepMap hω n k` via Arzelà–Ascoli on `PeriodicTorus n`. -/
theorem isCompactOperator_roumieuStepMap {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (n k : ℕ) :
    IsCompactOperator (roumieuStepMap hω n k) := by
  classical
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (𝕜₂ := ℂ)
    (roumieuStepMap hω n k : RoumieuBanach ω n k →ₗ[ℂ] RoumieuBanach ω n (k + 1))
    zero_lt_one).2 ?_
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rw [Metric.totallyBounded_iff]; intro ε hε
  let w₁ : ℕ → ℝ := fun j ↦ Real.exp ((k + 1 : ℝ)⁻¹ * youngConjugate ω (j * (k + 1 : ℝ)))
  let w₂ : ℕ → ℝ := fun j ↦ Real.exp ((k + 2 : ℝ)⁻¹ * youngConjugate ω (j * (k + 2 : ℝ)))
  have hw₂_pos (j : ℕ) : 0 < w₂ j := Real.exp_pos _
  have hratio_zero : Tendsto (fun j : ℕ ↦ w₁ j / w₂ j) atTop (𝓝 0) := by
    have heq : (fun j : ℕ ↦ w₁ j / w₂ j) = fun j : ℕ ↦
        Real.exp (-((k + 2 : ℝ)⁻¹ * youngConjugate ω (j * (k + 2 : ℝ)) -
          (k + 1 : ℝ)⁻¹ * youngConjugate ω (j * (k + 1 : ℝ)))) := by
      funext j; rw [← Real.exp_sub]; congr 1; ring
    rw [heq]; exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_youngConjugate_step_diff_atTop hω k))
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hratio_zero (ε / 4) (by positivity)
  let F_M : Finset (MultiIndex n) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (M + 1)).filter (fun α ↦ α.degree < M)
  have hFM_mem (α : MultiIndex n) : α ∈ F_M ↔ α.degree < M := by
    simp only [F_M, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
    intro hdeg i; exact Nat.lt_succ_of_le ((MultiIndex.apply_le_degree α i).trans hdeg.le)
  have hdesc (f : RoumieuBanach ω n k) (α : MultiIndex n) :
      ∃ d : C(PeriodicTorus n, ℂ),
        ∀ x : Fin n → ℝ, d (torusCoe x) = partialDerivVec ℝ α (torusLift f.1) x := by
    have hcont : Continuous (partialDerivVec ℝ α (torusLift f.1)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin n → ℝ) ℂ _).continuous.comp
        (f.2.choose_spec.2.1.continuous_iteratedFDeriv (by simp))
    have hper : ∀ m : Fin n → ℤ, Function.Periodic (partialDerivVec ℝ α (torusLift f.1))
        (fun i ↦ (m i : ℝ) * (2 * Real.pi)) := fun m x ↦ by
      have hev : (fun y ↦ torusLift f.1 (y + fun i ↦ (m i : ℝ) * (2 * Real.pi))) =
          torusLift f.1 := funext fun y ↦ periodic_torusLift f.1 m y
      rw [partialDerivVec_def, partialDerivVec_def,
        ← congr_fun (iteratedFDeriv_comp_add_right' α.degree _) x, hev]
    obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_descend_of_periodic hcont hper
    exact ⟨⟨g, hg_cont⟩, hg_eq⟩
  choose derivMap hderivMap using hdesc
  let S : Set (RoumieuBanach ω n k) := Metric.closedBall 0 1
  have hcomp_deriv (α : MultiIndex n) :
      IsCompact (closure ((fun f : RoumieuBanach ω n k ↦ derivMap f α) '' S)) := by
    let Bα : ℝ := w₁ α.degree; let Lα : ℝ := ((n : ℝ) + 1) * w₁ (α.degree + 1)
    let hisom := (ContinuousMap.isometryEquivBoundedOfCompact (PeriodicTorus n) ℂ).symm
    let A : Set (BoundedContinuousFunction (PeriodicTorus n) ℂ) :=
      hisom.symm '' ((fun f : RoumieuBanach ω n k ↦ derivMap f α) '' S)
    have hin_s : ∀ (g : BoundedContinuousFunction (PeriodicTorus n) ℂ) (z : PeriodicTorus n),
        g ∈ A → g z ∈ Metric.closedBall (0 : ℂ) Bα := by
      rintro g z ⟨_, ⟨f, hf, rfl⟩, rfl⟩; obtain ⟨x, rfl⟩ := surjective_torusCoe z
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖(derivMap f α) (torusCoe x)‖ ≤ Bα; rw [hderivMap]
      calc ‖partialDerivVec ℝ α (torusLift f.1) x‖
          ≤ ‖f‖ * w₁ α.degree := f.norm_partialDerivVec_le α x
        _ ≤ 1 * w₁ α.degree :=
            mul_le_mul_of_nonneg_right (by simpa [S] using hf) (Real.exp_pos _).le
        _ = Bα := one_mul _
    have hequi : Equicontinuous ((↑) : A → PeriodicTorus n → ℂ) := by
      rw [Equicontinuous]; intro z₀; rw [Metric.equicontinuousAt_iff_right]; intro δ hδ
      obtain ⟨x₀, rfl⟩ := surjective_torusCoe z₀
      let δ₁ : ℝ := δ / (2 * Lα); have hδ₁ : 0 < δ₁ := div_pos hδ (by positivity)
      have hU_open : IsOpen (torusCoe '' Metric.ball x₀ δ₁) :=
        isOpenQuotientMap_torusCoe.isOpenMap _ Metric.isOpen_ball
      filter_upwards [hU_open.mem_nhds ⟨x₀, Metric.mem_ball_self hδ₁, rfl⟩] with z hz ⟨g, hg⟩
      rcases hz with ⟨x, hx, rfl⟩; rcases hg with ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      have hf1 : ‖f‖ ≤ 1 := by simpa [S] using hf
      change dist (derivMap f α (torusCoe x₀)) (derivMap f α (torusCoe x)) < δ
      rw [dist_comm, dist_eq_norm, hderivMap, hderivMap]
      let F := partialDerivVec ℝ α (torusLift f.1)
      have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin n → ℝ) ℂ _).contDiff.comp
          (f.2.choose_spec.2.1.iteratedFDeriv_right (by simp))
      have hF_bound (y : Fin n → ℝ) : ‖fderiv ℝ F y‖ ≤ Lα := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have hv : v = ∑ i : Fin n, (v i) • (Pi.single i 1 : Fin n → ℝ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv, map_sum]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin n, ‖fderiv ℝ F y ((v i) • Pi.single i 1)‖
            = ∑ i : Fin n, |v i| *
                ‖partialDerivVec ℝ (Pi.single i 1 + α) (torusLift f.1) y‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, norm_smul, Real.norm_eq_abs, ← partialDerivVec_single_add (𝕜 := ℝ)
                i α (f.2.choose_spec.2.1.contDiffAt.of_le (by simp))]
          _ ≤ ∑ _i : Fin n, ‖v‖ * w₁ (α.degree + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul (norm_le_pi_norm v i) ?_
                (norm_nonneg _) (norm_nonneg _)
              have hdeg : (Pi.single i 1 + α : MultiIndex n).degree = α.degree + 1 := by
                rw [MultiIndex.degree_add, MultiIndex.degree_single, add_comm]
              have hle := f.norm_partialDerivVec_le (Pi.single i 1 + α) y
              rw [hdeg] at hle
              exact hle.trans (by simpa [w₁] using
                mul_le_mul_of_nonneg_right hf1 (Real.exp_pos _).le)
          _ ≤ Lα * ‖v‖ := by
              simp [Lα]; nlinarith [norm_nonneg v, Real.exp_pos ((k + 1 : ℝ)⁻¹ *
                youngConjugate ω ((α.degree + 1 : ℕ) * (k + 1 : ℝ)))]
      have hmvt := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ ↦ (hF_cd.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
        (fun y _ ↦ hF_bound y) (Set.mem_univ x₀) (Set.mem_univ x)
      refine hmvt.trans_lt ?_
      calc Lα * ‖x - x₀‖ < Lα * δ₁ :=
            mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hx) (by positivity)
        _ = δ / 2 := by dsimp [δ₁]; field_simp [(by positivity : Lα ≠ 0)]
        _ < δ := half_lt_self hδ
    have hc := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) Bα)
      (isCompact_closedBall (0 : ℂ) Bα) A hin_s hequi
    have hA_img : ⇑hisom.toHomeomorph '' A = (fun f : RoumieuBanach ω n k ↦ derivMap f α) '' S := by
      ext g; constructor
      · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩; exact ⟨f, hf, hisom.apply_symm_apply _⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hisom.apply_symm_apply _⟩
    rw [← hA_img, hisom.toHomeomorph.isClosedEmbedding.closure_image_eq]
    exact hc.image hisom.continuous
  let ProdMap : RoumieuBanach ω n k → (F_M → C(PeriodicTorus n, ℂ)) := fun f α ↦ derivMap f α.1
  have hcomp_prod : IsCompact (Set.pi Set.univ fun α : F_M ↦
      closure ((fun f : RoumieuBanach ω n k ↦ derivMap f α.1) '' S)) :=
    isCompact_univ_pi fun α ↦ hcomp_deriv α.1
  have hsub_prod : ProdMap '' S ⊆ Set.pi Set.univ fun α : F_M ↦
      closure ((fun f : RoumieuBanach ω n k ↦ derivMap f α.1) '' S) := by
    rintro _ ⟨f, hf, rfl⟩ α _; exact subset_closure ⟨f, hf, rfl⟩
  have htb_prod : TotallyBounded (ProdMap '' S) := hcomp_prod.totallyBounded.subset hsub_prod
  let ηmin : ℝ := if hne : F_M.Nonempty then F_M.inf' hne (fun α ↦ w₂ α.degree) else 1
  have hηmin_pos : 0 < ηmin := by
    by_cases hne : F_M.Nonempty
    · simp only [ηmin]; split_ifs
      rw [Finset.lt_inf'_iff]; exact fun α _ ↦ hw₂_pos α.degree
    · simp only [ηmin]; split_ifs; exact zero_lt_one
  have hηmin_le : ∀ α ∈ F_M, ηmin ≤ w₂ α.degree := fun α hα ↦ by
    have hne : F_M.Nonempty := ⟨α, hα⟩
    simp only [ηmin]; split_ifs; exact Finset.inf'_le _ hα
  let η : ℝ := (ε / 2) * ηmin
  obtain ⟨tProd, htProd_sub, htProd_fin, htProd_cov⟩ :=
    Metric.finite_approx_of_totallyBounded htb_prod η (mul_pos (half_pos hε) hηmin_pos)
  choose fPick hfPick_mem hfPick_eq using fun p : tProd ↦ htProd_sub p.2
  refine ⟨roumieuStepMap hω n k '' Set.range fPick,
    by have : Fintype tProd := htProd_fin.fintype; exact (Set.finite_range fPick).image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hmem : ProdMap f ∈ ⋃ p ∈ tProd, Metric.ball p η := htProd_cov ⟨f, hf, rfl⟩
  rw [Set.mem_iUnion₂] at hmem; obtain ⟨p, hp, hdist⟩ := hmem; let q : tProd := ⟨p, hp⟩
  refine Set.mem_iUnion₂.2 ⟨roumieuStepMap hω n k (fPick q), ⟨fPick q, ⟨q, rfl⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖roumieuStepMap hω n k f - roumieuStepMap hω n k (fPick q)‖ < ε; rw [← map_sub]
  have hbd : HasRoumieuBound ω (k + 2 : ℝ) (roumieuStepMap hω n k (f - fPick q)).1 (ε / 2) := by
    refine ⟨by positivity, (roumieuStepMap hω n k (f - fPick q)).2.choose_spec.2.1,
      (half_pos hε).le, fun α x ↦ ?_⟩
    rw [bmtMatrixSeq_eq_exp_youngConjugate]
    change ‖partialDerivVec ℝ α (torusLift (f.1 - (fPick q).1)) x‖ ≤ (ε / 2) * w₂ α.degree
    by_cases hα : α.degree < M
    · have hα_mem : α ∈ F_M := (hFM_mem α).2 hα
      have hd_α : dist (derivMap f α) (derivMap (fPick q) α) < η := by
        have h1 : dist (ProdMap f ⟨α, hα_mem⟩) (p ⟨α, hα_mem⟩) < η :=
          (dist_pi_lt_iff (mul_pos (half_pos hε) hηmin_pos)).1 hdist ⟨α, hα_mem⟩
        have hpeq : p ⟨α, hα_mem⟩ = derivMap (fPick q) α :=
          (congrFun (hfPick_eq q) ⟨α, hα_mem⟩).symm
        rwa [← hpeq]
      have hsub_pd : partialDerivVec ℝ α (torusLift (f.1 - (fPick q).1)) x =
          derivMap f α (torusCoe x) - derivMap (fPick q) α (torusCoe x) := by
        have hsub : torusLift (f.1 - (fPick q).1) =
            torusLift f.1 + (fun y ↦ -torusLift (fPick q).1 y) :=
          funext fun y ↦ sub_eq_add_neg _ _
        rw [hsub, partialDerivVec_add (f.2.choose_spec.2.1.contDiffAt.of_le (by simp))
          ((fPick q).2.choose_spec.2.1.contDiffAt.of_le (by simp)).neg,
          show (fun y ↦ -torusLift (fPick q).1 y) = -torusLift (fPick q).1 from rfl,
          partialDerivVec_neg, hderivMap, hderivMap, sub_eq_add_neg]
      rw [hsub_pd, ← dist_eq_norm]
      exact ((ContinuousMap.dist_apply_le_dist (torusCoe x)).trans_lt hd_α).le.trans
        (mul_le_mul_of_nonneg_left (hηmin_le α hα_mem) (half_pos hε).le)
    · have hratio : w₁ α.degree / w₂ α.degree < ε / 4 := by
        have hM_d := hM α.degree (not_lt.1 hα)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos (Real.exp_pos _) (hw₂_pos _))] at hM_d
      have hnorm2 : ‖f - fPick q‖ ≤ 2 := (norm_sub_le f (fPick q)).trans (by
        linarith [show ‖f‖ ≤ 1 by simpa [S] using hf,
          show ‖fPick q‖ ≤ 1 by simpa [S] using hfPick_mem q])
      have hpd := (f - fPick q).norm_partialDerivVec_le α x; rw [RoumieuBanach.coe_sub] at hpd
      calc ‖partialDerivVec ℝ α (torusLift (f.1 - (fPick q).1)) x‖
          ≤ ‖f - fPick q‖ * w₁ α.degree := hpd
        _ ≤ 2 * ((ε / 4) * w₂ α.degree) := mul_le_mul hnorm2
            ((div_lt_iff₀ (hw₂_pos _)).1 hratio).le (Real.exp_pos _).le (by positivity)
        _ = (ε / 2) * w₂ α.degree := by ring
  exact (roumieuNorm_le_of_bound (by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hbd)).trans_lt
      (half_lt_self hε)

end BanachStepSpaces

end

end Ultradifferentiable
