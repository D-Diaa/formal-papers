/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Weighted
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Bounded
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Helffer–Sjöstrand Commutator Expansions and Affine Spectral Scaling

Affine spectral rescaling (`LinearPMap.affineRescale`, `LinearPMap.scaledSpectralOp`) for
unbounded self-adjoint `φ : H →ₗ.[ℂ] H` and bounded iterated commutator expansions of
`[A, f(s⁻¹(φ - α))]` in the weighted Helffer–Sjöstrand calculus (`Weighted.lean`), covering bounded
`T`, unbounded symmetric `A` with resolvent-invariant domain, symbols `f ∈ W^{n+1, 1}(ℝ)`, the
first-order `O(s⁻¹ ‖[V, φ]‖)` bound, and an explicit `EuclideanSpace ℂ (Fin 2)` witness.

## Main declarations

* **Affine scaling:** `affineRescale` (`_def`, `_domain`, `_apply`), `isSelfAdjoint_affineRescale`,
  `spectralPVM_affineRescale`, `resolvent_affineRescale`, `scaledSpectralOp` (`_def`,
  `_eq_integral_affineRescale`, `_apply_one`, `_mul`, `_star`), `norm_scaledSpectralOp_le`,
  `helfferSjostrandPowOp_affineRescale`.
* **Form commutators:** `HasBoundedCommutatorCLM` (`_def`, `.commutator_resolvent`),
  `HasBoundedFormCommutator` (`_def`, `.inner_commutator_resolvent`), `IsIteratedCommutatorSeq`
  (`_def`, `.shift`), `{commutator,inner_commutator}_resolvent_affineRescale_{right,left}`.
* **Expansions:** `hsCommutatorRem{Right,Left}` (`_def`), `integrable_hsCommutatorRem{Right,Left}`,
  `exists_norm_hsCommutatorRem_le`, `hsExpansion{Right,Left}Op` (`_def`, `_zero`),
  `commutator_scaledSpectralOp_expansion_{right,left}`,
  `inner_commutator_{scaledSpectralOp,borelFunc_affineRescale}_expansion_{right,left}`,
  `domain_le_borelFunc_affineRescale`, `commutator_scaledSpectralOp_firstOrder_eq`,
  `exists_norm_commutator_scaledSpectralOp_le`.
* **Witness:** `commutator_expansion_euclideanSpace_witness`.

## References

* W. Hunziker and I. M. Sigal, *Time-dependent scattering theory of $N$-body quantum systems*,
  Rev. Math. Phys. **12** (2000), no. 8, 1033–1084, Appendix B.
* B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de
  Harper*, Lecture Notes in Phys. 345, Springer (1989), 118–197.
* M. Dimassi and J. Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, London Math.
  Soc. Lecture Note Ser. 268, Cambridge University Press (1999), Chapter 8.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff BigOperators

namespace LinearPMap

open PaperLib.LinearPMap (continuousOn_resolvent_im_ne_zero helfferSjostrandOp
  helfferSjostrandOp_def helfferSjostrandPowOp helfferSjostrandPowOp_def)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### 1. Affine spectral rescaling -/

section AffineRescaling

variable [CompleteSpace H]

/-- The affine rescaling `s⁻¹ (φ - α)` of an unbounded self-adjoint operator `φ : H →ₗ.[ℂ] H`
via the unbounded Borel functional calculus of `r ↦ s⁻¹ * (r - α)`. -/
def affineRescale (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ) : H →ₗ.[ℂ] H :=
  φ.borelFunc hφ (fun r : ℝ ↦ s⁻¹ * (r - α))
    (measurable_const.mul (measurable_id.sub measurable_const))

/-- Explicit Borel-calculus formula for `LinearPMap.affineRescale`. -/
theorem affineRescale_def (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ) :
    affineRescale φ hφ s α = φ.borelFunc hφ (fun r : ℝ ↦ s⁻¹ * (r - α))
      (measurable_const.mul (measurable_id.sub measurable_const)) := rfl

/-- `affineRescale φ hφ s α` is self-adjoint for every `s, α : ℝ`. -/
theorem isSelfAdjoint_affineRescale (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ) :
    IsSelfAdjoint (affineRescale φ hφ s α) := isSelfAdjoint_borelFunc hφ _

/-- For `s ≠ 0`, `affineRescale φ hφ s α` has the same domain as `φ`. -/
theorem affineRescale_domain {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ) {s : ℝ} (hs : s ≠ 0)
    (α : ℝ) : (affineRescale φ hφ s α).domain = φ.domain := by
  ext x; rw [affineRescale_def, mem_borelFunc_domain_iff, mem_domain_iff_integrable_sq hφ]
  constructor <;> intro hint
  · refine ((hint.const_mul (2 * s ^ 2)).add (integrable_const (2 * α ^ 2))).mono'
      (continuous_pow 2).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg r)]
    have hlin : r = s * (s⁻¹ * (r - α)) + α := by field_simp [hs]; ring
    nlinarith [sq_nonneg (s * (s⁻¹ * (r - α)) - α), congrArg (· ^ 2) hlin]
  · refine ((hint.const_mul (2 * (s⁻¹) ^ 2)).add (integrable_const (2 * (s⁻¹ * α) ^ 2))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [show (s⁻¹ * (r - α)) ^ 2 = (s⁻¹ * r - s⁻¹ * α) ^ 2 by ring,
      sq_nonneg (s⁻¹ * r + s⁻¹ * α), mul_pow s⁻¹ r 2]

/-- Spectral projection-valued measure of `affineRescale φ hφ s α`. -/
theorem spectralPVM_affineRescale (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ) :
    (affineRescale φ hφ s α).spectralPVM (isSelfAdjoint_affineRescale φ hφ s α) =
      (φ.spectralPVM hφ).map (fun r : ℝ ↦ s⁻¹ * (r - α))
        (measurable_const.mul (measurable_id.sub measurable_const)) :=
  spectralPVM_borelFunc hφ _

private lemma im_affine_ne_zero {s : ℝ} (hs : 0 < s) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ((α : ℂ) + (s : ℂ) * z).im ≠ 0 := by
  simpa [Complex.add_im, Complex.mul_im] using mul_ne_zero hs.ne' hz

/-- Resolvent scaling: `(affineRescale φ hφ s α).resolvent z = s • φ.resolvent (α + s * z)`. -/
theorem resolvent_affineRescale {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {s : ℝ} (hs : 0 < s) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (affineRescale φ hφ s α).resolvent z = (s : ℂ) • φ.resolvent ((α : ℂ) + (s : ℂ) * z) := by
  have hw_im := im_affine_ne_zero hs α hz
  rw [affineRescale_def, borelFunc_resolvent hφ _ hz, ← spectralPVM_resolvent hφ hw_im,
    ← _root_.map_smul (φ.spectralPVM hφ).integral]
  congr 1; ext r
  simp only [BoundedBorelFunction.compStarAlgHom'_apply, resolventSymbol_apply,
    BoundedBorelFunction.smul_apply]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h1 : z - ((s⁻¹ * (r - α) : ℝ) : ℂ) ≠ 0 := fun h0 ↦ hz (by simpa using congrArg im h0)
  have h2 : (α : ℂ) + (s : ℂ) * z - (r : ℂ) ≠ 0 := fun h0 ↦ hw_im (by simpa using congrArg im h0)
  push_cast; field_simp [hsC, h1, h2]; ring

/-- Action of `affineRescale φ hφ s α` on `x ∈ φ.domain`: `s⁻¹ • (φ x - α • x)`. -/
theorem affineRescale_apply {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ) {s : ℝ} (hs : 0 < s)
    (α : ℝ) (x : φ.domain) :
    affineRescale φ hφ s α ⟨(x : H), (affineRescale_domain hφ hs.ne' α).symm ▸ x.2⟩ =
      ((s⁻¹ : ℝ) : ℂ) • (φ x - (α : ℂ) • (x : H)) := by
  set ψ := affineRescale φ hφ s α; have hψ := isSelfAdjoint_affineRescale φ hφ s α
  set w : ℂ := (α : ℂ) + (s : ℂ) * I
  have hw_im : w.im ≠ 0 := im_affine_ne_zero hs α (z := I) (by simp)
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  set y : H := w • (x : H) - φ x
  have hψ_res : ψ.resolvent I (((s⁻¹ : ℝ) : ℂ) • y) = (x : H) := by
    rw [resolvent_affineRescale hφ hs α (z := I) (by simp), _root_.smul_apply,
      ContinuousLinearMap.map_smul,
      resolvent_smul_sub_apply (hφ.mem_resolventSet_of_im_ne_zero hw_im) x,
      smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hsC, one_smul]
  have hsub := smul_sub_apply_resolvent hψ.I_mem_resolventSet (((s⁻¹ : ℝ) : ℂ) • y)
  have hdom_eq : (⟨ψ.resolvent I (((s⁻¹ : ℝ) : ℂ) • y),
      resolvent_mem_domain hψ.I_mem_resolventSet _⟩ : ψ.domain) =
      ⟨(x : H), (affineRescale_domain hφ hs.ne' α).symm ▸ x.2⟩ := Subtype.ext hψ_res
  rw [hdom_eq, hψ_res] at hsub; rw [eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsub).symm]
  have hcoeff : ((s⁻¹ : ℝ) : ℂ) * w = ((s⁻¹ : ℝ) : ℂ) * (α : ℂ) + I := by
    dsimp only [w]; rw [mul_add, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hsC, one_mul]
  rw [show ((s⁻¹ : ℝ) : ℂ) • y = (((s⁻¹ : ℝ) : ℂ) * w) • (x : H) - ((s⁻¹ : ℝ) : ℂ) • φ x by
    rw [smul_sub, smul_smul], hcoeff, add_smul, smul_sub, smul_smul]; abel

/-- The affine-scaled bounded Borel functional calculus `g ↦ g(s⁻¹ (φ - α))`. -/
def scaledSpectralOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ) :
    BoundedBorelFunction ℝ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (φ.spectralPVM hφ).integral.comp (BoundedBorelFunction.compStarAlgHom'
    (fun r : ℝ ↦ s⁻¹ * (r - α)) (measurable_const.mul (measurable_id.sub measurable_const)))

/-- Explicit formula for `LinearPMap.scaledSpectralOp`. -/
theorem scaledSpectralOp_def (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    (g : BoundedBorelFunction ℝ) :
    scaledSpectralOp φ hφ s α g = (φ.spectralPVM hφ).integral (BoundedBorelFunction.compStarAlgHom'
      (fun r : ℝ ↦ s⁻¹ * (r - α)) (measurable_const.mul (measurable_id.sub measurable_const)) g) :=
  rfl

/-- `scaledSpectralOp φ hφ s α` agrees with integration against
`(affineRescale φ hφ s α).spectralPVM`. -/
theorem scaledSpectralOp_eq_integral_affineRescale (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (s α : ℝ) (g : BoundedBorelFunction ℝ) :
    scaledSpectralOp φ hφ s α g =
      ((affineRescale φ hφ s α).spectralPVM (isSelfAdjoint_affineRescale φ hφ s α)).integral g := by
  rw [spectralPVM_affineRescale, ProjValMeasure.integral_map, scaledSpectralOp_def]

@[simp] theorem scaledSpectralOp_apply_one (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ) :
    scaledSpectralOp φ hφ s α 1 = 1 := map_one _

@[simp] theorem scaledSpectralOp_mul (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    (g₁ g₂ : BoundedBorelFunction ℝ) : scaledSpectralOp φ hφ s α (g₁ * g₂) =
      scaledSpectralOp φ hφ s α g₁ * scaledSpectralOp φ hφ s α g₂ := map_mul _ g₁ g₂

@[simp] theorem scaledSpectralOp_star (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    (g : BoundedBorelFunction ℝ) :
    scaledSpectralOp φ hφ s α (star g) = star (scaledSpectralOp φ hφ s α g) := map_star _ g

/-- Operator-norm bound for `scaledSpectralOp`: `‖scaledSpectralOp φ hφ s α g‖ ≤ M`. -/
theorem norm_scaledSpectralOp_le (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {g : BoundedBorelFunction ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ r : ℝ, ‖g r‖ ≤ M) :
    ‖scaledSpectralOp φ hφ s α g‖ ≤ M := by
  rw [scaledSpectralOp_def]
  exact (φ.spectralPVM hφ).norm_integral_le hM fun r ↦ by simpa using hg _

/-- Scaled weighted Helffer–Sjöstrand resolvent-power representation:
`helfferSjostrandPowOp (affineRescale φ hφ s α) f χ (ν + 1) p = (p!⁻¹) • f^(p)(s⁻¹(φ - α))`. -/
theorem helfferSjostrandPowOp_affineRescale {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (s α : ℝ) {ν p : ℕ} {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν p f)
    (hp : p ≤ ν) (hχ : IsHelfferSjostrandCutoff χ) :
    helfferSjostrandPowOp (affineRescale φ hφ s α) f χ (ν + 1) p =
      ((Nat.factorial p : ℝ)⁻¹ : ℂ) •
        scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv hf hp) := by
  rw [helfferSjostrandPowOp_eq_spectralPVM_weighted (isSelfAdjoint_affineRescale φ hφ s α) hf hp hχ,
    scaledSpectralOp_eq_integral_affineRescale]

end AffineRescaling

/-! ### 2. Bounded form commutators and iterated resolvent commutator expansions -/

section FormCommutators

/-- Bounded form commutator `[T, φ] = B` for `T : H →L[ℂ] H` and `φ : H →ₗ.[ℂ] H`. -/
def HasBoundedCommutatorCLM (φ : H →ₗ.[ℂ] H) (T B : H →L[ℂ] H) : Prop :=
  ∀ u v : φ.domain, ⟪(u : H), T (φ v)⟫_ℂ - ⟪φ u, T (v : H)⟫_ℂ = ⟪(u : H), B (v : H)⟫_ℂ

theorem hasBoundedCommutatorCLM_def (φ : H →ₗ.[ℂ] H) (T B : H →L[ℂ] H) :
    HasBoundedCommutatorCLM φ T B ↔
      ∀ u v : φ.domain,
        ⟪(u : H), T (φ v)⟫_ℂ - ⟪φ u, T (v : H)⟫_ℂ = ⟪(u : H), B (v : H)⟫_ℂ := Iff.rfl

/-- Bounded form commutator `[A, φ] = B` on `A.domain ∩ φ.domain`. -/
def HasBoundedFormCommutator (φ A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) : Prop :=
  ∀ (u v : H) (huA : u ∈ A.domain) (huφ : u ∈ φ.domain) (hvA : v ∈ A.domain) (hvφ : v ∈ φ.domain),
    ⟪A ⟨u, huA⟩, φ ⟨v, hvφ⟩⟫_ℂ - ⟪φ ⟨u, huφ⟩, A ⟨v, hvA⟩⟫_ℂ = ⟪u, B v⟫_ℂ

theorem hasBoundedFormCommutator_def (φ A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) :
    HasBoundedFormCommutator φ A B ↔
      ∀ (u v : H) (huA : u ∈ A.domain) (huφ : u ∈ φ.domain)
        (hvA : v ∈ A.domain) (hvφ : v ∈ φ.domain),
        ⟪A ⟨u, huA⟩, φ ⟨v, hvφ⟩⟫_ℂ - ⟪φ ⟨u, huφ⟩, A ⟨v, hvA⟩⟫_ℂ = ⟪u, B v⟫_ℂ := Iff.rfl

/-- Iterated bounded commutator sequence `[B k, φ] = B (k + 1)` for `1 ≤ k ≤ n`. -/
def IsIteratedCommutatorSeq (φ : H →ₗ.[ℂ] H) (B : ℕ → H →L[ℂ] H) (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → HasBoundedCommutatorCLM φ (B k) (B (k + 1))

theorem isIteratedCommutatorSeq_def (φ : H →ₗ.[ℂ] H) (B : ℕ → H →L[ℂ] H) (n : ℕ) :
    IsIteratedCommutatorSeq φ B n ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → HasBoundedCommutatorCLM φ (B k) (B (k + 1)) := Iff.rfl

/-- Shifting an iterated commutator sequence by `m` gives one for `l ↦ B (m + l)`. -/
theorem IsIteratedCommutatorSeq.shift {φ : H →ₗ.[ℂ] H} {B : ℕ → H →L[ℂ] H} {n m : ℕ}
    (hB : IsIteratedCommutatorSeq φ B n) (hm : 1 ≤ m) :
    IsIteratedCommutatorSeq φ (fun l ↦ B (m + l)) (n - m) := fun k _ _ ↦ by
  simpa only [Nat.add_assoc] using hB (m + k) (by omega) (by omega)

private theorem resolvent_commutator_induction_right {R : H →L[ℂ] H} {B : ℕ → H →L[ℂ] H}
    {s : ℝ} (n : ℕ) (hstep : ∀ k, 1 ≤ k → k ≤ n →
      B k ∘L R - R ∘L B k = ((s⁻¹ : ℝ) : ℂ) • (R ∘L B (k + 1) ∘L R)) :
    ((s⁻¹ : ℝ) : ℂ) • (R ∘L B 1 ∘L R) =
      (∑ k ∈ Finset.Icc 1 n, (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • ((R ^ (k + 1)) ∘L B k)) +
        (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • ((R ^ (n + 1)) ∘L B (n + 1) ∘L R) := by
  induction n with
  | zero => simp [pow_one]
  | succ m ih =>
    have hBR := eq_add_of_sub_eq' (hstep (m + 1) (Nat.succ_pos m) le_rfl)
    have hmul (X : H →L[ℂ] H) : (R ^ (m + 1)) ∘L (R ∘L X) = (R ^ (m + 2)) ∘L X := by
      rw [← ContinuousLinearMap.comp_assoc, show (R ^ (m + 1)) ∘L R = R ^ (m + 2) from
        (pow_succ R (m + 1)).symm]
    rw [ih fun k hk1 hkm ↦ hstep k hk1 (Nat.le_succ_of_le hkm),
      Finset.sum_Icc_succ_top (Nat.succ_pos m), add_assoc]
    congr 1; rw [hBR, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      hmul (B (m + 1)), hmul (B (m + 2) ∘L R), smul_add, smul_smul]
    congr 1; congr 1; rw [pow_succ]; push_cast; ring

private theorem resolvent_commutator_induction_left {R : H →L[ℂ] H} {B : ℕ → H →L[ℂ] H}
    {s : ℝ} (n : ℕ) (hstep : ∀ k, 1 ≤ k → k ≤ n →
      B k ∘L R - R ∘L B k = ((s⁻¹ : ℝ) : ℂ) • (R ∘L B (k + 1) ∘L R)) :
    ((s⁻¹ : ℝ) : ℂ) • (R ∘L B 1 ∘L R) =
      (∑ k ∈ Finset.Icc 1 n, ((-1 : ℂ) ^ (k - 1) * (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ)) •
          (B k ∘L (R ^ (k + 1)))) +
        ((-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)) •
          (R ∘L B (n + 1) ∘L (R ^ (n + 1))) := by
  induction n with
  | zero => simp [pow_one]
  | succ m ih =>
    have hRB : R ∘L B (m + 1) = B (m + 1) ∘L R - ((s⁻¹ : ℝ) : ℂ) • (R ∘L B (m + 2) ∘L R) :=
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (hstep (m + 1) (Nat.succ_pos m) le_rfl)).symm
    have hRpow : R ∘L (R ^ (m + 1)) = R ^ (m + 2) := (pow_succ' R (m + 1)).symm
    have hpow_step : R ∘L B (m + 1) ∘L (R ^ (m + 1)) =
        B (m + 1) ∘L (R ^ (m + 2)) - ((s⁻¹ : ℝ) : ℂ) • (R ∘L B (m + 2) ∘L (R ^ (m + 2))) := by
      rw [← ContinuousLinearMap.comp_assoc, hRB, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hRpow,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hRpow]
    rw [ih fun k hk1 hkm ↦ hstep k hk1 (Nat.le_succ_of_le hkm),
      Finset.sum_Icc_succ_top (Nat.succ_pos m), add_assoc]
    congr 1; rw [hpow_step, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 1
    exact congrArg (· • (R ∘L B (m + 2) ∘L (R ^ (m + 2))))
      (by rw [pow_succ (-1 : ℂ), pow_succ (s⁻¹ : ℝ)]; push_cast; ring)

variable [CompleteSpace H]

/-- **Bounded-operator resolvent commutator identity**:
`T ∘L φ.resolvent z - φ.resolvent z ∘L T = φ.resolvent z ∘L B ∘L φ.resolvent z`. -/
theorem HasBoundedCommutatorCLM.commutator_resolvent {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {T B : H →L[ℂ] H} (hTB : HasBoundedCommutatorCLM φ T B) {z : ℂ} (hz : z.im ≠ 0) :
    T ∘L φ.resolvent z - φ.resolvent z ∘L T = φ.resolvent z ∘L B ∘L φ.resolvent z := by
  have hz_res := hφ.mem_resolventSet_of_im_ne_zero hz
  have hz_star := hφ.conj_mem_resolventSet hz_res
  ext y; refine ext_inner_left ℂ fun x ↦ ?_
  set u : φ.domain := ⟨φ.resolvent (starRingEnd ℂ z) x, resolvent_mem_domain hz_star x⟩
  set v : φ.domain := ⟨φ.resolvent z y, resolvent_mem_domain hz_res y⟩
  have hadj := hφ.adjoint_resolvent hz_res
  have h1 : ⟪x, (T ∘L φ.resolvent z - φ.resolvent z ∘L T) y⟫_ℂ =
      ⟪(u : H), T (φ v)⟫_ℂ - ⟪φ u, T (v : H)⟫_ℂ := by
    rw [_root_.sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left (φ.resolvent z),
      hadj]
    change ⟪x, T (v : H)⟫_ℂ - ⟪(u : H), T y⟫_ℂ = _
    rw [← smul_sub_apply_resolvent hz_star x, ← smul_sub_apply_resolvent hz_res y,
      ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, inner_sub_left,
      inner_smul_left, inner_sub_right, inner_smul_right, starRingEnd_self_apply]; ring
  have h2 : ⟪x, (φ.resolvent z ∘L B ∘L φ.resolvent z) y⟫_ℂ = ⟪(u : H), B (v : H)⟫_ℂ := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (φ.resolvent z), hadj]
  rw [h1, h2, hTB u v]

/-- **Unbounded-operator resolvent commutator identity**: for `x, y : A.domain`,
`⟪A x, R y⟫ - ⟪x, R (A y)⟫ = ⟪x, (R ∘L B ∘L R) y⟫` where `R = φ.resolvent z`. -/
theorem HasBoundedFormCommutator.inner_commutator_resolvent {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : H →L[ℂ] H} (hAB : HasBoundedFormCommutator φ A B)
    {z : ℂ} (hz : z.im ≠ 0) (x y : A.domain) :
    ⟪A x, φ.resolvent z (y : H)⟫_ℂ - ⟪(x : H), φ.resolvent z (A y)⟫_ℂ =
      ⟪(x : H), (φ.resolvent z ∘L B ∘L φ.resolvent z) (y : H)⟫_ℂ := by
  have hz_res := hφ.mem_resolventSet_of_im_ne_zero hz
  have hz_star_im : (starRingEnd ℂ z).im ≠ 0 := by simpa using hz
  have hz_star := hφ.conj_mem_resolventSet hz_res
  set uH : H := φ.resolvent (starRingEnd ℂ z) (x : H); set vH : H := φ.resolvent z (y : H)
  have huφ := resolvent_mem_domain hz_star (x : H); have hvφ := resolvent_mem_domain hz_res (y : H)
  have huA := hinv (starRingEnd ℂ z) hz_star_im (x : H) x.2; have hvA := hinv z hz (y : H) y.2
  have hadj := hφ.adjoint_resolvent hz_res
  have hterm1 : ⟪A x, vH⟫_ℂ = z * ⟪uH, A ⟨vH, hvA⟩⟫_ℂ - ⟪φ ⟨uH, huφ⟩, A ⟨vH, hvA⟩⟫_ℂ := by
    rw [hAsym x ⟨vH, hvA⟩, ← smul_sub_apply_resolvent hz_star (x : H), inner_sub_left,
      inner_smul_left, starRingEnd_self_apply]
  have hterm2 : ⟪(x : H), φ.resolvent z (A y)⟫_ℂ =
      z * ⟪A ⟨uH, huA⟩, vH⟫_ℂ - ⟪A ⟨uH, huA⟩, φ ⟨vH, hvφ⟩⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left (φ.resolvent z), hadj]
    change ⟪uH, A y⟫_ℂ = _
    rw [← hAsym ⟨uH, huA⟩ y, ← smul_sub_apply_resolvent hz_res (y : H), inner_sub_right,
      inner_smul_right]
  have hrhs : ⟪(x : H), (φ.resolvent z ∘L B ∘L φ.resolvent z) (y : H)⟫_ℂ = ⟪uH, B vH⟫_ℂ := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (φ.resolvent z), hadj]
  rw [hterm1, hterm2, hAsym ⟨uH, huA⟩ ⟨vH, hvA⟩, hrhs, ← hAB uH vH huA huφ hvA hvφ]; ring

private lemma HasBoundedCommutatorCLM.commutator_resolvent_affineRescale {φ : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) {T B : H →L[ℂ] H} (hTB : HasBoundedCommutatorCLM φ T B)
    {s : ℝ} (hs : 0 < s) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    let R := (affineRescale φ hφ s α).resolvent z
    T ∘L R - R ∘L T = ((s⁻¹ : ℝ) : ℂ) • (R ∘L B ∘L R) := by
  intro R; dsimp only [R]
  rw [resolvent_affineRescale hφ hs α hz, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ← smul_sub,
    hTB.commutator_resolvent hφ (im_affine_ne_zero hs α hz)]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul]
  congr 1; have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [Complex.ofReal_inv]; field_simp [hsC]

/-- **Right-ordered iterated resolvent commutator expansion for bounded `T : H →L[ℂ] H`**. -/
theorem commutator_resolvent_affineRescale_right {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {T : H →L[ℂ] H} {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hT : HasBoundedCommutatorCLM φ T (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    {s : ℝ} (hs : 0 < s) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    let R := (affineRescale φ hφ s α).resolvent z
    T ∘L R - R ∘L T =
      (∑ k ∈ Finset.Icc 1 n, (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • ((R ^ (k + 1)) ∘L B k)) +
        (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • ((R ^ (n + 1)) ∘L B (n + 1) ∘L R) := by
  intro R; rw [hT.commutator_resolvent_affineRescale hφ hs α hz]
  exact resolvent_commutator_induction_right n fun k hk1 hkn ↦
    (hB k hk1 hkn).commutator_resolvent_affineRescale hφ hs α hz

/-- **Left-ordered iterated resolvent commutator expansion for bounded `T : H →L[ℂ] H`** with
exact alternating signs `(-1)^(k - 1)` and `(-1)^n`. -/
theorem commutator_resolvent_affineRescale_left {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {T : H →L[ℂ] H} {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hT : HasBoundedCommutatorCLM φ T (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    {s : ℝ} (hs : 0 < s) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    let R := (affineRescale φ hφ s α).resolvent z
    T ∘L R - R ∘L T =
      (∑ k ∈ Finset.Icc 1 n, ((-1 : ℂ) ^ (k - 1) * (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ)) •
          (B k ∘L (R ^ (k + 1)))) +
        ((-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)) •
          (R ∘L B (n + 1) ∘L (R ^ (n + 1))) := by
  intro R; rw [hT.commutator_resolvent_affineRescale hφ hs α hz]
  exact resolvent_commutator_induction_left n fun k hk1 hkn ↦
    (hB k hk1 hkn).commutator_resolvent_affineRescale hφ hs α hz

private lemma inner_commutator_resolvent_affineRescale_base {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B₁ : H →L[ℂ] H} (hAB : HasBoundedFormCommutator φ A B₁)
    {s : ℝ} (hs : 0 < s) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) (x y : A.domain) :
    let R := (affineRescale φ hφ s α).resolvent z
    ⟪A x, R (y : H)⟫_ℂ - ⟪(x : H), R (A y)⟫_ℂ =
      ⟪(x : H), (((s⁻¹ : ℝ) : ℂ) • (R ∘L B₁ ∘L R)) (y : H)⟫_ℂ := by
  intro R; dsimp only [R]; have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [resolvent_affineRescale hφ hs α hz]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    smul_smul, inner_smul_right, ← mul_sub,
    hAB.inner_commutator_resolvent hφ hAsym hinv (im_affine_ne_zero hs α hz) x y]
  congr 1; rw [Complex.ofReal_inv]; field_simp [hsC]

/-- **Right-ordered iterated resolvent commutator expansion for unbounded symmetric `A`**. -/
theorem inner_commutator_resolvent_affineRescale_right {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    {s : ℝ} (hs : 0 < s) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) (x y : A.domain) :
    let R := (affineRescale φ hφ s α).resolvent z
    ⟪A x, R (y : H)⟫_ℂ - ⟪(x : H), R (A y)⟫_ℂ =
      ⟪(x : H), ((∑ k ∈ Finset.Icc 1 n, (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • ((R ^ (k + 1)) ∘L B k)) +
        (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • ((R ^ (n + 1)) ∘L B (n + 1) ∘L R)) (y : H)⟫_ℂ := by
  intro R; rw [inner_commutator_resolvent_affineRescale_base hφ hAsym hinv hAB hs α hz x y,
    resolvent_commutator_induction_right n fun k hk1 hkn ↦
      (hB k hk1 hkn).commutator_resolvent_affineRescale hφ hs α hz]

/-- **Left-ordered iterated resolvent commutator expansion for unbounded symmetric `A`**. -/
theorem inner_commutator_resolvent_affineRescale_left {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    {s : ℝ} (hs : 0 < s) (α : ℝ) {z : ℂ} (hz : z.im ≠ 0) (x y : A.domain) :
    let R := (affineRescale φ hφ s α).resolvent z
    ⟪A x, R (y : H)⟫_ℂ - ⟪(x : H), R (A y)⟫_ℂ =
      ⟪(x : H), ((∑ k ∈ Finset.Icc 1 n,
          ((-1 : ℂ) ^ (k - 1) * (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ)) • (B k ∘L (R ^ (k + 1)))) +
        ((-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)) •
          (R ∘L B (n + 1) ∘L (R ^ (n + 1)))) (y : H)⟫_ℂ := by
  intro R; rw [inner_commutator_resolvent_affineRescale_base hφ hAsym hinv hAB hs α hz x y,
    resolvent_commutator_induction_left n fun k hk1 hkn ↦
      (hB k hk1 hkn).commutator_resolvent_affineRescale hφ hs α hz]

end FormCommutators

/-! ### 3. Helffer–Sjöstrand commutator remainders and `n`-th order expansions -/

section CommutatorExpansions

private lemma ae_im_ne_zero_comm : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 :=
  ae_iff.mpr (by simpa [not_not] using Complex.volume_setOf_im_eq 0)

private lemma aestronglyMeasurable_im_ne_zero {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hg : ContinuousOn g {z : ℂ | z.im ≠ 0}) : AEStronglyMeasurable g volume := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {z : ℂ | z.im ≠ 0}) (μ := volume)
    ae_im_ne_zero_comm]
  exact hg.aestronglyMeasurable (isOpen_ne.preimage Complex.continuous_im).measurableSet

private lemma dbarAlmostAnalyticExt_sub_comm {f g χ : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ) f) (hg : ContDiff ℝ (q + 1 : ℕ) g) (x y : ℝ) :
    dbarAlmostAnalyticExt (f - g) χ q x y =
      dbarAlmostAnalyticExt f χ q x y - dbarAlmostAnalyticExt g χ q x y := by
  have hd (k : ℕ) (hk : k ≤ q + 1) :
      iteratedDeriv k (f - g) x = iteratedDeriv k f x - iteratedDeriv k g x :=
    iteratedDeriv_sub (hf.of_le (by exact_mod_cast hk)).contDiffAt
      (hg.of_le (by exact_mod_cast hk)).contDiffAt
  have hsum : (∑ k ∈ Finset.range (q + 1),
      ((iteratedDeriv k (f - g) x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) =
      (∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) -
      (∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k g x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hd k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]; push_cast; ring
  rw [dbarAlmostAnalyticExt_def, dbarAlmostAnalyticExt_def, dbarAlmostAnalyticExt_def,
    hd (q + 1) le_rfl, hsum]; push_cast; ring

private lemma stdCutoff_nonneg_le_one (t : ℝ) :
    0 ≤ stdHelfferSjostrandCutoff t ∧ stdHelfferSjostrandCutoff t ≤ 1 := by
  rw [stdHelfferSjostrandCutoff_def]
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

private def bddCutoffSymbol {f : ℝ → ℝ} (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ r : ℝ, |f r| ≤ M) (R : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r ↦ (hsSpatialCutoff R f r : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (((isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff.continuous.comp
        (continuous_id.div_const R)).mul hf_cont).measurable))
    ⟨M, hM, fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, hsSpatialCutoff_def, abs_mul]
      have ⟨h0, h1⟩ := stdCutoff_nonneg_le_one (r / R); rw [abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hfM r)⟩

/-- Right-ordered Helffer–Sjöstrand commutator remainder operator:
`-(π⁻¹) • ∫ dbar f̃_q(z) • (R(z, ψ)^(n + 1) ∘L B ∘L R(z, ψ))`. -/
def hsCommutatorRemRight (ψ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (f χ : ℝ → ℝ) (q n : ℕ) :
    H →L[ℂ] H :=
  -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ, dbarAlmostAnalyticExt f χ q z.re z.im •
    (((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z)

theorem hsCommutatorRemRight_def (ψ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (f χ : ℝ → ℝ) (q n : ℕ) :
    hsCommutatorRemRight ψ B f χ q n = -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ,
      dbarAlmostAnalyticExt f χ q z.re z.im •
        (((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z) := rfl

/-- Left-ordered Helffer–Sjöstrand commutator remainder operator:
`-(π⁻¹) • ∫ dbar f̃_q(z) • (R(z, ψ) ∘L B ∘L R(z, ψ)^(n + 1))`. -/
def hsCommutatorRemLeft (ψ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (f χ : ℝ → ℝ) (q n : ℕ) :
    H →L[ℂ] H :=
  -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ, dbarAlmostAnalyticExt f χ q z.re z.im •
    (ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1)))

theorem hsCommutatorRemLeft_def (ψ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (f χ : ℝ → ℝ) (q n : ℕ) :
    hsCommutatorRemLeft ψ B f χ q n = -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ,
      dbarAlmostAnalyticExt f χ q z.re z.im •
        (ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1))) := rfl

variable [CompleteSpace H]

private lemma ae_norm_rem_le {ψ : H →ₗ.[ℂ] H} (hψ : IsSelfAdjoint ψ) (B : H →L[ℂ] H)
    (f χ : ℝ → ℝ) (q n : ℕ) (isRight : Bool) : ∀ᵐ z : ℂ ∂volume,
      ‖dbarAlmostAnalyticExt f χ q z.re z.im •
          (if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z
           else ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1)))‖ ≤
        ‖B‖ * (‖dbarAlmostAnalyticExt f χ q z.re z.im‖ * |z.im|⁻¹ ^ (n + 1 + 1)) := by
  filter_upwards [ae_im_ne_zero_comm] with z hz
  have hr : ‖ψ.resolvent z‖ ≤ |z.im|⁻¹ := hψ.norm_resolvent_le hz
  have hpow : ‖(ψ.resolvent z) ^ (n + 1)‖ ≤ |z.im|⁻¹ ^ (n + 1) :=
    (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hr (n + 1))
  have h3 (X Y : H →L[ℂ] H) {a b : ℕ} (hX : ‖X‖ ≤ |z.im|⁻¹ ^ a) (hY : ‖Y‖ ≤ |z.im|⁻¹ ^ b) :
      ‖X ∘L B ∘L Y‖ ≤ ‖B‖ * |z.im|⁻¹ ^ (a + b) :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans <|
      (mul_le_mul hX (mul_le_mul_of_nonneg_left hY (norm_nonneg B))
        (by positivity) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hcomp : ‖if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z
        else ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1))‖ ≤
      ‖B‖ * |z.im|⁻¹ ^ (n + 1 + 1) := by
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simpa [add_comm] using h3 _ _ (a := 1) (by simpa using hr) hpow
    · exact h3 _ _ (b := 1) hpow (by simpa using hr)
  rw [norm_smul]; exact (mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)).trans_eq (by ring)

private lemma integrable_hsCommutatorRem_aux {ψ : H →ₗ.[ℂ] H} (hψ : IsSelfAdjoint ψ)
    (B : H →L[ℂ] H) {ν n : ℕ} {f χ : ℝ → ℝ} (hn : n + 1 ≤ ν)
    (hf : IsWeightedHelfferSjostrandSymbol ν (n + 1) f) (hχ : IsHelfferSjostrandCutoff χ)
    (isRight : Bool) : Integrable (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im •
      (if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z
       else ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1)))) := by
  have hdbar : ContinuousOn (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im)
      {z : ℂ | z.im ≠ 0} :=
    ((continuous_dbarAlmostAnalyticExt hf.contDiff hχ).comp
      (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn
  have hres := continuousOn_resolvent_im_ne_zero hψ
  have hcont : ContinuousOn (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im •
      (if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z
       else ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1)))) {z : ℂ | z.im ≠ 0} := by
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hdbar.smul (hres.mul (continuousOn_const.mul (hres.pow (n + 1))))
    · exact hdbar.smul ((hres.pow (n + 1)).mul (continuousOn_const.mul hres))
  exact ((integrable_norm_dbarAlmostAnalyticExt_weighted hn hf hχ).const_mul ‖B‖).mono'
    (aestronglyMeasurable_im_ne_zero hcont) <| by
      filter_upwards [ae_norm_rem_le hψ B f χ (ν + 1) n isRight] with z hz
      simpa [inv_pow] using hz

/-- Bochner integrability of the right-ordered commutator remainder integrand. -/
theorem integrable_hsCommutatorRemRight {ψ : H →ₗ.[ℂ] H} (hψ : IsSelfAdjoint ψ) (B : H →L[ℂ] H)
    {ν n : ℕ} {f χ : ℝ → ℝ} (hn : n + 1 ≤ ν)
    (hf : IsWeightedHelfferSjostrandSymbol ν (n + 1) f) (hχ : IsHelfferSjostrandCutoff χ) :
    Integrable (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im •
      (((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z)) := by
  simpa using integrable_hsCommutatorRem_aux hψ B hn hf hχ true

/-- Bochner integrability of the left-ordered commutator remainder integrand. -/
theorem integrable_hsCommutatorRemLeft {ψ : H →ₗ.[ℂ] H} (hψ : IsSelfAdjoint ψ) (B : H →L[ℂ] H)
    {ν n : ℕ} {f χ : ℝ → ℝ} (hn : n + 1 ≤ ν)
    (hf : IsWeightedHelfferSjostrandSymbol ν (n + 1) f) (hχ : IsHelfferSjostrandCutoff χ) :
    Integrable (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im •
      (ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1)))) := by
  simpa using integrable_hsCommutatorRem_aux hψ B hn hf hχ false

/-- Uniform remainder bound: `‖Rem_left‖ + ‖Rem_right‖ ≤ C * ‖B‖ * hsWeightedNorm ν (n + 1) f`. -/
theorem exists_norm_hsCommutatorRem_le {ν n : ℕ} {χ : ℝ → ℝ}
    (hn : n + 1 ≤ ν) (hχ : IsHelfferSjostrandCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      [CompleteSpace H'] {ψ : H' →ₗ.[ℂ] H'}, IsSelfAdjoint ψ → ∀ (B : H' →L[ℂ] H')
      ⦃f : ℝ → ℝ⦄, IsWeightedHelfferSjostrandSymbol ν (n + 1) f →
        ‖hsCommutatorRemLeft ψ B f χ (ν + 1) n‖ +
          ‖hsCommutatorRemRight ψ B f χ (ν + 1) n‖ ≤
          C * ‖B‖ * hsWeightedNorm ν (n + 1) f := by
  obtain ⟨C₀, hC₀, hbd⟩ := integral_norm_dbarAlmostAnalyticExt_weighted_le hn hχ
  refine ⟨2 * Real.pi⁻¹ * C₀, by positivity, fun {H'} _ _ _ ψ hψ B f hf ↦ ?_⟩
  have hpi : ‖-(Real.pi⁻¹ : ℂ)‖ = Real.pi⁻¹ := by
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hbound (isRight : Bool) : ‖-(Real.pi⁻¹ : ℂ) • ∫ z : ℂ,
      dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im •
        (if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z
         else ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1)))‖ ≤
      Real.pi⁻¹ * C₀ * ‖B‖ * hsWeightedNorm ν (n + 1) f := by
    rw [norm_smul, hpi]
    have hi := (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae (integrable_hsCommutatorRem_aux hψ B hn hf hχ isRight).norm
        ((integrable_norm_dbarAlmostAnalyticExt_weighted hn hf hχ).const_mul ‖B‖)
        (by filter_upwards [ae_norm_rem_le hψ B f χ (ν + 1) n isRight] with z hz
            simpa [inv_pow] using hz)).trans_eq (integral_const_mul _ _)
    exact (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left (hbd hf)
      (norm_nonneg B))) (inv_nonneg.mpr Real.pi_pos.le)).trans_eq (by ring)
  rw [hsCommutatorRemLeft_def, hsCommutatorRemRight_def]
  have hL := hbound false; have hR := hbound true
  simp only [Bool.false_eq_true, ↓reduceIte] at hL hR; linarith

private lemma hsCommutatorRem_sub {ψ : H →ₗ.[ℂ] H} (hψ : IsSelfAdjoint ψ) (B : H →L[ℂ] H)
    {ν n : ℕ} {f g χ : ℝ → ℝ} (hn : n + 1 ≤ ν)
    (hf : IsWeightedHelfferSjostrandSymbol ν (n + 1) f)
    (hg : IsWeightedHelfferSjostrandSymbol ν (n + 1) g) (hχ : IsHelfferSjostrandCutoff χ) :
    (hsCommutatorRemRight ψ B f χ (ν + 1) n - hsCommutatorRemRight ψ B g χ (ν + 1) n =
      hsCommutatorRemRight ψ B (f - g) χ (ν + 1) n) ∧
    (hsCommutatorRemLeft ψ B f χ (ν + 1) n - hsCommutatorRemLeft ψ B g χ (ν + 1) n =
      hsCommutatorRemLeft ψ B (f - g) χ (ν + 1) n) := by
  have hsub (isRight : Bool) : -(Real.pi⁻¹ : ℂ) • (∫ z : ℂ, dbarAlmostAnalyticExt f χ (ν + 1) z.re
        z.im • (if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z
          else ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1)))) -
      -(Real.pi⁻¹ : ℂ) • (∫ z : ℂ, dbarAlmostAnalyticExt g χ (ν + 1) z.re z.im •
        (if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z
          else ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1)))) =
      -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ, dbarAlmostAnalyticExt (f - g) χ (ν + 1) z.re z.im •
        (if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B ∘L ψ.resolvent z
          else ψ.resolvent z ∘L B ∘L ((ψ.resolvent z) ^ (n + 1))) := by
    rw [← smul_sub, ← integral_sub (integrable_hsCommutatorRem_aux hψ B hn hf hχ isRight)
      (integrable_hsCommutatorRem_aux hψ B hn hg hχ isRight)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [dbarAlmostAnalyticExt_sub_comm hf.contDiff hg.contDiff, sub_smul]
  rw [hsCommutatorRemRight_def, hsCommutatorRemRight_def, hsCommutatorRemRight_def,
    hsCommutatorRemLeft_def, hsCommutatorRemLeft_def, hsCommutatorRemLeft_def]
  have h1 := hsub true; have h2 := hsub false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; exact ⟨h1, h2⟩

private lemma tendsto_hsCommutatorRem_hsSpatialCutoff {ψ : H →ₗ.[ℂ] H} (hψ : IsSelfAdjoint ψ)
    (B : H →L[ℂ] H) {ν n : ℕ} {f χ : ℝ → ℝ} (hn : n + 1 ≤ ν)
    (hf : IsWeightedHelfferSjostrandSymbol ν (n + 1) f) (hχ : IsHelfferSjostrandCutoff χ) :
    Tendsto (fun R : ℝ ↦ hsCommutatorRemRight ψ B (hsSpatialCutoff R f) χ (ν + 1) n) atTop
        (𝓝 (hsCommutatorRemRight ψ B f χ (ν + 1) n)) ∧
      Tendsto (fun R : ℝ ↦ hsCommutatorRemLeft ψ B (hsSpatialCutoff R f) χ (ν + 1) n) atTop
        (𝓝 (hsCommutatorRemLeft ψ B f χ (ν + 1) n)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_hsCommutatorRem_le hn hχ
  have hlim : Tendsto (fun R : ℝ ↦ C * ‖B‖ * hsWeightedNorm ν (n + 1) (hsSpatialCutoff R f - f))
      atTop (𝓝 0) := by
    simpa using (tendsto_hsWeightedNorm_hsSpatialCutoff_sub hf).const_mul (C * ‖B‖)
  constructor <;> rw [tendsto_iff_norm_sub_tendsto_zero] <;> refine squeeze_zero_norm' ?_ hlim <;>
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR1 <;>
    have hfR := isWeightedHelfferSjostrandSymbol_hsSpatialCutoff (zero_lt_one.trans_le hR1)
      hf.contDiff (n + 1) <;>
    have hbd := hC hψ B (hfR.sub hf) <;> rw [Real.norm_of_nonneg (norm_nonneg _)]
  · rw [(hsCommutatorRem_sub hψ B hn hfR hf hχ).1]
    linarith [norm_nonneg (hsCommutatorRemLeft ψ B (hsSpatialCutoff R f - f) χ (ν + 1) n)]
  · rw [(hsCommutatorRem_sub hψ B hn hfR hf hχ).2]
    linarith [norm_nonneg (hsCommutatorRemRight ψ B (hsSpatialCutoff R f - f) χ (ν + 1) n)]

/-- Canonical bounded right-ordered commutator expansion operator of order `n`. -/
def hsExpansionRightOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (B : ℕ → H →L[ℂ] H)
    (s α : ℝ) {ν : ℕ} (n : ℕ) (hn : n + 1 ≤ ν) {f : ℝ → ℝ} (χ : ℝ → ℝ)
    (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) : H →L[ℂ] H :=
  (∑ k ∈ (Finset.Icc 1 n).attach, ((((s⁻¹ : ℝ) ^ k.1 / (Nat.factorial k.1 : ℝ) : ℝ) : ℂ) •
    (scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv (hf.mono_order (Finset.mem_Icc.mp k.2).1)
      (by have := (Finset.mem_Icc.mp k.2).2; omega)) ∘L B k.1))) +
    (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) •
      hsCommutatorRemRight (affineRescale φ hφ s α) (B (n + 1)) f χ (ν + 1) n

/-- Canonical bounded left-ordered commutator expansion operator of order `n` (with alternating
signs `(-1)^(k - 1)` for `1 ≤ k ≤ n` and `(-1)^n` for the remainder). -/
def hsExpansionLeftOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (B : ℕ → H →L[ℂ] H)
    (s α : ℝ) {ν : ℕ} (n : ℕ) (hn : n + 1 ≤ ν) {f : ℝ → ℝ} (χ : ℝ → ℝ)
    (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) : H →L[ℂ] H :=
  (∑ k ∈ (Finset.Icc 1 n).attach,
    ((-1 : ℂ) ^ (k.1 - 1) * (((s⁻¹ : ℝ) ^ k.1 / (Nat.factorial k.1 : ℝ) : ℝ) : ℂ)) •
      (B k.1 ∘L scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
        (hf.mono_order (Finset.mem_Icc.mp k.2).1) (by have := (Finset.mem_Icc.mp k.2).2; omega)))) +
    ((-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)) •
      hsCommutatorRemLeft (affineRescale φ hφ s α) (B (n + 1)) f χ (ν + 1) n

theorem hsExpansionRightOp_def (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (B : ℕ → H →L[ℂ] H)
    (s α : ℝ) {ν : ℕ} (n : ℕ) (hn : n + 1 ≤ ν) {f : ℝ → ℝ} (χ : ℝ → ℝ)
    (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) :
    hsExpansionRightOp φ hφ B s α n hn χ hf =
      (∑ k ∈ (Finset.Icc 1 n).attach, ((((s⁻¹ : ℝ) ^ k.1 / (Nat.factorial k.1 : ℝ) : ℝ) : ℂ) •
        (scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
          (hf.mono_order (Finset.mem_Icc.mp k.2).1) (by have := (Finset.mem_Icc.mp k.2).2; omega))
          ∘L B k.1))) + (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) •
          hsCommutatorRemRight (affineRescale φ hφ s α) (B (n + 1)) f χ (ν + 1) n := rfl

theorem hsExpansionLeftOp_def (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (B : ℕ → H →L[ℂ] H)
    (s α : ℝ) {ν : ℕ} (n : ℕ) (hn : n + 1 ≤ ν) {f : ℝ → ℝ} (χ : ℝ → ℝ)
    (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) :
    hsExpansionLeftOp φ hφ B s α n hn χ hf =
      (∑ k ∈ (Finset.Icc 1 n).attach,
        ((-1 : ℂ) ^ (k.1 - 1) * (((s⁻¹ : ℝ) ^ k.1 / (Nat.factorial k.1 : ℝ) : ℝ) : ℂ)) •
          (B k.1 ∘L scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
            (hf.mono_order (Finset.mem_Icc.mp k.2).1)
            (by have := (Finset.mem_Icc.mp k.2).2; omega)))) +
        ((-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)) •
          hsCommutatorRemLeft (affineRescale φ hφ s α) (B (n + 1)) f χ (ν + 1) n := rfl

@[simp] theorem hsExpansionRightOp_zero (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (B : ℕ → H →L[ℂ] H) (s α : ℝ) {ν : ℕ} (hν : 1 ≤ ν) {f : ℝ → ℝ} (χ : ℝ → ℝ)
    (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) :
    hsExpansionRightOp φ hφ B s α 0 hν χ hf =
      ((s⁻¹ : ℝ) : ℂ) • hsCommutatorRemRight (affineRescale φ hφ s α) (B 1) f χ (ν + 1) 0 := by
  rw [hsExpansionRightOp_def, show (Finset.Icc 1 0).attach = ∅ by simp,
    Finset.sum_empty, zero_add, pow_one]

private def hsExpIntegrand (ψ : H →ₗ.[ℂ] H) (B : ℕ → H →L[ℂ] H) (s : ℝ) (n : ℕ)
    (isRight : Bool) (z : ℂ) : H →L[ℂ] H :=
  if isRight then
    (∑ k ∈ Finset.Icc 1 n, (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) • (((ψ.resolvent z) ^ (k + 1)) ∘L B k)) +
      (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) • (((ψ.resolvent z) ^ (n + 1)) ∘L B (n + 1) ∘L ψ.resolvent z)
  else
    (∑ k ∈ Finset.Icc 1 n, ((-1 : ℂ) ^ (k - 1) * (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ)) •
      (B k ∘L ((ψ.resolvent z) ^ (k + 1)))) + ((-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)) •
      (ψ.resolvent z ∘L B (n + 1) ∘L ((ψ.resolvent z) ^ (n + 1)))

private lemma integrable_and_integral_hs_expansion {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ} (hn : n + 1 ≤ ν) (s α : ℝ)
    {g χ : ℝ → ℝ} (hg : IsWeightedHelfferSjostrandSymbol ν 1 g) (hχ : IsHelfferSjostrandCutoff χ)
    (isRight : Bool) :
    Integrable (fun z : ℂ ↦ dbarAlmostAnalyticExt g χ (ν + 1) z.re z.im •
        hsExpIntegrand (affineRescale φ hφ s α) B s n isRight z) ∧
      -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ, dbarAlmostAnalyticExt g χ (ν + 1) z.re z.im •
          hsExpIntegrand (affineRescale φ hφ s α) B s n isRight z =
        if isRight then hsExpansionRightOp φ hφ B s α n hn χ hg
        else hsExpansionLeftOp φ hφ B s α n hn χ hg := by
  set ψ := affineRescale φ hφ s α; have hψ : IsSelfAdjoint ψ := isSelfAdjoint_affineRescale φ hφ s α
  let coeff (k : ℕ) : ℂ :=
    if isRight then (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ) else (-1 : ℂ) ^ (k - 1) * (((s⁻¹ : ℝ) ^ k : ℝ) : ℂ)
  let mkTerm (k : ℕ) (X : H →L[ℂ] H) : H →L[ℂ] H := if isRight then X ∘L B k else B k ∘L X
  let Lcomp (k : ℕ) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    if isRight then (ContinuousLinearMap.compL ℂ H H H).flip (B k)
    else ContinuousLinearMap.compL ℂ H H H (B k)
  have hL (k : ℕ) (X : H →L[ℂ] H) : Lcomp k X = mkTerm k X := by cases isRight <;> rfl
  let termFn (k : ℕ) (z : ℂ) : H →L[ℂ] H :=
    coeff k • mkTerm k (dbarAlmostAnalyticExt g χ (ν + 1) z.re z.im • ((ψ.resolvent z) ^ (k + 1)))
  let remFn (z : ℂ) : H →L[ℂ] H :=
    (if isRight then (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)
     else (-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)) •
      (dbarAlmostAnalyticExt g χ (ν + 1) z.re z.im •
        (if isRight then ((ψ.resolvent z) ^ (n + 1)) ∘L B (n + 1) ∘L ψ.resolvent z
         else ψ.resolvent z ∘L B (n + 1) ∘L ((ψ.resolvent z) ^ (n + 1))))
  have hint_k (k : ℕ) (hk : k ∈ Finset.Icc 1 n) : Integrable (termFn k) := by
    have hi := integrable_dbarAlmostAnalyticExt_smul_resolvent_pow_weighted hψ
      (by have := (Finset.mem_Icc.mp hk).2; omega : k ≤ ν)
      (hg.mono_order (Finset.mem_Icc.mp hk).1) hχ
    exact (((Lcomp k).integrable_comp hi).smul (coeff k)).congr <|
      Eventually.of_forall fun z ↦ by simp [termFn, hL]
  have hint_rem : Integrable remFn := by
    cases isRight <;> simp only [remFn, Bool.false_eq_true, ↓reduceIte]
    · exact Integrable.smul ((-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ))
        (integrable_hsCommutatorRemLeft hψ (B (n + 1)) hn (hg.mono_order (Nat.succ_pos n)) hχ)
    · exact Integrable.smul (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)
        (integrable_hsCommutatorRemRight hψ (B (n + 1)) hn (hg.mono_order (Nat.succ_pos n)) hχ)
  have hrew : (fun z : ℂ ↦ dbarAlmostAnalyticExt g χ (ν + 1) z.re z.im •
      hsExpIntegrand ψ B s n isRight z) =
      fun z : ℂ ↦ (∑ k ∈ Finset.Icc 1 n, termFn k z) + remFn z := by
    funext z; dsimp only [hsExpIntegrand, termFn, remFn, coeff, mkTerm]
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [smul_add, Finset.smul_sum, smul_comm] <;>
      refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
    · rw [smul_comm, ContinuousLinearMap.comp_smul]
    · rw [smul_comm, ContinuousLinearMap.smul_comp]
  refine ⟨hrew ▸ (integrable_finsetSum _ hint_k).add hint_rem, ?_⟩
  rw [hrew, integral_add (integrable_finsetSum _ hint_k) hint_rem,
    integral_finsetSum (Finset.Icc 1 n) hint_k, smul_add, Finset.smul_sum]
  have hsum_eq : (∑ k ∈ Finset.Icc 1 n, -(Real.pi⁻¹ : ℂ) • ∫ z : ℂ, termFn k z) =
      ∑ k ∈ (Finset.Icc 1 n).attach, (coeff k.1 / (Nat.factorial k.1 : ℂ)) •
        mkTerm k.1 (scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
          (hg.mono_order (Finset.mem_Icc.mp k.2).1)
          (by have := (Finset.mem_Icc.mp k.2).2; omega))) := by
    rw [← Finset.sum_attach (Finset.Icc 1 n)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
    have hkn : k.1 ≤ ν := by have := (Finset.mem_Icc.mp k.2).2; omega
    have hcomm := (Lcomp k.1).integral_comp_comm
      (integrable_dbarAlmostAnalyticExt_smul_resolvent_pow_weighted hψ hkn (hg.mono_order hk1) hχ)
    simp only [hL] at hcomm
    rw [show termFn k.1 = fun z ↦ coeff k.1 • mkTerm k.1
        (dbarAlmostAnalyticExt g χ (ν + 1) z.re z.im • ((ψ.resolvent z) ^ (k.1 + 1))) from rfl,
      integral_smul, hcomm, smul_comm, ← hL, ← ContinuousLinearMap.map_smul, hL,
      ← helfferSjostrandPowOp_def,
      helfferSjostrandPowOp_affineRescale hφ s α (hg.mono_order hk1) hkn hχ,
      ← hL, ContinuousLinearMap.map_smul, hL, smul_smul, div_eq_mul_inv,
      show ((Nat.factorial k.1 : ℝ)⁻¹ : ℂ) = ((Nat.factorial k.1 : ℂ)⁻¹) by push_cast; rfl,
      mul_comm (coeff k.1) _]
  cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [hsExpansionLeftOp_def]; refine congrArg₂ (· + ·) ?_ ?_
    · rw [hsum_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [coeff, Bool.false_eq_true, ↓reduceIte, mkTerm]; congr 1; push_cast; ring
    · dsimp only [remFn]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [integral_smul, smul_comm, ← hsCommutatorRemLeft_def]
  · rw [hsExpansionRightOp_def]; refine congrArg₂ (· + ·) ?_ ?_
    · rw [hsum_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [coeff, ↓reduceIte, mkTerm]; congr 1; push_cast; ring
    · dsimp only [remFn]; simp only [↓reduceIte]
      rw [integral_smul, smul_comm, ← hsCommutatorRemRight_def]

private def bddRealSymbol {f : ℝ → ℝ} (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ r : ℝ, |f r| ≤ M) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
    (Complex.continuous_ofReal.measurable.comp hf_cont.measurable)
    ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩

private lemma tendsto_scaledSpectralOp_hsSpatialCutoff_bdd {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (s α : ℝ) {f : ℝ → ℝ} (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ r : ℝ, |f r| ≤ M) (x : H) :
    Tendsto (fun R : ℝ ↦ scaledSpectralOp φ hφ s α (bddCutoffSymbol hf_cont hM hfM R) x)
      atTop (𝓝 (scaledSpectralOp φ hφ s α (bddRealSymbol hf_cont hM hfM) x)) := by
  simp_rw [scaledSpectralOp_eq_integral_affineRescale]
  refine ((affineRescale φ hφ s α).spectralPVM
    (isSelfAdjoint_affineRescale φ hφ s α)).tendsto_integral_apply_filter_of_dominated_convergence
    (M := M) (Eventually.of_forall fun R ↦ Eventually.of_forall fun r ↦ ?_)
    (Eventually.of_forall fun r ↦ ?_) x
  · rw [bddCutoffSymbol, BoundedBorelFunction.ofFunction_apply, Complex.norm_real, Real.norm_eq_abs,
      hsSpatialCutoff_def, abs_mul]
    have ⟨h0, h1⟩ := stdCutoff_nonneg_le_one (r / R); rw [abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hfM r)
  · refine tendsto_atTop_of_eventually_const (i₀ := |r| + 1) fun R hR ↦ ?_
    have hR_pos : 0 < R := by linarith [abs_nonneg r]
    have h1 : |r / R| ≤ 1 := by rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]; linarith
    simp [bddRealSymbol, bddCutoffSymbol, hsSpatialCutoff_def,
      stdHelfferSjostrandCutoff_of_abs_le_one h1]

private lemma helfferSjostrandOp_cutoff_eq_scaledSpectralOp {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (s α : ℝ) {ν : ℕ} {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M) (hχ : IsHelfferSjostrandCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    helfferSjostrandOp (affineRescale φ hφ s α) (hsSpatialCutoff R f) χ (ν + 1) =
      scaledSpectralOp φ hφ s α (bddCutoffSymbol hf.contDiff.continuous hM hfM R) := by
  rw [helfferSjostrandOp_eq_spectralPVM_weighted (isSelfAdjoint_affineRescale φ hφ s α)
    (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0) hχ,
    ← scaledSpectralOp_eq_integral_affineRescale]; congr 1; ext r; simp [bddCutoffSymbol]

private lemma tendsto_scaledSpectralOp_deriv_hsSpatialCutoff {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (s α : ℝ) {ν k : ℕ} {f χ : ℝ → ℝ} (hk : k ≤ ν)
    (hf : IsWeightedHelfferSjostrandSymbol ν k f) (hχ : IsHelfferSjostrandCutoff χ) :
    Tendsto (fun R : ℝ ↦ if hR : 0 < R then scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
      (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff k) hk) else 0)
      atTop (𝓝 (scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv hf hk))) := by
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hinv_k : (Nat.factorial k : ℂ) * ((Nat.factorial k : ℝ)⁻¹ : ℂ) = 1 := by
    push_cast; field_simp [hfac]
  have hscaled := (tendsto_helfferSjostrandPowOp_hsSpatialCutoff
    (isSelfAdjoint_affineRescale φ hφ s α) hk hf hχ).const_smul (Nat.factorial k : ℂ)
  rw [helfferSjostrandPowOp_affineRescale hφ s α hf hk hχ, smul_smul, hinv_k, one_smul] at hscaled
  refine hscaled.congr' ?_; filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  change 0 < R at hR
  rw [dite_eq_left hR, helfferSjostrandPowOp_affineRescale hφ s α
    (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff k) hk hχ,
    smul_smul, hinv_k, one_smul]

private lemma tendsto_hsExpansionOp_hsSpatialCutoff {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (B : ℕ → H →L[ℂ] H) (s α : ℝ) {ν n : ℕ} (hn : n + 1 ≤ ν)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) (hχ : IsHelfferSjostrandCutoff χ)
    (isRight : Bool) :
    Tendsto (fun R : ℝ ↦ if hR : 0 < R then
        if isRight then hsExpansionRightOp φ hφ B s α n hn χ
          (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 1)
        else hsExpansionLeftOp φ hφ B s α n hn χ
          (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 1) else 0)
      atTop (𝓝 (if isRight then hsExpansionRightOp φ hφ B s α n hn χ hf
        else hsExpansionLeftOp φ hφ B s α n hn χ hf)) := by
  have hlim_rem := tendsto_hsCommutatorRem_hsSpatialCutoff (isSelfAdjoint_affineRescale φ hφ s α)
    (B (n + 1)) hn (hf.mono_order (Nat.succ_pos n)) hχ
  let c (k : ℕ) : ℂ := (if isRight then 1 else (-1 : ℂ) ^ (k - 1)) *
    (((s⁻¹ : ℝ) ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)
  let L (k : ℕ) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    if isRight then (ContinuousLinearMap.compL ℂ H H H).flip (B k)
    else ContinuousLinearMap.compL ℂ H H H (B k)
  let crems : ℂ := if isRight then (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)
    else (-1 : ℂ) ^ n * (((s⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)
  let rem (R : ℝ) : H →L[ℂ] H := crems • (if isRight then hsCommutatorRemRight
      (affineRescale φ hφ s α) (B (n + 1)) (hsSpatialCutoff R f) χ (ν + 1) n
    else hsCommutatorRemLeft (affineRescale φ hφ s α) (B (n + 1)) (hsSpatialCutoff R f) χ (ν + 1) n)
  have hlim_rem' : Tendsto rem atTop (𝓝 (crems • if isRight then hsCommutatorRemRight
      (affineRescale φ hφ s α) (B (n + 1)) f χ (ν + 1) n
    else hsCommutatorRemLeft (affineRescale φ hφ s α) (B (n + 1)) f χ (ν + 1) n)) := by
    cases isRight <;> [exact hlim_rem.2.const_smul _; exact hlim_rem.1.const_smul _]
  have hsum : Tendsto (fun R : ℝ ↦ (∑ k ∈ (Finset.Icc 1 n).attach, c k.1 • L k.1
      (if hR : 0 < R then scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
        (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff k.1)
        (by have := (Finset.mem_Icc.mp k.2).2; omega)) else 0)) + rem R)
      atTop (𝓝 (if isRight then hsExpansionRightOp φ hφ B s α n hn χ hf
        else hsExpansionLeftOp φ hφ B s α n hn χ hf)) := by
    have hgoal : (if isRight then hsExpansionRightOp φ hφ B s α n hn χ hf
          else hsExpansionLeftOp φ hφ B s α n hn χ hf) =
        (∑ k ∈ (Finset.Icc 1 n).attach, c k.1 • L k.1 (scaledSpectralOp φ hφ s α
          (boundedBorelIteratedDeriv (hf.mono_order (Finset.mem_Icc.mp k.2).1)
            (by have := (Finset.mem_Icc.mp k.2).2; omega)))) + (crems • if isRight then
          hsCommutatorRemRight (affineRescale φ hφ s α) (B (n + 1)) f χ (ν + 1) n
          else hsCommutatorRemLeft (affineRescale φ hφ s α) (B (n + 1)) f χ (ν + 1) n) := by
      cases isRight <;> simp only [hsExpansionLeftOp_def, hsExpansionRightOp_def, c, L, crems,
        Bool.false_eq_true, ↓reduceIte, one_mul, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply]
    rw [hgoal]; refine Tendsto.add (tendsto_finsetSum _ fun k _ ↦ ?_) hlim_rem'
    exact (((L k.1).continuous.tendsto _).comp (tendsto_scaledSpectralOp_deriv_hsSpatialCutoff
      hφ s α (by have := (Finset.mem_Icc.mp k.2).2; omega)
      (hf.mono_order (Finset.mem_Icc.mp k.2).1) hχ)).const_smul _
  refine hsum.congr' ?_; filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  change 0 < R at hR
  cases isRight <;> simp only [dite_eq_left hR, hsExpansionLeftOp_def, hsExpansionRightOp_def, c, L,
    crems, rem, Bool.false_eq_true, ↓reduceIte, one_mul, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]

private lemma hsOp_commutator_linear {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ} (hn : n + 1 ≤ ν) (s α : ℝ)
    {g χ : ℝ → ℝ} (hg : IsWeightedHelfferSjostrandSymbol ν 0 g) (hχ : IsHelfferSjostrandCutoff χ)
    (isRight : Bool) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Φ Ψ : (H →L[ℂ] H) →L[ℂ] E)
    (hpt : ∀ z : ℂ, z.im ≠ 0 → Φ ((affineRescale φ hφ s α).resolvent z) =
      Ψ (hsExpIntegrand (affineRescale φ hφ s α) B s n isRight z)) :
    Φ (helfferSjostrandOp (affineRescale φ hφ s α) g χ (ν + 1)) =
      Ψ (if isRight then hsExpansionRightOp φ hφ B s α n hn χ (hg.mono_order (Nat.zero_le 1))
        else hsExpansionLeftOp φ hφ B s α n hn χ (hg.mono_order (Nat.zero_le 1))) := by
  have hint_res : Integrable (fun z : ℂ ↦ dbarAlmostAnalyticExt g χ (ν + 1) z.re z.im •
      (affineRescale φ hφ s α).resolvent z) := by
    simpa using integrable_dbarAlmostAnalyticExt_smul_resolvent_pow_weighted
      (isSelfAdjoint_affineRescale φ hφ s α) (Nat.zero_le ν) hg hχ
  have hint_exp := integrable_and_integral_hs_expansion hφ (B := B) hn s α
    (hg.mono_order (Nat.zero_le 1)) hχ isRight
  rw [helfferSjostrandOp_def, ContinuousLinearMap.map_smul, ← Φ.integral_comp_comm hint_res,
    ← hint_exp.2, ContinuousLinearMap.map_smul, ← Ψ.integral_comp_comm hint_exp.1]
  congr 1; refine integral_congr_ae ?_; filter_upwards [ae_im_ne_zero_comm] with z hz
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, hpt z hz]

private lemma commutator_hsOp_cutoff {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {T : H →L[ℂ] H} {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hT : HasBoundedCommutatorCLM φ T (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {g χ : ℝ → ℝ} (hg : IsWeightedHelfferSjostrandSymbol ν 0 g)
    (hχ : IsHelfferSjostrandCutoff χ) (isRight : Bool) :
    T ∘L helfferSjostrandOp (affineRescale φ hφ s α) g χ (ν + 1) -
        helfferSjostrandOp (affineRescale φ hφ s α) g χ (ν + 1) ∘L T =
      if isRight then hsExpansionRightOp φ hφ B s α n hn χ (hg.mono_order (Nat.zero_le 1))
      else hsExpansionLeftOp φ hφ B s α n hn χ (hg.mono_order (Nat.zero_le 1)) :=
  hsOp_commutator_linear hφ hn s α hg hχ isRight
    ((ContinuousLinearMap.compL ℂ H H H T) - (ContinuousLinearMap.compL ℂ H H H).flip T)
    (ContinuousLinearMap.id ℂ _) fun z hz ↦ by
      cases isRight <;> simp only [_root_.sub_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, hsExpIntegrand,
        Bool.false_eq_true, ↓reduceIte]
      · exact commutator_resolvent_affineRescale_left hφ hT hB hs α hz
      · exact commutator_resolvent_affineRescale_right hφ hT hB hs α hz

private lemma commutator_scaledSpectralOp_expansion_aux {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {T : H →L[ℂ] H} {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hT : HasBoundedCommutatorCLM φ T (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ : IsHelfferSjostrandCutoff χ) (isRight : Bool) :
    let fSym : BoundedBorelFunction ℝ := bddRealSymbol hf.contDiff.continuous hM hfM
    T ∘L scaledSpectralOp φ hφ s α fSym - scaledSpectralOp φ hφ s α fSym ∘L T =
      if isRight then hsExpansionRightOp φ hφ B s α n hn χ hf
      else hsExpansionLeftOp φ hφ B s α n hn χ hf := by
  intro fSym; ext y
  have hLHS : Tendsto (fun R : ℝ ↦
      (T ∘L scaledSpectralOp φ hφ s α (bddCutoffSymbol hf.contDiff.continuous hM hfM R) -
        scaledSpectralOp φ hφ s α (bddCutoffSymbol hf.contDiff.continuous hM hfM R) ∘L T) y) atTop
      (𝓝 ((T ∘L scaledSpectralOp φ hφ s α fSym - scaledSpectralOp φ hφ s α fSym ∘L T) y)) :=
    ((T.continuous.tendsto _).comp (tendsto_scaledSpectralOp_hsSpatialCutoff_bdd hφ s α
      hf.contDiff.continuous hM hfM y)).sub (tendsto_scaledSpectralOp_hsSpatialCutoff_bdd hφ s α
      hf.contDiff.continuous hM hfM (T y))
  have hRHS := ((ContinuousLinearMap.apply ℂ H y).continuous.tendsto _).comp
    (tendsto_hsExpansionOp_hsSpatialCutoff hφ B s α hn hf hχ isRight)
  refine tendsto_nhds_unique hLHS (hRHS.congr' ?_); filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  change 0 < R at hR; dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [dite_eq_left hR, ← commutator_hsOp_cutoff hφ hT hB hn hs α
    (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0) hχ isRight,
    helfferSjostrandOp_cutoff_eq_scaledSpectralOp hφ s α hf hM hfM hχ hR]

/-- **Right-ordered Helffer–Sjöstrand commutator expansion for bounded `T : H →L[ℂ] H`**. -/
theorem commutator_scaledSpectralOp_expansion_right {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {T : H →L[ℂ] H} {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hT : HasBoundedCommutatorCLM φ T (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ : IsHelfferSjostrandCutoff χ) :
    let fSym : BoundedBorelFunction ℝ :=
      BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
        ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩
    T ∘L scaledSpectralOp φ hφ s α fSym - scaledSpectralOp φ hφ s α fSym ∘L T =
      hsExpansionRightOp φ hφ B s α n hn χ hf := by
  simpa [bddRealSymbol] using
    commutator_scaledSpectralOp_expansion_aux hφ hT hB hn hs α hf hM hfM hχ true

/-- **Left-ordered Helffer–Sjöstrand commutator expansion for bounded `T : H →L[ℂ] H`** with
exact alternating signs `(-1)^(k - 1)` and `(-1)^n`. -/
theorem commutator_scaledSpectralOp_expansion_left {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {T : H →L[ℂ] H} {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hT : HasBoundedCommutatorCLM φ T (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ : IsHelfferSjostrandCutoff χ) :
    let fSym : BoundedBorelFunction ℝ :=
      BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
        ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩
    T ∘L scaledSpectralOp φ hφ s α fSym - scaledSpectralOp φ hφ s α fSym ∘L T =
      hsExpansionLeftOp φ hφ B s α n hn χ hf := by
  simpa [bddRealSymbol] using
    commutator_scaledSpectralOp_expansion_aux hφ hT hB hn hs α hf hM hfM hχ false

/-! ### 4. Unbounded operator commutator expansions (bounded and unbounded symbols) -/

private lemma inner_commutator_hsOp_cutoff {φ A : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {g χ : ℝ → ℝ} (hg : IsWeightedHelfferSjostrandSymbol ν 0 g)
    (hχ : IsHelfferSjostrandCutoff χ) (x y : A.domain) (isRight : Bool) :
    ⟪A x, helfferSjostrandOp (affineRescale φ hφ s α) g χ (ν + 1) (y : H)⟫_ℂ -
        ⟪(x : H), helfferSjostrandOp (affineRescale φ hφ s α) g χ (ν + 1) (A y)⟫_ℂ =
      ⟪(x : H), (if isRight
        then hsExpansionRightOp φ hφ B s α n hn χ (hg.mono_order (Nat.zero_le 1))
        else hsExpansionLeftOp φ hφ B s α n hn χ (hg.mono_order (Nat.zero_le 1))) (y : H)⟫_ℂ :=
  hsOp_commutator_linear hφ hn s α hg hχ isRight
    ((innerSL ℂ (A x)).comp (ContinuousLinearMap.apply ℂ H (y : H)) -
      (innerSL ℂ (x : H)).comp (ContinuousLinearMap.apply ℂ H (A y)))
    ((innerSL ℂ (x : H)).comp (ContinuousLinearMap.apply ℂ H (y : H))) fun z hz ↦ by
      cases isRight <;> simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, ContinuousLinearMap.apply_apply, hsExpIntegrand,
        Bool.false_eq_true, ↓reduceIte]
      · exact inner_commutator_resolvent_affineRescale_left hφ hAsym hinv hAB hB hs α hz x y
      · exact inner_commutator_resolvent_affineRescale_right hφ hAsym hinv hAB hB hs α hz x y

private lemma inner_commutator_scaledSpectralOp_aux {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ : IsHelfferSjostrandCutoff χ) (x y : A.domain) (isRight : Bool) :
    let fSym : BoundedBorelFunction ℝ := bddRealSymbol hf.contDiff.continuous hM hfM
    ⟪A x, scaledSpectralOp φ hφ s α fSym (y : H)⟫_ℂ -
        ⟪(x : H), scaledSpectralOp φ hφ s α fSym (A y)⟫_ℂ =
      ⟪(x : H), (if isRight then hsExpansionRightOp φ hφ B s α n hn χ hf
        else hsExpansionLeftOp φ hφ B s α n hn χ hf) (y : H)⟫_ℂ := by
  intro fSym
  have hLHS : Tendsto (fun R : ℝ ↦
      ⟪A x, scaledSpectralOp φ hφ s α (bddCutoffSymbol hf.contDiff.continuous hM hfM R) (y : H)⟫_ℂ -
        ⟪(x : H), scaledSpectralOp φ hφ s α
          (bddCutoffSymbol hf.contDiff.continuous hM hfM R) (A y)⟫_ℂ)
      atTop (𝓝 (⟪A x, scaledSpectralOp φ hφ s α fSym (y : H)⟫_ℂ -
        ⟪(x : H), scaledSpectralOp φ hφ s α fSym (A y)⟫_ℂ)) :=
    (Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (A x : H)))
      (tendsto_scaledSpectralOp_hsSpatialCutoff_bdd hφ s α hf.contDiff.continuous hM hfM _)).sub
      (Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (x : H)))
        (tendsto_scaledSpectralOp_hsSpatialCutoff_bdd hφ s α hf.contDiff.continuous hM hfM _))
  have hRHS := Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (x : H)))
    (((ContinuousLinearMap.apply ℂ H (y : H)).continuous.tendsto _).comp
      (tendsto_hsExpansionOp_hsSpatialCutoff hφ B s α hn hf hχ isRight))
  refine tendsto_nhds_unique hLHS (hRHS.congr' ?_); filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  change 0 < R at hR; dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [dite_eq_left hR, ← inner_commutator_hsOp_cutoff hφ hAsym hinv hAB hB hn hs α
    (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0) hχ x y isRight,
    helfferSjostrandOp_cutoff_eq_scaledSpectralOp hφ s α hf hM hfM hχ hR]

/-- **Right-ordered Helffer–Sjöstrand commutator expansion for unbounded `A` and bounded `f`**. -/
theorem inner_commutator_scaledSpectralOp_expansion_right {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ : IsHelfferSjostrandCutoff χ) (x y : A.domain) :
    let fSym : BoundedBorelFunction ℝ :=
      BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
        ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩
    ⟪A x, scaledSpectralOp φ hφ s α fSym (y : H)⟫_ℂ -
        ⟪(x : H), scaledSpectralOp φ hφ s α fSym (A y)⟫_ℂ =
      ⟪(x : H), hsExpansionRightOp φ hφ B s α n hn χ hf (y : H)⟫_ℂ := by
  simpa [bddRealSymbol] using
    inner_commutator_scaledSpectralOp_aux hφ hAsym hinv hAB hB hn hs α hf hM hfM hχ x y true

/-- **Left-ordered Helffer–Sjöstrand commutator expansion for unbounded `A` and bounded `f`**. -/
theorem inner_commutator_scaledSpectralOp_expansion_left {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ : IsHelfferSjostrandCutoff χ) (x y : A.domain) :
    let fSym : BoundedBorelFunction ℝ :=
      BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
        ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩
    ⟪A x, scaledSpectralOp φ hφ s α fSym (y : H)⟫_ℂ -
        ⟪(x : H), scaledSpectralOp φ hφ s α fSym (A y)⟫_ℂ =
      ⟪(x : H), hsExpansionLeftOp φ hφ B s α n hn χ hf (y : H)⟫_ℂ := by
  simpa [bddRealSymbol] using
    inner_commutator_scaledSpectralOp_aux hφ hAsym hinv hAB hB hn hs α hf hM hfM hχ x y false

private lemma abs_weighted_symbol_le_linear {ν : ℕ} {f : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ r : ℝ, |f r| ≤ C₀ + C₁ * |r| := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hf.exists_bound_iteratedDeriv (by omega : 1 ≤ ν + 1)
  refine ⟨|f 0|, M₁, abs_nonneg _, hM₁0, fun r ↦ ?_⟩
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun t _ ↦ hf.contDiff.differentiable (by norm_num) t)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; simpa [iteratedDeriv_one] using hM₁ t)
    convex_univ (Set.mem_univ 0) (Set.mem_univ r)
  simp only [Real.norm_eq_abs, sub_zero] at hmv; linarith [abs_sub_abs_le_abs_sub (f r) (f 0)]

/-- For any (possibly unbounded) weighted symbol `hf : IsWeightedHelfferSjostrandSymbol ν 1 f`,
`φ.domain ≤ (borelFunc (affineRescale φ hφ s α) _ f _).domain`. -/
theorem domain_le_borelFunc_affineRescale {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {s : ℝ} (hs : s ≠ 0) (α : ℝ) {ν : ℕ} {f : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) :
    φ.domain ≤ (borelFunc (affineRescale φ hφ s α) (isSelfAdjoint_affineRescale φ hφ s α)
      f hf.contDiff.continuous.measurable).domain := by
  intro x hx; set ψ := affineRescale φ hφ s α
  have hψ : IsSelfAdjoint ψ := isSelfAdjoint_affineRescale φ hφ s α
  have hsq : Integrable (fun r : ℝ ↦ r ^ 2) ((ψ.spectralPVM hψ).diag x) :=
    (mem_domain_iff_integrable_sq hψ x).mp ((affineRescale_domain hφ hs α).symm ▸ hx)
  obtain ⟨C₀, C₁, _, _, hlin⟩ := abs_weighted_symbol_le_linear hf
  rw [mem_borelFunc_domain_iff]
  refine ((integrable_const (2 * C₀ ^ 2)).add (hsq.const_mul (2 * C₁ ^ 2))).mono'
    (hf.contDiff.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hlin r) 2, sq_nonneg (C₀ - C₁ * |r|), sq_abs r]

private lemma tendsto_hsSpatialCutoff_borelFunc_apply {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {s : ℝ} (hs : s ≠ 0) (α : ℝ) {ν : ℕ} {f : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) (x : φ.domain) :
    let ψ := affineRescale φ hφ s α; let hψ := isSelfAdjoint_affineRescale φ hφ s α
    Tendsto (fun R : ℝ ↦ if hR : 0 < R then scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
        (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0)
        (Nat.zero_le ν)) (x : H) else 0)
      atTop (𝓝 (borelFunc ψ hψ f hf.contDiff.continuous.measurable
        ⟨(x : H), domain_le_borelFunc_affineRescale hφ hs α hf x.2⟩)) := by
  intro ψ hψ; set P := ψ.spectralPVM hψ; set B := borelFunc ψ hψ f hf.contDiff.continuous.measurable
  have hxB : (x : H) ∈ B.domain := domain_le_borelFunc_affineRescale hφ hs α hf x.2
  have hsq : Integrable (fun r : ℝ ↦ r ^ 2) (P.diag (x : H)) :=
    (mem_domain_iff_integrable_sq hψ (x : H)).mp ((affineRescale_domain hφ hs α).symm ▸ x.2)
  obtain ⟨C₀, C₁, _, _, hlin⟩ := abs_weighted_symbol_le_linear hf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun R : ℝ ↦ ‖(if hR : 0 < R then
      scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
        (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0)
        (Nat.zero_le ν)) (x : H) else 0) - B ⟨(x : H), hxB⟩‖ ^ 2) atTop (𝓝 0) := by
    have hdom_int : Tendsto (fun R : ℝ ↦
        ∫ r : ℝ, (hsSpatialCutoff R f r - f r) ^ 2 ∂(P.diag (x : H))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂(P.diag (x : H)) by simp]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun r : ℝ ↦ 2 * C₀ ^ 2 + 2 * C₁ ^ 2 * r ^ 2)
        (Eventually.of_forall fun R ↦ (((contDiff_hsSpatialCutoff R hf.contDiff).continuous.sub
          hf.contDiff.continuous).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun r ↦ ?_)
        ((integrable_const _).add (hsq.const_mul _))
        (Eventually.of_forall fun r ↦ tendsto_atTop_of_eventually_const (i₀ := |r| + 1)
          fun R hR ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _), hsSpatialCutoff_def, ← sq_abs]
        have ⟨h0, h1⟩ := stdCutoff_nonneg_le_one (r / R)
        have hsub : |stdHelfferSjostrandCutoff (r / R) * f r - f r| ≤ |f r| := by
          rw [show stdHelfferSjostrandCutoff (r / R) * f r - f r =
            (stdHelfferSjostrandCutoff (r / R) - 1) * f r by ring, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hsub.trans (hlin r)) 2,
          sq_nonneg (C₀ - C₁ * |r|), sq_abs r]
      · have hR_pos : 0 < R := by linarith [abs_nonneg r]
        have h1 : |r / R| ≤ 1 := by rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]; linarith
        simp [hsSpatialCutoff_def, stdHelfferSjostrandCutoff_of_abs_le_one h1]
    refine hdom_int.congr' ?_; filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    change 0 < R at hR; rw [dite_eq_left hR, scaledSpectralOp_eq_integral_affineRescale]
    set gR := boundedBorelIteratedDeriv
      (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0) (Nat.zero_le ν)
    have hlim_n : Tendsto (fun m : ℕ ↦ ‖P.integral gR (x : H) -
          P.integral (borelCutSymbol f hf.contDiff.continuous.measurable m) (x : H)‖ ^ 2)
        atTop (𝓝 (‖P.integral gR (x : H) - B ⟨(x : H), hxB⟩‖ ^ 2)) :=
      ((tendsto_const_nhds.sub (tendsto_borelFunc_apply hψ hf.contDiff.continuous.measurable
        ⟨(x : H), hxB⟩)).norm).pow 2
    have hxB_int : Integrable (fun r : ℝ ↦ f r ^ 2) (P.diag (x : H)) :=
      (mem_borelFunc_domain_iff hψ hf.contDiff.continuous.measurable (x : H)).mp hxB
    have hlim_int : Tendsto (fun m : ℕ ↦
        ∫ r : ℝ, ‖gR r - borelCutSymbol f hf.contDiff.continuous.measurable m r‖ ^ 2
          ∂(P.diag (x : H)))
        atTop (𝓝 (∫ r : ℝ, (hsSpatialCutoff R f r - f r) ^ 2 ∂(P.diag (x : H)))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun r : ℝ ↦ 2 * ‖gR‖ ^ 2 + 2 * (f r) ^ 2)
        (fun m ↦ (((gR.measurable.sub (borelCutSymbol f
          hf.contDiff.continuous.measurable m).measurable).norm.pow_const 2)).aestronglyMeasurable)
        ((integrable_const _).add (hxB_int.const_mul 2))
        (fun m ↦ Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h2 : ‖borelCutSymbol f hf.contDiff.continuous.measurable m r‖ ≤ |f r| := by
          rw [borelCutSymbol_apply]; split_ifs <;> simp [Complex.norm_real]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (gR.norm_coe_le_norm r) h2)) 2, sq_nonneg (‖gR‖ - |f r|), sq_abs (f r)]
      · obtain ⟨N, hN⟩ := exists_nat_ge |f r|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
        have hle : |f r| ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
        simp [gR, borelCutSymbol_apply, hle, ← Complex.ofReal_sub, Complex.norm_real]
    have heq_m : (fun m : ℕ ↦ ‖P.integral gR (x : H) -
          P.integral (borelCutSymbol f hf.contDiff.continuous.measurable m) (x : H)‖ ^ 2) =
        fun m : ℕ ↦ ∫ r : ℝ, ‖gR r - borelCutSymbol f hf.contDiff.continuous.measurable m r‖ ^ 2
            ∂(P.diag (x : H)) := by
      ext m; rw [← _root_.sub_apply, ← _root_.map_sub P.integral, P.norm_sq_integral_apply]; rfl
    exact (tendsto_nhds_unique (heq_m ▸ hlim_n) hlim_int).symm
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt

private def scaledBorelFunc {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {ν : ℕ} {f : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f) : H →ₗ.[ℂ] H :=
  borelFunc (affineRescale φ hφ s α) (isSelfAdjoint_affineRescale φ hφ s α)
    f hf.contDiff.continuous.measurable

private lemma inner_commutator_borelFunc_aux {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    (hχ : IsHelfferSjostrandCutoff χ)
    (x y : A.domain) (hyφ : (y : H) ∈ φ.domain) (hAyφ : A y ∈ φ.domain) (isRight : Bool) :
    ⟪A x, scaledBorelFunc hφ s α hf
        ⟨(y : H), domain_le_borelFunc_affineRescale hφ hs.ne' α hf hyφ⟩⟫_ℂ -
      ⟪(x : H), scaledBorelFunc hφ s α hf
        ⟨A y, domain_le_borelFunc_affineRescale hφ hs.ne' α hf hAyφ⟩⟫_ℂ =
      ⟪(x : H), (if isRight then hsExpansionRightOp φ hφ B s α n hn χ hf
        else hsExpansionLeftOp φ hφ B s α n hn χ hf) (y : H)⟫_ℂ := by
  have hLHS : Tendsto (fun R : ℝ ↦
      ⟪A x, (if hR : 0 < R then scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
        (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0)
        (Nat.zero_le ν)) (y : H) else 0)⟫_ℂ -
      ⟪(x : H), (if hR : 0 < R then scaledSpectralOp φ hφ s α (boundedBorelIteratedDeriv
        (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0)
        (Nat.zero_le ν)) (A y) else 0)⟫_ℂ)
      atTop (𝓝 (⟪A x, scaledBorelFunc hφ s α hf
          ⟨(y : H), domain_le_borelFunc_affineRescale hφ hs.ne' α hf hyφ⟩⟫_ℂ -
        ⟪(x : H), scaledBorelFunc hφ s α hf
          ⟨A y, domain_le_borelFunc_affineRescale hφ hs.ne' α hf hAyφ⟩⟫_ℂ)) :=
    (Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (A x : H)))
      (tendsto_hsSpatialCutoff_borelFunc_apply hφ hs.ne' α hf ⟨(y : H), hyφ⟩)).sub
      (Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (x : H)))
        (tendsto_hsSpatialCutoff_borelFunc_apply hφ hs.ne' α hf ⟨A y, hAyφ⟩))
  have hRHS := Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (x : H)))
    (((ContinuousLinearMap.apply ℂ H (y : H)).continuous.tendsto _).comp
      (tendsto_hsExpansionOp_hsSpatialCutoff hφ B s α hn hf hχ isRight))
  refine tendsto_nhds_unique hLHS (hRHS.congr' ?_); filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  change 0 < R at hR; dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  have hfR0 := isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR hf.contDiff 0
  rw [dite_eq_left hR, dite_eq_left hR, dite_eq_left hR,
    ← (helfferSjostrandOp_eq_spectralPVM_weighted (isSelfAdjoint_affineRescale φ hφ s α)
      hfR0 hχ).trans (scaledSpectralOp_eq_integral_affineRescale φ hφ s α _).symm,
    inner_commutator_hsOp_cutoff hφ hAsym hinv hAB hB hn hs α hfR0 hχ x y isRight]

/-- **Right-ordered Helffer–Sjöstrand commutator expansion for unbounded `A` and
`f ∈ W^{ν, 1}`**. -/
theorem inner_commutator_borelFunc_affineRescale_expansion_right {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    (hχ : IsHelfferSjostrandCutoff χ)
    (x y : A.domain) (hyφ : (y : H) ∈ φ.domain) (hAyφ : A y ∈ φ.domain) :
    let ψ := affineRescale φ hφ s α
    let hψ := isSelfAdjoint_affineRescale φ hφ s α
    let F := borelFunc ψ hψ f hf.contDiff.continuous.measurable
    ⟪A x, F ⟨(y : H), domain_le_borelFunc_affineRescale hφ hs.ne' α hf hyφ⟩⟫_ℂ -
        ⟪(x : H), F ⟨A y, domain_le_borelFunc_affineRescale hφ hs.ne' α hf hAyφ⟩⟫_ℂ =
      ⟪(x : H), hsExpansionRightOp φ hφ B s α n hn χ hf (y : H)⟫_ℂ := by
  simpa [scaledBorelFunc] using
    inner_commutator_borelFunc_aux hφ hAsym hinv hAB hB hn hs α hf hχ x y hyφ hAyφ true

/-- **Left-ordered Helffer–Sjöstrand commutator expansion for unbounded `A` and `f ∈ W^{ν, 1}`**
with exact signs `(-1)^(k - 1)` and `(-1)^n`. -/
theorem inner_commutator_borelFunc_affineRescale_expansion_left {φ A : H →ₗ.[ℂ] H}
    (hφ : IsSelfAdjoint φ) (hAsym : A.IsFormalAdjoint A)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ A.domain, φ.resolvent z x ∈ A.domain)
    {B : ℕ → H →L[ℂ] H} {ν n : ℕ}
    (hAB : HasBoundedFormCommutator φ A (B 1)) (hB : IsIteratedCommutatorSeq φ B n)
    (hn : n + 1 ≤ ν) {s : ℝ} (hs : 0 < s) (α : ℝ)
    {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    (hχ : IsHelfferSjostrandCutoff χ)
    (x y : A.domain) (hyφ : (y : H) ∈ φ.domain) (hAyφ : A y ∈ φ.domain) :
    let ψ := affineRescale φ hφ s α
    let hψ := isSelfAdjoint_affineRescale φ hφ s α
    let F := borelFunc ψ hψ f hf.contDiff.continuous.measurable
    ⟪A x, F ⟨(y : H), domain_le_borelFunc_affineRescale hφ hs.ne' α hf hyφ⟩⟫_ℂ -
        ⟪(x : H), F ⟨A y, domain_le_borelFunc_affineRescale hφ hs.ne' α hf hAyφ⟩⟫_ℂ =
      ⟪(x : H), hsExpansionLeftOp φ hφ B s α n hn χ hf (y : H)⟫_ℂ := by
  simpa [scaledBorelFunc] using
    inner_commutator_borelFunc_aux hφ hAsym hinv hAB hB hn hs α hf hχ x y hyφ hAyφ false

/-! ### 5. First-order commutator bound (`n = 0`, single bounded commutator) -/

/-- **First-order commutator integral representation (`n = 0`)** requiring only `[V, φ] = B₁`. -/
theorem commutator_scaledSpectralOp_firstOrder_eq {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {V B₁ : H →L[ℂ] H} (hVB : HasBoundedCommutatorCLM φ V B₁)
    {s : ℝ} (hs : 0 < s) (α : ℝ)
    {ν : ℕ} (hν : 1 ≤ ν) {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M)
    (hχ : IsHelfferSjostrandCutoff χ) :
    let fSym : BoundedBorelFunction ℝ :=
      BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
        ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩
    V ∘L scaledSpectralOp φ hφ s α fSym - scaledSpectralOp φ hφ s α fSym ∘L V =
      ((s⁻¹ : ℝ) : ℂ) •
        hsCommutatorRemRight (affineRescale φ hφ s α) B₁ f χ (ν + 1) 0 := by
  have hB0 : IsIteratedCommutatorSeq φ (fun _ ↦ B₁) 0 := fun k hk1 hk0 ↦ by omega
  simpa only [hsExpansionRightOp_zero] using commutator_scaledSpectralOp_expansion_right hφ
    (B := fun _ ↦ B₁) hVB hB0 hν hs α hf hM hfM hχ

/-- **Uniform first-order commutator norm estimate**:
`‖[V, f(s⁻¹(φ - α))]‖ ≤ C * s⁻¹ * ‖B₁‖ * hsWeightedNorm ν 1 f`. -/
theorem exists_norm_commutator_scaledSpectralOp_le {ν : ℕ} {χ : ℝ → ℝ}
    (hν : 1 ≤ ν) (hχ : IsHelfferSjostrandCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      [CompleteSpace H'] {φ : H' →ₗ.[ℂ] H'} (hφ : IsSelfAdjoint φ)
      {V B₁ : H' →L[ℂ] H'}, HasBoundedCommutatorCLM φ V B₁ →
      ∀ {s : ℝ}, 0 < s → ∀ (α : ℝ) ⦃f : ℝ → ℝ⦄
      (hf : IsWeightedHelfferSjostrandSymbol ν 1 f)
      {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M),
        let fSym : BoundedBorelFunction ℝ :=
          BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
            (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
            ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩
        ‖V ∘L scaledSpectralOp φ hφ s α fSym - scaledSpectralOp φ hφ s α fSym ∘L V‖ ≤
          C * s⁻¹ * ‖B₁‖ * hsWeightedNorm ν 1 f := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hsCommutatorRem_le (n := 0) hν hχ
  refine ⟨C, hC0, ?_⟩; intro H' _ _ _ φ hφ V B₁ hVB s hs α f hf M hM hfM; dsimp only
  rw [commutator_scaledSpectralOp_firstOrder_eq hφ hVB hs α hν hf hM hfM hχ,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  have hbd := hC (isSelfAdjoint_affineRescale φ hφ s α) B₁ hf
  have hrem : ‖hsCommutatorRemRight (affineRescale φ hφ s α) B₁ f χ (ν + 1) 0‖ ≤
      C * ‖B₁‖ * hsWeightedNorm ν 1 f := by
    linarith [norm_nonneg (hsCommutatorRemLeft (affineRescale φ hφ s α) B₁ f χ (ν + 1) 0)]
  exact (mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hs.le)).trans_eq (by ring)

end CommutatorExpansions

/-! ### 6. Concrete non-vacuity and sign-verification witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

private def mkFin2CLM (f : EuclideanSpace ℂ (Fin 2) → Fin 2 → ℂ)
    (hf_add : ∀ u v i, f (u + v) i = f u i + f v i)
    (hf_smul : ∀ (c : ℂ) v i, f (c • v) i = c * f v i) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ WithLp.toLp 2 (f v)
    map_add' := fun u v ↦ by ext i; exact hf_add u v i
    map_smul' := fun c v ↦ by ext i; exact hf_smul c v i }

private def diag10CLM := mkFin2CLM (fun v i ↦ if i = 0 then v.ofLp 0 else 0)
  (fun u v i ↦ by fin_cases i <;> simp) (fun c v i ↦ by fin_cases i <;> simp)

private def shift12CLM := mkFin2CLM (fun v i ↦ if i = 0 then v.ofLp 1 else 0)
  (fun u v i ↦ by fin_cases i <;> simp) (fun c v i ↦ by fin_cases i <;> simp)

private lemma isSelfAdjoint_diag10CLM : IsSelfAdjoint diag10CLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [PiLp.inner_apply, Fin.sum_univ_two, diag10CLM, mkFin2CLM]

/-- **Concrete `ℂ²` non-vacuity and left-sign verification witness**: on `EuclideanSpace ℂ (Fin 2)`
with `φ = diag(1, 0)`, `T = E₁₂`, `B_k = (-1)^k E₁₂`, and `f(x) = x * χ_std(x / 2)`, all
commutator hypotheses hold for every `n`, `B 1 ≠ 0`, and `[T, f(φ)] = B 1 ∘L f'(φ) = B 1`. -/
theorem commutator_expansion_euclideanSpace_witness :
    ∃ (φ : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (hφ : IsSelfAdjoint φ)
      (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (B : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (f : ℝ → ℝ) (hf : IsWeightedHelfferSjostrandSymbol 2 1 f)
      (M : ℝ) (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M),
      HasBoundedCommutatorCLM φ T (B 1) ∧
      (∀ n : ℕ, IsIteratedCommutatorSeq φ B n) ∧
      B 1 ≠ 0 ∧
      let fSym : BoundedBorelFunction ℝ :=
        BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
          (Complex.continuous_ofReal.measurable.comp hf.contDiff.continuous.measurable)
          ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩
      T ∘L scaledSpectralOp φ hφ 1 0 fSym - scaledSpectralOp φ hφ 1 0 fSym ∘L T =
        B 1 ∘L scaledSpectralOp φ hφ 1 0
          (boundedBorelIteratedDeriv hf (by omega : 1 ≤ 2)) ∧
      B 1 ∘L scaledSpectralOp φ hφ 1 0
          (boundedBorelIteratedDeriv hf (by omega : 1 ≤ 2)) = B 1 := by
  let φ : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) := diag10CLM.toLinearMap.toPMap ⊤
  have hφ : IsSelfAdjoint φ := isSelfAdjoint_toPMap_top isSelfAdjoint_diag10CLM
  have hs0 (w : EuclideanSpace ℂ (Fin 2)) : (shift12CLM w).ofLp 0 = w.ofLp 1 := rfl
  have hs1 (w : EuclideanSpace ℂ (Fin 2)) : (shift12CLM w).ofLp 1 = 0 := rfl
  have hcomm_E12 : HasBoundedCommutatorCLM φ shift12CLM (-shift12CLM) := fun u v ↦ by
    change ⟪(u : EuclideanSpace ℂ (Fin 2)), shift12CLM (diag10CLM v)⟫_ℂ -
      ⟪diag10CLM u, shift12CLM (v : EuclideanSpace ℂ (Fin 2))⟫_ℂ =
      ⟪(u : EuclideanSpace ℂ (Fin 2)), (-shift12CLM) v⟫_ℂ
    simp [PiLp.inner_apply, diag10CLM, shift12CLM, mkFin2CLM]
  let B : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun k ↦ (-1 : ℂ) ^ k • shift12CLM
  have hBseq : ∀ n : ℕ, IsIteratedCommutatorSeq φ B n := fun _ k _ _ u v ↦ by
    have h := hcomm_E12 u v
    simp only [B, _root_.smul_apply, inner_smul_right, _root_.neg_apply, inner_neg_right] at h ⊢
    rw [pow_succ, mul_neg, mul_one, neg_mul, ← mul_sub, h]; ring
  let hb : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  have hhb (i j : Fin 2) : (hb i).ofLp j = if j = i then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [hb, OrthonormalBasis.coe_toHilbertBasis]
  have hB1_ne : B 1 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (X (hb 1)).ofLp 0) h0
    simp [B, shift12CLM, mkFin2CLM, hhb] at h
  let f : ℝ → ℝ := hsSpatialCutoff 2 id
  have hf_w : IsWeightedHelfferSjostrandSymbol 2 1 f :=
    isWeightedHelfferSjostrandSymbol_hsSpatialCutoff (by norm_num) contDiff_id 1
  obtain ⟨M, hM0, hM⟩ := (isWeightedHelfferSjostrandSymbol_hsSpatialCutoff (R := 2) (by norm_num)
    contDiff_id 0).exists_bound_iteratedDeriv (by omega : 0 ≤ 2 + 1)
  have hfM : ∀ r : ℝ, |f r| ≤ M := fun r ↦ by simpa [iteratedDeriv_zero] using hM r
  have hf_ev (r : ℝ) (hr : |r| < 2) : f =ᶠ[𝓝 r] id := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hr)
      fun t (ht : |t| < 2) ↦ ?_
    have h1 : |t / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]; linarith
    simp [f, hsSpatialCutoff_def, stdHelfferSjostrandCutoff_of_abs_le_one h1]
  have hf0 : f 0 = 0 := (hf_ev 0 (by norm_num)).self_of_nhds
  have hf1 : f 1 = 1 := (hf_ev 1 (by norm_num)).self_of_nhds
  have hfd0 : iteratedDeriv 1 f 0 = 1 := by
    rw [iteratedDeriv_one, (hf_ev 0 (by norm_num)).deriv_eq, deriv_id]
  let Λ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hPVM_eq : φ.realSpectralPVM hφ = ProjValMeasure.eigenbasisPVM hb Λ := by
    refine realSpectralPVM_eq_eigenbasisPVM hφ hb fun i ↦ ⟨trivial, ?_⟩
    change diag10CLM (hb i) = (Λ i : ℂ) • hb i
    ext j; fin_cases i <;> fin_cases j <;> simp [diag10CLM, mkFin2CLM, hhb, Λ]
  have hspec_diag (g : BoundedBorelFunction ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
      (scaledSpectralOp φ hφ 1 0 g v).ofLp 0 = g 1 * v.ofLp 0 ∧
      (scaledSpectralOp φ hφ 1 0 g v).ofLp 1 = g 0 * v.ofLp 1 := by
    have hsc : scaledSpectralOp φ hφ 1 0 g = (ProjValMeasure.eigenbasisPVM hb Λ).integral g := by
      rw [scaledSpectralOp_def, spectralPVM_eq_realSpectralPVM, hPVM_eq]; congr 1; ext r; simp
    have hv : v = v.ofLp 0 • hb 0 + v.ofLp 1 • hb 1 := by ext j; fin_cases j <;> simp [hhb]
    have hlin : scaledSpectralOp φ hφ 1 0 g v = v.ofLp 0 • g 1 • hb 0 + v.ofLp 1 • g 0 • hb 1 := by
      rw [hsc]; conv_lhs => rw [hv]
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
        ProjValMeasure.integral_eigenbasisPVM_basis, ProjValMeasure.integral_eigenbasisPVM_basis]
      simp [Λ]
    rw [hlin]; constructor <;> simp [hhb, mul_comm]
  refine ⟨φ, hφ, shift12CLM, B, f, hf_w, M, hM0, hfM, by simpa [B] using hcomm_E12, hBseq,
      hB1_ne, ?_, ?_⟩ <;> refine ContinuousLinearMap.ext fun v ↦ ?_ <;>
    (let fSym := bddRealSymbol hf_w.contDiff.continuous hM0 hfM;
     let fdSym := boundedBorelIteratedDeriv hf_w (by omega : 1 ≤ 2);
     have hfs1 : fSym 1 = 1 := by simp [fSym, bddRealSymbol, hf1]
     have hfs0 : fSym 0 = 0 := by simp [fSym, bddRealSymbol, hf0]
     have hfd0' : fdSym 0 = 1 := by simp [fdSym, hfd0]
     ext i; fin_cases i)
  · change (shift12CLM (scaledSpectralOp φ hφ 1 0 fSym v)).ofLp 0 -
      (scaledSpectralOp φ hφ 1 0 fSym (shift12CLM v)).ofLp 0 =
      (-1 : ℂ) ^ 1 * (shift12CLM (scaledSpectralOp φ hφ 1 0 fdSym v)).ofLp 0
    rw [hs0, hs0, (hspec_diag fSym v).2, (hspec_diag fSym (shift12CLM v)).1,
      (hspec_diag fdSym v).2, hs0, hfs1, hfs0, hfd0']; ring
  · change (shift12CLM (scaledSpectralOp φ hφ 1 0 fSym v)).ofLp 1 -
      (scaledSpectralOp φ hφ 1 0 fSym (shift12CLM v)).ofLp 1 =
      (-1 : ℂ) ^ 1 * (shift12CLM (scaledSpectralOp φ hφ 1 0 fdSym v)).ofLp 1
    rw [hs1, hs1, (hspec_diag fSym (shift12CLM v)).2, hs1, hfs0]; ring
  · change (-1 : ℂ) ^ 1 * (shift12CLM (scaledSpectralOp φ hφ 1 0 fdSym v)).ofLp 0 =
      (-1 : ℂ) ^ 1 * (shift12CLM v).ofLp 0
    rw [hs0, hs0, (hspec_diag fdSym v).2, hfd0', one_mul]
  · change (-1 : ℂ) ^ 1 * (shift12CLM (scaledSpectralOp φ hφ 1 0 fdSym v)).ofLp 1 =
      (-1 : ℂ) ^ 1 * (shift12CLM v).ofLp 1
    rw [hs1, hs1]

end Witness

end LinearPMap

end
