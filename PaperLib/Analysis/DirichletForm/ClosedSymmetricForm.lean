/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Closed Symmetric Forms, Associated Operators, and Contraction Semigroups

Hilbert-space theory of closed, densely defined, symmetric, nonnegative bilinear forms on a real
Hilbert space `H`: form Hilbert space, weak sequential lower semicontinuity, Lax–Milgram
resolvents, associated self-adjoint generators and symmetric contraction semigroups, and the
resolvent-quotient characterization of the form domain.

## Main declarations

* `Analysis.ClosedSymmetricForm`, `Analysis.ClosedSymmetricForm.ext`,
  `Analysis.ClosedSymmetricForm.ext_diag`, `Analysis.ClosedSymmetricForm.formNormSq`,
  `Analysis.ClosedSymmetricForm.formNorm`, `Analysis.FormHilbert`.
* `Analysis.ClosedSymmetricForm.exists_mem_domain_and_form_le_liminf`.
* `Analysis.ClosedSymmetricForm.resolvent`, `Analysis.ClosedSymmetricForm.resolventFun`,
  `Analysis.ClosedSymmetricForm.operator`, `Analysis.ClosedSymmetricForm.isSelfAdjoint_operator`,
  `Analysis.ClosedSymmetricForm.semigroup`, `Analysis.ClosedSymmetricForm.semigroup_symm`,
  `Analysis.ClosedSymmetricForm.mem_domain_of_bdd_resolvent_quotient`.
-/
public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Analysis

/-! ### Closed symmetric forms, form Hilbert space, and weak lower semicontinuity -/

private lemma bilin_sq_le_mul {M : Type*} [AddCommGroup M] [Module ℝ M]
    {E : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} (hs : ∀ u v : M, E u v = E v u)
    (hnn : ∀ u : M, 0 ≤ E u u) (u v : M) : (E u v) ^ 2 ≤ E u u * E v v := by
  have hq (t : ℝ) : 0 ≤ E u u + 2 * t * E u v + t ^ 2 * E v v := by
    have h0 := hnn (u + t • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs v u] at h0; linarith
  by_cases hvv : E v v = 0
  · have huv : E u v = 0 := by
      by_contra hne; have ht := hq (-(E u u + 1) / (2 * E u v))
      rw [hvv, mul_zero, add_zero] at ht
      have hc : 2 * (-(E u u + 1) / (2 * E u v)) * E u v = -(E u u + 1) := by
        field_simp [mul_ne_zero two_ne_zero hne]
      linarith
    rw [huv, hvv]; norm_num
  · have hpos : 0 < E v v := lt_of_le_of_ne (hnn v) (Ne.symm hvv)
    have hmin := hq (-E u v / E v v)
    have hc : E u u + 2 * (-E u v / E v v) * E u v + (-E u v / E v v) ^ 2 * E v v =
        (E u u * E v v - (E u v) ^ 2) / E v v := by field_simp [hpos.ne']; ring
    rw [hc] at hmin; have hnum := mul_nonneg hmin hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hnum; linarith

/-- A closed, densely defined, symmetric, nonnegative bilinear form on a real Hilbert space `H`. -/
structure ClosedSymmetricForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  /-- The form domain, a dense linear subspace of `H`. -/
  domain : Submodule ℝ H
  /-- Density of the form domain in `H`. -/
  dense_domain : Dense (domain : Set H)
  /-- The symmetric bilinear form on `domain`. -/
  form : domain →ₗ[ℝ] domain →ₗ[ℝ] ℝ
  /-- Symmetry: `form u v = form v u`. -/
  symm : ∀ u v : domain, form u v = form v u
  /-- Nonnegativity: `0 ≤ form u u`. -/
  nonneg : ∀ u : domain, 0 ≤ form u u
  /-- Completeness of `domain` under `form (u - v) (u - v) + ‖u - v‖²`. -/
  isClosed_form : ∀ u : ℕ → domain,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      form (u m - u n) (u m - u n) + ‖((u m - u n : domain) : H)‖ ^ 2 < ε) →
    ∃ v : domain, Tendsto (fun n ↦
      form (u n - v) (u n - v) + ‖((u n - v : domain) : H)‖ ^ 2) atTop (𝓝 0)

namespace ClosedSymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Extensionality for `ClosedSymmetricForm` via equality of domains and bilinear forms. -/
@[ext (iff := false)]
theorem ext {a b : ClosedSymmetricForm H} (hdom : a.domain = b.domain)
    (hform : ∀ u v : a.domain, a.form u v = b.form ⟨u, hdom ▸ u.2⟩ ⟨v, hdom ▸ v.2⟩) : a = b := by
  rcases a with ⟨dom₁, _, f₁, _, _, _⟩; rcases b with ⟨dom₂, _, f₂, _, _, _⟩
  dsimp only at hdom hform; subst hdom
  have hf : f₁ = f₂ := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hform u v; subst hf; rfl

/-- Polarization identity `a.form u v = (a.form (u + v) (u + v) - a.form (u - v) (u - v)) / 4`. -/
theorem polarization (a : ClosedSymmetricForm H) (u v : a.domain) :
    a.form u v = (a.form (u + v) (u + v) - a.form (u - v) (u - v)) / 4 := by
  have h1 : a.form (u + v) (u + v) = a.form u u + 2 * a.form u v + a.form v v := by
    simp only [map_add, LinearMap.add_apply, a.symm v u]; ring
  have h2 : a.form (u - v) (u - v) = a.form u u - 2 * a.form u v + a.form v v := by
    simp only [map_sub, LinearMap.sub_apply, a.symm v u]; ring
  linarith

/-- Extensionality for `ClosedSymmetricForm` from equality of domains and quadratic forms. -/
theorem ext_diag {a b : ClosedSymmetricForm H} (hdom : a.domain = b.domain)
    (hdiag : ∀ u : a.domain, a.form u u = b.form ⟨u, hdom ▸ u.2⟩ ⟨u, hdom ▸ u.2⟩) : a = b :=
  ext hdom fun u v ↦ by
    rw [a.polarization u v, b.polarization ⟨u, hdom ▸ u.2⟩ ⟨v, hdom ▸ v.2⟩]
    exact congrArg (· / 4) (congrArg₂ (· - ·) (hdiag (u + v)) (hdiag (u - v)))

/-- Cauchy–Schwarz inequality `(a.form u v) ^ 2 ≤ a.form u u * a.form v v`. -/
theorem sq_le_mul (a : ClosedSymmetricForm H) (u v : a.domain) :
    (a.form u v) ^ 2 ≤ a.form u u * a.form v v := bilin_sq_le_mul a.symm a.nonneg u v

/-- Square-root Cauchy–Schwarz bound `|a.form u v| ≤ √(a.form u u) * √(a.form v v)`. -/
theorem abs_le_sqrt_mul_sqrt (a : ClosedSymmetricForm H) (u v : a.domain) :
    |a.form u v| ≤ Real.sqrt (a.form u u) * Real.sqrt (a.form v v) := by
  have hsq : |a.form u v| ^ 2 ≤ (Real.sqrt (a.form u u) * Real.sqrt (a.form v v)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (a.nonneg u), Real.sq_sqrt (a.nonneg v)]
    exact a.sq_le_mul u v
  nlinarith [abs_nonneg (a.form u v),
    mul_nonneg (Real.sqrt_nonneg (a.form u u)) (Real.sqrt_nonneg (a.form v v))]

/-- The squared form norm `‖u‖_a² = a(u, u) + ‖u‖²` on `a.domain`. -/
def formNormSq (a : ClosedSymmetricForm H) (u : a.domain) : ℝ := a.form u u + ‖(u : H)‖ ^ 2

theorem formNormSq_def (a : ClosedSymmetricForm H) (u : a.domain) :
    a.formNormSq u = a.form u u + ‖(u : H)‖ ^ 2 := by rfl

lemma formNormSq_nonneg (a : ClosedSymmetricForm H) (u : a.domain) : 0 ≤ a.formNormSq u :=
  add_nonneg (a.nonneg u) (sq_nonneg _)

lemma norm_sq_le_formNormSq (a : ClosedSymmetricForm H) (u : a.domain) :
    ‖(u : H)‖ ^ 2 ≤ a.formNormSq u := le_add_of_nonneg_left (a.nonneg u)

lemma form_le_formNormSq (a : ClosedSymmetricForm H) (u : a.domain) :
    a.form u u ≤ a.formNormSq u := le_add_of_nonneg_right (sq_nonneg _)

/-- The form norm `‖u‖_a = √(a(u, u) + ‖u‖²)` on `a.domain`. -/
def formNorm (a : ClosedSymmetricForm H) (u : a.domain) : ℝ := Real.sqrt (a.formNormSq u)

theorem formNorm_def (a : ClosedSymmetricForm H) (u : a.domain) :
    a.formNorm u = Real.sqrt (a.formNormSq u) := by rfl

lemma formNorm_nonneg (a : ClosedSymmetricForm H) (u : a.domain) : 0 ≤ a.formNorm u :=
  Real.sqrt_nonneg _

@[simp, grind =] lemma formNorm_sq (a : ClosedSymmetricForm H) (u : a.domain) :
    a.formNorm u ^ 2 = a.formNormSq u := Real.sq_sqrt (a.formNormSq_nonneg u)

lemma norm_le_formNorm (a : ClosedSymmetricForm H) (u : a.domain) : ‖(u : H)‖ ≤ a.formNorm u := by
  nlinarith [norm_nonneg (u : H), a.formNorm_nonneg u, a.formNorm_sq u, a.norm_sq_le_formNormSq u]

lemma abs_form_le (a : ClosedSymmetricForm H) (u v : a.domain) :
    |a.form u v| ≤ a.formNorm u * a.formNorm v :=
  (a.abs_le_sqrt_mul_sqrt u v).trans <| mul_le_mul (Real.sqrt_le_sqrt (a.form_le_formNormSq u))
    (Real.sqrt_le_sqrt (a.form_le_formNormSq v)) (Real.sqrt_nonneg _) (a.formNorm_nonneg u)

end ClosedSymmetricForm

/-- Wrapper equipping `a.domain` with the complete Hilbert space inner product
`⟪u, v⟫_a = a(u, v) + ⟪u, v⟫_H`, whose induced norm is `a.formNorm`. -/
@[ext]
structure FormHilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a : ClosedSymmetricForm H) where
  /-- The underlying element of the form domain `a.domain`. -/
  val : a.domain

namespace FormHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {a : ClosedSymmetricForm H}

instance instAddCommGroup : AddCommGroup (FormHilbert a) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := FormHilbert.ext (add_assoc _ _ _); zero_add _ := FormHilbert.ext (zero_add _)
  add_zero _ := FormHilbert.ext (add_zero _); add_comm _ _ := FormHilbert.ext (add_comm _ _)
  neg_add_cancel _ := FormHilbert.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := FormHilbert.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := FormHilbert.ext (zero_nsmul _); nsmul_succ _ _ := FormHilbert.ext (succ_nsmul _ _)
  zsmul_zero' _ := FormHilbert.ext (zero_zsmul _)
  zsmul_succ' _ _ := FormHilbert.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := FormHilbert.ext (SubNegMonoid.zsmul_neg' _ _)

instance instModule : Module ℝ (FormHilbert a) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := FormHilbert.ext (one_smul _ _); mul_smul _ _ _ := FormHilbert.ext (mul_smul _ _ _)
  smul_zero _ := FormHilbert.ext (smul_zero _); smul_add _ _ _ := FormHilbert.ext (smul_add _ _ _)
  add_smul _ _ _ := FormHilbert.ext (add_smul _ _ _); zero_smul _ := FormHilbert.ext (zero_smul _ _)

@[simp, grind =] lemma val_zero : (0 : FormHilbert a).val = 0 := rfl

@[simp, grind =] lemma val_add (u v : FormHilbert a) : (u + v).val = u.val + v.val := rfl

@[simp, grind =] lemma val_neg (u : FormHilbert a) : (-u).val = -u.val := rfl

@[simp, grind =] lemma val_sub (u v : FormHilbert a) : (u - v).val = u.val - v.val := rfl

@[simp, grind =] lemma val_smul (c : ℝ) (u : FormHilbert a) : (c • u).val = c • u.val := rfl

/-- The real inner product `a(u, v) + ⟪u, v⟫_H` on `FormHilbert a`. -/
def formInner (u v : FormHilbert a) : ℝ := a.form u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℝ

lemma formInner_def (u v : FormHilbert a) :
    formInner u v = a.form u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℝ := by rfl

private lemma formInner_self (u : FormHilbert a) : formInner u u = a.formNormSq u.val := by
  rw [formInner_def, ClosedSymmetricForm.formNormSq_def, real_inner_self_eq_norm_sq]

/-- The `InnerProductSpace.Core` structure underlying `FormHilbert a`. -/
@[instance_reducible]
def formCore (a : ClosedSymmetricForm H) : InnerProductSpace.Core ℝ (FormHilbert a) where
  inner := formInner
  conj_inner_symm u v := by
    simp only [formInner, starRingEnd_apply, star_trivial, a.symm u.val v.val, real_inner_comm]
  re_inner_nonneg u := by rw [RCLike.re_to_real, formInner_self]; exact a.formNormSq_nonneg u.val
  add_left u v w := by
    simp only [formInner, val_add, map_add, LinearMap.add_apply, Submodule.coe_add,
      inner_add_left]; ring
  smul_left u v c := by
    simp only [formInner, val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Submodule.coe_smul, real_inner_smul_left, starRingEnd_apply, star_trivial]; ring
  definite u hu := by
    have hre : a.formNormSq u.val = 0 := by rw [← formInner_self, hu]
    exact FormHilbert.ext (Subtype.ext (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (u.val : H), hre ▸ a.norm_sq_le_formNormSq u.val])
      (norm_nonneg _))))

instance instNormedAddCommGroup : NormedAddCommGroup (FormHilbert a) :=
  (formCore a).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (FormHilbert a) :=
  let _ := formCore a
  { toInner := (formCore a).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)).norm_smul_le
    norm_sq_eq_re_inner u := by
      change (Real.sqrt (RCLike.re (formInner u u))) ^ 2 = RCLike.re (formInner u u)
      rw [RCLike.re_to_real, formInner_self]; exact Real.sq_sqrt (a.formNormSq_nonneg u.val)
    conj_inner_symm := (formCore a).conj_inner_symm
    add_left := (formCore a).add_left
    smul_left := (formCore a).smul_left }

@[simp, grind =] theorem inner_def (u v : FormHilbert a) :
    ⟪u, v⟫_ℝ = a.form u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℝ := by rfl

@[simp, grind =] theorem norm_eq_formNorm (u : FormHilbert a) : ‖u‖ = a.formNorm u.val := by
  change Real.sqrt (RCLike.re (formInner u u)) = Real.sqrt (a.formNormSq u.val)
  rw [RCLike.re_to_real, formInner_self]

theorem norm_sq_eq_formNormSq (u : FormHilbert a) : ‖u‖ ^ 2 = a.formNormSq u.val := by
  rw [norm_eq_formNorm, a.formNorm_sq]

theorem norm_val_le (u : FormHilbert a) : ‖(u.val : H)‖ ≤ ‖u‖ := by
  rw [norm_eq_formNorm]; exact a.norm_le_formNorm u.val

instance instCompleteSpace : CompleteSpace (FormHilbert a) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨v, hv⟩ := a.isClosed_form (fun n ↦ (u n).val) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd : ‖u m - u n‖ < Real.sqrt ε := by simpa [dist_eq_norm] using hN m hm n hn
      have hsq : ‖u m - u n‖ ^ 2 < ε :=
        (by nlinarith [norm_nonneg (u m - u n)] : _ < (Real.sqrt ε) ^ 2).trans_eq
          (Real.sq_sqrt hε.le)
      simpa [norm_sq_eq_formNormSq, ClosedSymmetricForm.formNormSq_def] using hsq
    refine ⟨⟨v⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := (hv.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists_forall_of_atTop
    exact ⟨N, fun n hn ↦ by
      rw [dist_eq_norm, norm_eq_formNorm, ClosedSymmetricForm.formNorm_def]
      exact (Real.sqrt_lt' hε).mpr (hN n hn)⟩

/-- Continuous 1-Lipschitz inclusion of `FormHilbert a` into the ambient Hilbert space `H`. -/
def toH (a : ClosedSymmetricForm H) : FormHilbert a →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : H), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by simpa using u.norm_val_le)

theorem toH_def (a : ClosedSymmetricForm H) (u : FormHilbert a) : toH a u = (u.val : H) := by rfl

@[simp, grind =] theorem toH_apply (u : FormHilbert a) : toH a u = (u.val : H) := by rfl

end FormHilbert

namespace ClosedSymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def formDual (a : ClosedSymmetricForm H) (w : a.domain) : StrongDual ℝ (FormHilbert a) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ a.form w v.val
      map_add' := fun _ _ ↦ by simp only [FormHilbert.val_add, map_add]
      map_smul' := fun _ _ ↦ by
        simp only [FormHilbert.val_smul, map_smul, smul_eq_mul, RingHom.id_apply] }
    (a.formNorm w) fun v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs,
        FormHilbert.norm_eq_formNorm] using a.abs_form_le w v.val

private lemma exists_subseq_weak_tendsto_of_bdd_form (a : ClosedSymmetricForm H)
    (u : ℕ → a.domain) {x : H} (hbdd : BddAbove (Set.range fun n ↦ a.form (u n) (u n)))
    (hlim : Tendsto (fun n ↦ (u n : H)) atTop (𝓝 x)) :
    ∃ (hx : x ∈ a.domain) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (FormHilbert a) ⟨u (φ k)⟩) atTop
        (𝓝 (toWeakSpace ℝ (FormHilbert a) ⟨⟨x, hx⟩⟩)) := by
  obtain ⟨M₁, hM₁⟩ := hbdd
  obtain ⟨M₂, hM₂⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall (0 : H)
  let R : ℝ := Real.sqrt (max M₁ 0 + max M₂ 0 ^ 2)
  have hball : ∀ n, (⟨u n⟩ : FormHilbert a) ∈ Metric.closedBall (0 : FormHilbert a) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, FormHilbert.norm_eq_formNorm, formNorm_def]
    refine Real.sqrt_le_sqrt ?_; rw [formNormSq_def]
    have h1 : a.form (u n) (u n) ≤ max M₁ 0 := (hM₁ ⟨n, rfl⟩).trans (le_max_left _ _)
    have hn2 : ‖(u n : H)‖ ≤ M₂ := by simpa [Metric.mem_closedBall] using hM₂ ⟨n, rfl⟩
    have h2 : ‖(u n : H)‖ ^ 2 ≤ max M₂ 0 ^ 2 := sq_le_sq'
      (by linarith [norm_nonneg (u n : H), le_max_right M₂ 0]) (hn2.trans (le_max_left _ _))
    linarith
  obtain ⟨w, -, φ, hφ, hw_lim⟩ := (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (InnerProductSpace.isCompact_toWeakSpace_closedBall (𝕜 := ℝ) (0 : FormHilbert a) R))
    (x := fun n ↦ toWeakSpace ℝ (FormHilbert a) ⟨u n⟩) (fun n ↦ Set.mem_image_of_mem _ (hball n))
  set wFH : FormHilbert a := (toWeakSpace ℝ (FormHilbert a)).symm w
  have hw_lim' : Tendsto (fun k ↦ toWeakSpace ℝ (FormHilbert a) ⟨u (φ k)⟩) atTop
      (𝓝 (toWeakSpace ℝ (FormHilbert a) wFH)) := by
    simpa only [wFH, LinearEquiv.apply_symm_apply, Function.comp_def] using hw_lim
  have hw_val : (wFH.val : H) = x := by
    have hweak_H : Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k) : H)) atTop
        (𝓝 (toWeakSpace ℝ H (wFH.val : H))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      simpa only [ContinuousLinearMap.comp_apply, FormHilbert.toH_apply] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto).mp hw_lim'
          (f.comp (FormHilbert.toH a))
    have hsw :=
      (toWeakSpaceCLM ℝ H).continuous.continuousAt.tendsto.comp (hlim.comp hφ.tendsto_atTop)
    exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hweak_H hsw)
  refine ⟨hw_val ▸ wFH.val.2, φ, hφ, ?_⟩
  rwa [← show wFH = ⟨⟨x, hw_val ▸ wFH.val.2⟩⟩ from FormHilbert.ext (Subtype.ext hw_val)]

/-- **Weak sequential lower semicontinuity** of a closed symmetric form: if `(u_n)` is a sequence
in `a.domain` converging in `H` to `x` with uniformly bounded energies `a(u_n, u_n)`, then
`x ∈ a.domain` and `a(x, x) ≤ liminf_{n → ∞} a(u_n, u_n)`. -/
theorem exists_mem_domain_and_form_le_liminf (a : ClosedSymmetricForm H) (u : ℕ → a.domain)
    {x : H} (hbdd : BddAbove (Set.range fun n ↦ a.form (u n) (u n)))
    (hlim : Tendsto (fun n ↦ (u n : H)) atTop (𝓝 x)) :
    ∃ hx : x ∈ a.domain,
      a.form ⟨x, hx⟩ ⟨x, hx⟩ ≤ Filter.liminf (fun n ↦ a.form (u n) (u n)) atTop := by
  obtain ⟨hx, -, -, -⟩ := a.exists_subseq_weak_tendsto_of_bdd_form u hbdd hlim
  refine ⟨hx, ?_⟩; by_contra hlt; push Not at hlt
  set L : ℝ := Filter.liminf (fun n ↦ a.form (u n) (u n)) atTop
  set m : ℝ := (L + a.form ⟨x, hx⟩ ⟨x, hx⟩) / 2
  have hfreq : ∃ᶠ n in atTop, a.form (u n) (u n) < m := fun hev ↦
    (by dsimp only [m]; linarith : L < m).not_ge <| Filter.le_liminf_of_le
      hbdd.isBoundedUnder_of_range.isCoboundedUnder_ge (hev.mono fun _ h ↦ not_lt.mp h)
  obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨hx', φ, _, hweak⟩ := a.exists_subseq_weak_tendsto_of_bdd_form (u ∘ ψ)
    ⟨m, by rintro _ ⟨k, rfl⟩; exact (hψ k).le⟩ (hlim.comp hψ_mono.tendsto_atTop)
  have hF : Tendsto (fun k ↦ a.formDual ⟨x, hx⟩ ⟨u (ψ (φ k))⟩) atTop
      (𝓝 (a.formDual ⟨x, hx⟩ ⟨⟨x, hx'⟩⟩)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto).mp hweak (a.formDual ⟨x, hx⟩)
  have hlim_le := le_of_tendsto ((tendsto_const_nhds.mul hF).sub tendsto_const_nhds) <|
    Eventually.of_forall fun k ↦ by
      have hnn := a.nonneg (u (ψ (φ k)) - ⟨x, hx⟩)
      simp only [map_sub, LinearMap.sub_apply, a.symm (u (ψ (φ k))) ⟨x, hx⟩] at hnn
      change 2 * a.form ⟨x, hx⟩ (u (ψ (φ k))) - a.form ⟨x, hx⟩ ⟨x, hx⟩ ≤ m; linarith [hψ (φ k)]
  change 2 * a.form ⟨x, hx⟩ ⟨x, hx⟩ - a.form ⟨x, hx⟩ ⟨x, hx⟩ ≤ m at hlim_le
  dsimp only [m] at hlim_le; linarith

/-! ### Lax–Milgram resolvent, self-adjoint operator, and contraction semigroup -/

private def shiftedBilin (a : ClosedSymmetricForm H) (lam : ℝ) :
    FormHilbert a →L[ℝ] FormHilbert a →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ a.form u.val v.val + lam * ⟪(u.val : H), (v.val : H)⟫_ℝ
          map_add' := fun _ _ ↦ by
            simp only [FormHilbert.val_add, map_add, Submodule.coe_add, inner_add_right]; ring
          map_smul' := fun _ _ ↦ by
            simp only [FormHilbert.val_smul, map_smul, Submodule.coe_smul, real_inner_smul_right,
              smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun _ _ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          FormHilbert.val_add, map_add, Submodule.coe_add, inner_add_left]; ring
      map_smul' := fun _ _ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          FormHilbert.val_smul, map_smul, Submodule.coe_smul, real_inner_smul_left, smul_eq_mul,
          RingHom.id_apply]; ring }
    (1 + |lam|) fun u v ↦ by
      change |a.form u.val v.val + lam * ⟪(u.val : H), (v.val : H)⟫_ℝ| ≤ _
      have h1 : |a.form u.val v.val| ≤ 1 * ‖u‖ * ‖v‖ := by
        simpa [one_mul, FormHilbert.norm_eq_formNorm] using a.abs_form_le u.val v.val
      have h2 : |lam * ⟪(u.val : H), (v.val : H)⟫_ℝ| ≤ |lam| * ‖u‖ * ‖v‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul u.norm_val_le v.norm_val_le (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
      exact (abs_add_le _ _).trans (by linarith)

private lemma isCoercive_shiftedBilin (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) :
    _root_.IsCoercive (a.shiftedBilin lam) := ⟨min 1 lam, lt_min zero_lt_one hlam, fun u ↦ by
  rw [mul_assoc, ← sq, FormHilbert.norm_sq_eq_formNormSq, formNormSq_def]
  change min 1 lam * (a.form u.val u.val + ‖(u.val : H)‖ ^ 2) ≤
    a.form u.val u.val + lam * ⟪(u.val : H), (u.val : H)⟫_ℝ
  rw [real_inner_self_eq_norm_sq, mul_add]
  exact add_le_add (mul_le_of_le_one_left (a.nonneg u.val) (min_le_left _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))⟩

private def formRhs (a : ClosedSymmetricForm H) (f : H) : StrongDual ℝ (FormHilbert a) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟪f, (v.val : H)⟫_ℝ
      map_add' := fun _ _ ↦ by simp only [FormHilbert.val_add, Submodule.coe_add, inner_add_right]
      map_smul' := fun _ _ ↦ by
        simp only [FormHilbert.val_smul, Submodule.coe_smul, real_inner_smul_right, smul_eq_mul,
          RingHom.id_apply] }
    ‖f‖ fun v ↦ (abs_real_inner_le_norm f (v.val : H)).trans
      (mul_le_mul_of_nonneg_left v.norm_val_le (norm_nonneg _))

/-- The Lax–Milgram form resolvent `(L + λ I)⁻¹ : H →L[ℝ] H` for `λ > 0`. -/
def resolvent (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) : H →L[ℝ] H :=
  let hB := a.isCoercive_shiftedBilin hlam
  let sol : H → FormHilbert a := fun f ↦ hB.solutionOfFunctional (a.formRhs f)
  have hvar (f : H) (ψ : a.domain) :
      a.form (sol f).val ψ + lam * ⟪((sol f).val : H), (ψ : H)⟫_ℝ = ⟪f, (ψ : H)⟫_ℝ :=
    hB.apply_solutionOfFunctional_eq (a.formRhs f) ⟨ψ⟩
  have huniq (f : H) (u : a.domain)
      (hu : ∀ ψ : a.domain, a.form u ψ + lam * ⟪(u : H), (ψ : H)⟫_ℝ = ⟪f, (ψ : H)⟫_ℝ) :
      (⟨u⟩ : FormHilbert a) = sol f := hB.eq_solutionOfFunctional fun v ↦ hu v.val
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((sol f).val : H)
      map_add' := fun f₁ f₂ ↦ (congrArg (fun w : FormHilbert a ↦ (w.val : H)) <|
        huniq (f₁ + f₂) ((sol f₁).val + (sol f₂).val) fun ψ ↦ by
          simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left]
          linarith [hvar f₁ ψ, hvar f₂ ψ]).symm
      map_smul' := fun c f ↦ (congrArg (fun w : FormHilbert a ↦ (w.val : H)) <|
        huniq (c • f) (c • (sol f).val) fun ψ ↦ by
          simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, real_inner_smul_left,
            smul_eq_mul]; linarith [congrArg (c * ·) (hvar f ψ)]).symm }
    lam⁻¹ fun f ↦ by
      change ‖((sol f).val : H)‖ ≤ lam⁻¹ * ‖f‖
      have h0 := hvar f (sol f).val; rw [real_inner_self_eq_norm_sq] at h0
      have hcs : ⟪f, ((sol f).val : H)⟫_ℝ ≤ ‖((sol f).val : H)‖ * ‖f‖ := by
        rw [real_inner_comm]; exact real_inner_le_norm _ _
      have hle : lam * ‖((sol f).val : H)‖ ^ 2 ≤ ‖((sol f).val : H)‖ * ‖f‖ := by
        linarith [a.nonneg (sol f).val]
      rcases eq_or_lt_of_le (norm_nonneg ((sol f).val : H)) with hnorm0 | hpos
      · rw [← hnorm0]; positivity
      · rw [inv_mul_eq_div, le_div_iff₀ hlam]; nlinarith

/-- Totalized resolvent family `lam ↦ (if 0 < lam then a.resolvent h else 0)` on `ℝ`. -/
def resolventFun (a : ClosedSymmetricForm H) (lam : ℝ) : H →L[ℝ] H :=
  if h : 0 < lam then a.resolvent h else 0

theorem resolventFun_def (a : ClosedSymmetricForm H) (lam : ℝ) :
    a.resolventFun lam = if h : 0 < lam then a.resolvent h else 0 := by rfl

@[simp, grind =] theorem resolventFun_of_pos (a : ClosedSymmetricForm H) {lam : ℝ}
    (hlam : 0 < lam) : a.resolventFun lam = a.resolvent hlam := by
  rw [resolventFun_def]; split_ifs; rfl

@[simp, grind =] theorem resolventFun_of_nonpos (a : ClosedSymmetricForm H) {lam : ℝ}
    (hlam : lam ≤ 0) : a.resolventFun lam = 0 := by
  rw [resolventFun_def]; split_ifs with h; · exact absurd h (not_lt_of_ge hlam)
  · rfl

theorem resolvent_mem_domain (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    a.resolvent hlam f ∈ a.domain :=
  ((a.isCoercive_shiftedBilin hlam).solutionOfFunctional (a.formRhs f)).val.2

/-- Variational identity `a(R_λ f, ψ) + λ ⟪R_λ f, ψ⟫_ℝ = ⟪f, ψ⟫_ℝ` for all `ψ ∈ a.domain`. -/
theorem form_resolvent_add_smul_inner (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) (ψ : a.domain) :
    a.form ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩ ψ +
      lam * ⟪a.resolvent hlam f, (ψ : H)⟫_ℝ = ⟪f, (ψ : H)⟫_ℝ :=
  (a.isCoercive_shiftedBilin hlam).apply_solutionOfFunctional_eq (a.formRhs f) ⟨ψ⟩

/-- Uniqueness of the variational solution characterizing `a.resolvent hlam f`. -/
theorem eq_of_form_resolvent_eq (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    {f : H} {u : a.domain}
    (hu : ∀ ψ : a.domain, a.form u ψ + lam * ⟪(u : H), (ψ : H)⟫_ℝ = ⟪f, (ψ : H)⟫_ℝ) :
    (u : H) = a.resolvent hlam f :=
  congrArg (fun w : FormHilbert a ↦ (w.val : H)) <|
    (a.isCoercive_shiftedBilin hlam).eq_solutionOfFunctional (ℓ := a.formRhs f) fun v ↦ hu v.val

/-- Symmetry of the form resolvent: `⟪R_λ f, g⟫_ℝ = ⟪f, R_λ g⟫_ℝ`. -/
theorem resolvent_symm (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) (f g : H) :
    ⟪a.resolvent hlam f, g⟫_ℝ = ⟪f, a.resolvent hlam g⟫_ℝ := by
  have h1 := a.form_resolvent_add_smul_inner hlam f
    ⟨a.resolvent hlam g, a.resolvent_mem_domain hlam g⟩
  have h2 := a.form_resolvent_add_smul_inner hlam g
    ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩
  dsimp only at h1 h2; rw [a.symm, real_inner_comm (a.resolvent hlam f) (a.resolvent hlam g),
    real_inner_comm (a.resolvent hlam f) g] at h2; linarith

@[simp, grind =] theorem adjoint_resolvent (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousLinearMap.adjoint (a.resolvent hlam) = a.resolvent hlam := by
  ext g; refine ext_inner_right ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, a.resolvent_symm hlam]

/-- Nonnegativity of `⟪R_λ f, f⟫_ℝ`. -/
theorem inner_resolvent_nonneg (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    0 ≤ ⟪a.resolvent hlam f, f⟫_ℝ := by
  have h := a.form_resolvent_add_smul_inner hlam f
    ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩
  dsimp only at h; rw [real_inner_self_eq_norm_sq, real_inner_comm (a.resolvent hlam f) f] at h
  linarith [a.nonneg ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩,
    mul_nonneg hlam.le (sq_nonneg ‖a.resolvent hlam f‖)]

/-- Quantitative resolvent norm bound `λ ‖R_λ f‖ ≤ ‖f‖`. -/
theorem mul_norm_resolvent_le (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    lam * ‖a.resolvent hlam f‖ ≤ ‖f‖ := by
  have h := a.form_resolvent_add_smul_inner hlam f
    ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩
  dsimp only at h; rw [real_inner_self_eq_norm_sq] at h
  have hcs : ⟪f, a.resolvent hlam f⟫_ℝ ≤ ‖a.resolvent hlam f‖ * ‖f‖ := by
    rw [real_inner_comm]; exact real_inner_le_norm _ _
  have hnn := a.nonneg ⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩
  rcases eq_or_lt_of_le (norm_nonneg (a.resolvent hlam f)) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · nlinarith

/-- Contraction resolvent operator norm bound `‖R_λ‖ ≤ λ⁻¹`. -/
theorem norm_resolvent_le (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) :
    ‖a.resolvent hlam‖ ≤ lam⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun f ↦ by
    rw [inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]; exact a.mul_norm_resolvent_le hlam f

/-- Injectivity of the form resolvent `a.resolvent hlam`. -/
theorem resolvent_injective (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (a.resolvent hlam) := fun f g hfg ↦
  a.dense_domain.eq_of_inner_right ℝ fun ψ hψ ↦ by
    have h1 := a.form_resolvent_add_smul_inner hlam f ⟨ψ, hψ⟩
    have h2 := a.form_resolvent_add_smul_inner hlam g ⟨ψ, hψ⟩
    have hsub : (⟨a.resolvent hlam f, a.resolvent_mem_domain hlam f⟩ : a.domain) =
        ⟨a.resolvent hlam g, a.resolvent_mem_domain hlam g⟩ := Subtype.ext hfg
    rw [hsub, hfg] at h1; rw [real_inner_comm f ψ, real_inner_comm g ψ]; linarith

/-- The domain of the self-adjoint operator associated with `a`. -/
def operatorDomain (a : ClosedSymmetricForm H) : Submodule ℝ H where
  carrier := {u : H | ∃ hu : u ∈ a.domain, ∃ v : H,
    ∀ ψ : a.domain, a.form ⟨u, hu⟩ ψ = ⟪v, (ψ : H)⟫_ℝ}
  zero_mem' := ⟨a.domain.zero_mem, 0, fun ψ ↦ by change a.form 0 ψ = ⟪(0 : H), (ψ : H)⟫_ℝ; simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨hu₁, v₁, hv₁⟩ ⟨hu₂, v₂, hv₂⟩
    exact ⟨a.domain.add_mem hu₁ hu₂, v₁ + v₂, fun ψ ↦ by
      rw [show (⟨u₁ + u₂, a.domain.add_mem hu₁ hu₂⟩ : a.domain) = ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ from rfl,
        map_add, LinearMap.add_apply, hv₁ ψ, hv₂ ψ, inner_add_left]⟩
  smul_mem' := by
    rintro c u ⟨hu, v, hv⟩
    exact ⟨a.domain.smul_mem c hu, c • v, fun ψ ↦ by
      rw [show (⟨c • u, a.domain.smul_mem c hu⟩ : a.domain) = c • ⟨u, hu⟩ from rfl,
        map_smul, LinearMap.smul_apply, hv ψ, real_inner_smul_left, smul_eq_mul]⟩

/-- The associated nonnegative self-adjoint unbounded operator `L : H →ₗ.[ℝ] H`. -/
def operator (a : ClosedSymmetricForm H) : H →ₗ.[ℝ] H where
  domain := a.operatorDomain
  toFun :=
    { toFun := fun u ↦ Classical.choose (Classical.choose_spec u.2)
      map_add' := fun u₁ u₂ ↦ a.dense_domain.eq_of_inner_right ℝ fun ψ hψ ↦ by
        have hmk : (⟨((u₁ + u₂ : a.operatorDomain) : H), Classical.choose (u₁ + u₂).2⟩ :
            a.domain) = ⟨u₁.1, Classical.choose u₁.2⟩ + ⟨u₂.1, Classical.choose u₂.2⟩ :=
          Subtype.ext (Submodule.coe_add u₁ u₂)
        rw [real_inner_comm _ ψ, real_inner_comm (_ + _) ψ,
          ← Classical.choose_spec (Classical.choose_spec (u₁ + u₂).2) ⟨ψ, hψ⟩, hmk, map_add,
          LinearMap.add_apply, Classical.choose_spec (Classical.choose_spec u₁.2) ⟨ψ, hψ⟩,
          Classical.choose_spec (Classical.choose_spec u₂.2) ⟨ψ, hψ⟩, inner_add_left]
      map_smul' := fun c u ↦ a.dense_domain.eq_of_inner_right ℝ fun ψ hψ ↦ by
        have hmk : (⟨((c • u : a.operatorDomain) : H), Classical.choose (c • u).2⟩ : a.domain) =
            c • ⟨u.1, Classical.choose u.2⟩ := Subtype.ext (Submodule.coe_smul c u)
        rw [real_inner_comm _ ψ, RingHom.id_apply, real_inner_comm (c • _) ψ,
          ← Classical.choose_spec (Classical.choose_spec (c • u).2) ⟨ψ, hψ⟩, hmk, map_smul,
          LinearMap.smul_apply, Classical.choose_spec (Classical.choose_spec u.2) ⟨ψ, hψ⟩,
          real_inner_smul_left, smul_eq_mul] }

theorem mem_operator_domain_iff (a : ClosedSymmetricForm H) (u : H) :
    u ∈ a.operator.domain ↔
      ∃ hu : u ∈ a.domain, ∃ v : H, ∀ ψ : a.domain, a.form ⟨u, hu⟩ ψ = ⟪v, (ψ : H)⟫_ℝ := Iff.rfl

theorem operator_domain_le (a : ClosedSymmetricForm H) : a.operator.domain ≤ a.domain :=
  fun _ hu ↦ Classical.choose hu

theorem form_eq_inner_operator (a : ClosedSymmetricForm H) (u : a.operator.domain) (ψ : a.domain) :
    a.form ⟨u.1, a.operator_domain_le u.2⟩ ψ = ⟪a.operator u, (ψ : H)⟫_ℝ :=
  Classical.choose_spec (Classical.choose_spec u.2) ψ

theorem operator_apply_eq (a : ClosedSymmetricForm H) (u : a.operator.domain) {v : H}
    (hv : ∀ ψ : a.domain, a.form ⟨u.1, a.operator_domain_le u.2⟩ ψ = ⟪v, (ψ : H)⟫_ℝ) :
    a.operator u = v := a.dense_domain.eq_of_inner_right ℝ fun ψ hψ ↦ by
  rw [real_inner_comm (a.operator u) ψ, real_inner_comm v ψ,
    ← a.form_eq_inner_operator u ⟨ψ, hψ⟩, hv ⟨ψ, hψ⟩]

theorem operator_symm (a : ClosedSymmetricForm H) (u v : a.operator.domain) :
    ⟪a.operator u, (v : H)⟫_ℝ = ⟪(u : H), a.operator v⟫_ℝ := by
  rw [← a.form_eq_inner_operator u ⟨v.1, a.operator_domain_le v.2⟩,
    a.symm, a.form_eq_inner_operator v ⟨u.1, a.operator_domain_le u.2⟩, real_inner_comm]

theorem inner_operator_nonneg (a : ClosedSymmetricForm H) (u : a.operator.domain) :
    0 ≤ ⟪a.operator u, (u : H)⟫_ℝ := by
  rw [← a.form_eq_inner_operator u ⟨u.1, a.operator_domain_le u.2⟩]; exact a.nonneg _

theorem resolvent_mem_operator_domain (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) : a.resolvent hlam f ∈ a.operator.domain :=
  ⟨a.resolvent_mem_domain hlam f, f - lam • a.resolvent hlam f, fun ψ ↦ by
    have h := a.form_resolvent_add_smul_inner hlam f ψ
    rw [inner_sub_left, real_inner_smul_left]; linarith⟩

/-- Operator identity `(L + λ I) R_λ f = f` for `λ > 0`. -/
theorem operator_resolvent_add_smul (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (f : H) : a.operator ⟨a.resolvent hlam f, a.resolvent_mem_operator_domain hlam f⟩ +
      lam • a.resolvent hlam f = f := by
  have heq : a.operator ⟨a.resolvent hlam f, a.resolvent_mem_operator_domain hlam f⟩ =
      f - lam • a.resolvent hlam f := a.operator_apply_eq _ fun ψ ↦ by
    have h := a.form_resolvent_add_smul_inner hlam f ψ
    rw [inner_sub_left, real_inner_smul_left]; linarith
  rw [heq, sub_add_cancel]

/-- Left-inverse identity `R_λ (L u + λ u) = u` for `u ∈ D(L)` and `λ > 0`. -/
theorem resolvent_operator_add_smul (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (u : a.operator.domain) : a.resolvent hlam (a.operator u + lam • (u : H)) = (u : H) :=
  (a.eq_of_form_resolvent_eq hlam (u := ⟨u.1, a.operator_domain_le u.2⟩) fun ψ ↦ by
    rw [a.form_eq_inner_operator u ψ, inner_add_left, real_inner_smul_left]).symm

/-- `-(a.resolvent hlam)` is the resolvent of `a.operator` at `-λ`. -/
theorem isResolventAt_neg_resolvent (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt a.operator (-lam) (-(a.resolvent hlam)) where
  mem_domain f := by
    rw [FunLike.coe_neg, Pi.neg_apply]
    exact a.operator.domain.neg_mem (a.resolvent_mem_operator_domain hlam f)
  smul_sub_apply f := by
    have hmem := a.resolvent_mem_operator_domain hlam f
    rw [show (⟨(-(a.resolvent hlam)) f, a.operator.domain.neg_mem hmem⟩ : a.operator.domain) =
        -⟨a.resolvent hlam f, hmem⟩ from Subtype.ext (by simp), a.operator.map_neg,
      FunLike.coe_neg, Pi.neg_apply, neg_smul, smul_neg, neg_neg, sub_neg_eq_add, add_comm]
    exact a.operator_resolvent_add_smul hlam f
  apply_smul_sub u := by
    rw [FunLike.coe_neg, Pi.neg_apply, neg_smul,
      show -(lam • (u : H)) - a.operator u = -(a.operator u + lam • (u : H)) by abel,
      map_neg, neg_neg, a.resolvent_operator_add_smul hlam u]

theorem neg_mem_resolventSet_operator (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) :
    -lam ∈ a.operator.resolventSet := (a.isResolventAt_neg_resolvent hlam).mem_resolventSet

theorem resolvent_eq_neg_operator_resolvent (a : ClosedSymmetricForm H) {lam : ℝ}
    (hlam : 0 < lam) : a.resolvent hlam = -(a.operator.resolvent (-lam)) := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt (a.isResolventAt_neg_resolvent hlam), neg_neg]

/-- Density of `a.operator.domain` in `FormHilbert a`. -/
theorem dense_operator_domain_formHilbert (a : ClosedSymmetricForm H) :
    Dense {u : FormHilbert a | (u.val : H) ∈ a.operator.domain} := by
  let M : Submodule ℝ (FormHilbert a) :=
    { carrier := {u : FormHilbert a | (u.val : H) ∈ a.operator.domain}
      zero_mem' := a.operator.domain.zero_mem
      add_mem' := fun hu hv ↦ a.operator.domain.add_mem hu hv
      smul_mem' := fun c _ hu ↦ a.operator.domain.smul_mem c hu }
  change Dense (M : Set (FormHilbert a))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro x hx
  let u₀ : FormHilbert a := ⟨⟨a.resolvent one_pos (x.val : H), a.resolvent_mem_domain one_pos _⟩⟩
  have h0 : ⟪u₀, x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal M x).mp hx u₀ (a.resolvent_mem_operator_domain one_pos _)
  have h1 := a.form_resolvent_add_smul_inner one_pos (x.val : H) x.val
  rw [one_mul, ← FormHilbert.inner_def u₀ x, h0, real_inner_self_eq_norm_sq] at h1
  exact FormHilbert.ext (Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h1.symm)))

/-- Density of `a.operator.domain` in `H`. -/
theorem dense_operator_domain (a : ClosedSymmetricForm H) : Dense (a.operator.domain : Set H) := by
  intro y; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨v, hvD, hvy⟩ := Metric.mem_closure_iff.mp (a.dense_domain y) (ε / 2) (half_pos hε)
  obtain ⟨u, huL, huv⟩ := Metric.mem_closure_iff.mp
    (a.dense_operator_domain_formHilbert ⟨⟨v, hvD⟩⟩) (ε / 2) (half_pos hε)
  refine ⟨(u.val : H), huL, (dist_triangle y v (u.val : H)).trans_lt ?_⟩
  have h1 : dist v (u.val : H) ≤ dist ⟨⟨v, hvD⟩⟩ u := by
    rw [dist_eq_norm, dist_eq_norm]; exact (⟨⟨v, hvD⟩⟩ - u).norm_val_le
  linarith [h1.trans_lt huv]

/-- Self-adjointness of the associated operator `a.operator` (`a.operator† = a.operator`). -/
theorem isSelfAdjoint_operator (a : ClosedSymmetricForm H) : IsSelfAdjoint a.operator := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle : a.operator ≤ a.operator.adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint a.dense_operator_domain (fun u v ↦ a.operator_symm u v)
  refine LinearPMap.ext (le_antisymm (fun y hy ↦ ?_) hle.1) fun y hy₁ hy₂ ↦
    (hle.2 (x := ⟨y, hy₂⟩) (y := ⟨y, hy₁⟩) rfl).symm
  set f : H := y + a.operator.adjoint ⟨y, hy⟩; set w : H := a.resolvent one_pos f
  have hwL : w ∈ a.operator.domain := a.resolvent_mem_operator_domain one_pos f
  have horth (x : a.operator.domain) : ⟪w - y, (x : H) + a.operator x⟫_ℝ = 0 := by
    have hw_eq : w + a.operator ⟨w, hwL⟩ = f := by
      rw [add_comm]; simpa only [one_smul] using a.operator_resolvent_add_smul one_pos f
    have hleft : ⟪w, (x : H) + a.operator x⟫_ℝ = ⟪f, (x : H)⟫_ℝ := by
      rw [inner_add_right, ← a.operator_symm ⟨w, hwL⟩ x, ← inner_add_left, hw_eq]
    have hright : ⟪y, (x : H) + a.operator x⟫_ℝ = ⟪f, (x : H)⟫_ℝ := by
      rw [inner_add_right, ← LinearPMap.adjoint_isFormalAdjoint a.dense_operator_domain ⟨y, hy⟩ x,
        ← inner_add_left]
    rw [inner_sub_left, hleft, hright, sub_self]
  let z : H := a.resolvent one_pos (w - y)
  have hzL : z ∈ a.operator.domain := a.resolvent_mem_operator_domain one_pos (w - y)
  have hwy : ‖w - y‖ ^ 2 = 0 := by
    have hsum : z + a.operator ⟨z, hzL⟩ = w - y := by
      rw [add_comm]; simpa only [one_smul] using a.operator_resolvent_add_smul one_pos (w - y)
    have hz := horth ⟨z, hzL⟩; rwa [hsum, real_inner_self_eq_norm_sq] at hz
  exact ((sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hwy))).symm) ▸ hwL

theorem isClosed_operator (a : ClosedSymmetricForm H) : a.operator.IsClosed :=
  a.isSelfAdjoint_operator.isClosed

/-- `-a.operator` is m-dissipative on `H`. -/
theorem isMDissipative_neg_operator (a : ClosedSymmetricForm H) :
    TauCeti.Semigroups.IsMDissipative (-a.operator) := by
  have hdiss : TauCeti.Semigroups.IsDissipative (-a.operator) :=
    (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun u ↦ by
      rw [LinearPMap.neg_apply, inner_neg_left, neg_nonpos]; exact a.inner_operator_nonneg u
  refine hdiss.isMDissipative one_pos fun f ↦
    ⟨⟨a.resolvent one_pos f, a.resolvent_mem_operator_domain one_pos f⟩, ?_⟩
  dsimp only; rw [LinearPMap.neg_apply, one_smul, sub_neg_eq_add, add_comm]
  simpa only [one_smul] using a.operator_resolvent_add_smul one_pos f

/-- Resolvent of `-a.operator` at `λ > 0` equals `a.resolvent hlam`. -/
theorem resolvent_neg_operator_eq (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.resolvent (-a.operator) lam = a.resolvent hlam := by
  refine LinearPMap.resolvent_eq_of_isResolventAt ?_
  have h := (LinearPMap.isResolventAt_neg_iff (A := a.operator) (z := -lam)
    (R := a.resolvent hlam)).mpr (a.isResolventAt_neg_resolvent hlam)
  rwa [neg_neg] at h

/-- The strongly continuous contraction semigroup generated by `-a.operator`. -/
def semigroup (a : ClosedSymmetricForm H) : TauCeti.Semigroups.ContractionSemigroup H :=
  a.isMDissipative_neg_operator.yosidaLimitSemigroup a.dense_operator_domain

theorem semigroup_generator_eq (a : ClosedSymmetricForm H) :
    a.semigroup.toStronglyContinuousSemigroup.generator = -a.operator :=
  a.isMDissipative_neg_operator.yosidaLimitSemigroup_generator a.dense_operator_domain

theorem semigroup_resolvent_eq (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam) :
    a.semigroup.resolvent lam hlam = a.resolvent hlam := by
  rw [← a.semigroup.generator_resolvent_eq hlam, a.semigroup_generator_eq,
    a.resolvent_neg_operator_eq hlam]

/-- The semigroup `a.semigroup` is self-adjoint: `a.semigroup.hilbertAdjoint = a.semigroup`. -/
theorem hilbertAdjoint_semigroup (a : ClosedSymmetricForm H) :
    a.semigroup.hilbertAdjoint = a.semigroup := by
  let S := a.semigroup.toStronglyContinuousSemigroup
  have hpair (v : H) (hv : v ∈ (-a.operator).domain) (u : H) (hu : u ∈ S.domain) :
      ⟪S.generator ⟨u, S.generator_domain.symm ▸ hu⟩, v⟫_ℝ = ⟪u, (-a.operator) ⟨v, hv⟩⟫_ℝ := by
    have hu_dom : u ∈ (-a.operator).domain := by
      rwa [← a.semigroup_generator_eq, S.generator_domain]
    rw [LinearPMap.congr_fun a.semigroup_generator_eq (S.generator_domain.symm ▸ hu) hu_dom,
      LinearPMap.neg_apply, LinearPMap.neg_apply, inner_neg_left, inner_neg_right,
      a.operator_symm ⟨u, hu_dom⟩ ⟨v, hv⟩]
  have hdom_le : (-a.operator).domain ≤ S.hilbertAdjoint.generator.domain := fun v hv ↦ by
    rw [S.hilbertAdjoint.generator_domain, S.mem_hilbertAdjoint_domain_iff]
    exact ⟨(-a.operator) ⟨v, hv⟩, fun u hu ↦ hpair v hv u hu⟩
  have hgen_val (v : H) (hv₁ : v ∈ (-a.operator).domain)
      (hv₂ : v ∈ S.hilbertAdjoint.generator.domain) :
      (-a.operator) ⟨v, hv₁⟩ = S.hilbertAdjoint.generator ⟨v, hv₂⟩ :=
    (S.hilbertAdjoint_generator_eq_of_forall_inner
      (by rwa [S.hilbertAdjoint.generator_domain] at hv₂)
      (z := (-a.operator) ⟨v, hv₁⟩) fun u hu ↦ hpair v hv₁ u hu).symm
  have hgen_eq : S.generator = S.hilbertAdjoint.generator := by
    rw [a.semigroup_generator_eq]
    have hsurj := a.isMDissipative_neg_operator.smul_sub_surjective one_pos
    have hinj := (TauCeti.Semigroups.ContractionSemigroup.isMDissipative_generator
      a.semigroup.hilbertAdjoint).isDissipative.smul_sub_injective one_pos
    refine LinearPMap.ext (le_antisymm hdom_le fun y hy ↦ ?_) hgen_val
    obtain ⟨x, hx⟩ := hsurj ((1 : ℝ) • y - S.hilbertAdjoint.generator ⟨y, hy⟩)
    have hdom_eq : a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator =
        S.hilbertAdjoint.generator := by
      rw [TauCeti.Semigroups.ContractionSemigroup.hilbertAdjoint_toStronglyContinuousSemigroup]
    let x' : a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator.domain :=
      ⟨x.1, hdom_eq.symm ▸ hdom_le x.2⟩
    let y' : a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator.domain :=
      ⟨y, hdom_eq.symm ▸ hy⟩
    have heq : (1 : ℝ) • (x' : H) -
        a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator x' =
        (1 : ℝ) • (y' : H) -
        a.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.generator y' := by
      rw [LinearPMap.congr_fun hdom_eq x'.2 (hdom_le x.2),
        LinearPMap.congr_fun hdom_eq y'.2 hy, ← hgen_val x.1 x.2 (hdom_le x.2)]; exact hx
    exact (show x.1 = y from congrArg Subtype.val (hinj heq)) ▸ x.2
  exact (TauCeti.Semigroups.ContractionSemigroup.eq_of_generator_eq (by
    rw [TauCeti.Semigroups.ContractionSemigroup.hilbertAdjoint_toStronglyContinuousSemigroup,
      ← hgen_eq])).symm

/-- Symmetry of the associated contraction semigroup:
`⟪a.semigroup t x, y⟫_ℝ = ⟪x, a.semigroup t y⟫_ℝ`. -/
theorem semigroup_symm (a : ClosedSymmetricForm H) (t : ℝ≥0) (x y : H) :
    ⟪a.semigroup t x, y⟫_ℝ = ⟪x, a.semigroup t y⟫_ℝ := by
  have hadj : ContinuousLinearMap.adjoint (a.semigroup t) = a.semigroup t := by
    rw [← TauCeti.Semigroups.ContractionSemigroup.hilbertAdjoint_apply, a.hilbertAdjoint_semigroup]
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj]

/-! ### Resolvent quotient characterization of the form domain -/

theorem form_smul_resolvent_eq (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (x : H) (ψ : a.domain) :
    a.form ⟨lam • a.resolvent hlam x, a.domain.smul_mem lam (a.resolvent_mem_domain hlam x)⟩ ψ =
      lam * ⟪x - lam • a.resolvent hlam x, (ψ : H)⟫_ℝ := by
  have h := congrArg (lam * ·) (a.form_resolvent_add_smul_inner hlam x ψ)
  rw [show (⟨lam • a.resolvent hlam x, a.domain.smul_mem lam (a.resolvent_mem_domain hlam x)⟩ :
      a.domain) = lam • ⟨a.resolvent hlam x, a.resolvent_mem_domain hlam x⟩ from rfl,
    map_smul, LinearMap.smul_apply, smul_eq_mul, inner_sub_left, real_inner_smul_left]; linarith

/-- Resolvent quotient upper bound: `λ ⟪u - λ R_λ u, u⟫_ℝ ≤ a(u, u)` for `u ∈ a.domain`, `λ > 0`. -/
theorem mul_inner_sub_smul_resolvent_le (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (u : a.domain) :
    lam * ⟪(u : H) - lam • a.resolvent hlam (u : H), (u : H)⟫_ℝ ≤ a.form u u := by
  set v : a.domain := ⟨lam • a.resolvent hlam (u : H),
    a.domain.smul_mem lam (a.resolvent_mem_domain hlam (u : H))⟩
  have h1 := a.form_smul_resolvent_eq hlam (u : H) u
  have h2 := a.form_smul_resolvent_eq hlam (u : H) v
  have hdiff := a.nonneg (u - v); simp only [map_sub, LinearMap.sub_apply, a.symm u v] at hdiff
  have hnorm : 0 ≤ lam * ‖(u : H) - (v : H)‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, mul_sub] at hnorm; linarith

private lemma form_smul_resolvent_self_le (a : ClosedSymmetricForm H) {lam : ℝ} (hlam : 0 < lam)
    (x : H) :
    a.form ⟨lam • a.resolvent hlam x, a.domain.smul_mem lam (a.resolvent_mem_domain hlam x)⟩
        ⟨lam • a.resolvent hlam x, a.domain.smul_mem lam (a.resolvent_mem_domain hlam x)⟩ ≤
      lam * ⟪x - lam • a.resolvent hlam x, x⟫_ℝ := by
  set v : a.domain := ⟨lam • a.resolvent hlam x,
    a.domain.smul_mem lam (a.resolvent_mem_domain hlam x)⟩
  have hv := a.form_smul_resolvent_eq hlam x v
  have hnorm : 0 ≤ lam * ‖x - (v : H)‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, mul_sub] at hnorm; linarith

/-- Strong approximation `λ R_λ x → x` in `H` as `λ → +∞`. -/
theorem tendsto_smul_resolvent (a : ClosedSymmetricForm H) (x : H) :
    Tendsto (fun lam : ℝ ↦ lam • a.resolventFun lam x) atTop (𝓝 x) :=
  (a.isMDissipative_neg_operator.tendsto_smul_resolvent_apply_atTop
    a.dense_operator_domain x).congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
      dsimp only; rw [a.resolventFun_of_pos hlam, a.resolvent_neg_operator_eq hlam]

/-- Weak form convergence: `a(λ R_λ u, v) → a(u, v)` as `λ → +∞` for `u, v ∈ a.domain`. -/
theorem tendsto_form_smul_resolvent (a : ClosedSymmetricForm H) (u v : a.domain) :
    Tendsto (fun lam : ℝ ↦ if h : 0 < lam then
      a.form ⟨lam • a.resolvent h (u : H),
        a.domain.smul_mem lam (a.resolvent_mem_domain h (u : H))⟩ v else 0)
      atTop (𝓝 (a.form u v)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨w, hwL, hwu⟩ := Metric.mem_closure_iff.mp
    (a.dense_operator_domain_formHilbert ⟨v⟩) (ε / (4 * (Real.sqrt (a.form u u) + 1)))
    (div_pos hε (by positivity))
  have hsub : Real.sqrt (a.form (v - w.val) (v - w.val)) ≤
      ε / (4 * (Real.sqrt (a.form u u) + 1)) :=
    (by rw [FormHilbert.norm_eq_formNorm, formNorm_def]
        exact Real.sqrt_le_sqrt (a.form_le_formNormSq (v - w.val)) :
      _ ≤ ‖(⟨v⟩ : FormHilbert a) - w‖).trans (by simpa [dist_eq_norm] using hwu.le)
  have hw_lim : Tendsto (fun lam : ℝ ↦ ⟪lam • a.resolventFun lam (u : H),
      a.operator ⟨(w.val : H), hwL⟩⟫_ℝ) atTop (𝓝 (a.form u w.val)) := by
    have h1 := Filter.Tendsto.inner (𝕜 := ℝ) (a.tendsto_smul_resolvent (u : H))
      (tendsto_const_nhds (x := a.operator ⟨(w.val : H), hwL⟩))
    have hval : ⟪(u : H), a.operator ⟨(w.val : H), hwL⟩⟫_ℝ = a.form u w.val := by
      rw [real_inner_comm, ← a.form_eq_inner_operator ⟨(w.val : H), hwL⟩ u, a.symm]
    rwa [hval] at h1
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hw_lim (ε / 2) (half_pos hε)
  refine ⟨max M 1, fun lam hlam ↦ ?_⟩
  have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hlam)
  rw [Real.dist_eq]; split_ifs
  set r : a.domain := ⟨lam • a.resolvent hpos (u : H),
    a.domain.smul_mem lam (a.resolvent_mem_domain hpos (u : H))⟩
  have hrm : a.form r w.val = ⟪(r : H), a.operator ⟨(w.val : H), hwL⟩⟫_ℝ := by
    rw [a.symm, a.form_eq_inner_operator ⟨(w.val : H), hwL⟩ r, real_inner_comm]
  have h1 : |a.form r w.val - a.form u w.val| < ε / 2 := by
    have hMl := hM lam ((le_max_left M 1).trans hlam)
    rw [Real.dist_eq, a.resolventFun_of_pos hpos] at hMl; rwa [hrm]
  have hr_le : Real.sqrt (a.form r r) ≤ Real.sqrt (a.form u u) :=
    Real.sqrt_le_sqrt ((a.form_smul_resolvent_self_le hpos (u : H)).trans
      (a.mul_inner_sub_smul_resolvent_le hpos u))
  have hru : Real.sqrt (a.form (r - u) (r - u)) ≤ 2 * Real.sqrt (a.form u u) := by
    have hsq : a.form (r - u) (r - u) ≤ (Real.sqrt (a.form r r) + Real.sqrt (a.form u u)) ^ 2 := by
      have hcs' := a.abs_le_sqrt_mul_sqrt r u; simp only [map_sub, LinearMap.sub_apply, a.symm u r]
      nlinarith [Real.sq_sqrt (a.nonneg r), Real.sq_sqrt (a.nonneg u), neg_le_of_abs_le hcs']
    have htri : Real.sqrt (a.form (r - u) (r - u)) ≤
        Real.sqrt (a.form r r) + Real.sqrt (a.form u u) := by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have h2 := (a.abs_le_sqrt_mul_sqrt (r - u) (v - w.val)).trans
    (mul_le_mul hru hsub (Real.sqrt_nonneg _) (by positivity))
  have h3 : 2 * Real.sqrt (a.form u u) * (ε / (4 * (Real.sqrt (a.form u u) + 1))) < ε / 2 := by
    have hd : 0 < 4 * (Real.sqrt (a.form u u) + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hd]; nlinarith [Real.sqrt_nonneg (a.form u u)]
  have hsplit : a.form r v - a.form u v = (a.form r w.val - a.form u w.val) +
      a.form (r - u) (v - w.val) := by simp only [map_sub, LinearMap.sub_apply]; ring
  rw [hsplit]; exact (abs_add_le _ _).trans_lt (by linarith [h1, h2, h3])

/-- **Resolvent quotient characterization of `a.domain`**: if `λ ⟪x - λ R_λ x, x⟫_ℝ` is uniformly
bounded for all `λ > 0`, then `x ∈ a.domain`. -/
theorem mem_domain_of_bdd_resolvent_quotient (a : ClosedSymmetricForm H) {x : H}
    (hbdd : ∃ M : ℝ, ∀ (lam : ℝ) (hlam : 0 < lam),
      lam * ⟪x - lam • a.resolvent hlam x, x⟫_ℝ ≤ M) : x ∈ a.domain := by
  obtain ⟨M, hM⟩ := hbdd; have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let u : ℕ → a.domain := fun n ↦ ⟨((n : ℝ) + 1) • a.resolvent (hpos n) x,
    a.domain.smul_mem _ (a.resolvent_mem_domain (hpos n) x)⟩
  have hlim : Tendsto (fun n : ℕ ↦ (u n : H)) atTop (𝓝 x) :=
    ((a.tendsto_smul_resolvent x).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun n ↦ by
        change ((n : ℝ) + 1) • a.resolventFun ((n : ℝ) + 1) x = _
        rw [a.resolventFun_of_pos (hpos n)]
  have hbdd' : BddAbove (Set.range fun n ↦ a.form (u n) (u n)) :=
    ⟨M, by rintro _ ⟨n, rfl⟩; exact (a.form_smul_resolvent_self_le (hpos n) x).trans (hM _ _)⟩
  exact (a.exists_mem_domain_and_form_le_liminf u hbdd' hlim).1

end ClosedSymmetricForm

end Analysis

end
