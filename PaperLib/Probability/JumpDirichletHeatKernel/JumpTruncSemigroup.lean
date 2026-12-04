module

public import PaperLib.Probability.JumpDirichletHeatKernel.TruncatedSemigroup
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormIdentity
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpUltraBound
public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceDiag

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Dissipative.Perturbation
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Truncated Contraction Semigroup on `dirichletL2Submodule d Set.univ`

Transfers the bounded tail jump operator `tailJumpOp` to `↥(dirichletL2Submodule d Set.univ)` via
the natural linear isometry `wholeL2Equiv d`, constructs the truncated m-dissipative generator
`truncGenerator` and contraction semigroup `truncCanSemigroup`, and proves symmetry, positivity,
sub-Markovianity, $L^1$-contractivity, and Green's identity.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

namespace ProbabilityTheory

section WholeL2Equiv

variable {d : ℕ}

lemma memLp_restrict_univ {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    MemLp f 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
  rwa [Measure.restrict_univ]

lemma memLp_of_restrict_univ {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp f 2 volume := by
  rwa [Measure.restrict_univ] at hf

/-- Canonical linear isometry equivalence between `↥(dirichletL2Submodule d Set.univ)`
and `Lp ℝ 2 (volume.restrict Set.univ)`. -/
noncomputable def wholeL2Equiv (d : ℕ) :
    ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun u := (memLp_restrict_univ (Lp.memLp u.1)).toLp (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)
  invFun v :=
    ⟨(memLp_of_restrict_univ (Lp.memLp v)).toLp (v : EuclideanSpace ℝ (Fin d) → ℝ),
      by
        rw [mem_dirichletL2Submodule_iff]
        exact ae_of_all _ fun _ hx ↦ absurd (mem_univ _) hx⟩
  left_inv u := by
    apply Subtype.ext; apply Lp.ext
    have h1 : (((memLp_of_restrict_univ (Lp.memLp ((memLp_restrict_univ (Lp.memLp u.1)).toLp
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)))).toLp
        (((memLp_restrict_univ (Lp.memLp u.1)).toLp (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
          EuclideanSpace ℝ (Fin d) → ℝ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        ((memLp_restrict_univ (Lp.memLp u.1)).toLp
          (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) :=
      MemLp.coeFn_toLp _
    have h2 : ((memLp_restrict_univ (Lp.memLp u.1)).toLp
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (MemLp.coeFn_toLp (memLp_restrict_univ (Lp.memLp u.1))).filter_mono
        (congrArg MeasureTheory.ae Measure.restrict_univ.symm).le
    exact h1.trans h2
  right_inv v := by
    apply Lp.ext
    have h1 : ((memLp_restrict_univ (Lp.memLp ((memLp_of_restrict_univ (Lp.memLp v)).toLp
        (v : EuclideanSpace ℝ (Fin d) → ℝ)))).toLp
        ((memLp_of_restrict_univ (Lp.memLp v)).toLp
          (v : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Set.univ]
        ((memLp_of_restrict_univ (Lp.memLp v)).toLp
          (v : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) :=
      MemLp.coeFn_toLp _
    have h2 : ((memLp_of_restrict_univ (Lp.memLp v)).toLp
        (v : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict Set.univ]
        (v : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (MemLp.coeFn_toLp (memLp_of_restrict_univ (Lp.memLp v))).filter_mono
        (congrArg MeasureTheory.ae Measure.restrict_univ).le
    exact h1.trans h2
  map_add' u₁ u₂ := by
    apply Lp.ext
    have h12 := MemLp.coeFn_toLp (memLp_restrict_univ (Lp.memLp (u₁ + u₂).1))
    have h1 := MemLp.coeFn_toLp (memLp_restrict_univ (Lp.memLp u₁.1))
    have h2 := MemLp.coeFn_toLp (memLp_restrict_univ (Lp.memLp u₂.1))
    have ha := Lp.coeFn_add
      ((memLp_restrict_univ (Lp.memLp u₁.1)).toLp (u₁.1 : EuclideanSpace ℝ (Fin d) → ℝ))
      ((memLp_restrict_univ (Lp.memLp u₂.1)).toLp (u₂.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    have hu : ((u₁.1 + u₂.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict Set.univ]
        ((u₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) +
          (u₂.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      (Lp.coeFn_add u₁.1 u₂.1).filter_mono
        (congrArg MeasureTheory.ae Measure.restrict_univ).le
    filter_upwards [h12, h1, h2, ha, hu] with x hx12 hx1 hx2 hxa hxu
    have hcoe : ((u₁ + u₂).1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        ((u₁.1 + u₂.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl
    rw [hx12, hxa, Pi.add_apply, hx1, hx2, hcoe, hxu, Pi.add_apply]
  map_smul' c u := by
    apply Lp.ext
    have hc := MemLp.coeFn_toLp (memLp_restrict_univ (Lp.memLp (c • u).1))
    have h1 := MemLp.coeFn_toLp (memLp_restrict_univ (Lp.memLp u.1))
    have hs := Lp.coeFn_smul c
      ((memLp_restrict_univ (Lp.memLp u.1)).toLp (u.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    have hu : ((c • u.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict Set.univ]
        (c • (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      (Lp.coeFn_smul c u.1).filter_mono
        (congrArg MeasureTheory.ae Measure.restrict_univ).le
    filter_upwards [hc, h1, hs, hu] with x hxc hx1 hxs hxu
    have hcoe : ((c • u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        ((c • u.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl
    simp only [RingHom.id_apply]
    rw [hxc, hxs, Pi.smul_apply, smul_eq_mul, hx1, hcoe, hxu, Pi.smul_apply, smul_eq_mul]
  norm_map' u := by
    have hae : ((memLp_restrict_univ (Lp.memLp u.1)).toLp
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (MemLp.coeFn_toLp (memLp_restrict_univ (Lp.memLp u.1))).filter_mono
        (congrArg MeasureTheory.ae Measure.restrict_univ.symm).le
    have hsq : ‖(memLp_restrict_univ (Lp.memLp u.1)).toLp
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_univ,
        show ‖u‖ ^ 2 = ‖u.1‖ ^ 2 from rfl, dirichletL2_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      have hin : inner ℝ ((memLp_restrict_univ (Lp.memLp u.1)).toLp
          (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
          ((memLp_restrict_univ (Lp.memLp u.1)).toLp
            (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =
          ‖(u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
        rw [hx, real_inner_self_eq_norm_sq]
      rw [hin, Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma wholeL2Equiv_coeFn
    (u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ((wholeL2Equiv d u : Lp ℝ 2 (volume.restrict Set.univ)) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (MemLp.coeFn_toLp (memLp_restrict_univ (Lp.memLp u.1))).filter_mono
    (congrArg MeasureTheory.ae Measure.restrict_univ.symm).le

lemma wholeL2Equiv_symm_coeFn
    (v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    (((wholeL2Equiv d).symm v).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (v : EuclideanSpace ℝ (Fin d) → ℝ) :=
  MemLp.coeFn_toLp (memLp_of_restrict_univ (Lp.memLp v))

lemma inner_wholeL2Equiv
    (u v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪wholeL2Equiv d u, wholeL2Equiv d v⟫_ℝ = ⟪u, v⟫ :=
  (wholeL2Equiv d).inner_map_map u v

end WholeL2Equiv

section TruncatedSemigroupOnUniv

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Tail jump operator $B_\rho$ transferred to `↥(dirichletL2Submodule d Set.univ)`. -/
noncomputable def truncTailOp (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  (wholeL2Equiv d).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((tailJumpOp hadm hρ).comp (wholeL2Equiv d).toLinearIsometry.toContinuousLinearMap)

lemma coeFn_truncTailOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ((truncTailOp hadm hρ u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦
        (∫ y, tailJumpKernel β α ψ κ ρ x y * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) y) -
          tailRate β α ψ κ ρ x * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have h1 := wholeL2Equiv_symm_coeFn (tailJumpOp hadm hρ (wholeL2Equiv d u))
  have h2 := coeFn_tailJumpOp hadm hρ (wholeL2Equiv d u)
  have h3 := wholeL2Equiv_coeFn u
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (((wholeL2Equiv d).symm (tailJumpOp hadm hρ (wholeL2Equiv d u))).1 :
    EuclideanSpace ℝ (Fin d) → ℝ) x = _
  rw [hx1, hx2, hx3]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h3] with y hy
  rw [hy]

lemma inner_truncTailOp_eq_neg_half_tailJumpForm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (u v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u₀) (hv_meas : Measurable v₀)
    (hu_ae : u₀ =ᵐ[volume] (u.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_ae : v₀ =ᵐ[volume] (v.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    ⟪truncTailOp hadm hρ u, v⟫ = -(1 / 2 : ℝ) * tailJumpForm β α ψ κ ρ u₀ v₀ := by
  have hrew : ⟪truncTailOp hadm hρ u, v⟫ =
      ⟪tailJumpOp hadm hρ (wholeL2Equiv d u), wholeL2Equiv d v⟫_ℝ := by
    rw [← (wholeL2Equiv d).inner_map_map (truncTailOp hadm hρ u) v]
    congr 1
    exact (wholeL2Equiv d).apply_symm_apply _
  rw [hrew]
  exact inner_tailJumpOp_eq_neg_half_tailJumpForm hadm hρ (wholeL2Equiv d u) (wholeL2Equiv d v)
    hu_meas hv_meas (hu_ae.trans (wholeL2Equiv_coeFn u).symm)
    (hv_ae.trans (wholeL2Equiv_coeFn v).symm)

lemma inner_truncTailOp_comm (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪truncTailOp hadm hρ u, v⟫ = ⟪u, truncTailOp hadm hρ v⟫ := by
  have hu := (Lp.memLp u.1).aestronglyMeasurable
  have hv := (Lp.memLp v.1).aestronglyMeasurable
  rw [inner_truncTailOp_eq_neg_half_tailJumpForm hadm hρ u v hu.measurable_mk hv.measurable_mk
      hu.ae_eq_mk.symm hv.ae_eq_mk.symm,
    real_inner_comm,
    inner_truncTailOp_eq_neg_half_tailJumpForm hadm hρ v u hv.measurable_mk hu.measurable_mk
      hv.ae_eq_mk.symm hu.ae_eq_mk.symm]
  congr 1
  rw [tailJumpForm_def, tailJumpForm_def]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring

/-- Truncated generator $A^{(\rho)} = (-B_\rho) +_{\mathrm{v}} A_{\mathbb{R}^d}$ on
`↥(dirichletL2Submodule d Set.univ)` with the same domain as `dirichletGenerator`. -/
noncomputable def truncGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →ₗ.[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  (-truncTailOp hadm hρ).toLinearMap +ᵥ dirichletGenerator hadm isOpen_univ

lemma truncGenerator_def (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    truncGenerator hadm hρ =
      (-truncTailOp hadm hρ).toLinearMap +ᵥ dirichletGenerator hadm isOpen_univ := rfl

@[simp]
lemma truncGenerator_domain (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    (truncGenerator hadm hρ).domain = (dirichletGenerator hadm isOpen_univ).domain :=
  LinearPMap.vadd_domain _ _

lemma truncGenerator_apply (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : (truncGenerator hadm hρ).domain) :
    truncGenerator hadm hρ u =
      -(truncTailOp hadm hρ u.1) +
        dirichletGenerator hadm isOpen_univ
          ⟨u.1, by simpa only [truncGenerator_domain] using u.2⟩ :=
  LinearPMap.vadd_apply (-truncTailOp hadm hρ).toLinearMap
    (dirichletGenerator hadm isOpen_univ) u

private lemma nonlocalEuclideanDirichletForm_congr_ae (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : u₁ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv₁ : v₁ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu₂_meas : Measurable u₂) (hv₂_meas : Measurable v₂)
    (hu_ae : u₂ =ᵐ[volume] u₁) (hv_ae : v₂ =ᵐ[volume] v₁) :
    u₂ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      v₂ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₂ v₂ =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₁ v₁ := by
  have hu₂ := (mem_nonlocalEuclideanDirichletDomain_of_ae_eq hadm hu₁ hu₂_meas hu_ae).1
  have hv₂ := (mem_nonlocalEuclideanDirichletDomain_of_ae_eq hadm hv₁ hv₂_meas hv_ae).1
  refine ⟨hu₂, hv₂, ?_⟩
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu₂ hv₂,
    nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu₁ hv₁]
  have h1 := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hu_ae
  have h2 := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hu_ae
  have h3 := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hv_ae
  have h4 := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hv_ae
  refine setIntegral_congr_ae (MeasurableSet.univ.prod MeasurableSet.univ) ?_
  filter_upwards [h1, h2, h3, h4] with q ha hb hc hd _
  rw [ha, hb, hc, hd]

/-- Exact bilinear identity
`⟪truncGenerator u, π₁ v⟫ = -(1 / 2) * truncatedJumpForm ρ u₀ v₀`. -/
theorem inner_truncGenerator_eq_neg_half_truncatedJumpForm
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : (truncGenerator hadm hρ).domain)
    (v : ↥(dirichletFormSpace hadm (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u₀) (hv_meas : Measurable v₀)
    (hu_ae : u₀ =ᵐ[volume] (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_ae : v₀ =ᵐ[volume] ((dirichletFormFst hadm Set.univ v).1 :
      EuclideanSpace ℝ (Fin d) → ℝ)) :
    ⟪truncGenerator hadm hρ u, dirichletFormFst hadm Set.univ v⟫ =
      -(1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ v₀ := by
  have hu_mem : u.1 ∈ (dirichletGenerator hadm isOpen_univ).domain := by
    simpa only [truncGenerator_domain] using u.2
  obtain ⟨zu, hzu_fst, hzu_var⟩ :=
    dirichletGenerator_variational hadm isOpen_univ ⟨u.1, hu_mem⟩
  have hzu_dom := (dirichletFormSpace_mem_nonlocalDomain hadm zu).1
  have hv_dom := (dirichletFormSpace_mem_nonlocalDomain hadm v).1
  have hu_ae' : u₀ =ᵐ[volume] ((dirichletFormFst hadm Set.univ zu).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) := by rwa [hzu_fst]
  obtain ⟨hu₀_dom, hv₀_dom, hform_congr⟩ := nonlocalEuclideanDirichletForm_congr_ae hadm
    hzu_dom hv_dom hu_meas hv_meas hu_ae' hv_ae
  have hgen_full :
      ⟪dirichletGenerator hadm isOpen_univ ⟨u.1, hu_mem⟩,
        dirichletFormFst hadm Set.univ v⟫ =
        -(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ v₀ := by
    have hvar := hzu_var v
    have hsnd := dirichletFormSpace_inner_snd_eq hadm v zu
    have hsym : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        ((dirichletFormFst hadm Set.univ v).1 : EuclideanSpace ℝ (Fin d) → ℝ)
        ((dirichletFormFst hadm Set.univ zu).1 : EuclideanSpace ℝ (Fin d) → ℝ) =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          ((dirichletFormFst hadm Set.univ zu).1 : EuclideanSpace ℝ (Fin d) → ℝ)
          ((dirichletFormFst hadm Set.univ v).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simp only [nonlocalEuclideanDirichletForm_def]
      congr 1; ext x; congr 1; ext y; ring
    have hc :
        ⟪dirichletFormFst hadm Set.univ v,
          -dirichletGenerator hadm isOpen_univ ⟨u.1, hu_mem⟩⟫ =
          -⟪dirichletGenerator hadm isOpen_univ ⟨u.1, hu_mem⟩,
            dirichletFormFst hadm Set.univ v⟫ := by
      rw [inner_neg_right, real_inner_comm]
    linarith [hvar, hsnd, hsym, hc, hform_congr]
  have htail := inner_truncTailOp_eq_neg_half_tailJumpForm hadm hρ u.1
    (dirichletFormFst hadm Set.univ v) hu_meas hv_meas hu_ae hv_ae
  have hsplit := truncatedJumpForm_add_tailJumpForm hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff ρ hu₀_dom hv₀_dom
  rw [truncGenerator_apply, inner_add_left, inner_neg_left, hgen_full, htail]
  linarith

/-- Maximal dissipativity of `truncGenerator hadm hρ` on `↥(dirichletL2Submodule d Set.univ)`. -/
theorem isMDissipative_truncGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.Semigroups.IsMDissipative (truncGenerator hadm hρ) := by
  let A := dirichletGenerator hadm isOpen_univ
  let B := -truncTailOp hadm hρ
  have hdis : TauCeti.Semigroups.IsDissipative (truncGenerator hadm hρ) := by
    rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
    intro u
    have hu_mem : u.1 ∈ A.domain := by
      simpa only [truncGenerator_domain] using u.2
    obtain ⟨f, hf⟩ := hu_mem
    let zu := dirichletFormResolventOne hadm Set.univ f
    have hzu_fst : dirichletFormFst hadm Set.univ zu = u.1 := hf
    have hm := (Lp.memLp u.1.1).aestronglyMeasurable
    have hae : hm.mk _ =ᵐ[volume] (u.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) := hm.ae_eq_mk.symm
    have hinner := inner_truncGenerator_eq_neg_half_truncatedJumpForm hadm hρ u zu
      hm.measurable_mk hm.measurable_mk hae (by rwa [hzu_fst])
    rw [hzu_fst] at hinner
    rw [hinner]
    have hnn := truncatedJumpForm_self_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff ρ (hm.mk _)
    linarith
  have hA_mdis : TauCeti.Semigroups.IsMDissipative A :=
    isMDissipative_dirichletGenerator hadm isOpen_univ
  set μ : ℝ := 2 * ‖B‖ + 1
  have hμ_pos : 0 < μ := by positivity
  have hres : μ ∈ LinearPMap.resolventSet A := hA_mdis.mem_resolventSet hμ_pos
  have hbound : ‖LinearPMap.resolvent A μ‖ ≤ μ⁻¹ := hA_mdis.norm_resolvent_le hμ_pos
  have hsmall : ‖B‖ * μ⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hμ_pos, one_mul]; dsimp only [μ]; linarith [norm_nonneg B]
  have hbij := LinearPMap.smul_sub_bijective (B.mem_resolventSet_vadd hres hbound hsmall)
  rw [truncGenerator_def]
  exact hdis.isMDissipative hμ_pos hbij.surjective

lemma dense_truncGenerator_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Dense ((truncGenerator hadm hρ).domain : Set
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) := by
  rw [truncGenerator_domain]
  exact dirichletL2ResolventOne_denseRange hadm isOpen_univ

/-- Strongly continuous contraction semigroup $P_t^{(\rho)}$ on
`↥(dirichletL2Submodule d Set.univ)`. -/
noncomputable def truncCanSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.Semigroups.ContractionSemigroup
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  (isMDissipative_truncGenerator hadm hρ).yosidaLimitSemigroup
    (dense_truncGenerator_domain hadm hρ)

@[simp]
lemma truncSemigroup_generator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.generator =
      truncGenerator hadm hρ :=
  (isMDissipative_truncGenerator hadm hρ).yosidaLimitSemigroup_generator
    (dense_truncGenerator_domain hadm hρ)

private lemma isNormalContraction_min_zero : IsNormalContraction (fun r : ℝ ↦ min r 0) := by
  refine (isNormalContraction_iff_abs_sub_le _).mpr ⟨min_self 0, fun a b ↦ ?_⟩
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma isNormalContraction_min_const {c : ℝ} (hc : 0 ≤ c) :
    IsNormalContraction (fun r : ℝ ↦ min r c) := by
  refine (isNormalContraction_iff_abs_sub_le _).mpr ⟨min_eq_left hc, fun a b ↦ ?_⟩
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma min_zero_mul_self_aux (a : ℝ) : min a 0 * a = min a 0 * min a 0 := by
  rcases le_total a 0 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, zero_mul, zero_mul]

private lemma resolvent_truncGenerator_var (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {lam : ℝ} (hlam : 0 < lam)
    (f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (v : ↥(dirichletFormSpace hadm (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u₀) (hv_meas : Measurable v₀)
    (hu_ae : u₀ =ᵐ[volume]
      ((LinearPMap.resolvent (truncGenerator hadm hρ) lam f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_ae : v₀ =ᵐ[volume] ((dirichletFormFst hadm Set.univ v).1 :
      EuclideanSpace ℝ (Fin d) → ℝ)) :
    lam * ⟪LinearPMap.resolvent (truncGenerator hadm hρ) lam f,
        dirichletFormFst hadm Set.univ v⟫ +
      (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ v₀ =
      ⟪f, dirichletFormFst hadm Set.univ v⟫ := by
  have hres_mem : lam ∈ (truncGenerator hadm hρ).resolventSet :=
    (isMDissipative_truncGenerator hadm hρ).mem_resolventSet hlam
  have hmem : LinearPMap.resolvent (truncGenerator hadm hρ) lam f ∈
      (truncGenerator hadm hρ).domain :=
    LinearPMap.resolvent_mem_domain hres_mem f
  have heq := LinearPMap.smul_sub_apply_resolvent hres_mem f
  have hgen := inner_truncGenerator_eq_neg_half_truncatedJumpForm hadm hρ ⟨_, hmem⟩ v
    hu_meas hv_meas hu_ae hv_ae
  have hinner : ⟪lam • LinearPMap.resolvent (truncGenerator hadm hρ) lam f -
      truncGenerator hadm hρ ⟨_, hmem⟩, dirichletFormFst hadm Set.univ v⟫ =
      ⟪f, dirichletFormFst hadm Set.univ v⟫ := by rw [heq]
  rw [inner_sub_left, real_inner_smul_left, hgen] at hinner
  linarith

private lemma resolvent_truncGenerator_comm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {lam : ℝ} (hlam : 0 < lam)
    (f g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪LinearPMap.resolvent (truncGenerator hadm hρ) lam f, g⟫ =
      ⟪f, LinearPMap.resolvent (truncGenerator hadm hρ) lam g⟫ := by
  let R := LinearPMap.resolvent (truncGenerator hadm hρ) lam
  have hres_mem : lam ∈ (truncGenerator hadm hρ).resolventSet :=
    (isMDissipative_truncGenerator hadm hρ).mem_resolventSet hlam
  have hlift : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      u ∈ (truncGenerator hadm hρ).domain →
      ∃ z : ↥(dirichletFormSpace hadm (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
        dirichletFormFst hadm Set.univ z = u := fun u hu ↦ by
    rw [truncGenerator_domain] at hu
    obtain ⟨w, hw⟩ := hu
    exact ⟨dirichletFormResolventOne hadm Set.univ w, hw⟩
  obtain ⟨zf, hzf⟩ := hlift (R f) (LinearPMap.resolvent_mem_domain hres_mem f)
  obtain ⟨zg, hzg⟩ := hlift (R g) (LinearPMap.resolvent_mem_domain hres_mem g)
  have hmf := (Lp.memLp (R f).1).aestronglyMeasurable
  have hmg := (Lp.memLp (R g).1).aestronglyMeasurable
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := hmf.mk _
  let v₀ : EuclideanSpace ℝ (Fin d) → ℝ := hmg.mk _
  have hu_ae : u₀ =ᵐ[volume] ((R f).1 : EuclideanSpace ℝ (Fin d) → ℝ) := hmf.ae_eq_mk.symm
  have hv_ae : v₀ =ᵐ[volume] ((R g).1 : EuclideanSpace ℝ (Fin d) → ℝ) := hmg.ae_eq_mk.symm
  have h1 := resolvent_truncGenerator_var hadm hρ hlam f zg hmf.measurable_mk hmg.measurable_mk
    hu_ae (by rw [hzg]; exact hv_ae)
  have h2 := resolvent_truncGenerator_var hadm hρ hlam g zf hmg.measurable_mk hmf.measurable_mk
    hv_ae (by rw [hzf]; exact hu_ae)
  rw [hzg] at h1
  rw [hzf] at h2
  have hsym_form : truncatedJumpForm β α ψ κ ρ u₀ v₀ =
      truncatedJumpForm β α ψ κ ρ v₀ u₀ := by
    rw [truncatedJumpForm_def, truncatedJumpForm_def]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
  have h1' : lam * ⟪R f, R g⟫ +
      (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ v₀ = ⟪f, R g⟫ := h1
  have h2' : lam * ⟪R g, R f⟫ +
      (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ v₀ u₀ = ⟪g, R f⟫ := h2
  have hc1 : ⟪R g, R f⟫ = ⟪R f, R g⟫ := real_inner_comm _ _
  have hc2 : ⟪g, R f⟫ = ⟪R f, g⟫ := real_inner_comm _ _
  rw [← hsym_form, hc1, hc2] at h2'
  linarith

private lemma resolvent_truncGenerator_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {lam : ℝ} (hlam : 0 < lam)
    (f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((LinearPMap.resolvent (truncGenerator hadm hρ) lam f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) := by
  let R := LinearPMap.resolvent (truncGenerator hadm hρ) lam
  have hres_mem : lam ∈ (truncGenerator hadm hρ).resolventSet :=
    (isMDissipative_truncGenerator hadm hρ).mem_resolventSet hlam
  have hmem : R f ∈ (dirichletGenerator hadm isOpen_univ).domain := by
    rw [← truncGenerator_domain hadm hρ]
    exact LinearPMap.resolvent_mem_domain hres_mem f
  obtain ⟨z, hz_fst, _⟩ := dirichletGenerator_variational hadm isOpen_univ ⟨R f, hmem⟩
  have hz_fst' : dirichletFormFst hadm Set.univ z = R f := hz_fst
  obtain ⟨w_val, hw_mem, hw_ae⟩ := mem_dirichletFormSpace_normalContraction hadm z.2
    isNormalContraction_min_zero
  let w : ↥(dirichletFormSpace hadm (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨w_val, hw_mem⟩
  have hz_eq : ((R f).1 : EuclideanSpace ℝ (Fin d) → ℝ) = (WithLp.ofLp z.1).fst := by
    rw [← hz_fst']; rfl
  have hw_meas : Measurable ((WithLp.ofLp w.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hz_meas : Measurable ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hveq := resolvent_truncGenerator_var hadm hρ hlam f w hz_meas hw_meas
    (by rw [hz_eq]) (EventuallyEq.rfl)
  have hform_nn : 0 ≤ truncatedJumpForm β α ψ κ ρ
      ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ)
      ((WithLp.ofLp w.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hae : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((WithLp.ofLp z.1).fst q.1 - (WithLp.ofLp z.1).fst q.2) *
        ((WithLp.ofLp w.1).fst q.1 - (WithLp.ofLp w.1).fst q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) =ᵐ[volume.prod volume]
        fun q ↦ ((WithLp.ofLp z.1).fst q.1 - (WithLp.ofLp z.1).fst q.2) *
          (min ((WithLp.ofLp z.1).fst q.1) 0 - min ((WithLp.ofLp z.1).fst q.2) 0) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2 := by
      have hq1 := (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hw_ae
      have hq2 := (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hw_ae
      filter_upwards [hq1, hq2] with q h1 h2
      rw [h1, h2]
    rw [truncatedJumpForm_def, integral_congr_ae hae]
    refine integral_nonneg fun q ↦ mul_nonneg ?_
      (truncatedJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ q.1 q.2)
    rcases le_total ((WithLp.ofLp z.1).fst q.1) 0 with h1 | h1 <;>
      rcases le_total ((WithLp.ofLp z.1).fst q.2) 0 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact mul_self_nonneg _
    · rw [min_eq_left h1, min_eq_right h2]; nlinarith
    · rw [min_eq_right h1, min_eq_left h2]; nlinarith
    · rw [min_eq_right h1, min_eq_right h2]; norm_num
  have hfst_eq : ⟪R f, dirichletFormFst hadm Set.univ w⟫ =
      ‖dirichletFormFst hadm Set.univ w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hz_fst']
    change ⟪(WithLp.ofLp z.1).fst, (WithLp.ofLp w.1).fst⟫ =
      ⟪(WithLp.ofLp w.1).fst, (WithLp.ofLp w.1).fst⟫
    rw [dirichletL2_inner_eq, dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hw_ae] with x hx
    rw [hx, mul_comm, min_zero_mul_self_aux]
  have hrhs_le : ⟪f, dirichletFormFst hadm Set.univ w⟫ ≤ 0 := by
    change ⟪f.1, (WithLp.ofLp w.1).fst⟫ ≤ 0
    rw [dirichletL2_inner_eq]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hw_ae, hf_nn] with x hwx hfx
    rw [hwx]
    exact mul_nonpos_of_nonneg_of_nonpos hfx (min_le_right _ _)
  have hnorm0 : ‖dirichletFormFst hadm Set.univ w‖ = 0 := by
    have hle : lam * ‖dirichletFormFst hadm Set.univ w‖ ^ 2 ≤ 0 := by
      rw [← hfst_eq]; linarith
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hlam) (sq_nonneg _))
  have hw0 : dirichletFormFst hadm Set.univ w = 0 := norm_eq_zero.mp hnorm0
  have hwae0 : ((WithLp.ofLp w.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
    have h0 : ((dirichletFormFst hadm Set.univ w).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
      rw [hw0]; exact Lp.coeFn_zero ℝ 2 volume
    exact h0
  rw [hz_eq]
  filter_upwards [hw_ae, hwae0] with x hx h0
  have hmin0 : min ((WithLp.ofLp z.1).fst x) 0 = 0 := by rw [← hx]; exact h0
  exact min_eq_right_iff.mp hmin0

private lemma trunc_submarkov_prod_nonneg (a b M : ℝ) :
    0 ≤ (a - b) * (max (a - M) 0 - max (b - M) 0) := by
  rcases le_total (a - M) 0 with h1 | h1 <;> rcases le_total (b - M) 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2, sub_self, mul_zero]
  · rw [max_eq_right h1, max_eq_left h2, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [h1, h2]) (neg_nonpos.mpr h2)
  · rw [max_eq_left h1, max_eq_right h2, sub_zero]
    exact mul_nonneg (by linarith only [h1, h2]) h1
  · rw [max_eq_left h1, max_eq_left h2]
    have hsq : (a - b) * ((a - M) - (b - M)) = (a - b) ^ 2 := by ring
    rw [hsq]; exact sq_nonneg _

private lemma trunc_submarkov_inner_ptwise {lam M c z f : ℝ}
    (hlamM : lam * M = c) (hf : f ≤ c) :
    lam * (max (z - M) 0 * max (z - M) 0) ≤
      lam * (z * max (z - M) 0) - f * max (z - M) 0 := by
  rcases le_total (z - M) 0 with h | h
  · rw [max_eq_right h]; simp only [mul_zero, sub_self, le_refl]
  · rw [max_eq_left h]
    have hdiff : lam * (z * (z - M)) - f * (z - M) - lam * ((z - M) * (z - M)) =
        (c - f) * (z - M) := by
      rw [← hlamM]; ring
    linarith only [hdiff, mul_nonneg (sub_nonneg.mpr hf) h]

private lemma resolvent_truncGenerator_submarkov (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {lam : ℝ} (hlam : 0 < lam)
    (c : ℝ) (hc : 0 ≤ c)
    (f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hfc : ∀ᵐ x ∂volume, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) :
    ∀ᵐ x ∂volume,
      ((lam • LinearPMap.resolvent (truncGenerator hadm hρ) lam f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
  let R := LinearPMap.resolvent (truncGenerator hadm hρ) lam
  have hres_mem : lam ∈ (truncGenerator hadm hρ).resolventSet :=
    (isMDissipative_truncGenerator hadm hρ).mem_resolventSet hlam
  have hmem : R f ∈ (dirichletGenerator hadm isOpen_univ).domain := by
    rw [← truncGenerator_domain hadm hρ]
    exact LinearPMap.resolvent_mem_domain hres_mem f
  obtain ⟨z, hz_fst, _⟩ := dirichletGenerator_variational hadm isOpen_univ ⟨R f, hmem⟩
  have hz_fst' : dirichletFormFst hadm Set.univ z = R f := hz_fst
  let M : ℝ := c / lam
  have hM : 0 ≤ M := div_nonneg hc hlam.le
  obtain ⟨w_val, hw_mem, hw_ae⟩ := mem_dirichletFormSpace_normalContraction hadm z.2
    (isNormalContraction_min_const hM)
  let v : ↥(dirichletFormSpace hadm (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨z.1 - w_val, sub_mem z.2 hw_mem⟩
  have hz_eq : ((R f).1 : EuclideanSpace ℝ (Fin d) → ℝ) = (WithLp.ofLp z.1).fst := by
    rw [← hz_fst']; rfl
  have hv_ae : ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ max ((WithLp.ofLp z.1).fst x - M) 0 := by
    have hv_sub : ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =
        (((WithLp.ofLp z.1).fst - (WithLp.ofLp w_val).fst : Lp ℝ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℝ) := rfl
    filter_upwards [Lp.coeFn_sub (WithLp.ofLp z.1).fst (WithLp.ofLp w_val).fst, hw_ae]
      with x hxs hxw
    rw [hv_sub, hxs, Pi.sub_apply, hxw]
    rcases le_total ((WithLp.ofLp z.1).fst x) M with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hv_meas : Measurable ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hz_meas : Measurable ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hveq := resolvent_truncGenerator_var hadm hρ hlam f v hz_meas hv_meas
    (by rw [hz_eq]) (EventuallyEq.rfl)
  have hform_nn : 0 ≤ truncatedJumpForm β α ψ κ ρ
      ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ)
      ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hae : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((WithLp.ofLp z.1).fst q.1 - (WithLp.ofLp z.1).fst q.2) *
        ((WithLp.ofLp v.1).fst q.1 - (WithLp.ofLp v.1).fst q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) =ᵐ[volume.prod volume]
        fun q ↦ ((WithLp.ofLp z.1).fst q.1 - (WithLp.ofLp z.1).fst q.2) *
          (max ((WithLp.ofLp z.1).fst q.1 - M) 0 -
            max ((WithLp.ofLp z.1).fst q.2 - M) 0) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2 := by
      have hq1 := (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hv_ae
      have hq2 := (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hv_ae
      filter_upwards [hq1, hq2] with q h1 h2
      rw [h1, h2]
    rw [truncatedJumpForm_def, integral_congr_ae hae]
    refine integral_nonneg fun q ↦ mul_nonneg
      (trunc_submarkov_prod_nonneg _ _ M)
      (truncatedJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ q.1 q.2)
  have hform_half : 0 ≤ (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ
      ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ)
      ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) :=
    mul_nonneg (by norm_num) hform_nn
  have hdiff_le : lam * ⟪R f, dirichletFormFst hadm Set.univ v⟫ -
      ⟪f, dirichletFormFst hadm Set.univ v⟫ ≤ 0 := by linarith only [hveq, hform_half]
  have hinner_ge : lam * ‖dirichletFormFst hadm Set.univ v‖ ^ 2 ≤
      lam * ⟪R f, dirichletFormFst hadm Set.univ v⟫ -
        ⟪f, dirichletFormFst hadm Set.univ v⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← hz_fst']
    change lam * ⟪(WithLp.ofLp v.1).fst, (WithLp.ofLp v.1).fst⟫ ≤
      lam * ⟪(WithLp.ofLp z.1).fst, (WithLp.ofLp v.1).fst⟫ -
        ⟪f.1, (WithLp.ofLp v.1).fst⟫
    have hint_zv :
        Integrable (fun x ↦ lam * ((WithLp.ofLp z.1).fst x * (WithLp.ofLp v.1).fst x))
          volume :=
      ((Lp.memLp ((WithLp.ofLp z.1).fst : Lp ℝ 2 volume)).integrable_mul
        (Lp.memLp ((WithLp.ofLp v.1).fst : Lp ℝ 2 volume))).const_mul lam
    have hint_fv : Integrable (fun x ↦ f.1 x * (WithLp.ofLp v.1).fst x) volume :=
      (Lp.memLp (f.1 : Lp ℝ 2 volume)).integrable_mul
        (Lp.memLp ((WithLp.ofLp v.1).fst : Lp ℝ 2 volume))
    have hint_vv :
        Integrable (fun x ↦ lam * ((WithLp.ofLp v.1).fst x * (WithLp.ofLp v.1).fst x))
          volume :=
      ((Lp.memLp ((WithLp.ofLp v.1).fst : Lp ℝ 2 volume)).integrable_mul
        (Lp.memLp ((WithLp.ofLp v.1).fst : Lp ℝ 2 volume))).const_mul lam
    rw [dirichletL2_inner_eq, dirichletL2_inner_eq, dirichletL2_inner_eq,
      ← integral_const_mul, ← integral_const_mul, ← integral_sub hint_zv hint_fv]
    refine integral_mono_ae hint_vv (hint_zv.sub hint_fv) ?_
    have hlamM : lam * M = c := mul_div_cancel₀ c hlam.ne'
    filter_upwards [hv_ae, hfc] with x hxv hfx
    rw [hxv]
    exact trunc_submarkov_inner_ptwise hlamM hfx
  have hnorm0 : ‖dirichletFormFst hadm Set.univ v‖ = 0 := by
    have hle : lam * ‖dirichletFormFst hadm Set.univ v‖ ^ 2 ≤ 0 := hinner_ge.trans hdiff_le
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hlam) (sq_nonneg _))
  have hv0 : dirichletFormFst hadm Set.univ v = 0 := norm_eq_zero.mp hnorm0
  have hvae0 : ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
    have h0 : ((dirichletFormFst hadm Set.univ v).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
      rw [hv0]; exact Lp.coeFn_zero ℝ 2 volume
    exact h0
  filter_upwards [hv_ae, hvae0, Lp.coeFn_smul lam (R f).1] with x hx h0 hsm
  have hcoe : ((lam • R f).1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ((lam • (R f).1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl
  rw [hcoe, hsm, Pi.smul_apply, smul_eq_mul, hz_eq]
  have hmax0 : max ((WithLp.ofLp z.1).fst x - M) 0 = 0 := by rw [← hx]; exact h0
  have hle : (WithLp.ofLp z.1).fst x - M ≤ 0 := (le_max_left _ _).trans_eq hmax0
  have hlamM : lam * M = c := mul_div_cancel₀ c hlam.ne'
  have hmul : lam * ((WithLp.ofLp z.1).fst x - M) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam.le hle
  linarith only [hmul, hlamM]

private lemma exp_yosida_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (A : H →ₗ.[ℝ] H) (lam t : ℝ) (x : H) :
    NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) x =
      Real.exp (-(t * lam)) •
        NormedSpace.exp ((t * lam ^ 2) • LinearPMap.resolvent A lam) x := by
  rw [TauCeti.Semigroups.exp_yosidaApproximation, NormedSpace.exp_real_smul_one]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_def, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]

private lemma tendsto_inner_exp_ps {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) (f g : H) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) * ⟪(T ^ n) f, g⟫) atTop
      (nhds ⟪NormedSpace.exp T f, g⟫) := by
  have hsum : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • T ^ n) (NormedSpace.exp T) :=
    NormedSpace.exp_series_hasSum_exp' T
  have h1 := ((ContinuousLinearMap.apply ℝ H f).continuous.tendsto (NormedSpace.exp T)).comp
    hsum.tendsto_sum_nat
  refine (h1.inner (tendsto_const_nhds (x := g))).congr fun N ↦ ?_
  simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.apply_apply,
    sum_inner, real_inner_smul_left]

private lemma inner_exp_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hsymT : ∀ u v : H, ⟪T u, v⟫ = ⟪u, T v⟫) (f g : H) :
    ⟪NormedSpace.exp T f, g⟫ = ⟪f, NormedSpace.exp T g⟫ := by
  have hsymPow : ∀ n : ℕ, ∀ u v : H, ⟪(T ^ n) u, v⟫ = ⟪u, (T ^ n) v⟫ := by
    intro n; induction n with
    | zero => intro u v; rfl
    | succ n ih =>
      intro u v
      have hL : (T ^ (n + 1)) u = (T ^ n) (T u) := by rw [pow_succ]; rfl
      rw [hL, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ih, hsymT]
  have hL := tendsto_inner_exp_ps T f g
  have hR :
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) * ⟪f, (T ^ n) g⟫) atTop
      (nhds ⟪f, NormedSpace.exp T g⟫) := by
    have h0 := tendsto_inner_exp_ps T g f
    rw [real_inner_comm] at h0
    refine h0.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ by rw [real_inner_comm]
  have heq : (fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) * ⟪(T ^ n) f, g⟫) =
      fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) * ⟪f, (T ^ n) g⟫ := by
    ext N; exact Finset.sum_congr rfl fun n _ ↦ by rw [hsymPow n]
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

private lemma tendsto_truncSemigroup_yosida (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    (f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    Tendsto (fun lam : ℝ ↦
        NormedSpace.exp (t • LinearPMap.yosidaApproximation (truncGenerator hadm hρ) lam) f)
      atTop (nhds
        ((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f)) := by
  have h1 := (isMDissipative_truncGenerator hadm hρ).tendsto_yosidaLimit
    (dense_truncGenerator_domain hadm hρ) ht f
  rwa [← (isMDissipative_truncGenerator hadm hρ).yosidaLimitSemigroup_realOperator_apply
    (dense_truncGenerator_domain hadm hρ) ht f] at h1

private lemma inner_comm_abstract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →ₗ.[ℝ] H) {t : ℝ}
    (Sf Sg : H)
    (htf : Tendsto
      (fun lam : ℝ ↦ NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) Sf)
      atTop (nhds Sg))
    (f g : H)
    (htg : Tendsto
      (fun lam : ℝ ↦ NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) f)
      atTop (nhds g))
    (hR_symm : ∀ {lam : ℝ}, 0 < lam → ∀ u v : H,
      ⟪LinearPMap.resolvent A lam u, v⟫ = ⟪u, LinearPMap.resolvent A lam v⟫) :
    ⟪Sg, f⟫ = ⟪Sf, g⟫ := by
  refine tendsto_nhds_unique (htf.inner tendsto_const_nhds) ?_
  refine (tendsto_const_nhds.inner htg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [exp_yosida_apply, exp_yosida_apply, real_inner_smul_left, real_inner_smul_right]
  congr 1
  refine (inner_exp_symm ((t * lam ^ 2) • LinearPMap.resolvent A lam) (fun u v ↦ ?_)
    Sf f).symm
  simp only [FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
    hR_symm hlam]

theorem truncSemigroup_inner_comm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    (f g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪(truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f, g⟫ =
      ⟪f, (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t g⟫ :=
  inner_comm_abstract (truncGenerator hadm hρ) f
    ((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f)
    (tendsto_truncSemigroup_yosida hadm hρ ht f) g
    ((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t g)
    (tendsto_truncSemigroup_yosida hadm hρ ht g)
    (fun hlam u v ↦ resolvent_truncGenerator_comm hadm hρ hlam u v)

private lemma nonneg_pow_of_op {d : ℕ}
    (T : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hT : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) →
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        ((T u).1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hf : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((T ^ n) f).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hT ((T ^ n) f) ih

private lemma truncSemigroup_nonneg_inner (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    {f g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    0 ≤ ⟪(truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f, g⟫ := by
  have htf := tendsto_truncSemigroup_yosida hadm hρ ht f
  refine ge_of_tendsto (htf.inner tendsto_const_nhds) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hposR := resolvent_truncGenerator_nonneg hadm hρ hlam
  rw [exp_yosida_apply, real_inner_smul_left]
  refine mul_nonneg (Real.exp_nonneg _) ?_
  let T := (t * lam ^ 2) • LinearPMap.resolvent (truncGenerator hadm hρ) lam
  have hposT : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) →
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        ((T u).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    intro u hu
    filter_upwards [hposR u hu, Lp.coeFn_smul (t * lam ^ 2)
      (LinearPMap.resolvent (truncGenerator hadm hρ) lam u).1] with x hx hsm
    have hcoe : ((T u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (((t * lam ^ 2 : ℝ) •
          (LinearPMap.resolvent (truncGenerator hadm hρ) lam u).1 : Lp ℝ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℝ) x := rfl
    rw [hcoe, hsm, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) hx
  have hposPow := nonneg_pow_of_op T hposT f hf
  refine ge_of_tendsto (tendsto_inner_exp_ps T f g)
    (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) ?_)
  change 0 ≤ ⟪((T ^ n) f).1, g.1⟫
  rw [dirichletL2_inner_eq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hposPow n, hg] with x h1 h2
  exact mul_nonneg h1 h2

lemma truncSemigroup_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    {f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hnn_eq := ae_nonneg_of_forall_inner_nonneg
    (wholeL2Equiv d ((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f))
    fun g hg ↦ by
      have hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
          (((wholeL2Equiv d).symm g).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
        filter_upwards [hg, wholeL2Equiv_symm_coeFn g] with x h1 h2
        rw [h2]; exact h1
      have hrew :
          ⟪wholeL2Equiv d
            ((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f), g⟫_ℝ =
            ⟪(truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f,
              (wholeL2Equiv d).symm g⟫ := by
        rw [← (wholeL2Equiv d).inner_map_map _ ((wholeL2Equiv d).symm g),
          (wholeL2Equiv d).apply_symm_apply]
      rw [hrew]
      exact truncSemigroup_nonneg_inner hadm hρ ht hf hg_nn
  filter_upwards [hnn_eq, wholeL2Equiv_coeFn
    ((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f)] with x h1 h2
  rw [← h2]; exact h1

private lemma le_const_pow_of_op {d : ℕ}
    (T : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (c : ℝ)
    (hT : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      (∀ᵐ x ∂volume, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) →
      ∀ᵐ x ∂volume, ((T u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c)
    (f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hf : ∀ᵐ x ∂volume, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c)
    (n : ℕ) :
    ∀ᵐ x ∂volume,
      (((T ^ n) f).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hT ((T ^ n) f) ih

private lemma isClosed_le_const_ae {d : ℕ} (c : ℝ) :
    IsClosed {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) |
      ∀ᵐ x ∂volume, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c} := by
  refine IsSeqClosed.isClosed fun u_seq u hu hlim ↦ ?_
  have htend_lp : Tendsto (fun n ↦ (u_seq n).1) atTop (nhds u.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlim
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp htend_lp).exists_seq_tendsto_ae
  filter_upwards [countable_iInter_mem.mpr fun n ↦ hu (ns n), hns] with x hxn hlimx
  exact le_of_tendsto hlimx (Eventually.of_forall fun n ↦ Set.mem_iInter.mp hxn n)

private lemma coeFn_sum_smul_ae {d : ℕ} (w : ℕ → ℝ)
    (g : ℕ → ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (N : ℕ) :
    ((∑ k ∈ Finset.range N, w k • g k).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.range N,
        w k * ((g k).1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 volume
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hadd := Lp.coeFn_add (∑ k ∈ Finset.range m, w k • g k).1 (w m • g m).1
    have hsm := Lp.coeFn_smul (w m) (g m).1
    filter_upwards [ih, hadd, hsm] with x hx1 hx2 hx3
    rw [Finset.sum_range_succ]
    have hcoe1 : ((∑ k ∈ Finset.range m, w k • g k + w m • g m).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x =
        (((∑ k ∈ Finset.range m, w k • g k).1 + (w m • g m).1 : Lp ℝ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℝ) x := rfl
    have hcoe2 : ((w m • g m).1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        ((w m • (g m).1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl
    rw [hcoe1, hx2, Pi.add_apply, hx1, hcoe2, hx3, Pi.smul_apply, smul_eq_mul]

private lemma exp_le_const_of_op {d : ℕ}
    (R₁ : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {t lam c : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam) (hc : 0 ≤ c)
    (hR₁ : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      (∀ᵐ x ∂volume, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) →
      ∀ᵐ x ∂volume, ((R₁ u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c)
    (f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hf : ∀ᵐ x ∂volume, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) :
    ∀ᵐ x ∂volume,
      ((Real.exp (-(t * lam)) • NormedSpace.exp ((t * lam) • R₁) f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
  have hpow := le_const_pow_of_op R₁ c hR₁ f hf
  have hlim_exp : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (Real.exp (-(t * lam)) * (k !⁻¹ : ℝ) * (t * lam) ^ k) • (R₁ ^ k) f)
      atTop (nhds (Real.exp (-(t * lam)) • NormedSpace.exp ((t * lam) • R₁) f)) := by
    have hsum : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℝ) • ((t * lam) • R₁) ^ k)
        (NormedSpace.exp ((t * lam) • R₁)) := NormedSpace.exp_series_hasSum_exp' _
    have hsm_cont : Continuous (fun x :
        ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ↦
          Real.exp (-(t * lam)) • x) := continuous_const_smul _
    have h1 := (hsm_cont.continuousAt.tendsto).comp
      (((ContinuousLinearMap.apply ℝ _ f).continuous.tendsto _).comp hsum.tendsto_sum_nat)
    refine h1.congr fun N ↦ ?_
    simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.apply_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsm : (((t * lam) • R₁) ^ k) f = (t * lam) ^ k • (R₁ ^ k) f := by
      rw [smul_pow]; rfl
    rw [hsm, smul_smul, smul_smul]
  refine (isClosed_le_const_ae c).mem_of_tendsto hlim_exp (Eventually.of_forall fun N ↦ ?_)
  have hN_ae : ∀ᵐ x ∂volume, ∀ k ∈ Finset.range N,
      (((R₁ ^ k) f).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
    rw [ae_iff]
    have hsub : {x | ¬ ∀ k ∈ Finset.range N,
        (((R₁ ^ k) f).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c} ⊆
        ⋃ k ∈ Finset.range N,
          {x | ¬ (((R₁ ^ k) f).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c} := by
      intro x hx; simp only [mem_ofPred_eq, not_forall, not_le, mem_iUnion] at hx ⊢
      exact hx
    refine measure_mono_null hsub
      (measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr ?_)
    intro k _; exact ae_iff.mp (hpow k)
  have hS_ae := coeFn_sum_smul_ae
    (fun k ↦ Real.exp (-(t * lam)) * (k !⁻¹ : ℝ) * (t * lam) ^ k)
    (fun k ↦ (R₁ ^ k) f) N
  have hw_sum :
      ∑ k ∈ Finset.range N, Real.exp (-(t * lam)) * (k !⁻¹ : ℝ) * (t * lam) ^ k ≤ 1 := by
    have hs_sum : HasSum (fun k : ℕ ↦ (t * lam) ^ k / (k ! : ℝ)) (Real.exp (t * lam)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (t * lam)
    have hle := sum_le_hasSum (Finset.range N) (fun k _ ↦ by positivity) hs_sum
    calc ∑ k ∈ Finset.range N, Real.exp (-(t * lam)) * (k !⁻¹ : ℝ) * (t * lam) ^ k
        = Real.exp (-(t * lam)) * ∑ k ∈ Finset.range N, (t * lam) ^ k / (k ! : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_inv_mul]; ring
      _ ≤ Real.exp (-(t * lam)) * Real.exp (t * lam) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  filter_upwards [hS_ae, hN_ae] with x hx1 hx2
  rw [hx1]
  have h1 : ∑ k ∈ Finset.range N, (Real.exp (-(t * lam)) * (k !⁻¹ : ℝ) * (t * lam) ^ k) *
      (((R₁ ^ k) f).1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∑ k ∈ Finset.range N, (Real.exp (-(t * lam)) * (k !⁻¹ : ℝ) * (t * lam) ^ k) * c :=
    Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (hx2 k hk) (by positivity)
  rw [← Finset.sum_mul] at h1
  exact h1.trans (mul_le_of_le_one_left hc hw_sum)

private lemma yosida_le_const_of_op {d : ℕ}
    (A : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →ₗ.[ℝ]
      ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {t lam c : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam) (hc : 0 ≤ c)
    (hR₁ : ∀ u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      (∀ᵐ x ∂volume, (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) →
      ∀ᵐ x ∂volume, ((lam • LinearPMap.resolvent A lam u).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c)
    (f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hf : ∀ᵐ x ∂volume, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) :
    ∀ᵐ x ∂volume,
      ((NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
  rw [exp_yosida_apply]
  have hrew : (t * lam ^ 2) • LinearPMap.resolvent A lam =
      (t * lam) • (lam • LinearPMap.resolvent A lam) := by
    rw [smul_smul]; congr 1; ring
  rw [hrew]
  exact exp_le_const_of_op (lam • LinearPMap.resolvent A lam) ht hlam hc hR₁ f hf

lemma truncSemigroup_le_const (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    {f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : ∀ᵐ x ∂volume, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) :
    ∀ᵐ x ∂volume,
      (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
  have htf := tendsto_truncSemigroup_yosida hadm hρ ht f
  refine (isClosed_le_const_ae c).mem_of_tendsto
    (htf.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    (Eventually.of_forall fun n ↦ ?_)
  exact yosida_le_const_of_op (truncGenerator hadm hρ) ht (by positivity) hc
    (fun u hu ↦ resolvent_truncGenerator_submarkov hadm hρ (by positivity) c hc u hu) f hf

private lemma truncSemigroup_l1_integral_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    {f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let S := (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup
  let sFn : EuclideanSpace ℝ (Fin d) → ℝ := ((S.realOperator t f).1 : _)
  have hS_nn := truncSemigroup_nonneg hadm hρ ht hf_nn
  have hball_le : ∀ n : ℕ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1),
      sFn x ≤ ∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro n
    set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (n + 1)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have h1_mem : MemLp (B.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 hB_meas.nullMeasurableSet (1 : ℝ) (Or.inr measure_ball_lt_top.ne)
    let g : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨h1_mem.toLp (B.indicator (fun _ ↦ (1 : ℝ))),
        by rw [mem_dirichletL2Submodule_iff]; exact ae_of_all _ fun _ h ↦ absurd (mem_univ _) h⟩
    have hg_ae : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume]
        (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) := (MemLp.coeFn_toLp h1_mem).symm
    have hg_le1 : ∀ᵐ x ∂volume, (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ 1 := by
      filter_upwards [hg_ae] with x hx; rw [← hx]; by_cases hxB : x ∈ B <;> simp [hxB]
    have hSg_le1 := truncSemigroup_le_const hadm hρ ht zero_le_one hg_le1
    have hLHS : ∫ x in B, sFn x = ⟪S.realOperator t f, g⟫ := by
      change _ = ⟪(S.realOperator t f).1, g.1⟫
      rw [dirichletL2_inner_eq, ← integral_indicator hB_meas]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with x hx
      rw [← hx]
      by_cases hxB : x ∈ B
      · simp [hxB]; rfl
      · simp [hxB]
    rw [hLHS, truncSemigroup_inner_comm hadm hρ ht f g]
    change ⟪f.1, (S.realOperator t g).1⟫ ≤ _
    rw [dirichletL2_inner_eq]
    refine integral_mono_ae ((Lp.memLp f.1).integrable_mul (Lp.memLp _)) hf_int ?_
    filter_upwards [hf_nn, hSg_le1] with x h1 h2
    exact (mul_le_mul_of_nonneg_left h2 h1).trans_eq (mul_one _)
  have hlint : ∫⁻ x, ENNReal.ofReal (sFn x) ≤
      ENNReal.ofReal (∫ x, (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    have hmono : Monotone (fun n : ℕ ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1)).indicator
          (fun x ↦ ENNReal.ofReal (sFn x))) := by
      intro m n hmn x; dsimp only
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)
      · have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1) := by
          simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
          linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hsup : (fun x ↦ ENNReal.ofReal (sFn x)) =
        fun x ↦ ⨆ n : ℕ, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1)).indicator
          (fun y ↦ ENNReal.ofReal (sFn y)) x := by
      ext x; apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        refine le_iSup_of_le n ?_
        rw [Set.indicator_of_mem (by simp [Metric.mem_ball, dist_zero_right]; linarith)]
      · refine iSup_le fun n ↦ ?_
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hmeas_Sf : AEMeasurable (fun x ↦ ENNReal.ofReal (sFn x)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Lp.memLp (S.realOperator t f).1).aemeasurable
    rw [hsup, lintegral_iSup' (fun n ↦ hmeas_Sf.indicator Metric.isOpen_ball.measurableSet)
      (ae_of_all _ fun x m n hmn ↦ hmono hmn x)]
    refine iSup_le fun n ↦ ?_
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    have hfinB : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (n + 1))) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hint_B : IntegrableOn sFn (Metric.ball 0 (n + 1)) volume :=
      ((Lp.memLp (S.realOperator t f).1).restrict _).integrable one_le_two
    rw [← ofReal_integral_eq_lintegral_ofReal hint_B (ae_restrict_of_ae hS_nn)]
    exact ENNReal.ofReal_le_ofReal (hball_le n)
  have hSf_int : Integrable sFn volume := by
    refine ⟨(Lp.memLp (S.realOperator t f).1).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hS_nn]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hSf_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hf_nn),
    ofReal_integral_eq_lintegral_ofReal hSf_int hS_nn]
  exact hlint

theorem truncSemigroup_l1_contraction (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    {f : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, |(((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      ∫ x, |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
  let S := (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup
  have hfabs_mem : MemLp (fun x ↦ |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|) 2 volume := by
    refine (Lp.memLp f.1).of_le (Lp.aestronglyMeasurable f.1).norm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  let fabs : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨hfabs_mem.toLp (fun x ↦ |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|),
      by rw [mem_dirichletL2Submodule_iff]; exact ae_of_all _ fun _ h ↦ absurd (mem_univ _) h⟩
  have hf_abs_ae : (fun x ↦ |(f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|) =ᵐ[volume]
      (fabs.1 : EuclideanSpace ℝ (Fin d) → ℝ) := (MemLp.coeFn_toLp hfabs_mem).symm
  have hfabs_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (fabs.1 : _) := by
    filter_upwards [hf_abs_ae] with x hx; rw [← hx]; exact abs_nonneg _
  have hfabs_int : Integrable (fabs.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    hf_int.abs.congr hf_abs_ae
  obtain ⟨hSabs_int, hSabs_le⟩ := truncSemigroup_l1_integral_le hadm hρ ht hfabs_nn hfabs_int
  have hpos1 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((fabs - f).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hf_abs_ae, Lp.coeFn_sub fabs.1 f.1] with x h1 h2
    change 0 ≤ ((fabs.1 - f.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
    rw [h2, Pi.sub_apply, ← h1]
    linarith [le_abs_self ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)]
  have hpos2 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((fabs + f).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hf_abs_ae, Lp.coeFn_add fabs.1 f.1] with x h1 h2
    change 0 ≤ ((fabs.1 + f.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
    rw [h2, Pi.add_apply, ← h1]
    linarith [neg_le_abs ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)]
  have hS1 := truncSemigroup_nonneg hadm hρ ht hpos1
  have hS2 := truncSemigroup_nonneg hadm hρ ht hpos2
  rw [map_sub] at hS1; rw [map_add] at hS2
  have hpt_abs : ∀ᵐ x ∂volume,
      |((S.realOperator t f).1 : _) x| ≤ ((S.realOperator t fabs).1 : _) x := by
    filter_upwards [hS1, hS2, Lp.coeFn_sub (S.realOperator t fabs).1 (S.realOperator t f).1,
      Lp.coeFn_add (S.realOperator t fabs).1 (S.realOperator t f).1] with x h1 h2 hsub hadd
    change 0 ≤ ((_ - _ : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x at h1
    change 0 ≤ ((_ + _ : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x at h2
    rw [hsub, Pi.sub_apply] at h1; rw [hadd, Pi.add_apply] at h2
    rw [abs_le]; constructor <;> linarith
  have hSf_int : Integrable ((S.realOperator t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    hSabs_int.mono' (Lp.memLp (S.realOperator t f).1).aestronglyMeasurable
      (hpt_abs.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  refine ⟨hSf_int, ?_⟩
  calc ∫ x, |((S.realOperator t f).1 : _) x|
      ≤ ∫ x, ((S.realOperator t fabs).1 : _) x := integral_mono_ae hSf_int.abs hSabs_int hpt_abs
    _ ≤ ∫ x, (fabs.1 : _) x := hSabs_le
    _ = ∫ x, |(f.1 : _) x| := integral_congr_ae hf_abs_ae.symm

private lemma inner_dirichletGenerator_eq_integral_nonlocalGenerator
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (v : (dirichletGenerator hadm isOpen_univ).domain)
    {v₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hv₀_meas : Measurable v₀)
    (hv₀_ae : v₀ =ᵐ[volume] (v.1.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv₀_int : Integrable v₀ volume)
    {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (zu : ↥(dirichletFormSpace hadm (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hzu : dirichletFormFst hadm Set.univ zu = u)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_dom : u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu₀_ae : u₀ =ᵐ[volume] (u.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    {M₀ M₁ M₂ δ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hδ : 0 < δ)
    (hu_bdd : ∀ y, |u₀ y| ≤ M₀)
    (hu_lip : ∀ x h, ‖h‖ < δ → |u₀ (x + h) - u₀ x| ≤ M₁ * ‖h‖)
    (hu_c2 : ∀ x h, ‖h‖ < δ →
      |u₀ (x + h) + u₀ (x - h) - 2 * u₀ x| ≤ M₂ * ‖h‖ ^ 2) :
    ⟪dirichletGenerator hadm isOpen_univ v, u⟫ =
      ∫ x, v₀ x * nonlocalGenerator β α ψ κ u₀ x := by
  obtain ⟨zv, hzv_fst, hzv_var⟩ := dirichletGenerator_variational hadm isOpen_univ v
  have hv₀_ae' : v₀ =ᵐ[volume] ((dirichletFormFst hadm Set.univ zv).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) := by rwa [hzv_fst]
  have hu₀_ae' : u₀ =ᵐ[volume] ((dirichletFormFst hadm Set.univ zu).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) := by rwa [hzu]
  obtain ⟨hv₀_dom, _, hform_congr⟩ := nonlocalEuclideanDirichletForm_congr_ae hadm
    (dirichletFormSpace_mem_nonlocalDomain hadm zv).1
    (dirichletFormSpace_mem_nonlocalDomain hadm zu).1
    hv₀_meas hu₀_dom.1 hv₀_ae' hu₀_ae'
  have hvar := hzv_var zu
  have hsnd := dirichletFormSpace_inner_snd_eq hadm zu zv
  have hsym : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ v₀ =
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₀ u₀ := by
    simp only [nonlocalEuclideanDirichletForm_def]
    congr 1; ext x; congr 1; ext y; ring
  have hsym2 : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      ((dirichletFormFst hadm Set.univ zu).1 : EuclideanSpace ℝ (Fin d) → ℝ)
      ((dirichletFormFst hadm Set.univ zv).1 : EuclideanSpace ℝ (Fin d) → ℝ) =
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        ((dirichletFormFst hadm Set.univ zv).1 : EuclideanSpace ℝ (Fin d) → ℝ)
        ((dirichletFormFst hadm Set.univ zu).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simp only [nonlocalEuclideanDirichletForm_def]
    congr 1; ext x; congr 1; ext y; ring
  have hgreen := half_dirichletForm_eq_neg_integral_nonlocalGenerator hadm
    hu₀_dom hv₀_dom hv₀_int (S := Set.univ) (fun _ h ↦ (h trivial).elim)
    hM₀ hM₁ hM₂ hδ hu_bdd (fun x _ ↦ hu_lip x) (fun x _ ↦ hu_c2 x)
  have hc : ⟪dirichletGenerator hadm isOpen_univ v, u⟫ =
      -⟪dirichletFormFst hadm Set.univ zu, -dirichletGenerator hadm isOpen_univ v⟫ := by
    rw [hzu, inner_neg_right, real_inner_comm, neg_neg]
  calc ⟪dirichletGenerator hadm isOpen_univ v, u⟫
      = -⟪dirichletFormFst hadm Set.univ zu, -dirichletGenerator hadm isOpen_univ v⟫ := hc
    _ = -⟪(WithLp.ofLp zu.1).snd, (WithLp.ofLp zv.1).snd⟫ := by rw [hvar]
    _ = -((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          ((dirichletFormFst hadm Set.univ zu).1 : EuclideanSpace ℝ (Fin d) → ℝ)
          ((dirichletFormFst hadm Set.univ zv).1 : EuclideanSpace ℝ (Fin d) → ℝ)) := by
        rw [hsnd]
    _ = -((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          ((dirichletFormFst hadm Set.univ zv).1 : EuclideanSpace ℝ (Fin d) → ℝ)
          ((dirichletFormFst hadm Set.univ zu).1 : EuclideanSpace ℝ (Fin d) → ℝ)) := by
        rw [hsym2]
    _ = -((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₀ u₀) := by
        rw [hform_congr]
    _ = -((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ v₀) := by
        rw [hsym]
    _ = ∫ x, v₀ x * nonlocalGenerator β α ψ κ u₀ x := by rw [hgreen, neg_neg]

private lemma measurable_nonlocalGenerator_of_dom (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀_meas : Measurable u₀) :
    Measurable (nonlocalGenerator β α ψ κ u₀) := by
  have hψ := hadm.hasTemperingProfile
  obtain ⟨_, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  have hsm2 : StronglyMeasurable
      (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦
        (u₀ (x + h) + u₀ (x - h) - 2 * u₀ x) *
          stableLikeRadialProfile β d α ψ ‖h‖) :=
    ((((hu₀_meas.comp (measurable_fst.add measurable_snd)).add
      (hu₀_meas.comp (measurable_fst.sub measurable_snd))).sub
      (measurable_const.mul (hu₀_meas.comp measurable_fst))).mul
      (hj_meas.comp measurable_snd)).stronglyMeasurable
  have hκ_xadd : Measurable
      (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦ κ x (x + h)) :=
    hκ.measurable_uncurry.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hκ_xx : Measurable
      (Function.uncurry fun x (_h : EuclideanSpace ℝ (Fin d)) ↦ κ x x) :=
    hκ.measurable_uncurry.comp (measurable_fst.prodMk measurable_fst)
  have hsm1 : StronglyMeasurable
      (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦
        (u₀ (x + h) - u₀ x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖) :=
    ((((hu₀_meas.comp (measurable_fst.add measurable_snd)).sub
      (hu₀_meas.comp measurable_fst)).mul (hκ_xadd.sub hκ_xx)).mul
      (hj_meas.comp measurable_snd)).stronglyMeasurable
  have hdiag : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ κ x x) :=
    hκ.measurable_uncurry.comp (measurable_id.prodMk measurable_id)
  have heq : nonlocalGenerator β α ψ κ u₀ = fun x ↦
      (1 / 2 : ℝ) * κ x x *
        (∫ h, (u₀ (x + h) + u₀ (x - h) - 2 * u₀ x) *
          stableLikeRadialProfile β d α ψ ‖h‖) +
      ∫ h, (u₀ (x + h) - u₀ x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖ := by
    ext x; exact nonlocalGenerator_def β α ψ κ u₀ x
  rw [heq]
  exact ((measurable_const.mul hdiag).mul hsm2.integral_prod_right.measurable).add
    hsm1.integral_prod_right.measurable

private lemma integrable_mul_nonlocalGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {v₀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv₀_meas : Measurable v₀) (hv₀_int : Integrable v₀ volume)
    (hu₀_meas : Measurable u₀)
    {M₀ M₁ M₂ δ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hδ : 0 < δ)
    (hu_bdd : ∀ y, |u₀ y| ≤ M₀)
    (hu_lip : ∀ x h, ‖h‖ < δ → |u₀ (x + h) - u₀ x| ≤ M₁ * ‖h‖)
    (hu_c2 : ∀ x h, ‖h‖ < δ →
      |u₀ (x + h) + u₀ (x - h) - 2 * u₀ x| ≤ M₂ * ‖h‖ ^ 2) :
    Integrable (fun x ↦ v₀ x * nonlocalGenerator β α ψ κ u₀ x) volume := by
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  obtain ⟨C₂, _, Cρ, _, Ctail, _, hgen_ib⟩ :=
    nonlocalGenerator_integrable_and_bound hadm hκ
  set B_gen : ℝ :=
    (1 / 2 : ℝ) * L₃ * (M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α)) +
      (M₁ * L₄ * Cρ * δ' ^ (1 + ρ_κ - α) + 4 * M₀ * L₃ * Ctail * δ' ^ (-α))
  have hgen_meas := measurable_nonlocalGenerator_of_dom hadm hu₀_meas
  refine (hv₀_int.norm.const_mul B_gen).mono'
    (hv₀_meas.mul hgen_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hbd := (hgen_ib hu₀_meas hM₀ hM₁ hM₂ hδ'_pos hδ'_le1 hu_bdd
    (fun h hh ↦ hu_lip x h (lt_of_lt_of_le hh (min_le_left δ 1)))
    (fun h hh ↦ hu_c2 x h (lt_of_lt_of_le hh (min_le_left δ 1)))).2.2
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B_gen]
  exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)

theorem inner_truncGenerator_eq_integral_truncatedNonlocalGenerator
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (v : (truncGenerator hadm hρ).domain)
    (hv_int : Integrable (v.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hu_form : u ∈ Set.range (dirichletFormFst hadm Set.univ))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_dom : u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu₀_ae : u₀ =ᵐ[volume] (u.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    {M₀ M₁ M₂ δ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hδ : 0 < δ)
    (hu_bdd : ∀ y, |u₀ y| ≤ M₀)
    (hu_lip : ∀ x h, ‖h‖ < δ → |u₀ (x + h) - u₀ x| ≤ M₁ * ‖h‖)
    (hu_c2 : ∀ x h, ‖h‖ < δ →
      |u₀ (x + h) + u₀ (x - h) - 2 * u₀ x| ≤ M₂ * ‖h‖ ^ 2) :
    ⟪truncGenerator hadm hρ v, u⟫ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (v.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
          truncatedNonlocalGenerator β α ψ κ ρ u₀ x := by
  have hv_mem : v.1 ∈ (dirichletGenerator hadm isOpen_univ).domain := by
    simpa only [truncGenerator_domain] using v.2
  obtain ⟨zu, hzu⟩ := hu_form
  have hv_mem2 : MemLp (v.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := Lp.memLp v.1.1
  let v₀ := hv_mem2.aestronglyMeasurable.mk (v.1.1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hv₀_meas : Measurable v₀ := hv_mem2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv₀_ae : v₀ =ᵐ[volume] (v.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hv_mem2.aestronglyMeasurable.ae_eq_mk.symm
  have hv₀_int : Integrable v₀ volume := hv_int.congr hv₀_ae.symm
  have hgen_full := inner_dirichletGenerator_eq_integral_nonlocalGenerator hadm
    ⟨v.1, hv_mem⟩ hv₀_meas hv₀_ae hv₀_int zu hzu hu₀_dom hu₀_ae
    hM₀ hM₁ hM₂ hδ hu_bdd hu_lip hu_c2
  have htail_ae : ((truncTailOp hadm hρ u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ (∫ y, tailJumpKernel β α ψ κ ρ x y * u₀ y) -
        tailRate β α ψ κ ρ x * u₀ x := by
    filter_upwards [coeFn_truncTailOp hadm hρ u, hu₀_ae] with x h2 hu1
    rw [h2, ← hu1]
    congr 1
    exact integral_congr_ae (hu₀_ae.mono fun y hy ↦ by dsimp only; rw [← hy])
  have htail_term : ⟪truncTailOp hadm hρ v.1, u⟫ =
      ∫ x, v₀ x * ((∫ y, tailJumpKernel β α ψ κ ρ x y * u₀ y) -
        tailRate β α ψ κ ρ x * u₀ x) := by
    rw [inner_truncTailOp_comm hadm hρ]
    change ⟪v.1.1, (truncTailOp hadm hρ u).1⟫ = _
    rw [dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hv₀_ae, htail_ae] with x h1 h2
    rw [← h1, h2]
  have hgen_int : Integrable (fun x ↦ v₀ x * nonlocalGenerator β α ψ κ u₀ x) volume :=
    integrable_mul_nonlocalGenerator hadm hv₀_meas hv₀_int hu₀_dom.1
      hM₀ hM₁ hM₂ hδ hu_bdd hu_lip hu_c2
  have htail_int : Integrable (fun x ↦ v₀ x *
      ((∫ y, tailJumpKernel β α ψ κ ρ x y * u₀ y) -
        tailRate β α ψ κ ρ x * u₀ x)) volume := by
    have htail_mem2 :
        MemLp ((truncTailOp hadm hρ u).1 : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume :=
      Lp.memLp (truncTailOp hadm hρ u).1
    have hprod_int : Integrable (fun x ↦ v₀ x *
        ((truncTailOp hadm hρ u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume :=
      (hv_mem2.ae_eq hv₀_ae.symm).integrable_mul htail_mem2
    exact hprod_int.congr (htail_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hsplit : ⟪truncGenerator hadm hρ v, u⟫ =
      ⟪dirichletGenerator hadm isOpen_univ ⟨v.1, hv_mem⟩, u⟫ -
        ⟪truncTailOp hadm hρ v.1, u⟫ := by
    have htr := truncGenerator_apply hadm hρ v
    rw [htr, inner_add_left, inner_neg_left, add_comm, ← sub_eq_add_neg]
  rw [hsplit, hgen_full, htail_term, ← integral_sub hgen_int htail_int]
  refine integral_congr_ae (hv₀_ae.mono fun x hx ↦ ?_)
  dsimp only
  rw [← hx, ← mul_sub]
  congr 1
  exact nonlocalGenerator_sub_tail_eq_truncated hadm hρ hu₀_dom.1
    hM₀ hM₁ hM₂ hδ hu_bdd (hu_lip x) (hu_c2 x)

end TruncatedSemigroupOnUniv

end ProbabilityTheory
