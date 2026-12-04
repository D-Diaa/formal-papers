module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.DomainAtlas
public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

/-!
# Domain Parametrix Helpers: McShane Slab Extension, Lattice Bump C² Bounds, and Chart Freezing

Provides the reusable analytic building blocks for the variable-coefficient parabolic Dirichlet
parametrix on an arbitrary smooth bounded domain `Q ⊂ ℝⁿ` (`0 < n`):

1. **Domain-closure slab restriction, McShane–Whitney extension, and time restriction**:
   `QSlab Q τ` (`{p : slab 0 τ // p.1.space ∈ closure Q}`), contractive restriction `resQSlabL`,
   norm-preserving McShane–Whitney extension `mcshaneQSlabExt` (`‖mcshaneQSlabExt ... h‖ ≤ ‖h‖`),
   and contractive time-slab restriction `restrictSlabHolder` (`τ ≤ τ_max`).
2. **Scaled lattice-partition bump C² and Hölder bounds**:
   `domainLatticeBump` derivative/Hölder estimates via `pcLatticeBumpConst n`,
   `spatialSecondFDerivL` evaluation for `pcLiftSpatialC2`, and `domainBumpC2`.
3. **Boundary-chart frozen parabolicity and uniform cover pullback bounds**:
   `isUniformlyParabolicMatrix_chartFrozen` using `SmoothBoundaryChartCover` Jacobian bounds
   `(bndJ, bndK)`, uniform `Finset`-supremum derivative/pullback bounds
   `exists_cover_pullback_bounds`, and the boundary-chart forcing lift `bdryChartForcing`.

## Main declarations

* `TauCeti.PDE.QSlab`, `TauCeti.PDE.resQSlabL`, `TauCeti.PDE.mcshaneQSlabExt`,
  `TauCeti.PDE.restrictSlabHolder`.
* `TauCeti.PDE.domainBumpC2`, `TauCeti.PDE.spatialSecondFDerivL_pcLiftSpatialC2`.
* `TauCeti.PDE.isUniformlyParabolicMatrix_chartFrozen`,
  `TauCeti.PDE.exists_cover_pullback_bounds`, `TauCeti.PDE.bdryChartForcing`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology Finset ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

/-! ### Section 1: Domain-closure slab restriction, McShane extension, and time restriction -/

section SlabRestrictionAndExtension

/-- Space-time slab restricted to `closure Q`: `{p : slab 0 τ // p.1.space ∈ closure Q}`. -/
abbrev QSlab (Q : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) : Type :=
  {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ // p.1.space ∈ closure Q}

/-- Contractive restriction from `HolderSpace α (slab 0 τ) ℝ` to `HolderSpace α (QSlab Q τ) ℝ`. -/
@[expose] def resQSlabL {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ →L[ℝ]
      HolderSpace α (QSlab Q τ) ℝ :=
  HolderSpace.compLipschitzL
    (Subtype.val : QSlab Q τ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (LipschitzWith.of_edist_le fun _ _ ↦ by simp [Subtype.edist_eq])

/-- Definitional unfolding of `resQSlabL`. -/
theorem resQSlabL_def {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} :
    resQSlabL (α := α) (Q := Q) (τ := τ) =
      HolderSpace.compLipschitzL
        (Subtype.val : QSlab Q τ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
        (LipschitzWith.of_edist_le fun _ _ ↦ by simp [Subtype.edist_eq]) := rfl

/-- Pointwise evaluation of `resQSlabL`. -/
@[simp, grind =]
theorem resQSlabL_apply {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) (p : QSlab Q τ) :
    resQSlabL f p = f p.1 := by
  rw [resQSlabL_def, HolderSpace.compLipschitzL_apply]

/-- Contraction bound `‖resQSlabL f‖ ≤ ‖f‖`. -/
theorem norm_resQSlabL_le {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    ‖resQSlabL (α := α) (Q := Q) (τ := τ) f‖ ≤ ‖f‖ :=
  ((resQSlabL (α := α) (Q := Q) (τ := τ)).le_of_opNorm_le
    (HolderSpace.norm_compLipschitzL_le_one
      (LipschitzWith.of_edist_le fun _ _ ↦ by simp [Subtype.edist_eq])) f).trans_eq (one_mul _)

private lemma abs_min_sub_min_le (M x y : ℝ) : |min M x - min M y| ≤ |x - y| := by
  rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · simp [min_eq_right hx, min_eq_right hy]

private lemma abs_max_sub_max_le (M x y : ℝ) : |max M x - max M y| ≤ |x - y| := by
  rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_left hx, max_eq_right hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · simp [max_eq_left hx, max_eq_left hy]

private lemma abs_clamp_sub_le (M x y : ℝ) :
    |max (-M) (min M x) - max (-M) (min M y)| ≤ |x - y| :=
  (abs_max_sub_max_le (-M) (min M x) (min M y)).trans (abs_min_sub_min_le M x y)

/-- Clamped McShane `α`-Hölder extension of a `HolderSpace α (QSlab Q τ) ℝ` function
to `slab 0 τ`. -/
@[expose] def mcshaneQSlabFun {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} (h : HolderSpace α (QSlab Q τ) ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) : ℝ :=
  let M : ℝ := ‖h.toBoundedContinuousFunction‖
  let K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ)
  max (-M) (min M (⨅ q : QSlab Q τ, h q + K * dist p q.1 ^ (α : ℝ)))

private lemma mcshaneQSlab_bddBelow {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (h : HolderSpace α (QSlab Q τ) ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    BddBelow (Set.range fun q : QSlab Q τ ↦
      h q + (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ) *
        dist p q.1 ^ (α : ℝ)) := by
  refine ⟨-‖h.toBoundedContinuousFunction‖, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hq : |h q| ≤ ‖h.toBoundedContinuousFunction‖ := by
    simpa only [HolderSpace.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
      h.toBoundedContinuousFunction.norm_coe_le_norm q
  have h1 := (abs_le.mp hq).1
  have h2 : 0 ≤ (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ) *
      dist p q.1 ^ (α : ℝ) := by positivity
  linarith

private lemma mcshaneQSlabFun_eq_of_mem {α : ℝ≥0} (hα₀ : 0 < α)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ}
    (hp : p.1.space ∈ closure Q) :
    mcshaneQSlabFun h p = h ⟨p, hp⟩ := by
  have : Nonempty (QSlab Q τ) :=
    ⟨⟨slabMk hQ_ne.some ⟨0, left_mem_Icc.mpr hτ.le⟩,
      by simpa [space_slabMk] using subset_closure hQ_ne.some_mem⟩⟩
  set M := ‖h.toBoundedContinuousFunction‖
  set K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ)
  have hinf_eq : (⨅ q : QSlab Q τ, h q + K * dist p q.1 ^ (α : ℝ)) = h ⟨p, hp⟩ := by
    apply le_antisymm
    · refine (ciInf_le (mcshaneQSlab_bddBelow h p) ⟨p, hp⟩).trans_eq ?_
      rw [dist_self, Real.zero_rpow (by exact_mod_cast hα₀.ne'), mul_zero, add_zero]
    · refine le_ciInf fun q ↦ ?_
      have hh := h.holderWith ⟨p, hp⟩ q
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
      have hreal : dist (h ⟨p, hp⟩) (h q) ≤ K * dist p q.1 ^ (α : ℝ) := by
        simpa [HolderSpace.coe_toBoundedContinuousFunction, Subtype.dist_eq, K] using
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
      rw [Real.dist_eq] at hreal
      linarith [(abs_le.mp hreal).2]
  have hp_bd : |h ⟨p, hp⟩| ≤ M := by
    simpa only [HolderSpace.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
      h.toBoundedContinuousFunction.norm_coe_le_norm ⟨p, hp⟩
  have hle := (abs_le.mp hp_bd).1
  have hri := (abs_le.mp hp_bd).2
  dsimp only [mcshaneQSlabFun]
  rw [hinf_eq, min_eq_right hri, max_eq_right hle]

private lemma abs_mcshaneQSlabFun_le {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (h : HolderSpace α (QSlab Q τ) ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    |mcshaneQSlabFun h p| ≤ ‖h.toBoundedContinuousFunction‖ := by
  have hM : 0 ≤ ‖h.toBoundedContinuousFunction‖ := norm_nonneg _
  dsimp only [mcshaneQSlabFun]
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private lemma holderWith_mcshaneQSlabFun {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) :
    HolderWith (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ)) α
      (mcshaneQSlabFun h) := by
  have : Nonempty (QSlab Q τ) :=
    ⟨⟨slabMk hQ_ne.some ⟨0, left_mem_Icc.mpr hτ.le⟩,
      by simpa [space_slabMk] using subset_closure hQ_ne.some_mem⟩⟩
  set K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ)
  have hraw : ∀ p₁ p₂,
      (⨅ q : QSlab Q τ, h q + K * dist p₁ q.1 ^ (α : ℝ)) ≤
        (⨅ q : QSlab Q τ, h q + K * dist p₂ q.1 ^ (α : ℝ)) + K * dist p₁ p₂ ^ (α : ℝ) := by
    intro p₁ p₂
    have h1 : ∀ q : QSlab Q τ,
        (⨅ r : QSlab Q τ, h r + K * dist p₁ r.1 ^ (α : ℝ)) - K * dist p₁ p₂ ^ (α : ℝ) ≤
          h q + K * dist p₂ q.1 ^ (α : ℝ) := fun q ↦ by
      have hc := ciInf_le (mcshaneQSlab_bddBelow h p₁) q
      have htri : dist p₁ q.1 ^ (α : ℝ) ≤ dist p₁ p₂ ^ (α : ℝ) + dist p₂ q.1 ^ (α : ℝ) :=
        (Real.rpow_le_rpow dist_nonneg (dist_triangle p₁ p₂ q.1) α.coe_nonneg).trans
          (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hα₀.le (by exact_mod_cast hα₁))
      have hK : 0 ≤ K := NNReal.coe_nonneg _
      nlinarith
    linarith [le_ciInf h1]
  refine pcHolderWith_of_norm_sub_le_rpow fun p₁ p₂ ↦ ?_
  rw [Real.norm_eq_abs]
  have h2 := hraw p₂ p₁
  rw [dist_comm p₂ p₁] at h2
  have habs_raw :
      |(⨅ q : QSlab Q τ, h q + K * dist p₁ q.1 ^ (α : ℝ)) -
          (⨅ q : QSlab Q τ, h q + K * dist p₂ q.1 ^ (α : ℝ))| ≤
        K * dist p₁ p₂ ^ (α : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith [hraw p₁ p₂], by linarith⟩
  exact (abs_clamp_sub_le _ _ _).trans habs_raw

/-- Norm-preserving McShane–Whitney extension from `QSlab Q τ` to `slab 0 τ`. -/
def mcshaneQSlabExt {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let hK := holderWith_mcshaneQSlabFun hα₀ hα₁ hQ_ne hτ h
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (mcshaneQSlabFun h) (hK.continuous hα₀)
      ‖h.toBoundedContinuousFunction‖ fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_mcshaneQSlabFun_le h p)
    hK.memHolder

/-- Pointwise formula `mcshaneQSlabExt h p = mcshaneQSlabFun h p`. -/
theorem mcshaneQSlabExt_def {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h p = mcshaneQSlabFun h p :=
  (HolderSpace.ofBoundedContinuousFunction_apply _ _ p).trans rfl

/-- Agreement `mcshaneQSlabExt h p = h ⟨p, hp⟩` for points `p` with `p.1.space ∈ closure Q`. -/
@[simp, grind =]
theorem mcshaneQSlabExt_apply_mem {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ}
    (hp : p.1.space ∈ closure Q) :
    mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h p = h ⟨p, hp⟩ := by
  rw [mcshaneQSlabExt_def, mcshaneQSlabFun_eq_of_mem hα₀ hQ_ne hτ h hp]

/-- Right-inverse property `resQSlabL (mcshaneQSlabExt h) = h` on `QSlab Q τ`. -/
theorem resQSlabL_mcshaneQSlabExt {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) :
    resQSlabL (mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h) = h := by
  ext p
  rw [resQSlabL_apply, mcshaneQSlabExt_apply_mem hα₀ hα₁ hQ_ne hτ h p.2]

/-- Norm preservation `‖mcshaneQSlabExt h‖ ≤ ‖h‖`. -/
theorem norm_mcshaneQSlabExt_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) :
    ‖mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h‖ ≤ ‖h‖ := by
  have hK : HolderWith (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ)) α
      (mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h :
        slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ) := by
    intro p q
    simpa only [mcshaneQSlabExt_def] using holderWith_mcshaneQSlabFun hα₀ hα₁ hQ_ne hτ h p q
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg _) (fun p ↦ by
    rw [Real.norm_eq_abs, mcshaneQSlabExt_def]; exact abs_mcshaneQSlabFun_le h p) hK).trans_eq ?_
  exact (HolderSpace.norm_def h).symm

/-- Inclusion of `slab 0 τ` into `slab 0 τ_max` for `τ ≤ τ_max`. -/
@[expose] def slabTimeIncl {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max :=
  slabMk p.1.space ⟨p.1.time, (mem_slab.mp p.2).1, (mem_slab.mp p.2).2.trans hτ_le⟩

/-- Isometric (`1`-Lipschitz) embedding of `slab 0 τ` into `slab 0 τ_max`. -/
lemma lipschitzWith_slabTimeIncl {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max) :
    LipschitzWith 1 (slabTimeIncl (n := n) hτ_le) :=
  LipschitzWith.of_edist_le fun p q ↦ by
    have hp : (slabTimeIncl hτ_le p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) = p.1 := by
      apply ParabolicSpaceTime.ext <;> simp [slabTimeIncl, space_slabMk, time_slabMk]
    have hq : (slabTimeIncl hτ_le q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) = q.1 := by
      apply ParabolicSpaceTime.ext <;> simp [slabTimeIncl, space_slabMk, time_slabMk]
    rw [Subtype.edist_eq, Subtype.edist_eq, hp, hq]

/-- Contractive restriction of `HolderSpace α (slab 0 τ_max) ℝ` to `slab 0 τ` (`τ ≤ τ_max`). -/
@[expose] def restrictSlabHolder {α : ℝ≥0} {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  HolderSpace.compLipschitzL (slabTimeIncl hτ_le) (lipschitzWith_slabTimeIncl hτ_le)

/-- Definitional unfolding of `restrictSlabHolder`. -/
theorem restrictSlabHolder_def {α : ℝ≥0} {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max) :
    restrictSlabHolder (n := n) (α := α) hτ_le =
      HolderSpace.compLipschitzL (slabTimeIncl hτ_le) (lipschitzWith_slabTimeIncl hτ_le) := rfl

/-- Pointwise evaluation of `restrictSlabHolder`. -/
@[simp, grind =]
theorem restrictSlabHolder_apply {α : ℝ≥0} {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max)
    (φ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    restrictSlabHolder hτ_le φ (slabMk x t) =
      φ (slabMk x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩) := by
  rw [restrictSlabHolder_def, HolderSpace.compLipschitzL_apply]
  simp [slabTimeIncl, space_slabMk, time_slabMk]

/-- Contraction bound `‖restrictSlabHolder hτ_le φ‖ ≤ ‖φ‖`. -/
theorem norm_restrictSlabHolder_le {α : ℝ≥0} {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max)
    (φ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ) :
    ‖restrictSlabHolder hτ_le φ‖ ≤ ‖φ‖ :=
  ((restrictSlabHolder hτ_le).le_of_opNorm_le
    (HolderSpace.norm_compLipschitzL_le_one (lipschitzWith_slabTimeIncl hτ_le)) φ).trans_eq
    (one_mul _)

end SlabRestrictionAndExtension

/-! ### Section 2: `domainLatticeBump` C² / Hölder bounds and `domainBumpC2` -/

section LatticeBumpC2

/-- Smoothness of the scaled lattice bump function `domainLatticeBump r j`. -/
lemma contDiff_domainLatticeBump (r : ℝ) (j : Fin n → ℤ) :
    ContDiff ℝ ∞ (domainLatticeBump r j) :=
  contDiff_latticeBump.comp ((contDiff_id.const_smul r⁻¹).sub contDiff_const)

/-- Nonnegativity of `domainLatticeBump r j`. -/
lemma domainLatticeBump_nonneg (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ domainLatticeBump r j x :=
  latticeBump_nonneg _

/-- Upper bound `domainLatticeBump r j x ≤ 1`. -/
lemma domainLatticeBump_le_one (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    domainLatticeBump r j x ≤ 1 :=
  latticeBump_le_one _

/-- First Fréchet derivative formula for `domainLatticeBump r j`. -/
lemma fderiv_domainLatticeBump_eq (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (domainLatticeBump r j) x =
      r⁻¹ • fderiv ℝ (latticeBump n) (r⁻¹ • x - latticePoint j) := by
  have hcd : ContDiff ℝ ∞ (latticeBump n) := contDiff_latticeBump
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • y - latticePoint j)
      (r⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    ((hasFDerivAt_id x).const_smul r⁻¹).sub_const _
  have h2 : HasFDerivAt (latticeBump n)
      (fderiv ℝ (latticeBump n) (r⁻¹ • x - latticePoint j)) (r⁻¹ • x - latticePoint j) :=
    (hcd.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (domainLatticeBump r j)
      ((fderiv ℝ (latticeBump n) (r⁻¹ • x - latticePoint j)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ _)) x := h2.comp x h1
  rw [hcomp.fderiv]
  ext v; simp

/-- Second Fréchet derivative formula for `domainLatticeBump r j`. -/
lemma fderiv2_domainLatticeBump_eq (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) x =
      (r⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • x - latticePoint j) := by
  have hcd : ContDiff ℝ ∞ (latticeBump n) := contDiff_latticeBump
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (latticeBump n)) := hcd.fderiv_right (by simp)
  have hfeq : fderiv ℝ (domainLatticeBump r j) =
      fun y ↦ r⁻¹ • fderiv ℝ (latticeBump n) (r⁻¹ • y - latticePoint j) :=
    funext (fderiv_domainLatticeBump_eq r j)
  rw [hfeq]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • y - latticePoint j)
      (r⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    ((hasFDerivAt_id x).const_smul r⁻¹).sub_const _
  have h2 : HasFDerivAt (fderiv ℝ (latticeBump n))
      (fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • x - latticePoint j))
      (r⁻¹ • x - latticePoint j) := (hcd1.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ r⁻¹ • fderiv ℝ (latticeBump n) (r⁻¹ • y - latticePoint j))
      (r⁻¹ • ((fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • x - latticePoint j)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ _))) x := (h2.comp x h1).const_smul r⁻¹
  rw [hcomp.fderiv]
  ext u v; simp [sq, mul_assoc]

/-- First-derivative operator norm bound for `domainLatticeBump r j` for `0 < r`. -/
lemma norm_fderiv_domainLatticeBump_le {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (domainLatticeBump r j) x‖ ≤ pcLatticeBumpConst n * r⁻¹ := by
  rw [fderiv_domainLatticeBump_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_pcLatticeBump_le n _) (inv_nonneg.mpr hr.le)

/-- Second-derivative operator norm bound for `domainLatticeBump r j`. -/
lemma norm_fderiv2_domainLatticeBump_le (r : ℝ) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) x‖ ≤ pcLatticeBumpConst n * r⁻¹ ^ 2 := by
  rw [fderiv2_domainLatticeBump_eq]
  have hB : 0 ≤ pcLatticeBumpConst n := by linarith [one_le_pcLatticeBumpConst n]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (sq_nonneg _)) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hB (sq_nonneg _)) (norm_nonneg u)) fun v ↦ ?_
  simp only [_root_.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg r⁻¹)]
  have hle := ((fderiv ℝ (fderiv ℝ (latticeBump n))
      (r⁻¹ • x - latticePoint j)).le_opNorm₂ u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_fderiv_fderiv_pcLatticeBump_le n _)
        (norm_nonneg u)) (norm_nonneg v))
  rw [Real.norm_eq_abs] at hle
  calc r⁻¹ ^ 2 * |fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • x - latticePoint j) u v|
      ≤ r⁻¹ ^ 2 * (pcLatticeBumpConst n * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = pcLatticeBumpConst n * r⁻¹ ^ 2 * ‖u‖ * ‖v‖ := by ring

/-- Lipschitz bound on the second Fréchet derivative of `domainLatticeBump r j` for `0 < r`. -/
lemma norm_fderiv2_domainLatticeBump_sub_le {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) a -
        fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) b‖ ≤
      pcLatticeBumpConst n * r⁻¹ ^ 3 * ‖a - b‖ := by
  have hB : 0 ≤ pcLatticeBumpConst n := by linarith [one_le_pcLatticeBumpConst n]
  rw [fderiv2_domainLatticeBump_eq, fderiv2_domainLatticeBump_eq]
  have hcd : ContDiff ℝ ∞ (latticeBump n) := contDiff_latticeBump
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (latticeBump n)) := hcd.fderiv_right (by simp)
  have hcd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (latticeBump n))) := hcd1.fderiv_right (by simp)
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hcd2.differentiable (by simp) x)
    (fun x _ ↦ norm_fderiv3_pcLatticeBump_le n x)
    (mem_univ (r⁻¹ • b - latticePoint j)) (mem_univ (r⁻¹ • a - latticePoint j))
  have hdiff : (r⁻¹ • a - latticePoint j) - (r⁻¹ • b - latticePoint j) = r⁻¹ • (a - b) := by
    rw [sub_sub_sub_cancel_right, smul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hmv
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hr.le) 3)) (norm_nonneg _))
    fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hr.le) 3))
      (norm_nonneg _)) (norm_nonneg u)) fun v ↦ ?_
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, ← mul_sub]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
  have h1 : |fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • a - latticePoint j) u v -
      fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • b - latticePoint j) u v| ≤
      ‖fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • a - latticePoint j) -
        fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • b - latticePoint j)‖ * ‖u‖ * ‖v‖ := by
    simpa [Real.norm_eq_abs] using
      (fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • a - latticePoint j) -
        fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • b - latticePoint j)).le_opNorm₂ u v
  calc r⁻¹ ^ 2 * |fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • a - latticePoint j) u v -
        fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • b - latticePoint j) u v|
      ≤ r⁻¹ ^ 2 * (‖fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • a - latticePoint j) -
          fderiv ℝ (fderiv ℝ (latticeBump n)) (r⁻¹ • b - latticePoint j)‖ * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ r⁻¹ ^ 2 * ((pcLatticeBumpConst n * (r⁻¹ * ‖a - b‖)) * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmv (norm_nonneg u))
            (norm_nonneg v)) (sq_nonneg _)
    _ = pcLatticeBumpConst n * r⁻¹ ^ 3 * ‖a - b‖ * ‖u‖ * ‖v‖ := by ring

/-- Spatial `1/2`-Hölder bound for `domainLatticeBump r j` at scale `r⁻¹ ^ (1 / 2)`. -/
lemma abs_domainLatticeBump_sub_le_rpow {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    |domainLatticeBump r j a - domainLatticeBump r j b| ≤
      2 * pcLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by
  have hB : 0 ≤ pcLatticeBumpConst n := by linarith [one_le_pcLatticeBumpConst n]
  have hlip : |domainLatticeBump r j a - domainLatticeBump r j b| ≤
      pcLatticeBumpConst n * r⁻¹ * ‖a - b‖ := by
    have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
        DifferentiableAt ℝ (domainLatticeBump r j) x := fun x _ ↦
      (contDiff_domainLatticeBump r j).differentiable (by simp) x
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le hd
      (fun x _ ↦ norm_fderiv_domainLatticeBump_le hr j x) (mem_univ b) (mem_univ a)
  have hsup : |domainLatticeBump r j a - domainLatticeBump r j b| ≤ 2 * pcLatticeBumpConst n := by
    have hB1 := one_le_pcLatticeBumpConst n
    rw [abs_le]
    constructor <;> linarith [domainLatticeBump_nonneg r j a, domainLatticeBump_le_one r j a,
      domainLatticeBump_nonneg r j b, domainLatticeBump_le_one r j b]
  exact pcRpowInterpBound (by norm_num) (by norm_num) hr hB (norm_nonneg _) hlip hsup

/-- Spatial `D²` formula for `pcLiftSpatialC2` obtained without unfolding `pcLiftSpatialC2`. -/
theorem spatialSecondFDerivL_pcLiftSpatialC2 {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    spatialSecondFDerivL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2) (slabMk x t) =
      fderiv ℝ (fderiv ℝ ζ) x := by
  have hfd := (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2).hasSpatialSecondFDerivAt t x
  have heq : (fun y ↦ spatialFDerivL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)
      (slabMk y t)) = fderiv ℝ ζ := by
    funext y; simp [spatialFDerivL_pcLiftSpatialC2, space_slabMk]
  have hfd2 : HasFDerivAt (fun y ↦ spatialFDerivL (pcLiftSpatialC2 hτ ζ M hM hcd hζ hD1 hD2 hH2)
      (slabMk y t)) (fderiv ℝ (fderiv ℝ ζ) x) x := by
    rw [heq]
    exact ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  exact hfd.unique hfd2

/-- Uniform `C^{2,1/2}` derivative bound constant for `domainLatticeBump r j` at scale `r > 0`. -/
@[expose] def domainBumpBound (n : ℕ) (r : ℝ) : ℝ :=
  2 * pcLatticeBumpConst n * (r⁻¹ + r⁻¹ ^ 2 + r⁻¹ ^ (5 / 2 : ℝ))

/-- Nonnegativity `0 ≤ domainBumpBound n r` for `0 < r`. -/
lemma domainBumpBound_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ domainBumpBound n r := by
  have hB := one_le_pcLatticeBumpConst n
  dsimp only [domainBumpBound]; positivity

/-- Lift of `domainLatticeBump r j` into `ParabolicC2HolderSpace (1 / 2) ℝⁿ ℝ hτ`. -/
def domainBumpC2 {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ) :
    ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  pcLiftSpatialC2 hτ (domainLatticeBump r j) (domainBumpBound n r) (domainBumpBound_nonneg hr)
    ((contDiff_domainLatticeBump r j).of_le (by simp))
    (fun x ↦ abs_le.mpr ⟨by linarith [domainLatticeBump_nonneg r j x],
      domainLatticeBump_le_one r j x⟩)
    (fun x ↦ (norm_fderiv_domainLatticeBump_le hr j x).trans (by
      have hB : 0 ≤ pcLatticeBumpConst n := by linarith [one_le_pcLatticeBumpConst n]
      dsimp only [domainBumpBound]
      have h1 : r⁻¹ ≤ r⁻¹ + r⁻¹ ^ 2 + r⁻¹ ^ (5 / 2 : ℝ) :=
        (le_add_of_nonneg_right (sq_nonneg r⁻¹)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * pcLatticeBumpConst n),
        mul_nonneg hB (inv_nonneg.mpr hr.le)]))
    (fun x ↦ (norm_fderiv2_domainLatticeBump_le r j x).trans (by
      have hB : 0 ≤ pcLatticeBumpConst n := by linarith [one_le_pcLatticeBumpConst n]
      dsimp only [domainBumpBound]
      have h1 : r⁻¹ ^ 2 ≤ r⁻¹ + r⁻¹ ^ 2 + r⁻¹ ^ (5 / 2 : ℝ) := by
        have hnn1 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
        have hnn2 : 0 ≤ r⁻¹ ^ (5 / 2 : ℝ) := Real.rpow_nonneg hnn1 _
        linarith
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * pcLatticeBumpConst n),
        mul_nonneg hB (sq_nonneg r⁻¹)]))
    (fun a b ↦ by
      have hB : 0 ≤ pcLatticeBumpConst n := by linarith [one_le_pcLatticeBumpConst n]
      have hsup : ‖fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) a -
          fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) b‖ ≤
          2 * (pcLatticeBumpConst n * r⁻¹ ^ 2) :=
        (norm_sub_le _ _).trans <|
          (add_le_add (norm_fderiv2_domainLatticeBump_le r j a)
            (norm_fderiv2_domainLatticeBump_le r j b)).trans_eq (by ring)
      have hlip : ‖fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) a -
          fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) b‖ ≤
          (pcLatticeBumpConst n * r⁻¹ ^ 2) * r⁻¹ * ‖a - b‖ := by
        simpa [pow_succ, mul_assoc] using norm_fderiv2_domainLatticeBump_sub_le hr j a b
      have hi := pcRpowInterpBound (by norm_num : (0 : ℝ) < (1 / 2 : ℝ≥0))
        (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) ≤ 1) hr (by positivity) (norm_nonneg (a - b)) hlip hsup
      have hpow : r⁻¹ ^ 2 * r⁻¹ ^ (1 / 2 : ℝ) = r⁻¹ ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_two r⁻¹, ← Real.rpow_add (inv_pos.mpr hr)]
        norm_num
      have hle : 2 * (pcLatticeBumpConst n * r⁻¹ ^ 2) * r⁻¹ ^ ((1 / 2 : ℝ≥0) : ℝ) ≤
          domainBumpBound n r := by
        have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [hcoe, show 2 * (pcLatticeBumpConst n * r⁻¹ ^ 2) * r⁻¹ ^ (1 / 2 : ℝ) =
          2 * pcLatticeBumpConst n * (r⁻¹ ^ 2 * r⁻¹ ^ (1 / 2 : ℝ)) by ring, hpow]
        dsimp only [domainBumpBound]
        have h1 : r⁻¹ ^ (5 / 2 : ℝ) ≤ r⁻¹ + r⁻¹ ^ 2 + r⁻¹ ^ (5 / 2 : ℝ) :=
          le_add_of_nonneg_left (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact hi.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _)))

/-- Pointwise value evaluation of `domainBumpC2`. -/
@[simp, grind =]
theorem domainBumpC2_apply {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    domainBumpC2 hτ hr j p = domainLatticeBump r j p.1.space := by
  simp [domainBumpC2]

/-- Spatial Fréchet derivative evaluation of `domainBumpC2`. -/
@[simp]
theorem spatialFDerivL_domainBumpC2 {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    spatialFDerivL (domainBumpC2 hτ hr j) p = fderiv ℝ (domainLatticeBump r j) p.1.space := by
  simp [domainBumpC2]

/-- Spatial second Fréchet derivative evaluation of `domainBumpC2`. -/
@[simp]
theorem spatialSecondFDerivL_domainBumpC2 {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r)
    (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    spatialSecondFDerivL (domainBumpC2 hτ hr j) (slabMk x t) =
      fderiv ℝ (fderiv ℝ (domainLatticeBump r j)) x :=
  spatialSecondFDerivL_pcLiftSpatialC2 hτ _ _ _ _ _ _ _ _ x t

/-- Time derivative of time-independent `domainBumpC2` vanishes identically. -/
@[simp]
theorem timeDerivL_domainBumpC2 {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ) :
    timeDerivL (domainBumpC2 hτ hr j) = 0 := by
  simp [domainBumpC2]

/-- `ParabolicC2HolderSpace` norm bound `‖domainBumpC2 hτ hr j‖ ≤ 1 + 3 * domainBumpBound n r`. -/
theorem norm_domainBumpC2_le {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ) :
    ‖domainBumpC2 hτ hr j‖ ≤ 1 + 3 * domainBumpBound n r := by
  simpa only [domainBumpC2] using norm_pcLiftSpatialC2_le hτ _ _ _ _ _ _ _ _

/-- `HolderSpace (1 / 2)` norm bound for `valueHolderL` of `domainBumpC2`. -/
theorem norm_valueHolderL_domainBumpC2_le {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r)
    (j : Fin n → ℤ) :
    ‖valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (domainBumpC2 hτ hr j)‖ ≤
      1 + 2 * max 1 (domainBumpBound n r) := by
  simpa only [domainBumpC2] using
    norm_valueHolderL_pcLiftSpatialC2_le (by norm_num) (by norm_num) hτ _ _ _ _ _ _ _ _

/-- `HolderSpace (1 / 2)` norm bound for `spatialFDerivHolderL` of `domainBumpC2`. -/
theorem norm_spatialFDerivHolderL_domainBumpC2_le {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r)
    (j : Fin n → ℤ) :
    ‖spatialFDerivHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (domainBumpC2 hτ hr j)‖ ≤
      3 * domainBumpBound n r := by
  simpa only [domainBumpC2] using
    norm_spatialFDerivHolderL_pcLiftSpatialC2_le (by norm_num) (by norm_num) hτ _ _ _ _ _ _ _ _

/-- `1/2`-Hölder seminorm bound `2 * pcLatticeBumpConst n * r⁻¹ ^ (1 / 2)` for `domainBumpC2`. -/
theorem nnHolderNorm_domainBumpC2_le {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ) :
    (nnHolderNorm (1 / 2 : ℝ≥0)
        (valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (domainBumpC2 hτ hr j) :
          slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ) : ℝ) ≤
      2 * pcLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ) := by
  have hhold : HolderWith ⟨2 * pcLatticeBumpConst n * r⁻¹ ^ (1 / 2 : ℝ), by
      have hB : 0 ≤ pcLatticeBumpConst n := by linarith [one_le_pcLatticeBumpConst n]
      positivity⟩
      (1 / 2 : ℝ≥0)
      (valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (domainBumpC2 hτ hr j) :
        slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ) := by
    refine pcHolderWith_of_norm_sub_le_rpow fun p q ↦ ?_
    simp only [valueHolderL_apply, domainBumpC2_apply, Real.norm_eq_abs]
    have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.1 q.1
    have hsp_pow : ‖p.1.space - q.1.space‖ ^ (1 / 2 : ℝ) ≤ dist p q ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsp (by norm_num)
    have hB : 0 ≤ pcLatticeBumpConst n := by linarith [one_le_pcLatticeBumpConst n]
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe]
    exact (abs_domainLatticeBump_sub_le_rpow hr j p.1.space q.1.space).trans
      (mul_le_mul_of_nonneg_left hsp_pow (by positivity))
  simpa using (show (nnHolderNorm (1 / 2 : ℝ≥0) _ : ℝ) ≤ _ from hhold.nnholderNorm_le)

end LatticeBumpC2

/-! ### Section 3: Boundary-chart frozen parabolicity and uniform cover pullback constants -/

section ChartFrozenAndPullback

private lemma single_coord_id (i j : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by simp

private lemma finset_sum_coord_eq {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k :=
  map_sum (EuclideanSpace.proj k) f s

private lemma basis_decomp_euc (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; rw [finset_sum_coord_eq, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Frozen boundary-chart matrix `A_flat(m, l) = ∑ p q, chartJ C y m p * A₀ p q * chartJ C y l q`
is uniformly parabolic with cover constants `(lam / cov.bndK ^ 2, Lam * cov.bndJ ^ 2)`. -/
theorem isUniformlyParabolicMatrix_chartFrozen {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : SmoothBoundaryChartCover hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R)
    {lam Lam : ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hpar : IsUniformlyParabolicMatrix lam Lam A₀) :
    IsUniformlyParabolicMatrix (lam / cov.bndK ^ 2) (Lam * cov.bndJ ^ 2)
      (Matrix.of fun m l ↦ ∑ p : Fin n, ∑ q : Fin n,
        chartJ (cov.chart k hk) y m p * A₀ p q * chartJ (cov.chart k hk) y l q) := by
  let C := cov.chart k hk
  rcases (isUniformlyParabolicMatrix_iff.mp hpar) with ⟨hlam, hLam, hsymm, hquad⟩
  have hMJ1 := cov.one_le_M_J
  have hMK1 := cov.one_le_M_K
  have hlam_b : 0 < lam / cov.bndK ^ 2 := by positivity
  have hle_b : lam / cov.bndK ^ 2 ≤ Lam * cov.bndJ ^ 2 := by
    have h1 : lam / cov.bndK ^ 2 ≤ lam := div_le_self hlam.le (by nlinarith)
    have h2 : Lam ≤ Lam * cov.bndJ ^ 2 := le_mul_of_one_le_right (hlam.le.trans hLam) (by nlinarith)
    exact h1.trans (hLam.trans h2)
  refine isUniformlyParabolicMatrix_iff.mpr ⟨hlam_b, hle_b, ?_, fun ξ ↦ ?_⟩
  · ext l m
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq : A₀ q p = A₀ p q := congr_fun (congr_fun hsymm p) q
    rw [hpq]; ring
  · let η : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun p : Fin n ↦ ∑ m : Fin n, chartJ C y m p * ξ m
    have hη_coord : ∀ p : Fin n, η p = ∑ m : Fin n, chartJ C y m p * ξ m := fun p ↦ rfl
    have hq_eq : (∑ m : Fin n, ∑ l : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, chartJ C y m p * A₀ p q * chartJ C y l q) * ξ m * ξ l) =
        ∑ p : Fin n, ∑ q : Fin n, A₀ p q * η p * η q := by
      calc (∑ m, ∑ l, (∑ p, ∑ q, chartJ C y m p * A₀ p q * chartJ C y l q) * ξ m * ξ l)
          = ∑ m, ∑ l, ∑ p, ∑ q, A₀ p q * (chartJ C y m p * ξ m) * (chartJ C y l q * ξ l) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
        _ = ∑ m, ∑ p, ∑ l, ∑ q, A₀ p q * (chartJ C y m p * ξ m) * (chartJ C y l q * ξ l) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ m, ∑ l, ∑ q, A₀ p q * (chartJ C y m p * ξ m) * (chartJ C y l q * ξ l) :=
            Finset.sum_comm
        _ = ∑ p, ∑ m, ∑ q, ∑ l, A₀ p q * (chartJ C y m p * ξ m) * (chartJ C y l q * ξ l) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ m, ∑ l, A₀ p q * (chartJ C y m p * ξ m) * (chartJ C y l q * ξ l) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ q, A₀ p q * η p * η q := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hη_coord p, hη_coord q]
            have h1 : A₀ p q * (∑ m : Fin n, chartJ C y m p * ξ m) =
                ∑ m : Fin n, A₀ p q * (chartJ C y m p * ξ m) := Finset.mul_sum ..
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
    have hη_le : ‖η‖ ^ 2 ≤ cov.bndJ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hη_coord]
      have hsum_le : ∑ p : Fin n, (∑ m : Fin n, chartJ C y m p * ξ m) ^ 2 ≤
          (∑ p : Fin n, ∑ m : Fin n, (chartJ C y m p) ^ 2) * ∑ m : Fin n, (ξ m) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun p _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ chartJ C y m p) (fun m ↦ ξ m)
      have hMJ_y : ∑ p : Fin n, ∑ m : Fin n, (chartJ C y m p) ^ 2 ≤ cov.bndJ ^ 2 := by
        have h1 := cov.chartJ_norm_le k hk y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        change ∑ p : Fin n, ∑ m : Fin n, (chartJ (cov.chart k hk) y m p) ^ 2 ≤ cov.bndJ ^ 2
        exact h1
      exact hsum_le.trans
        (mul_le_mul_of_nonneg_right hMJ_y (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hξ_le : ‖ξ‖ ^ 2 ≤ cov.bndK ^ 2 * ‖η‖ ^ 2 := by
      have hyb := C.closedBall_sub_ball le_rfl hy
      have hid : (fderiv ℝ C.e (C.e.symm y)).comp (fderiv ℝ C.e.symm y) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        have hev : (C.e ∘ C.e.symm) =ᶠ[𝓝 y] id := by
          filter_upwards [isOpen_ball.mem_nhds hyb] with w hw; exact C.toFun_symm hw
        have hcomp := fderiv_comp y (C.toFun_cd.differentiable (by simp) (C.e.symm y))
          ((C.symm_cd y hyb).differentiableAt (by simp))
        rw [← hcomp, hev.fderiv_eq, fderiv_id]
      have hJK_id : ∀ m' m : Fin n,
          ∑ p : Fin n, chartJ C y m' p * (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p =
          if m' = m then 1 else 0 := fun m' m ↦ by
        have h1 : fderiv ℝ C.e (C.e.symm y) (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) =
            EuclideanSpace.single m 1 := by
          simpa using congrArg (fun L ↦ L (EuclideanSpace.single m 1)) hid
        have h2 : fderiv ℝ C.e (C.e.symm y) (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) =
            ∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p •
              fderiv ℝ C.e (C.e.symm y) (EuclideanSpace.single p 1) := by
          conv_lhs => rw [basis_decomp_euc (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1))]
          rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _
        have hcoord := congr_fun (congr_arg WithLp.ofLp (h2.symm.trans h1)) m'
        change (∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p •
            fderiv ℝ C.e (C.e.symm y) (EuclideanSpace.single p 1)) m' =
            (EuclideanSpace.single m (1 : ℝ)) m' at hcoord
        rw [finset_sum_coord_eq, single_coord_id] at hcoord
        simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
        rw [← hcoord]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hJ_eq : chartJ C y m' p =
            (fderiv ℝ C.e (C.e.symm y) (EuclideanSpace.single p 1)) m' := by
          change (fderiv ℝ C.e (chartPsi C y) (EuclideanSpace.single p 1)) m' = _
          rw [chartPsi_eq_of_mem_closedBall C hy]
        rw [hJ_eq, mul_comm]
      have hξ_eq : ∀ m : Fin n, ξ m =
          ∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p * η p := fun m ↦ by
        simp_rw [hη_coord, Finset.mul_sum]; rw [Finset.sum_comm]
        have hinner : ∀ m' : Fin n,
            (∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p *
              (chartJ C y m' p * ξ m')) = (if m' = m then 1 else 0) * ξ m' := fun m' ↦ by
          rw [← hJK_id m' m, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        simp_rw [hinner]; rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hm'; simp [hm']
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hξ_eq]
      have hsum_le : ∑ m : Fin n,
          (∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p * η p) ^ 2 ≤
          (∑ m : Fin n, ∑ p : Fin n,
            ((fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p) ^ 2) *
            ∑ p : Fin n, (η p) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun m _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p ↦ (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p) (fun p ↦ η p)
      have hMK_y : ∑ m : Fin n, ∑ p : Fin n,
          ((fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p) ^ 2 ≤ cov.bndK ^ 2 := by
        have h1 := cov.chartK_norm_le k hk y hy
        rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      exact hsum_le.trans
        (mul_le_mul_of_nonneg_right hMK_y (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp only [Matrix.of_apply]
    rw [hq_eq]; constructor
    · have h1 := (hquad η).1
      have h2 : lam / cov.bndK ^ 2 * ‖ξ‖ ^ 2 ≤ lam * ‖η‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact h2.trans h1
    · exact (hquad η).2.trans (by
        calc Lam * ‖η‖ ^ 2 ≤ Lam * (cov.bndJ ^ 2 * ‖ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hη_le (hlam.le.trans hLam)
          _ = Lam * cov.bndJ ^ 2 * ‖ξ‖ ^ 2 := by ring)

/-- Boundary-chart forcing `ψ_k(y) * g(σ_k(y), t)` in `HolderSpace (1 / 2) (slab 0 τ) ℝ`. -/
def bdryChartForcing {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let ψC2 := pcLiftSpatialC2 hτ (cov.hsCutoff k hk) M_ψ hMψ
    ((cov.contDiff_hsCutoff k hk).of_le (by simp))
    (fun y ↦ abs_le.mpr ⟨by linarith [cov.hsCutoff_nonneg k hk y], cov.hsCutoff_le_one k hk y⟩)
    hD1 hD2 hH2
  (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
    (valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) ψC2)
    (HolderSpace.compLipschitzL (slabSpaceMap (cov.invMap k hk))
      (lipschitzWith_slabSpaceMap hinv_lip) g)

/-- Pointwise evaluation of `bdryChartForcing`. -/
@[simp, grind =]
theorem bdryChartForcing_apply {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    bdryChartForcing cov k hk hτ hinv_lip hMψ hD1 hD2 hH2 g p =
      cov.hsCutoff k hk p.1.space * g (slabSpaceMap (cov.invMap k hk) p) := by
  simp [bdryChartForcing]

/-- Boundary chart forcing `bdryChartForcing` vanishes at `t = 0` on `{y_last = 0}` when `g = 0`
on `frontier Q × {0}`. -/
theorem bdryChartForcing_vanishes_bdy_zero {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg0 : ∀ x ∈ frontier Q, g (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y (lastIdx hn) = 0) :
    bdryChartForcing cov k hk hτ hinv_lip hMψ hD1 hD2 hH2 g
      (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
  rw [bdryChartForcing_apply, space_slabMk, slabSpaceMap_slabMk]
  by_cases hψ : cov.hsCutoff k hk y = 0
  · rw [hψ, zero_mul]
  · have hyR := cov.mem_closedBall_of_hsCutoff_ne_zero k hk hψ
    have hfr : cov.invMap k hk y ∈ frontier Q := by
      rw [cov.invMap_eq k hk hyR]
      have hy' : y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := by
        have hidx : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
          Fin.ext (lastIdx_val hn).symm
        rwa [hidx]
      exact ((cov.chart k hk).symm_mem_frontier_iff y
        ((cov.chart k hk).closedBall_sub_ball le_rfl hyR)).mpr hy'
    rw [hg0 _ hfr, mul_zero]

/-- `HolderSpace (1 / 2)` norm bound `‖bdryChartForcing ... g‖ ≤ (1 + 2 * M_ψ) * K_inv * ‖g‖`. -/
theorem norm_bdryChartForcing_le {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hKinv : 1 ≤ K_inv)
    (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ1 : 1 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    ‖bdryChartForcing cov k hk hτ hinv_lip (by linarith only [hMψ1]) hD1 hD2 hH2 g‖ ≤
      (1 + 2 * M_ψ) * (K_inv : ℝ) * ‖g‖ := by
  dsimp only [bdryChartForcing]
  have hψ_le : ‖valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (pcLiftSpatialC2 hτ (cov.hsCutoff k hk) M_ψ (by linarith only [hMψ1])
        ((cov.contDiff_hsCutoff k hk).of_le (by simp))
        (fun y ↦ abs_le.mpr ⟨by linarith [cov.hsCutoff_nonneg k hk y], cov.hsCutoff_le_one k hk y⟩)
        hD1 hD2 hH2)‖ ≤ 1 + 2 * M_ψ := by
    have h1 := norm_valueHolderL_pcLiftSpatialC2_le (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num) hτ (cov.hsCutoff k hk) M_ψ (by linarith only [hMψ1])
      ((cov.contDiff_hsCutoff k hk).of_le (by simp))
      (fun y ↦ abs_le.mpr ⟨by linarith [cov.hsCutoff_nonneg k hk y], cov.hsCutoff_le_one k hk y⟩)
      hD1 hD2 hH2
    rwa [max_eq_right hMψ1] at h1
  have hg_le : ‖HolderSpace.compLipschitzL (slabSpaceMap (cov.invMap k hk))
      (lipschitzWith_slabSpaceMap hinv_lip) g‖ ≤ (K_inv : ℝ) * ‖g‖ := by
    have hL := HolderSpace.norm_compLipschitzL_le (α := (1 / 2 : ℝ≥0)) (Y := ℝ)
      (lipschitzWith_slabSpaceMap (a := (0 : ℝ)) (b := τ) hinv_lip)
    have hK_r : max (1 : ℝ) (((max K_inv 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ)) ≤ (K_inv : ℝ) := by
      have hK1 : (1 : ℝ) ≤ (K_inv : ℝ) := by exact_mod_cast hKinv
      rw [max_eq_left hKinv]
      refine max_le hK1 ?_
      exact (Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)).trans_eq (Real.rpow_one _)
    calc ‖HolderSpace.compLipschitzL (slabSpaceMap (cov.invMap k hk))
            (lipschitzWith_slabSpaceMap hinv_lip) g‖
        ≤ max (1 : ℝ) (((max K_inv 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ)) * ‖g‖ :=
          (HolderSpace.compLipschitzL _ _).le_of_opNorm_le hL g
      _ ≤ (K_inv : ℝ) * ‖g‖ := mul_le_mul_of_nonneg_right hK_r (norm_nonneg g)
  have hmul := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le
    (valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (pcLiftSpatialC2 hτ (cov.hsCutoff k hk) M_ψ (by linarith only [hMψ1])
        ((cov.contDiff_hsCutoff k hk).of_le (by simp))
        (fun y ↦ abs_le.mpr ⟨by linarith [cov.hsCutoff_nonneg k hk y], cov.hsCutoff_le_one k hk y⟩)
        hD1 hD2 hH2))
    (HolderSpace.compLipschitzL (slabSpaceMap (cov.invMap k hk))
      (lipschitzWith_slabSpaceMap hinv_lip) g)
  have hnm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by
      rw [one_mul]; exact (norm_mul_le a b)
  calc ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ _ _‖
      ≤ 1 * (1 + 2 * M_ψ) * ((K_inv : ℝ) * ‖g‖) :=
        hmul.trans (mul_le_mul (mul_le_mul hnm hψ_le (norm_nonneg _) zero_le_one) hg_le
          (norm_nonneg _) (by positivity))
    _ = (1 + 2 * M_ψ) * (K_inv : ℝ) * ‖g‖ := by ring

/-- Pullback consistency `bdryChartForcing ... g (cov.fwdMap k hk x, t) = g (x, t)` on
`ball k (2 * cov.rad k)`. -/
theorem bdryChartForcing_eq_on_ball {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball k (2 * cov.rad k)) (t : Icc (0 : ℝ) τ) :
    bdryChartForcing cov k hk hτ hinv_lip hMψ hD1 hD2 hH2 g
        (slabMk (cov.fwdMap k hk x) t) =
      g (slabMk x t) := by
  rw [bdryChartForcing_apply, space_slabMk, slabSpaceMap_slabMk]
  have hx2 : x ∈ closedBall k (2 * cov.rad k) := ball_subset_closedBall hx
  have hx4 : x ∈ ball k (4 * cov.rad k) :=
    ball_subset_ball (by linarith [cov.rad_pos k hk]) hx
  have hfwd : cov.fwdMap k hk x = (cov.chart k hk).e x := cov.fwdMap_eq k hk hx2
  have hhalf : (cov.chart k hk).e x ∈ ball (0 : EuclideanSpace ℝ (Fin n))
      ((cov.chart k hk).R / 2) := cov.ball4_maps_halfR k hk hx4
  have hψ1 : cov.hsCutoff k hk (cov.fwdMap k hk x) = 1 := by
    rw [hfwd]; exact cov.hsCutoff_eq_one k hk (ball_subset_closedBall hhalf)
  have hinv_x : cov.invMap k hk (cov.fwdMap k hk x) = x := by
    have hmemR :
        (cov.chart k hk).e x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R :=
      closedBall_subset_closedBall (by linarith [(cov.chart k hk).hR])
        (ball_subset_closedBall hhalf)
    rw [hfwd, cov.invMap_eq k hk hmemR]
    exact (cov.chart k hk).e.left_inv (cov.ball4_sub_source k hk hx4)
  rw [hψ1, one_mul, hinv_x]

/-- Uniform `k`-independent pullback and chart-derivative constants across `cov.idx`. -/
theorem exists_cover_pullback_bounds {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) :
    ∃ C_pb K_fwd K_inv M_ψ : ℝ, 1 ≤ C_pb ∧ 1 ≤ K_fwd ∧ 1 ≤ K_inv ∧ 1 ≤ M_ψ ∧
      (∀ k (hk : k ∈ cov.idx),
        (∀ {τ : ℝ} (hτ : 0 < τ) (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
            (EuclideanSpace ℝ (Fin n)) ℝ hτ),
          ‖compSmoothC2 (by norm_num) (by norm_num) (cov.fwdMap k hk)
            (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ v‖ ≤ C_pb * ‖v‖) ∧
        (∀ x, ‖fderiv ℝ (cov.fwdMap k hk) x‖ ≤ K_fwd) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) x‖ ≤ K_fwd) ∧
        (∀ a b, ‖fderiv ℝ (cov.fwdMap k hk) a - fderiv ℝ (cov.fwdMap k hk) b‖ ≤
          K_fwd * ‖a - b‖) ∧
        (∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) a -
          fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) b‖ ≤ K_fwd * ‖a - b‖) ∧
        (∀ y₁ y₂, ‖cov.invMap k hk y₁ - cov.invMap k hk y₂‖ ≤ K_inv * ‖y₁ - y₂‖) ∧
        (∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ M_ψ) ∧
        (∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ M_ψ) ∧
        (∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
          fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤
          M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))) := by
  classical
  have hα₀ : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have h_k : ∀ k (hk : k ∈ cov.idx), ∃ c_pb k_fwd k_inv m_ψ : ℝ,
      1 ≤ c_pb ∧ 1 ≤ k_fwd ∧ 1 ≤ k_inv ∧ 1 ≤ m_ψ ∧
      (∀ {τ : ℝ} (hτ : 0 < τ) (v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
          (EuclideanSpace ℝ (Fin n)) ℝ hτ),
        ‖compSmoothC2 hα₀ hα₁ (cov.fwdMap k hk)
          (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk) hτ v‖ ≤ c_pb * ‖v‖) ∧
      (∀ x, ‖fderiv ℝ (cov.fwdMap k hk) x‖ ≤ k_fwd) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) x‖ ≤ k_fwd) ∧
      (∀ a b, ‖fderiv ℝ (cov.fwdMap k hk) a - fderiv ℝ (cov.fwdMap k hk) b‖ ≤
        k_fwd * ‖a - b‖) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) a -
        fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) b‖ ≤ k_fwd * ‖a - b‖) ∧
      (∀ y₁ y₂, ‖cov.invMap k hk y₁ - cov.invMap k hk y₂‖ ≤ k_inv * ‖y₁ - y₂‖) ∧
      (∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ m_ψ) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ m_ψ) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
        fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤
        m_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ)) := fun k hk ↦ by
    obtain ⟨c_pb, hc_pos, hc⟩ := exists_norm_compSmoothC2_le hα₀ hα₁
      (cov.fwdMap k hk) (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk)
    obtain ⟨K₁, K₂, hK1, hK2, hD1, hD2, hD3, _⟩ := exists_compactSupport_deriv_bounds
      (cov.fwdMap k hk) (cov.contDiff_fwdMap k hk) (cov.hasCompactSupport_fwdMap k hk)
    obtain ⟨L₁, _, hL1, _, _, _, _, hLlip⟩ := exists_compactSupport_deriv_bounds
      (cov.invMap k hk) (cov.contDiff_invMap k hk) (cov.hasCompactSupport_invMap k hk)
    have hψcd := cov.contDiff_hsCutoff k hk
    have hψcs := cov.hasCompactSupport_hsCutoff k hk
    obtain ⟨B₁, hB1⟩ := (hψcd.fderiv_right (m := ∞)
      (by simp)).continuous.bounded_above_of_compact_support (hψcs.fderiv ℝ)
    obtain ⟨B₂, hB2⟩ := ((hψcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)).continuous.bounded_above_of_compact_support ((hψcs.fderiv ℝ).fderiv ℝ)
    obtain ⟨B₃, hB3⟩ := ((hψcd.of_le (by simp) : ContDiff ℝ (3 : ℕ) _).continuous_iteratedFDeriv
      le_rfl).bounded_above_of_compact_support (hψcs.iteratedFDeriv 3)
    let k_fwd := max K₁ K₂
    let P₂ := max (max B₁ B₂) B₃
    let m_ψ := 2 * max 1 P₂
    have hD1_lip : ∀ a b, ‖fderiv ℝ (cov.fwdMap k hk) a - fderiv ℝ (cov.fwdMap k hk) b‖ ≤
        k_fwd * ‖a - b‖ := fun a b ↦
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ ((cov.contDiff_fwdMap k hk).fderiv_right (m := ∞)
          (by simp)).differentiable (by simp) x)
        (fun x _ ↦ (hD2 x).trans (le_max_right K₁ K₂)) (mem_univ b) (mem_univ a))
    have hD2_lip : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) a -
        fderiv ℝ (fderiv ℝ (cov.fwdMap k hk)) b‖ ≤ k_fwd * ‖a - b‖ := fun a b ↦
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (((cov.contDiff_fwdMap k hk).fderiv_right (m := ∞) (by simp)).fderiv_right
          (m := ∞) (by simp)).differentiable (by simp) x)
        (fun x _ ↦ (hD3 x).trans (le_max_right K₁ K₂)) (mem_univ b) (mem_univ a))
    have hPD1 : ∀ y, ‖fderiv ℝ (cov.hsCutoff k hk) y‖ ≤ P₂ := fun y ↦
      (hB1 y).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hPD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) y‖ ≤ P₂ := fun y ↦
      (hB2 y).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hP2_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
        fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤
        m_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ) := fun a b ↦ by
      have hsup : ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
          fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤ 2 * max 1 P₂ :=
        (norm_sub_le _ _).trans (by
          linarith [(hPD2 a).trans (le_max_right 1 P₂), (hPD2 b).trans (le_max_right 1 P₂)])
      have hlip : ‖fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a -
          fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b‖ ≤ max 1 P₂ * (1 : ℝ)⁻¹ * ‖a - b‖ := by
        rw [inv_one, mul_one]
        have hmv : ‖iteratedFDeriv ℝ 2 (cov.hsCutoff k hk) a -
            iteratedFDeriv ℝ 2 (cov.hsCutoff k hk) b‖ ≤ max 1 P₂ * ‖a - b‖ := by
          refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun x _ ↦ (hψcd.of_le (by simp) : ContDiff ℝ 3 _).differentiable_iteratedFDeriv
              (by norm_num) x)
            (fun x _ ↦ ?_) (mem_univ b) (mem_univ a)
          rw [norm_fderiv_iteratedFDeriv]
          exact (hB3 x).trans ((le_max_right _ _).trans (le_max_right 1 P₂))
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg u)) fun v ↦ ?_
        simp only [_root_.sub_apply]
        have heq_ab : fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) a u v -
            fderiv ℝ (fderiv ℝ (cov.hsCutoff k hk)) b u v =
            (iteratedFDeriv ℝ 2 (cov.hsCutoff k hk) a -
              iteratedFDeriv ℝ 2 (cov.hsCutoff k hk) b) ![u, v] := by
          simp [_root_.iteratedFDeriv_two_apply]
        rw [heq_ab]
        have hle := ((iteratedFDeriv ℝ 2 (cov.hsCutoff k hk) a -
          iteratedFDeriv ℝ 2 (cov.hsCutoff k hk) b).le_opNorm ![u, v]).trans
          (mul_le_mul_of_nonneg_right hmv (by positivity))
        have hprod : ∏ i : Fin 2, ‖![u, v] i‖ = ‖u‖ * ‖v‖ := by
          simp [Fin.prod_univ_two]
        rw [hprod] at hle
        exact hle.trans_eq (by ring)
      simpa using pcRpowInterpBound (by norm_num : (0 : ℝ) < (1 / 2 : ℝ≥0))
        (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) ≤ 1) one_pos (by positivity) (norm_nonneg (a - b))
        hlip hsup
    refine ⟨max 1 c_pb, k_fwd, L₁, m_ψ, le_max_left _ _, le_trans hK1 (le_max_left _ _),
      hL1, by dsimp [m_ψ]; linarith [le_max_left (1 : ℝ) P₂],
      fun {τ} hτ v ↦
        (hc hτ v).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)),
      fun x ↦ (hD1 x).trans (le_max_left _ _), fun x ↦ (hD2 x).trans (le_max_right _ _),
      hD1_lip, hD2_lip, hLlip,
      fun y ↦ (hPD1 y).trans (by
        dsimp [m_ψ]; linarith [le_max_left (1 : ℝ) P₂, le_max_right (1 : ℝ) P₂]),
      fun y ↦ (hPD2 y).trans (by
        dsimp [m_ψ]; linarith [le_max_left (1 : ℝ) P₂, le_max_right (1 : ℝ) P₂]),
      hP2_hold⟩
  choose c_pb k_fwd k_inv m_ψ hc1 hk1 hl1 hm1 hspec using h_k
  let C_pb : ℝ := if hne : cov.idx.Nonempty then
    cov.idx.sup' hne fun k ↦ if hk : k ∈ cov.idx then c_pb k hk else 1 else 1
  let K_fwd : ℝ := if hne : cov.idx.Nonempty then
    cov.idx.sup' hne fun k ↦ if hk : k ∈ cov.idx then k_fwd k hk else 1 else 1
  let K_inv : ℝ := if hne : cov.idx.Nonempty then
    cov.idx.sup' hne fun k ↦ if hk : k ∈ cov.idx then k_inv k hk else 1 else 1
  let M_ψ : ℝ := if hne : cov.idx.Nonempty then
    cov.idx.sup' hne fun k ↦ if hk : k ∈ cov.idx then m_ψ k hk else 1 else 1
  have hle_C : ∀ k (hk : k ∈ cov.idx), c_pb k hk ≤ C_pb := fun k hk ↦ by
    dsimp only [C_pb]; simp only [show cov.idx.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
    simpa only [hk, ↓reduceDIte] using Finset.le_sup'
      (fun k' ↦ if hk' : k' ∈ cov.idx then c_pb k' hk' else 1) hk
  have hle_Kf : ∀ k (hk : k ∈ cov.idx), k_fwd k hk ≤ K_fwd := fun k hk ↦ by
    dsimp only [K_fwd]; simp only [show cov.idx.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
    simpa only [hk, ↓reduceDIte] using Finset.le_sup'
      (fun k' ↦ if hk' : k' ∈ cov.idx then k_fwd k' hk' else 1) hk
  have hle_Ki : ∀ k (hk : k ∈ cov.idx), k_inv k hk ≤ K_inv := fun k hk ↦ by
    dsimp only [K_inv]; simp only [show cov.idx.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
    simpa only [hk, ↓reduceDIte] using Finset.le_sup'
      (fun k' ↦ if hk' : k' ∈ cov.idx then k_inv k' hk' else 1) hk
  have hle_M : ∀ k (hk : k ∈ cov.idx), m_ψ k hk ≤ M_ψ := fun k hk ↦ by
    dsimp only [M_ψ]; simp only [show cov.idx.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
    simpa only [hk, ↓reduceDIte] using Finset.le_sup'
      (fun k' ↦ if hk' : k' ∈ cov.idx then m_ψ k' hk' else 1) hk
  have hC1 : 1 ≤ C_pb := by
    by_cases hne : cov.idx.Nonempty
    · obtain ⟨k, hk⟩ := hne; exact (hc1 k hk).trans (hle_C k hk)
    · simp [C_pb, hne]
  have hKf1 : 1 ≤ K_fwd := by
    by_cases hne : cov.idx.Nonempty
    · obtain ⟨k, hk⟩ := hne; exact (hk1 k hk).trans (hle_Kf k hk)
    · simp [K_fwd, hne]
  have hKi1 : 1 ≤ K_inv := by
    by_cases hne : cov.idx.Nonempty
    · obtain ⟨k, hk⟩ := hne; exact (hl1 k hk).trans (hle_Ki k hk)
    · simp [K_inv, hne]
  have hM1 : 1 ≤ M_ψ := by
    by_cases hne : cov.idx.Nonempty
    · obtain ⟨k, hk⟩ := hne; exact (hm1 k hk).trans (hle_M k hk)
    · simp [M_ψ, hne]
  refine ⟨C_pb, K_fwd, K_inv, M_ψ, hC1, hKf1, hKi1, hM1, fun k hk ↦ ?_⟩
  have hs := hspec k hk
  refine ⟨fun {τ} hτ v ↦ ?_,
    fun x ↦ (hs.2.1 x).trans (hle_Kf k hk), fun x ↦ (hs.2.2.1 x).trans (hle_Kf k hk),
    fun a b ↦ (hs.2.2.2.1 a b).trans (mul_le_mul_of_nonneg_right (hle_Kf k hk) (norm_nonneg _)),
    fun a b ↦ (hs.2.2.2.2.1 a b).trans (mul_le_mul_of_nonneg_right (hle_Kf k hk) (norm_nonneg _)),
    fun y₁ y₂ ↦
      (hs.2.2.2.2.2.1 y₁ y₂).trans (mul_le_mul_of_nonneg_right (hle_Ki k hk) (norm_nonneg _)),
    fun y ↦ (hs.2.2.2.2.2.2.1 y).trans (hle_M k hk),
    fun y ↦ (hs.2.2.2.2.2.2.2.1 y).trans (hle_M k hk),
    fun a b ↦ (hs.2.2.2.2.2.2.2.2 a b).trans
      (mul_le_mul_of_nonneg_right (hle_M k hk) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have h1 := hs.1 hτ v
  convert h1.trans (mul_le_mul_of_nonneg_right (hle_C k hk) (norm_nonneg v))

end ChartFrozenAndPullback

end TauCeti.PDE

end
