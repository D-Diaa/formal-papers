module

public import PaperLib.Analysis.Holder.DomainCkSpaces
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Fourth-Order Parabolic Hölder Banach Spaces

Canonical fourth-order parabolic Hölder Banach spaces on space-time cylinders `[0, T] × closure U`:

* Fourth-order parabolic multi-order index sets (`ParabolicHolder.parabolicOrder4Pairs`,
  `ParabolicHolder.parabolicTopPairs`, `ParabolicHolder.parabolicTimeHolderPairs`) and temporal
  Hölder exponents (`ParabolicHolder.parabolicTimeExponent`).
* Fourth-order parabolic Hölder Banach spaces `C^{m, [m/4]^-, γ}([0, T] × closure U; F)`
  (`ParabolicHolder.ParabolicOrder4Space`) with derivative-field projections, spatial and temporal
  Hölder projections, point evaluation, spatial `C^m` and `C^{m,γ}` time-slice operators,
  time-differentiation `∂_t`, and constant-function elements.

All results are proved under standard Lean axioms.

## Main declarations

* `ParabolicHolder.parabolicOrder4Pairs`, `ParabolicHolder.parabolicTopPairs`,
  `ParabolicHolder.parabolicTimeHolderPairs`, `ParabolicHolder.parabolicTimeExponent`,
  `ParabolicHolder.parabolicTimeExponent_shift`: fourth-order parabolic multi-order index sets and
  temporal Hölder exponents.
* `ParabolicHolder.ParabolicOrder4Space`: fourth-order parabolic Hölder Banach space with
  `instNormedAddCommGroup`, `instNormedSpace`, `instCompleteSpace`, `field`, `spatialHolder`,
  `timeHolder`, `norm_eq`, `eval`, `evalCLM`, `const`, `timeSliceCkCLM`, `timeSliceCLM`,
  `timeDerivCLM`, and `hasDerivAt_of_eq_eval`.
-/

public section

noncomputable section

open scoped NNReal Topology BoundedContinuousFunction

namespace ParabolicHolder

/-! ## Section 1: Fourth-Order Parabolic Multi-Order Index Sets -/

section ParabolicOrder4

/-- Multi-order pairs `(l, j)` with parabolic order `4 * l + j ≤ m`. -/
def parabolicOrder4Pairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦ 4 * p.1 + p.2 ≤ m

theorem parabolicOrder4Pairs_def (m : ℕ) :
    parabolicOrder4Pairs m =
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦ 4 * p.1 + p.2 ≤ m := by rfl

@[simp]
theorem mem_parabolicOrder4Pairs_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ parabolicOrder4Pairs m ↔ 4 * p.1 + p.2 ≤ m := by
  simp only [parabolicOrder4Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

/-- Top-order parabolic pairs `(l, j)` with `4 * l + j = m`. -/
def parabolicTopPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (parabolicOrder4Pairs m).filter fun p ↦ 4 * p.1 + p.2 = m

theorem parabolicTopPairs_def (m : ℕ) :
    parabolicTopPairs m = (parabolicOrder4Pairs m).filter fun p ↦ 4 * p.1 + p.2 = m := by rfl

@[simp]
theorem mem_parabolicTopPairs_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ parabolicTopPairs m ↔ 4 * p.1 + p.2 = m := by
  simp only [parabolicTopPairs, Finset.mem_filter, mem_parabolicOrder4Pairs_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- Parabolic pairs `(l, j)` carrying a temporal Hölder seminorm: `m - 4 < 4 * l + j ≤ m`,
written without `ℕ`-subtraction as `4 * l + j ≤ m ∧ m < 4 * l + j + 4`. -/
def parabolicTimeHolderPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (parabolicOrder4Pairs m).filter fun p ↦ m < 4 * p.1 + p.2 + 4

theorem parabolicTimeHolderPairs_def (m : ℕ) :
    parabolicTimeHolderPairs m =
      (parabolicOrder4Pairs m).filter fun p ↦ m < 4 * p.1 + p.2 + 4 := by rfl

@[simp]
theorem mem_parabolicTimeHolderPairs_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ parabolicTimeHolderPairs m ↔ 4 * p.1 + p.2 ≤ m ∧ m < 4 * p.1 + p.2 + 4 := by
  simp [parabolicTimeHolderPairs]

/-- Temporal Hölder exponent `((m - (4 * l + j)) + γ) / 4` attached to `(l, j)`. -/
def parabolicTimeExponent (m : ℕ) (γ : ℝ≥0) (l j : ℕ) : ℝ≥0 :=
  ((m - (4 * l + j) : ℕ) + γ) / 4

theorem parabolicTimeExponent_def (m : ℕ) (γ : ℝ≥0) (l j : ℕ) :
    parabolicTimeExponent m γ l j = ((m - (4 * l + j) : ℕ) + γ) / 4 := by rfl

theorem parabolicTimeExponent_shift {m : ℕ} (hm : 4 ≤ m) (γ : ℝ≥0) (l j : ℕ) :
    parabolicTimeExponent (m - 4) γ l j = parabolicTimeExponent m γ (l + 1) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [parabolicTimeExponent]
  have hnat : k + 4 - 4 - (4 * l + j) = k + 4 - (4 * (l + 1) + j) := by omega
  rw [hnat]

/-! ## Section 2: Fourth-Order Parabolic Hölder Banach Space `ParabolicOrder4Space` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local `NormedAddCommGroup` instance on bounded continuous cylinder derivative fields. -/
local instance instNormedAddCommGroupParabolicCylinderBCF
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (U : TopologicalSpace.Opens E) (j : ℕ) :
    NormedAddCommGroup ((Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×j]→L[ℝ] F)) :=
  inferInstance

/-- Local `NormedSpace ℝ` instance on bounded continuous derivative fields over the cylinder. -/
local instance instNormedSpaceParabolicCylinderBCF
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (U : TopologicalSpace.Opens E) (j : ℕ) :
    NormedSpace ℝ ((Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×j]→L[ℝ] F)) :=
  inferInstance

/-- Local `NormedAddCommGroup` instance on bounded continuous spatial derivative fields. -/
local instance instNormedAddCommGroupParabolicSpatialBCF
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens E) (j : ℕ) :
    NormedAddCommGroup (closure (U : Set E) →ᵇ (E [×j]→L[ℝ] F)) :=
  inferInstance

/-- Local `NormedSpace ℝ` instance on bounded continuous spatial derivative fields. -/
local instance instNormedSpaceParabolicSpatialBCF
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens E) (j : ℕ) :
    NormedSpace ℝ (closure (U : Set E) →ᵇ (E [×j]→L[ℝ] F)) :=
  inferInstance

/-- Local `NormedAddCommGroup` instance on bounded continuous temporal derivative fields. -/
local instance instNormedAddCommGroupParabolicTimeBCF
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (j : ℕ) :
    NormedAddCommGroup (Set.Icc (0 : ℝ) T →ᵇ (E [×j]→L[ℝ] F)) :=
  inferInstance

/-- Local `NormedSpace ℝ` instance on bounded continuous temporal derivative fields. -/
local instance instNormedSpaceParabolicTimeBCF
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (j : ℕ) :
    NormedSpace ℝ (Set.Icc (0 : ℝ) T →ᵇ (E [×j]→L[ℝ] F)) :=
  inferInstance

/-- Local `NormedAddCommGroup` instance on spatial Hölder components of parabolic jets. -/
local instance instNormedAddCommGroupParabolicSpatialHolder
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E) (j : ℕ) :
    NormedAddCommGroup
      (TauCeti.HolderSpace γ (closure (U : Set E)) (Set.Icc (0 : ℝ) T →ᵇ (E [×j]→L[ℝ] F))) :=
  inferInstance

/-- Local `NormedSpace ℝ` instance on spatial Hölder components of parabolic jets. -/
local instance instNormedSpaceParabolicSpatialHolder
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E) (j : ℕ) :
    NormedSpace ℝ
      (TauCeti.HolderSpace γ (closure (U : Set E)) (Set.Icc (0 : ℝ) T →ᵇ (E [×j]→L[ℝ] F))) :=
  inferInstance

/-- Local `NormedAddCommGroup` instance on temporal Hölder components of parabolic jets. -/
local instance instNormedAddCommGroupParabolicTimeHolder
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E) (j : ℕ) :
    NormedAddCommGroup
      (TauCeti.HolderSpace α (Set.Icc (0 : ℝ) T) (closure (U : Set E) →ᵇ (E [×j]→L[ℝ] F))) :=
  inferInstance

/-- Local `NormedSpace ℝ` instance on temporal Hölder components of parabolic jets. -/
local instance instNormedSpaceParabolicTimeHolder
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E) (j : ℕ) :
    NormedSpace ℝ
      (TauCeti.HolderSpace α (Set.Icc (0 : ℝ) T) (closure (U : Set E) →ᵇ (E [×j]→L[ℝ] F))) :=
  inferInstance

/-- Spatial slice extension by `0` outside `closure U`. -/
private def spatialExtend {T : ℝ} {U : TopologicalSpace.Opens E} {G : Type*} [NormedAddCommGroup G]
    (g : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G) (t : Set.Icc (0 : ℝ) T) (y : E) : G := by
  classical
  exact if hy : y ∈ closure (U : Set E) then g (t, ⟨y, hy⟩) else 0

/-- Temporal slice extension by `0` outside `Set.Icc 0 T`. -/
private def timeExtend {T : ℝ} {U : TopologicalSpace.Opens E} {G : Type*} [NormedAddCommGroup G]
    (g : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G) (x : closure (U : Set E)) (s : ℝ) : G := by
  classical
  exact if hs : s ∈ Set.Icc (0 : ℝ) T then g (⟨s, hs⟩, x) else 0

omit [NormedSpace ℝ E] in
private theorem spatialExtend_of_mem {T : ℝ} {U : TopologicalSpace.Opens E} {G : Type*}
    [NormedAddCommGroup G] (g : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G)
    (t : Set.Icc (0 : ℝ) T) {y : E} (hy : y ∈ closure (U : Set E)) :
    spatialExtend g t y = g (t, ⟨y, hy⟩) := by
  classical
  simp [spatialExtend, hy]

omit [NormedSpace ℝ E] in
private theorem timeExtend_of_mem {T : ℝ} {U : TopologicalSpace.Opens E} {G : Type*}
    [NormedAddCommGroup G] (g : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G)
    (x : closure (U : Set E)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    timeExtend g x s = g (⟨s, hs⟩, x) := by
  classical
  simp [timeExtend, hs]

private def spatialSliceBCF {T : ℝ} {U : TopologicalSpace.Opens E} {G : Type*}
    [NormedAddCommGroup G] (g : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G)
    (t : Set.Icc (0 : ℝ) T) : closure (U : Set E) →ᵇ G :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ g (t, x), g.continuous.comp (continuous_const.prodMk continuous_id)⟩
    (2 * ‖g‖) (fun x y ↦ by
      calc dist (g (t, x)) (g (t, y))
          ≤ ‖g (t, x)‖ + ‖g (t, y)‖ := dist_le_norm_add_norm _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm (t, x)) (g.norm_coe_le_norm (t, y))
        _ = 2 * ‖g‖ := (two_mul ‖g‖).symm)

omit [NormedSpace ℝ E] in
private theorem spatialExtend_eventuallyEq_ckExtendZero {T : ℝ} {U : TopologicalSpace.Opens E}
    {G : Type*} [NormedAddCommGroup G] (g : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G)
    (t : Set.Icc (0 : ℝ) T) {x : E} (hx : x ∈ (U : Set E)) :
    spatialExtend g t =ᶠ[nhds x] PaperLib.PDE.ckExtendZero U (spatialSliceBCF g t) := by
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  have hcl : y ∈ closure (U : Set E) := subset_closure hy
  rw [PaperLib.PDE.ckExtendZero_of_mem U _ hcl, spatialExtend_of_mem g t hcl]
  rfl

/-- Helper: uniform convergence of `C^1` jets on an open set `U` preserves `HasFDerivAt`. -/
private theorem hasFDerivAt_of_tendsto_bcf_parabolic {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {U : TopologicalSpace.Opens E}
    (L : H ≃ₗᵢ[ℝ] (E →L[ℝ] G))
    {fSeq : ℕ → closure (U : Set E) →ᵇ G} {f : closure (U : Set E) →ᵇ G}
    {dSeq : ℕ → closure (U : Set E) →ᵇ H} {d : closure (U : Set E) →ᵇ H}
    (hf : Filter.Tendsto fSeq Filter.atTop (nhds f))
    (hd : Filter.Tendsto dSeq Filter.atTop (nhds d))
    (hderiv : ∀ n, ∀ x (hx : x ∈ (U : Set E)),
      HasFDerivAt (PaperLib.PDE.ckExtendZero U (fSeq n))
        (L (dSeq n ⟨x, subset_closure hx⟩)) x)
    {x : E} (hx : x ∈ (U : Set E)) :
    HasFDerivAt (PaperLib.PDE.ckExtendZero U f) (L (d ⟨x, subset_closure hx⟩)) x := by
  have hUnif : TendstoUniformlyOn
      (fun n y ↦ L (PaperLib.PDE.ckExtendZero U (dSeq n) y))
      (fun y ↦ L (PaperLib.PDE.ckExtendZero U d y)) Filter.atTop (U : Set E) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn y hy ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, L.norm_map,
      PaperLib.PDE.ckExtendZero_of_mem U d (subset_closure hy),
      PaperLib.PDE.ckExtendZero_of_mem U (dSeq n) (subset_closure hy), ← dist_eq_norm, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (hN n hn)
  have hPt : ∀ y ∈ (U : Set E), Filter.Tendsto (fun n ↦ PaperLib.PDE.ckExtendZero U (fSeq n) y)
      Filter.atTop (nhds (PaperLib.PDE.ckExtendZero U f y)) := by
    intro y hy
    simp_rw [PaperLib.PDE.ckExtendZero_of_mem U _ (subset_closure hy)]
    exact (BoundedContinuousFunction.evalCLM ℝ ⟨y, subset_closure hy⟩).continuous.tendsto f
      |>.comp hf
  have hStep : ∀ n, ∀ y ∈ (U : Set E),
      HasFDerivAt (PaperLib.PDE.ckExtendZero U (fSeq n))
        (L (PaperLib.PDE.ckExtendZero U (dSeq n) y)) y := by
    intro n y hy
    rw [PaperLib.PDE.ckExtendZero_of_mem U (dSeq n) (subset_closure hy)]
    exact hderiv n y hy
  have hres := hasFDerivAt_of_tendstoUniformlyOn U.isOpen hUnif hStep hPt hx
  rwa [PaperLib.PDE.ckExtendZero_of_mem U d (subset_closure hx)] at hres

omit [NormedSpace ℝ E] in
private theorem hasDerivAt_of_tendsto_bcf_time {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {T : ℝ} {U : TopologicalSpace.Opens E}
    {fSeq : ℕ → (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G}
    {f : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G}
    {dSeq : ℕ → (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G}
    {d : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ G}
    (hf : Filter.Tendsto fSeq Filter.atTop (nhds f))
    (hd : Filter.Tendsto dSeq Filter.atTop (nhds d))
    (x : closure (U : Set E))
    (hderiv : ∀ n, ∀ s (hs : s ∈ Set.Ioo (0 : ℝ) T),
      HasDerivAt (timeExtend (fSeq n) x) (dSeq n (⟨s, Set.Ioo_subset_Icc_self hs⟩, x)) s)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (timeExtend f x) (d (⟨t, Set.Ioo_subset_Icc_self ht⟩, x)) t := by
  have hUnif : TendstoUniformlyOn
      (fun n s ↦ timeExtend (dSeq n) x s)
      (fun s ↦ timeExtend d x s) Filter.atTop (Set.Ioo (0 : ℝ) T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn s hs ↦ ?_⟩
    have hsI : s ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hs
    rw [timeExtend_of_mem _ x hsI, timeExtend_of_mem _ x hsI, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (⟨s, hsI⟩, x)).trans_lt (hN n hn)
  have hPt : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      Filter.Tendsto (fun n ↦ timeExtend (fSeq n) x s)
        Filter.atTop (nhds (timeExtend f x s)) := by
    intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hs
    simp_rw [timeExtend_of_mem _ x hsI]
    exact ((BoundedContinuousFunction.evalCLM ℝ (⟨s, hsI⟩, x)).continuous.tendsto f).comp hf
  have hStep : ∀ n, ∀ s ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (timeExtend (fSeq n) x) (timeExtend (dSeq n) x s) s := by
    intro n s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hs
    rw [timeExtend_of_mem _ x hsI]
    exact hderiv n s hs
  have hres := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hUnif
    (Filter.Eventually.of_forall hStep) hPt ht
  have htI : t ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self ht
  rwa [timeExtend_of_mem _ x htI] at hres

/-- Fourth-order parabolic Hölder Banach space `C^{m, [m/4]^-, γ}([0, T] × closure U; F)`. -/
@[expose] def ParabolicOrder4Space (m : ℕ) (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  let spatialExt {j : ℕ} (g : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×j]→L[ℝ] F))
      (t : Set.Icc (0 : ℝ) T) (y : E) : E [×j]→L[ℝ] F := by
    classical
    exact if hy : y ∈ closure (U : Set E) then g (t, ⟨y, hy⟩) else 0
  let timeExt {j : ℕ} (g : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×j]→L[ℝ] F))
      (x : closure (U : Set E)) (s : ℝ) : E [×j]→L[ℝ] F := by
    classical
    exact if hs : s ∈ Set.Icc (0 : ℝ) T then g (⟨s, hs⟩, x) else 0
  let sub : Submodule ℝ
      (WithLp 1
        ((PiLp 1 fun p : parabolicOrder4Pairs m ↦
            (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×p.1.2]→L[ℝ] F)) ×
          WithLp 1
            ((PiLp 1 fun p : parabolicTopPairs m ↦
                TauCeti.HolderSpace γ (closure (U : Set E))
                  (Set.Icc (0 : ℝ) T →ᵇ (E [×p.1.2]→L[ℝ] F))) ×
              (PiLp 1 fun p : parabolicTimeHolderPairs m ↦
                TauCeti.HolderSpace (parabolicTimeExponent m γ p.1.1 p.1.2) (Set.Icc (0 : ℝ) T)
                  (closure (U : Set E) →ᵇ (E [×p.1.2]→L[ℝ] F)))))) :=
    { carrier := {u |
        (∀ (p : parabolicTopPairs m) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)),
          (u.ofLp.2.ofLp.1.ofLp p x) t =
            u.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩
              (t, x)) ∧
        (∀ (p : parabolicTimeHolderPairs m) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)),
          (u.ofLp.2.ofLp.2.ofLp p t) x =
            u.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
              (t, x)) ∧
        (∀ (l j : ℕ) (h1 : 4 * l + (j + 1) ≤ m) (t : Set.Icc (0 : ℝ) T) (x : E)
            (hx : x ∈ (U : Set E)),
          HasFDerivAt
            (spatialExt (u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) t)
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
              (u.ofLp.1.ofLp ⟨(l, j + 1), mem_parabolicOrder4Pairs_iff.mpr h1⟩
                (t, ⟨x, subset_closure hx⟩))) x) ∧
        (∀ (l j : ℕ) (h1 : 4 * (l + 1) + j ≤ m) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T)
            (x : closure (U : Set E)),
          HasDerivAt
            (timeExt (u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) x)
            (u.ofLp.1.ofLp ⟨(l + 1, j), mem_parabolicOrder4Pairs_iff.mpr h1⟩
              (⟨t, Set.Ioo_subset_Icc_self ht⟩, x)) t)}
      zero_mem' := by
        refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun l j _ t x _ ↦ ?_,
          fun l j _ t _ x ↦ ?_⟩
        · have : spatialExt
              (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×j]→L[ℝ] F)) t =
              fun _ ↦ 0 := by
            ext1 y; classical simp [spatialExt]
          simp [this, hasFDerivAt_const]
        · have : timeExt
              (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×j]→L[ℝ] F)) x =
              fun _ ↦ 0 := by
            ext1 s; classical simp [timeExt]
          simp [this, hasDerivAt_const]
      add_mem' := fun {u v} hu hv ↦ by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        refine ⟨fun p t x ↦ ?_, fun p t x ↦ ?_, fun l j h1 t x hx ↦ ?_,
          fun l j h1 t ht x ↦ ?_⟩
        · change (u.ofLp.2.ofLp.1.ofLp p x) t + (v.ofLp.2.ofLp.1.ofLp p x) t =
            u.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩
              (t, x) +
            v.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩
              (t, x)
          exact congrArg₂ (· + ·) (hu.1 p t x) (hv.1 p t x)
        · change (u.ofLp.2.ofLp.2.ofLp p t) x + (v.ofLp.2.ofLp.2.ofLp p t) x =
            u.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
              (t, x) +
            v.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
              (t, x)
          exact congrArg₂ (· + ·) (hu.2.1 p t x) (hv.2.1 p t x)
        · have hadd : spatialExt
              ((u + v).ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) t =
              spatialExt
                (u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) t +
              spatialExt
                (v.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) t := by
            ext1 y; classical
            dsimp only [spatialExt, Pi.add_apply]
            split_ifs with hy
            · rfl
            · simp
          rw [hadd]
          simpa using (hu.2.2.1 l j h1 t x hx).add (hv.2.2.1 l j h1 t x hx)
        · have hadd : timeExt
              ((u + v).ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) x =
              timeExt
                (u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) x +
              timeExt
                (v.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) x := by
            ext1 s; classical
            dsimp only [timeExt, Pi.add_apply]
            split_ifs with hs
            · rfl
            · simp
          rw [hadd]
          simpa using (hu.2.2.2 l j h1 t ht x).add (hv.2.2.2 l j h1 t ht x)
      smul_mem' := fun c {u} hu ↦ by
        simp only [Set.mem_ofPred_eq] at hu ⊢
        refine ⟨fun p t x ↦ ?_, fun p t x ↦ ?_, fun l j h1 t x hx ↦ ?_,
          fun l j h1 t ht x ↦ ?_⟩
        · change c • (u.ofLp.2.ofLp.1.ofLp p x) t =
            c • u.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩
              (t, x)
          exact congrArg (c • ·) (hu.1 p t x)
        · change c • (u.ofLp.2.ofLp.2.ofLp p t) x =
            c • u.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
              (t, x)
          exact congrArg (c • ·) (hu.2.1 p t x)
        · have hsmul : spatialExt
              ((c • u).ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) t =
              c • spatialExt
                (u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) t := by
            ext1 y; classical
            dsimp only [spatialExt, Pi.smul_apply]
            split_ifs with hy
            · rfl
            · simp
          rw [hsmul]
          simpa using (hu.2.2.1 l j h1 t x hx).const_smul c
        · have hsmul : timeExt
              ((c • u).ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) x =
              c • timeExt
                (u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) x := by
            ext1 s; classical
            dsimp only [timeExt, Pi.smul_apply]
            split_ifs with hs
            · rfl
            · simp
          rw [hsmul]
          simpa using (hu.2.2.2 l j h1 t ht x).const_smul c }
  sub

theorem parabolicOrder4Space_def (m : ℕ) (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ParabolicOrder4Space m γ T U F =
      {u : WithLp 1
          ((PiLp 1 fun p : parabolicOrder4Pairs m ↦
              (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×p.1.2]→L[ℝ] F)) ×
            WithLp 1
              ((PiLp 1 fun p : parabolicTopPairs m ↦
                  TauCeti.HolderSpace γ (closure (U : Set E))
                    (Set.Icc (0 : ℝ) T →ᵇ (E [×p.1.2]→L[ℝ] F))) ×
                (PiLp 1 fun p : parabolicTimeHolderPairs m ↦
                  TauCeti.HolderSpace (parabolicTimeExponent m γ p.1.1 p.1.2)
                    (Set.Icc (0 : ℝ) T)
                    (closure (U : Set E) →ᵇ (E [×p.1.2]→L[ℝ] F))))) //
        (∀ (p : parabolicTopPairs m) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)),
          (u.ofLp.2.ofLp.1.ofLp p x) t =
            u.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩
              (t, x)) ∧
        (∀ (p : parabolicTimeHolderPairs m) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)),
          (u.ofLp.2.ofLp.2.ofLp p t) x =
            u.ofLp.1.ofLp
              ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
              (t, x)) ∧
        (∀ (l j : ℕ) (h1 : 4 * l + (j + 1) ≤ m) (t : Set.Icc (0 : ℝ) T) (x : E)
            (hx : x ∈ (U : Set E)),
          HasFDerivAt
            (fun y : E ↦ by
              classical
              exact if hy : y ∈ closure (U : Set E) then
                u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩ (t, ⟨y, hy⟩)
              else 0)
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
              (u.ofLp.1.ofLp ⟨(l, j + 1), mem_parabolicOrder4Pairs_iff.mpr h1⟩
                (t, ⟨x, subset_closure hx⟩))) x) ∧
        (∀ (l j : ℕ) (h1 : 4 * (l + 1) + j ≤ m) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T)
            (x : closure (U : Set E)),
          HasDerivAt
            (fun s : ℝ ↦ by
              classical
              exact if hs : s ∈ Set.Icc (0 : ℝ) T then
                u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩ (⟨s, hs⟩, x)
              else 0)
            (u.ofLp.1.ofLp ⟨(l + 1, j), mem_parabolicOrder4Pairs_iff.mpr h1⟩
              (⟨t, Set.Ioo_subset_Icc_self ht⟩, x)) t)} := rfl

namespace ParabolicOrder4Space

private abbrev Ambient (m : ℕ) (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  WithLp 1
    ((PiLp 1 fun p : parabolicOrder4Pairs m ↦
        (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×p.1.2]→L[ℝ] F)) ×
      WithLp 1
        ((PiLp 1 fun p : parabolicTopPairs m ↦
            TauCeti.HolderSpace γ (closure (U : Set E))
              (Set.Icc (0 : ℝ) T →ᵇ (E [×p.1.2]→L[ℝ] F))) ×
          (PiLp 1 fun p : parabolicTimeHolderPairs m ↦
            TauCeti.HolderSpace (parabolicTimeExponent m γ p.1.1 p.1.2) (Set.Icc (0 : ℝ) T)
              (closure (U : Set E) →ᵇ (E [×p.1.2]→L[ℝ] F)))))

private theorem isClosed_jetSet (m : ℕ) (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed {u : Ambient m γ T U F |
      (∀ (p : parabolicTopPairs m) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)),
        (u.ofLp.2.ofLp.1.ofLp p x) t =
          u.ofLp.1.ofLp
            ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩
            (t, x)) ∧
      (∀ (p : parabolicTimeHolderPairs m) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)),
        (u.ofLp.2.ofLp.2.ofLp p t) x =
          u.ofLp.1.ofLp
            ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
            (t, x)) ∧
      (∀ (l j : ℕ) (h1 : 4 * l + (j + 1) ≤ m) (t : Set.Icc (0 : ℝ) T) (x : E)
          (hx : x ∈ (U : Set E)),
        HasFDerivAt
          (spatialExtend (u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) t)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
            (u.ofLp.1.ofLp ⟨(l, j + 1), mem_parabolicOrder4Pairs_iff.mpr h1⟩
              (t, ⟨x, subset_closure hx⟩))) x) ∧
      (∀ (l j : ℕ) (h1 : 4 * (l + 1) + j ≤ m) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T)
          (x : closure (U : Set E)),
        HasDerivAt
          (timeExtend (u.ofLp.1.ofLp ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) x)
          (u.ofLp.1.ofLp ⟨(l + 1, j), mem_parabolicOrder4Pairs_iff.mpr h1⟩
            (⟨t, Set.Ioo_subset_Icc_self ht⟩, x)) t)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim
  have hF : ∀ p : parabolicOrder4Pairs m,
      Filter.Tendsto (fun n ↦ (u n).ofLp.1.ofLp p) Filter.atTop (nhds (g.ofLp.1.ofLp p)) :=
    fun p ↦ ((continuous_apply p).comp ((PiLp.continuous_ofLp 1 _).comp
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 1 _ _)))).tendsto g |>.comp hlim
  have hS : ∀ p : parabolicTopPairs m,
      Filter.Tendsto (fun n ↦ (u n).ofLp.2.ofLp.1.ofLp p) Filter.atTop
        (nhds (g.ofLp.2.ofLp.1.ofLp p)) :=
    fun p ↦ ((continuous_apply p).comp ((PiLp.continuous_ofLp 1 _).comp
      (continuous_fst.comp ((WithLp.prod_continuous_ofLp 1 _ _).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 1 _ _)))))).tendsto g |>.comp hlim
  have hT : ∀ p : parabolicTimeHolderPairs m,
      Filter.Tendsto (fun n ↦ (u n).ofLp.2.ofLp.2.ofLp p) Filter.atTop
        (nhds (g.ofLp.2.ofLp.2.ofLp p)) :=
    fun p ↦ ((continuous_apply p).comp ((PiLp.continuous_ofLp 1 _).comp
      (continuous_snd.comp ((WithLp.prod_continuous_ofLp 1 _ _).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 1 _ _)))))).tendsto g |>.comp hlim
  refine ⟨fun p t x ↦ ?_, fun p t x ↦ ?_, fun l j h1 t x hx ↦ ?_, fun l j h1 t ht x ↦ ?_⟩
  · have hL : Filter.Tendsto (fun n ↦ ((u n).ofLp.2.ofLp.1.ofLp p x) t) Filter.atTop
        (nhds ((g.ofLp.2.ofLp.1.ofLp p x) t)) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        BoundedContinuousFunction.evalCLM_apply, TauCeti.HolderSpace.evalCLM_apply] using
        (((BoundedContinuousFunction.evalCLM ℝ t).comp
          (TauCeti.HolderSpace.evalCLM x)).continuous.tendsto _).comp (hS p)
    have hR : Filter.Tendsto (fun n ↦ (u n).ofLp.1.ofLp
        ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩ (t, x))
        Filter.atTop (nhds (g.ofLp.1.ofLp
          ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩
            (t, x))) :=
      (BoundedContinuousFunction.evalCLM ℝ (t, x)).continuous.tendsto _ |>.comp (hF _)
    exact tendsto_nhds_unique (hL.congr fun n ↦ (hu n).1 p t x) hR
  · have hL : Filter.Tendsto (fun n ↦ ((u n).ofLp.2.ofLp.2.ofLp p t) x) Filter.atTop
        (nhds ((g.ofLp.2.ofLp.2.ofLp p t) x)) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        BoundedContinuousFunction.evalCLM_apply, TauCeti.HolderSpace.evalCLM_apply] using
        (((BoundedContinuousFunction.evalCLM ℝ x).comp
          (TauCeti.HolderSpace.evalCLM t)).continuous.tendsto _).comp (hT p)
    have hR : Filter.Tendsto (fun n ↦ (u n).ofLp.1.ofLp
        ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
          (t, x))
        Filter.atTop (nhds (g.ofLp.1.ofLp
          ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
            (t, x))) :=
      (BoundedContinuousFunction.evalCLM ℝ (t, x)).continuous.tendsto _ |>.comp (hF _)
    exact tendsto_nhds_unique (hL.congr fun n ↦ (hu n).2.1 p t x) hR
  · let p0 : parabolicOrder4Pairs m := ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩
    let p1 : parabolicOrder4Pairs m := ⟨(l, j + 1), mem_parabolicOrder4Pairs_iff.mpr h1⟩
    have hF0 : Filter.Tendsto (fun n ↦ spatialSliceBCF ((u n).ofLp.1.ofLp p0) t) Filter.atTop
        (nhds (spatialSliceBCF (g.ofLp.1.ofLp p0) t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hF p0) (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      refine ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun y ↦ ?_).trans_lt
        (half_lt_self hε)
      change ‖((u n).ofLp.1.ofLp p0) (t, y) - (g.ofLp.1.ofLp p0) (t, y)‖ ≤ ε / 2
      rw [← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist (t, y)).trans (hN n hn).le
    have hF1 : Filter.Tendsto (fun n ↦ spatialSliceBCF ((u n).ofLp.1.ofLp p1) t) Filter.atTop
        (nhds (spatialSliceBCF (g.ofLp.1.ofLp p1) t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hF p1) (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      refine ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun y ↦ ?_).trans_lt
        (half_lt_self hε)
      change ‖((u n).ofLp.1.ofLp p1) (t, y) - (g.ofLp.1.ofLp p1) (t, y)‖ ≤ ε / 2
      rw [← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist (t, y)).trans (hN n hn).le
    have hres := hasFDerivAt_of_tendsto_bcf_parabolic
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F) hF0 hF1
      (fun n y hy ↦ ((hu n).2.2.1 l j h1 t y hy).congr_of_eventuallyEq
        (spatialExtend_eventuallyEq_ckExtendZero ((u n).ofLp.1.ofLp p0) t hy)) hx
    exact hres.congr_of_eventuallyEq
      (spatialExtend_eventuallyEq_ckExtendZero (g.ofLp.1.ofLp p0) t hx).symm
  · let p0 : parabolicOrder4Pairs m := ⟨(l, j), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩
    let p1 : parabolicOrder4Pairs m := ⟨(l + 1, j), mem_parabolicOrder4Pairs_iff.mpr h1⟩
    exact hasDerivAt_of_tendsto_bcf_time (hF p0) (hF p1) x
      (fun n s hs ↦ (hu n).2.2.2 l j h1 s hs x) ht

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instNormedAddCommGroup {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} :
    NormedAddCommGroup (ParabolicOrder4Space m γ T U F) := by
  unfold ParabolicOrder4Space
  infer_instance

instance instNormedSpace {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} :
    NormedSpace ℝ (ParabolicOrder4Space m γ T U F) := by
  unfold ParabolicOrder4Space
  infer_instance

instance instCompleteSpace [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} : CompleteSpace (ParabolicOrder4Space m γ T U F) := by
  unfold ParabolicOrder4Space
  exact (isClosed_jetSet m γ T U F).completeSpace_coe

/-- The derivative field `D^{l,j} u` on `[0, T] × closure U`. -/
def field {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicOrder4Pairs m) :
    (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ (E [×p.1.2]→L[ℝ] F) :=
  u.1.ofLp.1.ofLp p

theorem field_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicOrder4Pairs m) :
    u.field p = u.1.ofLp.1.ofLp p := by rfl

/-- The spatial `γ`-Hölder component of a top-order pair `4 * l + j = m`. -/
def spatialHolder {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicTopPairs m) :
    TauCeti.HolderSpace γ (closure (U : Set E)) (Set.Icc (0 : ℝ) T →ᵇ (E [×p.1.2]→L[ℝ] F)) :=
  u.1.ofLp.2.ofLp.1.ofLp p

theorem spatialHolder_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicTopPairs m) :
    u.spatialHolder p = u.1.ofLp.2.ofLp.1.ofLp p := by rfl

/-- The temporal Hölder component of a pair `(l, j)` with `m - 4 < 4 * l + j ≤ m`. -/
def timeHolder {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicTimeHolderPairs m) :
    TauCeti.HolderSpace (parabolicTimeExponent m γ p.1.1 p.1.2) (Set.Icc (0 : ℝ) T)
      (closure (U : Set E) →ᵇ (E [×p.1.2]→L[ℝ] F)) :=
  u.1.ofLp.2.ofLp.2.ofLp p

theorem timeHolder_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicTimeHolderPairs m) :
    u.timeHolder p = u.1.ofLp.2.ofLp.2.ofLp p := by rfl

@[simp]
theorem field_zero {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (p : parabolicOrder4Pairs m) :
    (0 : ParabolicOrder4Space m γ T U F).field p = 0 := by rfl

@[simp]
theorem field_add {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u v : ParabolicOrder4Space m γ T U F) (p : parabolicOrder4Pairs m) :
    (u + v).field p = u.field p + v.field p := by rfl

@[simp]
theorem field_sub {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u v : ParabolicOrder4Space m γ T U F) (p : parabolicOrder4Pairs m) :
    (u - v).field p = u.field p - v.field p := by rfl

@[simp]
theorem field_smul {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (c : ℝ) (u : ParabolicOrder4Space m γ T U F) (p : parabolicOrder4Pairs m) :
    (c • u).field p = c • u.field p := by rfl

private theorem spatialHolder_add {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u v : ParabolicOrder4Space m γ T U F) (p : parabolicTopPairs m) :
    (u + v).spatialHolder p = u.spatialHolder p + v.spatialHolder p := by rfl

private theorem spatialHolder_smul {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (c : ℝ) (u : ParabolicOrder4Space m γ T U F) (p : parabolicTopPairs m) :
    (c • u).spatialHolder p = c • u.spatialHolder p := by rfl

private theorem timeHolder_add {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u v : ParabolicOrder4Space m γ T U F) (p : parabolicTimeHolderPairs m) :
    (u + v).timeHolder p = u.timeHolder p + v.timeHolder p := by rfl

private theorem timeHolder_smul {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (c : ℝ) (u : ParabolicOrder4Space m γ T U F) (p : parabolicTimeHolderPairs m) :
    (c • u).timeHolder p = c • u.timeHolder p := by rfl

private theorem ext_components {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    {u v : ParabolicOrder4Space m γ T U F}
    (hf : ∀ p, u.field p = v.field p)
    (hs : ∀ p, u.spatialHolder p = v.spatialHolder p)
    (ht : ∀ p, u.timeHolder p = v.timeHolder p) : u = v := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · exact PiLp.ext hf
  · apply WithLp.ofLp_injective 1
    exact Prod.ext (PiLp.ext hs) (PiLp.ext ht)

@[simp]
theorem spatialHolder_apply {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicTopPairs m)
    (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    (u.spatialHolder p x) t =
      u.field ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩
        (t, x) :=
  u.2.1 p t x

@[simp]
theorem timeHolder_apply {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicTimeHolderPairs m)
    (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    (u.timeHolder p t) x =
      u.field ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩
        (t, x) :=
  u.2.2.1 p t x

theorem field_injective {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} :
    Function.Injective (field (m := m) (γ := γ) (T := T) (U := U) (F := F)) := by
  intro u v h
  refine ext_components (fun p ↦ congrFun h p) (fun p ↦ ?_) (fun p ↦ ?_)
  · refine TauCeti.HolderSpace.ext fun x ↦ BoundedContinuousFunction.ext fun t ↦ ?_
    rw [u.spatialHolder_apply, v.spatialHolder_apply,
      congrFun h ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTopPairs_iff.mp p.2).le⟩]
  · refine TauCeti.HolderSpace.ext fun t ↦ BoundedContinuousFunction.ext fun x ↦ ?_
    rw [u.timeHolder_apply, v.timeHolder_apply,
      congrFun h
        ⟨p.1, mem_parabolicOrder4Pairs_iff.mpr (mem_parabolicTimeHolderPairs_iff.mp p.2).1⟩]

theorem ext_iff {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    {u v : ParabolicOrder4Space m γ T U F} :
    u = v ↔ ∀ p, u.field p = v.field p :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ field_injective (funext h)⟩

theorem norm_eq {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) :
    ‖u‖ = ∑ p : parabolicOrder4Pairs m, ‖u.field p‖ +
      (∑ p : parabolicTopPairs m, ‖u.spatialHolder p‖ +
        ∑ p : parabolicTimeHolderPairs m, ‖u.timeHolder p‖) := by
  change ‖u.1‖ = _
  rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1, PiLp.norm_eq_of_L1,
    PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  rfl

theorem norm_field_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicOrder4Pairs m) :
    ‖u.field p‖ ≤ ‖u‖ := by
  rw [norm_eq]
  have h1 : ‖u.field p‖ ≤ ∑ q : parabolicOrder4Pairs m, ‖u.field q‖ :=
    Finset.single_le_sum (fun q _ ↦ norm_nonneg _) (Finset.mem_univ p)
  have h2 : 0 ≤ ∑ q : parabolicTopPairs m, ‖u.spatialHolder q‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h3 : 0 ≤ ∑ q : parabolicTimeHolderPairs m, ‖u.timeHolder q‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

/-- Point evaluation `u(t, x)` on `[0, T] × closure U`. -/
def eval {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) : F :=
  continuousMultilinearCurryFin0 ℝ E F
    (u.field ⟨(0, 0), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩ (t, x))

theorem eval_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    u.eval t x = continuousMultilinearCurryFin0 ℝ E F
      (u.field ⟨(0, 0), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩ (t, x)) := by rfl

@[simp]
theorem eval_zero {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    (0 : ParabolicOrder4Space m γ T U F).eval t x = 0 := by
  rw [eval_def, field_zero]
  simp

@[simp]
theorem eval_add {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u v : ParabolicOrder4Space m γ T U F) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    (u + v).eval t x = u.eval t x + v.eval t x := by
  rw [eval_def, eval_def, eval_def, field_add]
  simp

@[simp]
theorem eval_sub {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u v : ParabolicOrder4Space m γ T U F) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    (u - v).eval t x = u.eval t x - v.eval t x := by
  rw [eval_def, eval_def, eval_def, field_sub]
  simp

@[simp]
theorem eval_smul {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (c : ℝ) (u : ParabolicOrder4Space m γ T U F) (t : Set.Icc (0 : ℝ) T)
    (x : closure (U : Set E)) :
    (c • u).eval t x = c • u.eval t x := by
  rw [eval_def, eval_def, field_smul]
  simp

theorem norm_eval_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    ‖u.eval t x‖ ≤ ‖u‖ := by
  rw [eval, LinearIsometryEquiv.norm_map]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ (t, x)).trans (u.norm_field_le _)

/-- Point evaluation continuous linear map on `ParabolicOrder4Space m γ T U F`. -/
def evalCLM {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    ParabolicOrder4Space m γ T U F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.eval t x
      map_add' := fun u v ↦ eval_add u v t x
      map_smul' := fun c u ↦ eval_smul c u t x }
    1 (fun u ↦ by simpa using u.norm_eval_le t x)

theorem evalCLM_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    evalCLM (m := m) (γ := γ) (T := T) (U := U) (F := F) t x =
      LinearMap.mkContinuous
        { toFun := fun u ↦ u.eval t x
          map_add' := fun u v ↦ eval_add u v t x
          map_smul' := fun c u ↦ eval_smul c u t x }
        1 (fun u ↦ by simpa using u.norm_eval_le t x) := by rfl

@[simp]
theorem evalCLM_apply {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) (u : ParabolicOrder4Space m γ T U F) :
    evalCLM t x u = u.eval t x := by rfl

theorem norm_evalCLM_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    ‖evalCLM (m := m) (γ := γ) (T := T) (U := U) (F := F) t x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Constant function element of `ParabolicOrder4Space m γ T U F`. -/
def const {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} (c : F) :
    ParabolicOrder4Space m γ T U F :=
  ⟨WithLp.toLp 1
    (WithLp.toLp 1 (fun p : parabolicOrder4Pairs m ↦
      match p with
      | ⟨(0, 0), _⟩ =>
          BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c)
      | ⟨(_, _), _⟩ => 0),
     WithLp.toLp 1
      (WithLp.toLp 1 (fun p : parabolicTopPairs m ↦
        match p with
        | ⟨(0, 0), _⟩ => TauCeti.HolderSpace.const
            (BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c))
        | ⟨(_, _), _⟩ => 0),
       WithLp.toLp 1 (fun p : parabolicTimeHolderPairs m ↦
        match p with
        | ⟨(0, 0), _⟩ => TauCeti.HolderSpace.const
            (BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c))
        | ⟨(_, _), _⟩ => 0))), by
    refine ⟨fun p t x ↦ ?_, fun p t x ↦ ?_, fun l j h1 t x hx ↦ ?_, fun l j h1 t ht x ↦ ?_⟩
    · rcases p with ⟨⟨l, j⟩, hp⟩
      cases l <;> cases j <;> simp
    · rcases p with ⟨⟨l, j⟩, hp⟩
      cases l <;> cases j <;> simp
    · cases l with
      | zero =>
        cases j with
        | zero =>
          simp only [FunLike.coe_zero, Pi.zero_apply, map_zero]
          have hconst : spatialExtend
              (BoundedContinuousFunction.const (Set.Icc (0 : ℝ) T × closure (U : Set E))
                ((continuousMultilinearCurryFin0 ℝ E F).symm c)) t
              =ᶠ[nhds x] fun _ ↦ (continuousMultilinearCurryFin0 ℝ E F).symm c := by
            filter_upwards [U.isOpen.mem_nhds hx] with y hy
            rw [spatialExtend_of_mem _ t (subset_closure hy)]
            rfl
          exact (hasFDerivAt_const _ x).congr_of_eventuallyEq hconst
        | succ n =>
          have h0 : spatialExtend (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ
              (E [×n + 1]→L[ℝ] F)) t = fun _ ↦ 0 := by ext1 y; classical simp [spatialExtend]
          change HasFDerivAt (spatialExtend (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ
              (E [×n + 1]→L[ℝ] F)) t) _ x
          simp [h0, hasFDerivAt_const]
      | succ k =>
        have h0 : spatialExtend (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ
            (E [×j]→L[ℝ] F)) t = fun _ ↦ 0 := by ext1 y; classical simp [spatialExtend]
        change HasFDerivAt (spatialExtend (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ
            (E [×j]→L[ℝ] F)) t) _ x
        simp [h0, hasFDerivAt_const]
    · cases l with
      | zero =>
        cases j with
        | zero =>
          simp only [FunLike.coe_zero, Pi.zero_apply]
          have hconst : timeExtend
              (BoundedContinuousFunction.const (Set.Icc (0 : ℝ) T × closure (U : Set E))
                ((continuousMultilinearCurryFin0 ℝ E F).symm c)) x
              =ᶠ[nhds t] fun _ ↦ (continuousMultilinearCurryFin0 ℝ E F).symm c := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
            rw [timeExtend_of_mem _ x (Set.Ioo_subset_Icc_self hs)]
            rfl
          exact (hasDerivAt_const t _).congr_of_eventuallyEq hconst
        | succ n =>
          have h0 : timeExtend (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ
              (E [×n + 1]→L[ℝ] F)) x = fun _ ↦ 0 := by ext1 s; classical simp [timeExtend]
          change HasDerivAt (timeExtend (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ
              (E [×n + 1]→L[ℝ] F)) x) _ t
          simp [h0, hasDerivAt_const]
      | succ k =>
        have h0 : timeExtend (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ
            (E [×j]→L[ℝ] F)) x = fun _ ↦ 0 := by ext1 s; classical simp [timeExtend]
        change HasDerivAt (timeExtend (0 : (Set.Icc (0 : ℝ) T × closure (U : Set E)) →ᵇ
            (E [×j]→L[ℝ] F)) x) _ t
        simp [h0, hasDerivAt_const]⟩

theorem const_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} (c : F) :
    (const (m := m) (γ := γ) (T := T) (U := U) c).1 =
      WithLp.toLp 1
        (WithLp.toLp 1 (fun p : parabolicOrder4Pairs m ↦
          match p with
          | ⟨(0, 0), _⟩ =>
              BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c)
          | ⟨(_, _), _⟩ => 0),
         WithLp.toLp 1
          (WithLp.toLp 1 (fun p : parabolicTopPairs m ↦
            match p with
            | ⟨(0, 0), _⟩ => TauCeti.HolderSpace.const
                (BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c))
            | ⟨(_, _), _⟩ => 0),
           WithLp.toLp 1 (fun p : parabolicTimeHolderPairs m ↦
            match p with
            | ⟨(0, 0), _⟩ => TauCeti.HolderSpace.const
                (BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c))
            | ⟨(_, _), _⟩ => 0))) := by rfl

@[simp]
theorem eval_const {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} (c : F)
    (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    (const (m := m) (γ := γ) (T := T) (U := U) c).eval t x = c := by
  have h : (const (m := m) (γ := γ) (T := T) (U := U) c).eval t x =
      continuousMultilinearCurryFin0 ℝ E F ((continuousMultilinearCurryFin0 ℝ E F).symm c) := rfl
  rw [h, LinearIsometryEquiv.apply_symm_apply]

theorem norm_const_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} (c : F) :
    ‖const (m := m) (γ := γ) (T := T) (U := U) c‖ ≤ 3 * ‖c‖ := by
  rw [norm_eq]
  have hb0 : ‖BoundedContinuousFunction.const (Set.Icc (0 : ℝ) T × closure (U : Set E))
      ((continuousMultilinearCurryFin0 ℝ E F).symm c)‖ ≤ ‖c‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg c)).mpr fun _ ↦ by simp
  have h1 : ∑ p : parabolicOrder4Pairs m,
      ‖(const (m := m) (γ := γ) (T := T) (U := U) c).field p‖ ≤ ‖c‖ := by
    rw [Finset.sum_eq_single ⟨(0, 0), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩]
    · exact hb0
    · rintro ⟨⟨l, j⟩, hp⟩ _ hne
      cases l <;> cases j
      · exact absurd rfl hne
      all_goals
        have hz : (const (m := m) (γ := γ) (T := T) (U := U) c).field ⟨(_, _), hp⟩ = 0 := rfl
        rw [hz, norm_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ p : parabolicTopPairs m,
      ‖(const (m := m) (γ := γ) (T := T) (U := U) c).spatialHolder p‖ ≤ ‖c‖ := by
    by_cases hm : m = 0
    · subst hm
      rw [Finset.sum_eq_single ⟨(0, 0), mem_parabolicTopPairs_iff.mpr rfl⟩]
      · have h0 : (const (m := 0) (γ := γ) (T := T) (U := U) c).spatialHolder
            ⟨(0, 0), mem_parabolicTopPairs_iff.mpr rfl⟩ =
            TauCeti.HolderSpace.const
              (BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c)) :=
          rfl
        rw [h0]
        refine (TauCeti.HolderSpace.norm_const_le _).trans ?_
        exact (BoundedContinuousFunction.norm_le (norm_nonneg c)).mpr fun _ ↦ by simp
      · rintro ⟨⟨l, j⟩, hp⟩ _ hne
        cases l <;> cases j
        · exact absurd rfl hne
        all_goals
          have hz : (const (m := 0) (γ := γ) (T := T) (U := U) c).spatialHolder ⟨(_, _), hp⟩ = 0 :=
            rfl
          rw [hz, norm_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∀ p : parabolicTopPairs m,
          (const (m := m) (γ := γ) (T := T) (U := U) c).spatialHolder p = 0 := by
        rintro ⟨⟨l, j⟩, hp⟩
        have hEq := mem_parabolicTopPairs_iff.mp hp
        cases l <;> cases j
        · omega
        all_goals rfl
      simp [hzero, norm_nonneg]
  have h3 : ∑ p : parabolicTimeHolderPairs m,
      ‖(const (m := m) (γ := γ) (T := T) (U := U) c).timeHolder p‖ ≤ ‖c‖ := by
    by_cases hm : m < 4
    · rw [Finset.sum_eq_single ⟨(0, 0), mem_parabolicTimeHolderPairs_iff.mpr (by omega)⟩]
      · have h0 : (const (m := m) (γ := γ) (T := T) (U := U) c).timeHolder
            ⟨(0, 0), mem_parabolicTimeHolderPairs_iff.mpr (by omega)⟩ =
            TauCeti.HolderSpace.const
              (BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c)) :=
          rfl
        rw [h0]
        refine (TauCeti.HolderSpace.norm_const_le _).trans ?_
        exact (BoundedContinuousFunction.norm_le (norm_nonneg c)).mpr fun _ ↦ by simp
      · rintro ⟨⟨l, j⟩, hp⟩ _ hne
        cases l <;> cases j
        · exact absurd rfl hne
        all_goals
          have hz : (const (m := m) (γ := γ) (T := T) (U := U) c).timeHolder ⟨(_, _), hp⟩ = 0 :=
            rfl
          rw [hz, norm_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∀ p : parabolicTimeHolderPairs m,
          (const (m := m) (γ := γ) (T := T) (U := U) c).timeHolder p = 0 := by
        rintro ⟨⟨l, j⟩, hp⟩
        have hEq := (mem_parabolicTimeHolderPairs_iff.mp hp).2
        cases l <;> cases j
        · omega
        all_goals rfl
      simp [hzero, norm_nonneg]
  linarith

private def timeSliceCkFun {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) : DomainCkSpace m U F :=
  ⟨WithLp.toLp 1 fun i : Fin (m + 1) ↦
    spatialSliceBCF (u.field ⟨(0, i.1), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) t, by
    intro i x hx
    have h := u.2.2.2.1 0 i.1 (by omega) t x hx
    exact h.congr_of_eventuallyEq (spatialExtend_eventuallyEq_ckExtendZero _ t hx)⟩

private theorem timeSliceCkFun_apply {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) (x : closure (U : Set E)) :
    timeSliceCkFun t u x = u.eval t x := by
  rw [← DomainCkSpace.toFun_eq_coe, DomainCkSpace.toFun_def, DomainCkSpace.iteratedFDeriv_def]
  rfl

/-- Spatial `C^m(closure U; F)` time-slice operator at `t ∈ [0, T]`. -/
def timeSliceCkCLM {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) :
    ParabolicOrder4Space m γ T U F →L[ℝ] DomainCkSpace m U F :=
  LinearMap.mkContinuous
    { toFun := timeSliceCkFun t
      map_add' := fun u v ↦ DomainCkSpace.ext fun x ↦ by
        rw [DomainCkSpace.coe_add, Pi.add_apply, timeSliceCkFun_apply, timeSliceCkFun_apply,
          timeSliceCkFun_apply, eval_add]
      map_smul' := fun c u ↦ DomainCkSpace.ext fun x ↦ by
        rw [DomainCkSpace.coe_smul, Pi.smul_apply, timeSliceCkFun_apply, timeSliceCkFun_apply,
          eval_smul, RingHom.id_apply] }
    1 (fun u ↦ by
      rw [one_mul, DomainCkSpace.norm_eq]
      simp_rw [DomainCkSpace.iteratedFDeriv_def]
      let emb : Fin (m + 1) ↪ parabolicOrder4Pairs m :=
        ⟨fun i ↦ ⟨(0, i.1), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩,
          fun i j h ↦ Fin.ext (by simpa using congrArg (fun p ↦ p.1.2) h)⟩
      calc ∑ i : Fin (m + 1),
            ‖spatialSliceBCF (u.field (emb i)) t‖
          ≤ ∑ i : Fin (m + 1), ‖u.field (emb i)‖ :=
            Finset.sum_le_sum fun i _ ↦
              (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
                fun x ↦ (u.field (emb i)).norm_coe_le_norm (t, x)
        _ = ∑ p ∈ Finset.univ.map emb, ‖u.field p‖ :=
            (Finset.sum_map Finset.univ emb (fun p ↦ ‖u.field p‖)).symm
        _ ≤ ∑ p : parabolicOrder4Pairs m, ‖u.field p‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ norm_nonneg _)
        _ ≤ ‖u‖ := by
            rw [norm_eq]
            have h1 : 0 ≤ ∑ p : parabolicTopPairs m, ‖u.spatialHolder p‖ :=
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            have h2 : 0 ≤ ∑ p : parabolicTimeHolderPairs m, ‖u.timeHolder p‖ :=
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            linarith)

theorem timeSliceCkCLM_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) (i : Fin (m + 1)) :
    ((timeSliceCkCLM t u).iteratedFDeriv i : closure (U : Set E) → E [×i.1]→L[ℝ] F) =
      fun x ↦ u.field ⟨(0, i.1), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩ (t, x) := by
  funext x
  rw [DomainCkSpace.iteratedFDeriv_def]
  rfl

@[simp]
theorem timeSliceCkCLM_apply {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) (x : closure (U : Set E)) :
    timeSliceCkCLM t u x = u.eval t x :=
  timeSliceCkFun_apply t u x

theorem iteratedFDeriv_timeSliceCkCLM_apply {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (t : Set.Icc (0 : ℝ) T)
    (u : ParabolicOrder4Space m γ T U F) (i : Fin (m + 1)) (x : closure (U : Set E)) :
    (timeSliceCkCLM t u).iteratedFDeriv i x =
      u.field ⟨(0, i.1), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩ (t, x) := by
  rw [DomainCkSpace.iteratedFDeriv_def]
  rfl

theorem norm_timeSliceCkCLM_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (t : Set.Icc (0 : ℝ) T) :
    ‖timeSliceCkCLM (m := m) (γ := γ) (T := T) (U := U) (F := F) t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private def timeSliceFun [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) :
    PaperLib.PDE.DomainCkHolderSpace m γ U F :=
  PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn hU (timeSliceCkCLM t u).toAmbientFun
    (timeSliceCkCLM t u).contDiffOn
    (fun i hi ↦ ⟨‖u‖, fun x hx ↦ by
      rw [(timeSliceCkCLM t u).iteratedFDeriv_toAmbientFun_eq ⟨i, Nat.lt_succ_of_le hi⟩ hx,
        iteratedFDeriv_timeSliceCkCLM_apply]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (u.norm_field_le _)⟩)
    hγ
    (show HolderOnWith
        ‖u.spatialHolder ⟨(0, m), mem_parabolicTopPairs_iff.mpr (by omega)⟩‖₊ γ
        (_root_.iteratedFDeriv ℝ m (timeSliceCkCLM t u).toAmbientFun) (U : Set E) from by
      let pTop : parabolicTopPairs m := ⟨(0, m), mem_parabolicTopPairs_iff.mpr (by omega)⟩
      refine fun x hx y hy ↦ ?_
      have hx' : _root_.iteratedFDeriv ℝ m (timeSliceCkCLM t u).toAmbientFun x =
          (timeSliceCkCLM t u).iteratedFDeriv (Fin.last m) ⟨x, subset_closure hx⟩ :=
        (timeSliceCkCLM t u).iteratedFDeriv_toAmbientFun_eq (Fin.last m) hx
      have hy' : _root_.iteratedFDeriv ℝ m (timeSliceCkCLM t u).toAmbientFun y =
          (timeSliceCkCLM t u).iteratedFDeriv (Fin.last m) ⟨y, subset_closure hy⟩ :=
        (timeSliceCkCLM t u).iteratedFDeriv_toAmbientFun_eq (Fin.last m) hy
      rw [hx', hy', iteratedFDeriv_timeSliceCkCLM_apply, iteratedFDeriv_timeSliceCkCLM_apply]
      change edist (u.field ⟨(0, m), _⟩ (t, ⟨x, subset_closure hx⟩))
        (u.field ⟨(0, m), _⟩ (t, ⟨y, subset_closure hy⟩)) ≤
        ‖u.spatialHolder pTop‖₊ * edist x y ^ (γ : ℝ)
      rw [← u.spatialHolder_apply pTop t ⟨x, subset_closure hx⟩,
        ← u.spatialHolder_apply pTop t ⟨y, subset_closure hy⟩]
      have h1 : edist ((u.spatialHolder pTop ⟨x, subset_closure hx⟩) t)
          ((u.spatialHolder pTop ⟨y, subset_closure hy⟩) t) ≤
          edist (u.spatialHolder pTop ⟨x, subset_closure hx⟩)
            (u.spatialHolder pTop ⟨y, subset_closure hy⟩) := by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal (BoundedContinuousFunction.dist_coe_le_dist t)
      exact h1.trans ((TauCeti.HolderSpace.holderWith_nnnorm (u.spatialHolder pTop))
        ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩))

private theorem timeSliceFun_apply [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) (x : closure (U : Set E)) :
    timeSliceFun hU hγ t u x = u.eval t x := by
  rw [timeSliceFun,
    PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn_apply_closure hU _
      (timeSliceCkCLM t u).continuousOn_closure,
    (timeSliceCkCLM t u).toAmbientFun_of_mem x.2, DomainCkSpace.toFun_eq_coe,
    timeSliceCkCLM_apply]

/-- Spatial `C^{m,γ}(closure U; F)` time-slice continuous linear operator at `t ∈ [0, T]`. -/
def timeSliceCLM [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ) (t : Set.Icc (0 : ℝ) T) :
    ParabolicOrder4Space m γ T U F →L[ℝ] PaperLib.PDE.DomainCkHolderSpace m γ U F :=
  LinearMap.mkContinuous
    { toFun := timeSliceFun hU hγ t
      map_add' := fun u v ↦ PaperLib.PDE.DomainCkHolderSpace.ext fun x ↦ by
        simp [timeSliceFun_apply]
      map_smul' := fun c u ↦ PaperLib.PDE.DomainCkHolderSpace.ext fun x ↦ by
        simp [timeSliceFun_apply] }
    1 (fun u ↦ by
      change ‖timeSliceFun hU hγ t u‖ ≤ 1 * ‖u‖
      rw [one_mul, PaperLib.PDE.DomainCkHolderSpace.norm_eq]
      have hDerivEq : ∀ i : Fin (m + 1),
          (timeSliceFun hU hγ t u).iteratedFDeriv i = (timeSliceCkCLM t u).iteratedFDeriv i := by
        intro i; ext1 y
        have hdense := PaperLib.PDE.dense_open_in_closure (U : Set E)
        have hclosed : IsClosed {z : closure (U : Set E) |
            (timeSliceFun hU hγ t u).iteratedFDeriv i z =
              (timeSliceCkCLM t u).iteratedFDeriv i z} :=
          isClosed_eq ((timeSliceFun hU hγ t u).iteratedFDeriv i).continuous
            ((timeSliceCkCLM t u).iteratedFDeriv i).continuous
        have hsub : {z : closure (U : Set E) | (z : E) ∈ (U : Set E)} ⊆
            {z : closure (U : Set E) |
              (timeSliceFun hU hγ t u).iteratedFDeriv i z =
                (timeSliceCkCLM t u).iteratedFDeriv i z} := by
          intro z hz
          have hEq : (timeSliceFun hU hγ t u).toAmbientFun =ᶠ[nhds (z : E)]
              (timeSliceCkCLM t u).toAmbientFun := by
            filter_upwards [U.isOpen.mem_nhds hz] with w hw
            rw [(timeSliceFun hU hγ t u).toAmbientFun_of_mem (subset_closure hw),
              (timeSliceCkCLM t u).toAmbientFun_of_mem (subset_closure hw),
              PaperLib.PDE.DomainCkHolderSpace.toFun_eq_coe, timeSliceFun_apply,
              DomainCkSpace.toFun_eq_coe, timeSliceCkCLM_apply]
          change (timeSliceFun hU hγ t u).iteratedFDeriv i z =
            (timeSliceCkCLM t u).iteratedFDeriv i z
          rw [← (timeSliceFun hU hγ t u).iteratedFDeriv_toAmbientFun_eq i hz,
            ← (timeSliceCkCLM t u).iteratedFDeriv_toAmbientFun_eq i hz]
          exact (hEq.iteratedFDeriv ℝ i.1).self_of_nhds
        have hcl := closure_mono hsub
        rw [hdense.closure_eq, hclosed.closure_eq] at hcl
        exact hcl (Set.mem_univ y)
      let pTop : parabolicTopPairs m := ⟨(0, m), mem_parabolicTopPairs_iff.mpr (by omega)⟩
      have hH : (nnHolderNorm γ
          ((timeSliceFun hU hγ t u).iteratedFDerivHolder :
            closure (U : Set E) → E [×m]→L[ℝ] F) : ℝ) ≤ ‖u.spatialHolder pTop‖ := by
        have hHold : HolderWith ‖u.spatialHolder pTop‖₊ γ
            ((timeSliceFun hU hγ t u).iteratedFDerivHolder :
              closure (U : Set E) → E [×m]→L[ℝ] F) := by
          intro x y
          rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
            ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
            PaperLib.PDE.DomainCkHolderSpace.toBoundedContinuousFunction_iteratedFDerivHolder,
            hDerivEq (Fin.last m), iteratedFDeriv_timeSliceCkCLM_apply,
            iteratedFDeriv_timeSliceCkCLM_apply]
          change edist (u.field ⟨(0, m), _⟩ (t, x)) (u.field ⟨(0, m), _⟩ (t, y)) ≤ _
          rw [← u.spatialHolder_apply pTop t x, ← u.spatialHolder_apply pTop t y]
          have h1 : edist ((u.spatialHolder pTop x) t) ((u.spatialHolder pTop y) t) ≤
              edist (u.spatialHolder pTop x) (u.spatialHolder pTop y) := by
            rw [edist_dist, edist_dist]
            exact ENNReal.ofReal_le_ofReal (BoundedContinuousFunction.dist_coe_le_dist t)
          exact h1.trans (TauCeti.HolderSpace.holderWith_nnnorm (u.spatialHolder pTop) x y)
        exact_mod_cast hHold.nnholderNorm_le
      have hSum1 : ∑ i : Fin (m + 1), ‖(timeSliceFun hU hγ t u).iteratedFDeriv i‖ ≤
          ∑ p : parabolicOrder4Pairs m, ‖u.field p‖ := by
        simp_rw [hDerivEq]
        let emb : Fin (m + 1) ↪ parabolicOrder4Pairs m :=
          ⟨fun i ↦ ⟨(0, i.1), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩,
            fun i j h ↦ Fin.ext (by simpa using congrArg (fun p ↦ p.1.2) h)⟩
        calc ∑ i : Fin (m + 1), ‖(timeSliceCkCLM t u).iteratedFDeriv i‖
            ≤ ∑ i : Fin (m + 1), ‖u.field (emb i)‖ :=
              Finset.sum_le_sum fun i _ ↦
                (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
                  rw [iteratedFDeriv_timeSliceCkCLM_apply]
                  exact (u.field (emb i)).norm_coe_le_norm (t, x)
          _ = ∑ p ∈ Finset.univ.map emb, ‖u.field p‖ :=
              (Finset.sum_map Finset.univ emb (fun p ↦ ‖u.field p‖)).symm
          _ ≤ ∑ p : parabolicOrder4Pairs m, ‖u.field p‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ norm_nonneg _)
      have hSum2 : ‖u.spatialHolder pTop‖ ≤ ∑ p : parabolicTopPairs m, ‖u.spatialHolder p‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ pTop)
      have hSum3 : 0 ≤ ∑ p : parabolicTimeHolderPairs m, ‖u.timeHolder p‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      rw [norm_eq]
      linarith)

theorem timeSliceCLM_def [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) :
    (timeSliceCLM hU hγ t u : closure (U : Set E) → F) = fun x ↦ u.eval t x :=
  funext fun x ↦ timeSliceFun_apply hU hγ t u x

@[simp]
theorem timeSliceCLM_apply [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) (x : closure (U : Set E)) :
    timeSliceCLM hU hγ t u x = u.eval t x :=
  timeSliceFun_apply hU hγ t u x

theorem norm_timeSliceCLM_le [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) :
    ‖timeSliceCLM (m := m) (γ := γ) (T := T) (U := U) (F := F) hU hγ t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private abbrev shiftOrder4Pair {m : ℕ} (hm : 4 ≤ m) (p : parabolicOrder4Pairs (m - 4)) :
    parabolicOrder4Pairs m :=
  ⟨(p.1.1 + 1, p.1.2), mem_parabolicOrder4Pairs_iff.mpr
    (by have := mem_parabolicOrder4Pairs_iff.mp p.2; omega)⟩

private abbrev shiftTopPair {m : ℕ} (hm : 4 ≤ m) (p : parabolicTopPairs (m - 4)) :
    parabolicTopPairs m :=
  ⟨(p.1.1 + 1, p.1.2), mem_parabolicTopPairs_iff.mpr
    (by have := mem_parabolicTopPairs_iff.mp p.2; omega)⟩

private abbrev shiftTimePair {m : ℕ} (hm : 4 ≤ m) (p : parabolicTimeHolderPairs (m - 4)) :
    parabolicTimeHolderPairs m :=
  ⟨(p.1.1 + 1, p.1.2), mem_parabolicTimeHolderPairs_iff.mpr
    (by have := mem_parabolicTimeHolderPairs_iff.mp p.2; omega)⟩

private def shiftOrder4 {m : ℕ} (hm : 4 ≤ m) :
    parabolicOrder4Pairs (m - 4) ↪ parabolicOrder4Pairs m :=
  ⟨shiftOrder4Pair hm,
   fun p q h ↦ Subtype.ext (Prod.ext (Nat.succ.inj (by simpa using congrArg (fun r ↦ r.1.1) h))
      (by simpa using congrArg (fun r ↦ r.1.2) h))⟩

private def shiftTop {m : ℕ} (hm : 4 ≤ m) :
    parabolicTopPairs (m - 4) ↪ parabolicTopPairs m :=
  ⟨shiftTopPair hm,
   fun p q h ↦ Subtype.ext (Prod.ext (Nat.succ.inj (by simpa using congrArg (fun r ↦ r.1.1) h))
      (by simpa using congrArg (fun r ↦ r.1.2) h))⟩

private def shiftTime {m : ℕ} (hm : 4 ≤ m) :
    parabolicTimeHolderPairs (m - 4) ↪ parabolicTimeHolderPairs m :=
  ⟨shiftTimePair hm,
   fun p q h ↦ Subtype.ext (Prod.ext (Nat.succ.inj (by simpa using congrArg (fun r ↦ r.1.1) h))
      (by simpa using congrArg (fun r ↦ r.1.2) h))⟩

private def timeHolderShift {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (u : ParabolicOrder4Space m γ T U F)
    (p : parabolicTimeHolderPairs (m - 4)) :
    TauCeti.HolderSpace (parabolicTimeExponent (m - 4) γ p.1.1 p.1.2) (Set.Icc (0 : ℝ) T)
      (closure (U : Set E) →ᵇ (E [×p.1.2]→L[ℝ] F)) :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (u.timeHolder (shiftTimePair hm p)).toBoundedContinuousFunction
    (by
      rw [parabolicTimeExponent_shift hm γ p.1.1 p.1.2]
      exact (u.timeHolder (shiftTimePair hm p)).memHolder)

private theorem timeHolderShift_apply {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (u : ParabolicOrder4Space m γ T U F)
    (p : parabolicTimeHolderPairs (m - 4)) (t : Set.Icc (0 : ℝ) T) :
    timeHolderShift hm u p t = u.timeHolder (shiftTimePair hm p) t := by
  rw [timeHolderShift, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
    TauCeti.HolderSpace.toBoundedContinuousFunction_apply]

private theorem norm_timeHolderShift {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (u : ParabolicOrder4Space m γ T U F)
    (p : parabolicTimeHolderPairs (m - 4)) :
    ‖timeHolderShift hm u p‖ = ‖u.timeHolder (shiftTimePair hm p)‖ := by
  rw [TauCeti.HolderSpace.norm_def, TauCeti.HolderSpace.norm_def, timeHolderShift,
    TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
    parabolicTimeExponent_shift hm γ p.1.1 p.1.2]

private def timeDerivFun {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) : ParabolicOrder4Space (m - 4) γ T U F :=
  ⟨WithLp.toLp 1
    (WithLp.toLp 1 (fun p ↦ u.field (shiftOrder4Pair hm p)),
     WithLp.toLp 1
      (WithLp.toLp 1 (fun p ↦ u.spatialHolder (shiftTopPair hm p)),
       WithLp.toLp 1 (fun p ↦ timeHolderShift hm u p))), by
    refine ⟨fun p t x ↦ u.2.1 (shiftTopPair hm p) t x, fun p t x ↦ ?_,
      fun l j h1 t x hx ↦ u.2.2.2.1 (l + 1) j (by omega) t x hx,
      fun l j h1 t ht x ↦ u.2.2.2.2 (l + 1) j (by omega) t ht x⟩
    change (timeHolderShift hm u p t) x = _
    rw [timeHolderShift_apply]
    exact u.2.2.1 (shiftTimePair hm p) t x⟩

/-- Time-differentiation continuous linear operator `∂_t : ParabolicOrder4Space m γ T U F →L[ℝ]
ParabolicOrder4Space (m - 4) γ T U F` for `4 ≤ m`. -/
def timeDerivCLM {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} :
    ParabolicOrder4Space m γ T U F →L[ℝ] ParabolicOrder4Space (m - 4) γ T U F :=
  LinearMap.mkContinuous
    { toFun := timeDerivFun hm
      map_add' := fun u v ↦ ext_components
        (fun p ↦ field_add u v (shiftOrder4Pair hm p))
        (fun p ↦ spatialHolder_add u v (shiftTopPair hm p))
        (fun p ↦ TauCeti.HolderSpace.ext fun t ↦ by
          rw [timeHolder_add, TauCeti.HolderSpace.add_apply]
          change timeHolderShift hm (u + v) p t =
            timeHolderShift hm u p t + timeHolderShift hm v p t
          rw [timeHolderShift_apply, timeHolderShift_apply, timeHolderShift_apply,
            timeHolder_add, TauCeti.HolderSpace.add_apply])
      map_smul' := fun c u ↦ ext_components
        (fun p ↦ field_smul c u (shiftOrder4Pair hm p))
        (fun p ↦ spatialHolder_smul c u (shiftTopPair hm p))
        (fun p ↦ TauCeti.HolderSpace.ext fun t ↦ by
          rw [RingHom.id_apply, timeHolder_smul, TauCeti.HolderSpace.smul_apply]
          change timeHolderShift hm (c • u) p t = c • timeHolderShift hm u p t
          rw [timeHolderShift_apply, timeHolderShift_apply,
            timeHolder_smul, TauCeti.HolderSpace.smul_apply]) }
    1 (fun u ↦ by
      change ‖timeDerivFun hm u‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_eq, norm_eq]
      have h1 : ∑ p : parabolicOrder4Pairs (m - 4), ‖(timeDerivFun hm u).field p‖ ≤
          ∑ p : parabolicOrder4Pairs m, ‖u.field p‖ := by
        calc ∑ p : parabolicOrder4Pairs (m - 4), ‖u.field (shiftOrder4 hm p)‖
            = ∑ p ∈ Finset.univ.map (shiftOrder4 hm), ‖u.field p‖ :=
              (Finset.sum_map Finset.univ (shiftOrder4 hm) (fun p ↦ ‖u.field p‖)).symm
          _ ≤ ∑ p : parabolicOrder4Pairs m, ‖u.field p‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ norm_nonneg _)
      have h2 : ∑ p : parabolicTopPairs (m - 4), ‖(timeDerivFun hm u).spatialHolder p‖ ≤
          ∑ p : parabolicTopPairs m, ‖u.spatialHolder p‖ := by
        calc ∑ p : parabolicTopPairs (m - 4), ‖u.spatialHolder (shiftTop hm p)‖
            = ∑ p ∈ Finset.univ.map (shiftTop hm), ‖u.spatialHolder p‖ :=
              (Finset.sum_map Finset.univ (shiftTop hm) (fun p ↦ ‖u.spatialHolder p‖)).symm
          _ ≤ ∑ p : parabolicTopPairs m, ‖u.spatialHolder p‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ norm_nonneg _)
      have h3 : ∑ p : parabolicTimeHolderPairs (m - 4), ‖(timeDerivFun hm u).timeHolder p‖ ≤
          ∑ p : parabolicTimeHolderPairs m, ‖u.timeHolder p‖ := by
        change ∑ p : parabolicTimeHolderPairs (m - 4), ‖timeHolderShift hm u p‖ ≤ _
        simp_rw [norm_timeHolderShift]
        calc ∑ p : parabolicTimeHolderPairs (m - 4), ‖u.timeHolder (shiftTime hm p)‖
            = ∑ p ∈ Finset.univ.map (shiftTime hm), ‖u.timeHolder p‖ :=
              (Finset.sum_map Finset.univ (shiftTime hm) (fun p ↦ ‖u.timeHolder p‖)).symm
          _ ≤ ∑ p : parabolicTimeHolderPairs m, ‖u.timeHolder p‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ norm_nonneg _)
      linarith)

theorem timeDerivCLM_def {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (u : ParabolicOrder4Space m γ T U F) :
    (∀ p : parabolicOrder4Pairs (m - 4),
      (timeDerivCLM hm u).field p =
        u.field ⟨(p.1.1 + 1, p.1.2), mem_parabolicOrder4Pairs_iff.mpr
          (by have := mem_parabolicOrder4Pairs_iff.mp p.2; omega)⟩) ∧
    (∀ p : parabolicTopPairs (m - 4),
      (timeDerivCLM hm u).spatialHolder p =
        u.spatialHolder ⟨(p.1.1 + 1, p.1.2), mem_parabolicTopPairs_iff.mpr
          (by have := mem_parabolicTopPairs_iff.mp p.2; omega)⟩) ∧
    (∀ (p : parabolicTimeHolderPairs (m - 4)) (t : Set.Icc (0 : ℝ) T),
      (timeDerivCLM hm u).timeHolder p t =
        u.timeHolder ⟨(p.1.1 + 1, p.1.2), mem_parabolicTimeHolderPairs_iff.mpr
          (by have := mem_parabolicTimeHolderPairs_iff.mp p.2; omega)⟩ t) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun p t ↦ timeHolderShift_apply hm u p t⟩

theorem field_timeDerivCLM {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (p : parabolicOrder4Pairs (m - 4)) :
    (timeDerivCLM hm u).field p =
      u.field ⟨(p.1.1 + 1, p.1.2), mem_parabolicOrder4Pairs_iff.mpr
        (by have := mem_parabolicOrder4Pairs_iff.mp p.2; omega)⟩ := by rfl

theorem eval_timeDerivCLM {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    (u : ParabolicOrder4Space m γ T U F) (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) :
    (timeDerivCLM hm u).eval t x =
      continuousMultilinearCurryFin0 ℝ E F
        (u.field ⟨(1, 0), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩ (t, x)) := by rfl

theorem norm_timeDerivCLM_le {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} :
    ‖timeDerivCLM (m := m) hm (γ := γ) (T := T) (U := U) (F := F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For `4 ≤ m`, any extension `g : ℝ → F` agreeing with `s ↦ u.eval s x` on `[0, T]` has
derivative `(timeDerivCLM hm u).eval t x` at every `t ∈ (0, T)`. -/
theorem hasDerivAt_of_eq_eval {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} (u : ParabolicOrder4Space m γ T U F)
    (x : closure (U : Set E)) {g : ℝ → F}
    (hg : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) T), g s = u.eval ⟨s, hs⟩ x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt g ((timeDerivCLM hm u).eval ⟨t, Set.Ioo_subset_Icc_self ht⟩ x) t := by
  let L : (E [×0]→L[ℝ] F) →L[ℝ] F :=
    (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt (u.2.2.2.2 0 0 (by omega) t ht x)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hsI : s ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hs
  rw [hg s hsI, eval_def]
  change (continuousMultilinearCurryFin0 ℝ E F) _ =
    (continuousMultilinearCurryFin0 ℝ E F) (timeExtend _ x s)
  rw [timeExtend_of_mem _ x hsI]
  rfl

end ParabolicOrder4Space

end ParabolicOrder4

end ParabolicHolder
