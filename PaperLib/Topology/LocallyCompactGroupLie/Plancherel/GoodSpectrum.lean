module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.FiberOp
public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import PaperLib.Topology.LocallyCompactGroupLie.MeasurableBundle

/-!
# Full-Measure Standard Borel Spectrum and Riemann-Sum Approximants

This module develops the finite-sum expansion of `groupStarAlg`, the $L^1$ left-translation modulus
`modL1` and unified Riemann-sum operator approximation, the extracted strong-convergence Kaplansky
sequences (`unitSeq`, `genSeq`, `uSub`), and the full-measure Borel cross-section `GoodSpec μ D P`
of `TotalSpec μ D P` equipped with its `StandardBorelSpace` instance.

## Main declarations

- `TopologicalGroup.Plancherel.exists_finset_sum_of_mem_groupStarAlg`,
  `TopologicalGroup.Plancherel.fiberOp_eq_sum_of_eq_sum`,
  `TopologicalGroup.Plancherel.tendsto_of_tendsto_fiberVec_of_norm_le`: linear-combination
  compatibility of `fiberOp` and uniform-bound strong convergence on `FiberSpace d`.
- `TopologicalGroup.Plancherel.modL1`, `TopologicalGroup.Plancherel.riemannOp`,
  `TopologicalGroup.Plancherel.norm_integratedOp_sub_riemannSum_le`: uniform $L^1$ translation
  modulus and unified Riemann-sum approximation bound.
- `TopologicalGroup.Plancherel.unitSeq`, `TopologicalGroup.Plancherel.genSeq`,
  `TopologicalGroup.Plancherel.uSub`, `TopologicalGroup.Plancherel.goodFiberSet`,
  `TopologicalGroup.Plancherel.GoodSpec`: extracted strong-convergence approximants and the
  full-measure standard Borel subset `GoodSpec` of `TotalSpec`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Pointwise Topology

namespace TopologicalGroup

namespace Plancherel

universe u v

section SpanAndMeasurability

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsMulRightInvariant] in
/-- Every operator in `groupStarAlg μ D P` is a finite $\mathbb{C}$-linear combination of left
regular operators indexed by the countable dense subgroup `P.G0`. -/
lemma exists_finset_sum_of_mem_groupStarAlg {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ groupStarAlg μ D P) :
    ∃ (s : Finset P.G0) (c : P.G0 → ℂ),
      T = ∑ g ∈ s, c g • (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  let M : Submodule ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    Submodule.span ℂ (Set.range fun g : P.G0 ↦ (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
  have hone : (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ M := by
    have h1 : (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = leftRegularRep μ ((1 : P.G0) : G) :=
      (map_one (leftRegularRep μ)).symm
    rw [h1]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hmul : ∀ {x y : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g₁, rfl⟩ := hu
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨g₂, rfl⟩ := hv
        have heq : (leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) *
            leftRegularRep μ (g₂ : G) = leftRegularRep μ ((g₁ * g₂ : P.G0) : G) :=
          (map_mul (leftRegularRep μ) (g₁ : G) (g₂ : G)).symm
        rw [heq]
        exact Submodule.subset_span ⟨g₁ * g₂, rfl⟩
      | zero => rw [mul_zero]; exact M.zero_mem
      | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
      | smul r a _ ha => rw [mul_smul_comm]; exact M.smul_mem r ha
    | zero => rw [zero_mul]; exact M.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact M.add_mem ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact M.smul_mem r ha
  have hstar : ∀ {x : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}, x ∈ M → star x ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g, rfl⟩ := hu
      have heq : star (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
          leftRegularRep μ ((g⁻¹ : P.G0) : G) := by
        rw [ContinuousLinearMap.star_eq_adjoint, (isUnitary_leftRegularRep μ).adjoint_eq_inv]
        rfl
      rw [heq]
      exact Submodule.subset_span ⟨g⁻¹, rfl⟩
    | zero => rw [star_zero]; exact M.zero_mem
    | add a b _ _ ha hb => rw [star_add]; exact M.add_mem ha hb
    | smul r a _ ha => rw [star_smul]; exact M.smul_mem (star r) ha
  let S : StarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    { carrier := M
      mul_mem' := hmul
      one_mem' := hone
      add_mem' := fun hx hy ↦ M.add_mem hx hy
      zero_mem' := M.zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem r hone
      star_mem' := hstar }
  have hle : groupStarAlg μ D P ≤ S := by
    change StarAlgebra.adjoin ℂ _ ≤ S
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨g, rfl⟩
  have hTM : T ∈ M := hle hT
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hTM
  exact ⟨c.support, fun g ↦ c g, by simpa [Finsupp.sum] using hc.symm⟩

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma matrixCoord_finset_sum {ι : Type*} (d : Option ℕ) (i j : DimIdx d) (s : Finset ι)
    (f : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    D.matrixCoord d i j (∑ k ∈ s, f k) = ∑ k ∈ s, D.matrixCoord d i j (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.matrixCoord_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, D.matrixCoord_add, ih]

omit [μ.IsMulRightInvariant] in
/-- If `T = ∑ r ∈ s, c r • A r` with `T` and each `A r` in `opStarAlg` and `ω` in all corresponding
`boundSet`s, then `fiberOp` commutes with the finite linear combination at `ω`. -/
lemma fiberOp_eq_sum_of_eq_sum {ι : Type*} (d : Option ℕ) (s : Finset ι) (c : ι → ℂ)
    (A : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : ∀ r, A r ∈ opStarAlg μ D P)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ opStarAlg μ D P)
    (heq : T = ∑ r ∈ s, c r • A r) {ω : CenterSpec μ D P d}
    (hωT : ω ∈ boundSet μ D P d T hT)
    (hωA : ∀ r ∈ s, ω ∈ boundSet μ D P d (A r) (hA r)) :
    fiberOp μ D P d T hT ω =
      ∑ r ∈ s, c r • fiberOp μ D P d (A r) (hA r) ω := by
  refine fiberOp_ext_entries d fun i j ↦ ?_
  rw [fiberOp_entry_of_mem μ D P d T hT hωT i j]
  have hrhs : ⟪fiberVec d i,
      (∑ r ∈ s, c r • fiberOp μ D P d (A r) (hA r) ω) (fiberVec d j)⟫_ℂ =
      ∑ r ∈ s, c r * fiberMatrix μ D P d (A r) (hA r) ω i j := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [fiberOp_entry_of_mem μ D P d (A r) (hA r) (hωA r hr) i j]
  rw [hrhs]
  have hmc : (⟨D.matrixCoord d i j T, matrixCoord_mem_centerAlg μ D P d i j hT⟩ :
      centerAlg μ D P d) =
      ∑ r ∈ s, c r • (⟨D.matrixCoord d i j (A r),
        matrixCoord_mem_centerAlg μ D P d i j (hA r)⟩ : centerAlg μ D P d) := by
    apply Subtype.ext
    change D.matrixCoord d i j T =
      (centerAlg μ D P d).val (∑ r ∈ s, c r • (⟨D.matrixCoord d i j (A r),
        matrixCoord_mem_centerAlg μ D P d i j (hA r)⟩ : centerAlg μ D P d))
    rw [heq, matrixCoord_finset_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [D.matrixCoord_smul]
    rfl
  change CenterSpec.toChar μ D P ω ⟨D.matrixCoord d i j T, _⟩ = _
  rw [hmc, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact CenterSpec.apply_smul μ D P ω (c r) _

/-- Uniformly norm-bounded operators on `FiberSpace d` that converge strongly on every canonical
basis vector `fiberVec d j` converge strongly on every vector in `FiberSpace d`. -/
lemma tendsto_of_tendsto_fiberVec_of_norm_le (d : Option ℕ)
    (A : ℕ → (FiberSpace d →L[ℂ] FiberSpace d)) (B : FiberSpace d →L[ℂ] FiberSpace d)
    (C : ℝ) (hC : ∀ m, ‖A m‖ ≤ C)
    (hbasis : ∀ j : DimIdx d, Tendsto (fun m ↦ A m (fiberVec d j)) atTop (𝓝 (B (fiberVec d j))))
    (v : FiberSpace d) :
    Tendsto (fun m ↦ A m v) atTop (𝓝 (B v)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max C 0 + ‖B‖ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max C 0 := le_max_right C 0
    have : 0 ≤ ‖B‖ := norm_nonneg B
    linarith
  have hhas : Tendsto (fun N ↦ ∑ j ∈ dimIdxFinset d N, v j • fiberVec d j) atTop (𝓝 v) := by
    have hr := (fiberBasis d).hasSum_repr v
    have heq : (fun j : DimIdx d ↦ (fiberBasis d).repr v j • fiberBasis d j) =
        fun j ↦ v j • fiberVec d j := by
      funext j
      have hcoeff : (fiberBasis d).repr v j = v j := by
        rw [(fiberBasis d).repr_apply_apply v j, fiberBasis_apply, inner_fiberVec_left]
      rw [fiberBasis_apply, hcoeff]
    rw [heq] at hr
    exact hr.comp (tendsto_dimIdxFinset d)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhas) (ε / (3 * M)) (by positivity)
  let s := dimIdxFinset d N₀
  let w : FiberSpace d := ∑ j ∈ s, v j • fiberVec d j
  have hvw : ‖v - w‖ < ε / (3 * M) := by
    have h1 := hN₀ N₀ le_rfl
    rwa [dist_comm, dist_eq_norm] at h1
  have hw_lim : Tendsto (fun m ↦ A m w) atTop (𝓝 (B w)) := by
    have hsum : Tendsto (fun m ↦ ∑ j ∈ s, v j • A m (fiberVec d j)) atTop
        (𝓝 (∑ j ∈ s, v j • B (fiberVec d j))) :=
      tendsto_finsetSum s fun j _ ↦ (hbasis j).const_smul (v j)
    have hAw : (fun m ↦ A m w) = fun m ↦ ∑ j ∈ s, v j • A m (fiberVec d j) := by
      funext m; simp [w, map_sum, map_smul]
    have hBw : B w = ∑ j ∈ s, v j • B (fiberVec d j) := by simp [w, map_sum, map_smul]
    rwa [hAw, hBw]
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hw_lim) (ε / 3) (by positivity)
  refine ⟨N₁, fun m hm ↦ ?_⟩
  have h1 : ‖A m w - B w‖ < ε / 3 := by simpa [dist_eq_norm] using hN₁ m hm
  have hAm_le : ‖A m‖ ≤ max C 0 := (hC m).trans (le_max_left C 0)
  have h2 : ‖A m (v - w)‖ ≤ max C 0 * ‖v - w‖ :=
    ((A m).le_opNorm (v - w)).trans (mul_le_mul_of_nonneg_right hAm_le (norm_nonneg _))
  have h3 : ‖B (w - v)‖ ≤ ‖B‖ * ‖v - w‖ :=
    (B.le_opNorm (w - v)).trans_eq (by rw [norm_sub_rev])
  have hdecomp : A m v - B v = A m (v - w) + (A m w - B w) + B (w - v) := by
    simp only [map_sub]; abel
  rw [dist_eq_norm, hdecomp]
  calc ‖A m (v - w) + (A m w - B w) + B (w - v)‖
      ≤ ‖A m (v - w) + (A m w - B w)‖ + ‖B (w - v)‖ := norm_add_le _ _
    _ ≤ ‖A m (v - w)‖ + ‖A m w - B w‖ + ‖B (w - v)‖ := by
        linarith [norm_add_le (A m (v - w)) (A m w - B w)]
    _ ≤ (max C 0 + ‖B‖) * ‖v - w‖ + ‖A m w - B w‖ := by linarith
    _ ≤ M * ‖v - w‖ + ‖A m w - B w‖ := by
        have : max C 0 + ‖B‖ ≤ M := by linarith
        nlinarith [norm_nonneg (v - w)]
    _ < M * (ε / (3 * M)) + ε / 3 := by
        have := mul_lt_mul_of_pos_left hvw hM_pos
        linarith
    _ = 2 * ε / 3 := by field_simp [hM_pos.ne']; ring
    _ < ε := by linarith

/-- The set where a sequence of measurable real functions tends to `0` is measurable
($F_{\sigma\delta}$). -/
lemma measurableSet_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (hf : ∀ m, Measurable (f m)) :
    MeasurableSet {ω : Ω | Tendsto (fun m ↦ f m ω) atTop (𝓝 0)} := by
  have heq : {ω : Ω | Tendsto (fun m ↦ f m ω) atTop (𝓝 0)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), {ω : Ω | |f m ω| < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq, sub_zero]
    constructor
    · intro h k
      exact h (1 / ((k : ℝ) + 1)) (by positivity)
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun m hm ↦ (hN m hm).trans hk⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_lt (continuous_abs.measurable.comp (hf m)) measurable_const

/-- The set of characters `ω : CenterSpec μ D P d` where `fiberOp` respects `T₁ * T₂`. -/
def mulCompatSet (d : Option ℕ) {T₁ T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT₁ : T₁ ∈ opStarAlg μ D P) (hT₂ : T₂ ∈ opStarAlg μ D P) :
    Set (CenterSpec μ D P d) :=
  {ω | fiberOp μ D P d (T₁ * T₂) ((opStarAlg μ D P).mul_mem hT₁ hT₂) ω =
    fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω}

omit [μ.IsMulRightInvariant] in
lemma measurableSet_mulCompatSet (d : Option ℕ) {T₁ T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT₁ : T₁ ∈ opStarAlg μ D P) (hT₂ : T₂ ∈ opStarAlg μ D P) :
    MeasurableSet (mulCompatSet μ D P d hT₁ hT₂) := by
  have heq : mulCompatSet μ D P d hT₁ hT₂ =
      ⋂ i : DimIdx d, ⋂ j : DimIdx d,
        {ω : CenterSpec μ D P d |
          ⟪fiberVec d i, fiberOp μ D P d (T₁ * T₂) ((opStarAlg μ D P).mul_mem hT₁ hT₂) ω
            (fiberVec d j)⟫_ℂ =
          ⟪fiberVec d i, (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω)
            (fiberVec d j)⟫_ℂ} := by
    ext ω
    simp only [mulCompatSet, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ by rw [h], fun h ↦ fiberOp_ext_entries d h⟩
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hlhs : Measurable (fun ω : CenterSpec μ D P d ↦
      ⟪fiberVec d i, fiberOp μ D P d (T₁ * T₂) ((opStarAlg μ D P).mul_mem hT₁ hT₂) ω
        (fiberVec d j)⟫_ℂ) :=
    measurable_fiberOp_entry μ D P d (T₁ * T₂) _ i j
  have hrhs : Measurable (fun ω : CenterSpec μ D P d ↦
      ⟪fiberVec d i, (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω)
        (fiberVec d j)⟫_ℂ) := by
    refine measurable_of_tendsto_metrizable (f := fun n ω ↦
        ∑ k ∈ dimIdxFinset d n,
          ⟪fiberVec d i, fiberOp μ D P d T₁ hT₁ ω (fiberVec d k)⟫_ℂ *
          ⟪fiberVec d k, fiberOp μ D P d T₂ hT₂ ω (fiberVec d j)⟫_ℂ)
      (fun n ↦ Finset.measurable_sum _ fun k _ ↦
        (measurable_fiberOp_entry μ D P d T₁ hT₁ i k).mul
          (measurable_fiberOp_entry μ D P d T₂ hT₂ k j)) ?_
    refine tendsto_pi_nhds.mpr fun ω ↦ ?_
    have hp := (fiberBasis d).hasSum_inner_mul_inner
      (star (fiberOp μ D P d T₁ hT₁ ω) (fiberVec d i))
      (fiberOp μ D P d T₂ hT₂ ω (fiberVec d j))
    have hterm : ∀ k : DimIdx d,
        ⟪star (fiberOp μ D P d T₁ hT₁ ω) (fiberVec d i), fiberBasis d k⟫_ℂ *
          ⟪fiberBasis d k, fiberOp μ D P d T₂ hT₂ ω (fiberVec d j)⟫_ℂ =
        ⟪fiberVec d i, fiberOp μ D P d T₁ hT₁ ω (fiberVec d k)⟫_ℂ *
          ⟪fiberVec d k, fiberOp μ D P d T₂ hT₂ ω (fiberVec d j)⟫_ℂ := fun k ↦ by
      rw [fiberBasis_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have hlim : ⟪star (fiberOp μ D P d T₁ hT₁ ω) (fiberVec d i),
        fiberOp μ D P d T₂ hT₂ ω (fiberVec d j)⟫_ℂ =
        ⟪fiberVec d i, (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω)
          (fiberVec d j)⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]; rfl
    simp only [hterm, hlim] at hp
    exact hp.comp (tendsto_dimIdxFinset d)
  exact measurableSet_eq_fun hlhs hrhs

omit [μ.IsMulRightInvariant] in
lemma ae_mem_mulCompatSet (d : Option ℕ) {T₁ T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT₁ : T₁ ∈ opStarAlg μ D P) (hT₂ : T₂ ∈ opStarAlg μ D P) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ω ∈ mulCompatSet μ D P d hT₁ hT₂ :=
  ae_fiberOp_mul μ D P d hT₁ hT₂

omit [μ.IsMulRightInvariant] in
/-- The set of characters `ω` where `fiberOp (S m) ω (fiberVec d j) → targetOp ω (fiberVec d j)`
is Borel measurable whenever `targetOp` has measurable matrix entries. -/
lemma measurableSet_fiberOp_tendsto (d : Option ℕ)
    (S : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hS : ∀ m, S m ∈ opStarAlg μ D P)
    (targetOp : CenterSpec μ D P d → (FiberSpace d →L[ℂ] FiberSpace d))
    (htarget : ∀ i j : DimIdx d,
      Measurable (fun ω : CenterSpec μ D P d ↦ ⟪fiberVec d i, targetOp ω (fiberVec d j)⟫_ℂ))
    (j : DimIdx d) :
    MeasurableSet {ω : CenterSpec μ D P d |
      Tendsto (fun m ↦ fiberOp μ D P d (S m) (hS m) ω (fiberVec d j)) atTop
        (𝓝 (targetOp ω (fiberVec d j)))} := by
  have heq : {ω : CenterSpec μ D P d |
      Tendsto (fun m ↦ fiberOp μ D P d (S m) (hS m) ω (fiberVec d j)) atTop
        (𝓝 (targetOp ω (fiberVec d j)))} =
      {ω : CenterSpec μ D P d |
        Tendsto (fun m ↦ ‖fiberOp μ D P d (S m) (hS m) ω (fiberVec d j) -
          targetOp ω (fiberVec d j)‖) atTop (𝓝 0)} := by
    ext ω
    exact tendsto_iff_norm_sub_tendsto_zero
  rw [heq]
  refine measurableSet_tendsto_zero (fun m ω ↦
    ‖fiberOp μ D P d (S m) (hS m) ω (fiberVec d j) - targetOp ω (fiberVec d j)‖) fun m ↦ ?_
  have hsq : Measurable (fun ω : CenterSpec μ D P d ↦
      ‖fiberOp μ D P d (S m) (hS m) ω (fiberVec d j) - targetOp ω (fiberVec d j)‖ ^ 2) := by
    refine measurable_of_tendsto_metrizable (f := fun n ω ↦
        ∑ i ∈ dimIdxFinset d n,
          ‖⟪fiberVec d i, fiberOp μ D P d (S m) (hS m) ω (fiberVec d j)⟫_ℂ -
            ⟪fiberVec d i, targetOp ω (fiberVec d j)⟫_ℂ‖ ^ 2)
      (fun n ↦ Finset.measurable_sum _ fun i _ ↦
        (((measurable_fiberOp_entry μ D P d (S m) (hS m) i j).sub (htarget i j)).norm).pow_const 2)
      ?_
    refine tendsto_pi_nhds.mpr fun ω ↦ ?_
    have hhas := hasSum_norm_sq_fiberSpace d
      (fiberOp μ D P d (S m) (hS m) ω (fiberVec d j) - targetOp ω (fiberVec d j))
    have hcoord : ∀ i : DimIdx d,
        ‖(fiberOp μ D P d (S m) (hS m) ω (fiberVec d j) - targetOp ω (fiberVec d j)) i‖ ^ 2 =
        ‖⟪fiberVec d i, fiberOp μ D P d (S m) (hS m) ω (fiberVec d j)⟫_ℂ -
          ⟪fiberVec d i, targetOp ω (fiberVec d j)⟫_ℂ‖ ^ 2 := fun i ↦ by
      rw [← inner_fiberVec_left d i, inner_sub_right]
    simp_rw [hcoord] at hhas
    exact hhas.comp (tendsto_dimIdxFinset d)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end SpanAndMeasurability

section TranslationAndRiemann

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

/-- Left translate $y \mapsto h(g^{-1} y)$ of a compactly supported continuous function. -/
def leftTranslateCC (g : G) (h : C_c(G, ℂ)) : C_c(G, ℂ) :=
  ⟨⟨fun y ↦ h (g⁻¹ * y), h.continuous.comp (continuous_const.mul continuous_id)⟩,
    h.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
@[simp]
lemma leftTranslateCC_apply (g : G) (h : C_c(G, ℂ)) (y : G) :
    leftTranslateCC g h y = h (g⁻¹ * y) := rfl

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
/-- Left-regular multiplication of an integrated operator shifts the compactly supported kernel:
`leftRegularRep μ g * leftConvOp μ h = leftConvOp μ (leftTranslateCC g h)`. -/
lemma leftRegularRep_mul_leftConvOp (g : G) (h : C_c(G, ℂ)) :
    (leftRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) * leftConvOp μ h =
      leftConvOp μ (leftTranslateCC g h) := by
  ext1 ξ
  change leftRegularRep μ g (leftConvOp μ h ξ) = leftConvOp μ (leftTranslateCC g h) ξ
  rw [leftConvOp_apply, leftConvOp_apply]
  have hint : Integrable (fun y : G ↦ h y • leftRegularRep μ y ξ) μ :=
    (h.continuous.smul (isStronglyContinuous_leftRegularRep μ ξ)).integrable_of_hasCompactSupport
      (h.hasCompactSupport.smul_right)
  rw [← (leftRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ).integral_comp_comm hint]
  have heq : (fun y : G ↦ (leftRegularRep μ g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
      (h y • leftRegularRep μ y ξ)) =
      fun y : G ↦ h y • leftRegularRep μ (g * y) ξ := by
    funext y
    rw [map_smul]
    congr 1
    exact congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) (map_mul (leftRegularRep μ) g y).symm
  rw [heq]
  have hshift := MeasureTheory.integral_mul_left_eq_self (μ := μ)
    (fun y : G ↦ h (g⁻¹ * y) • leftRegularRep μ y ξ) g
  simpa only [inv_mul_cancel_left, leftTranslateCC_apply] using hshift

/-- $L^1$-modulus of left translation of `h : C_c(G, ℂ)` at `g : G`. -/
noncomputable def modL1 (h : C_c(G, ℂ)) (g : G) : ℝ :=
  ∫ y : G, ‖h (g⁻¹ * y) - h y‖ ∂μ

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma modL1_nonneg (h : C_c(G, ℂ)) (g : G) : 0 ≤ modL1 μ h g :=
  integral_nonneg fun _ ↦ norm_nonneg _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
@[simp]
lemma modL1_one (h : C_c(G, ℂ)) : modL1 μ h 1 = 0 := by
  simp [modL1]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma modL1_inv (h : C_c(G, ℂ)) (g : G) : modL1 μ h g⁻¹ = modL1 μ h g := by
  unfold modL1
  have h1 := MeasureTheory.integral_mul_left_eq_self (μ := μ)
    (fun y : G ↦ ‖h (g⁻¹ * y) - h y‖) g
  simpa only [inv_inv, inv_mul_cancel_left, norm_sub_rev] using h1

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma modL1_mul_le (h : C_c(G, ℂ)) (a b : G) :
    modL1 μ h (a * b) ≤ modL1 μ h a + modL1 μ h b := by
  have hint1 : Integrable (fun y : G ↦ ‖h (b⁻¹ * (a⁻¹ * y)) - h (a⁻¹ * y)‖) μ := by
    have hfun : (fun y : G ↦ ‖h (b⁻¹ * (a⁻¹ * y)) - h (a⁻¹ * y)‖) =
        fun y ↦ ‖(leftTranslateCC (a * b) h - leftTranslateCC a h) y‖ := by
      funext y; simp [mul_inv_rev, mul_assoc]
    rw [hfun]
    exact ((leftTranslateCC (a * b) h - leftTranslateCC a h).continuous.norm
      ).integrable_of_hasCompactSupport
        ((leftTranslateCC (a * b) h - leftTranslateCC a h).hasCompactSupport.norm)
  have hint2 : Integrable (fun y : G ↦ ‖h (a⁻¹ * y) - h y‖) μ :=
    (((leftTranslateCC a h - h).continuous).norm).integrable_of_hasCompactSupport
      (((leftTranslateCC a h - h).hasCompactSupport).norm)
  have hint0 : Integrable (fun y : G ↦ ‖h ((a * b)⁻¹ * y) - h y‖) μ :=
    (((leftTranslateCC (a * b) h - h).continuous).norm).integrable_of_hasCompactSupport
      (((leftTranslateCC (a * b) h - h).hasCompactSupport).norm)
  have hpt : ∀ y : G, ‖h ((a * b)⁻¹ * y) - h y‖ ≤
      ‖h (b⁻¹ * (a⁻¹ * y)) - h (a⁻¹ * y)‖ + ‖h (a⁻¹ * y) - h y‖ := fun y ↦ by
    rw [mul_inv_rev, mul_assoc]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc modL1 μ h (a * b)
      ≤ ∫ y : G, (‖h (b⁻¹ * (a⁻¹ * y)) - h (a⁻¹ * y)‖ + ‖h (a⁻¹ * y) - h y‖) ∂μ :=
        integral_mono hint0 (hint1.add hint2) hpt
    _ = (∫ y : G, ‖h (b⁻¹ * (a⁻¹ * y)) - h (a⁻¹ * y)‖ ∂μ) + modL1 μ h a :=
        integral_add hint1 hint2
    _ = modL1 μ h b + modL1 μ h a := by
        congr 1
        exact MeasureTheory.integral_mul_left_eq_self (μ := μ)
          (fun y : G ↦ ‖h (b⁻¹ * y) - h y‖) a⁻¹
    _ = modL1 μ h a + modL1 μ h b := add_comm _ _

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma norm_sub_leftRegularRep_mul_leftConvOp_le (g₁ g₂ : G) (h : C_c(G, ℂ)) :
    ‖((leftRegularRep μ g₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - leftRegularRep μ g₂) *
        leftConvOp μ h‖ ≤ modL1 μ h (g₂⁻¹ * g₁) := by
  have heq : ((leftRegularRep μ g₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - leftRegularRep μ g₂) *
      leftConvOp μ h = leftConvOp μ (leftTranslateCC g₁ h - leftTranslateCC g₂ h) := by
    rw [sub_mul, leftRegularRep_mul_leftConvOp, leftRegularRep_mul_leftConvOp]
    exact (map_sub (ContRepresentation.integratedOp (isUnitary_leftRegularRep μ)
      (isStronglyContinuous_leftRegularRep μ) μ)
      (leftTranslateCC g₁ h) (leftTranslateCC g₂ h)).symm
  rw [heq]
  refine (norm_leftConvOp_le μ _).trans ?_
  have hshift := MeasureTheory.integral_mul_left_eq_self (μ := μ)
    (fun y : G ↦ ‖h (g₁⁻¹ * y) - h (g₂⁻¹ * y)‖) g₂
  have hpt : (fun y : G ↦ ‖h (g₁⁻¹ * (g₂ * y)) - h (g₂⁻¹ * (g₂ * y))‖) =
      fun y : G ↦ ‖h ((g₂⁻¹ * g₁)⁻¹ * y) - h y‖ := by
    funext y
    simp only [inv_mul_cancel_left, mul_inv_rev, inv_inv, mul_assoc]
  change (∫ y : G, ‖h (g₁⁻¹ * y) - h (g₂⁻¹ * y)‖ ∂μ) ≤ modL1 μ h (g₂⁻¹ * g₁)
  rw [← hshift, hpt]
  exact le_rfl

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Uniform left-translation continuity of compactly supported continuous functions. -/
lemma exists_nhds_one_leftTranslate_norm_le (h : C_c(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (1 : G), ∀ g ∈ V, ∀ y : G, ‖h (g⁻¹ * y) - h y‖ ≤ ε := by
  obtain ⟨W, hW_nhds, _, hW_comp⟩ := local_compact_nhds (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  have h1W : (1 : G) ∈ W := mem_of_mem_nhds hW_nhds
  let K : Set G := tsupport (h : G → ℂ)
  let K' : Set G := W * K
  have hK'_comp : IsCompact K' := hW_comp.mul h.hasCompactSupport
  have hcont : Continuous (fun p : G × G ↦ ‖h (p.1⁻¹ * p.2) - h p.2‖) :=
    ((h.continuous.comp ((continuous_inv.comp continuous_fst).mul continuous_snd)).sub
      (h.continuous.comp continuous_snd)).norm
  have hex_y : ∀ y ∈ K', ∃ U O : Set G, IsOpen U ∧ IsOpen O ∧ (1 : G) ∈ U ∧ y ∈ O ∧
      ∀ g ∈ U, ∀ z ∈ O, ‖h (g⁻¹ * z) - h z‖ < ε := by
    intro y _
    have hpre : (fun p : G × G ↦ ‖h (p.1⁻¹ * p.2) - h p.2‖) ⁻¹' Set.Iio ε ∈ 𝓝 ((1 : G), y) :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa using hε))
    rw [nhds_prod_eq] at hpre
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hpre
    obtain ⟨U, hUsub, hUopen, h1U⟩ := mem_nhds_iff.mp hA
    obtain ⟨O, hOsub, hOopen, hyO⟩ := mem_nhds_iff.mp hB
    exact ⟨U, O, hUopen, hOopen, h1U, hyO, fun g hg z hz ↦ @hAB (g, z) ⟨hUsub hg, hOsub hz⟩⟩
  choose U O hUopen hOopen h1U hyO hUO using hex_y
  have hcov : K' ⊆ ⋃ y : K', O y.1 y.2 := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyO y hy⟩
  obtain ⟨t, ht⟩ := hK'_comp.elim_finite_subcover (fun y : K' ↦ O y.1 y.2)
    (fun y ↦ hOopen y.1 y.2) hcov
  let V : Set G := W ∩ ⋂ y ∈ t, U y.1 y.2
  have hV_nhds : V ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hW_nhds
      ((Filter.biInter_finset_mem t).mpr fun y _ ↦ (hUopen y.1 y.2).mem_nhds (h1U y.1 y.2))
  refine ⟨V, hV_nhds, fun g hg z ↦ ?_⟩
  by_cases hz : z ∈ K'
  · obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp (ht hz)
    have hgy : g ∈ U y.1 y.2 := (Set.mem_iInter₂.mp hg.2) y hyt
    exact (hUO y.1 y.2 g hgy z hzy).le
  · have hzK : z ∉ K := fun hmem ↦ hz (by simpa using Set.mul_mem_mul h1W hmem)
    have hgzK : g⁻¹ * z ∉ K := fun hmem ↦
      hz (by simpa [mul_inv_cancel_left] using Set.mul_mem_mul hg.1 hmem)
    rw [image_eq_zero_of_notMem_tsupport hzK, image_eq_zero_of_notMem_tsupport hgzK,
      sub_self, norm_zero]
    exact hε.le

omit [SecondCountableTopology G] [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma tendsto_modL1_one (h : C_c(G, ℂ)) : Tendsto (modL1 μ h) (𝓝 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW_nhds, _, hW_comp⟩ := local_compact_nhds (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  have h1W : (1 : G) ∈ W := mem_of_mem_nhds hW_nhds
  let K' : Set G := W * tsupport (h : G → ℂ)
  have hK'_comp : IsCompact K' := hW_comp.mul h.hasCompactSupport
  have hK'_fin : μ K' < ∞ := hK'_comp.measure_lt_top
  let δ : ℝ := ε / (2 * ((μ K').toReal + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨V, hV_nhds, hV⟩ := exists_nhds_one_leftTranslate_norm_le h hδ
  filter_upwards [Filter.inter_mem hW_nhds hV_nhds] with g hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (modL1_nonneg μ h g)]
  have hpt : ∀ y : G, ‖h (g⁻¹ * y) - h y‖ ≤ K'.indicator (fun _ ↦ δ) y := fun y ↦ by
    by_cases hy : y ∈ K'
    · rw [Set.indicator_of_mem hy]; exact hV g hg.2 y
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ tsupport (h : G → ℂ) := fun hm ↦ hy (by simpa using Set.mul_mem_mul h1W hm)
      have hgyK : g⁻¹ * y ∉ tsupport (h : G → ℂ) := fun hm ↦
        hy (by simpa [mul_inv_cancel_left] using Set.mul_mem_mul hg.1 hm)
      rw [image_eq_zero_of_notMem_tsupport hyK, image_eq_zero_of_notMem_tsupport hgyK,
        sub_self, norm_zero]
  have hint0 : Integrable (fun y : G ↦ ‖h (g⁻¹ * y) - h y‖) μ :=
    (((leftTranslateCC g h - h).continuous).norm).integrable_of_hasCompactSupport
      (((leftTranslateCC g h - h).hasCompactSupport).norm)
  have hint1 : Integrable (K'.indicator fun _ ↦ δ) μ :=
    (integrableOn_const (hs := hK'_fin.ne)).integrable_indicator hK'_comp.measurableSet
  have hle : modL1 μ h g ≤ δ * (μ K').toReal := by
    calc modL1 μ h g
        ≤ ∫ y : G, K'.indicator (fun _ ↦ δ) y ∂μ := integral_mono hint0 hint1 hpt
      _ = (μ K').toReal * δ := by
          rw [integral_indicator hK'_comp.measurableSet, setIntegral_const, smul_eq_mul,
            Measure.real_def]
      _ = δ * (μ K').toReal := mul_comm _ _
  calc modL1 μ h g ≤ δ * (μ K').toReal := hle
    _ < δ * ((μ K').toReal + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ < ε := half_lt_self hε

omit [SecondCountableTopology G] [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma continuous_modL1 (h : C_c(G, ℂ)) : Continuous (modL1 μ h) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ x in 𝓝 (1 : G), modL1 μ h x < ε := by
    have h0 := (Metric.tendsto_nhds.mp (tendsto_modL1_one μ h)) ε hε
    filter_upwards [h0] with x hx
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (modL1_nonneg μ h x)] at hx
  have hpre : {b : G | modL1 μ h (a⁻¹ * b) < ε} ∈ 𝓝 a := by
    have hcont : ContinuousAt (fun b : G ↦ a⁻¹ * b) a :=
      (continuous_const.mul continuous_id).continuousAt
    have hmem : {x : G | modL1 μ h x < ε} ∈ 𝓝 (a⁻¹ * a) := by
      rw [inv_mul_cancel]; exact h1
    exact hcont.preimage_mem_nhds hmem
  filter_upwards [hpre] with b hb
  rw [Real.dist_eq]
  have hle1 : modL1 μ h b - modL1 μ h a ≤ modL1 μ h (a⁻¹ * b) := by
    have hm := modL1_mul_le μ h a (a⁻¹ * b)
    rw [mul_inv_cancel_left] at hm; linarith
  have hle2 : modL1 μ h a - modL1 μ h b ≤ modL1 μ h (a⁻¹ * b) := by
    have hm := modL1_mul_le μ h b (b⁻¹ * a)
    rw [mul_inv_cancel_left] at hm
    have hinv : modL1 μ h (b⁻¹ * a) = modL1 μ h (a⁻¹ * b) := by
      rw [← modL1_inv μ h (a⁻¹ * b), mul_inv_rev, inv_inv]
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Boundedness of a compactly supported continuous function. -/
lemma exists_bound_cc (f : C_c(G, ℂ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : G, ‖f x‖ ≤ M := by
  by_cases hne : (tsupport (f : G → ℂ)).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := f.hasCompactSupport.exists_isMaxOn hne f.continuous.norm.continuousOn
    refine ⟨‖f x₀‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport (f : G → ℂ)
    · exact hx₀ hx
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact norm_nonneg _
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport (f : G → ℂ) := fun hm ↦ hne ⟨x, hm⟩
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]

omit [SecondCountableTopology G] [μ.IsMulRightInvariant] in
/-- Finite Borel Riemann partition of `tsupport f` with dense subgroup sample points controlling
both oscillation of `f` and $L^1$ translation oscillation of `h`. -/
lemma exists_riemannPartition (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)
    (f h : C_c(G, ℂ)) (n : ℕ) :
    ∃ (N : ℕ) (E : Fin N → Set G) (gS : Fin N → P.G0) (M : ℝ),
      0 ≤ M ∧ (∀ x : G, ‖f x‖ ≤ M) ∧
      (∀ r : Fin N, MeasurableSet (E r)) ∧
      Pairwise (Function.onFun Disjoint E) ∧
      (⋃ r : Fin N, E r) = tsupport (f : G → ℂ) ∧
      ∀ (r : Fin N), ∀ g ∈ E r,
        ‖f g - f (gS r : G)‖ * (∫ y : G, ‖h y‖ ∂μ) +
          M * modL1 μ h ((gS r : G)⁻¹ * g) ≤
          1 / (((n : ℝ) + 1) * ((μ (tsupport (f : G → ℂ))).toReal + 1)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_cc f
  let L1 : ℝ := ∫ y : G, ‖h y‖ ∂μ
  have hL10 : 0 ≤ L1 := integral_nonneg fun _ ↦ norm_nonneg _
  let K : Set G := tsupport (f : G → ℂ)
  let δ : ℝ := 1 / (((n : ℝ) + 1) * ((μ K).toReal + 1))
  have hδ : 0 < δ := by positivity
  have hex_x : ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧
      ∃ g₀ : P.G0, (g₀ : G) ∈ U ∧
        ∀ g ∈ U, ‖f g - f (g₀ : G)‖ * L1 + M * modL1 μ h ((g₀ : G)⁻¹ * g) ≤ δ := by
    intro x
    have hcont1 : Continuous (fun g : G ↦ ‖f g - f x‖ * L1) :=
      ((f.continuous.sub continuous_const).norm).mul continuous_const
    have hcont2 : Continuous (fun g : G ↦ M * modL1 μ h (x⁻¹ * g)) :=
      continuous_const.mul ((continuous_modL1 μ h).comp (continuous_const.mul continuous_id))
    let U : Set G := {g : G | ‖f g - f x‖ * L1 < δ / 4} ∩
      {g : G | M * modL1 μ h (x⁻¹ * g) < δ / 4}
    have hUopen : IsOpen U :=
      (isOpen_lt hcont1 continuous_const).inter (isOpen_lt hcont2 continuous_const)
    have hxU : x ∈ U := by
      refine ⟨?_, ?_⟩
      · simp [hδ]
      · simp [modL1_one, hδ]
    obtain ⟨g0_val, hg0U, hg0G0⟩ := P.G0_dense.inter_open_nonempty U hUopen ⟨x, hxU⟩
    let g₀ : P.G0 := ⟨g0_val, hg0G0⟩
    refine ⟨U, hUopen, hxU, g₀, hg0U, fun g hg ↦ ?_⟩
    have hf_le : ‖f g - f (g₀ : G)‖ * L1 ≤ δ / 2 := by
      have htri : ‖f g - f (g₀ : G)‖ ≤ ‖f g - f x‖ + ‖f (g₀ : G) - f x‖ := by
        calc ‖f g - f (g₀ : G)‖
            ≤ ‖f g - f x‖ + ‖f x - f (g₀ : G)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖f g - f x‖ + ‖f (g₀ : G) - f x‖ := by rw [norm_sub_rev (f x) (f (g₀ : G))]
      have hmul := mul_le_mul_of_nonneg_right htri hL10
      have h1 : ‖f g - f x‖ * L1 < δ / 4 := hg.1
      have h2 : ‖f (g₀ : G) - f x‖ * L1 < δ / 4 := hg0U.1
      linarith
    have hm_le : M * modL1 μ h ((g₀ : G)⁻¹ * g) ≤ δ / 2 := by
      have htri :
          modL1 μ h ((g₀ : G)⁻¹ * g) ≤ modL1 μ h (x⁻¹ * (g₀ : G)) + modL1 μ h (x⁻¹ * g) := by
        have h1 := modL1_mul_le μ h ((g₀ : G)⁻¹ * x) (x⁻¹ * g)
        have h2 : ((g₀ : G)⁻¹ * x) * (x⁻¹ * g) = (g₀ : G)⁻¹ * g := by group
        have h3 : modL1 μ h ((g₀ : G)⁻¹ * x) = modL1 μ h (x⁻¹ * (g₀ : G)) := by
          rw [← modL1_inv μ h (x⁻¹ * (g₀ : G)), mul_inv_rev, inv_inv]
        rwa [h2, h3] at h1
      have hmul := mul_le_mul_of_nonneg_left htri hM0
      have h1 : M * modL1 μ h (x⁻¹ * g) < δ / 4 := hg.2
      have h2 : M * modL1 μ h (x⁻¹ * (g₀ : G)) < δ / 4 := hg0U.2
      linarith
    linarith
  choose U hUopen hxU g0 hg0U hUbd using hex_x
  obtain ⟨t, ht⟩ := f.hasCompactSupport.elim_finite_subcover U hUopen
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  classical
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let U' : Fin t.card → Set G := fun r ↦ U (e r).1
  let gS : Fin t.card → P.G0 := fun r ↦ g0 (e r).1
  let E : Fin t.card → Set G := fun r ↦ (K ∩ U' r) \ ⋃ (j : Fin t.card) (_ : j < r), U' j
  have hE_meas : ∀ r, MeasurableSet (E r) := fun r ↦
    ((isClosed_tsupport _).measurableSet.inter (hUopen _).measurableSet).diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hUopen _).measurableSet)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro r₁ r₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1.2⟩)
    · exact hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hlt, hx₂.1.2⟩)
  have hE_union : (⋃ r : Fin t.card, E r) = K := by
    refine Set.Subset.antisymm
      (Set.iUnion_subset fun r ↦ Set.sdiff_subset.trans Set.inter_subset_left) fun x hx ↦ ?_
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hex : ∃ n : ℕ, ∃ h : n < t.card, x ∈ U' ⟨n, h⟩ := by
      let r0 : Fin t.card := e.symm ⟨y, hyt⟩
      exact ⟨r0.1, r0.2, by simpa [U', r0] using hxy⟩
    let n0 : ℕ := Nat.find hex
    obtain ⟨hn0, hxU0⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨n0, hn0⟩, ⟨hx, hxU0⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hj hjx
    exact Nat.find_min hex hj ⟨j.2, hjx⟩
  exact ⟨t.card, E, gS, M, hM0, hM, hE_meas, hE_disj, hE_union,
    fun r g hg ↦ hUbd (e r).1 g hg.1.2⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
/-- Unified Riemann-sum approximation bound valid for ANY strongly continuous unitary
representation `π` and operator `T` satisfying the `modL1` translation-difference bound. -/
lemma norm_integratedOp_sub_riemannSum_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (f h : C_c(G, ℂ)) {N : ℕ} {E : Fin N → Set G} {gS : Fin N → G} {M δ : ℝ}
    (hM : ∀ x : G, ‖f x‖ ≤ M) (hδ0 : 0 ≤ δ)
    (hE_meas : ∀ r, MeasurableSet (E r)) (hE_disj : Pairwise (Function.onFun Disjoint E))
    (hE_union : (⋃ r, E r) = tsupport (f : G → ℂ))
    (hbd : ∀ r, ∀ g ∈ E r,
      ‖f g - f (gS r)‖ * (∫ y : G, ‖h y‖ ∂μ) + M * modL1 μ h ((gS r)⁻¹ * g) ≤ δ)
    (T : H →L[ℂ] H) (hT_norm : ‖T‖ ≤ ∫ y : G, ‖h y‖ ∂μ)
    (hT_mod : ∀ g₁ g₂ : G, ‖(π g₁ - π g₂) ∘L T‖ ≤ modL1 μ h (g₂⁻¹ * g₁)) :
    ‖(ContRepresentation.integratedOp hπ hcont μ f -
        ∑ r : Fin N, ((μ (E r)).toReal : ℂ) • f (gS r) • (π (gS r) : H →L[ℂ] H)) ∘L T‖ ≤
      δ * (μ (tsupport (f : G → ℂ))).toReal := by
  let K : Set G := tsupport (f : G → ℂ)
  have hK_fin : μ K < ∞ := f.hasCompactSupport.measure_lt_top
  have hE_fin : ∀ r, μ (E r) < ∞ := fun r ↦ by
    have hsub : E r ⊆ K := by dsimp only [K]; rw [← hE_union]; exact Set.subset_iUnion E r
    exact (measure_mono hsub).trans_lt hK_fin
  have hEq : (⋃ r ∈ (Finset.univ : Finset (Fin N)), E r) = K := by
    dsimp only [K]; rw [← hE_union]; ext x; simp
  have hsum_meas : ∑ r : Fin N, (μ (E r)).toReal = (μ K).toReal := by
    rw [← ENNReal.toReal_sum (fun r _ ↦ (hE_fin r).ne)]
    congr 1
    rw [← measure_biUnion_finset (fun r₁ _ r₂ _ hne ↦ hE_disj hne) (fun r _ ↦ hE_meas r), hEq]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ0 ENNReal.toReal_nonneg) fun v ↦ ?_
  have hint_full : Integrable (fun g : G ↦ f g • π g (T v)) μ :=
    (f.continuous.smul (hcont (T v))).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  have hsupp_eq : ∫ g : G, f g • π g (T v) ∂μ = ∫ g in K, f g • π g (T v) ∂μ := by
    rw [← integral_indicator (isClosed_tsupport _).measurableSet]
    congr 1; funext g
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg, image_eq_zero_of_notMem_tsupport hg, zero_smul]
  have hK_split : ∫ g in K, f g • π g (T v) ∂μ =
      ∑ r : Fin N, ∫ g in E r, f g • π g (T v) ∂μ := by
    rw [← hEq, integral_biUnion_finset Finset.univ (fun r _ ↦ hE_meas r)
      (fun r₁ _ r₂ _ hne ↦ hE_disj hne) (fun r _ ↦ hint_full.integrableOn)]
  have hconst_r : ∀ r : Fin N,
      ((μ (E r)).toReal : ℂ) • f (gS r) • π (gS r) (T v) =
        ∫ _ in E r, f (gS r) • π (gS r) (T v) ∂μ := fun r ↦ by
    rw [setIntegral_const, Measure.real_def, Complex.coe_smul]
  have hdiff_eq : ((ContRepresentation.integratedOp hπ hcont μ f -
        ∑ r : Fin N, ((μ (E r)).toReal : ℂ) • f (gS r) • (π (gS r) : H →L[ℂ] H)) ∘L T) v =
      ∑ r : Fin N, ∫ g in E r, (f g • π g (T v) - f (gS r) • π (gS r) (T v)) ∂μ := by
    rw [ContinuousLinearMap.comp_apply, sub_apply, ContRepresentation.integratedOp_apply,
      hsupp_eq, hK_split]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hconst_r r, ← integral_sub hint_full.integrableOn
      (integrableOn_const (hs := (hE_fin r).ne))]
  rw [hdiff_eq]
  calc ‖∑ r : Fin N, ∫ g in E r, (f g • π g (T v) - f (gS r) • π (gS r) (T v)) ∂μ‖
      ≤ ∑ r : Fin N, ‖∫ g in E r, (f g • π g (T v) - f (gS r) • π (gS r) (T v)) ∂μ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r : Fin N, (δ * ‖v‖) * (μ (E r)).toReal := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hpt : ∀ g ∈ E r, ‖f g • π g (T v) - f (gS r) • π (gS r) (T v)‖ ≤ δ * ‖v‖ := by
          intro g hg
          have hdecomp : f g • π g (T v) - f (gS r) • π (gS r) (T v) =
              (f g - f (gS r)) • π g (T v) + f (gS r) • ((π g - π (gS r)) ∘L T) v := by
            simp only [sub_smul, ContinuousLinearMap.comp_apply, sub_apply, smul_sub]
            abel
          rw [hdecomp]
          have h1 : ‖(f g - f (gS r)) • π g (T v)‖ ≤
              ‖f g - f (gS r)‖ * (∫ y : G, ‖h y‖ ∂μ) * ‖v‖ := by
            rw [norm_smul, hπ.norm_map g (T v)]
            calc ‖f g - f (gS r)‖ * ‖T v‖
                ≤ ‖f g - f (gS r)‖ * (‖T‖ * ‖v‖) :=
                  mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
              _ ≤ ‖f g - f (gS r)‖ * ((∫ y : G, ‖h y‖ ∂μ) * ‖v‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg v)) (norm_nonneg _)
              _ = ‖f g - f (gS r)‖ * (∫ y : G, ‖h y‖ ∂μ) * ‖v‖ := by ring
          have h2 : ‖f (gS r) • ((π g - π (gS r)) ∘L T) v‖ ≤
              M * modL1 μ h ((gS r)⁻¹ * g) * ‖v‖ := by
            rw [norm_smul]
            calc ‖f (gS r)‖ * ‖((π g - π (gS r)) ∘L T) v‖
                ≤ M * (‖(π g - π (gS r)) ∘L T‖ * ‖v‖) :=
                  mul_le_mul (hM (gS r)) (((π g - π (gS r)) ∘L T).le_opNorm v)
                    (norm_nonneg _) (le_trans (norm_nonneg _) (hM (gS r)))
              _ ≤ M * (modL1 μ h ((gS r)⁻¹ * g) * ‖v‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hT_mod g (gS r)) (norm_nonneg v))
                    (le_trans (norm_nonneg _) (hM (gS r)))
              _ = M * modL1 μ h ((gS r)⁻¹ * g) * ‖v‖ := by ring
          calc ‖(f g - f (gS r)) • π g (T v) + f (gS r) • ((π g - π (gS r)) ∘L T) v‖
              ≤ ‖(f g - f (gS r)) • π g (T v)‖ + ‖f (gS r) • ((π g - π (gS r)) ∘L T) v‖ :=
                norm_add_le _ _
            _ ≤ (‖f g - f (gS r)‖ * (∫ y : G, ‖h y‖ ∂μ) +
                  M * modL1 μ h ((gS r)⁻¹ * g)) * ‖v‖ := by linarith
            _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hbd r g hg) (norm_nonneg v)
        have hle := norm_setIntegral_le_of_norm_le_const (hE_fin r) hpt
        rw [Measure.real_def] at hle
        linarith
    _ = (δ * ‖v‖) * ∑ r : Fin N, (μ (E r)).toReal := (Finset.mul_sum _ _ _).symm
    _ = δ * (μ K).toReal * ‖v‖ := by rw [hsum_meas]; ring

end TranslationAndRiemann

section GoodSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

/-- Chosen Riemann partition size for `(P.A0 k, P.uApprox m, n)`. -/
noncomputable def riemannCard (k m n : ℕ) : ℕ :=
  (exists_riemannPartition μ D P (P.A0 k) (P.uApprox m) n).choose

/-- Chosen Riemann partition sets for `(P.A0 k, P.uApprox m, n)`. -/
noncomputable def riemannSet (k m n : ℕ) : Fin (riemannCard μ D P k m n) → Set G :=
  (exists_riemannPartition μ D P (P.A0 k) (P.uApprox m) n).choose_spec.choose

/-- Chosen dense subgroup sample points for `(P.A0 k, P.uApprox m, n)`. -/
noncomputable def riemannSample (k m n : ℕ) : Fin (riemannCard μ D P k m n) → P.G0 :=
  (exists_riemannPartition μ D P (P.A0 k) (P.uApprox m) n).choose_spec.choose_spec.choose

/-- Chosen supremum bound `M` for `P.A0 k` associated to `(k, m, n)`. -/
noncomputable def riemannBound (k m n : ℕ) : ℝ :=
  (exists_riemannPartition μ D P (P.A0 k) (P.uApprox m) n).choose_spec.choose_spec
    |>.choose_spec.choose

omit [SecondCountableTopology G] in
lemma riemannSpec (k m n : ℕ) :
    0 ≤ riemannBound μ D P k m n ∧
    (∀ x : G, ‖P.A0 k x‖ ≤ riemannBound μ D P k m n) ∧
    (∀ r, MeasurableSet (riemannSet μ D P k m n r)) ∧
    Pairwise (Function.onFun Disjoint (riemannSet μ D P k m n)) ∧
    (⋃ r, riemannSet μ D P k m n r) = tsupport (P.A0 k : G → ℂ) ∧
    ∀ r, ∀ g ∈ riemannSet μ D P k m n r,
      ‖P.A0 k g - P.A0 k (riemannSample μ D P k m n r : G)‖ *
          (∫ y : G, ‖P.uApprox m y‖ ∂μ) +
        riemannBound μ D P k m n *
          modL1 μ (P.uApprox m) ((riemannSample μ D P k m n r : G)⁻¹ * g) ≤
        1 / (((n : ℝ) + 1) * ((μ (tsupport (P.A0 k : G → ℂ))).toReal + 1)) :=
  (exists_riemannPartition μ D P (P.A0 k) (P.uApprox m) n).choose_spec.choose_spec
    |>.choose_spec.choose_spec

/-- Countable Riemann-sum approximating operator in `groupStarAlg μ D P`. -/
noncomputable def riemannOp (k m n : ℕ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ∑ r : Fin (riemannCard μ D P k m n),
    (((μ (riemannSet μ D P k m n r)).toReal : ℂ) * P.A0 k (riemannSample μ D P k m n r : G)) •
      (leftRegularRep μ (riemannSample μ D P k m n r : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)

omit [SecondCountableTopology G] in
lemma riemannOp_mem_groupStarAlg (k m n : ℕ) : riemannOp μ D P k m n ∈ groupStarAlg μ D P := by
  refine sum_mem fun r _ ↦ ?_
  exact SMulMemClass.smul_mem _ (leftRegularRep_mem_groupStarAlg μ D P _)

lemma riemannOp_mem_opStarAlg (k m n : ℕ) : riemannOp μ D P k m n ∈ opStarAlg μ D P :=
  groupStarAlg_le_opStarAlg μ D P (riemannOp_mem_groupStarAlg μ D P k m n)

lemma norm_leftConvOp_sub_riemannOp_mul_le (k m n : ℕ) :
    ‖(leftConvOp μ (P.A0 k) - riemannOp μ D P k m n) * leftConvOp μ (P.uApprox m)‖ ≤
      1 / ((n : ℝ) + 1) := by
  obtain ⟨_, hM, hEm, hEd, hEu, hbd⟩ := riemannSpec μ D P k m n
  let K := tsupport (P.A0 k : G → ℂ)
  let δ : ℝ := 1 / (((n : ℝ) + 1) * ((μ K).toReal + 1))
  have hsum_eq : riemannOp μ D P k m n =
      ∑ r : Fin (riemannCard μ D P k m n),
        ((μ (riemannSet μ D P k m n r)).toReal : ℂ) •
          P.A0 k (riemannSample μ D P k m n r : G) •
          (leftRegularRep μ (riemannSample μ D P k m n r : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
    refine Finset.sum_congr rfl fun r _ ↦ mul_smul _ _ _
  have h1 := norm_integratedOp_sub_riemannSum_le μ (isUnitary_leftRegularRep μ)
    (isStronglyContinuous_leftRegularRep μ) (P.A0 k) (P.uApprox m)
    (gS := fun r ↦ (riemannSample μ D P k m n r : G))
    hM (by positivity : 0 ≤ δ) hEm hEd hEu hbd (leftConvOp μ (P.uApprox m))
    (norm_leftConvOp_le μ (P.uApprox m))
    (fun g₁ g₂ ↦ norm_sub_leftRegularRep_mul_leftConvOp_le μ g₁ g₂ (P.uApprox m))
  rw [← hsum_eq] at h1
  change ‖(leftConvOp μ (P.A0 k) - riemannOp μ D P k m n) ∘L leftConvOp μ (P.uApprox m)‖ ≤ _
  refine h1.trans ?_
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (μ K).toReal + 1 := by positivity
  calc δ * (μ K).toReal
      ≤ δ * ((μ K).toReal + 1) :=
        mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one _)) (by positivity)
    _ = 1 / ((n : ℝ) + 1) := by dsimp [δ]; field_simp [hpos1.ne', hpos2.ne']

/-- Existence of a bounded sequence in `groupStarAlg` converging strongly a.e. on `FiberSpace d`
to `rankOneOp d i j`. -/
lemma exists_unitSeq (d : Option ℕ) (i j : DimIdx d) :
    ∃ (S : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hS : ∀ m, S m ∈ groupStarAlg μ D P),
      (∀ m, ‖S m‖ ≤ 1) ∧
      ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k : DimIdx d,
        Tendsto (fun m ↦ fiberOp μ D P d (S m) (groupStarAlg_le_opStarAlg μ D P (hS m))
          ω (fiberVec d k)) atTop (𝓝 (rankOneOp d i j (fiberVec d k))) := by
  let Eij : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := D.u d i * star (D.u d j)
  have hmem : Eij ∈ leftRegularVNA μ :=
    mul_mem (D.u_mem d i) (star_mem (D.u_mem d j))
  obtain ⟨T, hT_mem, hT_norm, hT_conv⟩ := exists_kaplansky_seq μ D P hmem
  have hT_le1 : ∀ m, ‖T m‖ ≤ 1 := fun m ↦ (hT_norm m).trans (by
    calc ‖Eij‖
        ≤ ‖D.u d i‖ * ‖star (D.u d j)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (D.norm_u_le_one d i) (D.norm_star_u_le_one d j)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1)
  have halg : ∀ a b : DimIdx d, D.matrixCoord d a b Eij ∈ centerAlg μ D P d := by
    intro a b
    dsimp only [Eij]
    rw [D.matrixCoord_matrixUnit d a b i j]
    split_ifs
    · exact z_mem_centerAlg μ D P d
    · exact (centerAlg μ D P d).zero_mem
  have htop_ae : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ a b : DimIdx d,
      ⟪fiberVec d a, rankOneOp d i j (fiberVec d b)⟫_ℂ =
        ω ⟨D.matrixCoord d a b Eij, halg a b⟩ := by
    filter_upwards [ae_eval_z_eq_one μ D P d] with ω hω a b
    rw [inner_rankOneOp]
    have hsub : (⟨D.matrixCoord d a b Eij, halg a b⟩ : centerAlg μ D P d) =
        if a = i ∧ b = j then ⟨D.z d, z_mem_centerAlg μ D P d⟩ else 0 := by
      apply Subtype.ext
      change D.matrixCoord d a b (D.u d i * star (D.u d j)) = _
      rw [D.matrixCoord_matrixUnit d a b i j]
      split_ifs <;> rfl
    rw [hsub]
    split_ifs
    · exact hω.symm
    · exact (CenterSpec.apply_zero μ D P ω).symm
  obtain ⟨φ, _, hφ⟩ := exists_subseq_fiberOp_tendsto_ae μ D P d T
    (fun m ↦ groupStarAlg_le_opStarAlg μ D P (hT_mem m)) Eij hmem halg
    (fun _ ↦ rankOneOp d i j) htop_ae (fun k ↦ hT_conv (D.u d k (P.ζ d)))
  exact ⟨fun m ↦ T (φ m), fun m ↦ hT_mem (φ m), fun m ↦ hT_le1 (φ m), hφ⟩

/-- Chosen strong-limit sequence in `groupStarAlg` approximating `rankOneOp d i j`. -/
noncomputable def unitSeq (d : Option ℕ) (i j : DimIdx d) : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (exists_unitSeq μ D P d i j).choose

lemma unitSeq_mem_groupStarAlg (d : Option ℕ) (i j : DimIdx d) (m : ℕ) :
    unitSeq μ D P d i j m ∈ groupStarAlg μ D P :=
  (exists_unitSeq μ D P d i j).choose_spec.choose m

lemma unitSeq_mem_opStarAlg (d : Option ℕ) (i j : DimIdx d) (m : ℕ) :
    unitSeq μ D P d i j m ∈ opStarAlg μ D P :=
  groupStarAlg_le_opStarAlg μ D P (unitSeq_mem_groupStarAlg μ D P d i j m)

lemma norm_unitSeq_le (d : Option ℕ) (i j : DimIdx d) (m : ℕ) :
    ‖unitSeq μ D P d i j m‖ ≤ 1 :=
  (exists_unitSeq μ D P d i j).choose_spec.choose_spec.1 m

lemma ae_tendsto_unitSeq (d : Option ℕ) (i j : DimIdx d) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k : DimIdx d,
      Tendsto (fun m ↦ fiberOp μ D P d (unitSeq μ D P d i j m)
        (unitSeq_mem_opStarAlg μ D P d i j m) ω (fiberVec d k))
        atTop (𝓝 (rankOneOp d i j (fiberVec d k))) :=
  (exists_unitSeq μ D P d i j).choose_spec.choose_spec.2

/-- Existence of a bounded sequence in `groupStarAlg` converging strongly a.e. on `FiberSpace d`
to the scalar operator `ω (centerGenSeq μ D P d n) • id`. -/
lemma exists_genSeq (d : Option ℕ) (n : ℕ) :
    ∃ (S : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hS : ∀ m, S m ∈ groupStarAlg μ D P),
      (∀ m, ‖S m‖ ≤ ‖(centerGenSeq μ D P d n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖) ∧
      ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k : DimIdx d,
        Tendsto (fun m ↦ fiberOp μ D P d (S m) (groupStarAlg_le_opStarAlg μ D P (hS m))
          ω (fiberVec d k)) atTop
          (𝓝 ((ω (centerGenSeq μ D P d n) • ContinuousLinearMap.id ℂ (FiberSpace d))
            (fiberVec d k))) := by
  let c : centerAlg μ D P d := centerGenSeq μ D P d n
  have hc_cent : (c : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ (leftRegularVNA μ).center :=
    centerAlg_subset_center μ D P d c.2
  have hc_vna : (c : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ leftRegularVNA μ :=
    (leftRegularVNA μ).center_le hc_cent
  obtain ⟨T, hT_mem, hT_norm, hT_conv⟩ := exists_kaplansky_seq μ D P hc_vna
  have halg : ∀ a b : DimIdx d,
      D.matrixCoord d a b (c : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ centerAlg μ D P d := by
    intro a b
    rw [D.matrixCoord_of_mem_center d a b hc_cent]
    split_ifs
    · exact (centerAlg μ D P d).mul_mem c.2 (z_mem_centerAlg μ D P d)
    · exact (centerAlg μ D P d).zero_mem
  have htop_ae : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ a b : DimIdx d,
      ⟪fiberVec d a, (ω c • ContinuousLinearMap.id ℂ (FiberSpace d)) (fiberVec d b)⟫_ℂ =
        ω ⟨D.matrixCoord d a b (c : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ), halg a b⟩ := by
    filter_upwards [ae_eval_z_eq_one μ D P d] with ω hω a b
    rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, inner_fiberVec_fiberVec]
    have hsub : (⟨D.matrixCoord d a b (c : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ), halg a b⟩ :
        centerAlg μ D P d) =
        if a = b then c * ⟨D.z d, z_mem_centerAlg μ D P d⟩ else 0 := by
      apply Subtype.ext
      change D.matrixCoord d a b (c : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = _
      rw [D.matrixCoord_of_mem_center d a b hc_cent]
      split_ifs <;> rfl
    rw [hsub]
    split_ifs
    · rw [mul_one, map_mul (CenterSpec.toChar μ D P ω), hω, mul_one]
    · rw [mul_zero, map_zero (CenterSpec.toChar μ D P ω)]
  obtain ⟨φ, _, hφ⟩ := exists_subseq_fiberOp_tendsto_ae μ D P d T
    (fun m ↦ groupStarAlg_le_opStarAlg μ D P (hT_mem m)) (c : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) hc_vna halg
    (fun ω ↦ ω c • ContinuousLinearMap.id ℂ (FiberSpace d)) htop_ae
    (fun k ↦ hT_conv (D.u d k (P.ζ d)))
  exact ⟨fun m ↦ T (φ m), fun m ↦ hT_mem (φ m), fun m ↦ hT_norm (φ m), hφ⟩

/-- Chosen strong-limit sequence in `groupStarAlg` approximating
`ω (centerGenSeq μ D P d n) • id`. -/
noncomputable def genSeq (d : Option ℕ) (n : ℕ) : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (exists_genSeq μ D P d n).choose

lemma genSeq_mem_groupStarAlg (d : Option ℕ) (n m : ℕ) :
    genSeq μ D P d n m ∈ groupStarAlg μ D P :=
  (exists_genSeq μ D P d n).choose_spec.choose m

lemma genSeq_mem_opStarAlg (d : Option ℕ) (n m : ℕ) :
    genSeq μ D P d n m ∈ opStarAlg μ D P :=
  groupStarAlg_le_opStarAlg μ D P (genSeq_mem_groupStarAlg μ D P d n m)

lemma norm_genSeq_le (d : Option ℕ) (n m : ℕ) :
    ‖genSeq μ D P d n m‖ ≤ ‖(centerGenSeq μ D P d n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ :=
  (exists_genSeq μ D P d n).choose_spec.choose_spec.1 m

lemma ae_tendsto_genSeq (d : Option ℕ) (n : ℕ) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k : DimIdx d,
      Tendsto (fun m ↦ fiberOp μ D P d (genSeq μ D P d n m)
        (genSeq_mem_opStarAlg μ D P d n m) ω (fiberVec d k))
        atTop (𝓝 ((ω (centerGenSeq μ D P d n) • ContinuousLinearMap.id ℂ (FiberSpace d))
          (fiberVec d k))) :=
  (exists_genSeq μ D P d n).choose_spec.choose_spec.2

/-- Existence of a strictly increasing subsequence of `P.uApprox` whose fiber operators converge
strongly a.e. to the identity on `FiberSpace d`. -/
lemma exists_uSub (d : Option ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂(specMeasure μ D P d), ∀ j : DimIdx d,
        Tendsto (fun m ↦ fiberOp μ D P d (leftConvOp μ (P.A0 (2 * φ m)))
          (leftConvOp_mem_opStarAlg μ D P (2 * φ m)) ω (fiberVec d j))
          atTop (𝓝 (fiberVec d j)) := by
  have halg : ∀ a b : DimIdx d,
      D.matrixCoord d a b (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ centerAlg μ D P d := by
    intro a b
    rw [D.matrixCoord_of_mem_center d a b (leftRegularVNA μ).center.one_mem, one_mul]
    split_ifs
    · exact z_mem_centerAlg μ D P d
    · exact (centerAlg μ D P d).zero_mem
  have htop_ae : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ a b : DimIdx d,
      ⟪fiberVec d a, (ContinuousLinearMap.id ℂ (FiberSpace d)) (fiberVec d b)⟫_ℂ =
        ω ⟨D.matrixCoord d a b (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ), halg a b⟩ := by
    filter_upwards [ae_eval_z_eq_one μ D P d] with ω hω a b
    rw [ContinuousLinearMap.id_apply, inner_fiberVec_fiberVec]
    have hsub : (⟨D.matrixCoord d a b (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ), halg a b⟩ :
        centerAlg μ D P d) =
        if a = b then ⟨D.z d, z_mem_centerAlg μ D P d⟩ else 0 := by
      apply Subtype.ext
      change D.matrixCoord d a b 1 = _
      rw [D.matrixCoord_of_mem_center d a b (leftRegularVNA μ).center.one_mem, one_mul]
      split_ifs <;> rfl
    rw [hsub]
    split_ifs
    · exact hω.symm
    · exact (CenterSpec.apply_zero μ D P ω).symm
  have hconv : ∀ j : DimIdx d,
      Tendsto (fun m ↦ leftConvOp μ (P.A0 (2 * m)) (D.u d j (P.ζ d)))
        atTop (𝓝 ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (D.u d j (P.ζ d)))) := fun j ↦ by
    simp_rw [P.A0_even]
    exact tendsto_leftConvOp_approxIdentity μ P.uApprox_nonneg P.uApprox_integral
      P.uApprox_supp (D.u d j (P.ζ d))
  obtain ⟨φ, hφ_mono, hφ⟩ := exists_subseq_fiberOp_tendsto_ae μ D P d
    (fun m ↦ leftConvOp μ (P.A0 (2 * m)))
    (fun m ↦ leftConvOp_mem_opStarAlg μ D P (2 * m))
    (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (leftRegularVNA μ).one_mem halg
    (fun _ ↦ ContinuousLinearMap.id ℂ (FiberSpace d)) htop_ae hconv
  exact ⟨φ, hφ_mono, by simpa only [ContinuousLinearMap.id_apply] using hφ⟩

/-- Chosen approximate-identity subsequence index `uSub μ D P d : ℕ → ℕ`. -/
noncomputable def uSub (d : Option ℕ) : ℕ → ℕ :=
  (exists_uSub μ D P d).choose

lemma uSub_strictMono (d : Option ℕ) : StrictMono (uSub μ D P d) :=
  (exists_uSub μ D P d).choose_spec.1

lemma ae_tendsto_uSub (d : Option ℕ) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ∀ j : DimIdx d,
      Tendsto (fun m ↦ fiberOp μ D P d (leftConvOp μ (P.A0 (2 * uSub μ D P d m)))
        (leftConvOp_mem_opStarAlg μ D P (2 * uSub μ D P d m)) ω (fiberVec d j))
        atTop (𝓝 (fiberVec d j)) :=
  (exists_uSub μ D P d).choose_spec.2

/-- Full-measure Borel subset of `CenterSpec μ D P d` supporting the strongly continuous
irreducible unitary fiber representation and Riemann-sum algebra identification. -/
noncomputable def goodFiberSet (d : Option ℕ) : Set (CenterSpec μ D P d) :=
  {ω | ω ⟨D.z d, z_mem_centerAlg μ D P d⟩ = 1} ∩
  boundSet μ D P d 1 (opStarAlg μ D P).one_mem ∩
  (⋂ g : P.G0, boundSet μ D P d (leftRegularRep μ (g : G))
    (leftRegularRep_mem_opStarAlg μ D P g)) ∩
  (⋂ g₁ : P.G0, ⋂ g₂ : P.G0, mulCompatSet μ D P d
    (leftRegularRep_mem_opStarAlg μ D P g₁) (leftRegularRep_mem_opStarAlg μ D P g₂)) ∩
  (⋂ g₁ : P.G0, ⋂ g₂ : P.G0, boundSet μ D P d
    ((leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - leftRegularRep μ (g₂ : G))
    ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
      (leftRegularRep_mem_opStarAlg μ D P g₂))) ∩
  (⋂ k : ℕ, boundSet μ D P d (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k)) ∩
  (⋂ g₁ : P.G0, ⋂ g₂ : P.G0, ⋂ m : ℕ, mulCompatSet μ D P d
    ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
      (leftRegularRep_mem_opStarAlg μ D P g₂))
    (leftConvOp_mem_opStarAlg μ D P (2 * m))) ∩
  (⋂ i : DimIdx d, ⋂ j : DimIdx d, ⋂ m : ℕ,
    boundSet μ D P d (unitSeq μ D P d i j m) (unitSeq_mem_opStarAlg μ D P d i j m)) ∩
  (⋂ i : DimIdx d, ⋂ j : DimIdx d, ⋂ k : DimIdx d,
    {ω | Tendsto (fun m ↦ fiberOp μ D P d (unitSeq μ D P d i j m)
      (unitSeq_mem_opStarAlg μ D P d i j m) ω (fiberVec d k))
      atTop (𝓝 (rankOneOp d i j (fiberVec d k)))}) ∩
  (⋂ n : ℕ, ⋂ m : ℕ,
    boundSet μ D P d (genSeq μ D P d n m) (genSeq_mem_opStarAlg μ D P d n m)) ∩
  (⋂ n : ℕ, ⋂ k : DimIdx d,
    {ω | Tendsto (fun m ↦ fiberOp μ D P d (genSeq μ D P d n m)
      (genSeq_mem_opStarAlg μ D P d n m) ω (fiberVec d k))
      atTop (𝓝 ((ω (centerGenSeq μ D P d n) • ContinuousLinearMap.id ℂ (FiberSpace d))
        (fiberVec d k)))}) ∩
  (⋂ j : DimIdx d,
    {ω | Tendsto (fun m ↦ fiberOp μ D P d (leftConvOp μ (P.A0 (2 * uSub μ D P d m)))
      (leftConvOp_mem_opStarAlg μ D P (2 * uSub μ D P d m)) ω (fiberVec d j))
      atTop (𝓝 (fiberVec d j))}) ∩
  (⋂ k : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
    boundSet μ D P d (riemannOp μ D P k m n) (riemannOp_mem_opStarAlg μ D P k m n)) ∩
  (⋂ k : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
    boundSet μ D P d (leftConvOp μ (P.A0 k) - riemannOp μ D P k m n)
      ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
        (riemannOp_mem_opStarAlg μ D P k m n))) ∩
  (⋂ k : ℕ, ⋂ m : ℕ, ⋂ n : ℕ, mulCompatSet μ D P d
    ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
      (riemannOp_mem_opStarAlg μ D P k m n))
    (leftConvOp_mem_opStarAlg μ D P (2 * m)))

lemma measurableSet_goodFiberSet (d : Option ℕ) :
    MeasurableSet (goodFiberSet μ D P d) := by
  have _ : Countable P.G0 := P.G0_countable
  have m1 : MeasurableSet {ω : CenterSpec μ D P d | ω ⟨D.z d, z_mem_centerAlg μ D P d⟩ = 1} :=
    (isClosed_singleton.preimage (CenterSpec.continuous_apply μ D P _)).measurableSet
  have m2 : MeasurableSet (boundSet μ D P d 1 (opStarAlg μ D P).one_mem) :=
    measurableSet_boundSet μ D P d 1 _
  have m3 : MeasurableSet (⋂ g : P.G0, boundSet μ D P d (leftRegularRep μ (g : G))
      (leftRegularRep_mem_opStarAlg μ D P g)) :=
    MeasurableSet.iInter fun _ ↦ measurableSet_boundSet μ D P d _ _
  have m4 : MeasurableSet (⋂ g₁ : P.G0, ⋂ g₂ : P.G0, mulCompatSet μ D P d
      (leftRegularRep_mem_opStarAlg μ D P g₁) (leftRegularRep_mem_opStarAlg μ D P g₂)) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_mulCompatSet μ D P d _ _
  have m5 : MeasurableSet (⋂ g₁ : P.G0, ⋂ g₂ : P.G0, boundSet μ D P d
      ((leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - leftRegularRep μ (g₂ : G))
      ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
        (leftRegularRep_mem_opStarAlg μ D P g₂))) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_boundSet μ D P d _ _
  have m6 : MeasurableSet (⋂ k : ℕ, boundSet μ D P d (leftConvOp μ (P.A0 k))
      (leftConvOp_mem_opStarAlg μ D P k)) :=
    MeasurableSet.iInter fun _ ↦ measurableSet_boundSet μ D P d _ _
  have m7 : MeasurableSet (⋂ g₁ : P.G0, ⋂ g₂ : P.G0, ⋂ m : ℕ, mulCompatSet μ D P d
      ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
        (leftRegularRep_mem_opStarAlg μ D P g₂))
      (leftConvOp_mem_opStarAlg μ D P (2 * m))) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_mulCompatSet μ D P d _ _
  have m8 : MeasurableSet (⋂ i : DimIdx d, ⋂ j : DimIdx d, ⋂ m : ℕ,
      boundSet μ D P d (unitSeq μ D P d i j m) (unitSeq_mem_opStarAlg μ D P d i j m)) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_boundSet μ D P d _ _
  have m9 : MeasurableSet (⋂ i : DimIdx d, ⋂ j : DimIdx d, ⋂ k : DimIdx d,
      {ω | Tendsto (fun m ↦ fiberOp μ D P d (unitSeq μ D P d i j m)
        (unitSeq_mem_opStarAlg μ D P d i j m) ω (fiberVec d k))
        atTop (𝓝 (rankOneOp d i j (fiberVec d k)))}) :=
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
      measurableSet_fiberOp_tendsto μ D P d _ _ (fun _ ↦ rankOneOp d i j)
        (fun _ _ ↦ measurable_const) k
  have m10 : MeasurableSet (⋂ n : ℕ, ⋂ m : ℕ,
      boundSet μ D P d (genSeq μ D P d n m) (genSeq_mem_opStarAlg μ D P d n m)) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_boundSet μ D P d _ _
  have m11 : MeasurableSet (⋂ n : ℕ, ⋂ k : DimIdx d,
      {ω | Tendsto (fun m ↦ fiberOp μ D P d (genSeq μ D P d n m)
        (genSeq_mem_opStarAlg μ D P d n m) ω (fiberVec d k))
        atTop (𝓝 ((ω (centerGenSeq μ D P d n) • ContinuousLinearMap.id ℂ (FiberSpace d))
          (fiberVec d k)))}) :=
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun k ↦
      measurableSet_fiberOp_tendsto μ D P d _ _
        (fun ω ↦ ω (centerGenSeq μ D P d n) • ContinuousLinearMap.id ℂ (FiberSpace d))
        (fun a b ↦ by
          simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
          exact (CenterSpec.measurable_apply μ D P _).mul measurable_const) k
  have m12 : MeasurableSet (⋂ j : DimIdx d,
      {ω | Tendsto (fun m ↦ fiberOp μ D P d (leftConvOp μ (P.A0 (2 * uSub μ D P d m)))
        (leftConvOp_mem_opStarAlg μ D P (2 * uSub μ D P d m)) ω (fiberVec d j))
        atTop (𝓝 (fiberVec d j))}) :=
    MeasurableSet.iInter fun j ↦
      measurableSet_fiberOp_tendsto μ D P d _ _
        (fun _ ↦ ContinuousLinearMap.id ℂ (FiberSpace d)) (fun _ _ ↦ measurable_const) j
  have m13 : MeasurableSet (⋂ k : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
      boundSet μ D P d (riemannOp μ D P k m n) (riemannOp_mem_opStarAlg μ D P k m n)) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_boundSet μ D P d _ _
  have m14 : MeasurableSet (⋂ k : ℕ, ⋂ m : ℕ, ⋂ n : ℕ,
      boundSet μ D P d (leftConvOp μ (P.A0 k) - riemannOp μ D P k m n)
        ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
          (riemannOp_mem_opStarAlg μ D P k m n))) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_boundSet μ D P d _ _
  have m15 : MeasurableSet (⋂ k : ℕ, ⋂ m : ℕ, ⋂ n : ℕ, mulCompatSet μ D P d
      ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
        (riemannOp_mem_opStarAlg μ D P k m n))
      (leftConvOp_mem_opStarAlg μ D P (2 * m))) :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_mulCompatSet μ D P d _ _
  exact (((((((((((((m1.inter m2).inter m3).inter m4).inter m5).inter m6).inter m7).inter
    m8).inter m9).inter m10).inter m11).inter m12).inter m13).inter m14).inter m15

lemma ae_mem_goodFiberSet (d : Option ℕ) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ω ∈ goodFiberSet μ D P d := by
  have _ : Countable P.G0 := P.G0_countable
  have h1 : ∀ᵐ ω ∂(specMeasure μ D P d), ω ⟨D.z d, z_mem_centerAlg μ D P d⟩ = 1 :=
    ae_eval_z_eq_one μ D P d
  have h2 : ∀ᵐ ω ∂(specMeasure μ D P d), ω ∈ boundSet μ D P d 1 (opStarAlg μ D P).one_mem :=
    ae_mem_boundSet μ D P d 1 _
  have h3 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ g : P.G0,
      ω ∈ boundSet μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) :=
    ae_all_iff.mpr fun g ↦ ae_mem_boundSet μ D P d _ _
  have h4 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ g₁ g₂ : P.G0,
      ω ∈ mulCompatSet μ D P d (leftRegularRep_mem_opStarAlg μ D P g₁)
        (leftRegularRep_mem_opStarAlg μ D P g₂) :=
    ae_all_iff.mpr fun g₁ ↦ ae_all_iff.mpr fun g₂ ↦ ae_mem_mulCompatSet μ D P d _ _
  have h5 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ g₁ g₂ : P.G0,
      ω ∈ boundSet μ D P d ((leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) -
        leftRegularRep μ (g₂ : G))
        ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
          (leftRegularRep_mem_opStarAlg μ D P g₂)) :=
    ae_all_iff.mpr fun g₁ ↦ ae_all_iff.mpr fun g₂ ↦ ae_mem_boundSet μ D P d _ _
  have h6 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k : ℕ,
      ω ∈ boundSet μ D P d (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k) :=
    ae_all_iff.mpr fun k ↦ ae_mem_boundSet μ D P d _ _
  have h7 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ (g₁ g₂ : P.G0) (m : ℕ),
      ω ∈ mulCompatSet μ D P d
        ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
          (leftRegularRep_mem_opStarAlg μ D P g₂))
        (leftConvOp_mem_opStarAlg μ D P (2 * m)) :=
    ae_all_iff.mpr fun g₁ ↦ ae_all_iff.mpr fun g₂ ↦ ae_all_iff.mpr fun m ↦
      ae_mem_mulCompatSet μ D P d _ _
  have h8 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ (i j : DimIdx d) (m : ℕ),
      ω ∈ boundSet μ D P d (unitSeq μ D P d i j m) (unitSeq_mem_opStarAlg μ D P d i j m) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun m ↦
      ae_mem_boundSet μ D P d _ _
  have h9 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ (i j k : DimIdx d),
      Tendsto (fun m ↦ fiberOp μ D P d (unitSeq μ D P d i j m)
        (unitSeq_mem_opStarAlg μ D P d i j m) ω (fiberVec d k))
        atTop (𝓝 (rankOneOp d i j (fiberVec d k))) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_tendsto_unitSeq μ D P d i j
  have h10 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ (n m : ℕ),
      ω ∈ boundSet μ D P d (genSeq μ D P d n m) (genSeq_mem_opStarAlg μ D P d n m) :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦ ae_mem_boundSet μ D P d _ _
  have h11 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ (n : ℕ) (k : DimIdx d),
      Tendsto (fun m ↦ fiberOp μ D P d (genSeq μ D P d n m)
        (genSeq_mem_opStarAlg μ D P d n m) ω (fiberVec d k))
        atTop (𝓝 ((ω (centerGenSeq μ D P d n) • ContinuousLinearMap.id ℂ (FiberSpace d))
          (fiberVec d k))) :=
    ae_all_iff.mpr fun n ↦ ae_tendsto_genSeq μ D P d n
  have h12 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ j : DimIdx d,
      Tendsto (fun m ↦ fiberOp μ D P d (leftConvOp μ (P.A0 (2 * uSub μ D P d m)))
        (leftConvOp_mem_opStarAlg μ D P (2 * uSub μ D P d m)) ω (fiberVec d j))
        atTop (𝓝 (fiberVec d j)) :=
    ae_tendsto_uSub μ D P d
  have h13 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k m n : ℕ,
      ω ∈ boundSet μ D P d (riemannOp μ D P k m n) (riemannOp_mem_opStarAlg μ D P k m n) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      ae_mem_boundSet μ D P d _ _
  have h14 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k m n : ℕ,
      ω ∈ boundSet μ D P d (leftConvOp μ (P.A0 k) - riemannOp μ D P k m n)
        ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
          (riemannOp_mem_opStarAlg μ D P k m n)) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      ae_mem_boundSet μ D P d _ _
  have h15 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k m n : ℕ,
      ω ∈ mulCompatSet μ D P d
        ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
          (riemannOp_mem_opStarAlg μ D P k m n))
        (leftConvOp_mem_opStarAlg μ D P (2 * m)) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      ae_mem_mulCompatSet μ D P d _ _
  have ha : ∀ᵐ ω ∂(specMeasure μ D P d),
      ω ⟨D.z d, z_mem_centerAlg μ D P d⟩ = 1 ∧
      ω ∈ boundSet μ D P d 1 (opStarAlg μ D P).one_mem ∧
      (∀ g : P.G0, ω ∈ boundSet μ D P d (leftRegularRep μ (g : G))
        (leftRegularRep_mem_opStarAlg μ D P g)) ∧
      (∀ g₁ g₂ : P.G0, ω ∈ mulCompatSet μ D P d (leftRegularRep_mem_opStarAlg μ D P g₁)
        (leftRegularRep_mem_opStarAlg μ D P g₂)) ∧
      (∀ g₁ g₂ : P.G0, ω ∈ boundSet μ D P d
        ((leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - leftRegularRep μ (g₂ : G))
        ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
          (leftRegularRep_mem_opStarAlg μ D P g₂))) ∧
      (∀ k : ℕ, ω ∈ boundSet μ D P d (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k)) ∧
      (∀ (g₁ g₂ : P.G0) (m : ℕ), ω ∈ mulCompatSet μ D P d
        ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
          (leftRegularRep_mem_opStarAlg μ D P g₂))
        (leftConvOp_mem_opStarAlg μ D P (2 * m))) := by
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with ω a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have hb : ∀ᵐ ω ∂(specMeasure μ D P d),
      (∀ (i j : DimIdx d) (m : ℕ), ω ∈ boundSet μ D P d (unitSeq μ D P d i j m)
        (unitSeq_mem_opStarAlg μ D P d i j m)) ∧
      (∀ (i j k : DimIdx d), Tendsto (fun m ↦ fiberOp μ D P d (unitSeq μ D P d i j m)
        (unitSeq_mem_opStarAlg μ D P d i j m) ω (fiberVec d k))
        atTop (𝓝 (rankOneOp d i j (fiberVec d k)))) ∧
      (∀ (n m : ℕ), ω ∈ boundSet μ D P d (genSeq μ D P d n m)
        (genSeq_mem_opStarAlg μ D P d n m)) ∧
      (∀ (n : ℕ) (k : DimIdx d), Tendsto (fun m ↦ fiberOp μ D P d (genSeq μ D P d n m)
        (genSeq_mem_opStarAlg μ D P d n m) ω (fiberVec d k))
        atTop (𝓝 ((ω (centerGenSeq μ D P d n) • ContinuousLinearMap.id ℂ (FiberSpace d))
          (fiberVec d k)))) ∧
      (∀ j : DimIdx d, Tendsto (fun m ↦ fiberOp μ D P d (leftConvOp μ (P.A0 (2 * uSub μ D P d m)))
        (leftConvOp_mem_opStarAlg μ D P (2 * uSub μ D P d m)) ω (fiberVec d j))
        atTop (𝓝 (fiberVec d j))) ∧
      (∀ k m n : ℕ, ω ∈ boundSet μ D P d (riemannOp μ D P k m n)
        (riemannOp_mem_opStarAlg μ D P k m n)) ∧
      (∀ k m n : ℕ, ω ∈ boundSet μ D P d (leftConvOp μ (P.A0 k) - riemannOp μ D P k m n)
        ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
          (riemannOp_mem_opStarAlg μ D P k m n))) ∧
      (∀ k m n : ℕ, ω ∈ mulCompatSet μ D P d
        ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
          (riemannOp_mem_opStarAlg μ D P k m n))
        (leftConvOp_mem_opStarAlg μ D P (2 * m))) := by
    filter_upwards [h8, h9, h10, h11, h12, h13, h14, h15] with ω b8 b9 b10 b11 b12 b13 b14 b15
    exact ⟨b8, b9, b10, b11, b12, b13, b14, b15⟩
  filter_upwards [ha, hb] with ω ⟨a1, a2, a3, a4, a5, a6, a7⟩ ⟨b8, b9, b10, b11, b12, b13, b14, b15⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa only [Set.mem_iInter] using a3
  · simpa only [Set.mem_iInter] using a4
  · simpa only [Set.mem_iInter] using a5
  · simpa only [Set.mem_iInter] using a6
  · simpa only [Set.mem_iInter] using a7
  · simpa only [Set.mem_iInter] using b8
  · simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using b9
  · simpa only [Set.mem_iInter] using b10
  · simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using b11
  · simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using b12
  · simpa only [Set.mem_iInter] using b13
  · simpa only [Set.mem_iInter] using b14
  · simpa only [Set.mem_iInter] using b15

/-- Full-measure Borel subset of `TotalSpec μ D P` collected across all Type `I_d` summands. -/
def goodSpecSet : Set (TotalSpec μ D P) :=
  {x | x.2 ∈ goodFiberSet μ D P x.1}

lemma measurableSet_goodSpecSet : MeasurableSet (goodSpecSet μ D P) := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro d
  exact measurableSet_goodFiberSet μ D P d

/-- Standard Borel space of good spectral points supporting pointwise irreducible fiber
representations. -/
abbrev GoodSpec : Type u := {x : TotalSpec μ D P // x ∈ goodSpecSet μ D P}

instance instStandardBorelSpaceGoodSpec : StandardBorelSpace (GoodSpec μ D P) :=
  (measurableSet_goodSpecSet μ D P).standardBorel

section GoodFiberAccessors

variable {μ D P} {d : Option ℕ} {ω : CenterSpec μ D P d}

lemma good_z_eq_one (h : ω ∈ goodFiberSet μ D P d) :
    ω ⟨D.z d, z_mem_centerAlg μ D P d⟩ = 1 :=
  h.1.1.1.1.1.1.1.1.1.1.1.1.1.1

lemma good_bound_one (h : ω ∈ goodFiberSet μ D P d) :
    ω ∈ boundSet μ D P d 1 (opStarAlg μ D P).one_mem :=
  h.1.1.1.1.1.1.1.1.1.1.1.1.1.2

lemma good_bound_leftRegularRep (h : ω ∈ goodFiberSet μ D P d) (g : P.G0) :
    ω ∈ boundSet μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) :=
  Set.mem_iInter.mp h.1.1.1.1.1.1.1.1.1.1.1.1.2 g

lemma good_mulCompat_leftRegularRep (h : ω ∈ goodFiberSet μ D P d) (g₁ g₂ : P.G0) :
    ω ∈ mulCompatSet μ D P d (leftRegularRep_mem_opStarAlg μ D P g₁)
      (leftRegularRep_mem_opStarAlg μ D P g₂) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp h.1.1.1.1.1.1.1.1.1.1.1.2 g₁) g₂

lemma good_bound_sub_leftRegularRep (h : ω ∈ goodFiberSet μ D P d) (g₁ g₂ : P.G0) :
    ω ∈ boundSet μ D P d ((leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) -
      leftRegularRep μ (g₂ : G))
      ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
        (leftRegularRep_mem_opStarAlg μ D P g₂)) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp h.1.1.1.1.1.1.1.1.1.1.2 g₁) g₂

lemma good_bound_leftConvOp (h : ω ∈ goodFiberSet μ D P d) (k : ℕ) :
    ω ∈ boundSet μ D P d (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k) :=
  Set.mem_iInter.mp h.1.1.1.1.1.1.1.1.1.2 k

lemma good_mulCompat_sub_uApprox (h : ω ∈ goodFiberSet μ D P d) (g₁ g₂ : P.G0) (m : ℕ) :
    ω ∈ mulCompatSet μ D P d
      ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
        (leftRegularRep_mem_opStarAlg μ D P g₂))
      (leftConvOp_mem_opStarAlg μ D P (2 * m)) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h.1.1.1.1.1.1.1.1.2 g₁) g₂) m

lemma good_bound_unitSeq (h : ω ∈ goodFiberSet μ D P d) (i j : DimIdx d) (m : ℕ) :
    ω ∈ boundSet μ D P d (unitSeq μ D P d i j m) (unitSeq_mem_opStarAlg μ D P d i j m) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h.1.1.1.1.1.1.1.2 i) j) m

lemma good_tendsto_unitSeq (h : ω ∈ goodFiberSet μ D P d) (i j k : DimIdx d) :
    Tendsto (fun m ↦ fiberOp μ D P d (unitSeq μ D P d i j m)
      (unitSeq_mem_opStarAlg μ D P d i j m) ω (fiberVec d k))
      atTop (𝓝 (rankOneOp d i j (fiberVec d k))) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h.1.1.1.1.1.1.2 i) j) k

lemma good_bound_genSeq (h : ω ∈ goodFiberSet μ D P d) (n m : ℕ) :
    ω ∈ boundSet μ D P d (genSeq μ D P d n m) (genSeq_mem_opStarAlg μ D P d n m) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp h.1.1.1.1.1.2 n) m

lemma good_tendsto_genSeq (h : ω ∈ goodFiberSet μ D P d) (n : ℕ) (k : DimIdx d) :
    Tendsto (fun m ↦ fiberOp μ D P d (genSeq μ D P d n m)
      (genSeq_mem_opStarAlg μ D P d n m) ω (fiberVec d k))
      atTop (𝓝 ((ω (centerGenSeq μ D P d n) • ContinuousLinearMap.id ℂ (FiberSpace d))
        (fiberVec d k))) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp h.1.1.1.1.2 n) k

lemma good_tendsto_uSub (h : ω ∈ goodFiberSet μ D P d) (j : DimIdx d) :
    Tendsto (fun m ↦ fiberOp μ D P d (leftConvOp μ (P.A0 (2 * uSub μ D P d m)))
      (leftConvOp_mem_opStarAlg μ D P (2 * uSub μ D P d m)) ω (fiberVec d j))
      atTop (𝓝 (fiberVec d j)) :=
  Set.mem_iInter.mp h.1.1.1.2 j

lemma good_bound_riemannOp (h : ω ∈ goodFiberSet μ D P d) (k m n : ℕ) :
    ω ∈ boundSet μ D P d (riemannOp μ D P k m n) (riemannOp_mem_opStarAlg μ D P k m n) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h.1.1.2 k) m) n

lemma good_bound_sub_riemannOp (h : ω ∈ goodFiberSet μ D P d) (k m n : ℕ) :
    ω ∈ boundSet μ D P d (leftConvOp μ (P.A0 k) - riemannOp μ D P k m n)
      ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
        (riemannOp_mem_opStarAlg μ D P k m n)) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h.1.2 k) m) n

lemma good_mulCompat_sub_riemannOp (h : ω ∈ goodFiberSet μ D P d) (k m n : ℕ) :
    ω ∈ mulCompatSet μ D P d
      ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
        (riemannOp_mem_opStarAlg μ D P k m n))
      (leftConvOp_mem_opStarAlg μ D P (2 * m)) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h.2 k) m) n

end GoodFiberAccessors

end GoodSpectrum

end Plancherel

end TopologicalGroup


