module

public import PaperLib.Analysis.SchauderFrame.Besselian
public import PaperLib.Analysis.SchauderFrame.Unconditional
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Unconditional Basis Criteria, Besselian Schauder Frames, and Coordinate Banach Lattices

Bounded-multiplier tail criteria for unconditionally convergent series in Banach spaces, the
theorem that every unconditional Schauder frame of a Banach space is a Besselian Schauder frame,
Singer's weak-absolute summability criterion characterizing unconditional Schauder bases among
total biorthogonal families, and the vector-lattice and Banach-lattice structures induced by the
coordinatewise order of an unconditional (`1`-unconditional) Schauder basis on a real Banach space.

## Main definitions

* `PaperLib.UnconditionalSchauderBasis.ofSummableDualMul`: construction of an unconditional Schauder
  basis from a total biorthogonal family satisfying Singer's weak-absolute summability criterion.
* `PaperLib.UnconditionalSchauderBasis.IsCoordSolid`,
  `PaperLib.UnconditionalSchauderBasis.coordSign`,
  `PaperLib.UnconditionalSchauderBasis.absCoord`: coordinatewise solidity (`1`-unconditionality),
  bounded coordinate-sign multipliers, and the coordinatewise modulus operator on a real Banach
  space.
* `PaperLib.UnconditionalSchauderBasis.CoordOrdered`: type wrapper equipping a real Banach space
  `G` with the coordinatewise partial order and Riesz-space lattice operations along an
  unconditional Schauder basis `b`, together with `CoordOrdered.equiv`,
  `CoordOrdered.linearIsometryEquiv`, `IsOrderedAddMonoid`, `PosSMulMono`, `IsOrderedModule`,
  and `CoordOrdered.hasSolidNorm`.
* `PaperLib.UnconditionalSchauderBasis.standardPlanarBasis`,
  `PaperLib.UnconditionalSchauderBasis.skewedPlanarBasis`,
  `PaperLib.UnconditionalSchauderBasis.skewedPlanarVecX`,
  `PaperLib.UnconditionalSchauderBasis.skewedPlanarVecY`: orthonormal planar benchmark and skewed
  planar sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.NormedSpace.summable_iff_forall_finset_tail_norm_smul_lt`,
  `PaperLib.NormedSpace.summable_iff_forall_pos_finset_gt_norm_smul_lt`: bounded-multiplier tail
  criteria for unconditional summability of sequences in real or complex Banach spaces.
* `PaperLib.NormedSpace.IsKunconditionalSchauderFrame.isBesselianPairWith`,
  `PaperLib.NormedSpace.IsUnconditionalSchauderFrame.isBesselianSchauderFrame`: every
  `K`-unconditional Schauder frame is a quantitative Besselian pair with constant `K`, and every
  unconditional Schauder frame of a Banach space is a Besselian Schauder frame.
* `PaperLib.NormedSpace.hasSum_unconditionalBasis_iff_summable_norm_mul`: Singer's unconditional
  basis criterion for total biorthogonal systems in Banach spaces.
* `PaperLib.UnconditionalSchauderBasis.ext_coord`,
  `PaperLib.UnconditionalSchauderBasis.norm_coordSign_le_one`,
  `PaperLib.UnconditionalSchauderBasis.coord_absCoord`,
  `PaperLib.UnconditionalSchauderBasis.hasSum_absCoord`: coordinate extensionality and
  properties of the coordinatewise modulus operator.
* `PaperLib.UnconditionalSchauderBasis.CoordOrdered.hasSolidNorm`,
  `PaperLib.UnconditionalSchauderBasis.isCoordSolid_standardPlanarBasis`,
  `PaperLib.UnconditionalSchauderBasis.hasSolidNorm_coordOrdered_standardPlanarBasis`,
  `PaperLib.UnconditionalSchauderBasis.not_hasSolidNorm_coordOrdered_skewedPlanarBasis`,
  `PaperLib.UnconditionalSchauderBasis.not_isCoordSolid_skewedPlanarBasis`: Banach-lattice
  solidity from `1`-unconditionality and its sharpness in `EuclideanSpace ℝ (Fin 2)`.

## References

* R. C. James, *Bases and Reflexivity of Banach Spaces*, Annals of Mathematics 52 (1950),
  518–527, DOI: 10.2307/1969430.
* L. Tzafriri, *On Banach spaces with unconditional bases*, Israel Journal of Mathematics 17
  (1974), 84–93, DOI: 10.1007/bf02756829.
* I. Edelstein and P. Wojtaszczyk, *On projections and unconditional bases in direct sums of
  Banach spaces*, Studia Mathematica 56 (1976), 263–276, DOI: 10.4064/sm-56-3-263-276.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977,
  DOI: 10.1007/978-3-642-66557-8.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II*, Springer, 1979,
  DOI: 10.1007/978-3-662-35347-9.
* J. Diestel, *Sequences and Series in Banach Spaces*, Graduate Texts in Mathematics, Springer,
  1984, DOI: 10.1007/978-1-4612-5200-9.
-/

public section

open Filter Set Topology
open scoped ENNReal lp

/-! ### Phase-alignment scalar helper -/

section PhaseAlign

private noncomputable def phaseAlign {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) : 𝕜 :=
  star w / (‖w‖ : 𝕜)

private lemma norm_phaseAlign_le_one {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) :
    ‖phaseAlign w‖ ≤ 1 := by
  by_cases hw : w = 0
  · simp [phaseAlign, hw]
  · have hpos : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    rw [phaseAlign, norm_div, norm_star, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg w),
      div_self hpos]

private lemma phaseAlign_mul_self {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) :
    phaseAlign w * w = (‖w‖ : 𝕜) := by
  by_cases hw : w = 0
  · simp [phaseAlign, hw]
  · have hpos : (‖w‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    rw [phaseAlign, div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, sq,
      mul_div_cancel_right₀ _ hpos]

end PhaseAlign

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-! ### Bounded-multiplier tail criteria for unconditional convergence -/

section BoundedMultiplierTail

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {z : ℕ → E}

/-- **Bounded-multiplier tail criterion for unconditional convergence**: a sequence `z : ℕ → E` in
a real or complex Banach space is unconditionally summable if and only if for every `ε > 0` there
exists `M : ℕ` such that every finite subset `A ⊆ {m | M ≤ m}` and every unit-bounded scalar family
`c : ℕ → 𝕜` on `A` satisfy `‖∑ m ∈ A, c m • z m‖ < ε`. -/
theorem summable_iff_forall_finset_tail_norm_smul_lt :
    Summable z ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ (A : Finset ℕ), (∀ m ∈ A, M ≤ m) →
        ∀ (c : ℕ → 𝕜), (∀ m ∈ A, ‖c m‖ ≤ 1) → ‖∑ m ∈ A, c m • z m‖ < ε := by
  constructor
  · intro hz ε hε
    obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.mp hz (ε / 5) (by positivity)
    refine ⟨F₀.sup id + 1, fun A hA c hc ↦ ?_⟩
    have hdisj : Disjoint A F₀ := Finset.disjoint_left.mpr fun m hmA hmF₀ ↦ by
      have hm1 : F₀.sup id + 1 ≤ m := hA m hmA
      have hm2 : m ≤ F₀.sup id := Finset.le_sup (f := id) hmF₀
      omega
    have hsub : ∀ u ⊆ A, ‖∑ m ∈ u, z m‖ ≤ ε / 5 := fun u hu ↦
      (hF₀ u (hdisj.mono_left hu)).le
    have hmul := TauCeti.norm_sum_smul_le_four_mul hsub zero_le_one hc
    linarith
  · intro h
    refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨Finset.range M, fun A hA ↦ ?_⟩
    have htail : ∀ m ∈ A, M ≤ m := fun m hm ↦ by
      simpa [Finset.mem_range] using Finset.disjoint_left.mp hA hm
    simpa using hM A htail (fun _ ↦ (1 : 𝕜)) fun _ _ ↦ by simp

/-- Positive-threshold variant of `summable_iff_forall_finset_tail_norm_smul_lt` choosing `M > 0`
and indexing finite subsets strictly above `M`. -/
theorem summable_iff_forall_pos_finset_gt_norm_smul_lt :
    Summable z ↔
      ∀ ε > 0, ∃ M : ℕ, 0 < M ∧ ∀ (A : Finset ℕ), (∀ m ∈ A, M < m) →
        ∀ (c : ℕ → 𝕜), (∀ m ∈ A, ‖c m‖ ≤ 1) → ‖∑ m ∈ A, c m • z m‖ < ε := by
  rw [summable_iff_forall_finset_tail_norm_smul_lt 𝕜]
  constructor
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    exact ⟨M + 1, Nat.succ_pos M, fun A hA ↦ hM A fun m hm ↦ by have := hA m hm; omega⟩
  · intro h ε hε
    obtain ⟨M, _, hM⟩ := h ε hε
    exact ⟨M + 1, fun A hA ↦ hM A fun m hm ↦ by have := hA m hm; omega⟩

end BoundedMultiplierTail

/-! ### Unconditional Schauder frames are Besselian -/

section UnconditionalImpliesBesselian

/-- Every `K`-unconditional Schauder frame in a real or complex seminormed space is a quantitative
Besselian pair with constant `K`. -/
theorem IsKunconditionalSchauderFrame.isBesselianPairWith {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {K : ℝ} {a : ℕ → E}
    {bDual : ℕ → StrongDual 𝕜 E} (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) :
    IsBesselianPairWith 𝕜 a bDual K := by
  rw [isBesselianPairWith_iff_norm_mul]
  intro x f
  let w : ℕ → 𝕜 := fun m ↦ bDual m x * f (a m)
  let θ : ℕ → 𝕜 := fun m ↦ phaseAlign (w m)
  have hfin : ∀ A : Finset ℕ, ∑ m ∈ A, ‖w m‖ ≤ K * ‖x‖ * ‖f‖ := fun A ↦ by
    have heval : f (∑ m ∈ A, (θ m * bDual m x) • a m) = ((∑ m ∈ A, ‖w m‖ : ℝ) : 𝕜) := by
      rw [map_sum, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_assoc]
      exact phaseAlign_mul_self (w m)
    have hnonneg : 0 ≤ ∑ m ∈ A, ‖w m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ∑ m ∈ A, ‖w m‖
        = ‖((∑ m ∈ A, ‖w m‖ : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg hnonneg]
      _ = ‖f (∑ m ∈ A, (θ m * bDual m x) • a m)‖ := by rw [heval]
      _ ≤ ‖f‖ * ‖∑ m ∈ A, (θ m * bDual m x) • a m‖ := f.le_opNorm _
      _ ≤ ‖f‖ * (K * ‖x‖) := mul_le_mul_of_nonneg_left
          (hf.norm_sum_mul_le A x fun m _ ↦ norm_phaseAlign_le_one (w m)) (norm_nonneg f)
      _ = K * ‖x‖ * ‖f‖ := by ring
  have hsum : Summable (fun m ↦ ‖w m‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **Unconditional Schauder frames are Besselian**: every unconditional Schauder frame of a real
or complex Banach space is a Besselian Schauder frame. -/
theorem IsUnconditionalSchauderFrame.isBesselianSchauderFrame {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {a : ℕ → E}
    {bDual : ℕ → StrongDual 𝕜 E} (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) :
    IsBesselianSchauderFrame 𝕜 a bDual := by
  obtain ⟨K, hK⟩ := hf.exists_isKunconditionalSchauderFrame
  rw [isBesselianSchauderFrame_iff]
  exact ⟨hf.isSchauderFrame, (IsKunconditionalSchauderFrame.isBesselianPairWith hK).isBesselianPair⟩

end UnconditionalImpliesBesselian

/-! ### Singer's unconditional basis criterion -/

section SingerCriterion

variable {𝕜 G I : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- **Singer's unconditional basis criterion**: for a biorthogonal and total family
`((z i, hDual i))_{i : I}` in a real or complex Banach space `G`, the series
`∑ i, hDual i x • z i` converges unconditionally to `x` for every `x : G` if and only if
`i ↦ ‖hDual i x * f (z i)‖` is summable for all `x : G` and `f : StrongDual 𝕜 G`. -/
theorem hasSum_unconditionalBasis_iff_summable_norm_mul {z : I → G}
    {hDual : I → StrongDual 𝕜 G}
    (hortho : ∀ i j : I,
      hDual i (z j) = @Pi.single I (fun _ ↦ 𝕜) _ (Classical.typeDecidableEq I) j (1 : 𝕜) i)
    (hdense : Dense (Submodule.span 𝕜 (Set.range z) : Set G)) :
    (∀ x : G, HasSum (fun i ↦ hDual i x • z i) x) ↔
      ∀ (x : G) (f : StrongDual 𝕜 G), Summable (fun i ↦ ‖hDual i x * f (z i)‖) := by
  classical
  constructor
  · intro hexp x f
    let b : UnconditionalSchauderBasis I 𝕜 G :=
      { basis := z, coord := hDual, ortho := hortho, expansion := hexp }
    let w : I → 𝕜 := fun i ↦ hDual i x * f (z i)
    let θ : I → 𝕜 := fun i ↦ phaseAlign (w i)
    have hfin : ∀ A : Finset I,
        ∑ i ∈ A, ‖w i‖ ≤ 4 * 1 * (b.nnNormProjBound : ℝ) * ‖x‖ * ‖f‖ := fun A ↦ by
      have heval : f (∑ i ∈ A, θ i • b.coord i x • b i) = ((∑ i ∈ A, ‖w i‖ : ℝ) : 𝕜) := by
        rw [map_sum, RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [b, map_smul, smul_eq_mul]
        exact phaseAlign_mul_self (w i)
      have hnonneg : 0 ≤ ∑ i ∈ A, ‖w i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hmul := b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound A zero_le_one
        (a := θ) (fun i _ ↦ norm_phaseAlign_le_one (w i)) x
      calc ∑ i ∈ A, ‖w i‖
          = ‖((∑ i ∈ A, ‖w i‖ : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg hnonneg]
        _ = ‖f (∑ i ∈ A, θ i • b.coord i x • b i)‖ := by rw [heval]
        _ ≤ ‖f‖ * ‖∑ i ∈ A, θ i • b.coord i x • b i‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (4 * 1 * (b.nnNormProjBound : ℝ) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hmul (norm_nonneg f)
        _ = 4 * 1 * (b.nnNormProjBound : ℝ) * ‖x‖ * ‖f‖ := by ring
    exact summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  · intro hsumm
    let P : Finset I → G →L[𝕜] G := fun A ↦ ∑ i ∈ A, (hDual i).smulRight (z i)
    have hP_apply (A : Finset I) (y : G) : P A y = ∑ i ∈ A, hDual i y • z i := by
      simp [P]
    have hP_pt : ∀ x : G, ∃ Cx : ℝ, ∀ A : Finset I, ‖P A x‖ ≤ Cx := fun x ↦ by
      let T : Finset I → StrongDual 𝕜 G →L[𝕜] ℓ^1(I, 𝕜) := fun A ↦
        ∑ i ∈ A, (lp.singleContinuousLinearMap 𝕜 (fun _ : I ↦ 𝕜) 1 i).comp
          (hDual i x • ContinuousLinearMap.apply 𝕜 𝕜 (z i))
      have hT_apply (A : Finset I) (f : StrongDual 𝕜 G) :
          T A f = ∑ i ∈ A, lp.single (E := fun _ : I ↦ 𝕜) 1 i (hDual i x * f (z i)) := by
        simp only [T, sum_apply, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.apply_apply,
          lp.singleContinuousLinearMap_apply, smul_eq_mul]
      have hT_norm (A : Finset I) (f : StrongDual 𝕜 G) :
          ‖T A f‖ = ∑ i ∈ A, ‖hDual i x * f (z i)‖ := by
        rw [hT_apply]
        simpa [norm_mul] using lp.norm_sum_single (E := fun _ : I ↦ 𝕜) (p := 1) (by simp)
          (fun i ↦ hDual i x * f (z i)) A
      have hT_pt : ∀ f : StrongDual 𝕜 G, ∃ B : ℝ, ∀ A : Finset I, ‖T A f‖ ≤ B := fun f ↦
        ⟨∑' i, ‖hDual i x * f (z i)‖, fun A ↦ by
          rw [hT_norm]
          exact (hsumm x f).sum_le_tsum A fun _ _ ↦ norm_nonneg _⟩
      obtain ⟨Cx, hCx⟩ := banach_steinhaus (g := T) hT_pt
      have hCx0 : 0 ≤ Cx := (norm_nonneg (T ∅)).trans (hCx ∅)
      refine ⟨Cx, fun A ↦ norm_le_dual_bound 𝕜 (P A x) hCx0 fun f ↦ ?_⟩
      calc ‖f (P A x)‖
          = ‖∑ i ∈ A, hDual i x * f (z i)‖ := by
              rw [hP_apply, map_sum]
              refine congrArg norm (Finset.sum_congr rfl fun i _ ↦ ?_)
              rw [map_smul, smul_eq_mul]
        _ ≤ ∑ i ∈ A, ‖hDual i x * f (z i)‖ := norm_sum_le _ _
        _ = ‖T A f‖ := (hT_norm A f).symm
        _ ≤ ‖T A‖ * ‖f‖ := (T A).le_opNorm f
        _ ≤ Cx * ‖f‖ := mul_le_mul_of_nonneg_right (hCx A) (norm_nonneg f)
    obtain ⟨M, hM⟩ := banach_steinhaus (g := P) hP_pt
    have hspan : ∀ w ∈ (Submodule.span 𝕜 (Set.range z) : Set G),
        Tendsto (fun A : Finset I ↦ P A w) atTop (𝓝 (ContinuousLinearMap.id 𝕜 G w)) := by
      intro w hw
      change w ∈ Submodule.span 𝕜 (Set.range z) at hw
      induction hw using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨j, rfl⟩ := hu
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop {j}] with A hA
        have hj : j ∈ A := Finset.singleton_subset_iff.mp hA
        rw [ContinuousLinearMap.id_apply, hP_apply, Finset.sum_eq_single j]
        · rw [hortho, Pi.single_eq_same, one_smul]
        · intro i _ hij; rw [hortho]; simp [hij]
        · intro hj'; exact absurd hj hj'
      | zero => simp
      | add u v _ _ hu hv =>
        simpa only [map_add, ContinuousLinearMap.id_apply] using hu.add hv
      | smul c u _ hu =>
        simpa only [map_smul, ContinuousLinearMap.id_apply] using hu.const_smul c
    intro x
    simpa only [HasSum, SummationFilter.unconditional_filter, hP_apply,
      ContinuousLinearMap.id_apply] using
      ContinuousLinearMap.tendsto_apply_of_dense hdense (Eventually.of_forall hM) hspan x

end SingerCriterion

end PaperLib.NormedSpace

namespace PaperLib.UnconditionalSchauderBasis

open _root_.UnconditionalSchauderBasis

/-! ### Constructing an unconditional Schauder basis via Singer's criterion -/

section OfSummableDualMul

variable {I 𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- Construct an `UnconditionalSchauderBasis I 𝕜 G` of a real or complex Banach space `G` from a
total biorthogonal family `(z, hDual)` satisfying Singer's weak-absolute summability condition
`∀ x f, Summable (fun i ↦ ‖hDual i x * f (z i)‖)`. -/
def ofSummableDualMul {z : I → G} {hDual : I → StrongDual 𝕜 G}
    (hortho : ∀ i j : I,
      hDual i (z j) = @Pi.single I (fun _ ↦ 𝕜) _ (Classical.typeDecidableEq I) j (1 : 𝕜) i)
    (hdense : Dense (Submodule.span 𝕜 (Set.range z) : Set G))
    (hsumm : ∀ (x : G) (f : StrongDual 𝕜 G), Summable (fun i ↦ ‖hDual i x * f (z i)‖)) :
    UnconditionalSchauderBasis I 𝕜 G where
  basis := z
  coord := hDual
  ortho := hortho
  expansion :=
    (PaperLib.NormedSpace.hasSum_unconditionalBasis_iff_summable_norm_mul hortho hdense).mpr hsumm

@[simp, grind =]
theorem ofSummableDualMul_apply {z : I → G} {hDual : I → StrongDual 𝕜 G}
    (hortho : ∀ i j : I,
      hDual i (z j) = @Pi.single I (fun _ ↦ 𝕜) _ (Classical.typeDecidableEq I) j (1 : 𝕜) i)
    (hdense : Dense (Submodule.span 𝕜 (Set.range z) : Set G))
    (hsumm : ∀ (x : G) (f : StrongDual 𝕜 G), Summable (fun i ↦ ‖hDual i x * f (z i)‖))
    (i : I) :
    ofSummableDualMul hortho hdense hsumm i = z i := by
  rfl

@[simp, grind =]
theorem ofSummableDualMul_coord {z : I → G} {hDual : I → StrongDual 𝕜 G}
    (hortho : ∀ i j : I,
      hDual i (z j) = @Pi.single I (fun _ ↦ 𝕜) _ (Classical.typeDecidableEq I) j (1 : 𝕜) i)
    (hdense : Dense (Submodule.span 𝕜 (Set.range z) : Set G))
    (hsumm : ∀ (x : G) (f : StrongDual 𝕜 G), Summable (fun i ↦ ‖hDual i x * f (z i)‖)) :
    (ofSummableDualMul hortho hdense hsumm).coord = hDual := by
  rfl

end OfSummableDualMul

/-! ### Coordinate extensionality, coordinatewise solidity, and coordinate modulus -/

section CoordExt

variable {I 𝕜 G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  (b : UnconditionalSchauderBasis I 𝕜 G)

/-- Two vectors in a normed space with an unconditional Schauder basis are equal if and only if
all their basis coordinates coincide. -/
theorem ext_coord {x y : G} (h : ∀ i : I, b.coord i x = b.coord i y) : x = y := by
  have hzero : (fun i : I ↦ b.coord i (x - y) • b i) = 0 := by
    ext i
    simp [map_sub, sub_eq_zero.mpr (h i)]
  exact sub_eq_zero.mp ((b.expansion (x - y)).unique (hzero ▸ hasSum_zero))

end CoordExt

section SolidAndModulus

variable {I G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An unconditional Schauder basis `b` of a real normed space `G` is *coordinatewise solid*
(`1`-unconditional) if coordinatewise modulus domination `∀ i, |b.coord i x| ≤ |b.coord i y|`
implies `‖x‖ ≤ ‖y‖`. -/
def IsCoordSolid (b : UnconditionalSchauderBasis I ℝ G) : Prop :=
  ∀ x y : G, (∀ i : I, |b.coord i x| ≤ |b.coord i y|) → ‖x‖ ≤ ‖y‖

lemma isCoordSolid_def {b : UnconditionalSchauderBasis I ℝ G} :
    IsCoordSolid b ↔ ∀ x y : G, (∀ i : I, |b.coord i x| ≤ |b.coord i y|) → ‖x‖ ≤ ‖y‖ := by
  rfl

@[grind =]
lemma isCoordSolid_iff {b : UnconditionalSchauderBasis I ℝ G} :
    IsCoordSolid b ↔ ∀ x y : G, (∀ i : I, |b.coord i x| ≤ |b.coord i y|) → ‖x‖ ≤ ‖y‖ := by
  rfl

/-- Bounded coordinate-sign sequence `i ↦ if 0 ≤ b.coord i w then 1 else -1` in `ℓ^∞(I, ℝ)`. -/
noncomputable def coordSign (b : UnconditionalSchauderBasis I ℝ G) (w : G) : ℓ^∞(I, ℝ) :=
  ⟨fun i ↦ if 0 ≤ b.coord i w then (1 : ℝ) else -1,
    memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; dsimp; split_ifs <;> simp⟩⟩

lemma coordSign_def (b : UnconditionalSchauderBasis I ℝ G) (w : G) (i : I) :
    coordSign b w i = if 0 ≤ b.coord i w then (1 : ℝ) else -1 := by
  rfl

@[simp, grind =]
lemma coordSign_apply (b : UnconditionalSchauderBasis I ℝ G) (w : G) (i : I) :
    coordSign b w i = if 0 ≤ b.coord i w then (1 : ℝ) else -1 := by
  rfl

/-- Every coordinate-sign sequence has `ℓ^∞` norm at most `1`. -/
theorem norm_coordSign_le_one (b : UnconditionalSchauderBasis I ℝ G) (w : G) :
    ‖coordSign b w‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun i ↦ by
    rw [coordSign_apply]
    split_ifs <;> simp

section Complete

variable [CompleteSpace G] (b : UnconditionalSchauderBasis I ℝ G)

/-- Coordinatewise modulus `m(w) = ∑' i, |b.coord i w| • b i` of `w : G` along an unconditional
Schauder basis `b` of a real Banach space, realized via the bounded-multiplier operator
`b.multiplier (coordSign b w) w`. -/
noncomputable def absCoord (w : G) : G :=
  b.multiplier (coordSign b w) w

lemma absCoord_def (w : G) : absCoord b w = b.multiplier (coordSign b w) w := by
  rfl

@[simp, grind =]
theorem coord_absCoord (i : I) (w : G) : b.coord i (absCoord b w) = |b.coord i w| := by
  rw [absCoord_def, b.coord_multiplier, coordSign_apply]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- The series `i ↦ |b.coord i w| • b i` converges unconditionally in `G` to `absCoord b w`. -/
theorem hasSum_absCoord (w : G) : HasSum (fun i ↦ |b.coord i w| • b i) (absCoord b w) := by
  have hterm : (fun i ↦ |b.coord i w| • b i) =
      fun i ↦ coordSign b w i • b.coord i w • b i := by
    ext i
    rw [smul_smul, coordSign_apply]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  rw [hterm]
  exact b.hasSum_multiplier (coordSign b w) w

@[simp, grind =]
theorem absCoord_zero : absCoord b 0 = 0 := by
  simp [absCoord_def]

@[simp, grind =]
theorem absCoord_neg (w : G) : absCoord b (-w) = absCoord b w :=
  ext_coord b fun i ↦ by simp

private lemma coord_half_add_absCoord (i : I) (u v : G) :
    b.coord i ((1 / 2 : ℝ) • (u + v + absCoord b (u - v))) =
      max (b.coord i u) (b.coord i v) := by
  simp only [map_smul, map_add, map_sub, coord_absCoord, smul_eq_mul]
  rcases le_total (b.coord i u) (b.coord i v) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma coord_half_sub_absCoord (i : I) (u v : G) :
    b.coord i ((1 / 2 : ℝ) • (u + v - absCoord b (u - v))) =
      min (b.coord i u) (b.coord i v) := by
  simp only [map_smul, map_add, map_sub, coord_absCoord, smul_eq_mul]
  rcases le_total (b.coord i u) (b.coord i v) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

end Complete

end SolidAndModulus

/-! ### Coordinate-ordered vector lattice and Banach lattice wrapper `CoordOrdered` -/

/-- Type wrapper equipping a real normed space `G` with the coordinatewise order and (when `G` is
complete) the Riesz-space lattice structure induced by an unconditional Schauder basis `b`. -/
@[ext]
structure CoordOrdered {I G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : UnconditionalSchauderBasis I ℝ G) where
  /-- Underlying vector in `G`. -/
  toVal : G

namespace CoordOrdered

section NormedAndOrder

variable {I G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (b : UnconditionalSchauderBasis I ℝ G)

/-- Canonical bijection between `CoordOrdered b` and `G`. -/
def equiv : CoordOrdered b ≃ G where
  toFun := toVal
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma equiv_def (x : CoordOrdered b) : equiv b x = x.toVal := by rfl

@[simp, grind =]
lemma equiv_apply (x : CoordOrdered b) : equiv b x = x.toVal := by rfl

@[simp, grind =]
lemma equiv_symm_apply (x : G) : (equiv b).symm x = ⟨x⟩ := by rfl

/-- Normed additive commutative group structure on `CoordOrdered b` inherited isometrically from
`G` via `toVal`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (CoordOrdered b) where
  zero := ⟨0⟩
  add x y := ⟨x.toVal + y.toVal⟩
  neg x := ⟨-x.toVal⟩
  sub x y := ⟨x.toVal - y.toVal⟩
  nsmul n x := ⟨n • x.toVal⟩
  zsmul n x := ⟨n • x.toVal⟩
  add_assoc x y z := CoordOrdered.ext (add_assoc x.toVal y.toVal z.toVal)
  zero_add x := CoordOrdered.ext (zero_add x.toVal)
  add_zero x := CoordOrdered.ext (add_zero x.toVal)
  nsmul_zero x := CoordOrdered.ext (zero_nsmul x.toVal)
  nsmul_succ n x := CoordOrdered.ext (succ_nsmul x.toVal n)
  sub_eq_add_neg x y := CoordOrdered.ext (sub_eq_add_neg x.toVal y.toVal)
  zsmul_zero' x := CoordOrdered.ext (zero_zsmul x.toVal)
  zsmul_succ' n x := CoordOrdered.ext (SubNegMonoid.zsmul_succ' n x.toVal)
  zsmul_neg' n x := CoordOrdered.ext (SubNegMonoid.zsmul_neg' n x.toVal)
  neg_add_cancel x := CoordOrdered.ext (neg_add_cancel x.toVal)
  add_comm x y := CoordOrdered.ext (add_comm x.toVal y.toVal)
  norm x := ‖x.toVal‖
  dist x y := dist x.toVal y.toVal
  dist_self x := dist_self x.toVal
  dist_comm x y := dist_comm x.toVal y.toVal
  dist_triangle x y z := dist_triangle x.toVal y.toVal z.toVal
  edist_dist x y := edist_dist x.toVal y.toVal
  eq_of_dist_eq_zero h := CoordOrdered.ext (eq_of_dist_eq_zero h)
  dist_eq x y := dist_eq_norm_neg_add x.toVal y.toVal

variable {b} in
@[simp, grind =] lemma toVal_zero : (0 : CoordOrdered b).toVal = 0 := by rfl

variable {b} in
@[simp, grind =] lemma toVal_add (x y : CoordOrdered b) :
    (x + y).toVal = x.toVal + y.toVal := by rfl

variable {b} in
@[simp, grind =] lemma toVal_neg (x : CoordOrdered b) : (-x).toVal = -x.toVal := by rfl

variable {b} in
@[simp, grind =] lemma toVal_sub (x y : CoordOrdered b) :
    (x - y).toVal = x.toVal - y.toVal := by rfl

variable {b} in
@[simp, grind =] lemma toVal_nsmul (n : ℕ) (x : CoordOrdered b) :
    (n • x).toVal = n • x.toVal := by rfl

variable {b} in
@[simp, grind =] lemma toVal_zsmul (n : ℤ) (x : CoordOrdered b) :
    (n • x).toVal = n • x.toVal := by rfl

variable {b} in
@[simp, grind =] lemma norm_toVal (x : CoordOrdered b) : ‖x.toVal‖ = ‖x‖ := by rfl

variable {b} in
@[simp, grind =] lemma norm_mk (x : G) : ‖(⟨x⟩ : CoordOrdered b)‖ = ‖x‖ := by rfl

/-- Normed `ℝ`-vector space structure on `CoordOrdered b` inherited from `G`. -/
instance instNormedSpace : NormedSpace ℝ (CoordOrdered b) where
  smul r x := ⟨r • x.toVal⟩
  one_smul x := CoordOrdered.ext (one_smul ℝ x.toVal)
  mul_smul r s x := CoordOrdered.ext (mul_smul r s x.toVal)
  smul_zero r := CoordOrdered.ext (smul_zero r)
  smul_add r x y := CoordOrdered.ext (smul_add r x.toVal y.toVal)
  add_smul r s x := CoordOrdered.ext (add_smul r s x.toVal)
  zero_smul x := CoordOrdered.ext (zero_smul ℝ x.toVal)
  norm_smul_le r x := by
    change ‖r • x.toVal‖ ≤ ‖r‖ * ‖x.toVal‖
    exact norm_smul_le r x.toVal

variable {b} in
@[simp, grind =] lemma toVal_smul (r : ℝ) (x : CoordOrdered b) :
    (r • x).toVal = r • x.toVal := by rfl

/-- Canonical `ℝ`-linear isometric equivalence `CoordOrdered b ≃ₗᵢ[ℝ] G`. -/
def linearIsometryEquiv : CoordOrdered b ≃ₗᵢ[ℝ] G where
  toFun := toVal
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := by rfl

lemma linearIsometryEquiv_def (x : CoordOrdered b) : linearIsometryEquiv b x = x.toVal := by rfl

@[simp, grind =]
lemma linearIsometryEquiv_apply (x : CoordOrdered b) : linearIsometryEquiv b x = x.toVal := by rfl

@[simp, grind =]
lemma linearIsometryEquiv_symm_apply (x : G) : (linearIsometryEquiv b).symm x = ⟨x⟩ := by rfl

/-- `CoordOrdered b` is a Banach space whenever `G` is complete. -/
instance instCompleteSpace [CompleteSpace G] : CompleteSpace (CoordOrdered b) := by
  let e : G ≃ᵤ CoordOrdered b :=
    { (linearIsometryEquiv b).symm.toEquiv with
      uniformContinuous_toFun := (linearIsometryEquiv b).symm.isometry.uniformContinuous
      uniformContinuous_invFun := (linearIsometryEquiv b).isometry.uniformContinuous }
  exact e.completeSpace_iff.mp inferInstance

/-- Coordinatewise partial order `x ≤ y ↔ ∀ i, b.coord i x.toVal ≤ b.coord i y.toVal` on
`CoordOrdered b`, with antisymmetry proved from the unconditional expansion of `x - y`. -/
instance instPartialOrder : PartialOrder (CoordOrdered b) where
  le x y := ∀ i : I, b.coord i x.toVal ≤ b.coord i y.toVal
  le_refl _ _ := le_rfl
  le_trans _ _ _ hxy hyz i := (hxy i).trans (hyz i)
  le_antisymm x y hxy hyx := CoordOrdered.ext <|
    ext_coord b fun i ↦ le_antisymm (hxy i) (hyx i)

variable {b} in
lemma le_def {x y : CoordOrdered b} :
    x ≤ y ↔ ∀ i : I, b.coord i x.toVal ≤ b.coord i y.toVal := by
  rfl

variable {b} in
@[grind =]
lemma le_iff {x y : CoordOrdered b} :
    x ≤ y ↔ ∀ i : I, b.coord i x.toVal ≤ b.coord i y.toVal := by
  rfl

/-- Translation invariance of the coordinatewise partial order on `CoordOrdered b`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (CoordOrdered b) where
  add_le_add_left x y hxy z i := by
    simp only [toVal_add, map_add]
    linarith [hxy i]

/-- Compatibility of the coordinatewise order with nonnegative real scalar multiplication. -/
instance instPosSMulMono : PosSMulMono ℝ (CoordOrdered b) where
  smul_le_smul_of_nonneg_left r hr x y hxy i := by
    simp only [toVal_smul, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hxy i) hr

/-- Ordered `ℝ`-module instance on `CoordOrdered b`. -/
instance instIsOrderedModule : IsOrderedModule ℝ (CoordOrdered b) where

end NormedAndOrder

section LatticeAndSolid

variable {I G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  (b : UnconditionalSchauderBasis I ℝ G)

/-- Vector-lattice (Riesz-space) structure on `CoordOrdered b`, with supremum and infimum defined
via the bounded-multiplier coordinate modulus `absCoord b (x.toVal - y.toVal)`. -/
noncomputable instance instLattice : Lattice (CoordOrdered b) where
  sup x y := ⟨(1 / 2 : ℝ) • (x.toVal + y.toVal + absCoord b (x.toVal - y.toVal))⟩
  le_sup_left x y i := by
    change b.coord i x.toVal ≤
      b.coord i ((1 / 2 : ℝ) • (x.toVal + y.toVal + absCoord b (x.toVal - y.toVal)))
    rw [coord_half_add_absCoord]
    exact le_max_left _ _
  le_sup_right x y i := by
    change b.coord i y.toVal ≤
      b.coord i ((1 / 2 : ℝ) • (x.toVal + y.toVal + absCoord b (x.toVal - y.toVal)))
    rw [coord_half_add_absCoord]
    exact le_max_right _ _
  sup_le x y z hxz hyz i := by
    change b.coord i ((1 / 2 : ℝ) • (x.toVal + y.toVal + absCoord b (x.toVal - y.toVal))) ≤
      b.coord i z.toVal
    rw [coord_half_add_absCoord]
    exact max_le (hxz i) (hyz i)
  inf x y := ⟨(1 / 2 : ℝ) • (x.toVal + y.toVal - absCoord b (x.toVal - y.toVal))⟩
  inf_le_left x y i := by
    change b.coord i ((1 / 2 : ℝ) • (x.toVal + y.toVal - absCoord b (x.toVal - y.toVal))) ≤
      b.coord i x.toVal
    rw [coord_half_sub_absCoord]
    exact min_le_left _ _
  inf_le_right x y i := by
    change b.coord i ((1 / 2 : ℝ) • (x.toVal + y.toVal - absCoord b (x.toVal - y.toVal))) ≤
      b.coord i y.toVal
    rw [coord_half_sub_absCoord]
    exact min_le_right _ _
  le_inf x y z hxy hxz i := by
    change b.coord i x.toVal ≤
      b.coord i ((1 / 2 : ℝ) • (y.toVal + z.toVal - absCoord b (y.toVal - z.toVal)))
    rw [coord_half_sub_absCoord]
    exact le_min (hxy i) (hxz i)

variable {b} in
lemma toVal_sup (x y : CoordOrdered b) :
    (x ⊔ y).toVal = (1 / 2 : ℝ) • (x.toVal + y.toVal + absCoord b (x.toVal - y.toVal)) := by
  rfl

variable {b} in
lemma toVal_inf (x y : CoordOrdered b) :
    (x ⊓ y).toVal = (1 / 2 : ℝ) • (x.toVal + y.toVal - absCoord b (x.toVal - y.toVal)) := by
  rfl

variable {b} in
@[simp, grind =]
theorem coord_sup (i : I) (x y : CoordOrdered b) :
    b.coord i (x ⊔ y).toVal = max (b.coord i x.toVal) (b.coord i y.toVal) :=
  coord_half_add_absCoord b i x.toVal y.toVal

variable {b} in
@[simp, grind =]
theorem coord_inf (i : I) (x y : CoordOrdered b) :
    b.coord i (x ⊓ y).toVal = min (b.coord i x.toVal) (b.coord i y.toVal) :=
  coord_half_sub_absCoord b i x.toVal y.toVal

variable {b} in
@[grind =]
theorem coord_abs (i : I) (x : CoordOrdered b) :
    b.coord i |x|.toVal = |b.coord i x.toVal| := by
  change b.coord i (x ⊔ -x).toVal = |b.coord i x.toVal|
  rw [coord_sup, toVal_neg, map_neg]
  rfl

variable {b} in
@[simp, grind =]
theorem toVal_abs (x : CoordOrdered b) : |x|.toVal = absCoord b x.toVal :=
  ext_coord b fun i ↦ by rw [coord_abs, coord_absCoord]

/-- **Banach lattice induced by a `1`-unconditional Schauder basis**: if `b` is coordinatewise
solid (`IsCoordSolid b`), then `CoordOrdered b` has a solid norm (`|x| ≤ |y| → ‖x‖ ≤ ‖y‖`), making
`CoordOrdered b` a real Banach lattice. -/
theorem hasSolidNorm {b : UnconditionalSchauderBasis I ℝ G} (hb : IsCoordSolid b) :
    HasSolidNorm (CoordOrdered b) where
  solid x y hxy := by
    rw [← norm_toVal, ← norm_toVal]
    exact hb x.toVal y.toVal fun i ↦ by
      have hi := hxy i
      rwa [coord_abs, coord_abs] at hi

/-- Typeclass instance of `HasSolidNorm (CoordOrdered b)` under `[Fact (IsCoordSolid b)]`. -/
instance instHasSolidNorm [h : Fact (IsCoordSolid b)] : HasSolidNorm (CoordOrdered b) :=
  hasSolidNorm h.out

end LatticeAndSolid

end CoordOrdered

/-! ### Positive planar benchmark and skewed planar sharpness counterexample -/

section BenchmarksAndCounterexample

/-- Canonical `1`-unconditional orthonormal basis `e₀ = (1, 0)`, `e₁ = (0, 1)` of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def standardPlanarBasis :
    UnconditionalSchauderBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) where
  basis i := if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
  coord i :=
    if i = 0 then PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0
    else PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1
  ortho i j := by
    classical
    fin_cases i <;> fin_cases j <;> simp
  expansion ξ := by
    have hsum : ∑ i : Fin 2,
        ((if i = 0 then PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0
          else PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1) ξ) •
          (if i = 0 then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![0, 1]) = ξ := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_two]
    simpa only [hsum] using
      hasSum_fintype fun i : Fin 2 ↦
        ((if i = 0 then PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0
          else PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1) ξ) •
          (if i = 0 then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![0, 1])

@[simp, grind =]
theorem standardPlanarBasis_coord_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    standardPlanarBasis.coord 0 ξ = ξ 0 := by rfl

@[simp, grind =]
theorem standardPlanarBasis_coord_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    standardPlanarBasis.coord 1 ξ = ξ 1 := by rfl

/-- Positive benchmark: the standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)` is
coordinatewise solid (`1`-unconditional), hence makes `CoordOrdered standardPlanarBasis` a Banach
lattice. -/
theorem isCoordSolid_standardPlanarBasis : IsCoordSolid standardPlanarBasis := by
  intro x y hxy
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · have h0 := hxy 0
    simp only [standardPlanarBasis_coord_zero, ← Real.norm_eq_abs] at h0
    exact pow_le_pow_left₀ (norm_nonneg _) h0 2
  · have h1 := hxy 1
    simp only [standardPlanarBasis_coord_one, ← Real.norm_eq_abs] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Positive benchmark: `CoordOrdered standardPlanarBasis` satisfies `HasSolidNorm`. -/
theorem hasSolidNorm_coordOrdered_standardPlanarBasis :
    HasSolidNorm (CoordOrdered standardPlanarBasis) :=
  CoordOrdered.hasSolidNorm isCoordSolid_standardPlanarBasis

/-- Skewed unconditional basis `z₀ = (1, 0)`, `z₁ = (1, 1)` of `EuclideanSpace ℝ (Fin 2)` with
biorthogonal coordinate functionals `h₀*(ξ) = ξ 0 - ξ 1` and `h₁*(ξ) = ξ 1`. -/
noncomputable def skewedPlanarBasis :
    UnconditionalSchauderBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) where
  basis i := if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![1, 1]
  coord i :=
    if i = 0 then
      PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0 -
        PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1
    else PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1
  ortho i j := by
    classical
    fin_cases i <;> fin_cases j <;> simp
  expansion ξ := by
    have hsum : ∑ i : Fin 2,
        ((if i = 0 then
            PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0 -
              PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1
          else PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1) ξ) •
          (if i = 0 then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![1, 1]) = ξ := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_two]
    simpa only [hsum] using
      hasSum_fintype fun i : Fin 2 ↦
        ((if i = 0 then
            PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 0 -
              PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1
          else PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) 1) ξ) •
          (if i = 0 then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![1, 1])

@[simp, grind =]
theorem skewedPlanarBasis_zero :
    skewedPlanarBasis 0 = WithLp.toLp 2 ![1, 0] := by rfl

@[simp, grind =]
theorem skewedPlanarBasis_one :
    skewedPlanarBasis 1 = WithLp.toLp 2 ![1, 1] := by rfl

@[simp, grind =]
theorem skewedPlanarBasis_coord_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    skewedPlanarBasis.coord 0 ξ = ξ 0 - ξ 1 := by rfl

@[simp, grind =]
theorem skewedPlanarBasis_coord_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    skewedPlanarBasis.coord 1 ξ = ξ 1 := by rfl

/-- First sharpness test vector `x = z₀ + z₁ = (2, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def skewedPlanarVecX : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 1]

/-- Second sharpness test vector `y = z₀ - z₁ = (0, -1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def skewedPlanarVecY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -1]

lemma skewedPlanarVecX_def : skewedPlanarVecX = WithLp.toLp 2 ![2, 1] := by rfl

lemma skewedPlanarVecY_def : skewedPlanarVecY = WithLp.toLp 2 ![0, -1] := by rfl

/-- In the coordinatewise lattice of `skewedPlanarBasis`, `x = (2, 1)` and `y = (0, -1)` have the
exact same lattice modulus `|⟨x⟩| = |⟨y⟩|`. -/
theorem abs_skewedPlanarVecX_eq_abs_skewedPlanarVecY :
    (|(⟨skewedPlanarVecX⟩ : CoordOrdered skewedPlanarBasis)| :
      CoordOrdered skewedPlanarBasis) = |⟨skewedPlanarVecY⟩| := by
  apply CoordOrdered.ext
  apply ext_coord skewedPlanarBasis
  intro i
  rw [CoordOrdered.coord_abs, CoordOrdered.coord_abs]
  fin_cases i <;> norm_num [skewedPlanarVecX_def, skewedPlanarVecY_def]

/-- The Euclidean norm of `skewedPlanarVecX = (2, 1)` is `√5`. -/
theorem norm_skewedPlanarVecX : ‖skewedPlanarVecX‖ = √5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num [skewedPlanarVecX_def]

/-- The Euclidean norm of `skewedPlanarVecY = (0, -1)` is `1`. -/
theorem norm_skewedPlanarVecY : ‖skewedPlanarVecY‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num [skewedPlanarVecY_def]

/-- **Sharpness of coordinatewise solidity**: on `EuclideanSpace ℝ (Fin 2)` with the skewed
unconditional basis `z₀ = (1, 0)`, `z₁ = (1, 1)`, the coordinatewise lattice `CoordOrdered` does
not have a solid norm. -/
theorem not_hasSolidNorm_coordOrdered_skewedPlanarBasis :
    ¬ HasSolidNorm (CoordOrdered skewedPlanarBasis) := by
  intro hsolid
  have habs : (|(⟨skewedPlanarVecX⟩ : CoordOrdered skewedPlanarBasis)| :
      CoordOrdered skewedPlanarBasis) ≤ |⟨skewedPlanarVecY⟩| :=
    abs_skewedPlanarVecX_eq_abs_skewedPlanarVecY.le
  have hle : ‖skewedPlanarVecX‖ ≤ ‖skewedPlanarVecY‖ := by
    simpa only [CoordOrdered.norm_mk] using hsolid.solid habs
  rw [norm_skewedPlanarVecX, norm_skewedPlanarVecY] at hle
  have hgt : (1 : ℝ) < √5 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  linarith

/-- The skewed planar unconditional basis on `EuclideanSpace ℝ (Fin 2)` is not coordinatewise
solid (`1`-unconditional). -/
theorem not_isCoordSolid_skewedPlanarBasis : ¬ IsCoordSolid skewedPlanarBasis := fun hb ↦
  not_hasSolidNorm_coordOrdered_skewedPlanarBasis (CoordOrdered.hasSolidNorm hb)

end BenchmarksAndCounterexample

end PaperLib.UnconditionalSchauderBasis

end
