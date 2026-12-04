module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.PlancherelUnitary

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Plancherel Isometry and Equivariance on Unimodular Type I Groups

Given a Plancherel dual realization `(X, μPl, e, π)` of a second-countable unimodular Type I
locally compact Hausdorff group `(G, μ)` over a standard Borel space `X`, this module constructs
the Plancherel linear isometry
`plancherelIso : Lp ℂ 2 μ →ₗᵢ[ℂ] HSSpace hPl.isFundamentalMeasurableSeq μPl`
extending `f ↦ (x ↦ π_x(f))` from Bruhat smooth functions to all of `L²(G, μ)`, identifies it on
every `f : C_c(G, ℂ)`, and proves its equivariance with respect to the left regular representation,
right regular representation, and antiunitary involution `J`.

Surjectivity of `plancherelIso` (yielding the full unitary equivalence `plancherelEquiv`) is
established in `PlancherelSurjective.lean`.

## Main declarations

- `PaperLib.TopologicalGroup.PlancherelEquiv.plancherelIso`:
  the linear isometry `Lp ℂ 2 μ →ₗᵢ[ℂ] HSSpace hPl.isFundamentalMeasurableSeq μPl`.
- `PaperLib.TopologicalGroup.PlancherelEquiv.plancherelIso_ccToL2`:
  identification of `plancherelIso hPl (ccToL2 μ f)` with `x ↦ π_x(f)` for every `f : C_c(G, ℂ)`.
- `PaperLib.TopologicalGroup.PlancherelEquiv.leftMulHS`,
  `PaperLib.TopologicalGroup.PlancherelEquiv.rightMulHS`,
  `PaperLib.TopologicalGroup.PlancherelEquiv.adjointHS`:
  decomposable left multiplication, right multiplication, and adjoint involution on `HSSpace`.
- `PaperLib.TopologicalGroup.PlancherelEquiv.plancherelIso_leftRegularRep`,
  `PaperLib.TopologicalGroup.PlancherelEquiv.plancherelIso_rightRegularRep`,
  `PaperLib.TopologicalGroup.PlancherelEquiv.plancherelIso_invConj`:
  intertwining identities for the left/right regular actions and involution.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open _root_.TopologicalGroup _root_.TopologicalGroup.Plancherel
open PaperLib.TopologicalGroup.DirectIntegralPlancherel
open PaperLib.TopologicalGroup.PlancherelUnitary
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib
namespace TopologicalGroup
namespace PlancherelEquiv

universe u v w

/-! ### Part 1: Measurability of integrated fiber operators and `plancherelIso` -/

section PlancherelIsoSection

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type w} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

/-- Measurability of the Gram–Schmidt section `gsVec e i`. -/
lemma isMeasurableSection_gsVec {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (i : ℕ) : IsMeasurableSection e (gsVec e i) := by
  rw [← isMeasurableSection_fiberEquiv_iff he]
  have hfun : (fun x : X ↦ fiberEquiv he x (gsVec e i x)) = fiberBasis.{w, v} (gsSupport e) i :=
    funext fun x ↦ fiberEquiv_gsVec he x i
  rw [hfun]
  intro n
  have h := (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)).2 n i
  exact h

omit [T2Space G] in
/-- Exact measurability of the Gram–Schmidt matrix entry `x ↦ ⟪gsVec e i x, π_x(f)(gsVec e j x)⟫`
for every `f : C_c(G, ℂ)`. Proved by shrinking finite measurable partitions of compact `tsupport f`
and dominated convergence. -/
theorem measurable_inner_fiberOp (hPl : IsPlancherelDual μ μPl e π) (f : C_c(G, ℂ)) (i j : ℕ) :
    Measurable fun x : X ↦ ⟪gsVec e i x, hPl.fiberOp f x (gsVec e j x)⟫_ℂ := by
  classical
  have he : IsFundamentalMeasurableSeq e := hPl.isFundamentalMeasurableSeq
  let K : Set G := tsupport (f : G → ℂ)
  have hK : IsCompact K := f.hasCompactSupport
  have hK_meas : MeasurableSet K := isClosed_tsupport _ |>.measurableSet
  -- Countable antitone open neighborhood basis of `1 : G`.
  obtain ⟨U₀, hU₀⟩ := exists_antitone_basis (𝓝 (1 : G))
  have hU_ex (n : ℕ) : ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ U ⊆ U₀ n := by
    obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp (hU₀.mem n)
    exact ⟨U, hU_open, h1U, hU_sub⟩
  choose U hU_open h1U hU_sub using hU_ex
  -- For each `n`, finitely cover `K` by open translates `t • U n` (`t ∈ K`) and disjointify.
  have hcov_ex (n : ℕ) : ∃ (m : ℕ) (t : Fin m → G),
      K ⊆ ⋃ r : Fin m, t r • U n := by
    have hcov : K ⊆ ⋃ g ∈ K, g • U n := fun g hg ↦
      Set.mem_iUnion₂.mpr ⟨g, hg, ⟨1, h1U n, by simp⟩⟩
    obtain ⟨s, _, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
      (fun g _ ↦ (hU_open n).smul g) hcov
    let sf : Finset G := hs_fin.toFinset
    let eqv := sf.equivFin
    refine ⟨sf.card, fun r ↦ (eqv.symm r).1, fun g hg ↦ ?_⟩
    obtain ⟨t₀, ht₀, hgt₀⟩ := Set.mem_iUnion₂.mp (hs_cov hg)
    have ht₀' : t₀ ∈ sf := hs_fin.mem_toFinset.mpr ht₀
    refine Set.mem_iUnion.mpr ⟨eqv ⟨t₀, ht₀'⟩, ?_⟩
    simpa [Equiv.symm_apply_apply] using hgt₀
  choose m t hcov using hcov_ex
  -- Disjointified measurable partition `A n r ⊆ K ∩ (t n r • U n)` covering `K`.
  let A (n : ℕ) (r : Fin (m n)) : Set G :=
    (K ∩ (t n r • U n)) \ ⋃ (r' : Fin (m n)) (_ : r'.1 < r.1), (t n r' • U n)
  have hA_meas (n : ℕ) (r : Fin (m n)) : MeasurableSet (A n r) := by
    refine (hK_meas.inter ((hU_open n).smul (t n r)).measurableSet).diff ?_
    exact MeasurableSet.iUnion fun r' ↦ MeasurableSet.iUnion fun _ ↦
      ((hU_open n).smul (t n r')).measurableSet
  have hA_sub (n : ℕ) (r : Fin (m n)) : A n r ⊆ t n r • U n := fun g hg ↦ hg.1.2
  have hA_disj (n : ℕ) : Pairwise (Function.onFun Disjoint (A n)) := by
    intro r₁ r₂ hne
    change Disjoint (A n r₁) (A n r₂)
    rw [Set.disjoint_left]
    intro g hg₁ hg₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hg₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hg₁.1.2⟩)
    · exact hg₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hg₂.1.2⟩)
  have hA_union (n : ℕ) : (⋃ r : Fin (m n), A n r) = K := by
    ext g
    constructor
    · intro hg
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hg
      exact hr.1.1
    · intro hg
      have hex : ∃ k : ℕ, ∃ hk : k < m n, g ∈ t n ⟨k, hk⟩ • U n := by
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcov n hg)
        exact ⟨r.1, r.2, hr⟩
      let k₀ := Nat.find hex
      have hk₀ := Nat.find_spec hex
      rcases hk₀ with ⟨hk₀_lt, hg_mem⟩
      refine Set.mem_iUnion.mpr ⟨⟨k₀, hk₀_lt⟩, ⟨hg, hg_mem⟩, ?_⟩
      intro hprev
      obtain ⟨r', hr'_lt, hgr'⟩ := Set.mem_iUnion₂.mp hprev
      exact Nat.find_min hex hr'_lt ⟨r'.2, hgr'⟩
  -- Measurability of each single matrix entry `x ↦ ⟪gsVec e i x, π x g (gsVec e j x)⟫_ℂ`.
  have hmeas_entry (g : G) :
      Measurable fun x : X ↦ ⟪gsVec e i x, π x g (gsVec e j x)⟫_ℂ := by
    have hgi : IsMeasurableSection e (gsVec e i) := isMeasurableSection_gsVec he i
    have hgj : IsMeasurableSection e (gsVec e j) := isMeasurableSection_gsVec he j
    have hpi : IsMeasurableSection e (fun x ↦ π x g (gsVec e j x)) :=
      (hPl.isBoundedMeasurableOpField g).1 (gsVec e j) hgj
    exact he.measurable_inner hgi hpi
  -- Finite-sum Riemann approximants `S n x`.
  let S (n : ℕ) (x : X) : ℂ :=
    ∑ r : Fin (m n), (∫ g in A n r, f g ∂μ) * ⟪gsVec e i x, π x (t n r) (gsVec e j x)⟫_ℂ
  have hS_meas (n : ℕ) : Measurable (S n) :=
    Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul (hmeas_entry (t n r))
  -- Pointwise convergence `S n x → ⟪gsVec e i x, hPl.fiberOp f x (gsVec e j x)⟫_ℂ`.
  refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  -- Rewrite the target as `∫ g, f g * ⟪gsVec e i x, π x g (gsVec e j x)⟫_ℂ ∂μ`.
  have hint_vec : Integrable (fun g : G ↦ f g • π x g (gsVec e j x)) μ :=
    (f.continuous.smul (hPl.isStronglyContinuous x (gsVec e j x))).integrable_of_hasCompactSupport
      f.hasCompactSupport.smul_right
  have htarget : ⟪gsVec e i x, hPl.fiberOp f x (gsVec e j x)⟫_ℂ =
      ∫ g : G, f g * ⟪gsVec e i x, π x g (gsVec e j x)⟫_ℂ ∂μ := by
    rw [hPl.fiberOp_apply]
    let L : H x →L[ℂ] ℂ := innerSL ℂ (gsVec e i x)
    have hcomm := L.integral_comp_comm hint_vec
    simpa [L, inner_smul_right] using hcomm.symm
  rw [htarget]
  -- Rewrite `S n x` as `∫ g, φ n g ∂μ` using piecewise-constant `φ n`.
  let φ (n : ℕ) (g : G) : ℂ :=
    ∑ r : Fin (m n), (A n r).indicator
      (fun g' ↦ f g' * ⟪gsVec e i x, π x (t n r) (gsVec e j x)⟫_ℂ) g
  have hφ_int (n : ℕ) : ∫ g, φ n g ∂μ = S n x := by
    have hterm_int (r : Fin (m n)) :
        Integrable ((A n r).indicator
          (fun g' ↦ f g' * ⟪gsVec e i x, π x (t n r) (gsVec e j x)⟫_ℂ)) μ := by
      have hf_int : Integrable
          (fun g' : G ↦ f g' * ⟪gsVec e i x, π x (t n r) (gsVec e j x)⟫_ℂ) μ :=
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).mul_const _
      exact hf_int.indicator (hA_meas n r)
    calc ∫ g, φ n g ∂μ
        = ∑ r : Fin (m n), ∫ g, (A n r).indicator
            (fun g' ↦ f g' * ⟪gsVec e i x, π x (t n r) (gsVec e j x)⟫_ℂ) g ∂μ :=
          integral_finsetSum Finset.univ fun r _ ↦ hterm_int r
      _ = ∑ r : Fin (m n), ∫ g in A n r,
            f g * ⟪gsVec e i x, π x (t n r) (gsVec e j x)⟫_ℂ ∂μ := by
          refine Finset.sum_congr rfl fun r _ ↦ integral_indicator (hA_meas n r)
      _ = S n x := by
          refine Finset.sum_congr rfl fun r _ ↦ integral_mul_const _ _
  simp_rw [← hφ_int]
  -- Apply dominated convergence on `G` with bound `‖f g‖` (`‖gsVec‖ ≤ 1`, `π x` unitary).
  have hnorm_gs (k : ℕ) : ‖gsVec e k x‖ ≤ 1 := by
    by_cases hk : x ∈ gsSupport e k
    · rw [norm_gsVec_of_mem hk]
    · simp [gsVec_eq_zero_of_not_mem hk]
  have hbound_int : Integrable (fun g : G ↦ ‖f g‖) μ :=
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm
  have hφ_meas (n : ℕ) : AEStronglyMeasurable (φ n) μ := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦ ?_
    exact ((f.continuous.measurable.mul measurable_const).indicator
      (hA_meas n r)).aestronglyMeasurable
  have hφ_dom (n : ℕ) : ∀ᵐ g ∂μ, ‖φ n g‖ ≤ ‖f g‖ := by
    refine Eventually.of_forall fun g ↦ ?_
    by_cases hg : g ∈ K
    · rw [← hA_union n] at hg
      obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp hg
      have hval : φ n g = f g * ⟪gsVec e i x, π x (t n r₀) (gsVec e j x)⟫_ℂ := by
        dsimp only [φ]
        rw [Finset.sum_eq_single r₀]
        · exact Set.indicator_of_mem hr₀ _
        · intro r _ hrne
          have hnot : g ∉ A n r := fun hr ↦ Set.disjoint_left.mp (hA_disj n hrne) hr hr₀
          exact Set.indicator_of_notMem hnot _
        · intro habs; exact (habs (Finset.mem_univ r₀)).elim
      rw [hval, norm_mul]
      have hcs : ‖⟪gsVec e i x, π x (t n r₀) (gsVec e j x)⟫_ℂ‖ ≤ 1 := by
        calc ‖⟪gsVec e i x, π x (t n r₀) (gsVec e j x)⟫_ℂ‖
            ≤ ‖gsVec e i x‖ * ‖π x (t n r₀) (gsVec e j x)‖ := norm_inner_le_norm _ _
          _ = ‖gsVec e i x‖ * ‖gsVec e j x‖ := by
              rw [(ContRepresentation.isUnitary_iff_norm_map _).mp (hPl.isUnitary x)]
          _ ≤ 1 * 1 := mul_le_mul (hnorm_gs i) (hnorm_gs j) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc ‖f g‖ * ‖⟪gsVec e i x, π x (t n r₀) (gsVec e j x)⟫_ℂ‖
          ≤ ‖f g‖ * 1 := mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
        _ = ‖f g‖ := mul_one _
    · have hval : φ n g = 0 := by
        dsimp only [φ]
        refine Finset.sum_eq_zero fun r _ ↦
          Set.indicator_of_notMem (fun (hr : g ∈ A n r) ↦ hg hr.1.1) _
      simp [hval]
  have hφ_pt : ∀ᵐ g ∂μ, Tendsto (fun n : ℕ ↦ φ n g) atTop
      (𝓝 (f g * ⟪gsVec e i x, π x g (gsVec e j x)⟫_ℂ)) := by
    refine Eventually.of_forall fun g ↦ ?_
    by_cases hg : g ∈ K
    · -- For each `n`, pick the unique `r_n` with `g ∈ A n r_n ⊆ t n r_n • U n`; then `t n r_n → g`.
      have hr_ex (n : ℕ) : ∃ r : Fin (m n), g ∈ A n r := by
        have hg' : g ∈ ⋃ r : Fin (m n), A n r := by rwa [hA_union n]
        exact Set.mem_iUnion.mp hg'
      choose r hr using hr_ex
      have hφ_eq (n : ℕ) : φ n g = f g * ⟪gsVec e i x, π x (t n (r n)) (gsVec e j x)⟫_ℂ := by
        dsimp only [φ]
        rw [Finset.sum_eq_single (r n)]
        · exact Set.indicator_of_mem (hr n) _
        · intro r' _ hne
          have hnot : g ∉ A n r' := fun hr' ↦ Set.disjoint_left.mp (hA_disj n hne) hr' (hr n)
          exact Set.indicator_of_notMem hnot _
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      simp_rw [hφ_eq]
      have ht_tend : Tendsto (fun n : ℕ ↦ t n (r n)) atTop (𝓝 g) := by
        rw [tendsto_nhds]
        intro V hV_open hgV
        have hpre : (fun u : G ↦ g * u⁻¹) ⁻¹' V ∈ 𝓝 (1 : G) := by
          have hcont : Continuous fun u : G ↦ g * u⁻¹ := continuous_const.mul continuous_inv
          exact (hV_open.preimage hcont).mem_nhds (by simpa using hgV)
        obtain ⟨N, hN⟩ := hU₀.mem_iff.mp hpre
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hmem : g ∈ t n (r n) • U n := hA_sub n (r n) (hr n)
        rcases Set.mem_smul_set.mp hmem with ⟨u, hu, htu⟩
        have huN : u ∈ U₀ N := hU₀.antitone hn (hU_sub n hu)
        have hgu : g * u⁻¹ ∈ V := hN huN
        have heq : t n (r n) = g * u⁻¹ := by rw [← htu]; simp [smul_eq_mul]
        dsimp only
        rwa [heq]
      have hcont_inner : Continuous fun h : G ↦ f g * ⟪gsVec e i x, π x h (gsVec e j x)⟫_ℂ :=
        continuous_const.mul (continuous_const.inner (hPl.isStronglyContinuous x (gsVec e j x)))
      exact (hcont_inner.tendsto g).comp ht_tend
    · have hf0 : f g = 0 := image_eq_zero_of_notMem_tsupport hg
      have hφ0 (n : ℕ) : φ n g = 0 := by
        dsimp only [φ]
        refine Finset.sum_eq_zero fun r _ ↦
          Set.indicator_of_notMem (fun (hr : g ∈ A n r) ↦ hg hr.1.1) _
      simp [hf0, hφ0]
  exact tendsto_integral_of_dominated_convergence (fun g ↦ ‖f g‖) hφ_meas hbound_int hφ_dom hφ_pt

private lemma measurable_ennreal_tsum {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun x ↦ ∑' n, f n x) := by
  have heq : (fun x ↦ ∑' n, f n x) = fun x ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n x :=
    funext fun x ↦ ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ hf n

omit [T2Space G] in
/-- For every `f : C_c(G, ℂ)`, the set `{x | (π_x(f)).IsHilbertSchmidt}` is measurable. -/
lemma measurableSet_isHilbertSchmidt_fiberOp (hPl : IsPlancherelDual μ μPl e π) (f : C_c(G, ℂ)) :
    MeasurableSet {x : X | (hPl.fiberOp f x).IsHilbertSchmidt} := by
  have he := hPl.isFundamentalMeasurableSeq
  have hset : {x : X | (hPl.fiberOp f x).IsHilbertSchmidt} =
      (fun x : X ↦ ∑' p : ℕ,
        ‖⟪gsVec e (Nat.unpair p).1 x, hPl.fiberOp f x (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ₑ ^ 2) ⁻¹'
      {∞}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact isHilbertSchmidt_iff_tsum_enorm_ne_top he x (hPl.fiberOp f x)
  rw [hset]
  refine MeasurableSet.preimage (measurableSet_singleton ∞).compl ?_
  refine measurable_ennreal_tsum fun p ↦ ?_
  exact (measurable_inner_fiberOp hPl f (Nat.unpair p).1 (Nat.unpair p).2).eNorm.pow_const 2

omit [T2Space G] in
/-- For every `f : C_c(G, ℂ)`, `x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp f x)` is a measurable
section of `FiberSpace (gsSupportPair e)`. -/
lemma isMeasurableSection_hsMatrixOfOpTotal_fiberOp (hPl : IsPlancherelDual μ μPl e π)
    (f : C_c(G, ℂ)) :
    IsMeasurableSection (fiberBasis.{w, v} (gsSupportPair e))
      (fun x ↦ hsMatrixOfOpTotal hPl.isFundamentalMeasurableSeq x (hPl.fiberOp f x)) := by
  have he := hPl.isFundamentalMeasurableSeq
  intro p
  have hval : (fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x,
      hsMatrixOfOpTotal he x (hPl.fiberOp f x)⟫_ℂ) =
      {x : X | (hPl.fiberOp f x).IsHilbertSchmidt}.indicator
        (fun x : X ↦ ⟪gsVec e (Nat.unpair p).1 x,
          hPl.fiberOp f x (gsVec e (Nat.unpair p).2 x)⟫_ℂ) := by
    funext x
    rw [inner_fiberBasis_left]
    by_cases hhs : (hPl.fiberOp f x).IsHilbertSchmidt
    · rw [Set.indicator_of_mem hhs, hsMatrixOfOpTotal_of_isHilbertSchmidt he x hhs,
        hsMatrixOfOp_val]
    · rw [Set.indicator_of_notMem hhs, hsMatrixOfOpTotal_of_not_isHilbertSchmidt he x hhs]
      rfl
  rw [hval]
  exact (measurable_inner_fiberOp hPl f _ _).indicator
    (measurableSet_isHilbertSchmidt_fiberOp hPl f)

omit [T2Space G] in
/-- For every Bruhat smooth `f : C_c(G, ℂ)`, `x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp f x)` is a
square-integrable section of `HSSpace he μPl` with `L²`-norm equal to `‖ccToL2 μ f‖`. -/
lemma isSquareIntegrableSection_hsMatrixOfOpTotal_fiberOp (hPl : IsPlancherelDual μ μPl e π)
    {f : C_c(G, ℂ)} (hf : IsBruhatSmooth G (f : G → ℂ)) :
    IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl
      (fun x ↦ hsMatrixOfOpTotal hPl.isFundamentalMeasurableSeq x (hPl.fiberOp f x)) := by
  have he := hPl.isFundamentalMeasurableSeq
  refine ⟨isMeasurableSection_hsMatrixOfOpTotal_fiberOp hPl f, ?_⟩
  have hae : (fun x : X ↦ ‖hsMatrixOfOpTotal he x (hPl.fiberOp f x)‖ ^ 2) =ᵐ[μPl]
      fun x : X ↦ (hPl.fiberOp f x).hilbertSchmidtNorm ^ 2 := by
    filter_upwards [hPl.ae_isHilbertSchmidt hf] with x hx
    rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hx, norm_hsMatrixOfOp]
  exact (hPl.integrable_sq_hilbertSchmidtNorm hf).congr hae.symm

/-- Completeness of `HSSpace he ν` inherited from `DirectIntegralL2` of coordinate fibers. -/
instance instCompleteSpaceHSSpace {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) : CompleteSpace (HSSpace he ν) :=
  instCompleteSpaceDirectIntegralL2Fiber (measurableSet_gsSupportPair he) ν

/-- The dense `ℂ`-submodule of `Lp ℂ 2 μ` spanned by Bruhat smooth functions `ccToL2 μ f`. -/
noncomputable def bruhatSubmodule (μ : Measure G) [μ.IsHaarMeasure] :
    Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {ξ : Lp ℂ 2 μ | ∃ f : C_c(G, ℂ), IsBruhatSmooth G (f : G → ℂ) ∧ ccToL2 μ f = ξ}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, map_add (ccToL2 μ) f g⟩
  zero_mem' := ⟨0, isBruhatSmooth_zero G, map_zero (ccToL2 μ)⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, hf.const_smul c, map_smul (ccToL2 μ) c f⟩

lemma denseRange_bruhatSubmodule_subtype (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] :
    DenseRange (bruhatSubmodule μ).subtype := by
  rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
  rw [Metric.dense_iff]
  intro ξ ε hε
  obtain ⟨f, hf, hdist⟩ := dense_bruhat_ccToL2 μ ξ hε
  exact ⟨ccToL2 μ f, by rwa [Metric.mem_ball, dist_eq_norm], ⟨f, hf, rfl⟩⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private lemma ccToL2_eq_iff_eq {f g : C_c(G, ℂ)} :
    ccToL2 μ f = ccToL2 μ g ↔ f = g := by
  constructor
  · intro h
    have hae : (f : G → ℂ) =ᵐ[μ] (g : G → ℂ) :=
      (coeFn_ccToL2 μ f).symm.trans (by rw [h]; exact coeFn_ccToL2 μ g)
    have hfun : (f : G → ℂ) = (g : G → ℂ) :=
      (f.continuous.ae_eq_iff_eq μ g.continuous).mp hae
    exact CompactlySupportedContinuousMap.ext (congrFun hfun)
  · intro h; rw [h]

private noncomputable def plancherelOnBruhat (hPl : IsPlancherelDual μ μPl e π) :
    bruhatSubmodule μ →ₗ[ℂ] HSSpace hPl.isFundamentalMeasurableSeq μPl := by
  classical
  let he := hPl.isFundamentalMeasurableSeq
  let toHS (f : C_c(G, ℂ)) (hf : IsBruhatSmooth G (f : G → ℂ)) : HSSpace he μPl :=
    DirectIntegralL2.mk (hsBasis he) μPl
      (fun x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp f x))
      (isSquareIntegrableSection_hsMatrixOfOpTotal_fiberOp hPl hf)
  have htoHS_eq {f g : C_c(G, ℂ)} (hf : IsBruhatSmooth G (f : G → ℂ))
      (hg : IsBruhatSmooth G (g : G → ℂ)) (hfg : ccToL2 μ f = ccToL2 μ g) :
      toHS f hf = toHS g hg := by
    have h := ccToL2_eq_iff_eq.mp hfg
    subst h; rfl
  exact
    { toFun := fun v ↦ toHS (Classical.choose v.2) (Classical.choose_spec v.2).1
      map_add' := fun v w ↦ by
        let f := Classical.choose v.2
        have hf := (Classical.choose_spec v.2).1
        have hfv : ccToL2 μ f = v.1 := (Classical.choose_spec v.2).2
        let g := Classical.choose w.2
        have hg := (Classical.choose_spec w.2).1
        have hgw : ccToL2 μ g = w.1 := (Classical.choose_spec w.2).2
        let h := Classical.choose (v + w).2
        have hh := (Classical.choose_spec (v + w).2).1
        have hheq : ccToL2 μ h = ccToL2 μ (f + g) := by
          rw [map_add, hfv, hgw, (Classical.choose_spec (v + w).2).2]; rfl
        rw [htoHS_eq hh (hf.add hg) hheq]
        dsimp only [toHS]
        rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
        filter_upwards [hPl.ae_isHilbertSchmidt hf, hPl.ae_isHilbertSchmidt hg] with x hxf hxg
        have hxfg : (hPl.fiberOp (f + g) x).IsHilbertSchmidt := by
          rw [hPl.fiberOp_add]; exact hxf.add hxg
        change hsMatrixOfOpTotal he x (hPl.fiberOp (f + g) x) =
          hsMatrixOfOpTotal he x (hPl.fiberOp f x) + hsMatrixOfOpTotal he x (hPl.fiberOp g x)
        rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxfg,
          hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxf,
          hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxg]
        refine (hsMatrixOfOp_congr he x (hPl.fiberOp_add f g x) hxfg (hxf.add hxg)).trans
          (hsMatrixOfOp_add he x hxf hxg)
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        let f := Classical.choose v.2
        have hf := (Classical.choose_spec v.2).1
        have hfv : ccToL2 μ f = v.1 := (Classical.choose_spec v.2).2
        let h := Classical.choose (c • v).2
        have hh := (Classical.choose_spec (c • v).2).1
        have hheq : ccToL2 μ h = ccToL2 μ (c • f) := by
          rw [map_smul, hfv, (Classical.choose_spec (c • v).2).2]; rfl
        rw [htoHS_eq hh (hf.const_smul c) hheq]
        dsimp only [toHS]
        rw [DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
        filter_upwards [hPl.ae_isHilbertSchmidt hf] with x hxf
        have hxcf : (hPl.fiberOp (c • f) x).IsHilbertSchmidt := by
          rw [hPl.fiberOp_smul]; exact hxf.smul c
        change hsMatrixOfOpTotal he x (hPl.fiberOp (c • f) x) =
          c • hsMatrixOfOpTotal he x (hPl.fiberOp f x)
        rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxcf,
          hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxf]
        refine (hsMatrixOfOp_congr he x (hPl.fiberOp_smul c f x) hxcf (hxf.smul c)).trans
          (hsMatrixOfOp_smul he x c hxf) }

omit [T2Space G] in
private lemma norm_plancherelOnBruhat (hPl : IsPlancherelDual μ μPl e π)
    (v : bruhatSubmodule μ) :
    ‖plancherelOnBruhat hPl v‖ = ‖(bruhatSubmodule μ).subtype v‖ := by
  let he := hPl.isFundamentalMeasurableSeq
  let f := Classical.choose v.2
  have hf := (Classical.choose_spec v.2).1
  have hfv : ccToL2 μ f = v.1 := (Classical.choose_spec v.2).2
  change ‖DirectIntegralL2.mk (hsBasis he) μPl
      (fun x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp f x))
      (isSquareIntegrableSection_hsMatrixOfOpTotal_fiberOp hPl hf)‖ = ‖v.1‖
  rw [norm_mk, ← hfv]
  have hae : (fun x : X ↦ ‖hsMatrixOfOpTotal he x (hPl.fiberOp f x)‖ ^ 2) =ᵐ[μPl]
      fun x : X ↦ (hPl.fiberOp f x).hilbertSchmidtNorm ^ 2 := by
    filter_upwards [hPl.ae_isHilbertSchmidt hf] with x hx
    rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hx, norm_hsMatrixOfOp]
  rw [integral_congr_ae hae, ← hPl.integral_norm_sq_eq hf, ← norm_ccToL2_sq μ f,
    Real.sqrt_sq (norm_nonneg _)]

/-- The **Plancherel linear isometry** `Lp ℂ 2 μ →ₗᵢ[ℂ] HSSpace hPl.isFundamentalMeasurableSeq μPl`,
extending `ccToL2 μ f ↦ (x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp f x))` from Bruhat smooth
functions by completeness. -/
noncomputable def plancherelIso (hPl : IsPlancherelDual μ μPl e π) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] HSSpace hPl.isFundamentalMeasurableSeq μPl :=
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_unimodular μ hPl.isUnimodularGroup
  have _ : μ.IsInvInvariant := isInvInvariant_of_unimodular μ hPl.isUnimodularGroup
  (plancherelOnBruhat hPl).extendOfIsometry (denseRange_bruhatSubmodule_subtype μ)
    (norm_plancherelOnBruhat hPl)

/-- On every Bruhat smooth `f : C_c(G, ℂ)`, `plancherelIso hPl (ccToL2 μ f)` is represented by
`x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp f x)`. -/
theorem plancherelIso_bruhat (hPl : IsPlancherelDual μ μPl e π)
    {f : C_c(G, ℂ)} (hf : IsBruhatSmooth G (f : G → ℂ)) :
    plancherelIso hPl (ccToL2 μ f) =
      DirectIntegralL2.mk (hsBasis hPl.isFundamentalMeasurableSeq) μPl
        (fun x ↦ hsMatrixOfOpTotal hPl.isFundamentalMeasurableSeq x (hPl.fiberOp f x))
        (isSquareIntegrableSection_hsMatrixOfOpTotal_fiberOp hPl hf) := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_unimodular μ hPl.isUnimodularGroup
  have _ : μ.IsInvInvariant := isInvInvariant_of_unimodular μ hPl.isUnimodularGroup
  let v : bruhatSubmodule μ := ⟨ccToL2 μ f, ⟨f, hf, rfl⟩⟩
  have h := (plancherelOnBruhat hPl).extendOfIsometry_eq (denseRange_bruhatSubmodule_subtype μ)
    (norm_plancherelOnBruhat hPl) v
  simp only [Submodule.coe_subtype] at h
  rw [plancherelIso, h]
  have hchoose : Classical.choose v.2 = f := ccToL2_eq_iff_eq.mp (Classical.choose_spec v.2).2
  change DirectIntegralL2.mk _ _
      (fun x ↦ hsMatrixOfOpTotal hPl.isFundamentalMeasurableSeq x
        (hPl.fiberOp (Classical.choose v.2) x)) _ = _
  rw [DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ by rw [hchoose]

/-- Riesz–Fischer a.e.-convergent subsequence lemma for `DirectIntegralL2`: if `a n → a` in
`DirectIntegralL2`, then there is a strictly increasing subsequence along which the section
representatives converge pointwise almost everywhere. -/
lemma exists_subseq_ae_tendsto_directIntegralL2
    {E : ℕ → Set X} (hE : ∀ n : ℕ, MeasurableSet (E n)) (ν : Measure X)
    {s : ℕ → ∀ x : X, FiberSpace.{w, v} E x}
    (hs : ∀ n, IsSquareIntegrableSection (fiberBasis.{w, v} E) ν (s n))
    {s₀ : ∀ x : X, FiberSpace.{w, v} E x}
    (hs₀ : IsSquareIntegrableSection (fiberBasis.{w, v} E) ν s₀)
    (htend : Tendsto (fun n ↦ DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberBasis hE) ν
      (s n) (hs n)) atTop
      (𝓝 (DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberBasis hE) ν s₀ hs₀))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂ν, Tendsto (fun k ↦ s (φ k) x) atTop (𝓝 (s₀ x)) := by
  let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} hE
  -- Choose `φ` strictly increasing with `‖a (φ k) - a₀‖ < 2 ^ (-k)`.
  have hpick (k : ℕ) : ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ‖DirectIntegralL2.mk heF ν (s n) (hs n) - DirectIntegralL2.mk heF ν s₀ hs₀‖ <
        (1 / 2 : ℝ) ^ k := by
    intro N
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨max N M + 1, by omega, ?_⟩
    simpa only [dist_eq_norm] using hM (max N M + 1) (by omega)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hpick 0 0)) fun k prev ↦
    Classical.choose (hpick (k + 1) prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hpick (k + 1) (φ k))).1
  have hφ_lt (k : ℕ) :
      ‖DirectIntegralL2.mk heF ν (s (φ k)) (hs (φ k)) - DirectIntegralL2.mk heF ν s₀ hs₀‖ <
        (1 / 2 : ℝ) ^ k := by
    cases k with
    | zero => exact (Classical.choose_spec (hpick 0 0)).2
    | succ k => exact (Classical.choose_spec (hpick (k + 1) (φ k))).2
  -- Show `∫ ∑' k, ‖s (φ k) x - s₀ x‖² dν < ∞` via `lintegral_tsum`.
  have hmeas_sq (k : ℕ) : Measurable (fun x : X ↦ ENNReal.ofReal (‖s (φ k) x - s₀ x‖ ^ 2)) := by
    have hsub : IsMeasurableSection (fiberBasis.{w, v} E) (fun x ↦ s (φ k) x - s₀ x) :=
      (hs (φ k)).1.sub hs₀.1
    exact ENNReal.continuous_ofReal.measurable.comp ((heF.measurable_norm hsub).pow_const 2)
  have hlint_k (k : ℕ) :
      ∫⁻ x, ENNReal.ofReal (‖s (φ k) x - s₀ x‖ ^ 2) ∂ν ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
    have hsub := (hs (φ k)).sub heF hs₀
    have hnorm_sq : ∫ x, ‖s (φ k) x - s₀ x‖ ^ 2 ∂ν =
        ‖DirectIntegralL2.mk heF ν (s (φ k)) (hs (φ k)) -
          DirectIntegralL2.mk heF ν s₀ hs₀‖ ^ 2 := by
      rw [DirectIntegralL2.mk_sub, norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      rfl
    have hsub_int : Integrable (fun x : X ↦ ‖s (φ k) x - s₀ x‖ ^ 2) ν := hsub.2
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      hnorm_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖DirectIntegralL2.mk heF ν (s (φ k)) (hs (φ k)) -
        DirectIntegralL2.mk heF ν s₀ hs₀‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hφ_lt k).le 2
    have h2 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith
  have htsum_lt :
      ∫⁻ x, (∑' k : ℕ, ENNReal.ofReal (‖s (φ k) x - s₀ x‖ ^ 2)) ∂ν < ∞ := by
    rw [lintegral_tsum fun k ↦ (hmeas_sq k).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (‖s (φ k) x - s₀ x‖ ^ 2) ∂ν
        ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := tsum_le_tsum hlint_k
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_of_lt_one (by positivity) (by norm_num))).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂ν, (∑' k : ℕ, ENNReal.ofReal (‖s (φ k) x - s₀ x‖ ^ 2)) ≠ ∞ :=
    ae_lt_top (measurable_ennreal_tsum hmeas_sq) htsum_lt.ne |>.mono fun _ hx ↦ hx.ne
  refine ⟨φ, hφ_mono, hae_fin.mono fun x hx ↦ ?_⟩
  have hsum : Summable (fun k : ℕ ↦ ‖s (φ k) x - s₀ x‖ ^ 2) := by
    have hhas := ENNReal.hasSum_toReal hx
    have hfn : (fun k : ℕ ↦ (ENNReal.ofReal (‖s (φ k) x - s₀ x‖ ^ 2)).toReal) =
        fun k : ℕ ↦ ‖s (φ k) x - s₀ x‖ ^ 2 :=
      funext fun k ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    rw [hfn] at hhas
    exact hhas.summable
  have hsq_zero : Tendsto (fun k : ℕ ↦ ‖s (φ k) x - s₀ x‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Identification of `plancherelIso hPl (ccToL2 μ f)` for EVERY `f : C_c(G, ℂ)` (not only Bruhat
smooth functions): `hPl.fiberOp f x` is Hilbert–Schmidt a.e. and `plancherelIso hPl (ccToL2 μ f)`
is represented by `x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp f x)`. -/
theorem plancherelIso_ccToL2 (hPl : IsPlancherelDual μ μPl e π) (f : C_c(G, ℂ)) :
    (∀ᵐ x ∂μPl, (hPl.fiberOp f x).IsHilbertSchmidt) ∧
    ∃ hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl
        (fun x ↦ hsMatrixOfOpTotal hPl.isFundamentalMeasurableSeq x (hPl.fiberOp f x)),
      plancherelIso hPl (ccToL2 μ f) =
        DirectIntegralL2.mk (hsBasis hPl.isFundamentalMeasurableSeq) μPl
          (fun x ↦ hsMatrixOfOpTotal hPl.isFundamentalMeasurableSeq x (hPl.fiberOp f x)) hs := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_unimodular μ hPl.isUnimodularGroup
  have _ : μ.IsInvInvariant := isInvInvariant_of_unimodular μ hPl.isUnimodularGroup
  let he := hPl.isFundamentalMeasurableSeq
  -- Choose Bruhat approximants `b n → f` uniformly on a compact set `K` (hence in `L¹` and `L²`).
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let K : Set G := tsupport (f : G → ℂ) * W
  have hK_comp : IsCompact K := f.hasCompactSupport.mul hW_comp
  have hM_fin : μ K < ∞ := hK_comp.measure_lt_top
  let M : ℝ := (μ K).toReal + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith [ENNReal.toReal_nonneg (a := μ K)]
  have hM_pos : 0 < M := by linarith
  have happrox (n : ℕ) : ∃ b : C_c(G, ℂ), IsBruhatSmooth G (b : G → ℂ) ∧
      (∀ g, ‖b g - f g‖ < (1 / (n + 1 : ℝ))) ∧
      (∫ g, ‖b g - f g‖ ∂μ) < (1 / (n + 1 : ℝ)) ∧
      ‖ccToL2 μ b - ccToL2 μ f‖ < (1 / (n + 1 : ℝ)) := by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hδ_pos : 0 < (1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M)) := by positivity
    obtain ⟨b, hb_sm, hb_supp, hb_unif⟩ := exists_bruhat_approx_cc μ f hδ_pos hW_nhds
    have hsupp_diff : ∀ g ∉ K, b g - f g = 0 := fun g hg ↦ by
      have hnb : g ∉ tsupport (b : G → ℂ) := fun h ↦ hg (hb_supp h)
      have hnf : g ∉ tsupport (f : G → ℂ) := fun h ↦
        hg (Set.mem_mul.mpr ⟨g, h, 1, mem_of_mem_nhds hW_nhds, mul_one g⟩)
      simp [image_eq_zero_of_notMem_tsupport hnb, image_eq_zero_of_notMem_tsupport hnf]
    have hδ_lt : (1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M)) < 1 / (n + 1 : ℝ) := by
      have hdenom : 1 < 2 * (M + Real.sqrt M) := by nlinarith [Real.sqrt_nonneg M]
      exact div_lt_self hpos hdenom
    have hint1 : ∫ g, ‖b g - f g‖ ∂μ < 1 / (n + 1 : ℝ) := by
      have hcont : Continuous (fun g ↦ ‖b g - f g‖) := (b.continuous.sub f.continuous).norm
      have hcs : HasCompactSupport (fun g ↦ ‖b g - f g‖) :=
        (b.hasCompactSupport.sub f.hasCompactSupport).comp_left norm_zero
      have hle : ∫ g, ‖b g - f g‖ ∂μ ≤
          ∫ _ in K, ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M))) ∂μ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun g hg ↦ by simp [hsupp_diff g hg])]
        refine setIntegral_mono_on (hcont.integrable_of_hasCompactSupport hcs).integrableOn
          (integrableOn_const hM_fin.ne) hK_comp.measurableSet fun g _ ↦ (hb_unif g).le
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      have hM_le : (μ K).toReal ≤ M := by linarith
      calc ∫ g, ‖b g - f g‖ ∂μ
          ≤ (μ K).toReal * ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M))) := hle
        _ ≤ M * ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M))) :=
            mul_le_mul_of_nonneg_right hM_le hδ_pos.le
        _ < 1 / (n + 1 : ℝ) := by
            have hlt : M < 2 * (M + Real.sqrt M) := by nlinarith [Real.sqrt_nonneg M]
            calc M * ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M)))
                = (1 / (n + 1 : ℝ)) * (M / (2 * (M + Real.sqrt M))) := by ring
              _ < (1 / (n + 1 : ℝ)) * 1 := by
                  gcongr; exact (div_lt_one (by positivity)).mpr hlt
              _ = 1 / (n + 1 : ℝ) := mul_one _
    have hint2 : ‖ccToL2 μ b - ccToL2 μ f‖ < 1 / (n + 1 : ℝ) := by
      rw [← map_sub, ← Real.sqrt_sq (norm_nonneg _), norm_ccToL2_sq]
      have hcont : Continuous (fun g ↦ ‖(b - f) g‖ ^ 2) :=
        ((b - f).continuous.norm).pow 2
      have hcs : HasCompactSupport (fun g ↦ ‖(b - f) g‖ ^ 2) :=
        HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (b - f).hasCompactSupport (by simp)
      have hle : ∫ g, ‖(b - f) g‖ ^ 2 ∂μ ≤
          ∫ _ in K, ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M))) ^ 2 ∂μ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun g hg ↦ by
            have h0 : (b - f) g = 0 := hsupp_diff g hg
            simp [h0])]
        refine setIntegral_mono_on (hcont.integrable_of_hasCompactSupport hcs).integrableOn
          (integrableOn_const hM_fin.ne) hK_comp.measurableSet fun g _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hb_unif g).le 2
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      have hsqrt_le : Real.sqrt (∫ g, ‖(b - f) g‖ ^ 2 ∂μ) ≤
          Real.sqrt M * ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M))) := by
        calc Real.sqrt (∫ g, ‖(b - f) g‖ ^ 2 ∂μ)
            ≤ Real.sqrt (M * ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M))) ^ 2) :=
              Real.sqrt_le_sqrt (hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
          _ = Real.sqrt M * ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M))) := by
              rw [Real.sqrt_mul hM_pos.le, Real.sqrt_sq hδ_pos.le]
      calc Real.sqrt (∫ g, ‖(b - f) g‖ ^ 2 ∂μ)
          ≤ Real.sqrt M * ((1 / (n + 1 : ℝ)) / (2 * (M + Real.sqrt M))) := hsqrt_le
        _ = (1 / (n + 1 : ℝ)) * (Real.sqrt M / (2 * (M + Real.sqrt M))) := by ring
        _ < (1 / (n + 1 : ℝ)) * 1 := by
            gcongr
            exact (div_lt_one (by positivity)).mpr (by nlinarith [Real.sqrt_nonneg M])
        _ = 1 / (n + 1 : ℝ) := mul_one _
    exact ⟨b, hb_sm, fun g ↦ (hb_unif g).trans hδ_lt, hint1, hint2⟩
  choose b hb_sm _ hb_l1 hb_l2 using happrox
  -- `plancherelIso hPl (ccToL2 μ (b n)) → plancherelIso hPl (ccToL2 μ f)`.
  obtain ⟨s₀, hs₀, hmk₀⟩ := DirectIntegralL2.exists_mk (plancherelIso hPl (ccToL2 μ f))
  have htend_l2 : Tendsto (fun n ↦ ccToL2 μ (b n)) atTop (𝓝 (ccToL2 μ f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
      gcongr
    exact (hb_l2 n).trans (hle.trans_lt hN)
  have htend_hs : Tendsto (fun n ↦ DirectIntegralL2.mk (hsBasis he) μPl
      (fun x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp (b n) x))
      (isSquareIntegrableSection_hsMatrixOfOpTotal_fiberOp hPl (hb_sm n))) atTop
      (𝓝 (DirectIntegralL2.mk (hsBasis he) μPl s₀ hs₀)) := by
    simp_rw [← plancherelIso_bruhat hPl (hb_sm _), ← hmk₀]
    exact ((plancherelIso hPl).continuous.tendsto _).comp htend_l2
  obtain ⟨φ, hφ_mono, hae_conv⟩ := exists_subseq_ae_tendsto_directIntegralL2
    (measurableSet_gsSupportPair he) μPl _ hs₀ htend_hs
  have hae_b_hs : ∀ᵐ x ∂μPl, ∀ k : ℕ, (hPl.fiberOp (b (φ k)) x).IsHilbertSchmidt :=
    ae_all_iff.mpr fun k ↦ hPl.ae_isHilbertSchmidt (hb_sm (φ k))
  -- Also `‖hPl.fiberOp (b (φ k)) x - hPl.fiberOp f x‖ ≤ ∫ ‖b (φ k) - f‖ → 0` for EVERY `x`!
  have hop_conv (x : X) :
      Tendsto (fun k ↦ hPl.fiberOp (b (φ k)) x) atTop (𝓝 (hPl.fiberOp f x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, ← hPl.fiberOp_sub]
    have hnorm_le : ‖hPl.fiberOp (b (φ k) - f) x‖ ≤ ∫ g, ‖(b (φ k) - f) g‖ ∂μ :=
      ContRepresentation.norm_integratedOp_le (hPl.isUnitary x) (hPl.isStronglyContinuous x) μ _
    have hge : N ≤ φ k := hk.trans (hφ_mono.id_le k)
    have hdiv : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact hnorm_le.trans_lt ((hb_l1 (φ k)).trans (hdiv.trans_lt hN))
  -- Deduce `opOfHSMatrix he x (s₀ x) = hPl.fiberOp f x` a.e.
  have hae_eq_op : ∀ᵐ x ∂μPl, opOfHSMatrix he x (s₀ x) = hPl.fiberOp f x := by
    filter_upwards [hae_conv, hae_b_hs] with x hx_conv hx_hs
    have h1 : Tendsto (fun k ↦ opOfHSMatrix he x (hsMatrixOfOpTotal he x (hPl.fiberOp (b (φ k)) x)))
        atTop (𝓝 (opOfHSMatrix he x (s₀ x))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hx_conv ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      have hsub : opOfHSMatrix he x (hsMatrixOfOpTotal he x (hPl.fiberOp (b (φ k)) x)) -
          opOfHSMatrix he x (s₀ x) =
          opOfHSMatrix he x (hsMatrixOfOpTotal he x (hPl.fiberOp (b (φ k)) x) - s₀ x) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ (s₀ x), ← neg_one_smul ℂ,
          opOfHSMatrix_add, opOfHSMatrix_smul]
      rw [hsub]
      exact (norm_opOfHSMatrix_le he x _).trans_lt (by simpa [dist_eq_norm] using hK k hk)
    have h1_eq : (fun k ↦ opOfHSMatrix he x (hsMatrixOfOpTotal he x (hPl.fiberOp (b (φ k)) x))) =
        fun k ↦ hPl.fiberOp (b (φ k)) x := funext fun k ↦ by
      rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x (hx_hs k), opOfHSMatrix_hsMatrixOfOp]
    rw [h1_eq] at h1
    exact tendsto_nhds_unique h1 (hop_conv x)
  have hae_hs : ∀ᵐ x ∂μPl, (hPl.fiberOp f x).IsHilbertSchmidt := by
    filter_upwards [hae_eq_op] with x hx
    rw [← hx]
    exact isHilbertSchmidt_opOfHSMatrix he x (s₀ x)
  have hae_s : ∀ᵐ x ∂μPl, s₀ x = hsMatrixOfOpTotal he x (hPl.fiberOp f x) := by
    filter_upwards [hae_eq_op, hae_hs] with x hx_op hx_hs
    rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hx_hs, ← hsMatrixOfOp_opOfHSMatrix he x (s₀ x)]
    exact hsMatrixOfOp_congr he x hx_op (isHilbertSchmidt_opOfHSMatrix he x (s₀ x)) hx_hs
  have hsq : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl
      (fun x ↦ hsMatrixOfOpTotal he x (hPl.fiberOp f x)) := by
    refine ⟨isMeasurableSection_hsMatrixOfOpTotal_fiberOp hPl f, ?_⟩
    exact hs₀.2.congr (hae_s.mono fun x hx ↦ by dsimp only; rw [hx])
  refine ⟨hae_hs, hsq, ?_⟩
  rw [hmk₀, DirectIntegralL2.mk_eq_mk_iff]
  exact hae_s

end PlancherelIsoSection

/-! ### Part 2: Decomposable left/right multiplication and equivariance of `plancherelIso` -/

section Equivariance

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type w} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

omit [T2Space G] [SecondCountableTopology G] in
/-- Measurability of matrix entries of `x ↦ π x g` in the Gram–Schmidt basis (valid for any
measure `ν`, independent of `μPl`). -/
lemma measurable_inner_gsVec_pi (hPl : IsPlancherelDual μ μPl e π) (g : G) (i j : ℕ) :
    Measurable fun x : X ↦ ⟪gsVec e i x, π x g (gsVec e j x)⟫_ℂ := by
  have he := hPl.isFundamentalMeasurableSeq
  exact he.measurable_inner (isMeasurableSection_gsVec he i)
    ((hPl.isBoundedMeasurableOpField g).1 (gsVec e j) (isMeasurableSection_gsVec he j))

omit [T2Space G] [SecondCountableTopology G] in
/-- Fiberwise left multiplication by `π x g` as a bounded measurable operator field on
`FiberSpace (gsSupportPair e)` with respect to any measure `ν` on `X`. -/
lemma isBoundedMeasurableOpField_leftMulHS (hPl : IsPlancherelDual μ μPl e π)
    (ν : Measure X) (g : G) :
    IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ leftMulHSFiber hPl.isFundamentalMeasurableSeq x (π x g)) :=
  isBoundedMeasurableOpField_leftMulHSFiber hPl.isFundamentalMeasurableSeq ν
    ⟨1, zero_le_one, fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, (ContRepresentation.isUnitary_iff_norm_map _).mp (hPl.isUnitary x)]⟩
    (fun i j ↦ measurable_inner_gsVec_pi hPl g i j)

omit [T2Space G] [SecondCountableTopology G] in
/-- Fiberwise right multiplication by `π x g⁻¹` as a bounded measurable operator field on
`FiberSpace (gsSupportPair e)` with respect to any measure `ν` on `X`. -/
lemma isBoundedMeasurableOpField_rightMulHS (hPl : IsPlancherelDual μ μPl e π)
    (ν : Measure X) (g : G) :
    IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ rightMulHSFiber hPl.isFundamentalMeasurableSeq x (π x g⁻¹)) :=
  isBoundedMeasurableOpField_rightMulHSFiber hPl.isFundamentalMeasurableSeq ν
    ⟨1, zero_le_one, fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, (ContRepresentation.isUnitary_iff_norm_map _).mp (hPl.isUnitary x)]⟩
    (fun i j ↦ measurable_inner_gsVec_pi hPl g⁻¹ i j)

/-- Decomposable left-multiplication operator `L_HS(g)` on `HSSpace he ν` acting fiberwise by
`M ↦ π_x(g) ∘ M`. -/
noncomputable def leftMulHS (hPl : IsPlancherelDual μ μPl e π) (ν : Measure X) (g : G) :
    HSSpace hPl.isFundamentalMeasurableSeq ν →L[ℂ] HSSpace hPl.isFundamentalMeasurableSeq ν :=
  decomposableOp (hsBasis hPl.isFundamentalMeasurableSeq) ν
    (fun x ↦ leftMulHSFiber hPl.isFundamentalMeasurableSeq x (π x g))
    (isBoundedMeasurableOpField_leftMulHS hPl ν g)

omit [T2Space G] [SecondCountableTopology G] in
lemma leftMulHS_def (hPl : IsPlancherelDual μ μPl e π) (ν : Measure X) (g : G) :
    leftMulHS hPl ν g = decomposableOp (hsBasis hPl.isFundamentalMeasurableSeq) ν
      (fun x ↦ leftMulHSFiber hPl.isFundamentalMeasurableSeq x (π x g))
      (isBoundedMeasurableOpField_leftMulHS hPl ν g) := by rfl

/-- Decomposable right-multiplication operator `R_HS(g)` on `HSSpace he ν` acting fiberwise by
`M ↦ M ∘ π_x(g⁻¹)`. -/
noncomputable def rightMulHS (hPl : IsPlancherelDual μ μPl e π) (ν : Measure X) (g : G) :
    HSSpace hPl.isFundamentalMeasurableSeq ν →L[ℂ] HSSpace hPl.isFundamentalMeasurableSeq ν :=
  decomposableOp (hsBasis hPl.isFundamentalMeasurableSeq) ν
    (fun x ↦ rightMulHSFiber hPl.isFundamentalMeasurableSeq x (π x g⁻¹))
    (isBoundedMeasurableOpField_rightMulHS hPl ν g)

omit [T2Space G] [SecondCountableTopology G] in
lemma rightMulHS_def (hPl : IsPlancherelDual μ μPl e π) (ν : Measure X) (g : G) :
    rightMulHS hPl ν g = decomposableOp (hsBasis hPl.isFundamentalMeasurableSeq) ν
      (fun x ↦ rightMulHSFiber hPl.isFundamentalMeasurableSeq x (π x g⁻¹))
      (isBoundedMeasurableOpField_rightMulHS hPl ν g) := by rfl

omit [T2Space G] [SecondCountableTopology G] in
@[simp]
lemma leftMulHS_adjoint (hPl : IsPlancherelDual μ μPl e π) (ν : Measure X) (g : G) :
    (leftMulHS hPl ν g).adjoint = leftMulHS hPl ν g⁻¹ := by
  let he := hPl.isFundamentalMeasurableSeq
  have _ : CompleteSpace (DirectIntegralL2 (hsBasis he) ν) := instCompleteSpaceHSSpace he ν
  rw [leftMulHS, decomposableOp_adjoint (hsBasis he) ν]
  refine ContinuousLinearMap.ext fun a ↦ Quotient.inductionOn a fun s ↦ ?_
  change decomposableOp (hsBasis he) ν _ _ (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2) =
    decomposableOp (hsBasis he) ν _ _ (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2)
  rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ by
    rw [leftMulHSFiber_adjoint, (hPl.isUnitary x).adjoint_eq_inv g]

omit [T2Space G] [SecondCountableTopology G] in
@[simp]
lemma rightMulHS_adjoint (hPl : IsPlancherelDual μ μPl e π) (ν : Measure X) (g : G) :
    (rightMulHS hPl ν g).adjoint = rightMulHS hPl ν g⁻¹ := by
  let he := hPl.isFundamentalMeasurableSeq
  have _ : CompleteSpace (DirectIntegralL2 (hsBasis he) ν) := instCompleteSpaceHSSpace he ν
  rw [rightMulHS, decomposableOp_adjoint (hsBasis he) ν]
  refine ContinuousLinearMap.ext fun a ↦ Quotient.inductionOn a fun s ↦ ?_
  change decomposableOp (hsBasis he) ν _ _ (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2) =
    decomposableOp (hsBasis he) ν _ _ (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2)
  rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ by
    rw [rightMulHSFiber_adjoint, (hPl.isUnitary x).adjoint_eq_inv g⁻¹, inv_inv]

private lemma isSquareIntegrableSection_adjointHSFiber {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    {s : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν s) :
    IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ adjointHSFiber he x (s x)) := by
  refine ⟨fun p ↦ ?_, hs.2.congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [norm_adjointHSFiber])⟩
  have hval : (fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x,
      adjointHSFiber he x (s x)⟫_ℂ) =
      fun x : X ↦ conj ⟪fiberBasis.{w, v} (gsSupportPair e)
        (Nat.pair (Nat.unpair p).2 (Nat.unpair p).1) x, s x⟫_ℂ := by
    funext x
    rw [inner_fiberBasis_left, inner_fiberBasis_left]
    have hp : p = Nat.pair (Nat.unpair p).1 (Nat.unpair p).2 := (Nat.pair_unpair p).symm
    conv_lhs => rw [hp]
    exact adjointHSFiber_val_pair he x (s x) (Nat.unpair p).1 (Nat.unpair p).2
  rw [hval]
  exact Complex.continuous_conj.measurable.comp (hs.1 _)

/-- Fiberwise operator adjoint as an antiunitary involution on `HSSpace he ν`. -/
noncomputable def adjointHS {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) : HSSpace he ν →SL[starRingEnd ℂ] HSSpace he ν :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ Quotient.liftOn a
        (fun s ↦ DirectIntegralL2.mk (hsBasis he) ν (fun x ↦ adjointHSFiber he x (s.1 x))
          (isSquareIntegrableSection_adjointHSFiber he ν s.2))
        (fun s₁ s₂ h ↦ by
          change DirectIntegralL2.mk (hsBasis he) ν _ _ = DirectIntegralL2.mk (hsBasis he) ν _ _
          rw [DirectIntegralL2.mk_eq_mk_iff]
          exact h.mono fun x hx ↦ by rw [hx])
      map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun s₁ s₂ ↦ by
        change DirectIntegralL2.mk (hsBasis he) ν _ _ =
          DirectIntegralL2.mk (hsBasis he) ν _ _ + DirectIntegralL2.mk (hsBasis he) ν _ _
        rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun x ↦ FiberSpace.ext (lp.ext (funext fun p ↦ by
          rw [← Nat.pair_unpair p, adjointHSFiber_val_pair]
          change starRingEnd ℂ ((s₁.1 x).val _ + (s₂.1 x).val _) =
            (adjointHSFiber he x (s₁.1 x)).val _ + (adjointHSFiber he x (s₂.1 x)).val _
          rw [map_add, adjointHSFiber_val_pair, adjointHSFiber_val_pair]))
      map_smul' := fun c a ↦ Quotient.inductionOn a fun s ↦ by
        change DirectIntegralL2.mk (hsBasis he) ν _ _ =
          (starRingEnd ℂ c) • DirectIntegralL2.mk (hsBasis he) ν _ _
        rw [DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun x ↦ FiberSpace.ext (lp.ext (funext fun p ↦ by
          rw [← Nat.pair_unpair p, adjointHSFiber_val_pair]
          change starRingEnd ℂ (c * (s.1 x).val _) =
            (starRingEnd ℂ c) * (adjointHSFiber he x (s.1 x)).val _
          rw [map_mul, adjointHSFiber_val_pair])) }
    1
    (fun a ↦ Quotient.inductionOn a fun s ↦ by
      rw [one_mul]
      let hs' := isSquareIntegrableSection_adjointHSFiber he ν s.2
      change ‖DirectIntegralL2.mk (hsBasis he) ν (fun x ↦ adjointHSFiber he x (s.1 x)) hs'‖ ≤
        ‖DirectIntegralL2.mk (hsBasis he) ν s.1 s.2‖
      have h1 : ‖DirectIntegralL2.mk (hsBasis he) ν (fun x ↦ adjointHSFiber he x (s.1 x)) hs'‖ =
          Real.sqrt (∫ x, ‖adjointHSFiber he x (s.1 x)‖ ^ 2 ∂ν) := norm_mk _ _ _ _
      have h2 : ‖DirectIntegralL2.mk (hsBasis he) ν s.1 s.2‖ =
          Real.sqrt (∫ x, ‖s.1 x‖ ^ 2 ∂ν) := norm_mk _ _ _ _
      rw [h1, h2]
      exact le_of_eq (congrArg Real.sqrt
        (integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [norm_adjointHSFiber]))))

lemma adjointHS_mk {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    {s : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν s)
    (hs' : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ adjointHSFiber he x (s x))) :
    adjointHS he ν (DirectIntegralL2.mk (hsBasis he) ν s hs) =
      DirectIntegralL2.mk (hsBasis he) ν (fun x ↦ adjointHSFiber he x (s x)) hs' := by rfl

/-- Left translation of `f : C_c(G, ℂ)` by `g`. -/
private noncomputable def ccTranslateLeft (g : G) (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun y := f (g⁻¹ * y)
  continuous_toFun := f.continuous.comp (continuous_const_mul g⁻¹)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹)

/-- Right translation of `f : C_c(G, ℂ)` by `g`. -/
private noncomputable def ccTranslateRight (g : G) (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun y := f (y * g)
  continuous_toFun := f.continuous.comp (continuous_mul_const g)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight g)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private lemma leftRegularRep_ccToL2 (g : G) (f : C_c(G, ℂ)) :
    leftRegularRep μ g (ccToL2 μ f) = ccToL2 μ (ccTranslateLeft g f) := by
  refine Lp.ext ?_
  have h1 : leftRegularRep μ g (ccToL2 μ f) =ᵐ[μ] fun y ↦ (ccToL2 μ f) (g⁻¹ * y) :=
    μ.coeFn_leftRegular 2 g (ccToL2 μ f)
  have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
    (coeFn_ccToL2 μ f)
  have h3 := coeFn_ccToL2 μ (ccTranslateLeft g f)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  rw [hy1, hy3]
  exact hy2

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private lemma rightRegularRep_ccToL2 [μ.IsMulRightInvariant] (g : G) (f : C_c(G, ℂ)) :
    rightRegularRep μ g (ccToL2 μ f) = ccToL2 μ (ccTranslateRight g f) := by
  refine Lp.ext ?_
  have h1 := coeFn_rightRegularRep μ g (ccToL2 μ f)
  have h2 := (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
    (coeFn_ccToL2 μ f)
  have h3 := coeFn_ccToL2 μ (ccTranslateRight g f)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  rw [hy1, hy3]
  exact hy2

omit [T2Space G] [SecondCountableTopology G] in
private lemma fiberOp_ccTranslateRight (hPl : IsPlancherelDual μ μPl e π)
    [μ.IsMulRightInvariant] (g : G) (f : C_c(G, ℂ)) (x : X) :
    hPl.fiberOp (ccTranslateRight g f) x = (hPl.fiberOp f x).comp (π x g⁻¹) := by
  ext v
  rw [hPl.fiberOp_apply, ContinuousLinearMap.comp_apply, hPl.fiberOp_apply]
  change ∫ y : G, f (y * g) • π x y v ∂μ = ∫ z : G, f z • π x z (π x g⁻¹ v) ∂μ
  have hchg : (∫ y : G, f (y * g) • π x y v ∂μ) =
      ∫ z : G, f z • π x (z * g⁻¹) v ∂μ := by
    have h := integral_mul_right_eq_self (μ := μ)
      (fun z : G ↦ f z • π x (z * g⁻¹) v) g
    simpa [mul_assoc] using h
  rw [hchg]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [map_mul, mul_apply_eq_comp]

omit [T2Space G] [SecondCountableTopology G] in
private lemma invConj_ccToL2_unimodular (huni : MeasureTheory.IsUnimodularGroup G)
    [μ.IsInvInvariant] (f : C_c(G, ℂ)) :
    invConj μ (ccToL2 μ f) = ccToL2 μ (MeasureTheory.haarStar f) := by
  refine Lp.ext ?_
  have h1 := coeFn_invConj μ (ccToL2 μ f)
  have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_ccToL2 μ f)
  have h3 := coeFn_ccToL2 μ (MeasureTheory.haarStar f)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  rw [hy1, hy3, huni.haarStar_apply]
  simp only [Function.comp_apply] at hy2
  rw [hy2, Complex.star_def]

/-- `plancherelIso hPl` intertwines the left regular representation with `leftMulHS`. -/
theorem plancherelIso_leftRegularRep (hPl : IsPlancherelDual μ μPl e π) (g : G) (ξ : Lp ℂ 2 μ) :
    plancherelIso hPl (leftRegularRep μ g ξ) = leftMulHS hPl μPl g (plancherelIso hPl ξ) := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_unimodular μ hPl.isUnimodularGroup
  have _ : μ.IsInvInvariant := isInvInvariant_of_unimodular μ hPl.isUnimodularGroup
  have he := hPl.isFundamentalMeasurableSeq
  have hcont1 : Continuous fun η : Lp ℂ 2 μ ↦ plancherelIso hPl (leftRegularRep μ g η) :=
    (plancherelIso hPl).continuous.comp (leftRegularRep μ g).continuous
  have hcont2 : Continuous fun η : Lp ℂ 2 μ ↦ leftMulHS hPl μPl g (plancherelIso hPl η) :=
    (leftMulHS hPl μPl g).continuous.comp (plancherelIso hPl).continuous
  refine congrFun (hcont1.ext_on (denseRange_bruhatSubmodule_subtype μ) hcont2 ?_) ξ
  rintro _ ⟨⟨_, ⟨f, hf, rfl⟩⟩, rfl⟩
  change plancherelIso hPl (leftRegularRep μ g (ccToL2 μ f)) =
    leftMulHS hPl μPl g (plancherelIso hPl (ccToL2 μ f))
  have htf_sm : IsBruhatSmooth G (ccTranslateLeft g f : G → ℂ) := hf.translate_left g
  rw [leftRegularRep_ccToL2, plancherelIso_bruhat hPl htf_sm, plancherelIso_bruhat hPl hf,
    leftMulHS, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  filter_upwards [hPl.ae_isHilbertSchmidt hf, hPl.ae_isHilbertSchmidt htf_sm] with x hxf hxtf
  rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxtf,
    hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxf, leftMulHSFiber_hsMatrixOfOp]
  have htrans : hPl.fiberOp (ccTranslateLeft g f) x = (π x g).comp (hPl.fiberOp f x) := by
    have h := hPl.fiberOp_translate_left hf g x
    have h1 : (hf.translate_left g).toCc = ccTranslateLeft g f := by ext y; rfl
    have h2 : hf.toCc = f := by ext y; rfl
    rwa [h1, h2] at h
  exact hsMatrixOfOp_congr he x htrans hxtf (hxf.comp_left (π x g))

/-- `plancherelIso hPl` intertwines the right regular representation with `rightMulHS`. -/
theorem plancherelIso_rightRegularRep (hPl : IsPlancherelDual μ μPl e π)
    [μ.IsMulRightInvariant] (g : G) (ξ : Lp ℂ 2 μ) :
    plancherelIso hPl (rightRegularRep μ g ξ) = rightMulHS hPl μPl g (plancherelIso hPl ξ) := by
  have he := hPl.isFundamentalMeasurableSeq
  have hcont1 : Continuous fun η : Lp ℂ 2 μ ↦ plancherelIso hPl (rightRegularRep μ g η) :=
    (plancherelIso hPl).continuous.comp (rightRegularRep μ g).continuous
  have hcont2 : Continuous fun η : Lp ℂ 2 μ ↦ rightMulHS hPl μPl g (plancherelIso hPl η) :=
    (rightMulHS hPl μPl g).continuous.comp (plancherelIso hPl).continuous
  refine congrFun (hcont1.ext_on (denseRange_ccToL2 μ) hcont2 ?_) ξ
  rintro _ ⟨f, rfl⟩
  dsimp only
  rw [rightRegularRep_ccToL2]
  obtain ⟨hae1, hs1, hmk1⟩ := plancherelIso_ccToL2 hPl (ccTranslateRight g f)
  obtain ⟨hae2, hs2, hmk2⟩ := plancherelIso_ccToL2 hPl f
  rw [hmk1, hmk2, rightMulHS, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  filter_upwards [hae1, hae2] with x hx1 hx2
  rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hx1,
    hsMatrixOfOpTotal_of_isHilbertSchmidt he x hx2, rightMulHSFiber_hsMatrixOfOp]
  exact hsMatrixOfOp_congr he x (fiberOp_ccTranslateRight hPl g f x) hx1 (hx2.comp_right (π x g⁻¹))

/-- `plancherelIso hPl` intertwines the antiunitary involution `invConj μ` with `adjointHS`. -/
theorem plancherelIso_invConj (hPl : IsPlancherelDual μ μPl e π) [μ.IsInvInvariant]
    (ξ : Lp ℂ 2 μ) :
    plancherelIso hPl (invConj μ ξ) =
      adjointHS hPl.isFundamentalMeasurableSeq μPl (plancherelIso hPl ξ) := by
  have he := hPl.isFundamentalMeasurableSeq
  have hcont1 : Continuous fun η : Lp ℂ 2 μ ↦ plancherelIso hPl (invConj μ η) :=
    (plancherelIso hPl).continuous.comp (invConj μ).continuous
  have hcont2 : Continuous fun η : Lp ℂ 2 μ ↦ adjointHS he μPl (plancherelIso hPl η) :=
    (adjointHS he μPl).continuous.comp (plancherelIso hPl).continuous
  refine congrFun (hcont1.ext_on (denseRange_ccToL2 μ) hcont2 ?_) ξ
  rintro _ ⟨f, rfl⟩
  dsimp only
  rw [invConj_ccToL2_unimodular hPl.isUnimodularGroup]
  obtain ⟨hae1, hs1, hmk1⟩ := plancherelIso_ccToL2 hPl (MeasureTheory.haarStar f)
  obtain ⟨hae2, hs2, hmk2⟩ := plancherelIso_ccToL2 hPl f
  rw [hmk1, hmk2]
  have hs2' := isSquareIntegrableSection_adjointHSFiber he μPl hs2
  rw [adjointHS_mk he μPl hs2 hs2', DirectIntegralL2.mk_eq_mk_iff]
  filter_upwards [hae1, hae2] with x hx1 hx2
  rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hx1,
    hsMatrixOfOpTotal_of_isHilbertSchmidt he x hx2,
    ← hsMatrixOfOp_opOfHSMatrix he x (adjointHSFiber he x _)]
  refine hsMatrixOfOp_congr he x ?_ hx1 (isHilbertSchmidt_opOfHSMatrix he x _)
  rw [opOfHSMatrix_adjointHSFiber, opOfHSMatrix_hsMatrixOfOp, hPl.fiberOp_haarStar]

end Equivariance

end PlancherelEquiv
end TopologicalGroup
end PaperLib
