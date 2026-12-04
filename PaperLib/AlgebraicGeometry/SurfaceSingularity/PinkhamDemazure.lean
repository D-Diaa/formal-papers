module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GoodResolution
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GradedCurveDivisor
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.PinkhamCycleEuler

import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Dolgachev–Pinkham–Demazure Graded Dimension Formula on Weighted-Homogeneous Resolutions

Given a weighted-homogeneous normal complex surface singularity `(X, o)` with good simple normal
crossings resolution `R : GoodSurfaceResolution (SeifertStarVertex S.legLen)` whose dual graph is a
Seifert star-shaped resolution graph `S` (`0 < S.centralGenus ∨ 3 ≤ ν`), together with a
good effective `ℕ`-grading `𝒜` on `Γ(R.base, ⊤)`, this module proves:

1. `Γ(R.base, ⊤)` is a finite-type integrally closed `ℂ`-domain of Krull dimension `2`, so
   `GradedCurveDivisor` applies to `K₀ = degreeZeroField 𝒜`.
2. From Pinkham's filtration `I_{ℓ E_{v₀}} = ⨁_{k ≥ ℓ} 𝒜_k`,
   `h(ℓ + 1) - h(ℓ) = finrank ℂ (𝒜 ℓ)`.
3. Comparing the large-degree curve Riemann–Roch dimension of `(𝒜, K₀)` against Pinkham's cycle
   Euler difference `centralWeightCycleEuler_sub` via central-vertex Lipman-cone domination
   identifies `TauCeti.genus ℂ (degreeZeroField 𝒜) = S.centralGenus`.
4. When `S.centralGenus = 0`, exact genus-zero curve Riemann–Roch (`ℓ(D) = max(0, 1 + deg D)`)
   combined with quasi-periodicity yields the Dolgachev–Pinkham–Demazure formula
   `finrank ℂ (𝒜 ℓ) = max(0, 1 + ℓ b₀ - ∑ j, ⌈ℓ ω_j / α_j⌉)` for all `ℓ : ℕ`.

## Main declarations

* `PaperLib.SurfaceSingularity.GoodSurfaceResolution.isDomain_base`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.finiteType_baseAlgebra`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.isIntegrallyClosed_base`:
  commutative-algebraic regularity properties of the coordinate ring `Γ(R.base, ⊤)`.
* `PaperLib.SurfaceSingularity.GoodSurfaceResolution.finrank_gradedPiece_eq_idealCodim_sub`:
  graded-piece dimension as Hilbert-function increment from Pinkham's central-curve filtration.
* Lipman-domination and large-degree cycle Euler evaluation along `F = 𝔬 E_{v₀}^*`
  (in `PaperLib.SurfaceSingularity.GoodSurfaceResolution`):
  `excIdeal_effectiveCycleAt_centralCycle_eq` and
  `hilbertFun_centralBasis_sub_eq_centralWeightCycleEuler_sub`.
* `PaperLib.SurfaceSingularity.GoodSurfaceResolution.genus_degreeZeroField_eq_centralGenus`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.finrank_gradedPiece_eq_dpdPoincareCoeff`:
  genus identification of the central curve and derivation of the Dolgachev–Pinkham–Demazure
  formula.
-/

public section

open AlgebraicGeometry DirectSum CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace PaperLib.SurfaceSingularity.GoodSurfaceResolution

noncomputable section

section BaseRingProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : AlgebraicGeometry.GoodSurfaceResolution ι)

/-- The global sections ring `Γ(R.base, ⊤)` is an integral domain. -/
theorem isDomain_base : IsDomain Γ(R.base, ⊤) :=
  Function.Injective.isDomain R.toFuncField R.toFuncField_injective

/-- Under `R.baseAlgebra`, `Γ(R.base, ⊤)` is a `ℂ`-algebra of finite type. -/
theorem finiteType_baseAlgebra :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    Algebra.FiniteType ℂ Γ(R.base, ⊤) := by
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  have hft : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (R.base ↘ Spec (.of ℂ)).appLE ⊤ ⊤ le_top).hom.FiniteType :=
    Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE (R.base ↘ Spec (.of ℂ)) (isAffineOpen_top _)
  have heq : (Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (R.base ↘ Spec (.of ℂ)).appLE ⊤ ⊤ le_top =
      CommRingCat.ofHom (algebraMap ℂ Γ(R.base, ⊤)) :=
    (Scheme.baseRingToStructurePresheaf_app_eq_appLE ℂ R.base ⊤).symm.trans
      (Scheme.baseRingToStructurePresheaf_app_top ℂ R.base)
  rw [heq] at hft
  exact RingHom.finiteType_algebraMap.mp hft

/-- The global sections ring `Γ(R.base, ⊤)` is integrally closed. -/
theorem isIntegrallyClosed_base : IsIntegrallyClosed Γ(R.base, ⊤) :=
  Scheme.isIntegrallyClosed_sections_top_of_isNormalScheme R.base

end BaseRingProperties

section GradedFiltrationHilbertDiff

private def gradedTailQuotientEquiv {A : Type*} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] {I J : Ideal A} {ℓ : ℕ}
    (hI : I.restrictScalars ℂ = ⨆ (k : ℕ) (_ : ℓ + 1 ≤ k), 𝒜 k)
    (hJ : J.restrictScalars ℂ = ⨆ (k : ℕ) (_ : ℓ ≤ k), 𝒜 k) :
    ((J.map (Ideal.Quotient.mk I)).restrictScalars ℂ) ≃ₗ[ℂ] 𝒜 ℓ := by
  classical
  have hdecomp0 : ∀ {m j : ℕ}, j < m → ∀ {y : A}, y ∈ ⨆ (k : ℕ) (_ : m ≤ k), 𝒜 k →
      (DirectSum.decompose 𝒜 y j : A) = 0 := fun {m j} hjm {y} hy ↦ by
    let π : A →ₗ[ℂ] 𝒜 j :=
      (DirectSum.component ℂ ℕ (fun i ↦ 𝒜 i) j).comp
        (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
    have hle : (⨆ (k : ℕ) (_ : m ≤ k), 𝒜 k) ≤ LinearMap.ker π :=
      iSup₂_le fun k hk x hx ↦
        Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hx (by omega : k ≠ j))
    exact congrArg Subtype.val (hle hy)
  let K : Submodule ℂ (A ⧸ I) := (J.map (Ideal.Quotient.mk I)).restrictScalars ℂ
  let φ : 𝒜 ℓ →ₗ[ℂ] K :=
    { toFun := fun x ↦ ⟨Ideal.Quotient.mk I x.1, Ideal.mem_map_of_mem _ (by
        change (x : A) ∈ J.restrictScalars ℂ
        rw [hJ]
        exact Submodule.mem_iSup_of_mem ℓ (Submodule.mem_iSup_of_mem le_rfl x.2))⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (Ideal.Quotient.mk I) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (by
        change Ideal.Quotient.mk I (r • x.1) = r • Ideal.Quotient.mk I x.1
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        rfl) }
  refine (LinearEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩).symm
  · have hmem : (x : A) - y ∈ ⨆ (k : ℕ) (_ : ℓ + 1 ≤ k), 𝒜 k := by
      rw [← hI]
      exact Ideal.Quotient.eq.mp (congrArg Subtype.val hxy)
    have hzero := hdecomp0 (Nat.lt_succ_self ℓ) hmem
    rw [DirectSum.decompose_of_mem_same 𝒜 ((𝒜 ℓ).sub_mem x.2 y.2)] at hzero
    exact Subtype.ext (sub_eq_zero.mp hzero)
  · have hq' : q ∈ Submodule.map (Ideal.Quotient.mk I).toSemilinearMap J := by
      have hmap := Ideal.map_eq_submodule_map (Ideal.Quotient.mk I) J
      exact hmap ▸ hq
    obtain ⟨y, hyJ, rfl⟩ := Submodule.mem_map.mp hq'
    refine ⟨DirectSum.decompose 𝒜 y ℓ, Subtype.ext ?_⟩
    change Ideal.Quotient.mk I (DirectSum.decompose 𝒜 y ℓ : A) = Ideal.Quotient.mk I y
    rw [Ideal.Quotient.eq]
    have hsum :
        ∑ k ∈ (DirectSum.decompose 𝒜 y).support, (DirectSum.decompose 𝒜 y k : A) = y :=
      DirectSum.sum_support_decompose 𝒜 y
    have hdiff : (DirectSum.decompose 𝒜 y ℓ : A) - y =
        -∑ k ∈ (DirectSum.decompose 𝒜 y).support.erase ℓ, (DirectSum.decompose 𝒜 y k : A) := by
      by_cases hℓ : ℓ ∈ (DirectSum.decompose 𝒜 y).support
      · have hsplit := Finset.add_sum_erase (DirectSum.decompose 𝒜 y).support
          (fun k ↦ (DirectSum.decompose 𝒜 y k : A)) hℓ
        rw [hsum] at hsplit
        conv_lhs => rhs; rw [← hsplit]
        abel
      · rw [Finset.erase_eq_of_notMem hℓ, hsum,
          show (DirectSum.decompose 𝒜 y ℓ : A) = 0 by
            rw [DFinsupp.notMem_support_iff.mp hℓ]; rfl,
          zero_sub]
    rw [hdiff]
    refine I.neg_mem ?_
    change (∑ k ∈ (DirectSum.decompose 𝒜 y).support.erase ℓ, _) ∈ I.restrictScalars ℂ
    rw [hI]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    obtain ⟨hk_ne, hk_supp⟩ := Finset.mem_erase.mp hk
    have hge : ℓ + 1 ≤ k := by
      by_contra hlt
      have hyJ' : y ∈ ⨆ (k : ℕ) (_ : ℓ ≤ k), 𝒜 k := by rw [← hJ]; exact hyJ
      exact (DFinsupp.mem_support_iff.mp hk_supp)
        (Subtype.ext (hdecomp0 (by omega : k < ℓ) hyJ'))
    exact Submodule.mem_iSup_of_mem k
      (Submodule.mem_iSup_of_mem hge (DirectSum.decompose 𝒜 y k).2)

/-- Under Pinkham's central-curve filtration `I_{n E_{v₀}} = ⨁_{k ≥ n} 𝒜_k`, the Hilbert
function increment equals `Module.finrank ℂ (𝒜 ℓ)`. -/
theorem finrank_gradedPiece_eq_idealCodim_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : AlgebraicGeometry.GoodSurfaceResolution ι)
    (𝒜 : ℕ → @Submodule ℂ Γ(R.base, ⊤) _ _
      (let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; inferInstance))
    [let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; GradedAlgebra 𝒜]
    (v₀ : ι) (ℓ : ℕ)
    (hfilt : ∀ n : ℕ, let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      (R.excIdeal ((n : ℤ) • basisCycle v₀)).restrictScalars ℂ =
        ⨆ (k : ℕ) (_ : n ≤ k), 𝒜 k)
    (hfin_quot : let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      Module.Finite ℂ (Γ(R.base, ⊤) ⧸ R.excIdeal (((ℓ + 1 : ℕ) : ℤ) • basisCycle v₀))) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    R.hilbertFun (((ℓ + 1 : ℕ) : ℤ) • basisCycle v₀) =
      R.hilbertFun ((ℓ : ℤ) • basisCycle v₀) + Module.finrank ℂ (𝒜 ℓ) := by
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  have hle_cyc : (ℓ : ℤ) • basisCycle v₀ ≤ ((ℓ + 1 : ℕ) : ℤ) • basisCycle v₀ := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, basisCycle_apply]
    split_ifs <;> omega
  have hle_id :
      R.excIdeal (((ℓ + 1 : ℕ) : ℤ) • basisCycle v₀) ≤ R.excIdeal ((ℓ : ℤ) • basisCycle v₀) :=
    R.excIdeal_antitone hle_cyc
  have hadd := R.idealCodim_eq_add_idealQuotDim hle_id hfin_quot
  have heqv := gradedTailQuotientEquiv 𝒜 (hfilt (ℓ + 1)) (hfilt ℓ)
  change R.idealCodim (R.excIdeal (((ℓ + 1 : ℕ) : ℤ) • basisCycle v₀)) =
    R.idealCodim (R.excIdeal ((ℓ : ℤ) • basisCycle v₀)) + Module.finrank ℂ (𝒜 ℓ)
  rw [hadd, ← heqv.finrank_eq]
  rfl

end GradedFiltrationHilbertDiff

section CentralThresholdHilbertDiff

private lemma floor_ratCast_real (q : ℚ) : ⌊(q : ℝ)⌋ = ⌊q⌋ :=
  Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Int.floor_le q, by exact_mod_cast Int.lt_floor_add_one q⟩

private lemma centralCycle_pos {ν : ℕ} (S : SeifertStarGraph ν)
    (v : SeifertStarVertex S.legLen) : (0 : ℚ) < (ofCycle S.centralCycle) v := by
  rw [ofCycle_apply, ← ofCycle_apply, S.ofCycle_centralCycle, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (Nat.cast_pos.mpr S.centralOrderNat_pos)
    (S.resolutionGraph.dualBasis_pos_of_isConnected S.resolutionGraph_isConnected
      S.centralVertex v)

/-- By central-vertex Lipman-cone domination, the exceptional ideal of
`L(c) = ⌊Z_K + c F⌋` for `F = 𝔬 E_{v₀}^*` coincides with the central-curve divisorial ideal
`R.excIdeal (L(c)_{v₀}^+ E_{v₀})`. -/
theorem excIdeal_effectiveCycleAt_centralCycle_eq {ν : ℕ} (S : SeifertStarGraph ν)
    (R : AlgebraicGeometry.GoodSurfaceResolution (SeifertStarVertex S.legLen))
    (hgraph : R.graph = S.resolutionGraph)
    (hexp : ∀ (f : Γ(R.base, ⊤)) (hf : f ≠ 0), R.exceptionalPart f hf ∈ R.graph.lipmanCone)
    (c : ℝ) :
    R.excIdeal (R.graph.effectiveCycleAt (ofCycle S.centralCycle) c) =
      R.excIdeal
        (((R.graph.effectiveCycleAt (ofCycle S.centralCycle) c S.centralVertex).toNat : ℤ) •
          basisCycle S.centralVertex) := by
  ext f
  by_cases hf : f = 0
  · subst hf; simp
  · rw [R.mem_excIdeal_iff_le_exceptionalPart hf, R.mem_excIdeal_iff_le_exceptionalPart hf]
    have hs_cone : R.exceptionalPart f hf ∈ S.resolutionGraph.lipmanCone :=
      hgraph ▸ hexp f hf
    have hs_nn : 0 ≤ R.exceptionalPart f hf :=
      (S.resolutionGraph.mem_lipmanCone_iff_isAntiNef.mp hs_cone).nonneg
    have hdom :
        R.graph.effectiveCycleAt (ofCycle S.centralCycle) c ≤ R.exceptionalPart f hf ↔
          R.graph.effectiveCycleAt (ofCycle S.centralCycle) c S.centralVertex ≤
            R.exceptionalPart f hf S.centralVertex := by
      rw [hgraph]
      exact S.effectiveCycleAt_centralCycle_le_iff_central_le c hs_cone
    rw [hdom]
    refine ⟨fun h0 v ↦ ?_, fun hle ↦ ?_⟩
    · by_cases hv : v = S.centralVertex
      · subst hv
        simp only [Pi.smul_apply, smul_eq_mul, basisCycle_apply, ↓reduceIte, mul_one]
        have hnn0 : 0 ≤ R.exceptionalPart f hf S.centralVertex := hs_nn S.centralVertex
        omega
      · simp only [Pi.smul_apply, smul_eq_mul, basisCycle_apply, hv, ↓reduceIte, mul_zero]
        exact hs_nn v
    · have hv0 := hle S.centralVertex
      simp only [Pi.smul_apply, smul_eq_mul, basisCycle_apply, ↓reduceIte, mul_one] at hv0
      omega

/-- For `ℓ > S.logDiscrepancyNeg`, the central-curve Hilbert-function difference evaluates to
Pinkham's cycle Euler difference `1 - g + ℓ b₀ - ∑ j, ⌈ℓ ω_j / α_j⌉`. -/
theorem hilbertFun_centralBasis_sub_eq_centralWeightCycleEuler_sub {ν : ℕ}
    (S : SeifertStarGraph ν)
    (R : AlgebraicGeometry.GoodSurfaceResolution (SeifertStarVertex S.legLen))
    (hgraph : R.graph = S.resolutionGraph)
    (hexp : ∀ (f : Γ(R.base, ⊤)) (hf : f ≠ 0), R.exceptionalPart f hf ∈ R.graph.lipmanCone)
    (hhe : ∀ {F : SeifertStarVertex S.legLen → ℚ}, F ∈ R.graph.dualLipmanCone →
      ∀ {c : ℝ}, 0 ≤ c →
        (R.hilbertFun (R.graph.effectiveCycleAt F c) : ℤ) =
          R.graph.cycleEuler (R.graph.effectiveCycleAt F c) + (R.geometricGenus : ℤ))
    {ℓ : ℕ} (hℓ : S.logDiscrepancyNeg < (ℓ : ℚ)) :
    (R.hilbertFun (((ℓ + 1 : ℕ) : ℤ) • basisCycle S.centralVertex) : ℤ) -
        (R.hilbertFun ((ℓ : ℤ) • basisCycle S.centralVertex) : ℤ) =
      1 - (S.centralGenus : ℤ) + (ℓ : ℤ) * (S.b₀ : ℤ) -
        ∑ j : Fin ν, ⌈((ℓ : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ := by
  let cQ : ℚ := ((ℓ : ℚ) - S.logDiscrepancyNeg) / (S.alphaLcm : ℚ)
  let cR : ℝ := (cQ : ℝ)
  have hcQ_pos : 0 < cQ := div_pos (sub_pos.mpr hℓ) (Nat.cast_pos.mpr S.alphaLcm_pos)
  have hcR_pos : 0 < cR := Rat.cast_pos.mpr hcQ_pos
  have hF_dual : ofCycle S.centralCycle ∈ R.graph.dualLipmanCone := by
    rw [hgraph]
    exact S.resolutionGraph.ofCycle_mem_dualLipmanCone_iff.mpr S.centralCycle_mem_lipmanCone
  have hLc_eq :
      S.resolutionGraph.effectiveCycleAt (ofCycle S.centralCycle) cR =
        floorCycle (SeifertStarGraph.centralWeightCycle S (ℓ : ℤ)) := by
    ext v
    rw [ResolutionGraph.effectiveCycleAt_apply, floorCycle_apply,
      SeifertStarGraph.centralWeightCycle_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_natCast]
    have hq_eq :
        ((S.resolutionGraph.canonicalCycle v : ℝ) + cR * ((ofCycle S.centralCycle) v : ℝ)) =
          ((S.resolutionGraph.canonicalCycle v + cQ * (ofCycle S.centralCycle) v : ℚ) : ℝ) := by
      push_cast; rfl
    rw [hq_eq, floor_ratCast_real]
  have hLc_v0 :
      R.graph.effectiveCycleAt (ofCycle S.centralCycle) cR S.centralVertex = (ℓ : ℤ) + 1 := by
    rw [hgraph, hLc_eq, floorCycle_apply, SeifertStarGraph.centralWeightCycle_apply_central]
    have hcast : 1 + ((ℓ : ℤ) : ℚ) = ((1 + (ℓ : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hcast, Int.floor_intCast]
    ring
  have htop_hilb :
      R.hilbertFun (((ℓ + 1 : ℕ) : ℤ) • basisCycle S.centralVertex) =
        R.hilbertFun (R.graph.effectiveCycleAt (ofCycle S.centralCycle) cR) := by
    change R.idealCodim (R.excIdeal (((ℓ + 1 : ℕ) : ℤ) • basisCycle S.centralVertex)) =
      R.idealCodim (R.excIdeal (R.graph.effectiveCycleAt (ofCycle S.centralCycle) cR))
    rw [excIdeal_effectiveCycleAt_centralCycle_eq S R hgraph hexp cR, hLc_v0,
      show (((ℓ : ℤ) + 1).toNat : ℤ) = ((ℓ + 1 : ℕ) : ℤ) by omega]
  obtain ⟨ε, hε_pos, hstep⟩ :=
    ResolutionGraph.exists_floorCycleR_linear_sub_eq_sub_reducedCycle
      cR (centralCycle_pos S) S.resolutionGraph.canonicalCycle
  let δ : ℝ := min (ε / 2) (cR / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos hcR_pos)
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hc_sub_nn : 0 ≤ cR - δ := by linarith [min_le_right (ε / 2) (cR / 2)]
  have hjump_eq :
      jumpSupport cR (ofCycle S.centralCycle) S.resolutionGraph.canonicalCycle =
        @Finset.filter (SeifertStarVertex S.legLen)
          (fun v ↦ ∃ m : ℤ, SeifertStarGraph.centralWeightCycle S (ℓ : ℤ) v = m)
          (Classical.decPred _) Finset.univ := by
    classical
    ext v
    simp only [mem_jumpSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hR : ((SeifertStarGraph.centralWeightCycle S (ℓ : ℤ) v : ℚ) : ℝ) = (k : ℝ) := by
        rw [SeifertStarGraph.centralWeightCycle_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Int.cast_natCast]
        dsimp only [cR, cQ] at hk
        push_cast at hk
        push_cast
        linarith
      exact_mod_cast hR
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hQ : S.resolutionGraph.canonicalCycle v + cQ * (ofCycle S.centralCycle) v = (k : ℚ) := by
        have h := hk
        rw [SeifertStarGraph.centralWeightCycle_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Int.cast_natCast] at h
        exact h
      have hR : ((S.resolutionGraph.canonicalCycle v +
          cQ * (ofCycle S.centralCycle) v : ℚ) : ℝ) = ((k : ℤ) : ℝ) :=
        congrArg (Rat.cast : ℚ → ℝ) hQ
      dsimp only [cQ] at hR
      dsimp only [cR, cQ]
      push_cast at hR ⊢
      linarith
  have hLsub_eq :
      S.resolutionGraph.effectiveCycleAt (ofCycle S.centralCycle) (cR - δ) =
        floorCycle (SeifertStarGraph.centralWeightCycle S (ℓ : ℤ)) -
          SeifertStarGraph.centralWeightJumpDivisor S (ℓ : ℤ) := by
    have hs := hstep δ ⟨hδ_pos, hδ_lt⟩
    ext v
    have hsv := congrFun hs v
    change ⌊(cR - δ) * ((ofCycle S.centralCycle) v : ℝ) +
        (S.resolutionGraph.canonicalCycle v : ℝ)⌋ =
      ⌊cR * ((ofCycle S.centralCycle) v : ℝ) + (S.resolutionGraph.canonicalCycle v : ℝ)⌋ -
        reducedCycle (jumpSupport cR (ofCycle S.centralCycle) S.resolutionGraph.canonicalCycle) v
      at hsv
    rw [ResolutionGraph.effectiveCycleAt_apply, add_comm (S.resolutionGraph.canonicalCycle v : ℝ),
      hsv, add_comm (cR * ((ofCycle S.centralCycle) v : ℝ)),
      ← ResolutionGraph.effectiveCycleAt_apply, hLc_eq, hjump_eq,
      ← SeifertStarGraph.centralWeightJumpDivisor_def S (ℓ : ℤ)]
    rfl
  have hLsub_v0 :
      R.graph.effectiveCycleAt (ofCycle S.centralCycle) (cR - δ) S.centralVertex = (ℓ : ℤ) := by
    rw [hgraph, hLsub_eq, Pi.sub_apply, SeifertStarGraph.centralWeightJumpDivisor_apply_central,
      floorCycle_apply, SeifertStarGraph.centralWeightCycle_apply_central]
    have hcast : 1 + ((ℓ : ℤ) : ℚ) = ((1 + (ℓ : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hcast, Int.floor_intCast]
    ring
  have hbot_hilb :
      R.hilbertFun ((ℓ : ℤ) • basisCycle S.centralVertex) =
        R.hilbertFun (R.graph.effectiveCycleAt (ofCycle S.centralCycle) (cR - δ)) := by
    change R.idealCodim (R.excIdeal ((ℓ : ℤ) • basisCycle S.centralVertex)) =
      R.idealCodim (R.excIdeal (R.graph.effectiveCycleAt (ofCycle S.centralCycle) (cR - δ)))
    rw [excIdeal_effectiveCycleAt_centralCycle_eq S R hgraph hexp (cR - δ), hLsub_v0,
      Int.toNat_natCast]
  have h1 := hhe hF_dual hcR_pos.le
  have h2 := hhe hF_dual hc_sub_nn
  rw [htop_hilb, hbot_hilb, h1, h2, hgraph, hLc_eq, hLsub_eq]
  have heul := SeifertStarGraph.centralWeightCycleEuler_sub S (ℓ : ℤ)
  push_cast at heul ⊢
  linarith

end CentralThresholdHilbertDiff

section PinkhamDolgachevDemazure

private lemma ceil_add_mul_period (n k N : ℕ) {q : ℚ} (hq : ∃ z : ℤ, (N : ℚ) * q = z) :
    ⌈(((n + k * N : ℕ) : ℤ) : ℚ) * q⌉ =
      ⌈((n : ℤ) : ℚ) * q⌉ + (k : ℤ) * ⌈((N : ℤ) : ℚ) * q⌉ := by
  obtain ⟨z, hz⟩ := hq
  have hNz : ⌈((N : ℤ) : ℚ) * q⌉ = z := by
    rw [Int.cast_natCast, hz, Int.ceil_intCast]
  have hdecomp : (((n + k * N : ℕ) : ℤ) : ℚ) * q =
      ((n : ℤ) : ℚ) * q + (((k : ℤ) * z : ℤ) : ℚ) := by
    push_cast
    calc ((n : ℚ) + (k : ℚ) * (N : ℚ)) * q
        = (n : ℚ) * q + (k : ℚ) * ((N : ℚ) * q) := by ring
      _ = (n : ℚ) * q + (k : ℚ) * (z : ℚ) := by rw [hz]
  rw [hdecomp, Int.ceil_add_intCast, hNz]

private lemma quasiPeriodic_eq_of_eventually_sub_eq (Φ₁ Φ₂ : ℕ → ℤ) (g₁ g₂ : ℤ) (L N : ℕ)
    (hN : 0 < N) (hmatch : ∀ n : ℕ, L ≤ n → Φ₁ n - g₁ = Φ₂ n - g₂)
    (hΦ₁_per : ∀ n k : ℕ, Φ₁ (n + k * N) = Φ₁ n + (k : ℤ) * (Φ₁ N - 1))
    (hΦ₂_per : ∀ n k : ℕ, Φ₂ (n + k * N) = Φ₂ n + (k : ℤ) * (Φ₂ N - 1))
    (hΦ₁_zero : Φ₁ 0 = 1) (hΦ₂_zero : Φ₂ 0 = 1) :
    g₁ = g₂ ∧ ∀ n : ℕ, Φ₁ n = Φ₂ n := by
  have h1 := hmatch ((L + 1) * N) (by
    calc L ≤ L + 1 := Nat.le_succ L
      _ = (L + 1) * 1 := (mul_one _).symm
      _ ≤ (L + 1) * N := Nat.mul_le_mul_left _ hN)
  have h2 := hmatch ((L + 2) * N) (by
    calc L ≤ L + 2 := by omega
      _ = (L + 2) * 1 := (mul_one _).symm
      _ ≤ (L + 2) * N := Nat.mul_le_mul_left _ hN)
  rw [show (L + 1) * N = 0 + (L + 1) * N from (zero_add _).symm,
    hΦ₁_per 0 (L + 1), hΦ₂_per 0 (L + 1), hΦ₁_zero, hΦ₂_zero] at h1
  rw [show (L + 2) * N = 0 + (L + 2) * N from (zero_add _).symm,
    hΦ₁_per 0 (L + 2), hΦ₂_per 0 (L + 2), hΦ₁_zero, hΦ₂_zero] at h2
  have hslope : Φ₁ N - 1 = Φ₂ N - 1 := by
    have hdiff : ((L + 2 : ℕ) : ℤ) * (Φ₁ N - 1) - ((L + 1 : ℕ) : ℤ) * (Φ₁ N - 1) =
        ((L + 2 : ℕ) : ℤ) * (Φ₂ N - 1) - ((L + 1 : ℕ) : ℤ) * (Φ₂ N - 1) := by
      linarith
    have hsimp1 : ((L + 2 : ℕ) : ℤ) * (Φ₁ N - 1) - ((L + 1 : ℕ) : ℤ) * (Φ₁ N - 1) = Φ₁ N - 1 := by
      push_cast; ring
    have hsimp2 : ((L + 2 : ℕ) : ℤ) * (Φ₂ N - 1) - ((L + 1 : ℕ) : ℤ) * (Φ₂ N - 1) = Φ₂ N - 1 := by
      push_cast; ring
    linarith
  have hg_eq : g₁ = g₂ := by rw [hslope] at h1; linarith
  refine ⟨hg_eq, fun n ↦ ?_⟩
  have hLn := hmatch (n + L * N) (by
    calc L ≤ L * 1 := (mul_one _).symm.le
      _ ≤ L * N := Nat.mul_le_mul_left _ hN
      _ ≤ n + L * N := Nat.le_add_left _ n)
  rw [hΦ₁_per n L, hΦ₂_per n L, hslope, hg_eq] at hLn
  linarith

private lemma demazure_and_euler_comparison {ν : ℕ} (S : SeifertStarGraph ν)
    (R : AlgebraicGeometry.GoodSurfaceResolution (SeifertStarVertex S.legLen))
    (hgraph : R.graph = S.resolutionGraph)
    (𝒜 : ℕ → @Submodule ℂ Γ(R.base, ⊤) _ _
      (let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; inferInstance))
    [let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; GradedAlgebra 𝒜]
    (hzero : let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      𝒜 0 = Submodule.span ℂ {(1 : Γ(R.base, ⊤))})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (hexp : ∀ (f : Γ(R.base, ⊤)) (hf : f ≠ 0), R.exceptionalPart f hf ∈ R.graph.lipmanCone)
    (hhe : ∀ {F : SeifertStarVertex S.legLen → ℚ}, F ∈ R.graph.dualLipmanCone →
      ∀ {c : ℝ}, 0 ≤ c →
        (R.hilbertFun (R.graph.effectiveCycleAt F c) : ℤ) =
          R.graph.cycleEuler (R.graph.effectiveCycleAt F c) + (R.geometricGenus : ℤ))
    (hfilt : ∀ n : ℕ, let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      (R.excIdeal ((n : ℤ) • basisCycle S.centralVertex)).restrictScalars ℂ =
        ⨆ (k : ℕ) (_ : n ≤ k), 𝒜 k)
    (hfin_quot : ∀ n : ℕ, let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      Module.Finite ℂ (Γ(R.base, ⊤) ⧸ R.excIdeal ((n : ℤ) • basisCycle S.centralVertex)))
    {M : ℕ} {u v : Γ(R.base, ⊤)} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0)
    (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let : IsDomain Γ(R.base, ⊤) := isDomain_base R
    let : Algebra.FiniteType ℂ Γ(R.base, ⊤) := finiteType_baseAlgebra R
    let : IsIntegrallyClosed Γ(R.base, ⊤) := isIntegrallyClosed_base R
    TauCeti.genus ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) = S.centralGenus ∧
      ∀ n : ℕ,
        TauCeti.Divisor.degree
            (GradedSurfaceCurve.demazureFloorDivisor 𝒜 R.ringKrullDim_base hzero heff u v
              (n : ℤ)) + 1 =
          1 + (n : ℤ) * (S.b₀ : ℤ) -
            ∑ j : Fin ν, ⌈((n : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ := by
  extract_lets instAlg instDom instFT instIC
  obtain ⟨L₀, hL₀⟩ := GradedSurfaceCurve.finrank_gradedPiece_eq_riemannRoch_large
    𝒜 R.ringKrullDim_base hzero heff hu hu0 hv hv0
  let L₁ : ℕ := (max 0 (⌊S.logDiscrepancyNeg⌋ + 1)).toNat
  let L : ℕ := max L₀ L₁
  let M_dem := GradedSurfaceCurve.demazurePeriod 𝒜 R.ringKrullDim_base hzero heff u v
  have hM_pos : 0 < M_dem :=
    GradedSurfaceCurve.demazurePeriod_pos 𝒜 R.ringKrullDim_base hzero heff u v
  let N : ℕ := M_dem * S.alphaLcm
  have hN_pos : 0 < N := mul_pos hM_pos S.alphaLcm_pos
  let supp := GradedSurfaceCurve.demazureSupport 𝒜 R.ringKrullDim_base hzero heff u v
  let Φ₁ : ℕ → ℤ := fun n ↦
    1 + (n : ℤ) * GradedSurfaceCurve.demazureIntDeg 𝒜 R.ringKrullDim_base hzero heff u v -
      ∑ P ∈ supp,
        ⌈((n : ℤ) : ℚ) *
          GradedSurfaceCurve.demazureFracPart 𝒜 R.ringKrullDim_base hzero heff u v P⌉
  let Φ₂ : ℕ → ℤ := fun n ↦
    1 + (n : ℤ) * (S.b₀ : ℤ) - ∑ j : Fin ν, ⌈((n : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉
  have hΦ₁_deg : ∀ n : ℕ,
      TauCeti.Divisor.degree
          (GradedSurfaceCurve.demazureFloorDivisor 𝒜 R.ringKrullDim_base hzero heff u v
            (n : ℤ)) + 1 = Φ₁ n := fun n ↦ by
    rw [GradedSurfaceCurve.demazureFloorDivisor_degree_formula]
    dsimp only [Φ₁, supp]
    ring
  have hmatch : ∀ n : ℕ, L ≤ n →
      Φ₁ n - (TauCeti.genus ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) : ℤ) =
        Φ₂ n - (S.centralGenus : ℤ) := fun n hn ↦ by
    have hn0 : L₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : S.logDiscrepancyNeg < (n : ℚ) := by
      have hln : L₁ ≤ n := le_trans (le_max_right _ _) hn
      have hfl : (⌊S.logDiscrepancyNeg⌋ + 1 : ℤ) ≤ (n : ℤ) := by omega
      have hlt : S.logDiscrepancyNeg < ((⌊S.logDiscrepancyNeg⌋ + 1 : ℤ) : ℚ) := by
        push_cast; exact Int.lt_floor_add_one _
      exact lt_of_lt_of_le hlt (by exact_mod_cast hfl)
    have hrr := hL₀ n hn0
    have heul := hilbertFun_centralBasis_sub_eq_centralWeightCycleEuler_sub
      S R hgraph hexp hhe hn1
    have hhilb := finrank_gradedPiece_eq_idealCodim_sub R 𝒜 S.centralVertex n hfilt
      (hfin_quot (n + 1))
    have hfin_eq : (Module.finrank ℂ (𝒜 n) : ℤ) =
        (R.hilbertFun (((n + 1 : ℕ) : ℤ) • basisCycle S.centralVertex) : ℤ) -
          (R.hilbertFun ((n : ℤ) • basisCycle S.centralVertex) : ℤ) := by
      omega
    rw [hfin_eq, heul] at hrr
    have h1 :
        1 - (S.centralGenus : ℤ) + (n : ℤ) * (S.b₀ : ℤ) -
            ∑ j : Fin ν, ⌈((n : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ =
          Φ₂ n - (S.centralGenus : ℤ) := by
      dsimp only [Φ₂]; abel
    have h2 :
        1 - (TauCeti.genus ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) : ℤ) +
            (n : ℤ) * GradedSurfaceCurve.demazureIntDeg 𝒜 R.ringKrullDim_base hzero heff u v -
            ∑ P ∈ supp,
              ⌈((n : ℤ) : ℚ) *
                GradedSurfaceCurve.demazureFracPart 𝒜 R.ringKrullDim_base hzero heff u v P⌉ =
          Φ₁ n - (TauCeti.genus ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) : ℤ) := by
      dsimp only [Φ₁, supp]; abel
    exact h2.symm.trans (hrr.symm.trans h1)
  have hfrac_int : ∀ P ∈ supp, ∃ z : ℤ,
      (N : ℚ) * GradedSurfaceCurve.demazureFracPart 𝒜 R.ringKrullDim_base hzero heff u v P = z :=
    fun P hP ↦ by
      obtain ⟨z₀, hz₀⟩ := GradedSurfaceCurve.exists_int_demazurePeriod_mul_demazureFracPart
        𝒜 R.ringKrullDim_base hzero heff u v hP
      refine ⟨(S.alphaLcm : ℤ) * z₀, ?_⟩
      dsimp only [N]
      push_cast
      calc ((M_dem : ℚ) * (S.alphaLcm : ℚ)) *
            GradedSurfaceCurve.demazureFracPart 𝒜 R.ringKrullDim_base hzero heff u v P
          = (S.alphaLcm : ℚ) * ((M_dem : ℚ) *
              GradedSurfaceCurve.demazureFracPart 𝒜 R.ringKrullDim_base hzero heff u v P) := by
            ring
        _ = (S.alphaLcm : ℚ) * (z₀ : ℚ) := by rw [hz₀]
  have hseif_int : ∀ j : Fin ν, ∃ z : ℤ,
      (N : ℚ) * ((S.ω j : ℚ) / (S.α j : ℚ)) = z := fun j ↦ by
    have hα_dvd : S.α j ∣ N := dvd_mul_of_dvd_right (S.dvd_alphaLcm j) M_dem
    obtain ⟨q, hq⟩ := hα_dvd
    have hα_ne : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
    refine ⟨(q : ℤ) * (S.ω j : ℤ), ?_⟩
    have hNq : (N : ℚ) = (S.α j : ℚ) * (q : ℚ) := by exact_mod_cast hq
    push_cast
    rw [hNq]
    field_simp [hα_ne]
  have hΦ₁_per : ∀ n k : ℕ, Φ₁ (n + k * N) = Φ₁ n + (k : ℤ) * (Φ₁ N - 1) := fun n k ↦ by
    dsimp only [Φ₁]
    have hsum1 : ∑ P ∈ supp, ⌈(((n + k * N : ℕ) : ℤ) : ℚ) *
          GradedSurfaceCurve.demazureFracPart 𝒜 R.ringKrullDim_base hzero heff u v P⌉ =
        ∑ P ∈ supp, ⌈((n : ℤ) : ℚ) *
          GradedSurfaceCurve.demazureFracPart 𝒜 R.ringKrullDim_base hzero heff u v P⌉ +
          (k : ℤ) * ∑ P ∈ supp, ⌈((N : ℤ) : ℚ) *
            GradedSurfaceCurve.demazureFracPart 𝒜 R.ringKrullDim_base hzero heff u v P⌉ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun P hP ↦ ceil_add_mul_period n k N (hfrac_int P hP)
    rw [hsum1]
    push_cast
    ring
  have hΦ₂_per : ∀ n k : ℕ, Φ₂ (n + k * N) = Φ₂ n + (k : ℤ) * (Φ₂ N - 1) := fun n k ↦ by
    dsimp only [Φ₂]
    have hsum2 : ∑ j : Fin ν, ⌈(((n + k * N : ℕ) : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ =
        ∑ j : Fin ν, ⌈((n : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ +
          (k : ℤ) * ∑ j : Fin ν, ⌈((N : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [mul_div_assoc, Int.cast_natCast] using ceil_add_mul_period n k N (hseif_int j)
    rw [hsum2]
    push_cast
    ring
  have hΦ₁_zero : Φ₁ 0 = 1 := by simp [Φ₁]
  have hΦ₂_zero : Φ₂ 0 = 1 := by simp [Φ₂]
  obtain ⟨hg_eqZ, hΦ_eq⟩ := quasiPeriodic_eq_of_eventually_sub_eq Φ₁ Φ₂
    (TauCeti.genus ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) : ℤ) (S.centralGenus : ℤ)
    L N hN_pos hmatch hΦ₁_per hΦ₂_per hΦ₁_zero hΦ₂_zero
  refine ⟨Int.ofNat.inj hg_eqZ, fun n ↦ ?_⟩
  rw [hΦ₁_deg n, hΦ_eq n]

/-- **Central-curve genus identification**: under Pinkham's central-curve filtration and
hilbert-euler identities, the genus of the degree-zero curve function field `degreeZeroField 𝒜`
equals `S.centralGenus`. -/
theorem genus_degreeZeroField_eq_centralGenus {ν : ℕ} (S : SeifertStarGraph ν)
    (R : AlgebraicGeometry.GoodSurfaceResolution (SeifertStarVertex S.legLen))
    (hgraph : R.graph = S.resolutionGraph)
    (𝒜 : ℕ → @Submodule ℂ Γ(R.base, ⊤) _ _
      (let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; inferInstance))
    [let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; GradedAlgebra 𝒜]
    (hzero : let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      𝒜 0 = Submodule.span ℂ {(1 : Γ(R.base, ⊤))})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (hexp : ∀ (f : Γ(R.base, ⊤)) (hf : f ≠ 0), R.exceptionalPart f hf ∈ R.graph.lipmanCone)
    (hhe : ∀ {F : SeifertStarVertex S.legLen → ℚ}, F ∈ R.graph.dualLipmanCone →
      ∀ {c : ℝ}, 0 ≤ c →
        (R.hilbertFun (R.graph.effectiveCycleAt F c) : ℤ) =
          R.graph.cycleEuler (R.graph.effectiveCycleAt F c) + (R.geometricGenus : ℤ))
    (hfilt : ∀ n : ℕ, let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      (R.excIdeal ((n : ℤ) • basisCycle S.centralVertex)).restrictScalars ℂ =
        ⨆ (k : ℕ) (_ : n ≤ k), 𝒜 k)
    (hfin_quot : ∀ n : ℕ, let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      Module.Finite ℂ (Γ(R.base, ⊤) ⧸ R.excIdeal ((n : ℤ) • basisCycle S.centralVertex))) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    let : IsDomain Γ(R.base, ⊤) := isDomain_base R
    TauCeti.genus ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) = S.centralGenus := by
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  let : IsDomain Γ(R.base, ⊤) := isDomain_base R
  obtain ⟨M, u, v, hu, hu0, hv, hv0⟩ := GradedSurfaceCurve.exists_unit_grade_one 𝒜 heff
  exact (demazure_and_euler_comparison S R hgraph 𝒜 hzero heff hexp hhe hfilt hfin_quot
    hu hu0 hv hv0).1

/-- **Dolgachev–Pinkham–Demazure graded dimension formula**: when `S.centralGenus = 0`, for
every `ℓ : ℕ`,
`Module.finrank ℂ (𝒜 ℓ) = (1 + ℓ b₀ - ∑ j, ⌈ℓ ω_j / α_j⌉).toNat`. -/
theorem finrank_gradedPiece_eq_dpdPoincareCoeff {ν : ℕ} (S : SeifertStarGraph ν)
    (hgen : S.centralGenus = 0)
    (R : AlgebraicGeometry.GoodSurfaceResolution (SeifertStarVertex S.legLen))
    (hgraph : R.graph = S.resolutionGraph)
    (𝒜 : ℕ → @Submodule ℂ Γ(R.base, ⊤) _ _
      (let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; inferInstance))
    [let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; GradedAlgebra 𝒜]
    (hzero : let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      𝒜 0 = Submodule.span ℂ {(1 : Γ(R.base, ⊤))})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (hexp : ∀ (f : Γ(R.base, ⊤)) (hf : f ≠ 0), R.exceptionalPart f hf ∈ R.graph.lipmanCone)
    (hhe : ∀ {F : SeifertStarVertex S.legLen → ℚ}, F ∈ R.graph.dualLipmanCone →
      ∀ {c : ℝ}, 0 ≤ c →
        (R.hilbertFun (R.graph.effectiveCycleAt F c) : ℤ) =
          R.graph.cycleEuler (R.graph.effectiveCycleAt F c) + (R.geometricGenus : ℤ))
    (hfilt : ∀ n : ℕ, let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      (R.excIdeal ((n : ℤ) • basisCycle S.centralVertex)).restrictScalars ℂ =
        ⨆ (k : ℕ) (_ : n ≤ k), 𝒜 k)
    (hfin_quot : ∀ n : ℕ, let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      Module.Finite ℂ (Γ(R.base, ⊤) ⧸ R.excIdeal ((n : ℤ) • basisCycle S.centralVertex)))
    (ℓ : ℕ) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    Module.finrank ℂ (𝒜 ℓ) =
      (1 + (ℓ : ℤ) * (S.b₀ : ℤ) - ∑ j : Fin ν, ⌈((ℓ : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉).toNat := by
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
  let : IsDomain Γ(R.base, ⊤) := isDomain_base R
  let : Algebra.FiniteType ℂ Γ(R.base, ⊤) := finiteType_baseAlgebra R
  let : IsIntegrallyClosed Γ(R.base, ⊤) := isIntegrallyClosed_base R
  obtain ⟨M, u, v, hu, hu0, hv, hv0⟩ := GradedSurfaceCurve.exists_unit_grade_one 𝒜 heff
  obtain ⟨hg_eq, hdeg_eq⟩ := demazure_and_euler_comparison S R hgraph 𝒜 hzero heff hexp hhe
    hfilt hfin_quot hu hu0 hv hv0
  have hg0 : TauCeti.genus ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) = 0 := hg_eq.trans hgen
  have hK₀ : TauCeti.IsFunctionField ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) :=
    GradedSurfaceCurve.isFunctionField_degreeZeroField 𝒜 R.ringKrullDim_base hzero heff
  have hex : IsIntegrallyClosedIn ℂ (GradedSurfaceCurve.degreeZeroField 𝒜) :=
    GradedSurfaceCurve.isIntegrallyClosedIn_degreeZeroField 𝒜 hzero heff
  have eqv := GradedSurfaceCurve.gradedPieceLinearEquivRiemannRochSpace
    𝒜 R.ringKrullDim_base hzero heff hu hu0 hv hv0 ℓ
  rw [eqv.finrank_eq, ← TauCeti.Divisor.dim_def,
    GradedSurfaceCurve.dim_eq_degree_add_one_toNat_of_genus_zero hK₀ hex hg0, hdeg_eq ℓ]

end PinkhamDolgachevDemazure

end

end PaperLib.SurfaceSingularity.GoodSurfaceResolution
