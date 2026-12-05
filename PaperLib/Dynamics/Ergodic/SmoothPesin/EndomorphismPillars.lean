module

public import PaperLib.Dynamics.Ergodic.SmoothPesin.RiemannianSurface
public import PaperLib.Dynamics.Ergodic.SmoothPesin.StableManifold
public import PaperLib.Dynamics.Torus.KroneckerClosure

import PaperLib.Dynamics.Ergodic.MixingCriterion
import PaperLib.Dynamics.Torus.Automorphism
import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Canonical Smooth Endomorphism Pesin Pillars on Compact Riemannian Surfaces

Canonical smooth endomorphism pillar statements (`megatheorem`), Pesin countable ergodic–Bernoulli
cyclic spectral decomposition infrastructure under standard Lean axioms, ergonomic
`@[megatheorem_corollary]` specializations, unconditional closed-surface Hopf–Pesin–Ledrappier
ergodicity and Bernoulli theorems, hypothesis-sharpness counterexamples, and a degree-three
conservative non-invertible Anosov witness (under standard Lean axioms) for `C^{1+ε}` and `C²`
conservative regular endomorphisms on compact boundaryless 2-dimensional Riemannian surfaces:

1. **Pesin cyclic Bernoulli spectral decomposition (under standard Lean axioms)**:
   - `PaperLib.MeasureTheory.cyclicNext`, `PaperLib.MeasureTheory.IsPesinBernoulliDecomposition`,
     `PaperLib.MeasureTheory.IsNormalizedRiemannianVolume.absolutelyContinuous`, and
     `PaperLib.MeasureTheory.isBernoulli_of_isPesinBernoulliDecomposition_of_ergodic_iterate`
     (deriving `IsBernoulli f μ` from total ergodicity and a cyclic Bernoulli spectral
     decomposition).
   - Standard-axioms base-case and sharpness witnesses
     `PaperLib.MeasureTheory.isPesinBernoulliDecomposition_coordShift_bool` and
     `PaperLib.MeasureTheory.exists_totallyErgodic_not_pesinBernoulliDecomp_addLeft_unitAddTorus`.
2. **Pesin's entropy formula for smooth conservative surface endomorphisms**:
   - `PaperLib.MeasureTheory.qianZhu_pesinEntropyFormula` (`megatheorem`), together with `C²` and
     `UnitAddTorus (Fin 2)` `@[megatheorem_corollary]` specializations
     `qianZhu_pesinEntropyFormula_c2`, `qianZhu_pesinEntropyFormula_unitAddTorus`, and
     `qianZhu_pesinEntropyFormula_unitAddTorus_c2`.
3. **Pesin–Ledrappier–Qian–Zhu spectral decomposition and lamination theorem**:
   - `PaperLib.MeasureTheory.pesin_ledrappier_qianZhu_endomorphism_spectralDecomposition`
     (`megatheorem`), stated for arbitrary `C^{1+ε}` local diffeomorphisms preserving a
     non-uniformly hyperbolic probability measure `μ ≪ TauCeti.riemannianVolume I M` without
     assuming total ergodicity.
   - Derives BOTH `PaperLib.MeasureTheory.qianZhu_liu_endomorphismPesinLamination` and
     `PaperLib.MeasureTheory.ledrappier_qianZhu_endomorphism_isBernoulli` (together with their `C²`
     and `UnitAddTorus (Fin 2)` specializations) as `@[megatheorem_corollary]` theorems.
4. **Unconditional closed-surface Theorem D (ergodicity and Bernoulli from large intrinsic Pesin
   stable manifolds)**:
   - `PaperLib.MeasureTheory.ergodic_surface_of_diam_pesinStableManifold_gt`,
     `PaperLib.MeasureTheory.ergodic_surface_c2_of_diam_pesinStableManifold_gt`,
     `PaperLib.MeasureTheory.ergodic_and_isBernoulli_surface_of_diam_pesinStableManifold_gt`, and
     `PaperLib.MeasureTheory.ergodic_and_isBernoulli_surface_c2_of_diam_pesinStableManifold_gt`.
5. **Hypothesis-sharpness and positive Anosov witnesses (under standard Lean axioms) on
   `UnitAddTorus (Fin 2)`**:
   - `PaperLib.Dynamics.pesinStableManifold_id_eq_singleton` and
     `PaperLib.MeasureTheory.not_exists_c1_curve_pesinStableManifold_id_unitAddTorus`: refutes
     immersed `C¹` Pesin stable curves for `id` when
     `PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic` is omitted.
   - An unnamed `example` in section 4 proves the positive joint-hypotheses witness for the
     genuinely non-invertible degree-3 conservative Anosov torus endomorphism induced by
     `!![4, 1; 1, 1]`.

## Main definitions

- `PaperLib.MeasureTheory.cyclicNext`: cyclic successor `r ↦ (r + 1) mod p` on `Fin p` (`1 ≤ p`).
- `PaperLib.MeasureTheory.IsPesinBernoulliDecomposition`: Pesin countable ergodic–Bernoulli cyclic
  spectral decomposition coupled to a local stable plaque family `Wsloc`.

## Main results

- `PaperLib.MeasureTheory.cyclicNext_def`, `PaperLib.MeasureTheory.cyclicNext_iterate_val`,
  `PaperLib.MeasureTheory.cyclicNext_iterate_self`, `PaperLib.MeasureTheory.cyclicNext_ne_self`,
  `PaperLib.MeasureTheory.isPesinBernoulliDecomposition_def`,
  `PaperLib.MeasureTheory.isPesinBernoulliDecomposition_iff`,
  `PaperLib.MeasureTheory.IsNormalizedRiemannianVolume.absolutelyContinuous`,
  `PaperLib.MeasureTheory.isBernoulli_of_isPesinBernoulliDecomposition_of_ergodic_iterate`,
  `PaperLib.MeasureTheory.isPesinBernoulliDecomposition_coordShift_bool`,
  `PaperLib.MeasureTheory.exists_totallyErgodic_not_pesinBernoulliDecomp_addLeft_unitAddTorus`.
- `PaperLib.MeasureTheory.qianZhu_pesinEntropyFormula`,
  `PaperLib.MeasureTheory.qianZhu_pesinEntropyFormula_c2`,
  `PaperLib.MeasureTheory.qianZhu_pesinEntropyFormula_unitAddTorus`,
  `PaperLib.MeasureTheory.qianZhu_pesinEntropyFormula_unitAddTorus_c2`.
- `PaperLib.MeasureTheory.pesin_ledrappier_qianZhu_endomorphism_spectralDecomposition`,
  `PaperLib.MeasureTheory.qianZhu_liu_endomorphismPesinLamination`,
  `PaperLib.MeasureTheory.qianZhu_liu_endomorphismPesinLamination_c2`,
  `PaperLib.MeasureTheory.qianZhu_liu_endomorphismPesinLamination_unitAddTorus`.
- `PaperLib.MeasureTheory.ledrappier_qianZhu_endomorphism_isBernoulli`,
  `PaperLib.MeasureTheory.ledrappier_qianZhu_endomorphism_isBernoulli_c2`,
  `PaperLib.MeasureTheory.ledrappier_qianZhu_endomorphism_isBernoulli_unitAddTorus`.
- `PaperLib.MeasureTheory.ergodic_surface_of_diam_pesinStableManifold_gt`,
  `PaperLib.MeasureTheory.ergodic_surface_c2_of_diam_pesinStableManifold_gt`,
  `PaperLib.MeasureTheory.ergodic_and_isBernoulli_surface_of_diam_pesinStableManifold_gt`,
  `PaperLib.MeasureTheory.ergodic_and_isBernoulli_surface_c2_of_diam_pesinStableManifold_gt`.
- `PaperLib.Dynamics.pesinStableManifold_id_eq_singleton`,
  `PaperLib.MeasureTheory.not_exists_c1_curve_pesinStableManifold_id_unitAddTorus`.

## References

- V. A. Rokhlin (1961), *Exact endomorphisms of a Lebesgue space*,
  *Izv. Akad. Nauk SSSR Ser. Mat.* **25**, 499–530 (*Amer. Math. Soc. Transl.* (2) **39**, 1–36).
- R. F. Williams (1974), *Expanding attractors*, *Publ. Math. IHÉS* **43**, 169–203.
- Ya. B. Pesin (1976), *Invariant manifold families which correspond to nonvanishing
  characteristic exponents*, *Izv. Akad. Nauk SSSR Ser. Mat.* **40**(6), 1332–1379
  (*Math. USSR-Izv.* **10**(6), 1261–1305).
- Ya. B. Pesin (1977), *Characteristic Lyapunov exponents and smooth ergodic theory*,
  *Russian Math. Surveys* **32**(4), 55–114, Theorems 7.2, 7.9, 8.1
  (DOI: `10.1070/rm1977v032n04abeh001639`).
- D. Ruelle (1978), *An inequality for the entropy of differentiable maps*,
  *Bol. Soc. Brasil. Mat.* **9**(1), 83–87.
- F. Ledrappier (1984), *Propriétés ergodiques des mesures de Sinaï*,
  *Publ. Math. IHÉS* **59**, 163–188, Theorem 5.10 (DOI: `10.1007/bf02698772`).
- F. Ledrappier and L.-S. Young (1985), *The metric entropy of diffeomorphisms. I*,
  *Ann. of Math.* (2) **122**(3), 509–539, Theorem A (DOI: `10.2307/1971328`).
- P.-D. Liu (1998), *Pesin's entropy formula for endomorphisms*,
  *Nagoya Math. J.* **150**, 197–209 (DOI: `10.1017/s0027763000025113`).
- M. Qian and S. Zhu (2002), *SRB measures and Pesin's entropy formula for endomorphisms*,
  *Trans. Amer. Math. Soc.* **354**(4), 1453–1471 (DOI: `10.1090/s0002-9947-01-02792-1`).
- L. Barreira and Ya. B. Pesin (2007), *Nonuniform Hyperbolicity*, Encyclopedia of Mathematics and
  its Applications **115**, Cambridge Univ. Press, Theorems 9.2.1, 9.5.1, 9.6.1
  (DOI: `10.1017/cbo9781107326026`, ISBN `978-0-521-83258-8`).
- P.-D. Liu (2008), *Entropy formula for endomorphisms: Relations between entropy, exponents and
  dimension*, *Discrete Contin. Dyn. Syst.* **21**, 367 (DOI: `10.3934/dcds.2008.21.367`).
- P.-D. Liu (2008), *Invariant measures satisfying an equality relating entropy, folding entropy
  and negative Lyapunov exponents*, *Commun. Math. Phys.* **284**(2), 391–406.
- M. Qian, J.-S. Xie, and S. Zhu (2009), *Smooth Ergodic Theory for Endomorphisms*,
  Lecture Notes in Math. **1978**, Springer-Verlag, Berlin
  (DOI: `10.1007/978-3-642-01954-8`, ISBN `978-3-642-01953-1`).
- P.-D. Liu and L. Shu (2011), *Absolute continuity of hyperbolic invariant measures for
  endomorphisms*, *Nonlinearity* **24**(5), 1595–1611.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open _root_.Dynamics
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal ProbabilityTheory Topology

namespace PaperLib

private local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-! ### 1. Sharpness lemmas (under standard Lean axioms) for intrinsic Pesin stable manifolds -/

namespace Dynamics

/-- Under the identity map `id : M → M` on any metric space `M`, the intrinsic Pesin stable
manifold at every point `x : M` reduces to `{x}`. -/
@[simp]
theorem pesinStableManifold_id_eq_singleton {M : Type*} [MetricSpace M] (x : M) :
    pesinStableManifold (id : M → M) x = {x} := by
  ext y
  simp only [mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ self_mem_pesinStableManifold (id : M → M) x⟩
  have htend := tendsto_dist_of_mem_pesinStableManifold hy
  simp only [Function.iterate_id, id_eq] at htend
  exact (dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend)).symm

end Dynamics

namespace MeasureTheory

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) for Pesin stable curves on
`UnitAddTorus (Fin 2)`**: the smooth conservative local diffeomorphism
`id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` satisfies every regularity, local
invertibility, and normalized-Riemannian-volume hypothesis of
`qianZhu_liu_endomorphismPesinLamination` except
`PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic`, and at every `x : UnitAddTorus (Fin 2)` no
`C¹` curve `η : ℝ → (Fin 2 → ℝ)` with `deriv η 0 ≠ 0` maps `Icc (-1) 1` into
`PaperLib.Dynamics.pesinStableManifold id x`. -/
theorem not_exists_c1_curve_pesinStableManifold_id_unitAddTorus :
    ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 2
      (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) ∧
    (∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) x)) ∧
    MeasurePreserving (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))) ∧
    IsNormalizedRiemannianVolume (Manifold.unitTorusModel (Fin 2))
      (volume : Measure (UnitAddTorus (Fin 2))) ∧
    ¬ Dynamics.IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2))
        (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
    ∀ x : UnitAddTorus (Fin 2),
      ¬ ∃ η : ℝ → (Fin 2 → ℝ), ContDiff ℝ 1 η ∧ deriv η 0 ≠ 0 ∧
        (UnitAddTorus.torusMk ∘ η) '' Icc (-1) 1 ⊆
          Dynamics.pesinStableManifold
            (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) x := by
  refine ⟨contMDiff_id, fun x ↦ by rw [mfderiv_id]; exact Function.bijective_id,
    MeasurePreserving.id volume, isNormalizedRiemannianVolume_volume_unitAddTorus (Fin 2), ?_, ?_⟩
  · rintro ⟨_, hae⟩
    obtain ⟨x, _, vPos, _, cPos, _, _, _, hcPos, _, _, htend⟩ := hae.exists
    have hnorm : ∀ n : ℕ,
        ‖(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          ((id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))^[n]) x) vPos‖ = ‖vPos‖ := fun n ↦ by
      rw [Function.iterate_id, mfderiv_id]; rfl
    simp only [hnorm] at htend
    have hzero : Tendsto (fun n : ℕ ↦ Real.log ‖vPos‖ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    linarith [tendsto_nhds_unique htend hzero]
  · rintro x ⟨η, hη, hne, hsub⟩
    rw [Dynamics.pesinStableManifold_id_eq_singleton] at hsub
    have h0_eq : UnitAddTorus.torusMk (η 0) = x :=
      mem_singleton_iff.mp (hsub ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
    have hnear : ∀ᶠ s : ℝ in 𝓝 0, dist (η s) (η 0) < (1 / 4 : ℝ) :=
      hη.continuous.continuousAt.tendsto (Metric.ball_mem_nhds (η 0) (by positivity))
    have hev_const : η =ᶠ[𝓝 0] fun _ ↦ η 0 := by
      filter_upwards [hnear, Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with s hs_dist hs_Ioo
      have hs_eq : UnitAddTorus.torusMk (η s) = UnitAddTorus.torusMk (η 0) :=
        (mem_singleton_iff.mp (hsub ⟨s, ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩, rfl⟩)).trans h0_eq.symm
      ext i
      have hcoe : ((η s i - η 0 i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [QuotientAddGroup.mk_sub, sub_eq_zero]
        exact congrFun hs_eq i
      have habs : |η s i - η 0 i| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_of_pos one_pos]
        have hle : |η s i - η 0 i| ≤ ‖η s - η 0‖ := by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (η s - η 0) i
        have hlt : ‖η s - η 0‖ < 1 / 4 := by simpa [dist_eq_norm] using hs_dist
        linarith
      have hnorm0 : |η s i - η 0 i| = 0 := by
        have h1 := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs
        rw [hcoe, norm_zero] at h1
        exact h1.symm
      exact sub_eq_zero.mp (abs_eq_zero.mp hnorm0)
    exact hne ((hev_const.deriv_eq).trans (deriv_const (0 : ℝ) (η 0)))

/-! ### 1b. Pesin cyclic Bernoulli spectral decomposition (standard Lean axioms) -/

section PesinSpectralDecomposition

/-- Cyclic successor `r ↦ (r + 1) mod p` on `Fin p` for a positive period `p ≥ 1`. -/
@[expose]
def cyclicNext {p : ℕ} (hp : 1 ≤ p) (r : Fin p) : Fin p :=
  ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.cyclicNext`. -/
lemma cyclicNext_def {p : ℕ} (hp : 1 ≤ p) (r : Fin p) :
    cyclicNext hp r = ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩ := rfl

/-- The `k`-th iterate of `cyclicNext hp` shifts indices by `+ k (mod p)`. -/
theorem cyclicNext_iterate_val {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (r : Fin p) :
    ((cyclicNext hp)^[k] r).1 = (r.1 + k) % p := by
  induction k generalizing r with
  | zero => simp [Nat.mod_eq_of_lt r.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, cyclicNext, Nat.mod_add_mod, add_assoc, add_comm 1 k]

/-- Applying `cyclicNext hp` exactly `p` times returns to the starting index. -/
theorem cyclicNext_iterate_self {p : ℕ} (hp : 1 ≤ p) (r : Fin p) :
    (cyclicNext hp)^[p] r = r := by
  ext
  rw [cyclicNext_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]

/-- Whenever `p ≥ 2`, `cyclicNext` has no fixed points in `Fin p`. -/
theorem cyclicNext_ne_self {p : ℕ} (hp : 2 ≤ p) (r : Fin p) :
    cyclicNext (le_trans (by decide : 1 ≤ 2) hp) r ≠ r := by
  intro heq
  have hval : (r.1 + 1) % p = r.1 := congrArg Fin.val heq
  by_cases hlt : r.1 + 1 < p
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hEq : r.1 + 1 = p := by omega
    rw [hEq, Nat.mod_self] at hval
    omega

/-- **Pesin countable ergodic–Bernoulli cyclic spectral decomposition coupled to a local stable
plaque family `Wsloc`**: there exist a countable index type `Idx`, positive periods `p : Idx → ℕ`,
and pairwise disjoint measurable sets `C i r` (`i : Idx`, `r : Fin (p i)`) of strictly positive
`μ`-measure covering `M` modulo `μ` such that `f` maps `C i r` into `C i (cyclicNext (hp i) r)`,
every cyclic piece `C i r` is saturated by `Wsloc`, and the return map `f^[p i]` is Bernoulli
with respect to the conditional probability measure `μ[|C i r]`. -/
@[expose]
def IsPesinBernoulliDecomposition {M : Type*} [MeasurableSpace M] [StandardBorelSpace M]
    (f : M → M) (μ : Measure M) (Wsloc : M → Set M) : Prop :=
  ∃ (Idx : Type) (_ : Countable Idx) (p : Idx → ℕ) (hp : ∀ i, 1 ≤ p i)
    (C : (i : Idx) → Fin (p i) → Set M),
    (∀ i r, MeasurableSet (C i r) ∧ 0 < μ (C i r)) ∧
    (∀ i₁ r₁ i₂ r₂, (⟨i₁, r₁⟩ : Sigma fun i ↦ Fin (p i)) ≠ ⟨i₂, r₂⟩ →
      Disjoint (C i₁ r₁) (C i₂ r₂)) ∧
    μ (⋃ i, ⋃ r, C i r)ᶜ = 0 ∧
    (∀ i r, MapsTo f (C i r) (C i (cyclicNext (hp i) r))) ∧
    (∀ i r x y, y ∈ Wsloc x → (x ∈ C i r ↔ y ∈ C i r)) ∧
    ∀ i r, ∃ _ : IsProbabilityMeasure (μ[|C i r]), IsBernoulli (f^[p i]) (μ[|C i r])

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsPesinBernoulliDecomposition`. -/
lemma isPesinBernoulliDecomposition_def {M : Type*} [MeasurableSpace M] [StandardBorelSpace M]
    (f : M → M) (μ : Measure M) (Wsloc : M → Set M) :
    IsPesinBernoulliDecomposition f μ Wsloc =
      (∃ (Idx : Type) (_ : Countable Idx) (p : Idx → ℕ) (hp : ∀ i, 1 ≤ p i)
        (C : (i : Idx) → Fin (p i) → Set M),
        (∀ i r, MeasurableSet (C i r) ∧ 0 < μ (C i r)) ∧
        (∀ i₁ r₁ i₂ r₂, (⟨i₁, r₁⟩ : Sigma fun i ↦ Fin (p i)) ≠ ⟨i₂, r₂⟩ →
          Disjoint (C i₁ r₁) (C i₂ r₂)) ∧
        μ (⋃ i, ⋃ r, C i r)ᶜ = 0 ∧
        (∀ i r, MapsTo f (C i r) (C i (cyclicNext (hp i) r))) ∧
        (∀ i r x y, y ∈ Wsloc x → (x ∈ C i r ↔ y ∈ C i r)) ∧
        ∀ i r, ∃ _ : IsProbabilityMeasure (μ[|C i r]), IsBernoulli (f^[p i]) (μ[|C i r])) := rfl

@[grind =]
lemma isPesinBernoulliDecomposition_iff {M : Type*} [MeasurableSpace M] [StandardBorelSpace M]
    {f : M → M} {μ : Measure M} {Wsloc : M → Set M} :
    IsPesinBernoulliDecomposition f μ Wsloc ↔
      ∃ (Idx : Type) (_ : Countable Idx) (p : Idx → ℕ) (hp : ∀ i, 1 ≤ p i)
        (C : (i : Idx) → Fin (p i) → Set M),
        (∀ i r, MeasurableSet (C i r) ∧ 0 < μ (C i r)) ∧
        (∀ i₁ r₁ i₂ r₂, (⟨i₁, r₁⟩ : Sigma fun i ↦ Fin (p i)) ≠ ⟨i₂, r₂⟩ →
          Disjoint (C i₁ r₁) (C i₂ r₂)) ∧
        μ (⋃ i, ⋃ r, C i r)ᶜ = 0 ∧
        (∀ i r, MapsTo f (C i r) (C i (cyclicNext (hp i) r))) ∧
        (∀ i r x y, y ∈ Wsloc x → (x ∈ C i r ↔ y ∈ C i r)) ∧
        ∀ i r, ∃ _ : IsProbabilityMeasure (μ[|C i r]), IsBernoulli (f^[p i]) (μ[|C i r]) := Iff.rfl

/-- Every normalized Riemannian volume measure is absolutely continuous with respect to
`TauCeti.riemannianVolume I M`. -/
theorem IsNormalizedRiemannianVolume.absolutelyContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {μ : Measure M} (hμ : IsNormalizedRiemannianVolume I μ) :
    μ ≪ TauCeti.riemannianVolume I M := by
  obtain ⟨_, c, _, rfl⟩ := hμ
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

/-- **Total ergodicity collapses a Pesin cyclic Bernoulli spectral decomposition to `IsBernoulli`**
(under standard Lean axioms): if a probability-preserving transformation `(f, μ)` admits an
`IsPesinBernoulliDecomposition` and every positive iterate `(f^[n], μ)` (`n ≥ 1`) is ergodic, then
the decomposition has a single full-measure piece of period `1` and `(f, μ)` is Bernoulli. -/
theorem isBernoulli_of_isPesinBernoulliDecomposition_of_ergodic_iterate
    {M : Type*} [MeasurableSpace M] [StandardBorelSpace M]
    {f : M → M} {μ : Measure M} [IsProbabilityMeasure μ] {Wsloc : M → Set M}
    (hmp : MeasurePreserving f μ μ)
    (hdec : IsPesinBernoulliDecomposition f μ Wsloc)
    (herg : ∀ n : ℕ, 1 ≤ n → Ergodic (f^[n]) μ) :
    IsBernoulli f μ := by
  rcases hdec with ⟨Idx, _, p, hp, C, hCmeas, hDisj, hCover, hMaps, _, hBern⟩
  have hnonempty : Nonempty Idx := by
    by_contra hemp
    have : IsEmpty Idx := not_nonempty_iff.mp hemp
    simp at hCover
  obtain ⟨i₀⟩ := hnonempty
  let r₀ : Fin (p i₀) := ⟨0, hp i₀⟩
  have hA_meas : MeasurableSet (C i₀ r₀) := (hCmeas i₀ r₀).1
  have hA_pos : 0 < μ (C i₀ r₀) := (hCmeas i₀ r₀).2
  have hMaps_iter : ∀ (k : ℕ) (r : Fin (p i₀)),
      MapsTo (f^[k]) (C i₀ r) (C i₀ ((cyclicNext (hp i₀))^[k] r)) := by
    intro k
    induction k with
    | zero => intro r x hx; exact hx
    | succ k ih =>
      intro r x hx
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih (cyclicNext (hp i₀) r) (hMaps i₀ r hx)
  have hA_maps : MapsTo (f^[p i₀]) (C i₀ r₀) (C i₀ r₀) := by
    simpa [cyclicNext_iterate_self (hp i₀) r₀] using hMaps_iter (p i₀) r₀
  have hmp_k : MeasurePreserving (f^[p i₀]) μ μ := hmp.iterate (p i₀)
  have hA_pre_eq : (f^[p i₀]) ⁻¹' (C i₀ r₀) =ᵐ[μ] C i₀ r₀ := by
    have hsub : C i₀ r₀ ⊆ (f^[p i₀]) ⁻¹' (C i₀ r₀) := hA_maps
    have hmeas_eq : μ ((f^[p i₀]) ⁻¹' (C i₀ r₀)) = μ (C i₀ r₀) :=
      hmp_k.measure_preimage hA_meas.nullMeasurableSet
    refine (ae_subset.mpr ?_).antisymm (Eventually.of_forall hsub)
    have hdiff := measure_sdiff hsub hA_meas.nullMeasurableSet (measure_ne_top μ (C i₀ r₀))
    rw [hmeas_eq, tsub_self] at hdiff
    exact hdiff
  have h01 := (herg (p i₀) (hp i₀)).ae_empty_or_univ (s := C i₀ r₀)
    hA_meas.nullMeasurableSet hA_pre_eq
  have hA_univ : C i₀ r₀ =ᵐ[μ] Set.univ :=
    h01.resolve_left fun h0 ↦ hA_pos.ne' (by simpa using measure_congr h0)
  have hAc_zero : μ (C i₀ r₀)ᶜ = 0 := by simpa [ae_eq_univ] using hA_univ
  have hp_eq_one : p i₀ = 1 := by
    by_contra hne
    have hge2 : 2 ≤ p i₀ := by have := hp i₀; omega
    let r₁ : Fin (p i₀) := cyclicNext (hp i₀) r₀
    have hr_ne : r₁ ≠ r₀ := cyclicNext_ne_self hge2 r₀
    have hdisj01 : Disjoint (C i₀ r₁) (C i₀ r₀) := hDisj i₀ r₁ i₀ r₀ fun heq ↦
      hr_ne (eq_of_heq (Sigma.mk.inj heq).2)
    have hsub_c : C i₀ r₁ ⊆ (C i₀ r₀)ᶜ := hdisj01.subset_compl_right
    have hzero : μ (C i₀ r₁) = 0 := measure_mono_null hsub_c hAc_zero
    exact (hCmeas i₀ r₁).2.ne' hzero
  obtain ⟨_, hB_cond⟩ := hBern i₀ r₀
  have hμA_one : μ (C i₀ r₀) = 1 := by
    have := measure_congr hA_univ
    rwa [measure_univ] at this
  have hcond_eq : μ[|C i₀ r₀] = μ := by
    rw [ProbabilityTheory.cond, hμA_one, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem]
    exact ae_eq_univ.mp hA_univ
  have hiter_eq : f^[p i₀] = f := by rw [hp_eq_one, Function.iterate_one]
  simpa only [hiter_eq, hcond_eq] using hB_cond

/-- **Base-case witness (under standard Lean axioms) for `IsPesinBernoulliDecomposition`**: the
two-sided fair Bernoulli shift on `(ℤ → Bool, Measure.infinitePi ...)` admits a single-component,
period-`1` Pesin Bernoulli decomposition. -/
theorem isPesinBernoulliDecomposition_coordShift_bool :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
    IsPesinBernoulliDecomposition
      (coordShift (α := Bool) (· + (1 : ℤ)))
      (Measure.infinitePi fun _ : ℤ ↦ μ)
      (fun _ ↦ Set.univ) := by
  intro μ hprob
  set ν : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ μ
  have hcond : ν[|Set.univ] = ν := by
    rw [ProbabilityTheory.cond, Measure.restrict_univ, measure_univ, inv_one, one_smul]
  have hcover : (⋃ _ : PUnit, ⋃ _ : Fin 1, (Set.univ : Set (ℤ → Bool)))ᶜ = ∅ := by
    ext x
    simp
  refine ⟨PUnit, inferInstance, fun _ ↦ 1, fun _ ↦ le_rfl, fun _ _ ↦ Set.univ, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro _ _
    exact ⟨MeasurableSet.univ, by rw [measure_univ]; exact zero_lt_one⟩
  · intro i₁ r₁ i₂ r₂ hne
    exact False.elim
      (hne (Sigma.ext (Subsingleton.elim i₁ i₂) (heq_of_eq (Subsingleton.elim r₁ r₂))))
  · rw [hcover, measure_empty]
  · intro _ _ _ _; trivial
  · intro _ _ _ _ _; exact Iff.rfl
  · intro _ _
    rw [hcond, Function.iterate_one]
    exact ⟨inferInstance, isBernoulli_coordShift_add_one μ⟩

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) for
`pesin_ledrappier_qianZhu_endomorphism_spectralDecomposition`**: there exists a smooth conservative
local diffeomorphism `(v + ·)` on `(UnitAddTorus (Fin 2), volume)` satisfying
`volume ≪ TauCeti.riemannianVolume` and total ergodicity, yet failing
`PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic` and admitting no
`IsPesinBernoulliDecomposition` for any plaque family `Wsloc`. -/
theorem exists_totallyErgodic_not_pesinBernoulliDecomp_addLeft_unitAddTorus :
    ∃ v : UnitAddTorus (Fin 2),
      ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 2 (v + ·) ∧
      (∀ x : UnitAddTorus (Fin 2),
        Function.Bijective
          (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
            (v + ·) x)) ∧
      MeasurePreserving (v + ·) (volume : Measure (UnitAddTorus (Fin 2)))
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      (volume : Measure (UnitAddTorus (Fin 2))) ≪
        TauCeti.riemannianVolume (Manifold.unitTorusModel (Fin 2)) (UnitAddTorus (Fin 2)) ∧
      ¬ Dynamics.IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2)) (v + ·)
          (volume : Measure (UnitAddTorus (Fin 2))) ∧
      ¬ ∃ Wsloc, IsPesinBernoulliDecomposition (v + ·)
          (volume : Measure (UnitAddTorus (Fin 2))) Wsloc := by
  obtain ⟨v, hcd, hbij, hmp, hvol, herg, hnot_nuh, hnot_bern⟩ :=
    exists_totallyErgodic_not_isBernoulli_addLeft_unitAddTorus
  refine ⟨v, hcd, hbij, hmp, hvol.absolutelyContinuous, hnot_nuh, fun ⟨_, hdec⟩ ↦ hnot_bern ?_⟩
  exact isBernoulli_of_isPesinBernoulliDecomposition_of_ergodic_iterate hmp hdec herg

end PesinSpectralDecomposition

/-! ### 2. Canonical smooth endomorphism Pesin pillars (`megatheorem`) -/

/-- **Pesin's entropy formula for `C^{1+ε}` conservative regular endomorphisms on compact
boundaryless Riemannian surfaces** (D. Ruelle 1978, *Bol. Soc. Brasil. Mat.* **9**(1), 83–87
for the upper bound; P.-D. Liu 1998, *Nagoya Math. J.* **150**, 197–209, DOI:
`10.1017/s0027763000025113` for the `C²` case; M. Qian and S. Zhu 2002, *Trans. Amer. Math. Soc.*
**354**(4), 1453–1471, DOI: `10.1090/s0002-9947-01-02792-1` for the `C^{1+ε}` SRB case;
M. Qian, J.-S. Xie, and S. Zhu 2009, *Smooth Ergodic Theory for Endomorphisms*, Lecture Notes in
Math. **1978**, Springer-Verlag, Berlin, DOI: `10.1007/978-3-642-01954-8`, ISBN
`978-3-642-01953-1`): for any `C^{1+ε}` local diffeomorphism `f : M → M` preserving normalized
Riemannian volume `μ` on a compact boundaryless 2-dimensional `C²` Riemannian manifold `(M, I)`,
the Kolmogorov–Sinai entropy `kolmogorovSinaiEntropy f μ` equals
`ENNReal.ofReal (∫ x, max (surfacePosLyapunovSum I f x) 0 ∂μ)`. -/
megatheorem qianZhu_pesinEntropyFormula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [Manifold.IsChartBiLipschitz I M]
    {μ : Measure M} [IsProbabilityMeasure μ] (hμ : IsNormalizedRiemannianVolume I μ)
    {ε : ℝ} {f : M → M} (hf : Manifold.ContMDiffHolder I ε f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x))
    (hmp : MeasurePreserving f μ μ) :
    kolmogorovSinaiEntropy f μ =
      ENNReal.ofReal (∫ x, max (Dynamics.surfacePosLyapunovSum I f x) 0 ∂μ)

/-- **Pesin–Ledrappier–Qian–Zhu spectral decomposition and lamination theorem for `C^{1+ε}`
non-uniformly hyperbolic surface endomorphisms preserving an absolutely continuous measure**
(Ya. B. Pesin 1976, *Izv. Akad. Nauk SSSR Ser. Mat.* **40**(6), 1332–1379 / *Math. USSR-Izv.*
**10**(6), 1261–1305; Ya. B. Pesin 1977, *Russian Math. Surveys* **32**(4), 55–114, Theorems 7.2,
7.9, and 8.1, DOI: `10.1070/rm1977v032n04abeh001639`; F. Ledrappier 1984, *Publ. Math. IHÉS*
**59**, 163–188, Theorem 5.10, DOI: `10.1007/bf02698772`; F. Ledrappier and L.-S. Young 1985,
*Ann. of Math.* (2) **122**(3), 509–539, Theorem A, DOI: `10.2307/1971328`; M. Qian and S. Zhu
2002, *Trans. Amer. Math. Soc.* **354**(4), 1453–1471, DOI: `10.1090/s0002-9947-01-02792-1`;
L. Barreira and Ya. B. Pesin 2007, *Nonuniform Hyperbolicity*, Encyclopedia of Mathematics and its
Applications **115**, Cambridge Univ. Press, Theorems 9.2.1, 9.5.1, and 9.6.1, DOI:
`10.1017/cbo9781107326026`, ISBN `978-0-521-83258-8`; P.-D. Liu 2008, *Discrete Contin. Dyn. Syst.*
**21**, 367, DOI: `10.3934/dcds.2008.21.367`, and *Commun. Math. Phys.* **284**(2), 391–406;
M. Qian, J.-S. Xie, and S. Zhu 2009, *Smooth Ergodic Theory for Endomorphisms*, Lecture Notes in
Math. **1978**, Springer-Verlag, Berlin, DOI: `10.1007/978-3-642-01954-8`, ISBN
`978-3-642-01953-1`; P.-D. Liu and L. Shu 2011, *Nonlinearity* **24**(5), 1595–1611): for any
`C^{1+ε}` local diffeomorphism `f : M → M` on a compact boundaryless 2-dimensional `C²` Riemannian
manifold `(M, I)` preserving a non-uniformly hyperbolic probability measure
`μ ≪ TauCeti.riemannianVolume I M` (without assuming total ergodicity or exact volume
preservation), there exists a local Pesin stable plaque family `Wsloc : M → Set M` satisfying
`IsEndomorphismPesinLamination f μ Wsloc`, coupled to a Pesin countable ergodic–Bernoulli cyclic
spectral decomposition `IsPesinBernoulliDecomposition f μ Wsloc`, with closed path-connected
fibers, Borel-measurable graph, and `μ`-almost everywhere immersed `C¹` local stable arcs in
extended charts. -/
megatheorem pesin_ledrappier_qianZhu_endomorphism_spectralDecomposition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [Manifold.IsChartBiLipschitz I M]
    {μ : Measure M} [IsProbabilityMeasure μ] (hμ : μ ≪ TauCeti.riemannianVolume I M)
    {ε : ℝ} {f : M → M} (hf : Manifold.ContMDiffHolder I ε f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x))
    (hmp : MeasurePreserving f μ μ)
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ) :
    ∃ Wsloc : M → Set M,
      IsEndomorphismPesinLamination f μ Wsloc ∧
      IsPesinBernoulliDecomposition f μ Wsloc ∧
      (∀ z : M, IsClosed (Wsloc z) ∧ IsPathConnected (Wsloc z)) ∧
      MeasurableSet {p : M × M | p.2 ∈ Wsloc p.1} ∧
      (∀ᵐ x ∂μ, ∃ η : ℝ → E,
        ContDiff ℝ 1 η ∧ deriv η 0 ≠ 0 ∧ η 0 = extChartAt I x x ∧
        (∀ s ∈ Icc (-1 : ℝ) 1, η s ∈ (extChartAt I x).target) ∧
        ((extChartAt I x).symm ∘ η) '' Icc (-1) 1 ⊆ Wsloc x)

/-- **Pesin stable manifold and iterate-complete lamination theorem for `C^{1+ε}` conservative
non-uniformly hyperbolic surface endomorphisms** (corollary of
`pesin_ledrappier_qianZhu_endomorphism_spectralDecomposition` specialized to normalized Riemannian
volume `IsNormalizedRiemannianVolume I μ`): any `C^{1+ε}` local diffeomorphism `f : M → M`
preserving normalized Riemannian volume `μ` and satisfying
`PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic I f μ` on a compact boundaryless 2-dimensional
`C²` Riemannian manifold `(M, I)` admits a local Pesin stable plaque family `Wsloc : M → Set M`
satisfying `IsEndomorphismPesinLamination f μ Wsloc` (including `μ`-almost everywhere agreement
`pesinStableManifold f x = pathGlobalStable f Wsloc x`), closed path-connected fibers,
Borel-measurable graph, and `μ`-almost everywhere immersed `C¹` local stable arcs in extended
charts. -/
@[megatheorem_corollary]
theorem qianZhu_liu_endomorphismPesinLamination
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [Manifold.IsChartBiLipschitz I M]
    {μ : Measure M} [IsProbabilityMeasure μ] (hμ : IsNormalizedRiemannianVolume I μ)
    {ε : ℝ} {f : M → M} (hf : Manifold.ContMDiffHolder I ε f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x))
    (hmp : MeasurePreserving f μ μ)
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ) :
    ∃ Wsloc : M → Set M,
      IsEndomorphismPesinLamination f μ Wsloc ∧
      (∀ z : M, IsClosed (Wsloc z) ∧ IsPathConnected (Wsloc z)) ∧
      MeasurableSet {p : M × M | p.2 ∈ Wsloc p.1} ∧
      (∀ᵐ x ∂μ, ∃ η : ℝ → E,
        ContDiff ℝ 1 η ∧ deriv η 0 ≠ 0 ∧ η 0 = extChartAt I x x ∧
        (∀ s ∈ Icc (-1 : ℝ) 1, η s ∈ (extChartAt I x).target) ∧
        ((extChartAt I x).symm ∘ η) '' Icc (-1) 1 ⊆ Wsloc x) := by
  obtain ⟨Wsloc, hPesin, _, hclosed, hmeas, hae⟩ :=
    pesin_ledrappier_qianZhu_endomorphism_spectralDecomposition hdim hμ.absolutelyContinuous
      hf hlocal hmp hnuh
  exact ⟨Wsloc, hPesin, hclosed, hmeas, hae⟩

/-- **Ledrappier–Qian–Zhu Bernoulli theorem for `C^{1+ε}` conservative non-uniformly hyperbolic
surface endomorphisms** (corollary of `pesin_ledrappier_qianZhu_endomorphism_spectralDecomposition`
and `isBernoulli_of_isPesinBernoulliDecomposition_of_ergodic_iterate`): if `f : M → M` is a
`C^{1+ε}` local diffeomorphism preserving normalized Riemannian volume `μ` on a compact
boundaryless 2-dimensional `C²` Riemannian manifold `(M, I)`, is non-uniformly hyperbolic
(`PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic I f μ`), and every positive iterate
`(f^[n], μ)` (`n ≥ 1`) is ergodic, then `(f, μ)` is Bernoulli (`IsBernoulli f μ`, i.e., its
Rokhlin bilateral natural extension is measurably isomorphic to a two-sided Bernoulli shift). -/
@[megatheorem_corollary]
theorem ledrappier_qianZhu_endomorphism_isBernoulli
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [Manifold.IsChartBiLipschitz I M]
    {μ : Measure M} [IsProbabilityMeasure μ] (hμ : IsNormalizedRiemannianVolume I μ)
    {ε : ℝ} {f : M → M} (hf : Manifold.ContMDiffHolder I ε f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x))
    (hmp : MeasurePreserving f μ μ)
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ)
    (herg : ∀ n : ℕ, 1 ≤ n → Ergodic (f^[n]) μ) :
    IsBernoulli f μ := by
  obtain ⟨_, _, hdec, _, _, _⟩ :=
    pesin_ledrappier_qianZhu_endomorphism_spectralDecomposition hdim hμ.absolutelyContinuous
      hf hlocal hmp hnuh
  exact isBernoulli_of_isPesinBernoulliDecomposition_of_ergodic_iterate hmp hdec herg

/-! ### 3. `C²`, closed-surface Theorem D, and `UnitAddTorus (Fin 2)` corollaries -/

section SurfaceCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [Manifold.IsChartBiLipschitz I M]
  {μ : Measure M} [IsProbabilityMeasure μ]

/-- `C²` specialization of `qianZhu_pesinEntropyFormula`. -/
@[megatheorem_corollary]
theorem qianZhu_pesinEntropyFormula_c2 (hdim : Module.finrank ℝ E = 2)
    (hμ : IsNormalizedRiemannianVolume I μ) {f : M → M} (hf : ContMDiff I I 2 f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x)) (hmp : MeasurePreserving f μ μ) :
    kolmogorovSinaiEntropy f μ =
      ENNReal.ofReal (∫ x, max (Dynamics.surfacePosLyapunovSum I f x) 0 ∂μ) :=
  qianZhu_pesinEntropyFormula hdim hμ (Manifold.contMDiffHolder_one_of_contMDiff_two hf)
    hlocal hmp

/-- `C²` specialization of `qianZhu_liu_endomorphismPesinLamination`. -/
@[megatheorem_corollary]
theorem qianZhu_liu_endomorphismPesinLamination_c2 (hdim : Module.finrank ℝ E = 2)
    (hμ : IsNormalizedRiemannianVolume I μ) {f : M → M} (hf : ContMDiff I I 2 f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x)) (hmp : MeasurePreserving f μ μ)
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ) :
    ∃ Wsloc : M → Set M,
      IsEndomorphismPesinLamination f μ Wsloc ∧
      (∀ z : M, IsClosed (Wsloc z) ∧ IsPathConnected (Wsloc z)) ∧
      MeasurableSet {p : M × M | p.2 ∈ Wsloc p.1} ∧
      (∀ᵐ x ∂μ, ∃ η : ℝ → E,
        ContDiff ℝ 1 η ∧ deriv η 0 ≠ 0 ∧ η 0 = extChartAt I x x ∧
        (∀ s ∈ Icc (-1 : ℝ) 1, η s ∈ (extChartAt I x).target) ∧
        ((extChartAt I x).symm ∘ η) '' Icc (-1) 1 ⊆ Wsloc x) :=
  qianZhu_liu_endomorphismPesinLamination hdim hμ
    (Manifold.contMDiffHolder_one_of_contMDiff_two hf) hlocal hmp hnuh

/-- `C²` specialization of `ledrappier_qianZhu_endomorphism_isBernoulli`. -/
@[megatheorem_corollary]
theorem ledrappier_qianZhu_endomorphism_isBernoulli_c2 (hdim : Module.finrank ℝ E = 2)
    (hμ : IsNormalizedRiemannianVolume I μ) {f : M → M} (hf : ContMDiff I I 2 f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x)) (hmp : MeasurePreserving f μ μ)
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ)
    (herg : ∀ n : ℕ, 1 ≤ n → Ergodic (f^[n]) μ) :
    IsBernoulli f μ :=
  ledrappier_qianZhu_endomorphism_isBernoulli hdim hμ
    (Manifold.contMDiffHolder_one_of_contMDiff_two hf) hlocal hmp hnuh herg

/-- **Unconditional closed-surface Theorem D (single-map ergodicity, `C^{1+ε}` regularity)**: if
`f : M → M` is a topologically transitive `C^{1+ε}` local diffeomorphism preserving normalized
Riemannian volume `μ` on a compact boundaryless 2-dimensional `C²` Riemannian manifold `(M, I)`, is
non-uniformly hyperbolic, and its intrinsic Pesin stable manifolds
`PaperLib.Dynamics.pesinStableManifold` have diameter `> δ` (`δ > 0`) `μ`-almost everywhere, then
`(f, μ)` is ergodic. -/
@[megatheorem_corollary]
theorem ergodic_surface_of_diam_pesinStableManifold_gt (hdim : Module.finrank ℝ E = 2)
    (hμ : IsNormalizedRiemannianVolume I μ) {ε : ℝ} {f : M → M}
    (hf : Manifold.ContMDiffHolder I ε f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x))
    (hmp : MeasurePreserving f μ μ) (htrans : _root_.Dynamics.IsTopologicallyTransitive f)
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ) {δ : ℝ} (hδ : 0 < δ)
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (Dynamics.pesinStableManifold f x)) :
    Ergodic f μ := by
  have : IsUnifLocDoublingMeasure μ := hμ.isUnifLocDoublingMeasure
  have : Measure.IsOpenPosMeasure μ := hμ.isOpenPosMeasure
  obtain ⟨Wsloc, hPesin, _, _, _⟩ :=
    qianZhu_liu_endomorphismPesinLamination hdim hμ hf hlocal hmp hnuh
  exact ergodic_of_endomorphismPesinLamination hf.2.1.continuous hmp htrans hPesin hδ hLarge

/-- **Unconditional closed-surface Theorem D (single-map ergodicity, `C²` regularity)**. -/
@[megatheorem_corollary]
theorem ergodic_surface_c2_of_diam_pesinStableManifold_gt (hdim : Module.finrank ℝ E = 2)
    (hμ : IsNormalizedRiemannianVolume I μ) {f : M → M} (hf : ContMDiff I I 2 f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x))
    (hmp : MeasurePreserving f μ μ) (htrans : _root_.Dynamics.IsTopologicallyTransitive f)
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ) {δ : ℝ} (hδ : 0 < δ)
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (Dynamics.pesinStableManifold f x)) :
    Ergodic f μ :=
  ergodic_surface_of_diam_pesinStableManifold_gt hdim hμ
    (Manifold.contMDiffHolder_one_of_contMDiff_two hf) hlocal hmp htrans hnuh hδ hLarge

/-- **Unconditional closed-surface Theorem D (all-iterates ergodicity and Bernoulli property,
`C^{1+ε}` regularity)**: if `f : M → M` is a `C^{1+ε}` local diffeomorphism preserving normalized
Riemannian volume `μ` on a compact boundaryless 2-dimensional `C²` Riemannian manifold `(M, I)`,
all positive iterates `f^[n]` (`n ≥ 1`) are topologically transitive, `f` is non-uniformly
hyperbolic, and `Metric.diam (PaperLib.Dynamics.pesinStableManifold f x) > δ` (`δ > 0`)
`μ`-almost everywhere, then every positive iterate `(f^[n], μ)` (`n ≥ 1`) is ergodic and `(f, μ)`
is Bernoulli. -/
@[megatheorem_corollary]
theorem ergodic_and_isBernoulli_surface_of_diam_pesinStableManifold_gt
    (hdim : Module.finrank ℝ E = 2) (hμ : IsNormalizedRiemannianVolume I μ) {ε : ℝ} {f : M → M}
    (hf : Manifold.ContMDiffHolder I ε f)
    (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x))
    (hmp : MeasurePreserving f μ μ)
    (htrans : ∀ n : ℕ, 1 ≤ n → _root_.Dynamics.IsTopologicallyTransitive (f^[n]))
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ) {δ : ℝ} (hδ : 0 < δ)
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (Dynamics.pesinStableManifold f x)) :
    (∀ n : ℕ, 1 ≤ n → Ergodic (f^[n]) μ) ∧ IsBernoulli f μ := by
  have : IsUnifLocDoublingMeasure μ := hμ.isUnifLocDoublingMeasure
  have : Measure.IsOpenPosMeasure μ := hμ.isOpenPosMeasure
  obtain ⟨Wsloc, hPesin, _, _, _⟩ :=
    qianZhu_liu_endomorphismPesinLamination hdim hμ hf hlocal hmp hnuh
  have herg : ∀ n : ℕ, 1 ≤ n → Ergodic (f^[n]) μ :=
    ergodic_iterate_of_endomorphismPesinLamination hf.2.1.continuous hmp htrans hPesin hδ hLarge
  exact ⟨herg, ledrappier_qianZhu_endomorphism_isBernoulli hdim hμ hf hlocal hmp hnuh herg⟩

/-- **Unconditional closed-surface Theorem D (all-iterates ergodicity and Bernoulli property, `C²`
regularity)**. -/
@[megatheorem_corollary]
theorem ergodic_and_isBernoulli_surface_c2_of_diam_pesinStableManifold_gt
    (hdim : Module.finrank ℝ E = 2) (hμ : IsNormalizedRiemannianVolume I μ) {f : M → M}
    (hf : ContMDiff I I 2 f) (hlocal : ∀ x : M, Function.Bijective (mfderiv I I f x))
    (hmp : MeasurePreserving f μ μ)
    (htrans : ∀ n : ℕ, 1 ≤ n → _root_.Dynamics.IsTopologicallyTransitive (f^[n]))
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I f μ) {δ : ℝ} (hδ : 0 < δ)
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (Dynamics.pesinStableManifold f x)) :
    (∀ n : ℕ, 1 ≤ n → Ergodic (f^[n]) μ) ∧ IsBernoulli f μ :=
  ergodic_and_isBernoulli_surface_of_diam_pesinStableManifold_gt hdim hμ
    (Manifold.contMDiffHolder_one_of_contMDiff_two hf) hlocal hmp htrans hnuh hδ hLarge

end SurfaceCorollaries

section UnitAddTorusCorollaries

private lemma finrank_fin_two_arrow_real : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
  simp

private lemma extChartAt_symm_eq_torusMk_unitAddTorus (x : UnitAddTorus (Fin 2))
    {w : Fin 2 → ℝ} (hw : w ∈ (extChartAt (Manifold.unitTorusModel (Fin 2)) x).target) :
    (extChartAt (Manifold.unitTorusModel (Fin 2)) x).symm w = UnitAddTorus.torusMk w := by
  let I₀ := Manifold.unitTorusModel (Fin 2)
  have hy_src : (extChartAt I₀ x).symm w ∈ (extChartAt I₀ x).source :=
    (extChartAt I₀ x).map_target hw
  rw [extChartAt_source] at hy_src
  have hw_eq : extChartAt I₀ x ((extChartAt I₀ x).symm w) = w := (extChartAt I₀ x).right_inv hw
  ext i
  have hyi : (extChartAt I₀ x).symm w i ∈ (chartAt ℝ (x i)).source := hy_src i trivial
  have hcoe := AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ (x i)) hyi
  change (extChartAt I₀ x).symm w i = (w i : AddCircle (1 : ℝ))
  exact hcoe.symm.trans (congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) (congrFun hw_eq i))

/-- Pesin's entropy formula on `(UnitAddTorus (Fin 2), volume)` for `C^{1+ε}` conservative local
diffeomorphisms. -/
@[megatheorem_corollary]
theorem qianZhu_pesinEntropyFormula_unitAddTorus {ε : ℝ}
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : Manifold.ContMDiffHolder (Manifold.unitTorusModel (Fin 2)) ε f)
    (hlocal : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x))
    (hmp : MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2)))) :
    kolmogorovSinaiEntropy f (volume : Measure (UnitAddTorus (Fin 2))) =
      ENNReal.ofReal
        (∫ x,
          max (Dynamics.surfacePosLyapunovSum (Manifold.unitTorusModel (Fin 2)) f x) 0
          ∂(volume : Measure (UnitAddTorus (Fin 2)))) :=
  qianZhu_pesinEntropyFormula finrank_fin_two_arrow_real
    (isNormalizedRiemannianVolume_volume_unitAddTorus (Fin 2)) hf hlocal hmp

/-- Pesin's entropy formula on `(UnitAddTorus (Fin 2), volume)` for `C²` conservative local
diffeomorphisms. -/
@[megatheorem_corollary]
theorem qianZhu_pesinEntropyFormula_unitAddTorus_c2
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 2 f)
    (hlocal : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x))
    (hmp : MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2)))) :
    kolmogorovSinaiEntropy f (volume : Measure (UnitAddTorus (Fin 2))) =
      ENNReal.ofReal
        (∫ x,
          max (Dynamics.surfacePosLyapunovSum (Manifold.unitTorusModel (Fin 2)) f x) 0
          ∂(volume : Measure (UnitAddTorus (Fin 2)))) :=
  qianZhu_pesinEntropyFormula_unitAddTorus (Manifold.contMDiffHolder_one_of_contMDiff_two hf)
    hlocal hmp

/-- Pesin stable lamination and Euclidean-lifted `C¹` local stable curves on
`(UnitAddTorus (Fin 2), volume)` for `C^{1+ε}` conservative non-uniformly hyperbolic local
diffeomorphisms. -/
@[megatheorem_corollary]
theorem qianZhu_liu_endomorphismPesinLamination_unitAddTorus {ε : ℝ}
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : Manifold.ContMDiffHolder (Manifold.unitTorusModel (Fin 2)) ε f)
    (hlocal : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x))
    (hmp : MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))))
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2)) f
      (volume : Measure (UnitAddTorus (Fin 2)))) :
    ∃ Wsloc : UnitAddTorus (Fin 2) → Set (UnitAddTorus (Fin 2)),
      IsEndomorphismPesinLamination f (volume : Measure (UnitAddTorus (Fin 2))) Wsloc ∧
      (∀ z : UnitAddTorus (Fin 2), IsClosed (Wsloc z) ∧ IsPathConnected (Wsloc z)) ∧
      MeasurableSet {p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) | p.2 ∈ Wsloc p.1} ∧
      (∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))),
        ∃ η : ℝ → (Fin 2 → ℝ), ContDiff ℝ 1 η ∧ deriv η 0 ≠ 0 ∧
          UnitAddTorus.torusMk (η 0) = x ∧
          (UnitAddTorus.torusMk ∘ η) '' Icc (-1) 1 ⊆ Wsloc x) := by
  obtain ⟨Wsloc, hPesin, hclosed_conn, hmeas, hae⟩ :=
    qianZhu_liu_endomorphismPesinLamination finrank_fin_two_arrow_real
      (isNormalizedRiemannianVolume_volume_unitAddTorus (Fin 2)) hf hlocal hmp hnuh
  refine ⟨Wsloc, hPesin, hclosed_conn, hmeas, ?_⟩
  filter_upwards [hae] with x ⟨η, hη, hne, hη0, htgt, hsub⟩
  refine ⟨η, hη, hne, ?_, ?_⟩
  · have h0_tgt : η 0 ∈ (extChartAt (Manifold.unitTorusModel (Fin 2)) x).target :=
      htgt 0 ⟨by norm_num, by norm_num⟩
    rw [← extChartAt_symm_eq_torusMk_unitAddTorus x h0_tgt, hη0]
    exact (extChartAt (Manifold.unitTorusModel (Fin 2)) x).left_inv (mem_extChartAt_source x)
  · rintro _ ⟨s, hs, rfl⟩
    have hsymm := extChartAt_symm_eq_torusMk_unitAddTorus x (htgt s hs)
    exact hsub ⟨s, hs, hsymm⟩

/-- Ledrappier–Qian–Zhu Bernoulli theorem on `(UnitAddTorus (Fin 2), volume)`. -/
@[megatheorem_corollary]
theorem ledrappier_qianZhu_endomorphism_isBernoulli_unitAddTorus {ε : ℝ}
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : Manifold.ContMDiffHolder (Manifold.unitTorusModel (Fin 2)) ε f)
    (hlocal : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x))
    (hmp : MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))))
    (hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2)) f
      (volume : Measure (UnitAddTorus (Fin 2))))
    (herg : ∀ n : ℕ, 1 ≤ n → Ergodic (f^[n]) (volume : Measure (UnitAddTorus (Fin 2)))) :
    IsBernoulli f (volume : Measure (UnitAddTorus (Fin 2))) :=
  ledrappier_qianZhu_endomorphism_isBernoulli finrank_fin_two_arrow_real
    (isNormalizedRiemannianVolume_volume_unitAddTorus (Fin 2)) hf hlocal hmp hnuh herg

end UnitAddTorusCorollaries

/-! ### 4. Positive conservative non-invertible Anosov witness on `UnitAddTorus (Fin 2)` (under
standard Lean axioms) -/

section DegreeThreeAnosovWitness

open Matrix

private def degThreeAnosovMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![4, 1], ![1, 1]]

private noncomputable def degThreeAnosovMatrixReal : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![4, 1], ![1, 1]]

private noncomputable def degThreeAnosovMatrixInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 3, -1 / 3], ![-1 / 3, 4 / 3]]

private lemma degThreeAnosovMatrix_det : degThreeAnosovMatrix.det = 3 := by
  rw [degThreeAnosovMatrix, Matrix.det_fin_two]
  decide

private lemma degThreeAnosovMatrix_transpose :
    degThreeAnosovMatrixᵀ = degThreeAnosovMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma degThreeAnosovMatrixReal_transpose :
    degThreeAnosovMatrixRealᵀ = degThreeAnosovMatrixReal := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma degThreeAnosovMatrix_map_real :
    degThreeAnosovMatrix.map (Int.castRingHom ℝ) = degThreeAnosovMatrixReal := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degThreeAnosovMatrix, degThreeAnosovMatrixReal]

private lemma degThreeAnosovMatrixReal_mulVec (v : Fin 2 → ℝ) :
    degThreeAnosovMatrixReal *ᵥ v = ![4 * v 0 + v 1, v 0 + v 1] := by
  ext i
  fin_cases i <;>
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [degThreeAnosovMatrixReal]

private lemma degThreeAnosovMatrixInv_mul :
    degThreeAnosovMatrixInv * degThreeAnosovMatrixReal = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      simp [degThreeAnosovMatrixInv, degThreeAnosovMatrixReal]; norm_num

private lemma degThreeAnosovMatrixReal_mul_inv :
    degThreeAnosovMatrixReal * degThreeAnosovMatrixInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      simp [degThreeAnosovMatrixInv, degThreeAnosovMatrixReal]; norm_num

private noncomputable def degThreeLamPos : ℝ := (5 + Real.sqrt 13) / 2

private noncomputable def degThreeLamNeg : ℝ := (5 - Real.sqrt 13) / 2

private noncomputable def degThreeVecPos : Fin 2 → ℝ := ![degThreeLamPos - 1, 1]

private noncomputable def degThreeVecNeg : Fin 2 → ℝ := ![degThreeLamNeg - 1, 1]

private lemma sqrt_13_gt_three : 3 < Real.sqrt 13 := by
  have hlt : Real.sqrt (3 ^ 2) < Real.sqrt 13 :=
    Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  rwa [Real.sqrt_sq (by norm_num)] at hlt

private lemma sqrt_13_lt_four : Real.sqrt 13 < 4 :=
  (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)).mpr (by norm_num)

private lemma degThreeLamPos_gt_one : 1 < degThreeLamPos := by
  have h := sqrt_13_gt_three
  dsimp [degThreeLamPos]
  linarith

private lemma degThreeLamNeg_pos : 0 < degThreeLamNeg := by
  have h := sqrt_13_lt_four
  dsimp [degThreeLamNeg]
  linarith

private lemma degThreeLamNeg_lt_one : degThreeLamNeg < 1 := by
  have h := sqrt_13_gt_three
  dsimp [degThreeLamNeg]
  linarith

private lemma degThreeLamPos_sq : degThreeLamPos ^ 2 = 5 * degThreeLamPos - 3 := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  calc degThreeLamPos ^ 2 = (25 + 10 * Real.sqrt 13 + Real.sqrt 13 ^ 2) / 4 := by
        dsimp [degThreeLamPos]; ring
    _ = 5 * degThreeLamPos - 3 := by dsimp [degThreeLamPos]; rw [hsq]; ring

private lemma degThreeLamNeg_sq : degThreeLamNeg ^ 2 = 5 * degThreeLamNeg - 3 := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  calc degThreeLamNeg ^ 2 = (25 - 10 * Real.sqrt 13 + Real.sqrt 13 ^ 2) / 4 := by
        dsimp [degThreeLamNeg]; ring
    _ = 5 * degThreeLamNeg - 3 := by dsimp [degThreeLamNeg]; rw [hsq]; ring

private lemma degThreeAnosovMatrixReal_mulVec_vecPos :
    degThreeAnosovMatrixReal *ᵥ degThreeVecPos = degThreeLamPos • degThreeVecPos := by
  rw [degThreeAnosovMatrixReal_mulVec]
  ext i
  fin_cases i
  · change 4 * (degThreeLamPos - 1) + 1 = degThreeLamPos * (degThreeLamPos - 1)
    linear_combination -degThreeLamPos_sq
  · change (degThreeLamPos - 1) + 1 = degThreeLamPos * 1
    ring

private lemma degThreeAnosovMatrixReal_mulVec_vecNeg :
    degThreeAnosovMatrixReal *ᵥ degThreeVecNeg = degThreeLamNeg • degThreeVecNeg := by
  rw [degThreeAnosovMatrixReal_mulVec]
  ext i
  fin_cases i
  · change 4 * (degThreeLamNeg - 1) + 1 = degThreeLamNeg * (degThreeLamNeg - 1)
    linear_combination -degThreeLamNeg_sq
  · change (degThreeLamNeg - 1) + 1 = degThreeLamNeg * 1
    ring

private lemma degThreeAnosovMatrixReal_pow_mulVec (lam : ℝ) (v : Fin 2 → ℝ)
    (hv : degThreeAnosovMatrixReal *ᵥ v = lam • v) (n : ℕ) :
    (degThreeAnosovMatrixReal ^ n) *ᵥ v = (lam ^ n) • v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]

private lemma contMDiff_matrixEndomorphism {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ)
    (n : ℕ∞ω) :
    ContMDiff (Manifold.unitTorusModel ι) (Manifold.unitTorusModel ι) n
      (UnitAddTorus.matrixEndomorphism A) :=
  contMDiff_pi_iff.2 fun i ↦ by
    have hfun : (fun x : UnitAddTorus ι ↦ UnitAddTorus.matrixEndomorphism A x i) =
        fun x : UnitAddTorus ι ↦ ∑ j : ι, A i j • x j :=
      funext fun x ↦ UnitAddTorus.matrixEndomorphism_apply A x i
    rw [hfun]
    exact ContMDiff.sum fun j _ ↦ (TauCeti.contMDiff_zsmul (I := 𝓘(ℝ)) _).comp contMDiff_apply

private lemma hasMFDerivAt_matrixEndomorphism {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (x : UnitAddTorus ι) :
    HasMFDerivAt (Manifold.unitTorusModel ι) (Manifold.unitTorusModel ι)
      (UnitAddTorus.matrixEndomorphism A) x
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (A.map (Int.castRingHom ℝ)))) := by
  set L : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map (Int.castRingHom ℝ)))
  obtain ⟨t, rfl⟩ : ∃ t : ι → ℝ, (fun i ↦ (t i : UnitAddCircle)) = x :=
    TauCeti.UnitAddTorus.surjective_coe x
  have hcomp : HasMFDerivAt 𝓘(ℝ, ι → ℝ) (Manifold.unitTorusModel ι)
      ((UnitAddTorus.matrixEndomorphism A : UnitAddTorus ι → UnitAddTorus ι) ∘
        fun s : ι → ℝ ↦ fun i ↦ (s i : UnitAddCircle)) t L := by
    have hfun :
        ((UnitAddTorus.matrixEndomorphism A : UnitAddTorus ι → UnitAddTorus ι) ∘
            fun s : ι → ℝ ↦ fun i ↦ (s i : UnitAddCircle)) =
          (fun s : ι → ℝ ↦ fun i ↦ (s i : UnitAddCircle)) ∘ L := by
      funext s
      rw [Function.comp_apply, Function.comp_apply, UnitAddTorus.matrixEndomorphism_coe]
      have hLs : L s = A.map (Int.castRingHom ℝ) *ᵥ s :=
        Matrix.toLin'_apply (A.map (Int.castRingHom ℝ)) s
      rw [hLs]
    rw [hfun]
    exact ((AddCircle.hasMFDerivAt_coe_pi 1 (L t)).comp t L.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp L)
  have hd : MDifferentiableAt (Manifold.unitTorusModel ι) (Manifold.unitTorusModel ι)
      (UnitAddTorus.matrixEndomorphism A) (fun i ↦ (t i : UnitAddCircle)) :=
    (contMDiff_matrixEndomorphism A 1).mdifferentiable one_ne_zero _
  have h := mfderiv_comp t hd (AddCircle.hasMFDerivAt_coe_pi 1 t).mdifferentiableAt
  rw [hcomp.mfderiv, (AddCircle.hasMFDerivAt_coe_pi 1 t).mfderiv] at h
  have h' : mfderiv (Manifold.unitTorusModel ι) (Manifold.unitTorusModel ι)
      (UnitAddTorus.matrixEndomorphism A) (fun i ↦ (t i : UnitAddCircle)) = L := by
    rw [h]
    exact (ContinuousLinearMap.comp_id _).symm
  exact hd.hasMFDerivAt.congr_mfderiv h'

private lemma matrixEndomorphism_degThree_not_injective :
    ¬ Function.Injective
      (UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix :
        UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) := by
  intro hinj
  let x₀ : UnitAddTorus (Fin 2) := UnitAddTorus.torusMk ![1 / 3, -1 / 3]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [UnitAddTorus.torusMk_eq_zero_iff] at h0
    obtain ⟨z, hz⟩ := h0
    have hz0 : (1 / 3 : ℝ) = (z 0 : ℝ) := congrFun hz 0
    have hmul : (3 * z 0 : ℤ) = 1 := by
      exact_mod_cast (by push_cast; linarith : ((3 * z 0 : ℤ) : ℝ) = 1)
    omega
  have hx₀_map : UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix x₀ = 0 := by
    have hcoe :
        UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix x₀ =
          UnitAddTorus.torusMk (degThreeAnosovMatrixReal *ᵥ ![1 / 3, -1 / 3]) := by
      change UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix
          (fun j ↦ ((![1 / 3, -1 / 3] : Fin 2 → ℝ) j : UnitAddCircle)) =
        fun i ↦ ((degThreeAnosovMatrixReal *ᵥ ![1 / 3, -1 / 3]) i : UnitAddCircle)
      rw [UnitAddTorus.matrixEndomorphism_coe, degThreeAnosovMatrix_map_real]
    have hvec : degThreeAnosovMatrixReal *ᵥ ![1 / 3, -1 / 3] =
        fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ) := by
      rw [degThreeAnosovMatrixReal_mulVec]
      ext i
      fin_cases i <;> simp <;> norm_num
    rw [hcoe, hvec, UnitAddTorus.torusMk_intCast]
  exact hx₀_ne (hinj (hx₀_map.trans (map_zero _).symm))

private lemma tendsto_log_norm_mfderiv_degThree_of_eig (x : UnitAddTorus (Fin 2))
    {lam : ℝ} (hlam : 0 < lam) {vVec : Fin 2 → ℝ} (hv_ne : vVec ≠ 0)
    (hv_eig : degThreeAnosovMatrixReal *ᵥ vVec = lam • vVec) :
    let v : TangentSpace (Manifold.unitTorusModel (Fin 2)) x := vVec
    v ≠ 0 ∧
    (∀ᶠ n : ℕ in atTop,
      (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
        ((UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix)^[n]) x) v ≠ 0) ∧
    Tendsto
      (fun n : ℕ ↦ Real.log
        ‖(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          ((UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix)^[n]) x) v‖ / (n : ℝ))
      atTop (𝓝 (Real.log lam)) := by
  let I₀ := Manifold.unitTorusModel (Fin 2)
  let f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) :=
    UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix
  let v : TangentSpace I₀ x := vVec
  have hsum_pos : 0 < ∑ i : Fin 2, (vVec i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (vVec j))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_iff.mpr hi₀⟩
  let c₀ : ℝ := Real.sqrt (∑ i : Fin 2, (vVec i) ^ 2)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr hsum_pos
  have hval (n : ℕ) (i : Fin 2) : ((mfderiv I₀ I₀ (f^[n]) x) v) i = lam ^ n * vVec i := by
    rw [show f^[n] = UnitAddTorus.matrixEndomorphism (degThreeAnosovMatrix ^ n) from
        UnitAddTorus.matrixEndomorphism_iterate degThreeAnosovMatrix n,
      (hasMFDerivAt_matrixEndomorphism (degThreeAnosovMatrix ^ n) x).mfderiv]
    change (Matrix.toLin' ((degThreeAnosovMatrix ^ n).map (Int.castRingHom ℝ)) vVec) i =
      lam ^ n * vVec i
    rw [Matrix.map_pow, degThreeAnosovMatrix_map_real, Matrix.toLin'_apply,
      degThreeAnosovMatrixReal_pow_mulVec lam vVec hv_eig n]
    rfl
  have hnorm (n : ℕ) : ‖(mfderiv I₀ I₀ (f^[n]) x) v‖ = lam ^ n * c₀ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hlam.le n) hc₀_pos.le)).mp ?_
    rw [Manifold.norm_unitAddTorus_tangentSpace_sq]
    have hsum : ∑ i : Fin 2, (((mfderiv I₀ I₀ (f^[n]) x) v) i) ^ 2 =
        (lam ^ n) ^ 2 * ∑ i : Fin 2, (vVec i) ^ 2 := by
      simp_rw [hval n, mul_pow, ← Finset.mul_sum]
    rw [hsum, mul_pow, Real.sq_sqrt hsum_pos.le]
  have hne_all (n : ℕ) : (mfderiv I₀ I₀ (f^[n]) x) v ≠ 0 := by
    intro h0
    have hn0 := hnorm n
    rw [h0, norm_zero] at hn0
    exact (mul_pos (pow_pos hlam n) hc₀_pos).ne' hn0.symm
  refine ⟨hv_ne, Eventually.of_forall hne_all, ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ Real.log lam + Real.log c₀ / (n : ℝ)) atTop
      (𝓝 (Real.log lam)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ Real.log c₀ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using (tendsto_const_nhds (x := Real.log lam)).add hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hnorm n, Real.log_mul (pow_ne_zero n hlam.ne') hc₀_pos.ne', Real.log_pow, add_div,
    mul_div_cancel_left₀ _ hn_ne]

private lemma degThreeAnosovMatrix_pow_mulVec_injective {k : Fin 2 → ℤ} (hk : k ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective fun m : ℕ ↦ (degThreeAnosovMatrix ^ (n * m)) *ᵥ k := by
  let kℝ : Fin 2 → ℝ := fun i ↦ (k i : ℝ)
  have hcast (r : ℕ) :
      (fun i : Fin 2 ↦ (((degThreeAnosovMatrix ^ r) *ᵥ k) i : ℝ)) =
        (degThreeAnosovMatrixReal ^ r) *ᵥ kℝ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : (((degThreeAnosovMatrix ^ r) i j : ℤ) : ℝ) = (degThreeAnosovMatrixReal ^ r) i j :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j)
        (by rw [Matrix.map_pow, degThreeAnosovMatrix_map_real] :
          (degThreeAnosovMatrix ^ r).map (Int.castRingHom ℝ) = degThreeAnosovMatrixReal ^ r)
    rw [hij]
  have hdot (lam : ℝ) (v : Fin 2 → ℝ) (hv_eig : degThreeAnosovMatrixReal *ᵥ v = lam • v)
      (r : ℕ) :
      v ⬝ᵥ ((degThreeAnosovMatrixReal ^ r) *ᵥ kℝ) = lam ^ r * (kℝ ⬝ᵥ v) := by
    have htr : (degThreeAnosovMatrixReal ^ r)ᵀ = degThreeAnosovMatrixReal ^ r := by
      rw [Matrix.transpose_pow, degThreeAnosovMatrixReal_transpose]
    calc v ⬝ᵥ ((degThreeAnosovMatrixReal ^ r) *ᵥ kℝ)
        = kℝ ⬝ᵥ ((degThreeAnosovMatrixReal ^ r)ᵀ *ᵥ v) :=
            (Matrix.dotProduct_transpose_mulVec (degThreeAnosovMatrixReal ^ r) kℝ v).symm
      _ = kℝ ⬝ᵥ ((degThreeAnosovMatrixReal ^ r) *ᵥ v) := by rw [htr]
      _ = kℝ ⬝ᵥ ((lam ^ r) • v) := by
            rw [degThreeAnosovMatrixReal_pow_mulVec lam v hv_eig r]
      _ = lam ^ r * (kℝ ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]
  have hnonorth : kℝ ⬝ᵥ degThreeVecPos ≠ 0 ∨ kℝ ⬝ᵥ degThreeVecNeg ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hp, hn0⟩
    rw [dotProduct, Fin.sum_univ_two] at hp hn0
    have hdiff : kℝ 0 * (degThreeLamPos - degThreeLamNeg) = 0 := by
      have hp' : kℝ 0 * (degThreeLamPos - 1) + kℝ 1 * 1 = 0 := hp
      have hn' : kℝ 0 * (degThreeLamNeg - 1) + kℝ 1 * 1 = 0 := hn0
      linarith
    have hlam_diff : degThreeLamPos - degThreeLamNeg ≠ 0 := by
      have hpos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
      have hsub : degThreeLamPos - degThreeLamNeg = Real.sqrt 13 := by
        dsimp [degThreeLamPos, degThreeLamNeg]; ring
      linarith
    have hk0 : kℝ 0 = 0 := (mul_eq_zero.mp hdiff).resolve_right hlam_diff
    have hk1 : kℝ 1 = 0 := by
      have hp' : kℝ 0 * (degThreeLamPos - 1) + kℝ 1 * 1 = 0 := hp
      rw [hk0, zero_mul, zero_add, mul_one] at hp'
      exact hp'
    apply hk
    ext i
    fin_cases i
    · exact Int.cast_eq_zero.mp hk0
    · exact Int.cast_eq_zero.mp hk1
  have hlt_contra {a b : ℕ} (hab : a < b)
      (h : (degThreeAnosovMatrix ^ (n * a)) *ᵥ k = (degThreeAnosovMatrix ^ (n * b)) *ᵥ k) :
      False := by
    have hreal : (degThreeAnosovMatrixReal ^ (n * a)) *ᵥ kℝ =
        (degThreeAnosovMatrixReal ^ (n * b)) *ᵥ kℝ := by
      rw [← hcast (n * a), ← hcast (n * b), h]
    have hlt_exp : n * a < n * b := Nat.mul_lt_mul_of_pos_left hab hn
    rcases hnonorth with hp_ne | hn_ne
    · have hdot_eq := congrArg (fun w ↦ degThreeVecPos ⬝ᵥ w) hreal
      rw [hdot degThreeLamPos degThreeVecPos degThreeAnosovMatrixReal_mulVec_vecPos (n * a),
        hdot degThreeLamPos degThreeVecPos degThreeAnosovMatrixReal_mulVec_vecPos (n * b)]
        at hdot_eq
      exact (pow_lt_pow_right₀ degThreeLamPos_gt_one hlt_exp).ne
        (mul_right_cancel₀ hp_ne hdot_eq)
    · have hdot_eq := congrArg (fun w ↦ degThreeVecNeg ⬝ᵥ w) hreal
      rw [hdot degThreeLamNeg degThreeVecNeg degThreeAnosovMatrixReal_mulVec_vecNeg (n * a),
        hdot degThreeLamNeg degThreeVecNeg degThreeAnosovMatrixReal_mulVec_vecNeg (n * b)]
        at hdot_eq
      exact (pow_lt_pow_right_of_lt_one₀ degThreeLamNeg_pos degThreeLamNeg_lt_one hlt_exp).ne'
        (mul_right_cancel₀ hn_ne hdot_eq)
  intro m₁ m₂ heq
  rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
  · exact False.elim (hlt_contra hm heq)
  · rfl
  · exact False.elim (hlt_contra hm heq.symm)

private lemma ergodic_iterate_degThreeAnosov {n : ℕ} (hn : 1 ≤ n) :
    Ergodic ((UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix)^[n])
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) := inferInstance
  have hdet : degThreeAnosovMatrix.det ≠ 0 := by rw [degThreeAnosovMatrix_det]; norm_num
  have hmp1 : MeasurePreserving (UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.measurePreserving_matrixEndomorphism hdet
  let B : Matrix (Fin 2) (Fin 2) ℤ := degThreeAnosovMatrix ^ n
  let g : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) := UnitAddTorus.matrixEndomorphism B
  have hg_eq : (UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix)^[n] = g :=
    UnitAddTorus.matrixEndomorphism_iterate degThreeAnosovMatrix n
  have hmp_g : MeasurePreserving g
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))) := by
    rw [← hg_eq]; exact hmp1.iterate n
  have hspan : (Submodule.span ℂ
      (Set.range fun k : Fin 2 → ℤ ↦
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
          (UnitAddTorus.mFourier k))).topologicalClosure = ⊤ := by
    simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
      Function.comp_def] using
      (ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) ℂ
        (volume : Measure (UnitAddTorus (Fin 2))) ℂ
        ENNReal.ofNat_ne_top).topologicalClosure_map_submodule
        (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin 2))
  have hmix : IsStronglyMixing g (volume : Measure (UnitAddTorus (Fin 2))) := by
    rw [hmp_g.isStronglyMixing_prob_iff_span_tendsto_inner (𝕜 := ℂ) hspan]
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    let φ : C(UnitAddTorus (Fin 2), UnitAddTorus (Fin 2)) :=
      ⟨g, UnitAddTorus.continuous_matrixEndomorphism B⟩
    have hstep (u : Fin 2 → ℤ) :
        Lp.compMeasurePreserving g hmp_g
          (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
            (UnitAddTorus.mFourier u)) =
          ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
            (UnitAddTorus.mFourier (Bᵀ *ᵥ u)) := by
      have hcomp : (UnitAddTorus.mFourier u).comp φ = UnitAddTorus.mFourier (Bᵀ *ᵥ u) := by
        ext x; exact UnitAddTorus.mFourier_matrixEndomorphism B u x
      exact (Lp.compMeasurePreserving_toLp ℂ (UnitAddTorus.mFourier u) φ hmp_g).trans
        (hcomp ▸ rfl)
    have hiter (m : ℕ) :
        (Lp.compMeasurePreserving g hmp_g)^[m]
          (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
            (UnitAddTorus.mFourier k)) =
          ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
            (UnitAddTorus.mFourier ((Bᵀ ^ m) *ᵥ k)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ', Function.comp_apply, ih, hstep, Matrix.mulVec_mulVec,
          ← pow_succ']
    have hinner (m : ℕ) :
        ⟪(Lp.compMeasurePreserving g hmp_g)^[m]
            (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
              (UnitAddTorus.mFourier k)),
          ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
            (UnitAddTorus.mFourier l)⟫_ℂ =
          if (Bᵀ ^ m) *ᵥ k = l then (1 : ℂ) else 0 := by
      rw [hiter m, ContinuousMap.inner_toLp]
      have hfn :
          (fun x : UnitAddTorus (Fin 2) ↦
              UnitAddTorus.mFourier l x *
                starRingEnd ℂ (UnitAddTorus.mFourier ((Bᵀ ^ m) *ᵥ k) x)) =
            fun x ↦ UnitAddTorus.mFourier (l - (Bᵀ ^ m) *ᵥ k) x := by
        ext x
        rw [sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
      rw [hfn, TauCeti.UnitAddTorus.integral_mFourier]
      by_cases heq : (Bᵀ ^ m) *ᵥ k = l
      · have hsub : l - (Bᵀ ^ m) *ᵥ k = 0 := sub_eq_zero.mpr heq.symm
        rw [hsub]
        simp only [heq, ↓reduceIte]
      · have hsub : l - (Bᵀ ^ m) *ᵥ k ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
        simp only [hsub, heq, ↓reduceIte]
    have hint_k :
        ∫ x, (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
            (UnitAddTorus.mFourier k)) x = if k = 0 then (1 : ℂ) else 0 := by
      rw [integral_congr_ae (ContinuousMap.coeFn_toLp volume (UnitAddTorus.mFourier k)),
        TauCeti.UnitAddTorus.integral_mFourier]
    have hint_l :
        ∫ x, (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ
            (UnitAddTorus.mFourier l)) x = if l = 0 then (1 : ℂ) else 0 := by
      rw [integral_congr_ae (ContinuousMap.coeFn_toLp volume (UnitAddTorus.mFourier l)),
        TauCeti.UnitAddTorus.integral_mFourier]
    simp_rw [hinner, hint_k, hint_l]
    by_cases hk : k = 0
    · subst hk
      simp only [Matrix.mulVec_zero, ite_true, map_one, one_mul]
      have hconst :
          (if (0 : Fin 2 → ℤ) = l then (1 : ℂ) else 0) = if l = 0 then (1 : ℂ) else 0 := by
        by_cases hl : l = 0
        · subst hl; simp
        · have hl' : (0 : Fin 2 → ℤ) ≠ l := Ne.symm hl
          simp [hl, hl']
      rw [hconst]
      exact tendsto_const_nhds
    · simp only [hk, ite_false, map_zero, zero_mul]
      have hBtr (m : ℕ) : Bᵀ ^ m = degThreeAnosovMatrix ^ (n * m) := by
        dsimp [B]
        rw [Matrix.transpose_pow, degThreeAnosovMatrix_transpose, ← pow_mul]
      have hev : ∀ᶠ m : ℕ in atTop, (if (Bᵀ ^ m) *ᵥ k = l then (1 : ℂ) else 0) = 0 := by
        by_cases hex : ∃ m₀ : ℕ, (Bᵀ ^ m₀) *ᵥ k = l
        · obtain ⟨m₀, hm₀⟩ := hex
          refine eventually_atTop.mpr ⟨m₀ + 1, fun m hm ↦ ?_⟩
          have hne : (Bᵀ ^ m) *ᵥ k ≠ l := fun hml ↦ by
            have hinj := degThreeAnosovMatrix_pow_mulVec_injective hk hn
            have hm_eq : m = m₀ := hinj (by dsimp; rw [← hBtr m, ← hBtr m₀, hml, hm₀])
            omega
          simp only [hne, ↓reduceIte]
        · refine Eventually.of_forall fun m ↦ ?_
          have hne : (Bᵀ ^ m) *ᵥ k ≠ l := fun hml ↦ hex ⟨m, hml⟩
          simp only [hne, ↓reduceIte]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hm ↦ hm.symm)
  rw [hg_eq]
  exact hmix.isWeaklyMixing.ergodic

/- **Positive joint-hypotheses witness (under standard Lean axioms) for a non-invertible
conservative Anosov surface endomorphism**: the degree-`3` integer matrix endomorphism induced by
`!![4, 1; 1, 1]` on `(UnitAddTorus (Fin 2), volume)` is non-injective, `C²` (hence `C^{1+1}`), a
local diffeomorphism (`mfderiv` bijective everywhere), preserves normalized Riemannian `volume`, is
manifold non-uniformly hyperbolic (with eigenvalues `(5 ± √13)/2`), and every positive iterate
`f^[n]` (`n ≥ 1`) is both ergodic and topologically transitive. -/
example :
    ∃ f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2),
      ¬ Function.Injective f ∧
      ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 2 f ∧
      Manifold.ContMDiffHolder (Manifold.unitTorusModel (Fin 2)) 1 f ∧
      (∀ x : UnitAddTorus (Fin 2),
        Function.Bijective
          (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x)) ∧
      MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      IsNormalizedRiemannianVolume (Manifold.unitTorusModel (Fin 2))
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      Dynamics.IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2)) f
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      (∀ n : ℕ, 1 ≤ n →
        Ergodic (f^[n]) (volume : Measure (UnitAddTorus (Fin 2)))) ∧
      (∀ n : ℕ, 1 ≤ n → _root_.Dynamics.IsTopologicallyTransitive (f^[n])) := by
  let I₀ := Manifold.unitTorusModel (Fin 2)
  let f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) :=
    UnitAddTorus.matrixEndomorphism degThreeAnosovMatrix
  have hf_c2 : ContMDiff I₀ I₀ 2 f := contMDiff_matrixEndomorphism degThreeAnosovMatrix 2
  have hf_holder : Manifold.ContMDiffHolder I₀ 1 f :=
    Manifold.contMDiffHolder_one_of_contMDiff_two hf_c2
  have hbij : ∀ x : UnitAddTorus (Fin 2), Function.Bijective (mfderiv I₀ I₀ f x) := by
    intro x
    have hmf_apply (w : Fin 2 → ℝ) :
        ((mfderiv I₀ I₀ f x) (show TangentSpace I₀ x from w) : Fin 2 → ℝ) =
          degThreeAnosovMatrixReal *ᵥ w := by
      rw [(hasMFDerivAt_matrixEndomorphism degThreeAnosovMatrix x).mfderiv]
      change (Matrix.toLin' (degThreeAnosovMatrix.map (Int.castRingHom ℝ)) w) = _
      rw [degThreeAnosovMatrix_map_real, Matrix.toLin'_apply]
    refine ⟨fun v₁ v₂ h ↦ ?_, fun v ↦ ⟨degThreeAnosovMatrixInv *ᵥ (show Fin 2 → ℝ from v), ?_⟩⟩
    · let u₁ : Fin 2 → ℝ := v₁
      let u₂ : Fin 2 → ℝ := v₂
      have hmul : degThreeAnosovMatrixReal *ᵥ u₁ = degThreeAnosovMatrixReal *ᵥ u₂ := by
        rw [← hmf_apply u₁, ← hmf_apply u₂]
        exact congrArg (fun u : TangentSpace I₀ (f x) ↦ (u : Fin 2 → ℝ)) h
      change u₁ = u₂
      calc u₁ = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u₁ := (Matrix.one_mulVec u₁).symm
        _ = (degThreeAnosovMatrixInv * degThreeAnosovMatrixReal) *ᵥ u₁ := by
            rw [degThreeAnosovMatrixInv_mul]
        _ = degThreeAnosovMatrixInv *ᵥ (degThreeAnosovMatrixReal *ᵥ u₁) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = degThreeAnosovMatrixInv *ᵥ (degThreeAnosovMatrixReal *ᵥ u₂) := by rw [hmul]
        _ = (degThreeAnosovMatrixInv * degThreeAnosovMatrixReal) *ᵥ u₂ :=
            Matrix.mulVec_mulVec _ _ _
        _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u₂ := by
            rw [degThreeAnosovMatrixInv_mul]
        _ = u₂ := Matrix.one_mulVec u₂
    · let u : Fin 2 → ℝ := v
      change ((mfderiv I₀ I₀ f x)
        (show TangentSpace I₀ x from degThreeAnosovMatrixInv *ᵥ u) : Fin 2 → ℝ) = u
      rw [hmf_apply, Matrix.mulVec_mulVec, degThreeAnosovMatrixReal_mul_inv, Matrix.one_mulVec]
  have hdet : degThreeAnosovMatrix.det ≠ 0 := by rw [degThreeAnosovMatrix_det]; norm_num
  have hmp : MeasurePreserving f (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.measurePreserving_matrixEndomorphism hdet
  have hvol : IsNormalizedRiemannianVolume I₀ (volume : Measure (UnitAddTorus (Fin 2))) :=
    isNormalizedRiemannianVolume_volume_unitAddTorus (Fin 2)
  have hnuh : Dynamics.IsManifoldNonUniformlyHyperbolic I₀ f
      (volume : Measure (UnitAddTorus (Fin 2))) := by
    refine ⟨(contMDiff_matrixEndomorphism degThreeAnosovMatrix 1).mdifferentiable one_ne_zero,
      Filter.Eventually.of_forall fun x ↦ ?_⟩
    have hvNeg_ne : degThreeVecNeg ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ℝ) = 0 := congrFun h0 1
      norm_num at h1
    have hvPos_ne : degThreeVecPos ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ℝ) = 0 := congrFun h0 1
      norm_num at h1
    obtain ⟨hneg_v, hneg_ne, hneg_tend⟩ := tendsto_log_norm_mfderiv_degThree_of_eig x
      degThreeLamNeg_pos hvNeg_ne degThreeAnosovMatrixReal_mulVec_vecNeg
    obtain ⟨hpos_v, hpos_ne, hpos_tend⟩ := tendsto_log_norm_mfderiv_degThree_of_eig x
      (zero_lt_one.trans degThreeLamPos_gt_one) hvPos_ne degThreeAnosovMatrixReal_mulVec_vecPos
    exact ⟨degThreeVecNeg, degThreeVecPos, Real.log degThreeLamNeg, Real.log degThreeLamPos,
      hneg_v, hpos_v, Real.log_neg degThreeLamNeg_pos degThreeLamNeg_lt_one,
      Real.log_pos degThreeLamPos_gt_one, hneg_ne.and hpos_ne, hneg_tend, hpos_tend⟩
  have herg : ∀ n : ℕ, 1 ≤ n →
      Ergodic (f^[n]) (volume : Measure (UnitAddTorus (Fin 2))) :=
    fun _ hn ↦ ergodic_iterate_degThreeAnosov hn
  have htrans : ∀ n : ℕ, 1 ≤ n → _root_.Dynamics.IsTopologicallyTransitive (f^[n]) := fun n hn ↦ by
    have : Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
      hvol.isOpenPosMeasure
    exact isTopologicallyTransitive_of_ergodic
      ((UnitAddTorus.continuous_matrixEndomorphism degThreeAnosovMatrix).iterate n)
      (herg n hn)
  exact ⟨f, matrixEndomorphism_degThree_not_injective, hf_c2, hf_holder, hbij, hmp, hvol, hnuh,
    herg, htrans⟩

end DegreeThreeAnosovWitness

end MeasureTheory

end PaperLib
