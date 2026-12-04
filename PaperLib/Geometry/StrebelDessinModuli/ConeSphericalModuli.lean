module

public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalWitnesses
public import PaperLib.Geometry.StrebelDessinModuli.TetrahedralModuli

import PaperLib.Geometry.StrebelDessinModuli.ConeMetricEmbedding

/-!
# Song–Cheng–Li–Xu Cone Spherical Metric Embedding into `FourThreePiModuli`

This module proves the Song–Cheng–Li–Xu cone spherical metric embedding theorem
(`song_cheng_li_xu_cone_spherical_embedding`) on `OnePoint ℂ` under standard Lean axioms, derives
its direct
(under standard Lean axioms) projections and topological embedding of `StrebelFourSimpleZeroModuli`
into `FourThreePiModuli`, derives consequences combining it with `TetrahedralModuli` (the subspace
homeomorphism to `OpenSimplex3Mod3` and the infinitude of `FourThreePiModuli`), and proves
base-case witnesses and hypothesis-sharpness counterexamples.

## Main declarations

* `TauCeti.RiemannSurface.song_cheng_li_xu_cone_spherical_embedding`: pure-proof in Lean with
  standard axioms of the
  Song–Cheng–Li–Xu cone spherical metric embedding theorem (Song–Cheng–Li–Xu 2025, *IMRN*).
* Direct (under standard Lean axioms) projections and embedding corollaries:
  `songConeMetricOf`, `strebelToFourThreePiModuli`, `divisor_songConeMetricOf`,
  `divisor_songConeMetricOf_eq_fourThreePiDivisor`, `isEmbedding_strebelToFourThreePiModuli`.
* Consequences depending on `TetrahedralModuli` (proved under standard Lean axioms):
  `fourThreePiSubspaceHomeomorph`, `exists_subspace_homeomorph_openSimplex3Mod3`,
  `infinite_fourThreePiModuli`.
* Unmarked (under standard Lean axioms) base-case witnesses and sharpness counterexamples:
  `canonicalFourThreePi_witness_pureZFC`, `openSimplex3Mod3_infinite_pureZFC`,
  `sharpness_roundSphere_not_fourThreePi_pureZFC`,
  `sharpness_coaxial_not_fourThreePi_pureZFC`,
  `sharpness_infty_cone_not_legendre_strebelConeDivisor_pureZFC`.
-/

@[expose] public section

open OnePoint Set Topology

namespace TauCeti.RiemannSurface

open PaperLib.Geometry.StrebelDessinModuli

/-! ### 1. Canonical Song–Cheng–Li–Xu Cone Spherical Metric Megatheorem -/

section Pillar

/-- **Song–Cheng–Li–Xu cone spherical metric embedding** (Song–Cheng–Li–Xu 2025, *IMRN*):
every unit-residue four-simple-zero Strebel quadratic differential `q` on `OnePoint ℂ` is realized
by a constant-curvature `+1` `(3π, 3π, 3π, 3π)` cone spherical metric `metricOf q` with divisor
`strebelConeDivisorOf q`, descending to a topological embedding
`moduliMap : StrebelFourSimpleZeroModuli → FourThreePiModuli`. -/
theorem song_cheng_li_xu_cone_spherical_embedding :
    ∃ (metricOf : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q} →
        FourThreePiConeMetric)
      (moduliMap : StrebelFourSimpleZeroModuli → FourThreePiModuli),
      (∀ q, (metricOf q).1.divisor = strebelConeDivisorOf q.1) ∧
      (∀ q, moduliMap (StrebelFourSimpleZeroModuli.ofQuadDiff q) =
        FourThreePiModuli.mk (metricOf q)) ∧
      IsEmbedding moduliMap :=
  song_cheng_li_xu_cone_spherical_embedding_proof

end Pillar

/-! ### 2. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section StandardAxioms

/-- Base-case (under standard Lean axioms) witness 1: the explicit canonical `(3π, 3π, 3π, 3π)`
metric realizes
`fourThreePiDivisor canonicalFourThreePiFinset` and witnesses non-emptiness of
`FourThreePiModuli`. -/
theorem canonicalFourThreePi_witness_pureZFC :
    canonicalFourThreePiConeMetric.1.divisor = fourThreePiDivisor canonicalFourThreePiFinset ∧
      Nonempty FourThreePiModuli :=
  ⟨by rw [canonicalFourThreePiConeMetric_val]; exact canonicalFourThreePiMetric_divisor,
    ⟨FourThreePiModuli.mk canonicalFourThreePiConeMetric⟩⟩

/-- Base-case (under standard Lean axioms) witness 2: `OpenSimplex3Mod3` is infinite, witnessed by
the explicit
`1`-parameter family `n ↦ (1 / (n + 4), 1 / (n + 4), 1 - 2 / (n + 4))`. -/
theorem openSimplex3Mod3_infinite_pureZFC : Infinite OpenSimplex3Mod3 := by
  let f : ℕ → openSimplex3 := fun n ↦
    ⟨![1 / ((n : ℝ) + 4), 1 / ((n : ℝ) + 4), 1 - 2 / ((n : ℝ) + 4)],
      fun i ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
        have hgt2 : (2 : ℝ) < (n : ℝ) + 4 := by linarith
        fin_cases i
        · exact div_pos one_pos hpos
        · exact div_pos one_pos hpos
        · change 0 < 1 - 2 / ((n : ℝ) + 4)
          rw [sub_pos, div_lt_one hpos]; exact hgt2,
      by simp; ring⟩
  refine Infinite.of_injective (fun n ↦ Quotient.mk openSimplex3Mod3Setoid (f n)) ?_
  intro m n hmn
  rw [Quotient.eq, openSimplex3Mod3Setoid_r_iff] at hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hm_lt : 1 / ((m : ℝ) + 4) < 1 - 2 / ((m : ℝ) + 4) := by
    rw [lt_sub_iff_add_lt]
    have h1 : (3 : ℝ) / ((m : ℝ) + 4) < 1 := (div_lt_one hm_pos).mpr (by linarith)
    linarith [show 1 / ((m : ℝ) + 4) + 2 / ((m : ℝ) + 4) = 3 / ((m : ℝ) + 4) by ring]
  have hn_lt : 1 / ((n : ℝ) + 4) < 1 - 2 / ((n : ℝ) + 4) := by
    rw [lt_sub_iff_add_lt]
    have h1 : (3 : ℝ) / ((n : ℝ) + 4) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith [show 1 / ((n : ℝ) + 4) + 2 / ((n : ℝ) + 4) = 3 / ((n : ℝ) + 4) by ring]
  have h1 : 1 / ((m : ℝ) + 4) = 1 / ((n : ℝ) + 4) := by
    rcases hmn with ⟨h0, _, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, _, h2⟩
    · simpa [f] using h0
    · simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h0 h1
      linarith
    · simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h0 h2
      linarith
  have h2 : ((m : ℝ) + 4) = ((n : ℝ) + 4) := by
    have := congrArg Inv.inv h1
    simpa using this
  exact_mod_cast (show (m : ℝ) = (n : ℝ) by linarith)

/-- Sharpness (under standard Lean axioms) counterexample 1: the round spherical metric (divisor
  `0`)
is not a
`(3π, 3π, 3π, 3π)` cone spherical metric. -/
theorem sharpness_roundSphere_not_fourThreePi_pureZFC :
    ¬ roundSphereMetric.IsFourThreePiConeMetric :=
  not_isFourThreePiConeMetric_roundSphereMetric

/-- Sharpness (under standard Lean axioms) counterexample 2: no coaxial cone spherical metric (at
most `2` conical
singularities) is a `(3π, 3π, 3π, 3π)` cone spherical metric. -/
theorem sharpness_coaxial_not_fourThreePi_pureZFC (α : ℝ) (hα : 0 < α) :
    ¬ (coaxialConeMetric α hα).IsFourThreePiConeMetric :=
  not_isFourThreePiConeMetric_coaxial α hα

/-- Sharpness (under standard Lean axioms) counterexample 3: there exists a `(3π, 3π, 3π, 3π)` cone
spherical metric
whose divisor has weight `1/2` at `∞`, so it cannot equal
`strebelConeDivisorOf (fourPoleQuadDiff w μ)` for any Legendre-normalized four-simple-zero
Strebel differential (since `∞` is a pole of `fourPoleQuadDiff w μ`, never a zero). -/
theorem sharpness_infty_cone_not_legendre_strebelConeDivisor_pureZFC :
    ∃ g : FourThreePiConeMetric, ∀ w μ : ℂ, w ≠ 0 → w ≠ 1 →
      IsUnitFourSimpleZeroStrebel (fourPoleQuadDiff w μ) →
      g.1.divisor ≠ strebelConeDivisorOf (fourPoleQuadDiff w μ) := by
  obtain ⟨g, hginf, -⟩ := exists_fourThreePiConeMetric_infty_mem_support
  refine ⟨g, fun w μ hw0 hw1 hq heq ↦ ?_⟩
  have hdiv := strebelConeDivisorOf_eq_fourThreePiDivisor hq
  rw [hdiv] at heq
  have hnot_zero : (OnePoint.infty : OnePoint ℂ) ∉ (fourPoleQuadDiff w μ).zeroFinset := by
    obtain ⟨_, _, hst, _⟩ := hq
    rw [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top]
    have hp := (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ (p := OnePoint.infty) (by simp)).2.2.1
    rw [hp]; decide
  have h0 : fourThreePiDivisor (fourPoleQuadDiff w μ).zeroFinset OnePoint.infty = 0 :=
    fourThreePiDivisor_apply_of_notMem hnot_zero
  have hval := congrFun (congrArg DFunLike.coe heq) OnePoint.infty
  rw [hginf, h0] at hval
  norm_num at hval

end StandardAxioms

/-! ### 3. Projections and Moduli Corollaries -/

section Corollaries

/-- The Song–Cheng–Li–Xu `(3π, 3π, 3π, 3π)` cone spherical metric realizing a unit-residue
four-simple-zero Strebel differential `q`. -/
noncomputable def songConeMetricOf
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    FourThreePiConeMetric :=
  song_cheng_li_xu_cone_spherical_embedding.choose q

/-- The Song–Cheng–Li–Xu topological embedding
`StrebelFourSimpleZeroModuli → FourThreePiModuli`. -/
noncomputable def strebelToFourThreePiModuli :
    StrebelFourSimpleZeroModuli → FourThreePiModuli :=
  song_cheng_li_xu_cone_spherical_embedding.choose_spec.choose

private theorem song_spec :
    (∀ q, (songConeMetricOf q).1.divisor = strebelConeDivisorOf q.1) ∧
    (∀ q, strebelToFourThreePiModuli (StrebelFourSimpleZeroModuli.ofQuadDiff q) =
      FourThreePiModuli.mk (songConeMetricOf q)) ∧
    IsEmbedding strebelToFourThreePiModuli :=
  song_cheng_li_xu_cone_spherical_embedding.choose_spec.choose_spec

/-- The divisor of `songConeMetricOf q` equals `strebelConeDivisorOf q.1`. -/
@[simp]
theorem divisor_songConeMetricOf
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    (songConeMetricOf q).1.divisor = strebelConeDivisorOf q.1 :=
  song_spec.1 q

/-- Value of `strebelToFourThreePiModuli` on the class of a unit-residue four-simple-zero
Strebel differential `q`. -/
@[simp]
theorem strebelToFourThreePiModuli_ofQuadDiff
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    strebelToFourThreePiModuli (StrebelFourSimpleZeroModuli.ofQuadDiff q) =
      FourThreePiModuli.mk (songConeMetricOf q) :=
  song_spec.2.1 q

/-- The divisor of `songConeMetricOf q` equals `fourThreePiDivisor q.1.zeroFinset`. -/
theorem divisor_songConeMetricOf_eq_fourThreePiDivisor
    (q : {q : QuadraticDifferential (OnePoint ℂ) // IsUnitFourSimpleZeroStrebel q}) :
    (songConeMetricOf q).1.divisor = fourThreePiDivisor q.1.zeroFinset :=
  (divisor_songConeMetricOf q).trans (strebelConeDivisorOf_eq_fourThreePiDivisor q.2)

/-- `strebelToFourThreePiModuli` is a topological embedding. -/
theorem isEmbedding_strebelToFourThreePiModuli :
    IsEmbedding strebelToFourThreePiModuli :=
  song_spec.2.2

/-- Homeomorphism between the image of `strebelToFourThreePiModuli` in `FourThreePiModuli` and
`OpenSimplex3Mod3`. -/
noncomputable def fourThreePiSubspaceHomeomorph :
    Set.range strebelToFourThreePiModuli ≃ₜ OpenSimplex3Mod3 :=
  (isEmbedding_strebelToFourThreePiModuli.toHomeomorph).symm.trans
    strebelFourSimpleZeroHomeomorph

/-- `FourThreePiModuli` contains a subspace homeomorphic to `OpenSimplex3Mod3`. -/
theorem exists_subspace_homeomorph_openSimplex3Mod3 :
    ∃ U : Set FourThreePiModuli, Nonempty (U ≃ₜ OpenSimplex3Mod3) :=
  ⟨Set.range strebelToFourThreePiModuli, ⟨fourThreePiSubspaceHomeomorph⟩⟩

/-- `FourThreePiModuli` is infinite (since it embeds `OpenSimplex3Mod3`). -/
theorem infinite_fourThreePiModuli : Infinite FourThreePiModuli := by
  have : Infinite OpenSimplex3Mod3 := openSimplex3Mod3_infinite_pureZFC
  exact Infinite.of_injective
    (strebelToFourThreePiModuli ∘ strebelFourSimpleZeroHomeomorph.symm)
    (isEmbedding_strebelToFourThreePiModuli.injective.comp
      strebelFourSimpleZeroHomeomorph.symm.injective)

end Corollaries

end TauCeti.RiemannSurface
