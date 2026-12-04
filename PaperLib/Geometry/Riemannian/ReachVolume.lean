/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ReachGraph

/-!
# Polynomial Ball Volume Growth under Positive Federer Reach

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module derives a
polynomial upper bound on the Riemannian volume of Euclidean balls
$\{y \in M \mid \|f(y) - z\| \le R\}$ for compact boundaryless $C^2$ Riemannian submanifolds
$f \colon M \to F$ isometrically embedded in a finite-dimensional real inner product space with
positive Federer reach $\mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f)) \ge \tau > 0$: for all
$R \ge \tau / 32$,
\[
  \mathrm{Vol}_M(\{y \in M \mid \|f(y) - z\| \le R\})
  \le C_{\mathrm{vol}}(d, n)\,(R / \tau)^n\,\tau^d,
\]
together with a concrete joint instantiation on the unit circle $S^1 \subseteq \mathbb{R}^2$.

## Main definitions

- `PaperLib.Manifold.euclideanUnitBallVolume`: Euclidean volume $\omega_n$ of the unit open ball in
  `EuclideanSpace ℝ (Fin n)`.
- `PaperLib.Manifold.reachVolumeConst`: explicit polynomial-in-dimension constant
  $C_{\mathrm{vol}}(d, n) = 256^n (1 + C_J(d)) (1 / 24)^d \omega_d$.

## Main results

- `PaperLib.Manifold.euclideanUnitBallVolume_def`,
  `PaperLib.Manifold.euclideanUnitBallVolume_pos`: unfolding and strict positivity of $\omega_n$.
- `PaperLib.Manifold.reachVolumeConst_def`, `PaperLib.Manifold.reachVolumeConst_pos`:
  unfolding and strict positivity of $C_{\mathrm{vol}}(d, n)$.
- `PaperLib.Manifold.riemannianVolume_real_ball_le_of_reach`: polynomial upper bound on the
  Riemannian volume of extrinsic Euclidean balls $\{y \in M \mid \|f(y) - z\| \le R\}$.
- `PaperLib.Manifold.federerReachEdist_range_coe_sphere_two`,
  `PaperLib.Manifold.federerReach_range_coe_sphere_two`,
  `PaperLib.Manifold.exists_reach_local_graph_and_volume_bound_sphere_two`: exact reach of $S^1$
  and concrete joint instantiation of the tangent-Lipschitz and ball-volume bounds.

## References

- H. Federer, *Curvature measures*, Trans. Amer. Math. Soc. **93** (1959), 418–491 (Theorem 4.18),
  `doi:10.1090/s0002-9947-1959-0110078-1`.
- P. Niyogi, S. Smale, and S. Weinberger, *Finding the homology of submanifolds with high
  confidence from random samples*, Discrete Comput. Geom. **39** (2008), 419–441
  (Lemmas 5.3–5.4), `doi:10.1007/s00454-008-9053-2`.
- E. Aamari and C. Levrard, *Nonasymptotic rates for manifold, tangent space and curvature
  estimation*, Ann. Statist. **47**(1) (2019), 177–204, `doi:10.1214/18-aos1685`.

## Tags

Riemannian geometry, Federer reach, volume growth, packing bound, isometric embedding
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal
open scoped RealInnerProductSpace Topology
noncomputable section

namespace PaperLib.Manifold

section BallVolume

/-- Volume of the unit Euclidean ball in $\mathbb{R}^n$:
`volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)`. -/
@[expose] def euclideanUnitBallVolume (n : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1)

/-- Definitional unfolding of `PaperLib.Manifold.euclideanUnitBallVolume`. -/
theorem euclideanUnitBallVolume_def (n : ℕ) :
    euclideanUnitBallVolume n =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) := by
  rw [euclideanUnitBallVolume]

/-- Positivity of `PaperLib.Manifold.euclideanUnitBallVolume` for every dimension $n \in \mathbb{N}$
(including $n = 0$, where the unit ball has Dirac measure $1$). -/
@[simp]
theorem euclideanUnitBallVolume_pos (n : ℕ) : 0 < euclideanUnitBallVolume n := by
  rw [euclideanUnitBallVolume_def, Measure.real]
  exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' (measure_ball_lt_top).ne

/-- Explicit polynomial-in-dimension constant for the Euclidean ball Riemannian volume bound:
$C_{\mathrm{vol}}(d, n) = 256^n \bigl(1 + C_J(d)\bigr) (1 / 24)^d\,\omega_d$. -/
@[expose] def reachVolumeConst (d n : ℕ) : ℝ :=
  (256 : ℝ) ^ n * (1 + reachJacobianConst d) * ((1 / 24 : ℝ) ^ d * euclideanUnitBallVolume d)

/-- Definitional unfolding of `PaperLib.Manifold.reachVolumeConst`. -/
theorem reachVolumeConst_def (d n : ℕ) :
    reachVolumeConst d n =
      (256 : ℝ) ^ n * (1 + reachJacobianConst d) *
        ((1 / 24 : ℝ) ^ d * euclideanUnitBallVolume d) := by
  rw [reachVolumeConst]

/-- Positivity of `PaperLib.Manifold.reachVolumeConst`. -/
@[simp]
theorem reachVolumeConst_pos (d n : ℕ) : 0 < reachVolumeConst d n := by
  rw [reachVolumeConst_def]
  have hcj_pos : 0 < 1 + reachJacobianConst d := by linarith [reachJacobianConst_pos d]
  have hvol_pos : 0 < euclideanUnitBallVolume d := euclideanUnitBallVolume_pos d
  positivity

private lemma volume_real_ball_of_finrank_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {d : ℕ} (hd : Module.finrank ℝ V = d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure V).real (Metric.ball 0 r) = r ^ d * euclideanUnitBallVolume d := by
  let b : OrthonormalBasis (Fin d) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
  have himg : b.repr ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      Metric.ball (0 : V) r := by
    ext v
    simp [Metric.mem_ball, dist_zero_right]
  have hvol_eq : (volume : Measure V).real (Metric.ball 0 r) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 r) := by
    rw [← himg, Measure.real,
      b.measurePreserving_repr.measure_preimage measurableSet_ball.nullMeasurableSet,
      ← Measure.real]
  rw [hvol_eq, euclideanUnitBallVolume_def, Measure.real,
    Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← Measure.real]

private lemma exists_separated_finset_cover {F : Type*} [PseudoMetricSpace F]
    {K : Set F} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : Finset F, ↑Z ⊆ K ∧
      (Z : Set F).Pairwise (fun a b ↦ δ ≤ dist a b) ∧
      K ⊆ ⋃ w ∈ Z, Metric.ball w (2 * δ) := by
  obtain ⟨T0, hT0K, hT0fin, hT0cov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded δ hδ
  classical
  let T : Finset F := hT0fin.toFinset
  have hTK : ↑T ⊆ K := by simpa [T] using hT0K
  have hTcov : K ⊆ ⋃ w ∈ T, Metric.ball w δ := by simpa [T] using hT0cov
  let C : Finset (Finset F) :=
    T.powerset.filter fun S ↦ (S : Set F).Pairwise fun a b ↦ δ ≤ dist a b
  obtain ⟨Z, hZC, hZmax⟩ := Finset.exists_max_image C Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨hZT, hZsep⟩ := Finset.mem_filter.mp hZC
  refine ⟨Z, (Finset.coe_subset.mpr (Finset.mem_powerset.mp hZT)).trans hTK, hZsep, fun y hy ↦ ?_⟩
  obtain ⟨w, hwT, hyw⟩ := Set.mem_iUnion₂.mp (hTcov hy)
  by_cases hwZ : w ∈ Z
  · exact Set.mem_iUnion₂.mpr ⟨w, hwZ, Metric.mem_ball.mpr
      (lt_trans (Metric.mem_ball.mp hyw) (by linarith))⟩
  · by_cases hsep : ∃ z' ∈ Z, dist w z' < δ
    · obtain ⟨z', hz'Z, hzw⟩ := hsep
      exact Set.mem_iUnion₂.mpr ⟨z', hz'Z, Metric.mem_ball.mpr
        ((dist_triangle y w z').trans_lt (by linarith [Metric.mem_ball.mp hyw]))⟩
    · push Not at hsep
      have hins : insert w Z ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hwT, Finset.mem_powerset.mp hZT⟩), by
        rw [Finset.coe_insert]
        exact hZsep.insert fun z' hz' _ ↦ ⟨hsep z' hz', by rw [dist_comm]; exact hsep z' hz'⟩⟩
      have hcard := hZmax (insert w Z) hins
      rw [Finset.card_insert_of_notMem hwZ] at hcard
      omega

private lemma card_separated_le_of_subset_closedBall {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Z : Finset F} {z : F} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ / 2 < R)
    (hZ_sub : ↑Z ⊆ Metric.closedBall z R)
    (hZ_sep : (Z : Set F).Pairwise fun a b ↦ δ ≤ dist a b) :
    (Z.card : ℝ) ≤ (4 * R / δ) ^ Module.finrank ℝ F := by
  have hsub : ⋃ w ∈ Z, Metric.ball w (δ / 2) ⊆ Metric.ball z (2 * R) := fun y hy ↦ by
    obtain ⟨w, hwZ, hyw⟩ := Set.mem_iUnion₂.mp hy
    have hwz : dist w z ≤ R := hZ_sub hwZ
    have hyw' : dist y w < δ / 2 := Metric.mem_ball.mp hyw
    exact Metric.mem_ball.mpr ((dist_triangle y w z).trans_lt (by linarith))
  have hdisj : (Z : Set F).PairwiseDisjoint fun w ↦ Metric.ball w (δ / 2) := fun a ha b hb hne ↦
    Metric.ball_disjoint_ball (by have hsep := hZ_sep ha hb hne; linarith)
  have hvol_sum : ∑ w ∈ Z, (volume : Measure F).real (Metric.ball w (δ / 2)) ≤
      (volume : Measure F).real (Metric.ball z (2 * R)) := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)
      (fun _ _ ↦ measure_ball_lt_top.ne)]
    exact measureReal_mono hsub measure_ball_lt_top.ne
  have h2R_pos : 0 < 2 * R := by linarith
  have hball_z : (volume : Measure F).real (Metric.ball z (2 * R)) =
      (2 * R) ^ Module.finrank ℝ F * (volume : Measure F).real (Metric.ball 0 1) := by
    rw [Measure.real, Measure.addHaar_ball_of_pos volume z h2R_pos, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg h2R_pos.le _), ← Measure.real]
  have hball_w : ∀ w : F, (volume : Measure F).real (Metric.ball w (δ / 2)) =
      (δ / 2) ^ Module.finrank ℝ F * (volume : Measure F).real (Metric.ball 0 1) := fun w ↦ by
    rw [Measure.real, Measure.addHaar_ball_of_pos volume w (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← Measure.real]
  have hvol1_pos : 0 < (volume : Measure F).real (Metric.ball (0 : F) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' (measure_ball_lt_top).ne
  simp_rw [hball_w] at hvol_sum
  rw [Finset.sum_const, nsmul_eq_mul, hball_z, ← mul_assoc] at hvol_sum
  have hcard_pow := le_of_mul_le_mul_right hvol_sum hvol1_pos
  have hratio : (2 * R) / (δ / 2) = 4 * R / δ := by field_simp [hδ.ne']; ring
  calc (Z.card : ℝ) ≤ (2 * R) ^ Module.finrank ℝ F / (δ / 2) ^ Module.finrank ℝ F :=
        (le_div_iff₀ (by positivity)).mpr hcard_pow
    _ = ((2 * R) / (δ / 2)) ^ Module.finrank ℝ F := (div_pow (2 * R) (δ / 2) _).symm
    _ = (4 * R / δ) ^ Module.finrank ℝ F := by rw [hratio]

private lemma riemannianVolume_ball_lt_le_of_reach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f)) (x : M) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
    (TauCeti.riemannianVolume I M).real {y : M | ‖f y - f x‖ < (1 / 32 : ℝ) * τ} ≤
      (1 + reachJacobianConst (Module.finrank ℝ E)) *
        ((1 / 24 : ℝ) ^ Module.finrank ℝ E * euclideanUnitBallVolume (Module.finrank ℝ E)) *
        τ ^ Module.finrank ℝ E := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let T_x := embeddedTangentSubspace I f x
  let _ : MeasurableSpace T_x := borel T_x
  let _ : BorelSpace T_x := ⟨rfl⟩
  obtain ⟨U, Φ, g, J, -, -, -, hU_sub, -, -, -, -, -, -, hJ_meas, hJ_bounds, hcov, -⟩ :=
    reach_local_graph_at hf hτ hreach x
  have hcov1 := hcov (fun _ ↦ 1) (integrableOn_const (measure_ne_top _ U))
  simp only [setIntegral_one_eq_measureReal, mul_one] at hcov1
  let B : Set T_x := Metric.ball 0 ((1 / 24 : ℝ) * τ)
  let C_J : ℝ := reachJacobianConst (Module.finrank ℝ E)
  have hJ_le : ∀ u ∈ B, J u ≤ 1 + C_J := fun u hu ↦ by
    have huB : ‖u‖ < (1 / 24 : ℝ) * τ := by simpa [B, Metric.mem_ball, dist_zero_right] using hu
    have hinv_le : τ⁻¹ * ‖u‖ ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left huB.le (inv_nonneg.mpr hτ.le)
      have htau_eq : τ⁻¹ * ((1 / 24 : ℝ) * τ) = 1 / 24 := by field_simp [hτ.ne']
      linarith
    have hsq : (τ⁻¹ * ‖u‖) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hτ.le) (norm_nonneg u)) hinv_le 2
    obtain ⟨-, -, -, -, -, -, hJ_upper⟩ := hJ_bounds u hu
    have hCJ : 0 ≤ C_J := (reachJacobianConst_pos _).le
    nlinarith
  have hJ_int : IntegrableOn J B := by
    refine IntegrableOn.of_bound measure_ball_lt_top hJ_meas.aestronglyMeasurable (1 + C_J) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    obtain ⟨-, -, -, -, -, hJ_ge, -⟩ := hJ_bounds u hu
    rw [Real.norm_of_nonneg (zero_le_one.trans hJ_ge)]
    exact hJ_le u hu
  have hU_le :
      (TauCeti.riemannianVolume I M).real U ≤ (1 + C_J) * (volume : Measure T_x).real B := by
    rw [hcov1]
    calc ∫ u in B, J u ≤ ∫ _u in B, (1 + C_J) :=
          setIntegral_mono_on hJ_int (integrableOn_const (measure_ball_lt_top).ne)
            measurableSet_ball hJ_le
      _ = (1 + C_J) * (volume : Measure T_x).real B := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hB_vol : (volume : Measure T_x).real B =
      (1 / 24 : ℝ) ^ Module.finrank ℝ E * euclideanUnitBallVolume (Module.finrank ℝ E) *
        τ ^ Module.finrank ℝ E := by
    rw [volume_real_ball_of_finrank_eq
      (finrank_embeddedTangentSubspace_of_isIsometricImmersion hf.isIsometricImmersion x)
      (by positivity), mul_pow]
    ring
  calc (TauCeti.riemannianVolume I M).real {y : M | ‖f y - f x‖ < (1 / 32 : ℝ) * τ}
      ≤ (TauCeti.riemannianVolume I M).real U := measureReal_mono hU_sub (measure_ne_top _ U)
    _ ≤ (1 + C_J) * (volume : Measure T_x).real B := hU_le
    _ = (1 + C_J) * ((1 / 24 : ℝ) ^ Module.finrank ℝ E *
          euclideanUnitBallVolume (Module.finrank ℝ E)) * τ ^ Module.finrank ℝ E := by
        rw [hB_vol]
        ring

/-- **Euclidean ball Riemannian volume polynomial growth**: for any $C^2$ isometric embedding
$f \colon M \to F$ of a compact boundaryless Riemannian manifold with
$\mathrm{ENNReal.ofReal}(\tau) \le \mathrm{reach}_{\mathrm{e}}(\mathrm{range}(f))$ ($\tau > 0$),
every ambient center $z \in F$ and every radius $R \ge \tau / 32$ satisfy
$\mathrm{Vol}_M(\{y \in M \mid \|f(y) - z\| \le R\})
  \le C_{\mathrm{vol}}(d, n) (R / \tau)^n \tau^d$,
where $d = \dim M$ and $n = \dim F$. -/
theorem riemannianVolume_real_ball_le_of_reach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : IsIsometricEmbedding I 𝓘(ℝ, F) 2 f) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist (Set.range f))
    (z : F) {R : ℝ} (hR : (1 / 32 : ℝ) * τ ≤ R) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
    (TauCeti.riemannianVolume I M).real {y : M | ‖f y - z‖ ≤ R} ≤
      reachVolumeConst (Module.finrank ℝ E) (Module.finrank ℝ F) *
        (R / τ) ^ Module.finrank ℝ F * τ ^ Module.finrank ℝ E := by
  let _ : MeasurableSpace F := borel F
  let _ : BorelSpace F := ⟨rfl⟩
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
  -- Step 1: cover `K = f '' S_M` by `(τ / 32)`-balls around a maximal `(τ / 64)`-separated net `Z`.
  let S_M : Set M := {y : M | ‖f y - z‖ ≤ R}
  let K : Set F := f '' S_M
  have hK_compact : IsCompact K :=
    ((isClosed_le ((hf.contMDiff.continuous.sub continuous_const).norm)
      continuous_const).isCompact).image hf.contMDiff.continuous
  let δ : ℝ := (1 / 64 : ℝ) * τ
  obtain ⟨Z, hZK, hZsep, hZcov⟩ := exists_separated_finset_cover hK_compact (δ := δ) (by positivity)
  -- Step 2: upper bound `Z.card` by ambient volume packing of `(δ / 2)`-balls inside `B(z, 2 R)`.
  have hZ_closedBall : ↑Z ⊆ Metric.closedBall z R := fun w hw ↦ by
    obtain ⟨y, hyS, rfl⟩ := hZK hw
    change ‖f y - z‖ ≤ R at hyS
    simpa [Metric.mem_closedBall, dist_eq_norm] using hyS
  have hcard_le := card_separated_le_of_subset_closedBall (by positivity)
    (by dsimp [δ]; linarith) hZ_closedBall hZsep
  have hratio : 4 * R / δ = 256 * (R / τ) := by dsimp [δ]; field_simp [hτ.ne']; ring
  have hcard_bound : (Z.card : ℝ) ≤
      (256 : ℝ) ^ Module.finrank ℝ F * (R / τ) ^ Module.finrank ℝ F := by
    rw [hratio, mul_pow] at hcard_le
    exact hcard_le
  -- Step 3: pull the `(τ / 32)`-cover back to `M` and bound each intrinsic slice via `ReachGraph`.
  have hcov_M : S_M ⊆ ⋃ w ∈ Z, {y : M | ‖f y - w‖ < (1 / 32 : ℝ) * τ} := fun y hy ↦ by
    obtain ⟨w, hwZ, hyw⟩ := Set.mem_iUnion₂.mp (hZcov ⟨y, hy, rfl⟩)
    have h2δ : 2 * δ = (1 / 32 : ℝ) * τ := by dsimp [δ]; ring
    rw [h2δ] at hyw
    exact Set.mem_iUnion₂.mpr ⟨w, hwZ, by simpa [Metric.mem_ball, dist_eq_norm] using hyw⟩
  have hsingle_ball : ∀ w ∈ Z,
      (TauCeti.riemannianVolume I M).real {y : M | ‖f y - w‖ < (1 / 32 : ℝ) * τ} ≤
        (1 + reachJacobianConst (Module.finrank ℝ E)) *
          ((1 / 24 : ℝ) ^ Module.finrank ℝ E * euclideanUnitBallVolume (Module.finrank ℝ E)) *
          τ ^ Module.finrank ℝ E := fun w hw ↦ by
    obtain ⟨x, -, rfl⟩ := hZK hw
    exact riemannianVolume_ball_lt_le_of_reach hf hτ hreach x
  -- Step 4: sum over `w ∈ Z` by finite subadditivity and combine with the packing bound.
  have hvol_le : (TauCeti.riemannianVolume I M).real S_M ≤
      (Z.card : ℝ) * ((1 + reachJacobianConst (Module.finrank ℝ E)) *
        ((1 / 24 : ℝ) ^ Module.finrank ℝ E * euclideanUnitBallVolume (Module.finrank ℝ E)) *
        τ ^ Module.finrank ℝ E) := by
    calc (TauCeti.riemannianVolume I M).real S_M
        ≤ (TauCeti.riemannianVolume I M).real
            (⋃ w ∈ Z, {y : M | ‖f y - w‖ < (1 / 32 : ℝ) * τ}) :=
          measureReal_mono hcov_M (measure_ne_top _ _)
      _ ≤ ∑ w ∈ Z, (TauCeti.riemannianVolume I M).real {y : M | ‖f y - w‖ < (1 / 32 : ℝ) * τ} :=
          measureReal_biUnion_finset_le Z _
      _ ≤ ∑ _w ∈ Z, ((1 + reachJacobianConst (Module.finrank ℝ E)) *
            ((1 / 24 : ℝ) ^ Module.finrank ℝ E * euclideanUnitBallVolume (Module.finrank ℝ E)) *
            τ ^ Module.finrank ℝ E) := Finset.sum_le_sum hsingle_ball
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hnn_rhs : 0 ≤ (1 + reachJacobianConst (Module.finrank ℝ E)) *
      ((1 / 24 : ℝ) ^ Module.finrank ℝ E * euclideanUnitBallVolume (Module.finrank ℝ E)) *
      τ ^ Module.finrank ℝ E := by
    have hcj_pos : 0 < 1 + reachJacobianConst (Module.finrank ℝ E) := by
      linarith [reachJacobianConst_pos (Module.finrank ℝ E)]
    have hvol_pos : 0 < euclideanUnitBallVolume (Module.finrank ℝ E) :=
      euclideanUnitBallVolume_pos (Module.finrank ℝ E)
    positivity
  calc (TauCeti.riemannianVolume I M).real S_M
      ≤ (Z.card : ℝ) * ((1 + reachJacobianConst (Module.finrank ℝ E)) *
          ((1 / 24 : ℝ) ^ Module.finrank ℝ E * euclideanUnitBallVolume (Module.finrank ℝ E)) *
          τ ^ Module.finrank ℝ E) := hvol_le
    _ ≤ ((256 : ℝ) ^ Module.finrank ℝ F * (R / τ) ^ Module.finrank ℝ F) *
          ((1 + reachJacobianConst (Module.finrank ℝ E)) *
            ((1 / 24 : ℝ) ^ Module.finrank ℝ E * euclideanUnitBallVolume (Module.finrank ℝ E)) *
            τ ^ Module.finrank ℝ E) := by gcongr
    _ = reachVolumeConst (Module.finrank ℝ E) (Module.finrank ℝ F) *
          (R / τ) ^ Module.finrank ℝ F * τ ^ Module.finrank ℝ E := by
        rw [reachVolumeConst_def]
        ring

end BallVolume

section CircleWitness

/-- The unit circle $S^1 \hookrightarrow \mathbb{R}^2$ has extended Federer reach equal to $1$. -/
theorem federerReachEdist_range_coe_sphere_two :
    Metric.federerReachEdist
      (Set.range ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [Subtype.range_coe, Metric.federerReachEdist_sphere 0 zero_lt_one, ENNReal.ofReal_one]

/-- The unit circle $S^1 \hookrightarrow \mathbb{R}^2$ has real Federer reach equal to $1$. -/
theorem federerReach_range_coe_sphere_two :
    Metric.federerReach
      (Set.range ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [Subtype.range_coe, Metric.federerReach_sphere 0 zero_lt_one]

/-- **Concrete joint instantiation on $S^1 \subseteq \mathbb{R}^2$**: the canonical inclusion
$S^1 \hookrightarrow \mathbb{R}^2$ satisfies all hypotheses of
`Manifold.norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach`,
`Manifold.exists_reach_local_graph`, and `PaperLib.Manifold.riemannianVolume_real_ball_le_of_reach`
with $\tau = 1$. -/
theorem exists_reach_local_graph_and_volume_bound_sphere_two :
    let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) :=
      Subtype.val
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 ι ∧
      ENNReal.ofReal 1 ≤ Metric.federerReachEdist (Set.range ι) ∧
      (∀ (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ‖ι y - ι x‖ ≤ 1 / 4 → ∀ u : TangentSpace (𝓡 1) y,
          ‖(embeddedTangentSubspace (𝓡 1) ι x)ᗮ.starProjection (mvfderiv (𝓡 1) ι y u)‖ ≤
            3 * ‖ι y - ι x‖ * ‖u‖) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ∀ {R : ℝ}, (1 / 32 : ℝ) ≤ R →
        (TauCeti.riemannianVolume (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).real
            {y | ‖ι y - z‖ ≤ R} ≤
          reachVolumeConst 1 2 * R ^ 2) := by
  have hι : PaperLib.Geometry.Riemannian.IsIsometricEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) :=
    (PaperLib.Geometry.Riemannian.isIsometricEmbedding_coe_sphere_euclideanSpace 1).of_le (by simp)
  have hreach : ENNReal.ofReal 1 ≤ Metric.federerReachEdist
      (Set.range ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        EuclideanSpace ℝ (Fin 2))) := by
    rw [federerReachEdist_range_coe_sphere_two, ENNReal.ofReal_one]
  refine ⟨hι, hreach, fun x y hxy u ↦ ?_, fun z R hR ↦ ?_⟩
  · simpa using norm_orthogonalProjection_embeddedTangentSubspace_le_of_reach hι zero_lt_one hreach
      (by simpa using hxy) u
  · have hbound := riemannianVolume_real_ball_le_of_reach hι zero_lt_one hreach z
      (by simpa using hR)
    simpa [finrank_euclideanSpace_fin] using hbound

end CircleWitness

end PaperLib.Manifold

end
