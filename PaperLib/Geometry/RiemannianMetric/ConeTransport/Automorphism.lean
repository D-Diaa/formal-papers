module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.Realization
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Cone Automorphism Group and Smooth Submersion onto Positive Densities

This module develops the smooth automorphism group $\mathrm{Aut}(\mathcal{C}(N)) \cong
\mathrm{Diff}(N) \ltimes C^\infty(N, \mathbb{R}^+)$ of the metric cone over a smooth manifold
$N$, its embedding into the cone $L^2$ space $L^2(N, \mathcal{C}(N); \mu_N)$, and the smooth
submersion $\pi_0 : \mathrm{Aut}(\mathcal{C}(N)) \to \mathcal{M}(N)$ sending $(\varphi, f)$ to
$\varphi_*(f^2 \mu_N)$.

## Main declarations

- `Manifold.ConeAut`: bundled smooth diffeomorphisms paired with strictly positive smooth
  densities on $N$, equipped with the semidirect-product `Group` instance.
- `Manifold.coneAutToConeL2`: canonical embedding of `Manifold.ConeAut I N` into
  `MeasureTheory.ConeL2 (TauCeti.riemannianVolume I N)` with continuity and injectivity
  (`Manifold.coneAutToConeL2_injective`, `Manifold.eq_of_coneAutToConeL2_ae_eq`).
- `Manifold.coneAutSubmersion`: smooth submersion $\pi_0(\varphi, f) = \varphi_*(f^2 \mu_N)$ as a
  finite Borel measure on $N$.
- `Manifold.conePushforwardMeasure_coneAutToConeL2_eq_submersion`: commuting diagram relating
  `conePushforwardMeasure` and `coneAutSubmersion`.
- `Manifold.wfrDist_coneAutSubmersion_eq_iInf_coneL2Dist`: Wasserstein–Fisher–Rao distance
  between smooth densities equals the $\Gamma(N)$-orbit distance in $L^2(N, \mathcal{C}(N))$.
- `Manifold.exists_coneAut_sphere_witness`: concrete non-vacuity witness on $S^2$.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Manifold

/-! ### 1. Cone Automorphism Group `Aut(C(N))` -/

/-- Automorphism group of the metric cone $\mathrm{Aut}(\mathcal{C}(N)) \cong
\mathrm{Diff}(N) \ltimes C^\infty(N, \mathbb{R}^+)$: smooth diffeomorphisms paired with
strictly positive smooth density amplitudes on $N$. -/
@[ext]
structure ConeAut {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] where
  /-- Base smooth diffeomorphism $\varphi \in \mathrm{Diff}(N)$. -/
  diffeo : N ≃ₘ^∞⟮I, I⟯ N
  /-- Strictly positive smooth density amplitude $f \in C^\infty(N, \mathbb{R}^+)$. -/
  density : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯
  /-- Strict positivity of the smooth density amplitude. -/
  density_pos : ∀ x : N, 0 < density x

namespace ConeAut

section Group

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Identity cone automorphism $(\mathrm{id}_N, 1)$. -/
instance instOne : One (ConeAut I N) where
  one :=
    { diffeo := Diffeomorph.refl I N ∞
      density := 1
      density_pos := fun _ ↦ zero_lt_one }

/-- Semidirect-product multiplication $(\varphi_1, f_1) \cdot (\varphi_2, f_2) =
(\varphi_1 \circ \varphi_2, (f_1 \circ \varphi_2) \cdot f_2)$. -/
instance instMul : Mul (ConeAut I N) where
  mul p q :=
    { diffeo := q.diffeo.trans p.diffeo
      density := p.density.comp q.diffeo.toContMDiffMap * q.density
      density_pos := fun _ ↦ mul_pos (p.density_pos _) (q.density_pos _) }

/-- Semidirect-product inverse $(\varphi, f)^{-1} =
(\varphi^{-1}, (f \circ \varphi^{-1})^{-1})$. -/
instance instInv : Inv (ConeAut I N) where
  inv p :=
    { diffeo := p.diffeo.symm
      density :=
        ⟨fun x ↦ (p.density (p.diffeo.symm x))⁻¹,
          (p.density.contMDiff.comp p.diffeo.symm.contMDiff).inv₀ fun _ ↦
            (p.density_pos _).ne'⟩
      density_pos := fun _ ↦ inv_pos.2 (p.density_pos _) }

/-- Semidirect-product group structure on `Manifold.ConeAut I N`. -/
instance instGroup : Group (ConeAut I N) where
  mul_assoc p q r := by
    ext x
    · rfl
    · change (p.density (q.diffeo (r.diffeo x)) * q.density (r.diffeo x)) * r.density x =
        p.density (q.diffeo (r.diffeo x)) * (q.density (r.diffeo x) * r.density x)
      rw [mul_assoc]
  one_mul p := by
    ext x
    · rfl
    · change 1 * p.density x = p.density x
      rw [one_mul]
  mul_one p := by
    ext x
    · rfl
    · change p.density x * 1 = p.density x
      rw [mul_one]
  inv_mul_cancel p := by
    ext x
    · exact p.diffeo.symm_apply_apply x
    · change (p.density (p.diffeo.symm (p.diffeo x)))⁻¹ * p.density x = 1
      rw [p.diffeo.symm_apply_apply, inv_mul_cancel₀ (p.density_pos x).ne']

/-- The diffeomorphism component of the identity cone automorphism is `Diffeomorph.refl`. -/
@[simp, grind =]
lemma one_diffeo : (1 : ConeAut I N).diffeo = Diffeomorph.refl I N ∞ := rfl

/-- The diffeomorphism component of a product is the composition `q.diffeo.trans p.diffeo`. -/
@[simp, grind =]
lemma mul_diffeo (p q : ConeAut I N) : (p * q).diffeo = q.diffeo.trans p.diffeo := rfl

/-- The diffeomorphism component of an inverse is `p.diffeo.symm`. -/
@[simp, grind =]
lemma inv_diffeo (p : ConeAut I N) : p⁻¹.diffeo = p.diffeo.symm := rfl

/-- Coercion of the identity diffeomorphism component to `N → N` is `id`. -/
@[simp, grind =]
lemma coe_one_diffeo : ⇑(1 : ConeAut I N).diffeo = id := rfl

/-- Coercion of the product diffeomorphism component to `N → N` is `⇑p.diffeo ∘ ⇑q.diffeo`. -/
@[simp, grind =]
lemma coe_mul_diffeo (p q : ConeAut I N) : ⇑(p * q).diffeo = ⇑p.diffeo ∘ ⇑q.diffeo := rfl

/-- Coercion of the inverse diffeomorphism component to `N → N` is `⇑p.diffeo.symm`. -/
@[simp, grind =]
lemma coe_inv_diffeo (p : ConeAut I N) : ⇑p⁻¹.diffeo = ⇑p.diffeo.symm := rfl

/-- Pointwise evaluation of the identity density amplitude. -/
@[simp, grind =]
lemma one_density_apply (x : N) : (1 : ConeAut I N).density x = 1 := rfl

/-- Pointwise evaluation of the product density amplitude. -/
@[simp, grind =]
lemma mul_density_apply (p q : ConeAut I N) (x : N) :
    (p * q).density x = p.density (q.diffeo x) * q.density x := rfl

/-- Pointwise evaluation of the inverse density amplitude. -/
@[simp, grind =]
lemma inv_density_apply (p : ConeAut I N) (x : N) :
    p⁻¹.density x = (p.density (p.diffeo.symm x))⁻¹ := rfl

end Group

end ConeAut

/-! ### 2. Embedding into `ConeL2` and Smooth Submersion onto Densities -/

section ConeAutEmbedding

private lemma continuous_ray_one {N : Type*} [PseudoMetricSpace N] :
    Continuous (fun u : N ↦ MetricCone.ray u 1 zero_lt_one) := by
  refine Metric.continuous_iff.2 fun u ε hε ↦ ⟨ε, hε, fun v hvu ↦ ?_⟩
  rw [MetricCone.dist_ray_ray]
  have hcos : 1 - Real.cos (Metric.coneAngle v u) =
      2 * Real.sin (Metric.coneAngle v u / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (Metric.coneAngle v u / 2)
    have h2 := Real.cos_sq_add_sin_sq (Metric.coneAngle v u / 2)
    rw [show 2 * (Metric.coneAngle v u / 2) = Metric.coneAngle v u by ring] at h1
    linarith
  have hsq : (1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (Metric.coneAngle v u) =
      (2 * Real.sin (Metric.coneAngle v u / 2)) ^ 2 := by linarith
  have hs0 : 0 ≤ Real.sin (Metric.coneAngle v u / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Metric.coneAngle_nonneg v u])
      (by linarith [Metric.coneAngle_le_pi v u, Real.pi_pos])
  rw [hsq, Real.sqrt_sq (by positivity)]
  have h1 : Real.sin (Metric.coneAngle v u / 2) ≤ dist v u / 2 :=
    (Real.sin_le (by linarith [Metric.coneAngle_nonneg v u])).trans
      (by linarith [Metric.coneAngle_le_dist v u])
  linarith

/-- Continuity of the underlying cone-valued map of `p : ConeAut I N`. -/
lemma continuous_coneAutFun {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] (p : ConeAut I N) :
    Continuous (fun x : N ↦ MetricCone.ray (p.diffeo x) (p.density x) (p.density_pos x)) := by
  have hscale : Continuous (fun x : N ↦
      Metric.coneScale (p.density x) (MetricCone.ray (p.diffeo x) 1 zero_lt_one)) :=
    MetricCone.continuous_coneScale_prod.comp
      (p.density.contMDiff.continuous.prodMk (continuous_ray_one.comp p.diffeo.continuous))
  have heq : (fun x : N ↦
      Metric.coneScale (p.density x) (MetricCone.ray (p.diffeo x) 1 zero_lt_one)) =
      (fun x : N ↦ MetricCone.ray (p.diffeo x) (p.density x) (p.density_pos x)) := by
    funext x
    simp [Metric.coneScale_ray (p.density_pos x)]
  rwa [heq] at hscale

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section L2Embedding

variable {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]

/-- Canonical embedding $\iota : \mathrm{Aut}(\mathcal{C}(N)) \to L^2(N, \mathcal{C}(N); \mu_N)$
mapping $(\varphi, f)$ to $x \mapsto (\varphi(x), f(x))$. -/
def coneAutToConeL2 (p : ConeAut I N) :
    ConeL2 (N := N) (TauCeti.riemannianVolume I N) where
  toFun x := MetricCone.ray (p.diffeo x) (p.density x) (p.density_pos x)
  measurable_toFun := (continuous_coneAutFun p).measurable
  integrable_rad_sq := by
    have hcont : Continuous (fun x : N ↦
        (MetricCone.ray (p.diffeo x) (p.density x) (p.density_pos x)).rad ^ 2) :=
      p.density.contMDiff.continuous.pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Definitional formula for the underlying map of `Manifold.coneAutToConeL2`. -/
lemma coneAutToConeL2_def (p : ConeAut I N) :
    (coneAutToConeL2 p : N → MetricCone N) =
      fun x ↦ MetricCone.ray (p.diffeo x) (p.density x) (p.density_pos x) := rfl

/-- Pointwise evaluation of `Manifold.coneAutToConeL2`. -/
@[simp, grind =]
lemma coneAutToConeL2_apply (p : ConeAut I N) (x : N) :
    coneAutToConeL2 p x = MetricCone.ray (p.diffeo x) (p.density x) (p.density_pos x) := rfl

/-- Continuity of `Manifold.coneAutToConeL2 p` as a map `N → MetricCone N`. -/
theorem continuous_coneAutToConeL2 (p : ConeAut I N) :
    Continuous (coneAutToConeL2 p) :=
  continuous_coneAutFun p

/-- Radial coordinate of `Manifold.coneAutToConeL2 p` at `x` equals `p.density x`. -/
@[simp, grind =]
lemma rad_coneAutToConeL2 (p : ConeAut I N) (x : N) :
    (coneAutToConeL2 p x).rad = p.density x := rfl

/-- Directional projection of `Manifold.coneAutToConeL2 p` equals `p.diffeo`. -/
@[simp, grind =]
lemma dirPart_coneAutToConeL2 (p : ConeAut I N) (u₀ x : N) :
    dirPart (coneAutToConeL2 p) u₀ x = p.diffeo x := by
  rw [dirPart_def, coneAutToConeL2_apply, MetricCone.dirOr_ray]

/-- Two cone automorphisms whose images under `Manifold.coneAutToConeL2` agree
`riemannianVolume`-almost everywhere are equal. -/
theorem eq_of_coneAutToConeL2_ae_eq {p₁ p₂ : ConeAut I N}
    (h : (coneAutToConeL2 p₁ : N → MetricCone N) =ᵐ[TauCeti.riemannianVolume I N]
      coneAutToConeL2 p₂) :
    p₁ = p₂ := by
  have hfun : (coneAutToConeL2 p₁ : N → MetricCone N) = coneAutToConeL2 p₂ :=
    Measure.eq_of_ae_eq h (continuous_coneAutToConeL2 p₁) (continuous_coneAutToConeL2 p₂)
  ext x
  · exact (MetricCone.ray_inj.1 (congrFun hfun x)).1
  · exact (MetricCone.ray_inj.1 (congrFun hfun x)).2

/-- `Manifold.coneAutToConeL2` is injective on `Manifold.ConeAut I N`. -/
theorem coneAutToConeL2_injective :
    Function.Injective (coneAutToConeL2 (I := I) (N := N)) := fun _ _ h ↦
  eq_of_coneAutToConeL2_ae_eq (EventuallyEq.of_eq
    (congrArg (fun q : ConeL2 (N := N) (TauCeti.riemannianVolume I N) ↦
      (q : N → MetricCone N)) h))

end L2Embedding

section Submersion

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]

/-- Smooth submersion $\pi_0 : \mathrm{Aut}(\mathcal{C}(N)) \to \mathcal{M}(N)$
given by $\pi_0(\varphi, f) = \varphi_*(f^2 \mu_N)$. -/
def coneAutSubmersion (p : ConeAut I N) : Measure N :=
  ((TauCeti.riemannianVolume I N).withDensity
    (fun x ↦ ENNReal.ofReal (p.density x ^ 2))).map p.diffeo

/-- Definitional formula for `Manifold.coneAutSubmersion`. -/
lemma coneAutSubmersion_def (p : ConeAut I N) :
    coneAutSubmersion p =
      ((TauCeti.riemannianVolume I N).withDensity
        (fun x ↦ ENNReal.ofReal (p.density x ^ 2))).map p.diffeo := rfl

/-- `Manifold.coneAutSubmersion p` is always a finite Borel measure on compact `N`. -/
instance isFiniteMeasure_coneAutSubmersion (p : ConeAut I N) :
    IsFiniteMeasure (coneAutSubmersion p) := by
  rw [coneAutSubmersion_def]
  have hfin : IsFiniteMeasure ((TauCeti.riemannianVolume I N).withDensity
      (fun x ↦ ENNReal.ofReal (p.density x ^ 2))) := ⟨by
    have hint : Integrable (fun x : N ↦ p.density x ^ 2) (TauCeti.riemannianVolume I N) :=
      (p.density.contMDiff.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top⟩
  exact Measure.isFiniteMeasure_map _ p.diffeo

/-- Evaluation of `Manifold.coneAutSubmersion p` on a measurable set. -/
theorem coneAutSubmersion_apply (p : ConeAut I N) {s : Set N} (hs : MeasurableSet s) :
    coneAutSubmersion p s =
      ∫⁻ x in p.diffeo ⁻¹' s,
        ENNReal.ofReal (p.density x ^ 2) ∂TauCeti.riemannianVolume I N := by
  rw [coneAutSubmersion_def, Measure.map_apply p.diffeo.continuous.measurable hs,
    withDensity_apply _ (hs.preimage p.diffeo.continuous.measurable)]

/-- Total mass of `Manifold.coneAutSubmersion p` equals $\int_N p.\mathrm{density}^2 \, d\mu_N$. -/
theorem coneAutSubmersion_real_univ (p : ConeAut I N) :
    (coneAutSubmersion p).real Set.univ =
      ∫ x, p.density x ^ 2 ∂TauCeti.riemannianVolume I N := by
  have hint : Integrable (fun x : N ↦ p.density x ^ 2) (TauCeti.riemannianVolume I N) :=
    (p.density.contMDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Measure.real, coneAutSubmersion_apply p MeasurableSet.univ, preimage_univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- `Manifold.coneAutSubmersion 1` equals `TauCeti.riemannianVolume`. -/
@[simp]
theorem coneAutSubmersion_one :
    coneAutSubmersion (1 : ConeAut I N) = TauCeti.riemannianVolume I N := by
  simp [coneAutSubmersion_def]

end Submersion

section CommutingDiagram

variable {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]

/-- **Commuting diagram**: pushing forward `coneAutToConeL2 p` produces `coneAutSubmersion p`
for every $p \in \mathrm{Aut}(\mathcal{C}(N))$ and basepoint $u_0 \in N$. -/
theorem conePushforwardMeasure_coneAutToConeL2_eq_submersion
    (p : ConeAut I N) (u₀ : N) :
    conePushforwardMeasure (coneAutToConeL2 p) u₀ = coneAutSubmersion p := by
  rw [conePushforwardMeasure_def, coneSourceMeasure_def, coneAutSubmersion_def]
  have hrad : ∀ x, (coneAutToConeL2 p x).rad ^ 2 = p.density x ^ 2 := fun x ↦ by simp
  have hdir : dirPart (coneAutToConeL2 p) u₀ = ⇑p.diffeo := by
    funext x; simp
  simp_rw [hrad, hdir]

/-- **Smooth-category WFR–cone orbit identity**: on a connected compact oriented manifold $N$
of dimension $\ge 2$, the WFR distance between smooth densities $\pi_0(p_1)$ and $\pi_0(p_2)$
equals the $\Gamma(N)$-orbit distance between $\iota(p_1)$ and $\iota(p_2)$. -/
theorem wfrDist_coneAutSubmersion_eq_iInf_coneL2Dist
    [ConnectedSpace N] {ι : Type*} [Fintype ι]
    (hdim : 1 < Module.rank ℝ E) (o : TauCeti.Manifold.Orientation I N ι)
    {δ : ℝ} (hδ : 0 < δ) (p₁ p₂ : ConeAut I N) :
    wfrDist δ (coneAutSubmersion p₁) (coneAutSubmersion p₂) =
      ⨅ γ : OrientedBiLipDiffeo o,
        coneL2Dist δ (coneAutToConeL2 p₁) (coneAct (coneAutToConeL2 p₂) γ) := by
  by_cases hN : IsEmpty N
  · have hs₁ : coneAutSubmersion p₁ = 0 := Measure.eq_zero_of_isEmpty _
    have hs₂ : coneAutSubmersion p₂ = 0 := Measure.eq_zero_of_isEmpty _
    have hc (γ : OrientedBiLipDiffeo o) :
        coneL2Dist δ (coneAutToConeL2 p₁) (coneAct (coneAutToConeL2 p₂) γ) = 0 := by
      rw [coneL2Dist_def, integral_eq_zero_of_ae (ae_of_all _ fun x ↦ isEmptyElim x),
        Real.sqrt_zero]
    simp_rw [hs₁, hs₂, wfrDist_self, hc, ciInf_const]
  · obtain ⟨u₀⟩ := not_isEmpty_iff.1 hN
    rw [← conePushforwardMeasure_coneAutToConeL2_eq_submersion p₁ u₀,
      ← conePushforwardMeasure_coneAutToConeL2_eq_submersion p₂ u₀]
    exact (iInf_coneL2Dist_coneAct_eq_wfrDist hdim o hδ
      (coneAutToConeL2 p₁) (coneAutToConeL2 p₂) u₀).symm

end CommutingDiagram

end ConeAutEmbedding

/-! ### 3. Sphere Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on the round $2$-sphere $S^2 \subset \mathbb{R}^3$: exhibits
$p \in \mathrm{Aut}(\mathcal{C}(S^2))$ with $p \ne 1$, $p^2 \ne p$, injective image in
`ConeL2`, and scaled submersion mass $( \pi_0(p) )(S^2) = 4 \, (\pi_0(1))(S^2) > 0$. -/
theorem exists_coneAut_sphere_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact 2
    ∃ p : ConeAut (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      p ≠ 1 ∧
      p * p ≠ p ∧
      coneAutToConeL2 p ≠ coneAutToConeL2 1 ∧
      (coneAutSubmersion p).real Set.univ =
        4 * (coneAutSubmersion
          (1 : ConeAut (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).real Set.univ ∧
      0 < (coneAutSubmersion
        (1 : ConeAut (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).real Set.univ := by
  intro _
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let x₀ : S2 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [S2]⟩
  let p : ConeAut (𝓡 2) S2 :=
    { diffeo := Diffeomorph.refl (𝓡 2) S2 ∞
      density := ContMDiffMap.const (2 : ℝ)
      density_pos := fun _ ↦ zero_lt_two }
  have hp_ne_one : p ≠ 1 := by
    intro h
    have h1 := congrArg (fun q : ConeAut (𝓡 2) S2 ↦ q.density x₀) h
    change (2 : ℝ) = 1 at h1
    norm_num at h1
  have hpp_ne_p : p * p ≠ p := by
    intro h
    have h1 := congrArg (fun q : ConeAut (𝓡 2) S2 ↦ q.density x₀) h
    change (2 : ℝ) * 2 = 2 at h1
    norm_num at h1
  have hL2_ne : coneAutToConeL2 p ≠ coneAutToConeL2 1 :=
    fun h ↦ hp_ne_one (coneAutToConeL2_injective h)
  have hmass : (coneAutSubmersion p).real Set.univ =
      4 * (coneAutSubmersion (1 : ConeAut (𝓡 2) S2)).real Set.univ := by
    rw [coneAutSubmersion_real_univ, coneAutSubmersion_one]
    have heq : (fun x : S2 ↦ p.density x ^ 2) = fun _ ↦ (4 : ℝ) := by
      funext x; change (2 : ℝ) ^ 2 = 4; norm_num
    rw [heq, integral_const, smul_eq_mul, mul_comm]
  have hpos : 0 < (coneAutSubmersion (1 : ConeAut (𝓡 2) S2)).real Set.univ := by
    rw [coneAutSubmersion_one, Measure.real]
    have hμ_pos : 0 < TauCeti.riemannianVolume (𝓡 2) S2 Set.univ :=
      isOpen_univ.measure_pos _ ⟨x₀, mem_univ x₀⟩
    exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top _ _)
  exact ⟨p, hp_ne_one, hpp_ne_p, hL2_ne, hmass, hpos⟩

end Witness

end Manifold

end
