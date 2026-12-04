module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.GoodSpectrum
public import PaperLib.Topology.LocallyCompactGroupLie.MeasurableBundle

/-!
# Pointwise Irreducible Unitary Fiber Representations and Measurable Bundle Structure

Over the full-measure Borel subset `GoodSpec μ D P` constructed in
`PaperLib.Topology.LocallyCompactGroupLie.Plancherel.GoodSpectrum`, this module extends the
dense-subgroup representation `pi0` on `P.G0` by strong-operator continuity to a strongly
continuous irreducible unitary representation `fiberRep μ D P x` of $G$ on `FiberSpace x.1.1`
for every $x \in \mathrm{GoodSpec}\,\mu\,D\,P$, proves the integrated-operator identity
$\pi_x(A_0(k)) = \mathrm{fiberOp}(L_{A_0(k)}, \omega)$, establishes pairwise unitary inequivalence
of distinct fibers, lifts the fibers to `Type v` via `liftEquiv.{v}`, and proves the Dixmier
fundamental measurable sequence and bounded measurable operator field axioms.

## Main declarations

- `TopologicalGroup.Plancherel.pi0`, `TopologicalGroup.Plancherel.approxOp`,
  `TopologicalGroup.Plancherel.fiberRep`: pointwise strongly continuous unitary representation on
  `FiberSpace x.1.1` for every `x : GoodSpec μ D P`.
- `TopologicalGroup.Plancherel.integratedOp_fiberRep_eq_fiberOp`: identification of the
  integrated fiber operator `ContRepresentation.integratedOp` on `P.A0 k` with `fiberOp`.
- `TopologicalGroup.Plancherel.isIrreducibleUnitary_fiberRep`,
  `TopologicalGroup.Plancherel.not_isUnitarilyEquiv_fiberRep`: Schur irreducibility and pairwise
  unitary inequivalence across `GoodSpec μ D P`.
- `TopologicalGroup.Plancherel.liftOp`, `TopologicalGroup.Plancherel.liftedFiberRep`,
  `TopologicalGroup.Plancherel.fiberFundSeq`,
  `TopologicalGroup.Plancherel.isFundamentalMeasurableSeq_fiberFundSeq_comp`,
  `TopologicalGroup.Plancherel.isBoundedMeasurableOpField_liftedFiberRep_comp`: universe-lifted
  fiber representations and measurable Hilbert bundle structure pulling back along any measurable
  map into `GoodSpec μ D P`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Topology

namespace TopologicalGroup

namespace Plancherel

universe u v

section FiberRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

/-- Fiber representation on the countable dense subgroup `P.G0` at `x : GoodSpec μ D P`. -/
noncomputable def pi0 (x : GoodSpec μ D P) (g : P.G0) :
    FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 :=
  fiberOp μ D P x.1.1 (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) x.1.2

/-- Fiber approximate-identity operator associated to `P.uApprox m = P.A0 (2 * m)`. -/
noncomputable def approxOp (x : GoodSpec μ D P) (m : ℕ) :
    FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 :=
  fiberOp μ D P x.1.1 (leftConvOp μ (P.A0 (2 * m)))
    (leftConvOp_mem_opStarAlg μ D P (2 * m)) x.1.2

@[simp]
lemma pi0_one (x : GoodSpec μ D P) : pi0 μ D P x 1 = 1 := by
  have h1 : (leftRegularRep μ ((1 : P.G0) : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1 :=
    map_one (leftRegularRep μ)
  have hmem : (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ opStarAlg μ D P := (opStarAlg μ D P).one_mem
  have heq : pi0 μ D P x 1 = fiberOp μ D P x.1.1 1 hmem x.1.2 := by
    unfold pi0
    simp only [h1]
  rw [heq]
  exact fiberOp_one_of_mem μ D P x.1.1 (good_bound_one x.2) (good_z_eq_one x.2)

lemma pi0_mul (x : GoodSpec μ D P) (g₁ g₂ : P.G0) :
    pi0 μ D P x (g₁ * g₂) = pi0 μ D P x g₁ * pi0 μ D P x g₂ := by
  have hm : (leftRegularRep μ ((g₁ * g₂ : P.G0) : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      (leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) * leftRegularRep μ (g₂ : G) :=
    map_mul (leftRegularRep μ) (g₁ : G) (g₂ : G)
  have heq : pi0 μ D P x (g₁ * g₂) =
      fiberOp μ D P x.1.1
        ((leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) * leftRegularRep μ (g₂ : G))
        ((opStarAlg μ D P).mul_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
          (leftRegularRep_mem_opStarAlg μ D P g₂)) x.1.2 := by
    unfold pi0
    simp only [hm]
  rw [heq]
  exact good_mulCompat_leftRegularRep x.2 g₁ g₂

lemma pi0_inv (x : GoodSpec μ D P) (g : P.G0) :
    pi0 μ D P x g⁻¹ = star (pi0 μ D P x g) := by
  have hs : (leftRegularRep μ ((g⁻¹ : P.G0) : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      star (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
    rw [ContinuousLinearMap.star_eq_adjoint, (isUnitary_leftRegularRep μ).adjoint_eq_inv]
    rfl
  have heq : pi0 μ D P x g⁻¹ =
      fiberOp μ D P x.1.1 (star (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
        (star_mem (leftRegularRep_mem_opStarAlg μ D P g)) x.1.2 := by
    unfold pi0
    simp only [hs]
  have hb_inv : x.1.2 ∈ boundSet μ D P x.1.1
      (star (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
      (star_mem (leftRegularRep_mem_opStarAlg μ D P g)) := by
    have h := good_bound_leftRegularRep x.2 g⁻¹
    simpa only [hs] using h
  rw [heq]
  exact fiberOp_star_of_mem μ D P x.1.1 (leftRegularRep_mem_opStarAlg μ D P g)
    (good_bound_leftRegularRep x.2 g) hb_inv

lemma norm_pi0_le_one (x : GoodSpec μ D P) (g : P.G0) : ‖pi0 μ D P x g‖ ≤ 1 :=
  (norm_fiberOp_le μ D P x.1.1 _ _ _).trans ((isUnitary_leftRegularRep μ).norm_le_one (g : G))

lemma inner_pi0 (x : GoodSpec μ D P) (g : P.G0) (v w : FiberSpace x.1.1) :
    ⟪pi0 μ D P x g v, pi0 μ D P x g w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← pi0_inv μ D P x g]
  change ⟪v, (pi0 μ D P x g⁻¹ * pi0 μ D P x g) w⟫_ℂ = ⟪v, w⟫_ℂ
  rw [← pi0_mul μ D P x g⁻¹ g, inv_mul_cancel, pi0_one μ D P x]
  rfl

lemma norm_pi0_apply (x : GoodSpec μ D P) (g : P.G0) (v : FiberSpace x.1.1) :
    ‖pi0 μ D P x g v‖ = ‖v‖ := by
  have hsq : ‖pi0 μ D P x g v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hre := congrArg (RCLike.re (K := ℂ)) (inner_pi0 μ D P x g v v)
    simpa only [inner_self_eq_norm_sq] using hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma integral_norm_uApprox (m : ℕ) : ∫ y : G, ‖P.uApprox m y‖ ∂μ = 1 := by
  have hpt : ∀ y : G, ‖P.uApprox m y‖ = RCLike.re (P.uApprox m y) := fun y ↦ by
    have h := P.uApprox_nonneg m y
    have heq : P.uApprox m y = ((P.uApprox m y).re : ℂ) :=
      Complex.ext rfl (by simp [h.2])
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_of_nonneg h.1]
    rfl
  simp_rw [hpt]
  have hint : Integrable (fun y : G ↦ P.uApprox m y) μ :=
    (P.uApprox m).continuous.integrable_of_hasCompactSupport (P.uApprox m).hasCompactSupport
  rw [integral_re hint, P.uApprox_integral m]
  exact RCLike.one_re

lemma norm_approxOp_le_one (x : GoodSpec μ D P) (m : ℕ) : ‖approxOp μ D P x m‖ ≤ 1 := by
  refine (norm_fiberOp_le μ D P x.1.1 _ _ _).trans ?_
  rw [P.A0_even m]
  exact (norm_leftConvOp_le μ (P.uApprox m)).trans_eq (integral_norm_uApprox μ D P m)

lemma tendsto_approxOp_uSub (x : GoodSpec μ D P) (v : FiberSpace x.1.1) :
    Tendsto (fun m ↦ approxOp μ D P x (uSub μ D P x.1.1 m) v) atTop (𝓝 v) := by
  have h := tendsto_of_tendsto_fiberVec_of_norm_le x.1.1
    (fun m ↦ approxOp μ D P x (uSub μ D P x.1.1 m))
    (ContinuousLinearMap.id ℂ (FiberSpace x.1.1)) 1
    (fun m ↦ norm_approxOp_le_one μ D P x (uSub μ D P x.1.1 m))
    (fun j ↦ good_tendsto_uSub x.2 j) v
  simpa only [ContinuousLinearMap.id_apply] using h

lemma norm_sub_pi0_mul_approxOp_le (x : GoodSpec μ D P) (g₁ g₂ : P.G0) (m : ℕ) :
    ‖(pi0 μ D P x g₁ - pi0 μ D P x g₂) * approxOp μ D P x m‖ ≤
      modL1 μ (P.uApprox m) ((g₂ : G)⁻¹ * (g₁ : G)) := by
  have hsub : pi0 μ D P x g₁ - pi0 μ D P x g₂ =
      fiberOp μ D P x.1.1
        ((leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - leftRegularRep μ (g₂ : G))
        ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
          (leftRegularRep_mem_opStarAlg μ D P g₂)) x.1.2 :=
    (fiberOp_sub_of_mem μ D P x.1.1 (leftRegularRep_mem_opStarAlg μ D P g₁)
      (leftRegularRep_mem_opStarAlg μ D P g₂)
      (good_bound_leftRegularRep x.2 g₁) (good_bound_leftRegularRep x.2 g₂)
      (good_bound_sub_leftRegularRep x.2 g₁ g₂)).symm
  have hmul : (pi0 μ D P x g₁ - pi0 μ D P x g₂) * approxOp μ D P x m =
      fiberOp μ D P x.1.1
        (((leftRegularRep μ (g₁ : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - leftRegularRep μ (g₂ : G)) *
          leftConvOp μ (P.A0 (2 * m)))
        ((opStarAlg μ D P).mul_mem
          ((opStarAlg μ D P).sub_mem (leftRegularRep_mem_opStarAlg μ D P g₁)
            (leftRegularRep_mem_opStarAlg μ D P g₂))
          (leftConvOp_mem_opStarAlg μ D P (2 * m))) x.1.2 := by
    rw [hsub]
    exact (good_mulCompat_sub_uApprox x.2 g₁ g₂ m).symm
  rw [hmul]
  refine (norm_fiberOp_le μ D P x.1.1 _ _ _).trans ?_
  rw [P.A0_even m]
  exact norm_sub_leftRegularRep_mul_leftConvOp_le μ (g₁ : G) (g₂ : G) (P.uApprox m)

omit [LocallyCompactSpace G] [T2Space G] in
/-- Existence of a sequence in the dense subgroup `P.G0` converging to `g : G`. -/
lemma exists_denseSeq (g : G) :
    ∃ s : ℕ → P.G0, Tendsto (fun n ↦ (s n : G)) atTop (𝓝 g) := by
  have hg : g ∈ closure (P.G0 : Set G) := P.G0_dense g
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hg
  exact ⟨fun n ↦ ⟨u n, hu_mem n⟩, hu_lim⟩

/-- Chosen sequence in `P.G0` converging to `g : G`. -/
noncomputable def denseSeq (g : G) : ℕ → P.G0 :=
  (exists_denseSeq μ D P g).choose

omit [LocallyCompactSpace G] [T2Space G] in
lemma tendsto_denseSeq (g : G) :
    Tendsto (fun n ↦ (denseSeq μ D P g n : G)) atTop (𝓝 g) :=
  (exists_denseSeq μ D P g).choose_spec

private lemma exists_approxOp_lt (x : GoodSpec μ D P) (v : FiberSpace x.1.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ‖approxOp μ D P x m v - v‖ < ε / 3 := by
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp
    (tendsto_approxOp_uSub μ D P x v) (ε / 3) (by positivity)
  exact ⟨uSub μ D P x.1.1 k, by simpa only [dist_eq_norm] using hk k le_rfl⟩

private lemma norm_sub_isometry_lt_of_approx {d : Option ℕ}
    {U V A : FiberSpace d →L[ℂ] FiberSpace d} {v : FiberSpace d} {ε r : ℝ}
    (hU : ∀ w, ‖U w‖ = ‖w‖) (hV : ∀ w, ‖V w‖ = ‖w‖)
    (hAv : ‖A v - v‖ < ε / 3) (hUV : ‖(U - V) * A‖ ≤ r)
    (hr0 : 0 ≤ r) (hr : r < ε / (3 * (‖v‖ + 1))) :
    ‖U v - V v‖ < ε := by
  let w : FiberSpace d := A v
  have hsplit : U v - V v = U (v - w) + ((U - V) * A) v + V (w - v) := by
    change U v - V v = U (v - w) + (U w - V w) + V (w - v)
    simp only [map_sub]; abel
  have hmid : ‖((U - V) * A) v‖ < ε / 3 := by
    calc ‖((U - V) * A) v‖
        ≤ ‖(U - V) * A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right hUV (norm_nonneg v)
      _ ≤ r * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one ‖v‖)) hr0
      _ < (ε / (3 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hr (by positivity)
      _ = ε / 3 := by
          have hv1 : (‖v‖ + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hv1]
  rw [hsplit]
  have h1 : ‖U (v - w)‖ < ε / 3 := by rw [hU, norm_sub_rev]; exact hAv
  have h3 : ‖V (w - v)‖ < ε / 3 := by rw [hV]; exact hAv
  calc ‖U (v - w) + ((U - V) * A) v + V (w - v)‖
      ≤ ‖U (v - w) + ((U - V) * A) v‖ + ‖V (w - v)‖ := norm_add_le _ _
    _ ≤ ‖U (v - w)‖ + ‖((U - V) * A) v‖ + ‖V (w - v)‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

lemma cauchySeq_pi0_of_tendsto (x : GoodSpec μ D P) {g : G} {s : ℕ → P.G0}
    (hs : Tendsto (fun n ↦ (s n : G)) atTop (𝓝 g)) (v : FiberSpace x.1.1) :
    CauchySeq (fun n ↦ pi0 μ D P x (s n) v) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hvw⟩ := exists_approxOp_lt μ D P x v hε
  have hδpos : 0 < ε / (3 * (‖v‖ + 1)) := by positivity
  have hV_mem : {y : G | modL1 μ (P.uApprox m) y < ε / (3 * (‖v‖ + 1))} ∈ 𝓝 (1 : G) := by
    filter_upwards [(tendsto_modL1_one μ (P.uApprox m))
      (Metric.ball_mem_nhds 0 hδpos)] with y hy
    rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (modL1_nonneg μ _ y)] at hy
  have hpre : (fun p : G × G ↦ p.2⁻¹ * p.1) ⁻¹'
      {y : G | modL1 μ (P.uApprox m) y < ε / (3 * (‖v‖ + 1))} ∈ 𝓝 (g, g) := by
    apply (continuous_snd.inv.mul continuous_fst).continuousAt.preimage_mem_nhds
    change _ ∈ 𝓝 (g⁻¹ * g)
    rwa [inv_mul_cancel]
  rw [nhds_prod_eq] at hpre
  obtain ⟨W₁, hW₁, W₂, hW₂, hprod⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hs (Filter.inter_mem hW₁ hW₂))
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  rw [dist_eq_norm]
  exact norm_sub_isometry_lt_of_approx (norm_pi0_apply μ D P x (s i))
    (norm_pi0_apply μ D P x (s j)) hvw
    (norm_sub_pi0_mul_approxOp_le μ D P x (s i) (s j) m) (modL1_nonneg μ _ _)
    (@hprod ((s i : G), (s j : G)) ⟨(hN i hi).1, (hN j hj).2⟩)

lemma tendsto_pi0_sub_eq_zero (x : GoodSpec μ D P) {g : G} {s t : ℕ → P.G0}
    (hs : Tendsto (fun n ↦ (s n : G)) atTop (𝓝 g))
    (ht : Tendsto (fun n ↦ (t n : G)) atTop (𝓝 g)) (v : FiberSpace x.1.1) :
    Tendsto (fun n ↦ pi0 μ D P x (s n) v - pi0 μ D P x (t n) v) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hvw⟩ := exists_approxOp_lt μ D P x v hε
  have hquot : Tendsto (fun n ↦ (t n : G)⁻¹ * (s n : G)) atTop (𝓝 1) := by
    simpa only [inv_mul_cancel] using (ht.inv).mul hs
  have hmod : Tendsto (fun n ↦ modL1 μ (P.uApprox m) ((t n : G)⁻¹ * (s n : G))) atTop (𝓝 0) :=
    (tendsto_modL1_one μ (P.uApprox m)).comp hquot
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmod (ε / (3 * (‖v‖ + 1))) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hmod_lt : modL1 μ (P.uApprox m) ((t n : G)⁻¹ * (s n : G)) < ε / (3 * (‖v‖ + 1)) := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (modL1_nonneg μ _ _)] at h
  exact norm_sub_isometry_lt_of_approx (norm_pi0_apply μ D P x (s n))
    (norm_pi0_apply μ D P x (t n)) hvw
    (norm_sub_pi0_mul_approxOp_le μ D P x (s n) (t n) m) (modL1_nonneg μ _ _) hmod_lt

/-- Pointwise strong-operator limit defining the fiber representation at arbitrary `g : G`. -/
noncomputable def fiberRepFun (x : GoodSpec μ D P) (g : G) (v : FiberSpace x.1.1) :
    FiberSpace x.1.1 :=
  limUnder atTop (fun n ↦ pi0 μ D P x (denseSeq μ D P g n) v)

lemma tendsto_pi0_fiberRepFun (x : GoodSpec μ D P) {g : G} {s : ℕ → P.G0}
    (hs : Tendsto (fun n ↦ (s n : G)) atTop (𝓝 g)) (v : FiberSpace x.1.1) :
    Tendsto (fun n ↦ pi0 μ D P x (s n) v) atTop (𝓝 (fiberRepFun μ D P x g v)) := by
  have hcauchy := cauchySeq_pi0_of_tendsto μ D P x (tendsto_denseSeq μ D P g) v
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : fiberRepFun μ D P x g v = w := hw.limUnder_eq
  rw [hlim]
  have hdiff := tendsto_pi0_sub_eq_zero μ D P x hs (tendsto_denseSeq μ D P g) v
  have hadd := hdiff.add hw
  simpa only [sub_add_cancel, zero_add] using hadd

lemma fiberRepFun_G0 (x : GoodSpec μ D P) (g : P.G0) (v : FiberSpace x.1.1) :
    fiberRepFun μ D P x (g : G) v = pi0 μ D P x g v := by
  have h1 := tendsto_pi0_fiberRepFun μ D P x (s := fun _ ↦ g) tendsto_const_nhds v
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma fiberRepFun_add (x : GoodSpec μ D P) (g : G) (v w : FiberSpace x.1.1) :
    fiberRepFun μ D P x g (v + w) = fiberRepFun μ D P x g v + fiberRepFun μ D P x g w := by
  have h1 := tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g) (v + w)
  have h2 := (tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g) v).add
    (tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g) w)
  have hfun : (fun n ↦ pi0 μ D P x (denseSeq μ D P g n) (v + w)) =
      fun n ↦ pi0 μ D P x (denseSeq μ D P g n) v + pi0 μ D P x (denseSeq μ D P g n) w := by
    funext n; exact map_add _ v w
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

lemma fiberRepFun_smul (x : GoodSpec μ D P) (g : G) (c : ℂ) (v : FiberSpace x.1.1) :
    fiberRepFun μ D P x g (c • v) = c • fiberRepFun μ D P x g v := by
  have h1 := tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g) (c • v)
  have h2 := (tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g) v).const_smul c
  have hfun : (fun n ↦ pi0 μ D P x (denseSeq μ D P g n) (c • v)) =
      fun n ↦ c • pi0 μ D P x (denseSeq μ D P g n) v := by
    funext n; exact map_smul _ c v
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

lemma inner_fiberRepFun (x : GoodSpec μ D P) (g : G) (v w : FiberSpace x.1.1) :
    ⟪fiberRepFun μ D P x g v, fiberRepFun μ D P x g w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have hv := tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g) v
  have hw := tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g) w
  have hlim : Tendsto (fun n ↦ ⟪pi0 μ D P x (denseSeq μ D P g n) v,
      pi0 μ D P x (denseSeq μ D P g n) w⟫_ℂ) atTop
      (𝓝 ⟪fiberRepFun μ D P x g v, fiberRepFun μ D P x g w⟫_ℂ) :=
    hv.inner hw
  have hconst : (fun n ↦ ⟪pi0 μ D P x (denseSeq μ D P g n) v,
      pi0 μ D P x (denseSeq μ D P g n) w⟫_ℂ) = fun _ ↦ ⟪v, w⟫_ℂ := by
    funext n; exact inner_pi0 μ D P x _ v w
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma norm_fiberRepFun (x : GoodSpec μ D P) (g : G) (v : FiberSpace x.1.1) :
    ‖fiberRepFun μ D P x g v‖ = ‖v‖ := by
  have hsq : ‖fiberRepFun μ D P x g v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hre := congrArg (RCLike.re (K := ℂ)) (inner_fiberRepFun μ D P x g v v)
    simpa only [inner_self_eq_norm_sq] using hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma fiberRepFun_mul (x : GoodSpec μ D P) (g₁ g₂ : G) (v : FiberSpace x.1.1) :
    fiberRepFun μ D P x (g₁ * g₂) v = fiberRepFun μ D P x g₁ (fiberRepFun μ D P x g₂ v) := by
  let s₁ := denseSeq μ D P g₁
  let s₂ := denseSeq μ D P g₂
  have hmul_lim : Tendsto (fun n ↦ ((s₁ n * s₂ n : P.G0) : G)) atTop (𝓝 (g₁ * g₂)) :=
    (tendsto_denseSeq μ D P g₁).mul (tendsto_denseSeq μ D P g₂)
  have h1 := tendsto_pi0_fiberRepFun μ D P x hmul_lim v
  have h2 : Tendsto (fun n ↦ pi0 μ D P x (s₁ n * s₂ n) v) atTop
      (𝓝 (fiberRepFun μ D P x g₁ (fiberRepFun μ D P x g₂ v))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hA : Tendsto (fun n ↦ ‖pi0 μ D P x (s₂ n) v - fiberRepFun μ D P x g₂ v‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g₂) v)
    have hB : Tendsto (fun n ↦ ‖pi0 μ D P x (s₁ n) (fiberRepFun μ D P x g₂ v) -
        fiberRepFun μ D P x g₁ (fiberRepFun μ D P x g₂ v)‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g₁)
          (fiberRepFun μ D P x g₂ v))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hA.add hB)
    rw [pi0_mul]
    have hsplit : (pi0 μ D P x (s₁ n) * pi0 μ D P x (s₂ n)) v -
        fiberRepFun μ D P x g₁ (fiberRepFun μ D P x g₂ v) =
        pi0 μ D P x (s₁ n) (pi0 μ D P x (s₂ n) v - fiberRepFun μ D P x g₂ v) +
        (pi0 μ D P x (s₁ n) (fiberRepFun μ D P x g₂ v) -
          fiberRepFun μ D P x g₁ (fiberRepFun μ D P x g₂ v)) := by
      change pi0 μ D P x (s₁ n) (pi0 μ D P x (s₂ n) v) - _ = _
      rw [map_sub]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans_eq (by rw [norm_pi0_apply])
  exact tendsto_nhds_unique h1 h2

/-- Pointwise unitary fiber representation on `FiberSpace x.1.1` defined on every good spectral
point `x : GoodSpec μ D P`. -/
noncomputable def fiberRep (x : GoodSpec μ D P) :
    ContRepresentation ℂ G (FiberSpace x.1.1) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        LinearMap.mkContinuous
          { toFun := fiberRepFun μ D P x g
            map_add' := fiberRepFun_add μ D P x g
            map_smul' := fiberRepFun_smul μ D P x g }
          1 (fun v ↦ by
            change ‖fiberRepFun μ D P x g v‖ ≤ 1 * ‖v‖
            rw [one_mul, norm_fiberRepFun])
      map_one' := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        change fiberRepFun μ D P x ((1 : P.G0) : G) v = v
        rw [fiberRepFun_G0, pi0_one]
        rfl
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun v ↦
        fiberRepFun_mul μ D P x g₁ g₂ v }

@[simp]
lemma fiberRep_apply (x : GoodSpec μ D P) (g : G) (v : FiberSpace x.1.1) :
    fiberRep μ D P x g v = fiberRepFun μ D P x g v := rfl

lemma fiberRep_G0 (x : GoodSpec μ D P) (g : P.G0) :
    fiberRep μ D P x (g : G) = pi0 μ D P x g :=
  ContinuousLinearMap.ext fun v ↦ fiberRepFun_G0 μ D P x g v

lemma isUnitary_fiberRep (x : GoodSpec μ D P) : (fiberRep μ D P x).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map (fiberRep μ D P x)).mpr fun g v ↦
    norm_fiberRepFun μ D P x g v

lemma norm_sub_fiberRep_mul_approxOp_le (x : GoodSpec μ D P) (g₁ g₂ : G) (m : ℕ) :
    ‖(fiberRep μ D P x g₁ - fiberRep μ D P x g₂) * approxOp μ D P x m‖ ≤
      modL1 μ (P.uApprox m) (g₂⁻¹ * g₁) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (modL1_nonneg μ _ _) fun v ↦ ?_
  let s₁ := denseSeq μ D P g₁
  let s₂ := denseSeq μ D P g₂
  have h1 := tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g₁) (approxOp μ D P x m v)
  have h2 := tendsto_pi0_fiberRepFun μ D P x (tendsto_denseSeq μ D P g₂) (approxOp μ D P x m v)
  have hlhs : Tendsto (fun n ↦ ‖((pi0 μ D P x (s₁ n) - pi0 μ D P x (s₂ n)) *
      approxOp μ D P x m) v‖) atTop
      (𝓝 ‖((fiberRep μ D P x g₁ - fiberRep μ D P x g₂) * approxOp μ D P x m) v‖) := by
    exact (h1.sub h2).norm
  have hrhs : Tendsto (fun n ↦ modL1 μ (P.uApprox m) ((s₂ n : G)⁻¹ * (s₁ n : G)) * ‖v‖) atTop
      (𝓝 (modL1 μ (P.uApprox m) (g₂⁻¹ * g₁) * ‖v‖)) := by
    have hq : Tendsto (fun n ↦ (s₂ n : G)⁻¹ * (s₁ n : G)) atTop (𝓝 (g₂⁻¹ * g₁)) :=
      (tendsto_denseSeq μ D P g₂).inv.mul (tendsto_denseSeq μ D P g₁)
    exact ((continuous_modL1 μ (P.uApprox m)).continuousAt.tendsto.comp hq).mul_const ‖v‖
  refine le_of_tendsto_of_tendsto hlhs hrhs (.of_forall fun n ↦ ?_)
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (norm_sub_pi0_mul_approxOp_le μ D P x (s₁ n) (s₂ n) m)
      (norm_nonneg v))

lemma isStronglyContinuous_fiberRep (x : GoodSpec μ D P) :
    (fiberRep μ D P x).IsStronglyContinuous := by
  intro v
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hvw⟩ := exists_approxOp_lt μ D P x v hε
  have hδpos : 0 < ε / (3 * (‖v‖ + 1)) := by positivity
  have hcont_m : Continuous (fun g : G ↦ modL1 μ (P.uApprox m) (g₀⁻¹ * g)) :=
    (continuous_modL1 μ (P.uApprox m)).comp (continuous_const.mul continuous_id)
  have hnhds : {g : G | modL1 μ (P.uApprox m) (g₀⁻¹ * g) < ε / (3 * (‖v‖ + 1))} ∈ 𝓝 g₀ := by
    have h0 : modL1 μ (P.uApprox m) (g₀⁻¹ * g₀) = 0 := by rw [inv_mul_cancel, modL1_one]
    have hball : Metric.ball (0 : ℝ) (ε / (3 * (‖v‖ + 1))) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 hδpos
    have hpre := hcont_m.continuousAt.preimage_mem_nhds (by rwa [h0])
    filter_upwards [hpre] with g hg
    rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (modL1_nonneg μ _ _)] at hg
  filter_upwards [hnhds] with g hg
  rw [dist_eq_norm]
  exact norm_sub_isometry_lt_of_approx (fun w ↦ (isUnitary_fiberRep μ D P x).norm_map g w)
    (fun w ↦ (isUnitary_fiberRep μ D P x).norm_map g₀ w) hvw
    (norm_sub_fiberRep_mul_approxOp_le μ D P x g g₀ m) (modL1_nonneg μ _ _) hg

/-- Identification of the integrated fiber operator `ContRepresentation.integratedOp` on `P.A0 k`
with `fiberOp (leftConvOp μ (P.A0 k))`. -/
theorem integratedOp_fiberRep_eq_fiberOp (x : GoodSpec μ D P) (k : ℕ) :
    ContRepresentation.integratedOp (isUnitary_fiberRep μ D P x)
      (isStronglyContinuous_fiberRep μ D P x) μ (P.A0 k) =
      fiberOp μ D P x.1.1 (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k) x.1.2 := by
  let I : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 :=
    ContRepresentation.integratedOp (isUnitary_fiberRep μ D P x)
      (isStronglyContinuous_fiberRep μ D P x) μ (P.A0 k)
  let F : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 :=
    fiberOp μ D P x.1.1 (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k) x.1.2
  have hprod_zero : ∀ m : ℕ, (I - F) * approxOp μ D P x m = 0 := by
    intro m
    refine norm_le_zero_iff.mp ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    let N := riemannCard μ D P k m n
    let E := riemannSet μ D P k m n
    let gS := riemannSample μ D P k m n
    let M := riemannBound μ D P k m n
    obtain ⟨_, hM, hEm, hEd, hEu, hbd⟩ := riemannSpec μ D P k m n
    let R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := riemannOp μ D P k m n
    let Rf : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 :=
      fiberOp μ D P x.1.1 R (riemannOp_mem_opStarAlg μ D P k m n) x.1.2
    have hRf_sum : Rf = ∑ r : Fin N,
        (((μ (E r)).toReal : ℂ) * P.A0 k (gS r : G)) •
          (fiberRep μ D P x (gS r : G) : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1) := by
      have heq_R : R = ∑ r : Fin N,
          (((μ (E r)).toReal : ℂ) * P.A0 k (gS r : G)) •
            (leftRegularRep μ (gS r : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := rfl
      have h1 := fiberOp_eq_sum_of_eq_sum μ D P x.1.1 Finset.univ
        (fun r : Fin N ↦ (((μ (E r)).toReal : ℂ) * P.A0 k (gS r : G)))
        (fun r : Fin N ↦ (leftRegularRep μ (gS r : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
        (fun r ↦ leftRegularRep_mem_opStarAlg μ D P (gS r))
        (riemannOp_mem_opStarAlg μ D P k m n) heq_R
        (good_bound_riemannOp x.2 k m n)
        (fun r _ ↦ good_bound_leftRegularRep x.2 (gS r))
      dsimp only [Rf]
      rw [h1]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [fiberRep_G0 μ D P x (gS r)]
      rfl
    have hK_fin : μ (tsupport (P.A0 k : G → ℂ)) ≠ ⊤ :=
      (P.A0 k).hasCompactSupport.measure_lt_top.ne
    let δ : ℝ := 1 / (((n : ℝ) + 1) * ((μ (tsupport (P.A0 k : G → ℂ))).toReal + 1))
    have hδ_mul : δ * (μ (tsupport (P.A0 k : G → ℂ))).toReal ≤ 1 / ((n : ℝ) + 1) := by
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (μ (tsupport (P.A0 k : G → ℂ))).toReal + 1 := by positivity
      calc δ * (μ (tsupport (P.A0 k : G → ℂ))).toReal
          ≤ δ * ((μ (tsupport (P.A0 k : G → ℂ))).toReal + 1) :=
            mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one _)) (by positivity)
        _ = 1 / ((n : ℝ) + 1) := by dsimp [δ]; field_simp [hpos1.ne', hpos2.ne']
    have hIR : ‖(I - Rf) * approxOp μ D P x m‖ ≤ 1 / ((n : ℝ) + 1) := by
      have h1 := norm_integratedOp_sub_riemannSum_le μ (isUnitary_fiberRep μ D P x)
        (isStronglyContinuous_fiberRep μ D P x) (P.A0 k) (P.uApprox m) hM (by positivity)
        hEm hEd hEu hbd (approxOp μ D P x m)
        ((norm_approxOp_le_one μ D P x m).trans_eq (integral_norm_uApprox μ D P m).symm)
        (fun a b ↦ norm_sub_fiberRep_mul_approxOp_le μ D P x a b m)
      have hcomp : (I - Rf) * approxOp μ D P x m =
          (I - ∑ r : Fin N, ((μ (E r)).toReal : ℂ) • P.A0 k (gS r : G) •
            (fiberRep μ D P x (gS r : G) : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1)).comp
            (approxOp μ D P x m) := by
        rw [hRf_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun r _ ↦ mul_smul _ _ _
      rw [hcomp]
      exact h1.trans hδ_mul
    have hFR : ‖(F - Rf) * approxOp μ D P x m‖ ≤ 1 / ((n : ℝ) + 1) := by
      have hsub : F - Rf = fiberOp μ D P x.1.1 (leftConvOp μ (P.A0 k) - R)
          ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
            (riemannOp_mem_opStarAlg μ D P k m n)) x.1.2 :=
        (fiberOp_sub_of_mem μ D P x.1.1 (leftConvOp_mem_opStarAlg μ D P k)
          (riemannOp_mem_opStarAlg μ D P k m n)
          (good_bound_leftConvOp x.2 k) (good_bound_riemannOp x.2 k m n)
          (good_bound_sub_riemannOp x.2 k m n)).symm
      have hmul : (F - Rf) * approxOp μ D P x m =
          fiberOp μ D P x.1.1 ((leftConvOp μ (P.A0 k) - R) * leftConvOp μ (P.A0 (2 * m)))
            ((opStarAlg μ D P).mul_mem
              ((opStarAlg μ D P).sub_mem (leftConvOp_mem_opStarAlg μ D P k)
                (riemannOp_mem_opStarAlg μ D P k m n))
              (leftConvOp_mem_opStarAlg μ D P (2 * m))) x.1.2 := by
        rw [hsub]
        exact (good_mulCompat_sub_riemannOp x.2 k m n).symm
      rw [hmul]
      refine (norm_fiberOp_le μ D P x.1.1 _ _ _).trans ?_
      rw [P.A0_even m]
      exact norm_leftConvOp_sub_riemannOp_mul_le μ D P k m n
    have hsplit : (I - F) * approxOp μ D P x m =
        (I - Rf) * approxOp μ D P x m - (F - Rf) * approxOp μ D P x m := by
      simp only [sub_mul]; abel
    rw [hsplit]
    calc ‖(I - Rf) * approxOp μ D P x m - (F - Rf) * approxOp μ D P x m‖
        ≤ ‖(I - Rf) * approxOp μ D P x m‖ + ‖(F - Rf) * approxOp μ D P x m‖ :=
          norm_sub_le _ _
      _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_le_add hIR hFR
      _ ≤ ε := by linarith
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h0 : ∀ m : ℕ, (I - F) (approxOp μ D P x (uSub μ D P x.1.1 m) v) = 0 := fun m ↦
    congrArg (fun T : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 ↦ T v)
      (hprod_zero (uSub μ D P x.1.1 m))
  have hlim : Tendsto (fun m ↦ (I - F) (approxOp μ D P x (uSub μ D P x.1.1 m) v))
      atTop (𝓝 ((I - F) v)) :=
    ((I - F).continuous.tendsto v).comp (tendsto_approxOp_uSub μ D P x v)
  have hconst : (fun m ↦ (I - F) (approxOp μ D P x (uSub μ D P x.1.1 m) v)) = fun _ ↦ 0 :=
    funext h0
  rw [hconst] at hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- Every fiber representation `fiberRep μ D P x` on `GoodSpec μ D P` is an irreducible unitary
representation of `G`. -/
theorem isIrreducibleUnitary_fiberRep (x : GoodSpec μ D P) :
    (fiberRep μ D P x).IsIrreducibleUnitary := by
  have hnt : Nontrivial (FiberSpace x.1.1) := by
    refine ⟨⟨fiberVec x.1.1 (dimIdxZero x.1.1), 0, fun h0 ↦ ?_⟩⟩
    have hn := norm_fiberVec x.1.1 (dimIdxZero x.1.1)
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨hnt, isUnitary_fiberRep μ D P x, fun T hTcomm ↦ ?_⟩
  have hcomm_pi0 : ∀ g : P.G0,
      T ∘L pi0 μ D P x g = pi0 μ D P x g ∘L T := fun g ↦ by
    rw [← fiberRep_G0 μ D P x g]
    exact hTcomm (g : G)
  have hcomm_rank : ∀ i j : DimIdx x.1.1,
      T ∘L rankOneOp x.1.1 i j = rankOneOp x.1.1 i j ∘L T := by
    intro i j
    have hcomm_unit : ∀ m : ℕ,
        T ∘L fiberOp μ D P x.1.1 (unitSeq μ D P x.1.1 i j m)
          (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) x.1.2 =
        fiberOp μ D P x.1.1 (unitSeq μ D P x.1.1 i j m)
          (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) x.1.2 ∘L T := by
      intro m
      obtain ⟨s, c, heq⟩ := exists_finset_sum_of_mem_groupStarAlg μ D P
        (unitSeq_mem_groupStarAlg μ D P x.1.1 i j m)
      have hsum := fiberOp_eq_sum_of_eq_sum μ D P x.1.1 s c
        (fun g : P.G0 ↦ (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
        (fun g ↦ leftRegularRep_mem_opStarAlg μ D P g)
        (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) heq
        (good_bound_unitSeq x.2 i j m)
        (fun g _ ↦ good_bound_leftRegularRep x.2 g)
      rw [hsum]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      congr 1
      exact congrArg (fun S : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 ↦ S v) (hcomm_pi0 g)
    have hstrong : ∀ v : FiberSpace x.1.1,
        Tendsto (fun m ↦ fiberOp μ D P x.1.1 (unitSeq μ D P x.1.1 i j m)
          (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) x.1.2 v)
          atTop (𝓝 (rankOneOp x.1.1 i j v)) := fun v ↦
      tendsto_of_tendsto_fiberVec_of_norm_le x.1.1
        (fun m ↦ fiberOp μ D P x.1.1 (unitSeq μ D P x.1.1 i j m)
          (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) x.1.2)
        (rankOneOp x.1.1 i j) 1
        (fun m ↦ (norm_fiberOp_le μ D P x.1.1 _ _ _).trans
          (norm_unitSeq_le μ D P x.1.1 i j m))
        (fun k ↦ good_tendsto_unitSeq x.2 i j k) v
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hlhs : Tendsto (fun m ↦ T (fiberOp μ D P x.1.1 (unitSeq μ D P x.1.1 i j m)
        (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) x.1.2 v)) atTop
        (𝓝 (T (rankOneOp x.1.1 i j v))) :=
      (T.continuous.tendsto _).comp (hstrong v)
    have hrhs : Tendsto (fun m ↦ fiberOp μ D P x.1.1 (unitSeq μ D P x.1.1 i j m)
        (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) x.1.2 (T v)) atTop
        (𝓝 (rankOneOp x.1.1 i j (T v))) := hstrong (T v)
    have hfun : (fun m ↦ T (fiberOp μ D P x.1.1 (unitSeq μ D P x.1.1 i j m)
        (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) x.1.2 v)) =
        fun m ↦ fiberOp μ D P x.1.1 (unitSeq μ D P x.1.1 i j m)
          (unitSeq_mem_opStarAlg μ D P x.1.1 i j m) x.1.2 (T v) := funext fun m ↦
      congrArg (fun S : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 ↦ S v) (hcomm_unit m)
    rw [hfun] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  exact eq_smul_id_of_comm_rankOneOp x.1.1 hcomm_rank

/-- Explicit linear equivalence `FiberSpace (some n) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)` for dimension
comparison across Type `I_d` summands. -/
noncomputable def fiberSpaceSomeEquiv (n : ℕ) :
    FiberSpace (some n) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  let toDim : Fin (n + 1) → DimIdx (some n) := fun i ↦ i
  let ofDim : DimIdx (some n) → Fin (n + 1) := fun i ↦ i
  { toFun := fun v i ↦ ⟪fiberBasis (some n) (toDim i), v⟫_ℂ
    invFun := fun f ↦ ∑ j : Fin (n + 1), f j • fiberBasis (some n) (toDim j)
    map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
    map_smul' := fun _ _ ↦ funext fun _ ↦ inner_smul_right _ _ _
    left_inv := fun v ↦ by
      ext i
      rw [← inner_fiberVec_left (some n) i, ← inner_fiberVec_left (some n) i,
        ← fiberBasis_apply (some n) i, inner_sum, Finset.sum_eq_single (ofDim i)]
      · have h1 : toDim (ofDim i) = i := rfl
        rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K,
          (fiberBasis (some n)).orthonormal.1 i]
        simp [h1]
      · intro j _ hji
        have hne : i ≠ toDim j := fun h ↦ hji (congrArg ofDim h.symm)
        rw [inner_smul_right, (fiberBasis (some n)).orthonormal.2 hne, mul_zero]
      · intro hni; exact (hni (Finset.mem_univ (ofDim i))).elim
    right_inv := fun f ↦ by
      funext i
      dsimp only
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
          (fiberBasis (some n)).orthonormal.1 (toDim i)]
        simp
      · intro j _ hji
        have hne : toDim i ≠ toDim j := fun h ↦ hji (congrArg ofDim h.symm)
        rw [inner_smul_right, (fiberBasis (some n)).orthonormal.2 hne, mul_zero]
      · intro hni; exact (hni (Finset.mem_univ i)).elim }

lemma finiteDimensional_fiberSpace_some (n : ℕ) :
    FiniteDimensional ℂ (FiberSpace (some n)) :=
  (fiberSpaceSomeEquiv n).symm.finiteDimensional

lemma finrank_fiberSpace_some (n : ℕ) :
    Module.finrank ℂ (FiberSpace (some n)) = n + 1 := by
  have h1 := (fiberSpaceSomeEquiv n).finrank_eq
  simpa only [Module.finrank_pi, Fintype.card_fin] using h1

lemma not_finiteDimensional_fiberSpace_none :
    ¬ FiniteDimensional ℂ (FiberSpace none) := by
  intro hfin
  let m : ℕ := Module.finrank ℂ (FiberSpace none) + 1
  let toDim : ℕ → DimIdx none := fun k ↦ k
  have horth : Orthonormal ℂ (fun k : Fin m ↦ fiberBasis none (toDim k.val)) :=
    ⟨fun k ↦ (fiberBasis none).orthonormal.1 (toDim k.val), fun i j hij ↦
      (fiberBasis none).orthonormal.2 fun h ↦ hij (Fin.ext h)⟩
  have hcard := horth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

lemma eq_of_linearIsometryEquiv_fiberSpace {d₁ d₂ : Option ℕ}
    (U : FiberSpace d₁ ≃ₗᵢ[ℂ] FiberSpace d₂) : d₁ = d₂ := by
  cases d₁ with
  | none =>
    cases d₂ with
    | none => rfl
    | some n₂ =>
      have _ := finiteDimensional_fiberSpace_some n₂
      exact absurd U.toLinearEquiv.symm.finiteDimensional not_finiteDimensional_fiberSpace_none
  | some n₁ =>
    cases d₂ with
    | none =>
      have _ := finiteDimensional_fiberSpace_some n₁
      exact absurd U.toLinearEquiv.finiteDimensional not_finiteDimensional_fiberSpace_none
    | some n₂ =>
      have h1 := U.toLinearEquiv.finrank_eq
      rw [finrank_fiberSpace_some n₁, finrank_fiberSpace_some n₂] at h1
      exact congrArg some (Nat.succ.inj h1)

/-- Distinct points of `GoodSpec μ D P` yield unitarily inequivalent irreducible fiber
representations. -/
theorem not_isUnitarilyEquiv_fiberRep {x₁ x₂ : GoodSpec μ D P} (hne : x₁ ≠ x₂) :
    ¬ (fiberRep μ D P x₁).IsUnitarilyEquiv (fiberRep μ D P x₂) := by
  rintro ⟨U, hU⟩
  have hd : x₁.1.1 = x₂.1.1 := eq_of_linearIsometryEquiv_fiberSpace U
  rcases x₁ with ⟨⟨d₁, ω₁⟩, h₁⟩
  rcases x₂ with ⟨⟨d₂, ω₂⟩, h₂⟩
  dsimp only at hd
  subst hd
  have hU_pi0 : ∀ (g : P.G0) (v : FiberSpace d₁),
      U (pi0 μ D P ⟨⟨d₁, ω₁⟩, h₁⟩ g v) = pi0 μ D P ⟨⟨d₁, ω₂⟩, h₂⟩ g (U v) := fun g v ↦ by
    rw [← fiberRep_G0 μ D P ⟨⟨d₁, ω₁⟩, h₁⟩ g, ← fiberRep_G0 μ D P ⟨⟨d₁, ω₂⟩, h₂⟩ g]
    exact hU (g : G) v
  have hω_eq_gen : ∀ n : ℕ, ω₁ (centerGenSeq μ D P d₁ n) = ω₂ (centerGenSeq μ D P d₁ n) := by
    intro n
    let v₀ : FiberSpace d₁ := fiberVec d₁ (dimIdxZero d₁)
    have hU_gen : ∀ m : ℕ,
        U (fiberOp μ D P d₁ (genSeq μ D P d₁ n m) (genSeq_mem_opStarAlg μ D P d₁ n m) ω₁ v₀) =
        fiberOp μ D P d₁ (genSeq μ D P d₁ n m) (genSeq_mem_opStarAlg μ D P d₁ n m) ω₂ (U v₀) := by
      intro m
      obtain ⟨s, c, heq⟩ := exists_finset_sum_of_mem_groupStarAlg μ D P
        (genSeq_mem_groupStarAlg μ D P d₁ n m)
      have hsum₁ := fiberOp_eq_sum_of_eq_sum μ D P d₁ s c
        (fun g : P.G0 ↦ (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
        (fun g ↦ leftRegularRep_mem_opStarAlg μ D P g)
        (genSeq_mem_opStarAlg μ D P d₁ n m) heq
        (good_bound_genSeq h₁ n m) (fun g _ ↦ good_bound_leftRegularRep h₁ g)
      have hsum₂ := fiberOp_eq_sum_of_eq_sum μ D P d₁ s c
        (fun g : P.G0 ↦ (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
        (fun g ↦ leftRegularRep_mem_opStarAlg μ D P g)
        (genSeq_mem_opStarAlg μ D P d₁ n m) heq
        (good_bound_genSeq h₂ n m) (fun g _ ↦ good_bound_leftRegularRep h₂ g)
      rw [hsum₁, hsum₂]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        map_sum, map_smul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      congr 1
      exact hU_pi0 g v₀
    have hlhs : Tendsto (fun m ↦ U (fiberOp μ D P d₁ (genSeq μ D P d₁ n m)
        (genSeq_mem_opStarAlg μ D P d₁ n m) ω₁ v₀)) atTop
        (𝓝 (ω₁ (centerGenSeq μ D P d₁ n) • U v₀)) := by
      have hlim := (U.continuous.tendsto _).comp (good_tendsto_genSeq h₁ n (dimIdxZero d₁))
      simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply, map_smul] using hlim
    have hrhs : Tendsto (fun m ↦ fiberOp μ D P d₁ (genSeq μ D P d₁ n m)
        (genSeq_mem_opStarAlg μ D P d₁ n m) ω₂ (U v₀)) atTop
        (𝓝 (ω₂ (centerGenSeq μ D P d₁ n) • U v₀)) := by
      have hlim := tendsto_of_tendsto_fiberVec_of_norm_le d₁
        (fun m ↦ fiberOp μ D P d₁ (genSeq μ D P d₁ n m) (genSeq_mem_opStarAlg μ D P d₁ n m) ω₂)
        (ω₂ (centerGenSeq μ D P d₁ n) • ContinuousLinearMap.id ℂ (FiberSpace d₁))
        ‖(centerGenSeq μ D P d₁ n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖
        (fun m ↦ (norm_fiberOp_le μ D P d₁ _ _ _).trans (norm_genSeq_le μ D P d₁ n m))
        (fun k ↦ good_tendsto_genSeq h₂ n k) (U v₀)
      simpa only [smul_apply, ContinuousLinearMap.id_apply] using hlim
    rw [funext hU_gen] at hlhs
    have hsmul_eq := tendsto_nhds_unique hlhs hrhs
    have hUv_ne : U v₀ ≠ 0 := by
      intro h0
      have hn : ‖U v₀‖ = 1 := by rw [U.norm_map, norm_fiberVec]
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    exact smul_left_injective ℂ hUv_ne hsmul_eq
  have hω_eq : ω₁ = ω₂ := by
    have hcont₁ : Continuous (fun a : centerAlg μ D P d₁ ↦ CenterSpec.toChar μ D P ω₁ a) :=
      map_continuous (CenterSpec.toChar μ D P ω₁)
    have hcont₂ : Continuous (fun a : centerAlg μ D P d₁ ↦ CenterSpec.toChar μ D P ω₂ a) :=
      map_continuous (CenterSpec.toChar μ D P ω₂)
    have hfun : (fun a : centerAlg μ D P d₁ ↦ CenterSpec.toChar μ D P ω₁ a) =
        fun a : centerAlg μ D P d₁ ↦ CenterSpec.toChar μ D P ω₂ a :=
      hcont₁.ext_on (denseRange_centerGenSeq μ D P d₁) hcont₂
        (by rintro _ ⟨n, rfl⟩; exact hω_eq_gen n)
    exact DFunLike.ext (CenterSpec.toChar μ D P ω₁) (CenterSpec.toChar μ D P ω₂) (congrFun hfun)
  subst hω_eq
  exact hne rfl

end FiberRepresentation

/-! ### Universe-Lifted Fiber Representations and Measurable Bundle Structure -/

section LiftedMeasurableBundle

/-- Conjugate a bounded operator on `FiberSpace d` across `liftEquiv.{v} d` to
`LiftedFiber.{v} d`. -/
noncomputable def liftOp (d : Option ℕ) (T : FiberSpace d →L[ℂ] FiberSpace d) :
    LiftedFiber.{v} d →L[ℂ] LiftedFiber.{v} d :=
  ((liftEquiv.{v} d).toLinearIsometry.toContinuousLinearMap).comp
    (T.comp ((liftEquiv.{v} d).symm.toLinearIsometry.toContinuousLinearMap))

@[simp]
lemma liftOp_apply (d : Option ℕ) (T : FiberSpace d →L[ℂ] FiberSpace d) (y : LiftedFiber.{v} d) :
    liftOp.{v} d T y = liftEquiv.{v} d (T ((liftEquiv.{v} d).symm y)) := rfl

@[simp]
lemma liftOp_one (d : Option ℕ) :
    liftOp.{v} d (1 : FiberSpace d →L[ℂ] FiberSpace d) = 1 :=
  ContinuousLinearMap.ext fun y ↦ (liftEquiv.{v} d).apply_symm_apply y

lemma liftOp_mul (d : Option ℕ) (S T : FiberSpace d →L[ℂ] FiberSpace d) :
    liftOp.{v} d (S * T) = liftOp.{v} d S * liftOp.{v} d T :=
  ContinuousLinearMap.ext fun y ↦ by
    change liftEquiv.{v} d (S (T ((liftEquiv.{v} d).symm y))) =
      liftEquiv.{v} d (S ((liftEquiv.{v} d).symm
        (liftEquiv.{v} d (T ((liftEquiv.{v} d).symm y)))))
    rw [(liftEquiv.{v} d).symm_apply_apply]

lemma liftOp_add (d : Option ℕ) (S T : FiberSpace d →L[ℂ] FiberSpace d) :
    liftOp.{v} d (S + T) = liftOp.{v} d S + liftOp.{v} d T :=
  ContinuousLinearMap.ext fun y ↦ by
    simp only [liftOp_apply, add_apply, map_add]

lemma liftOp_sub (d : Option ℕ) (S T : FiberSpace d →L[ℂ] FiberSpace d) :
    liftOp.{v} d (S - T) = liftOp.{v} d S - liftOp.{v} d T :=
  ContinuousLinearMap.ext fun y ↦ by
    simp only [liftOp_apply, sub_apply, map_sub]

lemma liftOp_smul (d : Option ℕ) (c : ℂ) (T : FiberSpace d →L[ℂ] FiberSpace d) :
    liftOp.{v} d (c • T) = c • liftOp.{v} d T :=
  ContinuousLinearMap.ext fun y ↦ by
    simp only [liftOp_apply, smul_apply, map_smul]

lemma inner_liftOp_liftedFiberBasis (d : Option ℕ) (T : FiberSpace d →L[ℂ] FiberSpace d)
    (i j : DimIdx d) :
    ⟪liftedFiberBasis.{v} d i, liftOp.{v} d T (liftedFiberBasis.{v} d j)⟫_ℂ =
      ⟪fiberVec d i, T (fiberVec d j)⟫_ℂ := by
  rw [liftedFiberBasis_apply, liftedFiberBasis_apply, liftOp_apply,
    (liftEquiv.{v} d).symm_apply_apply, (liftEquiv.{v} d).inner_map_map]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

/-- Universe-lifted irreducible unitary fiber representation on `LiftedFiber.{v} x.1.1`. -/
noncomputable def liftedFiberRep (x : GoodSpec μ D P) :
    ContRepresentation ℂ G (LiftedFiber.{v} x.1.1) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ liftOp.{v} x.1.1 (fiberRep μ D P x g)
      map_one' := by rw [map_one, liftOp_one]
      map_mul' := fun g₁ g₂ ↦ by rw [map_mul, liftOp_mul] }

@[simp]
lemma liftedFiberRep_apply (x : GoodSpec μ D P) (g : G) (y : LiftedFiber.{v} x.1.1) :
    liftedFiberRep.{u, v} μ D P x g y =
      liftEquiv.{v} x.1.1 (fiberRep μ D P x g ((liftEquiv.{v} x.1.1).symm y)) := rfl

lemma isUnitarilyEquiv_fiberRep_lifted (x : GoodSpec μ D P) :
    (fiberRep μ D P x).IsUnitarilyEquiv (liftedFiberRep.{u, v} μ D P x) :=
  ⟨liftEquiv.{v} x.1.1, fun g v ↦ by
    rw [liftedFiberRep_apply, (liftEquiv.{v} x.1.1).symm_apply_apply]⟩

lemma isUnitary_liftedFiberRep (x : GoodSpec μ D P) :
    (liftedFiberRep.{u, v} μ D P x).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map (liftedFiberRep.{u, v} μ D P x)).mpr fun g y ↦ by
    rw [liftedFiberRep_apply, (liftEquiv.{v} x.1.1).norm_map,
      (isUnitary_fiberRep μ D P x).norm_map, (liftEquiv.{v} x.1.1).symm.norm_map]

lemma isStronglyContinuous_liftedFiberRep (x : GoodSpec μ D P) :
    (liftedFiberRep.{u, v} μ D P x).IsStronglyContinuous := fun y ↦
  (liftEquiv.{v} x.1.1).continuous.comp
    (isStronglyContinuous_fiberRep μ D P x ((liftEquiv.{v} x.1.1).symm y))

lemma isIrreducibleUnitary_liftedFiberRep (x : GoodSpec μ D P) :
    (liftedFiberRep.{u, v} μ D P x).IsIrreducibleUnitary := by
  obtain ⟨hnt, _, hschur⟩ := isIrreducibleUnitary_fiberRep μ D P x
  refine ⟨(liftEquiv.{v} x.1.1).symm.toEquiv.nontrivial, isUnitary_liftedFiberRep.{u, v} μ D P x,
    fun T hT ↦ ?_⟩
  let S : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 :=
    ((liftEquiv.{v} x.1.1).symm.toLinearIsometry.toContinuousLinearMap).comp
      (T.comp ((liftEquiv.{v} x.1.1).toLinearIsometry.toContinuousLinearMap))
  have hS : ∀ g : G, S ∘L fiberRep μ D P x g = fiberRep μ D P x g ∘L S := fun g ↦
    ContinuousLinearMap.ext fun v ↦ by
      have hg := congrArg (fun A : LiftedFiber.{v} x.1.1 →L[ℂ] LiftedFiber.{v} x.1.1 ↦
        (liftEquiv.{v} x.1.1).symm (A (liftEquiv.{v} x.1.1 v))) (hT g)
      simpa only [S, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, liftedFiberRep_apply,
        (liftEquiv.{v} x.1.1).symm_apply_apply] using hg
  obtain ⟨c, hc⟩ := hschur S hS
  refine ⟨c, ContinuousLinearMap.ext fun y ↦ ?_⟩
  have hy := congrArg (fun A : FiberSpace x.1.1 →L[ℂ] FiberSpace x.1.1 ↦
    liftEquiv.{v} x.1.1 (A ((liftEquiv.{v} x.1.1).symm y))) hc
  simpa only [S, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, (liftEquiv.{v} x.1.1).apply_symm_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul] using hy

lemma not_isUnitarilyEquiv_liftedFiberRep {x₁ x₂ : GoodSpec μ D P} (hne : x₁ ≠ x₂) :
    ¬ (liftedFiberRep.{u, v} μ D P x₁).IsUnitarilyEquiv (liftedFiberRep.{u, v} μ D P x₂) := by
  rintro ⟨U, hU⟩
  refine not_isUnitarilyEquiv_fiberRep μ D P hne
    ⟨(liftEquiv.{v} x₁.1.1).trans (U.trans (liftEquiv.{v} x₂.1.1).symm), fun g v ↦ ?_⟩
  have h := hU g (liftEquiv.{v} x₁.1.1 v)
  simp only [LinearIsometryEquiv.trans_apply, liftedFiberRep_apply,
    (liftEquiv.{v} x₁.1.1).symm_apply_apply] at h ⊢
  rw [h, (liftEquiv.{v} x₂.1.1).symm_apply_apply]

lemma integratedOp_liftedFiberRep_eq (x : GoodSpec μ D P) (f : C_c(G, ℂ)) :
    ContRepresentation.integratedOp (isUnitary_liftedFiberRep.{u, v} μ D P x)
      (isStronglyContinuous_liftedFiberRep.{u, v} μ D P x) μ f =
      liftOp.{v} x.1.1 (ContRepresentation.integratedOp (isUnitary_fiberRep μ D P x)
        (isStronglyContinuous_fiberRep μ D P x) μ f) :=
  ContinuousLinearMap.ext fun y ↦ by
    rw [ContRepresentation.integratedOp_apply, liftOp_apply, ContRepresentation.integratedOp_apply]
    have hint : Integrable (fun g : G ↦
        f g • fiberRep μ D P x g ((liftEquiv.{v} x.1.1).symm y)) μ :=
      (f.continuous.smul (isStronglyContinuous_fiberRep μ D P x _)).integrable_of_hasCompactSupport
        f.hasCompactSupport.smul_right
    have hcomm := ((liftEquiv.{v} x.1.1).toLinearIsometry.toContinuousLinearMap).integral_comp_comm
      hint
    change _ = (liftEquiv.{v} x.1.1).toLinearIsometry.toContinuousLinearMap
      (∫ g : G, f g • fiberRep μ D P x g ((liftEquiv.{v} x.1.1).symm y) ∂μ)
    rw [← hcomm]
    congr 1

lemma integratedOp_liftedFiberRep_A0 (x : GoodSpec μ D P) (k : ℕ) :
    ContRepresentation.integratedOp (isUnitary_liftedFiberRep.{u, v} μ D P x)
      (isStronglyContinuous_liftedFiberRep.{u, v} μ D P x) μ (P.A0 k) =
      liftOp.{v} x.1.1 (fiberOp μ D P x.1.1 (leftConvOp μ (P.A0 k))
        (leftConvOp_mem_opStarAlg μ D P k) x.1.2) := by
  rw [integratedOp_liftedFiberRep_eq.{u, v} μ D P x (P.A0 k),
    integratedOp_fiberRep_eq_fiberOp μ D P x k]

/-- Canonical countable spanning vector sequence in `LiftedFiber.{v} d` (padded by `0` beyond
dimension `k + 1` when `d = some k`). -/
noncomputable def fiberFundVec : (d : Option ℕ) → ℕ → LiftedFiber.{v} d
  | some k, n => if h : n < k + 1 then liftedFiberBasis.{v} (some k) ⟨n, h⟩ else 0
  | none, n => liftedFiberBasis.{v} none n

lemma fiberFundVec_dimIdxNat : ∀ (d : Option ℕ) (i : DimIdx d),
    fiberFundVec.{v} d (dimIdxNat d i) = liftedFiberBasis.{v} d i
  | none, _ => rfl
  | some k, i => by
    let j : Fin (k + 1) := i
    change (if h : j.val < k + 1 then liftedFiberBasis.{v} (some k) ⟨j.val, h⟩ else 0) =
      liftedFiberBasis.{v} (some k) j
    simp only [j.2, ↓reduceDIte, Fin.eta]

/-- Fundamental measurable sequence on `GoodSpec μ D P` with fibers `LiftedFiber.{v} x.1.1`. -/
noncomputable def fiberFundSeq (n : ℕ) (x : GoodSpec μ D P) : LiftedFiber.{v} x.1.1 :=
  fiberFundVec.{v} x.1.1 n

lemma measurableSet_fst_eq (d : Option ℕ) :
    MeasurableSet {x : TotalSpec μ D P | x.1 = d} := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro d'
  change MeasurableSet (Sigma.mk d' ⁻¹' {x : TotalSpec μ D P | x.1 = d})
  by_cases h : d' = d
  · subst h
    have hpre : Sigma.mk d' ⁻¹' {x : TotalSpec μ D P | x.1 = d'} = Set.univ := by ext; simp
    rw [hpre]; exact MeasurableSet.univ
  · have hpre : Sigma.mk d' ⁻¹' {x : TotalSpec μ D P | x.1 = d} = ∅ := by ext; simp [h]
    rw [hpre]; exact MeasurableSet.empty

lemma measurable_inner_fiberRep_basis (d : Option ℕ) (g : G) (i j : DimIdx d) :
    Measurable (fun y : {ω : CenterSpec μ D P d // ω ∈ goodFiberSet μ D P d} ↦
      ⟪fiberVec d i, fiberRep μ D P ⟨⟨d, y.1⟩, y.2⟩ g (fiberVec d j)⟫_ℂ) := by
  refine measurable_of_tendsto_metrizable (f := fun n y ↦
      ⟪fiberVec d i, fiberOp μ D P d (leftRegularRep μ (denseSeq μ D P g n : G))
        (leftRegularRep_mem_opStarAlg μ D P (denseSeq μ D P g n)) y.1 (fiberVec d j)⟫_ℂ)
    (fun n ↦ (measurable_fiberOp_entry μ D P d (leftRegularRep μ (denseSeq μ D P g n : G))
      (leftRegularRep_mem_opStarAlg μ D P (denseSeq μ D P g n)) i j).comp
      measurable_subtype_coe) ?_
  refine tendsto_pi_nhds.mpr fun y ↦ ?_
  have hlim := tendsto_pi0_fiberRepFun μ D P ⟨⟨d, y.1⟩, y.2⟩ (tendsto_denseSeq μ D P g)
    (fiberVec d j)
  exact tendsto_const_nhds.inner hlim

/-- Pullback of `fiberFundSeq` along any measurable map `ι : Y → GoodSpec μ D P` is a fundamental
measurable sequence on the pulled-back Hilbert bundle. -/
theorem isFundamentalMeasurableSeq_fiberFundSeq_comp {Y : Type*} [MeasurableSpace Y]
    (ι : Y → GoodSpec μ D P) (hι : Measurable ι) :
    MeasureTheory.IsFundamentalMeasurableSeq (fun n y ↦ fiberFundSeq.{u, v} μ D P n (ι y)) := by
  classical
  refine ⟨fun y ↦ ?_, fun m n U _ ↦ ?_⟩
  · have hsub : Set.range (liftedFiberBasis.{v} (ι y).1.1) ⊆
        Set.range (fun k : ℕ ↦ fiberFundSeq.{u, v} μ D P k (ι y)) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨dimIdxNat (ι y).1.1 i, fiberFundVec_dimIdxNat.{v} (ι y).1.1 i⟩
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr <| top_unique <|
      (liftedFiberBasis.{v} (ι y).1.1).dense_span.symm.trans_le
        (Submodule.topologicalClosure_mono (Submodule.span_mono hsub))
  · have hpre : (fun y : Y ↦
          ⟪fiberFundSeq.{u, v} μ D P m (ι y), fiberFundSeq.{u, v} μ D P n (ι y)⟫_ℂ) ⁻¹' U =
        ⋃ d : Option ℕ, if ⟪fiberFundVec.{v} d m, fiberFundVec.{v} d n⟫_ℂ ∈ U then
          (fun y : Y ↦ (ι y).1) ⁻¹' {x : TotalSpec μ D P | x.1 = d} else ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hy
        refine ⟨(ι y).1.1, ?_⟩
        have hmem : ⟪fiberFundVec.{v} (ι y).1.1 m, fiberFundVec.{v} (ι y).1.1 n⟫_ℂ ∈ U := hy
        simp only [hmem, ↓reduceIte]
        rfl
      · rintro ⟨d, hd⟩
        by_cases hmem : ⟪fiberFundVec.{v} d m, fiberFundVec.{v} d n⟫_ℂ ∈ U
        · simp only [hmem, ↓reduceIte] at hd
          have hd' : (ι y).1.1 = d := hd
          change ⟪fiberFundVec.{v} (ι y).1.1 m, fiberFundVec.{v} (ι y).1.1 n⟫_ℂ ∈ U
          rw [hd']
          exact hmem
        · simp only [hmem, ↓reduceIte] at hd
          exact False.elim hd
    rw [hpre]
    refine MeasurableSet.iUnion fun d ↦ ?_
    by_cases hmem : ⟪fiberFundVec.{v} d m, fiberFundVec.{v} d n⟫_ℂ ∈ U
    · simp only [hmem, ↓reduceIte]
      exact (measurable_subtype_coe.comp hι) (measurableSet_fst_eq μ D P d)
    · simp only [hmem, ↓reduceIte]
      exact MeasurableSet.empty

/-- Pullback of `liftedFiberRep` along any measurable map `ι : Y → GoodSpec μ D P` is a bounded
measurable operator field with respect to any measure `ν` on `Y`. -/
theorem isBoundedMeasurableOpField_liftedFiberRep_comp {Y : Type*} [MeasurableSpace Y]
    (ι : Y → GoodSpec μ D P) (hι : Measurable ι) (ν : Measure Y) (g : G) :
    MeasureTheory.IsBoundedMeasurableOpField
      (fun n y ↦ fiberFundSeq.{u, v} μ D P n (ι y)) ν
      (fun y ↦ liftedFiberRep.{u, v} μ D P (ι y) g) := by
  classical
  refine ⟨fun s hs n ↦ ?_, 1, zero_le_one, .of_forall fun y ↦
    (isUnitary_liftedFiberRep.{u, v} μ D P (ι y)).norm_le_one g⟩
  let piece : Option ℕ → Set Y := fun d ↦
    (fun y : Y ↦ (ι y).1) ⁻¹' {x : TotalSpec μ D P | x.1 = d}
  have hpiece_meas : ∀ d : Option ℕ, MeasurableSet (piece d) := fun d ↦
    (measurable_subtype_coe.comp hι) (measurableSet_fst_eq μ D P d)
  let mkGood : ∀ (d : Option ℕ) (ω : CenterSpec μ D P d),
      ω ∈ goodFiberSet μ D P d → GoodSpec μ D P := fun d ω h ↦ ⟨⟨d, ω⟩, h⟩
  let coef : ∀ (d : Option ℕ) (k : DimIdx d), Y → ℂ := fun d k y ↦
    if h : (ι y).1.1 = d then
      ⟪liftedFiberRep.{u, v} μ D P (ι y) g⁻¹ (fiberFundSeq.{u, v} μ D P n (ι y)),
        h ▸ liftedFiberBasis.{v} d k⟫_ℂ
    else 0
  have hcoef_meas : ∀ (d : Option ℕ) (k : DimIdx d), Measurable (coef d k) := by
    intro d k
    have hcoeff_d : Measurable (fun ω : {ω : CenterSpec μ D P d // ω ∈ goodFiberSet μ D P d} ↦
        ⟪liftedFiberRep.{u, v} μ D P (mkGood d ω.1 ω.2) g⁻¹ (fiberFundVec.{v} d n),
          liftedFiberBasis.{v} d k⟫_ℂ) := by
      cases d with
      | none =>
        have heq : (fun ω : {ω : CenterSpec μ D P none // ω ∈ goodFiberSet μ D P none} ↦
            ⟪liftedFiberRep.{u, v} μ D P (mkGood none ω.1 ω.2) g⁻¹ (fiberFundVec.{v} none n),
              liftedFiberBasis.{v} none k⟫_ℂ) =
            fun ω ↦ star ⟪fiberVec none k,
              fiberRep μ D P (mkGood none ω.1 ω.2) g⁻¹ (fiberVec none n)⟫_ℂ := by
          funext ω
          rw [← inner_conj_symm]
          exact congrArg star (inner_liftOp_liftedFiberBasis.{v} none
            (fiberRep μ D P (mkGood none ω.1 ω.2) g⁻¹) k n)
        rw [heq]
        exact continuous_star.measurable.comp
          (measurable_inner_fiberRep_basis μ D P none g⁻¹ k n)
      | some r =>
        by_cases hn : n < r + 1
        · have heq : (fun ω : {ω : CenterSpec μ D P (some r) // ω ∈ goodFiberSet μ D P (some r)} ↦
              ⟪liftedFiberRep.{u, v} μ D P (mkGood (some r) ω.1 ω.2) g⁻¹
                (fiberFundVec.{v} (some r) n),
                liftedFiberBasis.{v} (some r) k⟫_ℂ) =
              fun ω ↦ star ⟪fiberVec (some r) k,
                fiberRep μ D P (mkGood (some r) ω.1 ω.2) g⁻¹ (fiberVec (some r) ⟨n, hn⟩)⟫_ℂ := by
            funext ω
            rw [← inner_conj_symm]
            have hfv : fiberFundVec.{v} (some r) n = liftedFiberBasis.{v} (some r) ⟨n, hn⟩ := by
              simp only [fiberFundVec, hn, ↓reduceDIte]
            rw [hfv]
            exact congrArg star (inner_liftOp_liftedFiberBasis.{v} (some r)
              (fiberRep μ D P (mkGood (some r) ω.1 ω.2) g⁻¹) k ⟨n, hn⟩)
          rw [heq]
          exact continuous_star.measurable.comp
            (measurable_inner_fiberRep_basis μ D P (some r) g⁻¹ k ⟨n, hn⟩)
        · have heq : (fun ω : {ω : CenterSpec μ D P (some r) // ω ∈ goodFiberSet μ D P (some r)} ↦
              ⟪liftedFiberRep.{u, v} μ D P (mkGood (some r) ω.1 ω.2) g⁻¹
                (fiberFundVec.{v} (some r) n),
                liftedFiberBasis.{v} (some r) k⟫_ℂ) = fun _ ↦ 0 := by
            funext ω
            have hfv : fiberFundVec.{v} (some r) n = 0 := by
              simp only [fiberFundVec, hn, ↓reduceDIte]
            rw [hfv, map_zero, inner_zero_left]
          rw [heq]
          exact measurable_const
    let F : TotalSpec μ D P → ℂ := fun z ↦
      if hz : z.1 = d then
        if hg : (hz ▸ z.2) ∈ goodFiberSet μ D P d then
          ⟪liftedFiberRep.{u, v} μ D P (mkGood d (hz ▸ z.2) hg) g⁻¹ (fiberFundVec.{v} d n),
            liftedFiberBasis.{v} d k⟫_ℂ
        else 0
      else 0
    have hF_meas : Measurable F := by
      intro U hU
      rw [MeasurableSpace.measurableSet_iInf]
      intro d'
      change MeasurableSet ((fun ω : CenterSpec μ D P d' ↦ F ⟨d', ω⟩) ⁻¹' U)
      by_cases hd' : d' = d
      · subst hd'
        have hsub : (fun ω : CenterSpec μ D P d' ↦ F ⟨d', ω⟩) =
            Set.indicator (goodFiberSet μ D P d')
              (fun ω ↦ if hg : ω ∈ goodFiberSet μ D P d' then
                ⟪liftedFiberRep.{u, v} μ D P (mkGood d' ω hg) g⁻¹ (fiberFundVec.{v} d' n),
                  liftedFiberBasis.{v} d' k⟫_ℂ else 0) := by
          funext ω
          by_cases hg : ω ∈ goodFiberSet μ D P d'
          · simp [F, hg]
          · simp [F, hg]
        rw [hsub]
        refine (Measurable.indicator ?_ (measurableSet_goodFiberSet μ D P d')) hU
        intro V hV
        have hpre : (fun ω : CenterSpec μ D P d' ↦
            if hg : ω ∈ goodFiberSet μ D P d' then
              ⟪liftedFiberRep.{u, v} μ D P (mkGood d' ω hg) g⁻¹ (fiberFundVec.{v} d' n),
                liftedFiberBasis.{v} d' k⟫_ℂ else 0) ⁻¹' V =
            (Subtype.val '' ((fun ω : {ω : CenterSpec μ D P d' // ω ∈ goodFiberSet μ D P d'} ↦
              ⟪liftedFiberRep.{u, v} μ D P (mkGood d' ω.1 ω.2) g⁻¹ (fiberFundVec.{v} d' n),
                liftedFiberBasis.{v} d' k⟫_ℂ) ⁻¹' V)) ∪
            (if (0 : ℂ) ∈ V then (goodFiberSet μ D P d')ᶜ else ∅) := by
          ext ω
          by_cases hg : ω ∈ goodFiberSet μ D P d'
          · simp [hg]
          · by_cases h0 : (0 : ℂ) ∈ V <;> simp [hg, h0]
        rw [hpre]
        refine MeasurableSet.union ?_ ?_
        · exact (MeasurableEmbedding.subtype_coe
            (measurableSet_goodFiberSet μ D P d')).measurableSet_image.mpr (hcoeff_d hV)
        · split_ifs
          · exact (measurableSet_goodFiberSet μ D P d').compl
          · exact MeasurableSet.empty
      · have h0 : (fun ω : CenterSpec μ D P d' ↦ F ⟨d', ω⟩) = fun _ ↦ 0 := by
          funext ω; simp [F, hd']
        rw [h0]
        exact measurable_const hU
    have hEq : coef d k = fun y ↦ F (ι y).1 := by
      funext y
      dsimp only [coef, F]
      by_cases hy : (ι y).1.1 = d
      · rcases hιy : ι y with ⟨⟨d', ω⟩, hgood⟩
        rw [hιy] at hy
        dsimp only at hy
        subst hy
        have hg : ω ∈ goodFiberSet μ D P d' := hgood
        simp only [↓reduceDIte, hg, fiberFundSeq, mkGood]
      · simp only [hy, ↓reduceDIte]
    rw [hEq]
    exact hF_meas.comp (measurable_subtype_coe.comp hι)
  let approx : Option ℕ → ℕ → Y → ℂ := fun d N y ↦
    ∑ k ∈ dimIdxFinset d N, coef d k y * ⟪fiberFundSeq.{u, v} μ D P (dimIdxNat d k) (ι y), s y⟫_ℂ
  have happrox_meas : ∀ (d : Option ℕ) (N : ℕ), Measurable (approx d N) := fun d N ↦
    Finset.measurable_sum _ fun k _ ↦ (hcoef_meas d k).mul (hs (dimIdxNat d k))
  let target : Y → ℂ := fun y ↦
    ⟪fiberFundSeq.{u, v} μ D P n (ι y), liftedFiberRep.{u, v} μ D P (ι y) g (s y)⟫_ℂ
  have hlim_on : ∀ (d : Option ℕ) (y : Y), y ∈ piece d →
      Tendsto (fun N ↦ approx d N y) atTop (𝓝 (target y)) := by
    intro d y hy
    have hy_eq : (ι y).1.1 = d := hy
    subst hy_eq
    have hparseval := (liftedFiberBasis.{v} (ι y).1.1).hasSum_inner_mul_inner
      (liftedFiberRep.{u, v} μ D P (ι y) g⁻¹ (fiberFundSeq.{u, v} μ D P n (ι y))) (s y)
    have hlim_eq : ⟪liftedFiberRep.{u, v} μ D P (ι y) g⁻¹ (fiberFundSeq.{u, v} μ D P n (ι y)),
        s y⟫_ℂ = target y := by
      rw [← (isUnitary_liftedFiberRep.{u, v} μ D P (ι y)).adjoint_eq_inv,
        ContinuousLinearMap.adjoint_inner_left]
    have hterm_eq : ∀ k : DimIdx (ι y).1.1,
        ⟪liftedFiberRep.{u, v} μ D P (ι y) g⁻¹ (fiberFundSeq.{u, v} μ D P n (ι y)),
          liftedFiberBasis.{v} (ι y).1.1 k⟫_ℂ *
        ⟪liftedFiberBasis.{v} (ι y).1.1 k, s y⟫_ℂ =
        coef (ι y).1.1 k y *
          ⟪fiberFundSeq.{u, v} μ D P (dimIdxNat (ι y).1.1 k) (ι y), s y⟫_ℂ := fun k ↦ by
      simp only [coef, ↓reduceDIte, fiberFundSeq, fiberFundVec_dimIdxNat.{v}]
    rw [hlim_eq] at hparseval
    simp only [hterm_eq] at hparseval
    exact hparseval.comp (tendsto_dimIdxFinset (ι y).1.1)
  have hpiece_fn : ∀ d : Option ℕ,
      Measurable (Set.indicator (piece d) target) := fun d ↦ by
    refine measurable_of_tendsto_metrizable
      (f := fun N ↦ Set.indicator (piece d) (approx d N))
      (fun N ↦ (happrox_meas d N).indicator (hpiece_meas d)) ?_
    refine tendsto_pi_nhds.mpr fun y ↦ ?_
    by_cases hy : y ∈ piece d
    · simp only [Set.indicator_of_mem hy]
      exact hlim_on d y hy
    · simp only [Set.indicator_of_notMem hy]
      exact tendsto_const_nhds
  intro U hU
  have hEq : target ⁻¹' U =
      ⋃ d : Option ℕ, (Set.indicator (piece d) target ⁻¹' U) ∩ piece d := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hy
      exact ⟨(ι y).1.1, by simp [piece, hy], rfl⟩
    · rintro ⟨d, hdU, hdmem⟩
      simpa only [Set.indicator_of_mem hdmem] using hdU
  rw [hEq]
  exact MeasurableSet.iUnion fun d ↦ (hpiece_fn d hU).inter (hpiece_meas d)

end LiftedMeasurableBundle

end Plancherel

end TopologicalGroup
