module

public import PaperLib.Analysis.PDE.EricksenLeslie.Hydrodynamics
public import PaperLib.Analysis.PDE.EricksenLeslie.Megatheorems

/-!
# Sharp Sub-Threshold Global Smoothness and All-Order Exponential Decay

Initial energy evaluation, trajectory and energy uniqueness (`@[megatheorem_corollary]`),
constant-energy stationarity on regular open intervals, unconditional sharp
$\mathcal{E}(0) \le 4\pi$ global smoothness (under standard Lean axioms), bubble-free strong
$H^1(\mathbb{S}^2)$ subsequence convergence (`@[megatheorem_corollary]`), unconditional uniform
tail local-energy smallness with stationary and boundary witnesses (under standard Lean axioms),
and transfer of exponential $L^2(\mathbb{S}^2)$ convergence to eventual smoothness and exponential
decay in all Killing Sobolev norms $H^k(\mathbb{S}^2)$ (`@[megatheorem_corollary]`).

## Main declarations

- `elTotalEnergy_zero_eq`, `globalWeakELSolution_unique_ae_and_energy`: initial energy evaluation
  and a.e. trajectory, weak-gradient, and total-energy uniqueness (`@[megatheorem_corollary]`).
- `stationary_on_const_energy_interval`: constant-energy stationarity on regular open intervals.
- `singSet_empty_of_initial_energy_le_four_pi`,
  `isClassicalELSolution_of_initial_energy_le_four_pi`,
  `singSet_empty_of_initial_energy_le_eight_pi`: unconditional sharp $\mathcal{E}(0) \le 4\pi$
  global smoothness and empty singular set.
- `bubble_count_eq_zero_of_initial_energy_lt_four_pi`: unconditional zero-bubble suppression for
  $\mathcal{E}(0) < 4\pi$ (under standard Lean axioms).
- `exists_strong_h1_subseq_of_initial_energy_le_four_pi`,
  `exists_strong_h1_subseq_of_initial_energy_le_eight_pi`: bubble-free strong $H^1(\mathbb{S}^2)$
  subsequence convergence up to $\mathcal{E}(0) \le 4\pi$ (`@[megatheorem_corollary]`).
- `exists_hasUniformSmallLocalEnergy_of_conv`,
  `hasUniformSmallLocalEnergy_stationary_sphereIdMap`,
  `pos_local_energy_sphereIdMap_northPole`, `not_hasUniformSmallLocalEnergy_zero_time`:
  unconditional uniform tail local-energy smallness and stationary/boundary witnesses.
- `exists_eventual_smooth_and_hk_exp_decay_of_small_local`,
  `exists_eventual_smooth_and_hk_exp_decay_of_l2_exp_decay`: eventual smoothness and all-order
  $H^k(\mathbb{S}^2)$ exponential decay (`@[megatheorem_corollary]`).

## References

- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, 2010, `doi:10.1090/gsm/019`.
- D. Gilbarg & N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer Berlin Heidelberg, 2001, `doi:10.1007/978-3-642-61798-0`.
- J. R. Huang, F. H. Lin & C. Y. Wang, *Regularity and existence of global solutions to the
  Ericksen–Leslie system in $\mathbb{R}^2$*, Comm. Math. Phys. **331** (2014), 805–850,
  `doi:10.1007/s00220-014-2079-9`.
- J. K. Li, E. S. Titi & Z. P. Xin, *On the uniqueness of weak solutions to the Ericksen–Leslie
  liquid crystal model in $\mathbb{R}^2$*, Math. Models Methods Appl. Sci. **26** (2016), 803–822,
  `doi:10.1142/s0218202516500184`.
- F. H. Lin & C. Liu, *Partial regularity of the dynamic system modeling the flow of liquid
  crystals*, Discrete Contin. Dyn. Syst. **2** (1996), 1–22, `doi:10.3934/dcds.1996.2.1`.
- F. H. Lin & T. Rivière, *Energy quantization for harmonic maps*, Duke Math. J. **111** (2002),
  177–193, `doi:10.1215/s0012-7094-02-11116-8`.
- F. H. Lin & C. Y. Wang, *The Analysis of Harmonic Maps and Their Heat Flows*, World Scientific,
  2008, `doi:10.1142/6679`.
- F. H. Lin & C. Y. Wang, *On the uniqueness of heat flow of harmonic maps and hydrodynamic flow
  of nematic liquid crystals*, Chinese Ann. Math. Ser. B **31** (2010), 921–938,
  `doi:10.1007/s11401-010-0612-5`.
- T. H. Parker, *Bubble tree convergence for harmonic maps*, J. Differential Geom. **44** (1996),
  595–633, `doi:10.4310/jdg/1214459224`.
- J. Qing, *On singularities of the heat flow for harmonic maps from surfaces into spheres*,
  Comm. Anal. Geom. **3** (1995), 297–315, `doi:10.4310/cag.1995.v3.n2.a4`.
- M. Struwe, *On the evolution of harmonic mappings of Riemannian surfaces*, Comment. Math. Helv.
  **60** (1985), 558–581, `doi:10.1007/bf02567432`.
- M. Wang & W. D. Wang, *Global existence of weak solution for the 2-D Ericksen–Leslie system*,
  Calc. Var. Partial Differential Equations **51** (2014), 915–962,
  `doi:10.1007/s00526-013-0700-y`.
- X. Xu & Z. Zhang, *Global regularity and uniqueness of weak solution for the 2-D liquid crystal
  flows*, J. Differential Equations **252** (2012), 1169–1181,
  `doi:10.1016/j.jde.2011.08.028`.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

private noncomputable abbrev S2 := Metric.sphere (0 : Vec3) 1

private noncomputable abbrev W0 : Set Vec3 := ({(0 : Vec3)}ᶜ : Set Vec3)

/-! ### Private analytic and geometric helpers -/

private lemma isOpen_W0 : IsOpen W0 := isClosed_singleton.isOpen_compl

private lemma proj_cd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {n : WithTop ℕ∞} {f : X → Vec3} (hf : ContDiffOn ℝ n f U) (i : Fin 3) :
    ContDiffOn ℝ n (fun x ↦ f x i) U :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hf (Set.mapsTo_univ _ _)

private lemma slice_space_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ut : Set ℝ}
    {f : ℝ → Vec3 → E} (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    {t : ℝ} (ht : t ∈ Ut) : ContDiffOn ℝ ∞ (f t) W0 :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨ht, hx⟩

private lemma slice_time_diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ut : Set ℝ}
    (hUt : IsOpen Ut) {f : ℝ → Vec3 → E}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (Ut ×ˢ W0))
    {t : ℝ} (ht : t ∈ Ut) {x : Vec3} (hx : x ∈ W0) :
    DifferentiableAt ℝ (fun s ↦ f s x) t := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (t, x) :=
    (hf.contDiffAt ((hUt.prod isOpen_W0).mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp)
  have hp : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  exact hd.comp t hp

private lemma cont_sph {E : Type*} [TopologicalSpace E] {f : Vec3 → E} (hf : ContinuousOn f W0) :
    Continuous (fun z : S2 ↦ f z.1) :=
  hf.comp_continuous continuous_subtype_val fun z ↦ sphere_subset_compl_zero z.2

private lemma int_sph {f : S2 → ℝ} (hf : Continuous f) : Integrable f sphereMeasure2 :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma sphereL2NormSq_congr_ae {f g : Vec3 → Vec3}
    (hae : (fun z : S2 ↦ f z.1) =ᵐ[sphereMeasure2] fun z ↦ g z.1) :
    sphereL2NormSq f = sphereL2NormSq g := by
  rw [sphereL2NormSq_apply, sphereL2NormSq_apply]
  exact integral_congr_ae (hae.mono fun _ hz ↦ by dsimp at hz ⊢; rw [hz])

private lemma continuous_sphereVecGradNormSq_of_cd {d : Vec3 → Vec3} (hd : ContDiffOn ℝ 1 d W0) :
    Continuous (fun z : S2 ↦ sphereVecGradNormSq d z.1) := by
  simp_rw [sphereVecGradNormSq_apply]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hc : Continuous (fun z : S2 ↦ sphereVecGrad i d z.1) := by
    simp_rw [sphereVecGrad_def]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦
      continuous_sphereGrad_on_sphere isOpen_W0 sphere_subset_compl_zero (proj_cd hd α) i)
  exact hc.norm.pow 2

private lemma continuous_sphereTension_of_cd {d : Vec3 → Vec3} (hd : ContDiffOn ℝ 2 d W0) :
    Continuous (fun z : S2 ↦ sphereTension d z.1) := by
  have hlap : Continuous (fun z : S2 ↦ sphereVecLaplacian d z.1) := by
    simp_rw [sphereVecLaplacian_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
    rw [show (fun z : S2 ↦ sphereLaplacian (fun y ↦ d y α) z.1) =
        fun z ↦ ∑ i : Fin 3, sphereGrad (fun y ↦ sphereGrad (fun x ↦ d x α) y i) z.1 i from
      funext fun z ↦
        (sphereLaplacian_eq_sum_sphereGrad_on_sphere isOpen_W0 (proj_cd hd α)
          (sphere_subset_compl_zero z.2) z.2).symm]
    exact continuous_finsetSum _ fun i _ ↦ continuous_sphereGrad_on_sphere isOpen_W0
      sphere_subset_compl_zero (contDiffOn_sphereGrad_c1 isOpen_W0 (proj_cd hd α) i) i
  simp_rw [sphereTension_apply]
  exact hlap.add ((continuous_sphereVecGradNormSq_of_cd (hd.of_le (by simp))).smul
    (cont_sph hd.continuousOn))

private lemma eq_zero_on_sphere_of_L2_eq_zero {f : Vec3 → Vec3} (hf : ContinuousOn f W0)
    (h0 : sphereL2NormSq f = 0) {z : Vec3} (hz : z ∈ S2) : f z = 0 := by
  have hc : Continuous (fun w : S2 ↦ ‖f w.1‖ ^ 2) := (cont_sph hf).norm.pow 2
  rw [sphereL2NormSq_apply] at h0
  have hae : (fun w : S2 ↦ ‖f w.1‖ ^ 2) =ᵐ[sphereMeasure2] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (int_sph hc)).mp h0
  have heq : (fun w : S2 ↦ ‖f w.1‖ ^ 2) = 0 :=
    (hc.ae_eq_iff_eq sphereMeasure2 continuous_const).mp hae
  have hz0 : ‖f z‖ ^ 2 = 0 := congrFun heq ⟨z, hz⟩
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz0)

private lemma killingDerivScalar_eq_sphereGrad (i j : Fin 3) (h : Vec3 → ℝ) (z : Vec3) :
    killingDerivScalar i j h z = -(z j) * sphereGrad h z i + z i * sphereGrad h z j := by
  simp only [killingDerivScalar_apply, sphereGrad_apply]; ring

private lemma sphereHkNormSq_one_eq_zero_of_eq_zero_on_sphere {u : Vec3 → Vec3}
    (hu : ContDiffOn ℝ 1 u W0) (h0 : ∀ z ∈ S2, u z = 0) : sphereHkNormSq 1 u = 0 := by
  have hL2_u : sphereL2NormSq u = 0 := by
    rw [sphereL2NormSq_apply]
    exact integral_eq_zero_of_ae (.of_forall fun z ↦ by dsimp only; rw [h0 z.1 z.2]; simp)
  have hkd : ∀ (i j : Fin 3) (z : Vec3), z ∈ S2 → killingDerivVec i j u z = 0 := fun i j z hz ↦ by
    ext α
    rw [killingDerivVec_apply, PiLp.zero_apply, killingDerivScalar_eq_sphereGrad,
      sphereGrad_eq_zero_on_sphere isOpen_W0 sphere_subset_compl_zero (proj_cd hu α)
        (fun y hy ↦ congrArg (fun v : Vec3 ↦ v α) (h0 y hy)) hz i,
      sphereGrad_eq_zero_on_sphere isOpen_W0 sphere_subset_compl_zero (proj_cd hu α)
        (fun y hy ↦ congrArg (fun v : Vec3 ↦ v α) (h0 y hy)) hz j]
    ring
  rw [sphereHkNormSq_apply, Finset.sum_range_succ, Finset.sum_range_one]
  have hm0 : (∑ w : Fin 0 → Fin 3 × Fin 3,
      sphereL2NormSq (iteratedKillingDeriv (List.ofFn w) u)) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simpa [List.ofFn_zero] using hL2_u
  have hm1 : (∑ w : Fin 1 → Fin 3 × Fin 3,
      sphereL2NormSq (iteratedKillingDeriv (List.ofFn w) u)) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rcases hpair : w 0 with ⟨i, j⟩
    have hof : List.ofFn w = [(i, j)] := by simp [List.ofFn_succ, hpair]
    rw [hof, iteratedKillingDeriv_cons, iteratedKillingDeriv_nil, sphereL2NormSq_apply]
    exact integral_eq_zero_of_ae (.of_forall fun z ↦ by dsimp only; rw [hkd i j z.1 z.2]; simp)
  rw [hm0, hm1]; ring

private lemma stationary_on_const_energy_open_convex {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_sub : J ⊆ Set.Ioi (0 : ℝ) \ (S : Set ℝ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hconst : ∀ τ ∈ J, elTotalEnergy u d τ = elTotalEnergy u d t₀) :
    ∀ τ ∈ J, ∀ z ∈ S2, u τ z = 0 ∧ sphereTension (d τ) z = 0 ∧ d τ z = d t₀ z := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  have hcl := hsol'.2.2.2.1.2
  have hcl' := (isClassicalELSolution_def ..).mp hcl
  have hp_compat := (isThermodynamicallyCompatible_iff p).mp hsol'.1.1
  have hcoerc' := (hasCoerciveLeslieDissipation_def p α₀).mp hsol'.1.2.1
  have hstep : ∀ τ ∈ J, ∀ z ∈ S2, u τ z = 0 ∧ sphereTension (d τ) z = 0 := fun τ hτ ↦ by
    have hτ_Ut : τ ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := hJ_sub hτ
    have hd_ev : HasDerivAt (elTotalEnergy u d) 0 τ :=
      (hasDerivAt_const τ (elTotalEnergy u d t₀)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hJ_open.mem_nhds hτ) hconst)
    have hdis0 : (∫ z : S2, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) = 0 := by
      have huniq := (hasDerivAt_elTotalEnergy hcl hτ_Ut).unique hd_ev
      linarith
    have hcoerc_le := integral_elDissipationDensity_ge_L2 hsol'.1.1 hsol'.1.2.1 hcl hτ_Ut
    rw [hdis0] at hcoerc_le
    have hp0 : 0 < p 0 := hp_compat.2.2.1
    have hα0 : 0 < α₀ := hcoerc'.2.1
    have htau_nn : 0 ≤ sphereL2NormSq (sphereTension (d τ)) := sphereL2NormSq_nonneg _
    have hu_nn : 0 ≤ sphereL2NormSq (u τ) := sphereL2NormSq_nonneg _
    have htau0 : sphereL2NormSq (sphereTension (d τ)) = 0 := by
      have h1 : (p 0)⁻¹ * sphereL2NormSq (sphereTension (d τ)) ≤ 0 := by nlinarith
      have h2 : 0 ≤ (p 0)⁻¹ * sphereL2NormSq (sphereTension (d τ)) := by positivity
      exact (mul_eq_zero.mp (le_antisymm h1 h2)).resolve_left (inv_ne_zero hp0.ne')
    have hu0 : sphereL2NormSq (u τ) = 0 := by
      have h1 : α₀ * sphereL2NormSq (u τ) ≤ 0 := by
        have : 0 ≤ (p 0)⁻¹ * sphereL2NormSq (sphereTension (d τ)) := by positivity
        linarith
      have h2 : 0 ≤ α₀ * sphereL2NormSq (u τ) := by positivity
      exact (mul_eq_zero.mp (le_antisymm h1 h2)).resolve_left hα0.ne'
    have hut := slice_space_cd hcl'.2.1 hτ_Ut
    have hdt := slice_space_cd hcl'.2.2.1 hτ_Ut
    intro z hz
    refine ⟨eq_zero_on_sphere_of_L2_eq_zero hut.continuousOn hu0 hz, ?_⟩
    have htc := continuous_sphereTension_of_cd (hdt.of_le (by simp))
    have hc : Continuous (fun w : S2 ↦ ‖sphereTension (d τ) w.1‖ ^ 2) := htc.norm.pow 2
    rw [sphereL2NormSq_apply] at htau0
    have hae : (fun w : S2 ↦ ‖sphereTension (d τ) w.1‖ ^ 2) =ᵐ[sphereMeasure2] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (int_sph hc)).mp htau0
    have heq := (hc.ae_eq_iff_eq sphereMeasure2 continuous_const).mp hae
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun heq ⟨z, hz⟩))
  have hdt0 : ∀ z ∈ S2, ∀ τ ∈ J, deriv (fun s ↦ d s z) τ = 0 := fun z hz τ hτ ↦ by
    have hτ_Ut : τ ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := hJ_sub hτ
    have hut : ContDiffOn ℝ 1 (u τ) W0 := (slice_space_cd hcl'.2.1 hτ_Ut).of_le (by simp)
    have hu0_sph : ∀ y ∈ S2, u τ y = 0 := fun y hy ↦ (hstep τ hτ y hy).1
    have hvg0 : ∀ i j : Fin 3, sphereVelGrad (u τ) z i j = 0 := fun i j ↦ by
      rw [sphereVelGrad_apply]
      exact sphereGrad_eq_zero_on_sphere isOpen_W0 sphere_subset_compl_zero (proj_cd hut i)
        (fun y hy ↦ congrArg (fun v : Vec3 ↦ v i) (hu0_sph y hy)) hz j
    have hstr0 : sphereStrainMulVec (u τ) z (d τ z) = 0 := by
      ext i
      simp only [sphereStrainMulVec_apply, sphereStrain_apply, hvg0, add_zero, mul_zero, zero_mul,
        Finset.sum_const_zero, PiLp.zero_apply]
    have hvort0 : sphereVorticityMulVec (u τ) z (d τ z) = 0 := by
      ext i
      simp only [sphereVorticityMulVec_apply, sphereVorticity_apply, hvg0, sub_self, mul_zero,
        zero_mul, Finset.sum_const_zero, PiLp.zero_apply]
    have htr0 : sphereDirTransport (u τ) (d τ) z = 0 := by
      ext α; simp [sphereDirTransport_apply, hu0_sph z hz]
    have hdir := hcl'.2.2.2.2.2.2.2.2 τ hτ_Ut z hz
    rw [corotationalRate_apply, htr0, hvort0, hstr0, (hstep τ hτ z hz).2] at hdir
    simp only [add_zero, sub_zero, smul_zero, inner_zero_right, zero_smul] at hdir
    exact (smul_eq_zero.mp hdir).resolve_left hp_compat.2.2.1.ne'
  intro τ hτ z hz
  refine ⟨(hstep τ hτ z hz).1, (hstep τ hτ z hz).2, ?_⟩
  exact hJ_open.is_const_of_deriv_eq_zero hJ_conv.isPreconnected
    (fun s hs ↦ (slice_time_diffAt hcl'.1 hcl'.2.2.1 (hJ_sub hs)
      (sphere_subset_compl_zero hz)).differentiableWithinAt)
    (fun s hs ↦ hdt0 z hz s hs) hτ ht₀

private lemma local_energy_le_two_mul_elTotalEnergy {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {t : ℝ}
    (ht : t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ)) (x₀ : Vec3) (r : ℝ) :
    (∫ z in {z : S2 | ‖z.1 - x₀‖ < r},
      (‖u t z.1‖ ^ 2 + sphereVecGradNormSq (d t) z.1) ∂sphereMeasure2) ≤
      2 * elTotalEnergy u d t := by
  have hcl' := (isClassicalELSolution_def ..).mp ((isGlobalWeakELSolution_def ..).mp hsol).2.2.2.1.2
  have hut := slice_space_cd hcl'.2.1 ht
  have hdt : ContDiffOn ℝ 1 (d t) W0 := (slice_space_cd hcl'.2.2.1 ht).of_le (by simp)
  have hu_i : Integrable (fun z : S2 ↦ ‖u t z.1‖ ^ 2) sphereMeasure2 :=
    int_sph ((cont_sph hut.continuousOn).norm.pow 2)
  have hd_i : Integrable (fun z : S2 ↦ sphereVecGradNormSq (d t) z.1) sphereMeasure2 :=
    int_sph (continuous_sphereVecGradNormSq_of_cd hdt)
  have hle : (∫ z in {z : S2 | ‖z.1 - x₀‖ < r},
        (‖u t z.1‖ ^ 2 + sphereVecGradNormSq (d t) z.1) ∂sphereMeasure2) ≤
      ∫ z : S2, (‖u t z.1‖ ^ 2 + sphereVecGradNormSq (d t) z.1) ∂sphereMeasure2 :=
    setIntegral_le_integral (hu_i.add hd_i) (.of_forall fun z ↦ add_nonneg (sq_nonneg _)
      (by rw [sphereVecGradNormSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hdir : (∫ z : S2, sphereVecGradNormSq (d t) z.1 ∂sphereMeasure2) =
      2 * sphereDirichletEnergy (d t) := by
    rw [sphereDirichletEnergy_def]
    have hae := ae_all_iff.mpr fun i ↦
      weakSphereGrad_ae_eq_sphereVecGrad isOpen_W0 sphere_subset_compl_zero hdt i
    have hcongr : (∫ z : S2, sphereVecGradNormSq (d t) z.1 ∂sphereMeasure2) =
        ∫ z : S2, (∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1‖ ^ 2) ∂sphereMeasure2 :=
      integral_congr_ae (hae.mono fun z hz ↦ by
        dsimp at hz ⊢
        rw [sphereVecGradNormSq_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i])
    rw [hcongr]; ring
  calc (∫ z in {z : S2 | ‖z.1 - x₀‖ < r},
          (‖u t z.1‖ ^ 2 + sphereVecGradNormSq (d t) z.1) ∂sphereMeasure2)
      ≤ ∫ z : S2, (‖u t z.1‖ ^ 2 + sphereVecGradNormSq (d t) z.1) ∂sphereMeasure2 := hle
    _ = sphereL2NormSq (u t) + 2 * sphereDirichletEnergy (d t) := by
          rw [integral_add hu_i hd_i, ← sphereL2NormSq_apply, hdir]
    _ = 2 * elTotalEnergy u d t := by rw [elTotalEnergy_apply]; ring

private lemma bubble_count_eq_zero_of_sum_lt_four_pi {K : ℕ}
    {bubbles : Fin K → Vec3 → Vec3}
    (hb : ∀ j : Fin K, IsSmoothSphereHarmonic (bubbles j) ∧ 0 < sphereDirichletEnergy (bubbles j))
    (hsum : (∑ j : Fin K, sphereDirichletEnergy (bubbles j)) < 4 * Real.pi) : K = 0 := by
  have h4pi : 4 * Real.pi * (K : ℝ) ≤ ∑ j : Fin K, sphereDirichletEnergy (bubbles j) := by
    calc 4 * Real.pi * (K : ℝ)
        = ∑ _ : Fin K, (4 * Real.pi) := by simp [mul_comm]
      _ ≤ ∑ j : Fin K, sphereDirichletEnergy (bubbles j) :=
          Finset.sum_le_sum fun j _ ↦
            four_pi_le_dirichletEnergy_of_ne_zero (hb j).1 (hb j).2.ne'
  have hKlt : (K : ℝ) < 1 := by nlinarith [Real.pi_pos]
  exact Nat.lt_one_iff.mp (by exact_mod_cast hKlt)

/-! ### Part (1): Initial energy and trajectory uniqueness -/

/-- Every global weak Ericksen–Leslie solution with initial data $(u_0, d_0)$ satisfies
$\mathcal{E}(u, d)(0) = \frac{1}{2}\|u_0\|_{L^2(\mathbb{S}^2)}^2 + E(d_0)$. -/
theorem elTotalEnergy_zero_eq {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3}
    {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) :
    elTotalEnergy u d 0 = (1 / 2 : ℝ) * sphereL2NormSq u₀ + sphereDirichletEnergy d₀ := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  rw [elTotalEnergy_apply, sphereL2NormSq_congr_ae hsol'.2.1.1,
    sphereDirichletEnergy_congr_ae hsol'.2.1.2]

/-- Any two global weak Ericksen–Leslie solutions for the same parameters and initial data have
identical singular sets and agree $dv_0$-almost everywhere in velocity, director, weak tangential
gradient, and total energy at every time $t \ge 0$. -/
@[megatheorem_corollary]
theorem globalWeakELSolution_unique_ae_and_energy
    {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3}
    {u₁ d₁ u₂ d₂ : ℝ → Vec3 → Vec3} {P₁ P₂ : ℝ → Vec3 → ℝ} {S₁ S₂ : Finset ℝ}
    (hsol₁ : IsGlobalWeakELSolution p α₀ u₀ d₀ u₁ d₁ P₁ S₁)
    (hsol₂ : IsGlobalWeakELSolution p α₀ u₀ d₀ u₂ d₂ P₂ S₂) :
    S₁ = S₂ ∧ ∀ t ≥ 0,
      (fun z : Metric.sphere (0 : Vec3) 1 ↦ u₁ t z.1) =ᵐ[sphereMeasure2] (fun z ↦ u₂ t z.1) ∧
      (fun z : Metric.sphere (0 : Vec3) 1 ↦ d₁ t z.1) =ᵐ[sphereMeasure2] (fun z ↦ d₂ t z.1) ∧
      (∀ i : Fin 3,
        (fun z : Metric.sphere (0 : Vec3) 1 ↦ weakSphereGrad (d₁ t) i z.1) =ᵐ[sphereMeasure2]
          (fun z ↦ weakSphereGrad (d₂ t) i z.1)) ∧
      elTotalEnergy u₁ d₁ t = elTotalEnergy u₂ d₂ t := by
  obtain ⟨hS, hae⟩ := liTitiXin_global_weak_uniqueness hsol₁ hsol₂
  refine ⟨hS, fun t ht ↦ ?_⟩
  obtain ⟨hu, hd⟩ := hae t ht
  refine ⟨hu, hd, fun i ↦ weakSphereGrad_ae_eq_of_ae_eq hd i, ?_⟩
  rw [elTotalEnergy_apply, elTotalEnergy_apply, sphereL2NormSq_congr_ae hu,
    sphereDirichletEnergy_congr_ae hd]

/-! ### Part (2): Constant-energy stationarity and sharp $\mathcal{E}(0) \le 4\pi$ smoothness -/

/-- If a global weak Ericksen–Leslie solution has constant total energy on a regular open interval
$(a, b)$ ($0 \le a < b$, $(a, b) \cap \mathcal{S} = \emptyset$), then $u(\tau, z) = 0$ and
$d(\tau, z) = d\bigl(\frac{a + b}{2}, z\bigr)$ for all $\tau \in (a, b)$ and
$z \in \mathbb{S}^2$. -/
theorem stationary_on_const_energy_interval {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3}
    {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hdisj : Set.Ioo a b ∩ (S : Set ℝ) = ∅)
    (hconst : ∀ τ ∈ Set.Ioo a b, elTotalEnergy u d τ = elTotalEnergy u d ((a + b) / 2)) :
    ∀ τ ∈ Set.Ioo a b, ∀ z ∈ Metric.sphere (0 : Vec3) 1,
      u τ z = 0 ∧ d τ z = d ((a + b) / 2) z := by
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := fun τ hτ ↦
    ⟨lt_of_le_of_lt ha hτ.1, fun hS ↦ by
      have : τ ∈ Set.Ioo a b ∩ (S : Set ℝ) := ⟨hτ, hS⟩
      rw [hdisj] at this; exact this⟩
  have hst := stationary_on_const_energy_open_convex hsol isOpen_Ioo (convex_Ioo a b) hsub
    (t₀ := (a + b) / 2) ⟨by linarith, by linarith⟩ hconst
  exact fun τ hτ z hz ↦ ⟨(hst τ hτ z hz).1, (hst τ hτ z hz).2.2⟩

/-- Unconditional sharp $4\pi$ regularity: every global weak Ericksen–Leslie solution with initial
energy $\frac{1}{2}\|u_0\|_{L^2(\mathbb{S}^2)}^2 + E(d_0) \le 4\pi$ has empty singular set
$\mathcal{S} = \emptyset$. -/
theorem singSet_empty_of_initial_energy_le_four_pi {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (hE : (1 / 2 : ℝ) * sphereL2NormSq u₀ + sphereDirichletEnergy d₀ ≤ 4 * Real.pi) :
    S = ∅ := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  have hcl' := (isClassicalELSolution_def ..).mp hsol'.2.2.2.1.2
  by_contra hSne
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
  let T₁ : ℝ := S.min' hne
  have hT₁_mem : T₁ ∈ S := Finset.min'_mem S hne
  have hT₁_pos : 0 < T₁ := hsol'.1.2.2.2 T₁ hT₁_mem
  have hdisj : Set.Ioo (0 : ℝ) T₁ ∩ (S : Set ℝ) = ∅ := by
    ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Finset.mem_coe, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hτ hτS; exact not_lt_of_ge (Finset.min'_le S τ hτS) hτ.2
  have hE0 : elTotalEnergy u d 0 ≤ 4 * Real.pi := by rwa [elTotalEnergy_zero_eq hsol]
  obtain ⟨x₀, hx₀, hconc⟩ := hsol'.2.2.2.2.1 T₁ hT₁_mem
  by_cases hlt : ∃ t₁ ∈ Set.Ioo (0 : ℝ) T₁, elTotalEnergy u d t₁ < 4 * Real.pi
  · obtain ⟨t₁, ht₁, hEt₁⟩ := hlt
    obtain ⟨t, ht, hbig⟩ :=
      hconc 1 zero_lt_one (4 * Real.pi - elTotalEnergy u d t₁) (by linarith) (T₁ - t₁)
        (by linarith [ht₁.2])
    have ht_lo : t₁ < t := by
      have : max 0 (T₁ - (T₁ - t₁)) = t₁ := by
        rw [sub_sub_cancel]; exact max_eq_right ht₁.1.le
      rw [← this]; exact ht.1.1
    have ht_Ut : t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := ⟨ht₁.1.trans ht_lo, ht.2⟩
    have hup := local_energy_le_two_mul_elTotalEnergy hsol ht_Ut x₀ 1
    have hmono := hsol'.2.2.2.2.2.1.1 t₁ t ht₁.1.le ht_lo.le
    linarith
  · push Not at hlt
    have hconst : ∀ τ ∈ Set.Ioo (0 : ℝ) T₁,
        elTotalEnergy u d τ = elTotalEnergy u d ((0 + T₁) / 2) := fun τ hτ ↦ by
      have hτ_eq : elTotalEnergy u d τ = 4 * Real.pi :=
        le_antisymm ((hsol'.2.2.2.2.2.1.1 0 τ le_rfl hτ.1.le).trans hE0) (hlt τ hτ)
      have hmid_mem : (0 + T₁) / 2 ∈ Set.Ioo (0 : ℝ) T₁ := ⟨by linarith, by linarith⟩
      have hmid_eq : elTotalEnergy u d ((0 + T₁) / 2) = 4 * Real.pi :=
        le_antisymm ((hsol'.2.2.2.2.2.1.1 0 _ le_rfl hmid_mem.1.le).trans hE0) (hlt _ hmid_mem)
      rw [hτ_eq, hmid_eq]
    have hstat := stationary_on_const_energy_interval hsol le_rfl hT₁_pos hdisj hconst
    have hmid_Ut : (0 + T₁) / 2 ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := by
      refine ⟨show (0 : ℝ) < (0 + T₁) / 2 by linarith, fun hS ↦ ?_⟩
      have : (0 + T₁) / 2 ∈ Set.Ioo (0 : ℝ) T₁ ∩ (S : Set ℝ) := ⟨⟨by linarith, by linarith⟩, hS⟩
      rw [hdisj] at this; exact this
    have hd_mid : ContDiffOn ℝ 1 (d ((0 + T₁) / 2)) W0 :=
      (slice_space_cd hcl'.2.2.1 hmid_Ut).of_le (by simp)
    obtain ⟨r, hr_pos, hr_lt⟩ := exists_small_ball_setIntegral_lt
      (int_sph (continuous_sphereVecGradNormSq_of_cd hd_mid)) x₀ hx₀ Real.pi_pos
    obtain ⟨t, ht, hbig⟩ := hconc r hr_pos Real.pi Real.pi_pos T₁ hT₁_pos
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) T₁ := by
      have h0 : max (0 : ℝ) (T₁ - T₁) = 0 := by simp
      have ht1 := ht.1.1
      rw [h0] at ht1
      exact ⟨ht1, ht.1.2⟩
    have hdt : ContDiffOn ℝ 1 (d t) W0 :=
      (slice_space_cd hcl'.2.2.1 ⟨ht_Ioo.1, ht.2⟩).of_le (by simp)
    have hInt_eq : (∫ z in {z : S2 | ‖z.1 - x₀‖ < r},
          (‖u t z.1‖ ^ 2 + sphereVecGradNormSq (d t) z.1) ∂sphereMeasure2) =
        ∫ z in {z : S2 | ‖z.1 - x₀‖ < r},
          sphereVecGradNormSq (d ((0 + T₁) / 2)) z.1 ∂sphereMeasure2 := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      have hstz := hstat t ht_Ioo z.1 z.2
      rw [hstz.1, norm_zero, zero_pow two_ne_zero, zero_add, sphereVecGradNormSq_apply,
        sphereVecGradNormSq_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sphereVecGrad_eq_of_eq_on_sphere isOpen_W0 sphere_subset_compl_zero hdt hd_mid
        (fun y hy ↦ (hstat t ht_Ioo y hy).2) z.2 i]
    linarith [Real.pi_pos]

/-- Unconditional sharp $4\pi$ classical smoothness: every global weak Ericksen–Leslie solution
with initial energy $\frac{1}{2}\|u_0\|_{L^2(\mathbb{S}^2)}^2 + E(d_0) \le 4\pi$ is classically
$C^\infty$ smooth on $(0, \infty) \times \mathbb{S}^2$. -/
theorem isClassicalELSolution_of_initial_energy_le_four_pi {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (hE : (1 / 2 : ℝ) * sphereL2NormSq u₀ + sphereDirichletEnergy d₀ ≤ 4 * Real.pi) :
    IsClassicalELSolution p (Set.Ioi (0 : ℝ)) u d P := by
  have hS := singSet_empty_of_initial_energy_le_four_pi hsol hE
  have hcl := ((isGlobalWeakELSolution_def ..).mp hsol).2.2.2.1.2
  rw [hS, Finset.coe_empty, Set.sdiff_empty] at hcl
  exact hcl

/-- Equivalent $8\pi$ doubled-energy form of unconditional global smoothness: if
$\|u_0\|_{L^2(\mathbb{S}^2)}^2 + 2 E(d_0) \le 8\pi$, then $\mathcal{S} = \emptyset$. -/
theorem singSet_empty_of_initial_energy_le_eight_pi {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (hE : sphereL2NormSq u₀ + 2 * sphereDirichletEnergy d₀ ≤ 8 * Real.pi) :
    S = ∅ :=
  singSet_empty_of_initial_energy_le_four_pi hsol (by linarith)

/-! ### Part (3): Bubble-free strong $H^1(\mathbb{S}^2)$ subsequence convergence -/

/-- If the initial energy satisfies $\frac{1}{2}\|u_0\|_{L^2(\mathbb{S}^2)}^2 + E(d_0) < 4\pi$,
then every asymptotic bubble tree of $(u, d, P, \mathcal{S})$ has bubble count $K = 0$. -/
theorem bubble_count_eq_zero_of_initial_energy_lt_four_pi
    {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} {S : Finset ℝ} {tSeq : ℕ → ℝ} {dInf : Vec3 → Vec3} {K : ℕ}
    {bubbles : Fin K → Vec3 → Vec3}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (hbt : IsAsymptoticBubbleTree u d S tSeq dInf K bubbles)
    (hE : (1 / 2 : ℝ) * sphereL2NormSq u₀ + sphereDirichletEnergy d₀ < 4 * Real.pi) :
    K = 0 := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  have hbt' := (isAsymptoticBubbleTree_def ..).mp hbt
  have hle : ∀ n : ℕ, sphereDirichletEnergy (d (tSeq n)) ≤ elTotalEnergy u d 0 := fun n ↦ by
    have h1 : sphereDirichletEnergy (d (tSeq n)) ≤ elTotalEnergy u d (tSeq n) := by
      rw [elTotalEnergy_apply]
      linarith [sphereL2NormSq_nonneg (u (tSeq n))]
    exact h1.trans (hsol'.2.2.2.2.2.1.1 0 (tSeq n) le_rfl (hbt'.2.1 n).1.le)
  have hlim : sphereDirichletEnergy dInf + ∑ j : Fin K, sphereDirichletEnergy (bubbles j) ≤
      elTotalEnergy u d 0 :=
    le_of_tendsto hbt'.2.2.2.2.2.2.2.2.1 (.of_forall hle)
  rw [elTotalEnergy_zero_eq hsol] at hlim
  exact bubble_count_eq_zero_of_sum_lt_four_pi hbt'.2.2.2.2.1
    (by linarith [sphereDirichletEnergy_nonneg dInf])

/-- Every global weak Ericksen–Leslie solution with
$\frac{1}{2}\|u_0\|_{L^2(\mathbb{S}^2)}^2 + E(d_0) \le 4\pi$ admits a strictly increasing sequence
$t_n \to +\infty$ and a smooth spherical harmonic map $d_\infty$ along which
$\|u(t_n)\|_{H^1(\mathbb{S}^2)}^2 \to 0$, $\|d(t_n) - d_\infty\|_{L^2(\mathbb{S}^2)}^2 \to 0$, and
$\sum_{i=1}^3 \|(\nabla_{\mathbb{S}^2}^{\mathrm{wk}} d(t_n))_i -
(\nabla_{\mathbb{S}^2} d_\infty)_i\|_{L^2(\mathbb{S}^2)}^2 \to 0$. -/
@[megatheorem_corollary]
theorem exists_strong_h1_subseq_of_initial_energy_le_four_pi
    {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (hE : (1 / 2 : ℝ) * sphereL2NormSq u₀ + sphereDirichletEnergy d₀ ≤ 4 * Real.pi) :
    ∃ (tSeq : ℕ → ℝ) (dInf : Vec3 → Vec3),
      StrictMono tSeq ∧ Tendsto tSeq atTop atTop ∧ IsSmoothSphereHarmonic dInf ∧
      Tendsto (fun n ↦ sphereHkNormSq 1 (u (tSeq n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ sphereL2NormSq (fun x ↦ d (tSeq n) x - dInf x)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ i : Fin 3,
        sphereL2NormSq (fun x ↦ weakSphereGrad (d (tSeq n)) i x - sphereVecGrad i dInf x))
        atTop (𝓝 0) := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  have hcl' := (isClassicalELSolution_def ..).mp hsol'.2.2.2.1.2
  have hS : S = ∅ := singSet_empty_of_initial_energy_le_four_pi hsol hE
  have hE0 : elTotalEnergy u d 0 ≤ 4 * Real.pi := by rwa [elTotalEnergy_zero_eq hsol]
  by_cases hdrop : ∃ s > 0, elTotalEnergy u d s < 4 * Real.pi
  · obtain ⟨s, hs_pos, hs_lt⟩ := hdrop
    obtain ⟨tSeq, dInf, K, bubbles, hbt⟩ := huangLinWang_asymptotic_bubble_tree hsol
    have hbt' := (isAsymptoticBubbleTree_def ..).mp hbt
    have hle_ev : ∀ᶠ n in atTop, sphereDirichletEnergy (d (tSeq n)) ≤ elTotalEnergy u d s :=
      (hbt'.2.2.1.eventually (eventually_ge_atTop s)).mono fun n hn ↦ by
        have h1 : sphereDirichletEnergy (d (tSeq n)) ≤ elTotalEnergy u d (tSeq n) := by
          rw [elTotalEnergy_apply]; linarith [sphereL2NormSq_nonneg (u (tSeq n))]
        exact h1.trans (hsol'.2.2.2.2.2.1.1 s (tSeq n) hs_pos.le hn)
    have hlim : sphereDirichletEnergy dInf + ∑ j : Fin K, sphereDirichletEnergy (bubbles j) ≤
        elTotalEnergy u d s :=
      le_of_tendsto hbt'.2.2.2.2.2.2.2.2.1 hle_ev
    have hK0 : K = 0 := bubble_count_eq_zero_of_sum_lt_four_pi hbt'.2.2.2.2.1
      (by linarith [sphereDirichletEnergy_nonneg dInf])
    have hE_lim : Tendsto (fun n ↦ sphereDirichletEnergy (d (tSeq n))) atTop
        (𝓝 (sphereDirichletEnergy dInf)) := by
      subst hK0
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hbt'.2.2.2.2.2.2.2.2.1
    have hgrad_wk := tendsto_weakSphereGrad_L2_of_weak_and_energy
      (.of_forall fun n ↦
        ((memSphereMapH1_def _).mp (hsol'.2.2.1.1 (tSeq n) (hbt'.2.1 n).1.le).2).1)
      ((memSphereMapH1_def _).mp hbt'.2.2.2.1.memSphereMapH1).1 hbt'.2.2.2.2.2.2.1 hE_lim
    refine ⟨tSeq, dInf, hbt'.1, hbt'.2.2.1, hbt'.2.2.2.1, hbt'.2.2.2.2.2.1,
      hbt'.2.2.2.2.2.2.2.1, ?_⟩
    refine hgrad_wk.congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine sphereL2NormSq_congr_ae ?_
    exact (weakSphereGrad_ae_eq_sphereVecGrad isOpen_W0 sphere_subset_compl_zero
      (((isSmoothSphereHarmonic_def _).mp hbt'.2.2.2.1).1.of_le (by simp)) i).mono
      fun z hz ↦ by dsimp at hz ⊢; rw [hz]
  · push Not at hdrop
    have hconst : ∀ τ ∈ Set.Ioi (0 : ℝ), elTotalEnergy u d τ = elTotalEnergy u d 1 := fun τ hτ ↦ by
      have hτ_eq : elTotalEnergy u d τ = 4 * Real.pi :=
        le_antisymm ((hsol'.2.2.2.2.2.1.1 0 τ le_rfl hτ.le).trans hE0) (hdrop τ hτ)
      have h1_eq : elTotalEnergy u d 1 = 4 * Real.pi :=
        le_antisymm ((hsol'.2.2.2.2.2.1.1 0 1 le_rfl zero_le_one).trans hE0) (hdrop 1 one_pos)
      rw [hτ_eq, h1_eq]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := by rw [hS]; simp
    have hstat := stationary_on_const_energy_open_convex hsol isOpen_Ioi (convex_Ioi 0) hsub
      (t₀ := 1) one_pos hconst
    have hd1_harm : IsSmoothSphereHarmonic (d 1) := (isSmoothSphereHarmonic_def _).mpr
      ⟨slice_space_cd hcl'.2.2.1 (hsub one_pos),
        hcl'.2.2.2.2.2.2.1 1 (hsub one_pos),
        fun z hz ↦ (hstat 1 one_pos z hz).2.1⟩
    let tSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have ht_pos : ∀ n : ℕ, 0 < tSeq n := fun n ↦ by dsimp only [tSeq]; positivity
    refine ⟨tSeq, d 1,
      fun m n hmn ↦ by dsimp only [tSeq]; linarith [Nat.cast_lt (α := ℝ).mpr hmn],
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, hd1_harm, ?_, ?_, ?_⟩
    · have h0 : ∀ n : ℕ, sphereHkNormSq 1 (u (tSeq n)) = 0 := fun n ↦
        sphereHkNormSq_one_eq_zero_of_eq_zero_on_sphere
          ((slice_space_cd hcl'.2.1 (hsub (ht_pos n))).of_le (by simp))
          fun z hz ↦ (hstat (tSeq n) (ht_pos n) z hz).1
      simp_rw [h0]; exact tendsto_const_nhds
    · have h0 : ∀ n : ℕ, sphereL2NormSq (fun x ↦ d (tSeq n) x - d 1 x) = 0 := fun n ↦ by
        rw [sphereL2NormSq_apply]
        exact integral_eq_zero_of_ae (.of_forall fun z ↦ by
          simp [(hstat (tSeq n) (ht_pos n) z.1 z.2).2.2])
      simp_rw [h0]; exact tendsto_const_nhds
    · have h0 : ∀ n : ℕ, (∑ i : Fin 3,
          sphereL2NormSq (fun x ↦ weakSphereGrad (d (tSeq n)) i x - sphereVecGrad i (d 1) x)) =
          0 := fun n ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [sphereL2NormSq_apply]
        have hdn : ContDiffOn ℝ 1 (d (tSeq n)) W0 :=
          (slice_space_cd hcl'.2.2.1 (hsub (ht_pos n))).of_le (by simp)
        have hd1 : ContDiffOn ℝ 1 (d 1) W0 :=
          ((isSmoothSphereHarmonic_def _).mp hd1_harm).1.of_le (by simp)
        refine integral_eq_zero_of_ae
          ((weakSphereGrad_ae_eq_sphereVecGrad isOpen_W0 sphere_subset_compl_zero hdn i).mono
            fun z hz ↦ ?_)
        dsimp at hz ⊢
        rw [hz, sphereVecGrad_eq_of_eq_on_sphere isOpen_W0 sphere_subset_compl_zero hdn hd1
          (fun y hy ↦ (hstat (tSeq n) (ht_pos n) y hy).2.2) z.2 i]
        simp
      simp_rw [h0]; exact tendsto_const_nhds

/-- Equivalent $8\pi$ doubled-energy form of bubble-free strong $H^1(\mathbb{S}^2)$ subsequence
convergence. -/
@[megatheorem_corollary]
theorem exists_strong_h1_subseq_of_initial_energy_le_eight_pi
    {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (hE : sphereL2NormSq u₀ + 2 * sphereDirichletEnergy d₀ ≤ 8 * Real.pi) :
    ∃ (tSeq : ℕ → ℝ) (dInf : Vec3 → Vec3),
      StrictMono tSeq ∧ Tendsto tSeq atTop atTop ∧ IsSmoothSphereHarmonic dInf ∧
      Tendsto (fun n ↦ sphereHkNormSq 1 (u (tSeq n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ sphereL2NormSq (fun x ↦ d (tSeq n) x - dInf x)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ i : Fin 3,
        sphereL2NormSq (fun x ↦ weakSphereGrad (d (tSeq n)) i x - sphereVecGrad i dInf x))
        atTop (𝓝 0) :=
  exists_strong_h1_subseq_of_initial_energy_le_four_pi hsol (by linarith)

/-! ### Part (4): Unconditional uniform tail local-energy smallness and boundary witnesses -/

/-- Unconditional uniform tail local-energy smallness: if $\|u(t)\|_{L^2(\mathbb{S}^2)}^2 \to 0$,
$d(t) \rightharpoonup d_\infty$ weakly in $H^1(\mathbb{S}^2)$, and $E(d(t)) \to E(d_\infty)$ as
$t \to +\infty$ for a smooth spherical harmonic map $d_\infty$, then for every $\eta > 0$ there
exist $T_\star > 0$ and $r_0 > 0$ such that $(u, d)$ has uniform small local energy from $T_\star$
at scale $r_0$ with threshold $\eta$. -/
theorem exists_hasUniformSmallLocalEnergy_of_conv {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    {dInf : Vec3 → Vec3}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (hdInf : IsSmoothSphereHarmonic dInf)
    (hu : Tendsto (fun t ↦ sphereL2NormSq (u t)) atTop (𝓝 0))
    (hd_weak : TendstoWeakSphereH1 d dInf atTop)
    (hd_E : Tendsto (fun t ↦ sphereDirichletEnergy (d t)) atTop (𝓝 (sphereDirichletEnergy dInf)))
    {η : ℝ} (hη : 0 < η) :
    ∃ Tstar > 0, ∃ r₀ > 0, HasUniformSmallLocalEnergy u d Tstar r₀ η := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  have hdInf' := (isSmoothSphereHarmonic_def _).mp hdInf
  have hdInf_h1 : MemSphereH1 dInf := ((memSphereMapH1_def _).mp hdInf.memSphereMapH1).1
  have hgrad := tendsto_weakSphereGrad_L2_of_weak_and_energy
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      ((memSphereMapH1_def _).mp (hsol'.2.2.1.1 t ht).2).1)
    hdInf_h1 hd_weak hd_E
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_uniform_small_ball_setIntegral_lt
    (int_sph (continuous_sphereVecGradNormSq_of_cd (hdInf'.1.of_le (by simp))))
    (fun z ↦ by rw [sphereVecGradNormSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (show 0 < η / 6 by linarith)
  have hcomb : Tendsto (fun t ↦ sphereL2NormSq (u t) + 2 * ∑ i : Fin 3,
        sphereL2NormSq (fun x ↦ weakSphereGrad (d t) i x - weakSphereGrad dInf i x))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hu.add (hgrad.const_mul 2)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hcomb.eventually (gt_mem_nhds (half_pos hη)))
  let Tstar : ℝ := max 1 T₀
  have hTstar_pos : 0 < Tstar := lt_of_lt_of_le zero_lt_one (le_max_left 1 T₀)
  refine ⟨Tstar, hTstar_pos, r₀, hr₀_pos, (hasUniformSmallLocalEnergy_iff ..).mpr
    ⟨hTstar_pos, hr₀_pos, fun t ht x₀ hx₀ ↦ ?_⟩⟩
  have ht0 : 0 ≤ t := (hTstar_pos.trans_le ht).le
  have htT₀ : T₀ ≤ t := (le_max_right 1 T₀).trans ht
  have hu_lp : MemLp (fun z : S2 ↦ u t z.1) 2 sphereMeasure2 :=
    ((isDivFreeTangentL2_iff _).mp (hsol'.2.2.1.1 t ht0).1).1
  have hGt_lp := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad
    ((memSphereMapH1_def _).mp (hsol'.2.2.1.1 t ht0).2).1)).2.1
  have hGi_lp := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hdInf_h1)).2.1
  have int_sq_lp : ∀ {f : S2 → Vec3}, MemLp f 2 sphereMeasure2 →
      Integrable (fun z : S2 ↦ ‖f z‖ ^ 2) sphereMeasure2 := fun {f} hf ↦ by
    have hm : Integrable (fun z : S2 ↦ ‖f z‖ * ‖f z‖) sphereMeasure2 :=
      hf.norm.integrable_mul hf.norm
    simpa only [← sq] using hm
  let A : Set S2 := {z : S2 | ‖z.1 - x₀‖ < r₀}
  have hi_u : Integrable (fun z : S2 ↦ ‖u t z.1‖ ^ 2) sphereMeasure2 := int_sq_lp hu_lp
  have hi_Gt : Integrable (fun z : S2 ↦ ∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1‖ ^ 2)
      sphereMeasure2 := integrable_finsetSum _ fun i _ ↦ int_sq_lp (hGt_lp i)
  have hi_Gi : Integrable (fun z : S2 ↦ ∑ i : Fin 3, ‖weakSphereGrad dInf i z.1‖ ^ 2)
      sphereMeasure2 := integrable_finsetSum _ fun i _ ↦ int_sq_lp (hGi_lp i)
  have hi_diff : Integrable (fun z : S2 ↦
      ∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1 - weakSphereGrad dInf i z.1‖ ^ 2)
      sphereMeasure2 := integrable_finsetSum _ fun i _ ↦ int_sq_lp ((hGt_lp i).sub (hGi_lp i))
  have hpt : ∀ z : S2,
      ‖u t z.1‖ ^ 2 + ∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1‖ ^ 2 ≤
        ‖u t z.1‖ ^ 2 + (2 * ∑ i : Fin 3, ‖weakSphereGrad dInf i z.1‖ ^ 2 +
          2 * ∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1 - weakSphereGrad dInf i z.1‖ ^ 2) :=
    fun z ↦ by
      gcongr
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set a := weakSphereGrad (d t) i z.1; set b := weakSphereGrad dInf i z.1
      have htri : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
        simpa [add_comm] using norm_le_norm_sub_add a b
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b),
        sq_nonneg (‖b‖ - ‖a - b‖)]
  have hi_rhs : Integrable (fun z : S2 ↦
      2 * ∑ i : Fin 3, ‖weakSphereGrad dInf i z.1‖ ^ 2 +
        2 * ∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1 - weakSphereGrad dInf i z.1‖ ^ 2)
      sphereMeasure2 := (hi_Gi.const_mul 2).add (hi_diff.const_mul 2)
  have h1 := integral_mono (μ := sphereMeasure2.restrict A) (hi_u.add hi_Gt).integrableOn
    (hi_u.add hi_rhs).integrableOn hpt
  dsimp only [Pi.add_apply] at h1
  rw [integral_add hi_u.integrableOn hi_rhs.integrableOn,
      integral_add (hi_Gi.const_mul 2).integrableOn (hi_diff.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at h1
  have hu_le : (∫ z in A, ‖u t z.1‖ ^ 2 ∂sphereMeasure2) ≤ sphereL2NormSq (u t) := by
    rw [sphereL2NormSq_apply]
    exact setIntegral_le_integral hi_u (.of_forall fun _ ↦ sq_nonneg _)
  have hdiff_le : (∫ z in A,
        (∑ i : Fin 3, ‖weakSphereGrad (d t) i z.1 - weakSphereGrad dInf i z.1‖ ^ 2)
        ∂sphereMeasure2) ≤
      ∑ i : Fin 3, sphereL2NormSq (fun x ↦ weakSphereGrad (d t) i x - weakSphereGrad dInf i x) := by
    refine (setIntegral_le_integral hi_diff
      (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq ?_
    rw [integral_finsetSum _ fun i _ ↦ int_sq_lp
      (show MemLp (fun z : S2 ↦ weakSphereGrad (d t) i z.1 - weakSphereGrad dInf i z.1) 2
        sphereMeasure2 from (hGt_lp i).sub (hGi_lp i))]
    simp_rw [sphereL2NormSq_apply]
  have hGi_eq : (∫ z in A, (∑ i : Fin 3, ‖weakSphereGrad dInf i z.1‖ ^ 2) ∂sphereMeasure2) =
      ∫ z in A, sphereVecGradNormSq dInf z.1 ∂sphereMeasure2 := by
    have hae := ae_all_iff.mpr fun i ↦
      weakSphereGrad_ae_eq_sphereVecGrad isOpen_W0 sphere_subset_compl_zero
        (hdInf'.1.of_le (by simp)) i
    refine integral_congr_ae ((ae_restrict_of_ae hae).mono fun z hz ↦ ?_)
    dsimp at hz ⊢
    rw [sphereVecGradNormSq_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]
  have hGi_lt : (∫ z in A, (∑ i : Fin 3, ‖weakSphereGrad dInf i z.1‖ ^ 2) ∂sphereMeasure2) <
      η / 6 := hGi_eq ▸ hr₀ x₀ hx₀
  have hT₀t := hT₀ t htT₀
  linarith

private lemma setIntegral_local_energy_sphereIdMap (A : Set S2) :
    (∫ z in A,
      (‖(0 : Vec3)‖ ^ 2 + ∑ i : Fin 3, ‖weakSphereGrad sphereIdMap i z.1‖ ^ 2)
      ∂sphereMeasure2) =
    ∫ _ in A, (2 : ℝ) ∂sphereMeasure2 := by
  have hae := ae_all_iff.mpr fun i ↦
    weakSphereGrad_ae_eq_sphereVecGrad isOpen_univ (Set.subset_univ _)
      (show ContDiffOn ℝ 1 sphereIdMap Set.univ from by
        rw [sphereIdMap_def]; exact contDiff_id.contDiffOn) i
  refine integral_congr_ae ((ae_restrict_of_ae hae).mono fun z hz ↦ ?_)
  dsimp at hz ⊢
  rw [norm_zero, zero_pow two_ne_zero, zero_add]
  have hsum : (∑ i : Fin 3, ‖weakSphereGrad sphereIdMap i z.1‖ ^ 2) =
      sphereVecGradNormSq sphereIdMap z.1 := by
    rw [sphereVecGradNormSq_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]
  rw [hsum, sphereVecGradNormSq_sphereIdMap z.2]

/-- Positive witness: the stationary degree-$1$ configuration $(0, \omega_{\mathrm{id}})$ satisfies
uniform small local energy from $T_\star = 1$ at scale $r_0 = 1$ with threshold $8\pi$. -/
theorem hasUniformSmallLocalEnergy_stationary_sphereIdMap :
    HasUniformSmallLocalEnergy (fun _ _ ↦ 0) (fun _ ↦ sphereIdMap) 1 1 (8 * Real.pi) := by
  refine ⟨zero_lt_one, zero_lt_one, fun _ _ x₀ _ ↦ ?_⟩
  rw [setIntegral_local_energy_sphereIdMap]
  exact (setIntegral_le_integral (integrable_const (2 : ℝ))
    (.of_forall fun _ ↦ by norm_num)).trans_eq (by rw [integral_sphereMeasure2_const]; ring)

/-- Non-degeneracy witness: the stationary degree-$1$ configuration $(0, \omega_{\mathrm{id}})$ has
strictly positive local energy on the open north-pole cap $\{z \in \mathbb{S}^2 : \|z - e_3\| <
1\}$. -/
theorem pos_local_energy_sphereIdMap_northPole :
    0 < ∫ z in {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - northPole‖ < 1},
      (‖(0 : Vec3)‖ ^ 2 + ∑ i : Fin 3, ‖weakSphereGrad sphereIdMap i z.1‖ ^ 2) ∂sphereMeasure2 := by
  let A : Set S2 := {z : S2 | ‖z.1 - northPole‖ < 1}
  have hA_open : IsOpen A :=
    isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hA_ne : A.Nonempty := ⟨⟨northPole, northPole_mem_sphere⟩, by simp [A]⟩
  have hA_pos : 0 < sphereMeasure2.real A :=
    ENNReal.toReal_pos (hA_open.measure_pos sphereMeasure2 hA_ne).ne' (measure_ne_top _ _)
  rw [setIntegral_local_energy_sphereIdMap A, setIntegral_const, smul_eq_mul]
  positivity

/-- Negative boundary witness: uniform small local energy from $T_\star = 0$ fails for all
$r_0, \eta \in \mathbb{R}$. -/
theorem not_hasUniformSmallLocalEnergy_zero_time (u d : ℝ → Vec3 → Vec3) (r₀ η : ℝ) :
    ¬ HasUniformSmallLocalEnergy u d 0 r₀ η := fun h ↦ lt_irrefl (0 : ℝ) h.1

/-! ### Part (5): Eventual smoothness and all-order $H^k(\mathbb{S}^2)$ exponential decay -/

/-- Every compatible, $\alpha_0$-coercive $p \in \mathbb{R}^8$ admits $\varepsilon_{\mathrm{reg}} >
0$ such that uniform small local energy at threshold $\varepsilon_{\mathrm{reg}}$ implies eventual
smoothness on $[T_\star + 1, \infty)$ with uniform $C^k \times C^{k+1}$ bounds, and upgrades
exponential $L^2(\mathbb{S}^2)$ convergence to all-order $H^k(\mathbb{S}^2)$ exponential decay. -/
@[megatheorem_corollary]
theorem exists_eventual_smooth_and_hk_exp_decay_of_small_local
    {p : Fin 8 → ℝ} {α₀ : ℝ}
    (hp : IsThermodynamicallyCompatible p) (hcoerc : HasCoerciveLeslieDissipation p α₀) :
    ∃ εReg > 0,
      ∀ (u₀ d₀ : Vec3 → Vec3) (u d : ℝ → Vec3 → Vec3) (P : ℝ → Vec3 → ℝ) (S : Finset ℝ)
        (Tstar r₀ : ℝ),
        IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S →
        HasUniformSmallLocalEnergy u d Tstar r₀ εReg →
          (Set.Ici (Tstar + 1) ⊆ Set.Ioi (0 : ℝ) \ (S : Set ℝ)) ∧
          (∀ t ≥ Tstar + 1,
            ContDiffOn ℝ ∞ (u t) ({(0 : Vec3)}ᶜ : Set Vec3) ∧
            ContDiffOn ℝ ∞ (d t) ({(0 : Vec3)}ᶜ : Set Vec3)) ∧
          (∀ k : ℕ, ∃ M ≥ 0, ∀ t ≥ Tstar + 1,
            sphereCkNorm k (u t) + sphereCkNorm (k + 1) (d t) ≤ M) ∧
          (∀ (dInf : Vec3 → Vec3) (T₁ C₁ C₂ : ℝ),
            IsSmoothSphereHarmonic dInf → 0 < C₁ → 0 < C₂ →
            (∀ t ≥ T₁,
              Real.sqrt (sphereL2NormSq (u t)) +
                Real.sqrt (sphereL2NormSq (fun x ↦ d t x - dInf x)) ≤
                C₁ * Real.exp (-C₂ * t)) →
            ∀ k : ℕ,
              (∃ K₁ > 0, ∃ K₂ > 0, ∀ t ≥ max (Tstar + 1) T₁,
                Real.sqrt (sphereHkNormSq k (u t)) +
                  Real.sqrt (sphereHkNormSq k (fun x ↦ d t x - dInf x)) ≤
                  K₁ * Real.exp (-K₂ * t)) ∧
              Tendsto (fun t ↦ sphereHkNormSq k (u t)) atTop (𝓝 0) ∧
              Tendsto (fun t ↦ sphereHkNormSq k (fun x ↦ d t x - dInf x)) atTop (𝓝 0)) := by
  obtain ⟨εReg, hεReg_pos, hεReg⟩ := huangLinWang_parabolic_eps_smoothing hp hcoerc
  refine ⟨εReg, hεReg_pos, fun u₀ d₀ u d P S Tstar r₀ hsol hsmall ↦ ?_⟩
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  have hcl' := (isClassicalELSolution_def ..).mp hsol'.2.2.2.1.2
  have hsmall' := (hasUniformSmallLocalEnergy_iff ..).mp hsmall
  obtain ⟨hS_lt, hCk⟩ := hεReg u₀ d₀ u d P S hsol Tstar r₀ hsmall
  have hsub : Set.Ici (Tstar + 1) ⊆ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := fun t ht ↦
    ⟨show (0 : ℝ) < t by linarith [hsmall'.1, Set.mem_Ici.mp ht], fun hS ↦
      not_lt_of_ge (Set.mem_Ici.mp ht) (hS_lt t hS)⟩
  have hreg : ∀ t ≥ Tstar + 1,
      ContDiffOn ℝ ∞ (u t) W0 ∧ ContDiffOn ℝ ∞ (d t) W0 := fun t ht ↦
    ⟨slice_space_cd hcl'.2.1 (hsub ht),
      slice_space_cd hcl'.2.2.1 (hsub ht)⟩
  refine ⟨hsub, hreg, hCk, fun dInf T₁ C₁ C₂ hdInf hC₁ hC₂ hl2 k ↦ ?_⟩
  have hdInf' := (isSmoothSphereHarmonic_def _).mp hdInf
  obtain ⟨M₀, -, hM₀⟩ := hCk (2 * k)
  let M : ℝ := M₀ + sphereCkNorm (2 * k) dInf
  have h2k_le : ((2 * k : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  refine exists_exp_hk_decay_of_l2_decay_and_ck_bound isOpen_W0 sphere_subset_compl_zero hC₁ hC₂
    (M := M) (T₁ := max (Tstar + 1) T₁)
    (fun t ht ↦ ((hreg t ((le_max_left _ _).trans ht)).1).of_le h2k_le)
    (fun t ht ↦ (((hreg t ((le_max_left _ _).trans ht)).2).sub hdInf'.1).of_le h2k_le)
    (fun t ht ↦ by
      have h1 := hM₀ t ((le_max_left _ _).trans ht)
      linarith [sphereCkNorm_nonneg (2 * k + 1) (d t), sphereCkNorm_nonneg (2 * k) dInf])
    (fun t ht ↦ by
      have ht1 : Tstar + 1 ≤ t := (le_max_left _ _).trans ht
      have htri := sphereCkNorm_sub_le isOpen_W0 sphere_subset_compl_zero
        (((hreg t ht1).2).of_le h2k_le) (hdInf'.1.of_le h2k_le)
      have hmono := sphereCkNorm_mono (Nat.le_succ (2 * k)) (d t)
      have h1 := hM₀ t ht1
      linarith [sphereCkNorm_nonneg (2 * k) (u t)])
    (fun t ht ↦ hl2 t ((le_max_right _ _).trans ht))

/-- Any global weak Ericksen–Leslie solution whose Dirichlet energy converges to $E(d_\infty)$ and
whose $L^2(\mathbb{S}^2)$ distance to $(0, d_\infty)$ decays exponentially is eventually smooth on
$[T_{\mathrm{reg}}, \infty)$ and decays exponentially to $(0, d_\infty)$ in every Killing Sobolev
norm $H^k(\mathbb{S}^2)$. -/
@[megatheorem_corollary]
theorem exists_eventual_smooth_and_hk_exp_decay_of_l2_exp_decay
    {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    {dInf : Vec3 → Vec3} {T₁ C₁ C₂ : ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (hdInf : IsSmoothSphereHarmonic dInf)
    (hd_E : Tendsto (fun t ↦ sphereDirichletEnergy (d t)) atTop (𝓝 (sphereDirichletEnergy dInf)))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hl2 : ∀ t ≥ T₁,
      Real.sqrt (sphereL2NormSq (u t)) +
        Real.sqrt (sphereL2NormSq (fun x ↦ d t x - dInf x)) ≤
        C₁ * Real.exp (-C₂ * t)) :
    ∃ TReg > 0,
      Set.Ici TReg ⊆ Set.Ioi (0 : ℝ) \ (S : Set ℝ) ∧
      ∀ k : ℕ,
        (∃ K₁ > 0, ∃ K₂ > 0, ∀ t ≥ TReg,
          Real.sqrt (sphereHkNormSq k (u t)) +
            Real.sqrt (sphereHkNormSq k (fun x ↦ d t x - dInf x)) ≤
            K₁ * Real.exp (-K₂ * t)) ∧
        Tendsto (fun t ↦ sphereHkNormSq k (u t)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ sphereHkNormSq k (fun x ↦ d t x - dInf x)) atTop (𝓝 0) := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  obtain ⟨εReg, hεReg_pos, hεReg⟩ :=
    exists_eventual_smooth_and_hk_exp_decay_of_small_local hsol'.1.1 hsol'.1.2.1
  have hexp_sq : Tendsto (fun t : ℝ ↦ (C₁ * Real.exp (-C₂ * t)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ C₁ * Real.exp (-C₂ * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC₂) tendsto_id)).const_mul C₁
    simpa only [zero_pow two_ne_zero] using h1.pow 2
  have hu_L2 : Tendsto (fun t ↦ sphereL2NormSq (u t)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun t ↦ sphereL2NormSq_nonneg (u t))
      ((eventually_ge_atTop T₁).mono fun t ht ↦ by
        have hrt : Real.sqrt (sphereL2NormSq (u t)) ≤ C₁ * Real.exp (-C₂ * t) :=
          le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hl2 t ht)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
        rwa [Real.sq_sqrt (sphereL2NormSq_nonneg _)] at hsq) hexp_sq
  have hd_L2 : Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ d t x - dInf x)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun t ↦ sphereL2NormSq_nonneg _)
      ((eventually_ge_atTop T₁).mono fun t ht ↦ by
        have hrt : Real.sqrt (sphereL2NormSq (fun x ↦ d t x - dInf x)) ≤
            C₁ * Real.exp (-C₂ * t) :=
          le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (hl2 t ht)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
        rwa [Real.sq_sqrt (sphereL2NormSq_nonneg _)] at hsq) hexp_sq
  obtain ⟨M, _, hM⟩ := hsol'.2.2.1.2
  have hd_weak : TendstoWeakSphereH1 d dInf atTop :=
    tendstoWeakSphereH1_of_bounded_energy_and_L2 (M := M)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        ((memSphereMapH1_def _).mp (hsol'.2.2.1.1 t ht).2).1)
      ((memSphereMapH1_def _).mp hdInf.memSphereMapH1).1
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        linarith [hM t ht, sphereL2NormSq_nonneg (u t)])
      hd_L2
  obtain ⟨Tstar, hTstar_pos, r₀, _, hsmall⟩ :=
    exists_hasUniformSmallLocalEnergy_of_conv hsol hdInf hu_L2 hd_weak hd_E hεReg_pos
  obtain ⟨hsub, _, _, hhk⟩ := hεReg u₀ d₀ u d P S Tstar r₀ hsol hsmall
  exact ⟨max (Tstar + 1) T₁, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    fun t ht ↦ hsub ((le_max_left _ _).trans (Set.mem_Ici.mp ht)),
    hhk dInf T₁ C₁ C₂ hdInf hC₁ hC₂ hl2⟩

end PaperLib.EricksenLeslie

end
