module

public import PaperLib.Analysis.PDE.EricksenLeslie.ConformalBoost
public import PaperLib.Analysis.PDE.EricksenLeslie.Hydrodynamics
public import PaperLib.Analysis.PDE.EricksenLeslie.Megatheorems

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topological Degree Invariance and Global Wirtinger Monotonicity

Conformal $K = 1$ bubble-tree witness, Wood–Eells–Lemaire $4\pi K$ bubble-count bounds, $K = 0$
strong $H^1(\mathbb{S}^2)$ convergence upgrade, continuity (under standard Lean axioms) of
holomorphic/anti-holomorphic Wirtinger energies and pullback Jacobian integral along
$L^2$-continuous bounded-energy curves with continuous Dirichlet energy, preconnected homotopy
invariance of the intrinsic $H^1(\mathbb{S}^2; \mathbb{S}^2)$ degree $\mathrm{deg}_{H^1}$,
global dissipation integrability and singular-jump Wirtinger monotonicity across finite singular
sets, and same-chirality minority-energy decay.

## Main declarations

- `isAsymptoticBubbleTree_conformalBoost`, `four_pi_mul_le_sum_bubble_dirichletEnergy`,
  `bubble_count_eq_zero_of_sum_lt_four_pi`, `tendsto_weakSphereGrad_L2_of_bubbleTree_zero`:
  conformal $K = 1$ bubble-tree witness, $4\pi K$ bubble-count bounds, and $K = 0$ strong $H^1$
  upgrade (under standard Lean axioms).
- `continuousOn_sphereHolEnergy`, `continuousOn_sphereAntiHolEnergy`,
  `continuousOn_sphereJacobianIntegral`, `sphereH1Degree_const_on_preconnected`:
  continuity of $E_\partial$, $E_{\bar{\partial}}$, and $\mathcal{J}_{\mathbb{S}^2}$ along
  $L^2$-continuous $H^1(\mathbb{S}^2; \mathbb{S}^2)$ curves with continuous Dirichlet energy, and
  homotopy invariance of $\mathrm{deg}_{H^1}$ on preconnected subsets (under standard Lean axioms).
- `integrableOn_elDissipationDensity_sdiff`, `holExcess_add_integral_dissipation_le`,
  `antiHolExcess_add_integral_dissipation_le`, `holExcess_mono`, `antiHolExcess_mono`,
  `min_wirtinger_excess_mono`: global dissipation integrability and singular-jump Wirtinger
  monotonicity (under standard Lean axioms).
- `tendsto_min_wirtinger_zero_of_same_chirality`: same-chirality minority-energy decay (under
  standard Lean axioms).

## References

- H. Brezis & L. Nirenberg, *Degree theory and BMO; part I: Compact manifolds without boundaries*,
  Selecta Math. (N.S.) **1** (1995), 197–263, `doi:10.1007/bf01671566`.
- J. Eells & L. Lemaire, *A report on harmonic maps*, Bull. London Math. Soc. **10** (1978), 1–68,
  `doi:10.1112/blms/10.1.1`.
- F. Hélein, *Harmonic Maps, Conservation Laws and Moving Frames*, Cambridge University Press,
  2002, `doi:10.1017/cbo9780511543036`.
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
- P. M. Topping, *Rigidity in the harmonic map heat flow*, J. Differential Geom. **45** (1997),
  593–610, `doi:10.4310/jdg/1214459844`.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

private noncomputable abbrev S2 := Metric.sphere (0 : Vec3) 1

/-! ### Part (1): Conformal $K = 1$ bubble-tree witness, bubble-count bounds, and $K = 0$ upgrade -/

private lemma sphereHkNormSq_zero_eq (k : ℕ) :
    sphereHkNormSq k (fun _ : Vec3 ↦ (0 : Vec3)) = 0 := by
  have hik : ∀ w : List (Fin 3 × Fin 3),
      iteratedKillingDeriv w (fun _ : Vec3 ↦ (0 : Vec3)) = fun _ ↦ 0 := fun w ↦ by
    induction w with
    | nil => rw [iteratedKillingDeriv_nil]
    | cons p w ih =>
      rcases p with ⟨i, j⟩
      rw [iteratedKillingDeriv_cons, ih]; funext x; ext α
      simp [killingDerivVec_apply, killingDerivScalar_apply, coordPartialDeriv_apply]
  rw [sphereHkNormSq_apply]
  refine Finset.sum_eq_zero fun m _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  rw [hik, sphereL2NormSq_apply]; simp

/-- The conformal Möbius boost trajectory $(u \equiv 0,\, d(t) := b_t,\, \mathcal{S} := \emptyset)$
admits $(t_n := n + 1,\, d_\infty := e_3,\, \{\omega_{\mathrm{id}}\})$ as a valid asymptotic
bubble-tree decomposition with $K = 1$ bubble. -/
theorem isAsymptoticBubbleTree_conformalBoost :
    IsAsymptoticBubbleTree (fun _ _ ↦ 0) conformalBoost ∅ (fun n : ℕ ↦ (n : ℝ) + 1)
      (fun _ ↦ northPole) 1 (fun _ ↦ sphereIdMap) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hw := (tendstoWeakSphereH1_def conformalBoost (fun _ ↦ northPole) atTop).mp
    tendstoWeakSphereH1_conformalBoost_northPole
  rw [isAsymptoticBubbleTree_def]
  refine ⟨fun m n h ↦ by dsimp only; linarith [Nat.cast_lt (α := ℝ).mpr h],
    fun n ↦ ⟨show (0 : ℝ) < (n : ℝ) + 1 by positivity, by simp⟩, ht,
    isSmoothSphereHarmonic_const_northPole,
    fun _ ↦ ⟨isSmoothSphereHarmonic_sphereIdMap, by
      rw [sphereDirichletEnergy_sphereIdMap]; positivity⟩,
    by simp_rw [sphereHkNormSq_zero_eq]; exact tendsto_const_nhds,
    (tendstoWeakSphereH1_def _ _ _).mpr ⟨fun Ψ hΨ ↦ (hw.1 Ψ hΨ).comp ht,
      fun i Ψ hΨ ↦ (hw.2 i Ψ hΨ).comp ht⟩,
    tendsto_L2_conformalBoost_northPole.comp ht, ?_, ?_⟩
  · simp_rw [sphereDirichletEnergy_conformalBoost, sphereDirichletEnergy_const_northPole,
      sphereDirichletEnergy_sphereIdMap]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, zero_add]
    exact tendsto_const_nhds
  · simp_rw [sphereJacobianIntegral_conformalBoost, sphereJacobianIntegral_const_northPole,
      sphereJacobianIntegral_sphereIdMap]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, zero_add]
    exact tendsto_const_nhds

/-- Every asymptotic bubble-tree decomposition with $K$ bubbles satisfies
$4\pi K \le \sum_{j=1}^K E(\omega_j)$. -/
theorem four_pi_mul_le_sum_bubble_dirichletEnergy
    {u d : ℝ → Vec3 → Vec3} {S : Finset ℝ} {tSeq : ℕ → ℝ} {dInf : Vec3 → Vec3} {K : ℕ}
    {bubbles : Fin K → Vec3 → Vec3}
    (hbt : IsAsymptoticBubbleTree u d S tSeq dInf K bubbles) :
    4 * Real.pi * (K : ℝ) ≤ ∑ j : Fin K, sphereDirichletEnergy (bubbles j) := by
  have hbub := ((isAsymptoticBubbleTree_def ..).mp hbt).2.2.2.2.1
  calc 4 * Real.pi * (K : ℝ) = ∑ _j : Fin K, (4 * Real.pi) := by simp [mul_comm]
    _ ≤ ∑ j : Fin K, sphereDirichletEnergy (bubbles j) := Finset.sum_le_sum fun j _ ↦
        four_pi_le_dirichletEnergy_of_ne_zero (hbub j).1 (hbub j).2.ne'

/-- An asymptotic bubble-tree decomposition whose bubbles have total Dirichlet energy strictly
below $4\pi$ has $K = 0$ bubbles. -/
theorem bubble_count_eq_zero_of_sum_lt_four_pi
    {u d : ℝ → Vec3 → Vec3} {S : Finset ℝ} {tSeq : ℕ → ℝ} {dInf : Vec3 → Vec3} {K : ℕ}
    {bubbles : Fin K → Vec3 → Vec3}
    (hbt : IsAsymptoticBubbleTree u d S tSeq dInf K bubbles)
    (hlt : (∑ j : Fin K, sphereDirichletEnergy (bubbles j)) < 4 * Real.pi) : K = 0 := by
  by_contra hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  nlinarith [four_pi_mul_le_sum_bubble_dirichletEnergy hbt, Real.pi_pos]

/-- Unconditionally, any asymptotic bubble tree with $K = 0$ bubbles and
$d(t_n) \in H^1(\mathbb{S}^2; \mathbb{R}^3)$ upgrades to strong $L^2(\mathbb{S}^2)$ gradient
convergence $\sum_{i=1}^3 \|(\nabla_{\mathbb{S}^2}^{\mathrm{wk}} d(t_n))_i -
(\nabla_{\mathbb{S}^2} d_\infty)_i\|_{L^2(\mathbb{S}^2)}^2 \to 0$. -/
theorem tendsto_weakSphereGrad_L2_of_bubbleTree_zero {u d : ℝ → Vec3 → Vec3} {S : Finset ℝ}
    {tSeq : ℕ → ℝ} {dInf : Vec3 → Vec3} {K : ℕ} {bubbles : Fin K → Vec3 → Vec3}
    (hbt : IsAsymptoticBubbleTree u d S tSeq dInf K bubbles) (hK : K = 0)
    (hd : ∀ n, MemSphereH1 (d (tSeq n))) :
    Tendsto (fun n ↦ ∑ i : Fin 3,
      sphereL2NormSq (fun x ↦ weakSphereGrad (d (tSeq n)) i x - sphereVecGrad i dInf x))
      atTop (𝓝 0) := by
  subst hK
  have hbt' := (isAsymptoticBubbleTree_def ..).mp hbt
  have hdInf_harm := hbt'.2.2.2.1
  have hE : Tendsto (fun n ↦ sphereDirichletEnergy (d (tSeq n))) atTop
      (𝓝 (sphereDirichletEnergy dInf)) := by
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hbt'.2.2.2.2.2.2.2.2.1
  refine (tendsto_weakSphereGrad_L2_of_weak_and_energy (.of_forall hd)
    ((memSphereMapH1_def _).mp hdInf_harm.memSphereMapH1).1 hbt'.2.2.2.2.2.2.1 hE).congr
      fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hae := weakSphereGrad_ae_eq_sphereVecGrad isClosed_singleton.isOpen_compl
    sphere_subset_compl_zero (((isSmoothSphereHarmonic_def dInf).mp hdInf_harm).1.of_le (by simp)) i
  simp_rw [sphereL2NormSq_apply]
  exact integral_congr_ae (hae.mono fun z hz ↦ by dsimp at hz ⊢; rw [hz])

/-! ### Private analytic helpers for Parts (2) and (3) -/

section WirtingerMonotonicityHelpers

private noncomputable def signedWirtingerExcess (σ : ℝ) (u d : ℝ → Vec3 → Vec3) (τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sphereL2NormSq (u τ) +
    (1 / 4 : ℝ) * ∫ z : S2, (∑ i : Fin 3,
      ‖weakSphereGrad (d τ) i z.1 +
        σ • crossProd3 (d τ z.1) (sphereAngDeriv (d τ) i z.1)‖ ^ 2) ∂sphereMeasure2

private lemma signedWirtingerExcess_neg_one (u d : ℝ → Vec3 → Vec3) (τ : ℝ) :
    signedWirtingerExcess (-1) u d τ =
      (1 / 2 : ℝ) * sphereL2NormSq (u τ) + 2 * sphereHolEnergy (d τ) := by
  simp only [signedWirtingerExcess, sphereHolEnergy_def, ← mul_assoc]
  congr 1; congr 1
  · norm_num
  · exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [neg_one_smul, ← sub_eq_add_neg])

private lemma signedWirtingerExcess_one (u d : ℝ → Vec3 → Vec3) (τ : ℝ) :
    signedWirtingerExcess 1 u d τ =
      (1 / 2 : ℝ) * sphereL2NormSq (u τ) + 2 * sphereAntiHolEnergy (d τ) := by
  simp only [signedWirtingerExcess, sphereAntiHolEnergy_def, ← mul_assoc]
  congr 1; congr 1
  · norm_num
  · exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ by rw [one_smul])

private lemma norm_sq_crossProd3_le (u v : Vec3) : ‖crossProd3 u v‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hsq : ‖crossProd3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, Real.norm_eq_abs,
      sq_abs, RCLike.inner_apply, conj_trivial, crossProd3_apply_zero, crossProd3_apply_one,
      crossProd3_apply_two]; ring
  nlinarith [sq_nonneg ⟪u, v⟫]

private lemma norm_crossProd3_le (u v : Vec3) : ‖crossProd3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  nlinarith [norm_sq_crossProd3_le u v, norm_nonneg (crossProd3 u v),
    mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private lemma inner_crossProd3_swap_left (a b c : Vec3) :
    ⟪crossProd3 a b, c⟫ = ⟪b, crossProd3 c a⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two]; ring

private lemma crossProd3_sub_right (u v w : Vec3) :
    crossProd3 u (v - w) = crossProd3 u v - crossProd3 u w := by
  ext α; fin_cases α <;> simp <;> ring

private lemma continuous_crossProd3 : Continuous (fun p : Vec3 × Vec3 ↦ crossProd3 p.1 p.2) := by
  have p1 := fun k : Fin 3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
    (continuous_fst (Y := Vec3))
  have p2 := fun k : Fin 3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
    (continuous_snd (X := Vec3))
  simp_rw [crossProd3_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
  fin_cases α
  · exact ((p1 1).mul (p2 2)).sub ((p1 2).mul (p2 1))
  · exact ((p1 2).mul (p2 0)).sub ((p1 0).mul (p2 2))
  · exact ((p1 0).mul (p2 1)).sub ((p1 1).mul (p2 0))

private lemma lp_sub {f g : S2 → Vec3} (hf : MemLp f 2 sphereMeasure2)
    (hg : MemLp g 2 sphereMeasure2) : MemLp (fun z ↦ f z - g z) 2 sphereMeasure2 := hf.sub hg

private lemma lp_add {f g : S2 → Vec3} (hf : MemLp f 2 sphereMeasure2)
    (hg : MemLp g 2 sphereMeasure2) : MemLp (fun z ↦ f z + g z) 2 sphereMeasure2 := hf.add hg

private lemma int_add {f g : S2 → ℝ} (hf : Integrable f sphereMeasure2)
    (hg : Integrable g sphereMeasure2) : Integrable (fun z ↦ f z + g z) sphereMeasure2 := hf.add hg

private lemma int_norm_sq {f : S2 → Vec3} (hf : MemLp f 2 sphereMeasure2) :
    Integrable (fun z ↦ ‖f z‖ ^ 2) sphereMeasure2 :=
  (hf.norm.integrable_mul hf.norm).congr (.of_forall fun _ ↦ by simp [sq])

private lemma int_inner {f g : S2 → Vec3} (hf : MemLp f 2 sphereMeasure2)
    (hg : MemLp g 2 sphereMeasure2) : Integrable (fun z ↦ ⟪f z, g z⟫) sphereMeasure2 :=
  (hf.norm.integrable_mul hg.norm).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f z) (g z))

private lemma abs_int_inner_le {f g : S2 → Vec3} (hf : MemLp f 2 sphereMeasure2)
    (hg : MemLp g 2 sphereMeasure2) :
    |∫ z, ⟪f z, g z⟫ ∂sphereMeasure2| ≤
      Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂sphereMeasure2) * Real.sqrt (∫ z, ‖g z‖ ^ 2 ∂sphereMeasure2) := by
  have h1 : |∫ z, ⟪f z, g z⟫ ∂sphereMeasure2| ≤ ∫ z, ‖f z‖ * ‖g z‖ ∂sphereMeasure2 :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (integral_mono (int_inner hf hg).norm (hf.norm.integrable_mul hg.norm) fun z ↦
        Real.norm_eq_abs _ ▸ abs_real_inner_le_norm (f z) (g z))
  have h2 : (∫ z, ‖f z‖ * ‖g z‖ ∂sphereMeasure2) ≤
      Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂sphereMeasure2) * Real.sqrt (∫ z, ‖g z‖ ^ 2 ∂sphereMeasure2) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa [ENNReal.ofReal_ofNat] using hf) (by simpa [ENNReal.ofReal_ofNat] using hg)
  exact h1.trans h2

private lemma memLp_coord_smul {f : S2 → Vec3} (hf : MemLp f 2 sphereMeasure2) (a : Fin 3) :
    MemLp (fun z : S2 ↦ z.1 a • f z) 2 sphereMeasure2 :=
  hf.norm.mono'
    ((((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtype_val).aestronglyMeasurable
      ).smul hf.aestronglyMeasurable)
    (.of_forall fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((PiLp.norm_apply_le z.1 a).trans (mem_sphere_zero_iff_norm.mp z.2).le))

private lemma memLp_sphereAngDeriv {d : Vec3 → Vec3} (hd : MemSphereH1 d) (i : Fin 3) :
    MemLp (fun z : S2 ↦ sphereAngDeriv d i z.1) 2 sphereMeasure2 := by
  have hG := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hd)).2.1
  fin_cases i
  · simp only [Fin.zero_eta, sphereAngDeriv_zero]
    exact lp_sub (memLp_coord_smul (hG 1) 2) (memLp_coord_smul (hG 2) 1)
  · simp only [Fin.mk_one, sphereAngDeriv_one]
    exact lp_sub (memLp_coord_smul (hG 2) 0) (memLp_coord_smul (hG 0) 2)
  · simp only [Fin.reduceFinMk, sphereAngDeriv_two]
    exact lp_sub (memLp_coord_smul (hG 0) 1) (memLp_coord_smul (hG 1) 0)

private lemma memLp_crossProd3_unit_left {u v : S2 → Vec3}
    (hu_m : AEStronglyMeasurable u sphereMeasure2)
    (hu1 : ∀ᵐ z ∂sphereMeasure2, ‖u z‖ = 1) (hv : MemLp v 2 sphereMeasure2) :
    MemLp (fun z ↦ crossProd3 (u z) (v z)) 2 sphereMeasure2 :=
  hv.norm.mono'
    (continuous_crossProd3.comp_aestronglyMeasurable (hu_m.prodMk hv.aestronglyMeasurable))
    (hu1.mono fun z hz ↦ by simpa [hz] using norm_crossProd3_le (u z) (v z))

private lemma memLp_crossProd3_bdd_right {u v : S2 → Vec3} (hu : MemLp u 2 sphereMeasure2)
    (hv_m : AEStronglyMeasurable v sphereMeasure2) {C : ℝ}
    (hvb : ∀ᵐ z ∂sphereMeasure2, ‖v z‖ ≤ C) :
    MemLp (fun z ↦ crossProd3 (u z) (v z)) 2 sphereMeasure2 :=
  (hu.norm.const_mul C).mono'
    (continuous_crossProd3.comp_aestronglyMeasurable (hu.aestronglyMeasurable.prodMk hv_m))
    (hvb.mono fun z hz ↦ by
      rw [mul_comm]
      exact (norm_crossProd3_le (u z) (v z)).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))

private lemma memLp_crossProd3_diff {d d₀ Φ : Vec3 → Vec3} (hd : MemSphereMapH1 d)
    (hd₀ : MemSphereMapH1 d₀) (hΦ : MemLp (fun z : S2 ↦ Φ z.1) 2 sphereMeasure2) :
    MemLp (fun z : S2 ↦ crossProd3 (Φ z.1) (d z.1 - d₀ z.1)) 2 sphereMeasure2 := by
  have hd' := (memSphereMapH1_def d).mp hd
  have hd₀' := (memSphereMapH1_def d₀).mp hd₀
  have hdL := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hd'.1)).1
  have hd₀L := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hd₀'.1)).1
  exact memLp_crossProd3_bdd_right (C := 2) hΦ (lp_sub hdL hd₀L).aestronglyMeasurable
    ((hd'.2.1.and hd₀'.2.1).mono fun _ ⟨h1, h2⟩ ↦ (norm_sub_le _ _).trans (by linarith [h1, h2]))

private lemma integral_norm_sq_sphereAngDeriv_le {d : Vec3 → Vec3} (hd : MemSphereH1 d)
    (i : Fin 3) :
    (∫ z : S2, ‖sphereAngDeriv d i z.1‖ ^ 2 ∂sphereMeasure2) ≤ 4 * sphereDirichletEnergy d := by
  have hG := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hd)).2.1
  have hle : ∀ z : S2, ‖sphereAngDeriv d i z.1‖ ^ 2 ≤
      2 * ∑ j : Fin 3, ‖weakSphereGrad d j z.1‖ ^ 2 := fun z ↦ by
    have hsq : ∀ a b : Fin 3, ‖z.1 a • weakSphereGrad d b z.1‖ ^ 2 ≤
        ‖weakSphereGrad d b z.1‖ ^ 2 := fun a b ↦
      pow_le_pow_left₀ (norm_nonneg _) (by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((PiLp.norm_apply_le z.1 a).trans (mem_sphere_zero_iff_norm.mp z.2).le)) 2
    have hsub : ∀ u v : Vec3, ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v ↦ by
      rw [norm_sub_sq_real]
      nlinarith [(abs_le.mp (abs_real_inner_le_norm u v)).1, sq_nonneg (‖u‖ - ‖v‖)]
    fin_cases i
    · have := hsub (z.1 2 • weakSphereGrad d 1 z.1) (z.1 1 • weakSphereGrad d 2 z.1)
      simp only [Fin.zero_eta, sphereAngDeriv_zero, Fin.sum_univ_three]
      nlinarith [hsq 2 1, hsq 1 2, sq_nonneg ‖weakSphereGrad d 0 z.1‖]
    · have := hsub (z.1 0 • weakSphereGrad d 2 z.1) (z.1 2 • weakSphereGrad d 0 z.1)
      simp only [Fin.mk_one, sphereAngDeriv_one, Fin.sum_univ_three]
      nlinarith [hsq 0 2, hsq 2 0, sq_nonneg ‖weakSphereGrad d 1 z.1‖]
    · have := hsub (z.1 1 • weakSphereGrad d 0 z.1) (z.1 0 • weakSphereGrad d 1 z.1)
      simp only [Fin.reduceFinMk, sphereAngDeriv_two, Fin.sum_univ_three]
      nlinarith [hsq 1 0, hsq 0 1, sq_nonneg ‖weakSphereGrad d 2 z.1‖]
  have hint := integral_mono (int_norm_sq (memLp_sphereAngDeriv hd i))
    ((integrable_finsetSum _ fun j _ ↦ int_norm_sq (hG j)).const_mul 2) hle
  rw [integral_const_mul] at hint; rw [sphereDirichletEnergy_def]; linarith

private lemma tendsto_integral_crossProd3_diff_zero {ι : Type*} {l : Filter ι}
    {d : ι → Vec3 → Vec3} {d₀ Φ : Vec3 → Vec3}
    (hd : ∀ᶠ τ in l, MemSphereMapH1 (d τ)) (hd₀ : MemSphereMapH1 d₀)
    (hΦ : MemLp (fun z : S2 ↦ Φ z.1) 2 sphereMeasure2)
    (hL2 : Tendsto (fun τ ↦ sphereL2NormSq (fun x ↦ d τ x - d₀ x)) l (𝓝 0)) :
    Tendsto (fun τ ↦ ∫ z : S2, ‖crossProd3 (Φ z.1) (d τ z.1 - d₀ z.1)‖ ^ 2 ∂sphereMeasure2)
      l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨ψ, -, hψ_le, hψ_c, -⟩ :=
    (show MemLp (fun z : S2 ↦ Φ z.1) (ENNReal.ofReal 2) sphereMeasure2 by
      simpa [ENNReal.ofReal_ofNat] using hΦ)
      |>.exists_hasCompactSupport_integral_rpow_sub_le two_pos (by positivity : 0 < ε / 16)
  have hψ_sq : (∫ z : S2, ‖Φ z.1 - ψ z‖ ^ 2 ∂sphereMeasure2) ≤ ε / 16 := by
    simpa [Real.rpow_two] using hψ_le
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_c.continuousOn
  set C : ℝ := 2 * (max B 0) ^ 2 + 1
  have hC : 0 < C := by positivity
  have hψ_lp : MemLp ψ 2 sphereMeasure2 := .of_bound hψ_c.aestronglyMeasurable (max B 0)
    (.of_forall fun z ↦ (hB z (Set.mem_univ z)).trans (le_max_left B 0))
  filter_upwards [hd, hL2.eventually (gt_mem_nhds (div_pos (half_pos hε) hC))] with τ hτ hτL2
  have hτ' := (memSphereMapH1_def (d τ)).mp hτ
  have hd₀' := (memSphereMapH1_def d₀).mp hd₀
  have hdτ_lp := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hτ'.1)).1
  have hd₀_lp := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hd₀'.1)).1
  have hdiff_bdd : ∀ᵐ z : S2 ∂sphereMeasure2, ‖d τ z.1 - d₀ z.1‖ ≤ 2 :=
    (hτ'.2.1.and hd₀'.2.1).mono fun z ⟨h1, h2⟩ ↦ (norm_sub_le _ _).trans (by linarith [h1, h2])
  have hi1 := (int_norm_sq (lp_sub hΦ hψ_lp)).const_mul 8
  have hi2 := (int_norm_sq (lp_sub hdτ_lp hd₀_lp)).const_mul (2 * (max B 0) ^ 2)
  have hpt : ∀ᵐ z : S2 ∂sphereMeasure2,
      ‖crossProd3 (Φ z.1) (d τ z.1 - d₀ z.1)‖ ^ 2 ≤
        8 * ‖Φ z.1 - ψ z‖ ^ 2 + (2 * (max B 0) ^ 2) * ‖d τ z.1 - d₀ z.1‖ ^ 2 :=
    hdiff_bdd.mono fun z hz ↦ by
      have hΦ_tri : ‖Φ z.1‖ ^ 2 ≤ 2 * ‖Φ z.1 - ψ z‖ ^ 2 + 2 * ‖ψ z‖ ^ 2 := by
        have h1 : ‖Φ z.1‖ ≤ ‖Φ z.1 - ψ z‖ + ‖ψ z‖ := by
          simpa [sub_add_cancel] using norm_add_le (Φ z.1 - ψ z) (ψ z)
        nlinarith [sq_nonneg (‖Φ z.1 - ψ z‖ - ‖ψ z‖), norm_nonneg (Φ z.1),
          norm_nonneg (Φ z.1 - ψ z), norm_nonneg (ψ z)]
      have hψB : ‖ψ z‖ ^ 2 ≤ (max B 0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hB z (Set.mem_univ z)).trans (le_max_left B 0)) 2
      have hdiff_sq : ‖d τ z.1 - d₀ z.1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (d τ z.1 - d₀ z.1)]
      have hcr := norm_sq_crossProd3_le (Φ z.1) (d τ z.1 - d₀ z.1)
      nlinarith [sq_nonneg ‖Φ z.1 - ψ z‖, sq_nonneg ‖d τ z.1 - d₀ z.1‖]
  have hint_le : (∫ z : S2, ‖crossProd3 (Φ z.1) (d τ z.1 - d₀ z.1)‖ ^ 2 ∂sphereMeasure2) ≤
      8 * (∫ z : S2, ‖Φ z.1 - ψ z‖ ^ 2 ∂sphereMeasure2) +
        (2 * (max B 0) ^ 2) * sphereL2NormSq (fun x ↦ d τ x - d₀ x) := by
    refine (integral_mono_ae (int_norm_sq (memLp_crossProd3_diff hτ hd₀ hΦ))
      (int_add hi1 hi2) hpt).trans_eq ?_
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, sphereL2NormSq_apply]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hlt1 : C * sphereL2NormSq (fun x ↦ d τ x - d₀ x) < ε / 2 := by
    have := mul_lt_mul_of_pos_left hτL2 hC; rwa [mul_div_cancel₀ _ hC.ne'] at this
  dsimp only [C] at hlt1
  nlinarith [sphereL2NormSq_nonneg (fun x ↦ d τ x - d₀ x)]

private lemma tendsto_weak_sphereAngDeriv {ι : Type*} {l : Filter ι}
    {d : ι → Vec3 → Vec3} {d₀ Ψ : Vec3 → Vec3}
    (hd : ∀ᶠ τ in l, MemSphereH1 (d τ)) (hd₀ : MemSphereH1 d₀)
    (hweak : TendstoWeakSphereH1 d d₀ l) (i : Fin 3)
    (hΨ : MemLp (fun z : S2 ↦ Ψ z.1) 2 sphereMeasure2) :
    Tendsto (fun τ ↦ ∫ z : S2, ⟪sphereAngDeriv (d τ) i z.1, Ψ z.1⟫ ∂sphereMeasure2)
      l (𝓝 (∫ z : S2, ⟪sphereAngDeriv d₀ i z.1, Ψ z.1⟫ ∂sphereMeasure2)) := by
  have hpart : ∀ a b : Fin 3,
      Tendsto (fun τ ↦ ∫ z : S2, ⟪z.1 a • weakSphereGrad (d τ) b z.1, Ψ z.1⟫ ∂sphereMeasure2)
        l (𝓝 (∫ z : S2, ⟪z.1 a • weakSphereGrad d₀ b z.1, Ψ z.1⟫ ∂sphereMeasure2)) := fun a b ↦ by
    have htest := ((tendstoWeakSphereH1_def d d₀ l).mp hweak).2 b (fun x ↦ x a • Ψ x)
      (memLp_coord_smul hΨ a)
    have heq : ∀ v : Vec3 → Vec3,
        (∫ z : S2, ⟪weakSphereGrad v b z.1, z.1 a • Ψ z.1⟫ ∂sphereMeasure2) =
        ∫ z : S2, ⟪z.1 a • weakSphereGrad v b z.1, Ψ z.1⟫ ∂sphereMeasure2 := fun v ↦
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only; rw [real_inner_smul_right, real_inner_smul_left])
    rw [heq d₀] at htest; exact htest.congr fun τ ↦ heq (d τ)
  have hsub_eq : ∀ (a b c e : Fin 3) (v : Vec3 → Vec3), MemSphereH1 v →
      (∫ z : S2, ⟪z.1 a • weakSphereGrad v b z.1 - z.1 c • weakSphereGrad v e z.1, Ψ z.1⟫
        ∂sphereMeasure2) =
      (∫ z : S2, ⟪z.1 a • weakSphereGrad v b z.1, Ψ z.1⟫ ∂sphereMeasure2) -
        ∫ z : S2, ⟪z.1 c • weakSphereGrad v e z.1, Ψ z.1⟫ ∂sphereMeasure2 := fun a b c e v hv ↦ by
    have hG := ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hv)).2.1
    simp_rw [inner_sub_left]
    exact integral_sub (int_inner (memLp_coord_smul (hG b) a) hΨ)
      (int_inner (memLp_coord_smul (hG e) c) hΨ)
  fin_cases i
  · simp only [Fin.zero_eta, sphereAngDeriv_zero]; rw [hsub_eq 2 1 1 2 d₀ hd₀]
    exact ((hpart 2 1).sub (hpart 1 2)).congr' (hd.mono fun τ hτ ↦ (hsub_eq 2 1 1 2 (d τ) hτ).symm)
  · simp only [Fin.mk_one, sphereAngDeriv_one]; rw [hsub_eq 0 2 2 0 d₀ hd₀]
    exact ((hpart 0 2).sub (hpart 2 0)).congr' (hd.mono fun τ hτ ↦ (hsub_eq 0 2 2 0 (d τ) hτ).symm)
  · simp only [Fin.reduceFinMk, sphereAngDeriv_two]; rw [hsub_eq 1 0 0 1 d₀ hd₀]
    exact ((hpart 1 0).sub (hpart 0 1)).congr' (hd.mono fun τ hτ ↦ (hsub_eq 1 0 0 1 (d τ) hτ).symm)

private lemma tendsto_weak_cross_angDeriv {ι : Type*} {l : Filter ι}
    {d : ι → Vec3 → Vec3} {d₀ Φ : Vec3 → Vec3} {M : ℝ}
    (hd : ∀ᶠ τ in l, MemSphereMapH1 (d τ)) (hd₀ : MemSphereMapH1 d₀)
    (hEbd : ∀ᶠ τ in l, sphereDirichletEnergy (d τ) ≤ M)
    (hweak : TendstoWeakSphereH1 d d₀ l)
    (hL2 : Tendsto (fun τ ↦ sphereL2NormSq (fun x ↦ d τ x - d₀ x)) l (𝓝 0))
    (i : Fin 3) (hΦ : MemLp (fun z : S2 ↦ Φ z.1) 2 sphereMeasure2) :
    Tendsto (fun τ ↦ ∫ z : S2,
        ⟪crossProd3 (d τ z.1) (sphereAngDeriv (d τ) i z.1), Φ z.1⟫ ∂sphereMeasure2)
      l (𝓝 (∫ z : S2,
        ⟪crossProd3 (d₀ z.1) (sphereAngDeriv d₀ i z.1), Φ z.1⟫ ∂sphereMeasure2)) := by
  have hd₀' := (memSphereMapH1_def d₀).mp hd₀
  set Ψ : Vec3 → Vec3 := fun x ↦ crossProd3 (Φ x) (d₀ x)
  have hΨ : MemLp (fun z : S2 ↦ Ψ z.1) 2 sphereMeasure2 :=
    memLp_crossProd3_bdd_right hΦ
      ((isWeakSphereGrad_def _ _).mp
        (isWeakSphereGrad_weakSphereGrad hd₀'.1)).1.aestronglyMeasurable
      (hd₀'.2.1.mono fun _ hz ↦ hz.le)
  have hterm2 : Tendsto (fun τ ↦
      (∫ z : S2, ⟪sphereAngDeriv (d τ) i z.1, Ψ z.1⟫ ∂sphereMeasure2) -
        ∫ z : S2, ⟪sphereAngDeriv d₀ i z.1, Ψ z.1⟫ ∂sphereMeasure2) l (𝓝 0) := by
    set L2 : ℝ := ∫ z : S2, ⟪sphereAngDeriv d₀ i z.1, Ψ z.1⟫ ∂sphereMeasure2
    have h2 := tendsto_weak_sphereAngDeriv (Ψ := Ψ)
      (hd.mono fun _ h ↦ ((memSphereMapH1_def _).mp h).1) hd₀'.1 hweak i hΨ
    simpa [L2, sub_self] using h2.sub (tendsto_const_nhds (x := L2))
  have hterm1 : Tendsto (fun τ ↦
      ∫ z : S2, ⟪sphereAngDeriv (d τ) i z.1, crossProd3 (Φ z.1) (d τ z.1 - d₀ z.1)⟫
        ∂sphereMeasure2) l (𝓝 0) := by
    have hsq : Tendsto (fun τ ↦ Real.sqrt
        (∫ z : S2, ‖crossProd3 (Φ z.1) (d τ z.1 - d₀ z.1)‖ ^ 2 ∂sphereMeasure2)) l (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_integral_crossProd3_diff_zero hd hd₀ hΦ hL2)
    have hup : Tendsto (fun τ ↦ Real.sqrt (4 * M) *
        Real.sqrt (∫ z : S2, ‖crossProd3 (Φ z.1) (d τ z.1 - d₀ z.1)‖ ^ 2 ∂sphereMeasure2))
        l (𝓝 0) := by simpa using hsq.const_mul (Real.sqrt (4 * M))
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [hd, hEbd] with τ hτ hEτ
    have hτ' := (memSphereMapH1_def (d τ)).mp hτ
    rw [Real.norm_eq_abs]
    exact (abs_int_inner_le (memLp_sphereAngDeriv hτ'.1 i) (memLp_crossProd3_diff hτ hd₀ hΦ)).trans
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt ((integral_norm_sq_sphereAngDeriv_le hτ'.1 i).trans (by linarith)))
        (Real.sqrt_nonneg _))
  have hsum : Tendsto (fun τ ↦
      (∫ z : S2, ⟪crossProd3 (d τ z.1) (sphereAngDeriv (d τ) i z.1), Φ z.1⟫ ∂sphereMeasure2) -
        ∫ z : S2, ⟪crossProd3 (d₀ z.1) (sphereAngDeriv d₀ i z.1), Φ z.1⟫ ∂sphereMeasure2)
      l (𝓝 0) := by
    refine (show Tendsto (fun τ ↦
        (∫ z : S2, ⟪sphereAngDeriv (d τ) i z.1, crossProd3 (Φ z.1) (d τ z.1 - d₀ z.1)⟫
          ∂sphereMeasure2) +
        ((∫ z : S2, ⟪sphereAngDeriv (d τ) i z.1, Ψ z.1⟫ ∂sphereMeasure2) -
          ∫ z : S2, ⟪sphereAngDeriv d₀ i z.1, Ψ z.1⟫ ∂sphereMeasure2)) l (𝓝 0) by
      simpa using hterm1.add hterm2).congr' (hd.mono fun τ hτ ↦ ?_)
    have hτ' := (memSphereMapH1_def (d τ)).mp hτ
    have h0_eq : (∫ z : S2, ⟪crossProd3 (d₀ z.1) (sphereAngDeriv d₀ i z.1), Φ z.1⟫
        ∂sphereMeasure2) = ∫ z : S2, ⟪sphereAngDeriv d₀ i z.1, Ψ z.1⟫ ∂sphereMeasure2 :=
      integral_congr_ae (.of_forall fun _ ↦ inner_crossProd3_swap_left _ _ _)
    have hτ_eq : (∫ z : S2, ⟪crossProd3 (d τ z.1) (sphereAngDeriv (d τ) i z.1), Φ z.1⟫
        ∂sphereMeasure2) =
        (∫ z : S2, ⟪sphereAngDeriv (d τ) i z.1, crossProd3 (Φ z.1) (d τ z.1 - d₀ z.1)⟫
          ∂sphereMeasure2) +
        ∫ z : S2, ⟪sphereAngDeriv (d τ) i z.1, Ψ z.1⟫ ∂sphereMeasure2 := by
      rw [← integral_add
        (int_inner (memLp_sphereAngDeriv hτ'.1 i) (memLp_crossProd3_diff hτ hd₀ hΦ))
        (int_inner (memLp_sphereAngDeriv hτ'.1 i) hΨ)]
      refine integral_congr_ae (.of_forall fun _ ↦ ?_)
      dsimp only
      rw [inner_crossProd3_swap_left, ← inner_add_right, crossProd3_sub_right, sub_add_cancel]
    dsimp only; rw [hτ_eq, h0_eq]; ring
  set L : ℝ := ∫ z : S2, ⟪crossProd3 (d₀ z.1) (sphereAngDeriv d₀ i z.1), Φ z.1⟫ ∂sphereMeasure2
  simpa [sub_add_cancel] using hsum.add (tendsto_const_nhds (x := L))

private lemma eventually_norm_sq_lsc {ι : Type*} {l : Filter ι}
    {f : ι → S2 → Vec3} {f₀ : S2 → Vec3}
    (hf : ∀ᶠ τ in l, MemLp (f τ) 2 sphereMeasure2) (hf₀ : MemLp f₀ 2 sphereMeasure2)
    (hweak : Tendsto (fun τ ↦ ∫ z : S2, ⟪f τ z, f₀ z⟫ ∂sphereMeasure2) l
      (𝓝 (∫ z : S2, ⟪f₀ z, f₀ z⟫ ∂sphereMeasure2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in l, (∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2) - ε <
      ∫ z : S2, ‖f τ z‖ ^ 2 ∂sphereMeasure2 := by
  rw [show (∫ z : S2, ⟪f₀ z, f₀ z⟫ ∂sphereMeasure2) = ∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2 from
    integral_congr_ae (.of_forall fun z ↦ real_inner_self_eq_norm_sq (f₀ z))] at hweak
  filter_upwards [hf, hweak.eventually
    (lt_mem_nhds (sub_lt_self (∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2) (half_pos hε)))] with τ hτ hlt
  have hnn : 0 ≤ ∫ z : S2, ‖f τ z - f₀ z‖ ^ 2 ∂sphereMeasure2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (∫ z : S2, ‖f τ z - f₀ z‖ ^ 2 ∂sphereMeasure2) =
      (∫ z : S2, ‖f τ z‖ ^ 2 ∂sphereMeasure2) + (∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2) -
        2 * ∫ z : S2, ⟪f τ z, f₀ z⟫ ∂sphereMeasure2 := by
    rw [show (fun z : S2 ↦ ‖f τ z - f₀ z‖ ^ 2) =
        fun z ↦ (‖f τ z‖ ^ 2 + ‖f₀ z‖ ^ 2) - 2 * ⟪f τ z, f₀ z⟫ from
      funext fun z ↦ by rw [norm_sub_sq_real]; ring,
      integral_sub (int_add (int_norm_sq hτ) (int_norm_sq hf₀)) ((int_inner hτ hf₀).const_mul 2),
      integral_add (int_norm_sq hτ) (int_norm_sq hf₀), integral_const_mul]
  linarith

private lemma eventually_wirtinger_quad_lsc {ι : Type*} {l : Filter ι}
    {d : ι → Vec3 → Vec3} {d₀ : Vec3 → Vec3} {M : ℝ}
    (hd : ∀ᶠ τ in l, MemSphereMapH1 (d τ)) (hd₀ : MemSphereMapH1 d₀)
    (hEbd : ∀ᶠ τ in l, sphereDirichletEnergy (d τ) ≤ M)
    (hweak : TendstoWeakSphereH1 d d₀ l)
    (hL2 : Tendsto (fun τ ↦ sphereL2NormSq (fun x ↦ d τ x - d₀ x)) l (𝓝 0))
    (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in l,
      (1 / 8 : ℝ) * (∫ z : S2, (∑ i : Fin 3,
        ‖weakSphereGrad d₀ i z.1 + σ • crossProd3 (d₀ z.1) (sphereAngDeriv d₀ i z.1)‖ ^ 2)
        ∂sphereMeasure2) - ε <
      (1 / 8 : ℝ) * ∫ z : S2, (∑ i : Fin 3,
        ‖weakSphereGrad (d τ) i z.1 + σ • crossProd3 (d τ z.1) (sphereAngDeriv (d τ) i z.1)‖ ^ 2)
        ∂sphereMeasure2 := by
  have wLp : ∀ {v : Vec3 → Vec3}, MemSphereMapH1 v → ∀ i : Fin 3,
      MemLp (fun z : S2 ↦ weakSphereGrad v i z.1 +
        σ • crossProd3 (v z.1) (sphereAngDeriv v i z.1)) 2 sphereMeasure2 := fun {v} hv i ↦ by
    have hv' := (memSphereMapH1_def v).mp hv
    have hwv := (isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hv'.1)
    exact lp_add (hwv.2.1 i)
      ((memLp_crossProd3_unit_left hwv.1.aestronglyMeasurable
        hv'.2.1 (memLp_sphereAngDeriv hv'.1 i)).const_smul σ)
  have hW_lsc : ∀ i : Fin 3, ∀ᶠ τ in l,
      (1 / 8 : ℝ) * (∫ z : S2, ‖weakSphereGrad d₀ i z.1 +
        σ • crossProd3 (d₀ z.1) (sphereAngDeriv d₀ i z.1)‖ ^ 2 ∂sphereMeasure2) - ε / 3 <
      (1 / 8 : ℝ) * ∫ z : S2, ‖weakSphereGrad (d τ) i z.1 +
        σ • crossProd3 (d τ z.1) (sphereAngDeriv (d τ) i z.1)‖ ^ 2 ∂sphereMeasure2 := fun i ↦ by
    set Φ : Vec3 → Vec3 := fun x ↦
      weakSphereGrad d₀ i x + σ • crossProd3 (d₀ x) (sphereAngDeriv d₀ i x)
    have hΦ : MemLp (fun z : S2 ↦ Φ z.1) 2 sphereMeasure2 := wLp hd₀ i
    have hG_w := ((tendstoWeakSphereH1_def d d₀ l).mp hweak).2 i Φ hΦ
    have hC_w := tendsto_weak_cross_angDeriv hd hd₀ hEbd hweak hL2 i hΦ
    have hlin : ∀ {v : Vec3 → Vec3}, MemSphereMapH1 v →
        (∫ z : S2, ⟪weakSphereGrad v i z.1, Φ z.1⟫ ∂sphereMeasure2) +
          σ * (∫ z : S2, ⟪crossProd3 (v z.1) (sphereAngDeriv v i z.1), Φ z.1⟫ ∂sphereMeasure2) =
        ∫ z : S2, ⟪weakSphereGrad v i z.1 +
          σ • crossProd3 (v z.1) (sphereAngDeriv v i z.1), Φ z.1⟫ ∂sphereMeasure2 :=
      fun {v} hv ↦ by
        have hv' := (memSphereMapH1_def v).mp hv
        have hwv := (isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad hv'.1)
        have hCv := memLp_crossProd3_unit_left
          hwv.1.aestronglyMeasurable hv'.2.1 (memLp_sphereAngDeriv hv'.1 i)
        rw [← integral_const_mul, ← integral_add
          (int_inner (hwv.2.1 i) hΦ) ((int_inner hCv hΦ).const_mul σ)]
        exact integral_congr_ae (.of_forall fun _ ↦ by
          dsimp only; rw [inner_add_left, real_inner_smul_left])
    have hW_w : Tendsto (fun τ ↦ ∫ z : S2, ⟪weakSphereGrad (d τ) i z.1 +
          σ • crossProd3 (d τ z.1) (sphereAngDeriv (d τ) i z.1), Φ z.1⟫ ∂sphereMeasure2)
        l (𝓝 (∫ z : S2, ⟪Φ z.1, Φ z.1⟫ ∂sphereMeasure2)) := by
      have hadd := hG_w.add (hC_w.const_mul σ); rw [hlin hd₀] at hadd
      exact hadd.congr' (hd.mono fun τ hτ ↦ hlin hτ)
    filter_upwards [eventually_norm_sq_lsc (hd.mono fun τ hτ ↦ wLp hτ i) hΦ hW_w
      (show 0 < 8 * ε / 3 by positivity)] with τ hτ; linarith
  have hsum_eq : ∀ {v : Vec3 → Vec3}, MemSphereMapH1 v →
      (∫ z : S2, (∑ i : Fin 3, ‖weakSphereGrad v i z.1 +
        σ • crossProd3 (v z.1) (sphereAngDeriv v i z.1)‖ ^ 2) ∂sphereMeasure2) =
      ∑ i : Fin 3, ∫ z : S2, ‖weakSphereGrad v i z.1 +
        σ • crossProd3 (v z.1) (sphereAngDeriv v i z.1)‖ ^ 2 ∂sphereMeasure2 := fun hv ↦
    integral_finsetSum Finset.univ fun i _ ↦ int_norm_sq (wLp hv i)
  filter_upwards [hd, hW_lsc 0, hW_lsc 1, hW_lsc 2] with τ hτ h0 h1 h2
  rw [hsum_eq hd₀, hsum_eq hτ]
  simp only [Fin.sum_univ_three]; linarith

private lemma wirtinger_quad_neg_one (v : Vec3 → Vec3) :
    (1 / 8 : ℝ) * (∫ z : S2, (∑ i : Fin 3,
      ‖weakSphereGrad v i z.1 + (-1 : ℝ) • crossProd3 (v z.1) (sphereAngDeriv v i z.1)‖ ^ 2)
      ∂sphereMeasure2) = sphereHolEnergy v := by
  rw [sphereHolEnergy_def]
  congr 1
  exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [neg_one_smul, ← sub_eq_add_neg])

private lemma wirtinger_quad_one (v : Vec3 → Vec3) :
    (1 / 8 : ℝ) * (∫ z : S2, (∑ i : Fin 3,
      ‖weakSphereGrad v i z.1 + (1 : ℝ) • crossProd3 (v z.1) (sphereAngDeriv v i z.1)‖ ^ 2)
      ∂sphereMeasure2) = sphereAntiHolEnergy v := by
  rw [sphereAntiHolEnergy_def]
  congr 1
  exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_congr rfl fun i _ ↦ by rw [one_smul])

private lemma continuousOn_hol_and_antiHol {I : Set ℝ} {γ : ℝ → Vec3 → Vec3}
    (hH1 : ∀ t ∈ I, MemSphereMapH1 (γ t))
    (hL2 : ∀ t₀ ∈ I, Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ γ t x - γ t₀ x)) (𝓝[I] t₀) (𝓝 0))
    (hE : ContinuousOn (fun t ↦ sphereDirichletEnergy (γ t)) I) :
    ContinuousOn (fun t ↦ sphereHolEnergy (γ t)) I ∧
      ContinuousOn (fun t ↦ sphereAntiHolEnergy (γ t)) I := by
  have hpt : ∀ t₀ ∈ I, ∀ ε > 0, ∀ᶠ t in 𝓝[I] t₀,
      |sphereHolEnergy (γ t) - sphereHolEnergy (γ t₀)| < ε ∧
      |sphereAntiHolEnergy (γ t) - sphereAntiHolEnergy (γ t₀)| < ε := fun t₀ ht₀ ε hε ↦ by
    have hd : ∀ᶠ t in 𝓝[I] t₀, MemSphereMapH1 (γ t) := eventually_nhdsWithin_of_forall hH1
    have hd₀ : MemSphereMapH1 (γ t₀) := hH1 t₀ ht₀
    have hEt₀ : Tendsto (fun t ↦ sphereDirichletEnergy (γ t)) (𝓝[I] t₀)
        (𝓝 (sphereDirichletEnergy (γ t₀))) := hE t₀ ht₀
    have hEbd : ∀ᶠ t in 𝓝[I] t₀,
        sphereDirichletEnergy (γ t) ≤ sphereDirichletEnergy (γ t₀) + 1 :=
      (hEt₀.eventually (gt_mem_nhds (lt_add_one (sphereDirichletEnergy (γ t₀))))).mono
        fun _ h ↦ h.le
    have hweak : TendstoWeakSphereH1 γ (γ t₀) (𝓝[I] t₀) :=
      tendstoWeakSphereH1_of_bounded_energy_and_L2
        (hd.mono fun _ h ↦ ((memSphereMapH1_def _).mp h).1)
        ((memSphereMapH1_def _).mp hd₀).1 hEbd (hL2 t₀ ht₀)
    have hlsc_hol := eventually_wirtinger_quad_lsc hd hd₀ hEbd hweak (hL2 t₀ ht₀) (-1) (half_pos hε)
    have hlsc_ahol := eventually_wirtinger_quad_lsc hd hd₀ hEbd hweak (hL2 t₀ ht₀) 1 (half_pos hε)
    have hE_ball := (Metric.tendsto_nhds.mp hEt₀) (ε / 2) (half_pos hε)
    filter_upwards [hd, hlsc_hol, hlsc_ahol, hE_ball] with t ht hhol hahol hEb
    rw [wirtinger_quad_neg_one, wirtinger_quad_neg_one] at hhol
    rw [wirtinger_quad_one, wirtinger_quad_one] at hahol
    rw [Real.dist_eq, sphereDirichletEnergy_eq_hol_add_antiHol ht,
      sphereDirichletEnergy_eq_hol_add_antiHol hd₀] at hEb
    rcases abs_lt.mp hEb with ⟨hEb1, hEb2⟩
    exact ⟨abs_lt.mpr ⟨by linarith [hEb1, hEb2], by linarith [hEb1, hEb2]⟩,
      abs_lt.mpr ⟨by linarith [hEb1, hEb2], by linarith [hEb1, hEb2]⟩⟩
  exact ⟨fun t₀ ht₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
      (hpt t₀ ht₀ ε hε).mono fun t ht ↦ by rw [Real.dist_eq]; exact ht.1,
    fun t₀ ht₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
      (hpt t₀ ht₀ ε hε).mono fun t ht ↦ by rw [Real.dist_eq]; exact ht.2⟩

end WirtingerMonotonicityHelpers

/-! ### Part (2): Continuity of Wirtinger energies and degree homotopy invariance -/

/-- Along any $L^2(\mathbb{S}^2)$-continuous family $\gamma$ in $H^1(\mathbb{S}^2; \mathbb{S}^2)$
on $I \subseteq \mathbb{R}$ with continuous Dirichlet energy, the holomorphic energy
$t \mapsto E_\partial(\gamma(t))$ is continuous on $I$. -/
theorem continuousOn_sphereHolEnergy {I : Set ℝ} {γ : ℝ → Vec3 → Vec3}
    (hH1 : ∀ t ∈ I, MemSphereMapH1 (γ t))
    (hL2 : ∀ t₀ ∈ I, Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ γ t x - γ t₀ x)) (𝓝[I] t₀) (𝓝 0))
    (hE : ContinuousOn (fun t ↦ sphereDirichletEnergy (γ t)) I) :
    ContinuousOn (fun t ↦ sphereHolEnergy (γ t)) I :=
  (continuousOn_hol_and_antiHol hH1 hL2 hE).1

/-- Along any $L^2(\mathbb{S}^2)$-continuous family $\gamma$ in $H^1(\mathbb{S}^2; \mathbb{S}^2)$
on $I \subseteq \mathbb{R}$ with continuous Dirichlet energy, the anti-holomorphic energy
$t \mapsto E_{\bar{\partial}}(\gamma(t))$ is continuous on $I$. -/
theorem continuousOn_sphereAntiHolEnergy {I : Set ℝ} {γ : ℝ → Vec3 → Vec3}
    (hH1 : ∀ t ∈ I, MemSphereMapH1 (γ t))
    (hL2 : ∀ t₀ ∈ I, Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ γ t x - γ t₀ x)) (𝓝[I] t₀) (𝓝 0))
    (hE : ContinuousOn (fun t ↦ sphereDirichletEnergy (γ t)) I) :
    ContinuousOn (fun t ↦ sphereAntiHolEnergy (γ t)) I :=
  (continuousOn_hol_and_antiHol hH1 hL2 hE).2

/-- Along any $L^2(\mathbb{S}^2)$-continuous family $\gamma$ in $H^1(\mathbb{S}^2; \mathbb{S}^2)$
on $I \subseteq \mathbb{R}$ with continuous Dirichlet energy, the pullback Jacobian integral
$t \mapsto \mathcal{J}_{\mathbb{S}^2}(\gamma(t))$ is continuous on $I$. -/
theorem continuousOn_sphereJacobianIntegral {I : Set ℝ} {γ : ℝ → Vec3 → Vec3}
    (hH1 : ∀ t ∈ I, MemSphereMapH1 (γ t))
    (hL2 : ∀ t₀ ∈ I, Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ γ t x - γ t₀ x)) (𝓝[I] t₀) (𝓝 0))
    (hE : ContinuousOn (fun t ↦ sphereDirichletEnergy (γ t)) I) :
    ContinuousOn (fun t ↦ sphereJacobianIntegral (γ t)) I := by
  rcases continuousOn_hol_and_antiHol hH1 hL2 hE with ⟨hhol, hahol⟩
  exact (hhol.sub hahol).congr fun t ht ↦ sphereJacobianIntegral_eq_hol_sub_antiHol (hH1 t ht)

/-- Homotopy invariance of the intrinsic $H^1(\mathbb{S}^2; \mathbb{S}^2)$ degree: along any
$L^2(\mathbb{S}^2)$-continuous family $\gamma$ in $H^1(\mathbb{S}^2; \mathbb{S}^2)$ on a
preconnected subset $I \subseteq \mathbb{R}$ with continuous Dirichlet energy,
$\mathrm{deg}_{H^1}(\gamma(s)) = \mathrm{deg}_{H^1}(\gamma(t))$ for all $s, t \in I$. -/
theorem sphereH1Degree_const_on_preconnected
    {I : Set ℝ} {γ : ℝ → Vec3 → Vec3} (hI : IsPreconnected I)
    (hH1 : ∀ t ∈ I, MemSphereMapH1 (γ t))
    (hL2 : ∀ t₀ ∈ I, Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ γ t x - γ t₀ x)) (𝓝[I] t₀) (𝓝 0))
    (hE : ContinuousOn (fun t ↦ sphereDirichletEnergy (γ t)) I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : sphereH1Degree (γ s) = sphereH1Degree (γ t) := by
  let f : ℝ → ℝ := fun τ ↦ sphereJacobianIntegral (γ τ) / (4 * Real.pi)
  have hf : ContinuousOn f I :=
    (continuousOn_sphereJacobianIntegral hH1 hL2 hE).div_const (4 * Real.pi)
  have hf_deg : ∀ τ ∈ I, f τ = (sphereH1Degree (γ τ) : ℝ) := fun τ hτ ↦ by
    dsimp [f]
    rw [sphereJacobianIntegral_eq_four_pi_mul_degree (hH1 τ hτ),
      mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi : ℝ) ≠ 0)]
  have hnot_lt : ∀ {a b : ℝ}, a ∈ I → b ∈ I → ¬ sphereH1Degree (γ a) < sphereH1Degree (γ b) :=
    fun {a b} ha hb hlt ↦ by
      let q : ℤ := sphereH1Degree (γ a)
      have hqb_int : q + 1 ≤ sphereH1Degree (γ b) := hlt
      have hqb : ((q + 1 : ℤ) : ℝ) ≤ (sphereH1Degree (γ b) : ℝ) := by exact_mod_cast hqb_int
      push_cast at hqb
      obtain ⟨τ, hτ, hτ_eq⟩ := hI.intermediate_value₂ ha hb hf
        (continuousOn_const (c := (q : ℝ) + 1 / 2))
        (by rw [hf_deg a ha]; linarith) (by rw [hf_deg b hb]; linarith)
      rw [hf_deg τ hτ] at hτ_eq
      have h2r : ((2 * sphereH1Degree (γ τ) : ℤ) : ℝ) = ((2 * q + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have h2i : 2 * sphereH1Degree (γ τ) = 2 * q + 1 := Int.cast_injective h2r
      omega
  rcases lt_trichotomy (sphereH1Degree (γ s)) (sphereH1Degree (γ t)) with hlt | heq | hgt
  · exact False.elim (hnot_lt hs ht hlt)
  · exact heq
  · exact False.elim (hnot_lt ht hs hgt)

section GlobalWirtingerHelpers

private lemma wirtinger_signed_left_lsc {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3}
    {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {T : ℝ} (hT : 0 < T)
    (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[<] T, signedWirtingerExcess σ u d T - ε < signedWirtingerExcess σ u d τ := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  obtain ⟨M, -, hMbd⟩ := hsol'.2.2.1.2
  have hpos : ∀ᶠ τ in 𝓝[<] T, (0 : ℝ) ≤ τ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hT) fun _ h ↦ h.1.le
  have hreg := hpos.mono fun τ hτ ↦ hsol'.2.2.1.1 τ hτ
  have hEbd : ∀ᶠ τ in 𝓝[<] T, sphereDirichletEnergy (d τ) ≤ M :=
    hpos.mono fun τ hτ ↦ by linarith [hMbd τ hτ, sphereL2NormSq_nonneg (u τ)]
  have hregT := hsol'.2.2.1.1 T hT.le
  have hleft := hsol'.2.2.2.2.2.2.2 T hT
  have hu_lp : ∀ τ ≥ 0, MemLp (fun z : S2 ↦ u τ z.1) 2 sphereMeasure2 := fun τ hτ ↦
    ((isDivFreeTangentL2_iff (u τ)).mp (hsol'.2.2.1.1 τ hτ).1).1
  have hu_lsc : ∀ᶠ τ in 𝓝[<] T,
      (1 / 2 : ℝ) * sphereL2NormSq (u T) - ε / 2 < (1 / 2 : ℝ) * sphereL2NormSq (u τ) := by
    filter_upwards [eventually_norm_sq_lsc (hpos.mono fun τ hτ ↦ hu_lp τ hτ) (hu_lp T hT.le)
      (hleft.1 (u T) (hu_lp T hT.le)) hε] with τ hτ
    simp_rw [sphereL2NormSq_apply]; linarith
  have hw_lsc := eventually_wirtinger_quad_lsc (hreg.mono fun _ h ↦ h.2) hregT.2 hEbd
    hleft.2.1 hleft.2.2 σ (show 0 < ε / 4 by positivity)
  filter_upwards [hu_lsc, hw_lsc] with τ hu hw
  dsimp only [signedWirtingerExcess]
  linarith

private lemma tendsto_norm_sq_of_tendsto_diff_L2 {ι : Type*} {l : Filter ι}
    {f : ι → S2 → Vec3} {f₀ : S2 → Vec3}
    (hf : ∀ᶠ τ in l, MemLp (f τ) 2 sphereMeasure2) (hf₀ : MemLp f₀ 2 sphereMeasure2)
    (hdiff : Tendsto (fun τ ↦ ∫ z : S2, ‖f τ z - f₀ z‖ ^ 2 ∂sphereMeasure2) l (𝓝 0)) :
    Tendsto (fun τ ↦ ∫ z : S2, ‖f τ z‖ ^ 2 ∂sphereMeasure2) l
      (𝓝 (∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2)) := by
  have hsub : Tendsto (fun τ ↦
      (∫ z : S2, ‖f τ z‖ ^ 2 ∂sphereMeasure2) - ∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2) l (𝓝 0) := by
    have hsq : Tendsto (fun τ ↦ Real.sqrt (∫ z : S2, ‖f τ z - f₀ z‖ ^ 2 ∂sphereMeasure2))
        l (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiff
    refine squeeze_zero_norm' ?_ (by simpa using hdiff.add ((hsq.const_mul 2).mul_const
      (Real.sqrt (∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2))))
    filter_upwards [hf] with τ hτ
    have hexp : (∫ z : S2, ‖f τ z‖ ^ 2 ∂sphereMeasure2) - (∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2) =
        (∫ z : S2, ‖f τ z - f₀ z‖ ^ 2 ∂sphereMeasure2) +
          2 * ∫ z : S2, ⟪f τ z - f₀ z, f₀ z⟫ ∂sphereMeasure2 := by
      rw [← integral_sub (int_norm_sq hτ) (int_norm_sq hf₀),
        show (fun z : S2 ↦ ‖f τ z‖ ^ 2 - ‖f₀ z‖ ^ 2) =
          fun z ↦ ‖f τ z - f₀ z‖ ^ 2 + 2 * ⟪f τ z - f₀ z, f₀ z⟫ from funext fun z ↦ by
            have h := norm_add_sq_real (f τ z - f₀ z) (f₀ z); rw [sub_add_cancel] at h; linarith,
        integral_add (int_norm_sq (lp_sub hτ hf₀)) ((int_inner (lp_sub hτ hf₀) hf₀).const_mul 2),
        integral_const_mul]
    rw [Real.norm_eq_abs, hexp]
    have htri := abs_add_le (∫ z : S2, ‖f τ z - f₀ z‖ ^ 2 ∂sphereMeasure2)
      (2 * ∫ z : S2, ⟪f τ z - f₀ z, f₀ z⟫ ∂sphereMeasure2)
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith [abs_int_inner_le (lp_sub hτ hf₀) hf₀]
  set L : ℝ := ∫ z : S2, ‖f₀ z‖ ^ 2 ∂sphereMeasure2
  simpa [sub_add_cancel] using hsub.add (tendsto_const_nhds (x := L))

private lemma bSeq_props {a b : ℝ} (hab : a < b) :
    let bSeq : ℕ → ℝ := fun n ↦ b - (b - a) / (2 * ((n : ℝ) + 1))
    (∀ n, bSeq n ∈ Set.Ioo a b) ∧ Monotone bSeq ∧ Tendsto bSeq atTop (𝓝[<] b) := by
  intro bSeq
  have hmem : ∀ n : ℕ, bSeq n ∈ Set.Ioo a b := fun n ↦ by
    have hdiv_pos : 0 < (b - a) / (2 * ((n : ℝ) + 1)) := div_pos (sub_pos.mpr hab) (by positivity)
    have hdiv_le : (b - a) / (2 * ((n : ℝ) + 1)) ≤ (b - a) / 2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) two_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [bSeq]; linarith, by dsimp [bSeq]; linarith⟩
  refine ⟨hmem, fun m n hmn ↦ ?_, tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ (hmem n).2⟩⟩
  · dsimp [bSeq]
    have hle : 2 * ((m : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_le (α := ℝ).mpr hmn]
    linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by positivity) hle]
  · have h0 : Tendsto (fun n : ℕ ↦ (b - a) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b - a) / 2)
    simpa using tendsto_const_nhds.sub h0

private lemma integrableOn_and_tendsto_dissip_on_Ioo {p : Fin 8 → ℝ} {α₀ : ℝ}
    {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3} {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hdisj : Set.Ioo a b ∩ (S : Set ℝ) = ∅) :
    let D : ℝ → ℝ := fun τ ↦ ∫ z : S2, elDissipationDensity p u d τ z.1 ∂sphereMeasure2
    let bSeq : ℕ → ℝ := fun n ↦ b - (b - a) / (2 * ((n : ℝ) + 1))
    IntegrableOn D (Set.Ioo a b) volume ∧
      Tendsto (fun n ↦ ∫ τ in Set.Ioc a (bSeq n), D τ) atTop (𝓝 (∫ τ in Set.Ioo a b, D τ)) := by
  intro D bSeq
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  obtain ⟨hb_mem, hb_mono, hb_nhdsLT⟩ := bSeq_props hab
  have hb_tendsto := hb_nhdsLT.mono_right nhdsWithin_le_nhds
  have hD_nn : ∀ τ ∈ Set.Ioo a b, 0 ≤ D τ := fun τ hτ ↦ integral_nonneg fun z ↦
    elDissipationDensity_nonneg hsol'.1.1 hsol'.1.2.1 hsol'.2.2.2.1.2
      ⟨lt_of_le_of_lt ha hτ.1, fun hS ↦ Set.notMem_empty τ (hdisj ▸ ⟨hτ, hS⟩)⟩ z.2
  have hbal : ∀ n : ℕ, IntegrableOn D (Set.Ioc a (bSeq n)) volume ∧
      elTotalEnergy u d (bSeq n) + ∫ τ in Set.Ioc a (bSeq n), D τ = elTotalEnergy u d a :=
    fun n ↦ hsol'.2.2.2.2.2.1.2 a (bSeq n) ha (hb_mem n).1.le (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hS
      exact Set.notMem_empty x (hdisj ▸ ⟨⟨hx.1, lt_of_le_of_lt hx.2 (hb_mem n).2⟩, hS⟩))
  let g : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioo a (bSeq n)).indicator D
  let gInf : ℝ → ℝ := (Set.Ioo a b).indicator D
  have hg_int : ∀ n : ℕ, Integrable (g n) volume := fun n ↦
    (integrable_indicator_iff measurableSet_Ioo).mpr ((hbal n).1.mono_set Set.Ioo_subset_Ioc_self)
  have hg_nn : ∀ n x, 0 ≤ g n x := fun n x ↦ by
    by_cases hx : x ∈ Set.Ioo a (bSeq n)
    · simp only [g, Set.indicator_of_mem hx]; exact hD_nn x ⟨hx.1, hx.2.trans (hb_mem n).2⟩
    · simp [g, hx]
  have hg_mono : ∀ x, Monotone (fun n ↦ g n x) := fun x m n hmn ↦ by
    by_cases hxm : x ∈ Set.Ioo a (bSeq m)
    · simp [g, hxm, show x ∈ Set.Ioo a (bSeq n) from ⟨hxm.1, lt_of_lt_of_le hxm.2 (hb_mono hmn)⟩]
    · simp only [g, Set.indicator_of_notMem hxm]; exact hg_nn n x
  have hg_pt : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (gInf x)) := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo a b
    · refine tendsto_const_nhds.congr'
        ((hb_tendsto.eventually (lt_mem_nhds hx.2)).mono fun n hn ↦ ?_)
      simp [g, gInf, hx, show x ∈ Set.Ioo a (bSeq n) from ⟨hx.1, hn⟩]
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      simp [g, gInf, hx, show x ∉ Set.Ioo a (bSeq n) from fun h ↦ hx ⟨h.1, h.2.trans (hb_mem n).2⟩]
  have hg_int_eq : ∀ n : ℕ, (∫ x, g n x) = ∫ τ in Set.Ioc a (bSeq n), D τ := fun n ↦ by
    rw [integral_indicator measurableSet_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hgInf_nn : ∀ x, 0 ≤ gInf x := fun x ↦ ge_of_tendsto' (hg_pt x) fun n ↦ hg_nn n x
  have hlint_le : (∫⁻ x, ENNReal.ofReal (gInf x)) ≤ ENNReal.ofReal (elTotalEnergy u d a) := by
    refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hg_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (.of_forall fun x m n hmn ↦ ENNReal.ofReal_le_ofReal (hg_mono x hmn))
      (.of_forall fun x ↦ (ENNReal.continuous_ofReal.tendsto (gInf x)).comp (hg_pt x)))
      (.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) (.of_forall (hg_nn n)), hg_int_eq n]
    have hEnn : 0 ≤ elTotalEnergy u d (bSeq n) := by
      rw [elTotalEnergy_apply]
      exact add_nonneg (mul_nonneg (by positivity) (sphereL2NormSq_nonneg _))
        (sphereDirichletEnergy_nonneg _)
    exact ENNReal.ofReal_le_ofReal (by linarith [(hbal n).2])
  have hgInf_int : Integrable gInf volume :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hg_int n).aestronglyMeasurable)
      (.of_forall hg_pt), by
      rw [HasFiniteIntegral, show (∫⁻ x, ‖gInf x‖ₑ) = ∫⁻ x, ENNReal.ofReal (gInf x) from
        lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hgInf_nn x)]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mp hgInf_int, ?_⟩
  have hconv := tendsto_integral_of_dominated_convergence gInf
    (fun n ↦ (hg_int n).aestronglyMeasurable) hgInf_int (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn n x)]
      by_cases hx : x ∈ Set.Ioo a (bSeq n)
      · simp [g, gInf, hx, show x ∈ Set.Ioo a b from ⟨hx.1, hx.2.trans (hb_mem n).2⟩]
      · simp only [g, Set.indicator_of_notMem hx]; exact hgInf_nn x) (.of_forall hg_pt)
  rw [integral_indicator measurableSet_Ioo] at hconv
  exact hconv.congr fun n ↦ hg_int_eq n

private lemma tendsto_nhdsWithin_Ico_of_right {f : ℝ → ℝ} {a b : ℝ}
    (hright : Tendsto f (𝓝[>] a) (𝓝 (f a))) : Tendsto f (𝓝[Set.Ico a b] a) (𝓝 (f a)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_nhdsWithin_iff.mp (hright.eventually (Metric.ball_mem_nhds (f a) hε))]
    with t ht hIco
  rcases eq_or_lt_of_le hIco.1 with rfl | hlt
  · simp [hε]
  · exact ht hlt

private lemma tendsto_nhdsWithin_of_left_right {f : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hleft : Tendsto f (𝓝[<] t₀) (𝓝 (f t₀))) (hright : Tendsto f (𝓝[>] t₀) (𝓝 (f t₀))) :
    Tendsto f (𝓝[s] t₀) (𝓝 (f t₀)) := by
  refine (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_nhdsWithin_iff.mp (hleft.eventually (Metric.ball_mem_nhds (f t₀) hε)),
    eventually_nhdsWithin_iff.mp (hright.eventually (Metric.ball_mem_nhds (f t₀) hε))]
    with t htL htR
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact htL hlt
  · simp [hε]
  · exact htR hgt

private lemma wirtinger_signed_singular_free_step
    {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3}
    {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hdisj : Set.Ioo a b ∩ (S : Set ℝ) = ∅)
    (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :
    signedWirtingerExcess σ u d b +
      ∫ τ in Set.Ioo a b, (∫ z : S2, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) ≤
      signedWirtingerExcess σ u d a := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  have hF_rel : ∀ τ ≥ 0, elTotalEnergy u d τ =
      signedWirtingerExcess σ u d τ + σ * (4 * Real.pi * (sphereH1Degree (d τ) : ℝ)) :=
    fun τ hτ ↦ by
      have hdτ := (hsol'.2.2.1.1 τ hτ).2; rw [elTotalEnergy_apply]
      rcases hσ with rfl | rfl
      · rw [signedWirtingerExcess_neg_one]
        linarith [sphereDirichletEnergy_eq_two_mul_hol_sub_degree hdτ]
      · rw [signedWirtingerExcess_one]
        linarith [sphereDirichletEnergy_eq_two_mul_antiHol_add_degree hdτ]
  have hL2_Ico : ∀ t₀ ∈ Set.Ico a b,
      Tendsto (fun t ↦ sphereL2NormSq (fun x ↦ d t x - d t₀ x)) (𝓝[Set.Ico a b] t₀) (𝓝 0) := by
    intro t₀ ht₀
    have h0 : sphereL2NormSq (fun x ↦ d t₀ x - d t₀ x) = 0 := by rw [sphereL2NormSq_apply]; simp
    have hright := (hsol'.2.2.2.2.2.2.1 t₀ (ha.trans ht₀.1)).2.1
    rw [← h0] at hright ⊢
    by_cases hta : t₀ = a
    · subst hta; exact tendsto_nhdsWithin_Ico_of_right hright
    · have hleft := (hsol'.2.2.2.2.2.2.2 t₀
        (lt_of_le_of_lt ha (lt_of_le_of_ne ht₀.1 (Ne.symm hta)))).2.2
      rw [← h0] at hleft; exact tendsto_nhdsWithin_of_left_right hleft hright
  have hE_cont : ContinuousOn (fun t ↦ sphereDirichletEnergy (d t)) (Set.Ico a b) := by
    intro t₀ ht₀
    by_cases hta : t₀ = a
    · subst hta; refine tendsto_nhdsWithin_Ico_of_right ?_
      have hpos : ∀ᶠ t in 𝓝[>] t₀, (0 : ℝ) ≤ t :=
        eventually_nhdsWithin_of_forall fun _ ht ↦ ha.trans (le_of_lt ht)
      have hsum := (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_norm_sq_of_tendsto_diff_L2
        (hpos.mono fun t ht ↦ ((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad
          ((memSphereMapH1_def _).mp (hsol'.2.2.1.1 t ht).2).1)).2.1 i)
        (((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad
          ((memSphereMapH1_def _).mp (hsol'.2.2.1.1 t₀ ha).2).1)).2.1 i)
        (by simpa only [sphereL2NormSq_apply] using (hsol'.2.2.2.2.2.2.1 t₀ ha).2.2 i)).const_mul
          (1 / 2 : ℝ)
      have hE_eq : ∀ t ≥ 0, (1 / 2 : ℝ) * ∑ i : Fin 3,
            (∫ z : S2, ‖weakSphereGrad (d t) i z.1‖ ^ 2 ∂sphereMeasure2) =
          sphereDirichletEnergy (d t) := fun t ht ↦ by
        rw [sphereDirichletEnergy_def, integral_finsetSum Finset.univ fun i _ ↦
          int_norm_sq (((isWeakSphereGrad_def _ _).mp (isWeakSphereGrad_weakSphereGrad
            ((memSphereMapH1_def _).mp (hsol'.2.2.1.1 t ht).2).1)).2.1 i)]
      rw [hE_eq t₀ ha] at hsum; exact hsum.congr' (hpos.mono fun t ht ↦ hE_eq t ht)
    · have ht₀_reg : t₀ ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ) :=
        ⟨lt_of_le_of_lt ha (lt_of_le_of_ne ht₀.1 (Ne.symm hta)), fun hS ↦ Set.notMem_empty t₀
          (hdisj ▸ ⟨⟨lt_of_le_of_ne ht₀.1 (Ne.symm hta), ht₀.2⟩, hS⟩)⟩
      exact (hasDerivAt_dirichletEnergy hsol'.2.2.2.1.2 ht₀_reg).continuousAt.continuousWithinAt
  have hdeg : ∀ y ∈ Set.Ioo a b, sphereH1Degree (d y) = sphereH1Degree (d a) := fun y hy ↦
    sphereH1Degree_const_on_preconnected isPreconnected_Ico
      (fun t ht ↦ (hsol'.2.2.1.1 t (ha.trans ht.1)).2) hL2_Ico hE_cont
      ⟨hy.1.le, hy.2⟩ ⟨le_rfl, hab⟩
  obtain ⟨hb_mem, -, hb_nhdsLT⟩ := bSeq_props hab
  set bSeq : ℕ → ℝ := fun n ↦ b - (b - a) / (2 * ((n : ℝ) + 1))
  have hF_bal : ∀ n : ℕ, signedWirtingerExcess σ u d (bSeq n) +
      ∫ τ in Set.Ioc a (bSeq n), (∫ z : S2, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) =
      signedWirtingerExcess σ u d a := fun n ↦ by
    have hbal := (hsol'.2.2.2.2.2.1.2 a (bSeq n) ha (hb_mem n).1.le (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hS
      exact Set.notMem_empty x (hdisj ▸ ⟨⟨hx.1, lt_of_le_of_lt hx.2 (hb_mem n).2⟩, hS⟩))).2
    rw [hF_rel (bSeq n) (ha.trans (hb_mem n).1.le), hF_rel a ha, hdeg (bSeq n) (hb_mem n)] at hbal
    linarith
  have hdiss_conv := (integrableOn_and_tendsto_dissip_on_Ioo hsol ha hab hdisj).2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlsc := hb_nhdsLT.eventually (wirtinger_signed_left_lsc hsol (lt_of_le_of_lt ha hab) σ hε)
  have hle := le_of_tendsto (tendsto_const_nhds.add hdiss_conv)
    (hlsc.mono fun n hn ↦ show (signedWirtingerExcess σ u d b - ε) +
      ∫ τ in Set.Ioc a (bSeq n), (∫ z : S2, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) ≤
      signedWirtingerExcess σ u d a by linarith [hF_bal n])
  linarith

private lemma singular_set_induction {S : Finset ℝ} {Q : ℝ → ℝ → Prop}
    (hdiag : ∀ s, 0 ≤ s → Q s s)
    (hfree : ∀ a b, 0 ≤ a → a < b → Set.Ioo a b ∩ (S : Set ℝ) = ∅ →
      Set.Ioo a b \ (S : Set ℝ) = Set.Ioo a b → Q a b)
    (hsplit : ∀ s T₁ t, 0 ≤ s → s < T₁ → T₁ < t → Set.Ioo s T₁ ∩ (S : Set ℝ) = ∅ →
      Set.Ioo s t \ (S : Set ℝ) = Set.Ioo s T₁ ∪ (Set.Ioo T₁ t \ (S : Set ℝ)) →
      Disjoint (Set.Ioo s T₁) (Set.Ioo T₁ t \ (S : Set ℝ)) → Q s T₁ → Q T₁ t → Q s t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Q s t := by
  suffices h : ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (S.filter (fun T ↦ a < T ∧ T < b)).card ≤ n → Q a b from h _ s t hs hst le_rfl
  intro n
  induction n with
  | zero =>
    intro a b ha hab hcard
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hdiag a ha
    · have hdisj : Set.Ioo a b ∩ (S : Set ℝ) = ∅ := by
        ext T; simp only [Set.mem_inter_iff, Set.mem_Ioo, Finset.mem_coe, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hT hTS
        have hmem : T ∈ S.filter (fun x ↦ a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hTS, hT⟩
        have := Finset.card_pos.mpr ⟨T, hmem⟩; omega
      have hsdiff : Set.Ioo a b \ (S : Set ℝ) = Set.Ioo a b := by
        ext T; simp only [Set.mem_sdiff, Set.mem_Ioo, Finset.mem_coe, and_iff_left_iff_imp]
        intro hT hTS; exact Set.notMem_empty T (hdisj ▸ ⟨hT, hTS⟩)
      exact hfree a b ha hlt hdisj hsdiff
  | succ n ih =>
    intro a b ha hab hcard
    by_cases hne : (S.filter (fun T ↦ a < T ∧ T < b)).Nonempty
    · set T₁ : ℝ := (S.filter (fun T ↦ a < T ∧ T < b)).min' hne
      have hT₁_mem := Finset.min'_mem _ hne
      rcases Finset.mem_filter.mp hT₁_mem with ⟨hT₁_S, haT₁, hT₁b⟩
      have hdisj1 : Set.Ioo a T₁ ∩ (S : Set ℝ) = ∅ := by
        ext T; simp only [Set.mem_inter_iff, Set.mem_Ioo, Finset.mem_coe, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hT hTS
        have hmem : T ∈ S.filter (fun x ↦ a < x ∧ x < b) :=
          Finset.mem_filter.mpr ⟨hTS, hT.1, hT.2.trans hT₁b⟩
        linarith [Finset.min'_le _ T hmem, hT.2]
      have hcard2 : (S.filter (fun T ↦ T₁ < T ∧ T < b)).card ≤ n := by
        have hss : S.filter (fun T ↦ T₁ < T ∧ T < b) ⊂ S.filter (fun T ↦ a < T ∧ T < b) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨T₁, hT₁_mem, by simp⟩
          · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTS, h1, h2⟩
            exact Finset.mem_filter.mpr ⟨hTS, haT₁.trans h1, h2⟩
        have hlt := Finset.card_lt_card hss; omega
      have hunion : Set.Ioo a b \ (S : Set ℝ) = Set.Ioo a T₁ ∪ (Set.Ioo T₁ b \ (S : Set ℝ)) := by
        ext τ; simp only [Set.mem_sdiff, Set.mem_Ioo, Finset.mem_coe, Set.mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, hS⟩
          rcases lt_trichotomy τ T₁ with hlt | rfl | hgt
          · exact Or.inl ⟨h1, hlt⟩
          · exact absurd hT₁_S hS
          · exact Or.inr ⟨⟨hgt, h2⟩, hS⟩
        · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hS⟩)
          · exact ⟨⟨h1, h2.trans hT₁b⟩, fun hS ↦ Set.notMem_empty τ (hdisj1 ▸ ⟨⟨h1, h2⟩, hS⟩)⟩
          · exact ⟨⟨haT₁.trans h1, h2⟩, hS⟩
      have hcard1 : (S.filter (fun T ↦ a < T ∧ T < T₁)).card ≤ n := by
        have h0 : S.filter (fun T ↦ a < T ∧ T < T₁) = ∅ := by
          ext T; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hTS h1 h2; exact Set.notMem_empty T (hdisj1 ▸ ⟨⟨h1, h2⟩, hTS⟩)
        simp [h0]
      exact hsplit a T₁ b ha haT₁ hT₁b hdisj1 hunion
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1.1])
        (ih a T₁ ha haT₁.le hcard1) (ih T₁ b (ha.trans haT₁.le) hT₁b.le hcard2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ih a b ha hab (by simp [hne])

end GlobalWirtingerHelpers

/-! ### Part (3): Global dissipation integrability and singular-jump Wirtinger monotonicity -/

section GlobalWirtingerMonotonicity

variable {p : Fin 8 → ℝ} {α₀ : ℝ} {u₀ d₀ : Vec3 → Vec3} {u d : ℝ → Vec3 → Vec3}
  {P : ℝ → Vec3 → ℝ} {S : Finset ℝ}

/-- For every global weak Ericksen–Leslie solution $(u, d, P, \mathcal{S})$ and all $0 \le s \le t$,
the spatial dissipation integral $\tau \mapsto \int_{\mathbb{S}^2} \mathcal{D}_p(u, d)(\tau, z)\,
dv_0(z)$ is Lebesgue-integrable on $(s, t) \setminus \mathcal{S}$. -/
theorem integrableOn_elDissipationDensity_sdiff (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun τ ↦ ∫ z : Metric.sphere (0 : Vec3) 1,
      elDissipationDensity p u d τ z.1 ∂sphereMeasure2) (Set.Ioo s t \ (S : Set ℝ)) volume :=
  singular_set_induction (S := S)
    (Q := fun a b ↦ IntegrableOn (fun τ ↦ ∫ z : S2,
      elDissipationDensity p u d τ z.1 ∂sphereMeasure2) (Set.Ioo a b \ (S : Set ℝ)) volume)
    (fun _ _ ↦ by simp only [Set.Ioo_self, Set.empty_sdiff, integrableOn_empty])
    (fun _ _ ha hab hdisj hsdiff ↦ by
      rw [hsdiff]; exact (integrableOn_and_tendsto_dissip_on_Ioo hsol ha hab hdisj).1)
    (fun _ _ _ ha haT₁ _ hdisj1 hunion _ _ h2 ↦ by
      rw [hunion]; exact (integrableOn_and_tendsto_dissip_on_Ioo hsol ha haT₁ hdisj1).1.union h2)
    hs hst

private lemma wirtinger_signed_global_le
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S)
    (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    signedWirtingerExcess σ u d t +
      ∫ τ in Set.Ioo s t \ (S : Set ℝ),
        (∫ z : S2, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) ≤
      signedWirtingerExcess σ u d s :=
  singular_set_induction (S := S)
    (Q := fun a b ↦ signedWirtingerExcess σ u d b +
      ∫ τ in Set.Ioo a b \ (S : Set ℝ),
        (∫ z : S2, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) ≤
      signedWirtingerExcess σ u d a)
    (fun _ _ ↦ by simp only [Set.Ioo_self, Set.empty_sdiff, setIntegral_empty, add_zero, le_rfl])
    (fun _ _ ha hab hdisj hsdiff ↦ by
      rw [hsdiff]; exact wirtinger_signed_singular_free_step hsol ha hab hdisj σ hσ)
    (fun a T₁ b ha haT₁ hT₁b hdisj1 hunion hdisj_u _ h2 ↦ by
      have h1 := wirtinger_signed_singular_free_step hsol ha haT₁ hdisj1 σ hσ
      rw [hunion, setIntegral_union hdisj_u (measurableSet_Ioo.diff (Finset.measurableSet S))
        (integrableOn_and_tendsto_dissip_on_Ioo hsol ha haT₁ hdisj1).1
        (integrableOn_elDissipationDensity_sdiff hsol (ha.trans haT₁.le) hT₁b.le)]
      linarith)
    hs hst

/-- Global singular-jump holomorphic Wirtinger energy-dissipation inequality across $\mathcal{S}$.
-/
theorem holExcess_add_integral_dissipation_le
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ((1 / 2 : ℝ) * sphereL2NormSq (u t) + 2 * sphereHolEnergy (d t)) +
      ∫ τ in Set.Ioo s t \ (S : Set ℝ),
        (∫ z : Metric.sphere (0 : Vec3) 1, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) ≤
      (1 / 2 : ℝ) * sphereL2NormSq (u s) + 2 * sphereHolEnergy (d s) := by
  simpa only [signedWirtingerExcess_neg_one] using
    wirtinger_signed_global_le hsol (-1) (Or.inl rfl) hs hst

/-- Global singular-jump anti-holomorphic Wirtinger energy-dissipation inequality across
$\mathcal{S}$. -/
theorem antiHolExcess_add_integral_dissipation_le
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ((1 / 2 : ℝ) * sphereL2NormSq (u t) + 2 * sphereAntiHolEnergy (d t)) +
      ∫ τ in Set.Ioo s t \ (S : Set ℝ),
        (∫ z : Metric.sphere (0 : Vec3) 1, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) ≤
      (1 / 2 : ℝ) * sphereL2NormSq (u s) + 2 * sphereAntiHolEnergy (d s) := by
  simpa only [signedWirtingerExcess_one] using
    wirtinger_signed_global_le hsol 1 (Or.inr rfl) hs hst

private lemma setIntegral_elDissipationDensity_nonneg
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {s t : ℝ} (hs : 0 ≤ s) :
    0 ≤ ∫ τ in Set.Ioo s t \ (S : Set ℝ),
      (∫ z : S2, elDissipationDensity p u d τ z.1 ∂sphereMeasure2) := by
  have hsol' := (isGlobalWeakELSolution_def ..).mp hsol
  refine setIntegral_nonneg (measurableSet_Ioo.diff (Finset.measurableSet S)) fun τ hτ ↦
    integral_nonneg fun z ↦ elDissipationDensity_nonneg hsol'.1.1 hsol'.1.2.1 hsol'.2.2.2.1.2
      ⟨lt_of_le_of_lt hs hτ.1.1, hτ.2⟩ z.2

/-- Global monotonicity of the holomorphic kinetic-Wirtinger excess
$\frac{1}{2}\|u(t)\|_{L^2}^2 + 2 E_\partial(d(t))$ across all singular times. -/
theorem holExcess_mono
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 / 2 : ℝ) * sphereL2NormSq (u t) + 2 * sphereHolEnergy (d t) ≤
      (1 / 2 : ℝ) * sphereL2NormSq (u s) + 2 * sphereHolEnergy (d s) := by
  linarith [holExcess_add_integral_dissipation_le hsol hs hst,
    setIntegral_elDissipationDensity_nonneg hsol (t := t) hs]

/-- Global monotonicity of the anti-holomorphic kinetic-Wirtinger excess
$\frac{1}{2}\|u(t)\|_{L^2}^2 + 2 E_{\bar{\partial}}(d(t))$ across all singular times. -/
theorem antiHolExcess_mono
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 / 2 : ℝ) * sphereL2NormSq (u t) + 2 * sphereAntiHolEnergy (d t) ≤
      (1 / 2 : ℝ) * sphereL2NormSq (u s) + 2 * sphereAntiHolEnergy (d s) := by
  linarith [antiHolExcess_add_integral_dissipation_le hsol hs hst,
    setIntegral_elDissipationDensity_nonneg hsol (t := t) hs]

/-- Global monotonicity of the minimum kinetic-Wirtinger excess
$\frac{1}{2}\|u(t)\|_{L^2}^2 + 2 \min\{E_\partial(d(t)), E_{\bar{\partial}}(d(t))\}$ across all
singular times. -/
theorem min_wirtinger_excess_mono
    (hsol : IsGlobalWeakELSolution p α₀ u₀ d₀ u d P S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 / 2 : ℝ) * sphereL2NormSq (u t) +
        2 * min (sphereHolEnergy (d t)) (sphereAntiHolEnergy (d t)) ≤
      (1 / 2 : ℝ) * sphereL2NormSq (u s) +
        2 * min (sphereHolEnergy (d s)) (sphereAntiHolEnergy (d s)) := by
  rcases le_total (sphereHolEnergy (d s)) (sphereAntiHolEnergy (d s)) with h | h
  · rw [min_eq_left h]
    linarith [holExcess_mono hsol hs hst,
      min_le_left (sphereHolEnergy (d t)) (sphereAntiHolEnergy (d t))]
  · rw [min_eq_right h]
    linarith [antiHolExcess_mono hsol hs hst,
      min_le_right (sphereHolEnergy (d t)) (sphereAntiHolEnergy (d t))]

end GlobalWirtingerMonotonicity

/-! ### Part (4): Same-chirality minority-energy decay -/

/-- Along an asymptotic bubble tree whose body $d_\infty$ and bubbles $\{\omega_j\}$ all share the
same chirality (all anti-holomorphic with $E_\partial = 0$, or all holomorphic with
$E_{\bar{\partial}} = 0$), the minority conformal energy satisfies
$\min\{E_\partial(d(t_n)), E_{\bar{\partial}}(d(t_n))\} \to 0$. -/
theorem tendsto_min_wirtinger_zero_of_same_chirality {u d : ℝ → Vec3 → Vec3} {S : Finset ℝ}
    {tSeq : ℕ → ℝ} {dInf : Vec3 → Vec3} {K : ℕ} {bubbles : Fin K → Vec3 → Vec3}
    (hbt : IsAsymptoticBubbleTree u d S tSeq dInf K bubbles)
    (hd : ∀ n, MemSphereMapH1 (d (tSeq n)))
    (hch : (sphereHolEnergy dInf = 0 ∧ ∀ j, sphereHolEnergy (bubbles j) = 0) ∨
      (sphereAntiHolEnergy dInf = 0 ∧ ∀ j, sphereAntiHolEnergy (bubbles j) = 0)) :
    Tendsto (fun n ↦ min (sphereHolEnergy (d (tSeq n))) (sphereAntiHolEnergy (d (tSeq n))))
      atTop (𝓝 0) := by
  have hbt' := (isAsymptoticBubbleTree_def ..).mp hbt
  have hE := hbt'.2.2.2.2.2.2.2.2.1; have hJ := hbt'.2.2.2.2.2.2.2.2.2
  have hhol_eq : ∀ {v : Vec3 → Vec3}, MemSphereMapH1 v →
      sphereHolEnergy v = (1 / 2 : ℝ) * (sphereDirichletEnergy v + sphereJacobianIntegral v) :=
    fun hv ↦ by
      linarith [sphereDirichletEnergy_eq_hol_add_antiHol hv,
        sphereJacobianIntegral_eq_hol_sub_antiHol hv]
  have hahol_eq : ∀ {v : Vec3 → Vec3}, MemSphereMapH1 v →
      sphereAntiHolEnergy v = (1 / 2 : ℝ) * (sphereDirichletEnergy v - sphereJacobianIntegral v) :=
    fun hv ↦ by
      linarith [sphereDirichletEnergy_eq_hol_add_antiHol hv,
        sphereJacobianIntegral_eq_hol_sub_antiHol hv]
  have hstep : ∀ (σ : ℝ)
      (h0 : sphereDirichletEnergy dInf + σ * sphereJacobianIntegral dInf = 0)
      (hj : ∀ j, sphereDirichletEnergy (bubbles j) + σ * sphereJacobianIntegral (bubbles j) = 0),
      Tendsto (fun n ↦ (1 / 2 : ℝ) * (sphereDirichletEnergy (d (tSeq n)) +
        σ * sphereJacobianIntegral (d (tSeq n)))) atTop (𝓝 0) := fun σ h0 hj ↦ by
    have hsum0 : (sphereDirichletEnergy dInf + ∑ j, sphereDirichletEnergy (bubbles j)) +
        σ * (sphereJacobianIntegral dInf + ∑ j, sphereJacobianIntegral (bubbles j)) = 0 := by
      have : (sphereDirichletEnergy dInf + ∑ j, sphereDirichletEnergy (bubbles j)) +
          σ * (sphereJacobianIntegral dInf + ∑ j, sphereJacobianIntegral (bubbles j)) =
          (sphereDirichletEnergy dInf + σ * sphereJacobianIntegral dInf) +
            ∑ j, (sphereDirichletEnergy (bubbles j) + σ * sphereJacobianIntegral (bubbles j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [this, h0, Finset.sum_eq_zero fun j _ ↦ hj j, add_zero]
    simpa [hsum0] using (hE.add (hJ.const_mul σ)).const_mul (1 / 2 : ℝ)
  rcases hch with ⟨hdInf0, hbub0⟩ | ⟨hdInf0, hbub0⟩
  · have hhol : Tendsto (fun n ↦ sphereHolEnergy (d (tSeq n))) atTop (𝓝 0) :=
      (hstep 1 (by linarith [hhol_eq hbt'.2.2.2.1.memSphereMapH1])
        (fun j ↦ by linarith [hhol_eq (hbt'.2.2.2.2.1 j).1.memSphereMapH1, hbub0 j])).congr
        fun n ↦ by linarith [hhol_eq (hd n)]
    exact squeeze_zero (fun _ ↦ le_min (sphereHolEnergy_nonneg _) (sphereAntiHolEnergy_nonneg _))
      (fun _ ↦ min_le_left _ _) hhol
  · have hahol : Tendsto (fun n ↦ sphereAntiHolEnergy (d (tSeq n))) atTop (𝓝 0) :=
      (hstep (-1) (by linarith [hahol_eq hbt'.2.2.2.1.memSphereMapH1])
        (fun j ↦ by linarith [hahol_eq (hbt'.2.2.2.2.1 j).1.memSphereMapH1, hbub0 j])).congr
        fun n ↦ by linarith [hahol_eq (hd n)]
    exact squeeze_zero (fun _ ↦ le_min (sphereHolEnergy_nonneg _) (sphereAntiHolEnergy_nonneg _))
      (fun _ ↦ min_le_right _ _) hahol

end PaperLib.EricksenLeslie

end
