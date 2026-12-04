module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.MollifiedVec
public import PaperLib.MeasureTheory.Geometric.MetricCurrent.RiemannStieltjes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Cauchy-Regularized Solenoidal Velocity Fields and Measure-Preserving ODE Flows

For a boundaryless one-dimensional Ambrosio-Kirchheim metric current $S$ on
$(\mathbb{R}^d, \|\cdot\|_\infty)$ ($d \ge 1$), this module regularizes the smooth mollified vector
field $v_\varepsilon$ via a positive Cauchy product tail weight and a symmetric log-sum-exp envelope
to obtain a globally Lipschitz velocity field $u : \mathbb{R}^d \to \mathbb{R}^d$ with $\|u\|_\infty
\le 1$ everywhere and a positive $L^1$ density $\rho$ satisfying $u_i \rho = v_{\varepsilon, i}$.
Applying distributional vanishing of the spatial divergence alongside uniqueness for the homogeneous
continuity equation yields an exact flow-invariant finite Borel measure $\nu = \rho\, \mathcal{L}^d$
whose trajectories approximate $S$ in normalized Riemann-Stieltjes pairing up to $O(\varepsilon)$.

## Main results

- `PaperLib.MeasureTheory.riemannStieltjesIntegral_eq_integral_mul_deriv`: identification of the
  Riemann-Stieltjes integral $\int_a^b F\, dG$ with $\int_{t \in [a, b]} F(t) G'(t)\, dt$ for
  Lipschitz $F$ and $C^1$ integrator $G$.
- `PaperLib.MeasureTheory.MetricCurrent1.exists_mollifiedFlowApprox`: construction of the
  flow-invariant finite Borel measure $\nu$ and $1$-Lipschitz autonomous flow $\Psi$ approximating a
  boundaryless $1$-current $S$ on `Fin d → ℝ`.

## References

- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390,
  <https://doi.org/10.1016/j.jfa.2012.08.009>.
- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  <https://doi.org/10.1007/978-3-642-62010-2>.
-/

namespace PaperLib.MeasureTheory

public section

open _root_.MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal NNReal Topology Convolution

private lemma integrable_finset_sum_flow {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, f a x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_flow {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ x, (∑ a ∈ s, f a x) ∂μ = ∑ a ∈ s, ∫ x, f a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_flow s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma clm_apply_eq_sum_pi_flow {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    L v = ∑ i : Fin d, v i * L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private lemma finset_prod_le_prod_flow {α : Type*} (s : Finset α) (f g : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    exact mul_le_mul hale
      (ih (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hle b (Finset.mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
      (ha0.trans hale)

/-! ### Riemann-Stieltjes integration against a continuously differentiable integrator -/

private lemma sum_setIntegral_Ioc_local {H : ℝ → ℝ} {a b : ℝ}
    (hH : IntegrableOn H (Icc a b) volume) {t : ℕ → ℝ} (ht : Monotone t) (ht0 : a ≤ t 0) :
    ∀ k : ℕ, t k ≤ b →
      ∑ i ∈ Finset.range k, ∫ u in Ioc (t i) (t (i + 1)), H u = ∫ u in Ioc (t 0) (t k), H u
  | 0, _ => by simp
  | k + 1, hk => by
    have hdisj : Disjoint (Ioc (t 0) (t k)) (Ioc (t k) (t (k + 1))) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have htk : t k ≤ b := (ht (Nat.le_succ k)).trans hk
    have h1 : IntegrableOn H (Ioc (t 0) (t k)) volume :=
      hH.mono_set fun _ hu ↦ ⟨ht0.trans hu.1.le, hu.2.trans htk⟩
    have h2 : IntegrableOn H (Ioc (t k) (t (k + 1))) volume :=
      hH.mono_set fun _ hu ↦ ⟨(ht0.trans (ht (Nat.zero_le k))).trans hu.1.le, hu.2.trans hk⟩
    rw [Finset.sum_range_succ, sum_setIntegral_Ioc_local hH ht ht0 k htk,
      ← setIntegral_union hdisj measurableSet_Ioc h1 h2,
      Ioc_union_Ioc_eq_Ioc (ht (Nat.zero_le k)) (ht (Nat.le_succ k))]

/-- When $F$ is Lipschitz on $[a, b]$ and $G$ has continuous bounded derivative $G'$ on $[a, b]$,
the Riemann-Stieltjes integral $\int_a^b F\, dG$ equals $\int_{t \in [a, b]} F(t) G'(t)\, dt$. -/
theorem riemannStieltjesIntegral_eq_integral_mul_deriv {F G G' : ℝ → ℝ} {L_F K a b : ℝ}
    (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt G (G' t) t)
    (hG'_cont : ContinuousOn G' (Icc a b))
    (hG'_bdd : ∀ t ∈ Icc a b, |G' t| ≤ K) :
    riemannStieltjesIntegral F G a b = ∫ t in Icc a b, F t * G' t := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [Measure.restrict_singleton]
  have hLF : 0 ≤ L_F := by
    have h := hF b ⟨hab, le_rfl⟩ a ⟨le_rfl, hab⟩
    rw [abs_of_pos (sub_pos.mpr hab_lt)] at h
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (sub_pos.mpr hab_lt)
  have hK : 0 ≤ K := (abs_nonneg (G' a)).trans (hG'_bdd a ⟨le_rfl, hab⟩)
  have hG_lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y| := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hG'_bdd t ht)
      (convex_Icc a b) hy hx
  have hF_cont : ContinuousOn F (Icc a b) :=
    ((lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal L_F)).mpr fun x hx y hy ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L_F hLF] using hF x hx y hy).continuousOn
  have hFG_int : IntegrableOn (fun u ↦ F u * G' u) (Icc a b) volume :=
    (hF_cont.mul hG'_cont).integrableOn_Icc
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_))
  rw [zero_add]
  let C_err : ℝ := 2 * (L_F * K * (b - a) ^ 2) + 1
  have hC_pos : 0 < C_err := by positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (C_err / δ)
  have hm_pos : 0 < m := Nat.cast_pos.mp ((div_nonneg hC_pos.le hδ.le).trans_lt hm_gt)
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let t : ℕ → ℝ := uniformGridPt a b m
  have ht_mono : Monotone t := monotone_uniformGridPt hab m
  have ht_mem : ∀ k ≤ m, t k ∈ Icc a b := fun k hk ↦ uniformGridPt_mem_Icc hab hm_pos hk
  have ht_step : ∀ i, t (i + 1) - t i = (b - a) / (m : ℝ) := uniformGridPt_succ_sub a b m
  let S_m : ℝ := ∑ i ∈ Finset.range m, F (t i) * (G (t (i + 1)) - G (t i))
  have herr_rs : |riemannStieltjesIntegral F G a b - S_m| ≤
      L_F * K * (b - a) ^ 2 / (m : ℝ) :=
    abs_riemannStieltjesIntegral_sub_sum_le hab hm_pos hF hG_lip t
      fun i _ ↦ ⟨le_rfl, ht_mono (Nat.le_succ i)⟩
  have hS_int : S_m = ∑ i ∈ Finset.range m, ∫ u in Ioc (t i) (t (i + 1)), F (t i) * G' u := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    have hti := ht_mem i him.le
    have hti1 := ht_mem (i + 1) (Nat.succ_le_of_lt him)
    have hle_i : t i ≤ t (i + 1) := ht_mono (Nat.le_succ i)
    have hftc : ∫ u in t i..t (i + 1), G' u = G (t (i + 1)) - G (t i) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hderiv u ⟨hti.1.trans (uIcc_of_le hle_i ▸ hu).1,
          (uIcc_of_le hle_i ▸ hu).2.trans hti1.2⟩)
        ((hG'_cont.mono (Icc_subset_Icc hti.1 hti1.2)).intervalIntegrable_of_Icc hle_i)
    rw [intervalIntegral.integral_of_le hle_i] at hftc
    rw [integral_const_mul, hftc]
  have hI_split : ∫ u in Icc a b, F u * G' u =
      ∑ i ∈ Finset.range m, ∫ u in Ioc (t i) (t (i + 1)), F u * G' u := by
    have htel := sum_setIntegral_Ioc_local hFG_int ht_mono (by simp [t]) m
      (by simp [t, uniformGridPt_self a b hm_pos])
    rw [show t 0 = a by simp [t], show t m = b by simp [t, uniformGridPt_self a b hm_pos]] at htel
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← htel]
  have herr_int : |(∫ u in Icc a b, F u * G' u) - S_m| ≤
      L_F * K * (b - a) ^ 2 / (m : ℝ) := by
    rw [hI_split, hS_int, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range m, _
        ≤ ∑ _ ∈ Finset.range m, L_F * K * ((b - a) / (m : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have him : i < m := Finset.mem_range.mp hi
          have hti := ht_mem i him.le
          have hti1 := ht_mem (i + 1) (Nat.succ_le_of_lt him)
          have h1 : IntegrableOn (fun u ↦ F u * G' u) (Ioc (t i) (t (i + 1))) volume :=
            hFG_int.mono_set fun _ hu ↦ ⟨hti.1.trans hu.1.le, hu.2.trans hti1.2⟩
          have h2 : IntegrableOn (fun u ↦ F (t i) * G' u) (Ioc (t i) (t (i + 1))) volume :=
            ((hG'_cont.mono (Icc_subset_Icc hti.1 hti1.2)).integrableOn_Icc.mono_set
              Ioc_subset_Icc_self).const_mul _
          have hfin : volume (Ioc (t i) (t (i + 1))) < ⊤ := by simp
          rw [← integral_sub h1 h2]
          refine abs_integral_le_integral_abs.trans ?_
          have hmono := setIntegral_mono_on (μ := volume) (h1.sub h2).abs
            (integrableOn_const (C := L_F * K * ((b - a) / (m : ℝ))) hfin.ne)
            measurableSet_Ioc fun u hu ↦ by
              simp only [Pi.sub_apply]
              rw [← sub_mul, abs_mul]
              have hu_mem : u ∈ Icc a b := ⟨hti.1.trans hu.1.le, hu.2.trans hti1.2⟩
              have hdu : |u - t i| ≤ (b - a) / (m : ℝ) := by
                rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le), ← ht_step i]; linarith [hu.2]
              exact (mul_le_mul ((hF u hu_mem (t i) hti).trans
                  (mul_le_mul_of_nonneg_left hdu hLF))
                (hG'_bdd u hu_mem) (abs_nonneg _)
                (mul_nonneg hLF (div_nonneg (sub_nonneg.mpr hab) hm_r.le))).trans_eq (by ring)
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, ht_step i,
            ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hab) hm_r.le)] at hmono
          exact hmono.trans_eq (by ring)
      _ = L_F * K * (b - a) ^ 2 / (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hm_r.ne']
  have hlt_δ : C_err / (m : ℝ) < δ :=
    (div_lt_iff₀ hm_r).mpr (by linarith [(div_lt_iff₀ hδ).mp hm_gt])
  set I_lhs := riemannStieltjesIntegral F G a b
  set I_rhs := ∫ t in Icc a b, F t * G' t
  rw [show I_lhs - I_rhs = (I_lhs - S_m) - (I_rhs - S_m) by ring]
  have htri := abs_sub (I_lhs - S_m) (I_rhs - S_m)
  have hsum : 2 * (L_F * K * (b - a) ^ 2 / (m : ℝ)) ≤ C_err / (m : ℝ) := by
    rw [show 2 * (L_F * K * (b - a) ^ 2 / (m : ℝ)) =
      (2 * (L_F * K * (b - a) ^ 2)) / (m : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by dsimp [C_err]; linarith) hm_r.le
  linarith

/-! ### Cauchy product weights and symmetric log-sum-exp velocity regularization -/

private lemma lipschitzWith_of_dist_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    {f : E → F} {K : ℝ≥0}
    (h : ∀ x y : E, dist x y ≤ 1 → dist (f x) (f y) ≤ (K : ℝ) * dist x y) :
    LipschitzWith K f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (dist x y)
  have hN_pos : 0 < N := Nat.cast_pos.mp (dist_nonneg.trans_lt hN_gt)
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let p : ℕ → E := fun k ↦ x + ((k : ℝ) / (N : ℝ)) • (y - x)
  have hp_step : ∀ k, dist (p k) (p (k + 1)) = (1 / (N : ℝ)) * dist x y := fun k ↦ by
    have hsub : p k - p (k + 1) = (-((1 : ℝ) / (N : ℝ))) • (y - x) := by
      dsimp only [p]; push_cast
      rw [sub_add_eq_sub_sub, add_sub_right_comm, sub_self, zero_add, ← sub_smul]
      congr 1; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr hN_r), ← dist_eq_norm, dist_comm]
  have hp_le_one : ∀ k, dist (p k) (p (k + 1)) ≤ 1 := fun k ↦ by
    rw [hp_step k, one_div_mul_eq_div, div_le_one hN_r]; exact hN_gt.le
  have hind : ∀ k : ℕ, dist (f (p 0)) (f (p k)) ≤
      (k : ℝ) * ((K : ℝ) * ((1 / (N : ℝ)) * dist x y)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc dist (f (p 0)) (f (p (k + 1)))
          ≤ dist (f (p 0)) (f (p k)) + dist (f (p k)) (f (p (k + 1))) := dist_triangle _ _ _
        _ ≤ (k : ℝ) * ((K : ℝ) * ((1 / (N : ℝ)) * dist x y)) +
              (K : ℝ) * dist (p k) (p (k + 1)) := add_le_add ih (h _ _ (hp_le_one k))
        _ = ((k + 1 : ℕ) : ℝ) * ((K : ℝ) * ((1 / (N : ℝ)) * dist x y)) := by
            rw [hp_step k]; push_cast; ring
  have hp0 : p 0 = x := by simp [p]
  have hpN : p N = y := by
    dsimp only [p]; rw [div_self hN_r.ne', one_smul, add_sub_cancel]
  have hN_cancel : (N : ℝ) * ((K : ℝ) * ((1 / (N : ℝ)) * dist x y)) = (K : ℝ) * dist x y := by
    field_simp [hN_r.ne']
  have hfin := hind N
  rwa [hp0, hpN, hN_cancel] at hfin

private noncomputable def cauchy1D (t : ℝ) : ℝ :=
  (Real.pi * (1 + t ^ 2))⁻¹

private lemma cauchy1D_pos (t : ℝ) : 0 < cauchy1D t := by
  have := Real.pi_pos
  dsimp only [cauchy1D]; positivity

private lemma cauchy1D_le_one (t : ℝ) : cauchy1D t ≤ 1 := by
  dsimp only [cauchy1D]
  refine inv_le_one_of_one_le₀ ?_
  nlinarith [Real.two_le_pi, sq_nonneg t]

private lemma integrable_cauchy1D : Integrable cauchy1D volume := by
  have heq : cauchy1D = fun t : ℝ ↦ (Real.pi)⁻¹ * (1 + t ^ 2)⁻¹ := by
    ext t; simp only [cauchy1D, mul_inv_rev]; ring
  rw [heq]
  exact integrable_inv_one_add_sq.const_mul _

private lemma integral_cauchy1D : ∫ t : ℝ, cauchy1D t = 1 := by
  have heq : cauchy1D = fun t : ℝ ↦ (Real.pi)⁻¹ * (1 + t ^ 2)⁻¹ := by
    ext t; simp only [cauchy1D, mul_inv_rev]; ring
  rw [heq, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

private lemma cauchy1D_le_three_mul {s t : ℝ} (hst : |s - t| ≤ 1) :
    cauchy1D s ≤ 3 * cauchy1D t := by
  have := Real.pi_pos
  dsimp only [cauchy1D]
  have hs_pos : 0 < Real.pi * (1 + s ^ 2) := by positivity
  have ht_pos : 0 < Real.pi * (1 + t ^ 2) := by positivity
  rw [inv_le_iff_one_le_mul₀ hs_pos]
  have hsq : 1 + t ^ 2 ≤ 3 * (1 + s ^ 2) := by
    rw [abs_le] at hst
    nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1), sq_nonneg (t - s)]
  have hmul : Real.pi * (1 + t ^ 2) ≤ 3 * (Real.pi * (1 + s ^ 2)) := by
    nlinarith [Real.pi_pos]
  calc (1 : ℝ) = (Real.pi * (1 + t ^ 2)) * (Real.pi * (1 + t ^ 2))⁻¹ :=
        (mul_inv_cancel₀ ht_pos.ne').symm
    _ ≤ (3 * (Real.pi * (1 + s ^ 2))) * (Real.pi * (1 + t ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr ht_pos.le)
    _ = 3 * (Real.pi * (1 + t ^ 2))⁻¹ * (Real.pi * (1 + s ^ 2)) := by ring

private lemma abs_cauchy1D_sub_le {s t : ℝ} (hst : |s - t| ≤ 1) :
    |cauchy1D s - cauchy1D t| ≤ 2 * cauchy1D t * |s - t| := by
  have hs_pos : 0 < 1 + s ^ 2 := by positivity
  have h_eq : cauchy1D s - cauchy1D t = cauchy1D t * ((t - s) * (t + s) / (1 + s ^ 2)) := by
    dsimp only [cauchy1D]
    field_simp [Real.pi_ne_zero, hs_pos.ne', (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne']
    ring
  have hfrac : |t + s| / (1 + s ^ 2) ≤ 2 := by
    rw [div_le_iff₀ hs_pos, abs_le]
    rw [abs_le] at hst
    constructor <;> nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1)]
  rw [h_eq, abs_mul, abs_of_pos (cauchy1D_pos t), abs_div, abs_mul, abs_of_pos hs_pos,
    abs_sub_comm]
  calc cauchy1D t * (|s - t| * |t + s| / (1 + s ^ 2))
      = cauchy1D t * |s - t| * (|t + s| / (1 + s ^ 2)) := by ring
    _ ≤ cauchy1D t * |s - t| * 2 :=
        mul_le_mul_of_nonneg_left hfrac (mul_nonneg (cauchy1D_pos t).le (abs_nonneg _))
    _ = 2 * cauchy1D t * |s - t| := by ring

private noncomputable def cauchyProd (d : ℕ) (z : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, cauchy1D (z i)

private lemma cauchyProd_pos (d : ℕ) (z : Fin d → ℝ) : 0 < cauchyProd d z :=
  Finset.prod_pos fun i _ ↦ cauchy1D_pos (z i)

private lemma cauchyProd_le_one (d : ℕ) (z : Fin d → ℝ) : cauchyProd d z ≤ 1 := by
  simpa [cauchyProd] using finset_prod_le_prod_flow (Finset.univ : Finset (Fin d))
    (fun i ↦ cauchy1D (z i)) (fun _ ↦ 1)
    (fun i _ ↦ (cauchy1D_pos (z i)).le) (fun i _ ↦ cauchy1D_le_one (z i))

private lemma integrable_cauchyProd (d : ℕ) : Integrable (cauchyProd d) volume :=
  Integrable.fintype_prod (f := fun _ : Fin d ↦ cauchy1D)
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) (fun _ ↦ integrable_cauchy1D)

private lemma integral_cauchyProd (d : ℕ) : ∫ z : Fin d → ℝ, cauchyProd d z = 1 := by
  dsimp only [cauchyProd]
  rw [integral_fintype_prod_volume_eq_pow cauchy1D, integral_cauchy1D, one_pow]

private lemma cauchyProd_ge_of_norm_le (d : ℕ) {R : ℝ} (hR : 0 ≤ R) {z : Fin d → ℝ}
    (hz : ‖z‖ ≤ R) : (Real.pi * (1 + R ^ 2))⁻¹ ^ d ≤ cauchyProd d z := by
  have := Real.pi_pos
  calc (Real.pi * (1 + R ^ 2))⁻¹ ^ d
      = ∏ _ : Fin d, (Real.pi * (1 + R ^ 2))⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin d, cauchy1D (z i) := by
        refine finset_prod_le_prod_flow Finset.univ _ _ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        dsimp only [cauchy1D]
        have hzi : |z i| ≤ R := (Real.norm_eq_abs (z i) ▸ norm_le_pi_norm z i).trans hz
        have hsq : (z i) ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)

private lemma prod_cauchy1D_le_and_sub_le {d : ℕ} (s : Finset (Fin d)) {z₁ z₂ : Fin d → ℝ}
    (hdist : dist z₁ z₂ ≤ 1) :
    (∏ i ∈ s, cauchy1D (z₁ i) ≤ (3 : ℝ) ^ s.card * ∏ i ∈ s, cauchy1D (z₂ i)) ∧
      |(∏ i ∈ s, cauchy1D (z₁ i)) - ∏ i ∈ s, cauchy1D (z₂ i)| ≤
        (s.card : ℝ) * (3 : ℝ) ^ s.card * dist z₁ z₂ * ∏ i ∈ s, cauchy1D (z₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_dist : |z₁ a - z₂ a| ≤ dist z₁ z₂ := by
      simpa [Real.dist_eq] using dist_le_pi_dist z₁ z₂ a
    have ha_le1 : |z₁ a - z₂ a| ≤ 1 := ha_dist.trans hdist
    have ha_rat := cauchy1D_le_three_mul ha_le1
    have ha_sub := (abs_cauchy1D_sub_le ha_le1).trans
      (mul_le_mul_of_nonneg_left ha_dist (by linarith [cauchy1D_pos (z₂ a)]))
    simp_rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    constructor
    · calc cauchy1D (z₁ a) * ∏ i ∈ s, cauchy1D (z₁ i)
          ≤ (3 * cauchy1D (z₂ a)) * ((3 : ℝ) ^ s.card * ∏ i ∈ s, cauchy1D (z₂ i)) :=
            mul_le_mul ha_rat ih.1
              (Finset.prod_nonneg fun i _ ↦ (cauchy1D_pos _).le)
              (by linarith [cauchy1D_pos (z₂ a)])
        _ = (3 : ℝ) ^ (s.card + 1) * (cauchy1D (z₂ a) * ∏ i ∈ s, cauchy1D (z₂ i)) := by
            rw [pow_succ]; ring
    · rw [show cauchy1D (z₁ a) * (∏ i ∈ s, cauchy1D (z₁ i)) -
          cauchy1D (z₂ a) * (∏ i ∈ s, cauchy1D (z₂ i)) =
          (cauchy1D (z₁ a) - cauchy1D (z₂ a)) * (∏ i ∈ s, cauchy1D (z₁ i)) +
            cauchy1D (z₂ a) * ((∏ i ∈ s, cauchy1D (z₁ i)) - ∏ i ∈ s, cauchy1D (z₂ i)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (Finset.prod_pos fun i _ ↦ cauchy1D_pos _),
        abs_of_pos (cauchy1D_pos (z₂ a))]
      have h1 := mul_le_mul ha_sub ih.1
        (Finset.prod_nonneg fun i _ ↦ (cauchy1D_pos _).le)
        (mul_nonneg (by linarith [cauchy1D_pos (z₂ a)]) dist_nonneg)
      have h2 := mul_le_mul_of_nonneg_left ih.2 (cauchy1D_pos (z₂ a)).le
      push_cast
      rw [pow_succ]
      have hcard_ineq : (2 + (s.card : ℝ)) ≤ ((s.card : ℝ) + 1) * 3 := by linarith
      have hprod_nn : 0 ≤ (3 : ℝ) ^ s.card * dist z₁ z₂ *
          (cauchy1D (z₂ a) * ∏ i ∈ s, cauchy1D (z₂ i)) :=
        mul_nonneg (mul_nonneg (by positivity) dist_nonneg)
          (mul_nonneg (cauchy1D_pos _).le (Finset.prod_nonneg fun i _ ↦ (cauchy1D_pos _).le))
      nlinarith

private lemma abs_cauchyProd_sub_le (d : ℕ) {z₁ z₂ : Fin d → ℝ} (hdist : dist z₁ z₂ ≤ 1) :
    |cauchyProd d z₁ - cauchyProd d z₂| ≤
      (d : ℝ) * (3 : ℝ) ^ d * dist z₁ z₂ * cauchyProd d z₂ := by
  simpa [cauchyProd] using (prod_cauchy1D_le_and_sub_le (Finset.univ : Finset (Fin d)) hdist).2

private lemma lipschitzWith_cauchyProd (d : ℕ) :
    LipschitzWith (Real.toNNReal ((d : ℝ) * (3 : ℝ) ^ d)) (cauchyProd d) := by
  refine lipschitzWith_of_dist_le_one fun z₁ z₂ hdist ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  exact (abs_cauchyProd_sub_le d hdist).trans
    (mul_le_of_le_one_right (by positivity) (cauchyProd_le_one d z₂))

private noncomputable def tailWeight {d : ℕ} (μ₀ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  (∫ y, cauchyProd d (x - y) ∂μ₀) + cauchyProd d x

private lemma tailWeight_pos {d : ℕ} (μ₀ : Measure (Fin d → ℝ))
    (x : Fin d → ℝ) : 0 < tailWeight μ₀ x :=
  add_pos_of_nonneg_of_pos (integral_nonneg fun y ↦ (cauchyProd_pos d (x - y)).le)
    (cauchyProd_pos d x)

private lemma abs_tailWeight_sub_le {d : ℕ} (μ₀ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ₀]
    {x₁ x₂ : Fin d → ℝ} (hdist : dist x₁ x₂ ≤ 1) :
    |tailWeight μ₀ x₁ - tailWeight μ₀ x₂| ≤
      (d : ℝ) * (3 : ℝ) ^ d * dist x₁ x₂ * tailWeight μ₀ x₂ := by
  have hint : ∀ x, Integrable (fun y ↦ cauchyProd d (x - y)) μ₀ := fun x ↦
    Integrable.of_bound ((lipschitzWith_cauchyProd d).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (cauchyProd_pos d _)]; exact cauchyProd_le_one d _)
  have hint2 : Integrable (fun y ↦ (d : ℝ) * (3 : ℝ) ^ d * dist x₁ x₂ *
      cauchyProd d (x₂ - y)) μ₀ := (hint x₂).const_mul _
  dsimp only [tailWeight]
  rw [show ((∫ y, cauchyProd d (x₁ - y) ∂μ₀) + cauchyProd d x₁) -
      ((∫ y, cauchyProd d (x₂ - y) ∂μ₀) + cauchyProd d x₂) =
      ((∫ y, cauchyProd d (x₁ - y) ∂μ₀) - ∫ y, cauchyProd d (x₂ - y) ∂μ₀) +
        (cauchyProd d x₁ - cauchyProd d x₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [← integral_sub (hint x₁) (hint x₂)]
  have h_int_bd : |∫ y, (cauchyProd d (x₁ - y) - cauchyProd d (x₂ - y)) ∂μ₀| ≤
      (d : ℝ) * (3 : ℝ) ^ d * dist x₁ x₂ * ∫ y, cauchyProd d (x₂ - y) ∂μ₀ := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono ((hint x₁).sub (hint x₂)).abs hint2 fun y ↦ ?_).trans_eq
      (integral_const_mul _ _)
    simp only [Pi.sub_apply]
    exact (abs_cauchyProd_sub_le d (z₁ := x₁ - y) (z₂ := x₂ - y)
      (by simpa [dist_sub_right] using hdist)).trans_eq (by rw [dist_sub_right])
  have h_pt_bd := abs_cauchyProd_sub_le d hdist
  linarith

private lemma continuous_tailWeight {d : ℕ} (μ₀ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ₀] :
    Continuous (tailWeight μ₀) := by
  have hbdd : ∀ x, tailWeight μ₀ x ≤ μ₀.real univ + 1 := fun x ↦ by
    dsimp only [tailWeight]
    have hint : Integrable (fun y ↦ cauchyProd d (x - y)) μ₀ :=
      Integrable.of_bound ((lipschitzWith_cauchyProd d).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable 1
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (cauchyProd_pos d _)]; exact cauchyProd_le_one d _)
    have h1 : ∫ y, cauchyProd d (x - y) ∂μ₀ ≤ ∫ _ : Fin d → ℝ, (1 : ℝ) ∂μ₀ :=
      integral_mono hint (integrable_const _) fun y ↦ cauchyProd_le_one d _
    rw [integral_const, smul_eq_mul, mul_one] at h1
    linarith [cauchyProd_le_one d x]
  refine (lipschitzWith_of_dist_le_one
    (K := Real.toNNReal ((d : ℝ) * (3 : ℝ) ^ d * (μ₀.real univ + 1)))
    fun x₁ x₂ hdist ↦ ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  calc |tailWeight μ₀ x₁ - tailWeight μ₀ x₂|
      ≤ (d : ℝ) * (3 : ℝ) ^ d * dist x₁ x₂ * tailWeight μ₀ x₂ :=
        abs_tailWeight_sub_le μ₀ hdist
    _ ≤ (d : ℝ) * (3 : ℝ) ^ d * dist x₁ x₂ * (μ₀.real univ + 1) :=
        mul_le_mul_of_nonneg_left (hbdd x₂) (by positivity)
    _ = (d : ℝ) * (3 : ℝ) ^ d * (μ₀.real univ + 1) * dist x₁ x₂ := by ring

private lemma integrable_and_integral_tailWeight {d : ℕ} (μ₀ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ₀] :
    Integrable (tailWeight μ₀) volume ∧ ∫ x, tailWeight μ₀ x = μ₀.real univ + 1 := by
  have hint_y : ∀ x, Integrable (fun y ↦ cauchyProd d (x - y)) μ₀ := fun x ↦
    Integrable.of_bound ((lipschitzWith_cauchyProd d).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (cauchyProd_pos d _)]; exact cauchyProd_le_one d _)
  have hmeas_prod : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ENNReal.ofReal (cauchyProd d (p.1 - p.2))) :=
    ((lipschitzWith_cauchyProd d).continuous.comp
      (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  have hlint_eq : (∫⁻ x, ENNReal.ofReal (∫ y, cauchyProd d (x - y) ∂μ₀) ∂volume) = μ₀ univ := by
    calc ∫⁻ x, ENNReal.ofReal (∫ y, cauchyProd d (x - y) ∂μ₀) ∂volume
        = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (cauchyProd d (x - y)) ∂μ₀) ∂volume :=
          lintegral_congr fun x ↦ ofReal_integral_eq_lintegral_ofReal (hint_y x)
            (Eventually.of_forall fun y ↦ (cauchyProd_pos d _).le)
      _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (cauchyProd d (x - y)) ∂volume) ∂μ₀ :=
          lintegral_lintegral_swap hmeas_prod.aemeasurable
      _ = ∫⁻ _ : Fin d → ℝ, (1 : ℝ≥0∞) ∂μ₀ := by
          refine lintegral_congr fun y ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrable_cauchyProd d).comp_sub_right y)
            (Eventually.of_forall fun x ↦ (cauchyProd_pos d _).le),
            integral_sub_right_eq_self (cauchyProd d) y,
            integral_cauchyProd d, ENNReal.ofReal_one]
      _ = μ₀ univ := by simp
  have hint_conv : Integrable (fun x ↦ ∫ y, cauchyProd d (x - y) ∂μ₀) volume := by
    have hcont : Continuous (fun x ↦ ∫ y, cauchyProd d (x - y) ∂μ₀) := by
      have heq : (fun x ↦ ∫ y, cauchyProd d (x - y) ∂μ₀) =
          fun x ↦ tailWeight μ₀ x - cauchyProd d x := by ext x; simp [tailWeight]
      rw [heq]
      exact (continuous_tailWeight μ₀).sub (lipschitzWith_cauchyProd d).continuous
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ integral_nonneg fun y ↦ (cauchyProd_pos d _).le), hlint_eq]
    exact measure_lt_top μ₀ univ
  have hint_tot : Integrable (tailWeight μ₀) volume := hint_conv.add (integrable_cauchyProd d)
  refine ⟨hint_tot, ?_⟩
  dsimp only [tailWeight]
  rw [integral_add hint_conv (integrable_cauchyProd d), integral_cauchyProd d]
  have hconv_val : ∫ x, (∫ y, cauchyProd d (x - y) ∂μ₀) = μ₀.real univ := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_conv
      (Eventually.of_forall fun x ↦ integral_nonneg fun y ↦ (cauchyProd_pos d _).le)
    rw [hlint_eq] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal
      (integral_nonneg fun x ↦ integral_nonneg fun y ↦ (cauchyProd_pos d _).le),
      ← Measure.real_def] at h2
  rw [hconv_val]

private noncomputable def logSumExpSym {d : ℕ} (q : Fin d → ℝ) : ℝ :=
  Real.log (∑ i : Fin d, (Real.exp (q i) + Real.exp (-q i)))

private lemma exp_add_exp_neg_ge_two (t : ℝ) : 2 ≤ Real.exp t + Real.exp (-t) := by
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp t - 1), Real.exp_pos (-t)]

private lemma sum_exp_ge_two_mul {d : ℕ} (q : Fin d → ℝ) :
    2 * (d : ℝ) ≤ ∑ i : Fin d, (Real.exp (q i) + Real.exp (-q i)) := by
  calc 2 * (d : ℝ) = ∑ _ : Fin d, (2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i : Fin d, (Real.exp (q i) + Real.exp (-q i)) :=
        Finset.sum_le_sum fun i _ ↦ exp_add_exp_neg_ge_two (q i)

private lemma logSumExpSym_ge_log_two_mul {d : ℕ} (hd : 0 < d) (q : Fin d → ℝ) :
    Real.log (2 * (d : ℝ)) ≤ logSumExpSym q :=
  Real.log_le_log (by positivity) (sum_exp_ge_two_mul q)

private lemma logSumExpSym_pos {d : ℕ} (hd : 0 < d) (q : Fin d → ℝ) :
    0 < logSumExpSym q := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact (Real.log_pos (by linarith : (1 : ℝ) < 2 * (d : ℝ))).trans_le
    (logSumExpSym_ge_log_two_mul hd q)

private lemma norm_le_logSumExpSym {d : ℕ} (hd : 0 < d) (q : Fin d → ℝ) :
    ‖q‖ ≤ logSumExpSym q := by
  rw [pi_norm_le_iff_of_nonneg (logSumExpSym_pos hd q).le]
  intro i
  rw [Real.norm_eq_abs, ← Real.log_exp |q i|]
  refine Real.log_le_log (Real.exp_pos _) ?_
  have h_abs : Real.exp |q i| ≤ Real.exp (q i) + Real.exp (-q i) := by
    rcases le_total 0 (q i) with hq | hq
    · rw [abs_of_nonneg hq]; linarith [Real.exp_pos (-q i)]
    · rw [abs_of_nonpos hq]; linarith [Real.exp_pos (q i)]
  exact h_abs.trans (Finset.single_le_sum
    (fun j _ ↦ by positivity : ∀ j ∈ Finset.univ, 0 ≤ Real.exp (q j) + Real.exp (-q j))
    (Finset.mem_univ i))

private lemma logSumExpSym_le {d : ℕ} (hd : 0 < d) (q : Fin d → ℝ) :
    logSumExpSym q ≤ Real.log (2 * (d : ℝ)) + ‖q‖ := by
  rw [← Real.log_exp ‖q‖, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
  refine Real.log_le_log (lt_of_lt_of_le (by positivity) (sum_exp_ge_two_mul q)) ?_
  have hsum : ∑ i : Fin d, (Real.exp (q i) + Real.exp (-q i)) ≤
      ∑ _ : Fin d, (2 * Real.exp ‖q‖) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : |q i| ≤ ‖q‖ := Real.norm_eq_abs (q i) ▸ norm_le_pi_norm q i
    have h1 : Real.exp (q i) ≤ Real.exp ‖q‖ := Real.exp_le_exp.mpr ((le_abs_self _).trans hi)
    have h2 : Real.exp (-q i) ≤ Real.exp ‖q‖ := Real.exp_le_exp.mpr ((neg_le_abs _).trans hi)
    linarith
  refine hsum.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma abs_logSumExpSym_sub_le {d : ℕ} (hd : 0 < d) (q₁ q₂ : Fin d → ℝ) :
    |logSumExpSym q₁ - logSumExpSym q₂| ≤ dist q₁ q₂ := by
  have h_one_side : ∀ a b : Fin d → ℝ, logSumExpSym a - logSumExpSym b ≤ dist a b :=
    fun a b ↦ by
      rw [sub_le_iff_le_add]
      dsimp only [logSumExpSym]
      rw [← Real.log_exp (dist a b),
        ← Real.log_mul (Real.exp_pos _).ne'
          (lt_of_lt_of_le (by positivity) (sum_exp_ge_two_mul b)).ne']
      refine Real.log_le_log (lt_of_lt_of_le (by positivity) (sum_exp_ge_two_mul a)) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : |a i - b i| ≤ dist a b := by simpa [Real.dist_eq] using dist_le_pi_dist a b i
      rw [abs_le] at hi
      have h1 : Real.exp (a i) ≤ Real.exp (dist a b) * Real.exp (b i) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-a i) ≤ Real.exp (dist a b) * Real.exp (-b i) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
  rw [abs_le]
  exact ⟨by linarith [h_one_side q₂ q₁, dist_comm q₁ q₂], h_one_side q₁ q₂⟩

private lemma exists_bounded_lipschitz_quotient {d : ℕ}
    (S : MetricCurrent1 (Fin d → ℝ)) {μ₀ : Measure (Fin d → ℝ)}
    (hμ₀ : IsMassDominatingMeasure1 S μ₀) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (q : (Fin d → ℝ) → (Fin d → ℝ)) (K_q : ℝ≥0),
      LipschitzWith K_q q ∧
      ∀ x i, q x i = S.mollifyVec hε x i / (η * tailWeight μ₀ x) := by
  have := hμ₀.1
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨L_ρ, hL_ρ_hol, hM_ρ⟩ := ContDiff.exists_holderWith_and_norm_le_of_hasCompactSupport
    (contDiff_bumpMollifier d hε (n := 1)) (hasCompactSupport_bumpMollifier d hε) (α := 1) le_rfl
  have hρ_lip : LipschitzWith L_ρ (bumpMollifier d hε) := by simpa using hL_ρ_hol
  let c_ε : ℝ := (Real.pi * (1 + ε ^ 2))⁻¹ ^ d
  let c_ε1 : ℝ := (Real.pi * (1 + (ε + 1) ^ 2))⁻¹ ^ d
  have hc_ε : 0 < c_ε := by positivity
  have hc_ε1 : 0 < c_ε1 := by positivity
  let τ : (Fin d → ℝ) → ℝ := fun x ↦ η * tailWeight μ₀ x
  have hτ_pos : ∀ x, 0 < τ x := fun x ↦ mul_pos hη (tailWeight_pos μ₀ x)
  let q : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ S.mollifyVec hε x i / τ x
  have hbump_le_w : ∀ z : Fin d → ℝ, bumpMollifier d hε z ≤ ((L_ρ : ℝ) / c_ε) * cauchyProd d z :=
    fun z ↦ by
      by_cases hz : ε ≤ ‖z‖
      · rw [bumpMollifier_eq_zero_of_le hε hz]
        exact mul_nonneg (div_nonneg L_ρ.coe_nonneg hc_ε.le) (cauchyProd_pos d z).le
      · have hge := cauchyProd_ge_of_norm_le d hε.le (not_le.mp hz).le
        have htop : bumpMollifier d hε z ≤ (L_ρ : ℝ) := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (bumpMollifier_nonneg d hε z)] using hM_ρ z
        calc bumpMollifier d hε z ≤ (L_ρ : ℝ) * 1 := by linarith
          _ ≤ (L_ρ : ℝ) * (cauchyProd d z / c_ε) :=
              mul_le_mul_of_nonneg_left ((one_le_div hc_ε).mpr hge) L_ρ.coe_nonneg
          _ = ((L_ρ : ℝ) / c_ε) * cauchyProd d z := by ring
  have hint_w : ∀ x, Integrable (fun y ↦ cauchyProd d (x - y)) μ₀ := fun x ↦
    Integrable.of_bound ((lipschitzWith_cauchyProd d).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (cauchyProd_pos d _)]; exact cauchyProd_le_one d _)
  have hnorm_v_le_W : ∀ x, ‖S.mollifyVec hε x‖ ≤ ((L_ρ : ℝ) / c_ε) * tailWeight μ₀ x := fun x ↦ by
    calc ‖S.mollifyVec hε x‖
        ≤ ∫ y, bumpMollifier d hε (x - y) ∂μ₀ := S.norm_mollifyVec_le_integral hε hμ₀ x
      _ ≤ ∫ y, ((L_ρ : ℝ) / c_ε) * cauchyProd d (x - y) ∂μ₀ :=
          integral_mono
            ((integrable_abs_of_isBoundedLip μ₀ (isBoundedLip_shift_bumpMollifier d hε x)).congr
              (Eventually.of_forall fun y ↦ abs_of_nonneg (bumpMollifier_nonneg d hε _)))
            ((hint_w x).const_mul _) fun y ↦ hbump_le_w (x - y)
      _ = ((L_ρ : ℝ) / c_ε) * ∫ y, cauchyProd d (x - y) ∂μ₀ := integral_const_mul _ _
      _ ≤ ((L_ρ : ℝ) / c_ε) * tailWeight μ₀ x :=
          mul_le_mul_of_nonneg_left
            (by dsimp [tailWeight]; linarith [cauchyProd_pos d x]) (by positivity)
  let M_q : ℝ := (L_ρ : ℝ) / (η * c_ε)
  have hq_norm : ∀ x, ‖q x‖ ≤ M_q := fun x ↦ by
    have hq_eq : ‖q x‖ = ‖S.mollifyVec hε x‖ / τ x := by
      dsimp only [q]
      have hsmul : (fun i ↦ S.mollifyVec hε x i / τ x) = (τ x)⁻¹ • S.mollifyVec hε x := by
        ext i; simp [div_eq_inv_mul]
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hτ_pos x)), inv_mul_eq_div]
    rw [hq_eq, div_le_iff₀ (hτ_pos x)]
    calc ‖S.mollifyVec hε x‖ ≤ ((L_ρ : ℝ) / c_ε) * tailWeight μ₀ x := hnorm_v_le_W x
      _ = M_q * τ x := by
          dsimp only [M_q, τ]; field_simp [hη.ne', hc_ε.ne']
  have hv_sub_le_W : ∀ {x₁ x₂ : Fin d → ℝ}, dist x₁ x₂ ≤ 1 → ∀ i : Fin d,
      |S.mollifyVec hε x₁ i - S.mollifyVec hε x₂ i| ≤
        ((L_ρ : ℝ) / c_ε1) * dist x₁ x₂ * tailWeight μ₀ x₂ := fun {x₁ x₂} hdist i ↦ by
    have hpt : ∀ y : Fin d → ℝ,
        |bumpMollifier d hε (x₁ - y) - bumpMollifier d hε (x₂ - y)| ≤
          ((L_ρ : ℝ) / c_ε1) * dist x₁ x₂ * cauchyProd d (x₂ - y) := fun y ↦ by
      by_cases hy2 : ε + 1 ≤ ‖x₂ - y‖
      · have hy1 : ε ≤ ‖x₁ - y‖ := by
          have htri : ‖x₂ - y‖ ≤ ‖x₁ - y‖ + dist x₁ x₂ := by
            calc ‖x₂ - y‖ = ‖(x₁ - y) + (x₂ - x₁)‖ := by congr 1; abel
              _ ≤ ‖x₁ - y‖ + ‖x₂ - x₁‖ := norm_add_le _ _
              _ = ‖x₁ - y‖ + dist x₁ x₂ := by rw [dist_comm, dist_eq_norm]
          linarith
        rw [bumpMollifier_eq_zero_of_le hε hy1, bumpMollifier_eq_zero_of_le hε (by linarith),
          sub_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (div_nonneg L_ρ.coe_nonneg hc_ε1.le) dist_nonneg)
          (cauchyProd_pos d _).le
      · have hge := cauchyProd_ge_of_norm_le d (by positivity) (not_le.mp hy2).le
        have hlip_pt : |bumpMollifier d hε (x₁ - y) - bumpMollifier d hε (x₂ - y)| ≤
            (L_ρ : ℝ) * dist x₁ x₂ := by
          simpa [Real.dist_eq, dist_sub_right] using hρ_lip.dist_le_mul (x₁ - y) (x₂ - y)
        calc |bumpMollifier d hε (x₁ - y) - bumpMollifier d hε (x₂ - y)|
            ≤ ((L_ρ : ℝ) * dist x₁ x₂) * 1 := by linarith
          _ ≤ ((L_ρ : ℝ) * dist x₁ x₂) * (cauchyProd d (x₂ - y) / c_ε1) :=
              mul_le_mul_of_nonneg_left ((one_le_div hc_ε1).mpr hge) (by positivity)
          _ = ((L_ρ : ℝ) / c_ε1) * dist x₁ x₂ * cauchyProd d (x₂ - y) := by ring
    rw [S.mollifyVec_apply hε x₁ i, S.mollifyVec_apply hε x₂ i,
      ← S.map_sub_left (isBoundedLip_shift_bumpMollifier d hε x₁)
        (isBoundedLip_shift_bumpMollifier d hε x₂) (isLip_coordFun i)]
    let diffShift : MetricForm1 (Fin d → ℝ) :=
      ⟨fun y ↦ bumpMollifier d hε (x₁ - y) - bumpMollifier d hε (x₂ - y),
        (isBoundedLip_shift_bumpMollifier d hε x₁).sub
          (isBoundedLip_shift_bumpMollifier d hε x₂),
        fun y ↦ y i, isLip_coordFun i⟩
    calc |S diffShift| ≤ lipConst (fun y : Fin d → ℝ ↦ y i) *
            ∫ y, |bumpMollifier d hε (x₁ - y) - bumpMollifier d hε (x₂ - y)| ∂μ₀ :=
          hμ₀.2 diffShift
      _ ≤ 1 * ∫ y, ((L_ρ : ℝ) / c_ε1) * dist x₁ x₂ * cauchyProd d (x₂ - y) ∂μ₀ :=
          mul_le_mul (lipConst_coordFun_le i)
            (integral_mono
              (integrable_abs_of_isBoundedLip μ₀
                ((isBoundedLip_shift_bumpMollifier d hε x₁).sub
                  (isBoundedLip_shift_bumpMollifier d hε x₂)))
              ((hint_w x₂).const_mul _) hpt)
            (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one
      _ = ((L_ρ : ℝ) / c_ε1) * dist x₁ x₂ * ∫ y, cauchyProd d (x₂ - y) ∂μ₀ := by
          rw [one_mul, integral_const_mul]
      _ ≤ ((L_ρ : ℝ) / c_ε1) * dist x₁ x₂ * tailWeight μ₀ x₂ :=
          mul_le_mul_of_nonneg_left
            (by dsimp [tailWeight]; linarith [cauchyProd_pos d x₂]) (by positivity)
  let K_q_val : ℝ := (L_ρ : ℝ) / (η * c_ε1) + M_q * ((d : ℝ) * (3 : ℝ) ^ d)
  have hKq_nn : 0 ≤ K_q_val := by
    have : 0 ≤ M_q := by positivity
    positivity
  refine ⟨q, Real.toNNReal K_q_val, lipschitzWith_of_dist_le_one fun x₁ x₂ hdist ↦ ?_,
    fun _ _ ↦ rfl⟩
  rw [Real.coe_toNNReal _ hKq_nn, dist_pi_le_iff (mul_nonneg hKq_nn dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  have h_ident : q x₁ i - q x₂ i =
      (S.mollifyVec hε x₁ i - S.mollifyVec hε x₂ i) / τ x₂ +
        q x₁ i * ((tailWeight μ₀ x₂ - tailWeight μ₀ x₁) / tailWeight μ₀ x₂) := by
    dsimp only [q, τ]
    field_simp [hη.ne', (tailWeight_pos μ₀ x₁).ne', (tailWeight_pos μ₀ x₂).ne']
    ring
  rw [h_ident]
  refine (abs_add_le _ _).trans ?_
  have hterm1 : |(S.mollifyVec hε x₁ i - S.mollifyVec hε x₂ i) / τ x₂| ≤
      ((L_ρ : ℝ) / (η * c_ε1)) * dist x₁ x₂ := by
    rw [abs_div, abs_of_pos (hτ_pos x₂), div_le_iff₀ (hτ_pos x₂)]
    calc |S.mollifyVec hε x₁ i - S.mollifyVec hε x₂ i|
        ≤ ((L_ρ : ℝ) / c_ε1) * dist x₁ x₂ * tailWeight μ₀ x₂ := hv_sub_le_W hdist i
      _ = ((L_ρ : ℝ) / (η * c_ε1)) * dist x₁ x₂ * τ x₂ := by
          dsimp only [τ]; field_simp [hη.ne', hc_ε1.ne']
  have hterm2 : |q x₁ i * ((tailWeight μ₀ x₂ - tailWeight μ₀ x₁) / tailWeight μ₀ x₂)| ≤
      M_q * ((d : ℝ) * (3 : ℝ) ^ d) * dist x₁ x₂ := by
    rw [abs_mul, abs_div (tailWeight μ₀ x₂ - tailWeight μ₀ x₁),
      abs_of_pos (tailWeight_pos μ₀ x₂), abs_sub_comm]
    have hqi : |q x₁ i| ≤ M_q :=
      (Real.norm_eq_abs (q x₁ i) ▸ norm_le_pi_norm (q x₁) i).trans (hq_norm x₁)
    have hMq_nn : 0 ≤ M_q := (abs_nonneg (q x₁ i)).trans hqi
    have hW_div : |tailWeight μ₀ x₁ - tailWeight μ₀ x₂| / tailWeight μ₀ x₂ ≤
        (d : ℝ) * (3 : ℝ) ^ d * dist x₁ x₂ :=
      (div_le_iff₀ (tailWeight_pos μ₀ x₂)).mpr (abs_tailWeight_sub_le μ₀ hdist)
    exact (mul_le_mul hqi hW_div
      (div_nonneg (abs_nonneg _) (tailWeight_pos μ₀ x₂).le) hMq_nn).trans_eq (by ring)
  dsimp only [K_q_val]; linarith

private lemma exists_regularizedVelocity {d : ℕ} (hd : 0 < d)
    (S : MetricCurrent1 (Fin d → ℝ)) {μ₀ : Measure (Fin d → ℝ)}
    (hμ₀ : IsMassDominatingMeasure1 S μ₀) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (ρ : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → (Fin d → ℝ)) (K_u : ℝ≥0),
      (∀ x, 0 ≤ ρ x) ∧
      Continuous ρ ∧
      Integrable ρ volume ∧
      (∀ x, ρ x ≤ ‖S.mollifyVec hε x‖ + η * Real.log (2 * (d : ℝ)) * tailWeight μ₀ x) ∧
      LipschitzWith K_u u ∧
      (∀ x, ‖u x‖ ≤ 1) ∧
      (∀ x i, u x i * ρ x = S.mollifyVec hε x i) := by
  have := hμ₀.1
  obtain ⟨q, K_q, hq_lip, hq_def⟩ := exists_bounded_lipschitz_quotient S hμ₀ hε hη
  let τ : (Fin d → ℝ) → ℝ := fun x ↦ η * tailWeight μ₀ x
  have hτ_pos : ∀ x, 0 < τ x := fun x ↦ mul_pos hη (tailWeight_pos μ₀ x)
  let K_q_val : ℝ := K_q
  have hKq_nn : 0 ≤ K_q_val := K_q.coe_nonneg
  let ρ : (Fin d → ℝ) → ℝ := fun x ↦ τ x * logSumExpSym (q x)
  let u : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ q x i / logSumExpSym (q x)
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ mul_nonneg (hτ_pos x).le (logSumExpSym_pos hd (q x)).le
  have hL_cont : Continuous (logSumExpSym (d := d)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq] using abs_logSumExpSym_sub_le hd a b).continuous
  have hρ_cont : Continuous ρ :=
    (continuous_const.mul (continuous_tailWeight μ₀)).mul (hL_cont.comp hq_lip.continuous)
  have hρ_le : ∀ x, ρ x ≤ ‖S.mollifyVec hε x‖ + η * Real.log (2 * (d : ℝ)) * tailWeight μ₀ x :=
    fun x ↦ by
      have hq_tau : τ x * ‖q x‖ = ‖S.mollifyVec hε x‖ := by
        have hsmul : q x = (τ x)⁻¹ • S.mollifyVec hε x := by
          ext i; simp [hq_def x i, τ, div_eq_inv_mul]
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hτ_pos x)),
          mul_inv_cancel_left₀ (hτ_pos x).ne']
      calc ρ x = τ x * logSumExpSym (q x) := rfl
        _ ≤ τ x * (Real.log (2 * (d : ℝ)) + ‖q x‖) :=
            mul_le_mul_of_nonneg_left (logSumExpSym_le hd (q x)) (hτ_pos x).le
        _ = τ x * ‖q x‖ + η * Real.log (2 * (d : ℝ)) * tailWeight μ₀ x := by dsimp [τ]; ring
        _ = ‖S.mollifyVec hε x‖ + η * Real.log (2 * (d : ℝ)) * tailWeight μ₀ x := by rw [hq_tau]
  have hρ_int : Integrable ρ volume :=
    ((S.integrable_norm_mollifyVec hε).add
      ((integrable_and_integral_tailWeight μ₀).1.const_mul _)).mono'
      hρ_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn x)]; exact hρ_le x)
  have hu_norm : ∀ x, ‖u x‖ ≤ 1 := fun x ↦ by
    have hsmul : u x = (logSumExpSym (q x))⁻¹ • q x := by ext i; simp [u, div_eq_inv_mul]
    rw [hsmul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (logSumExpSym_pos hd (q x))), inv_mul_le_iff₀ (logSumExpSym_pos hd _),
      mul_one]
    exact norm_le_logSumExpSym hd (q x)
  have hu_mul : ∀ x i, u x i * ρ x = S.mollifyVec hε x i := fun x i ↦ by
    have hL_ne : logSumExpSym (q x) ≠ 0 := (logSumExpSym_pos hd (q x)).ne'
    have hτ_ne : τ x ≠ 0 := (hτ_pos x).ne'
    calc u x i * ρ x = (q x i / logSumExpSym (q x)) * (τ x * logSumExpSym (q x)) := rfl
      _ = q x i * τ x := by field_simp [hL_ne]
      _ = S.mollifyVec hε x i := by rw [hq_def x i, div_mul_cancel₀ _ hτ_ne]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K_u : ℝ≥0 := Real.toNNReal ((2 / Real.log 2) * K_q_val)
  have hu_lip : LipschitzWith K_u u := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    have hKu_nn : 0 ≤ (2 / Real.log 2) * K_q_val := by positivity
    rw [Real.coe_toNNReal _ hKu_nn, dist_pi_le_iff (mul_nonneg hKu_nn dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    have hL2_ge : Real.log 2 ≤ logSumExpSym (q x₂) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact (Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * (d : ℝ))).trans
        (logSumExpSym_ge_log_two_mul hd (q x₂))
    have h_ident : u x₁ i - u x₂ i =
        (q x₁ i - q x₂ i) / logSumExpSym (q x₂) +
          u x₁ i * ((logSumExpSym (q x₂) - logSumExpSym (q x₁)) / logSumExpSym (q x₂)) := by
      dsimp only [u]
      field_simp [(logSumExpSym_pos hd (q x₁)).ne', (logSumExpSym_pos hd (q x₂)).ne']
      ring
    rw [h_ident]
    refine (abs_add_le _ _).trans ?_
    have hq_dist : dist (q x₁) (q x₂) ≤ K_q_val * dist x₁ x₂ := hq_lip.dist_le_mul x₁ x₂
    have hq_i : |q x₁ i - q x₂ i| ≤ K_q_val * dist x₁ x₂ :=
      (Real.dist_eq (q x₁ i) (q x₂ i) ▸ dist_le_pi_dist (q x₁) (q x₂) i).trans hq_dist
    have hui : |u x₁ i| ≤ 1 :=
      (Real.norm_eq_abs (u x₁ i) ▸ norm_le_pi_norm (u x₁) i).trans (hu_norm x₁)
    have hL_diff : |logSumExpSym (q x₂) - logSumExpSym (q x₁)| ≤ K_q_val * dist x₁ x₂ := by
      rw [abs_sub_comm]
      exact (abs_logSumExpSym_sub_le hd (q x₁) (q x₂)).trans hq_dist
    have ht1 : |(q x₁ i - q x₂ i) / logSumExpSym (q x₂)| ≤
        (K_q_val * dist x₁ x₂) / Real.log 2 := by
      rw [abs_div, abs_of_pos (logSumExpSym_pos hd (q x₂))]
      exact (div_le_div_of_nonneg_right hq_i (logSumExpSym_pos hd (q x₂)).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hKq_nn dist_nonneg) hlog2_pos hL2_ge)
    have ht2 : |u x₁ i * ((logSumExpSym (q x₂) - logSumExpSym (q x₁)) / logSumExpSym (q x₂))| ≤
        (K_q_val * dist x₁ x₂) / Real.log 2 := by
      rw [abs_mul, abs_div (logSumExpSym (q x₂) - logSumExpSym (q x₁)),
        abs_of_pos (logSumExpSym_pos hd (q x₂))]
      have hdiv : |logSumExpSym (q x₂) - logSumExpSym (q x₁)| / logSumExpSym (q x₂) ≤
          (K_q_val * dist x₁ x₂) / Real.log 2 :=
        (div_le_div_of_nonneg_right hL_diff (logSumExpSym_pos hd (q x₂)).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hKq_nn dist_nonneg) hlog2_pos hL2_ge)
      exact (mul_le_of_le_one_left
        (div_nonneg (abs_nonneg _) (logSumExpSym_pos hd (q x₂)).le) hui).trans hdiv
    calc _ ≤ (K_q_val * dist x₁ x₂) / Real.log 2 + (K_q_val * dist x₁ x₂) / Real.log 2 :=
          add_le_add ht1 ht2
      _ = (2 / Real.log 2) * K_q_val * dist x₁ x₂ := by ring
  exact ⟨ρ, u, K_u, hρ_nn, hρ_cont, hρ_int, hρ_le, hu_lip, hu_norm, hu_mul⟩

/-! ### Distributional continuity equation and flow invariance -/

private lemma isContinuityEquation_const_withDensity {d : ℕ}
    (S : MetricCurrent1 (Fin d → ℝ)) (hS : S.IsBoundaryless) {ε : ℝ} (hε : 0 < ε)
    {ρ : (Fin d → ℝ) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_cont : Continuous ρ)
    (hρ_int : Integrable ρ volume)
    {u : (Fin d → ℝ) → (Fin d → ℝ)} {K_u : ℝ≥0} (hu_lip : LipschitzWith K_u u)
    (hu_norm : ∀ x, ‖u x‖ ≤ 1)
    (hu_mul : ∀ x i, u x i * ρ x = S.mollifyVec hε x i)
    (a b : ℝ) :
    TauCeti.IsContinuityEquation (fun _ ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
      (fun _ ↦ u) a b := by
  let ν : Measure (Fin d → ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hρ_int.hasFiniteIntegral
  have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := hρ_cont.measurable.ennreal_ofReal
  have hρ_top : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ENNReal.ofReal (ρ x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine
    { measurable := measurable_const
      measurable_velocity := (hu_lip.continuous.comp continuous_snd).measurable
      lintegral_measure_univ_lt_top := by
        rcases le_or_gt b a with hba | hab
        · simp [Ioo_eq_empty hba.not_gt]
        · rw [lintegral_const]
          exact ENNReal.mul_lt_top (measure_lt_top ν univ) (by simp)
      lintegral_lintegral_enorm_lt_top := by
        rcases le_or_gt b a with hba | hab
        · simp [Ioo_eq_empty hba.not_gt]
        · have h_inner : ∀ t : ℝ, (∫⁻ x, ‖u x‖ₑ ∂ν) ≤ ν univ := fun _ ↦ by
            calc ∫⁻ x, ‖u x‖ₑ ∂ν ≤ ∫⁻ _ : Fin d → ℝ, (1 : ℝ≥0∞) ∂ν :=
                  lintegral_mono fun x ↦ by
                    rw [← ofReal_norm, ← ENNReal.ofReal_one]
                    exact ENNReal.ofReal_le_ofReal (hu_norm x)
              _ = ν univ := by simp
          refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ h_inner t) ?_
          rw [lintegral_const]
          exact ENNReal.mul_lt_top (measure_lt_top ν univ) (by simp)
      integral_integral_fderiv_eq_zero := fun φ hφ hφc hφs ↦ ?_ }
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty hba.not_gt]
  have hφ_2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_cast)
  have hdf_cd : ContDiff ℝ 1 (fderiv ℝ φ) := ((contDiff_succ_iff_fderiv (n := 1)).mp hφ_2).2.2
  have hdf_cont : Continuous (fderiv ℝ φ) := hdf_cd.continuous
  obtain ⟨M_df, hM_df⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous hdf_cont
  have hspatial_zero : ∀ t : ℝ, ∫ x, fderiv ℝ φ (t, x) ((0 : ℝ), u x) ∂ν = 0 := fun t ↦ by
    let φ_t : (Fin d → ℝ) → ℝ := fun x ↦ φ (t, x)
    have hφ_t_cd : ContDiff ℝ (⊤ : ℕ∞) φ_t :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hφ_t_2 : ContDiff ℝ 2 φ_t := hφ_t_cd.of_le (by norm_cast)
    obtain ⟨R_φ, hR_φ⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : ℝ × (Fin d → ℝ))
    have hφ_t_cs : HasCompactSupport φ_t := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin d → ℝ) R_φ) fun x hx ↦ ?_
      have hmem : (t, x) ∈ tsupport φ := subset_tsupport φ hx
      have hd_tx := Metric.mem_closedBall.mp (hR_φ hmem)
      rw [Metric.mem_closedBall]
      exact (Prod.dist_eq (x := (t, x)) (y := (0, 0)) ▸
        le_max_right (dist t 0) (dist x 0)).trans hd_tx
    have hfderiv_ux : ∀ x, fderiv ℝ φ (t, x) ((0 : ℝ), u x) =
        ∑ i : Fin d, u x i * fderiv ℝ φ_t x (Pi.single i 1) := fun x ↦ by
      have hinr : fderiv ℝ φ (t, x) ((0 : ℝ), u x) = fderiv ℝ φ_t x (u x) := by
        have hd1 : HasFDerivAt (fun y : Fin d → ℝ ↦ (t, y))
            (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) x :=
          (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
        have hd2 : HasFDerivAt φ (fderiv ℝ φ (t, x)) (t, x) :=
          ((hφ_2.of_le one_le_two).differentiable one_ne_zero).differentiableAt.hasFDerivAt
        exact (congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (u x)) (hd2.comp x hd1).fderiv).symm
      rw [hinr, clm_apply_eq_sum_pi_flow]
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_top]
    have hcongr : (fun x : Fin d → ℝ ↦
        (ENNReal.ofReal (ρ x)).toReal • fderiv ℝ φ (t, x) ((0 : ℝ), u x)) =
        fun x ↦ ∑ i : Fin d, fderiv ℝ φ_t x (Pi.single i 1) * S.mollifyVec hε x i := by
      ext x
      rw [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul, hfderiv_ux x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hu_mul x i]; ring
    rw [hcongr]
    obtain ⟨L_v, hLv⟩ := S.exists_lipschitzWith_mollifyVec hε
    have hpart_bl : ∀ i : Fin d, IsBoundedLip (fun y ↦ fderiv ℝ φ_t y (Pi.single i 1)) :=
      fun i ↦ isBoundedLip_partial_of_contDiff_hasCompactSupport hφ_t_2 hφ_t_cs i
    have hpart_cs : ∀ i : Fin d, HasCompactSupport (fun y ↦ fderiv ℝ φ_t y (Pi.single i 1)) :=
      fun i ↦ hφ_t_cs.fderiv_apply ℝ (Pi.single i 1)
    have hint_coord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun x ↦ fderiv ℝ φ_t x (Pi.single i 1) * S.mollifyVec hε x i) volume :=
      fun i _ ↦
        ((hpart_bl i).continuous.mul ((continuous_apply i).comp
          hLv.continuous)).integrable_of_hasCompactSupport (hpart_cs i).mul_right
    rw [integral_finset_sum_flow Finset.univ hint_coord]
    let g_conv : (Fin d → ℝ) → ℝ := convBump d hε φ_t
    have hg_cd : ContDiff ℝ 2 g_conv :=
      contDiff_convBump d hε
        (isBoundedLip_of_contDiff_hasCompactSupport (hφ_t_2.of_le one_le_two) hφ_t_cs).continuous
    have hg_cs : HasCompactSupport g_conv := hasCompactSupport_convBump d hε hφ_t_cs
    have hchain := S.eval_contDiff_eq_sum_coord (isBoundedLip_const 1) hg_cd hg_cs
    have hbdry : S ⟨fun _ ↦ 1, isBoundedLip_const 1, g_conv,
        (isBoundedLip_of_contDiff_hasCompactSupport (hg_cd.of_le one_le_two) hg_cs).isLip⟩ = 0 :=
      hS g_conv (isBoundedLip_of_contDiff_hasCompactSupport (hg_cd.of_le one_le_two) hg_cs)
    rw [hbdry] at hchain
    rw [hchain]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [S.mollifyVec_apply hε _ i]
    rw [S.integral_mul_eval_bumpMollifier_eq hε (hpart_bl i) (hpart_cs i) (isLip_coordFun i)]
    refine congrArg S (MetricForm1.ext (funext fun y ↦ ?_) rfl)
    dsimp only [g_conv]
    rw [one_mul, fderiv_convBump_apply d hε hφ_t_cs (hφ_t_2.of_le one_le_two) y (Pi.single i 1)]
  have hdt_eq : ∀ t : ℝ, ∫ x, fderiv ℝ φ (t, x) ((1 : ℝ), u x) ∂ν =
      ∫ x, fderiv ℝ φ (t, x) ((1 : ℝ), 0) ∂ν := fun t ↦ by
    have hg1_cont : Continuous (fun x ↦ fderiv ℝ φ (t, x) ((1 : ℝ), 0)) :=
      (hdf_cont.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hg2_cont : Continuous (fun x ↦ fderiv ℝ φ (t, x) ((0 : ℝ), u x)) :=
      (hdf_cont.comp (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_const.prodMk hu_lip.continuous)
    have hnorm_10 : ‖((1 : ℝ), (0 : Fin d → ℝ))‖ ≤ 1 := by
      rw [Prod.norm_def]; exact max_le (by simp) (by simp)
    have hg1_int : Integrable (fun x ↦ fderiv ℝ φ (t, x) ((1 : ℝ), 0)) ν :=
      Integrable.of_bound hg1_cont.aestronglyMeasurable M_df (Eventually.of_forall fun x ↦ by
        calc ‖fderiv ℝ φ (t, x) ((1 : ℝ), 0)‖
            ≤ ‖fderiv ℝ φ (t, x)‖ * ‖((1 : ℝ), (0 : Fin d → ℝ))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_df * 1 := mul_le_mul (hM_df (t, x)) hnorm_10 (norm_nonneg _)
              ((norm_nonneg _).trans (hM_df (t, x)))
          _ = M_df := mul_one _)
    have hg2_int : Integrable (fun x ↦ fderiv ℝ φ (t, x) ((0 : ℝ), u x)) ν :=
      Integrable.of_bound hg2_cont.aestronglyMeasurable M_df (Eventually.of_forall fun x ↦ by
        have hnorm_pair : ‖((0 : ℝ), u x)‖ ≤ 1 := by
          rw [Prod.norm_def]; exact max_le (by simp) (hu_norm x)
        calc ‖fderiv ℝ φ (t, x) ((0 : ℝ), u x)‖
            ≤ ‖fderiv ℝ φ (t, x)‖ * ‖((0 : ℝ), u x)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_df * 1 := mul_le_mul (hM_df (t, x)) hnorm_pair (norm_nonneg _)
              ((norm_nonneg _).trans (hM_df (t, x)))
          _ = M_df := mul_one _)
    have hsplit : (fun x ↦ fderiv ℝ φ (t, x) ((1 : ℝ), u x)) =
        fun x ↦ fderiv ℝ φ (t, x) ((1 : ℝ), 0) + fderiv ℝ φ (t, x) ((0 : ℝ), u x) := by
      ext x
      have hp : ((1 : ℝ), u x) = ((1 : ℝ), (0 : Fin d → ℝ)) + ((0 : ℝ), u x) := by simp
      rw [hp, ContinuousLinearMap.map_add]
    rw [hsplit, integral_add hg1_int hg2_int, hspatial_zero t, add_zero]
  change ∫ t in Ioo a b, (∫ x, fderiv ℝ φ (t, x) ((1 : ℝ), u x) ∂ν) = 0
  simp_rw [hdt_eq]
  let μ_t : Measure ℝ := volume.restrict (Ioo a b)
  have : IsFiniteMeasure μ_t := ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have hnorm_10 : ‖((1 : ℝ), (0 : Fin d → ℝ))‖ ≤ 1 := by
    rw [Prod.norm_def]; exact max_le (by simp) (by simp)
  have hH_cont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ φ p ((1 : ℝ), 0)) :=
    hdf_cont.clm_apply continuous_const
  have hH_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ φ p ((1 : ℝ), 0)) (μ_t.prod ν) :=
    Integrable.of_bound hH_cont.aestronglyMeasurable M_df (Eventually.of_forall fun p ↦ by
      calc ‖fderiv ℝ φ p ((1 : ℝ), 0)‖
          ≤ ‖fderiv ℝ φ p‖ * ‖((1 : ℝ), (0 : Fin d → ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_df * 1 := mul_le_mul (hM_df p) hnorm_10 (norm_nonneg _)
            ((norm_nonneg _).trans (hM_df p))
        _ = M_df := mul_one _)
  change ∫ t, (∫ x, fderiv ℝ φ (t, x) ((1 : ℝ), 0) ∂ν) ∂μ_t = 0
  rw [integral_integral_swap hH_int]
  have htime_zero : ∀ x : Fin d → ℝ, ∫ t, fderiv ℝ φ (t, x) ((1 : ℝ), 0) ∂μ_t = 0 := fun x ↦ by
    dsimp only [μ_t]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hderiv_t : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s ↦ φ (s, x)) (fderiv ℝ φ (t, x) ((1 : ℝ), 0)) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Fin d → ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hd2 : HasFDerivAt φ (fderiv ℝ φ (t, x)) (t, x) :=
        ((hφ_2.of_le one_le_two).differentiable one_ne_zero).differentiableAt.hasFDerivAt
      exact hd2.comp_hasDerivAt t hd1
    have hcont_s : Continuous (fun s : ℝ ↦ fderiv ℝ φ (s, x) ((1 : ℝ), 0)) :=
      hH_cont.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t (hcont_s.intervalIntegrable a b)]
    have hφb : φ (b, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφs hmem).1.2.ne rfl
    have hφa : φ (a, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφs hmem).1.1.ne' rfl
    rw [hφb, hφa, sub_self]
  simp_rw [htime_zero, integral_zero]

/-- **Solenoidal ODE flow approximation for boundaryless $1$-currents on `Fin d → ℝ`**:
constructs a flow-invariant finite Borel measure $\nu$ and an autonomous $1$-Lipschitz flow $\Psi$
approximating $S$ in normalized Riemann-Stieltjes pairing up to $O(\varepsilon)$, while dominating
marginals up to $O(\varepsilon + \eta \log(2d))$. -/
theorem MetricCurrent1.exists_mollifiedFlowApprox {d : ℕ} (hd : 0 < d)
    (S : MetricCurrent1 (Fin d → ℝ)) (hS : S.IsBoundaryless)
    {μ₀ : Measure (Fin d → ℝ)} (hμ₀ : IsMassDominatingMeasure1 S μ₀)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (ν : Measure (Fin d → ℝ)) (Ψ : (Fin d → ℝ) → ℝ → (Fin d → ℝ)),
      IsFiniteMeasure ν ∧
      Continuous (fun p : (Fin d → ℝ) × ℝ ↦ Ψ p.1 p.2) ∧
      (∀ x, Ψ x 0 = x) ∧
      (∀ x t s, Ψ x (t + s) = Ψ (Ψ x t) s) ∧
      (∀ x t₁ t₂, dist (Ψ x t₁) (Ψ x t₂) ≤ |t₁ - t₂|) ∧
      (∀ t : ℝ, Measure.map (fun x ↦ Ψ x t) ν = ν) ∧
      ν.real univ ≤ S.totalMass + η * Real.log (2 * (d : ℝ)) * (μ₀.real univ + 1) ∧
      (∀ (μ : Measure (Fin d → ℝ)), IsMassDominatingMeasure1 S μ →
        ∀ (ψ : (Fin d → ℝ) → ℝ), IsBoundedLip ψ → (∀ x, 0 ≤ ψ x) →
          ∫ x, ψ x ∂ν ≤ ∫ y, ψ y ∂μ + ε * lipConst ψ * μ.real univ +
            η * Real.log (2 * (d : ℝ)) * supNorm ψ * (μ₀.real univ + 1)) ∧
      (∀ (F g : (Fin d → ℝ) → ℝ) (hF : IsBoundedLip F)
        (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (l : ℝ),
        0 < l →
        |(1 / l) * (∫ x, riemannStieltjesIntegral (fun t ↦ F (Ψ x t))
            (fun t ↦ g (Ψ x t)) 0 l ∂ν) -
          S ⟨F, hF, g, (isBoundedLip_of_contDiff_hasCompactSupport
            (hg.of_le one_le_two) hgc).isLip⟩| ≤
          ε * (∑ i : Fin d, lipConst (fun y ↦ F y * fderiv ℝ g y (Pi.single i 1))) *
            μ₀.real univ) := by
  have := hμ₀.1
  obtain ⟨ρ, u, K_u, hρ_nn, hρ_cont, hρ_int, hρ_le, hu_lip, hu_norm, hu_mul⟩ :=
    exists_regularizedVelocity hd S hμ₀ hε hη
  let ν : Measure (Fin d → ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hρ_int.hasFiniteIntegral
  have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := hρ_cont.measurable.ennreal_ofReal
  have hρ_top : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ENNReal.ofReal (ρ x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  let Ψ : (Fin d → ℝ) → ℝ → (Fin d → ℝ) := fun x t ↦ ODE.globalSolution u hu_lip x t
  have hΨ_cont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ Ψ p.1 p.2) :=
    (ODE.continuous_globalSolution u hu_lip).comp continuous_swap
  have hΨ_zero : ∀ x, Ψ x 0 = x := ODE.globalSolution_zero u hu_lip
  have hΨ_add : ∀ x t s, Ψ x (t + s) = Ψ (Ψ x t) s := ODE.globalSolution_add u hu_lip
  have hΨ_lip : ∀ x t₁ t₂, dist (Ψ x t₁) (Ψ x t₂) ≤ |t₁ - t₂| := fun x t₁ t₂ ↦ by
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Ψ x) (C := 1) (s := univ)
      (fun t _ ↦ (ODE.hasDerivAt_globalSolution u hu_lip x t).hasDerivWithinAt)
      (fun t _ ↦ hu_norm (Ψ x t)) convex_univ (mem_univ t₂) (mem_univ t₁)
    simpa [dist_eq_norm, Real.norm_eq_abs] using hbd
  have hν_inv_nonneg : ∀ {t : ℝ}, 0 ≤ t → Measure.map (fun x ↦ Ψ x t) ν = ν := fun {t} ht ↦ by
    let Φ : ℝ → ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun s r x ↦ Ψ x (r - s)
    let ν_fm : ℝ → FiniteMeasure (Fin d → ℝ) := fun _ ↦ ⟨ν, hν_fin⟩
    have hc := isContinuityEquation_const_withDensity S hS hε hρ_nn hρ_cont hρ_int hu_lip hu_norm
      hu_mul 0 (t + 1)
    have heq := eq_map_flow_of_isContinuityEquation
      (v := fun _ ↦ u) (hu_lip.continuous.comp continuous_snd) (fun _ ↦ hu_lip)
      (Φ := Φ) (fun s x ↦ by simp [Φ, hΨ_zero])
      (fun s x τ ↦ by
        have hd_sub : HasDerivAt (fun r : ℝ ↦ r - s) 1 τ := by
          simpa using (hasDerivAt_id τ).sub_const s
        have hd_comp := (ODE.hasDerivAt_globalSolution u hu_lip x (τ - s)).scomp τ hd_sub
        rw [one_smul] at hd_comp
        exact hd_comp)
      (ν := ν_fm) hc continuousOn_const (t := t) ⟨ht, by linarith⟩
    simpa [ν_fm, Φ] using heq.symm
  have hν_inv : ∀ t : ℝ, Measure.map (fun x ↦ Ψ x t) ν = ν := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact hν_inv_nonneg ht
    · have h_neg := hν_inv_nonneg (neg_nonneg.mpr ht)
      have hmeas_t : Measurable (fun x ↦ Ψ x t) :=
        (hΨ_cont.comp (continuous_id.prodMk continuous_const)).measurable
      have hmeas_nt : Measurable (fun x ↦ Ψ x (-t)) :=
        (hΨ_cont.comp (continuous_id.prodMk continuous_const)).measurable
      calc Measure.map (fun x ↦ Ψ x t) ν
          = Measure.map (fun x ↦ Ψ x t) (Measure.map (fun x ↦ Ψ x (-t)) ν) := by rw [h_neg]
        _ = Measure.map ((fun x ↦ Ψ x t) ∘ (fun x ↦ Ψ x (-t))) ν :=
            Measure.map_map hmeas_t hmeas_nt
        _ = Measure.map id ν := by
            congr 1; ext x i
            simp only [Function.comp_apply, ← hΨ_add x (-t) t, neg_add_cancel, hΨ_zero, id_eq]
        _ = ν := Measure.map_id
  have hW_int := integrable_and_integral_tailWeight μ₀
  have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ)) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.log_nonneg (by linarith)
  have hν_mass : ν.real univ ≤ S.totalMass + η * Real.log (2 * (d : ℝ)) * (μ₀.real univ + 1) := by
    have h_univ : ν.real univ = ∫ x, ρ x := by
      rw [withDensity_real_apply_eq_integral hρ_meas.aemeasurable.restrict
        (Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top) MeasurableSet.univ.nullMeasurableSet,
        Measure.restrict_univ]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ ENNReal.toReal_ofReal (hρ_nn x))
    rw [h_univ]
    calc ∫ x, ρ x
        ≤ ∫ x, (‖S.mollifyVec hε x‖ + η * Real.log (2 * (d : ℝ)) * tailWeight μ₀ x) :=
          integral_mono hρ_int ((S.integrable_norm_mollifyVec hε).add (hW_int.1.const_mul _)) hρ_le
      _ = (∫ x, ‖S.mollifyVec hε x‖) + η * Real.log (2 * (d : ℝ)) * ∫ x, tailWeight μ₀ x := by
          rw [integral_add (S.integrable_norm_mollifyVec hε) (hW_int.1.const_mul _),
            integral_const_mul]
      _ ≤ S.totalMass + η * Real.log (2 * (d : ℝ)) * (μ₀.real univ + 1) := by
          rw [hW_int.2]; exact add_le_add (S.integral_norm_mollifyVec_le_totalMass hε) le_rfl
  refine ⟨ν, Ψ, hν_fin, hΨ_cont, hΨ_zero, hΨ_add, hΨ_lip, hν_inv, hν_mass, ?_, ?_⟩
  · intro μ hμ ψ hψ hψ_nn
    have := hμ.1
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_top]
    have hcongr_ψ : (fun x : Fin d → ℝ ↦ (ENNReal.ofReal (ρ x)).toReal • ψ x) =
        fun x ↦ ρ x * ψ x := by
      ext x; rw [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul]
    rw [hcongr_ψ]
    have hρψ_int : Integrable (fun x ↦ ρ x * ψ x) volume :=
      (hρ_int.mul_const (supNorm ψ)).mono' (hρ_cont.mul hψ.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn x), abs_of_nonneg (hψ_nn x)]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hψ.abs_le_supNorm x)) (hρ_nn x))
    have hvψ_int : Integrable (fun x ↦ ‖S.mollifyVec hε x‖ * ψ x) volume :=
      ((S.integrable_norm_mollifyVec hε).mul_const (supNorm ψ)).mono'
        ((S.exists_lipschitzWith_mollifyVec hε).choose_spec.continuous.norm.mul
          hψ.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_of_nonneg (hψ_nn x)]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hψ.abs_le_supNorm x))
            (norm_nonneg _))
    have hWψ_int : Integrable
        (fun x ↦ η * Real.log (2 * (d : ℝ)) * supNorm ψ * tailWeight μ₀ x) volume :=
      hW_int.1.const_mul _
    have hstep1 : ∫ x, ρ x * ψ x ≤
        (∫ x, ‖S.mollifyVec hε x‖ * ψ x) +
          η * Real.log (2 * (d : ℝ)) * supNorm ψ * (μ₀.real univ + 1) := by
      calc ∫ x, ρ x * ψ x
          ≤ ∫ x, (‖S.mollifyVec hε x‖ * ψ x +
              η * Real.log (2 * (d : ℝ)) * supNorm ψ * tailWeight μ₀ x) := by
            refine integral_mono hρψ_int (hvψ_int.add hWψ_int) fun x ↦ ?_
            dsimp only
            have hψ_le : ψ x ≤ supNorm ψ := (le_abs_self _).trans (hψ.abs_le_supNorm x)
            calc ρ x * ψ x
                ≤ (‖S.mollifyVec hε x‖ + η * Real.log (2 * (d : ℝ)) * tailWeight μ₀ x) * ψ x :=
                  mul_le_mul_of_nonneg_right (hρ_le x) (hψ_nn x)
              _ = ‖S.mollifyVec hε x‖ * ψ x +
                    (η * Real.log (2 * (d : ℝ)) * tailWeight μ₀ x) * ψ x := by ring
              _ ≤ ‖S.mollifyVec hε x‖ * ψ x +
                    (η * Real.log (2 * (d : ℝ)) * tailWeight μ₀ x) * supNorm ψ :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left hψ_le
                    (mul_nonneg (mul_nonneg hη.le hlog_nn) (tailWeight_pos μ₀ x).le))
              _ = ‖S.mollifyVec hε x‖ * ψ x +
                    η * Real.log (2 * (d : ℝ)) * supNorm ψ * tailWeight μ₀ x := by ring
        _ = (∫ x, ‖S.mollifyVec hε x‖ * ψ x) +
              η * Real.log (2 * (d : ℝ)) * supNorm ψ * (μ₀.real univ + 1) := by
            rw [integral_add hvψ_int hWψ_int, integral_const_mul, hW_int.2]
    have hmeas_prod : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (ψ p.1 * bumpMollifier d hε (p.1 - p.2))) :=
      ((hψ.continuous.comp continuous_fst).mul ((continuous_bumpMollifier d hε).comp
        (continuous_fst.sub continuous_snd))).measurable.ennreal_ofReal
    have hlint_swap : (∫⁻ x, ENNReal.ofReal ((∫ y, bumpMollifier d hε (x - y) ∂μ) * ψ x) ∂volume) =
        ∫⁻ y, ENNReal.ofReal (convBump d hε ψ y) ∂μ := by
      calc ∫⁻ x, ENNReal.ofReal ((∫ y, bumpMollifier d hε (x - y) ∂μ) * ψ x) ∂volume
          = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (ψ x * bumpMollifier d hε (x - y)) ∂μ) ∂volume := by
            refine lintegral_congr fun x ↦ ?_
            have hint_xy : Integrable (fun y ↦ ψ x * bumpMollifier d hε (x - y)) μ :=
              ((integrable_abs_of_isBoundedLip μ
                (isBoundedLip_shift_bumpMollifier d hε x)).congr
                (Eventually.of_forall fun y ↦
                  abs_of_nonneg (bumpMollifier_nonneg d hε _))).const_mul (ψ x)
            rw [mul_comm, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint_xy
              (Eventually.of_forall fun y ↦ mul_nonneg (hψ_nn x) (bumpMollifier_nonneg d hε _))]
        _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (ψ x * bumpMollifier d hε (x - y)) ∂volume) ∂μ :=
            lintegral_lintegral_swap hmeas_prod.aemeasurable
        _ = ∫⁻ y, ENNReal.ofReal (convBump d hε ψ y) ∂μ := by
            refine lintegral_congr fun y ↦ ?_
            have hint_yx : Integrable (fun x ↦ ψ x * bumpMollifier d hε (x - y)) volume := by
              refine (((integrable_bumpMollifier d hε).comp_sub_right y).const_mul
                (supNorm ψ)).mono'
                (hψ.continuous.mul ((continuous_bumpMollifier d hε).comp
                  (continuous_id.sub continuous_const))).aestronglyMeasurable
                (Eventually.of_forall fun x ↦ ?_)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn x),
                abs_of_nonneg (bumpMollifier_nonneg d hε _)]
              exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hψ.abs_le_supNorm x))
                (bumpMollifier_nonneg d hε _)
            rw [← ofReal_integral_eq_lintegral_ofReal hint_yx
              (Eventually.of_forall fun x ↦ mul_nonneg (hψ_nn x) (bumpMollifier_nonneg d hε _)),
              ← convBump_eq_integral_sub d hε ψ y]
    have hstep2 : ∫ x, ‖S.mollifyVec hε x‖ * ψ x ≤
        ∫ y, ψ y ∂μ + ε * lipConst ψ * μ.real univ := by
      have hconv_bl := (isBoundedLip_convBump d hε hψ).1
      have hconv_int : Integrable (convBump d hε ψ) μ :=
        Integrable.of_bound hconv_bl.continuous.aestronglyMeasurable (supNorm (convBump d hε ψ))
          (Eventually.of_forall fun y ↦ hconv_bl.abs_le_supNorm y)
      have hψ_int : Integrable ψ μ :=
        Integrable.of_bound hψ.continuous.aestronglyMeasurable (supNorm ψ)
          (Eventually.of_forall fun y ↦ hψ.abs_le_supNorm y)
      have hlint_le : ENNReal.ofReal (∫ x, ‖S.mollifyVec hε x‖ * ψ x) ≤
          ENNReal.ofReal (∫ y, convBump d hε ψ y ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hvψ_int
          (Eventually.of_forall fun x ↦ mul_nonneg (norm_nonneg _) (hψ_nn x)),
          ofReal_integral_eq_lintegral_ofReal hconv_int
            (Eventually.of_forall fun y ↦ convBump_nonneg d hε hψ_nn y),
          ← hlint_swap]
        exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (S.norm_mollifyVec_le_integral hε hμ x) (hψ_nn x))
      have hreal_le : ∫ x, ‖S.mollifyVec hε x‖ * ψ x ≤ ∫ y, convBump d hε ψ y ∂μ := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
        rwa [ENNReal.toReal_ofReal
          (integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (hψ_nn x)),
          ENNReal.toReal_ofReal (integral_nonneg fun y ↦ convBump_nonneg d hε hψ_nn y)] at h
      refine hreal_le.trans ?_
      calc ∫ y, convBump d hε ψ y ∂μ
          ≤ ∫ y, (ψ y + lipConst ψ * ε) ∂μ :=
            integral_mono hconv_int (hψ_int.add (integrable_const _)) fun y ↦ by
              dsimp only; linarith [(le_abs_self _).trans (abs_convBump_sub_le d hε hψ y)]
        _ = ∫ y, ψ y ∂μ + ε * lipConst ψ * μ.real univ := by
            rw [integral_add hψ_int (integrable_const _), integral_const, smul_eq_mul]; ring
    linarith
  · intro F g hF hg hgc l hl
    have hdg_cd : ContDiff ℝ 1 (fderiv ℝ g) := ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2
    have hdg_cont : Continuous (fderiv ℝ g) := hdg_cd.continuous
    obtain ⟨M_dg, hM_dg⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous hdg_cont
    have hM_dg_nn : 0 ≤ M_dg := (norm_nonneg (fderiv ℝ g 0)).trans (hM_dg 0)
    let G_g : (Fin d → ℝ) → ℝ := fun y ↦ fderiv ℝ g y (u y)
    have hG_cont : Continuous G_g := hdg_cont.clm_apply hu_lip.continuous
    have hG_bdd : ∀ y, |G_g y| ≤ M_dg := fun y ↦ by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ g y (u y)‖ ≤ ‖fderiv ℝ g y‖ * ‖u y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_dg * 1 := mul_le_mul (hM_dg y) (hu_norm y) (norm_nonneg _) hM_dg_nn
        _ = M_dg := mul_one _
    have hrs_eq : ∀ x : Fin d → ℝ,
        riemannStieltjesIntegral (fun t ↦ F (Ψ x t)) (fun t ↦ g (Ψ x t)) 0 l =
          ∫ t in Icc 0 l, F (Ψ x t) * G_g (Ψ x t) := fun x ↦ by
      refine riemannStieltjesIntegral_eq_integral_mul_deriv hl.le
        (L_F := lipConst F) (K := M_dg)
        (fun t₁ _ t₂ _ ↦ (abs_sub_le_lipConst_mul_dist hF.isLip _ _).trans
          (mul_le_mul_of_nonneg_left (hΨ_lip x t₁ t₂) (lipConst_nonneg F)))
        (fun t _ ↦ (((hg.of_le one_le_two).differentiable
          one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt
          t (ODE.hasDerivAt_globalSolution u hu_lip x t))
        ((hG_cont.comp (hΨ_cont.comp (continuous_const.prodMk continuous_id))).continuousOn)
        (fun t _ ↦ hG_bdd (Ψ x t))
    simp_rw [hrs_eq]
    let μ_l : Measure ℝ := volume.restrict (Icc 0 l)
    have : IsFiniteMeasure μ_l := ⟨by rw [Measure.restrict_apply_univ]; simp⟩
    have hprod_cont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ F (Ψ p.1 p.2) * G_g (Ψ p.1 p.2)) :=
      (hF.continuous.comp hΨ_cont).mul (hG_cont.comp hΨ_cont)
    have hprod_int : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ F (Ψ p.1 p.2) * G_g (Ψ p.1 p.2))
        (ν.prod μ_l) :=
      Integrable.of_bound hprod_cont.aestronglyMeasurable (supNorm F * M_dg)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hF.abs_le_supNorm _) (hG_bdd _) (abs_nonneg _) (supNorm_nonneg F))
    have havg_eq : (1 / l) * (∫ x, (∫ t in Icc 0 l, F (Ψ x t) * G_g (Ψ x t)) ∂ν) =
        ∫ y, F y * G_g y ∂ν := by
      change (1 / l) * (∫ x, (∫ t, F (Ψ x t) * G_g (Ψ x t) ∂μ_l) ∂ν) = _
      rw [integral_integral_swap hprod_int]
      have h_t_const : ∀ t : ℝ, ∫ x, F (Ψ x t) * G_g (Ψ x t) ∂ν = ∫ y, F y * G_g y ∂ν :=
        fun t ↦ by
          have hmeas_t : Measurable (fun x ↦ Ψ x t) :=
            (hΨ_cont.comp (continuous_id.prodMk continuous_const)).measurable
          have h_map := integral_map hmeas_t.aemeasurable
            (hF.continuous.mul hG_cont).aestronglyMeasurable (μ := ν)
          rw [hν_inv t] at h_map
          exact h_map.symm
      simp_rw [h_t_const]
      dsimp only [μ_l]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hl.le]
      field_simp [hl.ne']
    rw [havg_eq]
    have hpart_bl : ∀ i : Fin d, IsBoundedLip (fun y ↦ F y * fderiv ℝ g y (Pi.single i 1)) :=
      fun i ↦ hF.mul (isBoundedLip_partial_of_contDiff_hasCompactSupport hg hgc i)
    have hpart_cs : ∀ i : Fin d,
        HasCompactSupport (fun y ↦ F y * fderiv ℝ g y (Pi.single i 1)) := fun i ↦
      (hgc.fderiv_apply ℝ (Pi.single i 1)).mul_left
    have hFG_coord : ∫ y, F y * G_g y ∂ν =
        ∑ i : Fin d, S ⟨convBump d hε (fun y ↦ F y * fderiv ℝ g y (Pi.single i 1)),
          (isBoundedLip_convBump d hε (hpart_bl i)).1,
          fun y ↦ y i, isLip_coordFun i⟩ := by
      rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_top]
      have hcongr : (fun y : Fin d → ℝ ↦ (ENNReal.ofReal (ρ y)).toReal • (F y * G_g y)) =
          fun y ↦ ∑ i : Fin d, (F y * fderiv ℝ g y (Pi.single i 1)) * S.mollifyVec hε y i := by
        ext y
        rw [ENNReal.toReal_ofReal (hρ_nn y), smul_eq_mul]
        dsimp only [G_g]
        rw [clm_apply_eq_sum_pi_flow, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hu_mul y i]; ring
      rw [hcongr]
      obtain ⟨L_v, hLv⟩ := S.exists_lipschitzWith_mollifyVec hε
      have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun y ↦ (F y * fderiv ℝ g y (Pi.single i 1)) * S.mollifyVec hε y i)
            volume := fun i _ ↦
        ((hpart_bl i).continuous.mul ((continuous_apply i).comp
          hLv.continuous)).integrable_of_hasCompactSupport (hpart_cs i).mul_right
      rw [integral_finset_sum_flow Finset.univ hint_i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [S.mollifyVec_apply hε _ i]
      exact S.integral_mul_eval_bumpMollifier_eq hε (hpart_bl i) (hpart_cs i) (isLip_coordFun i)
    rw [hFG_coord, S.eval_contDiff_eq_sum_coord hF hg hgc, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d, _
        ≤ ∑ i : Fin d,
            lipConst (fun y ↦ F y * fderiv ℝ g y (Pi.single i 1)) * ε * μ₀.real univ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← S.map_sub_left (isBoundedLip_convBump d hε (hpart_bl i)).1
            (hpart_bl i) (isLip_coordFun i)]
          calc |S _|
              ≤ lipConst (fun y : Fin d → ℝ ↦ y i) *
                  ∫ y, |convBump d hε (fun z ↦ F z * fderiv ℝ g z (Pi.single i 1)) y -
                    F y * fderiv ℝ g y (Pi.single i 1)| ∂μ₀ := hμ₀.2 _
            _ ≤ 1 * ∫ _ : Fin d → ℝ,
                  lipConst (fun z ↦ F z * fderiv ℝ g z (Pi.single i 1)) * ε ∂μ₀ :=
                mul_le_mul (lipConst_coordFun_le i)
                  (integral_mono
                    (integrable_abs_of_isBoundedLip μ₀
                      ((isBoundedLip_convBump d hε (hpart_bl i)).1.sub (hpart_bl i)))
                    (integrable_const _) fun y ↦ abs_convBump_sub_le d hε (hpart_bl i) y)
                  (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one
            _ = lipConst (fun y ↦ F y * fderiv ℝ g y (Pi.single i 1)) * ε * μ₀.real univ := by
                rw [one_mul, integral_const, smul_eq_mul]; ring
      _ = ε * (∑ i : Fin d, lipConst (fun y ↦ F y * fderiv ℝ g y (Pi.single i 1))) *
            μ₀.real univ := by
          simp_rw [mul_comm (lipConst _) ε, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

end

end PaperLib.MeasureTheory
