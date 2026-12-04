module

public import PaperLib.Algebra.HyperbolicPolynomial.GardingCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Gårding's Hyperbolicity Theorem, Cone Convexity, and Lineality Subspaces

This module gives a complete proof (under standard Lean axioms) of Gårding's hyperbolicity and
cone-convexity theorem
for homogeneous hyperbolic polynomials, establishes the equivalence with multivariate
right-half-plane stability (`MvPolynomial.IsHStable`) and strong H-stability from standard-basis
nonvanishing, and develops the lineality subspace (`MvPolynomial.hyperbolicNullSubspace`) together
with its cone-intersection, translation-invariance, orthogonal-projection, and repeated-root
characterizations.

## Main declarations

- `MvPolynomial.IsHyperbolicIn.of_mem_hyperbolicPosCone`,
  `MvPolynomial.IsHyperbolicIn.hyperbolicPosCone_eq`,
  `MvPolynomial.IsHyperbolicIn.hyperbolicNonnegCone_eq`,
  `MvPolynomial.IsHyperbolicIn.convex_hyperbolicPosCone`,
  `MvPolynomial.IsHyperbolicIn.convex_hyperbolicNonnegCone`: Gårding's hyperbolicity and cone
  convexity theorem.
- `MvPolynomial.IsHomogeneous.isHStable_iff_isHyperbolicIn_one`,
  `MvPolynomial.IsHomogeneous.isStronglyHStable_of_isHStable_of_eval_single_ne_zero`: bridge
  between H-stability and Gårding hyperbolicity.
- `MvPolynomial.hyperbolicNullSubspace`,
  `MvPolynomial.mem_hyperbolicNullSubspace_iff_eval_real_add`,
  `MvPolynomial.IsHyperbolicIn.coe_hyperbolicNullSubspace_eq_inter_cones`,
  `MvPolynomial.eval_orthComplProj_hyperbolicNullSubspace`,
  `MvPolynomial.IsHyperbolicIn.sub_smul_mem_hyperbolicNullSubspace_of_eq_pow`: lineality space,
  translation invariance, cone-intersection characterization, orthogonal projection invariance, and
  repeated-root null vectors.
-/

public section
open scoped Pointwise

noncomputable section

open Filter Finset Metric Set Topology

namespace MvPolynomial

private lemma eval_map_ofReal {ι : Type*} (q : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval (fun i ↦ (x i : ℂ)) (q.map (algebraMap ℝ ℂ)) = (eval x q : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X f₁ i ih₁ => simp [ih₁]

private lemma eval_conj_map_real {ι : Type*} (q : MvPolynomial ι ℝ) (z : ι → ℂ) :
    eval (fun i ↦ starRingEnd ℂ (z i)) (q.map (algebraMap ℝ ℂ)) =
      starRingEnd ℂ (eval z (q.map (algebraMap ℝ ℂ))) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X f₁ i ih₁ => simp [ih₁]

/-! ### 3. Proof (under standard Lean axioms) of Gårding's hyperbolicity and cone-convexity theorem
-/

private lemma multiset_norm_prod_complex (m : Multiset ℂ) : ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_le_prod_real {α : Type*} (m : Multiset α) (f g : α → ℝ)
    (hf : ∀ a ∈ m, 0 ≤ f a) (hfg : ∀ a ∈ m, f a ≤ g a) :
    (m.map f).prod ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha0 := hf a (Multiset.mem_cons_self a s)
    have hag := hfg a (Multiset.mem_cons_self a s)
    have hs0 : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun v hv ↦ by
      rcases Multiset.mem_map.mp hv with ⟨b, hb, rfl⟩
      exact hf b (Multiset.mem_cons_of_mem hb)
    exact mul_le_mul hag
      (ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))
        (fun b hb ↦ hfg b (Multiset.mem_cons_of_mem hb))) hs0 (ha0.trans hag)

private lemma exists_root_upper_half_near_homotopy {n : ℕ} {c : ℝ} (hc : 0 < c)
    {Q : Polynomial ℂ} (hQ_deg : Q.natDegree = n) (hQ_lc : Q.leadingCoeff = (c : ℂ))
    {w₁ : ℂ} (hw₁ : 0 < w₁.im) (hsmall : ‖Q.eval w₁‖ < c * (w₁.im / 2) ^ n) :
    ∃ α : ℂ, 0 < α.im ∧ Q.eval α = 0 := by
  have hspl : Q.Splits := IsAlgClosed.splits Q
  have hQ0 : Q ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.leadingCoeff_zero] at hQ_lc
    exact Complex.ofReal_ne_zero.mpr hc.ne' hQ_lc.symm
  have hcard : Q.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hQ_deg]
  have hprod_norm : ‖Q.eval w₁‖ = c * (Q.roots.map fun α ↦ ‖w₁ - α‖).prod := by
    conv_lhs => rw [hspl.eq_prod_roots]
    rw [hQ_lc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, multiset_norm_prod_complex,
      Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun _ _ ↦ by simp [Function.comp_def]
  by_contra hno
  push Not at hno
  have hge_each : ∀ α ∈ Q.roots, w₁.im / 2 ≤ ‖w₁ - α‖ := fun α hα ↦ by
    have hα_root : Q.eval α = 0 := (Polynomial.mem_roots hQ0).mp hα
    have hα_im : α.im ≤ 0 := by
      by_contra hpos; exact hno α (not_le.mp hpos) hα_root
    have h1 : |(w₁ - α).im| ≤ ‖w₁ - α‖ := Complex.abs_im_le_norm (w₁ - α)
    have h2 : (w₁ - α).im = w₁.im - α.im := Complex.sub_im w₁ α
    linarith [le_abs_self (w₁ - α).im]
  have hprod_ge : (w₁.im / 2) ^ n ≤ (Q.roots.map fun α ↦ ‖w₁ - α‖).prod := by
    calc (w₁.im / 2) ^ n
        = (Q.roots.map fun _ ↦ w₁.im / 2).prod := by simp [hcard]
      _ ≤ (Q.roots.map fun α ↦ ‖w₁ - α‖).prod :=
          multiset_prod_le_prod_real Q.roots _ _ (fun _ _ ↦ by positivity) hge_each
  have hge : c * (w₁.im / 2) ^ n ≤ ‖Q.eval w₁‖ := by
    rw [hprod_norm]; exact mul_le_mul_of_nonneg_left hprod_ge hc.le
  linarith

private lemma continuous_eval_mvpoly_complex {ι : Type*} (f : MvPolynomial ι ℂ) :
    Continuous fun z : ι → ℂ ↦ eval z f := by
  classical
  rw [funext fun z ↦ eval_eq z f]
  exact continuous_finsetSum _ fun s _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow _)

private lemma garding_compact_tube_bound {ι : Type*} {qC : MvPolynomial ι ℂ} {n : ℕ}
    {e d : ι → ℝ} (hqC_hom : qC.IsHomogeneous n) (hqd_ne : eval (fun i ↦ (d i : ℂ)) qC ≠ 0)
    (hre_nn_ne : ∀ {ζ : ℂ}, 0 ≤ ζ.re → eval (fun i ↦ ζ * (d i : ℂ) + (e i : ℂ)) qC ≠ 0)
    (x : ι → ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ∀ w : ℂ, 0 ≤ w.im →
      eval (fun i ↦ w * (d i : ℂ) + (x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ)) qC ≠ 0 := by
  let K : Set (ℂ × ℝ) := {u | 0 ≤ u.1.re ∧ 0 ≤ u.2 ∧ ‖u.1‖ + u.2 = 1}
  have hK_sub : K ⊆ Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hu.2.1, hu.2.2],
     hu.2.1, by linarith [norm_nonneg u.1, hu.2.2]⟩
  have hK_closed : IsClosed K := by
    have hKeq : K = {u : ℂ × ℝ | 0 ≤ u.1.re} ∩
        ({u : ℂ × ℝ | 0 ≤ u.2} ∩ {u : ℂ × ℝ | ‖u.1‖ + u.2 = 1}) := by ext u; simp [K]
    rw [hKeq]
    exact (isClosed_le continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq ((continuous_norm.comp continuous_fst).add continuous_snd) continuous_const))
  have hK_comp : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let G : (ℂ × ℝ) × ℂ → ℝ := fun a ↦
    ‖eval (fun i ↦ a.1.1 * (d i : ℂ) + (a.1.2 : ℂ) * (e i : ℂ) + a.2 * (x i : ℂ)) qC‖
  have hG_cont : Continuous G := by
    refine continuous_norm.comp ((continuous_eval_mvpoly_complex qC).comp ?_)
    refine continuous_pi fun i ↦ ?_
    exact (((continuous_fst.comp continuous_fst).mul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
        continuous_const)).add (continuous_snd.mul continuous_const)
  have hG_pos : ∀ u ∈ K, 0 < G (u, 0) := fun u hu ↦ by
    simp only [G, zero_mul, add_zero, norm_pos_iff]
    rcases eq_or_lt_of_le hu.2.1 with hu20 | hu2_pos
    · have hu1_norm : ‖u.1‖ = 1 := by linarith [hu.2.2]
      have hu1_ne : u.1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu1_norm; norm_num at hu1_norm
      have hvec : (fun i ↦ u.1 * (d i : ℂ) + ((u.2 : ℝ) : ℂ) * (e i : ℂ)) =
          u.1 • fun i ↦ (d i : ℂ) := by ext i; simp [← hu20]
      rw [hvec, eval_smul_of_isHomogeneous hqC_hom]
      exact mul_ne_zero (pow_ne_zero n hu1_ne) hqd_ne
    · have hu2C : (u.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu2_pos.ne'
      set ζ : ℂ := (u.2 : ℂ)⁻¹ * u.1
      have hvec : (fun i ↦ u.1 * (d i : ℂ) + (u.2 : ℂ) * (e i : ℂ)) =
          (u.2 : ℂ) • fun i ↦ ζ * (d i : ℂ) + (e i : ℂ) := by
        ext i; dsimp [ζ, Pi.smul_apply]; field_simp [hu2C]
      rw [hvec, eval_smul_of_isHomogeneous hqC_hom]
      refine mul_ne_zero (pow_ne_zero n hu2C) (hre_nn_ne ?_)
      have : ζ = ((u.2⁻¹ : ℝ) : ℂ) * u.1 := by simp [ζ]
      rw [this, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr hu2_pos.le) hu.1
  have hnbhd : ∀ u ∈ K, ∃ (U : Set (ℂ × ℝ)) (δ : ℝ),
      IsOpen U ∧ u ∈ U ∧ 0 < δ ∧ ∀ v ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 < G (v, z) := by
    intro u hu
    have hev : ∀ᶠ a in 𝓝 (u, (0 : ℂ)), 0 < G a :=
      hG_cont.continuousAt.eventually (Ioi_mem_nhds (hG_pos u hu))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    rcases hev with ⟨P, hP, Q', hQ', hPQ⟩
    rcases _root_.mem_nhds_iff.mp hP with ⟨U, hUP, hUo, huU⟩
    rcases Metric.mem_nhds_iff.mp hQ' with ⟨δ, hδ, hball⟩
    exact ⟨U, δ, hUo, huU, hδ, fun v hv z hz ↦ hPQ (hUP hv) (hball hz)⟩
  choose U δ hUo huU hδ hGU using hnbhd
  let U' : ℂ × ℝ → Set (ℂ × ℝ) := fun u ↦ if hu : u ∈ K then U u hu else ∅
  have hU'o : ∀ u ∈ K, IsOpen (U' u) := fun u hu ↦ by
    simp only [U', hu, ↓reduceDIte]; exact hUo u hu
  have hU'cov : K ⊆ ⋃ u ∈ K, U' u := fun u hu ↦
    Set.mem_biUnion hu (by simp only [U', hu, ↓reduceDIte]; exact huU u hu)
  rcases hK_comp.elim_finite_subcover_image hU'o hU'cov with ⟨s_set, hs_set, hs_fin, hcover⟩
  let s : Finset (ℂ × ℝ) := hs_fin.toFinset
  have hsK : ∀ u ∈ s, u ∈ K := fun u hu ↦ hs_set (hs_fin.mem_toFinset.mp hu)
  have hs_ne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with hemp | hne
    · exfalso
      have hmem0 : ((0 : ℂ), (1 : ℝ)) ∈ K := by simp [K]
      rcases Set.mem_iUnion₂.mp (hcover hmem0) with ⟨u₀, hu₀s, _⟩
      have hu₀fin : u₀ ∈ s := hs_fin.mem_toFinset.mpr hu₀s
      rw [hemp] at hu₀fin; exact Finset.notMem_empty _ hu₀fin
    · exact hne
  set δ₀ : ℝ := s.inf' hs_ne fun u ↦ if hu : u ∈ K then δ u hu else 1
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]; intro u hu; simp only [hsK u hu, ↓reduceDIte]; exact hδ u (hsK u hu)
  have hG_unif : ∀ u ∈ K, ∀ z : ℂ, ‖z‖ < δ₀ → 0 < G (u, z) := by
    intro u hu z hz
    rcases Set.mem_iUnion₂.mp (hcover hu) with ⟨u₀, hu₀s, huU₀⟩
    have hu₀fin : u₀ ∈ s := hs_fin.mem_toFinset.mpr hu₀s
    simp only [U', hs_set hu₀s, ↓reduceDIte] at huU₀
    have hle : δ₀ ≤ δ u₀ (hs_set hu₀s) := by
      have h1 := Finset.inf'_le (f := fun u ↦ if hu : u ∈ K then δ u hu else 1) hu₀fin
      simpa [hs_set hu₀s] using h1
    exact hGU u₀ (hs_set hu₀s) u huU₀ z (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  refine ⟨δ₀⁻¹ + 1, by positivity, fun t ht w hw ↦ ?_⟩
  have ht_pos : 0 < t := by linarith [inv_pos.mpr hδ₀_pos]
  have hIt_ne : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne')
  set ζ : ℂ := (Complex.I * (t : ℂ))⁻¹ * w
  have hζ_re : 0 ≤ ζ.re := by
    have hIinv : (Complex.I * (t : ℂ))⁻¹ = -(Complex.I * ((t⁻¹ : ℝ) : ℂ)) := by
      rw [mul_inv, Complex.inv_I, neg_mul, Complex.ofReal_inv, mul_comm]
    have hζeq : ζ = -((t⁻¹ : ℝ) : ℂ) * (Complex.I * w) := by dsimp [ζ]; rw [hIinv]; ring
    rw [hζeq]
    simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.I_mul_re, mul_neg, neg_neg]
    exact mul_nonneg (inv_nonneg.mpr ht_pos.le) hw
  set sc : ℝ := (1 + ‖ζ‖)⁻¹
  have hsc_pos : 0 < sc := inv_pos.mpr (by linarith [norm_nonneg ζ])
  have hsc_le1 : sc ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ζ])
  set z₁ : ℂ := (sc : ℂ) * ζ
  have hz_mem : (z₁, sc) ∈ K := by
    refine ⟨?_, hsc_pos.le, ?_⟩
    · rw [Complex.re_ofReal_mul]; exact mul_nonneg hsc_pos.le hζ_re
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
      have hpos : (0 : ℝ) < 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
      dsimp [sc]; field_simp [hpos.ne']; ring
  set z₂ : ℂ := (sc : ℂ) * (Complex.I * (t : ℂ))⁻¹
  have hz₂_norm : ‖z₂‖ < δ₀ := by
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsc_pos, abs_of_pos ht_pos]
    have h1 : sc * t⁻¹ ≤ t⁻¹ := mul_le_of_le_one_left (inv_nonneg.mpr ht_pos.le) hsc_le1
    have h2 : t⁻¹ < δ₀ := by rw [inv_lt_comm₀ ht_pos hδ₀_pos]; linarith
    linarith
  have hGpos := hG_unif (z₁, sc) hz_mem z₂ hz₂_norm
  simp only [G, norm_pos_iff] at hGpos
  have hscale_ne : Complex.I * (t : ℂ) * (sc : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero hIt_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr hsc_pos.ne'))
  have hvec_eq : (fun i ↦ w * (d i : ℂ) + (x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ)) =
      (Complex.I * (t : ℂ) * (sc : ℂ)⁻¹) •
        fun i ↦ z₁ * (d i : ℂ) + (sc : ℂ) * (e i : ℂ) + z₂ * (x i : ℂ) := by
    have hscC : (sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsc_pos.ne'
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    ext i; change _ = (Complex.I * (t : ℂ) * (sc : ℂ)⁻¹) * _
    dsimp [z₁, z₂, ζ]; field_simp [hscC, htC, Complex.I_ne_zero]; ring
  rw [hvec_eq, eval_smul_of_isHomogeneous hqC_hom]
  exact mul_ne_zero (pow_ne_zero n hscale_ne) hGpos

private lemma garding_homotopy_large_T {ι : Type*}
    {p : MvPolynomial ι ℂ} {q : MvPolynomial ι ℝ} {n : ℕ} {e d x : ι → ℝ}
    (hp : p.IsHyperbolicIn n e) (hd : d ∈ hyperbolicPosCone p e)
    (hq_hom : q.IsHomogeneous n) (hqe : eval e q = 1)
    (heq : C (eval (fun i ↦ (e i : ℂ)) p)⁻¹ * p = q.map (algebraMap ℝ ℂ)) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ∀ w : ℂ, 0 ≤ w.im →
      eval (fun i ↦ w * (d i : ℂ) + (x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ))
        (q.map (algebraMap ℝ ℂ)) ≠ 0 := by
  set qC := q.map (algebraMap ℝ ℂ)
  have hqC_hom : qC.IsHomogeneous n := hq_hom.map _
  have hc0 : (eval (fun i ↦ (e i : ℂ)) p)⁻¹ ≠ 0 := inv_ne_zero hp.eval_dir_ne_zero
  obtain ⟨hlp_d, hroots_d⟩ := C_mul_hyperbolicLinePoly_of_C_mul_eq hc0 heq e d
  have hqd_pos : 0 < eval d q := by
    have hev_p := hp.eval_eq_eval_dir_mul_prod_roots d
    have h1 := congrArg (eval (fun i ↦ (d i : ℂ))) heq
    dsimp [qC] at h1
    rw [map_mul, eval_C, hev_p, inv_mul_cancel_left₀ hp.eval_dir_ne_zero,
      eval_map_ofReal] at h1
    have h2 : eval d q = ((hyperbolicLinePoly p e d).roots.map Complex.re).prod :=
      Complex.ofReal_injective h1.symm
    rw [h2]
    exact Multiset.prod_pos fun v hv ↦ by
      rcases Multiset.mem_map.mp hv with ⟨r, hr, rfl⟩
      exact mem_hyperbolicPosCone_iff.mp hd r hr
  have hqd_ne : eval (fun i ↦ (d i : ℂ)) qC ≠ 0 := by
    dsimp [qC]; rw [eval_map_ofReal]
    exact Complex.ofReal_ne_zero.mpr hqd_pos.ne'
  have hre_nn_ne : ∀ {ζ : ℂ}, 0 ≤ ζ.re →
      eval (fun i ↦ ζ * (d i : ℂ) + (e i : ℂ)) qC ≠ 0 := by
    intro ζ hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0; simp only [zero_mul, zero_add]
      dsimp [qC]; rw [eval_map_ofReal, hqe, Complex.ofReal_one]
      exact one_ne_zero
    · have hvec : (fun i ↦ ζ * (d i : ℂ) + (e i : ℂ)) =
          ζ • fun i ↦ (d i : ℂ) - (e i : ℂ) * (-ζ⁻¹) := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hζ0]; ring
      rw [hvec, eval_smul_of_isHomogeneous hqC_hom]
      refine mul_ne_zero (pow_ne_zero n hζ0) ?_
      rw [← eval_hyperbolicLinePoly]
      intro h0
      have hne_lp : hyperbolicLinePoly qC e d ≠ 0 := by
        rw [← hlp_d]
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) (hp.hyperbolicLinePoly_ne_zero d)
      have hmem : -ζ⁻¹ ∈ (hyperbolicLinePoly p e d).roots := by
        rw [← hroots_d, Polynomial.mem_roots hne_lp]; exact h0
      have hpos := mem_hyperbolicPosCone_iff.mp hd (-ζ⁻¹) hmem
      have hre_inv : 0 ≤ (ζ⁻¹).re := by
        rw [Complex.inv_re]; exact div_nonneg hζ (Complex.normSq_nonneg ζ)
      simp only [Complex.neg_re] at hpos; linarith
  exact garding_compact_tube_bound hqC_hom hqd_ne (fun hζ ↦ hre_nn_ne hζ) x

private lemma poly_homotopy_slice_props {ι : Type*} {f : MvPolynomial ι ℂ} {n : ℕ}
    (hf_hom : f.IsHomogeneous n) (d : ι → ℝ) (b : ι → ℂ) :
    let P : Polynomial ℂ := aeval (fun i ↦ Polynomial.C (d i : ℂ) * Polynomial.X +
      Polynomial.C (b i)) f
    (∀ w : ℂ, P.eval w = eval (fun i ↦ w * (d i : ℂ) + b i) f) ∧
      P.natDegree ≤ n ∧ P.coeff n = eval (fun i ↦ (d i : ℂ)) f := by
  classical
  dsimp only
  set P : Polynomial ℂ := aeval (fun i ↦ Polynomial.C (d i : ℂ) * Polynomial.X +
    Polynomial.C (b i)) f
  have heval_all : ∀ (w : ℂ) (g : MvPolynomial ι ℂ),
      (aeval (fun i ↦ Polynomial.C (d i : ℂ) * Polynomial.X + Polynomial.C (b i)) g).eval w =
        eval (fun i ↦ w * (d i : ℂ) + b i) g := fun w g ↦ by
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, h₁, h₂, map_add]
    | mul_X g₁ i h₁ =>
      rw [map_mul, aeval_X, Polynomial.eval_mul, h₁, map_mul, eval_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
  have heval : ∀ w : ℂ, P.eval w = eval (fun i ↦ w * (d i : ℂ) + b i) f := fun w ↦ heval_all w f
  have hlin_deg : ∀ (u v : ℂ) (m : ℕ),
      ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ m).natDegree ≤ m ∧
        ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ m).coeff m = u ^ m := by
    intro u v m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ]
      have h1 : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le u Polynomial.X).trans (by simp)) (by simp))
      refine ⟨Polynomial.natDegree_mul_le.trans (by omega), ?_⟩
      rw [Polynomial.coeff_mul]
      have hm_ad : (m, 1) ∈ antidiagonal (m + 1) := mem_antidiagonal.mpr rfl
      rw [sum_eq_single (m, 1)]
      · simp [ihm.2, pow_succ]
      · intro jk hjk hne
        rw [mem_antidiagonal] at hjk
        by_cases hj : jk.1 < m
        · have hgt : 1 < jk.2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hgt), mul_zero]
        · have hgt : m < jk.1 := by
            rcases eq_or_lt_of_le (not_lt.mp hj) with heq | hlt
            · exfalso; exact hne (Prod.ext heq.symm (by omega))
            · exact hlt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ihm.1 hgt), zero_mul]
      · intro h; exact absurd hm_ad h
  have hdeg : P.natDegree ≤ n := by
    dsimp [P]; conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun s hs ↦ ?_⟩
    have hs_deg : ∑ i ∈ s.support, s i = n := (hf_hom.degree_eq_sum_deg_support hs).symm
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Finsupp.prod]
    exact (Polynomial.natDegree_prod_le _ _).trans
      ((sum_le_sum fun i _ ↦ (hlin_deg _ _ (s i)).1).trans (le_of_eq hs_deg))
  have hcoeff : P.coeff n = eval (fun i ↦ (d i : ℂ)) f := by
    dsimp [P]; conv_lhs => rw [f.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff, eval_eq]
    refine sum_congr rfl fun s hs ↦ ?_
    have hs_deg : ∑ i ∈ s.support, s i = n := (hf_hom.degree_eq_sum_deg_support hs).symm
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    congr 1
    rw [Finsupp.prod, ← hs_deg]
    -- Product top coeff:
    have hprod_top : ∀ (S : Finset ι),
        (∏ i ∈ S, (Polynomial.C (d i : ℂ) * Polynomial.X + Polynomial.C (b i)) ^ s i).natDegree ≤
          ∑ i ∈ S, s i ∧
        (∏ i ∈ S, (Polynomial.C (d i : ℂ) * Polynomial.X + Polynomial.C (b i)) ^ s i).coeff
          (∑ i ∈ S, s i) = ∏ i ∈ S, (d i : ℂ) ^ s i := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a T ha ihT =>
        rw [prod_insert ha, sum_insert ha, prod_insert ha]
        have ha_deg := (hlin_deg (d a : ℂ) (b a) (s a)).1
        refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha_deg ihT.1), ?_⟩
        rw [Polynomial.coeff_mul]
        have hm : (s a, ∑ i ∈ T, s i) ∈ antidiagonal (s a + ∑ i ∈ T, s i) :=
          mem_antidiagonal.mpr rfl
        rw [sum_eq_single (s a, ∑ i ∈ T, s i), ihT.2, (hlin_deg (d a : ℂ) (b a) (s a)).2]
        · intro uv huv hne
          rw [mem_antidiagonal] at huv
          by_cases hu : uv.1 ≤ s a
          · have hv : ∑ i ∈ T, s i < uv.2 := by
              rcases eq_or_lt_of_le hu with heq_u | hlt_u
              · exfalso; exact hne (Prod.ext heq_u (by omega))
              · omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ihT.1 hv), mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha_deg (not_le.mp hu)),
              zero_mul]
        · intro h; exact absurd hm h
    exact (hprod_top s.support).2
  exact ⟨heval, hdeg, hcoeff⟩

private lemma garding_homotopy_root_bdd {ι : Type*} {qC : MvPolynomial ι ℂ} {n : ℕ}
    {d : ι → ℝ} (hqC_hom : qC.IsHomogeneous n) (hd_ne : eval (fun i ↦ (d i : ℂ)) qC ≠ 0)
    (e y : ι → ℝ) (T : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w : ℂ,
      (aeval (fun i ↦ Polynomial.C (d i : ℂ) * Polynomial.X +
        Polynomial.C ((y i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ))) qC).eval w = 0 → ‖w‖ ≤ R := by
  have hcont_uv : Continuous fun uv : ℂ × ℂ ↦
      eval (fun i ↦ (d i : ℂ) + uv.1 * (y i : ℂ) + uv.2 * (Complex.I * (e i : ℂ))) qC := by
    refine (continuous_eval_mvpoly_complex qC).comp (continuous_pi fun i ↦ ?_)
    exact (continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_snd.mul continuous_const)
  have h0_pos : 0 < ‖eval (fun i ↦ (d i : ℂ) + (0 : ℂ) * (y i : ℂ) +
      (0 : ℂ) * (Complex.I * (e i : ℂ))) qC‖ := by simpa using hd_ne
  have hev_pos : ∀ᶠ uv : ℂ × ℂ in 𝓝 (0, 0),
      0 < ‖eval (fun i ↦ (d i : ℂ) + uv.1 * (y i : ℂ) + uv.2 * (Complex.I * (e i : ℂ))) qC‖ :=
    (continuous_norm.comp hcont_uv).continuousAt.eventually (Ioi_mem_nhds h0_pos)
  rcases Metric.mem_nhds_iff.mp hev_pos with ⟨δ, hδ, hball⟩
  set R : ℝ := (max 1 T + 1) / δ
  refine ⟨R, by positivity, fun t ht w hw ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hw_pos : 0 < ‖w‖ := lt_trans (by positivity) hgt
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hmem : (w⁻¹, w⁻¹ * (t : ℂ)) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, norm_inv, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    refine max_lt ?_ ?_
    · have h1 : (1 : ℝ) / R < δ := by
        rw [div_lt_iff₀ (by positivity)]; dsimp [R]; field_simp [hδ.ne']
        linarith [le_max_left (1 : ℝ) T]
      have h2 : ‖w‖⁻¹ < R⁻¹ := inv_strictAnti₀ (by positivity) hgt
      rw [one_div] at h1; linarith
    · have h1 : T / R < δ := by
        rw [div_lt_iff₀ (by positivity)]; dsimp [R]; field_simp [hδ.ne']
        linarith [le_max_right (1 : ℝ) T]
      have h2 : ‖w‖⁻¹ * t ≤ R⁻¹ * T :=
        mul_le_mul (inv_anti₀ (by positivity) hgt.le) ht.2 ht.1 (inv_nonneg.mpr (by positivity))
      rw [div_eq_mul_inv, mul_comm] at h1; linarith
  have hne := norm_pos_iff.mp (hball hmem)
  have hpr := (poly_homotopy_slice_props hqC_hom d
    (fun i ↦ (y i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ))).1 w
  rw [hpr] at hw
  have hsc_vec : (fun i ↦ w * (d i : ℂ) + ((y i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ))) =
      w • fun i ↦ (d i : ℂ) + w⁻¹ * (y i : ℂ) + (w⁻¹ * (t : ℂ)) * (Complex.I * (e i : ℂ)) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hw_ne]; ring
  rw [hsc_vec, eval_smul_of_isHomogeneous hqC_hom] at hw
  exact mul_ne_zero (pow_ne_zero n hw_ne) hne hw

private lemma garding_homotopy_sSup_false {Q : ℝ → Polynomial ℂ} {T R : ℝ}
    (hT_pos : 0 < T) (hQ_cont : Continuous fun tw : ℝ × ℂ ↦ (Q tw.1).eval tw.2)
    (hno_real : ∀ {t : ℝ}, 0 < t → ∀ r : ℝ, (Q t).eval (r : ℂ) ≠ 0)
    (hT_no : ∀ t : ℝ, T ≤ t → ∀ w : ℂ, 0 ≤ w.im → (Q t).eval w ≠ 0)
    (hR_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w : ℂ, (Q t).eval w = 0 → ‖w‖ ≤ R)
    (hopen_root : ∀ {t₁ : ℝ} {w₁ : ℂ}, 0 < w₁.im → (Q t₁).eval w₁ = 0 →
      ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t - t₁| < η → ∃ α : ℂ, 0 < α.im ∧ (Q t).eval α = 0)
    (hw₀_upper : ∃ w : ℂ, 0 < w.im ∧ (Q 0).eval w = 0) : False := by
  let E : Set ℝ := {t ∈ Set.Icc 0 T | ∃ w : ℂ, 0 < w.im ∧ (Q t).eval w = 0}
  have h0E : 0 ∈ E := ⟨⟨le_rfl, hT_pos.le⟩, hw₀_upper⟩
  have hE_bdd : BddAbove E := ⟨T, fun _ ht ↦ ht.1.2⟩
  set tstar : ℝ := sSup E
  have htstar_Icc : tstar ∈ Set.Icc 0 T :=
    ⟨le_csSup hE_bdd h0E, csSup_le ⟨0, h0E⟩ fun _ ht ↦ ht.1.2⟩
  have hseq : ∀ m : ℕ, ∃ t ∈ E, tstar - 1 / ((m : ℝ) + 1) < t := fun m ↦
    exists_lt_of_lt_csSup ⟨0, h0E⟩
      (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
  choose tSeq htSeqE htSeq_gt using hseq
  choose wSeq hwSeq_im hwSeq_root using fun m ↦ (htSeqE m).2
  have htSeq_tend : Tendsto tSeq atTop (𝓝 tstar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun m : ℕ ↦ tstar - 1 / ((m : ℝ) + 1)) (h := fun _ ↦ tstar) ?_ tendsto_const_nhds
      (fun m ↦ (htSeq_gt m).le) (fun m ↦ le_csSup hE_bdd (htSeqE m))
    have hlim := (tendsto_const_nhds (x := tstar)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [sub_zero] at hlim
  have hwSeq_mem : ∀ m, wSeq m ∈ Metric.closedBall (0 : ℂ) R := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR_bdd (tSeq m) (htSeqE m).1 (wSeq m) (hwSeq_root m)
  obtain ⟨wstar, _, φ, hφ_mono, hw_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hwSeq_mem
  have hwstar_im_nn : 0 ≤ wstar.im :=
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hw_tend)
      (Eventually.of_forall fun m ↦ (hwSeq_im (φ m)).le)
  have hQstar : (Q tstar).eval wstar = 0 := by
    have hpair : Tendsto (fun m ↦ (tSeq (φ m), wSeq (φ m))) atTop (𝓝 (tstar, wstar)) :=
      (htSeq_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hw_tend
    have hlim := hQ_cont.continuousAt.tendsto.comp hpair
    change Tendsto (fun m ↦ (Q (tSeq (φ m))).eval (wSeq (φ m))) atTop
      (𝓝 ((Q tstar).eval wstar)) at hlim
    have hconst : (fun m ↦ (Q (tSeq (φ m))).eval (wSeq (φ m))) = fun _ ↦ (0 : ℂ) :=
      funext fun m ↦ hwSeq_root (φ m)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have htstar_lt_T : tstar < T :=
    lt_of_le_of_ne htstar_Icc.2 fun hEq ↦ hT_no T le_rfl wstar hwstar_im_nn (hEq ▸ hQstar)
  have htstar_pos : 0 < tstar := by
    rcases hw₀_upper with ⟨w₁, hw₁_im, hw₁_root⟩
    rcases hopen_root hw₁_im hw₁_root with ⟨η, hη, hnear⟩
    set t₁ : ℝ := min (η / 2) T
    have ht₁_pos : 0 < t₁ := lt_min (half_pos hη) hT_pos
    have ht₁_mem : t₁ ∈ E := ⟨⟨ht₁_pos.le, min_le_right _ _⟩,
      hnear t₁ (by rw [sub_zero, abs_of_pos ht₁_pos]; linarith [min_le_left (η / 2) T])⟩
    exact lt_of_lt_of_le ht₁_pos (le_csSup hE_bdd ht₁_mem)
  have hwstar_im_pos : 0 < wstar.im := by
    rcases eq_or_lt_of_le hwstar_im_nn with h0 | hpos
    · exfalso
      have hwreal : wstar = (wstar.re : ℂ) := Complex.ext rfl (by simp [← h0])
      exact hno_real htstar_pos wstar.re (hwreal ▸ hQstar)
    · exact hpos
  rcases hopen_root hwstar_im_pos hQstar with ⟨η, hη, hnear⟩
  set t' : ℝ := min (tstar + η / 2) T
  have ht'_gt : tstar < t' := lt_min (by linarith) htstar_lt_T
  have ht'_mem : t' ∈ E := ⟨⟨by linarith [htstar_Icc.1], min_le_right _ _⟩,
    hnear t' (by rw [abs_of_pos (sub_pos.mpr ht'_gt)]; linarith [min_le_left (tstar + η / 2) T])⟩
  exact not_lt_of_ge (le_csSup hE_bdd ht'_mem) ht'_gt

/-- **Gårding's hyperbolicity theorem (direction invariance)**: if `p` is hyperbolic of degree `n`
in direction `e`, then `p` is hyperbolic of degree `n` in every direction `d ∈ C_e(p)`. -/
theorem IsHyperbolicIn.of_mem_hyperbolicPosCone {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e d : ι → ℝ}
    (hp : p.IsHyperbolicIn n e) (hd : d ∈ hyperbolicPosCone p e) :
    p.IsHyperbolicIn n d := by
  rw [isHyperbolicIn_def]
  refine ⟨hp.isHomogeneous, hp.eval_ne_zero_of_mem_hyperbolicPosCone hd, ?_⟩
  intro x z₀ hz₀
  obtain ⟨q, hq_hom, hqe, heq⟩ := hp.exists_real_homog_normalized
  set qC := q.map (algebraMap ℝ ℂ)
  have hqC_hom : qC.IsHomogeneous n := hq_hom.map _
  have hc0 : (eval (fun i ↦ (e i : ℂ)) p)⁻¹ ≠ 0 := inv_ne_zero hp.eval_dir_ne_zero
  obtain ⟨hlp_dx, _⟩ := C_mul_hyperbolicLinePoly_of_C_mul_eq hc0 heq d x
  have hqd_pos : 0 < eval d q := by
    have hev_p := hp.eval_eq_eval_dir_mul_prod_roots d
    have h1 := congrArg (eval (fun i ↦ (d i : ℂ))) heq
    rw [map_mul, eval_C, hev_p, inv_mul_cancel_left₀ hp.eval_dir_ne_zero, eval_map_ofReal] at h1
    rw [Complex.ofReal_injective h1.symm]
    exact Multiset.prod_pos fun v hv ↦ by
      rcases Multiset.mem_map.mp hv with ⟨r, hr, rfl⟩
      exact mem_hyperbolicPosCone_iff.mp hd r hr
  let Q : ℝ → Polynomial ℂ := fun t ↦
    aeval (fun i ↦ Polynomial.C (d i : ℂ) * Polynomial.X +
      Polynomial.C ((-x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ))) qC
  have hQ_props : ∀ t : ℝ,
      (∀ w : ℂ, (Q t).eval w =
        eval (fun i ↦ w * (d i : ℂ) + (-x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ)) qC) ∧
      (Q t).natDegree = n ∧ (Q t).leadingCoeff = (eval d q : ℂ) := by
    intro t
    have hpr := poly_homotopy_slice_props hqC_hom d
      (fun i ↦ (-x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ))
    have hc_top : (Q t).coeff n = (eval d q : ℂ) := by
      rw [hpr.2.2]; dsimp [qC]; exact eval_map_ofReal q d
    have hdeg_eq : (Q t).natDegree = n :=
      le_antisymm hpr.2.1 (Polynomial.le_natDegree_of_ne_zero
        (hc_top.symm ▸ Complex.ofReal_ne_zero.mpr hqd_pos.ne'))
    refine ⟨fun w ↦ ?_, hdeg_eq, ?_⟩
    · have hpt : (fun i ↦ w * (d i : ℂ) + ((-x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ))) =
          fun i ↦ w * (d i : ℂ) + (-x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ) := by
        ext i; ring
      change _ = _; rw [hpr.1 w, hpt]
    · rw [Polynomial.leadingCoeff, hdeg_eq, hc_top]
  have hQ_cont : Continuous fun tw : ℝ × ℂ ↦ (Q tw.1).eval tw.2 := by
    have hfun : (fun tw : ℝ × ℂ ↦ (Q tw.1).eval tw.2) = fun tw : ℝ × ℂ ↦
        eval (fun i ↦ tw.2 * (d i : ℂ) + (-x i : ℂ) + Complex.I * (tw.1 : ℂ) * (e i : ℂ)) qC :=
      funext fun tw ↦ (hQ_props tw.1).1 tw.2
    rw [hfun]
    refine (continuous_eval_mvpoly_complex qC).comp (continuous_pi fun i ↦ ?_)
    exact ((continuous_snd.mul continuous_const).add continuous_const).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)
  have hno_real : ∀ {t : ℝ}, 0 < t → ∀ r : ℝ, (Q t).eval (r : ℂ) ≠ 0 := by
    intro t ht r h0
    rw [(hQ_props t).1] at h0
    have hev_line : (hyperbolicLinePoly qC e (r • d - x)).eval (-Complex.I * (t : ℂ)) = 0 := by
      rw [eval_hyperbolicLinePoly]
      have hpt : (fun i ↦ ((r • d - x) i : ℂ) - (e i : ℂ) * (-Complex.I * (t : ℂ))) =
          fun i ↦ (r : ℂ) * (d i : ℂ) + (-x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ) := by
        ext i; simp; ring
      rwa [hpt]
    have hev_p0 : (hyperbolicLinePoly p e (r • d - x)).eval (-Complex.I * (t : ℂ)) = 0 := by
      obtain ⟨hlp_rx, _⟩ := C_mul_hyperbolicLinePoly_of_C_mul_eq hc0 heq e (r • d - x)
      rw [← hlp_rx, Polynomial.eval_mul, Polynomial.eval_C] at hev_line
      exact (mul_eq_zero.mp hev_line).resolve_left hc0
    have him := hp.im_eq_zero_of_eval_eq_zero (r • d - x) hev_p0
    have him_eq : (-Complex.I * (t : ℂ)).im = -t := by simp
    rw [him_eq] at him; linarith
  obtain ⟨T, hT_pos, hT_no_raw⟩ := garding_homotopy_large_T hp hd hq_hom hqe heq (x := -x)
  have hT_no : ∀ t : ℝ, T ≤ t → ∀ w : ℂ, 0 ≤ w.im → (Q t).eval w ≠ 0 := by
    intro t ht w hw
    rw [(hQ_props t).1]
    have hpt : (fun i ↦ w * (d i : ℂ) + (-x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ)) =
        fun i ↦ w * (d i : ℂ) + ((-x) i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ) := by
      ext i; simp
    rw [hpt]; exact hT_no_raw t ht w hw
  have hqd_C_ne : eval (fun i ↦ (d i : ℂ)) qC ≠ 0 := by
    dsimp [qC]; rw [eval_map_ofReal]; exact Complex.ofReal_ne_zero.mpr hqd_pos.ne'
  obtain ⟨R, _, hR_bdd_raw⟩ := garding_homotopy_root_bdd hqC_hom hqd_C_ne e (-x) T
  have hR_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w : ℂ, (Q t).eval w = 0 → ‖w‖ ≤ R := by
    intro t ht w hw
    apply hR_bdd_raw t ht w
    have hpt : (fun i ↦ Polynomial.C (d i : ℂ) * Polynomial.X +
        Polynomial.C (((-x) i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ))) =
        fun i ↦ Polynomial.C (d i : ℂ) * Polynomial.X +
          Polynomial.C ((-x i : ℂ) + Complex.I * (t : ℂ) * (e i : ℂ)) := by
      ext i; simp
    rwa [hpt]
  have hopen_root : ∀ {t₁ : ℝ} {w₁ : ℂ}, 0 < w₁.im → (Q t₁).eval w₁ = 0 →
      ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t - t₁| < η → ∃ α : ℂ, 0 < α.im ∧ (Q t).eval α = 0 := by
    intro t₁ w₁ hw₁ hQ1
    have hcont1 : Continuous fun t : ℝ ↦ ‖(Q t).eval w₁‖ :=
      continuous_norm.comp (hQ_cont.comp (continuous_id.prodMk continuous_const))
    have hbound_pos : 0 < eval d q * (w₁.im / 2) ^ n :=
      mul_pos hqd_pos (pow_pos (half_pos hw₁) n)
    have hev : ∀ᶠ t in 𝓝 t₁, ‖(Q t).eval w₁‖ < eval d q * (w₁.im / 2) ^ n :=
      (hcont1.continuousAt (x := t₁)).eventually
        (by dsimp only; rw [hQ1, norm_zero]; exact Iio_mem_nhds hbound_pos)
    rcases Metric.mem_nhds_iff.mp hev with ⟨η, hη, hball⟩
    refine ⟨η, hη, fun t ht ↦ ?_⟩
    exact exists_root_upper_half_near_homotopy hqd_pos (hQ_props t).2.1 (hQ_props t).2.2 hw₁
      (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
  by_contra hz₀_im
  -- Relate z₀ (root of hyperbolicLinePoly p d x) to root w₀ = -z₀ (or conj(-z₀)) of Q 0:
  have hQ0_z : (Q 0).eval z₀ = 0 := by
    rw [(hQ_props 0).1]
    have h0_qC : (hyperbolicLinePoly qC d x).eval z₀ = 0 := by
      rw [← hlp_dx, Polynomial.eval_mul, hz₀, mul_zero]
    rw [eval_hyperbolicLinePoly] at h0_qC
    have hneg_x : (fun i ↦ z₀ * (d i : ℂ) + (-x i : ℂ) +
        Complex.I * ((0 : ℝ) : ℂ) * (e i : ℂ)) =
        (-1 : ℂ) • fun i ↦ (x i : ℂ) - (d i : ℂ) * z₀ := by
      ext i; simp only [Complex.ofReal_zero, Pi.smul_apply, smul_eq_mul]; ring
    rw [hneg_x, eval_smul_of_isHomogeneous hqC_hom, h0_qC, mul_zero]
  have hw₀_upper : ∃ w : ℂ, 0 < w.im ∧ (Q 0).eval w = 0 := by
    rcases lt_or_gt_of_ne hz₀_im with hlt | hgt
    · refine ⟨starRingEnd ℂ z₀, by simp [hlt], ?_⟩
      rw [(hQ_props 0).1]
      have hpt : (fun i ↦ starRingEnd ℂ z₀ * (d i : ℂ) + (-x i : ℂ) +
          Complex.I * ((0 : ℝ) : ℂ) * (e i : ℂ)) =
          fun i ↦ starRingEnd ℂ (z₀ * (d i : ℂ) + (-x i : ℂ) +
            Complex.I * ((0 : ℝ) : ℂ) * (e i : ℂ)) := by
        ext i; simp
      have h0_back : eval (fun i ↦ z₀ * (d i : ℂ) + (-x i : ℂ) +
          Complex.I * ((0 : ℝ) : ℂ) * (e i : ℂ)) qC = 0 := by
        rw [← (hQ_props 0).1 z₀, hQ0_z]
      rw [hpt]
      exact (eval_conj_map_real q _).trans
        (by rw [show q.map (algebraMap ℝ ℂ) = qC from rfl, h0_back, map_zero])
    · exact ⟨z₀, hgt, hQ0_z⟩
  exact garding_homotopy_sSup_false hT_pos hQ_cont hno_real hT_no hR_bdd hopen_root hw₀_upper

/-- **Gårding's cone equality**: for every `d ∈ C_e(p)`, `C_d(p) = C_e(p)`. -/
theorem IsHyperbolicIn.hyperbolicPosCone_eq {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e d : ι → ℝ}
    (hp : p.IsHyperbolicIn n e) (hd : d ∈ hyperbolicPosCone p e) :
    hyperbolicPosCone p d = hyperbolicPosCone p e := by
  have hpd : p.IsHyperbolicIn n d := hp.of_mem_hyperbolicPosCone hd
  rw [hpd.hyperbolicPosCone_eq_connectedComponentIn, hp.hyperbolicPosCone_eq_connectedComponentIn]
  have hd_mem : d ∈ connectedComponentIn {x : ι → ℝ | eval (fun i ↦ (x i : ℂ)) p ≠ 0} e := by
    rwa [← hp.hyperbolicPosCone_eq_connectedComponentIn]
  exact (connectedComponentIn_eq hd_mem).symm

/-- **Gårding's closed cone equality**: for every `d ∈ C_e(p)`, `N_d(p) = N_e(p)`. -/
theorem IsHyperbolicIn.hyperbolicNonnegCone_eq {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e d : ι → ℝ}
    (hp : p.IsHyperbolicIn n e) (hd : d ∈ hyperbolicPosCone p e) :
    hyperbolicNonnegCone p d = hyperbolicNonnegCone p e := by
  have hpd : p.IsHyperbolicIn n d := hp.of_mem_hyperbolicPosCone hd
  rw [hpd.hyperbolicNonnegCone_eq_closure, hp.hyperbolicNonnegCone_eq_closure,
    hp.hyperbolicPosCone_eq hd]

/-- **Gårding's cone convexity theorem (open cone)**: `C_e(p)` is convex. -/
theorem IsHyperbolicIn.convex_hyperbolicPosCone {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    Convex ℝ (hyperbolicPosCone p e) := by
  intro x hx y hy a b ha hb hab
  have hpx : p.IsHyperbolicIn n x := hp.of_mem_hyperbolicPosCone hx
  have hy_in_x : y ∈ hyperbolicPosCone p x := by rwa [hp.hyperbolicPosCone_eq hx]
  rw [← hp.hyperbolicPosCone_eq hx, add_comm]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hpx.self_mem_hyperbolicPosCone
  · exact hpx.smul_add_smul_mem_hyperbolicPosCone hy_in_x hb_pos ha

/-- **Gårding's cone convexity theorem (closed cone)**: `N_e(p)` is convex. -/
theorem IsHyperbolicIn.convex_hyperbolicNonnegCone {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    Convex ℝ (hyperbolicNonnegCone p e) := by
  rw [hp.hyperbolicNonnegCone_eq_closure]
  exact hp.convex_hyperbolicPosCone.closure

/-- Adding a vector in the closed hyperbolicity cone `hyperbolicNonnegCone p e` to a vector in
the open Gårding cone `hyperbolicPosCone p e` stays in `hyperbolicPosCone p e`. -/
theorem IsHyperbolicIn.add_mem_hyperbolicPosCone_of_nonneg {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e x y : ι → ℝ} (hp : p.IsHyperbolicIn n e)
    (hx : x ∈ hyperbolicPosCone p e) (hy : y ∈ hyperbolicNonnegCone p e) :
    x + y ∈ hyperbolicPosCone p e := by
  have hpx : p.IsHyperbolicIn n x := hp.of_mem_hyperbolicPosCone hx
  have hy_x : y ∈ hyperbolicNonnegCone p x := by rwa [hp.hyperbolicNonnegCone_eq hx]
  rw [← hp.hyperbolicPosCone_eq hx, add_comm]
  simpa using hpx.smul_add_smul_mem_hyperbolicPosCone_of_nonneg hy_x zero_le_one one_pos

/-- The closed hyperbolicity cone `hyperbolicNonnegCone p e` is closed under nonnegative scalar
multiplication. -/
theorem IsHyperbolicIn.smul_mem_hyperbolicNonnegCone {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    {e x : ι → ℝ} (hp : p.IsHyperbolicIn n e) (hx : x ∈ hyperbolicNonnegCone p e)
    {c : ℝ} (hc : 0 ≤ c) : c • x ∈ hyperbolicNonnegCone p e := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, mem_hyperbolicNonnegCone_iff]
    intro r hr
    have hev : (hyperbolicLinePoly p e 0).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [eval_hyperbolicLinePoly] at hev
    have hsc : (fun i : ι ↦ (((0 : ι → ℝ) i : ℝ) : ℂ) - (e i : ℂ) * r) =
        (-r) • fun i ↦ (e i : ℂ) := by
      ext i; simp; ring
    rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous] at hev
    rcases eq_or_ne n 0 with rfl | _
    · simp [hp.eval_dir_ne_zero] at hev
    · have hr0 : -r = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev).resolve_right hp.eval_dir_ne_zero)
      simp [neg_eq_zero.mp hr0]
  · rw [mem_hyperbolicNonnegCone_iff]
    intro r hr
    have hev : (hyperbolicLinePoly p e (c • x)).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [eval_hyperbolicLinePoly] at hev
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hsc : (fun i ↦ (((c • x) i : ℂ) - (e i : ℂ) * r)) =
        (c : ℂ) • fun i ↦ (x i : ℂ) - (e i : ℂ) * (r * (c : ℂ)⁻¹) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; field_simp [hcC]
    rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous] at hev
    have hev' : (hyperbolicLinePoly p e x).eval (r * (c : ℂ)⁻¹) = 0 := by
      rw [eval_hyperbolicLinePoly]
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero n hcC)
    have hnn := mem_hyperbolicNonnegCone_iff.mp hx _
      ((Polynomial.mem_roots (hp.hyperbolicLinePoly_ne_zero x)).mpr hev')
    have hre_eq : (r * (c : ℂ)⁻¹).re = r.re * c⁻¹ := by
      rw [← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, mul_comm]
    rw [hre_eq] at hnn
    exact nonneg_of_mul_nonneg_left hnn (inv_pos.mpr hc_pos)

/-- The closed hyperbolicity cone `hyperbolicNonnegCone p e` is closed under vector addition. -/
theorem IsHyperbolicIn.add_mem_hyperbolicNonnegCone {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e x y : ι → ℝ} (hp : p.IsHyperbolicIn n e)
    (hx : x ∈ hyperbolicNonnegCone p e) (hy : y ∈ hyperbolicNonnegCone p e) :
    x + y ∈ hyperbolicNonnegCone p e := by
  have hmid := hp.convex_hyperbolicNonnegCone hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  have h2 := hp.smul_mem_hyperbolicNonnegCone hmid (c := 2) (by norm_num)
  simpa [smul_add, smul_smul] using h2

/-! ### 4. Bridge between H-stability and Gårding hyperbolicity -/

/-- Equivalence between homogeneous H-stability and hyperbolicity in direction `1` with the open
positive orthant contained in the Gårding cone `C_1(p)`. -/
theorem IsHomogeneous.isHStable_iff_isHyperbolicIn_one {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} (hp_hom : p.IsHomogeneous n) :
    p.IsHStable ↔
      p.IsHyperbolicIn n (fun _ ↦ 1) ∧
        {x : ι → ℝ | ∀ i, 0 < x i} ⊆ hyperbolicPosCone p (fun _ ↦ 1) := by
  cases nonempty_fintype ι
  rw [hp_hom.isHStable_iff_pos_roots_dirDiffPoly]
  constructor
  · rintro ⟨hne_pos, hroots_pos⟩
    have he1 : eval (fun _ : ι ↦ ((1 : ℝ) : ℂ)) p ≠ 0 := hne_pos _ fun _ ↦ one_pos
    have hhyp : p.IsHyperbolicIn n (fun _ ↦ 1) := by
      rw [isHyperbolicIn_def]
      refine ⟨hp_hom, he1, fun x z hz ↦ ?_⟩
      obtain ⟨c, _, hxc_pos⟩ :=
        show ∃ c : ℝ, 0 < c ∧ ∀ i : ι, 0 < x i + c * 1 by
          by_cases hemp : IsEmpty ι
          · exact ⟨1, one_pos, fun i ↦ hemp.elim i⟩
          · rw [not_isEmpty_iff] at hemp
            let B := univ.sup' univ_nonempty fun i ↦ |x i|
            refine ⟨B + 1, lt_of_le_of_lt ((abs_nonneg _).trans
              (le_sup' (fun i ↦ |x i|) (mem_univ (Classical.arbitrary ι)))) (by linarith),
              fun i ↦ ?_⟩
            have hle := le_sup' (fun j ↦ |x j|) (mem_univ i)
            nlinarith [neg_abs_le (x i)]
      have hroot_shift : (dirDiffPoly p (fun _ ↦ 1) (fun i ↦ x i + c * 1)).eval (z + c) = 0 := by
        rw [eval_dirDiffPoly]; rw [eval_hyperbolicLinePoly] at hz
        have hsc : (fun i : ι ↦ ((1 : ℝ) : ℂ) * (z + (c : ℂ)) - ((x i + c * 1 : ℝ) : ℂ)) =
            (-1 : ℂ) • fun i ↦ (x i : ℂ) - ((1 : ℝ) : ℂ) * z := by
          ext i; simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
            Pi.smul_apply, smul_eq_mul]; ring
        rw [hsc, eval_smul_of_isHomogeneous hp_hom, hz, mul_zero]
      have hQ_ne : dirDiffPoly p (fun _ ↦ 1) (fun i ↦ x i + c * 1) ≠ 0 := by
        intro h0
        have := hp_hom.coeff_dirDiffPoly_top (fun _ ↦ 1) (fun i ↦ x i + c * 1)
        rw [h0, Polynomial.coeff_zero] at this
        exact he1 this.symm
      have him := (hroots_pos _ _ (fun _ ↦ one_pos) hxc_pos _
        ((Polynomial.mem_roots hQ_ne).mpr hroot_shift)).1
      simpa using him
    refine ⟨hhyp, fun x hx ↦ mem_hyperbolicPosCone_iff.mpr fun r hr ↦ ?_⟩
    have hr0 : (hyperbolicLinePoly p (fun _ ↦ 1) x).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have hdir0 : (dirDiffPoly p (fun _ ↦ 1) x).eval r = 0 := by
      rw [eval_dirDiffPoly]; rw [eval_hyperbolicLinePoly] at hr0
      have hsc : (fun i : ι ↦ ((1 : ℝ) : ℂ) * r - (x i : ℂ)) =
          (-1 : ℂ) • fun i ↦ (x i : ℂ) - ((1 : ℝ) : ℂ) * r := by ext i; simp
      rw [hsc, eval_smul_of_isHomogeneous hp_hom, hr0, mul_zero]
    have hQ_ne : dirDiffPoly p (fun _ ↦ 1) x ≠ 0 := by
      intro h0
      have := hp_hom.coeff_dirDiffPoly_top (fun _ ↦ 1) x
      rw [h0, Polynomial.coeff_zero] at this
      exact he1 this.symm
    exact (hroots_pos _ x (fun _ ↦ one_pos) hx r ((Polynomial.mem_roots hQ_ne).mpr hdir0)).2
  · rintro ⟨hhyp, hsub⟩
    refine ⟨fun x hx ↦ hhyp.eval_ne_zero_of_mem_hyperbolicPosCone (hsub hx), ?_⟩
    intro x y hx hy z hz
    have hpx : p.IsHyperbolicIn n x := hhyp.of_mem_hyperbolicPosCone (hsub hx)
    have hy_x : y ∈ hyperbolicPosCone p x := by
      rw [hhyp.hyperbolicPosCone_eq (hsub hx)]
      exact hsub hy
    have hz0 : (dirDiffPoly p x y).eval z = 0 := Polynomial.isRoot_of_mem_roots hz
    have hlp0 : (hyperbolicLinePoly p x y).eval z = 0 := by
      rw [eval_hyperbolicLinePoly]; rw [eval_dirDiffPoly] at hz0
      have hsc : (fun i ↦ (y i : ℂ) - (x i : ℂ) * z) =
          (-1 : ℂ) • fun i ↦ (x i : ℂ) * z - (y i : ℂ) := by ext i; simp
      rw [hsc, eval_smul_of_isHomogeneous hp_hom, hz0, mul_zero]
    exact ⟨hpx.im_eq_zero_of_eval_eq_zero y hlp0,
      mem_hyperbolicPosCone_iff.mp hy_x z
        ((Polynomial.mem_roots (hpx.hyperbolicLinePoly_ne_zero y)).mpr hlp0)⟩

/-- If `p` is homogeneous of
degree `n`, H-stable, and satisfies `p(e_i) ≠ 0` on every standard basis vector `e_i`, then `p` is
strongly H-stable. -/
theorem IsHomogeneous.isStronglyHStable_of_isHStable_of_eval_single_ne_zero
    {ι : Type*} [Finite ι] [DecidableEq ι] {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp_hom : p.IsHomogeneous n) (hp : p.IsHStable)
    (hbasis : ∀ i : ι, eval (fun j ↦ if j = i then (1 : ℂ) else 0) p ≠ 0) :
    p.IsStronglyHStable := by
  cases nonempty_fintype ι
  rw [isStronglyHStable_iff]
  refine ⟨hp.ne_zero, fun z hz_nn ⟨i₀, hi₀⟩ ↦ ?_⟩
  obtain ⟨hhyp, hsub⟩ := hp_hom.isHStable_iff_isHyperbolicIn_one.mp hp
  have hbasis_cone : ∀ i : ι, (fun j ↦ if j = i then (1 : ℝ) else 0) ∈
      hyperbolicPosCone p (fun _ ↦ 1) := by
    intro i
    have hnn_cone : (fun j ↦ if j = i then (1 : ℝ) else 0) ∈
        hyperbolicNonnegCone p (fun _ ↦ 1) := by
      rw [hhyp.hyperbolicNonnegCone_eq_closure, mem_closure_iff_seq_limit]
      refine ⟨fun m : ℕ ↦ fun j ↦ (if j = i then (1 : ℝ) else 0) + 1 / ((m : ℝ) + 1),
        fun m ↦ hsub fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i
        · simp only [hji, ↓reduceIte]; positivity
        · simp only [hji, ↓reduceIte]; positivity
      · refine tendsto_pi_nhds.mpr fun j ↦ ?_
        have hlim := (tendsto_const_nhds (x := if j = i then (1 : ℝ) else 0)).add
          tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at hlim
    refine hhyp.mem_hyperbolicPosCone_iff_mem_nonneg_and_eval_ne_zero.mpr ⟨hnn_cone, ?_⟩
    have hpt : (fun j : ι ↦ ((if j = i then (1 : ℝ) else 0 : ℝ) : ℂ)) =
        fun j ↦ if j = i then (1 : ℂ) else 0 := by
      ext j; by_cases hji : j = i <;> simp [hji]
    rw [hpt]; exact hbasis i
  set x : ι → ℝ := fun j ↦ (z j).re
  have hx_decomp : x = x i₀ • (fun j ↦ if j = i₀ then (1 : ℝ) else 0) +
      ∑ i ∈ univ.erase i₀, x i • (fun j ↦ if j = i then (1 : ℝ) else 0) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    by_cases hj : j = i₀
    · subst hj
      simp only [↓reduceIte, mul_one]
      rw [sum_eq_zero (fun k hk ↦ by simp [(mem_erase.mp hk).1.symm]), add_zero]
    · simp only [hj, ↓reduceIte, mul_zero, zero_add]
      rw [sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hnot; exact absurd (mem_erase.mpr ⟨hj, mem_univ j⟩) hnot
  have hrest_nn : (∑ i ∈ univ.erase i₀, x i • (fun j ↦ if j = i then (1 : ℝ) else 0)) ∈
      hyperbolicNonnegCone p (fun _ ↦ 1) := by
    have hsum_mem : ∀ S : Finset ι,
        (∑ i ∈ S, x i • (fun j ↦ if j = i then (1 : ℝ) else 0)) ∈
          hyperbolicNonnegCone p (fun _ ↦ 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simpa using hhyp.smul_mem_hyperbolicNonnegCone
          (hyperbolicPosCone_subset_hyperbolicNonnegCone _ _ hhyp.self_mem_hyperbolicPosCone)
          le_rfl
      | insert a T ha ihT =>
        rw [sum_insert ha]
        exact hhyp.add_mem_hyperbolicNonnegCone
          (hhyp.smul_mem_hyperbolicNonnegCone
            (hyperbolicPosCone_subset_hyperbolicNonnegCone _ _ (hbasis_cone a)) (hz_nn a)) ihT
    exact hsum_mem (univ.erase i₀)
  have hx_pos : x ∈ hyperbolicPosCone p (fun _ ↦ 1) := by
    rw [hx_decomp]
    exact hhyp.add_mem_hyperbolicPosCone_of_nonneg
      (by simpa using hhyp.smul_add_smul_mem_hyperbolicPosCone (hbasis_cone i₀) hi₀ le_rfl)
      hrest_nn
  have hx_ne : eval (fun j ↦ (x j : ℂ)) p ≠ 0 :=
    hhyp.eval_ne_zero_of_mem_hyperbolicPosCone hx_pos
  have hnorm_le := hp_hom.norm_eval_ge_norm_eval_re_of_isHStable hp hz_nn
  intro h0
  rw [h0, norm_zero] at hnorm_le
  exact hx_ne (norm_le_zero_iff.mp hnorm_le)

/-! ### 5. Lineality space (`hyperbolicNullSubspace`), translation, and orthogonal projection -/

/-- The *lineality subspace* (null subspace `Null_p`) of `p : MvPolynomial ι ℂ`, consisting of all
real vectors `v : ι → ℝ` along whose real span `p` is translation-invariant over `ℂ`. -/
def hyperbolicNullSubspace {ι : Type*} (p : MvPolynomial ι ℂ) : Submodule ℝ (ι → ℝ) where
  carrier := {v : ι → ℝ | ∀ t : ℝ, ∀ z : ι → ℂ,
    eval (fun i ↦ z i + ((t * v i : ℝ) : ℂ)) p = eval z p}
  zero_mem' t z := by simp
  add_mem' {u v} hu hv t z := by
    have hvec : (fun i ↦ z i + ((t * (u + v) i : ℝ) : ℂ)) =
        fun i ↦ (z i + ((t * u i : ℝ) : ℂ)) + ((t * v i : ℝ) : ℂ) := by
      ext i; simp [mul_add, add_assoc]
    rw [hvec, hv t, hu t]
  smul_mem' c v hv t z := by
    have hvec : (fun i ↦ z i + ((t * (c • v) i : ℝ) : ℂ)) =
        fun i ↦ z i + (((t * c) * v i : ℝ) : ℂ) := by
      ext i; simp [mul_assoc]
    rw [hvec, hv (t * c)]

/-- Unfolding characterization of membership in `MvPolynomial.hyperbolicNullSubspace`. -/
theorem mem_hyperbolicNullSubspace_def {ι : Type*} {p : MvPolynomial ι ℂ} {v : ι → ℝ} :
    v ∈ p.hyperbolicNullSubspace ↔
      ∀ t : ℝ, ∀ z : ι → ℂ, eval (fun i ↦ z i + ((t * v i : ℝ) : ℂ)) p = eval z p := by rfl

/-- Translating a complex evaluation point `z` by a real vector `v ∈ p.hyperbolicNullSubspace`
leaves `eval z p` unchanged. -/
theorem eval_add_of_mem_hyperbolicNullSubspace {ι : Type*} {p : MvPolynomial ι ℂ} {v : ι → ℝ}
    (hv : v ∈ p.hyperbolicNullSubspace) (z : ι → ℂ) :
    eval (fun i ↦ z i + (v i : ℂ)) p = eval z p := by
  simpa using hv 1 z

/-- Translation invariance on `ι → ℝ` characterizes membership in `p.hyperbolicNullSubspace`. -/
theorem mem_hyperbolicNullSubspace_iff_eval_real_add {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {v : ι → ℝ} :
    v ∈ p.hyperbolicNullSubspace ↔
      ∀ x : ι → ℝ, eval (fun i ↦ ((x i + v i : ℝ) : ℂ)) p = eval (fun i ↦ (x i : ℂ)) p := by
  refine ⟨fun hv x ↦ by simpa [Complex.ofReal_add] using hv 1 (fun i ↦ (x i : ℂ)), fun h t ↦ ?_⟩
  have hnat : ∀ (m : ℕ) (x : ι → ℝ),
      eval (fun i ↦ ((x i + (m : ℝ) * v i : ℝ) : ℂ)) p = eval (fun i ↦ (x i : ℂ)) p := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ihm =>
      intro x
      have heq : (fun i ↦ ((x i + ((m + 1 : ℕ) : ℝ) * v i : ℝ) : ℂ)) =
          fun i ↦ (((x i + (m : ℝ) * v i) + v i : ℝ) : ℂ) := by
        ext i; push_cast; ring_nf
      rw [heq, h (fun i ↦ x i + (m : ℝ) * v i), ihm x]
  have hreal_t : ∀ x : ι → ℝ,
      eval (fun i ↦ ((x i + t * v i : ℝ) : ℂ)) p = eval (fun i ↦ (x i : ℂ)) p := by
    intro x
    set P : Polynomial ℂ := aeval (fun i ↦ Polynomial.C (x i : ℂ) +
      Polynomial.C (v i : ℂ) * Polynomial.X) p - Polynomial.C (eval (fun i ↦ (x i : ℂ)) p)
    have hP_eval : ∀ w : ℂ, P.eval w =
        eval (fun i ↦ (x i : ℂ) + (v i : ℂ) * w) p - eval (fun i ↦ (x i : ℂ)) p := fun w ↦ by
      dsimp [P]; rw [Polynomial.eval_sub, Polynomial.eval_C]; congr 1
      have hall : ∀ f : MvPolynomial ι ℂ,
          (aeval (fun i ↦ Polynomial.C (x i : ℂ) + Polynomial.C (v i : ℂ) * Polynomial.X) f).eval w
            = eval (fun i ↦ (x i : ℂ) + (v i : ℂ) * w) f := fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, h₁, h₂, map_add]
        | mul_X f₁ i h₁ =>
          rw [map_mul, aeval_X, Polynomial.eval_mul, h₁, map_mul, eval_X,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
      exact hall p
    have hP0 : P = 0 := by
      by_contra hPne
      have hinf : (Set.range (fun m : ℕ ↦ (m : ℂ))).Infinite :=
        Set.infinite_range_of_injective Nat.cast_injective
      refine hinf (P.roots.toFinset.finite_toSet.subset ?_)
      rintro _ ⟨m, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
        Polynomial.IsRoot.def, hP_eval, sub_eq_zero]
      have hpt : (fun i ↦ (x i : ℂ) + (v i : ℂ) * (m : ℂ)) =
          fun i ↦ ((x i + (m : ℝ) * v i : ℝ) : ℂ) := by ext i; push_cast; ring
      rw [hpt]; exact hnat m x
    have ht0 := congrArg (fun Q : Polynomial ℂ ↦ Q.eval (t : ℂ)) hP0
    rw [Polynomial.eval_zero, hP_eval, sub_eq_zero] at ht0
    have hpt : (fun i ↦ ((x i + t * v i : ℝ) : ℂ)) =
        fun i ↦ (x i : ℂ) + (v i : ℂ) * (t : ℂ) := by ext i; push_cast; ring
    rw [hpt]; exact ht0
  set diffPoly : MvPolynomial ι ℂ :=
    aeval (fun i ↦ X i + C ((t * v i : ℝ) : ℂ)) p - p
  have hdiff_ev : ∀ z : ι → ℂ, eval z diffPoly =
      eval (fun i ↦ z i + ((t * v i : ℝ) : ℂ)) p - eval z p := fun z ↦ by
    dsimp [diffPoly]; rw [map_sub]; congr 1
    have hall : ∀ f : MvPolynomial ι ℂ,
        eval z (aeval (fun i ↦ X i + C ((t * v i : ℝ) : ℂ)) f) =
          eval (fun i ↦ z i + ((t * v i : ℝ) : ℂ)) f := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
      | mul_X f₁ i h₁ =>
        rw [map_mul, aeval_X, map_mul, h₁, map_mul, eval_X, map_add, eval_X, eval_C]
    exact hall p
  have hdiff0 : diffPoly = 0 := by
    classical
    set dR : MvPolynomial ι ℝ := ∑ s ∈ diffPoly.support, monomial s (diffPoly.coeff s).re
    set dI : MvPolynomial ι ℝ := ∑ s ∈ diffPoly.support, monomial s (diffPoly.coeff s).im
    have hdR : ∀ x : ι → ℝ, eval x dR = (eval (fun i ↦ (x i : ℂ)) diffPoly).re := fun x ↦ by
      dsimp [dR]; rw [map_sum, eval_eq, Complex.re_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [eval_monomial, Finsupp.prod]
      have hpr : (∏ i ∈ s.support, ((x i : ℂ)) ^ s i) = ((∏ i ∈ s.support, x i ^ s i : ℝ) : ℂ) := by
        norm_cast
      rw [hpr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hdI : ∀ x : ι → ℝ, eval x dI = (eval (fun i ↦ (x i : ℂ)) diffPoly).im := fun x ↦ by
      dsimp [dI]; rw [map_sum, eval_eq, Complex.im_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [eval_monomial, Finsupp.prod]
      have hpr : (∏ i ∈ s.support, ((x i : ℂ)) ^ s i) = ((∏ i ∈ s.support, x i ^ s i : ℝ) : ℂ) := by
        norm_cast
      rw [hpr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hx0 : ∀ x : ι → ℝ, eval (fun i ↦ (x i : ℂ)) diffPoly = 0 := fun x ↦ by
      rw [hdiff_ev, sub_eq_zero]; simpa [Complex.ofReal_add] using hreal_t x
    have hdR0 : dR = 0 := eq_zero_of_eval_real_eq_zero fun x ↦ by simp [hdR x, hx0 x]
    have hdI0 : dI = 0 := eq_zero_of_eval_real_eq_zero fun x ↦ by simp [hdI x, hx0 x]
    ext s
    by_cases hs : s ∈ diffPoly.support
    · have hr0 := congrArg (fun f : MvPolynomial ι ℝ ↦ f.coeff s) hdR0
      have hi0 := congrArg (fun f : MvPolynomial ι ℝ ↦ f.coeff s) hdI0
      simp only [dR, dI, coeff_sum, coeff_monomial, sum_ite_eq', hs, ↓reduceIte,
        show (0 : MvPolynomial ι ℝ).coeff s = 0 from rfl] at hr0 hi0
      exact Complex.ext hr0 hi0
    · exact notMem_support_iff.mp hs
  intro z
  have := congrArg (eval z) hdiff0
  rwa [hdiff_ev, map_zero, sub_eq_zero] at this

private lemma eval_eq_zero_of_isOpen_vanish {ι : Type*} [Finite ι] {U : Set (ι → ℝ)} {e : ι → ℝ}
    {g : MvPolynomial ι ℝ} (hU : IsOpen U) (he : e ∈ U) (hvan : ∀ d ∈ U, eval d g = 0) :
    ∀ x : ι → ℝ, eval x g = 0 := by
  cases nonempty_fintype ι
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU e he
  intro x
  set P : Polynomial ℝ := aeval (fun i ↦ Polynomial.C (e i) +
    Polynomial.C (x i - e i) * Polynomial.X) g
  have hP_ev : ∀ s : ℝ, P.eval s = eval (fun i ↦ e i + (x i - e i) * s) g := fun s ↦ by
    dsimp [P]
    have hall : ∀ f : MvPolynomial ι ℝ,
        (aeval (fun i ↦ Polynomial.C (e i) + Polynomial.C (x i - e i) * Polynomial.X) f).eval s =
          eval (fun i ↦ e i + (x i - e i) * s) f := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, h₁, h₂, map_add]
      | mul_X f₁ i h₁ =>
        rw [map_mul, aeval_X, Polynomial.eval_mul, h₁, map_mul, eval_X,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
    exact hall g
  have hP0 : P = 0 := by
    by_contra hPne
    set M : ℝ := ‖x - e‖ + 1
    have hM_pos : 0 < M := by positivity
    have hseq_mem : ∀ m : ℕ, (δ / (2 * M * ((m : ℝ) + 1))) ∈ (P.roots.toFinset : Set ℝ) := by
      intro m
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
        Polynomial.IsRoot.def, hP_ev]
      set sm : ℝ := δ / (2 * M * ((m : ℝ) + 1))
      have hsm_pos : 0 < sm := by positivity
      apply hvan _ (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      have hvec_eq : (fun i ↦ e i + (x i - e i) * sm) - e = sm • (x - e) := by
        ext i; simp [mul_comm]
      rw [hvec_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hsm_pos]
      have h1 : sm * ‖x - e‖ ≤ sm * M :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hsm_pos.le
      have h2 : sm * M ≤ δ / 2 := by
        dsimp [sm]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hle_div : δ / (2 * M * ((m : ℝ) + 1)) * M = (δ / 2) / ((m : ℝ) + 1) := by
          field_simp [hM_pos.ne']
        rw [hle_div]
        exact div_le_self (by positivity) hm1
      linarith
    have hinj : Function.Injective (fun m : ℕ ↦ δ / (2 * M * ((m : ℝ) + 1))) := by
      intro m₁ m₂ heq_m
      have hne1 : 2 * M * ((m₁ : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : 2 * M * ((m₂ : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hδ_pos.ne', hne1, hne2] at heq_m
      exact Nat.cast_injective (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
    exact (Set.infinite_range_of_injective hinj)
      (P.roots.toFinset.finite_toSet.subset (Set.range_subset_iff.mpr hseq_mem))
  have h1 := congrArg (fun Q : Polynomial ℝ ↦ Q.eval 1) hP0
  rw [Polynomial.eval_zero, hP_ev] at h1
  simpa using h1

/-- For every `e`-hyperbolic
polynomial `p`, `Null_p = N_e(p) ∩ (-N_e(p))`. -/
theorem IsHyperbolicIn.coe_hyperbolicNullSubspace_eq_inter_cones {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e : ι → ℝ} (hp : p.IsHyperbolicIn n e) :
    (p.hyperbolicNullSubspace : Set (ι → ℝ)) =
      hyperbolicNonnegCone p e ∩ -hyperbolicNonnegCone p e := by
  ext v
  simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_neg]
  constructor
  · intro hv
    have hroots0 : ∀ u : ι → ℝ, u ∈ p.hyperbolicNullSubspace →
        ∀ r ∈ (hyperbolicLinePoly p e u).roots, r.re = 0 := by
      intro u hu r hr
      by_contra hr_ne
      have hev0 : (hyperbolicLinePoly p e u).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      have him : r.im = 0 := hp.im_eq_zero_of_eval_eq_zero u hev0
      have hreq : r = (r.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hreq, eval_hyperbolicLinePoly] at hev0
      have htrans : eval (fun i ↦ (u i : ℂ) - (e i : ℂ) * (r.re : ℂ)) p =
          eval (fun i ↦ -(e i : ℂ) * (r.re : ℂ)) p := by
        have h1 := hu 1 (fun i ↦ -(e i : ℂ) * (r.re : ℂ))
        have hpt : (fun i ↦ (u i : ℂ) - (e i : ℂ) * (r.re : ℂ)) =
            fun i ↦ -(e i : ℂ) * (r.re : ℂ) + ((1 * u i : ℝ) : ℂ) := by ext i; simp; ring
        rw [hpt]; exact h1
      rw [htrans] at hev0
      have hsc : (fun i ↦ -(e i : ℂ) * (r.re : ℂ)) = (-(r.re : ℂ)) • fun i ↦ (e i : ℂ) := by
        ext i; simp; ring
      rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous] at hev0
      have hr0 : -(r.re : ℂ) = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev0).resolve_right hp.eval_dir_ne_zero)
      exact hr_ne (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hr0))
    exact ⟨mem_hyperbolicNonnegCone_iff.mpr fun r hr ↦ (hroots0 v hv r hr).ge,
      mem_hyperbolicNonnegCone_iff.mpr fun r hr ↦
        (hroots0 (-v) (p.hyperbolicNullSubspace.neg_mem hv) r hr).ge⟩
  · rintro ⟨hv_nn, hneg_nn⟩
    have hv_roots0 : ∀ r ∈ (hyperbolicLinePoly p e v).roots, r = 0 := by
      intro r hr
      have hev0 : (hyperbolicLinePoly p e v).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      have him : r.im = 0 := hp.im_eq_zero_of_eval_eq_zero v hev0
      have hge : 0 ≤ r.re := mem_hyperbolicNonnegCone_iff.mp hv_nn r hr
      have hneg_ev : (hyperbolicLinePoly p e (-v)).eval (-r) = 0 := by
        rw [eval_hyperbolicLinePoly]; rw [eval_hyperbolicLinePoly] at hev0
        have hsc : (fun i ↦ ((-v) i : ℂ) - (e i : ℂ) * (-r)) =
            (-1 : ℂ) • fun i ↦ (v i : ℂ) - (e i : ℂ) * r := by ext i; simp; ring
        rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous, hev0, mul_zero]
      have hmem_neg := (Polynomial.mem_roots (hp.hyperbolicLinePoly_ne_zero (-v))).mpr hneg_ev
      have hle : r.re ≤ 0 := by
        have := mem_hyperbolicNonnegCone_iff.mp hneg_nn (-r) hmem_neg
        simp only [Complex.neg_re] at this; linarith
      exact Complex.ext (le_antisymm hle hge) him
    have hd_trans : ∀ d ∈ hyperbolicPosCone p e,
        eval (fun i ↦ ((d i + v i : ℝ) : ℂ)) p = eval (fun i ↦ (d i : ℂ)) p := by
      intro d hd
      have hpd : p.IsHyperbolicIn n d := hp.of_mem_hyperbolicPosCone hd
      have hv_d : v ∈ hyperbolicNonnegCone p d := by rwa [hp.hyperbolicNonnegCone_eq hd]
      have hnv_d : -v ∈ hyperbolicNonnegCone p d := by rwa [hp.hyperbolicNonnegCone_eq hd]
      set Pd := hyperbolicLinePoly p d v
      have hPd_roots : ∀ r ∈ Pd.roots, r = 0 := by
        intro r hr
        have hev0 : Pd.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
        have him : r.im = 0 := hpd.im_eq_zero_of_eval_eq_zero v hev0
        have hge : 0 ≤ r.re := mem_hyperbolicNonnegCone_iff.mp hv_d r hr
        have hneg_ev : (hyperbolicLinePoly p d (-v)).eval (-r) = 0 := by
          rw [eval_hyperbolicLinePoly]; rw [eval_hyperbolicLinePoly] at hev0
          have hsc : (fun i ↦ ((-v) i : ℂ) - (d i : ℂ) * (-r)) =
              (-1 : ℂ) • fun i ↦ (v i : ℂ) - (d i : ℂ) * r := by ext i; simp; ring
          rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous, hev0, mul_zero]
        have hle : r.re ≤ 0 := by
          have := mem_hyperbolicNonnegCone_iff.mp hnv_d (-r)
            ((Polynomial.mem_roots (hpd.hyperbolicLinePoly_ne_zero (-v))).mpr hneg_ev)
          simp only [Complex.neg_re] at this; linarith
        exact Complex.ext (le_antisymm hle hge) him
      have hPd_card : Pd.roots.card = n := by
        rw [IsAlgClosed.card_roots_eq_natDegree, hpd.natDegree_hyperbolicLinePoly]
      have hPd_eq : Pd = Polynomial.C ((-1 : ℂ) ^ n * eval (fun i ↦ (d i : ℂ)) p) *
          Polynomial.X ^ n := by
        conv_lhs => rw [(IsAlgClosed.splits Pd).eq_prod_roots, hpd.leadingCoeff_hyperbolicLinePoly]
        congr 1
        have hmset : (Pd.roots.map fun r ↦ Polynomial.X - Polynomial.C r) =
            Multiset.replicate n Polynomial.X := by
          rw [← hPd_card]
          have hmc : Pd.roots.map (fun _ ↦ (Polynomial.X : Polynomial ℂ)) =
              Multiset.replicate Pd.roots.card Polynomial.X := by simp
          rw [← hmc]
          exact Multiset.map_congr rfl fun r hr ↦ by simp [hPd_roots r hr]
        rw [hmset, Multiset.prod_replicate]
      have hev_neg1 := congrArg (fun Q : Polynomial ℂ ↦ Q.eval (-1)) hPd_eq
      dsimp [Pd] at hev_neg1
      rw [eval_hyperbolicLinePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] at hev_neg1
      have h1 : (-1 : ℂ) ^ n * eval (fun i ↦ (d i : ℂ)) p * (-1 : ℂ) ^ n =
          eval (fun i ↦ (d i : ℂ)) p := by
        have : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℂ) ^ n * eval (fun i ↦ (d i : ℂ)) p * (-1 : ℂ) ^ n
            = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * eval (fun i ↦ (d i : ℂ)) p := by ring
          _ = _ := by rw [this, one_mul]
      rw [h1] at hev_neg1
      have hpt : (fun i ↦ ((d i + v i : ℝ) : ℂ)) =
          fun i ↦ (v i : ℂ) - (d i : ℂ) * (-1 : ℂ) := by ext i; push_cast; ring
      rwa [hpt]
    rw [mem_hyperbolicNullSubspace_iff_eval_real_add]
    obtain ⟨q, _, _, heq⟩ := hp.exists_real_homog_normalized
    set g : MvPolynomial ι ℝ := aeval (fun i ↦ X i + C (v i)) q - q
    have hg_ev : ∀ x : ι → ℝ, eval x g = eval (x + v) q - eval x q := fun x ↦ by
      dsimp [g]; rw [map_sub]; congr 1
      have hall : ∀ f : MvPolynomial ι ℝ,
          eval x (aeval (fun i ↦ X i + C (v i)) f) = eval (x + v) f := fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
        | mul_X f₁ i h₁ =>
          rw [map_mul, aeval_X, map_mul, h₁, map_mul, eval_X, map_add, eval_X, eval_C,
            Pi.add_apply]
      exact hall q
    have hg_cone : ∀ d ∈ hyperbolicPosCone p e, eval d g = 0 := by
      intro d hd
      rw [hg_ev, sub_eq_zero]
      have h1 := congrArg (eval (fun i ↦ (((d + v) i : ℝ) : ℂ))) heq
      have h2 := congrArg (eval (fun i ↦ (d i : ℂ))) heq
      rw [map_mul, eval_C, eval_map_ofReal] at h1 h2
      have hdv : (fun i ↦ (((d + v) i : ℝ) : ℂ)) = fun i ↦ ((d i + v i : ℝ) : ℂ) := rfl
      rw [hdv, hd_trans d hd] at h1
      exact Complex.ofReal_injective (h1.symm.trans h2)
    have hg0 : ∀ x : ι → ℝ, eval x g = 0 :=
      eval_eq_zero_of_isOpen_vanish hp.isOpen_hyperbolicPosCone hp.self_mem_hyperbolicPosCone
        hg_cone
    intro x
    have hqx : eval (x + v) q = eval x q := sub_eq_zero.mp (hg_ev x ▸ hg0 x)
    have hp_eq : p = C (eval (fun i ↦ (e i : ℂ)) p) * q.map (algebraMap ℝ ℂ) := by
      rw [← heq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hp.eval_dir_ne_zero, C_1, one_mul]
    have hdv_x : (fun i ↦ ((x i + v i : ℝ) : ℂ)) = fun i ↦ (((x + v) i : ℝ) : ℂ) := rfl
    rw [hdv_x, hp_eq, map_mul, map_mul, eval_C, eval_C, eval_map_ofReal, eval_map_ofReal, hqx]

/-- Let `K_L2` be the image of
`p.hyperbolicNullSubspace` in `EuclideanSpace ℝ ι`. Then `p` is invariant under orthogonal
projection onto `K_L2ᗮ`. -/
theorem eval_orthComplProj_hyperbolicNullSubspace {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) (u : EuclideanSpace ℝ ι) :
    let K : Submodule ℝ (EuclideanSpace ℝ ι) :=
      p.hyperbolicNullSubspace.map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
    eval (fun i ↦ (((Kᗮ.starProjection u).ofLp i : ℝ) : ℂ)) p =
      eval (fun i ↦ ((u.ofLp i : ℝ) : ℂ)) p := by
  intro K
  have hsum : (K.starProjection u : EuclideanSpace ℝ ι) + (Kᗮ.starProjection u : EuclideanSpace ℝ ι)
      = u := by
    simp
  have hmemK : (K.starProjection u : EuclideanSpace ℝ ι) ∈ K :=
    Submodule.starProjection_apply_mem K u
  rcases hmemK with ⟨v, hv, hv_eq⟩
  have hv_ofLp : ((K.starProjection u : EuclideanSpace ℝ ι)).ofLp = v := by
    rw [← hv_eq]; rfl
  have hu_eq : (fun i ↦ ((u.ofLp i : ℝ) : ℂ)) =
      fun i ↦ (((Kᗮ.starProjection u).ofLp i : ℝ) : ℂ) + (v i : ℂ) := by
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ ι ↦ w.ofLp i) hsum
    simp only [WithLp.ofLp_add, Pi.add_apply, hv_ofLp] at hi
    rw [← hi]; push_cast; ring
  rw [hu_eq, eval_add_of_mem_hyperbolicNullSubspace hv]

/-- **Repeated-root null vector**: if `p` is `e`-hyperbolic of degree `n`, `y ∈ C_e(p)`, and
`dirDiffPoly p y x = C c * (X - C a) ^ n` for `a : ℝ`, then
`x - a • y ∈ p.hyperbolicNullSubspace`. -/
theorem IsHyperbolicIn.sub_smul_mem_hyperbolicNullSubspace_of_eq_pow {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} {e y x : ι → ℝ} {a : ℝ} {c : ℂ}
    (hp : p.IsHyperbolicIn n e) (hy : y ∈ hyperbolicPosCone p e)
    (hpow : dirDiffPoly p y x = Polynomial.C c * (Polynomial.X - Polynomial.C (a : ℂ)) ^ n) :
    x - a • y ∈ p.hyperbolicNullSubspace := by
  have hpy : p.IsHyperbolicIn n y := hp.of_mem_hyperbolicPosCone hy
  have hc_ne : c ≠ 0 := by
    intro hc0
    have htop := hp.isHomogeneous.coeff_dirDiffPoly_top y x
    rw [hpow, hc0, Polynomial.C_0, zero_mul, Polynomial.coeff_zero] at htop
    exact hpy.eval_dir_ne_zero htop.symm
  have hlp_eq : hyperbolicLinePoly p y (x - a • y) =
      Polynomial.C ((-1 : ℂ) ^ n * c) * Polynomial.X ^ n := by
    apply Polynomial.funext; intro t
    rw [eval_hyperbolicLinePoly]
    have hsc : (fun i ↦ (((x - a • y) i : ℂ) - (y i : ℂ) * t)) =
        (-1 : ℂ) • fun i ↦ (y i : ℂ) * (t + (a : ℂ)) - (x i : ℂ) := by
      ext i; simp; ring
    rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous, ← eval_dirDiffPoly, hpow]
    simp [mul_assoc, mul_left_comm]
  have hlp_neg : hyperbolicLinePoly p y (-(x - a • y)) =
      Polynomial.C ((-1 : ℂ) ^ n * c) * Polynomial.X ^ n := by
    apply Polynomial.funext; intro t
    rw [eval_hyperbolicLinePoly]
    have hsc : (fun i ↦ ((-(x - a • y)) i : ℂ) - (y i : ℂ) * t) =
        (-1 : ℂ) • fun i ↦ ((x - a • y) i : ℂ) - (y i : ℂ) * (-t) := by
      ext i; simp; ring
    rw [hsc, eval_smul_of_isHomogeneous hp.isHomogeneous, ← eval_hyperbolicLinePoly, hlp_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hneg_t : (-t) ^ n = (-1 : ℂ) ^ n * t ^ n := by rw [← mul_pow]; simp
    have h4 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [hneg_t]
    calc (-1 : ℂ) ^ n * (((-1 : ℂ) ^ n * c) * ((-1 : ℂ) ^ n * t ^ n))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n * c * t ^ n) := by ring
      _ = (-1 : ℂ) ^ n * c * t ^ n := by rw [h4, one_mul]
  have hmem_cone : ∀ u : ι → ℝ,
      hyperbolicLinePoly p y u = Polynomial.C ((-1 : ℂ) ^ n * c) * Polynomial.X ^ n →
        u ∈ hyperbolicNonnegCone p y := by
    intro u hu
    rw [mem_hyperbolicNonnegCone_iff]
    intro r hr
    have hev0 : (hyperbolicLinePoly p y u).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [hu, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hev0
    have hr0 : r = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev0).resolve_left
      (mul_ne_zero (pow_ne_zero n (by norm_num)) hc_ne))
    simp [hr0]
  have hmem_inter : x - a • y ∈ hyperbolicNonnegCone p y ∩ -hyperbolicNonnegCone p y :=
    ⟨hmem_cone _ hlp_eq, hmem_cone _ hlp_neg⟩
  rwa [← hpy.coe_hyperbolicNullSubspace_eq_inter_cones] at hmem_inter

end MvPolynomial
