module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedHolder
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.Convolution.HolderMollifier
import PaperLib.Analysis.EllipticPDE.BoundarySchauder
import PaperLib.Analysis.EllipticPDE.DomainInterpolation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Strong `W^{2,s}` Global Hölder Regularity for Linearized Monge–Ampère Equations

Canonical Layer-3 extension of the Le–Nguyen global Hölder estimate for driftless linearized
Monge–Ampère equations (`leNguyen_linearizedMongeAmpere_global_holder`) from classical `C²`
solutions to strong `W^{2,s}(Ω)` (`s ≥ n`, `s ≥ q > n / 2`) solutions via smooth approximation
of the right-hand side and boundary data, boundary Schauder solvability, and the strong `W^{2,n}`
Aleksandrov–Bakelman–Pucci stability estimate.

## Main declarations

* `TauCeti.PDE.leNguyen_linearizedMongeAmpere_global_holder_w2s`
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereCofactor det_mongeAmpereHessian
  mongeAmpereCofactor mongeAmpereCofactor_apply mongeAmpereCofactor_isSymm
  mongeAmpereCofactor_posDef mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn uniformlyEllipticOn_hessian_and_cofactor_of_bounds)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Private (under standard Lean axioms) analytic helpers -/

section Helpers

private lemma mongeAmpereCofactor_posDef_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hdet : 0 < mongeAmpereDet u x) :
    (mongeAmpereCofactor u x).PosDef := by
  have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd hx
  have hpd : (mongeAmpereHessian u x).PosDef :=
    hpsd.posDef_iff_det_ne_zero.mpr (by rw [det_mongeAmpereHessian]; exact hdet.ne')
  exact mongeAmpereCofactor_posDef hpd

private lemma strongNonDivergenceOp_sub_ae' {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v : Wkp mu Omega p 2) :
    strongNonDivergenceOp a 0 0 (u - v) =ᵐ[mu.restrict Omega]
      fun x ↦ strongNonDivergenceOp a 0 0 u x - strongNonDivergenceOp a 0 0 v x := by
  have hh : Wkp.iteratedGradient 1 (u - v) =
      Wkp.iteratedGradient 1 u - Wkp.iteratedGradient 1 v := by
    rw [← Wkp.iteratedGradientL_apply, map_sub,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 u) (Wkp.iteratedGradient 1 v)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply,
    hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.sub_apply,
    sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

private lemma strongNonDivergenceOp_smul_ae' {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (u : Wkp mu Omega p 2) :
    strongNonDivergenceOp a 0 0 (c • u) =ᵐ[mu.restrict Omega]
      fun x ↦ c * strongNonDivergenceOp a 0 0 u x := by
  have hh : Wkp.iteratedGradient 1 (c • u) = c • Wkp.iteratedGradient 1 u := by
    rw [← Wkp.iteratedGradientL_apply, map_smul, Wkp.iteratedGradientL_apply]
  filter_upwards [Lp.coeFn_smul c (Wkp.iteratedGradient 1 u)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.smul_apply,
    smul_apply, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma strongNonDivergenceOp_eq_sum_iteratedGradient_of_isSymm {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (u : Wkp mu Omega p 2) {x : EuclideanSpace ℝ (Fin n)} (hsym : (a x).IsSymm) :
    strongNonDivergenceOp a 0 0 u x =
      ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 u x (EuclideanSpace.single j 1) i := by
  rw [strongNonDivergenceOp_apply]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : a x j i = a x i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym.eq i) j
  rw [hij, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]

/-- Smooth McShane–mollification approximation of a bounded `β`-Hölder function `g` on a nonempty
set `S ⊆ ℝⁿ` preserving `[a, b]` bounds and `HolderWith K β`. -/
private lemma exists_smooth_holder_approx
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1) {K a b : ℝ} (hK : 0 ≤ K) (hab : a ≤ b)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_bnd : ∀ x ∈ S, a ≤ g x ∧ g x ≤ b) (hg_hol : HolderOnWith K.toNNReal β g S) :
    ∀ k : ℕ, ∃ gk : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ gk ∧
      (∀ x, a ≤ gk x ∧ gk x ≤ b) ∧
      HolderWith K.toNNReal β gk ∧
      (∀ x ∈ S, |gk x - g x| ≤ K * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (β : ℝ)) := by
  intro k
  let g_ext : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ max a (min b (Metric.holderSupEnvelope K.toNNReal β S g x))
  have hg_ext_eq : ∀ x ∈ S, g_ext x = g x := fun x hx ↦ by
    dsimp only [g_ext]
    rw [Metric.holderSupEnvelope_eq_of_mem hβ hβ1 hg_hol hx,
      min_eq_right (hg_bnd x hx).2, max_eq_right (hg_bnd x hx).1]
  have hg_ext_bnd : ∀ x, a ≤ g_ext x ∧ g_ext x ≤ b := fun x ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hg_ext_hol : HolderWith K.toNNReal β g_ext := by
    have hclip : HolderWith 1 1 (fun t : ℝ ↦ max a (min b t)) :=
      ((LipschitzWith.id.const_min b).const_max a).holderWith
    simpa [g_ext, Function.comp_def] using
      hclip.comp (Metric.holderWith_holderSupEnvelope hS hβ1 hg_hol)
  have hg_ext_loc : LocallyIntegrable g_ext volume :=
    (hg_ext_hol.continuous hβ).locallyIntegrable
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let gk : EuclideanSpace ℝ (Fin n) → ℝ :=
    MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ g_ext
  have hφ_c : Continuous (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (MeasureTheory.contDiff_normalizedRadialBump (n := 0)).continuous
  refine ⟨gk,
    MeasureTheory.contDiff_radialMollification hδ
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      MeasureTheory.contDiff_normalizedRadialBump hg_ext_loc,
    fun x ↦ ?_, holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_), fun x hx ↦ ?_⟩
  · have h_int := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
      hδ hφ_c (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hg_ext_loc x
    have h_const : ∀ c : ℝ,
        Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ c * MeasureTheory.rescaledMollifier
          MeasureTheory.normalizedRadialBump δ y) volume := fun c ↦
      (MeasureTheory.integrable_rescaledMollifier hδ
        MeasureTheory.integrable_normalizedRadialBump).const_mul c
    have hlo := MeasureTheory.radialMollification_mono_on_closedBall hδ
      MeasureTheory.normalizedRadialBump_nonneg
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      (h_const a) h_int (fun z _ ↦ (hg_ext_bnd z).1)
    have hhi := MeasureTheory.radialMollification_mono_on_closedBall hδ
      MeasureTheory.normalizedRadialBump_nonneg
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      h_int (h_const b) (fun z _ ↦ (hg_ext_bnd z).2)
    rw [MeasureTheory.radialMollification_const_of_integral_eq_one hδ
      MeasureTheory.integral_normalizedRadialBump] at hlo hhi
    exact ⟨hlo, hhi⟩
  · rw [Real.dist_eq, Real.coe_toNNReal K hK]
    have h_int_x := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
      hδ hφ_c (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hg_ext_loc x
    have h_int_y := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
      hδ hφ_c (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hg_ext_loc y
    have hsub : gk x - gk y = ∫ z, (g_ext (x - z) - g_ext (y - z)) *
        MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ z := by
      simp only [gk, MeasureTheory.radialMollification_apply, ← integral_sub h_int_x h_int_y,
        sub_mul]
    rw [hsub]
    calc |∫ z, (g_ext (x - z) - g_ext (y - z)) *
            MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ z|
        ≤ ∫ z, |(g_ext (x - z) - g_ext (y - z)) *
            MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, (K * dist x y ^ (β : ℝ)) *
            MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ z := by
          refine integral_mono ((h_int_x.sub h_int_y).congr (Eventually.of_forall fun z ↦ by
            simp [sub_mul])).abs
            ((MeasureTheory.integrable_rescaledMollifier hδ
              MeasureTheory.integrable_normalizedRadialBump).const_mul _) fun z ↦ ?_
          rw [abs_mul, abs_of_nonneg (MeasureTheory.rescaledMollifier_nonneg hδ.le
            MeasureTheory.normalizedRadialBump_nonneg z)]
          have hd := hg_ext_hol.dist_le (x - z) (y - z)
          rw [Real.dist_eq, dist_sub_right, Real.coe_toNNReal K hK] at hd
          exact mul_le_mul_of_nonneg_right hd (MeasureTheory.rescaledMollifier_nonneg hδ.le
            MeasureTheory.normalizedRadialBump_nonneg z)
      _ = K * dist x y ^ (β : ℝ) := by
          rw [integral_const_mul, MeasureTheory.integral_rescaledMollifier hδ,
            MeasureTheory.integral_normalizedRadialBump, mul_one]
  · rw [← hg_ext_eq x hx]
    simpa only [Real.coe_toNNReal K hK] using
      MeasureTheory.abs_radialMollification_sub_le_of_holderOnWith hδ hβ
        MeasureTheory.normalizedRadialBump_nonneg
        (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
        MeasureTheory.integral_normalizedRadialBump (hg_ext_hol.holderOnWith _)

/-- Under standard Lean axioms, polynomial bound and Lipschitz estimate for `M ↦ M.adjugate i j`
on bounded
matrices. -/
private lemma adjugate_entry_bound_and_lip {n : ℕ} (R : ℝ) (i j : Fin n) :
    ∃ (C_b C_l : ℝ), 0 ≤ C_b ∧ 0 ≤ C_l ∧
      (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ r s, |A r s| ≤ R) → |A.adjugate i j| ≤ C_b) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℝ, (∀ r s, |A r s| ≤ R) → (∀ r s, |B r s| ≤ R) →
        |A.adjugate i j - B.adjugate i j| ≤ C_l * ∑ r, ∑ s, |A r s - B r s|) := by
  have hprod_diff : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ) (M : ℝ), 0 ≤ M →
      (∀ k ∈ s, |f k| ≤ M ∧ |g k| ≤ M) →
      |∏ k ∈ s, f k - ∏ k ∈ s, g k| ≤ M ^ (s.card - 1) * ∑ k ∈ s, |f k - g k| := by
    intro s f g M hM hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      have hsp : f a * ∏ k ∈ t, f k - g a * ∏ k ∈ t, g k =
          (f a - g a) * ∏ k ∈ t, f k + g a * (∏ k ∈ t, f k - ∏ k ∈ t, g k) := by ring
      rw [hsp]
      have hpf : |∏ k ∈ t, f k| ≤ M ^ t.card := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          (fun k hk ↦ (hfg k (Finset.mem_insert_of_mem hk)).1)).trans_eq (by simp)
      have h1 : |(f a - g a) * ∏ k ∈ t, f k| ≤ M ^ t.card * |f a - g a| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpf (abs_nonneg _)
      have hih := ih (fun k hk ↦ hfg k (Finset.mem_insert_of_mem hk))
      have h2 : |g a * (∏ k ∈ t, f k - ∏ k ∈ t, g k)| ≤
          M ^ t.card * ∑ k ∈ t, |f k - g k| := by
        rcases t.eq_empty_or_nonempty with rfl | ht_ne
        · simp
        · have ht_pos : 1 ≤ t.card := Finset.one_le_card.mpr ht_ne
          rw [abs_mul]
          calc |g a| * |∏ k ∈ t, f k - ∏ k ∈ t, g k|
              ≤ M * (M ^ (t.card - 1) * ∑ k ∈ t, |f k - g k|) :=
                mul_le_mul (hfg a (Finset.mem_insert_self a t)).2 hih (abs_nonneg _) hM
            _ = M ^ t.card * ∑ k ∈ t, |f k - g k| := by
                rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ht_pos]
      calc |(f a - g a) * ∏ k ∈ t, f k + g a * (∏ k ∈ t, f k - ∏ k ∈ t, g k)|
          ≤ |(f a - g a) * ∏ k ∈ t, f k| + |g a * (∏ k ∈ t, f k - ∏ k ∈ t, g k)| := abs_add_le _ _
        _ ≤ M ^ t.card * |f a - g a| + M ^ t.card * ∑ k ∈ t, |f k - g k| := add_le_add h1 h2
        _ = M ^ t.card * (|f a - g a| + ∑ k ∈ t, |f k - g k|) := by ring
  set M : ℝ := max R 1
  have hM : 0 ≤ M := by positivity
  have hsign_abs : ∀ σ : Equiv.Perm (Fin n), |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := fun σ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine ⟨(Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ n,
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1), by positivity, by positivity,
    fun A hA ↦ ?_, fun A B hA hB ↦ ?_⟩
  · rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n),
            |Equiv.Perm.sign σ • ∏ k : Fin n, A.updateRow j (Pi.single i 1) (σ k) k|
        ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ n := Finset.sum_le_sum fun σ _ ↦ by
          rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign_abs σ, one_mul, Finset.abs_prod]
          refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_).trans_eq
            (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
          by_cases hk : σ k = j
          · simp only [Matrix.updateRow_apply, hk, ↓reduceIte, Pi.single_apply]
            split_ifs <;> simp [M]
          · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
            exact (hA _ _).trans (le_max_left R 1)
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ n := by simp
  · rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.det_apply, Matrix.det_apply,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n),
            |Equiv.Perm.sign σ • ∏ k : Fin n, A.updateRow j (Pi.single i 1) (σ k) k -
              Equiv.Perm.sign σ • ∏ k : Fin n, B.updateRow j (Pi.single i 1) (σ k) k|
        ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ (n - 1) * ∑ r, ∑ s, |A r s - B r s| := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [← smul_sub, Units.smul_def, zsmul_eq_mul, abs_mul, hsign_abs σ, one_mul]
          have hpd := hprod_diff Finset.univ
            (fun k ↦ A.updateRow j (Pi.single i 1) (σ k) k)
            (fun k ↦ B.updateRow j (Pi.single i 1) (σ k) k) M hM fun k _ ↦ by
              by_cases hk : σ k = j
              · simp only [Matrix.updateRow_apply, hk, ↓reduceIte, Pi.single_apply]
                split_ifs <;> simp [M]
              · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
                exact ⟨(hA _ _).trans (le_max_left R 1), (hB _ _).trans (le_max_left R 1)⟩
          simp only [Finset.card_univ, Fintype.card_fin] at hpd
          refine hpd.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM _))
          calc ∑ k : Fin n, |A.updateRow j (Pi.single i 1) (σ k) k -
                  B.updateRow j (Pi.single i 1) (σ k) k|
              ≤ ∑ k : Fin n, |A (σ k) k - B (σ k) k| := Finset.sum_le_sum fun k _ ↦ by
                by_cases hk : σ k = j
                · simp [Matrix.updateRow_apply, hk]
                · simp [Matrix.updateRow_apply, hk]
            _ ≤ ∑ k : Fin n, ∑ r : Fin n, |A r k - B r k| := Finset.sum_le_sum fun k _ ↦
                Finset.single_le_sum (f := fun r ↦ |A r k - B r k|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (σ k))
            _ = ∑ r, ∑ s, |A r s - B r s| := Finset.sum_comm
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1) *
            ∑ r, ∑ s, |A r s - B r s| := by simp [mul_assoc]

end Helpers

/-! ### Section 4: Strong `W^{2,s}` global Hölder estimate for linearized Monge–Ampère -/

section LinearizedHolderW2s

/-- **Global Hölder regularity for strong `W^{2,s}` (`s ≥ n`) solutions of driftless linearized
Monge–Ampère equations** (`@[megatheorem_corollary]`). Extends
`leNguyen_linearizedMongeAmpere_global_holder` from classical `C²` solutions to strong
`W^{2,s}(Ω)` solutions via smooth approximation of `f` in `L^s(Ω)` and `ψ` on `frontier Ω`,
boundary Schauder solvability, and the strong `W^{2,n}` Aleksandrov–Bakelman–Pucci stability
estimate. -/
@[megatheorem_corollary]
theorem leNguyen_linearizedMongeAmpere_global_holder_w2s
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ (β : ℝ≥0) (C : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ {s : ℝ≥0∞} [Fact (1 ≤ s)], (n : ℝ≥0∞) ≤ s → q ≤ s → s ≠ ⊤ →
        ∀ {u φ_u v ψ f : EuclideanSpace ℝ (Fin n) → ℝ}
          (vW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2) {Mψ Kψ : ℝ},
          ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
          (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
          (∃ M₂ : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂) →
          (∃ (γ : ℝ≥0) (K₂ : ℝ≥0), 0 < γ ∧ γ < 1 ∧ HolderOnWith K₂ γ (iteratedFDeriv ℝ 2 u) Ω) →
          ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
          Set.EqOn u φ_u (frontier Ω) →
          0 ≤ Mψ → 0 ≤ Kψ →
          (∀ z ∈ frontier Ω, |ψ z| ≤ Mψ) →
          HolderOnWith Kψ.toNNReal α ψ (frontier Ω) →
          MemLp f s (volume.restrict Ω) →
          ContinuousOn v (closure Ω) →
          (Wkp.value 2 vW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] v →
          Set.EqOn v ψ (frontier Ω) →
          strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 vW =ᵐ[volume.restrict Ω] f →
          let N := Mψ + Kψ + (eLpNorm f q (volume.restrict Ω)).toReal
          (∀ x ∈ closure Ω, |v x| ≤ C * N) ∧ HolderOnWith (C * N).toNNReal β v (closure Ω) := by
  obtain ⟨β, C, hβ, hβ1, hC, hHolder⟩ :=
    leNguyen_linearizedMongeAmpere_global_holder hΩ hlam hlamLam hMφ hα hα1 hq1 hq hq_top
  refine ⟨β, C, hβ, hβ1, hC, fun {s} _ hns hqs hs_top {u φ_u v ψ f} vW {Mψ Kψ} hu_c hu_cd hu_conv
      hu_det ⟨M₂, hM₂⟩ ⟨γ, K₂, hγ, hγ1, hK₂⟩ hφ_c hφ_cd hφ_bdd hu_fr hMψ hKψ hψ_bdd hψ_hol
      hf_mem hv_c hvW_val hv_fr hvW_pde ↦ ?_⟩
  have hn : 0 < n := hΩ.dim_pos
  have : Fact (1 ≤ (n : ℝ≥0∞)) := ⟨by exact_mod_cast hn⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hfr_ne : (frontier Ω).Nonempty := by
    rw [nonempty_iff_ne_empty, ne_eq, frontier_eq_empty_iff, not_or]
    refine ⟨hΩ.nonempty.ne_empty, fun hU ↦ ?_⟩
    obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hmem : (|R| + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) ∈ Ω := by rw [hU]; trivial
    have hd := mem_closedBall.mp (hR hmem)
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
      abs_of_pos (by positivity)] at hd
    linarith [le_abs_self R]
  set M_u : ℝ := max (max M₂ 1) (lam ^ (n : ℝ)⁻¹ + 1)
  have hMu_pos : 0 < M_u := by positivity
  have hlam_Mu : lam ≤ M_u ^ n := by
    have h1 : lam ^ (n : ℝ)⁻¹ ≤ M_u := by linarith [le_max_right (max M₂ 1) (lam ^ (n : ℝ)⁻¹ + 1)]
    calc lam = (lam ^ (n : ℝ)⁻¹) ^ (n : ℝ) := by
            rw [← Real.rpow_mul hlam.le, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', Real.rpow_one]
      _ = (lam ^ (n : ℝ)⁻¹) ^ n := Real.rpow_natCast _ n
      _ ≤ M_u ^ n := pow_le_pow_left₀ (by positivity) h1 n
  have hEll : UniformlyEllipticOn Ω (mongeAmpereCofactor u) (lam / M_u) (M_u ^ (n - 1)) :=
    (uniformlyEllipticOn_hessian_and_cofactor_of_bounds hn hlam hMu_pos hlam_Mu
      (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ.isOpen hu_conv hu_cd hx)
      (fun x hx ↦ (hu_det x hx).1)
      (fun x hx ↦ (hM₂ x hx).trans ((le_max_left M₂ 1).trans (le_max_left _ _)))).2
  have hhess_ent : ∀ x ∈ Ω, ∀ r t : Fin n, |mongeAmpereHessian u x r t| ≤ M_u := fun x hx r t ↦ by
    rw [mongeAmpereHessian_apply, ← Real.norm_eq_abs]
    have h := ((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single r 1)).le_opNorm
      (EuclideanSpace.single t 1)).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ u) x).le_opNorm (EuclideanSpace.single r 1)) (norm_nonneg _))
    simp only [PiLp.norm_single, norm_one, mul_one, norm_fderiv_fderiv_eq_iteratedFDeriv_two] at h
    exact h.trans ((hM₂ x hx).trans ((le_max_left M₂ 1).trans (le_max_left _ _)))
  have hhess_hol : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r t : Fin n,
      |mongeAmpereHessian u x r t - mongeAmpereHessian u y r t| ≤ (K₂ : ℝ) * dist x y ^ (γ : ℝ) :=
    fun x hx y hy r t ↦ by
      rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply]
      have h := (((fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
        (EuclideanSpace.single r 1)).le_opNorm (EuclideanSpace.single t 1)).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) x -
          fderiv ℝ (fderiv ℝ u) y).le_opNorm (EuclideanSpace.single r 1)) (norm_nonneg _))
      have hc := TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) u
      have h2 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ =
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := by
        rw [← hc x, ← hc y, ← map_sub]
        exact (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map _
      simp only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, h2] at h
      exact h.trans (by simpa [dist_eq_norm] using hK₂.dist_le hx hy)
  choose C_b C_l hCb_nn hCl_nn hCb hCl using fun i j ↦ adjugate_entry_bound_and_lip (n := n) M_u i j
  set M_coeff : ℝ :=
    (∑ i : Fin n, ∑ j : Fin n, C_b i j) + (∑ i : Fin n, ∑ j : Fin n, C_l i j) * (n : ℝ) ^ 2 * K₂
  have hM_coeff : 0 ≤ M_coeff := by
    have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, C_b i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCb_nn i j
    have h2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, C_l i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCl_nn i j
    positivity
  have ha_coeff : ∀ i j : Fin n, (∀ x ∈ Ω, |mongeAmpereCofactor u x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal γ (fun x ↦ mongeAmpereCofactor u x i j) Ω := fun i j ↦ by
    have hCb_le : C_b i j ≤ M_coeff := by
      have h1 : C_b i j ≤ ∑ r : Fin n, ∑ t : Fin n, C_b r t :=
        (Finset.single_le_sum (f := fun t ↦ C_b i t) (fun _ _ ↦ hCb_nn i _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum
            (f := fun r ↦ ∑ t : Fin n, C_b r t)
            (fun r _ ↦ Finset.sum_nonneg fun t _ ↦ hCb_nn r t) (Finset.mem_univ i))
      have h2 : 0 ≤ (∑ r : Fin n, ∑ t : Fin n, C_l r t) * (n : ℝ) ^ 2 * K₂ :=
        mul_nonneg (mul_nonneg (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun t _ ↦ hCl_nn r t)
          (sq_nonneg _)) K₂.coe_nonneg
      dsimp only [M_coeff]; linarith
    have hCl_le : C_l i j * (n : ℝ) ^ 2 * K₂ ≤ M_coeff := by
      have h1 : C_l i j ≤ ∑ r : Fin n, ∑ t : Fin n, C_l r t :=
        (Finset.single_le_sum (f := fun t ↦ C_l i t) (fun _ _ ↦ hCl_nn i _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum
            (f := fun r ↦ ∑ t : Fin n, C_l r t)
            (fun r _ ↦ Finset.sum_nonneg fun t _ ↦ hCl_nn r t) (Finset.mem_univ i))
      have h2 : 0 ≤ ∑ r : Fin n, ∑ t : Fin n, C_b r t :=
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun t _ ↦ hCb_nn r t
      dsimp only [M_coeff]
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) K₂.coe_nonneg]
    refine ⟨fun x hx ↦ by
        rw [mongeAmpereCofactor_apply]; exact (hCb i j _ (hhess_ent x hx)).trans hCb_le,
      HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, Real.coe_toNNReal M_coeff hM_coeff, mongeAmpereCofactor_apply,
      mongeAmpereCofactor_apply]
    refine (hCl i j _ _ (hhess_ent x hx) (hhess_ent y hy)).trans ?_
    have hsum : ∑ r : Fin n, ∑ t : Fin n,
        |mongeAmpereHessian u x r t - mongeAmpereHessian u y r t| ≤
        (n : ℝ) ^ 2 * K₂ * dist x y ^ (γ : ℝ) := by
      refine (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun t _ ↦
        hhess_hol x hx y hy r t).trans_eq ?_
      simp [sq]; ring
    calc C_l i j * ∑ r, ∑ t, |mongeAmpereHessian u x r t - mongeAmpereHessian u y r t|
        ≤ C_l i j * ((n : ℝ) ^ 2 * K₂ * dist x y ^ (γ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (hCl_nn i j)
      _ = (C_l i j * (n : ℝ) ^ 2 * K₂) * dist x y ^ (γ : ℝ) := by ring
      _ ≤ M_coeff * dist x y ^ (γ : ℝ) := mul_le_mul_of_nonneg_right hCl_le (by positivity)
  have hSmoothBounds : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ g →
      ∃ Mg ≥ 0, (∀ x ∈ Ω, |g x| ≤ Mg ∧ ‖fderiv ℝ g x‖ ≤ Mg ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ Mg) ∧
        HolderOnWith Mg.toNNReal γ g Ω ∧ HolderOnWith Mg.toNNReal γ (iteratedFDeriv ℝ 2 g) Ω := by
    intro g hg
    have hg3 : ContDiff ℝ 3 g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
    have hbd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (h : EuclideanSpace ℝ (Fin n) → F), Continuous h → ∃ B ≥ 0, ∀ x ∈ Ω, ‖h x‖ ≤ B :=
      fun h hh ↦ by
        obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hh.continuousOn
        exact ⟨max B 0, le_max_right _ _,
          fun x hx ↦ (hB x (subset_closure hx)).trans (le_max_left _ _)⟩
    obtain ⟨B0, hB0, hb0⟩ := hbd g hg3.continuous
    obtain ⟨B1, hB1, hb1⟩ := hbd (fderiv ℝ g) (hg3.continuous_fderiv (by norm_num))
    obtain ⟨B2, hB2, hb2⟩ := hbd (iteratedFDeriv ℝ 2 g)
      (hg3.continuous_iteratedFDeriv (by norm_num))
    obtain ⟨B3, hB3, hb3⟩ := hbd (fderiv ℝ (iteratedFDeriv ℝ 2 g))
      ((hg3.iteratedFDeriv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)
    set D : ℝ := Metric.diam Ω
    set Mg : ℝ := max (max B0 B1) (max B2 (max B1 B3 * D ^ (1 - (γ : ℝ))))
    have hMg : 0 ≤ Mg := by positivity
    have hlip0 : LipschitzOnWith B1.toNNReal g Ω := hΩ.convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hg3.differentiable (by norm_num) z)
      (fun z hz ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal B1 hB1]; exact hb1 z hz)
    have hlip2 : LipschitzOnWith B3.toNNReal (iteratedFDeriv ℝ 2 g) Ω :=
      hΩ.convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ (hg3.iteratedFDeriv_right (m := 1) le_rfl).differentiable one_ne_zero z)
        (fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal B3 hB3]; exact hb3 z hz)
    refine ⟨Mg, hMg, fun x hx ↦ ⟨(show |g x| ≤ B0 by simpa [Real.norm_eq_abs] using hb0 x hx).trans
        ((le_max_left _ _).trans (le_max_left _ _)),
        (hb1 x hx).trans ((le_max_right _ _).trans (le_max_left _ _)),
        (hb2 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))⟩,
      (holderOnWith_of_lipschitzOnWith_of_diam hlip0 Metric.diam_nonneg
        (fun x hx y hy ↦ Metric.dist_le_diam_of_mem hΩ.isBounded hx hy) hγ1.le).mono_const ?_,
      (holderOnWith_of_lipschitzOnWith_of_diam hlip2 Metric.diam_nonneg
        (fun x hx y hy ↦ Metric.dist_le_diam_of_mem hΩ.isBounded hx hy) hγ1.le).mono_const ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal Mg hMg,
        Real.coe_toNNReal B1 hB1]
      exact (mul_le_mul_of_nonneg_right (le_max_left B1 B3) (by positivity)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal Mg hMg,
        Real.coe_toNNReal B3 hB3]
      exact (mul_le_mul_of_nonneg_right (le_max_right B1 B3) (by positivity)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  -- Lower `vW` from `W^{2,s}(Ω)` to `W^{2,n}(Ω)`.
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨G, hG0, hG1, hGs, hGtop⟩ := Wkp.exists_iteratedGradient_chain 1 vW
  obtain ⟨vWn, hvWn_val, hvWn_grad⟩ := Wkp.exists_value_iteratedGradient_ae_eq_of_chain
    (p := (n : ℝ≥0∞)) 1 ((Lp.memLp (Wkp.value 2 vW)).mono_exponent hns) hG0 hG1
    (fun i hi ↦ (hGs i hi).mono_exponent hns)
  have hvWn_v : (Wkp.value 2 vWn : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] v :=
    hvWn_val.trans hvW_val
  have hvWn_pde :
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 vWn =ᵐ[volume.restrict Ω] f := by
    have htop_eq : (Wkp.iteratedGradient 1 vWn : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
        Wkp.iteratedGradient 1 vW := hvWn_grad.trans hGtop
    filter_upwards [htop_eq, hvW_pde] with x hgx hpde
    rw [show strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 vWn x =
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 vW x by
        simp only [strongNonDivergenceOp_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
        rw [hgx]]
    exact hpde
  -- Approximate `f` in `L^s(Ω)` by `f_k ∈ C^∞_c` and `ψ` on `frontier Ω` by `ψ_k ∈ C^∞`.
  have hfk_ex : ∀ k : ℕ, ∃ fk : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ fk ∧
        eLpNorm (f - fk) s (volume.restrict Ω) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    fun k ↦ by
      obtain ⟨fk, _, hcd, herr⟩ := hf_mem.exist_eLpNorm_sub_le hs_top Fact.out
        (ε := 1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨fk, hcd, herr⟩
  choose fk hfk_cd hfk_err using hfk_ex
  choose ψk hψk_cd hψk_bnd hψk_hol hψk_err using
    exists_smooth_holder_approx hfr_ne hα hα1.le hKψ (by linarith)
      (fun z hz ↦ abs_le.mp (hψ_bdd z hz)) hψ_hol
  -- Solve the classical Dirichlet problem `L_u v_k = f_k`, `v_k = ψ_k` on `frontier Ω`.
  have hvk_ex : ∀ k : ℕ, ∃ vk : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn vk (closure Ω) ∧ ContDiffOn ℝ 2 vk Ω ∧
      (∃ M_v : ℝ, ∀ x ∈ Ω, |vk x| ≤ M_v ∧ ‖fderiv ℝ vk x‖ ≤ M_v ∧ ‖iteratedFDeriv ℝ 2 vk x‖ ≤ M_v) ∧
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0 vk x = fk k x) ∧
      (∀ z ∈ frontier Ω, vk z = ψk k z) := fun k ↦ by
    obtain ⟨Mf_k, hMf_k, hfk_b, hfk_h, _⟩ := hSmoothBounds (fk k) (hfk_cd k)
    obtain ⟨Mψ_k, hMψ_k, hψk_b, _, hψk_h2⟩ := hSmoothBounds (ψk k) (hψk_cd k)
    obtain ⟨vk, h1, h2, h3, _, h5, h6⟩ := schauder_boundary_dirichlet_exists (b := 0) (c := 0)
      hn hγ hγ1 (hΩ.isC2AlphaDomain le_rfl hγ1.le) hEll hM_coeff hMf_k hMψ_k ha_coeff
      ⟨fun _ _ ↦ by simpa using hM_coeff, fun _ _ _ _ ↦ by simp⟩
      ⟨fun _ _ ↦ by simpa using hM_coeff, fun _ _ _ _ ↦ by simp⟩
      (fun _ _ ↦ le_rfl) ⟨fun x hx ↦ (hfk_b x hx).1, hfk_h⟩
      (hψk_cd k).continuous.continuousOn ((hψk_cd k).of_le (by simp)).contDiffOn hψk_b hψk_h2
    exact ⟨vk, h1, h2, h3, h5, h6⟩
  choose vk hvk_c hvk_cd hvk_bdd hvk_pde hvk_fr using hvk_ex
  have hfk_mem : ∀ (k : ℕ) (p : ℝ≥0∞), MemLp (fk k) p (volume.restrict Ω) := fun k p ↦ by
    obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      (hfk_cd k).continuous.continuousOn
    exact MemLp.of_bound ((hfk_cd k).continuous.aestronglyMeasurable) B
      ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  -- Strong `W^{2,n}` ABP comparison: `|v_k x - v x| → 0` for every `x ∈ closure Ω`.
  set C_abp : ℝ := Metric.diam Ω /
    ((n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (n : ℝ)⁻¹)
  have hdet_cof_lb : ∀ x ∈ Ω, lam ^ (n - 1) ≤ (mongeAmpereCofactor u x).det := fun x hx ↦ by
    rw [det_mongeAmpereCofactor]; exact pow_le_pow_left₀ hlam.le (hu_det x hx).1 (n - 1)
  have hvk_diff : ∀ k, ∀ x ∈ closure Ω, |vk k x - v x| ≤
      Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) +
        C_abp * (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) *
          (eLpNorm (fk k - f) n (volume.restrict Ω)).toReal := by
    intro k
    obtain ⟨Mv, hMv⟩ := hvk_bdd k
    have hvk_W : ∃ w : Wkp volume Omega n 2,
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] vk k := by
      refine Wkp.exists_value_ae_eq_of_contDiffOn 2 (hvk_cd k) fun i hi ↦ ?_
      have hcont : ContinuousOn (iteratedFDeriv ℝ i (vk k)) Ω :=
        ContinuousOn.continuousOn_iteratedFDeriv (hvk_cd k) hΩ.isOpen (by exact_mod_cast hi)
      refine MemLp.of_bound (hcont.aestronglyMeasurable hΩ.isOpen.measurableSet) (max Mv 0)
        ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦ ?_)
      interval_cases i
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact (hMv x hx).1.trans (le_max_left _ _)
      · rw [norm_iteratedFDeriv_one]; exact (hMv x hx).2.1.trans (le_max_left _ _)
      · exact (hMv x hx).2.2.trans (le_max_left _ _)
    obtain ⟨vkW, hvkW_val⟩ := hvk_W
    have hvkW_pde :
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 vkW =ᵐ[volume.restrict Ω] fk k := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet,
        strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn (mongeAmpereCofactor u) 0 0 vkW
          (hvk_cd k) hvkW_val] with x hx heq
      rw [heq, hvk_pde k x hx]
    have habp_sign : ∀ (σ : ℝ), |σ| = 1 → ∀ x ∈ Ω, σ * (vk k x - v x) ≤
        Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) +
          C_abp * (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) *
            (eLpNorm (fk k - f) n (volume.restrict Ω)).toReal := by
      intro σ hσ x hx
      let dW : Wkp volume Omega n 2 := σ • (vkW - vWn)
      let d : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ σ * (vk k y - v y)
      have hd_cont : ContinuousOn d (closure Ω) :=
        continuousOn_const.mul ((hvk_c k).sub hv_c)
      have hd_val : (Wkp.value 2 dW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] d := by
        have hv : Wkp.value 2 dW = σ • (Wkp.value 2 vkW - Wkp.value 2 vWn) := by
          rw [← Wkp.valueL_apply, map_smul, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
        filter_upwards [hv ▸ Lp.coeFn_smul σ (Wkp.value 2 vkW - Wkp.value 2 vWn),
          Lp.coeFn_sub (Wkp.value 2 vkW) (Wkp.value 2 vWn), hvkW_val, hvWn_v] with y h1 h2 h3 h4
        simp only [d, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2, h3, h4]
      have hd_pde : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 dW =ᵐ[volume.restrict Ω]
          fun y ↦ σ * (fk k y - f y) := by
        filter_upwards [strongNonDivergenceOp_smul_ae' (mongeAmpereCofactor u) σ (vkW - vWn),
          strongNonDivergenceOp_sub_ae' (mongeAmpereCofactor u) vkW vWn, hvkW_pde, hvWn_pde] with y
          h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      have hd_bdr : ∀ z ∈ frontier Ω, d z ≤ Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) := fun z hz ↦ by
        calc d z ≤ |d z| := le_abs_self _
          _ = |vk k z - v z| := by simp [d, abs_mul, hσ]
          _ = |ψk k z - ψ z| := by rw [hvk_fr k z hz, hv_fr hz]
          _ ≤ Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) := hψk_err k z hz
      set g_abp : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        (σ * (fk k y - f y))⁻ / (mongeAmpereCofactor u y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹
      have hfk_sub_mem : MemLp (fk k - f) n (volume.restrict Ω) :=
        (hfk_mem k n).sub (hf_mem.mono_exponent hns)
      have hg_bound : ∀ y ∈ Ω, ‖g_abp y‖ ≤ (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) * ‖(fk k - f) y‖ :=
        fun y hy ↦ by
          have hdpos : 0 < (mongeAmpereCofactor u y).det :=
            (pow_pos hlam (n - 1)).trans_le (hdet_cof_lb y hy)
          have hneg_le : (σ * (fk k y - f y))⁻ ≤ |(fk k - f) y| := by
            rw [negPart_def]; refine max_le ?_ (abs_nonneg _)
            calc -(σ * (fk k y - f y)) ≤ |-(σ * (fk k y - f y))| := le_abs_self _
              _ = |(fk k - f) y| := by simp [abs_mul, hσ]
          have hdiv_le : ((mongeAmpereCofactor u y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)⁻¹ ≤
              (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) := by
            rw [Fintype.card_fin, Real.rpow_neg (pow_pos hlam (n - 1)).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hlam (n - 1)) _)
              (Real.rpow_le_rpow (pow_pos hlam (n - 1)).le (hdet_cof_lb y hy) (by positivity))
          rw [Real.norm_of_nonneg (div_nonneg (negPart_nonneg _) (Real.rpow_nonneg hdpos.le _)),
            div_eq_mul_inv, mul_comm, Real.norm_eq_abs]
          exact mul_le_mul hdiv_le hneg_le (negPart_nonneg _) (by positivity)
      have hg_meas : AEStronglyMeasurable g_abp (volume.restrict Ω) := by
        have hdet_c : ContinuousOn (fun y ↦ (mongeAmpereCofactor u y).det) Ω :=
          (continuous_id.matrix_det :
            Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)).comp_continuousOn
            (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
              (ha_coeff i j).2.continuousOn hγ)
        have h1 : AEStronglyMeasurable (fun y ↦ (σ * (fk k y - f y))⁻) (volume.restrict Ω) := by
          have hcont : Continuous (fun t : ℝ ↦ t⁻) := by
            simpa only [negPart_def] using continuous_neg.max continuous_const
          exact hcont.comp_aestronglyMeasurable (hfk_sub_mem.aestronglyMeasurable.const_mul σ)
        have h2 : AEStronglyMeasurable
            (fun y ↦ ((mongeAmpereCofactor u y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)⁻¹)
            (volume.restrict Ω) :=
          ((hdet_c.rpow_const fun y hy ↦ Or.inl
            ((pow_pos hlam (n - 1)).trans_le (hdet_cof_lb y hy)).ne').inv₀ fun y hy ↦
              (Real.rpow_pos_of_pos ((pow_pos hlam (n - 1)).trans_le (hdet_cof_lb y hy)) _).ne'
          ).aestronglyMeasurable hΩ.isOpen.measurableSet
        have hmul : g_abp = (fun y ↦ (σ * (fk k y - f y))⁻) *
            fun y ↦ ((mongeAmpereCofactor u y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)⁻¹ :=
          funext fun _ ↦ div_eq_mul_inv _ _
        exact hmul ▸ h1.mul h2
      have hg_mem : MemLp g_abp n (volume.restrict Ω) :=
        (hfk_sub_mem.const_mul ((lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹))).mono hg_meas
          ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun y hy ↦ by
            rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (pow_pos hlam (n - 1)).le _)]
            exact hg_bound y hy)
      have hΓ_meas : volume.restrict (upperContactSet d Ω) ≤ volume.restrict Ω :=
        Measure.restrict_mono (fun _ hy ↦ upperContactSet_subset hy) le_rfl
      have habp := le_add_mul_eLpNorm_negPart_div_det_rpow_of_wkp (Ω := Omega)
        (a := mongeAmpereCofactor u) (f := fun y ↦ σ * (fk k y - f y))
        (m := Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ)) (p := (n : ℝ≥0∞))
        hΩ.isBounded (by rw [Fintype.card_fin]) dW hd_cont hd_val
        (ae_mono hΓ_meas ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun p hp ↦
          mongeAmpereCofactor_posDef_of_convexOn hΩ.isOpen hu_conv hu_cd hp
            (hlam.trans_le (hu_det p hp).1)))
        (ae_mono hΓ_meas (by
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hd_pde] with p hp hpde
          rw [← strongNonDivergenceOp_eq_sum_iteratedGradient_of_isSymm dW
            (mongeAmpereCofactor_isSymm (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hp))), hpde]))
        (by simpa only [g_abp, Omega, Opens.coe_mk, Fintype.card_fin] using
          hg_mem.mono_measure hΓ_meas)
        hd_bdr hx
      have hnorm_le : (eLpNorm g_abp n (volume.restrict (upperContactSet d Ω))).toReal ≤
          (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) * (eLpNorm (fk k - f) n (volume.restrict Ω)).toReal := by
        have h1 : eLpNorm g_abp n (volume.restrict (upperContactSet d Ω)) ≤
            eLpNorm (fun y ↦ (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) * ‖(fk k - f) y‖) n
              (volume.restrict Ω) :=
          (eLpNorm_mono_measure g_abp hΓ_meas).trans
            (eLpNorm_mono_ae hg_meas ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun y hy ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (pow_pos hlam (n - 1)).le _)
                (norm_nonneg _))]
              exact hg_bound y hy))
        have h2 : eLpNorm (fun y ↦ (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) * ‖(fk k - f) y‖) n
            (volume.restrict Ω) =
            ENNReal.ofReal ((lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹)) *
              eLpNorm (fk k - f) n (volume.restrict Ω) := by
          rw [show (fun y ↦ (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) * ‖(fk k - f) y‖) =
            ((lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹)) • fun y ↦ ‖(fk k - f) y‖ from rfl,
            eLpNorm_const_smul, eLpNorm_norm, Real.eNorm_eq_ofReal (by positivity)]
          exact hfk_sub_mem.aestronglyMeasurable
        have hfin_rhs : ENNReal.ofReal ((lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹)) *
            eLpNorm (fk k - f) n (volume.restrict Ω) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfk_sub_mem.eLpNorm_ne_top
        calc (eLpNorm g_abp n (volume.restrict (upperContactSet d Ω))).toReal
            ≤ (ENNReal.ofReal ((lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹)) *
                eLpNorm (fk k - f) n (volume.restrict Ω)).toReal :=
              ENNReal.toReal_mono hfin_rhs (h1.trans_eq h2)
          _ = (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) *
                (eLpNorm (fk k - f) n (volume.restrict Ω)).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have habp' : d x ≤ Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) +
          C_abp * (eLpNorm g_abp n (volume.restrict (upperContactSet d Ω))).toReal := by
        simpa only [C_abp, g_abp, Omega, Opens.coe_mk, Fintype.card_fin] using habp
      have hCabp_nn : 0 ≤ C_abp := by positivity
      calc d x ≤ Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) +
            C_abp * (eLpNorm g_abp n (volume.restrict (upperContactSet d Ω))).toReal := habp'
        _ ≤ Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) +
            C_abp * ((lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) *
              (eLpNorm (fk k - f) n (volume.restrict Ω)).toReal) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hnorm_le hCabp_nn) _
        _ = _ := by ring
    intro x hx
    have hΩ_le : ∀ y ∈ Ω, |vk k y - v y| ≤
        Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) +
          C_abp * (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) *
            (eLpNorm (fk k - f) n (volume.restrict Ω)).toReal :=
      fun y hy ↦ abs_le.mpr ⟨by linarith [habp_sign (-1) (by norm_num) y hy],
        by linarith [habp_sign 1 (by norm_num) y hy]⟩
    have hne : (nhdsWithin x Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact le_of_tendsto
      ((((hvk_c k x hx).sub (hv_c x hx)).abs).mono_left (nhdsWithin_mono x subset_closure))
      (eventually_nhdsWithin_of_forall hΩ_le)
  have hLp_sub_tend : ∀ {p : ℝ≥0∞}, p ≤ s →
      Tendsto (fun k ↦ (eLpNorm (fk k - f) p (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    intro p hps
    have hvol_ne : (volume.restrict Ω) univ ≠ ⊤ := measure_ne_top _ _
    set V_pow : ℝ := ((volume.restrict Ω) univ ^ (p.toReal⁻¹ - s.toReal⁻¹)).toReal
    have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * V_pow) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const V_pow
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_) h0
    have hmeas_sub : AEStronglyMeasurable (fk k - f) (volume.restrict Ω) :=
      (hfk_mem k s).aestronglyMeasurable.sub hf_mem.aestronglyMeasurable
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hps hmeas_sub
    have hcomm : eLpNorm (fk k - f) s (volume.restrict Ω) =
        eLpNorm (f - fk k) s (volume.restrict Ω) :=
      eLpNorm_sub_comm (fk k) f s (volume.restrict Ω)
    have hle : eLpNorm (fk k - f) p (volume.restrict Ω) ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) *
          (volume.restrict Ω) univ ^ (p.toReal⁻¹ - s.toReal⁻¹) := by
      rw [← one_div p.toReal, ← one_div s.toReal]
      exact hcmp.trans (mul_le_mul_of_nonneg_right (hcomm ▸ hfk_err k) zero_le)
    have hfin : ENNReal.ofReal (1 / ((k : ℝ) + 1)) *
        (volume.restrict Ω) univ ^ (p.toReal⁻¹ - s.toReal⁻¹) ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      by_cases hp0 : p.toReal = 0
      · have hvol_pos : 0 < (volume.restrict Ω) univ := by
          rw [Measure.restrict_apply_univ]
          exact hΩ.isOpen.measure_pos volume hΩ.nonempty
        exact ENNReal.rpow_ne_top_of_nonneg' hvol_pos hvol_ne
      · have hs_pos : 0 < s.toReal :=
          ENNReal.toReal_pos ((zero_lt_one.trans_le Fact.out).ne') hs_top
        have hp_pos : 0 < p.toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
        have hp_le_s : p.toReal ≤ s.toReal := ENNReal.toReal_mono hs_top hps
        exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (inv_anti₀ hp_pos hp_le_s)) hvol_ne
    exact (ENNReal.toReal_mono hfin hle).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])
  have hvk_tend : ∀ x ∈ closure Ω, Tendsto (fun k ↦ vk k x) atTop (𝓝 (v x)) := fun x hx ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k : ℕ ↦ Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ) +
        C_abp * (lam ^ (n - 1)) ^ (-(n : ℝ)⁻¹) *
          (eLpNorm (fk k - f) n (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ Kψ * (1 / ((k : ℝ) + 1)) ^ (α : ℝ)) atTop (𝓝 0) := by
        simpa [Real.zero_rpow (NNReal.coe_pos.mpr hα).ne'] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const
            (Or.inr (NNReal.coe_nonneg α))).const_mul Kψ
      simpa using h1.add ((hLp_sub_tend hns).const_mul _)
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hvk_diff k x hx) h0
  have hfq_tend : Tendsto (fun k ↦ (eLpNorm (fk k) q (volume.restrict Ω)).toReal) atTop
      (𝓝 (eLpNorm f q (volume.restrict Ω)).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hLp_sub_tend hqs)
    have hfk_q : MemLp (fk k) q (volume.restrict Ω) := hfk_mem k q
    have hf_q : MemLp f q (volume.restrict Ω) := hf_mem.mono_exponent hqs
    have h1 : (eLpNorm (fk k) q (volume.restrict Ω)).toReal -
        (eLpNorm f q (volume.restrict Ω)).toReal ≤
        (eLpNorm (fk k - f) q (volume.restrict Ω)).toReal := by
      have htri : eLpNorm (fk k) q (volume.restrict Ω) ≤
          eLpNorm f q (volume.restrict Ω) + eLpNorm (fk k - f) q (volume.restrict Ω) := by
        have := eLpNorm_add_le (f := f) (g := fk k - f) (μ := volume.restrict Ω) hq1
        simpa [add_sub_cancel] using this
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hf_q.eLpNorm_ne_top, (hfk_q.sub hf_q).eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add hf_q.eLpNorm_ne_top (hfk_q.sub hf_q).eLpNorm_ne_top] at htr; linarith
    have h2 : (eLpNorm f q (volume.restrict Ω)).toReal -
        (eLpNorm (fk k) q (volume.restrict Ω)).toReal ≤
        (eLpNorm (fk k - f) q (volume.restrict Ω)).toReal := by
      have htri : eLpNorm f q (volume.restrict Ω) ≤
          eLpNorm (fk k) q (volume.restrict Ω) + eLpNorm (fk k - f) q (volume.restrict Ω) := by
        have := eLpNorm_add_le (f := fk k) (g := f - fk k) (μ := volume.restrict Ω) hq1
        simpa [add_sub_cancel, eLpNorm_sub_comm f (fk k)] using this
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfk_q.eLpNorm_ne_top, (hfk_q.sub hf_q).eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add hfk_q.eLpNorm_ne_top (hfk_q.sub hf_q).eLpNorm_ne_top] at htr; linarith
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, h1⟩
  have hvk_est : ∀ k, let Nk := Mψ + Kψ + (eLpNorm (fk k) q (volume.restrict Ω)).toReal
      (∀ x ∈ closure Ω, |vk k x| ≤ C * Nk) ∧ HolderOnWith (C * Nk).toNNReal β (vk k) (closure Ω) :=
    fun k ↦ hHolder hu_c hu_cd hu_conv hu_det hφ_c hφ_cd hφ_bdd hu_fr hMψ hKψ
      (fun z _ ↦ abs_le.mpr (hψk_bnd k z)) ((hψk_hol k).holderOnWith (frontier Ω)) (hfk_mem k q)
      (hvk_c k) (hvk_cd k) (hvk_fr k)
      (fun x hx ↦ (linearizedMongeAmpereDriftOp_apply u 0 (vk k) x).trans (hvk_pde k x hx))
  set N : ℝ := Mψ + Kψ + (eLpNorm f q (volume.restrict Ω)).toReal
  have hN_nn : 0 ≤ N := by positivity
  have hCN_tend : Tendsto (fun k ↦ C * (Mψ + Kψ + (eLpNorm (fk k) q (volume.restrict Ω)).toReal))
      atTop (𝓝 (C * N)) :=
    ((tendsto_const_nhds.add hfq_tend).const_mul C)
  refine ⟨fun x hx ↦ le_of_tendsto_of_tendsto (hvk_tend x hx).abs hCN_tend
      (Eventually.of_forall fun k ↦ (hvk_est k).1 x hx),
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  refine le_of_tendsto_of_tendsto ((hvk_tend x hx).sub (hvk_tend y hy)).abs
    (hCN_tend.mul_const (dist x y ^ (β : ℝ))) (Eventually.of_forall fun k ↦ ?_)
  have hk := (hvk_est k).2.dist_le hx hy
  rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hk

end LinearizedHolderW2s

end TauCeti.PDE
