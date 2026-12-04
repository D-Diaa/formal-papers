module

public import PaperLib.Analysis.EllipticPDE.BoundaryCalderonZygmund
public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity
public import TauCeti.Analysis.Holder.Normed

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Sobolev, Morrey, Chain-Rule, and Uniform Calderón–Zygmund Tools for Power-Abreu PDEs

standard Lean axioms Layer-3 analytic infrastructure for fourth-order power-Abreu boundary
value problems on
bounded convex `C^{1,1}` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`):
1. 2D cofactor-Laplacian identity (`mongeAmpereCofactor_trace_fin_two`), Laplacian-Hessian norm
   bound (`abs_laplacian_le_dim_mul_norm_iteratedFDeriv_two`), power-map Lipschitz/Hölder bounds
   (`lipschitzOnWith_rpow_Icc`, `holderOnWith_rpow_of_bounds`), continuous matrix extension to
   `closure Ω` (`extendMatrixClosure`, `extendMatrixClosure_holder_and_continuousOn`), and cofactor
   Hölder estimates (`mongeAmpereCofactor_holderOnWith_of_hessian_bounds`).
2. Bounded convex compact Morrey embedding `W^{2,s}(Ω) →L[ℝ] HolderSpace γ (closure Ω) ℝ` (`s > n`,
   `γ < 1`, `exists_wkp_holderEmbeddingL_of_convex`), pointwise frontier vanishing for
   `HasZeroDirichletTrace` (`wkp_holderEmbeddingL_eq_zero_frontier_of_hasZeroDirichletTrace`),
   exponent lowering (`exists_wkp_lower_exponent`), `C³` `W^{2,s}` representatives
   (`exists_wkp_of_contDiffOn_three`), and the supercritical `W^{2,s}` (`s > n`) power chain rule
   (`exists_wkp_rpow_of_bounds`).
3. Uniform global boundary Calderón–Zygmund `W^{2,p}` estimate and perturbation stability over
   uniformly elliptic `C^{0,β}(closure Ω)` matrix families
   (`calderonZygmund_uniform_holder_w2p_estimate`, `calderonZygmund_uniform_holder_w2p_stability`).
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereCofactor mongeAmpereCofactor_apply mongeAmpereCofactor_def
  mongeAmpereHessian mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Bornology Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Module Set
  TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient NNReal
  RealInnerProductSpace

/-! ### Section 1: 2D cofactor trace, power-map Hölder calculus, and matrix extensions -/

section AnalyticHelpers

/-- In dimension `n = 2`, the trace of the Monge–Ampère cofactor matrix equals the Euclidean
Laplacian: `(mongeAmpereCofactor u x).trace = Δ u x`. -/
theorem mongeAmpereCofactor_trace_fin_two
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (mongeAmpereCofactor u x).trace = Δ u x := by
  have htr : (mongeAmpereCofactor u x).trace = (mongeAmpereHessian u x).trace := by
    rw [mongeAmpereCofactor_def, Matrix.trace, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [htr, ← nonDivergenceOp_one_zero_zero_eq_laplacian, nonDivergenceOp_apply, Matrix.trace]
  simp only [Pi.zero_apply, map_zero, add_zero, zero_mul, Matrix.diag_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mongeAmpereHessian_apply]

/-- Pointwise bound `|Δ u x| ≤ n * ‖iteratedFDeriv ℝ 2 u x‖` on `ℝⁿ`. -/
theorem abs_laplacian_le_dim_mul_norm_iteratedFDeriv_two {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |Δ u x| ≤ (n : ℝ) * ‖iteratedFDeriv ℝ 2 u x‖ := by
  rw [← Real.norm_eq_abs, TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousMultilinearMap.apply_apply]
  calc ‖∑ i, iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i,
          stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i]‖
      ≤ ∑ i, ‖iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i,
          stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i]‖ := norm_sum_le _ _
    _ ≤ ∑ _i, ‖iteratedFDeriv ℝ 2 u x‖ := Finset.sum_le_sum fun i _ ↦ by
        simpa [Fin.prod_univ_two, (stdOrthonormalBasis ℝ _).norm_eq_one] using
          (iteratedFDeriv ℝ 2 u x).le_opNorm
            ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i,
              stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i]
    _ = (n : ℝ) * ‖iteratedFDeriv ℝ 2 u x‖ := by simp [finrank_euclideanSpace]

/-- Explicit Lipschitz constant for `t ↦ t ^ r` on any compact positive interval `Icc a b`
(`0 < a`). -/
theorem lipschitzOnWith_rpow_Icc {a b : ℝ} (ha : 0 < a) (r : ℝ) :
    LipschitzOnWith (|r| * max (a ^ (r - 1)) (b ^ (r - 1))).toNNReal
      (fun t : ℝ ↦ t ^ r) (Icc a b) := by
  set L : ℝ := |r| * max (a ^ (r - 1)) (b ^ (r - 1))
  have hL_nn : 0 ≤ L := mul_nonneg (abs_nonneg r)
    (le_trans (Real.rpow_nonneg ha.le _) (le_max_left _ _))
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht.1).ne')).differentiableAt)
    (fun t ht ↦ ?_) (convex_Icc a b)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL_nn,
    (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht.1).ne')).deriv,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (ha.trans_le ht.1).le _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
  by_cases hr1 : 0 ≤ r - 1
  · exact (Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 hr1).trans (le_max_right _ _)
  · push Not at hr1
    exact (Real.rpow_le_rpow_of_nonpos ha ht.1 hr1.le).trans (le_max_left _ _)

/-- Composition with `t ↦ t ^ r` preserves `β`-Hölder continuity on any set where `f` takes values
in `[a, b] ⊆ (0, ∞)`. -/
theorem holderOnWith_rpow_of_bounds {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {f : X → ℝ} {a b : ℝ} {K β : ℝ≥0} (ha : 0 < a) (r : ℝ)
    (hf_bnd : ∀ x ∈ S, a ≤ f x ∧ f x ≤ b) (hf_hol : HolderOnWith K β f S) :
    HolderOnWith ((|r| * max (a ^ (r - 1)) (b ^ (r - 1))).toNNReal * K) β
      (fun x ↦ (f x) ^ r) S := by
  have hlip := (lipschitzOnWith_rpow_Icc (b := b) ha r).holderOnWith
  have hcomp := hlip.comp hf_hol (fun x hx ↦ hf_bnd x hx)
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul, Function.comp_def] using hcomp

/-- Canonical continuous extension of a matrix field `a` from an open set `Ω` to `closure Ω` via
the filter limit along `𝓝[Ω] x`. -/
@[expose] def extendMatrixClosure {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ limUnder (𝓝[Ω] x) (fun y ↦ a y i j)

/-- Function-level unfolding of `extendMatrixClosure`. -/
theorem extendMatrixClosure_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    extendMatrixClosure Ω a = fun x i j ↦ limUnder (𝓝[Ω] x) (fun y ↦ a y i j) := rfl

/-- On an open set `Ω`, `extendMatrixClosure Ω a` agrees with `a` at every interior point where `a`
is continuous. -/
theorem extendMatrixClosure_eq_of_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha : ContinuousOn a Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    extendMatrixClosure Ω a x = a x := by
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  ext i j
  have hcont : ContinuousAt (fun y ↦ a y i j) x :=
    ((continuous_apply_apply i j).continuousAt.comp (ha.continuousAt (hΩ.mem_nhds hx)))
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- Entrywise `β`-Hölder (`β > 0`) matrix fields on an open set `Ω` extend via
`extendMatrixClosure Ω a` to `closure Ω` preserving the exact entrywise bounds and `β`-Hölder
constants (and hence continuity on `closure Ω`). -/
theorem extendMatrixClosure_holder_and_continuousOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {M K : ℝ} {β : ℝ≥0} (hβ : 0 < β) (hK : 0 ≤ K)
    (ha_bnd : ∀ x ∈ Ω, ∀ i j : Fin n, |a x i j| ≤ M)
    (ha_hol : ∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j) Ω) :
    (∀ x ∈ Ω, extendMatrixClosure Ω a x = a x) ∧
      (∀ x ∈ closure Ω, ∀ i j : Fin n, |extendMatrixClosure Ω a x i j| ≤ M) ∧
      (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ extendMatrixClosure Ω a x i j)
        (closure Ω)) ∧
      ContinuousOn (extendMatrixClosure Ω a) (closure Ω) := by
  have ha_cont : ContinuousOn a Ω :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (ha_hol i j).continuousOn hβ
  have htend : ∀ x ∈ closure Ω, ∀ i j : Fin n,
      Tendsto (fun y ↦ a y i j) (𝓝[Ω] x) (𝓝 (extendMatrixClosure Ω a x i j)) := fun x hx i j ↦ by
    have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hcauchy : Cauchy (Filter.map (fun y ↦ a y i j) (𝓝[Ω] x)) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      set δ : ℝ := (ε / (2 * (K + 1))) ^ ((β : ℝ)⁻¹) / 2
      have hδ_pos : 0 < δ := by positivity
      refine ⟨(fun y ↦ a y i j) '' (Ω ∩ ball x δ),
        Filter.image_mem_map (inter_mem_nhdsWithin Ω (ball_mem_nhds x hδ_pos)), ?_⟩
      rintro _ ⟨y, ⟨hyΩ, hyb⟩, rfl⟩ _ ⟨z, ⟨hzΩ, hzb⟩, rfl⟩
      have hdyz : dist y z < 2 * δ := by
        calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
          _ = dist y x + dist z x := by rw [dist_comm x z]
          _ < δ + δ := add_lt_add (mem_ball.mp hyb) (mem_ball.mp hzb)
          _ = 2 * δ := by ring
      have hpow : dist y z ^ (β : ℝ) ≤ (2 * δ) ^ (β : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hdyz.le (NNReal.coe_nonneg β)
      have h2δ : (2 * δ) ^ (β : ℝ) = ε / (2 * (K + 1)) := by
        rw [show 2 * δ = (ε / (2 * (K + 1))) ^ ((β : ℝ)⁻¹) by dsimp only [δ]; ring,
          ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hβ).ne',
          Real.rpow_one]
      have hd := (ha_hol i j).dist_le hyΩ hzΩ
      rw [Real.coe_toNNReal K hK] at hd
      calc dist (a y i j) (a z i j) ≤ K * dist y z ^ (β : ℝ) := hd
        _ ≤ K * (2 * δ) ^ (β : ℝ) := mul_le_mul_of_nonneg_left hpow hK
        _ = K * (ε / (2 * (K + 1))) := by rw [h2δ]
        _ < (K + 1) * (ε / (2 * (K + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one K) (by positivity)
        _ = ε / 2 := by field_simp [show (K + 1 : ℝ) ≠ 0 by positivity]
        _ < ε := half_lt_self hε
    obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
    simpa only [extendMatrixClosure, hL.limUnder_eq] using hL
  have hcl_bnd : ∀ x ∈ closure Ω, ∀ i j : Fin n, |extendMatrixClosure Ω a x i j| ≤ M :=
    fun x hx i j ↦ by
      have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
      exact le_of_tendsto (htend x hx i j).abs
        (eventually_nhdsWithin_of_forall fun y hy ↦ ha_bnd y hy i j)
  have hcl_hol : ∀ i j : Fin n,
      HolderOnWith K.toNNReal β (fun x ↦ extendMatrixClosure Ω a x i j) (closure Ω) := fun i j ↦
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
      have : (𝓝[Ω] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
      rw [Real.dist_eq, Real.coe_toNNReal K hK]
      have h1 : ∀ w ∈ Ω, |a w i j - extendMatrixClosure Ω a y i j| ≤
          K * dist w y ^ (β : ℝ) := fun w hw ↦ by
        refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (htend y hy i j)).abs)
          (((tendsto_const_nhds.dist (tendsto_id.mono_left nhdsWithin_le_nhds)).rpow_const
            (Or.inr (NNReal.coe_nonneg β))).const_mul K)
          (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
        simpa [Real.dist_eq, Real.coe_toNNReal K hK] using (ha_hol i j).dist_le hw hz
      refine le_of_tendsto_of_tendsto (((htend x hx i j).sub tendsto_const_nhds).abs)
        ((((tendsto_id.mono_left nhdsWithin_le_nhds).dist tendsto_const_nhds).rpow_const
          (Or.inr (NNReal.coe_nonneg β))).const_mul K)
        (eventually_nhdsWithin_of_forall h1)
  refine ⟨fun x hx ↦ extendMatrixClosure_eq_of_mem hΩ ha_cont hx, hcl_bnd, hcl_hol,
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (hcl_hol i j).continuousOn hβ⟩

/-- Entrywise Lipschitz and magnitude bounds for `Matrix.adjugate` on matrices whose entries lie
in `[-M, M]`. -/
private lemma adjugate_entry_bound_and_lip {n : ℕ} (M : ℝ) (i j : Fin n) :
    ∃ (C_b C_l : ℝ), 0 ≤ C_b ∧ 0 ≤ C_l ∧
      (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ r s, |A r s| ≤ M) → |A.adjugate i j| ≤ C_b) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℝ,
        (∀ r s, |A r s| ≤ M) → (∀ r s, |B r s| ≤ M) →
        |A.adjugate i j - B.adjugate i j| ≤ C_l * ∑ r, ∑ s, |A r s - B r s|) := by
  let M' : ℝ := max M 1
  have hM'1 : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hM'1
  have hMM' : M ≤ M' := le_max_left M 1
  have hcol_le : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n),
      (∀ a b, |A a b| ≤ M) → |A.updateRow j (Pi.single i (1 : ℝ)) r s| ≤ M' := fun A r s hA ↦ by
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp [hM'1, hM'_pos.le]
    · simp only [Matrix.updateRow_ne hr]; exact (hA r s).trans hMM'
  refine ⟨(Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M' ^ n,
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M' ^ (n - 1), by positivity, by positivity, ?_, ?_⟩
  · intro A hA
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    have hsign : ∀ σ : Equiv.Perm (Fin n), ∀ t : ℝ, |Equiv.Perm.sign σ • t| = |t| := fun σ t ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
            ∏ k : Fin n, A.updateRow j (Pi.single i (1 : ℝ)) (σ k) k|
        ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ •
            ∏ k : Fin n, A.updateRow j (Pi.single i (1 : ℝ)) (σ k) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), M' ^ n := Finset.sum_le_sum fun σ _ ↦ by
            rw [hsign, Finset.abs_prod]
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun k _ ↦ hcol_le A _ _ hA).trans_eq (by simp)
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M' ^ n := by simp
  · intro A B hA hB
    have hprod_diff : ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ),
        (∀ x ∈ s, |f x| ≤ M') → (∀ x ∈ s, |g x| ≤ M') →
        |∏ x ∈ s, f x - ∏ x ∈ s, g x| ≤ M' ^ (s.card - 1) * ∑ x ∈ s, |f x - g x| := by
      intro ι s
      classical
      induction s using Finset.induction_on with
      | empty => intro _ _ _ _; simp
      | insert a s ha ih =>
        intro f g hf hg
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
          Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
        have hsplit : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
            (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by ring
        rw [hsplit]
        have hpf : |∏ x ∈ s, f x| ≤ M' ^ s.card := by
          rw [Finset.abs_prod]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)).trans_eq (by simp)
        have hih := ih f g (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
          (fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))
        have hterm2 : |g a| * |∏ x ∈ s, f x - ∏ x ∈ s, g x| ≤
            M' ^ s.card * ∑ x ∈ s, |f x - g x| := by
          rcases s.eq_empty_or_nonempty with rfl | hs_ne
          · simp
          · have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
            have hpow : M' * M' ^ (s.card - 1) = M' ^ s.card := by
              conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
            calc |g a| * |∏ x ∈ s, f x - ∏ x ∈ s, g x|
                ≤ M' * (M' ^ (s.card - 1) * ∑ x ∈ s, |f x - g x|) :=
                  mul_le_mul (hg a (Finset.mem_insert_self a s)) hih (abs_nonneg _) hM'_pos.le
              _ = M' ^ s.card * ∑ x ∈ s, |f x - g x| := by rw [← mul_assoc, hpow]
        have habs_add := abs_add_le ((f a - g a) * ∏ x ∈ s, f x)
          (g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x))
        rw [abs_mul, abs_mul] at habs_add
        calc |(f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)|
            ≤ |f a - g a| * |∏ x ∈ s, f x| + |g a| * |∏ x ∈ s, f x - ∏ x ∈ s, g x| := habs_add
          _ ≤ |f a - g a| * M' ^ s.card + M' ^ s.card * ∑ x ∈ s, |f x - g x| :=
              add_le_add (mul_le_mul_of_nonneg_left hpf (abs_nonneg _)) hterm2
          _ = M' ^ s.card * (|f a - g a| + ∑ x ∈ s, |f x - g x|) := by ring
    have hsign_sub : ∀ σ : Equiv.Perm (Fin n), ∀ a b : ℝ,
        |Equiv.Perm.sign σ • a - Equiv.Perm.sign σ • b| = |a - b| := fun σ a b ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h]
      · simp only [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
        rw [show -a - -b = -(a - b) by ring, abs_neg]
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.det_apply, Matrix.det_apply,
      ← Finset.sum_sub_distrib]
    calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ •
            ∏ k : Fin n, A.updateRow j (Pi.single i (1 : ℝ)) (σ k) k -
            Equiv.Perm.sign σ •
            ∏ k : Fin n, B.updateRow j (Pi.single i (1 : ℝ)) (σ k) k)|
        ≤ ∑ σ : Equiv.Perm (Fin n), |∏ k : Fin n, A.updateRow j (Pi.single i (1 : ℝ)) (σ k) k -
            ∏ k : Fin n, B.updateRow j (Pi.single i (1 : ℝ)) (σ k) k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦
            (hsign_sub σ _ _).le)
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), M' ^ (n - 1) * ∑ r, ∑ s, |A r s - B r s| :=
          Finset.sum_le_sum fun σ _ ↦ (hprod_diff Finset.univ
            (fun k ↦ A.updateRow j (Pi.single i (1 : ℝ)) (σ k) k)
            (fun k ↦ B.updateRow j (Pi.single i (1 : ℝ)) (σ k) k)
            (fun k _ ↦ hcol_le A _ _ hA) (fun k _ ↦ hcol_le B _ _ hB)).trans <| by
            rw [Finset.card_univ, Fintype.card_fin]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM'_pos.le _)
            calc ∑ k : Fin n, |A.updateRow j (Pi.single i (1 : ℝ)) (σ k) k -
                    B.updateRow j (Pi.single i (1 : ℝ)) (σ k) k|
                ≤ ∑ k : Fin n, |A (σ k) k - B (σ k) k| := Finset.sum_le_sum fun k _ ↦ by
                    by_cases hk : σ k = j <;> simp [Matrix.updateRow_apply, hk]
              _ ≤ ∑ k : Fin n, ∑ r : Fin n, |A r k - B r k| := Finset.sum_le_sum fun k _ ↦
                  Finset.single_le_sum (f := fun r ↦ |A r k - B r k|)
                    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (σ k))
              _ = ∑ r, ∑ s, |A r s - B r s| := Finset.sum_comm
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M' ^ (n - 1) *
            ∑ r, ∑ s, |A r s - B r s| := by simp [mul_assoc]

/-- Under standard Lean axioms, cofactor magnitude and Hölder estimate from uniform `C^{2,β}(Ω)`
bounds on `u`:
there exist universal constants `M_a, K_a ≥ 0` depending only on `n, M₂, K₂` such that
`|cof D²u(x)_{ij}| ≤ M_a` and `cof D²u(·)_{ij}` is `β`-Hölder with constant `K_a` on `Ω`. -/
theorem mongeAmpereCofactor_holderOnWith_of_hessian_bounds
    {n : ℕ} {K₂ : ℝ} (M₂ : ℝ) {β : ℝ≥0} (hK₂ : 0 ≤ K₂) :
    ∃ (M_a K_a : ℝ), 0 ≤ M_a ∧ 0 ≤ K_a ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ},
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂) →
        HolderOnWith K₂.toNNReal β (iteratedFDeriv ℝ 2 u) Ω →
        (∀ x ∈ Ω, ∀ i j : Fin n, |mongeAmpereCofactor u x i j| ≤ M_a) ∧
          (∀ i j : Fin n,
            HolderOnWith K_a.toNNReal β (fun x ↦ mongeAmpereCofactor u x i j) Ω) := by
  choose C_b C_l hCb_nn hCl_nn hCb hCl using
    fun i j ↦ adjugate_entry_bound_and_lip (n := n) M₂ i j
  set M_a : ℝ := ∑ i : Fin n, ∑ j : Fin n, C_b i j
  set K_a : ℝ := (∑ i : Fin n, ∑ j : Fin n, C_l i j) * (n : ℝ) ^ 2 * K₂
  have hMa : 0 ≤ M_a := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCb_nn i j
  have hKa : 0 ≤ K_a := mul_nonneg (mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCl_nn i j) (sq_nonneg _)) hK₂
  refine ⟨M_a, K_a, hMa, hKa, fun {Ω u} hu_bdd hu_hol ↦ ?_⟩
  have hhess_ent : ∀ x ∈ Ω, ∀ r t : Fin n, |mongeAmpereHessian u x r t| ≤ M₂ := fun x hx r t ↦ by
    rw [mongeAmpereHessian_apply, ← Real.norm_eq_abs]
    have h := ((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single r 1)).le_opNorm
      (EuclideanSpace.single t 1)).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ u) x).le_opNorm (EuclideanSpace.single r 1)) (norm_nonneg _))
    have hc := TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) u x
    have hnorm : ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := by
      rw [← hc]; exact (TauCeti.continuousMultilinearCurryFin2 ℝ _ ℝ).norm_map _
    simp only [PiLp.norm_single, norm_one, mul_one, hnorm] at h
    exact h.trans (hu_bdd x hx)
  have hhess_hol : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r t : Fin n,
      |mongeAmpereHessian u x r t - mongeAmpereHessian u y r t| ≤ K₂ * dist x y ^ (β : ℝ) :=
    fun x hx y hy r t ↦ by
      rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply]
      have h := (((fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
        (EuclideanSpace.single r 1)).le_opNorm (EuclideanSpace.single t 1)).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) x -
          fderiv ℝ (fderiv ℝ u) y).le_opNorm (EuclideanSpace.single r 1)) (norm_nonneg _))
      have hc := TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) u
      have h2 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ =
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := by
        rw [← hc x, ← hc y, ← (TauCeti.continuousMultilinearCurryFin2 ℝ _ ℝ).map_sub]
        exact (TauCeti.continuousMultilinearCurryFin2 ℝ _ ℝ).norm_map _
      simp only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, h2] at h
      exact h.trans (by
        simpa [dist_eq_norm, Real.coe_toNNReal K₂ hK₂] using hu_hol.dist_le hx hy)
  refine ⟨fun x hx i j ↦ ?_, fun i j ↦ HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [mongeAmpereCofactor_apply]
    refine (hCb i j _ (hhess_ent x hx)).trans ?_
    exact (Finset.single_le_sum (f := fun t ↦ C_b i t) (fun _ _ ↦ hCb_nn i _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r ↦ ∑ t : Fin n, C_b r t)
        (fun r _ ↦ Finset.sum_nonneg fun t _ ↦ hCb_nn r t) (Finset.mem_univ i))
  · rw [Real.dist_eq, Real.coe_toNNReal K_a hKa, mongeAmpereCofactor_apply,
      mongeAmpereCofactor_apply]
    have hCl_le : C_l i j ≤ ∑ r : Fin n, ∑ t : Fin n, C_l r t :=
      (Finset.single_le_sum (f := fun t ↦ C_l i t) (fun _ _ ↦ hCl_nn i _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r ↦ ∑ t : Fin n, C_l r t)
          (fun r _ ↦ Finset.sum_nonneg fun t _ ↦ hCl_nn r t) (Finset.mem_univ i))
    have hsum : ∑ r : Fin n, ∑ t : Fin n,
        |mongeAmpereHessian u x r t - mongeAmpereHessian u y r t| ≤
        (n : ℝ) ^ 2 * K₂ * dist x y ^ (β : ℝ) := by
      refine (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun t _ ↦
        hhess_hol x hx y hy r t).trans_eq ?_
      simp [sq]; ring
    calc |((mongeAmpereHessian u x).adjugate i j) - ((mongeAmpereHessian u y).adjugate i j)|
        ≤ C_l i j * ∑ r, ∑ t, |mongeAmpereHessian u x r t - mongeAmpereHessian u y r t| :=
          hCl i j _ _ (hhess_ent x hx) (hhess_ent y hy)
      _ ≤ C_l i j * ((n : ℝ) ^ 2 * K₂ * dist x y ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (hCl_nn i j)
      _ = (C_l i j * (n : ℝ) ^ 2 * K₂) * dist x y ^ (β : ℝ) := by ring
      _ ≤ K_a * dist x y ^ (β : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCl_le (sq_nonneg _)) hK₂

end AnalyticHelpers

/-! ### Section 2: Bounded convex Morrey embedding, boundary trace, and `W^{2,s}` chain rule -/

section MorreyAndChainRule

private lemma finrank_split_eq {n : ℕ} (hn : 0 < n) :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
  rw [(euclideanSplitEquiv hn).toLinearEquiv.finrank_eq.symm, finrank_euclideanSpace_fin]

/-- Bounded linear Morrey embedding for `W^{1,s}(Ω)` (`n < s < ∞`) on a bounded open convex domain
`Ω ⊆ ℝⁿ` (`n ≥ 1`) into a Hölder space on `closure Ω`. -/
private lemma exists_w1p_morreyEmbeddingL_of_convex
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤) :
    ∃ (α : ℝ≥0) (T : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] HolderSpace α (closure Ω) ℝ),
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨p, rfl⟩ : ∃ p : ℝ≥0, (p : ℝ≥0∞) = s := ⟨s.toNNReal, ENNReal.coe_toNNReal hs_top⟩
  let e := euclideanSplitEquiv hn
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := e '' Ω
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpenMap Ω hΩo
  have hΩ'b : Bornology.IsBounded Ω' := e.isometry.lipschitzWith.isBounded_image hΩb
  obtain ⟨L, hΩ'L⟩ := hΩc.exists_isLipschitzDomainWith_image_of_isBounded hΩo hΩb
    e.toAffineIsometryEquiv
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  let Omega' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := ⟨Ω', hΩ'o⟩
  have hpre : (Omega : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Omega' : Set _) := by
    ext x; simp [Omega, Omega', Ω', e]
  have hp_gt : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < p := by
    rw [finrank_split_eq hn]
    exact ENNReal.coe_lt_coe.mp (by simpa using hs)
  obtain ⟨M', hM'⟩ := W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith (Ω := Omega')
    (p := p) hp_gt hΩ'L hΩ'b
  have hcl_eq : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  let ι : closure Ω → closure Ω' := fun x ↦ ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩
  have hι_lip : LipschitzWith 1 ι := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [ι, NNReal.coe_one, one_mul, Subtype.dist_eq] using (e.dist_map x.1 y.1).le
  let trCLM : W1p volume Omega (p : ℝ≥0∞) →L[ℝ] W1p volume Omega' (p : ℝ≥0∞) :=
    (wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm.toLinearIsometry.toContinuousLinearMap
  let T : W1p volume Omega (p : ℝ≥0∞) →L[ℝ]
      HolderSpace (1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / p)
        (closure Ω) ℝ :=
    (HolderSpace.compLipschitzL ι hι_lip).comp (M'.comp trCLM)
  refine ⟨_, T, fun u ↦ ?_⟩
  have h1 := e.measurePreserving.quasiMeasurePreserving.ae (hM' (trCLM u))
  have h2 := (measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving.ae_eq_comp
    (value_wkpCompLIE_symm_ae (p := (p : ℝ≥0∞)) e hpre 1 u)
  filter_upwards [h1, (ae_restrict_iff' hΩo.measurableSet).mp h2] with x hx1 hx2 hxΩ
  have hx2' : W1p.value (trCLM u) (e x) = W1p.value u x := by
    have htr : trCLM u = (wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm u := rfl
    have hval := hx2 hxΩ
    simp only [Function.comp_apply, e.symm_apply_apply] at hval
    have hv1 : Wkp.value 1 ((wkpCompLIE (p := (p : ℝ≥0∞)) e hpre 1).symm u) =
        W1p.value (trCLM u) := by rw [Wkp.value_one, htr]
    have hv2 : Wkp.value 1 (u : Wkp volume Omega (p : ℝ≥0∞) 1) = W1p.value u :=
      Wkp.value_one (u : Wkp volume Omega (p : ℝ≥0∞) 1)
    rwa [hv1, hv2] at hval
  simpa only [T, ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply, ι] using
    (hx1 (mem_image_of_mem e hxΩ)).trans hx2'

/-- Pointwise identification on `closure Ω` between an element of `HolderSpace γ (closure Ω) ℝ`
and a function continuous on `closure Ω` that agrees with it a.e. on the open set `Ω`. -/
theorem holderSpace_apply_eq_of_ae_eq
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {γ : ℝ≥0} (h : HolderSpace γ (closure Ω) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, h ⟨x, subset_closure hx⟩ = g x)
    (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ closure Ω) :
    h ⟨z, hz⟩ = g z :=
  congrFun (hΩo.ext_closure_of_ae_eq (μ := volume) h.continuous
    (continuousOn_iff_continuous_domRestrict.mp hg) hae) ⟨z, hz⟩

/-- **Under standard Lean axioms, compact Morrey embedding `W^{2,s}(Ω) →L[ℝ] C^{0,γ}(closure Ω)`
on bounded open
convex domains (`s > n`, `0 ≤ γ < 1`).** Every `u ∈ W^{2,s}(Ω)` (`n < s < ∞`) agrees a.e. on `Ω`
with a globally `γ`-Hölder function on `closure Ω` depending linearly, boundedly, and compactly
on `u`. -/
theorem exists_wkp_holderEmbeddingL_of_convex
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {γ : ℝ≥0} (hγ1 : γ < 1) :
    ∃ T : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace γ (closure Ω) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x := by
  let e := euclideanSplitEquiv hn
  let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := e '' Ω
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpenMap Ω hΩo
  have hΩ'b : Bornology.IsBounded Ω' := e.isometry.lipschitzWith.isBounded_image hΩb
  obtain ⟨L, hΩ'L⟩ := hΩc.exists_isLipschitzDomainWith_image_of_isBounded hΩo hΩb
    e.toAffineIsometryEquiv
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  let Omega' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := ⟨Ω', hΩ'o⟩
  have hpre : (Omega : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (Omega' : Set _) := by
    ext x; simp [Omega, Omega', Ω', e]
  have h1γ : 0 < (1 : ℝ≥0) - γ := tsub_pos_of_lt hγ1
  set q : ℝ≥0 := max s.toNNReal ((n : ℝ≥0) / (1 - γ) + 1)
  have hsq : s ≤ (q : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hs_top]
    exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hq_gt_n : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) < q := by
    rw [finrank_split_eq hn]
    exact ENNReal.coe_lt_coe.mp (lt_of_lt_of_le hs hsq)
  have hq1 : s⁻¹ ≤ (q : ℝ≥0∞)⁻¹ + (1 : ℕ) *
      (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0∞)⁻¹ := by
    rw [finrank_split_eq hn, Nat.cast_one, one_mul]
    exact (ENNReal.inv_le_inv.mpr hs.le).trans le_add_self
  have hq2 : (q : ℝ≥0∞)⁻¹ ≤ s⁻¹ := ENNReal.inv_le_inv.mpr hsq
  have hγ_lt : γ < 1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) : ℝ≥0) / q := by
    rw [finrank_split_eq hn]
    have hq_big : (n : ℝ≥0) / (1 - γ) < q :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hq_pos : 0 < q := lt_of_le_of_lt zero_le hq_big
    have hdiv_lt : (n : ℝ≥0) / q < 1 - γ := by
      rw [div_lt_iff₀ hq_pos]
      have := (div_lt_iff₀ h1γ).mp hq_big
      rwa [mul_comm]
    have h1 : γ + (n : ℝ≥0) / q < 1 := by
      have := add_lt_add_left hdiv_lt γ
      rwa [add_comm, tsub_add_cancel_of_le hγ1.le] at this
    exact lt_tsub_iff_right.mpr h1
  obtain ⟨K', hK'_comp, hK'_ae⟩ :=
    Wkp.exists_isCompactOperator_morrey_of_isLipschitzDomainWith (Ω := Omega') (p := s) 1
      hq_gt_n hq1 hq2 hΩ'L hΩ'b hγ_lt
  have hcl_eq : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  let ι : closure Ω → closure Ω' := fun x ↦ ⟨e x.1, hcl_eq ▸ mem_image_of_mem e x.2⟩
  have hι_lip : LipschitzWith 1 ι := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [ι, NNReal.coe_one, one_mul, Subtype.dist_eq] using (e.dist_map x.1 y.1).le
  let trCLM : Wkp volume Omega s 2 →L[ℝ] Wkp volume Omega' s 2 :=
    (wkpCompLIE e hpre 2).symm.toLinearIsometry.toContinuousLinearMap
  let T : Wkp volume Omega s 2 →L[ℝ] HolderSpace γ (closure Ω) ℝ :=
    (HolderSpace.compLipschitzL ι hι_lip).comp (K'.comp trCLM)
  refine ⟨T, (hK'_comp.comp_clm trCLM).clm_comp (HolderSpace.compLipschitzL ι hι_lip), fun u ↦ ?_⟩
  have h1 := e.measurePreserving.quasiMeasurePreserving.ae (hK'_ae (trCLM u))
  have h2 := (measurePreserving_restrict_of_lie e hpre).quasiMeasurePreserving.ae_eq_comp
    (value_wkpCompLIE_symm_ae e hpre 2 u)
  filter_upwards [h1, (ae_restrict_iff' hΩo.measurableSet).mp h2] with x hx1 hx2 hxΩ
  simpa only [T, trCLM, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, HolderSpace.compLipschitzL_apply, ι,
    Function.comp_apply, e.symm_apply_apply] using (hx1 (mem_image_of_mem e hxΩ)).trans (hx2 hxΩ)

private lemma testFunction_frontier_vanish {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    (phi : 𝓓(⟨Ω, hΩo⟩, ℝ)) :
    ∃ φf : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn φf (closure Ω) ∧ φf z = 0 ∧
      ∀ s : ℝ≥0∞, [Fact (1 ≤ s)] →
        (W1p.value (W1p.ofTestFunctionₗ volume ⟨Ω, hΩo⟩ s phi) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] φf := by
  refine ⟨fun x ↦ phi x, phi.continuous.continuousOn, ?_, fun s _ ↦
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⟨Ω, hΩo⟩) (p := s) phi⟩
  by_contra hne
  have hz_supp : z ∈ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ) :=
    subset_tsupport _ (Function.mem_support.mpr hne)
  exact hz.2 (hΩo.interior_eq.symm ▸ phi.tsupport_subset hz_supp)

private lemma w1p_morrey_eq_zero_of_mem_w1p0 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {s : ℝ≥0∞} [Fact (1 ≤ s)] {α : ℝ≥0}
    (M : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] HolderSpace α (closure Ω) ℝ)
    (hM : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, M u ⟨x, subset_closure hx⟩ = W1p.value u x)
    {v : W1p volume ⟨Ω, hΩo⟩ s} (hv : v ∈ w1p0Submodule volume ⟨Ω, hΩo⟩ s)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) :
    M v ⟨z, frontier_subset_closure hz⟩ = 0 := by
  let L : W1p volume ⟨Ω, hΩo⟩ s →L[ℝ] ℝ :=
    (HolderSpace.evalCLM ⟨z, frontier_subset_closure hz⟩).comp M
  refine (HolderSpace.evalCLM_apply _ _).symm.trans
    (w1p0Submodule_subset_of_isClosed (s := {w | L w = 0})
      (isClosed_eq L.continuous continuous_const) (fun phi ↦ ?_) hv)
  obtain ⟨φf, hφ_cont, hphi_fr, hφ_ae⟩ := testFunction_frontier_vanish hΩo hz phi
  refine (HolderSpace.evalCLM_apply _ _).trans ((holderSpace_apply_eq_of_ae_eq hΩo _ hφ_cont
    ?_ z (frontier_subset_closure hz)).trans hphi_fr)
  filter_upwards [hM (W1p.ofTestFunctionₗ volume ⟨Ω, hΩo⟩ s phi),
    (ae_restrict_iff' hΩo.measurableSet).mp (hφ_ae s)] with x h1 h2 hx
  exact (h1 hx).trans (h2 hx)

/-- **Under standard Lean axioms, pointwise boundary vanishing for `HasZeroDirichletTrace` in
`W^{2,s}(Ω)` (`s > n`).**
If `T : W^{2,s}(Ω) →L[ℝ] HolderSpace γ (closure Ω) ℝ` assigns the continuous representative on
`closure Ω`, then every `u ∈ W^{2,s}(Ω)` with `HasZeroDirichletTrace u` satisfies `T u = 0`
pointwise on `frontier Ω`. -/
theorem wkp_holderEmbeddingL_eq_zero_frontier_of_hasZeroDirichletTrace
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {γ : ℝ≥0} (T : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace γ (closure Ω) ℝ)
    (hT : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value 2 u x)
    {u : Wkp volume ⟨Ω, hΩo⟩ s 2} (hu0 : HasZeroDirichletTrace u) :
    ∀ z (hz : z ∈ frontier Ω), T u ⟨z, frontier_subset_closure hz⟩ = 0 := by
  intro z hz
  obtain ⟨α, M, hM⟩ := exists_w1p_morreyEmbeddingL_of_convex hn hΩo hΩb hΩc hs hs_top
  have hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      (T u) ⟨x, subset_closure hx⟩ = (M (Wkp.firstOrder 1 u)) ⟨x, subset_closure hx⟩ := by
    filter_upwards [hT u, hM (Wkp.firstOrder 1 u)] with x hx1 hx2 hxΩ
    rw [hx1 hxΩ, hx2 hxΩ, Wkp.value_firstOrder 1 u]
  exact (congrFun (hΩo.ext_closure_of_ae_eq (μ := volume) (T u).continuous
    (M (Wkp.firstOrder 1 u)).continuous hae) ⟨z, frontier_subset_closure hz⟩).trans
    (w1p_morrey_eq_zero_of_mem_w1p0 hΩo M hM (hasZeroDirichletTrace_iff.mp hu0) hz)

private lemma exists_continuousOn_closure_grad_of_wkp2
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤) :
    ∃ C_M : ℝ, 0 ≤ C_M ∧
      ∀ wW : Wkp volume ⟨Ω, hΩo⟩ s 2, ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContinuousOn g (closure Ω) ∧
        (∀ x ∈ closure Ω, ‖g x‖ ≤ Real.sqrt (n : ℝ) * (C_M * ‖wW‖)) ∧
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
          =ᵐ[volume.restrict Ω] g := by
  classical
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  obtain ⟨αM, M₁, hM₁⟩ := exists_w1p_morreyEmbeddingL_of_convex hn hΩo hΩb hΩc hs hs_top
  set C_M : ℝ := 2 * ‖M₁‖
  refine ⟨C_M, by positivity, fun wW ↦ ?_⟩
  let G₀ : Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω) :=
    Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW)
  let G₁ : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω) :=
    Wkp.iteratedGradient 1 wW
  have hG₀_weak : HasWeakFDerivOn volume Omega (G₀ : EuclideanSpace ℝ (Fin n) → _) G₁ :=
    Wkp.hasWeakFDerivOn_iteratedGradient 0 wW
  have hcoord_w1p : ∀ i : Fin n, ∃ vi : W1p volume Omega s,
      (W1p.value vi : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] (fun x ↦ G₀ x i) ∧
      ‖vi‖ ≤ 2 * ‖wW‖ := fun i ↦ by
    let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)
    let dualSymm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry
    let ri : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) :=
      dualSymm.toContinuousLinearMap.comp
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ pi)
    have hpi_norm : ‖pi‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [pi, PiLp.norm_single] using abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) v
    have hri_norm : ‖ri‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
      simp only [ri, dualSymm, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.norm_map, one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
      change |⟪EuclideanSpace.single i (1 : ℝ), A v⟫_ℝ| ≤ ‖A‖ * ‖v‖
      exact (abs_real_inner_le_norm _ _).trans (by
        simpa [PiLp.norm_single] using A.le_opNorm v)
    let valLp : Lp ℝ s (volume.restrict Ω) := pi.compLp G₀
    let gradLp : Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω) := ri.compLp G₁
    have hval_ae : (valLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ G₀ x i := by
      filter_upwards [pi.coeFn_compLp G₀] with x hx
      rw [hx]; simp [pi, EuclideanSpace.inner_single_left]
    have hgrad_ae : (fun x ↦ innerSL ℝ (gradLp x)) =ᵐ[volume.restrict Ω]
        fun x ↦ pi.comp (G₁ x) := by
      filter_upwards [ri.coeFn_compLp G₁] with x hx
      rw [hx]; ext v
      simp [ri, dualSymm, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
    have hweak_i : HasWeakFDerivOn volume Omega (valLp : EuclideanSpace ℝ (Fin n) → ℝ)
        (fun x ↦ innerSL ℝ (gradLp x)) :=
      ((hG₀_weak.clm_comp pi).congr_ae (by
        filter_upwards [pi.coeFn_compLp G₀] with x hx; exact hx.symm)).congr_ae_deriv hgrad_ae.symm
    let vi : W1p volume Omega s := W1p.mk valLp gradLp hweak_i
    have hnorm_vi : ‖vi‖ ≤ 2 * ‖wW‖ := by
      have hv_le : ‖valLp‖ ≤ ‖wW‖ :=
        ((pi.norm_compLp_le G₀).trans (by nlinarith [norm_nonneg G₀])).trans
          ((Wkp.norm_iteratedGradient_le 0 _).trans (Wkp.norm_lowerOrder_le 1 wW))
      have hg_le : ‖gradLp‖ ≤ ‖wW‖ :=
        ((ri.norm_compLp_le G₁).trans (by nlinarith [norm_nonneg G₁])).trans
          (Wkp.norm_iteratedGradient_le 1 wW)
      have hsum := W1p.norm_le_norm_value_add_norm_gradient vi
      rw [W1p.value_mk, W1p.gradient_mk] at hsum; linarith
    exact ⟨vi, by simpa only [vi, W1p.value_mk] using hval_ae, hnorm_vi⟩
  choose vi hvi_ae hvi_norm using hcoord_w1p
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    WithLp.toLp 2 fun i : Fin n ↦ if hx : x ∈ closure Ω then M₁ (vi i) ⟨x, hx⟩ else 0
  have hg_cont : ContinuousOn g (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    convert (M₁ (vi i)).continuous using 1; ext x; simp only [x.2, ↓reduceDIte]
  have hg_bnd : ∀ x ∈ closure Ω, ‖g x‖ ≤ Real.sqrt (n : ℝ) * (C_M * ‖wW‖) := fun x hx ↦ by
    have hsq : ‖g x‖ ^ 2 ≤ (n : ℝ) * (C_M * ‖wW‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ (C_M * ‖wW‖) ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h3 : ‖M₁‖ * ‖vi i‖ ≤ C_M * ‖wW‖ := by
        have := mul_le_mul_of_nonneg_left (hvi_norm i) (norm_nonneg M₁); dsimp only [C_M]; linarith
      simpa only [g, WithLp.ofLp_toLp, hx, ↓reduceDIte] using
        ((M₁ (vi i)).norm_apply_le ⟨x, hx⟩).trans ((M₁.le_opNorm (vi i)).trans h3)
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hg_ae : (G₀ : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω] g := by
    have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin n, G₀ x i = g x i := by
      rw [ae_all_iff]; intro i
      filter_upwards [(ae_restrict_iff' hΩo.measurableSet).mpr
          ((hM₁ (vi i)).mono fun x hx hxΩ ↦ show (if h : x ∈ closure Ω then
            M₁ (vi i) ⟨x, h⟩ else 0) = W1p.value (vi i) x by
            simp only [subset_closure hxΩ, ↓reduceDIte]; exact hx hxΩ),
        hvi_ae i] with x hx1 hx2
      simpa only [g, WithLp.ofLp_toLp] using (hx1.trans hx2).symm
    filter_upwards [hall] with x hx; ext i; exact hx i
  exact ⟨g, hg_cont, hg_bnd, hg_ae⟩

private lemma hasWeakFDerivOn_rpow_chain_of_bounds
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_gt1 : 1 < s) (hs_top : s ≠ ⊤)
    {c_w : ℝ} (hcw : 0 < c_w) (r : ℝ)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c : ContinuousOn w (closure Ω)) (hw_low : ∀ x ∈ Ω, c_w ≤ w x)
    (hwW_val : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (closure Ω))
    (hg_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω] g) :
    HasWeakFDerivOn volume ⟨Ω, hΩo⟩ (fun x ↦ (w x) ^ r)
      (fun x ↦ innerSL ℝ ((r * (w x) ^ (r - 1)) • g x)) ∧
    HasWeakFDerivOn volume ⟨Ω, hΩo⟩ (fun x ↦ (r * (w x) ^ (r - 1)) • g x)
      (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
          ((r * (r - 1) * (w x) ^ (r - 2)) • innerSL ℝ (g x)) (g x) +
        (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
          (r * (w x) ^ (r - 1)) (Wkp.iteratedGradient 1 wW x)) := by
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩo⟩
  have hw_weak : HasWeakFDerivOn volume Omega w (fun x ↦ innerSL ℝ (g x)) := by
    have h0 := Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 wW)
    rw [Wkp.value_one, Wkp.value_lowerOrder_one] at h0
    refine (h0.congr_ae hwW_val).congr_ae_deriv ?_
    filter_upwards [hg_ae] with x hx; rw [hx]
  have hrpow_cd : ∀ (m : WithTop ℕ∞) (e : ℝ), ContDiffOn ℝ m (fun t : ℝ ↦ t ^ e) (Ioi 0) :=
    fun m e t ht ↦ (Real.contDiffAt_rpow_const_of_ne ht.ne').contDiffWithinAt
  have hw_maps : MapsTo w Ω (Ioi 0) := fun x hx ↦ hcw.trans_le (hw_low x hx)
  have h1_weak : HasWeakFDerivOn volume Omega (fun x ↦ (w x) ^ r)
      (fun x ↦ innerSL ℝ ((r * (w x) ^ (r - 1)) • g x)) :=
    (hw_weak.contDiffOn_comp (hw_c.mono subset_closure) isOpen_Ioi (hrpow_cd 1 r)
      hw_maps).congr_ae_deriv ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        ext v
        have hd : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * (w x) ^ (r - 1)) (w x) :=
          Real.hasDerivAt_rpow_const (Or.inl (hw_maps hx).ne')
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left,
          hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        ring)
  let h' : ℝ → ℝ := fun t ↦ r * t ^ (r - 1)
  have hh'_cd : ContDiffOn ℝ 1 h' (Ioi 0) := contDiffOn_const.mul (hrpow_cd 1 (r - 1))
  let Dh' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ (r * (r - 1) * (w x) ^ (r - 2)) • innerSL ℝ (g x)
  have hh'_weak : HasWeakFDerivOn volume Omega (fun x ↦ h' (w x)) Dh' :=
    (hw_weak.contDiffOn_comp (hw_c.mono subset_closure) isOpen_Ioi hh'_cd hw_maps).congr_ae_deriv
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
        ext v
        have hd : HasDerivAt h' (r * ((r - 1) * (w x) ^ (r - 1 - 1))) (w x) :=
          (Real.hasDerivAt_rpow_const (Or.inl (hw_maps hx).ne')).const_mul r
        rw [show r - 1 - 1 = r - 2 by ring] at hd
        simp only [Dh', ContinuousLinearMap.comp_apply, hd.hasFDerivAt.fderiv,
          ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
        ring)
  have hg_weak : HasWeakFDerivOn volume Omega g (Wkp.iteratedGradient 1 wW) :=
    (Wkp.hasWeakFDerivOn_iteratedGradient 0 wW).congr_ae hg_ae
  set s' : ℝ≥0∞ := (1 - s⁻¹)⁻¹
  have : Fact (1 ≤ s') := ⟨ENNReal.one_le_inv.mpr tsub_le_self⟩
  have hs'_ne_top : s' ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le]
    exact not_le.mpr (ENNReal.inv_lt_one.mpr hs_gt1)
  have hconj : s'⁻¹ + s⁻¹ ≤ 1 := by
    rw [inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr Fact.out)]
  have hDh'_cont : ContinuousOn Dh' Ω :=
    (continuousOn_const.mul ((hrpow_cd 0 (r - 2)).continuousOn.comp
      (hw_c.mono subset_closure) hw_maps)).smul
      ((innerSL ℝ).continuous.comp_continuousOn (hg_cont.mono subset_closure))
  exact ⟨h1_weak, hh'_weak.bilin_of_memLp
    (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n)))
    (p := s') (p' := s') (q := s) (q' := s) hs'_ne_top hs'_ne_top hs_top hs_top
    hconj hconj hconj hg_weak
    (fun K hK hKΩ ↦ ((hh'_cd.continuousOn.comp (hw_c.mono subset_closure) hw_maps).mono hKΩ
      |>.memLp_restrict_of_subset_isCompact hK hK.measurableSet Subset.rfl s'))
    (fun K hK hKΩ ↦ (hDh'_cont.mono hKΩ).memLp_restrict_of_subset_isCompact hK hK.measurableSet
      Subset.rfl s')
    (fun K hK hKΩ ↦ (hg_cont.mono (hKΩ.trans subset_closure)).memLp_restrict_of_subset_isCompact
      hK hK.measurableSet Subset.rfl s)
    (fun K _ hKΩ ↦
      (Lp.memLp (Wkp.iteratedGradient 1 wW)).mono_measure (Measure.restrict_mono hKΩ le_rfl))⟩

private lemma wkp2_of_lp_weak_chain {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (v₀ : Lp ℝ s (volume.restrict Omega))
    (v₁ : Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Omega))
    (v₂ : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) s (volume.restrict Omega))
    (h1 : HasWeakFDerivOn volume Omega v₀ (fun x ↦ innerSL ℝ (v₁ x)))
    (h2 : HasWeakFDerivOn volume Omega v₁ v₂) :
    ∃ gW : Wkp volume Omega s 2,
      Wkp.value 2 gW = v₀ ∧ ‖gW‖ ≤ ‖v₀‖ + ‖v₁‖ + ‖v₂‖ := by
  let gW₁ : Wkp volume Omega s 1 := W1p.mk v₀ v₁ h1
  have hval₁ : Wkp.value 1 gW₁ = v₀ := (Wkp.value_one gW₁).trans (W1p.value_mk v₀ v₁ h1)
  have hgrad₁ : Wkp.iteratedGradient 0 gW₁ = v₁ :=
    (Wkp.iteratedGradient_zero gW₁).trans (W1p.gradient_mk v₀ v₁ h1)
  have hg2 : HasWeakFDerivOn volume Omega (Wkp.iteratedGradient 0 gW₁) v₂ := hgrad₁ ▸ h2
  let gW : Wkp volume Omega s 2 := Wkp.mk 0 gW₁ v₂ hg2
  refine ⟨gW, (Wkp.value_mk 0 gW₁ v₂ hg2).trans hval₁, ?_⟩
  have hle1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 gW
  rw [Wkp.lowerOrder_mk 0 gW₁ v₂ hg2, Wkp.iteratedGradient_mk 0 gW₁ v₂ hg2] at hle1
  have hle0 : ‖gW₁‖ ≤ ‖v₀‖ + ‖v₁‖ := by
    have h := W1p.norm_le_norm_value_add_norm_gradient (W1p.mk v₀ v₁ h1)
    rwa [W1p.value_mk, W1p.gradient_mk] at h
  exact hle1.trans (add_le_add_left hle0 ‖v₂‖)

private lemma lp_const_bound_of_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    {F : Type} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin n) → F) {K : ℝ} (hK : 0 ≤ K)
    (hf_m : AEStronglyMeasurable f (volume.restrict Ω))
    (hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ K) :
    ∃ v : Lp F s (volume.restrict Ω),
      (v : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f ∧
      ‖v‖ ≤ K * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hs_top
  have hmem : MemLp f s (volume.restrict Ω) := MemLp.of_bound hf_m K hpt
  refine ⟨hmem.toLp f, hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  have hle : eLpNorm f s (volume.restrict Ω) ≤
      ENNReal.ofReal K * (volume.restrict Ω) univ ^ (1 / s.toReal) := by
    rw [mul_comm, one_div]; exact eLpNorm_le_of_ae_bound (p := s) hf_m hpt
  have hfin : ENNReal.ofReal K * (volume.restrict Ω) univ ^ (1 / s.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  exact (ENNReal.toReal_mono hfin hle).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK])

private lemma lp_dom_bound_of_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (f : EuclideanSpace ℝ (Fin n) → F) (g : Lp G s (volume.restrict Ω)) {c : ℝ} (hc : 0 ≤ c)
    (hf_m : AEStronglyMeasurable f (volume.restrict Ω))
    (hpt : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ c * ‖g x‖) :
    ∃ v : Lp F s (volume.restrict Ω),
      (v : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Ω] f ∧ ‖v‖ ≤ c * ‖g‖ := by
  have hmem : MemLp f s (volume.restrict Ω) :=
    ((Lp.memLp g).norm.const_mul c).of_le hf_m
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨hmem.toLp f, hmem.coeFn_toLp,
    Lp.norm_le_mul_norm_of_ae_le_mul (f := hmem.toLp f) (g := g) (c := c)
      (by filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1])⟩

private lemma exists_lp_rpow_derivatives_of_bounds
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    {c_w M_w C_M : ℝ} (hcw : 0 < c_w) (r : ℝ)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_c : ContinuousOn w (closure Ω)) (hw_bnd : ∀ x ∈ Ω, c_w ≤ w x ∧ w x ≤ M_w)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_cont : ContinuousOn g (closure Ω))
    (hg_bnd : ∀ x ∈ closure Ω, ‖g x‖ ≤ Real.sqrt (n : ℝ) * (C_M * ‖wW‖))
    (hg_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _)
      =ᵐ[volume.restrict Ω] g) :
    ∃ (v₀ : Lp ℝ s (volume.restrict Ω))
      (v₁ : Lp (EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω))
      (v₂ : Lp (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) s (volume.restrict Ω)),
      (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] (fun x ↦ (w x) ^ r) ∧
      (v₁ : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
        (fun x ↦ (r * (w x) ^ (r - 1)) • g x) ∧
      (v₂ : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict Ω]
        (fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
            ((r * (r - 1) * (w x) ^ (r - 2)) • innerSL ℝ (g x)) (g x) +
          (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
            (r * (w x) ^ (r - 1)) (Wkp.iteratedGradient 1 wW x)) ∧
      ‖v₀‖ ≤ max (c_w ^ r) (M_w ^ r) * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal ∧
      ‖v₁‖ ≤ |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1)) * ‖wW‖ ∧
      ‖v₂‖ ≤ |r * (r - 1)| * max (c_w ^ (r - 2)) (M_w ^ (r - 2)) * (n : ℝ) * C_M ^ 2 *
          ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal * ‖wW‖ ^ 2 +
        |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1)) * ‖wW‖ := by
  set B0 : ℝ := max (c_w ^ r) (M_w ^ r)
  set B1 : ℝ := |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1))
  set B2 : ℝ := |r * (r - 1)| * max (c_w ^ (r - 2)) (M_w ^ (r - 2))
  have hB0_nn : 0 ≤ B0 := le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _)
  have hB1_nn : 0 ≤ B1 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have hB2_nn : 0 ≤ B2 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have hpow_bnd : ∀ (e : ℝ) {t : ℝ}, c_w ≤ t → t ≤ M_w → t ^ e ≤ max (c_w ^ e) (M_w ^ e) :=
    fun e {t} h1 h2 ↦ by
      by_cases he : 0 ≤ e
      · exact (Real.rpow_le_rpow (hcw.trans_le h1).le h2 he).trans (le_max_right _ _)
      · push Not at he; exact (Real.rpow_le_rpow_of_nonpos hcw h1 he.le).trans (le_max_left _ _)
  have hrpow_cont : ∀ e : ℝ, ContinuousOn (fun t : ℝ ↦ t ^ e) (Ioi 0) :=
    fun e t ht ↦ (Real.continuousAt_rpow_const t e (Or.inl ht.ne')).continuousWithinAt
  have hw_maps : MapsTo w Ω (Ioi 0) := fun x hx ↦ hcw.trans_le (hw_bnd x hx).1
  obtain ⟨v₀, hv₀_ae, hv₀_n⟩ := lp_const_bound_of_ae hs_top (fun x ↦ (w x) ^ r) hB0_nn
    (((hrpow_cont r).comp (hw_c.mono subset_closure) hw_maps).aestronglyMeasurable
      hΩo.measurableSet)
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hcw.trans_le (hw_bnd x hx).1).le _)]
      exact hpow_bnd r (hw_bnd x hx).1 (hw_bnd x hx).2)
  obtain ⟨v₁, hv₁_ae, hv₁_n⟩ := lp_dom_bound_of_ae (fun x ↦ (r * (w x) ^ (r - 1)) • g x)
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW)) hB1_nn
    (((continuousOn_const.mul ((hrpow_cont (r - 1)).comp (hw_c.mono subset_closure)
      hw_maps)).smul (hg_cont.mono subset_closure)).aestronglyMeasurable hΩo.measurableSet)
    (by
      filter_upwards [ae_restrict_mem hΩo.measurableSet, hg_ae] with x hx hgx
      rw [← hgx, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hcw.trans_le (hw_bnd x hx).1).le _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hpow_bnd (r - 1) (hw_bnd x hx).1 (hw_bnd x hx).2) (abs_nonneg r)) (norm_nonneg _))
  have hv₁_n' : ‖v₁‖ ≤ B1 * ‖wW‖ := hv₁_n.trans (mul_le_mul_of_nonneg_left
    ((Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 wW)).trans (Wkp.norm_lowerOrder_le 1 wW))
    hB1_nn)
  let Dh' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ (r * (r - 1) * (w x) ^ (r - 2)) • innerSL ℝ (g x)
  have hDh'_cont : ContinuousOn Dh' Ω :=
    (continuousOn_const.mul ((hrpow_cont (r - 2)).comp (hw_c.mono subset_closure) hw_maps)).smul
      ((innerSL ℝ).continuous.comp_continuousOn (hg_cont.mono subset_closure))
  let T1 := fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL _
    (Dh' x) (g x)
  let T2 := fun x ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR _
    (r * (w x) ^ (r - 1)) (Wkp.iteratedGradient 1 wW x)
  obtain ⟨vT1, hvT1_ae, hvT1_n⟩ := lp_const_bound_of_ae hs_top T1
    (K := B2 * (n : ℝ) * C_M ^ 2 * ‖wW‖ ^ 2) (by positivity)
    ((((ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompL
      (EuclideanSpace ℝ (Fin n))).continuous₂.comp_continuousOn
      (hDh'_cont.prodMk (hg_cont.mono subset_closure))).aestronglyMeasurable hΩo.measurableSet)
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(r * (r - 1) * (w x) ^ (r - 2) * ⟪g x, v⟫_ℝ) • g x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hcw.trans_le (hw_bnd x hx).1).le _)]
      have hgx_sq : ‖g x‖ ^ 2 ≤ (n : ℝ) * C_M ^ 2 * ‖wW‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hg_bnd x (subset_closure hx)) 2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow] at this; linarith
      have hcoeff : |r * (r - 1)| * (w x) ^ (r - 2) ≤ B2 :=
        mul_le_mul_of_nonneg_left (hpow_bnd (r - 2) (hw_bnd x hx).1 (hw_bnd x hx).2) (abs_nonneg _)
      calc |r * (r - 1)| * (w x) ^ (r - 2) * |⟪g x, v⟫_ℝ| * ‖g x‖
          ≤ B2 * (‖g x‖ * ‖v‖) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hcoeff (abs_real_inner_le_norm _ _) (abs_nonneg _) hB2_nn) (norm_nonneg _)
        _ = B2 * ‖g x‖ ^ 2 * ‖v‖ := by ring
        _ ≤ B2 * ((n : ℝ) * C_M ^ 2 * ‖wW‖ ^ 2) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgx_sq hB2_nn) (norm_nonneg _)
        _ = _ := by ring)
  obtain ⟨vT2, hvT2_ae, hvT2_n⟩ := lp_dom_bound_of_ae T2 (Wkp.iteratedGradient 1 wW) hB1_nn
    ((((ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).precompR
      (EuclideanSpace ℝ (Fin n))).continuous₂.comp_aestronglyMeasurable₂
      ((continuousOn_const.mul ((hrpow_cont (r - 1)).comp (hw_c.mono subset_closure)
        hw_maps)).aestronglyMeasurable hΩo.measurableSet)
      (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 wW))))
    ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(r * (w x) ^ (r - 1)) • (Wkp.iteratedGradient 1 wW x v)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hcw.trans_le (hw_bnd x hx).1).le _)]
      calc |r| * (w x) ^ (r - 1) * ‖Wkp.iteratedGradient 1 wW x v‖
          ≤ B1 * (‖Wkp.iteratedGradient 1 wW x‖ * ‖v‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (hpow_bnd (r - 1) (hw_bnd x hx).1 (hw_bnd x hx).2) (abs_nonneg _))
              ((Wkp.iteratedGradient 1 wW x).le_opNorm v) (norm_nonneg _) hB1_nn
        _ = B1 * ‖Wkp.iteratedGradient 1 wW x‖ * ‖v‖ := by ring)
  have hvT2_n' : ‖vT2‖ ≤ B1 * ‖wW‖ :=
    hvT2_n.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 wW) hB1_nn)
  refine ⟨v₀, v₁, vT1 + vT2, hv₀_ae, hv₁_ae, ?_, hv₀_n, hv₁_n', ?_⟩
  · filter_upwards [Lp.coeFn_add vT1 vT2, hvT1_ae, hvT2_ae] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  · linarith [norm_add_le vT1 vT2]

/-- **Under standard Lean axioms, supercritical `W^{2,s}` (`s > n`) chain rule for real power maps
`w ↦ w ^ r`.**
On a bounded open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), for `n < s < ∞`, `0 < c_w`, and `r : ℝ`,
there exists a universal constant `C > 0` such that for every `wW ∈ W^{2,s}(Ω)` agreeing a.e. with
a continuous function `w` on `closure Ω` bounded in `[c_w, M_w]`, the composition `x ↦ (w x) ^ r`
belongs to `W^{2,s}(Ω)` with norm at most `C * (1 + ‖wW‖ + ‖wW‖ ^ 2)`. -/
theorem exists_wkp_rpow_of_bounds
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {c_w M_w : ℝ} (hcw : 0 < c_w) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) {w : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn w (closure Ω) →
        (∀ x ∈ Ω, c_w ≤ w x ∧ w x ≤ M_w) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
        ∃ gW : Wkp volume ⟨Ω, hΩo⟩ s 2,
          (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
            (fun x ↦ (w x) ^ r) ∧
          ‖gW‖ ≤ C * (1 + ‖wW‖ + ‖wW‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨C_M, _, hex_grad⟩ := exists_continuousOn_closure_grad_of_wkp2 hn hΩo hΩb hΩc hs hs_top
  set V_s : ℝ := ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast hn) hs
  have hVs_nn : 0 ≤ V_s := ENNReal.toReal_nonneg
  set B0 : ℝ := max (c_w ^ r) (M_w ^ r)
  set B1 : ℝ := |r| * max (c_w ^ (r - 1)) (M_w ^ (r - 1))
  set B2 : ℝ := |r * (r - 1)| * max (c_w ^ (r - 2)) (M_w ^ (r - 2))
  have hB0_nn : 0 ≤ B0 := le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _)
  have hB1_nn : 0 ≤ B1 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have hB2_nn : 0 ≤ B2 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  set C : ℝ := 1 + B0 * V_s + B1 + B1 + B2 * (n : ℝ) * C_M ^ 2 * V_s
  refine ⟨C, by positivity, fun wW {w} hw_c hw_bnd hwW_val ↦ ?_⟩
  obtain ⟨g, hg_cont, hg_bnd, hg_ae⟩ := hex_grad wW
  obtain ⟨h1_weak, hB_weak⟩ := hasWeakFDerivOn_rpow_chain_of_bounds hΩo hs_gt1 hs_top hcw r wW
    hw_c (fun x hx ↦ (hw_bnd x hx).1) hwW_val hg_cont hg_ae
  obtain ⟨v₀, v₁, v₂, hv₀_ae, hv₁_ae, hv₂_ae, hv₀_n, hv₁_n, hv₂_n⟩ :=
    exists_lp_rpow_derivatives_of_bounds hΩo hs_top hcw r wW hw_c hw_bnd hg_cont hg_bnd hg_ae
  obtain ⟨gW, hgW_val, hgW_le⟩ := wkp2_of_lp_weak_chain (Omega := ⟨Ω, hΩo⟩) v₀ v₁ v₂
    ((h1_weak.congr_ae hv₀_ae.symm).congr_ae_deriv
      (by filter_upwards [hv₁_ae] with x hx; rw [hx]))
    ((hB_weak.congr_ae hv₁_ae.symm).congr_ae_deriv hv₂_ae.symm)
  refine ⟨gW, hgW_val ▸ hv₀_ae, ?_⟩
  have hnn_w : 0 ≤ ‖wW‖ := norm_nonneg wW
  have hnn_w2 : 0 ≤ ‖wW‖ ^ 2 := sq_nonneg ‖wW‖
  have hC1 : B0 * V_s ≤ C := by
    dsimp only [C]; linarith [show 0 ≤ B2 * (n : ℝ) * C_M ^ 2 * V_s by positivity]
  have hC2 : B1 + B1 ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ B0 * V_s by positivity, show 0 ≤ B2 * (n : ℝ) * C_M ^ 2 * V_s by positivity]
  have hC3 : B2 * (n : ℝ) * C_M ^ 2 * V_s ≤ C := by
    dsimp only [C]; linarith [show 0 ≤ B0 * V_s by positivity]
  calc ‖gW‖ ≤ B0 * V_s + (B1 + B1) * ‖wW‖ + (B2 * (n : ℝ) * C_M ^ 2 * V_s) * ‖wW‖ ^ 2 := by
        linarith
    _ ≤ C * 1 + C * ‖wW‖ + C * ‖wW‖ ^ 2 := by nlinarith
    _ = C * (1 + ‖wW‖ + ‖wW‖ ^ 2) := by ring

/-- Lowering a `W^{2,s}(Ω)` function to `W^{2,r}(Ω)` for `1 ≤ r ≤ s` on a bounded open set `Ω`,
preserving both the value and the driftless strong non-divergence operator a.e. -/
theorem exists_wkp_lower_exponent {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ r)] (hrs : r ≤ s)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    ∃ wWr : Wkp volume ⟨Ω, hΩo⟩ r 2,
      (Wkp.value 2 wWr : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] Wkp.value 2 wW ∧
      strongNonDivergenceOp a 0 0 wWr =ᵐ[volume.restrict Ω] strongNonDivergenceOp a 0 0 wW := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨G, hG0, hG1, hGs, hGtop⟩ := Wkp.exists_iteratedGradient_chain 1 wW
  obtain ⟨wWr, hwWr_val, hwWr_grad⟩ := Wkp.exists_value_iteratedGradient_ae_eq_of_chain
    (p := r) 1 ((Lp.memLp (Wkp.value 2 wW)).mono_exponent hrs) hG0 hG1
    (fun i hi ↦ (hGs i hi).mono_exponent hrs)
  refine ⟨wWr, hwWr_val, ?_⟩
  filter_upwards [hwWr_grad.trans hGtop] with x hx
  simp only [strongNonDivergenceOp_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero, hx]

/-- Construct a `W^{2,s}(Ω)` representative for a `C³(Ω)` function `ψ` with derivatives up to order
`3` bounded by `Mψ`, together with an explicit uniform Sobolev norm bound. -/
theorem exists_wkp_of_contDiffOn_three {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ : ℝ} (hMψ : 0 ≤ Mψ)
    (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ) :
    ∃ ψW : Wkp volume ⟨Ω, hΩo⟩ s 2,
      (Wkp.value 2 ψW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] ψ ∧
      ‖ψW‖ ≤ 3 * Mψ * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hψ2 : ContDiffOn ℝ 2 ψ Ω := hψ_cd.of_le (by norm_num)
  have hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i ψ) s (volume.restrict Ω) := fun i hi ↦
    MemLp.of_bound ((ContinuousOn.continuousOn_iteratedFDeriv hψ2 hΩo
      (by exact_mod_cast hi)).aestronglyMeasurable hΩo.measurableSet) Mψ
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ hψ_bdd i (by omega) x hx)
  obtain ⟨ψW, hψW⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := ⟨Ω, hΩo⟩)
    (p := s) 2 hψ2 hmem
  refine ⟨ψW, hψW, ?_⟩
  have hterm : ∀ i ∈ Finset.range 3,
      lpNorm (iteratedFDeriv ℝ i ψ) s (volume.restrict Ω) ≤
        Mψ * ((volume.restrict Ω) univ ^ (1 / s.toReal)).toReal := fun i hi ↦ by
    have hi2 : i ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae hs_top (iteratedFDeriv ℝ i ψ) hMψ
      (hmem i hi2).aestronglyMeasurable
      ((ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ hψ_bdd i (by omega) x hx)
    rw [Lp.norm_def, eLpNorm_congr_ae hv_ae] at hv_n; exact hv_n
  exact ((Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 ψW hψ2 hψW).trans
    (Finset.sum_le_sum hterm)).trans_eq (by simp [Finset.sum_const]; ring)

end MorreyAndChainRule

/-! ### Section 3: Under standard Lean axioms, uniform Calderón–Zygmund `W^{2,p}` estimate over
Hölder families -/

section UniformCalderonZygmund

private lemma exists_lp_strongNonDivergenceOp_sub_coeff
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a₁ a₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha₁ : ContinuousOn a₁ (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (ha₂ : ContinuousOn a₂ (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hdiff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ∀ i j : Fin n,
      |a₁ x i j - a₂ x i j| ≤ δ)
    (u : Wkp volume Omega p 2) :
    ∃ d : Lp ℝ p (volume.restrict Omega),
      (d : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
        (fun x ↦ strongNonDivergenceOp a₁ 0 0 u x - strongNonDivergenceOp a₂ 0 0 u x) ∧
      ‖d‖ ≤ (n : ℝ) ^ 2 * δ * ‖u‖ := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    strongNonDivergenceOp a₁ 0 0 u x - strongNonDivergenceOp a₂ 0 0 u x
  have hf_meas : AEStronglyMeasurable f (volume.restrict Omega) := by
    have h1 : ∀ a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
        ContinuousOn a (Omega : Set (EuclideanSpace ℝ (Fin n))) →
        AEStronglyMeasurable (strongNonDivergenceOp a 0 0 u) (volume.restrict Omega) :=
      fun a ha ↦ by
        have heq : strongNonDivergenceOp a 0 0 u = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
            a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ := by ext x; simp [strongNonDivergenceOp_apply]
        rw [heq]
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            (((continuous_apply_apply i j).comp_continuousOn ha).aestronglyMeasurable
              Omega.isOpen.measurableSet).mul
              (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
                (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u))).inner
                aestronglyMeasurable_const)
    exact (h1 a₁ ha₁).sub (h1 a₂ ha₂)
  have hf_pt : ∀ᵐ x ∂volume.restrict Omega,
      ‖f x‖ ≤ ((n : ℝ) ^ 2 * δ) * ‖Wkp.iteratedGradient 1 u x‖ :=
    (ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ↦ by
      have hsub : f x = ∑ i : Fin n, ∑ j : Fin n, (a₁ x i j - a₂ x i j) *
          ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ := by
        simp only [f, strongNonDivergenceOp_apply, Pi.zero_apply, inner_zero_left, zero_mul,
          add_zero, ← Finset.sum_sub_distrib, ← sub_mul]
      rw [hsub]
      calc ‖∑ i : Fin n, ∑ j : Fin n, (a₁ x i j - a₂ x i j) *
              ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(a₁ x i j - a₂ x i j) *
              ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ * ‖Wkp.iteratedGradient 1 u x‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have hin : |⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                  EuclideanSpace.single j 1⟫_ℝ| ≤ ‖Wkp.iteratedGradient 1 u x‖ :=
                (abs_real_inner_le_norm _ _).trans (by
                  simpa [PiLp.norm_single] using
                    (Wkp.iteratedGradient 1 u x).le_opNorm (EuclideanSpace.single i 1))
              exact mul_le_mul (hdiff x hx i j) hin (abs_nonneg _) hδ
        _ = ((n : ℝ) ^ 2 * δ) * ‖Wkp.iteratedGradient 1 u x‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨d, hd_ae, hd_n⟩ := lp_dom_bound_of_ae f (Wkp.iteratedGradient 1 u) (by positivity)
    hf_meas hf_pt
  exact ⟨d, hd_ae, hd_n.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 u)
    (by positivity))⟩

private lemma exists_subseq_tendstoUniformlyOn_matrix_holder
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    {β : ℝ≥0} (hβ : 0 < β) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ak : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h_bnd : ∀ k, ∀ x ∈ S, ∀ i j : Fin n, |ak k x i j| ≤ M)
    (h_hol : ∀ k, ∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ ak k x i j) S) :
    ∃ (a_lim : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℕ),
      StrictMono σ ∧ ContinuousOn a_lim S ∧
      ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ S, ∀ i j' : Fin n,
        |ak (σ j) x i j' - a_lim x i j'| < ε := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let fk : ℕ → (S →ᵇ (Fin n → Fin n → ℝ)) := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x i j ↦ ak k x.1 i j, continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuousOn_iff_continuous_domRestrict.mp ((h_hol k i j).continuousOn hβ))⟩
  have hcomp : IsCompact (closure (range fk)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Fin n → Fin n → ℝ) M)
      (isCompact_closedBall _ _) (range fk) ?_ ?_
    · rintro _ x ⟨k, rfl⟩
      rw [mem_closedBall_zero_iff, Pi.norm_def]
      refine le_trans (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_))
        (Real.coe_toNNReal M hM).le
      rw [Pi.nnNorm_def]
      refine Finset.sup_le fun j _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]
      simpa only [fk, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        coe_nnNorm, Real.norm_eq_abs] using h_bnd k x.1 x.2 i j
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ K * t ^ (β : ℝ)) ?_ _ ?_
      · simpa [Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne'] using
          ((Real.continuousAt_rpow_const 0 (β : ℝ) (Or.inr (NNReal.coe_nonneg β))).tendsto.const_mul
            K)
      · rintro x y ⟨_, k, rfl⟩
        rw [dist_eq_norm, Pi.norm_def]
        have hle : ∀ i : Fin n, ‖(fk k x - fk k y) i‖₊ ≤
            (K * dist x y ^ (β : ℝ)).toNNReal := fun i ↦ by
          rw [Pi.nnNorm_def]
          refine Finset.sup_le fun j _ ↦ ?_
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
          simpa only [fk, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
            Pi.sub_apply, coe_nnNorm, Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq,
            Real.coe_toNNReal K hK] using (h_hol k i j).dist_le x.2 y.2
        have hsup := Finset.univ.sup_le fun i _ ↦ hle i
        exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ (by positivity))
  obtain ⟨f_lim, -, σ, hσ, hlim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  let a_lim : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    if hx : x ∈ S then f_lim ⟨x, hx⟩ else 0
  have ha_cont : ContinuousOn a_lim S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : S.domRestrict a_lim = (f_lim : S → Matrix (Fin n) (Fin n) ℝ) := by
      funext x; change (if hx : x.1 ∈ S then f_lim ⟨x.1, hx⟩ else 0) = f_lim x
      simp only [x.2, ↓reduceDIte]
    rw [hfun]; exact f_lim.continuous
  refine ⟨a_lim, σ, hσ, ha_cont, fun ε hε ↦ ?_⟩
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨J, fun j hj x hx i j' ↦ ?_⟩
  have hd : dist (fk (σ j) ⟨x, hx⟩) (f_lim ⟨x, hx⟩) < ε :=
    (BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : S)).trans_lt (hJ j hj)
  have hcoord : |ak (σ j) x i j' - a_lim x i j'| ≤ dist (fk (σ j) ⟨x, hx⟩) (f_lim ⟨x, hx⟩) := by
    have h1 : ‖(fk (σ j) ⟨x, hx⟩ - f_lim ⟨x, hx⟩) i j'‖ ≤ ‖fk (σ j) ⟨x, hx⟩ - f_lim ⟨x, hx⟩‖ :=
      (norm_le_pi_norm ((fk (σ j) ⟨x, hx⟩ - f_lim ⟨x, hx⟩) i) j').trans
        (norm_le_pi_norm (fk (σ j) ⟨x, hx⟩ - f_lim ⟨x, hx⟩) i)
    have ha_eq : a_lim x = f_lim ⟨x, hx⟩ := by
      change (if h : x ∈ S then f_lim ⟨x, h⟩ else 0) = f_lim ⟨x, hx⟩; simp only [hx, ↓reduceDIte]
    simpa only [fk, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, ha_eq,
      Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using h1
  exact hcoord.trans_lt hd

/-- Scalar multiplication a.e. linearity for the pure second-order `strongNonDivergenceOp a 0 0`. -/
theorem strongNonDivergenceOp_smul_zero_ae {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (v : Wkp volume Omega p 2) :
    strongNonDivergenceOp a 0 0 (s • v) =ᵐ[volume.restrict Omega]
      fun x ↦ s * strongNonDivergenceOp a 0 0 v x := by
  have hh := ((Wkp.iteratedGradientL_apply 1 (s • v)).symm.trans
    ((Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := p) 1).map_smul s v)).trans
    (congrArg (s • ·) (Wkp.iteratedGradientL_apply 1 v))
  filter_upwards [Lp.coeFn_smul s (Wkp.iteratedGradient 1 v)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.smul_apply,
    smul_apply, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Subtraction a.e. linearity for the pure second-order `strongNonDivergenceOp a 0 0`. -/
theorem strongNonDivergenceOp_sub_zero_ae {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v : Wkp volume Omega p 2) :
    strongNonDivergenceOp a 0 0 (u - v) =ᵐ[volume.restrict Omega]
      fun x ↦ strongNonDivergenceOp a 0 0 u x - strongNonDivergenceOp a 0 0 v x := by
  have hh := ((Wkp.iteratedGradientL_apply 1 (u - v)).symm.trans
    ((Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := p) 1).map_sub u v)).trans
    (congrArg₂ (· - ·) (Wkp.iteratedGradientL_apply 1 u) (Wkp.iteratedGradientL_apply 1 v))
  filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 u)
    (Wkp.iteratedGradient 1 v)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply,
    hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.sub_apply,
    sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

/-- **Under standard Lean axioms, uniform global boundary Calderón–Zygmund `W^{2,p}` coercive and
inhomogeneous
estimate over uniformly elliptic `C^{0,β}` matrix families.** -/
theorem calderonZygmund_uniform_holder_w2p_estimate
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {lam Lam K : ℝ} {β : ℝ≥0} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ : 0 < β) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) →
        ∀ (v : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict Omega)),
          HasZeroDirichletTrace v →
          strongNonDivergenceOp a 0 0 v =ᵐ[volume.restrict Omega] f →
          ‖v‖ ≤ C * ‖f‖) ∧
      (∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) →
        ∀ (u g : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict Omega)),
          HasZeroDirichletTrace (u - g) →
          strongNonDivergenceOp a 0 0 u =ᵐ[volume.restrict Omega] f →
          ‖u‖ ≤ C * (‖f‖ + ‖g‖)) := by
  have hhom : ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) →
        ∀ (v : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict Omega)),
          HasZeroDirichletTrace v →
          strongNonDivergenceOp a 0 0 v =ᵐ[volume.restrict Omega] f →
          ‖v‖ ≤ C₀ * ‖f‖ := by
    by_contra hno; push Not at hno
    have hex : ∀ k : ℕ, ∃ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (v : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict Omega)),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam ∧
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) ∧
        HasZeroDirichletTrace v ∧
        strongNonDivergenceOp a 0 0 v =ᵐ[volume.restrict Omega] f ∧
        ‖v‖ = 1 ∧ ‖f‖ ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨a, ha_ell, ha_hol, v, f, hv0, heq, hgt⟩ := hno ((k : ℝ) + 1) (by positivity)
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hgt
      let scale : ℝ := ‖v‖⁻¹
      have hs_pos : 0 < scale := inv_pos.mpr hv_pos
      refine ⟨a, scale • v, scale • f, ha_ell, ha_hol, hv0.smul scale, ?_, ?_, ?_⟩
      · filter_upwards [strongNonDivergenceOp_smul_zero_ae a scale v, heq,
          Lp.coeFn_smul scale f] with x h1 h2 h3
        rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul]
      · rw [norm_smul, Real.norm_of_nonneg hs_pos.le, inv_mul_cancel₀ hv_pos.ne']
      · rw [norm_smul, Real.norm_of_nonneg hs_pos.le, one_div, inv_mul_le_iff₀ hv_pos, mul_comm]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact (le_inv_mul_iff₀ hk_pos).mpr hgt.le
    choose ak vk fk hak_ell hak_hol hvk0 hvk_pde hvk_norm hfk_norm using hex
    have hak_bnd : ∀ k, ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ∀ i j : Fin n, |ak k x i j| ≤ Lam := fun k x hx i j ↦ by
      have : (nhdsWithin x (Omega : Set (EuclideanSpace ℝ (Fin n)))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hx
      exact le_of_tendsto
        ((((hak_hol k i j).continuousOn hβ x hx).abs).mono_left (nhdsWithin_mono x subset_closure))
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hak_ell k).abs_apply_le hy i j)
    obtain ⟨a_lim, σ, hσ, ha_lim_cont, hlim_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_matrix_holder hΩ.isCompact_closure hβ
        (hlam.trans_le hlamLam).le hK ak hak_bnd hak_hol
    have hbil_tend : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ∀ η ξ : EuclideanSpace ℝ (Fin n),
          Tendsto (fun m ↦ WithLp.ofLp η ⬝ᵥ (ak (σ m) x *ᵥ WithLp.ofLp ξ)) atTop
            (𝓝 (WithLp.ofLp η ⬝ᵥ (a_lim x *ᵥ WithLp.ofLp ξ))) := fun x hx η ξ ↦ by
      have hts : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ → ℝ) (l : Fin n → ℝ),
          (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) →
          Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, l i)) := fun s f l ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hf; simp only [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simp only [dotProduct, Matrix.mulVec]
      refine hts _ _ _ fun i _ ↦ tendsto_const_nhds.mul
        (hts _ _ _ fun j _ ↦ Tendsto.mul ?_ tendsto_const_nhds)
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨J, hJ⟩ := hlim_unif ε hε
      exact ⟨J, fun m hm ↦ by simpa [Real.dist_eq] using hJ m hm x (subset_closure hx) i j⟩
    have ha_lim_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a_lim lam Lam :=
      uniformlyEllipticOn_iff.mpr ⟨hlam, hlamLam, fun {x} hx ↦
        ⟨fun ξ ↦ ge_of_tendsto (by simpa [Matrix.toQuadraticForm'_apply] using hbil_tend x hx ξ ξ)
          (Eventually.of_forall fun m ↦ (hak_ell (σ m)).lower_bound hx ξ),
         fun η ξ ↦ le_of_tendsto (hbil_tend x hx η ξ).abs
          (Eventually.of_forall fun m ↦ (hak_ell (σ m)).upper_bound hx η ξ)⟩⟩
    obtain ⟨C_lim, hC_lim_pos, hC_lim⟩ := calderonZygmund_global_w2p_coercive_estimate
      hn (mu := volume) hp hp_top hΩ ha_lim_cont ha_lim_ell
      (b := 0) (c := 0) (β := 0) (γ := 0)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun _ ↦ le_rfl)
    set ε : ℝ := 1 / (4 * C_lim * ((n : ℝ) ^ 2 + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨J₁, hJ₁⟩ := hlim_unif ε hε
    obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (4 * C_lim)
    let m : ℕ := max J₁ J₂
    have hak_cont : ContinuousOn (ak (σ m)) (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        ((hak_hol (σ m) i j).continuousOn hβ).mono subset_closure
    obtain ⟨d, hd_ae, hd_norm⟩ := exists_lp_strongNonDivergenceOp_sub_coeff hε.le
      (ha_lim_cont.mono subset_closure) hak_cont
      (fun x hx i j ↦ by
        rw [abs_sub_comm]; exact (hJ₁ m (le_max_left _ _) x (subset_closure hx) i j).le)
      (vk (σ m))
    have hLlim_eq : strongNonDivergenceOp a_lim 0 0 (vk (σ m)) =ᵐ[volume.restrict Omega]
        ((fk (σ m) + d : Lp ℝ p (volume.restrict Omega)) : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [hvk_pde (σ m), hd_ae, Lp.coeFn_add (fk (σ m)) d] with x h1 h2 h3
      rw [h3, Pi.add_apply, ← h1, h2]; ring
    have hbound := hC_lim (vk (σ m)) (fk (σ m) + d) (hvk0 (σ m)) hLlim_eq
    have hfk_small : ‖fk (σ m)‖ ≤ 1 / (4 * C_lim) := by
      have hm_le : (J₂ : ℝ) ≤ (σ m : ℝ) := by
        exact_mod_cast (le_max_right J₁ J₂).trans (hσ.id_le m)
      exact (hfk_norm (σ m)).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hd_small : ‖d‖ ≤ 1 / (4 * C_lim) := by
      rw [hvk_norm (σ m), mul_one] at hd_norm
      calc ‖d‖ ≤ (n : ℝ) ^ 2 * ε := hd_norm
        _ ≤ ((n : ℝ) ^ 2 + 1) * (1 / (4 * C_lim * ((n : ℝ) ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) hε.le
        _ = 1 / (4 * C_lim) := by field_simp [hC_lim_pos.ne']
    have hsum_le : ‖fk (σ m) + d‖ ≤ 1 / (2 * C_lim) := by
      calc ‖fk (σ m) + d‖ ≤ ‖fk (σ m)‖ + ‖d‖ := norm_add_le _ _
        _ ≤ 1 / (4 * C_lim) + 1 / (4 * C_lim) := add_le_add hfk_small hd_small
        _ = 1 / (2 * C_lim) := by ring
    have hcontra : (1 : ℝ) ≤ 1 / 2 := by
      rw [hvk_norm (σ m)] at hbound
      calc (1 : ℝ) ≤ C_lim * ‖fk (σ m) + d‖ := hbound
        _ ≤ C_lim * (1 / (2 * C_lim)) := mul_le_mul_of_nonneg_left hsum_le hC_lim_pos.le
        _ = 1 / 2 := by field_simp [hC_lim_pos.ne']
    norm_num at hcontra
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hhom
  set M_op : ℝ := (n : ℝ) ^ 2 * Lam
  set C : ℝ := max C₀ (C₀ * M_op + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos,
    fun a ha_ell ha_hol v f hv0 heq ↦
      (hC₀ a ha_ell ha_hol v f hv0 heq).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)),
    fun a ha_ell ha_hol u g f hug heq ↦ ?_⟩
  have ha_cont : ContinuousOn a (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((ha_hol i j).continuousOn hβ).mono subset_closure
  obtain ⟨Lg, hLg_ae, hLg_norm⟩ := exists_lp_strongNonDivergenceOp_sub_coeff (a₁ := a) (a₂ := 0)
    (hlam.trans_le hlamLam).le ha_cont continuousOn_const
    (fun x hx i j ↦ by simpa using ha_ell.abs_apply_le hx i j) g
  have hLg_eq : strongNonDivergenceOp a 0 0 g =ᵐ[volume.restrict Omega]
      (Lg : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [hLg_ae] with x hx
    have h0 : strongNonDivergenceOp (0 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        0 0 g x = 0 := by simp [strongNonDivergenceOp_apply]
    rw [h0, sub_zero] at hx; exact hx.symm
  have hsub_pde : strongNonDivergenceOp a 0 0 (u - g) =ᵐ[volume.restrict Omega]
      ((f - Lg : Lp ℝ p (volume.restrict Omega)) : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [strongNonDivergenceOp_sub_zero_ae a u g, heq, hLg_eq,
      Lp.coeFn_sub f Lg] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, Pi.sub_apply]
  have hdiff := hC₀ a ha_ell ha_hol (u - g) (f - Lg) hug hsub_pde
  have h1 : C₀ * ‖f - Lg‖ ≤ C₀ * ‖f‖ + C₀ * M_op * ‖g‖ :=
    (mul_le_mul_of_nonneg_left (show ‖f - Lg‖ ≤ ‖f‖ + M_op * ‖g‖ by
      linarith [norm_sub_le f Lg]) hC₀_pos.le).trans_eq (by ring)
  have hu_le : ‖u‖ ≤ ‖u - g‖ + ‖g‖ := by simpa [sub_add_cancel] using norm_add_le (u - g) g
  linarith [mul_le_mul_of_nonneg_right (le_max_left C₀ (C₀ * M_op + 1)) (norm_nonneg f),
    mul_le_mul_of_nonneg_right (le_max_right C₀ (C₀ * M_op + 1)) (norm_nonneg g)]

/-- **Under standard Lean axioms, uniform `W^{2,p}` perturbation stability across varying
uniformly elliptic
`C^{0,β}` coefficient matrices.** -/
theorem calderonZygmund_uniform_holder_w2p_stability
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {lam Lam K : ℝ} {β : ℝ≥0} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ : 0 < β) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a₁ a₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) {δ : ℝ}, 0 ≤ δ →
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a₁ lam Lam →
        (∀ i j : Fin n, HolderOnWith K.toNNReal β (fun x ↦ a₁ x i j)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin n))))) →
        ContinuousOn a₂ (Omega : Set (EuclideanSpace ℝ (Fin n))) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ∀ i j : Fin n,
          |a₁ x i j - a₂ x i j| ≤ δ) →
        ∀ (u₁ u₂ : Wkp volume Omega p 2) (f₁ f₂ : Lp ℝ p (volume.restrict Omega)),
          HasZeroDirichletTrace (u₁ - u₂) →
          strongNonDivergenceOp a₁ 0 0 u₁ =ᵐ[volume.restrict Omega] f₁ →
          strongNonDivergenceOp a₂ 0 0 u₂ =ᵐ[volume.restrict Omega] f₂ →
          ‖u₁ - u₂‖ ≤ C * (‖f₁ - f₂‖ + (n : ℝ) ^ 2 * δ * ‖u₂‖) := by
  obtain ⟨C, hC, hhom, _⟩ := calderonZygmund_uniform_holder_w2p_estimate hn hp hp_top hΩ
    hlam hlamLam hβ hK
  refine ⟨C, hC, fun a₁ a₂ {δ} hδ ha₁_ell ha₁_hol ha₂_cont hdiff u₁ u₂ f₁ f₂ hu12 heq₁ heq₂ ↦ ?_⟩
  have ha₁_cont : ContinuousOn a₁ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((ha₁_hol i j).continuousOn hβ).mono subset_closure
  obtain ⟨d, hd_ae, hd_norm⟩ := exists_lp_strongNonDivergenceOp_sub_coeff hδ ha₂_cont ha₁_cont
    (fun x hx i j ↦ by rw [abs_sub_comm]; exact hdiff x hx i j) u₂
  have hpde : strongNonDivergenceOp a₁ 0 0 (u₁ - u₂) =ᵐ[volume.restrict Omega]
      ((f₁ - f₂ + d : Lp ℝ p (volume.restrict Omega)) : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [strongNonDivergenceOp_sub_zero_ae a₁ u₁ u₂, heq₁, heq₂, hd_ae,
      Lp.coeFn_add (f₁ - f₂) d, Lp.coeFn_sub f₁ f₂] with x h1 h2 h3 h4 h5 h6
    rw [h5, Pi.add_apply, h6, Pi.sub_apply, h1, h2, ← h3, h4]; ring
  calc ‖u₁ - u₂‖ ≤ C * ‖f₁ - f₂ + d‖ := hhom a₁ ha₁_ell ha₁_hol (u₁ - u₂) (f₁ - f₂ + d) hu12 hpde
    _ ≤ C * (‖f₁ - f₂‖ + ‖d‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hC.le
    _ ≤ C * (‖f₁ - f₂‖ + (n : ℝ) ^ 2 * δ * ‖u₂‖) := by gcongr

end UniformCalderonZygmund

end TauCeti.PDE
