/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.InteriorH2Estimate
public import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Quantitative Higher Interior Regularity, Smoothness, and Classical Divergence Equations

Establishes higher interior `H^{m+2}` regularity with quantitative constants independent of the
forcing and solution for variable-coefficient divergence-form elliptic equations with lower-order
drift and mass terms, deduces interior `C^∞` smoothness, and identifies the variable-coefficient
classical divergence-form PDE for `C²` representatives of weak solutions.

## Main declarations

* `EllipticPDE.higher_interior_regularity_estimate`: quantitative interior `H^{m+2}` regularity
  estimate for `a^{ij} ∈ C^{m+1}(Ω)`, `b^i, c ∈ C^m(Ω)`, and a.e. lower ellipticity, with constant
  independent of `F` and `u`.
* `EllipticPDE.exists_contDiffOn_ae_eq_of_localWeakSol`: interior `C^∞` smoothness for `C^∞`
  coefficients `a, b, c`, a.e. lower ellipticity, and forcing locally in every `W^{k,2}`.
* `EllipticPDE.exists_contDiffOn_ae_eq_of_contDiffOn_forcing`: interior `C^∞` smoothness when the
  forcing `f` is `C^∞` on `Ω`.
* `EllipticPDE.divMatrixGradient_eq_sum_lineDeriv`: variable-coefficient expansion of
  `div(a ∇g) = ∑ᵢ ∑ⱼ (∂ᵢ aⁱʲ ∂ⱼ g + aⁱʲ ∂ᵢ ∂ⱼ g)` for `a^{ij} ∈ C¹(Ω)` and `g ∈ C²(Ω)`.
* `EllipticPDE.classical_divergence_eq_ae_of_localWeakSol`: a `C²` representative of a weak
  solution satisfies `-div(a ∇g) + ⟨b, ∇g⟩ + c g = f` almost everywhere on `Ω`.
* `EllipticPDE.classical_divergence_eq_of_localWeakSol`: pointwise classical divergence-form
  equation `-div(a ∇g) + ⟨b, ∇g⟩ + c g = f` on `Ω` when `f` is continuous on `Ω`.
-/

public section

noncomputable section

open Filter InnerProductSpace LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace EllipticPDE

open TauCeti TauCeti.PDE

/-! ### Section 1: Quantitative higher interior `H^{m+2}` regularity -/

section HigherRegularity

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private theorem norm_value_restrictL_le {W Omega : Opens (EuclideanSpace ℝ ι)} (hW : W ≤ Omega)
    (u : W1p mu Omega 2) :
    ‖W1p.value (W1p.restrictL hW u)‖ ≤ ‖W1p.value u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.value_restrictL_ae hW u)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hW) le_rfl))

omit [Fintype ι] in
private theorem continuousOn_euclideanSpace_of_coords {s : Set (EuclideanSpace ℝ ι)}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : ∀ i, ContinuousOn (fun x ↦ b x i) s) :
    ContinuousOn b s :=
  (EuclideanSpace.equiv ι ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.2 hb)

/-- **Quantitative higher interior `H^{m+2}` regularity.** Let `a^{ij} ∈ C^{m+1}(Ω)`,
`b^i, c ∈ C^m(Ω)`, suppose `a` satisfies the a.e. lower ellipticity bound
`θ ‖ξ‖² ≤ ξᵀ a(x) ξ` with `θ > 0` on `Ω`, and let `V` be open with compact closure in `Ω`. Then
there exists `C ≥ 0` (independent of `F` and `u`) such that every weak solution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` against test functions with `F ∈ W^{m,2}(Ω)` restricts on `V`
to an element `w ∈ W^{m+2,2}(V)` satisfying
`‖w‖_{W^{m+2,2}(V)} ≤ C (‖F‖_{W^{m,2}(Ω)} + ‖u‖_{L²(Ω)})`.
No boundary condition on `u`, symmetry of `a`, or global bound on `a, b, c` is assumed. -/
theorem higher_interior_regularity_estimate [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {θ : ℝ} (m : ℕ)
    (ha : ∀ i j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (fun x ↦ a x i j) Omega)
    (hb : ∀ i, ContDiffOn ℝ (m : ℕ∞) (fun x ↦ b x i) Omega)
    (hc : ContDiffOn ℝ (m : ℕ∞) c Omega)
    (hθ : 0 < θ)
    (hell : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι,
      θ * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    {V : Opens (EuclideanSpace ℝ ι)}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Wkp mu Omega 2 m) (u : W1p mu Omega 2),
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, Wkp.value m F x * φ x ∂mu) →
      ∃ w : Wkp mu V 2 (m + 2),
        Wkp.value (m + 2) w =
          W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) ∧
        ‖w‖ ≤ C * (‖F‖ + ‖W1p.value u‖) := by
  induction m generalizing Omega V with
  | zero =>
      obtain ⟨W_set, hW_open, hVW, hWΩ, hW_cpt⟩ :=
        exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
      let W : Opens (EuclideanSpace ℝ ι) := ⟨W_set, hW_open⟩
      have hWΩ' : W ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)
      have hVW' : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW)
      have hμW : mu.restrict (W : Set (EuclideanSpace ℝ ι)) ≤ mu.restrict Omega :=
        Measure.restrict_mono (SetLike.coe_subset_coe.mpr hWΩ') le_rfl
      have haW : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) W := fun i j ↦ by
        simpa using (ha i j).mono (SetLike.coe_subset_coe.mpr hWΩ')
      have hbW : MemLp b ⊤ (mu.restrict W) :=
        ((continuousOn_euclideanSpace_of_coords fun i ↦ (hb i).continuousOn).mono
          hWΩ).memLp_top_restrict_of_subset_isCompact hW_cpt W.isOpen.measurableSet subset_closure
      have hcW : MemLp c ⊤ (mu.restrict W) :=
        (hc.continuousOn.mono hWΩ).memLp_top_restrict_of_subset_isCompact
          hW_cpt W.isOpen.measurableSet subset_closure
      have hellW : ∀ᵐ x ∂mu.restrict W, ∀ ξ : EuclideanSpace ℝ ι,
          θ * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hWΩ') hell
      obtain ⟨C, hC0, hEst⟩ := interior_h2_estimate_of_contDiffOn haW hbW hcW hθ hellW hV hVW
      refine ⟨C, hC0, fun F u hu ↦ ?_⟩
      have hfW_mem : MemLp (Wkp.value 0 F) 2 (mu.restrict W) :=
        (Lp.memLp (Wkp.value 0 F)).mono_measure hμW
      let fW : Lp ℝ 2 (mu.restrict W) := hfW_mem.toLp (Wkp.value 0 F)
      have huW : ∀ φ : 𝓓(W, ℝ), energyFormH1 a b c (W1p.restrictL hWΩ' u)
          (W1p.ofTestFunctionₗ mu W 2 φ) = ∫ x in W, fW x * φ x ∂mu := fun φ ↦
        (energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral hWΩ' hu φ).trans
          (integral_congr_ae (hfW_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only [fW]; rw [hx]))
      obtain ⟨U, hU_lo, hU_n⟩ := hEst fW (W1p.restrictL hWΩ' u) huW
      refine ⟨U, ?_, hU_n.trans ?_⟩
      · rw [Wkp.value_succ, Wkp.value_one, hU_lo, W1p.restrictL_restrictL]
      · have hfW_le : ‖fW‖ ≤ ‖F‖ := by
          rw [← Wkp.value_zero F, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfW_mem.coeFn_toLp]
          exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμW)
        exact mul_le_mul_of_nonneg_left
          (add_le_add hfW_le (norm_value_restrictL_le hWΩ' u)) hC0
  | succ m ih =>
      set B := EuclideanSpace.basisFun ι ℝ
      obtain ⟨W_set, hW_open, hVW, hWΩ, hW_cpt⟩ :=
        exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
      let W : Opens (EuclideanSpace ℝ ι) := ⟨W_set, hW_open⟩
      have hWΩ' : W ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)
      have hVW' : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW)
      have hVΩ' : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
      have hle_a : (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((m + 1 + 1 : ℕ) : ℕ∞) :=
        WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.le_succ (m + 1))
      have hle_bc : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) :=
        WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.le_succ m)
      have ha_m : ∀ i j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (fun x ↦ a x i j) Omega :=
        fun i j ↦ (ha i j).of_le hle_a
      have hb_m : ∀ i, ContDiffOn ℝ (m : ℕ∞) (fun x ↦ b x i) Omega :=
        fun i ↦ (hb i).of_le hle_bc
      have hc_m : ContDiffOn ℝ (m : ℕ∞) c Omega := hc.of_le hle_bc
      obtain ⟨C₁, hC₁0, hEst₁⟩ := ih ha_m hb_m hc_m hell (V := W) hW_cpt hWΩ
      obtain ⟨C₂, hC₂0, hStep⟩ := exists_const_differentiated_wkp_step (mu := mu) (Omega := W)
        Omega.isOpen hW_cpt hWΩ m ha hb hc
      have hellW : ∀ᵐ x ∂mu.restrict W, ∀ ξ : EuclideanSpace ℝ ι,
          θ * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hWΩ') hell
      obtain ⟨C₃, hC₃0, hEst₃⟩ := ih (fun i j ↦ (ha_m i j).mono hWΩ')
        (fun i ↦ (hb_m i).mono hWΩ') (hc_m.mono hWΩ') hellW hV hVW
      obtain ⟨C₄, hC₄pos, hAsm⟩ := Wkp.exists_value_eq_and_norm_le_of_forall_hasWeakLineDerivOn
        (mu := mu) (Omega := V) (p := 2) B (m + 2)
      let K_D : ℝ := C₃ * (C₂ * (1 + C₁) + C₁)
      let C : ℝ := C₄ * (1 + (Fintype.card ι : ℝ) * K_D)
      have hC0 : 0 ≤ C := by positivity
      refine ⟨C, hC0, fun F u hu ↦ ?_⟩
      -- Step 1: `u|_W ∈ W^{m+2,2}(W)` via the induction hypothesis on `(Ω, W)`.
      have hu₀ : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
          ∫ x in Omega, Wkp.value m (Wkp.lowerOrder m F) x * φ x ∂mu := fun φ ↦ by
        rw [← Wkp.value_succ m F]; exact hu φ
      obtain ⟨wW, hwW_val, hwW_n⟩ := hEst₁ (Wkp.lowerOrder m F) u hu₀
      have hwW_le : ‖wW‖ ≤ C₁ * (‖F‖ + ‖W1p.value u‖) := hwW_n.trans <|
        mul_le_mul_of_nonneg_left (add_le_add (Wkp.norm_lowerOrder_le m F) le_rfl) hC₁0
      -- Step 2: Differentiate the equation on `W` along each standard basis vector `B i`.
      let Fw : Wkp mu W 2 (m + 1) := Wkp.restrictL hWΩ' (m + 1) F
      let uW : W1p mu W 2 := W1p.restrictL hWΩ' u
      have huW : ∀ φ : 𝓓(W, ℝ), energyFormH1 a b c uW (W1p.ofTestFunctionₗ mu W 2 φ) =
          ∫ x in W, Wkp.value (m + 1) Fw x * φ x ∂mu := fun φ ↦
        (energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral hWΩ' hu φ).trans <|
          integral_congr_ae ((Wkp.value_restrictL_ae hWΩ' (m + 1) F).mono fun x hx ↦ by
            dsimp only [Fw]; rw [hx])
      have hstep_i : ∀ i : ι, ∃ (d : W1p mu W 2) (G : Wkp mu W 2 m),
          HasWeakLineDerivOn mu W (W1p.value uW) (W1p.value d) (B i) ∧
          ‖W1p.value d‖ ≤ ‖wW‖ ∧ ‖G‖ ≤ C₂ * (‖Fw‖ + ‖wW‖) ∧
          ∀ φ : 𝓓(W, ℝ), energyFormH1 a b c d (W1p.ofTestFunctionₗ mu W 2 φ) =
            ∫ x in W, Wkp.value m G x * φ x ∂mu := fun i ↦
        hStep Fw uW wW hwW_val huW (B i) (le_of_eq (B.orthonormal.1 i))
      choose d G hd_w hd_n hG_n hd_eq using hstep_i
      -- Step 3: Apply the induction hypothesis on `(W, V)` to each derivative `d i`.
      choose D hD_val hD_n using fun i ↦ hEst₃ (G i) (d i) (hd_eq i)
      -- Step 4: Assemble `u|_V ∈ W^{m+3,2}(V)` from its basis derivatives `D i ∈ W^{m+2,2}(V)`.
      have hD_weak : ∀ i, HasWeakLineDerivOn mu V (W1p.value (W1p.restrictL hVΩ' u))
          (Wkp.value (m + 2) (D i)) (B i) := fun i ↦ by
        have h1 := ((hd_w i).mono hVW').congr_ae
          ((W1p.value_restrictL_ae hVW' uW).symm.trans <| by
            rw [W1p.restrictL_restrictL hWΩ' hVW' u])
        exact h1.congr_ae_deriv ((W1p.value_restrictL_ae hVW' (d i)).symm.trans <| by
          rw [hD_val i])
      obtain ⟨wV, hwV_val, hwV_n⟩ := hAsm (W1p.value (W1p.restrictL hVΩ' u)) D hD_weak
      refine ⟨wV, hwV_val, hwV_n.trans ?_⟩
      have hFw_le : ‖Fw‖ ≤ ‖F‖ := Wkp.norm_restrictL_le hWΩ' (m + 1) F
      have hF0 : 0 ≤ ‖F‖ := norm_nonneg F
      have hu0 : 0 ≤ ‖W1p.value u‖ := norm_nonneg _
      have hD_le : ∀ i, ‖D i‖ ≤ K_D * (‖F‖ + ‖W1p.value u‖) := fun i ↦ by
        have hGi : ‖G i‖ ≤ C₂ * (1 + C₁) * (‖F‖ + ‖W1p.value u‖) := by
          have := hG_n i; nlinarith
        have hdi : ‖W1p.value (d i)‖ ≤ C₁ * (‖F‖ + ‖W1p.value u‖) := (hd_n i).trans hwW_le
        have := hD_n i
        simp only [K_D]; nlinarith
      have hsum_D : ∑ i : ι, ‖D i‖ ≤ (Fintype.card ι : ℝ) * K_D * (‖F‖ + ‖W1p.value u‖) := by
        calc ∑ i : ι, ‖D i‖
            ≤ ∑ _i : ι, K_D * (‖F‖ + ‖W1p.value u‖) := Finset.sum_le_sum fun i _ ↦ hD_le i
          _ = (Fintype.card ι : ℝ) * K_D * (‖F‖ + ‖W1p.value u‖) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have huV_le : ‖W1p.value (W1p.restrictL hVΩ' u)‖ ≤ ‖F‖ + ‖W1p.value u‖ :=
        (norm_value_restrictL_le hVΩ' u).trans (le_add_of_nonneg_left hF0)
      have hinner : ‖W1p.value (W1p.restrictL hVΩ' u)‖ + ∑ i, ‖D i‖ ≤
          (1 + (Fintype.card ι : ℝ) * K_D) * (‖F‖ + ‖W1p.value u‖) := by
        linarith
      exact (mul_le_mul_of_nonneg_left hinner hC₄pos.le).trans_eq (by simp only [C]; ring)

end HigherRegularity

/-! ### Section 2: Interior `C^∞` smoothness with lower-order terms -/

section Smoothness

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **Interior `C^∞` smoothness with lower-order terms.** Let `a^{ij}, b^i, c ∈ C^∞(Ω)` with a.e.
lower ellipticity `θ ‖ξ‖² ≤ ξᵀ a(x) ξ` (`θ > 0`), and suppose `u ∈ H¹(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` against test functions, where `f` lies in `W^{k,2}` of some
neighbourhood of each point of `Ω` for every `k`. Then `u` agrees almost everywhere on `Ω` with a
`C^∞` function on `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_localWeakSol [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f : EuclideanSpace ℝ ι → ℝ} {θ : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Omega)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ b x i) Omega)
    (hc : ContDiffOn ℝ ∞ c Omega)
    (hθ : 0 < θ)
    (hell : ∀ᵐ x ∂volume.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι,
      θ * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hf : ∀ x ∈ Omega, ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧
      ∀ k, ∃ F : Wkp volume V 2 k,
        (Wkp.value k F : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (V : Set _)] f)
    {u : W1p volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in Omega, f x * φ x) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g := by
  refine exists_contDiffOn_ae_eq_of_locally fun x hx ↦ ?_
  obtain ⟨V, hxV, hFV⟩ := hf x hx
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (Omega.isOpen.mem_nhds hx) (V.isOpen.mem_nhds hxV))
  set W : Opens (EuclideanSpace ℝ ι) := ⟨ball x R, isOpen_ball⟩
  have hWΩ : W ≤ Omega := fun y hy ↦ (hRΩ (ball_subset_closedBall hy)).1
  have hWV : W ≤ V := fun y hy ↦ (hRΩ (ball_subset_closedBall hy)).2
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x (R / 2), isOpen_ball⟩
  have hBc : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ closedBall x (R / 2) :=
    closure_ball_subset_closedBall
  have hBW : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ W :=
    hBc.trans (closedBall_subset_ball (half_lt_self hR))
  have hB_cpt : IsCompact (closure (B : Set (EuclideanSpace ℝ ι))) :=
    (isCompact_closedBall x (R / 2)).of_isClosed_subset isClosed_closure hBc
  have hellW : ∀ᵐ y ∂volume.restrict W, ∀ ξ : EuclideanSpace ℝ ι,
      θ * ‖ξ‖ ^ 2 ≤ (a y).toQuadraticForm' ξ :=
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hWΩ) hell
  have hm : ∀ m, ∃ w : Wkp volume B 2 m,
      (Wkp.value m w : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (B : Set _)] W1p.value u := by
    intro m
    obtain ⟨F, hF⟩ := hFV m
    let FW : Wkp volume W 2 m := Wkp.restrictL hWV m F
    have hFW : (Wkp.value m FW : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (W : Set _)] f :=
      (Wkp.value_restrictL_ae hWV m F).trans (ae_restrict_of_ae_restrict_of_subset hWV hF)
    have huW : ∀ φ : 𝓓(W, ℝ), energyFormH1 a b c (W1p.restrictL hWΩ u)
        (W1p.ofTestFunctionₗ volume W 2 φ) = ∫ y in W, Wkp.value m FW y * φ y := fun φ ↦
      (energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral hWΩ hu φ).trans <|
        integral_congr_ae (hFW.mono fun y hy ↦ by dsimp only; rw [hy])
    obtain ⟨C, -, hEst⟩ := higher_interior_regularity_estimate (mu := volume) (Omega := W) m
      (fun i j ↦ ((ha i j).mono hWΩ).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun i ↦ ((hb i).mono hWΩ).of_le (WithTop.coe_le_coe.mpr le_top))
      ((hc.mono hWΩ).of_le (WithTop.coe_le_coe.mpr le_top)) hθ hellW hB_cpt hBW
    obtain ⟨U, hU_val, -⟩ := hEst FW (W1p.restrictL hWΩ u) huW
    refine ⟨Wkp.lowerOrder m (Wkp.lowerOrder (m + 1) U), ?_⟩
    rw [← Wkp.value_succ, ← Wkp.value_succ, hU_val]
    exact (W1p.value_restrictL_ae _ _).trans <|
      ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hBW) (W1p.value_restrictL_ae hWΩ u)
  obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_forall_wkp hm
  exact ⟨B, isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)), g, hg, hug⟩

/-- **Interior `C^∞` smoothness for smooth forcing.** Let `a^{ij}, b^i, c, f ∈ C^∞(Ω)` with a.e.
lower ellipticity `θ ‖ξ‖² ≤ ξᵀ a(x) ξ` (`θ > 0`). Every weak solution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` against test functions agrees almost everywhere on `Ω` with a
`C^∞` function on `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_contDiffOn_forcing [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f : EuclideanSpace ℝ ι → ℝ} {θ : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Omega)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ b x i) Omega)
    (hc : ContDiffOn ℝ ∞ c Omega)
    (hf : ContDiffOn ℝ ∞ f Omega)
    (hθ : 0 < θ)
    (hell : ∀ᵐ x ∂volume.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι,
      θ * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    {u : W1p volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in Omega, f x * φ x) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g := by
  refine exists_contDiffOn_ae_eq_of_localWeakSol ha hb hc hθ hell (fun x hx ↦ ?_) hu
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  refine ⟨⟨ball x R, isOpen_ball⟩, mem_ball_self hR, fun k ↦
    Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Omega.isOpen
      (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (isCompact_closedBall x R)
      ball_subset_closedBall hRΩ⟩

end Smoothness

/-! ### Section 3: Variable-coefficient classical divergence-form equation -/

section ClassicalDivergence

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **Variable-coefficient product-rule expansion of `div(a ∇g)`.** For `a^{ij} ∈ C¹(Ω)` and
`g ∈ C²(Ω)`, at every point `x ∈ Ω`,
`div(a ∇g)(x) = ∑ᵢ ∑ⱼ (∂ᵢ aⁱʲ(x) ∂ⱼ g(x) + aⁱʲ(x) ∂ᵢ ∂ⱼ g(x))`. -/
theorem divMatrixGradient_eq_sum_lineDeriv
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) {x : EuclideanSpace ℝ ι} (hx : x ∈ Omega) :
    divMatrixGradient a g x =
      ∑ i, ∑ j,
        (fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.basisFun ι ℝ i) *
            fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ j) +
          a x i j *
            fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x
              (EuclideanSpace.basisFun ι ℝ i)) := by
  classical
  set B := EuclideanSpace.basisFun ι ℝ
  have hgder : ContDiffOn ℝ 1 (fderiv ℝ g) Omega := hg.fderiv_of_isOpen Omega.isOpen (by norm_num)
  have hda : ∀ i j, DifferentiableAt ℝ (fun y ↦ a y i j) x := fun i j ↦
    ((ha i j).differentiableOn one_ne_zero).differentiableAt (Omega.isOpen.mem_nhds hx)
  have hdg : ∀ j, DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (B j)) x := fun j ↦
    ((hgder.clm_apply contDiffOn_const).differentiableOn one_ne_zero).differentiableAt
      (Omega.isOpen.mem_nhds hx)
  have hcoord : ∀ j y, (∇ g y) j = fderiv ℝ g y (B j) := fun j y ↦ by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
  have hflux : ∀ i, (fun y ↦ matrixBilinearForm (a y) (B i) (∇ g y)) =
      fun y ↦ ∑ j, a y i j * fderiv ℝ g y (B j) := fun i ↦ by
    funext y
    simp [matrixBilinearForm_apply, B, EuclideanSpace.basisFun_apply, Matrix.mulVec,
      dotProduct, hcoord]
  rw [divMatrixGradient_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∀ j, DifferentiableAt ℝ (fun y ↦ a y i j * fderiv ℝ g y (B j)) x :=
    fun j ↦ (hda i j).mul (hdg j)
  rw [hflux i, (DifferentiableAt.fun_sum fun j _ ↦ hprod j).lineDeriv_eq_fderiv,
    fderiv_fun_sum fun j _ ↦ hprod j]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul (hda i j) (hdg j)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem continuousOn_divMatrixGradient_of_contDiffOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) :
    ContinuousOn (divMatrixGradient a g) Omega := by
  set B := EuclideanSpace.basisFun ι ℝ
  have hgder : ContDiffOn ℝ 1 (fderiv ℝ g) Omega := hg.fderiv_of_isOpen Omega.isOpen (by norm_num)
  have hsum : ContinuousOn (fun x ↦ ∑ i, ∑ j,
      (fderiv ℝ (fun y ↦ a y i j) x (B i) * fderiv ℝ g x (B j) +
        a x i j * fderiv ℝ (fun y ↦ fderiv ℝ g y (B j)) x (B i))) Omega := by
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have h1 := ((ha i j).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
      (continuousOn_const (c := B i))
    have h2 := (hgder.continuousOn.clm_apply (continuousOn_const (c := B j)))
    have h3 := (((hgder.clm_apply (contDiffOn_const (c := B j))).continuousOn_fderiv_of_isOpen
      Omega.isOpen le_rfl).clm_apply (continuousOn_const (c := B i)))
    exact (h1.mul h2).add ((ha i j).continuousOn.mul h3)
  exact hsum.congr fun x hx ↦ divMatrixGradient_eq_sum_lineDeriv ha hg hx

private theorem integral_matrixBilinearForm_gradient_eq_neg_divMatrixGradient_of_contDiffOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hg : ContDiffOn ℝ 2 g Omega) (φ : 𝓓(Omega, ℝ)) :
    ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu =
      -∫ x, φ x * divMatrixGradient a g x ∂mu := by
  classical
  set B := EuclideanSpace.basisFun ι ℝ
  let q : ι → EuclideanSpace ℝ ι → ℝ := fun i y ↦ matrixBilinearForm (a y) (B i) (∇ g y)
  have hgder : ContDiffOn ℝ 1 (fderiv ℝ g) Omega := hg.fderiv_of_isOpen Omega.isOpen (by norm_num)
  have hcoord : ∀ j y, (∇ g y) j = fderiv ℝ g y (B j) := fun j y ↦ by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
  have hq_eq : ∀ i, q i = fun y ↦ ∑ j, a y i j * fderiv ℝ g y (B j) := fun i ↦ by
    funext y
    simp [q, matrixBilinearForm_apply, B, EuclideanSpace.basisFun_apply, Matrix.mulVec,
      dotProduct, hcoord]
  have hq : ∀ i, ContDiffOn ℝ 1 (q i) Omega := fun i ↦ by
    rw [hq_eq i]
    exact ContDiffOn.sum fun j _ ↦ (ha i j).mul (hgder.clm_apply contDiffOn_const)
  have hqd : ∀ i, LocallyIntegrableOn (fun x ↦ lineDeriv ℝ (q i) x (B i)) Omega mu := fun i ↦
    (((hq i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
      continuousOn_const).congr (fun x hx ↦
        ((hq i).differentiableOn one_ne_zero |>.differentiableAt
          (Omega.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv)
      |>.locallyIntegrableOn Omega.isOpen.measurableSet
  have hqweak : ∀ i, HasWeakLineDerivOn mu Omega (q i)
      (fun x ↦ lineDeriv ℝ (q i) x (B i)) (B i) := fun i ↦
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((hq i).continuousOn.locallyIntegrableOn Omega.isOpen.measurableSet) (hqd i)
      (fun x hx ↦ ((hq i).differentiableOn one_ne_zero |>.differentiableAt
        (Omega.isOpen.mem_nhds hx)).lineDifferentiableAt.hasLineDerivAt)
  calc
    ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu
      = ∑ i, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (B i) * q i x ∂mu := by
        have hint : ∀ i, Integrable
            (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (B i) * q i x) mu := fun i ↦ by
          simpa only [smul_eq_mul] using
            integrable_lineDeriv_smul_of_locallyIntegrableOn (hqweak i).locallyIntegrableOn φ (B i)
        rw [← integral_finsetSum _ fun i _ ↦ hint i]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hφd : ∀ v, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v =
            fderiv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v := fun v ↦
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        simpa only [hφd, ← inner_gradient_left] using
          (sum_inner_mul_matrixBilinearForm (A := a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
            (∇ g x)).symm
    _ = -∫ x, φ x * divMatrixGradient a g x ∂mu := by
        simp_rw [← smul_eq_mul, (hqweak _).integral_lineDeriv_smul_eq_neg_integral_smul φ]
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ φ.integrable_smul (hqd i)]
        simp only [Finset.mul_sum, divMatrixGradient_def, B, q, smul_eq_mul]

/-- **Variable-coefficient classical divergence-form PDE almost everywhere.** Let `a^{ij} ∈ C¹(Ω)`,
`b^i, c` be continuous on `Ω`, `g ∈ C²(Ω)` represent `u ∈ H¹(Ω)` a.e. on `Ω`, and let `f` be
locally integrable on `Ω`. If `u` solves `-div(a ∇u) + ⟨b, ∇u⟩ + c u = f` weakly against compactly
supported smooth test functions on `Ω`, then
`-div(a ∇g) + ⟨b, ∇g⟩ + c g = f` almost everywhere on `Ω`.
No ellipticity, symmetry of `a`, or boundary condition on `u` is required. -/
theorem classical_divergence_eq_ae_of_localWeakSol
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hb : ∀ i, ContinuousOn (fun x ↦ b x i) Omega)
    (hc : ContinuousOn c Omega)
    (hg : ContDiffOn ℝ 2 g Omega)
    (hf : LocallyIntegrableOn f Omega mu)
    {u : W1p mu Omega 2}
    (hug : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] g)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu) :
    ∀ᵐ x ∂mu.restrict Omega, -divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x = f x := by
  have hgrad : (W1p.gradient u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      =ᵐ[mu.restrict Omega] ∇ g :=
    (((W1p.hasWeakFDerivOn u).congr_ae hug).ae_eq
      (hasWeakFDerivOn_gradient_of_contDiffOn (μ := mu) (hg.of_le one_le_two))).mono
      fun _ hx ↦ innerSL_inj.mp hx
  have hD_cont : ContinuousOn (divMatrixGradient a g) Omega :=
    continuousOn_divMatrixGradient_of_contDiffOn ha hg
  have hg_grad_cont : ContinuousOn (∇ g) Omega :=
    (toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen Omega.isOpen (by norm_num))
  have hb_cont : ContinuousOn b Omega := continuousOn_euclideanSpace_of_coords hb
  have hL_cont : ContinuousOn (fun x ↦ -divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x)
      Omega :=
    (hD_cont.neg.add (hb_cont.inner hg_grad_cont)).add (hc.mul hg.continuousOn)
  have hL_loc : LocallyIntegrableOn
      (fun x ↦ -divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x) Omega mu :=
    hL_cont.locallyIntegrableOn Omega.isOpen.measurableSet
  have hD_loc : LocallyIntegrableOn (divMatrixGradient a g) Omega mu :=
    hD_cont.locallyIntegrableOn Omega.isOpen.measurableSet
  have hbg_loc : LocallyIntegrableOn (fun x ↦ ⟪b x, ∇ g x⟫_ℝ) Omega mu :=
    (hb_cont.inner hg_grad_cont).locallyIntegrableOn Omega.isOpen.measurableSet
  have hcg_loc : LocallyIntegrableOn (fun x ↦ c x * g x) Omega mu :=
    (hc.mul hg.continuousOn).locallyIntegrableOn Omega.isOpen.measurableSet
  have hzero : ∀ᵐ x ∂mu, x ∈ (Omega : Set (EuclideanSpace ℝ ι)) →
      (-divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x) - f x = 0 := by
    refine Omega.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hL_loc.sub hf) fun φ hφ hφc hφs ↦ ?_
    let ψ : 𝓓(Omega, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hψ_coe : (ψ : EuclideanSpace ℝ ι → ℝ) = φ := TestFunction.coe_mk
    have hgreen : energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 ψ) =
        ∫ x, ψ x * (-divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x) ∂mu := by
      have ha_mat_cont : ContinuousOn (fun x ↦ matrixBilinearForm (a x)) Omega :=
        continuous_matrixBilinearForm.comp_continuousOn
          (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha i j).continuousOn)
      have hpr_int : Integrable (fun x ↦ matrixBilinearForm (a x)
          (∇ (ψ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x)) mu := by
        have hloc : LocallyIntegrableOn (fun x ↦ matrixBilinearForm (a x)
            (∇ (ψ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x)) Omega mu :=
          (((ha_mat_cont.clm_apply ((ψ.contDiff.gradient_right (m := 1)
            (by simp)).continuous.continuousOn)).clm_apply hg_grad_cont)).locallyIntegrableOn
            Omega.isOpen.measurableSet
        have hsupp_sub : Function.support (fun x ↦ matrixBilinearForm (a x)
            (∇ (ψ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x)) ⊆ tsupport (ψ : EuclideanSpace ℝ ι → ℝ) :=
          fun x hx ↦ by_contra fun h ↦ hx (by
            dsimp only
            rw [gradient_of_notMem_tsupport h, map_zero, zero_apply])
        have hsub : tsupport (ψ : EuclideanSpace ℝ ι → ℝ) ⊆ Omega := ψ.tsupport_subset
        exact (integrableOn_iff_integrable_of_support_subset hsupp_sub).mp
          (hloc.integrableOn_compact_subset hsub ψ.hasCompactSupport)
      have hbg_int : Integrable (fun x ↦ ψ x * ⟪b x, ∇ g x⟫_ℝ) mu := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hbg_loc
      have hcg_int : Integrable (fun x ↦ ψ x * (c x * g x)) mu := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hcg_loc
      have hD_int : Integrable (fun x ↦ ψ x * divMatrixGradient a g x) mu := by
        simpa only [smul_eq_mul] using ψ.integrable_smul hD_loc
      rw [energyFormH1_def]
      have hae : (fun x ↦ energyIntegrand (a x) (b x) (c x) (jetField u x)
            (jetField (W1p.ofTestFunctionₗ mu Omega 2 ψ) x)) =ᵐ[mu.restrict Omega]
          fun x ↦ matrixBilinearForm (a x) (∇ (ψ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) +
            ψ x * ⟪b x, ∇ g x⟫_ℝ + ψ x * (c x * g x) := by
        filter_upwards [hug, hgrad, W1p.value_ofTestFunctionₗ_ae (p := 2) ψ,
          gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx hgx hψx hgψx
        simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
          W1p.gradient_ofTestFunctionₗ, hx, hgx, hψx, hgψx]
        ring
      rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gradient_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h),
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h)]
        simp]
      have hpr_b : Integrable (fun x ↦ matrixBilinearForm (a x)
          (∇ (ψ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) + ψ x * ⟪b x, ∇ g x⟫_ℝ) mu :=
        hpr_int.add hbg_int
      have hD_neg : Integrable (fun x ↦ -(ψ x * divMatrixGradient a g x)) mu := hD_int.neg
      have hDb : Integrable (fun x ↦ -(ψ x * divMatrixGradient a g x) +
          ψ x * ⟪b x, ∇ g x⟫_ℝ) mu := hD_neg.add hbg_int
      rw [integral_add hpr_b hcg_int, integral_add hpr_int hbg_int,
        integral_matrixBilinearForm_gradient_eq_neg_divMatrixGradient_of_contDiffOn ha hg ψ,
        ← integral_neg, ← integral_add hD_neg hbg_int, ← integral_add hDb hcg_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    have heq := hu ψ
    rw [hgreen] at heq
    have hset_f : ∫ x in Omega, f x * ψ x ∂mu = ∫ x, ψ x * f x ∂mu := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h)]]
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [hset_f] at heq
    have hLi := ψ.integrable_smul hL_loc
    have hfi := ψ.integrable_smul hf
    simp only [hψ_coe, smul_eq_mul] at hLi hfi heq
    have hsub_eq : (fun x ↦ φ x • ((-divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x) - f x))
        = fun x ↦ φ x * (-divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x) -
          φ x * f x := by
      funext x; simp only [smul_eq_mul]; ring
    rw [hsub_eq, integral_sub hLi hfi, heq, sub_self]
  exact ((ae_restrict_iff' Omega.isOpen.measurableSet).2 hzero).mono fun x hx ↦ sub_eq_zero.mp hx

/-- **Variable-coefficient classical divergence-form PDE everywhere on `Ω`.** Let `a^{ij} ∈ C¹(Ω)`,
`b^i, c, f` be continuous on `Ω`, and let `g ∈ C²(Ω)` represent a weak solution `u ∈ H¹(Ω)` of
`-div(a ∇u) + ⟨b, ∇u⟩ + c u = f` against test functions on `Ω`. Then
`-div(a ∇g)(x) + ⟨b(x), ∇g(x)⟩ + c(x) g(x) = f(x)` for every `x ∈ Ω`. -/
theorem classical_divergence_eq_of_localWeakSol
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hb : ∀ i, ContinuousOn (fun x ↦ b x i) Omega)
    (hc : ContinuousOn c Omega)
    (hg : ContDiffOn ℝ 2 g Omega)
    (hf : ContinuousOn f Omega)
    {u : W1p mu Omega 2}
    (hug : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] g)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu) :
    ∀ x ∈ Omega, -divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x = f x := by
  have hae := classical_divergence_eq_ae_of_localWeakSol ha hb hc hg
    (hf.locallyIntegrableOn Omega.isOpen.measurableSet) hug hu
  have hD_cont := continuousOn_divMatrixGradient_of_contDiffOn ha hg
  have hg_grad_cont : ContinuousOn (∇ g) Omega :=
    (toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen Omega.isOpen (by norm_num))
  have hL_cont : ContinuousOn (fun x ↦ -divMatrixGradient a g x + ⟪b x, ∇ g x⟫_ℝ + c x * g x)
      Omega :=
    (hD_cont.neg.add ((continuousOn_euclideanSpace_of_coords hb).inner hg_grad_cont)).add
      (hc.mul hg.continuousOn)
  exact Measure.eqOn_open_of_ae_eq hae Omega.isOpen hL_cont hf

end ClassicalDivergence

end EllipticPDE
