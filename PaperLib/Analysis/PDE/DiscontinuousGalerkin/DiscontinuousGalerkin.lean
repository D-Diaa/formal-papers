module

public import PaperLib.Analysis.Sobolev.HDiv
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import PaperLib.NumericalAnalysis.FiniteElement.GoalWeightedResidual
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Perturbed
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh

import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic

/-!
# Non-Coercive Babuška–Brezzi Theory, IPDG/LDG/HDG/VEM Schemes, and Equilibrated A Posteriori Bounds

Paper-independent textbook foundations for non-coercive Babuška–Brezzi saddle-point problems,
saddle-point Strang and Aubin–Nitsche duality estimates, unified interior-penalty discontinuous
Galerkin (`θ`-IPDG: SIPG, IIPG, NIPG), Local Discontinuous Galerkin (LDG) lifting and flux
elimination, Hybridizable Discontinuous Galerkin (HDG) single-trace static condensation, Virtual
Element Method (VEM) polynomial `k`-consistency and stability, and Prager–Synge equilibrated-flux
(`H(div)` / `W^{1,2}_0`) plus Clément/Scott–Zhang residual a posteriori error bounds (Brezzi,
*RAIRO Anal. Numér.* 8 (1974), 129–151; Boffi, Brezzi, and Fortin, *Mixed Finite Element Methods
and Applications*, Springer, 2013; Arnold, Brezzi, Cockburn, and Marini, *SIAM J. Numer. Anal.* 39
(2002), 1749–1779; Cockburn, Gopalakrishnan, and Lazarov, *SIAM J. Numer. Anal.* 47 (2009),
1319–1365; Beirão da Veiga et al., *Math. Models Methods Appl. Sci.* 23 (2013), 199–214; Prager
and Synge, *Quart. Appl. Math.* 5 (1947), 241–269; Ern and Vohralík, *SIAM J. Numer. Anal.* 53
(2015), 1058–1081):

1. **General Babuška–Brezzi inf-sup saddle-point theory, Strang lemma, and mixed duality**:
   well-posedness and sharp stability of mixed saddle-point problems assuming only Babuška inf-sup
   and adjoint nondegeneracy on `ker B` (strictly generalizing kernel-coercive Brezzi theory to
   indefinite/Helmholtz/coupled operators), discrete non-coercive mixed error estimates, the mixed
   first Strang consistency-error lemma, and mixed Aubin–Nitsche pivot duality.
2. **Unified `θ`-IPDG, LDG flux elimination, HDG hybridization, and VEM convergence**:
   `θ`-interior-penalty bilinear forms (`θ = 1` SIPG, `θ = 0` IIPG, `θ = -1` unconditionally
   coercive NIPG), LDG discrete lifting and unconditional `γ > 0` primal coercivity, HDG local
   solver lifting and single-trace Schur condensation, and VEM polynomial `k`-consistency,
   Pythagorean stability equivalence, and global Strang convergence.
3. **Prager–Synge equilibrated-flux (`H(div)`) and Scott–Zhang residual a posteriori bounds**:
   exact hypercircle identity `‖∇(u - u_h)‖² + ‖∇u + σ_h‖² = ‖∇u_h + σ_h‖²` on `W^{1,2}_0(Ω)` and
   `SobolevDiv.HDiv`, constant-free (`C = 1`) guaranteed upper bounds with data-oscillation
   correction, global efficiency, and Clément/Scott–Zhang residual reliability.

## Main declarations

- **Babuška–Brezzi, Strang & Aubin–Nitsche**:
  `PaperLib.ContinuousLinearMap.bOnKerOrth_satisfiesInfSupWith`,
  `PaperLib.ContinuousLinearMap.bOnKerOrth_isAdjointNondegenerate`,
  `PaperLib.ContinuousLinearMap.constraintRightInv`,
  `PaperLib.ContinuousLinearMap.existsUnique_babuskaBrezzi`,
  `PaperLib.ContinuousLinearMap.babuskaBrezziSolution`,
  `PaperLib.ContinuousLinearMap.babuskaBrezziPrimal`,
  `PaperLib.ContinuousLinearMap.babuskaBrezziMultiplier`,
  `PaperLib.ContinuousLinearMap.norm_babuskaBrezziPrimal_le`,
  `PaperLib.ContinuousLinearMap.norm_babuskaBrezziMultiplier_le`,
  `PaperLib.ContinuousLinearMap.mixed_infSup_primal_error_le`,
  `PaperLib.ContinuousLinearMap.mixed_infSup_multiplier_error_le`,
  `PaperLib.ContinuousLinearMap.mixed_strang_primal_error_le`,
  `PaperLib.ContinuousLinearMap.mixed_aubinNitsche_map_error_le`,
  `PaperLib.ContinuousLinearMap.exists_indefinite_kernel_babuskaBrezzi`.
- **`θ`-IPDG, LDG, HDG & VEM**: `PaperLib.FiniteElement.ipdgBilinear`,
  `PaperLib.FiniteElement.nipgBilinear_coercive`,
  `PaperLib.FiniteElement.ipdgBilinear_coercive`,
  `PaperLib.FiniteElement.ipdgBilinear_continuous`, `PaperLib.FiniteElement.ldgDiscreteFlux`,
  `PaperLib.FiniteElement.ldgPrimalForm`, `PaperLib.FiniteElement.ldg_mixed_iff_primal`,
  `PaperLib.FiniteElement.ldgPrimalForm_coercive`, `PaperLib.FiniteElement.hdgLocalLift`,
  `PaperLib.FiniteElement.hdgTraceForm`, `PaperLib.FiniteElement.hdg_coupled_iff_condensed`,
  `PaperLib.FiniteElement.vemLocalForm`,
  `PaperLib.FiniteElement.vemLocalForm_poly_consistent`,
  `PaperLib.FiniteElement.vemLocalForm_stability_bounds`,
  `PaperLib.FiniteElement.vem_global_strang_error_le`.
- **Equilibrated-flux (`H(div)`) & Scott–Zhang bounds**:
  `PaperLib.FiniteElement.IsEquilibratedHDivFlux`,
  `PaperLib.FiniteElement.pragerSynge_hypercircle_eq`,
  `PaperLib.FiniteElement.equilibrated_flux_guaranteed_upper_bound`,
  `PaperLib.FiniteElement.equilibrated_flux_error_le_add_osc`,
  `PaperLib.FiniteElement.equilibrated_flux_efficiency_le`,
  `PaperLib.FiniteElement.scottZhang_residual_error_le`,
  `PaperLib.FiniteElement.planarUnitSquare_equilibrated_hypercircle_example`.
-/

public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

/-! ### 1. General Non-Coercive Babuška–Brezzi Saddle-Point Theory, Strang & Mixed Duality -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section BabuskaBrezzi

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- When `b.flip` satisfies the LBB inf-sup condition with constant `β > 0`, the restriction
`b.bOnKerOrth : (ker b)ᗮ →L[ℝ] Q →L[ℝ] ℝ` satisfies `SatisfiesInfSupWith β`. -/
theorem bOnKerOrth_satisfiesInfSupWith {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) :
    b.bOnKerOrth.SatisfiesInfSupWith β := by
  rw [satisfiesInfSupWith_bOnKerOrth_iff_bFlipOnKerOrth, satisfiesInfSupWith_iff]
  refine ⟨hb.pos, fun q ↦ ?_⟩
  simpa [bFlipOnKerOrth_def, Submodule.coe_subtypeL] using hb.mul_norm_le q.1

omit [CompleteSpace Q] in
/-- When `b.flip` satisfies the LBB inf-sup condition with constant `β > 0`, `b.bOnKerOrth` is
adjoint-nondegenerate on `Q`. -/
theorem bOnKerOrth_isAdjointNondegenerate {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) :
    b.bOnKerOrth.IsAdjointNondegenerate := by
  rw [isAdjointNondegenerate_iff]
  intro q hq
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  have : CompleteSpace b.kerᗮ := (Submodule.isClosed_orthogonal b.ker).completeSpace_coe
  have hflip : q ∈ b.flip.ker := by
    rw [LinearMap.mem_ker]
    ext v
    have hmem : v - b.kerᗮ.starProjection v ∈ b.ker := by
      have h := b.kerᗮ.sub_starProjection_mem_orthogonal v
      rwa [b.ker.orthogonal_orthogonal] at h
    have hm : b (v - b.kerᗮ.starProjection v) = 0 := LinearMap.mem_ker.mp hmem
    have h0 : b (v - b.kerᗮ.starProjection v) q = 0 := by rw [hm, zero_apply]
    have h1 : b (b.kerᗮ.starProjection v) q = 0 := by
      simpa [bOnKerOrth_apply] using hq (b.kerᗮ.orthogonalProjectionOnto v)
    change b v q = 0
    rw [map_sub, sub_apply] at h0
    linarith
  exact (Submodule.eq_bot_iff _).mp hb.ker_eq_bot q hflip

/-- Canonical bounded right inverse `Q' →L[ℝ] V` mapping into `(ker b)ᗮ` with norm at most `β⁻¹`. -/
def constraintRightInv (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ} (hb : b.flip.SatisfiesInfSupWith β) :
    StrongDual ℝ Q →L[ℝ] V :=
  let : CompleteSpace (b.ker)ᗮ := (Submodule.isClosed_orthogonal b.ker).completeSpace_coe
  (b.ker)ᗮ.subtypeL.comp
    (b.bOnKerOrth.necasBabuskaEquiv (bOnKerOrth_satisfiesInfSupWith hb)
      (bOnKerOrth_isAdjointNondegenerate hb)).symm.toContinuousLinearMap

theorem constraintRightInv_def (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ} (hb : b.flip.SatisfiesInfSupWith β) :
    constraintRightInv b hb =
      let : CompleteSpace (b.ker)ᗮ := (Submodule.isClosed_orthogonal b.ker).completeSpace_coe
      (b.ker)ᗮ.subtypeL.comp
        (b.bOnKerOrth.necasBabuskaEquiv (bOnKerOrth_satisfiesInfSupWith hb)
          (bOnKerOrth_isAdjointNondegenerate hb)).symm.toContinuousLinearMap := by rfl

@[simp, grind =] theorem apply_constraintRightInv (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) (g : StrongDual ℝ Q) (q : Q) :
    b (constraintRightInv b hb g) q = g q := by
  let : CompleteSpace (b.ker)ᗮ := (Submodule.isClosed_orthogonal b.ker).completeSpace_coe
  rw [constraintRightInv_def, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    ← bOnKerOrth_apply]
  exact b.bOnKerOrth.apply_necasBabuskaEquiv_symm _ _ g q

/-- Norm bound `‖constraintRightInv b hb g‖ ≤ ‖g‖ / β`. -/
theorem norm_constraintRightInv_apply_le (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) (g : StrongDual ℝ Q) :
    ‖constraintRightInv b hb g‖ ≤ ‖g‖ / β := by
  let : CompleteSpace (b.ker)ᗮ := (Submodule.isClosed_orthogonal b.ker).completeSpace_coe
  simpa [constraintRightInv_def] using
    b.bOnKerOrth.norm_necasBabuskaEquiv_symm_apply_le (bOnKerOrth_satisfiesInfSupWith hb)
      (bOnKerOrth_isAdjointNondegenerate hb) g

omit [CompleteSpace V] [CompleteSpace Q] in
private lemma babuskaBrezzi_unique {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (hb : b.flip.SatisfiesInfSupWith β)
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {up₁ up₂ : V × Q}
    (h₁ : (∀ v : V, a up₁.1 v + b v up₁.2 = f v) ∧ (∀ q : Q, b up₁.1 q = g q))
    (h₂ : (∀ v : V, a up₂.1 v + b v up₂.2 = f v) ∧ (∀ q : Q, b up₂.1 q = g q)) :
    up₁ = up₂ := by
  let du : V := up₁.1 - up₂.1
  let dp : Q := up₁.2 - up₂.2
  have hdu_ker : du ∈ b.ker := by rw [LinearMap.mem_ker]; ext q; simp [du, h₁.2 q, h₂.2 q]
  have h_eq1 (v : V) : a du v + b v dp = 0 := by
    have hv1 := h₁.1 v; have hv2 := h₂.1 v
    simp only [du, dp, map_sub, sub_apply]; linarith
  have ha_ker_zero : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL) ⟨du, hdu_ker⟩ = 0 := by
    ext z
    have hbz : b z.1 dp = 0 := by have hm : b z.1 = 0 := z.2; simp [hm]
    have hz := h_eq1 z.1
    change a du z.1 = 0; linarith
  have hdu_zero : du = 0 :=
    congrArg Subtype.val ((Submodule.eq_bot_iff _).mp ha_inf.ker_eq_bot ⟨du, hdu_ker⟩ ha_ker_zero)
  have hdp_ker : dp ∈ b.flip.ker := by rw [LinearMap.mem_ker]; ext v; simpa [hdu_zero] using h_eq1 v
  have hdp_zero : dp = 0 := (Submodule.eq_bot_iff _).mp hb.ker_eq_bot dp hdp_ker
  exact Prod.ext (sub_eq_zero.mp hdu_zero) (sub_eq_zero.mp hdp_zero)

private lemma exists_babuskaBrezzi_with_bounds {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃ up : V × Q,
      ((∀ v : V, a up.1 v + b v up.2 = f v) ∧ (∀ q : Q, b up.1 q = g q)) ∧
      ‖up.1‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖up.2‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  let u_g : V := constraintRightInv b hb g
  have hu_g_norm : ‖u_g‖ ≤ ‖g‖ / β := norm_constraintRightInv_apply_le b hb g
  let a_K : b.ker →L[ℝ] b.ker →L[ℝ] ℝ := a.bilinearComp b.ker.subtypeL b.ker.subtypeL
  let ℓK : StrongDual ℝ b.ker := (f - a u_g).comp b.ker.subtypeL
  let u_0 : b.ker := (a_K.necasBabuskaEquiv ha_inf ha_nd).symm ℓK
  have hu_0_eq (z : b.ker) : a u_0.1 z.1 = f z.1 - a u_g z.1 :=
    a_K.apply_necasBabuskaEquiv_symm ha_inf ha_nd ℓK z
  have hℓK_norm : ‖ℓK‖ ≤ ‖f‖ + ‖a‖ * ‖u_g‖ := by
    refine ℓK.opNorm_le_bound (by positivity) fun z ↦ ?_
    calc ‖ℓK z‖ = ‖(f - a u_g) z.1‖ := rfl
      _ ≤ ‖f - a u_g‖ * ‖z.1‖ := (f - a u_g).le_opNorm z.1
      _ ≤ (‖f‖ + ‖a‖ * ‖u_g‖) * ‖z‖ := by
          rw [Submodule.norm_coe]
          exact mul_le_mul_of_nonneg_right
            ((norm_sub_le f (a u_g)).trans (add_le_add le_rfl (a.le_opNorm u_g))) (norm_nonneg z)
  have hu_0_norm : ‖u_0.1‖ ≤ (‖f‖ + ‖a‖ * ‖u_g‖) / α := by
    rw [Submodule.norm_coe]
    exact (a_K.norm_necasBabuskaEquiv_symm_apply_le ha_inf ha_nd ℓK).trans
      (div_le_div_of_nonneg_right hℓK_norm ha_inf.pos.le)
  let u : V := u_0.1 + u_g
  have hu_b (q : Q) : b u q = g q := by
    have hb0 : b u_0.1 = 0 := u_0.2
    simp [u, hb0, u_g, apply_constraintRightInv]
  have hu_bound : ‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by
    have hα : 0 < α := ha_inf.pos
    have : 0 ≤ 1 + ‖a‖ / α := by positivity
    calc ‖u‖ ≤ ‖u_0.1‖ + ‖u_g‖ := norm_add_le _ _
      _ ≤ (‖f‖ + ‖a‖ * ‖u_g‖) / α + ‖u_g‖ := by gcongr
      _ = (1 / α) * ‖f‖ + (1 + ‖a‖ / α) * ‖u_g‖ := by ring
      _ ≤ (1 / α) * ‖f‖ + (1 + ‖a‖ / α) * (‖g‖ / β) := by gcongr
      _ = (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by ring
  let ρ : StrongDual ℝ V := f - a u
  have hρ_ker (v₀ : V) (hv₀ : v₀ ∈ b.ker) : ρ v₀ = 0 := by
    have hz := hu_0_eq ⟨v₀, hv₀⟩
    simp only [ρ, u, map_add, sub_apply, add_apply]; linarith
  let S : Q →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.flip
  have hS_inner (q : Q) (v : V) : ⟪S q, v⟫ = b v q := by
    change ⟪(InnerProductSpace.toDual ℝ V).symm (b.flip q), v⟫ = b v q
    exact InnerProductSpace.toDual_symm_apply
  have hS_norm (q : Q) : ‖S q‖ = ‖b.flip q‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map (b.flip q)
  have hanti : AntilipschitzWith β⁻¹.toNNReal S := by
    refine S.antilipschitz_of_bound fun q ↦ ?_
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hb.pos.le),
      le_inv_mul_iff₀ hb.pos, hS_norm]
    exact hb.mul_norm_le q
  have : CompleteSpace S.range := (hanti.isClosed_range S.uniformContinuous).completeSpace_coe
  let rρ : V := (InnerProductSpace.toDual ℝ V).symm ρ
  have hr_orth : rρ ∈ S.rangeᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    have hv_ker : v ∈ b.ker := by
      rw [LinearMap.mem_ker]; ext q
      simp [← hS_inner q v, (Submodule.mem_orthogonal S.range v).mp hv (S q) ⟨q, rfl⟩]
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hρ_ker v hv_ker
  have hr_mem : rρ ∈ S.range := by rwa [S.range.orthogonal_orthogonal] at hr_orth
  obtain ⟨p, hp⟩ := hr_mem
  have hp' : S p = rρ := hp
  have hp_eq (v : V) : a u v + b v p = f v := by
    have hbp : b v p = ρ v := by
      calc b v p = ⟪S p, v⟫ := (hS_inner p v).symm
        _ = ⟪rρ, v⟫ := by rw [hp']
        _ = ρ v := InnerProductSpace.toDual_symm_apply
    simp only [ρ, sub_apply] at hbp; linarith
  have hp_bound :
      ‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
    have hβ : 0 < β := hb.pos
    have hSp : β * ‖p‖ ≤ ‖f‖ + ‖a‖ * ‖u‖ := by
      calc β * ‖p‖ ≤ ‖b.flip p‖ := hb.mul_norm_le p
        _ = ‖S p‖ := (hS_norm p).symm
        _ = ‖rρ‖ := by rw [hp']
        _ = ‖ρ‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map ρ
        _ ≤ ‖f‖ + ‖a u‖ := norm_sub_le f (a u)
        _ ≤ ‖f‖ + ‖a‖ * ‖u‖ := by gcongr; exact a.le_opNorm u
    have hp1 : ‖p‖ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ‖u‖) := (le_inv_mul_iff₀ hβ).mpr hSp
    calc ‖p‖ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ‖u‖) := hp1
      _ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ((1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖)) := by gcongr
      _ = (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
          simp only [div_eq_mul_inv, sq]; ring
  exact ⟨(u, p), ⟨hp_eq, hu_b⟩, hu_bound, hp_bound⟩

/-- **General Babuška–Brezzi Saddle-Point Well-Posedness Theorem** (Brezzi 1974; Boffi–Brezzi–
Fortin 2013, Theorem 4.2.3): if `a` satisfies Babuška inf-sup with constant `α > 0` and adjoint
nondegeneracy on `b.ker` (requiring no positivity/coercivity of `a`) and `b.flip` satisfies the LBB
inf-sup condition with constant `β > 0`, then for every `(f, g) ∈ V' × Q'` there exists a unique
pair `(u, p) ∈ V × Q` solving `a u v + b v p = f v` (`∀ v`) and `b u q = g q` (`∀ q`). -/
theorem existsUnique_babuskaBrezzi {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q, (∀ v : V, a up.1 v + b v up.2 = f v) ∧ (∀ q : Q, b up.1 q = g q) := by
  obtain ⟨up, hup, -, -⟩ := exists_babuskaBrezzi_with_bounds ha_inf ha_nd hb f g
  exact ⟨up, hup, fun _ h' ↦ babuskaBrezzi_unique ha_inf hb h' hup⟩

/-- Unique solution pair `(u, p) : V × Q` of the general non-coercive Babuška–Brezzi system. -/
def babuskaBrezziSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) : V × Q :=
  (existsUnique_babuskaBrezzi ha_inf ha_nd hb f g).choose

theorem babuskaBrezziSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    babuskaBrezziSolution a b ha_inf ha_nd hb f g =
      (existsUnique_babuskaBrezzi ha_inf ha_nd hb f g).choose := by rfl

/-- Primal solution `u : V` of the general Babuška–Brezzi saddle-point system. -/
def babuskaBrezziPrimal (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) : V :=
  (babuskaBrezziSolution a b ha_inf ha_nd hb f g).1

theorem babuskaBrezziPrimal_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    babuskaBrezziPrimal a b ha_inf ha_nd hb f g =
      (babuskaBrezziSolution a b ha_inf ha_nd hb f g).1 := by rfl

/-- Multiplier solution `p : Q` of the general Babuška–Brezzi saddle-point system. -/
def babuskaBrezziMultiplier (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) : Q :=
  (babuskaBrezziSolution a b ha_inf ha_nd hb f g).2

theorem babuskaBrezziMultiplier_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    babuskaBrezziMultiplier a b ha_inf ha_nd hb f g =
      (babuskaBrezziSolution a b ha_inf ha_nd hb f g).2 := by rfl

/-- First variational equation satisfied by `(babuskaBrezziPrimal, babuskaBrezziMultiplier)`. -/
theorem babuskaBrezziPrimal_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) (v : V) :
    a (babuskaBrezziPrimal a b ha_inf ha_nd hb f g) v +
      b v (babuskaBrezziMultiplier a b ha_inf ha_nd hb f g) = f v :=
  (existsUnique_babuskaBrezzi ha_inf ha_nd hb f g).choose_spec.1.1 v

/-- Second (constraint) variational equation satisfied by `babuskaBrezziPrimal`. -/
theorem babuskaBrezziConstraint_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) (q : Q) :
    b (babuskaBrezziPrimal a b ha_inf ha_nd hb f g) q = g q :=
  (existsUnique_babuskaBrezzi ha_inf ha_nd hb f g).choose_spec.1.2 q

/-- Uniqueness characterization of `babuskaBrezziSolution`. -/
theorem eq_babuskaBrezziSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {up : V × Q}
    (h1 : ∀ v : V, a up.1 v + b v up.2 = f v) (h2 : ∀ q : Q, b up.1 q = g q) :
    up = babuskaBrezziSolution a b ha_inf ha_nd hb f g :=
  (existsUnique_babuskaBrezzi ha_inf ha_nd hb f g).unique ⟨h1, h2⟩
    (existsUnique_babuskaBrezzi ha_inf ha_nd hb f g).choose_spec.1

/-- Sharp primal stability bound for `babuskaBrezziPrimal`. -/
theorem norm_babuskaBrezziPrimal_le (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ‖babuskaBrezziPrimal a b ha_inf ha_nd hb f g‖ ≤
      (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by
  obtain ⟨up, hup, hu_bd, -⟩ := exists_babuskaBrezzi_with_bounds ha_inf ha_nd hb f g
  have heq := eq_babuskaBrezziSolution ha_inf ha_nd hb hup.1 hup.2
  simpa [babuskaBrezziPrimal_def, ← heq] using hu_bd

/-- Sharp multiplier stability bound for `babuskaBrezziMultiplier`. -/
theorem norm_babuskaBrezziMultiplier_le (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) {α β : ℝ}
    (ha_inf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith α)
    (ha_nd : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ‖babuskaBrezziMultiplier a b ha_inf ha_nd hb f g‖ ≤
      (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  obtain ⟨up, hup, -, hp_bd⟩ := exists_babuskaBrezzi_with_bounds ha_inf ha_nd hb f g
  have heq := eq_babuskaBrezziSolution ha_inf ha_nd hb hup.1 hup.2
  simpa [babuskaBrezziMultiplier_def, ← heq] using hp_bd

/-- **Strict generality over kernel-coercive Brezzi theory**: explicit `ℝ³ × ℝ` saddle-point pair
`(a, b)` where `a` is indefinite on `b.ker` (`∃ z ∈ b.ker, a z z < 0`), yet `(a, b)` satisfies
all hypotheses of `existsUnique_babuskaBrezzi` with `α = β = 1`. -/
theorem exists_indefinite_kernel_babuskaBrezzi :
    ∃ (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (b : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ →L[ℝ] ℝ),
      (∃ z ∈ b.ker, a z z < 0) ∧
      (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith 1 ∧
      (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsAdjointNondegenerate ∧
      b.flip.SatisfiesInfSupWith 1 := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    p0.smulRight p0 - p1.smulRight p1 + p2.smulRight p2
  let b : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ →L[ℝ] ℝ :=
    p2.smulRight (ContinuousLinearMap.id ℝ ℝ)
  let mk3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i ↦ if i = 0 then x else if i = 1 then y else z)
  have ha_app (u v : EuclideanSpace ℝ (Fin 3)) :
      a u v = u 0 * v 0 - u 1 * v 1 + u 2 * v 2 := by simp [a, p0, p1, p2]
  have hb_app (v : EuclideanSpace ℝ (Fin 3)) (q : ℝ) : b v q = v 2 * q := by simp [b, p2]
  have hker (v : EuclideanSpace ℝ (Fin 3)) : v ∈ b.ker ↔ v 2 = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h ↦ by simpa [hb_app] using ContinuousLinearMap.ext_iff.mp h 1,
      fun h ↦ ContinuousLinearMap.ext fun q ↦ by simp [hb_app, h]⟩
  have hinf : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).SatisfiesInfSupWith 1 := by
    rw [satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · rw [hu, map_zero, norm_zero, mul_zero]; exact norm_nonneg _
    · have hu2 : u.1 2 = 0 := (hker u.1).mp u.2
      let w0 : EuclideanSpace ℝ (Fin 3) := mk3 (u.1 0) (-u.1 1) 0
      have hw00 : w0 0 = u.1 0 := by simp [w0, mk3]
      have hw01 : w0 1 = -u.1 1 := by simp [w0, mk3]
      have hw02 : w0 2 = 0 := by simp [w0, mk3]
      have hw0_ker : w0 ∈ b.ker := (hker w0).mpr hw02
      have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 = ‖u‖ ^ 2 := by
        rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, hu2, Real.norm_eq_abs, sq_abs]
      have hw0_norm : ‖w0‖ = ‖u‖ := by
        rw [← Real.sqrt_sq (norm_nonneg w0), ← Real.sqrt_sq (norm_nonneg u),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        congr 1
        simp only [hw00, hw01, hw02, Real.norm_eq_abs, sq_abs, abs_neg, abs_zero, ← hsq]
        ring
      have hpos : 0 < ‖w0‖ := hw0_norm ▸ norm_pos_iff.mpr hu
      let w : b.ker := ⟨‖w0‖⁻¹ • w0, Submodule.smul_mem _ _ hw0_ker⟩
      have hw_norm : ‖w‖ = 1 := by
        rw [← Submodule.norm_coe, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have heval : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL) u w = ‖u‖ := by
        change a u.1 (‖w0‖⁻¹ • w0) = ‖u‖
        rw [map_smul, smul_eq_mul, ha_app, hw00, hw01, hw02, hu2]
        calc ‖w0‖⁻¹ * (u.1 0 * u.1 0 - u.1 1 * -u.1 1 + 0 * 0)
            = ‖u‖⁻¹ * ‖u‖ ^ 2 := by rw [hw0_norm, ← hsq]; ring
          _ = ‖u‖ := by rw [sq, inv_mul_cancel_left₀ (hw0_norm ▸ hpos.ne')]
      have hle := ((a.bilinearComp b.ker.subtypeL b.ker.subtypeL) u).le_opNorm w
      rw [hw_norm, mul_one, heval, Real.norm_of_nonneg (norm_nonneg u)] at hle
      linarith
  refine ⟨a, b, ?_, hinf, isAdjointNondegenerate_of_finrank_eq hinf rfl, ?_⟩
  · refine ⟨mk3 0 1 0, (hker _).mpr (by simp [mk3]), ?_⟩
    simp [ha_app, mk3]
  · rw [satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun q ↦ ?_⟩
    have hv_sq : ‖mk3 0 0 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [mk3]
    have hv_norm : ‖mk3 0 0 1‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hv_sq, Real.sqrt_one]
    have hle := (b.flip q).le_opNorm (mk3 0 0 1)
    rw [hv_norm, mul_one] at hle
    simpa [hb_app, mk3] using hle

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Discrete Non-Coercive Babuška–Brezzi Primal Error Bound**: on closed subspaces `(V_h, Q_h)`
satisfying discrete kernel inf-sup with constant `αh > 0` and discrete LBB with constant `βh > 0`,
the primal Galerkin error satisfies the quasi-optimal Brezzi–Falk bound without assuming kernel
positivity of `a`. -/
theorem mixed_infSup_primal_error_le {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {Q_h : Submodule ℝ Q} [CompleteSpace Q_h]
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u u_h : V} {p p_h : Q} {αh βh : ℝ}
    (hu_eq : ∀ v : V, a u v + b v p = f v) (hu_b : ∀ q : Q, b u q = g q)
    (hu_h_mem : u_h ∈ V_h) (hp_h_mem : p_h ∈ Q_h)
    (huh_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (huh_b : ∀ q_h ∈ Q_h, b u_h q_h = g q_h)
    (ha_h : ((a.bilinearComp V_h.subtypeL V_h.subtypeL).bilinearComp
      (b.discreteConstraintKer V_h Q_h).subtypeL
      (b.discreteConstraintKer V_h Q_h).subtypeL).SatisfiesInfSupWith αh)
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith βh)
    {v_h : V} (hv_h : v_h ∈ V_h) {q_h : Q} (hq_h : q_h ∈ Q_h) :
    ‖u - u_h‖ ≤ (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ + (‖b‖ / αh) * ‖p - q_h‖ := by
  let b_h := b.bilinearComp V_h.subtypeL Q_h.subtypeL
  let Z_h := b.discreteConstraintKer V_h Q_h
  let a_Zh := (a.bilinearComp V_h.subtypeL V_h.subtypeL).bilinearComp Z_h.subtypeL Z_h.subtypeL
  let ℓ_b : StrongDual ℝ Q_h := (b (u - v_h)).comp Q_h.subtypeL
  have hℓ_norm : ‖ℓ_b‖ ≤ ‖b‖ * ‖u - v_h‖ := by
    refine ℓ_b.opNorm_le_bound (by positivity) fun r ↦ ?_
    calc ‖ℓ_b r‖ = ‖b (u - v_h) r.1‖ := rfl
      _ ≤ ‖b (u - v_h)‖ * ‖r.1‖ := (b (u - v_h)).le_opNorm r.1
      _ ≤ ‖b‖ * ‖u - v_h‖ * ‖r‖ := by
          rw [Submodule.norm_coe]
          exact mul_le_mul_of_nonneg_right (b.le_opNorm (u - v_h)) (norm_nonneg r)
  let y_h : V_h := constraintRightInv b_h hb_h ℓ_b
  have hy_norm : ‖(y_h : V)‖ ≤ (‖b‖ / βh) * ‖u - v_h‖ := by
    rw [Submodule.norm_coe]
    calc ‖y_h‖ ≤ ‖ℓ_b‖ / βh := norm_constraintRightInv_apply_le b_h hb_h ℓ_b
      _ ≤ (‖b‖ * ‖u - v_h‖) / βh := div_le_div_of_nonneg_right hℓ_norm hb_h.pos.le
      _ = (‖b‖ / βh) * ‖u - v_h‖ := by ring
  let w_h : V_h := ⟨v_h, hv_h⟩ + y_h
  have huw_norm : ‖u - w_h.1‖ ≤ (1 + ‖b‖ / βh) * ‖u - v_h‖ := by
    have hsub : u - w_h.1 = (u - v_h) - y_h.1 := by simp [w_h, sub_sub]
    rw [hsub]
    calc ‖(u - v_h) - y_h.1‖ ≤ ‖u - v_h‖ + ‖y_h.1‖ := norm_sub_le _ _
      _ ≤ ‖u - v_h‖ + (‖b‖ / βh) * ‖u - v_h‖ := by gcongr
      _ = (1 + ‖b‖ / βh) * ‖u - v_h‖ := by ring
  have hz_ker : w_h - ⟨u_h, hu_h_mem⟩ ∈ Z_h := by
    rw [mem_discreteConstraintKer_iff]; intro r_h hr_h
    have hy_eq : b y_h.1 r_h = b (u - v_h) r_h :=
      apply_constraintRightInv b_h hb_h ℓ_b ⟨r_h, hr_h⟩
    have huh_r := huh_b r_h hr_h
    have hu_r := hu_b r_h
    change b (v_h + y_h.1 - u_h) r_h = 0
    simp only [map_sub, map_add, sub_apply, add_apply]
    simp only [map_sub, sub_apply] at hy_eq; linarith
  let z_h : Z_h := ⟨w_h - ⟨u_h, hu_h_mem⟩, hz_ker⟩
  have ha_Zh_bound : ‖a_Zh z_h‖ ≤ ‖a‖ * ‖u - w_h.1‖ + ‖b‖ * ‖p - q_h‖ := by
    refine (a_Zh z_h).opNorm_le_bound (by positivity) fun ζ ↦ ?_
    have horth : a (u - u_h) ζ.1.1 + b ζ.1.1 (p - p_h) = 0 := by
      have h1 := hu_eq ζ.1.1; have h2 := huh_eq ζ.1.1 ζ.1.2
      simp only [map_sub, sub_apply]; linarith
    have hb_qp : b ζ.1.1 (p - p_h) = b ζ.1.1 (p - q_h) := by
      have h0 : b ζ.1.1 (q_h - p_h) = 0 :=
        mem_discreteConstraintKer_iff.mp ζ.2 (q_h - p_h) (Q_h.sub_mem hq_h hp_h_mem)
      simp only [map_sub] at h0 ⊢; linarith
    have heq : a_Zh z_h ζ = a (w_h.1 - u) ζ.1.1 - b ζ.1.1 (p - q_h) := by
      change a (w_h.1 - u_h) ζ.1.1 = a (w_h.1 - u) ζ.1.1 - b ζ.1.1 (p - q_h)
      have hsplit : w_h.1 - u_h = (w_h.1 - u) + (u - u_h) := by abel
      rw [hsplit, map_add, add_apply]; linarith
    have hnorm_ζ : ‖ζ.1.1‖ = ‖ζ‖ := rfl
    have ha_le : |a (w_h.1 - u) ζ.1.1| ≤ ‖a‖ * ‖u - w_h.1‖ * ‖ζ‖ := by
      rw [← Real.norm_eq_abs, ← hnorm_ζ, norm_sub_rev u w_h.1]
      exact ((a (w_h.1 - u)).le_opNorm ζ.1.1).trans
        (mul_le_mul_of_nonneg_right (a.le_opNorm (w_h.1 - u)) (norm_nonneg _))
    have hb_le : |b ζ.1.1 (p - q_h)| ≤ ‖b‖ * ‖p - q_h‖ * ‖ζ‖ := by
      rw [← Real.norm_eq_abs, ← hnorm_ζ]
      calc ‖b ζ.1.1 (p - q_h)‖ ≤ ‖b ζ.1.1‖ * ‖p - q_h‖ := (b ζ.1.1).le_opNorm _
        _ ≤ ‖b‖ * ‖ζ.1.1‖ * ‖p - q_h‖ :=
            mul_le_mul_of_nonneg_right (b.le_opNorm ζ.1.1) (norm_nonneg _)
        _ = ‖b‖ * ‖p - q_h‖ * ‖ζ.1.1‖ := by ring
    rw [Real.norm_eq_abs, heq]
    calc |a (w_h.1 - u) ζ.1.1 - b ζ.1.1 (p - q_h)|
        ≤ |a (w_h.1 - u) ζ.1.1| + |b ζ.1.1 (p - q_h)| := abs_sub _ _
      _ ≤ (‖a‖ * ‖u - w_h.1‖ + ‖b‖ * ‖p - q_h‖) * ‖ζ‖ := by linarith
  have hz_norm : ‖w_h.1 - u_h‖ ≤ (‖a‖ / αh) * ‖u - w_h.1‖ + (‖b‖ / αh) * ‖p - q_h‖ := by
    have hmul : αh * ‖z_h‖ ≤ ‖a‖ * ‖u - w_h.1‖ + ‖b‖ * ‖p - q_h‖ :=
      (ha_h.mul_norm_le z_h).trans ha_Zh_bound
    have hdiv := (le_inv_mul_iff₀ ha_h.pos).mpr hmul
    have hnorm_z : ‖z_h‖ = ‖w_h.1 - u_h‖ := rfl
    rw [hnorm_z] at hdiv
    linarith [show αh⁻¹ * (‖a‖ * ‖u - w_h.1‖ + ‖b‖ * ‖p - q_h‖) =
      (‖a‖ / αh) * ‖u - w_h.1‖ + (‖b‖ / αh) * ‖p - q_h‖ by ring]
  have hαh_nn : 0 ≤ ‖a‖ / αh := div_nonneg (norm_nonneg a) ha_h.pos.le
  calc ‖u - u_h‖ = ‖(u - w_h.1) + (w_h.1 - u_h)‖ := by congr 1; abel
    _ ≤ ‖u - w_h.1‖ + ‖w_h.1 - u_h‖ := norm_add_le _ _
    _ ≤ ‖u - w_h.1‖ + ((‖a‖ / αh) * ‖u - w_h.1‖ + (‖b‖ / αh) * ‖p - q_h‖) := by gcongr
    _ = (1 + ‖a‖ / αh) * ‖u - w_h.1‖ + (‖b‖ / αh) * ‖p - q_h‖ := by ring
    _ ≤ (1 + ‖a‖ / αh) * ((1 + ‖b‖ / βh) * ‖u - v_h‖) + (‖b‖ / αh) * ‖p - q_h‖ := by gcongr
    _ = (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ + (‖b‖ / αh) * ‖p - q_h‖ := by ring

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Discrete Non-Coercive Babuška–Brezzi Multiplier Error Bound** under discrete LBB `βh > 0`. -/
theorem mixed_infSup_multiplier_error_le {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} {Q_h : Submodule ℝ Q}
    {f : StrongDual ℝ V} {u u_h : V} {p p_h : Q} {βh : ℝ}
    (hu_eq : ∀ v : V, a u v + b v p = f v) (hp_h_mem : p_h ∈ Q_h)
    (huh_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith βh)
    {q_h : Q} (hq_h : q_h ∈ Q_h) :
    ‖p - p_h‖ ≤ (‖a‖ / βh) * ‖u - u_h‖ + (1 + ‖b‖ / βh) * ‖p - q_h‖ :=
  mixed_multiplier_error_le hu_eq hp_h_mem huh_eq hb_h hq_h

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Mixed Saddle-Point First Strang Lemma**: error estimate for variational crimes when the
discrete saddle-point solution `(u_h, p_h) ∈ V_h × Q_h` is computed with perturbed forms
`(a_h, b_h, f_h, g_h)` satisfying discrete kernel inf-sup `αh > 0` on `b_h.ker` and discrete LBB
`βh > 0`. -/
theorem mixed_strang_primal_error_le {V_h : Submodule ℝ V} [CompleteSpace V_h]
    {Q_h : Submodule ℝ Q} [CompleteSpace Q_h]
    (a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ) (b_h : V_h →L[ℝ] Q_h →L[ℝ] ℝ)
    (f_h : StrongDual ℝ V_h) (g_h : StrongDual ℝ Q_h)
    {u : V} {u_h v_h : V_h} {p_h q_h : Q_h} {αh βh δ_eq δ_b : ℝ}
    (hsol1 : ∀ w_h : V_h, a_h u_h w_h + b_h w_h p_h = f_h w_h)
    (hsol2 : ∀ r_h : Q_h, b_h u_h r_h = g_h r_h)
    (ha_h : (a_h.bilinearComp b_h.ker.subtypeL b_h.ker.subtypeL).SatisfiesInfSupWith αh)
    (hb_h : b_h.flip.SatisfiesInfSupWith βh)
    (hδ_eq_nn : 0 ≤ δ_eq)
    (hδ_eq : ∀ ζ : b_h.ker, |f_h ζ.1 - a_h v_h ζ.1 - b_h ζ.1 q_h| ≤ δ_eq * ‖ζ‖)
    (hδ_b_nn : 0 ≤ δ_b)
    (hδ_b : ∀ r_h : Q_h, |g_h r_h - b_h v_h r_h| ≤ δ_b * ‖r_h‖) :
    ‖u - u_h.1‖ ≤ ‖u - v_h.1‖ + (1 + ‖a_h‖ / αh) * (δ_b / βh) + δ_eq / αh := by
  let r_g : StrongDual ℝ Q_h := g_h - b_h v_h
  have hrg_norm : ‖r_g‖ ≤ δ_b :=
    r_g.opNorm_le_bound hδ_b_nn fun r_h ↦ by simpa [r_g, Real.norm_eq_abs] using hδ_b r_h
  let y_h : V_h := constraintRightInv b_h hb_h r_g
  have hy_norm : ‖y_h‖ ≤ δ_b / βh :=
    (norm_constraintRightInv_apply_le b_h hb_h r_g).trans
      (div_le_div_of_nonneg_right hrg_norm hb_h.pos.le)
  let w_h : V_h := v_h + y_h
  have hz_ker : u_h - w_h ∈ b_h.ker := by
    rw [LinearMap.mem_ker]; ext r_h
    have hy_eq : b_h y_h r_h = g_h r_h - b_h v_h r_h := apply_constraintRightInv b_h hb_h r_g r_h
    have hs2 := hsol2 r_h
    change b_h (u_h - (v_h + y_h)) r_h = 0
    simp only [map_sub, map_add, sub_apply, add_apply]; linarith
  let z_h : b_h.ker := ⟨u_h - w_h, hz_ker⟩
  let a_Zh := a_h.bilinearComp b_h.ker.subtypeL b_h.ker.subtypeL
  have ha_Zh_bd : ‖a_Zh z_h‖ ≤ δ_eq + ‖a_h‖ * ‖y_h‖ := by
    refine (a_Zh z_h).opNorm_le_bound (by positivity) fun ζ ↦ ?_
    have hbp : b_h ζ.1 (p_h - q_h) = 0 := by have hm : b_h ζ.1 = 0 := ζ.2; simp [hm]
    have hs1 := hsol1 ζ.1
    have heq : a_Zh z_h ζ = (f_h ζ.1 - a_h v_h ζ.1 - b_h ζ.1 q_h) - a_h y_h ζ.1 := by
      change a_h (u_h - (v_h + y_h)) ζ.1 = (f_h ζ.1 - a_h v_h ζ.1 - b_h ζ.1 q_h) - a_h y_h ζ.1
      simp only [map_sub] at hbp
      simp only [map_sub, map_add, sub_apply, add_apply]; linarith
    have hay : |a_h y_h ζ.1| ≤ ‖a_h‖ * ‖y_h‖ * ‖ζ‖ := by
      rw [← Real.norm_eq_abs]
      have hnorm : ‖ζ.1‖ = ‖ζ‖ := rfl
      rw [← hnorm]
      exact ((a_h y_h).le_opNorm ζ.1).trans
        (mul_le_mul_of_nonneg_right (a_h.le_opNorm y_h) (norm_nonneg _))
    rw [Real.norm_eq_abs, heq]
    calc |(f_h ζ.1 - a_h v_h ζ.1 - b_h ζ.1 q_h) - a_h y_h ζ.1|
        ≤ |f_h ζ.1 - a_h v_h ζ.1 - b_h ζ.1 q_h| + |a_h y_h ζ.1| := abs_sub _ _
      _ ≤ (δ_eq + ‖a_h‖ * ‖y_h‖) * ‖ζ‖ := by linarith [hδ_eq ζ]
  have hz_norm : ‖u_h - w_h‖ ≤ δ_eq / αh + (‖a_h‖ / αh) * ‖y_h‖ := by
    have hmul : αh * ‖z_h‖ ≤ δ_eq + ‖a_h‖ * ‖y_h‖ := (ha_h.mul_norm_le z_h).trans ha_Zh_bd
    have hdiv := (le_inv_mul_iff₀ ha_h.pos).mpr hmul
    have hnz : ‖z_h‖ = ‖u_h - w_h‖ := rfl
    rw [hnz] at hdiv
    linarith [show αh⁻¹ * (δ_eq + ‖a_h‖ * ‖y_h‖) = δ_eq / αh + (‖a_h‖ / αh) * ‖y_h‖ by ring]
  have hα_nn : 0 ≤ 1 + ‖a_h‖ / αh := by have := ha_h.pos; positivity
  calc ‖u - u_h.1‖ = ‖(u - v_h.1) - y_h.1 - (u_h - w_h).1‖ := by
        congr 1; simp only [w_h, Submodule.coe_add, Submodule.coe_sub]; abel
    _ ≤ ‖(u - v_h.1) - y_h.1‖ + ‖(u_h - w_h).1‖ := norm_sub_le _ _
    _ ≤ ‖u - v_h.1‖ + ‖y_h.1‖ + ‖(u_h - w_h).1‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ = ‖u - v_h.1‖ + ‖y_h‖ + ‖u_h - w_h‖ := by rw [Submodule.norm_coe, Submodule.norm_coe]
    _ ≤ ‖u - v_h.1‖ + ‖y_h‖ + (δ_eq / αh + (‖a_h‖ / αh) * ‖y_h‖) := by gcongr
    _ = ‖u - v_h.1‖ + (1 + ‖a_h‖ / αh) * ‖y_h‖ + δ_eq / αh := by ring
    _ ≤ ‖u - v_h.1‖ + (1 + ‖a_h‖ / αh) * (δ_b / βh) + δ_eq / αh := by gcongr

omit [CompleteSpace V] [CompleteSpace Q] in
/-- **Mixed Saddle-Point Aubin–Nitsche Pivot Duality Bound**: given a continuous pivot embedding
`ι : V →L[ℝ] H` into a real inner product space `H`, if for every dual datum `ψ ∈ H` the adjoint
saddle-point solution `(z_ψ, χ_ψ)` admits discrete approximants in `V_h × Q_h` within `(σ_z, σ_χ)
* ‖ψ‖`, then `‖ι (u - u_h)‖ ≤ (‖a‖ * σ_z + ‖b‖ * σ_χ) * ‖u - u_h‖ + ‖b‖ * σ_z * ‖p - p_h‖`. -/
theorem mixed_aubinNitsche_map_error_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) (ι : V →L[ℝ] H)
    (V_h : Submodule ℝ V) (Q_h : Submodule ℝ Q)
    {u u_h : V} {p p_h : Q} {σ_z σ_χ : ℝ} (hσ_z : 0 ≤ σ_z) (hσ_χ : 0 ≤ σ_χ)
    (horth1 : ∀ w_h ∈ V_h, a (u - u_h) w_h + b w_h (p - p_h) = 0)
    (horth2 : ∀ r_h ∈ Q_h, b (u - u_h) r_h = 0)
    (hadj : ∀ ψ : H, ∃ (z : V) (χ : Q) (z_h : V) (χ_h : Q),
      z_h ∈ V_h ∧ χ_h ∈ Q_h ∧
      (∀ v : V, a v z + b v χ = ⟪ψ, ι v⟫) ∧ (∀ q : Q, b z q = 0) ∧
      ‖z - z_h‖ ≤ σ_z * ‖ψ‖ ∧ ‖χ - χ_h‖ ≤ σ_χ * ‖ψ‖) :
    ‖ι (u - u_h)‖ ≤ (‖a‖ * σ_z + ‖b‖ * σ_χ) * ‖u - u_h‖ + ‖b‖ * σ_z * ‖p - p_h‖ := by
  by_cases he : ι (u - u_h) = 0
  · rw [he, norm_zero]; positivity
  · set ψ := ι (u - u_h)
    have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr he
    obtain ⟨z, χ, z_h, χ_h, hzh, hχh, hadj1, hadj2, hzn, hχn⟩ := hadj ψ
    have hid : ‖ψ‖ ^ 2 =
        a (u - u_h) (z - z_h) + b (u - u_h) (χ - χ_h) + b (z - z_h) (p - p_h) := by
      have h1 : ⟪ψ, ι (u - u_h)⟫ = ‖ψ‖ ^ 2 := real_inner_self_eq_norm_sq ψ
      have h2 := hadj1 (u - u_h); rw [h1] at h2
      have h3 := horth1 z_h hzh; have h4 := horth2 χ_h hχh; have h5 := hadj2 (p - p_h)
      simp only [map_sub, sub_apply] at h2 h3 h4 h5 ⊢; linarith
    have ha_bd : a (u - u_h) (z - z_h) ≤ ‖a‖ * ‖u - u_h‖ * (σ_z * ‖ψ‖) :=
      (le_abs_self _).trans (((a (u - u_h)).le_opNorm _).trans
        (by simpa only [mul_assoc] using
          mul_le_mul (a.le_opNorm _) hzn (norm_nonneg _) (by positivity)))
    have hb1_bd : b (u - u_h) (χ - χ_h) ≤ ‖b‖ * ‖u - u_h‖ * (σ_χ * ‖ψ‖) :=
      (le_abs_self _).trans (((b (u - u_h)).le_opNorm _).trans
        (by simpa only [mul_assoc] using
          mul_le_mul (b.le_opNorm _) hχn (norm_nonneg _) (by positivity)))
    have hb2_bd : b (z - z_h) (p - p_h) ≤ ‖b‖ * (σ_z * ‖ψ‖) * ‖p - p_h‖ := by
      calc b (z - z_h) (p - p_h) ≤ ‖b (z - z_h) (p - p_h)‖ := le_abs_self _
        _ ≤ ‖b (z - z_h)‖ * ‖p - p_h‖ := (b (z - z_h)).le_opNorm _
        _ ≤ (‖b‖ * (σ_z * ‖ψ‖)) * ‖p - p_h‖ :=
            mul_le_mul_of_nonneg_right
              ((b.le_opNorm _).trans (mul_le_mul_of_nonneg_left hzn (norm_nonneg b)))
              (norm_nonneg _)
        _ = ‖b‖ * (σ_z * ‖ψ‖) * ‖p - p_h‖ := by ring
    have hmul : ‖ψ‖ * ‖ψ‖ ≤
        ((‖a‖ * σ_z + ‖b‖ * σ_χ) * ‖u - u_h‖ + ‖b‖ * σ_z * ‖p - p_h‖) * ‖ψ‖ := by
      calc ‖ψ‖ * ‖ψ‖ = ‖ψ‖ ^ 2 := (sq ‖ψ‖).symm
        _ ≤ ‖a‖ * ‖u - u_h‖ * (σ_z * ‖ψ‖) + ‖b‖ * ‖u - u_h‖ * (σ_χ * ‖ψ‖) +
              ‖b‖ * (σ_z * ‖ψ‖) * ‖p - p_h‖ := by linarith
        _ = ((‖a‖ * σ_z + ‖b‖ * σ_χ) * ‖u - u_h‖ + ‖b‖ * σ_z * ‖p - p_h‖) * ‖ψ‖ := by ring
    exact le_of_mul_le_mul_right hmul hψ_pos

end BabuskaBrezzi

end PaperLib.ContinuousLinearMap

/-! ### 2. Unified `θ`-IPDG, LDG Lifting & Elimination, HDG Condensation, and VEM Convergence -/

namespace PaperLib.FiniteElement

open _root_.FiniteElement

section IPDGLDGHDG

/-- Unified `θ`-interior-penalty discontinuous Galerkin bilinear form
`B_{θ, γ}(u, v) = aBulk(u, v) - flux(u, v) - θ * flux(v, u) + γ * jump(u, v)`. -/
def ipdgBilinear {V : Type*} (aBulk flux jump : V → V → ℝ) (θ γ : ℝ) (u v : V) : ℝ :=
  aBulk u v - flux u v - θ * flux v u + γ * jump u v

theorem ipdgBilinear_def {V : Type*} (aBulk flux jump : V → V → ℝ) (θ γ : ℝ) (u v : V) :
    ipdgBilinear aBulk flux jump θ γ u v =
      aBulk u v - flux u v - θ * flux v u + γ * jump u v := by rfl

/-- At `θ = 1`, `ipdgBilinear` coincides identically with `sipgBilinear`. -/
@[simp, grind =] theorem ipdgBilinear_one_eq_sipgBilinear {V : Type*} (aBulk flux jump : V → V → ℝ)
    (γ : ℝ) (u v : V) :
    ipdgBilinear aBulk flux jump 1 γ u v =
      NumericalAnalysis.DiscontinuousGalerkin.sipgBilinear aBulk flux jump γ u v := by
  simp [ipdgBilinear_def, NumericalAnalysis.DiscontinuousGalerkin.sipgBilinear_def]

/-- Exact skew-flux cancellation on the diagonal for Nonsymmetric Interior Penalty DG (`θ = -1`). -/
@[simp, grind =] theorem ipdgBilinear_neg_one_self {V : Type*} (aBulk flux jump : V → V → ℝ)
    (γ : ℝ) (v : V) :
    ipdgBilinear aBulk flux jump (-1) γ v v = aBulk v v + γ * jump v v := by
  rw [ipdgBilinear_def]; ring

/-- **Unconditional NIPG Coercivity** (`θ = -1`): for EVERY positive penalty `γ > 0` (without any
discrete trace threshold), `min c₁ γ * sipgEnergySq gradSq jumpSq v ≤ ipdgBilinear (-1) γ v v`. -/
theorem nipgBilinear_coercive {V : Type*} {aBulk flux jump : V → V → ℝ}
    {gradSq jumpSq : V → ℝ} {c₁ γ : ℝ}
    (hgrad_nn : ∀ v, 0 ≤ gradSq v) (hjump_nn : ∀ v, 0 ≤ jumpSq v)
    (haBulk : ∀ v, c₁ * gradSq v ≤ aBulk v v) (hjump : ∀ v, jump v v = jumpSq v) (v : V) :
    min c₁ γ * NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq gradSq jumpSq v ≤
      ipdgBilinear aBulk flux jump (-1) γ v v := by
  rw [ipdgBilinear_neg_one_self, NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq_def,
    hjump v, mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_left c₁ γ) (hgrad_nn v)).trans (haBulk v))
    (mul_le_mul_of_nonneg_right (min_le_right c₁ γ) (hjump_nn v))

/-- **Unified `θ`-IPDG Coercivity** for arbitrary symmetry parameter `θ ∈ ℝ`: whenever
`((1 + θ) ^ 2 * C_tr ^ 2) / (2 * c₁) + c₁ / 2 ≤ γ`, `(c₁ / 2) * sipgEnergySq v ≤ B_{θ, γ}(v, v)`
(recovering `γ ≥ 2 C_tr² / c₁ + c₁ / 2` for SIPG `θ = 1`, `C_tr² / (2 c₁) + c₁ / 2` for IIPG
`θ = 0`, and `c₁ / 2` for NIPG `θ = -1`). -/
theorem ipdgBilinear_coercive {V : Type*} {aBulk flux jump : V → V → ℝ}
    {gradSq jumpSq : V → ℝ} {c₁ C_tr θ γ : ℝ}
    (hc₁ : 0 < c₁) (hgrad_nn : ∀ v, 0 ≤ gradSq v) (hjump_nn : ∀ v, 0 ≤ jumpSq v)
    (haBulk : ∀ v, c₁ * gradSq v ≤ aBulk v v) (hjump : ∀ v, jump v v = jumpSq v)
    (hflux : ∀ u v, |flux u v| ≤ C_tr * Real.sqrt (gradSq u) * Real.sqrt (jumpSq v))
    (hγ : (1 + θ) ^ 2 * C_tr ^ 2 / (2 * c₁) + c₁ / 2 ≤ γ) (v : V) :
    (c₁ / 2) * NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq gradSq jumpSq v ≤
      ipdgBilinear aBulk flux jump θ γ v v := by
  rw [ipdgBilinear_def, NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq_def, hjump v]
  have hfv : (1 + θ) * flux v v ≤
      |(1 + θ) * C_tr| * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v) := by
    calc (1 + θ) * flux v v ≤ |(1 + θ) * flux v v| := le_abs_self _
      _ = |1 + θ| * |flux v v| := abs_mul _ _
      _ ≤ |1 + θ| * (C_tr * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v)) :=
          mul_le_mul_of_nonneg_left (hflux v v) (abs_nonneg _)
      _ ≤ |1 + θ| * (|C_tr| * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self C_tr) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)) (abs_nonneg _)
      _ = |(1 + θ) * C_tr| * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v) := by rw [abs_mul]; ring
  set K := |(1 + θ) * C_tr|
  have hK_sq : K ^ 2 = (1 + θ) ^ 2 * C_tr ^ 2 := by dsimp [K]; rw [sq_abs, mul_pow]
  have hyoung : K * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v) ≤
      (c₁ / 2) * gradSq v + (K ^ 2 / (2 * c₁)) * jumpSq v := by
    have hsq := sq_nonneg (c₁ * Real.sqrt (gradSq v) - K * Real.sqrt (jumpSq v))
    have hexp : (c₁ * Real.sqrt (gradSq v) - K * Real.sqrt (jumpSq v)) ^ 2 =
        c₁ ^ 2 * gradSq v + K ^ 2 * jumpSq v -
          2 * c₁ * (K * Real.sqrt (gradSq v) * Real.sqrt (jumpSq v)) := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (hgrad_nn v), Real.sq_sqrt (hjump_nn v)]; ring
    have h1 : 2 * c₁ * ((c₁ / 2) * gradSq v + (K ^ 2 / (2 * c₁)) * jumpSq v) =
        c₁ ^ 2 * gradSq v + K ^ 2 * jumpSq v := by field_simp [hc₁.ne']
    exact le_of_mul_le_mul_left (a := 2 * c₁) (by linarith) (by linarith)
  rw [hK_sq] at hyoung
  have ha := haBulk v
  have hγJ := mul_le_mul_of_nonneg_right hγ (hjump_nn v)
  linarith [show aBulk v v - flux v v - θ * flux v v = aBulk v v - (1 + θ) * flux v v by ring]

/-- Continuity of `ipdgBilinear` in the DG energy norm with constant `c₂ + (1 + |θ|) * C_tr + |γ|`.
-/
theorem ipdgBilinear_continuous {V : Type*} {aBulk flux jump : V → V → ℝ}
    {gradSq jumpSq : V → ℝ} {c₂ C_tr θ γ : ℝ}
    (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C_tr)
    (hgrad_nn : ∀ v, 0 ≤ gradSq v) (hjump_nn : ∀ v, 0 ≤ jumpSq v)
    (haBulk : ∀ u v, |aBulk u v| ≤ c₂ * Real.sqrt (gradSq u) * Real.sqrt (gradSq v))
    (hflux : ∀ u v, |flux u v| ≤ C_tr * Real.sqrt (gradSq u) * Real.sqrt (jumpSq v))
    (hjump : ∀ u v, |jump u v| ≤ Real.sqrt (jumpSq u) * Real.sqrt (jumpSq v)) (u v : V) :
    |ipdgBilinear aBulk flux jump θ γ u v| ≤
      (c₂ + (1 + |θ|) * C_tr + |γ|) *
        Real.sqrt (NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq gradSq jumpSq u) *
        Real.sqrt (NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq gradSq jumpSq v) := by
  rw [ipdgBilinear_def]
  set Eu := Real.sqrt (NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq gradSq jumpSq u)
  set Ev := Real.sqrt (NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq gradSq jumpSq v)
  have hGu : Real.sqrt (gradSq u) ≤ Eu := Real.sqrt_le_sqrt (le_add_of_nonneg_right (hjump_nn u))
  have hJu : Real.sqrt (jumpSq u) ≤ Eu := Real.sqrt_le_sqrt (le_add_of_nonneg_left (hgrad_nn u))
  have hGv : Real.sqrt (gradSq v) ≤ Ev := Real.sqrt_le_sqrt (le_add_of_nonneg_right (hjump_nn v))
  have hJv : Real.sqrt (jumpSq v) ≤ Ev := Real.sqrt_le_sqrt (le_add_of_nonneg_left (hgrad_nn v))
  have h1 : |aBulk u v| ≤ c₂ * Eu * Ev := by
    calc |aBulk u v| ≤ c₂ * (Real.sqrt (gradSq u) * Real.sqrt (gradSq v)) := by
          linarith [haBulk u v]
      _ ≤ c₂ * (Eu * Ev) := mul_le_mul_of_nonneg_left
          (mul_le_mul hGu hGv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc₂
      _ = c₂ * Eu * Ev := by ring
  have h2 : |flux u v| ≤ C_tr * Eu * Ev := by
    calc |flux u v| ≤ C_tr * (Real.sqrt (gradSq u) * Real.sqrt (jumpSq v)) := by
          linarith [hflux u v]
      _ ≤ C_tr * (Eu * Ev) := mul_le_mul_of_nonneg_left
          (mul_le_mul hGu hJv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC
      _ = C_tr * Eu * Ev := by ring
  have h3 : |θ * flux v u| ≤ |θ| * C_tr * Eu * Ev := by
    rw [abs_mul]
    have hvu : |flux v u| ≤ C_tr * (Ev * Eu) :=
      (by linarith [hflux v u] : |flux v u| ≤ C_tr * (Real.sqrt (gradSq v) * Real.sqrt (jumpSq u)))
        |>.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hGv hJu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC)
    calc |θ| * |flux v u| ≤ |θ| * (C_tr * (Ev * Eu)) :=
          mul_le_mul_of_nonneg_left hvu (abs_nonneg θ)
      _ = |θ| * C_tr * Eu * Ev := by ring
  have h4 : |γ * jump u v| ≤ |γ| * Eu * Ev := by
    rw [abs_mul]
    calc |γ| * |jump u v| ≤ |γ| * (Eu * Ev) := mul_le_mul_of_nonneg_left
          ((hjump u v).trans (mul_le_mul hJu hJv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (abs_nonneg γ)
      _ = |γ| * Eu * Ev := by ring
  linarith [abs_add_le (aBulk u v - flux u v - θ * flux v u) (γ * jump u v),
    abs_sub (aBulk u v - flux u v) (θ * flux v u), abs_sub (aBulk u v) (flux u v)]

/-- **LDG Reconstructed Discrete Flux** `σ_h = G_h u_h - R_h u_h`, subtracting the discrete face
jump lifting `R_h` from the broken gradient `G_h`. -/
def ldgDiscreteFlux {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (G_h R_h : V →L[ℝ] W) : V →L[ℝ] W := G_h - R_h

theorem ldgDiscreteFlux_def {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (G_h R_h : V →L[ℝ] W) :
    ldgDiscreteFlux G_h R_h = G_h - R_h := by rfl
section LDG
variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **LDG Primal Bilinear Form** obtained after local elimination of the auxiliary flux variable:
`B_LDG(u, v) = ⟪G_h u - R_h u, G_h v - R_h v⟫ + γ * jump(u, v)`. -/
def ldgPrimalForm (G_h R_h : V →L[ℝ] W) (jump : V →L[ℝ] V →L[ℝ] ℝ) (γ : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : V ↦ ⟪ldgDiscreteFlux G_h R_h u, ldgDiscreteFlux G_h R_h v⟫)
      (fun _ _ _ ↦ by simp [map_add, inner_add_left])
      (fun _ _ _ ↦ by simp [map_smul, inner_smul_left])
      (fun _ _ _ ↦ by simp [map_add, inner_add_right])
      (fun _ _ _ ↦ by simp [map_smul, inner_smul_right]))
    (‖ldgDiscreteFlux G_h R_h‖ * ‖ldgDiscreteFlux G_h R_h‖)
    (fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul
        ((ldgDiscreteFlux G_h R_h).le_opNorm u) ((ldgDiscreteFlux G_h R_h).le_opNorm v)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))) + γ • jump

theorem ldgPrimalForm_def (G_h R_h : V →L[ℝ] W) (jump : V →L[ℝ] V →L[ℝ] ℝ) (γ : ℝ) :
    ldgPrimalForm G_h R_h jump γ =
      LinearMap.mkContinuous₂
        (LinearMap.mk₂ ℝ (fun u v : V ↦ ⟪ldgDiscreteFlux G_h R_h u, ldgDiscreteFlux G_h R_h v⟫)
          (fun _ _ _ ↦ by simp [map_add, inner_add_left])
          (fun _ _ _ ↦ by simp [map_smul, inner_smul_left])
          (fun _ _ _ ↦ by simp [map_add, inner_add_right])
          (fun _ _ _ ↦ by simp [map_smul, inner_smul_right]))
        (‖ldgDiscreteFlux G_h R_h‖ * ‖ldgDiscreteFlux G_h R_h‖)
        (fun u v ↦ by
          rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul
            ((ldgDiscreteFlux G_h R_h).le_opNorm u) ((ldgDiscreteFlux G_h R_h).le_opNorm v)
            (norm_nonneg _) (by positivity)).trans_eq (by ring))) + γ • jump := by rfl

@[simp, grind =] theorem ldgPrimalForm_apply (G_h R_h : V →L[ℝ] W) (jump : V →L[ℝ] V →L[ℝ] ℝ)
    (γ : ℝ) (u v : V) :
    ldgPrimalForm G_h R_h jump γ u v = ⟪G_h u - R_h u, G_h v - R_h v⟫ + γ * jump u v := by rfl

/-- Symmetry of `ldgPrimalForm` whenever `jump` is symmetric. -/
theorem ldgPrimalForm_symm (G_h R_h : V →L[ℝ] W) {jump : V →L[ℝ] V →L[ℝ] ℝ}
    (hjump : ∀ u v, jump u v = jump v u) (γ : ℝ) (u v : V) :
    ldgPrimalForm G_h R_h jump γ u v = ldgPrimalForm G_h R_h jump γ v u := by
  simp only [ldgPrimalForm_apply, real_inner_comm (G_h u - R_h u), hjump u v]

/-- **LDG Mixed-to-Primal Flux Elimination Equivalence** (Cockburn–Shu 1998; Arnold–Brezzi–
Cockburn–Marini 2002): `(σ_h, u_h)` solves the mixed LDG system if and only if
`σ_h = G_h u_h - R_h u_h` and `u_h` solves the symmetric primal LDG variational equation. -/
theorem ldg_mixed_iff_primal (G_h R_h : V →L[ℝ] W) (jump : V →L[ℝ] V →L[ℝ] ℝ) (γ : ℝ)
    (ℓ : V → ℝ) (σ_h : W) (u_h : V) :
    ((∀ τ : W, ⟪σ_h, τ⟫ = ⟪G_h u_h - R_h u_h, τ⟫) ∧
      (∀ v : V, ⟪σ_h, G_h v - R_h v⟫ + γ * jump u_h v = ℓ v)) ↔
    (σ_h = ldgDiscreteFlux G_h R_h u_h ∧
      ∀ v : V, ldgPrimalForm G_h R_h jump γ u_h v = ℓ v) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hσ : σ_h = G_h u_h - R_h u_h := ext_inner_right ℝ h1
    exact ⟨hσ, fun v ↦ by simpa [ldgPrimalForm_apply, ← hσ] using h2 v⟩
  · refine ⟨fun τ ↦ by rw [h1, ldgDiscreteFlux_def, sub_apply], fun v ↦ ?_⟩
    rw [h1, ldgDiscreteFlux_def, sub_apply, ← ldgPrimalForm_apply]
    exact h2 v

/-- **Unconditional Coercivity of LDG for Every Positive Stabilization `γ > 0`**: under discrete
lifting boundedness `‖R_h v‖² ≤ C_lift * jump v v` (`0 ≤ C_lift`), `ldgPrimalForm` is coercive on
`‖G_h v‖² + jump v v` for ALL `γ > 0` with explicit constant `γ / (2 * (C_lift + 1) + γ) > 0`. -/
theorem ldgPrimalForm_coercive (G_h R_h : V →L[ℝ] W) (jump : V →L[ℝ] V →L[ℝ] ℝ)
    {C_lift γ : ℝ} (hC : 0 ≤ C_lift) (hγ : 0 < γ) (hjump_nn : ∀ v : V, 0 ≤ jump v v)
    (hlift : ∀ v : V, ‖R_h v‖ ^ 2 ≤ C_lift * jump v v) (v : V) :
    (γ / (2 * (C_lift + 1) + γ)) * (‖G_h v‖ ^ 2 + jump v v) ≤
      ldgPrimalForm G_h R_h jump γ v v := by
  rw [ldgPrimalForm_apply, real_inner_self_eq_norm_sq]
  set D := 2 * (C_lift + 1)
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hDG_pos : 0 < D + γ := by linarith
  set θ := D / (D + γ)
  have hθ_pos : 0 < θ := div_pos hD_pos hDG_pos
  have hid : θ * ‖G_h v - R_h v‖ ^ 2 =
      θ * (1 - θ) * ‖G_h v‖ ^ 2 - (1 - θ) * ‖R_h v‖ ^ 2 + ‖R_h v - θ • G_h v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hθ_pos.le,
      real_inner_smul_right, real_inner_comm (R_h v)]; ring
  have h1mθ : 1 - θ = γ / (D + γ) := by dsimp [θ]; field_simp [hDG_pos.ne']; ring
  have hsub_ge : ‖G_h v - R_h v‖ ^ 2 ≥ (γ / (D + γ)) * ‖G_h v‖ ^ 2 - (γ / D) * ‖R_h v‖ ^ 2 := by
    have hnn : 0 ≤ ‖R_h v - θ • G_h v‖ ^ 2 := sq_nonneg _
    have hmul : θ * ‖G_h v - R_h v‖ ^ 2 ≥
        θ * ((γ / (D + γ)) * ‖G_h v‖ ^ 2 - (γ / D) * ‖R_h v‖ ^ 2) := by
      have hcoef : θ * ((γ / (D + γ)) * ‖G_h v‖ ^ 2 - (γ / D) * ‖R_h v‖ ^ 2) =
          θ * (1 - θ) * ‖G_h v‖ ^ 2 - (1 - θ) * ‖R_h v‖ ^ 2 := by
        rw [h1mθ]; dsimp [θ]; field_simp [hD_pos.ne', hDG_pos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hθ_pos
  have hR_le : (γ / D) * ‖R_h v‖ ^ 2 ≤ (γ / 2) * jump v v := by
    calc (γ / D) * ‖R_h v‖ ^ 2 ≤ (γ / D) * (C_lift * jump v v) :=
          mul_le_mul_of_nonneg_left (hlift v) (div_pos hγ hD_pos).le
      _ = ((γ / D) * C_lift) * jump v v := (mul_assoc _ _ _).symm
      _ ≤ (γ / 2) * jump v v := by
          refine mul_le_mul_of_nonneg_right ?_ (hjump_nn v)
          have hCD : C_lift / D ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hD_pos (by norm_num)]; dsimp [D]; linarith
          calc (γ / D) * C_lift = γ * (C_lift / D) := by ring
            _ ≤ γ * (1 / 2) := mul_le_mul_of_nonneg_left hCD hγ.le
            _ = γ / 2 := by ring
  have hj_le : (γ / (D + γ)) * jump v v ≤ (γ / 2) * jump v v :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hγ.le (by norm_num) (by dsimp [D]; linarith)) (hjump_nn v)
  linarith

end LDG

section HDG

variable {W_loc M_h : Type*} [NormedAddCommGroup W_loc] [InnerProductSpace ℝ W_loc]
  [CompleteSpace W_loc] [SeminormedAddCommGroup M_h] [NormedSpace ℝ M_h]

/-- **HDG Homogeneous Local Solver Lifting** `M_h →L[ℝ] W_loc` mapping a skeletal face trace `λ`
to the unique local volume state `u_λ` solving `a_loc u_λ w = c_loc λ w` (`∀ w ∈ W_loc`). -/
def hdgLocalLift {a_loc : W_loc →L[ℝ] W_loc →L[ℝ] ℝ} (ha_loc : IsCoercive a_loc)
    (c_loc : M_h →L[ℝ] W_loc →L[ℝ] ℝ) : M_h →L[ℝ] W_loc :=
  ha_loc.solutionOfFunctional.comp c_loc

theorem hdgLocalLift_def {a_loc : W_loc →L[ℝ] W_loc →L[ℝ] ℝ} (ha_loc : IsCoercive a_loc)
    (c_loc : M_h →L[ℝ] W_loc →L[ℝ] ℝ) :
    hdgLocalLift ha_loc c_loc = ha_loc.solutionOfFunctional.comp c_loc := by rfl

@[simp, grind =] theorem apply_hdgLocalLift {a_loc : W_loc →L[ℝ] W_loc →L[ℝ] ℝ}
    (ha_loc : IsCoercive a_loc) (c_loc : M_h →L[ℝ] W_loc →L[ℝ] ℝ) (lam : M_h) (w : W_loc) :
    a_loc (hdgLocalLift ha_loc c_loc lam) w = c_loc lam w :=
  ha_loc.apply_solutionOfFunctional_eq (c_loc lam) w

/-- **HDG Single-Trace Condensed Bilinear Form** on `M_h`:
`a_HDG(λ, μ) = a_loc(U_λ, U_μ) + s_trace(λ, μ)` where `U_λ = hdgLocalLift ha_loc c_loc λ`. -/
def hdgTraceForm {a_loc : W_loc →L[ℝ] W_loc →L[ℝ] ℝ} (ha_loc : IsCoercive a_loc)
    (c_loc : M_h →L[ℝ] W_loc →L[ℝ] ℝ) (s_trace : M_h →L[ℝ] M_h →L[ℝ] ℝ) :
    M_h →L[ℝ] M_h →L[ℝ] ℝ :=
  a_loc.bilinearComp (hdgLocalLift ha_loc c_loc) (hdgLocalLift ha_loc c_loc) + s_trace

theorem hdgTraceForm_def {a_loc : W_loc →L[ℝ] W_loc →L[ℝ] ℝ} (ha_loc : IsCoercive a_loc)
    (c_loc : M_h →L[ℝ] W_loc →L[ℝ] ℝ) (s_trace : M_h →L[ℝ] M_h →L[ℝ] ℝ) :
    hdgTraceForm ha_loc c_loc s_trace =
      a_loc.bilinearComp (hdgLocalLift ha_loc c_loc) (hdgLocalLift ha_loc c_loc) +
        s_trace := by rfl

@[simp, grind =] theorem hdgTraceForm_apply {a_loc : W_loc →L[ℝ] W_loc →L[ℝ] ℝ}
    (ha_loc : IsCoercive a_loc) (c_loc : M_h →L[ℝ] W_loc →L[ℝ] ℝ)
    (s_trace : M_h →L[ℝ] M_h →L[ℝ] ℝ) (lam mu : M_h) :
    hdgTraceForm ha_loc c_loc s_trace lam mu =
      a_loc (hdgLocalLift ha_loc c_loc lam) (hdgLocalLift ha_loc c_loc mu) +
        s_trace lam mu := by rfl

/-- Symmetry of `hdgTraceForm` when `a_loc` and `s_trace` are symmetric. -/
theorem hdgTraceForm_symm {a_loc : W_loc →L[ℝ] W_loc →L[ℝ] ℝ} (ha_loc : IsCoercive a_loc)
    (ha_sym : ∀ u w, a_loc u w = a_loc w u) (c_loc : M_h →L[ℝ] W_loc →L[ℝ] ℝ)
    {s_trace : M_h →L[ℝ] M_h →L[ℝ] ℝ} (hs_sym : ∀ lam mu, s_trace lam mu = s_trace mu lam)
    (lam mu : M_h) :
    hdgTraceForm ha_loc c_loc s_trace lam mu = hdgTraceForm ha_loc c_loc s_trace mu lam := by
  simp only [hdgTraceForm_apply, ha_sym (hdgLocalLift ha_loc c_loc lam), hs_sym lam mu]

/-- **HDG Coupled-to-Condensed Single-Trace Characterization** (Cockburn–Gopalakrishnan–Lazarov
2009, Theorem 2.1): `(u_h, λ_h) ∈ W_loc × M_h` solves the global hybridized HDG system if and
only if `u_h = u_f + U_{λ_h}` locally and `λ_h` solves the condensed single-trace equation on
`M_h`. -/
theorem hdg_coupled_iff_condensed {a_loc : W_loc →L[ℝ] W_loc →L[ℝ] ℝ} (ha_loc : IsCoercive a_loc)
    (ha_sym : ∀ u w, a_loc u w = a_loc w u)
    (c_loc : M_h →L[ℝ] W_loc →L[ℝ] ℝ) (s_trace : M_h →L[ℝ] M_h →L[ℝ] ℝ)
    (f_loc : StrongDual ℝ W_loc) (g_trace : M_h → ℝ) (u_h : W_loc) (lam_h : M_h) :
    ((∀ w : W_loc, a_loc u_h w - c_loc lam_h w = f_loc w) ∧
      (∀ mu : M_h, c_loc mu u_h + s_trace lam_h mu = g_trace mu)) ↔
    (u_h = ha_loc.solutionOfFunctional f_loc + hdgLocalLift ha_loc c_loc lam_h ∧
      ∀ mu : M_h, hdgTraceForm ha_loc c_loc s_trace lam_h mu =
        g_trace mu - c_loc mu (ha_loc.solutionOfFunctional f_loc)) := by
  set u_f := ha_loc.solutionOfFunctional f_loc
  set u_l := hdgLocalLift ha_loc c_loc lam_h
  have hc_eq (mu : M_h) : c_loc mu u_l = a_loc u_l (hdgLocalLift ha_loc c_loc mu) := by
    rw [ha_sym u_l, apply_hdgLocalLift]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hu, hcond⟩ ↦ ?_⟩
  · have hu : u_h = u_f + u_l := by
      have hsol := ha_loc.eq_solutionOfFunctional (ℓ := f_loc + c_loc lam_h) (u := u_h) fun w ↦ by
        have hw := h1 w; change a_loc u_h w = f_loc w + c_loc lam_h w; linarith
      rwa [map_add ha_loc.solutionOfFunctional f_loc (c_loc lam_h)] at hsol
    refine ⟨hu, fun mu ↦ ?_⟩
    have hm := h2 mu; rw [hu, map_add, hc_eq mu] at hm
    rw [hdgTraceForm_apply]; linarith
  · refine ⟨fun w ↦ ?_, fun mu ↦ ?_⟩
    · rw [hu, map_add, add_apply,
        ha_loc.apply_solutionOfFunctional_eq f_loc w, apply_hdgLocalLift]; ring
    · have hm := hcond mu; rw [hdgTraceForm_apply, ← hc_eq mu] at hm
      rw [hu, map_add]; linarith

end HDG

end IPDGLDGHDG

/-! ### 3. Virtual Element Method (VEM) Consistency, Stability, and Strang Convergence -/

section VirtualElementMethod

section VEMLocal

variable {V_K P_K : Type*} [SeminormedAddCommGroup V_K] [NormedSpace ℝ V_K]
  [SeminormedAddCommGroup P_K] [NormedSpace ℝ P_K]

/-- **Local Virtual Element Bilinear Form** (Beirão da Veiga et al. 2013):
`a_{h, K}(u, v) = a_K(ι_K(proj_K u), ι_K(proj_K v)) + S_K(u - ι_K(proj_K u), v - ι_K(proj_K v))`. -/
def vemLocalForm (a_K S_K : V_K →L[ℝ] V_K →L[ℝ] ℝ) (ι_K : P_K →L[ℝ] V_K)
    (proj_K : V_K →L[ℝ] P_K) : V_K →L[ℝ] V_K →L[ℝ] ℝ :=
  a_K.bilinearComp (ι_K.comp proj_K) (ι_K.comp proj_K) +
    S_K.bilinearComp (ContinuousLinearMap.id ℝ V_K - ι_K.comp proj_K)
      (ContinuousLinearMap.id ℝ V_K - ι_K.comp proj_K)

theorem vemLocalForm_def (a_K S_K : V_K →L[ℝ] V_K →L[ℝ] ℝ) (ι_K : P_K →L[ℝ] V_K)
    (proj_K : V_K →L[ℝ] P_K) :
    vemLocalForm a_K S_K ι_K proj_K =
      a_K.bilinearComp (ι_K.comp proj_K) (ι_K.comp proj_K) +
        S_K.bilinearComp (ContinuousLinearMap.id ℝ V_K - ι_K.comp proj_K)
          (ContinuousLinearMap.id ℝ V_K - ι_K.comp proj_K) := by rfl

@[simp, grind =] theorem vemLocalForm_apply (a_K S_K : V_K →L[ℝ] V_K →L[ℝ] ℝ)
    (ι_K : P_K →L[ℝ] V_K) (proj_K : V_K →L[ℝ] P_K) (u v : V_K) :
    vemLocalForm a_K S_K ι_K proj_K u v =
      a_K (ι_K (proj_K u)) (ι_K (proj_K v)) +
        S_K (u - ι_K (proj_K u)) (v - ι_K (proj_K v)) := by rfl

/-- Symmetry of `vemLocalForm` when `a_K` and `S_K` are symmetric. -/
theorem vemLocalForm_symm {a_K S_K : V_K →L[ℝ] V_K →L[ℝ] ℝ} (ha : ∀ u v, a_K u v = a_K v u)
    (hS : ∀ u v, S_K u v = S_K v u) (ι_K : P_K →L[ℝ] V_K) (proj_K : V_K →L[ℝ] P_K) (u v : V_K) :
    vemLocalForm a_K S_K ι_K proj_K u v = vemLocalForm a_K S_K ι_K proj_K v u := by
  simp only [vemLocalForm_apply, ha (ι_K (proj_K u)), hS (u - ι_K (proj_K u))]

/-- **VEM Polynomial `k`-Consistency**: when `proj_K ∘ ι_K = id` and `proj_K` is `a_K`-elliptic
orthogonal (`a_K (ι_K p) (v - ι_K (proj_K v)) = 0`), `vemLocalForm (ι_K p) v = a_K (ι_K p) v` for
every polynomial `p : P_K` and virtual function `v : V_K`. -/
theorem vemLocalForm_poly_consistent (a_K S_K : V_K →L[ℝ] V_K →L[ℝ] ℝ)
    (ι_K : P_K →L[ℝ] V_K) (proj_K : V_K →L[ℝ] P_K)
    (hrepro : ∀ p : P_K, proj_K (ι_K p) = p)
    (horth : ∀ (p : P_K) (v : V_K), a_K (ι_K p) (v - ι_K (proj_K v)) = 0) (p : P_K) (v : V_K) :
    vemLocalForm a_K S_K ι_K proj_K (ι_K p) v = a_K (ι_K p) v := by
  rw [vemLocalForm_apply, hrepro p, sub_self, map_zero, zero_apply, add_zero]
  have ho := horth p v; rw [map_sub] at ho; linarith

/-- Pythagorean decomposition of `a_K(v, v)` for symmetric `a_K` and `a_K`-elliptic projector
`proj_K`. -/
theorem vemLocalForm_pythagorean_eq {a_K : V_K →L[ℝ] V_K →L[ℝ] ℝ}
    (ha_sym : ∀ u v, a_K u v = a_K v u) (ι_K : P_K →L[ℝ] V_K) (proj_K : V_K →L[ℝ] P_K)
    (horth : ∀ (p : P_K) (v : V_K), a_K (ι_K p) (v - ι_K (proj_K v)) = 0) (v : V_K) :
    a_K v v =
      a_K (ι_K (proj_K v)) (ι_K (proj_K v)) + a_K (v - ι_K (proj_K v)) (v - ι_K (proj_K v)) := by
  have hsplit : v = ι_K (proj_K v) + (v - ι_K (proj_K v)) := by abel
  conv_lhs => rw [hsplit]
  simp only [map_add, add_apply]
  have h1 := horth (proj_K v) v
  have h2 : a_K (v - ι_K (proj_K v)) (ι_K (proj_K v)) = 0 := by rw [ha_sym, h1]
  linarith

/-- **VEM Two-Sided Kernel Stability Equivalence**: if `S_K` scales like `a_K` on `ker proj_K` with
constants `0 < α_low ≤ α_high`, then `min 1 α_low * a_K(v, v) ≤ a_{h, K}(v, v) ≤ max 1 α_high *
a_K(v, v)` for every `v ∈ V_K`. -/
theorem vemLocalForm_stability_bounds {a_K S_K : V_K →L[ℝ] V_K →L[ℝ] ℝ}
    (ha_sym : ∀ u v, a_K u v = a_K v u) (ha_nn : ∀ w, 0 ≤ a_K w w)
    (ι_K : P_K →L[ℝ] V_K) (proj_K : V_K →L[ℝ] P_K)
    (horth : ∀ (p : P_K) (v : V_K), a_K (ι_K p) (v - ι_K (proj_K v)) = 0) {α_low α_high : ℝ}
    (hS_low : ∀ v : V_K, α_low * a_K (v - ι_K (proj_K v)) (v - ι_K (proj_K v)) ≤
      S_K (v - ι_K (proj_K v)) (v - ι_K (proj_K v)))
    (hS_high : ∀ v : V_K, S_K (v - ι_K (proj_K v)) (v - ι_K (proj_K v)) ≤
      α_high * a_K (v - ι_K (proj_K v)) (v - ι_K (proj_K v))) (v : V_K) :
    min 1 α_low * a_K v v ≤ vemLocalForm a_K S_K ι_K proj_K v v ∧
      vemLocalForm a_K S_K ι_K proj_K v v ≤ max 1 α_high * a_K v v := by
  have hpyth := vemLocalForm_pythagorean_eq ha_sym ι_K proj_K horth v
  have h1_nn := ha_nn (ι_K (proj_K v)); have h2_nn := ha_nn (v - ι_K (proj_K v))
  rw [vemLocalForm_apply, hpyth, mul_add, mul_add]
  exact ⟨add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left 1 α_low) h1_nn).trans (by linarith))
      ((mul_le_mul_of_nonneg_right (min_le_right 1 α_low) h2_nn).trans (hS_low v)),
    add_le_add
      ((by linarith :
          a_K (ι_K (proj_K v)) (ι_K (proj_K v)) ≤ 1 * a_K (ι_K (proj_K v)) (ι_K (proj_K v))).trans
        (mul_le_mul_of_nonneg_right (le_max_left 1 α_high) h1_nn))
      ((hS_high v).trans (mul_le_mul_of_nonneg_right (le_max_right 1 α_high) h2_nn))⟩

end VEMLocal

/-- **Global Virtual Element Strang Convergence Theorem** (Beirão da Veiga et al. 2013, Theorem
3.1): combining elementwise `k`-consistency with global coercivity `α_c > 0` bounds the global
VEM error `‖u - u_h‖` by virtual interpolation error `‖u - u_I‖`, broken cellwise polynomial
approximation error `brokenNorm e_π`, and discrete right-hand-side load oscillation `δ_f`. -/
theorem vem_global_strang_error_le {K V : Type*} [Fintype K] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {V_h : Submodule ℝ V}
    (a_K a_hK : K → V →L[ℝ] V →L[ℝ] ℝ) (f f_h : V →L[ℝ] ℝ)
    {u u_h u_I : V} (u_π : K → V) {α_c M_K M_h δ_f : ℝ}
    (hu_h : u_h ∈ V_h) (hu_I : u_I ∈ V_h)
    (hα_c : 0 < α_c) (hM_K : 0 ≤ M_K) (hM_h : 0 ≤ M_h) (hδ_f : 0 ≤ δ_f)
    (hexact : ∀ w ∈ V_h, (∑ κ : K, a_K κ u w) = f w)
    (hdisc : ∀ w ∈ V_h, (∑ κ : K, a_hK κ u_h w) = f_h w)
    (hcoer : ∀ w ∈ V_h, α_c * ‖w‖ ^ 2 ≤ ∑ κ : K, a_hK κ w w)
    (hcons : ∀ (κ : K), ∀ w ∈ V_h, a_hK κ (u_π κ) w = a_K κ (u_π κ) w)
    (sem_K : K → V → ℝ)
    (hbdd_K : ∀ κ x y, |a_K κ x y| ≤ M_K * sem_K κ x * sem_K κ y)
    (hbdd_h : ∀ κ x y, |a_hK κ x y| ≤ M_h * sem_K κ x * sem_K κ y)
    (hbroken_le : ∀ w : V, HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ w) ≤ ‖w‖)
    (hload : ∀ w ∈ V_h, |f_h w - f w| ≤ δ_f * ‖w‖) :
    ‖u - u_h‖ ≤ (1 + M_h / α_c) * ‖u - u_I‖ +
      ((M_K + M_h) / α_c) * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) +
      δ_f / α_c := by
  set d_h : V := u_h - u_I
  have hd_mem : d_h ∈ V_h := V_h.sub_mem hu_h hu_I
  by_cases hd0 : d_h = 0
  · rw [sub_eq_zero.mp hd0]
    have h1 : 0 ≤ (M_h / α_c) * ‖u - u_I‖ := by positivity
    have h2 : 0 ≤ ((M_K + M_h) / α_c) *
        HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) :=
      mul_nonneg (by positivity) (HybridHighOrder.brokenNorm_nonneg _)
    have h3 : 0 ≤ δ_f / α_c := by positivity
    linarith
  · have hd_pos : 0 < ‖d_h‖ := norm_pos_iff.mpr hd0
    have hident : (∑ κ : K, a_hK κ d_h d_h) = (f_h d_h - f d_h) +
        (∑ κ : K, a_K κ (u - u_π κ) d_h) + (∑ κ : K, a_hK κ (u_π κ - u_I) d_h) := by
      have h1 := hexact d_h hd_mem; have h2 := hdisc d_h hd_mem
      have hc : ∑ κ : K, a_hK κ (u_π κ) d_h = ∑ κ : K, a_K κ (u_π κ) d_h :=
        Finset.sum_congr rfl fun κ _ ↦ hcons κ d_h hd_mem
      have hlhs : ∑ κ : K, a_hK κ d_h d_h =
          (∑ κ : K, a_hK κ u_h d_h) - (∑ κ : K, a_hK κ (u_π κ) d_h) +
            ∑ κ : K, a_hK κ (u_π κ - u_I) d_h := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        simp only [d_h, map_sub, sub_apply]; ring
      have hrhs : ∑ κ : K, a_K κ (u - u_π κ) d_h =
          (∑ κ : K, a_K κ u d_h) - ∑ κ : K, a_K κ (u_π κ) d_h := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun κ _ ↦ by simp only [map_sub, sub_apply]
      linarith
    have hcs_sum : ∀ g : K → ℝ, (∑ κ : K, g κ * sem_K κ d_h) ≤
        HybridHighOrder.brokenNorm g * ‖d_h‖ := fun g ↦
      (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ g (fun κ ↦ sem_K κ d_h)).trans
        (by simpa only [HybridHighOrder.brokenNorm_def, HybridHighOrder.brokenNormSq_def] using
          mul_le_mul_of_nonneg_left (hbroken_le d_h) (Real.sqrt_nonneg _))
    have hsum1 : ∑ κ : K, a_K κ (u - u_π κ) d_h ≤
        M_K * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) * ‖d_h‖ := by
      calc ∑ κ : K, a_K κ (u - u_π κ) d_h
          ≤ ∑ κ : K, |a_K κ (u - u_π κ) d_h| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ κ : K, M_K * (sem_K κ (u - u_π κ) * sem_K κ d_h) :=
            Finset.sum_le_sum fun κ _ ↦ by linarith [hbdd_K κ (u - u_π κ) d_h]
        _ = M_K * ∑ κ : K, sem_K κ (u - u_π κ) * sem_K κ d_h := (Finset.mul_sum _ _ _).symm
        _ ≤ M_K * (HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) * ‖d_h‖) :=
            mul_le_mul_of_nonneg_left (hcs_sum _) hM_K
        _ = M_K * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) * ‖d_h‖ := by ring
    have hsum2 : ∑ κ : K, a_hK κ (u_π κ - u_I) d_h ≤
        M_h * (HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) + ‖u - u_I‖) * ‖d_h‖ := by
      have hsplit_sum : ∑ κ : K, a_hK κ (u_π κ - u_I) d_h =
          (∑ κ : K, a_hK κ (u - u_I) d_h) - ∑ κ : K, a_hK κ (u - u_π κ) d_h := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        have hsub : u_π κ - u_I = (u - u_I) - (u - u_π κ) := by abel
        rw [hsub]; simp only [map_sub, sub_apply]
      have hb_uI : ∑ κ : K, a_hK κ (u - u_I) d_h ≤ M_h * ‖u - u_I‖ * ‖d_h‖ := by
        calc ∑ κ : K, a_hK κ (u - u_I) d_h
            ≤ ∑ κ : K, |a_hK κ (u - u_I) d_h| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ ≤ ∑ κ : K, M_h * (sem_K κ (u - u_I) * sem_K κ d_h) :=
              Finset.sum_le_sum fun κ _ ↦ by linarith [hbdd_h κ (u - u_I) d_h]
          _ = M_h * ∑ κ : K, sem_K κ (u - u_I) * sem_K κ d_h := (Finset.mul_sum _ _ _).symm
          _ ≤ M_h * (HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_I)) * ‖d_h‖) :=
              mul_le_mul_of_nonneg_left (hcs_sum _) hM_h
          _ ≤ M_h * (‖u - u_I‖ * ‖d_h‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbroken_le (u - u_I)) hd_pos.le) hM_h
          _ = M_h * ‖u - u_I‖ * ‖d_h‖ := by ring
      have hb_uπ : -∑ κ : K, a_hK κ (u - u_π κ) d_h ≤
          M_h * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) * ‖d_h‖ := by
        calc -∑ κ : K, a_hK κ (u - u_π κ) d_h
            = ∑ κ : K, -a_hK κ (u - u_π κ) d_h := (Finset.sum_neg_distrib _).symm
          _ ≤ ∑ κ : K, |a_hK κ (u - u_π κ) d_h| := Finset.sum_le_sum fun _ _ ↦ neg_le_abs _
          _ ≤ ∑ κ : K, M_h * (sem_K κ (u - u_π κ) * sem_K κ d_h) :=
              Finset.sum_le_sum fun κ _ ↦ by linarith [hbdd_h κ (u - u_π κ) d_h]
          _ = M_h * ∑ κ : K, sem_K κ (u - u_π κ) * sem_K κ d_h := (Finset.mul_sum _ _ _).symm
          _ ≤ M_h * (HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) * ‖d_h‖) :=
              mul_le_mul_of_nonneg_left (hcs_sum _) hM_h
          _ = M_h * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) * ‖d_h‖ := by ring
      linarith
    have hf_bd : f_h d_h - f d_h ≤ δ_f * ‖d_h‖ := (le_abs_self _).trans (hload d_h hd_mem)
    have hmul : (α_c * ‖d_h‖) * ‖d_h‖ ≤
        (M_h * ‖u - u_I‖ +
          (M_K + M_h) * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) + δ_f) *
          ‖d_h‖ := by
      calc (α_c * ‖d_h‖) * ‖d_h‖ = α_c * ‖d_h‖ ^ 2 := by ring
        _ ≤ ∑ κ : K, a_hK κ d_h d_h := hcoer d_h hd_mem
        _ ≤ (M_h * ‖u - u_I‖ +
              (M_K + M_h) * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) + δ_f) *
              ‖d_h‖ := by linarith
    have hd_le : ‖d_h‖ ≤ (M_h / α_c) * ‖u - u_I‖ +
        ((M_K + M_h) / α_c) * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) +
        δ_f / α_c := by
      have h2 := (le_inv_mul_iff₀ hα_c).mpr (le_of_mul_le_mul_right hmul hd_pos)
      linarith [show α_c⁻¹ * (M_h * ‖u - u_I‖ +
          (M_K + M_h) * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) + δ_f) =
        (M_h / α_c) * ‖u - u_I‖ +
          ((M_K + M_h) / α_c) * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) +
          δ_f / α_c by ring]
    calc ‖u - u_h‖ = ‖(u - u_I) - d_h‖ := by congr 1; simp [d_h]
      _ ≤ ‖u - u_I‖ + ‖d_h‖ := norm_sub_le _ _
      _ ≤ (1 + M_h / α_c) * ‖u - u_I‖ +
            ((M_K + M_h) / α_c) * HybridHighOrder.brokenNorm (fun κ ↦ sem_K κ (u - u_π κ)) +
            δ_f / α_c := by linarith

end VirtualElementMethod

/-! ### 4. Prager–Synge Equilibrated-Flux (`H(div)`) and Scott–Zhang Residual A Posteriori Bounds -/

section EquilibratedAndResidualAPosteriori

section EquilibratedHDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Ω : TopologicalSpace.Opens E}

/-- Exact flux equilibration predicate `div σ_h = f` in `SobolevDiv.HDiv mu Ω` (`σ ≈ -∇u`) for a
source datum `f ∈ L²(Ω)` of `-Δu = f`. -/
def IsEquilibratedHDivFlux (f : Lp ℝ 2 (mu.restrict (Ω : Set E))) (σ_h : SobolevDiv.HDiv mu Ω) :
    Prop := SobolevDiv.HDiv.div σ_h = f

theorem isEquilibratedHDivFlux_def (f : Lp ℝ 2 (mu.restrict (Ω : Set E)))
    (σ_h : SobolevDiv.HDiv mu Ω) :
    IsEquilibratedHDivFlux f σ_h = (SobolevDiv.HDiv.div σ_h = f) := by rfl

@[simp, grind =] theorem isEquilibratedHDivFlux_iff
    {f : Lp ℝ 2 (mu.restrict (Ω : Set E))} {σ_h : SobolevDiv.HDiv mu Ω} :
    IsEquilibratedHDivFlux f σ_h ↔ SobolevDiv.HDiv.div σ_h = f := by rfl

/-- **Prager–Synge Hypercircle Identity** (Prager and Synge 1947; Braess and Schöberl 2008; Ern
and Vohralík 2015): let `u ∈ W^{1, 2}_0(Ω)` solve `⟪∇u, ∇w⟫_{L²(Ω)} = ⟪f, w⟫_{L²(Ω)}` (`∀ w`). For
EVERY `u_h ∈ W^{1, 2}_0(Ω)` and equilibrated `σ_h ∈ H(div; Ω)` (`div σ_h = f`),
`‖∇(u - u_h)‖²_{L²(Ω)} + ‖∇u + σ_h‖²_{L²(Ω)} = ‖∇u_h + σ_h‖²_{L²(Ω)}`. -/
theorem pragerSynge_hypercircle_eq {f : Lp ℝ 2 (mu.restrict (Ω : Set E))} {u : TauCeti.W1p0 mu Ω 2}
    (hu : ∀ w : TauCeti.W1p0 mu Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2),
        TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)⟫ = ⟪f, TauCeti.W1p0.valueL w⟫)
    (u_h : TauCeti.W1p0 mu Ω 2) {σ_h : SobolevDiv.HDiv mu Ω} (hσ : IsEquilibratedHDivFlux f σ_h) :
    ‖TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ ^ 2 +
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ ^ 2 =
    ‖TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ ^ 2 := by
  set w : TauCeti.W1p0 mu Ω 2 := u - u_h
  have horth : ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h,
      TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)⟫ = 0 := by
    have hgreen := SobolevDiv.HDiv.green_w1p0 σ_h w
    rw [isEquilibratedHDivFlux_iff.mp hσ] at hgreen; rw [inner_add_left, hu w]
    linear_combination hgreen
  have hgrad_sub : TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h =
      (TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h) -
        TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2) := by
    have hcoe : (w : TauCeti.W1p mu Ω 2) = (u : TauCeti.W1p mu Ω 2) - (u_h : TauCeti.W1p mu Ω 2) :=
      rfl
    rw [hcoe, TauCeti.W1p.gradient_sub]; abel
  rw [hgrad_sub, norm_sub_sq_real, horth]; ring

/-- **Constant-Free (`C = 1`) Equilibrated-Flux Guaranteed Upper Bound**: for any conforming
`u_h ∈ W^{1, 2}_0(Ω)` and equilibrated `σ_h ∈ H(div; Ω)`, `‖∇(u - u_h)‖ ≤ ‖∇u_h + σ_h‖`. -/
theorem equilibrated_flux_guaranteed_upper_bound
    {f : Lp ℝ 2 (mu.restrict (Ω : Set E))} {u : TauCeti.W1p0 mu Ω 2}
    (hu : ∀ w : TauCeti.W1p0 mu Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2),
        TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)⟫ = ⟪f, TauCeti.W1p0.valueL w⟫)
    (u_h : TauCeti.W1p0 mu Ω 2) {σ_h : SobolevDiv.HDiv mu Ω} (hσ : IsEquilibratedHDivFlux f σ_h) :
    ‖TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ ≤
      ‖TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ := by
  have h := pragerSynge_hypercircle_eq hu u_h hσ
  have hsq : ‖TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ ^ 2 := by
    linarith [sq_nonneg ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2) +
      SobolevDiv.HDiv.field σ_h‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Inexact-Equilibration Guaranteed Upper Bound with Residual Oscillation**: for ANY flux
`σ_h ∈ H(div; Ω)` (not necessarily exactly equilibrated) on a domain with Poincaré constant `C_P`
(`‖w‖_{L²(Ω)} ≤ C_P ‖∇w‖_{L²(Ω)}`),
`‖∇(u - u_h)‖_{L²(Ω)} ≤ ‖∇u_h + σ_h‖_{L²(Ω)} + C_P ‖f - div σ_h‖_{L²(Ω)}`. -/
theorem equilibrated_flux_error_le_add_osc
    {f : Lp ℝ 2 (mu.restrict (Ω : Set E))} {u : TauCeti.W1p0 mu Ω 2} {C_P : ℝ} (hCP : 0 ≤ C_P)
    (hpoinc : ∀ w : TauCeti.W1p0 mu Ω 2,
      ‖TauCeti.W1p0.valueL w‖ ≤ C_P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)‖)
    (hu : ∀ w : TauCeti.W1p0 mu Ω 2,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2),
        TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)⟫ = ⟪f, TauCeti.W1p0.valueL w⟫)
    (u_h : TauCeti.W1p0 mu Ω 2) (σ_h : SobolevDiv.HDiv mu Ω) :
    ‖TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ ≤
      ‖TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ +
        C_P * ‖f - SobolevDiv.HDiv.div σ_h‖ := by
  set w : TauCeti.W1p0 mu Ω 2 := u - u_h
  set gw := TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)
  by_cases hgw : gw = 0
  · rw [hgw, norm_zero]; positivity
  · have hpos : 0 < ‖gw‖ := norm_pos_iff.mpr hgw
    have hgreen := SobolevDiv.HDiv.green_w1p0 σ_h w
    have hcoe : gw = TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2) -
        TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) := TauCeti.W1p.gradient_sub _ _
    have hgrad_w : ⟪gw, gw⟫ =
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2), gw⟫ -
          ⟪TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2), gw⟫ := by
      rw [← inner_sub_left, ← hcoe]
    have hid : ‖gw‖ ^ 2 =
        -⟪TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h, gw⟫ +
          ⟪f - SobolevDiv.HDiv.div σ_h, TauCeti.W1p0.valueL w⟫ := by
      rw [← real_inner_self_eq_norm_sq, hgrad_w, inner_add_left, inner_sub_left, hu w]
      linear_combination hgreen
    have h1 : -⟪TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h, gw⟫ ≤
        ‖TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ * ‖gw‖ := by
      rw [← inner_neg_left]
      simpa only [norm_neg] using real_inner_le_norm
        (-(TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h)) gw
    have h2 : ⟪f - SobolevDiv.HDiv.div σ_h, TauCeti.W1p0.valueL w⟫ ≤
        C_P * ‖f - SobolevDiv.HDiv.div σ_h‖ * ‖gw‖ :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hpoinc w) (norm_nonneg _)).trans_eq (by ring))
    have hmul : ‖gw‖ * ‖gw‖ ≤
        (‖TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ +
          C_P * ‖f - SobolevDiv.HDiv.div σ_h‖) * ‖gw‖ := by
      rw [← sq]; linarith
    exact le_of_mul_le_mul_right hmul hpos

private lemma hypercircle_zero_source {u_h : TauCeti.W1p0 mu Ω 2} {σ_h : SobolevDiv.HDiv mu Ω}
    (hσ : IsEquilibratedHDivFlux (0 : Lp ℝ 2 (mu.restrict (Ω : Set E))) σ_h) :
    ‖TauCeti.W1p.gradient ((-u_h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ ^ 2 +
      ‖SobolevDiv.HDiv.field σ_h‖ ^ 2 =
    ‖TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ ^ 2 := by
  have h00 := TauCeti.W1p.gradient_sub (0 : TauCeti.W1p mu Ω 2) 0
  rw [sub_self, sub_self] at h00
  have hg0 : TauCeti.W1p.gradient ((0 : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) = 0 := by
    rw [Submodule.coe_zero]; exact h00
  have hu0 : ∀ w : TauCeti.W1p0 mu Ω 2,
      ⟪TauCeti.W1p.gradient ((0 : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2),
        TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)⟫ =
      ⟪(0 : Lp ℝ 2 (mu.restrict (Ω : Set E))), TauCeti.W1p0.valueL w⟫ := fun _ ↦ by
    rw [hg0, inner_zero_left, inner_zero_left]
  have hps := pragerSynge_hypercircle_eq hu0 u_h hσ
  rw [zero_sub, hg0, zero_add] at hps; exact hps

/-- **Global Efficiency of the Equilibrated-Flux Estimator**: triangle-inequality lower bound
`‖∇u_h + σ_h‖_{L²(Ω)} ≤ ‖∇(u - u_h)‖_{L²(Ω)} + ‖∇u + σ_h‖_{L²(Ω)}`. -/
theorem equilibrated_flux_efficiency_le (u u_h : TauCeti.W1p0 mu Ω 2)
    (σ_h : SobolevDiv.HDiv mu Ω) :
    ‖TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ ≤
      ‖TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ +
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h‖ := by
  have hcoe : TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) =
      TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2) -
        TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) := TauCeti.W1p.gradient_sub _ _
  have hsplit : TauCeti.W1p.gradient (u_h : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h =
      (TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2) + SobolevDiv.HDiv.field σ_h) -
        TauCeti.W1p.gradient ((u - u_h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) := by
    rw [hcoe]; abel
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by rw [add_comm])

end EquilibratedHDiv

/-- **Clément / Scott–Zhang Residual A Posteriori Reliability Theorem** (Verfürth 2013): for a
variational problem `B u v = ℓ v` satisfying `B.SatisfiesInfSupWith β`, Galerkin orthogonality on
`V_h`, and a quasi-interpolant `I_h : V → V` (`I_h v ∈ V_h`) whose scaled element/face
interpolation error is bounded by `C_SZ * ‖v‖`, the error `‖u - u_h‖` is bounded by
`(C_SZ / β) * √(∑_K η_K² + ∑_F η_F²)`. -/
theorem scottZhang_residual_error_le {K F U V : Type*} [Fintype K] [Fintype F]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : U →L[ℝ] V →L[ℝ] ℝ} {ℓ : StrongDual ℝ V} {V_h : Submodule ℝ V}
    {u u_h : U} {β C_SZ : ℝ}
    (hβ : B.SatisfiesInfSupWith β) (hC_SZ : 0 ≤ C_SZ)
    (hexact : ∀ v : V, B u v = ℓ v)
    (horth : ∀ v_h ∈ V_h, B.weakResidual ℓ u_h v_h = 0)
    (I_h : V → V) (hI_mem : ∀ v : V, I_h v ∈ V_h)
    (η_K : K → ℝ) (η_F : F → ℝ) (w_K : K → V → ℝ) (w_F : F → V → ℝ)
    (hres : ∀ v : V, |B.weakResidual ℓ u_h (v - I_h v)| ≤
      (∑ κ : K, η_K κ * w_K κ v) + ∑ f : F, η_F f * w_F f v)
    (hinterp : ∀ v : V,
      (∑ κ : K, (w_K κ v) ^ 2) + (∑ f : F, (w_F f v) ^ 2) ≤ C_SZ ^ 2 * ‖v‖ ^ 2) :
    ‖u - u_h‖ ≤ (C_SZ / β) * Real.sqrt ((∑ κ : K, (η_K κ) ^ 2) + ∑ f : F, (η_F f) ^ 2) := by
  set E_res := Real.sqrt ((∑ κ : K, (η_K κ) ^ 2) + ∑ f : F, (η_F f) ^ 2)
  have hBu_le : ‖B (u - u_h)‖ ≤ C_SZ * E_res := by
    refine (B (u - u_h)).opNorm_le_bound (mul_nonneg hC_SZ (Real.sqrt_nonneg _)) fun v ↦ ?_
    have heq1 : B (u - u_h) v = B.weakResidual ℓ u_h v :=
      (B.weakResidual_eq_sub_of_exact ℓ (hexact v)).symm
    have heq2 : B.weakResidual ℓ u_h v = B.weakResidual ℓ u_h (v - I_h v) :=
      B.weakResidual_sub_of_galerkin_orth ℓ V_h horth v (hI_mem v)
    set AK := ∑ κ : K, (η_K κ) ^ 2
    set AF := ∑ f : F, (η_F f) ^ 2
    set XK := ∑ κ : K, (w_K κ v) ^ 2
    set XF := ∑ f : F, (w_F f v) ^ 2
    have hAK : 0 ≤ AK := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hAF : 0 ≤ AF := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hXK : 0 ≤ XK := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hXF : 0 ≤ XF := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ η_K (fun κ ↦ w_K κ v)
    have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ η_F (fun f ↦ w_F f v)
    have h2d_sq : (Real.sqrt AK * Real.sqrt XK + Real.sqrt AF * Real.sqrt XF) ^ 2 ≤
        (AK + AF) * (XK + XF) := by
      have hdiff : (AK + AF) * (XK + XF) -
          (Real.sqrt AK * Real.sqrt XK + Real.sqrt AF * Real.sqrt XF) ^ 2 =
          (Real.sqrt AK * Real.sqrt XF - Real.sqrt AF * Real.sqrt XK) ^ 2 := by
        rw [add_sq, sub_sq, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hAK, Real.sq_sqrt hAF, Real.sq_sqrt hXK, Real.sq_sqrt hXF]
        ring
      linarith [sq_nonneg (Real.sqrt AK * Real.sqrt XF - Real.sqrt AF * Real.sqrt XK)]
    have hrhs_sq : (Real.sqrt AK * Real.sqrt XK + Real.sqrt AF * Real.sqrt XF) ^ 2 ≤
        (C_SZ * E_res * ‖v‖) ^ 2 := by
      calc (Real.sqrt AK * Real.sqrt XK + Real.sqrt AF * Real.sqrt XF) ^ 2
          ≤ (AK + AF) * (XK + XF) := h2d_sq
        _ ≤ (AK + AF) * (C_SZ ^ 2 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hinterp v) (add_nonneg hAK hAF)
        _ = (C_SZ * E_res * ‖v‖) ^ 2 := by
            have hE : E_res ^ 2 = AK + AF := Real.sq_sqrt (add_nonneg hAK hAF)
            linear_combination C_SZ ^ 2 * ‖v‖ ^ 2 * hE.symm
    have hrhs_le : Real.sqrt AK * Real.sqrt XK + Real.sqrt AF * Real.sqrt XF ≤
        C_SZ * E_res * ‖v‖ :=
      le_of_sq_le_sq hrhs_sq
        (mul_nonneg (mul_nonneg hC_SZ (Real.sqrt_nonneg _)) (norm_nonneg v))
    rw [Real.norm_eq_abs, heq1, heq2]
    exact (hres v).trans ((add_le_add hcs1 hcs2).trans hrhs_le)
  have hdiv := (le_inv_mul_iff₀ hβ.pos).mpr ((hβ.mul_norm_le (u - u_h)).trans hBu_le)
  exact hdiv.trans_eq (by ring)

/-- Concrete non-degenerate 2D `H(div)` Prager–Synge hypercircle example on the planar unit square
`SobolevDiv.planarUnitSquareOpens`: a nonzero divergence-free constant flux field `σ_h` satisfies
`IsEquilibratedHDivFlux 0 σ_h` with strictly positive hypercircle energy. -/
theorem planarUnitSquare_equilibrated_hypercircle_example :
    ∃ σ_h : SobolevDiv.HDiv volume SobolevDiv.planarUnitSquareOpens,
      IsEquilibratedHDivFlux 0 σ_h ∧
      0 < ‖SobolevDiv.HDiv.field σ_h‖ ∧
      ∀ u_h : TauCeti.W1p0 volume SobolevDiv.planarUnitSquareOpens 2,
        ‖TauCeti.W1p.gradient ((-u_h : TauCeti.W1p0 volume SobolevDiv.planarUnitSquareOpens 2) :
            TauCeti.W1p volume SobolevDiv.planarUnitSquareOpens 2)‖ ^ 2 +
          ‖SobolevDiv.HDiv.field σ_h‖ ^ 2 =
        ‖TauCeti.W1p.gradient (u_h : TauCeti.W1p volume SobolevDiv.planarUnitSquareOpens 2) +
            SobolevDiv.HDiv.field σ_h‖ ^ 2 := by
  have hbox_eq : SobolevDiv.planarUnitSquareOpens = openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
    ext x; simp [SobolevDiv.mem_planarUnitSquareOpens_iff, mem_openBox_iff]
  have hfin : volume (SobolevDiv.planarUnitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
    rw [hbox_eq]; exact lt_top_iff_ne_top.mpr (volume_openBox_ne_top 0 1)
  have : IsFiniteMeasure
      (volume.restrict (SobolevDiv.planarUnitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa using hfin⟩
  have hne : (SobolevDiv.planarUnitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    rw [hbox_eq]; exact nonempty_openBox fun _ ↦ zero_lt_one
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hv₀ : v₀ ≠ 0 := by
    intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [v₀] at this
  let σ_h : SobolevDiv.HDiv volume SobolevDiv.planarUnitSquareOpens :=
    SobolevDiv.HDiv.const (mu := volume) (Ω := SobolevDiv.planarUnitSquareOpens) v₀
  have hσ_eq : IsEquilibratedHDivFlux 0 σ_h := by
    rw [isEquilibratedHDivFlux_iff]; exact SobolevDiv.HDiv.div_const v₀
  exact ⟨σ_h, hσ_eq, SobolevDiv.HDiv.norm_field_const_pos hne hv₀,
    fun _ ↦ hypercircle_zero_source hσ_eq⟩

end EquilibratedAndResidualAPosteriori

end PaperLib.FiniteElement
