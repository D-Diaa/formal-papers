module

public import PaperLib.Dynamics.Teichmuller.Cylinder.Uniqueness
public import PaperLib.Dynamics.Teichmuller.TraceField

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FlatConeCharts
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive

/-!
# Parabolic Stabilizers and Commensurable Cylinder Moduli

Pure-proof under standard Lean axioms that any periodic direction on a marked translation surface
`α` stabilized up to
parallelism by a parabolic element `B ∈ translationVeechGroup α` (`IsParabolicSL2 B`) is a
parabolic direction (`Dynamics.IsParabolicDirection α θ`), and hence that complete periodicity
together with parabolic stabilizers in every cylinder direction implies complete parabolicity
(`Dynamics.IsCompletelyParabolic α`).

1. **Finiteness of closed-cylinder boundary fibers**: using local holomorphic primitives of
   `α.complexOneForm` (`TauCeti.exists_contMDiff_isPrimitiveOn`), every boundary curve
   `s ↦ C.toFun (s, t₀)` (`t₀ ∈ {0, C.height}`) is locally injective and therefore has finite
   fibers on the compact interval `[0, C.circumference]`.
2. **Unipotent square shear in cylinder-adapted coordinates**: for any parabolic `B ∈ SL(2, ℝ)`
   fixing `θ` up to `IsParallelAngle`, the square `B² = I + M` (`M ≠ 0`, `M² = 0`) fixes
   `e^{iθ}` and shears `i e^{iθ}` by a nonzero real multiple `τ • e^{iθ}`.
3. **Boundary-orbit pigeonhole and modulus commensurability**: iterating an affine diffeomorphism
   realizing `B²` to the order `k ≥ 1` of its permutation action on the finite cylinder
   decomposition `(D_j)` in direction `θ` yields a common nonzero shear `k * τ` fixing each open
   cylinder `D_j` and every marked boundary cone point `p₀`, forcing `(k * τ) * (D_j).modulus ∈ ℚ`
   for all `j` and hence pairwise rational ratios `(D_i).modulus / (D_j).modulus ∈ ℚ`.

## Main declarations

- `Dynamics.isParabolicDirection_of_isPeriodicDirection_of_parabolic_stabilizer`: a periodic
  direction stabilized by a parabolic element of `translationVeechGroup α` is parabolic.
- `Dynamics.isCompletelyParabolic_of_isCompletelyPeriodic_of_parabolic_stabilizers`: complete
  periodicity plus parabolic stabilizers in all cylinder directions implies `IsCompletelyParabolic`.
- `Dynamics.exists_parabolic_stabilizer_gaussianTorus_zero`: concrete `[Nontrivial]` witness
  exhibiting `Dynamics.sl2ShearUpper` as a parabolic stabilizer of the horizontal periodic
  direction `0` on `Dynamics.gaussianTorusTranslationStructure`.
-/

@[expose] public section

noncomputable section

open Bundle Filter IsManifold MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

section ParabolicTwist

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

private lemma exists_sign_exp_eq_of_isParallelAngle {θ₁ θ₂ : ℝ} (h : IsParallelAngle θ₁ θ₂) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Complex.exp ((θ₁ : ℂ) * Complex.I) = (ε : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
  obtain ⟨k, hk⟩ := h
  have hθ₁ : (θ₁ : ℂ) = (θ₂ : ℂ) + (k : ℂ) * Real.pi := by
    exact_mod_cast show θ₁ = θ₂ + k * Real.pi by linarith
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) =
      ((-1 : ℝ) ^ k : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    rw [hθ₁, add_mul, Complex.exp_add, mul_comm (Complex.exp ((θ₂ : ℂ) * _))]
    congr 1; rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]; push_cast; rfl
  rcases Int.even_or_odd k with hk_even | hk_odd
  · exact ⟨1, Or.inl rfl, by simpa [hk_even.neg_one_zpow] using hexp⟩
  · exact ⟨-1, Or.inr rfl, by simpa [hk_odd.neg_one_zpow] using hexp⟩

private lemma finite_boundary_fiber {α : TranslationStructure S₀ p₀ κ}
    (C : FlatCylinder α) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = C.height) (y : S₀) :
    {s ∈ Set.Icc 0 C.circumference | C.toFun (s, t₀) = y}.Finite := by
  let F := {s ∈ Set.Icc 0 C.circumference | C.toFun (s, t₀) = y}
  have ht₀_Icc : t₀ ∈ Set.Icc 0 C.height := by
    rcases ht₀ with rfl | rfl <;> exact ⟨by linarith [C.height_pos], by linarith [C.height_pos]⟩
  have hF_comp : IsCompact F := by
    have hcont : ContinuousOn (fun s ↦ C.toFun (s, t₀)) (Set.Icc 0 C.circumference) :=
      C.continuousOn_closed.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨trivial, ht₀_Icc⟩
    have hcl : IsClosed (Set.Icc 0 C.circumference ∩ (fun s ↦ C.toFun (s, t₀)) ⁻¹' {y}) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact isCompact_Icc.of_isClosed_subset hcl fun _ hx ↦ hx.1
  let φ := holomorphicRealOneForm α.complexOneForm
  have hφ_sm := (isSmoothForm_holomorphicRealOneForm α.complexOneForm
    α.complexOneForm_holomorphic).of_le (m := 1) (by simp)
  have hφ_cl := mextDeriv_holomorphicRealOneForm α.complexOneForm α.complexOneForm_holomorphic
  let ψ : ℝ × ℝ → ComplexSurface α := toComplexSurface α ∘ C.toFun
  have hψ_cont : ContinuousOn ψ (Set.univ ×ˢ Set.Icc 0 C.height) :=
    (toComplexSurface α).continuous.comp_continuousOn C.continuousOn_closed
  have hiso : ∀ s₀ ∈ F, ∃ δ > 0, F ∩ Metric.ball s₀ δ ⊆ {s₀} := fun s₀ hs₀ ↦ by
    obtain ⟨g, hg_cd, U, hxU, hgU⟩ :=
      TauCeti.exists_contMDiff_isPrimitiveOn (r := 1) le_rfl hφ_sm hφ_cl (ψ (s₀, t₀))
    have hnhds : ψ ⁻¹' U ∈ 𝓝[Set.univ ×ˢ Set.Icc 0 C.height] (s₀, t₀) :=
      (hψ_cont (s₀, t₀) ⟨trivial, ht₀_Icc⟩).preimage_mem_nhdsWithin (hgU.isOpen.mem_nhds hxU)
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    let δ := min δ₀ (C.height / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos C.height_pos)
    refine ⟨δ, hδ, fun s₁ ⟨hs₁F, hs₁_ball⟩ ↦ ?_⟩
    have hmemU : ∀ s ∈ Metric.ball s₀ δ, ∀ t ∈ Set.Icc 0 C.height,
        |t - t₀| < δ → ψ (s, t) ∈ U := fun s hs t ht htd ↦
      hball₀ ⟨by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _))
          (lt_of_lt_of_le htd (min_le_left _ _)), trivial, ht⟩
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) C.height) :=
      isOpen_univ.prod isOpen_Ioo
    have hg_diff_interior : ∀ t ∈ Set.Ioo 0 C.height, |t - t₀| < δ →
        g (ψ (s₁, t)) - g (ψ (s₀, t)) =
          (s₁ - s₀) • Complex.exp ((C.angle : ℂ) * Complex.I) := fun t ht htd ↦ by
      have hderiv : ∀ r ∈ Metric.ball s₀ δ,
          HasDerivAt (fun x ↦ g (ψ (x, t))) (Complex.exp ((C.angle : ℂ) * Complex.I)) r :=
        fun r hr ↦ by
          have hrU : ψ (r, t) ∈ U := hmemU r hr t ⟨ht.1.le, ht.2.le⟩ htd
          have hσ_hd : HasFDerivAt (fun x : ℝ ↦ (x, t))
              ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
                (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) r :=
            (hasDerivAt_id r).hasFDerivAt.prodMk (hasDerivAt_const r t).hasFDerivAt
          have hσ_md := hσ_hd.hasMFDerivAt.mdifferentiableAt
          have hC_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) C.toFun (r, t) :=
            ((C.contMDiffOn (r, t) ⟨trivial, ht⟩).mdifferentiableWithinAt
              one_ne_zero).mdifferentiableAt (hopen.mem_nhds ⟨trivial, ht⟩)
          have hto_md := ((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero)
            (C.toFun (r, t))
          have hg_md := (hgU.mdifferentiableOn (ψ (r, t)) hrU).mdifferentiableAt
            (hgU.isOpen.mem_nhds hrU)
          have hf_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun x ↦ ψ (x, t)) r :=
            hto_md.comp r (hC_md.comp r hσ_md)
          refine (hg_md.comp r hf_md).differentiableAt.hasDerivAt.congr_deriv ?_
          rw [show deriv (g ∘ fun x ↦ ψ (x, t)) r = mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ)
                (g ∘ fun x ↦ ψ (x, t)) r ((NormedSpace.fromTangentSpace r).symm 1) by
              rw [mfderiv_eq_fderiv]; exact (fderiv_apply_one_eq_deriv).symm,
            mfderiv_comp_apply r hg_md hf_md]
          have hprim := congrArg (fun A ↦ A ![mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun x ↦ ψ (x, t)) r
              ((NormedSpace.fromTangentSpace r).symm 1)]) (hgU.mextDeriv_eq (ψ (r, t)) hrU)
          simp only [TauCeti.mextDeriv_ofFunction,
            ContinuousAlternatingMap.ofSubsingleton_apply_apply, mvfderiv_apply_eq_mfderiv_apply,
            Matrix.cons_val_zero] at hprim
          change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (ψ (r, t)) _ = φ (ψ (r, t)) ![_] at hprim
          rw [hprim, holomorphicRealOneForm_apply]
          have hf_chain : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun x ↦ ψ (x, t)) r
              ((NormedSpace.fromTangentSpace r).symm 1) =
              mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (C.toFun (r, t))
                (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) C.toFun (r, t)
                  ((NormedSpace.fromTangentSpace (r, t)).symm (1, 0))) := by
            rw [show (fun x ↦ ψ (x, t)) = (toComplexSurface α) ∘ (C.toFun ∘ fun x ↦ (x, t))
                from rfl, mfderiv_comp_apply r hto_md (hC_md.comp r hσ_md),
              mfderiv_comp_apply r hC_md hσ_md]
            congr 2; rw [mfderiv_eq_fderiv, hσ_hd.fderiv]; simp [NormedSpace.fromTangentSpace]
          rw [hf_chain, Matrix.cons_val_zero]
          change holomorphicRealCovector α.complexOneForm
            (toComplexSurface α (C.toFun (r, t))) _ = _
          rw [← complexCovector_eq_holomorphicRealCovector α, C.covector_eq r t ht (1, 0)]
          simp
      let z0 := Complex.exp ((C.angle : ℂ) * Complex.I)
      have hzero : ∀ r ∈ Metric.ball s₀ δ,
          HasDerivAt (fun x ↦ g (ψ (x, t)) - (x - s₀) • z0) 0 r := fun r hr ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ (x - s₀) • z0) z0 r := by
          have := ((hasDerivAt_id r).sub_const s₀).smul_const z0; rwa [one_smul] at this
        have := (hderiv r hr).sub hlin; rwa [sub_self] at this
      have hconst := (convex_ball s₀ δ).is_const_of_fderivWithin_eq_zero
        (f := fun x ↦ g (ψ (x, t)) - (x - s₀) • z0)
        (fun r hr ↦ (hzero r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hr, (hzero r hr).hasFDerivAt.fderiv]
          ext; simp) hs₁_ball (Metric.mem_ball_self hδ)
      simp only [sub_self, zero_smul, sub_zero] at hconst
      exact sub_eq_iff_eq_add.mpr (by rw [← hconst]; abel)
    let tn : ℕ → ℝ := fun n ↦
      if t₀ = 0 then δ / ((n : ℝ) + 2) else C.height - δ / ((n : ℝ) + 2)
    have hδ_div : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htn_lim : Tendsto tn atTop (𝓝 t₀) := by
      rcases ht₀ with rfl | rfl
      · simpa [tn] using hδ_div
      · simpa [tn, C.height_pos.ne'] using (tendsto_const_nhds (x := C.height)).sub hδ_div
    have htn_in : ∀ n : ℕ, tn n ∈ Set.Ioo 0 C.height ∧ |tn n - t₀| < δ := fun n ↦ by
      have hd_pos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ (by positivity)
      have hd_lt : δ / ((n : ℝ) + 2) < δ :=
        div_lt_self hδ (by linarith : (1 : ℝ) < (n : ℝ) + 2)
      have hδ_le : δ ≤ C.height / 2 := min_le_right _ _
      rcases ht₀ with rfl | rfl
      · simp only [↓reduceIte, tn, sub_zero, abs_of_pos hd_pos]
        exact ⟨⟨hd_pos, by linarith⟩, hd_lt⟩
      · simp only [C.height_pos.ne', ↓reduceIte, tn]
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [show C.height - δ / ((n : ℝ) + 2) - C.height = -(δ / ((n : ℝ) + 2)) by ring,
          abs_neg, abs_of_pos hd_pos]
        exact hd_lt
    have hcont_at : ∀ s ∈ Metric.ball s₀ δ,
        Tendsto (fun n ↦ g (ψ (s, tn n))) atTop (𝓝 (g (ψ (s, t₀)))) := fun s _ ↦ by
      have hg_ca : ContinuousAt g (ψ (s, t₀)) := hg_cd.continuous.continuousAt
      have hψ_seq : Tendsto (fun n ↦ ψ (s, tn n)) atTop (𝓝 (ψ (s, t₀))) :=
        (hψ_cont (s, t₀) ⟨trivial, ht₀_Icc⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
          ⟨(tendsto_const_nhds (x := s)).prodMk_nhds htn_lim,
            Filter.Eventually.of_forall fun n ↦ ⟨trivial, (htn_in n).1.1.le, (htn_in n).1.2.le⟩⟩
      exact hg_ca.tendsto.comp hψ_seq
    have hlim_sub := (hcont_at s₁ hs₁_ball).sub (hcont_at s₀ (Metric.mem_ball_self hδ))
    have heq_t₀ : g (ψ (s₁, t₀)) - g (ψ (s₀, t₀)) =
        (s₁ - s₀) • Complex.exp ((C.angle : ℂ) * Complex.I) :=
      tendsto_nhds_unique hlim_sub <| tendsto_const_nhds.congr fun n ↦
        (hg_diff_interior (tn n) (htn_in n).1 (htn_in n).2).symm
    have hψ_eq : ψ (s₁, t₀) = ψ (s₀, t₀) := by
      change toComplexSurface α (C.toFun (s₁, t₀)) = toComplexSurface α (C.toFun (s₀, t₀))
      rw [hs₁F.2, hs₀.2]
    rw [hψ_eq, sub_self] at heq_t₀
    have hs_zero := (smul_eq_zero.mp heq_t₀.symm).resolve_right (Complex.exp_ne_zero _)
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hs_zero)
  choose δ hδ_pos hδ_sub using fun s : F ↦ hiso s.1 s.2
  obtain ⟨G, hcover⟩ := hF_comp.elim_finite_subcover (fun s : F ↦ Metric.ball s.1 (δ s))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩
  refine ((G.finite_toSet.biUnion fun s _ ↦ Set.finite_singleton s.1)).subset fun x hx ↦ ?_
  have hxU := hcover hx
  simp only [Set.mem_iUnion, exists_prop] at hxU
  obtain ⟨s, hsG, hxs⟩ := hxU
  exact Set.mem_biUnion hsG (hδ_sub s ⟨hx, hxs⟩)

private lemma exists_unipotent_square_shear {B : SL(2, ℝ)}
    (hB : IsParabolicSL2 B) {θ : ℝ}
    (hB_fix : IsParallelAngle (linearDeformAngle B.1 θ) θ) :
    ∃ τ : ℝ, τ ≠ 0 ∧ ∀ (k : ℕ) {φ : ℝ}, IsParallelAngle φ θ →
      matRealCLM ((B ^ 2) ^ k).1 (Complex.exp ((φ : ℂ) * Complex.I)) =
        Complex.exp ((φ : ℂ) * Complex.I) ∧
      matRealCLM ((B ^ 2) ^ k).1 (Complex.exp ((φ : ℂ) * Complex.I) * Complex.I) =
        ((k : ℝ) * τ) • Complex.exp ((φ : ℂ) * Complex.I) +
          Complex.exp ((φ : ℂ) * Complex.I) * Complex.I := by
  obtain ⟨hB_ne_one, hB_ne_neg_one, hB_abs⟩ := isParabolicSL2_iff B |>.mp hB
  have hB_tr : Matrix.trace B.1 = 2 ∨ Matrix.trace B.1 = -2 := eq_or_eq_neg_of_abs_eq hB_abs
  let ε_tr : ℝ := if Matrix.trace B.1 = 2 then 1 else -1
  have htr_eq : Matrix.trace B.1 = 2 * ε_tr := by rcases hB_tr with h | h <;> simp [ε_tr, h]
  have hε_sq : ε_tr * ε_tr = 1 := by by_cases h : Matrix.trace B.1 = 2 <;> simp [ε_tr, h]
  let N : Matrix (Fin 2) (Fin 2) ℝ := B.1 - ε_tr • 1
  have hB_eq : B.1 = ε_tr • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by simp [N]
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    have h1 : B.1 = ε_tr • 1 := sub_eq_zero.mp h0
    by_cases htr2 : Matrix.trace B.1 = 2
    · simp only [ε_tr, htr2, ↓reduceIte, one_smul] at h1; exact hB_ne_one (Subtype.ext h1)
    · simp only [ε_tr, htr2, ↓reduceIte, neg_one_smul] at h1; exact hB_ne_neg_one (Subtype.ext h1)
  have hN_sq : N * N = 0 := by
    have hdet1 : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
      have h := B.2; rwa [Matrix.det_fin_two] at h
    have htr2 : B.1 0 0 + B.1 1 1 = 2 * ε_tr := by
      have h := htr_eq; rwa [Matrix.trace_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, mul_zero, sub_zero, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, Matrix.zero_apply]
    · linear_combination -hdet1 + B.1 0 0 * htr2 + hε_sq
    · linear_combination B.1 0 1 * htr2
    · linear_combination B.1 1 0 * htr2
    · linear_combination -hdet1 + B.1 1 1 * htr2 + hε_sq
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 * ε_tr) • N
  have hM_ne : M ≠ 0 := smul_ne_zero (mul_ne_zero two_ne_zero
    (by by_cases h : Matrix.trace B.1 = 2 <;> simp [ε_tr, h])) hN_ne
  have hM_sq : M * M = 0 := by
    dsimp only [M]; rw [Matrix.smul_mul, Matrix.mul_smul, hN_sq, smul_zero, smul_zero]
  have hB2_eq : (B ^ 2).1 = 1 + M := by
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, hB_eq]; ext i j
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hN_sq, add_zero, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * hε_sq
  have hpow : ∀ k : ℕ, ((B ^ 2) ^ k).1 = 1 + (k : ℝ) • M := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hB2_eq, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, hM_sq, smul_zero,
        add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨ε_ang, _, hexp_ang⟩ := exists_sign_exp_eq_of_isParallelAngle hB_fix
  have hBu_col : ∃ c : ℝ, matRealCLM B.1 u = c • u := by
    set w := matRealCLM B.1 u
    let c₀ : ℝ := ‖w‖ * ε_ang
    refine ⟨c₀, ?_⟩
    have hnorm := (Complex.norm_mul_exp_arg_mul_I w).symm
    change w = (‖w‖ : ℂ) * Complex.exp ((linearDeformAngle B.1 θ : ℂ) * Complex.I) at hnorm
    rw [hexp_ang] at hnorm
    rw [hnorm, Complex.real_smul, show (c₀ : ℂ) = (‖w‖ : ℂ) * (ε_ang : ℂ) by simp [c₀],
      mul_assoc]
  obtain ⟨c, hBu⟩ := hBu_col
  have hmat_lin : ∀ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (z : ℂ),
      matRealCLM (P + Q) z = matRealCLM P z + matRealCLM Q z ∧
      matRealCLM (r • P) z = r • matRealCLM P z := fun P Q r z ↦
    ⟨by apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im] <;> ring,
     by apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im] <;> ring⟩
  have hNu : matRealCLM N u = (c - ε_tr) • u := by
    have h1 : matRealCLM B.1 u = ε_tr • u + matRealCLM N u := by
      rw [hB_eq, (hmat_lin (ε_tr • 1) N 1 u).1, (hmat_lin 1 0 ε_tr u).2]
      have hid : matRealCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) u = u := by
        apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im]
      rw [hid]
    rw [hBu] at h1; rw [sub_smul]; exact eq_sub_iff_add_eq'.mpr h1.symm
  have hN2u : ((c - ε_tr) * (c - ε_tr)) • u = 0 := by
    have hmul : ∀ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ),
        matRealCLM (P * Q) z = matRealCLM P (matRealCLM Q z) := fun P Q z ↦ by
      apply Complex.ext <;>
        simp [matRealCLM_re, matRealCLM_im, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have h0 : matRealCLM (N * N) u = 0 := by
      rw [hN_sq]; apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im]
    rw [hmul, hNu, map_smul, hNu, smul_smul] at h0; exact h0
  have hc_eq : c = ε_tr := by
    have hsq0 := (smul_eq_zero.mp hN2u).resolve_right hu_ne; nlinarith
  have hNu0 : matRealCLM N u = 0 := by rw [hNu, hc_eq, sub_self, zero_smul]
  have hMu0 : matRealCLM M u = 0 := by
    dsimp only [M]; rw [(hmat_lin N 0 (2 * ε_tr) u).2, hNu0, smul_zero]
  set w₀ := matRealCLM M (u * Complex.I) with hw₀_def
  have hnorm_u : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  have hu_basis : ∀ z : ℂ,
      z = (starRingEnd ℂ u * z).re • u + (starRingEnd ℂ u * z).im • (u * Complex.I) := fun z ↦ by
    set a : ℝ := (starRingEnd ℂ u * z).re
    set b : ℝ := (starRingEnd ℂ u * z).im
    have hre_im : starRingEnd ℂ u * z = (a : ℂ) + (b : ℂ) * Complex.I :=
      (Complex.re_add_im (starRingEnd ℂ u * z)).symm
    calc z = 1 * z := (one_mul z).symm
      _ = (u * starRingEnd ℂ u) * z := by rw [hnorm_u]
      _ = u * (starRingEnd ℂ u * z) := mul_assoc _ _ _
      _ = u * ((a : ℂ) + (b : ℂ) * Complex.I) := by rw [hre_im]
      _ = a • u + b • (u * Complex.I) := by rw [Complex.real_smul, Complex.real_smul]; ring
  have hw₀_ne : w₀ ≠ 0 := fun hw0 ↦ hM_ne <| by
    have hlin : ∀ z : ℂ, matRealCLM M z = 0 := fun z ↦ by
      rw [hu_basis z, map_add, map_smul, map_smul, hMu0, ← hw₀_def, hw0,
        smul_zero, smul_zero, add_zero]
    ext i j; have h1 := hlin 1; have hI := hlin Complex.I
    fin_cases i <;> fin_cases j
    · simpa [matRealCLM_re] using congrArg Complex.re h1
    · simpa [matRealCLM_re] using congrArg Complex.re hI
    · simpa [matRealCLM_im] using congrArg Complex.im h1
    · simpa [matRealCLM_im] using congrArg Complex.im hI
  have hMw₀ : matRealCLM M w₀ = 0 := by
    have hmul : matRealCLM (M * M) (u * Complex.I) = matRealCLM M w₀ := by
      apply Complex.ext <;>
        simp [w₀, matRealCLM_re, matRealCLM_im, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [← hmul, hM_sq]; apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im]
  let τ := (starRingEnd ℂ u * w₀).re
  have hw₀_eq : w₀ = τ • u := by
    let β := (starRingEnd ℂ u * w₀).im
    have hw_decomp : w₀ = τ • u + β • (u * Complex.I) := hu_basis w₀
    have hβw : β • w₀ = 0 := by
      have := congrArg (matRealCLM M) hw_decomp
      rw [hMw₀, map_add, map_smul, map_smul, hMu0, ← hw₀_def, smul_zero, zero_add] at this
      exact this.symm
    rw [hw_decomp, (smul_eq_zero.mp hβw).resolve_right hw₀_ne, zero_smul, add_zero]
  have hτ_ne : τ ≠ 0 := fun h0 ↦ hw₀_ne (by rw [hw₀_eq, h0, zero_smul])
  refine ⟨τ, hτ_ne, fun k φ hφ ↦ ?_⟩
  obtain ⟨ε_φ, _, hexp_φ⟩ := exists_sign_exp_eq_of_isParallelAngle hφ
  have hexp_smul : Complex.exp ((φ : ℂ) * Complex.I) = ε_φ • u := by
    rw [hexp_φ, Complex.real_smul]
  have hexpI_smul : Complex.exp ((φ : ℂ) * Complex.I) * Complex.I = ε_φ • (u * Complex.I) := by
    rw [hexp_φ, Complex.real_smul]; ring
  have hlin_pow : ∀ z : ℂ, matRealCLM ((B ^ 2) ^ k).1 z = z + (k : ℝ) • matRealCLM M z := fun z ↦ by
    rw [hpow k]; apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im, smul_eq_mul] <;> ring
  refine ⟨by rw [hlin_pow, hexp_smul, map_smul, hMu0, smul_zero, smul_zero, add_zero], ?_⟩
  rw [hlin_pow, hexpI_smul, map_smul, ← hw₀_def, hw₀_eq, hexp_smul,
    smul_comm (k : ℝ) ε_φ, ← mul_smul (k : ℝ) τ, smul_comm ((k : ℝ) * τ) ε_φ]
  abel

private lemma exists_shift_eqOn_closed_of_same_angle_image
    {α : TranslationStructure S₀ p₀ κ} {C C' : FlatCylinder α}
    (hexp : Complex.exp ((C'.angle : ℂ) * Complex.I) = Complex.exp ((C.angle : ℂ) * Complex.I))
    (himg : C'.image = C.image) (hh : C'.height = C.height) :
    ∃ s_shift : ℝ, ∀ s : ℝ, ∀ t ∈ Set.Icc 0 C.height,
      C'.toFun (s, t) = C.toFun (s + s_shift, t) := by
  have ht_mid : C.height / 2 ∈ Set.Ioo 0 C'.height := by
    rw [hh]; exact ⟨half_pos C.height_pos, half_lt_self C.height_pos⟩
  have hmem : C'.toFun (0, C.height / 2) ∈ C.image := by
    rw [← himg]; exact FlatCylinder.mem_image_iff.mpr ⟨0, C.height / 2, ht_mid, rfl⟩
  obtain ⟨s₂, t₂, ht₂, heq₀⟩ := FlatCylinder.mem_image_iff.mp hmem
  obtain ⟨ht₁_Ioo, hclos⟩ := FlatCylinder.eqOn_closed_of_isParallelAngle_inter
    (s₁ := 0) (s₂ := s₂) (Or.inl rfl) (by simpa using hexp) ht_mid ht₂ heq₀.symm
  dsimp only at ht₁_Ioo hclos
  simp only [↓reduceIte, one_mul, sub_zero] at ht₁_Ioo hclos
  have ht₂_eq : C.height / 2 = t₂ := by
    rcases lt_trichotomy (C.height / 2) t₂ with hlt | heq | hgt
    · obtain ⟨u₀, hu₀⟩ := C'.boundary_bottom
      have heq_b := hclos (u₀, 0) ⟨trivial, max_le le_rfl (by linarith),
        le_min C'.height_pos.le (by linarith [ht₂.2, C.height_pos])⟩
      exact absurd (heq_b ▸ hu₀)
        (C.mapsTo_compl_range _ _ ⟨by linarith, by linarith [ht₂.2, C.height_pos]⟩)
    · exact heq
    · obtain ⟨u₀, hu₀⟩ := C.boundary_bottom
      have heq_b := hclos (u₀ - s₂, C.height / 2 - t₂) ⟨trivial, max_le (by linarith) le_rfl,
        le_min (by rw [hh]; linarith [ht₂.1, C.height_pos]) (by linarith [C.height_pos])⟩
      change C'.toFun (u₀ - s₂, C.height / 2 - t₂) =
        C.toFun (s₂ + (u₀ - s₂), t₂ + (C.height / 2 - t₂ - C.height / 2)) at heq_b
      rw [show s₂ + (u₀ - s₂) = u₀ by ring,
        show t₂ + (C.height / 2 - t₂ - C.height / 2) = 0 by ring] at heq_b
      exact absurd (heq_b.symm ▸ hu₀)
        (C'.mapsTo_compl_range _ _ ⟨by linarith, by rw [hh]; linarith [ht₂.1, C.height_pos]⟩)
  refine ⟨s₂, fun s t ht ↦ ?_⟩
  have hmem_Icc : t ∈ Set.Icc (max 0 (C.height / 2 - t₂))
      (min C'.height (C.height + C.height / 2 - t₂)) :=
    ⟨max_le ht.1 (by linarith [ht.1]), le_min (hh ▸ ht.2) (by linarith [ht.2])⟩
  have h := hclos (s, t) ⟨trivial, hmem_Icc⟩
  change C'.toFun (s, t) = C.toFun (s₂ + s, t₂ + (t - C.height / 2)) at h
  rw [show s₂ + s = s + s₂ by ring, show t₂ + (t - C.height / 2) = t by linarith] at h
  exact h

private lemma exists_rat_div_circumference_of_boundary_orbit
    {α : TranslationStructure S₀ p₀ κ} (C : FlatCylinder α)
    {f : S₀ → S₀} (hfp : ∀ j, f (p₀ j) = p₀ j)
    {t₀ Δ s₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = C.height) {j₀ : Fin m}
    (hj₀ : C.toFun (s₀, t₀) = p₀ j₀)
    (hstep : ∀ s : ℝ, f (C.toFun (s, t₀)) = C.toFun (s + Δ, t₀)) :
    ∃ q : ℚ, Δ / C.circumference = (q : ℝ) := by
  have ht₀_Icc : t₀ ∈ Set.Icc 0 C.height := by
    rcases ht₀ with rfl | rfl <;> exact ⟨by linarith [C.height_pos], by linarith [C.height_pos]⟩
  have horb : ∀ n : ℕ, C.toFun (s₀ + (n : ℝ) * Δ, t₀) = p₀ j₀ := fun n ↦ by
    induction n with
    | zero => simpa using hj₀
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one,
        show s₀ + ((k : ℝ) + 1) * Δ = (s₀ + (k : ℝ) * Δ) + Δ by ring, ← hstep, ih, hfp j₀]
  let F := {s ∈ Set.Icc 0 C.circumference | C.toFun (s, t₀) = p₀ j₀}
  have _ : Finite F := (finite_boundary_fiber C ht₀ (p₀ j₀)).to_subtype
  let red : ℕ → F := fun n ↦
    let kn : ℤ := ⌊(s₀ + (n : ℝ) * Δ) / C.circumference⌋
    let sn : ℝ := (s₀ + (n : ℝ) * Δ) - (kn : ℝ) * C.circumference
    ⟨sn, ⟨⟨by have := (le_div_iff₀ C.circumference_pos).mp
                (Int.floor_le ((s₀ + (n : ℝ) * Δ) / C.circumference)); linarith,
           by have := (div_lt_iff₀ C.circumference_pos).mp
                (Int.lt_floor_add_one ((s₀ + (n : ℝ) * Δ) / C.circumference))
              linarith⟩, by
      have hper := C.periodic_zsmul kn sn ht₀_Icc
      rw [show sn + (kn : ℝ) * C.circumference = s₀ + (n : ℝ) * Δ by dsimp [sn]; ring] at hper
      exact hper.symm.trans (horb n)⟩⟩
  obtain ⟨n₁, n₂, hne, heq_red⟩ := Finite.exists_ne_map_eq_of_infinite red
  have hval : (red n₁).1 = (red n₂).1 := congrArg Subtype.val heq_red
  let k₁ : ℤ := ⌊(s₀ + (n₁ : ℝ) * Δ) / C.circumference⌋
  let k₂ : ℤ := ⌊(s₀ + (n₂ : ℝ) * Δ) / C.circumference⌋
  have hdiff : ((n₁ : ℝ) - (n₂ : ℝ)) * Δ = ((k₁ - k₂ : ℤ) : ℝ) * C.circumference := by
    change (s₀ + (n₁ : ℝ) * Δ) - (k₁ : ℝ) * C.circumference =
      (s₀ + (n₂ : ℝ) * Δ) - (k₂ : ℝ) * C.circumference at hval
    push_cast; linarith
  have hndiff_ne : (n₁ : ℝ) - (n₂ : ℝ) ≠ 0 :=
    fun h0 ↦ hne (Nat.cast_injective (sub_eq_zero.mp h0))
  refine ⟨((k₁ - k₂ : ℤ) : ℚ) / ((n₁ : ℚ) - (n₂ : ℚ)), ?_⟩
  push_cast; field_simp [C.circumference_pos.ne', hndiff_ne]; linarith

private lemma exists_rat_mul_modulus_of_fixed_shear
    {α : TranslationStructure S₀ p₀ κ} (C : FlatCylinder α)
    {B : SL(2, ℝ)} {f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀}
    (hfp : ∀ j, f (p₀ j) = p₀ j)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = B.1.mulVec (α.realCovector x v))
    (hf_img : f '' C.image = C.image) {shear : ℝ}
    (hu_C : matRealCLM B.1 (Complex.exp ((C.angle : ℂ) * Complex.I)) =
      Complex.exp ((C.angle : ℂ) * Complex.I))
    (huI_C : matRealCLM B.1 (Complex.exp ((C.angle : ℂ) * Complex.I) * Complex.I) =
      shear • Complex.exp ((C.angle : ℂ) * Complex.I) +
        Complex.exp ((C.angle : ℂ) * Complex.I) * Complex.I) :
    ∃ q : ℚ, shear * C.modulus = (q : ℝ) := by
  have hB_det : 0 < B.1.det := by rw [B.2]; exact one_pos
  let C' := C.mapAffine hB_det f hfp hfω
  have hr_C : ‖matRealCLM B.1 (Complex.exp ((C.angle : ℂ) * Complex.I))‖ = 1 := by
    rw [hu_C, Complex.norm_exp_ofReal_mul_I]
  have hexp_C' : Complex.exp ((C'.angle : ℂ) * Complex.I) =
      Complex.exp ((C.angle : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I
      (matRealCLM B.1 (Complex.exp ((C.angle : ℂ) * Complex.I)))
    rw [hr_C, Complex.ofReal_one, one_mul] at h1
    exact h1.trans hu_C
  have ha_C : (Complex.exp (-(Complex.arg (matRealCLM B.1
        (Complex.exp ((C.angle : ℂ) * Complex.I))) : ℂ) * Complex.I) *
      matRealCLM B.1 (Complex.exp ((C.angle : ℂ) * Complex.I) * Complex.I)).re = shear := by
    have hexp_neg : Complex.exp (-(Complex.arg (matRealCLM B.1
          (Complex.exp ((C.angle : ℂ) * Complex.I))) : ℂ) * Complex.I) =
        Complex.exp (-(C.angle : ℂ) * Complex.I) := by
      change Complex.exp (-(C'.angle : ℂ) * Complex.I) = _
      rw [neg_mul, Complex.exp_neg, hexp_C', ← Complex.exp_neg, neg_mul]
    have hprod : Complex.exp (-(C.angle : ℂ) * Complex.I) *
        Complex.exp ((C.angle : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hexp_neg, huI_C, Complex.real_smul]
    have hsimp : Complex.exp (-(C.angle : ℂ) * Complex.I) *
        ((shear : ℂ) * Complex.exp ((C.angle : ℂ) * Complex.I) +
          Complex.exp ((C.angle : ℂ) * Complex.I) * Complex.I) =
        (shear : ℂ) + Complex.I := by
      linear_combination ((shear : ℂ) + Complex.I) * hprod
    rw [hsimp]; simp
  have hC'_toFun : ∀ s t : ℝ, C'.toFun (s, t) = f (C.toFun (s - shear * t, t)) := fun s t ↦ by
    have htf := C.mapAffine_toFun hB_det f hfp hfω s t
    dsimp only at htf
    rw [hr_C, B.2, ha_C] at htf
    simpa [C'] using htf
  have hC'_img : C'.image = C.image := by rw [FlatCylinder.mapAffine_image, hf_img]
  have hC'_h : C'.height = C.height := by
    rw [FlatCylinder.mapAffine_height, B.2, hr_C, div_one, one_mul]
  obtain ⟨s_shift, hshift⟩ := exists_shift_eqOn_closed_of_same_angle_image hexp_C' hC'_img hC'_h
  have hf_on : ∀ s : ℝ, ∀ t ∈ Set.Icc 0 C.height,
      f (C.toFun (s, t)) = C.toFun (s + s_shift + shear * t, t) := fun s t ht ↦ by
    have h1 := hshift (s + shear * t) t ht
    rw [hC'_toFun, show s + shear * t - shear * t = s by ring,
      show s + shear * t + s_shift = s + s_shift + shear * t by ring] at h1
    exact h1
  obtain ⟨s₀, j₀, hj₀⟩ := C.boundary_bottom
  obtain ⟨q₀, hq₀⟩ := exists_rat_div_circumference_of_boundary_orbit C hfp (Or.inl rfl) hj₀.symm
    fun s ↦ by simpa using hf_on s 0 ⟨le_rfl, C.height_pos.le⟩
  obtain ⟨s₁, j₁, hj₁⟩ := C.boundary_top
  obtain ⟨q₁, hq₁⟩ := exists_rat_div_circumference_of_boundary_orbit C hfp (Or.inr rfl) hj₁.symm
    fun s ↦ by simpa [add_assoc] using hf_on s C.height ⟨C.height_pos.le, le_rfl⟩
  refine ⟨q₁ - q₀, ?_⟩
  rw [FlatCylinder.modulus_eq_div, Rat.cast_sub, ← hq₁, ← hq₀]
  field_simp [C.circumference_pos.ne']; ring

/-- **Parabolic-stabilizer commensurability.** If `θ` is a periodic direction on `α` stabilized up
to parallelism by a parabolic element `B ∈ translationVeechGroup α` (`Dynamics.IsParabolicSL2 B`),
then the cylinder moduli in direction `θ` are pairwise rationally commensurable, so
`Dynamics.IsParabolicDirection α θ` holds. -/
theorem isParabolicDirection_of_isPeriodicDirection_of_parabolic_stabilizer
    [MeasurableSpace S₀] [BorelSpace S₀] [SecondCountableTopology S₀]
    {α : TranslationStructure S₀ p₀ κ} {θ : ℝ}
    (hper : IsPeriodicDirection α θ)
    {B : SL(2, ℝ)} (hB_veech : B ∈ translationVeechGroup α)
    (hB_par : IsParabolicSL2 B)
    (hB_fix : IsParallelAngle (linearDeformAngle B.1 θ) θ) :
    IsParabolicDirection α θ := by
  obtain ⟨n, D, hD⟩ := hper
  obtain ⟨τ, hτ_ne, hB_basis⟩ := exists_unipotent_square_shear hB_par hB_fix
  set B' : SL(2, ℝ) := B ^ 2 with hB'_def
  obtain ⟨f, hfp, hfω0⟩ :=
    (mem_translationVeechGroup_iff).mp ((translationVeechGroup α).pow_mem hB_veech 2)
  have hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = B'.1.mulVec (α.realCovector x v) :=
    fun x v ↦ by rw [hB'_def]; exact hfω0 x v
  have hB'_det : 0 < B'.1.det := by rw [B'.2]; exact one_pos
  have hpush_par : ∀ i : Fin n,
      IsParallelAngle ((D i).mapAffine hB'_det f hfp hfω).angle θ := fun i ↦ by
    have h1 := (hB_basis 1 (hD.2.1 i)).1
    simp only [pow_one] at h1
    rw [FlatCylinder.mapAffine_angle]
    change IsParallelAngle (Complex.arg (matRealCLM B'.1
      (Complex.exp (((D i).angle : ℂ) * Complex.I)))) θ
    rw [h1, isParallelAngle_iff_sin_sub_eq_zero, Real.sin_sub, Complex.sin_arg,
      Complex.cos_arg (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I, div_one, div_one,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← Real.sin_sub]
    exact isParallelAngle_iff_sin_sub_eq_zero.mp (hD.2.1 i)
  have hexists_perm : ∀ i : Fin n, ∃ j : Fin n, f '' (D i).image = (D j).image := fun i ↦ by
    obtain ⟨j, _, _, _, hj⟩ :=
      ((D i).mapAffine hB'_det f hfp hfω).exists_mem_isCylinderDecomposition hD (hpush_par i)
    rw [FlatCylinder.mapAffine_image] at hj; exact ⟨j, hj⟩
  choose σFun hσFun using hexists_perm
  have hσ_inj : Function.Injective σFun := fun i₁ i₂ heq ↦ by
    by_contra hne
    have himg_eq : f '' (D i₁).image = f '' (D i₂).image :=
      (hσFun i₁).trans (heq ▸ (hσFun i₂).symm)
    have hx_mem : (D i₁).toFun (0, (D i₁).height / 2) ∈ (D i₁).image :=
      FlatCylinder.mem_image_iff.mpr
        ⟨0, (D i₁).height / 2, ⟨half_pos (D i₁).height_pos, half_lt_self (D i₁).height_pos⟩, rfl⟩
    obtain ⟨y, hy, hfy⟩ : f ((D i₁).toFun (0, (D i₁).height / 2)) ∈ f '' (D i₂).image :=
      himg_eq ▸ ⟨_, hx_mem, rfl⟩
    exact Set.disjoint_left.mp (hD.2.2.1 hne) hx_mem (f.injective hfy ▸ hy)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  let k : ℕ := orderOf σ
  have hk_pos : 0 < k := orderOf_pos σ
  have hσk : σ ^ k = 1 := pow_orderOf_eq_one σ
  let fIter : ℕ → S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀ := fun r ↦
    Nat.rec (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1) (fun _ g ↦ g.trans f) r
  have hfIter_spec : ∀ r : ℕ, (∀ j, fIter r (p₀ j) = p₀ j) ∧
      (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        α.realCovector (fIter r x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fIter r) x v) =
          (B' ^ r).1.mulVec (α.realCovector x v)) ∧
      (∀ i : Fin n, fIter r '' (D i).image = (D ((σ ^ r) i)).image) := fun r ↦ by
    induction r with
    | zero =>
      refine ⟨fun _ ↦ rfl, fun x v ↦ ?_, fun i ↦ by simp [fIter]⟩
      change α.realCovector x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x v) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (α.realCovector x v)
      rw [mfderiv_id, ContinuousLinearMap.id_apply, Matrix.one_mulVec]
    | succ r ih =>
      obtain ⟨hfp_r, hfω_r, himg_r⟩ := ih
      refine ⟨fun j ↦ by change f (fIter r (p₀ j)) = p₀ j; rw [hfp_r j, hfp j],
        fun x v ↦ ?_, fun i ↦ ?_⟩
      · have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((fIter r).trans f) x v =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (fIter r x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fIter r) x v) := by
          change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((f : S₀ → S₀) ∘ fIter r) x v = _
          rw [f.mfderiv_diffeomorph_comp (by simp : (1 : WithTop ℕ∞) ≠ 0),
            ContinuousLinearMap.comp_apply]
        change α.realCovector (f (fIter r x))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((fIter r).trans f) x v) = _
        rw [hcomp, hfω, hfω_r, Matrix.mulVec_mulVec, pow_succ', Matrix.SpecialLinearGroup.coe_mul]
      · change ((f : S₀ → S₀) ∘ fIter r) '' (D i).image = _
        rw [Set.image_comp, himg_r i, hσFun ((σ ^ r) i), pow_succ', Equiv.Perm.mul_apply]; rfl
  obtain ⟨hfk_p, hfk_ω, hfk_img0⟩ := hfIter_spec k
  let shear : ℝ := (k : ℝ) * τ
  have hshear_ne : shear ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne') hτ_ne
  have hrat_mod : ∀ i : Fin n, ∃ q : ℚ, shear * (D i).modulus = (q : ℝ) := fun i ↦ by
    obtain ⟨hu_i, huI_i⟩ := hB_basis k (hD.2.1 i)
    exact exists_rat_mul_modulus_of_fixed_shear (D i) hfk_p hfk_ω
      (by simpa [hσk] using hfk_img0 i) hu_i huI_i
  choose qMod hqMod using hrat_mod
  refine ⟨n, D, hD, fun i j ↦ ⟨qMod i / qMod j, ?_⟩⟩
  rw [Rat.cast_div, ← hqMod i, ← hqMod j]
  field_simp [hshear_ne, (D j).modulus_pos.ne']

/-- **Complete parabolicity from complete periodicity and parabolic stabilizers.** If `α` is
completely periodic and every cylinder direction is fixed up to parallelism by a parabolic element
of `translationVeechGroup α`, then `α` is completely parabolic. -/
theorem isCompletelyParabolic_of_isCompletelyPeriodic_of_parabolic_stabilizers
    [MeasurableSpace S₀] [BorelSpace S₀] [SecondCountableTopology S₀]
    {α : TranslationStructure S₀ p₀ κ}
    (hper : IsCompletelyPeriodic α)
    (hstab : ∀ θ : ℝ, HasCylinderInDirection α θ →
      ∃ B ∈ translationVeechGroup α, IsParabolicSL2 B ∧
        IsParallelAngle (linearDeformAngle B.1 θ) θ) :
    IsCompletelyParabolic α := fun θ hθ ↦ by
  obtain ⟨B, hB_veech, hB_par, hB_fix⟩ := hstab θ hθ
  exact isParabolicDirection_of_isPeriodicDirection_of_parabolic_stabilizer
    (hper θ hθ) hB_veech hB_par hB_fix

/-- Concrete `[Nontrivial]` witness: `Dynamics.sl2ShearUpper` is a parabolic element of
`translationVeechGroup gaussianTorusTranslationStructure` fixing the horizontal periodic direction
`0`, witnessing the hypotheses of
`Dynamics.isParabolicDirection_of_isPeriodicDirection_of_parabolic_stabilizer`. -/
theorem exists_parabolic_stabilizer_gaussianTorus_zero :
    IsPeriodicDirection gaussianTorusTranslationStructure 0 ∧
    sl2ShearUpper ∈ translationVeechGroup gaussianTorusTranslationStructure ∧
    IsParabolicSL2 sl2ShearUpper ∧
    IsParallelAngle (linearDeformAngle sl2ShearUpper.1 0) 0 := by
  refine ⟨isPeriodicDirection_gaussianTorus_zero, ?_, isParabolicSL2_sl2ShearUpper, ?_⟩
  · rw [translationVeechGroup_gaussianTorusTranslationStructure]
    exact sl2ShearUpper_mem_specialLinearIntSubgroup
  · rw [linearDeformAngle_eq_arg]
    have h1 : matRealCLM sl2ShearUpper.1 (Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = 1 := by
      apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im, sl2ShearUpper_val_apply]
    rw [h1, Complex.arg_one]
    exact IsParallelAngle.refl 0

end ParabolicTwist

end Dynamics
end
