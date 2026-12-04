module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraPoincare
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleMultiLim

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Guerra RSB Variational Upper Bound for Mixed $p$-Spin Glass

Proves `eventually_pSpinFreeEnergy_le_parisiVariationalInf`: for any admissible `β` and `h`,
and any `ε > 0`, `∀ᶠ N in atTop, pSpinFreeEnergy P β g h < parisiVariationalInf β h + ε`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section GuerraNoPertBound

/-- Unperturbed Guerra interpolated expected log-partition at time `r ∈ [0, 1]` and
Pareto weight state `ωW : RuelleWeightState k B`. -/
noncomputable def guerraNoPertPhi {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ) (ωW : RuelleWeightState k B) (h r : ℝ) :
    ℝ :=
  ∫ g : GuerraIdx N M k B → ℝ,
    Real.log (∑ s : GuerraSpin N k B,
      Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h r g s))
    ∂(Measure.pi fun _ : GuerraIdx N M k B ↦ gaussianReal 0 1)

lemma guerraNoPertPhi_def {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ) (ωW : RuelleWeightState k B) (h r : ℝ) :
    guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h r =
      ∫ g : GuerraIdx N M k B → ℝ,
        Real.log (∑ s : GuerraSpin N k B,
          Real.exp (guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h r g s))
        ∂(Measure.pi fun _ : GuerraIdx N M k B ↦ gaussianReal 0 1) := rfl

private lemma measurable_guerraH0 {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ) (ωW : RuelleWeightState k B) (h r : ℝ)
    (s : GuerraSpin N k B) :
    Measurable fun g : GuerraIdx N M k B → ℝ ↦
      guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h r g s := by
  simp_rw [guerraH0_def]
  refine measurable_const.add (Finset.measurable_sum Finset.univ fun p _ ↦ ?_)
  exact (measurable_pi_apply p).mul measurable_const

private lemma integrable_abs_eval_pi_gaussian {α : Type*} [Fintype α] (p : α) :
    Integrable (fun g : α → ℝ ↦ |g p|) (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) p
  exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

lemma integrable_logSumExp_pi_gaussian {α S : Type*} [Fintype α] [Fintype S]
    [Nonempty S] (b : S → ℝ) (a : α → S → ℝ) :
    Integrable
      (fun g : α → ℝ ↦ Real.log (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ)))
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  let μ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  have hcont : Continuous
      (fun g : α → ℝ ↦
        Real.log (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ))) := by
    exact Continuous.log (continuous_finsetSum Finset.univ fun σ _ ↦
      Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦
        (continuous_apply p).mul continuous_const)))
      fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  let C₀ : ℝ := Real.log (Fintype.card S : ℝ) + ‖b‖
  let dom (g : α → ℝ) : ℝ := C₀ + ∑ p : α, ‖a p‖ * |g p|
  have hdom_int : Integrable dom μ :=
    (integrable_const C₀).add (integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_abs_eval_pi_gaussian p).const_mul ‖a p‖)
  refine hdom_int.mono' hcont.aestronglyMeasurable (.of_forall fun g ↦ ?_)
  have hE (σ : S) :
      |b σ + ∑ p : α, g p * a p σ| ≤ ‖b‖ + ∑ p : α, ‖a p‖ * |g p| := by
    have hb : |b σ| ≤ ‖b‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b σ
    have hs : |∑ p : α, g p * a p σ| ≤ ∑ p : α, ‖a p‖ * |g p| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (a p) σ)
        (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hb hs)
  set M : ℝ := ‖b‖ + ∑ p : α, ‖a p‖ * |g p|
  obtain ⟨σ₀⟩ := ‹Nonempty S›
  have hZ_pos : 0 < ∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlo : -M ≤ Real.log (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ)) := by
    have h1 := (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE σ₀))).trans
      (Finset.single_le_sum (f := fun σ : S ↦ Real.exp (b σ + ∑ p : α, g p * a p σ))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀))
    have h2 := Real.log_le_log (Real.exp_pos (-M)) h1
    rwa [Real.log_exp] at h2
  have hhi : Real.log (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ)) ≤
      C₀ + ∑ p : α, ‖a p‖ * |g p| := by
    have h1 : (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ)) ≤
        (Fintype.card S : ℝ) * Real.exp M :=
      (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hE σ))).trans_eq (by simp)
    have h2 := Real.log_le_log hZ_pos h1
    rw [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _),
      Real.log_exp] at h2
    exact h2.trans_eq (by dsimp only [C₀, M]; ring)
  have hc0 : 0 ≤ Real.log (Fintype.card S : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by dsimp only [dom, C₀, M] at *; linarith, hhi⟩

private lemma ae_mem_Icc_pertParamMeasure (N : ℕ) :
    ∀ᵐ u ∂(pertParamMeasure N), ∀ i : Fin N, u i ∈ Set.Icc (1 : ℝ) 2 := by
  rw [pertParamMeasure_def, ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin N ↦ pertUnifMeasure) i).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Icc)

private def guerraSplitMap (N M k : ℕ) (B : Fin k → ℕ) (g : GuerraFullIdx N M k B → ℝ) :
    (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) :=
  (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j))

private lemma measurePreserving_guerraSplit (N M k : ℕ) (B : Fin k → ℕ) :
    MeasurePreserving (guerraSplitMap N M k B)
      (Measure.pi fun _ : GuerraFullIdx N M k B ↦ gaussianReal 0 1)
      ((Measure.pi fun _ : GuerraIdx N M k B ↦ gaussianReal 0 1).prod
        (pertCouplingMeasure N N)) := by
  let P₀ : Measure (GuerraIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let e : (GuerraIdx N M k B ⊕ PertSpinIdx N N → ℝ) ≃ᵐ
      (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) :=
    { toFun := guerraSplitMap N M k B
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun g ↦ by ext (i | j) <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      measurable_toFun :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
      measurable_invFun := measurable_pi_iff.mpr fun x ↦ by
        cases x with
        | inl i => exact (measurable_pi_apply i).comp measurable_fst
        | inr j => exact (measurable_pi_apply j).comp measurable_snd }
  refine ⟨e.measurable, ?_⟩
  rw [pertCouplingMeasure_def]
  have heq : (Measure.pi fun _ : GuerraIdx N M k B ⊕ PertSpinIdx N N ↦ gaussianReal 0 1) =
      (P₀.prod (Measure.pi fun _ : PertSpinIdx N N ↦ gaussianReal 0 1)).map e.symm := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [MeasurableEquiv.map_apply]
    have hpre : e.symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun i ↦ s (Sum.inl i)) ×ˢ (Set.univ.pi fun j ↦ s (Sum.inr j)) := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      dsimp only [e]
      exact Sum.forall
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    change (∏ i : GuerraIdx N M k B, gaussianReal 0 1 (s (Sum.inl i))) *
        (∏ j : PertSpinIdx N N, gaussianReal 0 1 (s (Sum.inr j))) =
      ∏ i : GuerraIdx N M k B ⊕ PertSpinIdx N N, gaussianReal 0 1 (s i)
    exact (Fintype.prod_sum_type fun i ↦ gaussianReal 0 1 (s i)).symm
  have hm_e : Measurable (guerraSplitMap N M k B) := e.measurable
  rw [heq, Measure.map_map hm_e e.symm.measurable]
  have hcomp : guerraSplitMap N M k B ∘ ⇑e.symm = id := funext fun _ ↦ rfl
  rw [hcomp, Measure.map_id]

private lemma guerra_hamiltonian_split {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ) (ωW : RuelleWeightState k B) (h r : ℝ)
    (u : Fin N → ℝ) (g : GuerraFullIdx N M k B → ℝ) (s : GuerraSpin N k B) :
    guerraBaseBias m ωW h s +
      ∑ p : GuerraFullIdx N M k B,
        g p * (Real.sqrt (1 - r) * guerraC1 β b₀ p s +
          Real.sqrt r * guerraC2 a₀ p s + guerraC0 u p s) =
      guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h r (guerraSplitMap N M k B g).1 s +
        pertHamiltonian (pertScale N) u (guerraSplitMap N M k B g).2 s.1 := by
  rw [guerraH0_def]; dsimp only [guerraSplitMap]
  conv_lhs => rw [Fintype.sum_sum_type]
  have hleft :
      (∑ p : GuerraIdx N M k B, g (Sum.inl p) *
          (Real.sqrt (1 - r) * guerraC1 (N := N) (M := M) β b₀ (Sum.inl p) s +
            Real.sqrt r * guerraC2 (N := N) (M := M) a₀ (Sum.inl p) s +
            guerraC0 (N := N) (M := M) u (Sum.inl p) s)) =
        ∑ p : GuerraIdx N M k B, g (Sum.inl p) *
          (Real.sqrt (1 - r) * guerraC1 (N := N) (M := M) β b₀ (Sum.inl p) s +
            Real.sqrt r * guerraC2 (N := N) (M := M) a₀ (Sum.inl p) s) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [guerraC0_def]; simp only [add_zero]
  have hright :
      (∑ p : PertSpinIdx N N, g (Sum.inr p) *
          (Real.sqrt (1 - r) * guerraC1 (N := N) (M := M) β b₀ (Sum.inr p) s +
            Real.sqrt r * guerraC2 (N := N) (M := M) a₀ (Sum.inr p) s +
            guerraC0 (N := N) (M := M) u (Sum.inr p) s)) =
        pertHamiltonian (pertScale N) u (fun j ↦ g (Sum.inr j)) s.1 := by
    rw [pertHamiltonian_def, Finset.mul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pertTermField_def]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [guerraC1_def, guerraC2_def, guerraC0_def]
    dsimp only
    ring
  rw [hleft, hright]; ring

private lemma guerra_noPert_pert_sandwich {N M k : ℕ} (hN : 1 ≤ N)
    {B : Fin k → ℕ} (hB : PosBranching B) (β : ℕ → ℝ)
    (m a₀ b₀ : Fin k → ℝ) (ωW : RuelleWeightState k B) (h r : ℝ)
    {u : Fin N → ℝ} (hu : ∀ i : Fin N, u i ∈ Set.Icc (1 : ℝ) 2) :
    let Pfull : Measure (GuerraFullIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let c₀ := guerraC0 (N := N) (M := M) (B := B) u
    let Φu : ℝ := ∫ g : GuerraFullIdx N M k B → ℝ,
      Real.log (∑ s : GuerraSpin N k B, Real.exp (guerraBaseBias m ωW h s +
        ∑ p : GuerraFullIdx N M k B,
          g p * (Real.sqrt (1 - r) * guerraC1 β b₀ p s +
            Real.sqrt r * guerraC2 a₀ p s + c₀ p s))) ∂Pfull
    0 ≤ Φu - guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h r ∧
      Φu - guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h r ≤
        (2 / 3 : ℝ) * pertScale N ^ 2 := by
  classical
  have hne : Nonempty (GuerraSpin N k B) := guerraSpin_nonempty hB
  let P₀ : Measure (GuerraIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let H₀ := guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h r
  let splitMap := guerraSplitMap N M k B
  have hmp := measurePreserving_guerraSplit N M k B
  have hrew (g : GuerraFullIdx N M k B → ℝ) :
      Real.log (∑ s : GuerraSpin N k B, Real.exp (guerraBaseBias m ωW h s +
        ∑ p : GuerraFullIdx N M k B,
          g p * (Real.sqrt (1 - r) * guerraC1 β b₀ p s +
            Real.sqrt r * guerraC2 a₀ p s + guerraC0 u p s))) =
      Real.log (∑ s : GuerraSpin N k B, Real.exp (H₀ (splitMap g).1 s +
        pertHamiltonian (pertScale N) u (splitMap g).2 s.1)) := by
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ congrArg Real.exp ?_
    exact guerra_hamiltonian_split β m a₀ b₀ ωW h r u g s
  let F : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) → ℝ := fun q ↦
    Real.log (∑ s : GuerraSpin N k B, Real.exp (H₀ q.1 s +
      pertHamiltonian (pertScale N) u q.2 s.1))
  have hm_sum : Measurable (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
      ∑ s : GuerraSpin N k B,
        Real.exp (H₀ q.1 s + pertHamiltonian (pertScale N) u q.2 s.1)) := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦ Real.continuous_exp.measurable.comp ?_
    have hm1 : Measurable (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        H₀ q.1 s) :=
      (measurable_guerraH0 β m a₀ b₀ ωW h r s).comp measurable_fst
    have hm2 : Measurable (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        pertHamiltonian (pertScale N) u q.2 s.1) := by
      have hc : Continuous (fun z : PertSpinIdx N N → ℝ ↦
          pertHamiltonian (pertScale N) u z s.1) := by
        simp_rw [pertHamiltonian_def]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul (continuous_pertTermField p s.1))
      exact hc.measurable.comp measurable_snd
    exact hm1.add hm2
  have hF_meas : Measurable F := Real.measurable_log.comp hm_sum
  have hΦ_int : Integrable (fun g : GuerraFullIdx N M k B → ℝ ↦
      Real.log (∑ s : GuerraSpin N k B, Real.exp (guerraBaseBias m ωW h s +
        ∑ p : GuerraFullIdx N M k B,
          g p * (Real.sqrt (1 - r) * guerraC1 β b₀ p s +
            Real.sqrt r * guerraC2 a₀ p s + guerraC0 u p s))))
      (Measure.pi fun _ : GuerraFullIdx N M k B ↦ gaussianReal 0 1) :=
    integrable_logSumExp_pi_gaussian _ _
  have hF_int : Integrable F (P₀.prod (pertCouplingMeasure N N)) := by
    rw [← hmp.map_eq, integrable_map_measure
      (hmp.map_eq.symm ▸ hF_meas.aestronglyMeasurable) hmp.measurable.aemeasurable]
    refine hΦ_int.congr (.of_forall fun g ↦ hrew g)
  have hΦ_eq :
      (∫ g : GuerraFullIdx N M k B → ℝ,
        Real.log (∑ s : GuerraSpin N k B, Real.exp (guerraBaseBias m ωW h s +
          ∑ p : GuerraFullIdx N M k B,
            g p * (Real.sqrt (1 - r) * guerraC1 β b₀ p s +
              Real.sqrt r * guerraC2 a₀ p s + guerraC0 u p s)))
        ∂(Measure.pi fun _ : GuerraFullIdx N M k B ↦ gaussianReal 0 1)) =
      ∫ q₀ : GuerraIdx N M k B → ℝ,
        (∫ z : PertSpinIdx N N → ℝ, F (q₀, z) ∂(pertCouplingMeasure N N)) ∂P₀ := by
    calc _ = ∫ g, F (splitMap g)
          ∂(Measure.pi fun _ : GuerraFullIdx N M k B ↦ gaussianReal 0 1) :=
          integral_congr_ae (.of_forall hrew)
      _ = ∫ q, F q ∂(P₀.prod (pertCouplingMeasure N N)) := by
          have hm_F : AEStronglyMeasurable F
              (Measure.map splitMap
                (Measure.pi fun _ : GuerraFullIdx N M k B ↦ gaussianReal 0 1)) :=
            hmp.map_eq.symm ▸ hF_meas.aestronglyMeasurable
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_F]
      _ = ∫ q₀, (∫ z, F (q₀, z) ∂(pertCouplingMeasure N N)) ∂P₀ :=
          integral_prod F hF_int
  let G : (GuerraIdx N M k B → ℝ) → ℝ := fun q₀ ↦
    Real.log (∑ s : GuerraSpin N k B, Real.exp (H₀ q₀ s))
  have hG_int : Integrable G P₀ := by
    have heq : G = fun q₀ ↦ Real.log (∑ s : GuerraSpin N k B,
        Real.exp (guerraBaseBias m ωW h s +
          ∑ p : GuerraIdx N M k B, q₀ p *
            (Real.sqrt (1 - r) * guerraC1 β b₀ (Sum.inl p) s +
              Real.sqrt r * guerraC2 a₀ (Sum.inl p) s))) := rfl
    rw [heq]; exact integrable_logSumExp_pi_gaussian _ _
  have hFz_int : Integrable (fun q₀ ↦ ∫ z, F (q₀, z) ∂pertCouplingMeasure N N) P₀ :=
    hF_int.integral_prod_left
  have hpt (q₀ : GuerraIdx N M k B → ℝ) :
      G q₀ ≤ ∫ z, F (q₀, z) ∂pertCouplingMeasure N N ∧
      ∫ z, F (q₀, z) ∂pertCouplingMeasure N N ≤
        G q₀ + (2 / 3 : ℝ) * pertScale N ^ 2 := by
    have hb := integral_log_sum_exp_add_pert_bounds hN (H₀ q₀) Prod.fst (pertScale N) hu
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hΦ_lo : guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h r ≤
      ∫ q₀, (∫ z, F (q₀, z) ∂pertCouplingMeasure N N) ∂P₀ :=
    integral_mono hG_int hFz_int fun q₀ ↦ (hpt q₀).1
  have hΦ_hi : ∫ q₀, (∫ z, F (q₀, z) ∂pertCouplingMeasure N N) ∂P₀ ≤
      guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h r +
        (2 / 3 : ℝ) * pertScale N ^ 2 := by
    calc ∫ q₀, (∫ z, F (q₀, z) ∂pertCouplingMeasure N N) ∂P₀
        ≤ ∫ q₀, (G q₀ + (2 / 3 : ℝ) * pertScale N ^ 2) ∂P₀ :=
          integral_mono hFz_int (hG_int.add (integrable_const _)) fun q₀ ↦ (hpt q₀).2
      _ = (∫ q₀, G q₀ ∂P₀) + (2 / 3 : ℝ) * pertScale N ^ 2 := by
          rw [integral_add hG_int (integrable_const _), integral_const,
            probReal_univ (μ := P₀), one_smul]
  dsimp only; rw [hΦ_eq]
  exact ⟨sub_nonneg.mpr hΦ_lo, sub_le_iff_le_add'.mpr hΦ_hi⟩

private lemma continuous_bound_guerra_interp_deriv {N M k : ℕ} {B : Fin k → ℕ}
    (hB : PosBranching B) (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ)
    (ωW : RuelleWeightState k B) (h : ℝ) :
    let Pfull : Measure (GuerraFullIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let a (u : Fin N → ℝ) (r : ℝ) (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) : ℝ :=
      √(1 - r) * guerraC1 β b₀ p s + √r * guerraC2 a₀ p s + guerraC0 u p s
    let C₁ (x y : GuerraSpin N k B) : ℝ :=
      ∑ p : GuerraFullIdx N M k B, guerraC1 β b₀ p x * guerraC1 β b₀ p y
    let C₂ (x y : GuerraSpin N k B) : ℝ :=
      ∑ p : GuerraFullIdx N M k B, guerraC2 a₀ p x * guerraC2 a₀ p y
    let Φ' (u : Fin N → ℝ) (r : ℝ) : ℝ :=
      (1 / 2 : ℝ) * ∫ g : GuerraFullIdx N M k B → ℝ,
        ∑ s : GuerraSpin N k B, ∑ t : GuerraSpin N k B,
          Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s *
          Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) t *
          (-(C₁ s s - C₁ s t) + (C₂ s s - C₂ s t)) ∂Pfull
    Continuous (fun p : (Fin N → ℝ) × ℝ ↦ Φ' p.1 p.2) ∧
      ∃ K : ℝ, ∀ p : (Fin N → ℝ) × ℝ, ‖Φ' p.1 p.2‖ ≤ K := by
  classical
  have hne : Nonempty (GuerraSpin N k B) := guerraSpin_nonempty hB
  let Pfull : Measure (GuerraFullIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let a (u : Fin N → ℝ) (r : ℝ) (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) : ℝ :=
    √(1 - r) * guerraC1 β b₀ p s + √r * guerraC2 a₀ p s + guerraC0 u p s
  let C₁ (x y : GuerraSpin N k B) : ℝ :=
    ∑ p : GuerraFullIdx N M k B, guerraC1 β b₀ p x * guerraC1 β b₀ p y
  let C₂ (x y : GuerraSpin N k B) : ℝ :=
    ∑ p : GuerraFullIdx N M k B, guerraC2 a₀ p x * guerraC2 a₀ p y
  let K : ℝ := ∑ s : GuerraSpin N k B, ∑ t : GuerraSpin N k B,
    |-(C₁ s s - C₁ s t) + (C₂ s s - C₂ s t)|
  let integrand (q : (Fin N → ℝ) × ℝ) (g : GuerraFullIdx N M k B → ℝ) : ℝ :=
    ∑ s : GuerraSpin N k B, ∑ t : GuerraSpin N k B,
      Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a q.1 q.2 p ρ) s *
      Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a q.1 q.2 p ρ) t *
      (-(C₁ s s - C₁ s t) + (C₂ s s - C₂ s t))
  have ha_cont (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) :
      Continuous (fun q : (Fin N → ℝ) × ℝ ↦ a q.1 q.2 p s) := by
    dsimp only [a]
    refine (((continuous_const.sub continuous_snd).sqrt.mul continuous_const).add
      (continuous_snd.sqrt.mul continuous_const)).add ?_
    cases p with
    | inl _ => exact continuous_const
    | inr pPert =>
        simp_rw [guerraC0_def]
        exact ((continuous_const.mul ((continuous_apply pPert.1).comp continuous_fst)).mul
          continuous_const).mul continuous_const
  have hw_cont (g : GuerraFullIdx N M k B → ℝ) (s : GuerraSpin N k B) :
      Continuous (fun q : (Fin N → ℝ) × ℝ ↦
        Finset.univ.softmax
          (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a q.1 q.2 p ρ) s) := by
    have hscore (ρ : GuerraSpin N k B) : Continuous (fun q : (Fin N → ℝ) × ℝ ↦
        guerraBaseBias m ωW h ρ + ∑ p, g p * a q.1 q.2 p ρ) :=
      continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul (ha_cont p ρ))
    simp_rw [Finset.softmax_apply]
    exact (Real.continuous_exp.comp (hscore s)).div
      (continuous_finsetSum Finset.univ fun ρ _ ↦ Real.continuous_exp.comp (hscore ρ))
      fun q ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hint_cont (g : GuerraFullIdx N M k B → ℝ) :
      Continuous (fun q : (Fin N → ℝ) × ℝ ↦ integrand q g) :=
    continuous_finsetSum Finset.univ fun s _ ↦ continuous_finsetSum Finset.univ fun t _ ↦
      ((hw_cont g s).mul (hw_cont g t)).mul continuous_const
  have hbd (q : (Fin N → ℝ) × ℝ) (g : GuerraFullIdx N M k B → ℝ) :
      |integrand q g| ≤ K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
    rw [abs_mul, abs_mul]
    have hs1 : |Finset.univ.softmax
        (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a q.1 q.2 p ρ) s| ≤ 1 := by
      rw [abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
      exact Finset.softmax_le_one _ (Finset.mem_univ s)
    have ht1 : |Finset.univ.softmax
        (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a q.1 q.2 p ρ) t| ≤ 1 := by
      rw [abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
      exact Finset.softmax_le_one _ (Finset.mem_univ t)
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_mul hs1 ht1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hint_meas (q : (Fin N → ℝ) × ℝ) :
      AEStronglyMeasurable (integrand q) Pfull := by
    have hmc : Continuous (integrand q) := by
      refine continuous_finsetSum Finset.univ fun s _ ↦
        continuous_finsetSum Finset.univ fun t _ ↦ Continuous.mul (Continuous.mul ?_ ?_)
          continuous_const
      · simp_rw [Finset.softmax_apply]
        refine (Real.continuous_exp.comp (continuous_const.add
          (continuous_finsetSum Finset.univ fun p _ ↦
            (continuous_apply p).mul continuous_const))).div
          (continuous_finsetSum Finset.univ fun ρ _ ↦ Real.continuous_exp.comp
            (continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦
              (continuous_apply p).mul continuous_const)))
          fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
      · simp_rw [Finset.softmax_apply]
        refine (Real.continuous_exp.comp (continuous_const.add
          (continuous_finsetSum Finset.univ fun p _ ↦
            (continuous_apply p).mul continuous_const))).div
          (continuous_finsetSum Finset.univ fun ρ _ ↦ Real.continuous_exp.comp
            (continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦
              (continuous_apply p).mul continuous_const)))
          fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    exact hmc.aestronglyMeasurable
  have hΦ'_cont : Continuous
      (fun q : (Fin N → ℝ) × ℝ ↦ (1 / 2 : ℝ) * ∫ g, integrand q g ∂Pfull) :=
    continuous_const.mul (continuous_of_dominated hint_meas
      (fun q ↦ ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs]; exact hbd q g)
      (integrable_const K) (ae_of_all _ fun g ↦ hint_cont g))
  have hΦ'_bd (q : (Fin N → ℝ) × ℝ) :
      ‖(1 / 2 : ℝ) * ∫ g, integrand q g ∂Pfull‖ ≤ (1 / 2 : ℝ) * K := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |∫ g, integrand q g ∂Pfull|
        = ‖∫ g, integrand q g ∂Pfull‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ g, ‖integrand q g‖ ∂Pfull := norm_integral_le_integral_norm _
      _ ≤ ∫ _, K ∂Pfull :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const K)
            (ae_of_all _ fun g ↦ (Real.norm_eq_abs _).trans_le (hbd q g))
      _ = K := by rw [integral_const, probReal_univ (μ := Pfull), one_smul]
  exact ⟨hΦ'_cont, ⟨(1 / 2 : ℝ) * K, hΦ'_bd⟩⟩

private lemma pSpinCovSeries_trunc_le_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (M : ℕ) :
    pSpinCovSeries (pSpinTruncWeights M β) 1 ≤ pSpinCovSeries β 1 := by
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  rw [pSpinCovSeries_def, pSpinCovSeries_def]
  refine (hβM.summable_covSeries (by norm_num)).tsum_le_tsum (fun k ↦ ?_)
    (hβ.summable_covSeries (by norm_num))
  by_cases hk : k + 2 < M + 2
  · simp [pSpinTruncWeights_def, hk]
  · simp only [pSpinTruncWeights_def, hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul]
    positivity

private lemma pSpinCovDeriv_trunc_le_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (M : ℕ) :
    pSpinCovDeriv (pSpinTruncWeights M β) 1 ≤ pSpinCovDeriv β 1 := by
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  rw [pSpinCovDeriv_def, pSpinCovDeriv_def]
  refine (hβM.summable_covDeriv (by norm_num)).tsum_le_tsum (fun k ↦ ?_)
    (hβ.summable_covDeriv (by norm_num))
  by_cases hk : k + 2 < M + 2
  · simp [pSpinTruncWeights_def, hk]
  · simp only [pSpinTruncWeights_def, hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul]
    positivity

private lemma fin_sum_sub {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ r : Fin k, (f r.succ - f r.castSucc) = f (Fin.last k) - f 0 := by
  let g : ℕ → ℝ := fun r ↦ if h : r ≤ k then f ⟨r, Nat.lt_succ_of_le h⟩ else 0
  have hsum : (∑ r : Fin k, (f r.succ - f r.castSucc)) =
      ∑ r ∈ Finset.range k, (g (r + 1) - g r) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ g (r + 1) - g r)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [g, r.isLt.le, Nat.succ_le_of_lt r.isLt]
    rfl
  rw [hsum, Finset.sum_range_sub g k]
  simp [g, Fin.last]

/-- Uniform-in-`B` and uniform-in-`ωW` finite-`N` Guerra interpolation upper bound comparing
`guerraNoPertPhi(0)` to `guerraNoPertPhi(1)` for any trial dyadic cascade `m` on truncated
weights `pSpinTruncWeights M β`. -/
theorem guerra_ruelle_noPert_bound (M n : ℕ) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (m : Fin (2 ^ n) → ℝ) (h : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    let k := 2 ^ n
    let βM := pSpinTruncWeights M β
    let q : Fin (k + 1) → ℝ := fun r ↦ (r.1 : ℝ) / (k : ℝ)
    let v : Fin k → ℝ :=
      fun r ↦ pSpinCovDeriv βM (q r.succ) - pSpinCovDeriv βM (q r.castSucc)
    let θ : Fin k → ℝ :=
      fun r ↦ pSpinCovTheta βM (q r.succ) - pSpinCovTheta βM (q r.castSucc)
    let a₀ : Fin k → ℝ := fun r ↦ √(v r)
    let b₀ : Fin k → ℝ := fun r ↦ √(θ r)
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ {B : Fin k → ℕ}, PosBranching B →
      ∀ ωW : RuelleWeightState k B,
        guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
          guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 ≤
          (2 / 3 : ℝ) * pertScale N ^ 2 + (N : ℝ) * (ε / 4) := by
  intro k βM q v θ a₀ b₀
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights M hβ
  have hq0 : q 0 = 0 := by simp [q]
  have hq_last : q (Fin.last k) = 1 := by
    have hk_pos : (0 : ℝ) < k := by positivity
    simp [q, hk_pos.ne']
  have hq_mono : Monotone q := fun i j hij ↦ by
    dsimp only [q]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg k)
  have hq_mem (r : Fin (k + 1)) : q r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hq0 ▸ hq_mono (Fin.zero_le r), hq_last ▸ hq_mono (Fin.le_last r)⟩
  have hv_nn (r : Fin k) : 0 ≤ v r :=
    sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβM (hq_mem _) (hq_mem _)
      (hq_mono (Fin.castSucc_le_succ r)))
  have hθ_nn (r : Fin k) : 0 ≤ θ r :=
    sub_nonneg.mpr (monotoneOn_pSpinCovTheta hβM (hq_mem _) (hq_mem _)
      (hq_mono (Fin.castSucc_le_succ r)))
  have ha₀_sum : ∑ r : Fin k, a₀ r ^ 2 ≤ pSpinCovDeriv β 1 := by
    have hsq : ∑ r : Fin k, a₀ r ^ 2 = ∑ r : Fin k, v r :=
      Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (hv_nn r)
    have htel : ∑ r : Fin k, v r = pSpinCovDeriv βM 1 := by
      have h := fin_sum_sub (fun r : Fin (k + 1) ↦ pSpinCovDeriv βM (q r))
      simpa [v, hq0, hq_last, pSpinCovDeriv_zero_right] using h
    rw [hsq, htel]
    exact pSpinCovDeriv_trunc_le_one hβ M
  have hb₀_sum : ∑ r : Fin k, b₀ r ^ 2 ≤ pSpinCovDeriv β 1 := by
    have hsq : ∑ r : Fin k, b₀ r ^ 2 = ∑ r : Fin k, θ r :=
      Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (hθ_nn r)
    have htel : ∑ r : Fin k, θ r = pSpinCovTheta βM 1 := by
      have h := fin_sum_sub (fun r : Fin (k + 1) ↦ pSpinCovTheta βM (q r))
      simpa [θ, hq0, hq_last, pSpinCovTheta_zero_right] using h
    rw [hsq, htel, pSpinCovTheta_def βM 1, one_mul]
    exact (sub_le_self _ (pSpinCovSeries_one_nonneg βM)).trans (pSpinCovDeriv_trunc_le_one hβ M)
  let D : ℝ := 2 * pSpinCovSeries β 1 + 3 * pSpinCovDeriv β 1 + 1
  have hD_pos : 0 < D := by
    have hs := pSpinCovSeries_one_nonneg β
    have hd := pSpinCovDeriv_one_nonneg β
    dsimp only [D]; linarith
  let ε₁ : ℝ := min (1 / 2 : ℝ) ((ε / 4) / D)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (div_pos (by positivity) hD_pos)
  obtain ⟨mGG, nGG, ΨGG, fGG, δGG, hnGG, hδGG, htalGG⟩ :=
    exists_fin_ghirlandaGuerra_talagrand_pos hε₁_pos
  have hN_i (i : Fin mGG) :=
    eventually_forall_integral_abs_ghirlandaGuerraDefect_gen_lt.{0, 0}
      (guerraK β) (by have := hnGG i; omega) (ΨGG i) (fGG i)
      (ε := δGG * ε₁ / ((mGG : ℝ) + 1)) (by positivity)
  choose N_i hN_i_spec using hN_i
  refine ⟨max 1 (Finset.univ.sup N_i), le_max_left 1 _, fun N hN B hB ωW ↦ ?_⟩
  have hne : Nonempty (GuerraSpin N k B) := guerraSpin_nonempty hB
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
  have hNi_le (i : Fin mGG) : N_i i ≤ N :=
    (Finset.le_sup (f := N_i) (Finset.mem_univ i)).trans ((le_max_right 1 _).trans hN)
  let Pfull : Measure (GuerraFullIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let P₀ : Measure (GuerraIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let C₁ (x y : GuerraSpin N k B) : ℝ :=
    ∑ p : GuerraFullIdx N M k B, guerraC1 β b₀ p x * guerraC1 β b₀ p y
  let C₂ (x y : GuerraSpin N k B) : ℝ :=
    ∑ p : GuerraFullIdx N M k B, guerraC2 a₀ p x * guerraC2 a₀ p y
  let a (u : Fin N → ℝ) (r : ℝ) (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) : ℝ :=
    √(1 - r) * guerraC1 β b₀ p s + √r * guerraC2 a₀ p s + guerraC0 u p s
  let Φu (u : Fin N → ℝ) (r : ℝ) : ℝ := ∫ g : GuerraFullIdx N M k B → ℝ,
    Real.log (∑ s : GuerraSpin N k B,
      Real.exp (guerraBaseBias m ωW h s + ∑ p, g p * a u r p s)) ∂Pfull
  let Φ'u (u : Fin N → ℝ) (r : ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∫ g : GuerraFullIdx N M k B → ℝ,
      ∑ s : GuerraSpin N k B, ∑ t : GuerraSpin N k B,
        Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s *
        Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) t *
        (-(C₁ s s - C₁ s t) + (C₂ s s - C₂ s t)) ∂Pfull
  have hIoc_prob : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by norm_num [Real.volume_Ioc]⟩
  obtain ⟨hΦ'_cont, KΦ', hΦ'_bd⟩ :=
    continuous_bound_guerra_interp_deriv hB β m a₀ b₀ ωW h
  have hΦ'_joint : Integrable (fun p : (Fin N → ℝ) × ℝ ↦ -Φ'u p.1 p.2)
      ((pertParamMeasure N).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (Integrable.of_bound hΦ'_cont.aestronglyMeasurable KΦ' (.of_forall hΦ'_bd)).neg
  have hdiff_ae :
      guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
        guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 ≤
        (2 / 3 : ℝ) * pertScale N ^ 2 +
          ∫ u : Fin N → ℝ, (∫ r in Set.Ioc (0 : ℝ) 1, -Φ'u u r)
            ∂(pertParamMeasure N) := by
    have hae_le : ∀ᵐ u ∂(pertParamMeasure N),
        guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
          guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 ≤
          (2 / 3 : ℝ) * pertScale N ^ 2 + ∫ r in Set.Ioc (0 : ℝ) 1, -Φ'u u r := by
      filter_upwards [ae_mem_Icc_pertParamMeasure N] with u hu
      have h0 := guerra_noPert_pert_sandwich (M := M) hN1 hB β m a₀ b₀ ωW h 0 hu
      have h1 := guerra_noPert_pert_sandwich (M := M) hN1 hB β m a₀ b₀ ωW h 1 hu
      have hinterp := integral_logSumExp_interp_sub_eq
        (guerraBaseBias m ωW h) (guerraC1 (M := M) β b₀) (guerraC2 (M := M) a₀)
        (guerraC0 (M := M) u) (guerra_disjoint (M := M) β a₀ b₀ u)
      have hsub_eq : Φu u 0 - Φu u 1 = ∫ r in Set.Ioc (0 : ℝ) 1, -Φ'u u r := by
        have h1_0 := hinterp.2
        have hint_neg : ∫ r in (0 : ℝ)..1, (-Φ'u u r) = -(∫ r in (0 : ℝ)..1, Φ'u u r) :=
          intervalIntegral.integral_neg
        rw [intervalIntegral.integral_of_le zero_le_one] at hint_neg
        have hΦu0 : Φu u 0 = ∫ g, Finset.univ.logSumExp
            (fun s ↦ guerraBaseBias m ωW h s + ∑ p, g p * a u 0 p s) ∂Pfull :=
          integral_congr_ae (.of_forall fun g ↦ (Finset.logSumExp_def _ _).symm)
        have hΦu1 : Φu u 1 = ∫ g, Finset.univ.logSumExp
            (fun s ↦ guerraBaseBias m ωW h s + ∑ p, g p * a u 1 p s) ∂Pfull :=
          integral_congr_ae (.of_forall fun g ↦ (Finset.logSumExp_def _ _).symm)
        rw [hΦu0, hΦu1, ← neg_sub, h1_0]
        exact hint_neg.symm
      change 0 ≤ Φu u 0 - guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 ∧
          Φu u 0 - guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 ≤
            (2 / 3 : ℝ) * pertScale N ^ 2 at h0
      change 0 ≤ Φu u 1 - guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 ∧
          Φu u 1 - guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1 ≤
            (2 / 3 : ℝ) * pertScale N ^ 2 at h1
      linarith [h0.1, h1.2, hsub_eq]
    have hint_rhs : Integrable (fun u : Fin N → ℝ ↦ ∫ r in Set.Ioc (0 : ℝ) 1, -Φ'u u r)
        (pertParamMeasure N) := hΦ'_joint.integral_prod_left
    calc guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
          guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1
        = ∫ _ : Fin N → ℝ,
            (guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 0 -
              guerraNoPertPhi (N := N) (M := M) β m a₀ b₀ ωW h 1)
            ∂(pertParamMeasure N) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ u : Fin N → ℝ,
            ((2 / 3 : ℝ) * pertScale N ^ 2 + ∫ r in Set.Ioc (0 : ℝ) 1, -Φ'u u r)
            ∂(pertParamMeasure N) :=
          integral_mono_ae (integrable_const _) ((integrable_const _).add hint_rhs) hae_le
      _ = (2 / 3 : ℝ) * pertScale N ^ 2 +
            ∫ u : Fin N → ℝ, (∫ r in Set.Ioc (0 : ℝ) 1, -Φ'u u r)
              ∂(pertParamMeasure N) := by
          rw [integral_add (integrable_const _) hint_rhs, integral_const, probReal_univ, one_smul]
  have hfub :
      ∫ u : Fin N → ℝ, (∫ r in Set.Ioc (0 : ℝ) 1, -Φ'u u r) ∂(pertParamMeasure N) =
        ∫ r in Set.Ioc (0 : ℝ) 1, (∫ u : Fin N → ℝ, -Φ'u u r ∂(pertParamMeasure N)) :=
    integral_integral_swap hΦ'_joint
  have hr_bd : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ∫ u : Fin N → ℝ, -Φ'u u r ∂(pertParamMeasure N) ≤ (N : ℝ) * (ε / 4) := by
    intro r ⟨hr0, hr1⟩
    let H₀ := guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h r
    have hH₀_meas (s : GuerraSpin N k B) : Measurable fun q₀ ↦ H₀ q₀ s :=
      measurable_guerraH0 β m a₀ b₀ ωW h r s
    have hvar : ∀ u : Fin N → ℝ, (∀ i : Fin N, |u i| ≤ 3) →
        MemLp (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
            Real.log (genPertPartition H₀ Prod.fst (pertScale N) u q.1 q.2))
          2 (P₀.prod (pertCouplingMeasure N N)) ∧
        variance (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
            Real.log (genPertPartition H₀ Prod.fst (pertScale N) u q.1 q.2))
          (P₀.prod (pertCouplingMeasure N N)) ≤ guerraK β * (N : ℝ) :=
      fun u hu ↦ variance_guerraGenPert_le hN1 hB β hβ m a₀ b₀ ωW h ha₀_sum hb₀_sum
        hr0.le hr1 hu
    let law := genPertOverlapLawAt N P₀ H₀ hH₀_meas Prod.fst
    have hgg_i (i : Fin mGG) :
        ∫ u, |ghirlandaGuerraDefect (nGG i) (law u) (ΨGG i) (fGG i)| ∂(pertParamMeasure N) <
          δGG * ε₁ / ((mGG : ℝ) + 1) :=
      hN_i_spec i N (hNi_le i) P₀ H₀ hH₀_meas Prod.fst hvar
    let E_i (i : Fin mGG) : Set (Fin N → ℝ) :=
      {u | δGG ≤ |ghirlandaGuerraDefect (nGG i) (law u) (ΨGG i) (fGG i)|}
    have hEi_cont (i : Fin mGG) :
        Continuous (fun u : Fin N → ℝ ↦
          |ghirlandaGuerraDefect (nGG i) (law u) (ΨGG i) (fGG i)|) :=
      continuous_abs.comp ((continuous_ghirlandaGuerraDefect_measure (ΨGG i) (fGG i)).comp
        (continuous_genPertOverlapLawAt N P₀ H₀ hH₀_meas Prod.fst))
    have hEi_meas (i : Fin mGG) : MeasurableSet (E_i i) :=
      measurableSet_le measurable_const (hEi_cont i).measurable
    have hEi_int (i : Fin mGG) :
        Integrable (fun u : Fin N → ℝ ↦
          |ghirlandaGuerraDefect (nGG i) (law u) (ΨGG i) (fGG i)|) (pertParamMeasure N) := by
      refine Integrable.of_bound (hEi_cont i).aestronglyMeasurable
        (3 * ‖ΨGG i‖ * ‖fGG i‖) (.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      have h0 := ghirlandaGuerraDefect_abs_sub_le (by have := hnGG i; omega) (law u)
        (ΨGG i).continuous (fun A ↦ ContinuousMap.norm_coe_le_norm (ΨGG i) A)
        (fGG i).continuous continuous_const (δ := ‖fGG i‖)
        fun x ↦ by rw [sub_zero]; exact ContinuousMap.norm_coe_le_norm (fGG i) x
      rwa [ghirlandaGuerraDefect_const (by have := hnGG i; omega) _ (ΨGG i).continuous 0,
        sub_zero] at h0
    let E : Set (Fin N → ℝ) := ⋃ i : Fin mGG, E_i i
    have hE_meas : MeasurableSet E := MeasurableSet.iUnion hEi_meas
    have hEi_real (i : Fin mGG) :
        (pertParamMeasure N).real (E_i i) < ε₁ / ((mGG : ℝ) + 1) := by
      have hmark := mul_meas_ge_le_integral_of_nonneg (μ := pertParamMeasure N)
        (ae_of_all _ fun u ↦ abs_nonneg _) (hEi_int i) δGG
      have hlt : δGG * (pertParamMeasure N).real (E_i i) < δGG * (ε₁ / ((mGG : ℝ) + 1)) := by
        calc δGG * (pertParamMeasure N).real (E_i i)
            ≤ ∫ u, |ghirlandaGuerraDefect (nGG i) (law u) (ΨGG i) (fGG i)|
                ∂(pertParamMeasure N) := hmark
          _ < δGG * ε₁ / ((mGG : ℝ) + 1) := hgg_i i
          _ = δGG * (ε₁ / ((mGG : ℝ) + 1)) := by ring
      exact lt_of_mul_lt_mul_left hlt hδGG.le
    have hE_real : (pertParamMeasure N).real E < ε₁ := by
      calc (pertParamMeasure N).real E
          ≤ ∑ i : Fin mGG, (pertParamMeasure N).real (E_i i) :=
            measureReal_iUnion_fintype_le E_i
        _ ≤ ∑ _i : Fin mGG, ε₁ / ((mGG : ℝ) + 1) :=
            Finset.sum_le_sum fun i _ ↦ (hEi_real i).le
        _ = ((mGG : ℝ) / ((mGG : ℝ) + 1)) * ε₁ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ < 1 * ε₁ := by
            refine mul_lt_mul_of_pos_right
              ((div_lt_one (by positivity)).mpr (by linarith)) hε₁_pos
        _ = ε₁ := one_mul _
    let Ψneg (u : Fin N → ℝ) : ℝ :=
      ∫ q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin 2 → GuerraSpin N k B,
          (∏ i : Fin 2, genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i)) *
            (if pSpinOverlap (τ 0).1 (τ 1).1 ≤ -ε₁ then (1 : ℝ) else 0)
        ∂(P₀.prod (pertCouplingMeasure N N))
    have hΨneg_eq_real (u : Fin N → ℝ) :
        Ψneg u = (law u : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ -ε₁} := by
      let Φov : (Fin 2 × Fin 2 → Set.Icc (-1 : ℝ) 1) → ℝ :=
        fun A ↦ if (A (0, 1) : ℝ) ≤ -ε₁ then (1 : ℝ) else 0
      have hΦov_m : Measurable Φov :=
        Measurable.ite (measurableSet_le
          (continuous_subtype_val.comp (continuous_apply (0, 1))).measurable measurable_const)
          measurable_const measurable_const
      have hΦov_b : ∃ M : ℝ, ∀ A, |Φov A| ≤ M := ⟨1, fun A ↦ by
        dsimp only [Φov]; split_ifs <;> norm_num⟩
      have hprin := integral_genPertOverlapLawAt_principal hN1 P₀ H₀ hH₀_meas Prod.fst u 2
        hΦov_m hΦov_b
      have hLHS : (∫ Q, Φov (overlapPrincipal 2 Q) ∂(law u : Measure OverlapArray)) =
          (law u : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ -ε₁} := by
        have hind : (fun Q : OverlapArray ↦ Φov (overlapPrincipal 2 Q)) =
            (overlapCoord 0 1 ⁻¹' Set.Iic (-ε₁)).indicator 1 := by
          classical
          ext Q
          by_cases hQ : overlapCoord 0 1 Q ≤ -ε₁
          · have hQ' : (Q (0, 1) : ℝ) ≤ -ε₁ := by simpa [overlapCoord_apply] using hQ
            rw [Set.indicator_of_mem hQ]
            simp [Φov, overlapPrincipal_apply, hQ']
          · have hQ' : ¬ ((Q (0, 1) : ℝ) ≤ -ε₁) := by simpa [overlapCoord_apply] using hQ
            rw [Set.indicator_of_notMem hQ]
            simp [Φov, overlapPrincipal_apply, hQ']
        rw [hind, integral_indicator_one
          ((isClosed_Iic (a := -ε₁)).preimage (continuous_overlapCoord 0 1)).measurableSet]
        rfl
      have hRHS :
          (∫ q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ),
            ∑ τ : Fin 2 → GuerraSpin N k B,
              (∏ i : Fin 2, genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i)) *
                Φov (fun p ↦ ⟨siteOverlap Finset.univ (isingSpin ∘ Prod.fst (τ p.1))
                  (isingSpin ∘ Prod.fst (τ p.2)),
                  siteOverlap_ising_mem_Icc (Prod.fst (τ p.1)) (Prod.fst (τ p.2))⟩)
            ∂(P₀.prod (pertCouplingMeasure N N))) = Ψneg u := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        dsimp only [Φov, pSpinOverlap_def]; rfl
      rw [← hLHS, hprin, hRHS]
    have hΨneg_not_mem {u : Fin N → ℝ} (hu : u ∉ E) : Ψneg u < ε₁ := by
      rw [hΨneg_eq_real]
      refine htalGG (law u)
        (isReplicaOverlapLaw_genPertOverlapLawAt N P₀ H₀ hH₀_meas Prod.fst u) fun i ↦ ?_
      have hnot : u ∉ E_i i := fun hi ↦ hu (Set.mem_iUnion.mpr ⟨i, hi⟩)
      simpa [E_i] using hnot
    have hΨneg_le_one (u : Fin N → ℝ) : Ψneg u ≤ 1 := by
      rw [hΨneg_eq_real]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hΨneg_cont : Continuous Ψneg := by
      have hm (u : Fin N → ℝ) : AEStronglyMeasurable (fun q :
            (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ τ : Fin 2 → GuerraSpin N k B,
            (∏ i : Fin 2, genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i)) *
              (if pSpinOverlap (τ 0).1 (τ 1).1 ≤ -ε₁ then (1 : ℝ) else 0))
          (P₀.prod (pertCouplingMeasure N N)) := by
        refine (Finset.measurable_sum Finset.univ fun τ _ ↦ ?_).aestronglyMeasurable
        exact (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_genPertWeight_qz H₀ hH₀_meas Prod.fst (pertScale N) u (τ i)).mul
          measurable_const
      refine continuous_of_dominated hm (fun u ↦ .of_forall fun q ↦ ?_)
        (integrable_const (1 : ℝ)) (.of_forall fun q ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg]
        · calc ∑ τ : Fin 2 → GuerraSpin N k B,
                  (∏ i : Fin 2, genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i)) *
                    (if pSpinOverlap (τ 0).1 (τ 1).1 ≤ -ε₁ then (1 : ℝ) else 0)
              ≤ ∑ τ : Fin 2 → GuerraSpin N k B,
                  (∏ i : Fin 2,
                    genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i)) * 1 := by
                refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_
                  (Finset.prod_nonneg fun i _ ↦
                    genPertWeight_nonneg H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i))
                split_ifs <;> norm_num
            _ = ∏ i : Fin 2, ∑ s : GuerraSpin N k B,
                  genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 s := by
                simp_rw [mul_one]
                exact (Fintype.prod_sum (fun (_ : Fin 2) s ↦
                  genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 s)).symm
            _ = 1 := by
                simp_rw [sum_genPertWeight]
                norm_num
        · exact Finset.sum_nonneg fun τ _ ↦ mul_nonneg
            (Finset.prod_nonneg fun i _ ↦
              genPertWeight_nonneg H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i))
            (by split_ifs <;> norm_num)
      · exact continuous_finsetSum Finset.univ fun τ _ ↦
          (continuous_finsetProd Finset.univ fun i _ ↦
            continuous_genPertWeight_u H₀ Prod.fst (pertScale N) q.1 q.2 (τ i)).mul
            continuous_const
    have hΨneg_int : Integrable Ψneg (pertParamMeasure N) :=
      Integrable.of_bound hΨneg_cont.aestronglyMeasurable 1 (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact hΨneg_le_one u
        · rw [hΨneg_eq_real]; exact ENNReal.toReal_nonneg)
    have hΨneg_avg : ∫ u : Fin N → ℝ, Ψneg u ∂(pertParamMeasure N) ≤ 2 * ε₁ := by
      let rhs (u : Fin N → ℝ) : ℝ := ε₁ + E.indicator 1 u
      have hind_int : Integrable (E.indicator (1 : (Fin N → ℝ) → ℝ)) (pertParamMeasure N) :=
        (integrable_indicator_iff hE_meas).mpr integrableOn_const
      have hrhs_int : Integrable rhs (pertParamMeasure N) :=
        (integrable_const ε₁).add hind_int
      have hpt (u : Fin N → ℝ) : Ψneg u ≤ rhs u := by
        dsimp only [rhs]
        by_cases hu : u ∈ E
        · rw [Set.indicator_of_mem hu]; change Ψneg u ≤ ε₁ + 1; linarith [hΨneg_le_one u]
        · rw [Set.indicator_of_notMem hu, add_zero]; exact (hΨneg_not_mem hu).le
      calc ∫ u, Ψneg u ∂(pertParamMeasure N)
          ≤ ∫ u, rhs u ∂(pertParamMeasure N) := integral_mono hΨneg_int hrhs_int hpt
        _ = ε₁ + (pertParamMeasure N).real E := by
            dsimp only [rhs]
            rw [integral_add (integrable_const _) hind_int,
              integral_const, probReal_univ, one_smul, integral_indicator_one hE_meas]
        _ ≤ 2 * ε₁ := by linarith [hE_real.le]
    have hmp : MeasurePreserving (guerraSplitMap N M k B) Pfull
        (P₀.prod (pertCouplingMeasure N N)) := measurePreserving_guerraSplit N M k B
    have hpt_Φ' (u : Fin N → ℝ) :
        -Φ'u u r ≤ (1 / 2 : ℝ) * (N : ℝ) *
          ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) * Ψneg u +
            pSpinCovDeriv β 1 * ε₁) := by
      let f_g (g : GuerraFullIdx N M k B → ℝ) : ℝ :=
        ∑ s : GuerraSpin N k B, ∑ t : GuerraSpin N k B,
          Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s *
          Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) t *
          (-( -(C₁ s s - C₁ s t) + (C₂ s s - C₂ s t) ))
      have hf_neg : -Φ'u u r = (1 / 2 : ℝ) * ∫ g, f_g g ∂Pfull := by
        dsimp only [Φ'u, f_g]
        rw [← mul_neg, ← integral_neg]
        refine congrArg ((1 / 2 : ℝ) * ·) (congrArg (integral Pfull) (funext fun g ↦ ?_))
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      have hw_eq (g : GuerraFullIdx N M k B → ℝ) (s : GuerraSpin N k B) :
          Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s =
            genPertWeight H₀ Prod.fst (pertScale N) u
              (guerraSplitMap N M k B g).1 (guerraSplitMap N M k B g).2 s := by
        rw [Finset.softmax_apply, genPertWeight_def, genPertPartition_def]
        have hexp (ρ : GuerraSpin N k B) :
            guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ =
              H₀ (guerraSplitMap N M k B g).1 ρ +
                pertHamiltonian (pertScale N) u (guerraSplitMap N M k B g).2 ρ.1 :=
          guerra_hamiltonian_split β m a₀ b₀ ωW h r u g ρ
        simp_rw [hexp]
      let g_w (g : GuerraFullIdx N M k B → ℝ) : ℝ :=
        ∑ s : GuerraSpin N k B, ∑ t : GuerraSpin N k B,
          Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s *
          Finset.univ.softmax (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) t *
          ((N : ℝ) * ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) *
            (if pSpinOverlap s.1 t.1 ≤ -ε₁ then (1 : ℝ) else 0) +
            pSpinCovDeriv β 1 * ε₁))
      have hfg_le (g : GuerraFullIdx N M k B → ℝ) : f_g g ≤ g_w g := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (Finset.softmax_nonneg _ _ _)
            (Finset.softmax_nonneg _ _ _))
        have hcov := cov_diff_guerra_eq hN1 β q hq0 hq_last hq_mono hβM s t
        dsimp only at hcov
        change -( -(C₁ s s - C₁ s t) + (C₂ s s - C₂ s t) ) ≤ _
        rw [hcov]
        have hR := siteOverlap_ising_mem_Icc s.1 t.1
        change pSpinOverlap s.1 t.1 ∈ Set.Icc (-1 : ℝ) 1 at hR
        have htay := pSpinCovSeries_taylor_lower_bound hβM hε₁_pos
          (hq_mem (meetDepth s.2 t.2)).1 (hq_mem (meetDepth s.2 t.2)).2 hR.1 hR.2
        have h1 : pSpinCovSeries βM 1 ≤ pSpinCovSeries β 1 := pSpinCovSeries_trunc_le_one hβ M
        have h2 : pSpinCovDeriv βM 1 ≤ pSpinCovDeriv β 1 := pSpinCovDeriv_trunc_le_one hβ M
        have hind_nn : (0 : ℝ) ≤ if pSpinOverlap s.1 t.1 ≤ -ε₁ then 1 else 0 := by
          split_ifs <;> norm_num
        have hcomp : -(2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) *
              (if pSpinOverlap s.1 t.1 ≤ -ε₁ then (1 : ℝ) else 0) -
                pSpinCovDeriv β 1 * ε₁ ≤
            -(2 * pSpinCovSeries βM 1 + 2 * pSpinCovDeriv βM 1) *
              (if pSpinOverlap s.1 t.1 ≤ -ε₁ then (1 : ℝ) else 0) -
                pSpinCovDeriv βM 1 * ε₁ := by
          nlinarith [hε₁_pos]
        nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N, htay]
      have hgw_eq (g : GuerraFullIdx N M k B → ℝ) :
          g_w g = (N : ℝ) * ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) *
            (∑ τ : Fin 2 → GuerraSpin N k B,
              (∏ i : Fin 2, genPertWeight H₀ Prod.fst (pertScale N) u
                (guerraSplitMap N M k B g).1 (guerraSplitMap N M k B g).2 (τ i)) *
              (if pSpinOverlap (τ 0).1 (τ 1).1 ≤ -ε₁ then (1 : ℝ) else 0)) +
            pSpinCovDeriv β 1 * ε₁) := by
        let e2 : (Fin 2 → GuerraSpin N k B) ≃ GuerraSpin N k B × GuerraSpin N k B :=
          { toFun := fun τ ↦ (τ 0, τ 1)
            invFun := fun p i ↦ if i = 0 then p.1 else p.2
            left_inv := fun τ ↦ by funext i; fin_cases i <;> rfl
            right_inv := fun p ↦ Prod.ext rfl rfl }
        have hsum2 :
            (∑ τ : Fin 2 → GuerraSpin N k B,
              (∏ i : Fin 2, genPertWeight H₀ Prod.fst (pertScale N) u
                (guerraSplitMap N M k B g).1 (guerraSplitMap N M k B g).2 (τ i)) *
              (if pSpinOverlap (τ 0).1 (τ 1).1 ≤ -ε₁ then (1 : ℝ) else 0)) =
            ∑ s : GuerraSpin N k B, ∑ t : GuerraSpin N k B,
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s *
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) t *
              (if pSpinOverlap s.1 t.1 ≤ -ε₁ then (1 : ℝ) else 0) := by
          rw [Fintype.sum_equiv e2 _ (fun p ↦
              (genPertWeight H₀ Prod.fst (pertScale N) u
                (guerraSplitMap N M k B g).1 (guerraSplitMap N M k B g).2 p.1 *
              genPertWeight H₀ Prod.fst (pertScale N) u
                (guerraSplitMap N M k B g).1 (guerraSplitMap N M k B g).2 p.2) *
              (if pSpinOverlap p.1.1 p.2.1 ≤ -ε₁ then (1 : ℝ) else 0))
            fun τ ↦ by rw [Fin.prod_univ_two]; rfl]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hw_eq g s, hw_eq g t]
        have hw_sum (s : GuerraSpin N k B) :
            ∑ t : GuerraSpin N k B,
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s *
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) t *
              ((N : ℝ) * (pSpinCovDeriv β 1 * ε₁)) =
            Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s *
              ((N : ℝ) * (pSpinCovDeriv β 1 * ε₁)) := by
          calc ∑ t : GuerraSpin N k B, _
              = ∑ t : GuerraSpin N k B,
                  Finset.univ.softmax
                    (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) t *
                  (Finset.univ.softmax
                    (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) s *
                    ((N : ℝ) * (pSpinCovDeriv β 1 * ε₁))) :=
                Finset.sum_congr rfl fun t _ ↦ by ring
            _ = _ := by
                rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty _, one_mul]
        dsimp only [g_w]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hright :
            (∑ x : GuerraSpin N k B, ∑ i : GuerraSpin N k B,
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) x *
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) i *
              ((N : ℝ) * (pSpinCovDeriv β 1 * ε₁))) =
            (N : ℝ) * (pSpinCovDeriv β 1 * ε₁) := by
          have h1 : ∀ x : GuerraSpin N k B,
              (∑ i : GuerraSpin N k B,
                Finset.univ.softmax
                  (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) x *
                Finset.univ.softmax
                  (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) i *
                ((N : ℝ) * (pSpinCovDeriv β 1 * ε₁))) =
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) x *
                ((N : ℝ) * (pSpinCovDeriv β 1 * ε₁)) := hw_sum
          simp_rw [h1, ← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty _, one_mul]
        have hmid :
            (∑ x : GuerraSpin N k B, ∑ i : GuerraSpin N k B,
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) x *
              Finset.univ.softmax
                (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) i *
              ((N : ℝ) * ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) *
                (if pSpinOverlap x.1 i.1 ≤ -ε₁ then (1 : ℝ) else 0)))) =
            (N : ℝ) * ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) *
              ∑ x : GuerraSpin N k B, ∑ i : GuerraSpin N k B,
                Finset.univ.softmax
                  (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) x *
                Finset.univ.softmax
                  (fun ρ ↦ guerraBaseBias m ωW h ρ + ∑ p, g p * a u r p ρ) i *
                (if pSpinOverlap x.1 i.1 ≤ -ε₁ then (1 : ℝ) else 0)) := by
          rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hmid, hright, hsum2]
      have hfg_int : Integrable f_g Pfull := by
        let K_f : ℝ := ∑ s : GuerraSpin N k B, ∑ t : GuerraSpin N k B,
          |-( -(C₁ s s - C₁ s t) + (C₂ s s - C₂ s t) )|
        have hcont_f : Continuous f_g := by
          refine continuous_finsetSum Finset.univ fun s _ ↦
            continuous_finsetSum Finset.univ fun t _ ↦ Continuous.mul (Continuous.mul ?_ ?_)
              continuous_const
          · simp_rw [Finset.softmax_apply]
            refine (Real.continuous_exp.comp (continuous_const.add
              (continuous_finsetSum Finset.univ fun p _ ↦
                (continuous_apply p).mul continuous_const))).div
              (continuous_finsetSum Finset.univ fun ρ _ ↦ Real.continuous_exp.comp
                (continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦
                  (continuous_apply p).mul continuous_const)))
              fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
          · simp_rw [Finset.softmax_apply]
            refine (Real.continuous_exp.comp (continuous_const.add
              (continuous_finsetSum Finset.univ fun p _ ↦
                (continuous_apply p).mul continuous_const))).div
              (continuous_finsetSum Finset.univ fun ρ _ ↦ Real.continuous_exp.comp
                (continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦
                  (continuous_apply p).mul continuous_const)))
              fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
        refine Integrable.of_bound hcont_f.aestronglyMeasurable K_f (.of_forall fun g ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _),
          abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((mul_le_mul (Finset.softmax_le_one _ (Finset.mem_univ s))
            (Finset.softmax_le_one _ (Finset.mem_univ t))
            (Finset.softmax_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1))
      let ψ_q (q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
        ∑ τ : Fin 2 → GuerraSpin N k B,
          (∏ i : Fin 2, genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i)) *
            (if pSpinOverlap (τ 0).1 (τ 1).1 ≤ -ε₁ then (1 : ℝ) else 0)
      have hψ_q_int : Integrable ψ_q (P₀.prod (pertCouplingMeasure N N)) := by
        have hm : Measurable ψ_q := Finset.measurable_sum Finset.univ fun τ _ ↦
          (Finset.measurable_prod Finset.univ fun i _ ↦
            measurable_genPertWeight_qz H₀ hH₀_meas Prod.fst (pertScale N) u (τ i)).mul
            measurable_const
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun τ _ ↦ mul_nonneg
          (Finset.prod_nonneg fun i _ ↦
            genPertWeight_nonneg H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i))
          (by split_ifs <;> norm_num))]
        calc ψ_q q ≤ ∑ τ : Fin 2 → GuerraSpin N k B,
              (∏ i : Fin 2, genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i)) * 1 := by
                refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_
                  (Finset.prod_nonneg fun i _ ↦
                    genPertWeight_nonneg H₀ Prod.fst (pertScale N) u q.1 q.2 (τ i))
                split_ifs <;> norm_num
            _ = ∏ i : Fin 2, ∑ s : GuerraSpin N k B,
                  genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 s := by
                simp_rw [mul_one]
                exact (Fintype.prod_sum (fun (_ : Fin 2) s ↦
                  genPertWeight H₀ Prod.fst (pertScale N) u q.1 q.2 s)).symm
            _ = 1 := by
                simp_rw [sum_genPertWeight]
                norm_num
      have hgw_fun : g_w = fun g ↦ (N : ℝ) *
          ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) *
            ψ_q (guerraSplitMap N M k B g) + pSpinCovDeriv β 1 * ε₁) := funext hgw_eq
      have hψ_comp_int : Integrable (fun g ↦ ψ_q (guerraSplitMap N M k B g)) Pfull :=
        hmp.integrable_comp_of_integrable hψ_q_int
      have hgw_int : Integrable g_w Pfull := by
        rw [hgw_fun]
        exact ((hψ_comp_int.const_mul _).add (integrable_const _)).const_mul _
      have hmono_g := integral_mono hfg_int hgw_int hfg_le
      have hψ_comp_eq : ∫ g, ψ_q (guerraSplitMap N M k B g) ∂Pfull = Ψneg u := by
        have hm_q : AEStronglyMeasurable ψ_q (Measure.map (guerraSplitMap N M k B) Pfull) :=
          hmp.map_eq.symm ▸ hψ_q_int.aestronglyMeasurable
        calc ∫ g, ψ_q (guerraSplitMap N M k B g) ∂Pfull
            = ∫ q, ψ_q q ∂(Measure.map (guerraSplitMap N M k B) Pfull) :=
                (integral_map hmp.measurable.aemeasurable hm_q).symm
          _ = Ψneg u := by rw [hmp.map_eq]
      have hgw_val : ∫ g, g_w g ∂Pfull = (N : ℝ) *
          ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) * Ψneg u +
            pSpinCovDeriv β 1 * ε₁) := by
        rw [hgw_fun, integral_const_mul,
          integral_add (hψ_comp_int.const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul, hψ_comp_eq]
      rw [hgw_val] at hmono_g
      rw [hf_neg]
      exact (mul_le_mul_of_nonneg_left hmono_g (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
        (mul_assoc _ _ _).symm
    have hΦ'u_int : Integrable (fun u : Fin N → ℝ ↦ -Φ'u u r) (pertParamMeasure N) :=
      (Integrable.of_bound
        (hΦ'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        KΦ' (.of_forall fun u ↦ hΦ'_bd (u, r))).neg
    have hrhs_int : Integrable (fun u : Fin N → ℝ ↦ (1 / 2 : ℝ) * (N : ℝ) *
        ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) * Ψneg u +
          pSpinCovDeriv β 1 * ε₁)) (pertParamMeasure N) :=
      ((hΨneg_int.const_mul _).add (integrable_const _)).const_mul _
    calc ∫ u, -Φ'u u r ∂(pertParamMeasure N)
        ≤ ∫ u, (1 / 2 : ℝ) * (N : ℝ) *
            ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) * Ψneg u +
              pSpinCovDeriv β 1 * ε₁) ∂(pertParamMeasure N) :=
          integral_mono hΦ'u_int hrhs_int hpt_Φ'
      _ = (1 / 2 : ℝ) * (N : ℝ) *
            ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) *
              (∫ u, Ψneg u ∂(pertParamMeasure N)) + pSpinCovDeriv β 1 * ε₁) := by
          rw [integral_const_mul, integral_add (hΨneg_int.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) *
            ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) * (2 * ε₁) +
              pSpinCovDeriv β 1 * ε₁) := by
          have hs := pSpinCovSeries_one_nonneg β
          have hd := pSpinCovDeriv_one_nonneg β
          gcongr
      _ ≤ (N : ℝ) * (ε / 4) := by
          have hs := pSpinCovSeries_one_nonneg β
          have hd := pSpinCovDeriv_one_nonneg β
          have hD_le : (1 / 2 : ℝ) * ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) * 2 +
              pSpinCovDeriv β 1) ≤ D := by
            dsimp only [D]; linarith
          have hε₁_le : ε₁ ≤ (ε / 4) / D := min_le_right _ _
          have hDe : D * ε₁ ≤ ε / 4 :=
            mul_comm D ε₁ ▸ (le_div_iff₀ hD_pos).mp hε₁_le
          calc (1 / 2 : ℝ) * (N : ℝ) *
                ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) * (2 * ε₁) +
                  pSpinCovDeriv β 1 * ε₁)
              = (N : ℝ) * (((1 / 2 : ℝ) *
                  ((2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) * 2 +
                    pSpinCovDeriv β 1)) * ε₁) := by ring
            _ ≤ (N : ℝ) * (D * ε₁) := by gcongr
            _ ≤ (N : ℝ) * (ε / 4) := by gcongr
  have hint_r : Integrable (fun r : ℝ ↦ ∫ u, -Φ'u u r ∂(pertParamMeasure N))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hΦ'_joint.integral_prod_right
  have hint_const : Integrable (fun _ : ℝ ↦ (N : ℝ) * (ε / 4))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := integrable_const _
  have hmono_r : ∫ r in Set.Ioc (0 : ℝ) 1, (∫ u, -Φ'u u r ∂(pertParamMeasure N)) ≤
      (N : ℝ) * (ε / 4) := by
    refine (integral_mono_ae hint_r hint_const ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hr_bd r hr
  linarith [hdiff_ae, hfub, hmono_r]

end GuerraNoPertBound

section UpperBoundMain

lemma pertScale_sq_div_nat_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      (2 / 3 : ℝ) * pertScale N ^ 2 ≤ (N : ℝ) * (ε / 8) := by
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4) |>.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (ε / 8) (by positivity)
  refine ⟨max 1 N₁, le_max_left 1 _, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 _).trans hN
  have hNp : (0 : ℝ) < N := by linarith
  have hd := hN₁ N ((le_max_right 1 _).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hNp.le _)] at hd
  have hrpow : pertScale N ^ 2 / (N : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [show pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) from rfl,
      ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 8)) 2,
      ← Real.rpow_mul hNp.le, div_eq_mul_inv, ← Real.rpow_neg_one,
      ← Real.rpow_add hNp]
    congr 1
    norm_num
  have hle : (2 / 3 : ℝ) * (pertScale N ^ 2 / (N : ℝ)) ≤ ε / 8 := by
    nlinarith [Real.rpow_nonneg hNp.le (-(1 / 4 : ℝ))]
  calc (2 / 3 : ℝ) * pertScale N ^ 2
      = (N : ℝ) * ((2 / 3 : ℝ) * (pertScale N ^ 2 / (N : ℝ))) := by
          field_simp [hNp.ne']
    _ ≤ (N : ℝ) * (ε / 8) := mul_le_mul_of_nonneg_left hle hNp.le

lemma sum_bool_exp_mul_eq_prod_two_cosh {N : ℕ} (x : Fin N → ℝ) :
    ∑ σ : Fin N → Bool, Real.exp (∑ i : Fin N, isingSpin (σ i) * x i) =
      ∏ i : Fin N, (2 * Real.cosh (x i)) := by
  have heq : (∑ σ : Fin N → Bool, Real.exp (∑ i : Fin N, isingSpin (σ i) * x i)) =
      ∑ σ : Fin N → Bool, ∏ i : Fin N, Real.exp (isingSpin (σ i) * x i) :=
    Finset.sum_congr rfl fun σ _ ↦ Real.exp_sum _ _
  rw [heq, ← Fintype.prod_sum fun i (b : Bool) ↦ Real.exp (isingSpin b * x i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, isingSpin_def, isingSpin_def]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, Real.cosh_eq]
  ring

lemma map_truncCoupling_eq_pi' (N M : ℕ) :
    (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)).map
        (fun (ω : PSpinCouplingIndex N → ℝ) (p : TruncCouplingIdx N M) ↦
          ω ⟨p.1.1, p.2⟩) =
      Measure.pi (fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1) := by
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  have hemb : Function.Injective (fun p : TruncCouplingIdx N M ↦
      (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)) := by
    rintro ⟨⟨k₁, hk₁⟩, idx₁⟩ ⟨⟨k₂, hk₂⟩, idx₂⟩ h
    obtain ⟨rfl, hidx⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq hidx
    rfl
  have hind : iIndepFun (fun (p : TruncCouplingIdx N M) (ω : PSpinCouplingIndex N → ℝ) ↦
      ω ⟨p.1.1, p.2⟩) P₀ :=
    (iIndepFun_infinitePi (X := fun (_ : PSpinCouplingIndex N) (x : ℝ) ↦ x)
      fun _ ↦ measurable_id).precomp hemb
  rw [hind.map_fun_eq_pi_map fun p ↦
    (measurable_pi_apply (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)).aemeasurable]
  congr 1; funext p
  exact Measure.infinitePi_map_eval (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
    ⟨p.1.1, p.2⟩

/-- Measurable equivalence splitting the non-perturbative Guerra Gaussian index set into
truncated $p$-spin couplings, bulk Ruelle node Gaussians, and site-by-node Ruelle Gaussians. -/
noncomputable def guerraIdxSplitEquiv (N M k : ℕ) (B : Fin k → ℕ) :
    (GuerraIdx N M k B → ℝ) ≃ᵐ
      (TruncCouplingIdx N M → ℝ) ×
        (RuelleGaussState k B × (Fin N → RuelleGaussState k B)) :=
  let eG := ruelleGaussEquiv k B
  { toFun := fun g ↦
      (fun p ↦ g (Sum.inl p),
        eG.symm (fun nd ↦ g (Sum.inr (Sum.inl nd))),
        fun i ↦ eG.symm (fun nd ↦ g (Sum.inr (Sum.inr (i, nd)))))
    invFun := fun p x ↦ match x with
      | Sum.inl pJ => p.1 pJ
      | Sum.inr (Sum.inl nd) => eG p.2.1 nd
      | Sum.inr (Sum.inr (i, nd)) => eG (p.2.2 i) nd
    left_inv := fun g ↦ funext fun x ↦ by
      rcases x with pJ | (nd | ⟨i, nd⟩) <;> simp [eG]
    right_inv := fun ⟨qT, ωG, ωGv⟩ ↦ Prod.ext rfl (Prod.ext (by simp [eG])
      (funext fun i ↦ by simp [eG]))
    measurable_toFun :=
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Sum.inl p)).prodMk
        ((eG.symm.measurable.comp (measurable_pi_iff.mpr fun nd ↦
            measurable_pi_apply (Sum.inr (Sum.inl nd)))).prodMk
          (measurable_pi_iff.mpr fun i ↦
            eG.symm.measurable.comp (measurable_pi_iff.mpr fun nd ↦
              measurable_pi_apply (Sum.inr (Sum.inr (i, nd))))))
    measurable_invFun := measurable_pi_iff.mpr fun x ↦ by
      rcases x with pJ | (nd | ⟨i, nd⟩)
      · exact (measurable_pi_apply pJ).comp measurable_fst
      · exact (eG.measurable.comp (measurable_fst.comp measurable_snd)).eval
      · exact (eG.measurable.comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))).eval }

lemma guerraIdxSplitEquiv_apply_fst (N M k : ℕ) (B : Fin k → ℕ)
    (g : GuerraIdx N M k B → ℝ) (p : TruncCouplingIdx N M) :
    (guerraIdxSplitEquiv N M k B g).1 p = g (Sum.inl p) := rfl

lemma measurePreserving_guerraIdxSplit (N M k : ℕ) (B : Fin k → ℕ) :
    MeasurePreserving (guerraIdxSplitEquiv N M k B)
      (Measure.pi fun _ : GuerraIdx N M k B ↦ gaussianReal 0 1)
      ((Measure.pi fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1).prod
        ((ruelleGaussMeasure k B).prod
          (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B))) := by
  let e := guerraIdxSplitEquiv N M k B
  let eG := ruelleGaussEquiv k B
  let PT := Measure.pi fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1
  let PG := ruelleGaussMeasure k B
  let PGN := Measure.pi fun _ : Fin N ↦ PG
  have hmpG := measurePreserving_ruelleGaussEquiv k B
  refine ⟨e.measurable, ?_⟩
  have heq : (Measure.pi fun _ : GuerraIdx N M k B ↦ gaussianReal 0 1) =
      (PT.prod (PG.prod PGN)).map e.symm := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [MeasurableEquiv.map_apply]
    let sT : Set (TruncCouplingIdx N M → ℝ) := Set.univ.pi fun p ↦ s (Sum.inl p)
    let sN : Set (RuelleGaussState k B) := eG ⁻¹' Set.univ.pi fun nd ↦ s (Sum.inr (Sum.inl nd))
    let sNV : Set (Fin N → RuelleGaussState k B) :=
      Set.univ.pi fun i ↦ eG ⁻¹' Set.univ.pi fun nd ↦ s (Sum.inr (Sum.inr (i, nd)))
    have hpre : e.symm ⁻¹' (Set.univ.pi s) = sT ×ˢ (sN ×ˢ sNV) := by
      ext ⟨qT, ωG, ωGv⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, sT, sN, sNV]
      dsimp only [e]
      constructor
      · intro h
        exact ⟨fun p ↦ h (Sum.inl p), fun nd ↦ h (Sum.inr (Sum.inl nd)),
          fun i nd ↦ h (Sum.inr (Sum.inr (i, nd)))⟩
      · rintro ⟨h1, h2, h3⟩ (p | (nd | ⟨i, nd⟩))
        · exact h1 p
        · exact h2 nd
        · exact h3 i nd
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have hsN : PG sN = ∏ nd : RuelleNode k B, gaussianReal 0 1 (s (Sum.inr (Sum.inl nd))) := by
      dsimp only [sN]
      rw [hmpG.measure_preimage
        (MeasurableSet.univ_pi fun nd ↦ hs (Sum.inr (Sum.inl nd))).nullMeasurableSet,
        Measure.pi_pi]
    have hsNV : ∀ i : Fin N,
        PG (eG ⁻¹' Set.univ.pi fun nd ↦ s (Sum.inr (Sum.inr (i, nd)))) =
          ∏ nd : RuelleNode k B, gaussianReal 0 1 (s (Sum.inr (Sum.inr (i, nd)))) := by
      intro i
      rw [hmpG.measure_preimage
        (MeasurableSet.univ_pi fun nd ↦ hs (Sum.inr (Sum.inr (i, nd)))).nullMeasurableSet,
        Measure.pi_pi]
    rw [hsN]
    simp_rw [hsNV]
    have h1 :
        (∏ i : Fin N, ∏ nd : RuelleNode k B, gaussianReal 0 1 (s (Sum.inr (Sum.inr (i, nd))))) =
          ∏ x : Fin N × RuelleNode k B, gaussianReal 0 1 (s (Sum.inr (Sum.inr x))) :=
      (Fintype.prod_prod_type' (fun i nd ↦ gaussianReal 0 1 (s (Sum.inr (Sum.inr (i, nd)))))).symm
    have h2 : (∏ nd : RuelleNode k B, gaussianReal 0 1 (s (Sum.inr (Sum.inl nd)))) *
        (∏ x : Fin N × RuelleNode k B, gaussianReal 0 1 (s (Sum.inr (Sum.inr x)))) =
        ∏ y : RuelleNode k B ⊕ Fin N × RuelleNode k B, gaussianReal 0 1 (s (Sum.inr y)) :=
      (Fintype.prod_sum_type fun y ↦ gaussianReal 0 1 (s (Sum.inr y))).symm
    have h3 : (∏ p : TruncCouplingIdx N M, gaussianReal 0 1 (s (Sum.inl p))) *
        (∏ y : RuelleNode k B ⊕ Fin N × RuelleNode k B, gaussianReal 0 1 (s (Sum.inr y))) =
        ∏ z : GuerraIdx N M k B, gaussianReal 0 1 (s z) :=
      (Fintype.prod_sum_type fun z ↦ gaussianReal 0 1 (s z)).symm
    rw [h1, h2, h3]
  rw [heq, Measure.map_map e.measurable e.symm.measurable]
  have hcomp : (⇑e) ∘ (⇑e.symm) = id := funext fun p ↦ e.right_inv p
  rw [hcomp, Measure.map_id]

end UpperBoundMain

end ProbabilityTheory
