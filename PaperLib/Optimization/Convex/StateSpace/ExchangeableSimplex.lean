module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat
import TauCeti.Probability.DeFinetti.Correspondence

/-!
# Exchangeable Finite-Alphabet Weights and Simplex Moment Positivity

Classical de Finetti integral representation for exchangeable, projective-consistent weight families
on a finite alphabet `D`, together with Bernstein polynomial empirical-frequency $L^2$
concentration on the probability simplex and moment-positivity for linear functionals. All results
are proved under standard Lean axioms.

## Main results

- `PaperLib.Optimization.StateSpace.exists_mixingMeasure_of_exchangeableWeights`: represents any
  nonnegative, normalized, permutation-invariant, marginal-consistent weight family
  `w n : (Fin n → D) → ℝ` as a mixture of multinomial product distributions `∏ r, q {α r}` over a
  Borel probability measure `π : ProbabilityMeasure (ProbabilityMeasure D)`.
- `PaperLib.Optimization.StateSpace.multinomial_prob_sum`: total probability mass of the `n`-fold
  multinomial distribution on `Fin n → Fin d` equals `1`.
- `PaperLib.Optimization.StateSpace.multinomial_emp_sq_bound`: mean squared deviation of the
  empirical frequency of a symbol in `n` i.i.d. draws from `p` on the simplex is at most `1 / n`.
- `PaperLib.Optimization.StateSpace.ae_nonneg_linear_of_moment_nonneg`: simplex moment-positivity
  for linear functionals on a probability space.

## References

- Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  doi:10.1002/9780470316962.
- Robert R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Lecture Notes in Mathematics,
  vol. 1757, Springer, 2001, doi:10.1007/b76887.
- Persi Diaconis and David Freedman, *Finite exchangeable sequences*, Annals of Probability 8
  (1980), no. 4, 745–764, doi:10.1214/aop/1176994663.
- Jonathan Barrett and Matthew Leifer, *The de Finetti theorem for test spaces*, New Journal of
  Physics 11 (2009), no. 3, 033024, doi:10.1088/1367-2630/11/3/033024.
- Carlton M. Caves, Christopher A. Fuchs, and Rüdiger Schack, *Unknown quantum states: the quantum
  de Finetti representation*, Journal of Mathematical Physics 43 (2002), no. 9, 4537–4559,
  doi:10.1063/1.1494475.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Optimization.StateSpace

/-! ### Classical finite-alphabet de Finetti representation for cylinder weights -/

section ClassicalDeFinettiWeights

private def iicFinEquiv (n : ℕ) : Finset.Iic n ≃ Fin (n + 1) where
  toFun r := ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩
  invFun r := ⟨r.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp r.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def iicPiEquiv (D : Type*) (n : ℕ) :
    (∀ _ : Finset.Iic n, D) ≃ (Fin (n + 1) → D) :=
  Equiv.piCongrLeft (fun _ : Fin (n + 1) ↦ D) (iicFinEquiv n)

/-- **Finite-alphabet de Finetti theorem for exchangeable cylinder weights**: every nonnegative,
normalized, permutation-invariant, marginal-consistent family `w n : (Fin n → D) → ℝ` on a
finite alphabet `D` (necessarily nonempty since `∑ α : Fin 1 → D, w 1 α = 1`) admits a Borel
probability measure `π` on `ProbabilityMeasure D` such that
`w n α = ∫ q, (∏ r : Fin n, (q {α r}).toReal) ∂π` for all `n` and `α`. -/
theorem exists_mixingMeasure_of_exchangeableWeights {D : Type*} [Fintype D]
    (w : ∀ n : ℕ, (Fin n → D) → ℝ)
    (hw_nonneg : ∀ n α, 0 ≤ w n α)
    (hw_sum : ∀ n, ∑ α : Fin n → D, w n α = 1)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) α, w n (α ∘ σ) = w n α)
    (hw_snoc : ∀ n (α : Fin n → D), ∑ a : D, w (n + 1) (Fin.snoc α a) = w n α) :
    let _ : TopologicalSpace D := ⊥
    let _ : DiscreteTopology D := ⟨rfl⟩
    let _ : MeasurableSpace D := borel D
    ∃ π : ProbabilityMeasure (ProbabilityMeasure D),
      ∀ (n : ℕ) (α : Fin n → D),
        w n α = ∫ q : ProbabilityMeasure D,
          (∏ r : Fin n, ((q : Measure D) {α r}).toReal) ∂(π : Measure (ProbabilityMeasure D)) := by
  classical
  let _ : TopologicalSpace D := ⊥
  let _ : DiscreteTopology D := ⟨rfl⟩
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  let Q : ∀ n : ℕ, Measure (∀ _ : Finset.Iic n, D) := fun n ↦
    Measure.sum fun x : ∀ _ : Finset.Iic n, D ↦
      ENNReal.ofReal (w (n + 1) (iicPiEquiv D n x)) • Measure.dirac x
  have hQ_apply : ∀ (n : ℕ) (s : Set (∀ _ : Finset.Iic n, D)),
      Q n s = ∑ x : ∀ _ : Finset.Iic n, D,
        ENNReal.ofReal (w (n + 1) (iicPiEquiv D n x)) * (Measure.dirac x s) := fun n s ↦ by
    rw [Measure.sum_apply _ (.of_discrete), tsum_fintype]
    rfl
  let _ : ∀ n : ℕ, IsProbabilityMeasure (Q n) := fun n ↦ by
    refine ⟨?_⟩
    rw [hQ_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw_nonneg (n + 1) _),
      Equiv.sum_comp (iicPiEquiv D n), hw_sum (n + 1), ENNReal.ofReal_one]
  have hQ_singleton : ∀ (n : ℕ) (x : ∀ _ : Finset.Iic n, D),
      Q n {x} = ENNReal.ofReal (w (n + 1) (iicPiEquiv D n x)) := fun n x ↦ by
    rw [hQ_apply, Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hQ_compat : ∀ n : ℕ,
      (Q (n + 1)).map (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) n.le_succ) = Q n := fun n ↦ by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.map_apply .of_discrete (MeasurableSet.singleton x),
      hQ_singleton n x, hQ_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_apply, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    let ins : D → (∀ _ : Finset.Iic (n + 1), D) := fun a ↦
      (iicPiEquiv D (n + 1)).symm (Fin.snoc (iicPiEquiv D n x) a)
    have hins_mem : ∀ a : D,
        Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) n.le_succ (ins a) = x := fun a ↦ by
      ext r
      simp only [ins, Preorder.frestrictLe₂_apply, iicPiEquiv, iicFinEquiv,
        Equiv.piCongrLeft_symm_apply, Equiv.coe_fn_mk]
      exact Fin.snoc_castSucc (α := fun _ ↦ D) a (iicPiEquiv D n x)
        ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩
    have hins_inj : Function.Injective ins := fun a₁ a₂ h ↦ by
      have h' := congrArg (fun z ↦ (iicPiEquiv D (n + 1) z) (Fin.last (n + 1))) h
      simpa [ins] using h'
    have hbij : (Finset.univ.filter fun y : ∀ _ : Finset.Iic (n + 1), D ↦
        Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) n.le_succ y = x) = Finset.univ.image ins := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hy ↦ ⟨y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩, ?_⟩, ?_⟩
      · ext r
        obtain ⟨k, hk⟩ := r
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp hk)) with
          hlt | rfl
        · have hxk := congrFun hy ⟨k, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hlt)⟩
          simp only [ins, iicPiEquiv, iicFinEquiv, Equiv.piCongrLeft_symm_apply,
            Equiv.coe_fn_mk]
          exact (Fin.snoc_castSucc (α := fun _ ↦ D) _ (iicPiEquiv D n x) ⟨k, hlt⟩).trans
            hxk.symm
        · simp only [ins, iicPiEquiv, iicFinEquiv, Equiv.piCongrLeft_symm_apply,
            Equiv.coe_fn_mk]
          exact Fin.snoc_last (α := fun _ ↦ D) _ (iicPiEquiv D n x)
      · rintro ⟨a, rfl⟩; exact hins_mem a
    rw [hbij, Finset.sum_image (fun a₁ _ a₂ _ h ↦ hins_inj h)]
    simp only [Pi.one_apply, mul_one]
    have hterm : ∀ a : D,
        ENNReal.ofReal (w (n + 2) (iicPiEquiv D (n + 1) (ins a))) =
          ENNReal.ofReal (w (n + 1 + 1) (Fin.snoc (iicPiEquiv D n x) a)) := fun a ↦ by
      simp [ins]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nonneg (n + 1 + 1) _), hw_snoc]
  have hQ_compat_le : ∀ {k M : ℕ} (hkM : k ≤ M),
      (Q M).map (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) hkM) = Q k := by
    intro k M hkM
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkM
    subst hd
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      exact Measure.map_id
    | succ d ih =>
      have hcomp : Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) (Nat.le_add_right k (d + 1)) =
          Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) (Nat.le_add_right k d) ∘
            Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) (k + d).le_succ :=
        (Preorder.frestrictLe₂_comp_frestrictLe₂ (π := fun _ : ℕ ↦ D) _ _).symm
      rw [hcomp, ← Measure.map_map .of_discrete .of_discrete]
      change ((Q (k + d + 1)).map
          (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) (k + d).le_succ)).map
        (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) (Nat.le_add_right k d)) = Q k
      rw [hQ_compat (k + d), ih]
  obtain ⟨ρ₀, hρ₀_prob, hρ₀_marg⟩ :=
    TauCeti.Measure.exists_map_frestrictLe_eq (X := fun _ : ℕ ↦ D) Q hQ_compat
  have hQ_lim : IsProjectiveLimit ρ₀ (inducedFamily (X := fun _ : ℕ ↦ D) Q) :=
    (isProjectiveLimit_nat_iff
      (isProjectiveMeasureFamily_inducedFamily Q fun _ _ hab ↦ hQ_compat_le hab) ρ₀).mpr
      fun n ↦ (hρ₀_marg n).trans (inducedFamily_Iic (X := fun _ : ℕ ↦ D) Q n).symm
  let _ : ∀ i : Finset ℕ, IsFiniteMeasure (inducedFamily (X := fun _ : ℕ ↦ D) Q i) := fun i ↦ by
    dsimp [inducedFamily]; infer_instance
  have hρ₀_exch : TauCeti.Probability.ExchangeableLaw ρ₀ := by
    refine TauCeti.Probability.ExchangeableLaw.intro fun π ↦ ?_
    refine IsProjectiveLimit.unique (P := inducedFamily (X := fun _ : ℕ ↦ D) Q)
      ((isProjectiveLimit_nat_iff
        (isProjectiveMeasureFamily_inducedFamily Q fun _ _ hab ↦ hQ_compat_le hab)
        (ρ₀.map (TauCeti.Probability.permReindex π))).mpr
        fun n ↦ ?_) hQ_lim
    let M : ℕ := n + (Finset.Iic n).sup π
    have hnM : n ≤ M := Nat.le_add_right n _
    have hπ_le : ∀ r ≤ n, π r ≤ M := fun r hr ↦
      (Finset.le_sup (f := π) (Finset.mem_Iic.mpr hr)).trans (Nat.le_add_left _ _)
    let f_emb : Fin (n + 1) ↪ Fin (M + 1) :=
      ⟨fun r ↦ ⟨π r.1, Nat.lt_succ_iff.mpr (hπ_le r.1 (Nat.lt_succ_iff.mp r.2))⟩,
        fun r₁ r₂ h ↦ Fin.ext (π.injective (Fin.mk.inj h))⟩
    let g_emb : Fin (n + 1) ↪ Fin (M + 1) :=
      Fin.castLEEmb (Nat.succ_le_succ hnM)
    let σ : Equiv.Perm (Fin (M + 1)) :=
      Equiv.extendSubtype ((Equiv.ofInjective g_emb g_emb.injective).symm.trans
        (Equiv.ofInjective f_emb f_emb.injective))
    have hσ : ∀ r : Fin (n + 1), σ (g_emb r) = f_emb r := fun r ↦ by
      have h1 := Equiv.extendSubtype_apply_of_mem
        ((Equiv.ofInjective g_emb g_emb.injective).symm.trans
          (Equiv.ofInjective f_emb f_emb.injective)) (g_emb r) ⟨r, rfl⟩
      simpa [Equiv.ofInjective_apply] using h1
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.map_apply (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ D) n)
        (MeasurableSet.singleton x),
      Measure.map_apply
        (Measurable.of_eval (f := TauCeti.Probability.permReindex π)
          fun k ↦ measurable_pi_apply (π k))
        ((Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ D) n) (MeasurableSet.singleton x)),
      inducedFamily_Iic (X := fun _ : ℕ ↦ D) Q n,
      ← hQ_compat_le hnM,
      Measure.map_apply .of_discrete (MeasurableSet.singleton x)]
    let g_proj : (∀ _ : Finset.Iic M, D) → (∀ _ : Finset.Iic n, D) := fun z r ↦
      z ⟨π r.1, Finset.mem_Iic.mpr (hπ_le r.1 (Finset.mem_Iic.mp r.2))⟩
    have hcomp : Preorder.frestrictLe (π := fun _ : ℕ ↦ D) n ∘
        TauCeti.Probability.permReindex π =
        g_proj ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ D) M := by
      ext ω r; rfl
    rw [← Set.preimage_comp, hcomp, Set.preimage_comp,
      ← Measure.map_apply (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ D) M)
        MeasurableSet.of_discrete,
      hρ₀_marg M, hQ_apply M, hQ_apply M]
    let act : (∀ _ : Finset.Iic M, D) ≃ (∀ _ : Finset.Iic M, D) :=
      (iicPiEquiv D M).trans ((Equiv.piCongrLeft (fun _ : Fin (M + 1) ↦ D) σ).trans
        (iicPiEquiv D M).symm)
    refine (Equiv.sum_comp act _).symm.trans (Finset.sum_congr rfl fun z _ ↦ ?_)
    have hw_act : w (M + 1) (iicPiEquiv D M (act z)) = w (M + 1) (iicPiEquiv D M z) := by
      have heq : iicPiEquiv D M (act z) = (iicPiEquiv D M z) ∘ σ.symm := by
        ext r; simp [act, Equiv.piCongrLeft]
      rw [heq]
      exact hw_perm (M + 1) σ.symm _
    have hmem_iff : act z ∈ g_proj ⁻¹' {x} ↔
        z ∈ Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) hnM ⁻¹' {x} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
      · have hr := congrFun h r
        have hσr : σ ⟨r.1, Nat.lt_succ_iff.mpr ((Finset.mem_Iic.mp r.2).trans hnM)⟩ =
            f_emb ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩ :=
          hσ ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩
        have hσ_symm : σ.symm (f_emb ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩) =
            ⟨r.1, Nat.lt_succ_iff.mpr ((Finset.mem_Iic.mp r.2).trans hnM)⟩ :=
          σ.symm_apply_eq.mpr hσr.symm
        have hact_r : act z ⟨π r.1, Finset.mem_Iic.mpr (hπ_le r.1 (Finset.mem_Iic.mp r.2))⟩ =
            z ⟨r.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp r.2).trans hnM)⟩ := by
          have := congrFun (show iicPiEquiv D M (act z) = (iicPiEquiv D M z) ∘ σ.symm by
            ext q; simp [act, Equiv.piCongrLeft])
              (f_emb ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩)
          dsimp only [Function.comp_apply] at this
          rw [hσ_symm] at this
          exact this
        simpa [g_proj, hact_r, Preorder.frestrictLe₂_apply] using hr
      · have hr := congrFun h r
        have hσr : σ ⟨r.1, Nat.lt_succ_iff.mpr ((Finset.mem_Iic.mp r.2).trans hnM)⟩ =
            f_emb ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩ :=
          hσ ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩
        have hσ_symm : σ.symm (f_emb ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩) =
            ⟨r.1, Nat.lt_succ_iff.mpr ((Finset.mem_Iic.mp r.2).trans hnM)⟩ :=
          σ.symm_apply_eq.mpr hσr.symm
        have hact_r : act z ⟨π r.1, Finset.mem_Iic.mpr (hπ_le r.1 (Finset.mem_Iic.mp r.2))⟩ =
            z ⟨r.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp r.2).trans hnM)⟩ := by
          have := congrFun (show iicPiEquiv D M (act z) = (iicPiEquiv D M z) ∘ σ.symm by
            ext q; simp [act, Equiv.piCongrLeft])
              (f_emb ⟨r.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp r.2)⟩)
          dsimp only [Function.comp_apply] at this
          rw [hσ_symm] at this
          exact this
        simpa [g_proj, hact_r, Preorder.frestrictLe₂_apply] using hr
    rw [hw_act]
    by_cases hz : z ∈ Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ D) hnM ⁻¹' {x}
    · have hz' : act z ∈ g_proj ⁻¹' {x} := hmem_iff.mpr hz
      simp [hz, hz']
    · have hz' : act z ∉ g_proj ⁻¹' {x} := fun h ↦ hz (hmem_iff.mp h)
      simp [hz, hz']
  let ρ : ProbabilityMeasure (ℕ → D) := ⟨ρ₀, hρ₀_prob⟩
  let π_mix : ProbabilityMeasure (ProbabilityMeasure D) :=
    TauCeti.Probability.deFinettiEquiv.symm ⟨ρ, hρ₀_exch⟩
  refine ⟨π_mix, fun n α ↦ ?_⟩
  rcases n with _ | k
  · have hα_eq : ∀ β : Fin 0 → D, β = α := fun β ↦ funext fun r ↦ Fin.elim0 r
    have hw0 : w 0 α = 1 := by
      have hs := hw_sum 0
      rw [Finset.sum_eq_single α] at hs
      · exact hs
      · intro β _ hβ; exact absurd (hα_eq β) hβ
      · intro hm; exact absurd (Finset.mem_univ α) hm
    simp [hw0, probReal_univ]
  · let x : ∀ _ : Finset.Iic k, D := (iicPiEquiv D k).symm α
    let s : Set (ℕ → D) := (Preorder.frestrictLe k) ⁻¹' {x}
    have hs_meas : MeasurableSet s :=
      (Preorder.measurable_frestrictLe k) (MeasurableSet.singleton x)
    have hρ_s : ρ₀ s = ENNReal.ofReal (w (k + 1) α) := by
      rw [← Measure.map_apply (Preorder.measurable_frestrictLe k) (MeasurableSet.singleton x),
        hρ₀_marg k, hQ_singleton k x]
      simp [x]
    have hbar : Measure.deFinettiBarycenter (π_mix : Measure (ProbabilityMeasure D)) = ρ₀ :=
      TauCeti.Probability.deFinettiBarycenter_deFinettiEquiv_symm ⟨ρ, hρ₀_exch⟩
    have hbar_s : ρ₀ s =
        ∫⁻ q : ProbabilityMeasure D,
          (Measure.infinitePi fun _ : ℕ ↦ (q : Measure D)) s
            ∂(π_mix : Measure (ProbabilityMeasure D)) := by
      rw [← hbar]
      exact Measure.deFinettiBarycenter_apply _ hs_meas
    let I : Finset ℕ := (Finset.univ : Finset (Finset.Iic k)).image Subtype.val
    let t : ℕ → Set D := fun r ↦ if hr : r ≤ k then {x ⟨r, Finset.mem_Iic.mpr hr⟩} else Set.univ
    have hs_pi : s = Set.pi (I : Set ℕ) t := by
      ext ω
      simp only [s, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, I,
        Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        t]
      refine ⟨fun h r ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
      · rw [dite_eq_left (Finset.mem_Iic.mp r.2)]; exact congrFun h r
      · have hr := h r; rw [dite_eq_left (Finset.mem_Iic.mp r.2)] at hr; exact hr
    have hinf_pi : ∀ q : ProbabilityMeasure D,
        (Measure.infinitePi fun _ : ℕ ↦ (q : Measure D)) s =
          ENNReal.ofReal (∏ r : Fin (k + 1), ((q : Measure D) {α r}).toReal) := fun q ↦ by
      rw [hs_pi, Measure.infinitePi_pi _ fun r _ ↦ by
        dsimp [t]; split_ifs
        · exact MeasurableSet.singleton _
        · exact MeasurableSet.univ]
      have hprod : ∏ r ∈ I, (q : Measure D) (t r) =
          ∏ r : Fin (k + 1), (q : Measure D) {α r} := by
        refine (Finset.prod_nbij (fun r : Fin (k + 1) ↦ r.1)
          (fun r _ ↦ Finset.mem_image.mpr
            ⟨⟨r.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp r.2)⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun r hr ↦ by
            obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hr
            exact ⟨⟨m, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp hm)⟩, Finset.mem_univ _, rfl⟩)
          (fun r _ ↦ ?_)).symm
        dsimp [t]
        rw [dite_eq_left (Nat.lt_succ_iff.mp r.2)]
        congr 1
      rw [hprod, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hint_bdd : Integrable (fun q : ProbabilityMeasure D ↦
        ∏ r : Fin (k + 1), ((q : Measure D) {α r}).toReal)
        (π_mix : Measure (ProbabilityMeasure D)) := by
      refine Integrable.of_bound ?_ 1 (.of_forall fun q ↦ ?_)
      · refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦ ?_
        exact (((Measure.measurable_coe (MeasurableSet.singleton (α r))).comp
          measurable_subtype_coe).ennreal_toReal).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
        induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
        | empty => simp
        | insert r s hr ih =>
          rw [Finset.prod_insert hr]
          have hle : (q : Measure D) {α r} ≤ 1 := prob_le_one
          have hr1 : ((q : Measure D) {α r}).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ hle)
          calc ((q : Measure D) {α r}).toReal * ∏ x ∈ s, ((q : Measure D) {α x}).toReal
              ≤ 1 * ∏ x ∈ s, ((q : Measure D) {α x}).toReal :=
                mul_le_mul_of_nonneg_right hr1 (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
            _ = ∏ x ∈ s, ((q : Measure D) {α x}).toReal := one_mul _
            _ ≤ 1 := ih
    rw [hρ_s] at hbar_s
    simp_rw [hinf_pi] at hbar_s
    rw [← ofReal_integral_eq_lintegral_ofReal hint_bdd
      (.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)] at hbar_s
    exact (ENNReal.ofReal_eq_ofReal_iff (hw_nonneg (k + 1) α)
      (integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).mp hbar_s

end ClassicalDeFinettiWeights

/-! ### Multinomial empirical-frequency concentration and simplex moment positivity -/

section PolynomialPositivity

/-- Total probability mass of the `n`-fold multinomial distribution on `Fin n → Fin d` is `1`. -/
theorem multinomial_prob_sum {d : ℕ} (p : Fin d → ℝ) (hp_sum : ∑ j : Fin d, p j = 1) (n : ℕ) :
    ∑ γ : Fin n → Fin d, (∏ r : Fin n, p (γ r)) = 1 := by
  have h1 : (∏ _ : Fin n, ∑ j : Fin d, p j) = ∑ γ : Fin n → Fin d, ∏ r : Fin n, p (γ r) :=
    Fintype.prod_sum fun (_ : Fin n) j ↦ p j
  rw [← h1, hp_sum, Finset.prod_const_one]

private lemma multinomial_single_coord {d : ℕ} (p : Fin d → ℝ) (hp_sum : ∑ j : Fin d, p j = 1)
    {n : ℕ} (r₀ : Fin n) (j₀ : Fin d) :
    ∑ γ : Fin n → Fin d, (∏ r : Fin n, p (γ r)) * (if γ r₀ = j₀ then (1 : ℝ) else 0) = p j₀ := by
  let f : Fin n → Fin d → ℝ := fun r j ↦
    if r = r₀ then (if j = j₀ then p j else 0) else p j
  have h1 : (∏ r : Fin n, ∑ j : Fin d, f r j) = ∑ γ : Fin n → Fin d, ∏ r : Fin n, f r (γ r) :=
    Fintype.prod_sum f
  have hterm : ∀ γ : Fin n → Fin d,
      (∏ r : Fin n, f r (γ r)) =
        (∏ r : Fin n, p (γ r)) * (if γ r₀ = j₀ then (1 : ℝ) else 0) := fun γ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hprod_eq : (∏ r ∈ Finset.univ.erase r₀, f r (γ r)) =
        ∏ r ∈ Finset.univ.erase r₀, p (γ r) :=
      Finset.prod_congr rfl fun r hr ↦ by
        simp [f, Finset.ne_of_mem_erase hr]
    rw [hprod_eq]
    by_cases hγ : γ r₀ = j₀ <;> simp [f, hγ]
  simp_rw [hterm] at h1
  rw [← h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  have h0 : ∑ j : Fin d, f r₀ j = p j₀ := by simp [f]
  have hrest : (∏ r ∈ Finset.univ.erase r₀, ∑ j : Fin d, f r j) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by simp [f, Finset.ne_of_mem_erase hr, hp_sum]
  rw [h0, hrest, mul_one]

private lemma multinomial_two_coord {d : ℕ} (p : Fin d → ℝ) (hp_sum : ∑ j : Fin d, p j = 1)
    {n : ℕ} {r₀ r₁ : Fin n} (hne : r₀ ≠ r₁) (j₀ : Fin d) :
    ∑ γ : Fin n → Fin d,
      (∏ r : Fin n, p (γ r)) * (if γ r₀ = j₀ then (1 : ℝ) else 0) *
        (if γ r₁ = j₀ then (1 : ℝ) else 0) = (p j₀) ^ 2 := by
  let f : Fin n → Fin d → ℝ := fun r j ↦
    if r = r₀ ∨ r = r₁ then (if j = j₀ then p j else 0) else p j
  have h1 : (∏ r : Fin n, ∑ j : Fin d, f r j) = ∑ γ : Fin n → Fin d, ∏ r : Fin n, f r (γ r) :=
    Fintype.prod_sum f
  have hterm : ∀ γ : Fin n → Fin d,
      (∏ r : Fin n, f r (γ r)) =
        (∏ r : Fin n, p (γ r)) * (if γ r₀ = j₀ then (1 : ℝ) else 0) *
          (if γ r₁ = j₀ then (1 : ℝ) else 0) := fun γ ↦ by
    have hr₁_mem : r₁ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₁⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase (Finset.univ.erase r₀) _ hr₁_mem,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase (Finset.univ.erase r₀) _ hr₁_mem]
    have hprod_eq : (∏ r ∈ (Finset.univ.erase r₀).erase r₁, f r (γ r)) =
        ∏ r ∈ (Finset.univ.erase r₀).erase r₁, p (γ r) :=
      Finset.prod_congr rfl fun r hr ↦ by
        have h1' : r ≠ r₁ := (Finset.mem_erase.mp hr).1
        have h0' : r ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [f, h0', h1']
    rw [hprod_eq]
    by_cases hγ0 : γ r₀ = j₀ <;> by_cases hγ1 : γ r₁ = j₀ <;>
      simp [f, hγ0, hγ1]
  simp_rw [hterm] at h1
  have hr₁_mem : r₁ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₁⟩
  rw [← h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.mul_prod_erase (Finset.univ.erase r₀) _ hr₁_mem]
  have h0 : ∑ j : Fin d, f r₀ j = p j₀ := by simp [f]
  have h1' : ∑ j : Fin d, f r₁ j = p j₀ := by simp [f]
  have hrest : (∏ r ∈ (Finset.univ.erase r₀).erase r₁, ∑ j : Fin d, f r j) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      have ha : r ≠ r₁ := (Finset.mem_erase.mp hr).1
      have hb : r ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [f, ha, hb, hp_sum]
  rw [h0, h1', hrest]; ring

/-- Mean squared deviation of the empirical frequency of `j₀` in `n` i.i.d. draws from `p` on the
standard simplex is bounded by `1 / n`. -/
theorem multinomial_emp_sq_bound {d : ℕ} (p : Fin d → ℝ) (hp0 : ∀ j, 0 ≤ p j)
    (hp_sum : ∑ j : Fin d, p j = 1) (n : ℕ) (hn : 0 < n) (j₀ : Fin d) :
    ∑ γ : Fin n → Fin d,
      (∏ r : Fin n, p (γ r)) *
        (((Finset.univ.filter fun r : Fin n ↦ γ r = j₀).card : ℝ) / n - p j₀) ^ 2 ≤
      1 / (n : ℝ) := by
  let ind : (Fin n → Fin d) → Fin n → ℝ := fun γ r ↦ if γ r = j₀ then 1 else 0
  have hcard : ∀ γ : Fin n → Fin d,
      ((Finset.univ.filter fun r : Fin n ↦ γ r = j₀).card : ℝ) = ∑ r : Fin n, ind γ r := fun γ ↦ by
    simp [ind]
  have hmean : ∑ γ : Fin n → Fin d, (∏ r : Fin n, p (γ r)) * (∑ r : Fin n, ind γ r) =
      (n : ℝ) * p j₀ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ ↦ multinomial_single_coord p hp_sum r j₀]
    simp
  have hsec : ∑ γ : Fin n → Fin d, (∏ r : Fin n, p (γ r)) * (∑ r : Fin n, ind γ r) ^ 2 =
      (n : ℝ) * p j₀ + ((n : ℝ) * ((n : ℝ) - 1)) * (p j₀) ^ 2 := by
    have hsq_exp : ∀ γ : Fin n → Fin d,
        (∑ r : Fin n, ind γ r) ^ 2 =
          (∑ r : Fin n, ind γ r) +
            ∑ r₀ : Fin n, ∑ r₁ ∈ Finset.univ.erase r₀, ind γ r₀ * ind γ r₁ := fun γ ↦ by
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      congr 1
      by_cases hγ : γ r₀ = j₀ <;> simp [ind, hγ]
    simp_rw [hsq_exp, mul_add, Finset.sum_add_distrib, hmean]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner_sum : ∀ r₀ : Fin n,
        (∑ x : Fin n → Fin d, ∑ r₁ ∈ Finset.univ.erase r₀,
          (∏ r : Fin n, p (x r)) * (ind x r₀ * ind x r₁)) =
          ((n : ℝ) - 1) * (p j₀) ^ 2 := by
      intro r₀
      rw [Finset.sum_comm]
      have hterm : ∀ r₁ ∈ Finset.univ.erase r₀,
          (∑ x : Fin n → Fin d, (∏ r : Fin n, p (x r)) * (ind x r₀ * ind x r₁)) =
            (p j₀) ^ 2 := by
        intro r₁ hr₁
        have hne : r₀ ≠ r₁ := (Finset.mem_erase.mp hr₁).1.symm
        simp_rw [← mul_assoc]
        exact multinomial_two_coord p hp_sum hne j₀
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    have houter : (∑ r₀ : Fin n, ∑ x : Fin n → Fin d, ∑ r₁ ∈ Finset.univ.erase r₀,
        (∏ r : Fin n, p (x r)) * (ind x r₀ * ind x r₁)) =
        ∑ _r₀ : Fin n, ((n : ℝ) - 1) * (p j₀) ^ 2 :=
      Finset.sum_congr rfl fun r₀ _ ↦ hinner_sum r₀
    rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar : ∑ γ : Fin n → Fin d,
      (∏ r : Fin n, p (γ r)) *
        (((Finset.univ.filter fun r : Fin n ↦ γ r = j₀).card : ℝ) / n - p j₀) ^ 2 =
      p j₀ * (1 - p j₀) / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hterm : ∀ γ : Fin n → Fin d,
        (∏ r : Fin n, p (γ r)) *
          (((Finset.univ.filter fun r : Fin n ↦ γ r = j₀).card : ℝ) / n - p j₀) ^ 2 =
          (1 / (n : ℝ) ^ 2) * ((∏ r : Fin n, p (γ r)) * (∑ r : Fin n, ind γ r) ^ 2) -
            (2 * p j₀ / (n : ℝ)) * ((∏ r : Fin n, p (γ r)) * (∑ r : Fin n, ind γ r)) +
            (p j₀) ^ 2 * (∏ r : Fin n, p (γ r)) := fun γ ↦ by
      rw [hcard γ]; field_simp [hn_ne]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsec, hmean, multinomial_prob_sum p hp_sum n]
    field_simp [hn_ne]; ring
  rw [hvar]
  have hp_le1 : p j₀ ≤ 1 := hp_sum ▸ Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ j₀)
  have hnum : p j₀ * (1 - p j₀) ≤ 1 := by nlinarith [hp0 j₀]
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)

/-- **Simplex moment-positivity theorem**: if `p : Ω → Fin d → ℝ` takes values in the standard
simplex almost surely under a probability measure `μ` and
`∫ ω, (∏ r, p ω (γ r)) * (∑ j, c j * p ω j) ∂μ ≥ 0`
for every `n : ℕ` and `γ : Fin n → Fin d`, then `∑ j, c j * p ω j ≥ 0` for `μ`-almost every `ω`. -/
theorem ae_nonneg_linear_of_moment_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (p : Ω → Fin d → ℝ)
    (hp_meas : ∀ j : Fin d, Measurable fun ω ↦ p ω j)
    (hp0 : ∀ ω j, 0 ≤ p ω j) (hp_sum : ∀ ω, ∑ j : Fin d, p ω j = 1)
    (c : Fin d → ℝ)
    (hmom : ∀ (n : ℕ) (γ : Fin n → Fin d),
      0 ≤ ∫ ω, (∏ r : Fin n, p ω (γ r)) * (∑ j : Fin d, c j * p ω j) ∂μ) :
    ∀ᵐ ω ∂μ, 0 ≤ ∑ j : Fin d, c j * p ω j := by
  let Φ : Ω → ℝ := fun ω ↦ ∑ j : Fin d, c j * p ω j
  let h : Ω → ℝ := fun ω ↦ max (-Φ ω) 0
  let M : ℝ := ∑ j : Fin d, |c j|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp_le1 : ∀ ω j, p ω j ≤ 1 := fun ω j ↦
    hp_sum ω ▸ Finset.single_le_sum (fun k _ ↦ hp0 ω k) (Finset.mem_univ j)
  have hΦ_bdd : ∀ ω, |Φ ω| ≤ M := fun ω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hp0 ω j)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hp_le1 ω j))
  have hΦ_meas : Measurable Φ :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hp_meas j)
  have hh_meas : Measurable h := (hΦ_meas.neg).max measurable_const
  have h_bound : ∀ (N : ℕ), 0 < N →
      0 ≤ ∫ ω, h ω * Φ ω ∂μ + (M * (M + 1)) / Real.sqrt N := by
    intro N hN
    let emp : (Fin N → Fin d) → ℝ := fun γ ↦
      ∑ j : Fin d, c j * (((Finset.univ.filter fun r : Fin N ↦ γ r = j).card : ℝ) / N)
    let ψ : (Fin N → Fin d) → ℝ := fun γ ↦ max (-emp γ) 0
    let B : Ω → ℝ := fun ω ↦ ∑ γ : Fin N → Fin d, (∏ r : Fin N, p ω (γ r)) * ψ γ
    have hB_meas : Measurable B :=
      Finset.measurable_sum Finset.univ fun γ _ ↦
        (Finset.measurable_prod Finset.univ fun r _ ↦ hp_meas (γ r)).mul measurable_const
    have hint_term : ∀ γ : Fin N → Fin d,
        Integrable (fun ω ↦ (∏ r : Fin N, p ω (γ r)) * Φ ω) μ := fun γ ↦ by
      have hmeas_term : AEStronglyMeasurable (fun ω ↦ (∏ r : Fin N, p ω (γ r)) * Φ ω) μ :=
        ((Finset.measurable_prod Finset.univ fun r _ ↦ hp_meas (γ r)).mul
          hΦ_meas).aestronglyMeasurable
      refine Integrable.of_bound hmeas_term M (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ hp0 ω (γ r))]
      have hprod1 : (∏ r : Fin N, p ω (γ r)) ≤ 1 := by
        calc (∏ r : Fin N, p ω (γ r))
            ≤ ∑ γ' : Fin N → Fin d, (∏ r : Fin N, p ω (γ' r)) :=
              Finset.single_le_sum (fun γ' _ ↦ Finset.prod_nonneg fun r _ ↦ hp0 ω (γ' r))
                (Finset.mem_univ γ)
          _ = 1 := multinomial_prob_sum (p ω) (hp_sum ω) N
      calc (∏ r : Fin N, p ω (γ r)) * |Φ ω| ≤ 1 * M :=
            mul_le_mul hprod1 (hΦ_bdd ω) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    have hBΦ_nonneg : 0 ≤ ∫ ω, B ω * Φ ω ∂μ := by
      have heq : (fun ω ↦ B ω * Φ ω) =
          fun ω ↦ ∑ γ : Fin N → Fin d, ψ γ * ((∏ r : Fin N, p ω (γ r)) * Φ ω) := by
        ext ω; simp only [B, Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ ↦ by ring
      have hint_sum : ∀ (S : Finset (Fin N → Fin d)),
          Integrable (fun ω ↦ ∑ γ ∈ S, ψ γ * ((∏ r : Fin N, p ω (γ r)) * Φ ω)) μ ∧
            ∫ ω, ∑ γ ∈ S, ψ γ * ((∏ r : Fin N, p ω (γ r)) * Φ ω) ∂μ =
              ∑ γ ∈ S, ∫ ω, ψ γ * ((∏ r : Fin N, p ω (γ r)) * Φ ω) ∂μ := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert γ S hγ ih =>
          simp_rw [Finset.sum_insert hγ]
          exact ⟨((hint_term γ).const_mul (ψ γ)).add ih.1, by
            rw [integral_add ((hint_term γ).const_mul (ψ γ)) ih.1, ih.2]⟩
      rw [heq, (hint_sum Finset.univ).2]
      refine Finset.sum_nonneg fun γ _ ↦ ?_
      rw [integral_const_mul]
      exact mul_nonneg (le_max_right _ _) (hmom N γ)
    have hB_close : ∀ ω, |B ω - h ω| ≤ (M + 1) / Real.sqrt N := fun ω ↦ by
      have hdecomp : B ω - h ω =
          ∑ γ : Fin N → Fin d, (∏ r : Fin N, p ω (γ r)) * (ψ γ - h ω) := by
        dsimp [B]
        have hh1 : h ω = (∑ γ : Fin N → Fin d, (∏ r : Fin N, p ω (γ r))) * h ω := by
          rw [multinomial_prob_sum (p ω) (hp_sum ω) N, one_mul]
        conv_lhs => rw [hh1]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hdecomp]
      have hlip : ∀ γ : Fin N → Fin d, |ψ γ - h ω| ≤
          ∑ j : Fin d, |c j| *
            |((Finset.univ.filter fun r : Fin N ↦ γ r = j).card : ℝ) / N - p ω j| := by
        intro γ
        have h1 : |ψ γ - h ω| ≤ |emp γ - Φ ω| := by
          calc |ψ γ - h ω|
              = |max (-emp γ) 0 - max (-Φ ω) 0| := rfl
            _ ≤ |-emp γ - -Φ ω| := abs_max_sub_max_le_abs (-emp γ) (-Φ ω) 0
            _ = |emp γ - Φ ω| := by
                rw [show -emp γ - -Φ ω = -(emp γ - Φ ω) by ring, abs_neg]
        refine h1.trans ?_
        have hdiff : emp γ - Φ ω =
            ∑ j : Fin d, c j *
              (((Finset.univ.filter fun r : Fin N ↦ γ r = j).card : ℝ) / N - p ω j) := by
          dsimp [emp, Φ]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdiff]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
      calc |∑ γ : Fin N → Fin d, (∏ r : Fin N, p ω (γ r)) * (ψ γ - h ω)|
          ≤ ∑ γ : Fin N → Fin d, (∏ r : Fin N, p ω (γ r)) * |ψ γ - h ω| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun γ _ ↦ by
                rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ hp0 ω (γ r))])
        _ ≤ ∑ γ : Fin N → Fin d, (∏ r : Fin N, p ω (γ r)) *
              ∑ j : Fin d, |c j| *
                |((Finset.univ.filter fun r : Fin N ↦ γ r = j).card : ℝ) / N - p ω j| :=
            Finset.sum_le_sum fun γ _ ↦
              mul_le_mul_of_nonneg_left (hlip γ) (Finset.prod_nonneg fun r _ ↦ hp0 ω (γ r))
        _ = ∑ j : Fin d, |c j| *
              ∑ γ : Fin N → Fin d, (∏ r : Fin N, p ω (γ r)) *
                |((Finset.univ.filter fun r : Fin N ↦ γ r = j).card : ℝ) / N - p ω j| := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            refine Finset.sum_congr rfl fun γ _ ↦ by ring
        _ ≤ ∑ j : Fin d, |c j| * (1 / Real.sqrt N) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            let w : (Fin N → Fin d) → ℝ := fun γ ↦ ∏ r : Fin N, p ω (γ r)
            let a : (Fin N → Fin d) → ℝ := fun γ ↦
              |((Finset.univ.filter fun r : Fin N ↦ γ r = j).card : ℝ) / N - p ω j|
            have hw0 : ∀ γ, 0 ≤ w γ := fun γ ↦ Finset.prod_nonneg fun r _ ↦ hp0 ω (γ r)
            have hw1 : ∑ γ, w γ = 1 := multinomial_prob_sum (p ω) (hp_sum ω) N
            have hcs_sq : (∑ γ, w γ * a γ) ^ 2 ≤ ∑ γ, w γ * (a γ) ^ 2 := by
              have hnonneg : 0 ≤ ∑ γ, ∑ γ', w γ * w γ' * (a γ - a γ') ^ 2 :=
                Finset.sum_nonneg fun γ _ ↦ Finset.sum_nonneg fun γ' _ ↦
                  mul_nonneg (mul_nonneg (hw0 γ) (hw0 γ')) (sq_nonneg _)
              have hexp : ∑ γ, ∑ γ', w γ * w γ' * (a γ - a γ') ^ 2 =
                  2 * (∑ γ, w γ * (a γ) ^ 2) - 2 * (∑ γ, w γ * a γ) ^ 2 := by
                have hinner : ∀ γ, ∑ γ', w γ * w γ' * (a γ - a γ') ^ 2 =
                    w γ * (a γ) ^ 2 * (∑ γ', w γ') - 2 * (w γ * a γ) * (∑ γ', w γ' * a γ') +
                      w γ * (∑ γ', w γ' * (a γ') ^ 2) := fun γ ↦ by
                  simp_rw [Finset.mul_sum]
                  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun γ' _ ↦ by ring
                simp_rw [hinner, hw1, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.sum_mul, ← Finset.mul_sum, hw1]
                ring
              linarith
            have hvar := multinomial_emp_sq_bound (p ω) (hp0 ω) (hp_sum ω) N hN j
            have hsq_le : (∑ γ, w γ * a γ) ^ 2 ≤ (1 / Real.sqrt N) ^ 2 := by
              have h1 : (1 / Real.sqrt N) ^ 2 = 1 / (N : ℝ) := by
                rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
              rw [h1]
              refine hcs_sq.trans (le_of_eq_of_le ?_ hvar)
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              dsimp [w, a]
              rw [sq_abs]
            have hnonneg_sum : 0 ≤ ∑ γ, w γ * a γ :=
              Finset.sum_nonneg fun γ _ ↦ mul_nonneg (hw0 γ) (abs_nonneg _)
            have hnonneg_rhs : 0 ≤ 1 / Real.sqrt N := by positivity
            nlinarith
        _ = M / Real.sqrt N := by dsimp [M]; rw [← Finset.sum_mul, mul_one_div]
        _ ≤ (M + 1) / Real.sqrt N :=
            div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hB_bdd : ∀ ω, |B ω| ≤ M + (M + 1) / Real.sqrt N := fun ω ↦ by
      have hh_le : |h ω| ≤ M := by
        have h0 : 0 ≤ h ω := le_max_right _ _
        rw [abs_of_nonneg h0]
        exact max_le ((neg_le_abs _).trans (hΦ_bdd ω)) hM0
      have htri : |B ω| ≤ |B ω - h ω| + |h ω| := by
        simpa using abs_add_le (B ω - h ω) (h ω)
      linarith [hB_close ω]
    have hint_BΦ : Integrable (fun ω ↦ B ω * Φ ω) μ :=
      Integrable.of_bound (hB_meas.mul hΦ_meas).aestronglyMeasurable
        ((M + (M + 1) / Real.sqrt N) * M) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hB_bdd ω) (hΦ_bdd ω) (abs_nonneg _) (by positivity))
    have hint_hΦ : Integrable (fun ω ↦ h ω * Φ ω) μ :=
      Integrable.of_bound (hh_meas.mul hΦ_meas).aestronglyMeasurable (M * M) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hh_le : |h ω| ≤ M := by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le ((neg_le_abs _).trans (hΦ_bdd ω)) hM0
        exact mul_le_mul hh_le (hΦ_bdd ω) (abs_nonneg _) hM0)
    have hdiff_int : ∫ ω, B ω * Φ ω ∂μ - ∫ ω, h ω * Φ ω ∂μ ≤ (M * (M + 1)) / Real.sqrt N := by
      rw [← integral_sub hint_BΦ hint_hΦ]
      refine (integral_mono (hint_BΦ.sub hint_hΦ)
        (integrable_const ((M * (M + 1)) / Real.sqrt N)) fun ω ↦ ?_).trans (by simp)
      calc B ω * Φ ω - h ω * Φ ω
          ≤ |B ω * Φ ω - h ω * Φ ω| := le_abs_self _
        _ = |(B ω - h ω) * Φ ω| := by ring_nf
        _ = |B ω - h ω| * |Φ ω| := abs_mul _ _
        _ ≤ ((M + 1) / Real.sqrt N) * M :=
            mul_le_mul (hB_close ω) (hΦ_bdd ω) (abs_nonneg _) (by positivity)
        _ = (M * (M + 1)) / Real.sqrt N := by ring
    linarith
  have hneg_id : (fun ω ↦ h ω * Φ ω) = fun ω ↦ -(h ω) ^ 2 := funext fun ω ↦ by
    dsimp [h]; rcases le_total 0 (-Φ ω) with hle | hle
    · rw [max_eq_left hle]; ring
    · rw [max_eq_right hle]; ring
  have hsq_zero : ∫ ω, (h ω) ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun ω ↦ sq_nonneg _)
    by_contra hgt; push Not at hgt
    obtain ⟨N, hN⟩ := exists_nat_gt (((M * (M + 1)) / (∫ ω, (h ω) ^ 2 ∂μ)) ^ 2)
    have hN1 : 0 < N + 1 := Nat.succ_pos N
    have hsqrt : (M * (M + 1)) / (∫ ω, (h ω) ^ 2 ∂μ) < Real.sqrt (N + 1 : ℕ) := by
      have h1 : ((M * (M + 1)) / (∫ ω, (h ω) ^ 2 ∂μ)) ^ 2 < ((N + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (M * (M + 1)) / (∫ ω, (h ω) ^ 2 ∂μ))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have hsmall : (M * (M + 1)) / Real.sqrt (N + 1 : ℕ) < ∫ ω, (h ω) ^ 2 ∂μ := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1))]
      rw [div_lt_iff₀ hgt] at hsqrt
      linarith
    have hb := h_bound (N + 1) hN1
    rw [hneg_id, integral_neg] at hb
    linarith
  have hh_sq_int : Integrable (fun ω ↦ (h ω) ^ 2) μ :=
    Integrable.of_bound (hh_meas.pow_const 2).aestronglyMeasurable (M ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hh_le : h ω ≤ M := max_le ((neg_le_abs _).trans (hΦ_bdd ω)) hM0
      exact pow_le_pow_left₀ (le_max_right _ _) hh_le 2)
  have hae_sq := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (h ω)) hh_sq_int).mp hsq_zero
  filter_upwards [hae_sq] with ω hω
  have hh0 : h ω = 0 := sq_eq_zero_iff.mp hω
  dsimp [h] at hh0
  have hle0 : -Φ ω ≤ 0 := (max_eq_right_iff).mp hh0
  linarith

end PolynomialPositivity

end PaperLib.Optimization.StateSpace
