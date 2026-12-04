module

public import PaperLib.Analysis.BanachLocalTheory.SymmetricStable
public import PaperLib.Analysis.BanachLocalTheory.TypeCotype
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic

import PaperLib.Analysis.BanachLocalTheory.Kahane
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Maurey--Pisier Interior Type Embeddings (`1 < p < 2`)

Combining the symmetric `p`-stable laws and `L¹` concentration from `SymmetricStable` with
Gaussian sign-symmetry, Hahn--Banach, and Kahane's `R₁ ≥ (1 / √2) R₂` bound, this module proves:

- `TauCeti.exists_piLp_embedding_of_not_hasType`: whenever a normed space `X` over `𝕜 = ℝ` or `ℂ`
  fails to have Rademacher type `p` (`1 < p < 2`) for every constant `C`, the finite-dimensional
  space `PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)` embeds `(1 ± ε)`-isometrically into `X`
  for every `n : ℕ` and `ε > 0`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set Topology
open PaperLib.BanachLocalTheory
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Rademacher lower bound for `𝔼[‖Z‖]` -/

section RademacherLowerBound

private lemma integral_gaussianReal_eq_half_abs {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    ∫ g : ℝ, f g ∂(gaussianReal 0 1) =
      𝔼 ε : ℤˣ, ∫ g : ℝ, f ((ε : ℝ) * |g|) ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  have hneg_mp : MeasurePreserving (fun g : ℝ ↦ -g) γ γ :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have h0 : γ {0} = 0 :=
    (gaussianReal_absolutelyContinuous (μ := 0) one_ne_zero) (by simp)
  have hfneg : Integrable (fun g ↦ f (-g)) γ := hneg_mp.integrable_comp_of_integrable hf
  have hpos_eq : ∫ g, f |g| ∂γ = 2 * ∫ g in Ici (0 : ℝ), f g ∂γ := by
    have habs_int : Integrable (fun g ↦ f |g|) γ := by
      have h1 : IntegrableOn (fun g ↦ f |g|) (Ici 0) γ :=
        hf.integrableOn.congr_fun (fun g hg ↦ by rw [abs_of_nonneg hg]) measurableSet_Ici
      have h2 : IntegrableOn (fun g ↦ f |g|) (Ici 0)ᶜ γ :=
        hfneg.integrableOn.congr_fun (fun g hg ↦ by
          rw [Set.mem_compl_iff, Set.mem_Ici, not_le] at hg
          rw [abs_of_neg hg]) measurableSet_Ici.compl
      exact integrableOn_univ.1 (union_compl_self (Ici (0 : ℝ)) ▸ h1.union h2)
    rw [← integral_add_compl (measurableSet_Ici (a := (0 : ℝ))) habs_int]
    have hIci : ∫ g in Ici (0 : ℝ), f |g| ∂γ = ∫ g in Ici (0 : ℝ), f g ∂γ :=
      setIntegral_congr_fun measurableSet_Ici fun g hg ↦ by rw [abs_of_nonneg hg]
    have hIio : ∫ g in (Ici (0 : ℝ))ᶜ, f |g| ∂γ = ∫ g in Ici (0 : ℝ), f g ∂γ := by
      have h1 : ∫ g in (Ici (0 : ℝ))ᶜ, f |g| ∂γ = ∫ g in Iio (0 : ℝ), f (-g) ∂γ := by
        rw [compl_Ici]
        exact setIntegral_congr_fun measurableSet_Iio fun g hg ↦ by rw [abs_of_neg hg]
      rw [h1]
      have h2 : ∫ g in Iio (0 : ℝ), f (-g) ∂γ = ∫ g in Set.Ioi (0 : ℝ), f g ∂γ := by
        have hpre : Iio (0 : ℝ) = (fun g : ℝ ↦ -g) ⁻¹' Set.Ioi (0 : ℝ) := by ext g; simp
        rw [hpre]
        exact hneg_mp.setIntegral_preimage_emb measurableEmbedding_neg f (Set.Ioi (0 : ℝ))
      rw [h2]
      refine setIntegral_congr_set ?_
      have hdiff : Ici (0 : ℝ) = Set.Ioi (0 : ℝ) ∪ {0} := Ioi_union_left.symm
      rw [hdiff, ae_eq_set]
      refine ⟨measure_mono_null (by intro x hx; exact hx.2 (Or.inl hx.1)) measure_empty, ?_⟩
      refine measure_mono_null (fun x hx ↦ ?_) h0
      rcases hx.1 with h | h
      · exact (hx.2 h).elim
      · exact h
    rw [hIci, hIio]; ring
  have hneg_eq : ∫ g, f (-|g|) ∂γ = 2 * ∫ g in (Ici (0 : ℝ))ᶜ, f g ∂γ := by
    have habs_int : Integrable (fun g ↦ f (-|g|)) γ := by
      have h1 : IntegrableOn (fun g ↦ f (-|g|)) (Ici 0) γ :=
        hfneg.integrableOn.congr_fun (fun g hg ↦ by rw [abs_of_nonneg hg]) measurableSet_Ici
      have h2 : IntegrableOn (fun g ↦ f (-|g|)) (Ici 0)ᶜ γ :=
        hf.integrableOn.congr_fun (fun g hg ↦ by
          rw [Set.mem_compl_iff, Set.mem_Ici, not_le] at hg
          rw [abs_of_neg hg, neg_neg]) measurableSet_Ici.compl
      exact integrableOn_univ.1 (union_compl_self (Ici (0 : ℝ)) ▸ h1.union h2)
    rw [← integral_add_compl (measurableSet_Ici (a := (0 : ℝ))) habs_int]
    have hIio : ∫ g in (Ici (0 : ℝ))ᶜ, f (-|g|) ∂γ = ∫ g in (Ici (0 : ℝ))ᶜ, f g ∂γ :=
      setIntegral_congr_fun measurableSet_Ici.compl fun g hg ↦ by
        rw [Set.mem_compl_iff, Set.mem_Ici, not_le] at hg
        rw [abs_of_neg hg, neg_neg]
    have hIci : ∫ g in Ici (0 : ℝ), f (-|g|) ∂γ = ∫ g in (Ici (0 : ℝ))ᶜ, f g ∂γ := by
      have h1 : ∫ g in Ici (0 : ℝ), f (-|g|) ∂γ = ∫ g in Ici (0 : ℝ), f (-g) ∂γ :=
        setIntegral_congr_fun measurableSet_Ici fun g hg ↦ by rw [abs_of_nonneg hg]
      rw [h1, compl_Ici]
      have h2 : ∫ g in Ici (0 : ℝ), f (-g) ∂γ = ∫ g in Iic (0 : ℝ), f g ∂γ := by
        have hpre : Ici (0 : ℝ) = (fun g : ℝ ↦ -g) ⁻¹' Iic (0 : ℝ) := by ext g; simp
        rw [hpre]
        exact hneg_mp.setIntegral_preimage_emb measurableEmbedding_neg f (Iic (0 : ℝ))
      rw [h2]
      refine setIntegral_congr_set ?_
      have hdiff : Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} := Iio_union_right.symm
      rw [hdiff, ae_eq_set]
      refine ⟨?_, measure_mono_null (by intro x hx; exact hx.2 (Or.inl hx.1)) measure_empty⟩
      refine measure_mono_null (fun x hx ↦ ?_) h0
      rcases hx.1 with h | h
      · exact (hx.2 h).elim
      · exact h
    rw [hIci, hIio]; ring
  rw [Fintype.expect_eq_sum_div_card]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have hcard : (Fintype.card ℤˣ : ℝ) = 2 := by norm_num
  rw [huniv, hcard, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_one_mul]
  rw [hpos_eq, hneg_eq, ← mul_add, integral_add_compl measurableSet_Ici hf]
  ring

/-- Product sign-symmetry identity for `m` i.i.d. standard Gaussians. -/
private lemma integral_pi_gaussianReal_eq_expect_abs :
    ∀ {m : ℕ} {φ : (Fin m → ℝ) → ℝ}
      (_ : Integrable φ (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)),
      ∫ g, φ g ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
        𝔼 ε : Fin m → ℤˣ, ∫ g, φ (fun j ↦ (ε j : ℝ) * |g j|)
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
  | 0, φ, _ => by
    have hconst : ∀ g : Fin 0 → ℝ, φ g = φ Fin.elim0 := fun g ↦ by
      congr 1; ext i; exact i.elim0
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul]
    simp
  | m + 1, φ, hφ => by
    let γ := gaussianReal 0 1
    let μm := Measure.pi fun _ : Fin m ↦ γ
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (γ.prod μm) (Measure.pi fun _ : Fin (m + 1) ↦ γ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ γ) 0).symm
    let ψ : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ φ (e.symm p)
    have hψ : Integrable ψ (γ.prod μm) := hmp.integrable_comp_of_integrable hφ
    rw [← hmp.integral_comp' (g := φ), integral_prod_symm ψ hψ]
    have hint_abs0 (ε₀ : ℤˣ) :
        Integrable (fun p : ℝ × (Fin m → ℝ) ↦ ψ ((ε₀ : ℝ) * |p.1|, p.2)) (γ.prod μm) := by
      have hneg : MeasurePreserving (fun x : ℝ ↦ -x) γ γ :=
        ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
      have h2 : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ ψ (-p.1, p.2)) (γ.prod μm) :=
        (hneg.prod (MeasurePreserving.id μm)).integrable_comp_of_integrable hψ
      have hset : MeasurableSet {p : ℝ × (Fin m → ℝ) | 0 ≤ p.1} :=
        measurableSet_Ici.preimage measurable_fst
      have h1 : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦ ψ ((ε₀ : ℝ) * |p.1|, p.2))
          {p | 0 ≤ p.1} (γ.prod μm) := by
        rcases Int.units_eq_one_or ε₀ with rfl | rfl
        · refine hψ.integrableOn.congr_fun (fun p hp ↦ ?_) hset
          have hge : 0 ≤ p.1 := hp
          simp [abs_of_nonneg hge]
        · refine h2.integrableOn.congr_fun (fun p hp ↦ ?_) hset
          have hge : 0 ≤ p.1 := hp
          simp [abs_of_nonneg hge]
      have h2' : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦ ψ ((ε₀ : ℝ) * |p.1|, p.2))
          {p | 0 ≤ p.1}ᶜ (γ.prod μm) := by
        rcases Int.units_eq_one_or ε₀ with rfl | rfl
        · refine h2.integrableOn.congr_fun (fun p hp ↦ ?_) hset.compl
          have hlt : p.1 < 0 := not_le.1 hp
          simp [abs_of_neg hlt]
        · refine hψ.integrableOn.congr_fun (fun p hp ↦ ?_) hset.compl
          have hlt : p.1 < 0 := not_le.1 hp
          simp [abs_of_neg hlt]
      exact integrableOn_univ.1 (union_compl_self {p : ℝ × (Fin m → ℝ) | 0 ≤ p.1} ▸ h1.union h2')
    have hstep1 : ∫ y, (∫ x, ψ (x, y) ∂γ) ∂μm =
        𝔼 ε₀ : ℤˣ, ∫ y, (∫ x, ψ ((ε₀ : ℝ) * |x|, y) ∂γ) ∂μm := by
      have hae : (fun y ↦ ∫ x, ψ (x, y) ∂γ) =ᵐ[μm]
          fun y ↦ 𝔼 ε₀ : ℤˣ, ∫ x, ψ ((ε₀ : ℝ) * |x|, y) ∂γ := by
        filter_upwards [hψ.prod_left_ae] with y hy
        exact integral_gaussianReal_eq_half_abs hy
      rw [integral_congr_ae hae]
      simp_rw [Fintype.expect_eq_sum_div_card]
      rw [integral_div, integral_finsetSum]
      exact fun ε₀ _ ↦ (hint_abs0 ε₀).integral_prod_right
    rw [hstep1]
    have hstep2 (ε₀ : ℤˣ) :
        ∫ y, (∫ x, ψ ((ε₀ : ℝ) * |x|, y) ∂γ) ∂μm =
          𝔼 ε' : Fin m → ℤˣ,
            ∫ y, (∫ x, ψ ((ε₀ : ℝ) * |x|, fun j ↦ (ε' j : ℝ) * |y j|) ∂γ) ∂μm :=
      integral_pi_gaussianReal_eq_expect_abs (hint_abs0 ε₀).integral_prod_right
    simp_rw [hstep2]
    let eε : (Fin (m + 1) → ℤˣ) ≃ ℤˣ × (Fin m → ℤˣ) :=
      { toFun := fun ε ↦ (ε 0, fun j ↦ ε j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun ε ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hexp_prod : (𝔼 ε₀ : ℤˣ, 𝔼 ε' : Fin m → ℤˣ,
        ∫ y, (∫ x, ψ ((ε₀ : ℝ) * |x|, fun j ↦ (ε' j : ℝ) * |y j|) ∂γ) ∂μm) =
        𝔼 ε : Fin (m + 1) → ℤˣ,
          ∫ y, (∫ x, ψ (((eε ε).1 : ℝ) * |x|, fun j ↦ ((eε ε).2 j : ℝ) * |y j|) ∂γ) ∂μm := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      rw [← Finset.sum_div, div_div, ← Nat.cast_mul, mul_comm (Fintype.card (Fin m → ℤˣ)),
        ← Fintype.card_prod, ← Fintype.sum_prod_type', Fintype.card_congr eε,
        ← Equiv.sum_comp eε]
    rw [hexp_prod]
    refine congrArg (fun f : (Fin (m + 1) → ℤˣ) → ℝ ↦ 𝔼 ε : Fin (m + 1) → ℤˣ, f ε)
      (funext fun ε ↦ ?_)
    have hcomp_eq (p : ℝ × (Fin m → ℝ)) :
        ψ (((eε ε).1 : ℝ) * |p.1|, fun j ↦ ((eε ε).2 j : ℝ) * |p.2 j|) =
          φ (fun j ↦ (ε j : ℝ) * |(e.symm p) j|) := by
      dsimp [ψ, eε]
      congr 1; ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
    have hφ_abs_int : Integrable (fun g : Fin (m + 1) → ℝ ↦ φ (fun j ↦ (ε j : ℝ) * |g j|))
        (Measure.pi fun _ : Fin (m + 1) ↦ γ) := by
      let flip (σ : Fin (m + 1) → ℤˣ) : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
        fun g j ↦ (σ j : ℝ) * g j
      have hflip_mp (σ : Fin (m + 1) → ℤˣ) :
          MeasurePreserving (flip σ) (Measure.pi fun _ ↦ γ) (Measure.pi fun _ ↦ γ) := by
        have hcoord (j : Fin (m + 1)) : MeasurePreserving (fun x : ℝ ↦ (σ j : ℝ) * x) γ γ := by
          rcases Int.units_eq_one_or (σ j) with h | h
          · simp only [h, Units.val_one, Int.cast_one, one_mul]
            exact MeasurePreserving.id γ
          · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
              one_mul]
            exact ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
        exact measurePreserving_pi _ _ hcoord
      have hdom : Integrable (fun g : Fin (m + 1) → ℝ ↦
          ∑ σ : Fin (m + 1) → ℤˣ, ‖φ (flip σ g)‖) (Measure.pi fun _ ↦ γ) :=
        integrable_finsetSum _ fun σ _ ↦ ((hflip_mp σ).integrable_comp_of_integrable hφ).norm
      have hmeas : AEStronglyMeasurable
          (fun g : Fin (m + 1) → ℝ ↦ φ (fun j ↦ (ε j : ℝ) * |g j|))
          (Measure.pi fun _ ↦ γ) := by
        let orth (η : Fin (m + 1) → Bool) : Set (Fin (m + 1) → ℝ) :=
          {g | ∀ j, decide (0 ≤ g j) = η j}
        have horth_meas (η : Fin (m + 1) → Bool) : MeasurableSet (orth η) := by
          have : orth η = ⋂ j : Fin (m + 1), {g : Fin (m + 1) → ℝ | decide (0 ≤ g j) = η j} := by
            ext g; simp [orth]
          rw [this]
          refine MeasurableSet.iInter fun j ↦ ?_
          cases h : η j
          · have : {g : Fin (m + 1) → ℝ | decide (0 ≤ g j) = false} =
                (fun g : Fin (m + 1) → ℝ ↦ g j) ⁻¹' Iio 0 := by ext g; simp
            rw [this]; exact measurableSet_Iio.preimage (measurable_pi_apply j)
          · have : {g : Fin (m + 1) → ℝ | decide (0 ≤ g j) = true} =
                (fun g : Fin (m + 1) → ℝ ↦ g j) ⁻¹' Ici 0 := by ext g; simp
            rw [this]; exact measurableSet_Ici.preimage (measurable_pi_apply j)
        let sgn (η : Fin (m + 1) → Bool) : Fin (m + 1) → ℤˣ :=
          fun j ↦ if η j then ε j else -ε j
        have heq : (fun g : Fin (m + 1) → ℝ ↦ φ (fun j ↦ (ε j : ℝ) * |g j|)) =
            ∑ η : Fin (m + 1) → Bool,
              (orth η).indicator (fun g ↦ φ (flip (sgn η) g)) := by
          ext g
          rw [Finset.sum_apply]
          let η₀ : Fin (m + 1) → Bool := fun j ↦ decide (0 ≤ g j)
          rw [Finset.sum_eq_single η₀]
          · rw [Set.indicator_of_mem (fun _ ↦ rfl)]
            congr 1; ext j
            by_cases hj : 0 ≤ g j
            · simp [flip, sgn, η₀, hj, abs_of_nonneg hj]
            · simp [flip, sgn, η₀, hj, abs_of_neg (not_le.1 hj)]
          · intro η _ hne
            refine Set.indicator_of_notMem (fun hmem ↦ hne ?_) _
            ext j; exact (hmem j).symm
          · intro h; exact (h (mem_univ _)).elim
        rw [heq]
        refine Finset.aestronglyMeasurable_sum _ fun η _ ↦ ?_
        exact (((hflip_mp (sgn η)).integrable_comp_of_integrable hφ).aestronglyMeasurable).indicator
          (horth_meas η)
      refine Integrable.mono' hdom hmeas (Eventually.of_forall fun g ↦ ?_)
      let σ₀ : Fin (m + 1) → ℤˣ := fun j ↦ if 0 ≤ g j then ε j else -ε j
      have heq_g : (fun j ↦ (ε j : ℝ) * |g j|) = flip σ₀ g := by
        ext j
        by_cases hj : 0 ≤ g j
        · simp [flip, σ₀, hj, abs_of_nonneg hj]
        · simp [flip, σ₀, hj, abs_of_neg (not_le.1 hj)]
      rw [heq_g]
      exact Finset.single_le_sum (f := fun σ ↦ ‖φ (flip σ g)‖)
        (fun σ _ ↦ norm_nonneg _) (mem_univ σ₀)
    have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        ψ (((eε ε).1 : ℝ) * |p.1|, fun j ↦ ((eε ε).2 j : ℝ) * |p.2 j|)) (γ.prod μm) := by
      simp_rw [hcomp_eq]
      exact hmp.integrable_comp_of_integrable hφ_abs_int
    rw [← integral_prod_symm _ hint_p]
    simp_rw [hcomp_eq]
    exact hmp.integral_comp' (g := fun g ↦ φ (fun j ↦ (ε j : ℝ) * |g j|))

/-- Positive lower-bound constant `c_p / √2` relating `rademacherSecondMoment x` to `𝔼[‖Z‖]`. -/
private def stableLowerConst (p : ℝ) : ℝ :=
  ((∫ s, √s ∂(posStableMeasure (p / 2))) * (∫ g : ℝ, |g| ∂(gaussianReal 0 1))) / √2

private lemma stableLowerConst_pos {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 < stableLowerConst p := by
  unfold stableLowerConst
  have h1 := integral_sqrt_posStableMeasure_pos (by linarith : 1 / 2 < p / 2) (by linarith)
  have h2 := integral_abs_gaussianReal_pos
  positivity

/-- **Rademacher lower bound for symmetric `p`-stable random sums (`1 < p < 2`)**:
`stableLowerConst p * rademacherSecondMoment x ≤ 𝔼[‖∑ j, θ_j • x_j‖]`. -/
private lemma stableLowerConst_mul_rademacherSecondMoment_le {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {m : ℕ} (x : Fin m → X) :
    stableLowerConst p * rademacherSecondMoment x ≤
      ∫ ω, ‖∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j‖
        ∂(Measure.pi fun _ : Fin m ↦ baseStableMeasure p) := by
  let μm := Measure.pi fun _ : Fin m ↦ baseStableMeasure p
  let μS := Measure.pi fun _ : Fin m ↦ posStableMeasure (p / 2)
  let μG := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let Z : (Fin m → ℝ × (ℝ × ℝ)) → X := fun ω ↦ ∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j
  let Z₁ : (Fin m → ℝ × (ℝ × ℝ)) → X :=
    fun ω ↦ ∑ j : Fin m, ((√(ω j).1 * (ω j).2.1 : ℝ) : 𝕜) • x j
  have hZ_int : Integrable (fun ω ↦ ‖Z ω‖) μm := integrable_norm_stableSum hp1 hp2 x
  have hsqrt_int : Integrable (fun s : ℝ ↦ √s) (posStableMeasure (p / 2)) :=
    integrable_sqrt_posStableMeasure (by linarith) (by linarith)
  have habs_int : Integrable (fun g : ℝ ↦ |g|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  let proj : (Fin m → ℝ × (ℝ × ℝ)) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun ω ↦ (fun j ↦ (ω j).1, fun j ↦ (ω j).2.1)
  have hproj_mp : MeasurePreserving proj μm (μS.prod μG) := by
    have h1 : MeasurePreserving (fun u : ℝ × (ℝ × ℝ) ↦ (u.1, u.2.1))
        (baseStableMeasure p) ((posStableMeasure (p / 2)).prod (gaussianReal 0 1)) := by
      rw [baseStableMeasure_eq_prod]
      exact (MeasurePreserving.id _).prod measurePreserving_fst
    exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun _ ↦ posStableMeasure (p / 2)) (fun _ ↦ gaussianReal 0 1)).comp
      (measurePreserving_pi _ _ fun _ ↦ h1)
  let F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ :=
    fun sg ↦ ‖∑ j : Fin m, ((√(sg.1 j) * sg.2 j : ℝ) : 𝕜) • x j‖
  have hdom_sg : Integrable (fun sg : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ∑ j : Fin m, (√(sg.1 j) * |sg.2 j|) * ‖x j‖) (μS.prod μG) := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hS := (measurePreserving_eval (fun _ : Fin m ↦ posStableMeasure (p / 2)) j
      ).integrable_comp_of_integrable hsqrt_int
    have hG := (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j
      ).integrable_comp_of_integrable habs_int
    exact (hS.mul_prod hG).mul_const _
  have hF_int : Integrable F (μS.prod μG) := by
    have hcont : Continuous F :=
      (continuous_finsetSum _ fun j _ ↦
        (RCLike.continuous_ofReal.comp
          ((Real.continuous_sqrt.comp ((continuous_apply j).comp continuous_fst)).mul
            ((continuous_apply j).comp continuous_snd))).smul continuous_const).norm
    refine Integrable.mono' hdom_sg hcont.aestronglyMeasurable (Eventually.of_forall fun sg ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc F sg ≤ ∑ j : Fin m, ‖((√(sg.1 j) * sg.2 j : ℝ) : 𝕜) • x j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, (√(sg.1 j) * |sg.2 j|) * ‖x j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, RCLike.norm_ofReal, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hZ1_int : Integrable (fun ω ↦ ‖Z₁ ω‖) μm := hproj_mp.integrable_comp_of_integrable hF_int
  -- Step 1: Negate `g₂` to average out the imaginary Gaussian coordinate.
  have hZ1_le_Z : ∫ ω, ‖Z₁ ω‖ ∂μm ≤ ∫ ω, ‖Z ω‖ ∂μm := by
    let flipAll : (Fin m → ℝ × (ℝ × ℝ)) → (Fin m → ℝ × (ℝ × ℝ)) :=
      fun ω j ↦ ((ω j).1, ((ω j).2.1, -(ω j).2.2))
    have hflip_mp : MeasurePreserving flipAll μm μm :=
      measurePreserving_pi (fun _ : Fin m ↦ baseStableMeasure p)
        (fun _ : Fin m ↦ baseStableMeasure p) fun _ ↦ by
        rw [baseStableMeasure_eq_prod]
        exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
          ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩)
    have hpt (ω : Fin m → ℝ × (ℝ × ℝ)) : 2 * ‖Z₁ ω‖ ≤ ‖Z ω‖ + ‖Z (flipAll ω)‖ := by
      have hsum : Z ω + Z (flipAll ω) = ((2 : ℝ) : 𝕜) • Z₁ ω := by
        dsimp [Z, Z₁, flipAll]
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← add_smul, smul_smul, stableSampleMap_add_neg_snd]
      calc 2 * ‖Z₁ ω‖ = ‖((2 : ℝ) : 𝕜) • Z₁ ω‖ := by
            rw [norm_smul, RCLike.norm_ofReal]; norm_num
        _ = ‖Z ω + Z (flipAll ω)‖ := by rw [hsum]
        _ ≤ ‖Z ω‖ + ‖Z (flipAll ω)‖ := norm_add_le _ _
    have hZ_flip_int : Integrable (fun ω ↦ ‖Z (flipAll ω)‖) μm :=
      hflip_mp.integrable_comp_of_integrable hZ_int
    have hZ_flip_eq : ∫ ω, ‖Z (flipAll ω)‖ ∂μm = ∫ ω, ‖Z ω‖ ∂μm := by
      have h1 := integral_map hflip_mp.measurable.aemeasurable
        (hflip_mp.map_eq.symm ▸ hZ_int.aestronglyMeasurable)
      rw [hflip_mp.map_eq] at h1
      exact h1.symm
    have hint := integral_mono (hZ1_int.const_mul 2) (hZ_int.add hZ_flip_int) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add hZ_int hZ_flip_int, hZ_flip_eq] at hint
    linarith
  -- Step 2: Project onto `(s, g₁)`, apply Gaussian sign-symmetry, and use Hahn--Banach.
  have hZ1_eq : ∫ ω, ‖Z₁ ω‖ ∂μm =
      𝔼 ε : Fin m → ℤˣ, ∫ g, (∫ s, F (s, fun j ↦ (ε j : ℝ) * |g j|) ∂μS) ∂μG := by
    have h1 : ∫ ω, ‖Z₁ ω‖ ∂μm = ∫ sg, F sg ∂(μS.prod μG) := by
      have h := integral_map hproj_mp.measurable.aemeasurable
        (hproj_mp.map_eq.symm ▸ hF_int.aestronglyMeasurable)
      rw [hproj_mp.map_eq] at h
      exact h.symm
    rw [h1, integral_prod_symm F hF_int]
    exact integral_pi_gaussianReal_eq_expect_abs hF_int.integral_prod_right
  have hrad_le (ε : Fin m → ℤˣ) :
      ((∫ s, √s ∂(posStableMeasure (p / 2))) * (∫ g : ℝ, |g| ∂(gaussianReal 0 1))) *
        ‖∑ j : Fin m, ε j • x j‖ ≤
      ∫ g, (∫ s, F (s, fun j ↦ (ε j : ℝ) * |g j|) ∂μS) ∂μG := by
    let v : X := ∑ j : Fin m, ε j • x j
    by_cases hv : v = 0
    · simp only [v] at hv; rw [hv, norm_zero, mul_zero]
      exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    · obtain ⟨φ, hφ_norm, hφ_v⟩ := exists_dual_vector 𝕜 v (norm_ne_zero_iff.2 hv)
      have hFε_int : Integrable (fun sg : (Fin m → ℝ) × (Fin m → ℝ) ↦
          F (sg.1, fun j ↦ (ε j : ℝ) * |sg.2 j|)) (μS.prod μG) := by
        have hcont : Continuous fun sg : (Fin m → ℝ) × (Fin m → ℝ) ↦
            F (sg.1, fun j ↦ (ε j : ℝ) * |sg.2 j|) :=
          (continuous_finsetSum _ fun j _ ↦
            (RCLike.continuous_ofReal.comp
              ((Real.continuous_sqrt.comp ((continuous_apply j).comp continuous_fst)).mul
                (continuous_const.mul
                  (continuous_abs.comp ((continuous_apply j).comp continuous_snd))))).smul
              continuous_const).norm
        refine Integrable.mono' hdom_sg hcont.aestronglyMeasurable
          (Eventually.of_forall fun sg ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc F (sg.1, fun j ↦ (ε j : ℝ) * |sg.2 j|)
            ≤ ∑ j : Fin m, ‖((√(sg.1 j) * ((ε j : ℝ) * |sg.2 j|) : ℝ) : 𝕜) • x j‖ :=
              norm_sum_le _ _
          _ = ∑ j : Fin m, (√(sg.1 j) * |sg.2 j|) * ‖x j‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_smul, RCLike.norm_ofReal, abs_mul, abs_mul,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_abs]
              have hε1 : |(ε j : ℝ)| = 1 := by
                rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
              rw [hε1, one_mul]
      have hinner (g : Fin m → ℝ) :
          (∫ s₀, √s₀ ∂(posStableMeasure (p / 2))) *
            (∑ j : Fin m, |g j| * ((ε j : ℝ) * RCLike.re (φ (x j)))) ≤
          ∫ s, F (s, fun j ↦ (ε j : ℝ) * |g j|) ∂μS := by
        let Ls : (Fin m → ℝ) → ℝ :=
          fun s ↦ ∑ j : Fin m, √(s j) * ((ε j : ℝ) * |g j| * RCLike.re (φ (x j)))
        have hLs_term (j : Fin m) : Integrable
            (fun s : Fin m → ℝ ↦ √(s j) * ((ε j : ℝ) * |g j| * RCLike.re (φ (x j)))) μS :=
          ((measurePreserving_eval (fun _ : Fin m ↦ posStableMeasure (p / 2)) j
            ).integrable_comp_of_integrable hsqrt_int).mul_const _
        have hLs_int : Integrable Ls μS := integrable_finsetSum _ fun j _ ↦ hLs_term j
        have hFs_int : Integrable (fun s ↦ F (s, fun j ↦ (ε j : ℝ) * |g j|)) μS := by
          have hdom_s : Integrable (fun s : Fin m → ℝ ↦
              ∑ j : Fin m, √(s j) * (|g j| * ‖x j‖)) μS :=
            integrable_finsetSum _ fun j _ ↦
              ((measurePreserving_eval (fun _ : Fin m ↦ posStableMeasure (p / 2)) j
                ).integrable_comp_of_integrable hsqrt_int).mul_const _
          have hcont_s : Continuous fun s : Fin m → ℝ ↦
              F (s, fun j ↦ (ε j : ℝ) * |g j|) :=
            (continuous_finsetSum _ fun j _ ↦
              (RCLike.continuous_ofReal.comp
                ((Real.continuous_sqrt.comp (continuous_apply j)).mul continuous_const)).smul
                continuous_const).norm
          refine Integrable.mono' hdom_s hcont_s.aestronglyMeasurable
            (Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc F (s, fun j ↦ (ε j : ℝ) * |g j|)
              ≤ ∑ j : Fin m, ‖((√(s j) * ((ε j : ℝ) * |g j|) : ℝ) : 𝕜) • x j‖ :=
                norm_sum_le _ _
            _ = ∑ j : Fin m, √(s j) * (|g j| * ‖x j‖) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [norm_smul, RCLike.norm_ofReal, abs_mul, abs_mul,
                  abs_of_nonneg (Real.sqrt_nonneg _), abs_abs]
                have hε1 : |(ε j : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
                rw [hε1, one_mul, mul_assoc]
        have hLs_le (s : Fin m → ℝ) : Ls s ≤ F (s, fun j ↦ (ε j : ℝ) * |g j|) := by
          have hL_eq : Ls s = RCLike.re (φ (∑ j : Fin m,
              ((√(s j) * ((ε j : ℝ) * |g j|) : ℝ) : 𝕜) • x j)) := by
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [φ.map_smul, smul_eq_mul, RCLike.re_ofReal_mul]; ring
          calc Ls s ≤ ‖φ (∑ j : Fin m, ((√(s j) * ((ε j : ℝ) * |g j|) : ℝ) : 𝕜) • x j)‖ :=
                hL_eq ▸ RCLike.re_le_norm _
            _ ≤ ‖φ‖ * F (s, fun j ↦ (ε j : ℝ) * |g j|) := φ.le_opNorm _
            _ = F (s, fun j ↦ (ε j : ℝ) * |g j|) := by rw [hφ_norm, one_mul]
        have hLs_eval : ∫ s, Ls s ∂μS =
            (∫ s₀, √s₀ ∂(posStableMeasure (p / 2))) *
              ∑ j : Fin m, |g j| * ((ε j : ℝ) * RCLike.re (φ (x j))) := by
          rw [integral_finsetSum _ fun j _ ↦ hLs_term j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmp := measurePreserving_eval (fun _ : Fin m ↦ posStableMeasure (p / 2)) j
          have hev : ∫ s, √(s j) ∂μS = ∫ s₀, √s₀ ∂(posStableMeasure (p / 2)) := by
            have h := integral_map (μ := μS) hmp.measurable.aemeasurable
              Real.continuous_sqrt.aestronglyMeasurable
            rw [hmp.map_eq] at h; exact h.symm
          rw [integral_mul_const, hev]; ring
        rw [← hLs_eval]
        exact integral_mono hLs_int hFs_int hLs_le
      have hLg_term (j : Fin m) : Integrable
          (fun g : Fin m → ℝ ↦ |g j| * ((ε j : ℝ) * RCLike.re (φ (x j)))) μG :=
        ((measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j
          ).integrable_comp_of_integrable habs_int).mul_const _
      have hLg_int : Integrable (fun g : Fin m → ℝ ↦
          (∫ s₀, √s₀ ∂(posStableMeasure (p / 2))) *
            ∑ j : Fin m, |g j| * ((ε j : ℝ) * RCLike.re (φ (x j)))) μG :=
        (integrable_finsetSum _ fun j _ ↦ hLg_term j).const_mul _
      have houter := integral_mono hLg_int hFε_int.integral_prod_right hinner
      have hLg_eval : ∫ g, (∫ s₀, √s₀ ∂(posStableMeasure (p / 2))) *
            (∑ j : Fin m, |g j| * ((ε j : ℝ) * RCLike.re (φ (x j)))) ∂μG =
          ((∫ s₀, √s₀ ∂(posStableMeasure (p / 2))) * (∫ g₀ : ℝ, |g₀| ∂(gaussianReal 0 1))) *
            ‖v‖ := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hLg_term j]
        have hsum_g : ∑ j : Fin m, ∫ g, |g j| * ((ε j : ℝ) * RCLike.re (φ (x j))) ∂μG =
            (∫ g₀ : ℝ, |g₀| ∂(gaussianReal 0 1)) *
              ∑ j : Fin m, (ε j : ℝ) * RCLike.re (φ (x j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j
          have hev : ∫ g, |g j| ∂μG = ∫ g₀ : ℝ, |g₀| ∂(gaussianReal 0 1) := by
            have h := integral_map (μ := μG) hmp.measurable.aemeasurable
              continuous_abs.aestronglyMeasurable
            rw [hmp.map_eq] at h; exact h.symm
          rw [integral_mul_const, hev]
        have hsum_v : ∑ j : Fin m, (ε j : ℝ) * RCLike.re (φ (x j)) = ‖v‖ := by
          have h1 : RCLike.re (φ v) = ∑ j : Fin m, (ε j : ℝ) * RCLike.re (φ (x j)) := by
            dsimp [v]; rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
          rw [← h1, hφ_v, RCLike.ofReal_re]
        rw [hsum_g, hsum_v, mul_assoc]
      exact hLg_eval ▸ houter
  have hexp_le :
      ((∫ s, √s ∂(posStableMeasure (p / 2))) * (∫ g : ℝ, |g| ∂(gaussianReal 0 1))) *
        rademacherMomentKhintchine 1 x ≤ ∫ ω, ‖Z₁ ω‖ ∂μm := by
    have hr1 : rademacherMomentKhintchine 1 x = 𝔼 ε : Fin m → ℤˣ, ‖∑ j : Fin m, ε j • x j‖ := by
      rw [rademacherMoment_def_khintchine]
      simp [Real.rpow_one]
    rw [hr1, Finset.mul_expect, hZ1_eq]
    exact Finset.expect_le_expect fun ε _ ↦ hrad_le ε
  have hkahane := @one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one
    _ _ _ _ _ (NormedSpace.restrictScalars ℝ 𝕜 X) x
  have hc_nn : 0 ≤ (∫ s, √s ∂(posStableMeasure (p / 2))) * (∫ g : ℝ, |g| ∂(gaussianReal 0 1)) :=
    mul_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  calc stableLowerConst p * rademacherSecondMoment x
      = ((∫ s, √s ∂(posStableMeasure (p / 2))) * (∫ g : ℝ, |g| ∂(gaussianReal 0 1))) *
          ((1 / √2) * rademacherSecondMoment x) := by unfold stableLowerConst; ring
    _ ≤ ((∫ s, √s ∂(posStableMeasure (p / 2))) * (∫ g : ℝ, |g| ∂(gaussianReal 0 1))) *
          rademacherMomentKhintchine 1 x := mul_le_mul_of_nonneg_left hkahane hc_nn
    _ ≤ ∫ ω, ‖Z₁ ω‖ ∂μm := hexp_le
    _ ≤ ∫ ω, ‖Z ω‖ ∂μm := hZ1_le_Z

end RademacherLowerBound

/-! ### Section 2: Finite `ℓ_p^n` embedding from failure of Rademacher type `p` -/

section StableTypeEmbedding

/-- Swap `(Fin n → Fin m → α) ≃ᵐ (Fin m → Fin n → α)` preserves i.i.d. product measures. -/
private lemma measurePreserving_piSwap {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    ∀ (n m : ℕ),
      MeasurePreserving (fun ω : Fin n → Fin m → α ↦ fun j i ↦ ω i j)
        (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ ν)
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ ν)
  | 0, m => by
    have hmeas : Measurable (fun ω : Fin 0 → Fin m → α ↦ fun j i ↦ ω i j) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun i ↦
        (measurable_pi_apply j).comp (measurable_pi_apply i)
    refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    by_cases hall : ∀ j : Fin m, (Fin.elim0 : Fin 0 → α) ∈ s j
    · have hs_univ (j : Fin m) : s j = Set.univ :=
        Set.eq_univ_iff_forall.2 fun f ↦ by
          have : f = Fin.elim0 := funext fun i ↦ i.elim0
          rw [this]; exact hall j
      have hpre : (fun ω : Fin 0 → Fin m → α ↦ fun j i ↦ ω i j) ⁻¹' Set.univ.pi s = Set.univ := by
        ext ω; simp [hs_univ]
      simp [hpre, hs_univ]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hs_empty : s j₀ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun f hf ↦ by
        have : f = Fin.elim0 := funext fun i ↦ i.elim0
        exact hj₀ (this ▸ hf)
      have hpre : (fun ω : Fin 0 → Fin m → α ↦ fun j i ↦ ω i j) ⁻¹' Set.univ.pi s = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ by
          have := hω j₀ (Set.mem_univ j₀); rw [hs_empty] at this; exact this
      rw [hpre, measure_empty,
        Finset.prod_eq_zero (mem_univ j₀) (by rw [hs_empty, measure_empty])]
  | n + 1, m => by
    have h1 := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ Measure.pi fun _ : Fin m ↦ ν) 0
    have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ ν)).prod
      (measurePreserving_piSwap ν n m)
    have h3 := (measurePreserving_arrowProdEquivProdArrow α (Fin n → α) (Fin m)
      (fun _ ↦ ν) (fun _ ↦ Measure.pi fun _ : Fin n ↦ ν)).symm
    have h4 := measurePreserving_pi
      (fun _ : Fin m ↦ ν.prod (Measure.pi fun _ : Fin n ↦ ν))
      (fun _ : Fin m ↦ Measure.pi fun _ : Fin (n + 1) ↦ ν)
      (fun _ : Fin m ↦ (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm)
    have hcomp := h4.comp (h3.comp (h2.comp h1))
    convert hcomp using 1
    ext ω j i
    refine Fin.cases ?_ (fun k ↦ ?_) i <;>
      simp [MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow, Fin.tail]

/-- **Maurey--Pisier interior type embedding (`1 < p < 2`)**: if `X` fails to have Rademacher
type `p` for every constant `C`, then `PiLp (ENNReal.ofReal p) (Fin n → 𝕜)` embeds `(1 ± ε)`-
isometrically into `X` for every `n : ℕ` and `ε > 0`. -/
theorem exists_piLp_embedding_of_not_hasType {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hno : ¬∃ C : ℝ≥0, HasType X (ENNReal.ofReal p) C)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  have hp0 : 0 < p := by linarith
  let V := PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)
  set δ := min (ε / 3) (1 / 6)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 6 := min_le_right _ _
  have h3δ_le : 3 * δ ≤ ε := by linarith [min_le_left (ε / 3) (1 / 6)]
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_sphere (0 : V) 1).finite_cover_balls hδ_pos
  let F : Finset V := ht_fin.toFinset
  have hF_norm (b : V) (hb : b ∈ F) : ‖b‖ = 1 := by
    have : b ∈ Metric.sphere (0 : V) 1 := ht_sub ((Set.Finite.mem_toFinset ht_fin).1 hb)
    simpa [Metric.mem_sphere] using this
  -- Choose `C` large enough to force `F.card * K_p / (c_p * C) < δ`, and witness `¬ HasType p C`.
  set K := stableConcConst p
  set c := stableLowerConst p
  have hK_pos : 0 < K := stableConcConst_pos hp1 hp2
  have hc_pos : 0 < c := stableLowerConst_pos hp1 hp2
  set C_real : ℝ := ((F.card : ℝ) + 1) * K / (c * δ)
  have hC_pos : 0 < C_real := by positivity
  let C : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  have hnotC : ¬HasType X (ENNReal.ofReal p) C := fun hC ↦ hno ⟨C, hC⟩
  rw [hasType_iff] at hnotC
  push Not at hnotC
  obtain ⟨m, y, hy⟩ := hnotC
  set M := ‖WithLp.toLp (ENNReal.ofReal p) y‖
  have hM_pos : 0 < M := by
    by_contra hM
    push Not at hM
    have hM0 : M = 0 := le_antisymm hM (norm_nonneg _)
    have hy0 : WithLp.toLp (ENNReal.ofReal p) y = 0 := norm_eq_zero.1 hM0
    have hyeq : y = 0 := funext fun j ↦ congrFun (congrArg WithLp.ofLp hy0) j
    have hr0 : rademacherSecondMoment y = 0 := by
      rw [hyeq, rademacherSecondMoment_zero]
    rw [hM0, hr0, mul_zero] at hy
    exact lt_irrefl 0 hy
  let x : Fin m → X := fun j ↦ ((M⁻¹ : ℝ) : 𝕜) • y j
  have hx_sum : ∑ j : Fin m, ‖x j‖ ^ p = 1 := by
    have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hMp : ∑ j : Fin m, ‖y j‖ ^ p = M ^ p := by
      have h := PiLp.norm_eq_sum (p := ENNReal.ofReal p) (by rw [hto]; exact hp0)
        (WithLp.toLp (ENNReal.ofReal p) y)
      rw [hto] at h
      have h1 : M ^ p = ((∑ j : Fin m, ‖y j‖ ^ p) ^ (1 / p)) ^ p := congrArg (· ^ p) h
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
      exact h1.symm
    have hterm (j : Fin m) : ‖x j‖ ^ p = (M⁻¹) ^ p * ‖y j‖ ^ p := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hM_pos.le),
        Real.mul_rpow (inv_nonneg.2 hM_pos.le) (norm_nonneg _)]
    simp_rw [hterm]
    rw [← Finset.mul_sum, hMp, ← Real.mul_rpow (inv_nonneg.2 hM_pos.le) hM_pos.le,
      inv_mul_cancel₀ hM_pos.ne', Real.one_rpow]
  have hx_rad : C_real < rademacherSecondMoment x := by
    have hrad_eq : rademacherSecondMoment x = M⁻¹ * rademacherSecondMoment y := by
      have hsmul := rademacherSecondMoment_smul ((M⁻¹ : ℝ) : 𝕜) y
      rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hM_pos.le)] at hsmul
      exact hsmul
    rw [hrad_eq]
    have hy' : C_real * M < rademacherSecondMoment y := hy
    rw [← div_eq_inv_mul, lt_div_iff₀ hM_pos]
    exact hy'
  -- Set up the i.i.d. `p`-stable random matrix `θ : Fin n → Fin m → 𝕜`.
  let μm := Measure.pi fun _ : Fin m ↦ baseStableMeasure p
  let νm := Measure.pi fun _ : Fin m ↦ symStableMeasure 𝕜 p
  let P := Measure.pi fun _ : Fin n ↦ νm
  let Φ : (Fin m → ℝ × (ℝ × ℝ)) → (Fin m → 𝕜) := fun ω j ↦ stableSampleMap 𝕜 (ω j)
  have hΦ_mp : MeasurePreserving Φ μm νm :=
    measurePreserving_pi (fun _ : Fin m ↦ baseStableMeasure p)
      (fun _ : Fin m ↦ symStableMeasure 𝕜 p) fun _ ↦ measurePreserving_stableSampleMap 𝕜 p
  let W : (Fin m → 𝕜) → X := fun u ↦ ∑ j : Fin m, u j • x j
  have hW_cont : Continuous fun u : Fin m → 𝕜 ↦ ‖W u‖ :=
    (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const).norm
  have hW_int : Integrable (fun u ↦ ‖W u‖) νm := by
    rw [← hΦ_mp.map_eq]
    exact (integrable_map_measure hW_cont.aestronglyMeasurable
      hΦ_mp.measurable.aemeasurable).2 (integrable_norm_stableSum hp1 hp2 x)
  set E₀ := ∫ u, ‖W u‖ ∂νm
  have hE₀_eq : E₀ = ∫ ω, ‖∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j‖ ∂μm := by
    have h := integral_map (μ := μm) hΦ_mp.measurable.aemeasurable hW_cont.aestronglyMeasurable
    rw [hΦ_mp.map_eq] at h; exact h
  have hE₀_gt : ((F.card : ℝ) + 1) * K / δ < E₀ := by
    have hlow := stableLowerConst_mul_rademacherSecondMoment_le (𝕜 := 𝕜) hp1 hp2 x
    rw [← hE₀_eq] at hlow
    have h1 : c * C_real < E₀ := lt_of_lt_of_le (mul_lt_mul_of_pos_left hx_rad hc_pos) hlow
    have h2 : c * C_real = ((F.card : ℝ) + 1) * K / δ := by
      dsimp [C_real]; field_simp [hc_pos.ne', hδ_pos.ne']
    linarith
  have hE₀_pos : 0 < E₀ := lt_trans (by positivity) hE₀_gt
  have hconc : ∫ u, |‖W u‖ - E₀| ∂νm ≤ K := by
    have h1 := integral_abs_sub_mean_stableSum_le (𝕜 := 𝕜) hp1 hp2 x hx_sum
    have hcont_dev : Continuous fun u : Fin m → 𝕜 ↦ |‖W u‖ - E₀| :=
      (hW_cont.sub continuous_const).abs
    have h2 : ∫ u, |‖W u‖ - E₀| ∂νm =
        ∫ ω, |‖∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j‖ - E₀| ∂μm := by
      have h := integral_map (μ := μm) hΦ_mp.measurable.aemeasurable
        hcont_dev.aestronglyMeasurable
      rw [hΦ_mp.map_eq] at h; exact h
    rw [h2, hE₀_eq]; exact h1
  -- Define the random linear operator `T θ : V →L[𝕜] X`.
  let T (θ : Fin n → Fin m → 𝕜) : V →L[𝕜] X :=
    ((E₀⁻¹ : ℝ) : 𝕜) • ∑ i : Fin n,
      (PiLp.proj (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) i).smulRight (∑ j : Fin m, θ i j • x j)
  have hT_apply (θ : Fin n → Fin m → 𝕜) (a : V) :
      T θ a = ((E₀⁻¹ : ℝ) : 𝕜) • W (fun j ↦ ∑ i : Fin n, a.ofLp i * θ i j) := by
    dsimp [T, W]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    congr 1
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rfl
  -- Distributional invariance on the unit sphere gives a small `L¹` deviation at every `b ∈ F`.
  have hdev_int (b : V) (hb : b ∈ F) :
      Integrable (fun θ : Fin n → Fin m → 𝕜 ↦ |‖T θ b‖ - 1|) P ∧
      ∫ θ, |‖T θ b‖ - 1| ∂P ≤ K / E₀ := by
    let ψb : (Fin n → Fin m → 𝕜) → (Fin m → 𝕜) := fun θ j ↦ ∑ i : Fin n, b.ofLp i * θ i j
    have hψb_mp : MeasurePreserving ψb P νm := by
      have hcoord : MeasurePreserving (fun v : Fin n → 𝕜 ↦ ∑ i : Fin n, b.ofLp i * v i)
          (Measure.pi fun _ : Fin n ↦ symStableMeasure 𝕜 p) (symStableMeasure 𝕜 p) := by
        refine ⟨Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i), ?_⟩
        rw [symStableMeasure_sum_eq hp1 hp2 b.ofLp]
        rw [WithLp.toLp_ofLp, hF_norm b hb]
        simp
      exact (measurePreserving_pi _ _ fun _ : Fin m ↦ hcoord).comp
        (measurePreserving_piSwap (symStableMeasure 𝕜 p) n m)
    have hrew (θ : Fin n → Fin m → 𝕜) : |‖T θ b‖ - 1| = E₀⁻¹ * |‖W (ψb θ)‖ - E₀| := by
      rw [hT_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hE₀_pos.le)]
      have h1 : E₀⁻¹ * ‖W (ψb θ)‖ - 1 = E₀⁻¹ * (‖W (ψb θ)‖ - E₀) := by
        rw [mul_sub, inv_mul_cancel₀ hE₀_pos.ne']
      rw [h1, abs_mul, abs_of_nonneg (inv_nonneg.2 hE₀_pos.le)]
    simp_rw [hrew]
    refine ⟨hψb_mp.integrable_comp_of_integrable
      ((hW_int.sub (integrable_const E₀)).abs.const_mul E₀⁻¹), ?_⟩
    have hcont_g : Continuous fun u : Fin m → 𝕜 ↦ E₀⁻¹ * |‖W u‖ - E₀| :=
      continuous_const.mul (hW_cont.sub continuous_const).abs
    have heq : ∫ θ, E₀⁻¹ * |‖W (ψb θ)‖ - E₀| ∂P = ∫ u, E₀⁻¹ * |‖W u‖ - E₀| ∂νm := by
      have h := integral_map (μ := P) hψb_mp.measurable.aemeasurable
        hcont_g.aestronglyMeasurable
      rw [hψb_mp.map_eq] at h; exact h.symm
    rw [heq, integral_const_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hconc hE₀_pos.le
  -- Average over `P` to extract a single sample `θ₀` accurate on the entire `δ`-net `F`.
  have hsum_int : Integrable (fun θ : Fin n → Fin m → 𝕜 ↦ ∑ b ∈ F, |‖T θ b‖ - 1|) P :=
    integrable_finsetSum F fun b hb ↦ (hdev_int b hb).1
  have hsum_lt : ∫ θ, (∑ b ∈ F, |‖T θ b‖ - 1|) ∂P < δ := by
    rw [integral_finsetSum F fun b hb ↦ (hdev_int b hb).1]
    calc ∑ b ∈ F, ∫ θ, |‖T θ b‖ - 1| ∂P
        ≤ ∑ _b ∈ F, (K / E₀) := Finset.sum_le_sum fun b hb ↦ (hdev_int b hb).2
      _ = (F.card : ℝ) * (K / E₀) := by simp
      _ < ((F.card : ℝ) + 1) * (K / E₀) := by
          have hKE : 0 < K / E₀ := div_pos hK_pos hE₀_pos
          linarith
      _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ hE₀_pos]
          rw [div_lt_iff₀ hδ_pos] at hE₀_gt
          linarith
  have hexists : ∃ θ₀ : Fin n → Fin m → 𝕜, ∑ b ∈ F, |‖T θ₀ b‖ - 1| < δ := by
    by_contra hnone
    push Not at hnone
    have hge : δ ≤ ∫ θ, (∑ b ∈ F, |‖T θ b‖ - 1|) ∂P := by
      calc δ = ∫ _θ, δ ∂P := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ θ, (∑ b ∈ F, |‖T θ b‖ - 1|) ∂P := integral_mono (integrable_const δ) hsum_int hnone
    linarith
  obtain ⟨θ₀, hθ₀⟩ := hexists
  have hnet_err (b : V) (hb : b ∈ F) : |‖T θ₀ b‖ - 1| < δ :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun b ↦ |‖T θ₀ b‖ - 1|)
      (fun _ _ ↦ abs_nonneg _) hb) hθ₀
  have hbounds := (T θ₀).norm_apply_bounds_of_net (t := (F : Set V)) (δ := δ)
    (fun w hw ↦ by
      have hw_mem : w ∈ Metric.sphere (0 : V) 1 := by simpa [Metric.mem_sphere] using hw
      obtain ⟨b, hb_t, hwb⟩ := Set.mem_iUnion₂.1 (ht_cov hw_mem)
      exact ⟨b, (Set.Finite.mem_toFinset ht_fin).2 hb_t,
        by simpa [Metric.mem_ball, dist_eq_norm] using hwb⟩)
    (fun b hb ↦ by linarith [(abs_lt.1 (hnet_err b hb)).1])
    (fun b hb ↦ by linarith [(abs_lt.1 (hnet_err b hb)).2])
    hδ_le
  refine ⟨T θ₀, fun v ↦ ⟨?_, ?_⟩⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)) (hbounds.1 v)
  · exact le_trans (hbounds.2 v) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

end StableTypeEmbedding

end TauCeti

end
