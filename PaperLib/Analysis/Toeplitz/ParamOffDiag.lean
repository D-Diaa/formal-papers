module

public import PaperLib.Analysis.Toeplitz.TimeToeplitzOperator
public import PaperLib.Analysis.TorusSobolev.MultiIndexDeriv

import PaperLib.Analysis.Toeplitz.TimeToeplitzTame

/-!
# Parameter-Dependent Weighted Off-Diagonal Operator Norms

Develops the weighted parameter off-diagonal operator spaces `HasParamOffDiagBound q s O T` and
seminorms `paramOffDiagNorm q γ s O T` for smooth families of bounded operators
`T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)`, including
seminorm and monotonicity properties, constant-1 frequency truncation bounds, off-diagonal
parameter interpolation, and tame composition for time-Toeplitz operator families.

## Main declarations

* `UnitAddTorus.HasParamOffDiagBound`, `UnitAddTorus.paramOffDiagNorm`: predicate and weighted
  parameter off-diagonal norm.
* `UnitAddTorus.paramOffDiagNorm_nonneg`, `UnitAddTorus.hasParamOffDiagBound_zero`,
  `UnitAddTorus.paramOffDiagNorm_zero`, `UnitAddTorus.hasParamOffDiagBound_const`,
  `UnitAddTorus.paramOffDiagNorm_const_le`, `UnitAddTorus.paramOffDiagNorm_const`,
  `UnitAddTorus.hasParamOffDiagBound_id`, `UnitAddTorus.paramOffDiagNorm_id`,
  `UnitAddTorus.HasParamOffDiagBound.add`, `UnitAddTorus.paramOffDiagNorm_add_le`,
  `UnitAddTorus.HasParamOffDiagBound.neg`, `UnitAddTorus.paramOffDiagNorm_neg`,
  `UnitAddTorus.HasParamOffDiagBound.sub`, `UnitAddTorus.paramOffDiagNorm_sub_le`,
  `UnitAddTorus.HasParamOffDiagBound.smul`, `UnitAddTorus.paramOffDiagNorm_smul`,
  `UnitAddTorus.HasParamOffDiagBound.smul_real`, `UnitAddTorus.paramOffDiagNorm_smul_real`,
  `UnitAddTorus.HasParamOffDiagBound.mono_q`, `UnitAddTorus.paramOffDiagNorm_mono_q`,
  `UnitAddTorus.HasParamOffDiagBound.mono_s`, `UnitAddTorus.paramOffDiagNorm_mono_s`: seminorm
  and monotonicity laws.
* `UnitAddTorus.HasParamOffDiagBound.toeplitzTrunc`,
  `UnitAddTorus.paramOffDiagNorm_toeplitzTrunc_le`,
  `UnitAddTorus.HasParamOffDiagBound.toeplitzTruncPerp`,
  `UnitAddTorus.paramOffDiagNorm_toeplitzTruncPerp_le`: frequency truncation estimates.
* `UnitAddTorus.paramOffDiagNorm_interp_le`: weighted off-diagonal parameter interpolation.
* `UnitAddTorus.isTimeToeplitz_multiIdxDeriv`, `UnitAddTorus.HasParamOffDiagBound.comp`,
  `UnitAddTorus.paramOffDiagNorm_comp_le`: tame composition for time-Toeplitz families.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real

namespace UnitAddTorus

open FracSobolev

/-! ### 1. Definitions, Seminorm Properties, and Monotonicity -/

section Basic

private theorem bddAbove_image_le {p : ℕ} {O : Set (Fin p → ℝ)} {f g : (Fin p → ℝ) → ℝ}
    (hg : BddAbove (g '' O)) (hle : ∀ μ ∈ O, f μ ≤ g μ) : BddAbove (f '' O) :=
  let ⟨B, hB⟩ := hg; ⟨B, fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ (hle μ hμ).trans (hB (mem_image_of_mem g hμ))⟩

private theorem bddAbove_image_add {p : ℕ} {O : Set (Fin p → ℝ)} {f g₁ g₂ : (Fin p → ℝ) → ℝ}
    (hg₁ : BddAbove (g₁ '' O)) (hg₂ : BddAbove (g₂ '' O))
    (hle : ∀ μ ∈ O, f μ ≤ g₁ μ + g₂ μ) : BddAbove (f '' O) :=
  let ⟨B₁, hB₁⟩ := hg₁; let ⟨B₂, hB₂⟩ := hg₂
  ⟨B₁ + B₂, fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ (hle μ hμ).trans
    (add_le_add (hB₁ (mem_image_of_mem g₁ hμ)) (hB₂ (mem_image_of_mem g₂ hμ)))⟩

private theorem bddAbove_image_mul {p : ℕ} {O : Set (Fin p → ℝ)} {f g : (Fin p → ℝ) → ℝ} {C : ℝ}
    (hg : BddAbove (g '' O)) (hC : 0 ≤ C) (hle : ∀ μ ∈ O, f μ ≤ C * g μ) : BddAbove (f '' O) :=
  let ⟨B, hB⟩ := hg; ⟨C * B, fun _ ⟨μ, hμ, hy⟩ ↦
    hy ▸ (hle μ hμ).trans (mul_le_mul_of_nonneg_left (hB (mem_image_of_mem g hμ)) hC)⟩

private theorem sSup_image_add_le {p : ℕ} {O : Set (Fin p → ℝ)} {f g₁ g₂ : (Fin p → ℝ) → ℝ}
    (hg₁0 : ∀ μ, 0 ≤ g₁ μ) (hg₂0 : ∀ μ, 0 ≤ g₂ μ) (hg₁ : BddAbove (g₁ '' O))
    (hg₂ : BddAbove (g₂ '' O)) (hle : ∀ μ ∈ O, f μ ≤ g₁ μ + g₂ μ) :
    sSup (f '' O) ≤ sSup (g₁ '' O) + sSup (g₂ '' O) :=
  Real.sSup_le (fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ (hle μ hμ).trans
    (add_le_add (le_csSup hg₁ (mem_image_of_mem g₁ hμ)) (le_csSup hg₂ (mem_image_of_mem g₂ hμ))))
    (add_nonneg (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ hg₁0 _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ hg₂0 _))

private theorem sSup_image_mul_le {p : ℕ} {O : Set (Fin p → ℝ)} {f g : (Fin p → ℝ) → ℝ} {C : ℝ}
    (hg0 : ∀ μ, 0 ≤ g μ) (hg : BddAbove (g '' O)) (hC : 0 ≤ C)
    (hle : ∀ μ ∈ O, f μ ≤ C * g μ) : sSup (f '' O) ≤ C * sSup (g '' O) :=
  Real.sSup_le (fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ (hle μ hμ).trans
    (mul_le_mul_of_nonneg_left (le_csSup hg (mem_image_of_mem g hμ)) hC))
    (mul_nonneg hC (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ hg0 _))

private theorem sSup_image_smul_eq {p : ℕ} {O : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ}
    (hf0 : ∀ μ, 0 ≤ f μ) (hf : BddAbove (f '' O)) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun μ ↦ c * f μ) '' O) = c * sSup (f '' O) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_mul]
    exact le_antisymm (Real.sSup_le (fun _ ⟨_, _, h⟩ ↦ h ▸ le_rfl) le_rfl)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ le_rfl)
  · refine le_antisymm (sSup_image_mul_le hf0 hf hc fun _ _ ↦ le_rfl) ?_
    have h1 := sSup_image_mul_le (fun _ ↦ mul_nonneg hc (hf0 _))
      (bddAbove_image_mul hf hc fun _ _ ↦ le_rfl) (inv_nonneg.2 hc) fun μ _ ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    exact (mul_le_mul_of_nonneg_left h1 hc).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul])

private theorem mul_sSup_image_le {p : ℕ} {O : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ}
    {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) (hle : ∀ μ ∈ O, c * f μ ≤ D) :
    c * sSup (f '' O) ≤ D := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa only [zero_mul] using hD
  · rw [mul_comm, ← le_div_iff₀ hcpos]
    exact Real.sSup_le (fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ (le_div_iff₀ hcpos).2
      (by rw [mul_comm]; exact hle μ hμ)) (div_nonneg hD hcpos.le)

private theorem rpow_interp_self_podn {x θ : ℝ} (hx : 0 ≤ x) : x ^ θ * x ^ (1 - θ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · by_cases h0 : θ = 0; · simp [h0]
    by_cases h1 : θ = 1; · simp [h1]
    simp [Real.zero_rpow h0, Real.zero_rpow (sub_ne_zero.2 (Ne.symm h1))]
  · rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]

private theorem multiIdxDeriv_zero_fun {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Set (Fin p → ℝ)) (α : Fin p → ℕ) (μ : Fin p → ℝ) :
    multiIdxDeriv O α (0 : (Fin p → ℝ) → E) μ = 0 := by
  by_cases h0 : multiIdxOrder α = 0
  · rw [multiIdxDeriv_apply]
    have hz : ∀ {n : ℕ} (_ : n = 0) (v : Fin n → Fin p → ℝ),
        iteratedFDerivWithin ℝ n (0 : (Fin p → ℝ) → E) O μ v = 0 := by
      rintro n rfl v; exact iteratedFDerivWithin_zero_apply v
    exact hz h0 _
  · rw [multiIdxDeriv_apply, show (0 : (Fin p → ℝ) → E) = fun _ ↦ 0 from rfl,
      iteratedFDerivWithin_const_of_ne h0 0 O]; simp

private theorem multiIdxDeriv_const_of_order_zero {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (O : Set (Fin p → ℝ)) {α : Fin p → ℕ} (h0 : multiIdxOrder α = 0)
    (c : E) (μ : Fin p → ℝ) :
    multiIdxDeriv O α (fun _ ↦ c) μ = c := by
  rw [multiIdxDeriv_apply]
  have hz : ∀ {n : ℕ} (_ : n = 0) (v : Fin n → Fin p → ℝ),
      iteratedFDerivWithin ℝ n (fun _ : Fin p → ℝ ↦ c) O μ v = c := by
    rintro n rfl v; exact iteratedFDerivWithin_zero_apply v
  exact hz h0 _

private theorem multiIdxDeriv_const_of_order_ne {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (O : Set (Fin p → ℝ)) {α : Fin p → ℕ} (h0 : multiIdxOrder α ≠ 0)
    (c : E) (μ : Fin p → ℝ) :
    multiIdxDeriv O α (fun _ ↦ c) μ = 0 := by
  rw [multiIdxDeriv_apply, iteratedFDerivWithin_const_of_ne h0 c O]; simp

private theorem multiIdxOrder_sub_of_le {p : ℕ} {α β : Fin p → ℕ} (hβ : β ≤ α) :
    multiIdxOrder (α - β) = multiIdxOrder α - multiIdxOrder β := by
  simp only [multiIdxOrder_apply, Pi.sub_apply]
  exact (Nat.sub_eq_of_eq_add (by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Nat.sub_add_cancel (hβ i)).symm)).symm

private theorem multiIdxOrder_add_sub_of_le {p : ℕ} {α β : Fin p → ℕ} (hβ : β ≤ α) :
    multiIdxOrder β + multiIdxOrder (α - β) = multiIdxOrder α := by
  rw [multiIdxOrder_sub_of_le hβ]
  simp only [multiIdxOrder_apply]
  exact Nat.add_sub_of_le (Finset.sum_le_sum fun i _ ↦ hβ i)

private theorem multiIdxOrder_le_of_le {p : ℕ} {α β : Fin p → ℕ} (hβ : β ≤ α) :
    multiIdxOrder β ≤ multiIdxOrder α := by
  simp only [multiIdxOrder_apply]
  exact Finset.sum_le_sum fun i _ ↦ hβ i

private theorem multiIdxOrder_sub_le {p : ℕ} (α β : Fin p → ℕ) :
    multiIdxOrder (α - β) ≤ multiIdxOrder α := by
  simp only [multiIdxOrder_apply, Pi.sub_apply]
  exact Finset.sum_le_sum fun i _ ↦ Nat.sub_le (α i) (β i)

private theorem multiIdxChooseSum_pos (p q : ℕ) :
    0 < ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ) := by
  have h0_mem : (0 : Fin p → ℕ) ∈ multiIdxSet q := by
    rw [mem_multiIdxSet, multiIdxOrder_zero]; exact Nat.zero_le q
  have h00_mem : (0 : Fin p → ℕ) ∈ multiIdxLe (0 : Fin p → ℕ) := by rw [mem_multiIdxLe]
  have hterm : (1 : ℝ) ≤ ∑ β ∈ multiIdxLe (0 : Fin p → ℕ), (multiIdxChoose 0 β : ℝ) := by
    have hle := Finset.single_le_sum
      (f := fun β : Fin p → ℕ ↦ (multiIdxChoose (0 : Fin p → ℕ) β : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) h00_mem
    simpa only [multiIdxChoose_apply, Nat.choose_self, Finset.prod_const_one, Nat.cast_one]
      using hle
  exact lt_of_lt_of_le zero_lt_one (hterm.trans (Finset.single_le_sum
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) h0_mem))

variable {p : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

/-- Predicate `HasParamOffDiagBound q s O T` asserting `C^q` regularity on `O` and uniform
order-`(s - |α|)` off-diagonal bounds on all multi-index derivatives `∂_μ^α T(μ)` (`|α| ≤ q`). -/
def HasParamOffDiagBound (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ))
    (T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) : Prop :=
  ContDiffOn ℝ q T O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α ≤ q →
    (∀ μ ∈ O, HasOffDiagBound (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) ∧
      BddAbove ((fun μ ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O)

theorem hasParamOffDiagBound_def (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ))
    (T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) :
    HasParamOffDiagBound q s O T ↔ ContDiffOn ℝ q T O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α ≤ q →
      (∀ μ ∈ O, HasOffDiagBound (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) ∧
        BddAbove ((fun μ ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O) :=
  Iff.rfl

@[simp, grind =]
theorem hasParamOffDiagBound_iff (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ))
    (T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) :
    HasParamOffDiagBound q s O T ↔ ContDiffOn ℝ q T O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α ≤ q →
      (∀ μ ∈ O, HasOffDiagBound (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) ∧
        BddAbove ((fun μ ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O) :=
  Iff.rfl

/-- Weighted parameter off-diagonal operator norm
`‖T‖_{O-d, s}^{q, γ, O} = ∑_{|α| ≤ q} γ^{|α|} sup_{μ ∈ O} ‖∂_μ^α T(μ)‖_{O-d, s - |α|}`. -/
def paramOffDiagNorm (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ))
    (T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) : ℝ :=
  ∑ α ∈ multiIdxSet q, γ ^ (multiIdxOrder α) *
    sSup ((fun μ ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O)

theorem paramOffDiagNorm_def (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ))
    (T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) :
    paramOffDiagNorm q γ s O T = ∑ α ∈ multiIdxSet q, γ ^ (multiIdxOrder α) *
      sSup ((fun μ ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O) := by
  rfl

@[simp, grind =]
theorem paramOffDiagNorm_apply (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ))
    (T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) :
    paramOffDiagNorm q γ s O T = ∑ α ∈ multiIdxSet q, γ ^ (multiIdxOrder α) *
      sSup ((fun μ ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O) := by
  rfl

private theorem term_le_paramOffDiagNorm {q : ℕ} {γ s : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)}
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) {β : Fin p → ℕ} (hβ : multiIdxOrder β ≤ q)
    {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    γ ^ multiIdxOrder β * offDiagNorm (s - multiIdxOrder β) (multiIdxDeriv O β T μ) ≤
      paramOffDiagNorm q γ s O T := by
  rw [paramOffDiagNorm_apply]
  refine (mul_le_mul_of_nonneg_left
    (le_csSup (hT.2 β hβ).2 (mem_image_of_mem _ hμ)) (pow_nonneg hγ _)).trans ?_
  exact Finset.single_le_sum
    (f := fun α ↦ γ ^ multiIdxOrder α *
      sSup ((fun ν ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α T ν)) '' O))
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦
      h ▸ offDiagNorm_nonneg _ _))
    (mem_multiIdxSet.2 hβ)

theorem paramOffDiagNorm_nonneg {q : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) (O : Set (Fin p → ℝ))
    (T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) :
    0 ≤ paramOffDiagNorm q γ s O T :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hγ _)
    (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _)

theorem hasParamOffDiagBound_zero (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ)) :
    HasParamOffDiagBound q s O
      (0 : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) :=
  ⟨contDiffOn_const, fun α _ ↦ ⟨fun μ _ ↦ by
    rw [multiIdxDeriv_zero_fun]; exact hasOffDiagBound_zero_op _, ⟨0, fun _ ⟨μ, _, hy⟩ ↦ by
    rw [← hy]; dsimp only; rw [multiIdxDeriv_zero_fun, offDiagNorm_zero_op]⟩⟩⟩

theorem paramOffDiagNorm_zero (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ)) :
    paramOffDiagNorm q γ s O
      (0 : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) = 0 := by
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have himg : (fun μ ↦ offDiagNorm (s - multiIdxOrder α)
      (multiIdxDeriv O α
        (0 : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) μ)) ''
      O ⊆ {0} := by
    rintro _ ⟨μ, _, rfl⟩; dsimp only; rw [multiIdxDeriv_zero_fun, offDiagNorm_zero_op]; rfl
  have hs : sSup ((fun μ ↦ offDiagNorm (s - multiIdxOrder α)
      (multiIdxDeriv O α
        (0 : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)) μ)) ''
      O) = 0 :=
    le_antisymm (Real.sSup_le (fun x hx ↦ by simp only [Set.mem_singleton_iff.1 (himg hx)]; rfl)
      le_rfl) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _)
  rw [hs, mul_zero]

theorem hasParamOffDiagBound_const (q : ℕ) {s : ℝ} (O : Set (Fin p → ℝ))
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀} (hA : HasOffDiagBound s A) :
    HasParamOffDiagBound q s O (fun _ ↦ A) := by
  refine ⟨contDiffOn_const, fun α _ ↦ ?_⟩
  by_cases h0 : multiIdxOrder α = 0
  · have hsub : s - multiIdxOrder α = s := by rw [h0, Nat.cast_zero, sub_zero]
    refine ⟨fun μ _ ↦ ?_, ⟨offDiagNorm s A, fun _ ⟨μ, _, hy⟩ ↦ ?_⟩⟩
    · rw [multiIdxDeriv_const_of_order_zero O h0 A μ, hsub]; exact hA
    · rw [← hy]; dsimp only; rw [multiIdxDeriv_const_of_order_zero O h0 A μ, hsub]
  · refine ⟨fun μ _ ↦ ?_, ⟨0, fun _ ⟨μ, _, hy⟩ ↦ ?_⟩⟩
    · rw [multiIdxDeriv_const_of_order_ne O h0 A μ]; exact hasOffDiagBound_zero_op _
    · rw [← hy]; dsimp only; rw [multiIdxDeriv_const_of_order_ne O h0 A μ, offDiagNorm_zero_op]

theorem paramOffDiagNorm_const_le (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ))
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    paramOffDiagNorm q γ s O (fun _ ↦ A) ≤ offDiagNorm s A := by
  rw [paramOffDiagNorm_apply]
  have h0_mem : (0 : Fin p → ℕ) ∈ multiIdxSet q := by
    rw [mem_multiIdxSet, multiIdxOrder_zero]; exact Nat.zero_le q
  have hterm : ∀ α ∈ multiIdxSet q, γ ^ multiIdxOrder α *
      sSup ((fun μ ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α (fun _ ↦ A) μ)) '' O) =
      if α = 0 then sSup ((fun _ : Fin p → ℝ ↦ offDiagNorm s A) '' O) else 0 := by
    intro α _
    by_cases hα : α = 0
    · subst hα
      simp only [multiIdxOrder_zero, pow_zero, Nat.cast_zero, sub_zero, one_mul, ↓reduceIte]
      congr 1; ext y; constructor <;> rintro ⟨μ, hμ, rfl⟩ <;> refine ⟨μ, hμ, ?_⟩
      · exact (congrArg (offDiagNorm s)
          (multiIdxDeriv_const_of_order_zero O (multiIdxOrder_zero p) A μ)).symm
      · exact congrArg (offDiagNorm s)
          (multiIdxDeriv_const_of_order_zero O (multiIdxOrder_zero p) A μ)
    · have hord : multiIdxOrder α ≠ 0 := fun h ↦ hα (funext fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (by rw [← multiIdxOrder_apply]; exact h.le)))
      have himg : (fun μ ↦ offDiagNorm (s - multiIdxOrder α)
          (multiIdxDeriv O α (fun _ ↦ A) μ)) '' O ⊆ {0} := by
        rintro _ ⟨μ, _, rfl⟩; dsimp only
        rw [multiIdxDeriv_const_of_order_ne O hord A μ, offDiagNorm_zero_op]; rfl
      have hs : sSup ((fun μ ↦ offDiagNorm (s - multiIdxOrder α)
          (multiIdxDeriv O α (fun _ ↦ A) μ)) '' O) = 0 :=
        le_antisymm (Real.sSup_le (fun x hx ↦ by simp only [Set.mem_singleton_iff.1 (himg hx)]; rfl)
          le_rfl) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _)
      rw [hs, mul_zero]; simp [hα]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd h0_mem h]
  exact Real.sSup_le (fun _ ⟨_, _, h⟩ ↦ h ▸ le_rfl) (offDiagNorm_nonneg s A)

theorem paramOffDiagNorm_const (q : ℕ) (γ s : ℝ) {O : Set (Fin p → ℝ)} (hO : O.Nonempty)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    paramOffDiagNorm q γ s O (fun _ ↦ A) = offDiagNorm s A := by
  rw [paramOffDiagNorm_apply]
  have h0_mem : (0 : Fin p → ℕ) ∈ multiIdxSet q := by
    rw [mem_multiIdxSet, multiIdxOrder_zero]; exact Nat.zero_le q
  have hterm : ∀ α ∈ multiIdxSet q, γ ^ multiIdxOrder α *
      sSup ((fun μ ↦ offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α (fun _ ↦ A) μ)) '' O) =
      if α = 0 then offDiagNorm s A else 0 := by
    intro α _
    by_cases hα : α = 0
    · subst hα
      have himg : (fun μ ↦ offDiagNorm (s - multiIdxOrder (0 : Fin p → ℕ))
          (multiIdxDeriv O (0 : Fin p → ℕ) (fun _ ↦ A) μ)) '' O = {offDiagNorm s A} := by
        ext y; constructor
        · rintro ⟨μ, _, rfl⟩; dsimp only
          rw [multiIdxDeriv_const_of_order_zero O (multiIdxOrder_zero p) A μ,
            multiIdxOrder_zero, Nat.cast_zero, sub_zero]
          rfl
        · rintro rfl; obtain ⟨μ, hμ⟩ := hO; refine ⟨μ, hμ, ?_⟩; dsimp only
          rw [multiIdxDeriv_const_of_order_zero O (multiIdxOrder_zero p) A μ,
            multiIdxOrder_zero, Nat.cast_zero, sub_zero]
      rw [himg]; simp
    · have hord : multiIdxOrder α ≠ 0 := fun h ↦ hα (funext fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (by rw [← multiIdxOrder_apply]; exact h.le)))
      have himg : (fun μ ↦ offDiagNorm (s - multiIdxOrder α)
          (multiIdxDeriv O α (fun _ ↦ A) μ)) '' O ⊆ {0} := by
        rintro _ ⟨μ, _, rfl⟩; dsimp only
        rw [multiIdxDeriv_const_of_order_ne O hord A μ, offDiagNorm_zero_op]; rfl
      have hs : sSup ((fun μ ↦ offDiagNorm (s - multiIdxOrder α)
          (multiIdxDeriv O α (fun _ ↦ A) μ)) '' O) = 0 :=
        le_antisymm (Real.sSup_le (fun x hx ↦ by simp only [Set.mem_singleton_iff.1 (himg hx)]; rfl)
          le_rfl) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _)
      rw [hs, mul_zero]; simp [hα]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd h0_mem h]

theorem hasParamOffDiagBound_id (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ)) :
    HasParamOffDiagBound q s O
      (fun _ ↦ ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) :=
  hasParamOffDiagBound_const q O (hasOffDiagBound_id s)

theorem paramOffDiagNorm_id (q : ℕ) (γ s : ℝ) {O : Set (Fin p → ℝ)} (hO : O.Nonempty) :
    paramOffDiagNorm q γ s O
      (fun _ ↦ ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) r₀)) = 1 :=
  (paramOffDiagNorm_const q γ s hO _).trans (offDiagNorm_id s)

theorem HasParamOffDiagBound.add {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T₁ T₂ : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (h₁ : HasParamOffDiagBound q s O T₁) (h₂ : HasParamOffDiagBound q s O T₂) :
    HasParamOffDiagBound q s O (T₁ + T₂) := by
  refine ⟨h₁.1.add h₂.1, fun α hα ↦ ⟨fun μ hμ ↦ ?_, bddAbove_image_add (h₁.2 α hα).2
    (h₂.2 α hα).2 fun μ hμ ↦ ?_⟩⟩
  · rw [multiIdxDeriv_add hO (h₁.1.of_le (by exact_mod_cast hα))
      (h₂.1.of_le (by exact_mod_cast hα)) hμ]
    exact (h₁.2 α hα).1 μ hμ |>.add ((h₂.2 α hα).1 μ hμ)
  · rw [multiIdxDeriv_add hO (h₁.1.of_le (by exact_mod_cast hα))
      (h₂.1.of_le (by exact_mod_cast hα)) hμ]
    exact offDiagNorm_add_le ((h₁.2 α hα).1 μ hμ) ((h₂.2 α hα).1 μ hμ)

theorem paramOffDiagNorm_add_le {q : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {s : ℝ} {O : Set (Fin p → ℝ)}
    (hO : IsOpen O)
    {T₁ T₂ : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (h₁ : HasParamOffDiagBound q s O T₁) (h₂ : HasParamOffDiagBound q s O T₂) :
    paramOffDiagNorm q γ s O (T₁ + T₂) ≤
      paramOffDiagNorm q γ s O T₁ + paramOffDiagNorm q γ s O T₂ := by
  rw [paramOffDiagNorm_apply, paramOffDiagNorm_apply, paramOffDiagNorm_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α hα ↦ ?_; rw [← mul_add]
  have hαq : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  refine mul_le_mul_of_nonneg_left (sSup_image_add_le (fun _ ↦ offDiagNorm_nonneg _ _)
    (fun _ ↦ offDiagNorm_nonneg _ _) (h₁.2 α hαq).2 (h₂.2 α hαq).2 fun μ hμ ↦ ?_)
    (pow_nonneg hγ _)
  rw [multiIdxDeriv_add hO (h₁.1.of_le (by exact_mod_cast hαq))
    (h₂.1.of_le (by exact_mod_cast hαq)) hμ]
  exact offDiagNorm_add_le ((h₁.2 α hαq).1 μ hμ) ((h₂.2 α hαq).1 μ hμ)

private def smulOpCLM (c : ℂ) :
    (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) →L[ℝ]
      (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :=
  (c • ContinuousLinearMap.id ℂ
    (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)).restrictScalars ℝ

private theorem smulOpCLM_apply {c : ℂ}
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) :
    smulOpCLM (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) c A = c • A := rfl

theorem HasParamOffDiagBound.smul {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O) (c : ℂ)
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) :
    HasParamOffDiagBound q s O (fun μ ↦ c • T μ) := by
  let L := smulOpCLM (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) c
  have hfn : (fun μ ↦ c • T μ) = ⇑L ∘ T := rfl
  refine ⟨hfn ▸ L.contDiff.comp_contDiffOn hT.1, fun α hα ↦ ⟨fun μ hμ ↦ ?_,
    bddAbove_image_mul (hT.2 α hα).2 (norm_nonneg c) fun μ hμ ↦ ?_⟩⟩
  · rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hα)) hμ, smulOpCLM_apply]
    exact ((hT.2 α hα).1 μ hμ).smul c
  · rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hα)) hμ, smulOpCLM_apply,
      offDiagNorm_smul]

theorem paramOffDiagNorm_smul {q : ℕ} {γ s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O) (c : ℂ)
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) :
    paramOffDiagNorm q γ s O (fun μ ↦ c • T μ) = ‖c‖ * paramOffDiagNorm q γ s O T := by
  let L := smulOpCLM (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) c
  have hfn : (fun μ ↦ c • T μ) = ⇑L ∘ T := rfl
  rw [paramOffDiagNorm_apply, paramOffDiagNorm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαq : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  have himg : (fun μ ↦ offDiagNorm (s - multiIdxOrder α)
      (multiIdxDeriv O α (fun ν ↦ c • T ν) μ)) '' O =
      (fun μ ↦ ‖c‖ * offDiagNorm (s - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O := by
    ext y; constructor <;> rintro ⟨μ, hμ, rfl⟩ <;> refine ⟨μ, hμ, ?_⟩ <;> dsimp only <;>
      rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hαq)) hμ,
        smulOpCLM_apply, offDiagNorm_smul]
  rw [himg, sSup_image_smul_eq (fun _ ↦ offDiagNorm_nonneg _ _) (hT.2 α hαq).2 (norm_nonneg c)]
  ring

theorem HasParamOffDiagBound.smul_real {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    (c : ℝ) {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) :
    HasParamOffDiagBound q s O (fun μ ↦ c • T μ) := by
  simpa only [← algebraMap_smul ℂ c, Complex.coe_algebraMap] using hT.smul hO (c : ℂ)

theorem paramOffDiagNorm_smul_real {q : ℕ} {γ s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    (c : ℝ) {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) :
    paramOffDiagNorm q γ s O (fun μ ↦ c • T μ) = |c| * paramOffDiagNorm q γ s O T := by
  simpa only [← algebraMap_smul ℂ c, Complex.coe_algebraMap, Complex.norm_real,
    Real.norm_eq_abs] using paramOffDiagNorm_smul (γ := γ) hO (c : ℂ) hT

theorem HasParamOffDiagBound.neg {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) :
    HasParamOffDiagBound q s O (-T) := by
  simpa only [Pi.neg_def, neg_one_smul] using hT.smul hO (-1)

theorem paramOffDiagNorm_neg {q : ℕ} {γ s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) :
    paramOffDiagNorm q γ s O (-T) = paramOffDiagNorm q γ s O T := by
  simpa only [Pi.neg_def, neg_one_smul, norm_neg, norm_one, one_mul] using
    paramOffDiagNorm_smul (γ := γ) hO (-1) hT

theorem HasParamOffDiagBound.sub {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T₁ T₂ : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (h₁ : HasParamOffDiagBound q s O T₁) (h₂ : HasParamOffDiagBound q s O T₂) :
    HasParamOffDiagBound q s O (T₁ - T₂) := by
  rw [sub_eq_add_neg]; exact h₁.add hO (h₂.neg hO)

theorem paramOffDiagNorm_sub_le {q : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {s : ℝ} {O : Set (Fin p → ℝ)}
    (hO : IsOpen O)
    {T₁ T₂ : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (h₁ : HasParamOffDiagBound q s O T₁) (h₂ : HasParamOffDiagBound q s O T₂) :
    paramOffDiagNorm q γ s O (T₁ - T₂) ≤
      paramOffDiagNorm q γ s O T₁ + paramOffDiagNorm q γ s O T₂ := by
  rw [sub_eq_add_neg]
  exact (paramOffDiagNorm_add_le hγ hO h₁ (h₂.neg hO)).trans_eq (by rw [paramOffDiagNorm_neg hO h₂])

theorem HasParamOffDiagBound.mono_q {q₁ q₂ : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)}
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hq : q₁ ≤ q₂) (hT : HasParamOffDiagBound q₂ s O T) :
    HasParamOffDiagBound q₁ s O T :=
  ⟨hT.1.of_le (by exact_mod_cast hq), fun α hα ↦ hT.2 α (hα.trans hq)⟩

theorem paramOffDiagNorm_mono_q {q₁ q₂ : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) (O : Set (Fin p → ℝ))
    (T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀))
    (hq : q₁ ≤ q₂) :
    paramOffDiagNorm q₁ γ s O T ≤ paramOffDiagNorm q₂ γ s O T :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hα ↦ mem_multiIdxSet.2 ((mem_multiIdxSet.1 hα).trans hq))
    fun _ _ _ ↦ mul_nonneg (pow_nonneg hγ _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _)

theorem HasParamOffDiagBound.mono_s {q : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {O : Set (Fin p → ℝ)}
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s₂ O T) :
    HasParamOffDiagBound q s₁ O T :=
  ⟨hT.1, fun α hα ↦
    ⟨fun μ hμ ↦ ((hT.2 α hα).1 μ hμ).of_le (sub_le_sub_right h _),
     bddAbove_image_le (hT.2 α hα).2 fun μ hμ ↦
       offDiagNorm_mono (sub_le_sub_right h _) ((hT.2 α hα).1 μ hμ)⟩⟩

theorem paramOffDiagNorm_mono_s {q : ℕ} {γ s₁ s₂ : ℝ} (hγ : 0 ≤ γ) (h : s₁ ≤ s₂)
    {O : Set (Fin p → ℝ)}
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s₂ O T) :
    paramOffDiagNorm q γ s₁ O T ≤ paramOffDiagNorm q γ s₂ O T := by
  rw [paramOffDiagNorm_apply, paramOffDiagNorm_apply]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hαq : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  have hsSup : sSup ((fun μ ↦ offDiagNorm (s₁ - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O) ≤
      1 * sSup ((fun μ ↦ offDiagNorm (s₂ - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O) :=
    sSup_image_mul_le (fun _ ↦ offDiagNorm_nonneg _ _) (hT.2 α hαq).2 zero_le_one fun μ hμ ↦ by
      rw [one_mul]; exact offDiagNorm_mono (sub_le_sub_right h _) ((hT.2 α hαq).1 μ hμ)
  rw [one_mul] at hsSup
  exact mul_le_mul_of_nonneg_left hsSup (pow_nonneg hγ _)

end Basic

/-! ### 2. Frequency Truncation Projector Estimates -/

section Cutoffs

variable {p : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

theorem HasParamOffDiagBound.toeplitzTrunc {q : ℕ} {s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) :
    HasParamOffDiagBound q (s + t) O (fun μ ↦ toeplitzTrunc N (T μ)) := by
  let L := (toeplitzTruncCLM (ι₁ := ι₁) (ι₂ := ι₂) r₀ N).restrictScalars ℝ
  have hfn : (fun μ ↦ UnitAddTorus.toeplitzTrunc N (T μ)) = ⇑L ∘ T :=
    funext fun μ ↦ (toeplitzTruncCLM_apply N (T μ)).symm
  refine ⟨hfn ▸ L.contDiff.comp_contDiffOn hT.1, fun α hα ↦ ⟨fun μ hμ ↦ ?_,
    bddAbove_image_mul (hT.2 α hα).2 (Real.rpow_nonneg (Nat.cast_nonneg N) t) fun μ hμ ↦ ?_⟩⟩
  · rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hα)) hμ,
      ContinuousLinearMap.coe_restrictScalars', toeplitzTruncCLM_apply]
    exact hasOffDiagBound_toeplitzTrunc _ N _
  · rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hα)) hμ,
      ContinuousLinearMap.coe_restrictScalars', toeplitzTruncCLM_apply,
      show s + t - multiIdxOrder α = (s - multiIdxOrder α) + t by ring]
    exact offDiagNorm_toeplitzTrunc_le ht hN ((hT.2 α hα).1 μ hμ)

/-- **Exact constant-1 parameter off-diagonal low-pass projector bound**. -/
theorem paramOffDiagNorm_toeplitzTrunc_le {q : ℕ} {γ s t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    {N : ℕ} (hN : 1 ≤ N) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s O T) :
    paramOffDiagNorm q γ (s + t) O (fun μ ↦ toeplitzTrunc N (T μ)) ≤
      (N : ℝ) ^ t * paramOffDiagNorm q γ s O T := by
  let L := (toeplitzTruncCLM (ι₁ := ι₁) (ι₂ := ι₂) r₀ N).restrictScalars ℝ
  have hfn : (fun μ ↦ UnitAddTorus.toeplitzTrunc N (T μ)) = ⇑L ∘ T :=
    funext fun μ ↦ (toeplitzTruncCLM_apply N (T μ)).symm
  rw [paramOffDiagNorm_apply, paramOffDiagNorm_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hαq : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  rw [← mul_assoc, mul_comm ((N : ℝ) ^ t) _, mul_assoc]
  refine mul_le_mul_of_nonneg_left (sSup_image_mul_le (fun _ ↦ offDiagNorm_nonneg _ _)
    (hT.2 α hαq).2 (Real.rpow_nonneg (Nat.cast_nonneg N) t) fun μ hμ ↦ ?_) (pow_nonneg hγ _)
  rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hαq)) hμ,
    ContinuousLinearMap.coe_restrictScalars', toeplitzTruncCLM_apply,
    show s + t - multiIdxOrder α = (s - multiIdxOrder α) + t by ring]
  exact offDiagNorm_toeplitzTrunc_le ht hN ((hT.2 α hαq).1 μ hμ)

theorem HasParamOffDiagBound.toeplitzTruncPerp {q : ℕ} {s t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : 1 ≤ N) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q (s + t) O T) :
    HasParamOffDiagBound q s O (fun μ ↦ toeplitzTruncPerp N (T μ)) := by
  let L := (toeplitzTruncPerpCLM (ι₁ := ι₁) (ι₂ := ι₂) r₀ N).restrictScalars ℝ
  have hfn : (fun μ ↦ UnitAddTorus.toeplitzTruncPerp N (T μ)) = ⇑L ∘ T :=
    funext fun μ ↦ (toeplitzTruncPerpCLM_apply N (T μ)).symm
  refine ⟨hfn ▸ L.contDiff.comp_contDiffOn hT.1, fun α hα ↦ ⟨fun μ hμ ↦ ?_,
    bddAbove_image_mul (hT.2 α hα).2 (Real.rpow_nonneg (Nat.cast_nonneg N) (-t))
      fun μ hμ ↦ ?_⟩⟩
  · rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hα)) hμ,
      ContinuousLinearMap.coe_restrictScalars', toeplitzTruncPerpCLM_apply]
    have hbd := ((hT.2 α hα).1 μ hμ).toeplitzTruncPerp N
    rw [show s + t - multiIdxOrder α = (s - multiIdxOrder α) + t by ring] at hbd
    exact hbd.of_le (le_add_of_nonneg_right ht)
  · rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hα)) hμ,
      ContinuousLinearMap.coe_restrictScalars', toeplitzTruncPerpCLM_apply]
    have hbd := (hT.2 α hα).1 μ hμ
    rw [show s + t - multiIdxOrder α = (s - multiIdxOrder α) + t by ring] at hbd ⊢
    exact offDiagNorm_toeplitzTruncPerp_le ht hN hbd

/-- **Exact constant-1 parameter off-diagonal high-pass projector bound**. -/
theorem paramOffDiagNorm_toeplitzTruncPerp_le {q : ℕ} {γ s t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    {N : ℕ} (hN : 1 ≤ N) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q (s + t) O T) :
    paramOffDiagNorm q γ s O (fun μ ↦ toeplitzTruncPerp N (T μ)) ≤
      (N : ℝ) ^ (-t) * paramOffDiagNorm q γ (s + t) O T := by
  let L := (toeplitzTruncPerpCLM (ι₁ := ι₁) (ι₂ := ι₂) r₀ N).restrictScalars ℝ
  have hfn : (fun μ ↦ UnitAddTorus.toeplitzTruncPerp N (T μ)) = ⇑L ∘ T :=
    funext fun μ ↦ (toeplitzTruncPerpCLM_apply N (T μ)).symm
  rw [paramOffDiagNorm_apply, paramOffDiagNorm_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hαq : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  rw [← mul_assoc, mul_comm ((N : ℝ) ^ (-t)) _, mul_assoc]
  refine mul_le_mul_of_nonneg_left (sSup_image_mul_le (fun _ ↦ offDiagNorm_nonneg _ _)
    (hT.2 α hαq).2 (Real.rpow_nonneg (Nat.cast_nonneg N) (-t)) fun μ hμ ↦ ?_)
    (pow_nonneg hγ _)
  rw [hfn, L.multiIdxDeriv_comp_left hO (hT.1.of_le (by exact_mod_cast hαq)) hμ,
    ContinuousLinearMap.coe_restrictScalars', toeplitzTruncPerpCLM_apply]
  have hbd := (hT.2 α hαq).1 μ hμ
  rw [show s + t - multiIdxOrder α = (s - multiIdxOrder α) + t by ring] at hbd ⊢
  exact offDiagNorm_toeplitzTruncPerp_le ht hN hbd

end Cutoffs

/-! ### 3. Weighted Parameter Off-Diagonal Interpolation -/

section Interpolation

variable {p : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

/-- **Weighted parameter off-diagonal interpolation inequality**. -/
theorem paramOffDiagNorm_interp_le {q : ℕ} {γ s₁ s₂ s₃ θ : ℝ} (hγ : 0 ≤ γ) (hs₁₂ : s₁ ≤ s₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs₃ : s₃ = θ * s₁ + (1 - θ) * s₂)
    {O : Set (Fin p → ℝ)}
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : HasParamOffDiagBound q s₂ O T) :
    paramOffDiagNorm q γ s₃ O T ≤
      paramOffDiagNorm q γ s₁ O T ^ θ * paramOffDiagNorm q γ s₂ O T ^ (1 - θ) := by
  have h1 := hT.mono_s hs₁₂
  rw [paramOffDiagNorm_apply, paramOffDiagNorm_apply, paramOffDiagNorm_apply]
  refine sum_rpow_interp_le (multiIdxSet q)
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _))
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _))
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _))
    hθ0 hθ1 fun α hα ↦ ?_
  have hαq : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  let A := sSup ((fun μ ↦ offDiagNorm (s₁ - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O)
  let B := sSup ((fun μ ↦ offDiagNorm (s₂ - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O)
  have hA0 : 0 ≤ A := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _
  have hB0 : 0 ≤ B := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ offDiagNorm_nonneg _ _
  have hsSup : sSup ((fun μ ↦ offDiagNorm (s₃ - multiIdxOrder α) (multiIdxDeriv O α T μ)) '' O) ≤
      A ^ θ * B ^ (1 - θ) := by
    refine Real.sSup_le ?_ (mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _))
    rintro _ ⟨μ, hμ, rfl⟩; dsimp only
    exact (offDiagNorm_interp_le (sub_le_sub_right hs₁₂ _) hθ0 hθ1
      (by rw [hs₃]; ring) ((hT.2 α hαq).1 μ hμ)).trans (mul_le_mul
        (Real.rpow_le_rpow (offDiagNorm_nonneg _ _)
          (le_csSup (h1.2 α hαq).2 (mem_image_of_mem _ hμ)) hθ0)
        (Real.rpow_le_rpow (offDiagNorm_nonneg _ _)
          (le_csSup (hT.2 α hαq).2 (mem_image_of_mem _ hμ)) (sub_nonneg.2 hθ1))
        (Real.rpow_nonneg (offDiagNorm_nonneg _ _) _) (Real.rpow_nonneg hA0 _))
  rw [Real.mul_rpow (pow_nonneg hγ _) hA0, Real.mul_rpow (pow_nonneg hγ _) hB0]
  refine (mul_le_mul_of_nonneg_left hsSup (pow_nonneg hγ _)).trans_eq ?_
  calc γ ^ multiIdxOrder α * (A ^ θ * B ^ (1 - θ))
      = ((γ ^ multiIdxOrder α) ^ θ * (γ ^ multiIdxOrder α) ^ (1 - θ)) * (A ^ θ * B ^ (1 - θ)) := by
        rw [rpow_interp_self_podn (pow_nonneg hγ _)]
    _ = _ := by ring

end Interpolation

/-! ### 4. Tame Composition for Parameter-Dependent Time-Toeplitz Families -/

section Composition

variable {p : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

/-- Multi-index parameter derivatives preserve the time-Toeplitz property on open sets. -/
theorem isTimeToeplitz_multiIdxDeriv {O : Set (Fin p → ℝ)} (hO : IsOpen O) {α : Fin p → ℕ}
    {T : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hT : ContDiffOn ℝ (multiIdxOrder α) T O) (hTT : ∀ ν ∈ O, IsTimeToeplitz (T ν))
    {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    IsTimeToeplitz (multiIdxDeriv O α T μ) := by
  rw [isTimeToeplitz_iff]
  intro l l₀ j j₀
  let L₁ := (fourierMatrixCoeffCLM (ι₁ := ι₁) (ι₂ := ι₂) r₀ l₀ l j₀ j).restrictScalars ℝ
  let L₂ := (fourierMatrixCoeffCLM (ι₁ := ι₁) (ι₂ := ι₂) r₀ 0 (l - l₀) j₀ j).restrictScalars ℝ
  have h1 : fourierMatrixCoeff (multiIdxDeriv O α T μ) l₀ l j₀ j =
      multiIdxDeriv O α (fun ν ↦ fourierMatrixCoeff (T ν) l₀ l j₀ j) μ := by
    have hL1 : (⇑L₁ ∘ T) = fun ν ↦ fourierMatrixCoeff (T ν) l₀ l j₀ j :=
      funext fun ν ↦ fourierMatrixCoeffCLM_apply (T ν) l₀ l j₀ j
    rw [← fourierMatrixCoeffCLM_apply (multiIdxDeriv O α T μ) l₀ l j₀ j]
    exact (L₁.multiIdxDeriv_comp_left hO hT hμ).symm.trans (by rw [hL1])
  have h2 : fourierMatrixCoeff (multiIdxDeriv O α T μ) 0 (l - l₀) j₀ j =
      multiIdxDeriv O α (fun ν ↦ fourierMatrixCoeff (T ν) 0 (l - l₀) j₀ j) μ := by
    have hL2 : (⇑L₂ ∘ T) = fun ν ↦ fourierMatrixCoeff (T ν) 0 (l - l₀) j₀ j :=
      funext fun ν ↦ fourierMatrixCoeffCLM_apply (T ν) 0 (l - l₀) j₀ j
    rw [← fourierMatrixCoeffCLM_apply (multiIdxDeriv O α T μ) 0 (l - l₀) j₀ j]
    exact (L₂.multiIdxDeriv_comp_left hO hT hμ).symm.trans (by rw [hL2])
  rw [h1, h2, multiIdxDeriv_apply, multiIdxDeriv_apply,
    iteratedFDerivWithin_congr (fun ν hν ↦ (isTimeToeplitz_iff _).1 (hTT ν hν) l l₀ j j₀) hμ]

private def compBilinR (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (X →L[ℂ] X) →L[ℝ] (X →L[ℂ] X) →L[ℝ] (X →L[ℂ] X) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ (X →L[ℂ] X) (X →L[ℂ] X) ℝ ℝ
    ).toContinuousLinearMap.comp ((ContinuousLinearMap.compL ℂ X X X).restrictScalars ℝ)

private theorem compBilinR_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A₁ A₂ : X →L[ℂ] X) : compBilinR X A₁ A₂ = A₁.comp A₂ := rfl

private theorem hasOffDiagBound_sum {κ : Type*} {s : ℝ} (S : Finset κ)
    (F : κ → FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (hF : ∀ i ∈ S, HasOffDiagBound s (F i)) :
    HasOffDiagBound s (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact hasOffDiagBound_zero_op s
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem offDiagNorm_sum_le {κ : Type*} {s : ℝ} (S : Finset κ)
    (F : κ → FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (hF : ∀ i ∈ S, HasOffDiagBound s (F i)) :
    offDiagNorm s (∑ i ∈ S, F i) ≤ ∑ i ∈ S, offDiagNorm s (F i) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, offDiagNorm_zero_op]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (offDiagNorm_add_le (hF a (Finset.mem_insert_self a S))
      (hasOffDiagBound_sum S F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).trans
      (add_le_add le_rfl (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)))

end Composition

section CompositionTame

private theorem hasParamOffDiagBound_and_norm_comp_le {p q : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 + q < s₀) (hs : s₀ ≤ s) :
    ∃ C > 0, ∀ {r₀ : ℝ} {O : Set (Fin p → ℝ)}, IsOpen O →
      ∀ {T₁ T₂ : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)},
      (∀ μ ∈ O, IsTimeToeplitz (T₁ μ)) →
      HasParamOffDiagBound q s O T₁ → HasParamOffDiagBound q s O T₂ →
      HasParamOffDiagBound q s O (fun μ ↦ (T₁ μ).comp (T₂ μ)) ∧
        ∀ {γ : ℝ}, 0 ≤ γ →
          paramOffDiagNorm q γ s O (fun μ ↦ (T₁ μ).comp (T₂ μ)) ≤
            C * (paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ +
              paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) := by
  let S : ℝ := ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)
  have hS_pos : 0 < S := multiIdxChooseSum_pos p q
  have hs₀q : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀ - q := by linarith
  let C₀ : ℝ := offDiagTameConst ι₁ ι₂ (s₀ - q) s
  have hC₀_pos : 0 < C₀ := offDiagTameConst_pos hs₀q s
  refine ⟨S * C₀, mul_pos hS_pos hC₀_pos, fun {r₀} {O} hO {T₁ T₂} hTT₁ h₁ h₂ ↦ ?_⟩
  let B := compBilinR (FracSobolev (ι₁ ⊕ ι₂) r₀)
  have h₁0 : HasParamOffDiagBound q s₀ O T₁ := h₁.mono_s hs
  have h₂0 : HasParamOffDiagBound q s₀ O T₂ := h₂.mono_s hs
  have hpt : ∀ (γ : ℝ) (hγ : 0 ≤ γ) (α : Fin p → ℕ) (hα : multiIdxOrder α ≤ q)
      (μ : Fin p → ℝ) (hμ : μ ∈ O),
      HasOffDiagBound (s - multiIdxOrder α) (multiIdxDeriv O α (fun ν ↦ (T₁ ν).comp (T₂ ν)) μ) ∧
        γ ^ multiIdxOrder α *
            offDiagNorm (s - multiIdxOrder α)
              (multiIdxDeriv O α (fun ν ↦ (T₁ ν).comp (T₂ ν)) μ) ≤
          (∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)) * C₀ *
            (paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ +
              paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) := by
    intro γ hγ α hα μ hμ
    let k : ℕ := multiIdxOrder α
    have hsk : s₀ - q ≤ s - k := by
      have hkr : (k : ℝ) ≤ q := by exact_mod_cast hα
      linarith
    have hks : s - k ≤ s := sub_le_self s (Nat.cast_nonneg k)
    have hB_eq : multiIdxDeriv O α (fun ν ↦ (T₁ ν).comp (T₂ ν)) μ = ∑ β ∈ multiIdxLe α,
        (multiIdxChoose α β : ℝ) • ((multiIdxDeriv O β T₁ μ).comp (multiIdxDeriv O (α - β) T₂ μ)) :=
      B.multiIdxDeriv_bilinear hO (h₁.1.of_le (by exact_mod_cast hα))
        (h₂.1.of_le (by exact_mod_cast hα)) hμ
    have hterm_bd : ∀ β ∈ multiIdxLe α,
        HasOffDiagBound (s - k) ((multiIdxDeriv O β T₁ μ).comp (multiIdxDeriv O (α - β) T₂ μ)) ∧
          γ ^ k * offDiagNorm (s - k)
              ((multiIdxDeriv O β T₁ μ).comp (multiIdxDeriv O (α - β) T₂ μ)) ≤
            C₀ * (paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ +
              paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) := by
      intro β hβ
      have hβ_le : β ≤ α := mem_multiIdxLe.1 hβ
      have hβ_ord : multiIdxOrder β ≤ k := multiIdxOrder_le_of_le hβ_le
      have hδ_ord : multiIdxOrder (α - β) ≤ k := multiIdxOrder_sub_le α β
      have hβ_q : multiIdxOrder β ≤ q := hβ_ord.trans hα
      have hδ_q : multiIdxOrder (α - β) ≤ q := hδ_ord.trans hα
      have hsβ : s - k ≤ s - multiIdxOrder β := sub_le_sub_left (Nat.cast_le.2 hβ_ord) s
      have hsδ : s - k ≤ s - multiIdxOrder (α - β) := sub_le_sub_left (Nat.cast_le.2 hδ_ord) s
      have hs0β : s₀ - q ≤ s₀ - multiIdxOrder β := sub_le_sub_left (Nat.cast_le.2 hβ_q) s₀
      have hs0δ : s₀ - q ≤ s₀ - multiIdxOrder (α - β) := sub_le_sub_left (Nat.cast_le.2 hδ_q) s₀
      have hTTβ : IsTimeToeplitz (multiIdxDeriv O β T₁ μ) :=
        isTimeToeplitz_multiIdxDeriv hO (h₁.1.of_le (by exact_mod_cast hβ_q)) hTT₁ hμ
      have hAβ : HasOffDiagBound (s - k) (multiIdxDeriv O β T₁ μ) :=
        ((h₁.2 β hβ_q).1 μ hμ).of_le hsβ
      have hAδ : HasOffDiagBound (s - k) (multiIdxDeriv O (α - β) T₂ μ) :=
        ((h₂.2 (α - β) hδ_q).1 μ hμ).of_le hsδ
      refine ⟨hAβ.comp hs₀q hsk hTTβ hAδ, ?_⟩
      have hcomp := offDiagNorm_comp_le hs₀q hsk hTTβ hAβ hAδ
      have hc_le : offDiagTameConst ι₁ ι₂ (s₀ - q) (s - k) ≤ C₀ :=
        offDiagTameConst_mono_s hks
      have hn1_0 : offDiagNorm (s₀ - q) (multiIdxDeriv O β T₁ μ) ≤
          offDiagNorm (s₀ - multiIdxOrder β) (multiIdxDeriv O β T₁ μ) :=
        offDiagNorm_mono hs0β ((h₁0.2 β hβ_q).1 μ hμ)
      have hn2_s : offDiagNorm (s - k) (multiIdxDeriv O (α - β) T₂ μ) ≤
          offDiagNorm (s - multiIdxOrder (α - β)) (multiIdxDeriv O (α - β) T₂ μ) :=
        offDiagNorm_mono hsδ ((h₂.2 (α - β) hδ_q).1 μ hμ)
      have hn1_s : offDiagNorm (s - k) (multiIdxDeriv O β T₁ μ) ≤
          offDiagNorm (s - multiIdxOrder β) (multiIdxDeriv O β T₁ μ) :=
        offDiagNorm_mono hsβ ((h₁.2 β hβ_q).1 μ hμ)
      have hn2_0 : offDiagNorm (s₀ - q) (multiIdxDeriv O (α - β) T₂ μ) ≤
          offDiagNorm (s₀ - multiIdxOrder (α - β)) (multiIdxDeriv O (α - β) T₂ μ) :=
        offDiagNorm_mono hs0δ ((h₂0.2 (α - β) hδ_q).1 μ hμ)
      have hpow : γ ^ k = γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β) := by
        dsimp only [k]; rw [← multiIdxOrder_add_sub_of_le hβ_le, pow_add]
      have hT1s := term_le_paramOffDiagNorm hγ h₁ hβ_q hμ
      have hT20 := term_le_paramOffDiagNorm hγ h₂0 hδ_q hμ
      have hT10 := term_le_paramOffDiagNorm hγ h₁0 hβ_q hμ
      have hT2s := term_le_paramOffDiagNorm hγ h₂ hδ_q hμ
      have h102s : γ ^ k * (offDiagNorm (s₀ - q) (multiIdxDeriv O β T₁ μ) *
          offDiagNorm (s - k) (multiIdxDeriv O (α - β) T₂ μ)) ≤
          paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂ := by
        rw [hpow]
        calc (γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
              (offDiagNorm (s₀ - q) (multiIdxDeriv O β T₁ μ) *
                offDiagNorm (s - k) (multiIdxDeriv O (α - β) T₂ μ))
            = (γ ^ multiIdxOrder β * offDiagNorm (s₀ - q) (multiIdxDeriv O β T₁ μ)) *
                (γ ^ multiIdxOrder (α - β) *
                  offDiagNorm (s - k) (multiIdxDeriv O (α - β) T₂ μ)) := by ring
          _ ≤ paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂ :=
              mul_le_mul
                ((mul_le_mul_of_nonneg_left hn1_0 (pow_nonneg hγ _)).trans hT10)
                ((mul_le_mul_of_nonneg_left hn2_s (pow_nonneg hγ _)).trans hT2s)
                (mul_nonneg (pow_nonneg hγ _) (offDiagNorm_nonneg _ _))
                (paramOffDiagNorm_nonneg hγ s₀ O T₁)
      have h1s20 : γ ^ k * (offDiagNorm (s - k) (multiIdxDeriv O β T₁ μ) *
          offDiagNorm (s₀ - q) (multiIdxDeriv O (α - β) T₂ μ)) ≤
          paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ := by
        rw [hpow]
        calc (γ ^ multiIdxOrder β * γ ^ multiIdxOrder (α - β)) *
              (offDiagNorm (s - k) (multiIdxDeriv O β T₁ μ) *
                offDiagNorm (s₀ - q) (multiIdxDeriv O (α - β) T₂ μ))
            = (γ ^ multiIdxOrder β * offDiagNorm (s - k) (multiIdxDeriv O β T₁ μ)) *
                (γ ^ multiIdxOrder (α - β) *
                  offDiagNorm (s₀ - q) (multiIdxDeriv O (α - β) T₂ μ)) := by ring
          _ ≤ paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ :=
              mul_le_mul
                ((mul_le_mul_of_nonneg_left hn1_s (pow_nonneg hγ _)).trans hT1s)
                ((mul_le_mul_of_nonneg_left hn2_0 (pow_nonneg hγ _)).trans hT20)
                (mul_nonneg (pow_nonneg hγ _) (offDiagNorm_nonneg _ _))
                (paramOffDiagNorm_nonneg hγ s O T₁)
      have hsum_nn : 0 ≤ offDiagNorm (s₀ - q) (multiIdxDeriv O β T₁ μ) *
            offDiagNorm (s - k) (multiIdxDeriv O (α - β) T₂ μ) +
          offDiagNorm (s - k) (multiIdxDeriv O β T₁ μ) *
            offDiagNorm (s₀ - q) (multiIdxDeriv O (α - β) T₂ μ) :=
        add_nonneg (mul_nonneg (offDiagNorm_nonneg _ _) (offDiagNorm_nonneg _ _))
          (mul_nonneg (offDiagNorm_nonneg _ _) (offDiagNorm_nonneg _ _))
      calc γ ^ k * offDiagNorm (s - k)
            ((multiIdxDeriv O β T₁ μ).comp (multiIdxDeriv O (α - β) T₂ μ))
          ≤ γ ^ k * (C₀ * (offDiagNorm (s₀ - q) (multiIdxDeriv O β T₁ μ) *
              offDiagNorm (s - k) (multiIdxDeriv O (α - β) T₂ μ) +
              offDiagNorm (s - k) (multiIdxDeriv O β T₁ μ) *
              offDiagNorm (s₀ - q) (multiIdxDeriv O (α - β) T₂ μ))) :=
            mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_mul_of_nonneg_right hc_le hsum_nn))
              (pow_nonneg hγ _)
        _ = C₀ * (γ ^ k * (offDiagNorm (s₀ - q) (multiIdxDeriv O β T₁ μ) *
              offDiagNorm (s - k) (multiIdxDeriv O (α - β) T₂ μ)) +
              γ ^ k * (offDiagNorm (s - k) (multiIdxDeriv O β T₁ μ) *
              offDiagNorm (s₀ - q) (multiIdxDeriv O (α - β) T₂ μ))) := by ring
        _ ≤ C₀ * (paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ +
              paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) :=
            mul_le_mul_of_nonneg_left (by linarith [h102s, h1s20]) hC₀_pos.le
    have hF_bd : ∀ β ∈ multiIdxLe α, HasOffDiagBound (s - k) ((multiIdxChoose α β : ℝ) •
        ((multiIdxDeriv O β T₁ μ).comp (multiIdxDeriv O (α - β) T₂ μ))) := fun β hβ ↦
      (hterm_bd β hβ).1.smul_real _
    refine ⟨hB_eq ▸ hasOffDiagBound_sum (multiIdxLe α) _ hF_bd, ?_⟩
    rw [hB_eq]
    have hnorm := (offDiagNorm_sum_le (multiIdxLe α) _ hF_bd).trans <|
      Finset.sum_le_sum fun β hβ ↦ by
        rw [offDiagNorm_smul_real, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hnorm (pow_nonneg hγ _)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun β hβ ↦ ?_
    calc γ ^ k * ((multiIdxChoose α β : ℝ) * offDiagNorm (s - k)
          ((multiIdxDeriv O β T₁ μ).comp (multiIdxDeriv O (α - β) T₂ μ)))
        = (multiIdxChoose α β : ℝ) * (γ ^ k * offDiagNorm (s - k)
            ((multiIdxDeriv O β T₁ μ).comp (multiIdxDeriv O (α - β) T₂ μ))) := by ring
      _ ≤ (multiIdxChoose α β : ℝ) * (C₀ * (paramOffDiagNorm q γ s O T₁ *
            paramOffDiagNorm q γ s₀ O T₂ +
            paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂)) :=
          mul_le_mul_of_nonneg_left (hterm_bd β hβ).2 (Nat.cast_nonneg _)
      _ = (multiIdxChoose α β : ℝ) * C₀ * (paramOffDiagNorm q γ s O T₁ *
            paramOffDiagNorm q γ s₀ O T₂ +
            paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) := by ring
  refine ⟨⟨B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn h₁.1 h₂.1, fun α hα ↦
    ⟨fun μ hμ ↦ (hpt 1 zero_le_one α hα μ hμ).1,
      ⟨(∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ)) * C₀ *
        (paramOffDiagNorm q 1 s O T₁ * paramOffDiagNorm q 1 s₀ O T₂ +
          paramOffDiagNorm q 1 s₀ O T₁ * paramOffDiagNorm q 1 s O T₂),
      fun _ ⟨μ, hμ, hy⟩ ↦ ?_⟩⟩⟩, ?_⟩
  · rw [← hy]; dsimp only
    simpa only [one_pow, one_mul] using (hpt 1 zero_le_one α hα μ hμ).2
  · intro γ hγ
    have hn1s : 0 ≤ paramOffDiagNorm q γ s O T₁ := paramOffDiagNorm_nonneg hγ s O T₁
    have hn20 : 0 ≤ paramOffDiagNorm q γ s₀ O T₂ := paramOffDiagNorm_nonneg hγ s₀ O T₂
    have hn10 : 0 ≤ paramOffDiagNorm q γ s₀ O T₁ := paramOffDiagNorm_nonneg hγ s₀ O T₁
    have hn2s : 0 ≤ paramOffDiagNorm q γ s O T₂ := paramOffDiagNorm_nonneg hγ s O T₂
    rw [paramOffDiagNorm_apply, show S * C₀ *
        (paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ +
          paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) =
        ∑ α ∈ (multiIdxSet (p := p) q), ∑ β ∈ multiIdxLe α,
          (multiIdxChoose α β : ℝ) * C₀ *
            (paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ +
              paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) by
      simp only [S, Finset.sum_mul]]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hαq : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
    have hrhs_nn : 0 ≤ ∑ β ∈ multiIdxLe α, (multiIdxChoose α β : ℝ) * C₀ *
        (paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ +
          paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact mul_sSup_image_le (pow_nonneg hγ _) hrhs_nn fun μ hμ ↦
      by simpa only [Finset.sum_mul] using (hpt γ hγ α hαq μ hμ).2

/-- Closure of `HasParamOffDiagBound` under composition (`IsTimeToeplitz` on left factor). -/
theorem HasParamOffDiagBound.comp {p q : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {r₀ s₀ s : ℝ} (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 + q < s₀) (hs : s₀ ≤ s)
    {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {T₁ T₂ : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)}
    (hTT₁ : ∀ μ ∈ O, IsTimeToeplitz (T₁ μ))
    (h₁ : HasParamOffDiagBound q s O T₁) (h₂ : HasParamOffDiagBound q s O T₂) :
    HasParamOffDiagBound q s O (fun μ ↦ (T₁ μ).comp (T₂ μ)) := by
  obtain ⟨_, _, hC⟩ := hasParamOffDiagBound_and_norm_comp_le (p := p) hs₀ hs
  exact (hC hO hTT₁ h₁ h₂).1

/-- **Tame parameter off-diagonal composition inequality**. -/
theorem paramOffDiagNorm_comp_le {p q : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {s₀ s : ℝ} (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 + q < s₀) (hs : s₀ ≤ s) :
    ∃ C > 0, ∀ {r₀ γ : ℝ}, 0 ≤ γ → ∀ {O : Set (Fin p → ℝ)}, IsOpen O →
      ∀ {T₁ T₂ : (Fin p → ℝ) → (FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)},
      (∀ μ ∈ O, IsTimeToeplitz (T₁ μ)) →
      HasParamOffDiagBound q s O T₁ → HasParamOffDiagBound q s O T₂ →
      paramOffDiagNorm q γ s O (fun μ ↦ (T₁ μ).comp (T₂ μ)) ≤
        C * (paramOffDiagNorm q γ s O T₁ * paramOffDiagNorm q γ s₀ O T₂ +
          paramOffDiagNorm q γ s₀ O T₁ * paramOffDiagNorm q γ s O T₂) := by
  obtain ⟨C, hC0, hC⟩ := hasParamOffDiagBound_and_norm_comp_le (p := p) hs₀ hs
  exact ⟨C, hC0, fun {r₀ γ} hγ {O} hO {T₁ T₂} hTT₁ h₁ h₂ ↦
    (hC hO hTT₁ h₁ h₂).2 hγ⟩

end CompositionTame

end UnitAddTorus

end
