module

public import PaperLib.Analysis.TorusSobolev.MultiIndexDeriv
public import PaperLib.Analysis.TorusSobolev.SplitSobolevNorm

/-!
# Weighted Parameter Spaces `W^{q,∞,γ}(O, E)` and `W^{q,∞,γ}(O, H^s)`

Develops the weighted parameter spaces $W^{q,\infty,\gamma}(O, E)$ for real Banach spaces $E$
(`HasParamBound`, `paramNorm`, `HasParamFDerivBound`) and the Sobolev-valued parameter spaces
$W^{q,\infty,\gamma}(O, H^s(\mathbb{T}^{\iota_1 \sqcup \iota_2}))$
(`HasParamSobolevBound`, `paramSobolevNorm`), including monotonicity, translation invariance,
exact constant-1 low/high-frequency truncation bounds, and Sobolev parameter interpolation.

## Main declarations

* `UnitAddTorus.HasParamBound`, `UnitAddTorus.paramNorm`,
  `UnitAddTorus.HasParamFDerivBound`, `UnitAddTorus.hasParamBound_iff_hasParamFDerivBound`.
* `UnitAddTorus.HasParamSobolevBound`, `UnitAddTorus.paramSobolevNorm`,
  `UnitAddTorus.paramSobolevNorm_splitTrunc_le`,
  `UnitAddTorus.paramSobolevNorm_splitTruncPerp_le`,
  `UnitAddTorus.paramSobolevNorm_interp_le`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace UnitAddTorus

/-! ### 1. Weighted Parameter Spaces `W^{q,∞,γ}(O, E)` -/

section ParamSpaces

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

private theorem rpow_interp_self_wps {x θ : ℝ} (hx : 0 ≤ x) : x ^ θ * x ^ (1 - θ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · by_cases h0 : θ = 0; · simp [h0]
    by_cases h1 : θ = 1; · simp [h1]
    simp [Real.zero_rpow h0, Real.zero_rpow (sub_ne_zero.2 (Ne.symm h1))]
  · rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]

section BanachParam

variable {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem multiIdxDeriv_zero_fun (O : Set (Fin p → ℝ)) (α : Fin p → ℕ) (μ : Fin p → ℝ) :
    multiIdxDeriv O α (0 : (Fin p → ℝ) → E) μ = 0 := by
  by_cases h0 : multiIdxOrder α = 0
  · rw [multiIdxDeriv_apply]
    have hz : ∀ {n : ℕ} (_ : n = 0) (v : Fin n → Fin p → ℝ),
        iteratedFDerivWithin ℝ n (0 : (Fin p → ℝ) → E) O μ v = 0 := by
      rintro n rfl v; exact iteratedFDerivWithin_zero_apply v
    exact hz h0 _
  · rw [multiIdxDeriv_apply, show (0 : (Fin p → ℝ) → E) = fun _ ↦ 0 from rfl,
      iteratedFDerivWithin_const_of_ne h0 0 O]; simp

/-- Predicate `HasParamBound q O f` for `W^{q,∞}(O, E)`. -/
def HasParamBound (q : ℕ) (O : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → E) : Prop :=
  ContDiffOn ℝ q f O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α ≤ q →
    BddAbove ((fun μ ↦ ‖multiIdxDeriv O α f μ‖) '' O)

theorem hasParamBound_def (q : ℕ) (O : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → E) :
    HasParamBound q O f ↔ ContDiffOn ℝ q f O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α ≤ q →
      BddAbove ((fun μ ↦ ‖multiIdxDeriv O α f μ‖) '' O) := by rfl

@[simp, grind =] theorem hasParamBound_iff (q : ℕ) (O : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → E) :
    HasParamBound q O f ↔ ContDiffOn ℝ q f O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α ≤ q →
      BddAbove ((fun μ ↦ ‖multiIdxDeriv O α f μ‖) '' O) := by rfl

/-- Weighted parameter norm `‖f‖_{W^{q,∞,γ}(O, E)}`. -/
def paramNorm (q : ℕ) (γ : ℝ) (O : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → E) : ℝ :=
  ∑ α ∈ multiIdxSet q, γ ^ (multiIdxOrder α) * sSup ((fun μ ↦ ‖multiIdxDeriv O α f μ‖) '' O)

theorem paramNorm_def (q : ℕ) (γ : ℝ) (O : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → E) :
    paramNorm q γ O f = ∑ α ∈ multiIdxSet q, γ ^ (multiIdxOrder α) *
      sSup ((fun μ ↦ ‖multiIdxDeriv O α f μ‖) '' O) := by rfl

@[simp, grind =] theorem paramNorm_apply (q : ℕ) (γ : ℝ) (O : Set (Fin p → ℝ))
    (f : (Fin p → ℝ) → E) : paramNorm q γ O f = ∑ α ∈ multiIdxSet q,
      γ ^ (multiIdxOrder α) * sSup ((fun μ ↦ ‖multiIdxDeriv O α f μ‖) '' O) := by rfl

theorem hasParamBound_zero (q : ℕ) (O : Set (Fin p → ℝ)) :
    HasParamBound q O (0 : (Fin p → ℝ) → E) :=
  ⟨contDiffOn_const, fun α _ ↦ ⟨0, fun _ ⟨μ, _, hy⟩ ↦ by
    rw [← hy]; dsimp only; rw [multiIdxDeriv_zero_fun, norm_zero]⟩⟩

theorem HasParamBound.add {q : ℕ} {O : Set (Fin p → ℝ)} {f g : (Fin p → ℝ) → E} (hO : IsOpen O)
    (hf : HasParamBound q O f) (hg : HasParamBound q O g) : HasParamBound q O (f + g) :=
  ⟨hf.1.add hg.1, fun α hα ↦ bddAbove_image_add (hf.2 α hα) (hg.2 α hα) fun μ hμ ↦ by
    rw [multiIdxDeriv_add hO (hf.1.of_le (by exact_mod_cast hα))
      (hg.1.of_le (by exact_mod_cast hα)) hμ]; exact norm_add_le _ _⟩

theorem HasParamBound.smul {q : ℕ} {O : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → E} (hO : IsOpen O)
    (c : ℝ) (hf : HasParamBound q O f) : HasParamBound q O (fun μ ↦ c • f μ) :=
  ⟨hf.1.const_smul c, fun α hα ↦ bddAbove_image_mul (hf.2 α hα) (norm_nonneg c) fun μ hμ ↦ by
    rw [multiIdxDeriv_smul hO c (hf.1.of_le (by exact_mod_cast hα)) hμ, norm_smul]⟩

theorem HasParamBound.mono {q₁ q₂ : ℕ} {O : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → E}
    (hq : q₁ ≤ q₂) (hf : HasParamBound q₂ O f) : HasParamBound q₁ O f :=
  ⟨hf.1.of_le (by exact_mod_cast hq), fun α hα ↦ hf.2 α (hα.trans hq)⟩

theorem paramNorm_nonneg {q : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (O : Set (Fin p → ℝ))
    (f : (Fin p → ℝ) → E) : 0 ≤ paramNorm q γ O f := Finset.sum_nonneg fun _ _ ↦
  mul_nonneg (pow_nonneg hγ _) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)

theorem paramNorm_zero (q : ℕ) (γ : ℝ) (O : Set (Fin p → ℝ)) :
    paramNorm q γ O (0 : (Fin p → ℝ) → E) = 0 := by
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have himg : ((fun μ ↦ ‖multiIdxDeriv O α (0 : (Fin p → ℝ) → E) μ‖) '' O) ⊆ {0} := by
    rintro _ ⟨μ, _, rfl⟩
    simp only [Set.mem_singleton_iff, norm_eq_zero]; exact multiIdxDeriv_zero_fun O α μ
  have hs : sSup ((fun μ ↦ ‖multiIdxDeriv O α (0 : (Fin p → ℝ) → E) μ‖) '' O) = 0 :=
    le_antisymm (Real.sSup_le (fun x hx ↦ by simp only [Set.mem_singleton_iff.1 (himg hx)]; rfl)
      le_rfl) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)
  rw [hs, mul_zero]

theorem paramNorm_add_le {q : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {f g : (Fin p → ℝ) → E} (hf : HasParamBound q O f) (hg : HasParamBound q O g) :
    paramNorm q γ O (f + g) ≤ paramNorm q γ O f + paramNorm q γ O g := by
  rw [paramNorm_apply, paramNorm_apply, paramNorm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α hα ↦ ?_; rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (sSup_image_add_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (hf.2 α (mem_multiIdxSet.1 hα)) (hg.2 α (mem_multiIdxSet.1 hα))
    fun μ hμ ↦ ?_) (pow_nonneg hγ _)
  rw [multiIdxDeriv_add hO (hf.1.of_le (by exact_mod_cast mem_multiIdxSet.1 hα))
    (hg.1.of_le (by exact_mod_cast mem_multiIdxSet.1 hα)) hμ]; exact norm_add_le _ _

theorem paramNorm_smul {q : ℕ} {γ : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O) (c : ℝ)
    {f : (Fin p → ℝ) → E} (hf : HasParamBound q O f) :
    paramNorm q γ O (fun μ ↦ c • f μ) = ‖c‖ * paramNorm q γ O f := by
  rw [paramNorm_apply, paramNorm_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  have himg : (fun μ ↦ ‖multiIdxDeriv O α (fun ν ↦ c • f ν) μ‖) '' O =
      (fun μ ↦ ‖c‖ * ‖multiIdxDeriv O α f μ‖) '' O := by
    ext y; constructor <;> rintro ⟨μ, hμ, rfl⟩ <;> refine ⟨μ, hμ, ?_⟩ <;> dsimp only <;>
      rw [multiIdxDeriv_smul hO c (hf.1.of_le (by exact_mod_cast mem_multiIdxSet.1 hα)) hμ,
        norm_smul]
  rw [himg, sSup_image_smul_eq (fun _ ↦ norm_nonneg _) (hf.2 α (mem_multiIdxSet.1 hα))
    (norm_nonneg c)]; ring

/-- Equivalent Fréchet-derivative boundedness predicate for `W^{q,∞}(O, E)`. -/
def HasParamFDerivBound (q : ℕ) (O : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → E) : Prop :=
  ContDiffOn ℝ q f O ∧
    ∀ k : ℕ, k ≤ q → BddAbove ((fun μ ↦ ‖iteratedFDerivWithin ℝ k f O μ‖) '' O)

theorem hasParamFDerivBound_def (q : ℕ) (O : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → E) :
    HasParamFDerivBound q O f ↔ ContDiffOn ℝ q f O ∧ ∀ k : ℕ, k ≤ q →
      BddAbove ((fun μ ↦ ‖iteratedFDerivWithin ℝ k f O μ‖) '' O) := by rfl

@[simp, grind =] theorem hasParamFDerivBound_iff (q : ℕ) (O : Set (Fin p → ℝ))
    (f : (Fin p → ℝ) → E) : HasParamFDerivBound q O f ↔ ContDiffOn ℝ q f O ∧
      ∀ k : ℕ, k ≤ q → BddAbove ((fun μ ↦ ‖iteratedFDerivWithin ℝ k f O μ‖) '' O) := by rfl

/-- Equivalence between `HasParamBound` and `HasParamFDerivBound` on open sets. -/
theorem hasParamBound_iff_hasParamFDerivBound {q : ℕ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    (f : (Fin p → ℝ) → E) : HasParamBound q O f ↔ HasParamFDerivBound q O f := by
  classical
  refine ⟨fun ⟨hf, hb⟩ ↦ ⟨hf, fun k hk ↦ ?_⟩, fun ⟨hf, hb⟩ ↦ ⟨hf, fun α hα ↦
    bddAbove_image_le (hb _ hα) fun μ _ ↦ ?_⟩⟩
  · let M : ℝ := ∑ α ∈ multiIdxSet k, sSup ((fun ν ↦ ‖multiIdxDeriv O α f ν‖) '' O)
    have hM0 : 0 ≤ M :=
      Finset.sum_nonneg fun _ _ ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
    refine ⟨(p ^ k : ℝ) * M, ?_⟩; rintro _ ⟨μ, hμ, rfl⟩; dsimp only
    rw [iteratedFDerivWithin_of_isOpen _ hO hμ]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    nth_rw 1 [show v = fun m ↦ ∑ i : Fin p, v m i • Pi.single i (1 : ℝ) from
      funext fun m ↦ pi_eq_sum_univ' (v m)]
    rw [ContinuousMultilinearMap.map_sum]
    have hterm (φ : Fin k → Fin p) : ‖iteratedFDeriv ℝ k f μ (fun m ↦ v m (φ m) •
        Pi.single (φ m) (1 : ℝ))‖ ≤ M * ∏ m : Fin k, ‖v m‖ := by
      rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      have hprod : ∏ m : Fin k, |v m (φ m)| ≤ ∏ m : Fin k, ‖v m‖ := Finset.prod_le_prod₀
        (fun _ _ ↦ abs_nonneg _)
        fun m _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v m) (φ m)
      let α : Fin p → ℕ := fun i ↦ (Finset.univ.filter fun m : Fin k ↦ φ m = i).card
      obtain ⟨hord, heval⟩ :=
        iteratedFDeriv_comp_single hO (hf.of_le (by exact_mod_cast hk)) hμ φ
      have hleM : ‖iteratedFDeriv ℝ k f μ (fun m ↦ Pi.single (φ m) 1)‖ ≤ M := by
        rw [heval]
        refine (le_csSup (hb α (hord.le.trans hk)) (mem_image_of_mem _ hμ)).trans ?_
        exact Finset.single_le_sum
          (f := fun β ↦ sSup ((fun ν ↦ ‖multiIdxDeriv O β f ν‖) '' O))
          (fun _ _ ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)
          (mem_multiIdxSet.2 hord.le)
      exact (mul_le_mul hprod hleM (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (mul_comm _ _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun φ _ ↦ hterm φ).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  · rw [multiIdxDeriv_apply]
    have hnorm := (iteratedFDerivWithin ℝ (multiIdxOrder α) f O μ).le_opNorm (multiIdxBasis α)
    rwa [Finset.prod_eq_one (fun m _ ↦ norm_multiIdxBasis α m), mul_one] at hnorm

end BanachParam

/-! ### 2. Weighted Parameter Sobolev Spaces `W^{q,∞,γ}(O, H^s)` -/

section SobolevParam

open FracSobolev

variable {p : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Sobolev parameter bound `HasParamSobolevBound q s O ρ` for `W^{q,∞}(O, H^s)`. -/
def HasParamSobolevBound (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ))
    (ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) : Prop :=
  ∀ k : ℕ, k ≤ q →
    let ρk : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) (s - k) :=
      fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ μ)
    ContDiffOn ℝ k ρk O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α = k →
      BddAbove ((fun μ ↦ splitNorm (s - k) (multiIdxDeriv O α ρk μ)) '' O)

theorem hasParamSobolevBound_def (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ))
    (ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) : HasParamSobolevBound q s O ρ ↔
      ∀ k : ℕ, k ≤ q →
        let ρk : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) (s - k) :=
          fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ μ)
        ContDiffOn ℝ k ρk O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α = k →
          BddAbove ((fun μ ↦ splitNorm (s - k) (multiIdxDeriv O α ρk μ)) '' O) := by rfl

@[simp, grind =] theorem hasParamSobolevBound_iff (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ))
    (ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) : HasParamSobolevBound q s O ρ ↔
      ∀ k : ℕ, k ≤ q →
        let ρk : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) (s - k) :=
          fun μ ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ μ)
        ContDiffOn ℝ k ρk O ∧ ∀ α : Fin p → ℕ, multiIdxOrder α = k →
          BddAbove ((fun μ ↦ splitNorm (s - k) (multiIdxDeriv O α ρk μ)) '' O) := by rfl

/-- Weighted Sobolev parameter norm `‖ρ‖_{W^{q,∞,γ}(O, H^s)}`. -/
def paramSobolevNorm (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ))
    (ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) : ℝ :=
  ∑ α ∈ multiIdxSet q, γ ^ (multiIdxOrder α) * sSup ((fun μ ↦ splitNorm (s - multiIdxOrder α)
    (multiIdxDeriv O α (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
      (ρ μ')) μ)) '' O)

theorem paramSobolevNorm_def (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ))
    (ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) : paramSobolevNorm q γ s O ρ =
      ∑ α ∈ multiIdxSet q, γ ^ (multiIdxOrder α) * sSup ((fun μ ↦ splitNorm (s - multiIdxOrder α)
        (multiIdxDeriv O α (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
          (ρ μ')) μ)) '' O) := by rfl

@[simp, grind =] theorem paramSobolevNorm_apply (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ))
    (ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) : paramSobolevNorm q γ s O ρ =
      ∑ α ∈ multiIdxSet q, γ ^ (multiIdxOrder α) * sSup ((fun μ ↦ splitNorm (s - multiIdxOrder α)
        (multiIdxDeriv O α (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
          (ρ μ')) μ)) '' O) := by rfl

private theorem paramSobolev_comp {q : ℕ} {γ s₁ s₂ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    (φ : FracSobolev (ι₁ ⊕ ι₂) s₁ → FracSobolev (ι₁ ⊕ ι₂) s₂)
    (L : ∀ k : ℕ, FracSobolev (ι₁ ⊕ ι₂) (s₁ - k) →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) (s₂ - k))
    (hcomm : ∀ k : ℕ, ∀ u,
      toLower (sub_le_self s₂ (Nat.cast_nonneg k)) (φ u) =
        L k (toLower (sub_le_self s₁ (Nat.cast_nonneg k)) u))
    (hbd : ∀ k : ℕ, ∀ v, splitNorm (s₂ - k) (L k v) ≤ C * splitNorm (s₁ - k) v)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s₁} (hρ : HasParamSobolevBound q s₁ O ρ) :
    HasParamSobolevBound q s₂ O (fun μ ↦ φ (ρ μ)) ∧
      paramSobolevNorm q γ s₂ O (fun μ ↦ φ (ρ μ)) ≤ C * paramSobolevNorm q γ s₁ O ρ := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · obtain ⟨hcd, hba⟩ := hρ k hk
    have heq : (fun μ ↦ toLower (sub_le_self s₂ (Nat.cast_nonneg k)) (φ (ρ μ))) =
        ⇑((L k).restrictScalars ℝ) ∘
          fun μ ↦ toLower (sub_le_self s₁ (Nat.cast_nonneg k)) (ρ μ) :=
      funext fun μ ↦ hcomm k (ρ μ)
    refine ⟨heq ▸ hcd.continuousLinearMap_comp ((L k).restrictScalars ℝ), fun α hα ↦
      bddAbove_image_mul (hba α hα) hC fun μ hμ ↦ ?_⟩
    rw [heq, ((L k).restrictScalars ℝ).multiIdxDeriv_comp_left hO (by rw [hα]; exact hcd) hμ]
    exact hbd k _
  · rw [paramSobolevNorm_apply, paramSobolevNorm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    obtain ⟨hcd, hba⟩ := hρ (multiIdxOrder α) (mem_multiIdxSet.1 hα)
    rw [← mul_assoc, mul_comm C (γ ^ multiIdxOrder α), mul_assoc]
    refine mul_le_mul_of_nonneg_left (sSup_image_mul_le (fun _ ↦ splitNorm_nonneg _ _) (hba α rfl)
      hC fun μ hμ ↦ ?_) (pow_nonneg hγ _)
    have heq : (fun μ' ↦ toLower (sub_le_self s₂ (Nat.cast_nonneg (multiIdxOrder α))) (φ (ρ μ'))) =
        ⇑((L (multiIdxOrder α)).restrictScalars ℝ) ∘
          fun μ' ↦ toLower (sub_le_self s₁ (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ') :=
      funext fun μ' ↦ hcomm _ (ρ μ')
    rw [heq, ((L (multiIdxOrder α)).restrictScalars ℝ).multiIdxDeriv_comp_left hO hcd hμ]
    exact hbd (multiIdxOrder α) _

private theorem paramSobolev_comp_eq {q : ℕ} {γ s C : ℝ} (hC : 0 ≤ C) {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) (φ : FracSobolev (ι₁ ⊕ ι₂) s → FracSobolev (ι₁ ⊕ ι₂) s)
    (L : ∀ k : ℕ, FracSobolev (ι₁ ⊕ ι₂) (s - k) →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) (s - k))
    (hcomm : ∀ k : ℕ, ∀ u,
      toLower (sub_le_self s (Nat.cast_nonneg k)) (φ u) =
        L k (toLower (sub_le_self s (Nat.cast_nonneg k)) u))
    (heqN : ∀ k : ℕ, ∀ v, splitNorm (s - k) (L k v) = C * splitNorm (s - k) v)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s} (hρ : HasParamSobolevBound q s O ρ) :
    paramSobolevNorm q γ s O (fun μ ↦ φ (ρ μ)) = C * paramSobolevNorm q γ s O ρ := by
  rw [paramSobolevNorm_apply, paramSobolevNorm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  obtain ⟨hcd, hba⟩ := hρ (multiIdxOrder α) (mem_multiIdxSet.1 hα)
  have heq : (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α))) (φ (ρ μ'))) =
      ⇑((L (multiIdxOrder α)).restrictScalars ℝ) ∘
        fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ') :=
    funext fun μ' ↦ hcomm _ (ρ μ')
  have himg : (fun μ ↦ splitNorm (s - multiIdxOrder α) (multiIdxDeriv O α
      (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α))) (φ (ρ μ'))) μ)) ''
      O = (fun μ ↦ C * splitNorm (s - multiIdxOrder α) (multiIdxDeriv O α
        (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ')) μ)) ''
      O := by
    ext y; constructor
    · rintro ⟨μ, hμ, rfl⟩; refine ⟨μ, hμ, ?_⟩; dsimp only
      rw [heq, ((L (multiIdxOrder α)).restrictScalars ℝ).multiIdxDeriv_comp_left hO hcd hμ]
      exact (heqN (multiIdxOrder α) _).symm
    · rintro ⟨μ, hμ, rfl⟩; refine ⟨μ, hμ, ?_⟩; dsimp only
      rw [heq, ((L (multiIdxOrder α)).restrictScalars ℝ).multiIdxDeriv_comp_left hO hcd hμ]
      exact heqN (multiIdxOrder α) _
  rw [himg, sSup_image_smul_eq (fun _ ↦ splitNorm_nonneg _ _) (hba α rfl) hC]; ring

theorem paramSobolevNorm_nonneg {q : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) (O : Set (Fin p → ℝ))
    (ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) : 0 ≤ paramSobolevNorm q γ s O ρ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hγ _)
    (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _)

theorem hasParamSobolevBound_zero (q : ℕ) (s : ℝ) (O : Set (Fin p → ℝ)) :
    HasParamSobolevBound q s O (0 : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) := by
  intro k _
  have hfun : (fun μ' : Fin p → ℝ ↦ toLower (sub_le_self s (Nat.cast_nonneg k))
      ((0 : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) μ')) = 0 := funext fun _ ↦ map_zero _
  refine ⟨hfun ▸ contDiffOn_const, fun α _ ↦ ⟨0, fun _ ⟨μ, _, hy⟩ ↦ ?_⟩⟩
  rw [← hy]; dsimp only; rw [hfun, multiIdxDeriv_zero_fun, splitNorm_zero]

theorem paramSobolevNorm_zero (q : ℕ) (γ s : ℝ) (O : Set (Fin p → ℝ)) :
    paramSobolevNorm q γ s O (0 : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) = 0 := by
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hfun : (fun μ' : Fin p → ℝ ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
      ((0 : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) μ')) = 0 := funext fun _ ↦ map_zero _
  have himg : (fun μ ↦ splitNorm (s - multiIdxOrder α) (multiIdxDeriv O α
      (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
        ((0 : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) μ')) μ)) '' O ⊆ {0} := by
    rintro _ ⟨μ, _, rfl⟩; dsimp only; rw [hfun, multiIdxDeriv_zero_fun, splitNorm_zero]; rfl
  have hs : sSup ((fun μ ↦ splitNorm (s - multiIdxOrder α) (multiIdxDeriv O α
      (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α)))
        ((0 : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) μ')) μ)) '' O) = 0 :=
    le_antisymm (Real.sSup_le (fun x hx ↦ by simp only [Set.mem_singleton_iff.1 (himg hx)]; rfl)
      le_rfl) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _)
  rw [hs, mul_zero]

theorem HasParamSobolevBound.add {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)}
    {ρ₁ ρ₂ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s} (hO : IsOpen O)
    (h₁ : HasParamSobolevBound q s O ρ₁) (h₂ : HasParamSobolevBound q s O ρ₂) :
    HasParamSobolevBound q s O (ρ₁ + ρ₂) := by
  intro k hk; obtain ⟨hc1, hb1⟩ := h₁ k hk; obtain ⟨hc2, hb2⟩ := h₂ k hk
  have hfn : (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) ((ρ₁ + ρ₂) μ')) =
      (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₁ μ')) +
        fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg k)) (ρ₂ μ') :=
    funext fun μ' ↦ (toLower _).map_add _ _
  refine ⟨hfn ▸ hc1.add hc2, fun α hα ↦ bddAbove_image_add (hb1 α hα) (hb2 α hα) fun μ hμ ↦ ?_⟩
  rw [hfn, multiIdxDeriv_add hO (by rw [hα]; exact hc1) (by rw [hα]; exact hc2) hμ]
  exact splitNorm_add_le _ _ _

theorem paramSobolevNorm_add_le {q : ℕ} {γ s : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {ρ₁ ρ₂ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (h₁ : HasParamSobolevBound q s O ρ₁) (h₂ : HasParamSobolevBound q s O ρ₂) :
    paramSobolevNorm q γ s O (ρ₁ + ρ₂) ≤
      paramSobolevNorm q γ s O ρ₁ + paramSobolevNorm q γ s O ρ₂ := by
  rw [paramSobolevNorm_apply, paramSobolevNorm_apply, paramSobolevNorm_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α hα ↦ ?_; rw [← mul_add]
  obtain ⟨hc1, hb1⟩ := h₁ (multiIdxOrder α) (mem_multiIdxSet.1 hα)
  obtain ⟨hc2, hb2⟩ := h₂ (multiIdxOrder α) (mem_multiIdxSet.1 hα)
  refine mul_le_mul_of_nonneg_left (sSup_image_add_le (fun _ ↦ splitNorm_nonneg _ _)
    (fun _ ↦ splitNorm_nonneg _ _) (hb1 α rfl) (hb2 α rfl) fun μ hμ ↦ ?_) (pow_nonneg hγ _)
  have hfn :
      (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α))) ((ρ₁ + ρ₂) μ')) =
        (fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α))) (ρ₁ μ')) +
          fun μ' ↦ toLower (sub_le_self s (Nat.cast_nonneg (multiIdxOrder α))) (ρ₂ μ') :=
    funext fun μ' ↦ (toLower _).map_add _ _
  rw [hfn, multiIdxDeriv_add hO hc1 hc2 hμ]; exact splitNorm_add_le _ _ _

theorem HasParamSobolevBound.smul {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O) (c : ℂ)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s} (hρ : HasParamSobolevBound q s O ρ) :
    HasParamSobolevBound q s O (fun μ ↦ c • ρ μ) :=
  (paramSobolev_comp le_rfl (norm_nonneg c) hO (fun u ↦ c • u)
    (fun (k : ℕ) ↦ c • ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) (s - k)))
    (fun (k : ℕ) u ↦ (toLower (sub_le_self s (Nat.cast_nonneg k))).map_smul c u)
    (fun (k : ℕ) v ↦ (splitNorm_smul (s - k) c v).le) hρ).1

theorem paramSobolevNorm_smul {q : ℕ} {γ s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O) (c : ℂ)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s} (hρ : HasParamSobolevBound q s O ρ) :
    paramSobolevNorm q γ s O (fun μ ↦ c • ρ μ) = ‖c‖ * paramSobolevNorm q γ s O ρ :=
  paramSobolev_comp_eq (norm_nonneg c) hO (fun u ↦ c • u)
    (fun (k : ℕ) ↦ c • ContinuousLinearMap.id ℂ (FracSobolev (ι₁ ⊕ ι₂) (s - k)))
    (fun (k : ℕ) u ↦ (toLower (sub_le_self s (Nat.cast_nonneg k))).map_smul c u)
    (fun (k : ℕ) v ↦ splitNorm_smul (s - k) c v) hρ

theorem HasParamSobolevBound.neg {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s} (hρ : HasParamSobolevBound q s O ρ) :
    HasParamSobolevBound q s O (-ρ) := by
  simpa only [Pi.neg_def, neg_one_smul] using hρ.smul hO (-1)

theorem paramSobolevNorm_neg {q : ℕ} {γ s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s} (hρ : HasParamSobolevBound q s O ρ) :
    paramSobolevNorm q γ s O (-ρ) = paramSobolevNorm q γ s O ρ := by
  simpa only [Pi.neg_def, neg_one_smul, norm_neg, norm_one, one_mul] using
    paramSobolevNorm_smul (γ := γ) hO (-1) hρ

theorem HasParamSobolevBound.sub {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ₁ ρ₂ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (h₁ : HasParamSobolevBound q s O ρ₁) (h₂ : HasParamSobolevBound q s O ρ₂) :
    HasParamSobolevBound q s O (ρ₁ - ρ₂) := by
  rw [sub_eq_add_neg]; exact h₁.add hO (h₂.neg hO)

theorem paramSobolevNorm_sub_le {q : ℕ} {γ s : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {ρ₁ ρ₂ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (h₁ : HasParamSobolevBound q s O ρ₁) (h₂ : HasParamSobolevBound q s O ρ₂) :
    paramSobolevNorm q γ s O (ρ₁ - ρ₂) ≤
      paramSobolevNorm q γ s O ρ₁ + paramSobolevNorm q γ s O ρ₂ := by
  rw [sub_eq_add_neg]
  exact (paramSobolevNorm_add_le hγ hO h₁ (h₂.neg hO)).trans_eq
    (by rw [paramSobolevNorm_neg hO h₂])

theorem HasParamSobolevBound.mono_q {q₁ q₂ : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)}
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s} (hq : q₁ ≤ q₂)
    (hρ : HasParamSobolevBound q₂ s O ρ) : HasParamSobolevBound q₁ s O ρ :=
  fun k hk ↦ hρ k (hk.trans hq)

theorem paramSobolevNorm_mono_q {q₁ q₂ : ℕ} {γ s : ℝ} (hγ : 0 ≤ γ) (O : Set (Fin p → ℝ))
    (ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s) (hq : q₁ ≤ q₂) :
    paramSobolevNorm q₁ γ s O ρ ≤ paramSobolevNorm q₂ γ s O ρ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hα ↦ mem_multiIdxSet.2 ((mem_multiIdxSet.1 hα).trans hq))
    fun _ _ _ ↦ mul_nonneg (pow_nonneg hγ _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _)

theorem HasParamSobolevBound.mono_s {q : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s₂}
    (hρ : HasParamSobolevBound q s₂ O ρ) :
    HasParamSobolevBound q s₁ O (fun μ ↦ toLower h (ρ μ)) :=
  (paramSobolev_comp le_rfl zero_le_one hO (toLower h) (fun k ↦ toLower (sub_le_sub_right h k))
    (fun _ _ ↦ by simp only [toLower_toLower])
    (fun k v ↦ (splitNorm_toLower_le (sub_le_sub_right h k) v).trans_eq (one_mul _).symm) hρ).1

theorem paramSobolevNorm_mono_s {q : ℕ} {γ s₁ s₂ : ℝ} (hγ : 0 ≤ γ) (h : s₁ ≤ s₂)
    {O : Set (Fin p → ℝ)} (hO : IsOpen O) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s₂}
    (hρ : HasParamSobolevBound q s₂ O ρ) :
    paramSobolevNorm q γ s₁ O (fun μ ↦ toLower h (ρ μ)) ≤ paramSobolevNorm q γ s₂ O ρ := by
  simpa only [one_mul] using (paramSobolev_comp hγ zero_le_one hO (toLower h)
    (fun k ↦ toLower (sub_le_sub_right h k)) (fun _ _ ↦ by simp only [toLower_toLower])
    (fun k v ↦ (splitNorm_toLower_le (sub_le_sub_right h k) v).trans_eq (one_mul _).symm) hρ).2

theorem HasParamSobolevBound.translateRightCLM {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) (η : UnitAddTorus ι₂) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (hρ : HasParamSobolevBound q s O ρ) :
    HasParamSobolevBound q s O (fun μ ↦ FracSobolev.translateRightCLM s η (ρ μ)) :=
  (paramSobolev_comp le_rfl zero_le_one hO (FracSobolev.translateRightCLM s η)
    (fun k ↦ (FracSobolev.translateRightCLM (s - k) η).toContinuousLinearMap)
    (fun _ _ ↦ toLower_translateRightCLM _ _ _)
    (fun k v ↦ (splitNorm_translateRightCLM (s - k) η v).le.trans_eq (one_mul _).symm) hρ).1

/-- Space translation invariance of `paramSobolevNorm`. -/
theorem paramSobolevNorm_translateRightCLM {q : ℕ} {γ s : ℝ} {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) (η : UnitAddTorus ι₂) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (hρ : HasParamSobolevBound q s O ρ) :
    paramSobolevNorm q γ s O (fun μ ↦ FracSobolev.translateRightCLM s η (ρ μ)) =
      paramSobolevNorm q γ s O ρ := by
  simpa only [one_mul] using paramSobolev_comp_eq zero_le_one hO (FracSobolev.translateRightCLM s η)
    (fun k ↦ (FracSobolev.translateRightCLM (s - k) η).toContinuousLinearMap)
    (fun _ _ ↦ toLower_translateRightCLM _ _ _)
    (fun k v ↦ (splitNorm_translateRightCLM (s - k) η v).trans (one_mul _).symm) hρ

theorem HasParamSobolevBound.negInvolutionCLM {q : ℕ} {s : ℝ} {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (hρ : HasParamSobolevBound q s O ρ) :
    HasParamSobolevBound q s O (fun μ ↦ FracSobolev.negInvolutionCLM s (ρ μ)) :=
  (paramSobolev_comp le_rfl zero_le_one hO (FracSobolev.negInvolutionCLM s)
    (fun k ↦ (FracSobolev.negInvolutionCLM (s - k)).toContinuousLinearMap)
    (fun _ _ ↦ toLower_negInvolutionCLM _ _)
    (fun k v ↦ (splitNorm_negInvolutionCLM (s - k) v).le.trans_eq (one_mul _).symm) hρ).1

/-- Negation-involution invariance of `paramSobolevNorm`. -/
theorem paramSobolevNorm_negInvolutionCLM {q : ℕ} {γ s : ℝ} {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (hρ : HasParamSobolevBound q s O ρ) :
    paramSobolevNorm q γ s O (fun μ ↦ FracSobolev.negInvolutionCLM s (ρ μ)) =
      paramSobolevNorm q γ s O ρ := by
  simpa only [one_mul] using paramSobolev_comp_eq zero_le_one hO (FracSobolev.negInvolutionCLM s)
    (fun k ↦ (FracSobolev.negInvolutionCLM (s - k)).toContinuousLinearMap)
    (fun _ _ ↦ toLower_negInvolutionCLM _ _)
    (fun k v ↦ (splitNorm_negInvolutionCLM (s - k) v).trans (one_mul _).symm) hρ

private theorem splitNorm_splitTrunc_sub_le {s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (v : FracSobolev (ι₁ ⊕ ι₂) (s - k)) :
    splitNorm (s + t - k) ((splitTruncCLM (s - k) (s + t - k) N) v) ≤
      (N : ℝ) ^ t * splitNorm (s - k) v := by
  have h1 : s + t - k ≤ (s - k) + t := by linarith
  rw [splitTruncCLM_apply, ← toLower_splitTrunc h1 N v]
  exact (splitNorm_toLower_le h1 _).trans (splitNorm_splitTrunc_le ht hN v)

private theorem splitNorm_splitTruncPerp_sub_le {s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (v : FracSobolev (ι₁ ⊕ ι₂) (s + t - k)) :
    splitNorm (s - k) (((FracSobolev.splitTruncPerpCLM (s - k) N).comp
      (toLower (sub_le_sub_right (le_add_of_nonneg_right ht) k))) v) ≤
      (N : ℝ) ^ (-t) * splitNorm (s + t - k) v := by
  have h1 : (s - k) + t ≤ s + t - k := by linarith
  have h2 : s - k ≤ (s - k) + t := le_add_of_nonneg_right ht
  rw [ContinuousLinearMap.comp_apply, splitTruncPerpCLM_apply, ← toLower_toLower h2 h1 v]
  exact (splitNorm_splitTruncPerp_le ht hN (toLower h1 v)).trans
    (mul_le_mul_of_nonneg_left (splitNorm_toLower_le h1 v) (by positivity))

theorem HasParamSobolevBound.splitTrunc {q : ℕ} {s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    {O : Set (Fin p → ℝ)} (hO : IsOpen O) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s}
    (hρ : HasParamSobolevBound q s O ρ) :
    HasParamSobolevBound q (s + t) O (fun μ ↦ FracSobolev.splitTrunc N (ρ μ)) :=
  (paramSobolev_comp le_rfl (Real.rpow_nonneg (Nat.cast_nonneg N) t) hO
    (FracSobolev.splitTrunc (s₁ := s) (s₂ := s + t) N)
    (fun k ↦ FracSobolev.splitTruncCLM (s - k) (s + t - k) N)
    (fun _ _ ↦ by simp only [splitTruncCLM_apply, toLower_splitTrunc, splitTrunc_toLower])
    (fun k v ↦ splitNorm_splitTrunc_sub_le ht hN k v) hρ).1

/-- **Exact constant-1 parameter low-pass projector bound**. -/
theorem paramSobolevNorm_splitTrunc_le {q : ℕ} {γ s t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) {N : ℕ}
    (hN : 1 ≤ N) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s} (hρ : HasParamSobolevBound q s O ρ) :
    paramSobolevNorm q γ (s + t) O (fun μ ↦ FracSobolev.splitTrunc N (ρ μ)) ≤
      (N : ℝ) ^ t * paramSobolevNorm q γ s O ρ :=
  (paramSobolev_comp hγ (Real.rpow_nonneg (Nat.cast_nonneg N) t) hO
    (FracSobolev.splitTrunc (s₁ := s) (s₂ := s + t) N)
    (fun k ↦ FracSobolev.splitTruncCLM (s - k) (s + t - k) N)
    (fun _ _ ↦ by simp only [splitTruncCLM_apply, toLower_splitTrunc, splitTrunc_toLower])
    (fun k v ↦ splitNorm_splitTrunc_sub_le ht hN k v) hρ).2

theorem HasParamSobolevBound.splitTruncPerp {q : ℕ} {s t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    {O : Set (Fin p → ℝ)} (hO : IsOpen O) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) (s + t)}
    (hρ : HasParamSobolevBound q (s + t) O ρ) : HasParamSobolevBound q s O
      (fun μ ↦ FracSobolev.splitTruncPerp N (toLower (le_add_of_nonneg_right ht) (ρ μ))) :=
  (paramSobolev_comp le_rfl (Real.rpow_nonneg (Nat.cast_nonneg N) (-t)) hO
    (fun u ↦ FracSobolev.splitTruncPerp N (toLower (le_add_of_nonneg_right ht) u))
    (fun k ↦ (FracSobolev.splitTruncPerpCLM (s - k) N).comp
      (toLower (sub_le_sub_right (le_add_of_nonneg_right ht) k)))
    (fun _ _ ↦ by simp only [ContinuousLinearMap.comp_apply, splitTruncPerpCLM_apply,
      toLower_splitTruncPerp, toLower_toLower])
    (fun k v ↦ splitNorm_splitTruncPerp_sub_le ht hN k v) hρ).1

/-- **Exact constant-1 parameter high-pass projector bound**. -/
theorem paramSobolevNorm_splitTruncPerp_le {q : ℕ} {γ s t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) {N : ℕ}
    (hN : 1 ≤ N) {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) (s + t)} (hρ : HasParamSobolevBound q (s + t) O ρ) :
    paramSobolevNorm q γ s O
        (fun μ ↦ FracSobolev.splitTruncPerp N (toLower (le_add_of_nonneg_right ht) (ρ μ))) ≤
      (N : ℝ) ^ (-t) * paramSobolevNorm q γ (s + t) O ρ :=
  (paramSobolev_comp hγ (Real.rpow_nonneg (Nat.cast_nonneg N) (-t)) hO
    (fun u ↦ FracSobolev.splitTruncPerp N (toLower (le_add_of_nonneg_right ht) u))
    (fun k ↦ (FracSobolev.splitTruncPerpCLM (s - k) N).comp
      (toLower (sub_le_sub_right (le_add_of_nonneg_right ht) k)))
    (fun _ _ ↦ by simp only [ContinuousLinearMap.comp_apply, splitTruncPerpCLM_apply,
      toLower_splitTruncPerp, toLower_toLower])
    (fun k v ↦ splitNorm_splitTruncPerp_sub_le ht hN k v) hρ).2

/-- **Weighted parameter Sobolev interpolation inequality**. -/
theorem paramSobolevNorm_interp_le {q : ℕ} {γ s₁ s₂ s₃ θ : ℝ} (hγ : 0 ≤ γ) (hs₁₂ : s₁ ≤ s₂)
    (hs₃₂ : s₃ ≤ s₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs₃ : s₃ = θ * s₁ + (1 - θ) * s₂)
    {O : Set (Fin p → ℝ)} (hO : IsOpen O) {ρ : (Fin p → ℝ) → FracSobolev (ι₁ ⊕ ι₂) s₂}
    (hρ : HasParamSobolevBound q s₂ O ρ) :
    paramSobolevNorm q γ s₃ O (fun μ ↦ toLower hs₃₂ (ρ μ)) ≤
      paramSobolevNorm q γ s₁ O (fun μ ↦ toLower hs₁₂ (ρ μ)) ^ θ *
        paramSobolevNorm q γ s₂ O ρ ^ (1 - θ) := by
  have h1 := hρ.mono_s hs₁₂ hO
  rw [paramSobolevNorm_apply, paramSobolevNorm_apply, paramSobolevNorm_apply]
  refine sum_rpow_interp_le (multiIdxSet q)
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _))
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _))
    (fun _ _ ↦ mul_nonneg (pow_nonneg hγ _)
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _))
    hθ0 hθ1 fun α hα ↦ ?_
  obtain ⟨hc2, hb2⟩ := hρ (multiIdxOrder α) (mem_multiIdxSet.1 hα)
  obtain ⟨_, hb1⟩ := h1 (multiIdxOrder α) (mem_multiIdxSet.1 hα)
  let A := sSup ((fun μ ↦ splitNorm (s₁ - multiIdxOrder α) (multiIdxDeriv O α
    (fun μ' ↦ toLower (sub_le_self s₁ (Nat.cast_nonneg _)) (toLower hs₁₂ (ρ μ'))) μ)) '' O)
  let B := sSup ((fun μ ↦ splitNorm (s₂ - multiIdxOrder α) (multiIdxDeriv O α
    (fun μ' ↦ toLower (sub_le_self s₂ (Nat.cast_nonneg _)) (ρ μ')) μ)) '' O)
  have hA0 : 0 ≤ A := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _
  have hB0 : 0 ≤ B := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ splitNorm_nonneg _ _
  have hsSup : sSup ((fun μ ↦ splitNorm (s₃ - multiIdxOrder α) (multiIdxDeriv O α
      (fun μ' ↦ toLower (sub_le_self s₃ (Nat.cast_nonneg _)) (toLower hs₃₂ (ρ μ'))) μ)) '' O) ≤
      A ^ θ * B ^ (1 - θ) := by
    refine Real.sSup_le ?_ (mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _))
    rintro _ ⟨μ, hμ, rfl⟩; dsimp only
    have hL3 : (fun μ' ↦ toLower (sub_le_self s₃ (Nat.cast_nonneg (multiIdxOrder α)))
        (toLower hs₃₂ (ρ μ'))) = ⇑((toLower (sub_le_sub_right hs₃₂
          (multiIdxOrder α : ℝ))).restrictScalars ℝ) ∘
        fun μ' ↦ toLower (sub_le_self s₂ (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ') :=
      funext fun μ' ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', toLower_toLower]
    have hL1 : (fun μ' ↦ toLower (sub_le_self s₁ (Nat.cast_nonneg (multiIdxOrder α)))
        (toLower hs₁₂ (ρ μ'))) = ⇑((toLower (sub_le_sub_right hs₁₂
          (multiIdxOrder α : ℝ))).restrictScalars ℝ) ∘
        fun μ' ↦ toLower (sub_le_self s₂ (Nat.cast_nonneg (multiIdxOrder α))) (ρ μ') :=
      funext fun μ' ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', toLower_toLower]
    have hbd1 : splitNorm (s₁ - multiIdxOrder α)
        ((toLower (sub_le_sub_right hs₁₂ (multiIdxOrder α : ℝ)))
          (multiIdxDeriv O α (fun μ' ↦ toLower (sub_le_self s₂ (Nat.cast_nonneg _)) (ρ μ')) μ)) ≤
        A := by
      have hcomp := ((toLower (sub_le_sub_right hs₁₂ (multiIdxOrder α : ℝ))).restrictScalars ℝ
        ).multiIdxDeriv_comp_left hO hc2 hμ
      change _ = (toLower (sub_le_sub_right hs₁₂ (multiIdxOrder α : ℝ))) _ at hcomp
      rw [← hcomp, ← hL1]
      exact le_csSup (hb1 α rfl) (mem_image_of_mem _ hμ)
    rw [hL3, ((toLower (sub_le_sub_right hs₃₂ (multiIdxOrder α : ℝ))).restrictScalars ℝ
      ).multiIdxDeriv_comp_left hO hc2 hμ]
    exact (splitNorm_interp_le (sub_le_sub_right hs₁₂ _) (sub_le_sub_right hs₃₂ _)
      hθ0 hθ1 (by linarith) _).trans (mul_le_mul
        (Real.rpow_le_rpow (splitNorm_nonneg _ _) hbd1 hθ0)
        (Real.rpow_le_rpow (splitNorm_nonneg _ _) (le_csSup (hb2 α rfl)
          (mem_image_of_mem _ hμ)) (sub_nonneg.2 hθ1))
        (Real.rpow_nonneg (splitNorm_nonneg _ _) _) (Real.rpow_nonneg hA0 _))
  rw [Real.mul_rpow (pow_nonneg hγ _) hA0, Real.mul_rpow (pow_nonneg hγ _) hB0]
  refine (mul_le_mul_of_nonneg_left hsSup (pow_nonneg hγ _)).trans_eq ?_
  calc γ ^ multiIdxOrder α * (A ^ θ * B ^ (1 - θ))
      = ((γ ^ multiIdxOrder α) ^ θ * (γ ^ multiIdxOrder α) ^ (1 - θ)) * (A ^ θ * B ^ (1 - θ)) := by
        rw [rpow_interp_self_wps (pow_nonneg hγ _)]
    _ = _ := by ring

end SobolevParam

end ParamSpaces

end UnitAddTorus
