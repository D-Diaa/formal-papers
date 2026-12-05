module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# Multiple Exponential Correlation Decay for Symbolic Gibbs Equilibrium States

Koopman adjoint duality and $\rho_1$-Hölder spectral gap for the normalized Ruelle transfer
operator, one-sided and Kotani–Sunada two-sided $r$-fold exponential correlation decay for symbolic
Gibbs equilibria, and standard Lean axioms positive and negative primitivity-sharpness witnesses.

## Main declarations
- `Dynamics.sftTransferOp_mul_comp_oneSidedMarkovShift`,
  `Dynamics.IsRuelleGibbsEquilibrium.integral_normalizedTransferOp_mul`,
  `Dynamics.IsRuelleGibbsEquilibrium.integral_normalizedTransferOp_iterate_mul`,
  `Dynamics.IsRuelleGibbsEquilibrium.isOneSidedHolder_normalizedTransferOp_iterate`,
  `Dynamics.IsRuelleGibbsEquilibrium.normalizedTransferOp_spectral_gap`.
- `Dynamics.IsRuelleGibbsEquilibrium.exists_oneSided_multiple_correlation_decay`,
  `Dynamics.HasSymbolicMultipleCorrelationDecay`,
  `Dynamics.IsRuelleGibbsEquilibrium.hasSymbolicMultipleCorrelationDecay`,
  `Dynamics.exists_twoSided_multiple_correlation_decay`.
- `Dynamics.hasSymbolicMultipleCorrelationDecay_bernoulliTwoSidedFinTwo`,
  `Dynamics.isIrreducible_transitionMatrix_swapRel`, `Dynamics.swapMarkovMeasure`,
  `Dynamics.measurePreserving_swapMarkovMeasure`,
  `Dynamics.measureFreeEnergy_swapMarkovMeasure_zero`,
  `Dynamics.not_hasSymbolicMultipleCorrelationDecay_swapRel`.
-/
@[expose] public section
open Filter Finset MeasureTheory Set Topology
open scoped ENNReal
namespace Dynamics
private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ := .of_bound hf.aestronglyMeasurable B
  (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))

private lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := abs_integral_le_integral_abs.trans <|
  (integral_mono hf.abs (integrable_const B) hB).trans_eq (by simp)

private lemma fintype_prod_le_prod {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : (∏ i : ι, f i) ≤ ∏ i : ι, g i := by
  classical
  have hmem (s : Finset ι) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun i _ ↦ hf i) ((hf a).trans (hfg a))
  exact hmem Finset.univ

private lemma abs_prod_le_prod {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, |f i| ≤ g i) :
    |∏ i : ι, f i| ≤ ∏ i : ι, g i :=
  (Finset.abs_prod ..).trans_le (fintype_prod_le_prod (fun _ ↦ abs_nonneg _) h)

private lemma oneSidedSupNorm_le_holderNorm {ι : Type*} {T : ι → ι → Prop} {ρ : ℝ} (hρ : 0 < ρ)
    (f : OneSidedMarkovSpace T → ℝ) : oneSidedSupNorm f ≤ oneSidedHolderNorm ρ f :=
  le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg hρ f)

private lemma twoSidedSupNorm_le_holderNorm {ι : Type*} {T : ι → ι → Prop} {ρ : ℝ} (hρ : 0 < ρ)
    (f : TwoSidedMarkovSpace T → ℝ) : twoSidedSupNorm f ≤ twoSidedHolderNorm ρ f :=
  le_add_of_nonneg_right (twoSidedHolderSeminorm_nonneg hρ f)

private lemma twoSidedSeminorm_le_holderNorm {ι : Type*} {T : ι → ι → Prop} (ρ : ℝ)
    (f : TwoSidedMarkovSpace T → ℝ) : twoSidedHolderSeminorm ρ f ≤ twoSidedHolderNorm ρ f :=
  le_add_of_nonneg_left (twoSidedSupNorm_nonneg f)

private lemma oneSidedVar_le_of_bound {ι : Type*} {T : ι → ι → Prop}
    {f : OneSidedMarkovSpace T → ℝ} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo n x y → |f x - f y| ≤ B) :
    oneSidedVar n f ≤ B := Real.sSup_le (fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸ h x y hxy) hB

private lemma isProbabilityMeasure_map_twoSidedToOneSided {ι : Type*}
    [MeasurableSpace ι] {T : ι → ι → Prop} (μ : Measure (TwoSidedMarkovSpace T))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map (twoSidedToOneSided T)) :=
  ⟨by rw [Measure.map_apply (measurable_twoSidedToOneSided T) .univ, Set.preimage_univ,
    measure_univ]⟩

private lemma isOneSidedHolder_inv_of_pos_le {ι : Type*} {T : ι → ι → Prop} {ρ c₀ : ℝ}
    {h : OneSidedMarkovSpace T → ℝ} (hh : IsOneSidedHolder ρ h) (hc₀ : 0 < c₀)
    (hlo : ∀ x, c₀ ≤ h x) : IsOneSidedHolder ρ (fun x ↦ (h x)⁻¹) := by
  refine ⟨hh.1, ⟨c₀⁻¹, by rintro _ ⟨x, rfl⟩; dsimp only; rw [abs_of_pos (inv_pos.mpr
    (hc₀.trans_le (hlo x)))]; exact inv_anti₀ hc₀ (hlo x)⟩,
    ⟨(c₀ ^ 2)⁻¹ * oneSidedHolderSeminorm ρ h, fun _ ⟨n, hr⟩ ↦ hr ▸ (div_le_iff₀
      (pow_pos hh.1 n)).mpr ((oneSidedVar_le_of_bound (mul_nonneg (inv_nonneg.mpr (sq_nonneg c₀))
        (mul_nonneg (oneSidedHolderSeminorm_nonneg hh.1 h) (pow_nonneg hh.1.le n)))
      fun x y hxy ↦ ?_).trans_eq (by ring))⟩⟩
  have hx := hc₀.trans_le (hlo x); have hy := hc₀.trans_le (hlo y)
  have hprod : c₀ ^ 2 ≤ h x * h y := by rw [sq]; exact mul_le_mul (hlo x) (hlo y) hc₀.le hx.le
  rw [inv_sub_inv hx.ne' hy.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hx hy), div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ (sq_pos_of_pos hc₀) hprod)
    (abs_sub_le_oneSidedHolderSeminorm_mul_pow hh hxy) (abs_nonneg _)
    (inv_nonneg.mpr (sq_nonneg c₀))

private lemma isOneSidedHolder_sftTransferOp_iterate {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {g : OneSidedMarkovSpace T → ℝ} (hg : IsOneSidedHolder ρ g) :
    ∀ n : ℕ, IsOneSidedHolder ρ ((sftTransferOp T ψ)^[n] g)
  | 0 => hg
  | k + 1 => by
    rw [Function.iterate_succ_apply', show sftTransferOp T ψ ((sftTransferOp T ψ)^[k] g) =
      sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) ((sftTransferOp T ψ)^[k] g) from
      funext (sftTransferOp_apply T ψ _)]
    exact (isOneSidedHolder_sftBranchTransferOp hρ0 hρ1 hψ
      (isOneSidedHolder_sftTransferOp_iterate hρ0 hρ1 hψ hg k)).1
/-! ### Normalized Transfer Operator Adjoint and Spectral Gap -/
section NormalizedTransferOperator
variable {ι : Type*} [Fintype ι]
/-- Pull-out identity `L_ψ (f · (g ∘ σ_T^+)) = (L_ψ f) · g` for `Dynamics.sftTransferOp`. -/
theorem sftTransferOp_mul_comp_oneSidedMarkovShift (T : ι → ι → Prop)
    (ψ f g : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    sftTransferOp T ψ (fun y ↦ f y * g (oneSidedMarkovShift T y)) x =
      sftTransferOp T ψ f x * g x := by
  rw [sftTransferOp_apply, sftTransferOp_apply, sftBranchTransferOp_def, sftBranchTransferOp_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hx : x ∈ oneSidedBranchDomain T a
  · rw [oneSidedMarkovShift_oneSidedInverseBranch hx, mul_assoc]
  · simp [branchWeight_of_notMem hx]
variable [TopologicalSpace ι] [MeasurableSpace ι] {T : ι → ι → Prop} {ρ₁ lam : ℝ}
  {ψ₁ h : OneSidedMarkovSpace T → ℝ} {m ν : Measure (OneSidedMarkovSpace T)}
  {νHat : Measure (TwoSidedMarkovSpace T)}
namespace IsRuelleGibbsEquilibrium
variable (H : IsRuelleGibbsEquilibrium T ρ₁ ψ₁ lam h m ν νHat)
include H
private lemma exists_abs_normalizedTransferOp_le {φ : OneSidedMarkovSpace T → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x, |φ x| ≤ B) :
    ∃ B' : ℝ, ∀ x, |normalizedTransferOp T ψ₁ lam h φ x| ≤ B' := by
  obtain ⟨B, hB⟩ := hbdd; let M := max B 0; refine ⟨M, fun x ↦ ?_⟩
  have hle_pos (y) : h y * φ y ≤ (M • h) y := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((hB y).trans (le_max_left B 0))) (H.eigenfunc_pos y).le).trans_eq (by simp [M, mul_comm])
  have hle_neg (y) : ((-M) • h) y ≤ h y * φ y := by
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul, mul_comm M]
    have : -M ≤ φ y := by linarith [neg_abs_le (φ y), (hB y).trans (le_max_left B 0)]
    nlinarith [H.eigenfunc_pos y]
  have hup := sftTransferOp_mono (ψ := ψ₁) hle_pos x
  have hdn := sftTransferOp_mono (ψ := ψ₁) hle_neg x
  rw [sftTransferOp_smul, H.sftTransferOp_eigenfunc x] at hup hdn
  have hpos := mul_pos (inv_pos.mpr H.eigval_pos) (inv_pos.mpr (H.eigenfunc_pos x))
  have hx_ne := (H.eigenfunc_pos x).ne'; have hlam_ne := H.eigval_pos.ne'
  rw [normalizedTransferOp_def, abs_le]
  exact ⟨(by field_simp [hlam_ne, hx_ne] : -M = lam⁻¹ * (h x)⁻¹ * (-M * (lam * h x))).trans_le
      (mul_le_mul_of_nonneg_left hdn hpos.le),
    (mul_le_mul_of_nonneg_left hup hpos.le).trans_eq (by field_simp [hlam_ne, hx_ne])⟩

/-- Iterates of `Dynamics.normalizedTransferOp` preserve `Dynamics.IsOneSidedHolder ρ₁`. -/
theorem isOneSidedHolder_normalizedTransferOp_iterate {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ₁ φ) (n : ℕ) :
    IsOneSidedHolder ρ₁ ((normalizedTransferOp T ψ₁ lam h)^[n] φ) := by
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  have hh_inv := isOneSidedHolder_inv_of_pos_le H.isOneSidedHolder_eigenfunc hc₀ hlo
  have hL := isOneSidedHolder_sftTransferOp_iterate H.rho_pos H.rho_lt_one
    H.isOneSidedHolder_potential (H.isOneSidedHolder_eigenfunc.mul hφ) n
  rw [show (normalizedTransferOp T ψ₁ lam h)^[n] φ =
      (lam⁻¹ ^ n) • ((fun x ↦ (h x)⁻¹) * (sftTransferOp T ψ₁)^[n] (h * φ)) from funext fun x ↦ by
    rw [normalizedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne') n φ x,
      show (fun y ↦ h y * φ y) = h * φ from rfl]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring]
  exact (hh_inv.mul hL).smul (lam⁻¹ ^ n)

variable [MeasurableSingletonClass ι]
private lemma measurable_normalizedTransferOp {φ : OneSidedMarkovSpace T → ℝ} (hφ : Measurable φ) :
    Measurable (normalizedTransferOp T ψ₁ lam h φ) := by
  have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  rw [show normalizedTransferOp T ψ₁ lam h φ = fun x ↦
    lam⁻¹ * (h x)⁻¹ * sftTransferOp T ψ₁ (fun y ↦ h y * φ y) x from
    funext (normalizedTransferOp_def T ψ₁ lam h φ)]
  exact (measurable_const.mul hh_m.inv).mul
    (measurable_sftTransferOp (H.isOneSidedHolder_potential.measurable H.rho_lt_one) (hh_m.mul hφ))

/-- Single-step Koopman adjoint identity `∫ (L̃ φ) · g dν = ∫ φ · (g ∘ σ_T^+) dν`. -/
theorem integral_normalizedTransferOp_mul {φ g : OneSidedMarkovSpace T → ℝ}
    (hφ : Measurable φ) (hφ_bdd : ∃ B : ℝ, ∀ x, |φ x| ≤ B)
    (hg : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    ∫ x, normalizedTransferOp T ψ₁ lam h φ x * g x ∂ν =
      ∫ x, φ x * g (oneSidedMarkovShift T x) ∂ν := by
  obtain ⟨Bφ, hBφ⟩ := hφ_bdd; obtain ⟨Bg, hBg⟩ := hg_bdd
  have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  rw [H.integral_nu_eq, H.integral_nu_eq, show (fun x ↦ h x * (normalizedTransferOp T ψ₁ lam h φ x *
      g x)) = fun x ↦ lam⁻¹ * sftTransferOp T ψ₁ (fun y ↦ (h y * φ y) *
      g (oneSidedMarkovShift T y)) x from funext fun x ↦ by
        rw [sftTransferOp_mul_comp_oneSidedMarkovShift, normalizedTransferOp_def]
        have hx := (H.eigenfunc_pos x).ne'; field_simp [hx],
    integral_const_mul, H.integral_sftTransferOp_m (fun y ↦ (h y * φ y) *
      g (oneSidedMarkovShift T y)) ((hh_m.mul hφ).mul (hg.comp (measurable_oneSidedMarkovShift T)))
      ⟨oneSidedSupNorm h * max Bφ 0 * max Bg 0, fun y ↦ by
        rw [abs_mul, abs_mul]; exact mul_le_mul
          (mul_le_mul (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc y)
            ((hBφ y).trans (le_max_left Bφ 0)) (abs_nonneg _) (oneSidedSupNorm_nonneg h))
          ((hBg _).trans (le_max_left Bg 0)) (abs_nonneg _)
          (mul_nonneg (oneSidedSupNorm_nonneg h) (le_max_right Bφ 0))⟩,
    inv_mul_cancel_left₀ H.eigval_pos.ne']
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-- Iterated Koopman adjoint identity `∫ (L̃^[k] φ) · g dν = ∫ φ · (g ∘ (σ_T^+)^[k]) dν`. -/
theorem integral_normalizedTransferOp_iterate_mul {φ g : OneSidedMarkovSpace T → ℝ}
    (hφ : Measurable φ) (hφ_bdd : ∃ B : ℝ, ∀ x, |φ x| ≤ B)
    (hg : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) (k : ℕ) :
    ∫ x, (normalizedTransferOp T ψ₁ lam h)^[k] φ x * g x ∂ν =
      ∫ x, φ x * g ((oneSidedMarkovShift T)^[k] x) ∂ν := by
  induction k generalizing φ with
  | zero => simp
  | succ n ih =>
    obtain ⟨Bg, hBg⟩ := hg_bdd; simp_rw [Function.iterate_succ_apply]
    rw [ih (H.measurable_normalizedTransferOp hφ) (H.exists_abs_normalizedTransferOp_le hφ_bdd),
      H.integral_normalizedTransferOp_mul (g := fun x ↦ g ((oneSidedMarkovShift T)^[n] x)) hφ
        hφ_bdd (hg.comp ((measurable_oneSidedMarkovShift T).iterate n)) ⟨Bg, fun x ↦ hBg _⟩]

/-- **Normalized Transfer-Operator Spectral Gap**: `(normalizedTransferOp T ψ₁ lam h)^[n] φ`
converges exponentially fast to `∫ φ dν` in the one-sided $\rho_1$-Hölder norm. -/
theorem normalizedTransferOp_spectral_gap :
    ∃ C_L > 0, ∃ θ_L ∈ Set.Ioo (0 : ℝ) 1, ∀ (φ : OneSidedMarkovSpace T → ℝ),
      IsOneSidedHolder ρ₁ φ → ∀ n : ℕ,
        oneSidedHolderNorm ρ₁ (fun x ↦ (normalizedTransferOp T ψ₁ lam h)^[n] φ x - ∫ y, φ y ∂ν) ≤
          C_L * θ_L ^ n * oneSidedHolderNorm ρ₁ φ := by
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  have hh_inv := isOneSidedHolder_inv_of_pos_le H.isOneSidedHolder_eigenfunc hc₀ hlo
  obtain ⟨C, hC0, θ, ⟨hθ0, hθ1⟩, hgap⟩ := H.spectral_gap
  let C_L := max (oneSidedHolderNorm ρ₁ (fun x ↦ (h x)⁻¹) * C * oneSidedHolderNorm ρ₁ h) 1
  refine ⟨C_L, lt_of_lt_of_le zero_lt_one (le_max_right _ _), θ, ⟨hθ0, hθ1⟩, fun φ hφ n ↦ ?_⟩
  let D (x) : ℝ := lam⁻¹ ^ n * (sftTransferOp T ψ₁)^[n] (h * φ) x - (∫ y, (h * φ) y ∂m) * h x
  have hD_hol : IsOneSidedHolder ρ₁ D := ((isOneSidedHolder_sftTransferOp_iterate H.rho_pos
    H.rho_lt_one H.isOneSidedHolder_potential (H.isOneSidedHolder_eigenfunc.mul hφ) n).smul
    (lam⁻¹ ^ n)).sub (H.isOneSidedHolder_eigenfunc.smul (∫ y, (h * φ) y ∂m))
  rw [show (fun x ↦ (normalizedTransferOp T ψ₁ lam h)^[n] φ x - ∫ y, φ y ∂ν) =
      (fun x ↦ (h x)⁻¹) * D from funext fun x ↦ by
    rw [Pi.mul_apply, normalizedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne') n φ x,
      H.integral_nu_eq]; dsimp only [D]; have hx := (H.eigenfunc_pos x).ne'
    change lam⁻¹ ^ n * (h x)⁻¹ * (sftTransferOp T ψ₁)^[n] (h * φ) x - ∫ y, (h * φ) y ∂m =
      (h x)⁻¹ * (lam⁻¹ ^ n * (sftTransferOp T ψ₁)^[n] (h * φ) x - (∫ y, (h * φ) y ∂m) * h x)
    field_simp [hx]]
  have hinv_nn := oneSidedHolderNorm_nonneg H.rho_pos (fun x ↦ (h x)⁻¹)
  calc oneSidedHolderNorm ρ₁ ((fun x ↦ (h x)⁻¹) * D)
      ≤ oneSidedHolderNorm ρ₁ (fun x ↦ (h x)⁻¹) * oneSidedHolderNorm ρ₁ D :=
        oneSidedHolderNorm_mul_le hh_inv hD_hol
    _ ≤ oneSidedHolderNorm ρ₁ (fun x ↦ (h x)⁻¹) *
          (C * θ ^ n * (oneSidedHolderNorm ρ₁ h * oneSidedHolderNorm ρ₁ φ)) :=
        mul_le_mul_of_nonneg_left ((hgap (h * φ) (H.isOneSidedHolder_eigenfunc.mul hφ) n).trans
          (mul_le_mul_of_nonneg_left (oneSidedHolderNorm_mul_le H.isOneSidedHolder_eigenfunc hφ)
            (mul_nonneg hC0 (pow_nonneg hθ0.le n)))) hinv_nn
    _ = (oneSidedHolderNorm ρ₁ (fun x ↦ (h x)⁻¹) * C * oneSidedHolderNorm ρ₁ h) *
          θ ^ n * oneSidedHolderNorm ρ₁ φ := by ring
    _ ≤ C_L * θ ^ n * oneSidedHolderNorm ρ₁ φ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ0.le n))
        (oneSidedHolderNorm_nonneg H.rho_pos φ)

/-! ### One-Sided $r$-Fold Exponential Correlation Decay -/
/-- **One-Sided $r$-Fold Exponential Correlation Decay**: under `IsRuelleGibbsEquilibrium`, joint
correlations of $r$ one-sided $\rho_1$-Hölder observables decay exponentially in the minimum lag. -/
theorem exists_oneSided_multiple_correlation_decay (r : ℕ) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ (φ : Fin r → OneSidedMarkovSpace T → ℝ),
      (∀ i, IsOneSidedHolder ρ₁ (φ i)) → ∀ (n : Fin (r - 1) → ℕ) (m : ℕ), (∀ j, m ≤ n j) →
        |∫ x, (∏ i : Fin r, φ i ((oneSidedMarkovShift T)^[
          ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0] x)) ∂ν -
          ∏ i : Fin r, ∫ x, φ i x ∂ν| ≤ C * (∏ i : Fin r, oneSidedHolderNorm ρ₁ (φ i)) * θ ^ m := by
  have := H.isProbabilityMeasure_nu
  obtain ⟨C_L, hC_L, θ_L, hθ_L, hgap⟩ := H.normalizedTransferOp_spectral_gap
  refine ⟨(r : ℝ) * C_L + 1, by positivity, θ_L, hθ_L, ?_⟩
  induction r with
  | zero => intro _ _ _ m _; simp [pow_nonneg hθ_L.1.le m]
  | succ r₁ ih =>
    cases r₁ with
    | zero =>
      intro φ _ _ m _
      simpa [Fin.prod_univ_one] using mul_nonneg
        (mul_nonneg (by positivity : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) * C_L + 1)
          (oneSidedHolderNorm_nonneg H.rho_pos (φ 0))) (pow_nonneg hθ_L.1.le m)
    | succ d =>
      intro (φ : Fin (d + 2) → OneSidedMarkovSpace T → ℝ) (hφ : ∀ i : Fin (d + 2), _)
        (n : Fin (d + 1) → ℕ) m (hn : ∀ j : Fin (d + 1), m ≤ n j)
      change |∫ x, (∏ i : Fin (d + 2), φ i ((oneSidedMarkovShift T)^[
          ∑ j : Fin (d + 1), if (j : ℕ) < (i : ℕ) then n j else 0] x)) ∂ν -
          ∏ i : Fin (d + 2), ∫ x, φ i x ∂ν| ≤
          (((d + 2 : ℕ) : ℝ) * C_L + 1) * (∏ i : Fin (d + 2), oneSidedHolderNorm ρ₁ (φ i)) * θ_L ^ m
      let C' : ℝ := ((d + 1 : ℕ) : ℝ) * C_L + 1
      let σ := oneSidedMarkovShift T; let Lnorm := normalizedTransferOp T ψ₁ lam h
      let φ' (k : Fin (d + 1)) := φ k.succ; let n' (j : Fin d) := n j.succ
      let S' (k : Fin (d + 1)) : ℕ := ∑ j : Fin d, if (j : ℕ) < (k : ℕ) then n' j else 0
      let G (y : OneSidedMarkovSpace T) : ℝ := ∏ k : Fin (d + 1), φ' k (σ^[S' k] y)
      have hprod_eq (x : OneSidedMarkovSpace T) : (∏ i : Fin (d + 2), φ i (σ^[
            ∑ j : Fin (d + 1), if (j : ℕ) < (i : ℕ) then n j else 0] x)) =
            φ 0 x * G (σ^[n 0] x) := by
        rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
          Finset.sum_const_zero, Function.iterate_zero_apply]
        refine congrArg (φ 0 x * ·) (Finset.prod_congr rfl fun k _ ↦ ?_)
        have hsum : (∑ j : Fin (d + 1), if (j : ℕ) < (k.succ : ℕ) then n j else 0) =
            S' k + n 0 := by
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ,
            ↓reduceIte, Nat.succ_lt_succ_iff]; exact Nat.add_comm _ _
        rw [hsum, Function.iterate_add_apply]
      have hG_m : Measurable G := Finset.measurable_prod Finset.univ fun k _ ↦
        ((hφ k.succ).measurable H.rho_lt_one).comp ((measurable_oneSidedMarkovShift T).iterate _)
      let BG : ℝ := ∏ k : Fin (d + 1), oneSidedSupNorm (φ' k)
      have hBG_nn : 0 ≤ BG := Finset.prod_nonneg fun k _ ↦ oneSidedSupNorm_nonneg (φ' k)
      have hG_bdd (y) : |G y| ≤ BG :=
        abs_prod_le_prod fun k ↦ abs_apply_le_oneSidedSupNorm (hφ k.succ) _
      have hadj := H.integral_normalizedTransferOp_iterate_mul ((hφ 0).measurable H.rho_lt_one)
        ⟨_, abs_apply_le_oneSidedSupNorm (hφ 0)⟩ hG_m ⟨BG, hG_bdd⟩ (n 0)
      let I₀ : ℝ := ∫ y, φ 0 y ∂ν; let R₀ (x) : ℝ := Lnorm^[n 0] (φ 0) x - I₀
      have hR₀_hol : IsOneSidedHolder ρ₁ R₀ :=
        (H.isOneSidedHolder_normalizedTransferOp_iterate (hφ 0) (n 0)).sub
          (isOneSidedHolder_const H.rho_pos I₀)
      have hRG_bdd (x) : |R₀ x * G x| ≤ oneSidedSupNorm R₀ * BG := by
        rw [abs_mul]; exact mul_le_mul (abs_apply_le_oneSidedSupNorm hR₀_hol x) (hG_bdd x)
          (abs_nonneg _) (oneSidedSupNorm_nonneg R₀)
      have hG_int : Integrable G ν := integrable_of_bounded hG_m hG_bdd
      have hRG_int : Integrable (fun x ↦ R₀ x * G x) ν :=
        integrable_of_bounded ((hR₀_hol.measurable H.rho_lt_one).mul hG_m) hRG_bdd
      rw [show ∫ x, (∏ i : Fin (d + 2), φ i ((oneSidedMarkovShift T)^[
            ∑ j : Fin (d + 1), if (j : ℕ) < (i : ℕ) then n j else 0] x)) ∂ν -
            ∏ i : Fin (d + 2), ∫ x, φ i x ∂ν =
          I₀ * (∫ x, G x ∂ν - ∏ k : Fin (d + 1), ∫ x, φ' k x ∂ν) + ∫ x, R₀ x * G x ∂ν from by
        simp_rw [show oneSidedMarkovShift T = σ from rfl, hprod_eq]
        rw [← hadj, show (fun x ↦ Lnorm^[n 0] (φ 0) x * G x) =
            fun x ↦ I₀ * G x + R₀ x * G x from funext fun x ↦ by dsimp only [R₀]; ring,
          integral_add (hG_int.const_mul I₀) hRG_int, integral_const_mul, Fin.prod_univ_succ]
        dsimp only [I₀, φ']; ring]
      have hI₀_le : |I₀| ≤ oneSidedHolderNorm ρ₁ (φ 0) :=
        (abs_integral_le_of_bound ((hφ 0).integrable H.rho_lt_one ν)
          (abs_apply_le_oneSidedSupNorm (hφ 0))).trans (oneSidedSupNorm_le_holderNorm H.rho_pos _)
      have hterm1 : |I₀ * (∫ x, G x ∂ν - ∏ k : Fin (d + 1), ∫ x, φ' k x ∂ν)| ≤
          C' * (∏ i : Fin (d + 2), oneSidedHolderNorm ρ₁ (φ i)) * θ_L ^ m := by
        rw [abs_mul, Fin.prod_univ_succ (f := fun i ↦ oneSidedHolderNorm ρ₁ (φ i))]
        have hih : |∫ x, G x ∂ν - ∏ k : Fin (d + 1), ∫ x, φ' k x ∂ν| ≤
            C' * (∏ k : Fin (d + 1), oneSidedHolderNorm ρ₁ (φ k.succ)) * θ_L ^ m :=
          ih φ' (fun k ↦ hφ k.succ) n' m (fun j ↦ hn j.succ)
        calc |I₀| * |∫ x, G x ∂ν - ∏ k : Fin (d + 1), ∫ x, φ' k x ∂ν|
            ≤ oneSidedHolderNorm ρ₁ (φ 0) *
                (C' * (∏ k : Fin (d + 1), oneSidedHolderNorm ρ₁ (φ k.succ)) * θ_L ^ m) :=
              mul_le_mul hI₀_le hih (abs_nonneg _) (oneSidedHolderNorm_nonneg H.rho_pos (φ 0))
          _ = C' * (oneSidedHolderNorm ρ₁ (φ 0) *
                ∏ k : Fin (d + 1), oneSidedHolderNorm ρ₁ (φ k.succ)) * θ_L ^ m := by ring
      have hR₀_sup : oneSidedSupNorm R₀ ≤ C_L * θ_L ^ m * oneSidedHolderNorm ρ₁ (φ 0) :=
        ((oneSidedSupNorm_le_holderNorm H.rho_pos R₀).trans (hgap (φ 0) (hφ 0) (n 0))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hθ_L.1.le hθ_L.2.le (hn 0)) hC_L.le)
            (oneSidedHolderNorm_nonneg H.rho_pos (φ 0)))
      have hBG_le : BG ≤ ∏ k : Fin (d + 1), oneSidedHolderNorm ρ₁ (φ k.succ) :=
        fintype_prod_le_prod (fun k ↦ oneSidedSupNorm_nonneg (φ' k))
          fun k ↦ oneSidedSupNorm_le_holderNorm H.rho_pos (φ k.succ)
      have hterm2 : |∫ x, R₀ x * G x ∂ν| ≤
          C_L * (∏ i : Fin (d + 2), oneSidedHolderNorm ρ₁ (φ i)) * θ_L ^ m := by
        rw [Fin.prod_univ_succ]
        calc |∫ x, R₀ x * G x ∂ν| ≤ oneSidedSupNorm R₀ * BG := abs_integral_le_of_bound hRG_int
              hRG_bdd
          _ ≤ (C_L * θ_L ^ m * oneSidedHolderNorm ρ₁ (φ 0)) *
                ∏ k : Fin (d + 1), oneSidedHolderNorm ρ₁ (φ k.succ) :=
              mul_le_mul hR₀_sup hBG_le hBG_nn (mul_nonneg (mul_nonneg hC_L.le
                (pow_nonneg hθ_L.1.le m)) (oneSidedHolderNorm_nonneg H.rho_pos (φ 0)))
          _ = C_L * (oneSidedHolderNorm ρ₁ (φ 0) *
                ∏ k : Fin (d + 1), oneSidedHolderNorm ρ₁ (φ k.succ)) * θ_L ^ m := by ring
      refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
      dsimp only [C']; push_cast; ring
end IsRuelleGibbsEquilibrium
end NormalizedTransferOperator
/-! ### Two-Sided $r$-Fold Exponential Correlation Decay (Kotani–Sunada) -/
section TwoSidedMultipleCorrelation
/-- Uniform $r$-fold exponential correlation decay at two-sided symbolic Hölder rate `ρ_obs`. -/
def HasSymbolicMultipleCorrelationDecay {ι : Type*} [TopologicalSpace ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (νHat : Measure (TwoSidedMarkovSpace T)) (ρ_obs : ℝ) (r : ℕ) : Prop :=
  ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ (F : Fin r → TwoSidedMarkovSpace T → ℝ),
    (∀ i, IsTwoSidedHolder ρ_obs (F i)) → ∀ (n : Fin (r - 1) → ℕ) (m : ℕ), (∀ j, m ≤ n j) →
      |∫ ω, (∏ i : Fin r, F i ((⇑(twoSidedMarkovShift T))^[
        ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0] ω)) ∂νHat -
        ∏ i : Fin r, ∫ ω, F i ω ∂νHat| ≤ C * (∏ i : Fin r, twoSidedHolderNorm ρ_obs (F i)) * θ ^ m

lemma hasSymbolicMultipleCorrelationDecay_def {ι : Type*} [TopologicalSpace ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (νHat : Measure (TwoSidedMarkovSpace T)) (ρ_obs : ℝ) (r : ℕ) :
    HasSymbolicMultipleCorrelationDecay T νHat ρ_obs r = (∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (F : Fin r → TwoSidedMarkovSpace T → ℝ), (∀ i, IsTwoSidedHolder ρ_obs (F i)) →
        ∀ (n : Fin (r - 1) → ℕ) (m : ℕ), (∀ j, m ≤ n j) →
          |∫ ω, (∏ i : Fin r, F i ((⇑(twoSidedMarkovShift T))^[∑ j : Fin (r - 1),
            if (j : ℕ) < (i : ℕ) then n j else 0] ω)) ∂νHat - ∏ i : Fin r, ∫ ω, F i ω ∂νHat| ≤
            C * (∏ i : Fin r, twoSidedHolderNorm ρ_obs (F i)) * θ ^ m) := rfl

@[simp, grind =] lemma hasSymbolicMultipleCorrelationDecay_iff {ι : Type*} [TopologicalSpace ι]
    [MeasurableSpace ι] {T : ι → ι → Prop} {νHat : Measure (TwoSidedMarkovSpace T)} {ρ_obs : ℝ}
    {r : ℕ} : HasSymbolicMultipleCorrelationDecay T νHat ρ_obs r ↔
      ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ (F : Fin r → TwoSidedMarkovSpace T → ℝ),
        (∀ i, IsTwoSidedHolder ρ_obs (F i)) → ∀ (n : Fin (r - 1) → ℕ) (m : ℕ), (∀ j, m ≤ n j) →
          |∫ ω, (∏ i : Fin r, F i ((⇑(twoSidedMarkovShift T))^[∑ j : Fin (r - 1),
            if (j : ℕ) < (i : ℕ) then n j else 0] ω)) ∂νHat - ∏ i : Fin r, ∫ ω, F i ω ∂νHat| ≤
            C * (∏ i : Fin r, twoSidedHolderNorm ρ_obs (F i)) * θ ^ m := Iff.rfl

private lemma exists_successor_of_isIrreducible {ι : Type*} {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a : ι) : ∃ b : ι, T a b := by
  let : Quiver ι := (Matrix.transitionMatrix ℝ T).toQuiver
  have hfirst : ∀ {c : ι} (p : Quiver.Path a c), 0 < p.length → ∃ b : ι, T a b := by
    intro c p hp; induction p with
    | nil => simp at hp
    | @cons d _ q e ih => cases q with
      | nil => exact ⟨_, (Matrix.transitionMatrix_pos_iff ℝ).mp e.down⟩
      | cons _ _ => exact ih (by simp)
  obtain ⟨p, hp⟩ := hirr.connected a a; exact hfirst p hp

private noncomputable def succSym {ι : Type*} {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a : ι) : ι :=
  (exists_successor_of_isIrreducible hirr a).choose

private lemma succSym_spec {ι : Type*} {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a : ι) : T a (succSym hirr a) :=
  (exists_successor_of_isIrreducible hirr a).choose_spec

private noncomputable def truncateRight {ι : Type*} {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (M : ℕ)
    (x : OneSidedMarkovSpace T) : OneSidedMarkovSpace T :=
  ⟨fun n ↦ if n ≤ M then x.1 n else (succSym hirr)^[n - M] (x.1 M), fun n ↦ by
    dsimp only; by_cases hn1 : n + 1 ≤ M
    · rw [ite_eq_left (by omega : n ≤ M), ite_eq_left hn1]; exact x.2 n
    · by_cases hn : n ≤ M
      · obtain rfl : n = M := by omega
        rw [ite_eq_left le_rfl, ite_eq_right hn1, Nat.add_sub_cancel_left, Function.iterate_one]
        exact succSym_spec hirr (x.1 n)
      · rw [ite_eq_right hn, ite_eq_right hn1, show n + 1 - M = (n - M) + 1 by omega,
          Function.iterate_succ_apply']; exact succSym_spec hirr _⟩

private lemma truncateRight_eq_of_agreesUpTo {ι : Type*} {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) {M : ℕ}
    {x y : OneSidedMarkovSpace T} (hxy : OneSidedAgreesUpTo (M + 1) x y) :
    truncateRight hirr M x = truncateRight hirr M y := Subtype.ext (funext fun n ↦ by
  change (if n ≤ M then x.1 n else (succSym hirr)^[n - M] (x.1 M)) =
    if n ≤ M then y.1 n else (succSym hirr)^[n - M] (y.1 M)
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn, ite_eq_left hn]; exact hxy n (by omega)
  · rw [ite_eq_right hn, ite_eq_right hn, hxy M (Nat.lt_succ_self M)])

private noncomputable def approxOneSided {ι : Type*} [TopologicalSpace ι] {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (k : ℕ)
    (f : TwoSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) : ℝ :=
  f ((⇑(twoSidedMarkovShift T))^[k] (sinaiExtendLeft hirr (truncateRight hirr (2 * k) x)))

private lemma approxOneSided_props {ι : Type*} [TopologicalSpace ι] {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) {ρ₁ ρ_obs : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) {f : TwoSidedMarkovSpace T → ℝ}
    (hf : IsTwoSidedHolder ρ_obs f) (k : ℕ) :
    (∀ x, |approxOneSided hirr k f x| ≤ twoSidedSupNorm f) ∧
      (∀ ω : TwoSidedMarkovSpace T, |f ω - approxOneSided hirr k f
        (twoSidedToOneSided T ((⇑(twoSidedMarkovShift T).symm)^[k] ω))| ≤
        twoSidedHolderNorm ρ_obs f * ρ_obs ^ k) ∧
      IsOneSidedHolder ρ₁ (approxOneSided hirr k f) ∧ oneSidedHolderNorm ρ₁
        (approxOneSided hirr k f) ≤ 3 * (ρ₁⁻¹) ^ (2 * k) * twoSidedHolderNorm ρ_obs f := by
  let g := approxOneSided hirr k f
  have hg_bdd (x) : |g x| ≤ twoSidedSupNorm f := abs_apply_le_twoSidedSupNorm hf _
  have happrox (ω : TwoSidedMarkovSpace T) :
      |f ω - g (twoSidedToOneSided T ((⇑(twoSidedMarkovShift T).symm)^[k] ω))| ≤
        twoSidedHolderNorm ρ_obs f * ρ_obs ^ k := by
    refine (abs_sub_le_twoSidedHolderSeminorm_mul_pow hf fun z hz ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (twoSidedSeminorm_le_holderNorm ρ_obs f) (pow_nonneg hf.1.le k))
    have hz_b := abs_le.mp hz; let j : ℕ := (z + (k : ℤ)).toNat
    have hj_eq : (j : ℤ) = z + (k : ℤ) := Int.toNat_of_nonneg (by omega)
    rw [twoSidedMarkovShift_iterate_coe_apply, ← hj_eq, sinaiExtendLeft_val_natCast]
    change ω.1 z = (if j ≤ 2 * k then
      (twoSidedToOneSided T ((⇑(twoSidedMarkovShift T).symm)^[k] ω)).1 j
      else (succSym hirr)^[j - 2 * k] _)
    rw [ite_eq_left (by omega : j ≤ 2 * k), twoSidedToOneSided_val_apply,
      twoSidedMarkovShift_symm_iterate_coe_apply]; exact congrArg ω.1 (by omega)
  let Bv : ℝ := 2 * (ρ₁⁻¹) ^ (2 * k) * twoSidedSupNorm f
  have hBv_nn : 0 ≤ Bv := mul_nonneg (mul_nonneg zero_le_two
    (pow_nonneg (inv_nonneg.mpr hρ₁0.le) _)) (twoSidedSupNorm_nonneg f)
  have hvar_bound (n : ℕ) : oneSidedVar n g / ρ₁ ^ n ≤ Bv := by
    by_cases hn : 2 * k + 1 ≤ n
    · have h0 : oneSidedVar n g = 0 := le_antisymm (oneSidedVar_le_of_bound le_rfl fun x y hxy ↦ by
        have heq := truncateRight_eq_of_agreesUpTo hirr (M := 2 * k)
          fun j hj ↦ hxy j (lt_of_lt_of_le hj hn)
        dsimp only [g, approxOneSided]; rw [heq, sub_self, abs_zero]) (oneSidedVar_nonneg n g)
      rw [h0, zero_div]; exact hBv_nn
    · have hvar2 := oneSidedVar_le_of_bound (mul_nonneg zero_le_two (twoSidedSupNorm_nonneg f))
        (f := g) (n := n) fun x y _ ↦ (abs_sub _ _).trans (by linarith [hg_bdd x, hg_bdd y])
      refine (div_le_div₀ (mul_nonneg zero_le_two (twoSidedSupNorm_nonneg f)) hvar2
        (pow_pos hρ₁0 (2 * k)) (pow_le_pow_of_le_one hρ₁0.le hρ₁1.le (by omega))).trans_eq ?_
      dsimp only [Bv]; rw [div_eq_mul_inv, inv_pow]; ring
  have hg_hol : IsOneSidedHolder ρ₁ g := ⟨hρ₁0, ⟨twoSidedSupNorm f, fun _ ⟨x, hr⟩ ↦ hr ▸ hg_bdd x⟩,
    ⟨Bv, fun _ ⟨n, hr⟩ ↦ hr ▸ hvar_bound n⟩⟩
  have hg_norm : oneSidedHolderNorm ρ₁ g ≤ 3 * (ρ₁⁻¹) ^ (2 * k) * twoSidedHolderNorm ρ_obs f := by
    have h1 : oneSidedSupNorm g ≤ twoSidedSupNorm f :=
      Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ hg_bdd x) (twoSidedSupNorm_nonneg f)
    have h2 : oneSidedHolderSeminorm ρ₁ g ≤ Bv :=
      Real.sSup_le (fun _ ⟨n, hr⟩ ↦ hr ▸ hvar_bound n) hBv_nn
    have hinv_ge : (1 : ℝ) ≤ (ρ₁⁻¹) ^ (2 * k) := one_le_pow₀ ((one_le_inv₀ hρ₁0).mpr hρ₁1.le)
    rw [oneSidedHolderNorm_def]; dsimp only [Bv] at h2
    nlinarith [twoSidedSupNorm_le_holderNorm hf.1 f,
      mul_le_mul_of_nonneg_right hinv_ge (twoSidedSupNorm_nonneg f)]
  exact ⟨hg_bdd, happrox, hg_hol, hg_norm⟩

private lemma abs_prod_sub_prod_le : ∀ (r : ℕ) (u v N : Fin r → ℝ) {η : ℝ}, 0 ≤ η →
    (∀ i, |u i| ≤ N i) → (∀ i, |v i| ≤ N i) → (∀ i, |u i - v i| ≤ N i * η) →
    |(∏ i : Fin r, u i) - ∏ i : Fin r, v i| ≤ (r : ℝ) * (∏ i : Fin r, N i) * η
  | 0, _, _, _, _, _, _, _, _ => by simp
  | d + 1, u, v, N, η, hη, hu, hv, huv => by
    have hN (i : Fin (d + 1)) : 0 ≤ N i := (abs_nonneg (u i)).trans (hu i)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      show u 0 * (∏ j : Fin d, u j.succ) - v 0 * (∏ j : Fin d, v j.succ) =
        (u 0 - v 0) * (∏ j : Fin d, u j.succ) +
          v 0 * ((∏ j : Fin d, u j.succ) - ∏ j : Fin d, v j.succ) by ring]
    have ht1 : |(u 0 - v 0) * ∏ j : Fin d, u j.succ| ≤ (N 0 * ∏ j : Fin d, N j.succ) * η := by
      rw [abs_mul]; exact (mul_le_mul (huv 0) (abs_prod_le_prod fun j : Fin d ↦ hu j.succ)
        (abs_nonneg _) (mul_nonneg (hN 0) hη)).trans_eq (by ring)
    have ht2 : |v 0 * ((∏ j : Fin d, u j.succ) - ∏ j : Fin d, v j.succ)| ≤
        (d : ℝ) * (N 0 * ∏ j : Fin d, N j.succ) * η := by
      rw [abs_mul]
      exact (mul_le_mul (hv 0) (abs_prod_sub_prod_le d (fun j ↦ u j.succ) (fun j ↦ v j.succ)
        (fun j ↦ N j.succ) hη (fun j ↦ hu j.succ) (fun j ↦ hv j.succ) (fun j ↦ huv j.succ))
        (abs_nonneg _) (hN 0)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by push_cast; ring))

section GibbsTwoSidedCorrelation
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {T : ι → ι → Prop} {ρ₁ lam : ℝ}
  {ψ₁ h : OneSidedMarkovSpace T → ℝ} {m ν : Measure (OneSidedMarkovSpace T)}
  {νHat : Measure (TwoSidedMarkovSpace T)}
namespace IsRuelleGibbsEquilibrium
variable (H : IsRuelleGibbsEquilibrium T ρ₁ ψ₁ lam h m ν νHat)
include H
/-- **Kotani–Sunada Two-Sided Multiple Exponential Correlation Decay**: for any irreducible
transition relation `T` and Ruelle–Gibbs equilibrium `H`, `νHat` satisfies
`HasSymbolicMultipleCorrelationDecay T νHat ρ_obs r` for all `ρ_obs ∈ (0, 1)` and `r : ℕ`. -/
theorem hasSymbolicMultipleCorrelationDecay (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    {ρ_obs : ℝ} (hρ_obs : ρ_obs ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) :
    HasSymbolicMultipleCorrelationDecay T νHat ρ_obs r := by
  have := H.isProbabilityMeasure_nuHat; have := H.isProbabilityMeasure_nu
  obtain ⟨C₁, hC₁, θ₁, ⟨hθ₁0, hθ₁1⟩, hcorr₁⟩ := H.exists_oneSided_multiple_correlation_decay r
  let A : ℝ := (ρ₁⁻¹) ^ (2 * r); have hA_pos : 0 < A := pow_pos (inv_pos.mpr H.rho_pos) (2 * r)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ((tendsto_order.mp (by
    simpa using tendsto_const_nhds (x := A).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₁0.le hθ₁1) :
    Tendsto (fun k : ℕ ↦ A * θ₁ ^ k) atTop (𝓝 0))).2 (1 / 2) (by norm_num))
  let L : ℕ := L₀ + 1; have hL_pos : 0 < L := Nat.succ_pos L₀
  have hAL : A * θ₁ ^ L ≤ 1 / 2 := (hL₀ L (Nat.le_succ L₀)).le
  let β : ℝ := max ρ_obs (1 / 2); have hβ0 : 0 < β := lt_max_of_lt_left hρ_obs.1
  have hβ1 : β < 1 := max_lt hρ_obs.2 (by norm_num)
  let θ : ℝ := β ^ ((L : ℝ)⁻¹); have hθ0 : 0 < θ := Real.rpow_pos_of_pos hβ0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one hβ0.le hβ1 (inv_pos.mpr (Nat.cast_pos.mpr hL_pos))
  have hθL : θ ^ L = β := by rw [← Real.rpow_natCast θ L, ← Real.rpow_mul hβ0.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL_pos.ne'), Real.rpow_one]
  let C : ℝ := (2 * (r : ℝ) + C₁ * (3 : ℝ) ^ r) * β⁻¹
  refine ⟨C, by positivity, θ, ⟨hθ0, hθ1⟩, fun F hF n m hn ↦ ?_⟩
  let k : ℕ := m / L; let σ := ⇑(twoSidedMarkovShift T)
  let σ_inv := ⇑(twoSidedMarkovShift T).symm; let σ₁ := oneSidedMarkovShift T
  let π_k : TwoSidedMarkovSpace T → OneSidedMarkovSpace T := twoSidedToOneSided T ∘ σ_inv^[k]
  have hπk_m : Measurable π_k :=
    (measurable_twoSidedToOneSided T).comp ((measurable_twoSidedMarkovShift_symm T).iterate k)
  have hπk_map : νHat.map π_k = ν := by
    rw [show π_k = twoSidedToOneSided T ∘ σ_inv^[k] from rfl, ← Measure.map_map
      (measurable_twoSidedToOneSided T) ((measurable_twoSidedMarkovShift_symm T).iterate k),
      (measurePreserving_twoSidedMarkovShift_symm_iterate H.measurePreserving_nuHat k).map_eq,
      H.map_twoSidedToOneSided_nuHat]
  have hπk_shift (s : ℕ) (ω : TwoSidedMarkovSpace T) : π_k (σ^[s] ω) = σ₁^[s] (π_k ω) :=
    Subtype.ext (funext fun j ↦ by
      simp only [π_k, Function.comp_apply, σ, σ_inv, σ₁, twoSidedToOneSided_val_apply,
        twoSidedMarkovShift_symm_iterate_coe_apply, twoSidedMarkovShift_iterate_coe_apply,
        oneSidedMarkovShift_iterate_val_apply]; exact congrArg ω.1 (by omega))
  let g (i : Fin r) := approxOneSided hirr k (F i)
  have hg_props (i : Fin r) := approxOneSided_props hirr H.rho_pos H.rho_lt_one (hF i) k
  let N (i : Fin r) := twoSidedHolderNorm ρ_obs (F i); let P : ℝ := ∏ i : Fin r, N i
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ twoSidedHolderNorm_nonneg hρ_obs.1 (F i)
  have hFN_le (i : Fin r) (ω) : |F i ω| ≤ N i :=
    (abs_apply_le_twoSidedSupNorm (hF i) ω).trans (twoSidedSupNorm_le_holderNorm hρ_obs.1 _)
  have hgN_le (i : Fin r) (x) : |g i x| ≤ N i :=
    ((hg_props i).1 x).trans (twoSidedSupNorm_le_holderNorm hρ_obs.1 _)
  let S (i : Fin r) : ℕ := ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0
  let prodF (ω) : ℝ := ∏ i : Fin r, F i (σ^[S i] ω)
  let prodG₁ (x) : ℝ := ∏ i : Fin r, g i (σ₁^[S i] x)
  have hprodF_int : Integrable prodF νHat :=
    integrable_of_bounded (Finset.measurable_prod Finset.univ fun i _ ↦
      ((hF i).measurable hρ_obs.2).comp ((measurable_twoSidedMarkovShift T).iterate (S i)))
      fun ω ↦ abs_prod_le_prod fun i ↦ hFN_le i _
  have hprodG₁_m : Measurable prodG₁ := Finset.measurable_prod Finset.univ fun i _ ↦
    ((hg_props i).2.2.1.measurable H.rho_lt_one).comp ((measurable_oneSidedMarkovShift T).iterate _)
  have hprodG_int : Integrable (fun ω ↦ prodG₁ (π_k ω)) νHat :=
    integrable_of_bounded (hprodG₁_m.comp hπk_m) fun ω ↦ abs_prod_le_prod fun i ↦ hgN_le i _
  have herr_joint : |∫ ω, prodF ω ∂νHat - ∫ x, prodG₁ x ∂ν| ≤ (r : ℝ) * P * ρ_obs ^ k := by
    rw [show ∫ x, prodG₁ x ∂ν = ∫ ω, prodG₁ (π_k ω) ∂νHat from by
      rw [← hπk_map, integral_map hπk_m.aemeasurable (hπk_map ▸ (integrable_of_bounded hprodG₁_m
        fun x ↦ abs_prod_le_prod fun i ↦ hgN_le i _).aestronglyMeasurable)],
      ← integral_sub hprodF_int hprodG_int]
    exact abs_integral_le_of_bound (hprodF_int.sub hprodG_int) fun ω ↦
      abs_prod_sub_prod_le r (fun i ↦ F i (σ^[S i] ω)) (fun i ↦ g i (σ₁^[S i] (π_k ω))) N
        (pow_nonneg hρ_obs.1.le k) (fun i ↦ hFN_le i _) (fun i ↦ hgN_le i _)
        fun i ↦ by rw [← hπk_shift (S i) ω]; exact (hg_props i).2.1 _
  have herr_marg : |(∏ i : Fin r, ∫ ω, F i ω ∂νHat) - ∏ i : Fin r, ∫ x, g i x ∂ν| ≤
      (r : ℝ) * P * ρ_obs ^ k := by
    refine abs_prod_sub_prod_le r (fun i ↦ ∫ ω, F i ω ∂νHat) (fun i ↦ ∫ x, g i x ∂ν) N
      (pow_nonneg hρ_obs.1.le k)
      (fun i ↦ abs_integral_le_of_bound ((hF i).integrable hρ_obs.2 νHat) (hFN_le i))
      (fun i ↦ abs_integral_le_of_bound ((hg_props i).2.2.1.integrable H.rho_lt_one ν) (hgN_le i))
      fun i ↦ ?_
    have hgi_int : Integrable (fun ω ↦ g i (π_k ω)) νHat := integrable_of_bounded
      (((hg_props i).2.2.1.measurable H.rho_lt_one).comp hπk_m) fun ω ↦ hgN_le i (π_k ω)
    rw [← hπk_map, integral_map hπk_m.aemeasurable
      (hπk_map ▸ ((hg_props i).2.2.1.integrable H.rho_lt_one ν).aestronglyMeasurable),
      ← integral_sub ((hF i).integrable hρ_obs.2 νHat) hgi_int]
    exact abs_integral_le_of_bound (((hF i).integrable hρ_obs.2 νHat).sub hgi_int) (hg_props i).2.1
  have herr_mid : |∫ x, prodG₁ x ∂ν - ∏ i : Fin r, ∫ x, g i x ∂ν| ≤
      C₁ * (3 : ℝ) ^ r * A ^ k * P * θ₁ ^ m := by
    have hprod_gnorm : (∏ i : Fin r, oneSidedHolderNorm ρ₁ (g i)) ≤ (3 : ℝ) ^ r * A ^ k * P := by
      refine (fintype_prod_le_prod (fun i ↦ oneSidedHolderNorm_nonneg H.rho_pos (g i))
        fun i ↦ (hg_props i).2.2.2).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp only [A]; rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * k * r = 2 * r * k by ring]
    exact (hcorr₁ g (fun i ↦ (hg_props i).2.2.1) n m hn).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_gnorm hC₁.le) (pow_nonneg hθ₁0.le m)).trans_eq (by ring))
  have hβk_le : β ^ k ≤ β⁻¹ * θ ^ m := by
    have hθ_rem := hθL ▸ pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.mod_lt m hL_pos).le
    have hθm : θ ^ m = β ^ k * θ ^ (m % L) := by
      conv_lhs => rw [← Nat.div_add_mod m L]
      rw [pow_add, pow_mul, hθL]
    exact (by field_simp [hβ0.ne'] : β ^ k = β⁻¹ * (β ^ k * β)).trans_le (mul_le_mul_of_nonneg_left
      (hθm ▸ mul_le_mul_of_nonneg_left hθ_rem (pow_nonneg hβ0.le k)) (inv_nonneg.mpr hβ0.le))
  have hρk_le := (pow_le_pow_left₀ hρ_obs.1.le (le_max_left ρ_obs (1 / 2)) k).trans hβk_le
  have hAk_le : A ^ k * θ₁ ^ m ≤ β⁻¹ * θ ^ m := by
    have hθ₁m : θ₁ ^ m ≤ (θ₁ ^ L) ^ k := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hθ₁0.le hθ₁1.le (Nat.mul_div_le m L)
    refine ((mul_le_mul_of_nonneg_left hθ₁m (pow_nonneg hA_pos.le k)).trans ?_).trans
      ((pow_le_pow_left₀ (by norm_num) (le_max_right ρ_obs (1 / 2)) k).trans hβk_le)
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hA_pos.le (pow_nonneg hθ₁0.le L)) hAL k
  let X := ∫ ω, prodF ω ∂νHat; let Y := ∫ x, prodG₁ x ∂ν
  let Z := ∏ i : Fin r, ∫ x, g i x ∂ν; let W := ∏ i : Fin r, ∫ ω, F i ω ∂νHat
  have htri : |X - W| ≤ |X - Y| + |Y - Z| + |W - Z| := by
    rw [show X - W = (X - Y) + (Y - Z) + (Z - W) by ring]
    linarith [abs_add_le ((X - Y) + (Y - Z)) (Z - W), abs_add_le (X - Y) (Y - Z), abs_sub_comm Z W]
  calc |X - W| ≤ (r : ℝ) * P * ρ_obs ^ k + C₁ * (3 : ℝ) ^ r * A ^ k * P * θ₁ ^ m +
          (r : ℝ) * P * ρ_obs ^ k := htri.trans (add_le_add (add_le_add herr_joint herr_mid)
            herr_marg)
    _ ≤ 2 * (r : ℝ) * P * (β⁻¹ * θ ^ m) + C₁ * (3 : ℝ) ^ r * P * (β⁻¹ * θ ^ m) := by
        rw [show (r : ℝ) * P * ρ_obs ^ k + C₁ * (3 : ℝ) ^ r * A ^ k * P * θ₁ ^ m +
          (r : ℝ) * P * ρ_obs ^ k = 2 * (r : ℝ) * P * ρ_obs ^ k +
            C₁ * (3 : ℝ) ^ r * P * (A ^ k * θ₁ ^ m) by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left hρk_le (by positivity))
          (mul_le_mul_of_nonneg_left hAk_le (by positivity))
    _ = C * P * θ ^ m := by dsimp only [C]; ring
end IsRuelleGibbsEquilibrium
end GibbsTwoSidedCorrelation
/-- **Two-Sided Multiple Exponential Correlation Decay for Primitive Shifts of Finite Type**:
every two-sided equilibrium state `νHat` of a two-sided `ρ_pot`-Hölder potential `ψHat` over a
primitive shift of finite type satisfies `HasSymbolicMultipleCorrelationDecay T νHat ρ_obs r`. -/
theorem exists_twoSided_multiple_correlation_decay
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) {ρ_pot : ℝ} (hρ0 : 0 < ρ_pot)
    (hρ1 : ρ_pot < 1) {ψHat : TwoSidedMarkovSpace T → ℝ} (hψ : IsTwoSidedHolder ρ_pot ψHat)
    {νHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure νHat]
    (hνHat : MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat)
    (hfe : measureFreeEnergy ⇑(twoSidedMarkovShift T) ψHat νHat =
      sftTopologicalPressure T (sinaiOneSided hprim.isIrreducible ψHat))
    {ρ_obs : ℝ} (hρ_obs : ρ_obs ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) :
    HasSymbolicMultipleCorrelationDecay T νHat ρ_obs r := by
  have hsq1 : Real.sqrt ρ_pot < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0.le hρ1
  obtain ⟨_, _, _, _, νHat', hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim
    (Real.sqrt_pos.mpr hρ0) hsq1 (isOneSidedHolder_sinaiOneSided hprim.isIrreducible hρ1 hψ)
  have := hRG.isProbabilityMeasure_nuHat; have := isProbabilityMeasure_map_twoSidedToOneSided νHat
  rw [measureFreeEnergy_twoSided_eq_oneSided_sinai hprim.isIrreducible hρ1 hψ hνHat] at hfe
  exact (eq_of_map_twoSidedToOneSided_eq hνHat hRG.measurePreserving_nuHat
    ((hRG.eq_of_measureFreeEnergy_eq_sftTopologicalPressure
      (measurePreserving_map_twoSidedToOneSided hνHat) hfe).trans
        hRG.map_twoSidedToOneSided_nuHat.symm)) ▸
    hRG.hasSymbolicMultipleCorrelationDecay hprim.isIrreducible hρ_obs r
end TwoSidedMultipleCorrelation
/-! ### Base Cases (under standard Lean axioms) and Primitivity-Sharpness Counterexample -/
section WitnessesAndSharpness
private lemma fin_two_eq (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-- **Positive witness (under standard Lean axioms)**: the binary Bernoulli measure
  `bernoulliTwoSidedFinTwo` on
`FullRel (Fin 2)` satisfies $3$-fold exponential correlation decay at Hölder rate `1 / 2`. -/
theorem hasSymbolicMultipleCorrelationDecay_bernoulliTwoSidedFinTwo :
    HasSymbolicMultipleCorrelationDecay (FullRel (Fin 2)) bernoulliTwoSidedFinTwo (1 / 2) 3 :=
  (isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num) (by norm_num)
    ).hasSymbolicMultipleCorrelationDecay isPrimitive_transitionMatrix_fullRel.isIrreducible
      ⟨by norm_num, by norm_num⟩ 3

/-- The real transition matrix of the period-$2$ swap relation `Dynamics.SwapRel` is irreducible. -/
theorem isIrreducible_transitionMatrix_swapRel :
    (Matrix.transitionMatrix ℝ SwapRel).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ SwapRel)]
  have hM : Matrix.transitionMatrix ℝ SwapRel = Matrix.of fun a b : Fin 2 ↦
    if a ≠ b then (1 : ℝ) else 0 := by classical ext a b; simp [Matrix.transitionMatrix_apply]
  intro i j; by_cases hij : i = j
  · subst hij; refine ⟨2, zero_lt_two, ?_⟩
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two, hM]; fin_cases i <;> norm_num
  · exact ⟨1, zero_lt_one, by rw [pow_one, Matrix.transitionMatrix_pos_iff]; exact hij⟩

/-- Alternating bilateral sequence `k ↦ 0` on even `k` and `1` on odd `k` in `SwapRel`. -/
def swapAltZeroOne : TwoSidedMarkovSpace SwapRel :=
  ⟨fun k ↦ if Even k then 0 else 1, fun k ↦ by by_cases hk : Even k <;> simp [hk]⟩

lemma swapAltZeroOne_def :
    swapAltZeroOne = ⟨fun k ↦ if Even k then 0 else 1, swapAltZeroOne.2⟩ := rfl

@[simp, grind =] lemma swapAltZeroOne_val_apply (k : ℤ) :
    swapAltZeroOne.1 k = if Even k then 0 else 1 := rfl

/-- Alternating bilateral sequence `k ↦ 1` on even `k` and `0` on odd `k` in `SwapRel`. -/
def swapAltOneZero : TwoSidedMarkovSpace SwapRel :=
  ⟨fun k ↦ if Even k then 1 else 0, fun k ↦ by by_cases hk : Even k <;> simp [hk]⟩

lemma swapAltOneZero_def :
    swapAltOneZero = ⟨fun k ↦ if Even k then 1 else 0, swapAltOneZero.2⟩ := rfl

@[simp, grind =] lemma swapAltOneZero_val_apply (k : ℤ) :
    swapAltOneZero.1 k = if Even k then 1 else 0 := rfl

/-- `twoSidedMarkovShift SwapRel` maps `swapAltZeroOne` to `swapAltOneZero`. -/
@[simp] theorem twoSidedMarkovShift_swapAltZeroOne :
    twoSidedMarkovShift SwapRel swapAltZeroOne = swapAltOneZero := Subtype.ext (funext fun k ↦ by
  rw [twoSidedMarkovShift_coe_apply, swapAltZeroOne_val_apply, swapAltOneZero_val_apply]
  by_cases hk : Even k <;> simp [hk])

/-- `twoSidedMarkovShift SwapRel` maps `swapAltOneZero` to `swapAltZeroOne`. -/
@[simp] theorem twoSidedMarkovShift_swapAltOneZero :
    twoSidedMarkovShift SwapRel swapAltOneZero = swapAltZeroOne := Subtype.ext (funext fun k ↦ by
  rw [twoSidedMarkovShift_coe_apply, swapAltOneZero_val_apply, swapAltZeroOne_val_apply]
  by_cases hk : Even k <;> simp [hk])

/-- Equidistributed invariant probability measure `(1/2) δ_{ω₀₁} + (1/2) δ_{ω₁₀}` on `SwapRel`. -/
noncomputable def swapMarkovMeasure : Measure (TwoSidedMarkovSpace SwapRel) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac swapAltZeroOne + (1 / 2 : ℝ≥0∞) • Measure.dirac swapAltOneZero

lemma swapMarkovMeasure_def : swapMarkovMeasure = (1 / 2 : ℝ≥0∞) • Measure.dirac swapAltZeroOne +
    (1 / 2 : ℝ≥0∞) • Measure.dirac swapAltOneZero := rfl

/-- `Dynamics.swapMarkovMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSwapMarkovMeasure : IsProbabilityMeasure swapMarkovMeasure :=
  ⟨by simp [swapMarkovMeasure_def, one_div, ENNReal.inv_two_add_inv_two]⟩

/-- `Dynamics.swapMarkovMeasure` is preserved by `twoSidedMarkovShift SwapRel`. -/
theorem measurePreserving_swapMarkovMeasure :
    MeasurePreserving ⇑(twoSidedMarkovShift SwapRel) swapMarkovMeasure swapMarkovMeasure := by
  have hm := measurable_twoSidedMarkovShift SwapRel; refine ⟨hm, ?_⟩
  rw [swapMarkovMeasure_def, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm, twoSidedMarkovShift_swapAltZeroOne,
    twoSidedMarkovShift_swapAltOneZero, add_comm] <;> exact hm.aemeasurable

private lemma integral_swapMarkovMeasure {f : TwoSidedMarkovSpace SwapRel → ℝ} (hf : Measurable f) :
    ∫ ω, f ω ∂swapMarkovMeasure =
      (1 / 2 : ℝ) * f swapAltZeroOne + (1 / 2 : ℝ) * f swapAltOneZero := by
  have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h0 := (integrable_dirac (by simp : ‖f swapAltZeroOne‖ₑ < ⊤)).smul_measure hne
  have h1 := (integrable_dirac (by simp : ‖f swapAltOneZero‖ₑ < ⊤)).smul_measure hne
  rw [swapMarkovMeasure_def, integral_add_measure h0 h1, integral_smul_measure,
    integral_smul_measure, integral_dirac' f swapAltZeroOne hf.stronglyMeasurable,
    integral_dirac' f swapAltOneZero hf.stronglyMeasurable]; simp [one_div]

private lemma sum_branchWeight_swapRel_one (x : OneSidedMarkovSpace SwapRel) :
    ∑ a : Fin 2, branchWeight SwapRel (fun _ ↦ 1) a x = 1 := by
  rw [Fin.sum_univ_two]; rcases fin_two_eq (x.1 0) with h0 | h1
  · simp [branchWeight_of_notMem (by simp [h0] : x ∉ oneSidedBranchDomain SwapRel 0),
      branchWeight_of_mem (by simp [h0] : x ∈ oneSidedBranchDomain SwapRel 1)]
  · simp [branchWeight_of_mem (by simp [h1] : x ∈ oneSidedBranchDomain SwapRel 0),
      branchWeight_of_notMem (by simp [h1] : x ∉ oneSidedBranchDomain SwapRel 1)]

/-- `Dynamics.swapMarkovMeasure` attains the zero-potential symbolic topological pressure `0`. -/
theorem measureFreeEnergy_swapMarkovMeasure_zero :
    measureFreeEnergy ⇑(twoSidedMarkovShift SwapRel) 0 swapMarkovMeasure =
      sftTopologicalPressure SwapRel (sinaiOneSided isIrreducible_transitionMatrix_swapRel 0) := by
  have h1 (k : ℕ) (x : OneSidedMarkovSpace SwapRel) :
      (sftTransferOp SwapRel 0)^[k] (fun _ ↦ 1) x = 1 := by
    induction k generalizing x with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', sftTransferOp_apply, sftBranchTransferOp_def]
                   simpa [ih] using sum_branchWeight_swapRel_one x
  have hZ (n : ℕ) : sftPartitionSum SwapRel 0 n = 1 := by
    let x₀ := twoSidedToOneSided SwapRel swapAltZeroOne
    rw [sftPartitionSum_def, show (Set.range fun x : OneSidedMarkovSpace SwapRel ↦
      (sftTransferOp SwapRel 0)^[n] (fun _ ↦ 1) x) = {1} from Set.ext fun r ↦
        ⟨fun ⟨x, hx⟩ ↦ hx ▸ h1 n x, fun hr ↦ ⟨x₀, hr.symm ▸ h1 n x₀⟩⟩, csSup_singleton]
  have hP0 : sftTopologicalPressure SwapRel 0 = 0 :=
    sftTopologicalPressure_eq_of_tendsto (by simp [hZ])
  have := isProbabilityMeasure_map_twoSidedToOneSided swapMarkovMeasure
  have hle0 := measureFreeEnergy_log_nonpos
    (measurePreserving_map_twoSidedToOneSided measurePreserving_swapMarkovMeasure) measurable_const
    (fun _ ↦ zero_lt_one) (by simp) (.of_forall sum_branchWeight_swapRel_one)
  rw [show (fun _ : OneSidedMarkovSpace SwapRel ↦ Real.log 1) = 0 by ext; simp] at hle0
  rw [show sinaiOneSided isIrreducible_transitionMatrix_swapRel 0 = 0 from
      funext (sinaiOneSided_zero isIrreducible_transitionMatrix_swapRel),
    hP0, measureFreeEnergy_twoSided_eq_oneSided_sinai isIrreducible_transitionMatrix_swapRel
      (ρ := 1 / 2) (by norm_num) (isTwoSidedHolder_zero (by norm_num))
      measurePreserving_swapMarkovMeasure,
    show sinaiOneSided isIrreducible_transitionMatrix_swapRel 0 = 0 from
      funext (sinaiOneSided_zero isIrreducible_transitionMatrix_swapRel)]
  refine le_antisymm hle0 ?_; rw [measureFreeEnergy_zero]; exact ENNReal.toReal_nonneg

/-- **Primitivity-Sharpness Counterexample**: although `SwapRel` is irreducible and
`swapMarkovMeasure` is a shift-invariant equilibrium probability measure, pairwise (`r = 2`)
exponential correlation decay at Hölder rate `1 / 2` fails on `SwapRel`. -/
theorem not_hasSymbolicMultipleCorrelationDecay_swapRel :
    ¬ HasSymbolicMultipleCorrelationDecay SwapRel swapMarkovMeasure (1 / 2) 2 := by
  intro hdec; obtain ⟨C, _, θ, ⟨hθ0, hθ1⟩, hcorr⟩ := hasSymbolicMultipleCorrelationDecay_iff.mp hdec
  let F₀ : TwoSidedMarkovSpace SwapRel → ℝ := fun ω ↦ if ω.1 0 = 0 then 1 else -1
  have hF₀_bdd (ω) : |F₀ ω| ≤ 1 := by dsimp only [F₀]; split_ifs <;> norm_num
  have hF₀_hol : IsTwoSidedHolder (1 / 2) F₀ := by
    refine ⟨by norm_num, ⟨1, fun _ ⟨ω, hr⟩ ↦ hr ▸ hF₀_bdd ω⟩, ⟨2, ?_⟩⟩
    rintro _ ⟨n, rfl⟩; dsimp only; rcases n with _ | k
    · rw [pow_zero, div_one, twoSidedVar_def]; exact Real.sSup_le (fun _ ⟨ω₁, ω₂, _, hr⟩ ↦
        hr ▸ (abs_sub _ _).trans (by linarith [hF₀_bdd ω₁, hF₀_bdd ω₂])) zero_le_two
    · have h0 : twoSidedVar (k + 1) F₀ = 0 := le_antisymm (by
        rw [twoSidedVar_def]; exact Real.sSup_le (fun _ ⟨ω₁, ω₂, hω, hr⟩ ↦ by
          have h00 := hω 0 (by rw [abs_zero]; exact Nat.cast_nonneg _); simp [hr, F₀, h00]) le_rfl)
        (twoSidedVar_nonneg (k + 1) F₀)
      rw [h0, zero_div]; exact zero_le_two
  have hF₀_m : Measurable F₀ := hF₀_hol.measurable (by norm_num)
  have hint_F₀ : ∫ ω, F₀ ω ∂swapMarkovMeasure = 0 := by
    rw [integral_swapMarkovMeasure hF₀_m]; simp [F₀]
  let σ := ⇑(twoSidedMarkovShift SwapRel)
  have hσ_even (m : ℕ) :
      σ^[2 * m] swapAltZeroOne = swapAltZeroOne ∧ σ^[2 * m] swapAltOneZero = swapAltOneZero := by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_succ_apply', Function.iterate_one, Function.iterate_succ_apply',
      Function.iterate_one]; simp [σ, ih.1, ih.2]
  let M : ℝ := C * (∏ _i : Fin 2, twoSidedHolderNorm (1 / 2) F₀)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp (by
    simpa using tendsto_const_nhds (x := M).mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le
      hθ1).comp (tendsto_id.const_mul_atTop' zero_lt_two)) :
    Tendsto (fun m : ℕ ↦ M * θ ^ (2 * m)) atTop (𝓝 0))).2 1 zero_lt_one)
  have hle := hcorr (fun _ ↦ F₀) (fun _ ↦ hF₀_hol) (fun _ ↦ 2 * m) (2 * m) (fun _ ↦ le_rfl)
  let G (ω : TwoSidedMarkovSpace SwapRel) : ℝ := F₀ ω * F₀ (σ^[2 * m] ω)
  have hG_m : Measurable G :=
    hF₀_m.mul (hF₀_m.comp ((measurable_twoSidedMarkovShift SwapRel).iterate (2 * m)))
  have hprod_G : (fun ω ↦ ∏ i : Fin 2, F₀ (σ^[
      ∑ j : Fin 1, if (j : ℕ) < (i : ℕ) then 2 * m else 0] ω)) = G :=
    funext fun ω ↦ by rw [Fin.prod_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]; simp [G, σ]
  have hint_G : ∫ ω, G ω ∂swapMarkovMeasure = 1 := by
    rw [integral_swapMarkovMeasure hG_m]; simp [G, F₀, (hσ_even m).1, (hσ_even m).2]; norm_num
  rw [hprod_G, hint_G, Fin.prod_univ_two, hint_F₀, mul_zero, sub_zero, abs_one] at hle
  have hlt : C * (∏ _i : Fin 2, twoSidedHolderNorm (1 / 2) F₀) * θ ^ (2 * m) < 1 := hm m le_rfl
  linarith
end WitnessesAndSharpness
end Dynamics
