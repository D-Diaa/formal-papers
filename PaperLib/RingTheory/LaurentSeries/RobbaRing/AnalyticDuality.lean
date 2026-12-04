module

public import PaperLib.RingTheory.LaurentSeries.RobbaRing.Topology
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Topological and Analytic Residue Duality on the Robba Ring

Continuous `StrongDual K` linear equivalences induced by the untwisted coefficient pairing
`laurentCoeffPairing` and the analytic residue pairing `resPairing` between
`openDiscZeroConstSubmodule K`, `negPartSubmodule K`, and `zeroConstSubmodule K` over a complete
ultrametric nontrivially normed field `K` satisfying `HasPolyInvNatGrowth K`, together with
concrete `ℚ_[p]` witnesses.

## Main declarations

- `LaurentSeries.RobbaRing.summable_norm_laurentCoeffPairing`,
  `LaurentSeries.RobbaRing.laurentCoeffPairing`,
  `LaurentSeries.RobbaRing.norm_laurentCoeffPairing_le`,
  `LaurentSeries.RobbaRing.negPartEquivStrongDualOpenDiscZeroConstUntwisted`,
  `LaurentSeries.RobbaRing.openDiscZeroConstEquivStrongDualNegPartUntwisted`.
- `LaurentSeries.RobbaRing.resPairing_ofOnOpenDisc_negPart_eq_laurentCoeffPairing`,
  `LaurentSeries.RobbaRing.continuous_negPart_weight_map`,
  `LaurentSeries.RobbaRing.logDerivNegPartContinuousEquiv`,
  `LaurentSeries.RobbaRing.negPartEquivStrongDualOpenDiscZeroConst`,
  `LaurentSeries.RobbaRing.openDiscZeroConstEquivStrongDualNegPart`,
  `LaurentSeries.RobbaRing.zeroConstEquivStrongDual`,
  `LaurentSeries.RobbaRing.resPairing_strongDual_padic_witness`,
  `LaurentSeries.RobbaRing.negPartEquivStrongDual_padic_witness`.
-/

@[expose] public section

open Filter Topology

namespace LaurentSeries

namespace RobbaRing

private lemma norm_sum_le_of_ultra {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {ι : Type*} (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_natCast_le_real {K : Type*} [NormedField K] (n : ℕ) :
    ‖(n : K)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast; exact (norm_add_le _ _).trans (by simpa using add_le_add_left ih 1)

/-! ### Untwisted Laurent coefficient pairing and continuous `StrongDual K` equivalences -/

section UntwistedDuality

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private lemma laurentCoeff_term_le (m : ℕ) (f : openDiscZeroConstSubmodule K)
    (g₀ : NegPartStep K m) (n : ℕ) :
    ‖PowerSeries.coeff (n + 1) (f.1 : PowerSeries K) *
        g₀.toNegPart.1.coeff (-((n + 1 : ℕ) : ℤ))‖ ≤
      (openDiscGaussSeminorm K (m + 1) f * ‖g₀‖) *
        (stepRadius m / stepRadius (m + 1)) ^ (n + 1) := by
  have hrm := stepRadius_pos m; have hrm1 := stepRadius_pos (m + 1)
  have hpow : (stepRadius (m + 1)) ^ (n + 1) * (stepRadius m) ^ (-((n + 1 : ℕ) : ℤ)) *
      (stepRadius m / stepRadius (m + 1)) ^ (n + 1) = 1 := by
    rw [zpow_neg, zpow_natCast, div_pow]; field_simp
  calc ‖PowerSeries.coeff (n + 1) (f.1 : PowerSeries K) *
          g₀.toNegPart.1.coeff (-((n + 1 : ℕ) : ℤ))‖
      = (‖PowerSeries.coeff (n + 1) (f.1 : PowerSeries K)‖ * (stepRadius (m + 1)) ^ (n + 1)) *
          (‖g₀.toNegPart.1.coeff (-((n + 1 : ℕ) : ℤ))‖ * (stepRadius m) ^ (-((n + 1 : ℕ) : ℤ))) *
          (stepRadius m / stepRadius (m + 1)) ^ (n + 1) := by
        rw [norm_mul]; calc _ = _ * 1 := (mul_one _).symm
          _ = _ * ((stepRadius (m + 1)) ^ (n + 1) * (stepRadius m) ^ (-((n + 1 : ℕ) : ℤ)) *
                (stepRadius m / stepRadius (m + 1)) ^ (n + 1)) := by rw [hpow]
          _ = _ := by ring
    _ ≤ _ := by
        gcongr
        · exact le_openDiscGaussSeminorm (m + 1) f (n + 1)
        · exact NegPartStep.le_norm m g₀ n

omit [IsUltrametricDist K] in
/-- Absolute summability of the untwisted coefficient pairing `∑_{n ≥ 1} a_n c_{-n}`. -/
theorem summable_norm_laurentCoeffPairing (f : openDiscZeroConstSubmodule K)
    (g : negPartSubmodule K) :
    Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff (n + 1) (f.1 : PowerSeries K) * g.1.coeff (-((n + 1 : ℕ) : ℤ))‖) := by
  obtain ⟨m, g₀, rfl⟩ := NegPartStep.exists_step_mem g
  have hrm := stepRadius_pos m; have hrm1 := stepRadius_pos (m + 1)
  exact (((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hrm1).mpr (stepRadius_strictMono (Nat.lt_succ_self m)))).comp_injective
      (add_left_injective 1)).mul_left (openDiscGaussSeminorm K (m + 1) f * ‖g₀‖)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (laurentCoeff_term_le m f g₀)

/-- Given `ψ : StrongDual K (openDiscZeroConstSubmodule K)`, its evaluations on `T^{n+1}` define
an element of `negPartSubmodule K`. -/
noncomputable def strongDualOpenDiscToNegPartUntwisted
    (ψ : StrongDual K (openDiscZeroConstSubmodule K)) : negPartSubmodule K :=
  ⟨⟨fun k : ℤ ↦ if k < 0 then ψ (openDiscMonomial ((-k).toNat - 1)) else 0, by
    obtain ⟨m, C, _, hbound⟩ := exists_bound_of_continuous_openDiscZeroConst ψ
    refine isRobba_iff.mpr ⟨stepRadius m, (stepRadius_pos m).le, stepRadius_lt_one m,
      isOnAnnulus_negPart_of_bdd (stepRadius_pos m) (fun n ↦ by simp) (C := C) fun n ↦ ?_⟩
    have hneg : -((n + 1 : ℕ) : ℤ) < 0 := by omega
    have htoNat : (-(-((n + 1 : ℕ) : ℤ))).toNat - 1 = n := by omega
    simp only [hneg, ↓reduceIte, htoNat]
    have h1 : ‖ψ (openDiscMonomial n)‖ ≤ C * (stepRadius m) ^ (n + 1) := by
      simpa [openDiscGaussSeminorm_openDiscMonomial] using hbound (openDiscMonomial n)
    have hrm := stepRadius_pos m
    calc ‖ψ (openDiscMonomial n)‖ * (stepRadius m) ^ (-((n + 1 : ℕ) : ℤ))
        ≤ (C * (stepRadius m) ^ (n + 1)) * (stepRadius m) ^ (-((n + 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C := by rw [zpow_neg, zpow_natCast, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hrm.ne'), mul_one]⟩, fun n ↦ by simp⟩

omit [IsUltrametricDist K] in
theorem strongDualOpenDiscToNegPartUntwisted_coeff_neg
    (ψ : StrongDual K (openDiscZeroConstSubmodule K)) (n : ℕ) :
    (strongDualOpenDiscToNegPartUntwisted ψ).1.coeff (-((n + 1 : ℕ) : ℤ)) =
      ψ (openDiscMonomial n) := by
  have hneg : -((n + 1 : ℕ) : ℤ) < 0 := by omega
  have htoNat : (-(-((n + 1 : ℕ) : ℤ))).toNat - 1 = n := by omega
  change (if -((n + 1 : ℕ) : ℤ) < 0 then ψ (openDiscMonomial ((-(-((n + 1 : ℕ) : ℤ))).toNat - 1))
    else 0) = _
  simp only [hneg, ↓reduceIte, htoNat]

/-- Given `φ : StrongDual K (negPartSubmodule K)`, its evaluations on `T^{-(n+1)}` define a
power series in `openDiscZeroConstSubmodule K`. -/
noncomputable def strongDualNegPartToOpenDiscUntwisted
    (φ : StrongDual K (negPartSubmodule K)) : openDiscZeroConstSubmodule K :=
  ⟨⟨PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else φ (negPartMonomial (n - 1)),
      PowerSeries.OnOpenDisc.mem_subring.mpr <|
        onOpenDisc_of_forall_stepRadius_bound _ fun m ↦ by
          obtain ⟨C, hC, hbound⟩ :=
            (continuous_linearMap_negPart_iff_step_bound φ.toLinearMap).mp φ.continuous m
          refine ⟨C, fun n ↦ ?_⟩
          by_cases hn : n = 0
          · subst hn; simp [hC]
          · simp only [hn, ↓reduceIte]
            have h1 := hbound (NegPartStep.monomial m (n - 1))
            rw [NegPartStep.norm_monomial, incl_monomial] at h1
            have hn1 : n - 1 + 1 = n := by omega
            have hrm := stepRadius_pos m
            calc ‖φ (negPartMonomial (n - 1))‖ * (stepRadius m) ^ n
                ≤ (C * (stepRadius m) ^ (-((n - 1 + 1 : ℕ) : ℤ))) * (stepRadius m) ^ n :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = C := by rw [hn1, zpow_neg, zpow_natCast, mul_assoc,
                    inv_mul_cancel₀ (pow_ne_zero n hrm.ne'), mul_one]⟩,
    by rw [mem_openDiscZeroConstSubmodule, ← PowerSeries.coeff_zero_eq_constantCoeff]; simp⟩

@[simp] theorem coeff_strongDualNegPartToOpenDiscUntwisted
    (φ : StrongDual K (negPartSubmodule K)) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((strongDualNegPartToOpenDiscUntwisted φ).1 : PowerSeries K) =
      φ (negPartMonomial n) := by
  simp [strongDualNegPartToOpenDiscUntwisted]

variable [CompleteSpace K]

omit [IsUltrametricDist K] in
theorem summable_laurentCoeffPairing (f : openDiscZeroConstSubmodule K) (g : negPartSubmodule K) :
    Summable (fun n : ℕ ↦
      PowerSeries.coeff (n + 1) (f.1 : PowerSeries K) * g.1.coeff (-((n + 1 : ℕ) : ℤ))) :=
  (summable_norm_laurentCoeffPairing f g).of_norm

omit [IsUltrametricDist K] in
/-- The untwisted bilinear coefficient pairing
`laurentCoeffPairing f g = ∑' n : ℕ, (coeff (n + 1) f) * (g.coeff (-(n + 1)))`. -/
noncomputable def laurentCoeffPairing :
    openDiscZeroConstSubmodule K →ₗ[K] negPartSubmodule K →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun f g ↦ ∑' n : ℕ,
      PowerSeries.coeff (n + 1) (f.1 : PowerSeries K) * g.1.coeff (-((n + 1 : ℕ) : ℤ)))
    (fun f₁ f₂ g ↦ by
      rw [← (summable_laurentCoeffPairing f₁ g).tsum_add (summable_laurentCoeffPairing f₂ g)]
      refine tsum_congr fun n ↦ ?_
      change PowerSeries.coeff (n + 1) (f₁.1.1 + f₂.1.1) * _ = _; rw [map_add, add_mul])
    (fun c f g ↦ by
      rw [smul_eq_mul, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      rw [Submodule.coe_smul, TauCeti.PowerSeries.OnOpenDisc.coe_smul_self,
        map_smul, smul_eq_mul, mul_assoc])
    (fun f g₁ g₂ ↦ by
      rw [← (summable_laurentCoeffPairing f g₁).tsum_add (summable_laurentCoeffPairing f g₂)]
      refine tsum_congr fun n ↦ ?_
      change _ * (g₁.1.coeff _ + g₂.1.coeff _) = _; rw [mul_add])
    (fun c f g ↦ by
      rw [smul_eq_mul, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      change _ * (c * g.1.coeff _) = _; ring)

omit [IsUltrametricDist K] in
theorem laurentCoeffPairing_apply (f : openDiscZeroConstSubmodule K)
    (g : negPartSubmodule K) :
    laurentCoeffPairing f g =
      ∑' n : ℕ, PowerSeries.coeff (n + 1) (f.1 : PowerSeries K) * g.1.coeff (-((n + 1 : ℕ) : ℤ)) :=
  rfl

omit [IsUltrametricDist K] in
@[simp] theorem laurentCoeffPairing_openDiscMonomial (n : ℕ) (g : negPartSubmodule K) :
    laurentCoeffPairing (openDiscMonomial n) g = g.1.coeff (-((n + 1 : ℕ) : ℤ)) := by
  rw [laurentCoeffPairing_apply, tsum_eq_single n]
  · simp [coeff_openDiscMonomial]
  · intro k hk; simp [coeff_openDiscMonomial, hk]

omit [IsUltrametricDist K] in
@[simp] theorem laurentCoeffPairing_negPartMonomial (f : openDiscZeroConstSubmodule K) (n : ℕ) :
    laurentCoeffPairing f (negPartMonomial n) =
      PowerSeries.coeff (n + 1) (f.1 : PowerSeries K) := by
  rw [laurentCoeffPairing_apply, tsum_eq_single n]
  · simp [negPartMonomial_coeff]
  · intro k hk; have hne : -((k + 1 : ℕ) : ℤ) ≠ -((n + 1 : ℕ) : ℤ) := by omega
    rw [negPartMonomial_coeff, ite_eq_right (fun h ↦ absurd h hne), mul_zero]

/-- Norm bound for `laurentCoeffPairing f (NegPartStep.incl m g₀)`. -/
theorem norm_laurentCoeffPairing_le (m : ℕ) (f : openDiscZeroConstSubmodule K)
    (g₀ : NegPartStep K m) :
    ‖laurentCoeffPairing f (NegPartStep.incl m g₀)‖ ≤
      openDiscGaussSeminorm K (m + 1) f * ‖g₀‖ := by
  have hrm := stepRadius_pos m; have hrm1 := stepRadius_pos (m + 1)
  have hq_le : stepRadius m / stepRadius (m + 1) ≤ 1 :=
    (div_le_one hrm1).mpr (stepRadius_strictMono (Nat.lt_succ_self m)).le
  have hB : 0 ≤ openDiscGaussSeminorm K (m + 1) f * ‖g₀‖ :=
    mul_nonneg (apply_nonneg _ _) (norm_nonneg g₀)
  refine IsClosed.mem_of_tendsto (isClosed_le continuous_norm continuous_const)
    (summable_laurentCoeffPairing f (NegPartStep.incl m g₀)).hasSum ?_
  filter_upwards with s
  refine norm_sum_le_of_ultra s _ hB fun n _ ↦
    (laurentCoeff_term_le m f g₀ n).trans <|
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hq_le) hB).trans_eq (mul_one _)

/-- Each `g ∈ negPartSubmodule K` defines a continuous linear functional on
`openDiscZeroConstSubmodule K` via `laurentCoeffPairing · g`. -/
noncomputable def negPartToStrongDualOpenDiscUntwisted :
    negPartSubmodule K →ₗ[K] StrongDual K (openDiscZeroConstSubmodule K) where
  toFun g :=
    { toLinearMap := laurentCoeffPairing.flip g
      cont := by
        obtain ⟨m, g₀, rfl⟩ := NegPartStep.exists_step_mem g
        refine WithSeminorms.continuous_normedSpace_rng K withSeminorms_openDiscZeroConst _
          ⟨{m + 1}, ‖g₀‖₊, fun f ↦ ?_⟩
        change ‖laurentCoeffPairing f (NegPartStep.incl m g₀)‖ ≤
          (‖g₀‖₊ : ℝ) * (({m + 1} : Finset ℕ).sup (openDiscGaussSeminorm K)) f
        rw [Finset.sup_singleton, coe_nnNorm, mul_comm]
        exact norm_laurentCoeffPairing_le m f g₀ }
  map_add' g₁ g₂ := ContinuousLinearMap.ext fun f ↦ map_add (laurentCoeffPairing f) g₁ g₂
  map_smul' c g := ContinuousLinearMap.ext fun f ↦ map_smul (laurentCoeffPairing f) c g

@[simp] theorem negPartToStrongDualOpenDiscUntwisted_apply (g : negPartSubmodule K)
    (f : openDiscZeroConstSubmodule K) :
    negPartToStrongDualOpenDiscUntwisted g f = laurentCoeffPairing f g := rfl

/-- **Untwisted analytic duality (direction 1)**: `negPartSubmodule K` is canonically linearly
equivalent to `StrongDual K (openDiscZeroConstSubmodule K)` via `laurentCoeffPairing`. -/
noncomputable def negPartEquivStrongDualOpenDiscZeroConstUntwisted :
    negPartSubmodule K ≃ₗ[K] StrongDual K (openDiscZeroConstSubmodule K) :=
  LinearEquiv.ofBijective negPartToStrongDualOpenDiscUntwisted
    ⟨fun g₁ g₂ h ↦ by
      apply Subtype.ext; ext k
      by_cases hk : 0 ≤ k
      · have h1 := (mem_negPartSubmodule.mp g₁.2) k.toNat
        have h2 := (mem_negPartSubmodule.mp g₂.2) k.toNat
        rw [Int.toNat_of_nonneg hk] at h1 h2; rw [h1, h2]
      · let n : ℕ := (-k).toNat - 1; have hkn : -((n + 1 : ℕ) : ℤ) = k := by omega
        have hev := congrArg (fun φ : StrongDual K (openDiscZeroConstSubmodule K) ↦
          φ (openDiscMonomial n)) h
        rw [negPartToStrongDualOpenDiscUntwisted_apply, negPartToStrongDualOpenDiscUntwisted_apply,
          laurentCoeffPairing_openDiscMonomial, laurentCoeffPairing_openDiscMonomial, hkn] at hev
        exact hev,
     fun ψ ↦ by
      refine ⟨strongDualOpenDiscToNegPartUntwisted ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
      have hlim₁ : Tendsto (fun N ↦ ψ (openDiscPartialSum f N)) atTop (𝓝 (ψ f)) :=
        (ψ.continuous.tendsto f).comp (tendsto_openDiscPartialSum f)
      have hlim₂ := (summable_laurentCoeffPairing f
        (strongDualOpenDiscToNegPartUntwisted ψ)).hasSum.tendsto_sum_nat
      have heq : (fun N ↦ ψ (openDiscPartialSum f N)) =
          fun N ↦ ∑ k ∈ Finset.range N, PowerSeries.coeff (k + 1) (f.1 : PowerSeries K) *
            (strongDualOpenDiscToNegPartUntwisted ψ).1.coeff (-((k + 1 : ℕ) : ℤ)) := by
        ext N; simp only [openDiscPartialSum_def, map_sum, map_smul, smul_eq_mul,
          strongDualOpenDiscToNegPartUntwisted_coeff_neg]
      rw [heq] at hlim₁; exact tendsto_nhds_unique hlim₂ hlim₁⟩

@[simp] theorem negPartEquivStrongDualOpenDiscZeroConstUntwisted_apply
    (g : negPartSubmodule K) (f : openDiscZeroConstSubmodule K) :
    negPartEquivStrongDualOpenDiscZeroConstUntwisted g f = laurentCoeffPairing f g := rfl

/-- Each `f ∈ openDiscZeroConstSubmodule K` defines a continuous linear functional on
`negPartSubmodule K` via `laurentCoeffPairing f ·`. -/
noncomputable def openDiscToStrongDualNegPartUntwisted :
    openDiscZeroConstSubmodule K →ₗ[K] StrongDual K (negPartSubmodule K) where
  toFun f :=
    { toLinearMap := laurentCoeffPairing f
      cont := (continuous_linearMap_negPart_iff_step_bound (laurentCoeffPairing f)).mpr fun m ↦
        ⟨openDiscGaussSeminorm K (m + 1) f, apply_nonneg _ _,
          fun g₀ ↦ norm_laurentCoeffPairing_le m f g₀⟩ }
  map_add' f₁ f₂ := ContinuousLinearMap.ext fun g ↦ by
    change laurentCoeffPairing (f₁ + f₂) g = laurentCoeffPairing f₁ g + laurentCoeffPairing f₂ g
    simp
  map_smul' c f := ContinuousLinearMap.ext fun g ↦ by
    change laurentCoeffPairing (c • f) g = c * laurentCoeffPairing f g; simp

@[simp] theorem openDiscToStrongDualNegPartUntwisted_apply (f : openDiscZeroConstSubmodule K)
    (g : negPartSubmodule K) :
    openDiscToStrongDualNegPartUntwisted f g = laurentCoeffPairing f g := rfl

/-- **Untwisted analytic duality (direction 2)**: `openDiscZeroConstSubmodule K` is canonically
linearly equivalent to `StrongDual K (negPartSubmodule K)` via `laurentCoeffPairing`. -/
noncomputable def openDiscZeroConstEquivStrongDualNegPartUntwisted :
    openDiscZeroConstSubmodule K ≃ₗ[K] StrongDual K (negPartSubmodule K) :=
  LinearEquiv.ofBijective openDiscToStrongDualNegPartUntwisted
    ⟨fun f₁ f₂ h ↦ by
      apply Subtype.ext; apply Subtype.ext; ext k
      by_cases hk : k = 0
      · subst hk
        have h1 : PowerSeries.coeff 0 (f₁.1 : PowerSeries K) = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          exact mem_openDiscZeroConstSubmodule.mp f₁.2
        have h2 : PowerSeries.coeff 0 (f₂.1 : PowerSeries K) = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]
          exact mem_openDiscZeroConstSubmodule.mp f₂.2
        rw [h1, h2]
      · have hev := congrArg (fun φ : StrongDual K (negPartSubmodule K) ↦
          φ (negPartMonomial (k - 1))) h
        have hk1 : k - 1 + 1 = k := by omega
        rw [openDiscToStrongDualNegPartUntwisted_apply, openDiscToStrongDualNegPartUntwisted_apply,
          laurentCoeffPairing_negPartMonomial, laurentCoeffPairing_negPartMonomial, hk1] at hev
        exact hev,
     fun φ ↦ by
      refine ⟨strongDualNegPartToOpenDiscUntwisted φ, ContinuousLinearMap.ext fun g ↦ ?_⟩
      obtain ⟨m, g₀, rfl⟩ := NegPartStep.exists_step_mem g
      have hcont : Continuous (φ.toLinearMap.comp (NegPartStep.incl (m + 1))) :=
        (continuous_linearMap_negPart_iff φ.toLinearMap).mp φ.continuous (m + 1)
      have hlim₁ : Tendsto (fun N ↦ φ (NegPartStep.incl (m + 1) (NegPartStep.partialSum m g₀ N)))
          atTop (𝓝 (φ (NegPartStep.incl m g₀))) :=
        (hcont.tendsto (NegPartStep.mapLe (Nat.le_succ m) g₀)).comp
          (NegPartStep.tendsto_partialSum m g₀)
      have hlim₂ := (summable_laurentCoeffPairing (strongDualNegPartToOpenDiscUntwisted φ)
        (NegPartStep.incl m g₀)).hasSum.tendsto_sum_nat
      have heq : (fun N ↦ φ (NegPartStep.incl (m + 1) (NegPartStep.partialSum m g₀ N))) =
          fun N ↦ ∑ k ∈ Finset.range N,
            PowerSeries.coeff (k + 1)
              ((strongDualNegPartToOpenDiscUntwisted φ).1 : PowerSeries K) *
              (NegPartStep.incl m g₀).1.coeff (-((k + 1 : ℕ) : ℤ)) := by
        ext N; rw [NegPartStep.partialSum_def, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, map_smul, incl_monomial, smul_eq_mul, mul_comm, NegPartStep.incl_apply,
          coeff_strongDualNegPartToOpenDiscUntwisted]
      rw [heq] at hlim₁; exact tendsto_nhds_unique hlim₂ hlim₁⟩

@[simp] theorem openDiscZeroConstEquivStrongDualNegPartUntwisted_apply
    (f : openDiscZeroConstSubmodule K) (g : negPartSubmodule K) :
    openDiscZeroConstEquivStrongDualNegPartUntwisted f g = laurentCoeffPairing f g := rfl

end UntwistedDuality

/-! ### Analytic Residue Duality (`resPairing` and `StrongDual K` equivalences) -/

section AnalyticResidueDuality

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [IsUltrametricDist K] in
/-- On `f ∈ openDiscZeroConstSubmodule K` and `g ∈ negPartSubmodule K`, the residue pairing
`resPairing (ofOnOpenDisc f) g` equals `laurentCoeffPairing f (logDeriv g)`. -/
theorem resPairing_ofOnOpenDisc_negPart_eq_laurentCoeffPairing
    (f : openDiscZeroConstSubmodule K) (g : negPartSubmodule K) :
    resPairing (ofOnOpenDisc f.1) g.1 =
      laurentCoeffPairing f ⟨logDeriv g.1, fun n ↦ by simp [(mem_negPartSubmodule.mp g.2) n]⟩ := by
  rw [resPairing_eq_tsum, laurentCoeffPairing_apply]
  have hinj : Function.Injective (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ)) := fun a b h ↦
    Nat.succ.inj (Int.ofNat.inj (neg_injective h))
  have htsum := hinj.tsum_eq (f := fun n : ℤ ↦
      (n : K) * (ofOnOpenDisc f.1).coeff (-n) * g.1.coeff n) <| by
    intro n hn
    by_cases hpos : 0 ≤ n
    · exfalso; have hg0 : g.1.coeff n = 0 := by
        have := (mem_negPartSubmodule.mp g.2) n.toNat; rwa [Int.toNat_of_nonneg hpos] at this
      exact hn (by simp [hg0])
    · refine ⟨(-n).toNat - 1, ?_⟩; change -((((-n).toNat - 1 + 1 : ℕ) : ℤ)) = n; omega
  rw [← htsum]; refine tsum_congr fun k ↦ ?_
  have hpos : (0 : ℤ) ≤ -(-((k + 1 : ℕ) : ℤ)) := by omega
  have htoNat : (-(-((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
  simp only [ofOnOpenDisc_coeff, hpos, ↓reduceIte, htoNat, logDeriv_coeff]; ring

omit [IsUltrametricDist K] in
/-- Continuity criterion for coefficientwise multipliers on `negPartSubmodule K`. -/
theorem continuous_negPart_weight_map {w : ℤ → K}
    (hmap : ∀ g : negPartSubmodule K, IsRobba K (fun n : ℤ ↦ w n * g.1.coeff n))
    (hw_lim : ∀ q : ℝ, 0 < q → q < 1 →
      Tendsto (fun n : ℕ ↦ ‖w (-((n + 1 : ℕ) : ℤ))‖ * q ^ (n + 1)) atTop (𝓝 0)) :
    let T : negPartSubmodule K →ₗ[K] negPartSubmodule K :=
      { toFun := fun g ↦ ⟨⟨fun n ↦ w n * g.1.coeff n, hmap g⟩,
          fun n ↦ by simp [(mem_negPartSubmodule.mp g.2) n]⟩
        map_add' := fun _ _ ↦ by apply Subtype.ext; ext n; simp [mul_add]
        map_smul' := fun _ _ ↦ by apply Subtype.ext; ext n; simp; ring }
    Continuous T := by
  intro T
  apply WithSeminorms.continuous_of_continuous_comp withSeminorms_negPart T; intro q
  have hstep : ∀ m : ℕ, Continuous fun x : NegPartStep K m ↦ q.1 (T (NegPartStep.incl m x)) :=
    fun m ↦ by
      have hrm := stepRadius_pos m; have hrm1 := stepRadius_pos (m + 1)
      have hq_lt : stepRadius m / stepRadius (m + 1) < 1 :=
        (div_lt_one hrm1).mpr (stepRadius_strictMono (Nat.lt_succ_self m))
      obtain ⟨B, hB⟩ := bddAbove_of_tendsto_zero_nat (hw_lim _ (by positivity) hq_lt)
      have hterm_le : ∀ (g : NegPartStep K m) (n : ℕ),
          ‖(T g.toNegPart).1.coeff (-((n + 1 : ℕ) : ℤ))‖ *
            (stepRadius (m + 1)) ^ (-((n + 1 : ℕ) : ℤ)) ≤ B * ‖g‖ := fun g n ↦ by
        have h1 : ‖w (-((n + 1 : ℕ) : ℤ)) * g.toNegPart.1.coeff (-((n + 1 : ℕ) : ℤ))‖ *
            (stepRadius (m + 1)) ^ (-((n + 1 : ℕ) : ℤ)) ≤
            (‖w (-((n + 1 : ℕ) : ℤ))‖ * (stepRadius m / stepRadius (m + 1)) ^ (n + 1)) * ‖g‖ := by
          rw [norm_mul, stepRadius_zpow_ratio m n]
          calc _ = (‖w (-((n + 1 : ℕ) : ℤ))‖ * (stepRadius m / stepRadius (m + 1)) ^ (n + 1)) *
                  (‖g.toNegPart.1.coeff (-((n + 1 : ℕ) : ℤ))‖ *
                    (stepRadius m) ^ (-((n + 1 : ℕ) : ℤ))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (NegPartStep.le_norm m g n) (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_right (hB ⟨n, rfl⟩) (norm_nonneg g))
      let liftMap : NegPartStep K m →ₗ[K] NegPartStep K (m + 1) :=
        { toFun := fun g ↦ ⟨T g.toNegPart, ⟨B * ‖g‖, by rintro _ ⟨n, rfl⟩; exact hterm_le g n⟩⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
      exact (q.2.2 (m + 1)).comp (AddMonoidHomClass.continuous_of_bound liftMap B fun g ↦
        (NegPartStep.norm_le_iff (m + 1)).mpr fun n ↦ hterm_le g n)
  let q' : Seminorm K (negPartSubmodule K) := q.1.comp T
  exact withSeminorms_negPart.continuous_seminorm
    ⟨q', fun x y ↦ by simpa [q', map_add] using q.2.1 _ _, hstep⟩

omit [IsUltrametricDist K] in
/-- Under `HasPolyInvNatGrowth K`, `logDeriv` is a topological linear automorphism of
`negPartSubmodule K`. -/
noncomputable def logDerivNegPartContinuousEquiv [HasPolyInvNatGrowth K] :
    negPartSubmodule K ≃L[K] negPartSubmodule K :=
  let _ : CharZero K := HasPolyInvNatGrowth.charZero K
  { logDerivNegPartEquiv with
    continuous_toFun :=
      continuous_negPart_weight_map (K := K) (w := fun n : ℤ ↦ (n : K))
        (fun g ↦ g.1.isRobba.logDeriv) fun q hq₀ hq₁ ↦ by
          have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rwa [abs_of_pos hq₀])
          have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q ^ (n + 1)) atTop (𝓝 0) :=
            (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [pow_one]
          refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h2
          rw [Int.cast_neg, norm_neg, Int.cast_natCast]
          exact mul_le_mul_of_nonneg_right (norm_natCast_le_real (n + 1)) (by positivity)
    continuous_invFun := by
      obtain ⟨C₀, _, k, hpoly⟩ := HasPolyInvNatGrowth.exists_bound (K := K)
      exact continuous_negPart_weight_map (K := K) (w := fun n : ℤ ↦ (n : K)⁻¹)
        (fun g ↦ g.1.isRobba.logAntideriv) fun q hq₀ hq₁ ↦ by
          have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_pos hq₀])
          have h2 : Tendsto (fun n : ℕ ↦ (C₀ * ((n + 1 : ℕ) : ℝ) ^ k) * q ^ (n + 1))
              atTop (𝓝 0) := by
            have h' := (h1.comp (tendsto_add_atTop_nat 1)).const_mul C₀
            rw [mul_zero] at h'
            exact h'.congr fun n ↦ by simp only [Function.comp_apply, mul_assoc]
          refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h2
          rw [Int.cast_neg, inv_neg, norm_neg, Int.cast_natCast]
          exact mul_le_mul_of_nonneg_right (hpoly (n + 1) (Nat.succ_pos n)).2 (by positivity) }

omit [IsUltrametricDist K] in
@[simp] theorem logDerivNegPartContinuousEquiv_apply [HasPolyInvNatGrowth K]
    (g : negPartSubmodule K) :
    (logDerivNegPartContinuousEquiv g : RobbaRing K) = logDeriv g.1 := rfl

/-- **Analytic Residue Duality (1)**: Under `HasPolyInvNatGrowth K`, `g ↦ (f ↦ resPairing f g)`
is a canonical `K`-linear isomorphism
`negPartSubmodule K ≃ₗ[K] StrongDual K (openDiscZeroConstSubmodule K)`. -/
noncomputable def negPartEquivStrongDualOpenDiscZeroConst [HasPolyInvNatGrowth K] :
    negPartSubmodule K ≃ₗ[K] StrongDual K (openDiscZeroConstSubmodule K) :=
  let _ : CharZero K := HasPolyInvNatGrowth.charZero K
  logDerivNegPartEquiv.trans negPartEquivStrongDualOpenDiscZeroConstUntwisted

@[simp] theorem negPartEquivStrongDualOpenDiscZeroConst_apply [HasPolyInvNatGrowth K]
    (g : negPartSubmodule K) (f : openDiscZeroConstSubmodule K) :
    negPartEquivStrongDualOpenDiscZeroConst g f = resPairing (ofOnOpenDisc f.1) g.1 := by
  let _ : CharZero K := HasPolyInvNatGrowth.charZero K
  rw [resPairing_ofOnOpenDisc_negPart_eq_laurentCoeffPairing]; rfl

/-- **Analytic Residue Duality (2)**: Under `HasPolyInvNatGrowth K`, `f ↦ (g ↦ resPairing f g)`
is a canonical `K`-linear isomorphism
`openDiscZeroConstSubmodule K ≃ₗ[K] StrongDual K (negPartSubmodule K)`. -/
noncomputable def openDiscZeroConstEquivStrongDualNegPart [HasPolyInvNatGrowth K] :
    openDiscZeroConstSubmodule K ≃ₗ[K] StrongDual K (negPartSubmodule K) :=
  openDiscZeroConstEquivStrongDualNegPartUntwisted.trans
    { toFun := fun φ ↦ φ.comp logDerivNegPartContinuousEquiv.toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      invFun := fun φ ↦ φ.comp logDerivNegPartContinuousEquiv.symm.toContinuousLinearMap
      left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }

@[simp] theorem openDiscZeroConstEquivStrongDualNegPart_apply [HasPolyInvNatGrowth K]
    (f : openDiscZeroConstSubmodule K) (g : negPartSubmodule K) :
    openDiscZeroConstEquivStrongDualNegPart f g = resPairing (ofOnOpenDisc f.1) g.1 := by
  rw [resPairing_ofOnOpenDisc_negPart_eq_laurentCoeffPairing]; rfl

/-- **Analytic Residue Self-Duality on `zeroConstSubmodule K`**: Under `HasPolyInvNatGrowth K`,
`f ↦ (g ↦ resPairing f g)` induces a canonical `K`-linear isomorphism
`zeroConstSubmodule K ≃ₗ[K] StrongDual K (zeroConstSubmodule K)`. -/
noncomputable def zeroConstEquivStrongDual [HasPolyInvNatGrowth K] :
    zeroConstSubmodule K ≃ₗ[K] StrongDual K (zeroConstSubmodule K) :=
  let eSwap : (openDiscZeroConstSubmodule K × negPartSubmodule K) ≃ₗ[K]
      (StrongDual K (openDiscZeroConstSubmodule K) × StrongDual K (negPartSubmodule K)) :=
    { toFun := fun p ↦
        (-negPartEquivStrongDualOpenDiscZeroConst p.2, openDiscZeroConstEquivStrongDualNegPart p.1)
      map_add' := fun _ _ ↦ Prod.ext (ContinuousLinearMap.ext fun _ ↦ by simp [add_comm])
        (ContinuousLinearMap.ext fun _ ↦ by simp)
      map_smul' := fun _ _ ↦ Prod.ext (ContinuousLinearMap.ext fun _ ↦ by simp)
        (ContinuousLinearMap.ext fun _ ↦ by simp)
      invFun := fun q ↦
        (openDiscZeroConstEquivStrongDualNegPart.symm q.2,
          negPartEquivStrongDualOpenDiscZeroConst.symm (-q.1))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }
  let eProd : (StrongDual K (openDiscZeroConstSubmodule K) ×
        StrongDual K (negPartSubmodule K)) ≃ₗ[K]
      StrongDual K (openDiscZeroConstSubmodule K × negPartSubmodule K) :=
    { toFun := fun p ↦
        p.1.comp (ContinuousLinearMap.fst K _ _) + p.2.comp (ContinuousLinearMap.snd K _ _)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      invFun := fun φ ↦
        (φ.comp (ContinuousLinearMap.inl K _ _), φ.comp (ContinuousLinearMap.inr K _ _))
      left_inv := fun _ ↦ Prod.ext (ContinuousLinearMap.ext fun _ ↦ by simp)
        (ContinuousLinearMap.ext fun _ ↦ by simp)
      right_inv := fun φ ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
        have hxy : (x, y) = (x, 0) + (0, y) := by simp
        simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, ← hxy] }
  let ePull : StrongDual K (openDiscZeroConstSubmodule K × negPartSubmodule K) ≃ₗ[K]
      StrongDual K (zeroConstSubmodule K) :=
    { toFun := fun φ ↦ φ.comp (zeroConstDecompContinuousEquiv (K := K)).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      invFun := fun φ ↦ φ.comp (zeroConstDecompContinuousEquiv (K := K)).symm.toContinuousLinearMap
      left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }
  zeroConstDecompEquiv.trans (eSwap.trans (eProd.trans ePull))

@[simp] theorem zeroConstEquivStrongDual_apply [HasPolyInvNatGrowth K]
    (f g : zeroConstSubmodule K) :
    zeroConstEquivStrongDual f g = resPairing f.1 g.1 := by
  have hfd : f.1 = ofOnOpenDisc (zeroConstDecompEquiv f).1.1 + (zeroConstDecompEquiv f).2.1 :=
    (congrArg Subtype.val (zeroConstDecompEquiv.symm_apply_apply f)).symm
  have hgd : g.1 = ofOnOpenDisc (zeroConstDecompEquiv g).1.1 + (zeroConstDecompEquiv g).2.1 :=
    (congrArg Subtype.val (zeroConstDecompEquiv.symm_apply_apply g)).symm
  have hlhs : zeroConstEquivStrongDual f g =
      -resPairing (ofOnOpenDisc (zeroConstDecompEquiv g).1.1) (zeroConstDecompEquiv f).2.1 +
        resPairing (ofOnOpenDisc (zeroConstDecompEquiv f).1.1) (zeroConstDecompEquiv g).2.1 := by
    simp only [zeroConstEquivStrongDual, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply, add_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      zeroConstDecompContinuousEquiv_apply, negPartEquivStrongDualOpenDiscZeroConst_apply,
      openDiscZeroConstEquivStrongDualNegPart_apply]
  rw [hlhs]; conv_rhs => rw [hfd, hgd]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, resPairing_ofOnOpenDisc_eq_zero,
    resPairing_negPart_eq_zero (zeroConstDecompEquiv f).2.2 (zeroConstDecompEquiv g).2.2,
    zero_add, add_zero, resPairing_skew (zeroConstDecompEquiv f).2.1]

/-- Concrete `ℚ_[p]` witness for analytic residue duality: `zeroConstEquivStrongDual` sends
`T⁻¹` to the continuous functional evaluating to `1` on `T`. -/
theorem resPairing_strongDual_padic_witness {p : ℕ} [Fact p.Prime] :
    zeroConstEquivStrongDual (K := ℚ_[p])
      ⟨RobbaRing.TInv, by simp⟩ ⟨RobbaRing.T, by simp⟩ = 1 := by
  rw [zeroConstEquivStrongDual_apply, resPairing_TInv_T]

/-- Concrete `ℚ_[p]` witness for `negPartEquivStrongDualOpenDiscZeroConst`: `T⁻¹` pairs with `T`
to `-1` under `resPairing (ofOnOpenDisc T) T⁻¹`. -/
theorem negPartEquivStrongDual_padic_witness {p : ℕ} [Fact p.Prime] :
    negPartEquivStrongDualOpenDiscZeroConst (K := ℚ_[p])
      (negPartMonomial 0) (openDiscMonomial 0) = -1 := by
  rw [negPartEquivStrongDualOpenDiscZeroConst_apply]
  have hT : ofOnOpenDisc (openDiscMonomial (K := ℚ_[p]) 0).1 = RobbaRing.T := by
    ext n; by_cases hn : n = 1
    · subst hn; simp [coeff_openDiscMonomial]
    · by_cases h0 : 0 ≤ n
      · have hne : n.toNat ≠ 1 := by omega
        simp [coeff_openDiscMonomial, hn, h0, hne]
      · simp [hn, h0]
  have hTInv : (negPartMonomial (K := ℚ_[p]) 0).1 = RobbaRing.TInv := by
    ext n; simp [negPartMonomial_coeff]
  rw [hT, hTInv, resPairing_skew, resPairing_TInv_T]

end AnalyticResidueDuality

end RobbaRing

end LaurentSeries
