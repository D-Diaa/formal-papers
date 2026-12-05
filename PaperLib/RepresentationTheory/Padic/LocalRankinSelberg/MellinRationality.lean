module

public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.LocalFieldHarmonic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.UnitsDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Compact

/-!
# Smooth Multiplicative Characters, Finite Functions, and Mellin Rationality

Foundational theory (under standard Lean axioms) of smooth multiplicative characters on $F^\times$,
one-variable finite-function terms with valuation cutoffs, pure-power gauge bounds, Eulerian
geometric series polynomials, evaluation (reusing `ValueDistribution.evalRatFunc`) and
right-half-plane uniqueness in $\mathbb{C}(X)$ (`RatFunc ℂ`), and exact Mellin integrability and
rationality against `localMulHaar F`.

Note on pure-add reuse: `PaperLib.NumberTheory.LocalField.TateIntegral` currently fails to
compile on HEAD (`TateIntegral.lean:522`: unknown identifier `image_maximalIdeal_pow_eq_smul`),
so `unitFiltrationZeroPositiveCompacts` and `localMulHaar` are provided locally here under
`PaperLib.LocalRankinSelberg` without modifying upstream `PaperLib` files.

## Main declarations

* `PaperLib.LocalRankinSelberg.localMulHaar`,
  `PaperLib.LocalRankinSelberg.localMulHaar_unitFiltration_zero`,
  `PaperLib.LocalRankinSelberg.localMulHaar_setOf_toAdd_eq`.
* `PaperLib.LocalRankinSelberg.SmoothMulChar`,
  `PaperLib.LocalRankinSelberg.integral_unitFiltration_zero_of_isUnramified`,
  `PaperLib.LocalRankinSelberg.integral_unitFiltration_zero_of_not_isUnramified`.
* `PaperLib.LocalRankinSelberg.FiniteFuncTerm`,
  `PaperLib.LocalRankinSelberg.norm_finiteFuncTerm_le_gauge`.
* `PaperLib.LocalRankinSelberg.eulerSeriesNumPoly`,
  `PaperLib.LocalRankinSelberg.hasSum_natPow_mul_pow`,
  `PaperLib.LocalRankinSelberg.ratFunc_eq_of_eval_eq_rightHalfPlane`,
  `PaperLib.LocalRankinSelberg.shiftedEulerRatFunc`,
  `PaperLib.LocalRankinSelberg.mellinRatFunc`,
  `PaperLib.LocalRankinSelberg.integrable_mellin_finiteFuncTerm`,
  `PaperLib.LocalRankinSelberg.mellinIntegral_finiteFuncTerm_eq_evalRatFunc`.
-/

public section

open Filter MeasureTheory Polynomial Topology ValuativeRel
open ValueDistribution (evalRatFunc evalRatFunc_def evalRatFunc_zero evalRatFunc_one
  evalRatFunc_algebraMap)
open scoped ENNReal NNReal NNRat Pointwise

namespace PaperLib.LocalRankinSelberg

universe u

/-! ### Section 1: Normalized multiplicative Haar measure on $F^\times$ -/

section LocalMulHaar

/-- The unit group $\mathcal{O}_F^\times$ as a `PositiveCompacts Fˣ`. -/
noncomputable def unitFiltrationZeroPositiveCompacts (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    TopologicalSpace.PositiveCompacts Fˣ where
  carrier := (TauCeti.unitFiltration F 0 : Set Fˣ)
  isCompact' := TauCeti.isCompact_unitFiltration 0
  interior_nonempty' := by
    rw [(TauCeti.isOpen_unitFiltration 0).interior_eq]
    exact ⟨1, (TauCeti.unitFiltration F 0).one_mem⟩

/-- Normalized multiplicative Haar measure $d^\times x$ on $F^\times$ assigning volume $1$ to
$\mathcal{O}_F^\times$. -/
noncomputable def localMulHaar (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] : Measure Fˣ :=
  Measure.haarMeasure (unitFiltrationZeroPositiveCompacts F)

theorem localMulHaar_def (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    localMulHaar F = Measure.haarMeasure (unitFiltrationZeroPositiveCompacts F) := by rfl

instance instIsHaarMeasureLocalMulHaar (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] : (localMulHaar F).IsHaarMeasure := by
  rw [localMulHaar_def]; infer_instance

theorem localMulHaar_unitFiltration_zero (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    localMulHaar F (TauCeti.unitFiltration F 0 : Set Fˣ) = 1 :=
  Measure.haarMeasure_self

theorem mul_zpow_neg_mem_unitFiltration_zero {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = Multiplicative.ofAdd (1 : ℤ)) (x : Fˣ) :
    x * ϖ ^ (-(TauCeti.normalizedValuation F x).toAdd) ∈ TauCeti.unitFiltration F 0 := by
  rw [← TauCeti.ker_normalizedValuation, MonoidHom.mem_ker, map_mul, map_zpow, hϖ]
  change TauCeti.normalizedValuation F x *
    Multiplicative.ofAdd (-(TauCeti.normalizedValuation F x).toAdd * 1) = 1
  rw [mul_one]
  exact mul_inv_cancel (TauCeti.normalizedValuation F x)

theorem localMulHaar_setOf_toAdd_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] (n : ℤ) :
    localMulHaar F {u : Fˣ | (TauCeti.normalizedValuation F u).toAdd = n} = 1 := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := F) (Multiplicative.ofAdd (1 : ℤ))
  have hset : {u : Fˣ | (TauCeti.normalizedValuation F u).toAdd = n} =
      (fun u : Fˣ ↦ ϖ ^ n * u) '' (TauCeti.unitFiltration F 0 : Set Fˣ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hx
      refine ⟨x * ϖ ^ (-n), ?_, ?_⟩
      · have hu := mul_zpow_neg_mem_unitFiltration_zero hϖ x; rwa [hx] at hu
      · rw [mul_comm (ϖ ^ n), mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    · rintro ⟨u, hu, rfl⟩
      have hu1 : TauCeti.normalizedValuation F u = 1 := by
        rw [← MonoidHom.mem_ker, TauCeti.ker_normalizedValuation]; exact hu
      simp [map_mul, map_zpow, hϖ, hu1]
  rw [hset]
  have hpre : (fun u : Fˣ ↦ ϖ ^ n * u) '' (TauCeti.unitFiltration F 0 : Set Fˣ) =
      (fun u : Fˣ ↦ (ϖ ^ n)⁻¹ * u) ⁻¹' (TauCeti.unitFiltration F 0 : Set Fˣ) := by
    ext x; simp only [Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ by rw [← hux, inv_mul_cancel_left]; exact hu,
      fun hx ↦ ⟨(ϖ ^ n)⁻¹ * x, hx, mul_inv_cancel_left _ _⟩⟩
  rw [hpre, MeasureTheory.measure_preimage_mul, localMulHaar_unitFiltration_zero]

end LocalMulHaar

/-! ### Section 2: Smooth multiplicative characters, finite functions, and Whittaker gauges -/

section SmoothCharsAndGauges

/-- A smooth (locally constant, open-kernel) multiplicative character $\chi : F^\times \to
\mathbb{C}^\times$ of a non-Archimedean local field $F$. -/
structure SmoothMulChar (F : Type u) [Field F] [TopologicalSpace F] where
  /-- Underlying group homomorphism $F^\times \to \mathbb{C}^\times$. -/
  toMonoidHom : Fˣ →* ℂˣ
  /-- Smoothness: the kernel of $\chi$ is open in $F^\times$. -/
  isOpen_ker : IsOpen (toMonoidHom.ker : Set Fˣ)

namespace SmoothMulChar

/-- Trivial smooth character $\mathbf{1} : F^\times \to \mathbb{C}^\times$. -/
@[expose] def one (F : Type u) [Field F] [TopologicalSpace F] : SmoothMulChar F where
  toMonoidHom := 1
  isOpen_ker := by
    have : ((1 : Fˣ →* ℂˣ).ker : Set Fˣ) = Set.univ := by ext x; simp
    rw [this]; exact isOpen_univ

/-- Construct the unramified character $\chi_\alpha(x) = \alpha^{v_F(x)}$ for
$\alpha \in \mathbb{C}^\times$. -/
@[expose] noncomputable def unramifiedOfVal (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (α : ℂˣ) : SmoothMulChar F where
  toMonoidHom :=
    { toFun x := α ^ (TauCeti.normalizedValuation F x).toAdd
      map_one' := by simp
      map_mul' x y := by simp [map_mul, toAdd_mul, zpow_add] }
  isOpen_ker := by
    refine MonoidHom.ker _ |>.isOpen_of_openSubgroup
      (U := ⟨TauCeti.unitFiltration F 0, TauCeti.isOpen_unitFiltration 0⟩) fun u hu ↦ ?_
    change α ^ (TauCeti.normalizedValuation F u).toAdd = 1
    have h0 : TauCeti.normalizedValuation F u = 1 := by
      rw [← MonoidHom.mem_ker, TauCeti.ker_normalizedValuation]; exact hu
    simp [h0]

/-- Existence of a uniformizer $\varpi \in F^\times$ with normalized valuation $1$. -/
private theorem exists_uniformizer (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ∃ ϖ : Fˣ, TauCeti.normalizedValuation F ϖ = Multiplicative.ofAdd (1 : ℤ) :=
  TauCeti.normalizedValuation_surjective (Multiplicative.ofAdd (1 : ℤ))

/-- Canonical chosen uniformizer of $F$. -/
noncomputable def uniformizer (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Fˣ := (exists_uniformizer F).choose

theorem normalizedValuation_uniformizer (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    TauCeti.normalizedValuation F (uniformizer F) = Multiplicative.ofAdd (1 : ℤ) :=
  (exists_uniformizer F).choose_spec

variable {F : Type u} [Field F] [TopologicalSpace F]

/-- Evaluate a smooth character as a complex number. -/
@[expose] def eval (χ : SmoothMulChar F) (x : Fˣ) : ℂ := (χ.toMonoidHom x : ℂ)

@[simp, grind =] lemma eval_one (χ : SmoothMulChar F) : χ.eval 1 = 1 := by simp [eval]

@[simp, grind =] lemma eval_mul (χ : SmoothMulChar F) (x y : Fˣ) :
    χ.eval (x * y) = χ.eval x * χ.eval y := by simp [eval]

@[simp, grind =] lemma eval_inv (χ : SmoothMulChar F) (x : Fˣ) :
    χ.eval x⁻¹ = (χ.eval x)⁻¹ := by simp [eval]

@[simp, grind =] lemma eval_zpow (χ : SmoothMulChar F) (x : Fˣ) (n : ℤ) :
    χ.eval (x ^ n) = (χ.eval x) ^ n := by simp [eval]

theorem eval_ne_zero (χ : SmoothMulChar F) (x : Fˣ) : χ.eval x ≠ 0 :=
  (χ.toMonoidHom x).ne_zero

/-- Pointwise product of two smooth characters. -/
@[expose] def mul [IsTopologicalRing F] (χ₁ χ₂ : SmoothMulChar F) : SmoothMulChar F where
  toMonoidHom := χ₁.toMonoidHom * χ₂.toMonoidHom
  isOpen_ker := by
    refine (χ₁.toMonoidHom * χ₂.toMonoidHom).ker.isOpen_of_openSubgroup
      (U := ⟨χ₁.toMonoidHom.ker ⊓ χ₂.toMonoidHom.ker, χ₁.isOpen_ker.inter χ₂.isOpen_ker⟩)
      fun x hx ↦ ?_
    simp only [MonoidHom.mem_ker, MonoidHom.mul_apply] at hx ⊢
    rw [hx.1, hx.2, mul_one]

/-- Inverse (contragredient) smooth character $\chi^{-1}$. -/
@[expose] def inv (χ : SmoothMulChar F) : SmoothMulChar F where
  toMonoidHom := χ.toMonoidHom⁻¹
  isOpen_ker := by
    have hker : ((χ.toMonoidHom⁻¹).ker : Set Fˣ) = (χ.toMonoidHom.ker : Set Fˣ) := by
      ext x; simp [MonoidHom.mem_ker]
    rw [hker]; exact χ.isOpen_ker

@[simp, grind =] lemma eval_one_char (x : Fˣ) : (SmoothMulChar.one F).eval x = 1 := rfl

@[simp, grind =] lemma eval_mul_char [IsTopologicalRing F] (χ₁ χ₂ : SmoothMulChar F) (x : Fˣ) :
    (χ₁.mul χ₂).eval x = χ₁.eval x * χ₂.eval x := rfl

@[simp, grind =] lemma eval_inv_char (χ : SmoothMulChar F) (x : Fˣ) :
    χ.inv.eval x = (χ.eval x)⁻¹ := by simp [eval, inv]

@[simp, grind =] theorem inv_inv (χ : SmoothMulChar F) : χ.inv.inv = χ := by
  rcases χ with ⟨f, _⟩
  have h : f⁻¹⁻¹ = f := MonoidHom.ext fun x ↦ _root_.inv_inv (f x)
  simp only [inv, h]

/-- Every smooth multiplicative character is locally constant (hence continuous). -/
theorem isLocallyConstant_eval [IsTopologicalRing F] (χ : SmoothMulChar F) :
    IsLocallyConstant χ.eval := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hmem : (fun y : Fˣ ↦ x⁻¹ * y) ⁻¹' (χ.toMonoidHom.ker : Set Fˣ) ∈ 𝓝 x :=
    (χ.isOpen_ker.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [hmem] with y hy
  have hker : χ.toMonoidHom (x⁻¹ * y) = 1 := hy
  have hxy : y = x * (x⁻¹ * y) := by group
  rw [hxy, eval_mul, eval, eval, hker, Units.val_one, mul_one]

theorem continuous_eval [IsTopologicalRing F] (χ : SmoothMulChar F) : Continuous χ.eval :=
  χ.isLocallyConstant_eval.continuous

/-- A smooth character $\chi$ is **unramified** if it is trivial on $\mathcal{O}_F^\times$. -/
@[expose] def IsUnramified [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (χ : SmoothMulChar F) : Prop :=
  ∀ u ∈ TauCeti.unitFiltration F 0, χ.toMonoidHom u = 1

@[grind =] theorem isUnramified_iff [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (χ : SmoothMulChar F) :
    χ.IsUnramified ↔ ∀ u ∈ TauCeti.unitFiltration F 0, χ.toMonoidHom u = 1 := Iff.rfl

theorem isUnramified_one [ValuativeRel F] [IsNonarchimedeanLocalField F] :
    (SmoothMulChar.one F).IsUnramified := fun _ _ ↦ rfl

theorem IsUnramified.mul [ValuativeRel F] [IsNonarchimedeanLocalField F] {χ₁ χ₂ : SmoothMulChar F}
    (h₁ : χ₁.IsUnramified) (h₂ : χ₂.IsUnramified) : (χ₁.mul χ₂).IsUnramified :=
  fun u hu ↦ by simp [SmoothMulChar.mul, h₁ u hu, h₂ u hu]

theorem IsUnramified.inv [ValuativeRel F] [IsNonarchimedeanLocalField F] {χ : SmoothMulChar F}
    (h : χ.IsUnramified) : χ.inv.IsUnramified :=
  fun u hu ↦ by simp [SmoothMulChar.inv, h u hu]

@[simp, grind =] theorem eval_unramifiedOfVal [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (α : ℂˣ) (x : Fˣ) :
    (unramifiedOfVal F α).eval x = (α : ℂ) ^ (TauCeti.normalizedValuation F x).toAdd := by
  simp [eval, unramifiedOfVal]

theorem isUnramified_unramifiedOfVal [ValuativeRel F] [IsNonarchimedeanLocalField F] (α : ℂˣ) :
    (unramifiedOfVal F α).IsUnramified := by
  intro u hu
  change α ^ (TauCeti.normalizedValuation F u).toAdd = 1
  have h0 : TauCeti.normalizedValuation F u = 1 := by
    rw [← MonoidHom.mem_ker, TauCeti.ker_normalizedValuation]; exact hu
  simp [h0]

/-- On the compact unit group $\mathcal{O}_F^\times$, every smooth character takes values on the
unit circle $\| \chi(u) \| = 1$. -/
theorem norm_eval_unitFiltration_zero [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (χ : SmoothMulChar F) {u : Fˣ} (hu : u ∈ TauCeti.unitFiltration F 0) :
    ‖χ.eval u‖ = 1 := by
  let U : Subgroup Fˣ := TauCeti.unitFiltration F 0
  have hcov : (U : Set Fˣ) ⊆ ⋃ x ∈ (U : Set Fˣ),
      (fun y : Fˣ ↦ x * y) '' (χ.toMonoidHom.ker : Set Fˣ) := fun x hx ↦
    Set.mem_biUnion hx ⟨1, χ.toMonoidHom.ker.one_mem, mul_one x⟩
  obtain ⟨t, _, ht_fin, ht⟩ := (TauCeti.isCompact_unitFiltration 0).elim_finite_subcover_image
    (fun x _ ↦ (Homeomorph.mulLeft x).isOpenMap _ χ.isOpen_ker) hcov
  have : Finite t := ht_fin.to_subtype
  have hmap : ∀ k : ℕ, ∃ x ∈ t, u ^ k ∈ (fun y : Fˣ ↦ x * y) '' (χ.toMonoidHom.ker : Set Fˣ) :=
    fun k ↦ by
      have h := ht (U.pow_mem hu k)
      simp only [Set.mem_iUnion, Homeomorph.coe_mulLeft] at h
      obtain ⟨i, hi, hmem⟩ := h
      exact ⟨i, hi, hmem⟩
  choose f hf_mem hf_coset using hmap
  have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ (⟨f k, hf_mem k⟩ : t)) :=
    fun hinj ↦ absurd (Finite.of_injective _ hinj) (not_finite_iff_infinite.mpr inferInstance)
  rw [Function.not_injective_iff] at hnot_inj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
  obtain ⟨ya, hya, hfa⟩ := hf_coset a
  obtain ⟨yb, hyb, hfb⟩ := hf_coset b
  have hfab : f a = f b := congrArg Subtype.val hab_eq
  simp only [hfab] at hfa
  have hχ_eq : χ.toMonoidHom (u ^ a) = χ.toMonoidHom (u ^ b) := by
    rw [← hfa, ← hfb, map_mul, map_mul, hya, hyb]
  have hpow : ∃ m : ℕ, 0 < m ∧ χ.toMonoidHom (u ^ m) = 1 := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
      have hm := congrArg χ.toMonoidHom (show u ^ a * u ^ (b - a) = u ^ b by
        rw [← pow_add, Nat.add_sub_of_le hlt.le])
      rw [map_mul, hχ_eq] at hm; exact mul_left_cancel (hm.trans (mul_one _).symm)
    · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
      have hm := congrArg χ.toMonoidHom (show u ^ b * u ^ (a - b) = u ^ a by
        rw [← pow_add, Nat.add_sub_of_le hgt.le])
      rw [map_mul, ← hχ_eq] at hm; exact mul_left_cancel (hm.trans (mul_one _).symm)
  obtain ⟨m, hm_pos, hm1⟩ := hpow
  have hnorm_pow : ‖χ.eval u‖ ^ m = 1 := by
    rw [← norm_pow]; simp only [eval, ← Units.val_pow_eq_pow_val, ← map_pow, hm1]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm_pos.ne').mp hnorm_pow

/-- Frobenius parameter $\alpha_\chi = \chi(\varpi) \in \mathbb{C}^\times$ (independent of
uniformizer $\varpi$ when $\chi$ is unramified). -/
noncomputable def frobParam [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (χ : SmoothMulChar F) : ℂˣ := χ.toMonoidHom (uniformizer F)

theorem IsUnramified.eval_eq_frobParam_zpow [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {χ : SmoothMulChar F} (hχ : χ.IsUnramified) (x : Fˣ) :
    χ.eval x = (χ.frobParam : ℂ) ^ (TauCeti.normalizedValuation F x).toAdd := by
  let ϖ := uniformizer F
  have hu : x * ϖ ^ (-(TauCeti.normalizedValuation F x).toAdd) ∈ TauCeti.unitFiltration F 0 :=
    mul_zpow_neg_mem_unitFiltration_zero (normalizedValuation_uniformizer F) x
  have hdecomp : x = ϖ ^ (TauCeti.normalizedValuation F x).toAdd *
      (x * ϖ ^ (-(TauCeti.normalizedValuation F x).toAdd)) := by
    rw [mul_comm (ϖ ^ _), mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [hdecomp]
  rw [eval_mul, eval_zpow, eval, eval, hχ _ hu, Units.val_one, mul_one]; rfl

theorem IsUnramified.frobParam_eq_eval_of_uniformizer [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {χ : SmoothMulChar F} (hχ : χ.IsUnramified)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = Multiplicative.ofAdd (1 : ℤ)) :
    (χ.frobParam : ℂ) = χ.eval ϖ := by
  rw [hχ.eval_eq_frobParam_zpow ϖ, hϖ]; simp

@[simp, grind =] theorem frobParam_one [ValuativeRel F] [IsNonarchimedeanLocalField F] :
    (SmoothMulChar.one F).frobParam = 1 := by simp [frobParam, SmoothMulChar.one]

@[simp, grind =] theorem frobParam_unramifiedOfVal [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (α : ℂˣ) : (unramifiedOfVal F α).frobParam = α := by
  simp [frobParam, unramifiedOfVal, normalizedValuation_uniformizer]

/-- Growth abscissa $\sigma(\chi) = \frac{\log \|\chi(\varpi)\|}{\log q} \in \mathbb{R}$, so that
$\|\chi(x)\| = |x|_F^{-\sigma(\chi)}$ for all $x \in F^\times$. -/
noncomputable def abscissa [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (χ : SmoothMulChar F) : ℝ :=
  Real.log ‖(χ.frobParam : ℂ)‖ / Real.log (Nat.card 𝓀[F] : ℝ)

@[simp, grind =] theorem abscissa_one [ValuativeRel F] [IsNonarchimedeanLocalField F] :
    (SmoothMulChar.one F).abscissa = 0 := by
  simp [abscissa]

theorem norm_eval_eq_rpow_abscissa [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (χ : SmoothMulChar F) (x : Fˣ) :
    ‖χ.eval x‖ =
      ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-χ.abscissa) := by
  let ϖ := uniformizer F
  have hu : x * ϖ ^ (-(TauCeti.normalizedValuation F x).toAdd) ∈ TauCeti.unitFiltration F 0 :=
    mul_zpow_neg_mem_unitFiltration_zero (normalizedValuation_uniformizer F) x
  have hdecomp : x = ϖ ^ (TauCeti.normalizedValuation F x).toAdd *
      (x * ϖ ^ (-(TauCeti.normalizedValuation F x).toAdd)) := by
    rw [mul_comm (ϖ ^ _), mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hnorm_x : ‖χ.eval x‖ = ‖(χ.frobParam : ℂ)‖ ^ (TauCeti.normalizedValuation F x).toAdd := by
    conv_lhs => rw [hdecomp]
    rw [eval_mul, norm_mul, χ.norm_eval_unitFiltration_zero hu, mul_one, eval_zpow, norm_zpow]; rfl
  rw [hnorm_x, TauCeti.normalizedAbsoluteValue_coe]
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.card_pos (α := 𝓀[F]))
  have hq_gt : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hlog_ne : Real.log (Nat.card 𝓀[F] : ℝ) ≠ 0 := (Real.log_pos hq_gt).ne'
  have hα_pos : 0 < ‖(χ.frobParam : ℂ)‖ := norm_pos_iff.mpr χ.frobParam.ne_zero
  push_cast
  rw [← Real.rpow_intCast ‖(χ.frobParam : ℂ)‖, ← Real.rpow_intCast (Nat.card 𝓀[F] : ℝ),
    ← Real.rpow_mul hq_pos.le, Real.rpow_def_of_pos hα_pos, Real.rpow_def_of_pos hq_pos]
  congr 1; simp only [abscissa]; field_simp [hlog_ne]; push_cast; ring

end SmoothMulChar

/-- An unramified smooth character integrates to $1$ over $\mathcal{O}_F^\times$. -/
theorem integral_unitFiltration_zero_of_isUnramified {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] {χ : SmoothMulChar F} (hχ : χ.IsUnramified) :
    ∫ u in (TauCeti.unitFiltration F 0 : Set Fˣ), χ.eval u ∂(localMulHaar F) = 1 := by
  have hconst : Set.EqOn χ.eval (fun _ ↦ (1 : ℂ)) (TauCeti.unitFiltration F 0 : Set Fˣ) :=
    fun u hu ↦ by change (χ.toMonoidHom u : ℂ) = 1; rw [hχ u hu, Units.val_one]
  rw [MeasureTheory.setIntegral_congr_fun (TauCeti.isOpen_unitFiltration 0).measurableSet hconst]
  rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one, Measure.real,
    localMulHaar_unitFiltration_zero, ENNReal.toReal_one, Complex.ofReal_one]

/-- A ramified smooth character integrates to $0$ over $\mathcal{O}_F^\times$. -/
theorem integral_unitFiltration_zero_of_not_isUnramified {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] {χ : SmoothMulChar F} (hχ : ¬ χ.IsUnramified) :
    ∫ u in (TauCeti.unitFiltration F 0 : Set Fˣ), χ.eval u ∂(localMulHaar F) = 0 := by
  rw [SmoothMulChar.isUnramified_iff] at hχ; push Not at hχ
  obtain ⟨u₀, hu₀, hne⟩ := hχ
  have hshift :
      ∫ u in (TauCeti.unitFiltration F 0 : Set Fˣ), χ.eval u ∂(localMulHaar F) =
      χ.eval u₀ *
        ∫ u in (TauCeti.unitFiltration F 0 : Set Fˣ), χ.eval u ∂(localMulHaar F) := by
    rw [← MeasureTheory.integral_const_mul]
    have hinv := MeasureTheory.integral_mul_left_eq_self
      (μ := localMulHaar F)
      (f := (TauCeti.unitFiltration F 0 : Set Fˣ).indicator χ.eval) u₀
    rw [MeasureTheory.integral_indicator (TauCeti.isOpen_unitFiltration 0).measurableSet] at hinv
    rw [← hinv]
    have hind : (fun x : Fˣ ↦ (TauCeti.unitFiltration F 0 : Set Fˣ).indicator χ.eval (u₀ * x)) =
        (TauCeti.unitFiltration F 0 : Set Fˣ).indicator (fun x ↦ χ.eval u₀ * χ.eval x) := by
      ext x
      by_cases hx : x ∈ (TauCeti.unitFiltration F 0 : Set Fˣ)
      · have hx' : u₀ * x ∈ (TauCeti.unitFiltration F 0 : Set Fˣ) :=
          (TauCeti.unitFiltration F 0).mul_mem hu₀ hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', SmoothMulChar.eval_mul]
      · have hx' : u₀ * x ∉ (TauCeti.unitFiltration F 0 : Set Fˣ) := fun hm ↦ hx (by
          simpa using (TauCeti.unitFiltration F 0).mul_mem
            ((TauCeti.unitFiltration F 0).inv_mem hu₀) hm)
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hind, MeasureTheory.integral_indicator (TauCeti.isOpen_unitFiltration 0).measurableSet]
  exact (mul_eq_zero.mp (show (χ.eval u₀ - 1) *
    (∫ u in (TauCeti.unitFiltration F 0 : Set Fˣ), χ.eval u ∂(localMulHaar F)) = 0 by
      linear_combination -hshift)).resolve_left (sub_ne_zero.mpr (fun heq ↦ hne (Units.ext heq)))

/-- A 1-variable **finite-function term** on $F^\times$ with cutoff indicator:
$x \mapsto c \cdot \chi(x) \cdot v_F(x)^d \cdot \mathbf{1}_{\varpi^{-M} \mathcal{O}_F}(x)$. -/
structure FiniteFuncTerm (F : Type u) [Field F] [TopologicalSpace F] where
  /-- Scalar coefficient $c \in \mathbb{C}$. -/
  coeff : ℂ
  /-- Smooth multiplicative character $\chi : F^\times \to \mathbb{C}^\times$. -/
  char : SmoothMulChar F
  /-- Polynomial degree $d \in \mathbb{N}$ in the valuation $v_F(x)$. -/
  deg : ℕ
  /-- Valuation cutoff bound $M \in \mathbb{Z}$ (supported on $v_F(x) \ge -M$). -/
  cutoff : ℤ

namespace FiniteFuncTerm

/-- Evaluation of a finite-function term at $x \in F^\times$. -/
@[expose] noncomputable def eval {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (t : FiniteFuncTerm F) (x : Fˣ) : ℂ :=
  if -t.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd then
    t.coeff * t.char.eval x * ((TauCeti.normalizedValuation F x).toAdd : ℂ) ^ t.deg
  else 0

lemma eval_def {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (t : FiniteFuncTerm F) (x : Fˣ) :
    t.eval x =
      if -t.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd then
        t.coeff * t.char.eval x * ((TauCeti.normalizedValuation F x).toAdd : ℂ) ^ t.deg
      else 0 := rfl

/-- Pointwise product of two finite-function terms. -/
@[expose] def mul {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (t₁ t₂ : FiniteFuncTerm F) : FiniteFuncTerm F where
  coeff := t₁.coeff * t₂.coeff
  char := t₁.char.mul t₂.char
  deg := t₁.deg + t₂.deg
  cutoff := min t₁.cutoff t₂.cutoff

theorem eval_mul {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (t₁ t₂ : FiniteFuncTerm F) (x : Fˣ) :
    (t₁.mul t₂).eval x = t₁.eval x * t₂.eval x := by
  simp only [eval, mul]
  by_cases h₁ : -t₁.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd <;>
    by_cases h₂ : -t₂.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd
  · have hm : -min t₁.cutoff t₂.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd := by omega
    simp only [hm, h₁, h₂, ↓reduceIte, SmoothMulChar.eval_mul_char, pow_add]; ring
  · have hm : ¬ (-min t₁.cutoff t₂.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd) := by omega
    simp [hm, h₁, h₂]
  · have hm : ¬ (-min t₁.cutoff t₂.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd) := by omega
    simp [hm, h₁, h₂]
  · have hm : ¬ (-min t₁.cutoff t₂.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd) := by omega
    simp [hm, h₁, h₂]

end FiniteFuncTerm

private theorem exists_bound_int_pow_mul_zpow {d : ℕ} {M : ℤ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, -M ≤ k → (|k| : ℝ) ^ d * r ^ k ≤ C := by
  have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + (|M| : ℝ)) ^ d * r ^ m) atTop (𝓝 0) := by
    have hpoly : ∀ m : ℕ, ((m : ℝ) + (|M| : ℝ)) ^ d * r ^ m =
        ∑ j ∈ Finset.range (d + 1),
          (Nat.choose d j : ℝ) * (|M| : ℝ) ^ (d - j) * ((m : ℝ) ^ j * r ^ m) := fun m ↦ by
      rw [add_pow, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpoly]
    have hterm : ∀ j : ℕ,
        Tendsto (fun m : ℕ ↦ (Nat.choose d j : ℝ) * (|M| : ℝ) ^ (d - j) * ((m : ℝ) ^ j * r ^ m))
          atTop (𝓝 0) := fun j ↦ by
      simpa [mul_zero, Real.norm_eq_abs, abs_of_pos hr0] using
        (tendsto_pow_const_mul_const_pow_of_lt_one j hr0.le hr1).const_mul
          ((Nat.choose d j : ℝ) * (|M| : ℝ) ^ (d - j))
    have hsum_zero : ∀ S : Finset ℕ,
        Tendsto (fun m : ℕ ↦ ∑ j ∈ S,
          (Nat.choose d j : ℝ) * (|M| : ℝ) ^ (d - j) * ((m : ℝ) ^ j * r ^ m))
          atTop (𝓝 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hterm a).add ih
    exact hsum_zero (Finset.range (d + 1))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let B : ℝ := max 1 (∑ m ∈ Finset.range (N + 1), ((m : ℝ) + (|M| : ℝ)) ^ d * r ^ m)
  refine ⟨B * r ^ (-M), mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (zpow_nonneg hr0.le _),
    fun k hk ↦ ?_⟩
  let m : ℕ := (k + M).toNat
  have hkm : k = (m : ℤ) + (-M) := by omega
  have habs_le : (|k| : ℝ) ≤ (m : ℝ) + (|M| : ℝ) := by
    have h1 : (|k| : ℤ) ≤ (m : ℤ) + |M| := by
      have : k = (m : ℤ) + (-M) := hkm
      rw [this]
      calc |(m : ℤ) + (-M)| ≤ |(m : ℤ)| + |-M| := abs_add_le _ _
        _ = (m : ℤ) + |M| := by rw [abs_of_nonneg (Int.natCast_nonneg m), abs_neg]
    exact_mod_cast h1
  have hterm_le : ((m : ℝ) + (|M| : ℝ)) ^ d * r ^ m ≤ B := by
    by_cases hm : m < N + 1
    · exact le_trans (Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) + (|M| : ℝ)) ^ d * r ^ j)
        (fun j _ ↦ mul_nonneg (pow_nonneg (by positivity) d) (pow_nonneg hr0.le j))
        (Finset.mem_range.mpr hm)) (le_max_right 1 _)
    · have hdist := hN m (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (pow_nonneg (by positivity) d) (pow_nonneg hr0.le m))] at hdist
      exact le_trans hdist.le (le_max_left _ _)
  calc
    (|k| : ℝ) ^ d * r ^ k
      = ((|k| : ℝ) ^ d * r ^ m) * r ^ (-M) := by
          rw [hkm, zpow_add₀ hr0.ne', zpow_natCast]; ring
    _ ≤ (((m : ℝ) + (|M| : ℝ)) ^ d * r ^ m) * r ^ (-M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) habs_le d) (pow_nonneg hr0.le m)) (zpow_nonneg hr0.le _)
    _ ≤ B * r ^ (-M) := mul_le_mul_of_nonneg_right hterm_le (zpow_nonneg hr0.le _)

/-- **1-Variable Gauge Bound**: Every finite-function term `t : FiniteFuncTerm F` is dominated on
$F^\times$ by a pure power gauge $C |x|_F^{-(\sigma(\chi) + \varepsilon)} \mathbf{1}_{v_F(x) \ge
-M}$
for every $\varepsilon > 0$. -/
theorem norm_finiteFuncTerm_le_gauge {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (t : FiniteFuncTerm F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fˣ,
      ‖t.eval x‖ ≤
        if -t.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd then
          C * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-(t.char.abscissa + ε))
        else 0 := by
  have hq_gt : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := lt_trans zero_lt_one hq_gt
  let r : ℝ := (Nat.card 𝓀[F] : ℝ) ^ (-ε)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq_pos (-ε)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_gt (neg_lt_zero.mpr hε)
  obtain ⟨B, hB0, hB⟩ := exists_bound_int_pow_mul_zpow (d := t.deg) (M := t.cutoff) hr0 hr1
  refine ⟨‖t.coeff‖ * B, mul_nonneg (norm_nonneg _) hB0, fun x ↦ ?_⟩
  rw [FiniteFuncTerm.eval_def]
  split_ifs with hcut
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_intCast, t.char.norm_eval_eq_rpow_abscissa x]
    set k : ℤ := (TauCeti.normalizedValuation F x).toAdd
    have hkx : ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-ε) = r ^ (-k) := by
      rw [TauCeti.normalizedAbsoluteValue_coe]; push_cast
      rw [← Real.rpow_intCast, ← Real.rpow_mul hq_pos.le, ← Real.rpow_intCast,
        ← Real.rpow_mul hq_pos.le]
      congr 1; ring
    have hsplit :
        ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-(t.char.abscissa + ε)) =
        ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-t.char.abscissa) *
          ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-ε) := by
      rw [neg_add, Real.rpow_add]
      exact_mod_cast (TauCeti.normalizedAbsoluteValue F).pos x.ne_zero
    have hpow_k : (|k| : ℝ) ^ t.deg ≤ B * r ^ (-k) := by
      have h1 : (|k| : ℝ) ^ t.deg = ((|k| : ℝ) ^ t.deg * r ^ k) * r ^ (-k) := by
        rw [mul_assoc, ← zpow_add₀ hr0.ne', add_neg_cancel, zpow_zero, mul_one]
      rw [h1]; exact mul_le_mul_of_nonneg_right (hB k hcut) (zpow_pos hr0 (-k)).le
    rw [hsplit, hkx]
    calc
      ‖t.coeff‖ * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-t.char.abscissa) *
          (|(k : ℝ)|) ^ t.deg
        = ‖t.coeff‖ * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-t.char.abscissa) *
            (|k| : ℝ) ^ t.deg := rfl
      _ ≤ ‖t.coeff‖ * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ (-t.char.abscissa) *
            (B * r ^ (-k)) :=
          mul_le_mul_of_nonneg_left hpow_k
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (NNRat.cast_nonneg _) _))
      _ = _ := by ring
  · simp

end SmoothCharsAndGauges

/-! ### Section 4: Exact 1-variable Mellin integral, convergence, and rationality in `RatFunc ℂ` -/

section MellinRationality

/-- Numerator polynomial $A_d(X) \in \mathbb{C}[X]$ for the Eulerian geometric series
$\sum_{n=0}^{\infty} n^d z^n = \frac{A_d(z)}{(1 - z)^{d + 1}}$. -/
noncomputable def eulerSeriesNumPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | d + 1 =>
    Polynomial.X * ∑ j : Fin (d + 1),
      Polynomial.C (Nat.choose (d + 1) j.1 : ℂ) * eulerSeriesNumPoly j.1 *
        (1 - Polynomial.X) ^ (d - j.1)

@[simp, grind =] lemma eulerSeriesNumPoly_zero : eulerSeriesNumPoly 0 = 1 := by
  rw [eulerSeriesNumPoly]

lemma eulerSeriesNumPoly_succ (d : ℕ) :
    eulerSeriesNumPoly (d + 1) =
      Polynomial.X * ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (Nat.choose (d + 1) j : ℂ) * eulerSeriesNumPoly j *
          (1 - Polynomial.X) ^ (d - j) := by
  rw [eulerSeriesNumPoly]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ Polynomial.C (Nat.choose (d + 1) j : ℂ) * eulerSeriesNumPoly j *
      (1 - Polynomial.X) ^ (d - j)) (d + 1)

/-- Exact summation of $\sum_{n=0}^\infty n^d z^n$ for $\|z\| < 1$ via `eulerSeriesNumPoly`. -/
theorem hasSum_natPow_mul_pow (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) ^ d * z ^ n)
      ((eulerSeriesNumPoly d).eval z / (1 - z) ^ (d + 1)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
  rcases d with _ | d
  · simpa [eulerSeriesNumPoly_zero, one_div] using hasSum_geometric_of_norm_lt_one hz
  · have h1z : 1 - z ≠ 0 := fun h ↦
      lt_irrefl (1 : ℝ) (by rw [← sub_eq_zero.mp h, norm_one] at hz; exact hz)
    have hsumm : Summable (fun n : ℕ ↦ (n : ℂ) ^ (d + 1) * z ^ n) := by
      by_cases hz0 : z = 0
      · subst hz0
        exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
          simp [zero_pow (show n ≠ 0 by simpa using hn)]
      · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let ρ : ℝ := (1 + ‖z‖) / 2
        have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
        have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
        obtain ⟨C, _, hC⟩ := exists_bound_int_pow_mul_zpow (d := d + 1) (M := 0)
          (div_pos hnorm_pos hρ0) (by rw [div_lt_one hρ0]; dsimp [ρ]; linarith)
        refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C * ρ ^ n)
          ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left C) fun n ↦ ?_
        rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
        have h1 := hC (n : ℤ) (Int.natCast_nonneg n)
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        simp only [Int.cast_natCast, abs_of_nonneg hnn, zpow_natCast, div_pow] at h1
        have hρn : 0 < ρ ^ n := pow_pos hρ0 n
        have h2 := mul_le_mul_of_nonneg_right h1 hρn.le
        have heq : (n : ℝ) ^ (d + 1) * (‖z‖ ^ n / ρ ^ n) * ρ ^ n = (n : ℝ) ^ (d + 1) * ‖z‖ ^ n := by
          field_simp [hρn.ne']
        linarith
    have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (d + 1) * z ^ (n + 1))
        (∑' n : ℕ, (n : ℂ) ^ (d + 1) * z ^ n) := by
      simpa [Finset.sum_range_one] using
        (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (n : ℂ) ^ (d + 1) * z ^ n)).mpr hsumm.hasSum
    have hdiff : HasSum
        (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) ^ (d + 1) - (n : ℂ) ^ (d + 1)) * z ^ (n + 1))
        ((1 - z) * ∑' n : ℕ, (n : ℂ) ^ (d + 1) * z ^ n) := by
      have hmul_z : HasSum (fun n : ℕ ↦ (n : ℂ) ^ (d + 1) * z ^ (n + 1))
          (z * ∑' n : ℕ, (n : ℂ) ^ (d + 1) * z ^ n) :=
        (hsumm.hasSum.mul_left z).congr_fun fun n ↦ by rw [pow_succ]; ring
      have h1 := hshift.sub hmul_z
      have h2 : (∑' n : ℕ, (n : ℂ) ^ (d + 1) * z ^ n) - z * (∑' n : ℕ, (n : ℂ) ^ (d + 1) * z ^ n) =
          (1 - z) * ∑' n : ℕ, (n : ℂ) ^ (d + 1) * z ^ n := by ring
      rw [h2] at h1
      exact h1.congr_fun fun _ ↦ by ring
    have hbinom : ∀ n : ℕ,
        (((n + 1 : ℕ) : ℂ) ^ (d + 1) - (n : ℂ) ^ (d + 1)) * z ^ (n + 1) =
        ∑ j ∈ Finset.range (d + 1), (Nat.choose (d + 1) j : ℂ) * z * ((n : ℂ) ^ j * z ^ n) := by
      intro n
      have hexp := add_pow (n : ℂ) 1 (d + 1)
      rw [Finset.sum_range_succ] at hexp
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hexp
      have hsub : (((n + 1 : ℕ) : ℂ) ^ (d + 1) - (n : ℂ) ^ (d + 1)) =
          ∑ j ∈ Finset.range (d + 1), (n : ℂ) ^ j * (Nat.choose (d + 1) j : ℂ) := by
        push_cast; rw [hexp]; ring
      rw [hsub, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
    have hrhs : HasSum
        (fun n : ℕ ↦ ∑ j ∈ Finset.range (d + 1),
          (Nat.choose (d + 1) j : ℂ) * z * ((n : ℂ) ^ j * z ^ n))
        (∑ j ∈ Finset.range (d + 1), (Nat.choose (d + 1) j : ℂ) * z *
          ((eulerSeriesNumPoly j).eval z / (1 - z) ^ (j + 1))) :=
      hasSum_sum fun j hj ↦ (ih j (Finset.mem_range.mp hj)).mul_left _
    have heq_sum := (hdiff.congr_fun fun n ↦ (hbinom n).symm).unique hrhs
    have heval :
        (∑ j ∈ Finset.range (d + 1), (Nat.choose (d + 1) j : ℂ) * z *
          ((eulerSeriesNumPoly j).eval z / (1 - z) ^ (j + 1))) / (1 - z) =
        (eulerSeriesNumPoly (d + 1)).eval z / (1 - z) ^ (d + 2) := by
      rw [eulerSeriesNumPoly_succ, Polynomial.eval_mul, Polynomial.eval_X,
        ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_split : (1 - z) ^ (d + 2) = (1 - z) ^ (j + 1) * (1 - z) ^ (d - j) * (1 - z) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [hpow_split]; field_simp [h1z]
    rw [← show (∑' n : ℕ, (n : ℂ) ^ (d + 1) * z ^ n) =
        (eulerSeriesNumPoly (d + 1)).eval z / (1 - z) ^ (d + 2) by
      rw [← heval, ← heq_sum, mul_div_cancel_left₀ _ h1z]]
    exact hsumm.hasSum

theorem evalRatFunc_div_algebraMap {p q : Polynomial ℂ} {z : ℂ} (hq : q.eval z ≠ 0) :
    evalRatFunc (algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q) z = p.eval z / q.eval z := by
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  set x : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) q
  have hrel : x.num * q = p * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have hdvd : x.denom ∣ q := (RatFunc.denom_dvd hq0).mpr ⟨p, rfl⟩
  have hxd_ne : x.denom.eval z ≠ 0 := fun h0 ↦ by
    rcases hdvd with ⟨r, hr⟩; exact hq (by rw [hr, Polynomial.eval_mul, h0, zero_mul])
  have hev := congrArg (Polynomial.eval z) hrel
  simp only [Polynomial.eval_mul] at hev
  rw [evalRatFunc_def, div_eq_div_iff hxd_ne hq]; exact hev

theorem evalRatFunc_add {f g : RatFunc ℂ} {z : ℂ}
    (hf : f.denom.eval z ≠ 0) (hg : g.denom.eval z ≠ 0) :
    evalRatFunc (f + g) z = evalRatFunc f z + evalRatFunc g z := by
  have hfd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hgd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hfg : f + g = algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.num * g.denom + f.denom * g.num) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ hfd hgd, ← map_mul, ← map_mul, ← map_add, ← map_mul]
  rw [hfg, evalRatFunc_div_algebraMap (by rw [Polynomial.eval_mul]; exact mul_ne_zero hf hg)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, evalRatFunc_def]; field_simp [hf, hg]

theorem evalRatFunc_mul {f g : RatFunc ℂ} {z : ℂ}
    (hf : f.denom.eval z ≠ 0) (hg : g.denom.eval z ≠ 0) :
    evalRatFunc (f * g) z = evalRatFunc f z * evalRatFunc g z := by
  have hfg : f * g = algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.num * g.num) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  rw [hfg, evalRatFunc_div_algebraMap (by rw [Polynomial.eval_mul]; exact mul_ne_zero hf hg)]
  simp only [Polynomial.eval_mul, evalRatFunc_def]; ring

theorem evalRatFunc_smul {c : ℂ} {f : RatFunc ℂ} {z : ℂ} (hf : f.denom.eval z ≠ 0) :
    evalRatFunc (RatFunc.C c * f) z = c * evalRatFunc f z := by
  rw [evalRatFunc_mul (by simp [RatFunc.denom_C]) hf, ← RatFunc.algebraMap_C,
    evalRatFunc_algebraMap, Polynomial.eval_C]

theorem denom_eval_ne_zero_of_dvd {f : RatFunc ℂ} {D : Polynomial ℂ} {z : ℂ}
    (hdvd : f.denom ∣ D) (hD : D.eval z ≠ 0) : f.denom.eval z ≠ 0 := fun h0 ↦ by
  rcases hdvd with ⟨r, hr⟩; exact hD (by rw [hr, Polynomial.eval_mul, h0, zero_mul])

/-- **Uniqueness of Rational Functions from Half-Plane Values**:
If two rational functions $f, g \in \mathbb{C}(X)$ agree at $X = q^{-s}$ ($q > 1$) for all
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > s_0$, then $f = g$ in `RatFunc ℂ`. -/
theorem ratFunc_eq_of_eval_eq_rightHalfPlane {q : ℝ} (hq : 1 < q) (s₀ : ℝ) {f g : RatFunc ℂ}
    (heq : ∀ s : ℂ, s₀ < s.re →
      evalRatFunc f ((q : ℂ) ^ (-s)) = evalRatFunc g ((q : ℂ) ^ (-s))) : f = g := by
  let P : Polynomial ℂ := f.num * g.denom - g.num * f.denom
  have hq0 : (0 : ℝ) < q := lt_trans zero_lt_one hq
  let pts : ℕ → ℂ := fun n ↦ ((q ^ (-(s₀ + (n : ℝ) + 1)) : ℝ) : ℂ)
  have hpts_inj : Function.Injective pts := fun m n hmn ↦ by
    have hlog := congrArg Real.log (Complex.ofReal_injective hmn)
    rw [Real.log_rpow hq0, Real.log_rpow hq0] at hlog
    have hlin : -(s₀ + (m : ℝ) + 1) = -(s₀ + (n : ℝ) + 1) :=
      mul_right_cancel₀ (Real.log_pos hq).ne' hlog
    exact Nat.cast_injective (show (m : ℝ) = (n : ℝ) by linarith)
  have hinf := (Set.infinite_range_of_injective hpts_inj).sdiff
    (Finset.finite_toSet (f.denom.roots.toFinset ∪ g.denom.roots.toFinset))
  have hP0 : P = 0 := by
    by_contra hPne
    have hsub : Set.range pts \ ((f.denom.roots.toFinset ∪ g.denom.roots.toFinset : Finset ℂ) :
        Set ℂ) ⊆ (P.roots.toFinset : Set ℂ) := by
      rintro z ⟨⟨n, rfl⟩, hnot⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
        Polynomial.IsRoot]
      simp only [Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset,
        Polynomial.mem_roots (RatFunc.denom_ne_zero f),
        Polynomial.mem_roots (RatFunc.denom_ne_zero g), Polynomial.IsRoot, not_or] at hnot
      let s : ℂ := ((s₀ + (n : ℝ) + 1 : ℝ) : ℂ)
      have hcpow : (q : ℂ) ^ (-s) = pts n := by
        simp only [s, pts, ← Complex.ofReal_neg]; exact (Complex.ofReal_cpow hq0.le _).symm
      have hev := heq s (by simp [s]; linarith)
      rw [hcpow, evalRatFunc_def, evalRatFunc_def, div_eq_div_iff hnot.1 hnot.2] at hev
      simpa [P] using sub_eq_zero.mpr hev
    exact hinf ((Finset.finite_toSet _).subset hsub)
  rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)), ← map_mul, ← map_mul,
    sub_eq_zero.mp hP0]

/-- Rational function in $\mathbb{C}(X)$ representing the shifted Euler sum
$\sum_{r = -M}^\infty r^d (\alpha X)^r$. -/
noncomputable def shiftedEulerRatFunc (d : ℕ) (M : ℤ) (α : ℂ) : RatFunc ℂ :=
  let αX : Polynomial ℂ := Polynomial.C α * Polynomial.X
  (RatFunc.C α * RatFunc.X) ^ (-M) * ∑ j ∈ Finset.range (d + 1),
    RatFunc.C ((Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j)) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) ((eulerSeriesNumPoly j).comp αX) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) ((1 - αX) ^ (j + 1)))

/-- Canonical Mellin rational function in $\mathbb{C}(X)$ of `t : FiniteFuncTerm F`. -/
noncomputable def mellinRatFunc {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (t : FiniteFuncTerm F) : RatFunc ℂ :=
  by
    classical
    exact if t.char.IsUnramified then
      RatFunc.C t.coeff * shiftedEulerRatFunc t.deg t.cutoff (t.char.frobParam : ℂ)
    else 0

theorem mellinRatFunc_of_isUnramified {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {t : FiniteFuncTerm F}
    (h : t.char.IsUnramified) :
    mellinRatFunc t =
      RatFunc.C t.coeff * shiftedEulerRatFunc t.deg t.cutoff (t.char.frobParam : ℂ) := by
  unfold mellinRatFunc; simp only [h, ↓reduceIte]

theorem mellinRatFunc_of_not_isUnramified {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {t : FiniteFuncTerm F}
    (h : ¬ t.char.IsUnramified) : mellinRatFunc t = 0 := by
  unfold mellinRatFunc; simp only [h, ↓reduceIte]

theorem mellinRatFunc_deg_zero_cutoff_zero {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (c : ℂ) (χ : SmoothMulChar F)
    (hχ : χ.IsUnramified) :
    mellinRatFunc ⟨c, χ, 0, 0⟩ =
      RatFunc.C c / algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (1 - Polynomial.C (χ.frobParam : ℂ) * Polynomial.X) := by
  rw [mellinRatFunc_of_isUnramified hχ]
  simp [shiftedEulerRatFunc, div_eq_mul_inv]

/-- Explicit denominator clearing for `shiftedEulerRatFunc`: multiplying by
$X^{\max(M, 0)} (1 - \alpha X)^{d + 1}$ yields a polynomial in $\mathbb{C}[X]$. -/
theorem shiftedEulerRatFunc_mul_denom_mem_poly (d : ℕ) (M : ℤ) {α : ℂ} (_hα : α ≠ 0) :
    ∃ p : Polynomial ℂ,
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
          (Polynomial.X ^ M.toNat * (1 - Polynomial.C α * Polynomial.X) ^ (d + 1)) *
        shiftedEulerRatFunc d M α = algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
  let αX : Polynomial ℂ := Polynomial.C α * Polynomial.X
  have h1αX : (1 - αX) ≠ 0 := fun h ↦ by
    have h0 := congrArg (Polynomial.eval 0) h; simp [αX] at h0
  have hshift_poly : ∃ q : Polynomial ℂ,
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ M.toNat) *
        (RatFunc.C α * RatFunc.X) ^ (-M) = algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
    by_cases hM : 0 ≤ M
    · refine ⟨Polynomial.C (α ^ (-M)), ?_⟩
      have hXeq : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ M.toNat) =
          (RatFunc.X : RatFunc ℂ) ^ M := by
        rw [map_pow, RatFunc.algebraMap_X, ← zpow_natCast, Int.toNat_of_nonneg hM]
      rw [hXeq, mul_zpow, ← mul_assoc, mul_comm ((RatFunc.X : RatFunc ℂ) ^ M), mul_assoc,
        ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, mul_one,
        ← map_zpow₀ RatFunc.C, ← RatFunc.algebraMap_C]
    · have hneg : 0 ≤ -M := by omega
      refine ⟨(Polynomial.C α * Polynomial.X) ^ (-M).toNat, ?_⟩
      rw [Int.toNat_eq_zero.mpr (by omega), pow_zero, map_one, one_mul, map_pow, map_mul,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← zpow_natCast, Int.toNat_of_nonneg hneg]
  obtain ⟨q, hq⟩ := hshift_poly
  let numSum : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j)) *
      (eulerSeriesNumPoly j).comp αX * (1 - αX) ^ (d - j)
  refine ⟨q * numSum, ?_⟩
  rw [map_mul, map_mul, ← hq]
  let S_rat : RatFunc ℂ := ∑ j ∈ Finset.range (d + 1),
    RatFunc.C ((Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j)) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) ((eulerSeriesNumPoly j).comp αX) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) ((1 - αX) ^ (j + 1)))
  change (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ M.toNat) *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) ((1 - αX) ^ (d + 1))) *
    ((RatFunc.C α * RatFunc.X) ^ (-M) * S_rat) = _
  rw [show (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ M.toNat) *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) ((1 - αX) ^ (d + 1))) *
      ((RatFunc.C α * RatFunc.X) ^ (-M) * S_rat) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ M.toNat) *
        (RatFunc.C α * RatFunc.X) ^ (-M)) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) ((1 - αX) ^ (d + 1)) * S_rat) by ring]
  congr 1
  dsimp only [S_rat, numSum]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (1 - αX) ^ (d + 1) = (1 - αX) ^ (j + 1) * (1 - αX) ^ (d - j) := by
    rw [← pow_add]; congr 1; omega
  have hne := RatFunc.algebraMap_ne_zero (pow_ne_zero (j + 1) h1αX)
  rw [hpow, ← RatFunc.algebraMap_C, map_mul]
  field_simp [hne]
  simp only [← map_mul]; congr 1; ring

theorem shiftedEulerRatFunc_denom_eval_ne_zero (d : ℕ) (M : ℤ) {α z : ℂ}
    (hα : α ≠ 0) (hz : z ≠ 0) (h1αz : 1 - α * z ≠ 0) :
    (shiftedEulerRatFunc d M α).denom.eval z ≠ 0 := by
  obtain ⟨p, hp⟩ := shiftedEulerRatFunc_mul_denom_mem_poly d M hα
  let D : Polynomial ℂ := Polynomial.X ^ M.toNat * (1 - Polynomial.C α * Polynomial.X) ^ (d + 1)
  have hD_eval : D.eval z ≠ 0 := by simp [D, hz, h1αz]
  have hD_ne0 : D ≠ 0 := fun h ↦ hD_eval (by simp [h])
  exact denom_eval_ne_zero_of_dvd
    ((RatFunc.denom_dvd hD_ne0).mpr ⟨p, by
      rw [eq_div_iff (RatFunc.algebraMap_ne_zero hD_ne0), mul_comm, hp]⟩) hD_eval

/-- Evaluation of `shiftedEulerRatFunc d M α` at $z \in \mathbb{C}^\times$ with $\|\alpha z\| < 1$
equals $\sum_{k=0}^\infty (k - M)^d (\alpha z)^{k - M}$. -/
theorem evalRatFunc_shiftedEulerRatFunc (d : ℕ) (M : ℤ) {α z : ℂ}
    (hα : α ≠ 0) (hz : z ≠ 0) (hnorm : ‖α * z‖ < 1) :
    HasSum (fun k : ℕ ↦ (((k : ℤ) - M : ℤ) : ℂ) ^ d * (α * z) ^ ((k : ℤ) - M))
      (evalRatFunc (shiftedEulerRatFunc d M α) z) := by
  have h1αz : 1 - α * z ≠ 0 := fun h ↦
    lt_irrefl (1 : ℝ) (by rw [← sub_eq_zero.mp h, norm_one] at hnorm; exact hnorm)
  let D₁ : Polynomial ℂ := (1 - Polynomial.C α * Polynomial.X) ^ (d + 1)
  let N₁ : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j)) *
      (eulerSeriesNumPoly j).comp (Polynomial.C α * Polynomial.X) *
      (1 - Polynomial.C α * Polynomial.X) ^ (d - j)
  have hD₁_eval : D₁.eval z ≠ 0 := by simp [D₁, h1αz]
  have hD₁_ne0 : D₁ ≠ 0 := fun h ↦ hD₁_eval (by simp [h])
  have hsum_eq :
      (∑ j ∈ Finset.range (d + 1),
        RatFunc.C ((Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j)) *
          (algebraMap (Polynomial ℂ) (RatFunc ℂ)
              ((eulerSeriesNumPoly j).comp (Polynomial.C α * Polynomial.X)) /
            algebraMap (Polynomial ℂ) (RatFunc ℂ)
              ((1 - Polynomial.C α * Polynomial.X) ^ (j + 1)))) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) N₁ / algebraMap (Polynomial ℂ) (RatFunc ℂ) D₁ := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hD₁_ne0), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : D₁ = (1 - Polynomial.C α * Polynomial.X) ^ (j + 1) *
        (1 - Polynomial.C α * Polynomial.X) ^ (d - j) := by
      dsimp [D₁]; rw [← pow_add]; congr 1; omega
    have h1_ne : (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) ≠ 0 := fun h ↦ h1αz (by
      have hv := congrArg (Polynomial.eval z) h
      simpa only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero] using hv)
    have hne := RatFunc.algebraMap_ne_zero (pow_ne_zero (j + 1) h1_ne)
    rw [hpow, ← RatFunc.algebraMap_C, map_mul, map_mul]
    field_simp [hne]
    simp only [← map_mul]; congr 1; ring
  have hshift_eq : (RatFunc.C α * RatFunc.X) ^ (-M) =
      if 0 ≤ M then
        algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) ((Polynomial.C α * Polynomial.X) ^ M.toNat)
      else algebraMap (Polynomial ℂ) (RatFunc ℂ) ((Polynomial.C α * Polynomial.X) ^ (-M).toNat)
        := by
    split_ifs with hM
    · rw [map_one, map_pow, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        ← zpow_natCast, Int.toNat_of_nonneg hM, one_div, zpow_neg]
    · rw [map_pow, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← zpow_natCast,
        Int.toNat_of_nonneg (by omega)]
  have hshift_eval : evalRatFunc ((RatFunc.C α * RatFunc.X) ^ (-M)) z = (α * z) ^ (-M) := by
    rw [hshift_eq]; split_ifs with hM
    · rw [evalRatFunc_div_algebraMap (by simp [hα, hz])]
      simp [← zpow_natCast, Int.toNat_of_nonneg hM]
    · rw [evalRatFunc_algebraMap]; simp [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -M)]
  have hdenom1 : ((RatFunc.C α * RatFunc.X) ^ (-M)).denom.eval z ≠ 0 := by
    rw [hshift_eq]; split_ifs with hM
    · exact denom_eval_ne_zero_of_dvd ((RatFunc.denom_dvd (pow_ne_zero _
        (mul_ne_zero (Polynomial.C_ne_zero.mpr hα) Polynomial.X_ne_zero))).mpr ⟨1, rfl⟩)
        (by simp [hα, hz])
    · rw [RatFunc.denom_algebraMap, Polynomial.eval_one]; exact one_ne_zero
  have hdenom2 : (algebraMap (Polynomial ℂ) (RatFunc ℂ) N₁ /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) D₁).denom.eval z ≠ 0 :=
    denom_eval_ne_zero_of_dvd ((RatFunc.denom_dvd hD₁_ne0).mpr ⟨N₁, rfl⟩) hD₁_eval
  have heval_eq : evalRatFunc (shiftedEulerRatFunc d M α) z =
      (α * z) ^ (-M) * ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j) *
          ((eulerSeriesNumPoly j).eval (α * z) / (1 - α * z) ^ (j + 1)) := by
    dsimp only [shiftedEulerRatFunc]
    rw [hsum_eq, evalRatFunc_mul hdenom1 hdenom2, hshift_eval, evalRatFunc_div_algebraMap hD₁_eval]
    congr 1
    have hN₁_eval : N₁.eval z = ∑ j ∈ Finset.range (d + 1),
        ((Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j)) *
          (eulerSeriesNumPoly j).eval (α * z) * (1 - α * z) ^ (d - j) := by
      dsimp only [N₁]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.eval_comp]
    rw [hN₁_eval, Finset.sum_div]
    simp only [D₁, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (1 - α * z) ^ (d + 1) = (1 - α * z) ^ (j + 1) * (1 - α * z) ^ (d - j) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [h1αz]
  rw [heval_eq]
  have hsum : HasSum
      (fun k : ℕ ↦ ∑ j ∈ Finset.range (d + 1),
        (α * z) ^ (-M) * ((Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j)) *
          ((k : ℂ) ^ j * (α * z) ^ k))
      ((α * z) ^ (-M) * ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j) *
          ((eulerSeriesNumPoly j).eval (α * z) / (1 - α * z) ^ (j + 1))) := by
    rw [Finset.mul_sum]
    refine hasSum_sum fun j _ ↦ by
      simpa only [mul_assoc] using
        ((hasSum_natPow_mul_pow j hnorm).mul_left
          ((Nat.choose d j : ℂ) * ((-M : ℤ) : ℂ) ^ (d - j))).mul_left ((α * z) ^ (-M))
  refine hsum.congr_fun fun k ↦ ?_
  have hpow_z : (α * z) ^ ((k : ℤ) - M) = (α * z) ^ (-M) * (α * z) ^ k := by
    rw [sub_eq_add_neg, zpow_add₀ (mul_ne_zero hα hz), zpow_natCast, mul_comm]
  have hbin : (((k : ℤ) - M : ℤ) : ℂ) ^ d =
      ∑ j ∈ Finset.range (d + 1),
        (k : ℂ) ^ j * ((-M : ℤ) : ℂ) ^ (d - j) * (Nat.choose d j : ℂ) := by
    have := add_pow (k : ℂ) ((-M : ℤ) : ℂ) d; push_cast at this ⊢
    simpa [sub_eq_add_neg] using this
  rw [hpow_z, hbin, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Valuation shell $\{x \in F^\times \mid v_F(x) = r\}$. -/
@[expose] def valuationUnitShell (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℤ) : Set Fˣ :=
  {x : Fˣ | (TauCeti.normalizedValuation F x).toAdd = r}

private theorem valuationUnitShell_eq_mul_unitFiltration {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℤ) :
    valuationUnitShell F r =
      (fun u : Fˣ ↦ SmoothMulChar.uniformizer F ^ r * u) ''
        (TauCeti.unitFiltration F 0 : Set Fˣ) := by
  let ϖ := SmoothMulChar.uniformizer F
  have hϖ := SmoothMulChar.normalizedValuation_uniformizer F
  ext x
  simp only [valuationUnitShell, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hx
    refine ⟨x * ϖ ^ (-r), ?_, ?_⟩
    · have hu := mul_zpow_neg_mem_unitFiltration_zero hϖ x; rwa [hx] at hu
    · change ϖ ^ r * (x * ϖ ^ (-r)) = x
      rw [mul_comm (ϖ ^ r), mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  · rintro ⟨u, hu, rfl⟩
    have hu1 : TauCeti.normalizedValuation F u = 1 := by
      rw [← MonoidHom.mem_ker, TauCeti.ker_normalizedValuation]; exact hu
    simp [map_mul, map_zpow, hϖ, hu1]

private theorem isOpen_valuationUnitShell {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℤ) :
    IsOpen (valuationUnitShell F r) := by
  rw [valuationUnitShell_eq_mul_unitFiltration]
  exact (Homeomorph.mulLeft (SmoothMulChar.uniformizer F ^ r)).isOpenMap _
    (TauCeti.isOpen_unitFiltration 0)

private theorem setIntegral_valuationUnitShell_eq_mul {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] (χ : SmoothMulChar F) (r : ℤ) :
    ∫ x in valuationUnitShell F r, χ.eval x ∂(localMulHaar F) =
      (χ.frobParam : ℂ) ^ r *
        ∫ u in (TauCeti.unitFiltration F 0 : Set Fˣ), χ.eval u ∂(localMulHaar F) := by
  let ϖ := SmoothMulChar.uniformizer F
  have hinv := MeasureTheory.integral_mul_left_eq_self
    (μ := localMulHaar F)
    (f := (valuationUnitShell F r).indicator χ.eval) (ϖ ^ r)
  rw [MeasureTheory.integral_indicator (isOpen_valuationUnitShell r).measurableSet] at hinv
  rw [← hinv]
  have hind :
      (fun x : Fˣ ↦ (valuationUnitShell F r).indicator χ.eval (ϖ ^ r * x)) =
      (TauCeti.unitFiltration F 0 : Set Fˣ).indicator (fun x ↦ χ.eval (ϖ ^ r) * χ.eval x) := by
    ext x
    have hmem_iff : ϖ ^ r * x ∈ valuationUnitShell F r ↔ x ∈ TauCeti.unitFiltration F 0 := by
      rw [valuationUnitShell_eq_mul_unitFiltration]
      simp only [Set.mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [← mul_left_cancel heq], fun hx ↦ ⟨x, hx, rfl⟩⟩
    by_cases hx : x ∈ (TauCeti.unitFiltration F 0 : Set Fˣ)
    · rw [Set.indicator_of_mem (hmem_iff.mpr hx), Set.indicator_of_mem hx, SmoothMulChar.eval_mul]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hx), Set.indicator_of_notMem hx]
  rw [hind, MeasureTheory.integral_indicator (TauCeti.isOpen_unitFiltration 0).measurableSet,
    MeasureTheory.integral_const_mul, SmoothMulChar.eval_zpow]
  rfl

private theorem cpow_natCard_zpow {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : ℂ) (r : ℤ) :
    ((Nat.card 𝓀[F] : ℂ) ^ a) ^ r = (Nat.card 𝓀[F] : ℂ) ^ (a * (r : ℂ)) := by
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_int_mul]
  congr 1; ring

theorem cpow_natCard_pow {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : ℂ) (k : ℕ) :
    ((Nat.card 𝓀[F] : ℂ) ^ a) ^ k = (Nat.card 𝓀[F] : ℂ) ^ (a * (k : ℂ)) := by
  have h := cpow_natCard_zpow (F := F) a (k : ℤ)
  simpa only [zpow_natCast, Int.cast_natCast] using h

private theorem cpow_abs_eq_zpow_q {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (x : Fˣ) (s : ℂ) :
    ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s =
      ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (TauCeti.normalizedValuation F x).toAdd := by
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.card_pos (α := 𝓀[F]))
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  rw [TauCeti.normalizedAbsoluteValue_coe, cpow_natCard_zpow]
  push_cast
  rw [Complex.cpow_def_of_ne_zero hq_ne]
  have hpos_r : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) ^ (-(TauCeti.normalizedValuation F x).toAdd) :=
    zpow_pos hq_pos _
  rw [show ((Nat.card 𝓀[F] : ℂ) ^ (-(TauCeti.normalizedValuation F x).toAdd)) =
      (((Nat.card 𝓀[F] : ℝ) ^ (-(TauCeti.normalizedValuation F x).toAdd) : ℝ) : ℂ) by
        push_cast; rfl]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos_r.ne')]
  rw [← Complex.ofReal_log hpos_r.le, Real.log_zpow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hq_pos.le]
  congr 1; push_cast; ring

/-- **1-Variable Mellin Integrability**: For every finite-function term `t : FiniteFuncTerm F`,
the Mellin integrand $x \mapsto t(x) |x|_F^s$ is integrable on $F^\times$ against
`localMulHaar F` whenever $\mathrm{Re}(s) > \sigma(t.\mathrm{char})$. -/
theorem integrable_mellin_finiteFuncTerm {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] (t : FiniteFuncTerm F) {s : ℂ}
    (hs : t.char.abscissa < s.re) :
    Integrable
      (fun x : Fˣ ↦ t.eval x * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s)
      (localMulHaar F) := by
  let f : Fˣ → ℂ := fun x ↦ t.eval x * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s
  have hq_gt : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := lt_trans zero_lt_one hq_gt
  have hmeas : AEStronglyMeasurable f (localMulHaar F) := by
    refine Continuous.aestronglyMeasurable ?_
    have hcont_t : Continuous t.eval := by
      rw [continuous_iff_continuousAt]
      intro x
      set r := (TauCeti.normalizedValuation F x).toAdd
      have hx_mem : x ∈ valuationUnitShell F r := rfl
      have hopen : valuationUnitShell F r ∈ 𝓝 x := (isOpen_valuationUnitShell r).mem_nhds hx_mem
      let g : Fˣ → ℂ := fun y ↦
        if -t.cutoff ≤ r then t.coeff * t.char.eval y * (r : ℂ) ^ t.deg else 0
      have hg : ContinuousAt g x := by
        dsimp only [g]; split_ifs
        · exact ((continuous_const.mul t.char.continuous_eval).mul continuous_const).continuousAt
        · exact continuousAt_const
      refine hg.congr (Filter.eventually_of_mem hopen fun y hy ↦ ?_)
      rw [FiniteFuncTerm.eval_def, hy]
    have hcont_abs : Continuous (fun x : Fˣ ↦
        ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s) := by
      rw [continuous_iff_continuousAt]
      intro x
      set r := (TauCeti.normalizedValuation F x).toAdd
      have hx_mem : x ∈ valuationUnitShell F r := rfl
      have hconst_at : ContinuousAt
          (fun _ : Fˣ ↦ ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s) x :=
        continuousAt_const
      refine hconst_at.congr
        (Filter.eventually_of_mem ((isOpen_valuationUnitShell r).mem_nhds hx_mem) fun y hy ↦ ?_)
      change ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s =
        ((TauCeti.normalizedAbsoluteValue F (y : F) : ℝ) : ℂ) ^ s
      rw [TauCeti.normalizedAbsoluteValue_coe x, TauCeti.normalizedAbsoluteValue_coe y, hy]
    exact hcont_t.mul hcont_abs
  let ε : ℝ := (s.re - t.char.abscissa) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, _, hC⟩ := norm_finiteFuncTerm_le_gauge t hε
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  let S : ℕ → Set Fˣ := fun k ↦ valuationUnitShell F ((k : ℤ) - t.cutoff)
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ (isOpen_valuationUnitShell _).measurableSet
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun a b hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x ha hb
    have h1 : (a : ℤ) - t.cutoff = (b : ℤ) - t.cutoff := ha.symm.trans hb
    exact hab (Int.ofNat.inj (by omega))
  have hle_sum : ∫⁻ x : Fˣ, ENNReal.ofReal ‖f x‖ ∂(localMulHaar F) =
      ∑' k : ℕ, ∫⁻ x in S k, ENNReal.ofReal ‖f x‖ ∂(localMulHaar F) := by
    rw [← MeasureTheory.lintegral_iUnion hS_meas hS_disj,
      ← MeasureTheory.lintegral_indicator (MeasurableSet.iUnion hS_meas)]
    refine MeasureTheory.lintegral_congr fun x ↦ ?_
    by_cases hx : -t.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd
    · have hmem : x ∈ ⋃ k, S k := Set.mem_iUnion.mpr
        ⟨((TauCeti.normalizedValuation F x).toAdd + t.cutoff).toNat, by
          change (TauCeti.normalizedValuation F x).toAdd = _; omega⟩
      simp [Set.indicator_of_mem hmem]
    · have hnot : x ∉ ⋃ k, S k := by
        simp only [Set.mem_iUnion, S, valuationUnitShell, Set.mem_ofPred_eq, not_exists]
        intro k hk; omega
      simp [Set.indicator_of_notMem hnot, f, FiniteFuncTerm.eval_def, hx]
  rw [hle_sum]
  let r : ℝ := (Nat.card 𝓀[F] : ℝ) ^ (-ε)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq_pos (-ε)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_gt (neg_lt_zero.mpr hε)
  have hshell_le : ∀ k : ℕ,
      ∫⁻ x in S k, ENNReal.ofReal ‖f x‖ ∂(localMulHaar F) ≤
        ENNReal.ofReal (C * r ^ (-t.cutoff) * r ^ k) := fun k ↦ by
    calc
      ∫⁻ x in S k, ENNReal.ofReal ‖f x‖ ∂(localMulHaar F)
        ≤ ∫⁻ _ in S k, ENNReal.ofReal (C * r ^ (-t.cutoff) * r ^ k) ∂(localMulHaar F) := by
          refine MeasureTheory.setLIntegral_mono' (hS_meas k) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hcut : -t.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd := by
            have : (TauCeti.normalizedValuation F x).toAdd = (k : ℤ) - t.cutoff := hx; omega
          have hpos : (0 : ℝ) < ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) := by
            exact_mod_cast (TauCeti.normalizedAbsoluteValue F).pos x.ne_zero
          have hfx : ‖f x‖ = ‖t.eval x‖ *
              ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ s.re := by
            simp only [f, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos s]
          have hgauge := hC x; simp only [hcut, ↓reduceIte] at hgauge
          rw [hfx]
          calc
            ‖t.eval x‖ * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ s.re
              ≤ C * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^
                    (-(t.char.abscissa + ε)) *
                  ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ s.re :=
                mul_le_mul_of_nonneg_right hgauge (Real.rpow_nonneg hpos.le _)
            _ = C * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) ^ ε := by
                rw [mul_assoc, ← Real.rpow_add hpos]; congr 2; dsimp [ε]; ring
            _ = C * r ^ (-t.cutoff) * r ^ k := by
                rw [TauCeti.normalizedAbsoluteValue_coe, hx]; push_cast
                rw [← Real.rpow_intCast, ← Real.rpow_mul hq_pos.le, mul_assoc, ← zpow_natCast,
                  ← zpow_add₀ hr0.ne']
                dsimp [r]; rw [← Real.rpow_intCast,
                  ← Real.rpow_mul hq_pos.le]; congr 2; push_cast; ring
      _ = ENNReal.ofReal (C * r ^ (-t.cutoff) * r ^ k) := by
          rw [MeasureTheory.setLIntegral_const]
          change ENNReal.ofReal (C * r ^ (-t.cutoff) * r ^ k) *
            localMulHaar F
              {u : Fˣ | (TauCeti.normalizedValuation F u).toAdd = (k : ℤ) - t.cutoff} = _
          rw [localMulHaar_setOf_toAdd_eq, mul_one]
  calc
    ∑' k : ℕ, ∫⁻ x in S k, ENNReal.ofReal ‖f x‖ ∂(localMulHaar F)
      ≤ ∑' k : ℕ, ENNReal.ofReal (C * r ^ (-t.cutoff) * r ^ k) :=
        tsum_le_tsum hshell_le
    _ = ENNReal.ofReal (∑' k : ℕ, C * r ^ (-t.cutoff) * r ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left _)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private theorem norm_frobParam_mul_q_cpow_lt_one {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (χ : SmoothMulChar F) {w : ℂ}
    (hw : χ.abscissa < w.re) :
    ‖(χ.frobParam : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-w)‖ < 1 := by
  have hq_gt : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := lt_trans zero_lt_one hq_gt
  have hnorm_q : ‖(Nat.card 𝓀[F] : ℂ) ^ (-w)‖ = (Nat.card 𝓀[F] : ℝ) ^ (-w.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-w), Complex.neg_re]
  rw [norm_mul, hnorm_q]
  have hα_pos : 0 < ‖(χ.frobParam : ℂ)‖ := norm_pos_iff.mpr χ.frobParam.ne_zero
  rw [← Real.exp_log hα_pos, Real.rpow_def_of_pos hq_pos, ← Real.exp_add, Real.exp_lt_one_iff]
  have hlog_pos : 0 < Real.log (Nat.card 𝓀[F] : ℝ) := Real.log_pos hq_gt
  have hlt := mul_lt_mul_of_pos_right hw hlog_pos
  have habs : χ.abscissa * Real.log (Nat.card 𝓀[F] : ℝ) = Real.log ‖(χ.frobParam : ℂ)‖ :=
    div_mul_cancel₀ _ hlog_pos.ne'
  linarith

theorem mellinRatFunc_denom_eval_ne_zero {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (t : FiniteFuncTerm F) {w : ℂ}
    (hw : t.char.abscissa < w.re) :
    (mellinRatFunc t).denom.eval ((Nat.card 𝓀[F] : ℂ) ^ (-w)) ≠ 0 := by
  by_cases hχ : t.char.IsUnramified
  · rw [mellinRatFunc_of_isUnramified hχ]
    have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
    have hw_ne : (Nat.card 𝓀[F] : ℂ) ^ (-w) ≠ 0 :=
      (Complex.cpow_def_of_ne_zero hq_ne (-w)) ▸ Complex.exp_ne_zero _
    have hnorm := norm_frobParam_mul_q_cpow_lt_one t.char hw
    have h1_ne : 1 - (t.char.frobParam : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-w) ≠ 0 := fun h ↦
      lt_irrefl (1 : ℝ) (by rw [← sub_eq_zero.mp h, norm_one] at hnorm; exact hnorm)
    have hsd := shiftedEulerRatFunc_denom_eval_ne_zero t.deg t.cutoff t.char.frobParam.ne_zero
      hw_ne h1_ne
    exact denom_eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd _ _)
      (by rw [Polynomial.eval_mul, RatFunc.denom_C, Polynomial.eval_one, one_mul]; exact hsd)
  · rw [mellinRatFunc_of_not_isUnramified hχ]; simp

/-- **1-Variable Mellin Rationality Theorem**: For every finite-function term `t : FiniteFuncTerm F`
and every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \sigma(t.\mathrm{char})$, the Mellin integral
over $F^\times$ equals the evaluation of `mellinRatFunc t` at $X = q^{-s}$. -/
theorem mellinIntegral_finiteFuncTerm_eq_evalRatFunc {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] (t : FiniteFuncTerm F) {s : ℂ}
    (hs : t.char.abscissa < s.re) :
    ∫ x : Fˣ, t.eval x * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s
        ∂(localMulHaar F) =
      evalRatFunc (mellinRatFunc t) ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
  let f : Fˣ → ℂ := fun x ↦ t.eval x * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s
  have hint := integrable_mellin_finiteFuncTerm t hs
  let S : ℕ → Set Fˣ := fun k ↦ valuationUnitShell F ((k : ℤ) - t.cutoff)
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ (isOpen_valuationUnitShell _).measurableSet
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun a b hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x ha hb
    have h1 : (a : ℤ) - t.cutoff = (b : ℤ) - t.cutoff := ha.symm.trans hb
    exact hab (Int.ofNat.inj (by omega))
  have hfull : ∫ x : Fˣ, f x ∂(localMulHaar F) =
      ∫ x in ⋃ k, S k, f x ∂(localMulHaar F) := by
    symm
    rw [← MeasureTheory.integral_indicator (MeasurableSet.iUnion hS_meas)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : -t.cutoff ≤ (TauCeti.normalizedValuation F x).toAdd
    · have hmem : x ∈ ⋃ k, S k := Set.mem_iUnion.mpr
        ⟨((TauCeti.normalizedValuation F x).toAdd + t.cutoff).toNat, by
          change (TauCeti.normalizedValuation F x).toAdd = _; omega⟩
      simp [Set.indicator_of_mem hmem]
    · have hnot : x ∉ ⋃ k, S k := by
        simp only [Set.mem_iUnion, S, valuationUnitShell, Set.mem_ofPred_eq, not_exists]
        intro k hk; omega
      simp [Set.indicator_of_notMem hnot, f, FiniteFuncTerm.eval_def, hx]
  have htsum : HasSum (fun k : ℕ ↦ ∫ x in S k, f x ∂(localMulHaar F))
      (∫ x : Fˣ, f x ∂(localMulHaar F)) := by
    rw [hfull]; exact MeasureTheory.hasSum_integral_iUnion hS_meas hS_disj hint.integrableOn
  have hshell : ∀ k : ℕ,
      ∫ x in S k, f x ∂(localMulHaar F) =
        t.coeff * (((k : ℤ) - t.cutoff : ℤ) : ℂ) ^ t.deg *
          ((t.char.frobParam : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ((k : ℤ) - t.cutoff) *
          ∫ u in (TauCeti.unitFiltration F 0 : Set Fˣ), t.char.eval u ∂(localMulHaar F) :=
            fun k ↦ by
    let r : ℤ := (k : ℤ) - t.cutoff
    have hr_ge : -t.cutoff ≤ r := by dsimp [r]; omega
    have hcongr : Set.EqOn f
        (fun x ↦ (t.coeff * (r : ℂ) ^ t.deg * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ r) * t.char.eval x)
        (S k) := fun x hx ↦ by
      have hval : (TauCeti.normalizedValuation F x).toAdd = r := hx
      simp only [f, FiniteFuncTerm.eval_def, hval, hr_ge, ↓reduceIte, cpow_abs_eq_zpow_q]; ring
    rw [MeasureTheory.setIntegral_congr_fun (hS_meas k) hcongr,
      MeasureTheory.integral_const_mul, setIntegral_valuationUnitShell_eq_mul, mul_zpow]
    ring
  by_cases hχ : t.char.IsUnramified
  · rw [mellinRatFunc_of_isUnramified hχ]
    have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
    have hz_ne : (Nat.card 𝓀[F] : ℂ) ^ (-s) ≠ 0 :=
      (Complex.cpow_def_of_ne_zero hq_ne (-s)) ▸ Complex.exp_ne_zero _
    have hnorm := norm_frobParam_mul_q_cpow_lt_one t.char hs
    have h1_ne : 1 - (t.char.frobParam : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s) ≠ 0 := fun h ↦
      lt_irrefl (1 : ℝ) (by rw [← sub_eq_zero.mp h, norm_one] at hnorm; exact hnorm)
    rw [evalRatFunc_smul (shiftedEulerRatFunc_denom_eval_ne_zero t.deg t.cutoff
      t.char.frobParam.ne_zero hz_ne h1_ne)]
    have hu1 := integral_unitFiltration_zero_of_isUnramified hχ
    exact (htsum.congr_fun fun k ↦ by rw [hshell k, hu1, mul_one]; ring).unique
      ((evalRatFunc_shiftedEulerRatFunc t.deg t.cutoff
        t.char.frobParam.ne_zero hz_ne hnorm).mul_left t.coeff)
  · rw [mellinRatFunc_of_not_isUnramified hχ, evalRatFunc_zero]
    have hu0 := integral_unitFiltration_zero_of_not_isUnramified hχ
    exact (htsum.congr_fun fun k ↦ by rw [hshell k, hu0, mul_zero]).unique hasSum_zero

end MellinRationality

end PaperLib.LocalRankinSelberg
