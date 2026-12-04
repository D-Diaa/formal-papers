module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_2.ModulatedGroup
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4.DiffOp

/-!
# Quasi-Character Spectrum, Exponents, and Fiber Parameterization

Spectral and topological structure of the quasi-character group `QuasiChar G = G →ₜ* ℂˣ` on a
commutative topological group `G` equipped with a modulation `M : ModulatedGroup G`:

* The canonical exponential one-parameter subgroup `M.expOneParam : OneParamSubgroup G` and the
  logarithmic slope `M.oneParamSlope b = M.logNorm (b 1)` of any one-parameter subgroup `b`.
* Complex and real modulus powers `M.normCpowQuasiChar s` (`g ↦ |g|^s`) and
  `M.normPowQuasiChar a` (`g ↦ |g|^a`) as quasi-characters, with explicit evaluations and
  infinitesimal slopes.
* Unitarity of every quasi-character on the compact kernel subgroup `M.kerSubgroup`, inducing the
  continuous restriction homomorphism
  `M.restrictNormOne : QuasiChar G → PontryaginDual M.kerSubgroup`.
* The continuous, surjective exponent homomorphism `M.exponent : QuasiChar G → ℝ`, its identity
  `‖c.eval g‖ = M.normReal g ^ M.exponent c`, its identification with
  `(charSlope M.expOneParam c).re`, and canonical unitary-plus-modulus decomposition of every
  quasi-character.
* Bijective fiber parameterization
  `M.quasiCharEquiv : PontryaginDual M.kerSubgroup × ℂ ≃ QuasiChar G` via `M.quasiCharOfPair ω s`,
  continuity in the complex variable `s`, and strip/fiber subsets `M.quasiCharStrip I`,
  `M.quasiCharFiber ω`, and `M.quasiCharStripFiber I ω`.

## Main declarations

* `PaperLib.LocallyConvex.ModulatedGroup.expOneParam`,
  `PaperLib.LocallyConvex.ModulatedGroup.oneParamSlope`,
  `PaperLib.LocallyConvex.ModulatedGroup.normReal_oneParam_eq_exp`,
  `PaperLib.LocallyConvex.ModulatedGroup.logNorm_oneParam`.
* `PaperLib.LocallyConvex.ModulatedGroup.normCpowQuasiChar`,
  `PaperLib.LocallyConvex.ModulatedGroup.eval_normCpowQuasiChar_eq_cpow`,
  `PaperLib.LocallyConvex.ModulatedGroup.norm_eval_normCpowQuasiChar`,
  `PaperLib.LocallyConvex.ModulatedGroup.norm_eval_normCpowQuasiChar_eq_rpow`,
  `PaperLib.LocallyConvex.ModulatedGroup.normPowQuasiChar`,
  `PaperLib.LocallyConvex.ModulatedGroup.eval_normPowQuasiChar_eq_rpow`.
* `PaperLib.LocallyConvex.ModulatedGroup.norm_eval_eq_one_of_mem_normOne`,
  `PaperLib.LocallyConvex.ModulatedGroup.restrictNormOne`,
  `PaperLib.LocallyConvex.ModulatedGroup.continuous_restrictNormOne`.
* `PaperLib.LocallyConvex.ModulatedGroup.exponent`,
  `PaperLib.LocallyConvex.ModulatedGroup.exponent_eq_re_charSlope`,
  `PaperLib.LocallyConvex.ModulatedGroup.norm_eval_quasiChar`,
  `PaperLib.LocallyConvex.ModulatedGroup.norm_eval_quasiChar_eq_rpow`,
  `PaperLib.LocallyConvex.ModulatedGroup.exists_unitary_extension`,
  `PaperLib.LocallyConvex.ModulatedGroup.existsUnique_unitary_decomp`,
  `PaperLib.LocallyConvex.ModulatedGroup.exponent_eq_of_unitary_decomp`,
  `PaperLib.LocallyConvex.ModulatedGroup.continuous_exponent`,
  `PaperLib.LocallyConvex.ModulatedGroup.surjective_exponent`.
* `PaperLib.LocallyConvex.ModulatedGroup.quasiCharOfPair`,
  `PaperLib.LocallyConvex.ModulatedGroup.quasiCharEquiv`,
  `PaperLib.LocallyConvex.ModulatedGroup.continuous_quasiCharOfPair_right`,
  `PaperLib.LocallyConvex.ModulatedGroup.quasiCharStrip`,
  `PaperLib.LocallyConvex.ModulatedGroup.quasiCharFiber`,
  `PaperLib.LocallyConvex.ModulatedGroup.quasiCharStripFiber`,
  `PaperLib.LocallyConvex.ModulatedGroup.mem_quasiCharStripFiber_iff_exists_complex`,
  `PaperLib.LocallyConvex.ModulatedGroup.quasiCharOfPair_mem_quasiCharStripFiber_iff`.

## Source correspondence

* Reusable harmonic analysis infrastructure for the spectrum of quasi-characters, real exponents,
  kernel-subgroup restrictions, fiber decompositions, and vertical strips on modulated
  commutative topological groups.
-/

@[expose] public section

open scoped NNReal

namespace PaperLib.LocallyConvex.ModulatedGroup

open SchwartzBruhat

/-! ### Exponential one-parameter subgroup and one-parameter slopes -/

section ExpOneParam

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (M : ModulatedGroup G)

/-- The canonical exponential one-parameter subgroup `t ↦ M.expSection (ofAdd t)` associated to
a modulated group `M`. -/
noncomputable def expOneParam : OneParamSubgroup G :=
  ⟨M.expSection⟩

theorem expOneParam_apply (t : ℝ) :
    M.expOneParam t = M.expSection (Multiplicative.ofAdd t) :=
  rfl

@[simp]
theorem normReal_expOneParam (t : ℝ) : M.normReal (M.expOneParam t) = Real.exp t := by
  rw [M.expOneParam_apply, M.normReal_expSection, toAdd_ofAdd]

@[simp]
theorem logNorm_expOneParam (t : ℝ) : M.logNorm (M.expOneParam t) = t := by
  rw [M.expOneParam_apply, M.logNorm_expSection, toAdd_ofAdd]

/-- The logarithmic slope `M.logNorm (b 1)` of a continuous one-parameter subgroup `b` with
respect to a modulated group `M`. -/
noncomputable def oneParamSlope (b : OneParamSubgroup G) : ℝ :=
  M.logNorm (b 1)

theorem oneParamSlope_def (b : OneParamSubgroup G) : M.oneParamSlope b = M.logNorm (b 1) :=
  rfl

/-- Along any continuous one-parameter subgroup `b`, the real modulus obeys
`M.normReal (b t) = Real.exp (M.oneParamSlope b * t)`. -/
theorem normReal_oneParam_eq_exp (b : OneParamSubgroup G) (t : ℝ) :
    M.normReal (b t) = Real.exp (M.oneParamSlope b * t) := by
  simpa only [M.logNorm_eq_log, M.oneParamSlope_def] using
    eq_exp_log_one_mul_of_continuous_hom_real_pos
      (f := fun u : ℝ ↦ M.normReal (b u))
      (M.continuous_normReal.comp b.continuous)
      (fun x y ↦ by simp)
      (fun x ↦ M.normReal_pos (b x)) t

/-- Along any continuous one-parameter subgroup `b`, the logarithmic modulus is linear:
`M.logNorm (b t) = M.oneParamSlope b * t`. -/
theorem logNorm_oneParam (b : OneParamSubgroup G) (t : ℝ) :
    M.logNorm (b t) = M.oneParamSlope b * t := by
  rw [M.logNorm_eq_log, M.normReal_oneParam_eq_exp, Real.log_exp]

@[simp]
theorem oneParamSlope_expOneParam : M.oneParamSlope M.expOneParam = 1 := by
  rw [M.oneParamSlope_def, M.logNorm_expOneParam]

@[simp]
theorem oneParamSlope_zero : M.oneParamSlope (0 : OneParamSubgroup G) = 0 := by
  simp [M.oneParamSlope_def]

@[simp]
theorem oneParamSlope_smul (r : ℝ) (b : OneParamSubgroup G) :
    M.oneParamSlope (r • b) = r * M.oneParamSlope b := by
  rw [M.oneParamSlope_def, OneParamSubgroup.smul_apply, mul_one, M.logNorm_oneParam, mul_comm]

end ExpOneParam

section OneParamSlopeLinear

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : ModulatedGroup G)

@[simp]
theorem oneParamSlope_add (b₁ b₂ : OneParamSubgroup G) :
    M.oneParamSlope (b₁ + b₂) = M.oneParamSlope b₁ + M.oneParamSlope b₂ := by
  simp [M.oneParamSlope_def]

@[simp]
theorem oneParamSlope_neg (b : OneParamSubgroup G) :
    M.oneParamSlope (-b) = -M.oneParamSlope b := by
  simp [M.oneParamSlope_def]

end OneParamSlopeLinear

/-! ### Complex and real modulus powers as quasi-characters -/

section NormPowers

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (M : ModulatedGroup G)

/-- The complex modulus power quasi-character `g ↦ exp (s * logNorm g) = |g|^s`. -/
noncomputable def normCpowQuasiChar (s : ℂ) : QuasiChar G where
  toFun g := Units.mk0 (Complex.exp (s * (M.logNorm g : ℂ))) (Complex.exp_ne_zero _)
  map_one' := Units.ext <| by simp
  map_mul' g h := Units.ext <| by
    change Complex.exp (s * (M.logNorm (g * h) : ℂ)) =
      Complex.exp (s * (M.logNorm g : ℂ)) * Complex.exp (s * (M.logNorm h : ℂ))
    rw [M.logNorm_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  continuous_toFun := by
    rw [Units.continuous_iff]
    have hval : Continuous (fun g : G ↦ Complex.exp (s * (M.logNorm g : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp M.continuous_logNorm))
    refine ⟨hval, ?_⟩
    have hinv : (fun g : G ↦
        ((Units.mk0 (Complex.exp (s * (M.logNorm g : ℂ))) (Complex.exp_ne_zero _))⁻¹ : ℂˣ).val) =
        fun g ↦ (Complex.exp (s * (M.logNorm g : ℂ)))⁻¹ :=
      funext fun _ ↦ Units.val_inv_eq_inv_val _
    rw [hinv]
    exact hval.inv₀ fun _ ↦ Complex.exp_ne_zero _

@[simp]
theorem eval_normCpowQuasiChar (s : ℂ) (g : G) :
    (M.normCpowQuasiChar s).eval g = Complex.exp (s * (M.logNorm g : ℂ)) :=
  rfl

/-- Evaluation of `M.normCpowQuasiChar s` written as the complex power `(M.normReal g : ℂ) ^ s`. -/
theorem eval_normCpowQuasiChar_eq_cpow (s : ℂ) (g : G) :
    (M.normCpowQuasiChar s).eval g = (M.normReal g : ℂ) ^ s := by
  rw [M.eval_normCpowQuasiChar,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (M.normReal_ne_zero g)),
    ← Complex.ofReal_log (M.normReal_nonneg g), ← M.logNorm_eq_log, mul_comm]

/-- Norm of `M.normCpowQuasiChar s` expressed via `Real.exp (s.re * M.logNorm g)`. -/
theorem norm_eval_normCpowQuasiChar (s : ℂ) (g : G) :
    ‖(M.normCpowQuasiChar s).eval g‖ = Real.exp (s.re * M.logNorm g) := by
  simp [Complex.norm_exp]

/-- Norm of `M.normCpowQuasiChar s` expressed as the real power `M.normReal g ^ s.re`. -/
theorem norm_eval_normCpowQuasiChar_eq_rpow (s : ℂ) (g : G) :
    ‖(M.normCpowQuasiChar s).eval g‖ = M.normReal g ^ s.re := by
  rw [M.norm_eval_normCpowQuasiChar, Real.rpow_def_of_pos (M.normReal_pos g),
    ← M.logNorm_eq_log, mul_comm]

@[simp]
theorem charSlope_normCpowQuasiChar (b : OneParamSubgroup G) (s : ℂ) :
    charSlope b (M.normCpowQuasiChar s) = s * (M.oneParamSlope b : ℂ) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (M.normCpowQuasiChar s).eval (b u))
      (charSlope b (M.normCpowQuasiChar s)) 0 := by
    simpa using hasDerivAt_quasiChar_oneParam b (M.normCpowQuasiChar s) 0
  have heq : (fun u : ℝ ↦ (M.normCpowQuasiChar s).eval (b u)) =
      fun u : ℝ ↦ Complex.exp ((s * (M.oneParamSlope b : ℂ)) * (u : ℂ)) :=
    funext fun u ↦ by
      rw [M.eval_normCpowQuasiChar, M.logNorm_oneParam, Complex.ofReal_mul, mul_assoc]
  have hlin : HasDerivAt (fun u : ℝ ↦ (s * (M.oneParamSlope b : ℂ)) * (u : ℂ))
      (s * (M.oneParamSlope b : ℂ)) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      (s * (M.oneParamSlope b : ℂ))
  have h2 : HasDerivAt (fun u : ℝ ↦ (M.normCpowQuasiChar s).eval (b u))
      (s * (M.oneParamSlope b : ℂ)) 0 := by
    rw [heq]
    simpa using hlin.cexp
  exact h1.unique h2

@[simp]
theorem normCpowQuasiChar_zero : M.normCpowQuasiChar 0 = 1 :=
  ContinuousMonoidHom.ext fun g ↦ Units.ext <| by
    change (M.normCpowQuasiChar 0).eval g = (1 : QuasiChar G).eval g
    simp

@[simp]
theorem normCpowQuasiChar_add (s₁ s₂ : ℂ) :
    M.normCpowQuasiChar (s₁ + s₂) = M.normCpowQuasiChar s₁ * M.normCpowQuasiChar s₂ :=
  ContinuousMonoidHom.ext fun g ↦ Units.ext <| by
    change (M.normCpowQuasiChar (s₁ + s₂)).eval g =
      (M.normCpowQuasiChar s₁ * M.normCpowQuasiChar s₂).eval g
    simp [add_mul, Complex.exp_add]

@[simp]
theorem normCpowQuasiChar_neg (s : ℂ) :
    M.normCpowQuasiChar (-s) = (M.normCpowQuasiChar s)⁻¹ :=
  ContinuousMonoidHom.ext fun g ↦ Units.ext <| by
    change (M.normCpowQuasiChar (-s)).eval g = (M.normCpowQuasiChar s)⁻¹.eval g
    simp [Complex.exp_neg]

/-- The real modulus power quasi-character `g ↦ |g|^a` for `a : ℝ`. -/
noncomputable def normPowQuasiChar (a : ℝ) : QuasiChar G :=
  M.normCpowQuasiChar (a : ℂ)

theorem normPowQuasiChar_def (a : ℝ) : M.normPowQuasiChar a = M.normCpowQuasiChar (a : ℂ) :=
  rfl

@[simp]
theorem eval_normPowQuasiChar (a : ℝ) (g : G) :
    (M.normPowQuasiChar a).eval g = (Real.exp (a * M.logNorm g) : ℂ) := by
  rw [M.normPowQuasiChar_def, M.eval_normCpowQuasiChar, Complex.ofReal_exp, Complex.ofReal_mul]

/-- Evaluation of `M.normPowQuasiChar a` written as the real power `((M.normReal g ^ a : ℝ) : ℂ)`.
-/
theorem eval_normPowQuasiChar_eq_rpow (a : ℝ) (g : G) :
    (M.normPowQuasiChar a).eval g = ((M.normReal g ^ a : ℝ) : ℂ) := by
  rw [M.eval_normPowQuasiChar, Real.rpow_def_of_pos (M.normReal_pos g),
    ← M.logNorm_eq_log, mul_comm]

@[simp]
theorem charSlope_normPowQuasiChar (b : OneParamSubgroup G) (a : ℝ) :
    charSlope b (M.normPowQuasiChar a) = (a : ℂ) * (M.oneParamSlope b : ℂ) := by
  rw [M.normPowQuasiChar_def, M.charSlope_normCpowQuasiChar]

@[simp]
theorem normPowQuasiChar_zero : M.normPowQuasiChar 0 = 1 := by
  rw [M.normPowQuasiChar_def, Complex.ofReal_zero, M.normCpowQuasiChar_zero]

@[simp]
theorem normPowQuasiChar_add (a₁ a₂ : ℝ) :
    M.normPowQuasiChar (a₁ + a₂) = M.normPowQuasiChar a₁ * M.normPowQuasiChar a₂ := by
  rw [M.normPowQuasiChar_def, Complex.ofReal_add, M.normCpowQuasiChar_add,
    ← M.normPowQuasiChar_def, ← M.normPowQuasiChar_def]

@[simp]
theorem normPowQuasiChar_neg (a : ℝ) :
    M.normPowQuasiChar (-a) = (M.normPowQuasiChar a)⁻¹ := by
  rw [M.normPowQuasiChar_def, Complex.ofReal_neg, M.normCpowQuasiChar_neg,
    ← M.normPowQuasiChar_def]

end NormPowers

/-! ### Compact kernel-subgroup unitarity and restriction -/

section RestrictNormOne

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (M : ModulatedGroup G)

private lemma logNorm_of_mem_normOne {g : G} (hg : g ∈ M.kerSubgroup) : M.logNorm g = 0 := by
  rw [M.logNorm_eq_log, M.normReal_def, M.mem_kerSubgroup_iff.mp hg]
  simp

private lemma eval_pow_quasiChar (c : QuasiChar G) (g : G) (n : ℕ) :
    c.eval (g ^ n) = (c.eval g) ^ n := by
  rw [c.eval_def, c.eval_def, map_pow, Units.val_pow_eq_pow_val]

/-- Every quasi-character takes values of modulus `1` on the compact kernel subgroup
`M.kerSubgroup`. -/
theorem norm_eval_eq_one_of_mem_normOne (c : QuasiChar G) {g : G} (hg : g ∈ M.kerSubgroup) :
    ‖c.eval g‖ = 1 := by
  have hf : Continuous (fun x : M.kerSubgroup ↦ ‖c.eval x.1‖) :=
    (c.continuous_eval.comp continuous_subtype_val).norm
  obtain ⟨B, hB⟩ := (isCompact_range hf).bddAbove
  have hle_one : ∀ x ∈ M.kerSubgroup, ‖c.eval x‖ ≤ 1 := fun x hx ↦ by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ :=
      (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hlt) (B + 1)).exists
    have hpow_le : ‖c.eval x‖ ^ n ≤ B := by
      rw [← norm_pow, ← eval_pow_quasiChar c x n]
      exact hB ⟨⟨x ^ n, M.kerSubgroup.pow_mem hx n⟩, rfl⟩
    linarith
  have hle : ‖c.eval g‖ ≤ 1 := hle_one g hg
  have hinv_le : ‖c.eval g‖⁻¹ ≤ 1 := by
    have h := hle_one g⁻¹ (M.kerSubgroup.inv_mem hg)
    rwa [c.eval_inv, norm_inv] at h
  have hge : 1 ≤ ‖c.eval g‖ :=
    (inv_le_one_iff₀.mp hinv_le).resolve_left (not_le_of_gt (norm_pos_iff.mpr (c.eval_ne_zero g)))
  exact le_antisymm hle hge

/-- Restriction of a quasi-character on `G` to a unitary character on the compact kernel subgroup
`M.kerSubgroup`. -/
noncomputable def restrictNormOne (c : QuasiChar G) : _root_.PontryaginDual M.kerSubgroup where
  toFun x := ⟨c.eval x.1, mem_sphere_zero_iff_norm.mpr (M.norm_eval_eq_one_of_mem_normOne c x.2)⟩
  map_one' := Subtype.ext c.eval_one
  map_mul' x y := Subtype.ext (c.eval_mul x.1 y.1)
  continuous_toFun := (c.continuous_eval.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_restrictNormOne_apply (c : QuasiChar G) (x : M.kerSubgroup) :
    (M.restrictNormOne c x : ℂ) = c.eval x.1 :=
  rfl

@[simp]
theorem restrictNormOne_one : M.restrictNormOne 1 = 1 :=
  _root_.PontryaginDual.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem restrictNormOne_mul (c₁ c₂ : QuasiChar G) :
    M.restrictNormOne (c₁ * c₂) = M.restrictNormOne c₁ * M.restrictNormOne c₂ :=
  _root_.PontryaginDual.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem restrictNormOne_inv (c : QuasiChar G) :
    M.restrictNormOne c⁻¹ = (M.restrictNormOne c)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← M.restrictNormOne_mul, inv_mul_cancel, M.restrictNormOne_one]

@[simp]
theorem restrictNormOne_normCpowQuasiChar (s : ℂ) :
    M.restrictNormOne (M.normCpowQuasiChar s) = 1 :=
  _root_.PontryaginDual.ext fun x ↦ Subtype.ext <| by
    simp [M.logNorm_of_mem_normOne x.2]

@[simp]
theorem restrictNormOne_normPowQuasiChar (a : ℝ) :
    M.restrictNormOne (M.normPowQuasiChar a) = 1 := by
  rw [M.normPowQuasiChar_def, M.restrictNormOne_normCpowQuasiChar]

/-- Restriction of quasi-characters to the compact kernel subgroup is continuous for the
compact-open topologies. -/
@[continuity, fun_prop]
theorem continuous_restrictNormOne : Continuous M.restrictNormOne := by
  let coeCircle : C(Circle, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let toCont : _root_.PontryaginDual M.kerSubgroup → C(M.kerSubgroup, Circle) :=
    ContinuousMonoidHom.toContinuousMap
  have hind : Topology.IsInducing
      (fun ω : _root_.PontryaginDual M.kerSubgroup ↦ coeCircle.comp (toCont ω)) :=
    (ContinuousMap.isInducing_postcomp coeCircle Topology.IsInducing.subtypeVal).comp
      (ContinuousMonoidHom.isInducing_toContinuousMap M.kerSubgroup Circle)
  rw [hind.continuous_iff]
  let valUnits : C(ℂˣ, ℂ) := ⟨Units.val, Units.continuous_val⟩
  let incl : C(M.kerSubgroup, G) := ⟨Subtype.val, continuous_subtype_val⟩
  have heq :
      ((fun ω : _root_.PontryaginDual M.kerSubgroup ↦ coeCircle.comp (toCont ω)) ∘
          M.restrictNormOne) =
        fun c : QuasiChar G ↦ valUnits.comp (c.toContinuousMap.comp incl) :=
    funext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
  rw [heq]
  exact (ContinuousMap.continuous_postcomp valUnits).comp <|
    (ContinuousMap.continuous_precomp incl).comp
      (ContinuousMonoidHom.isInducing_toContinuousMap G ℂˣ).continuous

end RestrictNormOne

/-! ### Real exponent of a quasi-character and unitary decomposition -/

section Exponent

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (M : ModulatedGroup G)

private lemma mul_inv_expOneParam_logNorm_mem_normOne (g : G) :
    g * (M.expOneParam (M.logNorm g))⁻¹ ∈ M.kerSubgroup := by
  rw [M.mem_kerSubgroup_iff, map_mul, map_inv]
  have hnorm : M.norm (M.expOneParam (M.logNorm g)) = M.norm g := by
    apply Units.ext
    apply NNReal.coe_injective
    change M.normReal (M.expOneParam (M.logNorm g)) = M.normReal g
    rw [M.normReal_expOneParam, M.exp_logNorm]
  rw [hnorm, mul_inv_cancel]

/-- The real exponent `σ(c) = log ‖c(expOneParam 1)‖` of a quasi-character `c` relative to a
modulated group `M`. -/
noncomputable def exponent (c : QuasiChar G) : ℝ :=
  Real.log ‖c.eval (M.expOneParam 1)‖

theorem exponent_def (c : QuasiChar G) : M.exponent c = Real.log ‖c.eval (M.expOneParam 1)‖ :=
  rfl

/-- The real exponent of `c` equals the real part of its infinitesimal slope along `M.expOneParam`.
-/
theorem exponent_eq_re_charSlope (c : QuasiChar G) :
    M.exponent c = (charSlope M.expOneParam c).re := by
  rw [M.exponent_def, quasiChar_oneParam_eq_cexp M.expOneParam c 1, Complex.ofReal_one, mul_one,
    Complex.norm_exp, Real.log_exp]

/-- Every quasi-character satisfies `‖c.eval g‖ = Real.exp (M.exponent c * M.logNorm g)`. -/
theorem norm_eval_quasiChar (c : QuasiChar G) (g : G) :
    ‖c.eval g‖ = Real.exp (M.exponent c * M.logNorm g) := by
  have hg : g = (g * (M.expOneParam (M.logNorm g))⁻¹) * M.expOneParam (M.logNorm g) :=
    (inv_mul_cancel_right _ _).symm
  calc
    ‖c.eval g‖
      = ‖c.eval (g * (M.expOneParam (M.logNorm g))⁻¹)‖ *
          ‖c.eval (M.expOneParam (M.logNorm g))‖ := by
        conv_lhs => rw [hg]
        rw [c.eval_mul, norm_mul]
    _ = 1 * ‖Complex.exp (charSlope M.expOneParam c * (M.logNorm g : ℂ))‖ := by
        rw [M.norm_eval_eq_one_of_mem_normOne c (M.mul_inv_expOneParam_logNorm_mem_normOne g),
          quasiChar_oneParam_eq_cexp]
    _ = Real.exp (M.exponent c * M.logNorm g) := by
        rw [one_mul, Complex.norm_exp, M.exponent_eq_re_charSlope]
        simp

/-- Every quasi-character satisfies `‖c.eval g‖ = M.normReal g ^ M.exponent c`. -/
theorem norm_eval_quasiChar_eq_rpow (c : QuasiChar G) (g : G) :
    ‖c.eval g‖ = M.normReal g ^ M.exponent c := by
  rw [M.norm_eval_quasiChar, Real.rpow_def_of_pos (M.normReal_pos g), ← M.logNorm_eq_log, mul_comm]

@[simp]
theorem exponent_one : M.exponent 1 = 0 := by
  simp [M.exponent_def]

@[simp]
theorem exponent_mul (c₁ c₂ : QuasiChar G) :
    M.exponent (c₁ * c₂) = M.exponent c₁ + M.exponent c₂ := by
  simp only [M.exponent_eq_re_charSlope, charSlope_mul_quasiChar, Complex.add_re]

@[simp]
theorem exponent_inv (c : QuasiChar G) : M.exponent c⁻¹ = -M.exponent c := by
  simp only [M.exponent_eq_re_charSlope, charSlope_inv_quasiChar, Complex.neg_re]

@[simp]
theorem exponent_toQuasiChar (χ : _root_.PontryaginDual G) :
    M.exponent (PontryaginDual.toQuasiChar χ) = 0 := by
  rw [M.exponent_def, PontryaginDual.eval_toQuasiChar, Circle.norm_coe, Real.log_one]

@[simp]
theorem exponent_normCpowQuasiChar (s : ℂ) : M.exponent (M.normCpowQuasiChar s) = s.re := by
  simp [M.exponent_eq_re_charSlope]

@[simp]
theorem exponent_normPowQuasiChar (a : ℝ) : M.exponent (M.normPowQuasiChar a) = a := by
  rw [M.normPowQuasiChar_def, M.exponent_normCpowQuasiChar, Complex.ofReal_re]

/-- Given a unitary character `χ` on `G` agreeing with `c` on `M.kerSubgroup`, there exists a
unique `t : ℝ` such that `c = χ * |·|^(σ(c) + i t)`. -/
theorem existsUnique_unitary_decomp (c : QuasiChar G) {χ : _root_.PontryaginDual G}
    (hχ : ∀ x : M.kerSubgroup, χ x.1 = M.restrictNormOne c x) :
    ∃! t : ℝ, c = PontryaginDual.toQuasiChar χ *
      M.normCpowQuasiChar ((M.exponent c : ℂ) + (t : ℂ) * Complex.I) := by
  let d : QuasiChar G := (PontryaginDual.toQuasiChar χ)⁻¹ * c
  let lam : ℂ := charSlope M.expOneParam d
  have hlam_re : lam.re = M.exponent c := by
    rw [← M.exponent_eq_re_charSlope d]
    simp [d]
  have hlam_eq : lam = (M.exponent c : ℂ) + (lam.im : ℂ) * Complex.I := by
    rw [← hlam_re, Complex.re_add_im]
  have hd_one : ∀ g ∈ M.kerSubgroup, d.eval g = 1 := fun g hg ↦ by
    have hval : (χ g : ℂ) = c.eval g := by
      simpa [M.coe_restrictNormOne_apply] using congrArg Subtype.val (hχ ⟨g, hg⟩)
    simp only [d, QuasiChar.eval_mul_quasiChar, QuasiChar.eval_inv_quasiChar,
      PontryaginDual.eval_toQuasiChar, hval]
    exact inv_mul_cancel₀ (c.eval_ne_zero g)
  have hd_eq : d = M.normCpowQuasiChar lam := by
    refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
    change d.eval g = (M.normCpowQuasiChar lam).eval g
    have hg : g = (g * (M.expOneParam (M.logNorm g))⁻¹) * M.expOneParam (M.logNorm g) :=
      (inv_mul_cancel_right _ _).symm
    conv_lhs => rw [hg]
    rw [d.eval_mul, hd_one _ (M.mul_inv_expOneParam_logNorm_mem_normOne g), one_mul,
      quasiChar_oneParam_eq_cexp, M.eval_normCpowQuasiChar]
  refine ⟨lam.im, ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [← hlam_eq, ← hd_eq]
    simp [d]
  · have hslope : charSlope M.expOneParam c =
        charSlope M.expOneParam (PontryaginDual.toQuasiChar χ) +
          ((M.exponent c : ℂ) + (t : ℂ) * Complex.I) := by
      conv_lhs => rw [ht]
      simp
    have hslope_d : lam = (M.exponent c : ℂ) + (t : ℂ) * Complex.I := by
      simp only [lam, d, charSlope_mul_quasiChar, charSlope_inv_quasiChar, hslope]
      ring
    have him := congrArg Complex.im hslope_d
    simpa using him.symm

/-- If `c = χ * |·|^(σ + i t)` for a unitary character `χ` and real `σ, t`, then
`M.exponent c = σ`. -/
theorem exponent_eq_of_unitary_decomp (c : QuasiChar G) {χ : _root_.PontryaginDual G}
    {σ t : ℝ} (hc : c = PontryaginDual.toQuasiChar χ *
      M.normCpowQuasiChar ((σ : ℂ) + (t : ℂ) * Complex.I)) :
    M.exponent c = σ := by
  rw [hc, M.exponent_mul, M.exponent_toQuasiChar, zero_add, M.exponent_normCpowQuasiChar]
  simp

/-- The real exponent map `M.exponent : QuasiChar G → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_exponent : Continuous M.exponent := by
  have heval : Continuous (fun c : QuasiChar G ↦ c.eval (M.expOneParam 1)) :=
    Units.continuous_val.comp (continuous_eval_const (M.expOneParam 1))
  exact heval.norm.log fun c ↦ norm_ne_zero_iff.mpr (c.eval_ne_zero _)

/-- The real exponent map `M.exponent : QuasiChar G → ℝ` is surjective. -/
theorem surjective_exponent : Function.Surjective M.exponent :=
  fun a ↦ ⟨M.normPowQuasiChar a, M.exponent_normPowQuasiChar a⟩

end Exponent

/-! ### Fiber parameterization and vertical strip domains -/

section FiberParameterization

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : ModulatedGroup G)

private lemma kerProdEquiv_fst_of_mem_normOne (x : M.kerSubgroup) : (M.splittingEquiv x.1).1 = x :=
  Subtype.ext <| by
    rw [M.coe_splittingEquiv_fst, M.mem_kerSubgroup_iff.mp x.2, map_one, inv_one, mul_one]

private lemma kerProdEquiv_fst_expOneParam (t : ℝ) :
    (M.splittingEquiv (M.expOneParam t)).1 = 1 :=
  Subtype.ext <| by
    rw [M.coe_splittingEquiv_fst, M.expOneParam_apply, M.norm_expSection, M.expSection_def,
      mul_inv_cancel]
    rfl

private lemma kerProdEquiv_fst_mul_expOneParam_logNorm (g : G) :
    ((M.splittingEquiv g).1 : G) * M.expOneParam (M.logNorm g) = g := by
  calc
    ((M.splittingEquiv g).1 : G) * M.expOneParam (M.logNorm g)
      = ((M.kerProdRealEquiv g).1 : G) * M.expSection (M.kerProdRealEquiv g).2 := by
        rw [M.coe_kerProdRealEquiv_fst, M.coe_splittingEquiv_fst, M.kerProdRealEquiv_snd,
          M.expOneParam_apply]
    _ = M.kerProdRealEquiv.symm (M.kerProdRealEquiv g) :=
        (M.kerProdRealEquiv_symm_apply _).symm
    _ = g := M.kerProdRealEquiv.symm_apply_apply g

/-- Every unitary character on `M.kerSubgroup` extends to a unitary character on `G` via the
splitting `M.splittingEquiv`. -/
theorem exists_unitary_extension (ω : _root_.PontryaginDual M.kerSubgroup) :
    ∃ χ : _root_.PontryaginDual G, ∀ x : M.kerSubgroup, χ x.1 = ω x := by
  refine ⟨ω.comp ((ContinuousMonoidHom.fst M.kerSubgroup ℝ≥0ˣ).comp
    (ContinuousMonoidHom.toContinuousMonoidHom M.splittingEquiv)), fun x ↦ ?_⟩
  change ω (M.splittingEquiv x.1).1 = ω x
  rw [M.kerProdEquiv_fst_of_mem_normOne]

/-- Construct the quasi-character `g ↦ ω (splittingEquiv g).1 * |g|^s` from a kernel-subgroup
unitary character `ω` and a complex parameter `s`. -/
noncomputable def quasiCharOfPair (ω : _root_.PontryaginDual M.kerSubgroup) (s : ℂ) :
    QuasiChar G :=
  circleToUnitsCont.comp
    (ω.comp ((ContinuousMonoidHom.fst M.kerSubgroup ℝ≥0ˣ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom M.splittingEquiv))) *
    M.normCpowQuasiChar s

@[simp]
theorem eval_quasiCharOfPair (ω : _root_.PontryaginDual M.kerSubgroup) (s : ℂ) (g : G) :
    (M.quasiCharOfPair ω s).eval g =
      (ω (M.splittingEquiv g).1 : ℂ) * Complex.exp (s * (M.logNorm g : ℂ)) :=
  rfl

@[simp]
theorem restrictNormOne_quasiCharOfPair (ω : _root_.PontryaginDual M.kerSubgroup) (s : ℂ) :
    M.restrictNormOne (M.quasiCharOfPair ω s) = ω :=
  _root_.PontryaginDual.ext fun x ↦ Subtype.ext <| by
    rw [M.coe_restrictNormOne_apply, M.eval_quasiCharOfPair, M.kerProdEquiv_fst_of_mem_normOne,
      M.logNorm_of_mem_normOne x.2]
    simp

@[simp]
theorem exponent_quasiCharOfPair (ω : _root_.PontryaginDual M.kerSubgroup) (s : ℂ) :
    M.exponent (M.quasiCharOfPair ω s) = s.re := by
  rw [M.exponent_def, M.eval_quasiCharOfPair, M.logNorm_expOneParam, norm_mul, Circle.norm_coe,
    one_mul, Complex.ofReal_one, mul_one, Complex.norm_exp, Real.log_exp]

@[simp]
theorem charSlope_expOneParam_quasiCharOfPair (ω : _root_.PontryaginDual M.kerSubgroup) (s : ℂ) :
    charSlope M.expOneParam (M.quasiCharOfPair ω s) = s := by
  have heq : (fun u : ℝ ↦ (M.quasiCharOfPair ω s).eval (M.expOneParam u)) =
      fun u : ℝ ↦ (M.normCpowQuasiChar s).eval (M.expOneParam u) :=
    funext fun u ↦ by
      rw [M.eval_quasiCharOfPair, M.eval_normCpowQuasiChar, M.kerProdEquiv_fst_expOneParam,
        map_one, Circle.coe_one, one_mul]
  have h1 : HasDerivAt (fun u : ℝ ↦ (M.quasiCharOfPair ω s).eval (M.expOneParam u))
      (charSlope M.expOneParam (M.quasiCharOfPair ω s)) 0 := by
    simpa using hasDerivAt_quasiChar_oneParam M.expOneParam (M.quasiCharOfPair ω s) 0
  have h2 : HasDerivAt (fun u : ℝ ↦ (M.quasiCharOfPair ω s).eval (M.expOneParam u))
      (charSlope M.expOneParam (M.normCpowQuasiChar s)) 0 := by
    rw [heq]
    simpa using hasDerivAt_quasiChar_oneParam M.expOneParam (M.normCpowQuasiChar s) 0
  simpa using h1.unique h2

@[simp]
theorem quasiCharOfPair_decompose (c : QuasiChar G) :
    M.quasiCharOfPair (M.restrictNormOne c) (charSlope M.expOneParam c) = c := by
  refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
  change (M.quasiCharOfPair (M.restrictNormOne c) (charSlope M.expOneParam c)).eval g = c.eval g
  rw [M.eval_quasiCharOfPair, M.coe_restrictNormOne_apply, ← quasiChar_oneParam_eq_cexp,
    ← c.eval_mul, M.kerProdEquiv_fst_mul_expOneParam_logNorm]

@[simp]
theorem quasiCharOfPair_mul (ω₁ ω₂ : _root_.PontryaginDual M.kerSubgroup) (s₁ s₂ : ℂ) :
    M.quasiCharOfPair (ω₁ * ω₂) (s₁ + s₂) =
      M.quasiCharOfPair ω₁ s₁ * M.quasiCharOfPair ω₂ s₂ :=
  ContinuousMonoidHom.ext fun g ↦ Units.ext <| by
    change (M.quasiCharOfPair (ω₁ * ω₂) (s₁ + s₂)).eval g =
      (M.quasiCharOfPair ω₁ s₁ * M.quasiCharOfPair ω₂ s₂).eval g
    have hω : ((ω₁ * ω₂) (M.splittingEquiv g).1 : ℂ) =
        (ω₁ (M.splittingEquiv g).1 : ℂ) * (ω₂ (M.splittingEquiv g).1 : ℂ) := rfl
    simp only [M.eval_quasiCharOfPair, QuasiChar.eval_mul_quasiChar, hω, add_mul, Complex.exp_add]
    ring

@[simp]
theorem quasiCharOfPair_one_zero : M.quasiCharOfPair 1 0 = 1 :=
  ContinuousMonoidHom.ext fun g ↦ Units.ext <| by
    change (M.quasiCharOfPair 1 0).eval g = (1 : QuasiChar G).eval g
    simp

/-- Equivalence identifying `QuasiChar G` with `PontryaginDual M.kerSubgroup × ℂ` via
kernel-subgroup restriction and infinitesimal slope along `M.expOneParam`. -/
noncomputable def quasiCharEquiv : _root_.PontryaginDual M.kerSubgroup × ℂ ≃ QuasiChar G where
  toFun p := M.quasiCharOfPair p.1 p.2
  invFun c := (M.restrictNormOne c, charSlope M.expOneParam c)
  left_inv p := Prod.ext (M.restrictNormOne_quasiCharOfPair p.1 p.2)
    (M.charSlope_expOneParam_quasiCharOfPair p.1 p.2)
  right_inv c := M.quasiCharOfPair_decompose c

@[simp]
theorem quasiCharEquiv_apply (p : _root_.PontryaginDual M.kerSubgroup × ℂ) :
    M.quasiCharEquiv p = M.quasiCharOfPair p.1 p.2 :=
  rfl

@[simp]
theorem quasiCharEquiv_symm_apply (c : QuasiChar G) :
    M.quasiCharEquiv.symm c = (M.restrictNormOne c, charSlope M.expOneParam c) :=
  rfl

/-- For a fixed kernel-subgroup unitary character `ω`, the fiber parameterization
`s ↦ M.quasiCharOfPair ω s` is continuous in `s : ℂ`. -/
@[continuity, fun_prop]
theorem continuous_quasiCharOfPair_right (ω : _root_.PontryaginDual M.kerSubgroup) :
    Continuous (M.quasiCharOfPair ω) := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry (M.quasiCharOfPair ω) ?_
  have h1 : Continuous (fun p : ℂ × G ↦ circleToUnitsCont (ω (M.splittingEquiv p.2).1)) :=
    circleToUnitsCont.continuous.comp
      (ω.continuous.comp (continuous_fst.comp (M.splittingEquiv.continuous.comp continuous_snd)))
  have h2 : Continuous (fun p : ℂ × G ↦ M.normCpowQuasiChar p.1 p.2) := by
    rw [Units.continuous_iff]
    have hval : Continuous (fun p : ℂ × G ↦ Complex.exp (p.1 * (M.logNorm p.2 : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_fst.mul
          (Complex.continuous_ofReal.comp (M.continuous_logNorm.comp continuous_snd)))
    refine ⟨hval, ?_⟩
    have hinv : (fun p : ℂ × G ↦ ((M.normCpowQuasiChar p.1 p.2)⁻¹ : ℂˣ).val) =
        fun p ↦ (Complex.exp (p.1 * (M.logNorm p.2 : ℂ)))⁻¹ :=
      funext fun _ ↦ Units.val_inv_eq_inv_val _
    rw [hinv]
    exact hval.inv₀ fun _ ↦ Complex.exp_ne_zero _
  exact h1.mul h2

end FiberParameterization

section StripAndFiber

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (M : ModulatedGroup G)

/-- The vertical strip `{c : QuasiChar G | M.exponent c ∈ I}` of quasi-characters with real
exponent in `I`. -/
def quasiCharStrip (I : Set ℝ) : Set (QuasiChar G) :=
  {c | M.exponent c ∈ I}

/-- The fiber `{c : QuasiChar G | M.restrictNormOne c = ω}` of quasi-characters restricting to
`ω` on `M.kerSubgroup`. -/
def quasiCharFiber (ω : _root_.PontryaginDual M.kerSubgroup) : Set (QuasiChar G) :=
  {c | M.restrictNormOne c = ω}

/-- The vertical strip fiber `{c : QuasiChar G | M.exponent c ∈ I ∧ M.restrictNormOne c = ω}`. -/
def quasiCharStripFiber (I : Set ℝ) (ω : _root_.PontryaginDual M.kerSubgroup) :
    Set (QuasiChar G) :=
  {c | M.exponent c ∈ I ∧ M.restrictNormOne c = ω}

@[simp]
theorem mem_quasiCharStrip {I : Set ℝ} {c : QuasiChar G} :
    c ∈ M.quasiCharStrip I ↔ M.exponent c ∈ I :=
  Iff.rfl

@[simp]
theorem mem_quasiCharFiber {ω : _root_.PontryaginDual M.kerSubgroup} {c : QuasiChar G} :
    c ∈ M.quasiCharFiber ω ↔ M.restrictNormOne c = ω :=
  Iff.rfl

@[simp]
theorem mem_quasiCharStripFiber {I : Set ℝ} {ω : _root_.PontryaginDual M.kerSubgroup}
    {c : QuasiChar G} :
    c ∈ M.quasiCharStripFiber I ω ↔ M.exponent c ∈ I ∧ M.restrictNormOne c = ω :=
  Iff.rfl

/-- `M.quasiCharStripFiber I ω` is the intersection of `M.quasiCharStrip I` and
`M.quasiCharFiber ω`. -/
theorem quasiCharStripFiber_eq_inter (I : Set ℝ) (ω : _root_.PontryaginDual M.kerSubgroup) :
    M.quasiCharStripFiber I ω = M.quasiCharStrip I ∩ M.quasiCharFiber ω :=
  rfl

end StripAndFiber

section StripFiberEquiv

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : ModulatedGroup G)

/-- A quasi-character lies in the strip fiber `M.quasiCharStripFiber I ω` if and only if it has
the form `M.quasiCharOfPair ω s` with `s.re ∈ I`. -/
theorem mem_quasiCharStripFiber_iff_exists_complex {I : Set ℝ}
    {ω : _root_.PontryaginDual M.kerSubgroup} {c : QuasiChar G} :
    c ∈ M.quasiCharStripFiber I ω ↔ ∃ s : ℂ, s.re ∈ I ∧ c = M.quasiCharOfPair ω s := by
  constructor
  · rintro ⟨hσ, hω⟩
    refine ⟨charSlope M.expOneParam c, ?_, ?_⟩
    · rwa [← M.exponent_eq_re_charSlope c]
    · rw [← hω, M.quasiCharOfPair_decompose]
  · rintro ⟨s, hs, rfl⟩
    simp [hs]

/-- `M.quasiCharOfPair ω s` lies in the strip fiber `M.quasiCharStripFiber I ω` if and only if
`s.re ∈ I`. -/
theorem quasiCharOfPair_mem_quasiCharStripFiber_iff {I : Set ℝ}
    {ω : _root_.PontryaginDual M.kerSubgroup} {s : ℂ} :
    M.quasiCharOfPair ω s ∈ M.quasiCharStripFiber I ω ↔ s.re ∈ I := by
  simp

end StripFiberEquiv

end PaperLib.LocallyConvex.ModulatedGroup
