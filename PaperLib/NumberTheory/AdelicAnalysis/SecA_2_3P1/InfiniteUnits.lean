module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Connected

/-!
# Infinite Ideles, the Logarithm Homomorphism, and Its Kernel

For a number field `K`, the infinite idele group `GL₁(𝔸_{K, ∞}) = (InfiniteAdeleRing K)ˣ` admits
the archimedean norm homomorphism `infiniteNorm K : (InfiniteAdeleRing K)ˣ →* ℝ≥0ˣ`, whose
kernel `infiniteNormOne K` is the closed subgroup of norm-one infinite ideles, and the logarithm
homomorphism `logMap K : Additive (InfiniteAdeleRing K)ˣ →+ (InfinitePlace K → ℝ)` given at each
infinite place `v` by `log |g_v|_v`.

The image of `infiniteNormOne K` under `logMapFun K` is the trace-zero hyperplane
`logHyperplane K = {x : InfinitePlace K → ℝ | ∑ v, x v = 0}`. Using the topological group
isomorphism `mixedUnitsEquiv K : (InfiniteAdeleRing K)ˣ ≃ₜ* MixedUnits K`, we show that
`logMapFun K` is a proper, continuous, surjective homomorphism with continuous exponential section
`expSectionFun K`, and that its kernel `logKer K` is a compact subgroup topologically isomorphic to
`CompactLogKernel K = ({w // w.IsReal} → rootsOfUnity 2 ℝ) × ({w // w.IsComplex} → Circle)`.

## Main definitions

* `NumberField.AdelicAnalysis.infinitePlaceUnit`:
  projection `(InfiniteAdeleRing K)ˣ →* w.Completionˣ`.
* `NumberField.AdelicAnalysis.infiniteNorm`, `NumberField.AdelicAnalysis.infiniteNormOne`:
  archimedean idele norm `| · |_∞` and its norm-one kernel `GL₁(𝔸_{K, ∞})¹`.
* `NumberField.AdelicAnalysis.expSectionFun`, `NumberField.AdelicAnalysis.expSectionNormOne`:
  continuous exponential sections of the logarithm map.
* `NumberField.AdelicAnalysis.logMapFun`, `NumberField.AdelicAnalysis.logMap`,
  `NumberField.AdelicAnalysis.logMapMonoidHom`: archimedean logarithm map `g ↦ (log |g_v|_v)_v`.
* `NumberField.AdelicAnalysis.logHyperplane`: trace-zero hyperplane `H_log ⊂ ℝ^{S_∞}`.
* `NumberField.AdelicAnalysis.logMapNormOne`, `NumberField.AdelicAnalysis.logMapNormOneFun`:
  restriction of the logarithm map to `infiniteNormOne K → logHyperplane K`.
* `NumberField.AdelicAnalysis.mixedUnitsEquiv`: continuous multiplicative isomorphism
  `GL₁(𝔸_{K, ∞}) ≃ₜ* ({w // w.IsReal} → ℝˣ) × ({w // w.IsComplex} → ℂˣ)`.
* `NumberField.AdelicAnalysis.logKer`, `NumberField.AdelicAnalysis.CompactLogKernel`,
  `NumberField.AdelicAnalysis.logKerEquiv`: kernel `ker L` and topological group isomorphism
  `ker L ≃ₜ* (μ₂)^{r₁} × U(1)^{r₂}`.

## Main results

* `NumberField.AdelicAnalysis.logMapFun_surjective`: `logMapFun K` is surjective.
* `NumberField.AdelicAnalysis.logMapFun_mem_logHyperplane_iff`:
  `logMapFun K g ∈ logHyperplane K ↔ g ∈ infiniteNormOne K`.
* `NumberField.AdelicAnalysis.logMapFun_image_infiniteNormOne`:
  `logMapFun K '' (infiniteNormOne K) = logHyperplane K`.
* `NumberField.AdelicAnalysis.isProperMap_logMapFun`: `logMapFun K` is proper.
* `NumberField.AdelicAnalysis.isProperMap_logMapNormOneFun`: `logMapNormOneFun K` is proper.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

noncomputable section

open Complex Filter Metric NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion Set Topology
open scoped NNReal

namespace NumberField.AdelicAnalysis

section NormAndLog

variable {K : Type*} [Field K]

/-- Coordinate projection of an infinite idele onto the unit group of the completion at `w`. -/
def infinitePlaceUnit (w : InfinitePlace K) : (InfiniteAdeleRing K)ˣ →* w.Completionˣ :=
  Units.map (Pi.evalMonoidHom (fun v : InfinitePlace K ↦ v.Completion) w)

@[simp]
theorem coe_infinitePlaceUnit (w : InfinitePlace K) (g : (InfiniteAdeleRing K)ˣ) :
    (infinitePlaceUnit w g : w.Completion) = (g : InfiniteAdeleRing K) w :=
  (rfl)

@[simp]
theorem infinitePlaceUnit_ofCompletion_self
    (w : InfinitePlace K) (u : w.Completionˣ) :
    infinitePlaceUnit w (Units.map (InfiniteAdeleRing.ofCompletion w) u) = u := by
  classical
  ext
  simp [coe_infinitePlaceUnit]

@[simp]
theorem infinitePlaceUnit_ofCompletion_of_ne
    {w w' : InfinitePlace K} (h : w ≠ w') (u : w'.Completionˣ) :
    infinitePlaceUnit w (Units.map (InfiniteAdeleRing.ofCompletion w') u) = 1 := by
  classical
  ext
  simp [coe_infinitePlaceUnit, InfiniteAdeleRing.ofCompletion_apply, h]

@[continuity, fun_prop]
theorem continuous_infinitePlaceUnit (w : InfinitePlace K) : Continuous (infinitePlaceUnit w) :=
  (continuous_apply w).units_map _

/-- Two infinite ideles with identical local components at every infinite place are equal. -/
theorem infiniteAdeleUnits_ext {g₁ g₂ : (InfiniteAdeleRing K)ˣ}
    (h : ∀ w : InfinitePlace K, infinitePlaceUnit w g₁ = infinitePlaceUnit w g₂) : g₁ = g₂ :=
  Units.ext <| funext fun w ↦ congrArg Units.val (h w)

/-- Every local coordinate of an infinite idele is nonzero. -/
theorem infinitePlaceUnit_ne_zero (w : InfinitePlace K) (g : (InfiniteAdeleRing K)ˣ) :
    (infinitePlaceUnit w g : w.Completion) ≠ 0 :=
  Units.ne_zero _

/-- The normalized absolute value of each local coordinate of an infinite idele is positive. -/
theorem completionNormalizedAbsValue_infinitePlaceUnit_pos (w : InfinitePlace K)
    (g : (InfiniteAdeleRing K)ˣ) :
    0 < completionNormalizedAbsValue w (infinitePlaceUnit w g) := by
  rw [completionNormalizedAbsValue_apply]
  exact pow_pos (norm_pos_iff.mpr (infinitePlaceUnit_ne_zero w g)) _

/-- Exponential section at a single infinite place: `t ↦ ofReal w (exp (t / w.mult))`. -/
def expRealCompletion (w : InfinitePlace K) : Multiplicative ℝ →* w.Completionˣ where
  toFun t := Units.mk0 (Completion.ofReal w (Real.exp (Multiplicative.toAdd t / w.mult))) <| by
    intro h0
    have hexp : Real.exp (Multiplicative.toAdd t / w.mult) = 0 :=
      (Completion.ofReal w).injective (by rw [map_zero]; exact h0)
    exact Real.exp_ne_zero _ hexp
  map_one' := by
    ext
    simp
  map_mul' t₁ t₂ := by
    ext
    simp [add_div, Real.exp_add, map_mul]

@[simp]
theorem coe_expRealCompletion (w : InfinitePlace K) (t : Multiplicative ℝ) :
    (expRealCompletion w t : w.Completion) =
      Completion.ofReal w (Real.exp (Multiplicative.toAdd t / w.mult)) :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_expRealCompletion (w : InfinitePlace K) : Continuous (expRealCompletion w) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (Completion.continuous_ofReal w).comp
      (Real.continuous_exp.comp (continuous_toAdd.div_const _))
  · have hinv : (fun t : Multiplicative ℝ ↦
        (((expRealCompletion w t)⁻¹ : w.Completionˣ) : w.Completion)) =
        fun t ↦ Completion.ofReal w (Real.exp (-(Multiplicative.toAdd t / w.mult))) := by
      funext t
      rw [← map_inv (expRealCompletion w), coe_expRealCompletion, toAdd_inv, neg_div]
    change Continuous fun t : Multiplicative ℝ ↦
      (((expRealCompletion w t)⁻¹ : w.Completionˣ) : w.Completion)
    rw [hinv]
    exact (Completion.continuous_ofReal w).comp
      (Real.continuous_exp.comp (continuous_toAdd.div_const _).neg)

theorem completionNormalizedAbsValue_expRealCompletion (w : InfinitePlace K)
    (t : Multiplicative ℝ) :
    completionNormalizedAbsValue w (expRealCompletion w t) =
      Real.exp (Multiplicative.toAdd t) := by
  rw [coe_expRealCompletion, completionNormalizedAbsValue_ofReal,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  have hm : (w.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr w.mult_ne_zero
  field_simp [hm]

variable (K) in
/-- Continuous exponential section `(InfinitePlace K → ℝ) → (InfiniteAdeleRing K)ˣ` sending `y`
to `(ofReal w (exp (y w / w.mult)))_w`. -/
def expSectionFun (y : InfinitePlace K → ℝ) : (InfiniteAdeleRing K)ˣ :=
  MulEquiv.piUnits.symm fun w ↦ expRealCompletion w (Multiplicative.ofAdd (y w))

@[simp]
theorem infinitePlaceUnit_expSectionFun (y : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    infinitePlaceUnit w (expSectionFun K y) = expRealCompletion w (Multiplicative.ofAdd (y w)) := by
  ext
  rfl

@[simp]
theorem expSectionFun_zero : expSectionFun K 0 = 1 := by
  refine infiniteAdeleUnits_ext fun w ↦ ?_
  simp

theorem expSectionFun_add (y₁ y₂ : InfinitePlace K → ℝ) :
    expSectionFun K (y₁ + y₂) = expSectionFun K y₁ * expSectionFun K y₂ := by
  refine infiniteAdeleUnits_ext fun w ↦ ?_
  simp

@[continuity, fun_prop]
theorem continuous_expSectionFun : Continuous (expSectionFun K) :=
  ContinuousMulEquiv.piUnits.symm.continuous.comp
    (continuous_pi fun w ↦
      (continuous_expRealCompletion w).comp (continuous_ofAdd.comp (continuous_apply w)))

variable (K) in
/-- The archimedean logarithm map `L : GL₁(𝔸_{K, ∞}) → ℝ^{S_∞}`, sending `g` to
`(log |g_v|_v)_v`. -/
def logMapFun (g : (InfiniteAdeleRing K)ˣ) (v : InfinitePlace K) : ℝ :=
  Real.log (completionNormalizedAbsValue v (infinitePlaceUnit v g))

@[simp]
theorem logMapFun_apply (g : (InfiniteAdeleRing K)ˣ) (v : InfinitePlace K) :
    logMapFun K g v = Real.log (completionNormalizedAbsValue v (infinitePlaceUnit v g)) :=
  (rfl)

@[simp]
theorem logMapFun_one : logMapFun K 1 = 0 := by
  ext v
  simp

@[simp]
theorem logMapFun_mul (g₁ g₂ : (InfiniteAdeleRing K)ˣ) :
    logMapFun K (g₁ * g₂) = logMapFun K g₁ + logMapFun K g₂ := by
  ext v
  simp only [logMapFun_apply, Pi.add_apply, map_mul, Units.val_mul]
  exact Real.log_mul (completionNormalizedAbsValue_infinitePlaceUnit_pos v g₁).ne'
    (completionNormalizedAbsValue_infinitePlaceUnit_pos v g₂).ne'

@[simp]
theorem logMapFun_inv (g : (InfiniteAdeleRing K)ˣ) :
    logMapFun K g⁻¹ = -logMapFun K g := by
  ext v
  simp only [logMapFun_apply, Pi.neg_apply, map_inv, Units.val_inv_eq_inv_val, map_inv₀]
  exact Real.log_inv _

variable (K) in
/-- The archimedean logarithm homomorphism
`L : Additive (InfiniteAdeleRing K)ˣ →+ (InfinitePlace K → ℝ)`. -/
def logMap : Additive (InfiniteAdeleRing K)ˣ →+ (InfinitePlace K → ℝ) where
  toFun g := logMapFun K g.toMul
  map_zero' := logMapFun_one
  map_add' g₁ g₂ := logMapFun_mul g₁.toMul g₂.toMul

@[simp]
theorem logMap_apply (g : Additive (InfiniteAdeleRing K)ˣ) (v : InfinitePlace K) :
    logMap K g v = Real.log (completionNormalizedAbsValue v (infinitePlaceUnit v g.toMul)) :=
  (rfl)

variable (K) in
/-- The archimedean logarithm as a multiplicative homomorphism into
`Multiplicative (InfinitePlace K → ℝ)`. -/
def logMapMonoidHom : (InfiniteAdeleRing K)ˣ →* Multiplicative (InfinitePlace K → ℝ) where
  toFun g := Multiplicative.ofAdd (logMapFun K g)
  map_one' := by simp [logMapFun_one]
  map_mul' g₁ g₂ := by simp [logMapFun_mul]

@[simp]
theorem logMapMonoidHom_apply (g : (InfiniteAdeleRing K)ˣ) :
    Multiplicative.toAdd (logMapMonoidHom K g) = logMapFun K g :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_logMapFun : Continuous (logMapFun K) := by
  refine continuous_pi fun v ↦ Continuous.log ?_ fun g ↦
    (completionNormalizedAbsValue_infinitePlaceUnit_pos v g).ne'
  exact (continuous_completionNormalizedAbsValue v).comp
    ((continuous_apply v).comp Units.continuous_val)

@[continuity, fun_prop]
theorem continuous_logMap : Continuous (logMap K) :=
  continuous_logMapFun.comp continuous_toMul

@[simp]
theorem logMapFun_expSectionFun (y : InfinitePlace K → ℝ) :
    logMapFun K (expSectionFun K y) = y := by
  ext v
  simp only [logMapFun_apply, infinitePlaceUnit_expSectionFun,
    completionNormalizedAbsValue_expRealCompletion, toAdd_ofAdd, Real.log_exp]

theorem logMapFun_surjective : Function.Surjective (logMapFun K) :=
  Function.RightInverse.surjective (logMapFun_expSectionFun (K := K))

variable (K) in
/-- The kernel `ker L ⊂ GL₁(𝔸_{K, ∞})` of the archimedean logarithm homomorphism. -/
def logKer : Subgroup (InfiniteAdeleRing K)ˣ :=
  (logMapMonoidHom K).ker

@[simp]
theorem mem_logKer_iff {g : (InfiniteAdeleRing K)ˣ} :
    g ∈ logKer K ↔ logMapFun K g = 0 := by
  simp [logKer, logMapMonoidHom, MonoidHom.mem_ker]

theorem isClosed_logKer : IsClosed (logKer K : Set (InfiniteAdeleRing K)ˣ) := by
  have h : (logKer K : Set (InfiniteAdeleRing K)ˣ) = (logMapFun K) ⁻¹' {0} := by
    ext g
    simp
  rw [h]
  exact isClosed_singleton.preimage continuous_logMapFun

variable [NumberField K]

private def infiniteNormAux (g : (InfiniteAdeleRing K)ˣ) : ℝ :=
  ∏ w : InfinitePlace K, completionNormalizedAbsValue w (infinitePlaceUnit w g)

private lemma infiniteNormAux_pos (g : (InfiniteAdeleRing K)ˣ) : 0 < infiniteNormAux g :=
  Finset.prod_pos fun w _ ↦ completionNormalizedAbsValue_infinitePlaceUnit_pos w g

private lemma infiniteNormAux_mul (g₁ g₂ : (InfiniteAdeleRing K)ˣ) :
    infiniteNormAux (g₁ * g₂) = infiniteNormAux g₁ * infiniteNormAux g₂ := by
  simp only [infiniteNormAux, map_mul, Units.val_mul, Finset.prod_mul_distrib]

variable (K) in
/-- The archimedean idele norm `| · |_∞ : GL₁(𝔸_{K, ∞}) →* ℝ>0`. -/
def infiniteNorm : (InfiniteAdeleRing K)ˣ →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun g := (infiniteNormAux g).toNNReal
      map_one' := by simp [infiniteNormAux]
      map_mul' g₁ g₂ := by
        rw [infiniteNormAux_mul, Real.toNNReal_mul (infiniteNormAux_pos g₁).le] }

theorem coe_infiniteNorm (g : (InfiniteAdeleRing K)ˣ) :
    ((infiniteNorm K g : ℝ≥0) : ℝ) =
      ∏ w : InfinitePlace K, completionNormalizedAbsValue w (infinitePlaceUnit w g) :=
  Real.coe_toNNReal _ (infiniteNormAux_pos g).le

theorem coe_infiniteNorm_eq_norm (g : (InfiniteAdeleRing K)ˣ) :
    ((infiniteNorm K g : ℝ≥0) : ℝ) = ‖(g : InfiniteAdeleRing K)‖ := by
  rw [coe_infiniteNorm, InfiniteAdeleRing.norm_def]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [completionNormalizedAbsValue_apply, coe_infinitePlaceUnit]

@[continuity, fun_prop]
theorem continuous_infiniteNorm : Continuous (infiniteNorm K) := by
  have haux : Continuous (infiniteNormAux (K := K)) :=
    continuous_finsetProd _ fun w _ ↦
      (continuous_completionNormalizedAbsValue w).comp
        ((continuous_apply w).comp Units.continuous_val)
  have hnn : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦ (infiniteNorm K g : ℝ≥0) :=
    continuous_real_toNNReal.comp haux
  exact Units.continuous_iff.mpr ⟨hnn, (hnn.comp continuous_inv).congr fun g ↦ by simp⟩

@[scoped simp]
theorem ideleNorm_ofInfiniteIdele (g : (InfiniteAdeleRing K)ˣ) :
    TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K g) =
      infiniteNorm K g := by
  apply Units.ext
  apply NNReal.eq
  rw [TauCeti.GlobalNumberFields.coe_ideleNorm, coe_infiniteNorm]
  have hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      ‖(v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K g) : v.adicCompletion K)‖ = 1 :=
    fun v ↦ by simp [IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord]
  rw [finprod_congr hfin, finprod_one, mul_one]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp only [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele,
    coe_infinitePlaceUnit]

variable (K) in
/-- The norm-one infinite ideles `GL₁(𝔸_{K, ∞})¹ := ker | · |_∞`. -/
def infiniteNormOne : Subgroup (InfiniteAdeleRing K)ˣ :=
  (infiniteNorm K).ker

@[simp]
theorem mem_infiniteNormOne_iff {g : (InfiniteAdeleRing K)ˣ} :
    g ∈ infiniteNormOne K ↔ infiniteNorm K g = 1 :=
  MonoidHom.mem_ker

theorem isClosed_infiniteNormOne : IsClosed (infiniteNormOne K : Set (InfiniteAdeleRing K)ˣ) :=
  isClosed_singleton.preimage continuous_infiniteNorm

theorem infiniteNorm_surjective : Function.Surjective (infiniteNorm K) := by
  intro t
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  refine ⟨Units.map (InfiniteAdeleRing.ofCompletion w) (completionNormSection w t), ?_⟩
  apply Units.ext
  apply NNReal.eq
  rw [coe_infiniteNorm, Finset.prod_eq_single w
    (fun v _ hv ↦ by simp [infinitePlaceUnit_ofCompletion_of_ne hv])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [infinitePlaceUnit_ofCompletion_self, completionNormalizedAbsValue_completionNormSection]

theorem sum_logMapFun_eq_real_log_infiniteNorm (g : (InfiniteAdeleRing K)ˣ) :
    ∑ v : InfinitePlace K, logMapFun K g v = Real.log ((infiniteNorm K g : ℝ≥0) : ℝ) := by
  rw [coe_infiniteNorm, Real.log_prod]
  · simp [logMapFun_apply]
  · intro v _
    exact (completionNormalizedAbsValue_infinitePlaceUnit_pos v g).ne'

theorem sum_logMapFun_eq_zero_iff {g : (InfiniteAdeleRing K)ˣ} :
    (∑ v : InfinitePlace K, logMapFun K g v = 0) ↔ g ∈ infiniteNormOne K := by
  rw [sum_logMapFun_eq_real_log_infiniteNorm, mem_infiniteNormOne_iff, Real.log_eq_zero]
  have hpos : 0 < ((infiniteNorm K g : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (infiniteNorm K g).ne_zero.bot_lt
  constructor
  · rintro (h | h | h)
    · linarith
    · exact Units.ext (NNReal.eq h)
    · linarith
  · intro h
    right; left
    simp [h]

variable (K) in
/-- The trace-zero logarithmic hyperplane `H_log := {x ∈ ℝ^{S_∞} : ∑ v, x v = 0}`. -/
def logHyperplane : Submodule ℝ (InfinitePlace K → ℝ) where
  carrier := {x | ∑ v : InfinitePlace K, x v = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib]
    rw [hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hx, mul_zero]

@[simp]
theorem mem_logHyperplane_iff {x : InfinitePlace K → ℝ} :
    x ∈ logHyperplane K ↔ ∑ v : InfinitePlace K, x v = 0 :=
  Iff.rfl

theorem isClosed_logHyperplane : IsClosed (logHyperplane K : Set (InfinitePlace K → ℝ)) :=
  isClosed_eq (continuous_finsetSum _ fun v _ ↦ continuous_apply v) continuous_const

theorem logMapFun_mem_logHyperplane_iff {g : (InfiniteAdeleRing K)ˣ} :
    logMapFun K g ∈ logHyperplane K ↔ g ∈ infiniteNormOne K :=
  sum_logMapFun_eq_zero_iff

theorem logKer_le_infiniteNormOne : logKer K ≤ infiniteNormOne K := fun g hg ↦
  logMapFun_mem_logHyperplane_iff.mp (by rw [mem_logKer_iff.mp hg]; exact zero_mem _)

theorem expSectionFun_mem_infiniteNormOne {x : logHyperplane K} :
    expSectionFun K x.1 ∈ infiniteNormOne K := by
  rw [← logMapFun_mem_logHyperplane_iff, logMapFun_expSectionFun]
  exact x.2

variable (K) in
/-- The continuous exponential section restricted to `H_log → GL₁(𝔸_{K, ∞})¹`. -/
def expSectionNormOne (x : logHyperplane K) : infiniteNormOne K :=
  ⟨expSectionFun K x.1, expSectionFun_mem_infiniteNormOne⟩

@[simp]
theorem coe_expSectionNormOne (x : logHyperplane K) :
    (expSectionNormOne K x : (InfiniteAdeleRing K)ˣ) = expSectionFun K x.1 :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_expSectionNormOne : Continuous (expSectionNormOne K) :=
  (continuous_expSectionFun.comp continuous_subtype_val).subtype_mk _

variable (K) in
/-- The logarithm map restricted to `GL₁(𝔸_{K, ∞})¹ → H_log`. -/
def logMapNormOneFun (g : infiniteNormOne K) : logHyperplane K :=
  ⟨logMapFun K g.1, logMapFun_mem_logHyperplane_iff.mpr g.2⟩

@[simp]
theorem coe_logMapNormOneFun (g : infiniteNormOne K) :
    (logMapNormOneFun K g : InfinitePlace K → ℝ) = logMapFun K g.1 :=
  (rfl)

@[simp]
theorem logMapNormOneFun_one : logMapNormOneFun K 1 = 0 :=
  Subtype.ext logMapFun_one

@[simp]
theorem logMapNormOneFun_mul (g₁ g₂ : infiniteNormOne K) :
    logMapNormOneFun K (g₁ * g₂) = logMapNormOneFun K g₁ + logMapNormOneFun K g₂ :=
  Subtype.ext (logMapFun_mul g₁.1 g₂.1)

@[simp]
theorem logMapNormOneFun_inv (g : infiniteNormOne K) :
    logMapNormOneFun K g⁻¹ = -logMapNormOneFun K g :=
  Subtype.ext (logMapFun_inv g.1)

@[simp]
theorem logMapNormOneFun_expSectionNormOne (x : logHyperplane K) :
    logMapNormOneFun K (expSectionNormOne K x) = x := by
  ext v
  simp only [coe_logMapNormOneFun, coe_expSectionNormOne, logMapFun_expSectionFun]

@[continuity, fun_prop]
theorem continuous_logMapNormOneFun : Continuous (logMapNormOneFun K) :=
  (continuous_logMapFun.comp continuous_subtype_val).subtype_mk _

theorem logMapNormOneFun_surjective : Function.Surjective (logMapNormOneFun K) :=
  Function.RightInverse.surjective (logMapNormOneFun_expSectionNormOne (K := K))

/-- The image of `GL₁(𝔸_{K, ∞})¹` under `L` is precisely the hyperplane `H_log`. -/
theorem logMapFun_image_infiniteNormOne :
    logMapFun K '' (infiniteNormOne K : Set (InfiniteAdeleRing K)ˣ) =
      (logHyperplane K : Set (InfinitePlace K → ℝ)) := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact logMapFun_mem_logHyperplane_iff.mpr hg
  · intro hx
    exact ⟨expSectionFun K x, expSectionFun_mem_infiniteNormOne (x := ⟨x, hx⟩),
      logMapFun_expSectionFun x⟩

variable (K) in
/-- The logarithm homomorphism on norm-one infinite ideles `Additive GL₁(𝔸_{K, ∞})¹ →+ H_log`. -/
def logMapNormOne : Additive (infiniteNormOne K) →+ logHyperplane K where
  toFun g := logMapNormOneFun K g.toMul
  map_zero' := logMapNormOneFun_one
  map_add' g₁ g₂ := logMapNormOneFun_mul g₁.toMul g₂.toMul

@[simp]
theorem logMapNormOne_apply (g : Additive (infiniteNormOne K)) :
    logMapNormOne K g = logMapNormOneFun K g.toMul :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_logMapNormOne : Continuous (logMapNormOne K) :=
  continuous_logMapNormOneFun.comp continuous_toMul

end NormAndLog

section MixedUnitsSplitting

variable (K : Type*) [Field K]

/-- Product of unit groups at real and complex infinite places. -/
abbrev MixedUnits :=
  ({w : InfinitePlace K // w.IsReal} → ℝˣ) × ({w : InfinitePlace K // w.IsComplex} → ℂˣ)

/-- Continuous multiplicative isomorphism `InfiniteAdeleRing K ≃ₜ* mixedEmbedding.mixedSpace K`. -/
def infiniteAdeleRingContinuousMulEquiv :
    InfiniteAdeleRing K ≃ₜ* mixedEmbedding.mixedSpace K where
  toMulEquiv := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toMulEquiv
  continuous_toFun := InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K
  continuous_invFun := InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K

private def prodMixedUnitsEquiv :
    (mixedEmbedding.mixedSpace K)ˣ ≃ₜ* MixedUnits K :=
  (ContinuousMulEquiv.prodUnits _ _).trans
    { toMulEquiv := MulEquiv.prodCongr MulEquiv.piUnits MulEquiv.piUnits
      continuous_toFun :=
        ContinuousMulEquiv.piUnits.continuous.prodMap ContinuousMulEquiv.piUnits.continuous
      continuous_invFun :=
        ContinuousMulEquiv.piUnits.symm.continuous.prodMap
          ContinuousMulEquiv.piUnits.symm.continuous }

/-- Continuous multiplicative isomorphism
`GL₁(𝔸_{K, ∞}) ≃ₜ* ({w // IsReal w} → ℝˣ) × ({w // IsComplex w} → ℂˣ)`. -/
def mixedUnitsEquiv : (InfiniteAdeleRing K)ˣ ≃ₜ* MixedUnits K :=
  (Units.mapContinuousMulEquiv (infiniteAdeleRingContinuousMulEquiv K)).trans
    (prodMixedUnitsEquiv K)

variable {K}

@[simp]
theorem mixedUnitsEquiv_apply_fst (g : (InfiniteAdeleRing K)ˣ)
    (w : {w : InfinitePlace K // w.IsReal}) :
    ((mixedUnitsEquiv K g).1 w : ℝ) =
      extensionEmbeddingOfIsReal w.2 (infinitePlaceUnit w.1 g) := by
  change ((InfiniteAdeleRing.ringEquiv_mixedSpace K (g : InfiniteAdeleRing K)).1 w) = _
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  rfl

@[simp]
theorem mixedUnitsEquiv_apply_snd (g : (InfiniteAdeleRing K)ˣ)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ((mixedUnitsEquiv K g).2 w : ℂ) =
      extensionEmbedding w.1 (infinitePlaceUnit w.1 g) := by
  change ((InfiniteAdeleRing.ringEquiv_mixedSpace K (g : InfiniteAdeleRing K)).2 w) = _
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  rfl

theorem mixedUnitsEquiv_symm_apply_infinitePlaceUnit_isReal
    (p : MixedUnits K) {w : InfinitePlace K} (hw : w.IsReal) :
    (infinitePlaceUnit w ((mixedUnitsEquiv K).symm p) : w.Completion) =
      (continuousMulEquivRealOfIsReal hw).symm (p.1 ⟨w, hw⟩ : ℝ) := by
  have h := congrArg (fun q : MixedUnits K ↦ (q.1 ⟨w, hw⟩ : ℝ))
    ((mixedUnitsEquiv K).apply_symm_apply p)
  rw [mixedUnitsEquiv_apply_fst] at h
  exact (continuousMulEquivRealOfIsReal hw).injective <| by
    rw [continuousMulEquivRealOfIsReal_apply, ContinuousMulEquiv.apply_symm_apply]
    exact h

theorem mixedUnitsEquiv_symm_apply_infinitePlaceUnit_isComplex
    (p : MixedUnits K) {w : InfinitePlace K} (hw : w.IsComplex) :
    (infinitePlaceUnit w ((mixedUnitsEquiv K).symm p) : w.Completion) =
      (continuousMulEquivComplexOfIsComplex hw).symm (p.2 ⟨w, hw⟩ : ℂ) := by
  have h := congrArg (fun q : MixedUnits K ↦ (q.2 ⟨w, hw⟩ : ℂ))
    ((mixedUnitsEquiv K).apply_symm_apply p)
  rw [mixedUnitsEquiv_apply_snd] at h
  exact (continuousMulEquivComplexOfIsComplex hw).injective <| by
    rw [continuousMulEquivComplexOfIsComplex_apply, ContinuousMulEquiv.apply_symm_apply]
    exact h

theorem completionNormalizedAbsValue_infinitePlaceUnit_isReal
    (g : (InfiniteAdeleRing K)ˣ) {v : InfinitePlace K} (hv : v.IsReal) :
    completionNormalizedAbsValue v (infinitePlaceUnit v g) =
      |((mixedUnitsEquiv K g).1 ⟨v, hv⟩ : ℝ)| := by
  rw [completionNormalizedAbsValue_of_isReal v hv, mixedUnitsEquiv_apply_fst,
    ← (isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _)]
  simp

theorem completionNormalizedAbsValue_infinitePlaceUnit_isComplex
    (g : (InfiniteAdeleRing K)ˣ) {v : InfinitePlace K} (hv : v.IsComplex) :
    completionNormalizedAbsValue v (infinitePlaceUnit v g) =
      ‖((mixedUnitsEquiv K g).2 ⟨v, hv⟩ : ℂ)‖ ^ 2 := by
  rw [completionNormalizedAbsValue_of_isComplex v hv, mixedUnitsEquiv_apply_snd,
    ← (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)]

theorem logMapFun_eq_real_log_sq_isReal (g : (InfiniteAdeleRing K)ˣ)
    {v : InfinitePlace K} (hv : v.IsReal) :
    logMapFun K g v = (2⁻¹ : ℝ) * Real.log (((mixedUnitsEquiv K g).1 ⟨v, hv⟩ : ℝ) ^ 2) := by
  rw [logMapFun_apply, completionNormalizedAbsValue_infinitePlaceUnit_isReal g hv, ← sq_abs,
    Real.log_pow, Nat.cast_ofNat]
  ring

theorem logMapFun_eq_log_normSq_isComplex (g : (InfiniteAdeleRing K)ˣ)
    {v : InfinitePlace K} (hv : v.IsComplex) :
    logMapFun K g v = Real.log (Complex.normSq ((mixedUnitsEquiv K g).2 ⟨v, hv⟩ : ℂ)) := by
  rw [logMapFun_apply, completionNormalizedAbsValue_infinitePlaceUnit_isComplex g hv,
    Complex.normSq_eq_norm_sq]

variable [NumberField K]

/-- The infinite idele group is Hausdorff. -/
scoped instance instT2SpaceInfiniteAdeleUnits : T2Space (InfiniteAdeleRing K)ˣ :=
  Units.isEmbedding_embedProduct.t2Space

/-- The infinite idele group is locally compact. -/
scoped instance instLocallyCompactSpaceInfiniteAdeleUnits :
    LocallyCompactSpace (InfiniteAdeleRing K)ˣ :=
  Units.isClosedEmbedding_embedProduct.locallyCompactSpace

/-- The infinite idele group is second-countable. -/
scoped instance instSecondCountableTopologyInfiniteAdeleUnits :
    SecondCountableTopology (InfiniteAdeleRing K)ˣ := by
  have : SecondCountableTopology (InfiniteAdeleRing K) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology
  have : SecondCountableTopology (InfiniteAdeleRing K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The norm-one infinite idele group is Hausdorff. -/
instance instT2SpaceInfiniteNormOne : T2Space (infiniteNormOne K) := inferInstance

/-- The norm-one infinite idele group is locally compact. -/
instance instLocallyCompactSpaceInfiniteNormOne : LocallyCompactSpace (infiniteNormOne K) :=
  isClosed_infiniteNormOne.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The norm-one infinite idele group is second-countable. -/
instance instSecondCountableTopologyInfiniteNormOne :
    SecondCountableTopology (infiniteNormOne K) :=
  IsEmbedding.subtypeVal.secondCountableTopology

end MixedUnitsSplitting

section Properness

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private lemma mem_compactBox_of_abs_logMapFun_le {B : ℝ}
    (g : (InfiniteAdeleRing K)ˣ) (hg : ∀ v : InfinitePlace K, |logMapFun K g v| ≤ B) :
    (g : InfiniteAdeleRing K) ∈
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm ''
        ((Set.univ.pi fun _ : {w : InfinitePlace K // w.IsReal} ↦
            Metric.closedBall (0 : ℝ) (Real.exp B)) ×ˢ
          (Set.univ.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦
            Metric.closedBall (0 : ℂ) (Real.exp (B / 2)))) := by
  refine ⟨InfiniteAdeleRing.ringEquiv_mixedSpace K (g : InfiniteAdeleRing K), ⟨?_, ?_⟩,
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_apply _⟩
  · intro w _
    simp only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, mem_closedBall_zero_iff,
      Real.norm_eq_abs]
    have hlog : |Real.log (|((mixedUnitsEquiv K g).1 w : ℝ)|)| ≤ B := by
      have h := hg w.1
      rw [logMapFun_apply, completionNormalizedAbsValue_infinitePlaceUnit_isReal g w.2] at h
      exact h
    have hle : Real.log (|((mixedUnitsEquiv K g).1 w : ℝ)|) ≤ B := le_trans (le_abs_self _) hlog
    have hexp : |((mixedUnitsEquiv K g).1 w : ℝ)| ≤ Real.exp B := by
      have hpos : 0 < |((mixedUnitsEquiv K g).1 w : ℝ)| :=
        abs_pos.mpr ((mixedUnitsEquiv K g).1 w).ne_zero
      have h := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log hpos] at h
    simpa [mixedUnitsEquiv_apply_fst] using hexp
  · intro w _
    simp only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, mem_closedBall_zero_iff]
    have hlog : |Real.log (‖((mixedUnitsEquiv K g).2 w : ℂ)‖ ^ 2)| ≤ B := by
      have h := hg w.1
      rw [logMapFun_apply, completionNormalizedAbsValue_infinitePlaceUnit_isComplex g w.2] at h
      exact h
    have hlog' : 2 * Real.log ‖((mixedUnitsEquiv K g).2 w : ℂ)‖ ≤ B := by
      rw [Real.log_pow, Nat.cast_ofNat] at hlog
      exact le_trans (le_abs_self _) hlog
    have hle : Real.log ‖((mixedUnitsEquiv K g).2 w : ℂ)‖ ≤ B / 2 := by linarith
    have hnorm : ‖((mixedUnitsEquiv K g).2 w : ℂ)‖ ≤ Real.exp (B / 2) := by
      have hpos : 0 < ‖((mixedUnitsEquiv K g).2 w : ℂ)‖ :=
        norm_pos_iff.mpr ((mixedUnitsEquiv K g).2 w).ne_zero
      have h := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log hpos] at h
    simpa [mixedUnitsEquiv_apply_snd] using hnorm

/-- The archimedean logarithm map `L : GL₁(𝔸_{K, ∞}) → ℝ^{S_∞}` is proper. -/
theorem isProperMap_logMapFun : IsProperMap (logMapFun K) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_logMapFun, fun C hC ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hC.isBounded
  set B := max R 0
  set K₁ : Set (InfiniteAdeleRing K) :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm ''
      ((Set.univ.pi fun _ : {w : InfinitePlace K // w.IsReal} ↦
          Metric.closedBall (0 : ℝ) (Real.exp B)) ×ˢ
        (Set.univ.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦
          Metric.closedBall (0 : ℂ) (Real.exp (B / 2))))
  have hK₁_compact : IsCompact K₁ := by
    refine IsCompact.image ?_ (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)
    exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  have hprod_compact : IsCompact (K₁ ×ˢ (MulOpposite.op '' K₁)) :=
    hK₁_compact.prod (hK₁_compact.image MulOpposite.continuous_op)
  have hpre_compact :
      IsCompact ((Units.embedProduct (InfiniteAdeleRing K)) ⁻¹'
        (K₁ ×ˢ (MulOpposite.op '' K₁))) :=
    Units.isClosedEmbedding_embedProduct.isProperMap.isCompact_preimage hprod_compact
  have hsub : (logMapFun K) ⁻¹' C ⊆
      (Units.embedProduct (InfiniteAdeleRing K)) ⁻¹' (K₁ ×ˢ (MulOpposite.op '' K₁)) := by
    intro g hg
    have hbound : ∀ v : InfinitePlace K, |logMapFun K g v| ≤ B := fun v ↦ by
      have hv : ‖logMapFun K g v‖ ≤ R := (norm_le_pi_norm (logMapFun K g) v).trans (hR _ hg)
      exact (Real.norm_eq_abs _ ▸ hv).trans (le_max_left _ _)
    refine ⟨mem_compactBox_of_abs_logMapFun_le g hbound,
      ⟨((g⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K),
        mem_compactBox_of_abs_logMapFun_le g⁻¹ fun v ↦ ?_, rfl⟩⟩
    rw [logMapFun_inv, Pi.neg_apply, abs_neg]
    exact hbound v
  exact hpre_compact.of_isClosed_subset (hC.isClosed.preimage continuous_logMapFun) hsub

/-- The restricted logarithm map `L : GL₁(𝔸_{K, ∞})¹ → H_log` is proper. -/
theorem isProperMap_logMapNormOneFun : IsProperMap (logMapNormOneFun K) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_logMapNormOneFun, fun C hC ↦ ?_⟩
  have hC' : IsCompact ((Subtype.val : logHyperplane K → InfinitePlace K → ℝ) '' C) :=
    hC.image continuous_subtype_val
  have hpre : IsCompact ((logMapFun K) ⁻¹' (Subtype.val '' C)) :=
    isProperMap_logMapFun.isCompact_preimage hC'
  have hsub : (Subtype.val : infiniteNormOne K → (InfiniteAdeleRing K)ˣ) ''
      ((logMapNormOneFun K) ⁻¹' C) = (logMapFun K) ⁻¹' (Subtype.val '' C) := by
    ext g
    constructor
    · rintro ⟨⟨g, hg⟩, hgc, rfl⟩
      exact ⟨logMapNormOneFun K ⟨g, hg⟩, hgc, rfl⟩
    · rintro ⟨x, hxC, hgx⟩
      have hg1 : g ∈ infiniteNormOne K :=
        logMapFun_mem_logHyperplane_iff.mp (hgx ▸ x.2)
      refine ⟨⟨g, hg1⟩, ?_, rfl⟩
      have heq : logMapNormOneFun K ⟨g, hg1⟩ = x := Subtype.ext hgx.symm
      simpa [heq] using hxC
  exact isClosed_infiniteNormOne.isClosedEmbedding_subtypeVal.isCompact_iff.mpr (hsub ▸ hpre)

end Properness

section LogKernel

variable (K : Type*) [Field K]

/-- The compact topological group `(μ₂)^{r₁} × U(1)^{r₂}`. -/
abbrev CompactLogKernel :=
  ({w : InfinitePlace K // w.IsReal} → rootsOfUnity 2 ℝ) ×
    ({w : InfinitePlace K // w.IsComplex} → Circle)

private lemma mem_rootsOfUnity_two_real_iff_abs_eq_one (r : ℝˣ) :
    r ∈ rootsOfUnity 2 ℝ ↔ |(r : ℝ)| = 1 := by
  rw [mem_rootsOfUnity', ← sq_abs, sq_eq_one_iff]
  constructor
  · rintro (h | h)
    · exact h
    · linarith [abs_nonneg (r : ℝ)]
  · intro h
    exact Or.inl h

private lemma mem_logKer_iff_mixedUnits (g : (InfiniteAdeleRing K)ˣ) :
    g ∈ logKer K ↔
      (∀ w : {w : InfinitePlace K // w.IsReal}, ((mixedUnitsEquiv K g).1 w : ℝˣ) ∈
        rootsOfUnity 2 ℝ) ∧
      (∀ w : {w : InfinitePlace K // w.IsComplex}, ((mixedUnitsEquiv K g).2 w : ℂ) ∈
        Metric.sphere (0 : ℂ) 1) := by
  rw [mem_logKer_iff, funext_iff]
  constructor
  · intro hg
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · have h0 : Real.log (|((mixedUnitsEquiv K g).1 w : ℝ)|) = 0 := by
        have h := hg w.1
        rw [logMapFun_apply, completionNormalizedAbsValue_infinitePlaceUnit_isReal g w.2] at h
        exact h
      have hpos : 0 < |((mixedUnitsEquiv K g).1 w : ℝ)| :=
        abs_pos.mpr ((mixedUnitsEquiv K g).1 w).ne_zero
      have habs : |((mixedUnitsEquiv K g).1 w : ℝ)| = 1 := by
        rcases Real.log_eq_zero.mp h0 with h | h | h <;> linarith
      exact (mem_rootsOfUnity_two_real_iff_abs_eq_one _).mpr habs
    · have h0 : Real.log (‖((mixedUnitsEquiv K g).2 w : ℂ)‖ ^ 2) = 0 := by
        have h := hg w.1
        rw [logMapFun_apply, completionNormalizedAbsValue_infinitePlaceUnit_isComplex g w.2] at h
        exact h
      have hpos : 0 < ‖((mixedUnitsEquiv K g).2 w : ℂ)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr ((mixedUnitsEquiv K g).2 w).ne_zero)
      have hsq : ‖((mixedUnitsEquiv K g).2 w : ℂ)‖ ^ 2 = 1 := by
        rcases Real.log_eq_zero.mp h0 with h | h | h <;> linarith
      rw [mem_sphere_zero_iff_norm]
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h
      · linarith [norm_nonneg ((mixedUnitsEquiv K g).2 w : ℂ)]
  · rintro ⟨hr, hc⟩ v
    by_cases hv : v.IsReal
    · rw [logMapFun_apply, completionNormalizedAbsValue_infinitePlaceUnit_isReal g hv,
        (mem_rootsOfUnity_two_real_iff_abs_eq_one _).mp (hr ⟨v, hv⟩), Real.log_one]
      rfl
    · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
      have hnorm : ‖((mixedUnitsEquiv K g).2 ⟨v, hvc⟩ : ℂ)‖ = 1 := by
        simpa [mem_sphere_zero_iff_norm] using hc ⟨v, hvc⟩
      rw [logMapFun_apply, completionNormalizedAbsValue_infinitePlaceUnit_isComplex g hvc,
        hnorm, one_pow, Real.log_one]
      rfl

/-- Topological group isomorphism `ker L ≃ₜ* (μ₂)^{r₁} × U(1)^{r₂}`. -/
def logKerEquiv : logKer K ≃ₜ* CompactLogKernel K where
  toFun g :=
    (fun w ↦ ⟨(mixedUnitsEquiv K g.1).1 w, ((mem_logKer_iff_mixedUnits K g.1).mp g.2).1 w⟩,
     fun w ↦ ⟨(mixedUnitsEquiv K g.1).2 w, ((mem_logKer_iff_mixedUnits K g.1).mp g.2).2 w⟩)
  invFun p :=
    ⟨(mixedUnitsEquiv K).symm
      (fun w ↦ (p.1 w : ℝˣ), fun w ↦ Circle.toUnits (p.2 w)), by
      rw [mem_logKer_iff_mixedUnits]
      refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
      · simp
      · simp⟩
  left_inv g := by
    ext1
    apply (mixedUnitsEquiv K).injective
    refine Prod.ext (funext fun w ↦ Units.ext ?_) (funext fun w ↦ Units.ext ?_)
    · simp
    · change (((mixedUnitsEquiv K) ((mixedUnitsEquiv K).symm
        (fun w ↦ (mixedUnitsEquiv K g.1).1 w,
          fun w ↦ Circle.toUnits ⟨(mixedUnitsEquiv K g.1).2 w, _⟩))).2 w : ℂ) = _
      rw [ContinuousMulEquiv.apply_symm_apply]
      rfl
  right_inv p := by
    refine Prod.ext (funext fun w ↦ Subtype.ext (Units.ext ?_))
      (funext fun w ↦ Subtype.ext ?_)
    · simp
    · change (((mixedUnitsEquiv K) ((mixedUnitsEquiv K).symm
        (fun w ↦ (p.1 w : ℝˣ), fun w ↦ Circle.toUnits (p.2 w)))).2 w : ℂ) = (p.2 w : ℂ)
      rw [ContinuousMulEquiv.apply_symm_apply]
      rfl
  map_mul' g₁ g₂ := by
    refine Prod.ext (funext fun w ↦ Subtype.ext (Units.ext ?_))
      (funext fun w ↦ Subtype.ext ?_)
    · simp [map_mul]
    · change ((mixedUnitsEquiv K (g₁.1 * g₂.1)).2 w : ℂ) =
        ((mixedUnitsEquiv K g₁.1).2 w : ℂ) * ((mixedUnitsEquiv K g₂.1).2 w : ℂ)
      rw [map_mul]
      rfl
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun w ↦ Continuous.subtype_mk ?_ _)
      (continuous_pi fun w ↦ Continuous.subtype_mk ?_ _)
    · exact (continuous_apply w).comp
        (continuous_fst.comp ((mixedUnitsEquiv K).continuous.comp continuous_subtype_val))
    · exact Units.continuous_val.comp
        ((continuous_apply w).comp
          (continuous_snd.comp ((mixedUnitsEquiv K).continuous.comp continuous_subtype_val)))
  continuous_invFun := by
    refine Continuous.subtype_mk ((mixedUnitsEquiv K).symm.continuous.comp ?_) _
    refine Continuous.prodMk (continuous_pi fun w ↦ ?_) (continuous_pi fun w ↦ ?_)
    · exact continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)
    · refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · exact continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd)
      · have hinv : (fun p : CompactLogKernel K ↦ (((Circle.toUnits (p.2 w))⁻¹ : ℂˣ) : ℂ)) =
            fun p ↦ (((p.2 w)⁻¹ : Circle) : ℂ) := funext fun p ↦ by
          rw [← map_inv Circle.toUnits]
          rfl
        change Continuous fun p : CompactLogKernel K ↦ (((Circle.toUnits (p.2 w))⁻¹ : ℂˣ) : ℂ)
        rw [hinv]
        exact continuous_subtype_val.comp ((continuous_inv (G := Circle)).comp
          ((continuous_apply w).comp continuous_snd))

variable {K}

@[simp]
theorem coe_logKerEquiv_apply_fst (g : logKer K) (w : {w : InfinitePlace K // w.IsReal}) :
    ((logKerEquiv K g).1 w : ℝˣ) = (mixedUnitsEquiv K g.1).1 w := by
  simp [logKerEquiv]

@[simp]
theorem coe_logKerEquiv_apply_snd (g : logKer K) (w : {w : InfinitePlace K // w.IsComplex}) :
    ((logKerEquiv K g).2 w : ℂ) = ((mixedUnitsEquiv K g.1).2 w : ℂ) := by
  simp [logKerEquiv]

@[simp]
theorem mixedUnitsEquiv_coe_logKerEquiv_symm (p : CompactLogKernel K) :
    mixedUnitsEquiv K ((logKerEquiv K).symm p : (InfiniteAdeleRing K)ˣ) =
      (fun w ↦ (p.1 w : ℝˣ), fun w ↦ Circle.toUnits (p.2 w)) := by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ Units.ext ?_)
  · rw [← coe_logKerEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply]
  · rw [← coe_logKerEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply]
    rfl

variable [NumberField K]

/-- The kernel of the archimedean logarithm homomorphism is compact. -/
instance instCompactSpaceLogKer : CompactSpace (logKer K) :=
  (logKerEquiv K).toHomeomorph.symm.compactSpace

end LogKernel

end NumberField.AdelicAnalysis
