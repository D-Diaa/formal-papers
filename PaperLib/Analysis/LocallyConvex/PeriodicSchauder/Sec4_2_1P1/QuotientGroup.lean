/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Differential
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# The Compact Quotient Group $\mathbb{R}_{>0} / \gamma^{\mathbb{Z}}$, Haar Measure, and Characters

Foundational group-theoretic, topological, measure-theoretic, and differential-operator bridges
for the multiplicative positive reals $\mathbb{R}_{>0}$ (realized canonically as `ℝ≥0ˣ`), the
discrete monogenic subgroup $\gamma^{\mathbb{Z}} \subset \mathbb{R}_{>0}$ for $\gamma > 1$, and
the compact Hausdorff locally compact abelian quotient $\mathbb{R}_{>0} / \gamma^{\mathbb{Z}}$:

1. **Exponential–logarithmic isomorphism $\mathbb{R} \simeq \mathbb{R}_{>0}$**:
   `LocallyConvex.posRealUnit`, `LocallyConvex.expPosReal`, `LocallyConvex.logPosReal`, and the
   topological group isomorphism `LocallyConvex.expPosRealEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`.
2. **Monogenic subgroup $\gamma^{\mathbb{Z}}$ and circle identification**:
   `LocallyConvex.gammaSubgroup γ hγ` (`= Subgroup.zpowers (posRealUnit γ _)`) and the canonical
   topological group isomorphism `LocallyConvex.posRealQuotEquivAddCircle γ hγ` between
   `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` and `Multiplicative (AddCircle (Real.log γ))`, yielding
   `CompactSpace`, `T2Space`, `LocallyCompactSpace`, `SecondCountableTopology`, and `BorelSpace`.
3. **Quotient Haar measure $\mu_\gamma$ and fundamental-domain integration**:
   `LocallyConvex.posRealQuotHaar γ hγ` (the unique left-invariant Haar measure of total mass
   $\log \gamma$ corresponding to $dt/t$ on $\mathbb{R}_{>0}$ and counting measure on
   $\gamma^{\mathbb{Z}}$), its normalization `LocallyConvex.posRealQuotHaarProb γ hγ`, and the
   exact interval-integral formulas over $[0, \log \gamma]$ and $[1, \gamma]$ against $dt/t$.
4. **Continuous characters $\chi_m$ ($m \in \mathbb{Z}$) and Euler derivative conjugacy**:
   `LocallyConvex.posRealQuotChar γ hγ m` and `LocallyConvex.posRealQuotCharFun γ hγ m`, their
   characterization as all continuous characters of $\mathbb{R}_{>0} / \gamma^{\mathbb{Z}}$, and
   exact conjugacy between `MeasureTheory.eulerHomogOp^[k]` on $(0, \infty)$ and `iteratedDeriv k`
   along `Real.exp`.

## Main declarations

- `LocallyConvex.posRealUnit`, `LocallyConvex.expPosReal`, `LocallyConvex.logPosReal`,
  `LocallyConvex.expPosRealEquiv`
- `LocallyConvex.gammaSubgroup`, `LocallyConvex.gammaSubgroup_eq_zpowers`,
  `LocallyConvex.posRealQuotEquivAddCircle`, `LocallyConvex.posRealQuotHomeomorphAddCircle`
- `LocallyConvex.posRealQuotHaar`, `LocallyConvex.posRealQuotHaarProb`,
  `LocallyConvex.posRealQuotHaar_univ`, `LocallyConvex.posRealQuotHaar_eq_smul_prob`,
  `LocallyConvex.integral_posRealQuotHaar_eq_intervalIntegral_log`,
  `LocallyConvex.integral_posRealQuotHaar_eq_intervalIntegral_Icc`
- `LocallyConvex.posRealQuotChar`, `LocallyConvex.posRealQuotCharFun`,
  `LocallyConvex.posRealQuotCharFun_mk`, `LocallyConvex.existsUnique_posRealQuotChar_eq`,
  `LocallyConvex.posRealQuotChar_unique_of_comp_mk`
- `LocallyConvex.contDiff_comp_exp_iff_contDiffOn_Ioi`,
  `LocallyConvex.eulerHomogOp_iterate_eq_iteratedDeriv_comp_exp`

## Source correspondence

Supports monogenic periodization and the exponential system on
$\mathbb{R}_{>0} / \gamma^{\mathbb{Z}}$ (group structure, quotient Haar measure $\mu_\gamma$,
characters $\chi_m$, integral formula over $[1, \gamma]$, and Euler operator $t \partial_t$ along
the quotient $1$-parameter subgroup).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace LocallyConvex

/-! ### 1. Positive reals `ℝ≥0ˣ` and the exponential–logarithmic isomorphism -/

section PosRealExpLog

/-- Canonical embedding of a positive real number `t` (`0 < t`) into the multiplicative group
`ℝ≥0ˣ`. -/
noncomputable def posRealUnit (t : ℝ) (ht : 0 < t) : ℝ≥0ˣ :=
  Units.mk0 ⟨t, ht.le⟩ (NNReal.coe_ne_zero.mp ht.ne')

@[simp, grind =]
theorem coe_posRealUnit (t : ℝ) (ht : 0 < t) : ((posRealUnit t ht : ℝ≥0) : ℝ) = t := rfl

private theorem posReal_coe_pos (t : ℝ≥0ˣ) : (0 : ℝ) < (t : ℝ≥0) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)

private theorem posReal_coe_ne_zero (t : ℝ≥0ˣ) : ((t : ℝ≥0) : ℝ) ≠ 0 :=
  (posReal_coe_pos t).ne'

private theorem posReal_ext {s t : ℝ≥0ˣ} (h : ((s : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ)) : s = t :=
  Units.ext (NNReal.eq h)

@[simp, grind =]
theorem posRealUnit_one : posRealUnit 1 zero_lt_one = 1 :=
  posReal_ext rfl

@[simp, grind =]
theorem posRealUnit_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    posRealUnit (s * t) (mul_pos hs ht) = posRealUnit s hs * posRealUnit t ht :=
  posReal_ext rfl

@[simp, grind =]
theorem posRealUnit_inv {t : ℝ} (ht : 0 < t) :
    posRealUnit t⁻¹ (inv_pos.mpr ht) = (posRealUnit t ht)⁻¹ :=
  posReal_ext (by simp)

@[simp, grind =]
theorem posRealUnit_zpow {t : ℝ} (ht : 0 < t) (k : ℤ) :
    posRealUnit (t ^ k) (zpow_pos ht k) = posRealUnit t ht ^ k := by
  refine posReal_ext ?_
  rw [coe_posRealUnit, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, coe_posRealUnit]

/-- Coercion of a product in `ℝ≥0ˣ` to `ℝ`. -/
@[simp, grind =]
theorem coe_posReal_mul (s t : ℝ≥0ˣ) :
    (((s * t : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ((s : ℝ≥0) : ℝ) * ((t : ℝ≥0) : ℝ) := rfl

private theorem coe_posReal_zpow (t : ℝ≥0ˣ) (k : ℤ) :
    (((t ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = (((t : ℝ≥0) : ℝ)) ^ k := by
  rw [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]

/-- Coercion of `1 : ℝ≥0ˣ` to `ℝ`. -/
@[simp, grind =]
theorem coe_posReal_one : (((1 : ℝ≥0ˣ) : ℝ≥0) : ℝ) = 1 := rfl

/-- The exponential map `ℝ → ℝ≥0ˣ`, sending `u` to `exp u`. -/
noncomputable def expPosReal (u : ℝ) : ℝ≥0ˣ :=
  posRealUnit (Real.exp u) (Real.exp_pos u)

/-- The logarithmic map `ℝ≥0ˣ → ℝ`, sending `t` to `log t`. -/
noncomputable def logPosReal (t : ℝ≥0ˣ) : ℝ :=
  Real.log ((t : ℝ≥0) : ℝ)

@[simp, grind =]
theorem coe_expPosReal (u : ℝ) : ((expPosReal u : ℝ≥0) : ℝ) = Real.exp u := rfl

theorem logPosReal_def (t : ℝ≥0ˣ) : logPosReal t = Real.log ((t : ℝ≥0) : ℝ) := rfl

@[simp, grind =]
theorem logPosReal_expPosReal (u : ℝ) : logPosReal (expPosReal u) = u := by
  simp [logPosReal, expPosReal]

@[simp, grind =]
theorem expPosReal_logPosReal (t : ℝ≥0ˣ) : expPosReal (logPosReal t) = t :=
  posReal_ext (by simp [expPosReal, logPosReal, Real.exp_log (posReal_coe_pos t)])

@[simp, grind =]
theorem expPosReal_zero : expPosReal 0 = 1 :=
  posReal_ext (by simp)

@[simp, grind =]
theorem expPosReal_add (u v : ℝ) : expPosReal (u + v) = expPosReal u * expPosReal v :=
  posReal_ext (by simp [Real.exp_add])

@[simp, grind =]
theorem expPosReal_neg (u : ℝ) : expPosReal (-u) = (expPosReal u)⁻¹ :=
  posReal_ext (by simp [Real.exp_neg])

/-- Integer-multiple law `Real.exp (k * u) = (Real.exp u) ^ k`. -/
theorem real_exp_int_mul (k : ℤ) (u : ℝ) : Real.exp ((k : ℝ) * u) = Real.exp u ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [add_mul, one_mul, Real.exp_add, ih, zpow_add_one₀ (Real.exp_pos u).ne']
  | pred n ih =>
    push_cast at ih ⊢
    rw [sub_mul, one_mul, Real.exp_sub, ih, zpow_sub_one₀ (Real.exp_pos u).ne', div_eq_mul_inv]

@[simp, grind =]
theorem expPosReal_int_mul (k : ℤ) (u : ℝ) : expPosReal ((k : ℝ) * u) = expPosReal u ^ k := by
  refine posReal_ext ?_
  rw [coe_expPosReal, coe_posReal_zpow, coe_expPosReal, real_exp_int_mul]

@[simp, grind =]
theorem logPosReal_one : logPosReal 1 = 0 := by
  simp [logPosReal]

@[simp, grind =]
theorem logPosReal_mul (s t : ℝ≥0ˣ) : logPosReal (s * t) = logPosReal s + logPosReal t := by
  simp [logPosReal, Real.log_mul (posReal_coe_ne_zero s) (posReal_coe_ne_zero t)]

@[simp, grind =]
theorem logPosReal_inv (t : ℝ≥0ˣ) : logPosReal t⁻¹ = -logPosReal t := by
  simp [logPosReal]

@[simp, grind =]
theorem logPosReal_zpow (t : ℝ≥0ˣ) (k : ℤ) : logPosReal (t ^ k) = (k : ℝ) * logPosReal t := by
  simp [logPosReal, Real.log_zpow]

/-- Continuity of `expPosReal : ℝ → ℝ≥0ˣ`. -/
@[fun_prop]
theorem continuous_expPosReal : Continuous expPosReal := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_real_toNNReal.comp Real.continuous_exp).congr fun u ↦ by
      ext; simp [expPosReal, Real.exp_nonneg]
  · refine (MulOpposite.continuous_op.comp
        (continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_neg))).congr fun u ↦ ?_
    apply MulOpposite.unop_injective
    ext
    simp [Real.exp_neg, Real.exp_nonneg]

/-- Continuity of `logPosReal : ℝ≥0ˣ → ℝ`. -/
@[fun_prop]
theorem continuous_logPosReal : Continuous logPosReal :=
  Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
    fun t ↦ posReal_coe_ne_zero t

/-- Canonical topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` given by `exp` and `log`. -/
noncomputable def expPosRealEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun u := expPosReal (Multiplicative.toAdd u)
  invFun t := Multiplicative.ofAdd (logPosReal t)
  left_inv u := by simp
  right_inv t := expPosReal_logPosReal t
  map_mul' u v := expPosReal_add (Multiplicative.toAdd u) (Multiplicative.toAdd v)
  continuous_toFun := continuous_expPosReal
  continuous_invFun := continuous_logPosReal

@[simp, grind =]
theorem expPosRealEquiv_apply (u : Multiplicative ℝ) :
    expPosRealEquiv u = expPosReal (Multiplicative.toAdd u) := rfl

@[simp, grind =]
theorem expPosRealEquiv_symm_apply (t : ℝ≥0ˣ) :
    expPosRealEquiv.symm t = Multiplicative.ofAdd (logPosReal t) := rfl

/-- `ℝ≥0ˣ` is a Polish space, transported from `ℝ` via `expPosRealEquiv`. -/
instance instPolishSpacePosReal : PolishSpace ℝ≥0ˣ := by
  have _ : PolishSpace (Multiplicative ℝ) := inferInstanceAs (PolishSpace ℝ)
  exact expPosRealEquiv.symm.toHomeomorph.isClosedEmbedding.polishSpace

/-- The canonical coercion `Units.val : ℝ≥0ˣ → ℝ≥0` is a topological embedding. -/
theorem isInducing_unitsVal_nnreal : Topology.IsInducing (Units.val : ℝ≥0ˣ → ℝ≥0) := by
  rw [Topology.isInducing_iff_nhds]
  intro t
  refine le_antisymm (Units.continuous_val.continuousAt.tendsto.le_comap) ?_
  have hlog_at : ContinuousAt (fun y : ℝ≥0 ↦ Real.log (y : ℝ)) (t : ℝ≥0) :=
    (Real.continuousAt_log (posReal_coe_ne_zero t)).comp NNReal.continuous_coe.continuousAt
  have hexp_at : ContinuousAt expPosReal (logPosReal t) := continuous_expPosReal.continuousAt
  have hcomp : Tendsto (fun s : ℝ≥0ˣ ↦ expPosReal (Real.log ((s : ℝ≥0) : ℝ)))
      (Filter.comap (Units.val : ℝ≥0ˣ → ℝ≥0) (nhds (t : ℝ≥0))) (nhds (expPosReal (logPosReal t))) :=
    (hexp_at.tendsto.comp hlog_at.tendsto).comp tendsto_comap
  have hid : (fun s : ℝ≥0ˣ ↦ expPosReal (Real.log ((s : ℝ≥0) : ℝ))) = id :=
    funext fun s ↦ expPosReal_logPosReal s
  rw [hid, expPosReal_logPosReal] at hcomp
  exact hcomp

/-- The canonical `MeasurableSpace ℝ≥0ˣ` (`Units.instMeasurableSpace`) equals its Borel
σ-algebra. -/
instance instBorelSpacePosReal : BorelSpace ℝ≥0ˣ := by
  refine ⟨?_⟩
  change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) (inferInstance : MeasurableSpace ℝ≥0) =
    borel ℝ≥0ˣ
  rw [BorelSpace.measurable_eq (α := ℝ≥0), borel, borel, MeasurableSpace.comap_generateFrom]
  congr 1
  ext s
  simp [isInducing_unitsVal_nnreal.isOpen_iff]

end PosRealExpLog

/-! ### 2. The discrete subgroup $\gamma^{\mathbb{Z}}$ and quotient
$\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}$ -/

section QuotientGroup

/-- Topological group isomorphism between quotients of a commutative topological group by equal
subgroups. -/
noncomputable def quotientCongrOfEq {G : Type*} [CommGroup G] [TopologicalSpace G]
    {H₁ H₂ : Subgroup G} (h : H₁ = H₂) : (G ⧸ H₁) ≃ₜ* (G ⧸ H₂) := by
  subst h
  exact ContinuousMulEquiv.refl _

@[simp]
theorem quotientCongrOfEq_mk {G : Type*} [CommGroup G] [TopologicalSpace G]
    {H₁ H₂ : Subgroup G} (h : H₁ = H₂) (x : G) :
    quotientCongrOfEq h (QuotientGroup.mk x : G ⧸ H₁) = (QuotientGroup.mk x : G ⧸ H₂) := by
  subst h
  rfl

/-- The monogenic discrete subgroup $\gamma^{\mathbb{Z}} \subset \mathbb{R}_{>0}$ generated by
$\gamma > 1$. -/
noncomputable def gammaSubgroup (γ : ℝ) (hγ : 1 < γ) : Subgroup ℝ≥0ˣ :=
  Subgroup.zpowers (posRealUnit γ (zero_lt_one.trans hγ))

/-- Unfolding of `gammaSubgroup` as `Subgroup.zpowers`. -/
theorem gammaSubgroup_eq_zpowers (γ : ℝ) (hγ : 1 < γ) :
    gammaSubgroup γ hγ = Subgroup.zpowers (posRealUnit γ (zero_lt_one.trans hγ)) := rfl

/-- Membership characterization for `gammaSubgroup γ hγ`. -/
@[simp, grind =]
theorem mem_gammaSubgroup_iff {γ : ℝ} {hγ : 1 < γ} {t : ℝ≥0ˣ} :
    t ∈ gammaSubgroup γ hγ ↔ ∃ k : ℤ, posRealUnit γ (zero_lt_one.trans hγ) ^ k = t :=
  Subgroup.mem_zpowers_iff

/-- The canonical quotient homomorphism `ℝ≥0ˣ →ₜ* Multiplicative (AddCircle (Real.log γ))`
sending `t` to `log t mod (log γ)ℤ`. -/
noncomputable def posRealToAddCircle (γ : ℝ) :
    ℝ≥0ˣ →ₜ* Multiplicative (AddCircle (Real.log γ)) where
  toFun t := Multiplicative.ofAdd ((logPosReal t : ℝ) : AddCircle (Real.log γ))
  map_one' := by
    change Multiplicative.ofAdd ((logPosReal 1 : ℝ) : AddCircle (Real.log γ)) =
      Multiplicative.ofAdd (0 : AddCircle (Real.log γ))
    simp
  map_mul' s t := by
    change Multiplicative.ofAdd ((logPosReal (s * t) : ℝ) : AddCircle (Real.log γ)) =
      Multiplicative.ofAdd (((logPosReal s : ℝ) : AddCircle (Real.log γ)) +
        ((logPosReal t : ℝ) : AddCircle (Real.log γ)))
    simp only [logPosReal_mul, QuotientAddGroup.mk_add]
  continuous_toFun :=
    (QuotientAddGroup.continuous_mk : Continuous fun x : ℝ ↦ (x : AddCircle (Real.log γ))).comp
      continuous_logPosReal

@[simp, grind =]
theorem posRealToAddCircle_apply (γ : ℝ) (t : ℝ≥0ˣ) :
    posRealToAddCircle γ t =
      Multiplicative.ofAdd ((logPosReal t : ℝ) : AddCircle (Real.log γ)) := rfl

theorem ker_posRealToAddCircle (γ : ℝ) (hγ : 1 < γ) :
    (posRealToAddCircle γ).toMonoidHom.ker = gammaSubgroup γ hγ := by
  ext t
  simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_gammaSubgroup_iff]
  change ((logPosReal t : ℝ) : AddCircle (Real.log γ)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, posReal_ext ?_⟩
    rw [coe_posReal_zpow, coe_posRealUnit]
    have hlog : Real.log ((t : ℝ≥0) : ℝ) = (k : ℝ) * Real.log γ := by
      simpa [logPosReal, zsmul_eq_mul] using hk.symm
    calc γ ^ k = Real.exp ((k : ℝ) * Real.log γ) := by
          rw [real_exp_int_mul, Real.exp_log (zero_lt_one.trans hγ)]
      _ = Real.exp (Real.log ((t : ℝ≥0) : ℝ)) := by rw [← hlog]
      _ = ((t : ℝ≥0) : ℝ) := Real.exp_log (posReal_coe_pos t)
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simp [logPosReal, zsmul_eq_mul]

theorem surjective_posRealToAddCircle (γ : ℝ) : Function.Surjective (posRealToAddCircle γ) := by
  intro y
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
  refine ⟨expPosReal u, ?_⟩
  simp only [posRealToAddCircle_apply, logPosReal_expPosReal]
  exact congrArg Multiplicative.ofAdd hu

theorem isOpenMap_posRealToAddCircle (γ : ℝ) : IsOpenMap (posRealToAddCircle γ) := by
  have hcomp : (posRealToAddCircle γ : ℝ≥0ˣ → Multiplicative (AddCircle (Real.log γ))) =
      (fun u : ℝ ↦ Multiplicative.ofAdd (u : AddCircle (Real.log γ))) ∘ logPosReal := rfl
  rw [hcomp]
  have hq : IsOpenMap (fun u : ℝ ↦ (u : AddCircle (Real.log γ))) :=
    QuotientAddGroup.isOpenMap_coe
  have hlog : IsOpenMap logPosReal :=
    (expPosRealEquiv.symm.toHomeomorph : ℝ≥0ˣ ≃ₜ Multiplicative ℝ).isOpenMap
  exact hq.comp hlog

/-- Canonical topological group isomorphism
`(ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) ≃ₜ* Multiplicative (AddCircle (Real.log γ))` induced by `log`. -/
noncomputable def posRealQuotEquivAddCircle (γ : ℝ) (hγ : 1 < γ) :
    (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) ≃ₜ* Multiplicative (AddCircle (Real.log γ)) :=
  (quotientCongrOfEq (ker_posRealToAddCircle γ hγ).symm).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective (posRealToAddCircle γ).toMonoidHom
      ((isOpenMap_posRealToAddCircle γ).isStrictMap (posRealToAddCircle γ).continuous)
      (surjective_posRealToAddCircle γ)

@[simp, grind =]
theorem posRealQuotEquivAddCircle_mk (γ : ℝ) (hγ : 1 < γ) (t : ℝ≥0ˣ) :
    posRealQuotEquivAddCircle γ hγ (QuotientGroup.mk t) =
      Multiplicative.ofAdd ((logPosReal t : ℝ) : AddCircle (Real.log γ)) := by
  simp only [posRealQuotEquivAddCircle, ContinuousMulEquiv.trans_apply, quotientCongrOfEq_mk]
  exact ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk (posRealToAddCircle γ).toMonoidHom
    ((isOpenMap_posRealToAddCircle γ).isStrictMap (posRealToAddCircle γ).continuous)
    (surjective_posRealToAddCircle γ) t

theorem posRealQuotEquivAddCircle_mk_expPosReal (γ : ℝ) (hγ : 1 < γ) (u : ℝ) :
    posRealQuotEquivAddCircle γ hγ (QuotientGroup.mk (expPosReal u)) =
      Multiplicative.ofAdd (u : AddCircle (Real.log γ)) := by
  simp [posRealQuotEquivAddCircle_mk]

@[simp, grind =]
theorem posRealQuotEquivAddCircle_symm_ofAdd_mk (γ : ℝ) (hγ : 1 < γ) (u : ℝ) :
    (posRealQuotEquivAddCircle γ hγ).symm (Multiplicative.ofAdd (u : AddCircle (Real.log γ))) =
      QuotientGroup.mk (expPosReal u) := by
  apply (posRealQuotEquivAddCircle γ hγ).injective
  simp

/-- Canonical homeomorphism `(ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) ≃ₜ AddCircle (Real.log γ)` underlying
`posRealQuotEquivAddCircle`, targeting `AddCircle (Real.log γ)` directly without the
`Multiplicative` tag. -/
noncomputable def posRealQuotHomeomorphAddCircle (γ : ℝ) (hγ : 1 < γ) :
    (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) ≃ₜ AddCircle (Real.log γ) where
  toFun g := Multiplicative.toAdd (posRealQuotEquivAddCircle γ hγ g)
  invFun x := (posRealQuotEquivAddCircle γ hγ).symm (Multiplicative.ofAdd x)
  left_inv g := by simp
  right_inv x := by simp
  continuous_toFun := (posRealQuotEquivAddCircle γ hγ).continuous
  continuous_invFun := (posRealQuotEquivAddCircle γ hγ).symm.continuous

@[simp, grind =]
theorem posRealQuotHomeomorphAddCircle_mk (γ : ℝ) (hγ : 1 < γ) (t : ℝ≥0ˣ) :
    posRealQuotHomeomorphAddCircle γ hγ (QuotientGroup.mk t) =
      ((logPosReal t : ℝ) : AddCircle (Real.log γ)) := by
  change Multiplicative.toAdd (posRealQuotEquivAddCircle γ hγ (QuotientGroup.mk t)) = _
  rw [posRealQuotEquivAddCircle_mk]
  rfl

theorem posRealQuotHomeomorphAddCircle_mk_expPosReal (γ : ℝ) (hγ : 1 < γ) (u : ℝ) :
    posRealQuotHomeomorphAddCircle γ hγ (QuotientGroup.mk (expPosReal u)) =
      (u : AddCircle (Real.log γ)) := by
  rw [posRealQuotHomeomorphAddCircle_mk, logPosReal_expPosReal]

@[simp, grind =]
theorem posRealQuotHomeomorphAddCircle_symm_mk (γ : ℝ) (hγ : 1 < γ) (u : ℝ) :
    (posRealQuotHomeomorphAddCircle γ hγ).symm (u : AddCircle (Real.log γ)) =
      QuotientGroup.mk (expPosReal u) :=
  posRealQuotEquivAddCircle_symm_ofAdd_mk γ hγ u

theorem posRealQuotHomeomorphAddCircle_symm_add (γ : ℝ) (hγ : 1 < γ)
    (x y : AddCircle (Real.log γ)) :
    (posRealQuotHomeomorphAddCircle γ hγ).symm (x + y) =
      (posRealQuotHomeomorphAddCircle γ hγ).symm x *
        (posRealQuotHomeomorphAddCircle γ hγ).symm y :=
  (posRealQuotEquivAddCircle γ hγ).symm.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

/-- The quotient `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` is compact. -/
instance instCompactSpacePosRealQuot {γ : ℝ} {hγ : 1 < γ} :
    CompactSpace (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) := by
  have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  exact (posRealQuotHomeomorphAddCircle γ hγ).symm.compactSpace

/-- The quotient `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` is Hausdorff (`T2Space`). -/
instance instT2SpacePosRealQuot {γ : ℝ} {hγ : 1 < γ} :
    T2Space (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :=
  (posRealQuotHomeomorphAddCircle γ hγ).isEmbedding.t2Space

/-- The quotient `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` is locally compact. -/
instance instLocallyCompactSpacePosRealQuot {γ : ℝ} {hγ : 1 < γ} :
    LocallyCompactSpace (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :=
  inferInstance

/-- The quotient `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` is second-countable. -/
instance instSecondCountablePosRealQuot {γ : ℝ} {hγ : 1 < γ} :
    SecondCountableTopology (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :=
  (posRealQuotHomeomorphAddCircle γ hγ).isEmbedding.secondCountableTopology

/-- The quotient `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` is a Borel space. -/
instance instBorelSpacePosRealQuot {γ : ℝ} {hγ : 1 < γ} :
    BorelSpace (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :=
  CosetSpace.borelSpace

/-- Equality in `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` under multiplication by `γ ^ k`. -/
theorem mk_gamma_zpow_mul (γ : ℝ) (hγ : 1 < γ) (k : ℤ) (t : ℝ≥0ˣ) :
    (QuotientGroup.mk (posRealUnit γ (zero_lt_one.trans hγ) ^ k * t) :
        ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) = QuotientGroup.mk t := by
  apply (posRealQuotHomeomorphAddCircle γ hγ).injective
  rw [posRealQuotHomeomorphAddCircle_mk, posRealQuotHomeomorphAddCircle_mk, logPosReal_mul,
    logPosReal_zpow, logPosReal_def, coe_posRealUnit]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-k, ?_⟩
  simp [zsmul_eq_mul]

end QuotientGroup

/-! ### 3. Quotient Haar measure $\mu_\gamma$ and fundamental-domain integration -/

section QuotientHaar

variable (γ : ℝ) (hγ : 1 < γ)

/-- The canonical quotient Haar measure $\mu_\gamma$ on $\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}$ of
total mass $\log \gamma$, pushed forward from `volume` on `AddCircle (Real.log γ)` along
`(posRealQuotHomeomorphAddCircle γ hγ).symm`. This is the unique quotient Haar measure determined
by $dt/t$ on $\mathbb{R}_{>0}$ and counting measure on $\gamma^{\mathbb{Z}}$. -/
noncomputable def posRealQuotHaar : Measure (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :=
  let _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  Measure.map (posRealQuotHomeomorphAddCircle γ hγ).symm
    (volume : Measure (AddCircle (Real.log γ)))

/-- The normalized (probability) Haar measure $(\log \gamma)^{-1} \mu_\gamma$ on
$\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}$, pushed forward from `AddCircle.haarAddCircle`. -/
noncomputable def posRealQuotHaarProb : Measure (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :=
  let _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  Measure.map (posRealQuotHomeomorphAddCircle γ hγ).symm
    (AddCircle.haarAddCircle (T := Real.log γ))

private theorem isMulLeftInvariant_map_posRealQuot {μ : Measure (AddCircle (Real.log γ))}
    [μ.IsAddLeftInvariant] :
    Measure.IsMulLeftInvariant (Measure.map (posRealQuotHomeomorphAddCircle γ hγ).symm μ) := by
  let e := posRealQuotHomeomorphAddCircle γ hγ
  have he_meas : Measurable e.symm := e.symm.continuous.measurable
  refine ⟨fun g ↦ ?_⟩
  rw [Measure.map_map (measurable_const_mul g) he_meas]
  obtain ⟨x, rfl⟩ := e.symm.surjective g
  conv_rhs => rw [← MeasureTheory.map_add_left_eq_self μ x]
  rw [Measure.map_map he_meas (measurable_const_add x)]
  congr 1
  funext y
  exact (posRealQuotHomeomorphAddCircle_symm_add γ hγ x y).symm

/-- `posRealQuotHaar γ hγ` is left-translation invariant on `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ`. -/
instance instIsMulLeftInvariantPosRealQuotHaar {γ : ℝ} {hγ : 1 < γ} :
    Measure.IsMulLeftInvariant (posRealQuotHaar γ hγ) := by
  have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  exact isMulLeftInvariant_map_posRealQuot γ hγ

/-- `posRealQuotHaarProb γ hγ` is left-translation invariant on `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ`. -/
instance instIsMulLeftInvariantPosRealQuotHaarProb {γ : ℝ} {hγ : 1 < γ} :
    Measure.IsMulLeftInvariant (posRealQuotHaarProb γ hγ) := by
  have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  exact isMulLeftInvariant_map_posRealQuot γ hγ

/-- Exact scaling relation `μ_γ = (log γ) • μ_{γ, prob}`. -/
theorem posRealQuotHaar_eq_smul_prob :
    posRealQuotHaar γ hγ = ENNReal.ofReal (Real.log γ) • posRealQuotHaarProb γ hγ := by
  have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  rw [posRealQuotHaar, posRealQuotHaarProb,
    AddCircle.volume_eq_smul_haarAddCircle (T := Real.log γ), Measure.map_smul]
  exact (posRealQuotHomeomorphAddCircle γ hγ).symm.continuous.measurable.aemeasurable

/-- `posRealQuotHaarProb γ hγ` is a probability measure. -/
instance instIsProbabilityMeasurePosRealQuotHaarProb {γ : ℝ} {hγ : 1 < γ} :
    IsProbabilityMeasure (posRealQuotHaarProb γ hγ) := by
  have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  exact (Measure.isProbabilityMeasure_map_iff (μ := AddCircle.haarAddCircle (T := Real.log γ))
    (posRealQuotHomeomorphAddCircle γ hγ).symm.continuous.measurable.aemeasurable).mpr
    inferInstance

/-- Total mass of `posRealQuotHaar γ hγ` equals `ENNReal.ofReal (Real.log γ)`. -/
@[simp]
theorem posRealQuotHaar_univ :
    posRealQuotHaar γ hγ Set.univ = ENNReal.ofReal (Real.log γ) := by
  rw [posRealQuotHaar_eq_smul_prob, smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- `posRealQuotHaar γ hγ` is a finite measure. -/
instance instIsFiniteMeasurePosRealQuotHaar {γ : ℝ} {hγ : 1 < γ} :
    IsFiniteMeasure (posRealQuotHaar γ hγ) :=
  ⟨by rw [posRealQuotHaar_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Normalization identity: integrating against `posRealQuotHaarProb γ hγ` equals
`(Real.log γ)⁻¹ •` integrating against `posRealQuotHaar γ hγ`. -/
theorem integral_posRealQuotHaarProb_eq_inv_log_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) → E) :
    ∫ g, f g ∂posRealQuotHaarProb γ hγ =
      (Real.log γ)⁻¹ • ∫ g, f g ∂posRealQuotHaar γ hγ := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  rw [posRealQuotHaar_eq_smul_prob, integral_smul_measure, ENNReal.toReal_ofReal hlog.le,
    ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hlog.ne', one_smul]

/-- Pulling an integral over `posRealQuotHaarProb γ hγ` back to `AddCircle.haarAddCircle`. -/
theorem integral_posRealQuotHaarProb_eq_haarAddCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) → E) :
    let _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
    ∫ g, f g ∂posRealQuotHaarProb γ hγ =
      ∫ x : AddCircle (Real.log γ),
        f ((posRealQuotHomeomorphAddCircle γ hγ).symm x)
        ∂AddCircle.haarAddCircle := by
  dsimp only
  have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  have h1 : MeasurableEmbedding (posRealQuotHomeomorphAddCircle γ hγ).symm :=
    (posRealQuotHomeomorphAddCircle γ hγ).symm.measurableEmbedding
  rw [posRealQuotHaarProb, h1.integral_map]

/-- Fundamental-domain integral in logarithmic coordinates `[0, log γ]`. -/
theorem integral_posRealQuotHaar_eq_intervalIntegral_log {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) → E) :
    ∫ g, f g ∂posRealQuotHaar γ hγ =
      ∫ u in (0 : ℝ)..Real.log γ, f (QuotientGroup.mk (expPosReal u)) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have _ : Fact (0 < Real.log γ) := ⟨hlog⟩
  rw [posRealQuotHaar_eq_smul_prob, integral_smul_measure, ENNReal.toReal_ofReal hlog.le,
    integral_posRealQuotHaarProb_eq_haarAddCircle, AddCircle.integral_haarAddCircle,
    ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hlog.ne', one_smul]
  have hpre := AddCircle.intervalIntegral_preimage (T := Real.log γ) 0
    (fun x : AddCircle (Real.log γ) ↦ f ((posRealQuotHomeomorphAddCircle γ hγ).symm x))
  rw [zero_add] at hpre
  rw [← hpre]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [posRealQuotHomeomorphAddCircle_symm_mk]

/-- Fundamental-domain integral over `[1, γ]` against the multiplicative Haar measure `dt / t`. -/
theorem integral_posRealQuotHaar_eq_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) → E) (F : ℝ → E)
    (hF : ∀ t : ℝ, ∀ ht : 0 < t, t ∈ Set.Icc (1 : ℝ) γ →
      F t = f (QuotientGroup.mk (posRealUnit t ht))) :
    ∫ g, f g ∂posRealQuotHaar γ hγ = ∫ t in (1 : ℝ)..γ, t⁻¹ • F t := by
  rw [integral_posRealQuotHaar_eq_intervalIntegral_log]
  have h1γ : (1 : ℝ) ≤ γ := hγ.le
  have hlog_cont : ContinuousOn Real.log (uIcc (1 : ℝ) γ) := by
    rw [Set.uIcc_of_le h1γ]
    exact Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  have hlog_deriv : ∀ t ∈ Ioo (min (1 : ℝ) γ) (max (1 : ℝ) γ),
      HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
    rw [min_eq_left h1γ] at ht
    exact Real.hasDerivAt_log (lt_trans zero_lt_one ht.1).ne'
  have hlog_nonneg : ∀ t ∈ Ioo (min (1 : ℝ) γ) (max (1 : ℝ) γ), 0 ≤ t⁻¹ := fun t ht ↦ by
    rw [min_eq_left h1γ] at ht
    exact inv_nonneg.mpr (lt_trans zero_lt_one ht.1).le
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun u : ℝ ↦ f (QuotientGroup.mk (expPosReal u))) hlog_cont hlog_deriv hlog_nonneg
  rw [Real.log_one] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le h1γ] at ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hexp : expPosReal (Real.log t) = posRealUnit t ht_pos :=
    posReal_ext (by simp [Real.exp_log ht_pos])
  rw [Function.comp_apply, hexp, hF t ht_pos ht]

end QuotientHaar

/-! ### 4. Continuous characters $\chi_m$ of $\mathbb{R}_{>0} / \gamma^{\mathbb{Z}}$ -/

section Characters

variable (γ : ℝ) (hγ : 1 < γ)

/-- The `m`-th continuous character $\chi_m : \mathbb{R}_{>0}/\gamma^{\mathbb{Z}} \to S^1$
lifting to $t \mapsto t^{2\pi i m / \log \gamma}$ on $\mathbb{R}_{>0}$. -/
noncomputable def posRealQuotChar (m : ℤ) : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) →ₜ* Circle :=
  (TauCeti.fourierPontryaginDual (T := Real.log γ) m).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (posRealQuotEquivAddCircle γ hγ))

/-- The `ℂ`-valued function underlying the `m`-th continuous character $\chi_m$. -/
noncomputable def posRealQuotCharFun (m : ℤ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) : ℂ :=
  (posRealQuotChar γ hγ m g : ℂ)

theorem posRealQuotCharFun_def (m : ℤ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    posRealQuotCharFun γ hγ m g = (posRealQuotChar γ hγ m g : ℂ) := rfl

theorem posRealQuotCharFun_eq_fourier (m : ℤ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    posRealQuotCharFun γ hγ m g =
      fourier (T := Real.log γ) m (posRealQuotHomeomorphAddCircle γ hγ g) := by
  change (TauCeti.fourierPontryaginDual (T := Real.log γ) m
      (posRealQuotEquivAddCircle γ hγ g) : ℂ) = _
  rw [TauCeti.coe_fourierPontryaginDual]
  rfl

theorem posRealQuotCharFun_mk_expPosReal (m : ℤ) (u : ℝ) :
    posRealQuotCharFun γ hγ m (QuotientGroup.mk (expPosReal u)) =
      Complex.exp (2 * Real.pi * Complex.I * m * u / Real.log γ) := by
  rw [posRealQuotCharFun_eq_fourier, posRealQuotHomeomorphAddCircle_mk_expPosReal,
    fourier_coe_apply]

/-- Explicit power formula $\chi_m([t]) = t^{2\pi i m / \log \gamma}$ on cosets of `t : ℝ≥0ˣ`. -/
theorem posRealQuotCharFun_mk (m : ℤ) (t : ℝ≥0ˣ) :
    posRealQuotCharFun γ hγ m (QuotientGroup.mk t) =
      (((t : ℝ≥0) : ℝ) : ℂ) ^ (2 * Real.pi * Complex.I * m / Real.log γ) := by
  have ht : 0 < ((t : ℝ≥0) : ℝ) := posReal_coe_pos t
  rw [posRealQuotCharFun_eq_fourier, posRealQuotHomeomorphAddCircle_mk,
    fourier_coe_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log ht.le]
  congr 1
  simp only [logPosReal]
  ring

@[simp, grind =]
theorem norm_posRealQuotCharFun (m : ℤ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    ‖posRealQuotCharFun γ hγ m g‖ = 1 :=
  Circle.norm_coe _

@[simp, grind =]
theorem star_posRealQuotCharFun (m : ℤ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    star (posRealQuotCharFun γ hγ m g) = posRealQuotCharFun γ hγ (-m) g := by
  rw [posRealQuotCharFun_eq_fourier, posRealQuotCharFun_eq_fourier, fourier_neg]
  rfl

@[simp, grind =]
theorem posRealQuotCharFun_zero (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    posRealQuotCharFun γ hγ 0 g = 1 := by
  rw [posRealQuotCharFun_eq_fourier, fourier_zero]

theorem posRealQuotCharFun_add (m n : ℤ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    posRealQuotCharFun γ hγ (m + n) g =
      posRealQuotCharFun γ hγ m g * posRealQuotCharFun γ hγ n g := by
  rw [posRealQuotCharFun_eq_fourier, posRealQuotCharFun_eq_fourier, posRealQuotCharFun_eq_fourier,
    fourier_add]

@[fun_prop]
theorem continuous_posRealQuotCharFun (m : ℤ) : Continuous (posRealQuotCharFun γ hγ m) :=
  continuous_subtype_val.comp (posRealQuotChar γ hγ m).continuous

/-- Uniqueness of the character `posRealQuotChar γ hγ m`: any character `χ` of
`ℝ≥0ˣ ⧸ gammaSubgroup γ hγ` whose pullback to `ℝ≥0ˣ` is `t ↦ t^{2πim / log γ}` coincides with
`posRealQuotCharFun γ hγ m`. -/
theorem posRealQuotChar_unique_of_comp_mk (m : ℤ)
    (χ : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) → ℂ)
    (hχ : ∀ t : ℝ≥0ˣ,
      χ (QuotientGroup.mk t) =
        (((t : ℝ≥0) : ℝ) : ℂ) ^ (2 * Real.pi * Complex.I * m / Real.log γ)) :
    χ = posRealQuotCharFun γ hγ m := by
  funext g
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective g
  rw [hχ t, posRealQuotCharFun_mk]

/-- Exhaustive classification of continuous characters of `ℝ≥0ˣ ⧸ gammaSubgroup γ hγ`: every
continuous homomorphism `χ : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) →ₜ* Circle` equals `posRealQuotChar γ hγ m`
for a unique integer `m : ℤ`. -/
theorem existsUnique_posRealQuotChar_eq (χ : (ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) →ₜ* Circle) :
    ∃! m : ℤ, posRealQuotChar γ hγ m = χ := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have _ : Fact (0 < Real.log γ) := ⟨hlog⟩
  let e := posRealQuotEquivAddCircle γ hγ
  let ψ : PontryaginDual (Multiplicative (AddCircle (Real.log γ))) :=
    χ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  obtain ⟨n, hn⟩ := (TauCeti.fourierPontryaginDualEquiv (T := Real.log γ)).surjective ψ
  refine ⟨Multiplicative.toAdd n, ?_, fun k hk ↦ ?_⟩
  · apply DFunLike.ext
    intro g
    have hg : TauCeti.fourierPontryaginDual (T := Real.log γ) (Multiplicative.toAdd n) (e g) =
        ψ (e g) := by
      simpa [TauCeti.fourierPontryaginDualEquiv_apply] using DFunLike.congr_fun hn (e g)
    change TauCeti.fourierPontryaginDual (T := Real.log γ) (Multiplicative.toAdd n) (e g) = χ g
    rw [hg]
    change χ (e.symm (e g)) = χ g
    rw [e.symm_apply_apply]
  · have hcomp : TauCeti.fourierPontryaginDual (T := Real.log γ) k =
        TauCeti.fourierPontryaginDual (T := Real.log γ) (Multiplicative.toAdd n) := by
      apply DFunLike.ext
      intro y
      have h1 : posRealQuotChar γ hγ k (e.symm y) = χ (e.symm y) :=
        DFunLike.congr_fun hk (e.symm y)
      have h1' : TauCeti.fourierPontryaginDual (T := Real.log γ) k y = ψ y := by
        change TauCeti.fourierPontryaginDual (T := Real.log γ) k (e (e.symm y)) = χ (e.symm y)
          at h1
        rw [e.apply_symm_apply] at h1
        exact h1
      have h2' : TauCeti.fourierPontryaginDual (T := Real.log γ) (Multiplicative.toAdd n) y =
          ψ y := by
        simpa [TauCeti.fourierPontryaginDualEquiv_apply] using DFunLike.congr_fun hn y
      exact h1'.trans h2'.symm
    exact TauCeti.fourierPontryaginDual_injective hlog.ne' hcomp

end Characters

/-! ### 5. Smoothness and Euler operator conjugacy under `exp` and `log` -/

section EulerConjugacy

/-- Smoothness of `u ↦ f (Real.exp u)` on `ℝ` is equivalent to smoothness of `f` on `(0, ∞)`. -/
theorem contDiff_comp_exp_iff_contDiffOn_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ f (Real.exp u)) ↔ ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0) := by
  constructor
  · intro hf
    have hlog : ContDiffOn ℝ (⊤ : ℕ∞) Real.log (Set.Ioi 0) :=
      ContDiffOn.log contDiffOn_id fun t ht ↦ ne_of_gt ht
    exact (hf.comp_contDiffOn hlog).congr fun t ht ↦ by
      simp [Real.exp_log ht]
  · intro hf
    rw [contDiff_iff_contDiffAt]
    intro u
    exact (hf.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos u))).comp u
      (Real.contDiff_exp.contDiffAt)

/-- First-order conjugacy: for `f` differentiable on `(0, ∞)`, the derivative of `u ↦ f (exp u)`
equals `(t ∂_t f)(exp u)`. -/
theorem deriv_comp_exp_eq_eulerHomogOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : DifferentiableOn ℝ f (Set.Ioi 0)) (u : ℝ) :
    deriv (fun v : ℝ ↦ f (Real.exp v)) u =
      MeasureTheory.eulerHomogOp f (Real.exp u) := by
  have hf_at : DifferentiableAt ℝ f (Real.exp u) :=
    hf.differentiableAt (isOpen_Ioi.mem_nhds (Real.exp_pos u))
  have hcomp : HasDerivAt (fun v : ℝ ↦ f (Real.exp v))
      (Real.exp u • deriv f (Real.exp u)) u :=
    (hf_at.hasDerivAt).scomp u (Real.hasDerivAt_exp u)
  rw [hcomp.deriv, MeasureTheory.eulerHomogOp_apply]

/-- Iterated conjugacy: for `f` smooth on `(0, ∞)`, `iteratedDeriv k (u ↦ f (exp u)) u` equals
`(MeasureTheory.eulerHomogOp^[k] f) (Real.exp u)`. -/
theorem iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0)) :
    ∀ (k : ℕ) (u : ℝ),
      iteratedDeriv k (fun v : ℝ ↦ f (Real.exp v)) u =
        (MeasureTheory.eulerHomogOp^[k] f) (Real.exp u) := by
  have heuler_smooth : ∀ g : ℝ → E, ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0) →
      ContDiffOn ℝ (⊤ : ℕ∞) (MeasureTheory.eulerHomogOp g) (Set.Ioi 0) := fun g hg ↦ by
    have hderiv : ContDiffOn ℝ (⊤ : ℕ∞) (deriv g) (Set.Ioi 0) := by
      have h' : ContDiffOn ℝ (⊤ : ℕ∞) (derivWithin g (Set.Ioi 0)) (Set.Ioi 0) :=
        hg.derivWithin isOpen_Ioi.uniqueDiffOn (by simp)
      exact h'.congr fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
    exact (contDiffOn_id.smul hderiv).congr fun t _ ↦ MeasureTheory.eulerHomogOp_apply g t
  have hiter_smooth : ∀ k : ℕ,
      ContDiffOn ℝ (⊤ : ℕ∞) (MeasureTheory.eulerHomogOp^[k] f) (Set.Ioi 0) := fun k ↦ by
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact heuler_smooth _ ih
  intro k
  induction k with
  | zero => intro u; simp
  | succ k ih =>
    intro u
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv k (fun v : ℝ ↦ f (Real.exp v)) =
        fun v : ℝ ↦ (MeasureTheory.eulerHomogOp^[k] f) (Real.exp v) := funext ih
    rw [hfun]
    exact deriv_comp_exp_eq_eulerHomogOp
      ((hiter_smooth k).differentiableOn (by simp)) u

/-- Positive-real form of Euler-operator conjugacy: for `f` smooth on `(0, ∞)` and `t > 0`,
`(t ∂_t)^k f(t) = iteratedDeriv k (u ↦ f (exp u)) (log t)`. -/
theorem eulerHomogOp_iterate_eq_iteratedDeriv_comp_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0))
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (MeasureTheory.eulerHomogOp^[k] f) t =
      iteratedDeriv k (fun v : ℝ ↦ f (Real.exp v)) (Real.log t) := by
  have h := iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate hf k (Real.log t)
  rw [Real.exp_log ht] at h
  exact h.symm

end EulerConjugacy

end LocallyConvex
