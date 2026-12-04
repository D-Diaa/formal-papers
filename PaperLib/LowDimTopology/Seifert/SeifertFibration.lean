module

public import TauCeti.LowDimTopology.SeifertFibration

/-!
# Seifert-Fibered Spaces, Model Solid Tori, and Leaf-Space Topology

This module extends `TauCeti.LowDimTopology.SeifertFibration` along two topological directions:

1. **Model `(p, q)`-fibered solid tori (`TauCeti.SolidTorus`)**: continuous circle action
   `seifertSMul`, homeomorphisms `seifertHomeomorph`, orbit characterization of `fiberSetoid`,
   isotropy subgroup `seifertStabilizer` (core-multiplicity vs regular-point triviality), and leaf
   projection `modelLeafMap` descending via `modelLeafEquiv` to
   `modelLeafHomeomorph : Quotient (fiberSetoid p q) ≃ₜ closedBall 0 1`.
2. **Global leaf-space topology (`TauCeti.IsSeifertFibration`)**: compact/connected/closed fibers,
   openness of saturations, openness and closedness of `Quotient.mk''`, saturated open neighborhood
   shrinking around fibers, Hausdorffness, local compactness, second-countability, and compactness
   equivalence (`compactSpace_quotient_iff`) for `Quotient r`, together with nontrivial positive and
   negative witnesses for `IsSeifertFibered`.

## Main declarations

- `TauCeti.SolidTorus.seifertSMul`, `TauCeti.SolidTorus.seifertHomeomorph`,
  `TauCeti.SolidTorus.seifertStabilizer`, `TauCeti.SolidTorus.modelLeafMap`,
  `TauCeti.SolidTorus.modelLeafEquiv`, `TauCeti.SolidTorus.modelLeafHomeomorph`
- `TauCeti.IsSeifertFibration.isCompact_fiber`, `TauCeti.IsSeifertFibration.isConnected_fiber`,
  `TauCeti.IsSeifertFibration.isClosed_fiber`, `TauCeti.IsSeifertFibration.isOpenMap_quotientMk`,
  `TauCeti.IsSeifertFibration.exists_isOpen_saturated_subset`,
  `TauCeti.IsSeifertFibration.isClosedMap_quotientMk`,
  `TauCeti.IsSeifertFibration.t2Space_quotient`,
  `TauCeti.IsSeifertFibration.locallyCompactSpace_quotient`,
  `TauCeti.IsSeifertFibration.compactSpace_quotient_iff`,
  `TauCeti.IsSeifertFibration.secondCountableTopology_quotient`, `TauCeti.not_isSeifertFibered_bool`
-/

@[expose] public section

open Set Metric Topology

namespace TauCeti

/-! ### 1. Model `(p, q)`-fibered solid torus action, isotropy, and leaf-space disk -/

namespace SolidTorus

/-- The closed solid torus `D² × S¹` has at least two distinct points. -/
instance instNontrivial : Nontrivial SolidTorus := by
  refine ⟨(⟨0, mem_closedBall_self zero_le_one⟩, 1),
    (⟨0, mem_closedBall_self zero_le_one⟩, -1), fun h ↦ ?_⟩
  have hc : (1 : ℂ) = -1 := congrArg (fun a : SolidTorus ↦ (a.2 : ℂ)) h
  norm_num at hc

/-- The continuous `(p, q)`-Seifert circle action `t •_{p, q} (z, w) = (t^p z, t^q w)` on
`SolidTorus`. -/
noncomputable def seifertSMul (p q : ℤ) (t : Circle) (a : SolidTorus) : SolidTorus :=
  (⟨((t ^ p : Circle) : ℂ) * a.1, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.mp a.1.2⟩,
    t ^ q * a.2)

/-- Explicit formula for `TauCeti.SolidTorus.seifertSMul`. -/
theorem seifertSMul_def (p q : ℤ) (t : Circle) (a : SolidTorus) :
    seifertSMul p q t a =
      (⟨((t ^ p : Circle) : ℂ) * a.1, by
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
          exact mem_closedBall_zero_iff.mp a.1.2⟩,
        t ^ q * a.2) := rfl

@[simp, grind =]
theorem fst_coe_seifertSMul (p q : ℤ) (t : Circle) (a : SolidTorus) :
    ((seifertSMul p q t a).1 : ℂ) = ((t ^ p : Circle) : ℂ) * a.1 := rfl

@[simp, grind =]
theorem snd_seifertSMul (p q : ℤ) (t : Circle) (a : SolidTorus) :
    (seifertSMul p q t a).2 = t ^ q * a.2 := rfl

/-- Identity law for the `(p, q)`-Seifert circle action on `SolidTorus`. -/
@[simp, grind =]
theorem seifertSMul_one (p q : ℤ) (a : SolidTorus) : seifertSMul p q 1 a = a := by ext <;> simp

/-- Multiplicative associativity law for the `(p, q)`-Seifert circle action on `SolidTorus`. -/
@[simp, grind =]
theorem seifertSMul_mul (p q : ℤ) (s t : Circle) (a : SolidTorus) :
    seifertSMul p q (s * t) a = seifertSMul p q s (seifertSMul p q t a) := by
  ext <;> simp [mul_zpow, mul_assoc]

/-- Joint continuity of `Circle × SolidTorus → SolidTorus` under `seifertSMul`. -/
@[fun_prop]
theorem continuous_seifertSMul_uncurry (p q : ℤ) :
    Continuous (fun x : Circle × SolidTorus ↦ seifertSMul p q x.1 x.2) := by
  have hzp : Continuous (fun t : Circle ↦ t ^ p) := continuous_zpow p
  have hzq : Continuous (fun t : Circle ↦ t ^ q) := continuous_zpow q
  have hcoe : Continuous (fun t : Circle ↦ (t : ℂ)) := continuous_subtype_val
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
  · exact (hcoe.comp (hzp.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  · exact (hzq.comp continuous_fst).mul (continuous_snd.comp continuous_snd)

/-- Continuity of `seifertSMul p q t` for each `t : Circle`. -/
@[fun_prop]
theorem continuous_seifertSMul (p q : ℤ) (t : Circle) : Continuous (seifertSMul p q t) :=
  (continuous_seifertSMul_uncurry p q).comp (continuous_const.prodMk continuous_id)

/-- Homeomorphism of `SolidTorus` given by the `(p, q)`-Seifert action of `t : Circle`. -/
noncomputable def seifertHomeomorph (p q : ℤ) (t : Circle) : SolidTorus ≃ₜ SolidTorus where
  toFun := seifertSMul p q t
  invFun := seifertSMul p q t⁻¹
  left_inv a := by rw [← seifertSMul_mul, inv_mul_cancel, seifertSMul_one]
  right_inv a := by rw [← seifertSMul_mul, mul_inv_cancel, seifertSMul_one]
  continuous_toFun := continuous_seifertSMul p q t
  continuous_invFun := continuous_seifertSMul p q t⁻¹

/-- Definitional formula for `seifertHomeomorph`. -/
theorem seifertHomeomorph_def (p q : ℤ) (t : Circle) :
    (seifertHomeomorph p q t : SolidTorus → SolidTorus) = seifertSMul p q t := rfl

@[simp, grind =]
theorem seifertHomeomorph_apply (p q : ℤ) (t : Circle) (a : SolidTorus) :
    seifertHomeomorph p q t a = seifertSMul p q t a := rfl

@[simp, grind =]
theorem seifertHomeomorph_symm_apply (p q : ℤ) (t : Circle) (a : SolidTorus) :
    (seifertHomeomorph p q t).symm a = seifertSMul p q t⁻¹ a := rfl

@[simp, grind =]
theorem seifertHomeomorph_one (p q : ℤ) :
    seifertHomeomorph p q 1 = Homeomorph.refl SolidTorus := by ext a <;> simp

/-- Composition law for `seifertHomeomorph`. -/
theorem seifertHomeomorph_mul (p q : ℤ) (s t : Circle) :
    seifertHomeomorph p q (s * t) =
      (seifertHomeomorph p q t).trans (seifertHomeomorph p q s) := by ext a <;> simp

/-- Two points of `SolidTorus` lie in the same `(p, q)`-fiber iff they lie in the same orbit of
`seifertSMul p q`. -/
theorem fiberSetoid_iff_exists_seifertSMul {p q : ℤ} {a b : SolidTorus} :
    fiberSetoid p q a b ↔ ∃ t : Circle, seifertSMul p q t a = b := by
  rw [fiberSetoid_iff]
  exact exists_congr fun _ ↦ by rw [Prod.ext_iff, Subtype.ext_iff]; rfl

/-- The `(p, q)`-Seifert isotropy subgroup `{t ∈ Circle | seifertSMul p q t a = a}` at `a`. -/
def seifertStabilizer (p q : ℤ) (a : SolidTorus) : Subgroup Circle where
  carrier := {t : Circle | seifertSMul p q t a = a}
  one_mem' := seifertSMul_one p q a
  mul_mem' {s t} hs ht := by
    change seifertSMul p q (s * t) a = a
    rw [seifertSMul_mul, ht, hs]
  inv_mem' {t} ht := by
    change seifertSMul p q t⁻¹ a = a
    have h1 := congrArg (seifertSMul p q t⁻¹) ht
    rwa [← seifertSMul_mul, inv_mul_cancel, seifertSMul_one, eq_comm] at h1

/-- Carrier characterization of `seifertStabilizer`. -/
theorem seifertStabilizer_def (p q : ℤ) (a : SolidTorus) :
    (seifertStabilizer p q a : Set Circle) = {t : Circle | seifertSMul p q t a = a} := rfl

@[simp, grind =]
theorem mem_seifertStabilizer_iff {p q : ℤ} {a : SolidTorus} {t : Circle} :
    t ∈ seifertStabilizer p q a ↔ seifertSMul p q t a = a := Iff.rfl

/-- At core points `(a.1 : ℂ) = 0`, `t ∈ seifertStabilizer p q a ↔ t ^ q = 1`. -/
theorem mem_seifertStabilizer_iff_zpow_eq_one_of_fst_eq_zero {p q : ℤ} {a : SolidTorus}
    (ha : (a.1 : ℂ) = 0) {t : Circle} :
    t ∈ seifertStabilizer p q a ↔ t ^ q = 1 := by
  rw [mem_seifertStabilizer_iff, Prod.ext_iff, Subtype.ext_iff, fst_coe_seifertSMul,
    snd_seifertSMul, ha, mul_zero]
  exact ⟨fun ⟨_, h⟩ ↦ mul_right_cancel (h.trans (one_mul a.2).symm),
    fun h ↦ ⟨rfl, by rw [h, one_mul]⟩⟩

/-- At regular points `(a.1 : ℂ) ≠ 0`, when `IsCoprime p q`, `seifertStabilizer p q a = ⊥`. -/
theorem seifertStabilizer_eq_bot_of_fst_ne_zero {p q : ℤ} (hpq : IsCoprime p q)
    {a : SolidTorus} (ha : (a.1 : ℂ) ≠ 0) :
    seifertStabilizer p q a = ⊥ := by
  obtain ⟨u, v, huv⟩ := hpq
  rw [eq_bot_iff]
  intro t ht
  rw [mem_seifertStabilizer_iff, Prod.ext_iff, Subtype.ext_iff, fst_coe_seifertSMul,
    snd_seifertSMul] at ht
  have hp : t ^ p = 1 :=
    Circle.coe_injective (mul_right_cancel₀ ha (ht.1.trans (one_mul _).symm))
  have hq : t ^ q = 1 := mul_right_cancel (ht.2.trans (one_mul a.2).symm)
  rw [Subgroup.mem_bot]
  calc
    t = t ^ (u * p + v * q) := by rw [huv, zpow_one]
    _ = (t ^ p) ^ u * (t ^ q) ^ v := by
      rw [zpow_add, mul_comm u p, mul_comm v q, zpow_mul, zpow_mul]
    _ = 1 := by simp [hp, hq]

/-- For `q ≠ 0` and `IsCoprime p q`, every point has trivial stabilizer iff `q = 1 ∨ q = -1`. -/
theorem forall_seifertStabilizer_eq_bot_iff {p q : ℤ} (hq : q ≠ 0) (hpq : IsCoprime p q) :
    (∀ a : SolidTorus, seifertStabilizer p q a = ⊥) ↔ q = 1 ∨ q = -1 := by
  constructor
  · intro h
    by_contra! hne
    have hq_nat : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq
    let ζ : Circle := Circle.exp (2 * Real.pi / q.natAbs)
    have hζ_pow : ζ ^ q.natAbs = 1 := by
      simp only [ζ, ← Circle.exp_nsmul, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq_nat)]
      exact Circle.exp_two_pi
    have hζ_zpow : ζ ^ q = 1 := by
      rcases Int.natAbs_eq q with hq' | hq'
      · rw [hq', zpow_natCast, hζ_pow]
      · rw [hq', zpow_neg, zpow_natCast, hζ_pow, inv_one]
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_pos.ne'
      have hmul : (1 : ℝ) = (q.natAbs : ℝ) * (n : ℝ) := by
        have hm := congrArg (fun x : ℝ ↦ x * (q.natAbs : ℝ) / (2 * Real.pi)) hn
        field_simp [hpi, Nat.cast_ne_zero.mpr hq_nat] at hm
        linarith
      have hn_int : (1 : ℤ) = (q.natAbs : ℤ) * n :=
        Int.cast_injective (α := ℝ) (by
          rw [Int.cast_one, Int.cast_mul, Int.cast_natCast]; exact hmul)
      have hunit : q.natAbs = 1 := Int.natAbs_eq_of_dvd_dvd ⟨n, hn_int⟩ (one_dvd _)
      omega
    let a0 : SolidTorus := (⟨0, mem_closedBall_self zero_le_one⟩, 1)
    have hmem : ζ ∈ seifertStabilizer p q a0 :=
      (mem_seifertStabilizer_iff_zpow_eq_one_of_fst_eq_zero rfl).mpr hζ_zpow
    rw [h a0, Subgroup.mem_bot] at hmem
    exact hζ_ne_one hmem
  · rintro (rfl | rfl) a <;> by_cases ha : (a.1 : ℂ) = 0
    · rw [eq_bot_iff]
      intro t ht
      rw [mem_seifertStabilizer_iff_zpow_eq_one_of_fst_eq_zero ha, zpow_one] at ht
      exact Subgroup.mem_bot.mpr ht
    · exact seifertStabilizer_eq_bot_of_fst_ne_zero hpq ha
    · rw [eq_bot_iff]
      intro t ht
      rw [mem_seifertStabilizer_iff_zpow_eq_one_of_fst_eq_zero ha, zpow_neg_one, inv_eq_one] at ht
      exact Subgroup.mem_bot.mpr ht
    · exact seifertStabilizer_eq_bot_of_fst_ne_zero hpq ha

/-- For `0 < q` and `IsCoprime p q`, every point has trivial stabilizer iff `q = 1`. -/
theorem forall_seifertStabilizer_eq_bot_iff_eq_one {p q : ℤ} (hq : 0 < q) (hpq : IsCoprime p q) :
    (∀ a : SolidTorus, seifertStabilizer p q a = ⊥) ↔ q = 1 := by
  rw [forall_seifertStabilizer_eq_bot_iff hq.ne' hpq]; omega

/-- Continuous `(p, q)`-model leaf map `(z, w) ↦ z^q w^{-p}` onto `closedBall (0 : ℂ) 1`. -/
noncomputable def modelLeafMap (p : ℤ) (q : ℕ) (hq : 0 < q) :
    C(SolidTorus, Metric.closedBall (0 : ℂ) 1) where
  toFun a :=
    ⟨(a.1 : ℂ) ^ q * ((a.2 ^ (-p) : Circle) : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, norm_pow, Circle.norm_coe, mul_one]
      rcases le_or_gt ‖(a.1 : ℂ)‖ 0 with h0 | hpos
      · rw [le_antisymm h0 (norm_nonneg _), zero_pow hq.ne']
        exact zero_le_one
      · exact pow_le_one₀ hpos.le (mem_closedBall_zero_iff.mp a.1.2)⟩
  continuous_toFun := by
    have hzp : Continuous (fun t : Circle ↦ t ^ (-p)) := continuous_zpow (-p)
    have hcoe : Continuous (fun t : Circle ↦ (t : ℂ)) := continuous_subtype_val
    exact Continuous.subtype_mk
      (((continuous_subtype_val.comp continuous_fst).pow q).mul
        (hcoe.comp (hzp.comp continuous_snd))) _

/-- Explicit coercion formula for `modelLeafMap`. -/
theorem modelLeafMap_def (p : ℤ) (q : ℕ) (hq : 0 < q) (a : SolidTorus) :
    (modelLeafMap p q hq a : ℂ) = (a.1 : ℂ) ^ q * ((a.2 ^ (-p) : Circle) : ℂ) := rfl

@[simp, grind =]
theorem coe_modelLeafMap_apply (p : ℤ) (q : ℕ) (hq : 0 < q) (a : SolidTorus) :
    (modelLeafMap p q hq a : ℂ) = (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) := by simp [modelLeafMap_def]

/-- Norm identity `‖modelLeafMap p q hq a‖ = ‖a.1‖ ^ q`. -/
theorem norm_modelLeafMap_apply (p : ℤ) (q : ℕ) (hq : 0 < q) (a : SolidTorus) :
    ‖(modelLeafMap p q hq a : ℂ)‖ = ‖(a.1 : ℂ)‖ ^ q := by simp

/-- Surjectivity of `modelLeafMap p q hq` onto `closedBall (0 : ℂ) 1`. -/
theorem modelLeafMap_surjective (p : ℤ) {q : ℕ} (hq : 0 < q) :
    Function.Surjective (modelLeafMap p q hq) := by
  intro w
  have hz_ex : ∃ z : ℂ, z ^ q = (w : ℂ) := by
    rcases eq_or_ne (w : ℂ) 0 with hw0 | hw0
    · exact ⟨0, by rw [hw0, zero_pow hq.ne']⟩
    · have hw_le : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      have hmem : ‖(w : ℂ)‖ ∈ Icc ((0 : ℝ) ^ q) ((1 : ℝ) ^ q) :=
        ⟨by rw [zero_pow hq.ne']; exact norm_nonneg _, by rw [one_pow]; exact hw_le⟩
      obtain ⟨r, _, hr⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
        (continuous_pow q).continuousOn hmem
      have hw_norm_ne : (‖(w : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
      let u : Circle := Circle.homeomorphSphere.symm ⟨(w : ℂ) / ‖(w : ℂ)‖, by
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hw0)]⟩
      have : NeZero (q : ℤ) := ⟨Int.natCast_ne_zero.mpr hq.ne'⟩
      obtain ⟨t, ht⟩ := (Circle.isQuotientCoveringMap_zpow (q : ℤ)).surjective u
      refine ⟨(r : ℂ) * (t : ℂ), ?_⟩
      have htq : (t : ℂ) ^ q = (w : ℂ) / ‖(w : ℂ)‖ := by
        have h := congrArg (fun c : Circle ↦ (c : ℂ)) ht
        simpa [Circle.coe_zpow, zpow_natCast, u] using h
      rw [mul_pow, ← Complex.ofReal_pow, show r ^ q = ‖(w : ℂ)‖ from hr, htq,
        mul_div_cancel₀ _ hw_norm_ne]
  obtain ⟨z, hz⟩ := hz_ex
  have hz_mem : z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    have hnorm : ‖z‖ ^ q ≤ 1 := by rw [← norm_pow, hz]; exact mem_closedBall_zero_iff.mp w.2
    by_contra! hgt
    linarith [one_lt_pow₀ hgt hq.ne']
  exact ⟨(⟨z, hz_mem⟩, 1), Subtype.ext (by simp [hz])⟩

/-- When `IsCoprime p q` and `0 < q`, `modelLeafMap p q hq` identifies `a` and `b` iff
`fiberSetoid p q a b`. -/
theorem modelLeafMap_eq_iff_fiberSetoid {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hpq : IsCoprime p (q : ℤ)) {a b : SolidTorus} :
    modelLeafMap p q hq a = modelLeafMap p q hq b ↔ fiberSetoid p (q : ℤ) a b := by
  constructor
  · intro hab
    have hval : (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) = (b.1 : ℂ) ^ q * (b.2 : ℂ) ^ (-p) := by
      simpa only [Subtype.ext_iff, coe_modelLeafMap_apply] using hab
    have hnorm : ‖(a.1 : ℂ)‖ = ‖(b.1 : ℂ)‖ := by
      have hn := congrArg norm hval
      simp only [norm_mul, norm_pow, norm_zpow, Circle.norm_coe, one_zpow, mul_one] at hn
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq.ne').mp hn
    by_cases ha : (a.1 : ℂ) = 0
    · have hb : (b.1 : ℂ) = 0 := norm_eq_zero.mp (by simpa [ha] using hnorm.symm)
      rw [fiberSetoid_iff]
      have : NeZero (q : ℤ) := ⟨Nat.cast_ne_zero.mpr hq.ne'⟩
      obtain ⟨t, ht⟩ := (Circle.isQuotientCoveringMap_zpow (q : ℤ)).surjective (b.2 * a.2⁻¹)
      refine ⟨t, by simp [ha, hb], ?_⟩
      simpa only [inv_mul_cancel_right] using congrArg (· * a.2) ht
    · let θz : Circle := Circle.homeomorphSphere.symm ⟨(b.1 : ℂ) / (a.1 : ℂ), by
        rw [mem_sphere_zero_iff_norm, norm_div, ← hnorm, div_self (norm_ne_zero_iff.mpr ha)]⟩
      let θw : Circle := b.2 * a.2⁻¹
      have hθz_coe : (θz : ℂ) = (b.1 : ℂ) / (a.1 : ℂ) := by simp [θz]
      have hθ : θz ^ (q : ℤ) = θw ^ p := by
        apply Circle.coe_injective
        rw [Circle.coe_zpow, Circle.coe_zpow, hθz_coe, zpow_natCast, div_pow,
          div_eq_iff (pow_ne_zero q ha)]
        have hθw_coe : (θw : ℂ) = (b.2 : ℂ) * (a.2 : ℂ)⁻¹ := by simp [θw]
        rw [hθw_coe, mul_zpow, inv_zpow, ← zpow_neg]
        have hwb : (b.2 : ℂ) ≠ 0 := Circle.coe_ne_zero b.2
        calc
          (b.1 : ℂ) ^ q = ((b.1 : ℂ) ^ q * (b.2 : ℂ) ^ (-p)) * (b.2 : ℂ) ^ p := by
            rw [mul_assoc, ← zpow_add₀ hwb, neg_add_cancel, zpow_zero, mul_one]
          _ = ((a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p)) * (b.2 : ℂ) ^ p := by rw [← hval]
          _ = ((b.2 : ℂ) ^ p * (a.2 : ℂ) ^ (-p)) * (a.1 : ℂ) ^ q := by ring
      obtain ⟨u, v, huv⟩ := hpq
      let t : Circle := θz ^ u * θw ^ v
      have htp : t ^ p = θz := by
        calc
          t ^ p = θz ^ (u * p) * (θw ^ p) ^ v := by
            simp only [t, mul_zpow, ← zpow_mul, mul_comm p v]
          _ = θz ^ (u * p) * (θz ^ (q : ℤ)) ^ v := by rw [← hθ]
          _ = θz ^ (u * p + v * (q : ℤ)) := by rw [← zpow_mul, mul_comm (q : ℤ) v, ← zpow_add]
          _ = θz := by rw [huv, zpow_one]
      have htq : t ^ (q : ℤ) = θw := by
        calc
          t ^ (q : ℤ) = (θz ^ (q : ℤ)) ^ u * θw ^ (v * (q : ℤ)) := by
            simp only [t, mul_zpow, ← zpow_mul, mul_comm (q : ℤ) u]
          _ = (θw ^ p) ^ u * θw ^ (v * (q : ℤ)) := by rw [hθ]
          _ = θw ^ (u * p + v * (q : ℤ)) := by rw [← zpow_mul, mul_comm p u, ← zpow_add]
          _ = θw := by rw [huv, zpow_one]
      rw [fiberSetoid_iff]
      exact ⟨t, by rw [htp, hθz_coe]; exact div_mul_cancel₀ _ ha,
        by rw [htq]; exact inv_mul_cancel_right b.2 a.2⟩
  · intro hab
    obtain ⟨t, h1, h2⟩ := fiberSetoid_iff.mp hab
    apply Subtype.ext
    simp only [coe_modelLeafMap_apply, ← h1, ← h2, mul_pow, Circle.coe_mul, mul_zpow]
    have ht0 : (t : ℂ) ≠ 0 := Circle.coe_ne_zero t
    calc
      (a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p) =
          (((t ^ p : Circle) : ℂ) ^ q * ((t ^ (q : ℤ) : Circle) : ℂ) ^ (-p)) *
            ((a.1 : ℂ) ^ q * (a.2 : ℂ) ^ (-p)) := by
        simp only [Circle.coe_zpow, ← zpow_natCast, ← zpow_mul, mul_comm p (q : ℤ),
          zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ ht0), one_mul]
      _ = (((t ^ p : Circle) : ℂ) ^ q * (a.1 : ℂ) ^ q) *
            (((t ^ (q : ℤ) : Circle) : ℂ) ^ (-p) * (a.2 : ℂ) ^ (-p)) := by ring

/-- Bijection `Quotient (fiberSetoid p q) ≃ closedBall (0 : ℂ) 1` induced by `modelLeafMap`. -/
noncomputable def modelLeafEquiv (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) :
    Quotient (fiberSetoid p (q : ℤ)) ≃ Metric.closedBall (0 : ℂ) 1 :=
  Equiv.ofBijective
    (Quotient.lift (modelLeafMap p q hq) fun _ _ h ↦
      (modelLeafMap_eq_iff_fiberSetoid hq hpq).mpr h)
    ⟨Quotient.ind₂ fun _ _ h ↦ Quotient.sound ((modelLeafMap_eq_iff_fiberSetoid hq hpq).mp h),
      fun w ↦ let ⟨a, ha⟩ := modelLeafMap_surjective p hq w; ⟨Quotient.mk _ a, ha⟩⟩

/-- Explicit formula for `modelLeafEquiv` via `Quotient.lift`. -/
theorem modelLeafEquiv_def (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) :
    (modelLeafEquiv p q hq hpq :
      Quotient (fiberSetoid p (q : ℤ)) → Metric.closedBall (0 : ℂ) 1) =
        Quotient.lift (modelLeafMap p q hq) fun _ _ h ↦
          (modelLeafMap_eq_iff_fiberSetoid hq hpq).mpr h := rfl

/-- Evaluating `modelLeafEquiv` on a `Quotient.mk` class recovers `modelLeafMap`. -/
@[simp, grind =]
theorem modelLeafEquiv_mk (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ))
    (a : SolidTorus) :
    modelLeafEquiv p q hq hpq (Quotient.mk (fiberSetoid p (q : ℤ)) a) =
      modelLeafMap p q hq a := rfl

/-- Evaluating `modelLeafEquiv` on a `Quotient.mk''` class recovers `modelLeafMap`. -/
@[simp, grind =]
theorem modelLeafEquiv_mk' (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ))
    (a : SolidTorus) :
    modelLeafEquiv p q hq hpq (Quotient.mk'' a) = modelLeafMap p q hq a := rfl

/-- Canonical homeomorphism between the leaf space `Quotient (fiberSetoid p q)` (`0 < q`,
`IsCoprime p q`) and the closed unit disk `closedBall (0 : ℂ) 1`. -/
noncomputable def modelLeafHomeomorph (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) :
    Quotient (fiberSetoid p (q : ℤ)) ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := modelLeafEquiv p q hq hpq)
    (isQuotientMap_quotient_mk'.continuous_iff.mpr (modelLeafMap p q hq).continuous)

/-- Explicit characterization of `modelLeafHomeomorph` via `modelLeafEquiv`. -/
theorem modelLeafHomeomorph_def (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) :
    (modelLeafHomeomorph p q hq hpq :
      Quotient (fiberSetoid p (q : ℤ)) → Metric.closedBall (0 : ℂ) 1) =
        modelLeafEquiv p q hq hpq := rfl

/-- Evaluating `modelLeafHomeomorph` on a `Quotient.mk` class recovers `modelLeafMap`. -/
@[simp, grind =]
theorem modelLeafHomeomorph_mk (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ))
    (a : SolidTorus) :
    modelLeafHomeomorph p q hq hpq (Quotient.mk (fiberSetoid p (q : ℤ)) a) =
      modelLeafMap p q hq a := rfl

/-- Evaluating `modelLeafHomeomorph` on a `Quotient.mk''` class recovers `modelLeafMap`. -/
@[simp, grind =]
theorem modelLeafHomeomorph_mk' (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ))
    (a : SolidTorus) :
    modelLeafHomeomorph p q hq hpq (Quotient.mk'' a) = modelLeafMap p q hq a := rfl

end SolidTorus

open SolidTorus

/-! ### 2. Global leaf-space topology of Seifert fibrations -/

namespace IsSeifertFibration

variable {M : Type*} [TopologicalSpace M] {r : Setoid M}

/-- Every fiber `{y : M | r x y}` of a Seifert fibration is nonempty. -/
theorem fiber_nonempty (h : IsSeifertFibration r) (x : M) : ({y : M | r x y}).Nonempty := by
  obtain ⟨φ⟩ := h.nonempty_homeomorph_circle x
  exact ⟨(φ.symm 1).1, (φ.symm 1).2⟩

/-- Every fiber `{y : M | r x y}` of a Seifert fibration is compact. -/
theorem isCompact_fiber (h : IsSeifertFibration r) (x : M) : IsCompact {y : M | r x y} := by
  obtain ⟨φ⟩ := h.nonempty_homeomorph_circle x
  have : CompactSpace {y : M | r x y} := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr this

/-- Every fiber `{y : M | r x y}` of a Seifert fibration is connected. -/
theorem isConnected_fiber (h : IsSeifertFibration r) (x : M) : IsConnected {y : M | r x y} := by
  obtain ⟨φ⟩ := h.nonempty_homeomorph_circle x
  have : ConnectedSpace {y : M | r x y} := φ.symm.surjective.connectedSpace φ.symm.continuous
  exact isConnected_iff_connectedSpace.mpr this

/-- Every fiber `{y : M | r x y}` of a Seifert fibration on a Hausdorff space is closed. -/
theorem isClosed_fiber [T2Space M] (h : IsSeifertFibration r) (x : M) :
    IsClosed {y : M | r x y} := (h.isCompact_fiber x).isClosed

/-- Under a Seifert fibration `r`, the `r`-saturation `{y | ∃ x ∈ U, r x y}` of any open set
`U ⊆ M` is open. -/
theorem isOpen_saturation (h : IsSeifertFibration r) {U : Set M} (hU : IsOpen U) :
    IsOpen {y : M | ∃ x ∈ U, r x y} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, hxy⟩
  obtain ⟨p, q, -, -, e, hy_src, he⟩ := isSeifertFibration_iff.mp h y
  have hx_src : x ∈ e.source := he.source_saturated y hy_src x (r.symm hxy)
  obtain ⟨t, ht⟩ := fiberSetoid_iff_exists_seifertSMul.mp ((he.rel_iff x hx_src y hy_src).mp hxy)
  let V : Set SolidTorus := seifertHomeomorph p q t '' (e '' (U ∩ e.source))
  have hV_open : IsOpen V :=
    (seifertHomeomorph p q t).isOpenMap _ (e.isOpen_image_of_subset_source
      (hU.inter e.open_source) inter_subset_right)
  refine ⟨e.source ∩ e ⁻¹' V, ?_, e.continuousOn.isOpen_inter_preimage e.open_source hV_open,
    ⟨hy_src, ⟨e x, ⟨x, ⟨hxU, hx_src⟩, rfl⟩, ht⟩⟩⟩
  rintro z ⟨hz_src, ⟨_, ⟨x', ⟨hx'U, hx'_src⟩, rfl⟩, hza⟩⟩
  exact ⟨x', hx'U, (he.rel_iff x' hx'_src z hz_src).mpr
    (fiberSetoid_iff_exists_seifertSMul.mpr ⟨t, hza⟩)⟩

/-- The leaf-space quotient projection `Quotient.mk'' : M → Quotient r` is an open map. -/
theorem isOpenMap_quotientMk (h : IsSeifertFibration r) :
    IsOpenMap (Quotient.mk'' : M → Quotient r) := by
  intro U hU
  have hquot : Topology.IsQuotientMap (Quotient.mk'' : M → Quotient r) :=
    ⟨⟨rfl⟩, Quotient.mk''_surjective⟩
  rw [← hquot.isOpen_preimage]
  have hpre : (Quotient.mk'' : M → Quotient r) ⁻¹' ((Quotient.mk'' : M → Quotient r) '' U) =
      {y : M | ∃ x ∈ U, r x y} := by
    ext y; simp only [mem_preimage, mem_image, Quotient.eq'', mem_ofPred_eq]
  rw [hpre]
  exact h.isOpen_saturation hU

/-- The leaf-space projection `Quotient.mk'' : M → Quotient r` is an open quotient map. -/
theorem isOpenQuotientMap_quotientMk (h : IsSeifertFibration r) :
    IsOpenQuotientMap (Quotient.mk'' : M → Quotient r) :=
  ⟨Quotient.mk''_surjective, continuous_quotient_mk', h.isOpenMap_quotientMk⟩

/-- Every open neighborhood `W` of `{y | r x y}` contains an open `r`-saturated subset `U ⊆ W`
with `x ∈ U`. -/
theorem exists_isOpen_saturated_subset (h : IsSeifertFibration r) {x : M} {W : Set M}
    (hW : IsOpen W) (hxW : {y : M | r x y} ⊆ W) :
    ∃ U : Set M, IsOpen U ∧ (∀ y ∈ U, ∀ z, r y z → z ∈ U) ∧ x ∈ U ∧ U ⊆ W := by
  obtain ⟨p, q, -, -, e, hx_src, he⟩ := isSeifertFibration_iff.mp h x
  let T : Set SolidTorus := e '' (W ∩ e.source)
  have hT_open : IsOpen T :=
    e.isOpen_image_of_subset_source (hW.inter e.open_source) inter_subset_right
  let C : Set SolidTorus := {a : SolidTorus | ∀ t : Circle, seifertSMul p q t a ∈ T}
  have hC_compl : Cᶜ =
      Prod.snd '' ((fun ta : Circle × SolidTorus ↦ seifertSMul p q ta.1⁻¹ ta.2) ⁻¹' Tᶜ) := by
    ext a
    simp only [C, mem_compl_iff, mem_ofPred_eq, not_forall, mem_image, Prod.exists,
      mem_preimage, exists_eq_right]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t⁻¹, by simpa only [inv_inv] using ht⟩, fun ⟨t, ht⟩ ↦ ⟨t⁻¹, ht⟩⟩
  have hC_open : IsOpen C := by
    rw [← isClosed_compl_iff, hC_compl]
    have hcont : Continuous (fun ta : Circle × SolidTorus ↦ seifertSMul p q ta.1⁻¹ ta.2) :=
      (continuous_seifertSMul_uncurry p q).comp
        ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
    exact isClosedMap_snd_of_compactSpace _ (hT_open.isClosed_compl.preimage hcont)
  have hex_C : e x ∈ C := fun t ↦ by
    have hmem_t : seifertSMul p q t (e x) ∈ {b | fiberSetoid p q (e x) b} :=
      fiberSetoid_iff_exists_seifertSMul.mpr ⟨t, rfl⟩
    rw [← he.image_setOf_rel hx_src] at hmem_t
    obtain ⟨y, hy, hy_eq⟩ := hmem_t
    exact ⟨y, ⟨hxW hy, he.source_saturated x hx_src y hy⟩, hy_eq⟩
  refine ⟨e.source ∩ e ⁻¹' C, e.continuousOn.isOpen_inter_preimage e.open_source hC_open, ?_,
    ⟨hx_src, hex_C⟩, ?_⟩
  · rintro y ⟨hy_src, hyC⟩ z hyz
    have hz_src : z ∈ e.source := he.source_saturated y hy_src z hyz
    obtain ⟨t, ht⟩ := fiberSetoid_iff_exists_seifertSMul.mp ((he.rel_iff y hy_src z hz_src).mp hyz)
    refine ⟨hz_src, fun s ↦ ?_⟩
    show seifertSMul p q s (e z) ∈ T
    rw [← ht, ← seifertSMul_mul]
    exact hyC (s * t)
  · rintro y ⟨hy_src, hyC⟩
    obtain ⟨y', ⟨hy'W, hy'_src⟩, hy'_eq⟩ : e y ∈ T := by simpa only [seifertSMul_one] using hyC 1
    exact e.injOn hy'_src hy_src hy'_eq ▸ hy'W

/-- The leaf-space quotient projection `Quotient.mk'' : M → Quotient r` is a closed map. -/
theorem isClosedMap_quotientMk (h : IsSeifertFibration r) :
    IsClosedMap (Quotient.mk'' : M → Quotient r) := by
  intro F hF
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro q hxq
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  have hxFc : {y : M | r x y} ⊆ Fᶜ := fun y hxy hyF ↦
    hxq ⟨y, hyF, Quotient.eq''.mpr (r.symm hxy)⟩
  obtain ⟨U, hU_open, hU_sat, hxU, hUFc⟩ :=
    h.exists_isOpen_saturated_subset hF.isOpen_compl hxFc
  refine ⟨Quotient.mk'' '' U, ?_, h.isOpenMap_quotientMk U hU_open, ⟨x, hxU, rfl⟩⟩
  rintro _ ⟨u, huU, rfl⟩ ⟨w, hwF, hwu⟩
  exact hUFc (hU_sat u huU w (Quotient.eq''.mp hwu.symm)) hwF

/-- For a Seifert fibration `r` on a Hausdorff space `M`, the leaf space `Quotient r` is
Hausdorff. -/
theorem t2Space_quotient [T2Space M] (h : IsSeifertFibration r) : T2Space (Quotient r) := by
  rw [t2Space_iff]
  rintro ⟨x₁⟩ ⟨x₂⟩ hne
  have hrel : ¬ r x₁ x₂ := fun hr ↦ hne (Quotient.sound hr)
  have hdisj : Disjoint {y : M | r x₁ y} {y : M | r x₂ y} :=
    disjoint_left.mpr fun y hy₁ hy₂ ↦ hrel (r.trans hy₁ (r.symm hy₂))
  obtain ⟨W₁, W₂, hW₁, hW₂, hx₁W₁, hx₂W₂, hdisjW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (h.isCompact_fiber x₁) (h.isCompact_fiber x₂) hdisj
  obtain ⟨U₁, hU₁_open, hU₁_sat, hx₁U₁, hU₁W₁⟩ := h.exists_isOpen_saturated_subset hW₁ hx₁W₁
  obtain ⟨U₂, hU₂_open, _, hx₂U₂, hU₂W₂⟩ := h.exists_isOpen_saturated_subset hW₂ hx₂W₂
  have hdisjU : Disjoint U₁ U₂ := hdisjW.mono hU₁W₁ hU₂W₂
  refine ⟨Quotient.mk'' '' U₁, Quotient.mk'' '' U₂,
    h.isOpenMap_quotientMk U₁ hU₁_open, h.isOpenMap_quotientMk U₂ hU₂_open,
    ⟨x₁, hx₁U₁, rfl⟩, ⟨x₂, hx₂U₂, rfl⟩, disjoint_left.mpr ?_⟩
  rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hy_eq⟩
  exact disjoint_left.mp hdisjU (hU₁_sat y₁ hy₁ y₂ (Quotient.exact hy_eq.symm)) hy₂

/-- Every space admitting a Seifert fibration is weakly locally compact. -/
theorem weaklyLocallyCompactSpace (h : IsSeifertFibration r) : WeaklyLocallyCompactSpace M := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨-, -, -, -, e, hx_src, -⟩ := isSeifertFibration_iff.mp h x
  have : LocallyCompactSpace e.target := e.open_target.locallyCompactSpace
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (⟨e x, e.map_source hx_src⟩ : e.target)
  let f : e.target ≃ₜ e.source := e.toHomeomorphSourceTarget.symm
  refine ⟨Subtype.val '' (f '' K), (hK_comp.image f.continuous).image continuous_subtype_val, ?_⟩
  have hfK : f '' K ∈ 𝓝 (⟨x, hx_src⟩ : e.source) := by
    have hfx : f ⟨e x, e.map_source hx_src⟩ = ⟨x, hx_src⟩ := Subtype.ext (e.left_inv hx_src)
    rw [← hfx]
    exact f.isOpenMap.image_mem_nhds hK_nhds
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hfK
  obtain ⟨V, hV_nhds, hV_sub⟩ := hfK
  refine Filter.mem_of_superset (Filter.inter_mem hV_nhds (e.open_source.mem_nhds hx_src)) ?_
  rintro y ⟨hyV, hy_src⟩
  exact ⟨⟨y, hy_src⟩, hV_sub hyV, rfl⟩

/-- Every Hausdorff space admitting a Seifert fibration is locally compact. -/
theorem locallyCompactSpace [T2Space M] (h : IsSeifertFibration r) : LocallyCompactSpace M := by
  have := h.weaklyLocallyCompactSpace
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- For a Seifert fibration `r` on a Hausdorff space `M`, `Quotient r` is locally compact. -/
theorem locallyCompactSpace_quotient [T2Space M] (h : IsSeifertFibration r) :
    LocallyCompactSpace (Quotient r) := by
  have := h.locallyCompactSpace
  exact h.isOpenQuotientMap_quotientMk.locallyCompactSpace

/-- For a Seifert fibration `r` on `M`, the leaf space `Quotient r` is compact if and only if `M`
is compact. -/
theorem compactSpace_quotient_iff (h : IsSeifertFibration r) :
    CompactSpace (Quotient r) ↔ CompactSpace M := by
  refine ⟨fun hq ↦ ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hU_open hU_cov ↦ ?_⟩,
    fun _ ↦ Quot.compactSpace⟩
  classical
  have hfib (x : M) : ∃ t : Finset ι, {y : M | r x y} ⊆ ⋃ i ∈ t, U i :=
    (h.isCompact_fiber x).elim_finite_subcover U hU_open ((subset_univ _).trans hU_cov)
  choose t ht using hfib
  have hsat (x : M) : ∃ V : Set M, IsOpen V ∧ (∀ y ∈ V, ∀ z, r y z → z ∈ V) ∧
      x ∈ V ∧ V ⊆ ⋃ i ∈ t x, U i :=
    h.exists_isOpen_saturated_subset (isOpen_biUnion fun i _ ↦ hU_open i) (ht x)
  choose V hV_open hV_sat hxV hVW using hsat
  let π : M → Quotient r := Quotient.mk''
  have hπ_cov : (univ : Set (Quotient r)) ⊆ ⋃ x : M, π '' V x := by
    intro q _
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
    exact mem_iUnion.mpr ⟨x, x, hxV x, rfl⟩
  obtain ⟨S, hS⟩ := hq.isCompact_univ.elim_finite_subcover (fun x ↦ π '' V x)
    (fun x ↦ h.isOpenMap_quotientMk (V x) (hV_open x)) hπ_cov
  refine ⟨S.biUnion t, fun y _ ↦ ?_⟩
  have hπy : π y ∈ ⋃ x ∈ S, π '' V x := hS (mem_univ (π y))
  simp only [mem_iUnion, exists_prop] at hπy
  obtain ⟨x, hxS, z, hzV, hzy⟩ := hπy
  have hyW : y ∈ ⋃ i ∈ t x, U i := hVW x (hV_sat x z hzV y (Quotient.eq''.mp hzy))
  simp only [mem_iUnion, exists_prop] at hyW ⊢
  obtain ⟨i, hit, hyU⟩ := hyW
  exact ⟨i, Finset.mem_biUnion.mpr ⟨x, hxS, hit⟩, hyU⟩

/-- For a Seifert fibration `r` on a second-countable space `M`, `Quotient r` is
second-countable. -/
theorem secondCountableTopology_quotient [SecondCountableTopology M] (h : IsSeifertFibration r) :
    SecondCountableTopology (Quotient r) :=
  h.isOpenQuotientMap_quotientMk.secondCountableTopology

end IsSeifertFibration

/-- No nonempty discrete topological space admits a Seifert fibration. -/
theorem not_isSeifertFibered_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [Nonempty X] : ¬ IsSeifertFibered X := by
  intro h
  obtain ⟨r, hr⟩ := isSeifertFibered_iff.mp h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨φ⟩ := hr.nonempty_homeomorph_circle x
  have : DiscreteTopology {y : X | r x y} := inferInstance
  have : DiscreteTopology Circle := φ.symm.isEmbedding.discreteTopology
  have h1 : (1 : Circle) ≠ (-1 : Circle) := fun heq ↦ by
    have h2 : (1 : ℂ) = -1 := congrArg Subtype.val heq; norm_num at h2
  exact h1 (isPreconnected_univ.constant continuous_id.continuousOn trivial trivial)

/-- Negative witness on a nontrivial carrier: discrete `Bool` is not Seifert fibered. -/
theorem not_isSeifertFibered_bool : ¬ IsSeifertFibered Bool :=
  not_isSeifertFibered_of_discreteTopology

end TauCeti
