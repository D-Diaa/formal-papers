/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddSpecialization

/-!
# Specialized Properties, Schur's Lemma, Negligibility, and Alcove Decomposition

Building on `SoOddSpecialization`, this file establishes the universal properties of pole-free
irreducible projectors `SoOddRegIrred r k n w` at the root of unity
$s_0 = \exp(\pi i / (4(k + 2r - 1)))$:

1. **Hom-vanishing** (`soOddRegIrred_hom_eq_zero_of_ne`, `soOddRegIrred_homC_eq_zero_of_ne`)
   between pole-free projectors of distinct highest weights.
2. **Regular & Complex Schur's Lemma** (`soOddRegIrred_schur_reg`, `soOddRegIrred_schurC`) via
   the ordinary matrix trace.
3. **Kac--Peterson Data Match**: specialized ribbon twist (`soOddRegIrred_twistC`), quantum
   dimension (`soOddRegIrred_qdimC`), and Hopf link (`soOddRegIrred_hopfLinkC`).
4. **Boundary-Wall Negligibility** (`soOddRegIrred_wall_negligible`): pole-free projectors on the
   affine reflection wall $(v + 2\rho)_0 + (v + 2\rho)_1 = 2m$ are negligible.
5. **Spherical Trace Symmetry** (`soOdd_spherical_trace_eq`): $\mathrm{tr}(K_{-2\rho} f) =
   \mathrm{tr}(K_{2\rho} f)$ for every specialized generic endomorphism $f$.
6. **Rank-1 Splitting for Trivial Weight $0$** (`soOddRegIrred_split_zero`): any pole-free
   projector of highest weight $0$ splits regularly through $S^{\otimes 0} = \mathbf{1}$.
7. **Inductive Alcove-Plus-Negligible Decomposition** (`exists_soOddSpinorPow_alcove_decomp`):
   for every $n \ge 0$, $\mathrm{id}_{S^{\otimes n}}$ decomposes as a finite orthogonal sum of
   pole-free alcove projectors plus a regular negligible remainder.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

private lemma soOdd_ringHom_unit_zpow {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (u : Rˣ) (e : ℤ) :
    φ ((u ^ e : Rˣ) : R) = ((Units.map φ.toMonoidHom u ^ e : R'ˣ) : R') := by
  rw [← map_zpow (Units.map φ.toMonoidHom) u e]; rfl

private lemma soOdd_ringHom_unit_sq_zpow {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (u : Rˣ) (e : ℤ) :
    φ (((u ^ 2) ^ e : Rˣ) : R) =
      (((Units.map φ.toMonoidHom u ^ 2) ^ e : R'ˣ) : R') := by
  rw [← map_pow (Units.map φ.toMonoidHom) u 2, ← map_zpow (Units.map φ.toMonoidHom) (u ^ 2) e]
  rfl

section SpecializedProperties

/-- **Generic Hom-vanishing between distinct highest weights**. -/
lemma generic_irred_hom_eq_zero_of_ne_hw {r a b : ℕ} {w₁ w₂ : Fin r → ℤ} (hne : w₁ ≠ w₂)
    {V₁ : Submodule (RatFunc ℂ) ((Fin a → Fin r → Bool) → RatFunc ℂ)}
    {V₂ : Submodule (RatFunc ℂ) ((Fin b → Fin r → Bool) → RatFunc ℂ)}
    (hV₁ : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) V₁)
    (hV₂ : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b) V₂)
    {u₁ : (Fin a → Fin r → Bool) → RatFunc ℂ} (hu₁V : u₁ ∈ V₁) (hu₁0 : u₁ ≠ 0)
    (hu₁ : IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) w₁ u₁)
    {u₂ : (Fin b → Fin r → Bool) → RatFunc ℂ} (hu₂V : u₂ ∈ V₂) (hu₂0 : u₂ ≠ 0)
    (hu₂ : IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b) w₂ u₂)
    (p₁ : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a))
    (hp₁_mem : ∀ z, p₁.toMatrix *ᵥ z ∈ V₁)
    (p₂ : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b))
    (hp₂_mem : ∀ z, p₂.toMatrix *ᵥ z ∈ V₂)
    (f : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b)) :
    p₂.comp (f.comp p₁) = SoOddQHom.zero _ _ := by
  let M_a := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a
  let M_b := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b
  let g : SoOddQHom M_a M_b := p₂.comp f
  have hgu₁ : g.toMatrix *ᵥ u₁ = 0 := by
    by_contra hnz
    have hmem : g.toMatrix *ᵥ u₁ ∈ V₂ := by
      simp only [g, SoOddQHom.comp_toMatrix, ← Matrix.mulVec_mulVec]; exact hp₂_mem _
    have hhw : IsSoOddHW M_b w₁ (g.toMatrix *ᵥ u₁) := by
      refine ⟨fun y hy ↦ ?_, fun i ↦ ?_⟩
      · rw [Matrix.mulVec, dotProduct] at hy
        obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        rw [g.wt_eq y x (left_ne_zero_of_mul hx)]
        exact hu₁.1 x (right_ne_zero_of_mul hx)
      · rw [Matrix.mulVec_mulVec, ← g.comm_e i, ← Matrix.mulVec_mulVec, hu₁.2 i, Matrix.mulVec_zero]
    exact hne (irred_hw_weight_unique hV₂ hmem hnz hhw hu₂V hu₂0 hu₂)
  have hseq : ∀ l, g.toMatrix *ᵥ applyFSeq M_a l u₁ = 0 := by
    intro l
    induction l with
    | nil => exact hgu₁
    | cons i l ih =>
      rw [applyFSeq_cons, Matrix.mulVec_mulVec, g.comm_f i, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_zero]
  have hvan : ∀ z ∈ V₁, g.toMatrix *ᵥ z = 0 := by
    intro z hz
    rw [irred_eq_span_applyFSeq hV₁ hu₁V hu₁0 hu₁] at hz
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [Matrix.mulVec_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [Matrix.mulVec_smul, hx, smul_zero]) hz
    rintro _ ⟨l, rfl⟩
    exact hseq l
  ext y x
  have h1 := congrFun (hvan _ (hp₁_mem (Pi.single x 1))) y
  rw [Matrix.mulVec_mulVec] at h1
  simpa [g, SoOddQHom.comp_toMatrix, Matrix.mulVec_single, Matrix.mul_assoc] using h1

/-- **Specialized Hom-vanishing**: for any two pole-free irreducible projectors of distinct weights
and any regular morphism `f_reg`, the cut-down specialized morphism vanishes. -/
theorem soOddRegIrred_hom_eq_zero_of_ne {r k a b : ℕ} {w₁ w₂ : Fin r → ℤ} (hne : w₁ ≠ w₂)
    (X : SoOddRegIrred r k a w₁) (Y : SoOddRegIrred r k b w₂)
    (f_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) :
    Y.projReg.comp (f_reg.comp X.projReg) = SoOddQHom.zero _ _ := by
  have hc := soOddRootVal_ne_zero r k
  apply soOddLiftHom_injective hc
  rw [soOddLiftHom_comp, soOddLiftHom_comp, soOddLiftHom_zero, X.lift_eq, Y.lift_eq]
  obtain ⟨u₁, hu₁V, hu₁0, hu₁⟩ := X.hw
  obtain ⟨u₂, hu₂V, hu₂0, hu₂⟩ := Y.hw
  exact generic_irred_hom_eq_zero_of_ne_hw hne X.irred Y.irred hu₁V hu₁0 hu₁ hu₂V hu₂0 hu₂
    X.proj X.mem Y.proj Y.mem (soOddLiftHom hc f_reg)

lemma soOddRegIrred_homC_eq_zero_of_ne {r k a b : ℕ} {w₁ w₂ : Fin r → ℤ} (hne : w₁ ≠ w₂)
    (X : SoOddRegIrred r k a w₁) (Y : SoOddRegIrred r k b w₂)
    (f_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b)) :
    Y.projC.comp ((soOddEvRoot f_reg).comp X.projC) = SoOddQHom.zero _ _ := by
  have h := congrArg soOddEvRoot (soOddRegIrred_hom_eq_zero_of_ne hne X Y f_reg)
  simpa only [SoOddRegIrred.projC_def, soOddEvRoot_comp, soOddEvRoot_zero] using h

/-- **Regular Schur's Lemma** (via ordinary matrix trace): for ANY pole-free irreducible projector
`X` (whether alcoved or on the wall!) and any regular endomorphism `f_reg`, `p ∘ f_reg ∘ p` is a
regular scalar multiple of `p`. -/
theorem soOddRegIrred_schur_reg {r k n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w)
    (f_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)) :
    ∃ α : SoOddRegAt (soOddRootVal r k),
      X.projReg.comp (f_reg.comp X.projReg) = SoOddQHom.smul α X.projReg := by
  let c := soOddRootVal r k
  have hc : c ≠ 0 := soOddRootVal_ne_zero r k
  let M_K := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n
  let g_reg := X.projReg.comp (f_reg.comp X.projReg)
  let g : SoOddQHom M_K M_K := soOddLiftHom hc g_reg
  have hg_def : g = X.proj.comp ((soOddLiftHom hc f_reg).comp X.proj) := by
    simp only [g, g_reg, soOddLiftHom_comp, X.lift_eq]
  obtain ⟨u, huV, hu0, hu_hw⟩ := X.hw
  have hgu_ws : g.toMatrix *ᵥ u ∈ soOddWeightSubspace M_K X.submod w := by
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [hg_def, SoOddQHom.comp_toMatrix, ← Matrix.mulVec_mulVec]; exact X.mem _
    · by_contra hnz
      rw [Matrix.mulVec, dotProduct] at hnz
      obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      exact hy ((g.wt_eq y x (left_ne_zero_of_mul hx)).trans (hu_hw.1 x (right_ne_zero_of_mul hx)))
  rw [irred_weightSpace_hw_eq_span X.irred huV hu0 hu_hw, Submodule.mem_span_singleton] at hgu_ws
  obtain ⟨αK, hαK⟩ := hgu_ws
  have hsc := irred_hom_scalar_of_apply_hw X.irred huV hu0 hu_hw g αK hαK.symm
  have hg_eq : g = SoOddQHom.smul αK X.proj := by
    ext y x
    have h1 := congrFun (hsc _ (X.mem (Pi.single x 1))) y
    rw [Matrix.mulVec_mulVec] at h1
    have hgp : g.comp X.proj = g := by
      rw [hg_def, SoOddQHom.comp_assoc, SoOddQHom.comp_assoc, X.idem]
    rw [← SoOddQHom.comp_toMatrix, hgp] at h1
    simpa [SoOddQHom.smul_toMatrix, Matrix.mulVec_single] using h1
  let d : ℕ := Module.finrank (RatFunc ℂ) X.submod
  have hd_pos : 0 < d := X.finrank_pos
  have hd_unit : IsUnit (d : SoOddRegAt c) := by
    apply soOddRegAt_isUnit_of_evAt_ne_zero
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr hd_pos.ne'
  obtain ⟨u_d, hu_d⟩ := hd_unit
  let α : SoOddRegAt c := ((u_d⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) * Matrix.trace g_reg.toMatrix
  refine ⟨α, ?_⟩
  apply soOddLiftHom_injective hc
  rw [soOddLiftHom_smul, X.lift_eq]
  change g = SoOddQHom.smul (α : RatFunc ℂ) X.proj
  rw [hg_eq]
  congr 1
  have htr_g : ((Matrix.trace g_reg.toMatrix : SoOddRegAt c) : RatFunc ℂ) =
      Matrix.trace g.toMatrix := by
    change (SoOddRegAt c).val.toRingHom (Matrix.trace g_reg.toMatrix) = _
    simp only [Matrix.trace, Matrix.diag, map_sum, g, soOddLiftHom_toMatrix, Matrix.map_apply]
  have htr_eq : Matrix.trace g.toMatrix = αK * (d : RatFunc ℂ) := by
    rw [hg_eq, SoOddQHom.smul_toMatrix, Matrix.trace_smul, smul_eq_mul, X.trace_proj_eq_finrank]
  have hd_ne : (d : RatFunc ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hmul : (d : RatFunc ℂ) * (α : RatFunc ℂ) = (d : RatFunc ℂ) * αK := by
    have h1 : ((d : SoOddRegAt c) * α : SoOddRegAt c) = Matrix.trace g_reg.toMatrix := by
      simp only [α, ← hu_d, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have h2 : ((d : SoOddRegAt c) * α : SoOddRegAt c).1 =
        (d : RatFunc ℂ) * (α : RatFunc ℂ) := by
      change (SoOddRegAt c).val.toRingHom ((d : SoOddRegAt c) * α) = _
      rw [map_mul, map_natCast]; rfl
    rw [← h2, h1, htr_g, htr_eq, mul_comm]
  exact (mul_left_cancel₀ hd_ne hmul).symm

/-- **Specialized Schur's Lemma over $\mathbb{C}$**. -/
lemma soOddRegIrred_schurC {r k n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w)
    (f_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)) :
    ∃ z : ℂ, X.projC.comp ((soOddEvRoot f_reg).comp X.projC) = SoOddQHom.smul z X.projC := by
  obtain ⟨α, hα⟩ := soOddRegIrred_schur_reg X f_reg
  refine ⟨soOddEvAt (soOddRootVal r k) α, ?_⟩
  have h := congrArg soOddEvRoot hα
  simpa only [SoOddRegIrred.projC_def, soOddEvRoot_comp, soOddEvRoot_smul] using h

/-- **Specialized Ribbon Twist** on any pole-free alcoved projector `X` of weight $w$. -/
theorem soOddRegIrred_twistC {r k n : ℕ} (hr : 2 ≤ r) (w : soOddAlcove r k)
    (X : SoOddRegIrred r k n w.1) :
    (spinorPowTwist r ℂ (soOddRootUnit r k) n).comp X.projC =
      SoOddQHom.smul (soOddTwist r k w) X.projC := by
  have hc := soOddRootVal_ne_zero r k
  let sReg := soOddRegXUnit (soOddRootVal r k) hc
  have hreg : (spinorPowTwist r (SoOddRegAt (soOddRootVal r k)) sReg n).comp X.projReg =
      SoOddQHom.smul ((sReg ^ soOddCasimir r w.1 : (SoOddRegAt (soOddRootVal r k))ˣ) :
        SoOddRegAt (soOddRootVal r k)) X.projReg := by
    apply soOddLiftHom_injective hc
    rw [soOddLiftHom_comp, soOddLiftHom_twist, soOddLiftHom_smul, X.lift_eq]
    have hu : ((sReg ^ soOddCasimir r w.1 : (SoOddRegAt (soOddRootVal r k))ˣ) : RatFunc ℂ) =
        ((soOddRatFuncXUnit ^ soOddCasimir r w.1 : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
      have h1 : Units.map (SoOddRegAt (soOddRootVal r k)).val.toRingHom.toMonoidHom sReg =
          soOddRatFuncXUnit := by ext; exact soOddRegXUnit_val _ hc
      exact (soOdd_ringHom_unit_zpow (SoOddRegAt (soOddRootVal r k)).val.toRingHom sReg _).trans
        (by rw [h1])
    rw [hu]
    obtain ⟨u, huW, hu0, hu_hw⟩ := X.hw
    exact generic_irred_twist_proj X.irred huW hu0 hu_hw X.proj X.mem
  have h := congrArg soOddEvRoot hreg
  rw [soOddEvRoot_comp, soOddEvRoot_twist, soOddEvRoot_smul] at h
  have hcas : soOddEvAt (soOddRootVal r k)
      ((sReg ^ soOddCasimir r w.1 : (SoOddRegAt (soOddRootVal r k))ˣ) :
        SoOddRegAt (soOddRootVal r k)) = soOddTwist r k w := by
    have hu : Units.map (soOddEvAt (soOddRootVal r k)).toRingHom.toMonoidHom sReg =
        soOddRootUnit r k := soOddRegXUnit_map_evAt _ hc
    rw [← soOddRootUnit_casimir hr w]
    exact (soOdd_ringHom_unit_zpow (soOddEvAt (soOddRootVal r k)).toRingHom sReg _).trans
      (by rw [hu])
  simpa only [SoOddRegIrred.projC_def, hcas] using h

/-- **Specialized Quantum Dimension** on any pole-free alcoved projector `X` of weight $w$. -/
theorem soOddRegIrred_qdimC {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w : soOddAlcove r k)
    (X : SoOddRegIrred r k n w.1) :
    spinorPowPivotalTrace X.projC = (soOddQDim r k w : ℂ) := by
  have hc := soOddRootVal_ne_zero r k
  let sReg := soOddRegXUnit (soOddRootVal r k) hc
  let χ := soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) X.submod
  have hreg : spinorPowPivotalTrace X.projReg = soOddCharEvalUnit sReg (soOddTwoRho r) χ := by
    apply Subtype.ext
    rw [soOddRegLift_pivotalTrace hc X.projReg, X.lift_eq, soOddCharEvalUnit_reg_lift]
    exact generic_pivotalTrace_proj X.proj X.idem X.mem X.id_on
  rw [SoOddRegIrred.projC_def, ← soOddEvAt_pivotalTrace_root X.projReg, hreg,
    soOddCharEvalUnit_reg_ev_root]
  exact soOddCharEvalUnit_root_qdim hr hk w (X.weyl_char (by omega)).2

/-- **Specialized Hopf Link** between any two pole-free alcoved projectors `X`, `Y`. -/
theorem soOddRegIrred_hopfLinkC {r k a b : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (w v : soOddAlcove r k) (X : SoOddRegIrred r k a w.1) (Y : SoOddRegIrred r k b v.1) :
    Matrix.trace
        (((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a).tensor
          (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b)).kTwoRhoOp *
          ((SoOddQHom.tensorHom X.projC Y.projC).comp
            ((spinorPowBraid r ℂ (soOddRootUnit r k) b a).comp
              (spinorPowBraid r ℂ (soOddRootUnit r k) a b))).toMatrix) =
      (soOddSMatrix r k w v : ℂ) := by
  have hc := soOddRootVal_ne_zero r k
  let sReg := soOddRegXUnit (soOddRootVal r k) hc
  let χw := soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) X.submod
  let χv := soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b) Y.submod
  rw [spinorPow_hopfLink_eq_trace_openHopf X.projC Y.projC]
  have hopen_reg : spinorPowPivotalTrace (X.projReg.comp (spinorPowOpenHopf Y.projReg a)) =
      soOddCharEvalUnit sReg (soOddTwoRho r) χw *
        soOddCharEvalUnit sReg (w.1 + soOddTwoRho r) χv := by
    apply Subtype.ext
    rw [soOddRegLift_pivotalTrace hc, soOddLiftHom_comp, soOddLiftHom_openHopf, X.lift_eq,
      Y.lift_eq]
    have hmul_lift : ((soOddCharEvalUnit sReg (soOddTwoRho r) χw *
        soOddCharEvalUnit sReg (w.1 + soOddTwoRho r) χv : SoOddRegAt (soOddRootVal r k)) :
        RatFunc ℂ) =
        soOddCharEvalUnit soOddRatFuncXUnit (soOddTwoRho r) χw *
          soOddCharEvalUnit soOddRatFuncXUnit (w.1 + soOddTwoRho r) χv := by
      rw [Subalgebra.coe_mul, soOddCharEvalUnit_reg_lift, soOddCharEvalUnit_reg_lift]
    rw [hmul_lift]
    rw [spinorPowPivotalTrace_def, ← spinorPow_hopfLink_eq_trace_openHopf X.proj Y.proj]
    obtain ⟨u, huW, hu0, hu_hw⟩ := X.hw
    exact generic_irred_hopfLink X.irred huW hu0 hu_hw X.proj X.idem X.mem X.id_on
      Y.proj Y.idem Y.mem Y.id_on
  have hev := congrArg (soOddEvAt (soOddRootVal r k)) hopen_reg
  rw [soOddEvAt_pivotalTrace_root, soOddEvRoot_comp, soOddEvRoot_openHopf, map_mul,
    soOddCharEvalUnit_reg_ev_root, soOddCharEvalUnit_reg_ev_root] at hev
  rw [← spinorPowPivotalTrace_def]
  change spinorPowPivotalTrace ((soOddEvRoot X.projReg).comp
    (spinorPowOpenHopf (soOddEvRoot Y.projReg) a)) = _
  rw [hev]
  exact soOddCharEvalUnit_root_sMatrix hr hk w v (X.weyl_char (by omega)).2
    (Y.weyl_char (by omega)).2

/-- **Boundary-Wall Negligibility**: any pole-free irreducible projector whose highest weight lies
on the affine reflection wall $(v + 2\rho)_0 + (v + 2\rho)_1 = 2m$ is negligible against every
specialized generic endomorphism. -/
theorem soOddRegIrred_wall_negligible {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) {v : Fin r → ℤ}
    (hwall : (v + soOddTwoRho r) ⟨0, by omega⟩ + (v + soOddTwoRho r) ⟨1, by omega⟩ =
      2 * (soOddLevelM r k : ℤ))
    (X : SoOddRegIrred r k n v)
    (f_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)) :
    spinorPowPivotalTrace (X.projC.comp (soOddEvRoot f_reg)) = 0 := by
  have hc := soOddRootVal_ne_zero r k
  let sReg := soOddRegXUnit (soOddRootVal r k) hc
  obtain ⟨z, hz⟩ := soOddRegIrred_schurC X f_reg
  have htr_id : spinorPowPivotalTrace (X.projC.comp (soOddEvRoot f_reg)) =
      z * spinorPowPivotalTrace X.projC := by
    calc spinorPowPivotalTrace (X.projC.comp (soOddEvRoot f_reg))
        = spinorPowPivotalTrace ((X.projC.comp X.projC).comp (soOddEvRoot f_reg)) := by
          rw [X.projC_idem]
      _ = spinorPowPivotalTrace (X.projC.comp ((soOddEvRoot f_reg).comp X.projC)) := by
          rw [SoOddQHom.comp_assoc, spinorPowPivotalTrace_comm, SoOddQHom.comp_assoc]
      _ = z * spinorPowPivotalTrace X.projC := by
          rw [hz, spinorPowPivotalTrace_smul]
  rw [htr_id]
  have hqdim0 : spinorPowPivotalTrace X.projC = 0 := by
    let χ := soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) X.submod
    have hreg : spinorPowPivotalTrace X.projReg = soOddCharEvalUnit sReg (soOddTwoRho r) χ := by
      apply Subtype.ext
      rw [soOddRegLift_pivotalTrace hc X.projReg, X.lift_eq, soOddCharEvalUnit_reg_lift]
      exact generic_pivotalTrace_proj X.proj X.idem X.mem X.id_on
    rw [SoOddRegIrred.projC_def, ← soOddEvAt_pivotalTrace_root X.projReg, hreg,
      soOddCharEvalUnit_reg_ev_root]
    exact soOddCharEvalUnit_root_wall_qdim hr hk hwall (X.weyl_char (by omega)).2
  rw [hqdim0, mul_zero]

private lemma soOddCharEvalUnit_neg_weylNum {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (μ ν : Fin r → ℤ) :
    soOddCharEvalUnit s (-μ) (soOddWeylNum r ν) =
      (-1 : R) ^ r * soOddCharEvalUnit s μ (soOddWeylNum r ν) := by
  simp only [soOddWeylNum_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Fintype.sum_equiv (spinorNotEquiv r) _ _ fun ε ↦ ?_
  rw [soOddCharEvalUnit_single, soOddCharEvalUnit_single]
  have hact : soOddWeylAct σ (spinorNotEquiv r ε) ν = -soOddWeylAct σ ε ν := by
    ext a
    simp only [soOddWeylAct_apply, spinorNotEquiv_apply, Pi.neg_apply]
    by_cases h : ε a = true <;> simp [h]
  have hsgn : soOddWeylSign σ (spinorNotEquiv r ε) = (-1 : ℤ) ^ r * soOddWeylSign σ ε := by
    rw [soOddWeylSign_def, soOddWeylSign_def]
    have hprod : ∏ a : Fin r, (if spinorNotEquiv r ε a then (-1 : ℤ) else 1) =
        (-1 : ℤ) ^ r * ∏ a : Fin r, (if ε a then (-1 : ℤ) else 1) := by
      have h1 : ∀ a : Fin r, (if spinorNotEquiv r ε a then (-1 : ℤ) else 1) =
          (-1 : ℤ) * (if ε a then (-1 : ℤ) else 1) := fun a ↦ by
        simp only [spinorNotEquiv_apply]; by_cases h : ε a = true <;> simp [h]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]; ring
  rw [hact, soOddWeightDot_neg_left, soOddWeightDot_neg_right, hsgn]
  push_cast
  have hsq : (-1 : R) ^ r * (-1 : R) ^ r = 1 := by rw [← mul_pow]; simp
  calc (soOddWeylSign σ ε : R) *
        (((s ^ 2) ^ (-soOddWeightDot r μ (soOddWeylAct σ ε ν)) : Rˣ) : R)
      = ((-1 : R) ^ r * (-1 : R) ^ r) * ((soOddWeylSign σ ε : R) *
          (((s ^ 2) ^ (-soOddWeightDot r μ (soOddWeylAct σ ε ν)) : Rˣ) : R)) := by
        rw [hsq, one_mul]
    _ = (-1 : R) ^ r * (((-1 : R) ^ r * (soOddWeylSign σ ε : R)) *
          (((s ^ 2) ^ (-soOddWeightDot r μ (soOddWeylAct σ ε ν)) : Rˣ) : R)) := by ring

/-- **Spherical Trace Symmetry**: for every specialized generic endomorphism $f$ on $S^{\otimes n}$,
the left pivotal trace $\mathrm{tr}(K_{-2\rho} f)$ equals the right pivotal trace
$\mathrm{tr}(K_{2\rho} f)$. -/
theorem soOdd_spherical_trace_eq {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (f_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)) :
    Matrix.trace ((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) n).neg.kTwoRhoOp *
        (soOddEvRoot f_reg).toMatrix) =
      spinorPowPivotalTrace (soOddEvRoot f_reg) := by
  have hc := soOddRootVal_ne_zero r k
  let c := soOddRootVal r k
  let sReg := soOddRegXUnit c hc
  let sK := soOddRatFuncXUnit
  let M_K := SoOddQMod.spinorPow r (RatFunc ℂ) sK n
  -- Prove the equality generically over RatFunc ℂ first
  have hgen : Matrix.trace (M_K.neg.kTwoRhoOp * (soOddLiftHom hc f_reg).toMatrix) =
      Matrix.trace (M_K.kTwoRhoOp * (soOddLiftHom hc f_reg).toMatrix) := by
    let fK := soOddLiftHom hc f_reg
    obtain ⟨m, U, hU_irr, hU_sup, hU_orth, _⟩ := generic_exists_irred_decomp r n ⊤
      ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
    have hPex : ∀ j : Fin m, ∃ P : SoOddQHom M_K M_K,
        P.comp P = P ∧ (∀ z, P.toMatrix *ᵥ z ∈ U j) ∧ (∀ z ∈ U j, P.toMatrix *ᵥ z = z) ∧
        (∀ j', j' ≠ j → ∀ z ∈ U j', P.toMatrix *ᵥ z = 0) := fun j ↦ by
      obtain ⟨P, hP_idem, hP_mem, hP_id, hP_orth⟩ :=
        generic_exists_orthProj r n (U j) (hU_irr j).1
      refine ⟨P, hP_idem, hP_mem, hP_id, fun j' hj' z hz ↦ ?_⟩
      exact hP_orth z fun u hu ↦ hU_orth j j' (Ne.symm hj') u hu z hz
    let P : Fin m → SoOddQHom M_K M_K := fun j ↦ (hPex j).choose
    have hP_idem : ∀ j, (P j).comp (P j) = P j := fun j ↦ (hPex j).choose_spec.1
    have hP_mem : ∀ j z, (P j).toMatrix *ᵥ z ∈ U j := fun j ↦ (hPex j).choose_spec.2.1
    have hP_id : ∀ j, ∀ z ∈ U j, (P j).toMatrix *ᵥ z = z := fun j ↦ (hPex j).choose_spec.2.2.1
    have hP_sum : ∑ j : Fin m, (P j).toMatrix = 1 := by
      have hact : ∀ z : (Fin n → Fin r → Bool) → RatFunc ℂ,
          (∑ j : Fin m, (P j).toMatrix) *ᵥ z = z := by
        intro z
        have hz : z ∈ ⨆ j : Fin m, U j := by rw [hU_sup]; trivial
        refine Submodule.iSup_induction
          (motive := fun z ↦ (∑ j : Fin m, (P j).toMatrix) *ᵥ z = z)
          U hz (fun j u hu ↦ ?_) (by simp) (fun a b ha hb ↦ by rw [Matrix.mulVec_add, ha, hb])
        ext y
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.sum_eq_single j]
        · exact congrFun (hP_id j u hu) y
        · intro i _ hi
          exact congrFun ((hPex i).choose_spec.2.2.2 j (Ne.symm hi) u hu) y
        · intro h; exact (h (Finset.mem_univ _)).elim
      ext y x
      have h1 := congrFun (hact (Pi.single x 1)) y
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using h1
    have hf_decomp : fK.toMatrix = ∑ j : Fin m, ((P j).comp fK).toMatrix := by
      rw [← Matrix.one_mul fK.toMatrix, ← hP_sum, Finset.sum_mul]; rfl
    rw [hf_decomp, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htr_cut : ∀ (D : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) (RatFunc ℂ)),
        (D * (P j).toMatrix = (P j).toMatrix * D) →
        Matrix.trace (D * ((P j).comp fK).toMatrix) =
          Matrix.trace (D * ((P j).comp (fK.comp (P j))).toMatrix) := fun D hD ↦ by
      have h1 : (P j).comp fK = ((P j).comp (P j)).comp fK := by rw [hP_idem j]
      rw [h1]
      simp only [SoOddQHom.comp_toMatrix]
      rw [Matrix.mul_assoc ((P j).toMatrix) ((P j).toMatrix), ← Matrix.mul_assoc D,
        hD, Matrix.mul_assoc ((P j).toMatrix), Matrix.trace_mul_comm]
      congr 1
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
    have hD_neg : M_K.neg.kTwoRhoOp * (P j).toMatrix = (P j).toMatrix * M_K.neg.kTwoRhoOp := by
      ext y x
      simp only [Matrix.mul_apply, SoOddQMod.kTwoRhoOp_apply, SoOddQMod.neg_wt]
      rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        by_cases h0 : (P j).toMatrix y x = 0
        · simp [h0]
        · rw [(P j).wt_eq y x h0, mul_comm]
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [htr_cut M_K.neg.kTwoRhoOp hD_neg, htr_cut M_K.kTwoRhoOp ((P j).comm_kTwoRho).symm]
    obtain ⟨w, u, huU, hu0, hu_hw⟩ := exists_soOddHW_of_ne_bot (hU_irr j).1 (hU_irr j).2.1
    let g := (P j).comp (fK.comp (P j))
    have hgu_ws : g.toMatrix *ᵥ u ∈ soOddWeightSubspace M_K (U j) w := by
      refine ⟨?_, fun y hy ↦ ?_⟩
      · simp only [g, SoOddQHom.comp_toMatrix, ← Matrix.mulVec_mulVec]; exact hP_mem j _
      · by_contra hnz
        rw [Matrix.mulVec, dotProduct] at hnz
        obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        exact hy ((g.wt_eq y x (left_ne_zero_of_mul hx)).trans
          (hu_hw.1 x (right_ne_zero_of_mul hx)))
    rw [irred_weightSpace_hw_eq_span (hU_irr j) huU hu0 hu_hw,
      Submodule.mem_span_singleton] at hgu_ws
    obtain ⟨α, hα⟩ := hgu_ws
    have hsc := irred_hom_scalar_of_apply_hw (hU_irr j) huU hu0 hu_hw g α hα.symm
    have hg_eq : g = SoOddQHom.smul α (P j) := by
      ext y x
      have h1 := congrFun (hsc _ (hP_mem j (Pi.single x 1))) y
      rw [Matrix.mulVec_mulVec] at h1
      have hgp : g.comp (P j) = g := by
        dsimp only [g]
        rw [SoOddQHom.comp_assoc, SoOddQHom.comp_assoc, hP_idem j]
      rw [← SoOddQHom.comp_toMatrix, hgp] at h1
      simpa [SoOddQHom.smul_toMatrix, Matrix.mulVec_single] using h1
    change Matrix.trace (M_K.neg.kTwoRhoOp * g.toMatrix) =
      Matrix.trace (M_K.kTwoRhoOp * g.toMatrix)
    rw [hg_eq, SoOddQHom.smul_toMatrix, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    have htr_pos := generic_pivotalTrace_proj (P j) (hP_idem j) (hP_mem j) (hP_id j)
    have htr_neg : Matrix.trace (M_K.neg.kTwoRhoOp * (P j).toMatrix) =
        soOddCharEvalUnit sK (-soOddTwoRho r) (soOddSubmodChar M_K (U j)) := by
      rw [← soOddProj_weighted_trace (P j) (hP_idem j) (hP_mem j) (hP_id j) (-soOddTwoRho r)]
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · simp only [SoOddQMod.kTwoRhoOp_apply, SoOddQMod.neg_wt, ↓reduceIte,
          soOddWeightDot_neg_left, soOddWeightDot_neg_right]; rfl
      · intro z _ hz; simp [SoOddQMod.kTwoRhoOp_apply, Ne.symm hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [htr_pos, htr_neg]
    have hweyl := (generic_irred_weyl_char (by omega) (U j) (hU_irr j) w u huU hu0 hu_hw).2
    have hden_ne : soOddCharEvalUnit sK (soOddTwoRho r) (soOddWeylDen r) ≠ 0 := by
      intro h0
      have hreg0 : soOddCharEvalUnit sReg (soOddTwoRho r) (soOddWeylDen r) = 0 := by
        apply Subtype.ext
        rw [soOddCharEvalUnit_reg_lift]; exact h0
      have hev0 := congrArg (soOddEvAt c) hreg0
      rw [soOddCharEvalUnit_reg_ev_root, map_zero, soOddWeylDen_def,
        soOddCharEvalUnit_root_weylNum] at hev0
      have hne : (2 * Complex.I) ^ r *
          (soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (soOddTwoRho r) : ℂ) ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero r (mul_ne_zero two_ne_zero Complex.I_ne_zero)) ?_
        have hunit : soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (soOddTwoRho r) ≠ 0 := by
          have hkp := (soOddSMatrixKP_unit_pos hr hk (soOddUnit r k)).ne'
          rw [soOddSMatrixKP_def, ← soOddLevelM_cast_real hr] at hkp
          intro h0
          apply hkp
          have hdet : Matrix.det (Matrix.of fun a b : Fin r ↦
              Real.sin (Real.pi * (soOddTwiceShifted r k (soOddUnit r k) a : ℝ) *
                (soOddTwiceShifted r k (soOddUnit r k) b : ℝ) /
                (2 * (soOddLevelM r k : ℝ)))) =
              soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (soOddTwoRho r) := by
            rw [soOddSinDet_def]; congr 1; ext a b
            have hsh : ∀ j : Fin r, soOddTwiceShifted r k (soOddUnit r k) j = soOddTwoRho r j :=
              fun j ↦ by
                rw [soOddTwiceShifted_def, soOddUnit_val, Pi.zero_apply, zero_add, soOddTwoRho_def]
            simp only [Matrix.of_apply, hsh]
          rw [hdet, h0, mul_zero]
        exact Complex.ofReal_ne_zero.mpr hunit
      exact hne hev0
    have hsign_ne : (-1 : RatFunc ℂ) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)
    have hmul :
        soOddCharEvalUnit sK (-soOddTwoRho r) (soOddSubmodChar M_K (U j)) *
          ((-1 : RatFunc ℂ) ^ r * soOddCharEvalUnit sK (soOddTwoRho r) (soOddWeylDen r)) =
        soOddCharEvalUnit sK (soOddTwoRho r) (soOddSubmodChar M_K (U j)) *
          ((-1 : RatFunc ℂ) ^ r * soOddCharEvalUnit sK (soOddTwoRho r) (soOddWeylDen r)) := by
      calc _ = soOddCharEvalUnit sK (-soOddTwoRho r) (soOddSubmodChar M_K (U j)) *
              soOddCharEvalUnit sK (-soOddTwoRho r) (soOddWeylDen r) := by
            rw [soOddWeylDen_def, soOddCharEvalUnit_neg_weylNum]
        _ = soOddCharEvalUnit sK (-soOddTwoRho r) (soOddWeylNum r (w + soOddTwoRho r)) := by
            rw [← map_mul, hweyl]
        _ = (-1 : RatFunc ℂ) ^ r *
              soOddCharEvalUnit sK (soOddTwoRho r) (soOddWeylNum r (w + soOddTwoRho r)) :=
            soOddCharEvalUnit_neg_weylNum sK (soOddTwoRho r) (w + soOddTwoRho r)
        _ = (-1 : RatFunc ℂ) ^ r *
              (soOddCharEvalUnit sK (soOddTwoRho r) (soOddSubmodChar M_K (U j)) *
                soOddCharEvalUnit sK (soOddTwoRho r) (soOddWeylDen r)) := by
            rw [← hweyl, map_mul]
        _ = _ := by ring
    exact mul_right_cancel₀ (mul_ne_zero hsign_ne hden_ne) hmul
  -- Pull back to SoOddRegAt c and specialize at c
  have hneg_sum : ∀ {R : Type} [CommRing R] (s : Rˣ)
      (f : SoOddQHom (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)),
      Matrix.trace ((SoOddQMod.spinorPow r R s n).neg.kTwoRhoOp * f.toMatrix) =
        ∑ x : Fin n → Fin r → Bool,
          (((s ^ 2) ^ (-soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r R s n).wt x)) : Rˣ) : R) * f.toMatrix x x := by
    intro R _ s f
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [SoOddQMod.kTwoRhoOp_apply, SoOddQMod.neg_wt, soOddWeightDot_neg_right]
    · intro z _ hz; simp [SoOddQMod.kTwoRhoOp_apply, Ne.symm hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hreg : Matrix.trace ((SoOddQMod.spinorPow r (SoOddRegAt c) sReg n).neg.kTwoRhoOp *
      f_reg.toMatrix) = spinorPowPivotalTrace f_reg := by
    apply Subtype.ext
    rw [soOddRegLift_pivotalTrace hc f_reg, spinorPowPivotalTrace_def, ← hgen]
    rw [hneg_sum sReg f_reg, hneg_sum sK (soOddLiftHom hc f_reg)]
    change (SoOddRegAt c).val.toRingHom _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, soOddLiftHom_toMatrix, Matrix.map_apply]
    congr 1
    have hu : Units.map (SoOddRegAt c).val.toRingHom.toMonoidHom sReg = sK := by
      ext; exact soOddRegXUnit_val c hc
    have hwt : (SoOddQMod.spinorPow r (SoOddRegAt c) sReg n).wt x =
        (SoOddQMod.spinorPow r (RatFunc ℂ) sK n).wt x := by
      simp [SoOddQMod.spinorPow_wt]
    rw [hwt]
    exact (soOdd_ringHom_unit_sq_zpow (SoOddRegAt c).val.toRingHom sReg _).trans (by rw [hu])
  have hev := congrArg (soOddEvAt c) hreg
  rw [soOddEvAt_pivotalTrace_root f_reg] at hev
  rw [← hev, hneg_sum (soOddRootUnit r k) (soOddEvRoot f_reg), hneg_sum sReg f_reg, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, soOddEvRoot_toMatrix, Matrix.map_apply]
  congr 1
  have hu : Units.map (soOddEvAt c).toRingHom.toMonoidHom sReg = soOddRootUnit r k :=
    soOddRegXUnit_map_evAt c hc
  have hwt : (SoOddQMod.spinorPow r (SoOddRegAt c) sReg n).wt x =
      (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) n).wt x := by
    simp [SoOddQMod.spinorPow_wt]
  rw [hwt]
  exact ((soOdd_ringHom_unit_sq_zpow (soOddEvAt c).toRingHom sReg _).trans (by rw [hu])).symm

/-- **Rank-1 Regular Splitting for Trivial Weight $0$**: any pole-free irreducible projector of
highest weight $0$ splits regularly through $S^{\otimes 0} = \mathbf{1}$. -/
theorem soOddRegIrred_split_zero {r k n : ℕ} (X : SoOddRegIrred r k n 0) :
    ∃ (f_reg : SoOddQHom
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) 0)
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n))
      (g_reg : SoOddQHom
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) 0)),
      g_reg.comp f_reg = SoOddQHom.id _ ∧ f_reg.comp g_reg = X.projReg := by
  let c := soOddRootVal r k
  have hc : c ≠ 0 := soOddRootVal_ne_zero r k
  let sReg := soOddRegXUnit c hc
  let sK := soOddRatFuncXUnit
  let M_K := SoOddQMod.spinorPow r (RatFunc ℂ) sK n
  let M_reg := SoOddQMod.spinorPow r (SoOddRegAt c) sReg n
  let M_0_reg := SoOddQMod.spinorPow r (SoOddRegAt c) sReg 0
  obtain ⟨u, huW, hu0, hu_hw⟩ := X.hw
  -- Every fOp i annihilates u, hence X.submod = span {u}
  have hf_zero : ∀ i : Fin r, M_K.fOp i *ᵥ u = 0 := by
    intro i
    by_contra hnz
    have hmem : M_K.fOp i *ᵥ u ∈ X.submod := X.irred.1.2.2 i u huW
    have hhw_f : IsSoOddHW M_K (-soOddSimpleRoot r i) (M_K.fOp i *ᵥ u) := by
      refine ⟨fun y hy ↦ ?_, fun j ↦ ?_⟩
      · rw [Matrix.mulVec, dotProduct] at hy
        obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        have hwt := M_K.fOp_wt i y x (left_ne_zero_of_mul hx)
        rw [hu_hw.1 x (right_ne_zero_of_mul hx)] at hwt
        exact eq_neg_of_add_eq_zero_left hwt
      · have hcomm := M_K.comm_eq j i
        have h1 : (M_K.eOp j * M_K.fOp i - M_K.fOp i * M_K.eOp j) *ᵥ u =
            (if j = i then
              Matrix.diagonal (fun x ↦ qInt (soOddQi r sK j) (soOddCoroot r j (M_K.wt x)))
            else 0) *ᵥ u := congrArg (· *ᵥ u) hcomm
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_hw.2 j,
          Matrix.mulVec_zero, sub_zero] at h1
        rw [h1]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          ext y
          rw [Matrix.mulVec_diagonal, Pi.zero_apply]
          by_cases huy : u y = 0
          · simp [huy]
          · rw [hu_hw.1 y huy, soOddCoroot_zero, qInt_zero, zero_mul]
        · simp [hji]
    have hEq := irred_hw_weight_unique X.irred hmem hnz hhw_f huW hu0 hu_hw
    exact soOddSimpleRoot_self_ne_zero r i (by
      have h1 := congrFun hEq i
      simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at h1
      exact h1)
  have hspan : X.submod = Submodule.span (RatFunc ℂ) {u} := by
    rw [irred_eq_span_applyFSeq X.irred huW hu0 hu_hw]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      cases l with
      | nil => exact Submodule.subset_span (Set.mem_singleton u)
      | cons i l' =>
        have h0 : applyFSeq M_K (i :: l') u = 0 := by
          induction l' generalizing i with
          | nil => simpa [applyFSeq_cons, applyFSeq_nil] using hf_zero i
          | cons j l'' ih =>
            have hinner : applyFSeq M_K (j :: l'') u = 0 := ih j
            rw [applyFSeq_cons, hinner, Matrix.mulVec_zero]
        change applyFSeq M_K (i :: l') u ∈ Submodule.span (RatFunc ℂ) {u}
        rw [h0]; exact Submodule.zero_mem _
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨[], rfl⟩
  have hfin1 : Module.finrank (RatFunc ℂ) X.submod = 1 := by
    rw [hspan, finrank_span_singleton hu0]
  have htr1 : Matrix.trace X.projReg.toMatrix = 1 := by
    apply Subtype.ext
    change (SoOddRegAt c).val.toRingHom (Matrix.trace X.projReg.toMatrix) = 1
    have htr_map : (SoOddRegAt c).val.toRingHom (Matrix.trace X.projReg.toMatrix) =
        Matrix.trace X.proj.toMatrix := by
      simp only [Matrix.trace, Matrix.diag, map_sum, ← X.lift_eq, soOddLiftHom_toMatrix,
        Matrix.map_apply]
      rfl
    rw [htr_map, X.trace_proj_eq_finrank, hfin1, Nat.cast_one]
  -- Pick a diagonal entry j₀ whose evaluation at c is nonzero
  have hex_j : ∃ j₀ : Fin n → Fin r → Bool,
      soOddEvAt c (X.projReg.toMatrix j₀ j₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum := congrArg (soOddEvAt c) htr1
    rw [Matrix.trace, map_sum, map_one] at hsum
    have h0 : ∑ j : Fin n → Fin r → Bool, soOddEvAt c (X.projReg.toMatrix j j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hall j
    exact zero_ne_one (h0.symm.trans hsum)
  obtain ⟨j₀, hj₀_ev⟩ := hex_j
  obtain ⟨d_unit, hd_unit⟩ := soOddRegAt_isUnit_of_evAt_ne_zero hj₀_ev
  -- Every column of X.proj is a scalar multiple of u
  have hcol : ∀ x, ∃ r_x : RatFunc ℂ, ∀ y, X.proj.toMatrix y x = r_x * u y := fun x ↦ by
    have hmem : X.proj.toMatrix *ᵥ Pi.single x 1 ∈ Submodule.span (RatFunc ℂ) {u} := by
      rw [← hspan]; exact X.mem _
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨r_x, hr_x⟩ := hmem
    refine ⟨r_x, fun y ↦ ?_⟩
    have := congrFun hr_x y
    simpa [Matrix.mulVec_single] using this.symm
  have hL_entry : ∀ a b, (SoOddRegAt c).val.toRingHom (X.projReg.toMatrix a b) =
      X.proj.toMatrix a b := fun a b ↦
    congrArg (fun f : SoOddQHom M_K M_K ↦ f.toMatrix a b) X.lift_eq
  -- Rank-1 identity on X.projReg
  have hrank1 : ∀ y x,
      X.projReg.toMatrix y j₀ * X.projReg.toMatrix j₀ x =
        X.projReg.toMatrix j₀ j₀ * X.projReg.toMatrix y x := fun y x ↦ by
    apply Subtype.ext
    have hl := map_mul (SoOddRegAt c).val.toRingHom (X.projReg.toMatrix y j₀)
      (X.projReg.toMatrix j₀ x)
    have hr' := map_mul (SoOddRegAt c).val.toRingHom (X.projReg.toMatrix j₀ j₀)
      (X.projReg.toMatrix y x)
    change (SoOddRegAt c).val.toRingHom (X.projReg.toMatrix y j₀ * X.projReg.toMatrix j₀ x) =
      (SoOddRegAt c).val.toRingHom (X.projReg.toMatrix j₀ j₀ * X.projReg.toMatrix y x)
    rw [hl, hr', hL_entry, hL_entry, hL_entry, hL_entry]
    obtain ⟨rx, hrx⟩ := hcol x
    obtain ⟨rj, hrj⟩ := hcol j₀
    rw [hrj y, hrx j₀, hrj j₀, hrx y]; ring
  -- Annihilation of X.projReg by eOp and fOp
  have he_proj : ∀ i, M_reg.eOp i * X.projReg.toMatrix = 0 := fun i ↦ by
    ext y x
    have h1 : (SoOddRegAt c).val.toRingHom ((M_reg.eOp i * X.projReg.toMatrix) y x) =
        (M_K.eOp i * X.proj.toMatrix) y x := by
      simp only [Matrix.mul_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have he : (SoOddRegAt c).val.toRingHom (M_reg.eOp i y z) = M_K.eOp i y z := by
        have h := congrFun
          (congrFun (spinorPow_eOp_map r (SoOddRegAt c).val.toRingHom sReg n i) y) z
        have hu : Units.map (SoOddRegAt c).val.toRingHom.toMonoidHom sReg = sK := by
          ext; exact soOddRegXUnit_val c hc
        rw [hu] at h; exact h
      rw [he, hL_entry]
    change (SoOddRegAt c).val.toRingHom ((M_reg.eOp i * X.projReg.toMatrix) y x) = 0
    rw [h1]
    obtain ⟨rx, hrx⟩ := hcol x
    have hvec : M_K.eOp i *ᵥ (X.proj.toMatrix *ᵥ Pi.single x 1) = 0 := by
      have hcol_eq : X.proj.toMatrix *ᵥ Pi.single x 1 = rx • u := by
        ext z; simpa [Matrix.mulVec_single] using hrx z
      rw [hcol_eq, Matrix.mulVec_smul, hu_hw.2 i, smul_zero]
    have h2 := congrFun hvec y
    rw [Matrix.mulVec_mulVec] at h2
    simpa [Matrix.mulVec_single] using h2
  have hf_proj : ∀ i, M_reg.fOp i * X.projReg.toMatrix = 0 := fun i ↦ by
    ext y x
    have h1 : (SoOddRegAt c).val.toRingHom ((M_reg.fOp i * X.projReg.toMatrix) y x) =
        (M_K.fOp i * X.proj.toMatrix) y x := by
      simp only [Matrix.mul_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hf : (SoOddRegAt c).val.toRingHom (M_reg.fOp i y z) = M_K.fOp i y z := by
        have h := congrFun
          (congrFun (spinorPow_fOp_map r (SoOddRegAt c).val.toRingHom sReg n i) y) z
        have hu : Units.map (SoOddRegAt c).val.toRingHom.toMonoidHom sReg = sK := by
          ext; exact soOddRegXUnit_val c hc
        rw [hu] at h; exact h
      rw [hf, hL_entry]
    change (SoOddRegAt c).val.toRingHom ((M_reg.fOp i * X.projReg.toMatrix) y x) = 0
    rw [h1]
    obtain ⟨rx, hrx⟩ := hcol x
    have hvec : M_K.fOp i *ᵥ (X.proj.toMatrix *ᵥ Pi.single x 1) = 0 := by
      have hcol_eq : X.proj.toMatrix *ᵥ Pi.single x 1 = rx • u := by
        ext z; simpa [Matrix.mulVec_single] using hrx z
      rw [hcol_eq, Matrix.mulVec_smul, hf_zero i, smul_zero]
    have h2 := congrFun hvec y
    rw [Matrix.mulVec_mulVec] at h2
    simpa [Matrix.mulVec_single] using h2
  have hwt_j0 : M_reg.wt j₀ = 0 := by
    have hnz : X.proj.toMatrix j₀ j₀ ≠ 0 := by
      intro h0
      have hreg0 : X.projReg.toMatrix j₀ j₀ = 0 := Subtype.ext (by
        have := hL_entry j₀ j₀; exact this.trans h0)
      exact hj₀_ev (by rw [hreg0, map_zero])
    obtain ⟨rj, hrj⟩ := hcol j₀
    have huj : u j₀ ≠ 0 := right_ne_zero_of_mul (hrj j₀ ▸ hnz)
    have hwtK := hu_hw.1 j₀ huj
    simpa [M_reg, M_K, SoOddQMod.spinorPow_wt] using hwtK
  let fMat : Matrix (Fin n → Fin r → Bool) (Fin 0 → Fin r → Bool) (SoOddRegAt c) :=
    fun y _ ↦ X.projReg.toMatrix y j₀
  let gMat : Matrix (Fin 0 → Fin r → Bool) (Fin n → Fin r → Bool) (SoOddRegAt c) :=
    fun _ x ↦ ((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) * X.projReg.toMatrix j₀ x
  let f_reg : SoOddQHom M_0_reg M_reg :=
    { toMatrix := fMat
      wt_eq := fun y x hnz ↦ by
        have h1 := X.projReg.wt_eq y j₀ hnz
        rw [h1, hwt_j0]
        simp [M_0_reg, SoOddQMod.spinorPow_wt]
      comm_e := fun i ↦ by
        have h0 : M_0_reg.eOp i = 0 := SoOddQMod.spinorPow_zero_eOp r (SoOddRegAt c) sReg i
        rw [h0, Matrix.mul_zero]
        apply Matrix.ext; intro y x
        have hL : (M_reg.eOp i * fMat) y x = (M_reg.eOp i * X.projReg.toMatrix) y j₀ := rfl
        rw [hL, he_proj i]; rfl
      comm_f := fun i ↦ by
        have h0 : M_0_reg.fOp i = 0 := SoOddQMod.spinorPow_zero_fOp r (SoOddRegAt c) sReg i
        rw [h0, Matrix.mul_zero]
        apply Matrix.ext; intro y x
        have hL : (M_reg.fOp i * fMat) y x = (M_reg.fOp i * X.projReg.toMatrix) y j₀ := rfl
        rw [hL, hf_proj i]; rfl }
  let g_reg : SoOddQHom M_reg M_0_reg :=
    { toMatrix := gMat
      wt_eq := fun y x hnz ↦ by
        have h1 := X.projReg.wt_eq j₀ x (right_ne_zero_of_mul hnz)
        rw [← h1, hwt_j0]
        simp [M_0_reg, SoOddQMod.spinorPow_wt]
      comm_e := fun i ↦ by
        have h0 : M_0_reg.eOp i = 0 := SoOddQMod.spinorPow_zero_eOp r (SoOddRegAt c) sReg i
        rw [h0, Matrix.zero_mul]
        apply Matrix.ext; intro y x
        have hpe : (X.projReg.toMatrix * M_reg.eOp i) j₀ x = 0 := by
          rw [X.projReg.comm_e i, he_proj i]; rfl
        have hL : (gMat * M_reg.eOp i) y x =
            ((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) *
              (X.projReg.toMatrix * M_reg.eOp i) j₀ x := by
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [gMat]; ring
        rw [hL, hpe, mul_zero]; rfl
      comm_f := fun i ↦ by
        have h0 : M_0_reg.fOp i = 0 := SoOddQMod.spinorPow_zero_fOp r (SoOddRegAt c) sReg i
        rw [h0, Matrix.zero_mul]
        apply Matrix.ext; intro y x
        have hpf : (X.projReg.toMatrix * M_reg.fOp i) j₀ x = 0 := by
          rw [X.projReg.comm_f i, hf_proj i]; rfl
        have hL : (gMat * M_reg.fOp i) y x =
            ((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) *
              (X.projReg.toMatrix * M_reg.fOp i) j₀ x := by
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [gMat]; ring
        rw [hL, hpf, mul_zero]; rfl }
  refine ⟨f_reg, g_reg, ?_, ?_⟩
  · apply SoOddQHom.ext; apply Matrix.ext; intro y x
    have hyx : y = x := Subsingleton.elim y x
    subst hyx
    rw [SoOddQHom.comp_toMatrix, SoOddQHom.id_toMatrix, Matrix.mul_apply, Matrix.one_apply_eq]
    have hsum_g : ∑ z, g_reg.toMatrix y z * f_reg.toMatrix z y =
        ((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) *
          ∑ z, X.projReg.toMatrix j₀ z * X.projReg.toMatrix z j₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change (((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) * X.projReg.toMatrix j₀ z) *
        X.projReg.toMatrix z j₀ = _
      ring
    rw [hsum_g]
    have hidem : ∑ z, X.projReg.toMatrix j₀ z * X.projReg.toMatrix z j₀ =
        X.projReg.toMatrix j₀ j₀ := by
      have h := congrArg (fun f : SoOddQHom M_reg M_reg ↦ f.toMatrix j₀ j₀) X.projReg_idem
      rw [SoOddQHom.comp_toMatrix, Matrix.mul_apply] at h
      exact h
    rw [hidem, ← hd_unit, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · apply SoOddQHom.ext; apply Matrix.ext; intro y x
    rw [SoOddQHom.comp_toMatrix, Matrix.mul_apply, Fintype.sum_unique]
    change X.projReg.toMatrix y j₀ *
        (((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) * X.projReg.toMatrix j₀ x) =
      X.projReg.toMatrix y x
    calc X.projReg.toMatrix y j₀ *
          (((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) * X.projReg.toMatrix j₀ x)
        = ((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) *
            (X.projReg.toMatrix y j₀ * X.projReg.toMatrix j₀ x) := by ring
      _ = ((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) *
            (X.projReg.toMatrix j₀ j₀ * X.projReg.toMatrix y x) := by rw [hrank1]
      _ = (((d_unit⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) * (d_unit : SoOddRegAt c)) *
            X.projReg.toMatrix y x := by rw [← hd_unit]; ring
      _ = X.projReg.toMatrix y x := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- **Inductive Alcove-Plus-Negligible Decomposition of $S^{\otimes n}$**: for every $n \ge 0$,
$\mathrm{id}_{S^{\otimes n}}$ decomposes over `SoOddRegAt (soOddRootVal r k)` as a finite sum of
pairwise-orthogonal pole-free alcoved projectors plus a regular negligible remainder. -/
theorem exists_soOddSpinorPow_alcove_decomp {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (n : ℕ) :
    ∃ (m : ℕ) (w : Fin m → soOddAlcove r k)
      (X : ∀ i : Fin m, SoOddRegIrred r k n (w i).1)
      (R_reg : SoOddQHom
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)),
      (∀ i j, i ≠ j → (X i).projReg.comp (X j).projReg = SoOddQHom.zero _ _) ∧
      (∑ i : Fin m, (X i).projReg.toMatrix) + R_reg.toMatrix = 1 ∧
      (∀ f_reg : SoOddQHom
          (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
            (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)
          (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
            (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n),
        spinorPowPivotalTrace ((soOddEvRoot R_reg).comp (soOddEvRoot f_reg)) = 0) := by
  classical
  have hc := soOddRootVal_ne_zero r k
  let c := soOddRootVal r k
  let sReg := soOddRegXUnit c hc
  induction n with
  | zero =>
    refine ⟨1, fun _ ↦ soOddUnit r k, fun _ ↦ soOddRegIrredZero r k,
      SoOddQHom.zero _ _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_, ?_⟩
    · simp
    · intro f_reg; rw [soOddEvRoot_zero, SoOddQHom.zero_comp, spinorPowPivotalTrace_zero]
  | succ n ih =>
    obtain ⟨m, w, X, R_reg, horth, hsum, hneg⟩ := ih
    have hstep : ∀ i : Fin m,
        ∃ (Y : ∀ b : {b : Fin r → Bool // IsSoOddDom r ((w i).1 + spinorWt r b)},
            SoOddRegIrred r k (n + 1) ((w i).1 + spinorWt r b.1)),
          (∀ b₁ b₂, b₁ ≠ b₂ → (Y b₁).projReg.comp (Y b₂).projReg = SoOddQHom.zero _ _) ∧
          (∀ b, (Y b).projReg.toMatrix =
            (Y b).projReg.toMatrix * (spinorPowTensorRight (X i).projReg).toMatrix) ∧
          (∀ b, (Y b).projReg.toMatrix =
            (spinorPowTensorRight (X i).projReg).toMatrix * (Y b).projReg.toMatrix) ∧
          ∑ b, (Y b).projReg.toMatrix =
            (spinorPowTensorRight (X i).projReg).toMatrix := fun i ↦ by
      obtain ⟨Y, hYorth, hYsum⟩ := exists_soOddPieriProj_reg hr hk (w i) (X i)
      refine ⟨Y, hYorth, fun b ↦ ?_, fun b ↦ ?_, hYsum⟩
      · rw [← hYsum, Matrix.mul_sum, Finset.sum_eq_single b]
        · exact (congrArg SoOddQHom.toMatrix (Y b).projReg_idem).symm
        · intro b' _ hb'; exact congrArg SoOddQHom.toMatrix (hYorth b b' (Ne.symm hb'))
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [← hYsum, Matrix.sum_mul, Finset.sum_eq_single b]
        · exact (congrArg SoOddQHom.toMatrix (Y b).projReg_idem).symm
        · intro b' _ hb'; exact congrArg SoOddQHom.toMatrix (hYorth b' b hb')
        · intro h; exact (h (Finset.mem_univ _)).elim
    let Y := fun i ↦ (hstep i).choose
    have hYorth : ∀ i b₁ b₂, b₁ ≠ b₂ →
        (Y i b₁).projReg.comp (Y i b₂).projReg = SoOddQHom.zero _ _ :=
      fun i ↦ (hstep i).choose_spec.1
    have hYsum : ∀ i, ∑ b, (Y i b).projReg.toMatrix =
        (spinorPowTensorRight (X i).projReg).toMatrix :=
      fun i ↦ (hstep i).choose_spec.2.2.2
    -- Partition Sigma (i : Fin m) {b // IsSoOddDom ...} into alcove and wall
    let Idx := Σ i : Fin m, {b : Fin r → Bool // IsSoOddDom r ((w i).1 + spinorWt r b)}
    let isAlc : Idx → Prop := fun p ↦ IsSoOddAlcove r k ((w p.1).1 + spinorWt r p.2.1)
    let alcSub := {p : Idx // isAlc p}
    let eAlc : Fin (Fintype.card alcSub) ≃ alcSub := (Fintype.equivFin alcSub).symm
    let w' : Fin (Fintype.card alcSub) → soOddAlcove r k := fun t ↦
      ⟨(w (eAlc t).1.1).1 + spinorWt r (eAlc t).1.2.1, (eAlc t).2⟩
    let X' : ∀ t : Fin (Fintype.card alcSub), SoOddRegIrred r k (n + 1) (w' t).1 := fun t ↦
      Y (eAlc t).1.1 (eAlc t).1.2
    -- Build regular wall remainder by summing wall projectors + spinorPowTensorRight R_reg
    let wallFinset : Finset Idx := Finset.univ.filter (fun p ↦ ¬isAlc p)
    let M_s_reg := SoOddQMod.spinorPow r (SoOddRegAt c) sReg (n + 1)
    let R_wall_reg : SoOddQHom M_s_reg M_s_reg :=
      wallFinset.toList.foldr (fun p acc ↦ (Y p.1 p.2).projReg.add acc)
        (spinorPowTensorRight R_reg)
    have hR_wall_mat : ∀ l : List Idx,
        (l.foldr (fun p acc ↦ (Y p.1 p.2).projReg.add acc)
            (spinorPowTensorRight R_reg)).toMatrix =
          (l.map fun p ↦ (Y p.1 p.2).projReg.toMatrix).sum +
            (spinorPowTensorRight R_reg).toMatrix := by
      intro l
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, SoOddQHom.add_toMatrix, ih,
          add_assoc]
    have hR_wall_sum : R_wall_reg.toMatrix =
        (∑ p ∈ wallFinset, (Y p.1 p.2).projReg.toMatrix) +
          (spinorPowTensorRight R_reg).toMatrix := by
      dsimp only [R_wall_reg]
      rw [hR_wall_mat]
      congr 1
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have horth_all : ∀ p q : Idx, p ≠ q →
        (Y p.1 p.2).projReg.comp (Y q.1 q.2).projReg = SoOddQHom.zero _ _ := by
      intro p q hpq
      by_cases h1 : p.1 = q.1
      · rcases p with ⟨i, b₁⟩; rcases q with ⟨j, b₂⟩
        dsimp only at h1; subst h1
        have hb : b₁ ≠ b₂ := fun h ↦ hpq (by rw [h])
        exact hYorth i b₁ b₂ hb
      · apply SoOddQHom.ext
        simp only [SoOddQHom.comp_toMatrix, SoOddQHom.zero_toMatrix]
        have hX0 : (spinorPowTensorRight (X p.1).projReg).toMatrix *
            (spinorPowTensorRight (X q.1).projReg).toMatrix = 0 := by
          have hcomp : (spinorPowTensorRight (X p.1).projReg).comp
              (spinorPowTensorRight (X q.1).projReg) = SoOddQHom.zero _ _ := by
            simp only [spinorPowTensorRight_def, spinorPowTensorHom_comp, SoOddQHom.comp_id,
              horth p.1 q.1 h1, spinorPowTensorHom_zero_left]
          exact congrArg SoOddQHom.toMatrix hcomp
        have hR := (hstep p.1).choose_spec.2.1 p.2
        have hL := (hstep q.1).choose_spec.2.2.1 q.2
        calc (Y p.1 p.2).projReg.toMatrix * (Y q.1 q.2).projReg.toMatrix
            = ((Y p.1 p.2).projReg.toMatrix * (spinorPowTensorRight (X p.1).projReg).toMatrix) *
                ((spinorPowTensorRight (X q.1).projReg).toMatrix *
                  (Y q.1 q.2).projReg.toMatrix) := by
              rw [← hR, ← hL]
          _ = (Y p.1 p.2).projReg.toMatrix *
                ((spinorPowTensorRight (X p.1).projReg).toMatrix *
                  (spinorPowTensorRight (X q.1).projReg).toMatrix) *
                (Y q.1 q.2).projReg.toMatrix := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hX0, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨Fintype.card alcSub, w', X', R_wall_reg, fun t₁ t₂ hne ↦ ?_, ?_, ?_⟩
    · exact horth_all (eAlc t₁).1 (eAlc t₂).1 (fun h ↦ hne (eAlc.injective (Subtype.ext h)))
    · rw [hR_wall_sum]
      have halc_sum : ∑ t : Fin (Fintype.card alcSub), (X' t).projReg.toMatrix =
          ∑ p ∈ Finset.univ.filter isAlc, (Y p.1 p.2).projReg.toMatrix := by
        have h1 : ∑ t : Fin (Fintype.card alcSub), (X' t).projReg.toMatrix =
            ∑ p : alcSub, (Y p.1.1 p.1.2).projReg.toMatrix :=
          Fintype.sum_equiv eAlc _ _ (fun _ ↦ rfl)
        rw [h1]
        exact (Finset.sum_subtype (Finset.univ.filter isAlc) (p := isAlc)
          (fun p ↦ by simp) (fun p ↦ (Y p.1 p.2).projReg.toMatrix)).symm
      rw [halc_sum, ← add_assoc, Finset.sum_filter_add_sum_filter_not]
      have htot : ∑ p : Idx, (Y p.1 p.2).projReg.toMatrix =
          ∑ i : Fin m, (spinorPowTensorRight (X i).projReg).toMatrix := by
        rw [Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun i _ ↦ hYsum i
      rw [htot]
      apply Matrix.ext; intro y x
      let y' : Fin n → Fin r → Bool := fun j ↦ y j.castSucc
      let x' : Fin n → Fin r → Bool := fun j ↦ x j.castSucc
      have hy : Fin.snoc y' (y (Fin.last n)) = y :=
        (finSnocEquiv n (Fin r → Bool)).left_inv y
      have hx : Fin.snoc x' (x (Fin.last n)) = x :=
        (finSnocEquiv n (Fin r → Bool)).left_inv x
      rw [← hy, ← hx]
      simp only [Matrix.add_apply, Matrix.sum_apply, spinorPowTensorRight_toMatrix_snoc,
        Matrix.one_apply]
      by_cases hlast : y (Fin.last n) = x (Fin.last n)
      · simp only [hlast, ↓reduceIte]
        have hsum_entry := congrFun (congrFun hsum y') x'
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply] at hsum_entry
        rw [hsum_entry]
        have hiff : (Fin.snoc (α := fun _ ↦ Fin r → Bool) y' (x (Fin.last n)) =
            Fin.snoc (α := fun _ ↦ Fin r → Bool) x' (x (Fin.last n))) ↔ y' = x' := by
          constructor
          · intro hEq; funext j
            have h := congrFun hEq j.castSucc
            simpa only [Fin.snoc_castSucc] using h
          · intro hEq; rw [hEq]
        simp [hiff]
      · simp only [hlast, ↓reduceIte, Finset.sum_const_zero, add_zero]
        have hne : Fin.snoc (α := fun _ ↦ Fin r → Bool) y' (y (Fin.last n)) ≠
            Fin.snoc (α := fun _ ↦ Fin r → Bool) x' (x (Fin.last n)) := fun hEq ↦ hlast (by
          have h := congrFun hEq (Fin.last n)
          simpa only [Fin.snoc_last] using h)
        simp [hne]
    · intro f_reg
      have hfold : ∀ l : List Idx, (∀ p ∈ l, ¬isAlc p) →
          spinorPowPivotalTrace
            ((soOddEvRoot (l.foldr (fun p acc ↦ (Y p.1 p.2).projReg.add acc)
              (spinorPowTensorRight R_reg))).comp (soOddEvRoot f_reg)) = 0 := by
        intro l hl
        induction l with
        | nil =>
          simp only [List.foldr_nil, spinorPowTensorRight_def, soOddEvRoot_tensorHom,
            soOddEvRoot_id]
          rw [show spinorPowTensorHom (soOddEvRoot R_reg)
              (SoOddQHom.id (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) 1)) =
              spinorPowTensorRight (soOddEvRoot R_reg) from rfl]
          rw [spinorPowPivotalTrace_tensorRight_comp, ← soOddEvRoot_partialTraceRight f_reg]
          exact hneg (spinorPowPartialTraceRight f_reg)
        | cons p t ih =>
          simp only [List.foldr_cons, soOddEvRoot_add, SoOddQHom.add_comp,
            spinorPowPivotalTrace_add]
          rw [ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq)), add_zero]
          have hnotalc : ¬IsSoOddAlcove r k ((w p.1).1 + spinorWt r p.2.1) :=
            hl p List.mem_cons_self
          have hwall : (((w p.1).1 + spinorWt r p.2.1) + soOddTwoRho r) ⟨0, by omega⟩ +
              (((w p.1).1 + spinorWt r p.2.1) + soOddTwoRho r) ⟨1, by omega⟩ =
              2 * (soOddLevelM r k : ℤ) :=
            (isSoOddBarAlcove_of_alcove_add_spinorWt hr (w p.1) p.2.1 p.2.2).2.resolve_left hnotalc
          exact soOddRegIrred_wall_negligible hr hk hwall (Y p.1 p.2) f_reg
      exact hfold wallFinset.toList (fun p hp ↦ by
        have := Finset.mem_toList.mp hp
        exact (Finset.mem_filter.mp this).2)

end SpecializedProperties

end CategoryTheory
