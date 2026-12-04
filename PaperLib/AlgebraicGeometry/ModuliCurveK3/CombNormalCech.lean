module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalBundle.CoverRealization
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalBundle.NodePoleMatching
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalBundle.NodeSmoothing

/-!
# Čech `H¹(C, N_{C/ℙʳ}) = 0` for the Rational Comb

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 2`, `k` algebraically closed),
this module proves the Čech cohomology vanishing theorem `exists_cech_normal_split`:
every normal section `ξ` on the overlap `U₀₁ = Localization.Away yZero` splits as
`transportNormal chartGlueEquiv (restrictNormalAway xLast ν₀) - restrictNormalAway yZero ν₁`
for global chart normal sections `ν₀` on `U₀` and `ν₁` on `U₁`.

## Main declarations

* `AlgebraicGeometry.exists_cech_normal_split`: Čech `H¹(C, N_{C/ℙʳ}) = 0` splitting of every
  normal section on the chart overlap `U₀₁` into global sections on `U₀` and `U₁`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (mem_locAway_of_forall_regular uFromQ vFromQ qFromU qFromV
  qFromU_uFromQ uFromQ_qFromU qFromV_vFromQ vFromQ_qFromV qFromV_eq_qFromU_of_linearMap
  compPt eval_homCoord_affineVeronesePt evChartComp_ker_le_mvMaxIdeal)

section CechNormalSplitting

variable {k : Type*} [Field k] {r s : ℕ}

private theorem evLocCompQuot_smul (C : RationalComb k r s) (α : Fin (s + 1)) (row0 : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I ≤ RingHom.ker (evChartComp C α row0).toRingHom)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (c : Localization.Away f)
    (z : Localization.Away f ⧸
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I) :
    evLocCompQuot C α row0 I hI f hf (c • z) =
      evLocComp C α row0 f hf c * evLocCompQuot C α row0 I hI f hf z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  change evLocCompQuot C α row0 I hI f hf (Ideal.Quotient.mk _ (c * y)) = _
  rw [evLocCompQuot_mk, evLocCompQuot_mk, map_mul]

/-- Compatibility of `transportNormal` along `chartGlueEquiv` and `nodeGlueEquiv` when restricting
a global `U₀`-section `ν₀` to `sNode1 hr C i m`. -/
private theorem restrict_transport_chartGlue_eq_nodeGlue (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2))
    (ν₀ : combIdeal0 C →ₗ[MvPolynomial (Fin r) k] (MvPolynomial (Fin r) k ⧸ combIdeal0 C)) :
    restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m)
        (transportNormal (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingEquiv
          (map_combIdeal0_chartGlueEquiv (Nat.le_of_succ_le hr) C)
          (restrictNormalAway (combIdeal0 C)
            (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr))) ν₀)) =
      transportNormal (nodeGlueEquiv hr C i m).toRingEquiv
        (map_combIdeal0_nodeGlueEquiv hr C i m)
        (restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀) := by
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let S0 := Localization.Away (sNode0 hr C i m)
  let S1 := Localization.Away (sNode1 hr C i m)
  obtain ⟨h0, h1, hsq⟩ := nodeGlueEquiv_compat hr C i m
  let φ0 : Localization.Away xLast →ₐ[k] S0 :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away xLast)
      (f := IsScalarTower.toAlgHom k P S0) xLast h0
  let φ1 : Localization.Away yZero →ₐ[k] S1 :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away yZero)
      (f := IsScalarTower.toAlgHom k P S1) yZero h1
  have hlift0 : φ0.toRingHom = locAwayLiftOfDvd (chart0Last_dvd_sNode0 hr C i m) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers xLast)
    refine RingHom.ext fun p ↦ ?_
    change φ0 (algebraMap P (Localization.Away xLast) p) =
      locAwayLiftOfDvd (chart0Last_dvd_sNode0 hr C i m) (algebraMap P (Localization.Away xLast) p)
    rw [locAwayLiftOfDvd_algebraMap]
    exact (IsLocalization.Away.liftAlgHom_apply xLast h0 _).trans
      (IsLocalization.Away.lift_eq xLast _ p)
  have hlift1 : φ1.toRingHom = locAwayLiftOfDvd (chart1Zero_dvd_sNode1 hr C i m) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers yZero)
    refine RingHom.ext fun p ↦ ?_
    change φ1 (algebraMap P (Localization.Away yZero) p) =
      locAwayLiftOfDvd (chart1Zero_dvd_sNode1 hr C i m) (algebraMap P (Localization.Away yZero) p)
    rw [locAwayLiftOfDvd_algebraMap]
    exact (IsLocalization.Away.liftAlgHom_apply yZero h1 _).trans
      (IsLocalization.Away.lift_eq yZero _ p)
  have hsq_pt : ∀ z : Localization.Away xLast,
      nodeGlueEquiv hr C i m (locAwayLiftOfDvd (chart0Last_dvd_sNode0 hr C i m) z) =
        locAwayLiftOfDvd (chart1Zero_dvd_sNode1 hr C i m) (chartGlueEquiv k hr1 z) := fun z ↦ by
    have h := AlgHom.congr_fun hsq z
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h
    rw [← RingHom.congr_fun hlift0 z, ← RingHom.congr_fun hlift1]
    exact h
  apply normalAway_ext
  intro x
  have hx_l0 : (chartGlueEquiv k hr1).symm (algebraMap P _ x.1) ∈
      Ideal.map (algebraMap P (Localization.Away xLast)) (combIdeal0 C) := by
    have hm : algebraMap P (Localization.Away yZero) x.1 ∈
        Ideal.map (chartGlueEquiv k hr1).toRingHom
          (Ideal.map (algebraMap P (Localization.Away xLast)) (combIdeal0 C)) := by
      rw [map_combIdeal0_chartGlueEquiv hr1 C]; exact Ideal.mem_map_of_mem _ x.2
    rw [Ideal.mem_map_iff_of_surjective (chartGlueEquiv k hr1).toRingHom
      (chartGlueEquiv k hr1).surjective] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    exact ((chartGlueEquiv k hr1).symm_apply_eq.mpr hyx.symm) ▸ hy
  have hxs0 : (nodeGlueEquiv hr C i m).symm (algebraMap P S1 x.1) =
      locAwayLiftOfDvd (chart0Last_dvd_sNode0 hr C i m)
        ((chartGlueEquiv k hr1).symm (algebraMap P _ x.1)) := by
    apply (nodeGlueEquiv hr C i m).injective
    rw [AlgEquiv.apply_symm_apply, hsq_pt, AlgEquiv.apply_symm_apply, locAwayLiftOfDvd_algebraMap]
  have hx_s0 : (nodeGlueEquiv hr C i m).symm (algebraMap P S1 x.1) ∈
      Ideal.map (algebraMap P S0) (combIdeal0 C) := by
    rw [hxs0, ← map_ideal_locAwayLiftOfDvd (chart0Last_dvd_sNode0 hr C i m)]
    exact Ideal.mem_map_of_mem _ hx_l0
  rw [restrictNormalOfDvd_algebraMap (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) _ x]
  have harg_l : (⟨algebraMap P (Localization.Away yZero) x.1, Ideal.mem_map_of_mem _ x.2⟩ :
      Ideal.map (algebraMap P (Localization.Away yZero)) (combIdeal1 C)) =
      ⟨(chartGlueEquiv k hr1).toRingEquiv ((chartGlueEquiv k hr1).symm (algebraMap P _ x.1)),
        by
          change chartGlueEquiv k hr1 ((chartGlueEquiv k hr1).symm _) ∈ _
          rw [AlgEquiv.apply_symm_apply]; exact Ideal.mem_map_of_mem _ x.2⟩ :=
    Subtype.ext (AlgEquiv.apply_symm_apply (chartGlueEquiv k hr1) _).symm
  have harg_r : (⟨algebraMap P S1 x.1, Ideal.mem_map_of_mem _ x.2⟩ :
      Ideal.map (algebraMap P S1) (combIdeal1 C)) =
      ⟨(nodeGlueEquiv hr C i m).toRingEquiv ((nodeGlueEquiv hr C i m).symm (algebraMap P S1 x.1)),
        by
          change nodeGlueEquiv hr C i m ((nodeGlueEquiv hr C i m).symm _) ∈ _
          rw [AlgEquiv.apply_symm_apply]; exact Ideal.mem_map_of_mem _ x.2⟩ :=
    Subtype.ext (AlgEquiv.apply_symm_apply (nodeGlueEquiv hr C i m) _).symm
  rw [harg_l, transportNormal_apply (chartGlueEquiv k hr1).toRingEquiv
      (map_combIdeal0_chartGlueEquiv hr1 C) _ ⟨_, hx_l0⟩,
    harg_r, transportNormal_apply (nodeGlueEquiv hr C i m).toRingEquiv
      (map_combIdeal0_nodeGlueEquiv hr C i m) _ ⟨_, hx_s0⟩]
  have hres0 : restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀
      ⟨(nodeGlueEquiv hr C i m).symm (algebraMap P S1 x.1), hx_s0⟩ =
      Ideal.quotientMap _ (locAwayLiftOfDvd (chart0Last_dvd_sNode0 hr C i m))
        (le_comap_locAwayLiftOfDvd (combIdeal0 C) (chart0Last_dvd_sNode0 hr C i m))
        (restrictNormalAway (combIdeal0 C) xLast ν₀ ⟨_, hx_l0⟩) := by
    rw [← restrictNormalOfDvd_restrictNormalAway (combIdeal0 C) (chart0Last_dvd_sNode0 hr C i m) ν₀]
    have hsub : (⟨(nodeGlueEquiv hr C i m).symm (algebraMap P S1 x.1), hx_s0⟩ :
        Ideal.map (algebraMap P S0) (combIdeal0 C)) =
        ⟨locAwayLiftOfDvd (chart0Last_dvd_sNode0 hr C i m)
          ((chartGlueEquiv k hr1).symm (algebraMap P _ x.1)), by rw [← hxs0]; exact hx_s0⟩ :=
      Subtype.ext hxs0
    rw [hsub, restrictNormalOfDvd_apply (combIdeal0 C) (chart0Last_dvd_sNode0 hr C i m) _
      ⟨_, hx_l0⟩]
  rw [hres0]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
    (restrictNormalAway (combIdeal0 C) xLast ν₀ ⟨_, hx_l0⟩)
  rw [← hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (hsq_pt z).symm

/-- Regularity helper for `qFromU`: if every `u l` is regular at `z`, then `qFromU X u j` is
regular at `z`. -/
private theorem qFromU_regular_at {z : k} {u : Fin (r - 1) → RatFunc k}
    (hu : ∀ l : Fin (r - 1), ∃ P Q : k[X], Q.eval z ≠ 0 ∧
      u l = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q)
    (j : Fin (r - 1)) :
    ∃ P Q : k[X], Q.eval z ≠ 0 ∧
      qFromU (algebraMap k[X] (RatFunc k) Polynomial.X) u j =
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
  have hpad : ∀ m : ℕ, ∃ P Q : k[X], Q.eval z ≠ 0 ∧
      (if h : 2 ≤ m ∧ m ≤ r then u ⟨m - 2, by omega⟩ else 0) =
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := fun m ↦ by
    split_ifs with h
    · exact hu ⟨m - 2, by omega⟩
    · exact ⟨0, 1, by simp, by simp⟩
  obtain ⟨P0, Q0, hQ0, he0⟩ := hpad (r - j.val)
  obtain ⟨P1, Q1, hQ1, he1⟩ := hpad (r - 1 - j.val)
  obtain ⟨P2, Q2, hQ2, he2⟩ := hpad (r - 2 - j.val)
  have hQ0' : algebraMap k[X] (RatFunc k) Q0 ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hQ0 (by simp [h])
  have hQ1' : algebraMap k[X] (RatFunc k) Q1 ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hQ1 (by simp [h])
  have hQ2' : algebraMap k[X] (RatFunc k) Q2 ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hQ2 (by simp [h])
  refine ⟨P0 * Q1 * Q2 - Polynomial.C 2 * Polynomial.X * P1 * Q0 * Q2 +
      Polynomial.X ^ 2 * P2 * Q0 * Q1, Q0 * Q1 * Q2, by simp [hQ0, hQ1, hQ2], ?_⟩
  change (if h : 2 ≤ r - j.val ∧ r - j.val ≤ r then u ⟨r - j.val - 2, by omega⟩ else 0) -
      2 * algebraMap k[X] (RatFunc k) Polynomial.X *
        (if h : 2 ≤ r - 1 - j.val ∧ r - 1 - j.val ≤ r then
          u ⟨r - 1 - j.val - 2, by omega⟩ else 0) +
      (algebraMap k[X] (RatFunc k) Polynomial.X) ^ 2 *
        (if h : 2 ≤ r - 2 - j.val ∧ r - 2 - j.val ≤ r then
          u ⟨r - 2 - j.val - 2, by omega⟩ else 0) = _
  rw [he0, he1, he2]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  change _ = (algebraMap k[X] (RatFunc k) P0 * algebraMap k[X] (RatFunc k) Q1 *
        algebraMap k[X] (RatFunc k) Q2 -
      2 * algebraMap k[X] (RatFunc k) Polynomial.X * algebraMap k[X] (RatFunc k) P1 *
        algebraMap k[X] (RatFunc k) Q0 * algebraMap k[X] (RatFunc k) Q2 +
      algebraMap k[X] (RatFunc k) Polynomial.X ^ 2 * algebraMap k[X] (RatFunc k) P2 *
        algebraMap k[X] (RatFunc k) Q0 * algebraMap k[X] (RatFunc k) Q1) /
      (algebraMap k[X] (RatFunc k) Q0 * algebraMap k[X] (RatFunc k) Q1 *
        algebraMap k[X] (RatFunc k) Q2)
  field_simp [hQ0', hQ1', hQ2']

private theorem mul_aeval_inv_X_eq_rev (P : k[X]) :
    (algebraMap k[X] (RatFunc k) Polynomial.X) ^ P.natDegree *
        Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ P =
      algebraMap k[X] (RatFunc k) (∑ a ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff a) * Polynomial.X ^ (P.natDegree - a)) := by
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  have ht0 : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  rw [Polynomial.aeval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_of_le le_rfl),
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haK : a ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [map_mul, map_pow, Algebra.smul_def, inv_pow]
  change t ^ P.natDegree * (algebraMap k (RatFunc k) (P.coeff a) * (t ^ a)⁻¹) =
    algebraMap k (RatFunc k) (P.coeff a) * t ^ (P.natDegree - a)
  rw [show t ^ P.natDegree = t ^ (P.natDegree - a) * t ^ a by
    rw [← pow_add, Nat.sub_add_cancel haK]]
  field_simp [pow_ne_zero a ht0]

private theorem aeval_inv_X_ne_zero_of_eval_zero {R : k[X]} (hR0 : R.eval 0 ≠ 0) :
    Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ R ≠ 0 := by
  intro h0
  have hrev := mul_aeval_inv_X_eq_rev R
  rw [h0, mul_zero] at hrev
  have hsum0 : (∑ a ∈ Finset.range (R.natDegree + 1),
      Polynomial.C (R.coeff a) * Polynomial.X ^ (R.natDegree - a)) = 0 :=
    IsFractionRing.injective k[X] (RatFunc k) (hrev.symm.trans (map_zero _).symm)
  have hcoeff : (∑ a ∈ Finset.range (R.natDegree + 1),
      Polynomial.C (R.coeff a) * Polynomial.X ^ (R.natDegree - a)).coeff R.natDegree =
      R.eval 0 := by
    simp_rw [← Polynomial.lcoeff_apply]
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single 0]
    · simp [Polynomial.coeff_zero_eq_eval_zero]
    · intro a ha ha0
      have haK : a ≤ R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : R.natDegree ≠ R.natDegree - a := by omega
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  exact hR0 (hcoeff.symm.trans (by rw [hsum0, Polynomial.coeff_zero]))

private theorem eq_zero_of_aeval_inv_X_cech {Q : k[X]}
    (hQ0 : Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ Q = 0) : Q = 0 := by
  have hrev := mul_aeval_inv_X_eq_rev Q
  rw [hQ0, mul_zero] at hrev
  have hsum0 : (∑ a ∈ Finset.range (Q.natDegree + 1),
      Polynomial.C (Q.coeff a) * Polynomial.X ^ (Q.natDegree - a)) = 0 :=
    IsFractionRing.injective k[X] (RatFunc k) (hrev.symm.trans (map_zero _).symm)
  have hlc : Q.coeff Q.natDegree = 0 := by
    have hc0 := congrArg (fun p ↦ Polynomial.eval 0 p) hsum0
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single Q.natDegree] at hc0
    · simpa [Polynomial.coe_evalRingHom] using hc0
    · intro a ha han
      have haK : a ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        zero_pow (by omega : Q.natDegree - a ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  exact Polynomial.leadingCoeff_eq_zero.mp hlc

/-- Regularity at infinity for `qFromV`: if every `v l` has the form `Q_l(X⁻¹) / R_l(X⁻¹)` with
`R_l(0) ≠ 0`, then `qFromV X v j = X^(r + 2) * (Q(X⁻¹) / R(X⁻¹))` with `R(0) ≠ 0`. -/
private theorem qFromV_regular_at_inf {v : Fin (r - 1) → RatFunc k}
    (hv : ∀ l : Fin (r - 1), ∃ Q R : k[X], R.eval 0 ≠ 0 ∧
      v l = Polynomial.aeval ((algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹) Q /
        Polynomial.aeval ((algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹) R)
    (j : Fin (r - 1)) :
    ∃ Q R : k[X], R.eval 0 ≠ 0 ∧
      qFromV (algebraMap k[X] (RatFunc k) Polynomial.X) v j =
        algebraMap k[X] (RatFunc k) (Polynomial.X ^ (r + 2)) *
          (Polynomial.aeval ((algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹) Q /
            Polynomial.aeval ((algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹) R) := by
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  have hne_aeval : ∀ R : k[X], R.eval 0 ≠ 0 → Polynomial.aeval t⁻¹ R ≠ 0 :=
    fun _ hR0 ↦ aeval_inv_X_ne_zero_of_eval_zero hR0
  have hpad : ∀ m : ℕ, ∃ Q R : k[X], R.eval 0 ≠ 0 ∧
      (if h : 2 ≤ m ∧ m ≤ r then v ⟨m - 2, by omega⟩ else 0) =
        Polynomial.aeval t⁻¹ Q / Polynomial.aeval t⁻¹ R := fun m ↦ by
    split_ifs with h
    · exact hv ⟨m - 2, by omega⟩
    · exact ⟨0, 1, by simp, by simp⟩
  obtain ⟨Q0, R0, hR0, he0⟩ := hpad (j.val + 2)
  obtain ⟨Q1, R1, hR1, he1⟩ := hpad (j.val + 1)
  obtain ⟨Q2, R2, hR2, he2⟩ := hpad j.val
  refine ⟨Q0 * R1 * R2 - Polynomial.C 2 * Polynomial.X * Q1 * R0 * R2 +
      Polynomial.X ^ 2 * Q2 * R0 * R1, R0 * R1 * R2, by simp [hR0, hR1, hR2], ?_⟩
  have hqV : qFromV t v j = t ^ (r + 2) *
      ((if h : 2 ≤ j.val + 2 ∧ j.val + 2 ≤ r then v ⟨j.val + 2 - 2, by omega⟩ else 0) -
        2 * t⁻¹ * (if h : 2 ≤ j.val + 1 ∧ j.val + 1 ≤ r then
          v ⟨j.val + 1 - 2, by omega⟩ else 0) +
        t⁻¹ ^ 2 * (if h : 2 ≤ j.val ∧ j.val ≤ r then v ⟨j.val - 2, by omega⟩ else 0)) := by
    change (if h : 2 ≤ j.val + 2 ∧ j.val + 2 ≤ r then
          t ^ (r + 2) * v ⟨j.val + 2 - 2, by omega⟩ else 0) -
        2 * t⁻¹ * (if h : 2 ≤ j.val + 1 ∧ j.val + 1 ≤ r then
          t ^ (r + 2) * v ⟨j.val + 1 - 2, by omega⟩ else 0) +
        t⁻¹ ^ 2 * (if h : 2 ≤ j.val ∧ j.val ≤ r then
          t ^ (r + 2) * v ⟨j.val - 2, by omega⟩ else 0) = _
    split_ifs <;> ring
  rw [hqV, he0, he1, he2, map_pow]
  change t ^ (r + 2) * _ = t ^ (r + 2) * _
  congr 1
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
  have ht0 : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have h0 : Polynomial.aeval t⁻¹ R0 ≠ 0 := hne_aeval R0 hR0
  have h1 : Polynomial.aeval t⁻¹ R1 ≠ 0 := hne_aeval R1 hR1
  have h2 : Polynomial.aeval t⁻¹ R2 ≠ 0 := hne_aeval R2 hR2
  dsimp only [t] at ht0 h0 h1 h2 ⊢
  field_simp [ht0, h0, h1, h2]

/-- If a normal section `ξ'` on `U₀₁` realizing `q'` has zero node value at every node `(i, m)`,
then `q' α j ∈ compO01 C α (r + 2)` for all `α` and `j`. -/
private theorem q_mem_compO01_of_zero_nodeValues [IsAlgClosed k] (hr : 2 ≤ r)
    (C : RationalComb k r s)
    (ξ' :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k)))
          (combIdeal1 C)
        →ₗ[Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k)]
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k)))
            (combIdeal1 C)))
    {q' : Fin (s + 1) → Fin (r - 1) → RatFunc k}
    (hξ' : RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C)
      (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) q' ξ')
    (hzero : ∀ (i : Fin s) (m : Fin (r + 2)),
      evalAtNodePt0 hr C i m
        (transportNormal (nodeGlueEquiv hr C i m).symm.toRingEquiv
          (by
            rw [← map_combIdeal0_nodeGlueEquiv hr C i m, Ideal.map_map]
            have hid : (nodeGlueEquiv hr C i m).symm.toRingHom.comp
                (nodeGlueEquiv hr C i m).toRingHom = RingHom.id _ :=
              RingHom.ext (nodeGlueEquiv hr C i m).symm_apply_apply
            rw [hid, Ideal.map_id])
          (restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) ξ')
          ⟨algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m * nodeB0 hr C i m),
            nodeA0_mul_nodeB0_mem_I_S hr C i m⟩) = 0)
    (α : Fin (s + 1)) (j : Fin (r - 1)) :
    q' α j ∈ compO01 C α (r + 2) := by
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  -- Step 1: Regularity at every finite `z : k` with `(compF C α * compG C α).eval z ≠ 0`.
  have hreg_fin : ∀ z : k, (compF C α * compG C α).eval z ≠ 0 →
      ∃ A B : k[X], B.eval z ≠ 0 ∧
        q' α j = algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B := by
    intro z hFGz
    rw [Polynomial.eval_mul] at hFGz
    have hFz : (compF C α).eval z ≠ 0 := left_ne_zero_of_mul hFGz
    have hGz : (compG C α).eval z ≠ 0 := right_ne_zero_of_mul hFGz
    have hXr : (C.comp α).mulVec (veroneseHom r 1 z) (Fin.last r) ≠ 0 := by
      have := compPoly_eval C α (Fin.last r) z
      rw [← compG_def] at this; exact this ▸ hGz
    by_cases hnode : ∃ (i : Fin s) (m : Fin (r + 2)),
        compPt C α (Fin.last r) 1 z = compPt C 0 (Fin.last r) 1 (C.spinePt i m)
    · -- Node case: transport to `sNode0 hr C i m` and use `nodeNormal0_u_regular_of_eval_zero`.
      obtain ⟨i, m, hpt⟩ := hnode
      let e := nodeGlueEquiv hr C i m
      have hmap_symm : Ideal.map e.symm.toRingHom
          (Ideal.map (algebraMap P (Localization.Away (sNode1 hr C i m))) (combIdeal1 C)) =
          Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C) := by
        rw [← map_combIdeal0_nodeGlueEquiv hr C i m, Ideal.map_map]
        have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
          RingHom.ext e.symm_apply_apply
        rw [hid, Ideal.map_id]
      let φ₀ := transportNormal e.symm.toRingEquiv hmap_symm
        (restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) ξ')
      have htrans_back : transportNormal e.toRingEquiv (map_combIdeal0_nodeGlueEquiv hr C i m) φ₀ =
          restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) ξ' := by
        apply normalAway_ext
        intro x
        have hxs0 : e.symm (algebraMap P _ x.1) ∈
            Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C) := by
          rw [← hmap_symm]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ x.2)
        have harg : (⟨algebraMap P _ x.1, Ideal.mem_map_of_mem _ x.2⟩ :
            Ideal.map (algebraMap P (Localization.Away (sNode1 hr C i m))) (combIdeal1 C)) =
            ⟨e.toRingEquiv (e.symm (algebraMap P _ x.1)), by
              change e (e.symm _) ∈ _
              rw [AlgEquiv.apply_symm_apply]; exact Ideal.mem_map_of_mem _ x.2⟩ :=
          Subtype.ext (AlgEquiv.apply_symm_apply e _).symm
        conv_lhs => rw [harg]
        rw [transportNormal_apply e.toRingEquiv (map_combIdeal0_nodeGlueEquiv hr C i m) φ₀
          ⟨_, hxs0⟩]
        have harg2 : (⟨e.symm (algebraMap P _ x.1), hxs0⟩ :
            Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C)) =
            ⟨e.symm.toRingEquiv (algebraMap P _ x.1), hxs0⟩ := rfl
        rw [harg2]
        dsimp only [φ₀]
        rw [transportNormal_apply e.symm.toRingEquiv hmap_symm _
          ⟨algebraMap P _ x.1, Ideal.mem_map_of_mem _ x.2⟩]
        obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
          (restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) ξ'
            ⟨algebraMap P _ x.1, Ideal.mem_map_of_mem _ x.2⟩)
        rw [← hw, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
        change Ideal.Quotient.mk _ (e (e.symm w)) = _
        rw [AlgEquiv.apply_symm_apply]
      obtain ⟨h0, h1, hsq⟩ := nodeGlueEquiv_compat hr C i m
      have hφ₀_real : RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
          (sNode0 hr C i m) q' φ₀ :=
        (realizesQ_iff_transport_of_chartGlue hr C (sNode0 hr C i m) (sNode1 hr C i m) e
          h0 h1 hsq (map_combIdeal0_nodeGlueEquiv hr C i m) q' φ₀).mpr
          (htrans_back ▸ realizesQ_restrictNormalOfDvd hr C (Fin.last r) (compG_ne_zero C)
            (combIdeal1 C) (combIdeal1_eq_iInf C) (chart1Zero_dvd_sNode1 hr C i m) hξ')
      obtain ⟨hreg_sp, hreg_th⟩ := nodeNormal0_u_regular_of_eval_zero hr C i m φ₀ (hzero i m)
      obtain ⟨heval_sp, heval_th⟩ := realizesQ_nodeNormal0_eval_eq hr C i m hφ₀_real
      have hvec : (C.comp α).mulVec (veroneseHom r 1 z) =
          ((C.comp α).mulVec (veroneseHom r 1 z) (Fin.last r) /
            (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) (Fin.last r)) •
            (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) := by
        ext l
        have h1 := eval_homCoord_affineVeronesePt (C.comp α) (Fin.last r) 1 z hXr l
        have h2 := eval_homCoord_affineVeronesePt (C.comp 0) (Fin.last r) 1 (C.spinePt i m)
          (C.node_Xr_ne_zero i m) l
        change MvPolynomial.eval (compPt C α (Fin.last r) 1 z) _ = _ at h1
        change MvPolynomial.eval (compPt C 0 (Fin.last r) 1 (C.spinePt i m)) _ = _ at h2
        rw [hpt] at h1
        have h3 := h1.symm.trans h2
        simp only [Pi.smul_apply, smul_eq_mul]
        have hb := C.node_Xr_ne_zero i m
        field_simp [hXr, hb] at h3 ⊢
        exact h3
      have hsc : (C.comp α).mulVec (veroneseHom r 1 z) (Fin.last r) /
          (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) (Fin.last r) ≠ 0 :=
        div_ne_zero hXr (C.node_Xr_ne_zero i m)
      refine Fin.cases ?_ (fun i' ↦ ?_) α hvec hsc
      · intro hvec hsc
        have hz_eq : z = C.spinePt i m := by
          have h := congrArg ((C.comp 0)⁻¹.mulVec) hvec
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.comp_det_ne_zero 0)),
            Matrix.one_mulVec, Matrix.one_mulVec] at h
          have h0 := congrFun h 0
          have h1 := congrFun h ⟨1, by omega⟩
          simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, Fin.val_zero, Nat.sub_zero,
            pow_zero, mul_one, one_pow, pow_one] at h0 h1
          rw [← h0, one_mul, one_mul, one_mul] at h1; exact h1
        subst hz_eq
        have hb_ne : ev0S hr C i m (algebraMap P _ (nodeB0 hr C i m)) ≠ 0 := by
          rw [ev0S_nodeB0_eq]
          refine mul_ne_zero (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)) ?_
          intro hz
          have := evNodePt0_eq_of_ev0S_eq hr C i m (hz.trans (map_zero _).symm)
          rw [map_zero] at this; exact evNodePt0_nodeWb_ne_zero hr C i m this
        rw [← qFromU_uFromQ t (q' 0)]
        refine qFromU_regular_at (fun l ↦ ?_) j
        obtain ⟨A, B, hB, hAB⟩ := hreg_sp l
        rw [heval_sp l, inv_mul_cancel_left₀ hb_ne] at hAB
        exact ⟨A, B, hB, hAB⟩
      · intro hvec hsc
        obtain ⟨_, _, m', hsp_eq, hth_eq⟩ := C.exact_spine_tooth i' 1 (C.spinePt i m) 1 z
          (Or.inl one_ne_zero) (Or.inl one_ne_zero) _ hsc hvec
        simp only [div_one] at hsp_eq hth_eq
        have hp_eq : (i, m) = (i', m') := C.spinePt_injective hsp_eq
        cases (Prod.mk.inj hp_eq).1
        cases (Prod.mk.inj hp_eq).2
        rw [hth_eq]
        have ha_ne : ev1S hr C i m (algebraMap P _ (nodeA0 hr C i m)) ≠ 0 := by
          rw [ev1S_nodeA0_eq]
          refine mul_ne_zero (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)) ?_
          intro hz
          have := evNodePt0_eq_of_ev1S_eq hr C i m (hz.trans (map_zero _).symm)
          rw [map_zero] at this; exact evNodePt0_nodeWa_ne_zero hr C i m this
        rw [← qFromU_uFromQ t (q' i.succ)]
        refine qFromU_regular_at (fun l ↦ ?_) j
        obtain ⟨A, B, hB, hAB⟩ := hreg_th l
        rw [heval_th l, inv_mul_cancel_left₀ ha_ne] at hAB
        exact ⟨A, B, hB, hAB⟩
    · -- Non-node smooth case on `U₁`.
      have hnotnode : ∀ (i : Fin s) (m : Fin (r + 2)),
          compPt C α (Fin.last r) 1 z ≠ compPt C 0 (Fin.last r) 1 (C.spinePt i m) :=
        fun i m h ↦ hnode ⟨i, m, h⟩
      obtain ⟨g, hg⟩ := exists_smoothOpenElem_ne_zero_of_not_node hr1 C α (Fin.last r) false 1 z
        (Or.inl one_ne_zero) (by simp) hXr hnotnode
      let f := smoothOpenElem C (Fin.last r) (α, false, g)
      let f' := yZero * f
      have hy0_eval : MvPolynomial.eval (compPt C α (Fin.last r) 1 z) yZero ≠ 0 := by
        have h1 := eval_homCoord_affineVeronesePt (C.comp α) (Fin.last r) 1 z hXr 0
        have hhom : homCoord r (Fin.last r) 0 = yZero := by
          have h0eq : (Fin.last r).succAbove ⟨0, hr1⟩ = 0 := by ext; simp [Fin.succAbove]; omega
          rw [← h0eq]; exact homCoord_succAbove r (Fin.last r) ⟨0, hr1⟩
        rw [hhom] at h1
        change MvPolynomial.eval (compPt C α (Fin.last r) 1 z) yZero = _ at h1
        rw [h1]
        have hX0 : (C.comp α).mulVec (veroneseHom r 1 z) 0 ≠ 0 := by
          have := compPoly_eval C α 0 z
          rw [← compF_def] at this; exact this ▸ hFz
        exact div_ne_zero hX0 hXr
      have hf'_eval : MvPolynomial.eval (compPt C α (Fin.last r) 1 z) f' ≠ 0 := by
        dsimp only [f']; rw [map_mul]; exact mul_ne_zero hy0_eval hg
      have hf'_ev : evChartComp C α (Fin.last r) f' ≠ 0 := by
        intro h0
        have hmem := evChartComp_ker_le_mvMaxIdeal C α (Fin.last r) z
          (by simpa [compG_def] using hGz) h0
        exact hf'_eval ((mem_mvMaxIdeal_iff _ _).mp hmem)
      have hdvd_f : compLin C α (Fin.last r) 0 ∣ f :=
        smoothOpenElem_lin_dvd C (Fin.last r) (α, false, g)
      have hdvdL : compLin C α (Fin.last r) 0 ∣ f' := hdvd_f.trans (dvd_mul_left f yZero)
      have hgen_mem : ∀ l : Fin (r - 1),
          locAwayLiftOfDvd hdvdL (compLocalGen0 hr C α (Fin.last r) l) ∈
            Ideal.map (algebraMap P (Localization.Away f')) (combIdeal1 C) := fun l ↦ by
        have hI1 : combIdeal1 C =
            ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β (Fin.last r)).toRingHom :=
          combIdeal1_eq_iInf C
        rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_left f yZero), hI1,
          map_combIdeal_smoothOpenElem hr C (Fin.last r) (compG_ne_zero C) (α, false, g)]
        have hlift : locAwayLiftOfDvd hdvdL (compLocalGen0 hr C α (Fin.last r) l) =
            locAwayLiftOfDvd (dvd_mul_left f yZero)
              (smoothOpenGen hr C (Fin.last r) (α, false, g) l) := by
          change _ = locAwayLiftOfDvd (dvd_mul_left f yZero)
            (locAwayLiftOfDvd hdvd_f (compLocalGen0 hr C α (Fin.last r) l))
          have hring : (locAwayLiftOfDvd (dvd_mul_left f yZero)).comp (locAwayLiftOfDvd hdvd_f) =
              locAwayLiftOfDvd hdvdL := by
            apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α (Fin.last r) 0))
            refine RingHom.ext fun p ↦ ?_
            simp only [RingHom.comp_apply]
            rw [locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap,
              locAwayLiftOfDvd_algebraMap]
          exact (RingHom.congr_fun hring (compLocalGen0 hr C α (Fin.last r) l)).symm
        rw [hlift]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
      let ξ_f := restrictNormalOfDvd (combIdeal1 C) (dvd_mul_right yZero f) ξ'
      have hreal_f : RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
          (combIdeal1_eq_iInf C) f' q' ξ_f :=
        realizesQ_restrictNormalOfDvd hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
          (combIdeal1_eq_iInf C) (dvd_mul_right yZero f) hξ'
      obtain ⟨d, hd_ne, hd_mem, h_eq⟩ := hreal_f α hf'_ev
      have hu_eq : ∀ l : Fin (r - 1),
          evLocCompQuot C α (Fin.last r) (combIdeal1 C) (combIdeal1_le_ker C α) f' hf'_ev
            (ξ_f ⟨locAwayLiftOfDvd hdvdL (compLocalGen0 hr C α (Fin.last r) l), hgen_mem l⟩) =
            uFromQ t (q' α) l := fun l ↦ by
        let f'' := f' * compLin C α (Fin.last r) 0
        have hf'' : evChartComp C α (Fin.last r) f'' ≠ 0 :=
          evChartComp_mul_compLin0_ne_zero C α (Fin.last r) (compG_ne_zero C α) hf'_ev
        have hlift : locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) f')
              (compLocalGen0 hr C α (Fin.last r) l) =
            locAwayLiftOfDvd (dvd_mul_right f' (compLin C α (Fin.last r) 0))
              (locAwayLiftOfDvd hdvdL (compLocalGen0 hr C α (Fin.last r) l)) := by
          have hring : (locAwayLiftOfDvd (dvd_mul_right f' (compLin C α (Fin.last r) 0))).comp
              (locAwayLiftOfDvd hdvdL) =
              locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) f') := by
            apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α (Fin.last r) 0))
            refine RingHom.ext fun p ↦ ?_
            simp only [RingHom.comp_apply]
            rw [locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap,
              locAwayLiftOfDvd_algebraMap]
          exact (RingHom.congr_fun hring (compLocalGen0 hr C α (Fin.last r) l)).symm
        have hsub : (⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) f')
              (compLocalGen0 hr C α (Fin.last r) l), hd_mem l⟩ :
            Ideal.map (algebraMap P (Localization.Away f'')) (combIdeal1 C)) =
            d • ⟨locAwayLiftOfDvd (dvd_mul_right f' (compLin C α (Fin.last r) 0))
              (locAwayLiftOfDvd hdvdL (compLocalGen0 hr C α (Fin.last r) l)), by
                rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_right f' _)]
                exact Ideal.mem_map_of_mem _ (hgen_mem l)⟩ :=
          Subtype.ext (by rw [Submodule.coe_smul, smul_eq_mul]; dsimp only; rw [hlift])
        have hl := h_eq l
        rw [hsub, LinearMap.map_smul, evLocCompQuot_smul,
          evLocCompQuot_restrictNormalOfDvd C α (Fin.last r) (combIdeal1 C)
            (combIdeal1_le_ker C α) (dvd_mul_right f' _) hf'' ξ_f
            ⟨locAwayLiftOfDvd hdvdL (compLocalGen0 hr C α (Fin.last r) l), hgen_mem l⟩ _] at hl
        exact mul_left_cancel₀ hd_ne hl
      rw [← qFromU_uFromQ t (q' α)]
      refine qFromU_regular_at (fun l ↦ ?_) j
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
        (ξ_f ⟨locAwayLiftOfDvd hdvdL (compLocalGen0 hr C α (Fin.last r) l), hgen_mem l⟩)
      obtain ⟨A, B, hBz, hAB⟩ := exists_rat_eval_of_evLocComp1 C α f' hf'_ev z hGz hf'_eval w
      refine ⟨A, B, hBz, ?_⟩
      rw [← hu_eq l, ← hw, evLocCompQuot_mk, hAB]
  -- Step 2: Obtain `P₀ / (F * G)^N` via `mem_locAway_of_forall_regular`.
  have hFG0 : compF C α * compG C α ≠ 0 := mul_ne_zero (compF_ne_zero C α) (compG_ne_zero C α)
  obtain ⟨P₀, N, hP₀⟩ := mem_locAway_of_forall_regular hFG0 hreg_fin
  rw [map_mul, mul_pow] at hP₀
  -- Step 3: Degree bound at infinity via `exists_rat_eval_inf_of_evLocComp1`.
  have hnotnode_inf : ∀ (i : Fin s) (m : Fin (r + 2)),
      compPt C α (Fin.last r) 0 1 ≠ compPt C 0 (Fin.last r) 1 (C.spinePt i m) := by
    intro i m heq
    have hvec : (C.comp α).mulVec (veroneseHom r 0 1) =
        ((C.comp α).mulVec (veroneseHom r 0 1) (Fin.last r) /
          (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) (Fin.last r)) •
          (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) := by
      ext l
      have h1 := eval_homCoord_affineVeronesePt (C.comp α) (Fin.last r) 0 1
        (C.inf_Xr_ne_zero α) l
      have h2 := eval_homCoord_affineVeronesePt (C.comp 0) (Fin.last r) 1 (C.spinePt i m)
        (C.node_Xr_ne_zero i m) l
      change MvPolynomial.eval (compPt C α (Fin.last r) 0 1) _ = _ at h1
      change MvPolynomial.eval (compPt C 0 (Fin.last r) 1 (C.spinePt i m)) _ = _ at h2
      rw [heq] at h1
      have h3 := h1.symm.trans h2
      simp only [Pi.smul_apply, smul_eq_mul]
      have ha := C.inf_Xr_ne_zero α
      have hb := C.node_Xr_ne_zero i m
      field_simp [ha, hb] at h3 ⊢
      exact h3
    have hsc : (C.comp α).mulVec (veroneseHom r 0 1) (Fin.last r) /
        (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) (Fin.last r) ≠ 0 :=
      div_ne_zero (C.inf_Xr_ne_zero α) (C.node_Xr_ne_zero i m)
    refine Fin.cases ?_ (fun i' ↦ ?_) α hvec hsc
    · intro hvec hsc
      have h := congrArg ((C.comp 0)⁻¹.mulVec) hvec
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.comp_det_ne_zero 0)),
        Matrix.one_mulVec, Matrix.one_mulVec] at h
      have h0 := congrFun h 0
      simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, Fin.val_zero, Nat.sub_zero,
        pow_zero, mul_one, one_pow, zero_pow (by omega : r ≠ 0)] at h0
      exact hsc h0.symm
    · intro hvec hsc
      obtain ⟨_, hu1, _, _, _⟩ := C.exact_spine_tooth i' 1 (C.spinePt i m) 0 1
        (Or.inl one_ne_zero) (Or.inr one_ne_zero) _ hsc hvec
      exact hu1 rfl
  obtain ⟨g, hg⟩ := exists_smoothOpenElem_ne_zero_of_not_node hr1 C α (Fin.last r) true 0 1
    (Or.inr one_ne_zero) (by simp) (C.inf_Xr_ne_zero α) hnotnode_inf
  let f := smoothOpenElem C (Fin.last r) (α, true, g)
  let f' := yZero * f
  have hy0_inf : MvPolynomial.eval (compPt C α (Fin.last r) 0 1) yZero ≠ 0 := by
    have h1 := eval_homCoord_affineVeronesePt (C.comp α) (Fin.last r) 0 1 (C.inf_Xr_ne_zero α) 0
    have hhom : homCoord r (Fin.last r) 0 = yZero := by
      have h0eq : (Fin.last r).succAbove ⟨0, hr1⟩ = 0 := by ext; simp [Fin.succAbove]; omega
      rw [← h0eq]; exact homCoord_succAbove r (Fin.last r) ⟨0, hr1⟩
    rw [hhom] at h1
    change MvPolynomial.eval (compPt C α (Fin.last r) 0 1) yZero = _ at h1
    rw [h1]
    exact div_ne_zero (C.inf_X0_ne_zero α) (C.inf_Xr_ne_zero α)
  have hf'_inf : MvPolynomial.eval (compPt C α (Fin.last r) 0 1) f' ≠ 0 := by
    dsimp only [f']; rw [map_mul]; exact mul_ne_zero hy0_inf hg
  have hf'_ev : evChartComp C α (Fin.last r) f' ≠ 0 := by
    intro h0
    obtain ⟨Q, R, hR0, hrev, hval⟩ := exists_rev_of_evU1Comp C α f'
    rw [h0] at hrev
    have hRne : Polynomial.aeval t⁻¹ R ≠ 0 := aeval_inv_X_ne_zero_of_eval_zero hR0
    have hQ0 : Polynomial.aeval t⁻¹ Q = 0 := (div_eq_zero_iff.mp hrev.symm).resolve_right hRne
    have hQ_zero : Q = 0 := eq_zero_of_aeval_inv_X_cech hQ0
    rw [hQ_zero, Polynomial.eval_zero, zero_div] at hval
    exact hf'_inf hval.symm
  have hdvd_fr : compLin C α (Fin.last r) (Fin.last r) ∣ f :=
    smoothOpenElem_lin_dvd C (Fin.last r) (α, true, g)
  have hdvd_r : compLin C α (Fin.last r) (Fin.last r) ∣ f' :=
    hdvd_fr.trans (dvd_mul_left f yZero)
  let f'' := f' * compLin C α (Fin.last r) 0
  have hf'' : evChartComp C α (Fin.last r) f'' ≠ 0 :=
    evChartComp_mul_compLin0_ne_zero C α (Fin.last r) (compG_ne_zero C α) hf'_ev
  have hI1 : combIdeal1 C =
      ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β (Fin.last r)).toRingHom :=
    combIdeal1_eq_iInf C
  have hgen_r_mem : ∀ l : Fin (r - 1),
      locAwayLiftOfDvd hdvd_r (compLocalGenLast hr C α (Fin.last r) l) ∈
        Ideal.map (algebraMap P (Localization.Away f')) (combIdeal1 C) := fun l ↦ by
    rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_left f yZero), hI1,
      map_combIdeal_smoothOpenElem hr C (Fin.last r) (compG_ne_zero C) (α, true, g)]
    have hlift : locAwayLiftOfDvd hdvd_r (compLocalGenLast hr C α (Fin.last r) l) =
        locAwayLiftOfDvd (dvd_mul_left f yZero)
          (smoothOpenGen hr C (Fin.last r) (α, true, g) l) := by
      change _ = locAwayLiftOfDvd (dvd_mul_left f yZero)
        (locAwayLiftOfDvd hdvd_fr (compLocalGenLast hr C α (Fin.last r) l))
      have hring : (locAwayLiftOfDvd (dvd_mul_left f yZero)).comp (locAwayLiftOfDvd hdvd_fr) =
          locAwayLiftOfDvd hdvd_r := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α (Fin.last r) (Fin.last r)))
        refine RingHom.ext fun p ↦ ?_
        simp only [RingHom.comp_apply]
        rw [locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap]
      exact (RingHom.congr_fun hring (compLocalGenLast hr C α (Fin.last r) l)).symm
    rw [hlift]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  let ξ_f := restrictNormalOfDvd (combIdeal1 C) (dvd_mul_right yZero f) ξ'
  let ξ_f'' := restrictNormalOfDvd (combIdeal1 C)
    (dvd_mul_right f' (compLin C α (Fin.last r) 0)) ξ_f
  let T := Localization.Away f''
  let I_T := Ideal.map (algebraMap P T) (combIdeal1 C)
  have hdvd_0' : compLin C α (Fin.last r) 0 ∣ f'' := dvd_mul_left _ f'
  have hdvd_r' : compLin C α (Fin.last r) (Fin.last r) ∣ f'' :=
    hdvd_r.trans (dvd_mul_right f' _)
  let π0 : Localization.Away (compLin C α (Fin.last r) 0) →ₐ[k] T :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (compLin C α (Fin.last r) 0))
      (f := IsScalarTower.toAlgHom k P T) (compLin C α (Fin.last r) 0)
      (isUnit_of_dvd_unit (map_dvd (algebraMap P T) hdvd_0')
        (IsLocalization.Away.algebraMap_isUnit f''))
  let πr : Localization.Away (compLin C α (Fin.last r) (Fin.last r)) →ₐ[k] T :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (compLin C α (Fin.last r) (Fin.last r)))
      (f := IsScalarTower.toAlgHom k P T) (compLin C α (Fin.last r) (Fin.last r))
      (isUnit_of_dvd_unit (map_dvd (algebraMap P T) hdvd_r')
        (IsLocalization.Away.algebraMap_isUnit f''))
  have hπ0_eq : π0.toRingHom = locAwayLiftOfDvd hdvd_0' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α (Fin.last r) 0))
    refine RingHom.ext fun p ↦ ?_
    change π0 (algebraMap P _ p) = locAwayLiftOfDvd hdvd_0' (algebraMap P _ p)
    rw [locAwayLiftOfDvd_algebraMap]
    exact (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq ..)
  have hπr_eq : πr.toRingHom = locAwayLiftOfDvd hdvd_r' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α (Fin.last r) (Fin.last r)))
    refine RingHom.ext fun p ↦ ?_
    change πr (algebraMap P _ p) = locAwayLiftOfDvd hdvd_r' (algebraMap P _ p)
    rw [locAwayLiftOfDvd_algebraMap]
    exact (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq ..)
  have hI_T_eq : I_T =
      Ideal.map (algebraMap P T) (RingHom.ker (evChartComp C α (Fin.last r)).toRingHom) := by
    have h1 : Ideal.map (algebraMap P (Localization.Away f)) (combIdeal1 C) =
        Ideal.map (algebraMap P (Localization.Away f))
          (RingHom.ker (evChartComp C α (Fin.last r)).toRingHom) := by
      rw [hI1, map_iInf_localization_away]
      have htop : ∀ β : Fin (s + 1), β ≠ α →
          Ideal.map (algebraMap P (Localization.Away f))
            (RingHom.ker (evChartComp C β (Fin.last r)).toRingHom) = ⊤ := fun β hβ ↦
        smoothOpenElem_other_compIdeal_eq_top C (Fin.last r) (α, true, g) hβ (compG_ne_zero C β)
      exact le_antisymm (iInf_le _ α) (le_iInf fun β ↦ by
        by_cases hβ : β = α
        · subst hβ; exact le_rfl
        · rw [htop β hβ]; exact le_top)
    have hdvd_ff : f ∣ f'' := (dvd_mul_left f yZero).trans (dvd_mul_right f' _)
    dsimp only [I_T]
    rw [← map_ideal_locAwayLiftOfDvd hdvd_ff (combIdeal1 C),
      ← map_ideal_locAwayLiftOfDvd hdvd_ff (RingHom.ker (evChartComp C α (Fin.last r)).toRingHom),
      h1]
  have hI0 : ∀ l : Fin (r - 1), π0 (compLocalGen0 hr C α (Fin.last r) l) ∈ I_T := fun l ↦ by
    rw [hI_T_eq]
    have h1 : π0 (compLocalGen0 hr C α (Fin.last r) l) ∈
        Ideal.map π0.toRingHom
          (Ideal.map (algebraMap P _) (RingHom.ker (evChartComp C α (Fin.last r)).toRingHom)) := by
      rw [← span_compLocalGen0 hr C α (Fin.last r) (compG_ne_zero C α)]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
    rwa [hπ0_eq, map_ideal_locAwayLiftOfDvd hdvd_0'] at h1
  have hIr : ∀ l : Fin (r - 1), πr (compLocalGenLast hr C α (Fin.last r) l) ∈ I_T := fun l ↦ by
    rw [hI_T_eq]
    have h1 : πr (compLocalGenLast hr C α (Fin.last r) l) ∈
        Ideal.map πr.toRingHom
          (Ideal.map (algebraMap P _) (RingHom.ker (evChartComp C α (Fin.last r)).toRingHom)) := by
      rw [← span_compLocalGenLast hr C α (Fin.last r) (compG_ne_zero C α)]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
    rwa [hπr_eq, map_ideal_locAwayLiftOfDvd hdvd_r'] at h1
  let ψ : I_T →+ RatFunc k :=
    (evLocCompQuot C α (Fin.last r) (combIdeal1 C) (combIdeal1_le_ker C α) f''
      hf'').toAddMonoidHom.comp
      ξ_f''.toAddMonoidHom
  have hψ_smul : ∀ (c : T) (x : I_T), ψ (c • x) = evLocComp C α (Fin.last r) f'' hf'' c * ψ x :=
    fun c x ↦ by
      change evLocCompQuot C α (Fin.last r) (combIdeal1 C) (combIdeal1_le_ker C α) f'' hf''
          (ξ_f'' (c • x)) = _
      rw [LinearMap.map_smul, evLocCompQuot_smul]; rfl
  have htrans := qFromV_eq_qFromU_of_linearMap hr C α (Fin.last r) (compG_ne_zero C α) T π0 πr
    (fun p ↦ by
      change π0.toRingHom (algebraMap P _ p) = πr.toRingHom (algebraMap P _ p)
      rw [hπ0_eq, hπr_eq, locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap])
    (evLocComp C α (Fin.last r) f'' hf'')
    (fun p ↦ by
      change evLocComp C α (Fin.last r) f'' hf'' (π0.toRingHom (algebraMap P _ p)) = _
      rw [hπ0_eq, locAwayLiftOfDvd_algebraMap, evLocComp_algebraMap])
    I_T hI0 hIr
    (fun x hx ↦ by
      have hle : I_T ≤ RingHom.ker (evLocComp C α (Fin.last r) f'' hf'').toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro p hp
        change evLocComp C α (Fin.last r) f'' hf'' (algebraMap P T p) = 0
        rw [evLocComp_algebraMap]
        exact combIdeal1_le_ker C α hp
      exact hle hx)
    ψ hψ_smul
  have hreal_f : RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) f' q' ξ_f :=
    realizesQ_restrictNormalOfDvd hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) (dvd_mul_right yZero f) hξ'
  obtain ⟨d, hd_ne, hd_mem, h_eq⟩ := hreal_f α hf'_ev
  have hψ_u : ∀ l : Fin (r - 1), ψ ⟨π0 (compLocalGen0 hr C α (Fin.last r) l), hI0 l⟩ =
      uFromQ t (q' α) l := fun l ↦ by
    have hsub : (⟨d * locAwayLiftOfDvd hdvd_0' (compLocalGen0 hr C α (Fin.last r) l), hd_mem l⟩ :
        I_T) = d • ⟨π0 (compLocalGen0 hr C α (Fin.last r) l), hI0 l⟩ :=
      Subtype.ext (by rw [Submodule.coe_smul, smul_eq_mul]; dsimp only; rw [← hπ0_eq]; rfl)
    have hl := h_eq l
    change ψ ⟨d * locAwayLiftOfDvd hdvd_0' (compLocalGen0 hr C α (Fin.last r) l),
      hd_mem l⟩ = _ at hl
    rw [hsub, hψ_smul] at hl
    exact mul_left_cancel₀ hd_ne hl
  have hq'_eq : q' α =
      qFromV t (fun l ↦ ψ ⟨πr (compLocalGenLast hr C α (Fin.last r) l), hIr l⟩) := by
    rw [htrans]
    have hfun : (fun l ↦ ψ ⟨π0 (compLocalGen0 hr C α (Fin.last r) l), hI0 l⟩) =
        uFromQ t (q' α) := funext hψ_u
    rw [hfun, qFromU_uFromQ]
  have hv_inf : ∀ l : Fin (r - 1), ∃ Q R : k[X], R.eval 0 ≠ 0 ∧
      ψ ⟨πr (compLocalGenLast hr C α (Fin.last r) l), hIr l⟩ =
        Polynomial.aeval t⁻¹ Q / Polynomial.aeval t⁻¹ R := fun l ↦ by
    have hlift_r : πr (compLocalGenLast hr C α (Fin.last r) l) =
        locAwayLiftOfDvd (dvd_mul_right f' (compLin C α (Fin.last r) 0))
          (locAwayLiftOfDvd hdvd_r (compLocalGenLast hr C α (Fin.last r) l)) := by
      change πr.toRingHom _ = _
      rw [hπr_eq]
      have hring : (locAwayLiftOfDvd (dvd_mul_right f' (compLin C α (Fin.last r) 0))).comp
          (locAwayLiftOfDvd hdvd_r) = locAwayLiftOfDvd hdvd_r' := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α (Fin.last r) (Fin.last r)))
        refine RingHom.ext fun p ↦ ?_
        simp only [RingHom.comp_apply]
        rw [locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap]
      exact (RingHom.congr_fun hring (compLocalGenLast hr C α (Fin.last r) l)).symm
    have harg : (⟨πr (compLocalGenLast hr C α (Fin.last r) l), hIr l⟩ : I_T) =
        ⟨locAwayLiftOfDvd (dvd_mul_right f' (compLin C α (Fin.last r) 0))
          (locAwayLiftOfDvd hdvd_r (compLocalGenLast hr C α (Fin.last r) l)), by
            rw [← hlift_r]; exact hIr l⟩ := Subtype.ext hlift_r
    have hval : ψ ⟨πr (compLocalGenLast hr C α (Fin.last r) l), hIr l⟩ =
        evLocCompQuot C α (Fin.last r) (combIdeal1 C) (combIdeal1_le_ker C α) f' hf'_ev
          (ξ_f ⟨locAwayLiftOfDvd hdvd_r (compLocalGenLast hr C α (Fin.last r) l),
            hgen_r_mem l⟩) := by
      rw [harg]
      exact evLocCompQuot_restrictNormalOfDvd C α (Fin.last r) (combIdeal1 C)
        (combIdeal1_le_ker C α) (dvd_mul_right f' _) hf'' ξ_f
        ⟨locAwayLiftOfDvd hdvd_r (compLocalGenLast hr C α (Fin.last r) l), hgen_r_mem l⟩ _
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
      (ξ_f ⟨locAwayLiftOfDvd hdvd_r (compLocalGenLast hr C α (Fin.last r) l), hgen_r_mem l⟩)
    obtain ⟨Q, R, hR0, hQR⟩ := exists_rat_eval_inf_of_evLocComp1 C α f' hf'_ev hf'_inf w
    refine ⟨Q, R, hR0, ?_⟩
    rw [hval, ← hw, evLocCompQuot_mk, hQR]
  obtain ⟨Q, R, hR0, hinf⟩ := qFromV_regular_at_inf hv_inf j
  rw [← congrFun hq'_eq j] at hinf
  have hdeg : P₀.natDegree ≤ r * (N + N) + (r + 2) :=
    natDegree_le_of_regular_at_inf C α (r + 2) N N hR0 (hP₀.symm.trans hinf)
  exact ⟨P₀, N, N, by rw [natDegree_compF, natDegree_compG]; nlinarith, hP₀⟩

/-- **Čech `H¹(C, N_{C/ℙʳ}) = 0`**: every normal section `ξ` on `U₀₁ = Localization.Away yZero`
splits as `transportNormal chartGlueEquiv (ν₀|_{xLast}) - ν₁|_{yZero}`
for global chart normal sections `ν₀` on `U₀` and `ν₁` on `U₁`. -/
theorem exists_cech_normal_split [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s)
    (ξ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k)))
          (combIdeal1 C)
        →ₗ[Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k)]
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k)))
            (combIdeal1 C))) :
    let P := MvPolynomial (Fin r) k
    have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    ∃ (ν₀ : combIdeal0 C →ₗ[P] (P ⧸ combIdeal0 C))
      (ν₁ : combIdeal1 C →ₗ[P] (P ⧸ combIdeal1 C)),
      transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) (MvPolynomial.X (chart0Last hr1)) ν₀) -
        restrictNormalAway (combIdeal1 C) (MvPolynomial.X (chart1Zero hr1)) ν₁ = ξ := by
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  have hmap_symm : ∀ (i : Fin s) (m : Fin (r + 2)),
      Ideal.map (nodeGlueEquiv hr C i m).symm.toRingHom
        (Ideal.map (algebraMap P (Localization.Away (sNode1 hr C i m))) (combIdeal1 C)) =
        Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C) :=
      fun i m ↦ by
    rw [← map_combIdeal0_nodeGlueEquiv hr C i m, Ideal.map_map]
    have hid : (nodeGlueEquiv hr C i m).symm.toRingHom.comp
        (nodeGlueEquiv hr C i m).toRingHom = RingHom.id _ :=
      RingHom.ext (nodeGlueEquiv hr C i m).symm_apply_apply
    rw [hid, Ideal.map_id]
  -- Step 1: Read node values of `ξ` and cancel them with a global `U₀`-section `ν₀_node`.
  let lam : Fin s → Fin (r + 2) → k := fun i m ↦
    evalAtNodePt0 hr C i m
      (transportNormal (nodeGlueEquiv hr C i m).symm.toRingEquiv (hmap_symm i m)
        (restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) ξ)
        ⟨algebraMap P _ (nodeA0 hr C i m * nodeB0 hr C i m),
          nodeA0_mul_nodeB0_mem_I_S hr C i m⟩)
  obtain ⟨ν₀_node, _, _, hν₀_node_val⟩ := exists_global_normal_with_nodeValues hr C lam
  let ξ' := ξ -
    transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
      (restrictNormalAway (combIdeal0 C) xLast ν₀_node)
  have hξ'_zero : ∀ (i : Fin s) (m : Fin (r + 2)),
      evalAtNodePt0 hr C i m
        (transportNormal (nodeGlueEquiv hr C i m).symm.toRingEquiv (hmap_symm i m)
          (restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) ξ')
          ⟨algebraMap P _ (nodeA0 hr C i m * nodeB0 hr C i m),
            nodeA0_mul_nodeB0_mem_I_S hr C i m⟩) = 0 := fun i m ↦ by
    have hsub_res : restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) ξ' =
        restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C i m) ξ -
          transportNormal (nodeGlueEquiv hr C i m).toRingEquiv
            (map_combIdeal0_nodeGlueEquiv hr C i m)
            (restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀_node) := by
      rw [← restrict_transport_chartGlue_eq_nodeGlue hr C i m ν₀_node]
      apply normalAway_ext
      intro x
      rw [LinearMap.sub_apply, restrictNormalOfDvd_algebraMap, restrictNormalOfDvd_algebraMap,
        restrictNormalOfDvd_algebraMap]
      dsimp only [ξ']
      rw [LinearMap.sub_apply, map_sub]
    have hback : transportNormal (nodeGlueEquiv hr C i m).symm.toRingEquiv (hmap_symm i m)
        (transportNormal (nodeGlueEquiv hr C i m).toRingEquiv
          (map_combIdeal0_nodeGlueEquiv hr C i m)
          (restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀_node)) =
        restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀_node := by
      apply normalAway_ext
      intro x
      let e := nodeGlueEquiv hr C i m
      have hxs1 : e (algebraMap P _ x.1) ∈
          Ideal.map (algebraMap P (Localization.Away (sNode1 hr C i m))) (combIdeal1 C) := by
        rw [← map_combIdeal0_nodeGlueEquiv hr C i m]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ x.2)
      have harg : (⟨algebraMap P _ x.1, Ideal.mem_map_of_mem _ x.2⟩ :
          Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C)) =
          ⟨e.symm.toRingEquiv (e (algebraMap P _ x.1)), by
            change e.symm (e _) ∈ _
            rw [AlgEquiv.symm_apply_apply]; exact Ideal.mem_map_of_mem _ x.2⟩ :=
        Subtype.ext (AlgEquiv.symm_apply_apply e _).symm
      conv_lhs => rw [harg]
      rw [transportNormal_apply e.symm.toRingEquiv (hmap_symm i m) _ ⟨_, hxs1⟩]
      have harg2 : (⟨e (algebraMap P _ x.1), hxs1⟩ :
          Ideal.map (algebraMap P (Localization.Away (sNode1 hr C i m))) (combIdeal1 C)) =
          ⟨e.toRingEquiv (algebraMap P _ x.1), hxs1⟩ := rfl
      rw [harg2, transportNormal_apply e.toRingEquiv (map_combIdeal0_nodeGlueEquiv hr C i m) _
        ⟨algebraMap P _ x.1, Ideal.mem_map_of_mem _ x.2⟩]
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
        (restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀_node
          ⟨algebraMap P _ x.1, Ideal.mem_map_of_mem _ x.2⟩)
      rw [← hw, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
      change Ideal.Quotient.mk _ (e.symm (e w)) = _
      rw [AlgEquiv.symm_apply_apply]
    rw [hsub_res, transportNormal_sub, hback, LinearMap.sub_apply, map_sub, hν₀_node_val i m]
    exact sub_self (lam i m)
  -- Step 2: Extract `q'`, verify `q' α j ∈ compO01 C α (r + 2)`, and split `q' = q₀_raw - q₁_raw`.
  obtain ⟨q', hq'_real⟩ := exists_q_of_normal_U01 hr C ξ'
  have hsplit : ∀ (α : Fin (s + 1)) (j : Fin (r - 1)),
      ∃ q0 ∈ compO0 C α (r + 2), ∃ q1 ∈ compO1 C α (r + 2), q' α j = q0 - q1 := fun α j ↦
    exists_compO01_split C α (r + 2)
      (q_mem_compO01_of_zero_nodeValues hr C ξ' hq'_real hξ'_zero α j)
  choose q₀_raw hq₀_raw q₁_raw hq₁_raw hq'_eq using hsplit
  -- Step 3: Lift `uFromQ X (q₀_raw 0)` and `uFromQ X (q₀_raw i.succ)` at every node `(i, m)`.
  have hsp_node : ∀ (i : Fin s) (m : Fin (r + 2)),
      ∃ y_sp : Fin (r - 1) → Localization.Away (sNode0 hr C i m),
        (∀ j : Fin (r - 1), j.val < r - 2 →
          ev0S hr C i m (y_sp j) =
            ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec (uFromQ t (q₀_raw 0)) j) ∧
        ev0S hr C i m (y_sp ⟨r - 2, by omega⟩) =
          ev0S hr C i m (algebraMap P _ (nodeB0 hr C i m)) *
            ((nodeMatSp hr C i m).map (ev0S hr C i m)).mulVec (uFromQ t (q₀_raw 0))
              ⟨r - 2, by omega⟩ ∧
        evNodePt0 hr C i m (y_sp ⟨r - 2, by omega⟩) = 0 := fun i m ↦ by
    have hu_mem : ∀ l : Fin (r - 1),
        uFromQ t (q₀_raw 0) l ∈ Set.range (ev0S hr C i m) := fun l ↦ by
      rw [ev0S_def]
      exact uFromQ_mem_range_evLocComp hr C 0 0 (compF_ne_zero C 0) (sNode0 hr C i m)
        (sNode0_ev0_ne_zero hr C i m) (compLin0_dvd_sNode0 hr C i m) (q₀_raw 0)
        (fun j ↦ compO0_subset_range_evLocComp hr1 C 0 (sNode0 hr C i m)
          (sNode0_ev0_ne_zero hr C i m) (compLin0_dvd_sNode0 hr C i m) (hq₀_raw 0 j)) l
    choose u_reg hu_reg using hu_mem
    obtain ⟨y_sp, hy_lt, hy_last, hy_pt⟩ := exists_node_y_sp_of_pole hr C i m 0 u_reg
    have hu_eq : uFromQ t (q₀_raw 0) = fun l ↦
        algebraMap k (RatFunc k)
          (((nodeInvSp hr C i m).map (evNodePt0 hr C i m)).mulVec
            (fun j ↦ if j.val < r - 2 then 0 else (0 : k) / evNodePt0 hr C i m (nodeWb hr C i m))
            l) / algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i m)) +
          ev0S hr C i m (u_reg l) := by
      ext l
      have hz0 : (fun j : Fin (r - 1) ↦
          if j.val < r - 2 then (0 : k) else
            (0 : k) / evNodePt0 hr C i m (nodeWb hr C i m)) = 0 := by
        ext j; simp [zero_div]
      rw [hz0, Matrix.mulVec_zero, Pi.zero_apply, map_zero, zero_div, zero_add, hu_reg l]
    rw [← hu_eq] at hy_lt hy_last
    exact ⟨y_sp, hy_lt, hy_last, hy_pt⟩
  choose y_sp hy_sp_lt hy_sp_last hy_sp_pt using hsp_node
  have hth_node : ∀ (i : Fin s) (m : Fin (r + 2)),
      ∃ y_th_raw : Fin (r - 1) → Localization.Away (sNode0 hr C i m),
        (∀ j : Fin (r - 1), j.val < r - 2 →
          ev1S hr C i m (y_th_raw j) =
            ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec (uFromQ t (q₀_raw i.succ)) j) ∧
        ev1S hr C i m (y_th_raw ⟨r - 2, by omega⟩) =
          ev1S hr C i m (algebraMap P _ (nodeA0 hr C i m)) *
            ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec (uFromQ t (q₀_raw i.succ))
              ⟨r - 2, by omega⟩ ∧
        evNodePt0 hr C i m (y_th_raw ⟨r - 2, by omega⟩) = 0 := fun i m ↦ by
    have hu_mem : ∀ l : Fin (r - 1), uFromQ t (q₀_raw i.succ) l ∈ Set.range (ev1S hr C i m) :=
      fun l ↦ by
        rw [ev1S_def]
        exact uFromQ_mem_range_evLocComp hr C i.succ 0 (compF_ne_zero C i.succ) (sNode0 hr C i m)
          (sNode0_ev1_ne_zero hr C i m) (compLinTooth_dvd_sNode0 hr C i m) (q₀_raw i.succ)
          (fun j ↦ compO0_subset_range_evLocComp hr1 C i.succ (sNode0 hr C i m)
            (sNode0_ev1_ne_zero hr C i m) (compLinTooth_dvd_sNode0 hr C i m)
            (hq₀_raw i.succ j)) l
    choose u_reg hu_reg using hu_mem
    obtain ⟨y_th_raw, hy_lt, hy_last, hy_pt⟩ := exists_node_y_th_of_pole hr C i m 0 u_reg
    have hu_eq : uFromQ t (q₀_raw i.succ) = fun l ↦
        algebraMap k (RatFunc k)
          (((nodeInvTh hr C i m).map (evNodePt0 hr C i m)).mulVec
            (fun j ↦ if j.val < r - 2 then 0 else (0 : k) / evNodePt0 hr C i m (nodeWa hr C i m))
            l) / algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m)) +
          ev1S hr C i m (u_reg l) := by
      ext l
      have hz0 : (fun j : Fin (r - 1) ↦
          if j.val < r - 2 then (0 : k) else
            (0 : k) / evNodePt0 hr C i m (nodeWa hr C i m)) = 0 := by
        ext j; simp [zero_div]
      rw [hz0, Matrix.mulVec_zero, Pi.zero_apply, map_zero, zero_div, zero_add, hu_reg l]
    rw [← hu_eq] at hy_lt hy_last
    exact ⟨y_th_raw, hy_lt, hy_last, hy_pt⟩
  choose y_th_raw hy_th_raw_lt hy_th_raw_last hy_th_raw_pt using hth_node
  -- Step 4: Lagrange-shift both `q₀_raw i.succ` and `q₁_raw i.succ` so `q₀` matches at all nodes.
  have hlag : ∀ i : Fin s, ∃ (Δ : Fin (r - 1) → k[X])
      (y_th : ∀ m : Fin (r + 2), Fin (r - 1) → Localization.Away (sNode0 hr C i m)),
      (∀ j : Fin (r - 1), (Δ j).natDegree ≤ r + 2) ∧
      (∀ (m : Fin (r + 2)) (j : Fin (r - 1)), j.val < r - 2 →
        ev1S hr C i m (y_th m j) =
          ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec
            (uFromQ t (fun a ↦ q₀_raw i.succ a + algebraMap k[X] (RatFunc k) (Δ a))) j) ∧
      (∀ m : Fin (r + 2),
        ev1S hr C i m (y_th m ⟨r - 2, by omega⟩) =
          ev1S hr C i m (algebraMap P _ (nodeA0 hr C i m)) *
            ((nodeMatTh hr C i m).map (ev1S hr C i m)).mulVec
              (uFromQ t (fun a ↦ q₀_raw i.succ a + algebraMap k[X] (RatFunc k) (Δ a)))
              ⟨r - 2, by omega⟩) ∧
      (∀ (m : Fin (r + 2)) (j : Fin (r - 1)),
        evNodePt0 hr C i m (y_sp i m j) = evNodePt0 hr C i m (y_th m j)) := fun i ↦ by
    obtain ⟨Δ, y_th, hdeg, hlt, hlast, hmatch⟩ := exists_tooth_lagrange_match hr C i
      (fun m ↦ uFromQ t (q₀_raw i.succ)) (y_sp i) (y_th_raw i)
      (hy_th_raw_lt i) (hy_th_raw_last i) (fun m ↦ (hy_sp_pt i m).trans (hy_th_raw_pt i m).symm)
    refine ⟨Δ, y_th, hdeg, ?_, ?_, hmatch⟩
    · intro m j hj
      have hadd : (fun l ↦ uFromQ t (q₀_raw i.succ) l +
          uFromQ t (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a)) l) =
          uFromQ t (fun a ↦ q₀_raw i.succ a + algebraMap k[X] (RatFunc k) (Δ a)) :=
        (uFromQ_add hr t (q₀_raw i.succ) (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a))).symm
      rw [← hadd]; exact hlt m j hj
    · intro m
      have hadd : (fun l ↦ uFromQ t (q₀_raw i.succ) l +
          uFromQ t (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a)) l) =
          uFromQ t (fun a ↦ q₀_raw i.succ a + algebraMap k[X] (RatFunc k) (Δ a)) :=
        (uFromQ_add hr t (q₀_raw i.succ) (fun a ↦ algebraMap k[X] (RatFunc k) (Δ a))).symm
      rw [← hadd]; exact hlast m
  choose Δ y_th hΔ_deg hy_th_lt hy_th_last hmatch using hlag
  let q₀ : Fin (s + 1) → Fin (r - 1) → RatFunc k :=
    Fin.cases (q₀_raw 0) (fun i j ↦ q₀_raw i.succ j + algebraMap k[X] (RatFunc k) (Δ i j))
  let q₁ : Fin (s + 1) → Fin (r - 1) → RatFunc k :=
    Fin.cases (q₁_raw 0) (fun i j ↦ q₁_raw i.succ j + algebraMap k[X] (RatFunc k) (Δ i j))
  have hq₀_mem : ∀ (α : Fin (s + 1)) (j : Fin (r - 1)), q₀ α j ∈ compO0 C α (r + 2) := fun α j ↦
    Fin.cases (hq₀_raw 0 j)
      (fun i ↦ Submodule.add_mem _ (hq₀_raw i.succ j) (poly_mem_compO0 C i.succ (hΔ_deg i j))) α
  have hq₁_mem : ∀ (α : Fin (s + 1)) (j : Fin (r - 1)), q₁ α j ∈ compO1 C α (r + 2) := fun α j ↦
    Fin.cases (hq₁_raw 0 j)
      (fun i ↦ Submodule.add_mem _ (hq₁_raw i.succ j) (poly_mem_compO1 C i.succ (hΔ_deg i j))) α
  have hq_diff : ∀ (α : Fin (s + 1)) (j : Fin (r - 1)), q₀ α j - q₁ α j = q' α j := fun α j ↦
    Fin.cases (hq'_eq 0 j).symm (fun i ↦ by
      dsimp only [q₀, q₁, Fin.cases_succ]; rw [hq'_eq i.succ j]; ring) α
  -- Step 5: Build cover sections on `U₀` (realizing `q₀`) and `U₁` (realizing `q₁`), then glue.
  have hnode0 : ∀ (i : Fin s) (m : Fin (r + 2)),
      ∃ φ : Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C)
          →ₗ[Localization.Away (sNode0 hr C i m)]
          (Localization.Away (sNode0 hr C i m) ⧸
            Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (combIdeal0 C)),
        RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
          (sNode0 hr C i m) q₀ φ := fun i m ↦ by
    obtain ⟨φ, hsp, hth, _⟩ := exists_nodeNormal0_of_u hr C i m
      (uFromQ t (q₀ 0)) (uFromQ t (q₀ i.succ)) (y_sp i m) (y_th i m)
      (hy_sp_lt i m) (hy_sp_last i m) (hy_th_lt i m) (hy_th_last i m) (hmatch i m)
    exact ⟨φ, realizesQ_of_nodeNormal0 hr C i m q₀ φ hsp hth⟩
  choose φ_node0 hφ_node0 using hnode0
  have hsmooth0 : ∀ u : SmoothOpenIdx r s,
      ∃ φ : Ideal.map (algebraMap P (Localization.Away (smoothOpenElem C 0 u))) (combIdeal0 C)
          →ₗ[Localization.Away (smoothOpenElem C 0 u)]
          (Localization.Away (smoothOpenElem C 0 u) ⧸
            Ideal.map (algebraMap P (Localization.Away (smoothOpenElem C 0 u))) (combIdeal0 C)),
        RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
          (smoothOpenElem C 0 u) q₀ φ := fun ⟨β, b, g⟩ ↦ by
    apply exists_smoothNormal_of_realizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C)
      (combIdeal0_eq_iInf C) (β, b, g) q₀
    cases b with
    | false =>
      intro hs l
      exact uFromQ_mem_range_evLocComp hr C β 0 (compF_ne_zero C β) _ hs
        (smoothOpenElem_lin_dvd C 0 (β, false, g)) (q₀ β)
        (fun j ↦ compO0_subset_range_evLocComp hr1 C β _ hs
          (smoothOpenElem_lin_dvd C 0 (β, false, g)) (hq₀_mem β j)) l
    | true =>
      intro hs l
      exact vFromQ_mem_range_evLocComp hr C β 0 (compF_ne_zero C β) _ hs
        (smoothOpenElem_lin_dvd C 0 (β, true, g)) (q₀ β)
        (fun j ↦ inv_X_pow_mul_compO0_subset_range_evLocComp hr1 C β _ hs
          (smoothOpenElem_lin_dvd C 0 (β, true, g)) (hq₀_mem β j)) l
  choose φ_sm0 hφ_sm0 using hsmooth0
  have hsmooth1 : ∀ u : SmoothOpenIdx r s,
      ∃ φ : Ideal.map (algebraMap P (Localization.Away (smoothOpenElem C (Fin.last r) u)))
            (combIdeal1 C)
          →ₗ[Localization.Away (smoothOpenElem C (Fin.last r) u)]
          (Localization.Away (smoothOpenElem C (Fin.last r) u) ⧸
            Ideal.map (algebraMap P (Localization.Away (smoothOpenElem C (Fin.last r) u)))
              (combIdeal1 C)),
        RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C)
          (smoothOpenElem C (Fin.last r) u) q₁ φ := fun ⟨β, b, g⟩ ↦ by
    apply exists_smoothNormal_of_realizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) (β, b, g) q₁
    cases b with
    | false =>
      intro hs l
      exact uFromQ_mem_range_evLocComp hr C β (Fin.last r) (compG_ne_zero C β) _ hs
        (smoothOpenElem_lin_dvd C (Fin.last r) (β, false, g)) (q₁ β)
        (fun j ↦ compO1_subset_range_evLocComp hr1 C β _ hs
          (smoothOpenElem_lin_dvd C (Fin.last r) (β, false, g)) (hq₁_mem β j)) l
    | true =>
      intro hs l
      exact vFromQ_mem_range_evLocComp hr C β (Fin.last r) (compG_ne_zero C β) _ hs
        (smoothOpenElem_lin_dvd C (Fin.last r) (β, true, g)) (q₁ β)
        (fun j ↦ inv_X_pow_mul_compO1_subset_range_evLocComp hr1 C β _ hs
          (smoothOpenElem_lin_dvd C (Fin.last r) (β, true, g)) (hq₁_mem β j)) l
  choose φ_sm1 hφ_sm1 using hsmooth1
  let φ0 : ∀ u : CoverIdx r s,
      Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)
        →ₗ[Localization.Away (coverElem0 hr C u)]
        (Localization.Away (coverElem0 hr C u) ⧸
          Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)) :=
    fun u ↦ match u with
      | Sum.inl s0 => φ_sm0 s0
      | Sum.inr p => φ_node0 p.1 p.2
  have hφ0_real : ∀ u : CoverIdx r s,
      RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
        (coverElem0 hr C u) q₀ (φ0 u) := fun u ↦ match u with
      | Sum.inl s0 => hφ_sm0 s0
      | Sum.inr p => hφ_node0 p.1 p.2
  let φ1 : ∀ u : CoverIdx r s,
      Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)
        →ₗ[Localization.Away (coverElem1 hr C u)]
        (Localization.Away (coverElem1 hr C u) ⧸
          Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)) :=
    fun u ↦ match u with
      | Sum.inl s1 => φ_sm1 s1
      | Sum.inr p =>
        transportNormal (nodeGlueEquiv hr C p.1 p.2).toRingEquiv
          (map_combIdeal0_nodeGlueEquiv hr C p.1 p.2) (φ_node0 p.1 p.2) -
        restrictNormalOfDvd (combIdeal1 C) (chart1Zero_dvd_sNode1 hr C p.1 p.2) ξ'
  have hφ1_real : ∀ u : CoverIdx r s,
      RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C)
        (coverElem1 hr C u) q₁ (φ1 u) := fun u ↦ match u with
      | Sum.inl s1 => hφ_sm1 s1
      | Sum.inr p => by
        obtain ⟨h0, h1, hsq⟩ := nodeGlueEquiv_compat hr C p.1 p.2
        have htr := (realizesQ_iff_transport_of_chartGlue hr C (sNode0 hr C p.1 p.2)
          (sNode1 hr C p.1 p.2) (nodeGlueEquiv hr C p.1 p.2) h0 h1 hsq
          (map_combIdeal0_nodeGlueEquiv hr C p.1 p.2) q₀ (φ_node0 p.1 p.2)).mp
          (hφ_node0 p.1 p.2)
        have hres := realizesQ_restrictNormalOfDvd hr C (Fin.last r) (compG_ne_zero C)
          (combIdeal1 C) (combIdeal1_eq_iInf C) (chart1Zero_dvd_sNode1 hr C p.1 p.2) hq'_real
        have hq1_eq : (fun α j ↦ q₀ α j - q' α j) = q₁ := by
          ext α j; rw [← hq_diff α j]; ring
        rw [← hq1_eq]
        exact realizesQ_sub hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
          (combIdeal1_eq_iInf C) (sNode1 hr C p.1 p.2) htr hres
  obtain ⟨ν₀', _, hν₀'_real⟩ := exists_global_glue_of_realizesQ hr C 0 (compF_ne_zero C)
    (combIdeal0 C) (combIdeal0_eq_iInf C) (coverElem0 hr C) (combIdeal0_sup_cover_eq_top hr C)
    q₀ φ0 hφ0_real
  obtain ⟨ν₁', _, hν₁'_real⟩ := exists_global_glue_of_realizesQ hr C (Fin.last r)
    (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C) (coverElem1 hr C)
    (combIdeal1_sup_cover_eq_top hr C) q₁ φ1 hφ1_real
  -- Step 6: Verify the splitting on `U₀₁` via `normalAway_eq_of_realizesQ`.
  refine ⟨ν₀' + ν₀_node, ν₁', ?_⟩
  have htr_real : RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) yZero q₀
      (transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
        (restrictNormalAway (combIdeal0 C) xLast ν₀')) :=
    (realizesQ_iff_transport_chartGlue hr C q₀ _).mp (hν₀'_real xLast)
  have hdiff_real : RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) yZero q'
      (transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) xLast ν₀') -
        restrictNormalAway (combIdeal1 C) yZero ν₁') := by
    have hq'_fun : (fun α j ↦ q₀ α j - q₁ α j) = q' := funext fun α ↦ funext (hq_diff α)
    rw [← hq'_fun]
    exact realizesQ_sub hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) yZero htr_real (hν₁'_real yZero)
  have hξ'_eq : transportNormal (chartGlueEquiv k hr1).toRingEquiv
        (map_combIdeal0_chartGlueEquiv hr1 C)
        (restrictNormalAway (combIdeal0 C) xLast ν₀') -
      restrictNormalAway (combIdeal1 C) yZero ν₁' = ξ' :=
    normalAway_eq_of_realizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C)
      (combIdeal1_eq_iInf C) yZero hdiff_real hq'_real
  rw [restrictNormalAway_add, transportNormal_add]
  dsimp only [ξ'] at hξ'_eq
  have hadd := congrArg (· + transportNormal (chartGlueEquiv k hr1).toRingEquiv
      (map_combIdeal0_chartGlueEquiv hr1 C) (restrictNormalAway (combIdeal0 C) xLast ν₀_node))
    hξ'_eq
  simp only [sub_add_cancel] at hadd
  calc transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) xLast ν₀') +
        transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) xLast ν₀_node) -
        restrictNormalAway (combIdeal1 C) yZero ν₁'
      = (transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) xLast ν₀') -
        restrictNormalAway (combIdeal1 C) yZero ν₁') +
        transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) xLast ν₀_node) := by abel
    _ = ξ := hadd

end CechNormalSplitting

end AlgebraicGeometry
