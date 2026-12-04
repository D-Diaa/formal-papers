module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerLimit.QuadricMatrix
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerLimit.TowerLift

/-!
# Birkhoff Tower Basis Lifting and Quadric Minor Helpers

Provides the chart-gluing evaluation setup, inductive Artinian Birkhoff basis lifting, and
special-fiber quadric minor extraction supporting formal power-series Birkhoff deformations.

## Main declarations

* `AlgebraicGeometry.evU1Loc_setup`: localized evaluation on `U₁` with kernel `combIdeal1 C`.
* `AlgebraicGeometry.IsGoodTowerBasis`: inductive invariant for compatible chart Birkhoff bases.
* `AlgebraicGeometry.exists_birkhoffTower_step`: inductive Artinian lifting of `IsGoodTowerBasis`.
* `AlgebraicGeometry.exists_birkhoffQuadMat_minor`: nonzero-constant-term maximal minor of
  `birkhoffQuadMat hr hc`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section PowerSeriesHelpers

/-- Over any field `k`, for `hr : 2 ≤ r` and `C : RationalComb k r s`, constructs the
simultaneous localized evaluation homomorphism on `U₁` whose kernel is the localization of
`combIdeal1 C`, agreeing with `evU1 C` on `U₁` and with `evU0 C` across `chartGlueEquiv`. -/
theorem evU1Loc_setup {k : Type*} [Field k] {r s : ℕ} (hr : 2 ≤ r)
    (C : RationalComb k r s) :
    let P := MvPolynomial (Fin r) k
    have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    let L₀ := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
    let L₁ := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
    ∃ evU1Loc : L₁ →+* (Fin (s + 1) → RatFunc k),
      RingHom.ker evU1Loc = Ideal.map (algebraMap P L₁) (combIdeal1 C) ∧
      (∀ f : P, evU1Loc (algebraMap P L₁ f) = evU1 C f) ∧
      (∀ f : P, evU1Loc ((chartGlueEquiv k hr1).toRingEquiv (algebraMap P L₀ f)) = evU0 C f) := by
  intro P hr1 L₀ L₁
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  have hunit0 : ∀ α : Fin (s + 1), IsUnit (evU0Comp C α xLast) := fun α ↦ by
    rw [← evU0_apply, evU0_X_chart0Last hr1 C]
    exact isUnit_iff_exists_inv.mpr ⟨combTInv C α, congrFun (combT_mul_combTInv C) α⟩
  have hunit1 : ∀ α : Fin (s + 1), IsUnit (evU1Comp C α yZero) := fun α ↦ by
    rw [← evU1_apply, evU1_X_chart1Zero hr1 C]
    exact isUnit_iff_exists_inv.mpr ⟨combT C α, congrFun (combTInv_mul_combT C) α⟩
  let evU1Loc : L₁ →+* (Fin (s + 1) → RatFunc k) :=
    RingHom.pi fun α ↦ (evU1CompLoc hr1 C α).toRingHom
  refine ⟨evU1Loc, ?_, ?_, ?_⟩
  · rw [combIdeal1_eq_iInf, map_iInf_localization_away]
    ext z
    simp only [RingHom.mem_ker, Submodule.mem_iInf]
    constructor
    · intro hz α
      change z ∈ Ideal.map (algebraMap P L₁) (RingHom.ker (evU1Comp C α).toRingHom)
      rw [map_ker_localization_away yZero (evU1Comp C α).toRingHom (hunit1 α)]
      exact congrFun hz α
    · intro hz
      funext α
      have hα : z ∈ Ideal.map (algebraMap P L₁) (RingHom.ker (evU1Comp C α).toRingHom) := hz α
      rwa [map_ker_localization_away yZero (evU1Comp C α).toRingHom (hunit1 α)] at hα
  · intro f
    funext α
    change IsLocalization.Away.liftAlgHom (S := L₁) (f := evU1Comp C α) yZero (hunit1 α)
      (algebraMap P L₁ f) = evU1Comp C α f
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  · intro f
    funext α
    change evU1CompLoc hr1 C α (chartGlueEquiv k hr1 (algebraMap P L₀ f)) = evU0Comp C α f
    have h := AlgHom.congr_fun (evU1CompLoc_comp_chartGlueEquiv hr1 C α) (algebraMap P L₀ f)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h
    rw [h]
    change IsLocalization.Away.liftAlgHom (S := L₀) (f := evU0Comp C α) xLast (hunit0 α)
      (algebraMap P L₀ f) = evU0Comp C α f
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl

private theorem exists_comb_laurent_split {k : Type*} [Field k] [IsAlgClosed k] {r s : ℕ}
    (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin (khoslaDegree r s))
    (hwi : 2 ≤ birkhoffWeight r s i)
    (a : Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
      MvPolynomial (Fin r) k)) :
    let P := MvPolynomial (Fin r) k
    have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    let L₀ := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
    let L₁ := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
    ∃ (f₀ f₁ : P),
      a - (algebraMap P L₁ f₁ +
        algebraMap P L₁ ((MvPolynomial.X (chart1Zero hr1) : P) ^ birkhoffWeight r s i) *
          (chartGlueEquiv k hr1).toRingEquiv (algebraMap P L₀ f₀)) ∈
        Ideal.map (algebraMap P L₁) (combIdeal1 C) := by
  intro P hr1 L₀ L₁
  let d := khoslaDegree r s
  let w := birkhoffWeight r s
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  obtain ⟨evU1Loc, hker_evU1Loc, hevU1Loc_alg, hevU1Loc_glue⟩ := evU1Loc_setup hr C
  obtain ⟨b_rat, _c_rat, _hb_rat0, _hb_rat1, hb_rat_mem, _hsec_char,
    _hchart0_char, hchart1_char, _hc_rat_deg, _hc_rat_eq⟩ := exists_comb_birkhoffBasis hr C
  obtain ⟨⟨f_a, ⟨_, M, rfl⟩⟩, hfa⟩ := IsLocalization.surj (Submonoid.powers yZero) a
  have hev_a_mem : combTInv C ^ M * evU1Loc a ∈ combChart1 C := by
    have h1 : combTInv C ^ M * evU1Loc a = evU1 C f_a := by
      have hfa' : a * algebraMap P L₁ (yZero ^ M) = algebraMap P L₁ f_a := hfa
      rw [← hevU1Loc_alg f_a, ← hfa', map_mul, mul_comm]
      congr 1
      rw [hevU1Loc_alg, map_pow, evU1_X_chart1Zero hr1 C]
    rw [h1]
    exact evU1_mem_combChart1 C f_a
  obtain ⟨q, hq, _⟩ := (hchart1_char _).mp hev_a_mem
  let q_hi : Fin d → k[X] := fun l ↦
    ∑ m ∈ Finset.range ((q l).natDegree + 1),
      if M ≤ m then Polynomial.monomial (m - M) ((q l).coeff m) else 0
  let p_lo : Fin d → k[X] := fun l ↦
    ∑ m ∈ Finset.range M,
      Polynomial.monomial (w i + M - (m + w l)) ((q l).coeff m)
  let g₁ : Fin (s + 1) → RatFunc k :=
    ∑ l : Fin d, Polynomial.aeval (combTInv C) (q_hi l) * (combTInv C ^ (w l) * b_rat l)
  let g₀ : Fin (s + 1) → RatFunc k :=
    ∑ l : Fin d, Polynomial.aeval (combT C) (p_lo l) * b_rat l
  have hg₁_mem : g₁ ∈ combChart1 C := by
    refine (combChart1 C).sum_mem fun l _ ↦ (combChart1 C).mul_mem ?_ (hb_rat_mem l).2
    rw [Polynomial.aeval_eq_sum_range]
    exact (combChart1 C).sum_mem fun m _ ↦
      (combChart1 C).smul_mem ((combChart1 C).pow_mem (combTInv_mem_combChart1 C) _) _
  have hg₀_mem : g₀ ∈ combChart0 C := by
    refine (combChart0 C).sum_mem fun l _ ↦ (combChart0 C).mul_mem ?_ (hb_rat_mem l).1
    rw [Polynomial.aeval_eq_sum_range]
    exact (combChart0 C).sum_mem fun m _ ↦
      (combChart0 C).smul_mem ((combChart0 C).pow_mem (combT_mem_combChart0 C) _) _
  have hsplit_eq : evU1Loc a = g₁ + combTInv C ^ (w i) * g₀ := by
    have hmulM : combTInv C ^ M * evU1Loc a =
        combTInv C ^ M * (g₁ + combTInv C ^ (w i) * g₀) := by
      rw [hq, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      let N := max ((q l).natDegree + 1) M
      have hql : Polynomial.aeval (combTInv C) (q l) =
          ∑ m ∈ Finset.range N, ((q l).coeff m) • combTInv C ^ m := by
        rw [Polynomial.aeval_eq_sum_range'
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
      have hqhi : combTInv C ^ M * Polynomial.aeval (combTInv C) (q_hi l) =
          ∑ m ∈ Finset.range N,
            if M ≤ m then ((q l).coeff m) • combTInv C ^ m else 0 := by
        dsimp only [q_hi]
        rw [map_sum, Finset.mul_sum]
        trans ∑ m ∈ Finset.range ((q l).natDegree + 1),
            if M ≤ m then ((q l).coeff m) • combTInv C ^ m else 0
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs with hM
          · rw [Polynomial.aeval_monomial, Algebra.smul_def, ← mul_assoc,
              mul_comm (combTInv C ^ M), mul_assoc, ← pow_add, Nat.add_sub_of_le hM]
          · simp
        · refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m _ hm ↦ ?_
          have hgt : (q l).natDegree < m := by rw [Finset.mem_range] at hm; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          simp
      have hplo : combTInv C ^ M *
          (combTInv C ^ (w i) * Polynomial.aeval (combT C) (p_lo l)) =
          (∑ m ∈ Finset.range N,
            if M ≤ m then (0 : Fin (s + 1) → RatFunc k)
            else ((q l).coeff m) • combTInv C ^ m) * combTInv C ^ (w l) := by
        dsimp only [p_lo]
        rw [map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        trans ∑ m ∈ Finset.range M,
            ((q l).coeff m) • (combTInv C ^ m * combTInv C ^ (w l))
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmM : m < M := Finset.mem_range.mp hm
          have hwl : w l ≤ 3 := birkhoffWeight_le_three l
          have hwi' : 2 ≤ w i := hwi
          have hle : m + w l ≤ w i + M := by omega
          rw [Polynomial.aeval_monomial, Algebra.smul_def]
          have hpow : combTInv C ^ M * (combTInv C ^ (w i) *
              combT C ^ (w i + M - (m + w l))) = combTInv C ^ m * combTInv C ^ (w l) := by
            calc combTInv C ^ M * (combTInv C ^ (w i) * combT C ^ (w i + M - (m + w l)))
                = combTInv C ^ (w i + M) * combT C ^ (w i + M - (m + w l)) := by
                  rw [pow_add]; ring
              _ = (combTInv C ^ (m + w l) * combTInv C ^ (w i + M - (m + w l))) *
                    combT C ^ (w i + M - (m + w l)) := by
                  rw [← pow_add, Nat.add_sub_of_le hle]
              _ = combTInv C ^ (m + w l) *
                    (combTInv C * combT C) ^ (w i + M - (m + w l)) := by
                  rw [mul_pow]; ring
              _ = combTInv C ^ m * combTInv C ^ (w l) := by
                  rw [combTInv_mul_combT, one_pow, mul_one, pow_add]
          calc combTInv C ^ M * (combTInv C ^ (w i) *
                  (algebraMap k _ ((q l).coeff m) * combT C ^ (w i + M - (m + w l))))
              = algebraMap k _ ((q l).coeff m) *
                  (combTInv C ^ M * (combTInv C ^ (w i) *
                    combT C ^ (w i + M - (m + w l)))) := by ring
            _ = algebraMap k _ ((q l).coeff m) * (combTInv C ^ m * combTInv C ^ (w l)) := by
                rw [hpow]
        · symm
          rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
          · refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hnot : ¬ M ≤ m := by have := Finset.mem_range.mp hm; omega
            simp [hnot]
          · intro m _ hm
            have hM : M ≤ m := by rw [Finset.mem_range] at hm; omega
            simp [hM]
      have hterm1 : combTInv C ^ M *
          (Polynomial.aeval (combTInv C) (q_hi l) * (combTInv C ^ (w l) * b_rat l)) =
          (∑ m ∈ Finset.range N,
            if M ≤ m then ((q l).coeff m) • combTInv C ^ m else 0) *
              (combTInv C ^ (w l) * b_rat l) := by
        rw [← mul_assoc, hqhi]
      have hterm2 : combTInv C ^ M *
          (combTInv C ^ (w i) * (Polynomial.aeval (combT C) (p_lo l) * b_rat l)) =
          (∑ m ∈ Finset.range N,
            if M ≤ m then (0 : Fin (s + 1) → RatFunc k)
            else ((q l).coeff m) • combTInv C ^ m) * (combTInv C ^ (w l) * b_rat l) := by
        calc combTInv C ^ M *
              (combTInv C ^ (w i) * (Polynomial.aeval (combT C) (p_lo l) * b_rat l))
            = (combTInv C ^ M * (combTInv C ^ (w i) *
                Polynomial.aeval (combT C) (p_lo l))) * b_rat l := by ring
          _ = _ := by rw [hplo, mul_assoc]
      rw [hql, hterm1, hterm2, ← add_mul, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    have hcancel := congrArg (combT C ^ M * ·) hmulM
    have hTpow : combT C ^ M * combTInv C ^ M = 1 := by
      rw [← mul_pow, combT_mul_combTInv, one_pow]
    simpa only [← mul_assoc, hTpow, one_mul] using hcancel
  obtain ⟨f₁, hf₁⟩ := evU1_surjective hr C hg₁_mem
  obtain ⟨f₀, hf₀⟩ := evU0_surjective hr C hg₀_mem
  refine ⟨f₀, f₁, ?_⟩
  rw [← hker_evU1Loc, RingHom.mem_ker, map_sub, map_add, map_mul]
  change evU1Loc a - (evU1Loc (algebraMap P L₁ f₁) +
    evU1Loc (algebraMap P L₁ (yZero ^ w i)) *
      evU1Loc ((chartGlueEquiv k hr1).toRingEquiv (algebraMap P L₀ f₀))) = 0
  rw [hevU1Loc_alg, hevU1Loc_alg, hevU1Loc_glue, map_pow, evU1_X_chart1Zero hr1 C,
    hf₁, hf₀, hsplit_eq, sub_self]

/-- Inductive invariant over any field `k` (`hr : 2 ≤ r`, `C : RationalComb k r s`) for compatible
order-`n` Birkhoff bases `(b₀, b₁)` on the quotients of `TruncPoly (MvPolynomial (Fin r) k) n` by
`I₀` and `I₁`: normalized at weights `≤ 1`, reducing via `truncToBase` to `(b₀_base, b₁_base)`,
glued by `birkhoffWeight r s`, and forming free `(TruncPoly k n)[X]`-module bases. -/
def IsGoodTowerBasis {k : Type*} [Field k] {r s : ℕ} (hr : 2 ≤ r)
    (C : RationalComb k r s) (n : ℕ)
    (I₀ I₁ : Ideal (TruncPoly (MvPolynomial (Fin r) k) n))
    (hI₀_base : Ideal.map (truncToBase (MvPolynomial (Fin r) k) n) I₀ = combIdeal0 C)
    (hI₁_base : Ideal.map (truncToBase (MvPolynomial (Fin r) k) n) I₁ = combIdeal1 C)
    (hglue : Ideal.map (truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom n)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) n) I₀) =
      Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))) n) I₁)
    (b₀_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal0 C)
    (b₁_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal1 C)
    (b₀ : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) n ⧸ I₀)
    (b₁ : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) n ⧸ I₁) : Prop :=
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let L₀ := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
  let L₁ := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
  let I₀₁ := Ideal.map (truncMap (algebraMap P L₁) n) I₁
  b₀ ⟨0, khoslaDegree_pos hr⟩ = 1 ∧
  b₁ ⟨0, khoslaDegree_pos hr⟩ = 1 ∧
  (∀ j : Fin (r - 1),
    b₀ ⟨j.val + 1, by
      change j.val + 1 < r * s + r
      have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
      Ideal.Quotient.mk I₀ (truncC P n (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩))) ∧
  (∀ j : Fin (r - 1),
    b₁ ⟨j.val + 1, by
      change j.val + 1 < r * s + r
      have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
      Ideal.Quotient.mk I₁ (truncC P n (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))) ∧
  (∀ i, Ideal.quotientMap (I := I₀) (combIdeal0 C) (truncToBase P n)
    (show I₀ ≤ _ from by rw [← hI₀_base]; exact Ideal.le_comap_map) (b₀ i) = b₀_base i) ∧
  (∀ i, Ideal.quotientMap (I := I₁) (combIdeal1 C) (truncToBase P n)
    (show I₁ ≤ _ from by rw [← hI₁_base]; exact Ideal.le_comap_map) (b₁ i) = b₁_base i) ∧
  (∀ i, Ideal.quotientMap (I := I₁) I₀₁ (truncMap (algebraMap P L₁) n)
      Ideal.le_comap_map (b₁ i) =
    Ideal.quotientMap (I := I₁) I₀₁ (truncMap (algebraMap P L₁) n) Ideal.le_comap_map
        (Ideal.Quotient.mk I₁ (truncC P n (MvPolynomial.X (chart1Zero hr1)))) ^
        birkhoffWeight r s i *
      Ideal.quotientMap (I := I₀) I₀₁
        ((truncMap (chartGlueEquiv k hr1).toRingHom n).comp (truncMap (algebraMap P L₀) n))
        (show I₀ ≤ _ from by
          have hEq : Ideal.map ((truncMap (chartGlueEquiv k hr1).toRingHom n).comp
              (truncMap (algebraMap P L₀) n)) I₀ = I₀₁ := by rw [← Ideal.map_map]; exact hglue
          rw [← hEq]; exact Ideal.le_comap_map) (b₀ i)) ∧
  (∀ x : TruncPoly P n ⧸ I₀, ∃! p : Fin (khoslaDegree r s) → (TruncPoly k n)[X],
    x = ∑ i, Polynomial.eval₂RingHom ((Ideal.Quotient.mk I₀).comp (truncMap MvPolynomial.C n))
      (Ideal.Quotient.mk I₀ (truncC P n (MvPolynomial.X (chart0Last hr1)))) (p i) * b₀ i) ∧
  (∀ y : TruncPoly P n ⧸ I₁, ∃! q : Fin (khoslaDegree r s) → (TruncPoly k n)[X],
    y = ∑ i, Polynomial.eval₂RingHom ((Ideal.Quotient.mk I₁).comp (truncMap MvPolynomial.C n))
      (Ideal.Quotient.mk I₁ (truncC P n (MvPolynomial.X (chart1Zero hr1)))) (q i) * b₁ i)

private theorem quotientMap_truncProj_surjective {A : Type*} [CommRing A] (n : ℕ)
    {I_n : Ideal (TruncPoly A n)} {I_s : Ideal (TruncPoly A (n + 1))}
    (hp : I_s ≤ Ideal.comap (truncProj A n) I_n) :
    Function.Surjective (Ideal.quotientMap (I := I_s) I_n (truncProj A n) hp) := fun y ↦ by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g, rfl⟩ := truncProj_surjective A n f
  exact ⟨Ideal.Quotient.mk I_s g, rfl⟩

private theorem quotientMap_truncToBase_eq_comp_truncProj {A : Type*} [CommRing A] (n : ℕ)
    {I_base : Ideal A} {I_n : Ideal (TruncPoly A n)} {I_s : Ideal (TruncPoly A (n + 1))}
    (hs : I_s ≤ Ideal.comap (truncToBase A (n + 1)) I_base)
    (hn : I_n ≤ Ideal.comap (truncToBase A n) I_base)
    (hp : I_s ≤ Ideal.comap (truncProj A n) I_n)
    (x : TruncPoly A (n + 1) ⧸ I_s) :
    Ideal.quotientMap (I := I_s) I_base (truncToBase A (n + 1)) hs x =
      Ideal.quotientMap (I := I_n) I_base (truncToBase A n) hn
        (Ideal.quotientMap (I := I_s) I_n (truncProj A n) hp x) := by
  induction x using Quotient.inductionOn with
  | h f =>
    change Ideal.Quotient.mk I_base (truncToBase A (n + 1) f) =
      Ideal.Quotient.mk I_base (truncToBase A n (truncProj A n f))
    rw [truncToBase_comp_truncProj]

private theorem quotientMap_truncProj_truncMap {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ)
    {I_n : Ideal (TruncPoly A n)} {I_s : Ideal (TruncPoly A (n + 1))}
    {J_n : Ideal (TruncPoly B n)} {J_s : Ideal (TruncPoly B (n + 1))}
    (hI : I_s ≤ Ideal.comap (truncProj A n) I_n)
    (hJ : J_s ≤ Ideal.comap (truncProj B n) J_n)
    (hφ_n : I_n ≤ Ideal.comap (truncMap φ n) J_n)
    (hφ_s : I_s ≤ Ideal.comap (truncMap φ (n + 1)) J_s)
    (x : TruncPoly A (n + 1) ⧸ I_s) :
    Ideal.quotientMap (I := J_s) J_n (truncProj B n) hJ
        (Ideal.quotientMap (I := I_s) J_s (truncMap φ (n + 1)) hφ_s x) =
      Ideal.quotientMap (I := I_n) J_n (truncMap φ n) hφ_n
        (Ideal.quotientMap (I := I_s) I_n (truncProj A n) hI x) := by
  induction x using Quotient.inductionOn with
  | h f =>
    change Ideal.Quotient.mk J_n (truncProj B n (truncMap φ (n + 1) f)) =
      Ideal.Quotient.mk J_n (truncMap φ n (truncProj A n f))
    rw [truncProj_truncMap]

private theorem quotientMap_truncProj_truncMap₂ {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] (φ : A →+* B) (ψ : B →+* C) (n : ℕ)
    {I_n : Ideal (TruncPoly A n)} {I_s : Ideal (TruncPoly A (n + 1))}
    {K_n : Ideal (TruncPoly C n)} {K_s : Ideal (TruncPoly C (n + 1))}
    (hI : I_s ≤ Ideal.comap (truncProj A n) I_n)
    (hK : K_s ≤ Ideal.comap (truncProj C n) K_n)
    (h_n : I_n ≤ Ideal.comap ((truncMap ψ n).comp (truncMap φ n)) K_n)
    (h_s : I_s ≤ Ideal.comap ((truncMap ψ (n + 1)).comp (truncMap φ (n + 1))) K_s)
    (x : TruncPoly A (n + 1) ⧸ I_s) :
    Ideal.quotientMap (I := K_s) K_n (truncProj C n) hK
        (Ideal.quotientMap (I := I_s) K_s
          ((truncMap ψ (n + 1)).comp (truncMap φ (n + 1))) h_s x) =
      Ideal.quotientMap (I := I_n) K_n ((truncMap ψ n).comp (truncMap φ n)) h_n
        (Ideal.quotientMap (I := I_s) I_n (truncProj A n) hI x) := by
  induction x using Quotient.inductionOn with
  | h f =>
    change Ideal.Quotient.mk K_n (truncProj C n (truncMap ψ (n + 1) (truncMap φ (n + 1) f))) =
      Ideal.Quotient.mk K_n (truncMap ψ n (truncMap φ n (truncProj A n f)))
    rw [truncProj_truncMap, truncProj_truncMap]

private theorem abstract_glued_lift_step {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (φ₀ : A →+* B) (φ₁ : A →+* C) (ψ : B →+* C) (n w : ℕ) (y : A)
    (I_base1 : Ideal A)
    (I₀n I₁n : Ideal (TruncPoly A n))
    (I₀s I₁s : Ideal (TruncPoly A (n + 1)))
    (hI₀_proj : Ideal.map (truncProj A n) I₀s = I₀n)
    (hI₁_proj : Ideal.map (truncProj A n) I₁s = I₁n)
    (hI₁_base_s : Ideal.map (truncToBase A (n + 1)) I₁s = I_base1)
    (hglue_n : Ideal.map (truncMap ψ n) (Ideal.map (truncMap φ₀ n) I₀n) =
      Ideal.map (truncMap φ₁ n) I₁n)
    (hglue_s : Ideal.map (truncMap ψ (n + 1)) (Ideal.map (truncMap φ₀ (n + 1)) I₀s) =
      Ideal.map (truncMap φ₁ (n + 1)) I₁s)
    (b₀ : TruncPoly A n ⧸ I₀n) (b₁ : TruncPoly A n ⧸ I₁n)
    (hgl : Ideal.quotientMap (I := I₁n) (Ideal.map (truncMap φ₁ n) I₁n) (truncMap φ₁ n)
        Ideal.le_comap_map b₁ =
      Ideal.quotientMap (I := I₁n) (Ideal.map (truncMap φ₁ n) I₁n) (truncMap φ₁ n)
          Ideal.le_comap_map (Ideal.Quotient.mk I₁n (truncC A n y)) ^ w *
        Ideal.quotientMap (I := I₀n) (Ideal.map (truncMap φ₁ n) I₁n)
          ((truncMap ψ n).comp (truncMap φ₀ n))
          (show I₀n ≤ _ from by
            have hEq : Ideal.map ((truncMap ψ n).comp (truncMap φ₀ n)) I₀n =
                Ideal.map (truncMap φ₁ n) I₁n := by rw [← Ideal.map_map]; exact hglue_n
            rw [← hEq]; exact Ideal.le_comap_map) b₀)
    (hsplit : ∀ a : C, ∃ f₀ f₁ : A,
      a - (φ₁ f₁ + φ₁ (y ^ w) * ψ (φ₀ f₀)) ∈ Ideal.map φ₁ I_base1) :
    ∃ (u₀' : TruncPoly A (n + 1) ⧸ I₀s) (u₁' : TruncPoly A (n + 1) ⧸ I₁s),
      Ideal.quotientMap (I := I₀s) I₀n (truncProj A n)
        (show I₀s ≤ _ from by rw [← hI₀_proj]; exact Ideal.le_comap_map) u₀' = b₀ ∧
      Ideal.quotientMap (I := I₁s) I₁n (truncProj A n)
        (show I₁s ≤ _ from by rw [← hI₁_proj]; exact Ideal.le_comap_map) u₁' = b₁ ∧
      Ideal.quotientMap (I := I₁s) (Ideal.map (truncMap φ₁ (n + 1)) I₁s) (truncMap φ₁ (n + 1))
          Ideal.le_comap_map u₁' =
        Ideal.quotientMap (I := I₁s) (Ideal.map (truncMap φ₁ (n + 1)) I₁s) (truncMap φ₁ (n + 1))
            Ideal.le_comap_map (Ideal.Quotient.mk I₁s (truncC A (n + 1) y)) ^ w *
          Ideal.quotientMap (I := I₀s) (Ideal.map (truncMap φ₁ (n + 1)) I₁s)
            ((truncMap ψ (n + 1)).comp (truncMap φ₀ (n + 1)))
            (show I₀s ≤ _ from by
              have hEq : Ideal.map ((truncMap ψ (n + 1)).comp (truncMap φ₀ (n + 1))) I₀s =
                  Ideal.map (truncMap φ₁ (n + 1)) I₁s := by rw [← Ideal.map_map]; exact hglue_s
              rw [← hEq]; exact Ideal.le_comap_map) u₀' := by
  have hle₀ : I₀s ≤ Ideal.comap (truncProj A n) I₀n := by rw [← hI₀_proj]; exact Ideal.le_comap_map
  have hle₁ : I₁s ≤ Ideal.comap (truncProj A n) I₁n := by rw [← hI₁_proj]; exact Ideal.le_comap_map
  obtain ⟨u₀, hu₀⟩ := quotientMap_truncProj_surjective n hle₀ b₀
  obtain ⟨u₁, hu₁⟩ := quotientMap_truncProj_surjective n hle₁ b₁
  let I₀₁n := Ideal.map (truncMap φ₁ n) I₁n
  let I₀₁s := Ideal.map (truncMap φ₁ (n + 1)) I₁s
  have hI₀₁_proj : Ideal.map (truncProj C n) I₀₁s = I₀₁n := by
    dsimp only [I₀₁s, I₀₁n]
    rw [Ideal.map_map]
    have hcomp : (truncProj C n).comp (truncMap φ₁ (n + 1)) =
        (truncMap φ₁ n).comp (truncProj A n) :=
      RingHom.ext fun x ↦ truncProj_truncMap φ₁ n x
    rw [hcomp, ← Ideal.map_map, hI₁_proj]
  have hle₀₁ : I₀₁s ≤ Ideal.comap (truncProj C n) I₀₁n := by
    rw [← hI₀₁_proj]; exact Ideal.le_comap_map
  have hle_gn : I₀n ≤ Ideal.comap ((truncMap ψ n).comp (truncMap φ₀ n)) I₀₁n := by
    have hEq : Ideal.map ((truncMap ψ n).comp (truncMap φ₀ n)) I₀n = I₀₁n := by
      rw [← Ideal.map_map]; exact hglue_n
    rw [← hEq]; exact Ideal.le_comap_map
  have hle_gs : I₀s ≤ Ideal.comap ((truncMap ψ (n + 1)).comp (truncMap φ₀ (n + 1))) I₀₁s := by
    have hEq : Ideal.map ((truncMap ψ (n + 1)).comp (truncMap φ₀ (n + 1))) I₀s = I₀₁s := by
      rw [← Ideal.map_map]; exact hglue_s
    rw [← hEq]; exact Ideal.le_comap_map
  let π₀ := Ideal.quotientMap (I := I₀s) I₀n (truncProj A n) hle₀
  let π₁ := Ideal.quotientMap (I := I₁s) I₁n (truncProj A n) hle₁
  let π₀₁ := Ideal.quotientMap (I := I₀₁s) I₀₁n (truncProj C n) hle₀₁
  let loc₁s := Ideal.quotientMap (I := I₁s) I₀₁s (truncMap φ₁ (n + 1)) Ideal.le_comap_map
  let glue₀s := Ideal.quotientMap (I := I₀s) I₀₁s
    ((truncMap ψ (n + 1)).comp (truncMap φ₀ (n + 1))) hle_gs
  let δ := loc₁s u₁ - loc₁s (Ideal.Quotient.mk I₁s (truncC A (n + 1) y)) ^ w * glue₀s u₀
  have hδ_ker : π₀₁ δ = 0 := by
    simp only [δ, map_sub, map_mul, map_pow]
    rw [quotientMap_truncProj_truncMap φ₁ n hle₁ hle₀₁ Ideal.le_comap_map Ideal.le_comap_map,
      quotientMap_truncProj_truncMap φ₁ n hle₁ hle₀₁ Ideal.le_comap_map Ideal.le_comap_map,
      quotientMap_truncProj_truncMap₂ φ₀ ψ n hle₀ hle₀₁ hle_gn hle_gs]
    change Ideal.quotientMap (I := I₁n) I₀₁n (truncMap φ₁ n) Ideal.le_comap_map (π₁ u₁) -
      Ideal.quotientMap (I := I₁n) I₀₁n (truncMap φ₁ n) Ideal.le_comap_map
          (π₁ (Ideal.Quotient.mk I₁s (truncC A (n + 1) y))) ^ w *
        Ideal.quotientMap (I := I₀n) I₀₁n ((truncMap ψ n).comp (truncMap φ₀ n)) hle_gn (π₀ u₀) = 0
    have hT1 : π₁ (Ideal.Quotient.mk I₁s (truncC A (n + 1) y)) =
        Ideal.Quotient.mk I₁n (truncC A n y) := rfl
    rw [hu₁, hu₀, hT1, hgl, sub_self]
  have hδ_ker' :
      Ideal.quotientMap (I := I₀₁s) (Ideal.map (truncProj C n) I₀₁s) (truncProj C n)
        Ideal.le_comap_map δ = 0 := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective δ
    rw [← hf] at hδ_ker ⊢
    have hf' : truncProj C n f ∈ I₀₁n := Ideal.Quotient.eq_zero_iff_mem.mp hδ_ker
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hI₀₁_proj]; exact hf')
  obtain ⟨a, ha⟩ := (truncProj_quotient_ker I₀₁s δ).mp hδ_ker'
  obtain ⟨f₀, f₁, hdiff_mem⟩ := hsplit a
  let diff : C := a - (φ₁ f₁ + φ₁ (y ^ w) * ψ (φ₀ f₀))
  have hdiff_mem' : diff ∈ Ideal.map φ₁ I_base1 := hdiff_mem
  have hI₀₁_base : Ideal.map (truncToBase C (n + 1)) I₀₁s = Ideal.map φ₁ I_base1 := by
    dsimp only [I₀₁s]
    rw [Ideal.map_map]
    have hcomp : (truncToBase C (n + 1)).comp (truncMap φ₁ (n + 1)) =
        φ₁.comp (truncToBase A (n + 1)) :=
      RingHom.ext fun x ↦ truncToBase_truncMap φ₁ (n + 1) x
    rw [hcomp, ← Ideal.map_map, hI₁_base_s]
  have hdiff_eps : truncEps C (n + 1) ^ (n + 1) * truncC C (n + 1) diff ∈ I₀₁s := by
    rw [← hI₀₁_base, Ideal.mem_map_iff_of_surjective _ (fun z ↦
      ⟨truncC C (n + 1) z, truncToBase_truncC (n + 1) z⟩)] at hdiff_mem'
    obtain ⟨z, hz, hzd⟩ := hdiff_mem'
    rw [← hzd, ← truncEps_pow_mul_eq_truncToBase n z]
    exact Ideal.mul_mem_left _ _ hz
  let corr₁ := Ideal.Quotient.mk I₁s (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) f₁)
  let corr₀ := Ideal.Quotient.mk I₀s (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) f₀)
  have hpoly : truncEps C (n + 1) ^ (n + 1) * truncC C (n + 1) a -
      (truncMap φ₁ (n + 1) (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) f₁) +
        truncMap φ₁ (n + 1) (truncC A (n + 1) y) ^ w *
          truncMap ψ (n + 1) (truncMap φ₀ (n + 1)
            (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) f₀))) =
      truncEps C (n + 1) ^ (n + 1) * truncC C (n + 1) diff := by
    simp only [diff, map_sub, map_add, map_mul, map_pow, truncMap_truncEps, truncMap_truncC]
    ring
  have hδ_eq : δ = loc₁s corr₁ +
      loc₁s (Ideal.Quotient.mk I₁s (truncC A (n + 1) y)) ^ w * glue₀s corr₀ := by
    rw [ha]
    change Ideal.Quotient.mk I₀₁s (truncEps C (n + 1) ^ (n + 1) * truncC C (n + 1) a) =
      Ideal.Quotient.mk I₀₁s
        (truncMap φ₁ (n + 1) (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) f₁)) +
        Ideal.Quotient.mk I₀₁s (truncMap φ₁ (n + 1) (truncC A (n + 1) y)) ^ w *
          Ideal.Quotient.mk I₀₁s (truncMap ψ (n + 1) (truncMap φ₀ (n + 1)
            (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) f₀)))
    rw [← map_pow, ← map_mul, ← map_add, Ideal.Quotient.eq, hpoly]
    exact hdiff_eps
  have hπ₁_corr : π₁ corr₁ = 0 := by
    change Ideal.Quotient.mk I₁n
      (truncProj A n (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) f₁)) = 0
    rw [(truncProj_eq_zero_iff n _).mpr ⟨f₁, rfl⟩, map_zero]
  have hπ₀_corr : π₀ corr₀ = 0 := by
    change Ideal.Quotient.mk I₀n
      (truncProj A n (truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) f₀)) = 0
    rw [(truncProj_eq_zero_iff n _).mpr ⟨f₀, rfl⟩, map_zero]
  refine ⟨u₀ + corr₀, u₁ - corr₁, ?_, ?_, ?_⟩
  · change π₀ (u₀ + corr₀) = b₀
    rw [map_add, hu₀, hπ₀_corr, add_zero]
  · change π₁ (u₁ - corr₁) = b₁
    rw [map_sub, hu₁, hπ₁_corr, sub_zero]
  · change loc₁s (u₁ - corr₁) =
      loc₁s (Ideal.Quotient.mk I₁s (truncC A (n + 1) y)) ^ w * glue₀s (u₀ + corr₀)
    rw [map_sub, map_add, mul_add]
    have hdef : loc₁s u₁ -
        loc₁s (Ideal.Quotient.mk I₁s (truncC A (n + 1) y)) ^ w * glue₀s u₀ = δ := rfl
    linear_combination hdef + hδ_eq

private theorem birkhoffWeight_ge_two_of_not_lt {r s : ℕ} (hr1 : 1 ≤ r)
    (i : Fin (khoslaDegree r s)) (hir : ¬ i.val < r) :
    2 ≤ birkhoffWeight r s i := by
  have hle_d : i.val < r * s + r := i.isLt
  by_cases h2 : i.val < r + (r - 1) * s
  · let j : Fin ((r - 1) * s) := ⟨i.val - r, by omega⟩
    have hlt_d : r + j.val < khoslaDegree r s := by
      change r + j.val < r * s + r
      have : (r - 1) * s ≤ r * s := Nat.mul_le_mul_right s (Nat.sub_le r 1)
      have := j.isLt; omega
    have hi_eq : i = ⟨r + j.val, hlt_d⟩ := Fin.ext (by dsimp only [j]; omega)
    rw [hi_eq, birkhoffWeight_two_block j hlt_d hr1]
  · let j : Fin s := ⟨i.val - (r + (r - 1) * s), by
      have hmul : (r - 1) * s + s = r * s := by
        rw [← add_one_mul, Nat.sub_add_cancel hr1]
      omega⟩
    have hlt_d : r + (r - 1) * s + j.val < khoslaDegree r s := by
      change r + (r - 1) * s + j.val < r * s + r
      have hmul : (r - 1) * s + s = r * s := by
        rw [← add_one_mul, Nat.sub_add_cancel hr1]
      have := j.isLt; omega
    have hi_eq : i = ⟨r + (r - 1) * s + j.val, hlt_d⟩ := Fin.ext (by dsimp only [j]; omega)
    rw [hi_eq, birkhoffWeight_three_block j hlt_d hr1]
    omega

private theorem chartGlue_truncC_X_eq {k : Type*} [Field k] {r : ℕ} (hr1 : 1 ≤ r) (m : ℕ)
    (I₀ : Ideal (TruncPoly (MvPolynomial (Fin r) k) m))
    (I₁ : Ideal (TruncPoly (MvPolynomial (Fin r) k) m))
    (hglue : Ideal.map (truncMap (chartGlueEquiv k hr1).toRingHom m)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last hr1) : MvPolynomial (Fin r) k))) m) I₀) =
      Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero hr1) : MvPolynomial (Fin r) k))) m) I₁)
    (j : Fin (r - 1)) :
    let P := MvPolynomial (Fin r) k
    let L₀ := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
    let L₁ := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
    let I₀₁ := Ideal.map (truncMap (algebraMap P L₁) m) I₁
    Ideal.quotientMap (I := I₁) I₀₁ (truncMap (algebraMap P L₁) m) Ideal.le_comap_map
        (Ideal.Quotient.mk I₁
          (truncC P m (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))) =
      Ideal.quotientMap (I := I₁) I₀₁ (truncMap (algebraMap P L₁) m) Ideal.le_comap_map
          (Ideal.Quotient.mk I₁ (truncC P m (MvPolynomial.X (chart1Zero hr1)))) *
        Ideal.quotientMap (I := I₀) I₀₁
          ((truncMap (chartGlueEquiv k hr1).toRingHom m).comp (truncMap (algebraMap P L₀) m))
          (show I₀ ≤ _ from by
            have hEq : Ideal.map ((truncMap (chartGlueEquiv k hr1).toRingHom m).comp
                (truncMap (algebraMap P L₀) m)) I₀ = I₀₁ := by rw [← Ideal.map_map]; exact hglue
            rw [← hEq]; exact Ideal.le_comap_map)
          (Ideal.Quotient.mk I₀
            (truncC P m (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩))) := by
  intro P L₀ L₁ I₀₁
  change Ideal.Quotient.mk I₀₁ (truncMap (algebraMap P L₁) m
      (truncC P m (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))) =
    Ideal.Quotient.mk I₀₁ (truncMap (algebraMap P L₁) m
        (truncC P m (MvPolynomial.X (chart1Zero hr1)))) *
      Ideal.Quotient.mk I₀₁ (truncMap (chartGlueEquiv k hr1).toRingHom m
        (truncMap (algebraMap P L₀) m
          (truncC P m (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩))))
  rw [truncMap_truncC, truncMap_truncC, truncMap_truncC, truncMap_truncC, ← map_mul, ← map_mul]
  congr 2
  have hlt : j.val + 1 < r := by have := j.isLt; omega
  have h := chartGlueEquiv_X k hr1 ⟨j.val, by omega⟩
  simp only [hlt, ↓reduceDIte] at h
  have heq : (chartGlueEquiv k hr1).toRingHom
      (algebraMap P L₀ (MvPolynomial.X ⟨j.val, by omega⟩)) =
      algebraMap P L₁ (MvPolynomial.X ⟨j.val + 1, hlt⟩) *
        IsLocalization.Away.invSelf (MvPolynomial.X (chart1Zero hr1) : P) := h
  rw [heq]
  calc algebraMap P L₁ (MvPolynomial.X ⟨j.val + 1, hlt⟩)
      = (algebraMap P L₁ (MvPolynomial.X (chart1Zero hr1)) *
          IsLocalization.Away.invSelf (MvPolynomial.X (chart1Zero hr1) : P)) *
          algebraMap P L₁ (MvPolynomial.X ⟨j.val + 1, hlt⟩) := by
        rw [IsLocalization.Away.mul_invSelf, one_mul]
    _ = algebraMap P L₁ (MvPolynomial.X (chart1Zero hr1)) *
          (algebraMap P L₁ (MvPolynomial.X ⟨j.val + 1, hlt⟩) *
            IsLocalization.Away.invSelf (MvPolynomial.X (chart1Zero hr1) : P)) := by
        rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf _)]

private theorem exists_birkhoffTower_lift_all {k : Type*} [Field k] [IsAlgClosed k] {r s : ℕ}
    (hr : 2 ≤ r) (C : RationalComb k r s) (n : ℕ)
    (I₀n I₁n : Ideal (TruncPoly (MvPolynomial (Fin r) k) n))
    (I₀s I₁s : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1)))
    (hI₀_proj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I₀s = I₀n)
    (hI₁_proj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I₁s = I₁n)
    (hI₁_base_s : Ideal.map (truncToBase (MvPolynomial (Fin r) k) (n + 1)) I₁s = combIdeal1 C)
    (hglue_n : Ideal.map (truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom n)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) n) I₀n) =
      Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))) n) I₁n)
    (hglue_s : Ideal.map (truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom (n + 1))
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) (n + 1)) I₀s) =
      Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))) (n + 1)) I₁s)
    (b₀n : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) n ⧸ I₀n)
    (b₁n : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) n ⧸ I₁n)
    (hb0_0 : b₀n ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hb1_0 : b₁n ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hb0_1 : ∀ j : Fin (r - 1),
      b₀n ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        Ideal.Quotient.mk I₀n
          (truncC (MvPolynomial (Fin r) k) n (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩)))
    (hb1_1 : ∀ j : Fin (r - 1),
      b₁n ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        Ideal.Quotient.mk I₁n
          (truncC (MvPolynomial (Fin r) k) n
            (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩)))
    (hgl : ∀ i,
      Ideal.quotientMap (I := I₁n)
          (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k))) n) I₁n)
          (truncMap (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k))) n) Ideal.le_comap_map (b₁n i) =
        Ideal.quotientMap (I := I₁n)
            (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
              (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
                MvPolynomial (Fin r) k))) n) I₁n)
            (truncMap (algebraMap (MvPolynomial (Fin r) k)
              (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
                MvPolynomial (Fin r) k))) n) Ideal.le_comap_map
            (Ideal.Quotient.mk I₁n
              (truncC (MvPolynomial (Fin r) k) n
                (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))))) ^ birkhoffWeight r s i *
          Ideal.quotientMap (I := I₀n)
            (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
              (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
                MvPolynomial (Fin r) k))) n) I₁n)
            ((truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom n).comp
              (truncMap (algebraMap (MvPolynomial (Fin r) k)
                (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
                  MvPolynomial (Fin r) k))) n))
            (show I₀n ≤ _ from by
              have hEq : Ideal.map
                  ((truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom n).comp
                    (truncMap (algebraMap (MvPolynomial (Fin r) k)
                      (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
                        MvPolynomial (Fin r) k))) n)) I₀n =
                  Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
                    (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
                      MvPolynomial (Fin r) k))) n) I₁n := by rw [← Ideal.map_map]; exact hglue_n
              rw [← hEq]; exact Ideal.le_comap_map) (b₀n i)) :
    let P := MvPolynomial (Fin r) k
    have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    let L₀ := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
    let L₁ := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
    let I₀₁s := Ideal.map (truncMap (algebraMap P L₁) (n + 1)) I₁s
    ∃ (b₀' : Fin (khoslaDegree r s) → TruncPoly P (n + 1) ⧸ I₀s)
      (b₁' : Fin (khoslaDegree r s) → TruncPoly P (n + 1) ⧸ I₁s),
      b₀' ⟨0, khoslaDegree_pos hr⟩ = 1 ∧
      b₁' ⟨0, khoslaDegree_pos hr⟩ = 1 ∧
      (∀ j : Fin (r - 1),
        b₀' ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
          Ideal.Quotient.mk I₀s
            (truncC P (n + 1) (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩))) ∧
      (∀ j : Fin (r - 1),
        b₁' ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
          Ideal.Quotient.mk I₁s
            (truncC P (n + 1) (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))) ∧
      (∀ i, Ideal.quotientMap (I := I₁s) I₀₁s (truncMap (algebraMap P L₁) (n + 1))
          Ideal.le_comap_map (b₁' i) =
        Ideal.quotientMap (I := I₁s) I₀₁s (truncMap (algebraMap P L₁) (n + 1))
            Ideal.le_comap_map
            (Ideal.Quotient.mk I₁s (truncC P (n + 1) (MvPolynomial.X (chart1Zero hr1)))) ^
              birkhoffWeight r s i *
          Ideal.quotientMap (I := I₀s) I₀₁s
            ((truncMap (chartGlueEquiv k hr1).toRingHom (n + 1)).comp
              (truncMap (algebraMap P L₀) (n + 1)))
            (show I₀s ≤ _ from by
              have hEq : Ideal.map ((truncMap (chartGlueEquiv k hr1).toRingHom (n + 1)).comp
                  (truncMap (algebraMap P L₀) (n + 1))) I₀s = I₀₁s := by
                rw [← Ideal.map_map]; exact hglue_s
              rw [← hEq]; exact Ideal.le_comap_map) (b₀' i)) ∧
      (∀ i, Ideal.quotientMap (I := I₀s) I₀n (truncProj P n)
        (show I₀s ≤ _ from by rw [← hI₀_proj]; exact Ideal.le_comap_map) (b₀' i) = b₀n i) ∧
      (∀ i, Ideal.quotientMap (I := I₁s) I₁n (truncProj P n)
        (show I₁s ≤ _ from by rw [← hI₁_proj]; exact Ideal.le_comap_map) (b₁' i) = b₁n i) := by
  intro P hr1 L₀ L₁ I₀₁s
  have hlift_i : ∀ i : Fin (khoslaDegree r s),
      ∃ pair : (TruncPoly P (n + 1) ⧸ I₀s) × (TruncPoly P (n + 1) ⧸ I₁s),
        Ideal.quotientMap (I := I₀s) I₀n (truncProj P n)
          (show I₀s ≤ _ from by rw [← hI₀_proj]; exact Ideal.le_comap_map) pair.1 = b₀n i ∧
        Ideal.quotientMap (I := I₁s) I₁n (truncProj P n)
          (show I₁s ≤ _ from by rw [← hI₁_proj]; exact Ideal.le_comap_map) pair.2 = b₁n i ∧
        Ideal.quotientMap (I := I₁s) I₀₁s (truncMap (algebraMap P L₁) (n + 1))
            Ideal.le_comap_map pair.2 =
          Ideal.quotientMap (I := I₁s) I₀₁s (truncMap (algebraMap P L₁) (n + 1))
              Ideal.le_comap_map
              (Ideal.Quotient.mk I₁s (truncC P (n + 1) (MvPolynomial.X (chart1Zero hr1)))) ^
                birkhoffWeight r s i *
            Ideal.quotientMap (I := I₀s) I₀₁s
              ((truncMap (chartGlueEquiv k hr1).toRingHom (n + 1)).comp
                (truncMap (algebraMap P L₀) (n + 1)))
              (show I₀s ≤ _ from by
                have hEq : Ideal.map ((truncMap (chartGlueEquiv k hr1).toRingHom (n + 1)).comp
                    (truncMap (algebraMap P L₀) (n + 1))) I₀s = I₀₁s := by
                  rw [← Ideal.map_map]; exact hglue_s
                rw [← hEq]; exact Ideal.le_comap_map) pair.1 ∧
        (i.val = 0 → pair.1 = 1 ∧ pair.2 = 1) ∧
        (∀ (j : Fin (r - 1)), i.val = j.val + 1 →
          pair.1 = Ideal.Quotient.mk I₀s
            (truncC P (n + 1) (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩)) ∧
          pair.2 = Ideal.Quotient.mk I₁s
            (truncC P (n + 1) (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))) := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, khoslaDegree_pos hr⟩ := Fin.ext hi0
      subst hi_eq
      refine ⟨(1, 1), ?_, ?_, ?_, fun _ ↦ ⟨rfl, rfl⟩, fun j hj ↦ by omega⟩
      · rw [map_one, hb0_0]
      · rw [map_one, hb1_0]
      · rw [birkhoffWeight_zero (khoslaDegree_pos hr), pow_zero, one_mul, map_one, map_one]
    · by_cases hir : i.val < r
      · let j : Fin (r - 1) := ⟨i.val - 1, by omega⟩
        have hlt_d : j.val + 1 < khoslaDegree r s := by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega
        have hi_eq : i = ⟨j.val + 1, hlt_d⟩ := Fin.ext (by dsimp only [j]; omega)
        have hw1 : birkhoffWeight r s i = 1 := by rw [hi_eq]; exact birkhoffWeight_one_block j hlt_d
        refine ⟨(Ideal.Quotient.mk I₀s
            (truncC P (n + 1) (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩)),
          Ideal.Quotient.mk I₁s
            (truncC P (n + 1) (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))),
          ?_, ?_, ?_, fun h0 ↦ absurd h0 hi0, fun j' hj' ↦ ?_⟩
        · exact (hb0_1 j).symm.trans (congrArg b₀n hi_eq.symm)
        · exact (hb1_1 j).symm.trans (congrArg b₁n hi_eq.symm)
        · rw [hw1, pow_one]; exact chartGlue_truncC_X_eq hr1 (n + 1) I₀s I₁s hglue_s j
        · have hjj' : j' = j := Fin.ext (by dsimp only [j]; omega)
          subst hjj'; exact ⟨rfl, rfl⟩
      · have hwi_ge2 : 2 ≤ birkhoffWeight r s i := birkhoffWeight_ge_two_of_not_lt hr1 i hir
        obtain ⟨u₀', u₁', hu₀', hu₁', hgl'⟩ := abstract_glued_lift_step
          (algebraMap P L₀) (algebraMap P L₁) (chartGlueEquiv k hr1).toRingHom
          n (birkhoffWeight r s i) (MvPolynomial.X (chart1Zero hr1))
          (combIdeal1 C) I₀n I₁n I₀s I₁s hI₀_proj hI₁_proj hI₁_base_s hglue_n hglue_s
          (b₀n i) (b₁n i) (hgl i) (fun a ↦ exists_comb_laurent_split hr C i hwi_ge2 a)
        exact ⟨(u₀', u₁'), hu₀', hu₁', hgl', fun h0 ↦ absurd h0 hi0,
          fun j hj ↦ by have := j.isLt; omega⟩
  choose pair hpair0 hpair1 hpair_glue hpair_0 hpair_1 using hlift_i
  exact ⟨fun i ↦ (pair i).1, fun i ↦ (pair i).2,
    (hpair_0 ⟨0, khoslaDegree_pos hr⟩ rfl).1, (hpair_0 ⟨0, khoslaDegree_pos hr⟩ rfl).2,
    fun j ↦ (hpair_1 _ j rfl).1, fun j ↦ (hpair_1 _ j rfl).2,
    hpair_glue, hpair0, hpair1⟩

/-- Inductive Artinian lifting step over an algebraically closed field `k`: given `hr : 2 ≤ r`,
`C : RationalComb k r s`, compatible glued ideals `(I₀n, I₁n)` and `(I₀s, I₁s)` satisfying
order-`(n + 1)` exactness (`hexact0`, `hexact1`), and free special-fiber bases
`(b₀_base, b₁_base)`, lifts an order-`n` `IsGoodTowerBasis` pair `(b₀n, b₁n)` to an
order-`(n + 1)` `IsGoodTowerBasis` pair `(b₀', b₁')` projecting to `(b₀n, b₁n)` via
`truncProj`. -/
theorem exists_birkhoffTower_step {k : Type*} [Field k] [IsAlgClosed k] {r s : ℕ}
    (hr : 2 ≤ r) (C : RationalComb k r s) (n : ℕ)
    (I₀n I₁n : Ideal (TruncPoly (MvPolynomial (Fin r) k) n))
    (I₀s I₁s : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1)))
    (hI₀_proj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I₀s = I₀n)
    (hI₁_proj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I₁s = I₁n)
    (hI₀_base_n : Ideal.map (truncToBase (MvPolynomial (Fin r) k) n) I₀n = combIdeal0 C)
    (hI₁_base_n : Ideal.map (truncToBase (MvPolynomial (Fin r) k) n) I₁n = combIdeal1 C)
    (hI₀_base_s : Ideal.map (truncToBase (MvPolynomial (Fin r) k) (n + 1)) I₀s = combIdeal0 C)
    (hI₁_base_s : Ideal.map (truncToBase (MvPolynomial (Fin r) k) (n + 1)) I₁s = combIdeal1 C)
    (hexact0 : ∀ a : MvPolynomial (Fin r) k,
      truncEps _ (n + 1) ^ (n + 1) * truncC _ (n + 1) a ∈ I₀s ↔ a ∈ combIdeal0 C)
    (hexact1 : ∀ a : MvPolynomial (Fin r) k,
      truncEps _ (n + 1) ^ (n + 1) * truncC _ (n + 1) a ∈ I₁s ↔ a ∈ combIdeal1 C)
    (hglue_n : Ideal.map (truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom n)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) n) I₀n) =
      Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))) n) I₁n)
    (hglue_s : Ideal.map (truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom (n + 1))
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) (n + 1)) I₀s) =
      Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))) (n + 1)) I₁s)
    (b₀_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal0 C)
    (b₁_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal1 C)
    (hfree0_base : ∀ x : MvPolynomial (Fin r) k ⧸ combIdeal0 C,
      ∃! p : Fin (khoslaDegree r s) → k[X],
        x = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal0 C)
              (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) (p i) * b₀_base i)
    (hfree1_base : ∀ y : MvPolynomial (Fin r) k ⧸ combIdeal1 C,
      ∃! q : Fin (khoslaDegree r s) → k[X],
        y = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal1 C)
              (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)))) (q i) * b₁_base i)
    (b₀n : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) n ⧸ I₀n)
    (b₁n : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) n ⧸ I₁n)
    (hgood : IsGoodTowerBasis hr C n I₀n I₁n hI₀_base_n hI₁_base_n hglue_n b₀_base b₁_base
      b₀n b₁n) :
    ∃ (b₀' : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) (n + 1) ⧸ I₀s)
      (b₁' : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) (n + 1) ⧸ I₁s),
      IsGoodTowerBasis hr C (n + 1) I₀s I₁s hI₀_base_s hI₁_base_s hglue_s b₀_base b₁_base b₀' b₁' ∧
      (∀ i, Ideal.quotientMap (I := I₀s) I₀n (truncProj _ n)
        (show I₀s ≤ _ from by rw [← hI₀_proj]; exact Ideal.le_comap_map) (b₀' i) = b₀n i) ∧
      (∀ i, Ideal.quotientMap (I := I₁s) I₁n (truncProj _ n)
        (show I₁s ≤ _ from by rw [← hI₁_proj]; exact Ideal.le_comap_map) (b₁' i) = b₁n i) := by
  rcases hgood with ⟨hb0_0, hb1_0, hb0_1, hb1_1, htb0, htb1, hgl, hfr0, hfr1⟩
  obtain ⟨b₀', b₁', hb0'_0, hb1'_0, hb0'_1, hb1'_1, hpair_glue, hpair0, hpair1⟩ :=
    exists_birkhoffTower_lift_all hr C n I₀n I₁n I₀s I₁s hI₀_proj hI₁_proj hI₁_base_s
      hglue_n hglue_s b₀n b₁n hb0_0 hb1_0 hb0_1 hb1_1 hgl
  have htb0' : ∀ i, Ideal.quotientMap (I := I₀s) (combIdeal0 C)
      (truncToBase (MvPolynomial (Fin r) k) (n + 1))
      (show I₀s ≤ _ from by rw [← hI₀_base_s]; exact Ideal.le_comap_map) (b₀' i) =
      b₀_base i := fun i ↦ by
    rw [quotientMap_truncToBase_eq_comp_truncProj n _
      (show I₀n ≤ _ from by rw [← hI₀_base_n]; exact Ideal.le_comap_map)
      (show I₀s ≤ _ from by rw [← hI₀_proj]; exact Ideal.le_comap_map) (b₀' i),
      hpair0 i, htb0 i]
  have htb1' : ∀ i, Ideal.quotientMap (I := I₁s) (combIdeal1 C)
      (truncToBase (MvPolynomial (Fin r) k) (n + 1))
      (show I₁s ≤ _ from by rw [← hI₁_base_s]; exact Ideal.le_comap_map)
      (b₁' i) = b₁_base i := fun i ↦ by
    rw [quotientMap_truncToBase_eq_comp_truncProj n _
      (show I₁n ≤ _ from by rw [← hI₁_base_n]; exact Ideal.le_comap_map)
      (show I₁s ≤ _ from by rw [← hI₁_proj]; exact Ideal.le_comap_map) (b₁' i),
      hpair1 i, htb1 i]
  exact ⟨b₀', b₁',
    ⟨hb0'_0, hb1'_0, hb0'_1, hb1'_1, htb0', htb1', hpair_glue,
     existsUnique_basis_step (combIdeal0 C) I₀n I₀s hI₀_proj hexact0
       (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr))) b₀_base b₀n b₀'
       hpair0 htb0' hfree0_base hfr0,
     existsUnique_basis_step (combIdeal1 C) I₁n I₁s hI₁_proj hexact1
       (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) b₁_base b₁n b₁'
       hpair1 htb1' hfree1_base hfr1⟩,
    hpair0, hpair1⟩

/-- Over a characteristic-zero field `k`, for `hr : 2 ≤ r`, `C : RationalComb k r s`, and
power-series Birkhoff constants `hc : IsBirkhoffConst r s c` matching a free special-fiber basis
`b₀_base` of `MvPolynomial (Fin r) k ⧸ combIdeal0 C` under `ev₀_bar`, extracts a square submatrix
of `birkhoffQuadMat hr hc` of size
`min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)` whose determinant has
nonzero constant term in `k` by factoring `combQuadricMulMap C` through the special fiber. -/
theorem exists_birkhoffQuadMat_minor {k : Type*} [Field k] [CharZero k] {r s : ℕ}
    (hr : 2 ≤ r) (C : RationalComb k r s)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
      (PowerSeries k)[X]}
    (hc : IsBirkhoffConst r s c)
    (b_rat : Fin (khoslaDegree r s) → (Fin (s + 1) → RatFunc k))
    (hb_rat1 : ∀ j : Fin (r - 1),
      b_rat ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        combCoord C ⟨j.val + 1, by have := j.isLt; omega⟩)
    (b₀_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal0 C)
    (ev₀_bar : (MvPolynomial (Fin r) k ⧸ combIdeal0 C) →+* (Fin (s + 1) → RatFunc k))
    (hb₀_base_ev : ∀ i, ev₀_bar (b₀_base i) = b_rat i)
    (hev₀_aeval : ∀ p : k[X],
      ev₀_bar (Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) p) =
      Polynomial.aeval (combT C) p)
    (hb₀_base0 : b₀_base ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hfree0_base : ∀ x : MvPolynomial (Fin r) k ⧸ combIdeal0 C,
      ∃! p : Fin (khoslaDegree r s) → k[X],
        x = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal0 C)
              (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) (p i) * b₀_base i)
    (hmul0_base : ∀ i j : Fin (khoslaDegree r s), b₀_base i * b₀_base j =
      ∑ l : Fin (khoslaDegree r s),
        Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
          (Ideal.Quotient.mk (combIdeal0 C)
            (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr))))
          (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c i j l) * b₀_base l)
    (hev₀_last : ev₀_bar (Ideal.Quotient.mk (combIdeal0 C)
      (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) = combT C) :
    let m := min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)
    ∃ (rows : Fin m → Sym2 (Fin (r + 1))) (cols : Fin m → BirkhoffSec2Idx r s),
      PowerSeries.constantCoeff (R := k)
        (((birkhoffQuadMat hr hc).submatrix rows cols).det) ≠ 0 := by
  intro m
  let d := khoslaDegree r s
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let c₀ := birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c
  have hc₀ : IsBirkhoffConst r s c₀ := IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc
  let e0Base := birkhoffAlgEquivOfFreeBasis hr hc₀
    ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
    (Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X (chart0Last hr1)))
    b₀_base hb₀_base0 hfree0_base hmul0_base
  let evalSec2 : (BirkhoffSec2Idx r s → k) →ₗ[k] (Fin (s + 1) → RatFunc k) :=
    { toFun := fun v ↦ ∑ p : BirkhoffSec2Idx r s, v p • (combT C ^ p.1.2.val * b_rat p.1.1)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hfactor : combQuadricMulMap C =
      evalSec2.comp (Matrix.mulVecLin (birkhoffQuadMat hr hc₀).transpose) := by
    refine LinearMap.ext fun Q ↦ ?_
    change ∑ q : Sym2 (Fin (r + 1)), Q q • quadricEvalVec (combCoord C) q =
      ∑ p : BirkhoffSec2Idx r s,
        (∑ q : Sym2 (Fin (r + 1)), birkhoffQuadMat hr hc₀ q p * Q q) •
          (combT C ^ p.1.2.val * b_rat p.1.1)
    have hψ_sec1 : ∀ a : Fin (r + 1),
        ev₀_bar (e0Base (birkhoffSec1 hr c₀ hc₀ a)) = combCoord C a := fun a ↦ by
      by_cases har : a.val = r
      · have ha_eq : a = Fin.last r := Fin.ext har
        subst ha_eq
        rw [birkhoffSec1_last hr hc₀, birkhoffAlgEquivOfFreeBasis_birkhoffT]
        exact hev₀_last.trans (combT_def C).symm
      · by_cases ha0 : a.val = 0
        · have ha_eq : a = 0 := Fin.ext ha0
          subst ha_eq
          rw [birkhoffSec1_zero hr hc₀, map_one, map_one, combCoord_zero]
        · let j : Fin (r - 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
          have ha_eq : a = ⟨j.val + 1, by have := j.isLt; omega⟩ :=
            Fin.ext (by dsimp only [j]; omega)
          rw [ha_eq, birkhoffSec1_succ_lt hr hc₀ j, birkhoffAlgEquivOfFreeBasis_birkhoffGen,
            hb₀_base_ev, hb_rat1 j]
    have hpair : ∀ q : Sym2 (Fin (r + 1)),
        quadricEvalVec (combCoord C) q =
          ∑ p : BirkhoffSec2Idx r s,
            (birkhoffQuadMat hr hc₀ q p) • (combT C ^ p.1.2.val * b_rat p.1.1) := fun q ↦ by
      induction q using Sym2.ind with
      | _ a b =>
        rw [quadricEvalVec_mk, ← hψ_sec1 a, ← hψ_sec1 b, ← map_mul, ← map_mul]
        rw [birkhoffAlgEquivOfFreeBasis_apply, map_sum]
        have hsum_l : ∑ l : Fin d,
            ev₀_bar (Polynomial.eval₂RingHom
              ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
              (Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X (chart0Last hr1)))
              ((birkhoffSec1 hr c₀ hc₀ a * birkhoffSec1 hr c₀ hc₀ b).coord l) * b₀_base l) =
            ∑ l : Fin d, ∑ t : Fin 3,
              (((birkhoffSec1 hr c₀ hc₀ a * birkhoffSec1 hr c₀ hc₀ b).coord l).coeff t.val) •
                (combT C ^ t.val * b_rat l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_mul, hev₀_aeval, hb₀_base_ev]
          have hdeg : ((birkhoffSec1 hr c₀ hc₀ a * birkhoffSec1 hr c₀ hc₀ b).coord l).natDegree ≤
              2 :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun u hu ↦
              birkhoffSec1_mul_coeff_eq_zero hr hc₀ a b l u (by omega)
          rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_mul,
            Fin.sum_univ_three, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_one]
          simp only [Algebra.smul_def, mul_assoc]
          rfl
        rw [hsum_l, ← Fintype.sum_prod_type']
        symm
        simp_rw [birkhoffQuadMat_mk]
        let g : Fin d × Fin 3 → Fin (s + 1) → RatFunc k := fun x ↦
          ((birkhoffSec1 hr c₀ hc₀ a * birkhoffSec1 hr c₀ hc₀ b).coord x.1).coeff x.2.val •
            (combT C ^ x.2.val * b_rat x.1)
        change ∑ p : BirkhoffSec2Idx r s, g p.1 = ∑ x, g x
        rw [← Finset.sum_subtype
          (Finset.univ.filter fun x : Fin d × Fin 3 ↦ birkhoffWeight r s x.1 + x.2.val ≤ 2)
          (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨l, t⟩ _ hnot ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        dsimp only [g]
        rw [birkhoffSec1_mul_coeff_eq_zero hr hc₀ a b l t.val hnot, zero_smul]
    simp_rw [hpair, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_comm]
  have hrank : m ≤ (birkhoffQuadMat hr hc₀).rank := by
    calc m ≤ Module.finrank k (LinearMap.range (combQuadricMulMap C)) :=
          finrank_range_combQuadricMulMap_ge hr C
      _ = Module.finrank k (Submodule.map evalSec2
            (LinearMap.range (Matrix.mulVecLin (birkhoffQuadMat hr hc₀).transpose))) := by
          rw [hfactor, LinearMap.range_comp]
      _ ≤ Module.finrank k
            (LinearMap.range (Matrix.mulVecLin (birkhoffQuadMat hr hc₀).transpose)) :=
          Submodule.finrank_map_le evalSec2 _
      _ = (birkhoffQuadMat hr hc₀).transpose.rank := rfl
      _ = (birkhoffQuadMat hr hc₀).rank := Matrix.rank_transpose _
  obtain ⟨rows, cols, hdet_ne⟩ := exists_submatrix_det_ne_zero_of_le_rank hrank
  refine ⟨rows, cols, ?_⟩
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, birkhoffQuadMat_map]
  exact hdet_ne

end PowerSeriesHelpers

end AlgebraicGeometry
