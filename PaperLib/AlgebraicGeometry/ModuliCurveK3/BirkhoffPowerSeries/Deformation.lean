module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerLimit.QuadricMatrix
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerLimit.TowerLift

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerSeries.SeriesAlgebra

/-!
# Formal Power-Series Birkhoff--Grothendieck Deformation Family

Constructs the formal power-series Birkhoff--Grothendieck deformation family
`exists_birkhoffPowerSeries_deform` of any aligned rational comb `C : RationalComb k r s`
(`2 ≤ r`) over an algebraically closed field `k` of characteristic `0` from its flat Artinian
deformation tower.

## Main declarations

* `AlgebraicGeometry.exists_birkhoffPowerSeries_deform`: formal power-series Birkhoff structure
  constants `c` satisfying `IsBirkhoffConst r s c`, special-fiber and first-order chart ring
  equivalences `e0Base`, `e1Base`, `e0First`, first-order node smoothing equations, and a maximal
  square minor of `birkhoffQuadMat hr hc` with nonzero constant term in `k`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section MainPowerSeriesDeformation

private theorem eval₂_hom_eq {R₁ R₂ S₁ S₂ : Type*} [CommRing R₁] [CommRing R₂]
    [CommRing S₁] [CommRing S₂] (φ : R₁ →+* R₂) (ψ : S₁ →+* S₂)
    (sc₁ : R₁ →+* S₁) (sc₂ : R₂ →+* S₂) (t₁ : S₁) (t₂ : S₂)
    (hsc : ∀ a, ψ (sc₁ a) = sc₂ (φ a)) (ht : ψ t₁ = t₂) (p : R₁[X]) :
    ψ (Polynomial.eval₂RingHom sc₁ t₁ p) = Polynomial.eval₂RingHom sc₂ t₂ (p.map φ) := by
  change ψ (p.eval₂ sc₁ t₁) = (p.map φ).eval₂ sc₂ t₂
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  have h1 : ψ.comp sc₁ = sc₂.comp φ := RingHom.ext hsc
  rw [h1, ht]

private theorem poly_powerSeries_eq_of_trunc {R : Type*} [CommRing R]
    {p q : (PowerSeries R)[X]}
    (h : ∀ n, p.map (powerSeriesToTrunc R n) = q.map (powerSeriesToTrunc R n)) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext fun u ↦ powerSeries_eq_of_toTrunc_eq fun n ↦ by
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, h n])

private theorem exists_powerSeries_birkhoffConst_of_compat {R : Type*} [CommRing R] {r s : ℕ}
    (c_n : ∀ n : ℕ, Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
      Fin (khoslaDegree r s) → (TruncPoly R n)[X])
    (hc_n_const : ∀ n, IsBirkhoffConst r s (c_n n))
    (hc_compat : ∀ n i j l, (c_n (n + 1) i j l).map (truncProj R n) = c_n n i j l) :
    ∃ (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
        (PowerSeries R)[X]),
      IsBirkhoffConst r s c ∧
      ∀ i j l n, (c i j l).map (powerSeriesToTrunc R n) = c_n n i j l := by
  have hc_inf_ex : ∀ i j l : Fin (khoslaDegree r s), ∃ Q : (PowerSeries R)[X],
      Q.natDegree ≤ 6 ∧ ∀ n : ℕ, Q.map (powerSeriesToTrunc R n) = c_n n i j l := fun i j l ↦
    exists_poly_powerSeries_of_compat 6 (fun n ↦ c_n n i j l)
      (fun n ↦ by
        by_cases hlt : birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l
        · rw [((hc_n_const n).1 i j l).1 hlt]; simp
        · exact (((hc_n_const n).1 i j l).2 (by omega)).trans
            (by have := birkhoffWeight_le_three i; have := birkhoffWeight_le_three j; omega))
      (fun n ↦ hc_compat n i j l)
  choose c _hc_deg6 hc_trunc using hc_inf_ex
  refine ⟨c, ⟨fun i j l ↦ ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩, ?_, ?_, ?_⟩, hc_trunc⟩
  · refine poly_powerSeries_eq_of_trunc fun n ↦ ?_
    rw [hc_trunc i j l n, ((hc_n_const n).1 i j l).1 hlt, Polynomial.map_zero]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun u hu ↦
      powerSeries_eq_of_toTrunc_eq fun n ↦ ?_
    rw [map_zero, ← Polynomial.coeff_map, hc_trunc i j l n]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (((hc_n_const n).1 i j l).2 hle) hu)
  · intro i j l hi0
    refine poly_powerSeries_eq_of_trunc fun n ↦ ?_
    rw [hc_trunc i j l n, (hc_n_const n).2.1 i j l hi0]
    split_ifs <;> simp
  · intro i j l
    refine poly_powerSeries_eq_of_trunc fun n ↦ ?_
    rw [hc_trunc i j l n, hc_trunc j i l n, (hc_n_const n).2.2.1 i j l]
  · intro i j u v
    refine poly_powerSeries_eq_of_trunc fun n ↦ ?_
    simp only [Polynomial.map_sum, Polynomial.map_mul, hc_trunc]
    exact (hc_n_const n).2.2.2 i j u v

private theorem exists_comb_specialFiberBasis {k : Type*} [Field k] [IsAlgClosed k]
    {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s) :
    ∃ (b_rat : Fin (khoslaDegree r s) → (Fin (s + 1) → RatFunc k))
      (b₀_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal0 C)
      (b₁_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal1 C)
      (ev₀_bar : (MvPolynomial (Fin r) k ⧸ combIdeal0 C) →+* (Fin (s + 1) → RatFunc k)),
      (∀ j : Fin (r - 1),
        b_rat ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
          combCoord C ⟨j.val + 1, by have := j.isLt; omega⟩) ∧
      (∀ i, ev₀_bar (b₀_base i) = b_rat i) ∧
      (∀ p : k[X],
        ev₀_bar (Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
          (Ideal.Quotient.mk (combIdeal0 C)
            (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) p) =
        Polynomial.aeval (combT C) p) ∧
      ev₀_bar (Ideal.Quotient.mk (combIdeal0 C)
        (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) = combT C ∧
      b₀_base ⟨0, khoslaDegree_pos hr⟩ = 1 ∧
      b₁_base ⟨0, khoslaDegree_pos hr⟩ = 1 ∧
      (∀ j : Fin (r - 1),
        b₀_base ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
          Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩)) ∧
      (∀ j : Fin (r - 1),
        b₁_base ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
          Ideal.Quotient.mk (combIdeal1 C)
            (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩)) ∧
      (∀ x : MvPolynomial (Fin r) k ⧸ combIdeal0 C, ∃! p : Fin (khoslaDegree r s) → k[X],
        x = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal0 C)
              (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) (p i) * b₀_base i) ∧
      (∀ x : MvPolynomial (Fin r) k ⧸ combIdeal1 C, ∃! p : Fin (khoslaDegree r s) → k[X],
        x = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal1 C)
              (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)))) (p i) * b₁_base i) ∧
      (∀ i : Fin (khoslaDegree r s), ∃ (f₀ f₁ : MvPolynomial (Fin r) k),
        Ideal.Quotient.mk (combIdeal0 C) f₀ = b₀_base i ∧
        Ideal.Quotient.mk (combIdeal1 C) f₁ = b₁_base i ∧
        algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k)) f₁ -
          algebraMap (MvPolynomial (Fin r) k)
              (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
                MvPolynomial (Fin r) k))
              (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) ^ birkhoffWeight r s i *
            (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom
              (algebraMap (MvPolynomial (Fin r) k)
                (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
                  MvPolynomial (Fin r) k)) f₀) ∈
          Ideal.map
            (algebraMap (MvPolynomial (Fin r) k)
              (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
                MvPolynomial (Fin r) k)))
            (combIdeal1 C)) := by
  let d := khoslaDegree r s
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let L₀ := Localization.Away xLast
  let L₁ := Localization.Away yZero
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  obtain ⟨b_rat, _c_rat, hb_rat0, hb_rat1, hb_rat_mem, _hsec_char,
    hchart0_char, hchart1_char, _hc_rat_deg, _hc_rat_eq⟩ := exists_comb_birkhoffBasis hr C
  obtain ⟨evU1Loc, hker_evU1Loc, hevU1Loc_alg, hevU1Loc_glue⟩ := evU1Loc_setup hr C
  let Q₀_base := P ⧸ combIdeal0 C
  let Q₁_base := P ⧸ combIdeal1 C
  let ev₀_bar : Q₀_base →+* (Fin (s + 1) → RatFunc k) :=
    Ideal.Quotient.lift (combIdeal0 C) (evU0 C).toRingHom fun f hf ↦ hf
  let ev₁_bar : Q₁_base →+* (Fin (s + 1) → RatFunc k) :=
    Ideal.Quotient.lift (combIdeal1 C) (evU1 C).toRingHom fun f hf ↦ hf
  have hev₀_bar_inj : Function.Injective ev₀_bar := fun x y hxy ↦ by
    induction x using Quotient.inductionOn with
    | h f =>
      induction y using Quotient.inductionOn with
      | h g =>
        apply Ideal.Quotient.eq.mpr
        change evU0 C (f - g) = 0
        rw [map_sub, sub_eq_zero]; exact hxy
  have hev₁_bar_inj : Function.Injective ev₁_bar := fun x y hxy ↦ by
    induction x using Quotient.inductionOn with
    | h f =>
      induction y using Quotient.inductionOn with
      | h g =>
        apply Ideal.Quotient.eq.mpr
        change evU1 C (f - g) = 0
        rw [map_sub, sub_eq_zero]; exact hxy
  have hev₀_aeval : ∀ p : k[X],
      ev₀_bar (Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal0 C) xLast) p) = Polynomial.aeval (combT C) p := fun p ↦ by
    rw [Polynomial.aeval_def]
    change _ = Polynomial.eval₂RingHom (algebraMap k _) (combT C) p
    simpa only [Polynomial.map_id] using
      eval₂_hom_eq (RingHom.id k) ev₀_bar
        ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C) (algebraMap k _)
        (Ideal.Quotient.mk (combIdeal0 C) xLast) (combT C)
        (fun a ↦ (evU0 C).commutes a) (evU0_X_chart0Last hr1 C) p
  have hev₁_aeval : ∀ p : k[X],
      ev₁_bar (Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal1 C) yZero) p) = Polynomial.aeval (combTInv C) p := fun p ↦ by
    rw [Polynomial.aeval_def]
    change _ = Polynomial.eval₂RingHom (algebraMap k _) (combTInv C) p
    simpa only [Polynomial.map_id] using
      eval₂_hom_eq (RingHom.id k) ev₁_bar
        ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C) (algebraMap k _)
        (Ideal.Quotient.mk (combIdeal1 C) yZero) (combTInv C)
        (fun a ↦ (evU1 C).commutes a) (evU1_X_chart1Zero hr1 C) p
  choose f0_rat hf0_rat using fun i : Fin d ↦ evU0_surjective hr C (hb_rat_mem i).1
  choose f1_rat hf1_rat using fun i : Fin d ↦ evU1_surjective hr C (hb_rat_mem i).2
  let b₀_base : Fin d → Q₀_base := fun i ↦ Ideal.Quotient.mk (combIdeal0 C) (f0_rat i)
  let b₁_base : Fin d → Q₁_base := fun i ↦ Ideal.Quotient.mk (combIdeal1 C) (f1_rat i)
  have hb₀_base_ev : ∀ i, ev₀_bar (b₀_base i) = b_rat i := fun i ↦ hf0_rat i
  have hb₁_base_ev : ∀ i, ev₁_bar (b₁_base i) = combTInv C ^ (birkhoffWeight r s i) * b_rat i :=
    fun i ↦ hf1_rat i
  have hb₀_base0 : b₀_base ⟨0, khoslaDegree_pos hr⟩ = 1 :=
    hev₀_bar_inj (by rw [hb₀_base_ev, map_one]; exact hb_rat0)
  have hb₁_base0 : b₁_base ⟨0, khoslaDegree_pos hr⟩ = 1 :=
    hev₁_bar_inj (by
      rw [hb₁_base_ev, map_one, birkhoffWeight_zero (khoslaDegree_pos hr), pow_zero, one_mul]
      exact hb_rat0)
  have hb₀_base1 : ∀ j : Fin (r - 1),
      b₀_base ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩) := by
    intro j
    apply hev₀_bar_inj
    rw [hb₀_base_ev, hb_rat1 j]
    change _ = evU0 C (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩)
    rw [evU0_X]; rfl
  have hb₁_base1 : ∀ j : Fin (r - 1),
      b₁_base ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        Ideal.Quotient.mk (combIdeal1 C)
          (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    intro j
    apply hev₁_bar_inj
    rw [hb₁_base_ev, hb_rat1 j]
    have hlt_d : j.val + 1 < khoslaDegree r s := by
      change j.val + 1 < r * s + r
      have := j.isLt; have := Nat.zero_le (r * s); omega
    rw [birkhoffWeight_one_block j hlt_d, pow_one]
    change combTInv C * combCoord C ⟨j.val + 1, by have := j.isLt; omega⟩ =
      evU1 C (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩)
    rw [evU1_X, combTInv_mul_combCoord]; rfl
  have hfree0_base : ∀ x : Q₀_base, ∃! p : Fin d → k[X],
      x = ∑ i : Fin d,
        Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
          (Ideal.Quotient.mk (combIdeal0 C) xLast) (p i) * b₀_base i := fun x ↦ by
    have hmem : ev₀_bar x ∈ combChart0 C := by
      induction x using Quotient.inductionOn with
      | h f => exact evU0_mem_combChart0 C f
    obtain ⟨p, hp, hpu⟩ := (hchart0_char (ev₀_bar x)).mp hmem
    refine ⟨p, hev₀_bar_inj ?_, fun p' hp' ↦ hpu p' ?_⟩
    · simp only [map_sum, map_mul, hev₀_aeval, hb₀_base_ev]; exact hp
    · have h := congrArg ev₀_bar hp'
      simpa only [map_sum, map_mul, hev₀_aeval, hb₀_base_ev] using h
  have hfree1_base : ∀ x : Q₁_base, ∃! p : Fin d → k[X],
      x = ∑ i : Fin d,
        Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
          (Ideal.Quotient.mk (combIdeal1 C) yZero) (p i) * b₁_base i := fun x ↦ by
    have hmem : ev₁_bar x ∈ combChart1 C := by
      induction x using Quotient.inductionOn with
      | h f => exact evU1_mem_combChart1 C f
    obtain ⟨p, hp, hpu⟩ := (hchart1_char (ev₁_bar x)).mp hmem
    refine ⟨p, hev₁_bar_inj ?_, fun p' hp' ↦ hpu p' ?_⟩
    · simp only [map_sum, map_mul, hev₁_aeval, hb₁_base_ev]; exact hp
    · have h := congrArg ev₁_bar hp'
      simpa only [map_sum, map_mul, hev₁_aeval, hb₁_base_ev] using h
  refine ⟨b_rat, b₀_base, b₁_base, ev₀_bar, hb_rat1, hb₀_base_ev, hev₀_aeval,
    evU0_X_chart0Last hr1 C, hb₀_base0, hb₁_base0, hb₀_base1, hb₁_base1,
    hfree0_base, hfree1_base, fun i ↦ ⟨f0_rat i, f1_rat i, rfl, rfl, ?_⟩⟩
  have hglue_ev : evU1Loc (eGlue.toRingHom (algebraMap P L₀ (f0_rat i))) =
      evU0 C (f0_rat i) := hevU1Loc_glue (f0_rat i)
  rw [← hker_evU1Loc, RingHom.mem_ker, map_sub, map_mul, map_pow, hevU1Loc_alg, hevU1Loc_alg,
    hglue_ev, hf1_rat i, hf0_rat i, evU1_X_chart1Zero hr1 C, sub_self]

private theorem exists_birkhoffTower_zero {k : Type*} [Field k] {r s : ℕ}
    (hr : 2 ≤ r) (C : RationalComb k r s)
    (I₀0 I₁0 : Ideal (TruncPoly (MvPolynomial (Fin r) k) 0))
    (hI₀_0 : I₀0 = Ideal.map (truncC (MvPolynomial (Fin r) k) 0) (combIdeal0 C))
    (hI₁_0 : I₁0 = Ideal.map (truncC (MvPolynomial (Fin r) k) 0) (combIdeal1 C))
    (hI₀_base0 : Ideal.map (truncToBase (MvPolynomial (Fin r) k) 0) I₀0 = combIdeal0 C)
    (hI₁_base0 : Ideal.map (truncToBase (MvPolynomial (Fin r) k) 0) I₁0 = combIdeal1 C)
    (hglue0 : Ideal.map (truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom 0)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) 0) I₀0) =
      Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))) 0) I₁0)
    (b₀_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal0 C)
    (b₁_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal1 C)
    (hb₀_base0 : b₀_base ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hb₁_base0 : b₁_base ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hb₀_base1 : ∀ j : Fin (r - 1),
      b₀_base ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩))
    (hb₁_base1 : ∀ j : Fin (r - 1),
      b₁_base ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        Ideal.Quotient.mk (combIdeal1 C)
          (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))
    (hfree0_base : ∀ x : MvPolynomial (Fin r) k ⧸ combIdeal0 C,
      ∃! p : Fin (khoslaDegree r s) → k[X],
        x = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal0 C)
              (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) (p i) * b₀_base i)
    (hfree1_base : ∀ x : MvPolynomial (Fin r) k ⧸ combIdeal1 C,
      ∃! p : Fin (khoslaDegree r s) → k[X],
        x = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal1 C)
              (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)))) (p i) * b₁_base i)
    (hglue_base : ∀ i : Fin (khoslaDegree r s), ∃ (f₀ f₁ : MvPolynomial (Fin r) k),
      Ideal.Quotient.mk (combIdeal0 C) f₀ = b₀_base i ∧
      Ideal.Quotient.mk (combIdeal1 C) f₁ = b₁_base i ∧
      algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k)) f₁ -
        algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k))
            (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) ^ birkhoffWeight r s i *
          (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom
            (algebraMap (MvPolynomial (Fin r) k)
              (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
                MvPolynomial (Fin r) k)) f₀) ∈
        Ideal.map
          (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k)))
          (combIdeal1 C)) :
    ∃ B : (Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) 0 ⧸ I₀0) ×
        (Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) 0 ⧸ I₁0),
      IsGoodTowerBasis hr C 0 I₀0 I₁0 hI₀_base0 hI₁_base0 hglue0 b₀_base b₁_base B.1 B.2 := by
  let d := khoslaDegree r s
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let L₀ := Localization.Away xLast
  let L₁ := Localization.Away yZero
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  let I₀₁_0 : Ideal (TruncPoly L₁ 0) := Ideal.map (truncMap (algebraMap P L₁) 0) I₁0
  let Q₀0 := TruncPoly P 0 ⧸ I₀0
  let Q₁0 := TruncPoly P 0 ⧸ I₁0
  let Q₀_base := P ⧸ combIdeal0 C
  let Q₁_base := P ⧸ combIdeal1 C
  let mk₀ : TruncPoly P 0 →+* Q₀0 := Ideal.Quotient.mk I₀0
  let mk₁ : TruncPoly P 0 →+* Q₁0 := Ideal.Quotient.mk I₁0
  let sc₀ : TruncPoly k 0 →+* Q₀0 := mk₀.comp (truncMap MvPolynomial.C 0)
  let sc₁ : TruncPoly k 0 →+* Q₁0 := mk₁.comp (truncMap MvPolynomial.C 0)
  let T₀ : Q₀0 := mk₀ (truncC P 0 xLast)
  let T₁ : Q₁0 := mk₁ (truncC P 0 yZero)
  let evT₀ : (TruncPoly k 0)[X] →+* Q₀0 := Polynomial.eval₂RingHom sc₀ T₀
  let evT₁ : (TruncPoly k 0)[X] →+* Q₁0 := Polynomial.eval₂RingHom sc₁ T₁
  let toBase0 : Q₀0 →+* Q₀_base :=
    Ideal.quotientMap (I := I₀0) (combIdeal0 C) (truncToBase P 0)
      (show I₀0 ≤ _ from by rw [← hI₀_base0]; exact Ideal.le_comap_map)
  let toBase1 : Q₁0 →+* Q₁_base :=
    Ideal.quotientMap (I := I₁0) (combIdeal1 C) (truncToBase P 0)
      (show I₁0 ≤ _ from by rw [← hI₁_base0]; exact Ideal.le_comap_map)
  have htoBase0_ev : ∀ q : (TruncPoly k 0)[X],
      toBase0 (evT₀ q) = Polynomial.eval₂RingHom
        ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal0 C) xLast) (q.map (truncToBase k 0)) := fun q ↦
    eval₂_hom_eq (truncToBase k 0) toBase0 sc₀
      ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C) T₀
      (Ideal.Quotient.mk (combIdeal0 C) xLast)
      (fun c ↦ by
        change Ideal.Quotient.mk (combIdeal0 C) (truncToBase P 0 (truncMap MvPolynomial.C 0 c)) =
          Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.C (truncToBase k 0 c))
        rw [truncToBase_truncMap])
      (by
        change Ideal.Quotient.mk (combIdeal0 C) (truncToBase P 0 (truncC P 0 xLast)) = _
        rw [truncToBase_truncC]) q
  have htoBase1_ev : ∀ q : (TruncPoly k 0)[X],
      toBase1 (evT₁ q) = Polynomial.eval₂RingHom
        ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal1 C) yZero) (q.map (truncToBase k 0)) := fun q ↦
    eval₂_hom_eq (truncToBase k 0) toBase1 sc₁
      ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C) T₁
      (Ideal.Quotient.mk (combIdeal1 C) yZero)
      (fun c ↦ by
        change Ideal.Quotient.mk (combIdeal1 C) (truncToBase P 0 (truncMap MvPolynomial.C 0 c)) =
          Ideal.Quotient.mk (combIdeal1 C) (MvPolynomial.C (truncToBase k 0 c))
        rw [truncToBase_truncMap])
      (by
        change Ideal.Quotient.mk (combIdeal1 C) (truncToBase P 0 (truncC P 0 yZero)) = _
        rw [truncToBase_truncC]) q
  let fromBase0 : Q₀_base →+* Q₀0 :=
    Ideal.quotientMap (I := combIdeal0 C) I₀0 (truncC P 0)
      (show combIdeal0 C ≤ _ from by rw [hI₀_0]; exact Ideal.le_comap_map)
  let fromBase1 : Q₁_base →+* Q₁0 :=
    Ideal.quotientMap (I := combIdeal1 C) I₁0 (truncC P 0)
      (show combIdeal1 C ≤ _ from by rw [hI₁_0]; exact Ideal.le_comap_map)
  have hto_from0 : ∀ x, toBase0 (fromBase0 x) = x := fun x ↦ by
    induction x using Quotient.inductionOn with
    | h f =>
      change Ideal.Quotient.mk (combIdeal0 C) (truncToBase P 0 (truncC P 0 f)) =
        Ideal.Quotient.mk (combIdeal0 C) f
      rw [truncToBase_truncC]
  have hfrom_to0 : ∀ x, fromBase0 (toBase0 x) = x := fun x ↦ by
    induction x using Quotient.inductionOn with
    | h f =>
      change mk₀ (truncC P 0 (truncToBase P 0 f)) = mk₀ f
      rw [truncC_truncToBase_zero]
  have hto_from1 : ∀ x, toBase1 (fromBase1 x) = x := fun x ↦ by
    induction x using Quotient.inductionOn with
    | h f =>
      change Ideal.Quotient.mk (combIdeal1 C) (truncToBase P 0 (truncC P 0 f)) =
        Ideal.Quotient.mk (combIdeal1 C) f
      rw [truncToBase_truncC]
  have hfrom_to1 : ∀ x, fromBase1 (toBase1 x) = x := fun x ↦ by
    induction x using Quotient.inductionOn with
    | h f =>
      change mk₁ (truncC P 0 (truncToBase P 0 f)) = mk₁ f
      rw [truncC_truncToBase_zero]
  have hto0_inj : Function.Injective toBase0 := Function.LeftInverse.injective hfrom_to0
  have hto1_inj : Function.Injective toBase1 := Function.LeftInverse.injective hfrom_to1
  let b₀0 : Fin d → Q₀0 := fun i ↦ fromBase0 (b₀_base i)
  let b₁0 : Fin d → Q₁0 := fun i ↦ fromBase1 (b₁_base i)
  refine ⟨(b₀0, b₁0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [b₀0]; rw [hb₀_base0, map_one]
  · dsimp only [b₁0]; rw [hb₁_base0, map_one]
  · intro j; dsimp only [b₀0]; rw [hb₀_base1 j]; rfl
  · intro j; dsimp only [b₁0]; rw [hb₁_base1 j]; rfl
  · intro i; exact hto_from0 (b₀_base i)
  · intro i; exact hto_from1 (b₁_base i)
  · intro i
    have hI₀₁ : I₀₁_0 = Ideal.map (truncC L₁ 0)
        (Ideal.map (algebraMap P L₁) (combIdeal1 C)) := by
      dsimp only [I₀₁_0]
      rw [hI₁_0, Ideal.map_map, Ideal.map_map]
      congr 1
      exact RingHom.ext fun f ↦ truncMap_truncC (algebraMap P L₁) 0 f
    obtain ⟨f₀, f₁, hf₀, hf₁, hmem⟩ := hglue_base i
    dsimp only [b₀0, b₁0]
    rw [← hf₀, ← hf₁]
    change Ideal.Quotient.mk I₀₁_0 (truncMap (algebraMap P L₁) 0 (truncC P 0 f₁)) =
      Ideal.Quotient.mk I₀₁_0 (truncMap (algebraMap P L₁) 0 (truncC P 0 yZero)) ^
          (birkhoffWeight r s i) *
        Ideal.Quotient.mk I₀₁_0 (truncMap eGlue.toRingHom 0 (truncMap (algebraMap P L₀) 0
          (truncC P 0 f₀)))
    rw [truncMap_truncC, truncMap_truncC, truncMap_truncC, truncMap_truncC,
      ← map_pow, ← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← map_sub, hI₀₁]
    exact Ideal.mem_map_of_mem (truncC L₁ 0) hmem
  · intro x
    obtain ⟨p, hp, hpu⟩ := hfree0_base (toBase0 x)
    refine ⟨fun i ↦ (p i).map (truncC k 0), hto0_inj ?_, fun p' hp' ↦ ?_⟩
    · simp only [map_sum, map_mul]
      have hcomp : (truncToBase k 0).comp (truncC k 0) = RingHom.id k :=
        RingHom.ext fun a ↦ truncToBase_truncC 0 a
      have hsum : ∀ i, toBase0 (evT₀ ((p i).map (truncC k 0))) * toBase0 (b₀0 i) =
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal0 C) xLast) (p i) * b₀_base i := fun i ↦ by
        rw [htoBase0_ev, Polynomial.map_map, hcomp, Polynomial.map_id, hto_from0]
      rw [hp]
      exact Finset.sum_congr rfl fun i _ ↦ (hsum i).symm
    · have h1 := congrArg toBase0 hp'
      simp only [map_sum, map_mul] at h1
      have h1' : toBase0 x = ∑ i : Fin d,
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal0 C) xLast) ((p' i).map (truncToBase k 0)) *
            b₀_base i := by
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [htoBase0_ev, hto_from0]
      have h2 := hpu (fun i ↦ (p' i).map (truncToBase k 0)) h1'
      funext i
      have hi := congrArg (Polynomial.map (truncC k 0)) (congrFun h2 i)
      rw [Polynomial.map_map] at hi
      have hcomp : (truncC k 0).comp (truncToBase k 0) = RingHom.id (TruncPoly k 0) :=
        RingHom.ext fun c ↦ truncC_truncToBase_zero c
      simpa only [hcomp, Polynomial.map_id] using hi
  · intro y
    obtain ⟨q, hq, hqu⟩ := hfree1_base (toBase1 y)
    refine ⟨fun i ↦ (q i).map (truncC k 0), hto1_inj ?_, fun q' hq' ↦ ?_⟩
    · simp only [map_sum, map_mul]
      have hcomp : (truncToBase k 0).comp (truncC k 0) = RingHom.id k :=
        RingHom.ext fun a ↦ truncToBase_truncC 0 a
      have hsum : ∀ i, toBase1 (evT₁ ((q i).map (truncC k 0))) * toBase1 (b₁0 i) =
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal1 C) yZero) (q i) * b₁_base i := fun i ↦ by
        rw [htoBase1_ev, Polynomial.map_map, hcomp, Polynomial.map_id, hto_from1]
      rw [hq]
      exact Finset.sum_congr rfl fun i _ ↦ (hsum i).symm
    · have h1 := congrArg toBase1 hq'
      simp only [map_sum, map_mul] at h1
      have h1' : toBase1 y = ∑ i : Fin d,
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal1 C) yZero) ((q' i).map (truncToBase k 0)) *
            b₁_base i := by
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [htoBase1_ev, hto_from1]
      have h2 := hqu (fun i ↦ (q' i).map (truncToBase k 0)) h1'
      funext i
      have hi := congrArg (Polynomial.map (truncC k 0)) (congrFun h2 i)
      rw [Polynomial.map_map] at hi
      have hcomp : (truncC k 0).comp (truncToBase k 0) = RingHom.id (TruncPoly k 0) :=
        RingHom.ext fun c ↦ truncC_truncToBase_zero c
      simpa only [hcomp, Polynomial.map_id] using hi

private theorem exists_birkhoffTower_powerSeriesConst {k : Type*} [Field k] [IsAlgClosed k]
    {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s)
    (I₀ I₁ : ∀ n : ℕ, Ideal (TruncPoly (MvPolynomial (Fin r) k) n))
    (hI₀_0 : I₀ 0 = Ideal.map (truncC (MvPolynomial (Fin r) k) 0) (combIdeal0 C))
    (hI₁_0 : I₁ 0 = Ideal.map (truncC (MvPolynomial (Fin r) k) 0) (combIdeal1 C))
    (hI₀_proj : ∀ n : ℕ, Ideal.map (truncProj (MvPolynomial (Fin r) k) n) (I₀ (n + 1)) = I₀ n)
    (hI₁_proj : ∀ n : ℕ, Ideal.map (truncProj (MvPolynomial (Fin r) k) n) (I₁ (n + 1)) = I₁ n)
    (hI₀_base : ∀ n : ℕ, Ideal.map (truncToBase (MvPolynomial (Fin r) k) n) (I₀ n) = combIdeal0 C)
    (hI₁_base : ∀ n : ℕ, Ideal.map (truncToBase (MvPolynomial (Fin r) k) n) (I₁ n) = combIdeal1 C)
    (hexact0 : ∀ (n : ℕ) (a : MvPolynomial (Fin r) k),
      truncEps (MvPolynomial (Fin r) k) (n + 1) ^ (n + 1) *
        truncC (MvPolynomial (Fin r) k) (n + 1) a ∈ I₀ (n + 1) ↔ a ∈ combIdeal0 C)
    (hexact1 : ∀ (n : ℕ) (a : MvPolynomial (Fin r) k),
      truncEps (MvPolynomial (Fin r) k) (n + 1) ^ (n + 1) *
        truncC (MvPolynomial (Fin r) k) (n + 1) a ∈ I₁ (n + 1) ↔ a ∈ combIdeal1 C)
    (hglue : ∀ n : ℕ,
      Ideal.map (truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom n)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) n) (I₀ n)) =
      Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))) n) (I₁ n))
    (b₀_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal0 C)
    (b₁_base : Fin (khoslaDegree r s) → MvPolynomial (Fin r) k ⧸ combIdeal1 C)
    (hb₀_base0 : b₀_base ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hb₁_base0 : b₁_base ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hb₀_base1 : ∀ j : Fin (r - 1),
      b₀_base ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩))
    (hb₁_base1 : ∀ j : Fin (r - 1),
      b₁_base ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
        Ideal.Quotient.mk (combIdeal1 C)
          (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))
    (hfree0_base : ∀ x : MvPolynomial (Fin r) k ⧸ combIdeal0 C,
      ∃! p : Fin (khoslaDegree r s) → k[X],
        x = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal0 C)
              (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) (p i) * b₀_base i)
    (hfree1_base : ∀ x : MvPolynomial (Fin r) k ⧸ combIdeal1 C,
      ∃! p : Fin (khoslaDegree r s) → k[X],
        x = ∑ i : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
            (Ideal.Quotient.mk (combIdeal1 C)
              (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)))) (p i) * b₁_base i)
    (hglue_base : ∀ i : Fin (khoslaDegree r s), ∃ (f₀ f₁ : MvPolynomial (Fin r) k),
      Ideal.Quotient.mk (combIdeal0 C) f₀ = b₀_base i ∧
      Ideal.Quotient.mk (combIdeal1 C) f₁ = b₁_base i ∧
      algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k)) f₁ -
        algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k))
            (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) ^ birkhoffWeight r s i *
          (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom
            (algebraMap (MvPolynomial (Fin r) k)
              (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
                MvPolynomial (Fin r) k)) f₀) ∈
        Ideal.map
          (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k)))
          (combIdeal1 C)) :
    ∃ (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
        (PowerSeries k)[X])
      (hc : IsBirkhoffConst r s c)
      (b₀1 : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) 1 ⧸ I₀ 1),
      b₀1 ⟨0, khoslaDegree_pos hr⟩ = 1 ∧
      (∀ j : Fin (r - 1),
        b₀1 ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega⟩ =
          Ideal.Quotient.mk (I₀ 1)
            (truncC (MvPolynomial (Fin r) k) 1
              (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩))) ∧
      (∀ x : TruncPoly (MvPolynomial (Fin r) k) 1 ⧸ I₀ 1,
        ∃! p : Fin (khoslaDegree r s) → (TruncPoly k 1)[X],
          x = ∑ i : Fin (khoslaDegree r s),
            Polynomial.eval₂RingHom
              ((Ideal.Quotient.mk (I₀ 1)).comp (truncMap MvPolynomial.C 1))
              (Ideal.Quotient.mk (I₀ 1)
                (truncC (MvPolynomial (Fin r) k) 1
                  (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))))
              (p i) * b₀1 i) ∧
      (∀ i j : Fin (khoslaDegree r s), b₀_base i * b₀_base j =
        ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom
          ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
          (Ideal.Quotient.mk (combIdeal0 C)
            (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr))))
          (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c i j l) * b₀_base l) ∧
      (∀ i j : Fin (khoslaDegree r s), b₁_base i * b₁_base j =
        ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom
          ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
          (Ideal.Quotient.mk (combIdeal1 C)
            (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))))
          (birkhoffRevConst (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c) i j l) *
            b₁_base l) ∧
      (∀ i j : Fin (khoslaDegree r s), b₀1 i * b₀1 j =
        ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom
          ((Ideal.Quotient.mk (I₀ 1)).comp (truncMap MvPolynomial.C 1))
          (Ideal.Quotient.mk (I₀ 1)
            (truncC (MvPolynomial (Fin r) k) 1
              (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))))
          (birkhoffMapConst (powerSeriesToTrunc k 1) c i j l) * b₀1 l) := by
  let d := khoslaDegree r s
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let L₀ := Localization.Away xLast
  let L₁ := Localization.Away yZero
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  let I₀₁ : ∀ n : ℕ, Ideal (TruncPoly L₁ n) := fun n ↦
    Ideal.map (truncMap (algebraMap P L₁) n) (I₁ n)
  let Q₀ : ℕ → Type _ := fun n ↦ TruncPoly P n ⧸ I₀ n
  let Q₁ : ℕ → Type _ := fun n ↦ TruncPoly P n ⧸ I₁ n
  let mk₀ : ∀ n, TruncPoly P n →+* Q₀ n := fun n ↦ Ideal.Quotient.mk (I₀ n)
  let mk₁ : ∀ n, TruncPoly P n →+* Q₁ n := fun n ↦ Ideal.Quotient.mk (I₁ n)
  let sc₀ : ∀ n, TruncPoly k n →+* Q₀ n := fun n ↦ (mk₀ n).comp (truncMap MvPolynomial.C n)
  let sc₁ : ∀ n, TruncPoly k n →+* Q₁ n := fun n ↦ (mk₁ n).comp (truncMap MvPolynomial.C n)
  let T₀ : ∀ n, Q₀ n := fun n ↦ mk₀ n (truncC P n xLast)
  let T₁ : ∀ n, Q₁ n := fun n ↦ mk₁ n (truncC P n yZero)
  let evT₀ : ∀ n, (TruncPoly k n)[X] →+* Q₀ n := fun n ↦ Polynomial.eval₂RingHom (sc₀ n) (T₀ n)
  let evT₁ : ∀ n, (TruncPoly k n)[X] →+* Q₁ n := fun n ↦ Polynomial.eval₂RingHom (sc₁ n) (T₁ n)
  let π₀ : ∀ n, Q₀ (n + 1) →+* Q₀ n := fun n ↦
    Ideal.quotientMap (I := I₀ (n + 1)) (I₀ n) (truncProj P n)
      (show I₀ (n + 1) ≤ _ from by rw [← hI₀_proj n]; exact Ideal.le_comap_map)
  let loc₁ : ∀ n, Q₁ n →+* (TruncPoly L₁ n ⧸ I₀₁ n) := fun n ↦
    Ideal.quotientMap (I := I₁ n) (I₀₁ n) (truncMap (algebraMap P L₁) n) Ideal.le_comap_map
  let glue₀ : ∀ n, Q₀ n →+* (TruncPoly L₁ n ⧸ I₀₁ n) := fun n ↦
    Ideal.quotientMap (I := I₀ n) (I₀₁ n)
      ((truncMap eGlue.toRingHom n).comp (truncMap (algebraMap P L₀) n))
      (show I₀ n ≤ _ from by
        have hEq : Ideal.map
            ((truncMap eGlue.toRingHom n).comp (truncMap (algebraMap P L₀) n)) (I₀ n) =
            I₀₁ n := by rw [← Ideal.map_map]; exact hglue n
        rw [← hEq]; exact Ideal.le_comap_map)
  have hT_inv : ∀ n, glue₀ n (T₀ n) * loc₁ n (T₁ n) = 1 := fun n ↦ by
    change Ideal.Quotient.mk (I₀₁ n) (truncMap eGlue.toRingHom n
        (truncMap (algebraMap P L₀) n (truncC P n xLast))) *
      Ideal.Quotient.mk (I₀₁ n) (truncMap (algebraMap P L₁) n (truncC P n yZero)) = 1
    rw [truncMap_truncC, truncMap_truncC, truncMap_truncC, ← map_mul, ← map_mul]
    have hlast : eGlue.toRingHom (algebraMap P L₀ xLast) = IsLocalization.Away.invSelf yZero := by
      have h := chartGlueEquiv_X k hr1 (chart0Last hr1)
      have hnot : ¬ ((chart0Last hr1).val + 1 < r) := by change ¬ (r - 1 + 1 < r); omega
      simp only [hnot, ↓reduceDIte] at h
      exact h
    rw [hlast, mul_comm, IsLocalization.Away.mul_invSelf, map_one, map_one]
  let toBase0 : Q₀ 0 →+* P ⧸ combIdeal0 C :=
    Ideal.quotientMap (I := I₀ 0) (combIdeal0 C) (truncToBase P 0)
      (show I₀ 0 ≤ _ from by rw [← hI₀_base 0]; exact Ideal.le_comap_map)
  let toBase1 : Q₁ 0 →+* P ⧸ combIdeal1 C :=
    Ideal.quotientMap (I := I₁ 0) (combIdeal1 C) (truncToBase P 0)
      (show I₁ 0 ≤ _ from by rw [← hI₁_base 0]; exact Ideal.le_comap_map)
  have htoBase0_ev : ∀ q : (TruncPoly k 0)[X],
      toBase0 (evT₀ 0 q) = Polynomial.eval₂RingHom
        ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal0 C) xLast) (q.map (truncToBase k 0)) := fun q ↦
    eval₂_hom_eq (truncToBase k 0) toBase0 (sc₀ 0)
      ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C) (T₀ 0)
      (Ideal.Quotient.mk (combIdeal0 C) xLast)
      (fun c ↦ by
        change Ideal.Quotient.mk (combIdeal0 C) (truncToBase P 0 (truncMap MvPolynomial.C 0 c)) =
          Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.C (truncToBase k 0 c))
        rw [truncToBase_truncMap])
      (by
        change Ideal.Quotient.mk (combIdeal0 C) (truncToBase P 0 (truncC P 0 xLast)) = _
        rw [truncToBase_truncC]) q
  have htoBase1_ev : ∀ q : (TruncPoly k 0)[X],
      toBase1 (evT₁ 0 q) = Polynomial.eval₂RingHom
        ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal1 C) yZero) (q.map (truncToBase k 0)) := fun q ↦
    eval₂_hom_eq (truncToBase k 0) toBase1 (sc₁ 0)
      ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C) (T₁ 0)
      (Ideal.Quotient.mk (combIdeal1 C) yZero)
      (fun c ↦ by
        change Ideal.Quotient.mk (combIdeal1 C) (truncToBase P 0 (truncMap MvPolynomial.C 0 c)) =
          Ideal.Quotient.mk (combIdeal1 C) (MvPolynomial.C (truncToBase k 0 c))
        rw [truncToBase_truncMap])
      (by
        change Ideal.Quotient.mk (combIdeal1 C) (truncToBase P 0 (truncC P 0 yZero)) = _
        rw [truncToBase_truncC]) q
  have hbase_pair := exists_birkhoffTower_zero hr C (I₀ 0) (I₁ 0) hI₀_0 hI₁_0
    (hI₀_base 0) (hI₁_base 0) (hglue 0) b₀_base b₁_base hb₀_base0 hb₁_base0
    hb₀_base1 hb₁_base1 hfree0_base hfree1_base hglue_base
  have hstep_pair : ∀ (n : ℕ) (B : (Fin d → Q₀ n) × (Fin d → Q₁ n)),
      IsGoodTowerBasis hr C n (I₀ n) (I₁ n) (hI₀_base n) (hI₁_base n) (hglue n)
        b₀_base b₁_base B.1 B.2 →
      ∃ B' : (Fin d → Q₀ (n + 1)) × (Fin d → Q₁ (n + 1)),
        IsGoodTowerBasis hr C (n + 1) (I₀ (n + 1)) (I₁ (n + 1))
          (hI₀_base (n + 1)) (hI₁_base (n + 1)) (hglue (n + 1)) b₀_base b₁_base B'.1 B'.2 ∧
        (∀ i, π₀ n (B'.1 i) = B.1 i) := by
    intro n ⟨b₀n, b₁n⟩ hgn
    obtain ⟨b₀', b₁', hg', hproj0, _⟩ :=
      exists_birkhoffTower_step hr C n (I₀ n) (I₁ n) (I₀ (n + 1)) (I₁ (n + 1))
        (hI₀_proj n) (hI₁_proj n) (hI₀_base n) (hI₁_base n) (hI₀_base (n + 1)) (hI₁_base (n + 1))
        (hexact0 n) (hexact1 n) (hglue n) (hglue (n + 1))
        b₀_base b₁_base hfree0_base hfree1_base b₀n b₁n hgn
    exact ⟨(b₀', b₁'), hg', hproj0⟩
  let TowerType : ℕ → Type _ := fun n ↦
    { B : (Fin d → Q₀ n) × (Fin d → Q₁ n) //
      IsGoodTowerBasis hr C n (I₀ n) (I₁ n) (hI₀_base n) (hI₁_base n) (hglue n)
        b₀_base b₁_base B.1 B.2 }
  let seq : ∀ n : ℕ, TowerType n :=
    Nat.rec
      ⟨Classical.choose hbase_pair, Classical.choose_spec hbase_pair⟩
      (fun n prev ↦
        ⟨Classical.choose (hstep_pair n prev.1 prev.2),
         (Classical.choose_spec (hstep_pair n prev.1 prev.2)).1⟩)
  let b₀ : ∀ n, Fin d → Q₀ n := fun n ↦ (seq n).1.1
  let b₁ : ∀ n, Fin d → Q₁ n := fun n ↦ (seq n).1.2
  have hgood : ∀ n, IsGoodTowerBasis hr C n (I₀ n) (I₁ n) (hI₀_base n) (hI₁_base n) (hglue n)
      b₀_base b₁_base (b₀ n) (b₁ n) := fun n ↦ (seq n).2
  have hb₀_proj : ∀ n i, π₀ n (b₀ (n + 1) i) = b₀ n i := fun n i ↦
    (Classical.choose_spec (hstep_pair n (seq n).1 (seq n).2)).2 i
  have hcn_ex : ∀ n (i j : Fin d), ∃ p : Fin d → (TruncPoly k n)[X],
      b₀ n i * b₀ n j = ∑ l : Fin d, evT₀ n (p l) * b₀ n l := fun n i j ↦
    let ⟨p, hp, _⟩ := (hgood n).2.2.2.2.2.2.2.1 (b₀ n i * b₀ n j); ⟨p, hp⟩
  have hcn'_ex : ∀ n (i j : Fin d), ∃ q : Fin d → (TruncPoly k n)[X],
      b₁ n i * b₁ n j = ∑ l : Fin d, evT₁ n (q l) * b₁ n l := fun n i j ↦
    let ⟨q, hq, _⟩ := (hgood n).2.2.2.2.2.2.2.2 (b₁ n i * b₁ n j); ⟨q, hq⟩
  choose c_n hc_n using hcn_ex
  choose c'_n hc'_n using hcn'_ex
  have hloc₁_inj : ∀ n, Function.Injective (loc₁ n) := fun n ↦
    birkhoffTower_loc1_inj n yZero (I₁ n) (b₁ n) (hgood n).2.2.2.2.2.2.2.2
  have hglue_sc : ∀ n (c : TruncPoly k n), glue₀ n (sc₀ n c) = loc₁ n (sc₁ n c) := fun n c ↦ by
    change Ideal.Quotient.mk (I₀₁ n) (truncMap eGlue.toRingHom n (truncMap (algebraMap P L₀) n
        (truncMap MvPolynomial.C n c))) =
      Ideal.Quotient.mk (I₀₁ n) (truncMap (algebraMap P L₁) n (truncMap MvPolynomial.C n c))
    rw [← truncMap_comp, ← truncMap_comp, ← truncMap_comp]
    have hEq : (eGlue.toRingHom.comp (algebraMap P L₀)).comp MvPolynomial.C =
        (algebraMap P L₁).comp MvPolynomial.C :=
      RingHom.ext fun a ↦ (chartGlueEquiv k hr1).commutes a
    rw [hEq]
  have hdeg_rev : ∀ n i j l,
      (birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l → c_n n i j l = 0) ∧
      (birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j →
        (c_n n i j l).natDegree ≤
          birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) ∧
      c'_n n i j l = birkhoffRevConst (c_n n) i j l := fun n ↦
    birkhoffTower_deg_rev (sc₀ n) (sc₁ n) (T₀ n) (T₁ n) (glue₀ n) (loc₁ n)
      (hloc₁_inj n) (hT_inv n) (hglue_sc n) (b₀ n) (b₁ n)
      (hgood n).2.2.2.2.2.2.1 (hgood n).2.2.2.2.2.2.2.2 (c_n n) (c'_n n) (hc_n n) (hc'_n n)
  have hc_n_const : ∀ n, IsBirkhoffConst r s (c_n n) := fun n ↦
    birkhoffTower_isBirkhoffConst hr (sc₀ n) (T₀ n) (b₀ n) (hgood n).1
      (hgood n).2.2.2.2.2.2.2.1 (c_n n) (hc_n n)
      (fun i j l ↦ ⟨(hdeg_rev n i j l).1, (hdeg_rev n i j l).2.1⟩)
  have hc_compat : ∀ n i j l, (c_n (n + 1) i j l).map (truncProj k n) = c_n n i j l := by
    intro n i j
    have hπ_ev : ∀ p : (TruncPoly k (n + 1))[X],
        π₀ n (evT₀ (n + 1) p) = evT₀ n (p.map (truncProj k n)) := fun p ↦
      eval₂_hom_eq (truncProj k n) (π₀ n) (sc₀ (n + 1)) (sc₀ n) (T₀ (n + 1)) (T₀ n)
        (fun c ↦ by
          change mk₀ n (truncProj P n (truncMap MvPolynomial.C (n + 1) c)) =
            mk₀ n (truncMap MvPolynomial.C n (truncProj k n c))
          rw [truncProj_truncMap]) rfl p
    have h1 := congrArg (π₀ n) (hc_n (n + 1) i j)
    rw [map_mul, map_sum] at h1
    have h1' : b₀ n i * b₀ n j =
        ∑ l : Fin d, evT₀ n ((c_n (n + 1) i j l).map (truncProj k n)) * b₀ n l := by
      rw [← hb₀_proj n i, ← hb₀_proj n j, h1]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, hb₀_proj n l, hπ_ev]
    obtain ⟨_, _, hu⟩ := (hgood n).2.2.2.2.2.2.2.1 (b₀ n i * b₀ n j)
    exact fun l ↦ congrFun ((hu _ h1').trans (hu _ (hc_n n i j)).symm) l
  obtain ⟨c, hc, hc_trunc⟩ := exists_powerSeries_birkhoffConst_of_compat c_n hc_n_const hc_compat
  have hc_base_eq : birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c =
      birkhoffMapConst (truncToBase k 0) (c_n 0) := by
    funext i j l
    rw [birkhoffMapConst_apply, birkhoffMapConst_apply, ← hc_trunc i j l 0,
      Polynomial.map_map, truncToBase_comp_powerSeriesToTrunc]
  have hmul0_base : ∀ i j : Fin d, b₀_base i * b₀_base j =
      ∑ l : Fin d, Polynomial.eval₂RingHom
        ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal0 C) xLast)
        (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c i j l) * b₀_base l := by
    intro i j
    rw [hc_base_eq]
    have hb0_to : ∀ l, toBase0 (b₀ 0 l) = b₀_base l := (hgood 0).2.2.2.2.1
    have h1 := congrArg toBase0 (hc_n 0 i j)
    rw [map_mul, map_sum, hb0_to i, hb0_to j] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, hb0_to l, htoBase0_ev]
    rfl
  have hmul1_base : ∀ i j : Fin d, b₁_base i * b₁_base j =
      ∑ l : Fin d, Polynomial.eval₂RingHom
        ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
        (Ideal.Quotient.mk (combIdeal1 C) yZero)
        (birkhoffRevConst (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c) i j l) *
          b₁_base l := by
    intro i j
    have hrev_eq : ∀ l,
        birkhoffRevConst (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c) i j l =
          (c'_n 0 i j l).map (truncToBase k 0) := fun l ↦ by
      rw [hc_base_eq, birkhoffRevConst_map, birkhoffMapConst_apply, (hdeg_rev 0 i j l).2.2]
    have hb1_to : ∀ l, toBase1 (b₁ 0 l) = b₁_base l := (hgood 0).2.2.2.2.2.1
    have h1 := congrArg toBase1 (hc'_n 0 i j)
    rw [map_mul, map_sum, hb1_to i, hb1_to j] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, hb1_to l, hrev_eq l, htoBase1_ev]
  have hmul0_first : ∀ i j : Fin d, b₀ 1 i * b₀ 1 j =
      ∑ l : Fin d, evT₀ 1 (birkhoffMapConst (powerSeriesToTrunc k 1) c i j l) * b₀ 1 l := by
    intro i j
    simp only [birkhoffMapConst_apply, hc_trunc _ _ _ 1]
    exact hc_n 1 i j
  exact ⟨c, hc, b₀ 1, (hgood 1).1, (hgood 1).2.2.1, (hgood 1).2.2.2.2.2.2.2.1,
    hmul0_base, hmul1_base, hmul0_first⟩

/-- **Formal power-series Birkhoff--Grothendieck deformation of an aligned rational comb**:
over an algebraically closed field `k` of characteristic `0`, for any `hr : 2 ≤ r` and
`C : RationalComb k r s`, there exist formal power-series Birkhoff structure constants
`c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
(PowerSeries k)[X]` satisfying `IsBirkhoffConst r s c`, together with:
- special-fiber chart ring equivalences `e0Base` and `e1Base` at `PowerSeries.constantCoeff`
  onto `MvPolynomial (Fin r) k ⧸ combIdeal0 C` and `MvPolynomial (Fin r) k ⧸ combIdeal1 C`
  matching the standard affine coordinates and `k`-scalars;
- a first-order chart ideal `I₀1` of `TruncPoly (MvPolynomial (Fin r) k) 1` reducing to
  `combIdeal0 C`, carrying the first-order node-smoothing equation at every node `(i, j)`, and
  equipped with a ring equivalence `e0First` from `BirkhoffAlg` at `powerSeriesToTrunc k 1` onto
  `TruncPoly (MvPolynomial (Fin r) k) 1 ⧸ I₀1` matching the standard affine coordinates and
  `TruncPoly k 1`-scalars;
- a square minor of `birkhoffQuadMat hr hc` of size
  `min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)` whose determinant has
  nonzero constant term in `k`. -/
theorem exists_birkhoffPowerSeries_deform {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s) :
    ∃ (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
        (PowerSeries k)[X])
      (hc : IsBirkhoffConst r s c)
      (I₀1 : Ideal (TruncPoly (MvPolynomial (Fin r) k) 1))
      (e0Base : BirkhoffAlg hr (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c)
        (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc) ≃+*
        (MvPolynomial (Fin r) k ⧸ combIdeal0 C))
      (e1Base : BirkhoffAlg hr
        (birkhoffRevConst (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c))
        (IsBirkhoffConst.rev (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc)) ≃+*
        (MvPolynomial (Fin r) k ⧸ combIdeal1 C))
      (e0First : BirkhoffAlg hr (birkhoffMapConst (powerSeriesToTrunc k 1) c)
        (IsBirkhoffConst.map (powerSeriesToTrunc k 1) hc) ≃+*
        (TruncPoly (MvPolynomial (Fin r) k) 1 ⧸ I₀1))
      (rows : Fin (min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)) →
        Sym2 (Fin (r + 1)))
      (cols : Fin (min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)) →
        BirkhoffSec2Idx r s),
      Ideal.map (truncToBase (MvPolynomial (Fin r) k) 1) I₀1 = combIdeal0 C ∧
      (∀ (i : Fin s) (j : Fin (r + 2)),
        ∃ (h : TruncPoly (Localization.Away (sNode0 hr C i j)) 1)
          (q : Localization.Away (sNode0 hr C i j)),
          h ∈ Ideal.map (truncMap
            (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i j))) 1) I₀1 ∧
          h = truncC (Localization.Away (sNode0 hr C i j)) 1
                (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i j))
                  (nodeA0 hr C i j * nodeB0 hr C i j)) +
            truncEps (Localization.Away (sNode0 hr C i j)) 1 *
              truncC (Localization.Away (sNode0 hr C i j)) 1 q ∧
          evNodePt0 hr C i j q = 1) ∧
      (e0Base (birkhoffT hr (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc)) =
          Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr))) ∧
        (∀ j : Fin (r - 1),
          e0Base (birkhoffGen hr (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc)
            ⟨j.val + 1, by
              change j.val + 1 < r * s + r
              have := j.isLt; have := Nat.zero_le (r * s); omega⟩) =
          Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩)) ∧
        (∀ a : k, e0Base (algebraMap k _ a) =
          Ideal.Quotient.mk (combIdeal0 C) (MvPolynomial.C a))) ∧
      (e1Base (birkhoffT hr
          (IsBirkhoffConst.rev (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc))) =
          Ideal.Quotient.mk (combIdeal1 C) (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) ∧
        (∀ j : Fin (r - 1),
          e1Base (birkhoffGen hr
            (IsBirkhoffConst.rev (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc))
            ⟨j.val + 1, by
              change j.val + 1 < r * s + r
              have := j.isLt; have := Nat.zero_le (r * s); omega⟩) =
          Ideal.Quotient.mk (combIdeal1 C)
            (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩)) ∧
        (∀ a : k, e1Base (algebraMap k _ a) =
          Ideal.Quotient.mk (combIdeal1 C) (MvPolynomial.C a))) ∧
      (e0First (birkhoffT hr (IsBirkhoffConst.map (powerSeriesToTrunc k 1) hc)) =
          Ideal.Quotient.mk I₀1
            (truncC (MvPolynomial (Fin r) k) 1
              (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))) ∧
        (∀ j : Fin (r - 1),
          e0First (birkhoffGen hr (IsBirkhoffConst.map (powerSeriesToTrunc k 1) hc)
            ⟨j.val + 1, by
              change j.val + 1 < r * s + r
              have := j.isLt; have := Nat.zero_le (r * s); omega⟩) =
          Ideal.Quotient.mk I₀1
            (truncC (MvPolynomial (Fin r) k) 1
              (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩))) ∧
        (∀ a : TruncPoly k 1,
          e0First (algebraMap (TruncPoly k 1) _ a) =
            Ideal.Quotient.mk I₀1 (truncMap MvPolynomial.C 1 a))) ∧
      PowerSeries.constantCoeff (R := k)
        (((birkhoffQuadMat hr hc).submatrix rows cols).det) ≠ 0 := by
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let P := MvPolynomial (Fin r) k
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  obtain ⟨I₀, I₁, hI₀_0, hI₁_0, hI₀_proj, hI₁_proj, hI₀_base, hI₁_base,
    hI₀_reg, hI₁_reg, hglue, hnode⟩ := exists_comb_flatDeformTower hr C
  have hexact0 : ∀ (n : ℕ) (a : P),
      truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) a ∈ I₀ (n + 1) ↔ a ∈ combIdeal0 C :=
    fun n a ↦ eps_pow_mul_mem_of_regSeqCover (combIdeal0 C) (coverElem0 hr C)
      (combIdeal0_sup_cover_eq_top hr C) (I₀ (n + 1)) (hI₀_base (n + 1)) (hI₀_reg (n + 1)) a
  have hexact1 : ∀ (n : ℕ) (a : P),
      truncEps P (n + 1) ^ (n + 1) * truncC P (n + 1) a ∈ I₁ (n + 1) ↔ a ∈ combIdeal1 C :=
    fun n a ↦ eps_pow_mul_mem_of_regSeqCover (combIdeal1 C) (coverElem1 hr C)
      (combIdeal1_sup_cover_eq_top hr C) (I₁ (n + 1)) (hI₁_base (n + 1)) (hI₁_reg (n + 1)) a
  obtain ⟨b_rat, b₀_base, b₁_base, ev₀_bar, hb_rat1, hb₀_base_ev, hev₀_aeval, hev₀_last,
    hb₀_base0, hb₁_base0, hb₀_base1, hb₁_base1, hfree0_base, hfree1_base, hglue_base⟩ :=
    exists_comb_specialFiberBasis hr C
  obtain ⟨c, hc, b₀1, hb₀1_0, hb₀1_1, hfree0_1, hmul0_base, hmul1_base, hmul0_first⟩ :=
    exists_birkhoffTower_powerSeriesConst hr C I₀ I₁ hI₀_0 hI₁_0 hI₀_proj hI₁_proj
      hI₀_base hI₁_base hexact0 hexact1 hglue b₀_base b₁_base hb₀_base0 hb₁_base0
      hb₀_base1 hb₁_base1 hfree0_base hfree1_base hglue_base
  let sc₀1 : TruncPoly k 1 →+* TruncPoly P 1 ⧸ I₀ 1 :=
    (Ideal.Quotient.mk (I₀ 1)).comp (truncMap MvPolynomial.C 1)
  let T₀1 : TruncPoly P 1 ⧸ I₀ 1 := Ideal.Quotient.mk (I₀ 1) (truncC P 1 xLast)
  let e0Base := birkhoffAlgEquivOfFreeBasis hr
    (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc)
    ((Ideal.Quotient.mk (combIdeal0 C)).comp MvPolynomial.C)
    (Ideal.Quotient.mk (combIdeal0 C) xLast) b₀_base hb₀_base0 hfree0_base hmul0_base
  let e1Base := birkhoffAlgEquivOfFreeBasis hr
    (IsBirkhoffConst.rev (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc))
    ((Ideal.Quotient.mk (combIdeal1 C)).comp MvPolynomial.C)
    (Ideal.Quotient.mk (combIdeal1 C) yZero) b₁_base hb₁_base0 hfree1_base hmul1_base
  let e0First := birkhoffAlgEquivOfFreeBasis hr
    (IsBirkhoffConst.map (powerSeriesToTrunc k 1) hc)
    sc₀1 T₀1 b₀1 hb₀1_0 hfree0_1 hmul0_first
  obtain ⟨rows, cols, hdet_ne⟩ := exists_birkhoffQuadMat_minor hr C hc b_rat hb_rat1 b₀_base
    ev₀_bar hb₀_base_ev hev₀_aeval hb₀_base0 hfree0_base hmul0_base hev₀_last
  refine ⟨c, hc, I₀ 1, e0Base, e1Base, e0First, rows, cols, hI₀_base 1, hnode,
    ⟨birkhoffAlgEquivOfFreeBasis_birkhoffT hr _ _ _ _ _ _ _,
     fun j ↦ (birkhoffAlgEquivOfFreeBasis_birkhoffGen hr _ _ _ _ _ _ _ _).trans (hb₀_base1 j),
     fun a ↦ birkhoffAlgEquivOfFreeBasis_algebraMap hr _ _ _ _ _ _ _ a⟩,
    ⟨birkhoffAlgEquivOfFreeBasis_birkhoffT hr _ _ _ _ _ _ _,
     fun j ↦ (birkhoffAlgEquivOfFreeBasis_birkhoffGen hr _ _ _ _ _ _ _ _).trans (hb₁_base1 j),
     fun a ↦ birkhoffAlgEquivOfFreeBasis_algebraMap hr _ _ _ _ _ _ _ a⟩,
    ⟨birkhoffAlgEquivOfFreeBasis_birkhoffT hr _ _ _ _ _ _ _,
     fun j ↦ (birkhoffAlgEquivOfFreeBasis_birkhoffGen hr _ _ _ _ _ _ _ _).trans (hb₀1_1 j),
     fun a ↦ birkhoffAlgEquivOfFreeBasis_algebraMap hr _ _ _ _ _ _ _ a⟩, hdet_ne⟩

end MainPowerSeriesDeformation

end AlgebraicGeometry
