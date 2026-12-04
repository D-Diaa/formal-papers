module

public import PaperLib.NumberTheory.ModularForms.LegendreFiberCount
public import PaperLib.NumberTheory.ModularForms.LevelHurwitzNumber
public import Mathlib.RingTheory.Polynomial.Dickson

import PaperLib.NumberTheory.ClassFieldHecke.DeuringExistence
import PaperLib.NumberTheory.ClassFieldHecke.EndomorphismOrder
import PaperLib.NumberTheory.ClassFieldHecke.HurwitzIdentity
import PaperLib.NumberTheory.ClassFieldHecke.IdealAction
import PaperLib.NumberTheory.ClassFieldHecke.IsogenyVolcano
import PaperLib.NumberTheory.LegendreSymbol.LegendreMoments
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Legendre Frobenius Trace Sums via Level-4 and Level-8 Hurwitz Class Numbers

This module identifies the Frechette–Ono–Papanikolas Dickson-polynomial sums of Legendre elliptic
Frobenius traces over $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ ($p$ an odd prime, $k \ge 4$ even)
with the Hurwitz class-number sums appearing in the level-$4$ and level-$8$ Eichler–Selberg trace
formulas (`ModularForm.sum_dickson_freyCurve_four` and
`ModularForm.sum_dickson_freyCurve_sq_eight`).
-/

public noncomputable section

open Finset Polynomial TauCeti WeierstrassCurve WeierstrassCurve.Affine
open TauCeti.BurnsideMass TauCeti.EndomorphismOrder TauCeti.IdealAction
open TauCeti.Isogeny TauCeti.IsogenyVolcano TauCeti.SchoofCount
open scoped BigOperators Polynomial

namespace ModularForm

/-! ### Section 1: Dickson Parity, Base Cases `p = 3`, and `ZMod p` Sum Reindexing -/

section DicksonAndReindexing

private lemma dickson_two_eval_neg {R : Type*} [CommRing R] (p x : R) (n : ℕ) :
    (dickson 2 p n).eval (-x) = (-1 : R) ^ n * (dickson 2 p n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [dickson_zero]
  | one => simp [dickson_one]
  | more m ih0 ih1 =>
    rw [dickson_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    rw [ih1, ih0, pow_add]
    norm_num
    ring

private lemma dickson_two_eval_neg_of_even {R : Type*} [CommRing R] (p x : R) {w : ℕ}
    (hw : Even w) :
    (dickson 2 p w).eval (-x) = (dickson 2 p w).eval x := by
  rw [dickson_two_eval_neg, hw.neg_one_pow, one_mul]

private lemma dickson_two_intCast_eval_complex (p : ℕ) (w : ℕ) (t : ℤ) :
    (((dickson 2 (p : ℤ) w).eval t : ℤ) : ℂ) =
      (dickson 2 (p : ℂ) w).eval (t : ℂ) := by
  have h := Polynomial.eval_intCast_map (Int.castRingHom ℂ) (dickson 2 (p : ℤ) w) t
  rw [Polynomial.map_dickson] at h
  simpa using h.symm

private lemma frobeniusTrace_freyCurve_three_two :
    (freyCurve (1 : ZMod 3) (-(2 : ZMod 3))).frobeniusTrace = 0 := by
  have hzero : ∀ x : ZMod 3, x * (x - 1) * (x - 2) = 0 := by decide
  have heq : ∀ q : ZMod 3 × ZMod 3,
      (freyCurve (1 : ZMod 3) (-(2 : ZMod 3))).toAffine.Equation q.1 q.2 ↔ q.2 = 0 := by
    rintro ⟨x, y⟩
    dsimp only
    rw [Affine.equation_iff, freyCurve_a₁, freyCurve_a₂, freyCurve_a₃, freyCurve_a₄, freyCurve_a₆]
    have hy : (y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + (-2 - 1) * x ^ 2 + -(1 * -2) * x + 0) ↔
        y ^ 2 = x * (x - 1) * (x - 2) := by
      constructor <;> intro h <;> linear_combination h
    rw [hy, hzero x, sq_eq_zero_iff]
  let eqv : {q : ZMod 3 × ZMod 3 //
      (freyCurve (1 : ZMod 3) (-(2 : ZMod 3))).toAffine.Equation q.1 q.2} ≃ ZMod 3 :=
    { toFun := fun q ↦ q.1.1
      invFun := fun x ↦ ⟨(x, 0), (heq (x, 0)).mpr rfl⟩
      left_inv := fun ⟨⟨x, y⟩, hq⟩ ↦ Subtype.ext (Prod.ext rfl ((heq (x, y)).mp hq).symm)
      right_inv := fun _ ↦ rfl }
  rw [frobeniusTrace_def, pointCount_def, Nat.card_congr eqv, Nat.card_zmod]
  norm_num

private lemma filter_traces_three :
    (Finset.Icc (-3 : ℤ) 3).filter (fun t ↦ t ^ 2 < 4 * (3 : ℤ)) =
      {-3, -2, -1, 0, 1, 2, 3} := by decide

private lemma sum_filter_traces_three (f : ℤ → ℚ) :
    (∑ t ∈ (Finset.Icc (-3 : ℤ) 3).filter (fun t ↦ t ^ 2 < 4 * (3 : ℤ)), f t) =
      f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 := by
  rw [filter_traces_three]
  iterate 6 (rw [Finset.sum_insert]; swap; · decide)
  rw [Finset.sum_singleton]
  ring

private lemma sum_dickson_freyCurve_four_three {k : ℕ} :
    ((∑ lam ∈ Finset.Icc (2 : ℕ) (3 - 1),
        (dickson 2 (3 : ℤ) (k - 2)).eval
          (freyCurve (1 : ZMod 3) (-(lam : ZMod 3))).frobeniusTrace : ℤ) : ℚ) =
      (2 : ℚ)⁻¹ *
        ∑ t ∈ (Finset.Icc (-(3 : ℤ)) (3 : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (3 : ℤ)),
          levelHurwitzClassNumber 4 (4 * (3 : ℤ) - t ^ 2).toNat *
            (((dickson 2 (3 : ℤ) (k - 2)).eval t : ℤ) : ℚ) := by
  have hIcc : Finset.Icc (2 : ℕ) (3 - 1) = {2} := by decide
  have h3 : levelHurwitzClassNumber 4 3 = 0 :=
    levelHurwitzClassNumber_eq_zero_of_four_dvd_of_mod_eight_three (dvd_refl 4) rfl
  have h11 : levelHurwitzClassNumber 4 11 = 0 :=
    levelHurwitzClassNumber_eq_zero_of_four_dvd_of_mod_eight_three (dvd_refl 4) rfl
  have h8 : levelHurwitzClassNumber 4 8 = 0 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, levelHurwitzClassNumber_four_mul_four (by decide),
      hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two (Or.inr rfl), mul_zero]
  have h12 : levelHurwitzClassNumber 4 12 = 2 := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, levelHurwitzClassNumber_four_mul_four (by decide),
      hurwitzClassNumber_three]
    norm_num
  have hn3 : (4 * (3 : ℤ) - (-3 : ℤ) ^ 2).toNat = 3 := by decide
  have hn2 : (4 * (3 : ℤ) - (-2 : ℤ) ^ 2).toNat = 8 := by decide
  have hn1 : (4 * (3 : ℤ) - (-1 : ℤ) ^ 2).toNat = 11 := by decide
  have hn0 : (4 * (3 : ℤ) - (0 : ℤ) ^ 2).toNat = 12 := by decide
  have hp1 : (4 * (3 : ℤ) - (1 : ℤ) ^ 2).toNat = 11 := by decide
  have hp2 : (4 * (3 : ℤ) - (2 : ℤ) ^ 2).toNat = 8 := by decide
  have hp3 : (4 * (3 : ℤ) - (3 : ℤ) ^ 2).toNat = 3 := by decide
  rw [hIcc, Finset.sum_singleton, show ((2 : ℕ) : ZMod 3) = 2 from rfl,
    frobeniusTrace_freyCurve_three_two, sum_filter_traces_three,
    hn3, hn2, hn1, hn0, hp1, hp2, hp3, h3, h8, h11, h12]
  ring

private lemma sum_dickson_freyCurve_sq_eight_three {k : ℕ} :
    ((∑ lam ∈ Finset.Icc (2 : ℕ) (3 - 2),
        (dickson 2 (3 : ℤ) (k - 2)).eval
          (freyCurve (1 : ZMod 3) (-((lam : ZMod 3) ^ 2))).frobeniusTrace : ℤ) : ℚ) =
      (2 : ℚ)⁻¹ *
        ∑ t ∈ (Finset.Icc (-(3 : ℤ)) (3 : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (3 : ℤ)),
          levelHurwitzClassNumber 8 (4 * (3 : ℤ) - t ^ 2).toNat *
            (((dickson 2 (3 : ℤ) (k - 2)).eval t : ℤ) : ℚ) := by
  have hIcc : Finset.Icc (2 : ℕ) (3 - 2) = ∅ := by decide
  have h3 : levelHurwitzClassNumber 8 3 = 0 :=
    levelHurwitzClassNumber_eq_zero_of_four_dvd_of_mod_eight_three ⟨2, rfl⟩ rfl
  have h11 : levelHurwitzClassNumber 8 11 = 0 :=
    levelHurwitzClassNumber_eq_zero_of_four_dvd_of_mod_eight_three ⟨2, rfl⟩ rfl
  have h8 : levelHurwitzClassNumber 8 8 = 0 := by
    change levelHurwitzClassNumber 8 (4 * 2) = 0
    rw [levelHurwitzClassNumber_eight_mul_four (by decide),
      levelHurwitzClassNumber_eq_zero_of_mod_four (Or.inr rfl), mul_zero]
  have h12 : levelHurwitzClassNumber 8 12 = 0 := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, levelHurwitzClassNumber_eight_mul_four (by decide),
      levelHurwitzClassNumber_two_of_mod_eight_three rfl, mul_zero]
  rw [hIcc, Finset.sum_empty, Int.cast_zero, sum_filter_traces_three]
  norm_num [h3, h11, h8, h12]

private def legClassOf4 {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (l : ↥(legSet4 (ZMod p))) : IsoClass (ZMod p) :=
  legClass h2 l.1 (Finset.mem_filter.mp l.2).2.1 (Finset.mem_filter.mp l.2).2.2

private def legClassOf8 {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (l : ↥(legSet8 (ZMod p))) : IsoClass (ZMod p) :=
  legClass h2 l.1 (Finset.mem_filter.mp l.2).2.1 (Finset.mem_filter.mp l.2).2.2.1

private lemma sum_Icc_two_sub_one_eq_sum_fiber4 {p : ℕ} [Fact p.Prime]
    [Fintype (IsoClass (ZMod p))] (hp2 : p ≠ 2) (h2 : (2 : ZMod p) ≠ 0) (g : ℤ → ℚ) :
    (∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1),
        g (freyCurve (1 : ZMod p) (-(lam : ZMod p))).frobeniusTrace) =
      ∑ c : IsoClass (ZMod p), (legendreFiber4 h2 c : ℚ) * g c.frobeniusTrace := by
  classical
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hbij :
      (∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1),
          g (freyCurve (1 : ZMod p) (-(lam : ZMod p))).frobeniusTrace) =
        ∑ l ∈ legSet4 (ZMod p), g (freyCurve (1 : ZMod p) (-l)).frobeniusTrace := by
    refine Finset.sum_nbij' (fun lam : ℕ ↦ (lam : ZMod p)) (fun l : ZMod p ↦ l.val)
      (fun lam hlam ↦ ?_) (fun l hl ↦ ?_) (fun lam hlam ↦ ?_)
      (fun l _ ↦ ZMod.natCast_zmod_val l) (fun _ _ ↦ rfl)
    · obtain ⟨_, hhi⟩ := Finset.mem_Icc.mp hlam
      have hval : ((lam : ZMod p)).val = lam := ZMod.val_natCast_of_lt (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
      · rw [h0, ZMod.val_zero] at hval; omega
      · rw [h1, ZMod.val_one p] at hval; omega
    · obtain ⟨hl0, hl1⟩ := (Finset.mem_filter.mp hl).2
      have hlt : l.val < p := l.val_lt
      have hv0 : l.val ≠ 0 := fun h ↦ hl0 (by rw [← ZMod.natCast_zmod_val l, h, Nat.cast_zero])
      have hv1 : l.val ≠ 1 := fun h ↦ hl1 (by rw [← ZMod.natCast_zmod_val l, h, Nat.cast_one])
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨_, hhi⟩ := Finset.mem_Icc.mp hlam
      exact ZMod.val_natCast_of_lt (by omega)
  rw [hbij, ← Finset.sum_attach (legSet4 (ZMod p))]
  have htr : ∀ l : ↥(legSet4 (ZMod p)),
      g (freyCurve (1 : ZMod p) (-l.1)).frobeniusTrace =
        g (legClassOf4 h2 l).frobeniusTrace :=
    fun l ↦ congrArg g (legClass_frobeniusTrace h2 l.1 _ _).symm
  simp_rw [htr]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (IsoClass (ZMod p))))
    (g := legClassOf4 h2) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconst : ∀ l ∈ (legSet4 (ZMod p)).attach.filter (fun l ↦ legClassOf4 h2 l = c),
      g (legClassOf4 h2 l).frobeniusTrace = g c.frobeniusTrace :=
    fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard :
      ((legSet4 (ZMod p)).attach.filter (fun l ↦ legClassOf4 h2 l = c)).card =
        legendreFiber4 h2 c := by
    rw [legendreFiber4, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  exact_mod_cast hcard

private lemma sum_Icc_two_sub_two_sq_eq_sum_fiber8 {p : ℕ} [Fact p.Prime]
    [Fintype (IsoClass (ZMod p))] (hp5 : 5 ≤ p) (h2 : (2 : ZMod p) ≠ 0) (g : ℤ → ℚ) :
    (∑ lam ∈ Finset.Icc (2 : ℕ) (p - 2),
        g (freyCurve (1 : ZMod p) (-((lam : ZMod p) ^ 2))).frobeniusTrace) =
      2 * ∑ c : IsoClass (ZMod p), (legendreFiber8 h2 c : ℚ) * g c.frobeniusTrace := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Fact (1 < p) := ⟨by omega⟩
  have hneg1_val : (-1 : ZMod p).val = p - 1 := by
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 :=
      eq_neg_iff_add_eq_zero.mpr <| by
        have h1 : (((p - 1) + 1 : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
        rw [← h1, show p - 1 + 1 = p by omega, ZMod.natCast_self]
    rw [← hcast]
    exact ZMod.val_natCast_of_lt (by omega)
  let U : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1
  have hbij :
      (∑ lam ∈ Finset.Icc (2 : ℕ) (p - 2),
          g (freyCurve (1 : ZMod p) (-((lam : ZMod p) ^ 2))).frobeniusTrace) =
        ∑ x ∈ U, g (freyCurve (1 : ZMod p) (-(x ^ 2))).frobeniusTrace := by
    refine Finset.sum_nbij' (fun lam : ℕ ↦ (lam : ZMod p)) (fun x : ZMod p ↦ x.val)
      (fun lam hlam ↦ ?_) (fun x hx ↦ ?_) (fun lam hlam ↦ ?_)
      (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)
    · obtain ⟨_, hhi⟩ := Finset.mem_Icc.mp hlam
      have hval : ((lam : ZMod p)).val = lam := ZMod.val_natCast_of_lt (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_, fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
      · rw [h0, ZMod.val_zero] at hval; omega
      · rw [h1, ZMod.val_one p] at hval; omega
      · rw [hm1, hneg1_val] at hval; omega
    · obtain ⟨hx0, hx1, hxm1⟩ := (Finset.mem_filter.mp hx).2
      have hlt : x.val < p := x.val_lt
      have hv0 : x.val ≠ 0 := fun h ↦ hx0 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
      have hv1 : x.val ≠ 1 := fun h ↦ hx1 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one])
      have hvm1 : x.val ≠ p - 1 := fun h ↦ hxm1 <| by
        have := congrArg (Nat.cast : ℕ → ZMod p) (h.trans hneg1_val.symm)
        simpa using this
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨_, hhi⟩ := Finset.mem_Icc.mp hlam
      exact ZMod.val_natCast_of_lt (by omega)
  have hmaps : ∀ x ∈ U, x ^ 2 ∈ legSet8 (ZMod p) := fun x hx ↦ by
    obtain ⟨hx0, hx1, hxm1⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 hx0, ?_, ⟨x, sq x⟩⟩
    rw [Ne, sq_eq_one_iff, not_or]
    exact ⟨hx1, hxm1⟩
  have hsq_two :
      (∑ x ∈ U, g (freyCurve (1 : ZMod p) (-(x ^ 2))).frobeniusTrace) =
        2 * ∑ l ∈ legSet8 (ZMod p), g (freyCurve (1 : ZMod p) (-l)).frobeniusTrace := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl0, hl1, ⟨r, hr⟩⟩ := (Finset.mem_filter.mp hl).2
    have hr0 : r ≠ 0 := fun h0 ↦ hl0 (by simp [hr, h0])
    have hne : r ≠ -r := fun h ↦ hr0
      ((mul_eq_zero.mp (by linear_combination h : (2 : ZMod p) * r = 0)).resolve_left h2)
    have hfib : U.filter (fun x : ZMod p ↦ x ^ 2 = l) = {r, -r} := by
      ext x
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨-, hxl⟩
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at hxl
        exact hxl
      · intro hxr
        have hxl : x ^ 2 = l := by rcases hxr with rfl | rfl <;> simp [hr, sq]
        refine ⟨⟨fun h0 ↦ hl0 (by simp [← hxl, h0]),
          fun h1 ↦ hl1 (by simp [← hxl, h1]),
          fun hm1 ↦ hl1 (by simp [← hxl, hm1])⟩, hxl⟩
    have hcongr : ∀ x ∈ U.filter (fun x : ZMod p ↦ x ^ 2 = l),
        g (freyCurve (1 : ZMod p) (-(x ^ 2))).frobeniusTrace =
          g (freyCurve (1 : ZMod p) (-l)).frobeniusTrace :=
      fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hcongr, hfib, Finset.sum_const, Finset.card_pair hne, nsmul_eq_mul,
      Nat.cast_ofNat]
  rw [hbij, hsq_two, ← Finset.sum_attach (legSet8 (ZMod p))]
  congr 1
  have htr : ∀ l : ↥(legSet8 (ZMod p)),
      g (freyCurve (1 : ZMod p) (-l.1)).frobeniusTrace =
        g (legClassOf8 h2 l).frobeniusTrace :=
    fun l ↦ congrArg g (legClass_frobeniusTrace h2 l.1 _ _).symm
  simp_rw [htr]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (IsoClass (ZMod p))))
    (g := legClassOf8 h2) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconst : ∀ l ∈ (legSet8 (ZMod p)).attach.filter (fun l ↦ legClassOf8 h2 l = c),
      g (legClassOf8 h2 l).frobeniusTrace = g c.frobeniusTrace :=
    fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard :
      ((legSet8 (ZMod p)).attach.filter (fun l ↦ legClassOf8 h2 l = c)).card =
        legendreFiber8 h2 c := by
    rw [legendreFiber8, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  exact_mod_cast hcard

end DicksonAndReindexing

/-! ### Section 2: Torsion Congruences and Weighted Schoof Masses over `ZMod p` (`5 ≤ p`) -/

section WeightedSchoofMasses

private lemma not_isSquare_prime_nat {p : ℕ} (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨m, hm⟩
  have hm0 : m ≠ 0 := fun h ↦ hp.ne_zero (by simp [hm, h])
  have hv := congrArg (fun n : ℕ ↦ n.factorization p) hm
  rw [hp.factorization_self, Nat.factorization_mul hm0 hm0, Finsupp.add_apply] at hv
  omega

private lemma dvd_of_hasFullNTorsion_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {n : ℕ} (hn : n = 2 ∨ n = 4) {c : IsoClass (ZMod p)} (htors : hasFullNTorsion n c) :
    ((n : ℤ) ∣ (p : ℤ) - 1) ∧ ((n : ℤ) ^ 2 ∣ c.frobeniusTrace - ((p : ℤ) + 1)) := by
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.2
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hnsq : ¬ IsSquare (Nat.card (ZMod p)) := by
    rw [Nat.card_zmod]; exact not_isSquare_prime_nat hp
  have hπ := frobenius_notMem_intCast_of_not_isSquare (W := E.1) hnsq
  have hnF : (n : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff n p).mp h0
    have : p ≤ 4 := by
      rcases hn with rfl | rfl
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
    omega
  obtain ⟨f, hf⟩ := (hasFullNTorsion_iff_exists_nsmul_eq_one_sub_frobenius E.1 hnF).mp
    ((hasFullNTorsion_mk_iff n E).mp htors)
  let K := QuadraticEnd.FractionField hπ
  set x : K := QuadraticEnd.toFractionField hπ f
  set πK : K := QuadraticEnd.frobenius hπ
  set tf : ℤ := QuadraticMap.polar (fun h : Hom E.1.toAffine E.1.toAffine ↦ (h.degree : ℤ)) f 1
  have hnx : (n : K) * x = 1 - πK := by
    have h := congrArg (QuadraticEnd.toFractionField hπ) hf
    simp only [map_nsmul, map_sub, map_one, ← QuadraticEnd.frobenius_def] at h
    rwa [nsmul_eq_mul] at h
  have hx_sq : x ^ 2 = (tf : K) * x - (f.degree : K) := by
    have h := congrArg (QuadraticEnd.toFractionField hπ) (Hom.mul_self_eq_polar_smul_sub_degree f)
    simp only [map_mul, map_sub, zsmul_eq_mul, mul_one, ← pow_two, Int.cast_natCast] at h
    rwa [map_pow, map_intCast, map_natCast] at h
  have hπ_sq : πK ^ 2 - (E.1.frobeniusTrace : K) * πK + (p : K) = 0 := by
    have h := QuadraticEnd.frobenius_sq_sub_trace_mul_add_card hπ
    rwa [Nat.card_zmod] at h
  set A : ℤ := (1 - (p : ℤ)) - ((n : ℤ) * tf - (n : ℤ) ^ 2 * (f.degree : ℤ))
  set B : ℤ := E.1.frobeniusTrace - 2 + (n : ℤ) * tf
  have hlin : (A : K) + (B : K) * πK = 0 := by
    dsimp [A, B]
    push_cast
    linear_combination (n : K) ^ 2 * hx_sq - ((n : K) * x + 1 - πK - (n : K) * (tf : K)) * hnx -
      hπ_sq
  have hB0 : B = 0 := by
    by_contra hBne
    have hBK : (B : K) ≠ 0 := Int.cast_ne_zero.mpr hBne
    have hrat : πK = algebraMap ℚ K ((-A : ℚ) / (B : ℚ)) := by
      rw [map_div₀, map_neg, map_intCast, map_intCast]
      exact eq_div_of_mul_eq hBK (by linear_combination hlin)
    have hdeg := QuadraticEnd.natDegree_minpoly_frobenius hπ
    change (minpoly ℚ πK).natDegree = 2 at hdeg
    rw [hrat, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hA0 : A = 0 := by
    rw [hB0, Int.cast_zero, zero_mul, add_zero] at hlin
    exact Int.cast_eq_zero.mp hlin
  rw [IsoClass.frobeniusTrace_mk]
  have h1 : 2 - E.1.frobeniusTrace = (n : ℤ) * tf := by dsimp [B] at hB0; linarith
  have h2 : E.1.frobeniusTrace - ((p : ℤ) + 1) = (n : ℤ) ^ 2 * (-(f.degree : ℤ)) := by
    dsimp [A] at hA0; linarith
  refine ⟨⟨(n : ℤ) * (f.degree : ℤ) - tf, ?_⟩, ⟨-(f.degree : ℤ), h2⟩⟩
  linear_combination -h2 - h1

private def dblZMod : ZMod 2 →+ ZMod 4 where
  toFun a := (2 : ZMod 4) * (a.val : ZMod 4)
  map_zero' := by decide
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

private lemma two_nsmul_dblZMod (a : ZMod 2) : 2 • dblZMod a = 0 := by
  fin_cases a <;> decide

private lemma dblZMod_injective : Function.Injective dblZMod := by
  intro a b h
  change (2 : ZMod 4) * (a.val : ZMod 4) = (2 : ZMod 4) * (b.val : ZMod 4) at h
  fin_cases a <;> fin_cases b
  · rfl
  · dsimp only at h; exact absurd h (by decide)
  · dsimp only at h; exact absurd h (by decide)
  · rfl

private lemma exists_dblZMod_of_two_nsmul_eq_zero {z : ZMod 4} (hz : 2 • z = 0) :
    ∃ a : ZMod 2, dblZMod a = z := by
  fin_cases z
  · exact ⟨0, rfl⟩
  · exfalso; dsimp only at hz; exact absurd hz (by decide)
  · exact ⟨1, rfl⟩
  · exfalso; dsimp only at hz; exact absurd hz (by decide)

private lemma hasFullTwoTorsion_of_hasFullFourTorsion {F : Type*} [Field F]
    {c : IsoClass F} (h4 : hasFullNTorsion 4 c) : hasFullNTorsion 2 c := by
  classical
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.2
  rw [hasFullNTorsion_mk_iff] at h4 ⊢
  obtain ⟨ev⟩ := h4
  let K2 := AddSubgroup.torsionBy E.1.toAffine.Point ((2 : ℕ) : ℤ)
  let K4 := AddSubgroup.torsionBy E.1.toAffine.Point ((4 : ℕ) : ℤ)
  let dblProd : (ZMod 2 × ZMod 2) →+ (ZMod 4 × ZMod 4) := dblZMod.prodMap dblZMod
  have hmemK2 (p : ZMod 2 × ZMod 2) : (ev.symm (dblProd p)).1 ∈ K2 :=
    AddSubgroup.torsionBy.nsmul_iff.mpr <| by
      have h0 : 2 • ev.symm (dblProd p) = 0 := by
        rw [← map_nsmul]
        have hp0 : 2 • dblProd p = 0 :=
          Prod.ext (two_nsmul_dblZMod p.1) (two_nsmul_dblZMod p.2)
        rw [hp0, map_zero]
      exact congrArg Subtype.val h0
  let ψ : (ZMod 2 × ZMod 2) →+ K2 :=
    { toFun := fun p ↦ ⟨(ev.symm (dblProd p)).1, hmemK2 p⟩
      map_zero' := Subtype.ext (by change (ev.symm (dblProd 0)).1 = 0; rw [map_zero, map_zero]; rfl)
      map_add' := fun p q ↦ Subtype.ext (by
        change (ev.symm (dblProd (p + q))).1 =
          (ev.symm (dblProd p)).1 + (ev.symm (dblProd q)).1
        rw [map_add, map_add]; rfl) }
  have hbij : Function.Bijective ψ := by
    refine ⟨fun p q h ↦ ?_, fun x ↦ ?_⟩
    · have h0 : (ψ p).1 = (ψ q).1 := congrArg Subtype.val h
      have h1 : ev.symm (dblProd p) = ev.symm (dblProd q) := Subtype.ext h0
      have h2 := ev.symm.injective h1
      exact Prod.ext (dblZMod_injective (congrArg Prod.fst h2))
        (dblZMod_injective (congrArg Prod.snd h2))
    · have hx2 : 2 • x.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp x.2
      let x4 : K4 := ⟨x.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        (by change (2 * 2 : ℕ) • x.1 = 0; rw [mul_nsmul', hx2, nsmul_zero])⟩
      have hev2 : 2 • ev x4 = 0 := by
        rw [← map_nsmul, show (2 : ℕ) • x4 = 0 from Subtype.ext hx2, map_zero]
      obtain ⟨a, ha⟩ := exists_dblZMod_of_two_nsmul_eq_zero (congrArg Prod.fst hev2)
      obtain ⟨b, hb⟩ := exists_dblZMod_of_two_nsmul_eq_zero (congrArg Prod.snd hev2)
      refine ⟨(a, b), Subtype.ext ?_⟩
      have hdbl : dblProd (a, b) = ev x4 := Prod.ext ha hb
      change (ev.symm (dblProd (a, b))).1 = x.1
      rw [hdbl, ev.symm_apply_apply]
  exact ⟨(AddEquiv.ofBijective ψ hbij).symm⟩

private lemma exists_fundamental_factor_nat (D : ℕ) (hD : 0 < D)
    (hmod : D % 4 = 0 ∨ D % 4 = 3) :
    ∃ d D_K : ℕ, 0 < d ∧ 0 < D_K ∧ (D_K % 4 = 0 ∨ D_K % 4 = 3) ∧
      (∀ e : ℕ, 0 < e → e ^ 2 ∣ D_K →
        ((D_K / e ^ 2) % 4 = 0 ∨ (D_K / e ^ 2) % 4 = 3) → e = 1) ∧
      D = d ^ 2 * D_K := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    by_cases hfund : ∀ e : ℕ, 0 < e → e ^ 2 ∣ D →
        ((D / e ^ 2) % 4 = 0 ∨ (D / e ^ 2) % 4 = 3) → e = 1
    · exact ⟨1, D, one_pos, hD, hmod, hfund, by simp⟩
    · push Not at hfund
      obtain ⟨e, he_pos, he_dvd, he_mod, he_ne1⟩ := hfund
      have he2 : 2 ≤ e := by omega
      have hesq_gt1 : 1 < e ^ 2 := by nlinarith
      have hdiv_pos : 0 < D / e ^ 2 :=
        Nat.div_pos (Nat.le_of_dvd hD he_dvd) (pow_pos he_pos 2)
      obtain ⟨d', D_K, hd'_pos, hDK_pos, hDK_mod, hDK_fund, hdiv_eq⟩ :=
        ih (D / e ^ 2) (Nat.div_lt_self hD hesq_gt1) hdiv_pos he_mod
      refine ⟨e * d', D_K, Nat.mul_pos he_pos hd'_pos, hDK_pos, hDK_mod, hDK_fund, ?_⟩
      rw [mul_pow, mul_assoc, ← hdiv_eq, Nat.mul_div_cancel' he_dvd]

private lemma nonempty_curveFiber_ordinary_zmod {p : ℕ} [Fact p.Prime] {t : ℤ} {D : ℕ}
    (ht : ¬ (p : ℤ) ∣ t) (hD_pos : 0 < D) (hD_mod : D % 4 = 0 ∨ D % 4 = 3)
    (hdvd : ∃ c : ℕ, 0 < c ∧ (c : ℤ) ^ 2 * (D : ℤ) = 4 * (p : ℤ) - t ^ 2) :
    (curveFiber (ZMod p) t D).Nonempty := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, hc_pos, hc_eq⟩ := hdvd
  obtain ⟨d, D_K, hd_pos, hDK_pos, hDK_mod, hDK_fund, hD_eq⟩ :=
    exists_fundamental_factor_nat D hD_pos hD_mod
  have hnorm : ((c * d : ℕ) : ℤ) ^ 2 * (D_K : ℤ) = 4 * (Nat.card (ZMod p) : ℤ) - t ^ 2 := by
    rw [Nat.card_zmod, ← hc_eq, hD_eq]; push_cast; ring
  have hne_DK : (curveFiber (ZMod p) t D_K).Nonempty :=
    DeuringExistence.nonempty_curveFiber_of_fundamental hp ht
      (Nat.mul_pos hc_pos hd_pos) hDK_pos hDK_mod hDK_fund hnorm
  have hndvd_p : ¬ p ∣ d := fun hpd ↦ by
    have hpdZ : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hp_rhs : (p : ℤ) ∣ 4 * (p : ℤ) - t ^ 2 := by
      rw [← hc_eq, hD_eq]; push_cast
      exact ⟨(c : ℤ) ^ 2 * ((d : ℤ) / p) * d * D_K, by
        obtain ⟨k, hk⟩ := hpdZ; rw [hk]
        have : (p : ℤ) * k / p = k := Int.mul_ediv_cancel_left k (by exact_mod_cast hp.ne_zero)
        rw [this]; ring⟩
    have hp_tsq : (p : ℤ) ∣ t ^ 2 := by
      simpa using dvd_sub (dvd_mul_left (p : ℤ) 4) hp_rhs
    exact ht ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hp_tsq)
  have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hndvd_p).symm
  have hdvd_DK : ((d : ℤ) ^ 2 * (D_K : ℤ)) ∣ (4 * (Nat.card (ZMod p) : ℤ) - t ^ 2) :=
    ⟨(c : ℤ) ^ 2, by rw [← hnorm]; push_cast; ring⟩
  have hres := nonempty_curveFiber_mul_sq_nat_of_nonempty hp hDK_pos hd_pos hcop hdvd_DK hne_DK
  rwa [← hD_eq] at hres

private lemma div_sq_injOn_sqDivisors {M : ℕ} (hM : M ≠ 0) :
    Set.InjOn (fun d : ℕ ↦ M / d ^ 2)
      ((M.divisors.filter fun d ↦ d ^ 2 ∣ M : Finset ℕ) : Set ℕ) := by
  intro d₁ hd₁ d₂ hd₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁.1.1 hM_pos
  have hpos : 0 < M / d₁ ^ 2 := Nat.div_pos (Nat.le_of_dvd hM_pos hd₁.2) (pow_pos hd₁_pos 2)
  have hsq : d₁ ^ 2 = d₂ ^ 2 := Nat.eq_of_mul_eq_mul_right hpos
    (by rw [Nat.mul_div_cancel' hd₁.2, heq, Nat.mul_div_cancel' hd₂.2])
  exact Nat.pow_left_injective two_ne_zero hsq

private lemma ordinary_torsion_mass_zmod {p : ℕ} [Fact p.Prime]
    [Fintype (IsoClass (ZMod p))] (hp5 : 5 ≤ p) {n : ℕ}
    [DecidablePred (hasFullNTorsion (F := ZMod p) n)] (hn : n = 2 ∨ n = 4)
    {t : ℤ} (ht_lt : t ^ 2 < 4 * (p : ℤ)) (hord : ¬ (p : ℤ) ∣ t) :
    (∑ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter
          (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion n c),
        (2 : ℚ) / (c.autCard : ℚ)) =
      if ((n : ℤ) ∣ (p : ℤ) - 1) ∧ ((n : ℤ) ^ 2 ∣ t - ((p : ℤ) + 1)) then
        hurwitzClassNumber ((4 * (p : ℤ) - t ^ 2) / (n : ℤ) ^ 2).toNat
      else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  split_ifs with hcond
  · obtain ⟨hnq, hnt⟩ := hcond
    have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> decide
    let N : ℕ := (4 * (p : ℤ) - t ^ 2).toNat
    let M : ℕ := ((4 * (p : ℤ) - t ^ 2) / (n : ℤ) ^ 2).toNat
    have hN_pos : 0 < N := by dsimp [N]; omega
    have hN_int : (N : ℤ) = 4 * (p : ℤ) - t ^ 2 := by dsimp [N]; omega
    have hn2_dvdZ : (n : ℤ) ^ 2 ∣ 4 * (p : ℤ) - t ^ 2 := by
      obtain ⟨k₁, hk₁⟩ := hnq; obtain ⟨k₂, hk₂⟩ := hnt
      refine ⟨-(k₁ ^ 2 + 2 * ((p : ℤ) + 1) * k₂ + (n : ℤ) ^ 2 * k₂ ^ 2), ?_⟩
      have ht_eq : t = ((p : ℤ) + 1) + (n : ℤ) ^ 2 * k₂ := by linarith
      rw [ht_eq]; linear_combination -((p : ℤ) - 1 + (n : ℤ) * k₁) * hk₁
    have hn2_dvd : n ^ 2 ∣ N := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_pow, hN_int]; exact hn2_dvdZ
    have hM_eq : M = N / n ^ 2 := by
      dsimp only [M]; rw [← hN_int, ← Nat.cast_pow, ← Int.natCast_ediv, Int.toNat_natCast]
    have hM_pos : 0 < M := by
      rw [hM_eq]; exact Nat.div_pos (Nat.le_of_dvd hN_pos hn2_dvd) (pow_pos (by omega) 2)
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hn2M : n ^ 2 * M = N := by rw [hM_eq]; exact Nat.mul_div_cancel' hn2_dvd
    have hnsq : ¬ IsSquare (Nat.card (ZMod p)) := by
      rw [Nat.card_zmod]; exact not_isSquare_prime_nat hp
    let S : Finset ℕ := M.divisors.filter fun d ↦ d ^ 2 ∣ M
    let fib (d : ℕ) : Finset (IsoClass (ZMod p)) :=
      Finset.univ.filter fun c ↦ c.frobeniusTrace = t ∧ isoClassEndDiscr c = M / d ^ 2
    have hpart :
        (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion n c) =
          S.biUnion fib := by
      ext c
      simp only [fib, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Nat.mem_divisors]
      obtain ⟨E, rfl⟩ := Quotient.exists_rep c
      let _ := E.2
      have hπ := frobenius_notMem_intCast_of_not_isSquare (W := E.1) hnsq
      rw [IsoClass.frobeniusTrace_mk, hasFullNTorsion_mk_iff]
      constructor
      · rintro ⟨hE_tr, htors⟩
        have hE_ord : ¬ (p : ℤ) ∣ E.1.frobeniusTrace := by rwa [hE_tr]
        have hnq' : (n : ℤ) ∣ (Nat.card (ZMod p) : ℤ) - 1 := by rwa [Nat.card_zmod]
        have hnt' : (n : ℤ) ^ 2 ∣ E.1.frobeniusTrace - ((Nat.card (ZMod p) : ℤ) + 1) := by
          rwa [Nat.card_zmod, hE_tr]
        obtain ⟨d, hd_pos, hd_eq⟩ :=
          (hasFullNTorsion_iff_exists_sq_mul_endDiscr E.1 hp hn1 hE_ord hnq' hnt').mp htors
        have hd_eq' : d ^ 2 * QuadraticEnd.endDiscr E.1 hπ = M := by
          rw [Nat.card_zmod, hE_tr] at hd_eq; exact hd_eq
        have hd_sq : d ^ 2 ∣ M := ⟨_, hd_eq'.symm⟩
        refine ⟨d, ⟨⟨dvd_trans (dvd_pow_self d two_ne_zero) hd_sq, hM_ne⟩, hd_sq⟩, hE_tr, ?_⟩
        rw [isoClassEndDiscr_mk E hπ, ← hd_eq', Nat.mul_div_cancel_left _ (pow_pos hd_pos 2)]
      · rintro ⟨d, ⟨⟨hd_dvd, -⟩, hd_sq⟩, hE_tr, hdiscr⟩
        have hE_ord : ¬ (p : ℤ) ∣ E.1.frobeniusTrace := by rwa [hE_tr]
        have hnq' : (n : ℤ) ∣ (Nat.card (ZMod p) : ℤ) - 1 := by rwa [Nat.card_zmod]
        have hnt' : (n : ℤ) ^ 2 ∣ E.1.frobeniusTrace - ((Nat.card (ZMod p) : ℤ) + 1) := by
          rwa [Nat.card_zmod, hE_tr]
        refine ⟨hE_tr,
          (hasFullNTorsion_iff_exists_sq_mul_endDiscr E.1 hp hn1 hE_ord hnq' hnt').mpr ?_⟩
        refine ⟨d, Nat.pos_of_dvd_of_pos hd_dvd hM_pos, ?_⟩
        rw [isoClassEndDiscr_mk E hπ] at hdiscr
        rw [hdiscr, Nat.mul_div_cancel' hd_sq, Nat.card_zmod, hE_tr]
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ) fib := fun d₁ hd₁ d₂ hd₂ hne ↦ by
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact hne (div_sq_injOn_sqDivisors hM_ne hd₁ hd₂ (hc₁.2.symm.trans hc₂.2))
    have hcard_le : ∀ d ∈ S, #(TauCeti.primitiveReducedForms (M / d ^ 2)) ≤ (fib d).card := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd'.1).1 hM_pos
      have hD_pos : 0 < M / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hM_pos hd'.2) (pow_pos hd_pos 2)
      obtain ⟨m, hm_card, -, hm_ne⟩ :=
        exists_orbitCount_of_curveFiber (F := ZMod p) hp t hD_pos
      have hfib_ncard : (fib d).card = (curveFiber (ZMod p) t (M / d ^ 2)).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [fib, mem_curveFiber]
      rw [hfib_ncard, hm_card]
      by_cases hmod : (M / d ^ 2) % 4 = 0 ∨ (M / d ^ 2) % 4 = 3
      · have hdvd_nd : ∃ c : ℕ, 0 < c ∧
            (c : ℤ) ^ 2 * ((M / d ^ 2 : ℕ) : ℤ) = 4 * (p : ℤ) - t ^ 2 := by
          refine ⟨n * d, Nat.mul_pos (by omega) hd_pos, ?_⟩
          rw [← hN_int]
          have : (n * d) ^ 2 * (M / d ^ 2) = N := by
            rw [mul_pow, mul_assoc, Nat.mul_div_cancel' hd'.2, hn2M]
          exact_mod_cast this
        have hm1 : 1 ≤ m := hm_ne.mp (nonempty_curveFiber_ordinary_zmod hord hD_pos hmod hdvd_nd)
        exact le_mul_of_one_le_left (Nat.zero_le _) hm1
      · have hmod12 : (M / d ^ 2) % 4 = 1 ∨ (M / d ^ 2) % 4 = 2 := by omega
        have h0 : TauCeti.primitiveReducedForms (M / d ^ 2) = ∅ :=
          Finset.subset_empty.mp ((TauCeti.primitiveReducedForms_subset_reducedForms _).trans
            (by rw [TauCeti.reducedForms_eq_empty_of_mod_four_eq_one_or_two hmod12]))
        simp [h0]
    have hschoof :
        ∑ d ∈ S, (fib d).card = ∑ d ∈ S, #(TauCeti.primitiveReducedForms (M / d ^ 2)) := by
      have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
      have hc := schoof_torsionIsoClassCount (F := ZMod p) (by rwa [hchar]) hn1
        (by rw [ZMod.card]; exact ht_lt.le) (by rwa [hchar])
        (by rwa [ZMod.card]) (by rwa [ZMod.card])
      rw [ZMod.card] at hc
      have hnc : {c : IsoClass (ZMod p) | c.frobeniusTrace = t ∧ hasFullNTorsion n c}.ncard =
          ((Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion n c)).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
      rw [hnc, hpart, Finset.card_biUnion hdisj,
        TauCeti.BinaryQuadraticForm.card_reducedForms hM_ne] at hc
      exact hc
    rw [hpart, Finset.sum_biUnion hdisj, hurwitzClassNumber_eq_sum_primHurwitz hM_ne]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_eq := (Finset.sum_eq_sum_iff_of_le hcard_le).mp hschoof.symm d hd
    have hd' := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd'.1).1 hM_pos
    have hD_pos : 0 < M / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hM_pos hd'.2) (pow_pos hd_pos 2)
    obtain ⟨m, hm_card, hm_mass, -⟩ := exists_orbitCount_of_curveFiber (F := ZMod p) hp t hD_pos
    have hfib_ncard : (fib d).card = (curveFiber (ZMod p) t (M / d ^ 2)).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [fib, mem_curveFiber]
    rw [hm_mass]
    by_cases hmod : (M / d ^ 2) % 4 = 0 ∨ (M / d ^ 2) % 4 = 3
    · rw [hfib_ncard, hm_card] at hd_eq
      have hph_pos := primHurwitz_pos hD_pos.ne' hmod
      have hprim_ne : #(TauCeti.primitiveReducedForms (M / d ^ 2)) ≠ 0 := fun h0 ↦ by
        rw [primHurwitz_eq_two_mul_div, h0, Nat.cast_zero, mul_zero, zero_div] at hph_pos
        exact lt_irrefl 0 hph_pos
      have hm1 : m = 1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hprim_ne)
        (hd_eq.symm.trans (one_mul _).symm)
      rw [hm1, Nat.cast_one, one_mul]
    · have hmod12 : (M / d ^ 2) % 4 = 1 ∨ (M / d ^ 2) % 4 = 2 := by omega
      rw [primHurwitz_eq_zero_of_mod_four hmod12, mul_zero]
  · refine Finset.sum_eq_zero fun c hc ↦ ?_
    obtain ⟨htr, htors⟩ := (Finset.mem_filter.mp hc).2
    have hdvd := dvd_of_hasFullNTorsion_zmod hp5 hn htors
    rw [htr] at hdvd
    exact (hcond hdvd).elim

private lemma ss_four_torsion_empty_zmod {p : ℕ} [Fact p.Prime]
    [Fintype (IsoClass (ZMod p))] [DecidablePred (hasFullNTorsion (F := ZMod p) 4)]
    (hp5 : 5 ≤ p) :
    (∑ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter
          (fun c ↦ c.frobeniusTrace = 0 ∧ hasFullNTorsion 4 c),
        (2 : ℚ) / (c.autCard : ℚ)) = 0 := by
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨htr, htors⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨h4, h16⟩ := dvd_of_hasFullNTorsion_zmod hp5 (Or.inr rfl) htors
  rw [htr] at h16
  omega

private lemma ss_two_torsion_mass_zmod {p : ℕ} [Fact p.Prime]
    [Fintype (IsoClass (ZMod p))] [DecidablePred (hasFullNTorsion (F := ZMod p) 2)]
    (hp5 : 5 ≤ p) (h2 : (2 : ZMod p) ≠ 0) :
    (∑ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter
          (fun c ↦ c.frobeniusTrace = 0 ∧ hasFullNTorsion 2 c),
        (2 : ℚ) / (c.autCard : ℚ)) = hurwitzClassNumber p := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : ExpChar (ZMod p) p := ExpChar.prime hp
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp_mod with hp1 | hp3
  · rw [hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two (Or.inl hp1)]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    obtain ⟨htr, htors⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨-, h4⟩ := dvd_of_hasFullNTorsion_zmod hp5 (Or.inl rfl) htors
    rw [htr] at h4
    omega
  · have hnsq : ¬ IsSquare (Nat.card (ZMod p)) := by
      rw [Nat.card_zmod]; exact not_isSquare_prime_nat hp
    -- Identify `{c | c.frobeniusTrace = 0 ∧ hasFullNTorsion 2 c}` with `curveFiber 0 p`.
    have h2_iff_discr : ∀ c : IsoClass (ZMod p), c.frobeniusTrace = 0 →
        (hasFullNTorsion 2 c ↔ isoClassEndDiscr c = p) := fun c htr ↦ by
      obtain ⟨E, rfl⟩ := Quotient.exists_rep c
      let _ := E.2
      have hE_tr : E.1.frobeniusTrace = 0 := by simpa [IsoClass.frobeniusTrace_mk] using htr
      have hπ := frobenius_notMem_intCast_of_not_isSquare (W := E.1) hnsq
      rw [hasFullNTorsion_mk_iff, isoClassEndDiscr_mk E hπ,
        hasFullNTorsion_iff_exists_nsmul_eq_one_sub_frobenius E.1 h2]
      let K := QuadraticEnd.FractionField hπ
      set α : K := (1 - QuadraticEnd.frobenius hπ) / 2
      have h2K : (2 : K) ≠ 0 := by norm_num
      have hmem : (∃ f : Hom E.1.toAffine E.1.toAffine,
            2 • f = 1 - Hom.ofIsogeny (frobeniusIsogeny E.1.toAffine)) ↔
          α ∈ (QuadraticEnd.order hπ).toSubalgebra := by
        rw [QuadraticEnd.mem_order_iff_exists_hom]
        refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩⟩
        · have h := congrArg (QuadraticEnd.toFractionField hπ) hf
          simp only [map_nsmul, map_sub, map_one, ← QuadraticEnd.frobenius_def] at h
          rw [nsmul_eq_mul] at h
          exact eq_div_of_mul_eq h2K (by rw [mul_comm]; exact h)
        · apply QuadraticEnd.toFractionField_injective hπ
          simp only [map_nsmul, map_sub, map_one, ← QuadraticEnd.frobenius_def]
          rw [nsmul_eq_mul, hf]
          push_cast
          exact mul_div_cancel₀ _ h2K
      let c₀ : ℤ := ((p + 1) / 4 : ℕ)
      have hc₀ : 4 * c₀ = (p : ℤ) + 1 := by dsimp [c₀]; omega
      have hα_eq : α ^ 2 - (1 : ℤ) * α + c₀ = 0 := by
        have hπ_sq := QuadraticEnd.frobenius_sq_sub_trace_mul_add_card hπ
        rw [Nat.card_zmod, hE_tr] at hπ_sq
        have hc₀K : 4 * (c₀ : K) = (p : K) + 1 := by exact_mod_cast hc₀
        dsimp [α]; field_simp
        linear_combination hπ_sq + hc₀K
      have hdisc : (1 : ℤ) ^ 2 < 4 * c₀ := by omega
      have h4c : (4 * c₀ - (1 : ℤ) ^ 2).toNat = p := by omega
      rw [hmem, QuadraticEnd.mem_order_iff_exists_sq_mul_endDiscr hπ hα_eq hdisc, h4c]
      refine ⟨fun ⟨d, _, hd⟩ ↦ ?_, fun h ↦ ⟨1, one_pos, by rw [one_pow, one_mul, h]⟩⟩
      have hd_dvd : d ∣ p := dvd_trans (dvd_pow_self d two_ne_zero) ⟨_, hd.symm⟩
      rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | hdp
      · simpa using hd
      · exfalso
        rw [hdp] at hd
        have hpos := QuadraticEnd.endDiscr_pos hπ
        nlinarith
    have hfib_eq :
        (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = 0 ∧ hasFullNTorsion 2 c) =
          (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = 0 ∧ isoClassEndDiscr c = p) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right (h2_iff_discr c)
    -- Witness `legClass h2 (-1)` in `curveFiber 0 p`, and descend by `2` to `curveFiber 0 (4 * p)`.
    have hm1_0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hm1_1 : (-1 : ZMod p) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
    let c_leg : IsoClass (ZMod p) := legClass h2 (-1) hm1_0 hm1_1
    have htr_leg : c_leg.frobeniusTrace = 0 := by
      dsimp [c_leg]
      rw [legClass_frobeniusTrace, ← FiniteField.legendreTrace_eq_frobeniusTrace,
        FiniteField.legendreTrace_def]
      have hnsq_m1 : ¬ IsSquare (-1 : ZMod p) := by
        rw [ZMod.exists_sq_eq_neg_one_iff]
        omega
      have hqm1 : quadraticChar (ZMod p) (-1) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hnsq_m1
      set S := ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - 1) * (x - (-1)))
      have hS_neg : S = -S := by
        dsimp [S]
        conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hpoly : (-x) * (-x - 1) * (-x - (-1)) = (-1) * (x * (x - 1) * (x - (-1))) := by
          ring
        rw [Equiv.neg_apply, hpoly, map_mul, hqm1]; ring
      omega
    have htors_leg : hasFullNTorsion 2 c_leg := by
      by_contra hnt
      have h0 := legendreFiber4_eq_zero_of_not_twoTorsion h2 hnt
      have hmem : (-1 : ZMod p) ∈ legSet4 (ZMod p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1_0, hm1_1⟩
      have _ : Nonempty {l : ↥(legSet4 (ZMod p)) //
          legClass h2 l.1 (Finset.mem_filter.mp l.2).2.1 (Finset.mem_filter.mp l.2).2.2 = c_leg} :=
        ⟨⟨⟨-1, hmem⟩, rfl⟩⟩
      have hpos : 0 < legendreFiber4 h2 c_leg := Nat.card_pos
      omega
    have hne_p : (curveFiber (ZMod p) 0 p).Nonempty :=
      ⟨c_leg, htr_leg, (h2_iff_discr c_leg htr_leg).mp htors_leg⟩
    have hcop2p : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun h2p ↦ by
      have := Nat.le_of_dvd (by decide) h2p; omega).symm
    have hdvd_4p : ((2 : ℤ) ^ 2 * (p : ℤ)) ∣ (4 * (Nat.card (ZMod p) : ℤ) - 0 ^ 2) :=
      ⟨1, by rw [Nat.card_zmod]; ring⟩
    have hne_4p : (curveFiber (ZMod p) 0 (4 * p)).Nonempty := by
      simpa [show (2 : ℕ) ^ 2 * p = 4 * p by ring] using
        nonempty_curveFiber_mul_sq_nat_of_nonempty hp hp.pos (c := 2) (by decide) hcop2p hdvd_4p
          hne_p
    -- Partition `{c | c.frobeniusTrace = 0}` into `curveFiber 0 (4 * p)` and `curveFiber 0 p`.
    let F_4p := (Finset.univ : Finset (IsoClass (ZMod p))).filter
      fun c ↦ c.frobeniusTrace = 0 ∧ isoClassEndDiscr c = 4 * p
    let F_p := (Finset.univ : Finset (IsoClass (ZMod p))).filter
      fun c ↦ c.frobeniusTrace = 0 ∧ isoClassEndDiscr c = p
    have hpart0 :
        (Finset.univ : Finset (IsoClass (ZMod p))).filter (fun c ↦ c.frobeniusTrace = 0) =
          F_4p ∪ F_p := by
      ext c
      simp only [F_4p, F_p, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun htr ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      obtain ⟨E, rfl⟩ := Quotient.exists_rep c
      let _ := E.2
      have hE_tr : E.1.frobeniusTrace = 0 := by simpa [IsoClass.frobeniusTrace_mk] using htr
      have hE_ss : E.1.IsSupersingular p :=
        (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p E.1).mpr
          (by rw [hE_tr]; exact dvd_zero _)
      have hπ := frobenius_notMem_intCast_of_not_isSquare (W := E.1) hnsq
      obtain ⟨g, hg_pos, hg_eq⟩ :=
        QuadraticEnd.exists_sq_mul_endDiscr_eq_four_prime_of_isSupersingular_odd
          hπ hp hp5 ⟨0, rfl⟩ (by rw [Nat.card_zmod]; simp) hE_ss
      have hndvd_p : ¬ p ∣ g := fun hpg ↦ by
        have hpsq : p ^ 2 ∣ 4 * p :=
          dvd_trans (pow_dvd_pow_of_dvd hpg 2) ⟨_, hg_eq.symm⟩
        obtain ⟨m, hm⟩ := hpsq
        have hp4 : p ∣ 4 := ⟨m, Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)⟩
        have := Nat.le_of_dvd (by decide) hp4; omega
      have hg_dvd4 : g ^ 2 ∣ 4 :=
        ((hp.coprime_iff_not_dvd.mpr hndvd_p).symm.pow_left 2).dvd_of_dvd_mul_right ⟨_, hg_eq.symm⟩
      have hg_le2 : g ≤ 2 := by have := Nat.le_of_dvd (by decide) hg_dvd4; nlinarith
      have hg12 : g = 1 ∨ g = 2 := by omega
      rw [isoClassEndDiscr_mk E hπ]
      rcases hg12 with rfl | rfl
      · exact Or.inl ⟨htr, by simpa using hg_eq⟩
      · exact Or.inr ⟨htr, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hg_eq⟩
    have hdisj0 : Disjoint F_4p F_p := Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
      have h1 := (Finset.mem_filter.mp hc1).2.2
      have h2' := (Finset.mem_filter.mp hc2).2.2
      omega
    obtain ⟨m₁, hm₁_card, -, hm₁_ne⟩ :=
      exists_orbitCount_of_curveFiber (F := ZMod p) hp 0 (show 0 < 4 * p by omega)
    obtain ⟨m₂, hm₂_card, hm₂_mass, hm₂_ne⟩ :=
      exists_orbitCount_of_curveFiber (F := ZMod p) hp 0 hp.pos
    have hm₁_ge1 : 1 ≤ m₁ := hm₁_ne.mp hne_4p
    have hm₂_ge1 : 1 ≤ m₂ := hm₂_ne.mp hne_p
    have hc1 : F_4p.card = (curveFiber (ZMod p) 0 (4 * p)).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [F_4p, mem_curveFiber]
    have hc2 : F_p.card = (curveFiber (ZMod p) 0 p).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [F_p, mem_curveFiber]
    have hschoof0 : F_4p.card + F_p.card =
        #(TauCeti.primitiveReducedForms (4 * p)) + #(TauCeti.primitiveReducedForms p) := by
      have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
      have hc := schoof_isoClassCount (F := ZMod p) (by rwa [hchar])
        (t := 0) (by rw [ZMod.card]; omega)
        (Or.inr ⟨rfl, by rw [ZMod.card]; exact not_isSquare_prime_nat hp⟩)
      rw [ite_eq_left rfl, hchar] at hc
      have hnc : {c : IsoClass (ZMod p) | c.frobeniusTrace = 0}.ncard = F_4p.card + F_p.card := by
        rw [← Finset.card_union_of_disjoint hdisj0, ← hpart0, ← Set.ncard_coe_finset]
        congr 1; ext c; simp
      have hS4p : (4 * p).divisors.filter (fun g ↦ g ^ 2 ∣ 4 * p) = {1, 2} := by
        ext g
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨⟨_, _⟩, hg2⟩ ↦ ?_, fun hg ↦ ?_⟩
        · have hg0 : 0 < g := Nat.pos_of_ne_zero fun h ↦ by
            subst h
            have := Nat.le_of_dvd (by positivity) hg2
            omega
          have hnp : ¬ p ∣ g := fun hpg ↦ by
            obtain ⟨m, hm⟩ := dvd_trans (pow_dvd_pow_of_dvd hpg 2) hg2
            have hp4 : p ∣ 4 := ⟨m, Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)⟩
            have := Nat.le_of_dvd (by decide) hp4; omega
          have hd4 : g ^ 2 ∣ 4 :=
            ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_left 2).dvd_of_dvd_mul_right hg2
          have : g ≤ 2 := by have := Nat.le_of_dvd (by decide) hd4; nlinarith
          omega
        · rcases hg with rfl | rfl
          · exact ⟨⟨one_dvd _, by omega⟩, one_dvd _⟩
          · exact ⟨⟨⟨2 * p, by ring⟩, by omega⟩, ⟨p, by ring⟩⟩
      rw [hnc, TauCeti.BinaryQuadraticForm.card_reducedForms (by omega : 4 * p ≠ 0), hS4p,
        Finset.sum_pair (by decide), show (4 * p) / 1 ^ 2 = 4 * p by simp,
        show (4 * p) / 2 ^ 2 = p by omega] at hc
      exact hc
    rw [hc1, hc2, hm₁_card, hm₂_card] at hschoof0
    have hle1 : #(TauCeti.primitiveReducedForms (4 * p)) ≤
        m₁ * #(TauCeti.primitiveReducedForms (4 * p)) :=
      le_mul_of_one_le_left (Nat.zero_le _) hm₁_ge1
    have hle2 : #(TauCeti.primitiveReducedForms p) ≤ m₂ * #(TauCeti.primitiveReducedForms p) :=
      le_mul_of_one_le_left (Nat.zero_le _) hm₂_ge1
    have hph_p := primHurwitz_pos hp.ne_zero (Or.inr hp3)
    have hprim_p_ne : #(TauCeti.primitiveReducedForms p) ≠ 0 := fun h0 ↦ by
      rw [primHurwitz_eq_two_mul_div, h0, Nat.cast_zero, mul_zero, zero_div] at hph_p
      exact lt_irrefl 0 hph_p
    have hm₂_1 : m₂ = 1 := by
      have heq2 : m₂ * #(TauCeti.primitiveReducedForms p) = #(TauCeti.primitiveReducedForms p) :=
        by omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hprim_p_ne)
        (heq2.trans (one_mul _).symm)
    have hHp : hurwitzClassNumber p = primHurwitz p := by
      rw [hurwitzClassNumber_eq_sum_primHurwitz hp.ne_zero]
      have hSp : p.divisors.filter (fun g ↦ g ^ 2 ∣ p) = {1} := by
        ext g
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hgp, _⟩, hg2⟩ ↦ ?_, fun hg ↦ ?_⟩
        · rcases hp.eq_one_or_self_of_dvd g hgp with rfl | rfl
          · rfl
          · exfalso; have := Nat.le_of_dvd hp.pos hg2; nlinarith
        · subst hg; exact ⟨⟨one_dvd p, hp.ne_zero⟩, one_dvd p⟩
      rw [hSp, Finset.sum_singleton, show p / 1 ^ 2 = p by simp]
    rw [hfib_eq, hm₂_mass, hm₂_1, Nat.cast_one, one_mul, hHp]

end WeightedSchoofMasses

/-! ### Section 3: Main Legendre Frobenius Trace Sum Identities -/

section MainTheorems

private lemma trace_mem_filter_of_five_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (c : IsoClass (ZMod p)) :
    c.frobeniusTrace ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)) := by
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.2
  have hp : p.Prime := Fact.out
  have hnsq : ¬ IsSquare (Nat.card (ZMod p)) := by
    rw [Nat.card_zmod]; exact not_isSquare_prime_nat hp
  have hπ := frobenius_notMem_intCast_of_not_isSquare (W := E.1) hnsq
  have hlt := QuadraticEnd.frobeniusTrace_sq_lt_four_mul_card hπ
  rw [Nat.card_zmod] at hlt
  rw [IsoClass.frobeniusTrace_mk, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by nlinarith, by nlinarith⟩, hlt⟩

private lemma levelHurwitz_zero_of_odd_trace {N p : ℕ} [NeZero N] (hN : 4 ∣ N)
    (hp_odd : p % 2 = 1) {t : ℤ} (ht_lt : t ^ 2 < 4 * (p : ℤ)) (ht_odd : ¬ (2 : ℤ) ∣ t) :
    levelHurwitzClassNumber N (4 * (p : ℤ) - t ^ 2).toNat = 0 := by
  obtain ⟨r, rfl⟩ := (Int.even_or_odd t).resolve_left fun ⟨r, hr⟩ ↦ ht_odd ⟨r, by omega⟩
  have htsq : (2 * r + 1) ^ 2 = 4 * r * (r + 1) + 1 := by ring
  have h2r : 2 ∣ r * (r + 1) := by
    rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨k, hk⟩ := h2r
  have hm8 : (4 * (p : ℤ) - (2 * r + 1) ^ 2).toNat % 8 = 3 := by
    have hpos : 0 < 4 * (p : ℤ) - (2 * r + 1) ^ 2 := sub_pos.mpr ht_lt
    have heq : ((4 * (p : ℤ) - (2 * r + 1) ^ 2).toNat : ℤ) = 4 * (p : ℤ) - 8 * k - 1 := by
      rw [Int.toNat_of_nonneg hpos.le, htsq, show 4 * r * (r + 1) = 8 * k by linarith]; ring
    omega
  exact levelHurwitzClassNumber_eq_zero_of_four_dvd_of_mod_eight_three hN hm8

/-- **Level-4 Legendre Dickson trace sum identity**: for every even `k ≥ 4` and odd prime `p`,
the sum of `D_{k-2}(a_p(λ), p)` over `λ ∈ [2, p - 1]` equals
`2⁻¹ * ∑_{t² < 4p} H_4^*(4p - t²) D_{k-2}(t, p)`. -/
theorem sum_dickson_freyCurve_four {k p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk4 : 4 ≤ k)
    (hkeven : Even k) :
    ((∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1),
        (dickson 2 (p : ℤ) (k - 2)).eval
          (freyCurve (1 : ZMod p) (-(lam : ZMod p))).frobeniusTrace : ℤ) : ℂ) =
      (2 : ℂ)⁻¹ *
        ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
          (levelHurwitzClassNumber 4 (4 * (p : ℤ) - t ^ 2).toNat : ℂ) *
            (dickson 2 (p : ℂ) (k - 2)).eval (t : ℂ) := by
  suffices hQ :
      ((∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1),
          (dickson 2 (p : ℤ) (k - 2)).eval
            (freyCurve (1 : ZMod p) (-(lam : ZMod p))).frobeniusTrace : ℤ) : ℚ) =
        (2 : ℚ)⁻¹ *
          ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
            levelHurwitzClassNumber 4 (4 * (p : ℤ) - t ^ 2).toNat *
              (((dickson 2 (p : ℤ) (k - 2)).eval t : ℤ) : ℚ) by
    have hC := congrArg (Rat.cast : ℚ → ℂ) hQ
    push_cast at hC ⊢
    simp_rw [dickson_two_intCast_eval_complex] at hC ⊢
    exact hC
  by_cases hp3 : p = 3
  · subst hp3; exact sum_dickson_freyCurve_four_three
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Finite (IsoClass (ZMod p)) := finite_isoClass (ZMod p)
  let _ : Fintype (IsoClass (ZMod p)) := Fintype.ofFinite (IsoClass (ZMod p))
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨d, hqd⟩ := quadraticChar_exists_neg_one hchar
  have hnsq : ¬ IsSquare d := quadraticChar_neg_one_iff_not_isSquare.mp hqd
  have hd : d ≠ 0 := fun h0 ↦ hnsq ⟨0, by simp [h0]⟩
  let g (t : ℤ) : ℚ := (((dickson 2 (p : ℤ) (k - 2)).eval t : ℤ) : ℚ)
  have hw : Even (k - 2) := by
    obtain ⟨m, rfl⟩ := hkeven
    have hm : 2 ≤ m := by linarith [hk4]
    exact ⟨m - 1, by omega⟩
  have hg_even (t : ℤ) : g (-t) = g t := by
    dsimp [g]; rw [dickson_two_eval_neg_of_even (p : ℤ) t hw]
  push_cast
  change (∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1),
      g (freyCurve (1 : ZMod p) (-(lam : ZMod p))).frobeniusTrace) = _
  rw [sum_Icc_two_sub_one_eq_sum_fiber4 hp2 h2 g]
  have htwist_sum :
      (∑ c : IsoClass (ZMod p), (legendreFiber4 h2 c : ℚ) * g c.frobeniusTrace) =
        ∑ c : IsoClass (ZMod p),
          (legendreFiber4 h2 (twistIso h2 hd c) : ℚ) * g c.frobeniusTrace := by
    conv_lhs => rw [← Equiv.sum_comp (twistIso h2 hd)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [frobeniusTrace_twistIso hp2 h2 hd hnsq c, hg_even]
  have h2sum :
      2 * (∑ c : IsoClass (ZMod p), (legendreFiber4 h2 c : ℚ) * g c.frobeniusTrace) =
        ∑ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter (hasFullNTorsion 2),
          6 * ((2 : ℚ) / (c.autCard : ℚ)) * g c.frobeniusTrace := by
    have hdouble :
        2 * (∑ c : IsoClass (ZMod p), (legendreFiber4 h2 c : ℚ) * g c.frobeniusTrace) =
          ∑ c : IsoClass (ZMod p),
            ((legendreFiber4 h2 c : ℚ) + (legendreFiber4 h2 (twistIso h2 hd c) : ℚ)) *
              g c.frobeniusTrace := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← htwist_sum]; ring
    rw [hdouble, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases htors : hasFullNTorsion 2 c
    · rw [ite_eq_left htors, legendreFiber4_add_twistIso h2 hd hnsq htors]
    · have hnt' : ¬ hasFullNTorsion 2 (twistIso h2 hd c) :=
        mt (hasFullTwoTorsion_twistIso_iff h2 hd c).mp htors
      rw [ite_eq_right htors, legendreFiber4_eq_zero_of_not_twoTorsion h2 htors,
        legendreFiber4_eq_zero_of_not_twoTorsion h2 hnt']
      simp
  let T_set : Finset ℤ := (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ))
  have hmaps_T : ∀ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter (hasFullNTorsion 2),
      c.frobeniusTrace ∈ T_set := fun c _ ↦ trace_mem_filter_of_five_le hp5 c
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_T] at h2sum
  suffices hterm : ∀ t ∈ T_set,
      (∑ c ∈ ((Finset.univ : Finset (IsoClass (ZMod p))).filter (hasFullNTorsion 2)).filter
            (fun c ↦ c.frobeniusTrace = t),
          6 * ((2 : ℚ) / (c.autCard : ℚ)) * g c.frobeniusTrace) =
        levelHurwitzClassNumber 4 (4 * (p : ℤ) - t ^ 2).toNat * g t by
    rw [Finset.sum_congr rfl hterm] at h2sum
    change _ = (2 : ℚ)⁻¹ * ∑ t ∈ T_set, levelHurwitzClassNumber 4 (4 * (p : ℤ) - t ^ 2).toNat * g t
    linarith
  intro t ht
  have ht_lt : t ^ 2 < 4 * (p : ℤ) := (Finset.mem_filter.mp ht).2
  have hrew :
      (∑ c ∈ ((Finset.univ : Finset (IsoClass (ZMod p))).filter (hasFullNTorsion 2)).filter
            (fun c ↦ c.frobeniusTrace = t),
          6 * ((2 : ℚ) / (c.autCard : ℚ)) * g c.frobeniusTrace) =
        (6 * ∑ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 2 c),
          (2 : ℚ) / (c.autCard : ℚ)) * g t := by
    have hflt :
        ((Finset.univ : Finset (IsoClass (ZMod p))).filter (hasFullNTorsion 2)).filter
            (fun c ↦ c.frobeniusTrace = t) =
          (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 2 c) := by
      ext c; simp [and_comm]
    rw [hflt, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [(Finset.mem_filter.mp hc).2.1]
  rw [hrew]
  congr 1
  by_cases hev : (2 : ℤ) ∣ t
  · obtain ⟨s, rfl⟩ := hev
    have h2s_sq : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    have hs_lt : s ^ 2 < (p : ℤ) := by nlinarith
    let m : ℕ := ((p : ℤ) - s ^ 2).toNat
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hm_int : (m : ℤ) = (p : ℤ) - s ^ 2 := by dsimp [m]; omega
    have h4m : (4 * (p : ℤ) - (2 * s) ^ 2).toNat = 4 * m := by omega
    rw [h4m, levelHurwitzClassNumber_four_mul_four hm_pos.ne']
    by_cases hs0 : s = 0
    · subst hs0
      have hmp : m = p := by omega
      rw [mul_zero, ss_two_torsion_mass_zmod hp5 h2, hmp]
    · have hord : ¬ (p : ℤ) ∣ 2 * s := fun hdvd ↦ by
        have habs : 2 * |s| < (p : ℤ) := by
          have : (2 * |s|) ^ 2 < (p : ℤ) ^ 2 := by rw [mul_pow, sq_abs]; nlinarith
          nlinarith [abs_nonneg s]
        have hd' : (p : ℤ) ∣ 2 * |s| := by
          rcases le_or_gt 0 s with h0 | h0
          · rwa [abs_of_nonneg h0]
          · rw [abs_of_neg h0, mul_neg]; exact dvd_neg.mpr hdvd
        have := Int.le_of_dvd (by positivity) hd'
        omega
      have hdiv4 : ((4 * (p : ℤ) - (2 * s) ^ 2) / ((2 : ℕ) : ℤ) ^ 2).toNat = m := by
        have : 4 * (p : ℤ) - (2 * s) ^ 2 = 4 * (m : ℤ) := by omega
        rw [this, show ((2 : ℕ) : ℤ) ^ 2 = 4 by norm_num,
          Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
      rw [ordinary_torsion_mass_zmod hp5 (Or.inl rfl) ht_lt hord, hdiv4]
      have h2p1 : (2 : ℤ) ∣ (p : ℤ) - 1 := ⟨(p - 1) / 2, by omega⟩
      by_cases h4t : (4 : ℤ) ∣ 2 * s - ((p : ℤ) + 1)
      · rw [ite_eq_left ⟨h2p1, by simpa using h4t⟩]
      · rw [ite_eq_right (fun h ↦ h4t (by simpa using h.2))]
        have hid : (p : ℤ) + 1 - 2 * s = (m : ℤ) + (s - 1) ^ 2 := by linarith
        have hsq4 := Int.sq_emod_four (s - 1)
        have hmod2 := Int.emod_two_eq_zero_or_one (s - 1)
        have hm12 : m % 4 = 1 ∨ m % 4 = 2 := by omega
        rw [hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two hm12, mul_zero]
  · rw [levelHurwitz_zero_of_odd_trace (dvd_refl 4) hp_odd ht_lt hev]
    have hempty :
        (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 2 c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _ ⟨htr, htors⟩
      obtain ⟨-, h4⟩ := dvd_of_hasFullNTorsion_zmod hp5 (Or.inl rfl) htors
      rw [htr] at h4
      exact hev (by omega)
    rw [hempty, Finset.sum_empty, mul_zero]

/-- **Level-8 Legendre Dickson trace sum identity**: for every even `k ≥ 4` and odd prime `p`,
the sum of `D_{k-2}(a_p(λ²), p)` over `λ ∈ [2, p - 2]` equals
`2⁻¹ * ∑_{t² < 4p} H_8^*(4p - t²) D_{k-2}(t, p)`. -/
theorem sum_dickson_freyCurve_sq_eight {k p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk4 : 4 ≤ k)
    (hkeven : Even k) :
    ((∑ lam ∈ Finset.Icc (2 : ℕ) (p - 2),
        (dickson 2 (p : ℤ) (k - 2)).eval
          (freyCurve (1 : ZMod p) (-((lam : ZMod p) ^ 2))).frobeniusTrace : ℤ) : ℂ) =
      (2 : ℂ)⁻¹ *
        ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
          (levelHurwitzClassNumber 8 (4 * (p : ℤ) - t ^ 2).toNat : ℂ) *
            (dickson 2 (p : ℂ) (k - 2)).eval (t : ℂ) := by
  suffices hQ :
      ((∑ lam ∈ Finset.Icc (2 : ℕ) (p - 2),
          (dickson 2 (p : ℤ) (k - 2)).eval
            (freyCurve (1 : ZMod p) (-((lam : ZMod p) ^ 2))).frobeniusTrace : ℤ) : ℚ) =
        (2 : ℚ)⁻¹ *
          ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
            levelHurwitzClassNumber 8 (4 * (p : ℤ) - t ^ 2).toNat *
              (((dickson 2 (p : ℤ) (k - 2)).eval t : ℤ) : ℚ) by
    have hC := congrArg (Rat.cast : ℚ → ℂ) hQ
    push_cast at hC ⊢
    simp_rw [dickson_two_intCast_eval_complex] at hC ⊢
    exact hC
  by_cases hp3 : p = 3
  · subst hp3; exact sum_dickson_freyCurve_sq_eight_three
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Finite (IsoClass (ZMod p)) := finite_isoClass (ZMod p)
  let _ : Fintype (IsoClass (ZMod p)) := Fintype.ofFinite (IsoClass (ZMod p))
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  let g (t : ℤ) : ℚ := (((dickson 2 (p : ℤ) (k - 2)).eval t : ℤ) : ℚ)
  have hw : Even (k - 2) := by
    obtain ⟨m, rfl⟩ := hkeven
    have hm : 2 ≤ m := by linarith [hk4]
    exact ⟨m - 1, by omega⟩
  have hg_even (t : ℤ) : g (-t) = g t := by
    dsimp [g]; rw [dickson_two_eval_neg_of_even (p : ℤ) t hw]
  push_cast
  change (∑ lam ∈ Finset.Icc (2 : ℕ) (p - 2),
      g (freyCurve (1 : ZMod p) (-((lam : ZMod p) ^ 2))).frobeniusTrace) = _
  rw [sum_Icc_two_sub_two_sq_eq_sum_fiber8 hp5 h2 g]
  let T_set : Finset ℤ := (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ))
  let term8 (t : ℤ) : ℚ :=
    4 * ((if (8 : ℤ) ∣ (p : ℤ) + 1 - t then (1 : ℚ) else 0) *
        ∑ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 2 c),
          (2 : ℚ) / (c.autCard : ℚ)) +
      8 * ∑ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 4 c),
          (2 : ℚ) / (c.autCard : ℚ)
  have hLHS :
      2 * (∑ c : IsoClass (ZMod p), (legendreFiber8 h2 c : ℚ) * g c.frobeniusTrace) =
        ∑ t ∈ T_set, term8 t * g t := by
    have hflt :
        2 * (∑ c : IsoClass (ZMod p), (legendreFiber8 h2 c : ℚ) * g c.frobeniusTrace) =
          ∑ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter (hasFullNTorsion 2),
            4 * (((if (8 : ℤ) ∣ (p : ℤ) + 1 - c.frobeniusTrace then (1 : ℚ) else 0) +
                2 * (if hasFullNTorsion 4 c then (1 : ℚ) else 0)) *
              ((2 : ℚ) / (c.autCard : ℚ))) * g c.frobeniusTrace := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases htors : hasFullNTorsion 2 c
      · rw [ite_eq_left htors, legendreFiber8_eq h2 htors]
        by_cases h4 : hasFullNTorsion 4 c
        · rw [ite_eq_left h4, (halvableCount_eq_of_hasFullTwoTorsion htors).1 h4, ZMod.card]
          push_cast; ring
        · rw [ite_eq_right h4, (halvableCount_eq_of_hasFullTwoTorsion htors).2 h4, ZMod.card]
          push_cast; ring
      · rw [ite_eq_right htors, legendreFiber8_eq_zero_of_not_twoTorsion h2 htors]
        simp
    have hmaps_T : ∀ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter (hasFullNTorsion 2),
        c.frobeniusTrace ∈ T_set := fun c _ ↦ trace_mem_filter_of_five_le hp5 c
    rw [hflt, ← Finset.sum_fiberwise_of_maps_to hmaps_T]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hf2 :
        ((Finset.univ : Finset (IsoClass (ZMod p))).filter (hasFullNTorsion 2)).filter
            (fun c ↦ c.frobeniusTrace = t) =
          (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 2 c) := by
      ext c; simp [and_comm]
    have hf4 :
        ((Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 2 c)).filter (hasFullNTorsion 4) =
          (Finset.univ : Finset (IsoClass (ZMod p))).filter
            (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 4 c) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨htr, _⟩, h4⟩ ↦ ⟨htr, h4⟩,
        fun ⟨htr, h4⟩ ↦ ⟨⟨htr, hasFullTwoTorsion_of_hasFullFourTorsion h4⟩, h4⟩⟩
    rw [hf2]
    have hcongr : ∀ c ∈ (Finset.univ : Finset (IsoClass (ZMod p))).filter
          (fun c ↦ c.frobeniusTrace = t ∧ hasFullNTorsion 2 c),
        4 * (((if (8 : ℤ) ∣ (p : ℤ) + 1 - c.frobeniusTrace then (1 : ℚ) else 0) +
            2 * (if hasFullNTorsion 4 c then (1 : ℚ) else 0)) *
          ((2 : ℚ) / (c.autCard : ℚ))) * g c.frobeniusTrace =
        (4 * (if (8 : ℤ) ∣ (p : ℤ) + 1 - t then (1 : ℚ) else 0) * ((2 : ℚ) / (c.autCard : ℚ)) +
          8 * (if hasFullNTorsion 4 c then (2 : ℚ) / (c.autCard : ℚ) else 0)) * g t := by
      intro c hc
      rw [(Finset.mem_filter.mp hc).2.1]
      by_cases h4 : hasFullNTorsion 4 c
      · rw [ite_eq_left h4, ite_eq_left h4]; ring
      · rw [ite_eq_right h4, ite_eq_right h4]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter, hf4,
      mul_assoc]
  rw [hLHS]
  -- Pair `t` and `-t` on `T_set` by averaging `∑_{t ∈ T_set} F t` with `∑_{t ∈ T_set} F (-t)`.
  let R (t : ℤ) : ℚ := (2 : ℚ)⁻¹ * levelHurwitzClassNumber 8 (4 * (p : ℤ) - t ^ 2).toNat
  have hRHS :
      (2 : ℚ)⁻¹ *
        (∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
          levelHurwitzClassNumber 8 (4 * (p : ℤ) - t ^ 2).toNat *
            (((dickson 2 (p : ℤ) (k - 2)).eval t : ℤ) : ℚ)) =
        ∑ t ∈ T_set, R t * g t := by
    change (2 : ℚ)⁻¹ * (∑ t ∈ T_set,
        levelHurwitzClassNumber 8 (4 * (p : ℤ) - t ^ 2).toNat * g t) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [R]; ring
  rw [hRHS]
  have hneg_mem : ∀ t ∈ T_set, -t ∈ T_set := fun t ht ↦ by
    obtain ⟨hIcc, hlt⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1, h2'⟩ := Finset.mem_Icc.mp hIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, by simpa using hlt⟩
  have hsymm_sum (F : ℤ → ℚ) :
      2 * (∑ t ∈ T_set, F t * g t) = ∑ t ∈ T_set, (F t + F (-t)) * g t := by
    have hneg_sum : (∑ t ∈ T_set, F t * g t) = ∑ t ∈ T_set, F (-t) * g t := by
      refine Finset.sum_nbij' (fun t ↦ -t) (fun t ↦ -t)
        hneg_mem hneg_mem (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) (fun t _ ↦ ?_)
      rw [neg_neg, hg_even]
    simp_rw [add_mul, Finset.sum_add_distrib, ← hneg_sum]; ring
  suffices hpair : ∀ t ∈ T_set, term8 t + term8 (-t) = R t + R (-t) by
    have h1 := hsymm_sum term8
    have h2' := hsymm_sum R
    have heq : (∑ t ∈ T_set, (term8 t + term8 (-t)) * g t) =
        ∑ t ∈ T_set, (R t + R (-t)) * g t :=
      Finset.sum_congr rfl fun t ht ↦ by rw [hpair t ht]
    linarith
  intro t ht
  have ht_lt : t ^ 2 < 4 * (p : ℤ) := (Finset.mem_filter.mp ht).2
  have hR_even : R (-t) = R t := by dsimp [R]; rw [neg_sq]
  rw [hR_even]
  have hR2 : R t + R t = levelHurwitzClassNumber 8 (4 * (p : ℤ) - t ^ 2).toNat := by
    dsimp [R]; ring
  rw [hR2]
  by_cases hev : (2 : ℤ) ∣ t
  · obtain ⟨s, rfl⟩ := hev
    have h2s_sq : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    have hs_lt : s ^ 2 < (p : ℤ) := by nlinarith
    let m : ℕ := ((p : ℤ) - s ^ 2).toNat
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hm_int : (m : ℤ) = (p : ℤ) - s ^ 2 := by dsimp [m]; omega
    have h4m : (4 * (p : ℤ) - (2 * s) ^ 2).toNat = 4 * m := by omega
    rw [h4m, levelHurwitzClassNumber_eight_mul_four hm_pos.ne']
    by_cases hs0 : s = 0
    · subst hs0
      have hmp : m = p := by omega
      rw [mul_zero, neg_zero, hmp]
      dsimp only [term8]
      rw [sub_zero, ss_two_torsion_mass_zmod hp5 h2, ss_four_torsion_empty_zmod hp5, mul_zero,
        add_zero]
      have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rcases hp8 with hp8 | hp8 | hp8 | hp8
      · have hnd : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 := by omega
        have hp4 : p % 4 = 1 := by omega
        rw [ite_eq_right hnd, levelHurwitzClassNumber_eq_zero_of_mod_four (Or.inl hp4)]; ring
      · have hnd : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 := by omega
        rw [ite_eq_right hnd, levelHurwitzClassNumber_two_of_mod_eight_three hp8]; ring
      · have hnd : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 := by omega
        have hp4 : p % 4 = 1 := by omega
        rw [ite_eq_right hnd, levelHurwitzClassNumber_eq_zero_of_mod_four (Or.inl hp4)]; ring
      · have hd8 : (8 : ℤ) ∣ (p : ℤ) + 1 := ⟨(p + 1) / 8, by omega⟩
        rw [ite_eq_left hd8, levelHurwitzClassNumber_two_of_mod_eight_seven hp8]; ring
    · -- Ordinary nonzero even traces `±2 * s`.
      have hord_pos : ¬ (p : ℤ) ∣ 2 * s := fun hdvd ↦ by
        have habs : 2 * |s| < (p : ℤ) := by
          have : (2 * |s|) ^ 2 < (p : ℤ) ^ 2 := by rw [mul_pow, sq_abs]; nlinarith
          nlinarith [abs_nonneg s]
        have hd' : (p : ℤ) ∣ 2 * |s| := by
          rcases le_or_gt 0 s with h0 | h0
          · rwa [abs_of_nonneg h0]
          · rw [abs_of_neg h0, mul_neg]; exact dvd_neg.mpr hdvd
        have := Int.le_of_dvd (by positivity) hd'; omega
      have hord_neg : ¬ (p : ℤ) ∣ -(2 * s) := fun hdvd ↦ hord_pos (dvd_neg.mp hdvd)
      have hdiv4_pos : ((4 * (p : ℤ) - (2 * s) ^ 2) / ((2 : ℕ) : ℤ) ^ 2).toNat = m := by
        have : 4 * (p : ℤ) - (2 * s) ^ 2 = 4 * (m : ℤ) := by omega
        rw [this, show ((2 : ℕ) : ℤ) ^ 2 = 4 by norm_num,
          Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
      have h2p1 : (2 : ℤ) ∣ (p : ℤ) - 1 := ⟨(p - 1) / 2, by omega⟩
      have hterm_ord (t' : ℤ) (ht'_lt : t' ^ 2 < 4 * (p : ℤ)) (hord' : ¬ (p : ℤ) ∣ t')
          (hdiv' : ((4 * (p : ℤ) - t' ^ 2) / ((2 : ℕ) : ℤ) ^ 2).toNat = m) :
          term8 t' =
            4 * (if (8 : ℤ) ∣ (p : ℤ) + 1 - t' then (1 : ℚ) else 0) * hurwitzClassNumber m +
              8 * (if ((4 : ℤ) ∣ (p : ℤ) - 1) ∧ ((16 : ℤ) ∣ (p : ℤ) + 1 - t') then
                hurwitzClassNumber ((4 * (p : ℤ) - t' ^ 2) / 16).toNat else 0) := by
        dsimp only [term8]
        rw [ordinary_torsion_mass_zmod hp5 (Or.inl rfl) ht'_lt hord', hdiv',
          ordinary_torsion_mass_zmod hp5 (Or.inr rfl) ht'_lt hord']
        have h16_iff : ((16 : ℤ) ∣ t' - ((p : ℤ) + 1)) ↔ (16 : ℤ) ∣ (p : ℤ) + 1 - t' := by
          rw [show t' - ((p : ℤ) + 1) = -((p : ℤ) + 1 - t') by ring, dvd_neg]
        simp only [Nat.cast_ofNat, show (2 : ℤ) ^ 2 = 4 by norm_num,
          show (4 : ℤ) ^ 2 = 16 by norm_num, h16_iff]
        congr 1
        by_cases h8 : (8 : ℤ) ∣ (p : ℤ) + 1 - t'
        · have h4' : (4 : ℤ) ∣ t' - ((p : ℤ) + 1) := by
            obtain ⟨q, hq⟩ := h8; exact ⟨-2 * q, by linarith⟩
          rw [ite_eq_left h8, ite_eq_left ⟨h2p1, h4'⟩]; ring
        · rw [ite_eq_right h8]; ring
      rw [hterm_ord (2 * s) ht_lt hord_pos hdiv4_pos,
        hterm_ord (-(2 * s)) (by simpa using ht_lt) hord_neg (by simpa using hdiv4_pos)]
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases Int.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- `s = 2 * r` is even.
        have hs_eq : s = 2 * r := by omega
        subst hs_eq
        have h4r : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        rcases hp_mod with hp1 | hp3'
        · have hm1 : m % 4 = 1 := by omega
          have hn8a : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 - 2 * (2 * r) := by omega
          have hn8b : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 + 2 * (2 * r) := by omega
          have hn16a : ¬ (16 : ℤ) ∣ (p : ℤ) + 1 - 2 * (2 * r) := by omega
          have hn16b : ¬ (16 : ℤ) ∣ (p : ℤ) + 1 + 2 * (2 * r) := by omega
          simp [sub_neg_eq_add, hn8a, hn8b, hn16a, hn16b,
            levelHurwitzClassNumber_eq_zero_of_mod_four (Or.inl hm1)]
        · have hn4p : ¬ (4 : ℤ) ∣ (p : ℤ) - 1 := by omega
          have h2rr : (2 : ℤ) ∣ r * (r - 1) := by
            rcases Int.even_or_odd r with ⟨q, rfl⟩ | ⟨q, rfl⟩
            · exact ⟨q * (2 * q - 1), by ring⟩
            · exact ⟨(2 * q + 1) * q, by ring⟩
          obtain ⟨q, hq⟩ := h2rr
          have hid_a : (p : ℤ) + 1 - 2 * (2 * r) = (m : ℤ) + 1 + 8 * q := by
            have h8q : (2 * r) ^ 2 - 4 * r = 8 * q := by linear_combination 4 * hq
            linear_combination -hm_int + h8q
          have hid_b : (p : ℤ) + 1 + 2 * (2 * r) = (m : ℤ) + 1 + 8 * (q + r) := by linarith
          have hm8 : m % 8 = 3 ∨ m % 8 = 7 := by omega
          rcases hm8 with hm3 | hm7
          · have hn8a : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 - 2 * (2 * r) := by rw [hid_a]; omega
            have hn8b : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 + 2 * (2 * r) := by rw [hid_b]; omega
            simp [sub_neg_eq_add, hn4p, hn8a, hn8b,
              levelHurwitzClassNumber_two_of_mod_eight_three hm3]
          · have hd8a : (8 : ℤ) ∣ (p : ℤ) + 1 - 2 * (2 * r) := by
              rw [hid_a]; exact ⟨(m + 1) / 8 + q, by omega⟩
            have hd8b : (8 : ℤ) ∣ (p : ℤ) + 1 + 2 * (2 * r) := by
              rw [hid_b]; exact ⟨(m + 1) / 8 + q + r, by omega⟩
            simp only [sub_neg_eq_add, hn4p, false_and, ↓reduceIte, hd8a, hd8b,
              levelHurwitzClassNumber_two_of_mod_eight_seven hm7]
            ring
      · -- `s = 2 * r + 1` is odd.
        subst hr
        have h2rr : (2 : ℤ) ∣ r * (r + 1) := by
          rcases Int.even_or_odd r with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · exact ⟨q * (2 * q + 1), by ring⟩
          · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
        obtain ⟨q, hq⟩ := h2rr
        have hssq : (2 * r + 1) ^ 2 = 8 * q + 1 := by linear_combination 4 * hq
        rcases hp_mod with hp1 | hp3'
        · have h4p : (4 : ℤ) ∣ (p : ℤ) - 1 := ⟨(p - 1) / 4, by omega⟩
          let u : ℕ := (p - 1) / 4
          have hu_eq : (p : ℤ) = 4 * (u : ℤ) + 1 := by dsimp [u]; omega
          let n₀ : ℕ := m / 4
          have hm_4n : m = 4 * n₀ := by dsimp [n₀]; omega
          have hn₀_pos : 0 < n₀ := by omega
          have hn₀_int : (n₀ : ℤ) = (u : ℤ) - r ^ 2 - r := by
            have : 4 * (n₀ : ℤ) = (m : ℤ) := by exact_mod_cast hm_4n.symm
            have : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
            linarith
          have hdiv16_a : ((4 * (p : ℤ) - (2 * (2 * r + 1)) ^ 2) / 16).toNat = n₀ := by
            have : 4 * (p : ℤ) - (2 * (2 * r + 1)) ^ 2 = 16 * (n₀ : ℤ) := by
              have : (m : ℤ) = 4 * (n₀ : ℤ) := by exact_mod_cast hm_4n
              linarith
            rw [this, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
          have hdiv16_b : ((4 * (p : ℤ) - (-(2 * (2 * r + 1))) ^ 2) / 16).toNat = n₀ := by
            simpa using hdiv16_a
          rw [hdiv16_a, hdiv16_b, hm_4n, levelHurwitzClassNumber_two_mul_four hn₀_pos.ne']
          set a : ℤ := (u : ℤ) - r
          set b : ℤ := (u : ℤ) + r + 1
          have hA : (p : ℤ) + 1 - 2 * (2 * r + 1) = 4 * a := by dsimp [a]; linarith
          have hB : (p : ℤ) + 1 - -(2 * (2 * r + 1)) = 4 * b := by dsimp [b]; linarith
          have hab_sum : a + b = 2 * (u : ℤ) + 1 := by dsimp [a, b]; ring
          have hab_prod : a * b = (u : ℤ) ^ 2 + (n₀ : ℤ) := by
            dsimp [a, b]; rw [hn₀_int]; ring
          rw [hA, hB]
          have h8_sum :
              (if (8 : ℤ) ∣ 4 * a then (1 : ℚ) else 0) +
                (if (8 : ℤ) ∣ 4 * b then (1 : ℚ) else 0) = 1 := by
            rcases Int.even_or_odd a with ⟨v, hv⟩ | ⟨v, hv⟩
            · have hd8a : (8 : ℤ) ∣ 4 * a := ⟨v, by linarith⟩
              have hn8b : ¬ (8 : ℤ) ∣ 4 * b := by omega
              simp [hd8a, hn8b]
            · have hn8a : ¬ (8 : ℤ) ∣ 4 * a := by omega
              have hd8b : (8 : ℤ) ∣ 4 * b := ⟨(u : ℤ) - v, by omega⟩
              simp [hn8a, hd8b]
          have h16_sum :
              ((if ((4 : ℤ) ∣ (p : ℤ) - 1) ∧ ((16 : ℤ) ∣ 4 * a) then
                  hurwitzClassNumber n₀ else 0) +
                (if ((4 : ℤ) ∣ (p : ℤ) - 1) ∧ ((16 : ℤ) ∣ 4 * b) then
                  hurwitzClassNumber n₀ else 0)) = hurwitzClassNumber n₀ := by
            simp only [h4p, true_and]
            have hcase_even (e o : ℤ) (he : Even e) (heo : e + o = 2 * (u : ℤ) + 1)
                (hprod : e * o = (u : ℤ) ^ 2 + (n₀ : ℤ)) :
                (if (16 : ℤ) ∣ 4 * e then hurwitzClassNumber n₀ else 0) +
                  (if (16 : ℤ) ∣ 4 * o then hurwitzClassNumber n₀ else 0) =
                hurwitzClassNumber n₀ := by
              obtain ⟨v, rfl⟩ := he
              have hno : ¬ (16 : ℤ) ∣ 4 * o := by omega
              rw [ite_eq_right hno, add_zero]
              rcases Int.even_or_odd v with ⟨w, rfl⟩ | ⟨w, rfl⟩
              · have hde : (16 : ℤ) ∣ 4 * (w + w + (w + w)) := ⟨w, by ring⟩
                rw [ite_eq_left hde]
              · have hne : ¬ (16 : ℤ) ∣ 4 * (2 * w + 1 + (2 * w + 1)) := by omega
                rw [ite_eq_right hne]
                have ho_eq : o = 2 * (u : ℤ) - 4 * w - 1 := by linarith
                have hn_eq : (n₀ : ℤ) = 2 - (u : ℤ) ^ 2 +
                    4 * (2 * (u : ℤ) * w + (u : ℤ) - 4 * w ^ 2 - 3 * w - 1) := by
                  rw [ho_eq] at hprod; linear_combination -hprod
                have hu4 := Int.sq_emod_four (u : ℤ)
                have hu2 := Int.emod_two_eq_zero_or_one (u : ℤ)
                have hn12 : n₀ % 4 = 1 ∨ n₀ % 4 = 2 := by omega
                rw [hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two hn12]
            rcases Int.even_or_odd a with ha | ⟨v, hv⟩
            · exact hcase_even a b ha hab_sum hab_prod
            · rw [add_comm]
              exact hcase_even b a ⟨(u : ℤ) - v, by omega⟩ (by linarith)
                (by linear_combination hab_prod)
          linear_combination 4 * hurwitzClassNumber (4 * n₀) * h8_sum + 8 * h16_sum
        · have hm2 : m % 4 = 2 := by omega
          have hn8a : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 - 2 * (2 * r + 1) := by omega
          have hn8b : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 + 2 * (2 * r + 1) := by omega
          have hn16a : ¬ (16 : ℤ) ∣ (p : ℤ) + 1 - 2 * (2 * r + 1) := by omega
          have hn16b : ¬ (16 : ℤ) ∣ (p : ℤ) + 1 + 2 * (2 * r + 1) := by omega
          simp [sub_neg_eq_add, hn8a, hn8b, hn16a, hn16b,
            levelHurwitzClassNumber_eq_zero_of_mod_four (Or.inr hm2)]
  · -- Odd `t`: both `term8 (±t)` and `H_8^*(4p - t²)` vanish.
    have hev_neg : ¬ (2 : ℤ) ∣ -t := fun h ↦ hev (dvd_neg.mp h)
    have hzero_term (t' : ℤ) (hodd' : ¬ (2 : ℤ) ∣ t') : term8 t' = 0 := by
      have hempty2 :
          (Finset.univ : Finset (IsoClass (ZMod p))).filter
              (fun c ↦ c.frobeniusTrace = t' ∧ hasFullNTorsion 2 c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c _ ⟨htr, htors⟩
        obtain ⟨-, h4⟩ := dvd_of_hasFullNTorsion_zmod hp5 (Or.inl rfl) htors
        rw [htr] at h4; exact hodd' (by omega)
      have hempty4 :
          (Finset.univ : Finset (IsoClass (ZMod p))).filter
              (fun c ↦ c.frobeniusTrace = t' ∧ hasFullNTorsion 4 c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c _ ⟨htr, htors⟩
        obtain ⟨-, h16⟩ := dvd_of_hasFullNTorsion_zmod hp5 (Or.inr rfl) htors
        rw [htr] at h16; exact hodd' (by omega)
      dsimp [term8]; rw [hempty2, hempty4]; simp
    rw [hzero_term t hev, hzero_term (-t) hev_neg,
      levelHurwitz_zero_of_odd_trace ⟨2, rfl⟩ hp_odd ht_lt hev, add_zero]

end MainTheorems

end ModularForm
