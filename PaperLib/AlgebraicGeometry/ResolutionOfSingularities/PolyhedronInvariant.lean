/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronPreparation
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronTransform

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.RingTheory.Filtration

/-!
# Hironaka Full Preparation, Canonical `δ`-Invariance, and Blowup Bounds

This module proves the core characteristic-polyhedron invariance and transformation bounds powering
the Cossart–Piltant / Hironaka local termination theorem (`PolyhedronTermination.lean`):

1. **Full Hironaka Preparation (`IsVertexSolvable`, `IsHironakaPrepared`,
   `exists_hironakaPrepared`)**: in any complete 3-dimensional regular local ring `(S, 𝔪)` where
   `2 ≤ m`, `f ∈ 𝔪^m`, and no prime square divides `f`, any regular system of parameters `(u,v,z)`
   can be shifted in `z` to `(u, v, z')` with `¬ IsDiagonalSolvable`, no solvable integer vertex
   `(a, b) ∈ ℕ × ℕ`, `deltaInv ≤ deltaInv' < ⊤`, `leftmostA ≤ leftmostA'`, and
   `z' - z ∈ 𝔪^2` whenever `1 < deltaInv`.
2. **Axis Uniqueness (`isAxisPrepared_of_isHironakaPrepared`, `span_curve_eq_of_isAxisPrepared`)**:
   if `(u, v, z)` is Hironaka-prepared and `f ∈ (u, z̃)^m` with `z`-regularity, then
   `Ideal.span {u, z̃} = Ideal.span {u, z}`.
3. **Canonical `δ`-Maximality & Preservation under Coordinate Blowups**:
   - `deltaInv_le_of_not_diagSolvable`: for `1 < deltaInv < ⊤` and `¬ IsDiagonalSolvable`,
     `deltaInv (u, v, z) f m` maximizes `deltaInv` over all regular systems of parameters.
   - Automatic preservation of `IsHironakaPrepared` and exact `leftmostA`/`leftmostB` laws under
     curve blowups `V(u, z)`, `V(v, z)` and origin point blowups (`u`-chart, `v`-chart).
4. **Translation and Non-Rational Point Bounds**:
   - `leftmostB` does not increase under `u`-chart translations (`v' = v/u - c`), even after
     re-preparing `z'`.
   - `leftmostB` strictly drops under non-rational `u`-chart point blowups (`deg P ≥ 2`), even
     after re-preparing `z'`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial
open TauCeti

namespace AlgebraicGeometry

/-! ### 1. Full Hironaka Vertex Preparation in Complete 3D Regular Local Rings -/

section HironakaPreparation

variable {S : Type u} [CommRing S]

/-- A lattice point `(a, b) ∈ ℕ × ℕ` (`1 ≤ a + b`) is a **solvable vertex** of `(u, v, z)` for
`(f, m)` if some positive weight line `a * α + b * β = 1` supports `Δ(f; u, v; z)` and the
weighted initial form along it is a pure `m`-th power `C c * (X 2 + C lam * X 0^a * X 1^b)^m`
with `lam ≠ 0`. -/
def IsVertexSolvable [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m a b : ℕ) : Prop :=
  ∃ (α β : ℚ) (hα : 0 < α) (hβ : 0 < β),
    (a : ℚ) * α + (b : ℚ) * β = 1 ∧
    ∃ (hf : f ∈ weightedIdeal u v z α β m) (c lam : ResidueField S),
      c ≠ 0 ∧ lam ≠ 0 ∧
      weightedInitialForm hdim hspan hα hβ m hf =
        C c * (X 2 + C lam * X 0 ^ a * X 1 ^ b) ^ m

/-- A regular system of parameters `(u, v, z)` is **Hironaka-prepared** for `(f, m)` if it is
neither diagonally solvable nor has any solvable lattice vertex `(a, b) ∈ ℕ × ℕ` with `1 ≤ a + b`.
-/
def IsHironakaPrepared [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ) : Prop :=
  ¬ IsDiagonalSolvable hdim hspan f m ∧
    ∀ a b : ℕ, 1 ≤ a + b → ¬ IsVertexSolvable hdim hspan f m a b

private lemma weight_shift_le {α β : ℚ} {a b i j l t : ℕ}
    (hw : 1 ≤ (a : ℚ) * α + (b : ℚ) * β) (htl : t ≤ l) :
    (i : ℚ) * α + (j : ℚ) * β + (l : ℚ) ≤
      ((i + a * (l - t) : ℕ) : ℚ) * α + ((j + b * (l - t) : ℕ) : ℚ) * β + (t : ℚ) := by
  have hsub : ((l - t : ℕ) : ℚ) = (l : ℚ) - (t : ℚ) := Nat.cast_sub htl
  have hnn : (0 : ℚ) ≤ (l : ℚ) - (t : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr htl)
  push_cast; rw [hsub]
  have h1 : ((i : ℚ) + (a : ℚ) * ((l : ℚ) - (t : ℚ))) * α +
      ((j : ℚ) + (b : ℚ) * ((l : ℚ) - (t : ℚ))) * β + (t : ℚ) =
      ((i : ℚ) * α + (j : ℚ) * β + (l : ℚ)) +
        ((l : ℚ) - (t : ℚ)) * ((a : ℚ) * α + (b : ℚ) * β - 1) := by ring
  rw [h1]; nlinarith

private lemma weightedIdeal_param_change_z_ge_aux {u v z r : S} {α β q : ℚ} {a b : ℕ}
    (hw : 1 ≤ (a : ℚ) * α + (b : ℚ) * β) :
    weightedIdeal u v (z + r * u ^ a * v ^ b) α β q ≤ weightedIdeal u v z α β q := by
  refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hwl, rfl⟩
  rw [add_pow, Finset.mul_sum]; refine Ideal.sum_mem _ fun t ht ↦ ?_
  rw [show u ^ i * v ^ j * (z ^ t * (r * u ^ a * v ^ b) ^ (l - t) * (l.choose t : S)) =
      (r ^ (l - t) * (l.choose t : S)) *
        (u ^ (i + a * (l - t)) * v ^ (j + b * (l - t)) * z ^ t) by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring]
  exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdeal u v z
    (hwl.trans (weight_shift_le hw (Finset.mem_range_succ_iff.mp ht))))

private lemma weightedIdealGT_param_change_z_ge_aux {u v z r : S} {α β q : ℚ} {a b : ℕ}
    (hw : 1 ≤ (a : ℚ) * α + (b : ℚ) * β) :
    weightedIdealGT u v (z + r * u ^ a * v ^ b) α β q ≤ weightedIdealGT u v z α β q := by
  refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hwl, rfl⟩
  rw [add_pow, Finset.mul_sum]; refine Ideal.sum_mem _ fun t ht ↦ ?_
  rw [show u ^ i * v ^ j * (z ^ t * (r * u ^ a * v ^ b) ^ (l - t) * (l.choose t : S)) =
      (r ^ (l - t) * (l.choose t : S)) *
        (u ^ (i + a * (l - t)) * v ^ (j + b * (l - t)) * z ^ t) by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring]
  exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z
    (hwl.trans_le (weight_shift_le hw (Finset.mem_range_succ_iff.mp ht))))

private lemma adic_limit [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (seq : ℕ → S) (hdiff : ∀ {i j : ℕ}, i ≤ j → seq j - seq i ∈ maximalIdeal S ^ i) :
    ∃ L : S, ∀ k : ℕ, L - seq k ∈ maximalIdeal S ^ k := by
  have hcauchy : ∀ {i j : ℕ}, i ≤ j →
      seq i ≡ seq j [SMOD (maximalIdeal S ^ i • (⊤ : Submodule S S))] := by
    intro i j hij
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
    simpa [neg_sub] using neg_mem (hdiff hij)
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (I := maximalIdeal S) (M := S) inferInstance (f := seq) hcauchy
  refine ⟨L, fun k ↦ ?_⟩
  have hk := hL k
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id] at hk
  simpa [neg_sub] using neg_mem hk

private lemma eq_of_sub_mem_pow_all [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    {x y : S} (h : ∀ k : ℕ, x - y ∈ maximalIdeal S ^ k) : x = y := by
  refine sub_eq_zero.mp (IsHausdorff.haus (I := maximalIdeal S) (M := S) inferInstance (x - y)
    fun k ↦ ?_)
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
  exact h k

/-- Monotonicity of `weightedIdeal` under `z ↦ z + r * u^a * v^b` whenever `1 ≤ a * α + b * β`. -/
theorem weightedIdeal_le_param_change_z_of_ge {u v z r : S} {α β q : ℚ} {a b : ℕ}
    (hw : 1 ≤ (a : ℚ) * α + (b : ℚ) * β) :
    weightedIdeal u v z α β q ≤ weightedIdeal u v (z + r * u ^ a * v ^ b) α β q := by
  have h := weightedIdeal_param_change_z_ge_aux (u := u) (v := v)
    (z := z + r * u ^ a * v ^ b) (r := -r) (q := q) hw
  simpa [neg_mul, add_neg_cancel_right] using h

/-- Strict-inequality counterpart of `weightedIdeal_le_param_change_z_of_ge`. -/
theorem weightedIdealGT_le_param_change_z_of_ge {u v z r : S} {α β q : ℚ} {a b : ℕ}
    (hw : 1 ≤ (a : ℚ) * α + (b : ℚ) * β) :
    weightedIdealGT u v z α β q ≤ weightedIdealGT u v (z + r * u ^ a * v ^ b) α β q := by
  have h := weightedIdealGT_param_change_z_ge_aux (u := u) (v := v)
    (z := z + r * u ^ a * v ^ b) (r := -r) (q := q) hw
  simpa [neg_mul, add_neg_cancel_right] using h

/-- If `(a, b) ∈ Δ(f; u, v; z)`, shifting `z ↦ z + r * u^a * v^b` shrinks the Newton polyhedron:
`Δ(f; u, v; z') ⊆ Δ(f; u, v; z)`. -/
theorem inNewtonPolyhedron_of_param_change_z {u v z r f : S} {a b m : ℕ}
    (hab_in : inNewtonPolyhedron u v z f m (a, b)) {p : ℚ × ℚ}
    (hp' : inNewtonPolyhedron u v (z + r * u ^ a * v ^ b) f m p) :
    inNewtonPolyhedron u v z f m p := by
  refine ⟨hp'.1, hp'.2.1, fun α β hα hβ hf ↦ ?_⟩
  have hw : 1 ≤ (a : ℚ) * α + (b : ℚ) * β := hab_in.2.2 α β hα hβ hf
  exact hp'.2.2 α β hα hβ (weightedIdeal_le_param_change_z_of_ge hw hf)

/-- Every solvable vertex `(a, b)` belongs to `polyhedronPoints` (hence to `Δ`). -/
theorem mem_polyhedronPoints_of_isVertexSolvable [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m a b : ℕ} (hm : 1 ≤ m) (hsolv : IsVertexSolvable hdim hspan f m a b) :
    ((a : ℚ), (b : ℚ)) ∈ polyhedronPoints hdim hspan f m := by
  obtain ⟨α, β, hα, hβ, hw, hf, c, lam, hc, hlam, hinit⟩ := hsolv
  let s : Fin 3 →₀ ℕ := Finsupp.single 0 (m * a) + Finsupp.single 1 (m * b)
  have hs0 : s 0 = m * a := by simp [s]
  have hs1 : s 1 = m * b := by simp [s]
  have hs2 : s 2 = 0 := by simp [s]
  have hws : monomialWeight α β s = (m : ℚ) := by
    rw [monomialWeight_def, hs0, hs1, hs2]; push_cast
    calc (m : ℚ) * (a : ℚ) * α + (m : ℚ) * (b : ℚ) * β + 0
        = (m : ℚ) * ((a : ℚ) * α + (b : ℚ) * β) := by ring
      _ = (m : ℚ) := by rw [hw, mul_one]
  have hcoeff := congrArg (fun p ↦ p.coeff s) hinit
  rw [coeff_weightedInitialForm] at hcoeff
  simp only [hws, ↓reduceIte] at hcoeff
  have hpow : (C c * (X 2 + C lam * X 0 ^ a * X 1 ^ b :
      MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s = c * lam ^ m := by
    rw [add_pow, Finset.mul_sum, coeff_sum]
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        mul_pow, ← pow_mul, ← map_pow, ← mul_assoc]
      rw [show (C c * C (lam ^ m) : MvPolynomial (Fin 3) (ResidueField S)) *
          X 0 ^ (a * m) * X 1 ^ (b * m) =
          monomial s (c * lam ^ m) by
        rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow, mul_comm a m,
          mul_comm b m]
        ring]
      simp
    · intro k _ hk0
      have hterm : (C c * (X 2 ^ k * (C lam * X 0 ^ a * X 1 ^ b) ^ (m - k) *
          (m.choose k : MvPolynomial (Fin 3) (ResidueField S)))).coeff s = 0 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← map_pow]
        have hmon : C c * (X 2 ^ k * (C (lam ^ (m - k)) * X 0 ^ (a * (m - k)) *
            X 1 ^ (b * (m - k))) * (m.choose k : MvPolynomial (Fin 3) (ResidueField S))) =
            monomial (Finsupp.single 0 (a * (m - k)) + Finsupp.single 1 (b * (m - k)) +
              Finsupp.single 2 k) (c * lam ^ (m - k) * (m.choose k : ResidueField S)) := by
          rw [monomial_eq,
            Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [map_mul]; ring
        rw [hmon, coeff_monomial]
        split_ifs with h
        · exfalso
          have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) h
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), zero_add, hs2] at this
          exact hk0 this
        · rfl
      exact hterm
    · intro h0; exact absurd (Finset.mem_range_succ_iff.mpr (Nat.zero_le m)) h0
  rw [hpow] at hcoeff
  have hcs : taylorCoeff hdim hspan f s ≠ 0 := by
    rw [hcoeff]; exact mul_ne_zero hc (pow_ne_zero m hlam)
  refine ⟨s, by omega, hcs, Prod.ext ?_ ?_⟩
  · rw [projPoint_fst_eq, hs0, hs2, Nat.cast_zero, sub_zero, Nat.cast_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  · rw [projPoint_snd_eq, hs1, hs2, Nat.cast_zero, sub_zero, Nat.cast_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Every point `p ∈ Δ(f; u, v; z)` satisfies `leftmostA ≤ p.1`. -/
theorem leftmostA_le_of_inNewtonPolyhedron [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {p : ℚ × ℚ} (hp : inNewtonPolyhedron u v z f m p)
    (hne : (polyhedronPoints hdim hspan f m).Nonempty) :
    leftmostA hdim hspan f m ≤ (p.1 : WithTop ℚ) := by
  obtain ⟨a, _, _, _, hA, _, _, _, _⟩ := exists_leftmostVertex hdim hspan f m hne
  rw [hA, WithTop.coe_le_coe]
  by_contra hlt; push Not at hlt
  have ha_pos : 0 < a := lt_of_le_of_lt hp.1 hlt
  have hsub_pos : 0 < 1 - p.1 / a := by rw [sub_pos, div_lt_one ha_pos]; exact hlt
  obtain ⟨N, hN⟩ := exists_nat_gt ((p.2 + 1) / (1 - p.1 / a))
  have hNpos : (0 : ℚ) < (N : ℚ) :=
    lt_of_lt_of_le (div_pos (by linarith [hp.2.1]) hsub_pos) hN.le
  have hf_w : f ∈ weightedIdeal u v z a⁻¹ (N : ℚ)⁻¹ m := by
    rw [mem_weightedIdeal_iff_polyhedronPoints hdim hspan (inv_pos.mpr ha_pos)
      (inv_pos.mpr hNpos) m f]
    intro q hq
    have hqa : a ≤ q.1 := WithTop.coe_le_coe.mp (hA ▸ leftmostA_le_projPoint hdim hspan f m hq)
    have hqb : 0 ≤ q.2 := (polyhedronPoints_subset_newtonPolyhedron hdim hspan f m hq).2.1
    have h1 : 1 ≤ q.1 * a⁻¹ := by rw [← div_eq_mul_inv, one_le_div ha_pos]; exact hqa
    have h2 : 0 ≤ q.2 * (N : ℚ)⁻¹ := mul_nonneg hqb (inv_nonneg.mpr hNpos.le)
    linarith
  have hge := hp.2.2 a⁻¹ (N : ℚ)⁻¹ (inv_pos.mpr ha_pos) (inv_pos.mpr hNpos) hf_w
  have hb_lt : p.2 / (N : ℚ) < 1 - p.1 / a := by
    rw [div_lt_iff₀ hNpos]; have := (div_lt_iff₀ hsub_pos).mp hN; linarith
  rw [div_eq_mul_inv, div_eq_mul_inv] at hb_lt
  linarith

/-- Shrinking `Δ` never decreases `leftmostA`. -/
theorem leftmostA_le_of_inNewtonPolyhedron_subset [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z' : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u, v, z'} = maximalIdeal S) (f : S) (m : ℕ)
    (hsub : ∀ p, inNewtonPolyhedron u v z' f m p → inNewtonPolyhedron u v z f m p) :
    leftmostA hdim hspan f m ≤ leftmostA hdim hspan' f m := by
  by_cases hemp' : polyhedronPoints hdim hspan' f m = ∅
  · rw [(leftmostA_eq_top_iff hdim hspan' f m).mpr hemp']; exact le_top
  · obtain ⟨a', b', _, _, hA', _, hp', _, _⟩ :=
      exists_leftmostVertex hdim hspan' f m (Set.nonempty_iff_ne_empty.mpr hemp')
    rw [hA']
    have hp_in : inNewtonPolyhedron u v z f m (a', b') :=
      hsub _ (polyhedronPoints_subset_newtonPolyhedron hdim hspan' f m hp')
    by_cases hemp : polyhedronPoints hdim hspan f m = ∅
    · exfalso
      obtain ⟨N, hN⟩ := exists_nat_gt (a' + b' + 1)
      have hpos : (0 : ℚ) < (N : ℚ) := by linarith [hp_in.1, hp_in.2.1]
      have hf_w : f ∈ weightedIdeal u v z (N : ℚ)⁻¹ (N : ℚ)⁻¹ m :=
        (mem_weightedIdeal_iff_polyhedronPoints hdim hspan (inv_pos.mpr hpos)
          (inv_pos.mpr hpos) m f).mpr (by rw [hemp]; simp)
      have hge := hp_in.2.2 _ _ (inv_pos.mpr hpos) (inv_pos.mpr hpos) hf_w
      have hmul : (a' * (N : ℚ)⁻¹ + b' * (N : ℚ)⁻¹) * (N : ℚ) = a' + b' := by field_simp
      have := mul_le_mul_of_nonneg_right hge hpos.le
      linarith
    · exact leftmostA_le_of_inNewtonPolyhedron hdim hspan hp_in
        (Set.nonempty_iff_ne_empty.mpr hemp)

/-- Any shift `z' = z + r * u^a * v^b` with `(a, b) ∈ Δ` (so `a + b ≥ deltaInv`) preserves
`deltaInv = d` and `¬ IsDiagonalSolvable` whenever `¬ IsDiagonalSolvable` holds initially. -/
theorem deltaInv_and_not_diagSolv_of_vertex_shift [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z r f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m a b : ℕ} (hab : 1 ≤ a + b) {d : ℚ} (hd : 0 < d)
    (hδ : deltaInv hdim hspan f m = (d : WithTop ℚ))
    (hnd : ¬ IsDiagonalSolvable hdim hspan f m)
    (hle_sum : d ≤ (a : ℚ) + (b : ℚ)) :
    let z' := z + r * u ^ a * v ^ b
    have hspan' : Ideal.span {u, v, z'} = maximalIdeal S := (span_param_change_z hab).trans hspan
    deltaInv hdim hspan' f m = (d : WithTop ℚ) ∧ ¬ IsDiagonalSolvable hdim hspan' f m := by
  intro z' hspan'
  have hinv : 0 < d⁻¹ := inv_pos.mpr hd
  have hw_ge : 1 ≤ (a : ℚ) * d⁻¹ + (b : ℚ) * d⁻¹ := by
    rw [← add_mul, ← div_eq_mul_inv, one_le_div hd]; exact hle_sum
  have hf_w : f ∈ weightedIdeal u v z d⁻¹ d⁻¹ m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd).mp (le_of_eq hδ.symm)
  have hf'_w : f ∈ weightedIdeal u v z' d⁻¹ d⁻¹ m :=
    weightedIdeal_le_param_change_z_of_ge hw_ge hf_w
  have hδ_le : (d : WithTop ℚ) ≤ deltaInv hdim hspan' f m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim hspan' f m hd).mpr hf'_w
  by_cases hgt : d < (a : ℚ) + (b : ℚ)
  · have hdiff_gt : r * u ^ a * v ^ b ∈ weightedIdealGT u v z d⁻¹ d⁻¹ 1 := by
      rw [mul_assoc]
      refine Ideal.mul_mem_left _ r ?_
      simpa using monomial_mem_weightedIdealGT u v z (α := d⁻¹) (β := d⁻¹) (r := 1)
        (i := a) (j := b) (l := 0) (by
          rw [Nat.cast_zero, add_zero, ← add_mul, ← div_eq_mul_inv]
          exact (one_lt_div hd).mpr hgt)
    have hgt_eq : weightedIdealGT u v z' d⁻¹ d⁻¹ m = weightedIdealGT u v z d⁻¹ d⁻¹ m :=
      le_antisymm (weightedIdealGT_param_change_z_ge_aux hw_ge)
        (weightedIdealGT_le_param_change_z_of_ge hw_ge)
    have hwin_eq : weightedInitialForm hdim hspan' hinv hinv m hf'_w =
        weightedInitialForm hdim hspan hinv hinv m hf_w := by
      classical
      obtain ⟨Ngt, hNgt⟩ := span_pow_le_weightedIdealGT u v z hinv hinv (m : ℚ)
      let P_t := taylorPoly hdim hspan f Ngt
      let F : MvPolynomial (Fin 3) S :=
        ∑ s ∈ P_t.support.filter (fun s ↦ monomialWeight d⁻¹ d⁻¹ s = (m : ℚ)),
          monomial s (P_t.coeff s)
      have hF_hom : IsWeightedHomogeneous3 d⁻¹ d⁻¹ m F := fun s hs ↦ by
        rw [mem_support_iff] at hs; dsimp only [F] at hs; rw [coeff_sum] at hs
        by_contra hne
        apply hs
        exact Finset.sum_eq_zero fun t ht ↦ by
          rw [coeff_monomial]; split_ifs with hts
          · exfalso; exact hne (hts ▸ (Finset.mem_filter.mp ht).2)
          · rfl
      have hsub : f - eval (paramTuple u v z) F ∈ weightedIdealGT u v z d⁻¹ d⁻¹ m := by
        have hrem := sub_eval_taylorPoly_eq_remainder hdim hspan f Ngt
        have hP_ge : ∀ t ∈ P_t.support, (m : ℚ) ≤ monomialWeight d⁻¹ d⁻¹ t := fun t ht ↦ by
          have ht' := mem_support_iff.mp ht
          dsimp only [P_t] at ht'; rw [coeff_taylorPoly] at ht'
          split_ifs at ht' with hltM
          · exact (mem_weightedIdeal_iff_taylorCoeff hdim hspan hinv hinv m f).mp hf_w t
              (fun h0 ↦ ht' (by rw [h0, residueSection_zero]))
          · exact absurd rfl ht'
        have hsplit : P_t = F +
            ∑ t ∈ P_t.support.filter (fun t ↦ monomialWeight d⁻¹ d⁻¹ t ≠ (m : ℚ)),
              monomial t (P_t.coeff t) := by
          conv_lhs => rw [P_t.as_sum]
          exact (Finset.sum_filter_add_sum_filter_not P_t.support
            (fun t ↦ monomialWeight d⁻¹ d⁻¹ t = (m : ℚ))
            (f := fun t ↦ monomial t (P_t.coeff t))).symm
        have hgt_sum : eval (paramTuple u v z)
            (∑ t ∈ P_t.support.filter (fun t ↦ monomialWeight d⁻¹ d⁻¹ t ≠ (m : ℚ)),
              monomial t (P_t.coeff t)) ∈ weightedIdealGT u v z d⁻¹ d⁻¹ m := by
          rw [map_sum]; refine Ideal.sum_mem _ fun t ht ↦ ?_
          have hgt_t : (m : ℚ) < monomialWeight d⁻¹ d⁻¹ t :=
            lt_of_le_of_ne (hP_ge t (Finset.mem_filter.mp ht).1)
              (Ne.symm (Finset.mem_filter.mp ht).2)
          rw [monomialWeight_def] at hgt_t
          rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
            paramTuple_zero, paramTuple_one, paramTuple_two]
          exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z hgt_t)
        have hrem_mem : (taylorRemainder hdim hspan f Ngt).1 ∈ weightedIdealGT u v z d⁻¹ d⁻¹ m :=
          hNgt (by rw [hspan]; exact (taylorRemainder hdim hspan f Ngt).2)
        have heq : f - eval (paramTuple u v z) F =
            (taylorRemainder hdim hspan f Ngt).1 + eval (paramTuple u v z)
              (∑ t ∈ P_t.support.filter (fun t ↦ monomialWeight d⁻¹ d⁻¹ t ≠ (m : ℚ)),
                monomial t (P_t.coeff t)) := by
          have := congrArg (eval (paramTuple u v z)) hsplit
          rw [map_add] at this
          linear_combination hrem + this
        rw [heq]; exact add_mem hrem_mem hgt_sum
      have heval_diff : eval (paramTuple u v z') F - eval (paramTuple u v z) F ∈
          weightedIdealGT u v z d⁻¹ d⁻¹ m := by
        rw [F.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun s hs ↦ ?_
        have hws : monomialWeight d⁻¹ d⁻¹ s = (m : ℚ) := hF_hom s hs
        rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three,
          paramTuple_zero, paramTuple_one, paramTuple_two, paramTuple_zero, paramTuple_one,
          paramTuple_two, ← mul_sub, ← mul_sub]
        refine Ideal.mul_mem_left _ _ ?_
        have hpow_sub : z' ^ s 2 - z ^ s 2 ∈ weightedIdealGT u v z d⁻¹ d⁻¹ (s 2 : ℚ) := by
          dsimp only [z']
          rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
            Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
          refine Ideal.sum_mem _ fun t ht ↦ ?_
          have htl : t < s 2 := Finset.mem_range.mp ht
          have hpow_aux : ∀ k : ℕ, 1 ≤ k →
              (r * u ^ a * v ^ b) ^ k ∈ weightedIdealGT u v z d⁻¹ d⁻¹ (k : ℚ) := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              cases k with
              | zero => simpa using hdiff_gt
              | succ k' =>
                rw [pow_succ, Nat.cast_add, Nat.cast_one]
                have hgt_le := weightedIdealGT_le_weightedIdeal u v z d⁻¹ d⁻¹ (k' + 1 : ℕ)
                have hmul := weightedIdeal_mul_weightedIdealGT_le u v z d⁻¹ d⁻¹
                  ((k' + 1 : ℕ) : ℚ) 1
                exact hmul (Ideal.mul_mem_mul (hgt_le (ih (by omega))) hdiff_gt)
          have hpow1 := hpow_aux (s 2 - t) (by omega)
          have hz_t : z ^ t ∈ weightedIdeal u v z d⁻¹ d⁻¹ (t : ℚ) := by
            simpa using monomial_mem_weightedIdeal u v z (α := d⁻¹) (β := d⁻¹) (r := (t : ℚ))
              (i := 0) (j := 0) (l := t) (by simp)
          have hprod := weightedIdeal_mul_weightedIdealGT_le u v z d⁻¹ d⁻¹ (t : ℚ)
            ((s 2 - t : ℕ) : ℚ) (Ideal.mul_mem_mul hz_t hpow1)
          have hsum_q : (t : ℚ) + ((s 2 - t : ℕ) : ℚ) = (s 2 : ℚ) := by
            rw [Nat.cast_sub htl.le]; ring
          rw [hsum_q] at hprod
          exact Ideal.mul_mem_right _ _ hprod
        have huv : u ^ s 0 * v ^ s 1 ∈
            weightedIdeal u v z d⁻¹ d⁻¹ ((s 0 : ℚ) * d⁻¹ + (s 1 : ℚ) * d⁻¹) := by
          simpa using monomial_mem_weightedIdeal u v z (α := d⁻¹) (β := d⁻¹)
            (r := (s 0 : ℚ) * d⁻¹ + (s 1 : ℚ) * d⁻¹) (i := s 0) (j := s 1) (l := 0) (by simp)
        have hprod := weightedIdeal_mul_weightedIdealGT_le u v z d⁻¹ d⁻¹
          ((s 0 : ℚ) * d⁻¹ + (s 1 : ℚ) * d⁻¹) (s 2 : ℚ) (Ideal.mul_mem_mul huv hpow_sub)
        rw [monomialWeight_def] at hws
        rwa [hws] at hprod
      have hsub' : f - eval (paramTuple u v z') F ∈ weightedIdealGT u v z' d⁻¹ d⁻¹ m := by
        rw [hgt_eq, show f - eval (paramTuple u v z') F =
          (f - eval (paramTuple u v z) F) - (eval (paramTuple u v z') F - eval (paramTuple u v z) F)
          by ring]
        exact sub_mem hsub heval_diff
      rw [weightedInitialForm_eq_of_sub_mem hdim hspan' hinv hinv m hf'_w hF_hom hsub',
        weightedInitialForm_eq_of_sub_mem hdim hspan hinv hinv m hf_w hF_hom hsub]
    have hδ_eq : deltaInv hdim hspan' f m = (d : WithTop ℚ) := by
      refine le_antisymm ?_ hδ_le
      obtain ⟨p, ⟨s, hs, hcs, rfl⟩, hsum⟩ := exists_min_sum_point hdim hspan f m hδ
      have hws : monomialWeight d⁻¹ d⁻¹ s = (m : ℚ) := by
        have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        rw [monomialWeight_def]
        rw [projPoint_fst_eq, projPoint_snd_eq, ← add_div, div_eq_iff hden.ne'] at hsum
        have h1 : ((s 0 : ℚ) + (s 1 : ℚ)) * d⁻¹ = (m : ℚ) - (s 2 : ℚ) := by
          rw [hsum, mul_right_comm, mul_inv_cancel₀ hd.ne', one_mul]
        linarith
      have hc' : taylorCoeff hdim hspan' f s = taylorCoeff hdim hspan f s := by
        have := congrArg (fun P ↦ P.coeff s) hwin_eq
        rw [coeff_weightedInitialForm, coeff_weightedInitialForm] at this
        simpa [hws] using this
      have hp' : projPoint m s ∈ polyhedronPoints hdim hspan' f m := ⟨s, hs, hc' ▸ hcs, rfl⟩
      rw [← hsum]
      exact deltaInv_le_projPoint_sum hdim hspan' f m hp'
    refine ⟨hδ_eq, fun ⟨n, hn, hδn, P, c, hPhom, hinit'⟩ ↦ hnd ⟨n, hn, ?_, P, c, hPhom, ?_⟩⟩
    · exact hδ.trans (hδ_eq.symm.trans hδn)
    · have hnd_eq : (n : ℚ) = d := WithTop.coe_injective (hδn.symm.trans hδ_eq)
      subst hnd_eq; rw [← hwin_eq]; exact hinit'
  · have hd_eq : (a : ℚ) + (b : ℚ) = d := le_antisymm (not_lt.mp hgt) hle_sum
    have hw : (a : ℚ) * d⁻¹ + (b : ℚ) * d⁻¹ = 1 := by
      rw [← add_mul, hd_eq, mul_inv_cancel₀ hd.ne']
    have hwin' := weightedInitialForm_param_change_z hdim hspan hinv hinv hab hw m hf_w (r := r)
    have hnot_pow : ∀ (P : MvPolynomial (Fin 2) (ResidueField S)) (c : ResidueField S),
        P.IsHomogeneous (a + b) →
        weightedInitialForm hdim hspan' hinv hinv m hf'_w ≠
          C c * (X 2 + rename Fin.castSucc P) ^ m := by
      intro P c hPhom hinit'
      rw [hwin'] at hinit'
      let Q : MvPolynomial (Fin 2) (ResidueField S) :=
        P + C (residue S r) * X 0 ^ a * X 1 ^ b
      have hQhom : Q.IsHomogeneous (a + b) := by
        refine hPhom.add ?_
        have h1 : ((X 0 : MvPolynomial (Fin 2) (ResidueField S)) ^ a * X 1 ^ b).IsHomogeneous
            (a + b) := by
          simpa [one_mul] using ((isHomogeneous_X (ResidueField S) (0 : Fin 2)).pow a).mul
            ((isHomogeneous_X (ResidueField S) (1 : Fin 2)).pow b)
        simpa [zero_add, mul_assoc] using (isHomogeneous_C (Fin 2) (residue S r)).mul h1
      have hinv_aeval :
          aeval ![X 0, X 1, X 2 + C (residue S r) * X 0 ^ a * X 1 ^ b]
            (aeval ![X 0, X 1, X 2 - C (residue S r) * X 0 ^ a * X 1 ^ b]
              (weightedInitialForm hdim hspan hinv hinv m hf_w)) =
          weightedInitialForm hdim hspan hinv hinv m hf_w := by
        rw [← AlgHom.comp_apply]
        have hcomp :
            (aeval ![X 0, X 1, X 2 + C (residue S r) * X 0 ^ a * X 1 ^ b]).comp
              (aeval ![X 0, X 1, X 2 - C (residue S r) * X 0 ^ a * X 1 ^ b]) =
            AlgHom.id (ResidueField S) (MvPolynomial (Fin 3) (ResidueField S)) := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
        rw [hcomp, AlgHom.id_apply]
      have hinit : weightedInitialForm hdim hspan hinv hinv m hf_w =
          C c * (X 2 + rename Fin.castSucc Q) ^ m := by
        rw [← hinv_aeval, hinit']
        simp only [map_mul, map_pow, map_add, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val]
        have hren : aeval ![X 0, X 1, X 2 + C (residue S r) * X 0 ^ a * X 1 ^ b]
            (rename Fin.castSucc P) = rename Fin.castSucc P := by
          rw [aeval_rename, rename_eq_aeval]
          refine congrFun (congrArg (fun f ↦ (aeval f : MvPolynomial (Fin 2) (ResidueField S) →
            MvPolynomial (Fin 3) (ResidueField S))) ?_) P
          ext i; fin_cases i <;> rfl
        rw [hren]
        dsimp only [Q]
        simp only [map_add, map_mul, map_pow, rename_C, rename_X]
        change C c * (X 2 + C (residue S r) * X 0 ^ a * X 1 ^ b + rename Fin.castSucc P) ^ m =
          C c * (X 2 + (rename Fin.castSucc P + C (residue S r) * X 0 ^ a * X 1 ^ b)) ^ m
        ring
      have hδ_nat : deltaInv hdim hspan f m = (((a + b : ℕ) : ℚ) : WithTop ℚ) := by
        rw [hδ, ← hd_eq]; norm_cast
      exact hnd ⟨a + b, hab, hδ_nat, Q, c, hQhom, by
        convert hinit using 2 <;> rw [Nat.cast_add, hd_eq]⟩
    have hδ_eq : deltaInv hdim hspan' f m = (d : WithTop ℚ) := by
      refine le_antisymm ?_ hδ_le
      by_contra hlt; push Not at hlt
      have hpure : weightedInitialForm hdim hspan' hinv hinv m hf'_w =
          C (taylorCoeff hdim hspan' f (Finsupp.single 2 m)) *
            (X 2 + rename Fin.castSucc (0 : MvPolynomial (Fin 2) (ResidueField S))) ^ m := by
        rw [map_zero, add_zero]
        ext s
        rw [coeff_weightedInitialForm]
        have hmon : C (taylorCoeff hdim hspan' f (Finsupp.single 2 m)) *
            (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
            monomial (Finsupp.single 2 m) (taylorCoeff hdim hspan' f (Finsupp.single 2 m)) := by
          simp [monomial_eq]
        rw [hmon, coeff_monomial]
        split_ifs with hws hs2 hs2
        · subst hs2; rfl
        · by_contra hne
          by_cases hltm : s 2 < m
          · have hmem : projPoint m s ∈ polyhedronPoints hdim hspan' f m := ⟨s, hltm, hne, rfl⟩
            have hle : deltaInv hdim hspan' f m ≤ (((projPoint m s).1 + (projPoint m s).2 : ℚ) :
                WithTop ℚ) := deltaInv_le_projPoint_sum hdim hspan' f m hmem
            have hsum_eq : (projPoint m s).1 + (projPoint m s).2 = d := by
              have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hltm)
              rw [projPoint_fst_eq, projPoint_snd_eq, ← add_div, div_eq_iff hden.ne']
              rw [monomialWeight_def] at hws
              have h1 : ((s 0 : ℚ) + (s 1 : ℚ)) * d⁻¹ = (m : ℚ) - (s 2 : ℚ) := by linarith
              have := congrArg (· * d) h1
              rwa [mul_assoc, inv_mul_cancel₀ hd.ne', mul_one, mul_comm] at this
            rw [hsum_eq] at hle
            exact not_lt_of_ge hle hlt
          · have hs2_ge : m ≤ s 2 := not_lt.mp hltm
            have hs2_q : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr hs2_ge
            rw [monomialWeight_def] at hws
            have h0nn : 0 ≤ (s 0 : ℚ) * d⁻¹ := mul_nonneg (Nat.cast_nonneg _) hinv.le
            have h1nn : 0 ≤ (s 1 : ℚ) * d⁻¹ := mul_nonneg (Nat.cast_nonneg _) hinv.le
            have hs2_eq : s 2 = m := Nat.cast_injective (show (s 2 : ℚ) = (m : ℚ) by linarith)
            rw [hs2_eq] at hws
            have hs0_eq : s 0 = 0 := by
              have : (s 0 : ℚ) * d⁻¹ = 0 := by linarith
              exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hinv.ne')
            have hs1_eq : s 1 = 0 := by
              have : (s 1 : ℚ) * d⁻¹ = 0 := by linarith
              exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hinv.ne')
            apply hs2; ext i; fin_cases i <;> simp [hs0_eq, hs1_eq, hs2_eq]
        · subst hs2; exfalso; exact hws (by simp [monomialWeight_def])
        · rfl
      exact hnot_pow 0 _ (isHomogeneous_zero _ _ _) hpure
    refine ⟨hδ_eq, fun ⟨n, hn, hδn, P, c, hPhom, hinit'⟩ ↦ ?_⟩
    have hnab : n = a + b := Nat.cast_injective <| WithTop.coe_injective <| by
      rw [← hδn, hδ_eq, ← hd_eq]; norm_cast
    subst hnab
    exact hnot_pow P c hPhom (by convert hinit' using 2 <;> simp [Nat.cast_add, hd_eq])

/-- Every nonzero monomial `X₀^(n-k) X₁^k` of a diagonally solvable face `C c * (X₂ + P)^m` lies
in the Newton polyhedron `Δ(f; u, v; z)`. -/
private lemma diagSolv_monomial_inNewtonPolyhedron [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hδ : deltaInv hdim hspan f m = ((n : ℚ) : WithTop ℚ))
    {P : MvPolynomial (Fin 2) (ResidueField S)} {c : ResidueField S}
    (hPhom : P.IsHomogeneous n)
    (hinit : weightedInitialForm hdim hspan
      (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n)))
      (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))) m
      ((le_deltaInv_iff_mem_weightedIdeal hdim hspan f m
        (Nat.cast_pos.mpr (by omega : 0 < n))).mp (le_of_eq hδ.symm)) =
      C c * (X 2 + rename Fin.castSucc P) ^ m)
    (k : Fin (n + 1)) (hk : P.coeff (Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1) ≠ 0) :
    inNewtonPolyhedron u v z f m ((n - k.1 : ℕ), k.1) := by
  classical
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hinv : 0 < (n : ℚ)⁻¹ := inv_pos.mpr hn_pos
  have hf_w : f ∈ weightedIdeal u v z (n : ℚ)⁻¹ (n : ℚ)⁻¹ m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hn_pos).mp (le_of_eq hδ.symm)
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hinit
    obtain ⟨_, ⟨s, hs, hcs, rfl⟩, hsum⟩ := exists_min_sum_point hdim hspan f m hδ
    have hws : monomialWeight (n : ℚ)⁻¹ (n : ℚ)⁻¹ s = (m : ℚ) := by
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      rw [monomialWeight_def]
      rw [projPoint_fst_eq, projPoint_snd_eq, ← add_div, div_eq_iff hden.ne'] at hsum
      have h1 : ((s 0 : ℚ) + (s 1 : ℚ)) * (n : ℚ)⁻¹ = (m : ℚ) - (s 2 : ℚ) := by
        rw [hsum, mul_right_comm, mul_inv_cancel₀ hn_pos.ne', one_mul]
      linarith
    have hc := congrArg (fun q ↦ q.coeff s) hinit
    rw [coeff_weightedInitialForm] at hc
    simp only [hws, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
    exact hcs hc
  let ev1 : MvPolynomial (Fin 3) (ResidueField S) →+* Polynomial (ResidueField S) :=
    eval₂Hom Polynomial.C ![1, Polynomial.X, 0]
  have hev1_coeff (j : ℕ) (hj : j ≤ n * m) :
      (ev1 (weightedInitialForm hdim hspan hinv hinv m hf_w)).coeff j =
        taylorCoeff hdim hspan f (Finsupp.single 0 (n * m - j) + Finsupp.single 1 j) := by
    let W := weightedInitialForm hdim hspan hinv hinv m hf_w
    have hW_hom := weightedInitialForm_isWeightedHomogeneous hdim hspan hinv hinv m hf_w
    have hW_ev : ev1 W = ∑ s ∈ W.support,
        if s 2 = 0 then Polynomial.C (W.coeff s) * Polynomial.X ^ s 1 else 0 := by
      conv_lhs => rw [W.as_sum]
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow]
      cases hs2 : s 2 with
      | zero => simp
      | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]
    rw [hW_ev, ← Polynomial.lcoeff_apply, map_sum]
    let s0 : Fin 3 →₀ ℕ := Finsupp.single 0 (n * m - j) + Finsupp.single 1 j
    have hs0_w : monomialWeight (n : ℚ)⁻¹ (n : ℚ)⁻¹ s0 = (m : ℚ) := by
      have hs0_0 : s0 0 = n * m - j := by simp [s0]
      have hs0_1 : s0 1 = j := by simp [s0]
      have hs0_2 : s0 2 = 0 := by simp [s0]
      rw [monomialWeight_def, hs0_0, hs0_1, hs0_2, Nat.cast_zero, add_zero, ← add_mul,
        ← Nat.cast_add, Nat.sub_add_cancel hj, Nat.cast_mul, mul_assoc, mul_comm (m : ℚ),
        ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    have hterm_eq (s : Fin 3 →₀ ℕ) (hs : s ∈ W.support) :
        Polynomial.lcoeff _ j
          (if s 2 = 0 then Polynomial.C (W.coeff s) * Polynomial.X ^ s 1 else 0) =
          if s = s0 then W.coeff s0 else 0 := by
      rw [Polynomial.lcoeff_apply]
      split_ifs with hs2 hss0 hss0
      · subst hss0; have h1 : s0 1 = j := by simp [s0]
        rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hs1
        · exfalso; apply hss0
          have hws := hW_hom s hs
          rw [monomialWeight_def, hs2, Nat.cast_zero, add_zero, ← add_mul, ← div_eq_mul_inv,
            div_eq_iff hn_pos.ne'] at hws
          have hsum_nat : s 0 + s 1 = n * m :=
            Nat.cast_injective (show ((s 0 + s 1 : ℕ) : ℚ) = ((n * m : ℕ) : ℚ) by
              push_cast; linarith)
          ext i; fin_cases i
          · change s 0 = s0 0; simp [s0]; omega
          · change s 1 = s0 1; simp [s0, hs1]
          · change s 2 = s0 2; simp [s0, hs2]
        · rw [mul_zero]
      · subst hss0; exfalso; exact hs2 (by simp [s0])
      · simp
    rw [Finset.sum_congr rfl hterm_eq]
    by_cases hs0 : s0 ∈ W.support
    · rw [Finset.sum_eq_single s0 (fun t _ hts ↦ by simp [hts]) (fun h ↦ absurd hs0 h)]
      simp only [↓reduceIte, W, coeff_weightedInitialForm, hs0_w]; rfl
    · rw [Finset.sum_eq_zero fun t ht ↦ by simp [show t ≠ s0 from fun h ↦ hs0 (h ▸ ht)]]
      have h0 := notMem_support_iff.mp hs0
      dsimp only [W] at h0; rw [coeff_weightedInitialForm] at h0
      simp only [hs0_w, ↓reduceIte] at h0; exact h0.symm
  let Q1 : Polynomial (ResidueField S) := ev1 (rename Fin.castSucc P)
  have hQ1_coeff (j : ℕ) : Q1.coeff j =
      if j ≤ n then P.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) else 0 := by
    dsimp only [Q1]; conv_lhs => rw [P.as_sum]
    rw [map_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    have hterm (s : Fin 2 →₀ ℕ) :
        Polynomial.lcoeff _ j (ev1 (rename Fin.castSucc (monomial s (P.coeff s)))) =
          if s 1 = j then P.coeff s else 0 := by
      rw [Polynomial.lcoeff_apply, rename_monomial, eval₂Hom_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul]
      have h2 : (Finsupp.mapDomain Fin.castSucc s) (2 : Fin 3) = 0 :=
        Finsupp.mapDomain_of_notMem_range s 2 (by
          rintro ⟨i, hi⟩; fin_cases i <;> exact absurd hi (by decide))
      have h1 : (Finsupp.mapDomain Fin.castSucc s) (1 : Fin 3) = s 1 := by
        simpa using Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2) s 1
      rw [h2, pow_zero, mul_one, h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : s 1 = j
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
    split_ifs with hjn
    · let s_j : Fin 2 →₀ ℕ := Finsupp.single 0 (n - j) + Finsupp.single 1 j
      have hmatch (s : Fin 2 →₀ ℕ) (hs : s ∈ P.support) :
          (if s 1 = j then P.coeff s else 0) = if s = s_j then P.coeff s_j else 0 := by
        split_ifs with h1 h2 h2
        · subst h2; rfl
        · exfalso; apply h2
          have hdeg : s 0 + s 1 = n := by
            have := hPhom (mem_support_iff.mp hs)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
          ext t; fin_cases t
          · change s 0 = s_j 0; simp [s_j]; omega
          · change s 1 = s_j 1; simp [s_j, h1]
        · subst h2; exfalso; exact h1 (by simp [s_j])
        · rfl
      rw [Finset.sum_congr rfl hmatch]
      by_cases hsj : s_j ∈ P.support
      · rw [Finset.sum_eq_single s_j (fun t _ hts ↦ by simp [hts]) (fun h ↦ absurd hsj h)]
        simp only [↓reduceIte]; rfl
      · rw [Finset.sum_eq_zero fun t ht ↦ by simp [show t ≠ s_j from fun h ↦ hsj (h ▸ ht)]]
        exact (notMem_support_iff.mp hsj).symm
    · refine Finset.sum_eq_zero fun s hs ↦ by
        simp only [ite_eq_right_iff]; intro h1; exfalso; apply hjn
        have hdeg : s 0 + s 1 = n := by
          have := hPhom (mem_support_iff.mp hs)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
        omega
  have hQ1_ne : Q1 ≠ 0 := fun h0 ↦ hk <| by
    have := congrArg (fun q : Polynomial (ResidueField S) ↦ q.coeff k.1) h0
    rw [hQ1_coeff, Polynomial.coeff_zero] at this
    simpa [Nat.le_of_lt_succ k.2] using this
  have hev1 : ev1 (weightedInitialForm hdim hspan hinv hinv m hf_w) = Polynomial.C c * Q1 ^ m := by
    rw [hinit, map_mul, map_pow, map_add]
    have hX2 : ev1 (X 2) = 0 := by simp [ev1]
    have hC : ev1 (C c) = Polynomial.C c := by simp [ev1]
    rw [hX2, zero_add, hC]
  have hpt_of_coeff : ∀ j ≤ n, (Polynomial.C c * Q1 ^ m).coeff (m * j) ≠ 0 →
      inNewtonPolyhedron u v z f m ((n - j : ℕ), j) := by
    intro j hjn hne
    have hle_mul : m * j ≤ n * m := by rw [mul_comm m]; exact Nat.mul_le_mul_right m hjn
    have htc : taylorCoeff hdim hspan f
        (Finsupp.single 0 (n * m - m * j) + Finsupp.single 1 (m * j)) ≠ 0 := by
      rw [← hev1_coeff (m * j) hle_mul, hev1]; exact hne
    have hmem : projPoint m (Finsupp.single 0 (n * m - m * j) + Finsupp.single 1 (m * j)) ∈
        polyhedronPoints hdim hspan f m := ⟨_, by simp; omega, htc, rfl⟩
    have hpeq : projPoint m (Finsupp.single 0 (n * m - m * j) + Finsupp.single 1 (m * j)) =
        (((n - j : ℕ) : ℚ), (j : ℚ)) := by
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let t : Fin 3 →₀ ℕ := Finsupp.single 0 (n * m - m * j) + Finsupp.single 1 (m * j)
      have ht0 : t 0 = (n - j) * m := by
        have h : t 0 = n * m - m * j := by simp [t]
        rw [h, Nat.sub_mul, mul_comm m]
      have ht1 : t 1 = m * j := by simp [t]
      have ht2 : t 2 = 0 := by simp [t]
      refine Prod.ext ?_ ?_
      · rw [projPoint_fst_eq, ht0, ht2, Nat.cast_zero, sub_zero, Nat.cast_mul,
          mul_div_cancel_right₀ _ hm_ne]
      · rw [projPoint_snd_eq, ht1, ht2, Nat.cast_zero, sub_zero, Nat.cast_mul,
          mul_div_cancel_left₀ _ hm_ne]
    rw [← hpeq]
    exact polyhedronPoints_subset_newtonPolyhedron hdim hspan f m hmem
  let k_max := Q1.natDegree
  let k_min := Q1.natTrailingDegree
  have hk_max_le : k_max ≤ n := by
    by_contra hgt; push Not at hgt
    have hlc : Q1.coeff k_max ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ1_ne
    rw [hQ1_coeff] at hlc; simp only [not_le.mpr hgt, ↓reduceIte] at hlc; exact hlc rfl
  have hk_le_max : k.1 ≤ k_max := Polynomial.le_natDegree_of_ne_zero (by
    rw [hQ1_coeff]; simp only [Nat.le_of_lt_succ k.2, ↓reduceIte]; exact hk)
  have hk_min_le : k_min ≤ k.1 := Polynomial.natTrailingDegree_le_of_ne_zero (by
    rw [hQ1_coeff]; simp only [Nat.le_of_lt_succ k.2, ↓reduceIte]; exact hk)
  have hk_min_n : k_min ≤ n := hk_min_le.trans (Nat.le_of_lt_succ k.2)
  have hpt_max : inNewtonPolyhedron u v z f m ((n - k_max : ℕ), k_max) := by
    refine hpt_of_coeff k_max hk_max_le ?_
    rw [Polynomial.coeff_C_mul, ← Polynomial.natDegree_pow, Polynomial.coeff_natDegree,
      Polynomial.leadingCoeff_pow]
    exact mul_ne_zero hc0 (pow_ne_zero m (Polynomial.leadingCoeff_ne_zero.mpr hQ1_ne))
  have hpow_trail : ∀ t : ℕ, (Q1 ^ t).natTrailingDegree = t * k_min ∧
      (Q1 ^ t).trailingCoeff = Q1.trailingCoeff ^ t := by
    intro t; induction t with
    | zero => simp [Polynomial.trailingCoeff]
    | succ t ih =>
      rw [pow_succ, Polynomial.natTrailingDegree_mul (pow_ne_zero t hQ1_ne) hQ1_ne,
        Polynomial.trailingCoeff_mul, ih.1, ih.2, Nat.succ_mul, pow_succ]
      exact ⟨rfl, rfl⟩
  have hpt_min : inNewtonPolyhedron u v z f m ((n - k_min : ℕ), k_min) := by
    refine hpt_of_coeff k_min hk_min_n ?_
    rw [Polynomial.coeff_C_mul, ← (hpow_trail m).1]
    change c * (Q1 ^ m).trailingCoeff ≠ 0
    rw [(hpow_trail m).2]
    exact mul_ne_zero hc0 (pow_ne_zero m (Polynomial.trailingCoeff_ne_zero.mpr hQ1_ne))
  refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, fun α β hα hβ hf_ab ↦ ?_⟩
  have h1 := hpt_max.2.2 α β hα hβ hf_ab
  have h2 := hpt_min.2.2 α β hα hβ hf_ab
  have hnk_q : ((n - k.1 : ℕ) : ℚ) = (n : ℚ) - (k.1 : ℚ) := Nat.cast_sub (Nat.le_of_lt_succ k.2)
  have hnkmax_q : ((n - k_max : ℕ) : ℚ) = (n : ℚ) - (k_max : ℚ) := Nat.cast_sub hk_max_le
  have hnkmin_q : ((n - k_min : ℕ) : ℚ) = (n : ℚ) - (k_min : ℚ) := Nat.cast_sub hk_min_n
  rw [hnkmax_q] at h1; rw [hnkmin_q] at h2; rw [hnk_q]
  have hk_le_q : (k.1 : ℚ) ≤ (k_max : ℚ) := Nat.cast_le.mpr hk_le_max
  have hk_ge_q : (k_min : ℚ) ≤ (k.1 : ℚ) := Nat.cast_le.mpr hk_min_le
  by_cases hαβ : α ≤ β <;> nlinarith

private lemma weightedInitialForm_congr_z [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z₁ z₂ : S} (hz : z₁ = z₂)
    (hsp₁ : Ideal.span {u, v, z₁} = maximalIdeal S)
    (hsp₂ : Ideal.span {u, v, z₂} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (q : ℚ) {f : S}
    (hf₁ : f ∈ weightedIdeal u v z₁ α β q) (hf₂ : f ∈ weightedIdeal u v z₂ α β q) :
    weightedInitialForm hdim hsp₁ hα hβ q hf₁ = weightedInitialForm hdim hsp₂ hα hβ q hf₂ := by
  subst hz; rfl

/-- Dissolving a diagonally solvable face while shrinking `Δ(f; u, v; z)` and factoring out
`u ^ N₀` whenever every integer point `a ≥ leftmostA` satisfies `N₀ ≤ a`. -/
theorem dissolve_diagonal_shrinking [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m N₀ : ℕ} (hm : 1 ≤ m)
    (hN₀ : ∀ a : ℕ, leftmostA hdim hspan f m ≤ (a : WithTop ℚ) → N₀ ≤ a)
    (hsolv : IsDiagonalSolvable hdim hspan f m) :
    ∃ (n : ℕ), 1 ≤ n ∧ deltaInv hdim hspan f m = ((n : ℚ) : WithTop ℚ) ∧
      ∃ (g : S), u ^ N₀ * g ∈ maximalIdeal S ^ n ∧
        ∃ (hspan' : Ideal.span {u, v, z + u ^ N₀ * g} = maximalIdeal S),
          ((n : ℚ) : WithTop ℚ) < deltaInv hdim hspan' f m ∧
          ∀ p, inNewtonPolyhedron u v (z + u ^ N₀ * g) f m p → inNewtonPolyhedron u v z f m p := by
  classical
  obtain ⟨n, hn, hδ, P, c, hPhom, hinit⟩ := hsolv
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hinv : 0 < (n : ℚ)⁻¹ := inv_pos.mpr hn_pos
  have hf_w : f ∈ weightedIdeal u v z (n : ℚ)⁻¹ (n : ℚ)⁻¹ m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hn_pos).mp (le_of_eq hδ.symm)
  let coeffs : Fin (n + 1) → ResidueField S :=
    fun k ↦ P.coeff (Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1)
  let active : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ coeffs k ≠ 0)
  have hP_eq : P = ∑ k ∈ active, C (coeffs k) * X 0 ^ (n - k.1) * X 1 ^ k.1 := by
    ext s; rw [coeff_sum]
    by_cases hdeg : s 0 + s 1 = n
    · let k0 : Fin (n + 1) := ⟨s 1, by omega⟩
      let s_k0 : Fin 2 →₀ ℕ := Finsupp.single 0 (n - k0.1) + Finsupp.single 1 k0.1
      have hs_eq : s_k0 = s := by
        ext i; fin_cases i
        · change s_k0 0 = s 0; simp [s_k0, k0]; omega
        · change s_k0 1 = s 1; simp [s_k0, k0]
      have hterm (k : Fin (n + 1)) :
          (C (coeffs k) * (X 0 : MvPolynomial (Fin 2) (ResidueField S)) ^ (n - k.1) *
            X 1 ^ k.1).coeff s = if k = k0 then coeffs k0 else 0 := by
        have hmon : C (coeffs k) * (X 0 : MvPolynomial (Fin 2) (ResidueField S)) ^ (n - k.1) *
            X 1 ^ k.1 =
            monomial (Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1) (coeffs k) := by
          rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [mul_assoc]
        rw [hmon, coeff_monomial]
        by_cases hk : k = k0
        · subst hk; simp only [ite_true]
          rw [show Finsupp.single (0 : Fin 2) (n - k0.1) + Finsupp.single 1 k0.1 = s from hs_eq]
          simp
        · have hne : Finsupp.single (0 : Fin 2) (n - k.1) + Finsupp.single 1 k.1 ≠ s := fun h1 ↦ by
            apply hk; ext
            have := congrArg (fun t : Fin 2 →₀ ℕ ↦ t 1) h1
            simpa using this
          simp only [hk, hne, ↓reduceIte]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
      by_cases hk0 : k0 ∈ active
      · rw [Finset.sum_eq_single k0 (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd hk0 h)]
        simp only [↓reduceIte, coeffs]; exact (congrArg P.coeff hs_eq).symm
      · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ k0 from fun h ↦ hk0 (h ▸ hk)]]
        have h0 : coeffs k0 = 0 := by
          by_contra hne; exact hk0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        dsimp only [coeffs] at h0; rw [show Finsupp.single (0 : Fin 2) (n - k0.1) +
          Finsupp.single 1 k0.1 = s from hs_eq] at h0; exact h0
    · have hP0 : P.coeff s = 0 := by
        by_contra hne; apply hdeg
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hPhom hne
      rw [hP0]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hmon : C (coeffs k) * (X 0 : MvPolynomial (Fin 2) (ResidueField S)) ^ (n - k.1) *
          X 1 ^ k.1 = monomial (Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1) (coeffs k) := by
        rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [mul_assoc]
      rw [hmon, coeff_monomial]; simp only [ite_eq_right_iff]; intro h1; exfalso; apply hdeg
      have h0 := congrArg (fun t : Fin 2 →₀ ℕ ↦ t 0) h1
      have h1' := congrArg (fun t : Fin 2 →₀ ℕ ↦ t 1) h1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1'
      omega
  have hactive_in : ∀ k ∈ active, inNewtonPolyhedron u v z f m ((n - k.1 : ℕ), k.1) := fun k hk ↦
    diagSolv_monomial_inNewtonPolyhedron hdim hspan hm hn hδ hPhom hinit k
      (Finset.mem_filter.mp hk).2
  have hactive_N₀ : ∀ k ∈ active, N₀ ≤ n - k.1 := fun k hk ↦ by
    apply hN₀
    have hne : (polyhedronPoints hdim hspan f m).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦
      WithTop.coe_ne_top (hδ.symm.trans ((deltaInv_eq_top_iff hdim hspan f m).mpr he))
    exact_mod_cast leftmostA_le_of_inNewtonPolyhedron hdim hspan (hactive_in k hk) hne
  let r : Fin (n + 1) → S := fun k ↦ residueSection S (coeffs k)
  have hwi_le : ∀ (s : Finset (Fin (n + 1))) (α β : ℚ),
      (∀ k ∈ s, 1 ≤ ((n - k.1 : ℕ) : ℚ) * α + (k.1 : ℚ) * β) →
      weightedIdeal u v z α β m ≤
        weightedIdeal u v (z + ∑ k ∈ s, r k * u ^ (n - k.1) * v ^ k.1) α β m := by
    intro s α β
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hks ih =>
      intro hge
      rw [Finset.sum_insert hks, add_comm (r k * _ * _), ← add_assoc]
      exact (ih fun j hj ↦ hge j (Finset.mem_insert_of_mem hj)).trans
        (weightedIdeal_le_param_change_z_of_ge (hge k (Finset.mem_insert_self k s)))
  have hstep : ∀ s : Finset (Fin (n + 1)), s ⊆ active →
      let h := ∑ k ∈ s, r k * u ^ (n - k.1) * v ^ k.1
      ∃ (hspan_s : Ideal.span {u, v, z + h} = maximalIdeal S)
        (hf_s : f ∈ weightedIdeal u v (z + h) (n : ℚ)⁻¹ (n : ℚ)⁻¹ m),
        h ∈ maximalIdeal S ^ n ∧
        weightedInitialForm hdim hspan_s hinv hinv m hf_s =
          aeval ![X 0, X 1, X 2 - ∑ k ∈ s, C (coeffs k) * X 0 ^ (n - k.1) * X 1 ^ k.1]
            (weightedInitialForm hdim hspan hinv hinv m hf_w) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨by simpa using hspan, by simpa using hf_w, by simp, ?_⟩
      have hid : aeval ![X 0, X 1, (X 2 : MvPolynomial (Fin 3) (ResidueField S)) - 0] =
          AlgHom.id (ResidueField S) (MvPolynomial (Fin 3) (ResidueField S)) :=
        MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
      simp only [Finset.sum_empty, hid, AlgHom.id_apply]
      exact weightedInitialForm_congr_z hdim (add_zero z) _ _ hinv hinv m _ _
    | @insert k s hks ih =>
      intro hs_sub
      obtain ⟨hspan_s, hf_s, hh_mem, hwin_s⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert k s) hs_sub)
      let h_s := ∑ j ∈ s, r j * u ^ (n - j.1) * v ^ j.1
      have hkn : n - k.1 + k.1 = n := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
      have hab : 1 ≤ (n - k.1) + k.1 := by omega
      have hw : ((n - k.1 : ℕ) : ℚ) * (n : ℚ)⁻¹ + (k.1 : ℚ) * (n : ℚ)⁻¹ = 1 := by
        rw [← add_mul, ← Nat.cast_add, hkn, mul_inv_cancel₀ hn_pos.ne']
      have hsum_eq : z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1 =
          (z + h_s) + r k * u ^ (n - k.1) * v ^ k.1 := by
        rw [Finset.sum_insert hks]; dsimp only [h_s]; ring
      have hspan_ins : Ideal.span {u, v, z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1} =
          maximalIdeal S := by
        rw [hsum_eq]; exact (span_param_change_z hab).trans hspan_s
      have hf_ins : f ∈ weightedIdeal u v (z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1)
          (n : ℚ)⁻¹ (n : ℚ)⁻¹ m := by
        rw [hsum_eq]
        exact (weightedIdeal_param_change_z (u := u) (v := v) (z := z + h_s) (r := r k)
          (q := (m : ℚ)) hw).symm ▸ hf_s
      have hterm_mem : r k * u ^ (n - k.1) * v ^ k.1 ∈ maximalIdeal S ^ n := by
        have hu : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
        have hv : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
        have hmul := Ideal.mul_mem_mul (Ideal.pow_mem_pow hu (n - k.1)) (Ideal.pow_mem_pow hv k.1)
        rw [← pow_add, hkn] at hmul
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hmul
      have hh_ins : ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1 ∈ maximalIdeal S ^ n := by
        rw [Finset.sum_insert hks]; exact add_mem hterm_mem hh_mem
      refine ⟨hspan_ins, hf_ins, hh_ins, ?_⟩
      have hwin_step := weightedInitialForm_param_change_z hdim hspan_s hinv hinv hab hw m hf_s
        (r := r k)
      have hwin_cast : weightedInitialForm hdim hspan_ins hinv hinv m hf_ins =
          aeval ![X 0, X 1, X 2 - C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1]
            (weightedInitialForm hdim hspan_s hinv hinv m hf_s) :=
        (weightedInitialForm_congr_z hdim hsum_eq hspan_ins
          ((span_param_change_z hab).trans hspan_s) hinv hinv m hf_ins _).trans hwin_step
      rw [hwin_cast, hwin_s, ← AlgHom.comp_apply]
      refine AlgHom.congr_fun ?_ _
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp
      · simp
      · simp only [AlgHom.comp_apply, aeval_X]
        change (aeval ![X 0, X 1, X 2 - C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1])
            (X 2 - ∑ j ∈ s, C (coeffs j) * X 0 ^ (n - j.1) * X 1 ^ j.1) =
            X 2 - ∑ j ∈ insert k s, C (coeffs j) * X 0 ^ (n - j.1) * X 1 ^ j.1
        simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r, residue_residueSection,
          Finset.sum_insert hks]
        ring
  obtain ⟨hspan_a, hf_a, hh_a, hwin_a⟩ := hstep active Finset.Subset.rfl
  let g : S := ∑ k ∈ active, r k * u ^ (n - k.1 - N₀) * v ^ k.1
  have hg_eq : u ^ N₀ * g = ∑ k ∈ active, r k * u ^ (n - k.1) * v ^ k.1 := by
    dsimp only [g]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle := hactive_N₀ k hk
    rw [show u ^ N₀ * (r k * u ^ (n - k.1 - N₀) * v ^ k.1) =
        r k * (u ^ N₀ * u ^ (n - k.1 - N₀)) * v ^ k.1 by ring,
      ← pow_add, Nat.add_sub_cancel' hle]
  have hspan' : Ideal.span {u, v, z + u ^ N₀ * g} = maximalIdeal S := by rwa [hg_eq]
  have hf' : f ∈ weightedIdeal u v (z + u ^ N₀ * g) (n : ℚ)⁻¹ (n : ℚ)⁻¹ m := by rwa [hg_eq]
  refine ⟨n, hn, hδ, g, hg_eq ▸ hh_a, hspan', ?_, fun p hp ↦ ?_⟩
  · have hrenP : rename Fin.castSucc P =
        ∑ k ∈ active, C (coeffs k) * X 0 ^ (n - k.1) * X 1 ^ k.1 := by
      rw [hP_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [map_mul, map_pow, rename_X]
    have hwin_pure : weightedInitialForm hdim hspan' hinv hinv m hf' = C c * X 2 ^ m := by
      have hcast := weightedInitialForm_congr_z hdim (congrArg (z + ·) hg_eq) hspan' hspan_a
        hinv hinv m hf' hf_a
      rw [hcast, hwin_a, hinit, hrenP]
      simp only [map_mul, map_pow, map_add, map_sum, aeval_C, algebraMap_eq, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      congr 1; congr 1; ring
    cases hδ' : deltaInv hdim hspan' f m with
    | top => exact WithTop.coe_lt_top _
    | coe q =>
      rw [WithTop.coe_lt_coe]
      obtain ⟨_, ⟨s, hs, hcs, rfl⟩, hsum⟩ := exists_min_sum_point hdim hspan' f m hδ'
      have hge_n : (n : ℚ) ≤ q := WithTop.coe_le_coe.mp
        (hδ' ▸ (le_deltaInv_iff_mem_weightedIdeal hdim hspan' f m hn_pos).mpr hf')
      refine lt_of_le_of_ne hge_n fun hnq ↦ hcs ?_
      have hws : monomialWeight (n : ℚ)⁻¹ (n : ℚ)⁻¹ s = (m : ℚ) := by
        have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        rw [monomialWeight_def]
        rw [← hnq, projPoint_fst_eq, projPoint_snd_eq, ← add_div, div_eq_iff hden.ne'] at hsum
        have h1 : ((s 0 : ℚ) + (s 1 : ℚ)) * (n : ℚ)⁻¹ = (m : ℚ) - (s 2 : ℚ) := by
          rw [hsum, mul_right_comm, mul_inv_cancel₀ hn_pos.ne', one_mul]
        linarith
      have hc := congrArg (fun Q ↦ Q.coeff s) hwin_pure
      rw [coeff_weightedInitialForm] at hc; simp only [hws, ↓reduceIte] at hc
      have hmon : C c * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
          monomial (Finsupp.single 2 m) c := by simp [monomial_eq]
      rw [hmon, coeff_monomial] at hc
      split_ifs at hc with h
      · exfalso; have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) h; simp at this; omega
      · exact hc
  · refine ⟨hp.1, hp.2.1, fun α β hα hβ hf_ab ↦ ?_⟩
    exact hp.2.2 α β hα hβ (by
      rw [hg_eq]; exact hwi_le active α β
        (fun k hk ↦ (hactive_in k hk).2.2 α β hα hβ hf_ab) hf_ab)

/-- Diagonal preparation in a complete 3D regular local ring with `Δ`-shrinking and `u ^ N₀`
factoring of the shift `z' - z`. -/
theorem exists_diagPrepared_shrinking [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m N₀ : ℕ} (hm : 2 ≤ m) (hf : f ∈ maximalIdeal S ^ m)
    (hpow : ∀ w : S, Prime w → ¬ w ^ m ∣ f)
    (hN₀ : ∀ a : ℕ, leftmostA hdim hspan f m ≤ (a : WithTop ℚ) → N₀ ≤ a) :
    ∃ (z' : S) (hspan' : Ideal.span {u, v, z'} = maximalIdeal S) (g : S),
      z' = z + u ^ N₀ * g ∧
      (∀ p, inNewtonPolyhedron u v z' f m p → inNewtonPolyhedron u v z f m p) ∧
      deltaInv hdim hspan f m ≤ deltaInv hdim hspan' f m ∧
      deltaInv hdim hspan' f m ≠ ⊤ ∧
      ¬ IsDiagonalSolvable hdim hspan' f m ∧
      ((1 : WithTop ℚ) < deltaInv hdim hspan f m → z' - z ∈ maximalIdeal S ^ 2) := by
  classical
  by_contra hnone
  let Good (k : ℕ) :=
    { d : S × S //
      ∃ (hsp : Ideal.span {u, v, d.1} = maximalIdeal S),
        d.1 = z + u ^ N₀ * d.2 ∧
        (∀ p, inNewtonPolyhedron u v d.1 f m p → inNewtonPolyhedron u v z f m p) ∧
        deltaInv hdim hspan f m ≤ deltaInv hdim hsp f m ∧
        ((k : ℚ) : WithTop ℚ) ≤ deltaInv hdim hsp f m ∧
        ((1 : WithTop ℚ) < deltaInv hdim hspan f m → d.1 - z ∈ maximalIdeal S ^ 2) }
  have hnot_top : ∀ (z₁ : S) (hsp : Ideal.span {u, v, z₁} = maximalIdeal S),
      deltaInv hdim hsp f m ≠ ⊤ := fun z₁ hsp ↦
    deltaInv_ne_top_of_not_pow_dvd hdim hsp
      (hpow z₁ (prime_param_of_span_eq_maximalIdeal hdim hsp))
  have h1le : (1 : WithTop ℚ) ≤ deltaInv hdim hspan f m := one_le_deltaInv hdim hspan hf
  have hstep : ∀ (k : ℕ) (x : Good k),
      ∃ y : Good (k + 1), y.1.1 - x.1.1 ∈ maximalIdeal S ^ k := by
    intro k x
    obtain ⟨hsp, hzg, hΔ, hδle, hk_le, hsq2⟩ := x.2
    have hsolv : IsDiagonalSolvable hdim hsp f m := by
      by_contra hnd
      exact hnone ⟨x.1.1, hsp, x.1.2, hzg, hΔ, hδle, hnot_top _ hsp, hnd, hsq2⟩
    have hN₀' : ∀ a : ℕ, leftmostA hdim hsp f m ≤ (a : WithTop ℚ) → N₀ ≤ a := fun a ha ↦
      hN₀ a ((leftmostA_le_of_inNewtonPolyhedron_subset hdim hspan hsp f m hΔ).trans ha)
    obtain ⟨n, _, hδn, g1, hg1_mem, hsp', hlt', hΔ'⟩ :=
      dissolve_diagonal_shrinking hdim hsp (by omega) hN₀' hsolv
    have hkn : k ≤ n := by rw [hδn] at hk_le; exact_mod_cast WithTop.coe_le_coe.mp hk_le
    have hzg' : x.1.1 + u ^ N₀ * g1 = z + u ^ N₀ * (x.1.2 + g1) := by rw [hzg]; ring
    have hΔ_all : ∀ p, inNewtonPolyhedron u v (x.1.1 + u ^ N₀ * g1) f m p →
        inNewtonPolyhedron u v z f m p := fun p hp ↦ hΔ p (hΔ' p hp)
    have hδle' : deltaInv hdim hspan f m ≤ deltaInv hdim hsp' f m :=
      hδle.trans (hδn ▸ le_of_lt hlt')
    have hsq2' : (1 : WithTop ℚ) < deltaInv hdim hspan f m →
        x.1.1 + u ^ N₀ * g1 - z ∈ maximalIdeal S ^ 2 := fun h1 ↦ by
      have hn2 : 2 ≤ n := by
        have : (1 : ℕ) < n := by
          exact_mod_cast WithTop.coe_lt_coe.mp (hδn ▸ h1.trans_le hδle)
        omega
      rw [show x.1.1 + u ^ N₀ * g1 - z = (x.1.1 - z) + u ^ N₀ * g1 by ring]
      exact add_mem (hsq2 h1) (Ideal.pow_le_pow_right hn2 hg1_mem)
    have hsolv' : IsDiagonalSolvable hdim hsp' f m := by
      by_contra hnd'
      exact hnone ⟨x.1.1 + u ^ N₀ * g1, hsp', x.1.2 + g1, hzg', hΔ_all, hδle',
        hnot_top _ hsp', hnd', hsq2'⟩
    obtain ⟨n', _, hδn', _, _, _, _⟩ := hsolv'
    have hk1_le : (((k + 1 : ℕ) : ℚ) : WithTop ℚ) ≤ deltaInv hdim hsp' f m := by
      rw [hδn', WithTop.coe_le_coe]; rw [hδn', WithTop.coe_lt_coe] at hlt'
      have hnn' : n < n' := by exact_mod_cast hlt'
      exact_mod_cast (by omega : k + 1 ≤ n')
    exact ⟨⟨(x.1.1 + u ^ N₀ * g1, x.1.2 + g1), hsp', hzg', hΔ_all, hδle', hk1_le, hsq2'⟩,
      by rw [add_sub_cancel_left]; exact Ideal.pow_le_pow_right hkn hg1_mem⟩
  let x0 : Good 1 := ⟨(z, 0), hspan, by simp, fun _ h ↦ h, le_rfl, by simpa using h1le,
    fun _ ↦ by simp⟩
  let seq : (k : ℕ) → Good (k + 1) :=
    Nat.rec x0 (fun k xk ↦ Classical.choose (hstep (k + 1) xk))
  have hseq_step (k : ℕ) : (seq (k + 1)).1.1 - (seq k).1.1 ∈ maximalIdeal S ^ (k + 1) :=
    Classical.choose_spec (hstep (k + 1) (seq k))
  have hseq_diff : ∀ {i j : ℕ}, i ≤ j →
      (seq j).1.1 - (seq i).1.1 ∈ maximalIdeal S ^ (i + 1) := by
    intro i j hij
    induction hij with
    | refl => simp
    | @step j' hij' ih =>
      rw [show (seq (j' + 1)).1.1 - (seq i).1.1 =
          ((seq (j' + 1)).1.1 - (seq j').1.1) + ((seq j').1.1 - (seq i).1.1) by ring]
      exact add_mem (Ideal.pow_le_pow_right (Nat.succ_le_succ hij') (hseq_step j')) ih
  obtain ⟨z_lim, hz_sub⟩ := adic_limit (fun k ↦ (seq k).1.1) fun {i j} hij ↦
    Ideal.pow_le_pow_right (Nat.le_succ i) (hseq_diff hij)
  have hspan_lim : Ideal.span {u, v, z_lim} = maximalIdeal S := by
    obtain ⟨hsp2, _, _, _, _, _⟩ := (seq 2).2
    exact span_eq_maximalIdeal_of_sub_mem_sq hsp2 (hz_sub 2)
  have htop : deltaInv hdim hspan_lim f m = ⊤ := by
    rw [deltaInv_eq_top_iff hdim hspan_lim f m]
    ext p; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, hcs, rfl⟩
    let K := s 0 + s 1 + s 2 + 1
    obtain ⟨hspK, _, _, _, hKle, _⟩ := (seq K).2
    have htc := taylorCoeff_eq_of_sub_mem_pow hdim hspK hspan_lim f (s := s) (hz_sub K) (by omega)
    have hmemK : projPoint m s ∈ polyhedronPoints hdim hspK f m := ⟨s, hs, htc ▸ hcs, rfl⟩
    have hsum_q : ((K + 1 : ℕ) : ℚ) ≤ (projPoint m s).1 + (projPoint m s).2 :=
      WithTop.coe_le_coe.mp (hKle.trans (deltaInv_le_projPoint_sum hdim hspK f m hmemK))
    rw [projPoint_fst_eq, projPoint_snd_eq, ← add_div] at hsum_q
    have hden1 : (1 : ℚ) ≤ (m : ℚ) - (s 2 : ℚ) := by
      have : (1 : ℚ) ≤ ((m - s 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ m - s 2)
      rwa [Nat.cast_sub hs.le] at this
    have hdiv_le := div_le_self (by positivity : (0 : ℚ) ≤ (s 0 : ℚ) + (s 1 : ℚ)) hden1
    have hK_gt : (s 0 : ℚ) + (s 1 : ℚ) < ((K + 1 : ℕ) : ℚ) := by
      dsimp only [K]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) (s 2)]
    linarith
  exact hnot_top z_lim hspan_lim htop

private lemma not_inNewtonPolyhedron_of_dissolve [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {a b m : ℕ} (hab : 1 ≤ a + b)
    (hw : (a : ℚ) * α + (b : ℚ) * β = 1) {f : S} (hf : f ∈ weightedIdeal u v z α β m)
    {c lam : ResidueField S}
    (hinit : weightedInitialForm hdim hspan hα hβ m hf =
      C c * (X 2 + C lam * X 0 ^ a * X 1 ^ b) ^ m) :
    ¬ inNewtonPolyhedron u v (z + residueSection S lam * u ^ a * v ^ b) f m (a, b) := by
  let z' := z + residueSection S lam * u ^ a * v ^ b
  have hspan' : Ideal.span {u, v, z'} = maximalIdeal S := (span_param_change_z hab).trans hspan
  have hgt := (dissolve_solvable_vertex hdim hspan hα hβ hab hw hf hinit).2
  let D : ℕ := m.factorial * α.den * β.den
  have hD_pos : (0 : ℚ) < (D : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos m) α.pos) β.pos
  let ε : ℚ := (D : ℚ)⁻¹
  have h1ε_pos : 0 < 1 + ε := by have := inv_pos.mpr hD_pos; linarith
  have hge_all : ∀ p ∈ polyhedronPoints hdim hspan' f m, 1 + ε ≤ p.1 * α + p.2 * β := by
    rintro p ⟨s, hs, hcs, rfl⟩
    have hstrict := hgt _ ⟨s, hs, hcs, rfl⟩
    obtain ⟨q_fac, hq_fac⟩ := Nat.dvd_factorial (by omega : 0 < m - s 2) (by omega : m - s 2 ≤ m)
    have hα_int : (α.den : ℚ) * α = (α.num : ℚ) := by
      have h := α.num_div_den; rw [div_eq_iff (Nat.cast_ne_zero.mpr α.pos.ne')] at h; linarith
    have hβ_int : (β.den : ℚ) * β = (β.num : ℚ) := by
      have h := β.num_div_den; rw [div_eq_iff (Nat.cast_ne_zero.mpr β.pos.ne')] at h; linarith
    have hmul_int : ∃ k : ℤ,
        (D : ℚ) * ((projPoint m s).1 * α + (projPoint m s).2 * β) = (k : ℚ) := by
      have hsub_cast : (m : ℚ) - (s 2 : ℚ) = ((m - s 2 : ℕ) : ℚ) := (Nat.cast_sub hs.le).symm
      have hne' : ((m - s 2 : ℕ) : ℚ) ≠ 0 := by
        rw [← hsub_cast]; exact (sub_pos.mpr (Nat.cast_lt.mpr hs)).ne'
      refine ⟨(q_fac : ℤ) * ((s 0 : ℤ) * α.num * (β.den : ℤ) +
        (s 1 : ℤ) * β.num * (α.den : ℤ)), ?_⟩
      rw [projPoint_fst_eq, projPoint_snd_eq, hsub_cast]
      dsimp only [D]; rw [hq_fac]; push_cast; field_simp [hne']
      linear_combination (q_fac : ℚ) * (s 0 : ℚ) * (β.den : ℚ) * hα_int +
        (q_fac : ℚ) * (s 1 : ℚ) * (α.den : ℚ) * hβ_int
    obtain ⟨k, hk⟩ := hmul_int
    have hk_gt : (D : ℤ) < k := by
      exact_mod_cast (show ((D : ℤ) : ℚ) < (k : ℚ) by rw [← hk]; push_cast; nlinarith)
    have hk_ge : (D : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_gt
    have h1 : (D : ℚ) + 1 ≤ (D : ℚ) * ((projPoint m s).1 * α + (projPoint m s).2 * β) := by
      rw [hk]; exact hk_ge
    have h2 : (1 + ε) * (D : ℚ) = (D : ℚ) + 1 := by dsimp only [ε]; field_simp
    nlinarith
  have hf_scaled : f ∈ weightedIdeal u v z' (α / (1 + ε)) (β / (1 + ε)) m := by
    rw [mem_weightedIdeal_iff_polyhedronPoints hdim hspan' (div_pos hα h1ε_pos)
      (div_pos hβ h1ε_pos) m f]
    intro p hp; have h1 := hge_all p hp
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, one_le_div h1ε_pos]; exact h1
  intro hin
  have hge := hin.2.2 (α / (1 + ε)) (β / (1 + ε)) (div_pos hα h1ε_pos)
    (div_pos hβ h1ε_pos) hf_scaled
  dsimp only at hge
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hw, one_le_div h1ε_pos] at hge
  have := inv_pos.mpr hD_pos; linarith

/-- **Full Hironaka Preparation** in a complete 3D regular local ring `(S, 𝔪)`:
for `2 ≤ m`, `f ∈ 𝔪^m`, `∀ w, Prime w → ¬ w^m ∣ f`, and `N₀ : ℕ` with
`∀ a : ℕ, leftmostA ≤ a → N₀ ≤ a`, there exists a shift `z' = z + u ^ N₀ * g` such that:
- `Δ(f; u, v; z') ⊆ Δ(f; u, v; z)` (hence `deltaInv ≤ deltaInv'` and `leftmostA ≤ leftmostA'`),
- `deltaInv (u, v, z') f m ≠ ⊤`,
- `IsHironakaPrepared (u, v, z') f m` (`¬ IsDiagonalSolvable` and no solvable lattice vertex),
- `1 < deltaInv (u, v, z) f m → z' - z ∈ 𝔪^2`. -/
theorem exists_hironakaPrepared [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m N₀ : ℕ} (hm : 2 ≤ m) (hf : f ∈ maximalIdeal S ^ m)
    (hpow : ∀ w : S, Prime w → ¬ w ^ m ∣ f)
    (hN₀ : ∀ a : ℕ, leftmostA hdim hspan f m ≤ (a : WithTop ℚ) → N₀ ≤ a) :
    ∃ (z' : S) (hspan' : Ideal.span {u, v, z'} = maximalIdeal S) (g : S),
      z' = z + u ^ N₀ * g ∧
      (∀ p, inNewtonPolyhedron u v z' f m p → inNewtonPolyhedron u v z f m p) ∧
      deltaInv hdim hspan f m ≤ deltaInv hdim hspan' f m ∧
      deltaInv hdim hspan' f m ≠ ⊤ ∧
      IsHironakaPrepared hdim hspan' f m ∧
      ((1 : WithTop ℚ) < deltaInv hdim hspan f m → z' - z ∈ maximalIdeal S ^ 2) := by
  classical
  obtain ⟨z₀, hspan₀, g₀, hz₀_eq, hΔ₀, hδ₀_le, hδ₀_ne, hnd₀, hsq₀⟩ :=
    exists_diagPrepared_shrinking hdim hspan hm hf hpow hN₀
  cases hδ₀_val : deltaInv hdim hspan₀ f m with
  | top => exact absurd hδ₀_val hδ₀_ne
  | coe d =>
    have hd_ge1 : (1 : ℚ) ≤ d := by
      have h1 : (1 : WithTop ℚ) ≤ deltaInv hdim hspan₀ f m :=
        (one_le_deltaInv hdim hspan hf).trans hδ₀_le
      rw [hδ₀_val] at h1; exact WithTop.coe_le_coe.mp h1
    have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge1
    let St :=
      { p : S × S //
        ∃ (hsp : Ideal.span {u, v, p.1} = maximalIdeal S),
          p.1 = z + u ^ N₀ * p.2 ∧
          (∀ q, inNewtonPolyhedron u v p.1 f m q → inNewtonPolyhedron u v z₀ f m q) ∧
          deltaInv hdim hsp f m = (d : WithTop ℚ) ∧
          ¬ IsDiagonalSolvable hdim hsp f m ∧
          ((1 : WithTop ℚ) < deltaInv hdim hspan f m → p.1 - z ∈ maximalIdeal S ^ 2) }
    let s0 : St := ⟨(z₀, g₀), hspan₀, hz₀_eq, fun _ h ↦ h, hδ₀_val, hnd₀, hsq₀⟩
    by_cases hterm : ∃ x : St,
        ∀ (hsp : Ideal.span {u, v, x.1.1} = maximalIdeal S) (a b : ℕ), 1 ≤ a + b →
          ¬ IsVertexSolvable hdim hsp f m a b
    · obtain ⟨x, hnv⟩ := hterm
      obtain ⟨hsp, hzg, hΔx, hδx, hndx, hsqx⟩ := x.2
      exact ⟨x.1.1, hsp, x.1.2, hzg, fun q hq ↦ hΔ₀ q (hΔx q hq),
        by rw [hδx, ← hδ₀_val]; exact hδ₀_le,
        by rw [hδx]; exact WithTop.coe_ne_top,
        ⟨hndx, hnv hsp⟩, hsqx⟩
    · push Not at hterm
      have hstep : ∀ x : St,
          ∃ (y : St) (ab : ℕ × ℕ), 1 ≤ ab.1 + ab.2 ∧
            (∀ (hsp : Ideal.span {u, v, x.1.1} = maximalIdeal S) (a' b' : ℕ),
              1 ≤ a' + b' → IsVertexSolvable hdim hsp f m a' b' → ab.1 + ab.2 ≤ a' + b') ∧
            inNewtonPolyhedron u v x.1.1 f m (ab.1, ab.2) ∧
            ¬ inNewtonPolyhedron u v y.1.1 f m (ab.1, ab.2) ∧
            (∀ q, inNewtonPolyhedron u v y.1.1 f m q → inNewtonPolyhedron u v x.1.1 f m q) ∧
            N₀ ≤ ab.1 ∧
            y.1.1 - x.1.1 ∈ maximalIdeal S ^ (ab.1 + ab.2) ∧
            y.1.2 - x.1.2 ∈ maximalIdeal S ^ (ab.1 - N₀ + ab.2) := by
        intro x
        obtain ⟨hsp, hzg, hΔx, hδx, hndx, hsqx⟩ := x.2
        have hex : ∃ N : ℕ, 1 ≤ N ∧ ∃ a b : ℕ, a + b = N ∧ IsVertexSolvable hdim hsp f m a b := by
          obtain ⟨_, a, b, hab, hsv⟩ := hterm x
          exact ⟨a + b, hab, a, b, rfl, hsv⟩
        obtain ⟨_, a, b, hab_eq, hsolv⟩ := Nat.find_spec hex
        have hmin : ∀ (hsp' : Ideal.span {u, v, x.1.1} = maximalIdeal S) (a' b' : ℕ),
            1 ≤ a' + b' → IsVertexSolvable hdim hsp' f m a' b' → a + b ≤ a' + b' := by
          intro hsp' a' b' hab' hsv'
          rw [hab_eq]; exact Nat.find_min' hex ⟨hab', a', b', rfl, hsv'⟩
        have hp_mem : ((a : ℚ), (b : ℚ)) ∈ polyhedronPoints hdim hsp f m :=
          mem_polyhedronPoints_of_isVertexSolvable hdim hsp (by omega) hsolv
        have hab_in : inNewtonPolyhedron u v x.1.1 f m (a, b) :=
          polyhedronPoints_subset_newtonPolyhedron hdim hsp f m hp_mem
        have hd_le_ab : d ≤ (a : ℚ) + (b : ℚ) := by
          have := deltaInv_le_projPoint_sum hdim hsp f m hp_mem
          rw [hδx] at this; exact WithTop.coe_le_coe.mp this
        have hN₀_le : N₀ ≤ a := by
          apply hN₀
          have hA_le := leftmostA_le_of_inNewtonPolyhedron_subset hdim hspan hsp f m
            (fun q hq ↦ hΔ₀ q (hΔx q hq))
          have h2 : leftmostA hdim hsp f m ≤ ((a : ℚ) : WithTop ℚ) :=
            leftmostA_le_projPoint hdim hsp f m hp_mem
          exact hA_le.trans (by exact_mod_cast h2)
        obtain ⟨α, β, hα, hβ, hw, hf_w, c, lam, _, _, hinit⟩ := hsolv
        let r : S := residueSection S lam
        let z' : S := x.1.1 + r * u ^ a * v ^ b
        let g' : S := x.1.2 + r * u ^ (a - N₀) * v ^ b
        have hab1 : 1 ≤ a + b := by omega
        have hsp' : Ideal.span {u, v, z'} = maximalIdeal S := (span_param_change_z hab1).trans hsp
        have hzg' : z' = z + u ^ N₀ * g' := by
          dsimp only [z', g']; rw [hzg, mul_add]
          have hpow : u ^ N₀ * (r * u ^ (a - N₀) * v ^ b) = r * u ^ a * v ^ b := by
            rw [show u ^ N₀ * (r * u ^ (a - N₀) * v ^ b) =
              r * (u ^ N₀ * u ^ (a - N₀)) * v ^ b by ring, ← pow_add, Nat.add_sub_of_le hN₀_le]
          rw [hpow]; ring
        have hΔ' : ∀ q, inNewtonPolyhedron u v z' f m q → inNewtonPolyhedron u v x.1.1 f m q :=
          fun q hq ↦ inNewtonPolyhedron_of_param_change_z hab_in hq
        have hnot_in : ¬ inNewtonPolyhedron u v z' f m (a, b) :=
          not_inNewtonPolyhedron_of_dissolve hdim hsp hα hβ hab1 hw hf_w hinit
        obtain ⟨hδ', hnd'⟩ := deltaInv_and_not_diagSolv_of_vertex_shift hdim hsp hab1 hd_pos hδx
          hndx hd_le_ab (r := r)
        have hu_m : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
        have hv_m : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
        have hz_diff : z' - x.1.1 ∈ maximalIdeal S ^ (a + b) := by
          dsimp only [z']; rw [add_sub_cancel_left, mul_assoc, pow_add]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hu_m a)
            (Ideal.pow_mem_pow hv_m b))
        have hg_diff : g' - x.1.2 ∈ maximalIdeal S ^ (a - N₀ + b) := by
          dsimp only [g']; rw [add_sub_cancel_left, mul_assoc, pow_add]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hu_m (a - N₀))
            (Ideal.pow_mem_pow hv_m b))
        have hsq' : (1 : WithTop ℚ) < deltaInv hdim hspan f m → z' - z ∈ maximalIdeal S ^ 2 := by
          intro h1
          have h1d : (1 : ℚ) < d := WithTop.coe_lt_coe.mp (hδ₀_val ▸ h1.trans_le hδ₀_le)
          have h2ab : 2 ≤ a + b := by
            have : (1 : ℚ) < ((a + b : ℕ) : ℚ) := by push_cast; linarith
            have : 1 < a + b := by exact_mod_cast this
            omega
          rw [show z' - z = (z' - x.1.1) + (x.1.1 - z) by ring]
          exact add_mem (Ideal.pow_le_pow_right h2ab hz_diff) (hsqx h1)
        exact ⟨⟨(z', g'), hsp', hzg', fun q hq ↦ hΔx q (hΔ' q hq), hδ', hnd', hsq'⟩,
          (a, b), hab1, hmin, hab_in, hnot_in, hΔ', hN₀_le, hz_diff, hg_diff⟩
      let seq : ℕ → St := Nat.rec s0 (fun _ x ↦ Classical.choose (hstep x))
      let ab (k : ℕ) : ℕ × ℕ := Classical.choose (Classical.choose_spec (hstep (seq k)))
      have hspec (k : ℕ) :
          1 ≤ (ab k).1 + (ab k).2 ∧
          (∀ (hsp : Ideal.span {u, v, (seq k).1.1} = maximalIdeal S) (a' b' : ℕ),
            1 ≤ a' + b' → IsVertexSolvable hdim hsp f m a' b' → (ab k).1 + (ab k).2 ≤ a' + b') ∧
          inNewtonPolyhedron u v (seq k).1.1 f m ((ab k).1, (ab k).2) ∧
          ¬ inNewtonPolyhedron u v (seq (k + 1)).1.1 f m ((ab k).1, (ab k).2) ∧
          (∀ q, inNewtonPolyhedron u v (seq (k + 1)).1.1 f m q →
            inNewtonPolyhedron u v (seq k).1.1 f m q) ∧
          N₀ ≤ (ab k).1 ∧
          (seq (k + 1)).1.1 - (seq k).1.1 ∈ maximalIdeal S ^ ((ab k).1 + (ab k).2) ∧
          (seq (k + 1)).1.2 - (seq k).1.2 ∈ maximalIdeal S ^ ((ab k).1 - N₀ + (ab k).2) :=
        Classical.choose_spec (Classical.choose_spec (hstep (seq k)))
      have hΔ_mono : ∀ {i j : ℕ}, i ≤ j →
          ∀ q, inNewtonPolyhedron u v (seq j).1.1 f m q →
            inNewtonPolyhedron u v (seq i).1.1 f m q := by
        intro i j hij
        induction hij with
        | refl => exact fun _ h ↦ h
        | @step j hij ih => exact fun q hq ↦ ih q ((hspec j).2.2.2.2.1 q hq)
      have hab_inj : Function.Injective ab := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hΔ_mono (Nat.succ_le_of_lt hlt) _ (hspec j).2.2.1
          rw [← hij] at h1; exact (hspec i).2.2.2.1 h1
        · have h1 := hΔ_mono (Nat.succ_le_of_lt hgt) _ (hspec i).2.2.1
          rw [hij] at h1; exact (hspec j).2.2.2.1 h1
      have hev_large : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M + N₀ ≤ (ab k).1 + (ab k).2 := by
        intro M
        let finBox : Finset (ℕ × ℕ) := Finset.range (M + N₀) ×ˢ Finset.range (M + N₀)
        have hbad_fin : (ab ⁻¹' (finBox : Set (ℕ × ℕ))).Finite :=
          finBox.finite_toSet.preimage hab_inj.injOn
        by_cases hne : hbad_fin.toFinset.Nonempty
        · refine ⟨hbad_fin.toFinset.max' hne + 1, fun k hk ↦ ?_⟩
          by_contra hlt; push Not at hlt
          have hk_bad : k ∈ hbad_fin.toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
          have hle := Finset.le_max' _ k hk_bad; omega
        · refine ⟨0, fun k _ ↦ ?_⟩
          by_contra hlt; push Not at hlt
          apply hne; refine ⟨k, ?_⟩
          rw [Set.Finite.mem_toFinset]
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
      let idx : ℕ → ℕ := Nat.rec (Classical.choose (hev_large 0))
        (fun n prev ↦ max prev (Classical.choose (hev_large (n + 1))))
      have hidx_mono : Monotone idx := monotone_nat_of_le_succ fun n ↦ le_max_left _ _
      have hidx_ge (M : ℕ) : ∀ k ≥ idx M, M + N₀ ≤ (ab k).1 + (ab k).2 := by
        cases M with
        | zero => exact Classical.choose_spec (hev_large 0)
        | succ n =>
          intro k hk
          exact Classical.choose_spec (hev_large (n + 1)) k ((le_max_right _ _).trans hk)
      have hz_diff_tail (M : ℕ) : ∀ {i j : ℕ}, idx M ≤ i → i ≤ j →
          (seq j).1.1 - (seq i).1.1 ∈ maximalIdeal S ^ M := by
        intro i j hMi hij
        induction hij with
        | refl => simp
        | @step j hij ih =>
          rw [show (seq (j + 1)).1.1 - (seq i).1.1 =
              ((seq (j + 1)).1.1 - (seq j).1.1) + ((seq j).1.1 - (seq i).1.1) by ring]
          have hge := hidx_ge M j (hMi.trans hij)
          exact add_mem (Ideal.pow_le_pow_right (by omega) (hspec j).2.2.2.2.2.2.1) ih
      have hg_diff_tail (M : ℕ) : ∀ {i j : ℕ}, idx M ≤ i → i ≤ j →
          (seq j).1.2 - (seq i).1.2 ∈ maximalIdeal S ^ M := by
        intro i j hMi hij
        induction hij with
        | refl => simp
        | @step j hij ih =>
          rw [show (seq (j + 1)).1.2 - (seq i).1.2 =
              ((seq (j + 1)).1.2 - (seq j).1.2) + ((seq j).1.2 - (seq i).1.2) by ring]
          have hge := hidx_ge M j (hMi.trans hij)
          have hN₀_j := (hspec j).2.2.2.2.2.1
          exact add_mem (Ideal.pow_le_pow_right (by omega) (hspec j).2.2.2.2.2.2.2) ih
      obtain ⟨z_lim, hz_sub⟩ := adic_limit (fun M ↦ (seq (idx M)).1.1) fun {i j} hij ↦
        hz_diff_tail i le_rfl (hidx_mono hij)
      obtain ⟨g_lim, hg_sub⟩ := adic_limit (fun M ↦ (seq (idx M)).1.2) fun {i j} hij ↦
        hg_diff_tail i le_rfl (hidx_mono hij)
      have hzg_lim : z_lim = z + u ^ N₀ * g_lim := eq_of_sub_mem_pow_all fun M ↦ by
        obtain ⟨_, hzgM, _, _, _, _⟩ := (seq (idx M)).2
        rw [show z_lim - (z + u ^ N₀ * g_lim) =
          (z_lim - (seq (idx M)).1.1) - u ^ N₀ * (g_lim - (seq (idx M)).1.2) by rw [hzgM]; ring]
        exact sub_mem (hz_sub M) (Ideal.mul_mem_left _ _ (hg_sub M))
      have hspan_lim : Ideal.span {u, v, z_lim} = maximalIdeal S := by
        obtain ⟨hsp2, _, _, _, _, _⟩ := (seq (idx 2)).2
        exact span_eq_maximalIdeal_of_sub_mem_sq hsp2 (hz_sub 2)
      have hΔ_lim : ∀ q, inNewtonPolyhedron u v z_lim f m q → inNewtonPolyhedron u v z f m q := by
        intro q hq
        refine ⟨hq.1, hq.2.1, fun α β hα hβ hf_ab ↦ hq.2.2 α β hα hβ ?_⟩
        rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan_lim hα hβ m f]
        intro s hcs
        let M := s 0 + s 1 + s 2 + 1
        obtain ⟨hspM, _, hΔM, _, _, _⟩ := (seq (idx M)).2
        have htc := taylorCoeff_eq_of_sub_mem_pow hdim hspM hspan_lim f (s := s) (hz_sub M)
          (by omega)
        have hwfM : f ∈ weightedIdeal u v (seq (idx M)).1.1 α β m := by
          rw [mem_weightedIdeal_iff_polyhedronPoints hdim hspM hα hβ m f]
          exact fun p hp ↦ (hΔ₀ p (hΔM p
            (polyhedronPoints_subset_newtonPolyhedron hdim hspM f m hp))).2.2 α β hα hβ hf_ab
        exact (mem_weightedIdeal_iff_taylorCoeff hdim hspM hα hβ m f).mp hwfM s (htc ▸ hcs)
      have hagree_weights : ∀ (α β : ℚ) (hα : 0 < α) (hβ : 0 < β),
          ∃ B : ℕ, ∀ (M : ℕ), B ≤ M →
            ∀ (hspM : Ideal.span {u, v, (seq (idx M)).1.1} = maximalIdeal S),
              (f ∈ weightedIdeal u v z_lim α β m ↔
                f ∈ weightedIdeal u v (seq (idx M)).1.1 α β m) ∧
              ∀ (h1 : f ∈ weightedIdeal u v z_lim α β m)
                (h2 : f ∈ weightedIdeal u v (seq (idx M)).1.1 α β m),
                weightedInitialForm hdim hspan_lim hα hβ m h1 =
                  weightedInitialForm hdim hspM hα hβ m h2 := by
        intro α β hα hβ
        let c_w : ℚ := min (min α β) 1
        have hc_pos : 0 < c_w := lt_min (lt_min hα hβ) one_pos
        obtain ⟨B, hB_gt⟩ := exists_nat_gt ((m : ℚ) / c_w)
        have hdeg_lt : ∀ s : Fin 3 →₀ ℕ,
            monomialWeight α β s ≤ (m : ℚ) → s 0 + s 1 + s 2 < B := by
          intro s hs
          have h1 : c_w ≤ α := (min_le_left _ _).trans (min_le_left _ _)
          have h2 : c_w ≤ β := (min_le_left _ _).trans (min_le_right _ _)
          have h3 : c_w ≤ 1 := min_le_right _ _
          have hB1 : (m : ℚ) < (B : ℚ) * c_w := (div_lt_iff₀ hc_pos).mp hB_gt
          rw [monomialWeight_def] at hs
          have h4 : ((s 0 + s 1 + s 2 : ℕ) : ℚ) * c_w ≤ (m : ℚ) := by
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1),
              Nat.cast_nonneg (α := ℚ) (s 2)]
          exact_mod_cast (show ((s 0 + s 1 + s 2 : ℕ) : ℚ) < (B : ℚ) by nlinarith)
        refine ⟨B, fun M hBM hspM ↦ ⟨?_, ?_⟩⟩
        · rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan_lim hα hβ m f,
            mem_weightedIdeal_iff_taylorCoeff hdim hspM hα hβ m f]
          constructor <;> intro h s hcs
          · by_contra hlt; push Not at hlt
            have htc := taylorCoeff_eq_of_sub_mem_pow hdim hspM hspan_lim f (s := s) (hz_sub M)
              ((hdeg_lt s hlt.le).trans_le hBM)
            exact not_lt_of_ge (h s (htc.symm ▸ hcs)) hlt
          · by_contra hlt; push Not at hlt
            have htc := taylorCoeff_eq_of_sub_mem_pow hdim hspM hspan_lim f (s := s) (hz_sub M)
              ((hdeg_lt s hlt.le).trans_le hBM)
            exact not_lt_of_ge (h s (htc ▸ hcs)) hlt
        · intro h1 h2; ext s
          rw [coeff_weightedInitialForm, coeff_weightedInitialForm]
          split_ifs with hws
          · exact taylorCoeff_eq_of_sub_mem_pow hdim hspM hspan_lim f (s := s) (hz_sub M)
              ((hdeg_lt s hws.le).trans_le hBM)
          · rfl
      have hinv_d : 0 < d⁻¹ := inv_pos.mpr hd_pos
      obtain ⟨Bd, hBd⟩ := hagree_weights d⁻¹ d⁻¹ hinv_d hinv_d
      obtain ⟨hspBd, _, _, hδBd, hndBd, _⟩ := (seq (idx Bd)).2
      have hδ_lim : deltaInv hdim hspan_lim f m = (d : WithTop ℚ) := by
        have hfw_Bd : f ∈ weightedIdeal u v (seq (idx Bd)).1.1 d⁻¹ d⁻¹ m :=
          (le_deltaInv_iff_mem_weightedIdeal hdim hspBd f m hd_pos).mp (le_of_eq hδBd.symm)
        have hfw_lim : f ∈ weightedIdeal u v z_lim d⁻¹ d⁻¹ m :=
          (hBd Bd le_rfl hspBd).1.mpr hfw_Bd
        refine le_antisymm ?_
          ((le_deltaInv_iff_mem_weightedIdeal hdim hspan_lim f m hd_pos).mpr hfw_lim)
        obtain ⟨_, ⟨s, hs, hcs, rfl⟩, hsum⟩ := exists_min_sum_point hdim hspBd f m hδBd
        have hws : monomialWeight d⁻¹ d⁻¹ s = (m : ℚ) := by
          have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
          rw [monomialWeight_def]
          rw [projPoint_fst_eq, projPoint_snd_eq, ← add_div, div_eq_iff hden.ne'] at hsum
          have h1 : ((s 0 : ℚ) + (s 1 : ℚ)) * d⁻¹ = (m : ℚ) - (s 2 : ℚ) := by
            rw [hsum, mul_right_comm, mul_inv_cancel₀ hd_pos.ne', one_mul]
          linarith
        have htc : taylorCoeff hdim hspan_lim f s = taylorCoeff hdim hspBd f s := by
          have := congrArg (fun P ↦ P.coeff s) ((hBd Bd le_rfl hspBd).2 hfw_lim hfw_Bd)
          rw [coeff_weightedInitialForm, coeff_weightedInitialForm] at this
          simpa [hws] using this
        rw [← hsum]
        exact deltaInv_le_projPoint_sum hdim hspan_lim f m ⟨s, hs, htc.symm ▸ hcs, rfl⟩
      have hnd_lim : ¬ IsDiagonalSolvable hdim hspan_lim f m := by
        rintro ⟨n, hn, hδn, P, c, hPhom, hinit_lim⟩
        have hnd_eq : d = (n : ℚ) := WithTop.coe_injective (hδ_lim.symm.trans hδn)
        subst hnd_eq
        have hfw_lim : f ∈ weightedIdeal u v z_lim (n : ℚ)⁻¹ (n : ℚ)⁻¹ m :=
          (le_deltaInv_iff_mem_weightedIdeal hdim hspan_lim f m hd_pos).mp (le_of_eq hδ_lim.symm)
        have hfw_Bd : f ∈ weightedIdeal u v (seq (idx Bd)).1.1 (n : ℚ)⁻¹ (n : ℚ)⁻¹ m :=
          (hBd Bd le_rfl hspBd).1.mp hfw_lim
        exact hndBd ⟨n, hn, hδBd, P, c, hPhom,
          ((hBd Bd le_rfl hspBd).2 hfw_lim hfw_Bd).symm.trans hinit_lim⟩
      have hnv_lim : ∀ a b : ℕ, 1 ≤ a + b → ¬ IsVertexSolvable hdim hspan_lim f m a b := by
        intro a b hab ⟨α, β, hα, hβ, hw, hf_w, c, lam, hc, hlam, hinit_lim⟩
        obtain ⟨B, hB⟩ := hagree_weights α β hα hβ
        let M := max B (a + b + 1)
        obtain ⟨hspM, _, _, _, _, _⟩ := (seq (idx M)).2
        have hf_M : f ∈ weightedIdeal u v (seq (idx M)).1.1 α β m :=
          (hB M (le_max_left B _) hspM).1.mp hf_w
        have hsolv_M : IsVertexSolvable hdim hspM f m a b :=
          ⟨α, β, hα, hβ, hw, hf_M, c, lam, hc, hlam,
            ((hB M (le_max_left B _) hspM).2 hf_w hf_M).symm.trans hinit_lim⟩
        have hsum1 : (ab (idx M)).1 + (ab (idx M)).2 ≤ a + b :=
          (hspec (idx M)).2.1 hspM a b hab hsolv_M
        have hsum2 : M + N₀ ≤ (ab (idx M)).1 + (ab (idx M)).2 := hidx_ge M (idx M) le_rfl
        have hlt_M : a + b < M := lt_of_lt_of_le (Nat.lt_succ_self (a + b)) (le_max_right B _)
        omega
      have hsq_lim : (1 : WithTop ℚ) < deltaInv hdim hspan f m →
          z_lim - z ∈ maximalIdeal S ^ 2 := fun h1 ↦ by
        obtain ⟨_, _, _, _, _, hsq2⟩ := (seq (idx 2)).2
        rw [show z_lim - z = (z_lim - (seq (idx 2)).1.1) + ((seq (idx 2)).1.1 - z) by ring]
        exact add_mem (hz_sub 2) (hsq2 h1)
      exact ⟨z_lim, hspan_lim, g_lim, hzg_lim, hΔ_lim,
        by rw [hδ_lim, ← hδ₀_val]; exact hδ₀_le,
        by rw [hδ_lim]; exact WithTop.coe_ne_top,
        ⟨hnd_lim, hnv_lim⟩, hsq_lim⟩

end HironakaPreparation

end AlgebraicGeometry



