module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.NumberTheory.NewtonPolygon.Irreducible
import TauCeti.NumberTheory.NewtonPolygon.Slopes

/-!
# Dumas's Irreducibility Criterion via Newton Polygons

This module proves Dumas's irreducibility criterion for monic integer polynomials over `ℚ` and `ℤ`
using `p`-adic Newton polygons (`Polynomial.irreducible_of_forall_mem_newtonSlopes_eq_div` and
`Polynomial.forall_mem_newtonSlopes_eq_iff` from `TauCeti.NumberTheory.NewtonPolygon`).

## Main results

* `Polynomial.irreducible_map_rat_of_dumas`: Dumas's irreducibility criterion over `ℚ` for a monic
  polynomial `f : ℤ[X]` of positive degree.
* `Polynomial.irreducible_of_dumas`: Dumas's irreducibility criterion over `ℤ`, deduced via
  Gauss's lemma.
-/

public section

namespace Polynomial

private noncomputable def ratPadicAddValuation (p : ℕ) [Fact p.Prime] :
    AddValuation ℚ (WithTop ℝ) :=
  AddValuation.of
    (fun q : ℚ => if q = 0 then (⊤ : WithTop ℝ) else ((padicValRat p q : ℤ) : ℝ))
    (by simp)
    (by simp)
    (fun x y => by
      by_cases hx : x = 0
      · subst hx; simp
      by_cases hy : y = 0
      · subst hy; simp
      by_cases hxy : x + y = 0
      · simp [hxy]
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      exact_mod_cast padicValRat.min_le_padicValRat_add (p := p) hxy)
    (fun x y => by
      by_cases hx : x = 0
      · subst hx; simp
      by_cases hy : y = 0
      · subst hy; simp
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_eq_coe]
      exact_mod_cast padicValRat.mul (p := p) hx hy)

private theorem ratPadicAddValuation_apply (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ratPadicAddValuation p q =
      if q = 0 then (⊤ : WithTop ℝ) else ((padicValRat p q : ℤ) : ℝ) :=
  rfl

private theorem ratPadicAddValuation_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) (hz : z ≠ 0) :
    ratPadicAddValuation p (z : ℚ) = ((padicValNat p z.natAbs : ℝ) : WithTop ℝ) := by
  have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  rw [ratPadicAddValuation_apply, ite_eq_right_iff.mpr (fun h => absurd h hzQ),
    padicValRat.of_int, padicValInt, Nat.padicValNat_def]
  simp

/-- **Dumas's irreducibility criterion**: let `f ∈ ℤ[X]` be a monic polynomial of degree `n ≥ 1`
and let `p` be a prime with `f.coeff 0 ≠ 0` and `k = padicValNat p (f.coeff 0).natAbs`.
If `gcd(k, n) = 1` and for every `0 < j < n` with `f.coeff j ≠ 0`,
`k * (n - j) ≤ n * padicValNat p (f.coeff j).natAbs`, then `f` is irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_dumas {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) (hc0 : f.coeff 0 ≠ 0)
    (hcop : Nat.Coprime (padicValNat p (f.coeff 0).natAbs) f.natDegree)
    (hbound : ∀ j : ℕ, 0 < j → j < f.natDegree → f.coeff j ≠ 0 →
      padicValNat p (f.coeff 0).natAbs * (f.natDegree - j) ≤
        f.natDegree * padicValNat p (f.coeff j).natAbs) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set n : ℕ := f.natDegree
  set k : ℕ := padicValNat p (f.coeff 0).natAbs
  let g : ℚ[X] := f.map (algebraMap ℤ ℚ)
  have hg_mon : g.Monic := hf.map (algebraMap ℤ ℚ)
  have hg_deg : g.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hg_c0 : g.coeff 0 = (f.coeff 0 : ℚ) := by
    rw [Polynomial.coeff_map]
    rfl
  have hg_c0_ne : g.coeff 0 ≠ 0 := hg_c0 ▸ Int.cast_ne_zero.mpr hc0
  have hg_tr : g.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by simpa using hg_c0_ne)
  let v := ratPadicAddValuation p
  have hv_int : ∀ x : ℚ, x ≠ 0 → ∃ m : ℤ, v x = ((m : ℝ) : WithTop ℝ) := fun x hx =>
    ⟨padicValRat p x, by simp [v, ratPadicAddValuation_apply, hx]⟩
  have htr_val : v g.trailingCoeff = ((k : ℝ) : WithTop ℝ) := by
    rw [Polynomial.trailingCoeff, hg_tr, hg_c0]
    exact ratPadicAddValuation_intCast p (f.coeff 0) hc0
  have hld_val : v g.leadingCoeff = 0 := by rw [hg_mon.leadingCoeff, v.map_one]
  have htr_ne : v g.trailingCoeff ≠ ⊤ := htr_val ▸ WithTop.coe_ne_top
  have hld_ne : v g.leadingCoeff ≠ ⊤ := hld_val ▸ WithTop.zero_ne_top
  have hcop_int : ((-k : ℤ)).natAbs.Coprime g.natDegree := hg_deg ▸ (by simpa using hcop)
  have hg_pos : 0 < g.natDegree := by omega
  refine Polynomial.irreducible_of_forall_mem_newtonSlopes_eq_div
    hv_int hg_c0_ne hg_pos hcop_int fun m hm => ?_
  have hslope_eq : m = -((k : ℝ) / (n : ℝ)) := by
    refine (Polynomial.forall_mem_newtonSlopes_eq_iff htr_ne hld_ne).mpr ⟨?_, fun j => ?_⟩ m hm
    · rw [hld_val, htr_val, hg_tr, hg_deg]
      simp only [WithTop.untop₀_zero, WithTop.untop₀_coe, Nat.cast_zero, sub_zero]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    · rw [htr_val, hg_tr]
      simp only [WithTop.untop₀_coe, Nat.cast_zero, sub_zero]
      have hcoeff_j : g.coeff j = (f.coeff j : ℚ) := by
        rw [Polynomial.coeff_map]
        rfl
      rw [hcoeff_j]
      rcases Nat.lt_trichotomy j n with hj_lt | rfl | hj_gt
      · rcases eq_or_ne j 0 with rfl | hj_pos
        · rw [ratPadicAddValuation_intCast p (f.coeff 0) hc0]
          simp [k]
        · by_cases hcj : f.coeff j = 0
          · rw [hcj, Int.cast_zero, v.map_zero]
            exact le_top
          · rw [ratPadicAddValuation_intCast p (f.coeff j) hcj, WithTop.coe_le_coe]
            have hb : ((k * (n - j) : ℕ) : ℝ) ≤
                ((n * padicValNat p (f.coeff j).natAbs : ℕ) : ℝ) := by
              exact_mod_cast hbound j (Nat.pos_of_ne_zero hj_pos) hj_lt hcj
            push_cast [Nat.cast_sub hj_lt.le] at hb
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hdeg
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            nlinarith [mul_div_cancel₀ (k : ℝ) hn_ne]
      · rw [hf.coeff_natDegree, Int.cast_one, v.map_one]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hzero : (k : ℝ) + -((k : ℝ) / (n : ℝ)) * (n : ℝ) = 0 := by
          field_simp
          ring
        rw [hzero, WithTop.coe_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, Int.cast_zero, v.map_zero]
        exact le_top
  rw [hslope_eq, hg_deg]
  push_cast
  ring

/-- **Dumas's irreducibility criterion over `ℤ`**: under the hypotheses of
`Polynomial.irreducible_map_rat_of_dumas`, a monic polynomial `f : ℤ[X]` is irreducible in `ℤ[X]`.
-/
theorem irreducible_of_dumas {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) (hc0 : f.coeff 0 ≠ 0)
    (hcop : Nat.Coprime (padicValNat p (f.coeff 0).natAbs) f.natDegree)
    (hbound : ∀ j : ℕ, 0 < j → j < f.natDegree → f.coeff j ≠ 0 →
      padicValNat p (f.coeff 0).natAbs * (f.natDegree - j) ≤
        f.natDegree * padicValNat p (f.coeff j).natAbs) :
    Irreducible f :=
  (IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hf.isPrimitive).mpr
    (irreducible_map_rat_of_dumas hf hdeg hp hc0 hcop hbound)

end Polynomial
