module

public import PaperLib.NumberTheory.ClassFieldHecke.CubicCuspBound
public import PaperLib.NumberTheory.ClassFieldHecke.CubicGeometryCount
public import PaperLib.NumberTheory.ClassFieldHecke.CubicLocalDensity
public import PaperLib.NumberTheory.ClassFieldHecke.CubicTorsionAlgebra
public import TauCeti.NumberTheory.FundamentalDiscriminant

import PaperLib.NumberTheory.ClassFieldHecke.CubicContentBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction

/-!
# Large-Prime Uniform Sieve Tail for Binary Cubic Forms

Establishes the uniform large-prime tail bound in the Davenport–Heilbronn sieve for integral
symmetric binary cubic forms with positive leading coefficient and reduced Hessian: for every
cutoff `Y ≥ 5` and every `N : ℕ`,
```
#(symCubicLocalSet Y N \ symCubicFundSet N) ≤ C_tail * N / √Y.
```
Using `CubicLocalDensity.odd_prime_sq_dvd_cubicDisc_cases`, every excluded form falls into one of
three families:
1. **Case 1 (full prime divisibility)**: `p ∣ (v.a, v.b, v.c, v.d)` for some prime `p > Y`,
   contributing `O(N / p⁴)`.
2. **Case 2 (ramified `SL(2, ℤ)`-translate)**: `p² ∣ (sl2Act γ v).a ∧ p ∣ (sl2Act γ v).b` for
   some prime `p > Y`, bounded by `O(N / p²)` via Hermite factorization of determinant-`p`
   matrices and the reduced-form stabilizer bound `|Stab| ≤ 6`.
3. **Case 3 (odd squarefree Hessian content `g > Y`)**: bounded by `O(N / √Y)` via
   `CubicContentBound.card_symCubic_pos_content_le` and `sum_picThreeTorsionCard_le`.
-/

@[expose] public section

namespace TauCeti.CubicSieveTail

open TauCeti.CubicTorsionAlgebra TauCeti.CubicLocalDensity TauCeti.CubicGeometryCount
open TauCeti.CubicCuspBound TauCeti.CubicContentBound BinaryQuadraticForm
open SymCubic GlobalNumberFields
open scoped Finset Matrix MatrixGroups

/-! ### Part 1: Fundamental Cubic Set and Elementary Tail Sums -/

/-- Integral symmetric binary cubic forms in `symCubicPosSet N` whose negated cubic discriminant
`-v.cubicDisc` is a fundamental discriminant. -/
def symCubicFundSet (N : ℕ) : Set (SymCubic ℤ) :=
  {v ∈ symCubicPosSet N | Int.IsFundamentalDiscr (-v.cubicDisc)}

theorem symCubicFundSet_def (N : ℕ) :
    symCubicFundSet N = {v ∈ symCubicPosSet N | Int.IsFundamentalDiscr (-v.cubicDisc)} := by
  rfl

@[simp]
theorem mem_symCubicFundSet {N : ℕ} {v : SymCubic ℤ} :
    v ∈ symCubicFundSet N ↔ v ∈ symCubicPosSet N ∧ Int.IsFundamentalDiscr (-v.cubicDisc) := by
  rfl

theorem symCubicFundSet_subset_symCubicLocalSet (Y N : ℕ) :
    symCubicFundSet N ⊆ symCubicLocalSet Y N := by
  intro v ⟨hvpos, hfund⟩
  obtain ⟨h2, hodd⟩ := (isFundamentalDiscr_neg_cubicDisc_iff v).mp hfund
  refine ⟨hvpos, h2, fun p hp ↦ ?_⟩
  change p ∈ (Finset.Icc 3 Y).filter Nat.Prime at hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  exact hodd p hp.2 (by omega)

theorem finite_symCubicFundSet (N : ℕ) : (symCubicFundSet N).Finite :=
  (card_symCubicPosSet_le N).1.subset fun _ hv ↦ hv.1

/-- Elementary divisor bound `d(g) ≤ 2 √g` for `1 ≤ g`. -/
private theorem card_divisors_le_two_sqrt {g : ℕ} (hg : 1 ≤ g) :
    (#(Nat.divisors g) : ℝ) ≤ 2 * Real.sqrt (g : ℝ) := by
  set s := Nat.sqrt g
  let A := (Nat.divisors g).filter (fun d ↦ d ≤ s)
  let B := (Nat.divisors g).filter (fun d ↦ ¬ (d ≤ s))
  have hsplit : #(Nat.divisors g) = #A + #B := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hA : #A ≤ s := by
    have hsub : A ⊆ Finset.Icc 1 s := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (by omega), hd.2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hB : #B ≤ s := by
    have hmaps : ∀ d ∈ B, g / d ∈ Finset.Icc 1 s := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
      have hdg : d ≤ g := Nat.le_of_dvd (by omega) hd.1.1
      have hmul : d * (g / d) = g := Nat.mul_div_cancel' hd.1.1
      have hqpos : 1 ≤ g / d := Nat.div_pos hdg hdpos
      have hqle : g / d ≤ s := by
        by_contra hgt
        have h1 : s + 1 ≤ d := by omega
        have h2 : s + 1 ≤ g / d := by omega
        have h3 : (s + 1) * (s + 1) ≤ d * (g / d) := Nat.mul_le_mul h1 h2
        rw [hmul] at h3
        have h4 : g < (s + 1) * (s + 1) := Nat.lt_succ_sqrt g
        omega
      exact Finset.mem_Icc.mpr ⟨hqpos, hqle⟩
    have hinj : Set.InjOn (fun d : ℕ ↦ g / d) (B : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have hm1 : d₁ * (g / d₁) = g := Nat.mul_div_cancel' hd₁.1.1
      have hm2 : d₂ * (g / d₂) = g := Nat.mul_div_cancel' hd₂.1.1
      have hqpos : 0 < g / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₁.1.1)
        (Nat.pos_of_dvd_of_pos hd₁.1.1 (by omega))
      rw [heq] at hm1
      exact Nat.eq_of_mul_eq_mul_right (by omega) (hm1.trans hm2.symm)
    exact (Finset.card_le_card_of_injOn (fun d ↦ g / d) hmaps hinj).trans
      (by rw [Nat.card_Icc]; omega)
  have hnat : #(Nat.divisors g) ≤ 2 * s := by omega
  have hs_le : (s : ℝ) ≤ Real.sqrt (g : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : s * s ≤ g := Nat.sqrt_le g
    rw [sq]
    exact_mod_cast this
  calc (#(Nat.divisors g) : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 2 * (s : ℝ) := by push_cast; ring
    _ ≤ 2 * Real.sqrt (g : ℝ) := by linarith

private theorem sum_telescoping_Ioc (f : ℕ → ℝ) (Y k : ℕ) :
    ∑ n ∈ Finset.Ioc Y (Y + k), (f (n - 1) - f n) = f Y - f (Y + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIoc : Finset.Ioc Y (Y + (k + 1)) = insert (Y + k + 1) (Finset.Ioc Y (Y + k)) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : Y + k + 1 ∉ Finset.Ioc Y (Y + k) := by
      simp only [Finset.mem_Ioc]; omega
    rw [hIoc, Finset.sum_insert hnot, ih]
    have hsub : Y + k + 1 - 1 = Y + k := by omega
    have hadd : Y + (k + 1) = Y + k + 1 := by omega
    rw [hsub, hadd]
    ring

/-- Telescoping bound `∑_{n ∈ (Y, M]} 1 / n² ≤ 1 / Y` for `Y ≥ 2`. -/
private theorem sum_inv_sq_Ioc_le {Y M : ℕ} (hY : 2 ≤ Y) :
    ∑ n ∈ Finset.Ioc Y M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (Y : ℝ) := by
  by_cases hYM : M ≤ Y
  · have hemp : Finset.Ioc Y M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · obtain ⟨k, rfl⟩ : ∃ k, M = Y + k := ⟨M - Y, by omega⟩
    have hterm : ∀ n ∈ Finset.Ioc Y (Y + k),
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn2 : 2 ≤ n := by omega
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [div_sub_div _ _ hn1_pos.ne' hn_pos.ne', one_mul, mul_one, hcast]
      have hnum : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
      rw [hnum]
      refine one_div_le_one_div_of_le (by nlinarith) ?_
      nlinarith
    calc ∑ n ∈ Finset.Ioc Y (Y + k), (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Ioc Y (Y + k), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / (Y : ℝ) - 1 / ((Y + k : ℕ) : ℝ) :=
          sum_telescoping_Ioc (fun m ↦ 1 / (m : ℝ)) Y k
      _ ≤ 1 / (Y : ℝ) := by
          have : (0 : ℝ) ≤ 1 / ((Y + k : ℕ) : ℝ) := by positivity
          linarith

/-- Telescoping bound `∑_{n ∈ (Y, M]} 1 / (n √n) ≤ 2 / √Y` for `Y ≥ 2`. -/
private theorem sum_inv_mul_sqrt_Ioc_le {Y M : ℕ} (hY : 2 ≤ Y) :
    ∑ n ∈ Finset.Ioc Y M, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 / Real.sqrt (Y : ℝ) := by
  by_cases hYM : M ≤ Y
  · have hemp : Finset.Ioc Y M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · obtain ⟨k, rfl⟩ : ∃ k, M = Y + k := ⟨M - Y, by omega⟩
    have hterm : ∀ n ∈ Finset.Ioc Y (Y + k),
        (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
          2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      set a : ℝ := Real.sqrt (n : ℝ)
      set b : ℝ := Real.sqrt ((n - 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hn_pos
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hn1_pos
      have ha2 : a ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hb2 : b ^ 2 = (n : ℝ) - 1 := by rw [← hcast]; exact Real.sq_sqrt hn1_pos.le
      have hba : b ≤ a := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
      have hdiff : (a - b) * (a + b) = 1 := by nlinarith
      have hsum_le : a + b ≤ 2 * a := by linarith
      have hprod : 1 ≤ 2 * a * (a - b) := by nlinarith
      rw [div_sub_div _ _ hb_pos.ne' ha_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ∑ n ∈ Finset.Ioc Y (Y + k), (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Ioc Y (Y + k),
            (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 / Real.sqrt (Y : ℝ) - 2 / Real.sqrt ((Y + k : ℕ) : ℝ) :=
          sum_telescoping_Ioc (fun m ↦ 2 / Real.sqrt (m : ℝ)) Y k
      _ ≤ 2 / Real.sqrt (Y : ℝ) := by
          have : (0 : ℝ) ≤ 2 / Real.sqrt ((Y + k : ℕ) : ℝ) := by positivity
          linarith

/-! ### Part 2: Matrix Right Action, Reduced-Form Stabilizer, and Hermite Factorization -/

/-- Right `M₂(R)` action on `SymCubic R` corresponding to `f ↦ f ∘ M`. -/
private def matAct {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (v : SymCubic R) : SymCubic R :=
  let α := M 0 0; let β := M 0 1; let γ := M 1 0; let δ := M 1 1
  { a := v.a * α ^ 3 + 3 * v.b * α ^ 2 * γ + 3 * v.c * α * γ ^ 2 + v.d * γ ^ 3
    b := v.a * α ^ 2 * β + v.b * (2 * α * β * γ + α ^ 2 * δ) +
           v.c * (β * γ ^ 2 + 2 * α * γ * δ) + v.d * γ ^ 2 * δ
    c := v.a * α * β ^ 2 + v.b * (β ^ 2 * γ + 2 * α * β * δ) +
           v.c * (2 * β * γ * δ + α * δ ^ 2) + v.d * γ * δ ^ 2
    d := v.a * β ^ 3 + 3 * v.b * β ^ 2 * δ + 3 * v.c * β * δ ^ 2 + v.d * δ ^ 3 }

private theorem matAct_mul {R : Type*} [CommRing R]
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) (v : SymCubic R) :
    matAct (M₁ * M₂) v = matAct M₂ (matAct M₁ v) := by
  ext <;> simp only [matAct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem sl2Act_eq_matAct_inv {R : Type*} [CommRing R] (γ : SL(2, R)) (v : SymCubic R) :
    sl2Act γ v = matAct (↑(γ⁻¹) : Matrix (Fin 2) (Fin 2) R) v := by
  have h00 : (↑(γ⁻¹) : Matrix (Fin 2) (Fin 2) R) 0 0 = γ 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
  have h01 : (↑(γ⁻¹) : Matrix (Fin 2) (Fin 2) R) 0 1 = -(γ 0 1) := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
  have h10 : (↑(γ⁻¹) : Matrix (Fin 2) (Fin 2) R) 1 0 = -(γ 1 0) := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
  have h11 : (↑(γ⁻¹) : Matrix (Fin 2) (Fin 2) R) 1 1 = γ 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
  ext <;> simp only [sl2Act_def, matAct, h00, h01, h10, h11] <;> ring

private theorem matAct_sl2 (γ : SL(2, ℤ)) (v : SymCubic ℤ) :
    matAct (γ : Matrix (Fin 2) (Fin 2) ℤ) v = sl2Act γ⁻¹ v := by
  rw [sl2Act_eq_matAct_inv, inv_inv]

/-- Coordinatewise scalar multiplication of `SymCubic ℤ` by an integer `c`. -/
private def scaleCubic (c : ℤ) (v : SymCubic ℤ) : SymCubic ℤ :=
  ⟨c * v.a, c * v.b, c * v.c, c * v.d⟩

private theorem matAct_scaleCubic (c : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (v : SymCubic ℤ) :
    matAct M (scaleCubic c v) = scaleCubic c (matAct M v) := by
  ext <;> simp only [matAct, scaleCubic] <;> ring

private theorem sl2Act_scaleCubic (c : ℤ) (γ : SL(2, ℤ)) (v : SymCubic ℤ) :
    sl2Act γ (scaleCubic c v) = scaleCubic c (sl2Act γ v) := by
  rw [sl2Act_eq_matAct_inv, matAct_scaleCubic, ← sl2Act_eq_matAct_inv]

/-- At most `6` elements of `symCubicPosSet` lie in any given `SL(2, ℤ)`-orbit of positive
discriminant (using uniqueness of reduced forms and `|Stab| ≤ 6`). -/
private theorem card_sl2_orbit_reduced_le_six (z : SymCubic ℤ) (hz : 0 < z.cubicDisc) :
    ({v : SymCubic ℤ | 0 < v.a ∧ IsReducedForm v.hessianForm ∧
        ∃ γ : SL(2, ℤ), v = sl2Act γ z}).Finite ∧
    ({v : SymCubic ℤ | 0 < v.a ∧ IsReducedForm v.hessianForm ∧
        ∃ γ : SL(2, ℤ), v = sl2Act γ z}).ncard ≤ 6 := by
  set S : Set (SymCubic ℤ) :=
    {v | 0 < v.a ∧ IsReducedForm v.hessianForm ∧ ∃ γ : SL(2, ℤ), v = sl2Act γ z}
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, ⟨_, hv₀red, γ₀, rfl⟩⟩ := hne
    set D : ℕ := z.cubicDisc.toNat
    have hD_cast : (D : ℤ) = z.cubicDisc := Int.toNat_of_nonneg hz.le
    have : NeZero D := ⟨by omega⟩
    have hv₀_disc : (sl2Act γ₀ z).hessianForm.discrim = -(D : ℤ) := by
      rw [hD_cast, ← cubicDisc_sl2Act γ₀ z, cubicDisc_def, neg_neg]
    have hv₀_mem : (sl2Act γ₀ z).hessianForm ∈ reducedForms D :=
      (mem_reducedForms (NeZero.ne D)).2 ⟨hv₀_disc, hv₀red⟩
    let f₀ : posDef D := ⟨(sl2Act γ₀ z).hessianForm, mem_posDef_of_mem_reducedForms hv₀_mem⟩
    have hwt_eq : reducedFormWeight f₀.1 =
        2 / (Nat.card (MulAction.stabilizer SL(2, ℤ) f₀) : ℚ) :=
      reducedFormWeight_eq_two_div_card_stabilizer f₀ hv₀red
    have hwt_ge : (1 : ℚ) / 3 ≤ reducedFormWeight f₀.1 := by
      unfold reducedFormWeight; split_ifs <;> norm_num
    have hstab_ne : Nat.card (MulAction.stabilizer SL(2, ℤ) f₀) ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, div_zero] at hwt_eq
      linarith
    have hstab_fin : Finite (MulAction.stabilizer SL(2, ℤ) f₀) :=
      Nat.finite_of_card_ne_zero hstab_ne
    have hstab_le : Nat.card (MulAction.stabilizer SL(2, ℤ) f₀) ≤ 6 := by
      have hpos : (0 : ℚ) < (Nat.card (MulAction.stabilizer SL(2, ℤ) f₀) : ℚ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hstab_ne)
      rw [hwt_eq, le_div_iff₀ hpos] at hwt_ge
      have hq : (Nat.card (MulAction.stabilizer SL(2, ℤ) f₀) : ℚ) ≤ 6 := by linarith
      exact_mod_cast hq
    have hsub : S ⊆ Set.range (fun η : MulAction.stabilizer SL(2, ℤ) f₀ ↦
        sl2Act η.1 (sl2Act γ₀ z)) := by
      intro v ⟨_, hvred, γ, hvγ⟩
      have hv_disc : v.hessianForm.discrim = -(D : ℤ) := by
        rw [hD_cast, ← cubicDisc_sl2Act γ z, ← hvγ, cubicDisc_def, neg_neg]
      have hv_mem : v.hessianForm ∈ reducedForms D :=
        (mem_reducedForms (NeZero.ne D)).2 ⟨hv_disc, hvred⟩
      let fv : posDef D := ⟨v.hessianForm, mem_posDef_of_mem_reducedForms hv_mem⟩
      set η : SL(2, ℤ) := γ * γ₀⁻¹
      have hv_eq : v = sl2Act η (sl2Act γ₀ z) := by
        rw [hvγ, ← sl2Act_mul, mul_assoc, inv_mul_cancel, mul_one]
      have hfv_eq : η • f₀ = fv := by
        apply Subtype.ext
        change η • (sl2Act γ₀ z).hessianForm = v.hessianForm
        rw [← hessianForm_sl2Act, ← hv_eq]
      have hquot : (Quotient.mk'' f₀ : MulAction.orbitRel.Quotient SL(2, ℤ) (posDef D)) =
          Quotient.mk'' fv :=
        Quotient.sound' ⟨η⁻¹, by dsimp only; rw [← hfv_eq, inv_smul_smul]⟩
      have hf_eq : f₀ = fv := orbit_mk_injOn_isReducedForm hv₀red hvred hquot
      have hη_stab : η ∈ MulAction.stabilizer SL(2, ℤ) f₀ := by
        rw [MulAction.mem_stabilizer_iff, hfv_eq, ← hf_eq]
      exact ⟨⟨η, hη_stab⟩, hv_eq.symm⟩
    have hfin_range : (Set.range (fun η : MulAction.stabilizer SL(2, ℤ) f₀ ↦
        sl2Act η.1 (sl2Act γ₀ z))).Finite := Set.finite_range _
    refine ⟨hfin_range.subset hsub, ?_⟩
    calc S.ncard ≤ (Set.range (fun η : MulAction.stabilizer SL(2, ℤ) f₀ ↦
            sl2Act η.1 (sl2Act γ₀ z))).ncard := Set.ncard_le_ncard hsub hfin_range
      _ = ((fun η : MulAction.stabilizer SL(2, ℤ) f₀ ↦
            sl2Act η.1 (sl2Act γ₀ z)) '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (MulAction.stabilizer SL(2, ℤ) f₀)).ncard :=
            Set.ncard_image_le Set.finite_univ
      _ = Nat.card (MulAction.stabilizer SL(2, ℤ) f₀) := Set.ncard_univ _
      _ ≤ 6 := hstab_le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨Set.finite_empty, by simp⟩

/-- The `q + 1` Hermite normal form matrices of determinant `q`. -/
private def hermiteMatrix (q : ℕ) : Option (Fin q) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(q : ℤ), 0; 0, 1]
  | some j => !![1, 0; (j.1 : ℤ), (q : ℤ)]

private theorem exists_hermite_factor {q : ℕ} (hq : q.Prime) (T : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : T.det = (q : ℤ)) :
    ∃ (idx : Option (Fin q)) (τ : SL(2, ℤ)),
      T = hermiteMatrix q idx * (τ : Matrix (Fin 2) (Fin 2) ℤ) := by
  set g : ℕ := Int.gcd (T 0 0) (T 0 1)
  have hg_dvd_q : g ∣ q := by
    have h0 : (g : ℤ) ∣ T 0 0 := Int.gcd_dvd_left (T 0 0) (T 0 1)
    have h1 : (g : ℤ) ∣ T 0 1 := Int.gcd_dvd_right (T 0 0) (T 0 1)
    have hd : (g : ℤ) ∣ T.det := by
      rw [Matrix.det_fin_two]
      exact dvd_sub (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)
    rw [hdet] at hd
    exact Int.natCast_dvd_natCast.mp hd
  rcases hq.eq_one_or_self_of_dvd g hg_dvd_q with hg1 | hgq
  · set x : ℤ := Int.gcdA (T 0 0) (T 0 1)
    set y : ℤ := Int.gcdB (T 0 0) (T 0 1)
    have hxy : T 0 0 * x + T 0 1 * y = 1 := by
      have h := Int.gcd_eq_gcd_ab (T 0 0) (T 0 1)
      change (g : ℤ) = T 0 0 * x + T 0 1 * y at h
      rw [hg1, Nat.cast_one] at h
      exact h.symm
    let σ₀ : SL(2, ℤ) := ⟨!![x, -(T 0 1); y, T 0 0], by
      rw [Matrix.det_fin_two_of]; linarith⟩
    set M : Matrix (Fin 2) (Fin 2) ℤ := T * (σ₀ : Matrix (Fin 2) (Fin 2) ℤ)
    have hM00 : M 0 0 = 1 := by
      simp only [M, σ₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hxy
    have hM01 : M 0 1 = 0 := by
      simp only [M, σ₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hMdet : M.det = (q : ℤ) := by
      rw [Matrix.det_mul, hdet, σ₀.prop, mul_one]
    have hM11 : M 1 1 = (q : ℤ) := by
      rw [Matrix.det_fin_two, hM00, hM01] at hMdet
      linarith
    have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
    set r : ℤ := M 1 0 % (q : ℤ)
    set k : ℤ := M 1 0 / (q : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hqZ_pos.ne'
    have hrlt : r < (q : ℤ) := Int.emod_lt_of_pos _ hqZ_pos
    have hdiv : (q : ℤ) * k + r = M 1 0 := Int.mul_ediv_add_emod (M 1 0) (q : ℤ)
    let j : Fin q := ⟨r.toNat, by omega⟩
    have hj_cast : (j.1 : ℤ) = r := Int.toNat_of_nonneg hr0
    let σ₁ : SL(2, ℤ) := ⟨!![1, 0; -k, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    have hH : M * (σ₁ : Matrix (Fin 2) (Fin 2) ℤ) = hermiteMatrix q (some j) := by
      apply Matrix.ext; intro i₁ i₂; revert i₁ i₂; rw [Fin.forall_fin_two]
      constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
        simp only [σ₁, hermiteMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · rw [hM00, hM01]; ring
      · rw [hM00, hM01]; ring
      · rw [hM11, hj_cast]; linarith
      · rw [hM11]; ring
    refine ⟨some j, (σ₀ * σ₁)⁻¹, ?_⟩
    have hT : T * ((σ₀ * σ₁ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = hermiteMatrix q (some j) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc]
      exact hH
    calc T = T * (1 : Matrix (Fin 2) (Fin 2) ℤ) := (Matrix.mul_one T).symm
      _ = T * (((σ₀ * σ₁) * (σ₀ * σ₁)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [mul_inv_cancel]; rfl
      _ = (T * ((σ₀ * σ₁ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
            (((σ₀ * σ₁)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      _ = hermiteMatrix q (some j) * (((σ₀ * σ₁)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [hT]
  · have hq0 : (q : ℤ) ∣ T 0 0 := hgq ▸ Int.gcd_dvd_left (T 0 0) (T 0 1)
    have hq1 : (q : ℤ) ∣ T 0 1 := hgq ▸ Int.gcd_dvd_right (T 0 0) (T 0 1)
    obtain ⟨a', ha'⟩ := hq0
    obtain ⟨b', hb'⟩ := hq1
    have hgcd_ab : Int.gcd a' b' = 1 := by
      set d : ℕ := Int.gcd a' b'
      have hda : (d : ℤ) ∣ a' := Int.gcd_dvd_left a' b'
      have hdb : (d : ℤ) ∣ b' := Int.gcd_dvd_right a' b'
      have hqd0 : ((q * d : ℕ) : ℤ) ∣ T 0 0 := by
        rw [Nat.cast_mul, ha']; exact mul_dvd_mul_left (q : ℤ) hda
      have hqd1 : ((q * d : ℕ) : ℤ) ∣ T 0 1 := by
        rw [Nat.cast_mul, hb']; exact mul_dvd_mul_left (q : ℤ) hdb
      have hqd_g : (q * d) ∣ g := Int.dvd_gcd hqd0 hqd1
      rw [hgq] at hqd_g
      have hd1 : d ∣ 1 := by
        obtain ⟨m, hm⟩ := hqd_g
        have hqpos : 0 < q := hq.pos
        have : d * m = 1 := Nat.eq_of_mul_eq_mul_left hqpos (by linarith)
        exact ⟨m, this.symm⟩
      exact Nat.dvd_one.mp hd1
    set x : ℤ := Int.gcdA a' b'
    set y : ℤ := Int.gcdB a' b'
    have hxy : a' * x + b' * y = 1 := by
      have h := Int.gcd_eq_gcd_ab a' b'
      rw [hgcd_ab, Nat.cast_one] at h
      exact h.symm
    let σ₀ : SL(2, ℤ) := ⟨!![x, -b'; y, a'], by rw [Matrix.det_fin_two_of]; linarith⟩
    set M : Matrix (Fin 2) (Fin 2) ℤ := T * (σ₀ : Matrix (Fin 2) (Fin 2) ℤ)
    have hM00 : M 0 0 = (q : ℤ) := by
      simp only [M, σ₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ha', hb']
      calc (q : ℤ) * a' * x + (q : ℤ) * b' * y = (q : ℤ) * (a' * x + b' * y) := by ring
        _ = (q : ℤ) := by rw [hxy, mul_one]
    have hM01 : M 0 1 = 0 := by
      simp only [M, σ₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ha', hb']
      ring
    have hMdet : M.det = (q : ℤ) := by
      rw [Matrix.det_mul, hdet, σ₀.prop, mul_one]
    have hM11 : M 1 1 = 1 := by
      rw [Matrix.det_fin_two, hM00, hM01] at hMdet
      have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have : (q : ℤ) * M 1 1 = (q : ℤ) * 1 := by linarith
      exact mul_left_cancel₀ hqne this
    let σ₁ : SL(2, ℤ) := ⟨!![1, 0; -(M 1 0), 1], by rw [Matrix.det_fin_two_of]; ring⟩
    have hH : M * (σ₁ : Matrix (Fin 2) (Fin 2) ℤ) = hermiteMatrix q none := by
      apply Matrix.ext; intro i₁ i₂; revert i₁ i₂; rw [Fin.forall_fin_two]
      constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
        simp only [σ₁, hermiteMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · rw [hM00, hM01]; ring
      · rw [hM00, hM01]; ring
      · rw [hM11]; ring
      · rw [hM11]; ring
    refine ⟨none, (σ₀ * σ₁)⁻¹, ?_⟩
    have hT : T * ((σ₀ * σ₁ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = hermiteMatrix q none := by
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc]
      exact hH
    calc T = T * (1 : Matrix (Fin 2) (Fin 2) ℤ) := (Matrix.mul_one T).symm
      _ = T * (((σ₀ * σ₁) * (σ₀ * σ₁)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [mul_inv_cancel]; rfl
      _ = (T * ((σ₀ * σ₁ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
            (((σ₀ * σ₁)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      _ = hermiteMatrix q none * (((σ₀ * σ₁)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [hT]

/-- For a prime `q ≥ 5` and a cubic form `u` not divisible coordinatewise by `q`, at most `3`
of the `q + 1` Hermite transforms `matAct (hermiteMatrix q idx) u` are divisible by `q`. -/
private theorem card_hermite_div_le_three {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (u : SymCubic ℤ)
    (hndiv : ¬ ((q : ℤ) ∣ u.a ∧ (q : ℤ) ∣ u.b ∧ (q : ℤ) ∣ u.c ∧ (q : ℤ) ∣ u.d)) :
    #((Finset.univ : Finset (Option (Fin q))).filter fun idx ↦
        (q : ℤ) ∣ (matAct (hermiteMatrix q idx) u).a ∧
        (q : ℤ) ∣ (matAct (hermiteMatrix q idx) u).b ∧
        (q : ℤ) ∣ (matAct (hermiteMatrix q idx) u).c ∧
        (q : ℤ) ∣ (matAct (hermiteMatrix q idx) u).d) ≤ 3 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have h3ne : (3 : ZMod q) ≠ 0 := by
    intro h0
    have h3dvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h0
    have := Nat.le_of_dvd (by norm_num) h3dvd
    omega
  let P : Polynomial (ZMod q) :=
    Polynomial.C (u.a : ZMod q) +
    Polynomial.C (3 * (u.b : ZMod q)) * Polynomial.X +
    Polynomial.C (3 * (u.c : ZMod q)) * Polynomial.X ^ 2 +
    Polynomial.C (u.d : ZMod q) * Polynomial.X ^ 3
  have hc0 : P.coeff 0 = (u.a : ZMod q) := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> first | contradiction | omega | ring
  have hc1 : P.coeff 1 = 3 * (u.b : ZMod q) := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> first | contradiction | omega | ring
  have hc2 : P.coeff 2 = 3 * (u.c : ZMod q) := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> first | contradiction | omega | ring
  have hc3 : P.coeff 3 = (u.d : ZMod q) := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> first | contradiction | omega | ring
  have hPne : P ≠ 0 := by
    intro hP0
    apply hndiv
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    · rw [← hc0, hP0, Polynomial.coeff_zero]
    · have h1 : 3 * (u.b : ZMod q) = 0 := by rw [← hc1, hP0, Polynomial.coeff_zero]
      exact (mul_eq_zero.mp h1).resolve_left h3ne
    · have h2 : 3 * (u.c : ZMod q) = 0 := by rw [← hc2, hP0, Polynomial.coeff_zero]
      exact (mul_eq_zero.mp h2).resolve_left h3ne
    · rw [← hc3, hP0, Polynomial.coeff_zero]
  have hsome_root : ∀ j : Fin q,
      (q : ℤ) ∣ (matAct (hermiteMatrix q (some j)) u).a →
      ((j.1 : ZMod q)) ∈ P.roots.toFinset := by
    intro j hj
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    have ha_eq : (matAct (hermiteMatrix q (some j)) u).a =
        u.a + 3 * u.b * (j.1 : ℤ) + 3 * u.c * (j.1 : ℤ) ^ 2 + u.d * (j.1 : ℤ) ^ 3 := by
      simp only [matAct, hermiteMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [ha_eq] at hj
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hj
    push_cast at hz
    simpa only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, mul_assoc] using hz
  have hfin_inj : Set.InjOn (fun j : Fin q ↦ (j.1 : ZMod q)) (Set.univ : Set (Fin q)) := by
    intro j₁ _ j₂ _ heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt j₁.2, ZMod.val_natCast_of_lt j₂.2] at hv
    exact Fin.ext hv
  set F := (Finset.univ : Finset (Option (Fin q))).filter fun idx ↦
    (q : ℤ) ∣ (matAct (hermiteMatrix q idx) u).a ∧
    (q : ℤ) ∣ (matAct (hermiteMatrix q idx) u).b ∧
    (q : ℤ) ∣ (matAct (hermiteMatrix q idx) u).c ∧
    (q : ℤ) ∣ (matAct (hermiteMatrix q idx) u).d
  let J : Finset (Fin q) := Finset.univ.filter fun j ↦ some j ∈ F
  have hJ_card : #J ≤ P.natDegree := by
    have hmaps : ∀ j ∈ J, (j.1 : ZMod q) ∈ P.roots.toFinset := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      exact hsome_root j ((Finset.mem_filter.mp hj.2).2.1)
    calc #J ≤ #P.roots.toFinset :=
          Finset.card_le_card_of_injOn (fun j : Fin q ↦ (j.1 : ZMod q)) hmaps
            (hfin_inj.mono (Set.subset_univ _))
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hdeg_lin : (Polynomial.C (3 * (u.b : ZMod q)) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  by_cases hd0 : (u.d : ZMod q) = 0
  · have hPdeg : P.natDegree ≤ 2 := by
      have hP2 : P = Polynomial.C (u.a : ZMod q) +
          Polynomial.C (3 * (u.b : ZMod q)) * Polynomial.X +
          Polynomial.C (3 * (u.c : ZMod q)) * Polynomial.X ^ 2 := by
        simp [P, hd0]
      rw [hP2]
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (Polynomial.natDegree_C_mul_X_pow_le _ _))
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (hdeg_lin.trans (by omega)))
    have hF_sub : F ⊆ insert none (J.image some) := by
      intro idx hidx
      cases idx with
      | none => exact Finset.mem_insert_self _ _
      | some j =>
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩, rfl⟩)
    calc #F ≤ #(insert none (J.image some)) := Finset.card_le_card hF_sub
      _ ≤ #(J.image some) + 1 := Finset.card_insert_le _ _
      _ ≤ #J + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ 2 + 1 := Nat.add_le_add_right (hJ_card.trans hPdeg) 1
      _ = 3 := rfl
  · have hnone : none ∉ F := by
      intro hmem
      have hd_dvd : (q : ℤ) ∣ (matAct (hermiteMatrix q none) u).d :=
        (Finset.mem_filter.mp hmem).2.2.2.2
      have hd_eq : (matAct (hermiteMatrix q none) u).d = u.d := by
        simp only [matAct, hermiteMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [hd_eq] at hd_dvd
      exact hd0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd_dvd)
    have hPdeg : P.natDegree ≤ 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (Polynomial.natDegree_C_mul_X_pow_le _ _))
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)))
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (hdeg_lin.trans (by omega)))
    have hF_sub : F ⊆ J.image some := by
      intro idx hidx
      cases idx with
      | none => exact absurd hidx hnone
      | some j =>
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩, rfl⟩
    calc #F ≤ #(J.image some) := Finset.card_le_card hF_sub
      _ ≤ #J := Finset.card_image_le
      _ ≤ 3 := hJ_card.trans hPdeg

private def divCubic (c : ℤ) (v : SymCubic ℤ) : SymCubic ℤ :=
  ⟨v.a / c, v.b / c, v.c / c, v.d / c⟩

private def isDivBy (c : ℤ) (v : SymCubic ℤ) : Prop :=
  c ∣ v.a ∧ c ∣ v.b ∧ c ∣ v.c ∧ c ∣ v.d

private theorem scaleCubic_divCubic {c : ℤ} {v : SymCubic ℤ} (hd : isDivBy c v) :
    scaleCubic c (divCubic c v) = v := by
  ext <;> simp only [scaleCubic, divCubic]
  · exact Int.mul_ediv_cancel' hd.1
  · exact Int.mul_ediv_cancel' hd.2.1
  · exact Int.mul_ediv_cancel' hd.2.2.1
  · exact Int.mul_ediv_cancel' hd.2.2.2

private theorem divCubic_scaleCubic {c : ℤ} (hc : c ≠ 0) (v : SymCubic ℤ) :
    divCubic c (scaleCubic c v) = v := by
  ext <;> simp only [divCubic, scaleCubic, Int.mul_ediv_cancel_left _ hc]

private theorem cubicDisc_scaleCubic (c : ℤ) (v : SymCubic ℤ) :
    (scaleCubic c v).cubicDisc = c ^ 4 * v.cubicDisc := by
  simp only [cubicDisc_eq, scaleCubic]; ring

private theorem hessianForm_scaleCubic (c : ℤ) (v : SymCubic ℤ) :
    (scaleCubic c v).hessianForm = (c ^ 2) • v.hessianForm := by
  ext <;> simp only [hessianForm_a, hessianForm_b, hessianForm_c, scaleCubic,
    BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b', BinaryQuadraticForm.smul_c',
    smul_eq_mul] <;> ring

private theorem isReducedForm_of_smul_pos {m : ℤ} (hm : 0 < m) {Q : BinaryQuadraticForm ℤ}
    (hred : IsReducedForm (m • Q)) : IsReducedForm Q := by
  rw [isReducedForm_iff] at hred ⊢
  simp only [BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b', BinaryQuadraticForm.smul_c',
    smul_eq_mul, abs_mul, abs_of_pos hm] at hred
  refine ⟨le_of_mul_le_mul_left hred.1 hm, le_of_mul_le_mul_left hred.2.1 hm, fun h ↦ ?_⟩
  have h' : m * |Q.b| = m * Q.a ∨ m * Q.a = m * Q.c := by
    rcases h with h1 | h2
    · exact Or.inl (congrArg (m * ·) h1)
    · exact Or.inr (congrArg (m * ·) h2)
  have hmb : 0 ≤ m * Q.b := hred.2.2 h'
  exact nonneg_of_mul_nonneg_right hmb hm

private theorem cubicDisc_matAct_hermite (q : ℕ) (idx : Option (Fin q)) (u : SymCubic ℤ) :
    (matAct (hermiteMatrix q idx) u).cubicDisc = (q : ℤ) ^ 6 * u.cubicDisc := by
  cases idx with
  | none =>
    simp only [hermiteMatrix, matAct, cubicDisc_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  | some j =>
    simp only [hermiteMatrix, matAct, cubicDisc_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private theorem ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).Finite ∧ (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a t)
    have hft : ∀ b ∈ t, (f b).Finite := fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    obtain ⟨htfin, htle⟩ := ih hft
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    refine ⟨hfa.union htfin, (Set.ncard_union_le _ _).trans (Nat.add_le_add_left htle _)⟩

/-- Reduced forms with `0 < a` or (`a = 0` and `0 < b`) and `0 < Δ < M`. -/
private def symCubicNonnegSet (M : ℕ) : Set (SymCubic ℤ) :=
  {u | (0 < u.a ∨ (u.a = 0 ∧ 0 < u.b)) ∧ IsReducedForm u.hessianForm ∧
    0 < u.cubicDisc ∧ u.cubicDisc < (M : ℤ)}

private theorem card_symCubicNonnegSet_le (M : ℕ) :
    (symCubicNonnegSet M).Finite ∧ (symCubicNonnegSet M).ncard ≤ 202004 * M := by
  set S0 : Set (SymCubic ℤ) :=
    {u | u.a = 0 ∧ 0 < u.b ∧ IsReducedForm u.hessianForm ∧
      0 < u.cubicDisc ∧ u.cubicDisc < (M : ℤ)}
  have hsub : symCubicNonnegSet M ⊆ symCubicPosSet M ∪ S0 := by
    intro u ⟨hsign, hred, h0, hlt⟩
    rcases hsign with ha | ⟨ha0, hb⟩
    · exact Or.inl ⟨ha, hred, h0, hlt⟩
    · exact Or.inr ⟨ha0, hb, hred, h0, hlt⟩
  obtain ⟨hfin1, hle1⟩ := card_symCubicPosSet_le M
  obtain ⟨hfin0, hle0⟩ := card_symCubic_a_eq_zero_le M
  change S0.ncard ≤ 4 * M at hle0
  refine ⟨(hfin1.union hfin0).subset hsub, ?_⟩
  have h1 : (symCubicNonnegSet M).ncard ≤ (symCubicPosSet M).ncard + S0.ncard :=
    (Set.ncard_le_ncard hsub (hfin1.union hfin0)).trans (Set.ncard_union_le _ _)
  have h2 : ((symCubicPosSet M).ncard : ℝ) ≤ 202000 * (M : ℝ) := hle1
  have h2' : (symCubicPosSet M).ncard ≤ 202000 * M := by exact_mod_cast h2
  omega

/-- Case 2 bound: for every prime `q ≥ 5` and every `N : ℕ`, at most `17000000 * N / q²` forms
in `symCubicPosSet N` admit an `SL(2, ℤ)`-translate `w` with `q² ∣ w.a` and `q ∣ w.b`. -/
private theorem card_symCubic_subcase2_le {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (N : ℕ) :
    let S2 : Set (SymCubic ℤ) :=
      {v ∈ symCubicPosSet N | ∃ γ : SL(2, ℤ),
        (q : ℤ) ^ 2 ∣ (sl2Act γ v).a ∧ (q : ℤ) ∣ (sl2Act γ v).b}
    S2.Finite ∧ (S2.ncard : ℝ) ≤ 17000000 * (N : ℝ) / (q : ℝ) ^ 2 := by
  classical
  intro S2
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hqZ_ne : (q : ℤ) ≠ 0 := hqZ_pos.ne'
  have hq2_dvd : ∀ v ∈ S2, (q : ℤ) ^ 2 ∣ v.cubicDisc := by
    rintro v ⟨_, γ, hwa, hwb⟩
    rw [← cubicDisc_sl2Act γ v, cubicDisc_eq]
    obtain ⟨a', ha'⟩ := hwa
    obtain ⟨b', hb'⟩ := hwb
    refine ⟨-4 * a' * (sl2Act γ v).c ^ 3 + 3 * b' ^ 2 * (sl2Act γ v).c ^ 2 +
      6 * (q : ℤ) * a' * b' * (sl2Act γ v).c * (sl2Act γ v).d -
      (q : ℤ) ^ 2 * a' ^ 2 * (sl2Act γ v).d ^ 2 -
      4 * (q : ℤ) * b' ^ 3 * (sl2Act γ v).d, ?_⟩
    rw [ha', hb']; ring
  by_cases hNle : N ≤ q ^ 2
  · have hemp : S2 = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have hdvd := hq2_dvd v hv
      have hpos : 0 < v.cubicDisc := hv.1.2.2.1
      have hlt : v.cubicDisc < (N : ℤ) := hv.1.2.2.2
      have hge : (q : ℤ) ^ 2 ≤ v.cubicDisc := Int.le_of_dvd hpos hdvd
      have hNq : (N : ℤ) ≤ (q : ℤ) ^ 2 := by exact_mod_cast hNle
      omega
    rw [hemp]
    exact ⟨Set.finite_empty, by simp only [Set.ncard_empty, Nat.cast_zero]; positivity⟩
  · have hNlt : q ^ 2 < N := Nat.lt_of_not_ge hNle
    set M : ℕ := N / q ^ 2 + 1
    have hM_real : (M : ℝ) ≤ 2 * (N : ℝ) / (q : ℝ) ^ 2 := by
      have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      have hdiv_ge : (1 : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 2 := by
        rw [one_le_div hq2_pos]; exact_mod_cast hNlt.le
      have hnat_div : ((N / q ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 2 := by
        rw [le_div_iff₀ hq2_pos]
        exact_mod_cast Nat.div_mul_le_self N (q ^ 2)
      have hMcast : (M : ℝ) = ((N / q ^ 2 : ℕ) : ℝ) + 1 := by simp [M]
      have h2eq : 2 * (N : ℝ) / (q : ℝ) ^ 2 =
          (N : ℝ) / (q : ℝ) ^ 2 + (N : ℝ) / (q : ℝ) ^ 2 := by ring
      linarith
    let fiber (u : SymCubic ℤ) (idx : Option (Fin q)) : Set (SymCubic ℤ) :=
      {v | 0 < v.a ∧ IsReducedForm v.hessianForm ∧
        ∃ γ : SL(2, ℤ), v = sl2Act γ (divCubic (q : ℤ) (matAct (hermiteMatrix q idx) u))}
    have hfiber_le : ∀ u : SymCubic ℤ, 0 < u.cubicDisc → ∀ idx : Option (Fin q),
        isDivBy (q : ℤ) (matAct (hermiteMatrix q idx) u) →
        (fiber u idx).Finite ∧ (fiber u idx).ncard ≤ 6 := by
      intro u hu idx hdiv
      set z := divCubic (q : ℤ) (matAct (hermiteMatrix q idx) u)
      have hz_disc : 0 < z.cubicDisc := by
        have h1 : (scaleCubic (q : ℤ) z).cubicDisc = (q : ℤ) ^ 4 * z.cubicDisc :=
          cubicDisc_scaleCubic (q : ℤ) z
        rw [scaleCubic_divCubic hdiv, cubicDisc_matAct_hermite] at h1
        have hq4 : (0 : ℤ) < (q : ℤ) ^ 4 := by positivity
        have hq6 : (0 : ℤ) < (q : ℤ) ^ 6 * u.cubicDisc := mul_pos (by positivity) hu
        nlinarith
      exact card_sl2_orbit_reduced_le_six z hz_disc
    obtain ⟨hU_fin, hU_le⟩ := card_symCubicNonnegSet_le M
    let Ufin : Finset (SymCubic ℤ) := hU_fin.toFinset
    let Uprim : Finset (SymCubic ℤ) := Ufin.filter (fun u ↦ ¬ isDivBy (q : ℤ) u)
    let Udiv : Finset (SymCubic ℤ) := Ufin.filter (fun u ↦ isDivBy (q : ℤ) u)
    let validIdx (u : SymCubic ℤ) : Finset (Option (Fin q)) :=
      Finset.univ.filter fun idx ↦ isDivBy (q : ℤ) (matAct (hermiteMatrix q idx) u)
    have hS2_sub : S2 ⊆
        (⋃ u ∈ Uprim, ⋃ idx ∈ validIdx u, fiber u idx) ∪
        (⋃ u ∈ Udiv, ⋃ idx ∈ validIdx u, fiber u idx) := by
      rintro v ⟨⟨hva, hvred, hv0, hvN⟩, γ, hwa, hwb⟩
      set w := sl2Act γ v
      let w' : SymCubic ℤ := ⟨w.a / (q : ℤ) ^ 2, w.b / (q : ℤ), w.c, (q : ℤ) * w.d⟩
      have hwa_eq : (q : ℤ) ^ 2 * w'.a = w.a := Int.mul_ediv_cancel' hwa
      have hwb_eq : (q : ℤ) * w'.b = w.b := Int.mul_ediv_cancel' hwb
      have hw'_mat : matAct !![(q : ℤ), 0; 0, 1] w' = scaleCubic (q : ℤ) w := by
        ext <;> simp only [matAct, scaleCubic, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · calc w'.a * (q : ℤ) ^ 3 + 3 * w'.b * (q : ℤ) ^ 2 * 0 + 3 * w'.c * (q : ℤ) * 0 ^ 2 +
              w'.d * 0 ^ 3 = (q : ℤ) * ((q : ℤ) ^ 2 * w'.a) := by ring
            _ = (q : ℤ) * w.a := by rw [hwa_eq]
        · calc w'.a * (q : ℤ) ^ 2 * 0 + w'.b * (2 * (q : ℤ) * 0 * 0 + (q : ℤ) ^ 2 * 1) +
              w'.c * (0 * 0 ^ 2 + 2 * (q : ℤ) * 0 * 1) + w'.d * 0 ^ 2 * 1 =
              (q : ℤ) * ((q : ℤ) * w'.b) := by ring
            _ = (q : ℤ) * w.b := by rw [hwb_eq]
        · ring
        · simp only [w']; ring
      have hw'_disc_mul : (q : ℤ) ^ 2 * w'.cubicDisc = v.cubicDisc := by
        have h1 : (matAct !![(q : ℤ), 0; 0, 1] w').cubicDisc = (q : ℤ) ^ 6 * w'.cubicDisc :=
          cubicDisc_matAct_hermite q none w'
        rw [hw'_mat, cubicDisc_scaleCubic, cubicDisc_sl2Act] at h1
        have hq4 : (q : ℤ) ^ 4 ≠ 0 := by positivity
        exact mul_left_cancel₀ hq4 (by linarith)
      have hw'_disc_pos : 0 < w'.cubicDisc := by nlinarith [pow_pos hqZ_pos 2]
      have hw'_disc_lt : w'.cubicDisc < (M : ℤ) := by
        have hlt_nat : w'.cubicDisc.toNat < M := by
          have h1 : w'.cubicDisc.toNat * q ^ 2 < N := by
            have : ((w'.cubicDisc.toNat * q ^ 2 : ℕ) : ℤ) < (N : ℤ) := by
              rw [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hw'_disc_pos.le]
              linarith
            exact_mod_cast this
          have h2 : w'.cubicDisc.toNat ≤ N / q ^ 2 :=
            (Nat.le_div_iff_mul_le (pow_pos hq.pos 2)).mpr (le_of_lt h1)
          omega
        have := Int.toNat_of_nonneg hw'_disc_pos.le
        omega
      have hw'_A_pos : 0 < w'.hessianForm.a := by
        have hw_A_pos : 0 < w.hessianForm.a := by
          have hv_D : v.cubicDisc.toNat ≠ 0 := by omega
          have : NeZero v.cubicDisc.toNat := ⟨hv_D⟩
          have hv_mem : v.hessianForm ∈ reducedForms v.cubicDisc.toNat :=
            (mem_reducedForms hv_D).2 ⟨by
              rw [Int.toNat_of_nonneg hv0.le, cubicDisc_def, neg_neg], hvred⟩
          have hv_pd : v.hessianForm ∈ posDef v.cubicDisc.toNat :=
            mem_posDef_of_mem_reducedForms hv_mem
          have hw_pd : (γ • (⟨v.hessianForm, hv_pd⟩ : posDef v.cubicDisc.toNat)).1 ∈
              posDef v.cubicDisc.toNat := (γ • (⟨v.hessianForm, hv_pd⟩ : posDef _)).2
          have hwa_eq' : (γ • (⟨v.hessianForm, hv_pd⟩ : posDef v.cubicDisc.toNat)).1 =
              w.hessianForm := (hessianForm_sl2Act γ v).symm
          rw [hwa_eq'] at hw_pd
          exact (mem_posDef.1 hw_pd).2
        have hA_mul : (q : ℤ) ^ 2 * w'.hessianForm.a = w.hessianForm.a := by
          simp only [hessianForm_a]
          have : (q : ℤ) ^ 2 * (w'.b ^ 2 - w'.a * w'.c) =
              ((q : ℤ) * w'.b) ^ 2 - ((q : ℤ) ^ 2 * w'.a) * w'.c := by ring
          rw [this, hwa_eq, hwb_eq]
        nlinarith [pow_pos hqZ_pos 2]
      set D' : ℕ := w'.cubicDisc.toNat
      have hD'_cast : (D' : ℤ) = w'.cubicDisc := Int.toNat_of_nonneg hw'_disc_pos.le
      have : NeZero D' := ⟨by omega⟩
      have hw'_pd : w'.hessianForm ∈ posDef D' :=
        mem_posDef.2 ⟨by rw [hD'_cast, cubicDisc_def, neg_neg], hw'_A_pos⟩
      obtain ⟨δ₀, hδ₀red⟩ := exists_smul_isReducedForm ⟨w'.hessianForm, hw'_pd⟩
      set u₀ := sl2Act δ₀ w'
      have hu₀_red : IsReducedForm u₀.hessianForm := by
        change IsReducedForm (δ₀ • w'.hessianForm) at hδ₀red
        simpa only [u₀, hessianForm_sl2Act] using hδ₀red
      have hu₀_Apos : 0 < u₀.hessianForm.a := by
        have h1 : (δ₀ • (⟨w'.hessianForm, hw'_pd⟩ : posDef D')).1 ∈ posDef D' :=
          (δ₀ • (⟨w'.hessianForm, hw'_pd⟩ : posDef D')).2
        have h2 : (δ₀ • (⟨w'.hessianForm, hw'_pd⟩ : posDef D')).1 = u₀.hessianForm :=
          (hessianForm_sl2Act δ₀ w').symm
        rw [h2] at h1
        exact (mem_posDef.1 h1).2
      set δ : SL(2, ℤ) := if 0 < u₀.a ∨ (u₀.a = 0 ∧ 0 < u₀.b) then δ₀ else -δ₀
      set u := sl2Act δ w'
      have hu_sign : 0 < u.a ∨ (u.a = 0 ∧ 0 < u.b) := by
        dsimp only [u, δ]
        split_ifs with h
        · exact h
        · have hneg : sl2Act (-δ₀) w' = -u₀ := by
            rw [show -δ₀ = (-1 : SL(2, ℤ)) * δ₀ by simp, sl2Act_mul, sl2Act_neg_one]
          rw [hneg]
          change 0 < -u₀.a ∨ (-u₀.a = 0 ∧ 0 < -u₀.b)
          rcases lt_trichotomy u₀.a 0 with ha_lt | ha_eq | ha_gt
          · exact Or.inl (by omega)
          · have hbne : u₀.b ≠ 0 := by
              intro hb0
              have : u₀.hessianForm.a = 0 := by
                simp only [hessianForm_a, ha_eq, hb0]; ring
              linarith
            have hblt : u₀.b < 0 := by
              by_contra hge
              exact h (Or.inr ⟨ha_eq, by omega⟩)
            exact Or.inr ⟨by omega, by omega⟩
          · exact absurd (Or.inl ha_gt) h
      have hu_red : IsReducedForm u.hessianForm := by
        dsimp only [u, δ]
        split_ifs
        · exact hu₀_red
        · rw [show -δ₀ = (-1 : SL(2, ℤ)) * δ₀ by simp, sl2Act_mul, sl2Act_neg_one]
          have hH : (-u₀).hessianForm = u₀.hessianForm := by
            ext <;> simp only [hessianForm_a, hessianForm_b, hessianForm_c, SymCubic.neg_a,
              SymCubic.neg_b, SymCubic.neg_c, SymCubic.neg_d] <;> ring
          rwa [hH]
      have hu_mem : u ∈ Ufin := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hu_sign, hu_red, by rw [cubicDisc_sl2Act]; exact hw'_disc_pos,
          by rw [cubicDisc_sl2Act]; exact hw'_disc_lt⟩
      set T : Matrix (Fin 2) (Fin 2) ℤ :=
        (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ)
      have hTdet : T.det = (q : ℤ) := by
        simp only [T, Matrix.det_mul, δ.prop, γ.prop, one_mul, mul_one, Matrix.det_fin_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      have hTact : matAct T u = scaleCubic (q : ℤ) v := by
        dsimp only [T]
        rw [matAct_mul, matAct_mul, matAct_sl2 δ u, show sl2Act δ⁻¹ u = w' from
          sl2Act_inv_sl2Act δ w', hw'_mat, matAct_scaleCubic, matAct_sl2 γ w,
          sl2Act_inv_sl2Act γ v]
      obtain ⟨idx, τ, hTfac⟩ := exists_hermite_factor hq T hTdet
      have hH_eq : matAct (hermiteMatrix q idx) u = scaleCubic (q : ℤ) (sl2Act τ v) := by
        have h1 : sl2Act τ⁻¹ (matAct (hermiteMatrix q idx) u) = scaleCubic (q : ℤ) v := by
          rw [← matAct_sl2 τ, ← matAct_mul, ← hTfac, hTact]
        calc matAct (hermiteMatrix q idx) u
            = sl2Act τ (sl2Act τ⁻¹ (matAct (hermiteMatrix q idx) u)) :=
                (sl2Act_sl2Act_inv τ _).symm
          _ = sl2Act τ (scaleCubic (q : ℤ) v) := by rw [h1]
          _ = scaleCubic (q : ℤ) (sl2Act τ v) := sl2Act_scaleCubic (q : ℤ) τ v
      have hH_div : isDivBy (q : ℤ) (matAct (hermiteMatrix q idx) u) := by
        rw [hH_eq]
        exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      have hv_fib : v ∈ fiber u idx := by
        refine ⟨hva, hvred, τ⁻¹, ?_⟩
        rw [hH_eq, divCubic_scaleCubic hqZ_ne, sl2Act_inv_sl2Act]
      have hidx_mem : idx ∈ validIdx u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_div⟩
      by_cases hdivu : isDivBy (q : ℤ) u
      · right
        exact Set.mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_mem, hdivu⟩,
          Set.mem_iUnion₂.mpr ⟨idx, hidx_mem, hv_fib⟩⟩
      · left
        exact Set.mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_mem, hdivu⟩,
          Set.mem_iUnion₂.mpr ⟨idx, hidx_mem, hv_fib⟩⟩
    have hprim_bd : (⋃ u ∈ Uprim, ⋃ idx ∈ validIdx u, fiber u idx).Finite ∧
        ((⋃ u ∈ Uprim, ⋃ idx ∈ validIdx u, fiber u idx).ncard : ℝ) ≤
          36 * 202004 * (N : ℝ) / (q : ℝ) ^ 2 := by
      have hinner : ∀ u ∈ Uprim, (⋃ idx ∈ validIdx u, fiber u idx).Finite ∧
          (⋃ idx ∈ validIdx u, fiber u idx).ncard ≤ 18 := by
        intro u hu
        have hu_mem : u ∈ symCubicNonnegSet M :=
          (Set.Finite.mem_toFinset hU_fin).mp (Finset.mem_filter.mp hu).1
        have hu_ndiv : ¬ isDivBy (q : ℤ) u := (Finset.mem_filter.mp hu).2
        obtain ⟨hfin, hle⟩ := ncard_biUnion_finset_le (validIdx u) (fiber u)
          fun idx hidx ↦ (hfiber_le u hu_mem.2.2.1 idx (Finset.mem_filter.mp hidx).2).1
        refine ⟨hfin, hle.trans ?_⟩
        calc ∑ idx ∈ validIdx u, (fiber u idx).ncard
            ≤ ∑ _idx ∈ validIdx u, 6 := Finset.sum_le_sum fun idx hidx ↦
              (hfiber_le u hu_mem.2.2.1 idx (Finset.mem_filter.mp hidx).2).2
          _ = #(validIdx u) * 6 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 3 * 6 := by
              have hvc : #(validIdx u) ≤ 3 := by
                convert card_hermite_div_le_three hq hq5 u hu_ndiv using 2
                ext idx; dsimp only [validIdx]; rw [Finset.mem_filter, Finset.mem_filter]; rfl
              exact Nat.mul_le_mul_right 6 hvc
          _ = 18 := rfl
      obtain ⟨hfin, hle⟩ := ncard_biUnion_finset_le Uprim _ fun u hu ↦ (hinner u hu).1
      refine ⟨hfin, ?_⟩
      have hcard_prim : #Uprim ≤ 202004 * M := by
        calc #Uprim ≤ #Ufin := Finset.card_filter_le _ _
          _ = (symCubicNonnegSet M).ncard := by
              rw [Set.ncard_eq_toFinset_card _ hU_fin]
          _ ≤ 202004 * M := hU_le
      have hnat : (⋃ u ∈ Uprim, ⋃ idx ∈ validIdx u, fiber u idx).ncard ≤ 18 * (202004 * M) := by
        calc (⋃ u ∈ Uprim, ⋃ idx ∈ validIdx u, fiber u idx).ncard
            ≤ ∑ u ∈ Uprim, (⋃ idx ∈ validIdx u, fiber u idx).ncard := hle
          _ ≤ ∑ _u ∈ Uprim, 18 := Finset.sum_le_sum fun u hu ↦ (hinner u hu).2
          _ = #Uprim * 18 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (202004 * M) * 18 := Nat.mul_le_mul_right 18 hcard_prim
          _ = 18 * (202004 * M) := by ring
      calc ((⋃ u ∈ Uprim, ⋃ idx ∈ validIdx u, fiber u idx).ncard : ℝ)
          ≤ ((18 * (202004 * M) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = 18 * 202004 * (M : ℝ) := by push_cast; ring
        _ ≤ 18 * 202004 * (2 * (N : ℝ) / (q : ℝ) ^ 2) := by nlinarith
        _ = 36 * 202004 * (N : ℝ) / (q : ℝ) ^ 2 := by ring
    have hdiv_bd : (⋃ u ∈ Udiv, ⋃ idx ∈ validIdx u, fiber u idx).Finite ∧
        ((⋃ u ∈ Udiv, ⋃ idx ∈ validIdx u, fiber u idx).ncard : ℝ) ≤
          24 * 202004 * (N : ℝ) / (q : ℝ) ^ 2 := by
      have hinner : ∀ u ∈ Udiv, (⋃ idx ∈ validIdx u, fiber u idx).Finite ∧
          (⋃ idx ∈ validIdx u, fiber u idx).ncard ≤ 6 * (q + 1) := by
        intro u hu
        have hu_mem : u ∈ symCubicNonnegSet M :=
          (Set.Finite.mem_toFinset hU_fin).mp (Finset.mem_filter.mp hu).1
        obtain ⟨hfin, hle⟩ := ncard_biUnion_finset_le (validIdx u) (fiber u)
          fun idx hidx ↦ (hfiber_le u hu_mem.2.2.1 idx (Finset.mem_filter.mp hidx).2).1
        refine ⟨hfin, hle.trans ?_⟩
        have hvc : #(validIdx u) ≤ q + 1 := by
          calc #(validIdx u) ≤ #(Finset.univ : Finset (Option (Fin q))) := Finset.card_filter_le _ _
            _ = q + 1 := by simp [Fintype.card_option, Fintype.card_fin]
        calc ∑ idx ∈ validIdx u, (fiber u idx).ncard
            ≤ ∑ _idx ∈ validIdx u, 6 := Finset.sum_le_sum fun idx hidx ↦
              (hfiber_le u hu_mem.2.2.1 idx (Finset.mem_filter.mp hidx).2).2
          _ = #(validIdx u) * 6 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (q + 1) * 6 := Nat.mul_le_mul_right 6 hvc
          _ = 6 * (q + 1) := by ring
      obtain ⟨hfin, hle⟩ := ncard_biUnion_finset_le Udiv _ fun u hu ↦ (hinner u hu).1
      refine ⟨hfin, ?_⟩
      by_cases hN6 : N < q ^ 6
      · have hUdiv_empty : Udiv = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          have hu_mem : u ∈ symCubicNonnegSet M :=
            (Set.Finite.mem_toFinset hU_fin).mp (Finset.mem_filter.mp hu).1
          have hu_div : isDivBy (q : ℤ) u := (Finset.mem_filter.mp hu).2
          set u₀ := divCubic (q : ℤ) u
          have hdisc : u.cubicDisc = (q : ℤ) ^ 4 * u₀.cubicDisc := by
            rw [← cubicDisc_scaleCubic (q : ℤ) u₀, scaleCubic_divCubic hu_div]
          have hu₀_pos : 1 ≤ u₀.cubicDisc := by
            have : 0 < u.cubicDisc := hu_mem.2.2.1
            have : (0 : ℤ) < (q : ℤ) ^ 4 := by positivity
            nlinarith
          have hu_ge : (q : ℤ) ^ 4 ≤ u.cubicDisc := by nlinarith [pow_pos hqZ_pos 4]
          have hlt_q4 : (q : ℤ) ^ 4 < (M : ℤ) := lt_of_le_of_lt hu_ge hu_mem.2.2.2
          have h1 : q ^ 4 < N / q ^ 2 + 1 := by exact_mod_cast hlt_q4
          have h2 : q ^ 4 ≤ N / q ^ 2 := by omega
          have h3 : q ^ 4 * q ^ 2 ≤ N := (Nat.le_div_iff_mul_le (pow_pos hq.pos 2)).mp h2
          have hq6_eq : q ^ 4 * q ^ 2 = q ^ 6 := by ring
          omega
        simp only [hUdiv_empty, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.ncard_empty, Nat.cast_zero]
        positivity
      · have hN6le : q ^ 6 ≤ N := Nat.le_of_not_lt hN6
        set M₀ : ℕ := M / q ^ 4 + 1
        have hM₀_real : (M₀ : ℝ) ≤ 3 * (N : ℝ) / (q : ℝ) ^ 6 := by
          have hq6_pos : (0 : ℝ) < (q : ℝ) ^ 6 := by positivity
          have h1 : (1 : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 6 := by
            rw [one_le_div hq6_pos]; exact_mod_cast hN6le
          have h2 : ((M / q ^ 4 : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) ^ 4 := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 4)]
            exact_mod_cast Nat.div_mul_le_self M (q ^ 4)
          have h3 : (M : ℝ) / (q : ℝ) ^ 4 ≤ 2 * (N : ℝ) / (q : ℝ) ^ 6 := by
            calc (M : ℝ) / (q : ℝ) ^ 4
                ≤ (2 * (N : ℝ) / (q : ℝ) ^ 2) / (q : ℝ) ^ 4 :=
                  div_le_div_of_nonneg_right hM_real (by positivity)
              _ = 2 * (N : ℝ) / (q : ℝ) ^ 6 := by ring
          have hcast : (M₀ : ℝ) = ((M / q ^ 4 : ℕ) : ℝ) + 1 := by simp [M₀]
          have h3eq : 3 * (N : ℝ) / (q : ℝ) ^ 6 =
              2 * (N : ℝ) / (q : ℝ) ^ 6 + (N : ℝ) / (q : ℝ) ^ 6 := by ring
          linarith
        obtain ⟨hU0_fin, hU0_le⟩ := card_symCubicNonnegSet_le M₀
        have hUdiv_le : #Udiv ≤ 202004 * M₀ := by
          have hmaps : ∀ u ∈ Udiv, divCubic (q : ℤ) u ∈ hU0_fin.toFinset := by
            intro u hu
            rw [Set.Finite.mem_toFinset]
            have hu_mem : u ∈ symCubicNonnegSet M :=
              (Set.Finite.mem_toFinset hU_fin).mp (Finset.mem_filter.mp hu).1
            have hu_div : isDivBy (q : ℤ) u := (Finset.mem_filter.mp hu).2
            set u₀ := divCubic (q : ℤ) u
            have hsc : scaleCubic (q : ℤ) u₀ = u := scaleCubic_divCubic hu_div
            have hsign0 : 0 < u₀.a ∨ (u₀.a = 0 ∧ 0 < u₀.b) := by
              have ha_eq : (q : ℤ) * u₀.a = u.a := congrArg SymCubic.a hsc
              have hb_eq : (q : ℤ) * u₀.b = u.b := congrArg SymCubic.b hsc
              rcases hu_mem.1 with ha | ⟨ha0, hb⟩
              · exact Or.inl (pos_of_mul_pos_right (ha_eq.symm ▸ ha) hqZ_pos.le)
              · refine Or.inr ⟨?_, pos_of_mul_pos_right (hb_eq.symm ▸ hb) hqZ_pos.le⟩
                have : (q : ℤ) * u₀.a = 0 := ha_eq.trans ha0
                exact (mul_eq_zero.mp this).resolve_left hqZ_ne
            have hred0 : IsReducedForm u₀.hessianForm := by
              have hH : ((q : ℤ) ^ 2) • u₀.hessianForm = u.hessianForm := by
                rw [← hessianForm_scaleCubic (q : ℤ) u₀, hsc]
              exact isReducedForm_of_smul_pos (pow_pos hqZ_pos 2) (hH.symm ▸ hu_mem.2.1)
            have hdisc_eq : (q : ℤ) ^ 4 * u₀.cubicDisc = u.cubicDisc := by
              rw [← cubicDisc_scaleCubic (q : ℤ) u₀, hsc]
            have hdisc0_pos : 0 < u₀.cubicDisc := by
              have := hu_mem.2.2.1; nlinarith [pow_pos hqZ_pos 4]
            have hdisc0_lt : u₀.cubicDisc < (M₀ : ℤ) := by
              have h1 : u₀.cubicDisc.toNat * q ^ 4 < M := by
                have : ((u₀.cubicDisc.toNat * q ^ 4 : ℕ) : ℤ) < (M : ℤ) := by
                  rw [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hdisc0_pos.le]
                  linarith [hu_mem.2.2.2]
                exact_mod_cast this
              have h2 : u₀.cubicDisc.toNat ≤ M / q ^ 4 :=
                (Nat.le_div_iff_mul_le (pow_pos hq.pos 4)).mpr (le_of_lt h1)
              have := Int.toNat_of_nonneg hdisc0_pos.le
              omega
            exact ⟨hsign0, hred0, hdisc0_pos, hdisc0_lt⟩
          have hinj : Set.InjOn (divCubic (q : ℤ)) (Udiv : Set (SymCubic ℤ)) := by
            intro u₁ hu₁ u₂ hu₂ heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
            rw [← scaleCubic_divCubic h1, ← scaleCubic_divCubic h2, heq]
          calc #Udiv ≤ #hU0_fin.toFinset := Finset.card_le_card_of_injOn _ hmaps hinj
            _ = (symCubicNonnegSet M₀).ncard := (Set.ncard_eq_toFinset_card _ hU0_fin).symm
            _ ≤ 202004 * M₀ := hU0_le
        have hnat : (⋃ u ∈ Udiv, ⋃ idx ∈ validIdx u, fiber u idx).ncard ≤
            6 * (q + 1) * (202004 * M₀) := by
          calc (⋃ u ∈ Udiv, ⋃ idx ∈ validIdx u, fiber u idx).ncard
              ≤ ∑ u ∈ Udiv, (⋃ idx ∈ validIdx u, fiber u idx).ncard := hle
            _ ≤ ∑ _u ∈ Udiv, (6 * (q + 1)) := Finset.sum_le_sum fun u hu ↦ (hinner u hu).2
            _ = #Udiv * (6 * (q + 1)) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (202004 * M₀) * (6 * (q + 1)) := Nat.mul_le_mul_right _ hUdiv_le
            _ = 6 * (q + 1) * (202004 * M₀) := by ring
        have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
        have hq_inv : ((q : ℝ) + 1) / (q : ℝ) ^ 4 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hq2 : (25 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
          have hq4 : (q : ℝ) ^ 2 * 25 ≤ (q : ℝ) ^ 4 := by nlinarith
          nlinarith
        calc ((⋃ u ∈ Udiv, ⋃ idx ∈ validIdx u, fiber u idx).ncard : ℝ)
            ≤ ((6 * (q + 1) * (202004 * M₀) : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = 6 * 202004 * ((q : ℝ) + 1) * (M₀ : ℝ) := by push_cast; ring
          _ ≤ 6 * 202004 * ((q : ℝ) + 1) * (3 * (N : ℝ) / (q : ℝ) ^ 6) := by
              have : (0 : ℝ) ≤ 6 * 202004 * ((q : ℝ) + 1) := by positivity
              exact mul_le_mul_of_nonneg_left hM₀_real this
          _ = 18 * 202004 * (((q : ℝ) + 1) / (q : ℝ) ^ 4) * ((N : ℝ) / (q : ℝ) ^ 2) := by ring
          _ ≤ 18 * 202004 * (1 / 2) * ((N : ℝ) / (q : ℝ) ^ 2) := by
              have h1 : (0 : ℝ) ≤ 18 * 202004 := by norm_num
              have h2 : (0 : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 2 := by positivity
              nlinarith
          _ ≤ 24 * 202004 * (N : ℝ) / (q : ℝ) ^ 2 := by
              have h2 : (0 : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 2 := by positivity
              have h24 : 24 * 202004 * (N : ℝ) / (q : ℝ) ^ 2 =
                  24 * 202004 * ((N : ℝ) / (q : ℝ) ^ 2) := by ring
              linarith
    refine ⟨(hprim_bd.1.union hdiv_bd.1).subset hS2_sub, ?_⟩
    have hnc : S2.ncard ≤
        (⋃ u ∈ Uprim, ⋃ idx ∈ validIdx u, fiber u idx).ncard +
        (⋃ u ∈ Udiv, ⋃ idx ∈ validIdx u, fiber u idx).ncard :=
      (Set.ncard_le_ncard hS2_sub (hprim_bd.1.union hdiv_bd.1)).trans (Set.ncard_union_le _ _)
    have hcast : (S2.ncard : ℝ) ≤
        ((⋃ u ∈ Uprim, ⋃ idx ∈ validIdx u, fiber u idx).ncard : ℝ) +
        ((⋃ u ∈ Udiv, ⋃ idx ∈ validIdx u, fiber u idx).ncard : ℝ) := by exact_mod_cast hnc
    have hpos : (0 : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 2 := by positivity
    have h1 : 36 * 202004 * (N : ℝ) / (q : ℝ) ^ 2 + 24 * 202004 * (N : ℝ) / (q : ℝ) ^ 2 =
        12120240 * ((N : ℝ) / (q : ℝ) ^ 2) := by ring
    have h2 : 17000000 * (N : ℝ) / (q : ℝ) ^ 2 = 17000000 * ((N : ℝ) / (q : ℝ) ^ 2) := by ring
    linarith [hprim_bd.2, hdiv_bd.2]

/-! ### Part 4: Case 1, Case 3 (Odd Squarefree Content), and Main Sieve Tail -/

private theorem div_add_one_le_two_div {N d : ℕ} (hd : 0 < d) (h : d < N) :
    ((N / d + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast h.le)
  have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
    (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
  have hcast : ((N / d + 1 : ℕ) : ℝ) = ((N / d : ℕ) : ℝ) + 1 := by simp
  have h2eq : 2 * (N : ℝ) / (d : ℝ) = (N : ℝ) / (d : ℝ) + (N : ℝ) / (d : ℝ) := by ring
  linarith

/-- Case 1 bound: for every prime `q` and every `N : ℕ`, at most `404000 * N / q²` forms in
`symCubicPosSet N` have all four coefficients divisible by `q`. -/
private theorem card_symCubic_case1_le {q : ℕ} (hq : q.Prime) (N : ℕ) :
    let S1 : Set (SymCubic ℤ) := {v ∈ symCubicPosSet N | isDivBy (q : ℤ) v}
    S1.Finite ∧ (S1.ncard : ℝ) ≤ 404000 * (N : ℝ) / (q : ℝ) ^ 2 := by
  intro S1
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  by_cases hNle : N ≤ q ^ 4
  · have hemp : S1 = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, _, hv0, hvN⟩, hdiv⟩
      set u := divCubic (q : ℤ) v
      have hdisc : v.cubicDisc = (q : ℤ) ^ 4 * u.cubicDisc := by
        rw [← cubicDisc_scaleCubic (q : ℤ) u, scaleCubic_divCubic hdiv]
      have hu0 : 1 ≤ u.cubicDisc := by nlinarith [pow_pos hqZ_pos 4]
      have hge : (q : ℤ) ^ 4 ≤ v.cubicDisc := by nlinarith [pow_pos hqZ_pos 4]
      have hNq : (N : ℤ) ≤ (q : ℤ) ^ 4 := by exact_mod_cast hNle
      omega
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    exact ⟨Set.finite_empty, by positivity⟩
  · have hNlt : q ^ 4 < N := Nat.lt_of_not_ge hNle
    set M : ℕ := N / q ^ 4 + 1
    have hM_real : (M : ℝ) ≤ 2 * (N : ℝ) / (q : ℝ) ^ 2 := by
      have hM4 : (M : ℝ) ≤ 2 * (N : ℝ) / (q : ℝ) ^ 4 := by
        simpa only [Nat.cast_pow] using div_add_one_le_two_div (pow_pos hq.pos 4) hNlt
      have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      have hq2_le : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 4 := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
          nlinarith
        calc (q : ℝ) ^ 2 = (q : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq1 (sq_nonneg _)
          _ = (q : ℝ) ^ 4 := by ring
      exact hM4.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hqR_pos) hq2_le)
    obtain ⟨hMfin, hMle⟩ := card_symCubicPosSet_le M
    have hmaps : ∀ v ∈ S1, divCubic (q : ℤ) v ∈ symCubicPosSet M := by
      rintro v ⟨⟨hva, hvred, hv0, hvN⟩, hdiv⟩
      set u := divCubic (q : ℤ) v
      have hsc : scaleCubic (q : ℤ) u = v := scaleCubic_divCubic hdiv
      have ha_eq : (q : ℤ) * u.a = v.a := congrArg SymCubic.a hsc
      have hua : 0 < u.a := pos_of_mul_pos_right (ha_eq.symm ▸ hva) hqZ_pos.le
      have hured : IsReducedForm u.hessianForm := by
        have hH : ((q : ℤ) ^ 2) • u.hessianForm = v.hessianForm := by
          rw [← hessianForm_scaleCubic (q : ℤ) u, hsc]
        exact isReducedForm_of_smul_pos (pow_pos hqZ_pos 2) (hH.symm ▸ hvred)
      have hdisc_eq : (q : ℤ) ^ 4 * u.cubicDisc = v.cubicDisc := by
        rw [← cubicDisc_scaleCubic (q : ℤ) u, hsc]
      have hu0 : 0 < u.cubicDisc := by nlinarith [pow_pos hqZ_pos 4]
      have huM : u.cubicDisc < (M : ℤ) := by
        have h1 : u.cubicDisc.toNat * q ^ 4 < N := by
          have : ((u.cubicDisc.toNat * q ^ 4 : ℕ) : ℤ) < (N : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hu0.le]; linarith
          exact_mod_cast this
        have h2 : u.cubicDisc.toNat ≤ N / q ^ 4 :=
          (Nat.le_div_iff_mul_le (pow_pos hq.pos 4)).mpr (le_of_lt h1)
        have := Int.toNat_of_nonneg hu0.le; omega
      exact ⟨hua, hured, hu0, huM⟩
    have hinj : Set.InjOn (divCubic (q : ℤ)) S1 := fun v₁ hv₁ v₂ hv₂ heq ↦ by
      rw [← scaleCubic_divCubic hv₁.2, ← scaleCubic_divCubic hv₂.2, heq]
    have hS1fin : S1.Finite :=
      Set.Finite.of_finite_image (hMfin.subset fun u ⟨v, hv, hu⟩ ↦ hu ▸ hmaps v hv) hinj
    refine ⟨hS1fin, ?_⟩
    have hnc : (S1.ncard : ℝ) ≤ ((symCubicPosSet M).ncard : ℝ) := by
      have h1 : (divCubic (q : ℤ) '' S1).ncard = S1.ncard := (Set.ncard_image_iff hS1fin).mpr hinj
      have h2 : (divCubic (q : ℤ) '' S1).ncard ≤ (symCubicPosSet M).ncard :=
        Set.ncard_le_ncard (fun u ⟨v, hv, hu⟩ ↦ hu ▸ hmaps v hv) hMfin
      exact_mod_cast h1.symm.le.trans h2
    calc (S1.ncard : ℝ) ≤ 202000 * (M : ℝ) := hnc.trans hMle
      _ ≤ 202000 * (2 * (N : ℝ) / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hM_real (by norm_num)
      _ = 404000 * (N : ℝ) / (q : ℝ) ^ 2 := by ring

/-- Case 3 bound: for odd squarefree `g` and every `N : ℕ`, at most `2500000 * N / (g * √g)` forms
in `symCubicPosSet N` have Hessian content equal to `g`. -/
private theorem card_symCubic_case3_le {g : ℕ} (hg_odd : Odd g) (hg_sq : Squarefree g) (N : ℕ) :
    let S3 : Set (SymCubic ℤ) := {v ∈ symCubicPosSet N | v.hessianForm.content = g}
    S3.Finite ∧ (S3.ncard : ℝ) ≤ 2500000 * (N : ℝ) / ((g : ℝ) * Real.sqrt (g : ℝ)) := by
  classical
  intro S3
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_sq.ne_zero
  have hgZ_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  by_cases hNle : N ≤ g ^ 2
  · have hemp : S3 = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, _, hv0, hvN⟩, hcg⟩
      have hdvd : (g : ℤ) ^ 2 ∣ v.cubicDisc := by
        have h1 : v.cubicDisc = (g : ℤ) ^ 2 * (-v.hessianForm.primPart.discrim) := by
          have := BinaryQuadraticForm.discrim_eq_content_sq_mul v.hessianForm
          rw [hcg] at this; rw [cubicDisc_def, this]; ring
        exact ⟨-v.hessianForm.primPart.discrim, h1⟩
      have hge : (g : ℤ) ^ 2 ≤ v.cubicDisc := Int.le_of_dvd hv0 hdvd
      have hNg : (N : ℤ) ≤ (g : ℤ) ^ 2 := by exact_mod_cast hNle
      omega
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    exact ⟨Set.finite_empty, by positivity⟩
  · have hNlt : g ^ 2 < N := Nat.lt_of_not_ge hNle
    set M : ℕ := N / g ^ 2 + 1
    have hM_real : (M : ℝ) ≤ 2 * (N : ℝ) / (g : ℝ) ^ 2 := by
      simpa only [Nat.cast_pow] using div_add_one_le_two_div (pow_pos hg_pos 2) hNlt
    let Fg : Finset ℕ := (Finset.Ioo (0 : ℕ) M).filter
      (fun D0 : ℕ ↦ (-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1)
    let Fib (D0 : ℕ) : Set (SymCubic ℤ) :=
      {v | 0 < v.a ∧ ∃ f ∈ primitiveReducedForms D0, v.hessianForm = (g : ℤ) • f}
    have hsub : S3 ⊆ ⋃ D0 ∈ Fg, Fib D0 := by
      rintro v ⟨⟨hva, hvred, hv0, hvN⟩, hcg⟩
      have hHne : v.hessianForm ≠ 0 := by
        intro h0
        have hD0 : v.cubicDisc = 0 := by
          rw [cubicDisc_def, h0, BinaryQuadraticForm.discrim_def, discrim]; simp
        omega
      have hsmul : v.hessianForm = (g : ℤ) • v.hessianForm.primPart := by
        rw [← hcg, natCast_zsmul, BinaryQuadraticForm.content_smul_primPart]
      have hdisc_mul : v.cubicDisc = (g : ℤ) ^ 2 * (-v.hessianForm.primPart.discrim) := by
        have := BinaryQuadraticForm.discrim_eq_content_sq_mul v.hessianForm
        rw [hcg] at this; rw [cubicDisc_def, this]; ring
      have hD0_posZ : 0 < -v.hessianForm.primPart.discrim := by nlinarith [pow_pos hgZ_pos 2]
      set D0 : ℕ := (-v.hessianForm.primPart.discrim).toNat
      have hD0_cast : (D0 : ℤ) = -v.hessianForm.primPart.discrim :=
        Int.toNat_of_nonneg hD0_posZ.le
      have hD0_disc : v.hessianForm.primPart.discrim = -(D0 : ℤ) := by omega
      have hD0_pos : 0 < D0 := by omega
      have hD0_ltM : D0 < M := by
        have h1 : D0 * g ^ 2 < N := by
          have : ((D0 * g ^ 2 : ℕ) : ℤ) < (N : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_pow, hD0_cast]; linarith
          exact_mod_cast this
        have h2 : D0 ≤ N / g ^ 2 := (Nat.le_div_iff_mul_le (pow_pos hg_pos 2)).mpr (le_of_lt h1)
        omega
      have hD0_mod : (-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1 := by
        rw [← hD0_disc, BinaryQuadraticForm.discrim_def, discrim]
        rcases Int.even_or_odd v.hessianForm.primPart.b with ⟨k, hk⟩ | ⟨k, hk⟩
        · left; have : v.hessianForm.primPart.b ^ 2 -
            4 * v.hessianForm.primPart.a * v.hessianForm.primPart.c =
            4 * (k ^ 2 - v.hessianForm.primPart.a * v.hessianForm.primPart.c) := by rw [hk]; ring
          omega
        · right; have : v.hessianForm.primPart.b ^ 2 -
            4 * v.hessianForm.primPart.a * v.hessianForm.primPart.c =
            4 * (k ^ 2 + k - v.hessianForm.primPart.a * v.hessianForm.primPart.c) + 1 := by
              rw [hk]; ring
          omega
      have hprim_red : IsReducedForm v.hessianForm.primPart :=
        isReducedForm_of_smul_pos hgZ_pos (hsmul ▸ hvred)
      have hprim_mem : v.hessianForm.primPart ∈ primitiveReducedForms D0 :=
        (mem_primitiveReducedForms hD0_pos.ne').2
          ⟨hD0_disc, hprim_red, v.hessianForm.isPrimitive_primPart hHne⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hD0_pos, hD0_ltM⟩, hD0_mod⟩)
        ⟨hva, v.hessianForm.primPart, hprim_mem, hsmul⟩
    let picTerm : ℕ → ℕ := fun D0 ↦
      if h : 0 < D0 ∧ ((-(D0 : ℤ)) % 4 = 0 ∨ (-(D0 : ℤ)) % 4 = 1) then
        let _ : Fact (¬ IsSquare (-(D0 : ℤ))) := ⟨not_isSquare_neg_natCast h.1⟩
        Nat.card {c : Pic (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) h.2) // c ^ 3 = 1}
      else 0
    have hfib : ∀ D0 ∈ Fg, (Fib D0).Finite ∧
        (Fib D0).ncard ≤ 3 * #(Nat.divisors g) * picTerm D0 := by
      intro D0 hD0
      rw [Finset.mem_filter, Finset.mem_Ioo] at hD0
      have hD0_3 : 3 ≤ D0 := by omega
      have hbd := card_symCubic_pos_content_le hg_odd hg_sq hD0_3 hD0.2
      refine ⟨hbd.1, ?_⟩
      have hpt : picTerm D0 =
          (let _ : Fact (¬ IsSquare (-(D0 : ℤ))) := ⟨not_isSquare_neg_natCast hD0.1.1⟩
           Nat.card {c : Pic (QuadraticOrder.numberFieldOrder (-(D0 : ℤ)) hD0.2) //
             c ^ 3 = 1}) := by
        dsimp only [picTerm]
        split_ifs with h
        · rfl
        · exact absurd ⟨hD0.1.1, hD0.2⟩ h
      rw [hpt]
      exact hbd.2
    obtain ⟨hbi_fin, hbi_le⟩ := ncard_biUnion_finset_le Fg Fib fun D0 hD0 ↦ (hfib D0 hD0).1
    refine ⟨hbi_fin.subset hsub, ?_⟩
    have hsum_pic : ∑ D0 ∈ Fg, picTerm D0 ≤ (symCubicPosSet M).ncard + 4 * M + 2 := by
      simpa only [symCubicPosSet_def] using sum_picThreeTorsionCard_le M
    have hpos_M : (symCubicPosSet M).ncard ≤ 202000 * M := by
      exact_mod_cast (card_symCubicPosSet_le M).2
    have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have hsum_le : ∑ D0 ∈ Fg, picTerm D0 ≤ 202006 * M := by linarith
    have hnat_le : S3.ncard ≤ 3 * #(Nat.divisors g) * (202006 * M) := by
      calc S3.ncard ≤ (⋃ D0 ∈ Fg, Fib D0).ncard := Set.ncard_le_ncard hsub hbi_fin
        _ ≤ ∑ D0 ∈ Fg, (Fib D0).ncard := hbi_le
        _ ≤ ∑ D0 ∈ Fg, (3 * #(Nat.divisors g) * picTerm D0) :=
            Finset.sum_le_sum fun D0 hD0 ↦ (hfib D0 hD0).2
        _ = 3 * #(Nat.divisors g) * ∑ D0 ∈ Fg, picTerm D0 := by rw [Finset.mul_sum]
        _ ≤ 3 * #(Nat.divisors g) * (202006 * M) := Nat.mul_le_mul_left _ hsum_le
    have hdiv_le : (#(Nat.divisors g) : ℝ) ≤ 2 * Real.sqrt (g : ℝ) :=
      card_divisors_le_two_sqrt hg_pos
    have hsq_pos : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr hgR_pos
    have hsimpl : Real.sqrt (g : ℝ) * ((N : ℝ) / (g : ℝ) ^ 2) =
        (N : ℝ) / ((g : ℝ) * Real.sqrt (g : ℝ)) := by
      have hg_sq_eq : (g : ℝ) ^ 2 = (g : ℝ) * (Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ)) := by
        rw [Real.mul_self_sqrt hgR_pos.le]; ring
      rw [hg_sq_eq]
      field_simp [hgR_pos.ne', hsq_pos.ne']
    calc (S3.ncard : ℝ)
        ≤ ((3 * #(Nat.divisors g) * (202006 * M) : ℕ) : ℝ) := by exact_mod_cast hnat_le
      _ = 3 * 202006 * (#(Nat.divisors g) : ℝ) * (M : ℝ) := by push_cast; ring
      _ ≤ 3 * 202006 * (2 * Real.sqrt (g : ℝ)) * (2 * (N : ℝ) / (g : ℝ) ^ 2) := by
          have h1 : 3 * 202006 * (#(Nat.divisors g) : ℝ) ≤ 3 * 202006 * (2 * Real.sqrt (g : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
          exact mul_le_mul h1 hM_real (Nat.cast_nonneg M) (by positivity)
      _ = 2424072 * (Real.sqrt (g : ℝ) * ((N : ℝ) / (g : ℝ) ^ 2)) := by ring
      _ = 2424072 * ((N : ℝ) / ((g : ℝ) * Real.sqrt (g : ℝ))) := by rw [hsimpl]
      _ ≤ 2500000 * ((N : ℝ) / ((g : ℝ) * Real.sqrt (g : ℝ))) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2500000 * (N : ℝ) / ((g : ℝ) * Real.sqrt (g : ℝ)) := by ring

/-- Uniform large-prime tail bound for the Davenport–Heilbronn sieve: for every `Y ≥ 5` and every
`N : ℕ`, `#(symCubicLocalSet Y N \ symCubicFundSet N) ≤ 25000000 * N / √Y`. -/
theorem card_symCubicLocalSet_sdiff_fund_le {Y : ℕ} (hY : 5 ≤ Y) (N : ℕ) :
    ((symCubicLocalSet Y N \ symCubicFundSet N).ncard : ℝ) ≤
      25000000 * (N : ℝ) / Real.sqrt (Y : ℝ) := by
  classical
  have hY2 : 2 ≤ Y := by omega
  have hYR_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  let Pset : Finset ℕ := (Finset.Ioc Y N).filter Nat.Prime
  let Gset : Finset ℕ := (Finset.Ioc Y N).filter (fun g ↦ Odd g ∧ Squarefree g)
  let S1 (q : ℕ) : Set (SymCubic ℤ) := {v ∈ symCubicPosSet N | isDivBy (q : ℤ) v}
  let S2 (q : ℕ) : Set (SymCubic ℤ) :=
    {v ∈ symCubicPosSet N | ∃ γ : SL(2, ℤ),
      (q : ℤ) ^ 2 ∣ (sl2Act γ v).a ∧ (q : ℤ) ∣ (sl2Act γ v).b}
  let S3 (g : ℕ) : Set (SymCubic ℤ) := {v ∈ symCubicPosSet N | v.hessianForm.content = g}
  let U1 : Set (SymCubic ℤ) := ⋃ q ∈ Pset, S1 q
  let U2 : Set (SymCubic ℤ) := ⋃ q ∈ Pset, S2 q
  let U3 : Set (SymCubic ℤ) := ⋃ g ∈ Gset, S3 g
  have hsub : symCubicLocalSet Y N \ symCubicFundSet N ⊆ (U1 ∪ U2) ∪ U3 := by
    rintro v ⟨⟨hvpos, h2, hoddY⟩, hnfund⟩
    have hv0 : 0 < v.cubicDisc := hvpos.2.2.1
    have hvN : v.cubicDisc < (N : ℤ) := hvpos.2.2.2
    have hprime_gtY : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ^ 2 ∣ v.cubicDisc → p ∈ Pset := by
      intro p hp hp2 hdvd
      have hp_gt : Y < p := by
        by_contra hle
        have hmem : p ∈ oddPrimesUpTo Y := by
          change p ∈ (Finset.Icc 3 Y).filter Nat.Prime
          rw [Finset.mem_filter, Finset.mem_Icc]
          have := hp.two_le
          exact ⟨⟨by omega, by omega⟩, hp⟩
        exact hoddY p hmem hdvd
      have hp_leN : p ≤ N := by
        have h1 : (p : ℤ) ^ 2 ≤ v.cubicDisc := Int.le_of_dvd hv0 hdvd
        have h2 : p ^ 2 < N := by exact_mod_cast (lt_of_le_of_lt h1 hvN)
        have h3 : p ≤ p ^ 2 := by nlinarith
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_leN⟩, hp⟩
    set g : ℕ := v.hessianForm.content
    have hg_odd : Odd g := odd_content_of_localCondTwo h2
    have hg_ne0 : g ≠ 0 := by
      intro h0
      have hQf : v.hessianForm = 0 := (BinaryQuadraticForm.content_eq_zero_iff _).mp h0
      have hD0 : v.cubicDisc = 0 := by
        rw [cubicDisc_def, hQf, BinaryQuadraticForm.discrim_def, discrim]; simp
      omega
    have hg2_dvd : (g : ℤ) ^ 2 ∣ v.cubicDisc := by
      have h1 : v.cubicDisc = (g : ℤ) ^ 2 * (-v.hessianForm.primPart.discrim) := by
        have := BinaryQuadraticForm.discrim_eq_content_sq_mul v.hessianForm
        rw [cubicDisc_def, this]; ring
      exact ⟨-v.hessianForm.primPart.discrim, h1⟩
    have hg_leN : g ≤ N := by
      have h1 : (g : ℤ) ^ 2 ≤ v.cubicDisc := Int.le_of_dvd hv0 hg2_dvd
      have h2 : g ^ 2 < N := by exact_mod_cast (lt_of_le_of_lt h1 hvN)
      have h3 : g ≤ g ^ 2 := by nlinarith
      omega
    by_cases hgsq : Squarefree g
    · have hnotfund : ¬ Int.IsFundamentalDiscr (-v.cubicDisc) := fun hf ↦ hnfund ⟨hvpos, hf⟩
      have hex_p : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ^ 2 ∣ v.cubicDisc := by
        by_contra hall
        apply hnotfund
        rw [isFundamentalDiscr_neg_cubicDisc_iff]
        refine ⟨h2, fun p hp hp2 hdvd ↦ hall ⟨p, hp, hp2, hdvd⟩⟩
      obtain ⟨p, hp, hp2, hpdvd⟩ := hex_p
      have hpP : p ∈ Pset := hprime_gtY p hp hp2 hpdvd
      rcases odd_prime_sq_dvd_cubicDisc_cases hp hp2 hpdvd with hc1 | hc2 | ⟨hpg, _⟩
      · exact Or.inl (Or.inl (Set.mem_biUnion hpP ⟨hvpos, hc1⟩))
      · exact Or.inl (Or.inr (Set.mem_biUnion hpP ⟨hvpos, hc2⟩))
      · have hp_gt : Y < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1
        have hp_le_g : p ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne0) hpg
        have hgG : g ∈ Gset :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hg_leN⟩, hg_odd, hgsq⟩
        exact Or.inr (Set.mem_biUnion hgG ⟨hvpos, rfl⟩)
    · have hex_r : ∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ g := by
        rw [Nat.squarefree_iff_prime_squarefree] at hgsq
        by_contra hall
        apply hgsq
        intro r hr hr2
        rw [← sq] at hr2
        exact hall ⟨r, hr, hr2⟩
      obtain ⟨r, hr, hr2g⟩ := hex_r
      have hr2 : r ≠ 2 := by
        intro h2eq
        rw [h2eq] at hr2g
        have h2g : 2 ∣ g := dvd_trans (by decide : 2 ∣ 2 ^ 2) hr2g
        obtain ⟨k, hk⟩ := hg_odd
        omega
      have hrdvd : (r : ℤ) ^ 2 ∣ v.cubicDisc := by
        have hrg : (r : ℤ) ∣ (g : ℤ) := by
          exact_mod_cast dvd_trans (dvd_pow_self r two_ne_zero) hr2g
        exact dvd_trans (pow_dvd_pow_of_dvd hrg 2) hg2_dvd
      have hrP : r ∈ Pset := hprime_gtY r hr hr2 hrdvd
      rcases odd_prime_sq_dvd_cubicDisc_cases hr hr2 hrdvd with hc1 | hc2 | ⟨_, hnotr2⟩
      · exact Or.inl (Or.inl (Set.mem_biUnion hrP ⟨hvpos, hc1⟩))
      · exact Or.inl (Or.inr (Set.mem_biUnion hrP ⟨hvpos, hc2⟩))
      · exact absurd hr2g hnotr2
  obtain ⟨hU1_fin, hU1_le⟩ := ncard_biUnion_finset_le Pset S1 fun q hq ↦
    (card_symCubic_case1_le (Finset.mem_filter.mp hq).2 N).1
  obtain ⟨hU2_fin, hU2_le⟩ := ncard_biUnion_finset_le Pset S2 fun q hq ↦
    (card_symCubic_subcase2_le (Finset.mem_filter.mp hq).2
      (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega) N).1
  obtain ⟨hU3_fin, hU3_le⟩ := ncard_biUnion_finset_le Gset S3 fun g hg ↦
    (card_symCubic_case3_le (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp hg).2.2 N).1
  have hsumP : ∀ C : ℝ, 0 ≤ C →
      ∑ q ∈ Pset, C * (N : ℝ) / (q : ℝ) ^ 2 ≤ C * (N : ℝ) / Real.sqrt (Y : ℝ) := fun C hC ↦ by
    have h1Y : (1 : ℝ) / (Y : ℝ) ≤ 1 / Real.sqrt (Y : ℝ) := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hYR_pos) ?_
      have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc ∑ q ∈ Pset, C * (N : ℝ) / (q : ℝ) ^ 2
        ≤ ∑ q ∈ Finset.Ioc Y N, C * (N : ℝ) / (q : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = C * (N : ℝ) * ∑ q ∈ Finset.Ioc Y N, ((1 : ℝ) / (q : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C * (N : ℝ) * (1 / (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hY2) (by positivity)
      _ ≤ C * (N : ℝ) * (1 / Real.sqrt (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left h1Y (by positivity)
      _ = C * (N : ℝ) / Real.sqrt (Y : ℝ) := by ring
  have hU1_real : (U1.ncard : ℝ) ≤ 404000 * (N : ℝ) / Real.sqrt (Y : ℝ) :=
    ((Nat.cast_le.mpr hU1_le).trans_eq (Nat.cast_sum _ _)).trans <|
      (Finset.sum_le_sum fun q hq ↦
        (card_symCubic_case1_le (Finset.mem_filter.mp hq).2 N).2).trans
        (hsumP 404000 (by norm_num))
  have hU2_real : (U2.ncard : ℝ) ≤ 17000000 * (N : ℝ) / Real.sqrt (Y : ℝ) :=
    ((Nat.cast_le.mpr hU2_le).trans_eq (Nat.cast_sum _ _)).trans <|
      (Finset.sum_le_sum fun q hq ↦
        (card_symCubic_subcase2_le (Finset.mem_filter.mp hq).2
          (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega) N).2).trans
        (hsumP 17000000 (by norm_num))
  have hU3_real : (U3.ncard : ℝ) ≤ 5000000 * (N : ℝ) / Real.sqrt (Y : ℝ) := by
    calc (U3.ncard : ℝ) ≤ ∑ g ∈ Gset, ((S3 g).ncard : ℝ) := by exact_mod_cast hU3_le
      _ ≤ ∑ g ∈ Gset, (2500000 * (N : ℝ) / ((g : ℝ) * Real.sqrt (g : ℝ))) :=
          Finset.sum_le_sum fun g hg ↦
            (card_symCubic_case3_le (Finset.mem_filter.mp hg).2.1
              (Finset.mem_filter.mp hg).2.2 N).2
      _ ≤ ∑ g ∈ Finset.Ioc Y N, (2500000 * (N : ℝ) / ((g : ℝ) * Real.sqrt (g : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = 2500000 * (N : ℝ) * ∑ g ∈ Finset.Ioc Y N, ((1 : ℝ) / ((g : ℝ) * Real.sqrt (g : ℝ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ by ring
      _ ≤ 2500000 * (N : ℝ) * (2 / Real.sqrt (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_Ioc_le hY2) (by positivity)
      _ = 5000000 * (N : ℝ) / Real.sqrt (Y : ℝ) := by ring
  have hnc : (symCubicLocalSet Y N \ symCubicFundSet N).ncard ≤
      U1.ncard + U2.ncard + U3.ncard := by
    have h1 := Set.ncard_le_ncard hsub ((hU1_fin.union hU2_fin).union hU3_fin)
    have h2 := Set.ncard_union_le (U1 ∪ U2) U3
    have h3 := Set.ncard_union_le U1 U2
    omega
  have hcast : ((symCubicLocalSet Y N \ symCubicFundSet N).ncard : ℝ) ≤
      (U1.ncard : ℝ) + (U2.ncard : ℝ) + (U3.ncard : ℝ) := by exact_mod_cast hnc
  have hNY : 0 ≤ (N : ℝ) / Real.sqrt (Y : ℝ) := by positivity
  have htot : 404000 * (N : ℝ) / Real.sqrt (Y : ℝ) + 17000000 * (N : ℝ) / Real.sqrt (Y : ℝ) +
      5000000 * (N : ℝ) / Real.sqrt (Y : ℝ) = 22404000 * ((N : ℝ) / Real.sqrt (Y : ℝ)) := by ring
  have h25 : 25000000 * (N : ℝ) / Real.sqrt (Y : ℝ) =
      25000000 * ((N : ℝ) / Real.sqrt (Y : ℝ)) := by ring
  linarith [hU1_real, hU2_real, hU3_real]

end TauCeti.CubicSieveTail
