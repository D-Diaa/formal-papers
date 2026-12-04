module

public import PaperLib.AlgebraicGeometry.PlaneCurveBranch.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Iterated Pencil Invariants and Value Semigroup Generation on Curve Branches

This module develops the iterated pencil construction for pairs of elements on a complex analytic
curve branch `γ : AnalyticBranch A` over a local `ℂ`-algebra `(A, 𝔪_A)` with residue field `ℂ`.
Starting from two elements `f, g ∈ A` of positive finite intersection multiplicity with `γ`, each
active step forms a quasi-homogeneous pencil and selects the unique nonzero complex scalar `a_i`
that cancels the leading Taylor coefficient along `γ`, strictly elevating the intersection
multiplicity. All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `AlgebraicGeometry.existsUnique_pencilElevatedCoeff`, `AlgebraicGeometry.pencilElevatedCoeff`,
  `AlgebraicGeometry.pencilElevatedCoeff_ne_zero`,
  `AlgebraicGeometry.lt_interMult_pencilElevated`, `AlgebraicGeometry.interMult_pencilSub_eq`:
  existence, uniqueness, nonvanishing, and valuation jump of the pencil elevation scalar.
* `AlgebraicGeometry.PencilRatio`, `AlgebraicGeometry.PencilRatio.slope`,
  `AlgebraicGeometry.IteratedPencilStep`, `AlgebraicGeometry.iteratedPencilSeq`,
  `AlgebraicGeometry.pencilElem`: the sequence of iterated pencil steps and elements
  `{g_i}_{i ≥ -1}`.
* `AlgebraicGeometry.iteratedPencilSeq_pullback`: functorial pullback invariance of the iterated
  pencil sequence, its ratios, and scaled intersection multiplicities along local `ℂ`-algebra
  homomorphisms.
* `AlgebraicGeometry.pencilValueSeq`, `AlgebraicGeometry.pencilCharSeq`,
  `AlgebraicGeometry.pencilCumGcd`, `AlgebraicGeometry.pencilJumpRatio`: the value sequence
  `{m_i}_{i ≥ -1}`, auxiliary valuation sequence `{\widetilde{m}_i}_{i ≥ -1}`, cumulative greatest
  common divisors `{e_i}_{i ≥ -1}`, and jump ratios `{d_i}_{i ≥ 0}`.
* `AlgebraicGeometry.ActivePencilInv`, `AlgebraicGeometry.activePencilInv_of_ne_infty`:
  inductive invariants along active iterated pencil steps.
-/

@[expose] public section

open Filter Function IsLocalRing Polynomial TauCeti TauCeti.analyticGerms

namespace AlgebraicGeometry

section PencilElevation

open AnalyticBranch

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A]

private theorem addVal_uniformizer :
    IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (uniformizer (0 : ℂ)) = 1 :=
  IsDiscreteValuationRing.addVal_def (uniformizer (0 : ℂ)) 1 (irreducible_uniformizer (0 : ℂ)) 1
    (by simp)

/-- General pencil elevation lemma for pairs of elements of positive finite multiplicity. -/
theorem existsUnique_pencilElevatedCoeff_of_pos (γ : AnalyticBranch A) {f g : A}
    (_hf0 : 0 < γ.interMult f) (hf_top : γ.interMult f < ⊤)
    (_hg0 : 0 < γ.interMult g) (hg_top : γ.interMult g < ⊤) :
    let m := γ.natInterMult f; let n := γ.natInterMult g
    let p := m / Nat.gcd m n; let q := n / Nat.gcd m n
    ∃! a : ℂ, a ≠ 0 ∧ ((p * n : ℕ) : ℕ∞) < γ.interMult (g ^ p - algebraMap ℂ A a * f ^ q) ∧
      ∀ c : ℂ, c ≠ a → γ.interMult (g ^ p - algebraMap ℂ A c * f ^ q) = p * n := by
  intro m n p q
  have hf_not : f ∉ γ.branchPrime := γ.interMult_eq_top_iff.not.mp hf_top.ne
  have hg_not : g ∉ γ.branchPrime := γ.interMult_eq_top_iff.not.mp hg_top.ne
  have hpn_qm : p * n = q * m := by
    calc p * n = p * (q * Nat.gcd m n) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
      _ = q * (p * Nat.gcd m n) := by ring
      _ = q * m := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]
  have hfac_deg (h : A) (hh : h ∉ γ.branchPrime) :
      ∃ u : (analyticGerms ℂ (0 : ℂ))ˣ,
        γ.param h = uniformizer (0 : ℂ) ^ γ.natInterMult h * u := by
    obtain ⟨k, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit (γ.mem_branchPrime_iff.not.mp hh)
    have hval := congrArg (IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ))) hfac
    rw [← γ.interMult_eq_addVal, ← γ.natCast_natInterMult hh, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr u.isUnit,
      addVal_uniformizer, nsmul_eq_mul, mul_one, add_zero, Nat.cast_inj] at hval
    exact ⟨u, hval ▸ hfac⟩
  obtain ⟨uf, hfac_f⟩ := hfac_deg f hf_not; obtain ⟨ug, hfac_g⟩ := hfac_deg g hg_not
  let w : ℂ → analyticGerms ℂ (0 : ℂ) := fun c ↦ (ug : analyticGerms ℂ (0 : ℂ)) ^ p -
    algebraMap ℂ (analyticGerms ℂ (0 : ℂ)) c * (uf : analyticGerms ℂ (0 : ℂ)) ^ q
  have hparam (c : ℂ) :
      γ.param (g ^ p - algebraMap ℂ A c * f ^ q) = uniformizer (0 : ℂ) ^ (p * n) * w c := by
    rw [map_sub, map_pow, map_mul, AlgHom.commutes, map_pow, hfac_f, hfac_g, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm n p, mul_comm m q, hpn_qm]; dsimp [w]; ring
  have huf_ev : eval (0 : ℂ) (uf : analyticGerms ℂ (0 : ℂ)) ≠ 0 :=
    (isUnit_iff (a := (0 : ℂ))).mp uf.isUnit
  have hug_ev : eval (0 : ℂ) (ug : analyticGerms ℂ (0 : ℂ)) ≠ 0 :=
    (isUnit_iff (a := (0 : ℂ))).mp ug.isUnit
  let a₀ : ℂ := (eval (0 : ℂ) (ug : analyticGerms ℂ (0 : ℂ))) ^ p /
    (eval (0 : ℂ) (uf : analyticGerms ℂ (0 : ℂ))) ^ q
  have hev_w (c : ℂ) : eval (0 : ℂ) (w c) = (eval (0 : ℂ) (ug : analyticGerms ℂ (0 : ℂ))) ^ p -
      c * (eval (0 : ℂ) (uf : analyticGerms ℂ (0 : ℂ))) ^ q := by
    simp only [w, map_sub, map_pow, map_mul, eval_algebraMap]
  have hw_unit (c : ℂ) (hca : c ≠ a₀) : IsUnit (w c) := by
    rw [isUnit_iff (a := (0 : ℂ)), hev_w, sub_ne_zero]
    intro heq; apply hca; dsimp [a₀]; rw [eq_div_iff (pow_ne_zero q huf_ev)]; exact heq.symm
  have hval_ne (c : ℂ) (hca : c ≠ a₀) :
      γ.interMult (g ^ p - algebraMap ℂ A c * f ^ q) = p * n := by
    rw [γ.interMult_eq_addVal, hparam c, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_pow, addVal_uniformizer,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (hw_unit c hca),
      nsmul_eq_mul, mul_one, add_zero, Nat.cast_mul]
  have hval_a₀ : ((p * n : ℕ) : ℕ∞) < γ.interMult (g ^ p - algebraMap ℂ A a₀ * f ^ q) := by
    rw [γ.interMult_eq_addVal, hparam a₀, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_pow, addVal_uniformizer, nsmul_eq_mul, mul_one]
    have h1 : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (w a₀) := by
      rw [Order.one_le_iff_ne_zero, ne_eq, IsDiscreteValuationRing.addVal_eq_zero_iff,
        isUnit_iff (a := (0 : ℂ)), not_not, hev_w]
      dsimp [a₀]; rw [div_mul_cancel₀ _ (pow_ne_zero q huf_ev), sub_self]
    calc ((p * n : ℕ) : ℕ∞) = ((p * n : ℕ) : ℕ∞) + 0 := (add_zero _).symm
      _ < ((p * n : ℕ) : ℕ∞) + 1 :=
          WithTop.add_lt_add_left (ENat.natCast_ne_top _) (by decide : (0 : ℕ∞) < 1)
      _ ≤ ((p * n : ℕ) : ℕ∞) +
            IsDiscreteValuationRing.addVal (analyticGerms ℂ (0 : ℂ)) (w a₀) :=
          add_le_add le_rfl h1
  refine ⟨a₀, ⟨div_ne_zero (pow_ne_zero p hug_ev) (pow_ne_zero q huf_ev), hval_a₀, hval_ne⟩, ?_⟩
  rintro a' ⟨_, hlt', _⟩; by_contra hne'; rw [hval_ne a' hne'] at hlt'; exact lt_irrefl _ hlt'

/-- **Pencil elevation lemma**: given `f, g : A` with `0 < γ.interMult f ≤ γ.interMult g < ⊤`,
there exists a unique nonzero scalar `a : ℂ` such that `γ.interMult (g ^ p - a • f ^ q) > p * n`,
while for every `c ≠ a` the multiplicity equals `p * n`. -/
theorem existsUnique_pencilElevatedCoeff (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) :
    let m := γ.natInterMult f; let n := γ.natInterMult g
    let p := m / Nat.gcd m n; let q := n / Nat.gcd m n
    ∃! a : ℂ, a ≠ 0 ∧ ((p * n : ℕ) : ℕ∞) < γ.interMult (g ^ p - algebraMap ℂ A a * f ^ q) ∧
      ∀ c : ℂ, c ≠ a → γ.interMult (g ^ p - algebraMap ℂ A c * f ^ q) = p * n :=
  existsUnique_pencilElevatedCoeff_of_pos γ hf0 (lt_of_le_of_lt hfg hg_top)
    (lt_of_lt_of_le hf0 hfg) hg_top

/-- The unique pencil elevation scalar `a ∈ ℂ` for `(f, g)` along `γ` (totalized to `0` outside
the active domain `0 < γ.interMult f < ⊤` and `0 < γ.interMult g < ⊤`). -/
noncomputable def pencilElevatedCoeff (γ : AnalyticBranch A) (f g : A) : ℂ :=
  @dite ℂ (0 < γ.interMult f ∧ γ.interMult f < ⊤ ∧ 0 < γ.interMult g ∧ γ.interMult g < ⊤)
    (Classical.propDecidable _)
    (fun h ↦ (existsUnique_pencilElevatedCoeff_of_pos γ h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `pencilElevatedCoeff`. -/
theorem pencilElevatedCoeff_def (γ : AnalyticBranch A) (f g : A) :
    pencilElevatedCoeff γ f g =
      @dite ℂ (0 < γ.interMult f ∧ γ.interMult f < ⊤ ∧
          0 < γ.interMult g ∧ γ.interMult g < ⊤) (Classical.propDecidable _)
        (fun h ↦
          (existsUnique_pencilElevatedCoeff_of_pos γ h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose)
        (fun _ ↦ 0) := rfl

private theorem pencilElevatedCoeff_spec_of_pos (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hf_top : γ.interMult f < ⊤)
    (hg0 : 0 < γ.interMult g) (hg_top : γ.interMult g < ⊤) :
    let m := γ.natInterMult f; let n := γ.natInterMult g
    let p := m / Nat.gcd m n; let q := n / Nat.gcd m n
    let a := pencilElevatedCoeff γ f g
    a ≠ 0 ∧ ((p * n : ℕ) : ℕ∞) < γ.interMult (g ^ p - algebraMap ℂ A a * f ^ q) ∧
      ∀ c : ℂ, c ≠ a → γ.interMult (g ^ p - algebraMap ℂ A c * f ^ q) = p * n := by
  have hcond : 0 < γ.interMult f ∧ γ.interMult f < ⊤ ∧
      0 < γ.interMult g ∧ γ.interMult g < ⊤ := ⟨hf0, hf_top, hg0, hg_top⟩
  rw [pencilElevatedCoeff_def, dite_eq_left hcond]
  exact (existsUnique_pencilElevatedCoeff_of_pos γ hf0 hf_top hg0 hg_top).exists.choose_spec

/-- The pencil elevation coefficient `pencilElevatedCoeff γ f g` is nonzero on active pairs. -/
theorem pencilElevatedCoeff_ne_zero (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) : pencilElevatedCoeff γ f g ≠ 0 :=
  (pencilElevatedCoeff_spec_of_pos γ hf0 (lt_of_le_of_lt hfg hg_top)
    (lt_of_lt_of_le hf0 hfg) hg_top).1

/-- Evaluating at `pencilElevatedCoeff γ f g` strictly increases multiplicity beyond `p * n`. -/
theorem lt_interMult_pencilElevated (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) :
    let m := γ.natInterMult f; let n := γ.natInterMult g
    let p := m / Nat.gcd m n; let q := n / Nat.gcd m n
    ((p * n : ℕ) : ℕ∞) <
      γ.interMult (g ^ p - algebraMap ℂ A (pencilElevatedCoeff γ f g) * f ^ q) :=
  (pencilElevatedCoeff_spec_of_pos γ hf0 (lt_of_le_of_lt hfg hg_top)
    (lt_of_lt_of_le hf0 hfg) hg_top).2.1

/-- For every scalar `c ≠ pencilElevatedCoeff γ f g`, the pencil multiplicity equals `p * n`. -/
theorem interMult_pencilSub_eq (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) {c : ℂ} (hc : c ≠ pencilElevatedCoeff γ f g) :
    let m := γ.natInterMult f; let n := γ.natInterMult g
    let p := m / Nat.gcd m n; let q := n / Nat.gcd m n
    γ.interMult (g ^ p - algebraMap ℂ A c * f ^ q) = p * n :=
  (pencilElevatedCoeff_spec_of_pos γ hf0 (lt_of_le_of_lt hfg hg_top)
    (lt_of_lt_of_le hf0 hfg) hg_top).2.2 c hc

/-- Uniqueness of `pencilElevatedCoeff γ f g` for positive finite multiplicities. -/
theorem pencilElevatedCoeff_eq_of_lt (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hf_top : γ.interMult f < ⊤)
    (hg0 : 0 < γ.interMult g) (hg_top : γ.interMult g < ⊤) {c : ℂ}
    (hlt :
      let m := γ.natInterMult f; let n := γ.natInterMult g
      let p := m / Nat.gcd m n; let q := n / Nat.gcd m n
      ((p * n : ℕ) : ℕ∞) < γ.interMult (g ^ p - algebraMap ℂ A c * f ^ q)) :
    c = pencilElevatedCoeff γ f g := by
  have hspec := pencilElevatedCoeff_spec_of_pos γ hf0 hf_top hg0 hg_top
  dsimp only at hspec hlt; by_contra hc; rw [hspec.2.2 c hc] at hlt; exact lt_irrefl _ hlt

end PencilElevation

section ArithmeticRecurrence

/-- Cumulative greatest common divisor sequence `e_k = gcd(v 0, …, v k)` of a `ℕ`-sequence. -/
def cumGcdSeq (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0
  | k + 1 => Nat.gcd (cumGcdSeq v k) (v (k + 1))

/-- Jump ratio `cumGcdSeq v k / cumGcdSeq v (k + 1)` of a `ℕ`-sequence. -/
def jumpRatioSeq (v : ℕ → ℕ) (k : ℕ) : ℕ := cumGcdSeq v k / cumGcdSeq v (k + 1)

private def frobThreshSeq (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => frobThreshSeq v k + (jumpRatioSeq v k - 1) * v (k + 1)

private theorem dvd_div_mul_self {a b m : ℕ} (ha : b ∣ a) (hm : b ∣ m) : a ∣ (a / b) * m := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · simp [Nat.div_zero]
  · have hmul : (a / b) * m = a * (m / b) := Nat.eq_of_mul_eq_mul_right hb_pos (by
      calc (a / b) * m * b = ((a / b) * b) * m := by ring
        _ = a * ((m / b) * b) := by rw [Nat.div_mul_cancel ha, Nat.div_mul_cancel hm]
        _ = a * (m / b) * b := by ring)
    rw [hmul]; exact dvd_mul_right a (m / b)

private theorem exists_bezout_rem (a b N : ℕ) (ha : 0 < a)
    (hdvd : Nat.gcd a b ∣ N) (hN : (a / Nat.gcd a b - 1) * b ≤ N) :
    ∃ u r : ℕ, r < a / Nat.gcd a b ∧ u * a + r * b = N := by
  let g := Nat.gcd a b; have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  let p := a / g; have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  obtain ⟨k, rfl⟩ := hdvd
  let x : ℤ := Nat.gcdA a b * (k : ℤ); let y : ℤ := Nat.gcdB a b * (k : ℤ)
  have hbez : x * (a : ℤ) + y * (b : ℤ) = ((g * k : ℕ) : ℤ) := by
    dsimp [x, y]
    calc (Nat.gcdA a b * k) * (a : ℤ) + (Nat.gcdB a b * k) * (b : ℤ)
        = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) * (k : ℤ) := by ring
      _ = ((g * k : ℕ) : ℤ) := by rw [← Nat.gcd_eq_gcd_ab a b]; push_cast; ring
  let r : ℕ := (y % (p : ℤ)).toNat
  have hr_cast : (r : ℤ) = y % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg y (Nat.cast_ne_zero.mpr hp_pos.ne'))
  have hr_lt : r < p := by
    rw [← @Nat.cast_lt ℤ, hr_cast]; exact Int.emod_lt_of_pos y (Nat.cast_pos.mpr hp_pos)
  let u_int : ℤ := x + (y / (p : ℤ)) * ((b / g : ℕ) : ℤ)
  have hrel : u_int * (a : ℤ) + (r : ℤ) * (b : ℤ) = ((g * k : ℕ) : ℤ) := by
    have hy_eq : (r : ℤ) + (p : ℤ) * (y / (p : ℤ)) = y := by
      rw [hr_cast]; exact Int.emod_add_mul_ediv y (p : ℤ)
    have ha_z : (p : ℤ) * (g : ℤ) = (a : ℤ) :=
      by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have hb_z : ((b / g : ℕ) : ℤ) * (g : ℤ) = (b : ℤ) :=
      by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    have hcross : ((b / g : ℕ) : ℤ) * (a : ℤ) = (p : ℤ) * (b : ℤ) := by rw [← ha_z, ← hb_z]; ring
    dsimp [u_int]
    calc (x + (y / (p : ℤ)) * ((b / g : ℕ) : ℤ)) * (a : ℤ) + (r : ℤ) * (b : ℤ)
        = x * (a : ℤ) + ((r : ℤ) + (p : ℤ) * (y / (p : ℤ))) * (b : ℤ) +
            (y / (p : ℤ)) * (((b / g : ℕ) : ℤ) * (a : ℤ) - (p : ℤ) * (b : ℤ)) := by ring
      _ = ((g * k : ℕ) : ℤ) := by rw [hy_eq, hcross, sub_self, mul_zero, add_zero, hbez]
  have hu_nonneg : 0 ≤ u_int := by
    have hle : (r : ℤ) * (b : ℤ) ≤ ((g * k : ℕ) : ℤ) := by
      exact_mod_cast le_trans (Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt hr_lt)) hN
    exact nonneg_of_mul_nonneg_left (by linarith) (Nat.cast_pos.mpr ha)
  refine ⟨u_int.toNat, r, hr_lt, (@Nat.cast_inj ℤ).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hu_nonneg]; exact hrel

private theorem bezout_rem_unique {a b N u₁ r₁ u₂ r₂ : ℕ} (ha : 0 < a)
    (hr₁ : r₁ < a / Nat.gcd a b) (hr₂ : r₂ < a / Nat.gcd a b)
    (h₁ : u₁ * a + r₁ * b = N) (h₂ : u₂ * a + r₂ * b = N) : u₁ = u₂ ∧ r₁ = r₂ := by
  let g := Nat.gcd a b; have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hcop : IsCoprime ((a / g : ℕ) : ℤ) ((b / g : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hg)
  have hdiff : ((r₁ : ℤ) - (r₂ : ℤ)) * ((b / g : ℕ) : ℤ) =
      ((u₂ : ℤ) - (u₁ : ℤ)) * ((a / g : ℕ) : ℤ) := by
    have h12 : (u₁ * a + r₁ * b : ℤ) = (u₂ * a + r₂ * b : ℤ) := by exact_mod_cast h₁.trans h₂.symm
    have ha_z : ((a / g : ℕ) : ℤ) * (g : ℤ) = (a : ℤ) :=
      by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have hb_z : ((b / g : ℕ) : ℤ) * (g : ℤ) = (b : ℤ) :=
      by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    refine mul_right_cancel₀ (Nat.cast_ne_zero.mpr hg.ne') ?_
    calc ((r₁ : ℤ) - (r₂ : ℤ)) * ((b / g : ℕ) : ℤ) * (g : ℤ)
        = ((r₁ : ℤ) - (r₂ : ℤ)) * (((b / g : ℕ) : ℤ) * (g : ℤ)) := by ring
      _ = ((u₂ : ℤ) - (u₁ : ℤ)) * (((a / g : ℕ) : ℤ) * (g : ℤ)) := by rw [hb_z, ha_z]; linarith
      _ = ((u₂ : ℤ) - (u₁ : ℤ)) * ((a / g : ℕ) : ℤ) * (g : ℤ) := by ring
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right ⟨(u₂ : ℤ) - (u₁ : ℤ), hdiff.trans (mul_comm _ _)⟩
  have hr_eq : r₁ = r₂ := by
    have hlt1 : (r₁ : ℤ) < (a / g : ℕ) := Nat.cast_lt.mpr hr₁
    have hlt2 : (r₂ : ℤ) < (a / g : ℕ) := Nat.cast_lt.mpr hr₂
    have ht0 : t = 0 := by nlinarith
    subst ht0; simp only [mul_zero, sub_eq_zero] at ht; exact Nat.cast_inj.mp ht
  subst hr_eq; exact ⟨Nat.eq_of_mul_eq_mul_right ha (by omega), rfl⟩

/-- Canonical bounded-digit Frobenius exponent representation of `N` in terms of `v 0, …, v k`. -/
noncomputable def frobExponents (v : ℕ → ℕ) : (k : ℕ) → ℕ → (Fin (k + 1) → ℕ)
  | 0, N => fun _ ↦ N / v 0
  | k + 1, N =>
      @dite (Fin (k + 2) → ℕ)
        (∃ u r : ℕ, r < jumpRatioSeq v k ∧ u * cumGcdSeq v k + r * v (k + 1) = N)
        (Classical.propDecidable _)
        (fun h ↦ Fin.snoc (frobExponents v k (h.choose * cumGcdSeq v k)) h.choose_spec.choose)
        (fun _ ↦ 0)

private theorem frobExponents_congr {v₁ v₂ : ℕ → ℕ} {k N : ℕ} (hv : ∀ j ≤ k, v₁ j = v₂ j) :
    frobExponents v₁ k N = frobExponents v₂ k N := by
  induction k generalizing N with
  | zero => funext _; simp [frobExponents, hv 0 le_rfl]
  | succ k ih =>
    have hcum (j : ℕ) (hj : j ≤ k + 1) : cumGcdSeq v₁ j = cumGcdSeq v₂ j := by
      induction j with
      | zero => exact hv 0 hj
      | succ j ihj => simp only [cumGcdSeq, ihj (Nat.le_of_succ_le hj), hv (j + 1) hj]
    have hv_le : ∀ j ≤ k, v₁ j = v₂ j := fun j hj ↦ hv j (Nat.le_succ_of_le hj)
    have hck := hcum k (Nat.le_succ k)
    have hjump_k : jumpRatioSeq v₁ k = jumpRatioSeq v₂ k := by
      simp only [jumpRatioSeq, hck, hcum (k + 1) le_rfl]
    by_cases h : ∃ u r : ℕ, r < jumpRatioSeq v₂ k ∧ u * cumGcdSeq v₂ k + r * v₂ (k + 1) = N
    · have h' : ∃ u r : ℕ, r < jumpRatioSeq v₁ k ∧ u * cumGcdSeq v₁ k + r * v₁ (k + 1) = N := by
        rwa [hjump_k, hck, hv (k + 1) le_rfl]
      have ha_pos : 0 < cumGcdSeq v₂ k := by
        by_contra ha0; push Not at ha0; obtain ⟨_, r, hr, _⟩ := h
        simp [jumpRatioSeq, Nat.le_zero.mp ha0] at hr
      let u₁ := h'.choose; let r₁ := h'.choose_spec.choose; have hs1 := h'.choose_spec.choose_spec
      let u₂ := h.choose; let r₂ := h.choose_spec.choose; have hs2 := h.choose_spec.choose_spec
      have hr1_lt : r₁ < jumpRatioSeq v₂ k := hjump_k ▸ hs1.1
      have heq1 : u₁ * cumGcdSeq v₂ k + r₁ * v₂ (k + 1) = N := by
        calc u₁ * cumGcdSeq v₂ k + r₁ * v₂ (k + 1)
            = u₁ * cumGcdSeq v₁ k + r₁ * v₁ (k + 1) := by rw [hck, hv (k + 1) le_rfl]
          _ = N := hs1.2
      have huniq := bezout_rem_unique ha_pos hr1_lt hs2.1 heq1 hs2.2
      have hsnoc :
          Fin.snoc (α := fun _ ↦ ℕ) (frobExponents v₁ k (u₁ * cumGcdSeq v₁ k)) r₁ =
            Fin.snoc (α := fun _ ↦ ℕ) (frobExponents v₂ k (u₂ * cumGcdSeq v₂ k)) r₂ := by
        rw [hck, huniq.1, huniq.2, ih hv_le]
      simpa only [frobExponents, dite_eq_left h', dite_eq_left h] using hsnoc
    · have h' : ¬ ∃ u r : ℕ, r < jumpRatioSeq v₁ k ∧ u * cumGcdSeq v₁ k + r * v₁ (k + 1) = N := by
        rwa [hjump_k, hck, hv (k + 1) le_rfl]
      simp only [frobExponents, dite_eq_right h', dite_eq_right h]

private theorem cumGcdSeq_pos {v : ℕ → ℕ} {m : ℕ} (hv : ∀ j ≤ m, 0 < v j) :
    0 < cumGcdSeq v m := by
  induction m with
  | zero => exact hv 0 le_rfl
  | succ m ih => exact Nat.gcd_pos_of_pos_left _ (ih fun j hj ↦ hv j (Nat.le_succ_of_le hj))

private theorem jumpRatioSeq_pos {v : ℕ → ℕ} {m : ℕ} (hv : ∀ j ≤ m + 1, 0 < v j) :
    0 < jumpRatioSeq v m := by
  have he : 0 < cumGcdSeq v m := cumGcdSeq_pos fun j hj ↦ hv j (Nat.le_succ_of_le hj)
  exact Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ he)

private theorem frobThreshSeq_lt {v : ℕ → ℕ} {k : ℕ}
    (hv : ∀ j ≤ k + 1, 0 < v j) (hstep : ∀ j < k, jumpRatioSeq v j * v (j + 1) < v (j + 2)) :
    frobThreshSeq v k < v (k + 1) := by
  induction k with
  | zero => exact hv 1 le_rfl
  | succ k ih =>
    have hv_le : ∀ j ≤ k + 1, 0 < v j := fun j hj ↦ hv j (Nat.le_succ_of_le hj)
    have ih' := ih hv_le (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    have hpos := jumpRatioSeq_pos hv_le
    have hlt2 : v (k + 1) + (jumpRatioSeq v k - 1) * v (k + 1) =
        jumpRatioSeq v k * v (k + 1) := by
      cases hdj : jumpRatioSeq v k with | zero => omega | succ d => simp [Nat.succ_mul]; ring
    calc frobThreshSeq v (k + 1) = frobThreshSeq v k + (jumpRatioSeq v k - 1) * v (k + 1) := rfl
      _ < v (k + 1) + (jumpRatioSeq v k - 1) * v (k + 1) := Nat.add_lt_add_right ih' _
      _ = jumpRatioSeq v k * v (k + 1) := hlt2
      _ < v (k + 2) := hstep k (Nat.lt_succ_self k)

private theorem frobExponents_spec {v : ℕ → ℕ} {k N : ℕ}
    (hv : ∀ j ≤ k, 0 < v j) (hstep : ∀ j, j + 1 < k → jumpRatioSeq v j * v (j + 1) < v (j + 2))
    (hdvd : cumGcdSeq v k ∣ N) (hN : frobThreshSeq v k ≤ N) :
    (∑ j : Fin (k + 1), frobExponents v k N j * v j) = N ∧
      ∀ m : Fin k, frobExponents v k N m.succ < jumpRatioSeq v m := by
  induction k generalizing N with
  | zero => refine ⟨by simp only [frobExponents]; exact Nat.div_mul_cancel hdvd, fun m ↦ m.elim0⟩
  | succ k ih =>
    have hv_le : ∀ j ≤ k, 0 < v j := fun j hj ↦ hv j (Nat.le_succ_of_le hj)
    have hex : ∃ u r : ℕ, r < jumpRatioSeq v k ∧ u * cumGcdSeq v k + r * v (k + 1) = N :=
      exists_bezout_rem (cumGcdSeq v k) (v (k + 1)) N (cumGcdSeq_pos hv_le)
        hdvd (le_trans (Nat.le_add_left _ _) hN)
    rw [frobExponents, dite_eq_left hex]
    have hu_ge : frobThreshSeq v k ≤ hex.choose * cumGcdSeq v k := by
      have hrb := Nat.mul_le_mul_right (v (k + 1))
        (Nat.le_sub_one_of_lt hex.choose_spec.choose_spec.1)
      have hur := hex.choose_spec.choose_spec.2; dsimp [frobThreshSeq] at hN; omega
    obtain ⟨ih_sum, ih_bound⟩ := ih hv_le
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) (dvd_mul_left _ _) hu_ge
    refine ⟨?_, fun m ↦ ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
      change (∑ x : Fin (k + 1), frobExponents v k (hex.choose * cumGcdSeq v k) x * v x) +
        hex.choose_spec.choose * v (k + 1) = N
      rw [ih_sum, hex.choose_spec.choose_spec.2]
    · refine Fin.lastCases ?_ (fun m' ↦ ?_) m
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.val_last]
        exact hex.choose_spec.choose_spec.1
      · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]; exact ih_bound m'

private theorem frobExponents_scale {v : ℕ → ℕ} {c k N : ℕ} (hc : 0 < c)
    (hv : ∀ j ≤ k, 0 < v j) (hstep : ∀ j, j + 1 < k → jumpRatioSeq v j * v (j + 1) < v (j + 2))
    (hdvd : cumGcdSeq v k ∣ N) (hN : frobThreshSeq v k ≤ N) :
    frobExponents (fun j ↦ c * v j) k (c * N) = frobExponents v k N := by
  have hcum (j : ℕ) : cumGcdSeq (fun i ↦ c * v i) j = c * cumGcdSeq v j := by
    induction j with | zero => rfl | succ j ih => simp [cumGcdSeq, ih, Nat.gcd_mul_left]
  have hjump (j : ℕ) : jumpRatioSeq (fun i ↦ c * v i) j = jumpRatioSeq v j := by
    simp [jumpRatioSeq, hcum, Nat.mul_div_mul_left _ _ hc]
  induction k generalizing N with
  | zero => ext j; simp [frobExponents, Nat.mul_div_mul_left _ _ hc]
  | succ k ih =>
    have hv_le : ∀ j ≤ k, 0 < v j := fun j hj ↦ hv j (Nat.le_succ_of_le hj)
    have ha : 0 < cumGcdSeq v k := cumGcdSeq_pos hv_le
    have hex1 : ∃ u r : ℕ, r < jumpRatioSeq v k ∧ u * cumGcdSeq v k + r * v (k + 1) = N :=
      exists_bezout_rem (cumGcdSeq v k) (v (k + 1)) N ha hdvd (le_trans (Nat.le_add_left _ _) hN)
    have hdvd2 : cumGcdSeq (fun i ↦ c * v i) (k + 1) ∣ c * N := by
      rw [hcum]; exact mul_dvd_mul_left c hdvd
    have hN2 : (jumpRatioSeq (fun i ↦ c * v i) k - 1) * (c * v (k + 1)) ≤ c * N := by
      rw [hjump]; calc (jumpRatioSeq v k - 1) * (c * v (k + 1))
          = c * ((jumpRatioSeq v k - 1) * v (k + 1)) := by ring
        _ ≤ c * N := Nat.mul_le_mul_left c (le_trans (Nat.le_add_left _ _) hN)
    have hex2 : ∃ u r : ℕ, r < jumpRatioSeq (fun i ↦ c * v i) k ∧
        u * cumGcdSeq (fun i ↦ c * v i) k + r * (c * v (k + 1)) = c * N :=
      exists_bezout_rem (cumGcdSeq (fun i ↦ c * v i) k) (c * v (k + 1)) (c * N)
        (by rw [hcum]; exact Nat.mul_pos hc ha) hdvd2 hN2
    let u₂ := hex2.choose; let r₂ := hex2.choose_spec.choose
    have h2_spec := hex2.choose_spec.choose_spec
    have hr2_lt : r₂ < jumpRatioSeq v k := hjump k ▸ h2_spec.1
    have h2_eq : u₂ * cumGcdSeq v k + r₂ * v (k + 1) = N := by
      refine Nat.eq_of_mul_eq_mul_left hc ?_
      calc c * (u₂ * cumGcdSeq v k + r₂ * v (k + 1))
          = u₂ * (c * cumGcdSeq v k) + r₂ * (c * v (k + 1)) := by ring
        _ = u₂ * cumGcdSeq (fun i ↦ c * v i) k + r₂ * (c * v (k + 1)) := by rw [hcum]
        _ = c * N := h2_spec.2
    have huniq := bezout_rem_unique ha hr2_lt hex1.choose_spec.choose_spec.1
      h2_eq hex1.choose_spec.choose_spec.2
    have hu_ge : frobThreshSeq v k ≤ hex1.choose * cumGcdSeq v k := by
      have hrb := Nat.mul_le_mul_right (v (k + 1))
        (Nat.le_sub_one_of_lt hex1.choose_spec.choose_spec.1)
      have h1 := hex1.choose_spec.choose_spec.2; dsimp [frobThreshSeq] at hN; omega
    have hsnoc : Fin.snoc (α := fun _ ↦ ℕ)
          (frobExponents (fun j ↦ c * v j) k (u₂ * cumGcdSeq (fun i ↦ c * v i) k)) r₂ =
        Fin.snoc (α := fun _ ↦ ℕ)
          (frobExponents v k (hex1.choose * cumGcdSeq v k)) hex1.choose_spec.choose := by
      rw [hcum, huniq.1, huniq.2, mul_left_comm,
        ih hv_le (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) (dvd_mul_left _ _) hu_ge]
    simpa only [frobExponents, dite_eq_left hex2, dite_eq_left hex1] using hsnoc

end ArithmeticRecurrence

section IteratedPencilDef

open AnalyticBranch

/-- Rational exponent ratio `p / q` of an active iterated pencil step, or `infty` once the
pencil terminates on the branch prime. -/
inductive PencilRatio : Type
  | rat (p q : ℕ) : PencilRatio
  | infty : PencilRatio
  deriving DecidableEq, Repr

/-- Rational slope `q / p` associated to a pencil ratio (totalized to `0` at `infty`). -/
def PencilRatio.slope : PencilRatio → ℚ
  | .rat p q => (q : ℚ) / (p : ℚ)
  | .infty => 0

/-- Evaluates `PencilRatio.slope` on `.rat p q`. -/
@[simp, grind =]
theorem PencilRatio.slope_rat (p q : ℕ) : (PencilRatio.rat p q).slope = (q : ℚ) / (p : ℚ) := rfl

/-- Evaluates `PencilRatio.slope` on `.infty`. -/
@[simp, grind =]
theorem PencilRatio.slope_infty : PencilRatio.infty.slope = 0 := rfl

/-- One step of the iterated pencil algorithm on a local `ℂ`-algebra `A`. -/
structure IteratedPencilStep (A : Type*) where
  /-- Auxiliary monomial element `f_i` matching the valuation of `g_i^{d_i}`. -/
  f : A
  /-- Current pencil element `g_i`. -/
  g : A
  /-- Reduced exponent ratio `p_i / q_i` (or `infty` once terminated). -/
  ratio : PencilRatio
  /-- Unique elevation coefficient `a_i ∈ ℂ` (or `0` once terminated). -/
  coeff : ℂ
  /-- Next pencil element `g_{i+1}` (or `0` once terminated). -/
  next : A

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A]

/-- Initial step of the iterated pencil algorithm from `(f, g)` along `γ`. -/
noncomputable def mkInitialPencilStep (γ : AnalyticBranch A) (f g : A) :
    IteratedPencilStep A :=
  @dite (IteratedPencilStep A)
    (0 < γ.interMult f ∧ γ.interMult f ≤ γ.interMult g ∧ γ.interMult g < ⊤)
    (Classical.propDecidable _)
    (fun _ ↦
      let m := γ.natInterMult f; let n := γ.natInterMult g; let d := Nat.gcd m n
      let a := pencilElevatedCoeff γ f g
      { f := f, g := g, ratio := PencilRatio.rat (m / d) (n / d), coeff := a
        next := g ^ (m / d) - algebraMap ℂ A a * f ^ (n / d) })
    (fun _ ↦ { f := f, g := g, ratio := PencilRatio.infty, coeff := 0, next := 0 })

/-- Inductive step constructing the `(n + 1)`-st iterated pencil step from the prefix of length
`n + 1`. -/
noncomputable def mkSuccPencilStep (γ : AnalyticBranch A) (f : A)
    {n : ℕ} (prev : Fin (n + 1) → IteratedPencilStep A) : IteratedPencilStep A :=
  let last := prev (Fin.last n); let gNext := last.next
  @dite (IteratedPencilStep A) (last.ratio ≠ PencilRatio.infty ∧ γ.interMult gNext < ⊤)
    (Classical.propDecidable _)
    (fun _ ↦
      let elems : Fin (n + 2) → A := Fin.cases f (fun j : Fin (n + 1) ↦ (prev j).g)
      let allElems : Fin (n + 3) → A := Fin.snoc elems gNext
      let v : ℕ → ℕ := fun j ↦ if hj : j < n + 3 then γ.natInterMult (allElems ⟨j, hj⟩) else 0
      let dCurr := cumGcdSeq v (n + 1) / cumGcdSeq v (n + 2)
      let α := frobExponents v (n + 1) (dCurr * v (n + 2))
      let fNext : A := ∏ j : Fin (n + 2), (elems j) ^ (α j)
      let a := pencilElevatedCoeff γ fNext gNext
      { f := fNext, g := gNext, ratio := PencilRatio.rat dCurr (v (n + 2) / cumGcdSeq v (n + 2))
        coeff := a, next := gNext ^ dCurr - algebraMap ℂ A a * fNext })
    (fun _ ↦ { f := 0, g := gNext, ratio := PencilRatio.infty, coeff := 0, next := 0 })

/-- Prefix of length `n + 1` of the iterated pencil sequence starting from `(f, g)` along `γ`. -/
noncomputable def iteratedPencilPrefix (γ : AnalyticBranch A) (f g : A) :
    (n : ℕ) → (Fin (n + 1) → IteratedPencilStep A)
  | 0 => ![mkInitialPencilStep γ f g]
  | n + 1 => let prev := iteratedPencilPrefix γ f g n; Fin.snoc prev (mkSuccPencilStep γ f prev)

/-- Definitional equation for `iteratedPencilPrefix` at `0`. -/
@[simp] theorem iteratedPencilPrefix_zero (γ : AnalyticBranch A) (f g : A) :
    iteratedPencilPrefix γ f g 0 = ![mkInitialPencilStep γ f g] := rfl

/-- Definitional equation for `iteratedPencilPrefix` at `n + 1`. -/
@[simp] theorem iteratedPencilPrefix_succ (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    iteratedPencilPrefix γ f g (n + 1) =
      let prev := iteratedPencilPrefix γ f g n
      Fin.snoc prev (mkSuccPencilStep γ f prev) := rfl

/-- Prefix consistency of `iteratedPencilPrefix` for `i ≤ n`. -/
theorem iteratedPencilPrefix_eq_of_le (γ : AnalyticBranch A) (f g : A) {i n : ℕ} (hin : i ≤ n) :
    iteratedPencilPrefix γ f g n ⟨i, Nat.lt_succ_of_le hin⟩ =
      iteratedPencilPrefix γ f g i (Fin.last i) := by
  induction n with
  | zero => have hi0 : i = 0 := Nat.eq_zero_of_le_zero hin; subst hi0; rfl
  | succ n ih =>
    rcases Nat.of_le_succ hin with hle | rfl
    · have hcast : (⟨i, Nat.lt_succ_of_le hin⟩ : Fin (n + 2)) =
          Fin.castSucc ⟨i, Nat.lt_succ_of_le hle⟩ := rfl
      rw [iteratedPencilPrefix_succ, hcast, Fin.snoc_castSucc]; exact ih hle
    · rfl

/-- The `n`-th step of the iterated pencil algorithm starting from `(f, g)` along `γ`. -/
noncomputable def iteratedPencilSeq (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    IteratedPencilStep A := iteratedPencilPrefix γ f g n (Fin.last n)

/-- Definitional unfolding of `iteratedPencilSeq`. -/
theorem iteratedPencilSeq_def (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    iteratedPencilSeq γ f g n = iteratedPencilPrefix γ f g n (Fin.last n) := rfl

/-- At step `0`, `(iteratedPencilSeq γ f g 0).f = f`. -/
@[simp, grind =] theorem iteratedPencilSeq_zero_f (γ : AnalyticBranch A) (f g : A) :
    (iteratedPencilSeq γ f g 0).f = f := by
  rw [iteratedPencilSeq_def, iteratedPencilPrefix_zero]; dsimp [mkInitialPencilStep]
  split_ifs <;> rfl

/-- At step `0`, `(iteratedPencilSeq γ f g 0).g = g`. -/
@[simp, grind =] theorem iteratedPencilSeq_zero_g (γ : AnalyticBranch A) (f g : A) :
    (iteratedPencilSeq γ f g 0).g = g := by
  rw [iteratedPencilSeq_def, iteratedPencilPrefix_zero]; dsimp [mkInitialPencilStep]
  split_ifs <;> rfl

/-- At step `n + 1`, `(iteratedPencilSeq γ f g (n + 1)).g = (iteratedPencilSeq γ f g n).next`. -/
@[simp, grind =] theorem iteratedPencilSeq_succ_g (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    (iteratedPencilSeq γ f g (n + 1)).g = (iteratedPencilSeq γ f g n).next := by
  rw [iteratedPencilSeq_def, iteratedPencilPrefix_succ, Fin.snoc_last]; dsimp [mkSuccPencilStep]
  split_ifs <;> rfl

/-- The `ℤ`-indexed sequence of pencil elements `{g_i}_{i ≥ -1}`, with `g_{-1} = f` and
`g_n = (iteratedPencilSeq γ f g n).g` for `n : ℕ` (totalized to `0` for `i < -1`). -/
noncomputable def pencilElem (γ : AnalyticBranch A) (f g : A) : ℤ → A
  | Int.ofNat n => (iteratedPencilSeq γ f g n).g
  | Int.negSucc 0 => f
  | Int.negSucc (_ + 1) => 0

/-- `pencilElem γ f g (-1) = f`. -/
@[simp, grind =] theorem pencilElem_neg_one (γ : AnalyticBranch A) (f g : A) :
    pencilElem γ f g (-1) = f := rfl

/-- For `n : ℕ`, `pencilElem γ f g (n : ℕ) = (iteratedPencilSeq γ f g n).g`. -/
@[simp, grind =] theorem pencilElem_ofNat (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    pencilElem γ f g (n : ℕ) = (iteratedPencilSeq γ f g n).g := rfl

/-- `pencilElem γ f g 0 = g`. -/
@[simp, grind =] theorem pencilElem_zero (γ : AnalyticBranch A) (f g : A) :
    pencilElem γ f g 0 = g := iteratedPencilSeq_zero_g γ f g

/-- The value sequence `{m_i}_{i ≥ -1}` given by `m_i = γ.natInterMult (pencilElem γ f g i)`. -/
noncomputable def pencilValueSeq (γ : AnalyticBranch A) (f g : A) (i : ℤ) : ℕ :=
  γ.natInterMult (pencilElem γ f g i)

/-- Definitional unfolding of `pencilValueSeq`. -/
theorem pencilValueSeq_def (γ : AnalyticBranch A) (f g : A) (i : ℤ) :
    pencilValueSeq γ f g i = γ.natInterMult (pencilElem γ f g i) := rfl

/-- `pencilValueSeq γ f g (-1) = γ.natInterMult f`. -/
@[simp, grind =] theorem pencilValueSeq_neg_one (γ : AnalyticBranch A) (f g : A) :
    pencilValueSeq γ f g (-1) = γ.natInterMult f := rfl

/-- `pencilValueSeq γ f g 0 = γ.natInterMult g`. -/
@[simp, grind =] theorem pencilValueSeq_zero (γ : AnalyticBranch A) (f g : A) :
    pencilValueSeq γ f g 0 = γ.natInterMult g := by rw [pencilValueSeq_def, pencilElem_zero]

/-- The auxiliary valuation sequence `{\widetilde{m}_i}_{i ≥ -1}` given by `γ.natInterMult f` at
`-1` and `γ.natInterMult (iteratedPencilSeq γ f g n).f` at `n : ℕ`. -/
noncomputable def pencilCharSeq (γ : AnalyticBranch A) (f g : A) : ℤ → ℕ
  | Int.ofNat n => γ.natInterMult (iteratedPencilSeq γ f g n).f
  | Int.negSucc 0 => γ.natInterMult f
  | Int.negSucc (_ + 1) => 0

/-- `pencilCharSeq γ f g (-1) = γ.natInterMult f`. -/
@[simp, grind =] theorem pencilCharSeq_neg_one (γ : AnalyticBranch A) (f g : A) :
    pencilCharSeq γ f g (-1) = γ.natInterMult f := rfl

/-- For `n : ℕ`, `pencilCharSeq γ f g n = γ.natInterMult (iteratedPencilSeq γ f g n).f`. -/
@[simp, grind =] theorem pencilCharSeq_ofNat (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    pencilCharSeq γ f g (n : ℕ) = γ.natInterMult (iteratedPencilSeq γ f g n).f := rfl

/-- Auxiliary `ℕ`-indexed cumulative greatest common divisor sequence for `pencilCumGcd`. -/
noncomputable def pencilCumGcdNat (γ : AnalyticBranch A) (f g : A) : ℕ → ℕ
  | 0 => Nat.gcd (pencilValueSeq γ f g (-1)) (pencilValueSeq γ f g 0)
  | n + 1 => Nat.gcd (pencilCumGcdNat γ f g n) (pencilValueSeq γ f g ((n + 1 : ℕ) : ℤ))

/-- The cumulative greatest common divisor sequence `{e_i}_{i ≥ -1}` with `e_{-1} = m_{-1}` and
`e_n = Nat.gcd e_{n-1} m_n` for `n : ℕ`. -/
noncomputable def pencilCumGcd (γ : AnalyticBranch A) (f g : A) : ℤ → ℕ
  | Int.ofNat n => pencilCumGcdNat γ f g n
  | Int.negSucc 0 => pencilValueSeq γ f g (-1)
  | Int.negSucc (_ + 1) => 0

/-- `pencilCumGcd γ f g (-1) = pencilValueSeq γ f g (-1)`. -/
@[simp, grind =] theorem pencilCumGcd_neg_one (γ : AnalyticBranch A) (f g : A) :
    pencilCumGcd γ f g (-1) = pencilValueSeq γ f g (-1) := rfl

/-- `pencilCumGcd γ f g 0 = Nat.gcd (pencilValueSeq γ f g (-1)) (pencilValueSeq γ f g 0)`. -/
@[simp, grind =] theorem pencilCumGcd_zero (γ : AnalyticBranch A) (f g : A) :
    pencilCumGcd γ f g 0 = Nat.gcd (pencilValueSeq γ f g (-1)) (pencilValueSeq γ f g 0) := rfl

/-- `pencilCumGcd γ f g (0 : ℕ) = Nat.gcd (pencilValueSeq γ f g (-1)) (pencilValueSeq γ f g 0)`.
-/
@[simp, grind =] theorem pencilCumGcd_ofNat_zero (γ : AnalyticBranch A) (f g : A) :
    pencilCumGcd γ f g ((0 : ℕ) : ℤ) =
      Nat.gcd (pencilValueSeq γ f g (-1)) (pencilValueSeq γ f g 0) := rfl

/-- For `n : ℕ`, `pencilCumGcd γ f g (n + 1)` is the gcd of `pencilCumGcd γ f g n` and
`pencilValueSeq γ f g (n + 1)`. -/
theorem pencilCumGcd_ofNat_succ (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    pencilCumGcd γ f g ((n + 1 : ℕ) : ℤ) =
      Nat.gcd (pencilCumGcd γ f g (n : ℤ)) (pencilValueSeq γ f g ((n + 1 : ℕ) : ℤ)) := rfl

/-- The jump ratio sequence `{d_i}_{i ≥ 0}` defined by `d_i = e_{i-1} / e_i`. -/
noncomputable def pencilJumpRatio (γ : AnalyticBranch A) (f g : A) (i : ℕ) : ℕ :=
  pencilCumGcd γ f g ((i : ℤ) - 1) / pencilCumGcd γ f g (i : ℤ)

/-- Definitional unfolding of `pencilJumpRatio`. -/
theorem pencilJumpRatio_def (γ : AnalyticBranch A) (f g : A) (i : ℕ) :
    pencilJumpRatio γ f g i = pencilCumGcd γ f g ((i : ℤ) - 1) / pencilCumGcd γ f g (i : ℤ) := rfl

end IteratedPencilDef

section ActiveStepInvariants

open AnalyticBranch

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A]

private theorem int_natCast_succ_sub_one (n : ℕ) : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Additivity of `γ.interMult` over finite products of powers. -/
theorem interMult_finset_prod {ι : Type*} (γ : AnalyticBranch A) (s : Finset ι)
    (u : ι → A) (e : ι → ℕ) :
    γ.interMult (∏ j ∈ s, u j ^ e j) = ∑ j ∈ s, (e j : ℕ∞) * γ.interMult (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, γ.interMult_mul, γ.interMult_pow, nsmul_eq_mul, ih,
      Finset.sum_insert ha]

/-- Positivity of `γ.natInterMult h` when `0 < γ.interMult h < ⊤`. -/
theorem natInterMult_pos_of_pos (γ : AnalyticBranch A) {h : A}
    (h0 : 0 < γ.interMult h) (htop : γ.interMult h < ⊤) : 0 < γ.natInterMult h := by
  rw [← Nat.cast_lt (α := ℕ∞), Nat.cast_zero,
    γ.natCast_natInterMult (γ.interMult_eq_top_iff.not.mp htop.ne)]
  exact h0

/-- `ℕ`-indexed shift of `pencilValueSeq` starting at `m_{-1}`. -/
noncomputable def stepValSeq (γ : AnalyticBranch A) (f g : A) (j : ℕ) : ℕ :=
  match j with | 0 => pencilValueSeq γ f g (-1) | n + 1 => pencilValueSeq γ f g (n : ℤ)

private theorem cumGcdSeq_stepValSeq (γ : AnalyticBranch A) (f g : A) (k : ℕ) :
    cumGcdSeq (stepValSeq γ f g) k = pencilCumGcd γ f g ((k : ℤ) - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change Nat.gcd (cumGcdSeq (stepValSeq γ f g) (k + 1))
        (pencilValueSeq γ f g ((k + 1 : ℕ) : ℤ)) = _
      rw [ih, int_natCast_succ_sub_one, int_natCast_succ_sub_one, pencilCumGcd_ofNat_succ]

private theorem jumpRatioSeq_stepValSeq (γ : AnalyticBranch A) (f g : A) (k : ℕ) :
    jumpRatioSeq (stepValSeq γ f g) k = pencilJumpRatio γ f g k := by
  rw [jumpRatioSeq, pencilJumpRatio_def, cumGcdSeq_stepValSeq, cumGcdSeq_stepValSeq,
    int_natCast_succ_sub_one]

/-- Divisibility `e_n ∣ m_n`. -/
theorem pencilCumGcd_dvd_value (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    pencilCumGcd γ f g (n : ℤ) ∣ pencilValueSeq γ f g (n : ℤ) := by
  cases n with
  | zero => rw [pencilCumGcd_ofNat_zero]; exact Nat.gcd_dvd_right _ _
  | succ k => rw [pencilCumGcd_ofNat_succ]; exact Nat.gcd_dvd_right _ _

/-- Divisibility `e_n ∣ e_{n-1}`. -/
theorem pencilCumGcd_dvd_prev (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    pencilCumGcd γ f g (n : ℤ) ∣ pencilCumGcd γ f g ((n : ℤ) - 1) := by
  cases n with
  | zero => rw [pencilCumGcd_ofNat_zero]; exact Nat.gcd_dvd_left _ _
  | succ k => rw [int_natCast_succ_sub_one, pencilCumGcd_ofNat_succ]; exact Nat.gcd_dvd_left _ _

/-- Divisibility `e_{n-1} ∣ m_{-1}`. -/
theorem pencilCumGcd_dvd_neg_one (γ : AnalyticBranch A) (f g : A) (n : ℕ) :
    pencilCumGcd γ f g ((n : ℤ) - 1) ∣ pencilValueSeq γ f g (-1) := by
  induction n with
  | zero => exact dvd_rfl
  | succ k ih => rw [int_natCast_succ_sub_one]; exact dvd_trans (pencilCumGcd_dvd_prev γ f g k) ih

/-- Multiplicative relation `d_n * (m_{-1} / e_{n-1}) = m_{-1} / e_n`. -/
theorem pencilJumpRatio_mul_deg (γ : AnalyticBranch A) (f g : A) (n : ℕ)
    (he : 0 < pencilCumGcd γ f g (n : ℤ)) :
    pencilJumpRatio γ f g n *
        (pencilValueSeq γ f g (-1) / pencilCumGcd γ f g ((n : ℤ) - 1)) =
      pencilValueSeq γ f g (-1) / pencilCumGcd γ f g (n : ℤ) := by
  refine Nat.eq_of_mul_eq_mul_right he ?_
  calc pencilJumpRatio γ f g n * (pencilValueSeq γ f g (-1) / pencilCumGcd γ f g ((n : ℤ) - 1)) *
        pencilCumGcd γ f g (n : ℤ)
      = ((pencilCumGcd γ f g ((n : ℤ) - 1) / pencilCumGcd γ f g (n : ℤ)) *
          pencilCumGcd γ f g (n : ℤ)) *
          (pencilValueSeq γ f g (-1) / pencilCumGcd γ f g ((n : ℤ) - 1)) := by
        rw [pencilJumpRatio_def]; ring
    _ = (pencilValueSeq γ f g (-1) / pencilCumGcd γ f g ((n : ℤ) - 1)) *
          pencilCumGcd γ f g ((n : ℤ) - 1) := by
        rw [Nat.div_mul_cancel (pencilCumGcd_dvd_prev γ f g n), mul_comm]
    _ = (pencilValueSeq γ f g (-1) / pencilCumGcd γ f g (n : ℤ)) *
          pencilCumGcd γ f g (n : ℤ) := by
        rw [Nat.div_mul_cancel (pencilCumGcd_dvd_neg_one γ f g n), Nat.div_mul_cancel
          (dvd_trans (pencilCumGcd_dvd_prev γ f g n) (pencilCumGcd_dvd_neg_one γ f g n))]

/-- Explicit formula for `iteratedPencilSeq γ f g 0` on active inputs. -/
theorem iteratedPencilSeq_zero_of_active (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) :
    let m := γ.natInterMult f; let n := γ.natInterMult g; let d := Nat.gcd m n
    let a := pencilElevatedCoeff γ f g
    iteratedPencilSeq γ f g 0 =
      { f := f, g := g, ratio := PencilRatio.rat (m / d) (n / d), coeff := a
        next := g ^ (m / d) - algebraMap ℂ A a * f ^ (n / d) } := by
  have hcond : 0 < γ.interMult f ∧ γ.interMult f ≤ γ.interMult g ∧ γ.interMult g < ⊤ :=
    ⟨hf0, hfg, hg_top⟩
  rw [iteratedPencilSeq_def, iteratedPencilPrefix_zero]
  change mkInitialPencilStep γ f g = _
  rw [mkInitialPencilStep, dite_eq_left hcond]

/-- Explicit recursive step formula for `iteratedPencilSeq γ f g (n + 1)`. -/
theorem iteratedPencilSeq_succ_of_active (γ : AnalyticBranch A) (f g : A) (n : ℕ)
    (hact : (iteratedPencilSeq γ f g n).ratio ≠ PencilRatio.infty)
    (htop : γ.interMult (iteratedPencilSeq γ f g n).next < ⊤) :
    let prev := iteratedPencilPrefix γ f g n
    let elems : Fin (n + 2) → A := Fin.cases f (fun j : Fin (n + 1) ↦ (prev j).g)
    let allElems : Fin (n + 3) → A := Fin.snoc elems (iteratedPencilSeq γ f g n).next
    let v : ℕ → ℕ := fun j ↦ if hj : j < n + 3 then γ.natInterMult (allElems ⟨j, hj⟩) else 0
    let dCurr := cumGcdSeq v (n + 1) / cumGcdSeq v (n + 2)
    let qCurr := v (n + 2) / cumGcdSeq v (n + 2)
    let α := frobExponents v (n + 1) (dCurr * v (n + 2))
    let fNext : A := ∏ j : Fin (n + 2), (elems j) ^ (α j)
    let gNext := (iteratedPencilSeq γ f g n).next
    let a := pencilElevatedCoeff γ fNext gNext
    iteratedPencilSeq γ f g (n + 1) =
      { f := fNext, g := gNext, ratio := PencilRatio.rat dCurr qCurr, coeff := a
        next := gNext ^ dCurr - algebraMap ℂ A a * fNext } := by
  have hcond : (iteratedPencilPrefix γ f g n (Fin.last n)).ratio ≠ PencilRatio.infty ∧
      γ.interMult (iteratedPencilPrefix γ f g n (Fin.last n)).next < ⊤ := ⟨hact, htop⟩
  rw [iteratedPencilSeq_def γ f g (n + 1), iteratedPencilPrefix_succ, Fin.snoc_last,
    mkSuccPencilStep, dite_eq_left hcond]; rfl

/-- Inductive invariants maintained at every active step `n` of the iterated pencil sequence. -/
structure ActivePencilInv (γ : AnalyticBranch A) (f g : A) (n : ℕ) : Prop where
  /-- Step `n` has not terminated. -/
  active : (iteratedPencilSeq γ f g n).ratio ≠ PencilRatio.infty
  /-- `0 < γ.interMult f_n`. -/
  f_pos : 0 < γ.interMult (iteratedPencilSeq γ f g n).f
  /-- `γ.interMult f_n < ⊤`. -/
  f_lt_top : γ.interMult (iteratedPencilSeq γ f g n).f < ⊤
  /-- `0 < γ.interMult g_n`. -/
  g_pos : 0 < γ.interMult (iteratedPencilSeq γ f g n).g
  /-- `γ.interMult g_n < ⊤`. -/
  g_lt_top : γ.interMult (iteratedPencilSeq γ f g n).g < ⊤
  /-- Reduced ratio formula at step `n`. -/
  p_eq :
    let d := pencilJumpRatio γ f g n
    let q := pencilValueSeq γ f g (n : ℤ) / pencilCumGcd γ f g (n : ℤ)
    (iteratedPencilSeq γ f g n).ratio = PencilRatio.rat d q
  /-- Valuation of `f_n` along `γ`. -/
  f_val_eq :
    γ.natInterMult (iteratedPencilSeq γ f g n).f =
      if n = 0 then pencilValueSeq γ f g (-1)
      else pencilJumpRatio γ f g n * pencilValueSeq γ f g (n : ℤ)
  /-- Elevation formula for `next` at step `n`. -/
  next_eq :
    let d := pencilJumpRatio γ f g n
    let q := if n = 0 then pencilValueSeq γ f g 0 / pencilCumGcd γ f g 0 else 1
    (iteratedPencilSeq γ f g n).next =
      (iteratedPencilSeq γ f g n).g ^ d -
        algebraMap ℂ A (iteratedPencilSeq γ f g n).coeff * (iteratedPencilSeq γ f g n).f ^ q
  /-- Strict multiplicity jump `d_n * m_n < γ.interMult g_{n+1}`. -/
  next_gt :
    ((pencilJumpRatio γ f g n * pencilValueSeq γ f g (n : ℤ) : ℕ) : ℕ∞) <
      γ.interMult (iteratedPencilSeq γ f g n).next

/-- Positivity of `m_n` at any active step `n`. -/
theorem pencilValueSeq_pos_of_active (γ : AnalyticBranch A) {f g : A} {n : ℕ}
    (hn : ActivePencilInv γ f g n) : 0 < pencilValueSeq γ f g (n : ℤ) :=
  natInterMult_pos_of_pos γ hn.g_pos hn.g_lt_top

/-- Positivity of `e_n` at any active step `n`. -/
theorem pencilCumGcd_pos_of_active (γ : AnalyticBranch A) {f g : A} {n : ℕ}
    (hn : ActivePencilInv γ f g n) : 0 < pencilCumGcd γ f g (n : ℤ) :=
  Nat.pos_of_dvd_of_pos (pencilCumGcd_dvd_value γ f g n) (pencilValueSeq_pos_of_active γ hn)

/-- Positivity of the jump ratio `d_n` at any active step `n`. -/
theorem pencilJumpRatio_pos_of_active (γ : AnalyticBranch A) {f g : A} {n : ℕ}
    (hn : ActivePencilInv γ f g n) : 0 < pencilJumpRatio γ f g n := by
  have he := pencilCumGcd_pos_of_active γ hn
  have he_prev : 0 < pencilCumGcd γ f g ((n : ℤ) - 1) := by
    refine Nat.pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hf_nat := natInterMult_pos_of_pos γ hn.f_pos hn.f_lt_top
    rw [hn.f_val_eq] at hf_nat
    cases n with
    | zero => simp [pencilCumGcd_neg_one] at h0; simp [h0] at hf_nat
    | succ k => simp at h0; simp [pencilJumpRatio_def, h0] at hf_nat
  exact Nat.div_pos (Nat.le_of_dvd he_prev (pencilCumGcd_dvd_prev γ f g n)) he

/-- Coprimality of `d_n` and `m_n / e_n` at any active step `n`. -/
theorem pencilJumpRatio_coprime (γ : AnalyticBranch A) (f g : A) (n : ℕ)
    (hn : ActivePencilInv γ f g n) :
    Nat.Coprime (pencilJumpRatio γ f g n)
      (pencilValueSeq γ f g (n : ℤ) / pencilCumGcd γ f g (n : ℤ)) := by
  have he := pencilCumGcd_pos_of_active γ hn
  rw [pencilJumpRatio_def]
  cases n with
  | zero => rw [pencilCumGcd_ofNat_zero] at he ⊢; exact Nat.coprime_div_gcd_div_gcd he
  | succ k =>
    rw [int_natCast_succ_sub_one]; rw [pencilCumGcd_ofNat_succ] at he ⊢
    exact Nat.coprime_div_gcd_div_gcd he

/-- Bounded-digit Frobenius exponent specification along `stepValSeq`. -/
theorem frobExponents_stepValSeq_spec (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) {m : ℕ}
    (hact : ∀ j ≤ m, ActivePencilInv γ f g j) :
    let v := stepValSeq γ f g
    let N := pencilJumpRatio γ f g m * pencilValueSeq γ f g (m : ℤ)
    (∑ j : Fin (m + 1), frobExponents v m N j * v j) = N ∧
      (∀ r : Fin m, frobExponents v m N r.succ < pencilJumpRatio γ f g r) ∧
      ∀ {c : ℕ}, 0 < c → frobExponents (fun j ↦ c * v j) m (c * N) = frobExponents v m N := by
  intro v N
  have hv_pos (j : ℕ) (hj : j ≤ m + 1) : 0 < v j := by
    cases j with
    | zero => exact natInterMult_pos_of_pos γ hf0 (lt_of_le_of_lt hfg hg_top)
    | succ k => exact pencilValueSeq_pos_of_active γ (hact k (Nat.le_of_succ_le_succ hj))
  have hstep_lt (j : ℕ) (hj : j < m) : jumpRatioSeq v j * v (j + 1) < v (j + 2) := by
    rw [jumpRatioSeq_stepValSeq]
    have hgt := (hact j (le_of_lt hj)).next_gt
    rw [← iteratedPencilSeq_succ_g, ← γ.natCast_natInterMult
      (γ.interMult_eq_top_iff.not.mp (hact (j + 1) (Nat.succ_le_of_lt hj)).g_lt_top.ne),
      Nat.cast_lt] at hgt
    exact hgt
  have hdvd_N : cumGcdSeq v m ∣ N := by
    dsimp [N]; rw [cumGcdSeq_stepValSeq, pencilJumpRatio_def]
    exact dvd_div_mul_self (pencilCumGcd_dvd_prev γ f g m) (pencilCumGcd_dvd_value γ f g m)
  have hN_ge : frobThreshSeq v m ≤ N :=
    le_trans (frobThreshSeq_lt hv_pos hstep_lt).le
      (Nat.le_mul_of_pos_left _ (pencilJumpRatio_pos_of_active γ (hact m le_rfl)))
  have hv_pos_m : ∀ j ≤ m, 0 < v j := fun j hj ↦ hv_pos j (Nat.le_succ_of_le hj)
  obtain ⟨hsum, hbound⟩ := frobExponents_spec hv_pos_m
    (fun j hj ↦ hstep_lt j (Nat.lt_of_succ_lt hj)) hdvd_N hN_ge
  exact ⟨hsum, fun r ↦ jumpRatioSeq_stepValSeq γ f g r ▸ hbound r,
    fun hc ↦ frobExponents_scale hc hv_pos_m
      (fun j hj ↦ hstep_lt j (Nat.lt_of_succ_lt hj)) hdvd_N hN_ge⟩

private theorem activePencilInv_zero (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) : ActivePencilInv γ f g 0 := by
  have h0 := iteratedPencilSeq_zero_of_active γ hf0 hfg hg_top; dsimp only at h0
  have hp0 : pencilJumpRatio γ f g 0 =
      γ.natInterMult f / Nat.gcd (γ.natInterMult f) (γ.natInterMult g) := by
    rw [pencilJumpRatio_def, Nat.cast_zero, zero_sub, pencilCumGcd_neg_one,
      pencilCumGcd_zero, pencilValueSeq_neg_one, pencilValueSeq_zero]
  have hq0 : pencilValueSeq γ f g ((0 : ℕ) : ℤ) / pencilCumGcd γ f g ((0 : ℕ) : ℤ) =
      γ.natInterMult g / Nat.gcd (γ.natInterMult f) (γ.natInterMult g) := by
    rw [Nat.cast_zero, pencilCumGcd_zero, pencilValueSeq_neg_one, pencilValueSeq_zero]
  refine
    { active := by rw [h0]; simp, f_pos := by rw [h0]; exact hf0
      f_lt_top := by rw [h0]; exact lt_of_le_of_lt hfg hg_top
      g_pos := by rw [h0]; exact lt_of_lt_of_le hf0 hfg, g_lt_top := by rw [h0]; exact hg_top
      p_eq := by rw [h0]; dsimp only; rw [hp0, hq0]
      f_val_eq := by rw [h0]; simp [pencilValueSeq_neg_one]
      next_eq := by
        rw [h0]; dsimp only
        simp only [↓reduceIte, hp0, pencilCumGcd_zero, pencilValueSeq_neg_one,
          pencilValueSeq_zero]
      next_gt := by
        have hlt := lt_interMult_pencilElevated γ hf0 hfg hg_top
        dsimp only at hlt; rw [h0, hp0, Nat.cast_zero, pencilValueSeq_zero]; exact hlt }

private theorem activePencilInv_succ (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) {n : ℕ}
    (hprev : ∀ j ≤ n, ActivePencilInv γ f g j)
    (hnext_top : γ.interMult (iteratedPencilSeq γ f g n).next < ⊤) :
    ActivePencilInv γ f g (n + 1) := by
  have hn := hprev n le_rfl
  let elems : Fin (n + 2) → A :=
    Fin.cases f (fun j : Fin (n + 1) ↦ (iteratedPencilPrefix γ f g n j).g)
  let allElems : Fin (n + 3) → A := Fin.snoc elems (iteratedPencilSeq γ f g n).next
  have helems_eq (j : Fin (n + 2)) : elems j = pencilElem γ f g ((j : ℤ) - 1) := by
    refine Fin.cases rfl (fun k : Fin (n + 1) ↦ ?_) j
    dsimp [elems]; rw [add_sub_cancel_right,
      iteratedPencilPrefix_eq_of_le γ f g (Nat.le_of_lt_succ k.2)]; rfl
  have hallElems_eq (j : Fin (n + 3)) : allElems j = pencilElem γ f g ((j : ℤ) - 1) := by
    refine Fin.lastCases ?_ (fun k : Fin (n + 2) ↦ ?_) j
    · dsimp [allElems]; rw [Fin.snoc_last]
      have hsub : ((n : ℤ) + 2 - 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [hsub, pencilElem_ofNat, iteratedPencilSeq_succ_g]
    · dsimp [allElems]; rw [Fin.snoc_castSucc]; exact helems_eq k
  let v : ℕ → ℕ := fun j ↦ if hj : j < n + 3 then γ.natInterMult (allElems ⟨j, hj⟩) else 0
  have hv_eq (j : ℕ) (hj : j < n + 3) : v j = stepValSeq γ f g j := by
    simp only [v, hj, ↓reduceDIte, hallElems_eq ⟨j, hj⟩]
    cases j with | zero => rfl | succ k => rw [int_natCast_succ_sub_one]; rfl
  have hcum_eq (j : ℕ) (hj : j ≤ n + 2) : cumGcdSeq v j = cumGcdSeq (stepValSeq γ f g) j := by
    induction j with
    | zero => exact hv_eq 0 (Nat.zero_lt_succ _)
    | succ j ih =>
      simp only [cumGcdSeq]; rw [ih (Nat.le_of_succ_le hj), hv_eq (j + 1) (Nat.lt_succ_of_le hj)]
  let dCurr := cumGcdSeq v (n + 1) / cumGcdSeq v (n + 2)
  let mCurr := v (n + 2); let N := dCurr * mCurr
  let α := frobExponents v (n + 1) N; let fNext : A := ∏ j : Fin (n + 2), (elems j) ^ (α j)
  have hstep_val :
      iteratedPencilSeq γ f g (n + 1) =
        { f := fNext, g := (iteratedPencilSeq γ f g n).next,
          ratio := PencilRatio.rat dCurr (v (n + 2) / cumGcdSeq v (n + 2)),
          coeff := pencilElevatedCoeff γ fNext (iteratedPencilSeq γ f g n).next,
          next := (iteratedPencilSeq γ f g n).next ^ dCurr -
            algebraMap ℂ A (pencilElevatedCoeff γ fNext (iteratedPencilSeq γ f g n).next) *
              fNext } :=
    iteratedPencilSeq_succ_of_active γ f g n hn.active hnext_top
  have hePrev_eq : cumGcdSeq v (n + 1) = pencilCumGcd γ f g (n : ℤ) := by
    rw [hcum_eq (n + 1) (Nat.le_succ _), cumGcdSeq_stepValSeq, int_natCast_succ_sub_one]
  have heCurr_eq : cumGcdSeq v (n + 2) = pencilCumGcd γ f g ((n + 1 : ℕ) : ℤ) := by
    rw [hcum_eq (n + 2) le_rfl, cumGcdSeq_stepValSeq, int_natCast_succ_sub_one]
  have hdCurr_eq : dCurr = pencilJumpRatio γ f g (n + 1) := by
    dsimp [dCurr]; rw [hePrev_eq, heCurr_eq, pencilJumpRatio_def, int_natCast_succ_sub_one]
  have hmCurr_eq : mCurr = pencilValueSeq γ f g ((n + 1 : ℕ) : ℤ) := by
    dsimp [mCurr]; rw [hv_eq (n + 2) (Nat.lt_succ_self (n + 2))]; rfl
  have hN_eq : N = pencilJumpRatio γ f g (n + 1) * pencilValueSeq γ f g ((n + 1 : ℕ) : ℤ) := by
    dsimp [N]; rw [hdCurr_eq, hmCurr_eq]; push_cast; rfl
  have hgNext_pos : 0 < γ.interMult (iteratedPencilSeq γ f g n).next :=
    lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) hn.next_gt
  have hmCurr_pos : 0 < mCurr := by
    rw [hmCurr_eq, pencilValueSeq_def, pencilElem_ofNat, iteratedPencilSeq_succ_g]
    exact natInterMult_pos_of_pos γ hgNext_pos hnext_top
  have hm_next : γ.natInterMult (iteratedPencilSeq γ f g n).next = mCurr := by
    rw [hmCurr_eq, pencilValueSeq_def, pencilElem_ofNat, iteratedPencilSeq_succ_g]
  have hdCurr_pos : 0 < dCurr := by
    dsimp [dCurr]; rw [hePrev_eq, heCurr_eq]; have hg := pencilCumGcd_pos_of_active γ hn
    have hgcd : 0 < Nat.gcd (pencilCumGcd γ f g (n : ℤ))
        (pencilValueSeq γ f g ((n + 1 : ℕ) : ℤ)) := Nat.gcd_pos_of_pos_left _ hg
    have hdvd : pencilCumGcd γ f g ((n + 1 : ℕ) : ℤ) ∣ pencilCumGcd γ f g (n : ℤ) := by
      rw [pencilCumGcd_ofNat_succ]; exact Nat.gcd_dvd_left _ _
    exact Nat.div_pos (Nat.le_of_dvd hg hdvd) (by rw [pencilCumGcd_ofNat_succ]; exact hgcd)
  have hα_sum : (∑ j : Fin (n + 2), α j * v j) = N := by
    have hv_pos (j : ℕ) (hj : j ≤ n + 1) : 0 < v j := by
      rw [hv_eq j (Nat.lt_succ_of_le (Nat.le_succ_of_le hj))]
      cases j with
      | zero => exact natInterMult_pos_of_pos γ hf0 (lt_of_le_of_lt hfg hg_top)
      | succ k => exact pencilValueSeq_pos_of_active γ (hprev k (Nat.le_of_succ_le_succ hj))
    have hstep_lt (j : ℕ) (hj : j + 1 < n + 1) : jumpRatioSeq v j * v (j + 1) < v (j + 2) := by
      have hj_le : j ≤ n := by omega
      have hjump_eq : jumpRatioSeq v j = pencilJumpRatio γ f g j := by
        simp only [jumpRatioSeq, hcum_eq j (by omega), hcum_eq (j + 1) (by omega),
          cumGcdSeq_stepValSeq, pencilJumpRatio_def, int_natCast_succ_sub_one]
      rw [hjump_eq, hv_eq (j + 1) (by omega), hv_eq (j + 2) (by omega)]
      have hgt := (hprev j hj_le).next_gt
      rw [← iteratedPencilSeq_succ_g, ← γ.natCast_natInterMult
        (γ.interMult_eq_top_iff.not.mp (hprev (j + 1) (Nat.le_of_lt_succ hj)).g_lt_top.ne),
        Nat.cast_lt] at hgt
      exact hgt
    have hdvd_N : cumGcdSeq v (n + 1) ∣ N :=
      dvd_div_mul_self (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hN_ge : frobThreshSeq v (n + 1) ≤ N := by
      have hv_pos2 (j : ℕ) (hj : j ≤ n + 2) : 0 < v j :=
        (Nat.of_le_succ hj).elim (hv_pos j) (fun heq ↦ heq ▸ hmCurr_pos)
      have hstep2 (j : ℕ) (hj : j < n + 1) : jumpRatioSeq v j * v (j + 1) < v (j + 2) := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact hstep_lt j (Nat.succ_lt_succ hlt)
        · rw [heq]
          have hjump_n : jumpRatioSeq v n = pencilJumpRatio γ f g n := by
            simp only [jumpRatioSeq, hcum_eq n (by omega), hcum_eq (n + 1) (by omega),
              cumGcdSeq_stepValSeq, pencilJumpRatio_def, int_natCast_succ_sub_one]
          rw [hjump_n, hv_eq (n + 1) (by omega), hv_eq (n + 2) (Nat.lt_succ_self (n + 2))]
          have hgt := hn.next_gt
          have hg_n1_top : γ.interMult (iteratedPencilSeq γ f g (n + 1)).g < ⊤ := by
            rw [iteratedPencilSeq_succ_g]; exact hnext_top
          rw [← iteratedPencilSeq_succ_g, ← γ.natCast_natInterMult
            (γ.interMult_eq_top_iff.not.mp hg_n1_top.ne), Nat.cast_lt] at hgt
          exact hgt
      exact le_trans (frobThreshSeq_lt hv_pos2 hstep2).le
        (Nat.le_mul_of_pos_left mCurr hdCurr_pos)
    exact (frobExponents_spec hv_pos hstep_lt hdvd_N hN_ge).1
  have helems_not (j : Fin (n + 2)) : elems j ∉ γ.branchPrime := by
    rw [helems_eq j, ← γ.interMult_eq_top_iff]
    refine Fin.cases (lt_of_le_of_lt hfg hg_top).ne (fun k : Fin (n + 1) ↦ ?_) j
    rw [Fin.val_succ, int_natCast_succ_sub_one, pencilElem_ofNat]
    exact (hprev k (Nat.le_of_lt_succ k.2)).g_lt_top.ne
  have hfNext_not : fNext ∉ γ.branchPrime := by
    intro hmem; rw [γ.mem_branchPrime_iff, map_prod] at hmem
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hmem; rw [map_pow] at hj0
    have hpow0 : ∀ {e : ℕ} {x : analyticGerms ℂ (0 : ℂ)}, x ^ e = 0 → x = 0 := by
      intro e x h
      induction e with
      | zero => simp at h
      | succ e ih => rw [pow_succ] at h; exact (mul_eq_zero.mp h).elim ih id
    exact helems_not j (γ.mem_branchPrime_iff.mpr (hpow0 hj0))
  have hfNext_nat : γ.natInterMult fNext = N := by
    have hcast_eq : (γ.natInterMult fNext : ℕ∞) = ((∑ j : Fin (n + 2), α j * v j : ℕ) : ℕ∞) := by
      rw [γ.natCast_natInterMult hfNext_not, interMult_finset_prod, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_mul, ← γ.natCast_natInterMult (helems_not j)]; congr 2
      have hj3 : (j : ℕ) < n + 3 := Nat.lt_succ_of_lt j.2
      have hall_j : allElems ⟨j, hj3⟩ = elems j := by
        have hcast : (⟨j, hj3⟩ : Fin (n + 3)) = Fin.castSucc j := rfl
        dsimp [allElems]; rw [hcast, Fin.snoc_castSucc]
      simp only [v, hj3, ↓reduceDIte, hall_j]
    exact (Nat.cast_inj.mp hcast_eq).trans hα_sum
  have hgcd_fn : Nat.gcd (γ.natInterMult fNext)
      (γ.natInterMult (iteratedPencilSeq γ f g n).next) = mCurr := by
    rw [hfNext_nat, hm_next]; exact Nat.gcd_eq_right (dvd_mul_left mCurr dCurr)
  have hfNext_pos : 0 < γ.interMult fNext := by
    rw [← γ.natCast_natInterMult hfNext_not, hfNext_nat, Nat.cast_pos]
    exact Nat.mul_pos hdCurr_pos hmCurr_pos
  have hfNext_lt_top : γ.interMult fNext < ⊤ :=
    lt_top_iff_ne_top.mpr (γ.interMult_eq_top_iff.not.mpr hfNext_not)
  refine
    { active := by rw [hstep_val]; simp
      f_pos := by rw [hstep_val]; exact hfNext_pos
      f_lt_top := by rw [hstep_val]; exact hfNext_lt_top
      g_pos := by rw [hstep_val]; exact hgNext_pos
      g_lt_top := by rw [hstep_val]; exact hnext_top
      p_eq := by
        rw [hstep_val]; dsimp only; dsimp only [mCurr] at hmCurr_eq
        rw [hdCurr_eq, heCurr_eq, hmCurr_eq]
      f_val_eq := by
        rw [hstep_val]; dsimp only; rw [ite_eq_right (Nat.succ_ne_zero n), hfNext_nat, hN_eq]
      next_eq := by
        rw [hstep_val]; dsimp only; rw [ite_eq_right (Nat.succ_ne_zero n), pow_one, hdCurr_eq]
      next_gt := by
        have hspec :=
          (pencilElevatedCoeff_spec_of_pos γ hfNext_pos hfNext_lt_top hgNext_pos hnext_top).2.1
        have hp_fn : γ.natInterMult fNext /
            Nat.gcd (γ.natInterMult fNext) (γ.natInterMult (iteratedPencilSeq γ f g n).next) =
              dCurr := by
          rw [hfNext_nat, hm_next, Nat.gcd_eq_right (dvd_mul_left mCurr dCurr)]
          exact Nat.mul_div_cancel dCurr hmCurr_pos
        have hq_fn : γ.natInterMult (iteratedPencilSeq γ f g n).next /
            Nat.gcd (γ.natInterMult fNext) (γ.natInterMult (iteratedPencilSeq γ f g n).next) =
              1 := by rw [hgcd_fn, hm_next]; exact Nat.div_self hmCurr_pos
        rw [hp_fn, hq_fn, pow_one, hm_next, hmCurr_eq, hdCurr_eq] at hspec
        rw [hstep_val]; dsimp only; rw [hdCurr_eq]; exact hspec }

/-- Non-termination at step `n` implies `ActivePencilInv` for all `j ≤ n`. -/
theorem activePencilInv_of_ne_infty (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) {n : ℕ}
    (hne : (iteratedPencilSeq γ f g n).ratio ≠ PencilRatio.infty) :
    ∀ j ≤ n, ActivePencilInv γ f g j := by
  induction n with
  | zero =>
    intro j hj; rw [Nat.eq_zero_of_le_zero hj]; exact activePencilInv_zero γ hf0 hfg hg_top
  | succ n ih =>
    have hcond : (iteratedPencilPrefix γ f g n (Fin.last n)).ratio ≠ PencilRatio.infty ∧
        γ.interMult (iteratedPencilPrefix γ f g n (Fin.last n)).next < ⊤ := by
      by_contra hnot
      rw [iteratedPencilSeq_def, iteratedPencilPrefix_succ, Fin.snoc_last, mkSuccPencilStep,
        dite_eq_right hnot] at hne; exact hne rfl
    have hprev := ih hcond.1
    intro j hj; rcases Nat.of_le_succ hj with hle | rfl
    · exact hprev j hle
    · exact activePencilInv_succ γ hf0 hfg hg_top hprev hcond.2

/-- Stabilization of `iteratedPencilSeq` after reaching `.infty`. -/
theorem iteratedPencilSeq_of_eq_infty (γ : AnalyticBranch A) (f g : A) {n : ℕ}
    (hinf : (iteratedPencilSeq γ f g n).ratio = PencilRatio.infty) (k : ℕ) :
    iteratedPencilSeq γ f g (n + k + 1) =
      { f := 0, g := 0, ratio := PencilRatio.infty, coeff := 0, next := 0 } := by
  induction k with
  | zero =>
    have hnot : ¬ ((iteratedPencilPrefix γ f g n (Fin.last n)).ratio ≠ PencilRatio.infty ∧
        γ.interMult (iteratedPencilPrefix γ f g n (Fin.last n)).next < ⊤) := fun hc ↦ hc.1 hinf
    rw [iteratedPencilSeq_def, iteratedPencilPrefix_succ, Fin.snoc_last, mkSuccPencilStep,
      dite_eq_right hnot]
    have hnext0 : (iteratedPencilPrefix γ f g n (Fin.last n)).next = 0 := by
      cases n with
      | zero =>
        have hnot0 :
            ¬ (0 < γ.interMult f ∧ γ.interMult f ≤ γ.interMult g ∧ γ.interMult g < ⊤) := by
          intro hc; rw [iteratedPencilSeq_def, iteratedPencilPrefix_zero] at hinf
          change (mkInitialPencilStep γ f g).ratio = PencilRatio.infty at hinf
          rw [mkInitialPencilStep, dite_eq_left hc] at hinf; exact PencilRatio.noConfusion hinf
        rw [iteratedPencilPrefix_zero]; change (mkInitialPencilStep γ f g).next = 0
        rw [mkInitialPencilStep, dite_eq_right hnot0]
      | succ m =>
        have hnotm : ¬ ((iteratedPencilPrefix γ f g m (Fin.last m)).ratio ≠ PencilRatio.infty ∧
            γ.interMult (iteratedPencilPrefix γ f g m (Fin.last m)).next < ⊤) := by
          intro hc; rw [iteratedPencilSeq_def, iteratedPencilPrefix_succ, Fin.snoc_last,
            mkSuccPencilStep, dite_eq_left hc] at hinf; exact PencilRatio.noConfusion hinf
        rw [iteratedPencilPrefix_succ, Fin.snoc_last, mkSuccPencilStep, dite_eq_right hnotm]
    rw [hnext0]
  | succ k ih =>
    have hprev_inf : (iteratedPencilSeq γ f g (n + k + 1)).ratio = PencilRatio.infty := by rw [ih]
    have hnot : ¬ ((iteratedPencilPrefix γ f g (n + k + 1) (Fin.last (n + k + 1))).ratio ≠
        PencilRatio.infty ∧
      γ.interMult (iteratedPencilPrefix γ f g (n + k + 1) (Fin.last (n + k + 1))).next < ⊤) :=
      fun hc ↦ hc.1 hprev_inf
    rw [show n + (k + 1) + 1 = (n + k + 1) + 1 by omega, iteratedPencilSeq_def,
      iteratedPencilPrefix_succ, Fin.snoc_last, mkSuccPencilStep, dite_eq_right hnot]
    have hnext0 : (iteratedPencilPrefix γ f g (n + k + 1) (Fin.last (n + k + 1))).next = 0 := by
      change (iteratedPencilSeq γ f g (n + k + 1)).next = 0; rw [ih]
    rw [hnext0]

/-- Membership `(iteratedPencilSeq γ f g n).g ∈ γ.branchPrime` at termination. -/
theorem g_mem_branchPrime_of_ratio_eq_infty (γ : AnalyticBranch A) {f g : A}
    (hf0 : 0 < γ.interMult f) (hfg : γ.interMult f ≤ γ.interMult g)
    (hg_top : γ.interMult g < ⊤) {n : ℕ}
    (hinf : (iteratedPencilSeq γ f g n).ratio = PencilRatio.infty) :
    (iteratedPencilSeq γ f g n).g ∈ γ.branchPrime := by
  cases n with
  | zero => exact False.elim ((activePencilInv_zero γ hf0 hfg hg_top).active hinf)
  | succ m =>
    have hnot : ¬ ((iteratedPencilPrefix γ f g m (Fin.last m)).ratio ≠ PencilRatio.infty ∧
        γ.interMult (iteratedPencilPrefix γ f g m (Fin.last m)).next < ⊤) := by
      intro hc; rw [iteratedPencilSeq_def, iteratedPencilPrefix_succ, Fin.snoc_last,
        mkSuccPencilStep, dite_eq_left hc] at hinf; exact PencilRatio.noConfusion hinf
    rw [← γ.interMult_eq_top_iff, iteratedPencilSeq_succ_g]
    by_cases hrat : (iteratedPencilPrefix γ f g m (Fin.last m)).ratio = PencilRatio.infty
    · cases m with
      | zero => exact False.elim ((activePencilInv_zero γ hf0 hfg hg_top).active hrat)
      | succ m' =>
        have hnot_m' :
            ¬ ((iteratedPencilPrefix γ f g m' (Fin.last m')).ratio ≠ PencilRatio.infty ∧
              γ.interMult (iteratedPencilPrefix γ f g m' (Fin.last m')).next < ⊤) := by
          intro hc; rw [iteratedPencilPrefix_succ, Fin.snoc_last,
            mkSuccPencilStep, dite_eq_left hc] at hrat; exact PencilRatio.noConfusion hrat
        have hnext0 : (iteratedPencilSeq γ f g (m' + 1)).next = 0 := by
          rw [iteratedPencilSeq_def, iteratedPencilPrefix_succ, Fin.snoc_last, mkSuccPencilStep,
            dite_eq_right hnot_m']
        rw [hnext0, γ.interMult_zero]
    · exact top_le_iff.mp (not_lt.mp fun ht ↦ hnot ⟨hrat, ht⟩)

end ActiveStepInvariants

section FunctorialPullback

open AnalyticBranch

private theorem enat_natCast_mul_lt {k : ℕ} (hk : 0 < k) {a b : ℕ∞} (hab : a < b) :
    (k : ℕ∞) * a < (k : ℕ∞) * b := by
  cases a with
  | top => exact (not_lt_of_ge le_top hab).elim
  | coe m =>
    cases b with
    | top =>
      rw [ENat.mul_top (Nat.cast_ne_zero.mpr hk.ne'), ← Nat.cast_mul]; exact ENat.natCast_lt_top _
    | coe n =>
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_lt]
      exact (Nat.mul_lt_mul_left hk).mpr (Nat.cast_lt.mp hab)

private theorem enat_natCast_mul_lt_top {k : ℕ} {a : ℕ∞} (ha : a < ⊤) : (k : ℕ∞) * a < ⊤ := by
  cases a with
  | top => exact (lt_irrefl _ ha).elim
  | coe m => rw [← Nat.cast_mul]; exact ENat.natCast_lt_top _

variable {B A : Type*} [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℂ B]
  [IsComplexResidueLocal B] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A] (φ : B →ₐ[ℂ] A) (γ : AnalyticBranch A) (δ : AnalyticBranch B)
  (himg : δ.branchPrime = γ.branchPrime.comap φ.toRingHom)

private theorem pencilElevatedCoeff_pullback
    (himg : δ.branchPrime = γ.branchPrime.comap φ.toRingHom) {f g : B}
    (hf0 : 0 < δ.interMult f) (hf_top : δ.interMult f < ⊤)
    (hg0 : 0 < δ.interMult g) (hg_top : δ.interMult g < ⊤) :
    pencilElevatedCoeff γ (φ f) (φ g) = pencilElevatedCoeff δ f g := by
  have hk_pos := branchDirectImageDegree_pos φ γ δ himg
  have hγf0 : 0 < γ.interMult (φ f) := by
    rw [interMult_pullback_eq_mul φ γ δ himg]; exact enat_natCast_mul_lt hk_pos hf0
  have hγf_top : γ.interMult (φ f) < ⊤ := by
    rw [interMult_pullback_eq_mul φ γ δ himg]; exact enat_natCast_mul_lt_top hf_top
  have hγg0 : 0 < γ.interMult (φ g) := by
    rw [interMult_pullback_eq_mul φ γ δ himg]; exact enat_natCast_mul_lt hk_pos hg0
  have hγg_top : γ.interMult (φ g) < ⊤ := by
    rw [interMult_pullback_eq_mul φ γ δ himg]; exact enat_natCast_mul_lt_top hg_top
  symm; apply pencilElevatedCoeff_eq_of_lt γ hγf0 hγf_top hγg0 hγg_top
  have hm := natInterMult_pullback_eq_mul φ γ δ himg f
  have hn := natInterMult_pullback_eq_mul φ γ δ himg g
  have hp : γ.natInterMult (φ f) / Nat.gcd (γ.natInterMult (φ f)) (γ.natInterMult (φ g)) =
      δ.natInterMult f / Nat.gcd (δ.natInterMult f) (δ.natInterMult g) := by
    rw [hm, hn, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk_pos]
  have hq : γ.natInterMult (φ g) / Nat.gcd (γ.natInterMult (φ f)) (γ.natInterMult (φ g)) =
      δ.natInterMult g / Nat.gcd (δ.natInterMult f) (δ.natInterMult g) := by
    rw [hm, hn, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk_pos]
  dsimp only; rw [hp, hq, hn]
  have hlt := (pencilElevatedCoeff_spec_of_pos δ hf0 hf_top hg0 hg_top).2.1
  have hmap : φ (g ^ (δ.natInterMult f / Nat.gcd (δ.natInterMult f) (δ.natInterMult g)) -
      algebraMap ℂ B (pencilElevatedCoeff δ f g) *
        f ^ (δ.natInterMult g / Nat.gcd (δ.natInterMult f) (δ.natInterMult g))) =
      (φ g) ^ (δ.natInterMult f / Nat.gcd (δ.natInterMult f) (δ.natInterMult g)) -
        algebraMap ℂ A (pencilElevatedCoeff δ f g) *
          (φ f) ^ (δ.natInterMult g / Nat.gcd (δ.natInterMult f) (δ.natInterMult g)) := by
    rw [map_sub, map_pow, map_mul, AlgHom.commutes, map_pow]
  rw [← hmap, interMult_pullback_eq_mul φ γ δ himg]
  have hcast : (((δ.natInterMult f / Nat.gcd (δ.natInterMult f) (δ.natInterMult g)) *
      (branchDirectImageDegree φ γ δ himg * δ.natInterMult g) : ℕ) : ℕ∞) =
      (branchDirectImageDegree φ γ δ himg : ℕ∞) *
        (((δ.natInterMult f / Nat.gcd (δ.natInterMult f) (δ.natInterMult g)) *
          δ.natInterMult g : ℕ) : ℕ∞) := by push_cast; ring
  rw [hcast]; exact enat_natCast_mul_lt hk_pos hlt

/-- **Functorial pullback invariance of the iterated pencil**: along a local `ℂ`-algebra
homomorphism `φ : B →ₐ[ℂ] A` with `δ.branchPrime = φ⁻¹(γ.branchPrime)` and branch direct image
degree `k = branchDirectImageDegree φ γ δ himg`, the iterated pencil sequences starting from
`(φ x, φ y)` and `(x, y)` agree step-by-step under `φ`, share identical ratios, and scale
intersection multiplicities by `k`. -/
theorem iteratedPencilSeq_pullback (x y : B) :
    let k := branchDirectImageDegree φ γ δ himg
    (∀ i : ℕ, (iteratedPencilSeq γ (φ x) (φ y) i).f = φ (iteratedPencilSeq δ x y i).f) ∧
      (∀ i : ℕ, (iteratedPencilSeq γ (φ x) (φ y) i).g = φ (iteratedPencilSeq δ x y i).g) ∧
      (∀ i : ℕ, (iteratedPencilSeq γ (φ x) (φ y) i).ratio = (iteratedPencilSeq δ x y i).ratio) ∧
      (∀ i : ℤ, γ.interMult (pencilElem γ (φ x) (φ y) i) =
        (k : ℕ∞) * δ.interMult (pencilElem δ x y i)) := by
  intro k
  have hk_pos : 0 < k := branchDirectImageDegree_pos φ γ δ himg
  have hk_ne_zero : ((k : ℕ) : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hk_ne_top : ((k : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top k
  have hprefix : ∀ n : ℕ, ∀ j : Fin (n + 1),
      (iteratedPencilPrefix γ (φ x) (φ y) n j).f = φ (iteratedPencilPrefix δ x y n j).f ∧
      (iteratedPencilPrefix γ (φ x) (φ y) n j).g = φ (iteratedPencilPrefix δ x y n j).g ∧
      (iteratedPencilPrefix γ (φ x) (φ y) n j).ratio = (iteratedPencilPrefix δ x y n j).ratio ∧
      (iteratedPencilPrefix γ (φ x) (φ y) n j).coeff = (iteratedPencilPrefix δ x y n j).coeff ∧
      (iteratedPencilPrefix γ (φ x) (φ y) n j).next =
        φ (iteratedPencilPrefix δ x y n j).next := by
    intro n; induction n with
    | zero =>
      intro j; fin_cases j
      have hcond_iff :
          (0 < γ.interMult (φ x) ∧ γ.interMult (φ x) ≤ γ.interMult (φ y) ∧
              γ.interMult (φ y) < ⊤) ↔
            (0 < δ.interMult x ∧ δ.interMult x ≤ δ.interMult y ∧ δ.interMult y < ⊤) := by
        rw [interMult_pullback_eq_mul φ γ δ himg x, interMult_pullback_eq_mul φ γ δ himg y]
        refine ⟨fun ⟨h1, h2, h3⟩ ↦
            ⟨?_, (ENat.mul_le_mul_left_iff hk_ne_zero hk_ne_top).mp h2, ?_⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨enat_natCast_mul_lt hk_pos h1,
            (ENat.mul_le_mul_left_iff hk_ne_zero hk_ne_top).mpr h2, enat_natCast_mul_lt_top h3⟩⟩
        · by_contra hx0; simp only [not_lt, nonpos_iff_eq_zero] at hx0
          rw [hx0, mul_zero] at h1; exact lt_irrefl 0 h1
        · by_contra hy_top; simp only [not_lt, top_le_iff] at hy_top
          rw [hy_top, ENat.mul_top hk_ne_zero] at h3; exact lt_irrefl ⊤ h3
      change (mkInitialPencilStep γ (φ x) (φ y)).f = φ (mkInitialPencilStep δ x y).f ∧
        (mkInitialPencilStep γ (φ x) (φ y)).g = φ (mkInitialPencilStep δ x y).g ∧
        (mkInitialPencilStep γ (φ x) (φ y)).ratio = (mkInitialPencilStep δ x y).ratio ∧
        (mkInitialPencilStep γ (φ x) (φ y)).coeff = (mkInitialPencilStep δ x y).coeff ∧
        (mkInitialPencilStep γ (φ x) (φ y)).next = φ (mkInitialPencilStep δ x y).next
      by_cases hδ : 0 < δ.interMult x ∧ δ.interMult x ≤ δ.interMult y ∧ δ.interMult y < ⊤
      · have hγ := hcond_iff.mpr hδ
        have hm_eq := natInterMult_pullback_eq_mul φ γ δ himg x
        have hn_eq := natInterMult_pullback_eq_mul φ γ δ himg y
        have hp_eq :
            γ.natInterMult (φ x) / Nat.gcd (γ.natInterMult (φ x)) (γ.natInterMult (φ y)) =
              δ.natInterMult x / Nat.gcd (δ.natInterMult x) (δ.natInterMult y) := by
          rw [hm_eq, hn_eq, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk_pos]
        have hq_eq :
            γ.natInterMult (φ y) / Nat.gcd (γ.natInterMult (φ x)) (γ.natInterMult (φ y)) =
              δ.natInterMult y / Nat.gcd (δ.natInterMult x) (δ.natInterMult y) := by
          rw [hm_eq, hn_eq, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk_pos]
        have ha_eq := pencilElevatedCoeff_pullback φ γ δ himg hδ.1
          (lt_of_le_of_lt hδ.2.1 hδ.2.2) (lt_of_lt_of_le hδ.1 hδ.2.1) hδ.2.2
        simp only [mkInitialPencilStep, dite_eq_left hγ, dite_eq_left hδ, hp_eq, hq_eq, ha_eq,
          map_sub, map_pow, map_mul, AlgHom.commutes, and_self]
      · have hγ : ¬ (0 < γ.interMult (φ x) ∧ γ.interMult (φ x) ≤ γ.interMult (φ y) ∧
            γ.interMult (φ y) < ⊤) := fun hc ↦ hδ (hcond_iff.mp hc)
        simp only [mkInitialPencilStep, dite_eq_right hγ, dite_eq_right hδ, map_zero, and_self]
    | succ n ih =>
      intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · obtain ⟨_, _, hratio_last, _, hnext_last⟩ := ih (Fin.last n)
        have hnext_seq : (iteratedPencilSeq γ (φ x) (φ y) n).next =
            φ (iteratedPencilSeq δ x y n).next := hnext_last
        have hcond_iff :
            ((iteratedPencilPrefix γ (φ x) (φ y) n (Fin.last n)).ratio ≠ PencilRatio.infty ∧
                γ.interMult (iteratedPencilPrefix γ (φ x) (φ y) n (Fin.last n)).next < ⊤) ↔
              ((iteratedPencilPrefix δ x y n (Fin.last n)).ratio ≠ PencilRatio.infty ∧
                δ.interMult (iteratedPencilPrefix δ x y n (Fin.last n)).next < ⊤) := by
          rw [hratio_last, hnext_last, interMult_pullback_eq_mul φ γ δ himg]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, enat_natCast_mul_lt_top h2⟩⟩
          by_contra htop; simp only [not_lt, top_le_iff] at htop
          rw [htop, ENat.mul_top hk_ne_zero] at h2; exact lt_irrefl ⊤ h2
        by_cases hδ : (iteratedPencilPrefix δ x y n (Fin.last n)).ratio ≠ PencilRatio.infty ∧
            δ.interMult (iteratedPencilPrefix δ x y n (Fin.last n)).next < ⊤
        · have hγ := hcond_iff.mpr hδ
          have hδ_init :
              0 < δ.interMult x ∧ δ.interMult x ≤ δ.interMult y ∧ δ.interMult y < ⊤ := by
            by_contra hnot0
            have hinf0 : (iteratedPencilSeq δ x y 0).ratio = PencilRatio.infty := by
              rw [iteratedPencilSeq_def, iteratedPencilPrefix_zero]
              change (mkInitialPencilStep δ x y).ratio = PencilRatio.infty
              rw [mkInitialPencilStep, dite_eq_right hnot0]
            cases n with
            | zero => exact hδ.1 hinf0
            | succ m =>
              have hinfm := congrArg IteratedPencilStep.ratio
                (iteratedPencilSeq_of_eq_infty δ x y hinf0 m)
              rw [show 0 + m + 1 = m + 1 by omega] at hinfm; exact hδ.1 hinfm
          have hprev_δ := activePencilInv_of_ne_infty δ hδ_init.1 hδ_init.2.1 hδ_init.2.2 hδ.1
          have hsucc_δ := activePencilInv_succ δ hδ_init.1 hδ_init.2.1 hδ_init.2.2 hprev_δ hδ.2
          have hall_δ : ∀ j ≤ n + 1, ActivePencilInv δ x y j := fun j hj ↦
            (Nat.of_le_succ hj).elim (hprev_δ j) (fun heq ↦ heq ▸ hsucc_δ)
          let elemsγ : Fin (n + 2) → A :=
            Fin.cases (φ x) (fun m : Fin (n + 1) ↦ (iteratedPencilPrefix γ (φ x) (φ y) n m).g)
          let elemsδ : Fin (n + 2) → B :=
            Fin.cases x (fun m : Fin (n + 1) ↦ (iteratedPencilPrefix δ x y n m).g)
          let allElemsγ : Fin (n + 3) → A :=
            Fin.snoc elemsγ (iteratedPencilSeq γ (φ x) (φ y) n).next
          let allElemsδ : Fin (n + 3) → B :=
            Fin.snoc elemsδ (iteratedPencilSeq δ x y n).next
          have helems_φ (m : Fin (n + 2)) : elemsγ m = φ (elemsδ m) :=
            Fin.cases rfl (fun m' ↦ (ih m').2.1) m
          have hallElems_φ (m : Fin (n + 3)) : allElemsγ m = φ (allElemsδ m) := by
            refine Fin.lastCases ?_ (fun m' ↦ ?_) m
            · dsimp [allElemsγ, allElemsδ]; rw [Fin.snoc_last, Fin.snoc_last]; exact hnext_seq
            · dsimp [allElemsγ, allElemsδ]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact helems_φ m'
          let vγ (m : ℕ) := if hm : m < n + 3 then γ.natInterMult (allElemsγ ⟨m, hm⟩) else 0
          let vδ (m : ℕ) := if hm : m < n + 3 then δ.natInterMult (allElemsδ ⟨m, hm⟩) else 0
          let dCurrγ := cumGcdSeq vγ (n + 1) / cumGcdSeq vγ (n + 2)
          let dCurrδ := cumGcdSeq vδ (n + 1) / cumGcdSeq vδ (n + 2)
          let fNextγ : A :=
            ∏ j : Fin (n + 2), (elemsγ j) ^ (frobExponents vγ (n + 1) (dCurrγ * vγ (n + 2)) j)
          let fNextδ : B :=
            ∏ j : Fin (n + 2), (elemsδ j) ^ (frobExponents vδ (n + 1) (dCurrδ * vδ (n + 2)) j)
          have hstepγ : iteratedPencilSeq γ (φ x) (φ y) (n + 1) =
              { f := fNextγ, g := (iteratedPencilSeq γ (φ x) (φ y) n).next,
                ratio := PencilRatio.rat dCurrγ (vγ (n + 2) / cumGcdSeq vγ (n + 2)),
                coeff := pencilElevatedCoeff γ fNextγ (iteratedPencilSeq γ (φ x) (φ y) n).next,
                next := (iteratedPencilSeq γ (φ x) (φ y) n).next ^ dCurrγ -
                  algebraMap ℂ A
                    (pencilElevatedCoeff γ fNextγ (iteratedPencilSeq γ (φ x) (φ y) n).next) *
                    fNextγ } := iteratedPencilSeq_succ_of_active γ (φ x) (φ y) n hγ.1 hγ.2
          have hstepδ : iteratedPencilSeq δ x y (n + 1) =
              { f := fNextδ, g := (iteratedPencilSeq δ x y n).next,
                ratio := PencilRatio.rat dCurrδ (vδ (n + 2) / cumGcdSeq vδ (n + 2)),
                coeff := pencilElevatedCoeff δ fNextδ (iteratedPencilSeq δ x y n).next,
                next := (iteratedPencilSeq δ x y n).next ^ dCurrδ -
                  algebraMap ℂ B
                    (pencilElevatedCoeff δ fNextδ (iteratedPencilSeq δ x y n).next) *
                    fNextδ } := iteratedPencilSeq_succ_of_active δ x y n hδ.1 hδ.2
          have hv_scale (m : ℕ) : vγ m = k * vδ m := by
            dsimp [vγ, vδ]; split_ifs with hm
            · rw [hallElems_φ ⟨m, hm⟩, natInterMult_pullback_eq_mul φ γ δ himg]
            · simp
          have hcum_scale (m : ℕ) : cumGcdSeq vγ m = k * cumGcdSeq vδ m := by
            induction m with
            | zero => exact hv_scale 0
            | succ m ihm => simp [cumGcdSeq, ihm, hv_scale, Nat.gcd_mul_left]
          have hvδ_eq (m : ℕ) (hm : m < n + 3) : vδ m = stepValSeq δ x y m := by
            simp only [vδ, hm, ↓reduceDIte]
            cases m with
            | zero => rfl
            | succ r =>
              rcases Nat.of_le_succ (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hm)) with hlt | heq
              · have hm' : r + 1 < n + 2 := by omega
                have hcast : (⟨r + 1, hm⟩ : Fin (n + 3)) = Fin.castSucc ⟨r + 1, hm'⟩ := rfl
                have hall_r : allElemsδ ⟨r + 1, hm⟩ =
                    (iteratedPencilPrefix δ x y n ⟨r, Nat.lt_succ_of_le hlt⟩).g := by
                  dsimp [allElemsδ]; rw [hcast, Fin.snoc_castSucc]; rfl
                rw [hall_r, iteratedPencilPrefix_eq_of_le δ x y hlt]; rfl
              · subst heq
                have hall_last : allElemsδ ⟨n + 2, hm⟩ = (iteratedPencilSeq δ x y n).next := by
                  dsimp [allElemsδ]; exact Fin.snoc_last _ _
                rw [hall_last, ← iteratedPencilSeq_succ_g]; rfl
          have hcum_δ (m : ℕ) (hm : m ≤ n + 2) :
              cumGcdSeq vδ m = cumGcdSeq (stepValSeq δ x y) m := by
            induction m with
            | zero => exact hvδ_eq 0 (Nat.zero_lt_succ _)
            | succ r ihr =>
              simp only [cumGcdSeq]
              rw [ihr (Nat.le_of_succ_le hm), hvδ_eq (r + 1) (Nat.lt_succ_of_le hm)]
          have hd_eq : dCurrγ = dCurrδ := by
            dsimp [dCurrγ, dCurrδ]; rw [hcum_scale, hcum_scale, Nat.mul_div_mul_left _ _ hk_pos]
          have hq_eq : vγ (n + 2) / cumGcdSeq vγ (n + 2) = vδ (n + 2) / cumGcdSeq vδ (n + 2) := by
            rw [hv_scale, hcum_scale, Nat.mul_div_mul_left _ _ hk_pos]
          let Nδ := pencilJumpRatio δ x y (n + 1) * pencilValueSeq δ x y ((n + 1 : ℕ) : ℤ)
          have hNδ_eq : dCurrδ * vδ (n + 2) = Nδ := by
            dsimp [dCurrδ, Nδ]
            rw [hcum_δ (n + 1) (Nat.le_succ _), hcum_δ (n + 2) le_rfl,
              hvδ_eq (n + 2) (Nat.lt_succ_self (n + 2)), cumGcdSeq_stepValSeq,
              cumGcdSeq_stepValSeq, pencilJumpRatio_def, int_natCast_succ_sub_one,
              int_natCast_succ_sub_one]; rfl
          have hα_eq : frobExponents vγ (n + 1) (dCurrγ * vγ (n + 2)) =
              frobExponents vδ (n + 1) (dCurrδ * vδ (n + 2)) := by
            have hN_scale : dCurrγ * vγ (n + 2) = k * Nδ := by
              rw [hd_eq, hv_scale, ← hNδ_eq]; ring
            calc frobExponents vγ (n + 1) (dCurrγ * vγ (n + 2))
                = frobExponents (fun m ↦ k * stepValSeq δ x y m) (n + 1) (k * Nδ) := by
                  rw [hN_scale]; exact frobExponents_congr fun j hj ↦ by
                    rw [hv_scale, hvδ_eq j (Nat.lt_succ_of_le (Nat.le_succ_of_le hj))]
              _ = frobExponents (stepValSeq δ x y) (n + 1) Nδ :=
                  (frobExponents_stepValSeq_spec δ hδ_init.1 hδ_init.2.1 hδ_init.2.2 hall_δ).2.2
                    hk_pos
              _ = frobExponents vδ (n + 1) (dCurrδ * vδ (n + 2)) := by
                  rw [hNδ_eq]; exact frobExponents_congr fun j hj ↦
                    (hvδ_eq j (Nat.lt_succ_of_le (Nat.le_succ_of_le hj))).symm
          have hfNext_eq : fNextγ = φ fNextδ := by
            dsimp [fNextγ, fNextδ]; rw [hα_eq, map_prod]
            exact Finset.prod_congr rfl fun m _ ↦ by rw [helems_φ m, map_pow]
          have hf_stepδ : (iteratedPencilSeq δ x y (n + 1)).f = fNextδ := by rw [hstepδ]
          have hg_stepδ := iteratedPencilSeq_succ_g δ x y n
          have ha_raw := pencilElevatedCoeff_pullback φ γ δ himg
            (hf_stepδ ▸ hsucc_δ.f_pos) (hf_stepδ ▸ hsucc_δ.f_lt_top)
            (hg_stepδ ▸ hsucc_δ.g_pos) (hg_stepδ ▸ hsucc_δ.g_lt_top)
          simp only [← iteratedPencilSeq_def]
          refine ⟨by rw [hstepγ, hstepδ]; exact hfNext_eq, ?_, ?_,
            by rw [hstepγ, hstepδ]; dsimp only; rw [hfNext_eq, hnext_seq]; exact ha_raw, ?_⟩
          · simp only [iteratedPencilSeq_succ_g, hnext_seq]
          · simp only [hstepγ, hstepδ, hd_eq, hq_eq]
          · simp only [hstepγ, hstepδ, hd_eq, hfNext_eq, hnext_seq, ha_raw, map_sub, map_pow,
              map_mul, AlgHom.commutes]
        · have hγ := mt hcond_iff.mp hδ
          rw [iteratedPencilPrefix_succ, Fin.snoc_last, iteratedPencilPrefix_succ, Fin.snoc_last,
            mkSuccPencilStep, mkSuccPencilStep, dite_eq_right hγ, dite_eq_right hδ]
          simp [hnext_last]
      · simp only [iteratedPencilPrefix_succ, Fin.snoc_castSucc]; exact ih j'
  refine ⟨fun i ↦ (hprefix i (Fin.last i)).1, fun i ↦ (hprefix i (Fin.last i)).2.1,
    fun i ↦ (hprefix i (Fin.last i)).2.2.1, fun i ↦ ?_⟩
  rcases i with n | (_ | m)
  · simp only [Int.ofNat_eq_natCast, pencilElem_ofNat, iteratedPencilSeq_def,
      (hprefix n (Fin.last n)).2.1, interMult_pullback_eq_mul φ γ δ himg]; rfl
  · exact interMult_pullback_eq_mul φ γ δ himg x
  · simp [pencilElem, γ.interMult_zero, δ.interMult_zero, ENat.mul_top hk_ne_zero]

end FunctorialPullback

end AlgebraicGeometry
