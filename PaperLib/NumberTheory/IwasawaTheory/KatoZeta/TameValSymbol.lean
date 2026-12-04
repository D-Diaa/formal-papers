module

public import PaperLib.NumberTheory.IwasawaTheory.KatoZeta.MilnorCupSymbol
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Discrete-Valuation Tame Symbols, $p$-adic Residues, and Sign Sharpness

This module develops discrete-valuation residue structures, defines the tame symbol
$\partial_V : F^\times \times F^\times \to k^\times$, proves Milnor's tame symbol Steinberg
theorem across all four valuation regimes to descend
$\partial_V : K_2^{\mathrm{symb}}(F) \to k^\times$, constructs the unconditional $p$-adic tame
residue on $\mathbb{Q}$ proving nontriviality of $K_2^{\mathrm{symb}}(\mathbb{Q})$, establishes
boundary tame residue formulas for Beilinson's $(c, d)$-smoothed cup products, and proves the
sharpness of the sign factor $(-1)^{\mathrm{ord}(u)\,\mathrm{ord}(w)}$ in odd residue
characteristic (Milnor, *Introduction to Algebraic K-Theory*, §11, and Kato, *Astérisque* 295,
§§1.4, 1.9–1.10).

## Main declarations

- `NumberTheory.IwasawaTheory.KatoZeta.discreteValSubring`
- `NumberTheory.IwasawaTheory.KatoZeta.DiscreteValResidue`
- `NumberTheory.IwasawaTheory.KatoZeta.tameSymbol`
- `NumberTheory.IwasawaTheory.KatoZeta.tameSymbol_steinberg`
- `NumberTheory.IwasawaTheory.KatoZeta.tameResidueHom`
- `NumberTheory.IwasawaTheory.KatoZeta.ratPadicResidue`
- `NumberTheory.IwasawaTheory.KatoZeta.nontrivial_milnorSymbK2_rat`
- `NumberTheory.IwasawaTheory.KatoZeta.tameSymbol_smoothedCup`
- `NumberTheory.IwasawaTheory.KatoZeta.unsignedTameSymbol`
- `NumberTheory.IwasawaTheory.KatoZeta.not_isSteinbergBimult_unsignedTameSymbol_rat_three`
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.KatoZeta

universe u v w

/-! ### 1. Discrete Valuation Residue Structure and Tame Symbol `∂_V : K_2(F) → kˣ` -/

section DiscreteValuationTame

/-- Valuation subring `{x : F | ∀ hx : x ≠ 0, 0 ≤ ord (Units.mk0 x hx)}` of a field `F`. -/
def discreteValSubring {F : Type u} [Field F] (ord : Fˣ → ℤ)
    (ord_mul : ∀ u w : Fˣ, ord (u * w) = ord u + ord w)
    (ord_add_ge_min : ∀ (u w : Fˣ) (h : (u : F) + (w : F) ≠ 0),
      min (ord u) (ord w) ≤ ord (Units.mk0 ((u : F) + (w : F)) h)) : Subring F where
  carrier := {x : F | ∀ hx : x ≠ 0, 0 ≤ ord (Units.mk0 x hx)}
  mul_mem' {x y} hx hy hxy := by
    rw [show Units.mk0 (x * y) hxy =
      Units.mk0 x (left_ne_zero_of_mul hxy) * Units.mk0 y (right_ne_zero_of_mul hxy) from
      Units.ext rfl, ord_mul]
    exact add_nonneg (hx _) (hy _)
  one_mem' h1 := by
    have hm := ord_mul 1 1
    rw [one_mul] at hm
    rw [show Units.mk0 (1 : F) h1 = 1 from Units.ext rfl]
    omega
  add_mem' {x y} hx hy hxy := by
    by_cases hx0 : x = 0
    · subst hx0
      rw [show Units.mk0 (0 + y) hxy = Units.mk0 y (by simpa using hxy) from Units.ext (zero_add y)]
      exact hy _
    · by_cases hy0 : y = 0
      · subst hy0
        rw [show Units.mk0 (x + 0) hxy = Units.mk0 x (by simpa using hxy) from
          Units.ext (add_zero x)]
        exact hx hx0
      · exact le_trans (le_min (hx hx0) (hy hy0))
          (ord_add_ge_min (Units.mk0 x hx0) (Units.mk0 y hy0) hxy)
  zero_mem' h0 := absurd rfl h0
  neg_mem' {x} hx hnx := by
    have hm1 := ord_mul 1 1
    have hm2 := ord_mul (-1 : Fˣ) (-1 : Fˣ)
    rw [one_mul] at hm1
    rw [show (-1 : Fˣ) * (-1 : Fˣ) = 1 from Units.ext (by simp)] at hm2
    rw [show Units.mk0 (-x) hnx = (-1 : Fˣ) * Units.mk0 x (neg_ne_zero.mp hnx) from
      Units.ext (by simp), ord_mul, show ord (-1 : Fˣ) = 0 by omega, zero_add]
    exact hx _

/-- A *discrete valuation residue structure* on a field `F` with residue field `k`: a surjective
additive valuation `ord : Fˣ → ℤ` satisfying the ultrametric inequality, together with a local
ring homomorphism `res` on the valuation subring vanishing iff `ord x > 0`. -/
structure DiscreteValResidue (F : Type u) (k : Type v) [Field F] [Field k] :
    Type (max u v) where
  /-- Normalized discrete valuation on nonzero elements `Fˣ`. -/
  ord : Fˣ → ℤ
  /-- Multiplicativity `ord (u * w) = ord u + ord w`. -/
  ord_mul : ∀ u w : Fˣ, ord (u * w) = ord u + ord w
  /-- Surjectivity of `ord : Fˣ → ℤ` (existence of a uniformizer). -/
  ord_surjective : Function.Surjective ord
  /-- Ultrametric inequality `min (ord u) (ord w) ≤ ord (u + w)` whenever `u + w ≠ 0`. -/
  ord_add_ge_min : ∀ (u w : Fˣ) (h : (u : F) + (w : F) ≠ 0),
    min (ord u) (ord w) ≤ ord (Units.mk0 ((u : F) + (w : F)) h)
  /-- Residue ring homomorphism on the valuation subring `{x : F | x = 0 ∨ 0 ≤ ord x}`. -/
  res : discreteValSubring ord ord_mul ord_add_ge_min →+* k
  /-- Local-ring kernel characterization: `res x = 0` iff `x = 0` or `ord x > 0`. -/
  res_eq_zero_iff : ∀ x : discreteValSubring ord ord_mul ord_add_ge_min,
    res x = 0 ↔ ∀ hx : (x : F) ≠ 0, 0 < ord (Units.mk0 (x : F) hx)

namespace DiscreteValResidue

variable {F : Type u} {k : Type v} [Field F] [Field k] (V : DiscreteValResidue F k)

/-- Valuation subring `𝒪_V ⊆ F` of `V`. -/
abbrev valSubring : Subring F := discreteValSubring V.ord V.ord_mul V.ord_add_ge_min

/-- Valuation of `1 : Fˣ` is `0`. -/
theorem ord_one : V.ord 1 = 0 := by
  have hm := V.ord_mul 1 1
  rw [one_mul] at hm
  omega

/-- Valuation of `u⁻¹` is `-V.ord u`. -/
theorem ord_inv (u : Fˣ) : V.ord u⁻¹ = -V.ord u := by
  have hm := V.ord_mul u⁻¹ u
  rw [inv_mul_cancel, V.ord_one] at hm
  omega

/-- Valuation of `u ^ n` (`n : ℕ`) is `n * V.ord u`. -/
theorem ord_pow (u : Fˣ) (n : ℕ) : V.ord (u ^ n) = n * V.ord u := by
  induction n with
  | zero => rw [pow_zero, V.ord_one, Nat.cast_zero, zero_mul]
  | succ m ih =>
    rw [pow_succ, V.ord_mul, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Valuation of `u ^ m` (`m : ℤ`) is `m * V.ord u`. -/
theorem ord_zpow (u : Fˣ) (m : ℤ) : V.ord (u ^ m) = m * V.ord u := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, V.ord_pow]
  | negSucc n =>
    rw [zpow_negSucc, V.ord_inv, V.ord_pow, Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
    ring

/-- Valuation of `-1 : Fˣ` is `0`. -/
theorem ord_neg_one : V.ord (-1 : Fˣ) = 0 := by
  have hm := V.ord_mul (-1 : Fˣ) (-1 : Fˣ)
  rw [show (-1 : Fˣ) * (-1 : Fˣ) = 1 from Units.ext (by simp), V.ord_one] at hm
  omega

/-- Valuation is invariant under negation: `V.ord (-u) = V.ord u`. -/
theorem ord_neg (u : Fˣ) : V.ord (-u) = V.ord u := by
  rw [show -u = (-1 : Fˣ) * u from Units.ext (by simp), V.ord_mul, V.ord_neg_one, zero_add]

/-- Strict ultrametric equality when `V.ord u < V.ord w`. -/
theorem ord_add_eq_left_of_lt {u w : Fˣ} (hlt : V.ord u < V.ord w) :
    ∃ h : (u : F) + (w : F) ≠ 0, V.ord (Units.mk0 ((u : F) + (w : F)) h) = V.ord u := by
  have hsum_ne : (u : F) + (w : F) ≠ 0 := fun h0 ↦ by
    rw [show u = -w from Units.ext (eq_neg_of_add_eq_zero_left h0), V.ord_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hsum_ne, ?_⟩
  have hge := V.ord_add_ge_min u w hsum_ne
  rw [min_eq_left (le_of_lt hlt)] at hge
  have hdiff_ne : ((Units.mk0 ((u : F) + (w : F)) hsum_ne : Fˣ) : F) + ((-w : Fˣ) : F) ≠ 0 := by
    change ((u : F) + (w : F)) + -(w : F) ≠ 0
    rw [add_neg_cancel_right]
    exact u.ne_zero
  have hle_min := V.ord_add_ge_min (Units.mk0 ((u : F) + (w : F)) hsum_ne) (-w) hdiff_ne
  rw [show Units.mk0 (((Units.mk0 ((u : F) + (w : F)) hsum_ne : Fˣ) : F) + ((-w : Fˣ) : F))
    hdiff_ne = u from Units.ext (add_neg_cancel_right (u : F) (w : F)), V.ord_neg] at hle_min
  omega

/-- Elements of nonnegative valuation belong to `V.valSubring`. -/
theorem coe_mem_valSubring_of_ord_nonneg {u : Fˣ} (hu : 0 ≤ V.ord u) :
    (u : F) ∈ V.valSubring := fun hx ↦ by
  rwa [show Units.mk0 (u : F) hx = u from Units.ext rfl]

/-- Reduction of a valuation unit `u : Fˣ` (`V.ord u = 0`) to `kˣ`. -/
def resUnit (u : Fˣ) (hu : V.ord u = 0) : kˣ where
  val := V.res ⟨(u : F), V.coe_mem_valSubring_of_ord_nonneg (le_of_eq hu.symm)⟩
  inv := V.res ⟨((u⁻¹ : Fˣ) : F),
    V.coe_mem_valSubring_of_ord_nonneg (by rw [V.ord_inv, hu, neg_zero])⟩
  val_inv := by
    rw [← map_mul]
    have hmul : (⟨(u : F), V.coe_mem_valSubring_of_ord_nonneg (le_of_eq hu.symm)⟩ : V.valSubring) *
        ⟨((u⁻¹ : Fˣ) : F),
          V.coe_mem_valSubring_of_ord_nonneg (by rw [V.ord_inv, hu, neg_zero])⟩ = 1 :=
      Subtype.ext u.mul_inv
    rw [hmul, map_one]
  inv_val := by
    rw [← map_mul]
    have hmul : (⟨((u⁻¹ : Fˣ) : F),
          V.coe_mem_valSubring_of_ord_nonneg (by rw [V.ord_inv, hu, neg_zero])⟩ : V.valSubring) *
        ⟨(u : F), V.coe_mem_valSubring_of_ord_nonneg (le_of_eq hu.symm)⟩ = 1 :=
      Subtype.ext u.inv_mul
    rw [hmul, map_one]

/-- Congruence of `V.resUnit` with respect to unit equality. -/
theorem resUnit_congr {u w : Fˣ} (h : u = w) (hu : V.ord u = 0) (hw : V.ord w = 0) :
    V.resUnit u hu = V.resUnit w hw := by
  subst h
  rfl

/-- Residue reduction of `1 : Fˣ` is `1 : kˣ`. -/
theorem resUnit_one : V.resUnit 1 V.ord_one = 1 := Units.ext (map_one V.res)

/-- Residue reduction of `-1 : Fˣ` is `-1 : kˣ`. -/
theorem resUnit_neg_one : V.resUnit (-1 : Fˣ) V.ord_neg_one = -1 := by
  ext
  change V.res (-1) = -1
  rw [map_neg, map_one]

/-- Multiplicativity of `V.resUnit`. -/
theorem resUnit_mul {u w : Fˣ} (hu : V.ord u = 0) (hw : V.ord w = 0) (huw : V.ord (u * w) = 0) :
    V.resUnit (u * w) huw = V.resUnit u hu * V.resUnit w hw := by
  have hsub : (⟨((u * w : Fˣ) : F),
      V.coe_mem_valSubring_of_ord_nonneg (le_of_eq huw.symm)⟩ : V.valSubring) =
      ⟨(u : F), V.coe_mem_valSubring_of_ord_nonneg (le_of_eq hu.symm)⟩ *
        ⟨(w : F), V.coe_mem_valSubring_of_ord_nonneg (le_of_eq hw.symm)⟩ := Subtype.ext rfl
  exact Units.ext ((congrArg V.res hsub).trans (map_mul V.res _ _))

/-- Inversion compatibility of `V.resUnit`. -/
theorem resUnit_inv {u : Fˣ} (hu : V.ord u = 0) (hu_inv : V.ord u⁻¹ = 0) :
    V.resUnit u⁻¹ hu_inv = (V.resUnit u hu)⁻¹ := Units.ext rfl

/-- Integer-power compatibility of `V.resUnit`. -/
theorem resUnit_zpow {u : Fˣ} (hu : V.ord u = 0) (m : ℤ) (hum : V.ord (u ^ m) = 0) :
    V.resUnit (u ^ m) hum = (V.resUnit u hu) ^ m := by
  have hpow : ∀ (n : ℕ) (hun : V.ord (u ^ n) = 0), V.resUnit (u ^ n) hun = (V.resUnit u hu) ^ n :=
    fun n ↦ Nat.rec
      (fun hun ↦ by rw [V.resUnit_congr (pow_zero u) hun V.ord_one, V.resUnit_one, pow_zero])
      (fun d ih hud ↦ by
        have hd0 : V.ord (u ^ d) = 0 := by rw [V.ord_pow, hu, mul_zero]
        rw [V.resUnit_congr (pow_succ u d) hud (by rw [V.ord_mul, hd0, hu, add_zero]),
          V.resUnit_mul hd0 hu _, ih hd0, pow_succ]) n
  cases m with
  | ofNat n => exact hpow n (by simpa [Int.ofNat_eq_natCast, zpow_natCast] using hum)
  | negSucc n =>
    have hn0 : V.ord (u ^ (n + 1)) = 0 := by rw [V.ord_pow, hu, mul_zero]
    have hinv0 : V.ord (u ^ (n + 1))⁻¹ = 0 := by rw [V.ord_inv, hn0, neg_zero]
    rw [V.resUnit_congr (zpow_negSucc u n) hum hinv0, V.resUnit_inv hn0 hinv0,
      hpow (n + 1) hn0, zpow_negSucc]

/-- Principal-unit reduction: if `0 < V.ord u`, then `1 - u` has valuation `0` and residue `1`. -/
theorem resUnit_one_sub_of_pos {u : Fˣ} (hpos : 0 < V.ord u) :
    ∃ (hne : 1 - (u : F) ≠ 0) (hord : V.ord (Units.mk0 (1 - (u : F)) hne) = 0),
      V.resUnit (Units.mk0 (1 - (u : F)) hne) hord = 1 := by
  have hlt : V.ord (1 : Fˣ) < V.ord (-u) := by
    rw [V.ord_one, V.ord_neg]
    exact hpos
  rcases V.ord_add_eq_left_of_lt hlt with ⟨hadd_ne, hord_add⟩
  have hne : 1 - (u : F) ≠ 0 := (sub_eq_add_neg 1 (u : F)).symm ▸ hadd_ne
  have hord : V.ord (Units.mk0 (1 - (u : F)) hne) = 0 := by
    rw [show Units.mk0 (1 - (u : F)) hne = Units.mk0 (((1 : Fˣ) : F) + ((-u : Fˣ) : F)) hadd_ne from
      Units.ext (sub_eq_add_neg 1 (u : F)), hord_add, V.ord_one]
  refine ⟨hne, hord, Units.ext ?_⟩
  let u_sub : V.valSubring := ⟨(u : F), V.coe_mem_valSubring_of_ord_nonneg (le_of_lt hpos)⟩
  have hres_u : V.res u_sub = 0 := (V.res_eq_zero_iff u_sub).mpr (fun hx ↦ by
    rwa [show Units.mk0 (u : F) hx = u from Units.ext rfl])
  exact (congrArg V.res (Subtype.ext rfl :
    (⟨1 - (u : F), _⟩ : V.valSubring) = 1 - u_sub)).trans
      (by rw [Units.val_one, map_sub, map_one, hres_u, sub_zero])

/-- The tame ratio `u ^ V.ord w * w ^ (-V.ord u)` always has discrete valuation `0`. -/
theorem ord_tameRatio (u w : Fˣ) : V.ord (u ^ V.ord w * w ^ (-V.ord u)) = 0 := by
  rw [V.ord_mul, V.ord_zpow, V.ord_zpow]
  ring

end DiscreteValResidue

/-- Discrete-valuation *tame symbol*
`∂_V(u, w) = (-1)^(ord u * ord w) * res(u^(ord w) * w^(-ord u)) ∈ kˣ`
(Milnor, Theorem 11.2, Kato, §1.4). -/
def tameSymbol {F : Type u} {k : Type v} [Field F] [Field k]
    (V : DiscreteValResidue F k) (u w : Fˣ) : kˣ :=
  (-1 : kˣ) ^ (V.ord u * V.ord w) *
    V.resUnit (u ^ V.ord w * w ^ (-V.ord u)) (V.ord_tameRatio u w)

section TameSymbolProperties

variable {F : Type u} {k : Type v} [Field F] [Field k] (V : DiscreteValResidue F k)

/-- Left multiplicativity of `tameSymbol V`. -/
theorem tameSymbol_mul_left (u₁ u₂ w : Fˣ) :
    tameSymbol V (u₁ * u₂) w = tameSymbol V u₁ w * tameSymbol V u₂ w := by
  unfold tameSymbol
  have hexp : V.ord (u₁ * u₂) * V.ord w = V.ord u₁ * V.ord w + V.ord u₂ * V.ord w := by
    rw [V.ord_mul]
    ring
  have hrat : (u₁ * u₂) ^ V.ord w * w ^ (-V.ord (u₁ * u₂)) =
      (u₁ ^ V.ord w * w ^ (-V.ord u₁)) * (u₂ ^ V.ord w * w ^ (-V.ord u₂)) := by
    rw [mul_zpow, V.ord_mul, neg_add_rev, add_comm (-V.ord u₂), zpow_add, mul_mul_mul_comm]
  have hres : V.resUnit ((u₁ * u₂) ^ V.ord w * w ^ (-V.ord (u₁ * u₂)))
      (V.ord_tameRatio (u₁ * u₂) w) =
      V.resUnit (u₁ ^ V.ord w * w ^ (-V.ord u₁)) (V.ord_tameRatio u₁ w) *
        V.resUnit (u₂ ^ V.ord w * w ^ (-V.ord u₂)) (V.ord_tameRatio u₂ w) :=
    (V.resUnit_congr hrat (V.ord_tameRatio (u₁ * u₂) w)
      (by rw [V.ord_mul, V.ord_tameRatio, V.ord_tameRatio, add_zero])).trans
      (V.resUnit_mul (V.ord_tameRatio u₁ w) (V.ord_tameRatio u₂ w) _)
  rw [hexp, zpow_add, hres, mul_mul_mul_comm]

/-- Graded skew-symmetry `tameSymbol V u w * tameSymbol V w u = 1`. -/
theorem tameSymbol_mul_swap (u w : Fˣ) : tameSymbol V u w * tameSymbol V w u = 1 := by
  unfold tameSymbol
  have hsign : (-1 : kˣ) ^ (V.ord u * V.ord w) * (-1 : kˣ) ^ (V.ord w * V.ord u) = 1 := by
    rw [← zpow_add, show V.ord u * V.ord w + V.ord w * V.ord u = 2 * (V.ord u * V.ord w) by ring,
      zpow_mul, show (-1 : kˣ) ^ (2 : ℤ) = 1 from Units.ext (by simp), one_zpow]
  have hrat : (u ^ V.ord w * w ^ (-V.ord u)) * (w ^ V.ord u * u ^ (-V.ord w)) = 1 := by
    rw [mul_comm (w ^ V.ord u), mul_mul_mul_comm, zpow_neg u (V.ord w), zpow_neg w (V.ord u),
      mul_inv_cancel, inv_mul_cancel, mul_one]
  have hres : V.resUnit (u ^ V.ord w * w ^ (-V.ord u)) (V.ord_tameRatio u w) *
      V.resUnit (w ^ V.ord u * u ^ (-V.ord w)) (V.ord_tameRatio w u) = 1 := by
    rw [← V.resUnit_mul _ _ (by rw [hrat, V.ord_one]), V.resUnit_congr hrat _ V.ord_one,
      V.resUnit_one]
  rw [mul_mul_mul_comm, hsign, hres, one_mul]

/-- Skew-symmetry `tameSymbol V w u = (tameSymbol V u w)⁻¹`. -/
theorem tameSymbol_swap (u w : Fˣ) : tameSymbol V w u = (tameSymbol V u w)⁻¹ :=
  (mul_eq_one_iff_inv_eq.mp (tameSymbol_mul_swap V u w)).symm

/-- Right multiplicativity of `tameSymbol V`. -/
theorem tameSymbol_mul_right (u w₁ w₂ : Fˣ) :
    tameSymbol V u (w₁ * w₂) = tameSymbol V u w₁ * tameSymbol V u w₂ := by
  rw [tameSymbol_swap V (w₁ * w₂) u, tameSymbol_mul_left, mul_inv_rev, mul_comm,
    ← tameSymbol_swap V w₁ u, ← tameSymbol_swap V w₂ u]

@[simp]
theorem tameSymbol_one_left (w : Fˣ) : tameSymbol V 1 w = 1 := by
  simpa using (congrArg (· * (tameSymbol V 1 w)⁻¹) (tameSymbol_mul_left V 1 1 w)).symm

@[simp]
theorem tameSymbol_one_right (u : Fˣ) : tameSymbol V u 1 = 1 := by
  rw [tameSymbol_swap V 1 u, tameSymbol_one_left, inv_one]

@[simp]
theorem tameSymbol_inv_left (u w : Fˣ) : tameSymbol V u⁻¹ w = (tameSymbol V u w)⁻¹ :=
  mul_eq_one_iff_eq_inv.mp (by rw [← tameSymbol_mul_left, inv_mul_cancel, tameSymbol_one_left])

@[simp]
theorem tameSymbol_inv_right (u w : Fˣ) : tameSymbol V u w⁻¹ = (tameSymbol V u w)⁻¹ :=
  mul_eq_one_iff_eq_inv.mp (by rw [← tameSymbol_mul_right, inv_mul_cancel, tameSymbol_one_right])

/-- Left integer-power rule `tameSymbol V (u ^ m) w = (tameSymbol V u w) ^ m`. -/
theorem tameSymbol_zpow_left (u w : Fˣ) (m : ℤ) :
    tameSymbol V (u ^ m) w = (tameSymbol V u w) ^ m :=
  map_zpow ({ toFun := fun x ↦ tameSymbol V x w
              map_one' := tameSymbol_one_left V w
              map_mul' := fun x y ↦ tameSymbol_mul_left V x y w } : Fˣ →* kˣ) u m

/-- Right integer-power rule `tameSymbol V u (w ^ n) = (tameSymbol V u w) ^ n`. -/
theorem tameSymbol_zpow_right (u w : Fˣ) (n : ℤ) :
    tameSymbol V u (w ^ n) = (tameSymbol V u w) ^ n :=
  map_zpow ({ toFun := fun y ↦ tameSymbol V u y
              map_one' := tameSymbol_one_right V u
              map_mul' := fun x y ↦ tameSymbol_mul_right V u x y } : Fˣ →* kˣ) w n

/-- Uniformizer evaluation `tameSymbol V u π = V.resUnit u hu` when `ord u = 0`, `ord π = 1`. -/
theorem tameSymbol_unit_uniformizer {u π : Fˣ} (hu : V.ord u = 0) (hπ : V.ord π = 1) :
    tameSymbol V u π = V.resUnit u hu := by
  unfold tameSymbol
  have hrat : u ^ V.ord π * π ^ (-V.ord u) = u := by
    rw [hπ, hu, zpow_one, neg_zero, zpow_zero, mul_one]
  rw [show (-1 : kˣ) ^ (V.ord u * V.ord π) = 1 by rw [hu, zero_mul, zpow_zero], one_mul,
    V.resUnit_congr hrat _ hu]

/-- Uniformizer evaluation `tameSymbol V π u = (V.resUnit u hu)⁻¹` when `ord π = 1`, `ord u = 0`. -/
theorem tameSymbol_uniformizer_unit {π u : Fˣ} (hπ : V.ord π = 1) (hu : V.ord u = 0) :
    tameSymbol V π u = (V.resUnit u hu)⁻¹ := by
  rw [tameSymbol_swap V u π, tameSymbol_unit_uniformizer V hu hπ]

/-- First-principles parity proof of `tameSymbol V u (-u) = 1` via evenness of `n^2 - n`. -/
@[simp]
theorem tameSymbol_neg_self (u : Fˣ) : tameSymbol V u (-u) = 1 := by
  unfold tameSymbol
  set n : ℤ := V.ord u
  have hord_neg : V.ord (-u) = n := V.ord_neg u
  have hrat : u ^ V.ord (-u) * (-u) ^ (-V.ord u) = (-1 : Fˣ) ^ (-n) := by
    rw [hord_neg, show (-u : Fˣ) = (-1 : Fˣ) * u from Units.ext (by simp), mul_zpow,
      ← mul_assoc, mul_comm (u ^ n), mul_assoc, zpow_neg u n, mul_inv_cancel, mul_one]
  have h0 : V.ord ((-1 : Fˣ) ^ (-n)) = 0 := by rw [V.ord_zpow, V.ord_neg_one, mul_zero]
  rw [V.resUnit_congr hrat _ h0, V.resUnit_zpow V.ord_neg_one (-n) h0, V.resUnit_neg_one,
    hord_neg, ← zpow_add]
  have heven : ∃ m : ℤ, n * n + -n = 2 * m := by
    rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨2 * m * m - m, ?_⟩
      rw [hm]
      ring
    · refine ⟨2 * m * m + m, ?_⟩
      rw [hm]
      ring
  rcases heven with ⟨m, hm⟩
  rw [hm, zpow_mul, show (-1 : kˣ) ^ (2 : ℤ) = 1 from Units.ext (by simp), one_zpow]

/-- Full first-principles proof of the Steinberg relation `tameSymbol V u (1 - u) = 1` across
all discrete-valuation regimes (`ord u > 0`, `ord u = 0`, and `ord u < 0`). -/
theorem tameSymbol_steinberg (u : Fˣ) (h : IsUnit (1 - (u : F))) :
    tameSymbol V u h.unit = 1 := by
  have hpos_case : ∀ {v : Fˣ}, 0 < V.ord v →
      ∀ hv : IsUnit (1 - (v : F)), tameSymbol V v hv.unit = 1 := by
    intro v hv_pos hv
    rcases V.resUnit_one_sub_of_pos hv_pos with ⟨hne, hord0, hres1⟩
    rw [show hv.unit = Units.mk0 (1 - (v : F)) hne from Units.ext (by simp)]
    unfold tameSymbol
    let w₀ : Fˣ := Units.mk0 (1 - (v : F)) hne
    change (-1 : kˣ) ^ (V.ord v * V.ord w₀) *
      V.resUnit (v ^ V.ord w₀ * w₀ ^ (-V.ord v)) (V.ord_tameRatio v w₀) = 1
    have hrat : v ^ V.ord w₀ * w₀ ^ (-V.ord v) = w₀ ^ (-V.ord v) := by
      rw [hord0, zpow_zero, one_mul]
    have hw0 : V.ord (w₀ ^ (-V.ord v)) = 0 := by rw [V.ord_zpow, hord0, mul_zero]
    rw [show (-1 : kˣ) ^ (V.ord v * V.ord w₀) = 1 by rw [hord0, mul_zero, zpow_zero], one_mul,
      V.resUnit_congr hrat _ hw0, V.resUnit_zpow hord0 (-V.ord v) hw0, hres1, one_zpow]
  rcases lt_trichotomy 0 (V.ord u) with hgt | hzero | hlt
  · exact hpos_case hgt h
  · have hu0 : V.ord u = 0 := hzero.symm
    let w : Fˣ := h.unit
    have hw_val : (w : F) = 1 - (u : F) := IsUnit.unit_spec h
    have hadd_eq : ((1 : Fˣ) : F) + ((-u : Fˣ) : F) = (w : F) :=
      (sub_eq_add_neg 1 (u : F)).symm.trans hw_val.symm
    have hw_nonneg : 0 ≤ V.ord w := by
      have hadd_ne : ((1 : Fˣ) : F) + ((-u : Fˣ) : F) ≠ 0 := hadd_eq.symm ▸ w.ne_zero
      have hm := V.ord_add_ge_min 1 (-u) hadd_ne
      rwa [show Units.mk0 _ hadd_ne = w from Units.ext hadd_eq,
        V.ord_one, V.ord_neg, hu0, min_self] at hm
    rcases lt_or_eq_of_le hw_nonneg with hw_pos | hw0
    · have hu_eq_sub : (u : F) = 1 - (w : F) := by
        rw [hw_val]
        ring
      have hu_sub : IsUnit (1 - (w : F)) := hu_eq_sub ▸ u.isUnit
      have hsymm := hpos_case hw_pos hu_sub
      rw [show hu_sub.unit = u from Units.ext (by simp [hw_val])] at hsymm
      change tameSymbol V u w = 1
      rw [tameSymbol_swap V w u, hsymm, inv_one]
    · have hw_zero : V.ord w = 0 := hw0.symm
      change tameSymbol V u w = 1
      unfold tameSymbol
      have hrat1 : u ^ V.ord w * w ^ (-V.ord u) = 1 := by
        rw [hu0, hw_zero, zpow_zero, neg_zero, zpow_zero, mul_one]
      rw [show (-1 : kˣ) ^ (V.ord u * V.ord w) = 1 by rw [hu0, zero_mul, zpow_zero],
        one_mul, V.resUnit_congr hrat1 _ V.ord_one, V.resUnit_one]
  · have hinv_pos : 0 < V.ord u⁻¹ := by
      rw [V.ord_inv]
      omega
    rcases V.resUnit_one_sub_of_pos hinv_pos with ⟨huinv_ne1, _, _⟩
    let w' : Fˣ := Units.mk0 (1 - ((u⁻¹ : Fˣ) : F)) huinv_ne1
    have htame_inv : tameSymbol V u⁻¹ w' = 1 := by
      have hw'_isUnit : IsUnit (1 - ((u⁻¹ : Fˣ) : F)) := w'.isUnit
      have heq : hw'_isUnit.unit = w' := Units.ext (by simp [w'])
      rw [← heq]
      exact hpos_case hinv_pos hw'_isUnit
    have htame_u_w' : tameSymbol V u w' = 1 :=
      inv_eq_one.mp (by rwa [tameSymbol_inv_left] at htame_inv)
    have hfactor : h.unit = (-u) * w' := Units.ext <| by
      rw [IsUnit.unit_spec]
      simp only [w', Units.val_mul, Units.val_neg, Units.val_mk0, Units.val_inv_eq_inv_val]
      calc
        1 - (u : F) = -(u : F) + (u : F) * (u : F)⁻¹ := by
          rw [mul_inv_cancel₀ u.ne_zero]
          ring
        _ = -(u : F) * (1 - (u : F)⁻¹) := by ring
    rw [hfactor, tameSymbol_mul_right, tameSymbol_neg_self, htame_u_w', mul_one]

/-- `Additive.ofMul ∘ tameSymbol V` is a Steinberg bimultiplicative map into `Additive kˣ`. -/
theorem isSteinbergBimult_tameSymbol :
    IsSteinbergBimult (fun p : Fˣ × Fˣ ↦ Additive.ofMul (tameSymbol V p.1 p.2)) :=
  IsSteinbergBimult.of_neg_unit
    (fun u₁ u₂ w ↦ by simp only [tameSymbol_mul_left, ofMul_mul])
    (fun u w₁ w₂ ↦ by simp only [tameSymbol_mul_right, ofMul_mul])
    (fun u ↦ by simp only [tameSymbol_neg_self, ofMul_one])
    (fun u h ↦ by simp only [tameSymbol_steinberg, ofMul_one])

/-- Universal tame residue homomorphism `∂_V : MilnorSymbK2 F →+ Additive kˣ`. -/
def tameResidueHom : MilnorSymbK2 F →+ Additive kˣ :=
  MilnorSymbK2.lift ⟨fun p ↦ Additive.ofMul (tameSymbol V p.1 p.2), isSteinbergBimult_tameSymbol V⟩

/-- Evaluation of `tameResidueHom V` on `milnorSymb u w`. -/
theorem tameResidueHom_milnorSymb (u w : Fˣ) :
    tameResidueHom V (milnorSymb u w) = Additive.ofMul (tameSymbol V u w) :=
  MilnorSymbK2.lift_milnorSymb _ u w

/-- Surjectivity of `tameResidueHom V` whenever `V.res` is surjective. -/
theorem tameResidueHom_surjective (hsurj : Function.Surjective V.res) :
    Function.Surjective (tameResidueHom V) := by
  intro y
  let c : kˣ := Additive.toMul y
  rcases hsurj (c : k) with ⟨x, hx⟩
  rcases V.ord_surjective 1 with ⟨π, hπ⟩
  have hx_ne0 : (x : F) ≠ 0 := fun h0 ↦ by
    rw [show x = 0 from Subtype.ext h0, map_zero] at hx
    exact c.ne_zero hx.symm
  have hord0 : V.ord (Units.mk0 (x : F) hx_ne0) = 0 := by
    have hge := x.2 hx_ne0
    have hnpos : ¬ 0 < V.ord (Units.mk0 (x : F) hx_ne0) := fun hpos ↦ c.ne_zero <|
      hx.symm.trans <| (V.res_eq_zero_iff x).mpr (fun hx' ↦ by
        rwa [show Units.mk0 (x : F) hx' = Units.mk0 (x : F) hx_ne0 from Units.ext rfl])
    omega
  refine ⟨milnorSymb (Units.mk0 (x : F) hx_ne0) π, ?_⟩
  rw [tameResidueHom_milnorSymb, tameSymbol_unit_uniformizer V hord0 hπ,
    show V.resUnit (Units.mk0 (x : F) hx_ne0) hord0 = c from Units.ext hx, ofMul_toMul]

end TameSymbolProperties

/-! ### 2. `p`-adic Tame Residue on `ℚ` and Nontriviality of `MilnorSymbK2 ℚ` -/

section RatPadicResidue

/-- Mod-`p` rational reduction `(r.num : ZMod p) / (r.den : ZMod p)` on `ℚ`. -/
def ratPadicResFun (p : ℕ) [Fact p.Prime] (r : ℚ) : ZMod p :=
  (r.num : ZMod p) / (r.den : ZMod p)

private theorem rat_den_zmod_ne_zero_iff_val (p : ℕ) [Fact p.Prime] (r : ℚ) :
    (r.den : ZMod p) ≠ 0 ↔ ∀ hr : r ≠ 0, 0 ≤ padicValRat p (Units.mk0 r hr) := by
  have hp : p.Prime := Fact.out
  rw [Ne, ZMod.natCast_eq_zero_iff]
  by_cases hr0 : r = 0
  · subst hr0
    simp [hp.not_dvd_one]
  · refine ⟨fun hndvd _ ↦ ?_, fun hge hdvd ↦ ?_⟩
    · change 0 ≤ padicValRat p r
      rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hndvd]
      simp
    · have hge' : 0 ≤ padicValRat p r := hge hr0
      have hndvd_num : ¬ (p : ℤ) ∣ r.num := fun hdz ↦
        hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdz) hdvd)
      have hn0 := padicValInt.eq_zero_of_not_dvd hndvd_num
      have hd1 := one_le_multiplicity_of_dvd r.den_nz hdvd
      rw [padicValRat_def, hn0] at hge'
      omega

private theorem ratPadicResFun_eq_div (p : ℕ) [Fact p.Prime] {r : ℚ}
    (hr : (r.den : ZMod p) ≠ 0) {a b : ℤ} (hb : (b : ZMod p) ≠ 0) (heq : (a : ℚ) / (b : ℚ) = r) :
    ratPadicResFun p r = (a : ZMod p) / (b : ZMod p) := by
  have hb_ne0 : (b : ℚ) ≠ 0 := fun h0 ↦ hb (by rw [Int.cast_eq_zero.mp h0, Int.cast_zero])
  have hcross_z : r.num * b = a * (r.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz) hb_ne0).mp
      ((Rat.num_div_den r).trans heq.symm)
  exact (div_eq_div_iff hr hb).mpr
    (by simpa [Int.cast_mul] using congrArg (Int.cast (R := ZMod p)) hcross_z)

/-- Unconditional concrete discrete valuation residue structure on `ℚ` at any prime `p`. -/
noncomputable def ratPadicResidue (p : ℕ) [Fact p.Prime] :
    DiscreteValResidue ℚ (ZMod p) where
  ord u := padicValRat p (u : ℚ)
  ord_mul u w := padicValRat.mul u.ne_zero w.ne_zero
  ord_surjective n := by
    have hp : p.Prime := Fact.out
    let π : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
    refine ⟨π ^ n, ?_⟩
    change padicValRat p ((π ^ n : ℚˣ) : ℚ) = n
    rw [Units.val_zpow_eq_zpow_val, padicValRat.zpow]
    change n * padicValRat p (p : ℚ) = n
    rw [padicValRat.self hp.one_lt, mul_one]
  ord_add_ge_min _ _ h := by
    simpa only [Units.val_mk0] using padicValRat.min_le_padicValRat_add h
  res :=
    { toFun := fun x ↦ ratPadicResFun p (x : ℚ)
      map_one' := by simp [ratPadicResFun]
      map_mul' := fun x y ↦ by
        have hxd := (rat_den_zmod_ne_zero_iff_val p (x : ℚ)).mpr x.2
        have hyd := (rat_den_zmod_ne_zero_iff_val p (y : ℚ)).mpr y.2
        have hxyd := (rat_den_zmod_ne_zero_iff_val p ((x : ℚ) * (y : ℚ))).mpr (x * y).2
        have hprod_ne : (((x : ℚ).den * (y : ℚ).den : ℤ) : ZMod p) ≠ 0 := by
          push_cast
          exact mul_ne_zero hxd hyd
        have hdiv : (((x : ℚ).num * (y : ℚ).num : ℤ) : ℚ) /
            (((x : ℚ).den * (y : ℚ).den : ℤ) : ℚ) = (x : ℚ) * (y : ℚ) := by
          push_cast
          rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
        change ratPadicResFun p ((x : ℚ) * (y : ℚ)) = _
        rw [ratPadicResFun_eq_div p hxyd hprod_ne hdiv]
        unfold ratPadicResFun
        push_cast
        exact mul_div_mul_comm _ _ _ _
      map_zero' := by simp [ratPadicResFun]
      map_add' := fun x y ↦ by
        have hxd := (rat_den_zmod_ne_zero_iff_val p (x : ℚ)).mpr x.2
        have hyd := (rat_den_zmod_ne_zero_iff_val p (y : ℚ)).mpr y.2
        have hxyd := (rat_den_zmod_ne_zero_iff_val p ((x : ℚ) + (y : ℚ))).mpr (x + y).2
        have hprod_ne : (((x : ℚ).den * (y : ℚ).den : ℤ) : ZMod p) ≠ 0 := by
          push_cast
          exact mul_ne_zero hxd hyd
        have hdiv : (((x : ℚ).num * (y : ℚ).den + (x : ℚ).den * (y : ℚ).num : ℤ) : ℚ) /
            (((x : ℚ).den * (y : ℚ).den : ℤ) : ℚ) = (x : ℚ) + (y : ℚ) := by
          push_cast
          rw [← div_add_div ((x : ℚ).num : ℚ) ((y : ℚ).num : ℚ)
            (Nat.cast_ne_zero.mpr (x : ℚ).den_nz) (Nat.cast_ne_zero.mpr (y : ℚ).den_nz),
            Rat.num_div_den, Rat.num_div_den]
        change ratPadicResFun p ((x : ℚ) + (y : ℚ)) = _
        rw [ratPadicResFun_eq_div p hxyd hprod_ne hdiv]
        unfold ratPadicResFun
        push_cast
        exact (div_add_div _ _ hxd hyd).symm }
  res_eq_zero_iff x := by
    have hp : p.Prime := Fact.out
    have hxd := (rat_den_zmod_ne_zero_iff_val p (x : ℚ)).mpr x.2
    have hndvd : ¬ p ∣ (x : ℚ).den := by rwa [Ne, ZMod.natCast_eq_zero_iff] at hxd
    change ratPadicResFun p (x : ℚ) = 0 ↔ ∀ hx0 : (x : ℚ) ≠ 0, 0 < padicValRat p (x : ℚ)
    unfold ratPadicResFun
    rw [div_eq_zero_iff, or_iff_left hxd, ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_cases hx0 : (x : ℚ) = 0
    · simp [hx0]
    · refine ⟨fun hdvd _ ↦ ?_, fun hpos ↦ ?_⟩
      · rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hndvd]
        have hne0 : padicValInt p (x : ℚ).num ≠ 0 := by
          rw [Ne, padicValInt.eq_zero_iff]
          push Not
          exact ⟨hp.ne_one, Rat.num_ne_zero.mpr hx0, hdvd⟩
        omega
      · have hp' := hpos hx0
        rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hndvd] at hp'
        by_contra hndvd_num
        rw [padicValInt.eq_zero_of_not_dvd hndvd_num] at hp'
        omega

/-- Surjectivity of `(ratPadicResidue p).res` onto `ZMod p`. -/
theorem ratPadicResidue_res_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (ratPadicResidue p).res := fun c ↦
  ⟨⟨((c.val : ℕ) : ℚ), fun _ ↦ zero_le_padicValRat_of_nat c.val⟩, by
    change ratPadicResFun p ((c.val : ℕ) : ℚ) = c
    unfold ratPadicResFun
    rw [Rat.num_natCast, Rat.den_natCast]
    simp⟩

/-- Surjectivity of `tameResidueHom (ratPadicResidue p)` onto `Additive (ZMod p)ˣ`. -/
theorem ratPadicTameResidue_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (tameResidueHom (ratPadicResidue p)) :=
  tameResidueHom_surjective (ratPadicResidue p) (ratPadicResidue_res_surjective p)

/-- Explicit `p`-adic tame symbol `∂_p(p, -1) = -1` in `(ZMod p)ˣ`. -/
theorem tameSymbol_ratPadic_prime_neg_one (p : ℕ) [Fact p.Prime] :
    tameSymbol (ratPadicResidue p)
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) (-1 : ℚˣ) =
      (-1 : (ZMod p)ˣ) := by
  have hp : p.Prime := Fact.out
  have hπ : (ratPadicResidue p).ord (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) = 1 :=
    padicValRat.self hp.one_lt
  rw [tameSymbol_uniformizer_unit (ratPadicResidue p) hπ (ratPadicResidue p).ord_neg_one,
    (ratPadicResidue p).resUnit_neg_one]
  exact Units.ext (by simp)

/-- For every odd prime `p`, the Milnor symbol `{p, -1}` is nonzero in `MilnorSymbK2 ℚ`. -/
theorem milnorSymb_rat_prime_neg_one_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    milnorSymb (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      (-1 : ℚˣ) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have img := congrArg (tameResidueHom (ratPadicResidue p)) h0
  rw [tameResidueHom_milnorSymb, map_zero, tameSymbol_ratPadic_prime_neg_one] at img
  have hval : (-1 : ZMod p) = 1 := congrArg Units.val (Additive.ofMul.injective img)
  have htwo0 : (2 : ZMod p) = 0 :=
    calc
      (2 : ZMod p) = 1 + 1 := by ring
      _ = (-1 : ZMod p) + 1 := congrArg (· + 1) hval.symm
      _ = 0 := neg_add_cancel 1
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo0))
    hp.two_le)

/-- For every prime `p`, `a ↦ tameSymbol (ratPadicResidue p) a p` is surjective onto `(ZMod p)ˣ`. -/
theorem tameSymbol_ratPadic_surjective_units (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    ∃ a : ℚˣ, tameSymbol (ratPadicResidue p) a
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) = c := by
  have hp : p.Prime := Fact.out
  let m : ℕ := (c : ZMod p).val
  have hm_cast : (m : ZMod p) = (c : ZMod p) := ZMod.natCast_zmod_val (c : ZMod p)
  have hm_ne0 : m ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hm_cast
    exact c.ne_zero hm_cast.symm
  have hm_ndvd : ¬ p ∣ m := by
    rw [← ZMod.natCast_eq_zero_iff, hm_cast]
    exact c.ne_zero
  let a : ℚˣ := Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm_ne0)
  have ha_ord : (ratPadicResidue p).ord a = 0 := by
    change padicValRat p (m : ℚ) = 0
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hm_ndvd, Nat.cast_zero]
  have hπ_ord :
      (ratPadicResidue p).ord (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) = 1 :=
    padicValRat.self hp.one_lt
  refine ⟨a, ?_⟩
  rw [tameSymbol_unit_uniformizer (ratPadicResidue p) ha_ord hπ_ord]
  apply Units.ext
  change ratPadicResFun p (m : ℚ) = (c : ZMod p)
  simpa [ratPadicResFun] using hm_cast

/-- Unconditional theorem that `MilnorSymbK2 ℚ` is nontrivial, witnessed by `{3, -1} ≠ 0`. -/
theorem nontrivial_milnorSymbK2_rat : Nontrivial (MilnorSymbK2 ℚ) :=
  ⟨⟨milnorSymb (Units.mk0 ((3 : ℕ) : ℚ) (by norm_num)) (-1 : ℚˣ), 0,
    @milnorSymb_rat_prime_neg_one_ne_zero 3 ⟨Nat.prime_three⟩ (by decide)⟩⟩

end RatPadicResidue

/-! ### 3. Boundary Tame Residue Formulas for Smoothed Cup Products -/

section BoundaryTameFormula

variable {F : Type u} {k : Type v} [Field F] [Field k] (V : DiscreteValResidue F k)

/-- Discrete valuation of a `c`-smoothed unit: `V.ord (_c u) = c ^ 2 * V.ord u - V.ord (σ • u)`. -/
theorem ord_smoothUnit {G : Type w} [Monoid G] [MulSemiringAction G F]
    (c : ℤ) (σ : G) (u : Fˣ) :
    V.ord (smoothUnit c σ u) = c ^ 2 * V.ord u - V.ord (ringActUnit σ u) := by
  rw [smoothUnit_def, V.ord_mul, V.ord_zpow, V.ord_inv, sub_eq_add_neg]

/-- Additive boundary tame residue formula `∂_V {_c g₁, _d g₂}` in `Additive kˣ`. -/
theorem tameResidueHom_smoothedCup {G : Type w} [Monoid G] [MulSemiringAction G F]
    (c : ℤ) (σ : G) (d : ℤ) (τ : G) (g₁ g₂ : Fˣ) :
    tameResidueHom V (smoothedCup c σ d τ g₁ g₂) =
      (c ^ 2 * d ^ 2) • tameResidueHom V (milnorSymb g₁ g₂) -
        (c ^ 2) • tameResidueHom V (milnorSymb g₁ (ringActUnit τ g₂)) -
        (d ^ 2) • tameResidueHom V (milnorSymb (ringActUnit σ g₁) g₂) +
        tameResidueHom V (milnorSymb (ringActUnit σ g₁) (ringActUnit τ g₂)) := by
  rw [smoothedCup_eq_bilinear]
  simp only [map_add, map_sub, map_zsmul]

/-- Boundary tame symbol formula for Beilinson's `(c, d)`-smoothed cup product in `kˣ`. -/
theorem tameSymbol_smoothedCup {G : Type w} [Monoid G] [MulSemiringAction G F]
    (c : ℤ) (σ : G) (d : ℤ) (τ : G) (g₁ g₂ : Fˣ) :
    tameSymbol V (smoothUnit c σ g₁) (smoothUnit d τ g₂) =
      (tameSymbol V g₁ g₂) ^ (c ^ 2 * d ^ 2) *
        ((tameSymbol V g₁ (ringActUnit τ g₂)) ^ (c ^ 2))⁻¹ *
        ((tameSymbol V (ringActUnit σ g₁) g₂) ^ (d ^ 2))⁻¹ *
        tameSymbol V (ringActUnit σ g₁) (ringActUnit τ g₂) := by
  have hhom := tameResidueHom_smoothedCup V c σ d τ g₁ g₂
  rw [smoothedCup_def] at hhom
  simp only [tameResidueHom_milnorSymb] at hhom
  simpa [toMul_add, toMul_sub, toMul_zsmul, div_eq_mul_inv, mul_assoc] using
    congrArg Additive.toMul hhom

/-- Galois equivariance of `tameSymbol` along compatible endomorphisms `(α, α_res)`. -/
theorem tameSymbol_map_of_compat (α : F →+* F) (α_res : k →+* k)
    (hord : ∀ u : Fˣ, V.ord (Units.map α.toMonoidHom u) = V.ord u)
    (hres : ∀ (u : Fˣ) (hu : V.ord u = 0),
      V.resUnit (Units.map α.toMonoidHom u) (by rw [hord, hu]) =
        Units.map α_res.toMonoidHom (V.resUnit u hu))
    (u w : Fˣ) :
    tameSymbol V (Units.map α.toMonoidHom u) (Units.map α.toMonoidHom w) =
      Units.map α_res.toMonoidHom (tameSymbol V u w) := by
  unfold tameSymbol
  rw [map_mul]
  congr 1
  · rw [map_zpow, show Units.map α_res.toMonoidHom (-1 : kˣ) = -1 from Units.ext (by simp),
      hord u, hord w]
  · have hrat :
        (Units.map α.toMonoidHom u) ^ V.ord (Units.map α.toMonoidHom w) *
            (Units.map α.toMonoidHom w) ^ (-V.ord (Units.map α.toMonoidHom u)) =
          Units.map α.toMonoidHom (u ^ V.ord w * w ^ (-V.ord u)) := by
      rw [hord u, hord w, map_mul, map_zpow, map_zpow]
    rw [V.resUnit_congr hrat _ (by rw [hord, V.ord_tameRatio]),
      hres (u ^ V.ord w * w ^ (-V.ord u)) (V.ord_tameRatio u w)]

/-- Galois equivariance of `tameResidueHom V` on `MilnorSymbK2 F`. -/
theorem tameResidueHom_map_of_compat (α : F →+* F) (α_res : k →+* k)
    (hord : ∀ u : Fˣ, V.ord (Units.map α.toMonoidHom u) = V.ord u)
    (hres : ∀ (u : Fˣ) (hu : V.ord u = 0),
      V.resUnit (Units.map α.toMonoidHom u) (by rw [hord, hu]) =
        Units.map α_res.toMonoidHom (V.resUnit u hu))
    (z : MilnorSymbK2 F) :
    tameResidueHom V (MilnorSymbK2.map α z) =
      Additive.ofMul (Units.map α_res.toMonoidHom (Additive.toMul (tameResidueHom V z))) := by
  let rhs : MilnorSymbK2 F →+ Additive kˣ :=
    { toFun := fun x ↦
        Additive.ofMul (Units.map α_res.toMonoidHom (Additive.toMul (tameResidueHom V x)))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [toMul_add, ofMul_mul] }
  have heq : (tameResidueHom V).comp (MilnorSymbK2.map α) = rhs :=
    MilnorSymbK2.hom_ext (fun u w ↦ by
      simp only [rhs, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        MilnorSymbK2.map_milnorSymb, tameResidueHom_milnorSymb, toMul_ofMul]
      rw [tameSymbol_map_of_compat V α α_res hord hres u w])
  exact DFunLike.congr_fun heq z

/-- Cusp specialization of `∂_V {_c g₁, _d g₂}` when `σ, τ` leave the tame pairings invariant:
the tame symbol scales by exponent `(c ^ 2 - 1) * (d ^ 2 - 1)`. -/
theorem tameSymbol_smoothedCup_of_invariant_res {G : Type w} [Monoid G] [MulSemiringAction G F]
    (c : ℤ) (σ : G) (d : ℤ) (τ : G) {g₁ g₂ : Fˣ}
    (hσ_tame : tameSymbol V (ringActUnit σ g₁) g₂ = tameSymbol V g₁ g₂)
    (hτ_tame : tameSymbol V g₁ (ringActUnit τ g₂) = tameSymbol V g₁ g₂)
    (hστ_tame : tameSymbol V (ringActUnit σ g₁) (ringActUnit τ g₂) = tameSymbol V g₁ g₂) :
    tameSymbol V (smoothUnit c σ g₁) (smoothUnit d τ g₂) =
      (tameSymbol V g₁ g₂) ^ ((c ^ 2 - 1) * (d ^ 2 - 1)) := by
  rw [tameSymbol_smoothedCup, hσ_tame, hτ_tame, hστ_tame, ← zpow_neg, ← zpow_neg,
    ← zpow_add, ← zpow_add]
  conv_lhs =>
    rhs
    rw [(zpow_one (tameSymbol V g₁ g₂)).symm]
  rw [← zpow_add]
  congr 1
  ring

end BoundaryTameFormula

end DiscreteValuationTame

/-! ### 4. Sharpness Counterexamples: Necessity of the Sign Factor `(-1)^(ord u * ord w)` -/

section SharpnessCounterexamples

/-- The naive *unsigned tame ratio* `res(u^(ord w) * w^(-ord u)) ∈ kˣ` omitting the sign factor
`(-1)^(ord u * ord w)`. -/
def unsignedTameSymbol {F : Type u} {k : Type v} [Field F] [Field k]
    (V : DiscreteValResidue F k) (u w : Fˣ) : kˣ :=
  V.resUnit (u ^ V.ord w * w ^ (-V.ord u)) (V.ord_tameRatio u w)

private theorem tameSymbol_eq_sign_mul_unsigned {F : Type u} {k : Type v} [Field F] [Field k]
    (V : DiscreteValResidue F k) (u w : Fˣ) :
    tameSymbol V u w = (-1 : kˣ) ^ (V.ord u * V.ord w) * unsignedTameSymbol V u w := rfl

/-- General negative-valuation calculation: for any uniformizer `π` (`V.ord π = 1`), setting
`u = π⁻¹` (`V.ord u = -1`) gives `unsignedTameSymbol V π⁻¹ (1 - π⁻¹) = -1` in `kˣ`. -/
theorem unsignedTameSymbol_inv_uniformizer_one_sub {F : Type u} {k : Type v} [Field F] [Field k]
    (V : DiscreteValResidue F k) {π : Fˣ} (hπ : V.ord π = 1) :
    ∃ hne : 1 - ((π⁻¹ : Fˣ) : F) ≠ 0,
      unsignedTameSymbol V π⁻¹ (Units.mk0 (1 - ((π⁻¹ : Fˣ) : F)) hne) = -1 := by
  have hne : 1 - ((π⁻¹ : Fˣ) : F) ≠ 0 := fun h0 ↦ by
    have hord := congrArg V.ord (Units.ext (sub_eq_zero.mp h0).symm : π⁻¹ = 1)
    rw [V.ord_inv, hπ, V.ord_one] at hord
    omega
  refine ⟨hne, ?_⟩
  let w : Fˣ := Units.mk0 (1 - ((π⁻¹ : Fˣ) : F)) hne
  have hord_u : V.ord π⁻¹ = -1 := by rw [V.ord_inv, hπ]
  have htame1 : tameSymbol V π⁻¹ w = 1 := by
    have hw_u : IsUnit (1 - ((π⁻¹ : Fˣ) : F)) := w.isUnit
    have heq : hw_u.unit = w := Units.ext (by simp [w])
    rw [← heq]
    exact tameSymbol_steinberg V π⁻¹ hw_u
  have hord_w : V.ord w = -1 := by
    rcases V.resUnit_one_sub_of_pos (u := π) (by omega) with ⟨hne_π, hord_1π, _⟩
    have hfac : w = (-π⁻¹) * Units.mk0 (1 - (π : F)) hne_π := Units.ext <| by
      simp only [w, Units.val_mul, Units.val_neg, Units.val_mk0, Units.val_inv_eq_inv_val]
      calc
        1 - (π : F)⁻¹ = -(π : F)⁻¹ + (π : F)⁻¹ * (π : F) := by
          rw [inv_mul_cancel₀ π.ne_zero]
          ring
        _ = -(π : F)⁻¹ * (1 - (π : F)) := by ring
    rw [hfac, V.ord_mul, V.ord_neg, hord_u, hord_1π, add_zero]
  rw [tameSymbol_eq_sign_mul_unsigned, hord_u, hord_w,
    show (-1 : kˣ) ^ ((-1 : ℤ) * (-1 : ℤ)) = -1 by norm_num] at htame1
  simpa [w, ← mul_assoc, show (-1 : kˣ) * (-1 : kˣ) = 1 from Units.ext (by simp)] using
    congrArg ((-1 : kˣ) * ·) htame1

/-- Whenever `2 ≠ 0` in `k`, `unsignedTameSymbol V π⁻¹ (1 - π⁻¹) ≠ 1`. -/
theorem unsignedTameSymbol_inv_uniformizer_ne_one {F : Type u} {k : Type v} [Field F] [Field k]
    (V : DiscreteValResidue F k) (hchar : (2 : k) ≠ 0) {π : Fˣ} (hπ : V.ord π = 1) :
    ∃ hne : 1 - ((π⁻¹ : Fˣ) : F) ≠ 0,
      unsignedTameSymbol V π⁻¹ (Units.mk0 (1 - ((π⁻¹ : Fˣ) : F)) hne) ≠ 1 := by
  rcases unsignedTameSymbol_inv_uniformizer_one_sub V hπ with ⟨hne, heq⟩
  refine ⟨hne, fun hm1 ↦ hchar ?_⟩
  rw [heq] at hm1
  have hval : (-1 : k) = 1 := congrArg Units.val hm1
  calc
    (2 : k) = 1 + 1 := by ring
    _ = (-1 : k) + 1 := congrArg (· + 1) hval.symm
    _ = 0 := neg_add_cancel 1

/-- Concrete `3`-adic discrete valuation residue structure on `ℚ` with residue field `ZMod 3`. -/
noncomputable def ratThreeResidue : DiscreteValResidue ℚ (ZMod 3) :=
  @ratPadicResidue 3 ⟨Nat.prime_three⟩

/-- Explicit unit `u = 1/3 ∈ ℚˣ` for the `3`-adic sharpness counterexample. -/
def ratOneThirdUnit : ℚˣ := Units.mk0 (1 / 3 : ℚ) (by norm_num)

/-- Explicit complementary unit `1 - u = 2/3 ∈ ℚˣ` for the `3`-adic sharpness counterexample. -/
def ratTwoThirdsUnit : ℚˣ := Units.mk0 (2 / 3 : ℚ) (by norm_num)

private theorem ratThreeResidue_ord (u : ℚˣ) :
    ratThreeResidue.ord u = padicValRat 3 (u : ℚ) :=
  rfl

private theorem ord_rat_three_uniformizer :
    ratThreeResidue.ord (Units.mk0 ((3 : ℕ) : ℚ) (by norm_num)) = 1 := by
  rw [ratThreeResidue_ord, Units.val_mk0]
  exact padicValRat.self (p := 3) (by decide)

/-- At `p = 3`, `ord_3(1/3) = -1`. -/
theorem ord_rat_one_third_three : ratThreeResidue.ord ratOneThirdUnit = -1 := by
  rw [show ratOneThirdUnit = (Units.mk0 ((3 : ℕ) : ℚ) (by norm_num))⁻¹ from
    Units.ext (by norm_num [ratOneThirdUnit]), ratThreeResidue.ord_inv, ord_rat_three_uniformizer]

/-- At `p = 3`, `ord_3(2/3) = -1`. -/
theorem ord_rat_two_thirds_three : ratThreeResidue.ord ratTwoThirdsUnit = -1 := by
  have hfac : ratTwoThirdsUnit = Units.mk0 ((2 : ℕ) : ℚ) (by norm_num) * ratOneThirdUnit :=
    Units.ext (by norm_num [ratTwoThirdsUnit, ratOneThirdUnit])
  have h2 : ratThreeResidue.ord (Units.mk0 ((2 : ℕ) : ℚ) (by norm_num)) = 0 := by
    rw [ratThreeResidue_ord, Units.val_mk0, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide), Nat.cast_zero]
  rw [hfac, ratThreeResidue.ord_mul, h2, ord_rat_one_third_three, zero_add]

/-- Explicit `p = 3` witness: at `u = 1/3` and `1 - u = 2/3`, the naive unsigned ratio gives
`2 ≡ -1 ≠ 1 (mod 3)` in `(ZMod 3)ˣ`. -/
theorem unsignedTameSymbol_rat_three_one_third_ne_one :
    unsignedTameSymbol ratThreeResidue ratOneThirdUnit ratTwoThirdsUnit =
      Units.mk0 (2 : ZMod 3) (by decide) ∧
    unsignedTameSymbol ratThreeResidue ratOneThirdUnit ratTwoThirdsUnit ≠ 1 := by
  rcases unsignedTameSymbol_inv_uniformizer_one_sub ratThreeResidue ord_rat_three_uniformizer with
    ⟨hne, heq⟩
  have hval : unsignedTameSymbol ratThreeResidue ratOneThirdUnit ratTwoThirdsUnit =
      Units.mk0 (2 : ZMod 3) (by decide) := by
    rw [show ratOneThirdUnit = (Units.mk0 ((3 : ℕ) : ℚ) (by norm_num))⁻¹ from
      Units.ext (by norm_num [ratOneThirdUnit]),
      show ratTwoThirdsUnit =
        Units.mk0 (1 - (((Units.mk0 ((3 : ℕ) : ℚ) (by norm_num))⁻¹ : ℚˣ) : ℚ)) hne from
        Units.ext (by norm_num [ratTwoThirdsUnit]),
      heq]
    decide
  refine ⟨hval, ?_⟩
  rw [hval]
  decide

/-- The unsigned `3`-adic tame ratio on `ℚˣ × ℚˣ` fails `IsSteinbergBimult`. -/
theorem not_isSteinbergBimult_unsignedTameSymbol_rat_three :
    ¬ IsSteinbergBimult (fun q : ℚˣ × ℚˣ ↦
      Additive.ofMul (unsignedTameSymbol ratThreeResidue q.1 q.2)) := fun hstein ↦ by
  have heq : 1 - (ratOneThirdUnit : ℚ) = (ratTwoThirdsUnit : ℚ) := by
    norm_num [ratOneThirdUnit, ratTwoThirdsUnit]
  have hsub : IsUnit (1 - (ratOneThirdUnit : ℚ)) := heq ▸ ratTwoThirdsUnit.isUnit
  have hzero := hstein.map_steinberg ratOneThirdUnit hsub
  rw [show hsub.unit = ratTwoThirdsUnit from Units.ext ((IsUnit.unit_spec hsub).trans heq)] at hzero
  exact unsignedTameSymbol_rat_three_one_third_ne_one.2 (Additive.ofMul.injective hzero)

/-- With the sign factor `(-1)^((-1)*(-1)) = -1`, the `3`-adic `tameSymbol` at `u = 1/3`,
`1 - u = 2/3` restores `-1 * 2 ≡ 1 (mod 3)`. -/
theorem tameSymbol_rat_three_one_third_eq_one :
    tameSymbol ratThreeResidue ratOneThirdUnit ratTwoThirdsUnit = 1 := by
  rw [tameSymbol_eq_sign_mul_unsigned, ord_rat_one_third_three,
    ord_rat_two_thirds_three, unsignedTameSymbol_rat_three_one_third_ne_one.1]
  decide

/-- In residue characteristic `2` (`(2 : k) = 0`), `unsignedTameSymbol` equals `tameSymbol`. -/
theorem unsignedTameSymbol_eq_tameSymbol_of_two_eq_zero {F : Type u} {k : Type v}
    [Field F] [Field k] (V : DiscreteValResidue F k) (hchar2 : (2 : k) = 0) (u w : Fˣ) :
    unsignedTameSymbol V u w = tameSymbol V u w := by
  rw [tameSymbol_eq_sign_mul_unsigned]
  have hm1 : (-1 : kˣ) = 1 := Units.ext <| by
    change (-1 : k) = 1
    calc
      (-1 : k) = -1 + (2 : k) := by rw [hchar2, add_zero]
      _ = 1 := by ring
  rw [hm1, one_zpow, one_mul]

end SharpnessCounterexamples

end NumberTheory.IwasawaTheory.KatoZeta
