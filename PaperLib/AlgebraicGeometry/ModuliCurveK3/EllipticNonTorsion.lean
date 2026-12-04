module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.EllipticPlumbing

/-!
# Elliptic Curves with Non-Torsion Marked Places

For any field `k`, we pass to the uncountable algebraically closed extension
`K = AlgebraicClosure (LaurentSeries k)` and construct an elliptic function field `E / K` with
three pairwise distinct places `O, p, q : Place K E` such that `(p) - (q)` is non-torsion in the
divisor class group of `E / K`.

## Main Results

* `AlgebraicGeometry.standardEllipticCurve`: explicit elliptic Weierstrass curve over any field `K`
  (`Y² = X³ - X` when `2 ≠ 0`, and `Y² + Y = X³` when `2 = 0`).
* `AlgebraicGeometry.exists_elliptic_nonTorsion_places`: over
  `K = AlgebraicClosure (LaurentSeries k)`, constructs an elliptic function field `E / K` and
  pairwise distinct places `O, p, q` with uniformizers `up, uq` such that `m • (p)` is never
  linearly equivalent to `m • (q)` for any nonzero `m : ℤ`.
-/

@[expose] public section

namespace AlgebraicGeometry

open TauCeti TauCeti.AlgebraicGeometry

universe u

/-- Explicit Weierstrass curve over any field `K`: `Y² = X³ - X` when `2 ≠ 0`, and
`Y² + Y = X³` when `2 = 0`. -/
noncomputable def standardEllipticCurve (K : Type u) [Field K] : WeierstrassCurve K :=
  by
    classical
    exact if (2 : K) = 0 then ⟨0, 0, 1, 0, 0⟩ else ⟨0, 0, 0, -1, 0⟩

@[simp]
theorem standardEllipticCurve_of_two_eq_zero {K : Type u} [Field K] (h2 : (2 : K) = 0) :
    standardEllipticCurve K = ⟨0, 0, 1, 0, 0⟩ := by
  classical
  simp [standardEllipticCurve, h2]

@[simp]
theorem standardEllipticCurve_of_two_ne_zero {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) :
    standardEllipticCurve K = ⟨0, 0, 0, -1, 0⟩ := by
  classical
  simp [standardEllipticCurve, h2]

/-- `standardEllipticCurve K` is always an elliptic curve (`Δ ≠ 0`). -/
theorem isElliptic_standardEllipticCurve (K : Type u) [Field K] :
    (standardEllipticCurve K).IsElliptic := by
  by_cases h2 : (2 : K) = 0
  · rw [standardEllipticCurve_of_two_eq_zero h2]
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hΔ : (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve K).Δ = -27 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hΔ]
    have hneg : (-1 : K) = 1 := by
      have h1 : (1 : K) + 1 = 0 := one_add_one_eq_two.trans h2
      exact neg_eq_iff_add_eq_zero.mpr h1
    have h27 : (-27 : K) = 1 := by
      have h1 : (27 : K) = 2 * 13 + 1 := by norm_num
      calc
        (-27 : K) = -(2 * 13 + 1) := by rw [h1]
        _ = -(0 * 13 + 1) := by rw [h2]
        _ = -1 := by ring
        _ = 1 := hneg
    rw [h27]
    exact one_ne_zero
  · rw [standardEllipticCurve_of_two_ne_zero h2]
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hΔ : (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve K).Δ = 64 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]
    have h64 : (64 : K) = (2 : K) ^ 6 := by norm_num
    rw [h64]
    exact pow_ne_zero 6 h2

/-- Every `x : K` lifts to a nonsingular affine point `(x, y)` on `standardEllipticCurve K` when
`K` is algebraically closed. -/
private theorem exists_nonsingular_standardEllipticCurve {K : Type u} [Field K] [IsAlgClosed K]
    (x : K) : ∃ y : K, (standardEllipticCurve K).toAffine.Nonsingular x y := by
  by_cases h2 : (2 : K) = 0
  · rw [standardEllipticCurve_of_two_eq_zero h2]
    let pY : Polynomial K := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (x ^ 3)
    have hdeg : pY.degree ≠ 0 := by
      have hnat : pY.natDegree = 2 := by
        have h1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial K).natDegree = 2 := by
          compute_degree!
        have h2' : (Polynomial.C (x ^ 3) : Polynomial K).natDegree < 2 := by
          rw [Polynomial.natDegree_C]; omega
        rw [show pY = (Polynomial.X ^ 2 + Polynomial.X) - Polynomial.C (x ^ 3) from rfl,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hnat), hnat]
      exact by decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root pY hdeg
    have heq : y ^ 2 + y = x ^ 3 := by
      have h1 : y ^ 2 + y - x ^ 3 = 0 := by simpa [pY] using hy
      exact sub_eq_zero.mp h1
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    refine ⟨by simpa using heq, Or.inr ?_⟩
    simp [h2]
  · rw [standardEllipticCurve_of_two_ne_zero h2]
    let pY : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x)
    have hdeg : pY.degree ≠ 0 := by
      have hnat : pY.natDegree = 2 := by
        have h1 : (Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := by compute_degree!
        have h2' : (Polynomial.C (x ^ 3 - x) : Polynomial K).natDegree < 2 := by
          rw [Polynomial.natDegree_C]; omega
        rw [show pY = Polynomial.X ^ 2 - Polynomial.C (x ^ 3 - x) from rfl,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hnat), hnat]
      exact by decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root pY hdeg
    have heq : y ^ 2 = x ^ 3 - x := by
      have h1 : y ^ 2 - (x ^ 3 - x) = 0 := by simpa [pY] using hy
      exact sub_eq_zero.mp h1
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    refine ⟨by simpa [sub_eq_add_neg] using heq, ?_⟩
    by_cases hy0 : y = 0
    · left
      have hx3 : x * (x - 1) * (x + 1) = 0 := by
        have h0 : x ^ 3 - x = 0 := by rw [← heq, hy0]; ring
        linear_combination h0
      change 0 * y - (3 * x ^ 2 + 2 * 0 * x + (-1)) ≠ 0
      simp only [zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
      rcases mul_eq_zero.mp hx3 with hx01 | hx1
      · rcases mul_eq_zero.mp hx01 with rfl | hx1'
        · norm_num
        · have hx' : x = 1 := sub_eq_zero.mp hx1'
          rw [hx']; norm_num; exact h2
      · have hx' : x = -1 := eq_neg_of_add_eq_zero_left hx1
        rw [hx']; norm_num; exact h2
    · right
      change 2 * y + 0 * x + 0 ≠ 0
      simp only [zero_mul, add_zero]
      exact mul_ne_zero h2 hy0

/-- Diagonal argument: `ℕ → Bool` is not countable. -/
private theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n ↦ !(f n n)
  obtain ⟨n, hn⟩ := hf diag
  have h1 := congrFun hn n
  simp [diag] at h1

/-- `AlgebraicClosure (LaurentSeries k)` is uncountable for any field `k`. -/
theorem not_countable_algebraicClosure_laurentSeries (k : Type u) [Field k] :
    ¬ Countable (AlgebraicClosure (LaurentSeries k)) := by
  intro hc
  let ι₁ : (ℕ → Bool) → PowerSeries k := fun f ↦ PowerSeries.mk fun n ↦ if f n then 1 else 0
  have hι₁ : Function.Injective ι₁ := by
    intro a b hab
    funext n
    have hcoeff := congrArg (PowerSeries.coeff n) hab
    simp only [ι₁, PowerSeries.coeff_mk] at hcoeff
    cases ha : a n <;> cases hb : b n
    · rfl
    · simp [ha, hb] at hcoeff
    · simp [ha, hb] at hcoeff
    · rfl
  let ι : (ℕ → Bool) → AlgebraicClosure (LaurentSeries k) :=
    fun f ↦ algebraMap (LaurentSeries k) _ (HahnSeries.ofPowerSeries ℤ k (ι₁ f))
  have hι : Function.Injective ι :=
    (algebraMap (LaurentSeries k) (AlgebraicClosure (LaurentSeries k))).injective.comp
      ((HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp hι₁)
  exact not_countable_nat_bool (Function.Injective.countable hι)

/-- **Existence of an elliptic function field with non-torsion marked places**:
for any field `k`, over `K := AlgebraicClosure (LaurentSeries k)` there is an elliptic function
field `E / K` and pairwise distinct places `O, p, q : Place K E` with uniformizers `up, uq` such
that `m • (p)` is never linearly equivalent to `m • (q)` for any nonzero `m : ℤ`. -/
theorem exists_elliptic_nonTorsion_places (k : Type u) [Field k] :
    let K := AlgebraicClosure (LaurentSeries k)
    let W := standardEllipticCurve K
    let E := W.toAffine.FunctionField
    IsFunctionField K E ∧ genus K E = 1 ∧
      ∃ (O p q : Place K E) (up uq : E),
        p.ord up = 1 ∧ q.ord uq = 1 ∧
        O ≠ p ∧ O ≠ q ∧ p ≠ q ∧
        ∀ m : ℤ, m ≠ 0 →
          ¬ (Place.orderSystem W.toAffine.isFunctionField).LinearlyEquivalent
              (m • WeilDivisor.ofPoint p) (m • WeilDivisor.ofPoint q) := by
  classical
  dsimp only
  let K := AlgebraicClosure (LaurentSeries k)
  let W := standardEllipticCurve K
  have hEll : W.IsElliptic := isElliptic_standardEllipticCurve K
  let _ : W.IsElliptic := hEll
  let _ : W.toAffine.IsElliptic := hEll
  let E := W.toAffine.FunctionField
  refine ⟨W.toAffine.isFunctionField, W.toAffine.genus_functionField, ?_⟩
  have hW_uncount : ¬ Countable W.toAffine.Point := by
    intro hc
    let φ : K → W.toAffine.Point := fun x ↦
      WeierstrassCurve.Affine.Point.some x
        (Classical.choose (exists_nonsingular_standardEllipticCurve x))
        (Classical.choose_spec (exists_nonsingular_standardEllipticCurve x))
    have hφ : Function.Injective φ := fun x₁ x₂ hx ↦ (by simpa [φ] using hx : x₁ = x₂ ∧ _).1
    exact not_countable_algebraicClosure_laurentSeries k (Function.Injective.countable hφ)
  have htors_count :
      Set.Countable { P : W.toAffine.Point | ∃ n : ℕ, ((n + 1 : ℕ) : ℤ) • P = 0 } := by
    have heq : { P : W.toAffine.Point | ∃ n : ℕ, ((n + 1 : ℕ) : ℤ) • P = 0 } =
        ⋃ n : ℕ,
          (AddSubgroup.torsionBy W.toAffine.Point ((n + 1 : ℕ) : ℤ) : Set W.toAffine.Point) := by
      ext P
      simp [AddSubgroup.torsionBy]
    rw [heq]
    refine Set.countable_iUnion fun n ↦ ?_
    have _ : Finite (AddSubgroup.torsionBy W.toAffine.Point ((n + 1 : ℕ) : ℤ)) :=
      W.finite_torsionBy (by positivity)
    exact Set.Finite.countable (Set.toFinite _)
  have hnot_all :
      ¬ Set.univ ⊆ { P : W.toAffine.Point | ∃ n : ℕ, ((n + 1 : ℕ) : ℤ) • P = 0 } := by
    intro hsub
    have hc_univ : (Set.univ : Set W.toAffine.Point).Countable := htors_count.mono hsub
    exact hW_uncount (Set.countable_univ_iff.mp hc_univ)
  obtain ⟨P₀, _, hP₀_nt⟩ := Set.not_subset.mp hnot_all
  have hP₀_zsmul : ∀ m : ℤ, m ≠ 0 → m • P₀ ≠ 0 := by
    intro m hm h0
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have hnat : 0 < (-m).toNat := by omega
      have hcast : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have h1 : ((((-m).toNat - 1) + 1 : ℕ) : ℤ) • P₀ = 0 := by
        rw [Nat.sub_add_cancel hnat, hcast, neg_smul, h0, neg_zero]
      exact hP₀_nt ⟨(-m).toNat - 1, h1⟩
    · have hnat : 0 < m.toNat := by omega
      have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have h1 : (((m.toNat - 1) + 1 : ℕ) : ℤ) • P₀ = 0 := by
        rw [Nat.sub_add_cancel hnat, hcast, h0]
      exact hP₀_nt ⟨m.toNat - 1, h1⟩
  let q : Place K E := (W.toAffine.pointEquivDegreeOnePlace 0).1
  let p : Place K E := (W.toAffine.pointEquivDegreeOnePlace P₀).1
  let O : Place K E := (W.toAffine.pointEquivDegreeOnePlace ((2 : ℤ) • P₀)).1
  have hP₀_ne0 : P₀ ≠ 0 := by simpa using hP₀_zsmul 1 one_ne_zero
  have h2P₀_ne0 : (2 : ℤ) • P₀ ≠ 0 := hP₀_zsmul 2 (by omega)
  have h2P₀_ne_P₀ : (2 : ℤ) • P₀ ≠ P₀ := by
    intro heq
    have hsub : ((2 : ℤ) - 1) • P₀ = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact hP₀_ne0 (by simpa using hsub)
  have hinj_pt : Function.Injective (fun P : W.toAffine.Point ↦
      (W.toAffine.pointEquivDegreeOnePlace P).1) :=
    Subtype.val_injective.comp W.toAffine.pointEquivDegreeOnePlace.injective
  have hOp : O ≠ p := fun h ↦ h2P₀_ne_P₀ (hinj_pt h)
  have hOq : O ≠ q := fun h ↦ h2P₀_ne0 (hinj_pt h)
  have hpq : p ≠ q := fun h ↦ hP₀_ne0 (hinj_pt h)
  obtain ⟨up, hup, -⟩ := p.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  obtain ⟨uq, huq, -⟩ := q.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  refine ⟨O, p, q, up, uq, hup, huq, hOp, hOq, hpq, ?_⟩
  intro m hm hlin
  obtain ⟨za, hza⟩ :=
    (Place.orderSystem W.toAffine.isFunctionField).linearlyEquivalent_iff_exists_principalDivisor.mp
      hlin
  let z : Eˣ := Additive.toMul za
  have hz : Divisor.principal W.toAffine.isFunctionField z =
      m • WeilDivisor.ofPoint p - m • WeilDivisor.ofPoint q := by
    rw [← Divisor.principalDivisor_eq W.toAffine.isFunctionField za]
    exact hza
  have hker : m • (WeilDivisor.ofPoint p - WeilDivisor.ofPoint q) ∈
      (Divisor.degree (k := K) (F := E)).ker :=
    AddSubgroup.zsmul_mem _ (W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree P₀ 0) m
  have hdiv : Divisor.principal W.toAffine.isFunctionField z =
      m • (WeilDivisor.ofPoint p - WeilDivisor.ofPoint q) := by
    rw [smul_sub]
    exact hz
  have hsum0 : W.toAffine.divisorSum ⟨_, hker⟩ = 0 :=
    (W.toAffine.divisorSum_eq_zero_iff (D := ⟨_, hker⟩)).mpr ⟨z, hdiv⟩
  have hsum_eq : W.toAffine.divisorSum ⟨_, hker⟩ = m • P₀ := by
    have hsub : (⟨_, hker⟩ : (Divisor.degree (k := K) (F := E)).ker) =
        m • ⟨_, W.toAffine.ofPoint_sub_ofPoint_mem_ker_degree P₀ 0⟩ := Subtype.ext rfl
    rw [hsub, map_zsmul, W.toAffine.divisorSum_ofPoint_sub_ofPoint, sub_zero]
  rw [hsum_eq] at hsum0
  exact hP₀_zsmul m hm hsum0

end AlgebraicGeometry
