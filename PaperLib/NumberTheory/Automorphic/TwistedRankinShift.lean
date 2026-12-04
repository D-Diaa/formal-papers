module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Finite Ray-Class Character Averaging and Twisted Rankin-Selberg Shifts

Finite ray-class character orthogonality, unramified Satake phase alignment, self-twist torsion
finiteness, and Bushnell-Henniart conductor growth inequalities underpinning the
Luo-Rudnick-Sarnak method for uniform generalized Ramanujan bounds on $\mathrm{GL}_n(\mathbb{A}_F)$.

## Main declarations

* `evalRayChar`, `circleHomEquivRayChar`, `rayIndicator`: unitary character evaluation, circle-dual
  equivalence, and coset indicator averaging.
* `RayCharacterFamily`, `IsAdmissibleRayFamily`, `twistedProgressionAvg`: ray-class character
  configurations and arithmetic progression isolation modulo Frobenius order.
* `nTorsionSubmonoid`, `circleTorsionSubgroup`, `pole_twist_unique_of_coprime`: central-character
  $n$-torsion finiteness and uniqueness of the pole-bearing twist.
* `LocalSatakeFactor`, `IsUnramifiedSatake`, `exists_progression_satake_phase_aligned`: unramified
  Satake parameters, Rankin-Selberg coefficients, and Dirichlet simultaneous phase alignment.
* `TwistedRankinSeries`, `IsConvergentRankinSeries`, `IsConductorBounded`,
  `exists_phase_aligned_tower_le_landauAveragedBound`: twisted logarithmic-derivative series,
  number-field conductor shifts, and Landau tower isolation.

## References

* W. Luo, Z. Rudnick, and P. Sarnak, Proc. Sympos. Pure Math. 66 (1999), Part 2, 301-310.
* V. Blomer and F. Brumley, Ann. of Math. (2) 174 (2011), 581-605, Section 2.
* C. J. Bushnell and G. Henniart, J. Number Theory 65 (1997), 183-196.
-/

@[expose] public section

open Complex Finset

namespace NumberTheory.Automorphic.TwistedRankinShift

/-! ### Finite Abelian Ray-Class Characters and Unitary Dual Orthogonality -/

section RayCharacterOrthogonality

/-- Evaluates an additive character `ψ : AddChar (Additive G) ℂ` on `g : G`. -/
def evalRayChar {G : Type*} [CommGroup G] (ψ : AddChar (Additive G) ℂ) (g : G) : ℂ :=
  ψ (Additive.ofMul g)

/-- Every ray-class character maps `1 : G` to `1 : ℂ`. -/
@[scoped simp] theorem evalRayChar_one {G : Type*} [CommGroup G] (ψ : AddChar (Additive G) ℂ) :
    evalRayChar ψ 1 = 1 := by simp [evalRayChar]

/-- The trivial character `0 : AddChar (Additive G) ℂ` evaluates identically to `1 : ℂ`. -/
@[scoped simp] theorem evalRayChar_zero {G : Type*} [CommGroup G] (g : G) :
    evalRayChar (0 : AddChar (Additive G) ℂ) g = 1 := by simp [evalRayChar]

/-- Multiplicativity of `evalRayChar` with respect to multiplication on `G`. -/
theorem evalRayChar_mul {G : Type*} [CommGroup G] (ψ : AddChar (Additive G) ℂ) (g h : G) :
    evalRayChar ψ (g * h) = evalRayChar ψ g * evalRayChar ψ h :=
  ψ.map_add_eq_mul (Additive.ofMul g) (Additive.ofMul h)

/-- Compatibility of `evalRayChar` with natural-number powers in `G`. -/
@[scoped simp] theorem evalRayChar_pow {G : Type*} [CommGroup G]
    (ψ : AddChar (Additive G) ℂ) (g : G) (m : ℕ) :
    evalRayChar ψ (g ^ m) = (evalRayChar ψ g) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, evalRayChar_mul, ih, pow_succ]

/-- Pointwise multiplication of character evaluations corresponds to addition in `AddChar`. -/
theorem evalRayChar_add {G : Type*} [CommGroup G] (ψ₁ ψ₂ : AddChar (Additive G) ℂ) (g : G) :
    evalRayChar (ψ₁ + ψ₂) g = evalRayChar ψ₁ g * evalRayChar ψ₂ g := rfl

/-- Scalar multiplication `m • ψ` in `AddChar` raises every character value to the `m`-th power. -/
theorem evalRayChar_nsmul {G : Type*} [CommGroup G]
    (m : ℕ) (ψ : AddChar (Additive G) ℂ) (g : G) :
    evalRayChar (m • ψ) g = (evalRayChar ψ g) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [succ_nsmul, evalRayChar_add, ih, pow_succ]

/-- Extensionality for ray-class characters via multiplicative evaluation on `G`. -/
theorem evalRayChar_ext {G : Type*} [CommGroup G]
    {ψ₁ ψ₂ : AddChar (Additive G) ℂ} (h : ∀ g : G, evalRayChar ψ₁ g = evalRayChar ψ₂ g) :
    ψ₁ = ψ₂ := by
  ext x
  exact h (Additive.toMul x)

/-- On a finite commutative group `G`, the `Nat.card G`-th power of every character value is `1`. -/
theorem pow_card_evalRayChar_eq_one {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) (g : G) : (evalRayChar ψ g) ^ Nat.card G = 1 := by
  rcases nonempty_fintype G with ⟨instG⟩
  rw [← evalRayChar_pow, @Nat.card_eq_fintype_card G instG, @pow_card_eq_one G _ instG,
    evalRayChar_one]

/-- Every character value on a finite commutative group `G` is nonzero in `ℂ`. -/
theorem evalRayChar_ne_zero {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) (g : G) : evalRayChar ψ g ≠ 0 := by
  intro hz
  have hpow : (evalRayChar ψ g) ^ Nat.card G = 0 :=
    hz.symm ▸ zero_pow (Nat.card_pos (α := G)).ne'
  exact one_ne_zero ((pow_card_evalRayChar_eq_one ψ g).symm.trans hpow)

/-- Every character value on a finite commutative group `G` has unit complex norm. -/
theorem norm_evalRayChar_eq_one {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) (g : G) : ‖evalRayChar ψ g‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.card_pos (α := G)).ne').mp ?_
  rw [← norm_pow, pow_card_evalRayChar_eq_one, norm_one]

/-- Evaluation at `g⁻¹` equals `(evalRayChar ψ g)⁻¹`. -/
theorem evalRayChar_inv {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) (g : G) : evalRayChar ψ g⁻¹ = (evalRayChar ψ g)⁻¹ := by
  apply mul_left_cancel₀ (evalRayChar_ne_zero ψ g)
  rw [← evalRayChar_mul, mul_inv_cancel, evalRayChar_one, mul_inv_cancel₀ (evalRayChar_ne_zero ψ g)]

/-- Compatibility of `evalRayChar` with integer powers on a finite commutative group `G`. -/
theorem evalRayChar_zpow {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) (g : G) (k : ℤ) :
    evalRayChar ψ (g ^ k) = (evalRayChar ψ g) ^ k := by
  cases k with
  | ofNat m => simp
  | negSucc m => rw [zpow_negSucc, zpow_negSucc, evalRayChar_inv, evalRayChar_pow]

/-- On a finite commutative group, evaluation at `g⁻¹` equals the complex conjugate. -/
theorem evalRayChar_inv_eq_conj {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) (g : G) :
    evalRayChar ψ g⁻¹ = starRingEnd ℂ (evalRayChar ψ g) := by
  rw [evalRayChar_inv]
  apply mul_left_cancel₀ (evalRayChar_ne_zero ψ g)
  rw [mul_inv_cancel₀ (evalRayChar_ne_zero ψ g), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_evalRayChar_eq_one, one_pow, Complex.ofReal_one]

/-- Evaluation at `g * h⁻¹` factors as `evalRayChar ψ g * starRingEnd ℂ (evalRayChar ψ h)`. -/
theorem evalRayChar_mul_inv_eq_mul_conj {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) (g h : G) :
    evalRayChar ψ (g * h⁻¹) = evalRayChar ψ g * starRingEnd ℂ (evalRayChar ψ h) := by
  rw [evalRayChar_mul, evalRayChar_inv_eq_conj]

/-- Promotes `ψ : AddChar (Additive G) ℂ` on a finite commutative group `G` to `G →* Circle`. -/
noncomputable def rayCharToCircleHom {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) : G →* Circle where
  toFun g := ⟨evalRayChar ψ g, mem_sphere_zero_iff_norm.mpr (norm_evalRayChar_eq_one ψ g)⟩
  map_one' := Circle.ext (evalRayChar_one ψ)
  map_mul' g h := Circle.ext (evalRayChar_mul ψ g h)

/-- Embeds a unitary homomorphism `χ : G →* Circle` into `AddChar (Additive G) ℂ`. -/
def circleHomToRayChar {G : Type*} [CommGroup G] (χ : G →* Circle) :
    AddChar (Additive G) ℂ where
  toFun x := (χ (Additive.toMul x) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    change (χ (Additive.toMul x * Additive.toMul y) : ℂ) = _
    rw [map_mul, Circle.coe_mul]

/-- Coercing `rayCharToCircleHom ψ g` back to `ℂ` recovers `evalRayChar ψ g`. -/
@[scoped simp] theorem coe_rayCharToCircleHom_apply {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) (g : G) :
    (rayCharToCircleHom ψ g : ℂ) = evalRayChar ψ g := rfl

/-- Evaluating `circleHomToRayChar χ` at `g : G` recovers `(χ g : ℂ)`. -/
@[scoped simp] theorem evalRayChar_circleHomToRayChar {G : Type*} [CommGroup G]
    (χ : G →* Circle) (g : G) :
    evalRayChar (circleHomToRayChar χ) g = (χ g : ℂ) := rfl

/-- Canonical multiplicative isomorphism between `G →* Circle` and
`Multiplicative (AddChar (Additive G) ℂ)` on a finite commutative group `G`. -/
noncomputable def circleHomEquivRayChar (G : Type*) [CommGroup G] [Finite G] :
    (G →* Circle) ≃* Multiplicative (AddChar (Additive G) ℂ) where
  toFun χ := Multiplicative.ofAdd (circleHomToRayChar χ)
  invFun ψ := rayCharToCircleHom (Multiplicative.toAdd ψ)
  left_inv _ := MonoidHom.ext fun _ ↦ rfl
  right_inv ψ := Multiplicative.toAdd.injective (evalRayChar_ext fun _ ↦ rfl)
  map_mul' _ _ := Multiplicative.toAdd.injective (evalRayChar_ext fun _ ↦ by simp [evalRayChar_add])

/-- Applying `circleHomEquivRayChar G` and evaluating at `g : G` recovers `(χ g : ℂ)`. -/
@[scoped simp] theorem evalRayChar_toAdd_circleHomEquivRayChar {G : Type*} [CommGroup G] [Finite G]
    (χ : G →* Circle) (g : G) :
    evalRayChar (Multiplicative.toAdd (circleHomEquivRayChar G χ)) g = (χ g : ℂ) := rfl

/-- On a finite commutative group `G`, the character dual has positive cardinality `Nat.card G`. -/
theorem card_rayChar_eq_card (G : Type*) [CommGroup G] [Finite G] :
    Nat.card (AddChar (Additive G) ℂ) = Nat.card G ∧ 0 < Nat.card (AddChar (Additive G) ℂ) := by
  rcases nonempty_fintype G with ⟨instG⟩
  have hdual : Nat.card (AddChar (Additive G) ℂ) = Nat.card G := by
    rw [Nat.card_eq_fintype_card, @Nat.card_eq_fintype_card G instG,
      @AddChar.card_eq (Additive G) _ (@Fintype.ofEquiv (Additive G) G instG Additive.ofMul)]
    exact (@Fintype.card_congr G (Additive G) instG
      (@Fintype.ofEquiv (Additive G) G instG Additive.ofMul) Additive.ofMul).symm
  exact ⟨hdual, hdual.symm ▸ Nat.card_pos⟩

/-- Normalized character-sum indicator testing coset equality `g = h` in `G`. -/
noncomputable def rayIndicator (G : Type*) [CommGroup G] [Finite G] (g h : G) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ ψ : AddChar (Additive G) ℂ, evalRayChar ψ (g * h⁻¹)

/-- Full character sum over `AddChar (Additive G) ℂ` at `g : G`: equals `Nat.card G` at `g = 1`
and vanishes for `g ≠ 1`. -/
theorem sum_evalRayChar_eq_ite {G : Type*} [CommGroup G] [Finite G] [DecidableEq G] (g : G) :
    (∑ ψ : AddChar (Additive G) ℂ, evalRayChar ψ g) =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  rcases nonempty_fintype G with ⟨instG⟩
  have hsum := @AddChar.sum_apply_eq_ite (Additive G) _
    (@Fintype.ofEquiv (Additive G) G instG Additive.ofMul) _ (Additive.ofMul g)
  have hcard : @Fintype.card (Additive G)
      (@Fintype.ofEquiv (Additive G) G instG Additive.ofMul) = Nat.card G := by
    rw [@Nat.card_eq_fintype_card G instG]
    exact (@Fintype.card_congr G (Additive G) instG
      (@Fintype.ofEquiv (Additive G) G instG Additive.ofMul) Additive.ofMul).symm
  simpa [evalRayChar, ofMul_eq_zero, hcard] using hsum

/-- Exact evaluation of `rayIndicator G g h` as `if g = h then 1 else 0`. -/
theorem rayIndicator_eq_ite {G : Type*} [CommGroup G] [Finite G] [DecidableEq G] (g h : G) :
    rayIndicator G g h = if g = h then 1 else 0 := by
  rw [rayIndicator, sum_evalRayChar_eq_ite]
  simp only [mul_inv_eq_one]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  · simp

/-- Diagonal evaluation: `rayIndicator G g g = 1` with exact weight `1`. -/
@[scoped simp] theorem rayIndicator_self {G : Type*} [CommGroup G] [Finite G] (g : G) :
    rayIndicator G g g = 1 := by
  classical
  simp [rayIndicator_eq_ite]

/-- Off-diagonal annihilation: `rayIndicator G g h = 0` whenever `g ≠ h`. -/
theorem rayIndicator_eq_zero_of_ne {G : Type*} [CommGroup G] [Finite G] {g h : G} (hgh : g ≠ h) :
    rayIndicator G g h = 0 := by
  classical
  simp [rayIndicator_eq_ite, hgh]

/-- Dual group-averaging orthogonality relation for ray-class characters over `G`. -/
theorem avg_group_evalRayChar_mul_conj {G : Type*} [CommGroup G] [Fintype G]
    (ψ₁ ψ₂ : AddChar (Additive G) ℂ) :
    (Nat.card G : ℂ)⁻¹ * (∑ g : G, evalRayChar ψ₁ g * starRingEnd ℂ (evalRayChar ψ₂ g)) =
      @ite ℂ (ψ₁ = ψ₂) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hψ : ψ₁ = ψ₂
  · subst hψ
    have hterm : ∀ g : G, evalRayChar ψ₁ g * starRingEnd ℂ (evalRayChar ψ₁ g) = 1 := fun g ↦ by
      rw [← evalRayChar_inv_eq_conj, ← evalRayChar_mul, mul_inv_cancel, evalRayChar_one]
    simp only [hterm, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      ↓reduceIte]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  · simp only [hψ, ↓reduceIte]
    have hex : ∃ g₀ : G, evalRayChar ψ₁ g₀ ≠ evalRayChar ψ₂ g₀ := by
      by_contra hall
      push Not at hall
      exact hψ (evalRayChar_ext hall)
    rcases hex with ⟨g₀, hg₀⟩
    set S : ℂ := ∑ g : G, evalRayChar ψ₁ g * starRingEnd ℂ (evalRayChar ψ₂ g)
    have hshift : evalRayChar ψ₁ g₀ * starRingEnd ℂ (evalRayChar ψ₂ g₀) * S = S := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g ↦ ?_
      change _ = evalRayChar ψ₁ (g₀ * g) * starRingEnd ℂ (evalRayChar ψ₂ (g₀ * g))
      rw [evalRayChar_mul, evalRayChar_mul, map_mul]
      ring
    have hratio_ne : evalRayChar ψ₁ g₀ * starRingEnd ℂ (evalRayChar ψ₂ g₀) ≠ 1 := fun heq ↦ by
      have h1 : evalRayChar ψ₂ g₀ * starRingEnd ℂ (evalRayChar ψ₂ g₀) = 1 := by
        rw [← evalRayChar_inv_eq_conj, ← evalRayChar_mul, mul_inv_cancel, evalRayChar_one]
      exact hg₀ (by linear_combination -evalRayChar ψ₁ g₀ * h1 + evalRayChar ψ₂ g₀ * heq)
    have hsub : (evalRayChar ψ₁ g₀ * starRingEnd ℂ (evalRayChar ψ₂ g₀) - 1) * S = 0 := by
      linear_combination hshift
    rw [(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hratio_ne), mul_zero]

end RayCharacterOrthogonality

/-! ### Ray-Class Character Configurations and Congruence Progression Isolation -/

section RayProgressionIsolation

/-- Pure mathematical specification of a finite ray-class character family attached to a
$\mathrm{GL}_n$ representation, recording the rank, conductor norm, distinguished Frobenius
element, target coset, and distinguished pole character. -/
structure RayCharacterFamily (G : Type*) [CommGroup G] where
  /-- Rank $n \ge 2$ of the underlying $\mathrm{GL}_n$ automorphic representation. -/
  rank : ℕ
  /-- Absolute norm $N(\mathfrak{f}_\chi) \ge 2$ of the ray-class conductor ideal. -/
  modulusNorm : ℕ
  /-- Frobenius class $[\varpi_{v_0}] \in G$ of the distinguished unramified place $v_0$. -/
  frobElem : G
  /-- Target ray-class coset $h \in G$ isolated by character averaging. -/
  targetElem : G
  /-- Distinguished character $\chi_0 \in \widehat{G}$ permitted to carry a pole at $s = 1$. -/
  poleChar : AddChar (Additive G) ℂ

/-- Admissibility predicate for a `RayCharacterFamily`, requiring rank at least $2$, conductor norm
at least $2$, nontrivial Frobenius class distinct from the target coset, and a nontrivial
distinguished character. -/
def IsAdmissibleRayFamily {G : Type*} [CommGroup G] (R : RayCharacterFamily G) : Prop :=
  2 ≤ R.rank ∧ 2 ≤ R.modulusNorm ∧ R.frobElem ≠ 1 ∧ R.frobElem ≠ R.targetElem ∧ R.poleChar ≠ 0

/-- Normalized dual-group average of a finite prime-power sum twisted by powers of `ϖ : G` against
a target coset `target : G`. -/
noncomputable def twistedProgressionAvg {G : Type*} [CommGroup G] [Finite G]
    (ϖ target : G) (K : ℕ) (c : ℕ → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ *
    ∑ ψ : AddChar (Additive G) ℂ, ∑ m ∈ Finset.Icc 1 K, c m * evalRayChar ψ (ϖ ^ m * target⁻¹)

/-- Averaging `twistedProgressionAvg` isolates exponents `m ∈ [1, K]` with `ϖ ^ m = target`. -/
theorem twistedProgressionAvg_eq_filter_coset {G : Type*} [CommGroup G] [Finite G]
    [DecidableEq G] (ϖ target : G) (K : ℕ) (c : ℕ → ℂ) :
    twistedProgressionAvg ϖ target K c =
      ∑ m ∈ (Finset.Icc 1 K).filter (fun m ↦ ϖ ^ m = target), c m := by
  rw [twistedProgressionAvg, Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpull : (Nat.card G : ℂ)⁻¹ *
      (∑ ψ : AddChar (Additive G) ℂ, c m * evalRayChar ψ (ϖ ^ m * target⁻¹)) =
      c m * rayIndicator G (ϖ ^ m) target := by
    rw [← Finset.mul_sum, rayIndicator]
    ring
  rw [hpull, rayIndicator_eq_ite]
  split_ifs
  · exact mul_one (c m)
  · exact mul_zero (c m)

/-- Choosing `target = ϖ ^ r` extracts the progression `m ≡ r [MOD orderOf ϖ]`. -/
theorem twistedProgressionAvg_pow_eq_filter_modEq {G : Type*} [CommGroup G] [Finite G]
    (ϖ : G) (r K : ℕ) (c : ℕ → ℂ) :
    twistedProgressionAvg ϖ (ϖ ^ r) K c =
      ∑ m ∈ (Finset.Icc 1 K).filter (fun m ↦ m ≡ r [MOD orderOf ϖ]), c m := by
  classical
  rw [twistedProgressionAvg_eq_filter_coset]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_filter, pow_eq_pow_iff_modEq]

/-- Choosing `target = 1` extracts the principal progression `orderOf ϖ ∣ m` inside `[1, K]`. -/
theorem twistedProgressionAvg_one_eq_filter_dvd {G : Type*} [CommGroup G] [Finite G]
    (ϖ : G) (K : ℕ) (c : ℕ → ℂ) :
    twistedProgressionAvg ϖ 1 K c =
      ∑ m ∈ (Finset.Icc 1 K).filter (fun m ↦ orderOf ϖ ∣ m), c m := by
  classical
  rw [twistedProgressionAvg_eq_filter_coset]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_filter, orderOf_dvd_iff_pow_eq_one]

/-- Concrete rank-$2$ ray-class family over `Multiplicative (ZMod 5)` with conductor $11$. -/
noncomputable def quadraticRayFamily : RayCharacterFamily (Multiplicative (ZMod 5)) where
  rank := 2
  modulusNorm := 11
  frobElem := Multiplicative.ofAdd (3 : ZMod 5)
  targetElem := Multiplicative.ofAdd (4 : ZMod 5)
  poleChar := AddChar.zmodAddEquiv (1 : ZMod 5)

/-- Concrete rank-$3$ ray-class family over `Multiplicative (ZMod 7)` with conductor $13$. -/
noncomputable def cubicRayFamily : RayCharacterFamily (Multiplicative (ZMod 7)) where
  rank := 3
  modulusNorm := 13
  frobElem := Multiplicative.ofAdd (2 : ZMod 7)
  targetElem := Multiplicative.ofAdd (5 : ZMod 7)
  poleChar := AddChar.zmodAddEquiv (4 : ZMod 7)

/-- The concrete rank-$2$ configuration `quadraticRayFamily` satisfies `IsAdmissibleRayFamily`. -/
theorem isAdmissibleRayFamily_quadraticRayFamily :
    IsAdmissibleRayFamily quadraticRayFamily := by
  refine ⟨by decide, by decide, by decide, by decide, fun hzero ↦ ?_⟩
  have heq : AddChar.zmodAddEquiv (1 : ZMod 5) = AddChar.zmodAddEquiv (0 : ZMod 5) :=
    hzero.trans (map_zero _).symm
  exact absurd (AddChar.zmodAddEquiv.injective heq) (by decide)

/-- The concrete rank-$3$ configuration `cubicRayFamily` satisfies `IsAdmissibleRayFamily`. -/
theorem isAdmissibleRayFamily_cubicRayFamily :
    IsAdmissibleRayFamily cubicRayFamily := by
  refine ⟨by decide, by decide, by decide, by decide, fun hzero ↦ ?_⟩
  have heq : AddChar.zmodAddEquiv (4 : ZMod 7) = AddChar.zmodAddEquiv (0 : ZMod 7) :=
    hzero.trans (map_zero _).symm
  exact absurd (AddChar.zmodAddEquiv.injective heq) (by decide)

/-- Off-diagonal indicator vanishing and exact Frobenius order $5$ on `quadraticRayFamily`. -/
theorem quadraticRayFamily_indicator_and_order :
    rayIndicator (Multiplicative (ZMod 5))
        quadraticRayFamily.frobElem quadraticRayFamily.targetElem = 0 ∧
      orderOf quadraticRayFamily.frobElem = 5 := by
  refine ⟨rayIndicator_eq_zero_of_ne isAdmissibleRayFamily_quadraticRayFamily.2.2.2.1, ?_⟩
  rw [quadraticRayFamily, orderOf_ofAdd_eq_addOrderOf]
  change addOrderOf ((3 : ℕ) : ZMod 5) = 5
  rw [ZMod.addOrderOf_coe 3 (by decide)]
  norm_num

/-- Off-diagonal indicator vanishing and exact Frobenius order $7$ on `cubicRayFamily`. -/
theorem cubicRayFamily_indicator_and_order :
    rayIndicator (Multiplicative (ZMod 7))
        cubicRayFamily.frobElem cubicRayFamily.targetElem = 0 ∧
      orderOf cubicRayFamily.frobElem = 7 := by
  refine ⟨rayIndicator_eq_zero_of_ne isAdmissibleRayFamily_cubicRayFamily.2.2.2.1, ?_⟩
  rw [cubicRayFamily, orderOf_ofAdd_eq_addOrderOf]
  change addOrderOf ((2 : ℕ) : ZMod 7) = 7
  rw [ZMod.addOrderOf_coe 2 (by decide)]
  norm_num

end RayProgressionIsolation

/-! ### Self-Twist Torsion Finiteness and Exceptional Pole Uniqueness -/

section SelfTwistTorsion

/-- Additive submonoid of ray-class characters satisfying the $n$-torsion law $n \cdot \psi = 0$. -/
def nTorsionSubmonoid (G : Type*) [CommGroup G] (n : ℕ) :
    AddSubmonoid (AddChar (Additive G) ℂ) where
  carrier := {ψ | n • ψ = 0}
  zero_mem' := smul_zero n
  add_mem' {ψ₁ ψ₂} h₁ h₂ := by
    change n • (ψ₁ + ψ₂) = 0
    rw [smul_add, h₁, h₂, add_zero]

/-- Multiplicative $n$-torsion subgroup of `χ : G →* Circle` satisfying `χ ^ n = 1`. -/
noncomputable def circleTorsionSubgroup (G : Type*) [CommGroup G] (n : ℕ) :
    Subgroup (G →* Circle) :=
  (powMonoidHom n).ker

/-- Characterization of `nTorsionSubmonoid G n` by $n$-th root-of-unity values on `G`. -/
theorem mem_nTorsionSubmonoid_iff_pow_eq_one {G : Type*} [CommGroup G] (n : ℕ)
    (ψ : AddChar (Additive G) ℂ) :
    ψ ∈ nTorsionSubmonoid G n ↔ ∀ g : G, (evalRayChar ψ g) ^ n = 1 := by
  refine ⟨fun hψ g ↦ by rw [← evalRayChar_nsmul, hψ, evalRayChar_zero], fun hpow ↦ ?_⟩
  change n • ψ = 0
  exact evalRayChar_ext fun g ↦ by rw [evalRayChar_nsmul, hpow g, evalRayChar_zero]

/-- Twisting invariance of a central character `ω : G →* ℂˣ` forces membership in
`nTorsionSubmonoid G n`. -/
theorem centralTwist_mem_nTorsionSubmonoid {G : Type*} [CommGroup G]
    (n : ℕ) (ω : G →* ℂˣ) (ψ : AddChar (Additive G) ℂ)
    (hω : ∀ g : G, (ω g : ℂ) * (evalRayChar ψ g) ^ n = (ω g : ℂ)) :
    ψ ∈ nTorsionSubmonoid G n := by
  rw [mem_nTorsionSubmonoid_iff_pow_eq_one]
  exact fun g ↦ mul_left_cancel₀ (Units.ne_zero (ω g)) ((hω g).trans (mul_one _).symm)

/-- Finiteness and cardinality bound `Nat.card (nTorsionSubmonoid G n) ≤ Nat.card G`. -/
theorem card_nTorsionSubmonoid_le_card (G : Type*) [CommGroup G] [Finite G] (n : ℕ) :
    Set.Finite (nTorsionSubmonoid G n : Set (AddChar (Additive G) ℂ)) ∧
      Nat.card (nTorsionSubmonoid G n) ≤ Nat.card G :=
  ⟨Set.toFinite _, (Finite.card_subtype_le _).trans (card_rayChar_eq_card G).1.le⟩

/-- Lagrange divisibility `Nat.card (circleTorsionSubgroup G n) ∣ Nat.card G`. -/
theorem card_circleTorsionSubgroup_dvd_card (G : Type*) [CommGroup G] [Finite G] (n : ℕ) :
    Nat.card (circleTorsionSubgroup G n) ∣ Nat.card G := by
  have heq : Nat.card (G →* Circle) = Nat.card G := by
    rw [Nat.card_congr (circleHomEquivRayChar G).toEquiv,
      Nat.card_congr Multiplicative.toAdd, (card_rayChar_eq_card G).1]
  rw [← heq]
  exact Subgroup.card_subgroup_dvd_card (circleTorsionSubgroup G n)

/-- Every character in `AddChar (Additive G) ℂ` is annihilated by `Nat.card G`. -/
theorem card_nsmul_rayChar_eq_zero {G : Type*} [CommGroup G] [Finite G]
    (ψ : AddChar (Additive G) ℂ) :
    Nat.card G • ψ = 0 :=
  evalRayChar_ext fun g ↦ by rw [evalRayChar_nsmul, pow_card_evalRayChar_eq_one, evalRayChar_zero]

private lemma eq_one_of_pow_eq_one_of_coprime {z : ℂ} (hz : z ≠ 0) {n m : ℕ}
    (hcop : Nat.Coprime n m) (hn : z ^ n = 1) (hm : z ^ m = 1) :
    z = 1 := by
  have hbez := Nat.gcd_eq_gcd_ab n m
  rw [hcop.gcd_eq_one] at hbez
  calc
    z = z ^ (1 : ℤ) := (zpow_one z).symm
    _ = z ^ ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) :=
      congrArg (fun k : ℤ ↦ z ^ k) (by exact_mod_cast hbez)
    _ = (z ^ n) ^ Nat.gcdA n m * (z ^ m) ^ Nat.gcdB n m := by
      rw [zpow_add₀ hz, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = 1 := by rw [hn, hm, one_zpow, one_zpow, mul_one]

/-- When `Nat.Coprime n (Nat.card G)`, the only $n$-torsion character is `0`. -/
theorem nTorsionSubmonoid_eq_bot_of_coprime {G : Type*} [CommGroup G] [Finite G]
    {n : ℕ} (hcop : Nat.Coprime n (Nat.card G)) :
    nTorsionSubmonoid G n = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  rw [AddSubmonoid.mem_bot]
  refine evalRayChar_ext fun g ↦ ?_
  rw [evalRayChar_zero]
  exact eq_one_of_pow_eq_one_of_coprime (evalRayChar_ne_zero ψ g) hcop
    ((mem_nTorsionSubmonoid_iff_pow_eq_one n ψ).mp hψ g) (pow_card_evalRayChar_eq_one ψ g)

/-- Uniqueness of the pole-bearing twist under `Nat.Coprime n (Nat.card G)`: if two twists share
the same $n$-th central-character power pointwise, then `ψ₁ = ψ₂`. -/
theorem pole_twist_unique_of_coprime {G : Type*} [CommGroup G] [Finite G]
    {n : ℕ} (hcop : Nat.Coprime n (Nat.card G)) {ψ₁ ψ₂ : AddChar (Additive G) ℂ}
    (hpow : ∀ g : G, (evalRayChar ψ₁ g) ^ n = (evalRayChar ψ₂ g) ^ n) :
    ψ₁ = ψ₂ := by
  refine evalRayChar_ext fun g ↦ ?_
  set w : ℂ := evalRayChar ψ₁ g * (evalRayChar ψ₂ g)⁻¹
  have hw0 : w ≠ 0 :=
    mul_ne_zero (evalRayChar_ne_zero ψ₁ g) (inv_ne_zero (evalRayChar_ne_zero ψ₂ g))
  have hwn : w ^ n = 1 := by
    rw [mul_pow, inv_pow, hpow g, mul_inv_cancel₀ (pow_ne_zero n (evalRayChar_ne_zero ψ₂ g))]
  have hwm : w ^ Nat.card G = 1 := by
    rw [mul_pow, inv_pow, pow_card_evalRayChar_eq_one, pow_card_evalRayChar_eq_one, inv_one,
      mul_one]
  exact (mul_inv_eq_one₀ (evalRayChar_ne_zero ψ₂ g)).mp
    (eq_one_of_pow_eq_one_of_coprime hw0 hcop hwn hwm)

/-- Triviality of central-character torsion on `quadraticRayFamily` and `cubicRayFamily`. -/
theorem torsion_trivial_on_ground_rayFamilies :
    nTorsionSubmonoid (Multiplicative (ZMod 5)) quadraticRayFamily.rank = ⊥ ∧
      nTorsionSubmonoid (Multiplicative (ZMod 7)) cubicRayFamily.rank = ⊥ := by
  have hcard5 : Nat.card (Multiplicative (ZMod 5)) = 5 := Nat.card_eq_fintype_card
  have hcard7 : Nat.card (Multiplicative (ZMod 7)) = 7 := Nat.card_eq_fintype_card
  refine ⟨nTorsionSubmonoid_eq_bot_of_coprime ?_, nTorsionSubmonoid_eq_bot_of_coprime ?_⟩
  · rw [hcard5]
    decide
  · rw [hcard7]
    decide

end SelfTwistTorsion

/-! ### Unramified Satake Parameters and Dirichlet Phase Alignment -/

section SatakePhaseAlignment

private lemma one_lt_cast_of_two_le {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) < (q : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hq

private lemma log_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (q : ℝ) :=
  Real.log_pos (one_lt_cast_of_two_le hq)

/-- Pure mathematical specification of the unramified local Satake factor at a finite place $v$
of residue cardinality `normNat`, recording the maximal Satake root exponent `theta`, an index
`maxIdx` attaining maximal magnitude, and the Satake parameters `satake : Fin n → ℂ`. -/
structure LocalSatakeFactor (n : ℕ) where
  /-- Local residue field cardinality $q_v = N(\mathfrak{p}_v) \ge 2$. -/
  normNat : ℕ
  /-- Maximal Satake root exponent $\theta_v \in [0, 1/2)$ at the place $v$. -/
  theta : ℝ
  /-- Coordinate index $j_0 \in \mathrm{Fin}\, n$ with $\|\alpha_{v, j_0}\| = q_v^{\theta_v}$. -/
  maxIdx : Fin n
  /-- Unramified Satake roots $(\alpha_{v, 1}, \dots, \alpha_{v, n}) \in (\mathbb{C}^\times)^n$. -/
  satake : Fin n → ℂ

/-- Admissibility predicate for an unramified local Satake factor of rank $n \ge 2$ and local norm
$q_v \ge 2$ satisfying $0 \le \theta_v < 1/2$ and attaining maximal norm $q_v^{\theta_v}$ at
`maxIdx`. -/
def IsUnramifiedSatake {n : ℕ} (L : LocalSatakeFactor n) : Prop :=
  2 ≤ n ∧ 2 ≤ L.normNat ∧ L.theta ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
    (∀ j : Fin n, 0 < ‖L.satake j‖ ∧ ‖L.satake j‖ ≤ (L.normNat : ℝ) ^ L.theta) ∧
    ‖L.satake L.maxIdx‖ = (L.normNat : ℝ) ^ L.theta

/-- Untwisted $m$-th Newton power sum $\sum_{j=1}^n \alpha_{v, j}^m$ of local Satake roots. -/
def satakePowerSum {n : ℕ} (L : LocalSatakeFactor n) (m : ℕ) : ℂ :=
  ∑ j : Fin n, (L.satake j) ^ m

/-- Nonnegative Rankin-Selberg prime-power Dirichlet coefficient
$A_v(m) = |\sum_{j=1}^n \alpha_{v, j}^m|^2$ at exponent $m$. -/
noncomputable def rankinDirichletCoeff {n : ℕ} (L : LocalSatakeFactor n) (m : ℕ) : ℝ :=
  ‖satakePowerSum L m‖ ^ 2

/-- Ray-character-twisted $m$-th power sum $\sum_{j=1}^n (\psi(\varpi_v)\,\alpha_{v, j})^m$. -/
def twistedSatakePowerSum {n : ℕ} {G : Type*} [CommGroup G]
    (L : LocalSatakeFactor n) (ψ : AddChar (Additive G) ℂ) (ϖ : G) (m : ℕ) : ℂ :=
  ∑ j : Fin n, (evalRayChar ψ ϖ * L.satake j) ^ m

/-- Complex $m$-th logarithmic-derivative coefficient of $(\pi \otimes \psi) \times \tilde{\pi}$ at
an unramified place with Frobenius class `ϖ`. -/
noncomputable def twistedRankinTerm {n : ℕ} {G : Type*} [CommGroup G]
    (L : LocalSatakeFactor n) (ψ : AddChar (Additive G) ℂ) (ϖ : G) (m : ℕ) : ℂ :=
  twistedSatakePowerSum L ψ ϖ m * starRingEnd ℂ (satakePowerSum L m)

/-- Nonnegative Fejér cosine phase kernel $1 + \cos \varphi \ge 0$. -/
noncomputable def fejerCosineKernel (φ : ℝ) : ℝ :=
  1 + Real.cos φ

/-- At exponent $m = 0$, `satakePowerSum L 0` equals the rank $(n : ℂ)$. -/
@[scoped simp] theorem satakePowerSum_zero {n : ℕ} (L : LocalSatakeFactor n) :
    satakePowerSum L 0 = (n : ℂ) := by simp [satakePowerSum]

/-- At exponent $m = 0$, `rankinDirichletCoeff L 0` equals $(n : ℝ)^2$. -/
@[scoped simp] theorem rankinDirichletCoeff_zero {n : ℕ} (L : LocalSatakeFactor n) :
    rankinDirichletCoeff L 0 = (n : ℝ) ^ 2 := by simp [rankinDirichletCoeff]

/-- Twisting by `0` leaves `twistedSatakePowerSum` unchanged. -/
@[scoped simp] theorem twistedSatakePowerSum_zero_char {n : ℕ} {G : Type*} [CommGroup G]
    (L : LocalSatakeFactor n) (ϖ : G) (m : ℕ) :
    twistedSatakePowerSum L (0 : AddChar (Additive G) ℂ) ϖ m = satakePowerSum L m := by
  simp [twistedSatakePowerSum, satakePowerSum]

/-- Global nonnegativity $0 \le A_v(m)$ of untwisted Rankin-Selberg coefficients. -/
theorem rankinDirichletCoeff_nonneg {n : ℕ} (L : LocalSatakeFactor n) (m : ℕ) :
    0 ≤ rankinDirichletCoeff L m :=
  sq_nonneg ‖satakePowerSum L m‖

private lemma pow_re_eq_norm_pow_mul_cos (z : ℂ) (m : ℕ) :
    (z ^ m).re = ‖z‖ ^ m * Real.cos ((m : ℝ) * Complex.arg z) := by
  have hexp_pow : ∀ k : ℕ,
      (Complex.exp (Complex.arg z * Complex.I)) ^ k =
        Complex.exp (((k : ℝ) * Complex.arg z : ℝ) * Complex.I) := by
    intro k
    induction k with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ih, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I z).symm]
  rw [mul_pow, hexp_pow m, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- Nonnegativity of `fejerCosineKernel` and exact phase-power identity
`‖z‖ ^ m * fejerCosineKernel ((m : ℝ) * Complex.arg z) = ‖z‖ ^ m + (z ^ m).re`. -/
theorem fejerCosineKernel_nonneg_and_pow_re (z : ℂ) (m : ℕ) :
    0 ≤ fejerCosineKernel ((m : ℝ) * Complex.arg z) ∧
      ‖z‖ ^ m * fejerCosineKernel ((m : ℝ) * Complex.arg z) = ‖z‖ ^ m + (z ^ m).re := by
  refine ⟨by linarith [Real.neg_one_le_cos ((m : ℝ) * Complex.arg z),
    show fejerCosineKernel ((m : ℝ) * Complex.arg z) =
      1 + Real.cos ((m : ℝ) * Complex.arg z) from rfl], ?_⟩
  rw [fejerCosineKernel, mul_add, mul_one, pow_re_eq_norm_pow_mul_cos]

/-- Pointwise triangle-inequality bound on `‖satakePowerSum L m‖` under `IsUnramifiedSatake`. -/
theorem norm_satakePowerSum_le {n : ℕ} {L : LocalSatakeFactor n}
    (hL : IsUnramifiedSatake L) (m : ℕ) :
    ‖satakePowerSum L m‖ ≤ (n : ℝ) * (L.normNat : ℝ) ^ ((m : ℝ) * L.theta) := by
  have hqpos : 0 < (L.normNat : ℝ) := by linarith [one_lt_cast_of_two_le hL.2.1]
  calc
    ‖satakePowerSum L m‖ ≤ ∑ j : Fin n, ‖(L.satake j) ^ m‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, ((L.normNat : ℝ) ^ L.theta) ^ m := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL.2.2.2.1 j).2 m
    _ = (n : ℝ) * ((L.normNat : ℝ) ^ L.theta) ^ m := by simp
    _ = (n : ℝ) * (L.normNat : ℝ) ^ ((m : ℝ) * L.theta) := by
      rw [← Real.rpow_natCast ((L.normNat : ℝ) ^ L.theta) m, ← Real.rpow_mul hqpos.le,
        mul_comm L.theta (m : ℝ)]

/-- Quadratic upper bound $A_v(m) \le n^2 q_v^{2 m \theta_v}$ under `IsUnramifiedSatake`. -/
theorem rankinDirichletCoeff_le {n : ℕ} {L : LocalSatakeFactor n}
    (hL : IsUnramifiedSatake L) (m : ℕ) :
    rankinDirichletCoeff L m ≤ (n : ℝ) ^ 2 * (L.normNat : ℝ) ^ (2 * (m : ℝ) * L.theta) := by
  have hqpos : 0 < (L.normNat : ℝ) := by linarith [one_lt_cast_of_two_le hL.2.1]
  calc
    rankinDirichletCoeff L m
      ≤ ((n : ℝ) * (L.normNat : ℝ) ^ ((m : ℝ) * L.theta)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_satakePowerSum_le hL m) 2
    _ = (n : ℝ) ^ 2 * ((L.normNat : ℝ) ^ ((m : ℝ) * L.theta)) ^ (2 : ℕ) := by ring
    _ = (n : ℝ) ^ 2 * (L.normNat : ℝ) ^ (2 * (m : ℝ) * L.theta) := by
      rw [← Real.rpow_natCast ((L.normNat : ℝ) ^ ((m : ℝ) * L.theta)) 2,
        ← Real.rpow_mul hqpos.le]
      push_cast
      ring_nf

/-- Factorization of `twistedSatakePowerSum` into `evalRayChar ψ (ϖ ^ m)` times `satakePowerSum`. -/
theorem twistedSatakePowerSum_eq_mul {n : ℕ} {G : Type*} [CommGroup G]
    (L : LocalSatakeFactor n) (ψ : AddChar (Additive G) ℂ) (ϖ : G) (m : ℕ) :
    twistedSatakePowerSum L ψ ϖ m = evalRayChar ψ (ϖ ^ m) * satakePowerSum L m := by
  rw [twistedSatakePowerSum, satakePowerSum, evalRayChar_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ _

/-- Factorization of `twistedRankinTerm` as `evalRayChar ψ (ϖ ^ m) * rankinDirichletCoeff L m`. -/
theorem twistedRankinTerm_eq_mul {n : ℕ} {G : Type*} [CommGroup G]
    (L : LocalSatakeFactor n) (ψ : AddChar (Additive G) ℂ) (ϖ : G) (m : ℕ) :
    twistedRankinTerm L ψ ϖ m = evalRayChar ψ (ϖ ^ m) * (rankinDirichletCoeff L m : ℂ) := by
  rw [twistedRankinTerm, twistedSatakePowerSum_eq_mul, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, rankinDirichletCoeff]

/-- Twisting invariance along the progression `orderOf ϖ ∣ m`. -/
theorem twistedRankinTerm_eq_of_dvd_orderOf {n : ℕ} {G : Type*} [CommGroup G]
    (L : LocalSatakeFactor n) (ψ : AddChar (Additive G) ℂ) (ϖ : G) {m : ℕ}
    (hdvd : orderOf ϖ ∣ m) :
    twistedRankinTerm L ψ ϖ m = (rankinDirichletCoeff L m : ℂ) := by
  rw [twistedRankinTerm_eq_mul, orderOf_dvd_iff_pow_eq_one.mp hdvd, evalRayChar_one, one_mul]

/-- Character-dual average of `twistedRankinTerm`: isolates `orderOf ϖ ∣ m` with exact weight
`rankinDirichletCoeff L m`. -/
theorem avg_twistedRankinTerm_eq_ite {n : ℕ} {G : Type*} [CommGroup G] [Finite G]
    (L : LocalSatakeFactor n) (ϖ : G) (m : ℕ) :
    (Nat.card G : ℂ)⁻¹ * (∑ ψ : AddChar (Additive G) ℂ, twistedRankinTerm L ψ ϖ m) =
      if orderOf ϖ ∣ m then (rankinDirichletCoeff L m : ℂ) else 0 := by
  classical
  have hrew : (∑ ψ : AddChar (Additive G) ℂ, twistedRankinTerm L ψ ϖ m) =
      (∑ ψ : AddChar (Additive G) ℂ, evalRayChar ψ (ϖ ^ m * 1⁻¹)) *
        (rankinDirichletCoeff L m : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [inv_one, mul_one, twistedRankinTerm_eq_mul]
  rw [hrew, ← mul_assoc, ← rayIndicator, rayIndicator_eq_ite]
  simp only [← orderOf_dvd_iff_pow_eq_one]
  split_ifs
  · exact one_mul _
  · exact zero_mul _

private lemma half_le_cos_of_abs_le_pi_div_three {x : ℝ} (hx : |x| ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs x, ← Real.cos_pi_div_three]
  have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, hx.trans hpi⟩ ⟨by positivity, hpi⟩ hx

private lemma exists_dirichlet_sixth_step {n : ℕ} (φ : Fin n → ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ^ n ∧
      ∀ j : Fin n, ∃ N : ℤ, |(k : ℝ) * φ j - (N : ℝ)| ≤ 1 / 6 := by
  set cell : Fin (6 ^ n + 1) → (Fin n → Fin 6) := fun t j ↦
    ⟨(⌊6 * Int.fract ((t.val : ℝ) * φ j)⌋).toNat, by
      have h0 : 0 ≤ 6 * Int.fract ((t.val : ℝ) * φ j) :=
        mul_nonneg (by norm_num) (Int.fract_nonneg _)
      have h6 : 6 * Int.fract ((t.val : ℝ) * φ j) < 6 := by
        linarith [Int.fract_lt_one ((t.val : ℝ) * φ j)]
      have hfl0 : 0 ≤ ⌊6 * Int.fract ((t.val : ℝ) * φ j)⌋ := Int.floor_nonneg.mpr h0
      have hfl6 : ⌊6 * Int.fract ((t.val : ℝ) * φ j)⌋ < 6 :=
        Int.floor_lt.mpr (by exact_mod_cast h6)
      omega⟩
  obtain ⟨t₁, t₂, htne, hcell⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  set a : Fin (6 ^ n + 1) := min t₁ t₂ with ha_def
  set b : Fin (6 ^ n + 1) := max t₁ t₂ with hb_def
  have hab : a.val < b.val := Fin.lt_def.mp (min_lt_max.mpr htne)
  have hb_lt : b.val < 6 ^ n + 1 := b.isLt
  have hcell_ab : cell a = cell b := by
    rw [ha_def, hb_def]
    rcases min_choice t₁ t₂ with ha | ha
    · rcases max_choice t₁ t₂ with hb | hb
      · rw [ha, hb]
      · rw [ha, hb, hcell]
    · rcases max_choice t₁ t₂ with hb | hb
      · rw [ha, hb, hcell.symm]
      · rw [ha, hb]
  refine ⟨b.val - a.val, by omega, by omega, fun j ↦ ?_⟩
  have hj : (cell a j).val = (cell b j).val := congrArg (fun f ↦ (f j).val) hcell_ab
  set fa : ℝ := Int.fract ((a.val : ℝ) * φ j)
  set fb : ℝ := Int.fract ((b.val : ℝ) * φ j)
  have ha_nn : 0 ≤ ⌊6 * fa⌋ := Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  have hb_nn : 0 ≤ ⌊6 * fb⌋ := Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  have hfl_cast : (⌊6 * fa⌋ : ℝ) = (⌊6 * fb⌋ : ℝ) := by
    have hnat : (⌊6 * fa⌋).toNat = (⌊6 * fb⌋).toNat := hj
    exact_mod_cast (by omega : ⌊6 * fa⌋ = ⌊6 * fb⌋)
  refine ⟨⌊(b.val : ℝ) * φ j⌋ - ⌊(a.val : ℝ) * φ j⌋, ?_⟩
  have hdiff : ((b.val - a.val : ℕ) : ℝ) * φ j -
      ((⌊(b.val : ℝ) * φ j⌋ - ⌊(a.val : ℝ) * φ j⌋ : ℤ) : ℝ) = fb - fa := by
    rw [Nat.cast_sub hab.le]
    push_cast
    linarith [Int.floor_add_fract ((a.val : ℝ) * φ j), Int.floor_add_fract ((b.val : ℝ) * φ j)]
  rw [hdiff, abs_le]
  exact ⟨by linarith [Int.floor_le (6 * fb), Int.lt_floor_add_one (6 * fa)],
    by linarith [Int.floor_le (6 * fa), Int.lt_floor_add_one (6 * fb)]⟩

/-- **Simultaneous Satake phase alignment along an arithmetic progression** (Luo-Rudnick-Sarnak):
for any unramified Satake factor `L` of rank $n \ge 2$ and any modulus $M \ge 1$, there exists a
multiple $m$ of $M$ with $1 \le m \le 6^n M$ at which every Satake power $(L.\mathrm{satake}\,j)^m$
has real part at least $\frac{1}{2} \|L.\mathrm{satake}\,j\|^m$ and
$A_v(m) \ge \frac{1}{4} q_v^{2 m \theta_v}$. -/
theorem exists_progression_satake_phase_aligned {n : ℕ} {L : LocalSatakeFactor n}
    (hL : IsUnramifiedSatake L) {M : ℕ} (hM : 1 ≤ M) :
    ∃ m : ℕ, M ∣ m ∧ 1 ≤ m ∧ m ≤ 6 ^ n * M ∧
      (∀ j : Fin n, (1 / 2 : ℝ) * ‖L.satake j‖ ^ m ≤ ((L.satake j) ^ m).re) ∧
      (1 / 4 : ℝ) * (L.normNat : ℝ) ^ (2 * (m : ℝ) * L.theta) ≤ rankinDirichletCoeff L m := by
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  set φ : Fin n → ℝ := fun j ↦ ((M : ℝ) * Complex.arg (L.satake j)) / (2 * Real.pi)
  obtain ⟨k, hk1, hkle, hkapprox⟩ := exists_dirichlet_sixth_step φ
  have halign_all : ∀ j : Fin n,
      (1 / 2 : ℝ) * ‖L.satake j‖ ^ (k * M) ≤ ((L.satake j) ^ (k * M)).re := fun j ↦ by
    obtain ⟨N, hN⟩ := hkapprox j
    set θj : ℝ := ((k * M : ℕ) : ℝ) * Complex.arg (L.satake j)
    set δ : ℝ := θj - (N : ℝ) * (2 * Real.pi)
    have hδ_eq : δ = (2 * Real.pi) * ((k : ℝ) * φ j - (N : ℝ)) := by
      simp only [δ, θj, φ]
      push_cast
      field_simp [h2pi_pos.ne']
    have hδ_abs : |δ| ≤ Real.pi / 3 := by
      rw [hδ_eq, abs_mul, abs_of_pos h2pi_pos]
      linarith [mul_le_mul_of_nonneg_left hN h2pi_pos.le]
    have hcos_θ : Real.cos θj = Real.cos δ := by
      rw [show θj = δ + (N : ℝ) * (2 * Real.pi) by simp [δ], Real.cos_add_int_mul_two_pi]
    rw [pow_re_eq_norm_pow_mul_cos, mul_comm (1 / 2 : ℝ),
      show ((k * M : ℕ) : ℝ) * Complex.arg (L.satake j) = θj from rfl, hcos_θ]
    exact mul_le_mul_of_nonneg_left (half_le_cos_of_abs_le_pi_div_three hδ_abs)
      (pow_nonneg (norm_nonneg _) _)
  refine ⟨k * M, ⟨k, mul_comm k M⟩, le_trans hM (Nat.le_mul_of_pos_left M hk1),
    Nat.mul_le_mul_right M hkle, halign_all, ?_⟩
  have hre_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ((L.satake j) ^ (k * M)).re :=
    fun j _ ↦ le_trans (by positivity) (halign_all j)
  have hmax_le : ((L.satake L.maxIdx) ^ (k * M)).re ≤ (satakePowerSum L (k * M)).re := by
    rw [satakePowerSum, Complex.re_sum]
    exact Finset.single_le_sum hre_nn (Finset.mem_univ L.maxIdx)
  have hqpos : 0 < (L.normNat : ℝ) := by linarith [one_lt_cast_of_two_le hL.2.1]
  have hpow_max : ‖L.satake L.maxIdx‖ ^ (k * M) =
      (L.normNat : ℝ) ^ (((k * M : ℕ) : ℝ) * L.theta) := by
    rw [hL.2.2.2.2, ← Real.rpow_natCast ((L.normNat : ℝ) ^ L.theta) (k * M),
      ← Real.rpow_mul hqpos.le, mul_comm]
  have hlow_norm : (1 / 2 : ℝ) * (L.normNat : ℝ) ^ (((k * M : ℕ) : ℝ) * L.theta) ≤
      ‖satakePowerSum L (k * M)‖ :=
    (by rw [hpow_max] : (1 / 2 : ℝ) * (L.normNat : ℝ) ^ (((k * M : ℕ) : ℝ) * L.theta) =
      (1 / 2 : ℝ) * ‖L.satake L.maxIdx‖ ^ (k * M)).trans_le
      ((halign_all L.maxIdx).trans (hmax_le.trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))))
  calc
    (1 / 4 : ℝ) * (L.normNat : ℝ) ^ (2 * ((k * M : ℕ) : ℝ) * L.theta)
      = ((1 / 2 : ℝ) * (L.normNat : ℝ) ^ (((k * M : ℕ) : ℝ) * L.theta)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((L.normNat : ℝ) ^ _) 2, ← Real.rpow_mul hqpos.le]
        norm_num
        ring_nf
    _ ≤ ‖satakePowerSum L (k * M)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow_norm 2
    _ = rankinDirichletCoeff L (k * M) := rfl

/-- Arbitrarily large aligned progression multiples: for every $M \ge 1$ and cutoff $B \ge 1$,
there exists $m \ge B$ divisible by $M$ such that $A_v(m) \ge \frac{1}{4} q_v^{2 m \theta_v}$. -/
theorem frequently_progression_rankinDirichletCoeff_ge {n : ℕ} {L : LocalSatakeFactor n}
    (hL : IsUnramifiedSatake L) {M B : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B) :
    ∃ m : ℕ, B ≤ m ∧ M ∣ m ∧
      (1 / 4 : ℝ) * (L.normNat : ℝ) ^ (2 * (m : ℝ) * L.theta) ≤ rankinDirichletCoeff L m := by
  obtain ⟨m, ⟨k, rfl⟩, hm1, -, -, hcoeff⟩ :=
    exists_progression_satake_phase_aligned hL (Nat.mul_pos hB hM)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hm1
  exact ⟨B * M * k, (Nat.le_mul_of_pos_right B (Nat.mul_pos hM hk_pos)).trans_eq
    (Nat.mul_assoc B M k).symm, ⟨B * k, by ring⟩, hcoeff⟩

/-- Concrete rank-$2$ unramified Satake factor with $q = 16$, $\theta = 1/4$, and distinct roots. -/
noncomputable def rankTwoSatakeFactor : LocalSatakeFactor 2 where
  normNat := 16
  theta := 1 / 4
  maxIdx := 0
  satake := ![(2 : ℂ), (1 / 2 : ℂ) * Complex.I]

/-- Concrete rank-$3$ unramified Satake factor with $q = 8$, $\theta = 1/3$, and distinct roots. -/
noncomputable def rankThreeSatakeFactor : LocalSatakeFactor 3 where
  normNat := 8
  theta := 1 / 3
  maxIdx := 1
  satake := ![(3 / 4 : ℂ), (2 : ℂ) * Complex.I, -(2 / 3 : ℂ) * Complex.I]

private lemma sixteen_rpow_quarter : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma eight_rpow_third : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The concrete rank-$2$ configuration `rankTwoSatakeFactor` satisfies `IsUnramifiedSatake`,
attains root magnitude $2$ at `maxIdx`, and has distinct Satake coordinates. -/
theorem isUnramifiedSatake_rankTwoSatakeFactor :
    IsUnramifiedSatake rankTwoSatakeFactor ∧
      (rankTwoSatakeFactor.normNat : ℝ) ^ rankTwoSatakeFactor.theta = 2 ∧
      ‖rankTwoSatakeFactor.satake rankTwoSatakeFactor.maxIdx‖ = 2 ∧
      rankTwoSatakeFactor.satake 0 ≠ rankTwoSatakeFactor.satake 1 := by
  have h16 : ((rankTwoSatakeFactor.normNat : ℝ) ^ rankTwoSatakeFactor.theta) = 2 :=
    sixteen_rpow_quarter
  have hmax : ‖rankTwoSatakeFactor.satake rankTwoSatakeFactor.maxIdx‖ = 2 := by
    simp [rankTwoSatakeFactor]
  refine ⟨⟨by decide, by decide, ⟨by norm_num [rankTwoSatakeFactor],
    by norm_num [rankTwoSatakeFactor]⟩, fun j ↦ ?_, hmax.trans h16.symm⟩,
    h16, hmax, fun heq ↦ ?_⟩
  · rw [h16]
    fin_cases j
    · simp only [rankTwoSatakeFactor, Fin.zero_eta, Matrix.cons_val_zero, Complex.norm_ofNat]
      exact ⟨by norm_num, le_rfl⟩
    · simp only [rankTwoSatakeFactor, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_I, mul_one]
      exact ⟨by norm_num, by norm_num⟩
  · have hre := congrArg Complex.re heq
    simp [rankTwoSatakeFactor] at hre

/-- The concrete rank-$3$ configuration `rankThreeSatakeFactor` satisfies `IsUnramifiedSatake` and
has pairwise distinct Satake norms. -/
theorem isUnramifiedSatake_rankThreeSatakeFactor :
    IsUnramifiedSatake rankThreeSatakeFactor ∧
      ‖rankThreeSatakeFactor.satake 0‖ ≠ ‖rankThreeSatakeFactor.satake 1‖ ∧
      ‖rankThreeSatakeFactor.satake 1‖ ≠ ‖rankThreeSatakeFactor.satake 2‖ := by
  have h8 : ((rankThreeSatakeFactor.normNat : ℝ) ^ rankThreeSatakeFactor.theta) = 2 :=
    eight_rpow_third
  refine ⟨⟨by decide, by decide, ⟨by norm_num [rankThreeSatakeFactor],
    by norm_num [rankThreeSatakeFactor]⟩, fun j ↦ ?_, ?_⟩, ?_, ?_⟩
  · rw [h8]
    fin_cases j
    · simp only [rankThreeSatakeFactor, Fin.zero_eta, Matrix.cons_val_zero, norm_div,
        Complex.norm_ofNat]
      exact ⟨by norm_num, by norm_num⟩
    · simp only [rankThreeSatakeFactor, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      exact ⟨by norm_num, le_rfl⟩
    · simp only [rankThreeSatakeFactor, Fin.reduceFinMk, Matrix.cons_val, norm_neg, norm_mul,
        norm_div, Complex.norm_ofNat, Complex.norm_I, mul_one]
      exact ⟨by norm_num, by norm_num⟩
  · rw [h8]
    simp [rankThreeSatakeFactor]
  · simp [rankThreeSatakeFactor]
    norm_num
  · simp [rankThreeSatakeFactor]
    norm_num

end SatakePhaseAlignment

/-! ### Twisted Rankin-Selberg Series and Bushnell-Henniart Conductor Growth -/

section ConductorAndSeries

/-- Pure mathematical specification of a global Rankin-Selberg logarithmic-derivative series
twisted by a finite ray-class character family. -/
structure TwistedRankinSeries (G : Type*) [CommGroup G] (n : ℕ) where
  /-- Unramified local Satake factor at the distinguished place $v_0$. -/
  localFactor : LocalSatakeFactor n
  /-- Ray-class character family of rank $n$ and modulus norm $N(\mathfrak{f}_\chi)$. -/
  rayFamily : RayCharacterFamily G
  /-- Real convergence abscissa $\sigma_0 \in [2 \theta_{v_0}, 1)$ of the Dirichlet series. -/
  abscissa : ℝ
  /-- Untwisted logarithmic analytic conductor $\log Q(\pi \times \tilde{\pi}) > 0$. -/
  baseLogConductor : ℝ
  /-- Per-twist logarithmic analytic conductor $\log Q((\pi \otimes \psi) \times \tilde{\pi})$. -/
  twistedLogCond : AddChar (Additive G) ℂ → ℝ
  /-- Nonnegative auxiliary Dirichlet-series remainder weights $B(m) \in [0, 1]$ outside $v_0$. -/
  nonTowerWeight : ℕ → ℝ

/-- Conductor growth increment $n^2 [F : \mathbb{Q}] \log N(\mathfrak{f}_\chi)$. -/
noncomputable def rankinConductorShift (F : Type*) [Field F] [NumberField F]
    (n modulusNorm : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (Module.finrank ℚ F : ℝ) * Real.log (modulusNorm : ℝ)

/-- Upper envelope $\log Q(\pi \times \tilde{\pi}) + n^2 [F : \mathbb{Q}] \log N(\mathfrak{f}_\chi)$
for the logarithmic analytic conductor of $(\pi \otimes \psi) \times \tilde{\pi}$. -/
noncomputable def rankinConductorUpperLog (F : Type*) [Field F] [NumberField F]
    {G : Type*} [CommGroup G] {n : ℕ} (S : TwistedRankinSeries G n) : ℝ :=
  S.baseLogConductor + rankinConductorShift F n S.rayFamily.modulusNorm

/-- Convergence admissibility predicate for `TwistedRankinSeries`. -/
def IsConvergentRankinSeries {G : Type*} [CommGroup G] {n : ℕ}
    (S : TwistedRankinSeries G n) : Prop :=
  IsUnramifiedSatake S.localFactor ∧ IsAdmissibleRayFamily S.rayFamily ∧
    S.rayFamily.rank = n ∧ S.abscissa ∈ Set.Ico (2 * S.localFactor.theta) 1 ∧
    ∀ m : ℕ, S.nonTowerWeight m ∈ Set.Icc (0 : ℝ) 1

/-- Bushnell-Henniart conductor admissibility predicate over a number field `F`. -/
def IsConductorBounded (F : Type*) [Field F] [NumberField F]
    {G : Type*} [CommGroup G] {n : ℕ} (S : TwistedRankinSeries G n) : Prop :=
  IsConvergentRankinSeries S ∧ 0 < S.baseLogConductor ∧
    ∀ ψ : AddChar (Additive G) ℂ,
      S.twistedLogCond ψ ∈ Set.Icc (0 : ℝ) (rankinConductorUpperLog F S)

/-- Positivity of `Module.finrank ℚ F` and `rankinConductorShift F n modulusNorm`. -/
theorem rankinConductorShift_pos (F : Type*) [Field F] [NumberField F]
    {n modulusNorm : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ modulusNorm) :
    0 < Module.finrank ℚ F ∧ 0 < rankinConductorShift F n modulusNorm := by
  have hdeg : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  exact ⟨hdeg, mul_pos (mul_pos (pow_pos hn0 2) (Nat.cast_pos.mpr hdeg)) (log_pos_of_two_le hm)⟩

/-- Explicit Bushnell-Henniart conductor upper bound on every twist under `IsConductorBounded`. -/
theorem twistedLogCond_le_upperLog (F : Type*) [Field F] [NumberField F]
    {G : Type*} [CommGroup G] {n : ℕ} {S : TwistedRankinSeries G n}
    (hS : IsConductorBounded F S) (ψ : AddChar (Additive G) ℂ) :
    S.baseLogConductor < rankinConductorUpperLog F S ∧
      S.twistedLogCond ψ ≤
        S.baseLogConductor +
          (n : ℝ) ^ 2 * (Module.finrank ℚ F : ℝ) * Real.log (S.rayFamily.modulusNorm : ℝ) := by
  have hpos := rankinConductorShift_pos F hS.1.1.1 hS.1.2.1.2.1
  refine ⟨?_, ?_⟩
  · rw [rankinConductorUpperLog]
    linarith [hpos.2]
  · simpa [rankinConductorUpperLog, rankinConductorShift] using (hS.2.2 ψ).2

/-- Individual $m$-th Dirichlet-series summand of the $\psi$-twisted logarithmic derivative. -/
noncomputable def twistedSeriesTerm {G : Type*} [CommGroup G] {n : ℕ}
    (S : TwistedRankinSeries G n) (ψ : AddChar (Additive G) ℂ) (s : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0
  else
    evalRayChar ψ (S.rayFamily.frobElem ^ m) *
      ((Real.log (S.localFactor.normNat : ℝ) * rankinDirichletCoeff S.localFactor m +
          S.nonTowerWeight m : ℝ) : ℂ) *
      (S.localFactor.normNat : ℂ) ^ (-(m : ℂ) * s)

/-- Infinite $\psi$-twisted logarithmic-derivative Dirichlet series. -/
noncomputable def twistedLogDerivSeries {G : Type*} [CommGroup G] {n : ℕ}
    (S : TwistedRankinSeries G n) (ψ : AddChar (Additive G) ℂ) (s : ℂ) : ℂ :=
  ∑' m : ℕ, twistedSeriesTerm S ψ s m

/-- At $m = 0$, `twistedSeriesTerm` vanishes identically. -/
@[scoped simp] theorem twistedSeriesTerm_zero {G : Type*} [CommGroup G] {n : ℕ}
    (S : TwistedRankinSeries G n) (ψ : AddChar (Additive G) ℂ) (s : ℂ) :
    twistedSeriesTerm S ψ s 0 = 0 := by simp [twistedSeriesTerm]

private lemma norm_twistedSeriesTerm_le {G : Type*} [CommGroup G] [Finite G] {n : ℕ}
    {S : TwistedRankinSeries G n} (hS : IsConvergentRankinSeries S)
    (ψ : AddChar (Additive G) ℂ) (s : ℂ) (m : ℕ) :
    ‖twistedSeriesTerm S ψ s m‖ ≤
      (Real.log (S.localFactor.normNat : ℝ) * (n : ℝ) ^ 2 + 1) *
        ((S.localFactor.normNat : ℝ) ^ (2 * S.localFactor.theta - s.re)) ^ m := by
  set q : ℝ := (S.localFactor.normNat : ℝ)
  have hq1 : 1 < q := one_lt_cast_of_two_le hS.1.2.1
  have hqpos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log q := log_pos_of_two_le hS.1.2.1
  by_cases hm : m = 0
  · subst hm
    simp only [twistedSeriesTerm_zero, norm_zero, pow_zero, mul_one]
    positivity
  · simp only [twistedSeriesTerm, hm, ↓reduceIte]
    rw [norm_mul, norm_mul, norm_evalRayChar_eq_one, one_mul,
      show (S.localFactor.normNat : ℂ) = (q : ℂ) by simp [q],
      Complex.norm_cpow_eq_rpow_re_of_pos hqpos]
    simp only [neg_mul, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, neg_re]
    have hcoeff_nn : 0 ≤ Real.log q * rankinDirichletCoeff S.localFactor m + S.nonTowerWeight m :=
      add_nonneg (mul_nonneg hlog_pos.le (rankinDirichletCoeff_nonneg S.localFactor m))
        (hS.2.2.2.2 m).1
    rw [Complex.norm_real, Real.norm_of_nonneg hcoeff_nn]
    have hθ0 : 0 ≤ S.localFactor.theta := hS.1.2.2.1.1
    have h1_le : 1 ≤ q ^ (2 * (m : ℝ) * S.localFactor.theta) :=
      Real.one_le_rpow hq1.le (by positivity)
    have hcoeff_le : Real.log q * rankinDirichletCoeff S.localFactor m + S.nonTowerWeight m ≤
        (Real.log q * (n : ℝ) ^ 2 + 1) * q ^ (2 * (m : ℝ) * S.localFactor.theta) := by
      linarith [mul_le_mul_of_nonneg_left (rankinDirichletCoeff_le hS.1 m) hlog_pos.le,
        (hS.2.2.2.2 m).2]
    refine (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hqpos.le _)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hqpos, ← Real.rpow_natCast (q ^ _) m, ← Real.rpow_mul hqpos.le]
    congr 2
    ring

/-- Absolute convergence of `twistedSeriesTerm S ψ s` across the half-plane `S.abscissa < s.re`. -/
theorem summable_twistedSeriesTerm {G : Type*} [CommGroup G] [Finite G] {n : ℕ}
    {S : TwistedRankinSeries G n} (hS : IsConvergentRankinSeries S)
    (ψ : AddChar (Additive G) ℂ) (s : ℂ) (hab : S.abscissa < s.re) :
    Summable (twistedSeriesTerm S ψ s) := by
  have hq1 : 1 < (S.localFactor.normNat : ℝ) := one_lt_cast_of_two_le hS.1.2.1
  have hr0 : 0 ≤ (S.localFactor.normNat : ℝ) ^ (2 * S.localFactor.theta - s.re) :=
    Real.rpow_nonneg (by linarith) _
  have hr1 : (S.localFactor.normNat : ℝ) ^ (2 * S.localFactor.theta - s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith [hS.2.2.2.1.1])
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr0 hr1).mul_left _) (norm_twistedSeriesTerm_le hS ψ s)

/-- Untwisted progression summand isolated after character-dual averaging. -/
noncomputable def progressionIsolatedTerm {G : Type*} [CommGroup G] {n : ℕ}
    (S : TwistedRankinSeries G n) (s : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0
  else if orderOf S.rayFamily.frobElem ∣ m then
    ((Real.log (S.localFactor.normNat : ℝ) * rankinDirichletCoeff S.localFactor m +
        S.nonTowerWeight m : ℝ) : ℂ) * (S.localFactor.normNat : ℂ) ^ (-(m : ℂ) * s)
  else 0

/-- Averaging `twistedLogDerivSeries S ψ s` over `AddChar (Additive G) ℂ` for `S.abscissa < s.re`
isolates the progression series supported on `orderOf S.rayFamily.frobElem ∣ m`. -/
theorem avg_twistedLogDerivSeries_eq_tsum_progression {G : Type*} [CommGroup G] [Finite G]
    {n : ℕ} {S : TwistedRankinSeries G n} (hS : IsConvergentRankinSeries S)
    (s : ℂ) (hab : S.abscissa < s.re) :
    (Nat.card G : ℂ)⁻¹ * (∑ ψ : AddChar (Additive G) ℂ, twistedLogDerivSeries S ψ s) =
      ∑' m : ℕ, progressionIsolatedTerm S s m := by
  classical
  rw [show (∑ ψ : AddChar (Additive G) ℂ, twistedLogDerivSeries S ψ s) =
      ∑ ψ : AddChar (Additive G) ℂ, ∑' m : ℕ, twistedSeriesTerm S ψ s m from rfl,
    (Summable.tsum_finsetSum fun ψ _ ↦ summable_twistedSeriesTerm hS ψ s hab).symm,
    ← tsum_mul_left]
  congr 1
  ext m
  by_cases hm : m = 0
  · subst hm
    simp [progressionIsolatedTerm]
  · simp only [twistedSeriesTerm, progressionIsolatedTerm, hm, ↓reduceIte]
    set W : ℂ := ((Real.log (S.localFactor.normNat : ℝ) * rankinDirichletCoeff S.localFactor m +
        S.nonTowerWeight m : ℝ) : ℂ) * (S.localFactor.normNat : ℂ) ^ (-(m : ℂ) * s)
    have hpull : (∑ ψ : AddChar (Additive G) ℂ,
        evalRayChar ψ (S.rayFamily.frobElem ^ m) *
          ((Real.log (S.localFactor.normNat : ℝ) * rankinDirichletCoeff S.localFactor m +
              S.nonTowerWeight m : ℝ) : ℂ) * (S.localFactor.normNat : ℂ) ^ (-(m : ℂ) * s)) =
        (∑ ψ : AddChar (Additive G) ℂ, evalRayChar ψ (S.rayFamily.frobElem ^ m * 1⁻¹)) * W := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ψ _ ↦ by rw [inv_one, mul_one, mul_assoc]
    rw [hpull, ← mul_assoc, ← rayIndicator, rayIndicator_eq_ite]
    simp only [← orderOf_dvd_iff_pow_eq_one]
    split_ifs
    · exact one_mul W
    · exact zero_mul W

end ConductorAndSeries

/-! ### Punctured Polar Shifts, Landau Tower Averaging, and Ground Realizations -/

section LandauAveraging

/-- Completed polar logarithmic-derivative term on the punctured plane $s \notin \{0, 1\}$. -/
noncomputable def completedPolarTerm {G : Type*} [CommGroup G]
    (R : RayCharacterFamily G) (ψ : AddChar (Additive G) ℂ) (s : ℂ) : ℂ :=
  @ite ℂ (ψ = R.poleChar) (Classical.propDecidable _) ((s - 1)⁻¹ + s⁻¹) 0

/-- Clearing `s * (s - 1)` on the character-averaged polar shift for `s ≠ 0` and `s ≠ 1`. -/
theorem mul_polar_avg_completedPolarTerm {G : Type*} [CommGroup G] [Finite G]
    (R : RayCharacterFamily G) (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    s * (s - 1) * ((Nat.card G : ℂ)⁻¹ * ∑ ψ : AddChar (Additive G) ℂ, completedPolarTerm R ψ s) =
      (Nat.card G : ℂ)⁻¹ * (2 * s - 1) := by
  classical
  have hsum : (∑ ψ : AddChar (Additive G) ℂ, completedPolarTerm R ψ s) = (s - 1)⁻¹ + s⁻¹ := by
    simp [completedPolarTerm]
  have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hclear : s * (s - 1) * ((s - 1)⁻¹ + s⁻¹) = 2 * s - 1 := by
    field_simp [hs0, hs1_sub]
    ring
  rw [hsum, show s * (s - 1) * ((Nat.card G : ℂ)⁻¹ * ((s - 1)⁻¹ + s⁻¹)) =
      (Nat.card G : ℂ)⁻¹ * (s * (s - 1) * ((s - 1)⁻¹ + s⁻¹)) by ring, hclear]

/-- Real residue contribution $\delta_{\psi = \chi_0} (\sigma - 1)^{-1}$ of the pole at $s = 1$. -/
noncomputable def poleResidueTerm {G : Type*} [CommGroup G]
    (R : RayCharacterFamily G) (ψ : AddChar (Additive G) ℂ) (σ : ℝ) : ℝ :=
  @ite ℝ (ψ = R.poleChar) (Classical.propDecidable _) ((σ - 1)⁻¹) 0

/-- Per-twist Hadamard-Landau majorant at $\sigma > 1$. -/
noncomputable def twistLandauMajorant {G : Type*} [CommGroup G] {n : ℕ}
    (S : TwistedRankinSeries G n) (ψ : AddChar (Additive G) ℂ) (σ : ℝ) : ℝ :=
  poleResidueTerm S.rayFamily ψ σ + S.twistedLogCond ψ

/-- Character-averaged Luo-Rudnick-Sarnak analytic upper bound over `F`. -/
noncomputable def landauAveragedBound (F : Type*) [Field F] [NumberField F]
    {G : Type*} [CommGroup G] [Finite G] {n : ℕ}
    (S : TwistedRankinSeries G n) (σ : ℝ) : ℝ :=
  ((Fintype.card (AddChar (Additive G) ℂ) : ℝ) * (σ - 1))⁻¹ + rankinConductorUpperLog F S

/-- Averaging `poleResidueTerm` for `1 < σ` suppresses the $s = 1$ pole by `(|G| : ℝ)⁻¹`. -/
theorem avg_poleResidueTerm_eq {G : Type*} [CommGroup G] [Finite G]
    (R : RayCharacterFamily G) {σ : ℝ} (hσ : 1 < σ) :
    0 < σ - 1 ∧
      (Nat.card G : ℝ)⁻¹ * (∑ ψ : AddChar (Additive G) ℂ, poleResidueTerm R ψ σ) =
        ((Nat.card G : ℝ) * (σ - 1))⁻¹ := by
  classical
  refine ⟨sub_pos.mpr hσ, ?_⟩
  rw [show (∑ ψ : AddChar (Additive G) ℂ, poleResidueTerm R ψ σ) = (σ - 1)⁻¹ by
    simp [poleResidueTerm], mul_inv]

/-- Averaging `twistLandauMajorant` under `IsConductorBounded F S` and `1 < σ` is bounded above by
`landauAveragedBound F S σ`. -/
theorem avg_twistLandauMajorant_le (F : Type*) [Field F] [NumberField F]
    {G : Type*} [CommGroup G] [Finite G] {n : ℕ}
    {S : TwistedRankinSeries G n} (hS : IsConductorBounded F S) {σ : ℝ} (hσ : 1 < σ) :
    (Nat.card G : ℝ)⁻¹ * (∑ ψ : AddChar (Additive G) ℂ, twistLandauMajorant S ψ σ) ≤
      landauAveragedBound F S σ := by
  rw [show (∑ ψ : AddChar (Additive G) ℂ, twistLandauMajorant S ψ σ) =
      (∑ ψ : AddChar (Additive G) ℂ, poleResidueTerm S.rayFamily ψ σ) +
        (∑ ψ : AddChar (Additive G) ℂ, S.twistedLogCond ψ) from Finset.sum_add_distrib,
    mul_add, (avg_poleResidueTerm_eq S.rayFamily hσ).2, landauAveragedBound,
    ← Nat.card_eq_fintype_card,
    (card_rayChar_eq_card G).1]
  have hcard_pos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hcond_sum : (∑ ψ : AddChar (Additive G) ℂ, S.twistedLogCond ψ) ≤
      (Nat.card G : ℝ) * rankinConductorUpperLog F S :=
    (Finset.sum_le_sum fun ψ _ ↦ (hS.2.2 ψ).2).trans_eq
      (by simp [← Nat.card_eq_fintype_card, (card_rayChar_eq_card G).1])
  have havg_cond : (Nat.card G : ℝ)⁻¹ * (∑ ψ : AddChar (Additive G) ℂ, S.twistedLogCond ψ) ≤
      rankinConductorUpperLog F S :=
    (mul_le_mul_of_nonneg_left hcond_sum (inv_nonneg.mpr hcard_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hcard_pos.ne' _)
  linarith

private lemma cpow_neg_mul_ofReal_eq {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (σ : ℝ) :
    ((q : ℂ) ^ (-(m : ℂ) * (σ : ℂ))) = (((q : ℝ) ^ (-(m : ℝ) * σ) : ℝ) : ℂ) := by
  have hqpos : 0 < (q : ℝ) := by linarith [one_lt_cast_of_two_le hq]
  have hcast_exp : -(m : ℂ) * (σ : ℂ) = ((-(m : ℝ) * σ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, hcast_exp, Complex.ofReal_cpow hqpos.le]

/-- Along `1 < σ`, every progression term at $m_0 \ge 1$ with `orderOf S.rayFamily.frobElem ∣ m₀`
is bounded above by the real part of the character-averaged series. -/
theorem single_progression_term_le_avg_re {G : Type*} [CommGroup G] [Finite G] {n : ℕ}
    {S : TwistedRankinSeries G n} (hS : IsConvergentRankinSeries S)
    (σ : ℝ) (hσ : 1 < σ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hdvd : orderOf S.rayFamily.frobElem ∣ m₀) :
    Real.log (S.localFactor.normNat : ℝ) * rankinDirichletCoeff S.localFactor m₀ *
        (S.localFactor.normNat : ℝ) ^ (-(m₀ : ℝ) * σ) ≤
      ((Nat.card G : ℂ)⁻¹ *
        ∑ ψ : AddChar (Additive G) ℂ, twistedLogDerivSeries S ψ (σ : ℂ)).re := by
  have hab : S.abscissa < (σ : ℂ).re := lt_trans hS.2.2.2.1.2 hσ
  rw [avg_twistedLogDerivSeries_eq_tsum_progression hS (σ : ℂ) hab]
  set q : ℝ := (S.localFactor.normNat : ℝ)
  have hqpos : 0 < q := by linarith [one_lt_cast_of_two_le hS.1.2.1]
  have hlog_nn : 0 ≤ Real.log q := (log_pos_of_two_le hS.1.2.1).le
  have hsum_prog : Summable (progressionIsolatedTerm S (σ : ℂ)) := by
    refine Summable.of_norm_bounded
      (summable_twistedSeriesTerm hS (0 : AddChar (Additive G) ℂ) (σ : ℂ) hab).norm fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm
      simp [progressionIsolatedTerm]
    · simp only [progressionIsolatedTerm, twistedSeriesTerm, hm, ↓reduceIte]
      split_ifs
      · simp only [evalRayChar_zero, one_mul, le_rfl]
      · rw [norm_zero]
        exact norm_nonneg _
  set realTerm : ℕ → ℝ := fun m ↦ (progressionIsolatedTerm S (σ : ℂ) m).re
  rw [Complex.re_tsum hsum_prog]
  have hterm_nn : ∀ m : ℕ, 0 ≤ realTerm m := fun m ↦ by
    simp only [realTerm, progressionIsolatedTerm]
    split_ifs
    · exact le_rfl
    · rw [cpow_neg_mul_ofReal_eq hS.1.2.1 m σ, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (add_nonneg
        (mul_nonneg hlog_nn (rankinDirichletCoeff_nonneg S.localFactor m)) (hS.2.2.2.2 m).1)
        (Real.rpow_nonneg hqpos.le _)
    · exact le_rfl
  have hm₀_ne : m₀ ≠ 0 := Nat.pos_iff_ne_zero.mp hm₀
  have hreal_m₀ : realTerm m₀ =
      (Real.log q * rankinDirichletCoeff S.localFactor m₀ + S.nonTowerWeight m₀) *
        q ^ (-(m₀ : ℝ) * σ) := by
    simp only [realTerm, progressionIsolatedTerm, hm₀_ne, hdvd, ↓reduceIte]
    rw [cpow_neg_mul_ofReal_eq hS.1.2.1 m₀ σ, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact (mul_le_mul_of_nonneg_right (by linarith [(hS.2.2.2.2 m₀).1])
    (Real.rpow_nonneg hqpos.le _)).trans
    (hreal_m₀.symm.trans_le ((Complex.reCLM.summable hsum_prog).le_tsum m₀ fun k _ ↦ hterm_nn k))

/-- **Luo-Rudnick-Sarnak twisted Landau tower isolation inequality**: under `IsConductorBounded F S`
and `1 < σ`, if every ray-class twist satisfies `(twistedLogDerivSeries S ψ (σ : ℂ)).re ≤
twistLandauMajorant S ψ σ`, then there exists an aligned multiple `m₀` of
`orderOf S.rayFamily.frobElem` with `1 ≤ m₀ ≤ 6 ^ n * orderOf S.rayFamily.frobElem` such that
$\frac{1}{4} (\log q_{v_0})\, q_{v_0}^{m_0 (2 \theta_{v_0} - \sigma)} \le
\mathrm{landauAveragedBound}\,F\,S\,\sigma$. -/
theorem exists_phase_aligned_tower_le_landauAveragedBound (F : Type*) [Field F] [NumberField F]
    {G : Type*} [CommGroup G] [Finite G] {n : ℕ}
    {S : TwistedRankinSeries G n} (hS : IsConductorBounded F S) (σ : ℝ) (hσ : 1 < σ)
    (hmaj : ∀ ψ : AddChar (Additive G) ℂ,
      (twistedLogDerivSeries S ψ (σ : ℂ)).re ≤ twistLandauMajorant S ψ σ) :
    ∃ m₀ : ℕ, orderOf S.rayFamily.frobElem ∣ m₀ ∧ 1 ≤ m₀ ∧
      m₀ ≤ 6 ^ n * orderOf S.rayFamily.frobElem ∧
      (1 / 4 : ℝ) * Real.log (S.localFactor.normNat : ℝ) *
          (S.localFactor.normNat : ℝ) ^ ((m₀ : ℝ) * (2 * S.localFactor.theta - σ)) ≤
        landauAveragedBound F S σ := by
  have hord_pos : 1 ≤ orderOf S.rayFamily.frobElem :=
    orderOf_pos_iff.mpr (isOfFinOrder_of_finite S.rayFamily.frobElem)
  obtain ⟨m₀, hdvd, hm₀_pos, hhiM, -, hA⟩ :=
    exists_progression_satake_phase_aligned hS.1.1 hord_pos
  refine ⟨m₀, hdvd, hm₀_pos, hhiM, ?_⟩
  set q : ℝ := (S.localFactor.normNat : ℝ)
  have hqpos : 0 < q := by linarith [one_lt_cast_of_two_le hS.1.1.2.1]
  have hlog_pos : 0 < Real.log q := log_pos_of_two_le hS.1.1.2.1
  have havg_re : ((Nat.card G : ℂ)⁻¹ *
      ∑ ψ : AddChar (Additive G) ℂ, twistedLogDerivSeries S ψ (σ : ℂ)).re ≤
      (Nat.card G : ℝ)⁻¹ * ∑ ψ : AddChar (Additive G) ℂ, twistLandauMajorant S ψ σ := by
    have hinv_cast : (Nat.card G : ℂ)⁻¹ = (((Nat.card G : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hinv_cast, Complex.re_ofReal_mul, Complex.re_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ ↦ hmaj ψ)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hpow_split : q ^ ((m₀ : ℝ) * (2 * S.localFactor.theta - σ)) =
      q ^ (2 * (m₀ : ℝ) * S.localFactor.theta) * q ^ (-(m₀ : ℝ) * σ) := by
    rw [← Real.rpow_add hqpos]
    congr 1
    ring
  calc
    (1 / 4 : ℝ) * Real.log q * q ^ ((m₀ : ℝ) * (2 * S.localFactor.theta - σ))
      = Real.log q * ((1 / 4 : ℝ) * q ^ (2 * (m₀ : ℝ) * S.localFactor.theta)) *
          q ^ (-(m₀ : ℝ) * σ) := by
        rw [hpow_split]
        ring
    _ ≤ Real.log q * rankinDirichletCoeff S.localFactor m₀ * q ^ (-(m₀ : ℝ) * σ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hlog_pos.le)
          (Real.rpow_nonneg hqpos.le _)
    _ ≤ ((Nat.card G : ℂ)⁻¹ *
          ∑ ψ : AddChar (Additive G) ℂ, twistedLogDerivSeries S ψ (σ : ℂ)).re :=
        single_progression_term_le_avg_re hS.1 σ hσ hm₀_pos hdvd
    _ ≤ (Nat.card G : ℝ)⁻¹ * ∑ ψ : AddChar (Additive G) ℂ, twistLandauMajorant S ψ σ := havg_re
    _ ≤ landauAveragedBound F S σ := avg_twistLandauMajorant_le F hS hσ

/-- Concrete rank-$2$ `TwistedRankinSeries` over `Multiplicative (ZMod 5)` with local norm $16$,
Satake exponent $\theta = 1/4$, convergence abscissa $3/4$, and base conductor $3$. -/
noncomputable def rankTwoRankinSeries : TwistedRankinSeries (Multiplicative (ZMod 5)) 2 where
  localFactor := rankTwoSatakeFactor
  rayFamily := quadraticRayFamily
  abscissa := 3 / 4
  baseLogConductor := 3
  twistedLogCond ψ := 3 + (1 - (ψ (1 : ZMod 5)).re) * Real.log 11
  nonTowerWeight m := 1 / ((m : ℝ) + 2)

/-- Concrete rank-$3$ `TwistedRankinSeries` over `Multiplicative (ZMod 7)` with local norm $8$,
Satake exponent $\theta = 1/3$, convergence abscissa $5/6$, and base conductor $6$. -/
noncomputable def rankThreeRankinSeries : TwistedRankinSeries (Multiplicative (ZMod 7)) 3 where
  localFactor := rankThreeSatakeFactor
  rayFamily := cubicRayFamily
  abscissa := 5 / 6
  baseLogConductor := 6
  twistedLogCond ψ := 6 + 2 * (1 - (ψ (1 : ZMod 7)).re) * Real.log 13
  nonTowerWeight m := ((m : ℝ) + 1) / ((m : ℝ) + 3) ^ 2

private lemma zmodAddEquiv_re_ne_one {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    (AddChar.zmodAddEquiv a (1 : ZMod N)).re ≠ 1 := by
  intro hre
  set ψ : AddChar (Additive (Multiplicative (ZMod N))) ℂ := AddChar.zmodAddEquiv a
  have hsq : Complex.normSq (AddChar.zmodAddEquiv a (1 : ZMod N)) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    change ‖evalRayChar ψ (Multiplicative.ofAdd (1 : ZMod N))‖ ^ 2 = 1
    rw [norm_evalRayChar_eq_one ψ _, one_pow]
  have him : (AddChar.zmodAddEquiv a (1 : ZMod N)).im = 0 := by
    rw [Complex.normSq_apply, hre] at hsq
    nlinarith
  have hz1 : AddChar.zmodAddEquiv a (1 : ZMod N) = 1 := Complex.ext hre him
  have hzero : AddChar.zmodAddEquiv a = AddChar.zmodAddEquiv (0 : ZMod N) := by
    rw [map_zero]
    ext x
    rw [show x = x.val • (1 : ZMod N) by rw [nsmul_one, ZMod.natCast_zmod_val],
      AddChar.map_nsmul_eq_pow, hz1, one_pow, AddChar.zero_apply]
  exact ha (AddChar.zmodAddEquiv.injective hzero)

/-- Both concrete producers `rankTwoRankinSeries` and `rankThreeRankinSeries` satisfy
`IsConvergentRankinSeries` and `IsConductorBounded ℚ` with nonconstant functional fields. -/
theorem isConductorBounded_ground_rankinSeries :
    IsConductorBounded ℚ rankTwoRankinSeries ∧
      IsConductorBounded ℚ rankThreeRankinSeries ∧
      rankTwoRankinSeries.nonTowerWeight 0 ≠ rankTwoRankinSeries.nonTowerWeight 1 ∧
      rankThreeRankinSeries.nonTowerWeight 0 ≠ rankThreeRankinSeries.nonTowerWeight 1 ∧
      rankThreeRankinSeries.twistedLogCond 0 ≠
        rankThreeRankinSeries.twistedLogCond rankThreeRankinSeries.rayFamily.poleChar := by
  have hconv2 : IsConvergentRankinSeries rankTwoRankinSeries :=
    ⟨isUnramifiedSatake_rankTwoSatakeFactor.1, isAdmissibleRayFamily_quadraticRayFamily, rfl,
      ⟨by norm_num [rankTwoRankinSeries, rankTwoSatakeFactor], by norm_num [rankTwoRankinSeries]⟩,
      fun m ↦ ⟨div_nonneg zero_le_one (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩⟩
  have hconv3 : IsConvergentRankinSeries rankThreeRankinSeries :=
    ⟨isUnramifiedSatake_rankThreeSatakeFactor.1, isAdmissibleRayFamily_cubicRayFamily, rfl,
      ⟨by norm_num [rankThreeRankinSeries, rankThreeSatakeFactor],
        by norm_num [rankThreeRankinSeries]⟩,
      fun m ↦ ⟨div_nonneg (by positivity) (by positivity),
        (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])⟩⟩
  refine ⟨⟨hconv2, by norm_num [rankTwoRankinSeries], fun ψ ↦ ?_⟩,
    ⟨hconv3, by norm_num [rankThreeRankinSeries], fun ψ ↦ ?_⟩,
    by norm_num [rankTwoRankinSeries], by norm_num [rankThreeRankinSeries], fun heq ↦ ?_⟩
  · have hre_le : |(ψ (1 : ZMod 5)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq
      (norm_evalRayChar_eq_one ψ (Multiplicative.ofAdd (1 : ZMod 5)))
    have hlog11 : 0 < Real.log 11 := Real.log_pos (by norm_num)
    simp only [Set.mem_Icc, rankinConductorUpperLog, rankinConductorShift, rankTwoRankinSeries,
      quadraticRayFamily, Module.finrank_self, Nat.cast_one, mul_one]
    refine ⟨by nlinarith [abs_le.mp hre_le], ?_⟩
    norm_num
    nlinarith [abs_le.mp hre_le]
  · have hre_le : |(ψ (1 : ZMod 7)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq
      (norm_evalRayChar_eq_one ψ (Multiplicative.ofAdd (1 : ZMod 7)))
    have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
    simp only [Set.mem_Icc, rankinConductorUpperLog, rankinConductorShift, rankThreeRankinSeries,
      cubicRayFamily, Module.finrank_self, Nat.cast_one, mul_one]
    refine ⟨by nlinarith [abs_le.mp hre_le], ?_⟩
    norm_num
    nlinarith [abs_le.mp hre_le]
  · have hlog13 : (Real.log 13 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h0 : rankThreeRankinSeries.twistedLogCond 0 = 6 := by
      change 6 + 2 * (1 - ((0 : AddChar (ZMod 7) ℂ) (1 : ZMod 7)).re) * Real.log 13 = 6
      simp
    rw [h0] at heq
    change 6 = 6 + 2 * (1 - (AddChar.zmodAddEquiv (4 : ZMod 7) (1 : ZMod 7)).re) *
      Real.log 13 at heq
    have hmul : (2 * (1 - (AddChar.zmodAddEquiv (4 : ZMod 7) (1 : ZMod 7)).re)) *
        Real.log 13 = 0 := by linarith
    exact zmodAddEquiv_re_ne_one (by decide : (4 : ZMod 7) ≠ 0)
      (by linarith [(mul_eq_zero.mp hmul).resolve_right hlog13])

/-- Direct convergence-admissibility realization for `rankTwoRankinSeries`. -/
theorem isConvergentRankinSeries_rankTwoRankinSeries :
    IsConvergentRankinSeries rankTwoRankinSeries :=
  isConductorBounded_ground_rankinSeries.1.1

/-- Concrete summability above `abscissa`, strict Bushnell-Henniart conductor growth, and positive
conductor shift on `rankThreeRankinSeries` and `cubicRayFamily`. -/
theorem rankThreeRankinSeries_summable_and_upperLog :
    2 * rankThreeRankinSeries.localFactor.theta < rankThreeRankinSeries.abscissa ∧
      rankThreeRankinSeries.baseLogConductor <
        rankinConductorUpperLog ℚ rankThreeRankinSeries ∧
      0 < rankinConductorShift ℚ cubicRayFamily.rank cubicRayFamily.modulusNorm ∧
      Summable (twistedSeriesTerm rankThreeRankinSeries cubicRayFamily.poleChar 2) := by
  have hcond3 := isConductorBounded_ground_rankinSeries.2.1
  refine ⟨by norm_num [rankThreeRankinSeries, rankThreeSatakeFactor],
    (twistedLogCond_le_upperLog ℚ hcond3 0).1,
    (rankinConductorShift_pos ℚ (by decide) (by decide)).2,
    summable_twistedSeriesTerm hcond3.1 cubicRayFamily.poleChar 2
      (by norm_num [rankThreeRankinSeries])⟩

/-- Unconditional realization of the Landau majorant hypothesis and phase-aligned tower bound at
$\sigma = 2$ over $F = \mathbb{Q}$ for `rankTwoRankinSeries`, together with nonconstancy of
`twistedLogCond`. -/
theorem rankTwoRankinSeries_landau_bound_at_two :
    rankTwoRankinSeries.twistedLogCond 0 ≠
        rankTwoRankinSeries.twistedLogCond quadraticRayFamily.poleChar ∧
      ∃ m₀ : ℕ, 5 ∣ m₀ ∧ 1 ≤ m₀ ∧ m₀ ≤ 180 ∧
        (1 / 4 : ℝ) * Real.log 16 * (16 : ℝ) ^ ((m₀ : ℝ) * (-3 / 2 : ℝ)) ≤
          landauAveragedBound ℚ rankTwoRankinSeries 2 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have h0 : rankTwoRankinSeries.twistedLogCond 0 = 3 := by
      change 3 + (1 - ((0 : AddChar (ZMod 5) ℂ) (1 : ZMod 5)).re) * Real.log 11 = 3
      simp
    rw [h0] at heq
    change 3 = 3 + (1 - (AddChar.zmodAddEquiv (1 : ZMod 5) (1 : ZMod 5)).re) * Real.log 11 at heq
    have hmul : (1 - (AddChar.zmodAddEquiv (1 : ZMod 5) (1 : ZMod 5)).re) * Real.log 11 = 0 := by
      linarith
    exact zmodAddEquiv_re_ne_one (by decide : (1 : ZMod 5) ≠ 0)
      (by linarith [(mul_eq_zero.mp hmul).resolve_right (Real.log_pos (by norm_num)).ne'])
  · have hcond := isConductorBounded_ground_rankinSeries.1
    have hmaj : ∀ ψ : AddChar (Additive (Multiplicative (ZMod 5))) ℂ,
        (twistedLogDerivSeries rankTwoRankinSeries ψ (2 : ℂ)).re ≤
          twistLandauMajorant rankTwoRankinSeries ψ 2 := fun ψ ↦ by
      have hsum := summable_twistedSeriesTerm hcond.1 ψ (2 : ℂ) (by norm_num [rankTwoRankinSeries])
      have hterm_le : ∀ m : ℕ, ‖twistedSeriesTerm rankTwoRankinSeries ψ (2 : ℂ) m‖ ≤
          (Real.log 16 * 4 + 1) * (1 / 64 : ℝ) ^ m := fun m ↦ by
        have h := norm_twistedSeriesTerm_le hcond.1 ψ (2 : ℂ) m
        have hr_val : ((rankTwoRankinSeries.localFactor.normNat : ℝ) ^
            (2 * rankTwoRankinSeries.localFactor.theta - (2 : ℂ).re)) = 1 / 64 := by
          change (16 : ℝ) ^ (2 * (1 / 4 : ℝ) - (2 : ℂ).re) = 1 / 64
          rw [Complex.re_ofNat, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rwa [hr_val, show Real.log (rankTwoRankinSeries.localFactor.normNat : ℝ) *
          ((2 : ℕ) : ℝ) ^ 2 + 1 = Real.log 16 * 4 + 1 by
            change Real.log 16 * ((2 : ℕ) : ℝ) ^ 2 + 1 = _
            norm_num] at h
      have hfull : HasSum (fun m : ℕ ↦
          if m = 0 then (0 : ℝ) else (Real.log 16 * 4 + 1) * (1 / 64 : ℝ) ^ m)
          ((Real.log 16 * 4 + 1) * (1 - (1 / 64 : ℝ))⁻¹ - (Real.log 16 * 4 + 1)) := by
        have hshift := (hasSum_nat_add_iff' 1).mpr ((hasSum_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 64 : ℝ) < 1)).mul_left (Real.log 16 * 4 + 1))
        simp only [Finset.sum_range_one, pow_zero, mul_one] at hshift
        exact (hasSum_nat_add_iff' 1).mp (by simpa using hshift)
      have htsum_norm : ‖twistedLogDerivSeries rankTwoRankinSeries ψ (2 : ℂ)‖ ≤
          (Real.log 16 * 4 + 1) * (1 / 63 : ℝ) := by
        refine ((norm_tsum_le_tsum_norm hsum.norm).trans
          (Summable.tsum_le_tsum (fun m ↦ ?_) hsum.norm hfull.summable)).trans_eq ?_
        · by_cases hm : m = 0
          · simp [hm]
          · simpa [hm] using hterm_le m
        · rw [hfull.tsum_eq]
          ring
      have hpole_nn : 0 ≤ poleResidueTerm rankTwoRankinSeries.rayFamily ψ 2 := by
        classical
        simp only [poleResidueTerm]
        split_ifs
        · norm_num
        · exact le_rfl
      have hre_le : |(ψ (1 : ZMod 5)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq
        (norm_evalRayChar_eq_one ψ (Multiplicative.ofAdd (1 : ZMod 5)))
      have hcond_ge_3 : 3 ≤ rankTwoRankinSeries.twistedLogCond ψ := by
        simp only [rankTwoRankinSeries]
        nlinarith [abs_le.mp hre_le, Real.log_pos (by norm_num : (1 : ℝ) < 11)]
      rw [twistLandauMajorant]
      linarith [(le_abs_self _).trans
        (Complex.abs_re_le_norm (twistedLogDerivSeries rankTwoRankinSeries ψ (2 : ℂ))),
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    obtain ⟨m₀, hdvd, hm1, hmhi, hbound⟩ :=
      exists_phase_aligned_tower_le_landauAveragedBound ℚ hcond 2 (by norm_num) hmaj
    change orderOf quadraticRayFamily.frobElem ∣ m₀ at hdvd
    change m₀ ≤ 6 ^ 2 * orderOf quadraticRayFamily.frobElem at hmhi
    rw [quadraticRayFamily_indicator_and_order.2] at hdvd hmhi
    rw [show 2 * rankTwoRankinSeries.localFactor.theta - 2 = (-3 / 2 : ℝ) by
      norm_num [rankTwoRankinSeries, rankTwoSatakeFactor]] at hbound
    exact ⟨m₀, hdvd, hm1, by omega, hbound⟩

end LandauAveraging

end NumberTheory.Automorphic.TwistedRankinShift
