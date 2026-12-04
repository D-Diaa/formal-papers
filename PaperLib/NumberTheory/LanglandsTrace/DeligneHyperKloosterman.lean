module

public import PaperLib.NumberTheory.LanglandsTrace.KloostermanZeta.DirichletSeries
public import PaperLib.NumberTheory.LanglandsTrace.KloostermanZeta.IncompleteSum
public import PaperLib.NumberTheory.LanglandsTrace.KloostermanZeta.Sharpness
public import Mathlib.RingTheory.Trace.Defs

import PaperLib.NumberTheory.Kloosterman.WeilBound.CarlitzChar
import PaperLib.NumberTheory.Kloosterman.WeilBound.ExtensionIdentity
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DeligneProof
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Deligne's Hyper-Kloosterman Bound, Base Cases, and Standard Applications

Pure-formalization under standard Lean axioms and proof of Deligne's bound
$\|\mathrm{Kl}_n(\psi; a)\| \le n |E|^{(n - 1)/2}$ for $n$-dimensional hyper-Kloosterman sums
over finite fields (via $p$-adic Dwork cohomology, Borel–Dwork rationality, and tensor-product
differential purity), together with weighted-sum and Chinese-remainder infrastructure,
unconditional base cases ($n = 1$, Ramanujan additive sums, $n = 2$ via Weil's bound, `ZMod 5`
witnesses, and the unconditional Pólya–Vinogradov incomplete inverse bound), hypothesis-sharpness
counterexamples, and standard consequences.

## Main declarations

- Under standard Lean axioms, weighted sums and CRT factorization:
  `AddChar.weightedHyperKloostermanSum`, `AddChar.weightedHyperKloostermanSum_def`,
  `AddChar.weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift`,
  `AddChar.weightedHyperKloostermanSum_zero`, `AddChar.weightedHyperKloostermanSum_one`,
  `AddChar.weightedHyperKloostermanSum_one_left`, `AddChar.weightedHyperKloostermanSum_zero_right`,
  `AddChar.weightedHyperKloostermanSum_two_eq_kloostermanSum`,
  `AddChar.weightedHyperKloostermanSum_ringEquiv`, `RingHom.map_weightedHyperKloostermanSum`,
  `AddChar.star_weightedHyperKloostermanSum`, `AddChar.hyperKloostermanSum_mulShift_unit`,
  `AddChar.weightedHyperKloostermanSum_eq_hyperKloostermanSum_of_isUnit`,
  `AddChar.hyperKloostermanSum_zmod_mul_of_coprime`.
- Base-case (under standard Lean axioms) witnesses and incomplete inverse bound:
  `AddChar.norm_hyperKloostermanSum_one_eq_one`, `AddChar.norm_hyperKloostermanSum_one_le`,
  `AddChar.satisfiesDeligneHyperKloostermanBound_one`, `AddChar.sum_units_eq_neg_one_of_ne_one`,
  `AddChar.norm_sum_units_eq_one_of_ne_one`, `AddChar.norm_hyperKloostermanSum_two_le`,
  `AddChar.satisfiesDeligneHyperKloostermanBound_two`,
  `AddChar.satisfiesDeligneHyperKloostermanBound_zmod_five_one`,
  `AddChar.satisfiesDeligneHyperKloostermanBound_zmod_five_two`,
  `AddChar.compAddMonoidHom_trace_ne_one`, `ZMod.norm_incompleteInverseSum_le_deligne`.
- Under standard Lean axioms, hypothesis-sharpness counterexamples:
  `AddChar.not_deligne_hyperKloosterman_bound_zero_dim`,
  `AddChar.not_deligne_hyperKloosterman_bound_trivial_char_two`,
  `AddChar.not_deligne_hyperKloosterman_bound_trivial_char_three`,
  `AddChar.not_deligne_bound_degenerate_kloosterman_zero`,
  `AddChar.not_deligne_bound_degenerate_weighted_zero`,
  `AddChar.not_satisfiesDeligneHyperKloostermanBound_one_zmod_seven`.
- Main theorem: `AddChar.deligne_hyperKloosterman_bound`.
- Standard consequences:
  `AddChar.satisfiesDeligneHyperKloostermanBound_of_ne_one`,
  `AddChar.maxHyperKloostermanNorm_le_deligne`,
  `AddChar.maxHyperKloostermanNorm_two_sided_deligne`,
  `AddChar.norm_weightedHyperKloostermanSum_le_deligne`,
  `AddChar.norm_hyperKloostermanSum_zmod_prime_le_deligne`,
  `AddChar.norm_hyperKloostermanSum_comp_trace_le_deligne`,
  `AddChar.norm_hyperKloostermanSum_comp_trace_le_finrank_rpow`,
  `AddChar.norm_hyperKloostermanSum_zmod_squarefree_le_deligne`.

## References

- P. Deligne, *Cohomologie étale (SGA 4½)*, Sommes trigonométriques, Lecture Notes in Math. 569,
  Springer, 1977, Théorème 7.1.3 & Corollaire 7.1.4, pp. 168–232.
- N. M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups*, Ann. of Math. Stud. 116,
  Princeton Univ. Press, 1988.
-/

public section

open Finset

namespace AddChar

/-! ### 1. Weighted hyper-Kloosterman sums, canonical API, and CRT factorization (in Lean with
standard axioms) -/

section WeightedHyperKloosterman

variable {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]

/-- Weighted $n$-dimensional hyper-Kloosterman sum
$\mathrm{Kl}_n^{\mathrm{wt}}(\psi; a) =
\sum_{u \in (R^\times)^n,\, u_1 \cdots u_n = 1} \psi(a (u_1 + \dots + u_n))$
over a commutative ring $R$ with finite unit group. -/
noncomputable def weightedHyperKloostermanSum (ψ : AddChar R S) (n : ℕ) (a : R) : S := by
  classical exact ∑ u ∈ Units.hyperbolaFinset (R := R) n 1, ψ (a * ∑ i, (u i : R))

/-- Defining sum expansion of `AddChar.weightedHyperKloostermanSum` over
`Units.hyperbolaFinset (R := R) n 1`. -/
theorem weightedHyperKloostermanSum_def [DecidableEq Rˣ] (ψ : AddChar R S) (n : ℕ) (a : R) :
    weightedHyperKloostermanSum ψ n a =
      ∑ u ∈ Units.hyperbolaFinset (R := R) n 1, ψ (a * ∑ i, (u i : R)) := by
  refine sum_congr (by ext u; simp only [Units.mem_hyperbolaFinset]) fun _ _ ↦ rfl

/-- Identification of `AddChar.weightedHyperKloostermanSum` as the hyper-Kloosterman sum at $c = 1$
for the multiplicatively shifted character `ψ.mulShift a`. -/
theorem weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift (ψ : AddChar R S) (n : ℕ)
    (a : R) :
    weightedHyperKloostermanSum ψ n a = hyperKloostermanSum (ψ.mulShift a) n 1 := by
  classical rw [weightedHyperKloostermanSum_def, hyperKloostermanSum_def]; rfl

/-- Zero-dimensional evaluation $\mathrm{Kl}_0^{\mathrm{wt}}(\psi; a) = 1$. -/
@[simp, grind =]
theorem weightedHyperKloostermanSum_zero (ψ : AddChar R S) (a : R) :
    weightedHyperKloostermanSum ψ 0 a = 1 := by
  classical
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift, hyperKloostermanSum_zero,
    ite_eq_left rfl]

/-- One-dimensional evaluation $\mathrm{Kl}_1^{\mathrm{wt}}(\psi; a) = \psi(a)$. -/
@[simp, grind =]
theorem weightedHyperKloostermanSum_one (ψ : AddChar R S) (a : R) :
    weightedHyperKloostermanSum ψ 1 a = ψ a := by
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift, hyperKloostermanSum_one,
    mulShift_apply, Units.val_one, mul_one]

/-- Trivial-character evaluation $\mathrm{Kl}_n^{\mathrm{wt}}(1; a) = |R^\times|^{n - 1}$ for
$n \ge 1$. -/
@[simp, grind =]
theorem weightedHyperKloostermanSum_one_left {n : ℕ} (hn : 1 ≤ n) (a : R) :
    weightedHyperKloostermanSum (1 : AddChar R S) n a = (Fintype.card Rˣ : S) ^ (n - 1) := by
  have hone : (1 : AddChar R S).mulShift a = 1 := by ext x; simp
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift, hone,
    hyperKloostermanSum_one_left hn]

/-- Degenerate zero-parameter evaluation $\mathrm{Kl}_n^{\mathrm{wt}}(\psi; 0) = |R^\times|^{n - 1}$
for $n \ge 1$. -/
@[simp, grind =]
theorem weightedHyperKloostermanSum_zero_right (ψ : AddChar R S) {n : ℕ} (hn : 1 ≤ n) :
    weightedHyperKloostermanSum ψ n 0 = (Fintype.card Rˣ : S) ^ (n - 1) := by
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift, mulShift_zero,
    hyperKloostermanSum_one_left hn]

/-- Two-dimensional specialization $\mathrm{Kl}_2^{\mathrm{wt}}(\psi; a) = K(\psi; a, a)$
identifying the $2$-dimensional weighted hyper-Kloosterman sum with the symmetric untwisted
Kloosterman sum `AddChar.kloostermanSum`. -/
theorem weightedHyperKloostermanSum_two_eq_kloostermanSum (ψ : AddChar R S) (a : R) :
    weightedHyperKloostermanSum ψ 2 a = kloostermanSum ψ a a := by
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift, hyperKloostermanSum_two,
    kloostermanSum_def, kloostermanSum_def]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mulShift_apply, Units.val_one, one_mul, one_mul, mul_add]

/-- Ring-isomorphism invariance of `AddChar.weightedHyperKloostermanSum` along
$e : R_1 \simeq+* R_2$. -/
theorem weightedHyperKloostermanSum_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Fintype R₁ˣ] [Fintype R₂ˣ] (e : R₁ ≃+* R₂) (ψ : AddChar R₂ S) (n : ℕ) (a : R₁) :
    weightedHyperKloostermanSum (ψ.compAddMonoidHom e.toAddMonoidHom) n a =
      weightedHyperKloostermanSum ψ n (e a) := by
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift,
    weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift]
  have hshift :
      (ψ.compAddMonoidHom e.toAddMonoidHom).mulShift a =
        (ψ.mulShift (e a)).compAddMonoidHom e.toAddMonoidHom := by
    ext x
    simp only [mulShift_apply, compAddMonoidHom_apply]
    change ψ (e (a * x)) = ψ (e a * e x)
    rw [map_mul]
  rw [hshift, hyperKloostermanSum_ringEquiv e (ψ.mulShift (e a)) n 1, map_one]

/-- Mapping `AddChar.weightedHyperKloostermanSum` along a ring homomorphism $f : S_1 \to+* S_2$
of the target coefficients. -/
theorem _root_.RingHom.map_weightedHyperKloostermanSum {S₁ S₂ : Type*} [CommSemiring S₁]
    [CommSemiring S₂] (f : S₁ →+* S₂) (ψ : AddChar R S₁) (n : ℕ) (a : R) :
    f (weightedHyperKloostermanSum ψ n a) =
      weightedHyperKloostermanSum (f.toMonoidHom.compAddChar ψ) n a := by
  classical simp [weightedHyperKloostermanSum_def, map_sum]

/-- Complex conjugation of `AddChar.weightedHyperKloostermanSum` over a finite commutative ring:
$\overline{\mathrm{Kl}_n^{\mathrm{wt}}(\psi; a)} = \mathrm{Kl}_n^{\mathrm{wt}}(\psi^{-1}; a)$. -/
theorem star_weightedHyperKloostermanSum [Finite R] (ψ : AddChar R ℂ) (n : ℕ) (a : R) :
    star (weightedHyperKloostermanSum ψ n a) = weightedHyperKloostermanSum ψ⁻¹ n a := by
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift,
    weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift, star_hyperKloostermanSum]
  have hinv : (ψ.mulShift a)⁻¹ = ψ⁻¹.mulShift a := by
    ext x; simp [inv_apply, mulShift_apply]
  rw [hinv]

/-- **Multiplicative-shift unit scaling**: for any unit $v \in R^\times$, $n \in \mathbb{N}$, and
$c \in R^\times$, $\mathrm{Kl}_n(\psi(v \cdot -); c) = \mathrm{Kl}_n(\psi; v^n c)$. -/
theorem hyperKloostermanSum_mulShift_unit (ψ : AddChar R S) (v : Rˣ) (n : ℕ) (c : Rˣ) :
    hyperKloostermanSum (ψ.mulShift (v : R)) n c = hyperKloostermanSum ψ n (v ^ n * c) := by
  classical
  rw [hyperKloostermanSum_def, hyperKloostermanSum_def]
  refine sum_bij (fun u _ i ↦ v * u i) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun w hw ↦ ?_) (fun u _ ↦ ?_)
  · rw [Units.mem_hyperbolaFinset] at hu ⊢
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hu]
  · exact funext fun i ↦ mul_left_cancel (congrFun h i)
  · rw [Units.mem_hyperbolaFinset] at hw
    refine ⟨fun i ↦ v⁻¹ * w i, ?_, funext fun i ↦ mul_inv_cancel_left v (w i)⟩
    rw [Units.mem_hyperbolaFinset, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      hw, inv_pow, inv_mul_cancel_left]
  · rw [mulShift_apply, mul_sum]
    exact congrArg ψ (sum_congr rfl fun i _ ↦ (Units.val_mul v (u i)).symm)

/-- **Unit-parameter identification**: whenever $a \in R$ is a unit,
$\mathrm{Kl}_n^{\mathrm{wt}}(\psi; a) = \mathrm{Kl}_n(\psi; u^n)$ where $u = ha.\mathrm{unit}$. -/
theorem weightedHyperKloostermanSum_eq_hyperKloostermanSum_of_isUnit (ψ : AddChar R S) (n : ℕ)
    {a : R} (ha : IsUnit a) :
    weightedHyperKloostermanSum ψ n a = hyperKloostermanSum ψ n (ha.unit ^ n) := by
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_mulShift]
  conv_lhs => rw [← ha.unit_spec]
  rw [hyperKloostermanSum_mulShift_unit, mul_one]

end WeightedHyperKloosterman

section CRTFactorization

/-- **Chinese-remainder twisted multiplicativity of `AddChar.hyperKloostermanSum`**: for coprime
moduli $q_1, q_2 \ge 1$ with modular inverses $\bar{q}_2 \in (\mathrm{ZMod}\,q_1)^\times$ and
$\bar{q}_1 \in (\mathrm{ZMod}\,q_2)^\times$ satisfying $q_2 \bar{q}_2 = 1$ in $\mathrm{ZMod}\,q_1$
and $q_1 \bar{q}_1 = 1$ in $\mathrm{ZMod}\,q_2$,
$\mathrm{Kl}_n(\psi_{q_1 q_2}; c) = \mathrm{Kl}_n(\psi_{q_1}; \bar{q}_2^n c_1)\,
\mathrm{Kl}_n(\psi_{q_2}; \bar{q}_1^n c_2)$. -/
theorem hyperKloostermanSum_zmod_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂) {qbar₂ : (ZMod q₁)ˣ} {qbar₁ : (ZMod q₂)ˣ}
    (h₁ : (q₂ : ZMod q₁) * (qbar₂ : ZMod q₁) = 1)
    (h₂ : (q₁ : ZMod q₂) * (qbar₁ : ZMod q₂) = 1)
    (n : ℕ) (c : (ZMod (q₁ * q₂))ˣ) :
    hyperKloostermanSum (ZMod.stdAddChar (N := q₁ * q₂)) n c =
      hyperKloostermanSum (ZMod.stdAddChar (N := q₁)) n
        (qbar₂ ^ n * Units.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)).toMonoidHom c) *
      hyperKloostermanSum (ZMod.stdAddChar (N := q₂)) n
        (qbar₁ ^ n * Units.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)).toMonoidHom c) := by
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let ψ₁ : AddChar (ZMod q₁) ℂ := (ZMod.stdAddChar (N := q₁)).mulShift (qbar₂ : ZMod q₁)
  let ψ₂ : AddChar (ZMod q₂) ℂ := (ZMod.stdAddChar (N := q₂)).mulShift (qbar₁ : ZMod q₂)
  let ψprod : AddChar (ZMod q₁ × ZMod q₂) ℂ :=
    ψ₁.compAddMonoidHom (AddMonoidHom.fst _ _) * ψ₂.compAddMonoidHom (AddMonoidHom.snd _ _)
  let z₂ : ℤ := ((qbar₂ : ZMod q₁).val : ℤ)
  let z₁ : ℤ := ((qbar₁ : ZMod q₂).val : ℤ)
  have hz₂_cast : (z₂ : ZMod q₁) = (qbar₂ : ZMod q₁) := by
    dsimp only [z₂]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hz₁_cast : (z₁ : ZMod q₂) = (qbar₁ : ZMod q₂) := by
    dsimp only [z₁]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmod₁ : (q₂ : ℤ) * z₂ ≡ 1 [ZMOD (q₁ : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, hz₂_cast, Int.cast_one]
    exact h₁
  have hmod₂ : (q₁ : ℤ) * z₁ ≡ 1 [ZMOD (q₂ : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, hz₁_cast, Int.cast_one]
    exact h₂
  have he₁ (x : ZMod (q₁ * q₂)) :
      (e x).1 = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x := by
    simp [e, ZMod.chineseRemainder]
  have he₂ (x : ZMod (q₁ * q₂)) :
      (e x).2 = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x := by
    simp [e, ZMod.chineseRemainder]
  have hchar : ZMod.stdAddChar (N := q₁ * q₂) = ψprod.compAddMonoidHom e.toAddMonoidHom := by
    ext x
    have hsplit := ZMod.stdExpChar_crt_split hcop hmod₁ hmod₂ 1 x
    simp only [Int.cast_one, one_mul, ZMod.stdExpChar_eq_stdAddChar] at hsplit
    rw [hsplit, hz₂_cast, hz₁_cast]
    simp only [ψprod, ψ₁, ψ₂, compAddMonoidHom_apply, FunLike.coe_mul, Pi.mul_apply,
      AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, mulShift_apply]
    change ZMod.stdAddChar _ * ZMod.stdAddChar _ =
      ZMod.stdAddChar ((qbar₂ : ZMod q₁) * (e x).1) *
        ZMod.stdAddChar ((qbar₁ : ZMod q₂) * (e x).2)
    rw [he₁ x, he₂ x]
  rw [hchar, hyperKloostermanSum_ringEquiv e ψprod n c,
    hyperKloostermanSum_prod ψ₁ ψ₂ n (Units.mapEquiv e.toMulEquiv c)]
  dsimp only [ψ₁, ψ₂]
  rw [hyperKloostermanSum_mulShift_unit, hyperKloostermanSum_mulShift_unit]
  have hc₁ :
      (MulEquiv.prodUnits (Units.mapEquiv e.toMulEquiv c)).1 =
        Units.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)).toMonoidHom c :=
    Units.ext (he₁ (c : ZMod (q₁ * q₂)))
  have hc₂ :
      (MulEquiv.prodUnits (Units.mapEquiv e.toMulEquiv c)).2 =
        Units.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)).toMonoidHom c :=
    Units.ext (he₂ (c : ZMod (q₁ * q₂)))
  rw [hc₁, hc₂]

end CRTFactorization

/-! ### 2. Unconditional (under standard Lean axioms) base-case witnesses ($n = 1$, Ramanujan, $n =
2$, inverse sums) -/

section BaseCases

/-- Unit modulus $\|\mathrm{Kl}_1(\psi; a)\| = 1$ for every complex additive character over a
finite commutative ring. -/
theorem norm_hyperKloostermanSum_one_eq_one {R : Type*} [CommRing R] [Finite R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (a : Rˣ) :
    ‖hyperKloostermanSum ψ 1 a‖ = 1 := by
  rw [hyperKloostermanSum_one, ψ.norm_apply]

/-- **Base case $n = 1$ (under standard Lean axioms)**: $\|\mathrm{Kl}_1(\psi; a)\| \le 1 \cdot
|E|^{(1 - 1)/2}$ for
every complex additive character $\psi$ on a finite field $E$ and $a \in E^\times$. -/
theorem norm_hyperKloostermanSum_one_le {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    (ψ : AddChar E ℂ) (a : Eˣ) :
    ‖hyperKloostermanSum ψ 1 a‖ ≤ (1 : ℝ) * (Fintype.card E : ℝ) ^ (((1 : ℝ) - 1) / 2) := by
  rw [norm_hyperKloostermanSum_one_eq_one, sub_self, zero_div, Real.rpow_zero, mul_one]

/-- Every finite field $E$ and complex additive character $\psi$ satisfies Deligne's bound in
dimension $n = 1$ (under standard Lean axioms). -/
theorem satisfiesDeligneHyperKloostermanBound_one {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    (ψ : AddChar E ℂ) :
    SatisfiesDeligneHyperKloostermanBound E 1 ψ := by
  rw [satisfiesDeligneHyperKloostermanBound_iff]
  intro a
  simp

/-- **Ramanujan additive-character base case (under standard Lean axioms)**: for any nontrivial
additive character
$\psi \ne 1$ on a finite field $E$ valued in an integral domain $S$,
$\sum_{u \in E^\times} \psi(u) = -1$. -/
theorem sum_units_eq_neg_one_of_ne_one {E S : Type*} [Field E] [Finite E] [Fintype Eˣ]
    [CommRing S] [IsDomain S] {ψ : AddChar E S} (hψ : ψ ≠ 1) :
    ∑ u : Eˣ, ψ (u : E) = -1 := by
  have h := kloostermanSum_zero_right hψ (one_ne_zero : (1 : E) ≠ 0)
  simpa [kloostermanSum_def] using h

/-- **Norm of the Ramanujan additive character sum (under standard Lean axioms)**: for any
nontrivial complex
additive character $\psi \ne 1$ on a finite field $E$, $\|\sum_{u \in E^\times} \psi(u)\| = 1$. -/
theorem norm_sum_units_eq_one_of_ne_one {E : Type*} [Field E] [Finite E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) :
    ‖∑ u : Eˣ, ψ (u : E)‖ = 1 := by
  rw [sum_units_eq_neg_one_of_ne_one hψ, norm_neg, norm_one]

/-- **Base case $n = 2$ via Weil's bound (under standard Lean axioms)**: for any nontrivial
complex additive
character $\psi \ne 1$ on a finite field $E$ and $a \in E^\times$,
$\|\mathrm{Kl}_2(\psi; a)\| \le 2 |E|^{(2 - 1)/2}$. -/
theorem norm_hyperKloostermanSum_two_le {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (a : Eˣ) :
    ‖hyperKloostermanSum ψ 2 a‖ ≤ (2 : ℝ) * (Fintype.card E : ℝ) ^ (((2 : ℝ) - 1) / 2) := by
  rw [hyperKloostermanSum_two, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact norm_kloostermanSum_le_two_mul_sqrt_card hψ (Or.inl one_ne_zero)

/-- Every finite field $E$ and nontrivial complex additive character $\psi \ne 1$ satisfies
Deligne's bound in dimension $n = 2$ unconditionally under standard Lean axioms (via Weil's
bound). -/
theorem satisfiesDeligneHyperKloostermanBound_two {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) :
    SatisfiesDeligneHyperKloostermanBound E 2 ψ := by
  rw [satisfiesDeligneHyperKloostermanBound_iff]
  intro a
  simpa using norm_hyperKloostermanSum_two_le hψ a

/-- Concrete `[Nontrivial]` witness on `ZMod 5` in dimension $n = 1$ (under standard Lean axioms).
-/
theorem satisfiesDeligneHyperKloostermanBound_zmod_five_one :
    ∃ _ : Fact (Nat.Prime 5),
      Nontrivial (ZMod 5) ∧
        SatisfiesDeligneHyperKloostermanBound (ZMod 5) 1 ZMod.stdAddChar := by
  let hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨hp, inferInstance, satisfiesDeligneHyperKloostermanBound_one (ZMod.stdAddChar (N := 5))⟩

/-- Concrete `[Nontrivial]` witness on `ZMod 5` in dimension $n = 2$ (under standard Lean axioms).
-/
theorem satisfiesDeligneHyperKloostermanBound_zmod_five_two :
    ∃ _ : Fact (Nat.Prime 5),
      Nontrivial (ZMod 5) ∧
        SatisfiesDeligneHyperKloostermanBound (ZMod 5) 2 ZMod.stdAddChar := by
  let hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hψ : (ZMod.stdAddChar (N := 5) : AddChar (ZMod 5) ℂ) ≠ 1 :=
    IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar 5)
  exact ⟨hp, inferInstance, satisfiesDeligneHyperKloostermanBound_two hψ⟩

/-- Pulling back a nontrivial additive character $\psi : F \to S$ along the field trace
$\mathrm{Tr}_{E/F}$ of a finite extension of finite fields yields a nontrivial additive character
on $E$ (under standard Lean axioms). -/
theorem compAddMonoidHom_trace_ne_one {F E S : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [CommMonoid S] {ψ : AddChar F S} (hψ : ψ ≠ 1) :
    ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom ≠ 1 := by
  obtain ⟨y, hy⟩ := ne_one_iff.mp hψ
  obtain ⟨x, hx⟩ := Algebra.trace_surjective F E y
  exact ne_one_iff.mpr ⟨x, by simpa [hx] using hy⟩

/-- **Unconditional Pólya–Vinogradov incomplete modular inverse bound (in Lean with standard
axioms)**: for every prime
$p$, $a \in \mathbb{Z}$ with $p \nmid a$, $M \in \mathbb{Z}$, and $H \in \mathbb{N}$,
$\|S_{\mathrm{inv}}(p; a, M, H)\| \le H / p + 2\sqrt{p}(1 + \log p)$. -/
theorem _root_.ZMod.norm_incompleteInverseSum_le_deligne (p : ℕ) [Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (M : ℤ) (H : ℕ) :
    ‖ZMod.incompleteInverseSum p a M H‖ ≤
      (H : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) :=
  ZMod.norm_incompleteInverseSum_le_of_satisfiesDeligne p
    (satisfiesDeligneHyperKloostermanBound_two (IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar p)))
    ha M H

end BaseCases

/-! ### 3. Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness of `1 ≤ n` (under standard Lean axioms)**: on the finite field `ZMod 5` with
nontrivial standard
additive character $\psi_5$, at dimension $n = 0$ and $a = 1$,
$\|\mathrm{Kl}_0(\psi_5; 1)\| = 1 > 0 = 0 \cdot 5^{(0 - 1)/2}$. -/
theorem not_deligne_hyperKloosterman_bound_zero_dim :
    ¬ (‖hyperKloostermanSum (ZMod.stdAddChar (N := 5)) 0 (1 : (ZMod 5)ˣ)‖ ≤
      ((0 : ℕ) : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2)) := by
  rw [hyperKloostermanSum_zero, ite_eq_left rfl, norm_one, Nat.cast_zero, zero_mul]
  norm_num

/-- **Sharpness of `ψ ≠ 1` in dimension $n = 2$ (under standard Lean axioms)**: on the finite
field `ZMod 7` with the
trivial character $\psi = 1$ and $a = 1$, $\|\mathrm{Kl}_2(1; 1)\| = 6 > 2\sqrt{7}$. -/
theorem not_deligne_hyperKloosterman_bound_trivial_char_two :
    ¬ (‖hyperKloostermanSum (1 : AddChar (ZMod 7) ℂ) 2 (1 : (ZMod 7)ˣ)‖ ≤
      ((2 : ℕ) : ℝ) * (Fintype.card (ZMod 7) : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2)) := by
  rw [hyperKloostermanSum_one_left (by decide : 1 ≤ 2), show 2 - 1 = 1 from rfl, pow_one,
    show Fintype.card (ZMod 7)ˣ = 6 by decide, Complex.norm_natCast, ZMod.card 7,
    Nat.cast_ofNat, Nat.cast_ofNat, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  intro h
  have hsq : (6 : ℝ) ^ 2 ≤ (2 * Real.sqrt 7) ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Sharpness of `ψ ≠ 1` in dimension $n = 3$ (under standard Lean axioms)**: on the finite
field `ZMod 5` with the
trivial character $\psi = 1$ and $a = 1$, $\|\mathrm{Kl}_3(1; 1)\| = 16 > 15 = 3 \cdot 5^1$. -/
theorem not_deligne_hyperKloosterman_bound_trivial_char_three :
    ¬ (‖hyperKloostermanSum (1 : AddChar (ZMod 5) ℂ) 3 (1 : (ZMod 5)ˣ)‖ ≤
      ((3 : ℕ) : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) / 2)) := by
  rw [hyperKloostermanSum_one_left (by decide : 1 ≤ 3), show 3 - 1 = 2 from rfl,
    show Fintype.card (ZMod 5)ˣ = 4 by decide, norm_pow, Complex.norm_natCast, ZMod.card 5,
    Nat.cast_ofNat, Nat.cast_ofNat, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one]
  norm_num

/-- **Sharpness of nondegeneracy for `AddChar.kloostermanSum` (under standard Lean axioms)**: on
`ZMod 7` with
nontrivial standard additive character $\psi_7$, at $a = 0$ one has
$\|K(\psi_7; 0, 0)\| = 6 > 2\sqrt{7}$. -/
theorem not_deligne_bound_degenerate_kloosterman_zero :
    ¬ (‖kloostermanSum (ZMod.stdAddChar (N := 7)) (0 : ZMod 7) 0‖ ≤
      ((2 : ℕ) : ℝ) * (Fintype.card (ZMod 7) : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2)) := by
  have heq : kloostermanSum (ZMod.stdAddChar (N := 7)) (0 : ZMod 7) 0 =
      hyperKloostermanSum (1 : AddChar (ZMod 7) ℂ) 2 (1 : (ZMod 7)ˣ) := by
    rw [kloostermanSum_zero_zero, hyperKloostermanSum_one_left (by decide : 1 ≤ 2), pow_one]
  rw [heq]
  exact not_deligne_hyperKloosterman_bound_trivial_char_two

/-- **Sharpness of `a ≠ 0` for `AddChar.weightedHyperKloostermanSum` (in Lean with standard
axioms)**: on `ZMod 5`
with nontrivial standard additive character $\psi_5$ in dimension $n = 3$, at $a = 0$ one has
$\|\mathrm{Kl}_3^{\mathrm{wt}}(\psi_5; 0)\| = 16 > 15 = 3 \cdot 5^1$. -/
theorem not_deligne_bound_degenerate_weighted_zero :
    ¬ (‖weightedHyperKloostermanSum (ZMod.stdAddChar (N := 5)) 3 (0 : ZMod 5)‖ ≤
      ((3 : ℕ) : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) / 2)) := by
  have heq : weightedHyperKloostermanSum (ZMod.stdAddChar (N := 5)) 3 (0 : ZMod 5) =
      hyperKloostermanSum (1 : AddChar (ZMod 5) ℂ) 3 (1 : (ZMod 5)ˣ) := by
    rw [weightedHyperKloostermanSum_zero_right _ (by decide : 1 ≤ 3),
      hyperKloostermanSum_one_left (by decide : 1 ≤ 3)]
  rw [heq]
  exact not_deligne_hyperKloosterman_bound_trivial_char_three

/-- Negative `[Nontrivial]` witness at positive dimension $n = 2$ (under standard Lean axioms): on
`ZMod 7`, the
trivial character $\psi = 1$ fails `AddChar.SatisfiesDeligneHyperKloostermanBound`. -/
theorem not_satisfiesDeligneHyperKloostermanBound_one_zmod_seven :
    ∃ _ : Fact (Nat.Prime 7),
      Nontrivial (ZMod 7) ∧
        ¬ SatisfiesDeligneHyperKloostermanBound (ZMod 7) 2 (1 : AddChar (ZMod 7) ℂ) := by
  let hp : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨hp, inferInstance, fun h ↦ ?_⟩
  exact not_deligne_hyperKloosterman_bound_trivial_char_two
    ((satisfiesDeligneHyperKloostermanBound_iff 2 _).mp h 1)

end SharpnessCounterexamples

/-! ### 4. Deligne's hyper-Kloosterman bound (Deligne, SGA 4½, 1977) -/

/-- **Deligne's bound for $n$-dimensional hyper-Kloosterman sums** (Deligne 1977, *Cohomologie
étale (SGA 4½)*, Sommes trigonométriques, LNM 569, Théorème 7.1.3 & Corollaire 7.1.4): for every
finite field $E$, nontrivial complex additive character $\psi \ne 1$, dimension $n \ge 1$, and
unit $a \in E^\times$,
$\|\mathrm{Kl}_n(\psi; a)\| \le n |E|^{(n - 1)/2}$. -/
theorem deligne_hyperKloosterman_bound
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) (a : Eˣ) :
    ‖hyperKloostermanSum ψ n a‖ ≤ (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) :=
  Dwork.deligne_hyperKloosterman_bound_proof hψ hn a

/-! ### 5. Standard consequences -/

section Corollaries

/-- Every finite field $E$, nontrivial complex additive character $\psi \ne 1$, and dimension
$n \ge 1$ satisfies `AddChar.SatisfiesDeligneHyperKloostermanBound`. -/
theorem satisfiesDeligneHyperKloostermanBound_of_ne_one
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    SatisfiesDeligneHyperKloostermanBound E n ψ := by
  rw [satisfiesDeligneHyperKloostermanBound_iff]
  exact deligne_hyperKloosterman_bound hψ hn

/-- Upper bound $M_n(E, \psi) \le n |E|^{(n - 1)/2}$ on the maximum hyper-Kloosterman norm
`AddChar.maxHyperKloostermanNorm` for every finite field $E$, nontrivial $\psi \ne 1$, and
$n \ge 1$. -/
theorem maxHyperKloostermanNorm_le_deligne
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    maxHyperKloostermanNorm E n ψ ≤
      (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) :=
  (maxHyperKloostermanNorm_le_iff_satisfiesDeligne n ψ).mpr
    (satisfiesDeligneHyperKloostermanBound_of_ne_one hψ hn)

/-- **Two-sided Plancherel–Deligne estimate**: for every finite field $E$ with $|E| \ge 3$,
nontrivial $\psi \ne 1$, and $n \ge 1$,
$\frac{\sqrt{3}}{2} |E|^{(n - 1)/2} < M_n(E, \psi) \le n |E|^{(n - 1)/2}$. -/
theorem maxHyperKloostermanNorm_two_sided_deligne
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    (hcard : 3 ≤ Fintype.card E) {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 3 / 2 * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) <
        maxHyperKloostermanNorm E n ψ ∧
      maxHyperKloostermanNorm E n ψ ≤
        (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) :=
  ⟨sqrt_three_div_two_mul_rpow_lt_maxHyperKloostermanNorm hcard hn hψ,
    maxHyperKloostermanNorm_le_deligne hψ hn⟩

/-- **Deligne's bound for weighted hyper-Kloosterman sums**: for every finite field $E$, nontrivial
$\psi \ne 1$, $n \ge 1$, and nonzero $a \in E$,
$\|\mathrm{Kl}_n^{\mathrm{wt}}(\psi; a)\| \le n |E|^{(n - 1)/2}$. -/
theorem norm_weightedHyperKloostermanSum_le_deligne
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) {a : E} (ha : a ≠ 0) :
    ‖weightedHyperKloostermanSum ψ n a‖ ≤
      (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  have hunit : IsUnit a := isUnit_iff_ne_zero.mpr ha
  rw [weightedHyperKloostermanSum_eq_hyperKloostermanSum_of_isUnit ψ n hunit]
  exact (satisfiesDeligneHyperKloostermanBound_iff n ψ).mp
    (satisfiesDeligneHyperKloostermanBound_of_ne_one hψ hn) (hunit.unit ^ n)

/-- **Prime-modulus Deligne bound**: for every prime $p$, $n \ge 1$, and
$a \in (\mathrm{ZMod}\,p)^\times$, $\|\mathrm{Kl}_n(\psi_p; a)\| \le n p^{(n - 1)/2}$. -/
theorem norm_hyperKloostermanSum_zmod_prime_le_deligne
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (a : (ZMod p)ˣ) :
    ‖hyperKloostermanSum (ZMod.stdAddChar (N := p)) n a‖ ≤
      (n : ℝ) * (p : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  have hψ : (ZMod.stdAddChar (N := p) : AddChar (ZMod p) ℂ) ≠ 1 :=
    IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar p)
  simpa [ZMod.card p] using deligne_hyperKloosterman_bound hψ hn a

/-- **Trace-lift Deligne bound over finite extensions**: for any finite extension $E / F$ of finite
fields, nontrivial $\psi : F \to \mathbb{C}^\times$, $n \ge 1$, and $a \in E^\times$,
$\|\mathrm{Kl}_n(\psi \circ \mathrm{Tr}_{E/F}; a)\| \le n |E|^{(n - 1)/2}$. -/
theorem norm_hyperKloostermanSum_comp_trace_le_deligne
    {F E : Type*} [Field F] [Finite F] [Field E] [Fintype E] [Fintype Eˣ] [Algebra F E]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) (a : Eˣ) :
    ‖hyperKloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom) n a‖ ≤
      (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) :=
  (satisfiesDeligneHyperKloostermanBound_iff n _).mp
    (satisfiesDeligneHyperKloostermanBound_of_ne_one (compAddMonoidHom_trace_ne_one hψ) hn) a

/-- **Degree-form trace-lift Deligne bound**: for any finite extension $E / F$ of finite fields,
nontrivial $\psi : F \to \mathbb{C}^\times$, $n \ge 1$, and $a \in E^\times$,
$\|\mathrm{Kl}_n(\psi \circ \mathrm{Tr}_{E/F}; a)\| \le n |F|^{[E:F](n - 1)/2}$. -/
theorem norm_hyperKloostermanSum_comp_trace_le_finrank_rpow
    {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Fintype Eˣ] [Algebra F E]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) (a : Eˣ) :
    ‖hyperKloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom) n a‖ ≤
      (n : ℝ) * (Fintype.card F : ℝ) ^ ((Module.finrank F E : ℝ) * (((n : ℝ) - 1) / 2)) := by
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank
  have hrpow :
      (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) =
        (Fintype.card F : ℝ) ^ ((Module.finrank F E : ℝ) * (((n : ℝ) - 1) / 2)) := by
    rw [hcard, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [← hrpow]
  exact norm_hyperKloostermanSum_comp_trace_le_deligne hψ hn a

/-- **Squarefree composite Deligne bound**: for any squarefree modulus $q \ge 1$, $n \ge 1$, and
$c \in (\mathrm{ZMod}\,q)^\times$,
$\|\mathrm{Kl}_n(\psi_q; c)\| \le n^{\omega(q)} q^{(n - 1)/2}$, where $\omega(q)$ is the number
of distinct prime divisors `q.primeFactors.card`. -/
theorem norm_hyperKloostermanSum_zmod_squarefree_le_deligne
    {q : ℕ} [NeZero q] (hq : Squarefree q) {n : ℕ} (hn : 1 ≤ n) (c : (ZMod q)ˣ) :
    ‖hyperKloostermanSum (ZMod.stdAddChar (N := q)) n c‖ ≤
      (n : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  suffices hmain :
      ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ x : (ZMod m)ˣ,
        ‖hyperKloostermanSum (ZMod.stdAddChar (N := m)) n x‖ ≤
          (n : ℝ) ^ m.primeFactors.card * (m : ℝ) ^ (((n : ℝ) - 1) / 2) from
    hmain q hq c
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hsf x
    by_cases hm1 : m = 1
    · subst hm1
      have hψ1 : @ZMod.stdAddChar 1 hm = 1 := by
        ext y
        rw [Subsingleton.elim y 0, map_zero_eq_one, one_apply]
      rw [hψ1, hyperKloostermanSum_one_left hn, Fintype.card_unique,
        Nat.cast_one, one_pow, norm_one, Nat.primeFactors_one, card_empty, pow_zero,
        Nat.cast_one, Real.one_rpow, mul_one]
    · obtain ⟨p, hp, d, rfl⟩ : ∃ p, p.Prime ∧ ∃ d, m = p * d :=
        ⟨m.minFac, Nat.minFac_prime hm1, Nat.minFac_dvd m⟩
      let hpFact : Fact p.Prime := ⟨hp⟩
      have hd_sf : Squarefree d := hsf.squarefree_of_dvd ⟨p, mul_comm p d⟩
      have hd_ne : NeZero d := ⟨hd_sf.ne_zero⟩
      have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ ↦
        hp.not_isUnit (hsf p ⟨k, by rw [hk, mul_assoc]⟩)
      have hd_lt : d < p * d := by nlinarith [Nat.pos_of_ne_zero hd_sf.ne_zero, hp.two_le]
      obtain ⟨u₂, hu₂⟩ := (ZMod.isUnit_iff_coprime d p).mpr hcop.symm
      obtain ⟨u₁, hu₁⟩ := (ZMod.isUnit_iff_coprime p d).mpr hcop
      have h₁ : (d : ZMod p) * ((u₂⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        rw [← hu₂, Units.mul_inv]
      have h₂ : (p : ZMod d) * ((u₁⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
        rw [← hu₁, Units.mul_inv]
      rw [hyperKloostermanSum_zmod_mul_of_coprime hcop h₁ h₂ n x, norm_mul]
      have hbp := norm_hyperKloostermanSum_zmod_prime_le_deligne p hn
        (u₂⁻¹ ^ n * Units.map (ZMod.castHom (dvd_mul_right p d) (ZMod p)).toMonoidHom x)
      have hbd := @ih d hd_lt hd_ne hd_sf
        (u₁⁻¹ ^ n * Units.map (ZMod.castHom (dvd_mul_left d p) (ZMod d)).toMonoidHom x)
      have hpf : (p * d).primeFactors.card = d.primeFactors.card + 1 := by
        rw [Nat.primeFactors_mul hp.ne_zero hd_sf.ne_zero, hp.primeFactors,
          card_union_of_disjoint]
        · rw [card_singleton, add_comm]
        · rw [disjoint_singleton_left, Nat.mem_primeFactors]
          intro hmem
          exact (hp.coprime_iff_not_dvd.mp hcop) hmem.2.1
      have hrhs :
          (n : ℝ) ^ (p * d).primeFactors.card * ((p * d : ℕ) : ℝ) ^ (((n : ℝ) - 1) / 2) =
            ((n : ℝ) * (p : ℝ) ^ (((n : ℝ) - 1) / 2)) *
              ((n : ℝ) ^ d.primeFactors.card * (d : ℝ) ^ (((n : ℝ) - 1) / 2)) := by
        rw [hpf, pow_succ', Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg d)]
        ring
      rw [hrhs]
      exact mul_le_mul hbp hbd (norm_nonneg _) (by positivity)

end Corollaries

end AddChar
