module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.ModularityLifting.IwasawaAlgebraBridges
public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Odd Dirichlet Characters, Minus Projectors, and Fitting-to-Characteristic Divisibility

This module establishes the single-character algebraic and arithmetic foundations for Mazur–Wiles
and Wiles main-conjecture arguments (Ribet 1976, Mazur–Wiles 1984, Wiles 1990):

1. **Odd Dirichlet characters and minus-idempotent projection**
   (`minusProjector`, `plusProjector`, `plusMinusEquiv`):
   Non-triviality (`odd_ne_one`), modulus lower bound $N \ge 3$ (`three_le_of_odd`), parity
   multiplication and inversion rules, character-sum vanishing (`sum_eq_zero_of_odd`), orthogonal
   idempotent decomposition $M \simeq \mathrm{im}(e^+) \times \mathrm{im}(e^-)$, preservation of
   odd $\chi$-isotypic projectors, and annihilation of even $\chi$-isotypic projectors.
2. **Fitting-to-characteristic divisibility, $\Lambda[1/\varpi]$ descent, and valuation bounds**:
   Bidirectional comparison between `TauCeti.fittingIdeal` and `TauCeti.Iwasawa.charIdeal` over
   Noetherian unique factorization domains (`span_le_charIdeal_and_dvd_of_span_le_fittingIdeal`,
   `charIdeal_le_span_iff_fittingIdeal_le_span`), identification of module and generator
   $(\mu, \lambda)$-invariants (`muInvariant_eq_seriesMu_of_charIdeal_eq_span`,
   `lambdaInvariant_eq_seriesLambda_of_charIdeal_eq_span`), Wiles's $\Lambda[1/\varpi] \to \Lambda$
   integral Fitting descent (`dvd_charGen_of_C_pow_mul_mem_fittingIdeal`), and finite-level
   coinvariant cardinality and $p$-adic valuation monotonicity
   (`finite_and_padicValNat_le_quotSMulTop_of_dvd`).
3. **Explicit odd quadratic characters modulo $3$ and $4$ and one-sided sharpness**:
   Primitive odd quadratic Dirichlet characters `quadCharModThree` and `quadCharModFour` with
   explicit generalized Bernoulli numbers $B_{1,\chi_{-3}} = -1/3$ and $B_{1,\chi_{-4}} = -1/2$,
   together with strict single-character divisibility and even-character minus-projector
   counterexamples.

## Main declarations

- `Iwasawa.CharacteristicClassnumberMatch.odd_ne_one`,
  `Iwasawa.CharacteristicClassnumberMatch.three_le_of_odd`,
  `Iwasawa.CharacteristicClassnumberMatch.even_of_odd_mul_odd`,
  `Iwasawa.CharacteristicClassnumberMatch.odd_of_odd_mul_even`,
  `Iwasawa.CharacteristicClassnumberMatch.odd_of_even_mul_odd`,
  `Iwasawa.CharacteristicClassnumberMatch.odd_inv_of_odd`,
  `Iwasawa.CharacteristicClassnumberMatch.sum_eq_zero_of_odd`,
  `Iwasawa.CharacteristicClassnumberMatch.minusProjector`,
  `Iwasawa.CharacteristicClassnumberMatch.plusProjector`,
  `Iwasawa.CharacteristicClassnumberMatch.plusMinusEquiv`,
  `Iwasawa.CharacteristicClassnumberMatch.minusProjector_comp_isotypicProjector_of_odd`,
  `Iwasawa.CharacteristicClassnumberMatch.minusProjector_comp_isotypicProjector_of_even`.
- `Iwasawa.CharacteristicClassnumberMatch.span_le_charIdeal_and_dvd_of_span_le_fittingIdeal`,
  `Iwasawa.CharacteristicClassnumberMatch.charIdeal_le_span_iff_fittingIdeal_le_span`,
  `Iwasawa.CharacteristicClassnumberMatch.muInvariant_eq_seriesMu_of_charIdeal_eq_span`,
  `Iwasawa.CharacteristicClassnumberMatch.lambdaInvariant_eq_seriesLambda_of_charIdeal_eq_span`,
  `Iwasawa.CharacteristicClassnumberMatch.dvd_charGen_of_C_pow_mul_mem_fittingIdeal`,
  `Iwasawa.CharacteristicClassnumberMatch.seriesMu_and_seriesLambda_le_of_span_le_charIdeal`,
  `Iwasawa.CharacteristicClassnumberMatch.finite_and_padicValNat_le_quotSMulTop_of_dvd`.
- `Iwasawa.CharacteristicClassnumberMatch.quadCharModThree`,
  `Iwasawa.CharacteristicClassnumberMatch.quadCharModFour`,
  `Iwasawa.CharacteristicClassnumberMatch.odd_and_isPrimitive_quadCharModThree_and_Four`,
  `Iwasawa.CharacteristicClassnumberMatch.generalizedBernoulli_one_quadCharModThree_rat`,
  `Iwasawa.CharacteristicClassnumberMatch.generalizedBernoulli_one_quadCharModFour_rat`,
  `Iwasawa.CharacteristicClassnumberMatch.isUnit_natCast_padicInt_of_not_dvd`,
  `Iwasawa.CharacteristicClassnumberMatch.single_char_strict_divisibility_poly_sharpness`,
  `Iwasawa.CharacteristicClassnumberMatch.single_char_strict_divisibility_padic_sharpness`,
  `Iwasawa.CharacteristicClassnumberMatch.even_dirichlet_and_swap_minusProjector_sharpness`.
-/

@[expose] public section

open IsLocalRing Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace Iwasawa.CharacteristicClassnumberMatch

/-! ### 1. Odd Dirichlet Characters and Minus-Idempotent Projection -/

section OddDirichletAndMinusProjector

/-- Over any commutative ring $R$ with $2 \neq 0$, an odd Dirichlet character is nontrivial. -/
theorem odd_ne_one {R : Type*} [CommRing R] [NeZero (2 : R)] {N : ℕ}
    {χ : DirichletCharacter R N} (hχ : χ.Odd) : χ ≠ 1 := by
  intro h1
  have heven : χ.Even := h1 ▸ DirichletCharacter.even_one
  exact DirichletCharacter.Odd.not_even χ hχ heven

/-- Over any commutative ring $R$ with $2 \neq 0$, no odd Dirichlet character exists modulo $1$
or $2$: if $N \neq 0$ and $\chi : \mathbb{Z}/N\mathbb{Z} \to R$ is odd, then $3 \le N$. -/
theorem three_le_of_odd {R : Type*} [CommRing R] [NeZero (2 : R)] {N : ℕ} (hN : N ≠ 0)
    {χ : DirichletCharacter R N} (hχ : χ.Odd) : 3 ≤ N := by
  by_contra hlt
  have hcases : N = 1 ∨ N = 2 := by omega
  rcases hcases with rfl | rfl
  · exact odd_ne_one hχ (DirichletCharacter.level_one χ)
  · have hneg1 : (-1 : ZMod 2) = 1 := rfl
    have heval : χ (-1) = 1 := by
      rw [hneg1, map_one]
    have hneg_eq : (-1 : R) = 1 := hχ.symm.trans heval
    have htwo : (2 : R) = 0 := by linear_combination -hneg_eq
    exact NeZero.ne (2 : R) htwo

/-- The product of two odd Dirichlet characters is even. -/
theorem even_of_odd_mul_odd {R : Type*} [CommRing R] {N : ℕ}
    {χ₁ χ₂ : DirichletCharacter R N} (h₁ : χ₁.Odd) (h₂ : χ₂.Odd) : (χ₁ * χ₂).Even := by
  change (χ₁ * χ₂) (-1) = 1
  have h1 : χ₁ (-1) = -1 := h₁
  have h2 : χ₂ (-1) = -1 := h₂
  rw [MulChar.mul_apply, h1, h2]
  ring

/-- The product of an odd Dirichlet character and an even Dirichlet character is odd. -/
theorem odd_of_odd_mul_even {R : Type*} [CommRing R] {N : ℕ}
    {χ₁ χ₂ : DirichletCharacter R N} (h₁ : χ₁.Odd) (h₂ : χ₂.Even) : (χ₁ * χ₂).Odd := by
  change (χ₁ * χ₂) (-1) = -1
  have h1 : χ₁ (-1) = -1 := h₁
  have h2 : χ₂ (-1) = 1 := h₂
  rw [MulChar.mul_apply, h1, h2]
  ring

/-- The product of an even Dirichlet character and an odd Dirichlet character is odd. -/
theorem odd_of_even_mul_odd {R : Type*} [CommRing R] {N : ℕ}
    {χ₁ χ₂ : DirichletCharacter R N} (h₁ : χ₁.Even) (h₂ : χ₂.Odd) : (χ₁ * χ₂).Odd := by
  rw [mul_comm]
  exact odd_of_odd_mul_even h₂ h₁

/-- The inverse $\chi^{-1}$ of an odd Dirichlet character is odd. -/
theorem odd_inv_of_odd {R : Type*} [CommRing R] {N : ℕ}
    {χ : DirichletCharacter R N} (hχ : χ.Odd) : χ⁻¹.Odd := by
  change χ⁻¹ (-1) = -1
  have hprod : (χ⁻¹ * χ) (-1) = 1 := by
    rw [MulChar.inv_mul, MulChar.one_apply isUnit_one.neg]
  have h1 : χ (-1) = -1 := hχ
  rw [MulChar.mul_apply, h1] at hprod
  linear_combination -hprod

/-- Over a commutative ring $R$ in which multiplication by $2$ has trivial kernel, the full
character sum of any odd Dirichlet character modulo $N \ge 1$ vanishes:
$\sum_{a \in \mathbb{Z}/N\mathbb{Z}} \chi(a) = 0$. -/
theorem sum_eq_zero_of_odd {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {χ : DirichletCharacter R N} (hχ : χ.Odd) :
    ∑ a : ZMod N, χ a = 0 := by
  have hneg_sum : ∑ a : ZMod N, χ a = -(∑ a : ZMod N, χ a) := by
    calc ∑ a : ZMod N, χ a
      _ = ∑ a : ZMod N, χ (-a) := (Equiv.sum_comp (Equiv.neg (ZMod N)) χ).symm
      _ = ∑ a : ZMod N, -χ a :=
        Finset.sum_congr rfl fun a _ ↦ DirichletCharacter.Odd.eval_neg χ a hχ
      _ = -(∑ a : ZMod N, χ a) := Finset.sum_neg_distrib _
  refine h2 (∑ a : ZMod N, χ a) ?_
  linear_combination hneg_sum

/-- The **minus projector** $e^-(x) = 2^{-1}(x - c(x))$ associated to an $R$-linear endomorphism
$c : M \to_R M$ when $2 \in R^\times$. -/
noncomputable def minusProjector {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) (c : M →ₗ[R] M) : M →ₗ[R] M :=
  ((h2.unit⁻¹ : Rˣ) : R) • (LinearMap.id - c)

/-- The **plus projector** $e^+(x) = 2^{-1}(x + c(x))$ associated to an $R$-linear endomorphism
$c : M \to_R M$ when $2 \in R^\times$. -/
noncomputable def plusProjector {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) (c : M →ₗ[R] M) : M →ₗ[R] M :=
  ((h2.unit⁻¹ : Rˣ) : R) • (LinearMap.id + c)

/-- Pointwise evaluation of `minusProjector`. -/
@[scoped simp]
theorem minusProjector_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) (c : M →ₗ[R] M) (x : M) :
    minusProjector h2 c x = ((h2.unit⁻¹ : Rˣ) : R) • (x - c x) := by
  rw [minusProjector, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]

/-- Pointwise evaluation of `plusProjector`. -/
@[scoped simp]
theorem plusProjector_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) (c : M →ₗ[R] M) (x : M) :
    plusProjector h2 c x = ((h2.unit⁻¹ : Rˣ) : R) • (x + c x) := by
  rw [plusProjector, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]

/-- Partition of unity $e^+(x) + e^-(x) = x$ for any $R$-linear endomorphism $c$. -/
theorem plusProjector_add_minusProjector_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (h2 : IsUnit (2 : R)) (c : M →ₗ[R] M) (x : M) :
    plusProjector h2 c x + minusProjector h2 c x = x := by
  rw [plusProjector_apply, minusProjector_apply, ← smul_add]
  have hsum : (x + c x) + (x - c x) = (2 : R) • x := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul, IsUnit.val_inv_mul h2, one_smul]

/-- Operator partition of unity $e^+ + e^- = \mathrm{id}_M$. -/
theorem plusProjector_add_minusProjector {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (h2 : IsUnit (2 : R)) (c : M →ₗ[R] M) :
    plusProjector h2 c + minusProjector h2 c = LinearMap.id :=
  LinearMap.ext fun x ↦ plusProjector_add_minusProjector_apply h2 c x

/-- For an $R$-linear involution $c$ ($c \circ c = \mathrm{id}_M$), $c(e^-(x)) = -e^-(x)$. -/
theorem apply_minusProjector_of_involutive {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (h2 : IsUnit (2 : R)) {c : M →ₗ[R] M} (hc : c.comp c = LinearMap.id) (x : M) :
    c (minusProjector h2 c x) = -minusProjector h2 c x := by
  have hcc : c (c x) = x := LinearMap.congr_fun hc x
  rw [minusProjector_apply, map_smul, map_sub, hcc, ← smul_neg, neg_sub]

/-- For an $R$-linear involution $c$ ($c \circ c = \mathrm{id}_M$), $c(e^+(x)) = e^+(x)$. -/
theorem apply_plusProjector_of_involutive {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (h2 : IsUnit (2 : R)) {c : M →ₗ[R] M} (hc : c.comp c = LinearMap.id) (x : M) :
    c (plusProjector h2 c x) = plusProjector h2 c x := by
  have hcc : c (c x) = x := LinearMap.congr_fun hc x
  rw [plusProjector_apply, map_smul, map_add, hcc, add_comm]

/-- Orthogonal idempotent laws $e^- \circ e^- = e^-$, $e^+ \circ e^+ = e^+$,
$e^- \circ e^+ = 0$, and $e^+ \circ e^- = 0$ for an $R$-linear involution $c$. -/
theorem projector_idempotent_and_orthogonal {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (h2 : IsUnit (2 : R)) {c : M →ₗ[R] M} (hc : c.comp c = LinearMap.id) :
    (minusProjector h2 c).comp (minusProjector h2 c) = minusProjector h2 c ∧
      (plusProjector h2 c).comp (plusProjector h2 c) = plusProjector h2 c ∧
      (minusProjector h2 c).comp (plusProjector h2 c) = 0 ∧
      (plusProjector h2 c).comp (minusProjector h2 c) = 0 := by
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_,
    LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
  · rw [LinearMap.comp_apply, minusProjector_apply (h2 := h2) (c := c) (minusProjector h2 c x),
      apply_minusProjector_of_involutive h2 hc x, sub_neg_eq_add, ← two_smul R, smul_smul,
      IsUnit.val_inv_mul h2, one_smul]
  · rw [LinearMap.comp_apply, plusProjector_apply (h2 := h2) (c := c) (plusProjector h2 c x),
      apply_plusProjector_of_involutive h2 hc x, ← two_smul R, smul_smul,
      IsUnit.val_inv_mul h2, one_smul]
  · rw [LinearMap.comp_apply, minusProjector_apply (h2 := h2) (c := c) (plusProjector h2 c x),
      apply_plusProjector_of_involutive h2 hc x, sub_self, smul_zero, LinearMap.zero_apply]
  · rw [LinearMap.comp_apply, plusProjector_apply (h2 := h2) (c := c) (minusProjector h2 c x),
      apply_minusProjector_of_involutive h2 hc x, add_neg_cancel, smul_zero, LinearMap.zero_apply]

/-- Characterization of the minus eigenspace: $x \in \mathrm{im}(e^-)$ if and only if
$c(x) = -x$. -/
theorem mem_range_minusProjector_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) {c : M →ₗ[R] M} (hc : c.comp c = LinearMap.id) (x : M) :
    x ∈ LinearMap.range (minusProjector h2 c) ↔ c x = -x := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rw [← hy]
    exact apply_minusProjector_of_involutive h2 hc y
  · rw [minusProjector_apply, hx, sub_neg_eq_add, ← two_smul R, smul_smul,
      IsUnit.val_inv_mul h2, one_smul]

/-- Characterization of the plus eigenspace: $x \in \mathrm{im}(e^+)$ if and only if
$c(x) = x$. -/
theorem mem_range_plusProjector_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) {c : M →ₗ[R] M} (hc : c.comp c = LinearMap.id) (x : M) :
    x ∈ LinearMap.range (plusProjector h2 c) ↔ c x = x := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rw [← hy]
    exact apply_plusProjector_of_involutive h2 hc y
  · rw [plusProjector_apply, hx, ← two_smul R, smul_smul, IsUnit.val_inv_mul h2, one_smul]

/-- Canonical $R$-linear direct-sum decomposition
$\mathrm{im}(e^+) \times \mathrm{im}(e^-) \simeq_R M$ induced by an involution $c$ when
$2 \in R^\times$. -/
noncomputable def plusMinusEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) {c : M →ₗ[R] M} (hc : c.comp c = LinearMap.id) :
    (LinearMap.range (plusProjector h2 c) × LinearMap.range (minusProjector h2 c)) ≃ₗ[R] M where
  toFun uv := uv.1.1 + uv.2.1
  map_add' u v := by
    change (u.1.1 + v.1.1) + (u.2.1 + v.2.1) = (u.1.1 + u.2.1) + (v.1.1 + v.2.1)
    abel
  map_smul' r u := by
    change r • u.1.1 + r • u.2.1 = r • (u.1.1 + u.2.1)
    rw [smul_add]
  invFun x := ⟨⟨plusProjector h2 c x, LinearMap.mem_range_self _ x⟩,
    ⟨minusProjector h2 c x, LinearMap.mem_range_self _ x⟩⟩
  left_inv uv := by
    obtain ⟨hmin_idem, hplus_idem, hmin_plus, hplus_min⟩ :=
      projector_idempotent_and_orthogonal h2 hc
    obtain ⟨y₁, hy₁⟩ := uv.1.2
    obtain ⟨y₂, hy₂⟩ := uv.2.2
    have hp₁ : plusProjector h2 c uv.1.1 = uv.1.1 := by
      rw [← hy₁]
      exact LinearMap.congr_fun hplus_idem y₁
    have hp₂ : plusProjector h2 c uv.2.1 = 0 := by
      rw [← hy₂]
      exact LinearMap.congr_fun hplus_min y₂
    have hm₁ : minusProjector h2 c uv.1.1 = 0 := by
      rw [← hy₁]
      exact LinearMap.congr_fun hmin_plus y₁
    have hm₂ : minusProjector h2 c uv.2.1 = uv.2.1 := by
      rw [← hy₂]
      exact LinearMap.congr_fun hmin_idem y₂
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change plusProjector h2 c (uv.1.1 + uv.2.1) = uv.1.1
      rw [map_add, hp₁, hp₂, add_zero]
    · change minusProjector h2 c (uv.1.1 + uv.2.1) = uv.2.1
      rw [map_add, hm₁, hm₂, zero_add]
  right_inv x := plusProjector_add_minusProjector_apply h2 c x

/-- The $R$-linear endomorphism $x \mapsto g \cdot x$ induced by a commuting group element
$g \in \Delta$. -/
def groupSmulLinearMap (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    {Δ : Type*} [Group Δ] [DistribMulAction Δ M] [SMulCommClass Δ R M] (g : Δ) : M →ₗ[R] M where
  toFun x := g • x
  map_add' := smul_add g
  map_smul' r x := by
    rw [RingHom.id_apply]
    exact smul_comm g r x

/-- Evaluation of `groupSmulLinearMap`. -/
@[scoped simp]
theorem groupSmulLinearMap_apply (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    {Δ : Type*} [Group Δ] [DistribMulAction Δ M] [SMulCommClass Δ R M] (g : Δ) (x : M) :
    groupSmulLinearMap R M g x = g • x :=
  rfl

/-- **Preservation of odd isotypic components in the minus projector.** If $c_0 \in \Delta$ acts
$R$-linearly on $M$ and $\chi(c_0) = -1$, then $e^- \circ e_\chi = e_\chi$ and
$e^+ \circ e_\chi = 0$. -/
theorem minusProjector_comp_isotypicProjector_of_odd {R Δ M : Type*} [CommRing R] [Group Δ]
    [Fintype Δ] [AddCommGroup M] [Module R M] [DistribMulAction Δ M] [SMulCommClass Δ R M]
    (h2 : IsUnit (2 : R)) (hcard : IsUnit (Nat.card Δ : R)) (c₀ : Δ) (χ : Δ →* Rˣ)
    (hodd : χ c₀ = -1) :
    let cMap : M →ₗ[R] M := groupSmulLinearMap R M c₀
    (minusProjector h2 cMap).comp (Iwasawa.isotypicProjector hcard χ) =
        Iwasawa.isotypicProjector hcard χ ∧
      (plusProjector h2 cMap).comp (Iwasawa.isotypicProjector hcard χ) = 0 := by
  intro cMap
  have hc_act : ∀ x : M, cMap (Iwasawa.isotypicProjector hcard χ x) =
      -Iwasawa.isotypicProjector hcard χ x := fun x ↦ by
    change c₀ • Iwasawa.isotypicProjector hcard χ x = -Iwasawa.isotypicProjector hcard χ x
    rw [Iwasawa.isotypicProjector_smul, hodd, Units.val_neg, Units.val_one, neg_one_smul]
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
  · rw [LinearMap.comp_apply, minusProjector_apply, hc_act x, sub_neg_eq_add, ← two_smul R,
      smul_smul, IsUnit.val_inv_mul h2, one_smul]
  · rw [LinearMap.comp_apply, plusProjector_apply, hc_act x, add_neg_cancel, smul_zero,
      LinearMap.zero_apply]

/-- **Annihilation of even isotypic components in the minus projector.** If $c_0 \in \Delta$ acts
$R$-linearly on $M$ and $\chi(c_0) = 1$, then $e^- \circ e_\chi = 0$ and
$e^+ \circ e_\chi = e_\chi$. -/
theorem minusProjector_comp_isotypicProjector_of_even {R Δ M : Type*} [CommRing R] [Group Δ]
    [Fintype Δ] [AddCommGroup M] [Module R M] [DistribMulAction Δ M] [SMulCommClass Δ R M]
    (h2 : IsUnit (2 : R)) (hcard : IsUnit (Nat.card Δ : R)) (c₀ : Δ) (χ : Δ →* Rˣ)
    (heven : χ c₀ = 1) :
    let cMap : M →ₗ[R] M := groupSmulLinearMap R M c₀
    (minusProjector h2 cMap).comp (Iwasawa.isotypicProjector hcard χ) = 0 ∧
      (plusProjector h2 cMap).comp (Iwasawa.isotypicProjector hcard χ) =
        Iwasawa.isotypicProjector hcard χ := by
  intro cMap
  have hc_act : ∀ x : M, cMap (Iwasawa.isotypicProjector hcard χ x) =
      Iwasawa.isotypicProjector hcard χ x := fun x ↦ by
    change c₀ • Iwasawa.isotypicProjector hcard χ x = Iwasawa.isotypicProjector hcard χ x
    rw [Iwasawa.isotypicProjector_smul, heven, Units.val_one, one_smul]
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
  · rw [LinearMap.comp_apply, minusProjector_apply, hc_act x, sub_self, smul_zero,
      LinearMap.zero_apply]
  · rw [LinearMap.comp_apply, plusProjector_apply, hc_act x, ← two_smul R, smul_smul,
      IsUnit.val_inv_mul h2, one_smul]

end OddDirichletAndMinusProjector

/-! ### 2. Fitting-Ideal Divisibility, Integral Descent, and Invariant Monotonicity -/

section FittingCharacteristicDivisibility

/-- **Modular Fitting lower bound $\implies \mathrm{char}_A(X_\chi) \mid (G_\chi)$ and
$f_\chi \mid G_\chi$.** Over a Noetherian unique factorization domain $A$, for any finitely
generated torsion $A$-module $X$ with $\mathrm{char}_A(X) = (f)$ and any $G \in A$ satisfying
$(G) \le \mathrm{Fitt}_0^A(X)$, one has $(G) \le \mathrm{char}_A(X)$, ideal divisibility
$\mathrm{char}_A(X) \mid (G)$, and element divisibility $f \mid G$. -/
theorem span_le_charIdeal_and_dvd_of_span_le_fittingIdeal
    {A X : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    [AddCommGroup X] [Module A X] [Module.Finite A X] (hX : Module.IsTorsion A X)
    {f G : A} (hchar : TauCeti.Iwasawa.charIdeal A X = Ideal.span {f})
    (hfit : Ideal.span {G} ≤ TauCeti.fittingIdeal A X 0) :
    Ideal.span {G} ≤ TauCeti.Iwasawa.charIdeal A X ∧
      (TauCeti.Iwasawa.charIdeal A X ∣ Ideal.span {G}) ∧
      f ∣ G := by
  have hle_char : Ideal.span {G} ≤ TauCeti.Iwasawa.charIdeal A X :=
    hfit.trans (TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal hX)
  have hle_span : Ideal.span {G} ≤ Ideal.span {f} := hchar ▸ hle_char
  have hdvd : f ∣ G := Ideal.span_singleton_le_span_singleton.mp hle_span
  have ⟨q, hq⟩ := hdvd
  have hideal_dvd : TauCeti.Iwasawa.charIdeal A X ∣ Ideal.span {G} := by
    refine ⟨Ideal.span {q}, ?_⟩
    rw [hchar, Ideal.span_singleton_mul_span_singleton, ← hq]
  exact ⟨hle_char, hideal_dvd, hdvd⟩

/-- **Euler-system principal Fitting upper bound $\iff (G_\chi) \mid \mathrm{char}_A(X_\chi)$.**
Over a Noetherian unique factorization domain $A$, for any finitely generated torsion $A$-module
$X$ with $\mathrm{char}_A(X) = (f)$ and any $G \in A$, $\mathrm{Fitt}_0^A(X) \le (G)$ holds if and
only if $G \mid f$. -/
theorem charIdeal_le_span_iff_fittingIdeal_le_span
    {A X : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    [AddCommGroup X] [Module A X] [Module.Finite A X] (hX : Module.IsTorsion A X)
    {f G : A} (hchar : TauCeti.Iwasawa.charIdeal A X = Ideal.span {f}) :
    TauCeti.fittingIdeal A X 0 ≤ Ideal.span {G} ↔ G ∣ f := by
  rw [TauCeti.Iwasawa.fittingIdeal_zero_le_span_singleton_iff_charIdeal_le hX G, hchar,
    Ideal.span_singleton_le_span_singleton]

private lemma mu_and_charPoly_eq_of_charIdeal_eq_span
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    f ≠ 0 ∧
      TauCeti.Iwasawa.muInvariant O M = TauCeti.Iwasawa.seriesMu O f ∧
      TauCeti.Iwasawa.charPoly O M = TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hchar
    exact TauCeti.Iwasawa.charIdeal_ne_bot hchar
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hspan_M : Ideal.span {f} =
      Ideal.span {PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) *
        (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} := by
    rw [← hchar, TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM]
  have hspan_f := TauCeti.Iwasawa.span_eq_span_C_pow_seriesMu_mul_charPoly hϖ hf
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hspan_M.symm.trans hspan_f)
  have heq :
      PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) * (1 : O⟦X⟧ˣ) *
          (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) =
        PowerSeries.C (ϖ ^ TauCeti.Iwasawa.seriesMu O f) * ((u⁻¹ : O⟦X⟧ˣ) : O⟦X⟧) *
          (TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧) := by
    have hu' := congrArg (· * ((u⁻¹ : O⟦X⟧ˣ) : O⟦X⟧)) hu
    rw [mul_assoc, Units.mul_inv, mul_one, ← map_pow] at hu'
    calc PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) * (1 : O⟦X⟧ˣ) *
          (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)
      _ = PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) *
          (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) := by simp
      _ = PowerSeries.C (ϖ ^ TauCeti.Iwasawa.seriesMu O f) *
          (TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧) *
          ((u⁻¹ : O⟦X⟧ˣ) : O⟦X⟧) := hu'
      _ = PowerSeries.C (ϖ ^ TauCeti.Iwasawa.seriesMu O f) * ((u⁻¹ : O⟦X⟧ˣ) : O⟦X⟧) *
          (TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧) := by ring
  obtain ⟨hmu, _, hpoly⟩ :=
    (PowerSeries.C_pow_mul_unit_mul_inj hϖ TauCeti.Iwasawa.isDistinguishedAt_charPoly
      TauCeti.Iwasawa.isDistinguishedAt_charPoly).mp heq
  exact ⟨hf, hmu, hpoly⟩

/-- Over a complete discrete valuation ring $O$, if a torsion $O\llbracket X \rrbracket$-module $M$
satisfies $\mathrm{char}_{O\llbracket X \rrbracket}(M) = (f)$, then $f \neq 0$ and
`muInvariant O M = seriesMu O f`. -/
theorem muInvariant_eq_seriesMu_of_charIdeal_eq_span
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    f ≠ 0 ∧ TauCeti.Iwasawa.muInvariant O M = TauCeti.Iwasawa.seriesMu O f := by
  obtain ⟨hf, hmu, _⟩ := mu_and_charPoly_eq_of_charIdeal_eq_span hM hchar
  exact ⟨hf, hmu⟩

/-- Over a complete discrete valuation ring $O$, if a torsion $O\llbracket X \rrbracket$-module $M$
satisfies $\mathrm{char}_{O\llbracket X \rrbracket}(M) = (f)$, then
`charPoly O M = charPoly O (O⟦X⟧ ⧸ Ideal.span {f})` and `lambdaInvariant O M = seriesLambda O f`. -/
theorem lambdaInvariant_eq_seriesLambda_of_charIdeal_eq_span
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    TauCeti.Iwasawa.charPoly O M = TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) ∧
      TauCeti.Iwasawa.lambdaInvariant O M = TauCeti.Iwasawa.seriesLambda O f := by
  obtain ⟨_, _, hpoly⟩ := mu_and_charPoly_eq_of_charIdeal_eq_span hM hchar
  refine ⟨hpoly, ?_⟩
  rw [TauCeti.Iwasawa.seriesLambda_def, TauCeti.Iwasawa.lambdaInvariant_def,
    TauCeti.Iwasawa.lambdaInvariant_def, hpoly]

/-- **Wiles's $\Lambda[1/\varpi] \to \Lambda$ integral Fitting descent.** Over a complete discrete
valuation ring $O$ with uniformizer $\varpi$, if $X$ is a finitely generated torsion
$O\llbracket X \rrbracket$-module with $\mathrm{char}_{O\llbracket X \rrbracket}(X) = (f)$,
$G \neq 0$, $(C \varpi)^k G \in \mathrm{Fitt}_0^{O\llbracket X \rrbracket}(X)$, and
`muInvariant O X ≤ seriesMu O G`, then $f \mid G$ and
`Ideal.span {G} ≤ charIdeal O⟦X⟧ X`. -/
theorem dvd_charGen_of_C_pow_mul_mem_fittingIdeal
    {O X : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ)
    [AddCommGroup X] [Module O⟦X⟧ X] [Module.Finite O⟦X⟧ X] (hX : Module.IsTorsion O⟦X⟧ X)
    {f G : O⟦X⟧} {k : ℕ} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ X = Ideal.span {f})
    (hG : G ≠ 0) (hmem : (PowerSeries.C ϖ : O⟦X⟧) ^ k * G ∈ TauCeti.fittingIdeal O⟦X⟧ X 0)
    (hμ : TauCeti.Iwasawa.muInvariant O X ≤ TauCeti.Iwasawa.seriesMu O G) :
    f ∣ G ∧ Ideal.span {G} ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ X := by
  have hufd : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hspan_le : Ideal.span {(PowerSeries.C ϖ : O⟦X⟧) ^ k * G} ≤ TauCeti.fittingIdeal O⟦X⟧ X 0 :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  obtain ⟨_, _, hdvd_k⟩ :=
    span_le_charIdeal_and_dvd_of_span_le_fittingIdeal hX hchar hspan_le
  obtain ⟨_, hmu_eq⟩ := muInvariant_eq_seriesMu_of_charIdeal_eq_span hX hchar
  have hmu_f : TauCeti.Iwasawa.seriesMu O f ≤ TauCeti.Iwasawa.seriesMu O G := hmu_eq ▸ hμ
  have hdvd : f ∣ G := TauCeti.Iwasawa.dvd_of_dvd_C_pow_mul_of_seriesMu_le hϖ hdvd_k hG hmu_f
  exact ⟨hdvd, hchar ▸ Ideal.span_singleton_le_span_singleton.mpr hdvd⟩

/-- One-sided characteristic containment `(G) ≤ charIdeal O⟦X⟧ X` implies the Iwasawa invariant
inequalities `muInvariant O X ≤ seriesMu O G` and `lambdaInvariant O X ≤ seriesLambda O G`. -/
theorem seriesMu_and_seriesLambda_le_of_span_le_charIdeal
    {O X : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [AddCommGroup X] [Module O⟦X⟧ X]
    (hX : Module.IsTorsion O⟦X⟧ X) {G : O⟦X⟧} (hG : G ≠ 0)
    (hle : Ideal.span {G} ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ X) :
    TauCeti.Iwasawa.muInvariant O X ≤ TauCeti.Iwasawa.seriesMu O G ∧
      TauCeti.Iwasawa.lambdaInvariant O X ≤ TauCeti.Iwasawa.seriesLambda O G := by
  have hufd : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨f, hf_char⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal (A := O⟦X⟧) (M := X)).principal
  rw [Ideal.submodule_span_eq] at hf_char
  have hdvd : f ∣ G := Ideal.span_singleton_le_span_singleton.mp (hf_char ▸ hle)
  obtain ⟨_, hmu⟩ := muInvariant_eq_seriesMu_of_charIdeal_eq_span hX hf_char
  obtain ⟨_, hlam⟩ := lambdaInvariant_eq_seriesLambda_of_charIdeal_eq_span hX hf_char
  exact ⟨hmu ▸ TauCeti.Iwasawa.seriesMu_le_of_dvd hdvd hG,
    hlam ▸ TauCeti.Iwasawa.seriesLambda_le_of_dvd hdvd hG⟩

/-- **Finite-level coinvariant cardinality and $p$-adic valuation monotonicity under $f \mid G$.**
Over any commutative ring $R$, if $f \mid G$ in $R$ and the $\omega$-coinvariants of
$R / (G)$ are finite, then the $\omega$-coinvariants of $R / (f)$ are finite, their cardinality
divides (and is bounded above by) that of $R / (G)$, and for every prime $p$,
$v_p(\lvert R / (f, \omega) \rvert) \le v_p(\lvert R / (G, \omega) \rvert)$. -/
theorem finite_and_padicValNat_le_quotSMulTop_of_dvd
    {R : Type*} [CommRing R] {f G ω : R} (hdvd : f ∣ G)
    (hfin : Finite (QuotSMulTop ω (R ⧸ Ideal.span {G}))) (p : ℕ) [hp : Fact p.Prime] :
    Finite (QuotSMulTop ω (R ⧸ Ideal.span {f})) ∧
      (Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {f})) ∣
        Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G}))) ∧
      Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {f})) ≤
        Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G})) ∧
      padicValNat p (Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {f}))) ≤
        padicValNat p (Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G}))) := by
  have hle : Ideal.span {G} ≤ Ideal.span {f} := Ideal.span_singleton_le_span_singleton.mpr hdvd
  let qMap : (R ⧸ Ideal.span {G}) →ₗ[R] (R ⧸ Ideal.span {f}) := Submodule.factor hle
  have hq_surj : Function.Surjective qMap := Submodule.factor_surjective hle
  let πMap : QuotSMulTop ω (R ⧸ Ideal.span {G}) →ₗ[R] QuotSMulTop ω (R ⧸ Ideal.span {f}) :=
    Submodule.mapQ _ _ qMap (by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨qMap x, Submodule.mem_top, (map_smul qMap ω x).symm⟩)
  have hπ_surj : Function.Surjective πMap := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨w, rfl⟩ := hq_surj z
    exact ⟨Submodule.Quotient.mk w, rfl⟩
  have hfin_f : Finite (QuotSMulTop ω (R ⧸ Ideal.span {f})) := Finite.of_surjective πMap hπ_surj
  have hcard_G_pos : 0 < Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G})) := Nat.card_pos
  have hequiv :
      (QuotSMulTop ω (R ⧸ Ideal.span {G}) ⧸ LinearMap.ker πMap) ≃ₗ[R]
        QuotSMulTop ω (R ⧸ Ideal.span {f}) :=
    πMap.quotKerEquivOfSurjective hπ_surj
  have hlagrange :
      Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G})) =
        Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G}) ⧸ LinearMap.ker πMap) *
          Nat.card (LinearMap.ker πMap) :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker πMap).toAddSubgroup
  have hdvd_card :
      Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {f})) ∣
        Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G})) := by
    refine ⟨Nat.card (LinearMap.ker πMap), ?_⟩
    rw [hlagrange, Nat.card_congr hequiv.toEquiv]
  have hle_card :
      Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {f})) ≤
        Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G})) :=
    Nat.le_of_dvd hcard_G_pos hdvd_card
  have ⟨c, hc⟩ := hdvd_card
  have hcard_f_ne : Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {f})) ≠ 0 := Nat.card_pos.ne'
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hc
    exact hcard_G_pos.ne' hc
  have hval_le :
      padicValNat p (Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {f}))) ≤
        padicValNat p (Nat.card (QuotSMulTop ω (R ⧸ Ideal.span {G}))) := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def, hc, Nat.multiplicity_mul hcard_f_ne hc_ne]
    exact Nat.le_add_right _ _
  exact ⟨hfin_f, hdvd_card, hle_card, hval_le⟩

end FittingCharacteristicDivisibility

/-! ### 3. Explicit Odd Quadratic Characters Modulo $3$ and $4$ and One-Sided Sharpness -/

section QuadCharactersAndOneSidedSharpness

/-- The unique nontrivial odd quadratic Dirichlet character
$\chi_{-3} : \mathbb{Z}/3\mathbb{Z} \to R$ modulo $3$ over any commutative ring $R$, sending
$0 \mapsto 0$, $1 \mapsto 1$, $2 \mapsto -1$. -/
def quadCharModThree (R : Type*) [CommRing R] : DirichletCharacter R 3 :=
  have _h_prime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom R)

/-- The unique primitive odd quadratic Dirichlet character
$\chi_{-4} : \mathbb{Z}/4\mathbb{Z} \to R$ modulo $4$ over any commutative ring $R$, sending
$0, 2 \mapsto 0$, $1 \mapsto 1$, $3 \mapsto -1$. -/
def quadCharModFour (R : Type*) [CommRing R] : DirichletCharacter R 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom R)

/-- Evaluation of `quadCharModThree` at $0 \in \mathbb{Z}/3\mathbb{Z}$. -/
@[scoped simp]
theorem quadCharModThree_eval_zero (R : Type*) [CommRing R] :
    quadCharModThree R 0 = 0 := by
  have h_prime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [quadCharModThree, MulChar.ringHomComp_apply, quadraticChar_zero, map_zero]

/-- Evaluation of `quadCharModThree` at $1 \in \mathbb{Z}/3\mathbb{Z}$. -/
@[scoped simp]
theorem quadCharModThree_eval_one (R : Type*) [CommRing R] :
    quadCharModThree R 1 = 1 :=
  map_one (quadCharModThree R)

/-- Evaluation of `quadCharModThree` at $2 = -1 \in \mathbb{Z}/3\mathbb{Z}$. -/
@[scoped simp]
theorem quadCharModThree_eval_two (R : Type*) [CommRing R] :
    quadCharModThree R 2 = -1 := by
  have h_prime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2_eq : (2 : ZMod 3) = -1 := rfl
  have hchar3 : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 3]
    norm_num
  rw [h2_eq, quadCharModThree, MulChar.ringHomComp_apply, quadraticChar_neg_one hchar3]
  have hcard3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  rw [hcard3]
  have hchi4_3 : ZMod.χ₄ (3 : ℕ) = -1 := ZMod.χ₄_nat_three_mod_four (by norm_num)
  rw [hchi4_3, map_neg, map_one]

/-- Evaluation of `quadCharModFour` at $0, 1, 2, 3 \in \mathbb{Z}/4\mathbb{Z}$. -/
@[scoped simp]
theorem quadCharModFour_eval (R : Type*) [CommRing R] :
    quadCharModFour R 0 = 0 ∧
      quadCharModFour R 1 = 1 ∧
      quadCharModFour R 2 = 0 ∧
      quadCharModFour R 3 = -1 := by
  refine ⟨?_, map_one _, ?_, ?_⟩
  · rw [quadCharModFour, MulChar.ringHomComp_apply]
    have h0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by norm_num [ZMod.χ₄_nat_eq_if_mod_four]
    rw [h0, map_zero]
  · rw [quadCharModFour, MulChar.ringHomComp_apply]
    have h2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by simp
    rw [h2, map_zero]
  · rw [quadCharModFour, MulChar.ringHomComp_apply]
    have h3 : ZMod.χ₄ (3 : ZMod 4) = -1 := ZMod.χ₄_nat_three_mod_four (by norm_num)
    rw [h3, map_neg, map_one]

/-- Both `quadCharModThree R` and `quadCharModFour R` are odd, and when $2 \neq 0$ in $R$, both
are primitive of conductors $3$ and $4$. -/
theorem odd_and_isPrimitive_quadCharModThree_and_Four (R : Type*) [CommRing R] [NeZero (2 : R)] :
    (quadCharModThree R).Odd ∧
      (quadCharModThree R).IsPrimitive ∧
      (quadCharModFour R).Odd ∧
      (quadCharModFour R).IsPrimitive := by
  have hodd3 : (quadCharModThree R).Odd := by
    change quadCharModThree R (-1) = -1
    have hneg : (-1 : ZMod 3) = 2 := rfl
    rw [hneg, quadCharModThree_eval_two]
  have hodd4 : (quadCharModFour R).Odd := by
    change quadCharModFour R (-1) = -1
    have hneg : (-1 : ZMod 4) = 3 := rfl
    rw [hneg, (quadCharModFour_eval R).2.2.2]
  have hprim3 : (quadCharModThree R).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : (quadCharModThree R).conductor ∣ 3 :=
      DirichletCharacter.conductor_dvd_level (quadCharModThree R)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exfalso
      exact odd_ne_one hodd3 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1)
    · exact h3
  have hprim4 : (quadCharModFour R).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    obtain ⟨hdvd, ψ, hψ⟩ := DirichletCharacter.factorsThrough_conductor (quadCharModFour R)
    have hcond_ne0 : (quadCharModFour R).conductor ≠ 0 :=
      DirichletCharacter.conductor_ne_zero (quadCharModFour R)
    have hψ_odd : ψ.Odd := by
      change ψ (-1) = -1
      have hcast := DFunLike.congr_fun hψ ((-1 : ℤ) : ZMod 4)
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdvd isCoprime_one_left.neg_left]
        at hcast
      simpa using hcast.symm.trans hodd4
    have hge3 : 3 ≤ (quadCharModFour R).conductor := three_le_of_odd hcond_ne0 hψ_odd
    have hle4 : (quadCharModFour R).conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    rcases (by omega : (quadCharModFour R).conductor = 3 ∨
        (quadCharModFour R).conductor = 4) with h3 | h4
    · rw [h3] at hdvd
      omega
    · exact h4
  exact ⟨hodd3, hprim3, hodd4, hprim4⟩

/-- **Explicit first generalized Bernoulli number for $\chi_{-3}$ modulo $3$.** Over $\mathbb{Q}$,
$B_{1, \chi_{-3}} = -1/3$, and $3(-B_{1, \chi_{-3}}) = 1 = h(\mathbb{Q}(\sqrt{-3}))$. -/
theorem generalizedBernoulli_one_quadCharModThree_rat :
    (quadCharModThree ℚ).generalizedBernoulli 1 = -(1 / 3 : ℚ) ∧
      (3 : ℚ) * (-(quadCharModThree ℚ).generalizedBernoulli 1) = 1 := by
  obtain ⟨hodd3, _, _, _⟩ := odd_and_isPrimitive_quadCharModThree_and_Four ℚ
  have hne1 : quadCharModThree ℚ ≠ 1 := odd_ne_one hodd3
  have hmul := DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hne1
  have hsum : (∑ a : ZMod 3, quadCharModThree ℚ a * (a.val : ℚ)) = -1 := by
    change (∑ a : Fin 3, quadCharModThree ℚ a * ((a : ZMod 3).val : ℚ)) = -1
    rw [Fin.sum_univ_three]
    have hv0 : (0 : ZMod 3).val = 0 := rfl
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    change quadCharModThree ℚ 0 * ((0 : ZMod 3).val : ℚ) +
        quadCharModThree ℚ 1 * ((1 : ZMod 3).val : ℚ) +
        quadCharModThree ℚ 2 * ((2 : ZMod 3).val : ℚ) = -1
    rw [quadCharModThree_eval_zero, quadCharModThree_eval_one, quadCharModThree_eval_two,
      hv0, hv1, hv2]
    norm_num
  rw [hsum] at hmul
  norm_num at hmul
  have hb : (quadCharModThree ℚ).generalizedBernoulli 1 = -(1 / 3 : ℚ) := by linarith
  exact ⟨hb, by linarith⟩

/-- **Explicit first generalized Bernoulli number for $\chi_{-4}$ modulo $4$.** Over $\mathbb{Q}$,
$B_{1, \chi_{-4}} = -1/2$, and $2(-B_{1, \chi_{-4}}) = 1 = h(\mathbb{Q}(i))$. -/
theorem generalizedBernoulli_one_quadCharModFour_rat :
    (quadCharModFour ℚ).generalizedBernoulli 1 = -(1 / 2 : ℚ) ∧
      (2 : ℚ) * (-(quadCharModFour ℚ).generalizedBernoulli 1) = 1 := by
  obtain ⟨_, _, hodd4, _⟩ := odd_and_isPrimitive_quadCharModThree_and_Four ℚ
  have hne1 : quadCharModFour ℚ ≠ 1 := odd_ne_one hodd4
  have hmul := DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hne1
  obtain ⟨he0, he1, he2, he3⟩ := quadCharModFour_eval ℚ
  have hsum : (∑ a : ZMod 4, quadCharModFour ℚ a * (a.val : ℚ)) = -2 := by
    change (∑ a : Fin 4, quadCharModFour ℚ a * ((a : ZMod 4).val : ℚ)) = -2
    rw [Fin.sum_univ_four]
    have hv0 : (0 : ZMod 4).val = 0 := rfl
    have hv1 : (1 : ZMod 4).val = 1 := rfl
    have hv2 : (2 : ZMod 4).val = 2 := rfl
    have hv3 : (3 : ZMod 4).val = 3 := rfl
    change quadCharModFour ℚ 0 * ((0 : ZMod 4).val : ℚ) +
        quadCharModFour ℚ 1 * ((1 : ZMod 4).val : ℚ) +
        quadCharModFour ℚ 2 * ((2 : ZMod 4).val : ℚ) +
        quadCharModFour ℚ 3 * ((3 : ZMod 4).val : ℚ) = -2
    rw [he0, he1, he2, he3, hv0, hv1, hv2, hv3]
    norm_num
  rw [hsum] at hmul
  norm_num at hmul
  have hb : (quadCharModFour ℚ).generalizedBernoulli 1 = -(1 / 2 : ℚ) := by linarith
  exact ⟨hb, by linarith⟩

/-- Any natural number $n$ not divisible by $p$ casts to a unit in $\mathbb{Z}_p$. -/
theorem isUnit_natCast_padicInt_of_not_dvd {p n : ℕ} [Fact p.Prime] (hndvd : ¬ p ∣ n) :
    IsUnit (n : ℤ_[p]) := by
  have hgcd : (Nat.gcd p n : ℤ) = (p : ℤ) * Nat.gcdA p n + (n : ℤ) * Nat.gcdB p n :=
    Nat.gcd_eq_gcd_ab p n
  rw [(Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd, Nat.cast_one] at hgcd
  have hbez : (p : ℤ_[p]) * (Nat.gcdA p n : ℤ_[p]) + (n : ℤ_[p]) * (Nat.gcdB p n : ℤ_[p]) = 1 := by
    simpa using (congrArg (Int.cast : ℤ → ℤ_[p]) hgcd).symm
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hbez.symm ▸ isUnit_one) with hup | hun
  · exfalso
    exact PadicInt.irreducible_p.not_isUnit (isUnit_of_mul_isUnit_left hup)
  · exact isUnit_of_mul_isUnit_left hun

/-- **Sharpness counterexample (i-a): Omitting the global product formula over $\mathbb{Z}[X]$.**
For $f = X + 1$ and $G = (X + 1)(X + 2)$ in $\mathbb{Z}[X]$, $f \mid G$ and $G \neq 0$, yet
$\neg \mathrm{Associated}\ f\ G$ and $(G) \subsetneq (f)$. -/
theorem single_char_strict_divisibility_poly_sharpness :
    let f : ℤ[X] := Polynomial.X + 1
    let G : ℤ[X] := (Polynomial.X + 1) * (Polynomial.X + Polynomial.C 2)
    f ∣ G ∧
      G ≠ 0 ∧
      ¬ Associated f G ∧
      Ideal.span {G} < Ideal.span {f} := by
  intro f G
  have hdvd : f ∣ G := ⟨Polynomial.X + Polynomial.C 2, rfl⟩
  have hf_monic : f.Monic := Polynomial.monic_X_add_C 1
  have h2_monic : (Polynomial.X + Polynomial.C (2 : ℤ)).Monic := Polynomial.monic_X_add_C 2
  have hG_ne : G ≠ 0 := (hf_monic.mul h2_monic).ne_zero
  have hnot_dvd : ¬ G ∣ f := by
    intro hGf
    obtain ⟨q, hq⟩ := hGf
    have heval := congrArg (fun P : ℤ[X] ↦ P.eval (-2)) hq
    simp [f, G] at heval
  have hnot_assoc : ¬ Associated f G := fun ha ↦ hnot_dvd ha.symm.dvd
  have hlt : Ideal.span {G} < Ideal.span {f} :=
    lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.mpr hdvd)
      (mt Ideal.span_singleton_le_span_singleton.mp hnot_dvd)
  exact ⟨hdvd, hG_ne, hnot_assoc, hlt⟩

/-- **Sharpness counterexample (i-b): Omitting the global product formula over
$\mathbb{Z}_p\llbracket X \rrbracket$.** For $f = X - p$ and $G = C(p)(X - p)$ in
$\mathbb{Z}_p\llbracket X \rrbracket$, $f \mid G$ and $G \neq 0$, yet $\mu(f) = 0 < 1 = \mu(G)$,
$\neg \mathrm{Associated}\ f\ G$, and $(G) \subsetneq (f)$. -/
theorem single_char_strict_divisibility_padic_sharpness (p : ℕ) [Fact p.Prime] :
    let f : ℤ_[p]⟦X⟧ := ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)
    let G : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p]) * f
    f ∣ G ∧
      G ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] f < TauCeti.Iwasawa.seriesMu ℤ_[p] G ∧
      ¬ Associated f G ∧
      Ideal.span {G} < Ideal.span {f} := by
  intro f G
  have hdvd : f ∣ G := ⟨PowerSeries.C (p : ℤ_[p]), mul_comm _ _⟩
  have hCp_ne : (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hf_ne : f ≠ 0 :=
    Polynomial.coe_eq_zero_iff.not.mpr (Polynomial.monic_X_sub_C (p : ℤ_[p])).ne_zero
  have hG_ne : G ≠ 0 := mul_ne_zero hCp_ne hf_ne
  obtain ⟨_, _, _, _, hmu_f, _, _⟩ := Iwasawa.padicInt_quotient_X_sub_p_mu_zero_witness p
  have hmu_f_s : TauCeti.Iwasawa.seriesMu ℤ_[p] f = 0 := by
    rw [TauCeti.Iwasawa.seriesMu_def]
    exact hmu_f
  have hCp1_ne : (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 ≠ 0 := by
    rw [pow_one]
    exact hCp_ne
  have hmu_G_s : TauCeti.Iwasawa.seriesMu ℤ_[p] G = 1 := by
    rw [show G = PowerSeries.C (p : ℤ_[p]) ^ 1 * f by rw [pow_one],
      TauCeti.Iwasawa.seriesMu_mul hCp1_ne hf_ne,
      TauCeti.Iwasawa.seriesMu_C_pow PadicInt.irreducible_p 1, hmu_f_s, add_zero]
  have hmu_lt : TauCeti.Iwasawa.seriesMu ℤ_[p] f < TauCeti.Iwasawa.seriesMu ℤ_[p] G := by
    omega
  have hnot_assoc : ¬ Associated f G := fun ha ↦
    hmu_lt.ne (TauCeti.Iwasawa.seriesMu_associated ha)
  have hnot_le : ¬ Ideal.span {f} ≤ Ideal.span {G} := fun hle ↦
    hnot_assoc (Ideal.span_singleton_eq_span_singleton.mp
      (le_antisymm hle (Ideal.span_singleton_le_span_singleton.mpr hdvd)))
  exact ⟨hdvd, hG_ne, hmu_lt, hnot_assoc,
    lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.mpr hdvd) hnot_le⟩

/-- **Sharpness counterexample (iii): Even Dirichlet characters and symmetric vectors vanish under
the minus projector $e^- = (1 - c)/2$.** For every odd prime $p$, modulus $N \in \mathbb{N}$, and
$k \in \mathbb{N}$, both $1 : \mathrm{DirichletCharacter}\ \mathbb{Z}_p\ N$ and
$\omega_p^{2k} : \mathrm{DirichletCharacter}\ \mathbb{Z}_p\ p$ are even and not odd, and for
the coordinate-swap involution $c(x, y) = (y, x)$ on $\mathbb{Z}_p \times \mathbb{Z}_p$, the
nonzero symmetric element $(1, 1)$ satisfies $e^+(1, 1) = (1, 1)$ while $e^-(1, 1) = (0, 0)$. -/
theorem even_dirichlet_and_swap_minusProjector_sharpness
    (p : ℕ) [hp : Fact p.Prime] (hodd_p : p ≠ 2) (N k : ℕ) :
    have h2_ndvd : ¬ p ∣ 2 := fun hdvd ↦
      hodd_p ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)
    have h2_unit : IsUnit (2 : ℤ_[p]) :=
      isUnit_natCast_padicInt_of_not_dvd (n := 2) h2_ndvd
    let swapMap : (ℤ_[p] × ℤ_[p]) →ₗ[ℤ_[p]] (ℤ_[p] × ℤ_[p]) :=
      LinearEquiv.prodComm ℤ_[p] ℤ_[p] ℤ_[p]
    (1 : DirichletCharacter ℤ_[p] N).Even ∧
      ¬ ((Iwasawa.teichmullerChar p) ^ (2 * k)).Odd ∧
      ((1 : ℤ_[p]), (1 : ℤ_[p])) ≠ (0, 0) ∧
      plusProjector h2_unit swapMap (1, 1) = (1, 1) ∧
      minusProjector h2_unit swapMap (1, 1) = (0, 0) := by
  intro h2_ndvd h2_unit swapMap
  have h2_ne : NeZero (2 : ℤ_[p]) := ⟨h2_unit.ne_zero⟩
  have heven_pow : ((Iwasawa.teichmullerChar p) ^ (2 * k)).Even :=
    Iwasawa.even_teichmullerChar_pow hodd_p (even_two_mul k)
  have hswap_one : swapMap (1, 1) = (1, 1) := rfl
  have hplus : plusProjector h2_unit swapMap (1, 1) = (1, 1) := by
    rw [plusProjector_apply, hswap_one, ← two_smul ℤ_[p], smul_smul,
      IsUnit.val_inv_mul h2_unit, one_smul]
  have hminus : minusProjector h2_unit swapMap (1, 1) = (0, 0) := by
    rw [minusProjector_apply, hswap_one, sub_self, smul_zero]
    rfl
  refine ⟨DirichletCharacter.even_one, heven_pow.not_odd, ?_, hplus, hminus⟩
  intro h0
  exact one_ne_zero (Prod.mk.inj h0).1

end QuadCharactersAndOneSidedSharpness

end Iwasawa.CharacteristicClassnumberMatch
