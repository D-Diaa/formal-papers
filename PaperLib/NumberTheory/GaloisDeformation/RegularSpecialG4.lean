module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vertical Specialization Control in Regular Weights for Ordinary Genus-Two Families

Hida's coherent-sheaf ordinary control formalism and Pilloni's Igusa-tower vertical specialization
control theorem in dominant regular algebraic weights $k_1 \ge k_2 \ge 4$ for $\mathrm{GSp}_4$:
1. Regular weights $4 \le k_2 \le k_1$, Hasse shifts $(k_1 + m(p - 1), k_2 + m(p - 1))$, Serre
   stabilization, and ordinary mod-$(p^r, \mathrm{Ha}^m)$ Igusa-section lifting sequences.
2. Commuting diamond Koszul operators $(u_1, u_2)$, regular Koszul $H_1$-exactness, and discrete
   and compact cuspidal vertical specialization control.
3. Faithful Hecke–cusp-form pairings, big Hecke specialization, classical ordinary eigenform
   lifting, and degree-$4$ spinor Euler polynomials.
4. Closed ground realizations over $\mathbb{Q}$, $\mathbb{Z}$, and $\mathbb{Z}/25\mathbb{Z}$, plus
   four hypothesis-sharpness counterexamples ($k_2 = 3$, boundary torsion, zero-divisors, $p = 2$).

## Main declarations

- `SiegelWeight`, `instInhabitedWeight`, `symRank`, `canonicalExcess`, `spinorShift`, `hasseStep`,
  `hasseShift`, `IsDominant`, `IsRegular`, `IsEvenWeight`, `IsSerreChamber`, `serreLiftExp`
- `IsOrdProjector`, `ordSubmod`, `HasseLiftSeq`, `IsExactHasse`, `IsOrdHasse`, `ordRedHom`,
  `ordConnHom`, `exact_ordRedHom_ordConnHom`, `ordRedEquiv`, `ordRedHom_coker_card_dvd`
- `diamondDisp`, `KoszulPair`, `koszulFirst`, `koszulSecond`, `IsCommKoszul`, `IsRegularKoszul`,
  `koszulKernel`, `koszulImage`, `koszulRel`, `koszulAug`, `exact_koszulRel_koszulAug_of_regular`
- `DiscreteControl`, `IsCompatDiscrete`, `IsExactDiscrete`, `discreteSpec`, `discreteSpecEquiv`,
  `discreteSpec_coker_card_dvd`, `CompactControl`, `IsFactorCompact`, `compactSpec`,
  `IsExactCompact`, `compactSpecEquiv`, `compactSpec_ker_card_dvd`, `compactSpec_coker_card_dvd`
- `HeckePairing`, `IsHeckeEquiv`, `IsFaithfulHecke`, `IsPerfectHecke`, `IsNormEigenform`,
  `eigenAlgHom`, `HeckeSpec`, `IsAdjointSpec`, `heckeSpecEquiv`, `algSpec_injective_of_torsion`,
  `algSpec_coker_annihilated`, `algSpec_ker_card_dvd`, `familyEigenHom`, `lift_classical_eigenform`,
  `spinorPoly`, `spinorPoly_familyEigenHom`
- `weightFour`, `weightSixFour`, `weightTwelveEight`, `hasseGround`, `koszulRegGround`,
  `koszulEigenGround`, `discreteGround`, `compactGround`, `heckePairGround`, `eigenformGround`,
  `heckeSpecGround`, `weightThree`, `lowWeightControl`, `eisensteinControl`, `torsionKoszul`,
  `sharpness_lowWeight_obstruction`, `sharpness_eisenstein_cusp`, `sharpness_zerodivisor_koszul`,
  `sharpness_evenPrime_parity`

## Source correspondence

- H. Hida (2002), *Control theorems of coherent sheaves on Shimura varieties of PEL type*,
  J. Inst. Math. Jussieu **1**, 1–76, Thm. 1.1, and *Amer. J. Math.* **124**, 169–209, Thm. 1.1.
- V. Pilloni (2012), *Sur la théorie de Hida pour le groupe $\mathrm{GSp}_{2g}$*,
  Bull. Soc. Math. France **140**, 335–400, Theorem 1.1.
-/

@[expose] public section
namespace NumberTheory.GaloisDeformation.RegularSpecialG4
/-! ### 1. Dominant Regular Algebraic Weights and Hasse-Invariant Multiplication Sequences -/
section SiegelWeights
/-- Algebraic weight pair $(k_1, k_2)$ for $\omega^{(k_1, k_2)}$ on the Siegel threefold
(Siegel Algebraic Weights and Hasse Shifts). -/
structure SiegelWeight where
  /-- Highest symmetric-power coordinate $k_1$ of the genus-two algebraic weight. -/
  k1 : ℕ
  /-- Determinant-twist coordinate $k_2$ of the genus-two algebraic weight. -/
  k2 : ℕ
/-- Canonical regular parallel basepoint $(4, 4)$ on `SiegelWeight`. -/
scoped instance instInhabitedWeight : Inhabited SiegelWeight := ⟨⟨4, 4⟩⟩
/-- First coordinate of the canonical regular basepoint `(default : SiegelWeight)`. -/
@[scoped simp]
theorem default_k1 : (default : SiegelWeight).k1 = 4 := rfl
/-- Second coordinate of the canonical regular basepoint `(default : SiegelWeight)`. -/
@[scoped simp]
theorem default_k2 : (default : SiegelWeight).k2 = 4 := rfl
/-- Fiber rank $k_1 - k_2 + 1$ of $\mathrm{Sym}^{k_1 - k_2}(\omega)$ when $k_2 \le k_1$. -/
def symRank (w : SiegelWeight) : ℕ :=
  if w.k2 ≤ w.k1 then w.k1 - w.k2 + 1 else 0
/-- Signed determinant excess $k_2 - 3 \in \mathbb{Z}$ above canonical weight $(3, 3)$. -/
def canonicalExcess (w : SiegelWeight) : ℤ := (w.k2 : ℤ) - 3
/-- Motivic spinor Hodge–Tate shift $k_1 + k_2 - 3 \in \mathbb{Z}$ in weight $(k_1, k_2)$. -/
def spinorShift (w : SiegelWeight) : ℤ := (w.k1 : ℤ) + (w.k2 : ℤ) - 3
/-- Scalar Hasse-invariant parallel weight increment $p - 1$ for $p \ge 1$, guarded at $p = 0$. -/
def hasseStep (p : ℕ) : ℕ := if 1 ≤ p then p - 1 else 0
/-- Shifted weight $(k_1 + m(p - 1), k_2 + m(p - 1))$ under multiplication by $\mathrm{Ha}^m$. -/
def hasseShift (p m : ℕ) (w : SiegelWeight) : SiegelWeight :=
  ⟨w.k1 + m * hasseStep p, w.k2 + m * hasseStep p⟩
/-- Dominance condition $k_2 \le k_1$ on genus-two weights
(Regular Weight Predicates and Serre Chamber). -/
def IsDominant (w : SiegelWeight) : Prop := w.k2 ≤ w.k1
/-- Strict cohomological regularity $4 \le k_2 \le k_1$ above the canonical threshold $3$. -/
def IsRegular (w : SiegelWeight) : Prop := 4 ≤ w.k2 ∧ w.k2 ≤ w.k1
/-- Componentwise evenness $2 \mid k_1 \wedge 2 \mid k_2$ under odd-prime Hasse shifts. -/
def IsEvenWeight (w : SiegelWeight) : Prop := Even w.k1 ∧ Even w.k2
/-- Baily–Borel Serre-vanishing chamber $4 \le k_0 \le k_2 \le k_1$ above threshold $k_0 \ge 4$. -/
def IsSerreChamber (k0 : ℕ) (w : SiegelWeight) : Prop :=
  4 ≤ k0 ∧ k0 ≤ w.k2 ∧ w.k2 ≤ w.k1
/-- Minimal Hasse exponent $k_0 - k_2$ pushing a weight into the $k_0$-Serre chamber. -/
def serreLiftExp (k0 : ℕ) (w : SiegelWeight) : ℕ :=
  if w.k2 ≤ k0 then k0 - w.k2 else 0
/-- Zero Hasse multiplication leaves every `SiegelWeight` unchanged. -/
@[scoped simp]
theorem hasseShift_zero (p : ℕ) (w : SiegelWeight) : hasseShift p 0 w = w := by
  cases w
  simp [hasseShift]
/-- Iterated Hasse shifts compose additively in the exponent $m + n$
(Weight Invariants Under Hasse Shifts). -/
theorem hasseShift_add (p m n : ℕ) (w : SiegelWeight) :
    hasseShift p (m + n) w = hasseShift p n (hasseShift p m w) := by
  cases w
  simp only [hasseShift, SiegelWeight.mk.injEq]
  exact ⟨by ring, by ring⟩
/-- Regular weights $4 \le k_2 \le k_1$ are dominant with positive excess, positive rank, and
spinor shift at least $5$. -/
theorem regular_weight_invariants {w : SiegelWeight} (hw : IsRegular w) :
    IsDominant w ∧ 1 ≤ canonicalExcess w ∧ 1 ≤ symRank w ∧ 5 ≤ spinorShift w := by
  rcases hw with ⟨hk2, hk12⟩
  refine ⟨hk12, ?_, ?_, ?_⟩
  · dsimp [canonicalExcess]
    omega
  · simp only [symRank, hk12, ↓reduceIte]
    omega
  · dsimp [spinorShift]
    omega
/-- Multiplying by $\mathrm{Ha}^m$ preserves both dominance and `symRank`. -/
theorem symRank_hasseShift (p m : ℕ) {w : SiegelWeight} (hdom : IsDominant w) :
    IsDominant (hasseShift p m w) ∧ symRank (hasseShift p m w) = symRank w := by
  have hdom1 : w.k2 ≤ w.k1 := hdom
  have hdom' : (hasseShift p m w).k2 ≤ (hasseShift p m w).k1 := by
    dsimp [hasseShift]
    omega
  refine ⟨hdom', ?_⟩
  have hd2 : w.k2 + m * hasseStep p ≤ w.k1 + m * hasseStep p := hdom'
  simp only [symRank, hasseShift, hd2, hdom1, ↓reduceIte]
  omega
/-- Hasse multiplication preserves strict regularity $4 \le k_2 \le k_1$. -/
theorem isRegular_hasseShift (p m : ℕ) {w : SiegelWeight} (hw : IsRegular w) :
    IsRegular (hasseShift p m w) := by
  rcases hw with ⟨hk2, hk12⟩
  dsimp [IsRegular, hasseShift]
  omega
/-- At every odd prime $p$, $\mathrm{Ha}^m$ preserves `IsEvenWeight` for all $m \in \mathbb{N}$. -/
theorem isEvenWeight_hasseShift {p : ℕ} (hp : Odd p) (m : ℕ) {w : SiegelWeight}
    (he : IsEvenWeight w) : IsEvenWeight (hasseShift p m w) := by
  rcases hp with ⟨r, rfl⟩
  rcases he with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hr1 : 1 ≤ 2 * r + 1 := by omega
  have hstep : hasseStep (2 * r + 1) = 2 * r := by
    simp only [hasseStep, hr1, ↓reduceIte]
    omega
  refine ⟨⟨a + m * r, ?_⟩, ⟨b + m * r, ?_⟩⟩
  · dsimp [hasseShift]
    rw [ha, hstep]
    ring
  · dsimp [hasseShift]
    rw [hb, hstep]
    ring
/-- For $p \ge 2$, $k_0 \ge 4$, and dominant $w$, `serreLiftExp k0 w` shifts $w$ into
`IsSerreChamber k0` (Serre Chamber Stabilization by Hasse Powers). -/
theorem isSerreChamber_serreLiftExp {p : ℕ} (hp : 2 ≤ p) {k0 : ℕ} (hk0 : 4 ≤ k0)
    {w : SiegelWeight} (hdom : IsDominant w) :
    1 ≤ hasseStep p ∧ IsSerreChamber k0 (hasseShift p (serreLiftExp k0 w) w) := by
  have hdom1 : w.k2 ≤ w.k1 := hdom
  have hp1 : 1 ≤ p := by omega
  have hstep : 1 ≤ hasseStep p := by
    simp only [hasseStep, hp1, ↓reduceIte]
    omega
  refine ⟨hstep, hk0, ?_, ?_⟩
  · dsimp [hasseShift, serreLiftExp]
    split_ifs with hle
    · have hmul : k0 - w.k2 ≤ (k0 - w.k2) * hasseStep p := Nat.le_mul_of_pos_right _ hstep
      omega
    · omega
  · dsimp [hasseShift]
    omega
end SiegelWeights

section HasseLiftSequence
variable {R M S₀ Sₘ Qₘ H₁ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup S₀] [AddCommGroup Sₘ] [AddCommGroup Qₘ] [AddCommGroup H₁]
  [Module R S₀] [Module R Sₘ] [Module R Qₘ] [Module R H₁]
/-- Idempotence $e \circ e = e$ for Hida's ordinary projector on an $R$-module $M$
(Ordinary Hasse Lifting Exact Sequence). -/
def IsOrdProjector (e : M →ₗ[R] M) : Prop := e.comp e = e
/-- Ordinary submodule $e_{\mathrm{ord}}(M) = \mathrm{im}(e) \le M$ cut out by $e : M \toₗ[R] M$. -/
def ordSubmod (e : M →ₗ[R] M) : Submodule R M := LinearMap.range e
/-- Under `IsOrdProjector e`, $x \in \mathrm{ordSubmod}\ e \iff e(x) = x$. -/
theorem mem_ordSubmod_iff_fixed {e : M →ₗ[R] M} (he : IsOrdProjector e) (x : M) :
    x ∈ ordSubmod e ↔ e x = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ LinearMap.congr_fun he y, fun hx ↦ ⟨x, hx⟩⟩
/-- Applying an idempotent ordinary projector to $x \in \mathrm{ordSubmod}\ e$ fixes $x$. -/
@[scoped simp]
theorem ordProjector_apply_coe {e : M →ₗ[R] M} (he : IsOrdProjector e) (x : ordSubmod e) :
    e x.1 = x.1 :=
  (mem_ordSubmod_iff_fixed he x.1).mp x.2
variable (R S₀ Sₘ Qₘ H₁) in
/-- Mod-$p^r$ Hasse multiplication sequence $0 \to S_0 \to S_m \to Q_m \to H_1$ with ordinary
operators on each term. -/
structure HasseLiftSeq where
  /-- Multiplication by $\mathrm{Ha}^m$ from base sections $S_0$ to shifted sections $S_m$. -/
  mulHa : S₀ →ₗ[R] Sₘ
  /-- Restriction map from shifted global sections $S_m$ to Igusa-divisor sections $Q_m$. -/
  redIgusa : Sₘ →ₗ[R] Qₘ
  /-- Connecting coboundary $\delta : Q_m \to H_1$ into first cuspidal sheaf cohomology. -/
  connHom : Qₘ →ₗ[R] H₁
  /-- Ordinary operator on base-weight cuspidal sections $S_0$. -/
  ordBase : S₀ →ₗ[R] S₀
  /-- Ordinary operator on Hasse-shifted cuspidal sections $S_m$. -/
  ordShift : Sₘ →ₗ[R] Sₘ
  /-- Ordinary operator on Igusa-locus sections $Q_m$. -/
  ordIgusa : Qₘ →ₗ[R] Qₘ
  /-- Ordinary operator on first cuspidal cohomology $H_1$. -/
  ordObstr : H₁ →ₗ[R] H₁
/-- Injectivity of multiplication by $\mathrm{Ha}^m$ and exactness at $S_m$ and $Q_m$. -/
def IsExactHasse (E : HasseLiftSeq R S₀ Sₘ Qₘ H₁) : Prop :=
  Function.Injective E.mulHa ∧ Function.Exact E.mulHa E.redIgusa ∧
    Function.Exact E.redIgusa E.connHom
/-- Equivariance of `HasseLiftSeq` under the ordinary operators on all four terms. -/
def IsOrdHasse (E : HasseLiftSeq R S₀ Sₘ Qₘ H₁) : Prop :=
  E.mulHa.comp E.ordBase = E.ordShift.comp E.mulHa ∧
    E.redIgusa.comp E.ordShift = E.ordIgusa.comp E.redIgusa ∧
    E.connHom.comp E.ordIgusa = E.ordObstr.comp E.connHom
/-- Restricted $R$-linear map $e_{\mathrm{ord}} S_m \to e_{\mathrm{ord}} Q_m$ to ordinary Igusa
sections. -/
def ordRedHom (E : HasseLiftSeq R S₀ Sₘ Qₘ H₁)
    (heq : E.redIgusa.comp E.ordShift = E.ordIgusa.comp E.redIgusa) :
    ordSubmod E.ordShift →ₗ[R] ordSubmod E.ordIgusa where
  toFun s := ⟨E.redIgusa s.1, by
    rcases s.2 with ⟨x, hx⟩
    refine ⟨E.redIgusa x, ?_⟩
    have hcon := LinearMap.congr_fun heq x
    dsimp at hcon
    rw [← hx, hcon]⟩
  map_add' s t := Subtype.ext (map_add E.redIgusa s.1 t.1)
  map_smul' r s := Subtype.ext (map_smul E.redIgusa r s.1)
/-- Restricted $R$-linear ordinary coboundary $\delta_{\mathrm{ord}} : e_{\mathrm{ord}} Q_m \to
e_{\mathrm{ord}} H_1$. -/
def ordConnHom (E : HasseLiftSeq R S₀ Sₘ Qₘ H₁)
    (hc : E.connHom.comp E.ordIgusa = E.ordObstr.comp E.connHom) :
    ordSubmod E.ordIgusa →ₗ[R] ordSubmod E.ordObstr where
  toFun q := ⟨E.connHom q.1, by
    rcases q.2 with ⟨y, hy⟩
    refine ⟨E.connHom y, ?_⟩
    have hcon := LinearMap.congr_fun hc y
    dsimp at hcon
    rw [← hy, ← hcon]⟩
  map_add' q₁ q₂ := Subtype.ext (map_add E.connHom q₁.1 q₂.1)
  map_smul' r q := Subtype.ext (map_smul E.connHom r q.1)
/-- Exactness of the $e_{\mathrm{ord}}$-projected Hasse sequence at ordinary Igusa sections
(Ordinary Igusa Section Lifting). -/
theorem exact_ordRedHom_ordConnHom (E : HasseLiftSeq R S₀ Sₘ Qₘ H₁)
    (hex : IsExactHasse E) (hord : IsOrdHasse E) (hpQ : IsOrdProjector E.ordIgusa) :
    Function.Exact (ordRedHom E hord.2.1) (ordConnHom E hord.2.2) := by
  intro q
  constructor
  · intro hker
    obtain ⟨s0, hs0⟩ := (hex.2.2 q.1).mp (congrArg Subtype.val hker)
    refine ⟨⟨E.ordShift s0, ⟨s0, rfl⟩⟩, Subtype.ext ?_⟩
    have hcon := LinearMap.congr_fun hord.2.1 s0
    dsimp [ordRedHom] at hcon ⊢
    rw [hcon, hs0, ordProjector_apply_coe hpQ q]
  · rintro ⟨s, hsq⟩
    rw [← hsq]
    exact Subtype.ext ((hex.2.2 (E.redIgusa s.1)).mpr ⟨s.1, rfl⟩)
/-- Surjectivity of `ordRedHom` onto `ordSubmod E.ordIgusa` when `E.ordObstr ∘ E.connHom = 0`. -/
theorem ordRedHom_surjective_of_obstr_zero (E : HasseLiftSeq R S₀ Sₘ Qₘ H₁)
    (hex : IsExactHasse E) (hord : IsOrdHasse E) (hpQ : IsOrdProjector E.ordIgusa)
    (hvan : E.ordObstr.comp E.connHom = 0) :
    Function.Surjective (ordRedHom E hord.2.1) := by
  intro q
  apply (exact_ordRedHom_ordConnHom E hex hord hpQ q).mp
  ext
  rcases q.2 with ⟨y, hy⟩
  change E.connHom q.1 = 0
  have hcon := LinearMap.congr_fun hord.2.2 y
  have hz := LinearMap.congr_fun hvan y
  dsimp at hcon hz
  rw [← hy, hcon, hz]
/-- Canonical $R$-linear isomorphism lifting ordinary mod-$p^r$ Igusa sections when ordinary $H^1$
obstruction vanishes. -/
noncomputable def ordRedEquiv (E : HasseLiftSeq R S₀ Sₘ Qₘ H₁)
    (hex : IsExactHasse E) (hord : IsOrdHasse E) (hpQ : IsOrdProjector E.ordIgusa)
    (hvan : E.ordObstr.comp E.connHom = 0) :
    (ordSubmod E.ordShift ⧸ LinearMap.ker (ordRedHom E hord.2.1)) ≃ₗ[R]
      ordSubmod E.ordIgusa :=
  (LinearMap.quotKerEquivRange (ordRedHom E hord.2.1)).trans
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr
      (ordRedHom_surjective_of_obstr_zero E hex hord hpQ hvan)))
/-- Finite cokernel cardinality divisibility of `ordRedHom` under finite ordinary $H^1$ torsion. -/
theorem ordRedHom_coker_card_dvd (E : HasseLiftSeq R S₀ Sₘ Qₘ H₁)
    (hex : IsExactHasse E) (hord : IsOrdHasse E) (hpQ : IsOrdProjector E.ordIgusa)
    [Finite (ordSubmod E.ordObstr)] :
    0 < Nat.card (ordSubmod E.ordObstr) ∧
      Nat.card (ordSubmod E.ordIgusa ⧸ LinearMap.range (ordRedHom E hord.2.1)) ∣
        Nat.card (ordSubmod E.ordObstr) := by
  refine ⟨Nat.card_pos, ?_⟩
  have hle : LinearMap.range (ordRedHom E hord.2.1) ≤ LinearMap.ker (ordConnHom E hord.2.2) :=
    fun q hq ↦ (exact_ordRedHom_ordConnHom E hex hord hpQ q).mpr hq
  let desc := Submodule.liftQ (LinearMap.range (ordRedHom E hord.2.1)) (ordConnHom E hord.2.2) hle
  have hinj : Function.Injective desc := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((exact_ordRedHom_ordConnHom E hex hord hpQ q).mp hx)
  exact AddSubgroup.card_dvd_of_injective desc.toAddMonoidHom hinj
end HasseLiftSequence

/-! ### 2. Koszul Weight Specialization and Baily–Borel Vertical Control -/

section KoszulResolution
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Diamond weight-specialization displacement $u = T - \alpha \colon M \toₗ[R] M$
(Two-Variable Koszul Specialization Complex). -/
def diamondDisp (T : M →ₗ[R] M) (α : R) : M →ₗ[R] M where
  toFun x := T x - α • x
  map_add' x y := by rw [map_add, smul_add, sub_add_sub_comm]
  map_smul' r x := by
    dsimp
    rw [map_smul, smul_sub, smul_comm]
/-- Pointwise evaluation of `diamondDisp T α` at $x \in M$. -/
@[scoped simp]
theorem diamondDisp_apply (T : M →ₗ[R] M) (α : R) (x : M) : diamondDisp T α x = T x - α • x := rfl
/-- Kernel membership for `diamondDisp T α`: $x \in \ker(T - \alpha) \iff T(x) = \alpha \cdot x$. -/
theorem mem_ker_diamondDisp_iff (T : M →ₗ[R] M) (α : R) (x : M) :
    x ∈ LinearMap.ker (diamondDisp T α) ↔ T x = α • x := by
  rw [LinearMap.mem_ker, diamondDisp_apply, sub_eq_zero]
variable (R M) in
/-- Two-variable torus action $(T_1, T_2)$ and specialization point $(\alpha_1, \alpha_2) \in R^2$
on a Hida module $M$. -/
structure KoszulPair where
  /-- First diamond torus operator $T_1 : M \toₗ[R] M$. -/
  act1 : M →ₗ[R] M
  /-- Second diamond torus operator $T_2 : M \toₗ[R] M$. -/
  act2 : M →ₗ[R] M
  /-- First specialized algebraic weight eigenvalue $\alpha_1 \in R$. -/
  eig1 : R
  /-- Second specialized algebraic weight eigenvalue $\alpha_2 \in R$. -/
  eig2 : R
/-- First Koszul specialization operator $u_1 = T_1 - \alpha_1 : M \toₗ[R] M$. -/
def koszulFirst (K : KoszulPair R M) : M →ₗ[R] M := diamondDisp K.act1 K.eig1
/-- Second Koszul specialization operator $u_2 = T_2 - \alpha_2 : M \toₗ[R] M$. -/
def koszulSecond (K : KoszulPair R M) : M →ₗ[R] M := diamondDisp K.act2 K.eig2
/-- Commutativity $T_1 \circ T_2 = T_2 \circ T_1$ of the genus-two torus action on $M$. -/
def IsCommKoszul (K : KoszulPair R M) : Prop := K.act1.comp K.act2 = K.act2.comp K.act1
/-- Regular-sequence condition for $(u_1, u_2)$ on $M$, reflecting $\Lambda_2$-freeness of
$e_{\mathrm{ord}}$-cuspidal families. -/
def IsRegularKoszul (K : KoszulPair R M) : Prop :=
  Function.Injective (koszulFirst K) ∧
    ∀ x : M, koszulSecond K x ∈ LinearMap.range (koszulFirst K) →
      x ∈ LinearMap.range (koszulFirst K)
/-- Simultaneous $[u_1, u_2]$-torsion submodule $M[u_1, u_2] = \ker(u_1) \cap \ker(u_2)$. -/
def koszulKernel (K : KoszulPair R M) : Submodule R M :=
  LinearMap.ker (koszulFirst K) ⊓ LinearMap.ker (koszulSecond K)
/-- Joint specialization image $(u_1, u_2) M = u_1(M) + u_2(M)$ for compact coinvariants. -/
def koszulImage (K : KoszulPair R M) : Submodule R M :=
  LinearMap.range (koszulFirst K) ⊔ LinearMap.range (koszulSecond K)
/-- Degree-$2$ Koszul relation differential $M \toₗ[R] M \times M$, $z \mapsto (u_2 z, -u_1 z)$. -/
def koszulRel (K : KoszulPair R M) : M →ₗ[R] M × M :=
  (koszulSecond K).prod (-koszulFirst K)
/-- Degree-$1$ Koszul augmentation differential $M \times M \toₗ[R] M$,
$(y_1, y_2) \mapsto u_1 y_1 + u_2 y_2$. -/
def koszulAug (K : KoszulPair R M) : M × M →ₗ[R] M :=
  (koszulFirst K).coprod (koszulSecond K)
/-- Eigencharacter characterization $x \in M[u_1, u_2] \iff T_1 x = \alpha_1 x \wedge T_2 x =
\alpha_2 x$. -/
@[scoped simp]
theorem mem_koszulKernel_iff (K : KoszulPair R M) (x : M) :
    x ∈ koszulKernel K ↔ K.act1 x = K.eig1 • x ∧ K.act2 x = K.eig2 • x := by
  rw [koszulKernel, Submodule.mem_inf, koszulFirst, koszulSecond,
    mem_ker_diamondDisp_iff, mem_ker_diamondDisp_iff]
/-- Under `IsCommKoszul K`, the specialization operators $u_1$ and $u_2$ commute. -/
theorem koszulFirst_comp_koszulSecond {K : KoszulPair R M} (hcomm : IsCommKoszul K) :
    (koszulFirst K).comp (koszulSecond K) = (koszulSecond K).comp (koszulFirst K) := by
  ext x
  have h12 := LinearMap.congr_fun hcomm x
  dsimp [koszulFirst, koszulSecond] at h12 ⊢
  rw [map_sub, map_sub, map_smul, map_smul, h12, smul_sub, smul_sub, smul_comm]
  abel
/-- Range of `koszulAug K` equals `koszulImage K`, and `(koszulAug K) ∘ (koszulRel K) = 0`
(Exactness of the Koszul Weight Resolution). -/
theorem koszulAug_range_and_complex {K : KoszulPair R M} (hcomm : IsCommKoszul K) :
    LinearMap.range (koszulAug K) = koszulImage K ∧
      (koszulAug K).comp (koszulRel K) = 0 := by
  refine ⟨LinearMap.range_coprod _ _, ?_⟩
  ext z
  have h12 := LinearMap.congr_fun (koszulFirst_comp_koszulSecond hcomm) z
  dsimp [koszulAug, koszulRel] at h12 ⊢
  rw [map_neg, h12, add_neg_cancel]
/-- On an $e_{\mathrm{ord}}$-regular module, `koszulRel K` is injective and exactness holds at
$M \times M$ ($H_1(K_\bullet(u_1, u_2)) = 0$). -/
theorem exact_koszulRel_koszulAug_of_regular {K : KoszulPair R M} (hcomm : IsCommKoszul K)
    (hreg : IsRegularKoszul K) :
    Function.Injective (koszulRel K) ∧ Function.Exact (koszulRel K) (koszulAug K) := by
  refine ⟨fun x y hxy ↦ hreg.1 (neg_inj.mp (congrArg Prod.snd hxy)), ?_⟩
  rintro ⟨y1, y2⟩
  constructor
  · intro hker
    change koszulFirst K y1 + koszulSecond K y2 = 0 at hker
    have hy2_img : koszulSecond K y2 ∈ LinearMap.range (koszulFirst K) := by
      refine ⟨-y1, ?_⟩
      rw [map_neg, neg_eq_iff_add_eq_zero]
      exact hker
    obtain ⟨w, hw⟩ := hreg.2 y2 hy2_img
    refine ⟨-w, Prod.ext ?_ ?_⟩
    · change koszulSecond K (-w) = y1
      apply hreg.1
      have h12 := LinearMap.congr_fun (koszulFirst_comp_koszulSecond hcomm) w
      dsimp at h12
      rw [map_neg, map_neg, h12, hw, neg_eq_iff_add_eq_zero, add_comm]
      exact hker
    · change -koszulFirst K (-w) = y2
      rw [map_neg, neg_neg, hw]
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact LinearMap.congr_fun (koszulAug_range_and_complex hcomm).2 z
end KoszulResolution

section VerticalControl
variable {R Vw Vm Vfam H1a H1b Mfam Mwt Ktor Cobstr : Type*} [CommRing R]
  [AddCommGroup Vw] [AddCommGroup Vm] [AddCommGroup Vfam] [AddCommGroup H1a] [AddCommGroup H1b]
  [Module R Vw] [Module R Vm] [Module R Vfam] [Module R H1a] [Module R H1b]
  [AddCommGroup Mfam] [AddCommGroup Mwt] [AddCommGroup Ktor] [AddCommGroup Cobstr]
  [Module R Mfam] [Module R Mwt] [Module R Ktor] [Module R Cobstr]
variable (R Vw Vm Vfam H1a H1b) in
/-- Two-step discrete specialization diagram $V_w \to V_{\mathrm{mid}} \to V_{\mathrm{fam}}$ with
ordinary $H^1$ coboundaries (Discrete Cuspidal Vertical Control). -/
structure DiscreteControl where
  /-- Two-variable Koszul specialization pair on $V_{\mathrm{fam}}$. -/
  koszul : KoszulPair R Vfam
  /-- Second diamond torus operator restricted to the hyperplane slice $V_{\mathrm{mid}}$. -/
  midAct : Vm →ₗ[R] Vm
  /-- First specialization inclusion $\iota_1 : V_{\mathrm{mid}} \to V_{\mathrm{fam}}$. -/
  step1In : Vm →ₗ[R] Vfam
  /-- First connecting coboundary $\delta_1 : \ker(u_1) \to H_{1a}$. -/
  step1Obstr : LinearMap.ker (koszulFirst koszul) →ₗ[R] H1a
  /-- Second specialization inclusion $\iota_2 : V_w \to V_{\mathrm{mid}}$. -/
  step2In : Vw →ₗ[R] Vm
  /-- Second connecting coboundary $\delta_2 : \ker(u_2|_{V_m}) \to H_{1b}$. -/
  step2Obstr : LinearMap.ker (diamondDisp midAct koszul.eig2) →ₗ[R] H1b
/-- Torus compatibility of `DiscreteControl` across both specialization steps. -/
def IsCompatDiscrete (D : DiscreteControl R Vw Vm Vfam H1a H1b) : Prop :=
  (∀ m : Vm, koszulFirst D.koszul (D.step1In m) = 0) ∧
    D.step1In.comp D.midAct = D.koszul.act2.comp D.step1In ∧
    (∀ w : Vw, diamondDisp D.midAct D.koszul.eig2 (D.step2In w) = 0)
/-- Exactness of both hyperplane specialization steps in `DiscreteControl`. -/
def IsExactDiscrete (D : DiscreteControl R Vw Vm Vfam H1a H1b) : Prop :=
  Function.Injective D.step1In ∧ Function.Injective D.step2In ∧
    (∀ x : LinearMap.ker (koszulFirst D.koszul),
      D.step1Obstr x = 0 ↔ x.1 ∈ LinearMap.range D.step1In) ∧
    (∀ y : LinearMap.ker (diamondDisp D.midAct D.koszul.eig2),
      D.step2Obstr y = 0 ↔ y.1 ∈ LinearMap.range D.step2In)
/-- Canonical discrete specialization homomorphism $V_w \toₗ[R] V_{\mathrm{fam}}[u_1, u_2]$. -/
def discreteSpec (D : DiscreteControl R Vw Vm Vfam H1a H1b) (hc : IsCompatDiscrete D) :
    Vw →ₗ[R] koszulKernel D.koszul where
  toFun w := ⟨D.step1In (D.step2In w), by
    refine ⟨hc.1 (D.step2In w), ?_⟩
    change koszulSecond D.koszul (D.step1In (D.step2In w)) = 0
    have h2 := hc.2.2 w
    have hint := LinearMap.congr_fun hc.2.1 (D.step2In w)
    dsimp [koszulSecond, diamondDisp] at h2 hint ⊢
    rw [← hint, ← map_smul, ← map_sub, h2, map_zero]⟩
  map_add' w₁ w₂ := by
    ext
    simp
  map_smul' r w := by
    ext
    simp
/-- Injectivity of `discreteSpec` across all weights under `IsExactDiscrete D`. -/
theorem discreteSpec_injective {D : DiscreteControl R Vw Vm Vfam H1a H1b}
    (hc : IsCompatDiscrete D) (hex : IsExactDiscrete D) :
    Function.Injective (discreteSpec D hc) :=
  fun _ _ hw ↦ hex.2.1 (hex.1 (congrArg Subtype.val hw))
/-- Bijectivity of `discreteSpec` when `step1Obstr = 0` and `step2Obstr = 0`
(Exact Bijective Vertical Control in the Serre Chamber). -/
theorem discreteSpec_bijective_of_vanishing {D : DiscreteControl R Vw Vm Vfam H1a H1b}
    (hc : IsCompatDiscrete D) (hex : IsExactDiscrete D) (h1 : D.step1Obstr = 0)
    (h2 : D.step2Obstr = 0) :
    Function.Bijective (discreteSpec D hc) := by
  refine ⟨discreteSpec_injective hc hex, fun v ↦ ?_⟩
  have hv1 : D.step1Obstr ⟨v.1, v.2.1⟩ = 0 := by
    rw [h1]
    rfl
  obtain ⟨m, hm⟩ := (hex.2.2.1 ⟨v.1, v.2.1⟩).mp hv1
  have hm_ker : m ∈ LinearMap.ker (diamondDisp D.midAct D.koszul.eig2) := by
    rw [LinearMap.mem_ker]
    apply hex.1
    rw [map_zero]
    have hint := LinearMap.congr_fun hc.2.1 m
    dsimp [diamondDisp] at hint ⊢
    rw [map_sub, hint, map_smul, hm]
    exact v.2.2
  have hv2 : D.step2Obstr ⟨m, hm_ker⟩ = 0 := by
    rw [h2]
    rfl
  obtain ⟨w, rfl⟩ := (hex.2.2.2 ⟨m, hm_ker⟩).mp hv2
  exact ⟨w, Subtype.ext hm⟩
/-- Canonical $R$-linear isomorphism $V_w \simeqₗ[R] V_{\mathrm{fam}}[u_1, u_2]$ when higher
ordinary cuspidal cohomology vanishes on $X^*$. -/
noncomputable def discreteSpecEquiv {D : DiscreteControl R Vw Vm Vfam H1a H1b}
    (hc : IsCompatDiscrete D) (hex : IsExactDiscrete D) (h1 : D.step1Obstr = 0)
    (h2 : D.step2Obstr = 0) :
    Vw ≃ₗ[R] koszulKernel D.koszul :=
  LinearEquiv.ofBijective (discreteSpec D hc)
    (discreteSpec_bijective_of_vanishing hc hex h1 h2)
omit [Module R H1a] [Module R H1b] in
/-- Private helper: Lagrange multiplicative index divisibility on $C \⧸ p$ along $p \le M_1$. -/
private theorem card_submod_quot_dvd_mul {C : Type*} [AddCommGroup C] [Module R C]
    (p : Submodule R C) (M1 : AddSubgroup C) (hIM : p.toAddSubgroup ≤ M1)
    (f1 : C →+ H1a) (hf1 : ∀ c : C, f1 c = 0 ↔ c ∈ M1)
    (f2 : M1 →+ H1b) (hf2 : ∀ m : M1, f2 m = 0 ↔ m.1 ∈ p.toAddSubgroup) :
    Nat.card (C ⧸ p) ∣ Nat.card H1a * Nat.card H1b := by
  let eQuot : (C ⧸ p) ≃ (C ⧸ p.toAddSubgroup) :=
    { toFun := Quotient.lift (QuotientAddGroup.mk' p.toAddSubgroup) (fun a b hab ↦
        (QuotientAddGroup.eq).mpr (by
          have hmem : a - b ∈ p := (Submodule.quotientRel_def p).mp hab
          have hneg : b - a ∈ p := by simpa using p.neg_mem hmem
          have heq : -a + b = b - a := by abel
          rw [heq]
          exact hneg))
      invFun := Quotient.lift (Submodule.mkQ p) (fun a b hab ↦
        (Submodule.Quotient.eq p).mpr (by
          have hmem : -a + b ∈ p.toAddSubgroup := (QuotientAddGroup.leftRel_apply).mp hab
          have heq : a - b = -(-a + b) := by abel
          rw [heq]
          exact p.neg_mem hmem))
      left_inv := fun q ↦ by
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective p q
        rfl
      right_inv := fun q ↦ by
        obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective p.toAddSubgroup q
        rfl }
  let d1 : (C ⧸ M1) →+ H1a := QuotientAddGroup.lift M1 f1 (fun c hc ↦ (hf1 c).mpr hc)
  have hd1 : Function.Injective d1 := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective M1 q
    exact (QuotientAddGroup.eq_zero_iff c).mpr ((hf1 c).mp hq)
  let I_in_M1 : AddSubgroup M1 := p.toAddSubgroup.comap M1.subtype
  let d2 : (M1 ⧸ I_in_M1) →+ H1b := QuotientAddGroup.lift I_in_M1 f2 (fun m hm ↦ (hf2 m).mpr hm)
  have hd2 : Function.Injective d2 := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective I_in_M1 q
    exact (QuotientAddGroup.eq_zero_iff m).mpr ((hf2 m).mp hq)
  have hrel : p.toAddSubgroup.relIndex M1 * M1.index = p.toAddSubgroup.index :=
    AddSubgroup.relIndex_mul_index hIM
  have hcardI : p.toAddSubgroup.index = Nat.card (C ⧸ p) := (Nat.card_congr eQuot).symm
  have hcardM1 : M1.index = Nat.card (C ⧸ M1) := rfl
  have hcardRel : p.toAddSubgroup.relIndex M1 = Nat.card (M1 ⧸ I_in_M1) := rfl
  rw [hcardI, hcardM1, hcardRel, mul_comm] at hrel
  rw [← hrel]
  exact mul_dvd_mul (AddSubgroup.card_dvd_of_injective d1 hd1)
    (AddSubgroup.card_dvd_of_injective d2 hd2)
/-- In all regular weights $4 \le k_2 \le k_1$ with finite ordinary $H^1$ torsion, the cokernel of
`discreteSpec` has cardinality dividing `Nat.card H1a * Nat.card H1b`
(Finite Kernel and Cokernel Control in Regular Weights). -/
theorem discreteSpec_coker_card_dvd {D : DiscreteControl R Vw Vm Vfam H1a H1b}
    (hc : IsCompatDiscrete D) (hex : IsExactDiscrete D) [Finite H1a] [Finite H1b] :
    0 < Nat.card H1a * Nat.card H1b ∧
      Nat.card (koszulKernel D.koszul ⧸ LinearMap.range (discreteSpec D hc)) ∣
        Nat.card H1a * Nat.card H1b := by
  classical
  refine ⟨Nat.mul_pos Nat.card_pos Nat.card_pos, ?_⟩
  let f1 : koszulKernel D.koszul →+ H1a :=
    { toFun := fun v ↦ D.step1Obstr ⟨v.1, v.2.1⟩
      map_zero' := map_zero D.step1Obstr
      map_add' := fun u v ↦ map_add D.step1Obstr ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩ }
  let M1 : AddSubgroup (koszulKernel D.koszul) := f1.ker
  have hIM : (LinearMap.range (discreteSpec D hc)).toAddSubgroup ≤ M1 := by
    rintro v ⟨w, rfl⟩
    exact (hex.2.2.1 _).mpr ⟨D.step2In w, rfl⟩
  have hpre : ∀ m : M1, ∃ y : LinearMap.ker (diamondDisp D.midAct D.koszul.eig2),
      D.step1In y.1 = m.1.1 := by
    intro m
    obtain ⟨y0, hy0⟩ := (hex.2.2.1 ⟨m.1.1, m.1.2.1⟩).mp m.2
    refine ⟨⟨y0, LinearMap.mem_ker.mpr (hex.1 ?_)⟩, hy0⟩
    rw [map_zero]
    have hint := LinearMap.congr_fun hc.2.1 y0
    dsimp [diamondDisp] at hint ⊢
    rw [map_sub, hint, map_smul, hy0]
    exact m.1.2.2
  let liftY : M1 → LinearMap.ker (diamondDisp D.midAct D.koszul.eig2) :=
    fun m ↦ Classical.choose (hpre m)
  have hliftY : ∀ m : M1, D.step1In (liftY m).1 = m.1.1 := fun m ↦ Classical.choose_spec (hpre m)
  let f2 : M1 →+ H1b :=
    { toFun := fun m ↦ D.step2Obstr (liftY m)
      map_zero' := by
        have hz : liftY 0 = 0 := Subtype.ext (hex.1 (by
          change D.step1In (liftY 0).1 = D.step1In 0
          rw [hliftY, map_zero]
          rfl))
        rw [hz, map_zero]
      map_add' := fun a b ↦ by
        have ha : liftY (a + b) = liftY a + liftY b := Subtype.ext (hex.1 (by
          change D.step1In (liftY (a + b)).1 = D.step1In ((liftY a).1 + (liftY b).1)
          rw [map_add, hliftY, hliftY, hliftY]
          rfl))
        rw [ha, map_add] }
  have hf2 : ∀ m : M1, f2 m = 0 ↔ m.1 ∈ (LinearMap.range (discreteSpec D hc)).toAddSubgroup := by
    intro m
    change D.step2Obstr (liftY m) = 0 ↔ ∃ w : Vw, discreteSpec D hc w = m.1
    rw [hex.2.2.2 (liftY m)]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      refine ⟨w, Subtype.ext ?_⟩
      change D.step1In (D.step2In w) = m.1.1
      rw [hw, hliftY]
    · rintro ⟨w, hw⟩
      refine ⟨w, hex.1 ?_⟩
      rw [hliftY]
      exact congrArg Subtype.val hw
  exact card_submod_quot_dvd_mul (LinearMap.range (discreteSpec D hc)) M1
    hIM f1 (fun _ ↦ Iff.rfl) f2 hf2
variable (R Mfam Mwt Ktor Cobstr) in
/-- Dual compact cuspidal vertical control diagram
$K_{\mathrm{tor}} \to M_{\mathrm{fam}} \⧸ (u_1, u_2) M_{\mathrm{fam}} \to M_{\mathrm{wt}} \to
C_{\mathrm{obstr}}$ (Compact Cuspidal Specialization Control). -/
structure CompactControl where
  /-- Two-variable Koszul specialization pair on the compact Hida family $M_{\mathrm{fam}}$. -/
  koszul : KoszulPair R Mfam
  /-- Pre-quotient specialization map $M_{\mathrm{fam}} \toₗ[R] M_{\mathrm{wt}}$. -/
  rawSpec : Mfam →ₗ[R] Mwt
  /-- Tor-obstruction kernel map $K_{\mathrm{tor}} \toₗ[R] M_{\mathrm{fam}} \⧸ (u_1, u_2)$. -/
  kerIn : Ktor →ₗ[R] Mfam ⧸ koszulImage koszul
  /-- Cohomological $e_{\mathrm{ord}} H^1$ cokernel map into $C_{\mathrm{obstr}}$. -/
  cokerOut : Mwt →ₗ[R] Cobstr
/-- Vanishing of `rawSpec` on $(u_1, u_2) M_{\mathrm{fam}}$ ensuring descent to coinvariants. -/
def IsFactorCompact (C : CompactControl R Mfam Mwt Ktor Cobstr) : Prop :=
  koszulImage C.koszul ≤ LinearMap.ker C.rawSpec
/-- Induced compact specialization $M_{\mathrm{fam}} \⧸ (u_1, u_2) \toₗ[R] M_{\mathrm{wt}}$. -/
def compactSpec (C : CompactControl R Mfam Mwt Ktor Cobstr) (hf : IsFactorCompact C) :
    (Mfam ⧸ koszulImage C.koszul) →ₗ[R] Mwt :=
  Submodule.liftQ (koszulImage C.koszul) C.rawSpec hf
/-- Exactness of the four-term compact vertical control sequence. -/
def IsExactCompact (C : CompactControl R Mfam Mwt Ktor Cobstr) (hf : IsFactorCompact C) : Prop :=
  Function.Exact C.kerIn (compactSpec C hf) ∧ Function.Exact (compactSpec C hf) C.cokerOut
/-- Quotient-element evaluation of `compactSpec C hf`. -/
@[scoped simp]
theorem compactSpec_mk (C : CompactControl R Mfam Mwt Ktor Cobstr) (hf : IsFactorCompact C)
    (x : Mfam) :
    compactSpec C hf (Submodule.Quotient.mk x) = C.rawSpec x := rfl
/-- Bijectivity of `compactSpec` in the Baily–Borel Serre chamber (`kerIn = 0`, `cokerOut = 0`). -/
theorem compactSpec_bijective_of_serre {C : CompactControl R Mfam Mwt Ktor Cobstr}
    (hf : IsFactorCompact C) (hex : IsExactCompact C hf) (hker : C.kerIn = 0)
    (hcok : C.cokerOut = 0) :
    Function.Bijective (compactSpec C hf) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨k, rfl⟩ := (hex.1 q).mp hq
    rw [hker]
    rfl
  · intro m
    apply (hex.2 m).mp
    rw [hcok]
    rfl
/-- Canonical $R$-linear isomorphism $(M_{\mathrm{fam}} \⧸ (u_1, u_2)) \simeqₗ[R] M_{\mathrm{wt}}$
in the Serre-vanishing chamber. -/
noncomputable def compactSpecEquiv {C : CompactControl R Mfam Mwt Ktor Cobstr}
    (hf : IsFactorCompact C) (hex : IsExactCompact C hf) (hker : C.kerIn = 0)
    (hcok : C.cokerOut = 0) :
    (Mfam ⧸ koszulImage C.koszul) ≃ₗ[R] Mwt :=
  LinearEquiv.ofBijective (compactSpec C hf)
    (compactSpec_bijective_of_serre hf hex hker hcok)
/-- Finite kernel cardinality bound `Nat.card (ker compactSpec) ∣ Nat.card Ktor`. -/
theorem compactSpec_ker_card_dvd {C : CompactControl R Mfam Mwt Ktor Cobstr}
    (hf : IsFactorCompact C) (hex : IsExactCompact C hf) [Finite Ktor] :
    0 < Nat.card Ktor ∧ Nat.card (LinearMap.ker (compactSpec C hf)) ∣ Nat.card Ktor := by
  refine ⟨Nat.card_pos, ?_⟩
  let surjMap : Ktor →+ LinearMap.ker (compactSpec C hf) :=
    { toFun := fun k ↦ ⟨C.kerIn k, (hex.1 (C.kerIn k)).mpr ⟨k, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero C.kerIn)
      map_add' := fun a b ↦ Subtype.ext (map_add C.kerIn a b) }
  have hsurj : Function.Surjective surjMap := fun ⟨q, hq⟩ ↦
    let ⟨k, hk⟩ := (hex.1 q).mp hq
    ⟨k, Subtype.ext hk⟩
  exact AddSubgroup.card_dvd_of_surjective hsurj
/-- Finite cokernel cardinality bound `Nat.card (Mwt ⧸ range compactSpec) ∣ Nat.card Cobstr`. -/
theorem compactSpec_coker_card_dvd {C : CompactControl R Mfam Mwt Ktor Cobstr}
    (hf : IsFactorCompact C) (hex : IsExactCompact C hf) [Finite Cobstr] :
    0 < Nat.card Cobstr ∧
      Nat.card (Mwt ⧸ LinearMap.range (compactSpec C hf)) ∣ Nat.card Cobstr := by
  refine ⟨Nat.card_pos, ?_⟩
  have hle : LinearMap.range (compactSpec C hf) ≤ LinearMap.ker C.cokerOut :=
    fun m hm ↦ (hex.2 m).mpr hm
  let desc := Submodule.liftQ (LinearMap.range (compactSpec C hf)) C.cokerOut hle
  have hinj : Function.Injective desc := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((hex.2 m).mp hx)
  exact AddSubgroup.card_dvd_of_injective desc.toAddMonoidHom hinj
end VerticalControl
/-! ### 3. Hecke Algebra Specialization and Spinor Eigenform Lifting -/
section HeckeSpecialization
variable {R T Tbig Twt M Mbase Mwt : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing Tbig] [CommRing Twt] [Algebra R Tbig] [Algebra R Twt]
  [AddCommGroup M] [Module R M] [AddCommGroup Mbase] [AddCommGroup Mwt]
  [Module R Mbase] [Module R Mwt]
variable (R T M) in
/-- Hecke action and Fourier–Jacobi duality pairing between a commutative Hecke $R$-algebra $T$
and cusp forms $M$ (Faithful Hecke Duality and Eigencharacters). -/
structure HeckePairing where
  /-- $R$-linear Hecke endomorphism action $T \toₗ[R] (M \toₗ[R] M)$. -/
  act : T →ₗ[R] (M →ₗ[R] M)
  /-- $R$-bilinear Hecke–cusp-form duality pairing $T \toₗ[R] (M \toₗ[R] R)$. -/
  pair : T →ₗ[R] (M →ₗ[R] R)
/-- Unitality, multiplicativity, and Hecke self-adjointness of `HeckePairing R T M`. -/
def IsHeckeEquiv (P : HeckePairing R T M) : Prop :=
  (∀ m : M, P.act 1 m = m) ∧
    (∀ s t : T, ∀ m : M, P.act (s * t) m = P.act s (P.act t m)) ∧
    (∀ s t : T, ∀ m : M, P.pair (s * t) m = P.pair s (P.act t m))
/-- Left and right nondegeneracy of the Hecke–cusp-form duality pairing. -/
def IsFaithfulHecke (P : HeckePairing R T M) : Prop :=
  (∀ t : T, (∀ m : M, P.pair t m = 0) → t = 0) ∧
    (∀ m : M, (∀ t : T, P.pair t m = 0) → m = 0)
/-- Perfect left Hecke duality $T \xrightarrow{\sim} \mathrm{Hom}_R(M, R)$. -/
def IsPerfectHecke (P : HeckePairing R T M) : Prop := Function.Bijective P.pair
/-- Normalized Hecke eigenform condition $\langle 1, f \rangle = 1$ and
$t \cdot f = \langle t, f \rangle \cdot f$. -/
def IsNormEigenform (P : HeckePairing R T M) (f : M) : Prop :=
  P.pair 1 f = 1 ∧ ∀ t : T, P.act t f = (P.pair t f) • f
/-- Canonical $R$-algebra eigensystem character $\lambda_f : T \toₐ[R] R$, $t \mapsto
\langle t, f \rangle$, of a normalized eigenform $f \in M$. -/
def eigenAlgHom (P : HeckePairing R T M) (heq : IsHeckeEquiv P) (f : M)
    (hf : IsNormEigenform P f) : T →ₐ[R] R where
  toFun t := P.pair t f
  map_one' := hf.1
  map_mul' s t := by rw [heq.2.2 s t f, hf.2 t, map_smul, smul_eq_mul, mul_comm]
  map_zero' := by simp
  map_add' s t := by simp
  commutes' r := by
    change P.pair (algebraMap R T r) f = r
    rw [Algebra.algebraMap_eq_smul_one, P.pair.map_smul, LinearMap.smul_apply, hf.1,
      smul_eq_mul, mul_one]
/-- Evaluation of `eigenAlgHom` on a Hecke operator $t \in T$. -/
@[scoped simp]
theorem eigenAlgHom_apply (P : HeckePairing R T M) (heq : IsHeckeEquiv P) (f : M)
    (hf : IsNormEigenform P f) (t : T) :
    eigenAlgHom P heq f hf t = P.pair t f := rfl
variable (R Tbig Twt Mbase Mwt) in
/-- Big-to-classical Hecke specialization $\rho_{k_1, k_2} : T_{\mathrm{big}} \toₐ[R]
T_{\mathrm{wt}}$ paired with cuspidal inclusion $M_{\mathrm{wt}} \toₗ[R] M_{\mathrm{base}}$
(Big Hecke Algebra Specialization Control). -/
structure HeckeSpec where
  /-- Big Hecke duality pairing on the specialized family module $M_{\mathrm{base}}$. -/
  bigPair : HeckePairing R Tbig Mbase
  /-- Classical weight-$(k_1, k_2)$ Hecke duality pairing on $M_{\mathrm{wt}}$. -/
  wtPair : HeckePairing R Twt Mwt
  /-- $R$-algebra specialization map from $T_{\mathrm{big}}$ to $T_{\mathrm{wt}}$. -/
  algSpec : Tbig →ₐ[R] Twt
  /-- Classical-to-family cuspidal inclusion $M_{\mathrm{wt}} \toₗ[R] M_{\mathrm{base}}$. -/
  formIn : Mwt →ₗ[R] Mbase
/-- Duality adjointness and Hecke equivariance of `HeckeSpec`. -/
def IsAdjointSpec (H : HeckeSpec R Tbig Twt Mbase Mwt) : Prop :=
  (∀ t : Tbig, ∀ m : Mwt, H.wtPair.pair (H.algSpec t) m = H.bigPair.pair t (H.formIn m)) ∧
    (∀ t : Tbig, ∀ m : Mwt, H.formIn (H.wtPair.act (H.algSpec t) m) = H.bigPair.act t (H.formIn m))
/-- In the Serre-vanishing chamber where `formIn` is bijective, `algSpec` is bijective. -/
theorem algSpec_bijective_of_bijective {H : HeckeSpec R Tbig Twt Mbase Mwt}
    (hadj : IsAdjointSpec H) (hperf : IsPerfectHecke H.bigPair)
    (hfaith : IsFaithfulHecke H.wtPair) (hbij : Function.Bijective H.formIn) :
    Function.Bijective H.algSpec := by
  let eForm : Mwt ≃ₗ[R] Mbase := LinearEquiv.ofBijective H.formIn hbij
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ ht
    apply hperf.1
    ext b
    obtain ⟨m, rfl⟩ := hbij.2 b
    rw [← hadj.1 t₁ m, ← hadj.1 t₂ m, ht]
  · intro t₀
    obtain ⟨t, ht⟩ := hperf.2 ((H.wtPair.pair t₀).comp eForm.symm.toLinearMap)
    refine ⟨t, ?_⟩
    rw [← sub_eq_zero]
    apply hfaith.1 (H.algSpec t - t₀)
    intro m
    rw [map_sub, LinearMap.sub_apply, hadj.1 t m, ht]
    dsimp
    have hsymm : eForm.symm (H.formIn m) = m := eForm.symm_apply_apply m
    rw [hsymm, sub_self]
/-- Canonical $R$-algebra isomorphism $T_{\mathrm{big}} \simeqₐ[R] T_{\mathrm{wt}}$ in the
Serre-vanishing chamber. -/
noncomputable def heckeSpecEquiv {H : HeckeSpec R Tbig Twt Mbase Mwt}
    (hadj : IsAdjointSpec H) (hperf : IsPerfectHecke H.bigPair)
    (hfaith : IsFaithfulHecke H.wtPair) (hbij : Function.Bijective H.formIn) :
    Tbig ≃ₐ[R] Twt :=
  AlgEquiv.ofBijective H.algSpec (algSpec_bijective_of_bijective hadj hperf hfaith hbij)
/-- Over a domain $R$, if $c \neq 0$ annihilates $M_{\mathrm{base}} / \mathrm{im}(\iota)$, then
`algSpec` is injective across all regular weights $4 \le k_2 \le k_1$. -/
theorem algSpec_injective_of_torsion [NoZeroDivisors R] {H : HeckeSpec R Tbig Twt Mbase Mwt}
    (hadj : IsAdjointSpec H) (hbig : IsFaithfulHecke H.bigPair) {c : R} (hc : c ≠ 0)
    (hann : ∀ b : Mbase, c • b ∈ LinearMap.range H.formIn) :
    Function.Injective H.algSpec := by
  intro t₁ t₂ ht
  rw [← sub_eq_zero]
  apply hbig.1 (t₁ - t₂)
  intro b
  obtain ⟨m, hm⟩ := hann b
  have hmul : c * H.bigPair.pair (t₁ - t₂) b = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← hm, ← hadj.1 (t₁ - t₂) m, map_sub, ht, sub_self,
      map_zero, LinearMap.zero_apply]
  exact (mul_eq_zero.mp hmul).resolve_left hc
/-- Bounded Hecke cokernel exponent when $c$ kills $M_{\mathrm{base}} / \mathrm{im}(\iota)$. -/
theorem algSpec_coker_annihilated {H : HeckeSpec R Tbig Twt Mbase Mwt}
    (hadj : IsAdjointSpec H) (hperf : IsPerfectHecke H.bigPair)
    (hwt : IsFaithfulHecke H.wtPair) (hinj : Function.Injective H.formIn) {c : R}
    (hann : ∀ b : Mbase, c • b ∈ LinearMap.range H.formIn) (t₀ : Twt) :
    ∃ t : Tbig, H.algSpec t = c • t₀ := by
  classical
  let liftM : Mbase → Mwt := fun b ↦ Classical.choose (hann b)
  have hliftM : ∀ b : Mbase, H.formIn (liftM b) = c • b := fun b ↦ Classical.choose_spec (hann b)
  let linMap : Mbase →ₗ[R] Mwt :=
    { toFun := liftM
      map_add' := fun x y ↦ hinj (by rw [map_add, hliftM, hliftM, hliftM, smul_add])
      map_smul' := fun r x ↦ hinj (by
        dsimp
        rw [map_smul, hliftM, hliftM, smul_comm]) }
  obtain ⟨t, ht⟩ := hperf.2 ((H.wtPair.pair t₀).comp linMap)
  refine ⟨t, ?_⟩
  rw [← sub_eq_zero]
  apply hwt.1 (H.algSpec t - c • t₀)
  intro m
  have hlin_m : linMap (H.formIn m) = c • m := hinj (by
    change H.formIn (liftM (H.formIn m)) = H.formIn (c • m)
    rw [hliftM, map_smul])
  rw [map_sub, LinearMap.sub_apply, hadj.1 t m, ht]
  dsimp
  rw [hlin_m, map_smul, map_smul, LinearMap.smul_apply, sub_self]
/-- Over a finite coefficient ring, `ker algSpec` has cardinality dividing
`Nat.card ((Mbase ⧸ range H.formIn) →ₗ[R] R)`. -/
theorem algSpec_ker_card_dvd {H : HeckeSpec R Tbig Twt Mbase Mwt}
    (hadj : IsAdjointSpec H) (hbig : IsFaithfulHecke H.bigPair)
    [Finite ((Mbase ⧸ LinearMap.range H.formIn) →ₗ[R] R)] :
    0 < Nat.card ((Mbase ⧸ LinearMap.range H.formIn) →ₗ[R] R) ∧
      Nat.card (LinearMap.ker H.algSpec.toLinearMap) ∣
        Nat.card ((Mbase ⧸ LinearMap.range H.formIn) →ₗ[R] R) := by
  refine ⟨Nat.card_pos, ?_⟩
  have hvan : ∀ t : LinearMap.ker H.algSpec.toLinearMap,
      LinearMap.range H.formIn ≤ LinearMap.ker (H.bigPair.pair t.1) := by
    rintro ⟨t, ht⟩ _ ⟨m, rfl⟩
    change H.bigPair.pair t (H.formIn m) = 0
    have htz : H.algSpec t = 0 := ht
    rw [← hadj.1 t m, htz, map_zero, LinearMap.zero_apply]
  let emb : LinearMap.ker H.algSpec.toLinearMap →+
      ((Mbase ⧸ LinearMap.range H.formIn) →ₗ[R] R) :=
    { toFun := fun t ↦ Submodule.liftQ (LinearMap.range H.formIn) (H.bigPair.pair t.1) (hvan t)
      map_zero' := by
        ext b
        exact LinearMap.congr_fun (map_zero H.bigPair.pair) b
      map_add' := fun s t ↦ by
        ext b
        exact LinearMap.congr_fun (map_add H.bigPair.pair s.1 t.1) b }
  have hinj : Function.Injective emb := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨t, ht⟩ hzero
    exact Subtype.ext (hbig.1 t fun b ↦ LinearMap.congr_fun hzero (Submodule.Quotient.mk b))
  exact AddSubgroup.card_dvd_of_injective emb hinj
/-- Lifted two-variable Hida family Hecke eigensystem $\Lambda_F = \lambda_f \circ
\rho_{k_1, k_2} : T_{\mathrm{big}} \toₐ[R] R$ (Spinor Eigenform Lifting and Euler Factors). -/
def familyEigenHom (H : HeckeSpec R Tbig Twt Mbase Mwt) (heq : IsHeckeEquiv H.wtPair)
    (f : Mwt) (hf : IsNormEigenform H.wtPair f) : Tbig →ₐ[R] R :=
  (eigenAlgHom H.wtPair heq f hf).comp H.algSpec
/-- Lifting a classical ordinary $\mathrm{GSp}_4$ eigenform $f \in M_{\mathrm{wt}}$ to a nonzero
normalized big-Hecke eigenform $F_0 = \iota(f) \in M_{\mathrm{base}}$. -/
theorem lift_classical_eigenform [Nontrivial R] {H : HeckeSpec R Tbig Twt Mbase Mwt}
    (hadj : IsAdjointSpec H) (heq : IsHeckeEquiv H.wtPair)
    (hinj : Function.Injective H.formIn) {f : Mwt} (hf : IsNormEigenform H.wtPair f) :
    H.formIn f ≠ 0 ∧ IsNormEigenform H.bigPair (H.formIn f) ∧
      (∀ t : Tbig, H.bigPair.act t (H.formIn f) = (familyEigenHom H heq f hf t) • H.formIn f) := by
  have hf_ne : f ≠ 0 := fun hfz ↦ zero_ne_one (by
    calc (0 : R) = H.wtPair.pair 1 0 := (map_zero _).symm
      _ = H.wtPair.pair 1 f := by rw [hfz]
      _ = 1 := hf.1)
  have hF_ne : H.formIn f ≠ 0 := fun h0 ↦ hf_ne (hinj (by rw [h0, map_zero]))
  have hnorm1 : H.bigPair.pair 1 (H.formIn f) = 1 := by rw [← hadj.1 1 f, map_one, hf.1]
  have heig : ∀ t : Tbig,
      H.bigPair.act t (H.formIn f) = (familyEigenHom H heq f hf t) • H.formIn f := by
    intro t
    rw [← hadj.2 t f, hf.2 (H.algSpec t), map_smul]
    rfl
  refine ⟨hF_ne, ⟨hnorm1, fun t ↦ ?_⟩, heig⟩
  rw [heig t]
  change (H.wtPair.pair (H.algSpec t) f) • H.formIn f = (H.bigPair.pair t (H.formIn f)) • H.formIn f
  rw [hadj.1 t f]
/-- Degree-$4$ $\mathrm{GSp}_4$ spinor Hecke Euler polynomial $Q_q(X) \in R[X]$ at $q \nmid N p$. -/
noncomputable def spinorPoly (q : ℕ) (t1 t2 z0 : R) : Polynomial R :=
  1 - Polynomial.C t1 * Polynomial.X +
    Polynomial.C ((q : R) * t2 + ((q : R) + (q : R) ^ 3) * z0) * Polynomial.X ^ 2 -
    Polynomial.C ((q : R) ^ 3 * z0 * t1) * Polynomial.X ^ 3 +
    Polynomial.C ((q : R) ^ 6 * z0 ^ 2) * Polynomial.X ^ 4
/-- Constant term normalization $Q_q(0) = 1$ of the degree-$4$ spinor Euler polynomial. -/
@[scoped simp]
theorem eval_zero_spinorPoly (q : ℕ) (t1 t2 z0 : R) :
    Polynomial.eval 0 (spinorPoly q t1 t2 z0) = 1 := by
  unfold spinorPoly
  simp
/-- Specializing the universal spinor Euler polynomial along `familyEigenHom` recovers the exact
classical weight-$(k_1, k_2)$ spinor Euler polynomial of $f$. -/
theorem spinorPoly_familyEigenHom (H : HeckeSpec R Tbig Twt Mbase Mwt)
    (heq : IsHeckeEquiv H.wtPair) (f : Mwt) (hf : IsNormEigenform H.wtPair f)
    (q : ℕ) (T1q T2q Zq : Tbig) :
    Polynomial.map (familyEigenHom H heq f hf).toRingHom (spinorPoly q T1q T2q Zq) =
      spinorPoly q (eigenAlgHom H.wtPair heq f hf (H.algSpec T1q))
        (eigenAlgHom H.wtPair heq f hf (H.algSpec T2q))
        (eigenAlgHom H.wtPair heq f hf (H.algSpec Zq)) := by
  unfold spinorPoly familyEigenHom
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Polynomial.map_natCast]
end HeckeSpecialization

/-! ### 4. Closed Arithmetic Ground Realizations and Hypothesis-Sharpness Counterexamples -/

section ArithmeticGroundAndSharpness
/-- Minimal regular parallel Siegel weight $(4, 4)$ above canonical weight $(3, 3)$
(Ground Realizations of Weights and Hasse Lifting). -/
def weightFour : SiegelWeight := ⟨4, 4⟩
/-- Non-parallel vector-valued regular Siegel weight $(6, 4)$ with fiber rank $3$. -/
def weightSixFour : SiegelWeight := ⟨6, 4⟩
/-- Deep Serre-chamber regular Siegel weight $(12, 8)$ reached by Hasse shifts. -/
def weightTwelveEight : SiegelWeight := ⟨12, 8⟩
/-- Coordinates and basepoint identity for `weightFour`. -/
theorem weightFour_fields :
    (default : SiegelWeight) = weightFour ∧ weightFour.k1 = 4 ∧ weightFour.k2 = 4 ∧
      canonicalExcess weightFour = 1 :=
  ⟨rfl, rfl, rfl, by decide⟩
/-- Dominance, regularity, evenness, and Serre-lift exponent of `weightFour` for $k_0 = 8$. -/
theorem weightFour_props :
    IsDominant weightFour ∧ IsRegular weightFour ∧ IsEvenWeight weightFour ∧
      serreLiftExp 8 weightFour = 4 :=
  ⟨show 4 ≤ 4 by decide, ⟨show 4 ≤ 4 by decide, show 4 ≤ 4 by decide⟩,
    ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩, by decide⟩
/-- Vector-valued invariants of `weightSixFour = (6, 4)`. -/
theorem weightSixFour_invariants : IsRegular weightSixFour ∧ symRank weightSixFour = 3 ∧
      canonicalExcess weightSixFour = 1 ∧ spinorShift weightSixFour = 7 :=
  ⟨⟨show 4 ≤ 4 by decide, show 4 ≤ 6 by decide⟩, by decide, by decide, by decide⟩
/-- Realization of `weightTwelveEight = (12, 8)` via Hasse shifts in `IsSerreChamber 8`. -/
theorem weightTwelveEight_props : hasseStep 5 = 4 ∧ hasseStep 7 = 6 ∧
      hasseShift 5 1 ⟨8, 4⟩ = weightTwelveEight ∧ IsSerreChamber 8 weightTwelveEight := by
  refine ⟨by decide, by decide, ?_,
    ⟨show 4 ≤ 8 by decide, show 8 ≤ 8 by decide, show 8 ≤ 12 by decide⟩⟩
  simp [hasseShift, hasseStep, weightTwelveEight]
/-- Non-scalar mod-$25$ Hasse multiplication sequence ($p = 5, r = 2$) on product modules. -/
def hasseGround : HasseLiftSeq (ZMod 25) (ZMod 25 × ZMod 25) ((ZMod 25 × ZMod 25) × ZMod 25)
      (ZMod 25 × ZMod 25) (ZMod 25 × ZMod 25) where
  mulHa := LinearMap.inl _ _ _
  redIgusa := (LinearMap.snd _ _ _).prod 0
  connHom := (0 : (ZMod 25 × ZMod 25) →ₗ[ZMod 25] ZMod 25).prod
    (LinearMap.snd _ _ _)
  ordBase := (LinearMap.fst _ _ _).prod 0
  ordShift := (((LinearMap.fst _ _ _).comp
    (LinearMap.fst _ _ _)).prod 0).prod
      (LinearMap.snd _ _ _)
  ordIgusa := (LinearMap.fst _ _ _).prod 0
  ordObstr := (LinearMap.fst _ _ _).prod 0
/-- Cohomological exactness, $e_{\mathrm{ord}}$-equivariance, and idempotence of `hasseGround`. -/
theorem hasseGround_props : IsExactHasse hasseGround ∧ IsOrdHasse hasseGround ∧
      IsOrdProjector hasseGround.ordShift ∧ IsOrdProjector hasseGround.ordIgusa := by
  refine ⟨⟨fun _ _ hxy ↦ congrArg Prod.fst hxy, ?_, ?_⟩,
    ⟨LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ rfl⟩,
    LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ rfl⟩
  · exact fun b ↦ ⟨fun hb ↦ ⟨b.1, Prod.ext rfl (congrArg Prod.fst hb).symm⟩,
      fun ⟨_, h⟩ ↦ h ▸ rfl⟩
  · exact fun q ↦ ⟨fun hq ↦ ⟨((0, 0), q.1), Prod.ext rfl (congrArg Prod.snd hq).symm⟩,
      fun ⟨_, h⟩ ↦ h ▸ rfl⟩
/-- On `hasseGround`, `connHom ≠ 0` mod $25$, yet the ordinary coboundary vanishes and `ordRedEquiv`
lifts Igusa sections onto `ordSubmod hasseGround.ordIgusa`. -/
theorem hasseGround_lift : hasseGround.connHom (0, 1) ≠ 0 ∧
      ∃ hvan : hasseGround.ordObstr.comp hasseGround.connHom = 0,
        Function.Surjective (ordRedHom hasseGround hasseGround_props.2.1.2.1) ∧
        (ordRedEquiv hasseGround hasseGround_props.1 hasseGround_props.2.1
          hasseGround_props.2.2.2 hvan
          (Submodule.Quotient.mk ⟨((0, 0), 3), ⟨((0, 0), 3), rfl⟩⟩)).1 = (3, 0) := by
  have hvan : hasseGround.ordObstr.comp hasseGround.connHom = 0 := LinearMap.ext fun _ ↦ rfl
  exact ⟨fun h0 ↦ (by decide : (1 : ZMod 25) ≠ 0) (congrArg Prod.snd h0), hvan,
    ordRedHom_surjective_of_obstr_zero hasseGround hasseGround_props.1 hasseGround_props.2.1
      hasseGround_props.2.2.2 hvan, rfl⟩
/-- Non-scalar upper-triangular regular Koszul pair on $\mathbb{Z} \times \mathbb{Z}$ with coprime
determinants $15$ and $8$ (Ground Koszul, Vertical Control, and Hecke Lifting). -/
def koszulRegGround : KoszulPair ℤ (ℤ × ℤ) where
  act1 := (5 • LinearMap.fst _ _ _ + LinearMap.snd _ _ _).prod (7 • LinearMap.snd _ _ _)
  act2 := (6 • LinearMap.fst _ _ _ + LinearMap.snd _ _ _).prod (8 • LinearMap.snd _ _ _)
  eig1 := 2
  eig2 := 4
/-- Commutativity, regular-sequence property, and Koszul $H_1$-exactness of `koszulRegGround`. -/
theorem koszulRegGround_props : IsCommKoszul koszulRegGround ∧ IsRegularKoszul koszulRegGround ∧
      Function.Exact (koszulRel koszulRegGround) (koszulAug koszulRegGround) := by
  have hcomm : IsCommKoszul koszulRegGround := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change 5 * (6 * x.1 + x.2) + 8 * x.2 = 6 * (5 * x.1 + x.2) + 7 * x.2
      ring
    · change 7 * (8 * x.2) = 8 * (7 * x.2)
      ring
  have hreg : IsRegularKoszul koszulRegGround := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h0 : 5 * x.1 + x.2 - 2 * x.1 = 5 * y.1 + y.2 - 2 * y.1 := by
        simpa [koszulFirst, diamondDisp, koszulRegGround] using congrArg Prod.fst hxy
      have h1 : 7 * x.2 - 2 * x.2 = 7 * y.2 - 2 * y.2 := by
        simpa [koszulFirst, diamondDisp, koszulRegGround] using congrArg Prod.snd hxy
      exact Prod.ext (by omega) (by omega)
    · rintro x ⟨a, ha⟩
      have ha0 : 5 * a.1 + a.2 - 2 * a.1 = 6 * x.1 + x.2 - 4 * x.1 := by
        simpa [koszulFirst, koszulSecond, diamondDisp, koszulRegGround] using congrArg Prod.fst ha
      have ha1 : 7 * a.2 - 2 * a.2 = 8 * x.2 - 4 * x.2 := by
        simpa [koszulFirst, koszulSecond, diamondDisp, koszulRegGround] using congrArg Prod.snd ha
      refine ⟨(2 * a.1 + a.2 - x.1 - x.2, x.2 - a.2), Prod.ext ?_ ?_⟩
      · change 5 * (2 * a.1 + a.2 - x.1 - x.2) + (x.2 - a.2) -
          2 * (2 * a.1 + a.2 - x.1 - x.2) = x.1
        omega
      · change 7 * (x.2 - a.2) - 2 * (x.2 - a.2) = x.2
        omega
  exact ⟨hcomm, hreg, (exact_koszulRel_koszulAug_of_regular hcomm hreg).2⟩
/-- Non-scalar upper-triangular Koszul specialization pair on $(\mathbb{Q} \times \mathbb{Q}) \times
\mathbb{Q}$ cutting out a one-dimensional weight-$(4, 4)$ cuspidal line. -/
def koszulEigenGround : KoszulPair ℚ ((ℚ × ℚ) × ℚ) where
  act1 :=
    (((4 : ℚ) • (LinearMap.fst _ _ _).comp (LinearMap.fst _ _ _) +
      (LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _)).prod
      ((5 : ℚ) • (LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _))).prod
      ((4 : ℚ) • LinearMap.snd _ _ _)
  act2 :=
    (((4 : ℚ) • LinearMap.fst _ _ _).prod
      ((6 : ℚ) • LinearMap.snd _ _ _))
  eig1 := 4
  eig2 := 4
/-- Ground two-step discrete vertical control instance over $\mathbb{Q}$ in the Serre chamber. -/
def discreteGround : DiscreteControl ℚ ℚ (ℚ × ℚ) ((ℚ × ℚ) × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  koszul := koszulEigenGround
  midAct := ((4 : ℚ) • LinearMap.fst _ _ _).prod ((6 : ℚ) • LinearMap.snd _ _ _)
  step1In := ((LinearMap.fst _ _ _).prod 0).prod (LinearMap.snd _ _ _)
  step1Obstr := 0
  step2In := LinearMap.inl _ _ _
  step2Obstr := 0
/-- Compatibility and exactness of `discreteGround` and `koszulEigenGround`. -/
theorem discreteGround_props : IsCommKoszul koszulEigenGround ∧ IsCompatDiscrete discreteGround ∧
      IsExactDiscrete discreteGround := by
  have hcomm : IsCommKoszul koszulEigenGround := LinearMap.ext fun x ↦ Prod.ext
    (Prod.ext (mul_add (4 : ℚ) (4 * x.1.1) x.1.2).symm (mul_left_comm (5 : ℚ) 4 x.1.2))
    (mul_left_comm (4 : ℚ) 6 x.2)
  have hcompat : IsCompatDiscrete discreteGround :=
    ⟨fun m ↦ Prod.ext (Prod.ext (by
        change 4 * m.1 + 0 - 4 * m.1 = 0
        ring) (by
        change (5 : ℚ) * 0 - 4 * 0 = 0
        ring)) (sub_self (4 * m.2)),
      LinearMap.ext fun _ ↦ Prod.ext (Prod.ext rfl (by
        change (0 : ℚ) = 4 * 0
        ring)) rfl,
      fun w ↦ Prod.ext (sub_self (4 * w)) (by
        change (6 : ℚ) * 0 - 4 * 0 = 0
        ring)⟩
  refine ⟨hcomm, hcompat, ?_, fun _ _ hab ↦ congrArg Prod.fst hab, ?_, ?_⟩
  · exact fun a b hab ↦ Prod.ext
      (congrArg (fun z : (ℚ × ℚ) × ℚ ↦ z.1.1) hab)
      (congrArg (fun z : (ℚ × ℚ) × ℚ ↦ z.2) hab)
  · intro x
    change (0 : ℚ × ℚ) = 0 ↔ x.1 ∈ LinearMap.range discreteGround.step1In
    simp only [true_iff]
    have hx1 : x.1.1.2 = 0 := by
      have hc : 5 * x.1.1.2 - 4 * x.1.1.2 = 0 := congrArg (fun z : (ℚ × ℚ) × ℚ ↦ z.1.2) x.2
      linarith
    exact ⟨(x.1.1.1, x.1.2), Prod.ext (Prod.ext rfl hx1.symm) rfl⟩
  · intro y
    change (0 : ℚ × ℚ) = 0 ↔ y.1 ∈ LinearMap.range discreteGround.step2In
    simp only [true_iff]
    have hy1 : y.1.2 = 0 := by
      have hc : 6 * y.1.2 - 4 * y.1.2 = 0 := congrArg (fun z : ℚ × ℚ ↦ z.2) y.2
      linarith
    exact ⟨y.1.1, Prod.ext rfl hy1.symm⟩
/-- Bijectivity of `discreteSpec` and explicit action of `discreteSpecEquiv` on `discreteGround`. -/
theorem discreteGround_bijective :
    Function.Bijective (discreteSpec discreteGround discreteGround_props.2.1) ∧
      ((discreteSpecEquiv discreteGround_props.2.1 discreteGround_props.2.2 rfl rfl) 7).1 =
        ((7, 0), 0) :=
  ⟨discreteSpec_bijective_of_vanishing discreteGround_props.2.1 discreteGround_props.2.2 rfl rfl,
    rfl⟩
/-- Dual compact vertical control ground instance via $(x_0, x_1, x_2) \mapsto x_0 - x_1$. -/
def compactGround : CompactControl ℚ ((ℚ × ℚ) × ℚ) ℚ (ℚ × ℚ) (ℚ × ℚ) where
  koszul := koszulEigenGround
  rawSpec := (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ)
  kerIn := 0
  cokerOut := 0
/-- Factorization, four-term exactness, and bijective specialization of `compactGround`. -/
theorem compactGround_props : IsFactorCompact compactGround ∧
      ∃ hf : IsFactorCompact compactGround,
        ∃ hex : IsExactCompact compactGround hf,
          Function.Bijective (compactSpec compactGround hf) ∧
          compactSpecEquiv hf hex rfl rfl (Submodule.Quotient.mk ((9, 2), 5)) = 7 := by
  have hf : IsFactorCompact compactGround := by
    rw [IsFactorCompact, koszulImage, sup_le_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change (4 * x.1.1 + x.1.2 - 4 * x.1.1) - (5 * x.1.2 - 4 * x.1.2) = 0
      ring
    · rintro _ ⟨x, rfl⟩
      change (4 * x.1.1 - 4 * x.1.1) - (4 * x.1.2 - 4 * x.1.2) = 0
      ring
  have hex : IsExactCompact compactGround hf := by
    refine ⟨?_, ?_⟩
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨fun hx ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · have hsub : x.1.1 - x.1.2 = 0 := hx
        refine ⟨0, ?_⟩
        rw [map_zero]
        symm
        rw [Submodule.Quotient.mk_eq_zero]
        have hdecomp : x = koszulFirst koszulEigenGround ((0, x.1.2), 0) +
            koszulSecond koszulEigenGround ((0, 0), (1 / 2 : ℚ) * x.2) := by
          apply Prod.ext
          · apply Prod.ext
            · change x.1.1 = (4 * (0 : ℚ) + x.1.2 - 4 * 0) + (4 * 0 - 4 * 0)
              linarith
            · change x.1.2 = (5 * x.1.2 - 4 * x.1.2) + (4 * (0 : ℚ) - 4 * 0)
              ring
          · change x.2 = (4 * (0 : ℚ) - 4 * 0) +
              (6 * ((1 / 2 : ℚ) * x.2) - 4 * ((1 / 2 : ℚ) * x.2))
            ring
        rw [hdecomp]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨((0, x.1.2), 0), rfl⟩)
          (Submodule.mem_sup_right ⟨((0, 0), (1 / 2 : ℚ) * x.2), rfl⟩)
      · rw [← hw]
        change (compactSpec compactGround hf) 0 = 0
        exact map_zero _
    · intro c
      refine ⟨fun _ ↦ ⟨Submodule.Quotient.mk ((c, 0), 0), ?_⟩, fun ⟨_, h⟩ ↦ h ▸ rfl⟩
      change c - 0 = c
      ring
  refine ⟨hf, hf, hex, compactSpec_bijective_of_serre hf hex rfl rfl, ?_⟩
  change (9 : ℚ) - 2 = 7
  norm_num
/-- Two-component non-scalar Hecke duality pairing on $\mathbb{Q} \times \mathbb{Q}$. -/
def heckePairGround : HeckePairing ℚ (ℚ × ℚ) (ℚ × ℚ) where
  act :=
    { toFun := fun t ↦ (t.1 • LinearMap.fst ℚ ℚ ℚ).prod (t.2 • LinearMap.snd ℚ ℚ ℚ)
      map_add' := fun s t ↦ LinearMap.ext fun m ↦
        Prod.ext (add_mul s.1 t.1 m.1) (add_mul s.2 t.2 m.2)
      map_smul' := fun r t ↦ LinearMap.ext fun m ↦
        Prod.ext (mul_assoc r t.1 m.1) (mul_assoc r t.2 m.2) }
  pair :=
    { toFun := fun t ↦ t.1 • LinearMap.fst ℚ ℚ ℚ + t.2 • LinearMap.snd ℚ ℚ ℚ
      map_add' := fun s t ↦ LinearMap.ext fun m ↦ by
        change (s.1 + t.1) * m.1 + (s.2 + t.2) * m.2 =
          (s.1 * m.1 + s.2 * m.2) + (t.1 * m.1 + t.2 * m.2)
        ring
      map_smul' := fun r t ↦ LinearMap.ext fun m ↦ by
        change (r * t.1) * m.1 + (r * t.2) * m.2 = r * (t.1 * m.1 + t.2 * m.2)
        ring }
/-- Equivariance, faithfulness, and perfect duality of `heckePairGround`. -/
theorem heckePairGround_props : IsHeckeEquiv heckePairGround ∧ IsFaithfulHecke heckePairGround ∧
      IsPerfectHecke heckePairGround := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact fun m ↦ Prod.ext (one_mul m.1) (one_mul m.2)
  · exact fun s t m ↦ Prod.ext (mul_assoc s.1 t.1 m.1) (mul_assoc s.2 t.2 m.2)
  · intro s t m
    change (s.1 * t.1) * m.1 + (s.2 * t.2) * m.2 = s.1 * (t.1 * m.1) + s.2 * (t.2 * m.2)
    ring
  · intro t ht
    have h0 : t.1 * 1 + t.2 * 0 = 0 := ht (1, 0)
    have h1 : t.1 * 0 + t.2 * 1 = 0 := ht (0, 1)
    exact Prod.ext (show t.1 = 0 by linarith) (show t.2 = 0 by linarith)
  · intro m hm
    have h0 := hm (1, 0)
    have h1 := hm (0, 1)
    dsimp [heckePairGround] at h0 h1
    exact Prod.ext (show m.1 = 0 by linarith) (show m.2 = 0 by linarith)
  · intro s t hst
    have h0 : s.1 * 1 + s.2 * 0 = t.1 * 1 + t.2 * 0 := LinearMap.congr_fun hst (1, 0)
    have h1 : s.1 * 0 + s.2 * 1 = t.1 * 0 + t.2 * 1 := LinearMap.congr_fun hst (0, 1)
    exact Prod.ext (by linarith) (by linarith)
  · intro φ
    refine ⟨(φ (1, 0), φ (0, 1)), LinearMap.ext fun m ↦ ?_⟩
    have hm : m = m.1 • ((1 : ℚ), (0 : ℚ)) + m.2 • ((0 : ℚ), (1 : ℚ)) :=
      Prod.ext (by simp) (by simp)
    conv_rhs => rw [hm]
    rw [map_add, map_smul, map_smul]
    change φ (1, 0) * m.1 + φ (0, 1) * m.2 = m.1 * φ (1, 0) + m.2 * φ (0, 1)
    ring
/-- Ground normalized ordinary eigenform $(1, 0) \in \mathbb{Q} \times \mathbb{Q}$. -/
def eigenformGround : ℚ × ℚ := (1, 0)
/-- Non-identity coordinate-intertwining `HeckeSpec` over $\mathbb{Q}$. -/
def heckeSpecGround : HeckeSpec ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  bigPair := heckePairGround
  wtPair := heckePairGround
  algSpec :=
    { toFun := fun t ↦ (t.2, t.1)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  formIn := (LinearMap.snd _ _ _).prod (LinearMap.fst _ _ _)
/-- Verification of $Q_3(1) = 406$, `IsNormEigenform`, `IsAdjointSpec`, and bijective `algSpec`. -/
theorem heckeSpecGround_props :
    Polynomial.eval 1 (spinorPoly 3 (12 : ℚ) (-6) 1) = 406 ∧
      IsNormEigenform heckePairGround eigenformGround ∧ IsAdjointSpec heckeSpecGround ∧
      Function.Bijective heckeSpecGround.algSpec := by
  have hnorm : IsNormEigenform heckePairGround eigenformGround := by
    refine ⟨?_, ?_⟩
    · change (1 : ℚ) * 1 + 1 * 0 = 1
      ring
    · intro t
      apply Prod.ext
      · change t.1 * 1 = (t.1 * 1 + t.2 * 0) * 1
        ring
      · change t.2 * 0 = (t.1 * 1 + t.2 * 0) * 0
        ring
  have hadj : IsAdjointSpec heckeSpecGround := by
    refine ⟨?_, fun _ _ ↦ rfl⟩
    intro t m
    change t.2 * m.1 + t.1 * m.2 = t.1 * m.2 + t.2 * m.1
    ring
  have hbij_form : Function.Bijective heckeSpecGround.formIn :=
    ⟨fun _ _ hab ↦ Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab),
      fun b ↦ ⟨(b.2, b.1), rfl⟩⟩
  refine ⟨?_, hnorm, hadj,
    algSpec_bijective_of_bijective hadj heckePairGround_props.2.2 heckePairGround_props.2.1
      hbij_form⟩
  unfold spinorPoly
  norm_num
/-- Non-scalar eigenvalue verification for `familyEigenHom` and `heckeSpecEquiv` at $(-6, 12)$. -/
theorem heckeSpecGround_lift : familyEigenHom heckeSpecGround heckePairGround_props.1
        eigenformGround heckeSpecGround_props.2.1 (-6, 12) = 12 ∧
      eigenAlgHom heckePairGround heckePairGround_props.1
        eigenformGround heckeSpecGround_props.2.1 (12, -6) = 12 ∧
      heckeSpecEquiv heckeSpecGround_props.2.2.1 heckePairGround_props.2.2
        heckePairGround_props.2.1
        ⟨fun _ _ hab ↦ Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab),
          fun b ↦ ⟨(b.2, b.1), rfl⟩⟩
        (-6, 12) = (12, -6) := by
  refine ⟨?_, ?_, rfl⟩
  · change (12 : ℚ) * 1 + (-6) * 0 = 12
    ring
  · change (12 : ℚ) * 1 + (-6) * 0 = 12
    ring
/-- Boundary canonical irregular Siegel weight $(3, 3)$ where Koecher–Serre vanishing fails
(Hypothesis-Sharpness Counterexamples). -/
def weightThree : SiegelWeight := ⟨3, 3⟩
/-- Low-weight obstructed `CompactControl` over $\mathbb{Q}$ at canonical weight $(3, 3)$. -/
def lowWeightControl : CompactControl ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  koszul :=
    { act1 := ((3 : ℚ) • LinearMap.fst _ _ _).prod ((4 : ℚ) • LinearMap.snd _ _ _)
      act2 := ((3 : ℚ) • LinearMap.fst _ _ _).prod ((5 : ℚ) • LinearMap.snd _ _ _)
      eig1 := 3
      eig2 := 3 }
  rawSpec := (LinearMap.fst _ _ _).prod 0
  kerIn := 0
  cokerOut := (0 : (ℚ × ℚ) →ₗ[ℚ] ℚ).prod (LinearMap.snd _ _ _)
/-- **Sharpness Counterexample 1 (Low Irregular Weight $k_2 = 3$ Obstruction)**: at canonical
weight `weightThree = (3, 3)`, `¬ IsRegular weightThree` and `compactSpec` fails surjectivity. -/
theorem sharpness_lowWeight_obstruction :
    ¬ IsRegular weightThree ∧ canonicalExcess weightThree = 0 ∧
      ∃ hf : IsFactorCompact lowWeightControl,
        IsExactCompact lowWeightControl hf ∧
          ¬ Function.Surjective (compactSpec lowWeightControl hf) := by
  have hnotreg : ¬ IsRegular weightThree := by
    unfold IsRegular weightThree
    decide
  have hf : IsFactorCompact lowWeightControl := by
    rw [IsFactorCompact, koszulImage, sup_le_iff]
    exact ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ Prod.ext (sub_self (3 * x.1)) rfl,
      fun _ ⟨x, hx⟩ ↦ hx ▸ Prod.ext (sub_self (3 * x.1)) rfl⟩
  have hex : IsExactCompact lowWeightControl hf := by
    refine ⟨?_, ?_⟩
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨fun hx ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · have hx0 : x.1 = 0 := congrArg Prod.fst hx
        refine ⟨0, ?_⟩
        rw [map_zero]
        symm
        rw [Submodule.Quotient.mk_eq_zero]
        refine Submodule.mem_sup_left ⟨(0, x.2), Prod.ext ?_ ?_⟩
        · change 3 * (0 : ℚ) - 3 * 0 = x.1
          linarith
        · change 4 * x.2 - 3 * x.2 = x.2
          ring
      · rw [← hw]
        change (compactSpec lowWeightControl hf) 0 = 0
        exact map_zero _
    · intro m
      refine ⟨fun hm ↦ ⟨Submodule.Quotient.mk (m.1, 0),
          Prod.ext rfl (congrArg Prod.snd hm).symm⟩, ?_⟩
      rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← hq]
      rfl
  refine ⟨hnotreg, by decide, hf, hex, fun hsurj ↦ ?_⟩
  obtain ⟨q, hq⟩ := hsurj (0, 1)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact zero_ne_one (congrArg Prod.snd hq : (0 : ℚ) = 1)
/-- Non-cuspidal mod-$25$ Baily–Borel boundary specialization datum with nontrivial kernel. -/
def eisensteinControl : CompactControl (ZMod 25) (ZMod 25 × ZMod 25) (ZMod 25 × ZMod 25)
      (ZMod 25 × ZMod 25) (ZMod 25 × ZMod 25) where
  koszul :=
    { act1 := ((4 : ZMod 25) • LinearMap.fst _ _ _).prod
        ((9 : ZMod 25) • LinearMap.snd _ _ _)
      act2 := ((4 : ZMod 25) • LinearMap.fst _ _ _).prod
        ((4 : ZMod 25) • LinearMap.snd _ _ _)
      eig1 := 4
      eig2 := 4 }
  rawSpec := (LinearMap.fst _ _ _).prod 0
  kerIn := (Submodule.mkQ _).comp
    ((0 : (ZMod 25 × ZMod 25) →ₗ[ZMod 25] ZMod 25).prod
      (LinearMap.snd _ _ _))
  cokerOut := (0 : (ZMod 25 × ZMod 25) →ₗ[ZMod 25] ZMod 25).prod
    ((5 : ZMod 25) • LinearMap.snd _ _ _)
/-- **Sharpness Counterexample 2 (Non-Cuspidal Baily–Borel Boundary Failure)**: without cuspidality
$(-D)$, boundary torsion creates a nonzero specialization kernel (`¬ Function.Injective`). -/
theorem sharpness_eisenstein_cusp : ∃ hf : IsFactorCompact eisensteinControl,
      eisensteinControl.kerIn (0, 1) ≠ 0 ∧
        ¬ Function.Injective (compactSpec eisensteinControl hf) := by
  have hf : IsFactorCompact eisensteinControl := by
    rw [IsFactorCompact, koszulImage, sup_le_iff]
    exact ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ Prod.ext (sub_self ((4 : ZMod 25) * x.1)) rfl,
      fun _ ⟨x, hx⟩ ↦ hx ▸ Prod.ext (sub_self ((4 : ZMod 25) * x.1)) rfl⟩
  have hkne : eisensteinControl.kerIn (0, 1) ≠ 0 := by
    intro h0
    have hmem : ((0 : ZMod 25), (1 : ZMod 25)) ∈ koszulImage eisensteinControl.koszul :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [koszulImage, Submodule.mem_sup] at hmem
    rcases hmem with ⟨y, ⟨x1, rfl⟩, z, ⟨x2, rfl⟩, hyz⟩
    have h2 : (9 * x1.2 - 4 * x1.2) + (4 * x2.2 - 4 * x2.2) = (1 : ZMod 25) :=
      congrArg Prod.snd hyz
    have hmul : (5 : ZMod 25) * ((9 * x1.2 - 4 * x1.2) + (4 * x2.2 - 4 * x2.2)) = 0 := by
      have hsimp : (9 : ZMod 25) * x1.2 - 4 * x1.2 + (4 * x2.2 - 4 * x2.2) = 5 * x1.2 := by ring
      rw [hsimp, ← mul_assoc]
      have h25 : (5 : ZMod 25) * 5 = 0 := by decide
      rw [h25, zero_mul]
    rw [h2, mul_one] at hmul
    exact (by decide : (5 : ZMod 25) ≠ 0) hmul
  refine ⟨hf, hkne, fun hinj ↦ hkne (hinj ?_)⟩
  rw [map_zero]
  rfl
/-- Unprojected mod-$25$ Koszul pair with zero-divisor specialization operators prior to
$e_{\mathrm{ord}}$-freeness. -/
def torsionKoszul : KoszulPair (ZMod 25) (ZMod 25 × ZMod 25) where
  act1 := ((9 : ZMod 25) • LinearMap.fst _ _ _).prod
    ((4 : ZMod 25) • LinearMap.snd _ _ _)
  act2 := ((4 : ZMod 25) • LinearMap.fst _ _ _).prod
    ((9 : ZMod 25) • LinearMap.snd _ _ _)
  eig1 := 4
  eig2 := 4
/-- **Sharpness Counterexample 3 (Non-Regular Koszul Zero-Divisor Failure)**: prior to
$e_{\mathrm{ord}}$-projection, `torsionKoszul` commutes yet fails `IsRegularKoszul` and Koszul
$H_1$-exactness. -/
theorem sharpness_zerodivisor_koszul :
    IsCommKoszul torsionKoszul ∧ ¬ IsRegularKoszul torsionKoszul ∧
      ¬ Function.Exact (koszulRel torsionKoszul) (koszulAug torsionKoszul) := by
  have hcomm : IsCommKoszul torsionKoszul := LinearMap.ext fun x ↦
    Prod.ext (mul_left_comm (9 : ZMod 25) 4 x.1) (mul_left_comm (4 : ZMod 25) 9 x.2)
  have hnotreg : ¬ IsRegularKoszul torsionKoszul := by
    intro hreg
    have hz : koszulFirst torsionKoszul (5, 0) = koszulFirst torsionKoszul 0 := by
      apply Prod.ext
      · change (9 : ZMod 25) * 5 - 4 * 5 = 9 * 0 - 4 * 0
        decide
      · rfl
    exact (by decide : (5 : ZMod 25) ≠ 0) (congrArg Prod.fst (hreg.1 hz))
  refine ⟨hcomm, hnotreg, fun hex ↦ ?_⟩
  let cyc : (ZMod 25 × ZMod 25) × (ZMod 25 × ZMod 25) := ((5, 0), (0, 0))
  have hker : koszulAug torsionKoszul cyc = 0 := by
    apply Prod.ext
    · change ((9 : ZMod 25) * 5 - 4 * 5) + (4 * 0 - 4 * 0) = 0
      decide
    · change ((4 : ZMod 25) * 0 - 4 * 0) + (9 * 0 - 4 * 0) = 0
      decide
  obtain ⟨z, hz⟩ := (hex cyc).mp hker
  have hc : (4 : ZMod 25) * z.1 - 4 * z.1 = 5 := congrArg (fun p ↦ p.1.1) hz
  have hsub : (4 : ZMod 25) * z.1 - 4 * z.1 = 0 := by ring
  rw [hsub] at hc
  exact (by decide : (0 : ZMod 25) ≠ 5) hc
/-- **Sharpness Counterexample 4 (Prime $p = 2$ Hasse Weight-Shift Parity Failure)**: at $p = 2$,
`hasseStep 2 = 1` shifts the even regular weight `weightFour` to odd weight $(5, 5)$. -/
theorem sharpness_evenPrime_parity :
    IsRegular weightFour ∧ IsEvenWeight weightFour ∧ hasseStep 2 = 1 ∧
      ¬ IsEvenWeight (hasseShift 2 1 weightFour) := by
  refine ⟨⟨show 4 ≤ 4 by decide, show 4 ≤ 4 by decide⟩,
    ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩, by decide, ?_⟩
  rintro ⟨⟨k, hk⟩, _⟩
  have h5 : (hasseShift 2 1 weightFour).k1 = 5 := by decide
  rw [h5] at hk
  omega
/-- Positive structural invariants of `weightThree`, `lowWeightControl`, and `torsionKoszul`
(Hypothesis-Sharpness Counterexamples). -/
theorem sharpness_carriers_props :
    IsDominant weightThree ∧ canonicalExcess weightThree = 0 ∧
      IsFactorCompact lowWeightControl ∧ IsCommKoszul torsionKoszul :=
  ⟨show 3 ≤ 3 by decide, by decide,
    (sharpness_lowWeight_obstruction.2.2).choose, sharpness_zerodivisor_koszul.1⟩
end ArithmeticGroundAndSharpness
end NumberTheory.GaloisDeformation.RegularSpecialG4
