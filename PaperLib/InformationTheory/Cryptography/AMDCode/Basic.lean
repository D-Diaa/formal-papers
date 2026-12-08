/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Algebraic Manipulation Detection (AMD) Codes

Foundational definitions, security hierarchy, weak-vs-strong separation, and the
Cramer–Dodis–Fehr–Padró–Wichs (EUROCRYPT 2008) generalized polynomial systematic AMD code
construction over arbitrary finite fields, proved under standard Lean axioms.

## Main declarations

The structure `AMDCode` lives in `PaperLib.InformationTheory.Cryptography`; every other public
declaration of this module lives in `PaperLib.InformationTheory.Cryptography.AMDCode`.

- `PaperLib.InformationTheory.Cryptography.AMDCode`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.SystematicAMDCode`: general and systematic
  AMD codes.
- `PaperLib.InformationTheory.Cryptography.AMDCode.IsStrongAMDNonBot`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.IsStrongAMD`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.IsWeakAMD`: strict non-`⊥` tamper-detection,
  strong worst-case forgery resistance, and weak uniform-message forgery resistance, with
  `IsStrongAMDNonBot.isStrongAMD`, `IsStrongAMD.isWeakAMD`, and `mapGroup` transport.
- `PaperLib.InformationTheory.Cryptography.AMDCode.weakQuadraticAMD`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.weakQuadraticAMD_isWeakAMD`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.not_isStrongAMD_weakQuadraticAMD`:
  deterministic quadratic tag separating weak AMD from strong AMD.
- `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwTag`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwAMD`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwTamperPoly`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwAMD_isStrongAMDNonBot`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwAMD_isStrongAMD`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwCubicAMD`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwCubicAMD_isStrongAMDNonBot`: CDFPW
  generalized polynomial AMD code `f(s, x) = x^(d + 2) + ∑ i, s i * x^(i + 1)` achieving error
  at most `(d + 1) / |F|` whenever `((d + 2 : ℕ) : F) ≠ 0`, including the cubic `d = 1`
  specialization valid over all binary fields `GF(2^k)` (`char ≠ 3`; see the `GF(8)` example).
- `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwCoordEquiv`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwVecAMD`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cubicCoordEquiv`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.cdfpwCubicVecAMD`: coordinatewise additive
  group packings for composition with linear secret sharing.
-/

public section

namespace PaperLib.InformationTheory.Cryptography

open scoped BigOperators ENNReal Polynomial
open Cslib.Probability.PMF

/-! ### 1. General and Systematic AMD Codes -/

/-- An algebraic manipulation detection (AMD) code with message space `S` and additive
codeword group `G` (Cramer–Dodis–Fehr–Padró–Wichs, EUROCRYPT 2008, Definition 1). -/
structure AMDCode (S G : Type*) [AddCommGroup G] where
  /-- Randomized encoding distribution on the additive group `G`. -/
  encode : S → PMF G
  /-- Deterministic decoding returning `some s` on valid codewords or `none` (`⊥`). -/
  decode : G → Option S
  /-- Completeness: every codeword in the support of `encode s` decodes to `some s`. -/
  correct : ∀ s : S, ∀ c ∈ (encode s).support, decode c = some s

namespace AMDCode

/-- A systematic AMD code specified by its authentication tag `tag : S → X → T`.
Encoding samples `x ← U(X)` and outputs `(s, x, tag s x)`; decoding accepts iff
`t = tag s x`. -/
@[ext]
structure SystematicAMDCode (S X T : Type*) where
  /-- Authentication tag `f(s, x) ∈ T`. -/
  tag : S → X → T

/-- Support-restricted monotonicity of `PMF.toOuterMeasure`. -/
theorem toOuterMeasure_le_of_subset_on_support {α : Type*} (p : PMF α) {A B : Set α}
    (h : ∀ a ∈ p.support, a ∈ A → a ∈ B) :
    p.toOuterMeasure A ≤ p.toOuterMeasure B := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ A
  · by_cases hs : a ∈ p.support
    · simp only [Set.indicator_of_mem ha, Set.indicator_of_mem (h a hs ha), le_rfl]
    · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using hs
      rw [Set.indicator_of_mem ha, hz]
      exact zero_le
  · simp only [Set.indicator_of_notMem ha, zero_le]

/-- Events disjoint from `p.support` have zero outer measure. -/
theorem toOuterMeasure_eq_zero_of_disjoint_support {α : Type*} (p : PMF α) {A : Set α}
    (h : ∀ a ∈ p.support, a ∉ A) :
    p.toOuterMeasure A = 0 := by
  have hle : p.toOuterMeasure A ≤ 0 := by
    simpa using toOuterMeasure_le_of_subset_on_support (B := (∅ : Set α)) p
      fun a ha hA => (h a ha hA).elim
  exact le_antisymm hle zero_le

/-- Transport an `AMDCode` along an additive group isomorphism `e : G ≃+ G'`. -/
noncomputable def mapGroup {S G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (C : AMDCode S G) (e : G ≃+ G') : AMDCode S G' where
  encode s := (C.encode s).map e
  decode c' := C.decode (e.symm c')
  correct s c' hc' := by
    rcases (PMF.mem_support_map_iff _ _ _).mp hc' with ⟨c, hc, rfl⟩
    simpa only [AddEquiv.symm_apply_apply] using C.correct s c hc

/-- **Strong non-`⊥` AMD security** (strict tamper rejection, CDFPW Theorem 2): for every
message `s` and every nonzero offset `Δ ≠ 0`, tampering `c ↦ c + Δ` fails to be rejected
with probability at most `δ`. -/
@[expose] def IsStrongAMDNonBot {S G : Type*} [AddCommGroup G]
    (C : AMDCode S G) (δ : ℝ≥0∞) : Prop :=
  ∀ (s : S) (Δ : G), Δ ≠ 0 →
    (C.encode s).toOuterMeasure {c | C.decode (c + Δ) ≠ none} ≤ δ

/-- **Strong AMD security** (worst-case forgery resistance, CDFPW Definition 2): for every
message `s` and every offset `Δ`, tampering `c ↦ c + Δ` decodes to a distinct valid message
with probability at most `δ`. -/
@[expose] def IsStrongAMD {S G : Type*} [AddCommGroup G]
    (C : AMDCode S G) (δ : ℝ≥0∞) : Prop :=
  ∀ (s : S) (Δ : G),
    (C.encode s).toOuterMeasure
      {c | C.decode (c + Δ) ≠ none ∧ C.decode (c + Δ) ≠ some s} ≤ δ

/-- **Weak AMD security** (uniform-message forgery resistance, CDFPW Definition 2): for a
uniformly random message `s ← U(S)` and any offset `Δ` chosen independently of `s`,
tampering causes forgery with probability at most `δ`. -/
@[expose] def IsWeakAMD {S G : Type*} [AddCommGroup G] [Fintype S] [Nonempty S]
    (C : AMDCode S G) (δ : ℝ≥0∞) : Prop :=
  ∀ Δ : G,
    ((uniformOfFintype S).bind fun s => (C.encode s).map fun c => (s, c)).toOuterMeasure
      {sc | C.decode (sc.2 + Δ) ≠ none ∧ C.decode (sc.2 + Δ) ≠ some sc.1} ≤ δ

/-- Monotonicity of `IsStrongAMDNonBot` in the error bound `δ`. -/
theorem IsStrongAMDNonBot.mono {S G : Type*} [AddCommGroup G]
    {C : AMDCode S G} {δ₁ δ₂ : ℝ≥0∞} (h : C.IsStrongAMDNonBot δ₁) (hle : δ₁ ≤ δ₂) :
    C.IsStrongAMDNonBot δ₂ :=
  fun s Δ hΔ => (h s Δ hΔ).trans hle

/-- Monotonicity of `IsStrongAMD` in the error bound `δ`. -/
theorem IsStrongAMD.mono {S G : Type*} [AddCommGroup G]
    {C : AMDCode S G} {δ₁ δ₂ : ℝ≥0∞} (h : C.IsStrongAMD δ₁) (hle : δ₁ ≤ δ₂) :
    C.IsStrongAMD δ₂ :=
  fun s Δ => (h s Δ).trans hle

/-- Monotonicity of `IsWeakAMD` in the error bound `δ`. -/
theorem IsWeakAMD.mono {S G : Type*} [AddCommGroup G] [Fintype S] [Nonempty S]
    {C : AMDCode S G} {δ₁ δ₂ : ℝ≥0∞} (h : C.IsWeakAMD δ₁) (hle : δ₁ ≤ δ₂) :
    C.IsWeakAMD δ₂ :=
  fun Δ => (h Δ).trans hle

/-- Strict non-`⊥` tamper detection implies strong AMD forgery resistance. -/
theorem IsStrongAMDNonBot.isStrongAMD {S G : Type*} [AddCommGroup G]
    {C : AMDCode S G} {δ : ℝ≥0∞} (h : C.IsStrongAMDNonBot δ) :
    C.IsStrongAMD δ := by
  intro s Δ
  by_cases hΔ : Δ = 0
  · subst hΔ
    have hz : (C.encode s).toOuterMeasure
        {c | C.decode (c + 0) ≠ none ∧ C.decode (c + 0) ≠ some s} = 0 := by
      refine toOuterMeasure_eq_zero_of_disjoint_support (C.encode s) fun c hc hmem => ?_
      simp [C.correct s c hc] at hmem
    rw [hz]
    exact zero_le
  · have hsub :
        {c | C.decode (c + Δ) ≠ none ∧ C.decode (c + Δ) ≠ some s} ⊆
          {c | C.decode (c + Δ) ≠ none} := fun _ hc => hc.1
    exact (MeasureTheory.measure_mono (μ := (C.encode s).toOuterMeasure) hsub).trans (h s Δ hΔ)

/-- Strong AMD security implies weak AMD security by averaging over uniform `s`. -/
theorem IsStrongAMD.isWeakAMD {S G : Type*} [AddCommGroup G] [Fintype S] [Nonempty S]
    {C : AMDCode S G} {δ : ℝ≥0∞} (h : C.IsStrongAMD δ) :
    C.IsWeakAMD δ := by
  intro Δ
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le (uniformOfFintype S) _ _ fun s => ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact h s Δ

/-- `mapGroup` preserves `IsStrongAMDNonBot`. -/
theorem IsStrongAMDNonBot.mapGroup {S G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    {C : AMDCode S G} {δ : ℝ≥0∞} (h : C.IsStrongAMDNonBot δ) (e : G ≃+ G') :
    (C.mapGroup e).IsStrongAMDNonBot δ := by
  intro s Δ' hΔ'
  have hΔ : e.symm Δ' ≠ 0 := by
    intro hzero
    apply hΔ'
    simpa [map_zero] using congrArg e hzero
  change ((C.encode s).map e).toOuterMeasure {c' | C.decode (e.symm (c' + Δ')) ≠ none} ≤ δ
  rw [PMF.toOuterMeasure_map_apply]
  have hset :
      (e : G → G') ⁻¹' {c' | C.decode (e.symm (c' + Δ')) ≠ none} =
        {c | C.decode (c + e.symm Δ') ≠ none} := by
    ext c
    simp [map_add]
  rw [hset]
  exact h s (e.symm Δ') hΔ

/-- `mapGroup` preserves `IsStrongAMD`. -/
theorem IsStrongAMD.mapGroup {S G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    {C : AMDCode S G} {δ : ℝ≥0∞} (h : C.IsStrongAMD δ) (e : G ≃+ G') :
    (C.mapGroup e).IsStrongAMD δ := by
  intro s Δ'
  change ((C.encode s).map e).toOuterMeasure
    {c' | C.decode (e.symm (c' + Δ')) ≠ none ∧ C.decode (e.symm (c' + Δ')) ≠ some s} ≤ δ
  rw [PMF.toOuterMeasure_map_apply]
  have hset :
      (e : G → G') ⁻¹'
          {c' | C.decode (e.symm (c' + Δ')) ≠ none ∧ C.decode (e.symm (c' + Δ')) ≠ some s} =
        {c | C.decode (c + e.symm Δ') ≠ none ∧ C.decode (c + e.symm Δ') ≠ some s} := by
    ext c
    simp [map_add]
  rw [hset]
  exact h s (e.symm Δ')

namespace SystematicAMDCode

/-- Encoding of a systematic AMD code: sample `x ← U(X)` and return `(s, x, tag s x)`. -/
noncomputable def encode {S X T : Type*} [Fintype X] [Nonempty X]
    (C : SystematicAMDCode S X T) (s : S) : PMF (S × X × T) :=
  (uniformOfFintype X).map fun x => (s, x, C.tag s x)

/-- Decoding of a systematic AMD code: return `some s` iff `t = tag s x`. -/
def decode {S X T : Type*} [DecidableEq T]
    (C : SystematicAMDCode S X T) (c : S × X × T) : Option S :=
  if c.2.2 = C.tag c.1 c.2.1 then some c.1 else none

/-- View a systematic AMD code as an `AMDCode` over the product group `S × X × T`. -/
noncomputable def toAMDCode {S X T : Type*}
    [AddCommGroup S] [AddCommGroup X] [AddCommGroup T]
    [Fintype X] [Nonempty X] [DecidableEq T]
    (C : SystematicAMDCode S X T) : AMDCode S (S × X × T) where
  encode := C.encode
  decode := C.decode
  correct s c hc := by
    unfold encode at hc
    rcases (PMF.mem_support_map_iff _ _ _).mp hc with ⟨x, _, rfl⟩
    simp [decode]

/-- Characterization of `IsStrongAMDNonBot` for systematic codes via the tag tampering
equation `tag (s + Δs) (x + Δx) = tag s x + Δt`. -/
theorem isStrongAMDNonBot_toAMDCode_iff {S X T : Type*}
    [AddCommGroup S] [AddCommGroup X] [AddCommGroup T]
    [Fintype X] [Nonempty X] [DecidableEq T]
    (C : SystematicAMDCode S X T) (δ : ℝ≥0∞) :
    C.toAMDCode.IsStrongAMDNonBot δ ↔
      ∀ (s Δs : S) (Δx : X) (Δt : T), (Δs, Δx, Δt) ≠ 0 →
        (uniformOfFintype X).toOuterMeasure
          {x | C.tag (s + Δs) (x + Δx) = C.tag s x + Δt} ≤ δ := by
  constructor
  · intro h s Δs Δx Δt hΔ
    have h' := h s (Δs, Δx, Δt) hΔ
    change ((uniformOfFintype X).map fun x => (s, x, C.tag s x)).toOuterMeasure
      {c | C.decode (c + (Δs, Δx, Δt)) ≠ none} ≤ δ at h'
    rw [PMF.toOuterMeasure_map_apply] at h'
    have hset :
        (fun x => (s, x, C.tag s x)) ⁻¹' {c | C.decode (c + (Δs, Δx, Δt)) ≠ none} =
          {x | C.tag (s + Δs) (x + Δx) = C.tag s x + Δt} := by
      ext x
      simp [decode, eq_comm]
    rwa [hset] at h'
  · intro h s ⟨Δs, Δx, Δt⟩ hΔ
    change ((uniformOfFintype X).map fun x => (s, x, C.tag s x)).toOuterMeasure
      {c | C.decode (c + (Δs, Δx, Δt)) ≠ none} ≤ δ
    rw [PMF.toOuterMeasure_map_apply]
    have hset :
        (fun x => (s, x, C.tag s x)) ⁻¹' {c | C.decode (c + (Δs, Δx, Δt)) ≠ none} =
          {x | C.tag (s + Δs) (x + Δx) = C.tag s x + Δt} := by
      ext x
      simp [decode, eq_comm]
    rw [hset]
    exact h s Δs Δx Δt hΔ

end SystematicAMDCode

/-! ### 2. Weak-vs-Strong Separation (Deterministic Quadratic Tag) -/

/-- Deterministic quadratic systematic code `tag s () = s^2` over a commutative ring `F`.
Over any finite field of characteristic `≠ 2`, it is `1 / |F|`-weakly AMD secure yet fails
strong AMD security for every `δ < 1`. -/
def weakQuadraticAMD (F : Type*) [CommRing F] : SystematicAMDCode F Unit F where
  tag s _ := s ^ 2

private theorem uniformOfFintype_unit : uniformOfFintype Unit = PMF.pure () := by
  ext u
  cases u
  simp [uniformOfFintype_apply]

/-- `weakQuadraticAMD F` is `1 / |F|`-weakly AMD secure whenever `(2 : F) ≠ 0`. -/
theorem weakQuadraticAMD_isWeakAMD (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hchar : (2 : F) ≠ 0) :
    (weakQuadraticAMD F).toAMDCode.IsWeakAMD ((1 : ℝ≥0∞) / Fintype.card F) := by
  intro ⟨Δs, Δx, Δt⟩
  have hmap :
      ((uniformOfFintype F).bind fun s =>
          ((weakQuadraticAMD F).toAMDCode.encode s).map fun c => (s, c)) =
        (uniformOfFintype F).map fun s => (s, (s, (), s ^ 2)) := by
    simp only [SystematicAMDCode.toAMDCode, SystematicAMDCode.encode, weakQuadraticAMD,
      uniformOfFintype_unit, PMF.map, Function.comp_def, PMF.pure_bind]
  rw [hmap, PMF.toOuterMeasure_map_apply]
  by_cases hΔs : Δs = 0
  · have hempty :
        (fun s : F => (s, (s, (), s ^ 2))) ⁻¹'
          {sc | (weakQuadraticAMD F).toAMDCode.decode (sc.2 + (Δs, Δx, Δt)) ≠ none ∧
            (weakQuadraticAMD F).toAMDCode.decode (sc.2 + (Δs, Δx, Δt)) ≠ some sc.1} = ∅ := by
      ext s
      simp [SystematicAMDCode.toAMDCode, SystematicAMDCode.decode, weakQuadraticAMD, hΔs]
    simp [hempty]
  · let p : F[X] := Polynomial.C (2 * Δs) * Polynomial.X + Polynomial.C (Δs ^ 2 - Δt)
    have hcoeff1 : p.coeff 1 = 2 * Δs := by
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, ↓reduceIte, mul_one, Nat.one_ne_zero, add_zero]
    have hne : p ≠ 0 := by
      intro hp
      have h0 : p.coeff 1 = 0 := by simp [hp]
      rw [hcoeff1] at h0
      exact mul_ne_zero hchar hΔs h0
    have hdeg : p.natDegree ≤ 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      have hm0 : m ≠ 0 := by omega
      have hm1 : 1 ≠ m := by omega
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, ite_eq_right (fun h => absurd h hm1),
        ite_eq_right (fun h => absurd h hm0), mul_zero, add_zero]
    have hsub : ∀ s ∈ (fun s : F => (s, (s, (), s ^ 2))) ⁻¹'
        {sc | (weakQuadraticAMD F).toAMDCode.decode (sc.2 + (Δs, Δx, Δt)) ≠ none ∧
          (weakQuadraticAMD F).toAMDCode.decode (sc.2 + (Δs, Δx, Δt)) ≠ some sc.1},
        p.eval s = (0 : F[X]).eval s := by
      intro s hs
      have hdec : s ^ 2 + Δt = (s + Δs) ^ 2 := by
        simpa [SystematicAMDCode.toAMDCode, SystematicAMDCode.decode, weakQuadraticAMD] using hs.1
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero]
      linear_combination -hdec
    simpa only [Nat.cast_one] using
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
        hne hdeg (by simp) hsub

/-- `weakQuadraticAMD F` is not `δ`-strongly AMD secure for any `δ < 1` over any field `F`. -/
theorem not_isStrongAMD_weakQuadraticAMD (F : Type*) [Field F] [DecidableEq F]
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ (weakQuadraticAMD F).toAMDCode.IsStrongAMD δ := by
  intro hstrong
  have h0 := hstrong (0 : F) ((1 : F), (), (1 : F))
  have henc : (weakQuadraticAMD F).toAMDCode.encode (0 : F) = PMF.pure ((0 : F), (), (0 : F)) := by
    simp [SystematicAMDCode.toAMDCode, SystematicAMDCode.encode, weakQuadraticAMD,
      uniformOfFintype_unit]
  rw [henc, PMF.toOuterMeasure_pure_apply] at h0
  have hmem :
      ((0 : F), (), (0 : F)) ∈
        {c | (weakQuadraticAMD F).toAMDCode.decode (c + ((1 : F), (), (1 : F))) ≠ none ∧
          (weakQuadraticAMD F).toAMDCode.decode (c + ((1 : F), (), (1 : F))) ≠ some (0 : F)} := by
    simp [SystematicAMDCode.toAMDCode, SystematicAMDCode.decode, weakQuadraticAMD]
  simp only [hmem, ↓reduceIte] at h0
  exact not_le_of_gt hδ h0

/-! ### 3. CDFPW Generalized Polynomial Systematic AMD Construction (Theorem 2) -/

/-- CDFPW authentication tag `f(s, x) = x^(d + 2) + ∑ i : Fin d, s i * x^(i + 1)` over a
commutative ring `F`. Valid for all `d : ℕ` (including `d = 0`). -/
def cdfpwTag {F : Type*} [CommRing F] {d : ℕ} (s : Fin d → F) (x : F) : F :=
  x ^ (d + 2) + ∑ i : Fin d, s i * x ^ (i.1 + 1)

/-- The CDFPW systematic AMD code for `d`-tuples over `F`. -/
def cdfpwAMD (F : Type*) [CommRing F] (d : ℕ) : SystematicAMDCode (Fin d → F) F F where
  tag := cdfpwTag

/-- Univariate tampering polynomial `P(X)` whose roots in `F` are precisely the randomness
values `x : F` for which offset `(Δs, Δx, Δt)` escapes detection on message `s`. -/
noncomputable def cdfpwTamperPoly {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt : F) : F[X] :=
  (Polynomial.X + Polynomial.C Δx) ^ (d + 2) - Polynomial.X ^ (d + 2) +
    ∑ i : Fin d,
      (Polynomial.C (s i + Δs i) * (Polynomial.X + Polynomial.C Δx) ^ (i.1 + 1) -
        Polynomial.C (s i) * Polynomial.X ^ (i.1 + 1)) -
    Polynomial.C Δt

/-- Evaluation of `cdfpwTamperPoly` equals the tag tampering residual. -/
theorem eval_cdfpwTamperPoly {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt x : F) :
    (cdfpwTamperPoly s Δs Δx Δt).eval x =
      cdfpwTag (s + Δs) (x + Δx) - (cdfpwTag s x + Δt) := by
  have hevalSum :
      (∑ i : Fin d,
          (Polynomial.C (s i + Δs i) * (Polynomial.X + Polynomial.C Δx) ^ (i.1 + 1) -
            Polynomial.C (s i) * Polynomial.X ^ (i.1 + 1))).eval x =
        ∑ i : Fin d, ((s i + Δs i) * (x + Δx) ^ (i.1 + 1) - s i * x ^ (i.1 + 1)) := by
    change Polynomial.evalRingHom x (∑ i : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  simp only [cdfpwTamperPoly, cdfpwTag, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Pi.add_apply]
  rw [hevalSum, Finset.sum_sub_distrib]
  ring

/-- `cdfpwTamperPoly` vanishes at `x` iff `(Δs, Δx, Δt)` escapes detection at `x`. -/
theorem eval_cdfpwTamperPoly_eq_zero_iff {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt x : F) :
    (cdfpwTamperPoly s Δs Δx Δt).eval x = 0 ↔
      cdfpwTag (s + Δs) (x + Δx) = cdfpwTag s x + Δt := by
  rw [eval_cdfpwTamperPoly, sub_eq_zero]

private theorem coeff_X_add_C_pow_eq_zero_of_lt {F : Type*} [CommRing F]
    {n m : ℕ} (hnm : n < m) (a : F) :
    ((Polynomial.X + Polynomial.C a) ^ n).coeff m = 0 := by
  rw [Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hnm, Nat.cast_zero, mul_zero]

private theorem coeff_finset_sum {F ι : Type*} [CommRing F] (s : Finset ι)
    (f : ι → F[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff F m) f s

/-- For every `m > d + 1`, the `m`-th coefficient of `cdfpwTamperPoly` vanishes. -/
theorem coeff_cdfpwTamperPoly_eq_zero_of_gt {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt : F) {m : ℕ} (hm : d + 1 < m) :
    (cdfpwTamperPoly s Δs Δx Δt).coeff m = 0 := by
  simp only [cdfpwTamperPoly, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_finset_sum]
  have hsum :
      ∑ i : Fin d,
        ((Polynomial.C (s i + Δs i) * (Polynomial.X + Polynomial.C Δx) ^ (i.1 + 1)).coeff m -
          (Polynomial.C (s i) * Polynomial.X ^ (i.1 + 1)).coeff m) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.1 + 1 < m := by omega
    have hne : m ≠ i.1 + 1 := by omega
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [coeff_X_add_C_pow_eq_zero_of_lt hi, ite_eq_right (fun h => absurd h hne)]
    ring
  have hC : (Polynomial.C Δt).coeff m = 0 := by
    have hm0 : m ≠ 0 := by omega
    rw [Polynomial.coeff_C, ite_eq_right (fun h => absurd h hm0)]
  have hlead :
      ((Polynomial.X + Polynomial.C Δx) ^ (d + 2)).coeff m -
        (Polynomial.X ^ (d + 2)).coeff m = 0 := by
    by_cases hmeq : m = d + 2
    · subst hmeq
      simp [Polynomial.coeff_X_add_C_pow]
    · have hlt : d + 2 < m := by omega
      rw [coeff_X_add_C_pow_eq_zero_of_lt hlt, Polynomial.coeff_X_pow,
        ite_eq_right (fun h => absurd h hmeq)]
      ring
  rw [hlead, hsum, hC]
  ring

/-- The tampering polynomial has degree at most `d + 1` (for all `d : ℕ`, including `d = 0`). -/
theorem natDegree_cdfpwTamperPoly_le {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt : F) :
    (cdfpwTamperPoly s Δs Δx Δt).natDegree ≤ d + 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hm =>
    coeff_cdfpwTamperPoly_eq_zero_of_gt s Δs Δx Δt hm

/-- Exact `(d + 1)`-th coefficient of `cdfpwTamperPoly`: `((d + 2 : ℕ) : F) * Δx`. -/
theorem coeff_cdfpwTamperPoly_succ {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt : F) :
    (cdfpwTamperPoly s Δs Δx Δt).coeff (d + 1) = ((d + 2 : ℕ) : F) * Δx := by
  simp only [cdfpwTamperPoly, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_finset_sum]
  have hsum :
      ∑ i : Fin d,
        ((Polynomial.C (s i + Δs i) * (Polynomial.X + Polynomial.C Δx) ^ (i.1 + 1)).coeff (d + 1) -
          (Polynomial.C (s i) * Polynomial.X ^ (i.1 + 1)).coeff (d + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.1 + 1 < d + 1 := by omega
    have hne : d + 1 ≠ i.1 + 1 := by omega
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [coeff_X_add_C_pow_eq_zero_of_lt hi, ite_eq_right (fun h => absurd h hne)]
    ring
  have hC : (Polynomial.C Δt).coeff (d + 1) = 0 := by
    rw [Polynomial.coeff_C, ite_eq_right (fun h => absurd h (Nat.succ_ne_zero d))]
  have hX : (Polynomial.X ^ (d + 2) : F[X]).coeff (d + 1) = 0 := by
    have hne : d + 1 ≠ d + 2 := by omega
    rw [Polynomial.coeff_X_pow, ite_eq_right (fun h => absurd h hne)]
  have hpow :
      ((Polynomial.X + Polynomial.C Δx) ^ (d + 2)).coeff (d + 1) = ((d + 2 : ℕ) : F) * Δx := by
    rw [Polynomial.coeff_X_add_C_pow]
    have hsub : d + 2 - (d + 1) = 1 := by omega
    have hch : (d + 2).choose (d + 1) = d + 2 := Nat.choose_succ_self_right (d + 1)
    rw [hsub, pow_one, hch, mul_comm]
  rw [hpow, hX, hsum, hC]
  ring

/-- When `Δx = 0`, `cdfpwTamperPoly` simplifies to `∑ i, C (Δs i) * X^(i + 1) - C Δt`. -/
theorem cdfpwTamperPoly_zero_dx {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δt : F) :
    cdfpwTamperPoly s Δs 0 Δt =
      (∑ i : Fin d, Polynomial.C (Δs i) * Polynomial.X ^ (i.1 + 1)) - Polynomial.C Δt := by
  simp only [cdfpwTamperPoly, map_zero, add_zero, sub_self, zero_add, map_add, add_mul,
    add_sub_cancel_left]

/-- For every nonzero offset `(Δs, Δx, Δt) ≠ 0` and `((d + 2 : ℕ) : F) ≠ 0`,
`cdfpwTamperPoly` is strictly nonzero. -/
theorem cdfpwTamperPoly_ne_zero {F : Type*} [Field F] {d : ℕ}
    (hchar : ((d + 2 : ℕ) : F) ≠ 0)
    (s Δs : Fin d → F) (Δx Δt : F) (hΔ : (Δs, Δx, Δt) ≠ 0) :
    cdfpwTamperPoly s Δs Δx Δt ≠ 0 := by
  intro hp
  by_cases hdx : Δx ≠ 0
  · have h0 : (cdfpwTamperPoly s Δs Δx Δt).coeff (d + 1) = 0 := by simp [hp]
    rw [coeff_cdfpwTamperPoly_succ] at h0
    exact mul_ne_zero hchar hdx h0
  · push Not at hdx
    subst hdx
    rw [cdfpwTamperPoly_zero_dx] at hp
    by_cases hdt : Δt ≠ 0
    · have h0 : ((∑ i : Fin d, Polynomial.C (Δs i) * Polynomial.X ^ (i.1 + 1)) -
          Polynomial.C Δt).coeff 0 = 0 := by
        rw [hp, Polynomial.coeff_zero]
      rw [Polynomial.coeff_sub, coeff_finset_sum, Polynomial.coeff_C_zero] at h0
      have hsum0 :
          ∑ i : Fin d, (Polynomial.C (Δs i) * Polynomial.X ^ (i.1 + 1)).coeff 0 = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp
      rw [hsum0, zero_sub, neg_eq_zero] at h0
      exact hdt h0
    · push Not at hdt
      subst hdt
      have hds : Δs ≠ 0 := by
        intro hds0
        exact hΔ (by simp [hds0])
      have hex : ∃ j : Fin d, Δs j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hds (funext hall)
      rcases hex with ⟨j, hj⟩
      have hcoeff : ((∑ i : Fin d, Polynomial.C (Δs i) * Polynomial.X ^ (i.1 + 1)) -
          Polynomial.C (0 : F)).coeff (j.1 + 1) = 0 := by
        rw [hp, Polynomial.coeff_zero]
      rw [map_zero, sub_zero, coeff_finset_sum] at hcoeff
      have hval :
          ∑ i : Fin d, (Polynomial.C (Δs i) * Polynomial.X ^ (i.1 + 1)).coeff (j.1 + 1) =
            Δs j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
          simp [hne]
        · intro hjmem
          exact absurd (Finset.mem_univ j) hjmem
      rw [hval] at hcoeff
      exact hj hcoeff

/-- **CDFPW Theorem 2 (Strong non-`⊥` AMD):** over any finite field `F` with
`((d + 2 : ℕ) : F) ≠ 0`, `cdfpwAMD F d` detects every nonzero additive tampering offset
with failure probability at most `(d + 1) / |F|`. -/
theorem cdfpwAMD_isStrongAMDNonBot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) :
    (cdfpwAMD F d).toAMDCode.IsStrongAMDNonBot
      (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  rw [SystematicAMDCode.isStrongAMDNonBot_toAMDCode_iff]
  intro s Δs Δx Δt hΔ
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
    (p := cdfpwTamperPoly s Δs Δx Δt) (q := 0) (d := d + 1)
    (cdfpwTamperPoly_ne_zero hchar s Δs Δx Δt hΔ)
    (natDegree_cdfpwTamperPoly_le s Δs Δx Δt)
    (by simp) fun x hx => ?_
  simpa only [Polynomial.eval_zero, eval_cdfpwTamperPoly_eq_zero_iff, cdfpwAMD,
    Set.mem_ofPred_eq] using hx

/-- **CDFPW Theorem 2 (Strong AMD):** forgery probability of `cdfpwAMD F d` is at most
`(d + 1) / |F|`. -/
theorem cdfpwAMD_isStrongAMD {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) :
    (cdfpwAMD F d).toAMDCode.IsStrongAMD
      (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  (cdfpwAMD_isStrongAMDNonBot d hchar).isStrongAMD

/-- Real-valued form of CDFPW Theorem 2. -/
theorem cdfpwAMD_isStrongAMD_toReal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) (s : Fin d → F)
    (Δ : (Fin d → F) × F × F) :
    (((cdfpwAMD F d).toAMDCode.encode s).toOuterMeasure
        {c | (cdfpwAMD F d).toAMDCode.decode (c + Δ) ≠ none ∧
          (cdfpwAMD F d).toAMDCode.decode (c + Δ) ≠ some s}).toReal ≤
      ((d + 1 : ℕ) : ℝ) / Fintype.card F := by
  have h := cdfpwAMD_isStrongAMD d hchar s Δ
  have hfin : (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hreal := ENNReal.toReal_mono hfin h
  simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast] using hreal

/-! ### 4. Cubic Specialization (`d = 1`, Valid in Characteristic 2) and Vector Packings -/

/-- Scalar cubic CDFPW systematic AMD code `f(s, x) = x^3 + s * x`, valid over every finite
field of characteristic `≠ 3` (including all binary fields `GF(2^k)`). -/
def cdfpwCubicAMD (F : Type*) [CommRing F] : SystematicAMDCode F F F where
  tag s x := x ^ 3 + s * x

/-- Strict non-`⊥` security of `cdfpwCubicAMD F`: error at most `2 / |F|` when `(3 : F) ≠ 0`. -/
theorem cdfpwCubicAMD_isStrongAMDNonBot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : (3 : F) ≠ 0) :
    (cdfpwCubicAMD F).toAMDCode.IsStrongAMDNonBot ((2 : ℝ≥0∞) / Fintype.card F) := by
  rw [SystematicAMDCode.isStrongAMDNonBot_toAMDCode_iff]
  intro s Δs Δx Δt hΔ
  have hchar1 : ((1 + 2 : ℕ) : F) ≠ 0 := by simpa using hchar
  have hΔ' : ((fun _ : Fin 1 => Δs), Δx, Δt) ≠ 0 := by
    intro h0
    apply hΔ
    have h1 : (fun _ : Fin 1 => Δs) = 0 := congrArg Prod.fst h0
    have h2 : Δx = 0 := congrArg (fun p => p.2.1) h0
    have h3 : Δt = 0 := congrArg (fun p => p.2.2) h0
    have hds : Δs = 0 := by simpa using congrFun h1 0
    simp [hds, h2, h3]
  have h1 := (SystematicAMDCode.isStrongAMDNonBot_toAMDCode_iff (cdfpwAMD F 1) _).mp
    (cdfpwAMD_isStrongAMDNonBot 1 hchar1) (fun _ => s) (fun _ => Δs) Δx Δt hΔ'
  have hset :
      {x : F | (cdfpwCubicAMD F).tag (s + Δs) (x + Δx) = (cdfpwCubicAMD F).tag s x + Δt} =
        {x : F | (cdfpwAMD F 1).tag ((fun _ => s) + (fun _ => Δs)) (x + Δx) =
          (cdfpwAMD F 1).tag (fun _ => s) x + Δt} := by
    ext x
    simp [cdfpwCubicAMD, cdfpwAMD, cdfpwTag]
  rw [hset]
  simpa using h1

/-- Strong AMD security of `cdfpwCubicAMD F` (`error ≤ 2 / |F|`). -/
theorem cdfpwCubicAMD_isStrongAMD {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : (3 : F) ≠ 0) :
    (cdfpwCubicAMD F).toAMDCode.IsStrongAMD ((2 : ℝ≥0∞) / Fintype.card F) :=
  (cdfpwCubicAMD_isStrongAMDNonBot hchar).isStrongAMD

/-- Coordinatewise additive group equivalence `((Fin d → F) × F × F) ≃+ ((Fin d ⊕ Unit ⊕ Unit) → F)`
used to plug `cdfpwAMD` directly into coordinatewise linear secret sharing. -/
def cdfpwCoordEquiv (F : Type*) [AddCommGroup F] (d : ℕ) :
    ((Fin d → F) × F × F) ≃+ ((Fin d ⊕ Unit ⊕ Unit) → F) where
  toFun c := Sum.elim c.1 (Sum.elim (fun _ => c.2.1) (fun _ => c.2.2))
  invFun v := (fun i => v (Sum.inl i), v (Sum.inr (Sum.inl ())), v (Sum.inr (Sum.inr ())))
  left_inv c := by
    rcases c with ⟨s, x, t⟩
    rfl
  right_inv v := by
    ext k
    rcases k with i | (⟨⟩ | ⟨⟩) <;> rfl
  map_add' c₁ c₂ := by
    ext k
    rcases k with i | (⟨⟩ | ⟨⟩) <;> rfl

/-- Coordinatewise additive group equivalence `(F × F × F) ≃+ ((Unit ⊕ Unit ⊕ Unit) → F)`. -/
def cubicCoordEquiv (F : Type*) [AddCommGroup F] :
    (F × F × F) ≃+ ((Unit ⊕ Unit ⊕ Unit) → F) where
  toFun c := Sum.elim (fun _ => c.1) (Sum.elim (fun _ => c.2.1) (fun _ => c.2.2))
  invFun v := (v (Sum.inl ()), v (Sum.inr (Sum.inl ())), v (Sum.inr (Sum.inr ())))
  left_inv c := by
    rcases c with ⟨s, x, t⟩
    rfl
  right_inv v := by
    ext k
    rcases k with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> rfl
  map_add' c₁ c₂ := by
    ext k
    rcases k with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> rfl

/-- Vector-valued CDFPW AMD code with codeword group `(Fin d ⊕ Unit ⊕ Unit) → F`. -/
noncomputable def cdfpwVecAMD (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    AMDCode (Fin d → F) ((Fin d ⊕ Unit ⊕ Unit) → F) :=
  (cdfpwAMD F d).toAMDCode.mapGroup (cdfpwCoordEquiv F d)

/-- `cdfpwVecAMD F d` inherits strong non-`⊥` `(d + 1) / |F|`-AMD security. -/
theorem cdfpwVecAMD_isStrongAMDNonBot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) :
    (cdfpwVecAMD F d).IsStrongAMDNonBot (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  (cdfpwAMD_isStrongAMDNonBot d hchar).mapGroup (cdfpwCoordEquiv F d)

/-- `cdfpwVecAMD F d` inherits strong `(d + 1) / |F|`-AMD security. -/
theorem cdfpwVecAMD_isStrongAMD {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) :
    (cdfpwVecAMD F d).IsStrongAMD (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  (cdfpwAMD_isStrongAMD d hchar).mapGroup (cdfpwCoordEquiv F d)

/-- Vector-valued cubic CDFPW AMD code with codeword group `(Unit ⊕ Unit ⊕ Unit) → F`. -/
noncomputable def cdfpwCubicVecAMD (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    AMDCode F ((Unit ⊕ Unit ⊕ Unit) → F) :=
  (cdfpwCubicAMD F).toAMDCode.mapGroup (cubicCoordEquiv F)

/-- `cdfpwCubicVecAMD F` inherits strong non-`⊥` `2 / |F|`-AMD security. -/
theorem cdfpwCubicVecAMD_isStrongAMDNonBot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : (3 : F) ≠ 0) :
    (cdfpwCubicVecAMD F).IsStrongAMDNonBot ((2 : ℝ≥0∞) / Fintype.card F) :=
  (cdfpwCubicAMD_isStrongAMDNonBot hchar).mapGroup (cubicCoordEquiv F)

/-- `cdfpwCubicVecAMD F` inherits strong `2 / |F|`-AMD security. -/
theorem cdfpwCubicVecAMD_isStrongAMD {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : (3 : F) ≠ 0) :
    (cdfpwCubicVecAMD F).IsStrongAMD ((2 : ℝ≥0∞) / Fintype.card F) :=
  (cdfpwCubicAMD_isStrongAMD hchar).mapGroup (cubicCoordEquiv F)

/-! ### 5. Non-Vacuity and Tightness Examples -/

/-- Non-vacuity: over `ZMod 5`, `cdfpwCubicAMD` achieves strong AMD error at most `2 / 5 < 1`. -/
example : (cdfpwCubicAMD (ZMod 5)).toAMDCode.IsStrongAMD ((2 : ℝ≥0∞) / 5) := by
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa [ZMod.card] using cdfpwCubicAMD_isStrongAMD (F := ZMod 5) h3

/-- Exact tightness over `ZMod 5`: for `s = 1` and `Δ = (1, 1, 2)`, exactly `2` of the `5`
randomness values (`x = 3, 4`) escape detection, matching the upper bound `2 / 5`. -/
example :
    (Finset.univ.filter fun x : ZMod 5 =>
      (cdfpwCubicAMD (ZMod 5)).tag (1 + 1) (x + 1) =
        (cdfpwCubicAMD (ZMod 5)).tag 1 x + 2).card = 2 := by
  decide

/-- Non-vacuity of the weak-vs-strong separation over `ZMod 5`. -/
example :
    (weakQuadraticAMD (ZMod 5)).toAMDCode.IsWeakAMD ((1 : ℝ≥0∞) / 5) ∧
      ¬ (weakQuadraticAMD (ZMod 5)).toAMDCode.IsStrongAMD ((1 : ℝ≥0∞) / 5) := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by simpa [ZMod.card] using weakQuadraticAMD_isWeakAMD (ZMod 5) h2,
    not_isStrongAMD_weakQuadraticAMD (ZMod 5) ?_⟩
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Non-vacuity over the binary extension field `GF(8) = GaloisField 2 3` (characteristic `2`):
`cdfpwCubicAMD` achieves strict non-`⊥` tamper-detection error at most `2 / 8 = 1 / 4`
(for every `Fintype` instance, e.g. `Fintype.ofFinite`). -/
example [Fintype (GaloisField 2 3)] [DecidableEq (GaloisField 2 3)] :
    (cdfpwCubicAMD (GaloisField 2 3)).toAMDCode.IsStrongAMDNonBot ((1 : ℝ≥0∞) / 4) := by
  have h3 : (3 : GaloisField 2 3) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : GaloisField 2 3) = 0 := by exact_mod_cast h
    have hdvd := (CharP.cast_eq_zero_iff (GaloisField 2 3) 2 3).mp h'
    omega
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)]
    norm_num
  have h := cdfpwCubicAMD_isStrongAMDNonBot h3
  rw [hcard] at h
  refine h.mono (le_of_eq ?_)
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end AMDCode

end PaperLib.InformationTheory.Cryptography
