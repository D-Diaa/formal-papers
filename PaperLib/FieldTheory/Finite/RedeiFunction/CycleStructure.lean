module

public import PaperLib.FieldTheory.Finite.RedeiFunction.Basic
public import PaperLib.FieldTheory.Finite.RedeiFunction.CyclicPerm
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.NumberTheory.Chebotarev.Gassmann.Basic

/-!
# Cycle Structure of Rédei Permutations over Finite Fields

This module develops the Qureshi–Panario permutation, fixed-point, cycle-decomposition, and
domain-transfer theory for Rédei rational functions $R_{m, a} : \mathbb{P}^1(F) \to \mathbb{P}^1(F)$
over finite fields $F$ of odd characteristic ($\mathrm{char}(F) \neq 2$):

1. **Rédei modulus (`PaperLib.FiniteField.redeiModulus`)**: defines
   $M_F(a) = |F| - \chi(a) \in \mathbb{N}$ ($|F| - 1$ on nonzero squares, $|F| + 1$ on nonsquares),
   with cast, positivity, `NeZero`, parity, and coprimality properties.
2. **Permutation and congruence criteria (`PaperLib.P1.bijective_redeiMap_iff`,
   `PaperLib.P1.redeiPerm`, `PaperLib.P1.redeiMap_eq_iff`, `PaperLib.P1.redeiPerm_eq_iff`)**:
   proves $R_{m, a}$ permutes $\mathbb{P}^1(F)$ iff $\gcd(m, |F| - \chi(a)) = 1$ and
   $R_{m, a} = R_{n, a}$ ($m, n \ge 1$) iff $m \equiv n \pmod{|F| - \chi(a)}$.
3. **Fixed points, cycle decomposition, and comparison (`PaperLib.P1.natCard_fixedPoints_redeiMap`,
   `PaperLib.P1.natCard_fixedBy_redeiPerm_pow`, `PaperLib.P1.fullCycleType_redeiPerm`,
   `PaperLib.P1.fullCycleType_redeiPerm_eq_iff`)**: proves
   $|\mathrm{Fix}(R_{m, a}^{[r]})| = \gcd(m^r - 1, |F| - \chi(a)) + \chi(a) + 1$, the divisor-sum
   full cycle decomposition, and the iterated fixed-point comparison criterion.
4. **Split and non-split domain transfer (`PaperLib.P1.redeiDomainPerm`,
   `PaperLib.P1.fullCycleType_redeiPerm_sq`, `PaperLib.P1.fullCycleType_redeiDomainPerm_eq_powPerm`,
   `PaperLib.P1.fullCycleType_redeiDomainPerm_eq_mulPerm`,
   `PaperLib.P1.fullCycleType_redeiPerm_of_not_isSquare_eq_powPerm`,
   `PaperLib.P1.fullCycleType_redeiPerm_of_not_isSquare_eq_mulPerm`)**: transfers cycle structures
   across $\mathbb{P}^1(F)$, $\mathbb{D}_F(\alpha)$, $F^\times$, $U_{|F|+1}(F, E)$, and
   $\mathbb{Z}/(|F| \mp 1)\mathbb{Z}$, with concrete witnesses on `ZMod 7`.

## Main declarations

* `PaperLib.FiniteField.redeiModulus`, `PaperLib.FiniteField.redeiModulus_of_isSquare`,
  `PaperLib.FiniteField.redeiModulus_of_not_isSquare`, `PaperLib.FiniteField.coe_redeiModulus`,
  `PaperLib.FiniteField.redeiModulus_pos`, `PaperLib.FiniteField.two_le_redeiModulus`,
  `PaperLib.FiniteField.even_redeiModulus`.
* `PaperLib.P1.bijective_redeiMap_iff`, `PaperLib.P1.redeiPerm`, `PaperLib.P1.redeiMap_eq_iff`,
  `PaperLib.P1.redeiPerm_eq_iff`, `PaperLib.P1.natCard_fixedPoints_redeiMap`,
  `PaperLib.P1.natCard_fixedBy_redeiPerm_pow`.
* `PaperLib.P1.redeiDomainPerm`, `PaperLib.P1.fullCycleType_redeiPerm_sq`,
  `PaperLib.P1.cycleType_redeiPerm_sq`, `PaperLib.P1.fullCycleType_redeiDomainPerm_eq_powPerm`,
  `PaperLib.P1.fullCycleType_redeiDomainPerm_eq_mulPerm`,
  `PaperLib.P1.fullCycleType_redeiPerm_of_not_isSquare_eq_powPerm`,
  `PaperLib.P1.fullCycleType_redeiPerm_of_not_isSquare_eq_mulPerm`.
* `PaperLib.P1.fullCycleType_redeiPerm_eq_add_mulPerm`,
  `PaperLib.P1.cycleType_redeiPerm_eq_mulPerm`, `PaperLib.P1.fullCycleType_redeiPerm`,
  `PaperLib.P1.fullCycleType_redeiPerm_eq_iff`,
  `PaperLib.P1.fullCycleType_redeiPerm_eq_iff_of_quadraticChar_eq`.

## References

* C. Qureshi and D. Panario, *Rédei Actions on Finite Fields and Multiplication Map in Cyclic
  Group*, SIAM Journal on Discrete Mathematics (2015), doi:10.1137/140993338.
* L. Carlitz, *A note on permutation functions over a finite field*, Duke Mathematical Journal
  (1962), doi:10.1215/s0012-7094-62-02931-9.
* R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press (1996),
  doi:10.1017/cbo9780511525926.
-/

public section

namespace PaperLib

/-! ### 1. Rédei Modulus and Decidable Domain Instances -/

namespace FiniteField

private lemma two_le_natCard_field (K : Type*) [Field K] [Finite K] : 2 ≤ Nat.card K :=
  Finite.one_lt_card

/-- Scoped `NeZero` instance on `Nat.card K - 1` for any finite field $K$. -/
scoped instance instNeZeroNatCardSubOne (K : Type*) [Field K] [Finite K] :
    NeZero (Nat.card K - 1) :=
  ⟨by have := two_le_natCard_field K; omega⟩

/-- Decidable membership in `PaperLib.FiniteField.normOneSubgroup K E` when $K$ is finite and $E$
has decidable equality. -/
instance instDecidablePredMemNormOneSubgroup (K E : Type*) [Fintype K] [Field E]
    [DecidableEq E] : DecidablePred (· ∈ normOneSubgroup K E) :=
  fun u ↦ decidable_of_iff (u ^ (Fintype.card K + 1) = 1)
    (by dsimp only; rw [mem_normOneSubgroup_iff, Nat.card_eq_fintype_card])

section RedeiModulus

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The **Rédei modulus** $M_F(a) = |F| - \chi(a) \in \mathbb{N}$ of $a \in F$ ($|F| - 1$ on nonzero
squares, $|F| + 1$ on nonsquares, and $|F|$ at $0$). -/
noncomputable def redeiModulus (a : F) : ℕ := ((Nat.card F : ℤ) - quadraticChar F a).toNat

/-- Definitional unfolding of `PaperLib.FiniteField.redeiModulus`. -/
theorem redeiModulus_def (a : F) :
    redeiModulus F a = ((Nat.card F : ℤ) - quadraticChar F a).toNat := by rfl

variable {F}

/-- At $a = 0$, `PaperLib.FiniteField.redeiModulus F 0` equals $|F|$. -/
@[simp] theorem redeiModulus_zero : redeiModulus F 0 = Nat.card F := by
  rw [redeiModulus_def, quadraticChar_zero, sub_zero, Int.toNat_natCast]

/-- For a nonzero square $a \in F^\times$, `PaperLib.FiniteField.redeiModulus F a` equals
$|F| - 1$. -/
theorem redeiModulus_of_isSquare {a : F} (ha : a ≠ 0) (hsq : IsSquare a) :
    redeiModulus F a = Nat.card F - 1 := by
  rw [redeiModulus_def, (quadraticChar_one_iff_isSquare ha).mpr hsq]; omega

/-- For $\alpha \in F^\times$, `PaperLib.FiniteField.redeiModulus F (α ^ 2)` equals $|F| - 1$. -/
theorem redeiModulus_sq {α : F} (hα : α ≠ 0) : redeiModulus F (α ^ 2) = Nat.card F - 1 :=
  redeiModulus_of_isSquare (pow_ne_zero 2 hα) ⟨α, sq α⟩

/-- At $a = 1$, `PaperLib.FiniteField.redeiModulus F 1` equals $|F| - 1$. -/
@[simp] theorem redeiModulus_one : redeiModulus F 1 = Nat.card F - 1 :=
  redeiModulus_of_isSquare one_ne_zero IsSquare.one

/-- For a nonsquare $a \in F$, `PaperLib.FiniteField.redeiModulus F a` equals $|F| + 1$. -/
theorem redeiModulus_of_not_isSquare {a : F} (hnsq : ¬ IsSquare a) :
    redeiModulus F a = Nat.card F + 1 := by
  rw [redeiModulus_def, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]; omega

/-- Integer-cast identity `(PaperLib.FiniteField.redeiModulus F a : ℤ) = |F| - quadraticChar F a`
for every $a \in F$. -/
theorem coe_redeiModulus (a : F) :
    (redeiModulus F a : ℤ) = (Nat.card F : ℤ) - quadraticChar F a := by
  have hcard : 2 ≤ Nat.card F := two_le_natCard_field F
  rw [redeiModulus_def]; rcases quadraticChar_isQuadratic F a with h | h | h <;> omega

/-- `PaperLib.FiniteField.redeiModulus F a` is strictly positive for every $a \in F$. -/
theorem redeiModulus_pos (a : F) : 0 < redeiModulus F a := by
  have hcard : 2 ≤ Nat.card F := two_le_natCard_field F
  rw [redeiModulus_def]; rcases quadraticChar_isQuadratic F a with h | h | h <;> omega

/-- Canonical `NeZero` instance on `PaperLib.FiniteField.redeiModulus F a`. -/
instance instNeZeroRedeiModulus (a : F) : NeZero (redeiModulus F a) := ⟨(redeiModulus_pos a).ne'⟩

/-- Over a finite field $F$ of odd characteristic, `2 ≤ PaperLib.FiniteField.redeiModulus F a` for
every $a \in F$. -/
theorem two_le_redeiModulus (hchar : ringChar F ≠ 2) (a : F) : 2 ≤ redeiModulus F a := by
  have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hodd : Fintype.card F % 2 = 1 := _root_.FiniteField.odd_card_of_char_ne_two hchar
  rw [redeiModulus_def, Nat.card_eq_fintype_card]
  rcases quadraticChar_isQuadratic F a with h | h | h <;> omega

/-- When `ringChar F ≠ 2`, `PaperLib.FiniteField.redeiModulus F a` is even for every
$a \in F^\times$. -/
theorem even_redeiModulus (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    Even (redeiModulus F a) := by
  have hodd : Fintype.card F % 2 = 1 := _root_.FiniteField.odd_card_of_char_ne_two hchar
  rw [Nat.even_iff, redeiModulus_def, Nat.card_eq_fintype_card]
  rcases quadraticChar_dichotomy ha with h | h <;> omega

/-- When `ringChar F ≠ 2`, any $m$ coprime to `PaperLib.FiniteField.redeiModulus F a` satisfies
$0 < m$. -/
theorem pos_of_coprime_redeiModulus (hchar : ringChar F ≠ 2) {a : F} {m : ℕ}
    (hcop : Nat.Coprime m (redeiModulus F a)) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : redeiModulus F a = 1 := (Nat.coprime_zero_left _).mp hcop
    have h2 : 2 ≤ redeiModulus F a := two_le_redeiModulus hchar a; omega
  · exact hm

/-- When `ringChar F ≠ 2` and $a \in F^\times$, any $m$ coprime to
`PaperLib.FiniteField.redeiModulus F a` is odd. -/
theorem odd_of_coprime_redeiModulus (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (redeiModulus F a)) : Odd m := by
  by_contra hnot
  have hdvd : 2 ∣ Nat.gcd m (redeiModulus F a) :=
    Nat.dvd_gcd (Nat.not_odd_iff_even.mp hnot).two_dvd (even_redeiModulus hchar ha).two_dvd
  rw [hcop] at hdvd; omega

end RedeiModulus

end FiniteField

namespace P1

open scoped PaperLib.FiniteField

/-- Membership in `PaperLib.P1.redeiDomain α` is decidable when $K$ has decidable equality. -/
instance instDecidablePredMemRedeiDomain {K : Type*} [Field K] [DecidableEq K] (α : K) :
    DecidablePred (· ∈ P1.redeiDomain α) :=
  fun z ↦ decidable_of_iff (z ≠ _root_.P1.finite α ∧ z ≠ _root_.P1.finite (-α))
    P1.mem_redeiDomain_iff.symm

/-! ### 2. Private Set-Restriction and Conjugacy Helpers -/

section RestrictHelpers

private lemma bijective_iff_of_intertwine {X Y : Type*} (e : X ≃ Y) {f : X → X} (g : Y → Y)
    (h : ∀ x, e (f x) = g (e x)) : Function.Bijective f ↔ Function.Bijective g := by
  have hcomp : g ∘ e = e ∘ f := funext fun x ↦ (h x).symm
  rw [← e.bijective.of_comp_iff' f, ← hcomp, e.bijective.of_comp_iff]

private lemma eq_iff_of_intertwine {X Y : Type*} (e : X ≃ Y) {f₁ f₂ : X → X} (g₁ g₂ : Y → Y)
    (h₁ : ∀ x, e (f₁ x) = g₁ (e x)) (h₂ : ∀ x, e (f₂ x) = g₂ (e x)) : f₁ = f₂ ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ funext fun y ↦ ?_, fun h ↦ funext fun x ↦ e.injective ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y; rw [← h₁, ← h₂, congrFun h]
  · rw [h₁, h₂, congrFun h]

private noncomputable def fixedPointsCongr {X Y : Type*} (e : X ≃ Y) {f : X → X} (g : Y → Y)
    (h : ∀ x, e (f x) = g (e x)) : Function.fixedPoints f ≃ Function.fixedPoints g where
  toFun z := ⟨e z.1, by rw [Function.mem_fixedPoints_iff, ← h, z.2]⟩
  invFun u := ⟨e.symm u.1, e.injective (by rw [h, e.apply_symm_apply]; exact u.2)⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv u := Subtype.ext (e.apply_symm_apply u.1)

private lemma bijective_iff_subtypeMap {X : Type*} {S : Set X} {g : X → X}
    (hg_in : ∀ x ∈ S, g x ∈ S) (hg_out : ∀ x ∉ S, g x = x) :
    Function.Bijective g ↔ Function.Bijective (fun x : S ↦ (⟨g x.1, hg_in x.1 x.2⟩ : S)) := by
  classical
  refine ⟨fun hg ↦ ⟨fun x y hxy ↦ Subtype.ext (hg.1 (congrArg Subtype.val hxy)), fun y ↦ ?_⟩,
    fun hbij ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hg.2 y.1
    by_cases hxS : x ∈ S
    · exact ⟨⟨x, hxS⟩, Subtype.ext hx⟩
    · exact False.elim (hxS (by rw [← hg_out x hxS, hx]; exact y.2))
  · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact congrArg Subtype.val (hbij.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))
    · exact False.elim (hy (by rw [← hg_out y hy, ← hxy]; exact hg_in x hx))
    · exact False.elim (hx (by rw [← hg_out x hx, hxy]; exact hg_in y hy))
    · rw [← hg_out x hx, hxy, hg_out y hy]
  · by_cases hy : y ∈ S
    · obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩; exact ⟨x.1, congrArg Subtype.val hx⟩
    · exact ⟨y, hg_out y hy⟩

private lemma eq_iff_subtypeMap_eq {X : Type*} {S : Set X} {g₁ g₂ : X → X}
    (h₁_in : ∀ x ∈ S, g₁ x ∈ S) (h₁_out : ∀ x ∉ S, g₁ x = x)
    (h₂_in : ∀ x ∈ S, g₂ x ∈ S) (h₂_out : ∀ x ∉ S, g₂ x = x) :
    g₁ = g₂ ↔ (fun x : S ↦ (⟨g₁ x.1, h₁_in x.1 x.2⟩ : S)) =
      (fun x : S ↦ (⟨g₂ x.1, h₂_in x.1 x.2⟩ : S)) := by
  classical
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ funext fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · exact congrArg Subtype.val (congrFun h ⟨x, hx⟩)
  · rw [h₁_out x hx, h₂_out x hx]

private noncomputable def fixedPointsEquivSumCompl {X : Type*} {S : Set X} {g : X → X}
    (hg_in : ∀ x ∈ S, g x ∈ S) (hg_out : ∀ x ∉ S, g x = x) :
    Function.fixedPoints g ≃
      Function.fixedPoints (fun x : S ↦ (⟨g x.1, hg_in x.1 x.2⟩ : S)) ⊕ {x : X // x ∉ S} := by
  classical
  exact {
    toFun := fun z ↦
      if hz : z.1 ∈ S then Sum.inl ⟨⟨z.1, hz⟩, Subtype.ext z.2⟩ else Sum.inr ⟨z.1, hz⟩
    invFun := fun
      | Sum.inl x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      | Sum.inr x => ⟨x.1, hg_out x.1 x.2⟩
    left_inv := fun ⟨z, hz⟩ ↦ by dsimp only; split_ifs with h <;> rfl
    right_inv := fun | Sum.inl ⟨⟨_, hxS⟩, _⟩ => by simp [hxS] | Sum.inr ⟨_, hxS⟩ => by simp [hxS] }

private lemma redeiMap_notMem_redeiDomain {K : Type*} [Field K] {α : K} (hα : α ≠ 0)
    (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 0 < m) (z : _root_.P1 K) (hz : z ∉ P1.redeiDomain α) :
    P1.redeiMap m (α ^ 2) z = z := by
  rw [P1.mem_redeiDomain_iff, not_and_or, not_not, not_not] at hz
  rcases hz with rfl | rfl <;>
    [exact P1.redeiMap_finite_self hα h2 hm; exact P1.redeiMap_finite_neg_self hα h2 hm]

private noncomputable def complRedeiDomainEquivBool {K : Type*} [Field K] {α : K} (hα : α ≠ 0)
    (h2 : (2 : K) ≠ 0) : {z : _root_.P1 K // z ∉ P1.redeiDomain α} ≃ Bool := by
  classical
  have hne : _root_.P1.finite (-α) ≠ _root_.P1.finite α := by
    rw [ne_eq, _root_.P1.finite_inj]
    exact fun h ↦ mul_ne_zero h2 hα (by linear_combination -h)
  exact {
    toFun := fun z ↦ decide (z.1 = _root_.P1.finite α)
    invFun := fun b ↦
      if b then ⟨_root_.P1.finite α, by simp [P1.mem_redeiDomain_iff]⟩
      else ⟨_root_.P1.finite (-α), by simp [P1.mem_redeiDomain_iff]⟩
    left_inv := fun ⟨z, hz⟩ ↦ by
      have hz' := hz; rw [P1.mem_redeiDomain_iff, not_and_or, not_not, not_not] at hz'
      rcases hz' with rfl | rfl <;> simp [hne]
    right_inv := fun b ↦ by cases b <;> simp [hne] }

private lemma natCard_compl_redeiDomain {K : Type*} [Field K] {α : K} (hα : α ≠ 0)
    (h2 : (2 : K) ≠ 0) : Nat.card {z : _root_.P1 K // z ∉ P1.redeiDomain α} = 2 := by
  rw [Nat.card_congr (complRedeiDomainEquivBool hα h2)]; simp

private lemma fullCycleType_mulPerm_congr {N₁ N₂ m : ℕ} [NeZero N₁] [NeZero N₂]
    (hN : N₁ = N₂) (h₁ : Nat.Coprime m N₁) (h₂ : Nat.Coprime m N₂) :
    (ZMod.mulPerm h₁).fullCycleType = (ZMod.mulPerm h₂).fullCycleType := by subst hN; rfl

private lemma cayleySplitEquiv_redeiMap_powMap {K : Type*} [Field K] {α : K} (hα : α ≠ 0)
    (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 0 < m) (z : P1.redeiDomain α) :
    P1.cayleySplitEquiv hα h2 ⟨P1.redeiMap m (α ^ 2) z.1,
      P1.redeiMap_mem_redeiDomain hα h2 hm z.2⟩ =
      IsCyclic.powMap m (P1.cayleySplitEquiv hα h2 z) := by
  rw [IsCyclic.powMap_apply]; exact P1.cayleySplitEquiv_redeiMap hα h2 hm z

private lemma cayleyNonsplitExtEquiv_redeiMap_powMap {F : Type*} [Field F] [Finite F] {a : F}
    (hnsq : ¬ IsSquare a) {m : ℕ} (hm : 0 < m) (z : _root_.P1 F) :
    P1.cayleyNonsplitExtEquiv hnsq (P1.redeiMap m a z) =
      IsCyclic.powMap m (P1.cayleyNonsplitExtEquiv hnsq z) := by
  rw [IsCyclic.powMap_apply]; exact P1.cayleyNonsplitExtEquiv_redeiMap hnsq hm z

end RestrictHelpers

/-! ### 3. Qureshi–Panario Bijectivity, Bundled Permutation, and Congruence -/

section PermAndCongruence

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Qureshi–Panario permutation criterion**: over a finite field $F$ of odd characteristic and
$a \in F^\times$, the Rédei map $R_{m, a} : \mathbb{P}^1(F) \to \mathbb{P}^1(F)$ is bijective if
and only if $\gcd(m, |F| - \chi(a)) = 1$. -/
theorem bijective_redeiMap_iff (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ} :
    Function.Bijective (P1.redeiMap m a) ↔ Nat.Coprime m (FiniteField.redeiModulus F a) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun hbij ↦ False.elim (_root_.P1.finite_ne_infty 0 (hbij.1 (by simp))), fun hcop ↦ ?_⟩
    exact absurd (FiniteField.pos_of_coprime_redeiModulus hchar hcop) (lt_irrefl 0)
  · have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    by_cases hsq : IsSquare a
    · obtain ⟨α, hα_mul⟩ := hsq
      have ha_sq : a = α ^ 2 := by rw [hα_mul, sq]
      have hα : α ≠ 0 := by rintro rfl; exact ha (by simp [ha_sq])
      rw [FiniteField.redeiModulus_of_isSquare ha ⟨α, hα_mul⟩, ha_sq,
        bijective_iff_subtypeMap (fun _ hz ↦ P1.redeiMap_mem_redeiDomain hα h2 hm hz)
          (redeiMap_notMem_redeiDomain hα h2 hm),
        bijective_iff_of_intertwine (P1.cayleySplitEquiv hα h2) (IsCyclic.powMap m)
          (cayleySplitEquiv_redeiMap_powMap hα h2 hm),
        IsCyclic.bijective_powMap_iff, Nat.card_units]
    · rw [FiniteField.redeiModulus_of_not_isSquare hsq,
        ← FiniteField.natCard_normOneSubgroup_extension_ringChar F,
        bijective_iff_of_intertwine (P1.cayleyNonsplitExtEquiv hsq) (IsCyclic.powMap m)
          (cayleyNonsplitExtEquiv_redeiMap_powMap hsq hm),
        IsCyclic.bijective_powMap_iff]

/-- The **Rédei permutation** on $\mathbb{P}^1(F)$ induced by `PaperLib.P1.redeiMap m a` when
$\mathrm{char}(F) \neq 2$, $a \in F^\times$, and $\gcd(m, |F| - \chi(a)) = 1$. -/
noncomputable def redeiPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) : Equiv.Perm (_root_.P1 F) :=
  Equiv.ofBijective (P1.redeiMap m a) ((P1.bijective_redeiMap_iff hchar ha).mpr hcop)

/-- Definitional unfolding of `PaperLib.P1.redeiPerm` via `Equiv.ofBijective`. -/
theorem redeiPerm_def (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) :
    P1.redeiPerm hchar ha hcop =
      Equiv.ofBijective (P1.redeiMap m a) ((P1.bijective_redeiMap_iff hchar ha).mpr hcop) := by rfl

/-- Pointwise evaluation of `PaperLib.P1.redeiPerm` at $z \in \mathbb{P}^1(F)$. -/
@[simp, grind =] theorem redeiPerm_apply (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) (z : _root_.P1 F) :
    P1.redeiPerm hchar ha hcop z = P1.redeiMap m a z := by rfl

/-- Coercing `PaperLib.P1.redeiPerm` to a function recovers `PaperLib.P1.redeiMap m a`. -/
theorem coe_redeiPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) :
    (P1.redeiPerm hchar ha hcop : _root_.P1 F → _root_.P1 F) = P1.redeiMap m a := by rfl

/-- At $m = 1$, `PaperLib.P1.redeiPerm` is the identity permutation on $\mathbb{P}^1(F)$. -/
@[simp] theorem redeiPerm_one (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    (hcop : Nat.Coprime 1 (FiniteField.redeiModulus F a)) :
    P1.redeiPerm hchar ha hcop = 1 := by ext z; simp

/-- Semigroup compatibility of `PaperLib.P1.redeiPerm` with multiplication of coprime exponents. -/
theorem redeiPerm_mul (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m n : ℕ}
    (hm : Nat.Coprime m (FiniteField.redeiModulus F a))
    (hn : Nat.Coprime n (FiniteField.redeiModulus F a)) :
    P1.redeiPerm hchar ha (hm.mul_left hn) =
      P1.redeiPerm hchar ha hm * P1.redeiPerm hchar ha hn := by
  ext z; rw [Equiv.Perm.mul_apply, redeiPerm_apply, redeiPerm_apply, redeiPerm_apply,
    P1.redeiMap_redeiMap (Ring.two_ne_zero hchar) ha
      (FiniteField.pos_of_coprime_redeiModulus hchar hm)
      (FiniteField.pos_of_coprime_redeiModulus hchar hn)]

/-- Pointwise evaluation of the $r$-th power of `PaperLib.P1.redeiPerm` on $\mathbb{P}^1(F)$. -/
@[simp, grind =] theorem redeiPerm_pow_apply (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) (r : ℕ) (z : _root_.P1 F) :
    (P1.redeiPerm hchar ha hcop ^ r) z = P1.redeiMap (m ^ r) a z := by
  rw [Equiv.Perm.coe_pow, coe_redeiPerm, P1.redeiMap_iterate (Ring.two_ne_zero hchar) ha
    (FiniteField.pos_of_coprime_redeiModulus hchar hcop)]

/-- Power law `(PaperLib.P1.redeiPerm hchar ha hcop) ^ r =`
`PaperLib.P1.redeiPerm hchar ha (hcop.pow_left r)`. -/
theorem redeiPerm_pow (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) (r : ℕ) :
    P1.redeiPerm hchar ha hcop ^ r = P1.redeiPerm hchar ha (hcop.pow_left r) := by ext z; simp

/-- **Functional periodicity of Rédei maps**: over a finite field $F$ of odd characteristic and
$a \in F^\times$, for all $0 < m$ and $0 < n$, $R_{m, a} = R_{n, a}$ on $\mathbb{P}^1(F)$ if and
only if $m \equiv n \pmod{|F| - \chi(a)}$. -/
theorem redeiMap_eq_iff (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    P1.redeiMap m a = P1.redeiMap n a ↔ m ≡ n [MOD FiniteField.redeiModulus F a] := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  by_cases hsq : IsSquare a
  · obtain ⟨α, hα_mul⟩ := hsq
    have ha_sq : a = α ^ 2 := by rw [hα_mul, sq]
    have hα : α ≠ 0 := by rintro rfl; exact ha (by simp [ha_sq])
    rw [FiniteField.redeiModulus_of_isSquare ha ⟨α, hα_mul⟩, ha_sq,
      eq_iff_subtypeMap_eq (fun _ hz ↦ P1.redeiMap_mem_redeiDomain hα h2 hm hz)
        (redeiMap_notMem_redeiDomain hα h2 hm)
        (fun _ hz ↦ P1.redeiMap_mem_redeiDomain hα h2 hn hz)
        (redeiMap_notMem_redeiDomain hα h2 hn),
      eq_iff_of_intertwine (P1.cayleySplitEquiv hα h2) (IsCyclic.powMap m) (IsCyclic.powMap n)
        (cayleySplitEquiv_redeiMap_powMap hα h2 hm) (cayleySplitEquiv_redeiMap_powMap hα h2 hn),
      IsCyclic.powMap_eq_iff, Nat.card_units]
  · rw [FiniteField.redeiModulus_of_not_isSquare hsq,
      ← FiniteField.natCard_normOneSubgroup_extension_ringChar F,
      eq_iff_of_intertwine (P1.cayleyNonsplitExtEquiv hsq) (IsCyclic.powMap m) (IsCyclic.powMap n)
        (cayleyNonsplitExtEquiv_redeiMap_powMap hsq hm)
        (cayleyNonsplitExtEquiv_redeiMap_powMap hsq hn),
      IsCyclic.powMap_eq_iff]

/-- Two Rédei permutations `PaperLib.P1.redeiPerm hchar ha hm_cop` and
`PaperLib.P1.redeiPerm hchar ha hn_cop` are equal if and only if
$m \equiv n \pmod{|F| - \chi(a)}$. -/
theorem redeiPerm_eq_iff (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m n : ℕ}
    (hm_cop : Nat.Coprime m (FiniteField.redeiModulus F a))
    (hn_cop : Nat.Coprime n (FiniteField.redeiModulus F a)) :
    P1.redeiPerm hchar ha hm_cop = P1.redeiPerm hchar ha hn_cop ↔
      m ≡ n [MOD FiniteField.redeiModulus F a] := by
  rw [Equiv.ext_iff, ← funext_iff, coe_redeiPerm, coe_redeiPerm,
    redeiMap_eq_iff hchar ha (FiniteField.pos_of_coprime_redeiModulus hchar hm_cop)
      (FiniteField.pos_of_coprime_redeiModulus hchar hn_cop)]

end PermAndCongruence

/-! ### 4. Fixed-Point and Iterated Fixed-Point Counts -/

section FixedPoints

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Qureshi–Panario fixed-point count ($\mathbb{N}$ form)**: over a finite field $F$ of odd
characteristic, $a \in F^\times$, and $0 < m$, the number of fixed points of $R_{m, a}$ in
$\mathbb{P}^1(F)$ equals $\gcd(m - 1, |F| - \chi(a)) + \mathrm{toNat}(1 + \chi(a))$. -/
theorem natCard_fixedPoints_redeiMap_nat (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hm : 0 < m) :
    Nat.card (Function.fixedPoints (P1.redeiMap m a)) =
      Nat.gcd (m - 1) (FiniteField.redeiModulus F a) + (1 + quadraticChar F a).toNat := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  by_cases hsq : IsSquare a
  · obtain ⟨α, hα_mul⟩ := hsq
    have ha_sq : a = α ^ 2 := by rw [hα_mul, sq]
    have hα : α ≠ 0 := by rintro rfl; exact ha (by simp [ha_sq])
    have hχ : quadraticChar F a = 1 := (quadraticChar_one_iff_isSquare ha).mpr ⟨α, hα_mul⟩
    rw [FiniteField.redeiModulus_of_isSquare ha ⟨α, hα_mul⟩, hχ, ha_sq,
      Nat.card_congr (fixedPointsEquivSumCompl
        (fun _ hz ↦ P1.redeiMap_mem_redeiDomain hα h2 hm hz)
        (redeiMap_notMem_redeiDomain hα h2 hm)),
      Nat.card_sum, natCard_compl_redeiDomain hα h2,
      Nat.card_congr (fixedPointsCongr (P1.cayleySplitEquiv hα h2) (IsCyclic.powMap m)
        (cayleySplitEquiv_redeiMap_powMap hα h2 hm)),
      IsCyclic.natCard_fixedPoints_powMap hm, Nat.card_units]; rfl
  · have hχ : quadraticChar F a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
    rw [FiniteField.redeiModulus_of_not_isSquare hsq, hχ,
      Nat.card_congr (fixedPointsCongr (P1.cayleyNonsplitExtEquiv hsq) (IsCyclic.powMap m)
        (cayleyNonsplitExtEquiv_redeiMap_powMap hsq hm)),
      IsCyclic.natCard_fixedPoints_powMap hm,
      FiniteField.natCard_normOneSubgroup_extension_ringChar F]; simp

/-- **Qureshi–Panario fixed-point count ($\mathbb{Z}$ form)**: over a finite field $F$ of odd
characteristic, $a \in F^\times$, and $0 < m$,
$|\mathrm{Fix}(R_{m, a})| = \gcd(m - 1, |F| - \chi(a)) + \chi(a) + 1$. -/
theorem natCard_fixedPoints_redeiMap (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hm : 0 < m) : (Nat.card (Function.fixedPoints (P1.redeiMap m a)) : ℤ) =
      Nat.gcd (m - 1) (FiniteField.redeiModulus F a) + quadraticChar F a + 1 := by
  rw [natCard_fixedPoints_redeiMap_nat hchar ha hm]
  rcases quadraticChar_dichotomy ha with h | h <;> omega

/-- **Iterated Rédei fixed-point count ($\mathbb{N}$ form)**: for $0 < m$ and every $r \in
\mathbb{N}$, $|\mathrm{Fix}(R_{m, a}^{[r]})| = \gcd(m^r - 1, |F| - \chi(a)) +
\mathrm{toNat}(1 + \chi(a))$. -/
theorem natCard_fixedPoints_redeiMap_iterate_nat (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    {m : ℕ} (hm : 0 < m) (r : ℕ) : Nat.card (Function.fixedPoints ((P1.redeiMap m a)^[r])) =
      Nat.gcd (m ^ r - 1) (FiniteField.redeiModulus F a) + (1 + quadraticChar F a).toNat := by
  rw [funext (P1.redeiMap_iterate (Ring.two_ne_zero hchar) ha hm r),
    natCard_fixedPoints_redeiMap_nat hchar ha (pow_pos hm r)]

/-- **Iterated Rédei fixed-point count ($\mathbb{Z}$ form)**: for $0 < m$ and every $r \in
\mathbb{N}$, $|\mathrm{Fix}(R_{m, a}^{[r]})| = \gcd(m^r - 1, |F| - \chi(a)) + \chi(a) + 1$. -/
theorem natCard_fixedPoints_redeiMap_iterate (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (Nat.card (Function.fixedPoints ((P1.redeiMap m a)^[r])) : ℤ) =
      Nat.gcd (m ^ r - 1) (FiniteField.redeiModulus F a) + quadraticChar F a + 1 := by
  rw [natCard_fixedPoints_redeiMap_iterate_nat hchar ha hm r]
  rcases quadraticChar_dichotomy ha with h | h <;> omega

/-- **Fixed-point count of `(PaperLib.P1.redeiPerm hchar ha hcop) ^ r` ($\mathbb{N}$ form)**: for
every $r \in \mathbb{N}$, the number of points in $\mathbb{P}^1(F)$ fixed by the $r$-th power of
`PaperLib.P1.redeiPerm` equals
$\gcd(m^r - 1, |F| - \chi(a)) + \mathrm{toNat}(1 + \chi(a))$. -/
theorem natCard_fixedBy_redeiPerm_pow_nat (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) (r : ℕ) :
    Nat.card (MulAction.fixedBy (_root_.P1 F) (P1.redeiPerm hchar ha hcop ^ r)) =
      Nat.gcd (m ^ r - 1) (FiniteField.redeiModulus F a) + (1 + quadraticChar F a).toNat := by
  have hm : 0 < m := FiniteField.pos_of_coprime_redeiModulus hchar hcop
  have hset : MulAction.fixedBy (_root_.P1 F) (P1.redeiPerm hchar ha hcop ^ r) =
      Function.fixedPoints (P1.redeiMap (m ^ r) a) := by
    ext z; rw [MulAction.mem_fixedBy, Equiv.Perm.smul_def, redeiPerm_pow_apply,
      Function.mem_fixedPoints_iff]
  rw [hset, natCard_fixedPoints_redeiMap_nat hchar ha (pow_pos hm r)]

/-- **Fixed-point count of `(PaperLib.P1.redeiPerm hchar ha hcop) ^ r` ($\mathbb{Z}$ form)**: for
every $r \in \mathbb{N}$,
$|\mathrm{Fix}(\sigma^r)| = \gcd(m^r - 1, |F| - \chi(a)) + \chi(a) + 1$. -/
theorem natCard_fixedBy_redeiPerm_pow (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) (r : ℕ) :
    (Nat.card (MulAction.fixedBy (_root_.P1 F) (P1.redeiPerm hchar ha hcop ^ r)) : ℤ) =
      Nat.gcd (m ^ r - 1) (FiniteField.redeiModulus F a) + quadraticChar F a + 1 := by
  rw [natCard_fixedBy_redeiPerm_pow_nat hchar ha hcop r]
  rcases quadraticChar_dichotomy ha with h | h <;> omega

end FixedPoints

/-! ### 5. Split and Non-Split Domain Transfer Equivalences -/

section DomainTransfer

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- In the split case $a = \alpha^2$ ($\alpha \in F^\times$), `PaperLib.P1.redeiPerm` preserves
membership in the punctured domain `PaperLib.P1.redeiDomain α`. -/
theorem mem_redeiDomain_redeiPerm_iff (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0)
    {m : ℕ} (hcop : Nat.Coprime m (FiniteField.redeiModulus F (α ^ 2))) (z : _root_.P1 F) :
    P1.redeiPerm hchar (pow_ne_zero 2 hα) hcop z ∈ P1.redeiDomain α ↔ z ∈ P1.redeiDomain α := by
  have hm : 0 < m := FiniteField.pos_of_coprime_redeiModulus hchar hcop
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  rw [redeiPerm_apply]
  refine ⟨fun hz ↦ ?_, fun hz ↦ P1.redeiMap_mem_redeiDomain hα h2 hm hz⟩
  by_contra hnot; exact hnot (redeiMap_notMem_redeiDomain hα h2 hm z hnot ▸ hz)

/-- The **split-domain Rédei permutation** induced by restricting $R_{m, \alpha^2}$ to the
punctured projective line $\mathbb{D}_F(\alpha) = \mathbb{P}^1(F) \setminus \{\pm\alpha\}$ when
$\mathrm{char}(F) \neq 2$, $\alpha \in F^\times$, and $\gcd(m, |F| - 1) = 1$. -/
noncomputable def redeiDomainPerm (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (Nat.card F - 1)) : Equiv.Perm (P1.redeiDomain α) :=
  let hcop' : Nat.Coprime m (FiniteField.redeiModulus F (α ^ 2)) := by
    rwa [FiniteField.redeiModulus_sq hα]
  (P1.redeiPerm hchar (pow_ne_zero 2 hα) hcop').subtypePerm
    (mem_redeiDomain_redeiPerm_iff hchar hα hcop')

/-- Definitional unfolding of `PaperLib.P1.redeiDomainPerm` via `Equiv.Perm.subtypePerm`. -/
theorem redeiDomainPerm_def (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (Nat.card F - 1)) :
    P1.redeiDomainPerm hchar hα hcop =
      (P1.redeiPerm hchar (pow_ne_zero 2 hα)
        (by rwa [FiniteField.redeiModulus_sq hα] :
          Nat.Coprime m (FiniteField.redeiModulus F (α ^ 2)))).subtypePerm
        (mem_redeiDomain_redeiPerm_iff hchar hα
          (by rwa [FiniteField.redeiModulus_sq hα] :
            Nat.Coprime m (FiniteField.redeiModulus F (α ^ 2)))) := by rfl

/-- Pointwise evaluation of `PaperLib.P1.redeiDomainPerm` on $z \in \mathbb{D}_F(\alpha)$. -/
@[simp, grind =] theorem redeiDomainPerm_apply (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0)
    {m : ℕ} (hcop : Nat.Coprime m (Nat.card F - 1)) (z : P1.redeiDomain α) :
    P1.redeiDomainPerm hchar hα hcop z =
      ⟨P1.redeiMap m (α ^ 2) z.1,
        P1.redeiMap_mem_redeiDomain hα (Ring.two_ne_zero hchar)
          (FiniteField.pos_of_coprime_redeiModulus hchar
            (by rwa [FiniteField.redeiModulus_sq hα] :
              Nat.Coprime m (FiniteField.redeiModulus F (α ^ 2)))) z.2⟩ := by rfl

/-- Underlying value in $\mathbb{P}^1(F)$ of `PaperLib.P1.redeiDomainPerm hchar hα hcop z`. -/
theorem coe_redeiDomainPerm_apply (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (Nat.card F - 1)) (z : P1.redeiDomain α) :
    (P1.redeiDomainPerm hchar hα hcop z : _root_.P1 F) = P1.redeiMap m (α ^ 2) z.1 := by rfl

/-- **Split Cayley–Möbius permutation conjugacy**: `PaperLib.P1.cayleySplitEquiv` conjugates
`PaperLib.P1.redeiDomainPerm` on $\mathbb{D}_F(\alpha)$ to `PaperLib.IsCyclic.powPerm` on
$F^\times$. -/
theorem cayleySplitEquiv_permCongr_redeiDomainPerm (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0)
    {m : ℕ} (hcop : Nat.Coprime m (Nat.card F - 1)) (hcop_u : Nat.Coprime m (Nat.card Fˣ)) :
    (P1.cayleySplitEquiv hα (Ring.two_ne_zero hchar)).permCongr
        (P1.redeiDomainPerm hchar hα hcop) = IsCyclic.powPerm (G := Fˣ) hcop_u := by
  have hm : 0 < m := FiniteField.pos_of_coprime_redeiModulus hchar (a := α ^ 2)
    (by rwa [FiniteField.redeiModulus_sq hα])
  refine Equiv.ext fun u ↦ ?_
  rw [Equiv.permCongr_apply, redeiDomainPerm_apply,
    P1.cayleySplitEquiv_redeiMap hα (Ring.two_ne_zero hchar) hm,
    Equiv.apply_symm_apply, IsCyclic.powPerm_apply]

/-- **Split cycle-type transfer to $F^\times$**: `PaperLib.P1.redeiDomainPerm` on
$\mathbb{D}_F(\alpha)$ has the exact same full cycle type as `PaperLib.IsCyclic.powPerm` on
$F^\times$. -/
theorem fullCycleType_redeiDomainPerm_eq_powPerm (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0)
    {m : ℕ} (hcop : Nat.Coprime m (Nat.card F - 1)) (hcop_u : Nat.Coprime m (Nat.card Fˣ)) :
    (P1.redeiDomainPerm hchar hα hcop).fullCycleType =
      (IsCyclic.powPerm (G := Fˣ) hcop_u).fullCycleType := by
  rw [← cayleySplitEquiv_permCongr_redeiDomainPerm hchar hα hcop hcop_u,
    Equiv.Perm.fullCycleType_permCongr]

/-- **Split cycle-type transfer to $\mathbb{Z}/(|F| - 1)\mathbb{Z}$**:
`PaperLib.P1.redeiDomainPerm` on $\mathbb{D}_F(\alpha)$ has the exact same full cycle type as
`PaperLib.ZMod.mulPerm` on $\mathbb{Z}/(|F| - 1)\mathbb{Z}$. -/
theorem fullCycleType_redeiDomainPerm_eq_mulPerm (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0)
    {m : ℕ} (hcop : Nat.Coprime m (Nat.card F - 1)) :
    (P1.redeiDomainPerm hchar hα hcop).fullCycleType = (ZMod.mulPerm hcop).fullCycleType := by
  have hcop_u : Nat.Coprime m (Nat.card Fˣ) := by rwa [Nat.card_units]
  rw [fullCycleType_redeiDomainPerm_eq_powPerm hchar hα hcop hcop_u,
    IsCyclic.fullCycleType_powPerm_eq_mulPerm]
  exact fullCycleType_mulPerm_congr (Nat.card_units F) hcop_u hcop

/-- **Split full cycle decomposition on $\mathbb{P}^1(F)$**: in the split case $a = \alpha^2$
($\alpha \in F^\times$), `PaperLib.P1.redeiPerm` decomposes into `PaperLib.P1.redeiDomainPerm` on
$\mathbb{D}_F(\alpha)$ together with the two fixed points $\{\alpha, -\alpha\}$. -/
theorem fullCycleType_redeiPerm_sq (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0) {m : ℕ}
    (hcop' : Nat.Coprime m (FiniteField.redeiModulus F (α ^ 2)))
    (hcop : Nat.Coprime m (Nat.card F - 1)) :
    (P1.redeiPerm hchar (pow_ne_zero 2 hα) hcop').fullCycleType =
      (P1.redeiDomainPerm hchar hα hcop).fullCycleType + Multiset.replicate 2 1 := by
  have hm : 0 < m := FiniteField.pos_of_coprime_redeiModulus hchar hcop'
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm (P1.redeiPerm hchar (pow_ne_zero 2 hα) hcop')
      (· ∈ P1.redeiDomain α) (mem_redeiDomain_redeiPerm_iff hchar hα hcop')]
  congr 1
  have htriv :
      (P1.redeiPerm hchar (pow_ne_zero 2 hα) hcop').subtypePerm
        (p := fun z ↦ z ∉ P1.redeiDomain α)
        (fun z ↦ not_congr (mem_redeiDomain_redeiPerm_iff hchar hα hcop' z)) = 1 := by
    ext z; exact redeiMap_notMem_redeiDomain hα h2 hm z.1 z.2
  rw [htriv, Equiv.Perm.fullCycleType_one, ← Nat.card_eq_fintype_card,
    natCard_compl_redeiDomain hα h2]

/-- **Split nontrivial cycle-type equality**: discarding fixed points (`Equiv.Perm.cycleType`),
`PaperLib.P1.redeiPerm` on $\mathbb{P}^1(F)$ and `PaperLib.P1.redeiDomainPerm` on
$\mathbb{D}_F(\alpha)$ have identical nontrivial cycle types. -/
theorem cycleType_redeiPerm_sq (hchar : ringChar F ≠ 2) {α : F} (hα : α ≠ 0) {m : ℕ}
    (hcop' : Nat.Coprime m (FiniteField.redeiModulus F (α ^ 2)))
    (hcop : Nat.Coprime m (Nat.card F - 1)) :
    (P1.redeiPerm hchar (pow_ne_zero 2 hα) hcop').cycleType =
      (P1.redeiDomainPerm hchar hα hcop).cycleType := by
  have hfilt := congrArg (Multiset.filter (fun n ↦ 2 ≤ n))
    (fullCycleType_redeiPerm_sq hchar hα hcop' hcop)
  have hrep : (Multiset.replicate 2 1).filter (fun n ↦ 2 ≤ n) = 0 :=
    Multiset.filter_eq_nil.mpr fun k hk ↦ by rw [Multiset.eq_of_mem_replicate hk]; omega
  rw [Multiset.filter_add, Equiv.Perm.filter_fullCycleType_eq_cycleType,
    Equiv.Perm.filter_fullCycleType_eq_cycleType, hrep, add_zero] at hfilt; exact hfilt

/-- Two split Rédei permutations have equal full cycle types on $\mathbb{P}^1$ if and only if their
restrictions to $\mathbb{D}$ have equal full cycle types. -/
theorem fullCycleType_redeiPerm_sq_eq_iff {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] (hchar₁ : ringChar F₁ ≠ 2)
    (hchar₂ : ringChar F₂ ≠ 2) {α₁ : F₁} {α₂ : F₂} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {m₁ m₂ : ℕ}
    (hcop₁' : Nat.Coprime m₁ (FiniteField.redeiModulus F₁ (α₁ ^ 2)))
    (hcop₁ : Nat.Coprime m₁ (Nat.card F₁ - 1))
    (hcop₂' : Nat.Coprime m₂ (FiniteField.redeiModulus F₂ (α₂ ^ 2)))
    (hcop₂ : Nat.Coprime m₂ (Nat.card F₂ - 1)) :
    (P1.redeiPerm hchar₁ (pow_ne_zero 2 hα₁) hcop₁').fullCycleType =
        (P1.redeiPerm hchar₂ (pow_ne_zero 2 hα₂) hcop₂').fullCycleType ↔
      (P1.redeiDomainPerm hchar₁ hα₁ hcop₁).fullCycleType =
        (P1.redeiDomainPerm hchar₂ hα₂ hcop₂).fullCycleType := by
  rw [fullCycleType_redeiPerm_sq hchar₁ hα₁ hcop₁' hcop₁,
    fullCycleType_redeiPerm_sq hchar₂ hα₂ hcop₂' hcop₂, Multiset.add_left_inj]

/-- **Non-split Cayley–Möbius permutation conjugacy**: for any nonsquare $a \in F$ and finite
extension $E / F$ containing $\alpha$ with $\alpha^2 = a$, `PaperLib.P1.cayleyNonsplitEquiv`
conjugates `PaperLib.P1.redeiPerm` on $\mathbb{P}^1(F)$ to `PaperLib.IsCyclic.powPerm` on
`PaperLib.FiniteField.normOneSubgroup F E`. -/
theorem cayleyNonsplitEquiv_permCongr_redeiPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    (hnsq : ¬ IsSquare a) {E : Type*} [Field E] [Finite E] [Algebra F E] {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a))
    (hcop_norm : Nat.Coprime m (Nat.card (FiniteField.normOneSubgroup F E))) :
    (P1.cayleyNonsplitEquiv hnsq hα_sq).permCongr (P1.redeiPerm hchar ha hcop) =
      IsCyclic.powPerm (G := FiniteField.normOneSubgroup F E) hcop_norm := by
  refine Equiv.ext fun u ↦ ?_
  rw [Equiv.permCongr_apply, redeiPerm_apply,
    P1.cayleyNonsplitEquiv_redeiMap hnsq hα_sq (FiniteField.pos_of_coprime_redeiModulus hchar hcop),
    Equiv.apply_symm_apply, IsCyclic.powPerm_apply]

/-- Specialization of `PaperLib.P1.cayleyNonsplitEquiv_permCongr_redeiPerm` to the canonical
quadratic extension `FiniteField.Extension F (ringChar F) 2`. -/
theorem cayleyNonsplitExtEquiv_permCongr_redeiPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    (hnsq : ¬ IsSquare a) {m : ℕ} (hcop : Nat.Coprime m (FiniteField.redeiModulus F a))
    (hcop_norm : Nat.Coprime m
      (Nat.card
        (FiniteField.normOneSubgroup F (_root_.FiniteField.Extension F (ringChar F) 2)))) :
    (P1.cayleyNonsplitExtEquiv hnsq).permCongr (P1.redeiPerm hchar ha hcop) =
      IsCyclic.powPerm
        (G := FiniteField.normOneSubgroup F (_root_.FiniteField.Extension F (ringChar F) 2))
        hcop_norm := by
  refine Equiv.ext fun u ↦ ?_
  rw [Equiv.permCongr_apply, redeiPerm_apply,
    P1.cayleyNonsplitExtEquiv_redeiMap hnsq (FiniteField.pos_of_coprime_redeiModulus hchar hcop),
    Equiv.apply_symm_apply, IsCyclic.powPerm_apply]

/-- **Non-split cycle-type transfer to $U_{|F|+1}(F, E)$**: for any nonsquare $a \in F$ and finite
extension $E / F$ containing $\alpha$ with $\alpha^2 = a$, `PaperLib.P1.redeiPerm` on
$\mathbb{P}^1(F)$ has the exact same full cycle type as `PaperLib.IsCyclic.powPerm` on
`PaperLib.FiniteField.normOneSubgroup F E`. -/
theorem fullCycleType_redeiPerm_of_not_isSquare_eq_powPerm (hchar : ringChar F ≠ 2) {a : F}
    (ha : a ≠ 0) (hnsq : ¬ IsSquare a) {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E] {α : E} (hα_sq : α ^ 2 = algebraMap F E a) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a))
    (hcop_norm : Nat.Coprime m (Nat.card (FiniteField.normOneSubgroup F E))) :
    (P1.redeiPerm hchar ha hcop).fullCycleType =
      (IsCyclic.powPerm (G := FiniteField.normOneSubgroup F E) hcop_norm).fullCycleType := by
  rw [← cayleyNonsplitEquiv_permCongr_redeiPerm hchar ha hnsq hα_sq hcop hcop_norm,
    Equiv.Perm.fullCycleType_permCongr]

/-- **Non-split cycle-type transfer to $\mathbb{Z}/(|F| + 1)\mathbb{Z}$**: for any nonsquare
$a \in F$, `PaperLib.P1.redeiPerm` on $\mathbb{P}^1(F)$ has the exact same full cycle type as
`PaperLib.ZMod.mulPerm` on $\mathbb{Z}/(|F| + 1)\mathbb{Z}$. -/
theorem fullCycleType_redeiPerm_of_not_isSquare_eq_mulPerm (hchar : ringChar F ≠ 2) {a : F}
    (ha : a ≠ 0) (hnsq : ¬ IsSquare a) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a))
    (hcop' : Nat.Coprime m (Nat.card F + 1)) :
    (P1.redeiPerm hchar ha hcop).fullCycleType = (ZMod.mulPerm hcop').fullCycleType := by
  have hχ : quadraticChar F a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
  rw [Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq]
  intro r hr
  rw [natCard_fixedBy_redeiPerm_pow_nat hchar ha hcop r, ZMod.natCard_fixedBy_mulPerm_pow hcop' hr,
    FiniteField.redeiModulus_of_not_isSquare hnsq, hχ]; simp

end DomainTransfer

/-! ### 6. Qureshi–Panario Disjoint-Cycle Decomposition and Comparison -/

section CycleDecomposition

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Unified bridge from `PaperLib.P1.redeiPerm` on $\mathbb{P}^1(F)$ to `PaperLib.ZMod.mulPerm` on
$\mathbb{Z}/(|F| - \chi(a))\mathbb{Z}$: their full cycle types differ solely by
$\mathrm{toNat}(1 + \chi(a))$ fixed points. -/
theorem fullCycleType_redeiPerm_eq_add_mulPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    {m : ℕ} (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) :
    (P1.redeiPerm hchar ha hcop).fullCycleType =
      Multiset.replicate (1 + quadraticChar F a).toNat 1 + (ZMod.mulPerm hcop).fullCycleType := by
  by_cases hsq : IsSquare a
  · obtain ⟨α, hα_mul⟩ := hsq
    have ha_sq : a = α ^ 2 := by rw [hα_mul, sq]
    have hα : α ≠ 0 := by rintro rfl; exact ha (by simp [ha_sq])
    have hχ : quadraticChar F a = 1 := (quadraticChar_one_iff_isSquare ha).mpr ⟨α, hα_mul⟩
    subst ha_sq
    have hcop_sub : Nat.Coprime m (Nat.card F - 1) := by rwa [← FiniteField.redeiModulus_sq hα]
    rw [hχ, fullCycleType_redeiPerm_sq hchar hα hcop hcop_sub,
      fullCycleType_redeiDomainPerm_eq_mulPerm hchar hα hcop_sub, add_comm,
      fullCycleType_mulPerm_congr (FiniteField.redeiModulus_sq hα).symm hcop_sub hcop]; rfl
  · have hχ : quadraticChar F a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
    have hcop_add : Nat.Coprime m (Nat.card F + 1) := by
      rwa [← FiniteField.redeiModulus_of_not_isSquare hsq]
    rw [hχ, fullCycleType_redeiPerm_of_not_isSquare_eq_mulPerm hchar ha hsq hcop hcop_add,
      fullCycleType_mulPerm_congr (FiniteField.redeiModulus_of_not_isSquare hsq).symm hcop_add hcop]
    simp

/-- Discarding $1$-cycles (`Equiv.Perm.cycleType`), `PaperLib.P1.redeiPerm` on $\mathbb{P}^1(F)$
and `PaperLib.ZMod.mulPerm` on $\mathbb{Z}/(|F| - \chi(a))\mathbb{Z}$ have identical nontrivial
cycle types for both square and nonsquare $a \in F^\times$. -/
theorem cycleType_redeiPerm_eq_mulPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) :
    (P1.redeiPerm hchar ha hcop).cycleType = (ZMod.mulPerm hcop).cycleType := by
  have hfilt := congrArg (Multiset.filter (fun n ↦ 2 ≤ n))
    (fullCycleType_redeiPerm_eq_add_mulPerm hchar ha hcop)
  have hrep : (Multiset.replicate (1 + quadraticChar F a).toNat 1).filter (fun n ↦ 2 ≤ n) = 0 :=
    Multiset.filter_eq_nil.mpr fun k hk ↦ by rw [Multiset.eq_of_mem_replicate hk]; omega
  rw [Multiset.filter_add, Equiv.Perm.filter_fullCycleType_eq_cycleType,
    Equiv.Perm.filter_fullCycleType_eq_cycleType, hrep, zero_add] at hfilt; exact hfilt

/-- **Qureshi–Panario full cycle decomposition**: for a finite field $F$ of odd characteristic,
$a \in F^\times$, and $\gcd(m, |F| - \chi(a)) = 1$, the full cycle type of
`PaperLib.P1.redeiPerm` is the sum of $\mathrm{toNat}(1 + \chi(a))$ extra $1$-cycles together with
$\varphi(d) / o_d(m)$ cycles of length $o_d(m)$ for each positive divisor
$d \mid (|F| - \chi(a))$. -/
theorem fullCycleType_redeiPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) :
    (P1.redeiPerm hchar ha hcop).fullCycleType =
      Multiset.replicate (1 + quadraticChar F a).toNat 1 +
        ∑ d ∈ (FiniteField.redeiModulus F a).divisors,
          Multiset.replicate (Nat.totient d / orderOf (m : _root_.ZMod d))
            (orderOf (m : _root_.ZMod d)) := by
  rw [fullCycleType_redeiPerm_eq_add_mulPerm hchar ha hcop, ZMod.fullCycleType_mulPerm]

/-- Multiplicity of $1$-cycles (fixed points) in the full cycle type of
`PaperLib.P1.redeiPerm`. -/
theorem count_one_fullCycleType_redeiPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) :
    (P1.redeiPerm hchar ha hcop).fullCycleType.count 1 =
      Nat.gcd (m - 1) (FiniteField.redeiModulus F a) + (1 + quadraticChar F a).toNat := by
  have h1 := natCard_fixedBy_redeiPerm_pow_nat hchar ha hcop 1
  rw [pow_one, pow_one] at h1
  rw [Equiv.Perm.count_one_fullCycleType, ← Equiv.Perm.card_subtype_apply_eq, ← h1,
    Nat.card_eq_fintype_card]; rfl

/-- Multiplicity of disjoint $c$-cycles ($c \ge 2$) of `PaperLib.P1.redeiPerm` on
$\mathbb{P}^1(F)$. -/
theorem count_cycleType_redeiPerm (hchar : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) {m : ℕ}
    (hcop : Nat.Coprime m (FiniteField.redeiModulus F a)) {c : ℕ} (hc : 2 ≤ c) :
    (P1.redeiPerm hchar ha hcop).cycleType.count c =
      ∑ d ∈ (FiniteField.redeiModulus F a).divisors with orderOf (m : _root_.ZMod d) = c,
        Nat.totient d / c := by
  have hc1 : c ≠ 1 := by omega
  rw [← Equiv.Perm.count_fullCycleType_of_ne_one _ hc1, fullCycleType_redeiPerm,
    Multiset.count_add, Multiset.count_replicate]
  simp only [hc1.symm, ↓reduceIte, zero_add]
  rw [Multiset.count_sum', Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Multiset.count_replicate]; split_ifs with hd <;> [rw [hd]; rfl]

/-- **Same-cycle-structure criterion for Rédei permutations**: over two finite fields $F_1, F_2$ of
odd characteristic, `PaperLib.P1.redeiPerm hchar₁ ha hm` on $\mathbb{P}^1(F_1)$ and
`PaperLib.P1.redeiPerm hchar₂ hb hn` on $\mathbb{P}^1(F_2)$ have the same full cycle type if and
only if
$\gcd(m^r - 1, |F_1| - \chi(a)) + \chi(a) = \gcd(n^r - 1, |F_2| - \chi(b)) + \chi(b)$ for every
integer $r \ge 1$. -/
theorem fullCycleType_redeiPerm_eq_iff {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] (hchar₁ : ringChar F₁ ≠ 2)
    (hchar₂ : ringChar F₂ ≠ 2) {a : F₁} {b : F₂} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℕ}
    (hm : Nat.Coprime m (FiniteField.redeiModulus F₁ a))
    (hn : Nat.Coprime n (FiniteField.redeiModulus F₂ b)) :
    (P1.redeiPerm hchar₁ ha hm).fullCycleType = (P1.redeiPerm hchar₂ hb hn).fullCycleType ↔
      ∀ r : ℕ, 0 < r →
        (Nat.gcd (m ^ r - 1) (FiniteField.redeiModulus F₁ a) : ℤ) + quadraticChar F₁ a =
          (Nat.gcd (n ^ r - 1) (FiniteField.redeiModulus F₂ b) : ℤ) + quadraticChar F₂ b := by
  rw [Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq]
  refine forall₂_congr fun r _ ↦ ?_
  rw [← Int.ofNat_inj, natCard_fixedBy_redeiPerm_pow hchar₁ ha hm r,
    natCard_fixedBy_redeiPerm_pow hchar₂ hb hn r, add_left_inj]

/-- Specialized same-cycle-structure criterion when $\chi_{F_1}(a) = \chi_{F_2}(b)$: the two Rédei
permutations have the same full cycle type if and only if
$\gcd(m^r - 1, |F_1| - \chi(a)) = \gcd(n^r - 1, |F_2| - \chi(b))$ for every integer $r \ge 1$. -/
theorem fullCycleType_redeiPerm_eq_iff_of_quadraticChar_eq {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [DecidableEq F₁] [Field F₂] [Fintype F₂] [DecidableEq F₂] (hchar₁ : ringChar F₁ ≠ 2)
    (hchar₂ : ringChar F₂ ≠ 2) {a : F₁} {b : F₂} (ha : a ≠ 0) (hb : b ≠ 0)
    (hχ : quadraticChar F₁ a = quadraticChar F₂ b) {m n : ℕ}
    (hm : Nat.Coprime m (FiniteField.redeiModulus F₁ a))
    (hn : Nat.Coprime n (FiniteField.redeiModulus F₂ b)) :
    (P1.redeiPerm hchar₁ ha hm).fullCycleType = (P1.redeiPerm hchar₂ hb hn).fullCycleType ↔
      ∀ r : ℕ, 0 < r →
        Nat.gcd (m ^ r - 1) (FiniteField.redeiModulus F₁ a) =
          Nat.gcd (n ^ r - 1) (FiniteField.redeiModulus F₂ b) := by
  rw [fullCycleType_redeiPerm_eq_iff hchar₁ hchar₂ ha hb hm hn, hχ]
  exact forall₂_congr fun _ _ ↦ by rw [add_left_inj, Int.ofNat_inj]

/-- Over a fixed finite field $F$ of odd characteristic, if $\chi(a) = \chi(b)$, then $R_{m, a}$
and $R_{m, b}$ have the same full cycle type on $\mathbb{P}^1(F)$. -/
theorem fullCycleType_redeiPerm_eq_of_quadraticChar_eq (hchar : ringChar F ≠ 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hχ : quadraticChar F a = quadraticChar F b) {m : ℕ}
    (hm_a : Nat.Coprime m (FiniteField.redeiModulus F a))
    (hm_b : Nat.Coprime m (FiniteField.redeiModulus F b)) :
    (P1.redeiPerm hchar ha hm_a).fullCycleType = (P1.redeiPerm hchar hb hm_b).fullCycleType := by
  rw [fullCycleType_redeiPerm_eq_iff_of_quadraticChar_eq hchar hchar ha hb hχ hm_a hm_b]
  have hmod : FiniteField.redeiModulus F a = FiniteField.redeiModulus F b := by
    rw [FiniteField.redeiModulus_def, FiniteField.redeiModulus_def, hχ]
  exact fun _ _ ↦ by rw [hmod]

end CycleDecomposition

/-! ### 7. Concrete Benchmark Witnesses on `ZMod 7` -/

section ZModSevenWitnesses

/-- Local primality witness for $7$ enabling the `Field (ZMod 7)` instance. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The prime field $\mathbb{F}_7$ has odd characteristic ($\mathrm{char}(\mathbb{F}_7) = 7 \neq
2$). -/
theorem ringChar_zmod_seven_ne_two : ringChar (_root_.ZMod 7) ≠ 2 := by
  rw [_root_.ZMod.ringChar_zmod_n]; decide

private lemma not_isSquare_three_zmod_seven : ¬ IsSquare (3 : _root_.ZMod 7) := by
  rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide

private lemma redeiModulus_one_zmod_seven :
    FiniteField.redeiModulus (_root_.ZMod 7) 1 = 6 := by
  rw [FiniteField.redeiModulus_one, Nat.card_zmod]

private lemma redeiModulus_three_zmod_seven :
    FiniteField.redeiModulus (_root_.ZMod 7) 3 = 8 := by
  rw [FiniteField.redeiModulus_of_not_isSquare not_isSquare_three_zmod_seven, Nat.card_zmod]

/-- Concrete positive split witness on $\mathbb{F}_7$: $R_{5, 1}$ is a bijection on
$\mathbb{P}^1(\mathbb{F}_7)$ ($\gcd(5, 7 - 1) = 1$). -/
theorem bijective_redeiMap_five_one_zmod_seven :
    Function.Bijective (P1.redeiMap 5 (1 : _root_.ZMod 7)) := by
  rw [P1.bijective_redeiMap_iff ringChar_zmod_seven_ne_two one_ne_zero,
    redeiModulus_one_zmod_seven]; decide

/-- Concrete negative split witness on $\mathbb{F}_7$: $R_{3, 1}$ is not bijective on
$\mathbb{P}^1(\mathbb{F}_7)$ ($\gcd(3, 7 - 1) = 3 \neq 1$). -/
theorem not_bijective_redeiMap_three_one_zmod_seven :
    ¬ Function.Bijective (P1.redeiMap 3 (1 : _root_.ZMod 7)) := by
  rw [P1.bijective_redeiMap_iff ringChar_zmod_seven_ne_two one_ne_zero,
    redeiModulus_one_zmod_seven]; decide

/-- Concrete fixed-point count witness on $\mathbb{F}_7$: $R_{5, 1}$ has exactly $4$ fixed points
in $\mathbb{P}^1(\mathbb{F}_7)$ ($\gcd(4, 6) + 2 = 4$). -/
theorem natCard_fixedPoints_redeiMap_five_one_zmod_seven :
    Nat.card (Function.fixedPoints (P1.redeiMap 5 (1 : _root_.ZMod 7))) = 4 := by
  have hχ : quadraticChar (_root_.ZMod 7) 1 = 1 :=
    (quadraticChar_one_iff_isSquare one_ne_zero).mpr IsSquare.one
  rw [P1.natCard_fixedPoints_redeiMap_nat ringChar_zmod_seven_ne_two one_ne_zero (by decide),
    redeiModulus_one_zmod_seven, hχ]; decide

private lemma orderOf_zmod_eq_two (d m : ℕ) (hsq : (m : _root_.ZMod d) ^ 2 = 1)
    (hne : (m : _root_.ZMod d) ≠ 1) : orderOf (m : _root_.ZMod d) = 2 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨hsq, fun k hk2 hk0 ↦ by interval_cases k; simpa using hne⟩

/-- Concrete split cycle-structure calculation on $\mathbb{F}_7$: $R_{5, 1}$ decomposes into four
fixed points and two $2$-cycles, giving full cycle type $\{1, 1, 1, 1, 2, 2\}$. -/
theorem fullCycleType_redeiPerm_five_one_zmod_seven :
    (P1.redeiPerm ringChar_zmod_seven_ne_two (a := (1 : _root_.ZMod 7)) one_ne_zero
      (m := 5) (by rw [redeiModulus_one_zmod_seven]; decide)).fullCycleType =
      {1, 1, 1, 1, 2, 2} := by
  have hχ : quadraticChar (_root_.ZMod 7) 1 = 1 :=
    (quadraticChar_one_iff_isSquare one_ne_zero).mpr IsSquare.one
  rw [P1.fullCycleType_redeiPerm, hχ, redeiModulus_one_zmod_seven,
    show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [orderOf_eq_one_iff.mpr (Subsingleton.elim ((5 : ℕ) : _root_.ZMod 1) 1),
    orderOf_eq_one_iff.mpr (by decide : ((5 : ℕ) : _root_.ZMod 2) = 1),
    orderOf_zmod_eq_two 3 5 (by decide) (by decide),
    orderOf_zmod_eq_two 6 5 (by decide) (by decide),
    show Nat.totient 1 = 1 by decide, show Nat.totient 2 = 1 by decide,
    show Nat.totient 3 = 2 by decide, show Nat.totient 6 = 2 by decide]; rfl

/-- Concrete positive non-split witness on $\mathbb{F}_7$: for the nonsquare $a = 3$, $R_{3, 3}$ is
a bijection on $\mathbb{P}^1(\mathbb{F}_7)$ ($\gcd(3, 7 + 1) = 1$). -/
theorem bijective_redeiMap_three_three_zmod_seven :
    Function.Bijective (P1.redeiMap 3 (3 : _root_.ZMod 7)) := by
  rw [P1.bijective_redeiMap_iff ringChar_zmod_seven_ne_two (by decide),
    redeiModulus_three_zmod_seven]; decide

/-- Concrete negative non-split witness on $\mathbb{F}_7$: for the nonsquare $a = 3$, $R_{2, 3}$ is
not bijective on $\mathbb{P}^1(\mathbb{F}_7)$ ($\gcd(2, 7 + 1) = 2 \neq 1$). -/
theorem not_bijective_redeiMap_two_three_zmod_seven :
    ¬ Function.Bijective (P1.redeiMap 2 (3 : _root_.ZMod 7)) := by
  rw [P1.bijective_redeiMap_iff ringChar_zmod_seven_ne_two (by decide),
    redeiModulus_three_zmod_seven]; decide

/-- Concrete non-split cycle-structure calculation on $\mathbb{F}_7$: $R_{3, 3}$ decomposes into two
fixed points and three $2$-cycles, giving full cycle type $\{1, 1, 2, 2, 2\}$. -/
theorem fullCycleType_redeiPerm_three_three_zmod_seven :
    (P1.redeiPerm ringChar_zmod_seven_ne_two (a := (3 : _root_.ZMod 7)) (by decide)
      (m := 3) (by rw [redeiModulus_three_zmod_seven]; decide)).fullCycleType =
      {1, 1, 2, 2, 2} := by
  have hχ : quadraticChar (_root_.ZMod 7) 3 = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr not_isSquare_three_zmod_seven
  rw [P1.fullCycleType_redeiPerm, hχ, redeiModulus_three_zmod_seven,
    show (8 : ℕ).divisors = {1, 2, 4, 8} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [orderOf_eq_one_iff.mpr (Subsingleton.elim ((3 : ℕ) : _root_.ZMod 1) 1),
    orderOf_eq_one_iff.mpr (by decide : ((3 : ℕ) : _root_.ZMod 2) = 1),
    orderOf_zmod_eq_two 4 3 (by decide) (by decide),
    orderOf_zmod_eq_two 8 3 (by decide) (by decide),
    show Nat.totient 1 = 1 by decide, show Nat.totient 2 = 1 by decide,
    show Nat.totient 4 = 2 by decide, show Nat.totient 8 = 4 by decide]; rfl

private lemma gcd_pow_sub_one_of_sq_mod {a M : ℕ} (hM : 1 < M) (hsq : a * a % M = 1) (r : ℕ) :
    Nat.gcd (a ^ r - 1) M = if r % 2 = 0 then M else Nat.gcd (a % M - 1) M := by
  have hmod (k : ℕ) : a ^ k % M = if k % 2 = 0 then 1 else a % M := by
    induction k with
    | zero => exact Nat.mod_eq_of_lt hM
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases he : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [he, h1, ↓reduceIte, one_mul, Nat.mod_mod]
      · have h0 : (k + 1) % 2 = 0 := by omega
        simp only [he, h0, ↓reduceIte, ← Nat.mul_mod, hsq]
  have hr := hmod r
  have hdiv := (Nat.div_add_mod (a ^ r) M).symm
  rw [Nat.gcd_comm, Nat.gcd_rec]
  by_cases he : r % 2 = 0
  · simp only [he, ↓reduceIte] at hr ⊢
    rw [show a ^ r - 1 = M * (a ^ r / M) by omega, Nat.mul_mod_right, Nat.gcd_zero_left]
  · simp only [he, ↓reduceIte] at hr ⊢
    have hge1 : 1 ≤ a % M := by
      rcases Nat.eq_zero_or_pos (a % M) with h0 | hpos
      · exfalso; rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod] at hsq; exact absurd hsq (by omega)
      · exact hpos
    have hlt : a % M - 1 < M := by have := Nat.mod_lt a (by omega : 0 < M); omega
    rw [show a ^ r - 1 = M * (a ^ r / M) + (a % M - 1) by omega, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hlt, Nat.gcd_comm]

/-- Concrete same-character non-vacuity witness on $\mathbb{F}_7$: $R_{3, 3}$ and $R_{7, 3}$ are
distinct non-split Rédei permutations ($3 \not\equiv 7 \pmod 8$) with the identical full cycle type
$\{1, 1, 2, 2, 2\}$. -/
theorem fullCycleType_redeiPerm_three_eq_seven_zmod_seven :
    let σ₃ := P1.redeiPerm ringChar_zmod_seven_ne_two (a := (3 : _root_.ZMod 7)) (by decide)
      (m := 3) (by rw [redeiModulus_three_zmod_seven]; decide)
    let σ₇ := P1.redeiPerm ringChar_zmod_seven_ne_two (a := (3 : _root_.ZMod 7)) (by decide)
      (m := 7) (by rw [redeiModulus_three_zmod_seven]; decide)
    σ₃.fullCycleType = σ₇.fullCycleType ∧ σ₃ ≠ σ₇ := by
  refine ⟨?_, by rw [ne_eq, P1.redeiPerm_eq_iff, redeiModulus_three_zmod_seven]; decide⟩
  rw [P1.fullCycleType_redeiPerm_eq_iff_of_quadraticChar_eq
    ringChar_zmod_seven_ne_two ringChar_zmod_seven_ne_two (by decide) (by decide) rfl]
  intro r _
  rw [redeiModulus_three_zmod_seven, gcd_pow_sub_one_of_sq_mod (by decide) rfl r,
    gcd_pow_sub_one_of_sq_mod (by decide) rfl r]
  split_ifs <;> decide

/-- Concrete cross-character non-vacuity witness on $\mathbb{F}_7$: the split permutation
$R_{5, 1}$ ($\chi(1) = 1$) and the non-split permutation $R_{5, 3}$ ($\chi(3) = -1$) share the
identical full cycle type $\{1, 1, 1, 1, 2, 2\}$. -/
theorem fullCycleType_redeiPerm_five_one_eq_five_three_zmod_seven :
    (P1.redeiPerm ringChar_zmod_seven_ne_two (a := (1 : _root_.ZMod 7)) one_ne_zero
      (m := 5) (by rw [redeiModulus_one_zmod_seven]; decide)).fullCycleType =
    (P1.redeiPerm ringChar_zmod_seven_ne_two (a := (3 : _root_.ZMod 7)) (by decide)
      (m := 5) (by rw [redeiModulus_three_zmod_seven]; decide)).fullCycleType := by
  have hχ1 : quadraticChar (_root_.ZMod 7) 1 = 1 :=
    (quadraticChar_one_iff_isSquare one_ne_zero).mpr IsSquare.one
  have hχ3 : quadraticChar (_root_.ZMod 7) 3 = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr not_isSquare_three_zmod_seven
  rw [P1.fullCycleType_redeiPerm_eq_iff ringChar_zmod_seven_ne_two ringChar_zmod_seven_ne_two
    one_ne_zero (by decide), hχ1, hχ3, redeiModulus_one_zmod_seven, redeiModulus_three_zmod_seven]
  intro r _
  rw [gcd_pow_sub_one_of_sq_mod (by decide) rfl r, gcd_pow_sub_one_of_sq_mod (by decide) rfl r]
  split_ifs <;> decide

end ZModSevenWitnesses

end P1

end PaperLib
