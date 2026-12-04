module

public import PaperLib.RingTheory.Submodule.TwoAbsorbing
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Nilpotent.Lemmas

import Mathlib.Algebra.Field.ZMod

/-!
# 2-Absorbing and Weakly 2-Absorbing Ideals

This module develops the theory of weakly 2-absorbing ideals (Badawi–Darani 2013) and extended
results on 2-absorbing ideals (`Ideal.IsTwoAbsorbing`, imported from
`PaperLib.RingTheory.Submodule.TwoAbsorbing`) in commutative semirings and commutative rings:

1. **Weakly 2-absorbing ideals, transfers, and triple-product ideals**:
   Over a commutative semiring $R$, a proper ideal $I \neq \top$ is *weakly 2-absorbing*
   (`PaperLib.Ideal.IsWeaklyTwoAbsorbing`) if $0 \neq a b c \in I$ implies $a b \in I \vee
   a c \in I \vee b c \in I$. Both `Ideal.IsTwoAbsorbing` and
   `PaperLib.Ideal.IsWeaklyTwoAbsorbing` transfer across ring equivalences
   (`PaperLib.Ideal.isTwoAbsorbing_map_equiv_iff`,
   `PaperLib.Ideal.isTwoAbsorbing_comap_equiv_iff`,
   `PaperLib.Ideal.isWeaklyTwoAbsorbing_map_equiv_iff`,
   `PaperLib.Ideal.isWeaklyTwoAbsorbing_comap_equiv_iff`), and for commutative semirings
   $R_1, R_2, R_3$ with $R_2$ nontrivial and $R_2, R_3$ free of zero divisors,
   $\top \times (\bot \times \bot)$ in $R_1 \times (R_2 \times R_3)$ is 2-absorbing
   (`PaperLib.Ideal.isTwoAbsorbing_top_prod_bot_prod_bot`).
2. **Cube-vanishing for non-2-absorbing weakly 2-absorbing ideals**:
   Over any commutative ring $R$ (with no local hypothesis), if $I$ is weakly 2-absorbing but not
   2-absorbing, then $I^3 = \bot$
   (`PaperLib.Ideal.IsWeaklyTwoAbsorbing.pow_three_eq_bot_of_not_isTwoAbsorbing`) and
   $\sqrt{I} = \mathrm{nilradical}(R)$
   (`PaperLib.Ideal.IsWeaklyTwoAbsorbing.radical_eq_nilradical_of_not_isTwoAbsorbing`). In
   particular, over a reduced commutative ring every nonzero weakly 2-absorbing ideal is
   2-absorbing (`PaperLib.Ideal.IsWeaklyTwoAbsorbing.isTwoAbsorbing_of_ne_bot`).
3. **Failure of 2-absorption for three pairwise incomparable primes and separating witnesses**:
   Over any commutative ring $R$, the intersection $P_1 \sqcap P_2 \sqcap P_3$ of three pairwise
   incomparable prime ideals is never 2-absorbing
   (`PaperLib.Ideal.not_isTwoAbsorbing_inf_three_prime`), and hence the intersection of three
   pairwise distinct maximal ideals is never 2-absorbing
   (`PaperLib.Ideal.not_isTwoAbsorbing_inf_three_maximal`). Concrete witnesses separate prime,
   2-absorbing, and weakly 2-absorbing ideals over $\mathbb{Z}$, $\mathbb{Z}/12\mathbb{Z}$, and
   $(\mathbb{Z}/2\mathbb{Z})^3$.

## Main declarations

- `PaperLib.Ideal.IsTwoAbsorbing.one_notMem`, `PaperLib.Ideal.IsTwoAbsorbing.nontrivial`,
  `PaperLib.Ideal.isTwoAbsorbing_bot`, `PaperLib.Ideal.IsTwoAbsorbing.radical`.
- `PaperLib.Ideal.IsWeaklyTwoAbsorbing`, `PaperLib.Ideal.isWeaklyTwoAbsorbing_def`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_iff`, `PaperLib.Ideal.IsWeaklyTwoAbsorbing.ne_top`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.one_notMem`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.nontrivial`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.mem_or_mem`,
  `PaperLib.Ideal.not_isWeaklyTwoAbsorbing_top`,
  `PaperLib.Ideal.not_exists_isWeaklyTwoAbsorbing_of_subsingleton`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_bot`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_bot_iff_nontrivial`,
  `PaperLib.Ideal.IsTwoAbsorbing.isWeaklyTwoAbsorbing`,
  `PaperLib.Ideal.IsPrime.isWeaklyTwoAbsorbing`.
- `PaperLib.Ideal.IsWeaklyTwoAbsorbing.comap_of_injective`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.comap_of_isWeaklyTwoAbsorbing_ker`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_comap_iff_of_bijective`,
  `PaperLib.Ideal.isTwoAbsorbing_comap_equiv_iff`, `PaperLib.Ideal.isTwoAbsorbing_map_equiv_iff`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_comap_equiv_iff`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_map_equiv_iff`.
- `PaperLib.Ideal.isTwoAbsorbing_top_prod_bot_prod_bot`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_top_prod_bot_prod_bot`,
  `PaperLib.Ideal.not_isWeaklyTwoAbsorbing_prod_bot_prod_bot`,
  `PaperLib.Ideal.not_isTwoAbsorbing_bot_prod_three`.
- `PaperLib.Ideal.IsWeaklyTwoAbsorbing.exists_mul_eq_zero_of_not_isTwoAbsorbing`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.span_mul_eq_bot_of_mul_eq_zero`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.span_mul_sq_eq_bot_of_mul_eq_zero`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.pow_three_eq_bot_of_not_isTwoAbsorbing`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.radical_eq_nilradical_of_not_isTwoAbsorbing`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.le_nilradical_of_not_isTwoAbsorbing`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.isTwoAbsorbing_of_pow_three_ne_bot`,
  `PaperLib.Ideal.IsWeaklyTwoAbsorbing.isTwoAbsorbing_of_ne_bot`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_iff_isTwoAbsorbing_of_isReduced`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_iff_isTwoAbsorbing_or_eq_bot`.
- `PaperLib.Ideal.not_isTwoAbsorbing_inf_three_prime`,
  `PaperLib.Ideal.not_isTwoAbsorbing_inf_three_maximal`.
- `PaperLib.Ideal.isTwoAbsorbing_span_six_int`, `PaperLib.Ideal.not_isPrime_span_six_int`,
  `PaperLib.Ideal.isTwoAbsorbing_span_six_zmod_twelve`,
  `PaperLib.Ideal.not_isPrime_span_six_zmod_twelve`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_bot_zmod_two_prod_three`,
  `PaperLib.Ideal.not_isTwoAbsorbing_bot_zmod_two_prod_three`,
  `PaperLib.Ideal.not_isTwoAbsorbing_span_thirty_int`.
-/

public section

open Ideal

namespace PaperLib.Ideal

/-! ### 2-absorbing and weakly 2-absorbing ideals over commutative semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The multiplicative identity $1$ does not belong to any 2-absorbing ideal. -/
theorem IsTwoAbsorbing.one_notMem {I : Ideal R} (hI : I.IsTwoAbsorbing) : (1 : R) ∉ I :=
  (ne_top_iff_one I).mp hI.ne_top

/-- Any commutative semiring admitting a 2-absorbing ideal is nontrivial. -/
theorem IsTwoAbsorbing.nontrivial {I : Ideal R} (hI : I.IsTwoAbsorbing) : Nontrivial R :=
  nontrivial_of_ne 0 1 fun h01 ↦ IsTwoAbsorbing.one_notMem hI (h01 ▸ I.zero_mem)

/-- In a nontrivial commutative semiring with no zero divisors, the zero ideal $\bot$ is
2-absorbing. -/
theorem isTwoAbsorbing_bot [Nontrivial R] [NoZeroDivisors R] : (⊥ : Ideal R).IsTwoAbsorbing :=
  isPrime_bot.isTwoAbsorbing

/-- If $I$ is a 2-absorbing ideal of a commutative semiring $R$, then its radical $\sqrt{I}$ is
also 2-absorbing. -/
theorem IsTwoAbsorbing.radical {I : Ideal R} (hI : I.IsTwoAbsorbing) :
    I.radical.IsTwoAbsorbing := by
  refine ⟨fun htop ↦ ?_, fun {a b c} ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ : (1 : R) ∈ I.radical := htop ▸ Submodule.mem_top
    exact IsTwoAbsorbing.one_notMem hI (by simpa only [one_pow] using hn)
  · rw [mul_pow, mul_pow] at hn
    rcases hI.mul_mem_or hn with hab | hac | hbc
    · exact Or.inl ⟨n, mul_pow a b n ▸ hab⟩
    · exact Or.inr (Or.inl ⟨n, mul_pow a c n ▸ hac⟩)
    · exact Or.inr (Or.inr ⟨n, mul_pow b c n ▸ hbc⟩)

/-- A proper ideal $I$ of a commutative semiring $R$ is *weakly 2-absorbing* (Badawi–Darani, 2013)
if whenever $0 \neq a b c \in I$ for $a, b, c \in R$, one has $a b \in I$ or $a c \in I$ or
$b c \in I$. -/
def IsWeaklyTwoAbsorbing (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b c : R⦄, a * b * c ≠ 0 → a * b * c ∈ I → a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I

/-- Definitional unfolding of `PaperLib.Ideal.IsWeaklyTwoAbsorbing`. -/
theorem isWeaklyTwoAbsorbing_def {I : Ideal R} :
    IsWeaklyTwoAbsorbing I =
      (I ≠ ⊤ ∧ ∀ ⦃a b c : R⦄,
        a * b * c ≠ 0 → a * b * c ∈ I → a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I) := by
  rfl

/-- Logical characterization of `PaperLib.Ideal.IsWeaklyTwoAbsorbing`. -/
theorem isWeaklyTwoAbsorbing_iff {I : Ideal R} :
    IsWeaklyTwoAbsorbing I ↔
      I ≠ ⊤ ∧ ∀ ⦃a b c : R⦄,
        a * b * c ≠ 0 → a * b * c ∈ I → a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I :=
  Iff.rfl

/-- Every weakly 2-absorbing ideal is proper. -/
theorem IsWeaklyTwoAbsorbing.ne_top {I : Ideal R} (hI : IsWeaklyTwoAbsorbing I) : I ≠ ⊤ :=
  hI.1

/-- The multiplicative identity $1$ does not belong to any weakly 2-absorbing ideal. -/
theorem IsWeaklyTwoAbsorbing.one_notMem {I : Ideal R} (hI : IsWeaklyTwoAbsorbing I) :
    (1 : R) ∉ I :=
  (ne_top_iff_one I).mp hI.ne_top

/-- Any commutative semiring admitting a weakly 2-absorbing ideal is nontrivial. -/
theorem IsWeaklyTwoAbsorbing.nontrivial {I : Ideal R} (hI : IsWeaklyTwoAbsorbing I) :
    Nontrivial R :=
  nontrivial_of_ne 0 1 fun h01 ↦ hI.one_notMem (h01 ▸ I.zero_mem)

/-- If $0 \neq a b c \in I$ for a weakly 2-absorbing ideal $I$, then $a b \in I$ or $a c \in I$ or
$b c \in I$. -/
theorem IsWeaklyTwoAbsorbing.mem_or_mem {I : Ideal R} (hI : IsWeaklyTwoAbsorbing I) {a b c : R}
    (hne : a * b * c ≠ 0) (h : a * b * c ∈ I) : a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I :=
  hI.2 hne h

/-- The improper ideal $\top$ is never weakly 2-absorbing. -/
@[simp]
theorem not_isWeaklyTwoAbsorbing_top : ¬IsWeaklyTwoAbsorbing (⊤ : Ideal R) :=
  fun h ↦ h.ne_top rfl

/-- A subsingleton commutative semiring admits no weakly 2-absorbing ideals. -/
theorem not_exists_isWeaklyTwoAbsorbing_of_subsingleton [Subsingleton R] :
    ¬∃ I : Ideal R, IsWeaklyTwoAbsorbing I :=
  fun ⟨I, hI⟩ ↦ hI.ne_top (Subsingleton.elim I ⊤)

/-- In any nontrivial commutative semiring, the zero ideal $\bot$ is weakly 2-absorbing. -/
@[simp]
theorem isWeaklyTwoAbsorbing_bot [Nontrivial R] : IsWeaklyTwoAbsorbing (⊥ : Ideal R) :=
  ⟨bot_ne_top, fun {_ _ _} hne hmem ↦ (hne (mem_bot.mp hmem)).elim⟩

/-- The zero ideal $\bot$ of a commutative semiring $R$ is weakly 2-absorbing if and only if $R$
is nontrivial. -/
theorem isWeaklyTwoAbsorbing_bot_iff_nontrivial :
    IsWeaklyTwoAbsorbing (⊥ : Ideal R) ↔ Nontrivial R :=
  ⟨IsWeaklyTwoAbsorbing.nontrivial, fun _ ↦ isWeaklyTwoAbsorbing_bot⟩

/-- Every 2-absorbing ideal of a commutative semiring is weakly 2-absorbing. -/
theorem IsTwoAbsorbing.isWeaklyTwoAbsorbing {I : Ideal R} (hI : I.IsTwoAbsorbing) :
    IsWeaklyTwoAbsorbing I :=
  ⟨hI.ne_top, fun {_ _ _} _ h ↦ hI.mul_mem_or h⟩

/-- Every prime ideal of a commutative semiring is weakly 2-absorbing. -/
theorem IsPrime.isWeaklyTwoAbsorbing {I : Ideal R} (hI : I.IsPrime) : IsWeaklyTwoAbsorbing I :=
  IsTwoAbsorbing.isWeaklyTwoAbsorbing hI.isTwoAbsorbing

end CommSemiring

/-! ### Ring homomorphism and ring equivalence transfers -/

section Transfers

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Pulling back a weakly 2-absorbing ideal along an injective ring homomorphism yields a weakly
2-absorbing ideal. -/
theorem IsWeaklyTwoAbsorbing.comap_of_injective {F : Type*} [FunLike F R S] [RingHomClass F R S]
    {f : F} (hf : Function.Injective f) {J : Ideal S} (hJ : IsWeaklyTwoAbsorbing J) :
    IsWeaklyTwoAbsorbing (J.comap f) := by
  refine ⟨comap_ne_top f hJ.ne_top, fun {a b c} hne h ↦ ?_⟩
  have hne' : f a * f b * f c ≠ 0 := by
    rw [← map_mul, ← map_mul]
    exact (map_ne_zero_iff f hf).mpr hne
  simp only [mem_comap, map_mul] at h ⊢
  exact hJ.mem_or_mem hne' h

/-- If `RingHom.ker f` is weakly 2-absorbing, then pulling back any weakly 2-absorbing ideal along
`f` yields a weakly 2-absorbing ideal. -/
theorem IsWeaklyTwoAbsorbing.comap_of_isWeaklyTwoAbsorbing_ker {F : Type*} [FunLike F R S]
    [RingHomClass F R S] {f : F} (hker : IsWeaklyTwoAbsorbing (RingHom.ker f)) {J : Ideal S}
    (hJ : IsWeaklyTwoAbsorbing J) : IsWeaklyTwoAbsorbing (J.comap f) := by
  refine ⟨comap_ne_top f hJ.ne_top, fun {a b c} hne h ↦ ?_⟩
  rw [mem_comap, map_mul, map_mul] at h
  by_cases hf0 : f a * f b * f c = 0
  · have hmem_ker : a * b * c ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_mul, map_mul]
      exact hf0
    rcases hker.mem_or_mem hne hmem_ker with hab | hac | hbc
    · rw [RingHom.mem_ker] at hab
      exact Or.inl (by simp [mem_comap, hab])
    · rw [RingHom.mem_ker] at hac
      exact Or.inr (Or.inl (by simp [mem_comap, hac]))
    · rw [RingHom.mem_ker] at hbc
      exact Or.inr (Or.inr (by simp [mem_comap, hbc]))
  · simpa only [mem_comap, map_mul] using hJ.mem_or_mem hf0 h

/-- Along a bijective ring homomorphism, preimage preserves and reflects the weakly 2-absorbing
property. -/
theorem isWeaklyTwoAbsorbing_comap_iff_of_bijective {F : Type*} [FunLike F R S]
    [RingHomClass F R S] {f : F} (hf : Function.Bijective f) {J : Ideal S} :
    IsWeaklyTwoAbsorbing (J.comap f) ↔ IsWeaklyTwoAbsorbing J := by
  refine ⟨fun h ↦ ⟨fun htop ↦ h.ne_top (htop ▸ comap_top), fun {x y z} hne hxyz ↦ ?_⟩,
    fun h ↦ h.comap_of_injective hf.1⟩
  obtain ⟨a, rfl⟩ := hf.2 x
  obtain ⟨b, rfl⟩ := hf.2 y
  obtain ⟨c, rfl⟩ := hf.2 z
  have hne' : a * b * c ≠ 0 := fun h0 ↦ hne (by rw [← map_mul, ← map_mul, h0, map_zero])
  have hmem : a * b * c ∈ J.comap f := by simpa only [mem_comap, map_mul] using hxyz
  simpa only [mem_comap, map_mul] using h.mem_or_mem hne' hmem

/-- Pulling back an ideal along a ring equivalence preserves and reflects the 2-absorbing
property. -/
@[simp]
theorem isTwoAbsorbing_comap_equiv_iff {E : Type*} [EquivLike E R S] [RingEquivClass E R S]
    (e : E) {J : Ideal S} : (J.comap e).IsTwoAbsorbing ↔ J.IsTwoAbsorbing := by
  have h : J.comap e = J.comap (RingHomClass.toRingHom e) := by ext; rfl
  rw [h]
  exact isTwoAbsorbing_comap_iff_of_surjective (EquivLike.surjective e)

/-- Pushing forward an ideal along a ring equivalence preserves and reflects the 2-absorbing
property. -/
@[simp]
theorem isTwoAbsorbing_map_equiv_iff {E : Type*} [EquivLike E R S] [RingEquivClass E R S]
    (e : E) {I : Ideal R} : (I.map e).IsTwoAbsorbing ↔ I.IsTwoAbsorbing := by
  rw [← isTwoAbsorbing_comap_equiv_iff e, comap_map_of_bijective e (EquivLike.bijective e)]

/-- Pulling back an ideal along a ring equivalence preserves and reflects the weakly 2-absorbing
property. -/
@[simp]
theorem isWeaklyTwoAbsorbing_comap_equiv_iff {E : Type*} [EquivLike E R S] [RingEquivClass E R S]
    (e : E) {J : Ideal S} : IsWeaklyTwoAbsorbing (J.comap e) ↔ IsWeaklyTwoAbsorbing J :=
  isWeaklyTwoAbsorbing_comap_iff_of_bijective (EquivLike.bijective e)

/-- Pushing forward an ideal along a ring equivalence preserves and reflects the weakly
2-absorbing property. -/
@[simp]
theorem isWeaklyTwoAbsorbing_map_equiv_iff {E : Type*} [EquivLike E R S] [RingEquivClass E R S]
    (e : E) {I : Ideal R} : IsWeaklyTwoAbsorbing (I.map e) ↔ IsWeaklyTwoAbsorbing I := by
  rw [← isWeaklyTwoAbsorbing_comap_equiv_iff e, comap_map_of_bijective e (EquivLike.bijective e)]

end Transfers

/-! ### Triple-product ideals -/

section Prod

variable {R₁ R₂ R₃ : Type*} [CommSemiring R₁] [CommSemiring R₂] [CommSemiring R₃]

/-- For commutative semirings $R_1, R_2, R_3$ with $R_2$ nontrivial and $R_2, R_3$ having no zero
divisors, the product ideal $\top \times (\bot \times \bot)$ in $R_1 \times (R_2 \times R_3)$ is
2-absorbing. -/
theorem isTwoAbsorbing_top_prod_bot_prod_bot [Nontrivial R₂] [NoZeroDivisors R₂]
    [NoZeroDivisors R₃] :
    ((⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃))).IsTwoAbsorbing := by
  refine ⟨fun htop ↦
      bot_ne_top (α := Ideal R₂) ((prod_eq_top_iff.mp (prod_eq_top_iff.mp htop).2).1),
    fun {a b c} hmem ↦ ?_⟩
  simp only [mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and, Prod.fst_mul,
    Prod.snd_mul] at hmem ⊢
  have h₂ : (a.2.1 = 0 ∨ b.2.1 = 0) ∨ c.2.1 = 0 :=
    (mul_eq_zero.mp hmem.1).imp mul_eq_zero.mp id
  have h₃ : (a.2.2 = 0 ∨ b.2.2 = 0) ∨ c.2.2 = 0 :=
    (mul_eq_zero.mp hmem.2).imp mul_eq_zero.mp id
  rcases h₂ with (ha₂ | hb₂) | hc₂
  · rcases h₃ with (ha₃ | hb₃) | hc₃
    · exact Or.inl ⟨by rw [ha₂, zero_mul], by rw [ha₃, zero_mul]⟩
    · exact Or.inl ⟨by rw [ha₂, zero_mul], by rw [hb₃, mul_zero]⟩
    · exact Or.inr (Or.inl ⟨by rw [ha₂, zero_mul], by rw [hc₃, mul_zero]⟩)
  · rcases h₃ with (ha₃ | hb₃) | hc₃
    · exact Or.inl ⟨by rw [hb₂, mul_zero], by rw [ha₃, zero_mul]⟩
    · exact Or.inl ⟨by rw [hb₂, mul_zero], by rw [hb₃, mul_zero]⟩
    · exact Or.inr (Or.inr ⟨by rw [hb₂, zero_mul], by rw [hc₃, mul_zero]⟩)
  · rcases h₃ with (ha₃ | hb₃) | hc₃
    · exact Or.inr (Or.inl ⟨by rw [hc₂, mul_zero], by rw [ha₃, zero_mul]⟩)
    · exact Or.inr (Or.inr ⟨by rw [hc₂, mul_zero], by rw [hb₃, zero_mul]⟩)
    · exact Or.inr (Or.inl ⟨by rw [hc₂, mul_zero], by rw [hc₃, mul_zero]⟩)

/-- For commutative semirings $R_1, R_2, R_3$ with $R_2$ nontrivial and $R_2, R_3$ having no zero
divisors, the product ideal $\top \times (\bot \times \bot)$ in $R_1 \times (R_2 \times R_3)$ is
weakly 2-absorbing. -/
theorem isWeaklyTwoAbsorbing_top_prod_bot_prod_bot [Nontrivial R₂] [NoZeroDivisors R₂]
    [NoZeroDivisors R₃] :
    IsWeaklyTwoAbsorbing ((⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃))) :=
  IsTwoAbsorbing.isWeaklyTwoAbsorbing isTwoAbsorbing_top_prod_bot_prod_bot

/-- In a triple product $R_1 \times (R_2 \times R_3)$ with $R_2, R_3$ nontrivial, for any nonzero
proper ideal $I_1$ of $R_1$, the product ideal $I_1 \times (\bot \times \bot)$ is not weakly
2-absorbing. -/
theorem not_isWeaklyTwoAbsorbing_prod_bot_prod_bot [Nontrivial R₂] [Nontrivial R₃]
    {I₁ : Ideal R₁} (hI₁₀ : I₁ ≠ ⊥) (hI₁ : I₁ ≠ ⊤) :
    ¬IsWeaklyTwoAbsorbing (I₁.prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃))) := by
  obtain ⟨a₁, ha₁, ha₁₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₁₀
  intro h
  let a : R₁ × R₂ × R₃ := (a₁, (1, 1))
  let b : R₁ × R₂ × R₃ := (1, (0, 1))
  let c : R₁ × R₂ × R₃ := (1, (1, 0))
  have habc_ne : a * b * c ≠ 0 :=
    fun h0 ↦ ha₁₀ (by simpa [a, b, c] using congrArg Prod.fst h0)
  have habc_mem : a * b * c ∈ I₁.prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃)) := by
    simp [a, b, c, mem_prod, ha₁]
  rcases h.mem_or_mem habc_ne habc_mem with hab | hac | hbc
  · simp [a, b, mem_prod] at hab
  · simp [a, c, mem_prod] at hac
  · have h₁ : (1 : R₁) ∈ I₁ := by simpa [b, c, mem_prod] using hbc
    exact ((ne_top_iff_one I₁).mp hI₁) h₁

/-- In a triple product $R_1 \times (R_2 \times R_3)$ of nontrivial commutative semirings, the zero
ideal $\bot$ is never 2-absorbing. -/
theorem not_isTwoAbsorbing_bot_prod_three [Nontrivial R₁] [Nontrivial R₂] [Nontrivial R₃] :
    ¬(⊥ : Ideal (R₁ × R₂ × R₃)).IsTwoAbsorbing := by
  intro h
  let a : R₁ × R₂ × R₃ := (0, (1, 1))
  let b : R₁ × R₂ × R₃ := (1, (0, 1))
  let c : R₁ × R₂ × R₃ := (1, (1, 0))
  have habc : a * b * c ∈ (⊥ : Ideal (R₁ × R₂ × R₃)) := by
    simp [a, b, c]
  rcases h.mul_mem_or habc with hab | hac | hbc
  · have h₃ : (1 : R₃) = 0 := by simpa [a, b, Prod.ext_iff] using mem_bot.mp hab
    exact one_ne_zero h₃
  · have h₂ : (1 : R₂) = 0 := by simpa [a, c, Prod.ext_iff] using mem_bot.mp hac
    exact one_ne_zero h₂
  · have h₁ : (1 : R₁) = 0 := by simpa [b, c, Prod.ext_iff] using mem_bot.mp hbc
    exact one_ne_zero h₁

end Prod

/-! ### Cube-vanishing and three-prime non-absorption over commutative rings -/

section CommRing

variable {R : Type*} [CommRing R]

private lemma mul_mem_of_mul_add_mem {I : Ideal R} {u w x : R} (hx : x ∈ I)
    (h : u * (w + x) ∈ I) : u * w ∈ I := by
  have hsub : u * (w + x) - u * x ∈ I := I.sub_mem h (I.mul_mem_left u hx)
  rwa [mul_add, add_sub_cancel_right] at hsub

private lemma mul_mem_of_add_mul_add_mem {I : Ideal R} {v w x y : R} (hx : x ∈ I) (hy : y ∈ I)
    (h : (v + x) * (w + y) ∈ I) : v * w ∈ I := by
  have htail : v * y + x * w + x * y ∈ I :=
    I.add_mem (I.add_mem (I.mul_mem_left v hy) (I.mul_mem_right w hx)) (I.mul_mem_left x hy)
  have hsub : (v + x) * (w + y) - (v * y + x * w + x * y) ∈ I := I.sub_mem h htail
  have heq : (v + x) * (w + y) - (v * y + x * w + x * y) = v * w := by ring
  rwa [heq] at hsub

private lemma weak_mul_two_ideal_eq_zero {I : Ideal R} (hI : IsWeaklyTwoAbsorbing I)
    {u v w : R} (huvw : u * v * w = 0) (huv : u * v ∉ I) (huw : u * w ∉ I) (hvw : v * w ∉ I)
    {x : R} (hx : x ∈ I) : u * v * x = 0 := by
  by_contra hne
  have heq : u * v * (w + x) = u * v * x := by
    rw [mul_add, huvw, zero_add]
  have hmem : u * v * (w + x) ∈ I := heq ▸ I.mul_mem_left (u * v) hx
  rcases hI.mem_or_mem (heq ▸ hne) hmem with h | h | h
  · exact huv h
  · exact huw (mul_mem_of_mul_add_mem hx h)
  · exact hvw (mul_mem_of_mul_add_mem hx h)

private lemma weak_mul_one_ideal_two_eq_zero {I : Ideal R} (hI : IsWeaklyTwoAbsorbing I)
    {u v w : R} (huvw : u * v * w = 0) (huv : u * v ∉ I) (huw : u * w ∉ I) (hvw : v * w ∉ I)
    (huvI : ∀ z ∈ I, u * v * z = 0) (huwI : ∀ z ∈ I, u * w * z = 0)
    {x y : R} (hx : x ∈ I) (hy : y ∈ I) : u * x * y = 0 := by
  by_contra hne
  have heq : u * (v + x) * (w + y) = u * x * y := by
    calc u * (v + x) * (w + y)
        = u * v * w + u * v * y + u * w * x + u * x * y := by ring
      _ = u * x * y := by simp [huvw, huvI y hy, huwI x hx]
  have hmem : u * (v + x) * (w + y) ∈ I := heq ▸ I.mul_mem_left (u * x) hy
  rcases hI.mem_or_mem (heq ▸ hne) hmem with h | h | h
  · exact huv (mul_mem_of_mul_add_mem hx h)
  · exact huw (mul_mem_of_mul_add_mem hy h)
  · exact hvw (mul_mem_of_add_mul_add_mem hx hy h)

/-- If $I$ is a weakly 2-absorbing ideal of a commutative ring $R$ that is not 2-absorbing, then
there exist $a, b, c \in R$ with $a b c = 0$ and $a b \notin I$, $a c \notin I$, $b c \notin I$. -/
theorem IsWeaklyTwoAbsorbing.exists_mul_eq_zero_of_not_isTwoAbsorbing {I : Ideal R}
    (hI : IsWeaklyTwoAbsorbing I) (hn : ¬I.IsTwoAbsorbing) :
    ∃ a b c : R, a * b * c = 0 ∧ a * b ∉ I ∧ a * c ∉ I ∧ b * c ∉ I := by
  rw [isTwoAbsorbing_iff] at hn
  push Not at hn
  obtain ⟨a, b, c, habc_mem, hab, hac, hbc⟩ := hn hI.ne_top
  refine ⟨a, b, c, ?_, hab, hac, hbc⟩
  by_contra hne
  rcases hI.mem_or_mem hne habc_mem with h | h | h
  exacts [hab h, hac h, hbc h]

/-- First-stage ideal annihilation for a triple-zero witness $(a, b, c)$ of a weakly 2-absorbing
ideal $I$: if $a b c = 0$ with $a b, a c, b c \notin I$, then $(a b) I = \bot$, $(a c) I = \bot$,
and $(b c) I = \bot$. -/
theorem IsWeaklyTwoAbsorbing.span_mul_eq_bot_of_mul_eq_zero {I : Ideal R}
    (hI : IsWeaklyTwoAbsorbing I) {a b c : R} (habc : a * b * c = 0)
    (hab : a * b ∉ I) (hac : a * c ∉ I) (hbc : b * c ∉ I) :
    span {a * b} * I = ⊥ ∧ span {a * c} * I = ⊥ ∧ span {b * c} * I = ⊥ := by
  have hacb : a * c * b = 0 := by rw [mul_right_comm, habc]
  have hbca : b * c * a = 0 := by rw [mul_comm (b * c) a, ← mul_assoc, habc]
  have hba : b * a ∉ I := by rwa [mul_comm]
  refine ⟨eq_bot_iff.mpr (Ideal.mul_le.mpr fun r hr x hx ↦ ?_),
    eq_bot_iff.mpr (Ideal.mul_le.mpr fun r hr x hx ↦ ?_),
    eq_bot_iff.mpr (Ideal.mul_le.mpr fun r hr x hx ↦ ?_)⟩
  · obtain ⟨k, rfl⟩ := mem_span_singleton.mp hr
    rw [Submodule.mem_bot, mul_right_comm,
      weak_mul_two_ideal_eq_zero hI habc hab hac hbc hx, zero_mul]
  · obtain ⟨k, rfl⟩ := mem_span_singleton.mp hr
    rw [Submodule.mem_bot, mul_right_comm,
      weak_mul_two_ideal_eq_zero hI hacb hac hab (by rwa [mul_comm]) hx, zero_mul]
  · obtain ⟨k, rfl⟩ := mem_span_singleton.mp hr
    rw [Submodule.mem_bot, mul_right_comm,
      weak_mul_two_ideal_eq_zero hI hbca hbc hba (by rwa [mul_comm]) hx, zero_mul]

/-- Second-stage ideal annihilation for a triple-zero witness $(a, b, c)$ of a weakly 2-absorbing
ideal $I$: if $a b c = 0$ with $a b, a c, b c \notin I$, then $(a) I^2 = \bot$, $(b) I^2 = \bot$,
and $(c) I^2 = \bot$. -/
theorem IsWeaklyTwoAbsorbing.span_mul_sq_eq_bot_of_mul_eq_zero {I : Ideal R}
    (hI : IsWeaklyTwoAbsorbing I) {a b c : R} (habc : a * b * c = 0)
    (hab : a * b ∉ I) (hac : a * c ∉ I) (hbc : b * c ∉ I) :
    span {a} * I ^ 2 = ⊥ ∧ span {b} * I ^ 2 = ⊥ ∧ span {c} * I ^ 2 = ⊥ := by
  have hacb : a * c * b = 0 := by rw [mul_right_comm, habc]
  have hbca : b * c * a = 0 := by rw [mul_comm (b * c) a, ← mul_assoc, habc]
  have hbac : b * a * c = 0 := by rw [mul_comm b a, habc]
  have hcab : c * a * b = 0 := by rw [mul_comm c a, mul_right_comm, habc]
  have hba : b * a ∉ I := by rwa [mul_comm]
  have habI : ∀ x ∈ I, a * b * x = 0 :=
    fun _ hx ↦ weak_mul_two_ideal_eq_zero hI habc hab hac hbc hx
  have hacI : ∀ x ∈ I, a * c * x = 0 :=
    fun _ hx ↦ weak_mul_two_ideal_eq_zero hI hacb hac hab (by rwa [mul_comm]) hx
  have hbcI : ∀ x ∈ I, b * c * x = 0 :=
    fun _ hx ↦ weak_mul_two_ideal_eq_zero hI hbca hbc hba (by rwa [mul_comm]) hx
  have hsq_ann : ∀ {u : R}, (∀ x ∈ I, ∀ y ∈ I, u * x * y = 0) → span {u} * I ^ 2 = ⊥ := by
    intro u hu
    refine eq_bot_iff.mpr (Ideal.mul_le.mpr fun r hr z hz ↦ ?_)
    obtain ⟨k, rfl⟩ := mem_span_singleton.mp hr
    have hker : I ^ 2 ≤ LinearMap.ker (LinearMap.mulLeft R (u * k)) := by
      rw [sq]
      exact Ideal.mul_le.mpr fun x hx y hy ↦ by
        change u * k * (x * y) = 0
        calc u * k * (x * y) = k * (u * x * y) := by ring
          _ = 0 := by rw [hu x hx y hy, mul_zero]
    exact hker hz
  refine ⟨hsq_ann fun _ hx _ hy ↦
      weak_mul_one_ideal_two_eq_zero hI habc hab hac hbc habI hacI hx hy,
    hsq_ann fun _ hx _ hy ↦
      weak_mul_one_ideal_two_eq_zero hI hbac hba hbc hac
        (fun z hz ↦ by simpa only [mul_comm b a] using habI z hz) hbcI hx hy,
    hsq_ann fun _ hx _ hy ↦
      weak_mul_one_ideal_two_eq_zero hI hcab (by rwa [mul_comm]) (by rwa [mul_comm]) hab
        (fun z hz ↦ by simpa only [mul_comm c a] using hacI z hz)
        (fun z hz ↦ by simpa only [mul_comm c b] using hbcI z hz) hx hy⟩

/-- Over any commutative ring $R$, if an ideal $I$ is weakly 2-absorbing
(`PaperLib.Ideal.IsWeaklyTwoAbsorbing`) but not 2-absorbing (`¬I.IsTwoAbsorbing`), then
$I^3 = \bot$. -/
theorem IsWeaklyTwoAbsorbing.pow_three_eq_bot_of_not_isTwoAbsorbing {I : Ideal R}
    (hI : IsWeaklyTwoAbsorbing I) (hn : ¬I.IsTwoAbsorbing) : I ^ 3 = ⊥ := by
  obtain ⟨a, b, c, habc, hab, hac, hbc⟩ := hI.exists_mul_eq_zero_of_not_isTwoAbsorbing hn
  have hacb : a * c * b = 0 := by rw [mul_right_comm, habc]
  have hbca : b * c * a = 0 := by rw [mul_comm (b * c) a, ← mul_assoc, habc]
  have hbac : b * a * c = 0 := by rw [mul_comm b a, habc]
  have hcab : c * a * b = 0 := by rw [mul_comm c a, mul_right_comm, habc]
  have hb_ac : b * a ∉ I := by rwa [mul_comm]
  have habI : ∀ x ∈ I, a * b * x = 0 :=
    fun _ hx ↦ weak_mul_two_ideal_eq_zero hI habc hab hac hbc hx
  have hacI : ∀ x ∈ I, a * c * x = 0 :=
    fun _ hx ↦ weak_mul_two_ideal_eq_zero hI hacb hac hab (by rwa [mul_comm]) hx
  have hbcI : ∀ x ∈ I, b * c * x = 0 :=
    fun _ hx ↦ weak_mul_two_ideal_eq_zero hI hbca hbc hb_ac (by rwa [mul_comm]) hx
  have haII : ∀ x ∈ I, ∀ y ∈ I, a * x * y = 0 :=
    fun _ hx _ hy ↦ weak_mul_one_ideal_two_eq_zero hI habc hab hac hbc habI hacI hx hy
  have hbII : ∀ x ∈ I, ∀ y ∈ I, b * x * y = 0 := by
    intro x hx y hy
    refine weak_mul_one_ideal_two_eq_zero hI hbac hb_ac hbc hac ?_ hbcI hx hy
    intro z hz
    simpa only [mul_comm b a] using habI z hz
  have hcII : ∀ x ∈ I, ∀ y ∈ I, c * x * y = 0 := by
    intro x hx y hy
    refine weak_mul_one_ideal_two_eq_zero hI hcab
      (by rwa [mul_comm]) (by rwa [mul_comm]) hab ?_ ?_ hx hy
    · intro z hz
      simpa only [mul_comm c a] using hacI z hz
    · intro z hz
      simpa only [mul_comm c b] using hbcI z hz
  have hIII : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x * y * z = 0 := by
    intro x hx y hy z hz
    by_contra hne
    have heq : (a + x) * (b + y) * (c + z) = x * y * z := by
      calc (a + x) * (b + y) * (c + z)
          = a * b * c + a * b * z + a * c * y + b * c * x +
              a * y * z + b * x * z + c * x * y + x * y * z := by ring
        _ = x * y * z := by
            simp [habc, habI z hz, hacI y hy, hbcI x hx, haII y hy z hz, hbII x hx z hz,
              hcII x hx y hy]
    have hmem : (a + x) * (b + y) * (c + z) ∈ I := heq ▸ I.mul_mem_left (x * y) hz
    rcases hI.mem_or_mem (heq ▸ hne) hmem with h | h | h
    · exact hab (mul_mem_of_add_mul_add_mem hx hy h)
    · exact hac (mul_mem_of_add_mul_add_mem hx hz h)
    · exact hbc (mul_mem_of_add_mul_add_mem hy hz h)
  rw [eq_bot_iff, show I ^ 3 = I * I * I by ring, Ideal.mul_le]
  intro u hu z hz
  have hker : I * I ≤ LinearMap.ker (LinearMap.mulRight R z) :=
    Ideal.mul_le.mpr fun x hx y hy ↦ hIII x hx y hy z hz
  exact mem_bot.mpr (hker hu)

/-- Over any commutative ring $R$, if $I$ is weakly 2-absorbing but not 2-absorbing, then
$\sqrt{I} = \mathrm{nilradical}(R)$. -/
theorem IsWeaklyTwoAbsorbing.radical_eq_nilradical_of_not_isTwoAbsorbing {I : Ideal R}
    (hI : IsWeaklyTwoAbsorbing I) (hn : ¬I.IsTwoAbsorbing) : I.radical = nilradical R := by
  have hpow := hI.pow_three_eq_bot_of_not_isTwoAbsorbing hn
  refine le_antisymm ((radical_isRadical (0 : Ideal R)).radical_le_iff.mpr fun x hx ↦ ?_)
    (radical_mono bot_le)
  exact mem_nilradical.mpr ⟨3, mem_bot.mp (hpow ▸ Ideal.pow_mem_pow hx 3)⟩

/-- Over any commutative ring $R$, every non-2-absorbing weakly 2-absorbing ideal is contained in
$\mathrm{nilradical}(R)$. -/
theorem IsWeaklyTwoAbsorbing.le_nilradical_of_not_isTwoAbsorbing {I : Ideal R}
    (hI : IsWeaklyTwoAbsorbing I) (hn : ¬I.IsTwoAbsorbing) : I ≤ nilradical R :=
  hI.radical_eq_nilradical_of_not_isTwoAbsorbing hn ▸ I.le_radical

/-- If $I$ is a weakly 2-absorbing ideal of a commutative ring $R$ with $I^3 \neq \bot$, then $I$ is
2-absorbing. -/
theorem IsWeaklyTwoAbsorbing.isTwoAbsorbing_of_pow_three_ne_bot {I : Ideal R}
    (hI : IsWeaklyTwoAbsorbing I) (hpow : I ^ 3 ≠ ⊥) : I.IsTwoAbsorbing := by
  by_contra hn
  exact hpow (hI.pow_three_eq_bot_of_not_isTwoAbsorbing hn)

/-- Over a reduced commutative ring $R$, every nonzero weakly 2-absorbing ideal is 2-absorbing. -/
theorem IsWeaklyTwoAbsorbing.isTwoAbsorbing_of_ne_bot [IsReduced R] {I : Ideal R}
    (hI : IsWeaklyTwoAbsorbing I) (hne : I ≠ ⊥) : I.IsTwoAbsorbing := by
  refine hI.isTwoAbsorbing_of_pow_three_ne_bot fun hpow ↦ hne (eq_bot_iff.mpr fun x hx ↦ ?_)
  have hx3 : x ^ 3 = 0 := mem_bot.mp (hpow ▸ Ideal.pow_mem_pow hx 3)
  exact mem_bot.mpr (IsNilpotent.eq_zero ⟨3, hx3⟩)

/-- Over a reduced commutative ring $R$, a nonzero ideal $I$ is weakly 2-absorbing if and only if
$I$ is 2-absorbing. -/
theorem isWeaklyTwoAbsorbing_iff_isTwoAbsorbing_of_isReduced [IsReduced R] {I : Ideal R}
    (hne : I ≠ ⊥) : IsWeaklyTwoAbsorbing I ↔ I.IsTwoAbsorbing :=
  ⟨fun hI ↦ hI.isTwoAbsorbing_of_ne_bot hne, IsTwoAbsorbing.isWeaklyTwoAbsorbing⟩

/-- Over a nontrivial reduced commutative ring $R$, an ideal $I$ is weakly 2-absorbing if and only
if $I$ is 2-absorbing or $I = \bot$. -/
theorem isWeaklyTwoAbsorbing_iff_isTwoAbsorbing_or_eq_bot [Nontrivial R] [IsReduced R]
    {I : Ideal R} : IsWeaklyTwoAbsorbing I ↔ I.IsTwoAbsorbing ∨ I = ⊥ := by
  refine ⟨fun hI ↦ ?_, ?_⟩
  · by_cases hbot : I = ⊥
    · exact Or.inr hbot
    · exact Or.inl (hI.isTwoAbsorbing_of_ne_bot hbot)
  · rintro (hI | rfl)
    · exact IsTwoAbsorbing.isWeaklyTwoAbsorbing hI
    · exact isWeaklyTwoAbsorbing_bot

private lemma exists_mem_notMem_notMem {I J K : Ideal R} (hIJ : ¬I ≤ J) (hIK : ¬I ≤ K) :
    ∃ a ∈ I, a ∉ J ∧ a ∉ K := by
  obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp hIJ
  obtain ⟨y, hyI, hyK⟩ := IsConcreteLE.not_le_iff_exists.mp hIK
  by_cases hxK : x ∈ K
  · by_cases hyJ : y ∈ J
    · refine ⟨x + y, I.add_mem hxI hyI, fun hxyJ ↦ hxJ ?_, fun hxyK ↦ hyK ?_⟩
      · simpa only [add_sub_cancel_right] using J.sub_mem hxyJ hyJ
      · simpa only [add_sub_cancel_left] using K.sub_mem hxyK hxK
    · exact ⟨y, hyI, hyJ, hyK⟩
  · exact ⟨x, hxI, hxJ, hxK⟩

/-- Over any commutative ring $R$, if $P_1, P_2, P_3$ are three pairwise incomparable prime ideals,
then $P_1 \sqcap P_2 \sqcap P_3$ is not 2-absorbing. -/
theorem not_isTwoAbsorbing_inf_three_prime {P₁ P₂ P₃ : Ideal R}
    (hP₁ : P₁.IsPrime) (hP₂ : P₂.IsPrime) (hP₃ : P₃.IsPrime)
    (h₁₂ : ¬P₁ ≤ P₂) (h₁₃ : ¬P₁ ≤ P₃) (h₂₁ : ¬P₂ ≤ P₁)
    (h₂₃ : ¬P₂ ≤ P₃) (h₃₁ : ¬P₃ ≤ P₁) (h₃₂ : ¬P₃ ≤ P₂) :
    ¬(P₁ ⊓ P₂ ⊓ P₃).IsTwoAbsorbing := by
  obtain ⟨a, ha₁, ha₂, ha₃⟩ := exists_mem_notMem_notMem h₁₂ h₁₃
  obtain ⟨b, hb₂, hb₁, hb₃⟩ := exists_mem_notMem_notMem h₂₁ h₂₃
  obtain ⟨c, hc₃, hc₁, hc₂⟩ := exists_mem_notMem_notMem h₃₁ h₃₂
  intro h
  have habc : a * b * c ∈ P₁ ⊓ P₂ ⊓ P₃ :=
    ⟨⟨P₁.mul_mem_right c (P₁.mul_mem_right b ha₁),
      P₂.mul_mem_right c (P₂.mul_mem_left a hb₂)⟩,
      P₃.mul_mem_left (a * b) hc₃⟩
  rcases h.mul_mem_or habc with hab | hac | hbc
  · exact hP₃.mul_notMem ha₃ hb₃ hab.2
  · exact hP₂.mul_notMem ha₂ hc₂ hac.1.2
  · exact hP₁.mul_notMem hb₁ hc₁ hbc.1.1

/-- Over any commutative ring $R$, if $M_1, M_2, M_3$ are three pairwise distinct maximal ideals,
then $M_1 \sqcap M_2 \sqcap M_3$ is not 2-absorbing. -/
theorem not_isTwoAbsorbing_inf_three_maximal {M₁ M₂ M₃ : Ideal R}
    (hM₁ : M₁.IsMaximal) (hM₂ : M₂.IsMaximal) (hM₃ : M₃.IsMaximal)
    (h₁₂ : M₁ ≠ M₂) (h₁₃ : M₁ ≠ M₃) (h₂₃ : M₂ ≠ M₃) :
    ¬(M₁ ⊓ M₂ ⊓ M₃).IsTwoAbsorbing :=
  not_isTwoAbsorbing_inf_three_prime hM₁.isPrime hM₂.isPrime hM₃.isPrime
    (fun h ↦ h₁₂ (hM₁.eq_of_le hM₂.ne_top h))
    (fun h ↦ h₁₃ (hM₁.eq_of_le hM₃.ne_top h))
    (fun h ↦ h₁₂.symm (hM₂.eq_of_le hM₁.ne_top h))
    (fun h ↦ h₂₃ (hM₂.eq_of_le hM₃.ne_top h))
    (fun h ↦ h₁₃.symm (hM₃.eq_of_le hM₁.ne_top h))
    (fun h ↦ h₂₃.symm (hM₃.eq_of_le hM₂.ne_top h))

end CommRing

/-! ### Concrete separating witnesses -/

section Witnesses

private lemma isMaximal_span_nat_prime_int {p : ℕ} (hp : Nat.Prime p) :
    (span {(p : ℤ)}).IsMaximal := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hbot : (⊥ : Ideal (ZMod p)).IsMaximal :=
    isMaximal_iff.mpr ⟨fun h ↦ one_ne_zero (mem_bot.mp h), fun J x _ hx0 hxJ ↦ by
      have hx0' : x ≠ 0 := fun h0 ↦ hx0 (mem_bot.mpr h0)
      simpa only [inv_mul_cancel₀ hx0'] using J.mul_mem_left x⁻¹ hxJ⟩
  have hcomap : (⊥ : Ideal (ZMod p)).comap (Int.castRingHom (ZMod p)) = span {(p : ℤ)} := by
    ext x
    simp [mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← hcomap]
  exact comap_isMaximal_of_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod p)))

/-- In $\mathbb{Z}$, the principal ideal $(6)$ is 2-absorbing as the intersection $(2) \sqcap (3)$
of two prime ideals. -/
theorem isTwoAbsorbing_span_six_int : (span {(6 : ℤ)}).IsTwoAbsorbing := by
  have h2 : (span {(2 : ℤ)}).IsPrime :=
    (isMaximal_span_nat_prime_int Nat.prime_two).isPrime
  have h3 : (span {(3 : ℤ)}).IsPrime :=
    (isMaximal_span_nat_prime_int Nat.prime_three).isPrime
  have heq : (span {(6 : ℤ)}) = span {(2 : ℤ)} ⊓ span {(3 : ℤ)} := by
    ext n
    simp only [mem_inf, mem_span_singleton]
    omega
  rw [heq]
  exact h2.inf_isTwoAbsorbing h3

/-- In $\mathbb{Z}$, the 2-absorbing ideal $(6)$ is not prime. -/
theorem not_isPrime_span_six_int : ¬(span {(6 : ℤ)}).IsPrime := by
  intro h
  have h23 : (2 : ℤ) * 3 ∈ span {(6 : ℤ)} := mem_span_singleton.mpr ⟨1, by ring⟩
  rcases h.mem_or_mem h23 with h2 | h3 <;>
    · rw [mem_span_singleton] at *
      omega

/-- In $\mathbb{Z}/12\mathbb{Z}$, the principal ideal $(6)$ is 2-absorbing. -/
theorem isTwoAbsorbing_span_six_zmod_twelve : (span {(6 : ZMod 12)}).IsTwoAbsorbing := by
  have hcomap : (span {(6 : ZMod 12)}).comap (Int.castRingHom (ZMod 12)) = span {(6 : ℤ)} := by
    ext n
    simp only [mem_comap, eq_intCast, mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      have hdvd : ((12 : ℕ) : ℤ) ∣ n - 6 * (k.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hk, sub_self]
      omega
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; rfl⟩
  exact (isTwoAbsorbing_comap_iff_of_surjective
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod 12)))).mp
    (hcomap ▸ isTwoAbsorbing_span_six_int)

/-- In $\mathbb{Z}/12\mathbb{Z}$, the 2-absorbing ideal $(6)$ is not prime. -/
theorem not_isPrime_span_six_zmod_twelve : ¬(span {(6 : ZMod 12)}).IsPrime := by
  intro h
  let f : ZMod 12 →+* ZMod 6 := ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6)
  have hf6 : f 6 = 0 := by decide
  have h23 : (2 : ZMod 12) * 3 ∈ span {(6 : ZMod 12)} :=
    mem_span_singleton.mpr ⟨1, by decide⟩
  rcases h.mem_or_mem h23 with h2 | h3
  · obtain ⟨k, hk⟩ := mem_span_singleton.mp h2
    have hf2 : f 2 = 0 := by
      have hfk := congr_arg f hk
      rwa [map_mul, hf6, zero_mul] at hfk
    exact absurd hf2 (by decide)
  · obtain ⟨k, hk⟩ := mem_span_singleton.mp h3
    have hf3 : f 3 = 0 := by
      have hfk := congr_arg f hk
      rwa [map_mul, hf6, zero_mul] at hfk
    exact absurd hf3 (by decide)

/-- In $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$,
the zero ideal $\bot$ is weakly 2-absorbing. -/
theorem isWeaklyTwoAbsorbing_bot_zmod_two_prod_three :
    IsWeaklyTwoAbsorbing (⊥ : Ideal (ZMod 2 × ZMod 2 × ZMod 2)) :=
  isWeaklyTwoAbsorbing_bot

/-- In $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$,
the zero ideal $\bot$ is not 2-absorbing, separating `PaperLib.Ideal.IsWeaklyTwoAbsorbing` from
`Ideal.IsTwoAbsorbing`. -/
theorem not_isTwoAbsorbing_bot_zmod_two_prod_three :
    ¬(⊥ : Ideal (ZMod 2 × ZMod 2 × ZMod 2)).IsTwoAbsorbing :=
  not_isTwoAbsorbing_bot_prod_three

/-- In $\mathbb{Z}$, the principal ideal $(30) = (2) \sqcap (3) \sqcap (5)$ is not 2-absorbing as
an intersection of three pairwise distinct maximal ideals. -/
theorem not_isTwoAbsorbing_span_thirty_int : ¬(span {(30 : ℤ)}).IsTwoAbsorbing := by
  have h2 := isMaximal_span_nat_prime_int Nat.prime_two
  have h3 := isMaximal_span_nat_prime_int Nat.prime_three
  have h5 := isMaximal_span_nat_prime_int (by decide : Nat.Prime 5)
  have heq : (span {(30 : ℤ)}) = span {(2 : ℤ)} ⊓ span {(3 : ℤ)} ⊓ span {(5 : ℤ)} := by
    ext n
    simp only [mem_inf, mem_span_singleton]
    omega
  have h23 : (span {(2 : ℤ)}) ≠ span {(3 : ℤ)} := fun h ↦ by
    have : (2 : ℤ) ∈ span {(3 : ℤ)} := h ▸ mem_span_singleton_self 2
    rw [mem_span_singleton] at this
    omega
  have h25 : (span {(2 : ℤ)}) ≠ span {(5 : ℤ)} := fun h ↦ by
    have : (2 : ℤ) ∈ span {(5 : ℤ)} := h ▸ mem_span_singleton_self 2
    rw [mem_span_singleton] at this
    omega
  have h35 : (span {(3 : ℤ)}) ≠ span {(5 : ℤ)} := fun h ↦ by
    have : (3 : ℤ) ∈ span {(5 : ℤ)} := h ▸ mem_span_singleton_self 3
    rw [mem_span_singleton] at this
    omega
  rw [heq]
  exact not_isTwoAbsorbing_inf_three_maximal h2 h3 h5 h23 h25 h35

end Witnesses

end PaperLib.Ideal
