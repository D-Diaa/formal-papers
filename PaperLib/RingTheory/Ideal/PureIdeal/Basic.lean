module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.Nilpotent.Lemmas

import PaperLib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Tactic.TFAE
import TauCeti.RingTheory.Ideal.Pure

/-!
# Pure and $N$-Pure Ideals

An ideal $I$ of a commutative ring $R$ is *pure* (`Ideal.Pure I`) when $R / I$ is flat over $R$,
equivalently when every $a \in I$ satisfies $a(1 - b) = 0$ for some $b \in I$ or
$\mathrm{Ann}(a) + I = R$. Relaxing vanishing to nilpotence gives *$N$-pure* ideals
(`PaperLib.Ideal.IsNPure`): every $a \in I$ admits $b \in I$ with $a(1 - b) \in \mathfrak{N}(R)$,
equivalently $a^n(1 - b) = 0$ for some $n \ge 1$ and $b \in I$, equivalently
$\mathrm{Ann}(a^t) + I = R$ for some $t \ge 1$, equivalently $\sqrt{I}$ is $N$-pure, equivalently
there exists a unique pure ideal $J \le I$ with $\sqrt{I} = \sqrt{J}$ (namely
$J = \{a \in R \mid \mathrm{Ann}(a) + I = R\}$).

Both pure and $N$-pure ideals are closed under finite products and natural-number powers and
collapse to $\{0, R\}$ in integral domains. We also record a general elementwise commutation
identity for $R$-module endomorphisms (`PaperLib.Module.End.commute_apply_of_smul_eq`) at any
element fixed by a scalar in the ideal.

## Main declarations

* `PaperLib.Ideal.pure_iff_forall_exists_mul_one_sub_eq_zero`,
  `PaperLib.Ideal.pure_iff_colon_sup_eq_top`, `PaperLib.Ideal.Pure.bot`,
  `PaperLib.Ideal.Pure.top`, `PaperLib.Ideal.Pure.mul`, `PaperLib.Ideal.Pure.pow`,
  `PaperLib.Ideal.Pure.isDomain_iff`: elementwise pure ideal characterizations, product and power
  closure, and domain dichotomy.
* `PaperLib.Ideal.IsNPure`, `PaperLib.Ideal.isNPure_def`, `PaperLib.Ideal.isNPure_iff`,
  `PaperLib.Ideal.isNPure_bot`, `PaperLib.Ideal.isNPure_top`, `PaperLib.Ideal.Pure.isNPure`:
  $N$-pure ideals and baseline closure facts.
* `PaperLib.Ideal.isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero`,
  `PaperLib.Ideal.isNPure_iff_forall_colon_pow_sup_eq_top`,
  `PaperLib.Ideal.mem_radical_iff_exists_colon_pow_sup_eq_top_of_isNPure`,
  `PaperLib.Ideal.radical_eq_setOf_colon_pow_sup_eq_top_of_isNPure`,
  `PaperLib.Ideal.IsNPure.radical`, `PaperLib.Ideal.IsNPure.existsUnique_pure_radical_eq`,
  `PaperLib.Ideal.isNPure_tfae`, `PaperLib.Ideal.isNPure_iff_radical_isNPure`,
  `PaperLib.Ideal.isNPure_iff_existsUnique_pure_radical_eq`,
  `PaperLib.Ideal.IsNPure.isDomain_iff`, `PaperLib.Ideal.IsNPure.mul`,
  `PaperLib.Ideal.IsNPure.pow`: fivefold characterization of $N$-purity, unique pure companion
  sharing the radical, and domain/product closure.
* `PaperLib.Module.End.commute_apply_of_smul_eq`: elementwise commutation of `R`-endomorphisms at
  a scalar-fixed element of an ideal.
-/

public section

namespace PaperLib

namespace Ideal

section PureIdeal

variable {R : Type*} [CommRing R]

private lemma colon_singleton_sup_eq_top_iff {I : Ideal R} {r : R} :
    (⊥ : Ideal R).colon {r} ⊔ I = ⊤ ↔ ∃ b ∈ I, r * (1 - b) = 0 := by
  constructor
  · intro htop
    have h1 : (1 : R) ∈ (⊥ : Ideal R).colon {r} ⊔ I := (_root_.Ideal.eq_top_iff_one _).mp htop
    obtain ⟨x, hx, b, hb, hxb⟩ := Submodule.mem_sup.mp h1
    refine ⟨b, hb, ?_⟩
    have hx_sub : x = 1 - b := eq_sub_of_add_eq hxb
    have hx_mul : x * r = 0 := by
      simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hx
    rw [mul_comm, ← hx_sub, hx_mul]
  · rintro ⟨b, hb, hmul⟩
    refine (_root_.Ideal.eq_top_iff_one _).mpr ?_
    have hcol : 1 - b ∈ (⊥ : Ideal R).colon {r} := by
      rw [← Submodule.colon_span, ← _root_.Ideal.span_singleton_le_iff_mem,
        _root_.Ideal.le_colon_set_iff, _root_.Ideal.span_singleton_mul_span_singleton,
        mul_comm (1 - b) r, hmul, _root_.Ideal.span_singleton_zero]
    have h1 : (1 : R) = (1 - b) + b := by ring
    rw [h1]
    exact Submodule.add_mem_sup hcol hb

/-- An ideal `I` of a commutative ring `R` is pure if and only if every `a ∈ I` satisfies
`a * (1 - b) = 0` for some `b ∈ I`. -/
theorem pure_iff_forall_exists_mul_one_sub_eq_zero (I : Ideal R) :
    I.Pure ↔ ∀ a ∈ I, ∃ b ∈ I, a * (1 - b) = 0 := by
  rw [_root_.Ideal.pure_iff_forall_exists_eq_mul]
  refine forall₂_congr fun a _ ↦ exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
  rw [mul_sub, mul_one, sub_eq_zero, eq_comm]

/-- An ideal `I` of a commutative ring `R` is pure if and only if `(⊥ : Ideal R).colon {a} ⊔ I = ⊤`
for every `a ∈ I`. -/
theorem pure_iff_colon_sup_eq_top (I : Ideal R) :
    I.Pure ↔ ∀ a ∈ I, (⊥ : Ideal R).colon {a} ⊔ I = ⊤ := by
  rw [pure_iff_forall_exists_mul_one_sub_eq_zero]
  exact forall₂_congr fun _ _ ↦ colon_singleton_sup_eq_top_iff.symm

/-- The zero ideal `⊥` of any commutative ring `R` is pure. -/
theorem Pure.bot : (⊥ : Ideal R).Pure :=
  (pure_iff_forall_exists_mul_one_sub_eq_zero (⊥ : Ideal R)).mpr fun a ha ↦
    ⟨0, zero_mem _, by simp [_root_.Ideal.mem_bot.mp ha]⟩

/-- The unit ideal `⊤` of any commutative ring `R` is pure. -/
theorem Pure.top : (⊤ : Ideal R).Pure :=
  (pure_iff_forall_exists_mul_one_sub_eq_zero (⊤ : Ideal R)).mpr fun _ _ ↦
    ⟨1, Submodule.mem_top, by simp⟩

/-- The product of two pure ideals in a commutative ring is pure. -/
theorem Pure.mul {I J : Ideal R} (hI : I.Pure) (hJ : J.Pure) : (I * J).Pure := by
  rw [pure_iff_forall_exists_mul_one_sub_eq_zero] at hI hJ ⊢
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    obtain ⟨e₁, he₁, hae₁⟩ := hI a ha
    obtain ⟨e₂, he₂, hbe₂⟩ := hJ b hb
    refine ⟨e₁ * e₂, _root_.Ideal.mul_mem_mul he₁ he₂, ?_⟩
    have h1 : (a * b) * (1 - e₁ * e₂) =
        (a * (1 - e₁)) * b + (a * e₁) * (b * (1 - e₂)) := by ring
    rw [h1, hae₁, hbe₂, zero_mul, mul_zero, add_zero]
  · rintro y z ⟨e₁, he₁, hy⟩ ⟨e₂, he₂, hz⟩
    refine ⟨e₁ + e₂ - e₁ * e₂, sub_mem (add_mem he₁ he₂) ((I * J).mul_mem_right e₂ he₁), ?_⟩
    have h1 : (y + z) * (1 - (e₁ + e₂ - e₁ * e₂)) =
        (y * (1 - e₁)) * (1 - e₂) + (z * (1 - e₂)) * (1 - e₁) := by ring
    rw [h1, hy, hz, zero_mul, zero_mul, add_zero]

/-- Every natural-number power of a pure ideal in a commutative ring is pure. -/
theorem Pure.pow {I : Ideal R} (hI : I.Pure) (n : ℕ) : (I ^ n).Pure := by
  induction n with
  | zero =>
    rw [pow_zero, _root_.Ideal.one_eq_top]
    exact Pure.top
  | succ n ih =>
    rw [pow_succ]
    exact Pure.mul ih hI

/-- In an integral domain `R`, the only pure ideals are `⊥` and `⊤`. -/
theorem Pure.isDomain_iff [IsDomain R] (I : Ideal R) : I.Pure ↔ I = ⊥ ∨ I = ⊤ := by
  constructor
  · intro hI
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · obtain ⟨a, ha, ha0⟩ := I.ne_bot_iff.mp hbot
      obtain ⟨b, hb, hmul⟩ := (pure_iff_forall_exists_mul_one_sub_eq_zero I).mp hI a ha
      have hsub : 1 - b = 0 := (mul_eq_zero.mp hmul).resolve_left ha0
      exact Or.inr ((_root_.Ideal.eq_top_iff_one I).mpr (sub_eq_zero.mp hsub ▸ hb))
  · rintro (rfl | rfl)
    · exact Pure.bot
    · exact Pure.top

end PureIdeal

/-! ### $N$-pure ideals and fivefold characterization -/

section IsNPure

variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is *$N$-pure* if every `a ∈ I` admits `b ∈ I` such
that `a * (1 - b)` belongs to `nilradical R`. -/
def IsNPure (I : Ideal R) : Prop :=
  ∀ a ∈ I, ∃ b ∈ I, a * (1 - b) ∈ nilradical R

/-- Definitional expansion of `PaperLib.Ideal.IsNPure`. -/
lemma isNPure_def (I : Ideal R) :
    IsNPure I ↔ ∀ a ∈ I, ∃ b ∈ I, a * (1 - b) ∈ nilradical R :=
  Iff.rfl

/-- Elementwise characterization of `PaperLib.Ideal.IsNPure`. -/
@[grind =]
theorem isNPure_iff {I : Ideal R} :
    IsNPure I ↔ ∀ a ∈ I, ∃ b ∈ I, a * (1 - b) ∈ nilradical R :=
  Iff.rfl

/-- The zero ideal `⊥` of any commutative ring `R` is $N$-pure. -/
@[simp]
theorem isNPure_bot : IsNPure (⊥ : Ideal R) :=
  fun a ha ↦ ⟨0, zero_mem _, by simp [_root_.Ideal.mem_bot.mp ha]⟩

/-- The unit ideal `⊤` of any commutative ring `R` is $N$-pure. -/
@[simp]
theorem isNPure_top : IsNPure (⊤ : Ideal R) :=
  fun _ _ ↦ ⟨1, Submodule.mem_top, by simp⟩

/-- Every pure ideal is $N$-pure. -/
theorem Pure.isNPure {I : Ideal R} (hI : I.Pure) : IsNPure I := by
  intro a ha
  obtain ⟨b, hb, hmul⟩ := (pure_iff_forall_exists_mul_one_sub_eq_zero I).mp hI a ha
  exact ⟨b, hb, hmul ▸ zero_mem _⟩

private lemma one_sub_one_sub_pow_mem {I : Ideal R} {b : R} (hb : b ∈ I) (n : ℕ) :
    1 - (1 - b) ^ n ∈ I := by
  rw [← _root_.Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow, map_sub, map_one,
    _root_.Ideal.Quotient.eq_zero_iff_mem.mpr hb, sub_zero, one_pow, sub_self]

/-- An ideal `I` of a commutative ring `R` is $N$-pure if and only if every `a ∈ I` admits `n ≥ 1`
and `b ∈ I` such that `a ^ n * (1 - b) = 0`. -/
theorem isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero (I : Ideal R) :
    IsNPure I ↔ ∀ a ∈ I, ∃ n ≥ 1, ∃ b ∈ I, a ^ n * (1 - b) = 0 := by
  constructor
  · intro hI a ha
    obtain ⟨c, hc, hnil⟩ := hI a ha
    obtain ⟨k, hk⟩ := mem_nilradical.mp hnil
    let n : ℕ := max k 1
    have hn : n ≥ 1 := le_max_right k 1
    have hpow : (a * (1 - c)) ^ n = 0 := by
      have hk_le : k ≤ n := le_max_left k 1
      rw [← Nat.add_sub_of_le hk_le, pow_add, hk, zero_mul]
    refine ⟨n, hn, 1 - (1 - c) ^ n, one_sub_one_sub_pow_mem hc n, ?_⟩
    rw [sub_sub_cancel, ← mul_pow, hpow]
  · intro hI a ha
    obtain ⟨n, hn, b, hb, hmul⟩ := hI a ha
    refine ⟨b, hb, mem_nilradical.mpr ⟨n, ?_⟩⟩
    have hsplit : (a * (1 - b)) ^ n = (a ^ n * (1 - b)) * (1 - b) ^ (n - 1) := by
      calc
        (a * (1 - b)) ^ n = a ^ n * (1 - b) ^ ((n - 1) + 1) := by
          rw [mul_pow, Nat.sub_add_cancel hn]
        _ = (a ^ n * (1 - b)) * (1 - b) ^ (n - 1) := by
          rw [pow_succ]; ring
    rw [hsplit, hmul, zero_mul]

/-- An ideal `I` of a commutative ring `R` is $N$-pure if and only if every `a ∈ I` admits `t ≥ 1`
with `(⊥ : Ideal R).colon {a ^ t} ⊔ I = ⊤`. -/
theorem isNPure_iff_forall_colon_pow_sup_eq_top (I : Ideal R) :
    IsNPure I ↔ ∀ a ∈ I, ∃ t ≥ 1, (⊥ : Ideal R).colon {a ^ t} ⊔ I = ⊤ := by
  rw [isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero]
  refine forall₂_congr fun a _ ↦ exists_congr fun t ↦ ?_
  exact and_congr_right fun _ ↦ colon_singleton_sup_eq_top_iff.symm

/-- For an $N$-pure ideal `I`, an element `a : R` belongs to `I.radical` if and only if there
exists `n ≥ 1` with `(⊥ : Ideal R).colon {a ^ n} ⊔ I = ⊤`. -/
theorem mem_radical_iff_exists_colon_pow_sup_eq_top_of_isNPure {I : Ideal R} (hI : IsNPure I)
    {a : R} :
    a ∈ I.radical ↔ ∃ n ≥ 1, (⊥ : Ideal R).colon {a ^ n} ⊔ I = ⊤ := by
  constructor
  · intro ha
    obtain ⟨k, hk⟩ := _root_.Ideal.mem_radical_iff.mp ha
    let m : ℕ := max k 1
    have hm : m ≥ 1 := le_max_right k 1
    have ham : a ^ m ∈ I := by
      have hk_le : k ≤ m := le_max_left k 1
      rw [← Nat.add_sub_of_le hk_le, pow_add]
      exact I.mul_mem_right _ hk
    obtain ⟨t, ht, hcol⟩ := (isNPure_iff_forall_colon_pow_sup_eq_top I).mp hI (a ^ m) ham
    refine ⟨m * t, Nat.mul_pos hm ht, ?_⟩
    rwa [pow_mul]
  · rintro ⟨n, _, hcol⟩
    obtain ⟨b, hb, hmul⟩ := colon_singleton_sup_eq_top_iff.mp hcol
    have hpow : a ^ n ∈ I := by
      have heq : a ^ n = a ^ n * (1 - b) + a ^ n * b := by ring
      rw [heq, hmul, zero_add]
      exact I.mul_mem_left (a ^ n) hb
    exact _root_.Ideal.mem_radical_iff.mpr ⟨n, hpow⟩

/-- For an $N$-pure ideal `I`, the underlying set of `I.radical` consists precisely of those
`a : R` admitting `n ≥ 1` with `(⊥ : Ideal R).colon {a ^ n} ⊔ I = ⊤`. -/
theorem radical_eq_setOf_colon_pow_sup_eq_top_of_isNPure {I : Ideal R} (hI : IsNPure I) :
    (I.radical : Set R) = {a : R | ∃ n ≥ 1, (⊥ : Ideal R).colon {a ^ n} ⊔ I = ⊤} :=
  Set.ext fun _ ↦ mem_radical_iff_exists_colon_pow_sup_eq_top_of_isNPure hI

/-- The radical of an $N$-pure ideal is $N$-pure. -/
theorem IsNPure.radical {I : Ideal R} (hI : IsNPure I) : IsNPure I.radical := by
  rw [isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero]
  intro a ha
  obtain ⟨k, hk⟩ := _root_.Ideal.mem_radical_iff.mp ha
  let m : ℕ := max k 1
  have hm : m ≥ 1 := le_max_right k 1
  have ham : a ^ m ∈ I := by
    have hk_le : k ≤ m := le_max_left k 1
    rw [← Nat.add_sub_of_le hk_le, pow_add]
    exact I.mul_mem_right _ hk
  obtain ⟨t, ht, b, hb, hmul⟩ :=
    (isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero I).mp hI (a ^ m) ham
  refine ⟨m * t, Nat.mul_pos hm ht, b, _root_.Ideal.le_radical hb, ?_⟩
  rwa [pow_mul]

/-- Every $N$-pure ideal `I` of a commutative ring `R` admits a unique pure ideal `J` with
`I.radical = J.radical`, explicitly given by `J = {a : R | (⊥ : Ideal R).colon {a} ⊔ I = ⊤}`. -/
theorem IsNPure.existsUnique_pure_radical_eq {I : Ideal R} (hI : IsNPure I) :
    ∃! J : Ideal R, J.Pure ∧ I.radical = J.radical := by
  let J : Ideal R :=
    { carrier := {a : R | (⊥ : Ideal R).colon {a} ⊔ I = ⊤}
      zero_mem' := colon_singleton_sup_eq_top_iff.mpr ⟨0, zero_mem I, by ring⟩
      add_mem' := @fun x y hx hy ↦ by
        obtain ⟨b₁, hb₁, h1⟩ := colon_singleton_sup_eq_top_iff.mp hx
        obtain ⟨b₂, hb₂, h2⟩ := colon_singleton_sup_eq_top_iff.mp hy
        refine colon_singleton_sup_eq_top_iff.mpr
          ⟨b₁ + b₂ - b₁ * b₂, sub_mem (add_mem hb₁ hb₂) (I.mul_mem_right b₂ hb₁), ?_⟩
        have heq : (x + y) * (1 - (b₁ + b₂ - b₁ * b₂)) =
            (x * (1 - b₁)) * (1 - b₂) + (y * (1 - b₂)) * (1 - b₁) := by ring
        rw [heq, h1, h2, zero_mul, zero_mul, add_zero]
      smul_mem' := fun r x hx ↦ by
        obtain ⟨b, hb, hxb⟩ := colon_singleton_sup_eq_top_iff.mp hx
        refine colon_singleton_sup_eq_top_iff.mpr ⟨b, hb, ?_⟩
        rw [smul_eq_mul, mul_assoc, hxb, mul_zero] }
  have hJ_pure : J.Pure := by
    rw [pure_iff_forall_exists_mul_one_sub_eq_zero]
    intro a ha
    obtain ⟨c, hc, hac⟩ := colon_singleton_sup_eq_top_iff.mp ha
    have ha_mul : a = a * c := by
      have heq : a - a * c = a * (1 - c) := by ring
      exact sub_eq_zero.mp (heq.trans hac)
    have ha_pow : ∀ k : ℕ, a = a * c ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ← ih, ← ha_mul]
    obtain ⟨n, _, b, hb, hcb⟩ :=
      (isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero I).mp hI c hc
    have hcnJ : c ^ n ∈ J := colon_singleton_sup_eq_top_iff.mpr ⟨b, hb, hcb⟩
    refine ⟨c ^ n, hcnJ, ?_⟩
    rw [mul_sub, mul_one, ← ha_pow n, sub_self]
  have hrad_eq : I.radical = J.radical := by
    refine le_antisymm ?_ ?_
    · rw [_root_.Ideal.IsRadical.radical_le_iff (_root_.Ideal.radical_isRadical J)]
      intro a ha
      obtain ⟨n, _, hcol⟩ :=
        (mem_radical_iff_exists_colon_pow_sup_eq_top_of_isNPure hI).mp (_root_.Ideal.le_radical ha)
      exact _root_.Ideal.mem_radical_iff.mpr ⟨n, hcol⟩
    · refine _root_.Ideal.radical_mono fun a ha ↦ ?_
      obtain ⟨b, hb, hab⟩ := colon_singleton_sup_eq_top_iff.mp ha
      have heq : a = a * (1 - b) + a * b := by ring
      rw [heq, hab, zero_add]
      exact I.mul_mem_left a hb
  refine ⟨J, ⟨hJ_pure, hrad_eq⟩, fun K ⟨hK_pure, hIK⟩ ↦ ?_⟩
  have hJK : J.radical = K.radical := hrad_eq.symm.trans hIK
  have hzero : PrimeSpectrum.zeroLocus (J : Set R) = PrimeSpectrum.zeroLocus (K : Set R) := by
    rw [← PrimeSpectrum.zeroLocus_radical J, ← PrimeSpectrum.zeroLocus_radical K, hJK]
  exact (@_root_.Ideal.zeroLocus_inj_of_pure R _ J K hJ_pure hK_pure).mp hzero |>.symm

private lemma isNPure_of_radical_isNPure {I : Ideal R} (h : IsNPure I.radical) : IsNPure I := by
  rw [isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero] at h ⊢
  intro a ha
  obtain ⟨n, hn, c, hc, hmul⟩ := h a (_root_.Ideal.le_radical ha)
  obtain ⟨k, hck⟩ := _root_.Ideal.mem_radical_iff.mp hc
  let t : ℕ := max k 1
  have hct : c ^ t ∈ I := by
    have hk_le : k ≤ t := le_max_left k 1
    rw [← Nat.add_sub_of_le hk_le, pow_add]
    exact I.mul_mem_right _ hck
  refine ⟨n, hn, c ^ t, hct, ?_⟩
  obtain ⟨q, hq⟩ := one_sub_dvd_one_sub_pow c t
  rw [hq, ← mul_assoc, hmul, zero_mul]

/-- Fivefold characterization of $N$-pure ideals in a commutative ring. -/
theorem isNPure_tfae (I : Ideal R) :
    List.TFAE
      [ IsNPure I,
        ∀ a ∈ I, ∃ n ≥ 1, ∃ b ∈ I, a ^ n * (1 - b) = 0,
        ∀ a ∈ I, ∃ t ≥ 1, (⊥ : Ideal R).colon {a ^ t} ⊔ I = ⊤,
        IsNPure I.radical,
        ∃! J : Ideal R, J.Pure ∧ I.radical = J.radical ] := by
  tfae_have 1 ↔ 2 := isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero I
  tfae_have 1 ↔ 3 := isNPure_iff_forall_colon_pow_sup_eq_top I
  tfae_have 1 → 4 := IsNPure.radical
  tfae_have 4 → 1 := isNPure_of_radical_isNPure
  tfae_have 1 → 5 := IsNPure.existsUnique_pure_radical_eq
  tfae_have 5 → 4 := by
    rintro ⟨J, ⟨hJ, hIJ⟩, _⟩
    rw [hIJ]
    exact (Pure.isNPure hJ).radical
  tfae_finish

/-- An ideal `I` of a commutative ring `R` is $N$-pure if and only if its radical `I.radical` is
$N$-pure. -/
theorem isNPure_iff_radical_isNPure (I : Ideal R) : IsNPure I ↔ IsNPure I.radical :=
  (isNPure_tfae I).out 1 4

/-- An ideal `I` of a commutative ring `R` is $N$-pure if and only if there exists a unique pure
ideal `J` with `I.radical = J.radical`. -/
theorem isNPure_iff_existsUnique_pure_radical_eq (I : Ideal R) :
    IsNPure I ↔ ∃! J : Ideal R, J.Pure ∧ I.radical = J.radical :=
  (isNPure_tfae I).out 1 5

/-- In an integral domain `R`, the only $N$-pure ideals are `⊥` and `⊤`. -/
theorem IsNPure.isDomain_iff [IsDomain R] (I : Ideal R) : IsNPure I ↔ I = ⊥ ∨ I = ⊤ := by
  constructor
  · intro hI
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · obtain ⟨a, ha, ha0⟩ := I.ne_bot_iff.mp hbot
      obtain ⟨n, _, b, hb, hmul⟩ :=
        (isNPure_iff_forall_exists_pow_mul_one_sub_eq_zero I).mp hI a ha
      have hsub : 1 - b = 0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n ha0)
      exact Or.inr ((_root_.Ideal.eq_top_iff_one I).mpr (sub_eq_zero.mp hsub ▸ hb))
  · rintro (rfl | rfl)
    · exact isNPure_bot
    · exact isNPure_top

/-- The product of two $N$-pure ideals in a commutative ring is $N$-pure. -/
theorem IsNPure.mul {I J : Ideal R} (hI : IsNPure I) (hJ : IsNPure J) : IsNPure (I * J) := by
  rw [isNPure_iff] at hI hJ ⊢
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    obtain ⟨e₁, he₁, hae₁⟩ := hI a ha
    obtain ⟨e₂, he₂, hbe₂⟩ := hJ b hb
    refine ⟨e₁ * e₂, _root_.Ideal.mul_mem_mul he₁ he₂, ?_⟩
    have h1 : (a * b) * (1 - e₁ * e₂) =
        (a * (1 - e₁)) * b + (a * e₁) * (b * (1 - e₂)) := by ring
    rw [h1]
    exact add_mem ((nilradical R).mul_mem_right b hae₁) ((nilradical R).mul_mem_left (a * e₁) hbe₂)
  · rintro y z ⟨e₁, he₁, hy⟩ ⟨e₂, he₂, hz⟩
    refine ⟨e₁ + e₂ - e₁ * e₂, sub_mem (add_mem he₁ he₂) ((I * J).mul_mem_right e₂ he₁), ?_⟩
    have h1 : (y + z) * (1 - (e₁ + e₂ - e₁ * e₂)) =
        (y * (1 - e₁)) * (1 - e₂) + (z * (1 - e₂)) * (1 - e₁) := by ring
    rw [h1]
    exact add_mem ((nilradical R).mul_mem_right (1 - e₂) hy)
      ((nilradical R).mul_mem_right (1 - e₁) hz)

/-- Every natural-number power of an $N$-pure ideal in a commutative ring is $N$-pure. -/
theorem IsNPure.pow {I : Ideal R} (hI : IsNPure I) (n : ℕ) : IsNPure (I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, _root_.Ideal.one_eq_top]
    exact isNPure_top
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hI

end IsNPure

end Ideal

/-! ### Elementwise endomorphism commutation -/

section EndomorphismCommutativity

namespace Module.End

/-- If `x` and `e` in an ideal `J` of a commutative semiring `R` satisfy `(e : R) • x = x`, then
every pair of `R`-endomorphisms `f, g : Module.End R ↥J` commutes at `x`: `f (g x) = g (f x)`. -/
theorem commute_apply_of_smul_eq {R : Type*} [CommSemiring R] {J : Ideal R} (x e : ↥J)
    (he : (e : R) • x = x) (f g : _root_.Module.End R ↥J) : f (g x) = g (f x) := by
  have swap_smul (u v : ↥J) : (u : R) • v = (v : R) • u :=
    Subtype.ext (mul_comm (u : R) (v : R))
  calc
    f (g x) = f (g ((e : R) • x)) := by rw [he]
    _ = f ((e : R) • g x) := by rw [g.map_smul]
    _ = f (((g x : ↥J) : R) • e) := by rw [swap_smul e (g x)]
    _ = ((g x : ↥J) : R) • f e := f.map_smul _ _
    _ = ((f e : ↥J) : R) • g x := swap_smul (g x) (f e)
    _ = g (((f e : ↥J) : R) • x) := (g.map_smul _ _).symm
    _ = g ((x : R) • f e) := by rw [swap_smul (f e) x]
    _ = g (f ((x : R) • e)) := by rw [f.map_smul]
    _ = g (f ((e : R) • x)) := by rw [swap_smul x e]
    _ = g (f x) := by rw [he]

end Module.End

end EndomorphismCommutativity

end PaperLib

