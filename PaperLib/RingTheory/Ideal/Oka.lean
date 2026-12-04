module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Oka

import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Oka and Ako Ideal Families and Ohm–Pendleton's Theorem for Radical Finiteness

This module develops the theory of Oka and Ako ideal predicates on commutative semirings in the
sense of Oka, Cohen, and Lam–Reyes, together with closure laws, radical-intersection formulas,
the Boolean-ring implication `IsAko → IsOka`, concrete Krull submonoid-intersection and
radical-containment families, Ohm–Pendleton's prime-testability theorem for radically finitely
generated ideals, and explicit `[Nontrivial]` witnesses on `ℤ` and `Fin 3 → ZMod 2` separating
`Ideal.IsOka` from `Ideal.IsAko`.

## Main declarations

* `Ideal.isOka_def`, `Ideal.isOka_iff`, `Ideal.isOka_congr`: definitional, `@[simp, grind =]`, and
  pointwise-congruence characterizations of `Ideal.IsOka`.
* `Ideal.IsAko`, `Ideal.IsAko.top`, `Ideal.IsAko.ako`, `Ideal.isAko_def`, `Ideal.isAko_iff`,
  `Ideal.isAko_congr`: Lam–Reyes Ako predicates (`P ⊤` and
  `a * b ∈ I → P (I ⊔ span {a}) → P (I ⊔ span {b}) → P I`).
* `Ideal.IsAko.isPrime_of_maximal_not`, `Ideal.IsAko.forall_of_forall_prime`,
  `Ideal.IsAko.forall_of_forall_prime'`: prime-ideal property of ideals maximal for failing an Ako
  predicate and Zorn prime-testability principles.
* `Ideal.IsOka.isAko_of_mono`, `Ideal.radical_sup_span_singleton_inf_radical_colon`,
  `Ideal.radical_sup_span_singleton_inf_radical_sup_span_singleton`,
  `Ideal.isOka_of_radical_invariant_of_inf`, `Ideal.isAko_of_radical_invariant_of_inf`,
  `Ideal.colon_span_singleton_eq_sup_span_singleton_one_sub`,
  `Ideal.IsAko.isOka_of_booleanRing`: upward-closed Oka-to-Ako implication, radical intersection
  identities, sufficient conditions via radical invariance and binary-infimum closure, and the
  Boolean-ring colon decomposition implying `IsAko → IsOka`.
* `Ideal.isOka_const_true`, `Ideal.isAko_const_true`, `Ideal.IsOka.and`, `Ideal.IsAko.and`,
  `Ideal.isOka_iInf`, `Ideal.isAko_iInf`, `Ideal.isOka_sInf`, `Ideal.isAko_sInf`,
  `Ideal.IsOka.comap_surjective`, `Ideal.IsAko.comap_surjective`,
  `Ideal.isOka_comap_ringEquiv_iff`, `Ideal.isAko_comap_ringEquiv_iff`: closure of Oka and Ako
  predicates under conjunction, indexed and setwise infima, surjective ring homomorphisms, and ring
  equivalences.
* `Ideal.isOka_not_disjoint`, `Ideal.isAko_not_disjoint`, `Ideal.isPrime_of_maximal_disjoint`,
  `Ideal.isOka_le_radical`, `Ideal.isAko_le_radical`, `Ideal.isOka_eq_top`, `Ideal.isAko_eq_top`:
  Krull submonoid-intersection and radical-containment Oka/Ako families and Krull's maximal-disjoint
  prime theorem.
* `Ideal.IsRadicalFG`, `Ideal.isRadicalFG_def`, `Ideal.isRadicalFG_iff`,
  `Ideal.IsRadicalFG.of_fg`, `Ideal.isRadicalFG_top`, `Ideal.isRadicalFG_bot`,
  `Ideal.isRadicalFG_radical_iff`, `Ideal.IsRadicalFG.congr_radical`, `Ideal.IsRadicalFG.sup`,
  `Ideal.IsRadicalFG.inf`, `Ideal.IsRadicalFG.mul`, `Ideal.isOka_isRadicalFG`,
  `Ideal.isAko_isRadicalFG`, `Ideal.forall_isRadicalFG_of_forall_isPrime`,
  `Ideal.forall_isRadicalFG_iff_forall_isPrime`,
  `Ideal.forall_isRadicalFG_of_forall_isPrime_ne_bot`: radically finitely generated ideals, their
  lattice and multiplicative closure, Oka/Ako properties, and Ohm–Pendleton's theorem.
* `Ideal.exists_isOka_int`, `Ideal.exists_isAko_int`, `Ideal.not_isOka_eq_bot_int`,
  `Ideal.not_isAko_eq_bot_int`, `Ideal.not_isOka_ne_span_six_int`,
  `Ideal.not_isAko_ne_span_six_int`, `Ideal.exists_not_isOka_int`, `Ideal.exists_not_isAko_int`,
  `Ideal.exists_isRadicalFG_int`, `Ideal.exists_not_isRadicalFG_nat_zmod2`, `Ideal.okaNotAkoPred`,
  `Ideal.okaNotAkoPred_def`, `Ideal.okaNotAkoPred_iff`, `Ideal.isOka_okaNotAkoPred`,
  `Ideal.not_isAko_okaNotAkoPred`, `Ideal.exists_isOka_and_not_isAko_fin3_zmod2`: concrete
  `[Nontrivial]` positive and negative witnesses on `ℤ` and `ℕ → ZMod 2`, together with the
  explicit radical-invariant predicate on the `[Nontrivial]` Boolean ring `Fin 3 → ZMod 2`
  separating `Ideal.IsOka` from `Ideal.IsAko`.
-/

@[expose] public section

open scoped Pointwise

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-! ### Characterizations of `Ideal.IsOka` and `Ideal.IsAko` -/

/-- Definitional unfolding of `Ideal.IsOka`. -/
theorem isOka_def (P : Ideal R → Prop) :
    IsOka P ↔ P ⊤ ∧ ∀ ⦃I : Ideal R⦄ ⦃a : R⦄, P (I ⊔ span {a}) → P (I.colon (span {a})) → P I :=
  ⟨fun ⟨htop, hoka⟩ ↦ ⟨htop, fun _ _ ↦ hoka⟩, fun ⟨htop, hoka⟩ ↦ ⟨htop, fun ha hc ↦ hoka ha hc⟩⟩

/-- Simplification characterization of `Ideal.IsOka`: `P` is Oka iff `P ⊤` holds and `P` descends
from `I ⊔ span {a}` and `I.colon (span {a})` to `I`. -/
@[simp, grind =]
theorem isOka_iff {P : Ideal R → Prop} :
    IsOka P ↔ P ⊤ ∧ ∀ ⦃I : Ideal R⦄ ⦃a : R⦄, P (I ⊔ span {a}) → P (I.colon (span {a})) → P I :=
  isOka_def P

/-- A predicate `P : Ideal R → Prop` on the ideals of a commutative semiring `R` is *Ako* (in the
sense of Lam and Reyes) if `P ⊤` holds and whenever `a * b ∈ I`, `P (I ⊔ span {a})`, and
`P (I ⊔ span {b})`, one has `P I`. -/
def IsAko (P : Ideal R → Prop) : Prop :=
  P ⊤ ∧ ∀ ⦃I : Ideal R⦄ ⦃a b : R⦄, a * b ∈ I → P (I ⊔ span {a}) → P (I ⊔ span {b}) → P I

/-- The unit ideal `⊤` satisfies any Ako predicate `P`. -/
theorem IsAko.top {P : Ideal R → Prop} (hP : IsAko P) : P ⊤ :=
  hP.1

/-- The Ako closure rule: if `a * b ∈ I`, `P (I ⊔ span {a})`, and `P (I ⊔ span {b})`, then `P I`. -/
theorem IsAko.ako {P : Ideal R → Prop} (hP : IsAko P) {I : Ideal R} {a b : R}
    (hab : a * b ∈ I) (ha : P (I ⊔ span {a})) (hb : P (I ⊔ span {b})) : P I :=
  hP.2 hab ha hb

/-- Definitional unfolding of `Ideal.IsAko`. -/
theorem isAko_def (P : Ideal R → Prop) :
    IsAko P ↔
      P ⊤ ∧ ∀ ⦃I : Ideal R⦄ ⦃a b : R⦄, a * b ∈ I → P (I ⊔ span {a}) → P (I ⊔ span {b}) → P I :=
  Iff.rfl

/-- Simplification characterization of `Ideal.IsAko`: `P` is Ako iff `P ⊤` holds and `P` descends
from `I ⊔ span {a}` and `I ⊔ span {b}` to `I` whenever `a * b ∈ I`. -/
@[simp, grind =]
theorem isAko_iff {P : Ideal R → Prop} :
    IsAko P ↔
      P ⊤ ∧ ∀ ⦃I : Ideal R⦄ ⦃a b : R⦄, a * b ∈ I → P (I ⊔ span {a}) → P (I ⊔ span {b}) → P I :=
  Iff.rfl

/-- Transport `Ideal.IsOka` across pointwise equivalence of ideal predicates. -/
theorem isOka_congr {P Q : Ideal R → Prop} (h : ∀ I, P I ↔ Q I) : IsOka P ↔ IsOka Q := by
  simp only [isOka_iff, h]

/-- Transport `Ideal.IsAko` across pointwise equivalence of ideal predicates. -/
theorem isAko_congr {P Q : Ideal R → Prop} (h : ∀ I, P I ↔ Q I) : IsAko P ↔ IsAko Q := by
  simp only [isAko_iff, h]

/-! ### Maximal Counterexamples, Prime Ideals, and Zorn Prime-Testability -/

namespace IsAko

variable {P : Ideal R → Prop} (hP : IsAko P)
include hP

/-- **Lam–Reyes theorem**: if an ideal `I` is maximal with respect to not satisfying an Ako
predicate `P`, then `I` is a prime ideal. -/
theorem isPrime_of_maximal_not {I : Ideal R} (hI : Maximal (¬ P ·) I) : I.IsPrime where
  ne_top' htop := hI.prop (htop ▸ hP.top)
  mem_or_mem' := by
    by_contra! ⟨a, b, hab, ha, hb⟩
    have haP : P (I ⊔ span {a}) :=
      of_not_not <| hI.not_prop_of_gt (Submodule.lt_sup_iff_notMem.2 ha)
    have hbP : P (I ⊔ span {b}) :=
      of_not_not <| hI.not_prop_of_gt (Submodule.lt_sup_iff_notMem.2 hb)
    exact hI.prop (hP.ako hab haP hbP)

/-- If every ideal failing an Ako predicate `P` is witnessed by a maximal counterexample and every
prime ideal satisfies `P`, then every ideal of `R` satisfies `P`. -/
theorem forall_of_forall_prime (hmax : ∀ I, ¬ P I → ∃ M, Maximal (¬ P ·) M)
    (hprime : ∀ I, I.IsPrime → P I) (I : Ideal R) : P I := by
  by_contra hI
  obtain ⟨M, hM⟩ := hmax I hI
  exact hM.prop <| hprime M (hP.isPrime_of_maximal_not hM)

/-- Zorn-lemma prime-testability principle for an Ako predicate `P`: if every nonempty chain of
ideals failing `P` whose supremum satisfies `P` contains an ideal satisfying `P` (so the family of
counterexamples is inductively ordered), and every prime ideal satisfies `P`, then every ideal of
`R` satisfies `P`. -/
theorem forall_of_forall_prime'
    (hchain : ∀ C ⊆ {I | ¬ P I}, IsChain (· ≤ ·) C → ∀ _ ∈ C, P (sSup C) → ∃ I ∈ C, P I)
    (hprime : ∀ I, I.IsPrime → P I) : ∀ I, P I := by
  refine hP.forall_of_forall_prime (fun I hI ↦ ?_) hprime
  obtain ⟨M, _, hM⟩ : ∃ M, I ≤ M ∧ Maximal (¬ P ·) M := by
    refine zorn_le_nonempty₀ {J | ¬ P J} (fun C hC₁ hC₂ J hJ ↦ ⟨sSup C, ?_, fun _ ↦ le_sSup⟩) I hI
    intro hsSup
    obtain ⟨K, hK₁, hK₂⟩ := hchain C hC₁ hC₂ J hJ hsSup
    exact hC₁ hK₁ hK₂
  exact ⟨M, hM⟩

end IsAko

/-! ### Hierarchy, Radical-Intersection Formulas, and Radical-Invariant Families -/

/-- Every upward-closed (monotone) Oka predicate on ideals is an Ako predicate. -/
theorem IsOka.isAko_of_mono {P : Ideal R → Prop} (hP : IsOka P)
    (hmono : ∀ ⦃I J : Ideal R⦄, I ≤ J → P I → P J) : IsAko P :=
  ⟨hP.top, fun {I a b} hab ha hb ↦ by
    refine hP.oka ha (hmono ?_ hb)
    rw [sup_le_iff, span_singleton_le_iff_mem, mem_colon_span_singleton]
    exact ⟨le_colon, mul_comm a b ▸ hab⟩⟩

/-- For any ideal `I` and element `a` in a commutative semiring `R`, the intersection of the
radicals of `I ⊔ span {a}` and `I.colon (span {a})` equals `I.radical`. -/
theorem radical_sup_span_singleton_inf_radical_colon (I : Ideal R) (a : R) :
    (I ⊔ span {a}).radical ⊓ (I.colon (span {a})).radical = I.radical := by
  rw [← radical_inf]
  refine le_antisymm ?_ (radical_mono (le_inf le_sup_left le_colon))
  rw [radical_le_radical_iff]
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx₁
  obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hv
  refine ⟨2, ?_⟩
  have hmul : (u + r * a) ^ 2 = u * (u + r * a) + r * ((u + r * a) * a) := by ring
  rw [hmul]
  exact I.add_mem (I.mul_mem_right _ hu) (I.mul_mem_left _ (mem_colon_span_singleton.mp hx₂))

/-- If `a * b ∈ I`, then the intersection of the radicals of `I ⊔ span {a}` and `I ⊔ span {b}`
equals `I.radical`. -/
theorem radical_sup_span_singleton_inf_radical_sup_span_singleton {I : Ideal R} {a b : R}
    (hab : a * b ∈ I) :
    (I ⊔ span {a}).radical ⊓ (I ⊔ span {b}).radical = I.radical := by
  rw [← radical_mul]
  refine le_antisymm ?_
    ((le_inf (radical_mono le_sup_left) (radical_mono le_sup_left)).trans_eq
      (radical_mul _ _).symm)
  rw [radical_le_radical_iff]
  calc (I ⊔ span {a}) * (I ⊔ span {b})
      = I * I ⊔ I * span {b} ⊔ (span {a} * I ⊔ span {a} * span {b}) := by
        rw [sup_mul, mul_sup, mul_sup]
    _ ≤ I := by
        refine sup_le (sup_le mul_le_left mul_le_left) (sup_le mul_le_right ?_)
        rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem]
        exact hab
    _ ≤ I.radical := le_radical

/-- Any radical-invariant ideal predicate satisfying `P ⊤` and closed under binary intersections
`I ⊓ J` is an Oka predicate. -/
theorem isOka_of_radical_invariant_of_inf {P : Ideal R → Prop} (htop : P ⊤)
    (hrad : ∀ ⦃I J : Ideal R⦄, I.radical = J.radical → (P I ↔ P J))
    (hinf : ∀ ⦃I J : Ideal R⦄, P I → P J → P (I ⊓ J)) : IsOka P where
  top := htop
  oka {I a} ha hc := by
    have hrad_eq : ((I ⊔ span {a}) ⊓ I.colon (span {a})).radical = I.radical := by
      rw [radical_inf, radical_sup_span_singleton_inf_radical_colon]
    exact (hrad hrad_eq).mp (hinf ha hc)

/-- Any radical-invariant ideal predicate satisfying `P ⊤` and closed under binary intersections
`I ⊓ J` is an Ako predicate. -/
theorem isAko_of_radical_invariant_of_inf {P : Ideal R → Prop} (htop : P ⊤)
    (hrad : ∀ ⦃I J : Ideal R⦄, I.radical = J.radical → (P I ↔ P J))
    (hinf : ∀ ⦃I J : Ideal R⦄, P I → P J → P (I ⊓ J)) : IsAko P :=
  ⟨htop, fun {I a b} hab ha hb ↦ by
    have hrad_eq : ((I ⊔ span {a}) ⊓ (I ⊔ span {b})).radical = I.radical := by
      rw [radical_inf, radical_sup_span_singleton_inf_radical_sup_span_singleton hab]
    exact (hrad hrad_eq).mp (hinf ha hb)⟩

/-! ### Closure Properties of Oka and Ako Predicates -/

/-- The identically true predicate on ideals is Oka. -/
theorem isOka_const_true : IsOka (fun _ : Ideal R ↦ True) :=
  ⟨trivial, fun _ _ ↦ trivial⟩

/-- The identically true predicate on ideals is Ako. -/
theorem isAko_const_true : IsAko (fun _ : Ideal R ↦ True) :=
  ⟨trivial, fun _ _ _ _ _ _ ↦ trivial⟩

/-- Pointwise conjunction of two Oka predicates is Oka. -/
theorem IsOka.and {P Q : Ideal R → Prop} (hP : IsOka P) (hQ : IsOka Q) :
    IsOka (fun I ↦ P I ∧ Q I) where
  top := ⟨hP.top, hQ.top⟩
  oka ha hc := ⟨hP.oka ha.1 hc.1, hQ.oka ha.2 hc.2⟩

/-- Pointwise conjunction of two Ako predicates is Ako. -/
theorem IsAko.and {P Q : Ideal R → Prop} (hP : IsAko P) (hQ : IsAko Q) :
    IsAko (fun I ↦ P I ∧ Q I) :=
  ⟨⟨hP.top, hQ.top⟩, fun _ _ _ hab ha hb ↦ ⟨hP.ako hab ha.1 hb.1, hQ.ako hab ha.2 hb.2⟩⟩

/-- Pointwise indexed infimum (`⨅ i, P i`) of Oka predicates is Oka. -/
theorem isOka_iInf {ι : Sort*} {P : ι → Ideal R → Prop} (hP : ∀ i, IsOka (P i)) :
    IsOka (⨅ i, P i) where
  top := by
    rw [iInf_apply, iInf_Prop_eq]
    exact fun i ↦ (hP i).top
  oka ha hc := by
    rw [iInf_apply, iInf_Prop_eq] at ha hc ⊢
    exact fun i ↦ (hP i).oka (ha i) (hc i)

/-- Pointwise indexed infimum (`⨅ i, P i`) of Ako predicates is Ako. -/
theorem isAko_iInf {ι : Sort*} {P : ι → Ideal R → Prop} (hP : ∀ i, IsAko (P i)) :
    IsAko (⨅ i, P i) :=
  ⟨by
    rw [iInf_apply, iInf_Prop_eq]
    exact fun i ↦ (hP i).top,
   fun _ _ _ hab ha hb ↦ by
    rw [iInf_apply, iInf_Prop_eq] at ha hb ⊢
    exact fun i ↦ (hP i).ako hab (ha i) (hb i)⟩

/-- Pointwise infimum (`sInf S`) of any set of Oka predicates is Oka. -/
theorem isOka_sInf {S : Set (Ideal R → Prop)} (hS : ∀ P ∈ S, IsOka P) :
    IsOka (sInf S) := by
  rw [sInf_eq_iInf]
  exact isOka_iInf fun P ↦ isOka_iInf fun hP ↦ hS P hP

/-- Pointwise infimum (`sInf S`) of any set of Ako predicates is Ako. -/
theorem isAko_sInf {S : Set (Ideal R → Prop)} (hS : ∀ P ∈ S, IsAko P) :
    IsAko (sInf S) := by
  rw [sInf_eq_iInf]
  exact isAko_iInf fun P ↦ isAko_iInf fun hP ↦ hS P hP

/-! ### Krull Submonoid-Intersection and Radical-Containment Families -/

/-- **Krull submonoid-intersection Oka family**: for any multiplicative submonoid `S` of a
commutative semiring `R`, the predicate `fun I : Ideal R ↦ ¬ Disjoint (I : Set R) (S : Set R)`
(that `I` meets `S`) is Oka. -/
theorem isOka_not_disjoint (S : Submonoid R) :
    IsOka (fun I : Ideal R ↦ ¬ Disjoint (I : Set R) (S : Set R)) := by
  refine isOka_of_radical_invariant_of_inf ?_ ?_ ?_
  · rw [Set.not_disjoint_iff]
    exact ⟨1, Submodule.mem_top, S.one_mem⟩
  · intro I J hrad
    have hkey : ∀ K : Ideal R, ¬ Disjoint (K : Set R) (S : Set R) ↔
        ¬ Disjoint (K.radical : Set R) (S : Set R) := by
      intro K
      simp only [Set.not_disjoint_iff, SetLike.mem_coe, mem_radical_iff]
      refine ⟨fun ⟨s, hsK, hsS⟩ ↦ ⟨s, ⟨1, (pow_one s).symm ▸ hsK⟩, hsS⟩,
        fun ⟨s, ⟨n, hsn⟩, hsS⟩ ↦ ⟨s ^ n, hsn, S.pow_mem hsS n⟩⟩
    rw [hkey I, hkey J, hrad]
  · intro I J hI hJ
    rw [Set.not_disjoint_iff] at hI hJ ⊢
    obtain ⟨s₁, hs₁I, hs₁S⟩ := hI
    obtain ⟨s₂, hs₂J, hs₂S⟩ := hJ
    exact ⟨s₁ * s₂, ⟨I.mul_mem_right s₂ hs₁I, J.mul_mem_left s₁ hs₂J⟩, S.mul_mem hs₁S hs₂S⟩

/-- For any multiplicative submonoid `S` of a commutative semiring `R`, the predicate
`fun I : Ideal R ↦ ¬ Disjoint (I : Set R) (S : Set R)` is Ako. -/
theorem isAko_not_disjoint (S : Submonoid R) :
    IsAko (fun I : Ideal R ↦ ¬ Disjoint (I : Set R) (S : Set R)) :=
  (isOka_not_disjoint S).isAko_of_mono fun _ _ hIJ hI hdisj ↦
    hI (Set.disjoint_of_subset_left hIJ hdisj)

/-- **Krull's theorem via Oka predicates**: any ideal `I` maximal among ideals disjoint from a
multiplicative submonoid `S` is prime. -/
theorem isPrime_of_maximal_disjoint {S : Submonoid R} {I : Ideal R}
    (hI : Maximal (fun J : Ideal R ↦ Disjoint (J : Set R) (S : Set R)) I) : I.IsPrime :=
  (isOka_not_disjoint S).isPrime_of_maximal_not
    ⟨not_not.mpr hI.prop, fun _ hJ hIJ ↦ hI.2 (not_not.mp hJ) hIJ⟩

/-- For any fixed ideal `K` of `R`, the radical-containment predicate
`fun I : Ideal R ↦ K ≤ I.radical` is Oka. -/
theorem isOka_le_radical (K : Ideal R) : IsOka (fun I : Ideal R ↦ K ≤ I.radical) :=
  isOka_of_radical_invariant_of_inf (by simp [radical_top])
    (fun _ _ hrad ↦ by rw [hrad])
    (fun _ _ hI hJ ↦ by rw [radical_inf]; exact le_inf hI hJ)

/-- For any fixed ideal `K` of `R`, the radical-containment predicate
`fun I : Ideal R ↦ K ≤ I.radical` is Ako. -/
theorem isAko_le_radical (K : Ideal R) : IsAko (fun I : Ideal R ↦ K ≤ I.radical) :=
  isAko_of_radical_invariant_of_inf (by simp [radical_top])
    (fun _ _ hrad ↦ by rw [hrad])
    (fun _ _ hI hJ ↦ by rw [radical_inf]; exact le_inf hI hJ)

/-- Being equal to the unit ideal `⊤` is an Oka predicate on ideals of `R`. -/
theorem isOka_eq_top : IsOka (fun I : Ideal R ↦ I = ⊤) := by
  refine (isOka_congr (P := fun I : Ideal R ↦ (⊤ : Ideal R) ≤ I.radical) ?_).mp
    (isOka_le_radical ⊤)
  intro I
  rw [top_le_iff, radical_eq_top]

/-- Being equal to the unit ideal `⊤` is an Ako predicate on ideals of `R`. -/
theorem isAko_eq_top : IsAko (fun I : Ideal R ↦ I = ⊤) :=
  isOka_eq_top.isAko_of_mono fun _ _ hIJ hI ↦ top_unique (hI ▸ hIJ)

/-! ### Radically Finitely Generated Ideals and Ohm–Pendleton's Theorem -/

/-- An ideal `I` of a commutative semiring `R` is *radically finitely generated* (or *has
finitely generated radical up to radical*) if `I.radical = (span (s : Set R)).radical` for some
finite subset `s : Finset R`. Unlike requiring `I.radical.FG`, this condition holds for every
finitely generated ideal (including `⊥`) even in non-reduced rings with infinitely generated
nilradical. -/
def IsRadicalFG (I : Ideal R) : Prop :=
  ∃ s : Finset R, I.radical = (span (s : Set R)).radical

/-- Definitional unfolding of `Ideal.IsRadicalFG`. -/
theorem isRadicalFG_def (I : Ideal R) :
    I.IsRadicalFG ↔ ∃ s : Finset R, I.radical = (span (s : Set R)).radical :=
  Iff.rfl

/-- Simplification characterization of `Ideal.IsRadicalFG`: `I` is radically finitely generated
iff `I.radical = (span s).radical` for some finite subset `s : Finset R`. -/
@[simp, grind =]
theorem isRadicalFG_iff {I : Ideal R} :
    I.IsRadicalFG ↔ ∃ s : Finset R, I.radical = (span (s : Set R)).radical :=
  Iff.rfl

/-- Every finitely generated ideal is radically finitely generated. -/
theorem IsRadicalFG.of_fg {I : Ideal R} (hI : I.FG) : I.IsRadicalFG := by
  obtain ⟨s, rfl⟩ := hI
  exact ⟨s, rfl⟩

/-- The unit ideal `⊤` is radically finitely generated. -/
theorem isRadicalFG_top : (⊤ : Ideal R).IsRadicalFG :=
  IsRadicalFG.of_fg ⟨{1}, by simp⟩

/-- The zero ideal `⊥` is radically finitely generated in every commutative semiring. -/
theorem isRadicalFG_bot : (⊥ : Ideal R).IsRadicalFG :=
  IsRadicalFG.of_fg Submodule.fg_bot

/-- An ideal `I` is radically finitely generated if and only if `I.radical` is radically finitely
generated. -/
theorem isRadicalFG_radical_iff {I : Ideal R} :
    I.radical.IsRadicalFG ↔ I.IsRadicalFG := by
  simp [isRadicalFG_iff]

/-- `Ideal.IsRadicalFG` depends only on the radical of the ideal. -/
theorem IsRadicalFG.congr_radical {I J : Ideal R} (h : I.radical = J.radical) :
    I.IsRadicalFG ↔ J.IsRadicalFG := by
  simp [isRadicalFG_iff, h]

/-- The sum `I ⊔ J` of two radically finitely generated ideals is radically finitely generated. -/
theorem IsRadicalFG.sup {I J : Ideal R} (hI : I.IsRadicalFG) (hJ : J.IsRadicalFG) :
    (I ⊔ J).IsRadicalFG := by
  classical
  obtain ⟨s, hs⟩ := hI
  obtain ⟨t, ht⟩ := hJ
  refine ⟨s ∪ t, ?_⟩
  rw [Finset.coe_union, span_union, radical_sup, hs, ht, ← radical_sup]

/-- The intersection `I ⊓ J` of two radically finitely generated ideals is radically finitely
generated, witnessed by the pairwise product finset `s * t`. -/
theorem IsRadicalFG.inf {I J : Ideal R} (hI : I.IsRadicalFG) (hJ : J.IsRadicalFG) :
    (I ⊓ J).IsRadicalFG := by
  classical
  obtain ⟨s, hs⟩ := hI
  obtain ⟨t, ht⟩ := hJ
  refine ⟨s * t, ?_⟩
  rw [Finset.coe_mul, ← span_mul_span, radical_mul, radical_inf, hs, ht]

/-- The product `I * J` of two radically finitely generated ideals is radically finitely
generated. -/
theorem IsRadicalFG.mul {I J : Ideal R} (hI : I.IsRadicalFG) (hJ : J.IsRadicalFG) :
    (I * J).IsRadicalFG := by
  rw [IsRadicalFG.congr_radical ((radical_mul I J).trans (radical_inf I J).symm)]
  exact hI.inf hJ

/-- `Ideal.IsRadicalFG` is an Oka predicate on `Ideal R`. -/
theorem isOka_isRadicalFG : IsOka (IsRadicalFG (R := R)) :=
  isOka_of_radical_invariant_of_inf isRadicalFG_top
    (fun _ _ ↦ IsRadicalFG.congr_radical)
    (fun _ _ ↦ IsRadicalFG.inf)

/-- `Ideal.IsRadicalFG` is an Ako predicate on `Ideal R`. -/
theorem isAko_isRadicalFG : IsAko (IsRadicalFG (R := R)) :=
  isAko_of_radical_invariant_of_inf isRadicalFG_top
    (fun _ _ ↦ IsRadicalFG.congr_radical)
    (fun _ _ ↦ IsRadicalFG.inf)

/-- **Ohm–Pendleton theorem**: if every prime ideal of a commutative semiring `R` is radically
finitely generated, then every ideal of `R` is radically finitely generated. -/
theorem forall_isRadicalFG_of_forall_isPrime
    (hprime : ∀ P : Ideal R, P.IsPrime → P.IsRadicalFG) (I : Ideal R) :
    I.IsRadicalFG := by
  refine isOka_isRadicalFG.forall_of_forall_prime' (fun C _ hC₂ J hJ hsSup ↦ ?_) hprime I
  obtain ⟨s, hs⟩ := hsSup
  have hdir : DirectedOn (fun K₁ K₂ : Ideal R ↦ (K₁.radical : Set R) ⊆ K₂.radical) C := by
    intro K₁ hK₁ K₂ hK₂
    obtain ⟨K₃, hK₃, h₁₃, h₂₃⟩ := hC₂.directedOn K₁ hK₁ K₂ hK₂
    exact ⟨K₃, hK₃, radical_mono h₁₃, radical_mono h₂₃⟩
  obtain ⟨K, hKC, hsK⟩ : ∃ K ∈ C, (s : Set R) ⊆ K.radical := by
    refine hdir.exists_mem_subset_of_finset_subset_biUnion ⟨J, hJ⟩ (fun x hx ↦ ?_)
    have hmem : x ∈ (sSup C).radical := hs ▸ le_radical (subset_span hx)
    obtain ⟨n, hn⟩ := mem_radical_iff.mp hmem
    obtain ⟨K, hKC, hxn⟩ := (Submodule.mem_sSup_of_directed ⟨J, hJ⟩ hC₂.directedOn).mp hn
    exact Set.mem_iUnion₂.mpr ⟨K, hKC, ⟨n, hxn⟩⟩
  refine ⟨K, hKC, s, le_antisymm ?_ ?_⟩
  · exact (radical_mono (le_sSup hKC)).trans_eq hs
  · exact radical_le_radical_iff.mpr (span_le.mpr hsK)

/-- Every ideal of a commutative semiring `R` is radically finitely generated if and only if every
prime ideal of `R` is radically finitely generated. -/
theorem forall_isRadicalFG_iff_forall_isPrime :
    (∀ I : Ideal R, I.IsRadicalFG) ↔ ∀ P : Ideal R, P.IsPrime → P.IsRadicalFG :=
  ⟨fun h P _ ↦ h P, forall_isRadicalFG_of_forall_isPrime⟩

/-- If every nonzero prime ideal of a commutative semiring `R` is radically finitely generated,
then every ideal of `R` is radically finitely generated. -/
theorem forall_isRadicalFG_of_forall_isPrime_ne_bot
    (hprime : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P.IsRadicalFG) (I : Ideal R) :
    I.IsRadicalFG :=
  forall_isRadicalFG_of_forall_isPrime
    (fun P hP ↦ (eq_or_ne P ⊥).elim (fun h ↦ h ▸ isRadicalFG_bot) (hprime P hP)) I

end CommSemiring

/-! ### Functoriality Along Ring Equivalences and Surjective Ring Homomorphisms -/

section RingEquiv

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

private lemma comap_sup_span_singleton_ringEquiv (e : R ≃+* S) (J : Ideal S) (a : R) :
    J.comap (e : R →+* S) ⊔ span {a} = (J ⊔ span {e a}).comap (e : R →+* S) := by
  ext x
  simp only [Submodule.mem_sup, mem_comap, mem_span_singleton']
  constructor
  · rintro ⟨u, hu, _, ⟨r, rfl⟩, rfl⟩
    exact ⟨e u, hu, e r * e a, ⟨e r, rfl⟩, by simp [map_add, map_mul]⟩
  · rintro ⟨u, hu, _, ⟨s, rfl⟩, hux⟩
    refine ⟨e.symm u, by simpa using hu, e.symm s * a, ⟨e.symm s, rfl⟩, ?_⟩
    apply e.injective
    simpa [map_add, map_mul] using hux

private lemma comap_ringEquiv_isOka {P : Ideal R → Prop} (hP : IsOka P) (e : R ≃+* S) :
    IsOka (fun J : Ideal S ↦ P (J.comap (e : R →+* S))) where
  top := by simpa only [comap_top] using hP.top
  oka {J b} hsup hcol := by
    have hb : e (e.symm b) = b := e.apply_symm_apply b
    rw [← hb, ← comap_sup_span_singleton_ringEquiv e J (e.symm b)] at hsup
    have hcol' : P ((J.comap (e : R →+* S)).colon (span {e.symm b})) := by
      convert hcol using 2
      ext x
      simp [hb]
    exact hP.oka hsup hcol'

private lemma comap_ringEquiv_isAko {P : Ideal R → Prop} (hP : IsAko P) (e : R ≃+* S) :
    IsAko (fun J : Ideal S ↦ P (J.comap (e : R →+* S))) :=
  ⟨by simpa only [comap_top] using hP.top, fun {J u v} huv hu hv ↦ by
    have hu_eq : e (e.symm u) = u := e.apply_symm_apply u
    have hv_eq : e (e.symm v) = v := e.apply_symm_apply v
    have huv' : e.symm u * e.symm v ∈ J.comap (e : R →+* S) := by
      simpa [mem_comap, map_mul, hu_eq, hv_eq] using huv
    rw [← hu_eq, ← comap_sup_span_singleton_ringEquiv e J (e.symm u)] at hu
    rw [← hv_eq, ← comap_sup_span_singleton_ringEquiv e J (e.symm v)] at hv
    exact hP.ako huv' hu hv⟩

/-- Pulling back an ideal predicate along a ring equivalence `e : R ≃+* S` preserves and reflects
`Ideal.IsOka`. -/
theorem isOka_comap_ringEquiv_iff (e : R ≃+* S) {P : Ideal R → Prop} :
    IsOka (fun J : Ideal S ↦ P (J.comap (e : R →+* S))) ↔ IsOka P := by
  refine ⟨fun h ↦ ?_, fun h ↦ comap_ringEquiv_isOka h e⟩
  refine (isOka_congr (P := fun I : Ideal R ↦ P ((I.comap (e.symm : S →+* R)).comap (e : R →+* S)))
    ?_).mp (comap_ringEquiv_isOka h e.symm)
  intro I
  have hI : (I.comap (e.symm : S →+* R)).comap (e : R →+* S) = I := by
    ext x
    simp
  rw [hI]

/-- Pulling back an ideal predicate along a ring equivalence `e : R ≃+* S` preserves and reflects
`Ideal.IsAko`. -/
theorem isAko_comap_ringEquiv_iff (e : R ≃+* S) {P : Ideal R → Prop} :
    IsAko (fun J : Ideal S ↦ P (J.comap (e : R →+* S))) ↔ IsAko P := by
  refine ⟨fun h ↦ ?_, fun h ↦ comap_ringEquiv_isAko h e⟩
  refine (isAko_congr (P := fun I : Ideal R ↦ P ((I.comap (e.symm : S →+* R)).comap (e : R →+* S)))
    ?_).mp (comap_ringEquiv_isAko h e.symm)
  intro I
  have hI : (I.comap (e.symm : S →+* R)).comap (e : R →+* S) = I := by
    ext x
    simp
  rw [hI]

end RingEquiv

section CommRingSurjective

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma comap_sup_span_singleton_of_surjective {f : R →+* S} (hf : Function.Surjective f)
    (J : Ideal S) (a : R) :
    J.comap f ⊔ span {a} = (J ⊔ span {f a}).comap f := by
  have hmap : (J.comap f ⊔ span {a}).map f = J ⊔ span {f a} := by
    rw [map_sup, map_comap_of_surjective f hf J, map_span, Set.image_singleton]
  calc J.comap f ⊔ span {a}
      = (J.comap f ⊔ span {a}) ⊔ comap f ⊥ :=
          (sup_eq_left.mpr ((comap_mono bot_le).trans le_sup_left)).symm
    _ = ((J.comap f ⊔ span {a}).map f).comap f :=
          (comap_map_of_surjective f hf (J.comap f ⊔ span {a})).symm
    _ = (J ⊔ span {f a}).comap f := by rw [hmap]

/-- If `P : Ideal R → Prop` is an Oka predicate on a commutative ring `R` and `f : R →+* S` is
surjective, then `fun J : Ideal S ↦ P (J.comap f)` is an Oka predicate on `S`. -/
theorem IsOka.comap_surjective {P : Ideal R → Prop} (hP : IsOka P) {f : R →+* S}
    (hf : Function.Surjective f) :
    IsOka (fun J : Ideal S ↦ P (J.comap f)) where
  top := by simpa only [comap_top] using hP.top
  oka {J b} hsup hcol := by
    obtain ⟨a, rfl⟩ := hf b
    rw [← comap_sup_span_singleton_of_surjective hf J a] at hsup
    have hcol' : P ((J.comap f).colon (span {a})) := by
      convert hcol using 2
      ext x
      simp [mem_comap, map_mul]
    exact hP.oka hsup hcol'

/-- If `P : Ideal R → Prop` is an Ako predicate on a commutative ring `R` and `f : R →+* S` is
surjective, then `fun J : Ideal S ↦ P (J.comap f)` is an Ako predicate on `S`. -/
theorem IsAko.comap_surjective {P : Ideal R → Prop} (hP : IsAko P) {f : R →+* S}
    (hf : Function.Surjective f) :
    IsAko (fun J : Ideal S ↦ P (J.comap f)) :=
  ⟨by simpa only [comap_top] using hP.top, fun {J u v} huv hu hv ↦ by
    obtain ⟨a, rfl⟩ := hf u
    obtain ⟨b, rfl⟩ := hf v
    rw [← map_mul, ← mem_comap] at huv
    rw [← comap_sup_span_singleton_of_surjective hf J a] at hu
    rw [← comap_sup_span_singleton_of_surjective hf J b] at hv
    exact hP.ako huv hu hv⟩

end CommRingSurjective

/-! ### Boolean Rings: Every Ako Predicate Is Oka -/

section BooleanRing

variable {R : Type*} [BooleanRing R]

/-- In a Boolean ring `R`, the colon ideal `I.colon (span {a})` coincides with `I ⊔ span {1 - a}`,
since `x = x * a + x * (1 - a)` and `(1 - a) * a = 0 ∈ I`. -/
theorem colon_span_singleton_eq_sup_span_singleton_one_sub (I : Ideal R) (a : R) :
    I.colon (span {a}) = I ⊔ span {1 - a} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hxa : x * a ∈ I := mem_colon_span_singleton.mp hx
    have hsplit : x = x * a + x * (1 - a) := by ring
    rw [hsplit]
    exact Submodule.add_mem_sup hxa (mem_span_singleton'.mpr ⟨x, rfl⟩)
  · rw [sup_le_iff, span_singleton_le_iff_mem, mem_colon_span_singleton]
    refine ⟨le_colon, ?_⟩
    have h0 : (1 - a) * a = 0 := by
      rw [sub_mul, one_mul, BooleanRing.mul_self, sub_self]
    rw [h0]
    exact I.zero_mem

/-- Over a Boolean ring `R`, every Ako ideal predicate is an Oka ideal predicate. -/
theorem IsAko.isOka_of_booleanRing {P : Ideal R → Prop} (hP : IsAko P) : IsOka P where
  top := hP.top
  oka {I a} ha hc := by
    rw [colon_span_singleton_eq_sup_span_singleton_one_sub] at hc
    have hab : a * (1 - a) ∈ I := by
      rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
      exact I.zero_mem
    exact hP.ako hab ha hc

end BooleanRing

/-! ### Concrete `[Nontrivial]` Witnesses on `ℤ` and `Fin 3 → ZMod 2` -/

section Witnesses

/-- Non-vacuity witness: there exists an Oka ideal predicate on the `[Nontrivial]` ring `ℤ`. -/
theorem exists_isOka_int : ∃ P : Ideal ℤ → Prop, IsOka P :=
  ⟨fun I ↦ I = ⊤, isOka_eq_top⟩

/-- Non-vacuity witness: there exists an Ako ideal predicate on the `[Nontrivial]` ring `ℤ`. -/
theorem exists_isAko_int : ∃ P : Ideal ℤ → Prop, IsAko P :=
  ⟨fun I ↦ I = ⊤, isAko_eq_top⟩

/-- On `ℤ`, being the zero ideal `⊥` is not an Oka predicate. -/
theorem not_isOka_eq_bot_int : ¬ IsOka (fun I : Ideal ℤ ↦ I = ⊥) :=
  fun h ↦ top_ne_bot h.top

/-- On `ℤ`, being the zero ideal `⊥` is not an Ako predicate. -/
theorem not_isAko_eq_bot_int : ¬ IsAko (fun I : Ideal ℤ ↦ I = ⊥) :=
  fun h ↦ top_ne_bot h.top

/-- Non-trivial negative witness on `ℤ` satisfying `P ⊤`: avoiding `span {6}` is not an Oka
predicate on `Ideal ℤ`, since `span {6} ⊔ span {2} = span {2}` and
`(span {6}).colon (span {2}) = span {3}` both avoid `span {6}`. -/
theorem not_isOka_ne_span_six_int : ¬ IsOka (fun I : Ideal ℤ ↦ I ≠ span {(6 : ℤ)}) := by
  intro h
  have hsup : span {(6 : ℤ)} ⊔ span {(2 : ℤ)} ≠ span {(6 : ℤ)} := by
    intro heq
    have h2 : (2 : ℤ) ∈ span {(6 : ℤ)} := heq ▸ mem_sup_right (mem_span_singleton_self 2)
    obtain ⟨k, hk⟩ := mem_span_singleton.mp h2
    omega
  have hcol : (span {(6 : ℤ)}).colon (span {(2 : ℤ)}) ≠ span {(6 : ℤ)} := by
    intro heq
    have h3 : (3 : ℤ) ∈ (span {(6 : ℤ)}).colon (span {(2 : ℤ)}) := by
      rw [mem_colon_span_singleton]
      exact mem_span_singleton.mpr ⟨1, by norm_num⟩
    rw [heq, mem_span_singleton] at h3
    obtain ⟨k, hk⟩ := h3
    omega
  exact h.oka hsup hcol rfl

/-- Non-trivial negative witness on `ℤ` satisfying `P ⊤`: avoiding `span {6}` is not an Ako
predicate on `Ideal ℤ`, since `2 * 3 ∈ span {6}` while both `span {6} ⊔ span {2}` and
`span {6} ⊔ span {3}` avoid `span {6}`. -/
theorem not_isAko_ne_span_six_int : ¬ IsAko (fun I : Ideal ℤ ↦ I ≠ span {(6 : ℤ)}) := by
  intro h
  have hmul : (2 : ℤ) * 3 ∈ span {(6 : ℤ)} := mem_span_singleton.mpr ⟨1, by norm_num⟩
  have h2 : span {(6 : ℤ)} ⊔ span {(2 : ℤ)} ≠ span {(6 : ℤ)} := by
    intro heq
    have hmem : (2 : ℤ) ∈ span {(6 : ℤ)} := heq ▸ mem_sup_right (mem_span_singleton_self 2)
    obtain ⟨k, hk⟩ := mem_span_singleton.mp hmem
    omega
  have h3 : span {(6 : ℤ)} ⊔ span {(3 : ℤ)} ≠ span {(6 : ℤ)} := by
    intro heq
    have hmem : (3 : ℤ) ∈ span {(6 : ℤ)} := heq ▸ mem_sup_right (mem_span_singleton_self 3)
    obtain ⟨k, hk⟩ := mem_span_singleton.mp hmem
    omega
  exact h.ako hmul h2 h3 rfl

/-- Non-tautology witness: there exists a predicate on `Ideal ℤ` that is not Oka. -/
theorem exists_not_isOka_int : ∃ P : Ideal ℤ → Prop, ¬ IsOka P :=
  ⟨fun I ↦ I ≠ span {(6 : ℤ)}, not_isOka_ne_span_six_int⟩

/-- Non-tautology witness: there exists a predicate on `Ideal ℤ` that is not Ako. -/
theorem exists_not_isAko_int : ∃ P : Ideal ℤ → Prop, ¬ IsAko P :=
  ⟨fun I ↦ I ≠ span {(6 : ℤ)}, not_isAko_ne_span_six_int⟩

/-- Non-vacuity witness: there exists a proper nonzero radically finitely generated ideal on the
`[Nontrivial]` ring `ℤ`. -/
theorem exists_isRadicalFG_int : ∃ I : Ideal ℤ, I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.IsRadicalFG :=
  ⟨span {(2 : ℤ)},
    by simp,
    by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      intro h
      have h2 := Int.isUnit_iff.mp h
      omega,
    IsRadicalFG.of_fg (Submodule.fg_span_singleton _)⟩

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma nat_zmod2_radical_eq_self (J : Ideal (ℕ → ZMod 2)) : J.radical = J := by
  refine le_antisymm (fun f hf ↦ ?_) le_radical
  obtain ⟨n, hn⟩ := mem_radical_iff.mp hf
  rcases eq_or_ne n 0 with rfl | hne
  · rw [pow_zero] at hn
    simpa only [mul_one] using J.mul_mem_left f hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hpow : f ^ (m + 1) = f := by
      clear hn hne
      ext k
      simp only [Pi.pow_apply]
      induction m with
      | zero => rw [pow_one]
      | succ m ih => rw [pow_succ, ih, zmod2_mul_self]
    exact hpow ▸ hn

/-- Non-tautology witness: on the `[Nontrivial]` Boolean ring `ℕ → ZMod 2`, the ideal of
eventually-zero sequences is not radically finitely generated. -/
theorem exists_not_isRadicalFG_nat_zmod2 : ∃ I : Ideal (ℕ → ZMod 2), ¬ I.IsRadicalFG := by
  let I : Ideal (ℕ → ZMod 2) :=
    { carrier := {f | ∃ N : ℕ, ∀ m ≥ N, f m = 0}
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := fun {f g} ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun m hm ↦ by
        simp only [Pi.add_apply, h₁ m ((le_max_left N₁ N₂).trans hm),
          h₂ m ((le_max_right N₁ N₂).trans hm), add_zero]⟩
      smul_mem' := fun r {f} ⟨N, h⟩ ↦ ⟨N, fun m hm ↦ by
        simp only [smul_eq_mul, Pi.mul_apply, h m hm, mul_zero]⟩ }
  refine ⟨I, fun ⟨s, hs⟩ ↦ ?_⟩
  rw [nat_zmod2_radical_eq_self, nat_zmod2_radical_eq_self] at hs
  have hbound : ∀ f : s, ∃ N : ℕ, ∀ m ≥ N, f.1 m = 0 := fun f ↦
    (hs ▸ subset_span f.2 : f.1 ∈ I)
  choose N hN using hbound
  let M : ℕ := s.attach.sup N
  have hzero : ∀ g ∈ span (s : Set (ℕ → ZMod 2)), g M = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      exact hN ⟨f, hf⟩ M (Finset.le_sup (Finset.mem_attach s ⟨f, hf⟩))
    | zero => rfl
    | add _ _ _ _ ih₁ ih₂ => simp only [Pi.add_apply, ih₁, ih₂, add_zero]
    | smul r _ _ ih => simp only [smul_eq_mul, Pi.mul_apply, ih, mul_zero]
  have hsingle_mem : Pi.single M (1 : ZMod 2) ∈ span (s : Set (ℕ → ZMod 2)) := by
    rw [← hs]
    refine ⟨M + 1, fun m hm ↦ ?_⟩
    exact Pi.single_eq_of_ne (Nat.ne_of_gt hm) _
  have h10 : (1 : ZMod 2) = 0 := by
    simpa only [Pi.single_eq_same] using hzero _ hsingle_mem
  exact one_ne_zero h10

/-- Explicit ideal predicate `{⊤, span {e₀}, span {e₁}}` on the `[Nontrivial]` reduced Boolean
ring `Fin 3 → ZMod 2` that is Oka (and radical-invariant, as every ideal of `Fin 3 → ZMod 2` is
radical) yet not Ako. -/
def okaNotAkoPred (I : Ideal (Fin 3 → ZMod 2)) : Prop :=
  I = ⊤ ∨ I = span {Pi.single 0 1} ∨ I = span {Pi.single 1 1}

/-- Definitional unfolding of `Ideal.okaNotAkoPred`. -/
theorem okaNotAkoPred_def (I : Ideal (Fin 3 → ZMod 2)) :
    okaNotAkoPred I ↔ I = ⊤ ∨ I = span {Pi.single 0 1} ∨ I = span {Pi.single 1 1} :=
  Iff.rfl

/-- Simplification characterization of `Ideal.okaNotAkoPred`: `I` satisfies `okaNotAkoPred` iff
`I` is one of `⊤`, `span {e₀}`, or `span {e₁}`. -/
@[simp, grind =]
theorem okaNotAkoPred_iff {I : Ideal (Fin 3 → ZMod 2)} :
    okaNotAkoPred I ↔ I = ⊤ ∨ I = span {Pi.single 0 1} ∨ I = span {Pi.single 1 1} :=
  Iff.rfl

private lemma fin3_zmod2_mul_self (a : Fin 3 → ZMod 2) : a * a = a := by
  ext i
  exact zmod2_mul_self (a i)

private lemma colon_eq_sup_one_sub_fin3 (I : Ideal (Fin 3 → ZMod 2)) (a : Fin 3 → ZMod 2) :
    I.colon (span {a}) = I ⊔ span {1 - a} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hxa : x * a ∈ I := mem_colon_span_singleton.mp hx
    have hsplit : x = x * a + x * (1 - a) := by ring
    rw [hsplit]
    exact Submodule.add_mem_sup hxa (mem_span_singleton'.mpr ⟨x, rfl⟩)
  · rw [sup_le_iff, span_singleton_le_iff_mem, mem_colon_span_singleton]
    refine ⟨le_colon, ?_⟩
    have h0 : (1 - a) * a = 0 := by
      rw [sub_mul, one_mul, fin3_zmod2_mul_self, sub_self]
    rw [h0]
    exact I.zero_mem

private lemma span_sup_span_fin3 (x y : Fin 3 → ZMod 2) :
    span ({x} : Set (Fin 3 → ZMod 2)) ⊔ span {y} = span {x + y - x * y} := by
  refine le_antisymm ?_ ?_
  · rw [sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
    refine ⟨mem_span_singleton'.mpr ⟨x, ?_⟩, mem_span_singleton'.mpr ⟨y, ?_⟩⟩
    · ext i
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      have hx := zmod2_mul_self (x i)
      ring_nf
      rw [show x i ^ 2 = x i * x i from sq (x i), hx]
      ring
    · ext i
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      have hy := zmod2_mul_self (y i)
      ring_nf
      rw [show y i ^ 2 = y i * y i from sq (y i), hy]
      ring
  · rw [span_singleton_le_iff_mem]
    have hx : x ∈ span ({x} : Set (Fin 3 → ZMod 2)) ⊔ span {y} :=
      mem_sup_left (mem_span_singleton_self x)
    have hy : y ∈ span ({x} : Set (Fin 3 → ZMod 2)) ⊔ span {y} :=
      mem_sup_right (mem_span_singleton_self y)
    exact Submodule.sub_mem _ (Submodule.add_mem _ hx hy) (Ideal.mul_mem_left _ x hy)

private lemma isPrincipal_fin3_zmod2 (I : Ideal (Fin 3 → ZMod 2)) :
    ∃ e : Fin 3 → ZMod 2, I = span {e} := by
  classical
  have hI : I = span ((Finset.univ.filter (· ∈ I)) : Set (Fin 3 → ZMod 2)) := by
    refine le_antisymm (fun x hx ↦ subset_span (by simp [hx])) (span_le.mpr ?_)
    intro x hx
    simpa using hx
  rw [hI]
  generalize Finset.univ.filter (· ∈ I) = s
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert x s _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨x + y - x * y, by rw [Finset.coe_insert, span_insert, hy, span_sup_span_fin3]⟩

private lemma span_eq_span_iff_fin3 (x y : Fin 3 → ZMod 2) :
    span ({x} : Set (Fin 3 → ZMod 2)) = span {y} ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hxy : x ∈ span ({y} : Set (Fin 3 → ZMod 2)) := h ▸ mem_span_singleton_self x
  have hyx : y ∈ span ({x} : Set (Fin 3 → ZMod 2)) := h.symm ▸ mem_span_singleton_self y
  obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hxy
  obtain ⟨s, hs⟩ := mem_span_singleton'.mp hyx
  calc r * y
      = r * (s * (r * y)) := by rw [hs]
    _ = s * (r * r) * y := by ring
    _ = s * r * y := by rw [fin3_zmod2_mul_self]
    _ = s * (r * y) := by ring
    _ = y := hs

private lemma span_eq_top_iff_fin3 (x : Fin 3 → ZMod 2) :
    span ({x} : Set (Fin 3 → ZMod 2)) = ⊤ ↔ x = 1 := by
  rw [← span_singleton_one, span_eq_span_iff_fin3]

private lemma oka_boolean_idempotent_check :
    ∀ e a : Fin 3 → ZMod 2,
      let u := e + a - e * a
      let v := e + (1 - a) - e * (1 - a)
      (u = 1 ∨ u = Pi.single 0 1 ∨ u = Pi.single 1 1) →
      (v = 1 ∨ v = Pi.single 0 1 ∨ v = Pi.single 1 1) →
      (e = 1 ∨ e = Pi.single 0 1 ∨ e = Pi.single 1 1) := by
  decide

/-- The predicate `Ideal.okaNotAkoPred` on `Ideal (Fin 3 → ZMod 2)` is an Oka predicate: whenever
both `I ⊔ span {a}` and `I.colon (span {a}) = I ⊔ span {1 - a}` lie in `{⊤, span {e₀}, span {e₁}}`,
their intersection `I` cannot be `⊥` because `e₀` and `e₁` do not cover the third coordinate `2`. -/
theorem isOka_okaNotAkoPred : IsOka okaNotAkoPred where
  top := Or.inl rfl
  oka {I a} hsup hcol := by
    obtain ⟨e, rfl⟩ := isPrincipal_fin3_zmod2 I
    rw [colon_eq_sup_one_sub_fin3] at hcol
    rw [span_sup_span_fin3] at hsup hcol
    simp only [okaNotAkoPred_iff, span_eq_top_iff_fin3, span_eq_span_iff_fin3] at hsup hcol ⊢
    exact oka_boolean_idempotent_check e a hsup hcol

/-- The predicate `Ideal.okaNotAkoPred` on `Ideal (Fin 3 → ZMod 2)` is not an Ako predicate:
`e₀ * e₁ = 0 ∈ ⊥` while `⊥ ⊔ span {e₀} = span {e₀}` and `⊥ ⊔ span {e₁} = span {e₁}` both satisfy
`okaNotAkoPred`, yet `⊥` does not. -/
theorem not_isAko_okaNotAkoPred : ¬ IsAko okaNotAkoPred := by
  rintro ⟨_, hako⟩
  have hmul : (Pi.single 0 1 : Fin 3 → ZMod 2) * Pi.single 1 1 ∈ (⊥ : Ideal (Fin 3 → ZMod 2)) := by
    rw [mem_bot]
    decide
  have h0 : okaNotAkoPred (⊥ ⊔ span {Pi.single 0 1}) := by
    rw [bot_sup_eq]
    exact Or.inr (Or.inl rfl)
  have h1 : okaNotAkoPred (⊥ ⊔ span {Pi.single 1 1}) := by
    rw [bot_sup_eq]
    exact Or.inr (Or.inr rfl)
  have hbot := hako hmul h0 h1
  rw [← span_singleton_zero] at hbot
  simp only [okaNotAkoPred_iff, span_eq_top_iff_fin3, span_eq_span_iff_fin3] at hbot
  revert hbot
  decide

/-- Separating witness on the `[Nontrivial]` Boolean ring `Fin 3 → ZMod 2`: there exists an ideal
predicate that is Oka (`Ideal.IsOka`) but not Ako (`¬ Ideal.IsAko`). -/
theorem exists_isOka_and_not_isAko_fin3_zmod2 :
    ∃ P : Ideal (Fin 3 → ZMod 2) → Prop, IsOka P ∧ ¬ IsAko P :=
  ⟨okaNotAkoPred, isOka_okaNotAkoPred, not_isAko_okaNotAkoPred⟩

end Witnesses

end Ideal
