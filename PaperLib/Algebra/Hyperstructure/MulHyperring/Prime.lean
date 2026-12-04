module

public import PaperLib.Algebra.Hyperstructure.MulHyperring.Quotient
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.Order.Zorn
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Maximal, Prime, Radical, Primary, and `S`-Prime Multiplicative Hyperideals

This module (`PaperLib.Algebra.Hyperstructure.MulHyperring.Prime`) develops the prime, radical,
primary, and `S`-prime hyperideal theory of Rota's multiplicative hyperrings under standard Lean
axioms:

1. **Maximal hyperideals, Jacobson radical, and local multiplicative hyperrings**: coatomic maximal
   hyperideals (`PaperLib.MulHyper.MulHyperideal.IsMaximal`), Zorn existence of maximal hyperideals
   above any proper hyperideal (`PaperLib.MulHyper.MulHyperideal.exists_le_isMaximal`), the
   Jacobson radical (`PaperLib.MulHyper.MulHyperideal.jacobsonRadical`), and local multiplicative
   hyperrings (`PaperLib.MulHyper.IsLocalMulHyperring`), instantiated both on quotients modulo
   maximal hyperideals and on discrete local rings.
2. **Prime hyperideals and elementwise / finite-product characterizations**: hyperideal-product
   primality (`PaperLib.MulHyper.MulHyperideal.IsPrime`), primality of maximal hyperideals,
   equivalence with elementwise hyperproduct absorption
   (`PaperLib.MulHyper.MulHyperideal.isPrime_iff_hmul`), finite-list and power characterizations,
   complement multiplicatively closed subset equivalence, morphism functoriality, and binary direct
   product prime classification.
3. **Prime radical and primary hyperideals**: intersection-of-primes radical
   (`PaperLib.MulHyper.MulHyperideal.radical`) with `sInf ∅ = ⊤`, lattice/product/power/direct-
   product identities, and primary hyperideals (`PaperLib.MulHyper.MulHyperideal.IsPrimary`).
4. **Dasgupta's Radical Theorem on `C`-hyperideals**: exact power characterization
   `a ∈ A.radical ↔ ∃ n > 0, hpow a n ⊆ A`
   (`PaperLib.MulHyper.MulHyperideal.mem_radical_iff_of_isCHyperideal`), stability of
   `IsCHyperideal` under `radical`, uniform power lifting of hyperproducts inside `A.radical`, and
   `comap` / surjective `map` radical preservation.
5. **`S`-prime and `S`-primary hyperideals and prime avoidance**:
   `PaperLib.MulHyper.MulHyperideal.IsSPrime` and `PaperLib.MulHyper.MulHyperideal.IsSPrimary`,
   `{1}` specializations, the Ghiasvand–Farzalipour colon-prime theorem
   (`PaperLib.MulHyper.MulHyperideal.isSPrime_iff_exists_isPrime_colonElem`) and `k`-fold product
   corollaries, Dasgupta's Prime Avoidance Lemma
   (`PaperLib.MulHyper.MulHyperideal.subset_iUnion_isPrime`), `S`-prime avoidance
   (`PaperLib.MulHyper.MulHyperideal.subset_iUnion_isSPrime`), and hyperideal order isomorphism on
   `PaperLib.MulHyper.PhiMulHyper`.

## Main declarations
- `PaperLib.MulHyper.MulHyperideal.IsMaximal`,
  `PaperLib.MulHyper.MulHyperideal.jacobsonRadical`,
  `PaperLib.MulHyper.IsLocalMulHyperring`: maximal hyperideals, Jacobson radical, and local
  multiplicative hyperring mixin.
- `PaperLib.MulHyper.MulHyperideal.IsPrime`, `PaperLib.MulHyper.MulHyperideal.radical`,
  `PaperLib.MulHyper.MulHyperideal.IsPrimary`: prime hyperideals, prime radical, and primary
  hyperideals.
- `PaperLib.MulHyper.MulHyperideal.IsSPrime`, `PaperLib.MulHyper.MulHyperideal.IsSPrimary`:
  `S`-prime and `S`-primary hyperideals.
- `PaperLib.MulHyper.PhiMulHyper.mulHyperidealOrderIso`: order isomorphism between `Ideal R` and
  `MulHyperideal (PhiMulHyper R Φ)`.
-/

public section

open scoped Pointwise

namespace PaperLib.MulHyper

/-- In a nontrivial zero-absorbing unital multiplicative hyperring, `1 ≠ 0`. -/
theorem one_ne_zero_of_isZeroAbsorbing {G : Type*} [AddCommGroup G] [One G] [MulHyperring G]
    [IsZeroAbsorbing G] [Nontrivial G] : (1 : G) ≠ 0 := by
  intro h10
  rcases exists_pair_ne G with ⟨x, y, hxy⟩
  have hx0 : x = 0 := by
    have hmem : x ∈ HyperMul.hmul 1 x := MulHyperring.mem_one_hmul x
    rwa [h10, zero_hmul, Set.mem_singleton_iff] at hmem
  have hy0 : y = 0 := by
    have hmem : y ∈ HyperMul.hmul 1 y := MulHyperring.mem_one_hmul y
    rwa [h10, zero_hmul, Set.mem_singleton_iff] at hmem
  exact hxy (hx0.trans hy0.symm)

/-! ### Section 1: Directed Chain Unions, Maximal Hyperideals, and Jacobson Radical -/

namespace MulHyperideal
section ChainAndMaximal
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]

/-- Directed union of a nonempty chain of hyperideals as a `MulHyperideal G`. -/
@[expose] def chainUnion (c : Set (MulHyperideal G)) (hc : IsChain (· ≤ ·) c)
    {J₀ : MulHyperideal G} (hJ₀ : J₀ ∈ c) : MulHyperideal G where
  carrier := ⋃ J ∈ c, (J : Set G)
  zero_mem' := Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, J₀.zero_mem⟩
  add_mem' {a b} ha hb := by
    rcases Set.mem_iUnion₂.mp ha with ⟨J₁, hJ₁, ha₁⟩
    rcases Set.mem_iUnion₂.mp hb with ⟨J₂, hJ₂, hb₂⟩
    rcases hc.total hJ₁ hJ₂ with hle | hle
    · exact Set.mem_iUnion₂.mpr ⟨J₂, hJ₂, J₂.add_mem (hle ha₁) hb₂⟩
    · exact Set.mem_iUnion₂.mpr ⟨J₁, hJ₁, J₁.add_mem ha₁ (hle hb₂)⟩
  neg_mem' {_} ha := by
    rcases Set.mem_iUnion₂.mp ha with ⟨J, hJ, haJ⟩
    exact Set.mem_iUnion₂.mpr ⟨J, hJ, J.neg_mem haJ⟩
  hmul_left_subset' r {_} hx _ hz := by
    rcases Set.mem_iUnion₂.mp hx with ⟨J, hJ, hxJ⟩
    exact Set.mem_iUnion₂.mpr ⟨J, hJ, J.hmul_left_subset r hxJ hz⟩
  hmul_right_subset' {_} r hx _ hz := by
    rcases Set.mem_iUnion₂.mp hx with ⟨J, hJ, hxJ⟩
    exact Set.mem_iUnion₂.mpr ⟨J, hJ, J.hmul_right_subset r hxJ hz⟩

@[simp] theorem coe_chainUnion (c : Set (MulHyperideal G)) (hc : IsChain (· ≤ ·) c)
    {J₀ : MulHyperideal G} (hJ₀ : J₀ ∈ c) :
    (chainUnion c hc hJ₀ : Set G) = ⋃ J ∈ c, (J : Set G) := rfl

@[simp] theorem mem_chainUnion {c : Set (MulHyperideal G)} {hc : IsChain (· ≤ ·) c}
    {J₀ : MulHyperideal G} {hJ₀ : J₀ ∈ c} {x : G} :
    x ∈ chainUnion c hc hJ₀ ↔ ∃ J ∈ c, x ∈ J := by
  rw [← SetLike.mem_coe, coe_chainUnion, Set.mem_iUnion₂]
  simp only [SetLike.mem_coe, exists_prop]

theorem le_chainUnion {c : Set (MulHyperideal G)} {hc : IsChain (· ≤ ·) c}
    {J₀ J : MulHyperideal G} (hJ₀ : J₀ ∈ c) (hJ : J ∈ c) : J ≤ chainUnion c hc hJ₀ :=
  fun _ hx ↦ mem_chainUnion.mpr ⟨J, hJ, hx⟩

/-- A hyperideal `M : MulHyperideal G` is maximal if it is a coatom in the hyperideal lattice,
i.e., `M ≠ ⊤` and every hyperideal strictly containing `M` equals `⊤`. -/
@[expose] def IsMaximal (M : MulHyperideal G) : Prop := IsCoatom M

lemma isMaximal_def (M : MulHyperideal G) : M.IsMaximal = IsCoatom M := rfl

theorem isMaximal_iff {M : MulHyperideal G} :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J : MulHyperideal G, M < J → J = ⊤ := Iff.rfl

theorem IsMaximal.ne_top {M : MulHyperideal G} (hM : M.IsMaximal) : M ≠ ⊤ := hM.1

theorem IsMaximal.eq_top_of_lt {M J : MulHyperideal G} (hM : M.IsMaximal) (hMJ : M < J) :
    J = ⊤ := hM.2 J hMJ

theorem IsMaximal.eq_of_le {M J : MulHyperideal G} (hM : M.IsMaximal) (hJ : J ≠ ⊤)
    (hMJ : M ≤ J) : M = J :=
  hMJ.eq_or_lt.resolve_right fun hlt ↦ hJ (hM.eq_top_of_lt hlt)

/-- Elementwise characterization of maximal hyperideals. -/
theorem isMaximal_iff_mem {M : MulHyperideal G} :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ (J : MulHyperideal G) (x : G), M ≤ J → x ∉ M → x ∈ J → J = ⊤ := by
  rw [isMaximal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h J x hMJ hxM hxJ ↦ h J (lt_of_le_not_ge hMJ fun hJM ↦
      hxM (hJM hxJ)), fun h J hMJ ↦ ?_⟩
  rcases Set.not_subset.mp (not_le_of_gt hMJ) with ⟨x, hxJ, hxM⟩
  exact h J x hMJ.le hxM hxJ

theorem not_isMaximal_top : ¬ (⊤ : MulHyperideal G).IsMaximal := fun h ↦ h.ne_top rfl

end ChainAndMaximal

section UnitalMaximal
variable {G : Type*} [AddCommGroup G] [One G] [MulHyperring G]

/-- In any unital multiplicative hyperring, `1 ∘ u ⊆ I` holds if and only if `u ∈ I`. -/
@[simp, grind =] theorem one_hmul_subset_iff {I : MulHyperideal G} {u : G} :
    HyperMul.hmul 1 u ⊆ (I : Set G) ↔ u ∈ I :=
  ⟨fun h ↦ h (MulHyperring.mem_one_hmul u), fun hu ↦ I.hmul_left_subset 1 hu⟩

/-- In any unital multiplicative hyperring, `u ∘ 1 ⊆ I` holds if and only if `u ∈ I`. -/
@[simp, grind =] theorem hmul_one_subset_iff {I : MulHyperideal G} {u : G} :
    HyperMul.hmul u 1 ⊆ (I : Set G) ↔ u ∈ I :=
  ⟨fun h ↦ h (MulHyperring.mem_hmul_one u), fun hu ↦ I.hmul_right_subset 1 hu⟩

/-- In any unital multiplicative hyperring, `hmulLeft 1 A ⊆ I` holds if and only if `A ⊆ I`. -/
@[simp] theorem one_hmulLeft_subset_iff {I : MulHyperideal G} {A : Set G} :
    hmulLeft 1 A ⊆ (I : Set G) ↔ A ⊆ (I : Set G) :=
  ⟨(MulHyperring.self_subset_one_hmulLeft A).trans, fun h ↦ I.hmulLeft_subset 1 h⟩

/-- Disjointness of a hyperideal from `{1}` is equivalent to properness `I ≠ ⊤`. -/
private theorem disjoint_singleton_one_right {I : MulHyperideal G} :
    Disjoint (I : Set G) {(1 : G)} ↔ I ≠ ⊤ :=
  Set.disjoint_singleton_right.trans ne_top_iff_one_not_mem.symm

theorem IsMaximal.one_not_mem {M : MulHyperideal G} (hM : M.IsMaximal) : (1 : G) ∉ M :=
  ne_top_iff_one_not_mem.mp hM.ne_top

/-- In a nontrivial zero-absorbing unital multiplicative hyperring, `1 ≠ 0`. -/
theorem one_ne_zero_of_isZeroAbsorbing [IsZeroAbsorbing G] [Nontrivial G] : (1 : G) ≠ 0 :=
  _root_.PaperLib.MulHyper.one_ne_zero_of_isZeroAbsorbing

/-- In a nontrivial zero-absorbing unital multiplicative hyperring, `⊥ ≠ ⊤`. -/
theorem bot_ne_top_of_isZeroAbsorbing [IsZeroAbsorbing G] [Nontrivial G] :
    (⊥ : MulHyperideal G) ≠ ⊤ := by
  rw [ne_top_iff_one_not_mem, mem_bot_iff_of_isZeroAbsorbing]
  exact one_ne_zero_of_isZeroAbsorbing

/-- By Zorn's lemma, every proper hyperideal `I ≠ ⊤` of a unital `MulHyperring` is contained in a
maximal hyperideal. -/
theorem exists_le_isMaximal {I : MulHyperideal G} (hI : I ≠ ⊤) :
    ∃ M : MulHyperideal G, M.IsMaximal ∧ I ≤ M := by
  let 𝒮 : Set (MulHyperideal G) := {J : MulHyperideal G | J ≠ ⊤}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c → ∀ J₀ ∈ c, ∃ ub ∈ 𝒮, ∀ J ∈ c, J ≤ ub := by
    intro c hcS hc J₀ hJ₀
    refine ⟨chainUnion c hc hJ₀, ?_, fun J hJ ↦ le_chainUnion hJ₀ hJ⟩
    rw [Set.mem_ofPred_eq, ne_top_iff_one_not_mem, mem_chainUnion]
    rintro ⟨J, hJc, h1J⟩
    exact hcS hJc (eq_top_iff_one_mem.mpr h1J)
  rcases zorn_le_nonempty₀ 𝒮 hchain I hI with ⟨M, hIM, hMmax⟩
  refine ⟨M, isMaximal_iff.mpr ⟨hMmax.prop, fun J hMJ ↦ ?_⟩, hIM⟩
  by_contra hJtop
  exact hMJ.ne (hMmax.eq_of_le hJtop hMJ.le)

variable (G) in
/-- Jacobson radical `J(G) = sInf {M | M.IsMaximal}` of a unital multiplicative hyperring `G`. -/
@[expose] def jacobsonRadical : MulHyperideal G :=
  sInf {M : MulHyperideal G | M.IsMaximal}

variable (G) in
lemma jacobsonRadical_def :
    jacobsonRadical G = sInf {M : MulHyperideal G | M.IsMaximal} := rfl

theorem mem_jacobsonRadical_iff {x : G} :
    x ∈ jacobsonRadical G ↔ ∀ M : MulHyperideal G, M.IsMaximal → x ∈ M := by
  rw [jacobsonRadical_def, mem_sInf]; rfl

theorem jacobsonRadical_le_of_isMaximal {M : MulHyperideal G} (hM : M.IsMaximal) :
    jacobsonRadical G ≤ M := sInf_le hM

theorem jacobsonRadical_ne_top_of_ne_top {I : MulHyperideal G} (hI : I ≠ ⊤) :
    jacobsonRadical G ≠ ⊤ := by
  rcases exists_le_isMaximal hI with ⟨M, hM, _⟩
  exact fun htop ↦ hM.ne_top (top_unique (htop ▸ jacobsonRadical_le_of_isMaximal hM))

theorem jacobsonRadical_ne_top [IsZeroAbsorbing G] [Nontrivial G] : jacobsonRadical G ≠ ⊤ :=
  jacobsonRadical_ne_top_of_ne_top bot_ne_top_of_isZeroAbsorbing

end UnitalMaximal
end MulHyperideal

/-- Mixin asserting that a unital multiplicative hyperring `G` is local, i.e., possesses a unique
maximal hyperideal. -/
class IsLocalMulHyperring (G : Type*) [AddCommGroup G] [One G] [MulHyperring G] : Prop where
  /-- Existence and uniqueness of a maximal hyperideal of `G`. -/
  existsUnique_isMaximal : ∃! M : MulHyperideal G, M.IsMaximal

section LocalMulHyperring
variable {G : Type*} [AddCommGroup G] [One G] [MulHyperring G]

theorem isLocalMulHyperring_iff :
    IsLocalMulHyperring G ↔ ∃! M : MulHyperideal G, M.IsMaximal :=
  ⟨fun h ↦ h.existsUnique_isMaximal, fun h ↦ ⟨h⟩⟩

namespace MulHyperideal

/-- In a local multiplicative hyperring `G`, the Jacobson radical `jacobsonRadical G` is the unique
maximal hyperideal. -/
theorem isMaximal_jacobsonRadical [IsLocalMulHyperring G] : (jacobsonRadical G).IsMaximal := by
  rcases IsLocalMulHyperring.existsUnique_isMaximal (G := G) with ⟨M, hM, huniq⟩
  have heq : jacobsonRadical G = M :=
    le_antisymm (jacobsonRadical_le_of_isMaximal hM)
      (le_sInf fun N hN ↦ (huniq N hN).symm.le)
  exact heq ▸ hM

theorem eq_jacobsonRadical_of_isMaximal [IsLocalMulHyperring G] {M : MulHyperideal G}
    (hM : M.IsMaximal) : M = jacobsonRadical G :=
  IsLocalMulHyperring.existsUnique_isMaximal.unique hM isMaximal_jacobsonRadical

theorem isMaximal_iff_eq_jacobsonRadical [IsLocalMulHyperring G] {M : MulHyperideal G} :
    M.IsMaximal ↔ M = jacobsonRadical G :=
  ⟨eq_jacobsonRadical_of_isMaximal, fun h ↦ h ▸ isMaximal_jacobsonRadical⟩

theorem le_jacobsonRadical_of_ne_top [IsLocalMulHyperring G] {I : MulHyperideal G} (hI : I ≠ ⊤) :
    I ≤ jacobsonRadical G := by
  rcases exists_le_isMaximal hI with ⟨M, hM, hIM⟩
  rwa [eq_jacobsonRadical_of_isMaximal hM] at hIM

/-- Quotient of any unital `MulHyperring` modulo a maximal hyperideal `M` has `⊥` as its sole
proper hyperideal and is therefore a local multiplicative hyperring. -/
theorem IsMaximal.isLocalMulHyperring_quotient {M : MulHyperideal G} (hM : M.IsMaximal) :
    IsLocalMulHyperring (G ⧸ M) := by
  have hbot_ne : (⊥ : MulHyperideal (G ⧸ M)) ≠ ⊤ := by
    rw [ne_top_iff_one_not_mem, mem_bot_iff_of_isZeroAbsorbing]
    intro h0
    have h1 : mkQ M 1 = 0 := h0
    exact hM.one_not_mem (mkQ_eq_zero_iff.mp h1)
  have hdichot : ∀ J : MulHyperideal (G ⧸ M), J = ⊥ ∨ J = ⊤ := by
    intro J
    have hsub : M.toAddSubgroup ≤ (comap (mkQ M) J).toAddSubgroup := by
      simpa only [addKer_mkQ] using addKer_le_comap (mkQ M) J
    have hle : M ≤ comap (mkQ M) J := fun _ hx ↦ hsub hx
    rcases eq_or_lt_of_le hle with heq | hlt
    · left
      rw [← map_comap_of_surjective (mkQ_surjective M) J, ← heq, map_mkQ_self]
    · right
      have htop : comap (mkQ M) J = ⊤ := hM.eq_top_of_lt hlt
      rw [← map_comap_of_surjective (mkQ_surjective M) J, htop, eq_top_iff_one_mem,
        mem_map_of_surjective (mkQ_surjective M)]
      exact ⟨1, mem_top 1, rfl⟩
  have hbot_max : (⊥ : MulHyperideal (G ⧸ M)).IsMaximal :=
    isMaximal_iff.mpr ⟨hbot_ne, fun J hJ ↦ (hdichot J).resolve_left hJ.ne'⟩
  exact ⟨⟨⊥, hbot_max, fun J hJ ↦ (hdichot J).resolve_right hJ.ne_top⟩⟩

end MulHyperideal
end LocalMulHyperring

namespace RingMulHyper

/-- Every commutative local ring `R` induces a local multiplicative hyperring `RingMulHyper R`. -/
instance instIsLocalMulHyperring {R : Type*} [CommRing R] [IsLocalRing R] :
    IsLocalMulHyperring (RingMulHyper R) where
  existsUnique_isMaximal := by
    let e := mulHyperidealOrderIso (R := R)
    have hmax_iff : ∀ I : Ideal R, (e I).IsMaximal ↔ I.IsMaximal := fun I ↦ by
      rw [MulHyperideal.isMaximal_def, Ideal.isMaximal_def, e.isCoatom_iff]
    rcases IsLocalRing.maximal_ideal_unique R with ⟨M, hM, huniq⟩
    refine ⟨e M, (hmax_iff M).mpr hM, fun K hK ↦ ?_⟩
    have hsymm : (e.symm K).IsMaximal :=
      (hmax_iff (e.symm K)).mp (by simpa only [OrderIso.apply_symm_apply] using hK)
    simpa only [OrderIso.apply_symm_apply] using congrArg e (huniq (e.symm K) hsymm)

end RingMulHyper

/-! ### Section 2: Prime Hyperideals and Elementwise / List / Power Characterizations -/

namespace MulHyperideal
section PrimeNonUnital
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]

/-- A hyperideal `P` of a `NonUnitalMulHyperring G` is prime if `P ≠ ⊤` and `I * J ≤ P` implies
`I ≤ P ∨ J ≤ P` for all hyperideals `I, J`. -/
@[expose] def IsPrime (P : MulHyperideal G) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃I J : MulHyperideal G⦄, I * J ≤ P → I ≤ P ∨ J ≤ P

lemma isPrime_def (P : MulHyperideal G) :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ ⦃I J : MulHyperideal G⦄, I * J ≤ P → I ≤ P ∨ J ≤ P) := rfl

theorem isPrime_iff {P : MulHyperideal G} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃I J : MulHyperideal G⦄, I * J ≤ P → I ≤ P ∨ J ≤ P := Iff.rfl

theorem IsPrime.ne_top {P : MulHyperideal G} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

theorem IsPrime.or_le_of_mul_le {P I J : MulHyperideal G} (hP : P.IsPrime) (h : I * J ≤ P) :
    I ≤ P ∨ J ≤ P := hP.2 h

theorem IsPrime.or_le_of_inf_le {P I J : MulHyperideal G} (hP : P.IsPrime) (h : I ⊓ J ≤ P) :
    I ≤ P ∨ J ≤ P := hP.or_le_of_mul_le (mul_le_inf.trans h)

theorem not_isPrime_top : ¬ (⊤ : MulHyperideal G).IsPrime := fun h ↦ h.ne_top rfl

end PrimeNonUnital

section PrimeUnital
variable {G : Type*} [AddCommGroup G] [One G] [MulHyperring G]

theorem IsPrime.one_not_mem {P : MulHyperideal G} (hP : P.IsPrime) : (1 : G) ∉ P :=
  ne_top_iff_one_not_mem.mp hP.ne_top

/-- Every maximal hyperideal of a unital multiplicative hyperring is prime. -/
theorem IsMaximal.isPrime {M : MulHyperideal G} (hM : M.IsMaximal) : M.IsPrime := by
  refine ⟨hM.ne_top, fun I J hIJ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hI, hJ⟩
  have hMI : M ⊔ I = ⊤ :=
    hM.eq_top_of_lt (lt_of_le_not_ge le_sup_left fun hle ↦ hI (le_sup_right.trans hle))
  have hMJ : M ⊔ J = ⊤ :=
    hM.eq_top_of_lt (lt_of_le_not_ge le_sup_left fun hle ↦ hJ (le_sup_right.trans hle))
  have htop : (⊤ : MulHyperideal G) ≤ M := by
    calc
      (⊤ : MulHyperideal G) = ⊤ * ⊤ := (top_mul ⊤).symm
      _ = (M ⊔ I) * (M ⊔ J) := by rw [hMI, hMJ]
      _ = (M * M ⊔ M * J) ⊔ (I * M ⊔ I * J) := by rw [sup_mul, mul_sup, mul_sup]
      _ ≤ M := sup_le (sup_le mul_le_left mul_le_left) (sup_le mul_le_right hIJ)
  exact hM.ne_top (top_unique htop)

/-- Finite hyperideal-product characterization of primality: if `L.prod ≤ P`, some factor in `L` is
contained in `P`. -/
theorem IsPrime.exists_le_of_list_prod_le {P : MulHyperideal G} (hP : P.IsPrime)
    {L : List (MulHyperideal G)} (h : L.prod ≤ P) : ∃ I ∈ L, I ≤ P := by
  induction L with
  | nil =>
    rw [List.prod_nil, one_eq_top] at h
    exact (hP.ne_top (top_unique h)).elim
  | cons I xs ih =>
    rw [List.prod_cons] at h
    rcases hP.or_le_of_mul_le h with hIP | hxs
    · exact ⟨I, List.mem_cons_self, hIP⟩
    · rcases ih hxs with ⟨J, hJ, hJP⟩
      exact ⟨J, List.mem_cons_of_mem I hJ, hJP⟩

/-- Hyperideal power absorption into a prime hyperideal: `I ^ n ≤ P → I ≤ P`. -/
theorem IsPrime.le_of_pow_le {P I : MulHyperideal G} (hP : P.IsPrime) {n : ℕ} (h : I ^ n ≤ P) :
    I ≤ P := by
  rw [← List.prod_replicate] at h
  rcases hP.exists_le_of_list_prod_le h with ⟨J, hJ, hJP⟩
  rwa [List.eq_of_mem_replicate hJ] at hJP

end PrimeUnital

section PrimeProd
variable {G₁ G₂ : Type*} [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [MulHyperring G₂]

@[simp] theorem map_fst_prod (I₁ : MulHyperideal G₁) (I₂ : MulHyperideal G₂) :
    map MulHyperringHom.fst (I₁.prod I₂) = I₁ :=
  congrArg _root_.Prod.fst (prodOrderIso.left_inv (I₁, I₂))

@[simp] theorem map_snd_prod (I₁ : MulHyperideal G₁) (I₂ : MulHyperideal G₂) :
    map MulHyperringHom.snd (I₁.prod I₂) = I₂ :=
  congrArg _root_.Prod.snd (prodOrderIso.left_inv (I₁, I₂))

@[simp] theorem top_prod_top :
    (⊤ : MulHyperideal G₁).prod (⊤ : MulHyperideal G₂) = ⊤ := prodOrderIso.map_top

@[simp] theorem prod_eq_top_iff {I₁ : MulHyperideal G₁} {I₂ : MulHyperideal G₂} :
    I₁.prod I₂ = ⊤ ↔ I₁ = ⊤ ∧ I₂ = ⊤ := by
  rw [← top_prod_top]
  exact ⟨fun h ↦ _root_.Prod.mk.inj (prodOrderIso.injective h), fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

/-- Multiplication of product hyperideals factors coordinatewise on `G₁ × G₂`. -/
@[simp] theorem prod_mul_prod (I₁ J₁ : MulHyperideal G₁) (I₂ J₂ : MulHyperideal G₂) :
    (I₁.prod I₂) * (J₁.prod J₂) = (I₁ * J₁).prod (I₂ * J₂) := by
  let M := (I₁.prod I₂) * (J₁.prod J₂)
  have hM : M = (map MulHyperringHom.fst M).prod (map MulHyperringHom.snd M) :=
    (prodOrderIso.right_inv M).symm
  have h₁ : map MulHyperringHom.fst M = I₁ * J₁ := by
    rw [map_mul_of_surjective MulHyperringHom.fst_surjective, map_fst_prod, map_fst_prod]
  have h₂ : map MulHyperringHom.snd M = I₂ * J₂ := by
    rw [map_mul_of_surjective MulHyperringHom.snd_surjective, map_snd_prod, map_snd_prod]
  exact hM.trans (by rw [h₁, h₂])

/-- Classification of prime hyperideals of a direct product `G₁ × G₂`: `I₁.prod I₂` is prime if and
only if either `I₁` is prime and `I₂ = ⊤`, or `I₁ = ⊤` and `I₂` is prime. -/
theorem isPrime_prod_iff {I₁ : MulHyperideal G₁} {I₂ : MulHyperideal G₂} :
    (I₁.prod I₂).IsPrime ↔ (I₁.IsPrime ∧ I₂ = ⊤) ∨ (I₁ = ⊤ ∧ I₂.IsPrime) := by
  have hle_iff : ∀ (A₁ B₁ : MulHyperideal G₁) (A₂ B₂ : MulHyperideal G₂),
      A₁.prod A₂ ≤ B₁.prod B₂ ↔ A₁ ≤ B₁ ∧ A₂ ≤ B₂ := fun A₁ B₁ A₂ B₂ ↦
    prodOrderIso.map_rel_iff (a := (A₁, A₂)) (b := (B₁, B₂))
  constructor
  · intro hP
    have hsplit : (I₁.prod ⊤) * ((⊤ : MulHyperideal G₁).prod I₂) ≤ I₁.prod I₂ := by
      rw [prod_mul_prod, mul_top, top_mul]
    rcases hP.or_le_of_mul_le hsplit with h₁ | h₂
    · have hI₂ : I₂ = ⊤ := top_unique ((hle_iff I₁ I₁ ⊤ I₂).mp h₁).2
      refine .inl ⟨⟨fun hI₁ ↦ hP.ne_top (prod_eq_top_iff.mpr ⟨hI₁, hI₂⟩), fun J₁ K₁ hJK ↦ ?_⟩, hI₂⟩
      have hprod : (J₁.prod ⊤) * (K₁.prod ⊤) ≤ I₁.prod I₂ := by
        rw [prod_mul_prod, top_mul, hI₂, hle_iff]
        exact ⟨hJK, le_rfl⟩
      rcases hP.or_le_of_mul_le hprod with hJ | hK
      · exact .inl ((hle_iff J₁ I₁ ⊤ I₂).mp hJ).1
      · exact .inr ((hle_iff K₁ I₁ ⊤ I₂).mp hK).1
    · have hI₁ : I₁ = ⊤ := top_unique ((hle_iff ⊤ I₁ I₂ I₂).mp h₂).1
      refine .inr ⟨hI₁, ⟨fun hI₂ ↦ hP.ne_top (prod_eq_top_iff.mpr ⟨hI₁, hI₂⟩), fun J₂ K₂ hJK ↦ ?_⟩⟩
      have hprod : ((⊤ : MulHyperideal G₁).prod J₂) * ((⊤ : MulHyperideal G₁).prod K₂) ≤
          I₁.prod I₂ := by
        rw [prod_mul_prod, top_mul, hI₁, hle_iff]
        exact ⟨le_rfl, hJK⟩
      rcases hP.or_le_of_mul_le hprod with hJ | hK
      · exact .inl ((hle_iff ⊤ I₁ J₂ I₂).mp hJ).2
      · exact .inr ((hle_iff ⊤ I₁ K₂ I₂).mp hK).2
  · rintro (⟨hP₁, rfl⟩ | ⟨rfl, hP₂⟩)
    · refine ⟨fun htop ↦ hP₁.ne_top (prod_eq_top_iff.mp htop).1, fun J K hJK ↦ ?_⟩
      obtain ⟨⟨J₁, J₂⟩, rfl⟩ := prodOrderIso.surjective J
      obtain ⟨⟨K₁, K₂⟩, rfl⟩ := prodOrderIso.surjective K
      change (J₁.prod J₂) * (K₁.prod K₂) ≤ I₁.prod ⊤ at hJK
      rw [prod_mul_prod, hle_iff] at hJK
      rcases hP₁.or_le_of_mul_le hJK.1 with hJ₁ | hK₁
      · exact .inl ((hle_iff J₁ I₁ J₂ ⊤).mpr ⟨hJ₁, le_top⟩)
      · exact .inr ((hle_iff K₁ I₁ K₂ ⊤).mpr ⟨hK₁, le_top⟩)
    · refine ⟨fun htop ↦ hP₂.ne_top (prod_eq_top_iff.mp htop).2, fun J K hJK ↦ ?_⟩
      obtain ⟨⟨J₁, J₂⟩, rfl⟩ := prodOrderIso.surjective J
      obtain ⟨⟨K₁, K₂⟩, rfl⟩ := prodOrderIso.surjective K
      change (J₁.prod J₂) * (K₁.prod K₂) ≤ (⊤ : MulHyperideal G₁).prod I₂ at hJK
      rw [prod_mul_prod, hle_iff] at hJK
      rcases hP₂.or_le_of_mul_le hJK.2 with hJ₂ | hK₂
      · exact .inl ((hle_iff J₁ ⊤ J₂ I₂).mpr ⟨le_top, hJ₂⟩)
      · exact .inr ((hle_iff K₁ ⊤ K₂ I₂).mpr ⟨le_top, hK₂⟩)

end PrimeProd

section PrimeComm
variable {G G₁ G₂ : Type*} [AddCommGroup G] [One G] [CommMulHyperring G]
  [AddCommGroup G₁] [One G₁] [CommMulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [CommMulHyperring G₂]

/-- Elementwise characterization of prime hyperideals in a `CommMulHyperring`: `P` is prime if and
only if `P ≠ ⊤` and `hmul x y ⊆ P → x ∈ P ∨ y ∈ P` for all `x, y : G`. -/
theorem isPrime_iff_hmul {P : MulHyperideal G} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃x y : G⦄, HyperMul.hmul x y ⊆ (P : Set G) → x ∈ P ∨ y ∈ P := by
  rw [isPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h I J hIJ ↦ ?_⟩
  · rw [← span_singleton_le_iff_mem, ← span_singleton_le_iff_mem]
    exact h (span_singleton_mul_span_singleton_le_iff.mpr hxy)
  · by_cases hIP : I ≤ P
    · exact .inl hIP
    · refine .inr fun y hy ↦ ?_
      rcases Set.not_subset.mp hIP with ⟨x, hxI, hxP⟩
      have hsub : HyperMul.hmul x y ⊆ (P : Set G) :=
        (hmul_subset_mul hxI hy).trans hIJ
      exact (h hsub).resolve_left hxP

theorem IsPrime.mem_or_mem {P : MulHyperideal G} (hP : P.IsPrime) {x y : G}
    (h : HyperMul.hmul x y ⊆ (P : Set G)) : x ∈ P ∨ y ∈ P :=
  (isPrime_iff_hmul.mp hP).2 h

theorem IsPrime.of_hmul {P : MulHyperideal G} (hne : P ≠ ⊤)
    (hmul : ∀ ⦃x y : G⦄, HyperMul.hmul x y ⊆ (P : Set G) → x ∈ P ∨ y ∈ P) : P.IsPrime :=
  isPrime_iff_hmul.mpr ⟨hne, hmul⟩

/-- Setwise product absorption into a prime hyperideal: `hmulSet A B ⊆ P → A ⊆ P ∨ B ⊆ P`. -/
theorem IsPrime.subset_or_subset_of_hmulSet_subset {P : MulHyperideal G} (hP : P.IsPrime)
    {A B : Set G} (h : hmulSet A B ⊆ (P : Set G)) : A ⊆ (P : Set G) ∨ B ⊆ (P : Set G) := by
  by_cases hA : A ⊆ (P : Set G)
  · exact .inl hA
  · refine .inr fun b hb ↦ ?_
    rcases Set.not_subset.mp hA with ⟨a, haA, haP⟩
    exact (hP.mem_or_mem ((hmul_subset_hmulSet haA hb).trans h)).resolve_left haP

/-- Finite-list hyperproduct characterization of prime hyperideals: if `hmulList1 a l ⊆ P`, then
`a ∈ P` or some `b ∈ l` belongs to `P`. -/
theorem IsPrime.exists_mem_of_hmulList1_subset {P : MulHyperideal G} (hP : P.IsPrime)
    {a : G} {l : List G} (h : hmulList1 a l ⊆ (P : Set G)) : a ∈ P ∨ ∃ b ∈ l, b ∈ P := by
  induction l generalizing a with
  | nil =>
    rw [hmulList1_nil, Set.singleton_subset_iff] at h
    exact .inl h
  | cons b xs ih =>
    rw [hmulList1_cons, ← hmulSet_singleton_left] at h
    rcases hP.subset_or_subset_of_hmulSet_subset h with ha | hxs
    · exact .inl (Set.singleton_subset_iff.mp ha)
    · rcases ih hxs with hb | ⟨c, hc, hcP⟩
      · exact .inr ⟨b, List.mem_cons_self, hb⟩
      · exact .inr ⟨c, List.mem_cons_of_mem b hc, hcP⟩

/-- Hyperpower absorption into a prime hyperideal: `hpow x n ⊆ P → x ∈ P` for all `n : ℕ`. -/
theorem IsPrime.mem_of_hpow_subset {P : MulHyperideal G} (hP : P.IsPrime) {x : G} {n : ℕ}
    (h : hpow x n ⊆ (P : Set G)) : x ∈ P := by
  cases n with
  | zero =>
    rw [hpow_zero, Set.singleton_subset_iff] at h
    exact (hP.one_not_mem h).elim
  | succ k =>
    rw [← hmulList1_replicate] at h
    rcases hP.exists_mem_of_hmulList1_subset h with hx | ⟨b, hb, hbP⟩
    · exact hx
    · rwa [List.eq_of_mem_replicate hb] at hbP

/-- Positive hyperpower equivalence for prime hyperideals: for `0 < n`, `hpow x n ⊆ P ↔ x ∈ P`. -/
theorem IsPrime.hpow_subset_iff {P : MulHyperideal G} (hP : P.IsPrime) {x : G} {n : ℕ}
    (hn : 0 < n) : hpow x n ⊆ (P : Set G) ↔ x ∈ P :=
  ⟨hP.mem_of_hpow_subset, fun hx ↦ P.hpow_subset hx hn⟩

/-- A hyperideal `P` of a `CommMulHyperring` is prime if and only if its complement `(P : Set G)ᶜ`
is a multiplicatively closed subset. -/
theorem isMulClosedSubset_compl_iff_isPrime {P : MulHyperideal G} :
    IsMulClosedSubset (P : Set G)ᶜ ↔ P.IsPrime := by
  rw [isMulClosedSubset_iff, isPrime_iff_hmul, Set.mem_compl_iff, SetLike.mem_coe,
    ne_top_iff_one_not_mem]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases h hnot.1 hnot.2 with ⟨z, hz, hzP⟩
    exact hzP (hxy hz)
  · by_contra hempty
    have hsub : HyperMul.hmul x y ⊆ (P : Set G) := fun z hz ↦ by
      by_contra hzP
      exact hempty ⟨z, hz, hzP⟩
    exact (h hsub).elim hx hy

/-- Preimage of a prime hyperideal under any good homomorphism `MulHyperringHom` is prime. -/
theorem IsPrime.comap (η : MulHyperringHom G₁ G₂) {P₂ : MulHyperideal G₂} (hP₂ : P₂.IsPrime) :
    (MulHyperideal.comap η P₂).IsPrime := by
  refine IsPrime.of_hmul (ne_top_iff_one_not_mem.mpr ?_) fun x y hxy ↦ ?_
  · rw [mem_comap, η.map_one]; exact hP₂.one_not_mem
  · have hsub : HyperMul.hmul (η x) (η y) ⊆ (P₂ : Set G₂) := by
      rw [← η.image_hmul]
      rintro _ ⟨z, hz, rfl⟩
      exact mem_comap.mp (hxy hz)
    exact hP₂.mem_or_mem hsub

/-- Along a surjective good homomorphism `η` with `η.addKer ≤ P₁.toAddSubgroup`, `map η P₁` is
prime if and only if `P₁` is prime. -/
theorem map_isPrime_iff_of_surjective {η : MulHyperringHom G₁ G₂} (hη : Function.Surjective η)
    {P₁ : MulHyperideal G₁} (hker : η.addKer ≤ P₁.toAddSubgroup) :
    (map η P₁).IsPrime ↔ P₁.IsPrime := by
  refine ⟨fun hmap ↦ ?_, fun hP₁ ↦ IsPrime.of_hmul ?_ fun x₂ y₂ hxy ↦ ?_⟩
  · rw [← comap_map_of_addKer_le hη hker]
    exact hmap.comap η
  · rw [ne_top_iff_one_not_mem]
    intro h1
    have hmem : (1 : G₁) ∈ comap η (map η P₁) := by
      rw [mem_comap, η.map_one]; exact h1
    rw [comap_map_of_addKer_le hη hker] at hmem
    exact hP₁.one_not_mem hmem
  · obtain ⟨x₁, rfl⟩ := hη x₂
    obtain ⟨y₁, rfl⟩ := hη y₂
    have hsub : HyperMul.hmul x₁ y₁ ⊆ (P₁ : Set G₁) := by
      rw [← comap_map_of_addKer_le hη hker]
      intro z hz
      rw [SetLike.mem_coe, mem_comap]
      exact hxy (η.image_hmul x₁ y₁ ▸ ⟨z, hz, rfl⟩)
    rcases hP₁.mem_or_mem hsub with hx₁ | hy₁
    · exact .inl ((mem_map_of_surjective hη).mpr ⟨x₁, hx₁, rfl⟩)
    · exact .inr ((mem_map_of_surjective hη).mpr ⟨y₁, hy₁, rfl⟩)

end PrimeComm

/-! ### Section 3: Prime Radical `radical`, Radical Calculus, and Primary Hyperideals -/

section RadicalNonUnital
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]

/-- Prime radical `rad(A) = sInf {P | A ≤ P ∧ P.IsPrime}` of a hyperideal `A`. When no prime
hyperideal contains `A`, the infimum over `∅` equals `⊤` (carrier `Set.univ`). -/
@[expose] def radical (A : MulHyperideal G) : MulHyperideal G :=
  sInf {P : MulHyperideal G | A ≤ P ∧ P.IsPrime}

lemma radical_def (A : MulHyperideal G) :
    A.radical = sInf {P : MulHyperideal G | A ≤ P ∧ P.IsPrime} := rfl

theorem mem_radical_iff {A : MulHyperideal G} {x : G} :
    x ∈ A.radical ↔ ∀ P : MulHyperideal G, A ≤ P → P.IsPrime → x ∈ P := by
  rw [radical_def, mem_sInf]
  exact ⟨fun h P hAP hP ↦ h P ⟨hAP, hP⟩, fun h P ⟨hAP, hP⟩ ↦ h P hAP hP⟩

theorem le_radical (A : MulHyperideal G) : A ≤ A.radical :=
  le_sInf fun _ hP ↦ hP.1

theorem radical_le_of_isPrime {A P : MulHyperideal G} (hAP : A ≤ P) (hP : P.IsPrime) :
    A.radical ≤ P := sInf_le ⟨hAP, hP⟩

theorem radical_mono {A B : MulHyperideal G} (h : A ≤ B) : A.radical ≤ B.radical :=
  le_sInf fun _ ⟨hBP, hP⟩ ↦ radical_le_of_isPrime (h.trans hBP) hP

/-- Idempotence `rad(rad(A)) = rad(A)` of the prime radical. -/
@[simp] theorem radical_idem (A : MulHyperideal G) : A.radical.radical = A.radical :=
  le_antisymm (le_sInf fun _ ⟨hAP, hP⟩ ↦ radical_le_of_isPrime (radical_le_of_isPrime hAP hP) hP)
    (le_radical A.radical)

/-- Every prime hyperideal equals its own radical. -/
theorem IsPrime.radical {P : MulHyperideal G} (hP : P.IsPrime) : P.radical = P :=
  le_antisymm (radical_le_of_isPrime le_rfl hP) (le_radical P)

/-- The prime radical of `⊤` is `⊤` (`{P | ⊤ ≤ P ∧ P.IsPrime} = ∅`). -/
@[simp] theorem radical_top : (⊤ : MulHyperideal G).radical = ⊤ :=
  top_unique (le_radical ⊤)

/-- The prime radical of a hyperideal product equals the infimum of the radicals. -/
theorem radical_mul (A B : MulHyperideal G) : (A * B).radical = A.radical ⊓ B.radical := by
  refine le_antisymm (le_inf (radical_mono mul_le_left) (radical_mono mul_le_right)) ?_
  intro x hx
  rw [mem_inf] at hx
  refine mem_radical_iff.mpr fun P hABP hP ↦ ?_
  rcases hP.or_le_of_mul_le hABP with hAP | hBP
  · exact radical_le_of_isPrime hAP hP hx.1
  · exact radical_le_of_isPrime hBP hP hx.2

/-- The prime radical commutes with binary intersections: `rad(A ⊓ B) = rad(A) ⊓ rad(B)`. -/
@[simp] theorem radical_inf (A B : MulHyperideal G) :
    (A ⊓ B).radical = A.radical ⊓ B.radical :=
  le_antisymm (le_inf (radical_mono inf_le_left) (radical_mono inf_le_right))
    ((radical_mul A B).symm.le.trans (radical_mono mul_le_inf))

/-- The prime radical commutes with `Finset.inf`. -/
theorem radical_finsetInf {ι : Type*} (s : Finset ι) (f : ι → MulHyperideal G) :
    (s.inf f).radical = s.inf fun i ↦ (f i).radical := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.inf_insert, Finset.inf_insert, radical_inf, ih]

/-- The prime radical commutes with finite indexed infima `⨅ i : ι, f i`. -/
theorem radical_iInf {ι : Type*} [Finite ι] (f : ι → MulHyperideal G) :
    (⨅ i : ι, f i).radical = ⨅ i : ι, (f i).radical := by
  cases nonempty_fintype ι
  simpa only [Finset.inf_univ_eq_iInf] using radical_finsetInf Finset.univ f

end RadicalNonUnital

section RadicalUnital
variable {G G₁ G₂ : Type*} [AddCommGroup G] [One G] [MulHyperring G]
  [AddCommGroup G₁] [One G₁] [MulHyperring G₁] [AddCommGroup G₂] [One G₂] [MulHyperring G₂]

/-- In a unital `MulHyperring`, `A.radical = ⊤` holds if and only if `A = ⊤`. -/
@[simp] theorem radical_eq_top_iff {A : MulHyperideal G} : A.radical = ⊤ ↔ A = ⊤ := by
  refine ⟨fun hrad ↦ ?_, ?_⟩
  · by_contra hA
    rcases exists_le_isMaximal hA with ⟨M, hM, hAM⟩
    exact hM.ne_top (top_unique (hrad ▸ radical_le_of_isPrime hAM hM.isPrime))
  · rintro rfl
    exact radical_top

/-- Positive powers of a hyperideal have the same radical as the hyperideal itself. -/
@[simp] theorem radical_pow (A : MulHyperideal G) {n : ℕ} (hn : 0 < n) :
    (A ^ n).radical = A.radical := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k ih =>
    cases k with
    | zero => simp
    | succ d => rw [pow_succ, radical_mul, ih (Nat.succ_pos d), inf_idem]

/-- The nilradical `(⊥ : MulHyperideal G).radical` is contained in `jacobsonRadical G`. -/
theorem radical_bot_le_jacobsonRadical : (⊥ : MulHyperideal G).radical ≤ jacobsonRadical G :=
  le_sInf fun _ hM ↦ radical_le_of_isPrime bot_le hM.isPrime

/-- Direct product formula `(A₁.prod A₂).radical = A₁.radical.prod A₂.radical` for radicals. -/
@[simp] theorem radical_prod (A₁ : MulHyperideal G₁) (A₂ : MulHyperideal G₂) :
    (A₁.prod A₂).radical = A₁.radical.prod A₂.radical := by
  have hle_iff : ∀ (B₁ C₁ : MulHyperideal G₁) (B₂ C₂ : MulHyperideal G₂),
      B₁.prod B₂ ≤ C₁.prod C₂ ↔ B₁ ≤ C₁ ∧ B₂ ≤ C₂ := fun B₁ C₁ B₂ C₂ ↦
    prodOrderIso.map_rel_iff (a := (B₁, B₂)) (b := (C₁, C₂))
  ext ⟨x₁, x₂⟩
  rw [mem_prod_iff, mem_radical_iff, mem_radical_iff, mem_radical_iff]
  constructor
  · intro h
    refine ⟨fun P₁ hA₁P₁ hP₁ ↦ ?_, fun P₂ hA₂P₂ hP₂ ↦ ?_⟩
    · exact (h (P₁.prod ⊤) ((hle_iff A₁ P₁ A₂ ⊤).mpr ⟨hA₁P₁, le_top⟩)
        (isPrime_prod_iff.mpr (.inl ⟨hP₁, rfl⟩))).1
    · exact (h ((⊤ : MulHyperideal G₁).prod P₂) ((hle_iff A₁ ⊤ A₂ P₂).mpr ⟨le_top, hA₂P₂⟩)
        (isPrime_prod_iff.mpr (.inr ⟨rfl, hP₂⟩))).2
  · rintro ⟨hx₁, hx₂⟩ P hAP hP
    obtain ⟨⟨P₁, P₂⟩, rfl⟩ := prodOrderIso.surjective P
    change A₁.prod A₂ ≤ P₁.prod P₂ at hAP
    change (P₁.prod P₂).IsPrime at hP
    rw [hle_iff] at hAP
    rcases isPrime_prod_iff.mp hP with ⟨hP₁, rfl⟩ | ⟨rfl, hP₂⟩
    · exact ⟨hx₁ P₁ hAP.1 hP₁, mem_top x₂⟩
    · exact ⟨mem_top x₁, hx₂ P₂ hAP.2 hP₂⟩

/-- Carrier-level direct product formula for `radical` on `G₁ × G₂`. -/
theorem coe_radical_prod (A₁ : MulHyperideal G₁) (A₂ : MulHyperideal G₂) :
    ((A₁.prod A₂).radical : Set (G₁ × G₂)) = (A₁.radical : Set G₁) ×ˢ (A₂.radical : Set G₂) := by
  rw [radical_prod, coe_prod]

theorem prodOrderIso_symm_radical (A : MulHyperideal (G₁ × G₂)) :
    prodOrderIso.symm A.radical =
      ((prodOrderIso.symm A).1.radical, (prodOrderIso.symm A).2.radical) := by
  obtain ⟨⟨A₁, A₂⟩, rfl⟩ := prodOrderIso.surjective A
  rw [prodOrderIso.symm_apply_apply]
  change prodOrderIso.symm (A₁.prod A₂).radical = (A₁.radical, A₂.radical)
  rw [radical_prod]
  exact prodOrderIso.left_inv (A₁.radical, A₂.radical)

end RadicalUnital

section PrimaryComm
variable {G : Type*} [AddCommGroup G] [One G] [CommMulHyperring G]

/-- Every element `x : G` with `hpow x n ⊆ A` belongs to `A.radical`. -/
theorem mem_radical_of_hpow_subset {A : MulHyperideal G} {x : G} {n : ℕ}
    (h : hpow x n ⊆ (A : Set G)) : x ∈ A.radical :=
  mem_radical_iff.mpr fun _ hAP hP ↦ hP.mem_of_hpow_subset (h.trans hAP)

/-- A hyperideal `A` of a `CommMulHyperring` is primary if `A ≠ ⊤` and `hmul x y ⊆ A` implies
`x ∈ A ∨ y ∈ A.radical` for all `x, y : G`. -/
@[expose] def IsPrimary (A : MulHyperideal G) : Prop :=
  A ≠ ⊤ ∧ ∀ ⦃x y : G⦄, HyperMul.hmul x y ⊆ (A : Set G) → x ∈ A ∨ y ∈ A.radical

lemma isPrimary_def (A : MulHyperideal G) :
    A.IsPrimary =
      (A ≠ ⊤ ∧ ∀ ⦃x y : G⦄, HyperMul.hmul x y ⊆ (A : Set G) → x ∈ A ∨ y ∈ A.radical) := rfl

theorem isPrimary_iff {A : MulHyperideal G} :
    A.IsPrimary ↔
      A ≠ ⊤ ∧ ∀ ⦃x y : G⦄, HyperMul.hmul x y ⊆ (A : Set G) → x ∈ A ∨ y ∈ A.radical := Iff.rfl

theorem IsPrimary.ne_top {A : MulHyperideal G} (hA : A.IsPrimary) : A ≠ ⊤ := hA.1

theorem IsPrimary.mem_or_mem_radical {A : MulHyperideal G} (hA : A.IsPrimary) {x y : G}
    (h : HyperMul.hmul x y ⊆ (A : Set G)) : x ∈ A ∨ y ∈ A.radical := hA.2 h

/-- Every prime hyperideal of a `CommMulHyperring` is primary. -/
theorem IsPrime.isPrimary {P : MulHyperideal G} (hP : P.IsPrime) : P.IsPrimary :=
  ⟨hP.ne_top, fun _ _ h ↦ (hP.mem_or_mem h).imp id (fun hy ↦ le_radical P hy)⟩

end PrimaryComm

/-! ### Section 4: Dasgupta's Radical Theorem on `C`-Hyperideals -/

section DasguptaRadical
variable {G G₁ G₂ : Type*} [AddCommGroup G] [One G] [CommMulHyperring G]
  [AddCommGroup G₁] [One G₁] [CommMulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [CommMulHyperring G₂]

/-- Every positive setwise power `hpowSet (hmulList1 a l) n` (`0 < n`) of a nonempty finite-list
hyperproduct is itself a nonempty finite-list hyperproduct. -/
theorem exists_hmulList1_eq_hpowSet_hmulList1 (a : G) (l : List G) {n : ℕ} (hn : 0 < n) :
    ∃ (b : G) (m : List G), hpowSet (hmulList1 a l) n = hmulList1 b m := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k ih =>
    cases k with
    | zero => exact ⟨a, l, hpowSet_one (hmulList1 a l)⟩
    | succ d =>
      rcases ih (Nat.succ_pos d) with ⟨b, m, hbm⟩
      exact ⟨a, l ++ b :: m, by
        rw [hpowSet_succ_succ, hbm, ← NonUnitalMulHyperring.hmulList1_append]⟩

/-- For a `C`-hyperideal `A` and `0 < n`, if `hpowSet (hmulList1 a l) n` meets `A`, then it is
contained in `A`. -/
theorem IsCHyperideal.hpowSet_hmulList1_subset_of_inter_nonempty {A : MulHyperideal G}
    (hA : A.IsCHyperideal) {a : G} {l : List G} {n : ℕ} (hn : 0 < n)
    (h : (hpowSet (hmulList1 a l) n ∩ (A : Set G)).Nonempty) :
    hpowSet (hmulList1 a l) n ⊆ (A : Set G) := by
  rcases exists_hmulList1_eq_hpowSet_hmulList1 a l hn with ⟨b, m, hbm⟩
  rw [hbm] at h ⊢
  exact hA b m h

/-- **Dasgupta's Radical Theorem**: for any `C`-hyperideal `A` of a `CommMulHyperring G`, an element
`a : G` belongs to `A.radical` if and only if `hpow a n ⊆ A` for some positive integer `0 < n`. -/
theorem mem_radical_iff_of_isCHyperideal {A : MulHyperideal G} (hA : A.IsCHyperideal) {a : G} :
    a ∈ A.radical ↔ ∃ n : ℕ, 0 < n ∧ hpow a n ⊆ (A : Set G) := by
  refine ⟨fun ha ↦ ?_, fun ⟨n, _, hsub⟩ ↦ mem_radical_of_hpow_subset hsub⟩
  by_contra hno
  push Not at hno
  have hdisjA : ∀ n : ℕ, 0 < n → Disjoint (hpow a n) (A : Set G) := fun n hn ↦
    Set.disjoint_left.mpr fun z hza hzA ↦
      hno n hn (hA.hpow_subset_of_inter_nonempty hn ⟨z, hza, hzA⟩)
  let ℱ : Set (MulHyperideal G) :=
    {J : MulHyperideal G | A ≤ J ∧ ∀ n : ℕ, 0 < n → Disjoint (hpow a n) (J : Set G)}
  have hAℱ : A ∈ ℱ := ⟨le_rfl, hdisjA⟩
  have hchain : ∀ c ⊆ ℱ, IsChain (· ≤ ·) c → ∀ J₀ ∈ c, ∃ ub ∈ ℱ, ∀ J ∈ c, J ≤ ub := by
    intro c hcℱ hc J₀ hJ₀
    refine ⟨chainUnion c hc hJ₀, ⟨(hcℱ hJ₀).1.trans (le_chainUnion hJ₀ hJ₀), fun n hn ↦ ?_⟩,
      fun J hJ ↦ le_chainUnion hJ₀ hJ⟩
    refine Set.disjoint_left.mpr fun z hza hzU ↦ ?_
    rcases mem_chainUnion.mp hzU with ⟨J, hJc, hzJ⟩
    exact Set.disjoint_left.mp ((hcℱ hJc).2 n hn) hza hzJ
  rcases zorn_le_nonempty₀ ℱ hchain A hAℱ with ⟨P, hAP, hPmax⟩
  have hPℱ : P ∈ ℱ := hPmax.prop
  have haP : a ∉ P := by
    have hd1 := hPℱ.2 1 Nat.one_pos
    rw [hpow_one, Set.disjoint_singleton_left] at hd1
    exact hd1
  have hPne : P ≠ ⊤ := fun htop ↦ haP (htop ▸ mem_top a)
  have hPprime : P.IsPrime := by
    refine IsPrime.of_hmul hPne fun x y hxy ↦ ?_
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hxP, hyP⟩
    have hxlt : P < P ⊔ span {x} :=
      lt_of_le_not_ge le_sup_left fun hle ↦
        hxP (hle ((le_sup_right : span {x} ≤ P ⊔ span {x}) (subset_span (Set.mem_singleton x))))
    have hylt : P < P ⊔ span {y} :=
      lt_of_le_not_ge le_sup_left fun hle ↦
        hyP (hle ((le_sup_right : span {y} ≤ P ⊔ span {y}) (subset_span (Set.mem_singleton y))))
    have hxnot : P ⊔ span {x} ∉ ℱ := fun hmem ↦ hxlt.ne (hPmax.eq_of_le hmem hxlt.le)
    have hynot : P ⊔ span {y} ∉ ℱ := fun hmem ↦ hylt.ne (hPmax.eq_of_le hmem hylt.le)
    have hex₁ : ∃ m : ℕ, 0 < m ∧ ¬ Disjoint (hpow a m) ((P ⊔ span {x} : MulHyperideal G) : Set G) :=
      by
      by_contra hall; push Not at hall
      exact hxnot ⟨hAP.trans le_sup_left, hall⟩
    have hex₂ : ∃ k : ℕ, 0 < k ∧ ¬ Disjoint (hpow a k) ((P ⊔ span {y} : MulHyperideal G) : Set G) :=
      by
      by_contra hall; push Not at hall
      exact hynot ⟨hAP.trans le_sup_left, hall⟩
    rcases hex₁ with ⟨m, hm, hnd₁⟩
    rcases hex₂ with ⟨k, hk, hnd₂⟩
    rcases Set.not_disjoint_iff.mp hnd₁ with ⟨u, hum, huP⟩
    rcases Set.not_disjoint_iff.mp hnd₂ with ⟨v, hvk, hvP⟩
    rcases mem_sup.mp huP with ⟨p₁, hp₁, b₁, hb₁, rfl⟩
    rcases mem_sup.mp hvP with ⟨p₂, hp₂, b₂, hb₂, rfl⟩
    rcases NonUnitalMulHyperring.hmul_nonempty (p₁ + b₁) (p₂ + b₂) with ⟨w, hw⟩
    have hw_pow : w ∈ hpow a (m + k) := by
      rw [← MulHyperring.hpow_add hm hk]
      exact hmul_subset_hmulSet hum hvk hw
    have hw_P : w ∈ P := by
      rcases NonUnitalMulHyperring.add_hmul_subset (p₂ + b₂) p₁ b₁ hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rcases NonUnitalMulHyperring.hmul_add_subset b₁ p₂ b₂ hw₂ with ⟨w₂₁, hw₂₁, w₂₂, hw₂₂, rfl⟩
      have h₁ : w₁ ∈ P := P.hmul_right_subset (p₂ + b₂) hp₁ hw₁
      have h₂₁ : w₂₁ ∈ P := P.hmul_left_subset b₁ hp₂ hw₂₁
      have h₂₂ : w₂₂ ∈ P :=
        (span_singleton_mul_span_singleton_le_iff.mpr hxy) (hmul_subset_mul hb₁ hb₂ hw₂₂)
      exact P.add_mem h₁ (P.add_mem h₂₁ h₂₂)
    exact Set.disjoint_left.mp (hPℱ.2 (m + k) (Nat.add_pos_left hm k)) hw_pow hw_P
  exact haP (mem_radical_iff.mp ha P hAP hPprime)

/-- The prime radical `A.radical` of any `C`-hyperideal `A` in a `CommMulHyperring` is itself a
`C`-hyperideal. -/
theorem IsCHyperideal.radical {A : MulHyperideal G} (hA : A.IsCHyperideal) :
    A.radical.IsCHyperideal := by
  intro a l ⟨z, hz, hzrad⟩
  rcases (mem_radical_iff_of_isCHyperideal hA).mp hzrad with ⟨n, hn, hzn⟩
  rcases MulHyperring.hpow_nonempty z n with ⟨u, huz⟩
  have hsub : hpowSet (hmulList1 a l) n ⊆ (A : Set G) :=
    hA.hpowSet_hmulList1_subset_of_inter_nonempty hn ⟨u, hpow_subset_hpowSet hz n huz, hzn huz⟩
  intro w hw
  exact mem_radical_of_hpow_subset ((hpow_subset_hpowSet hw n).trans hsub)

/-- If `A` is a `C`-hyperideal and `hmulList1 a l ⊆ A.radical`, then some uniform positive power
`hpowSet (hmulList1 a l) n` (`0 < n`) is contained in `A`. -/
theorem exists_hpowSet_hmulList1_subset_of_subset_radical {A : MulHyperideal G}
    (hA : A.IsCHyperideal) {a : G} {l : List G} (h : hmulList1 a l ⊆ (A.radical : Set G)) :
    ∃ n : ℕ, 0 < n ∧ hpowSet (hmulList1 a l) n ⊆ (A : Set G) := by
  rcases NonUnitalMulHyperring.hmulList1_nonempty a l with ⟨z, hz⟩
  rcases (mem_radical_iff_of_isCHyperideal hA).mp (h hz) with ⟨n, hn, hzn⟩
  rcases MulHyperring.hpow_nonempty z n with ⟨u, huz⟩
  exact ⟨n, hn, hA.hpowSet_hmulList1_subset_of_inter_nonempty hn
    ⟨u, hpow_subset_hpowSet hz n huz, hzn huz⟩⟩

/-- If `A` is a `C`-hyperideal and `hmul x y ⊆ A.radical`, then `hpowSet (hmul x y) n ⊆ A` for some
`0 < n`. -/
theorem exists_hpowSet_hmul_subset_of_hmul_subset_radical {A : MulHyperideal G}
    (hA : A.IsCHyperideal) {x y : G} (h : HyperMul.hmul x y ⊆ (A.radical : Set G)) :
    ∃ n : ℕ, 0 < n ∧ hpowSet (HyperMul.hmul x y) n ⊆ (A : Set G) := by
  rw [← hmulList1_singleton] at h ⊢
  exact exists_hpowSet_hmulList1_subset_of_subset_radical hA h

/-- If `A` is a `C`-hyperideal and `hmul x y ⊆ A.radical`, then `hmulSet (hpow x n) (hpow y n) ⊆ A`
for some `0 < n`. -/
theorem exists_hmulSet_hpow_subset_of_hmul_subset_radical {A : MulHyperideal G}
    (hA : A.IsCHyperideal) {x y : G} (h : HyperMul.hmul x y ⊆ (A.radical : Set G)) :
    ∃ n : ℕ, 0 < n ∧ hmulSet (hpow x n) (hpow y n) ⊆ (A : Set G) := by
  rcases exists_hpowSet_hmul_subset_of_hmul_subset_radical hA h with ⟨n, hn, hsub⟩
  rw [CommMulHyperring.hpowSet_hmul x y hn] at hsub
  exact ⟨n, hn, hsub⟩

/-- Disjointness of a `C`-hyperideal `A` from a multiplicatively closed subset `S` is equivalent to
disjointness of `A.radical` from `S`. -/
theorem disjoint_radical_iff_of_isCHyperideal {A : MulHyperideal G} (hA : A.IsCHyperideal)
    {S : Set G} (hS : IsMulClosedSubset S) :
    Disjoint (A.radical : Set G) S ↔ Disjoint (A : Set G) S := by
  refine ⟨fun hd ↦ Disjoint.mono_left (le_radical A) hd, fun hd ↦ Set.disjoint_left.mpr ?_⟩
  intro s hsrad hsS
  rcases (mem_radical_iff_of_isCHyperideal hA).mp hsrad with ⟨n, _, hsn⟩
  rcases hS.hpow_inter_nonempty hsS n with ⟨u, hus, huS⟩
  exact Set.disjoint_left.mp hd (hsn hus) huS

/-- The radical of any primary `C`-hyperideal is prime. -/
theorem IsPrimary.isPrime_radical_of_isCHyperideal {A : MulHyperideal G} (hp : A.IsPrimary)
    (hA : A.IsCHyperideal) : A.radical.IsPrime := by
  refine IsPrime.of_hmul (fun htop ↦ hp.ne_top (radical_eq_top_iff.mp htop)) fun x y hxy ↦ ?_
  by_cases hx : x ∈ A.radical
  · exact .inl hx
  · rcases exists_hmulSet_hpow_subset_of_hmul_subset_radical hA hxy with ⟨n, hn, hsub⟩
    rcases MulHyperring.hpow_nonempty x n with ⟨u, hu⟩
    rcases MulHyperring.hpow_nonempty y n with ⟨v, hv⟩
    have huA : u ∉ A := fun huA ↦
      hx (mem_radical_of_hpow_subset (hA.hpow_subset_of_inter_nonempty hn ⟨u, hu, huA⟩))
    have hvrad : v ∈ A.radical :=
      (hp.mem_or_mem_radical ((hmul_subset_hmulSet hu hv).trans hsub)).resolve_left huA
    have hyrad : hpow y n ⊆ (A.radical : Set G) :=
      hA.radical.hpow_subset_of_inter_nonempty hn ⟨v, hv, hvrad⟩
    exact .inr (radical_idem A ▸ mem_radical_of_hpow_subset hyrad)

/-- Unconditional radical contraction inclusion `(comap η A₂).radical ≤ comap η A₂.radical`. -/
theorem le_comap_radical (η : MulHyperringHom G₁ G₂) (A₂ : MulHyperideal G₂) :
    (comap η A₂).radical ≤ comap η A₂.radical :=
  fun _ hx ↦ mem_comap.mpr <| mem_radical_iff.mpr fun P₂ hA₂P₂ hP₂ ↦
    mem_comap.mp (mem_radical_iff.mp hx (comap η P₂)
      (fun _ hy ↦ mem_comap.mpr (hA₂P₂ (mem_comap.mp hy))) (hP₂.comap η))

/-- Preimage under a good homomorphism `MulHyperringHom` commutes with `radical` on
`C`-hyperideals. -/
theorem comap_radical (η : MulHyperringHom G₁ G₂) {A₂ : MulHyperideal G₂}
    (hA₂ : A₂.IsCHyperideal) : comap η A₂.radical = (comap η A₂).radical := by
  refine le_antisymm (fun x hx ↦ ?_) (le_comap_radical η A₂)
  rcases (mem_radical_iff_of_isCHyperideal hA₂).mp (mem_comap.mp hx) with ⟨n, _, hpow_sub⟩
  rw [← η.image_hpow] at hpow_sub
  exact mem_radical_of_hpow_subset fun z hz ↦ mem_comap.mpr (hpow_sub ⟨z, hz, rfl⟩)

/-- Image of `A₁.radical` under any good homomorphism `η` lies in `(map η A₁).radical` when `A₁` is
a `C`-hyperideal. -/
theorem image_radical_subset_radical_map (η : MulHyperringHom G₁ G₂) {A₁ : MulHyperideal G₁}
    (hA₁ : A₁.IsCHyperideal) : η '' (A₁.radical : Set G₁) ⊆ ((map η A₁).radical : Set G₂) := by
  rintro _ ⟨a, ha, rfl⟩
  rcases (mem_radical_iff_of_isCHyperideal hA₁).mp ha with ⟨n, _, han⟩
  refine mem_radical_of_hpow_subset (n := n) ?_
  rw [← η.image_hpow]
  exact (Set.image_mono han).trans subset_span

theorem map_radical_le (η : MulHyperringHom G₁ G₂) {A₁ : MulHyperideal G₁}
    (hA₁ : A₁.IsCHyperideal) : map η A₁.radical ≤ (map η A₁).radical :=
  span_le.mpr (image_radical_subset_radical_map η hA₁)

/-- When `η : MulHyperringHom G₁ G₂` is surjective, `η.addKer ≤ A₁.toAddSubgroup`, and `A₁` is a
`C`-hyperideal, `map η A₁.radical = (map η A₁).radical`. -/
theorem map_radical_of_surjective {η : MulHyperringHom G₁ G₂} (hη : Function.Surjective η)
    {A₁ : MulHyperideal G₁} (hker : η.addKer ≤ A₁.toAddSubgroup) (hA₁ : A₁.IsCHyperideal) :
    map η A₁.radical = (map η A₁).radical := by
  have hmapC : (map η A₁).IsCHyperideal := hA₁.map_of_surjective hη hker
  have hcomap : comap η (map η A₁).radical = A₁.radical := by
    rw [comap_radical η hmapC, comap_map_of_addKer_le hη hker]
  rw [← hcomap, map_comap_of_surjective hη]

end DasguptaRadical

/-! ### Section 5: `S`-Prime and `S`-Primary Hyperideals and Prime Avoidance -/

section SPrimeAndAvoidance
variable {G : Type*} [AddCommGroup G] [One G] [CommMulHyperring G]

/-- A hyperideal `P` of a `CommMulHyperring G` is `S`-prime (for `S : Set G`) if `P` is disjoint
from `S` and there exists `t ∈ S` such that `hmul u v ⊆ P` implies `hmul t u ⊆ P ∨ hmul t v ⊆ P` for
all `u, v : G`. -/
@[expose] def IsSPrime (S : Set G) (P : MulHyperideal G) : Prop :=
  Disjoint (P : Set G) S ∧
    ∃ t ∈ S, ∀ ⦃u v : G⦄,
      HyperMul.hmul u v ⊆ (P : Set G) → HyperMul.hmul t u ⊆ (P : Set G) ∨
        HyperMul.hmul t v ⊆ (P : Set G)

lemma isSPrime_def (S : Set G) (P : MulHyperideal G) :
    P.IsSPrime S =
      (Disjoint (P : Set G) S ∧
        ∃ t ∈ S, ∀ ⦃u v : G⦄,
          HyperMul.hmul u v ⊆ (P : Set G) → HyperMul.hmul t u ⊆ (P : Set G) ∨
            HyperMul.hmul t v ⊆ (P : Set G)) := rfl

theorem isSPrime_iff {S : Set G} {P : MulHyperideal G} :
    P.IsSPrime S ↔
      Disjoint (P : Set G) S ∧
        ∃ t ∈ S, ∀ ⦃u v : G⦄,
          HyperMul.hmul u v ⊆ (P : Set G) → HyperMul.hmul t u ⊆ (P : Set G) ∨
            HyperMul.hmul t v ⊆ (P : Set G) := Iff.rfl

theorem isSPrime_iff_inter_eq_empty {S : Set G} {P : MulHyperideal G} :
    P.IsSPrime S ↔
      (P : Set G) ∩ S = ∅ ∧
        ∃ t ∈ S, ∀ ⦃u v : G⦄,
          HyperMul.hmul u v ⊆ (P : Set G) → HyperMul.hmul t u ⊆ (P : Set G) ∨
            HyperMul.hmul t v ⊆ (P : Set G) := by
  rw [isSPrime_iff, Set.disjoint_iff_inter_eq_empty]

theorem IsSPrime.disjoint {S : Set G} {P : MulHyperideal G} (hP : P.IsSPrime S) :
    Disjoint (P : Set G) S := hP.1

theorem IsSPrime.inter_eq_empty {S : Set G} {P : MulHyperideal G} (hP : P.IsSPrime S) :
    (P : Set G) ∩ S = ∅ := Set.disjoint_iff_inter_eq_empty.mp hP.1

theorem IsSPrime.ne_top {S : Set G} {P : MulHyperideal G} (hP : P.IsSPrime S) : P ≠ ⊤ := by
  rcases hP.2 with ⟨t, htS, _⟩
  exact fun htop ↦ Set.disjoint_left.mp hP.1 (htop ▸ mem_top t) htS

/-- A hyperideal `A` of a `CommMulHyperring G` is `S`-primary (for `S : Set G`) if `A` is disjoint
from `S` and there exists `t ∈ S` such that `hmul u v ⊆ A` implies
`hmul t u ⊆ A ∨ hmul t v ⊆ A.radical` for all `u, v : G`. -/
@[expose] def IsSPrimary (S : Set G) (A : MulHyperideal G) : Prop :=
  Disjoint (A : Set G) S ∧
    ∃ t ∈ S, ∀ ⦃u v : G⦄,
      HyperMul.hmul u v ⊆ (A : Set G) → HyperMul.hmul t u ⊆ (A : Set G) ∨
        HyperMul.hmul t v ⊆ (A.radical : Set G)

lemma isSPrimary_def (S : Set G) (A : MulHyperideal G) :
    A.IsSPrimary S =
      (Disjoint (A : Set G) S ∧
        ∃ t ∈ S, ∀ ⦃u v : G⦄,
          HyperMul.hmul u v ⊆ (A : Set G) → HyperMul.hmul t u ⊆ (A : Set G) ∨
            HyperMul.hmul t v ⊆ (A.radical : Set G)) := rfl

theorem isSPrimary_iff {S : Set G} {A : MulHyperideal G} :
    A.IsSPrimary S ↔
      Disjoint (A : Set G) S ∧
        ∃ t ∈ S, ∀ ⦃u v : G⦄,
          HyperMul.hmul u v ⊆ (A : Set G) → HyperMul.hmul t u ⊆ (A : Set G) ∨
            HyperMul.hmul t v ⊆ (A.radical : Set G) := Iff.rfl

theorem isSPrimary_iff_inter_eq_empty {S : Set G} {A : MulHyperideal G} :
    A.IsSPrimary S ↔
      (A : Set G) ∩ S = ∅ ∧
        ∃ t ∈ S, ∀ ⦃u v : G⦄,
          HyperMul.hmul u v ⊆ (A : Set G) → HyperMul.hmul t u ⊆ (A : Set G) ∨
            HyperMul.hmul t v ⊆ (A.radical : Set G) := by
  rw [isSPrimary_iff, Set.disjoint_iff_inter_eq_empty]

theorem IsSPrimary.disjoint {S : Set G} {A : MulHyperideal G} (hA : A.IsSPrimary S) :
    Disjoint (A : Set G) S := hA.1

theorem IsSPrimary.inter_eq_empty {S : Set G} {A : MulHyperideal G} (hA : A.IsSPrimary S) :
    (A : Set G) ∩ S = ∅ := Set.disjoint_iff_inter_eq_empty.mp hA.1

theorem IsSPrimary.ne_top {S : Set G} {A : MulHyperideal G} (hA : A.IsSPrimary S) : A ≠ ⊤ := by
  rcases hA.2 with ⟨t, htS, _⟩
  exact fun htop ↦ Set.disjoint_left.mp hA.1 (htop ▸ mem_top t) htS

/-- Every `S`-prime hyperideal is `S`-primary. -/
theorem IsSPrime.isSPrimary {S : Set G} {P : MulHyperideal G} (hP : P.IsSPrime S) :
    P.IsSPrimary S := by
  rcases hP with ⟨hd, t, htS, h⟩
  exact ⟨hd, t, htS, fun u v huv ↦ (h huv).imp id fun htv ↦ htv.trans (le_radical P)⟩

/-- Every prime hyperideal disjoint from an MCS `S` is `S`-prime (associated to `1 ∈ S`). -/
theorem IsPrime.isSPrime {P : MulHyperideal G} (hP : P.IsPrime) {S : Set G}
    (hS : IsMulClosedSubset S) (hd : Disjoint (P : Set G) S) : P.IsSPrime S :=
  ⟨hd, 1, hS.one_mem, fun _ _ huv ↦
    (hP.mem_or_mem huv).imp one_hmul_subset_iff.mpr one_hmul_subset_iff.mpr⟩

/-- Every primary hyperideal disjoint from an MCS `S` is `S`-primary (associated to `1 ∈ S`). -/
theorem IsPrimary.isSPrimary {A : MulHyperideal G} (hA : A.IsPrimary) {S : Set G}
    (hS : IsMulClosedSubset S) (hd : Disjoint (A : Set G) S) : A.IsSPrimary S :=
  ⟨hd, 1, hS.one_mem, fun _ _ huv ↦
    (hA.mem_or_mem_radical huv).imp one_hmul_subset_iff.mpr one_hmul_subset_iff.mpr⟩

/-- Specialization of `IsSPrime` to `S = {1}` recovers `IsPrime`. -/
@[simp] theorem isSPrime_singleton_one_iff {P : MulHyperideal G} :
    P.IsSPrime {(1 : G)} ↔ P.IsPrime := by
  rw [isSPrime_iff, disjoint_singleton_one_right, isPrime_iff_hmul]
  refine and_congr_right fun _ ↦ ⟨fun ⟨t, ht, h⟩ x y hxy ↦ ?_, fun h ↦ ⟨1, rfl, fun u v huv ↦ ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp ht] at h
    exact (h hxy).imp one_hmul_subset_iff.mp one_hmul_subset_iff.mp
  · exact (h huv).imp one_hmul_subset_iff.mpr one_hmul_subset_iff.mpr

/-- Specialization of `IsSPrimary` to `S = {1}` recovers `IsPrimary`. -/
@[simp] theorem isSPrimary_singleton_one_iff {A : MulHyperideal G} :
    A.IsSPrimary {(1 : G)} ↔ A.IsPrimary := by
  rw [isSPrimary_iff, disjoint_singleton_one_right, isPrimary_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨t, ht, h⟩ x y hxy ↦ ?_, fun h ↦ ⟨1, rfl, fun u v huv ↦ ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp ht] at h
    exact (h hxy).imp one_hmul_subset_iff.mp one_hmul_subset_iff.mp
  · exact (h huv).imp one_hmul_subset_iff.mpr one_hmul_subset_iff.mpr

/-- If `P` is an `S`-prime hyperideal associated to `t ∈ S` for an MCS `S`, then the colon
hyperideal `P.colonElem t` is prime. -/
theorem isPrime_colonElem_of_isSPrime {S : Set G} (hS : IsMulClosedSubset S)
    {P : MulHyperideal G} (hd : Disjoint (P : Set G) S) {t : G} (ht : t ∈ S)
    (hP : ∀ ⦃u v : G⦄, HyperMul.hmul u v ⊆ (P : Set G) →
      HyperMul.hmul t u ⊆ (P : Set G) ∨ HyperMul.hmul t v ⊆ (P : Set G)) :
    (P.colonElem t).IsPrime := by
  have hne : P.colonElem t ≠ ⊤ := by
    rw [ne_eq, colonElem_eq_top_iff]
    exact fun htP ↦ Set.disjoint_left.mp hd htP ht
  refine IsPrime.of_hmul hne fun x y hxy ↦ ?_
  by_cases hx : x ∈ P.colonElem t
  · exact .inl hx
  · refine .inr (mem_colonElem_iff.mpr ?_)
    have hnot_tx : ¬ HyperMul.hmul t x ⊆ (P : Set G) := by
      rw [mem_colonElem_iff, CommMulHyperring.hmul_comm] at hx
      exact hx
    have htriple : hmulLeft x (HyperMul.hmul t y) ⊆ (P : Set G) := by
      rintro w hw
      rcases mem_hmulLeft_iff.mp hw with ⟨u, hu, hwu⟩
      have hw1 : w ∈ hmulLeft x (HyperMul.hmul y t) := by
        rw [CommMulHyperring.hmul_comm y t]
        exact mem_hmulLeft_iff.mpr ⟨u, hu, hwu⟩
      rw [← NonUnitalMulHyperring.hmul_assoc] at hw1
      rcases mem_hmulRight_iff.mp hw1 with ⟨z, hz, hwz⟩
      exact mem_colonElem_iff.mp (hxy hz) hwz
    have htty : hmulSet (HyperMul.hmul t t) {y} ⊆ (P : Set G) := by
      rw [← NonUnitalMulHyperring.hmulLeft_hmulLeft]
      rintro w hw
      rcases mem_hmulLeft_iff.mp hw with ⟨z, hz, hwz⟩
      rw [hmulLeft_singleton] at hz
      have hxz : HyperMul.hmul x z ⊆ (P : Set G) := fun q hq ↦
        htriple (mem_hmulLeft_iff.mpr ⟨z, hz, hq⟩)
      exact ((hP hxz).resolve_left hnot_tx) hwz
    rcases hS.hmul_inter_nonempty ht ht with ⟨s, hstt, hsS⟩
    have hsy : HyperMul.hmul s y ⊆ (P : Set G) :=
      (hmul_subset_hmulSet hstt (Set.mem_singleton y)).trans htty
    rcases hP hsy with hts | hty
    · rcases hS.hmul_inter_nonempty ht hsS with ⟨r, hrts, hrS⟩
      exact (Set.disjoint_left.mp hd (hts hrts) hrS).elim
    · rwa [CommMulHyperring.hmul_comm]

/-- **Ghiasvand–Farzalipour Colon-Prime Characterization**: for an MCS `S` and a hyperideal `P`
disjoint from `S`, `P` is `S`-prime if and only if `(P.colonElem t).IsPrime` for some `t ∈ S`. -/
theorem isSPrime_iff_exists_isPrime_colonElem {S : Set G} (hS : IsMulClosedSubset S)
    {P : MulHyperideal G} (hd : Disjoint (P : Set G) S) :
    P.IsSPrime S ↔ ∃ t ∈ S, (P.colonElem t).IsPrime := by
  refine ⟨fun ⟨_, t, ht, hP⟩ ↦ ⟨t, ht, isPrime_colonElem_of_isSPrime hS hd ht hP⟩,
    fun ⟨t, ht, hprime⟩ ↦ ⟨hd, t, ht, fun u v huv ↦ ?_⟩⟩
  have huv' : HyperMul.hmul u v ⊆ (P.colonElem t : Set G) :=
    huv.trans (P.self_le_colonElem t)
  rcases hprime.mem_or_mem huv' with hu | hv
  · rw [mem_colonElem_iff, CommMulHyperring.hmul_comm] at hu
    exact .inl hu
  · rw [mem_colonElem_iff, CommMulHyperring.hmul_comm] at hv
    exact .inr hv

theorem isSPrime_iff_disjoint_and_exists_isPrime_colonElem {S : Set G} (hS : IsMulClosedSubset S)
    {P : MulHyperideal G} :
    P.IsSPrime S ↔ Disjoint (P : Set G) S ∧ ∃ t ∈ S, (P.colonElem t).IsPrime :=
  ⟨fun hP ↦ ⟨hP.disjoint, (isSPrime_iff_exists_isPrime_colonElem hS hP.disjoint).mp hP⟩,
   fun ⟨hd, hex⟩ ↦ (isSPrime_iff_exists_isPrime_colonElem hS hd).mpr hex⟩

/-- `k`-fold hyperideal-product characterization of `S`-prime hyperideals: if `P.IsSPrime S` for an
MCS `S`, there is a uniform `t ∈ S` such that whenever `L.prod ≤ P`, some `I ∈ L` satisfies
`hmulLeft t I ⊆ P`. -/
theorem IsSPrime.exists_hmulLeft_subset_of_list_prod_le {S : Set G} (hS : IsMulClosedSubset S)
    {P : MulHyperideal G} (hP : P.IsSPrime S) :
    ∃ t ∈ S, ∀ L : List (MulHyperideal G), L.prod ≤ P →
      ∃ I ∈ L, hmulLeft t (I : Set G) ⊆ (P : Set G) := by
  rcases (isSPrime_iff_exists_isPrime_colonElem hS hP.disjoint).mp hP with ⟨t, ht, hprime⟩
  refine ⟨t, ht, fun L hL ↦ ?_⟩
  rcases hprime.exists_le_of_list_prod_le (hL.trans (P.self_le_colonElem t)) with ⟨I, hIL, hIP⟩
  refine ⟨I, hIL, fun w hw ↦ ?_⟩
  rcases mem_hmulLeft_iff.mp hw with ⟨x, hxI, hwx⟩
  exact mem_colonElem_iff.mp (hIP hxI) (CommMulHyperring.hmul_comm t x ▸ hwx)

/-- `k`-fold elementwise hyperproduct characterization of `S`-prime hyperideals: if `P.IsSPrime S`
for an MCS `S`, there is a uniform `t ∈ S` such that whenever `hmulList1 a l ⊆ P`, either
`hmul t a ⊆ P` or `hmul t b ⊆ P` for some `b ∈ l`. -/
theorem IsSPrime.exists_hmul_subset_of_hmulList1_subset {S : Set G} (hS : IsMulClosedSubset S)
    {P : MulHyperideal G} (hP : P.IsSPrime S) :
    ∃ t ∈ S, ∀ (a : G) (l : List G), hmulList1 a l ⊆ (P : Set G) →
      HyperMul.hmul t a ⊆ (P : Set G) ∨ ∃ b ∈ l, HyperMul.hmul t b ⊆ (P : Set G) := by
  rcases (isSPrime_iff_exists_isPrime_colonElem hS hP.disjoint).mp hP with ⟨t, ht, hprime⟩
  refine ⟨t, ht, fun a l hal ↦ ?_⟩
  rcases hprime.exists_mem_of_hmulList1_subset (hal.trans (P.self_le_colonElem t)) with
    ha | ⟨b, hbl, hb⟩
  · rw [mem_colonElem_iff, CommMulHyperring.hmul_comm] at ha
    exact .inl ha
  · rw [mem_colonElem_iff, CommMulHyperring.hmul_comm] at hb
    exact .inr ⟨b, hbl, hb⟩

/-- Sharp `Finset` Prime Avoidance Lemma for multiplicative hyperrings (allowing up to two
non-prime exceptions `a, b`): if `I ⊆ ⋃ i ∈ s, P i` and `P i` is prime for all `i ∈ s \ {a, b}`,
then `I ≤ P j` for some `j ∈ s`. -/
theorem exists_le_of_subset_biUnion_prime_except_two {ι : Type*} (s : Finset ι)
    {P : ι → MulHyperideal G} (a b : ι) (hP : ∀ i ∈ s, i ≠ a → i ≠ b → (P i).IsPrime)
    {I : MulHyperideal G} (hI : (I : Set G) ⊆ ⋃ i ∈ s, (P i : Set G)) :
    ∃ j ∈ s, I ≤ P j := by
  classical
  have key : ∀ n : ℕ, ∀ t : Finset ι, t.card = n →
      (∀ i ∈ t, i ≠ a → i ≠ b → (P i).IsPrime) →
      (I : Set G) ⊆ ⋃ i ∈ t, (P i : Set G) → ∃ j ∈ t, I ≤ P j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t hcard htP htI
      subst hcard
      rcases eq_or_ne t.card 0 with h0 | hne0
      · rw [Finset.card_eq_zero.mp h0] at htI
        exact (Set.notMem_empty 0 (by simpa using htI I.zero_mem)).elim
      rcases eq_or_ne t.card 1 with h1 | hne1
      · rcases Finset.card_eq_one.mp h1 with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_singleton_self j, fun x hx ↦ by simpa using htI hx⟩
      rcases eq_or_ne t.card 2 with h2 | hne2
      · rcases Finset.card_eq_two.mp h2 with ⟨j₁, j₂, _, rfl⟩
        by_contra hnot
        push Not at hnot
        have hj₁ : ¬ I ≤ P j₁ := hnot j₁ (Finset.mem_insert_self j₁ {j₂})
        have hj₂ : ¬ I ≤ P j₂ := hnot j₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
        rcases Set.not_subset.mp hj₁ with ⟨x₁, hx₁I, hx₁P₁⟩
        rcases Set.not_subset.mp hj₂ with ⟨x₂, hx₂I, hx₂P₂⟩
        have hmem : ∀ z ∈ I, z ∈ P j₁ ∨ z ∈ P j₂ := fun z hz ↦ by
          simpa [Finset.mem_insert, Finset.mem_singleton] using htI hz
        have hx₁P₂ : x₁ ∈ P j₂ := (hmem x₁ hx₁I).resolve_left hx₁P₁
        have hx₂P₁ : x₂ ∈ P j₁ := (hmem x₂ hx₂I).resolve_right hx₂P₂
        rcases hmem (x₁ + x₂) (I.add_mem hx₁I hx₂I) with hsum₁ | hsum₂
        · have hsub₁ : x₁ ∈ P j₁ := by
            simpa only [add_sub_cancel_right] using (P j₁).sub_mem hsum₁ hx₂P₁
          exact hx₁P₁ hsub₁
        · have hsub₂ : x₂ ∈ P j₂ := by
            simpa only [add_sub_cancel_left] using (P j₂).sub_mem hsum₂ hx₁P₂
          exact hx₂P₂ hsub₂
      · have hge3 : 3 ≤ t.card := by omega
        by_cases hex : ∃ i ∈ t, (I : Set G) ⊆ ⋃ j ∈ t.erase i, (P j : Set G)
        · rcases hex with ⟨i, hit, hsub⟩
          have hlt : (t.erase i).card < t.card := Finset.card_erase_lt_of_mem hit
          rcases ih (t.erase i).card hlt (t.erase i) rfl
            (fun j hj ↦ htP j (Finset.mem_of_mem_erase hj)) hsub with ⟨j, hje, hIJ⟩
          exact ⟨j, Finset.mem_of_mem_erase hje, hIJ⟩
        · push Not at hex
          have hex_elem : ∀ i : ι, i ∈ t →
              ∃ x ∈ I, x ∈ P i ∧ ∀ j ∈ t, j ≠ i → x ∉ P j := by
            intro i hit
            rcases Set.not_subset.mp (hex i hit) with ⟨x, hxI, hxnot⟩
            have hxU := htI hxI
            rw [Set.mem_iUnion₂] at hxU hxnot
            push Not at hxnot
            rcases hxU with ⟨k, hkt, hxk⟩
            have hki : k = i := by
              by_contra hne
              exact hxnot k (Finset.mem_erase.mpr ⟨hne, hkt⟩) hxk
            subst hki
            exact ⟨x, hxI, hxk, fun j hjt hji ↦ hxnot j (Finset.mem_erase.mpr ⟨hji, hjt⟩)⟩
          have hnot_sub_ab : ¬ t ⊆ ({a, b} : Finset ι) := by
            intro hsub
            have hcard1 : t.card ≤ ({a, b} : Finset ι).card := Finset.card_le_card hsub
            have hcard2 : ({a, b} : Finset ι).card ≤ 2 := Finset.card_le_two
            omega
          rcases Finset.not_subset.mp hnot_sub_ab with ⟨i₀, hi₀t, hi₀ab⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hi₀ab
          push Not at hi₀ab
          have hPi₀ : (P i₀).IsPrime := htP i₀ hi₀t hi₀ab.1 hi₀ab.2
          choose x hx using fun i : {i // i ∈ t} ↦ hex_elem i.1 i.2
          let u := t.erase i₀
          have hu_card : 1 ≤ u.card := by
            have hcard_u : u.card = t.card - 1 := Finset.card_erase_of_mem hi₀t
            omega
          have hu_ne : u.toList ≠ [] := by
            intro hnil
            have hlen : u.toList.length = 0 := congrArg List.length hnil
            rw [Finset.length_toList] at hlen
            omega
          cases hlist : u.toList with
          | nil => exact (hu_ne hlist).elim
          | cons i₁ rest =>
            have hmem_u : ∀ j ∈ i₁ :: rest, j ∈ u := fun j hj ↦ by
              rw [← hlist, Finset.mem_toList] at hj; exact hj
            have hi₁t : i₁ ∈ t := Finset.mem_of_mem_erase (hmem_u i₁ List.mem_cons_self)
            let restVals : List G := rest.attach.map fun j ↦
              x ⟨j.1, Finset.mem_of_mem_erase (hmem_u j.1 (List.mem_cons_of_mem i₁ j.2))⟩
            let Z : Set G := hmulList1 (x ⟨i₁, hi₁t⟩) restVals
            have hZI : Z ⊆ (I : Set G) := I.hmulList1_subset_of_mem (.inl (hx ⟨i₁, hi₁t⟩).1)
            have hZ_mem_other : ∀ j ∈ t, j ≠ i₀ → Z ⊆ (P j : Set G) := by
              intro j hjt hji₀
              have hju : j ∈ u := Finset.mem_erase.mpr ⟨hji₀, hjt⟩
              have hjl : j ∈ i₁ :: rest := by rw [← hlist, Finset.mem_toList]; exact hju
              rcases List.mem_cons.mp hjl with rfl | hjrest
              · exact (P j).hmulList1_subset_of_mem (.inl (hx ⟨j, hi₁t⟩).2.1)
              · refine (P j).hmulList1_subset_of_mem (.inr ⟨x ⟨j, hjt⟩, ?_, (hx ⟨j, hjt⟩).2.1⟩)
                exact List.mem_map.mpr ⟨⟨j, hjrest⟩, List.mem_attach rest ⟨j, hjrest⟩, rfl⟩
            have hZ_not_i₀ : ¬ Z ⊆ (P i₀ : Set G) := by
              intro hZsub
              rcases hPi₀.exists_mem_of_hmulList1_subset hZsub with hi₁_in | ⟨y, hy, hy_in⟩
              · have hne : i₀ ≠ i₁ := (Finset.mem_erase.mp (hmem_u i₁ List.mem_cons_self)).1.symm
                exact (hx ⟨i₁, hi₁t⟩).2.2 i₀ hi₀t hne hi₁_in
              · rcases List.mem_map.mp hy with ⟨⟨j, hjrest⟩, _, rfl⟩
                have hju : j ∈ u := hmem_u j (List.mem_cons_of_mem i₁ hjrest)
                have hne : i₀ ≠ j := (Finset.mem_erase.mp hju).1.symm
                exact (hx ⟨j, Finset.mem_of_mem_erase hju⟩).2.2 i₀ hi₀t hne hy_in
            rcases Set.not_subset.mp hZ_not_i₀ with ⟨z, hzZ, hzPi₀⟩
            have hzI : z ∈ I := hZI hzZ
            have hwU := htI (I.add_mem (hx ⟨i₀, hi₀t⟩).1 hzI)
            rw [Set.mem_iUnion₂] at hwU
            rcases hwU with ⟨j, hjt, hwj⟩
            by_cases hji₀ : j = i₀
            · subst hji₀
              have hsub_z : z ∈ P j := by
                simpa only [add_sub_cancel_left] using (P j).sub_mem hwj (hx ⟨j, hi₀t⟩).2.1
              exact (hzPi₀ hsub_z).elim
            · have hzj : z ∈ P j := hZ_mem_other j hjt hji₀ hzZ
              have hsub_x : x ⟨i₀, hi₀t⟩ ∈ P j := by
                simpa only [add_sub_cancel_right] using (P j).sub_mem hwj hzj
              exact ((hx ⟨i₀, hi₀t⟩).2.2 j hjt hji₀ hsub_x).elim
  exact key s.card s rfl hP hI

/-- **Dasgupta's Prime Avoidance Lemma** (`Fin k` form): if a hyperideal `I` of a `CommMulHyperring`
is contained in a finite union `⋃ i : Fin k, P i` of prime hyperideals, then `I ≤ P j` for some
`j : Fin k`. -/
theorem subset_iUnion_isPrime {k : ℕ} {P : Fin k → MulHyperideal G} (hP : ∀ i, (P i).IsPrime)
    {I : MulHyperideal G} (hI : (I : Set G) ⊆ ⋃ i, (P i : Set G)) : ∃ j : Fin k, I ≤ P j := by
  cases k with
  | zero => exact (Set.notMem_empty 0 (by simpa using hI I.zero_mem)).elim
  | succ m =>
    have hU : (I : Set G) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), (P i : Set G) := by
      simpa using hI
    rcases exists_le_of_subset_biUnion_prime_except_two Finset.univ 0 0
      (fun i _ _ _ ↦ hP i) hU with ⟨j, _, hIJ⟩
    exact ⟨j, hIJ⟩

/-- **`S`-Prime Avoidance Lemma**: for an MCS `S`, if a hyperideal `I` is contained in a finite
union `⋃ i : Fin k, P i` of `S`-prime hyperideals, then there exist `j : Fin k` and `t ∈ S` such
that `hmulLeft t I ⊆ P j`. -/
theorem subset_iUnion_isSPrime {S : Set G} (hS : IsMulClosedSubset S) {k : ℕ}
    {P : Fin k → MulHyperideal G} (hP : ∀ i, (P i).IsSPrime S) {I : MulHyperideal G}
    (hI : (I : Set G) ⊆ ⋃ i, (P i : Set G)) :
    ∃ j : Fin k, ∃ t ∈ S, hmulLeft t (I : Set G) ⊆ (P j : Set G) := by
  choose t htS htPrime using fun i ↦
    (isSPrime_iff_exists_isPrime_colonElem hS (hP i).disjoint).mp (hP i)
  have hU : (I : Set G) ⊆ ⋃ i, ((P i).colonElem (t i) : Set G) :=
    hI.trans (Set.iUnion_mono fun i ↦ (P i).self_le_colonElem (t i))
  rcases subset_iUnion_isPrime htPrime hU with ⟨j, hIj⟩
  refine ⟨j, t j, htS j, fun w hw ↦ ?_⟩
  rcases mem_hmulLeft_iff.mp hw with ⟨x, hxI, hwx⟩
  exact mem_colonElem_iff.mp (hIj hxI) (CommMulHyperring.hmul_comm (t j) x ▸ hwx)

end SPrimeAndAvoidance
end MulHyperideal

/-! ### Section 6: Hyperideal Order Isomorphism on `PhiMulHyper R Φ` -/

namespace PhiMulHyper
section ListProd
variable {R : Type*} [CommRing R] {Φ : Set R}

/-- Every nonempty finite-list hyperproduct in `PhiMulHyper R Φ` has values of the form
`x.val * (l.map val).prod * u` where `u` is a product of `l.length` elements of `Φ`. -/
theorem mem_hmulList1_imp_exists_mul_prod {a : PhiMulHyper R Φ} {l : List (PhiMulHyper R Φ)}
    {z : PhiMulHyper R Φ} (hz : z ∈ hmulList1 a l) :
    ∃ us : List R, (∀ u ∈ us, u ∈ Φ) ∧ z.val = a.val * (l.map val).prod * us.prod := by
  induction l generalizing a z with
  | nil =>
    rw [hmulList1_nil, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
  | cons b xs ih =>
    rw [hmulList1_cons, mem_hmulLeft_iff] at hz
    rcases hz with ⟨w, hw, hzw⟩
    rcases ih hw with ⟨us, hus, hwval⟩
    rcases mem_hmul_iff.mp hzw with ⟨c, hcΦ, hzc⟩
    refine ⟨c :: us, fun u hu ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact hcΦ
      · exact hus u hu'
    · rw [← hzc, hwval, List.map_cons, List.prod_cons, List.prod_cons]
      ring

end ListProd

section Ideals
variable {R : Type*} [CommRing R] {Φ : Set R} [HasOneMem Φ]

/-- Lift a ring ideal `I : Ideal R` to a hyperideal `{x | x.val ∈ I}` of `PhiMulHyper R Φ`. -/
@[expose] def ofIdeal (I : Ideal R) : MulHyperideal (PhiMulHyper R Φ) :=
  MulHyperideal.ofComm {x : PhiMulHyper R Φ | x.val ∈ I} I.zero_mem
    (fun ha hb ↦ I.sub_mem ha hb)
    (fun r {_} hx w hz ↦ by
      rcases mem_hmul_iff.mp hz with ⟨a, _, hza⟩
      change w.val ∈ I
      rw [← hza]
      exact I.mul_mem_left (r.val * a) hx)

@[simp, grind =] theorem mem_ofIdeal_iff {I : Ideal R} {x : PhiMulHyper R Φ} :
    x ∈ ofIdeal (Φ := Φ) I ↔ x.val ∈ I := Iff.rfl

/-- Every ring ideal `I : Ideal R` induces a hyperideal of `PhiMulHyper R Φ`, giving an order
isomorphism `Ideal R ≃o MulHyperideal (PhiMulHyper R Φ)` whenever `1 ∈ Φ`. -/
@[expose] def mulHyperidealOrderIso : Ideal R ≃o MulHyperideal (PhiMulHyper R Φ) where
  toFun := ofIdeal
  invFun J :=
    { carrier := {r : R | (⟨r⟩ : PhiMulHyper R Φ) ∈ J}
      add_mem' := fun ha hb ↦ J.add_mem ha hb
      zero_mem' := J.zero_mem
      smul_mem' := fun r x hx ↦
        J.hmul_left_subset ⟨r⟩ hx (mem_hmul_iff.mpr ⟨1, HasOneMem.one_mem, by simp⟩) }
  left_inv _ := rfl
  right_inv _ := MulHyperideal.ext fun ⟨_⟩ ↦ Iff.rfl
  map_rel_iff' := ⟨fun h r hr ↦ @h ⟨r⟩ hr, fun h _ hr ↦ h hr⟩

@[simp, grind =] theorem mem_mulHyperidealOrderIso_iff {I : Ideal R} {x : PhiMulHyper R Φ} :
    x ∈ mulHyperidealOrderIso (Φ := Φ) I ↔ x.val ∈ I := Iff.rfl

/-- If no element of `Φ` is a zero-divisor modulo `I : Ideal R` (`u ∈ Φ → r * u ∈ I → r ∈ I`),
then `mulHyperidealOrderIso I` is a `C`-hyperideal of `PhiMulHyper R Φ`. -/
theorem isCHyperideal_of_mem_of_mul_mem {I : Ideal R}
    (hΦI : ∀ u ∈ Φ, ∀ r : R, r * u ∈ I → r ∈ I) :
    (mulHyperidealOrderIso (Φ := Φ) I).IsCHyperideal := by
  have cancelProd : ∀ (us : List R), (∀ u ∈ us, u ∈ Φ) → ∀ r : R, r * us.prod ∈ I → r ∈ I := by
    intro us hus r hr
    induction us generalizing r with
    | nil => simpa using hr
    | cons u rest ih =>
      rw [List.prod_cons, ← mul_assoc] at hr
      exact hΦI u (hus u List.mem_cons_self) r
        (ih (fun v hv ↦ hus v (List.mem_cons_of_mem u hv)) (r * u) hr)
  have allMem : ∀ (a : PhiMulHyper R Φ) (l : List (PhiMulHyper R Φ)),
      a.val * (l.map val).prod ∈ I →
      hmulList1 a l ⊆ (mulHyperidealOrderIso (Φ := Φ) I : Set (PhiMulHyper R Φ)) := by
    intro a l hprod w hw
    rcases mem_hmulList1_imp_exists_mul_prod hw with ⟨vs, _, hwval⟩
    rw [SetLike.mem_coe, mem_mulHyperidealOrderIso_iff, hwval]
    exact I.mul_mem_right vs.prod hprod
  intro a l ⟨z, hz, hzI⟩
  rcases mem_hmulList1_imp_exists_mul_prod hz with ⟨us, hus, hzval⟩
  rw [SetLike.mem_coe, mem_mulHyperidealOrderIso_iff, hzval] at hzI
  exact allMem a l (cancelProd us hus (a.val * (l.map val).prod) hzI)

end Ideals
end PhiMulHyper

end PaperLib.MulHyper
