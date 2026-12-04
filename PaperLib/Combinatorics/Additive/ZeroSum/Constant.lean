module

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.GroupTheory.FiniteAbelian.Olson

import PaperLib.GroupTheory.FiniteAbelian.MaximalCyclicQuotient
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Zero-Sum Subsequences, Zero-Sum Constants, and Index-Counted Multiplicities

Foundational theory of zero-sum subsequences on multisets, general zero-sum constants
$\mathsf{s}_L(G)$, the short zero-sum constant $\eta(G)$, the Erd\H{o}s--Ginzburg--Ziv constant
$\mathsf{s}(G)$, Gao's conjecture, exact cyclic evaluations, product and splitting lower bounds,
the quotient inductive bound, strict monotonicity of $\mathsf{s}_{[j, \exp(G)]}(G)$, and
index-counted zero-sum subsequence multiplicities $\reih{k}{X}$.

## Main declarations

* **Zero-sum subsequences** (`namespace PaperLib.Multiset`):
  `PaperLib.Multiset.HasZeroSumSubseqIn`, `PaperLib.Multiset.HasZeroSumSubseq`, and their
  monotonicity, addition, and homomorphism/equivalence transfer APIs.
* **General zero-sum constants, Gao's conjecture, and universal inequalities**
  (`namespace PaperLib.AddCommGroup`): `PaperLib.AddCommGroup.zeroSumConstant`,
  `PaperLib.AddCommGroup.etaConstant`, `PaperLib.AddCommGroup.egzConstant`,
  `PaperLib.AddCommGroup.GaoConjecture`,
  `PaperLib.AddCommGroup.zeroSumConstant_Ici_one_eq_davenportConstant`, and universal
  inequalities.
* **Exact cyclic evaluations**: `PaperLib.AddCommGroup.etaConstant_zmod`,
  `PaperLib.IsAddCyclic.etaConstant_eq_card`, `PaperLib.AddCommGroup.egzConstant_zmod`,
  `PaperLib.IsAddCyclic.egzConstant_eq_two_mul_card_sub_one`, `PaperLib.IsAddCyclic.gaoConjecture`.
* **Splitting, quotient, and interval bounds**:
  `PaperLib.AddCommGroup.two_mul_davenport_sub_one_add_exp_le_eta_prod_zmod`,
  `PaperLib.AddCommGroup.two_mul_davenport_sub_one_add_two_mul_exp_sub_one_le_egz_prod_zmod`,
  `PaperLib.AddCommGroup.exists_prod_zmod_exponent_addEquiv`,
  `PaperLib.IsAddPGroup.two_mul_davenportConstant_sub_exponent_le_etaConstant`,
  `PaperLib.IsAddPGroup.two_mul_davenportConstant_sub_one_le_egzConstant`,
  `PaperLib.AddCommGroup.egzConstant_le_of_exponent_eq_mul_quotient`,
  `PaperLib.AddCommGroup.zeroSumConstant_Icc_lt_succ`,
  `PaperLib.AddCommGroup.etaConstant_add_sub_one_le_zeroSumConstant_Icc`,
  `PaperLib.AddCommGroup.zeroSumConstant_Icc_le_egzConstant_sub_exponent_add`,
  `PaperLib.AddCommGroup.zeroSumConstant_Icc_eq_of_gaoConjecture`.
* **Concrete non-vacuity and sharpness witnesses**:
  `PaperLib.AddCommGroup.etaConstant_zmod_three`, `PaperLib.AddCommGroup.egzConstant_zmod_three`,
  `PaperLib.AddCommGroup.seven_le_etaConstant_zmod_three_prod`,
  `PaperLib.AddCommGroup.nine_le_egzConstant_zmod_three_prod`.
-/

public section

namespace PaperLib

/-! ### 1. Zero-sum subsequences on `Multiset G` -/

namespace Multiset

open _root_.Multiset

section Helpers

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {T' : Multiset β}
    (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, zero_le S, map_zero f⟩
  | cons b T' ih =>
    rcases mem_map.mp (mem_of_le h (mem_cons_self b T')) with ⟨a, ha, rfl⟩
    rcases exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rcases ih ((cons_le_cons_iff _).mp (map_cons f a S₁ ▸ h)) with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, cons_le_cons a hT₁, by simp [hmap]⟩

private lemma exists_submultiset_card_eq {α : Type*} {S : Multiset α} {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ≤ S, T.card = k := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  have hkl : k ≤ l.length := by simpa using hk
  exact ⟨(l.take k : List α), coe_le.mpr ((List.take_sublist k l).subperm),
    by simp [List.length_take, Nat.min_eq_left hkl]⟩

private lemma le_add_decomp {α : Type*} {U S R : Multiset α} (h : U ≤ S + R) :
    ∃ U₁ U₂ : Multiset α, U₁ ≤ S ∧ U₂ ≤ R ∧ U = U₁ + U₂ := by
  classical
  induction U using Multiset.induction_on generalizing S R with
  | empty => exact ⟨0, 0, zero_le S, zero_le R, by simp⟩
  | cons a U ih =>
    rcases mem_add.mp (mem_of_le h (mem_cons_self a U)) with haS | haR
    · rcases exists_cons_of_mem haS with ⟨S', rfl⟩
      rcases ih ((cons_le_cons_iff a).mp (cons_add a S' R ▸ h)) with ⟨U₁, U₂, h₁, h₂, rfl⟩
      exact ⟨a ::ₘ U₁, U₂, cons_le_cons a h₁, h₂, by simp [cons_add]⟩
    · rcases exists_cons_of_mem haR with ⟨R', rfl⟩
      rcases ih ((cons_le_cons_iff a).mp (add_cons a S R' ▸ h)) with ⟨U₁, U₂, h₁, h₂, rfl⟩
      exact ⟨U₁, a ::ₘ U₂, h₁, cons_le_cons a h₂, by simp [add_cons]⟩

private lemma le_replicate_add_replicate {α : Type*} {k₁ k₂ : ℕ} {a b : α} {t : Multiset α}
    (h : t ≤ replicate k₁ a + replicate k₂ b) :
    ∃ i ≤ k₁, ∃ j ≤ k₂, t = replicate i a + replicate j b := by
  rcases le_add_decomp h with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
  rcases le_replicate_iff.mp ht₁ with ⟨i, hi, rfl⟩
  rcases le_replicate_iff.mp ht₂ with ⟨j, hj, rfl⟩
  exact ⟨i, hi, j, hj, rfl⟩

private lemma card_sum_list {α : Type*} {L : List (Multiset α)} {d : ℕ}
    (h : ∀ T ∈ L, T.card = d) : L.sum.card = L.length * d := by
  induction L with
  | nil => simp
  | cons T tl ih =>
    rw [List.sum_cons, card_add, h T List.mem_cons_self, List.length_cons, add_mul, one_mul,
      add_comm, ih fun U hU ↦ h U (List.mem_cons_of_mem T hU)]

private lemma sum_sum_list {M : Type*} [AddCommMonoid M] {L : List (Multiset M)} :
    L.sum.sum = (L.map Multiset.sum).sum := by
  induction L with
  | nil => simp
  | cons T tl ih => rw [List.sum_cons, sum_add, ih, List.map_cons, List.sum_cons]

end Helpers

section AddCommMonoid

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

/-- A multiset $S$ over an additive commutative monoid $G$ has an $L$-length zero-sum subsequence
if there exists a submultiset $T \le S$ with $|T| \in L$ and $\sum_{x \in T} x = 0$. -/
@[expose] def HasZeroSumSubseqIn (L : Set ℕ) (S : Multiset G) : Prop :=
  ∃ T ≤ S, T.card ∈ L ∧ T.sum = 0

/-- Definitional unfolding of `PaperLib.Multiset.HasZeroSumSubseqIn`. -/
theorem hasZeroSumSubseqIn_def (L : Set ℕ) (S : Multiset G) :
    HasZeroSumSubseqIn L S = ∃ T ≤ S, T.card ∈ L ∧ T.sum = 0 := rfl

/-- Equivalence characterization of `PaperLib.Multiset.HasZeroSumSubseqIn`. -/
@[grind =]
theorem hasZeroSumSubseqIn_iff {L : Set ℕ} {S : Multiset G} :
    HasZeroSumSubseqIn L S ↔ ∃ T ≤ S, T.card ∈ L ∧ T.sum = 0 := Iff.rfl

/-- Monotonicity of `HasZeroSumSubseqIn` with respect to multiset inclusion. -/
theorem HasZeroSumSubseqIn.mono {L : Set ℕ} {S₁ S₂ : Multiset G}
    (h : S₁ ≤ S₂) (hS₁ : HasZeroSumSubseqIn L S₁) : HasZeroSumSubseqIn L S₂ :=
  let ⟨T, hT, hL, hsum⟩ := hS₁; ⟨T, hT.trans h, hL, hsum⟩

/-- Monotonicity of `HasZeroSumSubseqIn` with respect to the length set `L`. -/
theorem HasZeroSumSubseqIn.mono_set {L₁ L₂ : Set ℕ} (hL : L₁ ⊆ L₂) {S : Multiset G}
    (hS : HasZeroSumSubseqIn L₁ S) : HasZeroSumSubseqIn L₂ S :=
  let ⟨T, hT, hTL, hsum⟩ := hS; ⟨T, hT, hL hTL, hsum⟩

/-- Pushing forward `HasZeroSumSubseqIn` along an additive monoid homomorphism. -/
theorem HasZeroSumSubseqIn.map {L : Set ℕ} {S : Multiset G}
    (hS : HasZeroSumSubseqIn L S) (f : G →+ H) : HasZeroSumSubseqIn L (S.map f) := by
  rcases hS with ⟨T, hTS, hL, hsum⟩
  exact ⟨T.map f, map_le_map hTS, by simpa using hL,
    by rw [← _root_.map_multiset_sum f T, hsum, f.map_zero]⟩

/-- Pulling back `HasZeroSumSubseqIn` along an injective additive monoid homomorphism. -/
theorem HasZeroSumSubseqIn.of_map_injective {f : G →+ H} (hf : Function.Injective f)
    {L : Set ℕ} {S : Multiset G} (h : HasZeroSumSubseqIn L (S.map f)) :
    HasZeroSumSubseqIn L S := by
  rcases h with ⟨T', hT'S, hL, hsum⟩
  rcases exists_le_of_le_map f hT'S with ⟨T, hTS, rfl⟩
  exact ⟨T, hTS, by simpa using hL, hf (by rw [_root_.map_multiset_sum f T, hsum, f.map_zero])⟩

/-- An additive equivalence preserves `HasZeroSumSubseqIn` under `Multiset.map`. -/
@[simp]
theorem hasZeroSumSubseqIn_map_addEquiv_iff (e : G ≃+ H) {L : Set ℕ} {S : Multiset G} :
    HasZeroSumSubseqIn L (S.map e) ↔ HasZeroSumSubseqIn L S :=
  ⟨HasZeroSumSubseqIn.of_map_injective (f := e.toAddMonoidHom) e.injective,
    fun h ↦ h.map e.toAddMonoidHom⟩

/-- A multiset $S$ over an additive commutative monoid $G$ has a $k$-zero-sum subsequence if
there exists a submultiset $T \le S$ with $|T| = k$ and $\sum_{x \in T} x = 0$. -/
@[expose] def HasZeroSumSubseq (k : ℕ) (S : Multiset G) : Prop :=
  ∃ T ≤ S, T.card = k ∧ T.sum = 0

/-- Definitional unfolding of `PaperLib.Multiset.HasZeroSumSubseq`. -/
theorem hasZeroSumSubseq_def (k : ℕ) (S : Multiset G) :
    HasZeroSumSubseq k S = (∃ T ≤ S, T.card = k ∧ T.sum = 0) := rfl

/-- Equivalence characterization of `PaperLib.Multiset.HasZeroSumSubseq`. -/
@[grind =]
theorem hasZeroSumSubseq_iff {k : ℕ} {S : Multiset G} :
    HasZeroSumSubseq k S ↔ ∃ T ≤ S, T.card = k ∧ T.sum = 0 := Iff.rfl

/-- Equivalence between `HasZeroSumSubseq k` and `HasZeroSumSubseqIn {k}`. -/
theorem hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton {k : ℕ} {S : Multiset G} :
    HasZeroSumSubseq k S ↔ HasZeroSumSubseqIn {k} S := by
  simp [hasZeroSumSubseq_iff, hasZeroSumSubseqIn_iff]

/-- Every multiset admits a $0$-element zero-sum subsequence. -/
@[simp]
theorem hasZeroSumSubseq_zero (S : Multiset G) : HasZeroSumSubseq 0 S :=
  ⟨0, zero_le S, card_zero, sum_zero⟩

/-- The empty multiset admits a $k$-zero-sum subsequence iff $k = 0$. -/
@[simp]
theorem zero_hasZeroSumSubseq_iff {k : ℕ} : HasZeroSumSubseq k (0 : Multiset G) ↔ k = 0 :=
  ⟨fun ⟨_, hT, hk, _⟩ ↦ hk ▸ by simpa using hT, fun h ↦ h ▸ hasZeroSumSubseq_zero 0⟩

/-- Monotonicity of `HasZeroSumSubseq` with respect to multiset inclusion. -/
theorem HasZeroSumSubseq.mono {k : ℕ} {S₁ S₂ : Multiset G}
    (h : S₁ ≤ S₂) (hS₁ : HasZeroSumSubseq k S₁) : HasZeroSumSubseq k S₂ :=
  let ⟨T, hT, hcard, hsum⟩ := hS₁; ⟨T, hT.trans h, hcard, hsum⟩

/-- A $k$-zero-sum subsequence requires $k \le |S|$. -/
theorem HasZeroSumSubseq.le_card {k : ℕ} {S : Multiset G} (h : HasZeroSumSubseq k S) :
    k ≤ S.card :=
  let ⟨_, hTS, hk, _⟩ := h; hk ▸ card_le_card hTS

/-- Combining zero-sum subsequences across a multiset sum. -/
theorem HasZeroSumSubseq.add {k₁ k₂ : ℕ} {S T : Multiset G}
    (hS : HasZeroSumSubseq k₁ S) (hT : HasZeroSumSubseq k₂ T) :
    HasZeroSumSubseq (k₁ + k₂) (S + T) := by
  rcases hS with ⟨U, hUS, rfl, hU⟩
  rcases hT with ⟨V, hVT, rfl, hV⟩
  exact ⟨U + V, add_le_add hUS hVT, card_add U V, by rw [sum_add, hU, hV, add_zero]⟩

/-- Pushing forward `HasZeroSumSubseq` along an additive monoid homomorphism. -/
theorem HasZeroSumSubseq.map {k : ℕ} {S : Multiset G}
    (hS : HasZeroSumSubseq k S) (f : G →+ H) : HasZeroSumSubseq k (S.map f) :=
  hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton.mpr
    ((hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton.mp hS).map f)

/-- Pulling back `HasZeroSumSubseq` along an injective additive monoid homomorphism. -/
theorem HasZeroSumSubseq.of_map_injective {f : G →+ H} (hf : Function.Injective f)
    {k : ℕ} {S : Multiset G} (h : HasZeroSumSubseq k (S.map f)) :
    HasZeroSumSubseq k S :=
  hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton.mpr
    ((hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton.mp h).of_map_injective hf)

/-- An additive equivalence preserves `HasZeroSumSubseq` under `Multiset.map`. -/
@[simp]
theorem hasZeroSumSubseq_map_addEquiv_iff (e : G ≃+ H) {k : ℕ} {S : Multiset G} :
    HasZeroSumSubseq k (S.map e) ↔ HasZeroSumSubseq k S :=
  ⟨HasZeroSumSubseq.of_map_injective (f := e.toAddMonoidHom) e.injective,
    fun h ↦ h.map e.toAddMonoidHom⟩

end AddCommMonoid

end Multiset

/-! ### 2. General zero-sum constants, Gao's conjecture, and universal inequalities -/

namespace AddCommGroup

open _root_.AddCommGroup

section ZeroSumConstantDef

variable (G : Type*) [AddCommGroup G]

/-- The *general zero-sum constant* $\mathsf{s}_L(G)$ of an additive abelian group $G$ with
length set $L \subseteq \mathbb{N}$: the least positive integer $d \ge 1$ such that every multiset
over $G$ of cardinality at least $d$ admits an $L$-length zero-sum subsequence (defaulting to
$0$ when no such $d$ exists). -/
@[expose] noncomputable def zeroSumConstant (L : Set ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∀ S : Multiset G, d ≤ S.card → Multiset.HasZeroSumSubseqIn L S}

/-- Definitional unfolding of `PaperLib.AddCommGroup.zeroSumConstant`. -/
theorem zeroSumConstant_def (L : Set ℕ) :
    zeroSumConstant G L =
      sInf {d : ℕ | 0 < d ∧ ∀ S : Multiset G, d ≤ S.card → Multiset.HasZeroSumSubseqIn L S} :=
  rfl

/-- The *short zero-sum constant* $\eta(G) = \mathsf{s}_{[1, \exp(G)]}(G)$ of a finite additive
abelian group $G$. -/
@[expose] noncomputable def etaConstant : ℕ :=
  zeroSumConstant G (Set.Icc 1 (AddMonoid.exponent G))

/-- Definitional unfolding of `PaperLib.AddCommGroup.etaConstant`. -/
theorem etaConstant_def :
    etaConstant G = zeroSumConstant G (Set.Icc 1 (AddMonoid.exponent G)) := rfl

/-- The *Erd\H{o}s--Ginzburg--Ziv constant* $\mathsf{s}(G) = \mathsf{s}_{\{\exp(G)\}}(G)$ of a
finite additive abelian group $G$. -/
@[expose] noncomputable def egzConstant : ℕ := zeroSumConstant G {AddMonoid.exponent G}

/-- Definitional unfolding of `PaperLib.AddCommGroup.egzConstant`. -/
theorem egzConstant_def :
    egzConstant G = zeroSumConstant G {AddMonoid.exponent G} := rfl

/-- **Gao's conjecture** (Gao--Geroldinger 2006, Expo. Math. 24(4), Conjecture 6.5): for a
finite additive abelian group $G$, $\mathsf{s}(G) = \eta(G) + \exp(G) - 1$. -/
@[expose] def GaoConjecture : Prop :=
  egzConstant G = etaConstant G + AddMonoid.exponent G - 1

/-- Definitional unfolding of `PaperLib.AddCommGroup.GaoConjecture`. -/
theorem gaoConjecture_def :
    GaoConjecture G = (egzConstant G = etaConstant G + AddMonoid.exponent G - 1) := rfl

/-- Equivalence characterization of `PaperLib.AddCommGroup.GaoConjecture`. -/
theorem gaoConjecture_iff :
    GaoConjecture G ↔ egzConstant G = etaConstant G + AddMonoid.exponent G - 1 := Iff.rfl

end ZeroSumConstantDef

section ZeroSumConstantAPI

variable {G : Type*} [AddCommGroup G]

/-- Pigeonhole nonemptiness criterion for `zeroSumConstant`: if $G$ is finite and $L$ contains a
positive multiple $m$ of $\exp(G)$, then $|G|(m - 1) + 1$ forces an $L$-length zero-sum
subsequence. -/
theorem zeroSumConstant_set_nonempty_of_exists_exponent_dvd [Finite G] {L : Set ℕ}
    (hm : ∃ m ∈ L, 0 < m ∧ AddMonoid.exponent G ∣ m) :
    {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn L S}.Nonempty := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rcases hm with ⟨m, hmL, hm0, hdvd⟩
  refine ⟨Nat.card G * (m - 1) + 1, Nat.succ_pos _, fun S hS ↦ ?_⟩
  by_contra hnot
  have hcnt : ∀ g : G, S.count g ≤ m - 1 := fun g ↦ by
    by_contra hlt
    have hrep : Multiset.replicate m g ≤ S := Multiset.le_count_iff_replicate_le.mp (by omega)
    have hsum0 : (Multiset.replicate m g).sum = 0 := by
      rw [Multiset.sum_replicate]
      exact (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp hdvd) g
    exact hnot ⟨Multiset.replicate m g, hrep, by simpa using hmL, hsum0⟩
  have hsum : S.card ≤ Nat.card G * (m - 1) := by
    calc
      S.card = ∑ g : G, S.count g := by simp
      _ ≤ ∑ _g : G, (m - 1) := Finset.sum_le_sum fun g _ ↦ hcnt g
      _ = Nat.card G * (m - 1) := by simp [Nat.card_eq_fintype_card]
  omega

/-- Positivity of `zeroSumConstant G L` whenever its defining set is nonempty. -/
theorem zeroSumConstant_pos {L : Set ℕ}
    (hne : {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn L S}.Nonempty) :
    0 < zeroSumConstant G L := (Nat.sInf_mem hne).1

/-- Every multiset of cardinality at least `zeroSumConstant G L` admits an $L$-length zero-sum
subsequence, provided the defining set is nonempty. -/
theorem hasZeroSumSubseqIn_of_zeroSumConstant_le {L : Set ℕ}
    (hne : {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn L S}.Nonempty)
    {S : Multiset G} (hS : zeroSumConstant G L ≤ S.card) : Multiset.HasZeroSumSubseqIn L S :=
  (Nat.sInf_mem hne).2 S hS

/-- Upper-bound characterization of `zeroSumConstant G L` under nonemptiness. -/
theorem zeroSumConstant_le_iff {L : Set ℕ}
    (hne : {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn L S}.Nonempty)
    {d : ℕ} :
    zeroSumConstant G L ≤ d ↔
      0 < d ∧ ∀ S : Multiset G, d ≤ S.card → Multiset.HasZeroSumSubseqIn L S :=
  ⟨fun h ↦ ⟨(zeroSumConstant_pos hne).trans_le h, fun _ hS ↦
    hasZeroSumSubseqIn_of_zeroSumConstant_le hne (h.trans hS)⟩,
   fun h ↦ zeroSumConstant_def G L ▸ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `zeroSumConstant G L` when $0 \notin L$. -/
theorem lt_zeroSumConstant_iff {L : Set ℕ}
    (hne : {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn L S}.Nonempty)
    (h0 : 0 ∉ L) {d : ℕ} :
    d < zeroSumConstant G L ↔
      ∃ S : Multiset G, S.card = d ∧ ¬ Multiset.HasZeroSumSubseqIn L S := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨fun _ ↦ ⟨0, Multiset.card_zero, ?_⟩, fun _ ↦ zeroSumConstant_pos hne⟩
    rintro ⟨T, hT0, hTL, -⟩
    rw [Multiset.le_zero.mp hT0, Multiset.card_zero] at hTL
    exact h0 hTL
  · rw [← not_le, zeroSumConstant_le_iff hne]
    push Not
    refine ⟨fun h ↦ ?_, fun ⟨S, hcard, hnot⟩ _ ↦ ⟨S, hcard.ge, hnot⟩⟩
    rcases h (Nat.pos_of_ne_zero hd) with ⟨S₀, hS₀, hnot⟩
    rcases Multiset.exists_submultiset_card_eq hS₀ with ⟨S, hSS₀, hcard⟩
    exact ⟨S, hcard, fun hsub ↦ hnot (hsub.mono hSS₀)⟩

/-- Exact characterization of `zeroSumConstant G L = d` when $0 \notin L$. -/
theorem zeroSumConstant_eq_iff {L : Set ℕ}
    (hne : {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn L S}.Nonempty)
    (h0 : 0 ∉ L) {d : ℕ} :
    zeroSumConstant G L = d ↔
      0 < d ∧ (∀ S : Multiset G, d ≤ S.card → Multiset.HasZeroSumSubseqIn L S) ∧
        (∃ S : Multiset G, S.card = d - 1 ∧ ¬ Multiset.HasZeroSumSubseqIn L S) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨zeroSumConstant_pos hne, fun _ ↦ hasZeroSumSubseqIn_of_zeroSumConstant_le hne, ?_⟩
    rw [← lt_zeroSumConstant_iff hne h0]
    exact Nat.sub_one_lt_of_lt (zeroSumConstant_pos hne)
  · rintro ⟨hpos, hall, hex⟩
    have hle : zeroSumConstant G L ≤ d := (zeroSumConstant_le_iff hne).mpr ⟨hpos, hall⟩
    have hlt : d - 1 < zeroSumConstant G L := (lt_zeroSumConstant_iff hne h0).mpr hex
    omega

/-- Extremal witness below `zeroSumConstant G L` when $0 \notin L$. -/
theorem exists_not_hasZeroSumSubseqIn_zeroSumConstant_sub_one {L : Set ℕ}
    (hne : {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn L S}.Nonempty)
    (h0 : 0 ∉ L) :
    ∃ S : Multiset G, S.card = zeroSumConstant G L - 1 ∧ ¬ Multiset.HasZeroSumSubseqIn L S :=
  ((zeroSumConstant_eq_iff hne h0).mp rfl).2.2

/-- Isomorphism invariance of `zeroSumConstant`. -/
theorem zeroSumConstant_congr {H : Type*} [AddCommGroup H] (e : G ≃+ H) (L : Set ℕ) :
    zeroSumConstant G L = zeroSumConstant H L := by
  have heq :
      {d : ℕ | 0 < d ∧ ∀ S : Multiset G, d ≤ S.card → Multiset.HasZeroSumSubseqIn L S} =
        {d : ℕ | 0 < d ∧ ∀ S : Multiset H, d ≤ S.card → Multiset.HasZeroSumSubseqIn L S} := by
    ext d
    refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
    · rw [← Multiset.hasZeroSumSubseqIn_map_addEquiv_iff e.symm]
      exact h (S.map e.symm) (by simpa using hS)
    · rw [← Multiset.hasZeroSumSubseqIn_map_addEquiv_iff e]
      exact h (S.map e) (by simpa using hS)
  rw [zeroSumConstant_def, zeroSumConstant_def, heq]

/-- Antitonicity of `zeroSumConstant` in the length set `L`. -/
theorem zeroSumConstant_anti {L₁ L₂ : Set ℕ}
    (hne : {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn L₁ S}.Nonempty)
    (hL : L₁ ⊆ L₂) : zeroSumConstant G L₂ ≤ zeroSumConstant G L₁ :=
  zeroSumConstant_def G L₂ ▸ Nat.sInf_le ⟨zeroSumConstant_pos hne, fun _ hS ↦
    (hasZeroSumSubseqIn_of_zeroSumConstant_le hne hS).mono_set hL⟩

private lemma isZeroSumFree_iff_not_hasZeroSumSubseqIn_univ_map {n : ℕ} (g : Fin n → G) :
    AddCommMonoid.IsZeroSumFree g ↔
      ¬ Multiset.HasZeroSumSubseqIn (Set.Ici 1) (Finset.univ.val.map g : Multiset G) := by
  let S : Multiset G := Finset.univ.val.map g
  have hmem_iff (T : Multiset G) :
      (T ≤ S ∧ T.card ∈ Set.Ici 1 ∧ T.sum = 0) ↔
        ∃ U : Finset (Fin n), U.Nonempty ∧ U.val.map g = T ∧ ∑ i ∈ U, g i = 0 := by
    constructor
    · rintro ⟨hTS, hT1, hTsum⟩
      rcases Multiset.exists_le_of_le_map g hTS with ⟨M, hMu, rfl⟩
      have hMnd : M.Nodup := Multiset.nodup_of_le hMu (Finset.univ : Finset (Fin n)).nodup
      have hMpos : 0 < M.card := by
        have h1 : 1 ≤ M.card := by simpa [Multiset.card_map, Set.mem_Ici] using hT1
        omega
      exact ⟨⟨M, hMnd⟩, Finset.card_pos.mp hMpos, rfl, hTsum⟩
    · rintro ⟨U, hUne, rfl, hUsum⟩
      refine ⟨Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ U)), ?_, hUsum⟩
      simpa using Finset.card_pos.mpr hUne
  rw [AddCommMonoid.isZeroSumFree_iff, Multiset.hasZeroSumSubseqIn_iff]
  simp only [not_exists]
  exact ⟨fun hg T hT ↦ let ⟨U, hUne, _, hUsum⟩ := (hmem_iff T).mp hT; hg U hUne hUsum,
    fun hS U hUne hUsum ↦ hS (U.val.map g) ((hmem_iff (U.val.map g)).mpr ⟨U, hUne, rfl, hUsum⟩)⟩

omit [AddCommGroup G] in
private lemma exists_fin_map_eq_multiset (S : Multiset G) :
    ∃ g : Fin S.card → G, (Finset.univ.val.map g : Multiset G) = S := by
  obtain ⟨l, hl⟩ := Quot.exists_rep S
  have hl_len : l.length = S.card := by rw [← hl]; simp
  refine ⟨fun i ↦ l[Fin.cast hl_len.symm i], ?_⟩
  have h1 : (Finset.univ : Finset (Fin l.length)).val.map (fun i : Fin l.length ↦ l[i]) =
      (l : Multiset G) := by
    have hfn : List.ofFn (fun i : Fin l.length ↦ l[i.1]) = l := List.ofFn_getElem
    change ((List.finRange l.length : List (Fin l.length)).map (fun i ↦ l[i]) : Multiset G) = l
    rw [← List.ofFn_eq_map]
    exact congrArg (fun xs : List G ↦ (xs : Multiset G)) hfn
  have he : (Finset.univ : Finset (Fin S.card)).map (finCongr hl_len.symm).toEmbedding =
      Finset.univ := Finset.map_univ_equiv (finCongr hl_len.symm)
  have hval := congrArg Finset.val he
  rw [Finset.map_val] at hval
  have h2 : (Finset.univ : Finset (Fin S.card)).val.map (fun i ↦ l[Fin.cast hl_len.symm i]) =
      (Finset.univ : Finset (Fin l.length)).val.map (fun i : Fin l.length ↦ l[i]) := by
    conv_rhs => rw [← hval, Multiset.map_map]
    rfl
  rw [h2, h1]
  exact hl

private lemma exponent_pos_of_finite [Finite G] : 0 < AddMonoid.exponent G :=
  AddMonoid.exponent_pos_of_exists (Nat.card G) Nat.card_pos fun _ ↦ card_nsmul_eq_zero'

private lemma etaConstant_set_nonempty [Finite G] :
    {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn (Set.Icc 1 (AddMonoid.exponent G)) S}.Nonempty :=
  zeroSumConstant_set_nonempty_of_exists_exponent_dvd
    ⟨AddMonoid.exponent G, ⟨exponent_pos_of_finite, le_rfl⟩, exponent_pos_of_finite, dvd_rfl⟩

private lemma egzConstant_set_nonempty [Finite G] :
    {d : ℕ | 0 < d ∧ ∀ S : Multiset G,
      d ≤ S.card → Multiset.HasZeroSumSubseqIn {AddMonoid.exponent G} S}.Nonempty :=
  zeroSumConstant_set_nonempty_of_exists_exponent_dvd
    ⟨AddMonoid.exponent G, rfl, exponent_pos_of_finite, dvd_rfl⟩

/-- Isomorphism invariance of `etaConstant`. -/
theorem etaConstant_congr {H : Type*} [AddCommGroup H] (e : G ≃+ H) :
    etaConstant G = etaConstant H := by
  rw [etaConstant_def, etaConstant_def, AddMonoid.exponent_eq_of_addEquiv e]
  exact zeroSumConstant_congr e _

/-- Isomorphism invariance of `egzConstant`. -/
theorem egzConstant_congr {H : Type*} [AddCommGroup H] (e : G ≃+ H) :
    egzConstant G = egzConstant H := by
  rw [egzConstant_def, egzConstant_def, AddMonoid.exponent_eq_of_addEquiv e]
  exact zeroSumConstant_congr e _

end ZeroSumConstantAPI

section FiniteGroupExplicit

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- Bridge to Davenport's constant: `zeroSumConstant G (Set.Ici 1) = davenportConstant G`. -/
theorem zeroSumConstant_Ici_one_eq_davenportConstant :
    zeroSumConstant G (Set.Ici 1) = davenportConstant G := by
  have hexp : 0 < AddMonoid.exponent G := exponent_pos_of_finite
  have hne := zeroSumConstant_set_nonempty_of_exists_exponent_dvd (G := G) (L := Set.Ici 1)
    ⟨AddMonoid.exponent G, Set.mem_Ici.mpr (Nat.succ_le_of_lt hexp), hexp, dvd_rfl⟩
  refine (zeroSumConstant_eq_iff hne (by simp)).mpr ⟨davenportConstant_pos G, fun S hS ↦ ?_, ?_⟩
  · obtain ⟨g, hgS⟩ := exists_fin_map_eq_multiset S
    rw [← hgS] at hS ⊢
    have hnot := not_isZeroSumFree_of_davenportConstant_le (by simpa using hS) g
    rwa [isZeroSumFree_iff_not_hasZeroSumSubseqIn_univ_map, not_not] at hnot
  · obtain ⟨g, hg⟩ := exists_isZeroSumFree_davenportConstant_sub_one G
    exact ⟨Finset.univ.val.map g, by simp,
      (isZeroSumFree_iff_not_hasZeroSumSubseqIn_univ_map g).mp hg⟩

/-- Positivity of `etaConstant G` for any finite additive abelian group $G$. -/
theorem etaConstant_pos : 0 < etaConstant G :=
  etaConstant_def G ▸ zeroSumConstant_pos (etaConstant_set_nonempty (G := G))

/-- Positivity of `egzConstant G` for any finite additive abelian group $G$. -/
theorem egzConstant_pos : 0 < egzConstant G :=
  egzConstant_def G ▸ zeroSumConstant_pos (egzConstant_set_nonempty (G := G))

/-- Extremal witness below `etaConstant G`. -/
theorem exists_not_hasZeroSumSubseqIn_etaConstant_sub_one :
    ∃ S : Multiset G, S.card = etaConstant G - 1 ∧
      ¬ Multiset.HasZeroSumSubseqIn (Set.Icc 1 (AddMonoid.exponent G)) S :=
  etaConstant_def G ▸ exists_not_hasZeroSumSubseqIn_zeroSumConstant_sub_one
    etaConstant_set_nonempty (by simp)

/-- Extremal witness below `egzConstant G`. -/
theorem exists_not_hasZeroSumSubseq_egzConstant_sub_one :
    ∃ S : Multiset G, S.card = egzConstant G - 1 ∧
      ¬ Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S := by
  have h0 : (0 : ℕ) ∉ ({AddMonoid.exponent G} : Set ℕ) := by simp [exponent_pos_of_finite.ne]
  simpa only [egzConstant_def, Multiset.hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton] using
    exists_not_hasZeroSumSubseqIn_zeroSumConstant_sub_one (egzConstant_set_nonempty (G := G)) h0

/-- For every finite additive abelian group $G$, $\exp(G) \le \mathsf{D}(G)$. -/
theorem exponent_le_davenportConstant : AddMonoid.exponent G ≤ davenportConstant G := by
  obtain ⟨g, hg⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := G))
  have hfree : AddCommMonoid.IsZeroSumFree (fun _ : Fin (AddMonoid.exponent G - 1) ↦ g) := by
    rw [AddCommMonoid.isZeroSumFree_iff]
    intro S hS hsum
    have hpos : 0 < S.card := Finset.card_pos.mpr hS
    have hle : S.card ≤ AddMonoid.exponent G - 1 :=
      (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
    have hnsmul : S.card • g = 0 := by simpa using hsum
    have hdvd : AddMonoid.exponent G ∣ S.card := by
      simpa [hg] using addOrderOf_dvd_iff_nsmul_eq_zero.mpr hnsmul
    have := Nat.le_of_dvd hpos hdvd
    omega
  have hlt := lt_davenportConstant_iff.mpr ⟨_, hfree⟩
  have hexp := exponent_pos_of_finite (G := G)
  omega

/-- For every finite additive abelian group $G$, $\mathsf{D}(G) \le \eta(G)$. -/
theorem davenportConstant_le_etaConstant : davenportConstant G ≤ etaConstant G := by
  rw [← zeroSumConstant_Ici_one_eq_davenportConstant G, etaConstant_def]
  exact zeroSumConstant_anti etaConstant_set_nonempty (fun _ hx ↦ hx.1)

/-- For every finite additive abelian group $G$, $\eta(G) + \exp(G) - 1 \le \mathsf{s}(G)$. -/
theorem etaConstant_add_exponent_sub_one_le_egzConstant :
    etaConstant G + AddMonoid.exponent G - 1 ≤ egzConstant G := by
  obtain ⟨S, hScard, hSnot⟩ := exists_not_hasZeroSumSubseqIn_etaConstant_sub_one G
  let T : Multiset G := S + Multiset.replicate (AddMonoid.exponent G - 1) 0
  have h1 := etaConstant_pos G
  have h2 := exponent_pos_of_finite (G := G)
  have hTcard : T.card = etaConstant G + AddMonoid.exponent G - 2 := by
    simp only [T, Multiset.card_add, Multiset.card_replicate, hScard]; omega
  have hTnot : ¬ Multiset.HasZeroSumSubseq (AddMonoid.exponent G) T := by
    rintro ⟨U, hUT, hUcard, hUsum⟩
    rcases Multiset.le_add_decomp hUT with ⟨U₁, U₂, hU₁S, hU₂rep, rfl⟩
    have hU₂le : U₂.card ≤ AddMonoid.exponent G - 1 :=
      (Multiset.card_le_card hU₂rep).trans_eq (Multiset.card_replicate _ _)
    have hU₂sum : U₂.sum = 0 := by
      rcases Multiset.le_replicate_iff.mp hU₂rep with ⟨k, _, rfl⟩; simp
    rw [Multiset.card_add] at hUcard
    rw [Multiset.sum_add, hU₂sum, add_zero] at hUsum
    exact hSnot ⟨U₁, hU₁S, ⟨by omega, by omega⟩, hUsum⟩
  have h0 : (0 : ℕ) ∉ ({AddMonoid.exponent G} : Set ℕ) := by simp [h2.ne]
  have hlt : T.card < egzConstant G := by
    rw [egzConstant_def]
    exact (lt_zeroSumConstant_iff egzConstant_set_nonempty h0).mpr ⟨T, rfl,
      fun h ↦ hTnot (Multiset.hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton.mpr h)⟩
  omega

/-- For every finite additive abelian group $G$,
$2\exp(G) - 1 \le \mathsf{D}(G) + \exp(G) - 1$. -/
theorem two_mul_exponent_sub_one_le_davenportConstant_add_exponent_sub_one :
    2 * AddMonoid.exponent G - 1 ≤ davenportConstant G + AddMonoid.exponent G - 1 := by
  have := exponent_le_davenportConstant G; omega

end FiniteGroupExplicit

section FiniteGroupImplicit

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Every multiset of cardinality at least `etaConstant G` admits a zero-sum subsequence of length
in $[1, \exp(G)]$. -/
theorem hasZeroSumSubseqIn_Icc_of_etaConstant_le {S : Multiset G} (hS : etaConstant G ≤ S.card) :
    Multiset.HasZeroSumSubseqIn (Set.Icc 1 (AddMonoid.exponent G)) S := by
  rw [etaConstant_def] at hS
  exact hasZeroSumSubseqIn_of_zeroSumConstant_le etaConstant_set_nonempty hS

/-- Upper-bound characterization of `etaConstant G`. -/
theorem etaConstant_le_iff {d : ℕ} :
    etaConstant G ≤ d ↔
      0 < d ∧ ∀ S : Multiset G, d ≤ S.card →
        Multiset.HasZeroSumSubseqIn (Set.Icc 1 (AddMonoid.exponent G)) S :=
  etaConstant_def G ▸ zeroSumConstant_le_iff etaConstant_set_nonempty

/-- Strict lower-bound characterization of `etaConstant G`. -/
theorem lt_etaConstant_iff {d : ℕ} :
    d < etaConstant G ↔
      ∃ S : Multiset G, S.card = d ∧
        ¬ Multiset.HasZeroSumSubseqIn (Set.Icc 1 (AddMonoid.exponent G)) S :=
  etaConstant_def G ▸ lt_zeroSumConstant_iff etaConstant_set_nonempty (by simp)

/-- Exact characterization of `etaConstant G = d`. -/
theorem etaConstant_eq_iff {d : ℕ} :
    etaConstant G = d ↔
      0 < d ∧ (∀ S : Multiset G, d ≤ S.card →
          Multiset.HasZeroSumSubseqIn (Set.Icc 1 (AddMonoid.exponent G)) S) ∧
        (∃ S : Multiset G, S.card = d - 1 ∧
          ¬ Multiset.HasZeroSumSubseqIn (Set.Icc 1 (AddMonoid.exponent G)) S) :=
  etaConstant_def G ▸ zeroSumConstant_eq_iff etaConstant_set_nonempty (by simp)

/-- Every multiset of cardinality at least `egzConstant G` admits an $\exp(G)$-zero-sum
subsequence. -/
theorem hasZeroSumSubseq_of_egzConstant_le {S : Multiset G} (hS : egzConstant G ≤ S.card) :
    Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S := by
  rw [egzConstant_def] at hS
  exact Multiset.hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton.mpr
    (hasZeroSumSubseqIn_of_zeroSumConstant_le egzConstant_set_nonempty hS)

/-- Upper-bound characterization of `egzConstant G`. -/
theorem egzConstant_le_iff {d : ℕ} :
    egzConstant G ≤ d ↔
      0 < d ∧ ∀ S : Multiset G,
        d ≤ S.card → Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S := by
  simp_rw [egzConstant_def, zeroSumConstant_le_iff egzConstant_set_nonempty,
    Multiset.hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton]

/-- Strict lower-bound characterization of `egzConstant G`. -/
theorem lt_egzConstant_iff {d : ℕ} :
    d < egzConstant G ↔
      ∃ S : Multiset G, S.card = d ∧ ¬ Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S := by
  have h0 : (0 : ℕ) ∉ ({AddMonoid.exponent G} : Set ℕ) := by simp [exponent_pos_of_finite.ne]
  simp_rw [egzConstant_def, lt_zeroSumConstant_iff egzConstant_set_nonempty h0,
    Multiset.hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton]

/-- Exact characterization of `egzConstant G = d`. -/
theorem egzConstant_eq_iff {d : ℕ} :
    egzConstant G = d ↔
      0 < d ∧ (∀ S : Multiset G,
          d ≤ S.card → Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S) ∧
        (∃ S : Multiset G, S.card = d - 1 ∧
          ¬ Multiset.HasZeroSumSubseq (AddMonoid.exponent G) S) := by
  have h0 : (0 : ℕ) ∉ ({AddMonoid.exponent G} : Set ℕ) := by simp [exponent_pos_of_finite.ne]
  simp_rw [egzConstant_def, zeroSumConstant_eq_iff egzConstant_set_nonempty h0,
    Multiset.hasZeroSumSubseq_iff_hasZeroSumSubseqIn_singleton]

/-- If $\mathsf{D}(G) \le \exp(G)$ for a finite additive abelian group $G$, then $G$ is cyclic. -/
theorem isAddCyclic_of_davenportConstant_le_exponent
    (h : davenportConstant G ≤ AddMonoid.exponent G) : IsAddCyclic G := by
  have hd := invariantFactorDavenportBound_le_davenportConstant G
  have hchain := isInvariantFactorChain_invariantFactors G
  rw [invariantFactorDavenportBound_def] at hd
  rw [isAddCyclic_iff_length_invariantFactors_le_one]
  by_contra hgt
  push Not at hgt
  rcases List.eq_nil_or_concat (invariantFactors G) with hnil | ⟨init, last, hinit⟩
  · simp [hnil] at hgt
  rw [List.concat_eq_append] at hinit
  have hne : invariantFactors G ≠ [] :=
    hinit ▸ List.append_ne_nil_of_right_ne_nil init (List.cons_ne_nil last [])
  have hlast : last = AddMonoid.exponent G := by
    simpa [hinit] using getLast_invariantFactors_eq_exponent hne
  have hinit_ne : init ≠ [] := fun h0 ↦ by simp [hinit, h0] at hgt
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil init hinit_ne
  have hx1 : 1 < x := hchain.one_lt (hinit ▸ List.mem_append_left [last] hx)
  have hsum_x : x - 1 ≤ (init.map (fun d ↦ d - 1)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hx)
  have hmap : ((invariantFactors G).map (fun d ↦ d - 1)).sum =
      (init.map (fun d ↦ d - 1)).sum + (last - 1) := by
    rw [hinit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hlast_pos : 0 < last := hlast ▸ exponent_pos_of_finite
  omega

end FiniteGroupImplicit

end AddCommGroup

/-! ### 3. Exact cyclic evaluations -/

namespace AddCommGroup

open _root_.AddCommGroup

private lemma zmod_not_zero_sum_zero_one {n : ℕ} (hn : 2 ≤ n) {t : Multiset (ZMod n)}
    (ht : t ≤ Multiset.replicate (n - 1) 0 + Multiset.replicate (n - 1) 1) (htc : t.card = n) :
    t.sum ≠ 0 := by
  rcases Multiset.le_replicate_add_replicate ht with ⟨i, hi, j, hj, rfl⟩
  simp only [Multiset.card_add, Multiset.card_replicate] at htc
  intro hsum0
  simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_zero, zero_add, nsmul_one] at hsum0
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff j n).mp hsum0)

/-- For every nonzero natural number $n$, $\eta(\mathbb{Z}/n\mathbb{Z}) = n$. -/
@[simp]
theorem etaConstant_zmod (n : ℕ) [NeZero n] : etaConstant (ZMod n) = n := by
  refine le_antisymm (etaConstant_le_iff.mpr ⟨NeZero.pos n, fun S hS ↦ ?_⟩)
    (by simpa [davenportConstant_zmod] using davenportConstant_le_etaConstant (ZMod n))
  rcases Multiset.exists_submultiset_card_eq hS with ⟨S₀, hS₀S, hS₀card⟩
  have hD : zeroSumConstant (ZMod n) (Set.Ici 1) ≤ S₀.card := by
    rw [zeroSumConstant_Ici_one_eq_davenportConstant, davenportConstant_zmod]; exact hS₀card.ge
  have hne := zeroSumConstant_set_nonempty_of_exists_exponent_dvd (G := ZMod n) (L := Set.Ici 1)
    ⟨AddMonoid.exponent (ZMod n), Set.mem_Ici.mpr (Nat.succ_le_of_lt exponent_pos_of_finite),
      exponent_pos_of_finite, dvd_rfl⟩
  obtain ⟨T, hTS₀, hT1, hTsum⟩ := hasZeroSumSubseqIn_of_zeroSumConstant_le hne hD
  have hTle : T.card ≤ AddMonoid.exponent (ZMod n) := by
    rw [ZMod.exponent]; exact (Multiset.card_le_card hTS₀).trans_eq hS₀card
  exact ⟨T, hTS₀.trans hS₀S, ⟨hT1, hTle⟩, hTsum⟩

/-- For every nonzero natural number $n$, $\mathsf{s}(\mathbb{Z}/n\mathbb{Z}) = 2n - 1$. -/
@[simp]
theorem egzConstant_zmod (n : ℕ) [NeZero n] : egzConstant (ZMod n) = 2 * n - 1 := by
  have hn : 0 < n := NeZero.pos n
  have hexp : AddMonoid.exponent (ZMod n) = n := ZMod.exponent n
  refine le_antisymm (egzConstant_le_iff.mpr ⟨by omega, fun S hS ↦ ?_⟩) ?_
  · rw [hexp]; exact ZMod.erdos_ginzburg_ziv_multiset S hS
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · rw [show 2 * n - 1 = 1 by omega]; exact egzConstant_pos (ZMod n)
    · suffices 2 * n - 2 < egzConstant (ZMod n) by omega
      rw [lt_egzConstant_iff, hexp]
      refine ⟨Multiset.replicate (n - 1) 0 + Multiset.replicate (n - 1) 1, by simp; omega, ?_⟩
      rintro ⟨T, hTle, hTcard, hTsum⟩
      exact zmod_not_zero_sum_zero_one hn2 hTle hTcard hTsum

end AddCommGroup

namespace IsAddCyclic

open _root_.IsAddCyclic

/-- For every finite cyclic additive group $G$, $\eta(G) = |G|$. -/
theorem etaConstant_eq_card (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G] :
    AddCommGroup.etaConstant G = Nat.card G := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [← AddCommGroup.etaConstant_congr (zmodAddCyclicAddEquiv ‹IsAddCyclic G›),
    AddCommGroup.etaConstant_zmod]

/-- For every finite cyclic additive group $G$, $\mathsf{s}(G) = 2|G| - 1$. -/
theorem egzConstant_eq_two_mul_card_sub_one (G : Type*) [AddCommGroup G] [Finite G]
    [IsAddCyclic G] : AddCommGroup.egzConstant G = 2 * Nat.card G - 1 := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [← AddCommGroup.egzConstant_congr (zmodAddCyclicAddEquiv ‹IsAddCyclic G›),
    AddCommGroup.egzConstant_zmod]

/-- Every finite cyclic additive group satisfies Gao's conjecture. -/
theorem gaoConjecture (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G] :
    AddCommGroup.GaoConjecture G := by
  rw [AddCommGroup.gaoConjecture_iff, etaConstant_eq_card G,
    egzConstant_eq_two_mul_card_sub_one G, IsAddCyclic.exponent_eq_card]
  have hpos : 0 < Nat.card G := Nat.card_pos
  omega

end IsAddCyclic

/-! ### 4. Edel--Elsholtz--Geroldinger--Kubertin--Rackham, splitting, quotient, and interval -/

namespace AddCommGroup

open _root_.AddCommGroup

section EEGKRSplitting

private lemma multiset_map_fst_sum {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (T : Multiset (A × B)) : (T.map Prod.fst).sum = T.sum.1 :=
  Multiset.induction_on T (by simp) fun _ _ ih ↦ by simp [ih]

private lemma multiset_map_snd_sum {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (T : Multiset (A × B)) : (T.map Prod.snd).sum = T.sum.2 :=
  Multiset.induction_on T (by simp) fun _ _ ih ↦ by simp [ih]

private lemma prod_zmod_exponent_eq {K : Type*} [AddCommGroup K] (n : ℕ)
    (hdvd : AddMonoid.exponent K ∣ n) : AddMonoid.exponent (K × ZMod n) = n := by
  rw [AddMonoid.exponent_prod, ZMod.exponent]; exact Nat.lcm_eq_right hdvd

/-- Edel--Elsholtz--Geroldinger--Kubertin--Rackham lower bound for
$\eta(K \times \mathbb{Z}/n\mathbb{Z})$: if $\exp(K) \mid n$, then
$2(\mathsf{D}(K) - 1) + n \le \eta(K \times \mathbb{Z}/n\mathbb{Z})$. -/
theorem two_mul_davenport_sub_one_add_exp_le_eta_prod_zmod
    (K : Type*) [AddCommGroup K] [Finite K] (n : ℕ) [NeZero n]
    (hdvd : AddMonoid.exponent K ∣ n) :
    2 * (davenportConstant K - 1) + n ≤ etaConstant (K × ZMod n) := by
  have hn : 0 < n := NeZero.pos n
  have hexp : AddMonoid.exponent (K × ZMod n) = n := prod_zmod_exponent_eq n hdvd
  obtain ⟨g, hg⟩ := exists_isZeroSumFree_davenportConstant_sub_one K
  let U : Multiset K := Finset.univ.val.map g
  have hUcard : U.card = davenportConstant K - 1 := by simp [U]
  have hUnot : ¬ Multiset.HasZeroSumSubseqIn (Set.Ici 1) U :=
    (isZeroSumFree_iff_not_hasZeroSumSubseqIn_univ_map g).mp hg
  let S : Multiset (K × ZMod n) :=
    U.map (fun k ↦ (k, (0 : ZMod n))) + U.map (fun k ↦ (k, (1 : ZMod n))) +
      Multiset.replicate (n - 1) ((0 : K), (1 : ZMod n))
  have hScard : S.card = 2 * (davenportConstant K - 1) + n - 1 := by
    simp only [S, Multiset.card_add, Multiset.card_map, Multiset.card_replicate, hUcard]; omega
  have hSnot : ¬ Multiset.HasZeroSumSubseqIn (Set.Icc 1 (AddMonoid.exponent (K × ZMod n))) S := by
    rintro ⟨T, hTS, hTcard, hTsum⟩
    rw [hexp] at hTcard
    rcases Multiset.le_add_decomp hTS with ⟨T₁₂, T₃, hT₁₂, hT₃, rfl⟩
    rcases Multiset.le_add_decomp hT₁₂ with ⟨T₁, T₂, hT₁, hT₂, rfl⟩
    rcases Multiset.exists_le_of_le_map (fun k ↦ (k, (0 : ZMod n))) hT₁ with ⟨U₁, hU₁, rfl⟩
    rcases Multiset.exists_le_of_le_map (fun k ↦ (k, (1 : ZMod n))) hT₂ with ⟨U₂, hU₂, rfl⟩
    rcases Multiset.le_replicate_iff.mp hT₃ with ⟨m₁, hm₁, rfl⟩
    have hcard_le : U₁.card + U₂.card + m₁ ≤ n := by
      simpa [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, add_assoc] using
        hTcard.2
    have hcard_ge : 1 ≤ U₁.card + U₂.card + m₁ := by
      simpa [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, add_assoc] using
        hTcard.1
    have hsnd : ((U₂.card + m₁ : ℕ) : ZMod n) = 0 := by
      have h0 := congrArg Prod.snd hTsum
      simp only [Multiset.sum_add, Prod.snd_add, Multiset.sum_replicate, nsmul_one,
        ← multiset_map_snd_sum, Multiset.map_map, Function.comp_def,
        Multiset.map_const', nsmul_zero, zero_add] at h0
      simpa using h0
    have hdvd_snd : n ∣ U₂.card + m₁ := (ZMod.natCast_eq_zero_iff _ n).mp hsnd
    rcases Nat.eq_zero_or_pos (U₂.card + m₁) with h0 | hpos
    · have hU₂_0 : U₂ = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hU₂_0
      have hU₁_ne : U₁ ≠ 0 := Multiset.card_pos.mp (by omega)
      have hfst : U₁.sum = 0 := by
        have h0 := congrArg Prod.fst hTsum
        simp only [Multiset.sum_add, Prod.fst_add, Multiset.sum_replicate, Prod.fst_zero,
          ← multiset_map_fst_sum, Multiset.map_map, Function.comp_def, Multiset.map_id',
          Multiset.map_zero] at h0
        simpa using h0
      exact hUnot ⟨U₁, hU₁, Set.mem_Ici.mpr (Multiset.card_pos.mpr hU₁_ne), hfst⟩
    · have hge_n : n ≤ U₂.card + m₁ := Nat.le_of_dvd hpos hdvd_snd
      have hU₁_0 : U₁ = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hU₁_0
      have hU₂_ne : U₂ ≠ 0 := Multiset.card_pos.mp (by omega)
      have hfst : U₂.sum = 0 := by
        have h0 := congrArg Prod.fst hTsum
        simp only [Multiset.sum_add, Prod.fst_add, Multiset.sum_replicate, Prod.fst_zero,
          ← multiset_map_fst_sum, Multiset.map_map, Function.comp_def, Multiset.map_id',
          Multiset.map_zero] at h0
        simpa using h0
      exact hUnot ⟨U₂, hU₂, Set.mem_Ici.mpr (Multiset.card_pos.mpr hU₂_ne), hfst⟩
  have hlt := lt_etaConstant_iff.mpr ⟨S, hScard, hSnot⟩
  omega

/-- Edel--Elsholtz--Geroldinger--Kubertin--Rackham lower bound for
$\mathsf{s}(K \times \mathbb{Z}/n\mathbb{Z})$: if $\exp(K) \mid n$, then
$2(\mathsf{D}(K) - 1) + 2n - 1 \le \mathsf{s}(K \times \mathbb{Z}/n\mathbb{Z})$. -/
theorem two_mul_davenport_sub_one_add_two_mul_exp_sub_one_le_egz_prod_zmod
    (K : Type*) [AddCommGroup K] [Finite K] (n : ℕ) [NeZero n]
    (hdvd : AddMonoid.exponent K ∣ n) :
    2 * (davenportConstant K - 1) + 2 * n - 1 ≤ egzConstant (K × ZMod n) := by
  have hEta := two_mul_davenport_sub_one_add_exp_le_eta_prod_zmod K n hdvd
  have hEgz := etaConstant_add_exponent_sub_one_le_egzConstant (K × ZMod n)
  rw [prod_zmod_exponent_eq n hdvd] at hEgz
  have hn := NeZero.pos n
  omega

/-- Maximal-cyclic direct summand splitting: every finite additive abelian group $G$ splits as
$G \simeq_+ K \times \mathbb{Z}/\exp(G)\mathbb{Z}$ with $\exp(K) \mid \exp(G)$. -/
theorem exists_prod_zmod_exponent_addEquiv (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K),
      AddMonoid.exponent K ∣ AddMonoid.exponent G ∧
        Nonempty (G ≃+ K × ZMod (AddMonoid.exponent G)) := by
  classical
  obtain ⟨eG⟩ := nonempty_addEquiv_invariantFactors G
  rcases hinv : invariantFactors G with _ | _
  · have : Subsingleton G := invariantFactors_eq_nil_iff.mp hinv
    let _ : AddCommGroup (ZMod 1) := inferInstance
    let e0 : G ≃+ PUnit × ZMod (AddMonoid.exponent G) :=
      { toFun := fun _ ↦ (PUnit.unit, 0)
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun ⟨p, z⟩ ↦ Prod.ext (Subsingleton.elim _ p) (by
          have hsub : Subsingleton (ZMod (AddMonoid.exponent G)) :=
            ZMod.subsingleton_iff.mpr AddMonoid.exp_eq_one_of_subsingleton
          exact Subsingleton.elim 0 z)
        map_add' := fun _ _ ↦ by simp }
    exact ⟨PUnit, inferInstance, inferInstance, by simp, ⟨e0⟩⟩
  · set d := invariantFactors G
    have hd := isInvariantFactorChain_invariantFactors G
    have hne : d ≠ [] := by simp [d, hinv]
    have hlast : d.getLast hne = AddMonoid.exponent G := getLast_invariantFactors_eq_exponent hne
    let n := d.length
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one⟩
    have hget_last : d[ilast] = AddMonoid.exponent G := by
      rw [← hlast, List.getLast_eq_getElem hne]; rfl
    let K := ∀ i : {i : Fin n // i ≠ ilast}, ZMod d[i.1]
    have _ : ∀ i : Fin n, NeZero d[i] := fun i ↦ ⟨(hd.pos (List.getElem_mem i.2)).ne'⟩
    have hexp_K : AddMonoid.exponent K ∣ AddMonoid.exponent G := by
      rw [AddMonoid.exponent_pi]
      refine Finset.lcm_dvd fun i _ ↦ ?_
      rw [ZMod.exponent, ← hlast]
      exact hd.dvd_getLast hne (List.getElem_mem i.1.2)
    have : NeZero (AddMonoid.exponent G) := ⟨exponent_pos_of_finite.ne'⟩
    let split : (∀ i : Fin n, ZMod d[i]) ≃+ K × ZMod (AddMonoid.exponent G) :=
      { toFun := fun f ↦ (fun i ↦ f i.1, (ZMod.ringEquivCongr hget_last).toAddEquiv (f ilast))
        invFun := fun ⟨fk, z⟩ i ↦ if hi : i = ilast then
          (ZMod.ringEquivCongr (by rw [hi, hget_last])).toAddEquiv.symm z else fk ⟨i, hi⟩
        left_inv := fun f ↦ funext fun i ↦ by
          dsimp only; split_ifs with hi <;> [subst hi; rfl]; simp
        right_inv := fun ⟨fk, z⟩ ↦ Prod.ext (funext fun i ↦ by dsimp only; simp [i.2]) (by simp)
        map_add' := fun _ _ ↦ Prod.ext rfl (map_add _ _ _) }
    exact ⟨K, inferInstance, inferInstance, hexp_K, ⟨eG.trans split⟩⟩

end EEGKRSplitting

end AddCommGroup

namespace IsAddPGroup

open _root_.PaperLib.AddCommGroup
open _root_.AddCommGroup
open _root_.IsAddPGroup

private lemma davenportConstant_prod_zmod_pGroup {p : ℕ} (hp : p.Prime)
    {K : Type*} [AddCommGroup K] [Finite K] (hK : IsAddPGroup p K) (n : ℕ) [NeZero n]
    (hn : ∃ k : ℕ, n = p ^ k) :
    davenportConstant (K × ZMod n) = davenportConstant K + n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hn with ⟨k, rfl⟩
  have hZ : IsAddPGroup p (ZMod (p ^ k)) := IsAddPGroup.of_card (Nat.card_zmod (p ^ k))
  have hprod : IsAddPGroup p (K × ZMod (p ^ k)) := fun x ↦ by
    obtain ⟨k₁, hk₁⟩ := hK x.1
    obtain ⟨k₂, hk₂⟩ := hZ x.2
    refine ⟨k₁ + k₂, Prod.ext ?_ ?_⟩
    · change (p ^ (k₁ + k₂)) • x.1 = 0; rw [pow_add, mul_comm, mul_nsmul', hk₁, nsmul_zero]
    · change (p ^ (k₁ + k₂)) • x.2 = 0; rw [pow_add, mul_nsmul', hk₂, nsmul_zero]
  let N := (Nat.card (K × ZMod (p ^ k))).factorization p
  have hcard_prod : Nat.card (K × ZMod (p ^ k)) = Nat.card K * p ^ k := by
    rw [Nat.card_prod, Nat.card_zmod]
  have hN_K : (Nat.card K).factorization p ≤ N := by
    change (Nat.card K).factorization p ≤ (Nat.card (K × ZMod (p ^ k))).factorization p
    rw [hcard_prod, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero k hp.ne_zero),
      Finsupp.add_apply]
    exact Nat.le_add_right _ _
  have hN_Z : (Nat.card (ZMod (p ^ k))).factorization p ≤ N := by
    change (Nat.card (ZMod (p ^ k))).factorization p ≤ (Nat.card (K × ZMod (p ^ k))).factorization p
    rw [hcard_prod, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero k hp.ne_zero),
      Finsupp.add_apply, Nat.card_zmod]
    exact Nat.le_add_left _ _
  have hD_prod := hprod.davenportConstant_eq_one_add_sum_ulmInvariant hp (N := N) le_rfl
  have hD_K := hK.davenportConstant_eq_one_add_sum_ulmInvariant hp hN_K
  have hD_Z : p ^ k =
      1 + ∑ j ∈ Finset.range N, ulmInvariant (ZMod (p ^ k)) p j * (p ^ (j + 1) - 1) := by
    simpa [davenportConstant_zmod] using hZ.davenportConstant_eq_one_add_sum_ulmInvariant hp hN_Z
  have hsum :
      ∑ j ∈ Finset.range N, ulmInvariant (K × ZMod (p ^ k)) p j * (p ^ (j + 1) - 1) =
        (∑ j ∈ Finset.range N, ulmInvariant K p j * (p ^ (j + 1) - 1)) +
          ∑ j ∈ Finset.range N, ulmInvariant (ZMod (p ^ k)) p j * (p ^ (j + 1) - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ulmInvariant_prod hp j, add_mul]
  rw [hsum] at hD_prod
  omega

/-- Lower bound for $\eta(G)$ on finite abelian $p$-groups:
$2\mathsf{D}(G) - \exp(G) \le \eta(G)$. -/
theorem two_mul_davenportConstant_sub_exponent_le_etaConstant {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    2 * davenportConstant G - AddMonoid.exponent G ≤ AddCommGroup.etaConstant G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, _, _, hdvd, ⟨e⟩⟩ := exists_prod_zmod_exponent_addEquiv G
  have hK : IsAddPGroup p K :=
    hG.of_injective (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl K _))
      (e.symm.injective.comp fun _ _ h ↦ (Prod.mk.inj h).1)
  have : NeZero (AddMonoid.exponent G) :=
    ⟨(Nat.pos_of_ne_zero (AddMonoid.exponent_ne_zero_of_finite (G := G))).ne'⟩
  have hD : davenportConstant G = davenportConstant K + AddMonoid.exponent G - 1 := by
    rw [davenportConstant_congr e]
    exact davenportConstant_prod_zmod_pGroup hp hK (AddMonoid.exponent G) hG.exists_exponent_eq_pow
  have hEta : 2 * (davenportConstant K - 1) + AddMonoid.exponent G ≤ etaConstant G := by
    rw [etaConstant_congr e]
    exact two_mul_davenport_sub_one_add_exp_le_eta_prod_zmod
      K (AddMonoid.exponent G) hdvd
  have hDK := one_le_davenportConstant K
  have hexp_pos : 1 ≤ AddMonoid.exponent G := Nat.succ_le_of_lt (AddMonoid.exponent_pos.mpr
    (AddMonoid.ExponentExists.of_finite (G := G)))
  omega

/-- Lower bound for $\mathsf{s}(G)$ on finite abelian $p$-groups:
$2\mathsf{D}(G) - 1 \le \mathsf{s}(G)$. -/
theorem two_mul_davenportConstant_sub_one_le_egzConstant {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    2 * davenportConstant G - 1 ≤ AddCommGroup.egzConstant G := by
  have hEta := two_mul_davenportConstant_sub_exponent_le_etaConstant hp hG
  have hEgz := etaConstant_add_exponent_sub_one_le_egzConstant G
  have hExp := exponent_le_davenportConstant G
  have hD := one_le_davenportConstant G
  have hEtaPos := etaConstant_pos G
  omega

end IsAddPGroup

namespace AddCommGroup

open _root_.AddCommGroup

section QuotientAndInterval

private lemma egzConstant_ge_exponent (G : Type*) [AddCommGroup G] [Finite G] :
    AddMonoid.exponent G ≤ egzConstant G := by
  have h1 := exponent_le_davenportConstant G
  have h2 := davenportConstant_le_etaConstant G
  have h3 := etaConstant_add_exponent_sub_one_le_egzConstant G
  have h4 := etaConstant_pos G
  have h5 := exponent_pos_of_finite (G := G)
  omega

private lemma exists_disjoint_zeroSumSubseq_list {G : Type*} [AddCommGroup G] [Finite G]
    (k : ℕ) (hk : k = AddMonoid.exponent G) {S : Multiset G}
    {m : ℕ} (hS : m * k + (egzConstant G - k) ≤ S.card) :
    ∃ Λ : List (Multiset G),
      Λ.length = m ∧ Λ.sum ≤ S ∧ ∀ T ∈ Λ, T.card = k ∧ T.sum = 0 := by
  subst hk
  induction m generalizing S with
  | zero => exact ⟨[], rfl, Multiset.zero_le S, by simp⟩
  | succ m ih =>
    have hEgz_ge : AddMonoid.exponent G ≤ egzConstant G := egzConstant_ge_exponent G
    have hEgz_le : egzConstant G ≤ S.card := by rw [add_mul, one_mul] at hS; omega
    obtain ⟨T, hTS, hTcard, hTsum⟩ := hasZeroSumSubseq_of_egzConstant_le hEgz_le
    rcases Multiset.le_iff_exists_add.mp hTS with ⟨R, rfl⟩
    have hR : m * AddMonoid.exponent G + (egzConstant G - AddMonoid.exponent G) ≤ R.card := by
      rw [Multiset.card_add, hTcard, add_mul, one_mul] at hS; omega
    rcases ih hR with ⟨Λ, hlen, hsum, hΛ⟩
    refine ⟨T :: Λ, by simp [hlen], by rw [List.sum_cons]; exact add_le_add le_rfl hsum, ?_⟩
    rintro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · exact ⟨hTcard, hTsum⟩
    · exact hΛ U hU

private lemma list_sum_le_of_subperm {α : Type*} {L₁ L₂ : List (Multiset α)}
    (h : List.Subperm L₁ L₂) : L₁.sum ≤ L₂.sum := by
  rcases h with ⟨L', hperm, hsub⟩
  have h2 : ∀ {A B : List (Multiset α)}, A.Sublist B → A.sum ≤ B.sum := fun hA ↦ by
    induction hA with
    | slnil => exact le_rfl
    | cons _ _ ih => exact ih.trans (Multiset.le_add_left _ _)
    | cons_cons _ _ ih => rw [List.sum_cons, List.sum_cons]; exact add_le_add le_rfl ih
  exact hperm.sum_eq.symm ▸ h2 hsub

/-- **Quotient inductive bound (Geroldinger 2009, Lemma 4.2.5)**: if $L \le G$ satisfies
$\exp(G) = \exp(L)\,\exp(G/L)$, then
$\mathsf{s}(G) \le (\mathsf{s}(L) - 1)\exp(G/L) + \mathsf{s}(G/L)$. -/
theorem egzConstant_le_of_exponent_eq_mul_quotient {G : Type*} [AddCommGroup G] [Finite G]
    (L : AddSubgroup G)
    (hexp : AddMonoid.exponent G = AddMonoid.exponent L * AddMonoid.exponent (G ⧸ L)) :
    egzConstant G ≤ (egzConstant L - 1) * AddMonoid.exponent (G ⧸ L) + egzConstant (G ⧸ L) := by
  classical
  let m := AddMonoid.exponent L
  let k := AddMonoid.exponent (G ⧸ L)
  have hEgzQ_ge : k ≤ egzConstant (G ⧸ L) := egzConstant_ge_exponent (G ⧸ L)
  have hbound_pos : 0 < (egzConstant L - 1) * k + egzConstant (G ⧸ L) := by
    have := egzConstant_pos (G ⧸ L); omega
  rw [egzConstant_le_iff]
  refine ⟨hbound_pos, fun S hS ↦ ?_⟩
  let π : G →+ G ⧸ L := QuotientAddGroup.mk' L
  have hS_proj : egzConstant L * k + (egzConstant (G ⧸ L) - k) ≤ (S.map π).card := by
    rw [Multiset.card_map]
    have heq : egzConstant L * k + (egzConstant (G ⧸ L) - k) =
        (egzConstant L - 1) * k + egzConstant (G ⧸ L) := by
      calc
        egzConstant L * k + (egzConstant (G ⧸ L) - k)
          = (egzConstant L - 1 + 1) * k + (egzConstant (G ⧸ L) - k) := by
              rw [Nat.sub_add_cancel (egzConstant_pos L)]
        _ = (egzConstant L - 1) * k + (k + (egzConstant (G ⧸ L) - k)) := by
              rw [add_mul, one_mul, add_assoc]
        _ = (egzConstant L - 1) * k + egzConstant (G ⧸ L) := by rw [Nat.add_sub_cancel' hEgzQ_ge]
    exact heq.symm ▸ hS
  obtain ⟨Λ', hΛ'_len, hΛ'_sum, hΛ'⟩ := exists_disjoint_zeroSumSubseq_list k rfl hS_proj
  have hLift : ∀ (L' : List (Multiset (G ⧸ L))) {S₀ : Multiset G},
      L'.sum ≤ S₀.map π → (∀ T' ∈ L', T'.card = k ∧ T'.sum = 0) →
      ∃ Λ : List (Multiset G), Λ.length = L'.length ∧ Λ.sum ≤ S₀ ∧
        ∀ T ∈ Λ, T.card = k ∧ T.sum ∈ L := by
    intro L'
    induction L' with
    | nil => intro S₀ _ _; exact ⟨[], rfl, Multiset.zero_le S₀, by simp⟩
    | cons T' tl ih =>
      intro S₀ hsum hT'
      rw [List.sum_cons] at hsum
      have hT'le : T' ≤ S₀.map π := (Multiset.le_add_right T' tl.sum).trans hsum
      rcases Multiset.exists_le_of_le_map π hT'le with ⟨T, hTS₀, rfl⟩
      rcases Multiset.le_iff_exists_add.mp hTS₀ with ⟨R, rfl⟩
      rw [Multiset.map_add, Multiset.add_le_add_iff_left] at hsum
      rcases ih hsum (fun U hU ↦ hT' U (List.mem_cons_of_mem _ hU)) with ⟨Λ, hlen, hΛsum, hΛ⟩
      have hTprop := hT' (T.map π) List.mem_cons_self
      have hTmem : T.sum ∈ L := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change π T.sum = 0
        rw [_root_.map_multiset_sum π T, hTprop.2]
      exact ⟨T :: Λ, by simp [hlen], by rw [List.sum_cons]; exact add_le_add le_rfl hΛsum,
        fun U hU ↦ by
          rcases List.mem_cons.mp hU with rfl | hU
          · exact ⟨by simpa using hTprop.1, hTmem⟩
          · exact hΛ U hU⟩
  obtain ⟨Λ, hΛ_len, hΛ_sum, hΛ⟩ := hLift Λ' hΛ'_sum hΛ'
  let f : Multiset G → L := fun T ↦ if h : T.sum ∈ L then ⟨T.sum, h⟩ else 0
  have hf_val (T : Multiset G) (hT : T ∈ Λ) : ((f T : L) : G) = T.sum := by
    simp [f, (hΛ T hT).2]
  let sumsL : Multiset L := (Λ : Multiset (Multiset G)).map f
  have hsumsL_card : egzConstant L ≤ sumsL.card := by simp [sumsL, hΛ_len, hΛ'_len]
  obtain ⟨Ω, hΩ_le, hΩ_card, hΩ_sum⟩ := hasZeroSumSubseq_of_egzConstant_le hsumsL_card
  rcases Multiset.exists_le_of_le_map f hΩ_le with ⟨Λ₀, hΛ₀_le, rfl⟩
  obtain ⟨L₀, rfl⟩ := Quot.exists_rep Λ₀
  have hL₀_sub : ∀ T ∈ L₀, T ∈ Λ := fun T hT ↦
    Multiset.mem_coe.mp (Multiset.mem_of_le hΛ₀_le (Multiset.mem_coe.mpr hT))
  have hL₀_len : L₀.length = m := by simpa using hΩ_card
  have hL₀_sum_le : L₀.sum ≤ S :=
    (list_sum_le_of_subperm (Multiset.coe_le.mp hΛ₀_le)).trans hΛ_sum
  have hL₀_card : L₀.sum.card = AddMonoid.exponent G := by
    rw [Multiset.card_sum_list (fun T hT ↦ (hΛ T (hL₀_sub T hT)).1), hL₀_len, hexp]
  have hL₀_zero : L₀.sum.sum = 0 := by
    rw [Multiset.sum_sum_list]
    have hcoe : (L₀.map f : Multiset L).sum = 0 := by simpa [← Multiset.map_coe] using hΩ_sum
    have hmap_sub : (L₀.map (fun T ↦ (f T : G))).sum = (L₀.map Multiset.sum).sum :=
      congrArg List.sum (List.map_congr_left fun T hT ↦ hf_val T (hL₀_sub T hT))
    have hsum_eq : ∀ L₁ : List (Multiset G),
        (L₁.map (fun T ↦ (f T : G))).sum = L.subtype (L₁.map f).sum := fun L₁ ↦ by
      induction L₁ with
      | nil => simp
      | cons T tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, ih]; rfl
    rw [← hmap_sub, hsum_eq L₀, ← Multiset.sum_coe, hcoe, map_zero]
  exact ⟨L₀.sum, hL₀_sum_le, hL₀_card, hL₀_zero⟩

/-- Strict monotonicity of $\mathsf{s}_{[j, \exp(G)]}(G)$ in $j \in [1, \exp(G) - 1]$. -/
theorem zeroSumConstant_Icc_lt_succ {G : Type*} [AddCommGroup G] [Finite G] {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j < AddMonoid.exponent G) :
    zeroSumConstant G (Set.Icc j (AddMonoid.exponent G)) <
      zeroSumConstant G (Set.Icc (j + 1) (AddMonoid.exponent G)) := by
  have hne_j := zeroSumConstant_set_nonempty_of_exists_exponent_dvd (G := G)
    (L := Set.Icc j (AddMonoid.exponent G))
    ⟨AddMonoid.exponent G, ⟨hjn.le, le_rfl⟩, exponent_pos_of_finite, dvd_rfl⟩
  have hne_succ := zeroSumConstant_set_nonempty_of_exists_exponent_dvd (G := G)
    (L := Set.Icc (j + 1) (AddMonoid.exponent G))
    ⟨AddMonoid.exponent G, ⟨hjn, le_rfl⟩, exponent_pos_of_finite, dvd_rfl⟩
  have h0_j : (0 : ℕ) ∉ Set.Icc j (AddMonoid.exponent G) := by simp; omega
  obtain ⟨S, hScard, hSnot⟩ := exists_not_hasZeroSumSubseqIn_zeroSumConstant_sub_one hne_j h0_j
  let T : Multiset G := S + {0}
  have hpos_j := zeroSumConstant_pos hne_j
  have hTcard : T.card = zeroSumConstant G (Set.Icc j (AddMonoid.exponent G)) := by
    simp only [T, Multiset.card_add, Multiset.card_singleton, hScard]; omega
  have hTnot :
      ¬ Multiset.HasZeroSumSubseqIn (Set.Icc (j + 1) (AddMonoid.exponent G)) T := by
    rintro ⟨U, hUT, hUcard, hUsum⟩
    rcases Multiset.le_add_decomp hUT with ⟨U₁, U₂, hU₁S, hU₂0, rfl⟩
    rcases Multiset.le_singleton.mp hU₂0 with rfl | rfl
    · simp only [Multiset.add_zero] at hUcard hUsum
      exact hSnot ⟨U₁, hU₁S, ⟨by have := hUcard.1; omega, hUcard.2⟩, hUsum⟩
    · simp only [Multiset.card_add, Multiset.card_singleton, Multiset.sum_add,
        Multiset.sum_singleton, add_zero] at hUcard hUsum
      exact hSnot ⟨U₁, hU₁S, ⟨by have := hUcard.1; omega, by have := hUcard.2; omega⟩, hUsum⟩
  rw [← hTcard]
  exact (lt_zeroSumConstant_iff hne_succ (by simp)).mpr ⟨T, rfl, hTnot⟩

/-- Lower bound on $\mathsf{s}_{[j, \exp(G)]}(G)$:
$\eta(G) + j - 1 \le \mathsf{s}_{[j, \exp(G)]}(G)$ for $1 \le j \le \exp(G)$. -/
theorem etaConstant_add_sub_one_le_zeroSumConstant_Icc {G : Type*} [AddCommGroup G] [Finite G]
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ AddMonoid.exponent G) :
    etaConstant G + j - 1 ≤ zeroSumConstant G (Set.Icc j (AddMonoid.exponent G)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj1 with h1 | hj1'
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [etaConstant_def]
      have hpos := etaConstant_pos G
      rw [etaConstant_def] at hpos
      change zeroSumConstant G (Set.Icc 1 (AddMonoid.exponent G)) + 1 - 1 ≤
        zeroSumConstant G (Set.Icc 1 (AddMonoid.exponent G))
      omega
    · have ih' := ih (by omega) (by omega)
      have hlt :=
        zeroSumConstant_Icc_lt_succ (G := G) (by omega) (by omega : j < AddMonoid.exponent G)
      have hpos := etaConstant_pos G
      omega

/-- Upper bound on $\mathsf{s}_{[j, \exp(G)]}(G)$:
$\mathsf{s}_{[j, \exp(G)]}(G) \le \mathsf{s}(G) - \exp(G) + j$ for $1 \le j \le \exp(G)$. -/
theorem zeroSumConstant_Icc_le_egzConstant_sub_exponent_add {G : Type*} [AddCommGroup G] [Finite G]
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ AddMonoid.exponent G) :
    zeroSumConstant G (Set.Icc j (AddMonoid.exponent G)) ≤
      egzConstant G - AddMonoid.exponent G + j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjn
  induction k generalizing j with
  | zero =>
    have hjeq : j = AddMonoid.exponent G := by omega
    subst hjeq
    rw [Set.Icc_self, ← egzConstant_def]
    have hge := egzConstant_ge_exponent G
    omega
  | succ k ih =>
    have hlt := zeroSumConstant_Icc_lt_succ (G := G) hj1 (by omega)
    have ih' := ih (j := j + 1) (by omega) (by omega) (by omega)
    have hge := egzConstant_ge_exponent G
    omega

/-- Under Gao's conjecture, $\mathsf{s}_{[j, \exp(G)]}(G) = \eta(G) + j - 1$ for every
$1 \le j \le \exp(G)$. -/
theorem zeroSumConstant_Icc_eq_of_gaoConjecture {G : Type*} [AddCommGroup G] [Finite G]
    (hgao : GaoConjecture G) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ AddMonoid.exponent G) :
    zeroSumConstant G (Set.Icc j (AddMonoid.exponent G)) = etaConstant G + j - 1 := by
  have h1 := etaConstant_add_sub_one_le_zeroSumConstant_Icc hj1 hjn
  have h2 := zeroSumConstant_Icc_le_egzConstant_sub_exponent_add hj1 hjn
  rw [gaoConjecture_iff] at hgao
  have hEta := etaConstant_pos G
  have hExp := exponent_pos_of_finite (G := G)
  omega

end QuotientAndInterval

end AddCommGroup

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

namespace AddCommGroup

open _root_.AddCommGroup

/-- Concrete evaluation $\eta(\mathbb{Z}/3\mathbb{Z}) = 3$. -/
theorem etaConstant_zmod_three : etaConstant (ZMod 3) = 3 := etaConstant_zmod 3

/-- Concrete evaluation $\mathsf{s}(\mathbb{Z}/3\mathbb{Z}) = 5$. -/
theorem egzConstant_zmod_three : egzConstant (ZMod 3) = 5 := egzConstant_zmod 3

/-- Concrete sharpness lower bound
$7 \le \eta(\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z})$. -/
theorem seven_le_etaConstant_zmod_three_prod : 7 ≤ etaConstant (ZMod 3 × ZMod 3) := by
  have hdvd : AddMonoid.exponent (ZMod 3) ∣ 3 := by rw [ZMod.exponent]
  have h :=
    two_mul_davenport_sub_one_add_exp_le_eta_prod_zmod (ZMod 3) 3 hdvd
  have hd : davenportConstant (ZMod 3) = 3 := davenportConstant_zmod 3
  omega

/-- Concrete sharpness lower bound
$9 \le \mathsf{s}(\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z})$. -/
theorem nine_le_egzConstant_zmod_three_prod : 9 ≤ egzConstant (ZMod 3 × ZMod 3) := by
  have hdvd : AddMonoid.exponent (ZMod 3) ∣ 3 := by rw [ZMod.exponent]
  have h :=
    two_mul_davenport_sub_one_add_two_mul_exp_sub_one_le_egz_prod_zmod
      (ZMod 3) 3 hdvd
  have hd : davenportConstant (ZMod 3) = 3 := davenportConstant_zmod 3
  omega

end AddCommGroup

end PaperLib

end
