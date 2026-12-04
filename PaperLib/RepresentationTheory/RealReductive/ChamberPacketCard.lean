module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Weyl Chamber Cosets, Minimal Blattner Types, and Discrete Packet Cardinality for $U(p, q)$

Combinatorial and weight-lattice structure of discrete-series $L$-packets for $U(p, q)$ following
Vogan and Zuckerman (1984), Knapp and Vogan (1995), and Gross and Wallach (1996):
1. Weyl chamber cosets $S_{p + q} / (S_p \times S_q)$, $(p, q)$-shuffles, and $\binom{p + q}{p}$.
2. Harish-Chandra parameters, compact signature, and minimal Blattner $K$-type separation.
3. Hodge bidegree partition $r(I) + s(I) = p q$, conjugate symmetry, $U(2, 1)$/$U(2, 2)$ packets,
   and sharpness (middle Blattner separation, wall collision, and compact collapse).
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.ChamberPacketCard

/-! ### Part 1: Weyl Chamber Cosets, Shuffles, and Exact Binomial Cardinality -/

/-- Finite set of $p$-element compact-coordinate subsets indexing Weyl chambers of $U(p, q)$. -/
def chamberSet (p q : ℕ) : Finset (Finset (Fin (p + q))) :=
  Finset.powersetCard p Finset.univ

/-- Membership in the Weyl chamber index set holds if and only if the subset has size $p$. -/
@[simp]
theorem mem_chamberSet {p q : ℕ} {I : Finset (Fin (p + q))} :
    I ∈ chamberSet p q ↔ I.card = p := by
  simp [chamberSet]

/-- Exact binomial cardinality $\binom{p + q}{p}$ of $p$-subsets and of the chamber set. -/
theorem card_chamberSet (p q : ℕ) :
    (Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))).card = Nat.choose (p + q) p ∧
      (chamberSet p q).card = Nat.choose (p + q) p := by
  have hpow : (Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))).card =
      Nat.choose (p + q) p := by rw [Finset.card_powersetCard, Finset.card_fin]
  exact ⟨hpow, hpow⟩

/-- Complementary $q$-element subset $I^c \subseteq \mathrm{Fin}(p + q)$ of $U(q)$ coordinates. -/
def complChamber {p q : ℕ} (I : Finset (Fin (p + q))) : Finset (Fin (p + q)) := Iᶜ

private theorem card_add_compl_fin {n : ℕ} (I : Finset (Fin n)) : I.card + Iᶜ.card = n := by
  rw [Finset.card_add_card_compl, Fintype.card_fin]

/-- Complement involution and $q$-element cardinality for every chamber $I$ of $U(p, q)$. -/
theorem card_complChamber {p q : ℕ} {I : Finset (Fin (p + q))} (hI : I ∈ chamberSet p q) :
    complChamber (complChamber I) = I ∧
      (complChamber I).card = q ∧
      complChamber I ∈ Finset.powersetCard q (Finset.univ : Finset (Fin (p + q))) := by
  have hp : I.card = p := mem_chamberSet.mp hI
  have hsum := card_add_compl_fin I
  have hq : (complChamber I).card = q := by
    unfold complChamber
    omega
  exact ⟨by simp [complChamber], hq, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hq⟩⟩

/-- Canonical equivalence between $(p, q)$-chambers and $(q, p)$-chambers via complementation. -/
def complSwapEquiv (p q : ℕ) :
    {I // I ∈ chamberSet p q} ≃ {J // J ∈ chamberSet q p} where
  toFun x := ⟨(complChamber x.1).map (finCongr (Nat.add_comm p q)).toEmbedding, by
    rw [mem_chamberSet, Finset.card_map]
    exact (card_complChamber x.2).2.1⟩
  invFun y := ⟨(complChamber y.1).map (finCongr (Nat.add_comm q p)).toEmbedding, by
    rw [mem_chamberSet, Finset.card_map]
    exact (card_complChamber y.2).2.1⟩
  left_inv _ := Subtype.ext (by
    ext k
    simp [complChamber, finCongr])
  right_inv _ := Subtype.ext (by
    ext k
    simp [complChamber, finCongr])

/-- Signature symmetry $\binom{p + q}{p} = \binom{p + q}{q}$ proved via the complement bijection. -/
theorem choose_symm_compl (p q : ℕ) : Nat.choose (p + q) p = Nat.choose (p + q) q := by
  have heq := Fintype.card_congr (complSwapEquiv p q)
  rw [Fintype.card_coe, Fintype.card_coe, (card_chamberSet p q).2, (card_chamberSet q p).2] at heq
  rwa [Nat.add_comm q p] at heq

/-- Holomorphic chamber subset $\{0, \dots, p - 1\} \subseteq \mathrm{Fin}(p + q)$. -/
def holoChamber (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.map ⟨Fin.castAdd q, Fin.castAdd_injective p q⟩

/-- Coordinate characterization of the holomorphic chamber $\{0, \dots, p - 1\}$. -/
@[simp]
theorem mem_holoChamber {p q : ℕ} {k : Fin (p + q)} : k ∈ holoChamber p q ↔ (k : ℕ) < p := by
  simp only [holoChamber, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isLt, fun hk => ⟨⟨(k : ℕ), hk⟩, Fin.ext rfl⟩⟩

/-- The holomorphic chamber belongs to the discrete-series chamber set for all $p, q$. -/
theorem holoChamber_mem (p q : ℕ) : holoChamber p q ∈ chamberSet p q := by
  rw [mem_chamberSet, holoChamber, Finset.card_map, Finset.card_fin]

/-- Anti-holomorphic chamber subset $\{q, \dots, p + q - 1\} \subseteq \mathrm{Fin}(p + q)$. -/
def antiChamber (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.map ⟨fun u : Fin p => ⟨q + (u : ℕ), by omega⟩, fun u₁ u₂ h => by
    have hval : q + (u₁ : ℕ) = q + (u₂ : ℕ) := congrArg Fin.val h
    exact Fin.ext (by omega)⟩

/-- Coordinate characterization of the anti-holomorphic chamber $\{q, \dots, p + q - 1\}$. -/
@[simp]
theorem mem_antiChamber {p q : ℕ} {k : Fin (p + q)} : k ∈ antiChamber p q ↔ q ≤ (k : ℕ) := by
  simp only [antiChamber, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨u, hu⟩ => ?_, fun hk => ⟨⟨(k : ℕ) - q, by omega⟩, Fin.ext ?_⟩⟩
  · have hval : q + (u : ℕ) = (k : ℕ) := congrArg Fin.val hu
    omega
  · change q + ((k : ℕ) - q) = (k : ℕ)
    omega

/-- The anti-holomorphic chamber belongs to the discrete-series chamber set for all $p, q$. -/
theorem antiChamber_mem (p q : ℕ) : antiChamber p q ∈ chamberSet p q := by
  rw [mem_chamberSet, antiChamber, Finset.card_map, Finset.card_fin]

/-- Unconditional strict positivity $1 \le \binom{p + q}{p}$ for all $p, q \in \mathbb{N}$. -/
theorem one_le_choose_add (p q : ℕ) :
    1 ≤ Nat.choose (p + q) p ∧ 1 ≤ (chamberSet p q).card := by
  have hpos : 0 < (chamberSet p q).card :=
    Finset.card_pos.mpr ⟨holoChamber p q, holoChamber_mem p q⟩
  have hcard := (card_chamberSet p q).2
  omega

/-- Noncompact signatures $p, q \ge 1$ have distinct extremal chambers and at least $2$ chambers. -/
theorem two_le_choose_of_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    holoChamber p q ≠ antiChamber p q ∧
      2 ≤ Nat.choose (p + q) p ∧ 2 ≤ (chamberSet p q).card := by
  have hne : holoChamber p q ≠ antiChamber p q := fun heq => by
    have hz_holo : (⟨0, by omega⟩ : Fin (p + q)) ∈ holoChamber p q := mem_holoChamber.mpr hp
    have hz_anti : q ≤ 0 := mem_antiChamber.mp (heq ▸ hz_holo)
    omega
  have hgt : 1 < (chamberSet p q).card := Finset.one_lt_card_iff.mpr
    ⟨holoChamber p q, antiChamber p q, holoChamber_mem p q, antiChamber_mem p q, hne⟩
  have hcard := (card_chamberSet p q).2
  exact ⟨hne, by omega, by omega⟩

/-- Guarded Pascal wall recurrence for $\binom{p + q}{p}$ when $1 \le p$ and $1 \le q$. -/
theorem choose_wall_recurrence {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Nat.choose (p + q) p = Nat.choose (p - 1 + q) (p - 1) + Nat.choose (p + (q - 1)) p ∧
      (chamberSet p q).card = (chamberSet (p - 1) q).card + (chamberSet p (q - 1)).card := by
  have hrec : Nat.choose (p + q) p =
      Nat.choose (p - 1 + q) (p - 1) + Nat.choose (p + (q - 1)) p := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [show p' + 1 + (q' + 1) = (p' + q' + 1) + 1 by omega,
      show p' + 1 - 1 + (q' + 1) = p' + q' + 1 by omega,
      show p' + 1 + (q' + 1 - 1) = p' + q' + 1 by omega]
    simpa using Nat.choose_succ_succ' (p' + q' + 1) p'
  refine ⟨hrec, ?_⟩
  rw [(card_chamberSet p q).2, (card_chamberSet (p - 1) q).2, (card_chamberSet p (q - 1)).2]
  exact hrec

/-- Natural left action of the Weyl group $S_{p + q}$ on subsets of $\mathrm{Fin}(p + q)$. -/
def permActChamber {p q : ℕ} (σ : Equiv.Perm (Fin (p + q)))
    (I : Finset (Fin (p + q))) : Finset (Fin (p + q)) := I.map σ.toEmbedding

/-- Membership characterization for the Weyl permutation action on subsets. -/
@[simp]
theorem mem_permActChamber {p q : ℕ} (σ : Equiv.Perm (Fin (p + q)))
    (I : Finset (Fin (p + q))) (k : Fin (p + q)) :
    k ∈ permActChamber σ I ↔ σ.symm k ∈ I := by
  simp only [permActChamber, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ by simpa using ha, fun hk => ⟨σ.symm k, hk, σ.apply_symm_apply k⟩⟩

/-- Group action laws and chamber-set invariance for the Weyl permutation action. -/
theorem permActChamber_laws {p q : ℕ} (σ τ : Equiv.Perm (Fin (p + q)))
    (I : Finset (Fin (p + q))) :
    permActChamber 1 I = I ∧
      permActChamber (σ * τ) I = permActChamber σ (permActChamber τ I) ∧
      (I ∈ chamberSet p q → permActChamber σ I ∈ chamberSet p q) := by
  refine ⟨by ext k
             rw [mem_permActChamber]
             rfl, by ext k
                     simp [Equiv.Perm.mul_def], fun hI => ?_⟩
  rw [mem_chamberSet] at hI ⊢
  rw [permActChamber, Finset.card_map, hI]

/-- Canonical shuffle permutation of $I \subseteq \mathrm{Fin}\ n$ enumerating $I$ then $I^c$. -/
def chamberShuffle {n : ℕ} (I : Finset (Fin n)) : Equiv.Perm (Fin n) where
  toFun k :=
    if hk : (k : ℕ) < I.card then (I.orderIsoOfFin rfl ⟨(k : ℕ), hk⟩ : Fin n)
    else (Iᶜ.orderIsoOfFin rfl ⟨(k : ℕ) - I.card, by
      have hsum := card_add_compl_fin I
      omega⟩ : Fin n)
  invFun x :=
    if hx : x ∈ I then
      let u := (I.orderIsoOfFin rfl).symm ⟨x, hx⟩
      ⟨(u : ℕ), by
        have := card_add_compl_fin I
        have := u.isLt
        omega⟩
    else
      let v := (Iᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩
      ⟨I.card + (v : ℕ), by
        have := card_add_compl_fin I
        have := v.isLt
        omega⟩
  left_inv k := by
    dsimp only
    split_ifs with hk hmem hmem2
    · apply Fin.ext
      have hsub : (⟨((I.orderIsoOfFin rfl) ⟨(k : ℕ), hk⟩ : Fin n), hmem⟩ : {x // x ∈ I}) =
          (I.orderIsoOfFin rfl) ⟨(k : ℕ), hk⟩ := Subtype.ext rfl
      have hval : (((I.orderIsoOfFin rfl).symm
          ⟨((I.orderIsoOfFin rfl) ⟨(k : ℕ), hk⟩ : Fin n), hmem⟩ : Fin I.card) : ℕ) = (k : ℕ) := by
        rw [hsub, OrderIso.symm_apply_apply]
      exact hval
    · exact False.elim (hmem ((I.orderIsoOfFin rfl ⟨(k : ℕ), hk⟩).2))
    · exact False.elim ((Finset.mem_compl.mp (((Iᶜ.orderIsoOfFin rfl) _).2)) hmem2)
    · apply Fin.ext
      have hsum := card_add_compl_fin I
      let idx : Fin Iᶜ.card := ⟨(k : ℕ) - I.card, by omega⟩
      have hsub : (⟨((Iᶜ.orderIsoOfFin rfl) idx : Fin n), Finset.mem_compl.mpr hmem2⟩ :
          {x // x ∈ Iᶜ}) = (Iᶜ.orderIsoOfFin rfl) idx := Subtype.ext rfl
      have hval : (((Iᶜ.orderIsoOfFin rfl).symm
          ⟨((Iᶜ.orderIsoOfFin rfl) idx : Fin n), Finset.mem_compl.mpr hmem2⟩ : Fin Iᶜ.card) : ℕ) =
          (k : ℕ) - I.card := by
        rw [hsub, OrderIso.symm_apply_apply]
      change I.card + _ = (k : ℕ)
      rw [hval]
      omega
  right_inv x := by
    dsimp only
    split_ifs with hx hlt1 hlt2
    · rw [show (⟨(((I.orderIsoOfFin rfl).symm ⟨x, hx⟩ : Fin I.card) : ℕ), hlt1⟩ : Fin I.card) =
        (I.orderIsoOfFin rfl).symm ⟨x, hx⟩ from Fin.ext rfl, OrderIso.apply_symm_apply]
    · exact False.elim (hlt1 ((I.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt)
    · dsimp only at hlt2
      omega
    · dsimp only
      let v := (Iᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩
      have hfin : (⟨I.card + (v : ℕ) - I.card, by
          have := v.isLt
          omega⟩ : Fin Iᶜ.card) = v := Fin.ext (Nat.add_sub_cancel_left _ _)
      change ((Iᶜ.orderIsoOfFin rfl) ⟨I.card + (v : ℕ) - I.card, _⟩ : Fin n) = x
      rw [hfin, OrderIso.apply_symm_apply]

private theorem chamberShuffle_lt_eq {n : ℕ} (I : Finset (Fin n)) {k : Fin n}
    (hk : (k : ℕ) < I.card) : chamberShuffle I k = I.orderEmbOfFin rfl ⟨(k : ℕ), hk⟩ := by
  simp only [chamberShuffle, Equiv.coe_fn_mk, hk, ↓reduceDIte, Finset.coe_orderIsoOfFin_apply]

private theorem chamberShuffle_ge_eq {n : ℕ} (I : Finset (Fin n)) {k : Fin n}
    (hk : I.card ≤ (k : ℕ)) : chamberShuffle I k = Iᶜ.orderEmbOfFin rfl ⟨(k : ℕ) - I.card, by
      have hsum := card_add_compl_fin I
      omega⟩ := by
  have hnot : ¬ (k : ℕ) < I.card := by omega
  simp only [chamberShuffle, Equiv.coe_fn_mk, hnot, ↓reduceDIte, Finset.coe_orderIsoOfFin_apply]

private theorem chamberShuffle_mem_iff {n : ℕ} (I : Finset (Fin n)) (k : Fin n) :
    chamberShuffle I k ∈ I ↔ (k : ℕ) < I.card := by
  refine ⟨fun hmem => ?_, fun hk => ?_⟩
  · by_contra hnot
    rw [chamberShuffle_ge_eq I (by omega)] at hmem
    exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl _)) hmem
  · rw [chamberShuffle_lt_eq I hk]
    exact Finset.orderEmbOfFin_mem I rfl _

/-- Minimal-length $(p, q)$-shuffle coset condition strictly preserving order on both blocks. -/
def IsPQShuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  (∀ u₁ u₂ : Fin p, u₁ < u₂ → σ (Fin.castAdd q u₁) < σ (Fin.castAdd q u₂)) ∧
    (∀ v₁ v₂ : Fin q, v₁ < v₂ → σ (Fin.natAdd p v₁) < σ (Fin.natAdd p v₂))

/-- The identity permutation is a $(p, q)$-shuffle for every signature $(p, q)$. -/
theorem isPQShuffle_one (p q : ℕ) : IsPQShuffle p q 1 := by
  refine ⟨fun _ _ hu => hu, fun v₁ v₂ hv => ?_⟩
  simp only [Equiv.Perm.coe_one, id_eq, Fin.lt_def, Fin.val_natAdd]
  have hlt : (v₁ : ℕ) < (v₂ : ℕ) := hv
  omega

/-- Canonical shuffle of $I \in \mathrm{chamberSet}(p, q)$ maps $\{0, \dots, p - 1\}$ onto $I$. -/
theorem isPQShuffle_chamberShuffle {p q : ℕ} {I : Finset (Fin (p + q))}
    (hI : I ∈ chamberSet p q) :
    IsPQShuffle p q (chamberShuffle I) ∧
      permActChamber (chamberShuffle I) (holoChamber p q) = I := by
  have hp : I.card = p := mem_chamberSet.mp hI
  refine ⟨⟨fun u₁ u₂ hu => ?_, fun v₁ v₂ hv => ?_⟩, ?_⟩
  · rw [chamberShuffle_lt_eq I (by simp [hp]), chamberShuffle_lt_eq I (by simp [hp])]
    exact (I.orderEmbOfFin rfl).strictMono (show (⟨(u₁ : ℕ), _⟩ : Fin I.card) < ⟨(u₂ : ℕ), _⟩
      from hu)
  · rw [chamberShuffle_ge_eq I (by simp [hp]), chamberShuffle_ge_eq I (by simp [hp])]
    apply (Iᶜ.orderEmbOfFin rfl).strictMono
    change p + (v₁ : ℕ) - I.card < p + (v₂ : ℕ) - I.card
    have hvlt : (v₁ : ℕ) < (v₂ : ℕ) := hv
    omega
  · ext x
    rw [mem_permActChamber, mem_holoChamber]
    have hiff := chamberShuffle_mem_iff I ((chamberShuffle I).symm x)
    rw [hp, Equiv.apply_symm_apply] at hiff
    exact hiff.symm

/-- Uniqueness of the minimal-length $(p, q)$-shuffle coset representative. -/
theorem eq_chamberShuffle_of_shuf {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))}
    {I : Finset (Fin (p + q))} (hI : I ∈ chamberSet p q)
    (hshuf : IsPQShuffle p q σ) (hact : permActChamber σ (holoChamber p q) = I) :
    σ = chamberShuffle I := by
  have hp : I.card = p := mem_chamberSet.mp hI
  have hq : Iᶜ.card = q := (card_complChamber hI).2.1
  have hfL : (fun u : Fin p => σ (Fin.castAdd q u)) = I.orderEmbOfFin hp := by
    refine Finset.orderEmbOfFin_unique hp (fun u => ?_) hshuf.1
    rw [← hact, mem_permActChamber, Equiv.symm_apply_apply, mem_holoChamber]
    exact u.isLt
  have hfR : (fun v : Fin q => σ (Fin.natAdd p v)) = Iᶜ.orderEmbOfFin hq := by
    refine Finset.orderEmbOfFin_unique hq (fun v => ?_) hshuf.2
    rw [Finset.mem_compl, ← hact, mem_permActChamber, Equiv.symm_apply_apply, mem_holoChamber]
    simp
  ext k
  rcases finSumFinEquiv.surjective k with ⟨u | v, rfl⟩
  · simp only [finSumFinEquiv_apply_left]
    have h1 : σ (Fin.castAdd q u) = I.orderEmbOfFin hp u := congrFun hfL u
    have h2 : chamberShuffle I (Fin.castAdd q u) = I.orderEmbOfFin hp u := by
      rw [chamberShuffle_lt_eq I (by simp [hp]), Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
      rfl
    rw [h1, h2]
  · simp only [finSumFinEquiv_apply_right]
    have h1 : σ (Fin.natAdd p v) = Iᶜ.orderEmbOfFin hq v := congrFun hfR v
    have h2 : chamberShuffle I (Fin.natAdd p v) = Iᶜ.orderEmbOfFin hq v := by
      rw [chamberShuffle_ge_eq I (by simp [hp]), Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
      simp [hp]
    rw [h1, h2]

private theorem shuf_eq_of_act {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))}
    {I : Finset (Fin (p + q))} (hI : I ∈ chamberSet p q)
    (h1 : ∀ u₁ u₂ : Fin p, u₁ < u₂ → σ (Fin.castAdd q u₁) < σ (Fin.castAdd q u₂))
    (h2 : ∀ v₁ v₂ : Fin q, v₁ < v₂ → σ (Fin.natAdd p v₁) < σ (Fin.natAdd p v₂))
    (hact : permActChamber σ (holoChamber p q) = I) : chamberShuffle I = σ :=
  (eq_chamberShuffle_of_shuf hI ⟨h1, h2⟩ hact).symm

/-- The canonical shuffle of the holomorphic chamber is the identity permutation. -/
@[simp]
theorem chamberShuffle_holoChamber (p q : ℕ) : chamberShuffle (holoChamber p q) = 1 :=
  (eq_chamberShuffle_of_shuf (holoChamber_mem p q)
    (isPQShuffle_one p q) (permActChamber_laws 1 1 _).1).symm

/-- Transitivity of the Weyl group $S_{p + q}$ on the discrete-series chamber set. -/
theorem exists_perm_chamberSet {p q : ℕ} {I₁ I₂ : Finset (Fin (p + q))}
    (h₁ : I₁ ∈ chamberSet p q) (h₂ : I₂ ∈ chamberSet p q) :
    ∃ σ : Equiv.Perm (Fin (p + q)), permActChamber σ I₁ = I₂ := by
  refine ⟨chamberShuffle I₂ * (chamberShuffle I₁)⁻¹, ?_⟩
  rw [(permActChamber_laws _ _ _).2.1]
  have hinv : permActChamber (chamberShuffle I₁)⁻¹ I₁ = holoChamber p q :=
    (congrArg (permActChamber (chamberShuffle I₁)⁻¹) ((isPQShuffle_chamberShuffle h₁).2).symm).trans
      (by rw [← (permActChamber_laws _ _ _).2.1, inv_mul_cancel, (permActChamber_laws 1 1 _).1])
  rw [hinv, (isPQShuffle_chamberShuffle h₂).2]

/-- Block-diagonal compact Weyl embedding $S_p \times S_q \hookrightarrow S_{p + q}$. -/
def blockPerm {p q : ℕ} (τL : Equiv.Perm (Fin p)) (τR : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans ((τL.sumCongr τR).trans finSumFinEquiv)

private theorem permAct_blockPerm_holo {p q : ℕ} (τL : Equiv.Perm (Fin p))
    (τR : Equiv.Perm (Fin q)) :
    permActChamber (blockPerm τL τR) (holoChamber p q) = holoChamber p q := by
  ext k
  rcases finSumFinEquiv.surjective k with ⟨u | v, rfl⟩
  · simp [blockPerm, mem_permActChamber, mem_holoChamber]
  · simp [blockPerm, mem_permActChamber, mem_holoChamber]

/-- Weyl coset decomposition $S_{p + q} \simeq \mathrm{chamberSet}(p, q) \times S_p \times S_q$. -/
noncomputable def weylShuffleEquiv (p q : ℕ) :
    {I // I ∈ chamberSet p q} × Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ≃
      Equiv.Perm (Fin (p + q)) :=
  Equiv.ofBijective (fun t => chamberShuffle t.1.1 * blockPerm t.2.1 t.2.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨I₁, h₁⟩, τL₁, τR₁⟩ ⟨⟨I₂, h₂⟩, τL₂, τR₂⟩ heq
      have hI_eq : I₁ = I₂ := by
        have hact := congrArg (fun σ => permActChamber σ (holoChamber p q)) heq
        dsimp only at hact
        rw [(permActChamber_laws _ _ _).2.1, permAct_blockPerm_holo,
          (isPQShuffle_chamberShuffle h₁).2, (permActChamber_laws _ _ _).2.1,
          permAct_blockPerm_holo, (isPQShuffle_chamberShuffle h₂).2] at hact
        exact hact
      subst hI_eq
      have hblk : blockPerm τL₁ τR₁ = blockPerm τL₂ τR₂ := mul_left_cancel heq
      ext k
      · rfl
      · have hk := congrArg (fun σ => finSumFinEquiv.symm (σ (Fin.castAdd q k))) hblk
        simp only [blockPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply, Sum.inl.injEq] at hk
        exact congrArg Fin.val hk
      · have hk := congrArg (fun σ => finSumFinEquiv.symm (σ (Fin.natAdd p k))) hblk
        simp only [blockPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply, Sum.inr.injEq] at hk
        exact congrArg Fin.val hk
    · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, (card_chamberSet p q).2,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, ← mul_assoc, choose_symm_compl p q]
      exact Nat.add_choose_mul_factorial_mul_factorial p q)

/-- Exact Weyl orbit-stabilizer identity $|S_{p + q}| = (p + q)! = \binom{p + q}{p} p! q!$. -/
theorem weyl_orbit_stabilizer_card (p q : ℕ) :
    Fintype.card (Equiv.Perm (Fin (p + q))) = (p + q).factorial ∧
      (p + q).factorial = Nat.choose (p + q) p * p.factorial * q.factorial ∧
      Fintype.card (Equiv.Perm (Fin (p + q))) =
        (chamberSet p q).card * p.factorial * q.factorial := by
  have hperm : Fintype.card (Equiv.Perm (Fin (p + q))) = (p + q).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hequiv := Fintype.card_congr (weylShuffleEquiv p q)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, ← mul_assoc] at hequiv
  exact ⟨hperm, by rw [← hperm, ← hequiv, (card_chamberSet p q).2], hequiv.symm⟩

/-! ### Part 2: Harish-Chandra Parameters, Compact Signature, and Minimal Blattner Separation -/

/-- Dominance condition $\lambda_i \ge \lambda_j$ ($i \le j$) for an integral weight. -/
def IsDominantWt {n : ℕ} (lam : Fin n → ℤ) : Prop := ∀ i j : Fin n, i ≤ j → lam j ≤ lam i

/-- Blockwise compact dominance for a weight of $K = U(p) \times U(q)$. -/
def IsKDominant (p q : ℕ) (mu : Fin (p + q) → ℤ) : Prop :=
  (∀ u₁ u₂ : Fin p, u₁ ≤ u₂ → mu (Fin.castAdd q u₂) ≤ mu (Fin.castAdd q u₁)) ∧
    (∀ v₁ v₂ : Fin q, v₁ ≤ v₂ → mu (Fin.natAdd p v₂) ≤ mu (Fin.natAdd p v₁))

/-- Doubled Weyl half-sum $2 \rho_i = (n - 1) - 2 i \in \mathbb{Z}$ of $\mathrm{GL}_n$. -/
def twoRho {n : ℕ} (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (i : ℤ)

/-- Doubled Harish-Chandra infinitesimal character $c_\lambda(i) = 2 \lambda_i + (n - 1) - 2 i$. -/
def doubledHCChar {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) : ℤ := 2 * lam i + twoRho i

/-- Characteristic-zero field realization $(\lambda + \rho)_i = c_\lambda(i) / 2 \in K$. -/
noncomputable def fieldHCChar (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (lam : Fin n → ℤ) (i : Fin n) : K :=
  (doubledHCChar lam i : K) /ₚ Units.mk0 2 (OfNat.ofNat_ne_zero 2)

/-- Doubling identity and injectivity of the Harish-Chandra parameter over a char-zero field. -/
theorem fieldHCChar_injective (K : Type*) [Field K] [CharZero K] {n : ℕ} :
    (∀ (lam : Fin n → ℤ) (i : Fin n), 2 * fieldHCChar K lam i = (doubledHCChar lam i : K)) ∧
      Function.Injective (fieldHCChar K (n := n)) := by
  have htwo_mul : ∀ (lam : Fin n → ℤ) (i : Fin n),
      2 * fieldHCChar K lam i = (doubledHCChar lam i : K) := fun lam i => by
    simp only [fieldHCChar, divp_mk0]
    exact mul_div_cancel₀ (doubledHCChar lam i : K) (OfNat.ofNat_ne_zero 2)
  refine ⟨htwo_mul, fun lam₁ lam₂ heq => funext fun i => ?_⟩
  have hi : 2 * fieldHCChar K lam₁ i = 2 * fieldHCChar K lam₂ i := by rw [heq]
  rw [htwo_mul, htwo_mul] at hi
  have hint : doubledHCChar lam₁ i = doubledHCChar lam₂ i := Int.cast_injective hi
  simp only [doubledHCChar, twoRho] at hint
  omega

/-- Strict decrease and uniform gap $\ge 2$ of $c_\lambda$ for dominant $\lambda$. -/
theorem doubledHCChar_strictAnti {n : ℕ} {lam : Fin n → ℤ} (hlam : IsDominantWt lam) :
    StrictAnti (doubledHCChar lam) ∧
      (∀ i j : Fin n, i < j → 2 ≤ doubledHCChar lam i - doubledHCChar lam j) ∧
      ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n),
        2 ≤ doubledHCChar lam i - doubledHCChar lam ⟨(i : ℕ) + 1, hi⟩ := by
  have hgap : ∀ i j : Fin n, i < j → 2 ≤ doubledHCChar lam i - doubledHCChar lam j := by
    intro i j hij
    have hdom : lam j ≤ lam i := hlam i j (le_of_lt hij)
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [doubledHCChar, twoRho]
    omega
  refine ⟨fun i j hij => ?_, hgap, fun i hi => hgap i ⟨(i : ℕ) + 1, hi⟩ (Nat.lt_succ_self _)⟩
  have hg := hgap i j hij
  omega

/-- Compact-noncompact chamber signature assigning $+1$ on $I$ and $-1$ on $I^c$. -/
def compactSign {p q : ℕ} (I : Finset (Fin (p + q))) (k : Fin (p + q)) : ℤ :=
  if k ∈ I then 1 else -1

/-- Exact subset recovery and signature trace $\sum_k \varepsilon_I(k) = p - q$ for chambers. -/
theorem compactSign_recovery {p q : ℕ} (I : Finset (Fin (p + q))) :
    Finset.univ.filter (fun k => compactSign I k = 1) = I ∧
      (I ∈ chamberSet p q → ∑ k : Fin (p + q), compactSign I k = (p : ℤ) - (q : ℤ)) := by
  refine ⟨by ext k
             simp [compactSign], fun hI => ?_⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I) (compactSign I)).symm
  rw [show Finset.univ.filter (· ∈ I) = I by ext k
                                             simp,
    show Finset.univ.filter (fun k => k ∉ I) = Iᶜ by ext k
                                                     simp] at hsplit
  have hs1 : ∑ k ∈ I, compactSign I k = ∑ _k ∈ I, (1 : ℤ) :=
    Finset.sum_congr rfl (fun k hk => by simp only [compactSign, hk, ↓reduceIte])
  have hs2 : ∑ k ∈ Iᶜ, compactSign I k = ∑ _k ∈ Iᶜ, (-1 : ℤ) :=
    Finset.sum_congr rfl (fun k hk => by
      simp only [compactSign, Finset.mem_compl.mp hk, ↓reduceIte])
  have hqc : Iᶜ.card = q := (card_complChamber hI).2.1
  rw [hsplit, hs1, hs2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mem_chamberSet.mp hI, hqc]
  omega

/-- Chamber-permuted doubled Harish-Chandra parameter on $\mathfrak{t}_K$. -/
def chamberParam {p q : ℕ} (lam : Fin (p + q) → ℤ) (I : Finset (Fin (p + q)))
    (k : Fin (p + q)) : ℤ := doubledHCChar lam (chamberShuffle I k)

/-- Complete separation of chamber Harish-Chandra tuples for every dominant weight $\lambda$. -/
theorem chamberParam_injective {p q : ℕ} {lam : Fin (p + q) → ℤ} (hlam : IsDominantWt lam)
    {I₁ I₂ : Finset (Fin (p + q))} (h₁ : I₁ ∈ chamberSet p q) (h₂ : I₂ ∈ chamberSet p q)
    (hne : I₁ ≠ I₂) : chamberParam lam I₁ ≠ chamberParam lam I₂ := fun heq => by
  have hshuf : chamberShuffle I₁ = chamberShuffle I₂ :=
    Equiv.ext (fun k => (doubledHCChar_strictAnti hlam).1.injective (congrFun heq k))
  have hact₁ := (isPQShuffle_chamberShuffle h₁).2
  rw [hshuf] at hact₁
  exact hne (hact₁.symm.trans (isPQShuffle_chamberShuffle h₂).2)

/-- Doubled noncompact positive root sum in Harish-Chandra coordinates. -/
def noncompactShift {p q : ℕ} (I : Finset (Fin (p + q))) (k : Fin (p + q)) : ℤ :=
  if k ∈ I then
    ((Iᶜ.filter (fun j => k < j)).card : ℤ) - ((Iᶜ.filter (fun j => j < k)).card : ℤ)
  else
    ((I.filter (fun i => k < i)).card : ℤ) - ((I.filter (fun i => i < k)).card : ℤ)

private theorem filter_gt_add_lt_card {n : ℕ} (S : Finset (Fin n)) {k : Fin n} (hk : k ∉ S) :
    (S.filter (fun j => k < j)).card + (S.filter (fun j => j < k)).card = S.card := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2))]
  congr 1
  ext j
  simp only [Finset.mem_union, Finset.mem_filter]
  refine ⟨fun h => h.elim And.left And.left, fun hj => ?_⟩
  rcases lt_or_gt_of_ne (fun heq : j = k => hk (heq ▸ hj)) with hlt | hgt
  · exact Or.inr ⟨hj, hlt⟩
  · exact Or.inl ⟨hj, hgt⟩

/-- Lower-count coordinate formulas and complement invariance of the noncompact shift. -/
theorem noncompactShift_formulas {p q : ℕ} {I : Finset (Fin (p + q))}
    (hI : I ∈ chamberSet p q) :
    (∀ k ∈ I, noncompactShift I k = (q : ℤ) - 2 * ((Iᶜ.filter (fun j => j < k)).card : ℤ)) ∧
      (∀ k ∉ I, noncompactShift I k = (p : ℤ) - 2 * ((I.filter (fun i => i < k)).card : ℤ)) ∧
      noncompactShift (complChamber I) = noncompactShift I := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, funext fun k => ?_⟩
  · simp only [noncompactShift, hk, ↓reduceIte]
    have hpart := filter_gt_add_lt_card Iᶜ (Finset.mem_compl.not.mpr (not_not.mpr hk))
    have hcardc : Iᶜ.card = q := (card_complChamber hI).2.1
    omega
  · simp only [noncompactShift, hk, ↓reduceIte]
    have hpart := filter_gt_add_lt_card I hk
    have hcard : I.card = p := mem_chamberSet.mp hI
    omega
  · by_cases hk : k ∈ I
    · simp [noncompactShift, complChamber, hk]
    · simp [noncompactShift, complChamber, hk]

/-- Noncompact positive root shift transported onto the compact torus of $U(p) \times U(q)$. -/
def blattnerShift {p q : ℕ} (I : Finset (Fin (p + q))) (k : Fin (p + q)) : ℤ :=
  noncompactShift I (chamberShuffle I k)

/-- Minimal Blattner $K$-type highest weight $\mu_I(\lambda)$ on $\mathfrak{t}_K$. -/
def blattnerParam {p q : ℕ} (lam : Fin (p + q) → ℤ) (I : Finset (Fin (p + q)))
    (k : Fin (p + q)) : ℤ := lam (chamberShuffle I k) + blattnerShift I k

private theorem card_filter_lt_orderEmb {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m)
    (u : Fin m) : (S.filter (fun x => x < S.orderEmbOfFin hS u)).card = (u : ℕ) := by
  let e := S.orderEmbOfFin hS
  have h1 : (S.filter (fun x => x < e u)).card =
      ((Finset.univ.map e.toEmbedding).filter (fun x => x < e u)).card :=
    congrArg (fun T => (T.filter (fun x => x < e u)).card) (Finset.map_orderEmbOfFin_univ S hS).symm
  change (S.filter (fun x => x < e u)).card = (u : ℕ)
  rw [h1, Finset.filter_map, Finset.card_map]
  let emb : Fin (u : ℕ) ↪ Fin m :=
    ⟨fun w => ⟨(w : ℕ), lt_trans w.isLt u.isLt⟩,
      fun _ _ hw => Fin.ext (congrArg (Fin.val (n := m)) hw)⟩
  have hfilt : Finset.univ.filter ((fun x => x < e u) ∘ e.toEmbedding) = Finset.univ.map emb := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply,
      RelEmbedding.coe_toEmbedding, OrderEmbedding.lt_iff_lt, true_and, Finset.mem_map, emb]
    exact ⟨fun hlt => ⟨⟨(w : ℕ), hlt⟩, Fin.ext rfl⟩, fun ⟨w₀, hw₀⟩ => hw₀ ▸ w₀.isLt⟩
  rw [hfilt, Finset.card_map, Finset.card_fin]

private theorem filter_add_compl_filter_lt {n : ℕ} (I : Finset (Fin n)) (x : Fin n) :
    (I.filter (fun i => i < x)).card + (Iᶜ.filter (fun j => j < x)).card = (x : ℕ) := by
  have hdisj : Disjoint (I.filter (fun i => i < x)) (Iᶜ.filter (fun j => j < x)) :=
    Finset.disjoint_left.mpr (fun _ hy1 hy2 =>
      (Finset.mem_compl.mp (Finset.mem_filter.mp hy2).1) (Finset.mem_filter.mp hy1).1)
  let emb : Fin (x : ℕ) ↪ Fin n :=
    ⟨fun w => ⟨(w : ℕ), lt_trans w.isLt x.isLt⟩,
      fun _ _ hw => Fin.ext (congrArg (Fin.val (n := n)) hw)⟩
  have hunion : I.filter (fun i => i < x) ∪ Iᶜ.filter (fun j => j < x) = Finset.univ.map emb := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_map,
      Finset.mem_univ, emb, true_and]
    refine ⟨fun h => h.elim (fun ⟨_, hlt⟩ => ⟨⟨(y : ℕ), hlt⟩, Fin.ext rfl⟩)
      (fun ⟨_, hlt⟩ => ⟨⟨(y : ℕ), hlt⟩, Fin.ext rfl⟩), fun ⟨w, hw⟩ => ?_⟩
    subst hw
    by_cases hy : (⟨(w : ℕ), lt_trans w.isLt x.isLt⟩ : Fin n) ∈ I
    · exact Or.inl ⟨hy, w.isLt⟩
    · exact Or.inr ⟨hy, w.isLt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_map, Finset.card_fin]

/-- Compact-block formula $\mu_I(\lambda)_u = \lambda(i_u) + q + 2 u - 2 i_u$. -/
theorem blattnerParam_compact_coord {p q : ℕ} (lam : Fin (p + q) → ℤ)
    {I : Finset (Fin (p + q))} (hI : I ∈ chamberSet p q) (u : Fin p) :
    blattnerParam lam I (Fin.castAdd q u) =
      lam (chamberShuffle I (Fin.castAdd q u)) + (q : ℤ) + 2 * (u : ℤ) -
        2 * ((chamberShuffle I (Fin.castAdd q u) : Fin (p + q)) : ℤ) := by
  have hp : I.card = p := mem_chamberSet.mp hI
  have hk : ((Fin.castAdd q u : Fin (p + q)) : ℕ) < I.card := by simp [hp]
  unfold blattnerParam blattnerShift
  set x := chamberShuffle I (Fin.castAdd q u)
  have hx_eq : x = I.orderEmbOfFin hp u :=
    (chamberShuffle_lt_eq I hk).trans (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl)
  have hrank : (I.filter (fun i => i < x)).card = (u : ℕ) :=
    hx_eq ▸ card_filter_lt_orderEmb I hp u
  have hpart := filter_add_compl_filter_lt I x
  rw [(noncompactShift_formulas hI).1 x ((chamberShuffle_mem_iff I _).mpr hk)]
  omega

/-- Explicit $U(q)$-block formula $\mu_I(\lambda)_{p + v} = \lambda(j_v) + p + 2 v - 2 j_v$. -/
theorem blattnerParam_second_coord {p q : ℕ} (lam : Fin (p + q) → ℤ)
    {I : Finset (Fin (p + q))} (hI : I ∈ chamberSet p q) (v : Fin q) :
    blattnerParam lam I (Fin.natAdd p v) =
      lam (chamberShuffle I (Fin.natAdd p v)) + (p : ℤ) + 2 * (v : ℤ) -
        2 * ((chamberShuffle I (Fin.natAdd p v) : Fin (p + q)) : ℤ) := by
  have hp : I.card = p := mem_chamberSet.mp hI
  have hq : Iᶜ.card = q := (card_complChamber hI).2.1
  have hk : I.card ≤ ((Fin.natAdd p v : Fin (p + q)) : ℕ) := by simp [hp]
  unfold blattnerParam blattnerShift
  set y := chamberShuffle I (Fin.natAdd p v)
  have hy_not : y ∉ I := by
    rw [chamberShuffle_mem_iff]
    omega
  have hy_eq : y = Iᶜ.orderEmbOfFin hq v :=
    (chamberShuffle_ge_eq I hk).trans (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [hp]))
  have hrank : (Iᶜ.filter (fun j => j < y)).card = (v : ℕ) :=
    hy_eq ▸ card_filter_lt_orderEmb Iᶜ hq v
  have hpart := filter_add_compl_filter_lt I y
  rw [(noncompactShift_formulas hI).2.1 y hy_not]
  omega

/-- Minimal Blattner $K$-types $\mu_I(\lambda)$ are $K$-dominant for every dominant $\lambda$. -/
theorem isKDominant_blattnerParam {p q : ℕ} {lam : Fin (p + q) → ℤ} (hlam : IsDominantWt lam)
    {I : Finset (Fin (p + q))} (hI : I ∈ chamberSet p q) :
    IsKDominant p q (blattnerParam lam I) := by
  have hshuf := (isPQShuffle_chamberShuffle hI).1
  have hp : I.card = p := mem_chamberSet.mp hI
  refine ⟨fun u₁ u₂ hu => ?_, fun v₁ v₂ hv => ?_⟩
  · rcases eq_or_lt_of_le hu with rfl | hlt
    · exact le_rfl
    · let x₁ := chamberShuffle I (Fin.castAdd q u₁)
      let x₂ := chamberShuffle I (Fin.castAdd q u₂)
      have hxlt : x₁ < x₂ := hshuf.1 u₁ u₂ hlt
      have hdom : lam x₂ ≤ lam x₁ := hlam x₁ x₂ (le_of_lt hxlt)
      have hle : (Iᶜ.filter (fun j => j < x₁)).card ≤ (Iᶜ.filter (fun j => j < x₂)).card :=
        Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).1, lt_trans (Finset.mem_filter.mp hj).2 hxlt⟩)
      unfold blattnerParam blattnerShift
      change lam x₂ + noncompactShift I x₂ ≤ lam x₁ + noncompactShift I x₁
      rw [(noncompactShift_formulas hI).1 x₁ ((chamberShuffle_mem_iff I _).mpr (by simp [hp])),
        (noncompactShift_formulas hI).1 x₂ ((chamberShuffle_mem_iff I _).mpr (by simp [hp]))]
      omega
  · rcases eq_or_lt_of_le hv with rfl | hlt
    · exact le_rfl
    · let y₁ := chamberShuffle I (Fin.natAdd p v₁)
      let y₂ := chamberShuffle I (Fin.natAdd p v₂)
      have hylt : y₁ < y₂ := hshuf.2 v₁ v₂ hlt
      have hdom : lam y₂ ≤ lam y₁ := hlam y₁ y₂ (le_of_lt hylt)
      have hle : (I.filter (fun i => i < y₁)).card ≤ (I.filter (fun i => i < y₂)).card :=
        Finset.card_le_card (fun _ hi => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hi).1, lt_trans (Finset.mem_filter.mp hi).2 hylt⟩)
      have hy₁ : y₁ ∉ I := (chamberShuffle_mem_iff I _).not.mpr (by simp [hp])
      have hy₂ : y₂ ∉ I := (chamberShuffle_mem_iff I _).not.mpr (by simp [hp])
      unfold blattnerParam blattnerShift
      change lam y₂ + noncompactShift I y₂ ≤ lam y₁ + noncompactShift I y₁
      rw [(noncompactShift_formulas hI).2.1 y₁ hy₁, (noncompactShift_formulas hI).2.1 y₂ hy₂]
      omega

private theorem card_filter_lt_strict {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hab : a < b) :
    (S.filter (fun x => x < a)).card < (S.filter (fun x => x < b)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hab⟩, fun heq => ?_⟩)
  have hm : a ∈ S.filter (fun x => x < a) := heq ▸ Finset.mem_filter.mpr ⟨ha, hab⟩
  simp at hm

private theorem min_diff_jump_aux {p q : ℕ} {lam : Fin (p + q) → ℤ} (hlam : IsDominantWt lam)
    {I₁ I₂ : Finset (Fin (p + q))} (h₁ : I₁ ∈ chamberSet p q) (h₂ : I₂ ∈ chamberSet p q)
    {k₀ : Fin (p + q)} (hk₁ : k₀ ∈ I₁) (hk₂ : k₀ ∉ I₂)
    (hagree : ∀ j : Fin (p + q), j < k₀ → (j ∈ I₁ ↔ j ∈ I₂)) :
    ∃ u : Fin p,
      2 ≤ blattnerParam lam I₁ (Fin.castAdd q u) - blattnerParam lam I₂ (Fin.castAdd q u) := by
  have hp₁ : I₁.card = p := mem_chamberSet.mp h₁
  have hp₂ : I₂.card = p := mem_chamberSet.mp h₂
  have hfilt_eq : I₁.filter (fun i => i < k₀) = I₂.filter (fun i => i < k₀) := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hj, hlt⟩ => ⟨(hagree j hlt).mp hj, hlt⟩,
      fun ⟨hj, hlt⟩ => ⟨(hagree j hlt).mpr hj, hlt⟩⟩
  let u₀ := (I₁.filter (fun i => i < k₀)).card
  have hu₀_lt : u₀ < p := by
    rw [← hp₁]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq => ?_⟩)
    have hm : k₀ ∈ I₁.filter (fun i => i < k₀) := by
      rw [heq]
      exact hk₁
    simp at hm
  let u : Fin p := ⟨u₀, hu₀_lt⟩
  refine ⟨u, ?_⟩
  let x₁ := chamberShuffle I₁ (Fin.castAdd q u)
  let x₂ := chamberShuffle I₂ (Fin.castAdd q u)
  have hx₁_mem : x₁ ∈ I₁ := (chamberShuffle_mem_iff I₁ _).mpr (by simp [hp₁])
  have hx₂_mem : x₂ ∈ I₂ := (chamberShuffle_mem_iff I₂ _).mpr (by simp [hp₂])
  have hk₁_lt : ((Fin.castAdd q u : Fin (p + q)) : ℕ) < I₁.card := by simp [hp₁]
  have hk₂_lt : ((Fin.castAdd q u : Fin (p + q)) : ℕ) < I₂.card := by simp [hp₂]
  have hrank₁ : (I₁.filter (fun i => i < x₁)).card = u₀ := by
    have heq₁ : x₁ = I₁.orderEmbOfFin hp₁ u :=
      (chamberShuffle_lt_eq I₁ hk₁_lt).trans (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl)
    rw [heq₁]
    exact card_filter_lt_orderEmb I₁ hp₁ u
  have hrank₂ : (I₂.filter (fun i => i < x₂)).card = u₀ := by
    have heq₂ : x₂ = I₂.orderEmbOfFin hp₂ u :=
      (chamberShuffle_lt_eq I₂ hk₂_lt).trans (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl)
    rw [heq₂]
    exact card_filter_lt_orderEmb I₂ hp₂ u
  have hx₁_k₀ : x₁ = k₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (card_filter_lt_strict hx₁_mem hlt) (by omega)
    · exact absurd (card_filter_lt_strict hk₁ hgt) (by omega)
  have hk₀_lt_x₂ : k₀ < x₂ := by
    rcases lt_or_gt_of_ne (fun heq : x₂ = k₀ => hk₂ (heq ▸ hx₂_mem)) with hlt | hgt
    · have hc := card_filter_lt_strict hx₂_mem hlt
      rw [← hfilt_eq] at hc
      omega
    · exact hgt
  rw [blattnerParam_compact_coord lam h₁ u, blattnerParam_compact_coord lam h₂ u]
  change (lam x₁ + (q : ℤ) + 2 * (u : ℤ) - 2 * (x₁ : ℤ)) -
      (lam x₂ + (q : ℤ) + 2 * (u : ℤ) - 2 * (x₂ : ℤ)) ≥ 2
  rw [hx₁_k₀]
  have hdom : lam x₂ ≤ lam k₀ := hlam k₀ x₂ (le_of_lt hk₀_lt_x₂)
  have hval_lt : (k₀ : ℕ) < (x₂ : ℕ) := hk₀_lt_x₂
  omega

/-- Quantitative symmetric-difference jump of at least $2$ at $\min(I_1 \triangle I_2)$. -/
theorem blattner_symmDiff_min_jump {p q : ℕ} {lam : Fin (p + q) → ℤ} (hlam : IsDominantWt lam)
    {I₁ I₂ : Finset (Fin (p + q))} (h₁ : I₁ ∈ chamberSet p q) (h₂ : I₂ ∈ chamberSet p q)
    (hne : I₁ ≠ I₂) :
    ∃ u : Fin p,
      2 ≤ |blattnerParam lam I₁ (Fin.castAdd q u) - blattnerParam lam I₂ (Fin.castAdd q u)| := by
  have hne_sd : (symmDiff I₁ I₂).Nonempty := Finset.symmDiff_nonempty.mpr hne
  let k₀ := (symmDiff I₁ I₂).min' hne_sd
  have hk₀_mem : k₀ ∈ symmDiff I₁ I₂ := Finset.min'_mem _ hne_sd
  have hagree : ∀ j : Fin (p + q), j < k₀ → (j ∈ I₁ ↔ j ∈ I₂) := fun j hj => by
    have hnot : j ∉ symmDiff I₁ I₂ := fun hmem => not_le_of_gt hj (Finset.min'_le _ _ hmem)
    rw [Finset.mem_symmDiff] at hnot
    push Not at hnot
    exact ⟨hnot.1, hnot.2⟩
  rcases Finset.mem_symmDiff.mp hk₀_mem with ⟨hk₁, hk₂⟩ | ⟨hk₂, hk₁⟩
  · obtain ⟨u, hu⟩ := min_diff_jump_aux hlam h₁ h₂ hk₁ hk₂ hagree
    exact ⟨u, le_trans hu (le_abs_self _)⟩
  · obtain ⟨u, hu⟩ := min_diff_jump_aux hlam h₂ h₁ hk₂ hk₁ (fun j hj => (hagree j hj).symm)
    refine ⟨u, ?_⟩
    rw [abs_sub_comm]
    exact le_trans hu (le_abs_self _)

/-- Complete minimal Blattner $K$-type separation across the discrete-series $L$-packet. -/
theorem blattnerParam_ne_of_ne {p q : ℕ} {lam : Fin (p + q) → ℤ} (hlam : IsDominantWt lam)
    {I₁ I₂ : Finset (Fin (p + q))} (h₁ : I₁ ∈ chamberSet p q) (h₂ : I₂ ∈ chamberSet p q)
    (hne : I₁ ≠ I₂) : blattnerParam lam I₁ ≠ blattnerParam lam I₂ := by
  intro heq
  obtain ⟨u, hu⟩ := blattner_symmDiff_min_jump hlam h₁ h₂ hne
  rw [heq, sub_self, abs_zero] at hu
  omega

/-- Chamber recovery filter selecting all $J \in \mathrm{chamberSet}(p, q)$ with Blattner $\mu$. -/
def recoverChamber {p q : ℕ} (lam : Fin (p + q) → ℤ) (mu : Fin (p + q) → ℤ) :
    Finset (Finset (Fin (p + q))) :=
  (chamberSet p q).filter (fun J => blattnerParam lam J = mu)

/-- Unique recovery of $I$ and its signature from $\mu_I(\lambda)$ for dominant $\lambda$. -/
theorem recoverChamber_blattnerParam {p q : ℕ} {lam : Fin (p + q) → ℤ} (hlam : IsDominantWt lam)
    {I : Finset (Fin (p + q))} (hI : I ∈ chamberSet p q) :
    recoverChamber lam (blattnerParam lam I) = {I} ∧
      ∀ J ∈ chamberSet p q, blattnerParam lam J = blattnerParam lam I ↔
        compactSign J = compactSign I := by
  have hinj : ∀ {J}, J ∈ chamberSet p q → blattnerParam lam J = blattnerParam lam I → J = I := by
    intro J hJ heq
    by_contra hne
    exact blattnerParam_ne_of_ne hlam hJ hI hne heq
  refine ⟨by ext J
             simp only [recoverChamber, Finset.mem_filter, Finset.mem_singleton]
             exact ⟨fun ⟨hJ, heq⟩ => hinj hJ heq, fun h => h.symm ▸ ⟨hI, rfl⟩⟩, fun J hJ => ?_⟩
  refine ⟨fun heq => by rw [hinj hJ heq], fun hsign => ?_⟩
  have hJI : J = I := by rw [← (compactSign_recovery J).1, ← (compactSign_recovery I).1, hsign]
  rw [hJI]

/-- Finite set of minimal Blattner $K$-types across the discrete-series $L$-packet of $\lambda$. -/
def packetBlattnerSet {p q : ℕ} (lam : Fin (p + q) → ℤ) : Finset (Fin (p + q) → ℤ) :=
  (chamberSet p q).image (blattnerParam lam)

/-- Exact packet cardinality $\binom{p + q}{p} \ge 1$ of minimal Blattner $K$-types. -/
theorem card_packetBlattnerSet {p q : ℕ} {lam : Fin (p + q) → ℤ} (hlam : IsDominantWt lam) :
    (packetBlattnerSet lam).card = Nat.choose (p + q) p ∧ 1 ≤ (packetBlattnerSet lam).card := by
  have hinj : Set.InjOn (blattnerParam lam) (chamberSet p q : Set (Finset (Fin (p + q)))) := by
    intro I₁ h₁ I₂ h₂ heq
    by_contra hne
    exact blattnerParam_ne_of_ne hlam h₁ h₂ hne heq
  have hcard : (packetBlattnerSet lam).card = Nat.choose (p + q) p := by
    unfold packetBlattnerSet
    rw [Finset.card_image_of_injOn hinj, (card_chamberSet p q).2]
  exact ⟨hcard, hcard ▸ (one_le_choose_add p q).1⟩

/-! ### Part 3: Hodge Bidegree Partition $(r(I), s(I))$ and Conjugate Symmetry -/

/-- Holomorphic noncompact positive root pairs $\{(i, j) \in I \times I^c \mid i < j\}$. -/
def holoRootPairs {p q : ℕ} (I : Finset (Fin (p + q))) : Finset (Fin (p + q) × Fin (p + q)) :=
  (I ×ˢ Iᶜ).filter (fun ij => ij.1 < ij.2)

/-- Anti-holomorphic noncompact positive root pairs $\{(i, j) \in I \times I^c \mid j < i\}$. -/
def antiRootPairs {p q : ℕ} (I : Finset (Fin (p + q))) : Finset (Fin (p + q) × Fin (p + q)) :=
  (I ×ˢ Iᶜ).filter (fun ij => ij.2 < ij.1)

/-- Holomorphic Hodge degree $r(I) = |\{(i, j) \in I \times I^c \mid i < j\}|$. -/
def holoDeg {p q : ℕ} (I : Finset (Fin (p + q))) : ℕ := (holoRootPairs I).card

/-- Anti-holomorphic Hodge degree $s(I) = |\{(i, j) \in I \times I^c \mid j < i\}|$. -/
def antiDeg {p q : ℕ} (I : Finset (Fin (p + q))) : ℕ := (antiRootPairs I).card

/-- Exact Hodge bidegree partition $r(I) + s(I) = |I| \cdot |I^c| = p q$. -/
theorem holoDeg_add_antiDeg_eq_mul {p q : ℕ} (I : Finset (Fin (p + q))) :
    holoDeg I + antiDeg I = I.card * Iᶜ.card ∧
      (I ∈ chamberSet p q → holoDeg I + antiDeg I = p * q) := by
  have hgen : holoDeg I + antiDeg I = I.card * Iᶜ.card := by
    unfold holoDeg antiDeg holoRootPairs antiRootPairs
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr (fun _ _ hlt hgt => lt_asymm hlt hgt))]
    have hunion : (I ×ˢ Iᶜ).filter (fun ij => ij.1 < ij.2) ∪
        (I ×ˢ Iᶜ).filter (fun ij => ij.2 < ij.1) = I ×ˢ Iᶜ := by
      ext ij
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      refine ⟨fun h => h.elim And.left And.left, fun ⟨hi, hj⟩ => ?_⟩
      rcases lt_or_gt_of_ne (fun heq : ij.1 = ij.2 => hj (heq ▸ hi)) with hlt | hgt
      · exact Or.inl ⟨⟨hi, hj⟩, hlt⟩
      · exact Or.inr ⟨⟨hi, hj⟩, hgt⟩
    rw [hunion, Finset.card_product]
  refine ⟨hgen, fun hI => ?_⟩
  have hqc : Iᶜ.card = q := (card_complChamber hI).2.1
  rw [hgen, mem_chamberSet.mp hI, hqc]

/-- Exact Hodge bidegree $(p q, 0)$ of the holomorphic chamber $\{0, \dots, p - 1\}$. -/
@[simp]
theorem bideg_holoChamber (p q : ℕ) :
    holoDeg (holoChamber p q) = p * q ∧ antiDeg (holoChamber p q) = 0 := by
  have hanti : antiDeg (holoChamber p q) = 0 := by
    unfold antiDeg antiRootPairs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ij hij
    simp only [Finset.mem_product, Finset.mem_compl, mem_holoChamber, Fin.lt_def] at hij ⊢
    omega
  have hsum := (holoDeg_add_antiDeg_eq_mul (holoChamber p q)).2 (holoChamber_mem p q)
  omega

/-- Exact Hodge bidegree $(0, p q)$ of the anti-holomorphic chamber $\{q, \dots, p + q - 1\}$. -/
@[simp]
theorem bideg_antiChamber (p q : ℕ) :
    holoDeg (antiChamber p q) = 0 ∧ antiDeg (antiChamber p q) = p * q := by
  have hholo : holoDeg (antiChamber p q) = 0 := by
    unfold holoDeg holoRootPairs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ij hij
    simp only [Finset.mem_product, Finset.mem_compl, mem_antiChamber, Fin.lt_def] at hij ⊢
    omega
  have hsum := (holoDeg_add_antiDeg_eq_mul (antiChamber p q)).2 (antiChamber_mem p q)
  omega

/-- Uniqueness of the holomorphic discrete-series chamber of bidegree $(p q, 0)$. -/
theorem holoChamber_unique_bideg {p q : ℕ} {I : Finset (Fin (p + q))}
    (hI : I ∈ chamberSet p q) :
    (holoDeg I = p * q ↔ I = holoChamber p q) ∧ (antiDeg I = 0 ↔ I = holoChamber p q) := by
  have hsum := (holoDeg_add_antiDeg_eq_mul I).2 hI
  have hanti_iff : antiDeg I = 0 ↔ I = holoChamber p q := by
    refine ⟨fun hzero => ?_, fun h => h ▸ (bideg_holoChamber p q).2⟩
    unfold antiDeg antiRootPairs at hzero
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_)
      (by rw [mem_chamberSet.mp hI, mem_chamberSet.mp (holoChamber_mem p q)])
    rw [mem_holoChamber]
    by_contra hge
    have hsub_rev : holoChamber p q ⊆ I := fun j hj => by
      by_contra hj_not
      have hj_p : (j : ℕ) < p := mem_holoChamber.mp hj
      have hmem_prod : (i, j) ∈ I ×ˢ Iᶜ := Finset.mem_product.mpr ⟨hi, Finset.mem_compl.mpr hj_not⟩
      have hj_lt : j < i := Fin.lt_def.mpr (by omega)
      exact hzero hmem_prod hj_lt
    have heq := Finset.eq_of_subset_of_card_le hsub_rev
      (by rw [mem_chamberSet.mp hI, mem_chamberSet.mp (holoChamber_mem p q)])
    exact hge (mem_holoChamber.mp (heq ▸ hi))
  exact ⟨⟨fun hfull => hanti_iff.mp (by omega), fun h => h ▸ (bideg_holoChamber p q).1⟩, hanti_iff⟩

/-- Order-reversal conjugation $I \mapsto \mathrm{rev}(I)$ on subsets of $\mathrm{Fin}(p + q)$. -/
def revChamber {p q : ℕ} (I : Finset (Fin (p + q))) : Finset (Fin (p + q)) :=
  I.map Fin.revPerm.toEmbedding

private theorem mem_revChamber_iff {p q : ℕ} {I : Finset (Fin (p + q))} {k : Fin (p + q)} :
    k ∈ revChamber I ↔ Fin.rev k ∈ I := by
  simp only [revChamber, Finset.mem_map, Equiv.toEmbedding_apply, Fin.revPerm_apply]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ by simpa using ha, fun hk => ⟨Fin.rev k, hk, Fin.rev_rev k⟩⟩

/-- Involution, chamber-set preservation, and extremal duality of order-reversal conjugation. -/
theorem revChamber_properties (p q : ℕ) (I : Finset (Fin (p + q))) :
    revChamber (revChamber I) = I ∧
      (revChamber I ∈ chamberSet p q ↔ I ∈ chamberSet p q) ∧
      revChamber (holoChamber p q) = antiChamber p q := by
  refine ⟨by ext k
             rw [mem_revChamber_iff, mem_revChamber_iff, Fin.rev_rev],
    by simp [revChamber], ?_⟩
  ext k
  rw [mem_revChamber_iff, mem_holoChamber, mem_antiChamber, Fin.val_rev]
  have hk := k.isLt
  omega

/-- Conjugate symmetry of Hodge bidegrees under order reversal: $r(\mathrm{rev}(I)) = s(I)$. -/
theorem holoDeg_revChamber {p q : ℕ} (I : Finset (Fin (p + q))) :
    holoDeg (revChamber I) = antiDeg I ∧ antiDeg (revChamber I) = holoDeg I := by
  have hleft : ∀ J : Finset (Fin (p + q)), holoDeg (revChamber J) = antiDeg J := fun J => by
    unfold holoDeg antiDeg holoRootPairs antiRootPairs
    let e : (Fin (p + q) × Fin (p + q)) ↪ (Fin (p + q) × Fin (p + q)) :=
      ⟨fun ab => (Fin.rev ab.1, Fin.rev ab.2), fun _ _ heq =>
        Prod.ext (Fin.rev_injective (congrArg Prod.fst heq))
          (Fin.rev_injective (congrArg Prod.snd heq))⟩
    have hmap : ((J ×ˢ Jᶜ).filter (fun ij => ij.2 < ij.1)).map e =
        (revChamber J ×ˢ (revChamber J)ᶜ).filter (fun ij => ij.1 < ij.2) := by
      ext uv
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        mem_revChamber_iff, e]
      refine ⟨?_, fun ⟨⟨hu, hv⟩, hlt⟩ => ⟨(Fin.rev uv.1, Fin.rev uv.2),
        ⟨⟨hu, hv⟩, Fin.rev_lt_rev.mpr hlt⟩, Prod.ext (Fin.rev_rev uv.1) (Fin.rev_rev uv.2)⟩⟩
      rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, hab⟩
      have hu : Fin.rev a = uv.1 := congrArg Prod.fst hab
      have hv : Fin.rev b = uv.2 := congrArg Prod.snd hab
      rw [← hu, ← hv, Fin.rev_rev, Fin.rev_rev, Fin.rev_lt_rev]
      exact ⟨⟨ha, hb⟩, hlt⟩
    rw [← hmap, Finset.card_map]
  exact ⟨hleft I, ((revChamber_properties p q I).1 ▸ hleft (revChamber I)).symm⟩

/-- Uniqueness of the anti-holomorphic discrete-series chamber of bidegree $(0, p q)$. -/
theorem antiChamber_unique_bideg {p q : ℕ} {I : Finset (Fin (p + q))}
    (hI : I ∈ chamberSet p q) :
    (holoDeg I = 0 ↔ I = antiChamber p q) ∧ (antiDeg I = p * q ↔ I = antiChamber p q) := by
  have huniq := holoChamber_unique_bideg ((revChamber_properties p q I).2.1.mpr hI)
  have hbideg := holoDeg_revChamber I
  have heq_iff : revChamber I = holoChamber p q ↔ I = antiChamber p q :=
    ⟨fun h => ((revChamber_properties p q I).1).symm.trans
      (by rw [h, (revChamber_properties p q I).2.2]),
      fun h => by rw [h, ← (revChamber_properties p q (holoChamber p q)).2.2,
        (revChamber_properties p q (holoChamber p q)).1]⟩
  rw [hbideg.1, hbideg.2, heq_iff] at huniq
  exact ⟨huniq.2, huniq.1⟩

private theorem card_pair_filter_eq_sum {n : ℕ} (I : Finset (Fin n))
    (rel : Fin n → Fin n → Prop) [DecidableRel rel] :
    ((I ×ˢ Iᶜ).filter (fun ij => rel ij.1 ij.2)).card =
      ∑ i ∈ I, (Iᶜ.filter (fun j => rel i j)).card := by
  let fib : Fin n → Finset (Fin n × Fin n) := fun i =>
    (Iᶜ.filter (fun j => rel i j)).map ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩
  have hbi : (I ×ˢ Iᶜ).filter (fun ij => rel ij.1 ij.2) = I.biUnion fib := by
    ext ij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, fib, Finset.mem_map]
    exact ⟨fun ⟨⟨hi, hj⟩, hr⟩ => ⟨ij.1, hi, ij.2, ⟨hj, hr⟩, Prod.ext rfl rfl⟩,
      fun ⟨_, hi, _, ⟨hj, hr⟩, heq⟩ => heq ▸ ⟨⟨hi, hj⟩, hr⟩⟩
  have hdisj : (I : Set (Fin n)).PairwiseDisjoint fib := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => by
      rcases Finset.mem_map.mp h₁ with ⟨_, _, heq₁⟩
      rcases Finset.mem_map.mp h₂ with ⟨_, _, heq₂⟩
      exact hne ((congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm))
  rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl (fun _ _ => Finset.card_map _)

/-- Compact central trace identity equating the compact shift sum to $r(I) - s(I)$. -/
theorem sum_compact_shift_eq_bideg {p q : ℕ} (I : Finset (Fin (p + q))) :
    ∑ i ∈ I, noncompactShift I i = (holoDeg I : ℤ) - (antiDeg I : ℤ) := by
  have hcongr : ∑ i ∈ I, noncompactShift I i =
      ∑ i ∈ I, (((Iᶜ.filter (fun j => i < j)).card : ℤ) -
        ((Iᶜ.filter (fun j => j < i)).card : ℤ)) :=
    Finset.sum_congr rfl (fun i hi => by simp only [noncompactShift, hi, ↓reduceIte])
  rw [hcongr, Finset.sum_sub_distrib, show holoDeg I = _ from card_pair_filter_eq_sum I (· < ·),
    show antiDeg I = _ from card_pair_filter_eq_sum I (fun i j => j < i), Nat.cast_sum,
    Nat.cast_sum]

/-! ### Part 4: Concrete Packet Realizations for $U(2, 1)$ & $U(2, 2)$ and 3 Sharpness Theorems -/

/-- Concrete invariant record of an individual discrete-series $L$-packet member of $U(p, q)$. -/
structure ChamberMember (p q : ℕ) where
  /-- Compact $p$-element subset $I \subseteq \mathrm{Fin}(p + q)$. -/
  compactSet : Finset (Fin (p + q))
  /-- Base $\mathrm{GL}_{p + q}$ highest weight $\lambda$. -/
  baseWeight : Fin (p + q) → ℤ
  /-- Doubled chamber Harish-Chandra parameter on $\mathfrak{t}_K$. -/
  hcParam : Fin (p + q) → ℤ
  /-- Minimal Blattner $K$-type highest weight $\mu_I(\lambda)$ on $\mathfrak{t}_K$. -/
  blattner : Fin (p + q) → ℤ
  /-- Holomorphic Hodge degree $r(I)$. -/
  holoCount : ℕ
  /-- Anti-holomorphic Hodge degree $s(I)$. -/
  antiCount : ℕ

/-- Canonical constructor assembling the complete discrete-series invariants of $(\lambda, I)$. -/
def packetMember {p q : ℕ} (lam : Fin (p + q) → ℤ) (I : Finset (Fin (p + q))) :
    ChamberMember p q where
  compactSet := I
  baseWeight := lam
  hcParam := chamberParam lam I
  blattner := blattnerParam lam I
  holoCount := holoDeg I
  antiCount := antiDeg I

/-- Projection identities for the canonical discrete-series packet member constructor. -/
@[simp]
theorem packetMember_invariants {p q : ℕ} (lam : Fin (p + q) → ℤ) (I : Finset (Fin (p + q))) :
    (packetMember lam I).compactSet = I ∧
      (packetMember lam I).hcParam = chamberParam lam I ∧
      (packetMember lam I).blattner = blattnerParam lam I ∧
      (packetMember lam I).holoCount + (packetMember lam I).antiCount = holoDeg I + antiDeg I :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Closed ground realization of the holomorphic member $\{0, 1\}$ of $U(2, 1)$ at $\lambda = 0$. -/
def u21MemberHolo : ChamberMember 2 1 := packetMember 0 {0, 1}

/-- Closed ground realization of the middle member $\{0, 2\}$ of $U(2, 1)$ at $\lambda = 0$. -/
def u21MemberMid : ChamberMember 2 1 := packetMember 0 {0, 2}

/-- Closed ground realization of the anti-holomorphic member $\{1, 2\}$ of $U(2, 1)$ at $0$. -/
def u21MemberAnti : ChamberMember 2 1 := packetMember 0 {1, 2}

/-- Dominance of the zero weight on $\mathrm{Fin}\ n$ for every rank $n \in \mathbb{N}$. -/
theorem isDominantWt_zero (n : ℕ) : IsDominantWt (0 : Fin n → ℤ) := fun _ _ _ => le_rfl

private theorem ext_fin3 {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private theorem ext_fin4 {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g :=
  funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

private theorem blattner0_of_shuf {p q : ℕ} {I : Finset (Fin (p + q))}
    {σ : Equiv.Perm (Fin (p + q))} {v : Fin (p + q) → ℤ} (hσ : chamberShuffle I = σ)
    (hv : v = fun k => noncompactShift I (σ k)) : v = blattnerParam 0 I :=
  hv.trans (funext fun k => by simp [blattnerParam, blattnerShift, hσ])

private theorem u21_shuffles_eq :
    chamberShuffle ({0, 1} : Finset (Fin 3)) = 1 ∧
      chamberShuffle ({0, 2} : Finset (Fin 3)) = Equiv.swap (1 : Fin 3) 2 ∧
      chamberShuffle ({1, 2} : Finset (Fin 3)) =
        Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 :=
  ⟨by rw [show ({0, 1} : Finset (Fin 3)) = holoChamber 2 1 by decide]
      exact chamberShuffle_holoChamber 2 1,
    shuf_eq_of_act (p := 2) (q := 1) (by decide) (by decide) (by decide) (by decide),
    shuf_eq_of_act (p := 2) (q := 1) (by decide) (by decide) (by decide) (by decide)⟩

/-- Complete enumeration of the $\binom{3}{2} = 3$ chambers of $U(2, 1)$ and extremal operations. -/
theorem u21_chamber_enumeration :
    ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) = chamberSet 2 1 ∧
      ({0, 1} : Finset (Fin 3)) = holoChamber 2 1 ∧
      ({1, 2} : Finset (Fin 3)) = antiChamber 2 1 ∧
      ({1, 2} : Finset (Fin 3)) = revChamber (p := 2) (q := 1) {0, 1} := by
  decide

/-- Ground evaluation of complement, swap equivalence, signature, and $2 \rho$ on $U(2, 1)$. -/
theorem u21_structural_eval :
    ({2} : Finset (Fin 3)) = complChamber (p := 2) (q := 1) {0, 1} ∧
      ({2} : Finset (Fin 3)) = (complSwapEquiv 2 1 ⟨({0, 1} : Finset (Fin 3)), by decide⟩).1 ∧
      ![1, -1, 1] = compactSign (p := 2) (q := 1) {0, 2} ∧
      ![2, 0, -2] = (twoRho : Fin 3 → ℤ) :=
  ⟨by decide, by decide, ext_fin3 (by decide) (by decide) (by decide), ext_fin3 rfl rfl rfl⟩

/-- Ground evaluation of root pairs and Hodge degrees on $\{0, 2\}$ in $U(2, 1)$. -/
theorem u21_rootPairs_eval :
    ({(0, 1)} : Finset (Fin 3 × Fin 3)) = holoRootPairs (p := 2) (q := 1) {0, 2} ∧
      ({(2, 1)} : Finset (Fin 3 × Fin 3)) = antiRootPairs (p := 2) (q := 1) {0, 2} ∧
      1 = holoDeg (p := 2) (q := 1) {0, 2} ∧ 1 = antiDeg (p := 2) (q := 1) {0, 2} := by
  decide

/-- Ground evaluation of doubled Harish-Chandra vector, shuffle, constructor, and packet size. -/
theorem u21_shuffle_and_packet_eval :
    ![2, 0, -2] = doubledHCChar (0 : Fin 3 → ℤ) ∧
      ![0, 2, 1] = (chamberShuffle ({0, 2} : Finset (Fin 3)) : Fin 3 → Fin 3) ∧
      u21MemberMid = packetMember 0 {0, 2} ∧
      3 = (packetBlattnerSet (p := 2) (q := 1) 0).card := by
  refine ⟨ext_fin3 rfl rfl rfl, ?_, rfl,
    (card_packetBlattnerSet (p := 2) (q := 1) (isDominantWt_zero 3)).1.symm⟩
  rw [u21_shuffles_eq.2.1]
  exact ext_fin3 (by decide) (by decide) (by decide)

/-- Field verification of the holomorphic $U(2, 1)$ member ($r = 2, s = 0$, $\mu = (1, 1, -2)$). -/
theorem u21_memberHolo_fields :
    ({0, 1} : Finset (Fin 3)) = ChamberMember.compactSet u21MemberHolo ∧
      (0 : Fin 3 → ℤ) = ChamberMember.baseWeight u21MemberHolo ∧
      ![2, 0, -2] = ChamberMember.hcParam u21MemberHolo ∧
      ![1, 1, -2] = ChamberMember.blattner u21MemberHolo := by
  refine ⟨rfl, rfl, ?_, blattner0_of_shuf (p := 2) (q := 1) u21_shuffles_eq.1
    (ext_fin3 (by decide) (by decide) (by decide))⟩
  change ![2, 0, -2] = chamberParam (p := 2) (q := 1) 0 {0, 1}
  unfold chamberParam
  rw [u21_shuffles_eq.1]
  exact ext_fin3 rfl rfl rfl

/-- Field verification of the middle $U(2, 1)$ member $\{0, 2\}$ and holomorphic bidegree. -/
theorem u21_memberMid_fields :
    (2, 0) = (ChamberMember.holoCount u21MemberHolo, ChamberMember.antiCount u21MemberHolo) ∧
      ![2, -2, 0] = chamberParam (p := 2) (q := 1) 0 {0, 2} ∧
      ![1, -1, 0] = ChamberMember.blattner u21MemberMid ∧
      (1, 1) = (ChamberMember.holoCount u21MemberMid, ChamberMember.antiCount u21MemberMid) := by
  refine ⟨by decide, ?_, blattner0_of_shuf (p := 2) (q := 1) u21_shuffles_eq.2.1
    (ext_fin3 (by decide) (by decide) (by decide)), by decide⟩
  unfold chamberParam
  rw [u21_shuffles_eq.2.1]
  exact ext_fin3 (by decide) (by decide) (by decide)

/-- Field verification of the anti-holomorphic $U(2, 1)$ member $\{1, 2\}$. -/
theorem u21_memberAnti_fields :
    ({1, 2} : Finset (Fin 3)) = ChamberMember.compactSet u21MemberAnti ∧
      ![-1, -1, 2] = ChamberMember.blattner u21MemberAnti ∧
      (0, 2) = (ChamberMember.holoCount u21MemberAnti, ChamberMember.antiCount u21MemberAnti) :=
  ⟨rfl, blattner0_of_shuf (p := 2) (q := 1) u21_shuffles_eq.2.2
    (ext_fin3 (by decide) (by decide) (by decide)), by decide⟩

/-- Closed ground realization of the $(4, 0)$ holomorphic member $\{0, 1\}$ of $U(2, 2)$. -/
def u22Member01 : ChamberMember 2 2 := packetMember 0 {0, 1}

/-- Closed ground realization of the $(3, 1)$ member $\{0, 2\}$ of $U(2, 2)$ at $\lambda = 0$. -/
def u22Member02 : ChamberMember 2 2 := packetMember 0 {0, 2}

/-- Closed ground realization of the outer $(2, 2)$ middle member $\{0, 3\}$ of $U(2, 2)$. -/
def u22Member03 : ChamberMember 2 2 := packetMember 0 {0, 3}

/-- Closed ground realization of the inner $(2, 2)$ middle member $\{1, 2\}$ of $U(2, 2)$. -/
def u22Member12 : ChamberMember 2 2 := packetMember 0 {1, 2}

/-- Closed ground realization of the $(1, 3)$ member $\{1, 3\}$ of $U(2, 2)$ at $\lambda = 0$. -/
def u22Member13 : ChamberMember 2 2 := packetMember 0 {1, 3}

/-- Closed ground realization of the $(0, 4)$ anti-holomorphic member $\{2, 3\}$ of $U(2, 2)$. -/
def u22Member23 : ChamberMember 2 2 := packetMember 0 {2, 3}

private theorem u22_shuffles_mid_and_ext :
    chamberShuffle ({0, 1} : Finset (Fin 4)) = 1 ∧
      chamberShuffle ({0, 2} : Finset (Fin 4)) = Equiv.swap (1 : Fin 4) 2 ∧
      chamberShuffle ({0, 3} : Finset (Fin 4)) =
        Equiv.swap (1 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 ∧
      chamberShuffle ({1, 2} : Finset (Fin 4)) =
        Equiv.swap (0 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1 :=
  ⟨by rw [show ({0, 1} : Finset (Fin 4)) = holoChamber 2 2 by decide]
      exact chamberShuffle_holoChamber 2 2,
    shuf_eq_of_act (p := 2) (q := 2) (by decide) (by decide) (by decide) (by decide),
    shuf_eq_of_act (p := 2) (q := 2) (by decide) (by decide) (by decide) (by decide),
    shuf_eq_of_act (p := 2) (q := 2) (by decide) (by decide) (by decide) (by decide)⟩

private theorem u22_shuffles_anti :
    chamberShuffle ({1, 3} : Finset (Fin 4)) =
        Equiv.swap (0 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 ∧
      chamberShuffle ({2, 3} : Finset (Fin 4)) =
        Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 :=
  ⟨shuf_eq_of_act (p := 2) (q := 2) (by decide) (by decide) (by decide) (by decide),
    shuf_eq_of_act (p := 2) (q := 2) (by decide) (by decide) (by decide) (by decide)⟩

/-- Enumeration of the $\binom{4}{2} = 6$ chambers of $U(2, 2)$ with rational Harish-Chandra and
Weyl shuffle evaluations. -/
theorem u22_packet_enumeration :
    ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} :
        Finset (Finset (Fin 4))) = chamberSet 2 2 ∧
      6 = (packetBlattnerSet (p := 2) (q := 2) 0).card ∧
      ![(3 : ℚ) / 2, 1 / 2, -1 / 2, -3 / 2] = fieldHCChar ℚ (0 : Fin 4 → ℤ) ∧
      (1 : Equiv.Perm (Fin 4)) =
        weylShuffleEquiv 2 2 (⟨holoChamber 2 2, holoChamber_mem 2 2⟩,
          (1 : Equiv.Perm (Fin 2)), (1 : Equiv.Perm (Fin 2))) := by
  refine ⟨by decide, (card_packetBlattnerSet (p := 2) (q := 2) (isDominantWt_zero 4)).1.symm,
    ext_fin4 (by norm_num [fieldHCChar, divp_mk0, doubledHCChar, twoRho])
      (by norm_num [fieldHCChar, divp_mk0, doubledHCChar, twoRho])
      (by norm_num [fieldHCChar, divp_mk0, doubledHCChar, twoRho])
      (by norm_num [fieldHCChar, divp_mk0, doubledHCChar, twoRho]), ?_⟩
  change (1 : Equiv.Perm (Fin 4)) =
    chamberShuffle (holoChamber 2 2) * blockPerm (1 : Equiv.Perm (Fin 2)) 1
  rw [chamberShuffle_holoChamber, one_mul]
  ext k
  rcases (finSumFinEquiv (m := 2) (n := 2)).surjective k with ⟨u | v, rfl⟩
  · simp [blockPerm]
  · simp [blockPerm]

/-- Ground verification of compact block-permutation, Weyl action, and Blattner fields for the
$(4, 0)$ and $(3, 1)$ members of $U(2, 2)$. -/
theorem u22_holo_and_02_fields :
    (1 : Equiv.Perm (Fin 4)) = blockPerm (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 2)) ∧
      ({0, 1} : Finset (Fin 4)) = permActChamber (p := 2) (q := 2) 1 {0, 1} ∧
      ![2, 2, -2, -2] = ChamberMember.blattner u22Member01 ∧
      ![2, 0, 0, -2] = ChamberMember.blattner u22Member02 := by
  refine ⟨?_, by decide, blattner0_of_shuf (p := 2) (q := 2) u22_shuffles_mid_and_ext.1
    (ext_fin4 (by decide) (by decide) (by decide) (by decide)),
    blattner0_of_shuf (p := 2) (q := 2) u22_shuffles_mid_and_ext.2.1
    (ext_fin4 (by decide) (by decide) (by decide) (by decide))⟩
  ext k
  rcases (finSumFinEquiv (m := 2) (n := 2)).surjective k with ⟨u | v, rfl⟩
  · simp [blockPerm]
  · simp [blockPerm]

/-- Ground Hodge bidegrees for $\{0, 1\}$, $\{0, 2\}$, $\{1, 3\}$, and $\{2, 3\}$ in $U(2, 2)$. -/
theorem u22_ext_bideg_fields :
    (4, 0) = (ChamberMember.holoCount u22Member01, ChamberMember.antiCount u22Member01) ∧
      (3, 1) = (ChamberMember.holoCount u22Member02, ChamberMember.antiCount u22Member02) ∧
      (1, 3) = (ChamberMember.holoCount u22Member13, ChamberMember.antiCount u22Member13) ∧
      (0, 4) = (ChamberMember.holoCount u22Member23, ChamberMember.antiCount u22Member23) := by
  decide

/-- Ground verification of minimal Blattner weights and chamber recovery on $U(2, 2)$. -/
theorem u22_anti_and_13_fields :
    ![0, -2, 2, 0] = ChamberMember.blattner u22Member13 ∧
      ![-2, -2, 2, 2] = ChamberMember.blattner u22Member23 ∧
      ({({0, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))) =
        recoverChamber (p := 2) (q := 2) 0 ![2, -2, 0, 0] := by
  have hm03 : blattnerParam (p := 2) (q := 2) 0 {0, 3} = ![2, -2, 0, 0] :=
    (blattner0_of_shuf (p := 2) (q := 2) u22_shuffles_mid_and_ext.2.2.1
      (ext_fin4 (by decide) (by decide) (by decide) (by decide))).symm
  refine ⟨blattner0_of_shuf (p := 2) (q := 2) u22_shuffles_anti.1
    (ext_fin4 (by decide) (by decide) (by decide) (by decide)),
    blattner0_of_shuf (p := 2) (q := 2) u22_shuffles_anti.2
    (ext_fin4 (by decide) (by decide) (by decide) (by decide)), ?_⟩
  rw [← hm03]
  exact ((recoverChamber_blattnerParam (p := 2) (q := 2) (I := {0, 3})
    (isDominantWt_zero 4) (by decide)).1).symm

/-- Ground evaluation of unpermuted and compact-torus shifts on $\{0, 3\}$ and $\{1, 2\}$. -/
theorem u22_mid_shifts_eval :
    ![2, 0, 0, -2] = noncompactShift (p := 2) (q := 2) {0, 3} ∧
      ![2, -2, 0, 0] = blattnerShift (p := 2) (q := 2) {0, 3} ∧
      ![2, -2, 0, 0] = blattnerParam (p := 2) (q := 2) 0 {0, 3} ∧
      ![0, 0, 2, -2] = ChamberMember.blattner u22Member12 := by
  have hb03 : ![2, -2, 0, 0] = blattnerShift (p := 2) (q := 2) {0, 3} := by
    unfold blattnerShift
    rw [u22_shuffles_mid_and_ext.2.2.1]
    exact ext_fin4 (by decide) (by decide) (by decide) (by decide)
  exact ⟨ext_fin4 (by decide) (by decide) (by decide) (by decide), hb03,
    blattner0_of_shuf (p := 2) (q := 2) u22_shuffles_mid_and_ext.2.2.1
      (ext_fin4 (by decide) (by decide) (by decide) (by decide)),
    blattner0_of_shuf (p := 2) (q := 2) u22_shuffles_mid_and_ext.2.2.2
      (ext_fin4 (by decide) (by decide) (by decide) (by decide))⟩

/-- **Sharpness 1A**: $\{0, 3\}$ and $\{1, 2\}$ share Hodge bidegree $(2, 2)$ and sum $0$. -/
theorem u22_mid_same_hodge_and_sum :
    (2, 2) = (ChamberMember.holoCount u22Member03, ChamberMember.antiCount u22Member03) ∧
      (2, 2) = (ChamberMember.holoCount u22Member12, ChamberMember.antiCount u22Member12) ∧
      0 = u22Member03.blattner 0 + u22Member03.blattner 1 ∧
      0 = u22Member12.blattner 0 + u22Member12.blattner 1 := by
  have hm03 : u22Member03.blattner = ![2, -2, 0, 0] := u22_mid_shifts_eval.2.2.1.symm
  have hm12 : u22Member12.blattner = ![0, 0, 2, -2] := u22_mid_shifts_eval.2.2.2.symm
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [hm03]
    simp
  · rw [hm12]
    simp

/-- **Sharpness 1B**: minimal Blattner $K$-types separate $\{0, 3\}$ and $\{1, 2\}$ in $U(2, 2)$. -/
theorem u22_blattner_separates_mid :
    ![2, -2, 0, 0] = ChamberMember.blattner u22Member03 ∧
      ({0, 3} : Finset (Fin 4)) ≠ {1, 2} ∧
      u22Member03.blattner ≠ u22Member12.blattner ∧
      IsKDominant 2 2 u22Member03.blattner := by
  have hm03 : u22Member03.blattner = ![2, -2, 0, 0] := u22_mid_shifts_eval.2.2.1.symm
  have hm12 : u22Member12.blattner = ![0, 0, 2, -2] := u22_mid_shifts_eval.2.2.2.symm
  refine ⟨hm03.symm, by decide, fun heq => ?_,
    isKDominant_blattnerParam (isDominantWt_zero 4) (by decide)⟩
  have h0 : u22Member03.blattner 0 = u22Member12.blattner 0 := congrFun heq 0
  rw [hm03, hm12] at h0
  norm_num at h0

/-- Non-dominant weight $(0, 1, 0)$ on $\mathrm{Fin}\ 3$ cancelling $\rho$ along $e_0 - e_1$. -/
def singularWallWt : Fin 3 → ℤ := ![0, 1, 0]

/-- Boundary wall-cancelling weight on $\mathrm{Fin}(p + q)$ taking value $1$ at index $p$. -/
def wallCancelWt (p q : ℕ) (k : Fin (p + q)) : ℤ := if (k : ℕ) = p then 1 else 0

/-- **Sharpness 2A**: at $\lambda = (0, 1, 0)$, $\{0, 2\}$ and $\{1, 2\}$ map to $(2, -2, 2)$. -/
theorem u21_singular_wall_collision :
    ![0, 0, 1] = wallCancelWt 2 1 ∧
      ![2, -2, 2] = chamberParam (p := 2) (q := 1) singularWallWt {0, 2} ∧
      chamberParam (p := 2) (q := 1) singularWallWt {0, 2} =
        chamberParam (p := 2) (q := 1) singularWallWt {1, 2} ∧
      singularWallWt 0 < singularWallWt 1 := by
  have hm : chamberParam (p := 2) (q := 1) singularWallWt {0, 2} = ![2, -2, 2] := by
    unfold chamberParam
    rw [u21_shuffles_eq.2.1]
    exact ext_fin3 (by decide) (by decide) (by decide)
  have ha : chamberParam (p := 2) (q := 1) singularWallWt {1, 2} = ![2, -2, 2] := by
    unfold chamberParam
    rw [u21_shuffles_eq.2.2]
    exact ext_fin3 (by decide) (by decide) (by decide)
  exact ⟨ext_fin3 (by decide) (by decide) (by decide), hm.symm, hm.trans ha.symm, by decide⟩

/-- **Sharpness 2B**: singular boundary wall collision across all noncompact $U(p, q)$. -/
theorem exists_wall_collision {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ¬ IsDominantWt (wallCancelWt p q) ∧
      ∃ I₁ ∈ chamberSet p q, ∃ I₂ ∈ chamberSet p q,
        I₁ ≠ I₂ ∧
          chamberParam (wallCancelWt p q) I₁ = chamberParam (wallCancelWt p q) I₂ := by
  let a : Fin (p + q) := ⟨p - 1, by omega⟩
  let b : Fin (p + q) := ⟨p, by omega⟩
  have ha0 : wallCancelWt p q a = 0 := by
    simp only [wallCancelWt, a, ite_eq_right_iff]
    omega
  have hb1 : wallCancelWt p q b = 1 := by simp [wallCancelWt, b]
  have hnot_dom : ¬ IsDominantWt (wallCancelWt p q) := fun hdom => by
    have hle := hdom a b (show p - 1 ≤ p by omega)
    omega
  let s : Equiv.Perm (Fin (p + q)) := Equiv.swap a b
  have hs_shuf : IsPQShuffle p q s := by
    refine ⟨fun u₁ u₂ hu => ?_, fun v₁ v₂ hv => ?_⟩
    · have hu₁_b : Fin.castAdd q u₁ ≠ b := fun h => absurd (congrArg Fin.val h) (ne_of_lt u₁.isLt)
      have hu₂_b : Fin.castAdd q u₂ ≠ b := fun h => absurd (congrArg Fin.val h) (ne_of_lt u₂.isLt)
      have hu₁_a : Fin.castAdd q u₁ ≠ a := fun h => by
        have hv : (u₁ : ℕ) = p - 1 := congrArg Fin.val h
        have hlt : (u₁ : ℕ) < (u₂ : ℕ) := hu
        have hu₂_lt := u₂.isLt
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hu₁_a hu₁_b]
      by_cases hu₂_a : Fin.castAdd q u₂ = a
      · rw [hu₂_a, Equiv.swap_apply_left]
        exact u₁.isLt
      · rw [Equiv.swap_apply_of_ne_of_ne hu₂_a hu₂_b]
        exact hu
    · have hv₁_a : Fin.natAdd p v₁ ≠ a := fun h => by
        have hv0 := congrArg Fin.val h
        simp only [Fin.val_natAdd, a] at hv0
        omega
      have hv₂_a : Fin.natAdd p v₂ ≠ a := fun h => by
        have hv0 := congrArg Fin.val h
        simp only [Fin.val_natAdd, a] at hv0
        omega
      have hv₂_b : Fin.natAdd p v₂ ≠ b := fun h => by
        have hv0 := congrArg Fin.val h
        have hlt : (v₁ : ℕ) < (v₂ : ℕ) := hv
        simp only [Fin.val_natAdd, b] at hv0
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hv₂_a hv₂_b]
      by_cases hv₁_b : Fin.natAdd p v₁ = b
      · rw [hv₁_b, Equiv.swap_apply_right, Fin.lt_def]
        simp only [Fin.val_natAdd, a]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hv₁_a hv₁_b, Fin.lt_def]
        have hlt : (v₁ : ℕ) < (v₂ : ℕ) := hv
        simp only [Fin.val_natAdd]
        omega
  let I₁ := holoChamber p q
  let I₂ := permActChamber s I₁
  have hI₂ : I₂ ∈ chamberSet p q := (permActChamber_laws s 1 I₁).2.2 (holoChamber_mem p q)
  have hne : I₁ ≠ I₂ := fun heq => by
    have hb_in₂ : b ∈ I₂ := by
      rw [mem_permActChamber, Equiv.symm_swap, Equiv.swap_apply_right, mem_holoChamber]
      change p - 1 < p
      omega
    exact Nat.lt_irrefl p (mem_holoChamber.mp (heq.symm ▸ hb_in₂))
  refine ⟨hnot_dom, I₁, holoChamber_mem p q, I₂, hI₂, hne, funext fun k => ?_⟩
  unfold chamberParam
  rw [chamberShuffle_holoChamber p q, (eq_chamberShuffle_of_shuf hI₂ hs_shuf rfl).symm,
    Equiv.Perm.coe_one, id_eq]
  have hcab : doubledHCChar (wallCancelWt p q) a = doubledHCChar (wallCancelWt p q) b := by
    simp only [doubledHCChar, twoRho, ha0, hb1, a, b]
    omega
  by_cases hka : k = a
  · rw [hka, Equiv.swap_apply_left, hcab]
  · by_cases hkb : k = b
    · rw [hkb, Equiv.swap_apply_right, hcab]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]

/-- **Sharpness 3A**: for $U(p, 0) = U(p)$, the chamber and Blattner packets are singletons. -/
theorem compact_collapse_singleton (p : ℕ) {lam : Fin (p + 0) → ℤ} (hlam : IsDominantWt lam) :
    Nat.choose (p + 0) p = 1 ∧ (chamberSet p 0).card = 1 ∧ (packetBlattnerSet lam).card = 1 := by
  have hch : Nat.choose (p + 0) p = 1 := by simp
  exact ⟨hch, (card_chamberSet p 0).2.trans hch, (card_packetBlattnerSet hlam).1.trans hch⟩

/-- **Sharpness 3B**: for $p \ge 1$, the Blattner packet has size $\ge 2$ iff $q \ge 1$. -/
theorem noncompact_packet_dichotomy {p q : ℕ} (hp : 1 ≤ p) {lam : Fin (p + q) → ℤ}
    (hlam : IsDominantWt lam) :
    (1 ≤ q → 2 ≤ (packetBlattnerSet lam).card) ∧ ((packetBlattnerSet lam).card = 1 ↔ q = 0) := by
  have hcard := (card_packetBlattnerSet hlam).1
  refine ⟨fun hq => hcard ▸ (two_le_choose_of_pos hp hq).2.1, ⟨fun h1 => ?_, fun h => ?_⟩⟩
  · by_contra hq0
    have h2 : 2 ≤ Nat.choose (p + q) p := (two_le_choose_of_pos hp (by omega)).2.1
    omega
  · subst h
    rw [hcard]
    simp

end RepresentationTheory.RealReductive.ChamberPacketCard
