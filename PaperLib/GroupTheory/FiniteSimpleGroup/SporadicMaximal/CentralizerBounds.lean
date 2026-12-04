module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Permutation and Symplectic Centralizer Bounds for $\mathrm{HS}$ and $\mathrm{Co}_3$

This module proves, under standard Lean axioms, three concrete finite-group centralizer bounds
used to separate maximal subgroup classes of $\mathrm{HS}$ and $\mathrm{Co}_3$:

1. Every involution in `Equiv.Perm (Fin 8)` ($S_8$) has centralizer order strictly less than
   $2{,}880$.
2. Every involution in a centerless extension $2^4.S_6$ of an abelian group of order $16$ by $S_6$
   has centralizer order strictly less than $2{,}880$.
3. Every element of order $5$ in $\mathrm{Sp}_6(\mathbb{F}_2)$ (and hence in any central extension
   $2.\mathrm{S}_6(2)$ of $\mathrm{Sp}_6(\mathbb{F}_2)$ by $C_2$) commutes with at most two
   elements of order $3$.

## Main definitions

- `PaperLib.SporadicMaximal.IsExtTwoFourS6`: extension predicate for $2^4.S_6$.
- `PaperLib.SporadicMaximal.IsCentralExtTwoSp6_2`: central extension predicate for
  $2.\mathrm{S}_6(2)$.

## Main results

- `PaperLib.SporadicMaximal.natCard_centralizer_lt_2880_perm_fin_eight`.
- `PaperLib.SporadicMaximal.natCard_centralizer_lt_2880_of_isExtTwoFourS6`.
- `PaperLib.SporadicMaximal.natCard_comm_orderThree_le_two_sp6_2`,
  `PaperLib.SporadicMaximal.natCard_comm_orderThree_le_two_of_isCentralExtTwoSp6_2`.

## References

- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson,
  *ATLAS of Finite Groups*, Oxford University Press, Oxford, 1985, ISBN 0-19-853199-0,
  pp. 46, 80, 134.
- S. S. Magliveras, *The subgroup structure of the Higman–Sims simple group*,
  *Bull. Amer. Math. Soc.* **77** (1971), 535–539,
  DOI: `10.1090/S0002-9904-1971-12743-X`.
- L. Finkelstein, *The maximal subgroups of Conway's group $C_3$ and McLaughlin's group*,
  *J. Algebra* **25** (1973), 58–89, DOI: `10.1016/0021-8693(73)90075-6`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics **251**,
  Springer-Verlag London, 2009, ISBN 978-1-84800-987-5,
  DOI: `10.1007/978-1-84800-988-2`.
-/

public section

namespace PaperLib.SporadicMaximal

open Matrix

section PermCentralizers

private lemma perm_involution_centralizer_le {n : ℕ} (_hn : 4 ≤ n) (x : Equiv.Perm (Fin n))
    (hx : orderOf x = 2) :
    Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin n)))) ≤
      max (2 * (n - 2).factorial) (n * (n - 2) * (n - 4).factorial) := by
  classical
  have hx2 : x * x = 1 := by
    have h := pow_orderOf_eq_one x
    rwa [hx, pow_two] at h
  have hx_invol : ∀ i : Fin n, x (x i) = i := fun i ↦ by
    have h := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ i) hx2
    simpa [Equiv.Perm.mul_apply] using h
  have hx_ne : x ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hx
    omega
  obtain ⟨a, ha⟩ : ∃ a : Fin n, x a ≠ a := by
    by_contra h
    push Not at h
    exact hx_ne (Equiv.ext h)
  let b : Fin n := x a
  have hba : b ≠ a := ha
  have hxb : x b = a := hx_invol a
  let C := Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin n)))
  have hcomm : ∀ (σ : C) (i : Fin n), σ.1 (x i) = x (σ.1 i) := fun σ i ↦ by
    have h : x * σ.1 = σ.1 * x := σ.2 x (Set.mem_singleton x)
    exact (congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ i) h).symm
  by_cases htrans : ∀ i : Fin n, i ≠ a → i ≠ b → x i = i
  · let T := {i : Fin n // i ≠ a ∧ i ≠ b}
    have hcardT : Fintype.card T = n - 2 := by
      have h : T ≃ ({a, b}ᶜ : Finset (Fin n)) :=
        { toFun := fun ⟨i, hi1, hi2⟩ ↦ ⟨i, by simp [hi1, hi2]⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨i, by simpa using hi⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr h, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
        Finset.card_pair hba.symm]
    have hσ_ab : ∀ σ : C, σ.1 a = a ∨ σ.1 a = b := fun σ ↦ by
      by_contra h
      push Not at h
      have hfix := htrans (σ.1 a) h.1 h.2
      rw [← hcomm σ a] at hfix
      exact ha (σ.1.injective hfix)
    have hσ_memT : ∀ (σ : C) (i : T), σ.1 i.1 ≠ a ∧ σ.1 i.1 ≠ b := fun σ i ↦ by
      constructor <;> intro heq
      · have hfix := htrans i.1 i.2.1 i.2.2
        have h1 : x a = a := by
          calc
            x a = x (σ.1 i.1) := by rw [heq]
            _ = σ.1 (x i.1) := (hcomm σ i.1).symm
            _ = σ.1 i.1 := by rw [hfix]
            _ = a := heq
        exact ha h1
      · have hfix := htrans i.1 i.2.1 i.2.2
        have h1 : x b = b := by
          calc
            x b = x (σ.1 i.1) := by rw [heq]
            _ = σ.1 (x i.1) := (hcomm σ i.1).symm
            _ = σ.1 i.1 := by rw [hfix]
            _ = b := heq
        exact ha (hxb.symm.trans h1).symm
    let φ : C → Bool × (T ↪ T) := fun σ ↦
      (decide (σ.1 a = a),
        ⟨fun i ↦ ⟨σ.1 i.1, hσ_memT σ i⟩, fun i j hij ↦
          Subtype.ext (σ.1.injective (congrArg Subtype.val hij))⟩)
    have hφ_inj : Function.Injective φ := by
      intro σ₁ σ₂ heq
      have hb_eq : decide (σ₁.1 a = a) = decide (σ₂.1 a = a) := congrArg Prod.fst heq
      have hT_eq : ∀ i : T, σ₁.1 i.1 = σ₂.1 i.1 := fun i ↦
        congrArg (fun f : T ↪ T ↦ (f i).1) (congrArg Prod.snd heq)
      have ha_eq : σ₁.1 a = σ₂.1 a := by
        rcases hσ_ab σ₁ with h1 | h1 <;> rcases hσ_ab σ₂ with h2 | h2
        · exact h1.trans h2.symm
        · simp [h1, h2, hba] at hb_eq
        · simp [h1, h2, hba] at hb_eq
        · exact h1.trans h2.symm
      apply Subtype.ext
      apply Equiv.ext
      intro i
      by_cases hia : i = a
      · rw [hia, ha_eq]
      · by_cases hib : i = b
        · rw [hib, show b = x a from rfl, hcomm σ₁ a, hcomm σ₂ a, ha_eq]
        · exact hT_eq ⟨i, hia, hib⟩
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_embedding_eq, hcardT,
      Nat.descFactorial_self] at hle
    rw [Nat.card_eq_fintype_card]
    exact le_trans hle (le_max_left _ _)
  · push Not at htrans
    obtain ⟨c, hca, hcb, hxc⟩ := htrans
    let d : Fin n := x c
    have hdc : d ≠ c := hxc
    have hda : d ≠ a := by
      intro h
      have : x d = x a := congrArg x h
      rw [hx_invol c] at this
      exact hcb this
    have hdb : d ≠ b := by
      intro h
      have : x d = x b := congrArg x h
      rw [hx_invol c, hxb] at this
      exact hca this
    let T := {i : Fin n // i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d}
    have hcardT : Fintype.card T = n - 4 := by
      have h : T ≃ ({a, b, c, d}ᶜ : Finset (Fin n)) :=
        { toFun := fun ⟨i, h1, h2, h3, h4⟩ ↦ ⟨i, by simp [h1, h2, h3, h4]⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨i, by simpa using hi⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have h4 : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hdc.symm]
        · simp [hcb.symm, hdb.symm]
        · simp [hba.symm, hca.symm, hda.symm]
      rw [Fintype.card_congr h, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, h4]
    let Pairs :=
      {p : Fin n × Fin n // x p.1 ≠ p.1 ∧ x p.2 ≠ p.2 ∧ p.2 ≠ p.1 ∧ p.2 ≠ x p.1}
    let Fiber (p : Pairs) :=
      T ↪ {j : Fin n // j ≠ p.1.1 ∧ j ≠ x p.1.1 ∧ j ≠ p.1.2 ∧ j ≠ x p.1.2}
    let φ : C → Sigma Fiber := fun σ ↦
      let p : Pairs := ⟨(σ.1 a, σ.1 c),
        ⟨fun h ↦ ha (σ.1.injective (by rwa [← hcomm σ a] at h)),
         fun h ↦ hxc (σ.1.injective (by rwa [← hcomm σ c] at h)),
         fun h ↦ hca (σ.1.injective h),
         fun h ↦ hcb (σ.1.injective (by rwa [← hcomm σ a] at h))⟩⟩
      ⟨p, ⟨fun i ↦ ⟨σ.1 i.1,
        ⟨fun h ↦ i.2.1 (σ.1.injective h),
         fun h ↦ i.2.2.1 (σ.1.injective (by rwa [← hcomm σ a] at h)),
         fun h ↦ i.2.2.2.1 (σ.1.injective h),
         fun h ↦ i.2.2.2.2 (σ.1.injective (by rwa [← hcomm σ c] at h))⟩⟩,
        fun i j hij ↦ Subtype.ext (σ.1.injective (congrArg Subtype.val hij))⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro σ₁ σ₂ heq
      have hp : (φ σ₁).1 = (φ σ₂).1 := congrArg Sigma.fst heq
      have ha_eq : σ₁.1 a = σ₂.1 a := congrArg (fun p : Pairs ↦ p.1.1) hp
      have hc_eq : σ₁.1 c = σ₂.1 c := congrArg (fun p : Pairs ↦ p.1.2) hp
      have hT_eq : ∀ i : T, σ₁.1 i.1 = σ₂.1 i.1 := fun i ↦ by
        have hval : ∀ (p₁ p₂ : Pairs) (f₁ : Fiber p₁) (f₂ : Fiber p₂),
            (⟨p₁, f₁⟩ : Sigma Fiber) = ⟨p₂, f₂⟩ → (f₁ i).1 = (f₂ i).1 := by
          intro p₁ p₂ f₁ f₂ h; cases h; rfl
        exact hval _ _ _ _ heq
      apply Subtype.ext; apply Equiv.ext; intro i
      by_cases hia : i = a
      · rw [hia, ha_eq]
      · by_cases hib : i = b
        · rw [hib, show b = x a from rfl, hcomm σ₁ a, hcomm σ₂ a, ha_eq]
        · by_cases hic : i = c
          · rw [hic, hc_eq]
          · by_cases hid : i = d
            · rw [hid, show d = x c from rfl, hcomm σ₁ c, hcomm σ₂ c, hc_eq]
            · exact hT_eq ⟨i, hia, hib, hic, hid⟩
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_sigma] at hle
    have hfib_le : ∀ p : Pairs, Fintype.card (Fiber p) = (n - 4).factorial := fun p ↦ by
      rw [Fintype.card_embedding_eq, hcardT]
      have hx1 : x p.1.1 ≠ p.1.1 := p.2.1
      have hx2 : x p.1.2 ≠ p.1.2 := p.2.2.1
      have hp21 : p.1.2 ≠ p.1.1 := p.2.2.2.1
      have hp2x1 : p.1.2 ≠ x p.1.1 := p.2.2.2.2
      have hx21 : x p.1.2 ≠ p.1.1 := fun h ↦ hp2x1 (by
        have := congrArg x h; rwa [hx_invol] at this)
      have hx2x1 : x p.1.2 ≠ x p.1.1 := fun h ↦ hp21 (by
        have := congrArg x h; rwa [hx_invol, hx_invol] at this)
      have hcard4 : ({p.1.1, x p.1.1, p.1.2, x p.1.2} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hx2.symm]
        · simp [hp2x1.symm, hx2x1.symm]
        · simp [hx1.symm, hp21.symm, hx21.symm]
      have heq_sub :
          {j : Fin n // j ≠ p.1.1 ∧ j ≠ x p.1.1 ∧ j ≠ p.1.2 ∧ j ≠ x p.1.2} ≃
            ({p.1.1, x p.1.1, p.1.2, x p.1.2}ᶜ : Finset (Fin n)) :=
        { toFun := fun ⟨j, a1, a2, a3, a4⟩ ↦ ⟨j, by simp [a1, a2, a3, a4]⟩,
          invFun := fun ⟨j, hj⟩ ↦ ⟨j, by simpa using hj⟩,
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr heq_sub, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
        hcard4, Nat.descFactorial_self]
    have hpairs_le : Fintype.card Pairs ≤ n * (n - 2) := by
      let S2 (u : Fin n) := {v : Fin n // v ≠ u ∧ v ≠ x u}
      have hS2_le : ∀ u : Fin n, Fintype.card (S2 u) ≤ n - 2 ∨ x u = u := fun u ↦ by
        by_cases hxu : x u = u
        · exact Or.inr hxu
        · left
          have heq : S2 u ≃ ({u, x u}ᶜ : Finset (Fin n)) :=
            { toFun := fun ⟨v, h1, h2⟩ ↦ ⟨v, by simp [h1, h2]⟩,
              invFun := fun ⟨v, hv⟩ ↦ ⟨v, by simpa using hv⟩,
              left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
            Finset.card_pair (Ne.symm hxu)]
      let Mv := {u : Fin n // x u ≠ u}
      let ψ' : Pairs → Sigma (fun u : Mv ↦ S2 u.1) :=
        fun p ↦ ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.2.1, p.2.2.2.2⟩⟩
      have hψ'_inj : Function.Injective ψ' := by
        intro p₁ p₂ h
        have h1 : p₁.1.1 = p₂.1.1 :=
          congrArg (fun z : Sigma (fun u : Mv ↦ S2 u.1) ↦ z.1.1) h
        have h2 : p₁.1.2 = p₂.1.2 := by
          have hval : ∀ (u₁ u₂ : Mv) (v₁ : S2 u₁.1) (v₂ : S2 u₂.1),
              (⟨u₁, v₁⟩ : Sigma (fun u : Mv ↦ S2 u.1)) = ⟨u₂, v₂⟩ →
                v₁.1 = v₂.1 := by
            intro u₁ u₂ v₁ v₂ h'; cases h'; rfl
          exact hval _ _ _ _ h
        exact Subtype.ext (Prod.ext h1 h2)
      have hle2 := Fintype.card_le_of_injective ψ' hψ'_inj
      rw [Fintype.card_sigma] at hle2
      calc
        Fintype.card Pairs ≤ ∑ u : Mv, Fintype.card (S2 u.1) := hle2
        _ ≤ ∑ _u : Mv, (n - 2) := Finset.sum_le_sum fun u _ ↦
              (hS2_le u.1).resolve_right u.2
        _ = Fintype.card Mv * (n - 2) := by simp
        _ ≤ n * (n - 2) := Nat.mul_le_mul_right _
              ((Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]))
    have hsum : ∑ p : Pairs, Fintype.card (Fiber p) = Fintype.card Pairs * (n - 4).factorial := by
      simp [hfib_le]
    rw [hsum] at hle
    rw [Nat.card_eq_fintype_card]
    exact le_trans (hle.trans (Nat.mul_le_mul_right _ hpairs_le)) (le_max_right _ _)

/-- Under standard Lean axioms: every involution in `Equiv.Perm (Fin 8)` ($S_8$) has centralizer
order strictly less than $2{,}880$. -/
theorem natCard_centralizer_lt_2880_perm_fin_eight (x : Equiv.Perm (Fin 8)) (hx : orderOf x = 2) :
    Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 8)))) < 2880 := by
  have h := perm_involution_centralizer_le (n := 8) (by decide) x hx
  have hbound : max (2 * (8 - 2).factorial) (8 * (8 - 2) * (8 - 4).factorial) < 2880 := by decide
  exact lt_of_le_of_lt h hbound

private lemma natCard_centralizer_le_48_perm_fin_six (x : Equiv.Perm (Fin 6)) (hx : orderOf x = 2) :
    Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 6)))) ≤ 48 := by
  have h := perm_involution_centralizer_le (n := 6) (by decide) x hx
  have hbound : max (2 * (6 - 2).factorial) (6 * (6 - 2) * (6 - 4).factorial) ≤ 48 := by decide
  exact h.trans hbound

/-- Extension predicate for the maximal subgroup $2^4.S_6$ of $\mathrm{HS}$: a group $K$ of order
$11{,}520$ with trivial center possessing a normal abelian subgroup $N$ of order $16$ with
quotient $K/N \simeq^* S_6$. -/
def IsExtTwoFourS6 (K : Type*) [Group K] : Prop :=
  Nat.card K = 11520 ∧
    Subgroup.center K = ⊥ ∧
    ∃ (N : Subgroup K), ∃ (_ : N.Normal), IsMulCommutative N ∧ Nat.card N = 16 ∧
      Nonempty (K ⧸ N ≃* Equiv.Perm (Fin 6))

private lemma index_six_le_of_perm_fin_six (H : Subgroup (Equiv.Perm (Fin 6)))
    (h1 : H.index ≠ 1) (h2 : H.index ≠ 2) : 6 ≤ H.index := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < H.index := Subgroup.index_pos
  let φ : alternatingGroup (Fin 6) →* Equiv.Perm (Equiv.Perm (Fin 6) ⧸ H) :=
    (MulAction.toPermHom (Equiv.Perm (Fin 6)) (Equiv.Perm (Fin 6) ⧸ H)).comp
      (alternatingGroup (Fin 6)).subtype
  have hsimp : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
  have hker_cases := hsimp.eq_bot_or_eq_top_of_normal φ.ker
  rcases hker_cases with hbot | htop
  · have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
    have hcard_le : Nat.card (alternatingGroup (Fin 6)) ≤
        Nat.card (Equiv.Perm (Equiv.Perm (Fin 6) ⧸ H)) :=
      Nat.card_le_card_of_injective φ hinj
    have hS6 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    have hA6_idx : (alternatingGroup (Fin 6)).index = 2 := by
      have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 6) →* ℤˣ) := by
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one _⟩
        · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
      have heq : Equiv.Perm (Fin 6) ⧸ alternatingGroup (Fin 6) ≃* ℤˣ :=
        (QuotientGroup.quotientKerEquivOfSurjective Equiv.Perm.sign hsurj)
      rw [Subgroup.index_eq_card, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
      decide
    have hA6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 6))
      rw [hA6_idx, hS6] at hmul
      omega
    have hPerm : Nat.card (Equiv.Perm (Equiv.Perm (Fin 6) ⧸ H)) = H.index.factorial := by
      classical
      have : Fintype (Equiv.Perm (Fin 6) ⧸ H) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
        ← Subgroup.index_eq_card]
    rw [hA6, hPerm] at hcard_le
    have hfac : H.index.factorial ≤ 120 := by
      have : H.index ≤ 5 := by omega
      exact (Nat.factorial_le this).trans (by decide)
    omega
  · have hA6_le : alternatingGroup (Fin 6) ≤ H := by
      intro g hg
      have hmem : (⟨g, hg⟩ : alternatingGroup (Fin 6)) ∈ φ.ker := by rw [htop]; trivial
      rw [MonoidHom.mem_ker] at hmem
      have hact := congrArg (fun σ : Equiv.Perm (Equiv.Perm (Fin 6) ⧸ H) ↦
        σ (QuotientGroup.mk 1 : Equiv.Perm (Fin 6) ⧸ H)) hmem
      change (QuotientGroup.mk g : Equiv.Perm (Fin 6) ⧸ H) = QuotientGroup.mk 1 at hact
      rw [QuotientGroup.eq] at hact
      simpa using H.inv_mem hact
    have hdvd : H.index ∣ (alternatingGroup (Fin 6)).index :=
      Subgroup.index_dvd_of_le hA6_le
    have hA6_idx : (alternatingGroup (Fin 6)).index = 2 := by
      have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 6) →* ℤˣ) := by
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one _⟩
        · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
      have heq : Equiv.Perm (Fin 6) ⧸ alternatingGroup (Fin 6) ≃* ℤˣ :=
        (QuotientGroup.quotientKerEquivOfSurjective Equiv.Perm.sign hsurj)
      rw [Subgroup.index_eq_card, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
      decide
    rw [hA6_idx] at hdvd
    have hle2 : H.index ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega

/-- Under standard Lean axioms: every involution in a finite group $K$ satisfying
`PaperLib.SporadicMaximal.IsExtTwoFourS6` has centralizer order strictly less than $2{,}880$. -/
theorem natCard_centralizer_lt_2880_of_isExtTwoFourS6 {K : Type*} [Group K] [Finite K]
    (hK : IsExtTwoFourS6 K) (x : K) (hx : orderOf x = 2) :
    Nat.card (Subgroup.centralizer ({x} : Set K)) < 2880 := by
  obtain ⟨hKcard, hZbot, N, hNnorm, hNcomm, hNcard, ⟨e⟩⟩ := hK
  let π : K →* Equiv.Perm (Fin 6) := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hπ_ker : π.ker = N := by
    ext g
    simp [π]
  let C := Subgroup.centralizer ({x} : Set K)
  have hx2 : x ^ 2 = 1 := by
    have h := pow_orderOf_eq_one x
    rwa [hx] at h
  have hx_ne : x ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hx
    omega
  by_cases hxN : x ∈ N
  · have hN_le_C : N ≤ C := by
      intro n hn y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact congrArg (fun z : N ↦ z.1)
        (hNcomm.is_comm.comm (⟨y, hxN⟩ : N) (⟨n, hn⟩ : N))
    let H : Subgroup (Equiv.Perm (Fin 6)) := C.map π
    have hH_idx : H.index = C.index := by
      have hcomap : H.comap π = C := by
        ext g
        simp only [Subgroup.mem_comap, H, Subgroup.mem_map]
        constructor
        · rintro ⟨c, hc, hcg⟩
          have hker : g * c⁻¹ ∈ π.ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hcg, mul_inv_cancel]
          rw [hπ_ker] at hker
          have hmul : (g * c⁻¹) * c ∈ C := C.mul_mem (hN_le_C hker) hc
          simpa using hmul
        · intro hg
          exact ⟨g, hg, rfl⟩
      rw [← hcomap]
      exact (Subgroup.index_comap_of_surjective H hπ_surj).symm
    have hidx_ne1 : H.index ≠ 1 := by
      intro h1
      rw [hH_idx] at h1
      have hCtop : C = ⊤ := Subgroup.index_eq_one.mp h1
      have hxZ : x ∈ Subgroup.center K := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hgC : g ∈ C := by rw [hCtop]; trivial
        exact (hgC x (Set.mem_singleton x)).symm
      rw [hZbot] at hxZ
      exact hx_ne hxZ
    have hidx_ne2 : H.index ≠ 2 := by
      intro h2
      rw [hH_idx] at h2
      have hCnorm : C.Normal := Subgroup.normal_of_index_eq_two h2
      obtain ⟨g, hgC⟩ : ∃ g : K, g ∉ C := by
        by_contra hall
        push Not at hall
        have hCtop : C = ⊤ := eq_top_iff.mpr fun g _ ↦ hall g
        rw [hCtop, Subgroup.index_top] at h2
        omega
      let y : K := g * x * g⁻¹
      have hyN : y ∈ N := hNnorm.conj_mem x hxN g
      have hxy_comm : x * y = y * x :=
        congrArg (fun z : N ↦ z.1)
          (hNcomm.is_comm.comm (⟨x, hxN⟩ : N) (⟨y, hyN⟩ : N))
      have hC_coset : ∀ k : K, k ∈ C ∨ k * g⁻¹ ∈ C := fun k ↦ by
        have hcard2 : Nat.card (K ⧸ C) = 2 := by
          rw [← Subgroup.index_eq_card, h2]
        have hg_ne : (QuotientGroup.mk g : K ⧸ C) ≠ 1 :=
          fun h ↦ hgC ((QuotientGroup.eq_one_iff g).mp h)
        by_cases hk : (QuotientGroup.mk k : K ⧸ C) = 1
        · exact Or.inl ((QuotientGroup.eq_one_iff k).mp hk)
        · right
          have hqeq : (QuotientGroup.mk k : K ⧸ C) = QuotientGroup.mk g := by
            classical
            have : Fintype (K ⧸ C) := Fintype.ofFinite _
            have hfc : Fintype.card (K ⧸ C) = 2 := by
              rwa [← Nat.card_eq_fintype_card]
            have h2elems : ({1, (QuotientGroup.mk g : K ⧸ C)} : Finset (K ⧸ C)) =
                Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_pair hg_ne.symm, hfc]
            have hmem : (QuotientGroup.mk k : K ⧸ C) ∈
                ({1, (QuotientGroup.mk g : K ⧸ C)} : Finset (K ⧸ C)) := by
              rw [h2elems]; exact Finset.mem_univ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hmem.resolve_left hk
          have hinv : (QuotientGroup.mk (k * g⁻¹) : K ⧸ C) = 1 := by
            change (QuotientGroup.mk k : K ⧸ C) * (QuotientGroup.mk g : K ⧸ C)⁻¹ = 1
            rw [hqeq, mul_inv_cancel]
          exact (QuotientGroup.eq_one_iff (k * g⁻¹)).mp hinv
      have hconj_x : ∀ c ∈ C, c * x * c⁻¹ = x := fun c hc ↦ by
        have h := hc x (Set.mem_singleton x)
        rw [← h, mul_inv_cancel_right]
      have hconj_y : ∀ c ∈ C, c * y * c⁻¹ = y := fun c hc ↦ by
        have hgc : g⁻¹ * c * g ∈ C := by
          simpa [mul_assoc] using hCnorm.conj_mem c hc g⁻¹
        have hx' := hconj_x (g⁻¹ * c * g) hgc
        calc
          c * y * c⁻¹ = g * ((g⁻¹ * c * g) * x * (g⁻¹ * c * g)⁻¹) * g⁻¹ := by
            dsimp only [y]; group
          _ = g * x * g⁻¹ := by rw [hx']
          _ = y := rfl
      have hg2 : g * g ∈ C := by
        rcases hC_coset (g * g) with h | h
        · exact h
        · exfalso
          exact hgC (by simpa [mul_assoc] using h)
      have hgy : g * y * g⁻¹ = x := by
        calc
          g * y * g⁻¹ = (g * g) * x * (g * g)⁻¹ := by dsimp only [y]; group
          _ = x := hconj_x (g * g) hg2
      have hxy_center : x * y ∈ Subgroup.center K := by
        rw [Subgroup.mem_center_iff]
        intro k
        suffices hconj : k * (x * y) * k⁻¹ = x * y by
          have := congrArg (· * k) hconj
          simpa [mul_assoc] using this
        rcases hC_coset k with hkC | hkgC
        · calc
            k * (x * y) * k⁻¹ = (k * x * k⁻¹) * (k * y * k⁻¹) := by group
            _ = x * y := by rw [hconj_x k hkC, hconj_y k hkC]
        · let c := k * g⁻¹
          have hk_eq : k = c * g := by simp [c]
          rw [hk_eq]
          calc
            (c * g) * (x * y) * (c * g)⁻¹
                = (c * (g * x * g⁻¹) * c⁻¹) * (c * (g * y * g⁻¹) * c⁻¹) := by group
            _ = (c * y * c⁻¹) * (c * x * c⁻¹) := by rw [hgy]
            _ = y * x := by rw [hconj_y c hkgC, hconj_x c hkgC]
            _ = x * y := hxy_comm.symm
      rw [hZbot] at hxy_center
      have hxy1 : x * y = 1 := hxy_center
      have hyx : y = x := by
        have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rwa [pow_two] at hx2)
        have h1 : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy1
        exact h1.trans hx_inv
      apply hgC
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have := congrArg (· * g) hyx
      simpa [y, mul_assoc] using this.symm
    have h6 : 6 ≤ H.index := index_six_le_of_perm_fin_six H hidx_ne1 hidx_ne2
    rw [hH_idx] at h6
    have hmul : Nat.card C * C.index = 11520 := by
      rw [Subgroup.card_mul_index, hKcard]
    have hC_le : Nat.card C ≤ 1920 := by nlinarith
    change Nat.card C < 2880
    omega
  · have hπx_ne : π x ≠ 1 := by
      intro h1
      have : x ∈ π.ker := h1
      rw [hπ_ker] at this
      exact hxN this
    have hπx2 : (π x) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
    have hord_πx : orderOf (π x) = 2 := by
      have hdvd : orderOf (π x) ∣ 2 := orderOf_dvd_of_pow_eq_one hπx2
      have hne1 : orderOf (π x) ≠ 1 := fun h1 ↦ hπx_ne (orderOf_eq_one_iff.mp h1)
      have hpos : 0 < orderOf (π x) := orderOf_pos (π x)
      have hle2 : orderOf (π x) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    let f : C →* Subgroup.centralizer ({π x} : Set (Equiv.Perm (Fin 6))) :=
      MonoidHom.codRestrict (π.comp C.subtype) _ fun c ↦ by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        change π x * π c.1 = π c.1 * π x
        rw [← map_mul, ← map_mul, c.2 x (Set.mem_singleton x)]
    have hker_le : Nat.card f.ker ≤ 16 := by
      let incl : f.ker → N := fun c ↦ ⟨c.1.1, by
        have hmem : c.1.1 ∈ π.ker := by
          have hc : f c = 1 := c.2
          exact congrArg Subtype.val hc
        rwa [hπ_ker] at hmem⟩
      have hincl_inj : Function.Injective incl := fun a b hab ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : N ↦ z.1) hab))
      exact (Nat.card_le_card_of_injective incl hincl_inj).trans (le_of_eq hNcard)
    have hrange_le : Nat.card f.range ≤ 48 := by
      have h1 : Nat.card f.range ≤
          Nat.card (Subgroup.centralizer ({π x} : Set (Equiv.Perm (Fin 6)))) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      exact h1.trans (natCard_centralizer_le_48_perm_fin_six (π x) hord_πx)
    have hcard_C : Nat.card C = Nat.card f.ker * Nat.card f.range := by
      have h1 := Subgroup.card_mul_index f.ker
      have h2 : f.ker.index = Nat.card f.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
      rw [h2] at h1
      exact h1.symm
    have hle : Nat.card C ≤ 16 * 48 := by
      rw [hcard_C]
      exact Nat.mul_le_mul hker_le hrange_le
    change Nat.card C < 2880
    omega

end PermCentralizers

section Sp6_2

/-- Central extension predicate for the maximal subgroup $2.\mathrm{S}_6(2)$ of $\mathrm{Co}_3$:
a group $K$ possessing a central subgroup $Z \le Z(K)$ of order $2$ with quotient
$K/Z \simeq^* \mathrm{Sp}_6(\mathbb{F}_2)$. -/
def IsCentralExtTwoSp6_2 (K : Type*) [Group K] : Prop :=
  ∃ (Z : Subgroup K), ∃ (_ : Z.Normal), Z ≤ Subgroup.center K ∧ Nat.card Z = 2 ∧
    Nonempty (K ⧸ Z ≃* Matrix.symplecticGroup (Fin 3) (ZMod 2))

private def recStep (a0 a1 a2 a3 : ZMod 2)
    (s : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  (s.2.1, s.2.2.1, s.2.2.2, a0 * s.1 + a1 * s.2.1 + a2 * s.2.2.1 + a3 * s.2.2.2)

private def recSeq15 (a0 a1 a2 a3 f1 f2 f3 : ZMod 2) (n : ℕ) : ZMod 2 :=
  ((recStep a0 a1 a2 a3)^[n] (0, f1, f2, f3)).1

private lemma recSeq15_recurrence (a0 a1 a2 a3 f1 f2 f3 : ZMod 2) (n : ℕ) :
    recSeq15 a0 a1 a2 a3 f1 f2 f3 (n + 4) =
      a0 * recSeq15 a0 a1 a2 a3 f1 f2 f3 n +
      a1 * recSeq15 a0 a1 a2 a3 f1 f2 f3 (n + 1) +
      a2 * recSeq15 a0 a1 a2 a3 f1 f2 f3 (n + 2) +
      a3 * recSeq15 a0 a1 a2 a3 f1 f2 f3 (n + 3) := by
  simp only [recSeq15, Function.iterate_succ_apply']
  rfl

private lemma recSeq15_eq_zero (a0 a1 a2 a3 f1 f2 f3 : ZMod 2)
    (hper : ∀ k : Fin 15,
      recSeq15 a0 a1 a2 a3 f1 f2 f3 (k.1 + 15) = recSeq15 a0 a1 a2 a3 f1 f2 f3 k.1)
    (hsym : ∀ k : Fin 15,
      recSeq15 a0 a1 a2 a3 f1 f2 f3 ((15 - k.1) % 15) = recSeq15 a0 a1 a2 a3 f1 f2 f3 k.1)
    (h3 : ∀ k : Fin 15,
      recSeq15 a0 a1 a2 a3 f1 f2 f3 k.1 +
      recSeq15 a0 a1 a2 a3 f1 f2 f3 ((k.1 + 5) % 15) +
      recSeq15 a0 a1 a2 a3 f1 f2 f3 ((k.1 + 10) % 15) = 0)
    (h5 : ∀ k : Fin 15,
      recSeq15 a0 a1 a2 a3 f1 f2 f3 k.1 +
      recSeq15 a0 a1 a2 a3 f1 f2 f3 ((k.1 + 3) % 15) +
      recSeq15 a0 a1 a2 a3 f1 f2 f3 ((k.1 + 6) % 15) +
      recSeq15 a0 a1 a2 a3 f1 f2 f3 ((k.1 + 9) % 15) +
      recSeq15 a0 a1 a2 a3 f1 f2 f3 ((k.1 + 12) % 15) = 0) :
    ∀ k : Fin 15, recSeq15 a0 a1 a2 a3 f1 f2 f3 k.1 = 0 := by
  revert a0 a1 a2 a3 f1 f2 f3
  decide

private lemma card_orderThree_gl2_zmod2 :
    Fintype.card {M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M ^ 3 = 1 ∧ M ≠ 1} = 2 := by
  decide

private lemma five_dvd_card_of_order_five_action {X : Type*} [Fintype X]
    (f : X → X) (hf5 : ∀ x, f^[5] x = x) (hfree : ∀ x, f x ≠ x) :
    5 ∣ Fintype.card X := by
  classical
  have hpow_mod : ∀ (n : ℕ) (x : X), f^[n] x = f^[n % 5] x := by
    intro n x
    have hdiv := (Nat.div_add_mod n 5).symm
    conv_lhs => rw [hdiv]
    rw [Function.iterate_add_apply]
    have hmul : ∀ q : ℕ, f^[5 * q] (f^[n % 5] x) = f^[n % 5] x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hf5, ih]
    exact hmul (n / 5)
  have hfree_fin : ∀ (x : X) (k : Fin 5), k ≠ 0 → f^[k.1] x ≠ x := by
    intro x k hk hfx
    have hiter : ∀ m : ℕ, f^[k.1 * m] x = x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hfx, ih]
    have h1 : f x = x := by
      fin_cases k
      · exact absurd rfl hk
      · simpa using hiter 1
      · have h := hiter 3
        rw [hpow_mod] at h
        simpa using h
      · have h := hiter 2
        rw [hpow_mod] at h
        simpa using h
      · have h := hiter 4
        rw [hpow_mod] at h
        simpa using h
    exact hfree x h1
  let r : X → X → Prop := fun x y ↦ ∃ k : Fin 5, f^[k.1] x = y
  let s : Setoid X :=
    { r := r
      iseqv :=
        { refl := fun x ↦ ⟨0, rfl⟩
          symm := fun {x y} ⟨k, hk⟩ ↦ by
            refine ⟨⟨(5 - k.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
            rw [← hk, ← Function.iterate_add_apply, hpow_mod]
            have hsum : ((5 - k.1) % 5 + k.1) % 5 = 0 := by omega
            rw [hsum]; rfl
          trans := fun {x y z} ⟨k₁, h1⟩ ⟨k₂, h2⟩ ↦ by
            refine ⟨⟨(k₂.1 + k₁.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
            rw [← hpow_mod, Function.iterate_add_apply, h1, h2] } }
  let φ : Quotient s × Fin 5 → X := fun ⟨q, k⟩ ↦ f^[k.1] (Quotient.out q)
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ heq
      have hrel : s.r (Quotient.out q₁) (Quotient.out q₂) := by
        refine s.iseqv.trans ⟨k₁, heq⟩ ?_
        exact s.iseqv.symm ⟨k₂, rfl⟩
      have hq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound hrel
      subst hq
      have hdiff : f^[((k₁.1 + (5 - k₂.1)) % 5)] (Quotient.out q₁) = Quotient.out q₁ := by
        rw [← hpow_mod, Function.iterate_add_apply]
        have hback : f^[5 - k₂.1] (f^[k₂.1] (Quotient.out q₁)) = Quotient.out q₁ := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt k₂.2), hf5]
        have heq' : f^[k₁.1] (Quotient.out q₁) = f^[k₂.1] (Quotient.out q₁) := heq
        calc
          f^[k₁.1] (f^[5 - k₂.1] (Quotient.out q₁))
              = f^[5 - k₂.1] (f^[k₁.1] (Quotient.out q₁)) := by
                rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
          _ = f^[5 - k₂.1] (f^[k₂.1] (Quotient.out q₁)) := by rw [heq']
          _ = Quotient.out q₁ := hback
      have hzero : (⟨(k₁.1 + (5 - k₂.1)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = 0 := by
        by_contra hne
        exact hfree_fin (Quotient.out q₁) _ hne hdiff
      have hmod0 : (k₁.1 + (5 - k₂.1)) % 5 = 0 := congrArg Fin.val hzero
      have hk : k₁ = k₂ := Fin.ext (by omega)
      exact Prod.ext rfl hk
    · intro x
      have hrel : s.r (Quotient.out (Quotient.mk s x)) x :=
        Quotient.exact (Quotient.out_eq (Quotient.mk s x))
      obtain ⟨k, hk⟩ := hrel
      exact ⟨(Quotient.mk s x, k), hk⟩
  have hcard : Fintype.card X = Fintype.card (Quotient s) * 5 := by
    rw [← Fintype.card_congr (Equiv.ofBijective φ hbij), Fintype.card_prod, Fintype.card_fin]
  exact ⟨Fintype.card (Quotient s), by rw [hcard, mul_comm]⟩

private abbrev SympV : Type := Fin 3 ⊕ Fin 3 → ZMod 2

private def sympOmega (u v : SympV) : ZMod 2 :=
  u ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ v)

private lemma sympOmega_symm (u v : SympV) : sympOmega u v = sympOmega v u := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hJ_symm : (Matrix.J (Fin 3) (ZMod 2))ᵀ = Matrix.J (Fin 3) (ZMod 2) := by
    rw [Matrix.J_transpose]
    ext i j
    exact hneg _
  change u ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ v) = v ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ u)
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hJ_symm]

private lemma sympOmega_alt (u : SympV) : sympOmega u u = 0 := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  change u ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ u) = 0
  simp only [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have h1 : ∑ x : Fin 3, u (Sum.inl x) * ∑ y : Fin 3,
      (-(if x = y then (1 : ZMod 2) else 0)) * u (Sum.inr y) =
      ∑ x : Fin 3, u (Sum.inl x) * u (Sum.inr x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [hneg]
  have h2 : ∑ x : Fin 3, u (Sum.inr x) * ∑ y : Fin 3,
      (if x = y then (1 : ZMod 2) else 0) * u (Sum.inl y) =
      ∑ x : Fin 3, u (Sum.inl x) * u (Sum.inr x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [mul_comm]
  rw [h1, h2]
  have hdouble : ∀ z : ZMod 2, z + z = 0 := by decide
  exact hdouble _

private lemma sympOmega_nondeg (u : SympV) (hu : ∀ v : SympV, sympOmega u v = 0) : u = 0 := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hJ_sq : Matrix.J (Fin 3) (ZMod 2) * Matrix.J (Fin 3) (ZMod 2) = 1 := by
    rw [Matrix.J_squared]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, hneg]
  have hJu : Matrix.J (Fin 3) (ZMod 2) *ᵥ u = 0 := by
    ext i
    have hi := hu (Pi.single i 1)
    have hdot : sympOmega (Pi.single i 1) u = (Matrix.J (Fin 3) (ZMod 2) *ᵥ u) i := by
      change Pi.single i (1 : ZMod 2) ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ u) = _
      simp [single_dotProduct]
    rw [← hdot, sympOmega_symm]
    exact hi
  calc
    u = (Matrix.J (Fin 3) (ZMod 2) * Matrix.J (Fin 3) (ZMod 2)) *ᵥ u := by
      rw [hJ_sq, Matrix.one_mulVec]
    _ = Matrix.J (Fin 3) (ZMod 2) *ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ u) := by
      rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hJu, Matrix.mulVec_zero]

private lemma sympOmega_isom (A : Matrix.symplecticGroup (Fin 3) (ZMod 2)) (u v : SympV) :
    sympOmega (A.1 *ᵥ u) (A.1 *ᵥ v) = sympOmega u v := by
  have hA : A.1ᵀ * Matrix.J (Fin 3) (ZMod 2) * A.1 = Matrix.J (Fin 3) (ZMod 2) :=
    SymplecticGroup.mem_iff'.mp A.2
  change (A.1 *ᵥ u) ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ (A.1 *ᵥ v)) =
    u ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ v)
  rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hA]

private lemma sp6_2_orderThree_fix_range (T S : Matrix.symplecticGroup (Fin 3) (ZMod 2))
    (hT5 : T.1 ^ 5 = 1) (hST : S * T = T * S) (hS3 : orderOf S = 3)
    (hdisj : LinearMap.ker (Matrix.toLin' (T.1 - 1)) ⊓
      LinearMap.range (Matrix.toLin' (T.1 - 1)) = ⊥)
    (hdim_V₄ : Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (T.1 - 1))) = 4)
    (hV₄_sum : ∀ v ∈ LinearMap.range (Matrix.toLin' (T.1 - 1)),
      (1 + T.1 + T.1 ^ 2 + T.1 ^ 3 + T.1 ^ 4) *ᵥ v = 0)
    (hω_V₄_nondeg : ∀ u ∈ LinearMap.range (Matrix.toLin' (T.1 - 1)),
      (∀ v ∈ LinearMap.range (Matrix.toLin' (T.1 - 1)), sympOmega u v = 0) → u = 0) :
    ∀ v ∈ LinearMap.range (Matrix.toLin' (T.1 - 1)), S.1 *ᵥ v = v := by
  classical
  let V₁ : Submodule (ZMod 2) SympV := LinearMap.ker (Matrix.toLin' (T.1 - 1))
  let V₄ : Submodule (ZMod 2) SympV := LinearMap.range (Matrix.toLin' (T.1 - 1))
  have hV₁_mem : ∀ v : SympV, v ∈ V₁ ↔ T.1 *ᵥ v = v := fun v ↦ by
    simp only [V₁, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
  have hSTm : S.1 * T.1 = T.1 * S.1 := congrArg Subtype.val hST
  have hS3m : S.1 ^ 3 = 1 := by
    have h := pow_orderOf_eq_one S
    rw [hS3] at h
    simpa using congrArg Subtype.val h
  have hS_pres_V₄ : ∀ v ∈ V₄, S.1 *ᵥ v ∈ V₄ := by
    rintro _ ⟨y, rfl⟩
    refine ⟨S.1 *ᵥ y, ?_⟩
    change (T.1 - 1) *ᵥ (S.1 *ᵥ y) = S.1 *ᵥ ((T.1 - 1) *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_sub, sub_mul, mul_one, one_mul, hSTm]
  by_contra hnot
  push Not at hnot
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hnot
  let w : SympV := S.1 *ᵥ v₀ + v₀
  have hw_mem : w ∈ V₄ := V₄.add_mem (hS_pres_V₄ v₀ hv₀_mem) hv₀_mem
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv₀_ne
    ext i
    have hi := congrFun h0 i
    change (S.1 *ᵥ v₀) i + v₀ i = 0 at hi
    have heq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact heq _ _ hi
  have hS_sum_w : (1 + S.1 + S.1 ^ 2) *ᵥ w = 0 := by
    have h2 : ∀ M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2), M + M = 0 := fun M ↦ by
      ext i j; exact (by decide : ∀ z : ZMod 2, z + z = 0) (M i j)
    have hmul : (1 + S.1 + S.1 ^ 2) * (S.1 + 1) = S.1 ^ 3 + 1 := by
      calc
        (1 + S.1 + S.1 ^ 2) * (S.1 + 1)
            = S.1 ^ 3 + 1 + (S.1 + S.1) + (S.1 ^ 2 + S.1 ^ 2) := by noncomm_ring
        _ = S.1 ^ 3 + 1 := by rw [h2 S.1, h2 (S.1 ^ 2), add_zero, add_zero]
    have hS3_add : S.1 ^ 3 + (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2)) = 0 := by
      rw [hS3m]
      exact h2 1
    have hw_eq : w = (S.1 + 1) *ᵥ v₀ := by
      simp [w, Matrix.add_mulVec, Matrix.one_mulVec]
    rw [hw_eq, Matrix.mulVec_mulVec, hmul, hS3_add, Matrix.zero_mulVec]
  let M : Matrix.symplecticGroup (Fin 3) (ZMod 2) := T * S
  have hM_pow : ∀ k : ℕ, M.1 ^ k = T.1 ^ k * S.1 ^ k := fun k ↦
    Commute.mul_pow hSTm.symm k
  have hM15 : M.1 ^ 15 = 1 := by
    have hT15 : T.1 ^ 15 = 1 := by rw [show (15 : ℕ) = 5 * 3 by rfl, pow_mul, hT5, one_pow]
    have hS15 : S.1 ^ 15 = 1 := by rw [show (15 : ℕ) = 3 * 5 by rfl, pow_mul, hS3m, one_pow]
    rw [hM_pow 15, hT15, hS15, one_mul]
  have hM5 : M.1 ^ 5 = S.1 ^ 2 := by
    have hS5 : S.1 ^ 5 = S.1 ^ 2 := by
      rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hS3m, one_mul]
    rw [hM_pow 5, hT5, hS5, one_mul]
  have hM10 : M.1 ^ 10 = S.1 := by
    have hT10 : T.1 ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, hT5, one_pow]
    have hS10 : S.1 ^ 10 = S.1 := by
      rw [show (10 : ℕ) = 3 * 3 + 1 by rfl, pow_add, pow_mul, hS3m, one_pow, one_mul, pow_one]
    rw [hM_pow 10, hT10, hS10, one_mul]
  have hM3 : M.1 ^ 3 = T.1 ^ 3 := by
    rw [hM_pow 3, hS3m, Matrix.mul_one]
  have hM6 : M.1 ^ 6 = T.1 := by
    have hT6 : T.1 ^ 6 = T.1 := by
      rw [show (6 : ℕ) = 5 + 1 by rfl, pow_add, hT5, one_mul, pow_one]
    have hS6 : S.1 ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hS3m, one_pow]
    rw [hM_pow 6, hT6, hS6, Matrix.mul_one]
  have hM9 : M.1 ^ 9 = T.1 ^ 4 := by
    have hT9 : T.1 ^ 9 = T.1 ^ 4 := by
      rw [show (9 : ℕ) = 5 + 4 by rfl, pow_add, hT5, one_mul]
    have hS9 : S.1 ^ 9 = 1 := by rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hS3m, one_pow]
    rw [hM_pow 9, hT9, hS9, Matrix.mul_one]
  have hM12 : M.1 ^ 12 = T.1 ^ 2 := by
    have hT12 : T.1 ^ 12 = T.1 ^ 2 := by
      rw [show (12 : ℕ) = 5 * 2 + 2 by rfl, pow_add, pow_mul, hT5, one_pow, one_mul]
    have hS12 : S.1 ^ 12 = 1 := by rw [show (12 : ℕ) = 3 * 4 by rfl, pow_mul, hS3m, one_pow]
    rw [hM_pow 12, hT12, hS12, Matrix.mul_one]
  have hM_pres_V₄ : ∀ v ∈ V₄, M.1 *ᵥ v ∈ V₄ := by
    intro v hv
    change (T.1 * S.1) *ᵥ v ∈ V₄
    rw [← Matrix.mulVec_mulVec]
    have hv' : S.1 *ᵥ v ∈ V₄ := hS_pres_V₄ v hv
    obtain ⟨y, hy⟩ := hv'
    refine ⟨T.1 *ᵥ y, ?_⟩
    change (T.1 - 1) *ᵥ (T.1 *ᵥ y) = T.1 *ᵥ (S.1 *ᵥ v)
    rw [← hy, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_mul, mul_sub,
      one_mul, mul_one]
  have hMk_mem : ∀ k : ℕ, (M.1 ^ k) *ᵥ w ∈ V₄ := by
    intro k
    induction k with
    | zero => simpa using hw_mem
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hM_pres_V₄ _ ih
  let W : Submodule (ZMod 2) SympV :=
    Submodule.span (ZMod 2) (Set.range fun k : Fin 15 ↦ (M.1 ^ k.1) *ᵥ w)
  have hW_le : W ≤ V₄ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hMk_mem k.1
  have hW_T_inv : ∀ u ∈ W, T.1 *ᵥ u ∈ W := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩
      have hTk : T.1 *ᵥ ((M.1 ^ k.1) *ᵥ w) = (M.1 ^ ((k.1 + 6) % 15)) *ᵥ w := by
        rw [Matrix.mulVec_mulVec, ← hM6, ← pow_add]
        have hmod : ∀ n : ℕ, M.1 ^ n = M.1 ^ (n % 15) := fun n ↦ by
          conv_lhs => rw [← Nat.div_add_mod n 15]
          rw [pow_add, pow_mul, hM15, one_pow, one_mul]
        rw [hmod (6 + k.1), add_comm]
      rw [hTk]
      exact Submodule.subset_span ⟨⟨(k.1 + 6) % 15, Nat.mod_lt _ (by decide)⟩, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mulVec_add]
      exact W.add_mem hx hy
    · intro a x _ hx
      rw [Matrix.mulVec_smul]
      exact W.smul_mem a hx
  have hW_eq_V₄ : W = V₄ := by
    apply Submodule.eq_of_le_of_finrank_eq hW_le
    have hle4 : Module.finrank (ZMod 2) W ≤ 4 :=
      (Submodule.finrank_mono hW_le).trans (le_of_eq hdim_V₄)
    have hpos : 0 < Module.finrank (ZMod 2) W := by
      by_contra h0
      have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hwW : w ∈ W := by
        have : (M.1 ^ (0 : Fin 15).1) *ᵥ w = w := by simp
        rw [← this]
        exact Submodule.subset_span ⟨0, rfl⟩
      rw [hWbot] at hwW
      exact hw_ne hwW
    let Wnz := {u : W // u.1 ≠ 0}
    have hT_nz : ∀ u : Wnz, T.1 *ᵥ u.1.1 ≠ 0 := fun u h0 ↦ by
      apply u.2
      calc
        u.1.1 = (T.1 ^ 4 * T.1) *ᵥ u.1.1 := by rw [← pow_succ, hT5, Matrix.one_mulVec]
        _ = T.1 ^ 4 *ᵥ (T.1 *ᵥ u.1.1) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    let gW : Wnz → Wnz := fun u ↦ ⟨⟨T.1 *ᵥ u.1.1, hW_T_inv u.1.1 u.1.2⟩, hT_nz u⟩
    have hgW_iter : ∀ (k : ℕ) (u : Wnz), (gW^[k] u).1.1 = (T.1 ^ k) *ᵥ u.1.1 := by
      intro k
      induction k with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
        exact congrArg (T.1 *ᵥ ·) (ih u)
    have h5dvd : 5 ∣ Fintype.card Wnz := by
      refine five_dvd_card_of_order_five_action gW ?_ ?_
      · intro u
        apply Subtype.ext; apply Subtype.ext
        rw [hgW_iter 5 u, hT5, Matrix.one_mulVec]
      · intro u hu
        have hfix : T.1 *ᵥ u.1.1 = u.1.1 := congrArg (fun z : Wnz ↦ z.1.1) hu
        have hmem1 : u.1.1 ∈ V₁ := (hV₁_mem _).mpr hfix
        have hmem4 : u.1.1 ∈ V₄ := hW_le u.1.2
        have hmem_bot : u.1.1 ∈ V₁ ⊓ V₄ := ⟨hmem1, hmem4⟩
        rw [hdisj] at hmem_bot
        exact u.2 hmem_bot
    have hcardW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
      have h := Fintype.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv
      simpa [Fintype.card_fun, ZMod.card] using h
    have hcard_nz : Fintype.card Wnz = 2 ^ Module.finrank (ZMod 2) W - 1 := by
      have heq : Wnz ≃ {u : W // u ≠ 0} :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u, fun h ↦ hu (congrArg Subtype.val h)⟩
          invFun := fun ⟨u, hu⟩ ↦ ⟨u, fun h ↦ hu (Subtype.ext h)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardW]
    rw [hcard_nz] at h5dvd
    set dW := Module.finrank (ZMod 2) W
    interval_cases dW
    all_goals first | exact hdim_V₄.symm | norm_num at h5dvd
  have hex_rec : ∃ a0 a1 a2 a3 : ZMod 2,
      (M.1 ^ 4) *ᵥ w =
        a0 • w + a1 • (M.1 *ᵥ w) + a2 • ((M.1 ^ 2) *ᵥ w) + a3 • ((M.1 ^ 3) *ᵥ w) := by
    have hspan_eq :
        Submodule.span (ZMod 2) (Set.range fun i : Fin 4 ↦ (M.1 ^ i.1) *ᵥ w) = V₄ := by
      let U : Submodule (ZMod 2) SympV :=
        Submodule.span (ZMod 2) (Set.range fun i : Fin 4 ↦ (M.1 ^ i.1) *ᵥ w)
      have hU_le : U ≤ V₄ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hMk_mem i.1
      by_contra hne
      have hlt4 : Module.finrank (ZMod 2) U < 4 := by
        have hle := Submodule.finrank_mono hU_le
        have hV4_4 : Module.finrank (ZMod 2) V₄ = 4 := hdim_V₄
        by_contra hge
        have heq : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V₄ := by omega
        exact hne (Submodule.eq_of_le_of_finrank_eq hU_le heq)
      have hnotli : ¬ LinearIndependent (ZMod 2) (fun i : Fin 4 ↦ (M.1 ^ i.1) *ᵥ w) := by
        intro hli
        have hfr : Module.finrank (ZMod 2) U = Fintype.card (Fin 4) := finrank_span_eq_card hli
        rw [Fintype.card_fin] at hfr
        omega
      rw [Fintype.linearIndependent_iff] at hnotli
      push Not at hnotli
      obtain ⟨c, hcsum, j₀, hj₀⟩ := hnotli
      have hd_ex : ∃ d : Fin 4, c d ≠ 0 ∧ ∀ i : Fin 4, d < i → c i = 0 := by
        by_cases h3 : c 3 ≠ 0
        · exact ⟨3, h3, fun i hi ↦ by omega⟩
        · by_cases h2 : c 2 ≠ 0
          · exact ⟨2, h2, fun i hi ↦ by
              have : i = 3 := by omega
              subst this; exact not_not.mp h3⟩
          · by_cases h1 : c 1 ≠ 0
            · exact ⟨1, h1, fun i hi ↦ by
                have : i = 2 ∨ i = 3 := by omega
                rcases this with rfl | rfl <;> exact not_not.mp (by assumption)⟩
            · exact ⟨0, by
                fin_cases j₀
                · exact hj₀
                · exact absurd hj₀ h1
                · exact absurd hj₀ h2
                · exact absurd hj₀ h3,
                fun i hi ↦ by
                  have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
                  rcases this with rfl | rfl | rfl <;> exact not_not.mp (by assumption)⟩
      obtain ⟨d, hcd, hcd_max⟩ := hd_ex
      have hcd1 : c d = 1 := by
        have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact this _ hcd
      let U' : Submodule (ZMod 2) SympV :=
        Submodule.span (ZMod 2) (Set.range fun i : Fin d.1 ↦ (M.1 ^ i.1) *ᵥ w)
      have hMd_mem : (M.1 ^ d.1) *ᵥ w ∈ U' := by
        have hsub : ∑ i : Fin 4, c i • ((M.1 ^ i.1) *ᵥ w) =
            c d • ((M.1 ^ d.1) *ᵥ w) +
              ∑ i ∈ Finset.univ.erase d, c i • ((M.1 ^ i.1) *ᵥ w) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ d)).symm
        rw [hsub, hcd1, one_smul] at hcsum
        have heq_sum : (M.1 ^ d.1) *ᵥ w =
            ∑ i ∈ Finset.univ.erase d, c i • ((M.1 ^ i.1) *ᵥ w) := by
          ext t
          have ht := congrFun hcsum t
          simp only [Pi.add_apply, Pi.zero_apply] at ht
          have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
          exact this _ _ ht
        rw [heq_sum]
        refine Submodule.sum_mem U' fun i hi ↦ ?_
        by_cases hilt : i < d
        · exact U'.smul_mem (c i) (Submodule.subset_span ⟨⟨i.1, hilt⟩, rfl⟩)
        · have hgt : d < i := lt_of_le_of_ne (not_lt.mp hilt) (Finset.ne_of_mem_erase hi).symm
          rw [hcd_max i hgt, zero_smul]
          exact U'.zero_mem
      have hU'_M : ∀ u ∈ U', M.1 *ᵥ u ∈ U' := by
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨i, rfl⟩
          rw [Matrix.mulVec_mulVec, ← pow_succ']
          by_cases hlt' : i.1 + 1 < d.1
          · exact Submodule.subset_span ⟨⟨i.1 + 1, hlt'⟩, rfl⟩
          · have heq' : i.1 + 1 = d.1 := by omega
            rw [heq']
            exact hMd_mem
        · simp
        · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact U'.add_mem hx hy
        · intro a x _ hx; rw [Matrix.mulVec_smul]; exact U'.smul_mem a hx
      have hMk_U' : ∀ k : ℕ, (M.1 ^ k) *ᵥ w ∈ U' := by
        intro k
        induction k with
        | zero =>
          by_cases hd0 : d.1 = 0
          · simpa [hd0] using hMd_mem
          · exact Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, by simp⟩
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          exact hU'_M _ ih
      have hW_le_U' : W ≤ U' := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact hMk_U' k.1
      have hU'_le_3 : Module.finrank (ZMod 2) U' ≤ 3 := by
        have h1 : Module.finrank (ZMod 2) U' ≤
            (Set.range fun i : Fin d.1 ↦ (M.1 ^ i.1) *ᵥ w).toFinset.card :=
          finrank_span_le_card (R := ZMod 2)
            (s := Set.range fun i : Fin d.1 ↦ (M.1 ^ i.1) *ᵥ w)
        rw [Set.toFinset_card] at h1
        have h2 : Fintype.card (Set.range fun i : Fin d.1 ↦ (M.1 ^ i.1) *ᵥ w) ≤ d.1 := by
          have := Fintype.card_range_le (fun i : Fin d.1 ↦ (M.1 ^ i.1) *ᵥ w)
          simpa using this
        have hd4 : d.1 < 4 := d.2
        omega
      have hfrW := Submodule.finrank_mono hW_le_U'
      rw [hW_eq_V₄, hdim_V₄] at hfrW
      omega
    have hM4_mem : (M.1 ^ 4) *ᵥ w ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin 4 ↦ (M.1 ^ i.1) *ᵥ w) := by
      rw [hspan_eq]
      exact hMk_mem 4
    rw [Submodule.mem_span_range_iff_exists_fun] at hM4_mem
    obtain ⟨a, ha⟩ := hM4_mem
    refine ⟨a 0, a 1, a 2, a 3, ?_⟩
    rw [← ha, Fin.sum_univ_four]
    simp [add_assoc]
  obtain ⟨a0, a1, a2, a3, hrec⟩ := hex_rec
  have hworth : ∀ u ∈ V₄, sympOmega w u = 0 := by
    have hall0 : ∀ k : Fin 15, sympOmega w ((M.1 ^ k.1) *ᵥ w) = 0 := by
      let fseq : ℕ → ZMod 2 := fun n ↦ sympOmega w ((M.1 ^ n) *ᵥ w)
      have hfseq_0 : fseq 0 = 0 := by simp [fseq, sympOmega_alt]
      have hfseq_rec : ∀ n : ℕ,
          fseq (n + 4) =
            a0 * fseq n + a1 * fseq (n + 1) + a2 * fseq (n + 2) + a3 * fseq (n + 3) := fun n ↦ by
        have hpow4 : (M.1 ^ (n + 4)) *ᵥ w = (M.1 ^ n) *ᵥ ((M.1 ^ 4) *ᵥ w) := by
          rw [pow_add, Matrix.mulVec_mulVec]
        simp only [fseq, hpow4, hrec, Matrix.mulVec_add, Matrix.mulVec_smul]
        have hlin : ∀ u v : SympV, sympOmega w (u + v) = sympOmega w u + sympOmega w v :=
          fun u v ↦ by simp [sympOmega, Matrix.mulVec_add, dotProduct_add]
        have hsmul : ∀ (c : ZMod 2) (u : SympV), sympOmega w (c • u) = c * sympOmega w u :=
          fun c u ↦ by simp [sympOmega, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        simp only [hlin, hsmul]
        have h1 : (M.1 ^ n) *ᵥ (M.1 *ᵥ w) = (M.1 ^ (n + 1)) *ᵥ w := by
          rw [Matrix.mulVec_mulVec, ← pow_succ]
        have h2 : (M.1 ^ n) *ᵥ ((M.1 ^ 2) *ᵥ w) = (M.1 ^ (n + 2)) *ᵥ w := by
          rw [Matrix.mulVec_mulVec, ← pow_add]
        have h3 : (M.1 ^ n) *ᵥ ((M.1 ^ 3) *ᵥ w) = (M.1 ^ (n + 3)) *ᵥ w := by
          rw [Matrix.mulVec_mulVec, ← pow_add]
        rw [h1, h2, h3]
      have hfseq_eq : ∀ n : ℕ, fseq n = recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) n := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          match n with
          | 0 => exact hfseq_0
          | 1 => rfl
          | 2 => rfl
          | 3 => rfl
          | m + 4 =>
            rw [hfseq_rec m, recSeq15_recurrence,
              ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega),
              ih (m + 3) (by omega)]
      have hfseq_mod : ∀ n : ℕ, fseq n = fseq (n % 15) := fun n ↦ by
        have hmod : M.1 ^ n = M.1 ^ (n % 15) := by
          conv_lhs => rw [← Nat.div_add_mod n 15]
          rw [pow_add, pow_mul, hM15, one_pow, one_mul]
        simp [fseq, hmod]
      have hper : ∀ k : Fin 15,
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) (k.1 + 15) =
            recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) k.1 := fun k ↦ by
        rw [← hfseq_eq, ← hfseq_eq, hfseq_mod (k.1 + 15), Nat.add_mod_right,
          Nat.mod_eq_of_lt k.2]
      have hsym : ∀ k : Fin 15,
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) ((15 - k.1) % 15) =
            recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) k.1 := fun k ↦ by
        rw [← hfseq_eq, ← hfseq_eq, ← hfseq_mod (15 - k.1)]
        have hisom := sympOmega_isom (M ^ k.1) w ((M.1 ^ (15 - k.1)) *ᵥ w)
        have hMk : (M ^ k.1).1 = M.1 ^ k.1 := by simp
        rw [hMk, Matrix.mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' (le_of_lt k.2), hM15,
          Matrix.one_mulVec, sympOmega_symm] at hisom
        exact hisom.symm
      have h3 : ∀ k : Fin 15,
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) k.1 +
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) ((k.1 + 5) % 15) +
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) ((k.1 + 10) % 15) = 0 := fun k ↦ by
        rw [← hfseq_eq, ← hfseq_eq, ← hfseq_eq,
          ← hfseq_mod (k.1 + 5), ← hfseq_mod (k.1 + 10)]
        have hlin : ∀ u v : SympV, sympOmega w (u + v) = sympOmega w u + sympOmega w v :=
          fun u v ↦ by simp [sympOmega, Matrix.mulVec_add, dotProduct_add]
        change sympOmega w ((M.1 ^ k.1) *ᵥ w) + sympOmega w ((M.1 ^ (k.1 + 5)) *ᵥ w) +
            sympOmega w ((M.1 ^ (k.1 + 10)) *ᵥ w) = 0
        rw [← hlin, ← hlin]
        have hvec : (M.1 ^ k.1) *ᵥ w + (M.1 ^ (k.1 + 5)) *ᵥ w + (M.1 ^ (k.1 + 10)) *ᵥ w =
            (M.1 ^ k.1) *ᵥ ((1 + S.1 + S.1 ^ 2) *ᵥ w) := by
          rw [pow_add, pow_add, hM5, hM10, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_add, ← Matrix.mulVec_add]
          refine congrArg ((M.1 ^ k.1) *ᵥ ·) ?_
          simp only [Matrix.add_mulVec, Matrix.one_mulVec]; abel
        rw [hvec, hS_sum_w, Matrix.mulVec_zero]; simp [sympOmega]
      have h5 : ∀ k : Fin 15,
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) k.1 +
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) ((k.1 + 3) % 15) +
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) ((k.1 + 6) % 15) +
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) ((k.1 + 9) % 15) +
          recSeq15 a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) ((k.1 + 12) % 15) = 0 := fun k ↦ by
        rw [← hfseq_eq, ← hfseq_eq, ← hfseq_eq, ← hfseq_eq, ← hfseq_eq,
          ← hfseq_mod (k.1 + 3), ← hfseq_mod (k.1 + 6), ← hfseq_mod (k.1 + 9),
          ← hfseq_mod (k.1 + 12)]
        have hlin : ∀ u v : SympV, sympOmega w (u + v) = sympOmega w u + sympOmega w v :=
          fun u v ↦ by simp [sympOmega, Matrix.mulVec_add, dotProduct_add]
        change sympOmega w ((M.1 ^ k.1) *ᵥ w) + sympOmega w ((M.1 ^ (k.1 + 3)) *ᵥ w) +
            sympOmega w ((M.1 ^ (k.1 + 6)) *ᵥ w) + sympOmega w ((M.1 ^ (k.1 + 9)) *ᵥ w) +
            sympOmega w ((M.1 ^ (k.1 + 12)) *ᵥ w) = 0
        rw [← hlin, ← hlin, ← hlin, ← hlin]
        have hvec : (M.1 ^ k.1) *ᵥ w + (M.1 ^ (k.1 + 3)) *ᵥ w + (M.1 ^ (k.1 + 6)) *ᵥ w +
            (M.1 ^ (k.1 + 9)) *ᵥ w + (M.1 ^ (k.1 + 12)) *ᵥ w =
            (M.1 ^ k.1) *ᵥ ((1 + T.1 + T.1 ^ 2 + T.1 ^ 3 + T.1 ^ 4) *ᵥ w) := by
          rw [pow_add, pow_add, pow_add, pow_add, hM3, hM6, hM9, hM12,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, ← Matrix.mulVec_add,
            ← Matrix.mulVec_add, ← Matrix.mulVec_add]
          refine congrArg ((M.1 ^ k.1) *ᵥ ·) ?_
          simp only [Matrix.add_mulVec, Matrix.one_mulVec]; abel
        rw [hvec, hV₄_sum w hw_mem, Matrix.mulVec_zero]; simp [sympOmega]
      intro k
      have hk0 := recSeq15_eq_zero a0 a1 a2 a3 (fseq 1) (fseq 2) (fseq 3) hper hsym h3 h5 k
      exact (hfseq_eq k.1).trans hk0
    intro u hu
    rw [← hW_eq_V₄] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩
      exact hall0 k
    · simp [sympOmega]
    · intro x y _ _ hx hy
      change w ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ (x + y)) = 0
      rw [Matrix.mulVec_add, dotProduct_add]
      exact (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
    · intro a x _ hx
      change w ⬝ᵥ (Matrix.J (Fin 3) (ZMod 2) *ᵥ (a • x)) = 0
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact (congrArg (a * ·) hx).trans (mul_zero a)
  exact hw_ne (hω_V₄_nondeg w hw_mem hworth)

/-- Under standard Lean axioms: in $\mathrm{Sp}_6(\mathbb{F}_2)$, every element of order $5$
commutes with at most two elements of order $3$. -/
theorem natCard_comm_orderThree_le_two_sp6_2 (T : Matrix.symplecticGroup (Fin 3) (ZMod 2))
    (hT : orderOf T = 5) :
    Nat.card {S : Matrix.symplecticGroup (Fin 3) (ZMod 2) //
      S * T = T * S ∧ orderOf S = 3} ≤ 2 := by
  classical
  have hT5 : T.1 ^ 5 = 1 := by
    have h := pow_orderOf_eq_one T
    rw [hT] at h
    simpa using congrArg Subtype.val h
  have hT_ne : T.1 ≠ 1 := by
    intro h1
    have : T = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hT
    omega
  let f : SympV →ₗ[ZMod 2] SympV := Matrix.toLin' (T.1 - 1)
  let V₁ : Submodule (ZMod 2) SympV := LinearMap.ker f
  let V₄ : Submodule (ZMod 2) SympV := LinearMap.range f
  have hV₁_mem : ∀ v : SympV, v ∈ V₁ ↔ T.1 *ᵥ v = v := fun v ↦ by
    dsimp only [V₁, f]
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
  have hT_pow_sum : (1 + T.1 + T.1 ^ 2 + T.1 ^ 3 + T.1 ^ 4) * (T.1 - 1) = 0 := by
    calc
      (1 + T.1 + T.1 ^ 2 + T.1 ^ 3 + T.1 ^ 4) * (T.1 - 1) = T.1 ^ 5 - 1 := by noncomm_ring
      _ = 0 := by rw [hT5, sub_self]
  have hV₄_sum : ∀ v ∈ V₄, (1 + T.1 + T.1 ^ 2 + T.1 ^ 3 + T.1 ^ 4) *ᵥ v = 0 := by
    rintro _ ⟨y, rfl⟩
    change (1 + T.1 + T.1 ^ 2 + T.1 ^ 3 + T.1 ^ 4) *ᵥ ((T.1 - 1) *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, hT_pow_sum, Matrix.zero_mulVec]
  have hdisj : V₁ ⊓ V₄ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv1, hv4⟩
    have hTv : T.1 *ᵥ v = v := (hV₁_mem v).mp hv1
    have hTpow : ∀ k : ℕ, (T.1 ^ k) *ᵥ v = v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hTv]
    have hsum := hV₄_sum v hv4
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, hTv, hTpow 2, hTpow 3, hTpow 4] at hsum
    have h5v : v + v + v + v + v = v := by
      ext i
      have : ∀ z : ZMod 2, z + z + z + z + z = z := by decide
      exact this (v i)
    rw [h5v] at hsum
    exact hsum
  have hsup : V₁ ⊔ V₄ = ⊤ := by
    have hfr := LinearMap.finrank_range_add_finrank_ker f
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₄
    rw [hdisj, finrank_bot, add_zero] at hsup_inf
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank (ZMod 2) ↥(V₁ ⊔ V₄) = Module.finrank (ZMod 2) SympV
    have h1 : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) (LinearMap.ker f) := rfl
    have h4 : Module.finrank (ZMod 2) V₄ = Module.finrank (ZMod 2) (LinearMap.range f) := rfl
    omega
  have horth : ∀ u ∈ V₁, ∀ v ∈ V₄, sympOmega u v = 0 := by
    intro u hu v hv
    obtain ⟨y, rfl⟩ := hv
    have hTu : T.1 *ᵥ u = u := (hV₁_mem u).mp hu
    change sympOmega u ((T.1 - 1) *ᵥ y) = 0
    have hsub : sympOmega u ((T.1 - 1) *ᵥ y) = sympOmega u (T.1 *ᵥ y) - sympOmega u y := by
      simp only [sympOmega, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, dotProduct_sub]
    rw [hsub]
    have hisom := sympOmega_isom T u y
    rw [hTu] at hisom
    rw [hisom, sub_self]
  have hω_V₄_nondeg : ∀ u ∈ V₄, (∀ v ∈ V₄, sympOmega u v = 0) → u = 0 := by
    intro u hu horth4
    apply sympOmega_nondeg u
    intro x
    have hx_mem : x ∈ V₁ ⊔ V₄ := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at hx_mem
    obtain ⟨x₁, hx₁, x₄, hx₄, rfl⟩ := hx_mem
    have hadd : sympOmega u (x₁ + x₄) = sympOmega u x₁ + sympOmega u x₄ := by
      simp [sympOmega, Matrix.mulVec_add, dotProduct_add]
    rw [hadd, sympOmega_symm u x₁, horth x₁ hx₁ u hu, horth4 x₄ hx₄, add_zero]
  have hdim_V₁ : Module.finrank (ZMod 2) V₁ = 2 := by
    have hle5 : Module.finrank (ZMod 2) V₁ ≤ 5 := by
      have hne_top : V₁ ≠ ⊤ := by
        intro htop
        apply hT_ne
        ext i j
        have hmem : Pi.single j (1 : ZMod 2) ∈ V₁ := by rw [htop]; trivial
        have hfix := (hV₁_mem _).mp hmem
        have := congrFun hfix i
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using this
      have hle6 : Module.finrank (ZMod 2) V₁ ≤ 6 := by
        have h := Submodule.finrank_le V₁
        have hdimV : Module.finrank (ZMod 2) SympV = 6 := by simp [SympV]
        omega
      by_contra hgt
      have h6 : Module.finrank (ZMod 2) V₁ = 6 := by omega
      have hdimV : Module.finrank (ZMod 2) SympV = 6 := by simp [SympV]
      exact hne_top (Submodule.eq_top_of_finrank_eq (h6.trans hdimV.symm))
    let Out := {v : SympV // v ∉ V₁}
    have hT_out : ∀ v : Out, T.1 *ᵥ v.1 ∉ V₁ := fun v hv ↦ by
      apply v.2
      rw [hV₁_mem] at hv ⊢
      have h5 : (T.1 ^ 4 * T.1) *ᵥ v.1 = v.1 := by
        rw [← pow_succ, hT5, Matrix.one_mulVec]
      calc
        T.1 *ᵥ v.1 = (T.1 ^ 4 * T.1) *ᵥ (T.1 *ᵥ v.1) := by
          rw [← pow_succ, hT5, Matrix.one_mulVec]
        _ = T.1 ^ 4 *ᵥ (T.1 *ᵥ (T.1 *ᵥ v.1)) := by rw [← Matrix.mulVec_mulVec]
        _ = T.1 ^ 4 *ᵥ (T.1 *ᵥ v.1) := by rw [hv]
        _ = (T.1 ^ 4 * T.1) *ᵥ v.1 := by rw [Matrix.mulVec_mulVec]
        _ = v.1 := h5
    let g : Out → Out := fun v ↦ ⟨T.1 *ᵥ v.1, hT_out v⟩
    have hg_iter : ∀ (k : ℕ) (v : Out), (g^[k] v).1 = (T.1 ^ k) *ᵥ v.1 := by
      intro k
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
        exact congrArg (T.1 *ᵥ ·) (ih v)
    have h5dvd : 5 ∣ Fintype.card Out := by
      refine five_dvd_card_of_order_five_action g ?_ ?_
      · intro v
        apply Subtype.ext
        rw [hg_iter 5 v, hT5, Matrix.one_mulVec]
      · intro v hv
        exact v.2 ((hV₁_mem v.1).mpr (congrArg Subtype.val hv))
    have hcard_V₁ : Fintype.card V₁ = 2 ^ Module.finrank (ZMod 2) V₁ := by
      have h := Fintype.card_congr (Module.finBasis (ZMod 2) V₁).equivFun.toEquiv
      simpa [Fintype.card_fun, ZMod.card] using h
    have hcard_Out : Fintype.card Out = 64 - 2 ^ Module.finrank (ZMod 2) V₁ := by
      have hsum : Fintype.card V₁ + Fintype.card Out = Fintype.card SympV := by
        rw [Fintype.card_subtype_compl]
        have hle : Fintype.card V₁ ≤ Fintype.card SympV := Fintype.card_subtype_le _
        omega
      have hcardV : Fintype.card SympV = 64 := by simp [SympV]
      rw [hcard_V₁, hcardV] at hsum
      omega
    rw [hcard_Out] at h5dvd
    set d := Module.finrank (ZMod 2) V₁
    interval_cases d
    all_goals first | rfl | norm_num at h5dvd
  have hdim_V₄ : Module.finrank (ZMod 2) V₄ = 4 := by
    have hfr := LinearMap.finrank_range_add_finrank_ker f
    have hdimV : Module.finrank (ZMod 2) SympV = 6 := by simp [SympV]
    have h1 : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) (LinearMap.ker f) := rfl
    have h4 : Module.finrank (ZMod 2) V₄ = Module.finrank (ZMod 2) (LinearMap.range f) := rfl
    omega
  have hS_V₄ : ∀ (S : Matrix.symplecticGroup (Fin 3) (ZMod 2)),
      S * T = T * S → orderOf S = 3 → ∀ v ∈ V₄, S.1 *ᵥ v = v := fun S hST hS3 ↦
    sp6_2_orderThree_fix_range T S hT5 hST hS3 hdisj hdim_V₄ hV₄_sum hω_V₄_nondeg
  let B₁ : Module.Basis (Fin 2) (ZMod 2) V₁ :=
    (Module.finBasis (ZMod 2) V₁).reindex (finCongr hdim_V₁)
  let restrictV₁ :
      {S : Matrix.symplecticGroup (Fin 3) (ZMod 2) // S * T = T * S ∧ orderOf S = 3} →
      (V₁ →ₗ[ZMod 2] V₁) := fun S ↦
    (Matrix.toLin' S.1.1).restrict fun v hv ↦ by
      rw [hV₁_mem] at hv ⊢
      have hSTm : S.1.1 * T.1 = T.1 * S.1.1 := congrArg Subtype.val S.2.1
      change T.1 *ᵥ (S.1.1 *ᵥ v) = S.1.1 *ᵥ v
      rw [Matrix.mulVec_mulVec, ← hSTm, ← Matrix.mulVec_mulVec, hv]
  let φ : {S : Matrix.symplecticGroup (Fin 3) (ZMod 2) // S * T = T * S ∧ orderOf S = 3} →
      {M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M ^ 3 = 1 ∧ M ≠ 1} := fun S ↦
    ⟨LinearMap.toMatrixAlgEquiv B₁ (restrictV₁ S), by
      have hS3m : S.1.1 ^ 3 = 1 := by
        have h := pow_orderOf_eq_one S.1
        rw [S.2.2] at h
        simpa using congrArg Subtype.val h
      have hS_ne : S.1.1 ≠ 1 := by
        intro h1
        have hS1 : S.1 = 1 := Subtype.ext h1
        have hord := S.2.2
        rw [hS1, orderOf_one] at hord
        omega
      constructor
      · have hcube : (restrictV₁ S) ^ 3 = 1 := by
          refine LinearMap.ext fun v ↦ Subtype.ext ?_
          change S.1.1 *ᵥ (S.1.1 *ᵥ (S.1.1 *ᵥ v.1)) = v.1
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, hS3m,
            Matrix.one_mulVec]
        rw [← map_pow (LinearMap.toMatrixAlgEquiv B₁), hcube, map_one]
      · intro hM1
        have hres1 : restrictV₁ S = 1 :=
          (LinearMap.toMatrixAlgEquiv B₁).injective (by simpa using hM1)
        apply hS_ne
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun x ↦ ?_
        have hx_mem : x ∈ V₁ ⊔ V₄ := by rw [hsup]; trivial
        rw [Submodule.mem_sup] at hx_mem
        obtain ⟨x₁, hx₁, x₄, hx₄, rfl⟩ := hx_mem
        have h1 : S.1.1 *ᵥ x₁ = x₁ :=
          congrArg Subtype.val (LinearMap.congr_fun hres1 ⟨x₁, hx₁⟩)
        have h4 : S.1.1 *ᵥ x₄ = x₄ := hS_V₄ S.1 S.2.1 S.2.2 x₄ hx₄
        simp [Matrix.toLin'_apply, Matrix.mulVec_add, h1, h4]⟩
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ heq
    have hres : restrictV₁ S₁ = restrictV₁ S₂ :=
      (LinearMap.toMatrixAlgEquiv B₁).injective (congrArg Subtype.val heq)
    apply Subtype.ext; apply Subtype.ext
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x ↦ ?_
    have hx_mem : x ∈ V₁ ⊔ V₄ := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at hx_mem
    obtain ⟨x₁, hx₁, x₄, hx₄, rfl⟩ := hx_mem
    have h1 : S₁.1.1 *ᵥ x₁ = S₂.1.1 *ᵥ x₁ :=
      congrArg Subtype.val (LinearMap.congr_fun hres ⟨x₁, hx₁⟩)
    have h4 : S₁.1.1 *ᵥ x₄ = S₂.1.1 *ᵥ x₄ :=
      (hS_V₄ S₁.1 S₁.2.1 S₁.2.2 x₄ hx₄).trans
        (hS_V₄ S₂.1 S₂.2.1 S₂.2.2 x₄ hx₄).symm
    simp [Matrix.toLin'_apply, Matrix.mulVec_add, h1, h4]
  have hle := Fintype.card_le_of_injective φ hφ_inj
  rw [card_orderThree_gl2_zmod2] at hle
  simpa [Nat.card_eq_fintype_card] using hle

/-- Under standard Lean axioms: in any finite group $K$ satisfying
`PaperLib.SporadicMaximal.IsCentralExtTwoSp6_2`, every element of order $5$ commutes with at most
two elements of order $3$. -/
theorem natCard_comm_orderThree_le_two_of_isCentralExtTwoSp6_2 {K : Type*} [Group K] [Finite K]
    (hK : IsCentralExtTwoSp6_2 K) (x : K) (hx : orderOf x = 5) :
    Nat.card {y : K // y * x = x * y ∧ orderOf y = 3} ≤ 2 := by
  obtain ⟨Z, hZnorm, hZcenter, hZcard, ⟨e⟩⟩ := hK
  have : Fintype Z := Fintype.ofFinite _
  let π : K →* Matrix.symplecticGroup (Fin 3) (ZMod 2) :=
    e.toMonoidHom.comp (QuotientGroup.mk' Z)
  have hπ_ker : π.ker = Z := by
    ext g
    simp [π]
  have hord_x : orderOf (π x) = 5 := by
    have hdvd : orderOf (π x) ∣ 5 := orderOf_dvd_of_pow_eq_one (by
      rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one])
    have hne1 : orderOf (π x) ≠ 1 := by
      intro h1
      have hxZ : x ∈ Z := by
        rw [← hπ_ker, MonoidHom.mem_ker]
        exact orderOf_eq_one_iff.mp h1
      have hpow2 : x ^ 2 = 1 := by
        have h := pow_card_eq_one (x := (⟨x, hxZ⟩ : Z))
        rw [← Nat.card_eq_fintype_card, hZcard] at h
        simpa using congrArg Subtype.val h
      have h52 : 5 ∣ 2 := hx ▸ orderOf_dvd_of_pow_eq_one hpow2
      omega
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
    · exact absurd h1 hne1
    · exact h5
  let φ : {y : K // y * x = x * y ∧ orderOf y = 3} →
      {S : Matrix.symplecticGroup (Fin 3) (ZMod 2) // S * π x = π x * S ∧ orderOf S = 3} :=
    fun y ↦ ⟨π y.1, by
      constructor
      · rw [← map_mul, ← map_mul, y.2.1]
      · have hdvd : orderOf (π y.1) ∣ 3 := orderOf_dvd_of_pow_eq_one (by
          have hy3 : y.1 ^ 3 = 1 := by
            have h := pow_orderOf_eq_one y.1
            rwa [y.2.2] at h
          rw [← map_pow, hy3, map_one])
        have hne1 : orderOf (π y.1) ≠ 1 := by
          intro h1
          have hyZ : y.1 ∈ Z := by
            rw [← hπ_ker, MonoidHom.mem_ker]
            exact orderOf_eq_one_iff.mp h1
          have hpow2 : y.1 ^ 2 = 1 := by
            have h := pow_card_eq_one (x := (⟨y.1, hyZ⟩ : Z))
            rw [← Nat.card_eq_fintype_card, hZcard] at h
            simpa using congrArg Subtype.val h
          have h32 : 3 ∣ 2 := by
            have h := orderOf_dvd_of_pow_eq_one hpow2
            rwa [y.2.2] at h
          omega
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
        · exact absurd h1 hne1
        · exact h3⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨y₁, _, hy₁3⟩ ⟨y₂, _, hy₂3⟩ heq
    have hπeq : π y₁ = π y₂ := congrArg Subtype.val heq
    have hz : y₁ * y₂⁻¹ ∈ Z := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, hπeq, mul_inv_cancel]
    let z : K := y₁ * y₂⁻¹
    have hz_comm : z * y₂ = y₂ * z := (Subgroup.mem_center_iff.mp (hZcenter hz) y₂).symm
    have hy₁_eq : y₁ = z * y₂ := by simp [z]
    have hz2 : z ^ 2 = 1 := by
      have h := pow_card_eq_one (x := (⟨z, hz⟩ : Z))
      rw [← Nat.card_eq_fintype_card, hZcard] at h
      simpa using congrArg Subtype.val h
    have hz3 : z ^ 3 = 1 := by
      have h1 : y₁ ^ 3 = 1 := hy₁3 ▸ pow_orderOf_eq_one y₁
      have h2 : y₂ ^ 3 = 1 := hy₂3 ▸ pow_orderOf_eq_one y₂
      have hmul : (z * y₂) ^ 3 = z ^ 3 * y₂ ^ 3 := (Commute.mul_pow hz_comm 3)
      rw [← hy₁_eq, h1, h2, mul_one] at hmul
      exact hmul.symm
    have hz1 : z = 1 := by
      calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
        _ = 1 := by rw [hz3, hz2, inv_one, mul_one]
    exact Subtype.ext (show y₁ = y₂ by rw [hy₁_eq, hz1, one_mul])
  exact (Nat.card_le_card_of_injective φ hφ_inj).trans
    (natCard_comm_orderThree_le_two_sp6_2 (π x) hord_x)

end Sp6_2
end PaperLib.SporadicMaximal
