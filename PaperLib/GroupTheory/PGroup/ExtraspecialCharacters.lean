module

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RepresentationTheory.Character
public import TauCeti.CategoryTheory.Simple.Classes

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.RepresentationTheory.CharacterTable.Center
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import PaperLib.RepresentationTheory.FDRep.Semisimple
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.ExponentPrime
import TauCeti.GroupTheory.PGroup
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Complex Irreducible Representations of Extended Extraspecial $p$-Groups

This module develops extended extraspecial $p$-groups (including $C_p$ at $n = 0$), generalized
finite Heisenberg groups over $\mathbb{Z}/p\mathbb{Z}$, and the complete classification of complex
irreducible representations of all extended extraspecial $p$-groups:

1. **Extended extraspecial $p$-groups (`Group.IsCentralElemAbelianPGroup`)**: finite groups $G$
   with $|Z(G)| = p$ and $G / Z(G) \simeq_* (\mathbb{Z}/p\mathbb{Z})^N$. When $p$ is prime, $G$ is
   either cyclic of order $p$ ($N = 0$) or finite extraspecial ($N = 2n \ge 2$), so $|G| = p^{2n+1}$
   and $G / Z(G) \simeq_* (\mathbb{Z}/p\mathbb{Z})^{2n}$ for some $n \ge 0$.
2. **Generalized Heisenberg groups (`Group.GeneralizedHeisenberg`)**: triples in
   $V \times V^* \times (\mathbb{Z}/p\mathbb{Z})$ with
   $(a, b, c) \cdot (a', b', c') = (a + a', b + b', c + c' + b'(a))$, forming an extended
   extraspecial $p$-group of order $p^{1 + 2 \dim V}$ ($C_p$ when `Subsingleton V`, extraspecial
   when `Nontrivial V`).
3. **Classification of complex irreducible representations**: for `IsCentralElemAbelianPGroup p G`
   ($p$ prime, $|G| = p^{2n+1}$), $p^{2n}$ simple classes have $Z(G) \le \ker \rho_S$ (all of
   dimension $1$, matching `(G ⧸ Subgroup.center G) →* ℂˣ`, and $\iff \dim S = 1$ for $n \ge 1$),
   while the remaining $p - 1$ simple classes have nontrivial central character
   $\lambda : Z(G) \to \mathbb{C}^\times$, vanish off $Z(G)$, and have dimension $p^n$. For
   $p = 2$, the $4^n$ degree-$1$ classes are complemented by a unique faithful self-dual simple
   class $S_0$ of dimension $2^n$ with $\chi_{S_0}(z) = -2^n$ at the non-identity central element
   $z$.
4. **Concrete witnesses**: `Multiplicative (ZMod 2)` ($n = 0$), `DihedralGroup 4` and
   `QuaternionGroup 2` ($n = 1, p = 2$), `TauCeti.HeisenbergGroup (ZMod 3)` ($n = 1, p = 3$), and
   `Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)` ($n = 2, p = 2$).

## Main declarations

* `Group.IsCentralElemAbelianPGroup`, `Group.isCentralElemAbelianPGroup_def`,
  `Group.isCentralElemAbelianPGroup_iff_exists`, `Group.IsCentralElemAbelianPGroup.of_mulEquiv`,
  `Group.isCentralElemAbelianPGroup_congr`, `Group.isCentralElemAbelianPGroup_iff`,
  `Group.IsCentralElemAbelianPGroup.exists_natCard_eq`.
* `Group.GeneralizedHeisenberg`, `Group.GeneralizedHeisenberg.equivProd`,
  `Group.GeneralizedHeisenberg.instGroup`, `Group.GeneralizedHeisenberg.instFinite`,
  `Group.GeneralizedHeisenberg.natCard`, `Group.GeneralizedHeisenberg.mem_center_iff`,
  `Group.GeneralizedHeisenberg.isCentralElemAbelianPGroup`,
  `Group.GeneralizedHeisenberg.isExtraspecialPGroup`,
  `Group.GeneralizedHeisenberg.mulEquivZModOfSubsingleton`.
* `FDRep.centralScalarChar`, `FDRep.apply_coe_eq_centralScalarChar_smul`,
  `FDRep.centralScalarChar_eq_one_iff`,
  `Group.IsCentralElemAbelianPGroup.finrank_eq_one_of_center_le_ker`,
  `Group.IsCentralElemAbelianPGroup.center_le_ker_iff_finrank_eq_one`,
  `Group.IsCentralElemAbelianPGroup.linearCharEquivCenterLeKer`,
  `Group.IsCentralElemAbelianPGroup.natCard_center_le_ker`,
  `Group.IsCentralElemAbelianPGroup.existsUnique_centralChar_ne_one`,
  `Group.IsCentralElemAbelianPGroup.character_eq_zero_of_notMem_center`,
  `Group.IsCentralElemAbelianPGroup.finrank_eq_prime_pow`,
  `Group.IsCentralElemAbelianPGroup.eq_of_centralScalarChar_eq`,
  `Group.IsCentralElemAbelianPGroup.nontrivialCentralCharEquiv`,
  `Group.IsCentralElemAbelianPGroup.natCard_not_center_le_ker`,
  `Group.IsCentralElemAbelianPGroup.natCard_center_le_ker_two`,
  `Group.IsCentralElemAbelianPGroup.existsUnique_not_center_le_ker_two`,
  `Group.IsCentralElemAbelianPGroup.ker_eq_bot_of_not_center_le_ker_two`,
  `Group.IsCentralElemAbelianPGroup.character_eq_star_of_not_center_le_ker_two`,
  `Group.IsCentralElemAbelianPGroup.nonempty_iso_dual_of_not_center_le_ker_two`,
  `Group.IsCentralElemAbelianPGroup.character_eq_neg_two_pow_of_mem_center_ne_one`.
* `isCentralElemAbelianPGroup_two_multiplicative_zmod_two`,
  `isCentralElemAbelianPGroup_two_dihedralGroup_four`,
  `isCentralElemAbelianPGroup_two_quaternionGroup_two`,
  `isCentralElemAbelianPGroup_three_heisenbergGroup_zmod_three`,
  `isCentralElemAbelianPGroup_two_generalizedHeisenberg_fin_two`: concrete witnesses.
-/

public section

open scoped commutatorElement BigOperators

/-! ### 1. Extended Extraspecial $p$-Groups -/

namespace Group

section ExtendedDefs

/-- A group $G$ is an *extended extraspecial $p$-group* (`IsCentralElemAbelianPGroup p G`) if $G$ is
finite, $|Z(G)| = p$, and $G / Z(G) \simeq_* (\mathbb{Z} / p\mathbb{Z})^N$ for some
$N \in \mathbb{N}$. -/
def IsCentralElemAbelianPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ Nat.card (Subgroup.center G) = p ∧
    ∃ N : ℕ, Nonempty ((G ⧸ Subgroup.center G) ≃* (Fin N → Multiplicative (ZMod p)))

/-- Definitional unfolding of `Group.IsCentralElemAbelianPGroup`. -/
theorem isCentralElemAbelianPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsCentralElemAbelianPGroup p G = (Finite G ∧ Nat.card (Subgroup.center G) = p ∧
      ∃ N : ℕ, Nonempty ((G ⧸ Subgroup.center G) ≃* (Fin N → Multiplicative (ZMod p)))) :=
  (rfl)

/-- Unfolding equivalence for `Group.IsCentralElemAbelianPGroup`. -/
@[simp, grind =]
theorem isCentralElemAbelianPGroup_iff_exists {p : ℕ} {G : Type*} [Group G] :
    IsCentralElemAbelianPGroup p G ↔
      Finite G ∧ Nat.card (Subgroup.center G) = p ∧
        ∃ N : ℕ, Nonempty ((G ⧸ Subgroup.center G) ≃* (Fin N → Multiplicative (ZMod p))) :=
  Iff.rfl

end ExtendedDefs

section ExtendedBasic

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

private lemma map_center_mulEquiv (e : G ≃* H) :
    (Subgroup.center G).map (e : G →* H) = Subgroup.center H := by
  ext y
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, Subgroup.mem_center_iff.mpr fun a ↦
    e.injective (by simpa using Subgroup.mem_center_iff.mp hy (e a)), e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
  calc b * e x = e (e.symm b * x) := by simp
    _ = e (x * e.symm b) := by rw [Subgroup.mem_center_iff.mp hx]
    _ = e x * b := by simp

private def mulPiEquiv (p N : ℕ) :
    Multiplicative (Fin N → ZMod p) ≃* (Fin N → Multiplicative (ZMod p)) where
  toFun x i := Multiplicative.ofAdd (x.toAdd i)
  invFun y := Multiplicative.ofAdd (fun i ↦ (y i).toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma subsingleton_quotient_of_center_eq_top (htop : Subgroup.center G = ⊤) :
    Subsingleton (G ⧸ Subgroup.center G) :=
  ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦
    QuotientGroup.eq.mpr (htop.symm ▸ Subgroup.mem_top _)⟩

private def mulEquivFinZeroOfSubsingleton {Q : Type*} [Group Q] [Subsingleton Q] (p M : ℕ)
    (hM : M = 0) : Q ≃* (Fin M → Multiplicative (ZMod p)) where
  toFun _ _ := 1
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := funext fun i ↦ Fin.elim0 (hM ▸ i)
  map_mul' _ _ := funext fun i ↦ Fin.elim0 (hM ▸ i)

namespace IsCentralElemAbelianPGroup

/-- Finiteness extracted from `Group.IsCentralElemAbelianPGroup`. -/
theorem finite (hG : IsCentralElemAbelianPGroup p G) : Finite G := hG.1

/-- Center cardinality extracted from `Group.IsCentralElemAbelianPGroup`. -/
theorem natCard_center (hG : IsCentralElemAbelianPGroup p G) :
    Nat.card (Subgroup.center G) = p :=
  hG.2.1

/-- In any extended extraspecial $p$-group, the central quotient $G / Z(G)$ is commutative. -/
theorem isMulCommutative_quotient_center (hG : IsCentralElemAbelianPGroup p G) :
    IsMulCommutative (G ⧸ Subgroup.center G) := by
  obtain ⟨_, _, N, ⟨e⟩⟩ := isCentralElemAbelianPGroup_iff_exists.mp hG
  exact ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- In any extended extraspecial $p$-group, $[G, G] \le Z(G)$. -/
theorem commutator_le_center (hG : IsCentralElemAbelianPGroup p G) :
    commutator G ≤ Subgroup.center G :=
  have := hG.isMulCommutative_quotient_center
  (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center G)).mp
    inferInstance

/-- Every element of $G / Z(G)$ in an extended extraspecial $p$-group has $p$-th power $1$. -/
theorem quotient_center_pow_eq_one (hG : IsCentralElemAbelianPGroup p G)
    (q : G ⧸ Subgroup.center G) : q ^ p = 1 := by
  obtain ⟨_, _, N, ⟨e⟩⟩ := isCentralElemAbelianPGroup_iff_exists.mp hG
  apply e.injective
  rw [map_pow, map_one]
  ext i
  rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (e q i), ← ofAdd_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod p) p, ZMod.natCast_self, zero_smul, ofAdd_zero]

/-- `Group.IsCentralElemAbelianPGroup` transfers along multiplicative equivalences. -/
theorem of_mulEquiv (hG : IsCentralElemAbelianPGroup p G) (e : G ≃* H) :
    IsCentralElemAbelianPGroup p H := by
  obtain ⟨_, hZ, N, ⟨eQ⟩⟩ := isCentralElemAbelianPGroup_iff_exists.mp hG
  have hmap : (Subgroup.center G).map (e : G →* H) = Subgroup.center H := map_center_mulEquiv e
  refine isCentralElemAbelianPGroup_iff_exists.mpr ⟨Finite.of_equiv _ e.toEquiv, ?_, N, ⟨?_⟩⟩
  · rw [← hmap, ← Nat.card_congr (Subgroup.equivMapOfInjective _ _ e.injective).toEquiv, hZ]
  · exact (QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e hmap).symm.trans eQ

/-- Every extended extraspecial $p$-group is a $p$-group. -/
theorem isPGroup (hG : IsCentralElemAbelianPGroup p G) : IsPGroup p G := by
  obtain ⟨_, hZ, N, ⟨e⟩⟩ := isCentralElemAbelianPGroup_iff_exists.mp hG
  have hQcard : Nat.card (G ⧸ Subgroup.center G) = p ^ N := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hGcard : Nat.card G = p ^ (N + 1) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G), hQcard, hZ, pow_succ]
  exact IsPGroup.of_card hGcard

end IsCentralElemAbelianPGroup

/-- Multiplicative equivalences preserve `Group.IsCentralElemAbelianPGroup`. -/
theorem isCentralElemAbelianPGroup_congr (e : G ≃* H) :
    IsCentralElemAbelianPGroup p G ↔ IsCentralElemAbelianPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end ExtendedBasic

section ExtendedClassification

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private lemma zmodMulEquivOfPrimeCard {A : Type*} [Group A] (hcard : Nat.card A = p) :
    Nonempty (A ≃* Multiplicative (ZMod p)) := by
  have : IsCyclic A := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  exact ⟨(zmodMulEquivOfGenerator hg hcard).symm⟩

private lemma commutator_eq_center_of_pos_quotient (hG : IsCentralElemAbelianPGroup p G) {N : ℕ}
    (hN : 0 < N) (e : (G ⧸ Subgroup.center G) ≃* (Fin N → Multiplicative (ZMod p))) :
    commutator G = Subgroup.center G := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hZ := hG.natCard_center
  have hcomm_ne : commutator G ≠ ⊥ := fun hbot ↦ by
    have hcomm : IsMulCommutative G := (commutator_eq_bot_iff G).mp hbot
    have hsub : Subsingleton (G ⧸ Subgroup.center G) :=
      subsingleton_quotient_of_center_eq_top Subgroup.center_eq_top
    have hQ1 : Nat.card (G ⧸ Subgroup.center G) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
    have hQpow : Nat.card (G ⧸ Subgroup.center G) = p ^ N := by
      rw [Nat.card_congr e.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hlt : 1 < p ^ N := one_lt_pow₀ hp.one_lt hN.ne'
    omega
  have hcomm_le := hG.commutator_le_center
  have hcomm_card : Nat.card ↥(commutator G) = p :=
    (hp.eq_one_or_self_of_dvd _ (hZ ▸ Subgroup.card_dvd_of_le hcomm_le)).resolve_left
      fun h1 ↦ hcomm_ne (Subgroup.eq_bot_of_card_eq _ h1)
  exact Subgroup.eq_of_le_of_card_ge hcomm_le (hZ.trans hcomm_card.symm).le

/-- **Exact characterization of `Group.IsCentralElemAbelianPGroup` ($p$ prime)**: a group $G$ is
an extended extraspecial $p$-group iff either $G \simeq_* C_p$ or $G$ is finite extraspecial. -/
theorem isCentralElemAbelianPGroup_iff :
    IsCentralElemAbelianPGroup p G ↔
      Nonempty (G ≃* Multiplicative (ZMod p)) ∨ (Finite G ∧ IsExtraspecialPGroup p G) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hG
    obtain ⟨hfin, hZ, N, ⟨e⟩⟩ := isCentralElemAbelianPGroup_iff_exists.mp hG
    have hP : IsPGroup p G := hG.isPGroup
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · left
      have hsub : Subsingleton (G ⧸ Subgroup.center G) := Equiv.subsingleton e.toEquiv
      have hQ1 : Nat.card (G ⧸ Subgroup.center G) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
      have htop : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
        rw [hQ1, one_mul] at hm
        exact hm.symm
      obtain ⟨eC⟩ := zmodMulEquivOfPrimeCard (p := p) hZ
      exact ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)).trans eC⟩
    · right
      have hcomm_eq_Z := commutator_eq_center_of_pos_quotient hG hN e
      have hfrat_le : frattini G ≤ Subgroup.center G :=
        hP.frattini_le_iff.mpr ⟨hG.isMulCommutative_quotient_center, hG.quotient_center_pow_eq_one⟩
      exact ⟨hfin, isExtraspecialPGroup_iff.mpr ⟨hP, le_antisymm (hfrat_le.trans_eq
        hcomm_eq_Z.symm) hP.commutator_le_frattini, hcomm_eq_Z, hZ⟩⟩
  · rintro (he | ⟨hfin, hE⟩)
    · obtain ⟨e⟩ := he
      have hfin : Finite G := Finite.of_equiv _ e.symm.toEquiv
      have hcomm : IsMulCommutative G :=
        ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
      have htop : Subgroup.center G = ⊤ := Subgroup.center_eq_top
      have hZ : Nat.card (Subgroup.center G) = p := by
        rw [htop, Subgroup.card_top, Nat.card_congr e.toEquiv,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have : Subsingleton (G ⧸ Subgroup.center G) := subsingleton_quotient_of_center_eq_top htop
      exact isCentralElemAbelianPGroup_iff_exists.mpr
        ⟨hfin, hZ, 0, ⟨mulEquivFinZeroOfSubsingleton p 0 rfl⟩⟩
    · obtain ⟨m, -, -, hQcard, -⟩ := hE.exists_rank_and_natCard
      have := hE.isMulCommutative_quotient_center
      have hexp : Monoid.exponent (G ⧸ Subgroup.center G) ∣ p :=
        Monoid.exponent_dvd_of_forall_pow_eq_one hE.quotient_center_pow_prime_eq_one
      obtain ⟨eQ⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp hexp hQcard
      exact isCentralElemAbelianPGroup_iff_exists.mpr
        ⟨hfin, (isExtraspecialPGroup_iff.mp hE).2.2.2, 2 * m, ⟨eQ.trans (mulPiEquiv p (2 * m))⟩⟩

namespace IsCentralElemAbelianPGroup

/-- Whenever `IsCentralElemAbelianPGroup p G` ($p$ prime), there exists $n \in \mathbb{N}$ such
that $|G| = p^{2n+1}$ and $G / Z(G) \simeq_* (\mathbb{Z}/p\mathbb{Z})^{2n}$. -/
theorem exists_natCard_eq (hG : IsCentralElemAbelianPGroup p G) :
    ∃ n : ℕ, Nat.card G = p ^ (2 * n + 1) ∧
      Nonempty ((G ⧸ Subgroup.center G) ≃* (Fin (2 * n) → Multiplicative (ZMod p))) := by
  have hp : p.Prime := Fact.out
  rcases isCentralElemAbelianPGroup_iff.mp hG with he | ⟨hfin, hE⟩
  · obtain ⟨e⟩ := he
    have hcomm : IsMulCommutative G :=
      ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have : Subsingleton (G ⧸ Subgroup.center G) :=
      subsingleton_quotient_of_center_eq_top Subgroup.center_eq_top
    exact ⟨0, by rw [mul_zero, zero_add, pow_one, Nat.card_congr e.toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod],
      ⟨mulEquivFinZeroOfSubsingleton p (2 * 0) rfl⟩⟩
  · obtain ⟨m, -, -, hQcard, hGcard⟩ := hE.exists_rank_and_natCard
    have := hE.isMulCommutative_quotient_center
    have hexp : Monoid.exponent (G ⧸ Subgroup.center G) ∣ p :=
      Monoid.exponent_dvd_of_forall_pow_eq_one hE.quotient_center_pow_prime_eq_one
    obtain ⟨eQ⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp hexp hQcard
    exact ⟨m, hGcard, ⟨eQ.trans (mulPiEquiv p (2 * m))⟩⟩

/-- If `IsCentralElemAbelianPGroup p G` ($p$ prime) has order $p^{2n+1}$, then
$G / Z(G) \simeq_* (\mathbb{Z}/p\mathbb{Z})^{2n}$. -/
theorem nonempty_quotient_center_mulEquiv_of_natCard_eq (hG : IsCentralElemAbelianPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ (2 * n + 1)) :
    Nonempty ((G ⧸ Subgroup.center G) ≃* (Fin (2 * n) → Multiplicative (ZMod p))) := by
  obtain ⟨m, hmcard, hmQ⟩ := hG.exists_natCard_eq
  have hm_eq : m = n := by
    have hinj := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hmcard.symm.trans hcard)
    omega
  exact hm_eq ▸ hmQ

/-- An extended extraspecial $p$-group ($p$ prime) of order $p^{2n+1}$ with $1 \le n$ is an
extraspecial $p$-group. -/
theorem isExtraspecialPGroup_of_one_le (hG : IsCentralElemAbelianPGroup p G)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = p ^ (2 * n + 1)) :
    IsExtraspecialPGroup p G := by
  have hp : p.Prime := Fact.out
  rcases isCentralElemAbelianPGroup_iff.mp hG with he | ⟨_, hE⟩
  · obtain ⟨e⟩ := he
    exfalso
    have hp_eq : p ^ 1 = p ^ (2 * n + 1) := by
      rw [pow_one, ← hcard, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
    have hinj := Nat.pow_right_injective hp.two_le hp_eq
    omega
  · exact hE

/-- An extended extraspecial $p$-group ($p$ prime) of order $p$ is isomorphic to
`Multiplicative (ZMod p)`. -/
theorem nonempty_mulEquiv_zmod_of_natCard_eq_prime (hG : IsCentralElemAbelianPGroup p G)
    (hcard : Nat.card G = p) : Nonempty (G ≃* Multiplicative (ZMod p)) := by
  have hp : p.Prime := Fact.out
  rcases isCentralElemAbelianPGroup_iff.mp hG with he | ⟨_, hE⟩
  · exact he
  · exfalso
    obtain ⟨m, hm1, -, -, hEcard⟩ := hE.exists_rank_and_natCard
    have hp_eq : p ^ 1 = p ^ (2 * m + 1) := by
      conv_lhs => rw [pow_one, ← hcard]
      exact hEcard
    have hinj := Nat.pow_right_injective hp.two_le hp_eq
    omega

end IsCentralElemAbelianPGroup

end ExtendedClassification

end Group

/-! ### 2. Generalized Heisenberg Groups -/

namespace Group

/-- The **generalized Heisenberg group** over $\mathbb{Z}/p\mathbb{Z}$ attached to a
$(\mathbb{Z}/p\mathbb{Z})$-module $V$, with multiplication
$(a, b, c) \cdot (a', b', c') = (a + a', b + b', c + c' + b'(a))$. -/
@[ext]
structure GeneralizedHeisenberg (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] where
  /-- Vector component in $V$. -/
  vec : V
  /-- Covector component in $V^*$. -/
  dual : Module.Dual (ZMod p) V
  /-- Central scalar component in $\mathbb{Z}/p\mathbb{Z}$. -/
  scalar : ZMod p

namespace GeneralizedHeisenberg

section GroupLaws

variable {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Equivalence between `Group.GeneralizedHeisenberg p V` and
`V × Module.Dual (ZMod p) V × ZMod p`. -/
def equivProd : GeneralizedHeisenberg p V ≃ V × Module.Dual (ZMod p) V × ZMod p where
  toFun g := (g.vec, g.dual, g.scalar)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩

/-- Pointwise evaluation of `GeneralizedHeisenberg.equivProd`. -/
@[simp] theorem equivProd_apply (g : GeneralizedHeisenberg p V) :
    equivProd g = (g.vec, g.dual, g.scalar) := (rfl)

/-- Pointwise evaluation of `GeneralizedHeisenberg.equivProd.symm`. -/
@[simp] theorem equivProd_symm_apply (x : V × Module.Dual (ZMod p) V × ZMod p) :
    equivProd.symm x = ⟨x.1, x.2.1, x.2.2⟩ := (rfl)

/-- Multiplication $(a, b, c) \cdot (a', b', c') = (a + a', b + b', c + c' + b'(a))$ on
`Group.GeneralizedHeisenberg p V`. -/
instance instMul : Mul (GeneralizedHeisenberg p V) :=
  ⟨fun g g' ↦ ⟨g.vec + g'.vec, g.dual + g'.dual, g.scalar + g'.scalar + g'.dual g.vec⟩⟩

/-- Identity $(0, 0, 0)$ on `Group.GeneralizedHeisenberg p V`. -/
instance instOne : One (GeneralizedHeisenberg p V) := ⟨⟨0, 0, 0⟩⟩

/-- Inverse $(a, b, c)^{-1} = (-a, -b, -c + b(a))$ on `Group.GeneralizedHeisenberg p V`. -/
instance instInv : Inv (GeneralizedHeisenberg p V) :=
  ⟨fun g ↦ ⟨-g.vec, -g.dual, -g.scalar + g.dual g.vec⟩⟩

@[simp] theorem mul_vec (g g' : GeneralizedHeisenberg p V) : (g * g').vec = g.vec + g'.vec := rfl

@[simp] theorem mul_dual (g g' : GeneralizedHeisenberg p V) :
    (g * g').dual = g.dual + g'.dual := rfl

@[simp] theorem mul_scalar (g g' : GeneralizedHeisenberg p V) :
    (g * g').scalar = g.scalar + g'.scalar + g'.dual g.vec := rfl

@[simp] theorem one_vec : (1 : GeneralizedHeisenberg p V).vec = 0 := rfl

@[simp] theorem one_dual : (1 : GeneralizedHeisenberg p V).dual = 0 := rfl

@[simp] theorem one_scalar : (1 : GeneralizedHeisenberg p V).scalar = 0 := rfl

@[simp] theorem inv_vec (g : GeneralizedHeisenberg p V) : g⁻¹.vec = -g.vec := rfl

@[simp] theorem inv_dual (g : GeneralizedHeisenberg p V) : g⁻¹.dual = -g.dual := rfl

@[simp] theorem inv_scalar (g : GeneralizedHeisenberg p V) :
    g⁻¹.scalar = -g.scalar + g.dual g.vec := rfl

/-- Canonical `Group` structure on `Group.GeneralizedHeisenberg p V`. -/
instance instGroup : Group (GeneralizedHeisenberg p V) where
  mul_assoc a b c := by
    ext <;> simp only [mul_vec, mul_dual, mul_scalar, LinearMap.add_apply, map_add] <;> abel
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

/-- Explicit commutator formula in `Group.GeneralizedHeisenberg p V`. -/
theorem commutatorElement_eq (g g' : GeneralizedHeisenberg p V) :
    ⁅g, g'⁆ = ⟨0, 0, g'.dual g.vec - g.dual g'.vec⟩ := by
  ext <;> simp [commutatorElement_def]
  abel

/-- When `V` is subsingleton, `Group.GeneralizedHeisenberg p V` is isomorphic to
`Multiplicative (ZMod p)`. -/
def mulEquivZModOfSubsingleton [Subsingleton V] :
    GeneralizedHeisenberg p V ≃* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd g.scalar
  invFun x := ⟨0, 0, x.toAdd⟩
  left_inv g := by
    apply GeneralizedHeisenberg.ext
    · exact Subsingleton.elim _ _
    · ext v; simp [Subsingleton.elim v 0]
    · rfl
  right_inv _ := rfl
  map_mul' g g' := by
    have hg : g.vec = 0 := Subsingleton.elim _ _
    simp [hg, ofAdd_add]

@[simp]
theorem mulEquivZModOfSubsingleton_apply [Subsingleton V] (g : GeneralizedHeisenberg p V) :
    mulEquivZModOfSubsingleton g = Multiplicative.ofAdd g.scalar :=
  (rfl)

@[simp]
theorem mulEquivZModOfSubsingleton_symm_apply [Subsingleton V] (x : Multiplicative (ZMod p)) :
    mulEquivZModOfSubsingleton.symm x = (⟨0, 0, x.toAdd⟩ : GeneralizedHeisenberg p V) :=
  (rfl)

/-- When `V` is subsingleton, `Group.GeneralizedHeisenberg p V` is nonemptily isomorphic to
`Multiplicative (ZMod p)`. -/
theorem nonempty_mulEquiv_zmod_of_subsingleton [Subsingleton V] :
    Nonempty (GeneralizedHeisenberg p V ≃* Multiplicative (ZMod p)) :=
  ⟨mulEquivZModOfSubsingleton⟩

end GroupLaws

section FiniteAndPrime

variable {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Finiteness of `Group.GeneralizedHeisenberg p V` when `[NeZero p]` and `[Finite V]`. -/
instance instFinite [NeZero p] [Finite V] : Finite (GeneralizedHeisenberg p V) :=
  have : Finite (Module.Dual (ZMod p) V) := Finite.of_injective _ DFunLike.coe_injective
  Finite.of_equiv _ equivProd.symm

/-- Finiteness of `Group.GeneralizedHeisenberg p V` when `[Fact p.Prime]` and `[Finite V]`. -/
instance (priority := 100) instFiniteOfPrime [Fact p.Prime] [Finite V] :
    Finite (GeneralizedHeisenberg p V) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  instFinite

variable [Fact p.Prime]

/-- Order formula `Nat.card (Group.GeneralizedHeisenberg p V) = p ^ (1 + 2 * finrank (ZMod p) V)`
when $p$ is prime and $V$ is finite. -/
theorem natCard [Finite V] :
    Nat.card (GeneralizedHeisenberg p V) = p ^ (1 + 2 * Module.finrank (ZMod p) V) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hfin : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := V),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := Module.Dual (ZMod p) V),
    Subspace.dual_finrank_eq, Nat.card_zmod]
  ring

/-- Membership in the center of `Group.GeneralizedHeisenberg p V` for prime $p$. -/
@[simp]
theorem mem_center_iff {g : GeneralizedHeisenberg p V} :
    g ∈ Subgroup.center (GeneralizedHeisenberg p V) ↔ g.vec = 0 ∧ g.dual = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg
    have hcomm : ∀ g' : GeneralizedHeisenberg p V, ⁅g', g⁆ = 1 := fun g' ↦
      commutatorElement_eq_one_iff_mul_comm.mpr (hg g')
    have hdual : g.dual = 0 := by
      ext a
      simpa [commutatorElement_eq] using congrArg scalar (hcomm ⟨a, 0, 0⟩)
    have hvec : g.vec = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff (ZMod p)]
      intro b
      simpa [commutatorElement_eq] using congrArg scalar (hcomm ⟨0, b, 0⟩)
    exact ⟨hvec, hdual⟩
  · rintro ⟨hvec, hdual⟩ g'
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [commutatorElement_eq, hvec, hdual]
    ext <;> simp

/-- For prime $p$ and finite $V$, `Group.GeneralizedHeisenberg p V` is an extended extraspecial
$p$-group. -/
theorem isCentralElemAbelianPGroup [Finite V] :
    IsCentralElemAbelianPGroup p (GeneralizedHeisenberg p V) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfin : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  refine isCentralElemAbelianPGroup_iff_exists.mpr ⟨inferInstance, ?_, ?_⟩
  · let eZ : ↥(Subgroup.center (GeneralizedHeisenberg p V)) ≃* Multiplicative (ZMod p) :=
      { toFun := fun z ↦ Multiplicative.ofAdd z.1.scalar
        invFun := fun x ↦ ⟨⟨0, 0, x.toAdd⟩, mem_center_iff.mpr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
          obtain ⟨hv, hd⟩ := mem_center_iff.mp hz
          ext <;> simp [hv, hd]
        right_inv := fun _ ↦ rfl
        map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          obtain ⟨ha1, _⟩ := mem_center_iff.mp ha
          simp [ha1, ofAdd_add] }
    rw [Nat.card_congr eZ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · let proj : GeneralizedHeisenberg p V →*
        Multiplicative V × Multiplicative (Module.Dual (ZMod p) V) :=
      { toFun := fun g ↦ (Multiplicative.ofAdd g.vec, Multiplicative.ofAdd g.dual)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hsurj : Function.Surjective proj := fun x ↦ ⟨⟨x.1.toAdd, x.2.toAdd, 0⟩, rfl⟩
    have hker : proj.ker = Subgroup.center (GeneralizedHeisenberg p V) := by
      ext g
      rw [MonoidHom.mem_ker, mem_center_iff, Prod.ext_iff]
      simp [proj]
    have eQ₁ : (GeneralizedHeisenberg p V ⧸ Subgroup.center (GeneralizedHeisenberg p V)) ≃*
        Multiplicative (V × Module.Dual (ZMod p) V) :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        ((QuotientGroup.quotientKerEquivOfSurjective proj hsurj).trans
          { toFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
            invFun := fun v ↦ (Multiplicative.ofAdd v.toAdd.1, Multiplicative.ofAdd v.toAdd.2)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl })
    let d := Module.finrank (ZMod p) V
    have hdim : Module.finrank (ZMod p) (V × Module.Dual (ZMod p) V) =
        Module.finrank (ZMod p) (Fin (2 * d) → ZMod p) := by
      rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
      ring
    obtain ⟨eLin⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
    let ePi : Multiplicative (V × Module.Dual (ZMod p) V) ≃*
        (Fin (2 * d) → Multiplicative (ZMod p)) :=
      (AddEquiv.toMultiplicative eLin.toAddEquiv).trans (mulPiEquiv p (2 * d))
    exact ⟨2 * d, ⟨eQ₁.trans ePi⟩⟩

/-- When $p$ is prime and $V$ is a nontrivial finite $(\mathbb{Z}/p\mathbb{Z})$-module,
`Group.GeneralizedHeisenberg p V` is an extraspecial $p$-group. -/
theorem isExtraspecialPGroup [Finite V] [Nontrivial V] :
    IsExtraspecialPGroup p (GeneralizedHeisenberg p V) := by
  have hC : IsCentralElemAbelianPGroup p (GeneralizedHeisenberg p V) := isCentralElemAbelianPGroup
  rcases isCentralElemAbelianPGroup_iff.mp hC with he | ⟨_, hE⟩
  · obtain ⟨e⟩ := he
    exfalso
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    have hfin : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
    have hcard_eq : p ^ (1 + 2 * Module.finrank (ZMod p) V) = p ^ 1 := by
      rw [← natCard (p := p) (V := V), Nat.card_congr e.toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one]
    have hinj := Nat.pow_right_injective hp.two_le hcard_eq
    have hpos : 0 < Module.finrank (ZMod p) V := Module.finrank_pos
    omega
  · exact hE

end FiniteAndPrime

end GeneralizedHeisenberg

end Group

/-! ### 3. Central Characters and Complete Irrep Classification -/

section CentralScalarChar

namespace Representation

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- For an irreducible finite-dimensional representation `ρ` over an algebraically closed field,
`ρ.centralScalarChar` is the unique homomorphism `Subgroup.center G →* kˣ` giving the scalar
action of `Z(G)`. -/
noncomputable def centralScalarChar (ρ : Representation k G V) [ρ.IsIrreducible] :
    Subgroup.center G →* kˣ :=
  have := ‹ρ.IsIrreducible›.nontrivial
  ρ.scalarCenterHom.comp (Subgroup.inclusion (ρ.center_le_scalarCenter))

/-- Every central element `z : Subgroup.center G` acts on `ρ` as scalar multiplication by
`ρ.centralScalarChar z`. -/
@[simp, grind =]
theorem apply_coe_eq_centralScalarChar_smul (ρ : Representation k G V) [ρ.IsIrreducible]
    (z : Subgroup.center G) :
    ρ (z : G) = (ρ.centralScalarChar z : k) • (1 : Module.End k V) := by
  have := ‹ρ.IsIrreducible›.nontrivial
  exact ρ.apply_coe_eq_scalarCenterHom_smul ⟨z.1, ρ.center_le_scalarCenter z.2⟩

/-- Uniqueness characterization of `Representation.centralScalarChar`. -/
theorem centralScalarChar_eq_of_smul (ρ : Representation k G V) [ρ.IsIrreducible]
    {l : Subgroup.center G →* kˣ}
    (hl : ∀ z : Subgroup.center G, ρ (z : G) = (l z : k) • (1 : Module.End k V)) :
    ρ.centralScalarChar = l := by
  have := ‹ρ.IsIrreducible›.nontrivial
  ext z
  exact congrArg Units.val <|
    ρ.scalarCenterHom_eq_of_smul (g := ⟨z.1, ρ.center_le_scalarCenter z.2⟩) (hl z)

/-- The trace character of `ρ` at `z : Subgroup.center G` equals
`(Module.finrank k V : k) * (ρ.centralScalarChar z : k)`. -/
theorem character_apply_of_mem_center (ρ : Representation k G V) [ρ.IsIrreducible]
    (z : Subgroup.center G) :
    ρ.character (z : G) = (Module.finrank k V : k) * (ρ.centralScalarChar z : k) := by
  rw [Representation.character, ρ.apply_coe_eq_centralScalarChar_smul z, map_smul,
    LinearMap.trace_one, smul_eq_mul, mul_comm]

end Representation

namespace FDRep

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]

/-- For a simple finite-dimensional representation `X : FDRep k G` over an algebraically closed
field, `X.centralScalarChar` is the unique homomorphism `Subgroup.center G →* kˣ` giving the
scalar action of `Z(G)`. -/
noncomputable def centralScalarChar (X : FDRep k G) [CategoryTheory.Simple X] :
    Subgroup.center G →* kˣ :=
  have := FDRep.isIrreducible_of_simple X
  Representation.centralScalarChar X.ρ

/-- Every central element `z : Subgroup.center G` acts on `X` as scalar multiplication by
`X.centralScalarChar z`. -/
@[simp, grind =]
theorem apply_coe_eq_centralScalarChar_smul (X : FDRep k G) [CategoryTheory.Simple X]
    (z : Subgroup.center G) :
    X.ρ (z : G) = (X.centralScalarChar z : k) • (1 : Module.End k X) :=
  have := FDRep.isIrreducible_of_simple X
  Representation.apply_coe_eq_centralScalarChar_smul X.ρ z

/-- The central scalar character of `X` is trivial if and only if `Subgroup.center G ≤ X.ρ.ker`. -/
@[simp, grind =]
theorem centralScalarChar_eq_one_iff (X : FDRep k G) [CategoryTheory.Simple X] :
    X.centralScalarChar = 1 ↔ Subgroup.center G ≤ X.ρ.ker := by
  constructor
  · intro h z hz
    rw [MonoidHom.mem_ker, apply_coe_eq_centralScalarChar_smul X ⟨z, hz⟩, h, MonoidHom.one_apply,
      Units.val_one, one_smul]
  · intro h
    have := FDRep.isIrreducible_of_simple X
    apply Representation.centralScalarChar_eq_of_smul X.ρ
    intro z
    rw [MonoidHom.one_apply, Units.val_one, one_smul, MonoidHom.mem_ker.mp (h z.2)]

/-- The trace character of `X` at `z : Subgroup.center G` equals
`(Module.finrank k X : k) * (X.centralScalarChar z : k)`. -/
theorem character_apply_of_mem_center (X : FDRep k G) [CategoryTheory.Simple X]
    (z : Subgroup.center G) :
    X.character (z : G) = (Module.finrank k X : k) * (X.centralScalarChar z : k) :=
  have := FDRep.isIrreducible_of_simple X
  Representation.character_apply_of_mem_center X.ρ z

/-- Isomorphic simple representations have the same central scalar character. -/
theorem centralScalarChar_eq_of_iso {X Y : FDRep k G} [CategoryTheory.Simple X]
    [CategoryTheory.Simple Y] (e : X ≅ Y) :
    X.centralScalarChar = Y.centralScalarChar := by
  have hY := FDRep.isIrreducible_of_simple Y
  have : Nontrivial Y := hY.nontrivial
  symm
  change Representation.centralScalarChar Y.ρ = X.centralScalarChar
  apply Representation.centralScalarChar_eq_of_smul Y.ρ
  intro z
  rw [FDRep.Iso.conj_ρ e (z : G), apply_coe_eq_centralScalarChar_smul, map_smul,
    Module.End.one_eq_id, LinearEquiv.conj_id]
  rfl

end FDRep

end CentralScalarChar

namespace Group.IsCentralElemAbelianPGroup

section Helpers

private lemma ker_eq_of_iso {k G : Type*} [Field k] [Group G] {X Y : FDRep k G} (e : X ≅ Y) :
    X.ρ.ker = Y.ρ.ker := by
  have h : ∀ {A B : FDRep k G} (i : A ≅ B) {g : G}, A.ρ g = 1 → B.ρ g = 1 :=
    fun i g hg ↦ by
      rw [FDRep.Iso.conj_ρ i g, hg, Module.End.one_eq_id, LinearEquiv.conj_id]
      rfl
  ext g
  exact ⟨fun hg ↦ h e hg, fun hg ↦ h e.symm hg⟩

end Helpers

section ClassificationNoPrime

variable {p : ℕ} {G : Type*} [Group G]

/-- Every simple complex representation of an extended extraspecial $p$-group whose kernel contains
the center $Z(G)$ has dimension $1$. -/
theorem finrank_eq_one_of_center_le_ker (hG : IsCentralElemAbelianPGroup p G)
    {S : TauCeti.SimpleClasses (FDRep ℂ G)} (hker : Subgroup.center G ≤ S.repr.ρ.ker) :
    Module.finrank ℂ S.repr = 1 := by
  have hcomm : ∀ g h : G, Commute (S.repr.ρ g) (S.repr.ρ h) := fun g h ↦
    (MonoidHom.commutatorElement_mem_ker_iff S.repr.ρ).mp <|
      hker (hG.commutator_le_center (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)))
  obtain ⟨χ, hχ⟩ := FDRep.exists_character_eq_of_commute S.repr hcomm
  have h1 := congrFun hχ 1
  rw [FDRep.char_one, map_one, Units.val_one] at h1
  exact_mod_cast h1

/-- A simple complex representation of an extended extraspecial $p$-group with
$\neg(Z(G) \le \ker \rho_S)$ acts on $Z(G)$ via a unique nontrivial scalar character
$\lambda : Z(G) \to \mathbb{C}^\times$. -/
theorem existsUnique_centralChar_ne_one (_ : IsCentralElemAbelianPGroup p G)
    {S : TauCeti.SimpleClasses (FDRep ℂ G)} (hS : ¬ Subgroup.center G ≤ S.repr.ρ.ker) :
    ∃! l : Subgroup.center G →* ℂˣ, l ≠ 1 ∧
      ∀ z : Subgroup.center G, S.repr.ρ (z : G) = (l z : ℂ) • (1 : Module.End ℂ S.repr) := by
  refine ⟨S.repr.centralScalarChar,
    ⟨mt (FDRep.centralScalarChar_eq_one_iff S.repr).mp hS,
      fun z ↦ FDRep.apply_coe_eq_centralScalarChar_smul S.repr z⟩, ?_⟩
  rintro l ⟨_, hl⟩
  have := FDRep.isIrreducible_of_simple S.repr
  exact (Representation.centralScalarChar_eq_of_smul S.repr.ρ hl).symm

/-- Bijection between linear characters `(G ⧸ Subgroup.center G) →* ℂˣ` and simple complex
isomorphism classes whose kernel contains `Subgroup.center G`. -/
noncomputable def linearCharEquivCenterLeKer (hG : IsCentralElemAbelianPGroup p G) :
    ((G ⧸ Subgroup.center G) →* ℂˣ) ≃
      { S : TauCeti.SimpleClasses (FDRep ℂ G) // Subgroup.center G ≤ S.repr.ρ.ker } :=
  let π := QuotientGroup.mk' (Subgroup.center G)
  let toFun : ((G ⧸ Subgroup.center G) →* ℂˣ) →
      { S : TauCeti.SimpleClasses (FDRep ℂ G) // Subgroup.center G ≤ S.repr.ρ.ker } :=
    fun ψ ↦
      ⟨TauCeti.SimpleClasses.classOf (FDRep.ofLinearCharacter (ψ.comp π)), by
        have hiso : (TauCeti.SimpleClasses.classOf
            (FDRep.ofLinearCharacter (ψ.comp π))).repr ≅ FDRep.ofLinearCharacter (ψ.comp π) :=
          TauCeti.SimpleClasses.classOfReprIso _
        rw [ker_eq_of_iso hiso]
        intro z hz
        have hz1 : (FDRep.ofLinearCharacter (ψ.comp π)).ρ z = 1 := by
          rw [FDRep.ofLinearCharacter_def, FDRep.of_ρ']
          apply LinearMap.ext
          intro x
          simp [π, (QuotientGroup.eq_one_iff z).mpr hz]
        exact MonoidHom.mem_ker.mpr hz1⟩
  have hto_inj : Function.Injective toFun := fun ψ₁ ψ₂ h ↦ by
    have heq := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp (congrArg Subtype.val h)
    have hcomp : ψ₁.comp π = ψ₂.comp π :=
      (FDRep.nonempty_iso_ofLinearCharacter_iff (ψ₁.comp π) (ψ₂.comp π)).mp heq
    exact MonoidHom.ext fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact DFunLike.congr_fun hcomp g
  have hto_surj : Function.Surjective toFun := fun ⟨S, hS⟩ ↦ by
    have hfin1 : Module.finrank ℂ S.repr = 1 := hG.finrank_eq_one_of_center_le_ker hS
    have : Nontrivial S.repr := (FDRep.isIrreducible_of_simple S.repr).nontrivial
    obtain ⟨χ, ⟨e⟩, -⟩ :=
      Representation.existsUnique_equiv_ofLinearCharacter_of_finrank_eq_one S.repr.ρ hfin1
    have hZχ : Subgroup.center G ≤ χ.ker := fun z hz ↦ by
      have hact := ((FDRep.isIrreducible_of_simple S.repr).nonempty_equiv_ofLinearCharacter_iff
        χ).mp ⟨e⟩ (z : G)
      have hz1 : S.repr.ρ z = 1 := MonoidHom.mem_ker.mp (hS hz)
      have hχ1 : (χ z : ℂ) • (1 : Module.End ℂ S.repr) = 1 := hact.symm.trans hz1
      obtain ⟨v, hv⟩ := exists_ne (0 : S.repr)
      rw [MonoidHom.mem_ker]
      exact Units.ext (smul_left_injective ℂ hv (by simpa using DFunLike.congr_fun hχ1 v))
    refine ⟨QuotientGroup.lift (Subgroup.center G) χ hZχ, Subtype.ext ?_⟩
    have hcomp : (QuotientGroup.lift (Subgroup.center G) χ hZχ).comp π = χ :=
      MonoidHom.ext fun _ ↦ rfl
    dsimp only [toFun]
    rw [hcomp]
    refine (TauCeti.SimpleClasses.eq_iff_nonempty_iso _ _).mpr ⟨?_⟩
    have hiso1 : (TauCeti.SimpleClasses.classOf (FDRep.ofLinearCharacter χ)).repr ≅
        FDRep.ofLinearCharacter χ :=
      TauCeti.SimpleClasses.classOfReprIso _
    have he' : Representation.Equiv S.repr.ρ (FDRep.ofLinearCharacter χ).ρ := by
      rw [FDRep.ofLinearCharacter_def, FDRep.of_ρ']
      exact e
    have hiso2 : S.repr ≅ FDRep.ofLinearCharacter χ :=
      (TauCeti.nonempty_fdRepIso_iff.mpr ⟨he'⟩).some
    exact hiso1 ≪≫ hiso2.symm
  Equiv.ofBijective toFun ⟨hto_inj, hto_surj⟩

/-- Pointwise evaluation of `linearCharEquivCenterLeKer` recovers the inflated linear character. -/
@[simp, grind =]
theorem character_linearCharEquivCenterLeKer (hG : IsCentralElemAbelianPGroup p G)
    (ψ : (G ⧸ Subgroup.center G) →* ℂˣ) (g : G) :
    (hG.linearCharEquivCenterLeKer ψ).1.repr.character g =
      (ψ (g : G ⧸ Subgroup.center G) : ℂ) := by
  let χ := ψ.comp (QuotientGroup.mk' (Subgroup.center G))
  have hiso : (TauCeti.SimpleClasses.classOf (FDRep.ofLinearCharacter χ)).repr ≅
      FDRep.ofLinearCharacter χ :=
    TauCeti.SimpleClasses.classOfReprIso _
  change (TauCeti.SimpleClasses.classOf (FDRep.ofLinearCharacter χ)).repr.character g = _
  rw [FDRep.char_iso hiso, FDRep.char_ofLinearCharacter]
  rfl

end ClassificationNoPrime

section Classification

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- When $1 \le n$ and $|G| = p^{2n+1}$ ($p$ prime), a simple complex representation of an
extended extraspecial $p$-group has dimension $1$ if and only if its kernel contains $Z(G)$. -/
theorem center_le_ker_iff_finrank_eq_one (hG : IsCentralElemAbelianPGroup p G) {n : ℕ}
    (hn : 1 ≤ n) (hcard : Nat.card G = p ^ (2 * n + 1))
    (S : TauCeti.SimpleClasses (FDRep ℂ G)) :
    Subgroup.center G ≤ S.repr.ρ.ker ↔ Module.finrank ℂ S.repr = 1 := by
  refine ⟨hG.finrank_eq_one_of_center_le_ker, fun h1 ↦ ?_⟩
  have hE : IsExtraspecialPGroup p G := hG.isExtraspecialPGroup_of_one_le hn hcard
  rw [← (isExtraspecialPGroup_iff.mp hE).2.2.1]
  exact Representation.commutator_le_ker_of_finrank_eq_one S.repr.ρ h1

/-- Number of simple complex isomorphism classes trivial on $Z(G)$ for an extended extraspecial
$p$-group of order $p^{2n+1}$. -/
theorem natCard_center_le_ker (hG : IsCentralElemAbelianPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ (2 * n + 1)) :
    Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ G) // Subgroup.center G ≤ S.repr.ρ.ker } =
      p ^ (2 * n) := by
  have : Finite G := hG.finite
  have hQcard : Nat.card (G ⧸ Subgroup.center G) = p ^ (2 * n) := by
    have hp : p.Prime := Fact.out
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rw [hcard, hG.natCard_center, pow_succ] at hm
    exact Nat.mul_right_cancel hp.pos hm.symm
  have := hG.isMulCommutative_quotient_center
  let _ : Invertible (Nat.card (G ⧸ Subgroup.center G) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hAb : Nat.card (Group.Abelianization (G ⧸ Subgroup.center G)) =
      Nat.card (G ⧸ Subgroup.center G) := by
    have hbot : commutator (G ⧸ Subgroup.center G) = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id _))
    exact Nat.card_congr
      ((QuotientGroup.quotientMulEquivOfEq hbot).trans (QuotientGroup.quotientBot)).toEquiv
  rw [← Nat.card_congr hG.linearCharEquivCenterLeKer,
    TauCeti.card_monoidHom_units_eq_card_abelianization (k := ℂ), hAb, hQcard]

/-- **Vanishing off the center**: if $S$ is a simple complex representation of an extended
extraspecial $p$-group with nontrivial central character ($\neg(Z(G) \le \ker \rho_S)$), then its
character vanishes identically outside $Z(G)$. -/
theorem character_eq_zero_of_notMem_center (hG : IsCentralElemAbelianPGroup p G)
    {S : TauCeti.SimpleClasses (FDRep ℂ G)} (hS : ¬ Subgroup.center G ≤ S.repr.ρ.ker)
    {g : G} (hg : g ∉ Subgroup.center G) :
    S.repr.character g = 0 := by
  have hex : ∃ h : G, ⁅h, g⁆ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hg (Subgroup.mem_center_iff.mpr fun h ↦
      commutatorElement_eq_one_iff_mul_comm.mp (hall h))
  obtain ⟨h, hhg1⟩ := hex
  have hcomm_mem : ⁅h, g⁆ ∈ Subgroup.center G :=
    hG.commutator_le_center (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top h) (Subgroup.mem_top g))
  let z : Subgroup.center G := ⟨⁅h, g⁆, hcomm_mem⟩
  have hz1 : z ≠ 1 := fun hz ↦ hhg1 (congrArg Subtype.val hz)
  have hgen : Subgroup.zpowers z = ⊤ := zpowers_eq_top_of_prime_card hG.natCard_center hz1
  let l : Subgroup.center G →* ℂˣ := S.repr.centralScalarChar
  have hl_ne_one : l ≠ 1 := mt (FDRep.centralScalarChar_eq_one_iff S.repr).mp hS
  have hlz_ne : l z ≠ 1 := fun h1 ↦ hl_ne_one <| by
    ext w
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen.symm ▸ Subgroup.mem_top w)
    rw [← hk, map_zpow, h1, one_zpow, MonoidHom.one_apply]
  have hconj_eq : h * g * h⁻¹ = (z : G) * g := by
    dsimp [z]
    rw [commutatorElement_def]
    group
  have hchar_conj : S.repr.character (h * g * h⁻¹) = S.repr.character g :=
    FDRep.char_conj S.repr g h
  have hchar_zg : S.repr.character ((z : G) * g) = (l z : ℂ) * S.repr.character g := by
    rw [FDRep.character, map_mul, FDRep.apply_coe_eq_centralScalarChar_smul S.repr z]
    change LinearMap.trace ℂ S.repr (((l z : ℂ) • (1 : Module.End ℂ S.repr)) * S.repr.ρ g) = _
    rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, FDRep.character]
  have heq : ((l z : ℂ) - 1) * S.repr.character g = 0 := by
    linear_combination hchar_zg.symm.trans (hconj_eq ▸ hchar_conj)
  have hne0 : (l z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun heq1 ↦ hlz_ne (Units.ext heq1))
  exact (mul_eq_zero.mp heq).resolve_left hne0

private lemma mul_finrank_sq_eq_card_of_not_center_le_ker
    (hG : IsCentralElemAbelianPGroup p G) {S : TauCeti.SimpleClasses (FDRep ℂ G)}
    (hS : ¬ Subgroup.center G ≤ S.repr.ρ.ker) :
    p * Module.finrank ℂ S.repr ^ 2 = Nat.card G := by
  classical
  have : Finite G := hG.finite
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have horth := FDRep.char_orthonormal S.repr S.repr
  rw [ite_eq_left ⟨CategoryTheory.Iso.refl _⟩] at horth
  have hsum : ∑ g : G, S.repr.character g * S.repr.character g⁻¹ =
      (p : ℂ) * (Module.finrank ℂ S.repr : ℂ) ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G)
      (fun g ↦ g ∈ Subgroup.center G) (fun g ↦ S.repr.character g * S.repr.character g⁻¹)
    have hzero : ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ Subgroup.center G),
        S.repr.character g * S.repr.character g⁻¹ = 0 :=
      Finset.sum_eq_zero fun g hg ↦ by
        rw [hG.character_eq_zero_of_notMem_center hS (Finset.mem_filter.mp hg).2, zero_mul]
    have hcenter : ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ Subgroup.center G),
        S.repr.character g * S.repr.character g⁻¹ =
        (p : ℂ) * (Module.finrank ℂ S.repr : ℂ) ^ 2 := by
      have hterm : ∀ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ Subgroup.center G),
          S.repr.character g * S.repr.character g⁻¹ = (Module.finrank ℂ S.repr : ℂ) ^ 2 := by
        intro g hg
        have hgZ : g ∈ Subgroup.center G := (Finset.mem_filter.mp hg).2
        rw [FDRep.character_apply_of_mem_center S.repr ⟨g, hgZ⟩,
          FDRep.character_apply_of_mem_center S.repr ⟨g⁻¹, inv_mem hgZ⟩]
        have hinv : S.repr.centralScalarChar ⟨g⁻¹, inv_mem hgZ⟩ =
            (S.repr.centralScalarChar ⟨g, hgZ⟩)⁻¹ := by
          rw [← map_inv]
          rfl
        rw [hinv, Units.val_inv_eq_inv_val]
        calc ((Module.finrank ℂ S.repr : ℂ) * (S.repr.centralScalarChar ⟨g, hgZ⟩ : ℂ)) *
              ((Module.finrank ℂ S.repr : ℂ) * (S.repr.centralScalarChar ⟨g, hgZ⟩ : ℂ)⁻¹)
            = (Module.finrank ℂ S.repr : ℂ) ^ 2 *
                ((S.repr.centralScalarChar ⟨g, hgZ⟩ : ℂ) *
                  (S.repr.centralScalarChar ⟨g, hgZ⟩ : ℂ)⁻¹) := by ring
          _ = (Module.finrank ℂ S.repr : ℂ) ^ 2 := by
                rw [mul_inv_cancel₀ (Units.ne_zero _), mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype (fun g : G ↦ g ∈ Subgroup.center G),
        ← Nat.card_eq_fintype_card, hG.natCard_center]
    rw [← hsplit, hzero, add_zero, hcenter]
  rw [hsum, inv_mul_eq_one₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at horth
  exact_mod_cast horth.symm

/-- **Exact dimension $p^n$**: every simple complex representation of an extended extraspecial
$p$-group of order $p^{2n+1}$ ($p$ prime) with nontrivial central character has dimension $p^n$. -/
theorem finrank_eq_prime_pow (hG : IsCentralElemAbelianPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ (2 * n + 1)) {S : TauCeti.SimpleClasses (FDRep ℂ G)}
    (hS : ¬ Subgroup.center G ≤ S.repr.ρ.ker) :
    Module.finrank ℂ S.repr = p ^ n := by
  have hp : p.Prime := Fact.out
  have hmul := mul_finrank_sq_eq_card_of_not_center_le_ker hG hS
  rw [hcard, show p ^ (2 * n + 1) = p * (p ^ n) ^ 2 by ring] at hmul
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) (Nat.mul_left_cancel hp.pos hmul)

/-- Character evaluation on $Z(G)$ for a simple representation with nontrivial central character. -/
theorem character_eq_prime_pow_mul_centralScalarChar (hG : IsCentralElemAbelianPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ (2 * n + 1)) {S : TauCeti.SimpleClasses (FDRep ℂ G)}
    (hS : ¬ Subgroup.center G ≤ S.repr.ρ.ker) (z : Subgroup.center G) :
    S.repr.character (z : G) = (p ^ n : ℂ) * (S.repr.centralScalarChar z : ℂ) := by
  rw [FDRep.character_apply_of_mem_center, hG.finrank_eq_prime_pow hcard hS, Nat.cast_pow]

/-- **Uniqueness**: two simple complex isomorphism classes of an extended extraspecial $p$-group
with nontrivial central character are equal whenever they share the same central character. -/
theorem eq_of_centralScalarChar_eq (hG : IsCentralElemAbelianPGroup p G)
    {S T : TauCeti.SimpleClasses (FDRep ℂ G)} (hS : ¬ Subgroup.center G ≤ S.repr.ρ.ker)
    (hT : ¬ Subgroup.center G ≤ T.repr.ρ.ker)
    (hchar : S.repr.centralScalarChar = T.repr.centralScalarChar) :
    S = T := by
  have : Finite G := hG.finite
  obtain ⟨n, hcard, _⟩ := hG.exists_natCard_eq
  have hce : S.repr.character = T.repr.character := by
    ext g
    by_cases hg : g ∈ Subgroup.center G
    · rw [hG.character_eq_prime_pow_mul_centralScalarChar hcard hS ⟨g, hg⟩,
        hG.character_eq_prime_pow_mul_centralScalarChar hcard hT ⟨g, hg⟩, hchar]
    · rw [hG.character_eq_zero_of_notMem_center hS hg,
        hG.character_eq_zero_of_notMem_center hT hg]
  exact (TauCeti.SimpleClasses.eq_iff_nonempty_iso S T).mpr
    (FDRep.nonempty_iso_of_character_eq S.repr T.repr hce)

/-- Number of simple complex isomorphism classes with nontrivial central character: $p - 1$. -/
theorem natCard_not_center_le_ker (hG : IsCentralElemAbelianPGroup p G) :
    Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ G) // ¬ Subgroup.center G ≤ S.repr.ρ.ker } =
      p - 1 := by
  classical
  have : Finite G := hG.finite
  obtain ⟨n, hcard, _⟩ := hG.exists_natCard_eq
  have : Finite (TauCeti.SimpleClasses (FDRep ℂ G)) := inferInstance
  let _ : Fintype (TauCeti.SimpleClasses (FDRep ℂ G)) := Fintype.ofFinite _
  have hsum := FDRep.sum_finrank_sq_simpleClasses (k := ℂ) (G := G)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (TauCeti.SimpleClasses (FDRep ℂ G)))
    (fun S ↦ Subgroup.center G ≤ S.repr.ρ.ker) (fun S ↦ Module.finrank ℂ S.repr ^ 2)
  have hsum1 : ∑ S ∈ Finset.univ.filter (fun S : TauCeti.SimpleClasses (FDRep ℂ G) ↦
      Subgroup.center G ≤ S.repr.ρ.ker), Module.finrank ℂ S.repr ^ 2 = p ^ (2 * n) := by
    have h1 : ∀ S ∈ Finset.univ.filter (fun S : TauCeti.SimpleClasses (FDRep ℂ G) ↦
        Subgroup.center G ≤ S.repr.ρ.ker), Module.finrank ℂ S.repr ^ 2 = 1 := fun S hS ↦ by
      rw [hG.finrank_eq_one_of_center_le_ker (Finset.mem_filter.mp hS).2, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hG.natCard_center_le_ker hcard]
  have hsum2 : ∑ S ∈ Finset.univ.filter (fun S : TauCeti.SimpleClasses (FDRep ℂ G) ↦
      ¬ Subgroup.center G ≤ S.repr.ρ.ker), Module.finrank ℂ S.repr ^ 2 =
      Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ G) // ¬ Subgroup.center G ≤ S.repr.ρ.ker } *
        p ^ (2 * n) := by
    have h2 : ∀ S ∈ Finset.univ.filter (fun S : TauCeti.SimpleClasses (FDRep ℂ G) ↦
        ¬ Subgroup.center G ≤ S.repr.ρ.ker), Module.finrank ℂ S.repr ^ 2 = p ^ (2 * n) :=
      fun S hS ↦ by
        rw [hG.finrank_eq_prime_pow hcard (Finset.mem_filter.mp hS).2, ← pow_mul, mul_comm n 2]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [← hsplit, hsum1, hsum2, hcard] at hsum
  have hmul : (1 + Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ G) //
      ¬ Subgroup.center G ≤ S.repr.ρ.ker }) * p ^ (2 * n) = p * p ^ (2 * n) := by
    calc (1 + Nat.card _) * p ^ (2 * n) = p ^ (2 * n) + Nat.card _ * p ^ (2 * n) := by ring
      _ = p ^ (2 * n + 1) := hsum
      _ = p * p ^ (2 * n) := by rw [pow_succ']
  have hadd := Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos (2 * n)) hmul
  omega

/-- Number of nontrivial central characters $Z(G) \to \mathbb{C}^\times$ is $p - 1$. -/
theorem natCard_nontrivialCentralChar (hG : IsCentralElemAbelianPGroup p G) :
    Nat.card { l : Subgroup.center G →* ℂˣ // l ≠ 1 } = p - 1 := by
  classical
  have : Finite G := hG.finite
  let _ : Invertible (Nat.card (Subgroup.center G) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hAb : Nat.card (Group.Abelianization (Subgroup.center G)) =
    Nat.card (Subgroup.center G) := by
    have hbot : commutator (Subgroup.center G) = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id _))
    exact Nat.card_congr
      ((QuotientGroup.quotientMulEquivOfEq hbot).trans (QuotientGroup.quotientBot)).toEquiv
  have htot : Nat.card (Subgroup.center G →* ℂˣ) = p := by
    rw [TauCeti.card_monoidHom_units_eq_card_abelianization (k := ℂ), hAb, hG.natCard_center]
  have hfin : Finite (Subgroup.center G →* ℂˣ) :=
    Nat.finite_of_card_ne_zero (htot ▸ (Fact.out : p.Prime).ne_zero)
  let _ : Fintype (Subgroup.center G →* ℂˣ) := Fintype.ofFinite _
  have hsub := Fintype.card_congr (Equiv.optionSubtypeNe (1 : Subgroup.center G →* ℂˣ))
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, htot] at hsub
  omega

private noncomputable def simpleToNontrivialCentralChar (_ : IsCentralElemAbelianPGroup p G) :
    { S : TauCeti.SimpleClasses (FDRep ℂ G) // ¬ Subgroup.center G ≤ S.repr.ρ.ker } →
      { l : Subgroup.center G →* ℂˣ // l ≠ 1 } :=
  fun S ↦ ⟨S.1.repr.centralScalarChar, mt (FDRep.centralScalarChar_eq_one_iff S.1.repr).mp S.2⟩

private lemma bijective_simpleToNontrivialCentralChar (hG : IsCentralElemAbelianPGroup p G) :
    Function.Bijective (simpleToNontrivialCentralChar hG) := by
  have : Finite G := hG.finite
  have : Finite { l : Subgroup.center G →* ℂˣ // l ≠ 1 } :=
    Nat.finite_of_card_ne_zero (by
      rw [hG.natCard_nontrivialCentralChar]
      exact (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne')
  have hinj : Function.Injective (simpleToNontrivialCentralChar hG) := fun S T h ↦
    Subtype.ext (hG.eq_of_centralScalarChar_eq S.2 T.2 (congrArg Subtype.val h))
  exact hinj.bijective_of_nat_card_le
    (by rw [hG.natCard_not_center_le_ker, hG.natCard_nontrivialCentralChar])

/-- **Central-character bijection for extended extraspecial $p$-groups**: a canonical bijection
between nontrivial central characters $\{\lambda : Z(G) \to \mathbb{C}^\times \mid \lambda \ne 1\}$
and simple complex isomorphism classes $S$ with $\neg(Z(G) \le \ker \rho_S)$. -/
noncomputable def nontrivialCentralCharEquiv (hG : IsCentralElemAbelianPGroup p G) :
    { l : Subgroup.center G →* ℂˣ // l ≠ 1 } ≃
      { S : TauCeti.SimpleClasses (FDRep ℂ G) // ¬ Subgroup.center G ≤ S.repr.ρ.ker } :=
  (Equiv.ofBijective (simpleToNontrivialCentralChar hG)
    (bijective_simpleToNontrivialCentralChar hG)).symm

/-- Inverse evaluation of `nontrivialCentralCharEquiv` recovers `FDRep.centralScalarChar`. -/
@[simp, grind =]
theorem nontrivialCentralCharEquiv_symm_apply (hG : IsCentralElemAbelianPGroup p G)
    (S : { S : TauCeti.SimpleClasses (FDRep ℂ G) // ¬ Subgroup.center G ≤ S.repr.ρ.ker }) :
    ((hG.nontrivialCentralCharEquiv.symm S : { l : Subgroup.center G →* ℂˣ // l ≠ 1 }) :
      Subgroup.center G →* ℂˣ) = S.1.repr.centralScalarChar := by
  simp [nontrivialCentralCharEquiv, simpleToNontrivialCentralChar]

/-- Forward evaluation of `nontrivialCentralCharEquiv` realizes the prescribed central scalar
character `l`. -/
@[simp, grind =]
theorem centralScalarChar_nontrivialCentralCharEquiv (hG : IsCentralElemAbelianPGroup p G)
    (l : { l : Subgroup.center G →* ℂˣ // l ≠ 1 }) :
    (hG.nontrivialCentralCharEquiv l).1.repr.centralScalarChar = l.1 :=
  congrArg Subtype.val (hG.nontrivialCentralCharEquiv.symm_apply_apply l)

/-- **Existence and uniqueness**: every nontrivial character $\lambda : Z(G) \to \mathbb{C}^\times$
arises from a unique simple complex isomorphism class $S$ with $\neg(Z(G) \le \ker \rho_S)$. -/
theorem existsUnique_simpleClass_of_centralChar_ne_one (hG : IsCentralElemAbelianPGroup p G)
    {l : Subgroup.center G →* ℂˣ} (hl : l ≠ 1) :
    ∃! S : TauCeti.SimpleClasses (FDRep ℂ G),
      ¬ Subgroup.center G ≤ S.repr.ρ.ker ∧ S.repr.centralScalarChar = l := by
  refine ⟨(hG.nontrivialCentralCharEquiv ⟨l, hl⟩).1,
    ⟨(hG.nontrivialCentralCharEquiv ⟨l, hl⟩).2,
      hG.centralScalarChar_nontrivialCentralCharEquiv ⟨l, hl⟩⟩, ?_⟩
  rintro S ⟨hS, hSl⟩
  exact hG.eq_of_centralScalarChar_eq hS (hG.nontrivialCentralCharEquiv ⟨l, hl⟩).2
    (hSl.trans (hG.centralScalarChar_nontrivialCentralCharEquiv ⟨l, hl⟩).symm)

end Classification

section TwoSpecialization

variable {G : Type*} [Group G]

/-- For $p = 2$, an extended extraspecial $2$-group of order $2^{2n+1}$ has exactly $4^n$ simple
complex isomorphism classes with $Z(G) \le \ker \rho_S$ (all of dimension $1$). -/
theorem natCard_center_le_ker_two (hG : IsCentralElemAbelianPGroup 2 G) {n : ℕ}
    (hcard : Nat.card G = 2 ^ (2 * n + 1)) :
    Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ G) // Subgroup.center G ≤ S.repr.ρ.ker } =
      4 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hG.natCard_center_le_ker hcard, pow_mul]
  norm_num

/-- For $p = 2$, an extended extraspecial $2$-group has a unique simple complex isomorphism class
$S_0$ with $\neg(Z(G) \le \ker \rho_{S_0})$. -/
theorem existsUnique_not_center_le_ker_two (hG : IsCentralElemAbelianPGroup 2 G) :
    ∃! S₀ : TauCeti.SimpleClasses (FDRep ℂ G), ¬ Subgroup.center G ≤ S₀.repr.ρ.ker := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 :
      Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ G) // ¬ Subgroup.center G ≤ S.repr.ρ.ker } =
        1 := by
    rw [hG.natCard_not_center_le_ker]
  obtain ⟨hsub, ⟨S₀⟩⟩ := Nat.card_eq_one_iff_unique.mp h1
  exact ⟨S₀.1, S₀.2, fun T hT ↦ congrArg Subtype.val (hsub.elim ⟨T, hT⟩ S₀)⟩

/-- An extended extraspecial $2$-group has a unique non-identity central element $z \in Z(G)$. -/
theorem existsUnique_ne_one_mem_center_two (hG : IsCentralElemAbelianPGroup 2 G) :
    ∃! z : G, z ∈ Subgroup.center G ∧ z ≠ 1 := by
  classical
  have hcard : Nat.card (Subgroup.center G) = 2 := hG.natCard_center
  have : Finite (Subgroup.center G) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let _ : Fintype (Subgroup.center G) := Fintype.ofFinite _
  have hsub := Fintype.card_congr (Equiv.optionSubtypeNe (1 : Subgroup.center G))
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard] at hsub
  obtain ⟨hsubZ, ⟨z₀⟩⟩ := Nat.card_eq_one_iff_unique.mp
    (by omega : Nat.card { x : Subgroup.center G // x ≠ 1 } = 1)
  refine ⟨z₀.1.1, ⟨z₀.1.2, fun h ↦ z₀.2 (Subtype.ext h)⟩, fun y ⟨hyZ, hy1⟩ ↦ ?_⟩
  exact congrArg Subtype.val
    (congrArg Subtype.val (hsubZ.elim ⟨⟨y, hyZ⟩, fun h ↦ hy1 (congrArg Subtype.val h)⟩ z₀))

/-- For $p = 2$, the unique simple complex representation $S_0$ with
$\neg(Z(G) \le \ker \rho_{S_0})$ takes value $-2^n$ at every non-identity central element. -/
theorem character_eq_neg_two_pow_of_mem_center_ne_one (hG : IsCentralElemAbelianPGroup 2 G)
    {n : ℕ} (hcard : Nat.card G = 2 ^ (2 * n + 1)) {S₀ : TauCeti.SimpleClasses (FDRep ℂ G)}
    (hS₀ : ¬ Subgroup.center G ≤ S₀.repr.ρ.ker) {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : z ≠ 1) :
    S₀.repr.character z = -(2 ^ n : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hG.natCard_center]; decide)
  let zc : Subgroup.center G := ⟨z, hz⟩
  have hzc1 : zc ≠ 1 := fun h ↦ hz1 (congrArg Subtype.val h)
  have hzc_sq : zc ^ 2 = 1 := by
    rw [← hG.natCard_center]
    exact pow_card_eq_one'
  have hgen : Subgroup.zpowers zc = ⊤ := zpowers_eq_top_of_prime_card hG.natCard_center hzc1
  have hl_ne : S₀.repr.centralScalarChar ≠ 1 :=
    mt (FDRep.centralScalarChar_eq_one_iff S₀.repr).mp hS₀
  have hlz_ne1 : S₀.repr.centralScalarChar zc ≠ 1 := fun h1 ↦ hl_ne <| by
    ext w
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen.symm ▸ Subgroup.mem_top w)
    rw [← hk, map_zpow, h1, one_zpow, MonoidHom.one_apply]
  have hlz_sq : (S₀.repr.centralScalarChar zc : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hzc_sq, map_one, Units.val_one]
  have hlz_neg1 : (S₀.repr.centralScalarChar zc : ℂ) = -1 := by
    rcases sq_eq_one_iff.mp hlz_sq with h1 | hneg1
    · exact False.elim (hlz_ne1 (Units.ext h1))
    · exact hneg1
  rw [hG.character_eq_prime_pow_mul_centralScalarChar hcard hS₀ zc, hlz_neg1, mul_neg_one]
  push_cast
  rfl

/-- For $p = 2$, the unique simple complex representation $S_0$ with
$\neg(Z(G) \le \ker \rho_{S_0})$ is faithful ($\ker \rho_{S_0} = \bot$). -/
theorem ker_eq_bot_of_not_center_le_ker_two (hG : IsCentralElemAbelianPGroup 2 G)
    {S₀ : TauCeti.SimpleClasses (FDRep ℂ G)} (hS₀ : ¬ Subgroup.center G ≤ S₀.repr.ρ.ker) :
    S₀.repr.ρ.ker = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hcard, _⟩ := hG.exists_natCard_eq
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have hchar : S₀.repr.character g = (2 ^ n : ℂ) := by
    have h1 : S₀.repr.ρ g = 1 := MonoidHom.mem_ker.mp hg
    have hdeg : S₀.repr.character g = (Module.finrank ℂ S₀.repr : ℂ) := by
      rw [← FDRep.char_one]
      simp [FDRep.character, h1]
    rw [hdeg, hG.finrank_eq_prime_pow hcard hS₀, Nat.cast_pow]
    push_cast
    rfl
  by_cases hgZ : g ∈ Subgroup.center G
  · by_contra hg1
    have hneg := hG.character_eq_neg_two_pow_of_mem_center_ne_one hcard hS₀ hgZ hg1
    have h0 : (2 : ℂ) * (2 ^ n : ℂ) = 0 := by linear_combination hchar.symm.trans hneg
    have hne : (2 : ℂ) * (2 ^ n : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
    exact hne h0
  · have h0 := hG.character_eq_zero_of_notMem_center hS₀ hgZ
    have hne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact False.elim (hne (hchar.symm.trans h0))

/-- For $p = 2$, the character of the unique simple complex representation $S_0$ with
$\neg(Z(G) \le \ker \rho_{S_0})$ is real-valued ($\chi_{S_0} = \overline{\chi_{S_0}}$). -/
theorem character_eq_star_of_not_center_le_ker_two (hG : IsCentralElemAbelianPGroup 2 G)
    {S₀ : TauCeti.SimpleClasses (FDRep ℂ G)} (hS₀ : ¬ Subgroup.center G ≤ S₀.repr.ρ.ker) :
    S₀.repr.character = star S₀.repr.character := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := hG.finite
  have : Finite (Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hG.natCard_center]; decide)
  ext g
  rw [Pi.star_apply, Complex.star_def, FDRep.conj_char S₀.repr g]
  by_cases hgZ : g ∈ Subgroup.center G
  · have hsq : (⟨g, hgZ⟩ : Subgroup.center G) ^ 2 = 1 := by
      rw [← hG.natCard_center]
      exact pow_card_eq_one'
    have hg_inv : g⁻¹ = g := inv_eq_of_mul_eq_one_right <| by
      simpa [sq] using congrArg Subtype.val hsq
    rw [hg_inv]
  · have hginv : g⁻¹ ∉ Subgroup.center G := fun h ↦ hgZ (inv_inv g ▸ inv_mem h)
    rw [hG.character_eq_zero_of_notMem_center hS₀ hgZ,
      hG.character_eq_zero_of_notMem_center hS₀ hginv]

/-- For $p = 2$, the unique simple complex representation $S_0$ with
$\neg(Z(G) \le \ker \rho_{S_0})$ is self-dual
(`Nonempty (S₀.repr ≅ FDRep.of (Representation.dual S₀.repr.ρ))`). -/
theorem nonempty_iso_dual_of_not_center_le_ker_two (hG : IsCentralElemAbelianPGroup 2 G)
    {S₀ : TauCeti.SimpleClasses (FDRep ℂ G)} (hS₀ : ¬ Subgroup.center G ≤ S₀.repr.ρ.ker) :
    Nonempty (S₀.repr ≅ FDRep.of (Representation.dual S₀.repr.ρ)) := by
  have : Finite G := hG.finite
  have hchar : S₀.repr.character = (FDRep.of (Representation.dual S₀.repr.ρ)).character := by
    have hstar := hG.character_eq_star_of_not_center_le_ker_two hS₀
    ext g
    have hsg := congrFun hstar g
    rw [Pi.star_apply, Complex.star_def, FDRep.conj_char S₀.repr g] at hsg
    rw [FDRep.character_of, Representation.char_dual]
    exact hsg
  exact FDRep.nonempty_iso_of_character_eq S₀.repr (FDRep.of (Representation.dual S₀.repr.ρ)) hchar

end TwoSpecialization

end Group.IsCentralElemAbelianPGroup

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma character_witness_two {G : Type*} [Group G]
    (hG : Group.IsCentralElemAbelianPGroup 2 G) {n : ℕ} (hcard : Nat.card G = 2 ^ (2 * n + 1))
    {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ G) // Subgroup.center G ≤ S.repr.ρ.ker } =
        4 ^ n ∧
      ∃! S₀ : TauCeti.SimpleClasses (FDRep ℂ G),
        ¬ Subgroup.center G ≤ S₀.repr.ρ.ker ∧
          Module.finrank ℂ S₀.repr = 2 ^ n ∧ S₀.repr.ρ.ker = ⊥ ∧
          Nonempty (S₀.repr ≅ FDRep.of (Representation.dual S₀.repr.ρ)) ∧
          S₀.repr.character = star S₀.repr.character ∧
          S₀.repr.character z = -(2 ^ n : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S₀, hS₀, huniq⟩ := hG.existsUnique_not_center_le_ker_two
  exact ⟨hG.natCard_center_le_ker_two hcard, S₀, ⟨hS₀, hG.finrank_eq_prime_pow hcard hS₀,
    hG.ker_eq_bot_of_not_center_le_ker_two hS₀,
    hG.nonempty_iso_dual_of_not_center_le_ker_two hS₀,
    hG.character_eq_star_of_not_center_le_ker_two hS₀,
    hG.character_eq_neg_two_pow_of_mem_center_ne_one hcard hS₀ hz hz1⟩,
    fun T hT ↦ huniq T hT.1⟩

/-- $C_2$ (`Multiplicative (ZMod 2)`) is an extended extraspecial $2$-group of order
$2^{2\cdot 0 + 1}$. -/
theorem isCentralElemAbelianPGroup_two_multiplicative_zmod_two :
    Group.IsCentralElemAbelianPGroup 2 (Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Group.isCentralElemAbelianPGroup_iff.mpr (Or.inl ⟨MulEquiv.refl _⟩)

/-- Witnessing the $n = 0, p = 2$ representation classification on `Multiplicative (ZMod 2)`. -/
theorem multiplicative_zmod_two_character_witness :
    Nat.card (Multiplicative (ZMod 2)) = 2 ^ (2 * 0 + 1) ∧
      Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ (Multiplicative (ZMod 2))) //
        Subgroup.center (Multiplicative (ZMod 2)) ≤ S.repr.ρ.ker } = 4 ^ 0 ∧
      ∃! S₀ : TauCeti.SimpleClasses (FDRep ℂ (Multiplicative (ZMod 2))),
        ¬ Subgroup.center (Multiplicative (ZMod 2)) ≤ S₀.repr.ρ.ker ∧
          Module.finrank ℂ S₀.repr = 2 ^ 0 ∧ S₀.repr.ρ.ker = ⊥ ∧
          Nonempty (S₀.repr ≅ FDRep.of (Representation.dual S₀.repr.ρ)) ∧
          S₀.repr.character = star S₀.repr.character ∧
          S₀.repr.character (Multiplicative.ofAdd (1 : ZMod 2)) = -(2 ^ 0 : ℂ) := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 ^ (2 * 0 + 1) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  have hz : Multiplicative.ofAdd (1 : ZMod 2) ∈ Subgroup.center (Multiplicative (ZMod 2)) :=
    Subgroup.center_eq_top (G := Multiplicative (ZMod 2)) ▸ Subgroup.mem_top _
  exact ⟨hcard, character_witness_two isCentralElemAbelianPGroup_two_multiplicative_zmod_two hcard
    hz (by decide)⟩

/-- `DihedralGroup 4` is an extended extraspecial $2$-group of order $2^{2\cdot 1 + 1}$. -/
theorem isCentralElemAbelianPGroup_two_dihedralGroup_four :
    Group.IsCentralElemAbelianPGroup 2 (DihedralGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Group.isCentralElemAbelianPGroup_iff.mpr
    (Or.inr ⟨inferInstance, isExtraspecialPGroup_two_dihedralGroup_four⟩)

/-- Witnessing the $n = 1, p = 2$ representation classification on `DihedralGroup 4`. -/
theorem dihedralGroup_four_character_witness :
    Nat.card (DihedralGroup 4) = 2 ^ (2 * 1 + 1) ∧
      Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ (DihedralGroup 4)) //
        Subgroup.center (DihedralGroup 4) ≤ S.repr.ρ.ker } = 4 ^ 1 ∧
      ∃! S₀ : TauCeti.SimpleClasses (FDRep ℂ (DihedralGroup 4)),
        ¬ Subgroup.center (DihedralGroup 4) ≤ S₀.repr.ρ.ker ∧
          Module.finrank ℂ S₀.repr = 2 ^ 1 ∧ S₀.repr.ρ.ker = ⊥ ∧
          Nonempty (S₀.repr ≅ FDRep.of (Representation.dual S₀.repr.ρ)) ∧
          S₀.repr.character = star S₀.repr.character ∧
          S₀.repr.character (DihedralGroup.r 2) = -(2 ^ 1 : ℂ) := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ (2 * 1 + 1) := by
    rw [DihedralGroup.nat_card]
    norm_num
  have hz : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
    rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide)]
    exact Subgroup.mem_zpowers (DihedralGroup.r 2)
  exact ⟨hcard, character_witness_two isCentralElemAbelianPGroup_two_dihedralGroup_four hcard hz
    (by decide)⟩

/-- `QuaternionGroup 2` is an extended extraspecial $2$-group of order $2^{2\cdot 1 + 1}$. -/
theorem isCentralElemAbelianPGroup_two_quaternionGroup_two :
    Group.IsCentralElemAbelianPGroup 2 (QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Group.isCentralElemAbelianPGroup_iff.mpr
    (Or.inr ⟨inferInstance, isExtraspecialPGroup_two_quaternionGroup_two⟩)

/-- Witnessing the $n = 1, p = 2$ representation classification on `QuaternionGroup 2`. -/
theorem quaternionGroup_two_character_witness :
    Nat.card (QuaternionGroup 2) = 2 ^ (2 * 1 + 1) ∧
      Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ (QuaternionGroup 2)) //
        Subgroup.center (QuaternionGroup 2) ≤ S.repr.ρ.ker } = 4 ^ 1 ∧
      ∃! S₀ : TauCeti.SimpleClasses (FDRep ℂ (QuaternionGroup 2)),
        ¬ Subgroup.center (QuaternionGroup 2) ≤ S₀.repr.ρ.ker ∧
          Module.finrank ℂ S₀.repr = 2 ^ 1 ∧ S₀.repr.ρ.ker = ⊥ ∧
          Nonempty (S₀.repr ≅ FDRep.of (Representation.dual S₀.repr.ρ)) ∧
          S₀.repr.character = star S₀.repr.character ∧
          S₀.repr.character (QuaternionGroup.a (2 : ZMod (2 * 2))) = -(2 ^ 1 : ℂ) := by
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ (2 * 1 + 1) := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    norm_num
  have hz : QuaternionGroup.a (2 : ZMod (2 * 2)) ∈ Subgroup.center (QuaternionGroup 2) :=
    Subgroup.mem_center_iff.mpr fun g ↦ by
      rcases g with i | i <;> fin_cases i <;> decide
  exact ⟨hcard, character_witness_two isCentralElemAbelianPGroup_two_quaternionGroup_two hcard hz
    (by decide)⟩

/-- `TauCeti.HeisenbergGroup (ZMod 3)` is an extended extraspecial $3$-group of order
$3^{2\cdot 1 + 1}$. -/
theorem isCentralElemAbelianPGroup_three_heisenbergGroup_zmod_three :
    Group.IsCentralElemAbelianPGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Group.isCentralElemAbelianPGroup_iff.mpr
    (Or.inr ⟨inferInstance, isExtraspecialPGroup_heisenbergGroup_zmod⟩)

/-- Witnessing the $n = 1, p = 3$ representation classification on
`TauCeti.HeisenbergGroup (ZMod 3)`. -/
theorem heisenbergGroup_zmod_three_character_witness :
    Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ^ (2 * 1 + 1) ∧
      Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ (TauCeti.HeisenbergGroup (ZMod 3))) //
        Subgroup.center (TauCeti.HeisenbergGroup (ZMod 3)) ≤ S.repr.ρ.ker } = 3 ^ (2 * 1) ∧
      Nat.card { S : TauCeti.SimpleClasses (FDRep ℂ (TauCeti.HeisenbergGroup (ZMod 3))) //
        ¬ Subgroup.center (TauCeti.HeisenbergGroup (ZMod 3)) ≤ S.repr.ρ.ker } = 3 - 1 ∧
      ∀ S : TauCeti.SimpleClasses (FDRep ℂ (TauCeti.HeisenbergGroup (ZMod 3))),
        ¬ Subgroup.center (TauCeti.HeisenbergGroup (ZMod 3)) ≤ S.repr.ρ.ker →
          Module.finrank ℂ S.repr = 3 ^ 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hG := isCentralElemAbelianPGroup_three_heisenbergGroup_zmod_three
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ^ (2 * 1 + 1) := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  exact ⟨hcard, hG.natCard_center_le_ker hcard, hG.natCard_not_center_le_ker,
    fun S hS ↦ hG.finrank_eq_prime_pow hcard hS⟩

/-- `Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)` is an extended extraspecial $2$-group of
order $2^{2\cdot 2 + 1} = 32$. -/
theorem isCentralElemAbelianPGroup_two_generalizedHeisenberg_fin_two :
    Group.IsCentralElemAbelianPGroup 2 (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Group.GeneralizedHeisenberg.isCentralElemAbelianPGroup

/-- Witnessing the $n = 2, p = 2$ representation classification on
`Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)`. -/
theorem generalizedHeisenberg_fin_two_character_witness :
    IsExtraspecialPGroup 2 (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) ∧
      Nat.card (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) = 2 ^ (2 * 2 + 1) ∧
      Nat.card { S : TauCeti.SimpleClasses
          (FDRep ℂ (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2))) //
        Subgroup.center (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) ≤ S.repr.ρ.ker } =
        4 ^ 2 ∧
      ∃! S₀ : TauCeti.SimpleClasses
          (FDRep ℂ (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2))),
        ¬ Subgroup.center (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) ≤ S₀.repr.ρ.ker ∧
          Module.finrank ℂ S₀.repr = 2 ^ 2 ∧ S₀.repr.ρ.ker = ⊥ ∧
          Nonempty (S₀.repr ≅ FDRep.of (Representation.dual S₀.repr.ρ)) ∧
          S₀.repr.character = star S₀.repr.character ∧
          S₀.repr.character ⟨0, 0, 1⟩ = -(2 ^ 2 : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE : IsExtraspecialPGroup 2 (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) :=
    Group.GeneralizedHeisenberg.isExtraspecialPGroup
  have hcard : Nat.card (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) = 2 ^ (2 * 2 + 1) := by
    rw [Group.GeneralizedHeisenberg.natCard, Module.finrank_fin_fun]
  have hz : (⟨0, 0, 1⟩ : Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) ∈
      Subgroup.center (Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) :=
    Group.GeneralizedHeisenberg.mem_center_iff.mpr ⟨rfl, rfl⟩
  have hz1 : (⟨0, 0, 1⟩ : Group.GeneralizedHeisenberg 2 (Fin 2 → ZMod 2)) ≠ 1 := fun h ↦
    one_ne_zero (congrArg Group.GeneralizedHeisenberg.scalar h)
  exact ⟨hE, hcard, character_witness_two
    isCentralElemAbelianPGroup_two_generalizedHeisenberg_fin_two hcard hz hz1⟩

end Witnesses

end
