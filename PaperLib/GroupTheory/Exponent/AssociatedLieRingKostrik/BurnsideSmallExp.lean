module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Commutator.GradedLie
import PaperLib.GroupTheory.Exponent.AbelianAttainment.ExponentBurnsideThree
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Burnside Groups of Small Exponent

This module proves the classical finiteness and exact-order theorems for the $d$-generator free
Burnside group $B(d, n) = F_d / \langle\!\langle \{w^n : w \in F_d\} \rangle\!\rangle$ directly
on the canonical Mathlib quotient presentation
`FreeGroup (Fin d) ⧸ Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin d)}` (definitionally
identical to `FreeBurnsideGroup d n` in `PaperLib.GroupTheory.AsymptoticRigidity.Defs`, which
cannot be imported here because its transitive dependency
`PaperLib.GroupTheory.ArithmeticLattice.Arithmetic` currently fails to build) under standard
Lean axioms:

1. **Levi–van der Waerden theorem for exponent $3$**: `isBoundedEngel_two_of_pow_three`,
   `natCard_freeBurnsideGroup_three` ($|B(d, 3)| = 3^{d + \binom{d}{2} + \binom{d}{3}}$),
   `freeBurnsideTwoThreeEquivHeisenberg` ($B(2, 3) \simeq \mathrm{Heis}(\mathbb{Z}/3\mathbb{Z})$),
   and `burnsideB23_orderTwentySeven_heisenberg_witness`.
2. **Sanov's finiteness theorem for exponent $4$**: `finite_freeBurnsideGroup_four` (every finitely
   generated Burnside group $B(d, 4)$ of exponent $4$ is finite).
-/

public section

namespace GroupTheory.EngelNobelingPrimeGraph

open Subgroup PaperLib.Subgroup
open scoped commutatorElement

/-! ### Section 1: Generating-Set and Span Cardinality Helpers -/

private abbrev FreeBurnsideQuot (d n : ℕ) : Type :=
  FreeGroup (Fin d) ⧸ Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin d)}

private def fbMk (d n : ℕ) : FreeGroup (Fin d) →* FreeBurnsideQuot d n :=
  QuotientGroup.mk' (Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin d)})

private lemma fbMk_surjective (d n : ℕ) : Function.Surjective (fbMk d n) :=
  QuotientGroup.mk'_surjective _

private def fbOf {d n : ℕ} (i : Fin d) : FreeBurnsideQuot d n :=
  fbMk d n (FreeGroup.of i)

private lemma fbPow_eq_one (d n : ℕ) (g : FreeBurnsideQuot d n) : g ^ n = 1 := by
  obtain ⟨w, rfl⟩ := fbMk_surjective d n g; rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (w ^ n)).mpr (Subgroup.subset_normalClosure ⟨w, rfl⟩)

private def fbLift {G : Type*} [Group G] {d n : ℕ} (f : Fin d → G)
    (hf : ∀ g : G, g ^ n = 1) : FreeBurnsideQuot d n →* G :=
  QuotientGroup.lift (Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin d)}) (FreeGroup.lift f)
    (fun _ hx ↦ Subgroup.normalClosure_le_normal
      (by rintro _ ⟨w, rfl⟩; simp [MonoidHom.mem_ker, map_pow, hf]) hx)

private lemma fbLift_of {G : Type*} [Group G] {d n : ℕ} (f : Fin d → G)
    (hf : ∀ g : G, g ^ n = 1) (i : Fin d) : fbLift f hf (fbOf (n := n) i) = f i := by
  change QuotientGroup.lift _ (FreeGroup.lift f) _ (QuotientGroup.mk (FreeGroup.of i)) = f i
  rw [QuotientGroup.lift_mk]; simp

private lemma freeBurnsideClosure_range_eq_top (d n : ℕ) :
    Subgroup.closure (Set.range (fbOf (d := d) (n := n))) = ⊤ := by
  rw [eq_top_iff]; intro g _; obtain ⟨w, rfl⟩ := fbMk_surjective d n g
  have hw : ∀ u : FreeGroup (Fin d), fbMk d n u ∈
      Subgroup.closure (Set.range (fbOf (d := d) (n := n))) := fun u ↦ by
    induction u using FreeGroup.induction_on with
    | one => simp
    | of i => exact Subgroup.subset_closure ⟨i, rfl⟩
    | inv_of i => rw [map_inv]; exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)
    | mul _ _ hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
  exact hw w

private lemma card_le_pow_of_span {A : Type*} [AddCommGroup A] {n : ℕ} [NeZero n]
    (hn : ∀ a : A, n • a = 0) {ι : Type*} [Fintype ι] (v : ι → A)
    (hspan : ∀ a : A, a ∈ AddSubgroup.closure (Set.range v)) :
    Finite A ∧ Nat.card A ≤ n ^ Fintype.card ι := by
  classical
  have hmod : ∀ (i : ι) (k : ℕ), k • v i = (k % n) • v i := fun i k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k n, add_nsmul, mul_nsmul, hn, smul_zero, zero_add]
  let f : (ι → ZMod n) →+ A :=
    { toFun := fun c ↦ ∑ i : ι, (c i).val • v i, map_zero' := by simp
      map_add' := fun c d ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_nsmul, hmod i, hmod i ((c i).val + (d i).val), Pi.add_apply, ZMod.val_add,
          Nat.mod_mod] }
  have hsurj : Function.Surjective f := fun a ↦ by
    have hle : AddSubgroup.closure (Set.range v) ≤ f.range := by
      rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single (M := fun _ ↦ ZMod n) i (1 : ZMod n), ?_⟩
      change ∑ j : ι, (Pi.single (M := fun _ ↦ ZMod n) i (1 : ZMod n) j).val • v j = v i
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, ← Nat.cast_one (R := ZMod n), ZMod.val_natCast, ← hmod i 1,
          one_nsmul]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact hle (hspan a)
  refine ⟨Finite.of_surjective f hsurj, ?_⟩
  have hle := Nat.card_le_card_of_surjective f hsurj
  rwa [Nat.card_eq_fintype_card (α := ι → ZMod n), Fintype.card_fun, ZMod.card] at hle

/-! ### Section 2: General Filtration Cardinality Helpers -/

private noncomputable def groupEquivQuotProd {G : Type*} [Group G] (K : Subgroup G) :
    G ≃ (G ⧸ K) × K where
  toFun g := (QuotientGroup.mk g, ⟨(Quotient.out (QuotientGroup.mk (s := K) g))⁻¹ * g,
    (QuotientGroup.eq).mp (QuotientGroup.out_eq' _)⟩)
  invFun p := Quotient.out p.1 * p.2.1
  left_inv g := by simp
  right_inv := fun ⟨q, ⟨k, hk⟩⟩ ↦ by
    have hq : QuotientGroup.mk (s := K) (Quotient.out q * k) = q :=
      (QuotientGroup.eq.mpr (by simpa [mul_assoc] using hk)).trans (QuotientGroup.out_eq' q)
    refine Prod.ext hq ?_; ext; simp [hq]

private lemma natCard_eq_prod_gradedPiece {G : Type*} [Group G] {F : ℕ → Subgroup G}
    (hF : IsStronglyCentralFiltration F) (N : ℕ) (hbot : F N = ⊥)
    (hfin : ∀ m < N, Finite (hF.GradedPiece m)) :
    Finite G ∧ Nat.card G = ∏ m ∈ Finset.range N, Nat.card (hF.GradedPiece m) := by
  have hstep : ∀ k ≤ N, Finite (F (N - k)) ∧
      Nat.card (F (N - k)) = ∏ m ∈ Finset.Ico (N - k) N, Nat.card (hF.GradedPiece m) := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, hbot]
      have : Unique (⊥ : Subgroup G) := inferInstance; exact ⟨inferInstance, Nat.card_unique⟩
    | succ k ih =>
      have hsub : N - (k + 1) + 1 = N - k := by omega
      obtain ⟨hfin_next, hcard_next⟩ := ih (Nat.le_of_succ_le hk)
      let m := N - (k + 1)
      have _ : Finite (hF.GradedPiece m) := hfin m (by omega)
      have _ : ((F (m + 1)).subgroupOf (F m)).Normal := hF.normal_subgroupOf_succ m
      have eQuot : (↥(F m) ⧸ (F (m + 1)).subgroupOf (F m)) ≃ hF.GradedPiece m := Additive.ofMul
      have eSub : ↥((F (m + 1)).subgroupOf (F m)) ≃ ↥(F (m + 1)) :=
        (Subgroup.subgroupOfEquivOfLe (hF.2.1 (Nat.le_succ m))).toEquiv
      have _ : Finite ↥(F (m + 1)) := by rw [hsub]; exact hfin_next
      have _ : Finite ↥((F (m + 1)).subgroupOf (F m)) := Finite.of_equiv _ eSub.symm
      have _ : Finite (↥(F m) ⧸ (F (m + 1)).subgroupOf (F m)) := Finite.of_equiv _ eQuot.symm
      have eProd := groupEquivQuotProd ((F (m + 1)).subgroupOf (F m))
      refine ⟨Finite.of_equiv _ eProd.symm, ?_⟩
      rw [Nat.card_congr eProd, Nat.card_prod, Nat.card_congr eQuot, Nat.card_congr eSub, hsub,
        hcard_next, show Finset.Ico m N = insert m (Finset.Ico (m + 1) N) by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), hsub]
  obtain ⟨hfin0, hcard0⟩ := hstep N le_rfl
  rw [Nat.sub_self, hF.1] at hfin0 hcard0
  have eTop : G ≃ ↥(⊤ : Subgroup G) := Subgroup.topEquiv.symm.toEquiv
  exact ⟨Finite.of_equiv _ eTop.symm, by rw [Nat.card_congr eTop, hcard0, Finset.range_eq_Ico]⟩

private lemma gradedPiece_span_succ {G : Type*} [Group G] (m : ℕ)
    {S : Set ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m)}
    {T : Set ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece 0)}
    (hS : AddSubgroup.closure S = ⊤) (hT : AddSubgroup.closure T = ⊤) :
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
    AddSubgroup.closure {w | ∃ u ∈ S, ∃ v ∈ T, w = hF.gradedBracketBilin m 0 u v} = ⊤ := by
  intro hF
  set B := AddSubgroup.closure {w | ∃ u ∈ S, ∃ v ∈ T, w = hF.gradedBracketBilin m 0 u v}
  have hbilin : ∀ u : hF.GradedPiece m, ∀ v : hF.GradedPiece 0,
      hF.gradedBracketBilin m 0 u v ∈ B := fun u v ↦ by
    have hu : u ∈ AddSubgroup.closure S := by rw [hS]; trivial
    have hv : v ∈ AddSubgroup.closure T := by rw [hT]; trivial
    induction hu using AddSubgroup.closure_induction with
    | mem x hx =>
      induction hv using AddSubgroup.closure_induction with
      | mem y hy => exact AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩
      | zero => rw [map_zero]; exact B.zero_mem
      | add _ _ _ _ ih1 ih2 => rw [map_add]; exact B.add_mem ih1 ih2
      | neg _ _ ih => rw [map_neg]; exact B.neg_mem ih
    | zero => rw [map_zero, LinearMap.zero_apply]; exact B.zero_mem
    | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply]; exact B.add_mem ih1 ih2
    | neg _ _ ih => rw [map_neg, LinearMap.neg_apply]; exact B.neg_mem ih
  have hrec : ∀ z ∈ Subgroup.closure
      {z : G | ∃ a ∈ (⊤ : Subgroup G).lowerCentralSeries m,
        ∃ b ∈ (⊤ : Subgroup G), ⁅a, b⁆ = z},
      ∀ (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries (m + 1)),
      hF.gradedSymbol (m + 1) ⟨z, hz⟩ ∈ B := fun z hz ↦ by
    induction hz using Subgroup.closure_induction with
    | mem _ hz =>
      rcases hz with ⟨a, ha, b, hb, rfl⟩; intro hmem
      have hsym := hF.gradedBracketBilin_gradedSymbol m 0 ⟨a, ha⟩ ⟨b, hb⟩
      have hcongr : hF.gradedPieceCongr (show m + 0 + 1 = m + 1 by omega)
          (hF.gradedBracketBilin m 0 (hF.gradedSymbol m ⟨a, ha⟩) (hF.gradedSymbol 0 ⟨b, hb⟩)) =
          hF.gradedSymbol (m + 1) ⟨⁅a, b⁆, hmem⟩ := by rw [hsym, hF.gradedPieceCongr_gradedSymbol]
      have hsimp : hF.gradedPieceCongr (show m + 0 + 1 = m + 1 by omega) = LinearEquiv.refl ℤ _ :=
        by ext u; exact hF.gradedPieceCongr_rfl (m + 1) u
      rw [← hcongr, hsimp, LinearEquiv.refl_apply]; exact hbilin _ _
    | one => intro _; exact (hF.gradedSymbol_one (m + 1)).symm ▸ B.zero_mem
    | mul x y hx hy ihx ihy =>
      intro hxy
      have hx' : x ∈ (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]; exact hx
      have hy' : y ∈ (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]; exact hy
      rw [show (⟨x * y, hxy⟩ : ↥((⊤ : Subgroup G).lowerCentralSeries (m + 1))) =
        ⟨x, hx'⟩ * ⟨y, hy'⟩ from rfl, hF.gradedSymbol_mul]; exact B.add_mem (ihx hx') (ihy hy')
    | inv x hx ihx =>
      intro hxi
      have hx' : x ∈ (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]; exact hx
      rw [show (⟨x⁻¹, hxi⟩ : ↥((⊤ : Subgroup G).lowerCentralSeries (m + 1))) =
        (⟨x, hx'⟩)⁻¹ from rfl, hF.gradedSymbol_inv]; exact B.neg_mem (ihx hx')
  rw [eq_top_iff]; intro w _; obtain ⟨⟨g, hg⟩, rfl⟩ := hF.gradedSymbol_surjective (m + 1) w
  exact hrec g (by rw [← Subgroup.commutator_def, ← Subgroup.lowerCentralSeries_succ]; exact hg) hg

private lemma burnside_span0 (d n : ℕ) :
    let G := FreeBurnsideQuot d n
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
    AddSubgroup.closure (Set.range fun i : Fin d ↦
      hF.gradedSymbol 0 ⟨fbOf (d := d) (n := n) i, trivial⟩) = ⊤ := by
  intro G hF
  set B := AddSubgroup.closure (Set.range fun i : Fin d ↦
    hF.gradedSymbol 0 ⟨fbOf (d := d) (n := n) i, trivial⟩)
  have hrec : ∀ g ∈ Subgroup.closure (Set.range (fbOf (d := d) (n := n))),
      hF.gradedSymbol 0 ⟨g, trivial⟩ ∈ B := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem _ hz => rcases hz with ⟨i, rfl⟩; exact AddSubgroup.subset_closure ⟨i, rfl⟩
    | one => exact (hF.gradedSymbol_one 0).symm ▸ B.zero_mem
    | mul a b _ _ iha ihb =>
      rw [show (⟨a * b, trivial⟩ : ↥((⊤ : Subgroup G).lowerCentralSeries 0)) =
        ⟨a, trivial⟩ * ⟨b, trivial⟩ from rfl, hF.gradedSymbol_mul]; exact B.add_mem iha ihb
    | inv a _ iha =>
      rw [show (⟨a⁻¹, trivial⟩ : ↥((⊤ : Subgroup G).lowerCentralSeries 0)) =
        (⟨a, trivial⟩)⁻¹ from rfl, hF.gradedSymbol_inv]; exact B.neg_mem iha
  rw [eq_top_iff]; intro u _; obtain ⟨⟨g, _⟩, rfl⟩ := hF.gradedSymbol_surjective 0 u
  exact hrec g (by rw [freeBurnsideClosure_range_eq_top]; trivial)

/-! ### Section 3: Levi–van der Waerden Theorem for Exponent 3 -/

private lemma comm_inv {G : Type*} [Group G] (a b : G) : ⁅a, b⁆⁻¹ = ⁅b, a⁆ := by
  simp only [commutatorElement_def]; group

private lemma comm_mem_subgroup {G : Type*} [Group G] (H : Subgroup G) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : ⁅a, b⁆ ∈ H := by
  rw [commutatorElement_def]; exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha))
    (H.inv_mem hb)

private lemma pow_three_commutator_inv_left {G : Type*} [Group G] (h3 : ∀ g : G, g ^ 3 = 1)
    (a b : G) : ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
  have hc : Commute a (b * a * b⁻¹) :=
    GroupTheory.ExponentSpectrumSpan.burnsideExponentThree_commute_conj h3 a b
  have hc' : a * (b * a⁻¹ * b⁻¹) = (b * a⁻¹ * b⁻¹) * a := by
    calc a * (b * a⁻¹ * b⁻¹) = a * (b * a * b⁻¹)⁻¹ := by group
      _ = (b * a * b⁻¹)⁻¹ * a := hc.inv_right.eq
      _ = (b * a⁻¹ * b⁻¹) * a := by group
  refine eq_inv_of_mul_eq_one_right ?_; simp only [commutatorElement_def, inv_inv]
  calc a * b * a⁻¹ * b⁻¹ * (a⁻¹ * b * a * b⁻¹)
      = (a * (b * a⁻¹ * b⁻¹)) * (a⁻¹ * (b * a * b⁻¹)) := by group
    _ = ((b * a⁻¹ * b⁻¹) * a) * (a⁻¹ * (b * a * b⁻¹)) := by rw [hc']
    _ = 1 := by group

/-- **Levi–van der Waerden structural theorem for groups of exponent 3**: every group of exponent 3
is 2-Engel, has cyclically symmetric central triple commutators, and is nilpotent of class at most
3 (`(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥`). -/
theorem isBoundedEngel_two_of_pow_three {G : Type*} [Group G] (h3 : ∀ g : G, g ^ 3 = 1) :
    (∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) ∧
    (∀ x y z : G, ⁅⁅x, y⁆, z⁆ = ⁅⁅y, z⁆, x⁆) ∧
    (∀ x y z : G, ⁅⁅x, y⁆, z⁆ ∈ Subgroup.center G) ∧
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ :=
  ⟨GroupTheory.ExponentSpectrumSpan.burnsideExponentThree_twoEngel_right h3,
   GroupTheory.ExponentSpectrumSpan.burnsideExponentThree_commutator_rotate h3,
   GroupTheory.ExponentSpectrumSpan.burnsideExponentThree_tripleCommutator_mem_center h3,
   GroupTheory.ExponentSpectrumSpan.burnsideExponentThree_lowerCentralSeries_three_eq_bot h3⟩

private lemma card_fin_pairs_lt (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d.choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e : {p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2} ≃
        {p : Fin d × Fin d // p.1 < p.2} ⊕ Fin d :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : j.val < d then Sum.inl ⟨(⟨i.val, lt_trans hij hj⟩, ⟨j.val, hj⟩), hij⟩
          else Sum.inr ⟨i.val, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last d), i.isLt⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases hj : j.val < d
          · simp [hj]
          · simp [show j = Fin.last d from Fin.ext (by have := j.isLt; simp [Fin.last]; omega)]
        right_inv := fun s ↦ by cases s <;> simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

private lemma card_fin_triples_lt (d : ℕ) :
    Fintype.card {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} = d.choose 3 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e : {t : Fin (d + 1) × Fin (d + 1) × Fin (d + 1) // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ≃
        {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ⊕
          {p : Fin d × Fin d // p.1 < p.2} :=
      { toFun := fun ⟨⟨i, j, k⟩, hij, hjk⟩ ↦
          if hk : k.val < d then
            Sum.inl ⟨(⟨i.val, lt_trans (lt_trans hij hjk) hk⟩, ⟨j.val, lt_trans hjk hk⟩,
              ⟨k.val, hk⟩), hij, hjk⟩
          else Sum.inr ⟨(⟨i.val, lt_of_lt_of_le (lt_trans hij hjk) (Nat.le_of_lt_succ k.isLt)⟩,
            ⟨j.val, lt_of_lt_of_le hjk (Nat.le_of_lt_succ k.isLt)⟩), hij⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨i, j, k⟩, hij, hjk⟩ => ⟨(i.castSucc, j.castSucc, k.castSucc), hij, hjk⟩
          | Sum.inr ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc, Fin.last d), hij, j.isLt⟩
        left_inv := fun ⟨⟨i, j, k⟩, hij, hjk⟩ ↦ by
          by_cases hk : k.val < d
          · simp [hk]
          · simp [show k = Fin.last d from Fin.ext (by have := k.isLt; simp [Fin.last]; omega)]
        right_inv := fun s ↦ by cases s <;> simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, card_fin_pairs_lt, Nat.choose_succ_succ,
      add_comm]

private lemma graded_swap_zero {G : Type*} [Group G] :
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
    ∀ u v : hF.GradedPiece 0, hF.gradedBracketBilin 0 0 u v = -hF.gradedBracketBilin 0 0 v u := by
  intro hF u v
  have hsw := hF.gradedBracketBilin_swap 0 0 v u
  have h0 : hF.gradedPieceCongr (show 0 + 0 + 1 = 0 + 0 + 1 from rfl) = LinearEquiv.refl ℤ _ := by
    ext w; exact hF.gradedPieceCongr_rfl 1 w
  rw [h0, LinearEquiv.refl_apply] at hsw; exact hsw

private lemma burnsideThree_span1 (d : ℕ) :
    let G := FreeBurnsideQuot d 3
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
    AddSubgroup.closure (Set.range fun p : {p : Fin d × Fin d // p.1 < p.2} ↦
      hF.gradedSymbol 1 ⟨⁅fbOf (d := d) (n := 3) p.1.1, fbOf (d := d) (n := 3) p.1.2⁆,
        hF.commutatorElement_mem_add_one (m := 0) (n := 0) trivial trivial⟩) = ⊤ := by
  intro G hF
  let x : Fin d → hF.GradedPiece 0 := fun i ↦
    hF.gradedSymbol 0 ⟨fbOf (d := d) (n := 3) i, trivial⟩
  have h1 := gradedPiece_span_succ (G := G) 0 (burnside_span0 d 3) (burnside_span0 d 3)
  rw [eq_top_iff]; intro u _
  have hu : u ∈ AddSubgroup.closure
      {w | ∃ a ∈ Set.range x, ∃ b ∈ Set.range x, w = hF.gradedBracketBilin 0 0 a b} := by
    rw [h1]; trivial
  refine (show AddSubgroup.closure
      {w | ∃ a ∈ Set.range x, ∃ b ∈ Set.range x, w = hF.gradedBracketBilin 0 0 a b} ≤ _ by
    rw [AddSubgroup.closure_le]; rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hF.gradedBracketBilin_gradedSymbol 0 0 ⟨fbOf (d := d) (n := 3) i, trivial⟩
        ⟨fbOf (d := d) (n := 3) j, trivial⟩]
      exact AddSubgroup.subset_closure ⟨⟨(i, j), hij⟩, rfl⟩
    · rw [hF.gradedBracketBilin_self]; exact AddSubgroup.zero_mem _
    · rw [graded_swap_zero (x i) (x j), hF.gradedBracketBilin_gradedSymbol 0 0
        ⟨fbOf (d := d) (n := 3) j, trivial⟩ ⟨fbOf (d := d) (n := 3) i, trivial⟩]
      exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨⟨(j, i), hji⟩, rfl⟩)) hu

private lemma burnsideThree_span2 (d : ℕ) :
    let G := FreeBurnsideQuot d 3
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
    AddSubgroup.closure (Set.range
      fun t : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ↦
        hF.gradedSymbol 2 ⟨⁅⁅fbOf (d := d) (n := 3) t.1.1,
          fbOf (d := d) (n := 3) t.1.2.1⁆, fbOf (d := d) (n := 3) t.1.2.2⁆,
          hF.commutatorElement_mem_add_one (m := 1) (n := 0)
            (hF.commutatorElement_mem_add_one (m := 0) (n := 0) trivial trivial) trivial⟩) = ⊤ := by
  intro G hF
  have h3 := fbPow_eq_one d 3
  obtain ⟨heng, hcyc, _, _⟩ := isBoundedEngel_two_of_pow_three h3
  let x : Fin d → hF.GradedPiece 0 := fun i ↦
    hF.gradedSymbol 0 ⟨fbOf (d := d) (n := 3) i, trivial⟩
  let y : {p : Fin d × Fin d // p.1 < p.2} → hF.GradedPiece 1 := fun p ↦
    hF.gradedSymbol 1 ⟨⁅fbOf (d := d) (n := 3) p.1.1, fbOf (d := d) (n := 3) p.1.2⁆,
      hF.commutatorElement_mem_add_one (m := 0) (n := 0) trivial trivial⟩
  let z3 : Fin d → Fin d → Fin d → hF.GradedPiece 2 := fun i j k ↦
    hF.gradedSymbol 2 ⟨⁅⁅fbOf (d := d) (n := 3) i, fbOf (d := d) (n := 3) j⁆,
      fbOf (d := d) (n := 3) k⁆,
      hF.commutatorElement_mem_add_one (m := 1) (n := 0)
        (hF.commutatorElement_mem_add_one (m := 0) (n := 0) trivial trivial) trivial⟩
  have hsym : ∀ i j k : Fin d, z3 i j k = z3 j k i := fun i j k ↦
    congrArg (hF.gradedSymbol 2) (Subtype.ext (hcyc _ _ _))
  have hzero : ∀ i j : Fin d, z3 i j j = 0 := fun i j ↦ by
    rw [hF.gradedSymbol_eq_zero_iff]
    change ⁅⁅fbOf (d := d) (n := 3) i, fbOf (d := d) (n := 3) j⁆, fbOf (d := d) (n := 3) j⁆ ∈ _
    rw [heng]; exact Subgroup.one_mem _
  have hswap : ∀ i j k : Fin d, z3 i j k = -z3 j i k := fun i j k ↦ by
    rw [← hF.gradedSymbol_inv]; refine congrArg (hF.gradedSymbol 2) (Subtype.ext ?_)
    change ⁅⁅fbOf (d := d) (n := 3) i, fbOf (d := d) (n := 3) j⁆, fbOf (d := d) (n := 3) k⁆ =
      ⁅⁅fbOf (d := d) (n := 3) j, fbOf (d := d) (n := 3) i⁆, fbOf (d := d) (n := 3) k⁆⁻¹
    rw [← pow_three_commutator_inv_left h3, comm_inv]
  have h2 := gradedPiece_span_succ (G := G) 1 (burnsideThree_span1 d) (burnside_span0 d 3)
  rw [eq_top_iff]; intro u _
  have hu : u ∈ AddSubgroup.closure
      {w | ∃ a ∈ Set.range y, ∃ b ∈ Set.range x, w = hF.gradedBracketBilin 1 0 a b} := by
    rw [h2]; trivial
  refine (show AddSubgroup.closure
      {w | ∃ a ∈ Set.range y, ∃ b ∈ Set.range x, w = hF.gradedBracketBilin 1 0 a b} ≤ _ by
    rw [AddSubgroup.closure_le]; rintro _ ⟨_, ⟨⟨⟨i, j⟩, hij⟩, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    rw [hF.gradedBracketBilin_gradedSymbol 1 0
      ⟨⁅fbOf (d := d) (n := 3) i, fbOf (d := d) (n := 3) j⁆,
        hF.commutatorElement_mem_add_one (m := 0) (n := 0) trivial trivial⟩
      ⟨fbOf (d := d) (n := 3) k, trivial⟩]
    change z3 i j k ∈ _
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact AddSubgroup.subset_closure ⟨⟨(i, j, k), hij, hjk⟩, rfl⟩
    · rw [hzero]; exact AddSubgroup.zero_mem _
    · rcases lt_trichotomy i k with hik | rfl | hki
      · rw [hsym i j k, hswap j k i, ← hsym i k j]
        exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨⟨(i, k, j), hik, hkj⟩, rfl⟩)
      · rw [hsym i j i, hzero]; exact AddSubgroup.zero_mem _
      · rw [hsym i j k, hsym j k i]
        exact AddSubgroup.subset_closure ⟨⟨(k, i, j), hki, hij⟩, rfl⟩) hu

private lemma natCard_burnsideGroup_three_le (d : ℕ) :
    Finite (FreeBurnsideQuot d 3) ∧
      Nat.card (FreeBurnsideQuot d 3) ≤ 3 ^ (d + d.choose 2 + d.choose 3) := by
  let G := FreeBurnsideQuot d 3
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  obtain ⟨_, _, _, hbot⟩ := isBoundedEngel_two_of_pow_three (fbPow_eq_one d 3)
  have htor : ∀ (m : ℕ) (u : hF.GradedPiece m), 3 • u = 0 := fun m u ↦ by
    obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u
    rw [← hF.gradedSymbol_pow, hF.gradedSymbol_eq_zero_iff]
    rw [show (x ^ 3 : ↥((⊤ : Subgroup G).lowerCentralSeries m)) = 1 from
      Subtype.ext (fbPow_eq_one d 3 _)]
    exact Subgroup.one_mem _
  obtain ⟨hfin0, hcard0⟩ := card_le_pow_of_span (htor 0) _
    fun a ↦ by rw [burnside_span0 d 3]; trivial
  rw [Fintype.card_fin] at hcard0
  obtain ⟨hfin1, hcard1⟩ := card_le_pow_of_span (htor 1) _
    fun a ↦ by rw [burnsideThree_span1 d]; trivial
  rw [card_fin_pairs_lt] at hcard1
  obtain ⟨hfin2, hcard2⟩ := card_le_pow_of_span (htor 2) _
    fun a ↦ by rw [burnsideThree_span2 d]; trivial
  rw [card_fin_triples_lt] at hcard2
  obtain ⟨hfinG, hprod⟩ := natCard_eq_prod_gradedPiece hF 3 hbot fun m hm ↦ by
    interval_cases m <;> assumption
  refine ⟨hfinG, ?_⟩
  rw [hprod, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul hcard0 hcard1) hcard2

private structure BurnsideThreeModel (d : ℕ) where
  a : Fin d → ZMod 3
  b : {p : Fin d × Fin d // p.1 < p.2} → ZMod 3
  c : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} → ZMod 3

private lemma BurnsideThreeModel.ext {d : ℕ} {u v : BurnsideThreeModel d}
    (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨ha, hb, hc⟩

private def BurnsideThreeModel.mul {d : ℕ} (u v : BurnsideThreeModel d) : BurnsideThreeModel d where
  a i := u.a i + v.a i
  b p := u.b p + v.b p + u.a p.1.2 * v.a p.1.1
  c t :=
    let i := t.1.1; let j := t.1.2.1; let k := t.1.2.2
    let hij := t.2.1; let hjk := t.2.2; let hik := lt_trans hij hjk
    u.c t + v.c t +
      (u.b ⟨(j, k), hjk⟩ * v.a i - u.b ⟨(i, k), hik⟩ * v.a j + u.b ⟨(i, j), hij⟩ * v.a k) +
      u.a j * v.a i * (u.a k + v.a k) - u.a k * v.a i * v.a j

private lemma zmod3_three : (3 : ZMod 3) = 0 := rfl

private local instance instGroupBurnsideThreeModel (d : ℕ) : Group (BurnsideThreeModel d) where
  mul := BurnsideThreeModel.mul; one := ⟨0, 0, 0⟩; inv u := BurnsideThreeModel.mul u u
  mul_assoc u v w := by
    apply BurnsideThreeModel.ext
    · ext i; change u.a i + v.a i + w.a i = u.a i + (v.a i + w.a i); ring
    · ext p; change (u.b p + v.b p + u.a p.1.2 * v.a p.1.1) + w.b p +
        (u.a p.1.2 + v.a p.1.2) * w.a p.1.1 =
        u.b p + (v.b p + w.b p + v.a p.1.2 * w.a p.1.1) + u.a p.1.2 * (v.a p.1.1 + w.a p.1.1); ring
    · ext ⟨⟨i, j, k⟩, hij, hjk⟩
      change (BurnsideThreeModel.mul (BurnsideThreeModel.mul u v) w).c ⟨(i, j, k), hij, hjk⟩ =
        (BurnsideThreeModel.mul u (BurnsideThreeModel.mul v w)).c ⟨(i, j, k), hij, hjk⟩
      dsimp only [BurnsideThreeModel.mul]; linear_combination (u.a k * v.a j * w.a i) * zmod3_three
  one_mul u := by
    apply BurnsideThreeModel.ext
    · ext i; change 0 + u.a i = u.a i; ring
    · ext p; change 0 + u.b p + 0 * u.a p.1.1 = u.b p; ring
    · ext t; change 0 + u.c t + (0 * _ - 0 * _ + 0 * _) + 0 * _ * _ - 0 * _ * _ = u.c t; ring
  mul_one u := by
    apply BurnsideThreeModel.ext
    · ext i; change u.a i + 0 = u.a i; ring
    · ext p; change u.b p + 0 + u.a p.1.2 * 0 = u.b p; ring
    · ext t; change u.c t + 0 + (_ * 0 - _ * 0 + _ * 0) + _ * 0 * _ - _ * 0 * 0 = u.c t; ring
  inv_mul_cancel u := by
    apply BurnsideThreeModel.ext
    · ext i; change (u.a i + u.a i) + u.a i = 0; linear_combination u.a i * zmod3_three
    · ext p; change (u.b p + u.b p + u.a p.1.2 * u.a p.1.1) + u.b p +
        (u.a p.1.2 + u.a p.1.2) * u.a p.1.1 = 0
      linear_combination (u.b p + u.a p.1.2 * u.a p.1.1) * zmod3_three
    · ext ⟨⟨i, j, k⟩, hij, hjk⟩
      change (BurnsideThreeModel.mul (BurnsideThreeModel.mul u u) u).c ⟨(i, j, k), hij, hjk⟩ = 0
      dsimp only [BurnsideThreeModel.mul]
      linear_combination (u.c ⟨(i, j, k), hij, hjk⟩ +
        u.b ⟨(j, k), hjk⟩ * u.a i - u.b ⟨(i, k), lt_trans hij hjk⟩ * u.a j +
        u.b ⟨(i, j), hij⟩ * u.a k + 2 * u.a i * u.a j * u.a k) * zmod3_three

private lemma btm_pow_three {d : ℕ} (u : BurnsideThreeModel d) : u ^ 3 = 1 := by
  have : u ^ 3 = u⁻¹ * u := by rw [pow_succ, pow_succ, pow_one]; rfl
  rw [this, inv_mul_cancel]

private lemma btm_one_a {d : ℕ} (i : Fin d) : (1 : BurnsideThreeModel d).a i = 0 := rfl

private lemma btm_one_b {d : ℕ} (p : {p : Fin d × Fin d // p.1 < p.2}) :
    (1 : BurnsideThreeModel d).b p = 0 := rfl

private lemma btm_one_c {d : ℕ}
    (t : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) :
    (1 : BurnsideThreeModel d).c t = 0 := rfl

private lemma btm_mul_a {d : ℕ} (u v : BurnsideThreeModel d) (i : Fin d) :
    (u * v).a i = u.a i + v.a i := rfl

private lemma btm_mul_b {d : ℕ} (u v : BurnsideThreeModel d)
    (p : {p : Fin d × Fin d // p.1 < p.2}) :
    (u * v).b p = u.b p + v.b p + u.a p.1.2 * v.a p.1.1 := rfl

private lemma btm_mul_c {d : ℕ} (u v : BurnsideThreeModel d)
    (t : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) :
    (u * v).c t = u.c t + v.c t +
      (u.b ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ * v.a t.1.1 -
       u.b ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩ * v.a t.1.2.1 +
       u.b ⟨(t.1.1, t.1.2.1), t.2.1⟩ * v.a t.1.2.2) +
      u.a t.1.2.1 * v.a t.1.1 * (u.a t.1.2.2 + v.a t.1.2.2) -
      u.a t.1.2.2 * v.a t.1.1 * v.a t.1.2.1 := rfl

private lemma single_mul_ne {d : ℕ} {i a b : Fin d} (hab : a ≠ b) (c₁ c₂ : ZMod 3) :
    Pi.single (M := fun _ ↦ ZMod 3) i c₁ a * Pi.single (M := fun _ ↦ ZMod 3) i c₂ b = 0 := by
  by_cases ha : a = i
  · subst ha; simp [Pi.single_eq_of_ne hab.symm]
  · simp [Pi.single_eq_of_ne ha]

private lemma single_pair_mul {d : ℕ} {p q : {p : Fin d × Fin d // p.1 < p.2}} {k r : Fin d}
    (h : r = k → q ≠ p) (c₁ c₂ : ZMod 3) :
    Pi.single (M := fun _ ↦ ZMod 3) p c₁ q * Pi.single (M := fun _ ↦ ZMod 3) k c₂ r = 0 := by
  by_cases hr : r = k
  · simp [Pi.single_eq_of_ne (h hr)]
  · simp [Pi.single_eq_of_ne hr]

private lemma btm_gen_pow {d : ℕ} (i : Fin d) (k : ℕ) :
    (⟨Pi.single (M := fun _ ↦ ZMod 3) i 1, 0, 0⟩ : BurnsideThreeModel d) ^ k =
      ⟨Pi.single (M := fun _ ↦ ZMod 3) i (k : ZMod 3), 0, 0⟩ := by
  induction k with
  | zero => apply BurnsideThreeModel.ext <;> ext _ <;> simp [btm_one_a, btm_one_b, btm_one_c]
  | succ k ih =>
    rw [pow_succ, ih]; apply BurnsideThreeModel.ext
    · ext j; rw [btm_mul_a]; simp only [Pi.single_apply]; split_ifs <;> simp
    · ext ⟨⟨r, s⟩, hrs⟩; rw [btm_mul_b]; simp only [Pi.zero_apply, zero_add]
      exact single_mul_ne (ne_of_gt hrs) _ _
    · ext ⟨⟨r, s, t⟩, hrs, hst⟩; rw [btm_mul_c]; simp only [Pi.zero_apply]
      rw [single_mul_ne (ne_of_gt hrs) _ _, single_mul_ne (ne_of_gt (lt_trans hrs hst)) _ _]; ring

private lemma btm_comm2 {d : ℕ} (p : {p : Fin d × Fin d // p.1 < p.2}) :
    ⁅(⟨Pi.single (M := fun _ ↦ ZMod 3) p.1.1 1, 0, 0⟩ : BurnsideThreeModel d),
      (⟨Pi.single (M := fun _ ↦ ZMod 3) p.1.2 1, 0, 0⟩ : BurnsideThreeModel d)⁆ =
      ⟨0, Pi.single (M := fun _ ↦ ZMod 3) p 2, 0⟩ := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  set p0 : {p : Fin d × Fin d // p.1 < p.2} := ⟨(i, j), hij⟩
  set gi : BurnsideThreeModel d := ⟨Pi.single (M := fun _ ↦ ZMod 3) i 1, 0, 0⟩
  set gj : BurnsideThreeModel d := ⟨Pi.single (M := fun _ ↦ ZMod 3) j 1, 0, 0⟩
  refine mul_right_cancel (b := gj * gi) ?_
  rw [show ⁅gi, gj⁆ * (gj * gi) = gi * gj by simp only [commutatorElement_def]; group]
  symm; apply BurnsideThreeModel.ext
  · ext r; simp only [btm_mul_a, gi, gj, Pi.zero_apply]; ring
  · ext ⟨⟨r, s⟩, hrs⟩
    simp only [btm_mul_b, btm_mul_a, gi, gj, Pi.zero_apply]
    by_cases hp : (⟨(r, s), hrs⟩ : {p : Fin d × Fin d // p.1 < p.2}) = p0
    · rcases Prod.mk.inj (Subtype.mk.inj hp) with ⟨rfl, rfl⟩
      simp only [p0, Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hij),
        Pi.single_eq_of_ne (ne_of_gt hij), zero_add, add_zero, mul_zero, mul_one]; decide
    · rw [Pi.single_eq_of_ne hp]
      have h1' : Pi.single (M := fun _ ↦ ZMod 3) j 1 s * Pi.single (M := fun _ ↦ ZMod 3) i 1 r =
          0 := by
        by_cases hr : r = i
        · subst hr; simp [Pi.single_eq_of_ne (show s ≠ j from fun hs ↦ hp (by subst hs; rfl))]
        · simp [Pi.single_eq_of_ne hr]
      have h2' : Pi.single (M := fun _ ↦ ZMod 3) i 1 s * Pi.single (M := fun _ ↦ ZMod 3) j 1 r =
          0 := by
        by_cases hr : r = j
        · subst hr; simp [Pi.single_eq_of_ne (ne_of_gt (lt_trans hij hrs))]
        · simp [Pi.single_eq_of_ne hr]
      rw [h1', h2']; ring
  · ext ⟨⟨r, s, t⟩, hrs, hst⟩
    have hrt : r < t := lt_trans hrs hst
    simp only [btm_mul_c, btm_mul_a, gi, gj, Pi.zero_apply]
    have hp3 : ∀ {a b c : Fin d} (hab : a < b), c ≠ a → c ≠ b →
        Pi.single (M := fun _ ↦ ZMod 3) p0 2 ⟨(a, b), hab⟩ *
          (Pi.single (M := fun _ ↦ ZMod 3) j 1 c + Pi.single (M := fun _ ↦ ZMod 3) i 1 c) = 0 := by
      intro a b c hab hca hcb
      rw [mul_add, single_pair_mul (fun h ↦ fun heq ↦ hcb (h.trans (congrArg (·.1.2) heq).symm)),
        single_pair_mul (fun h ↦ fun heq ↦ hca (h.trans (congrArg (·.1.1) heq).symm)), add_zero]
    have hab3 : ∀ {p q u v w : Fin d}, u ≠ w → v ≠ w →
        Pi.single (M := fun _ ↦ ZMod 3) q 1 v * Pi.single (M := fun _ ↦ ZMod 3) p 1 u *
          (Pi.single (M := fun _ ↦ ZMod 3) q 1 w + Pi.single (M := fun _ ↦ ZMod 3) p 1 w) = 0 := by
      intro p q u v w huw hvw; by_cases hu : u = p
      · subst hu; by_cases hv : v = q
        · subst hv; simp [Pi.single_eq_of_ne huw.symm, Pi.single_eq_of_ne hvw.symm]
        · simp [Pi.single_eq_of_ne hv]
      · simp [Pi.single_eq_of_ne hu]
    rw [hp3 hst (ne_of_lt hrs) (ne_of_lt hrt), hp3 hrt (ne_of_gt hrs) (ne_of_lt hst),
      hp3 hrs (ne_of_gt hrt) (ne_of_gt hst), hab3 (ne_of_lt hrt) (ne_of_lt hst),
      hab3 (ne_of_lt hrt) (ne_of_lt hst), mul_assoc (Pi.single (M := fun _ ↦ ZMod 3) j 1 t),
      single_mul_ne (ne_of_lt hrs) _ _, mul_assoc (Pi.single (M := fun _ ↦ ZMod 3) i 1 t),
      single_mul_ne (ne_of_lt hrs) _ _]; ring

private lemma btm_comm3 {d : ℕ}
    (t : {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) :
    ⁅⁅(⟨Pi.single (M := fun _ ↦ ZMod 3) t.1.1 1, 0, 0⟩ : BurnsideThreeModel d),
        (⟨Pi.single (M := fun _ ↦ ZMod 3) t.1.2.1 1, 0, 0⟩ : BurnsideThreeModel d)⁆,
      (⟨Pi.single (M := fun _ ↦ ZMod 3) t.1.2.2 1, 0, 0⟩ : BurnsideThreeModel d)⁆ =
      ⟨0, 0, Pi.single (M := fun _ ↦ ZMod 3) t 2⟩ := by
  rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩; rw [btm_comm2 ⟨(i, j), hij⟩]
  set p0 : {p : Fin d × Fin d // p.1 < p.2} := ⟨(i, j), hij⟩
  set b0 : BurnsideThreeModel d := ⟨0, Pi.single (M := fun _ ↦ ZMod 3) p0 2, 0⟩
  set gk : BurnsideThreeModel d := ⟨Pi.single (M := fun _ ↦ ZMod 3) k 1, 0, 0⟩
  refine mul_right_cancel (b := gk * b0) ?_
  rw [show ⁅b0, gk⁆ * (gk * b0) = b0 * gk by simp only [commutatorElement_def]; group]
  symm; apply BurnsideThreeModel.ext
  · ext r; simp only [btm_mul_a, b0, gk, Pi.zero_apply]; ring
  · ext p; simp only [btm_mul_b, btm_mul_a, b0, gk, Pi.zero_apply]; ring
  · ext ⟨⟨r, s, t⟩, hrs, hst⟩
    have hrt : r < t := lt_trans hrs hst
    simp only [btm_mul_c, btm_mul_a, b0, gk, Pi.zero_apply]
    rw [single_pair_mul (fun hr h ↦ by
        subst hr; exact ne_of_gt (lt_trans (lt_trans hij hjk) hrs) (congrArg (·.1.1) h)),
      single_pair_mul (fun hs h ↦ by
        subst hs; exact ne_of_gt (lt_trans hjk hst) (congrArg (·.1.2) h))]
    by_cases ht : (⟨(r, s, t), hrs, hst⟩ :
        {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) = ⟨(i, j, k), hij, hjk⟩
    · rcases Prod.mk.inj (Subtype.mk.inj ht) with ⟨rfl, h2''⟩
      rcases Prod.mk.inj h2'' with ⟨rfl, rfl⟩; simp [p0]
    · rw [Pi.single_eq_of_ne ht, single_pair_mul (fun htk h ↦ by
        subst htk; rcases Prod.mk.inj (Subtype.mk.inj h) with ⟨rfl, rfl⟩; exact ht rfl)]; ring

private lemma natCard_burnsideGroup_three_ge (d : ℕ) :
    3 ^ (d + d.choose 2 + d.choose 3) ≤ Nat.card (FreeBurnsideQuot d 3) := by
  classical
  let gen : Fin d → BurnsideThreeModel d := fun i ↦ ⟨Pi.single (M := fun _ ↦ ZMod 3) i 1, 0, 0⟩
  let φ : FreeBurnsideQuot d 3 →* BurnsideThreeModel d := fbLift gen btm_pow_three
  have hgen_mem : ∀ i : Fin d, gen i ∈ φ.range := fun i ↦
    ⟨fbOf (d := d) (n := 3) i, by simp [φ, fbLift_of]⟩
  let ιC : Multiplicative ({t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} → ZMod 3) →*
      BurnsideThreeModel d :=
    { toFun := fun c ↦ ⟨0, 0, Multiplicative.toAdd c⟩, map_one' := rfl
      map_mul' := fun _ _ ↦ by
        apply BurnsideThreeModel.ext <;> ext _ <;> simp [btm_mul_a, btm_mul_b, btm_mul_c] }
  let ιB : Multiplicative ({p : Fin d × Fin d // p.1 < p.2} → ZMod 3) →* BurnsideThreeModel d :=
    { toFun := fun b ↦ ⟨0, Multiplicative.toAdd b, 0⟩, map_one' := rfl
      map_mul' := fun _ _ ↦ by
        apply BurnsideThreeModel.ext <;> ext _ <;> simp [btm_mul_a, btm_mul_b, btm_mul_c] }
  have hmem_of_hom : ∀ {α : Type} [Fintype α] [DecidableEq α]
      (ι : Multiplicative (α → ZMod 3) →* BurnsideThreeModel d),
      (∀ x : α, ι (Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ZMod 3) x 2)) ∈ φ.range) →
      ∀ f : α → ZMod 3, ι (Multiplicative.ofAdd f) ∈ φ.range := fun ι hbase f ↦ by
    have hsum : Multiplicative.ofAdd f =
        ∏ x, Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ZMod 3) x (f x)) := by
      apply Multiplicative.toAdd.injective; ext x; simp [toAdd_prod, Finset.sum_apply,
        Pi.single_apply]
    change Multiplicative.ofAdd f ∈ φ.range.comap ι
    rw [hsum]; refine (φ.range.comap ι).prod_mem fun x _ ↦ ?_
    have hpow : Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ZMod 3) x (f x)) =
        (Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ZMod 3) x 2)) ^ (2 * f x).val := by
      apply Multiplicative.toAdd.injective; ext r
      simp only [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul, Pi.single_apply]
      split_ifs
      · rw [ZMod.natCast_zmod_val]; linear_combination -f x * zmod3_three
      · simp
    rw [hpow]; exact (φ.range.comap ι).pow_mem (hbase x) _
  have hc_mem : ∀ c, (⟨0, 0, c⟩ : BurnsideThreeModel d) ∈ φ.range := hmem_of_hom ιC fun t ↦ by
    change (⟨0, 0, Pi.single (M := fun _ ↦ ZMod 3) t 2⟩ : BurnsideThreeModel d) ∈ φ.range
    rw [← btm_comm3 t]
    exact comm_mem_subgroup _ (comm_mem_subgroup _ (hgen_mem _) (hgen_mem _)) (hgen_mem _)
  have hb_mem : ∀ b, (⟨0, b, 0⟩ : BurnsideThreeModel d) ∈ φ.range := hmem_of_hom ιB fun p ↦ by
    change (⟨0, Pi.single (M := fun _ ↦ ZMod 3) p 2, 0⟩ : BurnsideThreeModel d) ∈ φ.range
    rw [← btm_comm2 p]; exact comm_mem_subgroup _ (hgen_mem _) (hgen_mem _)
  have hsurj : Function.Surjective φ := fun u ↦ by
    have ha_mem : ∀ s : Finset (Fin d), ∃ b c,
        (⟨fun i ↦ if i ∈ s then u.a i else 0, b, c⟩ : BurnsideThreeModel d) ∈ φ.range := fun s ↦ by
      induction s using Finset.induction with
      | empty =>
        exact ⟨0, 0, by
          have : (⟨fun _ ↦ (0 : ZMod 3), 0, 0⟩ : BurnsideThreeModel d) = 1 := rfl
          simpa only [Finset.notMem_empty, ↓reduceIte, this] using φ.range.one_mem⟩
      | @insert i s his ih =>
        rcases ih with ⟨b0, c0, h0⟩
        let prod := (gen i) ^ (u.a i).val * ⟨fun j ↦ if j ∈ s then u.a j else 0, b0, c0⟩
        refine ⟨prod.b, prod.c, ?_⟩
        have ha_eq : prod.a = fun j ↦ if j ∈ insert i s then u.a j else 0 := by
          ext j; dsimp only [prod]; rw [btm_mul_a, btm_gen_pow, ZMod.natCast_zmod_val]
          simp only [Pi.single_apply, Finset.mem_insert]; split_ifs with h1 h2 <;> simp_all
        rw [show (⟨fun j ↦ if j ∈ insert i s then u.a j else 0, prod.b, prod.c⟩ :
            BurnsideThreeModel d) = prod from BurnsideThreeModel.ext ha_eq.symm rfl rfl]
        exact φ.range.mul_mem (φ.range.pow_mem (hgen_mem i) _) h0
    obtain ⟨b0, c0, hu0⟩ := ha_mem Finset.univ
    let u0 : BurnsideThreeModel d := ⟨u.a, b0, c0⟩
    let w1 := u0⁻¹ * u
    have hw1_a : w1.a = 0 := by
      ext i; change (u.a i + u.a i) + u.a i = 0; linear_combination u.a i * zmod3_three
    let w1' : BurnsideThreeModel d := ⟨0, w1.b, 0⟩
    have hw2_eq : w1'⁻¹ * w1 = ⟨0, 0, (w1'⁻¹ * w1).c⟩ := by
      apply BurnsideThreeModel.ext
      · ext i; change (0 + 0) + w1.a i = 0; rw [hw1_a]; simp
      · ext p; change (w1.b p + w1.b p + 0 * 0) + w1.b p + (0 + 0) * w1.a p.1.1 = 0
        linear_combination w1.b p * zmod3_three
      · rfl
    rw [show u = u0 * (w1' * (w1'⁻¹ * w1)) by dsimp only [w1]; group]
    exact φ.range.mul_mem (by simpa [u0] using hu0)
      (φ.range.mul_mem (hb_mem w1.b) (hw2_eq ▸ hc_mem _))
  have e : BurnsideThreeModel d ≃
      (Fin d → ZMod 3) × ({p : Fin d × Fin d // p.1 < p.2} → ZMod 3) ×
        ({t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} → ZMod 3) :=
    { toFun := fun u ↦ (u.a, u.b, u.c), invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard_model : Nat.card (BurnsideThreeModel d) = 3 ^ (d + d.choose 2 + d.choose 3) := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin d → ZMod 3),
      Nat.card_eq_fintype_card (α := {p : Fin d × Fin d // p.1 < p.2} → ZMod 3),
      Nat.card_eq_fintype_card
        (α := {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2} → ZMod 3),
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      card_fin_pairs_lt, card_fin_triples_lt, ← pow_add, ← pow_add]; ring
  rw [← hcard_model]
  have _ : Finite (FreeBurnsideQuot d 3) := (natCard_burnsideGroup_three_le d).1
  exact Nat.card_le_card_of_surjective φ hsurj

/-- **Levi–van der Waerden formula for Burnside groups of exponent 3**:
$|B(d, 3)| = 3^{d + \binom{d}{2} + \binom{d}{3}}$ for every $d \in \mathbb{N}$. -/
theorem natCard_freeBurnsideGroup_three (d : ℕ) :
    Nat.card (FreeGroup (Fin d) ⧸ Subgroup.normalClosure {w ^ 3 | w : FreeGroup (Fin d)}) =
      3 ^ (d + d.choose 2 + d.choose 3) :=
  le_antisymm (natCard_burnsideGroup_three_le d).2 (natCard_burnsideGroup_three_ge d)

private def burnsideTwoThreeToHeisenberg :
    FreeBurnsideQuot 2 3 →* TauCeti.HeisenbergGroup (ZMod 3) :=
  fbLift ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩] fun a ↦ by
    rw [TauCeti.HeisenbergGroup.pow_eq]; have h3 : (3 : ZMod 3) = 0 := rfl; ext <;> simp [h3]

/-- Canonical isomorphism $B(2, 3) \simeq \mathrm{Heis}(\mathbb{Z}/3\mathbb{Z})$. -/
noncomputable def freeBurnsideTwoThreeEquivHeisenberg :
    (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure {w ^ 3 | w : FreeGroup (Fin 2)}) ≃*
      TauCeti.HeisenbergGroup (ZMod 3) := by
  have hsurj : Function.Surjective burnsideTwoThreeToHeisenberg := by
    rintro ⟨x, y, z⟩
    have hx : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ∈
        burnsideTwoThreeToHeisenberg.range :=
      ⟨fbOf (d := 2) (n := 3) 0, by simp [burnsideTwoThreeToHeisenberg, fbLift_of]⟩
    have hy : (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ∈
        burnsideTwoThreeToHeisenberg.range :=
      ⟨fbOf (d := 2) (n := 3) 1, by simp [burnsideTwoThreeToHeisenberg, fbLift_of]⟩
    have hz : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ∈
        burnsideTwoThreeToHeisenberg.range := by
      rw [show (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod 3)) =
        ⁅(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)), ⟨0, 1, 0⟩⁆ by
          rw [TauCeti.HeisenbergGroup.commutatorElement_eq]; simp]
      exact comm_mem_subgroup _ hx hy
    have hprod : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ^ x.val *
        (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ^ y.val *
        (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ^ (z - x * y).val = ⟨x, y, z⟩ := by
      rw [TauCeti.HeisenbergGroup.pow_eq, TauCeti.HeisenbergGroup.pow_eq,
        TauCeti.HeisenbergGroup.pow_eq]
      ext <;> simp [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
        TauCeti.HeisenbergGroup.mul_z]
    rw [← hprod]
    exact burnsideTwoThreeToHeisenberg.range.mul_mem
      (burnsideTwoThreeToHeisenberg.range.mul_mem
        (burnsideTwoThreeToHeisenberg.range.pow_mem hx _)
        (burnsideTwoThreeToHeisenberg.range.pow_mem hy _))
      (burnsideTwoThreeToHeisenberg.range.pow_mem hz _)
  have hcardB : Nat.card (FreeBurnsideQuot 2 3) = 27 := by
    rw [natCard_freeBurnsideGroup_three]; decide
  have hcardH : Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 27 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_eq_fintype_card, ZMod.card]; decide
  have _ : Finite (FreeBurnsideQuot 2 3) := Nat.finite_of_card_ne_zero (by rw [hcardB]; omega)
  have _ := Fintype.ofFinite (FreeBurnsideQuot 2 3)
  exact MulEquiv.ofBijective burnsideTwoThreeToHeisenberg <|
    (Fintype.bijective_iff_surjective_and_card burnsideTwoThreeToHeisenberg).mpr ⟨hsurj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardB, hcardH]⟩

/-- Evaluation of `freeBurnsideTwoThreeEquivHeisenberg` on the first canonical generator. -/
@[simp] theorem freeBurnsideTwoThreeEquivHeisenberg_of_zero :
    freeBurnsideTwoThreeEquivHeisenberg
      (QuotientGroup.mk (FreeGroup.of 0)) = ⟨1, 0, 0⟩ := by
  change burnsideTwoThreeToHeisenberg (fbOf (d := 2) (n := 3) 0) = ⟨1, 0, 0⟩
  simp [burnsideTwoThreeToHeisenberg, fbLift_of]

/-- Evaluation of `freeBurnsideTwoThreeEquivHeisenberg` on the second canonical generator. -/
@[simp] theorem freeBurnsideTwoThreeEquivHeisenberg_of_one :
    freeBurnsideTwoThreeEquivHeisenberg
      (QuotientGroup.mk (FreeGroup.of 1)) = ⟨0, 1, 0⟩ := by
  change burnsideTwoThreeToHeisenberg (fbOf (d := 2) (n := 3) 1) = ⟨0, 1, 0⟩
  simp [burnsideTwoThreeToHeisenberg, fbLift_of]

/-- Concrete Heisenberg witness for $B(2, 3)$:
$B(2, 3) \simeq \mathrm{Heis}(\mathbb{Z}/3\mathbb{Z})$ and both groups have cardinality $27$. -/
theorem burnsideB23_orderTwentySeven_heisenberg_witness :
    Nonempty ((FreeGroup (Fin 2) ⧸
        Subgroup.normalClosure {w ^ 3 | w : FreeGroup (Fin 2)}) ≃*
      TauCeti.HeisenbergGroup (ZMod 3)) ∧
    Nat.card (FreeGroup (Fin 2) ⧸
      Subgroup.normalClosure {w ^ 3 | w : FreeGroup (Fin 2)}) = 27 ∧
    Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 27 := by
  refine ⟨⟨freeBurnsideTwoThreeEquivHeisenberg⟩, ?_, ?_⟩
  · rw [natCard_freeBurnsideGroup_three]; decide
  · rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_eq_fintype_card, ZMod.card]; decide

/-! ### Section 4: Sanov's Finiteness Theorem for Exponent 4 -/

private def sanovWordSet {G : Type*} [Group G] (H : Subgroup G) (a : G) : ℕ → Set G
  | 0 => (H : Set G)
  | n + 1 => sanovWordSet H a n ∪ {x | ∃ u ∈ sanovWordSet H a n, ∃ h ∈ H, x = u * a * h}

private lemma sanovWordSet_finite {G : Type*} [Group G] (H : Subgroup G) [Finite H] (a : G) :
    ∀ n, (sanovWordSet H a n).Finite
  | 0 => Set.toFinite (H : Set G)
  | n + 1 => (sanovWordSet_finite H a n).union <|
      (((sanovWordSet_finite H a n).prod (Set.toFinite (H : Set G))).image
        fun p : G × G ↦ p.1 * a * p.2).subset fun _ ⟨u, hu, h, hh, hx⟩ ↦
          ⟨(u, h), ⟨hu, hh⟩, hx.symm⟩

private lemma sanovWordSet_mono {G : Type*} [Group G] (H : Subgroup G) (a : G) :
    Monotone (sanovWordSet H a) := monotone_nat_of_le_succ fun _ _ hx ↦ Or.inl hx

private lemma sanovWordSet_mul_mem {G : Type*} [Group G] (H : Subgroup G) (a : G) :
    ∀ {n x h}, x ∈ sanovWordSet H a n → h ∈ H → x * h ∈ sanovWordSet H a n
  | 0, _, _, hx, hh => H.mul_mem hx hh
  | _ + 1, _, _, Or.inl hx, hh => Or.inl (sanovWordSet_mul_mem H a hx hh)
  | _ + 1, _, _, Or.inr ⟨u, hu, h', hh', rfl⟩, hh =>
    Or.inr ⟨u, hu, h' * _, H.mul_mem hh' hh, by group⟩

private lemma sanovWordSet_stabilize {G : Type*} [Group G] (h4 : ∀ g : G, g ^ 4 = 1)
    (H : Subgroup G) [Finite H] (a : G) (ha2 : a ^ 2 ∈ H) :
    sanovWordSet H a (Nat.card H + 1) = sanovWordSet H a (Nat.card H) := by
  have hacah : ∀ c : G, a * c * a = c⁻¹ * a * (a ^ 2 * c⁻¹) * a * (a ^ 2 * c⁻¹) := fun c ↦ by
    have ha3 : a⁻¹ = a * a ^ 2 := by
      calc a⁻¹ = a⁻¹ * a ^ 4 := by rw [h4 a, mul_one]
        _ = a * a ^ 2 := by group
    have h4' : a * c * a * c * a * c * a * c = 1 := by simpa [pow_succ, mul_assoc] using h4 (a * c)
    have h1 : a * c * a = c⁻¹ * a⁻¹ * c⁻¹ * a⁻¹ * c⁻¹ := by
      calc a * c * a = (a * c * a * c * a * c * a * c) * (c⁻¹ * a⁻¹ * c⁻¹ * a⁻¹ * c⁻¹) := by group
        _ = c⁻¹ * a⁻¹ * c⁻¹ * a⁻¹ * c⁻¹ := by rw [h4', one_mul]
    rw [h1, ha3]; group
  have hlb : ∀ k, 1 ≤ k → ∀ w ∈ sanovWordSet H a k, w ∉ sanovWordSet H a (k - 1) →
      k ≤ ({c : H | ∃ u ∈ sanovWordSet H a (k - 1), w = u * a * (c : G)}).ncard := by
    intro k; induction k with
    | zero => intro h1; omega
    | succ k ih =>
      intro _ w hw_in hw_out
      rcases hw_in with hw_prev | ⟨w', hw', h, hh, rfl⟩
      · exact (hw_out hw_prev).elim
      · by_cases hk0 : k = 0
        · subst hk0
          exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨h, hh⟩, w', hw', rfl⟩
        · have hw'_out : w' ∉ sanovWordSet H a (k - 1) := fun hprev ↦ hw_out <| by
            rw [Nat.add_sub_cancel, ← show k - 1 + 1 = k by omega]
            exact Or.inr ⟨w', hprev, h, hh, rfl⟩
          have hih := ih (by omega) w' hw' hw'_out
          let Mprev : Set H := {c : H | ∃ u ∈ sanovWordSet H a (k - 1), w' = u * a * (c : G)}
          let Mcur : Set H := {c : H | ∃ u ∈ sanovWordSet H a k, w' * a * h = u * a * (c : G)}
          have ha2_out : (⟨a ^ 2, ha2⟩ : H) ∉ Mprev := fun ⟨u, hu, hw'eq⟩ ↦ hw_out <| by
            rw [Nat.add_sub_cancel]
            have heq : w' * a * h = u * h := by
              rw [hw'eq]
              calc u * a * a ^ 2 * a * h = u * a ^ 4 * h := by group
                _ = u * h := by rw [h4 a, mul_one]
            rw [heq]; exact sanovWordSet_mono H a (by omega) (sanovWordSet_mul_mem H a hu hh)
          let φ : H → H := fun c ↦ ⟨a ^ 2, ha2⟩ * c⁻¹ * ⟨h, hh⟩
          have hφ_inj : Function.Injective φ := fun _ _ heq ↦
            inv_injective (mul_left_cancel (mul_right_cancel heq))
          have hφ_sub : φ '' Mprev ⊆ Mcur := by
            rintro _ ⟨c, ⟨u, hu, hw'eq⟩, rfl⟩
            refine ⟨u * (c : G)⁻¹ * a * (a ^ 2 * (c : G)⁻¹), ?_, ?_⟩
            · rw [← show k - 1 + 1 = k by omega]
              exact Or.inr ⟨u * (c : G)⁻¹, sanovWordSet_mul_mem H a hu (H.inv_mem c.2),
                a ^ 2 * (c : G)⁻¹, H.mul_mem ha2 (H.inv_mem c.2), rfl⟩
            · rw [hw'eq]; change u * a * (c : G) * a * h =
                u * (c : G)⁻¹ * a * (a ^ 2 * (c : G)⁻¹) * a * (a ^ 2 * (c : G)⁻¹ * h)
              calc u * a * (c : G) * a * h = u * (a * (c : G) * a) * h := by group
                _ = _ := by rw [hacah (c : G)]; group
          have hnot_img : (⟨h, hh⟩ : H) ∉ φ '' Mprev := by
            rintro ⟨c, hc, hce⟩
            have h1 : (⟨a ^ 2, ha2⟩ : H) * c⁻¹ = 1 := mul_right_cancel (hce.trans (one_mul _).symm)
            have hc_eq : c = ⟨a ^ 2, ha2⟩ := by
              calc c = ((⟨a ^ 2, ha2⟩ : H) * c⁻¹)⁻¹ * ⟨a ^ 2, ha2⟩ := by group
                _ = ⟨a ^ 2, ha2⟩ := by rw [h1, inv_one, one_mul]
            exact ha2_out (hc_eq ▸ hc)
          have hsub : insert (⟨h, hh⟩ : H) (φ '' Mprev) ⊆ Mcur :=
            Set.insert_subset_iff.mpr ⟨⟨w', hw', rfl⟩, hφ_sub⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem hnot_img (Set.toFinite _),
            Set.ncard_image_of_injective _ hφ_inj] at hle
          simpa only [Nat.add_sub_cancel] using Nat.le_trans (Nat.succ_le_succ hih) hle
  refine Set.Subset.antisymm ?_ (sanovWordSet_mono H a (Nat.le_succ _))
  by_contra hnot
  obtain ⟨w0, hw0_in, hw0_out⟩ := Set.not_subset.mp hnot
  have h1 := hlb (Nat.card H + 1) (by omega) w0 hw0_in hw0_out
  rw [Nat.add_sub_cancel] at h1
  have h2 := Set.ncard_le_ncard (Set.subset_univ
    {c : H | ∃ u ∈ sanovWordSet H a (Nat.card H), w0 = u * a * (c : G)}) (Set.toFinite _)
  rw [Set.ncard_univ] at h2; omega

private lemma sanov_adjoin_finite {G : Type*} [Group G] (h4 : ∀ g : G, g ^ 4 = 1)
    (H : Subgroup G) [Finite H] (a : G) (ha2 : a ^ 2 ∈ H) :
    Finite (Subgroup.closure ((H : Set G) ∪ {a})) := by
  set S := sanovWordSet H a (Nat.card H)
  have hS_a : ∀ x ∈ S, x * a ∈ S := fun x hx ↦ by
    change x * a ∈ sanovWordSet H a (Nat.card H)
    rw [← sanovWordSet_stabilize h4 H a ha2]; exact Or.inr ⟨x, hx, 1, H.one_mem, by simp⟩
  have hact : ∀ g ∈ Subgroup.closure ((H : Set G) ∪ {a}), ∀ x ∈ S, x * g ∈ S := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem y hy => intro x hx; rcases hy with hyH | rfl
                  · exact sanovWordSet_mul_mem H a hx hyH
                  · exact hS_a x hx
    | one => intro x hx; simpa using hx
    | mul _ _ _ _ ih1 ih2 => intro x hx; rw [← mul_assoc]; exact ih2 _ (ih1 x hx)
    | inv g _ ih =>
      intro x hx
      have hinv : g⁻¹ = g * g * g := by
        calc g⁻¹ = g⁻¹ * g ^ 4 := by rw [h4 g, mul_one]
          _ = g * g * g := by simp only [pow_succ, pow_zero, one_mul]; group
      rw [hinv, ← mul_assoc, ← mul_assoc]; exact ih _ (ih _ (ih x hx))
  have hsub : (Subgroup.closure ((H : Set G) ∪ {a}) : Set G) ⊆ S := fun g hg ↦ by
    simpa using hact g hg 1 (sanovWordSet_mono H a (Nat.zero_le _) H.one_mem)
  exact ((sanovWordSet_finite H a (Nat.card H)).subset hsub).to_subtype

/-- **Sanov's finiteness theorem for exponent 4**: every finitely generated Burnside group
$B(d, 4)$ of exponent $4$ is finite. -/
theorem finite_freeBurnsideGroup_four (d : ℕ) :
    Finite (FreeGroup (Fin d) ⧸ Subgroup.normalClosure {w ^ 4 | w : FreeGroup (Fin d)}) := by
  classical
  have hfin : ∀ (s : Finset (FreeBurnsideQuot d 4)),
      Finite (Subgroup.closure (s : Set (FreeBurnsideQuot d 4))) := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.coe_empty, Subgroup.closure_empty]
      have : Unique (⊥ : Subgroup (FreeBurnsideQuot d 4)) := inferInstance; infer_instance
    | @insert a s _ ih =>
      let H := Subgroup.closure (s : Set (FreeBurnsideQuot d 4))
      let H1 := Subgroup.closure ((H : Set _) ∪ {a ^ 2})
      have _ : Finite H1 := sanov_adjoin_finite (fbPow_eq_one d 4) H (a ^ 2) <| by
        rw [← pow_mul, fbPow_eq_one d 4 a]; exact H.one_mem
      have _ : Finite (Subgroup.closure ((H1 : Set _) ∪ {a})) :=
        sanov_adjoin_finite (fbPow_eq_one d 4) H1 a
          (Subgroup.subset_closure (Or.inr rfl))
      have hle : Subgroup.closure ((insert a s : Finset _) : Set (FreeBurnsideQuot d 4)) ≤
          Subgroup.closure ((H1 : Set _) ∪ {a}) := by
        rw [Subgroup.closure_le]; rintro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hxs
        · exact Subgroup.subset_closure (Or.inr rfl)
        · exact Subgroup.subset_closure (Or.inl (Subgroup.subset_closure (Or.inl
            (Subgroup.subset_closure hxs))))
      exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have htop : Subgroup.closure
      ((Finset.univ.image (fbOf (d := d) (n := 4)) : Finset _) :
        Set (FreeBurnsideQuot d 4)) = ⊤ := by
    simpa [Finset.coe_image] using freeBurnsideClosure_range_eq_top d 4
  have hfinTop : Finite (⊤ : Subgroup (FreeBurnsideQuot d 4)) :=
    htop ▸ hfin (Finset.univ.image (fbOf (d := d) (n := 4)))
  exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

end GroupTheory.EngelNobelingPrimeGraph
