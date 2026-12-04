module

public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import PaperLib.NumberTheory.ArithmeticInterpretability.GroupInterp

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Solvable
import PaperLib.NumberTheory.ArithmeticInterpretability.MetabelianInt
import PaperLib.NumberTheory.ArithmeticInterpretability.VirtuallyNilpotentInt

/-!
# Solvable Group Reduction for Noskov's Theorem

This module completes the proof of Noskov's 1983 arithmetic interpretability theorem for all
finitely generated non-virtually-abelian solvable groups by reducing the general solvable case to
the virtually nilpotent case (`VirtuallyNilpotentInt`) and the metabelian case (`MetabelianInt`).

## Main Strategy

1. **Fitting's theorem for finitely many normal abelian subgroups**: if `L : ι → Subgroup G` is a
   family of normal abelian subgroups, then for every finite set `s : Finset ι`, the join
   `⨆ i ∈ s, L i` is nilpotent of class at most `s.card`.
2. **One-parameter definable normal abelian subgroups**: for any `a : G` and `k : ℕ`, the iterated
   commutator set of conjugates of `a` generates the `k`-th ambient derived subgroup `B_k` of
   `normalClosure {a}`. Hence its double centralizer `N_k := C_G(C_G(B_k))` is a normal subgroup
   definable over `{a}` containing `B_k`, and is abelian whenever `B_k` is abelian.
3. **Strong induction on `∑ i : Fin r, ambDerivedLen (normalClosure {g i})`**:
   - If every `normalClosure {g i}` has derived length `≤ 1`, then `G` is nilpotent (hence
     virtually nilpotent) by (1), so `interpretable_int_of_fg_virtuallyNilpotent` applies.
   - Otherwise choose `i₀` with `2 ≤ ambDerivedLen (normalClosure {g i₀})` and take the definable
     normal abelian subgroup `N := C_G(C_G(B_{i₀}))`.
     - If `¬ Group.IsVirtuallyAbelian (G ⧸ N)`, apply the induction hypothesis to `G ⧸ N` (whose
       derived-length sum strictly decreases) and pull back via
       `interpretable_quotient_of_definable`.
     - If `Group.IsVirtuallyAbelian (G ⧸ N)`, pass to a normal abelian finite-index subgroup
       `H₀ ⊴ G ⧸ N` of index `m`. Its preimage `K₀ ≤ G` is finitely generated,
       non-virtually-abelian, metabelian (`commutator K₀ ≤ N`), and definable in `G` via finite
       coset representatives of `H₀ ⧸ H₀^m` together with `y ↦ y ^ m` and `N`. Apply
       `interpretable_int_of_fg_metabelian` to `K₀` and pull back via
       `interpretable_subgroup_of_definable`.

## Main Declarations

- `Group.noskov_solvable_group_int_proof`: Noskov's interpretability theorem for finitely generated
  non-virtually-abelian solvable groups in `Type`, proved under standard Lean axioms.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped commutatorElement

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing TauCeti.Group.structureOfGroup

namespace Group

/-! ### Section 1: Fitting's Theorem for Normal Abelian Subgroups -/

private lemma lowerCentralSeries_biSup_eq_bot {G ι : Type*} [Group G]
    (L : ι → Subgroup G) (hN : ∀ i, (L i).Normal) (hA : ∀ i, IsMulCommutative (L i))
    (s : Finset ι) : (⨆ i ∈ s, L i).lowerCentralSeries s.card = ⊥ := by
  classical
  suffices h : ∀ n : ℕ, ∀ s : Finset ι, s.card = n →
      (⨆ i ∈ s, L i).lowerCentralSeries n = ⊥ from h s.card s rfl
  intro n
  induction n with
  | zero =>
    intro s hs
    have hempty : s = ∅ := Finset.card_eq_zero.mp hs
    subst hempty
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Subgroup.lowerCentralSeries_zero]
  | succ n ih =>
    intro s hs
    let K : Subgroup G := ⨆ i ∈ s, L i
    have hsub : ∀ a ∈ s, K.lowerCentralSeries n ≤ L a := by
      intro a ha
      let t : Finset ι := s.erase a
      have ht : t.card = n := by
        have h1 : t.card = s.card - 1 := Finset.card_erase_of_mem ha
        omega
      let H : Subgroup G := ⨆ i ∈ t, L i
      let _ : (L a).Normal := hN a
      let π : G →* G ⧸ L a := QuotientGroup.mk' (L a)
      have hKH : K = L a ⊔ H := by
        apply le_antisymm
        · refine iSup₂_le fun i hi ↦ ?_
          by_cases hia : i = a
          · exact hia ▸ le_sup_left
          · exact le_trans (le_iSup₂ (f := fun j _ ↦ L j) i (Finset.mem_erase.mpr ⟨hia, hi⟩))
              le_sup_right
        · refine sup_le (le_iSup₂ (f := fun j _ ↦ L j) a ha) ?_
          exact iSup₂_le fun i hi ↦ le_iSup₂ (f := fun j _ ↦ L j) i (Finset.mem_of_mem_erase hi)
      have hmap : K.map π = H.map π := by
        rw [hKH, Subgroup.map_sup]
        have hLa : (L a).map π = ⊥ := by
          rw [eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
        rw [hLa, bot_sup_eq]
      have hbot : (K.lowerCentralSeries n).map π = ⊥ := by
        rw [Subgroup.map_lowerCentralSeries, hmap, ← Subgroup.map_lowerCentralSeries, ih t ht,
          Subgroup.map_bot]
      intro x hx
      have hmem : π x ∈ (⊥ : Subgroup (G ⧸ L a)) := hbot ▸ Subgroup.mem_map_of_mem π hx
      exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hmem)
    change K.lowerCentralSeries (n + 1) = ⊥
    rw [Subgroup.lowerCentralSeries_succ, eq_bot_iff, Subgroup.commutator_le]
    intro x hx y hy
    have hcent : K ≤ Subgroup.centralizer {x} := by
      refine iSup₂_le fun a ha ↦ ?_
      intro z hz
      rw [Subgroup.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have hxLa : x ∈ L a := hsub a ha hx
      exact congrArg Subtype.val ((hA a).is_comm.comm ⟨x, hxLa⟩ ⟨z, hz⟩)
    have hxy : x * y = y * x := Subgroup.mem_centralizer_iff.mp (hcent hy) x rfl
    rw [Subgroup.mem_bot, commutatorElement_def, hxy]
    group

private lemma isNilpotent_of_normalClosure_abelian {G : Type*} [Group G] {r : ℕ} (g : Fin r → G)
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hA : ∀ i : Fin r, IsMulCommutative (Subgroup.normalClosure ({g i} : Set G))) :
    Group.IsNilpotent G := by
  let L : Fin r → Subgroup G := fun i ↦ Subgroup.normalClosure ({g i} : Set G)
  have htop : (⨆ i ∈ (Finset.univ : Finset (Fin r)), L i) = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact le_iSup₂ (f := fun j (_ : j ∈ Finset.univ) ↦ L j) i (Finset.mem_univ i)
      (Subgroup.subset_normalClosure (Set.mem_singleton (g i)))
  have hbot : (⊤ : Subgroup G).lowerCentralSeries (Finset.univ : Finset (Fin r)).card = ⊥ := by
    rw [← htop]
    exact lowerCentralSeries_biSup_eq_bot L (fun _ ↦ inferInstance) hA Finset.univ
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨_, hbot⟩

/-! ### Section 2: Ambient Derived Series and Definable Normal Abelian Subgroups -/

private def ambDerived {G : Type*} [Group G] (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅ambDerived H n, ambDerived H n⁆

private lemma ambDerived_le_derivedSeries {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    ambDerived H n ≤ Subgroup.derivedSeries G n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact Subgroup.commutator_mono ih ih

private lemma ambDerived_map {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    (f : G →* G') (n : ℕ) : (ambDerived H n).map f = ambDerived (H.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ambDerived, ambDerived, Subgroup.map_commutator, ih]

private lemma ambDerived_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (n : ℕ) :
    (ambDerived H n).Normal := by
  induction n with
  | zero =>
    change H.Normal
    infer_instance
  | succ n ih =>
    let _ : (ambDerived H n).Normal := ih
    exact Subgroup.commutator_normal (ambDerived H n) (ambDerived H n)

private lemma isMulCommutative_of_commutator_eq_bot {G : Type*} [Group G] {H : Subgroup G}
    (h : ⁅H, H⁆ = ⊥) : IsMulCommutative H := by
  refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
  have h1 : ⁅(x : G), (y : G)⁆ ∈ (⊥ : Subgroup G) :=
    h ▸ Subgroup.commutator_mem_commutator x.2 y.2
  have h2 : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ = 1 := Subgroup.mem_bot.mp h1
  calc
    (x : G) * (y : G) = (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ * ((y : G) * (x : G)) := by
      group
    _ = 1 * ((y : G) * (x : G)) := by rw [h2]
    _ = (y : G) * (x : G) := one_mul _

private lemma exists_ambDerived_eq_bot {G : Type*} [Group G] [hS : Group.IsSolvable G]
    (H : Subgroup G) : ∃ n, ambDerived H n = ⊥ := by
  obtain ⟨n, hn⟩ := hS.solvable
  exact ⟨n, le_bot_iff.mp (hn ▸ ambDerived_le_derivedSeries H n)⟩

private noncomputable def ambDerivedLen {G : Type*} [Group G] [Group.IsSolvable G]
    (H : Subgroup G) : ℕ := by
  classical
  exact Nat.find (exists_ambDerived_eq_bot H)

private lemma ambDerived_len_eq_bot {G : Type*} [Group G] [Group.IsSolvable G]
    (H : Subgroup G) : ambDerived H (ambDerivedLen H) = ⊥ := by
  classical
  exact Nat.find_spec (exists_ambDerived_eq_bot H)

private lemma ambDerivedLen_le {G : Type*} [Group G] [Group.IsSolvable G]
    {H : Subgroup G} {n : ℕ} (h : ambDerived H n = ⊥) : ambDerivedLen H ≤ n := by
  classical
  exact Nat.find_le h

private lemma ambDerivedLen_map_le {G G' : Type*} [Group G] [Group G']
    [Group.IsSolvable G] [Group.IsSolvable G'] (H : Subgroup G) (f : G →* G') :
    ambDerivedLen (H.map f) ≤ ambDerivedLen H := by
  apply ambDerivedLen_le
  rw [← ambDerived_map, ambDerived_len_eq_bot, Subgroup.map_bot]

private lemma ambDerivedLen_map_lt {G : Type*} [Group G] [Group.IsSolvable G]
    (H N : Subgroup G) [N.Normal] (h2 : 2 ≤ ambDerivedLen H)
    (hle : ambDerived H (ambDerivedLen H - 1) ≤ N) :
    ambDerivedLen (H.map (QuotientGroup.mk' N)) < ambDerivedLen H := by
  let k := ambDerivedLen H - 1
  have hk_lt : k < ambDerivedLen H := by omega
  have hbot : ambDerived (H.map (QuotientGroup.mk' N)) k = ⊥ := by
    rw [← ambDerived_map, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hle hx))
  exact lt_of_le_of_lt (ambDerivedLen_le hbot) hk_lt

private lemma isMulCommutative_of_ambDerivedLen_le_one {G : Type*} [Group G] [Group.IsSolvable G]
    {H : Subgroup G} (h1 : ambDerivedLen H ≤ 1) : IsMulCommutative H := by
  have hbot : ambDerived H 1 = ⊥ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
    · have hH : H = ⊥ := by
        have hEq := ambDerived_len_eq_bot H
        rwa [h0] at hEq
      rw [ambDerived, ambDerived, hH, Subgroup.commutator_bot_left]
    · exact h1' ▸ ambDerived_len_eq_bot H
  exact isMulCommutative_of_commutator_eq_bot hbot

private lemma normal_centralizer_of_normal {G : Type*} [Group G] (B : Subgroup G) [hB : B.Normal] :
    (Subgroup.centralizer (B : Set G)).Normal := by
  refine ⟨fun c hc g ↦ ?_⟩
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro b hb
  have hgb : g⁻¹ * b * g ∈ B := by
    simpa only [inv_inv] using hB.conj_mem b hb g⁻¹
  have hcomm := hc (g⁻¹ * b * g) hgb
  calc
    b * (g * c * g⁻¹) = g * ((g⁻¹ * b * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * b * g)) * g⁻¹ := by rw [hcomm]
    _ = g * c * g⁻¹ * b := by group

private lemma centralizer_closure_eq {G : Type*} [Group G] (S : Set G) :
    Subgroup.centralizer (Subgroup.closure S : Set G) = Subgroup.centralizer S := by
  apply le_antisymm
  · exact Subgroup.centralizer_le Subgroup.subset_closure
  · intro z hz
    rw [Subgroup.mem_centralizer_iff] at hz ⊢
    intro x hx
    have hle : Subgroup.closure S ≤ Subgroup.centralizer {z} := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact (hz s hs).symm
    exact (Subgroup.mem_centralizer_iff.mp (hle hx) z rfl).symm

/-- Binary-tree variable index type for `k`-fold iterated commutators of conjugates. -/
private abbrev IterIdx : ℕ → Type
  | 0 => Unit
  | k + 1 => IterIdx k ⊕ IterIdx k

private instance instFiniteIterIdx : ∀ k, Finite (IterIdx k)
  | 0 => inferInstance
  | k + 1 =>
    let _ := instFiniteIterIdx k
    inferInstance

/-- Group term representing a `k`-fold iterated commutator of conjugates of the constant `c`. -/
private def iterCommTerm {A : Type*} (c : A) : (k : ℕ) → Language.group[[A]].Term (IterIdx k)
  | 0 => Term.var () * Term.func (l := 0) (Sum.inr c) Fin.elim0 * (Term.var ())⁻¹
  | k + 1 =>
    let tL := (iterCommTerm c k).relabel Sum.inl
    let tR := (iterCommTerm c k).relabel Sum.inr
    tL * tR * tL⁻¹ * tR⁻¹

/-- Set of `k`-fold iterated commutators of conjugates of `a` in `G`. -/
private def iterCommSet {G : Type*} [Group G] (a : G) : ℕ → Set G
  | 0 => {x : G | ∃ g : G, x = g * a * g⁻¹}
  | k + 1 => {x : G | ∃ u ∈ iterCommSet a k, ∃ v ∈ iterCommSet a k, x = ⁅u, v⁆}

private lemma exists_realize_iterCommTerm_iff {G : Type*} [Group G] {A : Set G} (c : A) (k : ℕ)
    (x : G) :
    (∃ v : IterIdx k → G, (iterCommTerm c k).realize v = x) ↔ x ∈ iterCommSet (c : G) k := by
  induction k generalizing x with
  | zero =>
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v (), ?_⟩
      simp only [iterCommTerm, TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_inv,
        Term.realize_var] at hv
      exact hv.symm
    · rintro ⟨g, rfl⟩
      refine ⟨fun _ ↦ g, ?_⟩
      simp only [iterCommTerm, TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_inv,
        Term.realize_var]
      rfl
  | succ k ih =>
    constructor
    · rintro ⟨v, hv⟩
      simp only [iterCommTerm, TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_inv,
        Term.realize_relabel] at hv
      refine ⟨(iterCommTerm c k).realize (v ∘ Sum.inl), (ih _).mp ⟨v ∘ Sum.inl, rfl⟩,
        (iterCommTerm c k).realize (v ∘ Sum.inr), (ih _).mp ⟨v ∘ Sum.inr, rfl⟩, ?_⟩
      rw [commutatorElement_def, ← hv]
    · rintro ⟨u, hu, w, hw, rfl⟩
      obtain ⟨vL, hvL⟩ := (ih u).mpr hu
      obtain ⟨vR, hvR⟩ := (ih w).mpr hw
      refine ⟨Sum.elim vL vR, ?_⟩
      simp only [iterCommTerm, TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_inv,
        Term.realize_relabel]
      have hL : (iterCommTerm c k).realize (Sum.elim vL vR ∘ Sum.inl) = u := hvL
      have hR : (iterCommTerm c k).realize (Sum.elim vL vR ∘ Sum.inr) = w := hvR
      rw [hL, hR, commutatorElement_def]

private lemma iterCommSet_conj {G : Type*} [Group G] (a : G) (k : ℕ) {x : G}
    (hx : x ∈ iterCommSet a k) (g : G) : g * x * g⁻¹ ∈ iterCommSet a k := by
  induction k generalizing x with
  | zero =>
    obtain ⟨h, rfl⟩ := hx
    refine ⟨g * h, ?_⟩
    group
  | succ k ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    refine ⟨g * u * g⁻¹, ih hu, g * v * g⁻¹, ih hv, ?_⟩
    simp only [commutatorElement_def]
    group

private lemma closure_iterCommSet_normal {G : Type*} [Group G] (a : G) (k : ℕ) :
    (Subgroup.closure (iterCommSet a k)).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hle : Subgroup.closure (iterCommSet a k) ≤
      (Subgroup.closure (iterCommSet a k)).comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro s hs
    exact Subgroup.subset_closure (iterCommSet_conj a k hs g)
  exact hle hx

private lemma closure_iterCommSet_eq_ambDerived {G : Type*} [Group G] (a : G) (k : ℕ) :
    Subgroup.closure (iterCommSet a k) = ambDerived (Subgroup.normalClosure ({a} : Set G)) k := by
  induction k with
  | zero =>
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      exact (inferInstance : (Subgroup.normalClosure ({a} : Set G)).Normal).conj_mem a
        (Subgroup.subset_normalClosure (Set.mem_singleton a)) g
    · let _ : (Subgroup.closure (iterCommSet a 0)).Normal := closure_iterCommSet_normal a 0
      refine Subgroup.normalClosure_le_normal ?_
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Subgroup.subset_closure ⟨1, by group⟩
  | succ k ih =>
    rw [ambDerived, ← ih]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact Subgroup.commutator_mem_commutator (Subgroup.subset_closure hu)
        (Subgroup.subset_closure hv)
    · let K := Subgroup.closure (iterCommSet a (k + 1))
      let _ : K.Normal := closure_iterCommSet_normal a (k + 1)
      let π : G →* G ⧸ K := QuotientGroup.mk' K
      have hpair : ∀ u ∈ iterCommSet a k, ∀ v ∈ iterCommSet a k, π u * π v = π v * π u := by
        intro u hu v hv
        have h1 : π ⁅u, v⁆ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨u, hu, v, hv, rfl⟩)
        rw [map_commutatorElement, commutatorElement_def] at h1
        calc
          π u * π v = π u * π v * (π u)⁻¹ * (π v)⁻¹ * (π v * π u) := by group
          _ = 1 * (π v * π u) := by rw [h1]
          _ = π v * π u := one_mul _
      have hcomm1 : ∀ v ∈ iterCommSet a k,
          Subgroup.closure (iterCommSet a k) ≤ (Subgroup.centralizer {π v}).comap π := by
        intro v hv
        rw [Subgroup.closure_le]
        intro u hu
        rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact (hpair u hu v hv).symm
      have hcomm2 : ∀ x ∈ Subgroup.closure (iterCommSet a k),
          Subgroup.closure (iterCommSet a k) ≤ (Subgroup.centralizer {π x}).comap π := by
        intro x hx
        rw [Subgroup.closure_le]
        intro v hv
        rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact (Subgroup.mem_centralizer_iff.mp (hcomm1 v hv hx) (π v) rfl).symm
      rw [Subgroup.commutator_le]
      intro x hx y hy
      have hxy : π x * π y = π y * π x :=
        Subgroup.mem_centralizer_iff.mp (hcomm2 x hx hy) (π x) rfl
      have h1 : π ⁅x, y⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_def, hxy]
        group
      exact (QuotientGroup.eq_one_iff _).mp h1

/-- First-order formula defining the centralizer of `ambDerived (normalClosure {c}) k`. -/
private noncomputable def centIterFormula {A : Type*} (c : A) (k : ℕ) :
    Language.group[[A]].Formula (Fin 1) :=
  Formula.iAlls (IterIdx k)
    (Term.equal
      (Term.var (Sum.inl (0 : Fin 1)) * (iterCommTerm c k).relabel Sum.inr)
      ((iterCommTerm c k).relabel Sum.inr * Term.var (Sum.inl (0 : Fin 1))))

/-- First-order formula defining the double centralizer of `ambDerived (normalClosure {c}) k`. -/
private noncomputable def doubleCentIterFormula {A : Type*} (c : A) (k : ℕ) :
    Language.group[[A]].Formula (Fin 1) :=
  Formula.iAlls (Fin 1)
    (((centIterFormula c k).relabel Sum.inr).imp
      (Term.equal
        (Term.var (Sum.inl (0 : Fin 1)) * Term.var (Sum.inr (0 : Fin 1)))
        (Term.var (Sum.inr (0 : Fin 1)) * Term.var (Sum.inl (0 : Fin 1)))))

private lemma realize_centIterFormula_iff {G : Type*} [Group G] {A : Set G} (c : A) (k : ℕ)
    (v : Fin 1 → G) :
    (centIterFormula c k).Realize v ↔
      v 0 ∈ Subgroup.centralizer
        (ambDerived (Subgroup.normalClosure ({(c : G)} : Set G)) k : Set G) := by
  rw [← closure_iterCommSet_eq_ambDerived (c : G) k, centralizer_closure_eq,
    Subgroup.mem_centralizer_iff]
  simp only [centIterFormula, Formula.realize_iAlls, Formula.realize_equal,
    TauCeti.Group.realize_coeff_mul, Term.realize_var, Term.realize_relabel, Sum.elim_inl]
  constructor
  · intro h x hx
    obtain ⟨w, rfl⟩ := (exists_realize_iterCommTerm_iff c k x).mpr hx
    have hw := h w
    simpa only [Function.comp_def, Sum.elim_inr] using hw.symm
  · intro h w
    have hw := h ((iterCommTerm c k).realize w)
      ((exists_realize_iterCommTerm_iff c k _).mp ⟨w, rfl⟩)
    simpa only [Function.comp_def, Sum.elim_inr] using hw.symm

private lemma realize_doubleCentIterFormula_iff {G : Type*} [Group G] {A : Set G} (c : A) (k : ℕ)
    (v : Fin 1 → G) :
    (doubleCentIterFormula c k).Realize v ↔
      v 0 ∈ Subgroup.centralizer
        (Subgroup.centralizer
          (ambDerived (Subgroup.normalClosure ({(c : G)} : Set G)) k : Set G) : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  simp only [doubleCentIterFormula, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_relabel, Formula.realize_equal, TauCeti.Group.realize_coeff_mul,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h z hz
    have h1 := h (fun _ ↦ z)
    have hmem : (centIterFormula c k).Realize (Sum.elim v (fun _ : Fin 1 ↦ z) ∘ Sum.inr) :=
      (realize_centIterFormula_iff c k _).mpr hz
    exact (h1 hmem).symm
  · intro h w hw
    have hw0 := (realize_centIterFormula_iff c k _).mp hw
    exact (h (w 0) hw0).symm

private lemma exists_definable_normal_abelian_of_ambDerived {G : Type*} [Group G]
    (a : G) (k : ℕ)
    (hB_comm : IsMulCommutative (ambDerived (Subgroup.normalClosure ({a} : Set G)) k)) :
    ∃ (N : Subgroup G) (_ : N.Normal),
      IsMulCommutative N ∧
      ambDerived (Subgroup.normalClosure ({a} : Set G)) k ≤ N ∧
      ∃ (A : Set G) (φ : Language.group[[A]].Formula (Fin 1)),
        ∀ v : Fin 1 → G, φ.Realize v ↔ v 0 ∈ N := by
  let B := ambDerived (Subgroup.normalClosure ({a} : Set G)) k
  have hB_norm : B.Normal := ambDerived_normal (Subgroup.normalClosure ({a} : Set G)) k
  let C := Subgroup.centralizer (B : Set G)
  have hC_norm : C.Normal := normal_centralizer_of_normal B
  let N := Subgroup.centralizer (C : Set G)
  have hN_norm : N.Normal := normal_centralizer_of_normal C
  have hBN : B ≤ N := by
    intro b hb
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    exact (Subgroup.mem_centralizer_iff.mp hc b hb).symm
  have hBC : B ≤ C := by
    intro b hb
    rw [Subgroup.mem_centralizer_iff]
    intro b' hb'
    exact congrArg Subtype.val (hB_comm.is_comm.comm ⟨b', hb'⟩ ⟨b, hb⟩)
  have hNC : N ≤ C := Subgroup.centralizer_le hBC
  have hN_comm : IsMulCommutative N := by
    refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
    exact (Subgroup.mem_centralizer_iff.mp x.2 y.1 (hNC y.2)).symm
  refine ⟨N, hN_norm, hN_comm, hBN, {a}, doubleCentIterFormula ⟨a, Set.mem_singleton a⟩ k, ?_⟩
  intro v
  exact realize_doubleCentIterFormula_iff ⟨a, Set.mem_singleton a⟩ k v

/-! ### Section 3: Finite-Index Definable Metabelian Subgroup when `G ⧸ N` Is Virtually Abelian -/

private def powGroupTerm {A α : Type*} (t : Language.group[[A]].Term α) :
    ℕ → Language.group[[A]].Term α
  | 0 => 1
  | m + 1 => powGroupTerm t m * t

private lemma realize_powGroupTerm {G : Type*} [Group G] {A : Set G} {α : Type*}
    (t : Language.group[[A]].Term α) (v : α → G) (m : ℕ) :
    (powGroupTerm t m).realize v = (t.realize v) ^ m := by
  induction m with
  | zero => simp only [powGroupTerm, TauCeti.Group.realize_coeff_one, pow_zero]
  | succ m ih => simp only [powGroupTerm, TauCeti.Group.realize_coeff_mul, ih, pow_succ]

private lemma finite_quotient_pow_of_fg_abelian {H : Type*} [Group H] [Group.FG H]
    [hcomm : IsMulCommutative H] {m : ℕ} (hm : 0 < m) :
    let powHom : H →* H :=
      { toFun := fun x ↦ x ^ m
        map_one' := one_pow m
        map_mul' := fun x y ↦ Commute.mul_pow (hcomm.is_comm.comm x y) m }
    Finite (H ⧸ powHom.range) := by
  classical
  intro powHom
  let _ : powHom.range.Normal :=
    ⟨fun x hx g ↦ by rw [hcomm.is_comm.comm g x, mul_inv_cancel_right]; exact hx⟩
  let Q := H ⧸ powHom.range
  let π : H →* Q := QuotientGroup.mk' powHom.range
  have hQ_comm : ∀ x y : Q, x * y = y * x := fun x y ↦
    Quotient.inductionOn₂' x y fun a b ↦ by
      change π (a * b) = π (b * a)
      rw [hcomm.is_comm.comm a b]
  have hQ_pow : ∀ x : Q, x ^ m = 1 := fun x ↦
    Quotient.inductionOn' x fun a ↦ by
      change π (a ^ m) = 1
      exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  have hQ_pow_mod : ∀ (x : Q) (k : ℕ), x ^ k = x ^ (k % m) := fun x k ↦ by
    have hdiv := Nat.div_add_mod k m
    conv_lhs => rw [← hdiv]
    rw [pow_add, pow_mul, hQ_pow x, one_pow, one_mul]
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG H
  let d := S.card
  let f : Fin d → H := fun i ↦ (S.equivFin.symm i).1
  have hgenH : Subgroup.closure (Set.range f) = ⊤ := by
    have hset : Set.range f = (S : Set H) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, f]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (S.equivFin.symm i).2,
        fun hx ↦ ⟨S.equivFin ⟨x, hx⟩, by simp⟩⟩
    rw [hset, hS]
  let ψ : (Fin d → Fin m) → Q := fun c ↦
    ((List.finRange d).map fun i ↦ (π (f i)) ^ (c i).val).prod
  have hlist_mul : ∀ (l : List (Fin d)) (g₁ g₂ : Fin d → Q),
      (l.map fun i ↦ g₁ i * g₂ i).prod = (l.map g₁).prod * (l.map g₂).prod := by
    intro l g₁ g₂
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hcomm_prod : g₂ a * (as.map g₁).prod = (as.map g₁).prod * g₂ a := hQ_comm _ _
      calc
        g₁ a * g₂ a * ((as.map g₁).prod * (as.map g₂).prod)
            = g₁ a * (g₂ a * (as.map g₁).prod) * (as.map g₂).prod := by group
        _ = g₁ a * ((as.map g₁).prod * g₂ a) * (as.map g₂).prod := by rw [hcomm_prod]
        _ = g₁ a * (as.map g₁).prod * (g₂ a * (as.map g₂).prod) := by group
  have hlist_inv : ∀ (l : List (Fin d)) (g₁ : Fin d → Q),
      ((l.map g₁).prod)⁻¹ = (l.map fun i ↦ (g₁ i)⁻¹).prod := by
    intro l g₁
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, mul_inv_rev, ih, hQ_comm]
  have hψ_one : (1 : Q) ∈ Set.range ψ := by
    refine ⟨fun _ ↦ ⟨0, hm⟩, ?_⟩
    simp only [ψ, pow_zero]
    exact List.prod_eq_one fun x hx ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
  have hψ_mul : ∀ {x y : Q}, x ∈ Set.range ψ → y ∈ Set.range ψ → x * y ∈ Set.range ψ := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨fun i ↦ ⟨((c₁ i).val + (c₂ i).val) % m, Nat.mod_lt _ hm⟩, ?_⟩
    simp only [ψ, ← hlist_mul]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [← pow_add, ← hQ_pow_mod]
  have hψ_inv : ∀ {x : Q}, x ∈ Set.range ψ → x⁻¹ ∈ Set.range ψ := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun i ↦ ⟨(m - (c i).val) % m, Nat.mod_lt _ hm⟩, ?_⟩
    simp only [ψ, hlist_inv]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [← hQ_pow_mod]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt (c i).2), hQ_pow]
  let R : Subgroup Q :=
    { carrier := Set.range ψ
      one_mem' := hψ_one
      mul_mem' := hψ_mul
      inv_mem' := hψ_inv }
  have hR_top : R = ⊤ := by
    have hgenQ : Subgroup.closure (Set.range (π ∘ f)) = ⊤ := by
      rw [Set.range_comp, ← MonoidHom.map_closure, hgenH, Subgroup.map_top_of_surjective _
        (QuotientGroup.mk'_surjective powHom.range)]
    rw [eq_top_iff, ← hgenQ, Subgroup.closure_le]
    rintro _ ⟨i₀, rfl⟩
    change π (f i₀) ∈ Set.range ψ
    refine ⟨fun i ↦ if i = i₀ then ⟨1 % m, Nat.mod_lt _ hm⟩ else ⟨0, hm⟩, ?_⟩
    have hprod_single : ∀ (l : List (Fin d)), l.Nodup → i₀ ∈ l →
        (l.map fun i ↦ (π (f i)) ^
          (if i = i₀ then (⟨1 % m, Nat.mod_lt _ hm⟩ : Fin m) else ⟨0, hm⟩).val).prod =
          π (f i₀) := by
      intro l hnd hi₀
      induction l with
      | nil => cases hi₀
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons]
        by_cases ha : a = i₀
        · subst ha
          have htail : (as.map fun i ↦ (π (f i)) ^
              (if i = a then (⟨1 % m, Nat.mod_lt _ hm⟩ : Fin m) else ⟨0, hm⟩).val).prod = 1 := by
            apply List.prod_eq_one
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have hne : i ≠ a := fun heq ↦ hnd.1 (heq ▸ hi)
            simp only [hne, ↓reduceIte, pow_zero]
          rw [htail, mul_one]
          simp only [↓reduceIte, ← hQ_pow_mod, pow_one]
        · have hi₀' : i₀ ∈ as := (List.mem_cons.mp hi₀).resolve_left (Ne.symm ha)
          rw [ih hnd.2 hi₀']
          simp only [ha, ↓reduceIte, pow_zero, one_mul]
    exact hprod_single (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i₀)
  have hsurj : Function.Surjective ψ := fun q ↦ by
    have hq : q ∈ R := hR_top ▸ Subgroup.mem_top q
    exact hq
  exact Finite.of_surjective ψ hsurj

private lemma interpretable_int_of_definable_normal_abelian_virtuallyAbelian_quot
    {G : Type*} [Group G] [Group.FG G] (hva : ¬ Group.IsVirtuallyAbelian G)
    (N : Subgroup G) [N.Normal] (hN_comm : IsMulCommutative N)
    (A : Set G) (φN : Language.group[[A]].Formula (Fin 1))
    (hφN : ∀ v : Fin 1 → G, φN.Realize v ↔ v 0 ∈ N)
    (hQ_va : Group.IsVirtuallyAbelian (G ⧸ N)) :
    Interpretable Language.ring ℤ Language.group G := by
  classical
  let πN : G →* G ⧸ N := QuotientGroup.mk' N
  have hπN_surj : Function.Surjective πN := QuotientGroup.mk'_surjective N
  have hQ_fg : Group.FG (G ⧸ N) := Group.fg_of_surjective hπN_surj
  obtain ⟨H₁, hH₁_comm, hH₁_fi⟩ := hQ_va
  let _ : H₁.FiniteIndex := hH₁_fi
  let H₀ : Subgroup (G ⧸ N) := H₁.normalCore
  let _ : H₀.Normal := Subgroup.normalCore_normal H₁
  let _ : H₀.FiniteIndex := Subgroup.finiteIndex_normalCore H₁
  have hH₀_comm : IsMulCommutative H₀ := by
    refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
    change (x : G ⧸ N) * (y : G ⧸ N) = (y : G ⧸ N) * (x : G ⧸ N)
    exact congrArg Subtype.val
      (hH₁_comm.is_comm.comm ⟨x.1, Subgroup.normalCore_le H₁ x.2⟩
        ⟨y.1, Subgroup.normalCore_le H₁ y.2⟩)
  let _ : Group.FG H₀ := Subgroup.fg_of_index_ne_zero H₀
  let m : ℕ := H₀.index
  have hm_pos : 0 < m := Nat.pos_of_ne_zero Subgroup.index_ne_zero
  have hpow_mem : ∀ q : G ⧸ N, q ^ m ∈ H₀ := fun q ↦ by
    let Q₂ := (G ⧸ N) ⧸ H₀
    have hcard : Nat.card Q₂ = m := rfl
    have h1 : (QuotientGroup.mk' H₀ q) ^ m = 1 := hcard ▸ pow_card_eq_one'
    rw [← map_pow] at h1
    exact (QuotientGroup.eq_one_iff _).mp h1
  let powHom : H₀ →* H₀ :=
    { toFun := fun x ↦ x ^ m
      map_one' := one_pow m
      map_mul' := fun x y ↦ Commute.mul_pow (hH₀_comm.is_comm.comm x y) m }
  let _ : powHom.range.Normal :=
    ⟨fun x hx g ↦ by rw [hH₀_comm.is_comm.comm g x, mul_inv_cancel_right]; exact hx⟩
  have hfin_coset : Finite (H₀ ⧸ powHom.range) :=
    finite_quotient_pow_of_fg_abelian (H := H₀) hm_pos
  let _ : Fintype (H₀ ⧸ powHom.range) := Fintype.ofFinite _
  let K₀ : Subgroup G := H₀.comap πN
  have hK₀_fi : K₀.FiniteIndex := by
    have hquot_fin : Finite (G ⧸ K₀) := by
      let qMap : G ⧸ K₀ → (G ⧸ N) ⧸ H₀ :=
        Quotient.lift (fun g : G ↦ (πN g : (G ⧸ N) ⧸ H₀)) fun g₁ g₂ hrel ↦ by
          have hmem : g₁⁻¹ * g₂ ∈ K₀ := (QuotientGroup.leftRel_apply).mp hrel
          exact QuotientGroup.eq.mpr
            (by simpa only [K₀, Subgroup.mem_comap, map_mul, map_inv] using hmem)
      have hinj : Function.Injective qMap := fun x y hxy ↦
        Quotient.inductionOn₂' x y (fun g₁ g₂ h ↦ by
          have hmem : (πN g₁)⁻¹ * πN g₂ ∈ H₀ := QuotientGroup.eq.mp h
          exact QuotientGroup.eq.mpr (show πN (g₁⁻¹ * g₂) ∈ H₀ by
            simpa only [map_mul, map_inv] using hmem)) hxy
      exact Finite.of_injective qMap hinj
    exact Subgroup.finiteIndex_of_finite_quotient
  let _ : K₀.FiniteIndex := hK₀_fi
  let _ : Group.FG K₀ := Subgroup.fg_of_index_ne_zero K₀
  have hK₀_metab : IsMulCommutative (commutator K₀) := by
    refine ⟨⟨fun x y ↦ Subtype.ext (Subtype.ext ?_)⟩⟩
    have hmemN : ∀ z ∈ commutator K₀, (z : G) ∈ N := fun z hz ↦ by
      have hcomm_triv : (commutator K₀).map (πN.comp K₀.subtype) = ⊥ := by
        change (⁅(⊤ : Subgroup K₀), (⊤ : Subgroup K₀)⁆).map (πN.comp K₀.subtype) = ⊥
        rw [Subgroup.map_commutator, eq_bot_iff, Subgroup.commutator_le]
        rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
        have hab : πN a.1 * πN b.1 = πN b.1 * πN a.1 :=
          congrArg Subtype.val (hH₀_comm.is_comm.comm ⟨πN a.1, a.2⟩ ⟨πN b.1, b.2⟩)
        simp only [Subgroup.mem_bot, commutatorElement_def, MonoidHom.comp_apply,
          Subgroup.coe_subtype, hab]
        group
      have h1 : πN (z : G) ∈ (⊥ : Subgroup (G ⧸ N)) :=
        hcomm_triv ▸ Subgroup.mem_map_of_mem (πN.comp K₀.subtype) hz
      exact (QuotientGroup.eq_one_iff _).mp (Subgroup.mem_bot.mp h1)
    change (x.1 : G) * (y.1 : G) = (y.1 : G) * (x.1 : G)
    exact congrArg Subtype.val
      (hN_comm.is_comm.comm ⟨x.1.1, hmemN x.1 x.2⟩ ⟨y.1.1, hmemN y.1 y.2⟩)
  have hK₀_not_va : ¬ Group.IsVirtuallyAbelian K₀ := by
    intro hKva
    obtain ⟨A₀, hA₀_comm, hA₀_fi⟩ := hKva
    let _ : A₀.FiniteIndex := hA₀_fi
    let A_G : Subgroup G := A₀.map K₀.subtype
    have hAG_comm : IsMulCommutative A_G := by
      refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
      obtain ⟨a, ha, hax⟩ := x.2
      obtain ⟨b, hb, hby⟩ := y.2
      change (x : G) * (y : G) = (y : G) * (x : G)
      rw [← hax, ← hby]
      change (a : G) * (b : G) = (b : G) * (a : G)
      exact congrArg (fun z : K₀ ↦ (z : G)) (congrArg Subtype.val
        (hA₀_comm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩))
    have hAG_fi : A_G.FiniteIndex := by
      have hidx : A_G.index = A₀.index * K₀.index := by
        have hrel := Subgroup.relIndex_mul_index (H := A_G) (K := K₀)
          (by rintro _ ⟨a, _, rfl⟩; exact a.2)
        have hrel_eq : A_G.relIndex K₀ = A₀.index := by
          rw [Subgroup.relIndex]
          have hsub_eq : A_G.subgroupOf K₀ = A₀ := by
            ext x
            constructor
            · rintro ⟨a, ha, hax⟩
              have hEq : a = x := Subtype.ext hax
              exact hEq ▸ ha
            · intro hx
              exact ⟨x, hx, rfl⟩
          rw [hsub_eq]
        rw [← hrel_eq, hrel]
      exact ⟨by rw [hidx]; exact mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero⟩
    exact hva ⟨A_G, hAG_comm, hAG_fi⟩
  -- Pick finitely many coset representatives of `H₀ ⧸ powHom.range` lifted to `K₀`
  let eC := Fintype.equivFin (H₀ ⧸ powHom.range)
  let s := Fintype.card (H₀ ⧸ powHom.range)
  have hrep_ex : ∀ j : Fin s, ∃ g : G, ∃ hg : πN g ∈ H₀,
      QuotientGroup.mk' powHom.range ⟨πN g, hg⟩ = eC.symm j := fun j ↦ by
    obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective powHom.range (eC.symm j)
    obtain ⟨g, hg⟩ := hπN_surj h.1
    refine ⟨g, hg.symm ▸ h.2, ?_⟩
    have heq : (⟨πN g, hg.symm ▸ h.2⟩ : H₀) = h := Subtype.ext hg
    rw [heq, hh]
  choose t ht_mem ht_spec using hrep_ex
  have hmem_K₀_iff : ∀ g : G, g ∈ K₀ ↔
      ∃ j : Fin s, ∃ y : G, ∃ z : G, z ∈ N ∧ g = t j * y ^ m * z := by
    intro g
    constructor
    · intro hg
      let j : Fin s := eC (QuotientGroup.mk' powHom.range ⟨πN g, hg⟩)
      have heq_q : QuotientGroup.mk' powHom.range ⟨πN (t j), ht_mem j⟩ =
          QuotientGroup.mk' powHom.range ⟨πN g, hg⟩ := by
        rw [ht_spec j, eC.symm_apply_apply]
      have hdiff : (⟨πN (t j), ht_mem j⟩ : H₀)⁻¹ * ⟨πN g, hg⟩ ∈ powHom.range :=
        QuotientGroup.eq.mp heq_q
      obtain ⟨h, hh⟩ := hdiff
      obtain ⟨y, hy⟩ := hπN_surj h.1
      let z : G := (t j * y ^ m)⁻¹ * g
      have hzN : z ∈ N := by
        apply (QuotientGroup.eq_one_iff z).mp
        have hh' : (πN (t j))⁻¹ * πN g = (πN y) ^ m := by
          have := congrArg Subtype.val hh
          simpa only [powHom, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_pow,
            Subgroup.coe_mul, Subgroup.coe_inv, hy] using this.symm
        change πN ((t j * y ^ m)⁻¹ * g) = 1
        rw [map_mul, map_inv, map_mul, map_pow, mul_inv_rev]
        calc
          ((πN y) ^ m)⁻¹ * (πN (t j))⁻¹ * πN g
              = ((πN y) ^ m)⁻¹ * ((πN (t j))⁻¹ * πN g) := by group
          _ = ((πN y) ^ m)⁻¹ * (πN y) ^ m := by rw [hh']
          _ = 1 := inv_mul_cancel _
      exact ⟨j, y, z, hzN, by simp only [z]; group⟩
    · rintro ⟨j, y, z, hzN, rfl⟩
      change πN (t j * y ^ m * z) ∈ H₀
      have hz1 : πN z = 1 := (QuotientGroup.eq_one_iff z).mpr hzN
      rw [map_mul, map_mul, map_pow, hz1, mul_one]
      exact H₀.mul_mem (ht_mem j) (hpow_mem (πN y))
  -- Build a first-order defining formula for `K₀` over `A' := A ∪ Set.range t`
  let A' : Set G := A ∪ Set.range t
  have hAA' : A ⊆ A' := Set.subset_union_left
  let φN' : Language.group[[A']].Formula (Fin 1) :=
    (Language.group.lhomWithConstantsMap (Set.inclusion hAA')).onFormula φN
  have hφN' : ∀ v : Fin 1 → G, φN'.Realize v ↔ v 0 ∈ N := fun v ↦ by
    rw [LHom.realize_onFormula, hφN]
  let cT : Fin s → A' := fun j ↦ ⟨t j, Or.inr ⟨j, rfl⟩⟩
  let branchF : Fin s → Language.group[[A']].Formula (Fin 1) := fun j ↦
    Formula.iExs (Fin 2)
      (substGroupFormula1 φN' (Term.var (Sum.inr (1 : Fin 2))) ⊓
        Term.equal (Term.var (Sum.inl (0 : Fin 1)))
          (Term.func (l := 0) (Sum.inr (cT j)) Fin.elim0 *
            powGroupTerm (Term.var (Sum.inr (0 : Fin 2))) m *
            Term.var (Sum.inr (1 : Fin 2))))
  let φK : Language.group[[A']].Formula (Fin 1) :=
    (List.finRange s).foldr (fun j acc ↦ branchF j ⊔ acc) ⊥
  have hφK : ∀ v : Fin 1 → G, φK.Realize v ↔ v 0 ∈ K₀ := fun v ↦ by
    have hfold : ∀ (l : List (Fin s)),
        (l.foldr (fun j acc ↦ branchF j ⊔ acc) ⊥).Realize v ↔
          ∃ j ∈ l, (branchF j).Realize v := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.foldr_cons, Formula.realize_sup, ih, List.mem_cons, exists_eq_or_imp]
    rw [hfold, hmem_K₀_iff]
    constructor
    · rintro ⟨j, _, hj⟩
      rw [Formula.realize_iExs] at hj
      obtain ⟨w, hw⟩ := hj
      simp only [Formula.realize_inf, realize_substGroupFormula1_iff, hφN', Formula.realize_equal,
        TauCeti.Group.realize_coeff_mul, realize_powGroupTerm, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr] at hw
      exact ⟨j, w 0, w 1, hw.1, hw.2⟩
    · rintro ⟨j, y, z, hzN, hEq⟩
      refine ⟨j, List.mem_finRange j, ?_⟩
      rw [Formula.realize_iExs]
      refine ⟨![y, z], ?_⟩
      simp only [Formula.realize_inf, realize_substGroupFormula1_iff, hφN', Formula.realize_equal,
        TauCeti.Group.realize_coeff_mul, realize_powGroupTerm, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hzN, hEq⟩
  have hK₀_int : Interpretable Language.ring ℤ Language.group K₀ :=
    interpretable_int_of_fg_metabelian hK₀_not_va
  exact hK₀_int.trans (interpretable_subgroup_of_definable K₀ A' φK hφK)

/-! ### Section 4: Strong Induction on Sum of Generator Normal-Closure Derived Lengths -/

private lemma map_normalClosure_eq_of_surjective {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (hf : Function.Surjective f) (a : G) :
    (Subgroup.normalClosure ({a} : Set G)).map f = Subgroup.normalClosure ({f a} : Set G') := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    let _ : ((Subgroup.normalClosure ({f a} : Set G')).comap f).Normal :=
      Subgroup.Normal.comap inferInstance f
    refine Subgroup.normalClosure_le_normal ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Subgroup.subset_normalClosure (Set.mem_singleton (f a))
  · let _ : ((Subgroup.normalClosure ({a} : Set G)).map f).Normal :=
      Subgroup.Normal.map inferInstance f hf
    refine Subgroup.normalClosure_le_normal ?_
    rintro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact Subgroup.mem_map_of_mem f (Subgroup.subset_normalClosure (Set.mem_singleton a))

private theorem interpretable_int_of_fg_solvable_aux :
    ∀ (M : ℕ) (G : Type) [Group G] [Group.IsSolvable G] {r : ℕ} (g : Fin r → G),
      Subgroup.closure (Set.range g) = ⊤ →
      (∑ i : Fin r, ambDerivedLen (Subgroup.normalClosure ({g i} : Set G))) = M →
      ¬ Group.IsVirtuallyAbelian G →
      Interpretable Language.ring ℤ Language.group G := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro G _ _ r g hgen hM hva
    have hfg : Group.FG G := Group.fg_iff.mpr ⟨Set.range g, hgen, Set.finite_range g⟩
    by_cases hall : ∀ i : Fin r, ambDerivedLen (Subgroup.normalClosure ({g i} : Set G)) ≤ 1
    · have hnilp : Group.IsNilpotent G :=
        isNilpotent_of_normalClosure_abelian g hgen
          (fun i ↦ isMulCommutative_of_ambDerivedLen_le_one (hall i))
      have hvn : Group.IsVirtuallyNilpotent G :=
        ⟨⊤, Group.isNilpotent_top.mpr hnilp, inferInstance⟩
      exact interpretable_int_of_fg_virtuallyNilpotent hvn hva
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
      have h2 : 2 ≤ ambDerivedLen (Subgroup.normalClosure ({g i₀} : Set G)) := by omega
      let k := ambDerivedLen (Subgroup.normalClosure ({g i₀} : Set G)) - 1
      have hB_comm : IsMulCommutative
          (ambDerived (Subgroup.normalClosure ({g i₀} : Set G)) k) := by
        apply isMulCommutative_of_commutator_eq_bot
        have hk1 : k + 1 = ambDerivedLen (Subgroup.normalClosure ({g i₀} : Set G)) := by omega
        change ambDerived (Subgroup.normalClosure ({g i₀} : Set G)) (k + 1) = ⊥
        rw [hk1]
        exact ambDerived_len_eq_bot _
      obtain ⟨N, hN_norm, hN_comm, hBN, A, φN, hφN⟩ :=
        exists_definable_normal_abelian_of_ambDerived (g i₀) k hB_comm
      let _ : N.Normal := hN_norm
      by_cases hQ_va : Group.IsVirtuallyAbelian (G ⧸ N)
      · exact interpretable_int_of_definable_normal_abelian_virtuallyAbelian_quot
          hva N hN_comm A φN hφN hQ_va
      · let πN : G →* G ⧸ N := QuotientGroup.mk' N
        let g' : Fin r → G ⧸ N := πN ∘ g
        have hgen' : Subgroup.closure (Set.range g') = ⊤ := by
          rw [Set.range_comp, ← MonoidHom.map_closure, hgen,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
        have hle_i : ∀ i : Fin r,
            ambDerivedLen (Subgroup.normalClosure ({g' i} : Set (G ⧸ N))) ≤
              ambDerivedLen (Subgroup.normalClosure ({g i} : Set G)) := fun i ↦ by
          rw [show g' i = πN (g i) from rfl,
            ← map_normalClosure_eq_of_surjective πN (QuotientGroup.mk'_surjective N) (g i)]
          exact ambDerivedLen_map_le _ πN
        have hlt_i0 :
            ambDerivedLen (Subgroup.normalClosure ({g' i₀} : Set (G ⧸ N))) <
              ambDerivedLen (Subgroup.normalClosure ({g i₀} : Set G)) := by
          rw [show g' i₀ = πN (g i₀) from rfl,
            ← map_normalClosure_eq_of_surjective πN (QuotientGroup.mk'_surjective N) (g i₀)]
          exact ambDerivedLen_map_lt _ N h2 hBN
        have hsum_lt :
            (∑ i : Fin r, ambDerivedLen (Subgroup.normalClosure ({g' i} : Set (G ⧸ N)))) < M := by
          rw [← hM]
          exact Finset.sum_lt_sum (fun i _ ↦ hle_i i) ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
        have hQ_int : Interpretable Language.ring ℤ Language.group (G ⧸ N) :=
          ih _ hsum_lt (G ⧸ N) g' hgen' rfl hQ_va
        exact hQ_int.trans (interpretable_quotient_of_definable N A φN hφN)

/-- **Noskov's solvable group interpretability theorem** (proved under standard Lean axioms):
every finitely generated non-virtually-abelian solvable group `G : Type` interprets `ℤ` with
parameters. -/
theorem noskov_solvable_group_int_proof :
    ∀ (G : Type) [Group G] [Group.FG G] [Group.IsSolvable G],
      ¬ Group.IsVirtuallyAbelian G → Interpretable Language.ring ℤ Language.group G := by
  intro G _ hfg _ hva
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG G
  let g : Fin S.card → G := fun i ↦ (S.equivFin.symm i).1
  have hgen : Subgroup.closure (Set.range g) = ⊤ := by
    have hset : Set.range g = (S : Set G) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, g]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (S.equivFin.symm i).2,
        fun hx ↦ ⟨S.equivFin ⟨x, hx⟩, by simp⟩⟩
    rw [hset, hS]
  exact interpretable_int_of_fg_solvable_aux _ G g hgen rfl hva

end Group
