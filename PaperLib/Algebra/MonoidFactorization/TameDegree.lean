module

public import PaperLib.Algebra.MonoidFactorization.CatenaryDegree

import PaperLib.Algebra.Group.Equiv.FinsuppAut

/-!
# Tame Degree of Commutative Monoids

This module develops the local and global tame degrees of additive commutative monoids, proving
the fundamental inequality `catenaryDegree M ≤ tameDegree M`, the characterization of factoriality
(`tameDegree M = 0`), the minimal-multiple characterization of the local tame degree, invariance
under additive equivalences and unit reduction, binary product and prime-splitting formulas, and
explicit computations for `ℕ` and the numerical cusp monoid `⟨2, 3⟩_ℕ`.

## Main declarations

- `AddCommMonoid.localTameDegree`, `AddCommMonoid.localTameDegree_def`,
  `AddCommMonoid.localTameDegree_le_iff`, `AddCommMonoid.localTameDegree_le_natCast_iff`,
  `AddCommMonoid.natCast_lt_localTameDegree_iff`, `AddCommMonoid.localTameDegree_eq_zero_iff`,
  `AddCommMonoid.two_le_localTameDegree_of_pos`: local tame degree at a reduced atom.
- `AddCommMonoid.tameDegree`, `AddCommMonoid.tameDegree_def`,
  `AddCommMonoid.localTameDegree_le_tameDegree`, `AddCommMonoid.tameDegree_le_iff`,
  `AddCommMonoid.tameDegree_le_natCast_iff`, `AddCommMonoid.two_le_tameDegree_of_pos`,
  `AddCommMonoid.catenaryDegree_le_tameDegree`,
  `AddCommMonoid.tameDegree_eq_zero_of_isUniqueFactorizationAddMonoid`,
  `AddCommMonoid.tameDegree_eq_zero_iff_isUniqueFactorizationAddMonoid`: global tame degree,
  comparison with the catenary degree, and characterization of unique factorization.
- `AddCommMonoid.localTameDegree_le_natCast_iff_minimal`,
  `AddCommMonoid.localTameDegree_toReduced_le_natCast_iff`: minimal-multiple characterization of
  the local tame degree.
- `AddEquiv.localTameDegree_congr`, `AddEquiv.tameDegree_congr`,
  `AddCommMonoid.reducedAddMonoid_tameDegree`, `AddCommMonoid.tameDegree_prod`,
  `AddCommMonoid.tameDegree_finsupp_prod`,
  `AddCommMonoid.tameDegree_eq_tameDegree_submonoid_of_primes`: invariance, direct-product, and
  prime-splitting formulas.
- `AddCommMonoid.tameDegree_nat`, `AddCommMonoid.tameDegree_cuspSubmonoid`: explicit tame degrees
  `0` and `3`.
-/

@[expose] public section

open Function PaperLib
open _root_.PaperLib.AddCommMonoid

/-! ### Local and Global Tame Degree -/

namespace AddCommMonoid

section LocalAndGlobal

variable {M : Type*} [AddCommMonoid M]

private lemma single_one_le_iff {α : Type*} (a : α) (f : α →₀ ℕ) :
    Finsupp.single a 1 ≤ f ↔ 1 ≤ f a := by
  classical
  constructor
  · intro h
    simpa only [Finsupp.single_eq_same] using h a
  · intro h b
    by_cases hb : b = a
    · subst hb; simpa only [Finsupp.single_eq_same] using h
    · simp only [Finsupp.single_eq_of_ne hb, Nat.zero_le]

/-- The local tame degree `t(M, a) : ℕ∞` of an additive commutative monoid `M` at a reduced atom
`a : {u : ReducedAddMonoid M // AddIrreducible u}`, defined as the infimum of all `N : ℕ∞` such
that whenever an element `x : M` admits a factorization containing `a`, every factorization `z` of
`x` lies at distance at most `N` from some factorization `w` of `x` containing `a`. -/
noncomputable def localTameDegree (a : {u : ReducedAddMonoid M // AddIrreducible u}) : ℕ∞ :=
  sInf { N : ℕ∞ | ∀ (x : M) (z : AddFactorization M),
    z ∈ addFactorizationsOf x →
    (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) →
    ∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w ∧
      (addFactorizationDist z w : ℕ∞) ≤ N }

/-- Definitional unfolding of `AddCommMonoid.localTameDegree`. -/
lemma localTameDegree_def (a : {u : ReducedAddMonoid M // AddIrreducible u}) :
    localTameDegree a =
      sInf { N : ℕ∞ | ∀ (x : M) (z : AddFactorization M),
        z ∈ addFactorizationsOf x →
        (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) →
        ∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w ∧
          (addFactorizationDist z w : ℕ∞) ≤ N } := rfl

/-- Upper-bound characterization of `localTameDegree a` for any `N : ℕ∞`. -/
theorem localTameDegree_le_iff {a : {u : ReducedAddMonoid M // AddIrreducible u}} {N : ℕ∞} :
    localTameDegree a ≤ N ↔
      ∀ (x : M) (z : AddFactorization M),
        z ∈ addFactorizationsOf x →
        (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) →
        ∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w ∧
          (addFactorizationDist z w : ℕ∞) ≤ N := by
  let S : Set ℕ∞ :=
    { N' : ℕ∞ | ∀ (x : M) (z : AddFactorization M),
      z ∈ addFactorizationsOf x →
      (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) →
      ∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w ∧
        (addFactorizationDist z w : ℕ∞) ≤ N' }
  have htop : ⊤ ∈ S := fun x z _ ⟨w, hw, hle⟩ ↦ ⟨w, hw, hle, le_top⟩
  refine ⟨fun hle x z hz hex ↦ ?_, fun hN ↦ sInf_le hN⟩
  obtain ⟨w, hw, hsingle, hdist⟩ := csInf_mem ⟨⊤, htop⟩ x z hz hex
  exact ⟨w, hw, hsingle, hdist.trans hle⟩

/-- Upper-bound characterization of `localTameDegree a ≤ (m : ℕ∞)` for `m : ℕ`. -/
theorem localTameDegree_le_natCast_iff {a : {u : ReducedAddMonoid M // AddIrreducible u}}
    {m : ℕ} :
    localTameDegree a ≤ (m : ℕ∞) ↔
      ∀ (x : M) (z : AddFactorization M),
        z ∈ addFactorizationsOf x →
        (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) →
        ∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w ∧
          addFactorizationDist z w ≤ m := by
  rw [localTameDegree_le_iff]
  simp only [Nat.cast_le]

/-- Lower-bound characterization `(m : ℕ∞) < localTameDegree a` for `m : ℕ`. -/
theorem natCast_lt_localTameDegree_iff {a : {u : ReducedAddMonoid M // AddIrreducible u}}
    {m : ℕ} :
    (m : ℕ∞) < localTameDegree a ↔
      ∃ (x : M) (z : AddFactorization M),
        z ∈ addFactorizationsOf x ∧
        (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) ∧
        ∀ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w →
          m < addFactorizationDist z w := by
  rw [← not_le, localTameDegree_le_natCast_iff]
  push Not
  rfl

/-- A reduced atom `a` has local tame degree `0` if and only if whenever an element `x : M` has a
factorization containing `a`, every factorization of `x` contains `a`. -/
theorem localTameDegree_eq_zero_iff {a : {u : ReducedAddMonoid M // AddIrreducible u}} :
    localTameDegree a = 0 ↔
      ∀ (x : M) (z : AddFactorization M),
        z ∈ addFactorizationsOf x →
        (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) →
        Finsupp.single a 1 ≤ z := by
  rw [← le_zero_iff, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, localTameDegree_le_natCast_iff]
  constructor
  · intro h x z hz hex
    obtain ⟨w, _, hsingle, hdist⟩ := h x z hz hex
    rw [Nat.le_zero, addFactorizationDist_eq_zero_iff] at hdist
    exact hdist ▸ hsingle
  · intro h x z hz hex
    exact ⟨z, hz, h x z hz hex, by simp⟩

/-- In a cancellative monoid, every nonzero local tame degree is at least `2`. -/
theorem two_le_localTameDegree_of_pos [IsCancelAdd M]
    {a : {u : ReducedAddMonoid M // AddIrreducible u}} (ha : 0 < localTameDegree a) :
    2 ≤ localTameDegree a := by
  by_contra! hlt
  have hle1 : localTameDegree a ≤ ((1 : ℕ) : ℕ∞) := Order.le_of_lt_succ hlt
  rw [localTameDegree_le_natCast_iff] at hle1
  have hz0 : localTameDegree a = 0 := localTameDegree_eq_zero_iff.mpr fun x z hz hex ↦ by
    obtain ⟨w, hw, hsingle, hdist⟩ := hle1 x z hz hex
    have heq : z = w := eq_of_mem_addFactorizationsOf_of_addFactorizationDist_le_one hz hw hdist
    exact heq ▸ hsingle
  exact ha.ne' hz0

variable (M) in
/-- The global tame degree `t(M) : ℕ∞` of an additive commutative monoid `M`, defined as the
supremum of all local tame degrees `localTameDegree a` over reduced atoms `a` of `M`. -/
noncomputable def tameDegree : ℕ∞ :=
  ⨆ a : {u : ReducedAddMonoid M // AddIrreducible u}, localTameDegree a

variable (M) in
/-- Definitional unfolding of `AddCommMonoid.tameDegree`. -/
lemma tameDegree_def :
    tameDegree M =
      ⨆ a : {u : ReducedAddMonoid M // AddIrreducible u}, localTameDegree a := rfl

/-- Every local tame degree is at most the global tame degree of `M`. -/
theorem localTameDegree_le_tameDegree (a : {u : ReducedAddMonoid M // AddIrreducible u}) :
    localTameDegree a ≤ tameDegree M := by
  rw [tameDegree_def]
  exact le_iSup (fun b ↦ localTameDegree b) a

/-- Upper-bound characterization of `tameDegree M ≤ N` for any `N : ℕ∞`. -/
theorem tameDegree_le_iff {N : ℕ∞} :
    tameDegree M ≤ N ↔
      ∀ a : {u : ReducedAddMonoid M // AddIrreducible u}, localTameDegree a ≤ N := by
  rw [tameDegree_def, iSup_le_iff]

/-- Upper-bound characterization of `tameDegree M ≤ (m : ℕ∞)` for `m : ℕ`. -/
theorem tameDegree_le_natCast_iff {m : ℕ} :
    tameDegree M ≤ (m : ℕ∞) ↔
      ∀ (a : {u : ReducedAddMonoid M // AddIrreducible u}) (x : M) (z : AddFactorization M),
        z ∈ addFactorizationsOf x →
        (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) →
        ∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w ∧
          addFactorizationDist z w ≤ m := by
  simp only [tameDegree_le_iff, localTameDegree_le_natCast_iff]

/-- In a cancellative monoid, a strictly positive global tame degree is at least `2`. -/
theorem two_le_tameDegree_of_pos [IsCancelAdd M] (hM : 0 < tameDegree M) :
    2 ≤ tameDegree M := by
  have hex : ∃ a : {u : ReducedAddMonoid M // AddIrreducible u}, 0 < localTameDegree a := by
    by_contra! h0
    have hz : tameDegree M = 0 := by
      rw [tameDegree_def, ENat.iSup_eq_zero]
      exact fun a ↦ le_zero_iff.mp (h0 a)
    exact hM.ne' hz
  obtain ⟨a, ha⟩ := hex
  exact (two_le_localTameDegree_of_pos ha).trans (localTameDegree_le_tameDegree a)

private lemma isChainConnected_of_toReduced_eq {x y : M} (hxy : toReduced x = toReduced y)
    {m : ℕ} {z₁ z₂ : AddFactorization M} (h : IsChainConnected x m z₁ z₂) :
    IsChainConnected y m z₁ z₂ := by
  obtain ⟨k, γ, h0, hlast, hmem, hdist⟩ := h
  refine ⟨k, γ, h0, hlast, fun i ↦ ?_, hdist⟩
  have hmi := hmem i
  rwa [mem_addFactorizationsOf_iff, ← hxy, ← mem_addFactorizationsOf_iff]

/-- In a cancellative additive commutative monoid, the catenary degree is at most the tame degree:
`catenaryDegree M ≤ tameDegree M`. -/
theorem catenaryDegree_le_tameDegree [IsCancelAdd M] :
    catenaryDegree M ≤ tameDegree M := by
  rcases eq_top_or_lt_top (tameDegree M) with htop | hlt
  · rw [htop]; exact le_top
  lift tameDegree M to ℕ using hlt.ne with N hN
  have htame : ∀ (a : {u : ReducedAddMonoid M // AddIrreducible u}) (x : M)
      (z : AddFactorization M), z ∈ addFactorizationsOf x →
      (∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w) →
      ∃ w ∈ addFactorizationsOf x, Finsupp.single a 1 ≤ w ∧ addFactorizationDist z w ≤ N :=
    tameDegree_le_natCast_iff.mp hN.symm.le
  rw [catenaryDegree_le_natCast_iff]
  have hind : ∀ (n : ℕ) (x : M) (z₁ z₂ : AddFactorization M),
      addFactorizationLength M z₁ = n →
      z₁ ∈ addFactorizationsOf x → z₂ ∈ addFactorizationsOf x →
      IsChainConnected x N z₁ z₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x z₁ z₂ hlen hz₁ hz₂
      by_cases hn0 : n = 0
      · have hz₁0 : z₁ = 0 := addFactorizationLength_eq_zero_iff.mp (hlen.trans hn0)
        have hx_unit : IsAddUnit x := by
          have hz1_map := mem_addFactorizationsOf_iff.mp hz₁
          rw [hz₁0, map_zero] at hz1_map
          exact toReduced_eq_zero_iff.mp hz1_map.symm
        have hz₂0 : z₂ = 0 := by
          rw [PaperLib.IsAddUnit.addFactorizationsOf_eq hx_unit, Set.mem_singleton_iff] at hz₂
          exact hz₂
        rw [hz₁0, hz₂0]
        exact IsChainConnected.refl (hz₁0 ▸ hz₁)
      · have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ hn0 (by rw [← hlen, h0, map_zero])
        obtain ⟨a, ha_supp⟩ := Finsupp.support_nonempty_iff.mpr hz₁_ne
        have ha_le_z₁ : Finsupp.single a 1 ≤ z₁ :=
          (single_one_le_iff a z₁).mpr (Nat.succ_le_of_lt
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_supp)))
        obtain ⟨w, hw, ha_le_w, hdist_z₂w⟩ := htame a x z₂ hz₂ ⟨z₁, hz₁, ha_le_z₁⟩
        obtain ⟨z₁', hz₁'⟩ := exists_add_of_le ha_le_z₁
        obtain ⟨w', hw'⟩ := exists_add_of_le ha_le_w
        have hmap_eq : addFactorizationMap M z₁' = addFactorizationMap M w' := by
          have hsum : a.1 + addFactorizationMap M z₁' = a.1 + addFactorizationMap M w' := by
            rw [← one_nsmul a.1, ← addFactorizationMap_single, ← map_add, ← hz₁',
              mem_addFactorizationsOf_iff.mp hz₁, ← mem_addFactorizationsOf_iff.mp hw, hw',
              map_add, addFactorizationMap_single, one_nsmul]
          exact add_left_cancel hsum
        obtain ⟨y, hy⟩ := toReduced_surjective (addFactorizationMap M z₁')
        have hlen_lt : addFactorizationLength M z₁' < n := by
          have hadd : 1 + addFactorizationLength M z₁' = n := by
            rw [← addFactorizationLength_single a 1, ← map_add, ← hz₁', hlen]
          omega
        have hconn' : IsChainConnected y N z₁' w' :=
          ih (addFactorizationLength M z₁') hlen_lt y z₁' w' rfl
            (mem_addFactorizationsOf_iff.mpr hy.symm)
            (mem_addFactorizationsOf_iff.mpr (hmap_eq.symm.trans hy.symm))
        obtain ⟨a₀, ha₀⟩ := toReduced_surjective a.1
        have ha₀_mem : Finsupp.single a 1 ∈ addFactorizationsOf a₀ :=
          mem_addFactorizationsOf_iff.mpr (by rw [addFactorizationMap_single, one_nsmul, ha₀])
        have hred_eq : toReduced (a₀ + y) = toReduced x := by
          rw [map_add, ha₀, hy, ← one_nsmul a.1, ← addFactorizationMap_single, ← map_add, ← hz₁']
          exact mem_addFactorizationsOf_iff.mp hz₁
        have hconn_z₁w : IsChainConnected x N z₁ w := by
          rw [hz₁', hw']
          exact isChainConnected_of_toReduced_eq hred_eq (hconn'.add_left ha₀_mem)
        exact hconn_z₁w.trans
          (IsChainConnected.of_dist_le hw hz₂ (addFactorizationDist_symm z₂ w ▸ hdist_z₂w))
  exact fun x z₁ hz₁ z₂ hz₂ ↦ hind (addFactorizationLength M z₁) x z₁ z₂ rfl hz₁ hz₂

/-- In a unique factorization additive monoid, every local tame degree is `0`. -/
@[simp]
theorem localTameDegree_eq_zero_of_isUniqueFactorizationAddMonoid
    [IsUniqueFactorizationAddMonoid M] (a : {u : ReducedAddMonoid M // AddIrreducible u}) :
    localTameDegree a = 0 :=
  localTameDegree_eq_zero_iff.mpr fun x z hz ⟨w, hw, hle⟩ ↦ by
    have heq : z = w := IsUniqueFactorizationAddMonoid.subsingleton_factorizations x hz hw
    exact heq ▸ hle

variable (M) in
/-- Every unique factorization additive monoid has tame degree `0`. -/
@[simp]
theorem tameDegree_eq_zero_of_isUniqueFactorizationAddMonoid
    [IsUniqueFactorizationAddMonoid M] : tameDegree M = 0 := by
  rw [tameDegree_def, ENat.iSup_eq_zero]
  intro a
  exact localTameDegree_eq_zero_of_isUniqueFactorizationAddMonoid a

/-- An atomic cancellative additive commutative monoid has tame degree `0` if and only if it is
a unique factorization additive monoid. -/
theorem tameDegree_eq_zero_iff_isUniqueFactorizationAddMonoid [IsCancelAdd M]
    [IsAtomicAddMonoid M] :
    tameDegree M = 0 ↔ IsUniqueFactorizationAddMonoid M := by
  constructor
  · intro ht0
    have hc0 : catenaryDegree M = 0 :=
      le_zero_iff.mp (catenaryDegree_le_tameDegree.trans ht0.le)
    exact catenaryDegree_eq_zero_iff_isUniqueFactorizationAddMonoid.mp hc0
  · intro _
    exact tameDegree_eq_zero_of_isUniqueFactorizationAddMonoid M

end LocalAndGlobal

/-! ### Minimal-Multiple Characterization -/

section MinimalMultiple

variable {M : Type*} [AddCommMonoid M]

private lemma addFactorizationLength_eq_sum_single {m : ℕ}
    (v : Fin m → {u : ReducedAddMonoid M // AddIrreducible u}) :
    addFactorizationLength M (∑ i : Fin m, Finsupp.single (v i) 1) = m := by
  simp

private lemma finset_sum_single_apply {α : Type*} {ι : Type*} (s : Finset ι)
    (v : ι → α) (b : α) :
    (∑ i ∈ s, Finsupp.single (v i) 1) b = ∑ i ∈ s, (Finsupp.single (v i) 1) b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

private lemma finsupp_eq_sum_fin {α : Type*} (f : α →₀ ℕ) :
    ∃ v : Fin (f.sum fun _ n ↦ n) → α,
      f = ∑ i : Fin (f.sum fun _ n ↦ n), Finsupp.single (v i) 1 := by
  classical
  refine f.induction ?_ fun a n g ha hn ih ↦ ?_
  · have hEmpty : IsEmpty (Fin ((0 : α →₀ ℕ).sum fun _ n ↦ n)) :=
      ⟨fun i ↦ by rw [Finsupp.sum_zero_index] at i; exact i.elim0⟩
    exact ⟨isEmptyElim, (Finset.sum_eq_zero fun i _ ↦ (hEmpty.false i).elim).symm⟩
  obtain ⟨vg, hvg⟩ := ih
  have hsum_add : (Finsupp.single a n + g).sum (fun _ k ↦ k) = n + g.sum (fun _ k ↦ k) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  let m := g.sum (fun _ k ↦ k)
  let e : Fin ((Finsupp.single a n + g).sum fun _ k ↦ k) ≃ Fin n ⊕ Fin m :=
    (Fin.castOrderIso hsum_add).toEquiv.trans finSumFinEquiv.symm
  let v : Fin ((Finsupp.single a n + g).sum fun _ k ↦ k) → α := fun i ↦
    match e i with
    | Sum.inl _ => a
    | Sum.inr j => vg j
  refine ⟨v, ?_⟩
  have hsum_eq :
      (∑ i : Fin ((Finsupp.single a n + g).sum fun _ k ↦ k), Finsupp.single (v i) 1) =
        ∑ s : Fin n ⊕ Fin m, Finsupp.single
          (match s with | Sum.inl _ => a | Sum.inr j => vg j) 1 :=
    Fintype.sum_equiv e _ _ fun i ↦ rfl
  rw [hsum_eq, Fintype.sum_sum_type]
  have hleft : (∑ _ : Fin n, Finsupp.single a 1) = Finsupp.single a n := by
    simp [Finset.sum_const]
  rw [hleft, ← hvg]

private lemma addFactorizationDist_le_max_length (z w : AddFactorization M) :
    addFactorizationDist z w ≤ max (addFactorizationLength M z) (addFactorizationLength M w) := by
  have hle : ∀ f g : AddFactorization M,
      addFactorizationLength M (f - g) ≤ addFactorizationLength M f := fun f g ↦ by
    obtain ⟨d, hd⟩ := exists_add_of_le (show f - g ≤ f from fun a ↦ by
      simp only [Finsupp.tsub_apply]; omega)
    conv_rhs => rw [hd]
    rw [map_add]
    exact Nat.le_add_right _ _
  rw [addFactorizationDist_def]
  exact sup_le ((hle z w).trans (le_max_left _ _)) ((hle w z).trans (le_max_right _ _))

private lemma exists_addFactorization_of_add_eq {r : ReducedAddMonoid M} [IsAtomicAddMonoid M]
    (a : {u : ReducedAddMonoid M // AddIrreducible u}) :
    ∃ (x : M) (w : AddFactorization M),
      toReduced x = a.1 + r ∧ w ∈ addFactorizationsOf x ∧ Finsupp.single a 1 ≤ w := by
  obtain ⟨r₀, hr₀⟩ := toReduced_surjective r
  obtain ⟨wr, hwr⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty r₀
  obtain ⟨x, hx⟩ := toReduced_surjective (a.1 + r)
  refine ⟨x, Finsupp.single a 1 + wr, hx, ?_, le_self_add⟩
  rw [mem_addFactorizationsOf_iff, map_add, addFactorizationMap_single, one_nsmul,
    mem_addFactorizationsOf_iff.mp hwr, hr₀, hx]

private lemma addIrreducible_eq_of_eq_add {a b : {u : ReducedAddMonoid M // AddIrreducible u}}
    {r : ReducedAddMonoid M} (h : b.1 = a.1 + r) : b = a := by
  rcases b.2.isAddUnit_or_isAddUnit h with ha | hr
  · exact absurd ha a.2.not_isAddUnit
  · rw [isAddUnit_iff_eq_zero] at hr
    exact Subtype.ext (by rw [h, hr, add_zero])

/-- Minimal-multiple characterization of the local tame degree in an atomic cancellative monoid:
`localTameDegree a ≤ N` iff every minimal multiple `∑ i : Fin m, v i = a + r` with `2 ≤ m`
can be rewritten as `a + ∑ j : Fin k, w j` with `max (k + 1) m ≤ N`. -/
theorem localTameDegree_le_natCast_iff_minimal [IsCancelAdd M] [IsAtomicAddMonoid M]
    {a : {u : ReducedAddMonoid M // AddIrreducible u}} {N : ℕ} :
    localTameDegree a ≤ (N : ℕ∞) ↔
      ∀ (m : ℕ), 2 ≤ m → ∀ v : Fin m → {u : ReducedAddMonoid M // AddIrreducible u},
        (∃ r : ReducedAddMonoid M, ∑ i, (v i).1 = a.1 + r) →
        (∀ s : Finset (Fin m), s ≠ Finset.univ →
          ¬ ∃ r : ReducedAddMonoid M, ∑ i ∈ s, (v i).1 = a.1 + r) →
        ∃ (k : ℕ) (w : Fin k → {u : ReducedAddMonoid M // AddIrreducible u}),
          ∑ i, (v i).1 = a.1 + ∑ j, (w j).1 ∧ max (k + 1) m ≤ N := by
  rw [localTameDegree_le_natCast_iff]
  constructor
  · intro h m hm v ⟨r, hr⟩ hmin
    have hva : ∀ i : Fin m, v i ≠ a := fun i hia ↦ by
      have hcard : ({i} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
        simp; omega
      exact hmin {i} (fun heq ↦ by rw [heq] at hcard; exact lt_irrefl _ hcard)
        ⟨0, by simp [hia]⟩
    let z : AddFactorization M := ∑ i : Fin m, Finsupp.single (v i) 1
    have hza : z a = 0 := by
      simp only [z, finset_sum_single_apply]
      exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (hva i).symm
    have hz_map : addFactorizationMap M z = ∑ i : Fin m, (v i).1 := by
      simp [z, map_sum, addFactorizationMap_single]
    have hz_len : addFactorizationLength M z = m := addFactorizationLength_eq_sum_single v
    obtain ⟨x, w₀, hx, hw₀, ha_w₀⟩ := exists_addFactorization_of_add_eq (r := r) a
    have hz_mem : z ∈ addFactorizationsOf x :=
      mem_addFactorizationsOf_iff.mpr (by rw [hz_map, hr, hx])
    obtain ⟨w, hw_mem, ha_w, hdist⟩ := h x z hz_mem ⟨w₀, hw₀, ha_w₀⟩
    obtain ⟨w', hw'⟩ := exists_add_of_le ha_w
    obtain ⟨u, hu⟩ := finsupp_eq_sum_fin w'
    let k := w'.sum fun _ n ↦ n
    have hk_len : addFactorizationLength M w' = k := addFactorizationLength_apply w'
    have hw'_map : addFactorizationMap M w' = ∑ j : Fin k, (u j).1 := by
      conv_lhs => rw [hu]
      simp [k, map_sum, addFactorizationMap_single]
    have hsum_eq : ∑ i : Fin m, (v i).1 = a.1 + ∑ j : Fin k, (u j).1 := by
      rw [← hz_map, mem_addFactorizationsOf_iff.mp hz_mem, ← mem_addFactorizationsOf_iff.mp hw_mem,
        hw', map_add, addFactorizationMap_single, one_nsmul, hw'_map]
    have hdisj : ∀ b, z b = 0 ∨ w b = 0 := by
      intro b
      by_contra hnot
      push Not at hnot
      obtain ⟨hzb, hwb⟩ := hnot
      have hba : b ≠ a := fun h ↦ hzb (h ▸ hza)
      have hw'b : w' b ≠ 0 := by
        have happly := DFunLike.congr_fun hw' b
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hba, zero_add] at happly
        omega
      obtain ⟨w'', hw''⟩ := exists_add_of_le
        ((single_one_le_iff b w').mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hw'b)))
      have hi₀ : ∃ i₀ : Fin m, v i₀ = b := by
        by_contra! hno
        exact hzb (by
          rw [finset_sum_single_apply]
          exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (hno i).symm)
      obtain ⟨i₀, hi₀⟩ := hi₀
      have hsum_b : b.1 + ∑ i ∈ Finset.univ.erase i₀, (v i).1 =
          b.1 + (a.1 + addFactorizationMap M w'') := by
        rw [← hi₀, Finset.add_sum_erase Finset.univ (fun i ↦ (v i).1) (Finset.mem_univ i₀),
          hsum_eq, ← hw'_map, hw'', map_add, addFactorizationMap_single, one_nsmul,
          add_left_comm, hi₀]
      exact hmin (Finset.univ.erase i₀) (Finset.erase_ne_self.mpr (Finset.mem_univ i₀))
        ⟨addFactorizationMap M w'', add_left_cancel hsum_b⟩
    have hzw : z - w = z := Finsupp.ext fun b ↦ by
      simp only [Finsupp.tsub_apply]; rcases hdisj b with h1 | h2 <;> omega
    have hwz : w - z = w := Finsupp.ext fun b ↦ by
      simp only [Finsupp.tsub_apply]; rcases hdisj b with h1 | h2 <;> omega
    have hw_len : addFactorizationLength M w = k + 1 := by
      rw [hw', map_add, addFactorizationLength_single, hk_len]; omega
    have hdist_eq : addFactorizationDist z w = max (k + 1) m := by
      rw [addFactorizationDist_def, hzw, hwz, hz_len, hw_len, sup_comm]
    exact ⟨k, u, hsum_eq, hdist_eq ▸ hdist⟩
  · intro h x z hz ⟨w₀, hw₀, ha_w₀⟩
    by_cases hza : Finsupp.single a 1 ≤ z
    · exact ⟨z, hz, hza, by simp⟩
    have hza0 : z a = 0 := by
      by_contra hne
      exact hza ((single_one_le_iff a z).mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)))
    obtain ⟨u, hu⟩ := finsupp_eq_sum_fin z
    let n := z.sum fun _ c ↦ c
    have hz_map : ∑ i : Fin n, (u i).1 = toReduced x := by
      rw [← mem_addFactorizationsOf_iff.mp hz, hu, map_sum]
      simp [n, addFactorizationMap_single]
    obtain ⟨w₀', hw₀'⟩ := exists_add_of_le ha_w₀
    have huniv_dvd : ∃ r : ReducedAddMonoid M, ∑ i : Fin n, (u i).1 = a.1 + r :=
      ⟨addFactorizationMap M w₀', by
        rw [hz_map, ← mem_addFactorizationsOf_iff.mp hw₀, hw₀', map_add,
          addFactorizationMap_single, one_nsmul]⟩
    classical
    let S : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun s ↦ ∃ r : ReducedAddMonoid M, ∑ i ∈ s, (u i).1 = a.1 + r
    obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image S Finset.card
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv_dvd⟩⟩
    obtain ⟨_, r_s, hrs⟩ := Finset.mem_filter.mp hs_mem
    have hs_ge2 : 2 ≤ s.card := by
      by_contra! hlt
      rcases (by omega : s.card = 0 ∨ s.card = 1) with hc0 | hc1
      · obtain rfl : s = ∅ := Finset.card_eq_zero.mp hc0
        rw [Finset.sum_empty] at hrs
        exact a.2.not_isAddUnit (_root_.IsAddUnit.add_iff.mp (hrs ▸ isAddUnit_zero)).1
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hc1
        rw [Finset.sum_singleton] at hrs
        have hu_eq : u i₀ = a := addIrreducible_eq_of_eq_add hrs
        have hle1 : 1 ≤ z a := by
          rw [DFunLike.congr_fun hu a, finset_sum_single_apply]
          calc 1 = (Finsupp.single (u i₀) 1) a := by rw [hu_eq, Finsupp.single_eq_same]
            _ ≤ ∑ i : Fin n, (Finsupp.single (u i) 1) a :=
                Finset.single_le_sum (f := fun i ↦ (Finsupp.single (u i) 1) a)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        omega
    let m := s.card
    let e : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let v : Fin m → {u : ReducedAddMonoid M // AddIrreducible u} := fun j ↦ u (e j).1
    have hv_sum : ∑ j : Fin m, (v j).1 = ∑ i ∈ s, (u i).1 :=
      (Fintype.sum_equiv e (fun j ↦ (v j).1) (fun i ↦ (u i.1).1) fun _ ↦ rfl).trans
        (Finset.sum_attach s fun i ↦ (u i).1)
    have hv_min : ∀ t : Finset (Fin m), t ≠ Finset.univ →
        ¬ ∃ r : ReducedAddMonoid M, ∑ j ∈ t, (v j).1 = a.1 + r := by
      intro t ht ⟨r', hr'⟩
      let s' : Finset (Fin n) := t.image fun j ↦ (e j).1
      have hinj : Set.InjOn (fun j : Fin m ↦ (e j).1) (t : Set (Fin m)) :=
        fun _ _ _ _ heq ↦ e.injective (Subtype.ext heq)
      have hs'_mem : s' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨r', by rw [Finset.sum_image hinj]; exact hr'⟩⟩
      have hcard_lt : s'.card < s.card := by
        rw [Finset.card_image_of_injOn hinj]
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ t, ht⟩)
        simpa [m] using hlt
      have hle_min := hs_min s' hs'_mem
      omega
    obtain ⟨k, w₁, hw₁_eq, hmax⟩ := h m hs_ge2 v ⟨r_s, hv_sum.trans hrs⟩ hv_min
    let z_s : AddFactorization M := ∑ i ∈ s, Finsupp.single (u i) 1
    let z_rem : AddFactorization M := ∑ i ∈ Finset.univ \ s, Finsupp.single (u i) 1
    let w_s : AddFactorization M := Finsupp.single a 1 + ∑ j : Fin k, Finsupp.single (w₁ j) 1
    have hz_split : z = z_s + z_rem := by
      rw [hu, ← Finset.sum_sdiff (Finset.subset_univ s), add_comm]
    have hws_map : addFactorizationMap M w_s = addFactorizationMap M z_s := by
      simp only [w_s, z_s, map_add, map_sum, addFactorizationMap_single, one_nsmul]
      rw [← hw₁_eq, hv_sum]
    have hw_mem : w_s + z_rem ∈ addFactorizationsOf x := by
      rw [mem_addFactorizationsOf_iff, map_add, hws_map, ← map_add, ← hz_split]
      exact mem_addFactorizationsOf_iff.mp hz
    have hdist_le : addFactorizationDist z (w_s + z_rem) ≤ N := by
      rw [hz_split, addFactorizationDist_add_right]
      refine (addFactorizationDist_le_max_length z_s w_s).trans ?_
      have hzs_len : addFactorizationLength M z_s = m := by
        simp [z_s, map_sum, addFactorizationLength_single, m]
      have hws_len : addFactorizationLength M w_s = k + 1 := by
        simp [w_s, map_add, map_sum, addFactorizationLength_single, add_comm]
      rw [hzs_len, hws_len, max_comm]
      exact hmax
    exact ⟨w_s + z_rem, hw_mem,
      le_trans (le_self_add (b := ∑ j : Fin k, Finsupp.single (w₁ j) 1)) le_self_add, hdist_le⟩

private lemma addIrreducible_add_unit {a : M} (ha : AddIrreducible a) (u : AddUnits M) :
    AddIrreducible (a + (u : M)) := by
  rw [← addIrreducible_toReduced_iff, map_add, toReduced_eq_zero_iff.mpr u.isAddUnit, add_zero]
  exact addIrreducible_toReduced_iff.mpr ha

private lemma exists_add_unit_eq_iff_toReduced {x y : M} :
    (∃ r : M, x = y + r) ↔ ∃ r : ReducedAddMonoid M, toReduced x = toReduced y + r := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨toReduced r, by rw [← map_add, hr]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨r₀, rfl⟩ := toReduced_surjective r
    rw [← map_add, toReduced_eq_iff] at hr
    obtain ⟨u, hu⟩ := hr
    refine ⟨r₀ + ((-u : AddUnits M) : M), ?_⟩
    have h1 := congrArg (· + ((-u : AddUnits M) : M)) hu
    rw [add_assoc x (u : M) ((-u : AddUnits M) : M), AddUnits.add_neg, add_zero,
      add_assoc] at h1
    exact h1

/-- Minimal-multiple characterization of the local tame degree at an unreduced atom `a : M`. -/
theorem localTameDegree_toReduced_le_natCast_iff [IsCancelAdd M] [IsAtomicAddMonoid M]
    {a : M} (ha : AddIrreducible a) {N : ℕ} :
    localTameDegree ⟨toReduced a, addIrreducible_toReduced_iff.mpr ha⟩ ≤ (N : ℕ∞) ↔
      ∀ (m : ℕ), 2 ≤ m → ∀ v : Fin m → {u : M // AddIrreducible u},
        (∃ r : M, ∑ i, (v i).1 = a + r) →
        (∀ s : Finset (Fin m), s ≠ Finset.univ → ¬ ∃ r : M, ∑ i ∈ s, (v i).1 = a + r) →
        ∃ (k : ℕ) (w : Fin k → {u : M // AddIrreducible u}),
          ∑ i, (v i).1 = a + ∑ j, (w j).1 ∧ max (k + 1) m ≤ N := by
  rw [localTameDegree_le_natCast_iff_minimal]
  constructor
  · intro h m hm v hdiv hmin
    let v_red : Fin m → {u : ReducedAddMonoid M // AddIrreducible u} := fun i ↦
      ⟨toReduced (v i).1, addIrreducible_toReduced_iff.mpr (v i).2⟩
    have hdiv_red : ∃ r : ReducedAddMonoid M, ∑ i, (v_red i).1 = toReduced a + r := by
      rw [show ∑ i, (v_red i).1 = toReduced (∑ i, (v i).1) by simp [v_red, map_sum],
        ← exists_add_unit_eq_iff_toReduced]
      exact hdiv
    have hmin_red : ∀ s : Finset (Fin m), s ≠ Finset.univ →
        ¬ ∃ r : ReducedAddMonoid M, ∑ i ∈ s, (v_red i).1 = toReduced a + r := fun s hs ↦ by
      rw [show ∑ i ∈ s, (v_red i).1 = toReduced (∑ i ∈ s, (v i).1) by simp [v_red, map_sum],
        ← exists_add_unit_eq_iff_toReduced]
      exact hmin s hs
    obtain ⟨k, w_red, hw_eq, hmax⟩ := h m hm v_red hdiv_red hmin_red
    have hk_pos : 0 < k := by
      by_contra! hk0
      obtain rfl : k = 0 := Nat.le_zero.mp hk0
      rw [Fin.sum_univ_zero, add_zero] at hw_eq
      let i0 : Fin m := ⟨0, by omega⟩
      have hsplit : ∑ i : Fin m, (v_red i).1 =
          (v_red i0).1 + ∑ i ∈ Finset.univ.erase i0, (v_red i).1 :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ (v_red i).1) (Finset.mem_univ i0)).symm
      rw [hw_eq] at hsplit
      rcases (addIrreducible_toReduced_iff.mpr ha).isAddUnit_or_isAddUnit hsplit with hu1 | hu2
      · exact (v_red i0).2.not_isAddUnit hu1
      · rw [isAddUnit_iff_eq_zero] at hu2
        have hne : (Finset.univ.erase i0).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨j, hj⟩ := hne
        have hsum_j : (v_red j).1 +
            ∑ i ∈ (Finset.univ.erase i0).erase j, (v_red i).1 = 0 := by
          rw [Finset.add_sum_erase (Finset.univ.erase i0) (fun i ↦ (v_red i).1) hj, hu2]
        exact (v_red j).2.not_isAddUnit (_root_.IsAddUnit.add_iff.mp (hsum_j ▸ isAddUnit_zero)).1
    choose w₀ hw₀_red using fun j : Fin k ↦ toReduced_surjective (w_red j).1
    have hw₀_irr : ∀ j : Fin k, AddIrreducible (w₀ j) := fun j ↦
      addIrreducible_toReduced_iff.mp (hw₀_red j ▸ (w_red j).2)
    have hred_eq : toReduced (∑ i : Fin m, (v i).1) = toReduced (a + ∑ j : Fin k, w₀ j) := by
      simp only [map_add, map_sum, hw₀_red]; exact hw_eq
    obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hred_eq
    let j₀ : Fin k := ⟨0, hk_pos⟩
    let w : Fin k → {u : M // AddIrreducible u} := fun j ↦
      if j = j₀ then ⟨w₀ j + ((-u : AddUnits M) : M), addIrreducible_add_unit (hw₀_irr j) (-u)⟩
      else ⟨w₀ j, hw₀_irr j⟩
    have hw_sum : ∑ j : Fin k, (w j).1 = ((-u : AddUnits M) : M) + ∑ j : Fin k, w₀ j := by
      have h2 : ∑ j ∈ Finset.univ.erase j₀, (w j).1 = ∑ j ∈ Finset.univ.erase j₀, w₀ j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [w, (Finset.mem_erase.mp hj).1]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (w j).1) (Finset.mem_univ j₀), h2,
        show (w j₀).1 = w₀ j₀ + ((-u : AddUnits M) : M) by simp [w],
        add_comm (w₀ j₀) ((-u : AddUnits M) : M), add_assoc,
        Finset.add_sum_erase Finset.univ w₀ (Finset.mem_univ j₀)]
    have hfinal : ∑ i : Fin m, (v i).1 = a + ∑ j : Fin k, (w j).1 := by
      have h' := congrArg (· + ((-u : AddUnits M) : M)) hu
      rw [add_assoc _ (u : M), AddUnits.add_neg, add_zero] at h'
      rw [h', hw_sum]; ac_rfl
    exact ⟨k, w, hfinal, hmax⟩
  · intro h m hm v_red hdiv_red hmin_red
    choose v hv_red using fun i : Fin m ↦ toReduced_surjective (v_red i).1
    have hv_irr : ∀ i : Fin m, AddIrreducible (v i) := fun i ↦
      addIrreducible_toReduced_iff.mp (hv_red i ▸ (v_red i).2)
    have hdiv : ∃ r : M, ∑ i : Fin m, v i = a + r := by
      rw [exists_add_unit_eq_iff_toReduced]; simpa only [map_sum, hv_red] using hdiv_red
    have hmin : ∀ s : Finset (Fin m), s ≠ Finset.univ → ¬ ∃ r : M, ∑ i ∈ s, v i = a + r :=
      fun s hs hdiv_s ↦ hmin_red s hs (by
        rw [show ∑ i ∈ s, (v_red i).1 = toReduced (∑ i ∈ s, v i) by simp [map_sum, hv_red],
          ← exists_add_unit_eq_iff_toReduced]
        exact hdiv_s)
    obtain ⟨k, w, hw_eq, hmax⟩ := h m hm (fun i ↦ ⟨v i, hv_irr i⟩) hdiv hmin
    refine ⟨k, fun j ↦ ⟨toReduced (w j).1, addIrreducible_toReduced_iff.mpr (w j).2⟩, ?_, hmax⟩
    simpa only [map_sum, map_add, hv_red] using congrArg toReduced hw_eq

end MinimalMultiple

end AddCommMonoid

/-! ### Invariance, Direct Products, and Prime Splitting -/

section EquivAndReduction

open _root_.AddCommMonoid

namespace AddCommMonoid

private lemma finsupp_le_iff_exists_add_local {γ : Type*} (u v : γ →₀ ℕ) :
    u ≤ v ↔ ∃ d : γ →₀ ℕ, u + d = v :=
  ⟨fun h ↦ let ⟨d, hd⟩ := exists_add_of_le h; ⟨d, hd.symm⟩, fun ⟨_, hd⟩ ↦ hd ▸ le_self_add⟩

private lemma finsupp_inf_add_tsub_local {γ : Type*} (u v : γ →₀ ℕ) : u ⊓ v + (u - v) = u := by
  ext x; simp only [Finsupp.add_apply, Finsupp.inf_apply, Finsupp.tsub_apply]; omega

private lemma addEquiv_finsupp_le_iff_local {α β : Type*} (φ : (α →₀ ℕ) ≃+ (β →₀ ℕ))
    (f g : α →₀ ℕ) : φ f ≤ φ g ↔ f ≤ g := by
  rw [finsupp_le_iff_exists_add_local, finsupp_le_iff_exists_add_local]
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨φ.symm d, φ.injective (by rw [map_add, φ.apply_symm_apply, hd])⟩,
    fun ⟨d, hd⟩ ↦ ⟨φ d, by rw [← map_add, hd]⟩⟩

private lemma eq_single_one_of_length_eq_one_local {M : Type*} [AddCommMonoid M]
    {z : AddFactorization M} (hz : addFactorizationLength M z = 1) :
    ∃ a : {a : ReducedAddMonoid M // AddIrreducible a}, z = Finsupp.single a 1 := by
  have hne : z ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hz; omega
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hza_pos : 1 ≤ z a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
  have hsplit : z = Finsupp.single a (z a) + z.erase a := (Finsupp.single_add_erase a z).symm
  have hlen : z a + addFactorizationLength M (z.erase a) = 1 := by
    rw [← addFactorizationLength_single a (z a), ← map_add, ← hsplit, hz]
  have herase0 : z.erase a = 0 := addFactorizationLength_eq_zero_iff.mp (by omega)
  exact ⟨a, by rw [hsplit, show z a = 1 by omega, herase0, add_zero]⟩

private lemma addEquiv_addFactorizationDist_local {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : AddFactorization A ≃+ AddFactorization B) (z₁ z₂ : AddFactorization A) :
    addFactorizationDist (φ z₁) (φ z₂) = addFactorizationDist z₁ z₂ := by
  have htsub : ∀ u v : AddFactorization A, φ (u - v) = φ u - φ v := fun u v ↦ by
    have hinf : φ (u ⊓ v) = φ u ⊓ φ v := by
      refine le_antisymm (le_inf ((addEquiv_finsupp_le_iff_local φ _ _).mpr inf_le_left)
        ((addEquiv_finsupp_le_iff_local φ _ _).mpr inf_le_right)) ?_
      rw [← φ.apply_symm_apply (φ u ⊓ φ v), addEquiv_finsupp_le_iff_local]
      exact le_inf ((addEquiv_finsupp_le_iff_local φ _ _).mp
          (by rw [φ.apply_symm_apply]; exact inf_le_left))
        ((addEquiv_finsupp_le_iff_local φ _ _).mp (by rw [φ.apply_symm_apply]; exact inf_le_right))
    exact add_left_cancel (a := φ (u ⊓ v))
      (by rw [← map_add, finsupp_inf_add_tsub_local u v, hinf, finsupp_inf_add_tsub_local])
  have hlen : ∀ z : AddFactorization A,
      addFactorizationLength B (φ z) = addFactorizationLength A z := fun z ↦ by
    refine z.induction (by simp) fun a n _ _ _ ih ↦ ?_
    obtain ⟨b, hb⟩ := eq_single_one_of_length_eq_one_local (z := φ (Finsupp.single a 1)) (by
      obtain ⟨c, hc⟩ := (PaperLib.Finsupp.addIrreducible_iff_mem_range_single_one _).mp
        ((PaperLib.Finsupp.addIrreducible_single_one a).map φ)
      dsimp only at hc; rw [← hc, addFactorizationLength_single])
    have hsingle : addFactorizationLength B (φ (Finsupp.single a n)) = n := by
      rw [show Finsupp.single a n = n • Finsupp.single a 1 by simp, map_nsmul, hb, map_nsmul,
        addFactorizationLength_single, smul_eq_mul, mul_one]
    rw [map_add φ, map_add, map_add, hsingle, addFactorizationLength_single, ih]
  rw [addFactorizationDist_def, addFactorizationDist_def, ← htsub z₁ z₂, ← htsub z₂ z₁,
    hlen, hlen]

private lemma localTameDegree_eq_of_equiv {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (ψ : {u : ReducedAddMonoid A // AddIrreducible u} ≃
      {v : ReducedAddMonoid B // AddIrreducible v})
    (φ : AddFactorization A ≃+ AddFactorization B)
    (hsingle : ∀ a, φ (Finsupp.single a 1) = Finsupp.single (ψ a) 1)
    {f : A → B} (hf : Surjective f)
    (hmem : ∀ (x : A) (z : AddFactorization A),
      φ z ∈ addFactorizationsOf (f x) ↔ z ∈ addFactorizationsOf x)
    (a : {u : ReducedAddMonoid A // AddIrreducible u}) :
    localTameDegree (ψ a) = localTameDegree a := by
  refine le_antisymm ?_ ?_
  · rw [localTameDegree_le_iff]
    intro y z' hz' ⟨w'₀, hw'₀, ha_w'₀⟩
    obtain ⟨x, rfl⟩ := hf y
    let z := φ.symm z'
    let w₀ := φ.symm w'₀
    have hz : z ∈ addFactorizationsOf x := by
      rw [← hmem x z, φ.apply_symm_apply]; exact hz'
    have hw₀ : w₀ ∈ addFactorizationsOf x := by
      rw [← hmem x w₀, φ.apply_symm_apply]; exact hw'₀
    have ha_w₀ : Finsupp.single a 1 ≤ w₀ := by
      rw [← addEquiv_finsupp_le_iff_local φ, hsingle, φ.apply_symm_apply]; exact ha_w'₀
    obtain ⟨w, hw, ha_w, hdist⟩ := (localTameDegree_le_iff.mp le_rfl) x z hz ⟨w₀, hw₀, ha_w₀⟩
    refine ⟨φ w, (hmem x w).mpr hw,
      by rw [← hsingle, addEquiv_finsupp_le_iff_local]; exact ha_w, ?_⟩
    rw [(φ.apply_symm_apply z').symm, addEquiv_addFactorizationDist_local φ z w]; exact hdist
  · rw [localTameDegree_le_iff]
    intro x z hz ⟨w₀, hw₀, ha_w₀⟩
    have ha' : Finsupp.single (ψ a) 1 ≤ φ w₀ := by
      rw [← hsingle, addEquiv_finsupp_le_iff_local]; exact ha_w₀
    obtain ⟨w', hw', ha_w', hdist⟩ := (localTameDegree_le_iff.mp le_rfl)
      (f x) (φ z) ((hmem x z).mpr hz) ⟨φ w₀, (hmem x w₀).mpr hw₀, ha'⟩
    refine ⟨φ.symm w', (hmem x (φ.symm w')).mp (by rw [φ.apply_symm_apply]; exact hw'), ?_, ?_⟩
    · rw [← addEquiv_finsupp_le_iff_local φ, hsingle, φ.apply_symm_apply]; exact ha_w'
    · rw [← addEquiv_addFactorizationDist_local φ z (φ.symm w'), φ.apply_symm_apply]; exact hdist

end AddCommMonoid

namespace AddEquiv

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

private lemma addFactorizationEquiv_single_one (e : M ≃+ N)
    (a : {u : ReducedAddMonoid M // AddIrreducible u}) :
    PaperLib.AddEquiv.addFactorizationEquiv e (Finsupp.single a 1) =
      Finsupp.single (PaperLib.AddEquiv.addIrreducibleReducedEquiv e a) 1 := by
  have hlen : addFactorizationLength N
      (PaperLib.AddEquiv.addFactorizationEquiv e (Finsupp.single a 1)) = 1 := by
    rw [PaperLib.AddEquiv.addFactorizationLength_addFactorizationEquiv e,
      addFactorizationLength_single]
  obtain ⟨b, hb⟩ := eq_single_one_of_length_eq_one_local hlen
  have hmap : b.1 = (PaperLib.AddEquiv.addIrreducibleReducedEquiv e a).1 := by
    calc b.1
        = addFactorizationMap N (Finsupp.single b 1) := by
          rw [addFactorizationMap_single, one_nsmul]
      _ = addFactorizationMap N
            (PaperLib.AddEquiv.addFactorizationEquiv e (Finsupp.single a 1)) := by rw [← hb]
      _ = PaperLib.AddEquiv.toReducedAddEquiv e (addFactorizationMap M (Finsupp.single a 1)) :=
          PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e _
      _ = PaperLib.AddEquiv.toReducedAddEquiv e a.1 := by rw [addFactorizationMap_single, one_nsmul]
      _ = (PaperLib.AddEquiv.addIrreducibleReducedEquiv e a).1 :=
          (PaperLib.AddEquiv.coe_addIrreducibleReducedEquiv e a).symm
  exact hb.trans (by rw [Subtype.ext hmap])

/-- An additive equivalence preserves local tame degrees along `addIrreducibleReducedEquiv`. -/
theorem localTameDegree_congr (e : M ≃+ N)
    (a : {u : ReducedAddMonoid M // AddIrreducible u}) :
    localTameDegree (PaperLib.AddEquiv.addIrreducibleReducedEquiv e a) = localTameDegree a :=
  localTameDegree_eq_of_equiv (PaperLib.AddEquiv.addIrreducibleReducedEquiv e)
    (PaperLib.AddEquiv.addFactorizationEquiv e)
    (addFactorizationEquiv_single_one e) e.surjective (fun x z ↦ by
      rw [mem_addFactorizationsOf_iff, mem_addFactorizationsOf_iff,
        PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e,
        ← PaperLib.AddEquiv.toReducedAddEquiv_toReduced e x,
        (PaperLib.AddEquiv.toReducedAddEquiv e).injective.eq_iff]) a

/-- An additive equivalence `e : M ≃+ N` preserves the global tame degree. -/
theorem tameDegree_congr (e : M ≃+ N) : tameDegree M = tameDegree N := by
  rw [tameDegree_def, tameDegree_def]
  refine le_antisymm (iSup_le fun a ↦ ?_) (iSup_le fun b ↦ ?_)
  · rw [← localTameDegree_congr e a]
    exact le_iSup (fun b ↦ localTameDegree b) (PaperLib.AddEquiv.addIrreducibleReducedEquiv e a)
  · obtain ⟨a, rfl⟩ := (PaperLib.AddEquiv.addIrreducibleReducedEquiv e).surjective b
    rw [localTameDegree_congr e a]
    exact le_iSup (fun a ↦ localTameDegree a) a

end AddEquiv

namespace AddCommMonoid

private noncomputable def reducedSelfEquiv (M : Type*) [AddCommMonoid M] :
    ReducedAddMonoid M ≃+ ReducedAddMonoid (ReducedAddMonoid M) :=
  AddEquiv.ofBijective toReduced
    ⟨fun a b hab ↦ by
      obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hab
      rw [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu; exact hu,
    toReduced_surjective⟩

private noncomputable def reducedAtomEquiv (M : Type*) [AddCommMonoid M] :
    {a : ReducedAddMonoid M // AddIrreducible a} ≃
      {b : ReducedAddMonoid (ReducedAddMonoid M) // AddIrreducible b} where
  toFun a := ⟨reducedSelfEquiv M a.1, a.2.map (reducedSelfEquiv M)⟩
  invFun b := ⟨(reducedSelfEquiv M).symm b.1, b.2.map (reducedSelfEquiv M).symm⟩
  left_inv a := Subtype.ext ((reducedSelfEquiv M).symm_apply_apply a.1)
  right_inv b := Subtype.ext ((reducedSelfEquiv M).apply_symm_apply b.1)

private noncomputable def factorReducedEquivLocal (M : Type*) [AddCommMonoid M] :
    AddFactorization M ≃+ AddFactorization (ReducedAddMonoid M) :=
  Finsupp.domCongr (reducedAtomEquiv M)

private lemma mem_addFactorizationsOf_factorReducedEquivLocal (M : Type*) [AddCommMonoid M]
    (x : M) (z : AddFactorization M) :
    factorReducedEquivLocal M z ∈ addFactorizationsOf (toReduced x) ↔
      z ∈ addFactorizationsOf x := by
  have hmap : addFactorizationMap (ReducedAddMonoid M) (factorReducedEquivLocal M z) =
      reducedSelfEquiv M (addFactorizationMap M z) := by
    refine z.induction (by simp only [map_zero]) fun a n _ _ _ ih ↦ ?_
    have hsingle : factorReducedEquivLocal M (Finsupp.single a n) =
        Finsupp.single (reducedAtomEquiv M a) n :=
      PaperLib.Finsupp.domCongr_single _ a n
    rw [map_add (factorReducedEquivLocal M), map_add, hsingle, addFactorizationMap_single, ih,
      map_add (addFactorizationMap M), addFactorizationMap_single, map_add (reducedSelfEquiv M),
      map_nsmul (reducedSelfEquiv M)]
    rfl
  rw [mem_addFactorizationsOf_iff, mem_addFactorizationsOf_iff, hmap]
  change reducedSelfEquiv M (addFactorizationMap M z) = reducedSelfEquiv M (toReduced x) ↔ _
  exact (reducedSelfEquiv M).injective.eq_iff

/-- The tame degree is invariant under passing to `ReducedAddMonoid M`. -/
theorem reducedAddMonoid_tameDegree (M : Type*) [AddCommMonoid M] :
    tameDegree (ReducedAddMonoid M) = tameDegree M := by
  have hloc : ∀ a : {u : ReducedAddMonoid M // AddIrreducible u},
      localTameDegree (reducedAtomEquiv M a) = localTameDegree a :=
    localTameDegree_eq_of_equiv (reducedAtomEquiv M) (factorReducedEquivLocal M)
      (fun a ↦ PaperLib.Finsupp.domCongr_single _ a 1) toReduced_surjective
      (mem_addFactorizationsOf_factorReducedEquivLocal M)
  rw [tameDegree_def, tameDegree_def]
  refine le_antisymm (iSup_le fun b ↦ ?_) (iSup_le fun a ↦ ?_)
  · obtain ⟨a, rfl⟩ := (reducedAtomEquiv M).surjective b
    rw [hloc a]
    exact le_iSup (fun a ↦ localTameDegree a) a
  · rw [← hloc a]
    exact le_iSup (fun b ↦ localTameDegree b) (reducedAtomEquiv M a)

end AddCommMonoid

end EquivAndReduction

/-! ### Direct Product, Prime Splitting, and Concrete Witnesses -/

namespace AddCommMonoid

section Products

private noncomputable def prodReducedAddEquiv (M N : Type*) [AddCommMonoid M] [AddCommMonoid N] :
    ReducedAddMonoid (M × N) ≃+ ReducedAddMonoid M × ReducedAddMonoid N :=
  let fwd : ReducedAddMonoid (M × N) →+ ReducedAddMonoid M × ReducedAddMonoid N :=
    (unitAddCon (M × N)).lift
      { toFun := fun p ↦ (toReduced p.1, toReduced p.2)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp } fun a b hab ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
      have hu1 : IsAddUnit (u : M × N).1 := ⟨⟨(u : M × N).1, ((-u : AddUnits (M × N)) : M × N).1,
        congrArg Prod.fst u.add_neg, congrArg Prod.fst u.neg_add⟩, rfl⟩
      have hu2 : IsAddUnit (u : M × N).2 := ⟨⟨(u : M × N).2, ((-u : AddUnits (M × N)) : M × N).2,
        congrArg Prod.snd u.add_neg, congrArg Prod.snd u.neg_add⟩, rfl⟩
      exact Prod.ext (toReduced_eq_iff.mpr ⟨hu1.addUnit, by simpa using congrArg Prod.fst hu⟩)
        (toReduced_eq_iff.mpr ⟨hu2.addUnit, by simpa using congrArg Prod.snd hu⟩)
  let inv1 : ReducedAddMonoid M →+ ReducedAddMonoid (M × N) :=
    (unitAddCon M).lift (toReduced.comp (AddMonoidHom.inl M N)) fun _ _ hab ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
      have hunit : IsAddUnit ((u : M), (0 : N)) :=
        ⟨⟨(u, 0), ((-u : AddUnits M), 0), Prod.ext u.add_neg (add_zero 0),
          Prod.ext u.neg_add (add_zero 0)⟩, rfl⟩
      exact toReduced_eq_iff.mpr ⟨hunit.addUnit, Prod.ext (by simpa using hu) (add_zero 0)⟩
  let inv2 : ReducedAddMonoid N →+ ReducedAddMonoid (M × N) :=
    (unitAddCon N).lift (toReduced.comp (AddMonoidHom.inr M N)) fun _ _ hab ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
      have hunit : IsAddUnit ((0 : M), (u : N)) :=
        ⟨⟨(0, u), (0, (-u : AddUnits N)), Prod.ext (add_zero 0) u.add_neg,
          Prod.ext (add_zero 0) u.neg_add⟩, rfl⟩
      exact toReduced_eq_iff.mpr ⟨hunit.addUnit, Prod.ext (add_zero 0) (by simpa using hu)⟩
  AddMonoidHom.toAddEquiv fwd (inv1.coprod inv2)
    (AddMonoidHom.ext fun x ↦ by
      induction x using ReducedAddMonoid.induction_on with
      | h p =>
        change toReduced (p.1, (0 : N)) + toReduced ((0 : M), p.2) = toReduced p
        rw [← map_add]; exact congrArg toReduced (Prod.ext (add_zero p.1) (zero_add p.2)))
    (AddMonoidHom.ext fun ⟨x, y⟩ ↦ by
      induction x using ReducedAddMonoid.induction_on with
      | h a =>
        induction y using ReducedAddMonoid.induction_on with
        | h b =>
          change fwd (toReduced (a, (0 : N)) + toReduced ((0 : M), b)) = (toReduced a, toReduced b)
          rw [← map_add]
          exact Prod.ext (congrArg toReduced (add_zero a)) (congrArg toReduced (zero_add b)))

private lemma addIrreducible_prod_iff {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [Subsingleton (AddUnits R)] [Subsingleton (AddUnits S)] {a : R} {b : S} :
    AddIrreducible (a, b) ↔ (AddIrreducible a ∧ b = 0) ∨ (a = 0 ∧ AddIrreducible b) := by
  have hsub : Subsingleton (AddUnits (R × S)) :=
    (subsingleton_addUnits_iff (R × S)).mpr fun u v huv ↦ Prod.ext
      ((subsingleton_addUnits_iff R).mp inferInstance u.1 v.1 (congrArg Prod.fst huv))
      ((subsingleton_addUnits_iff S).mp inferInstance u.2 v.2 (congrArg Prod.snd huv))
  rw [addIrreducible_iff_of_subsingleton_addUnits]
  constructor
  · rintro ⟨hne, hdec⟩
    rcases hdec (a, 0) (0, b) (Prod.ext (add_zero a).symm (zero_add b).symm) with h1 | h2
    · have ha : a = 0 := congrArg Prod.fst h1; subst ha
      refine Or.inr ⟨rfl, addIrreducible_iff_of_subsingleton_addUnits.mpr
        ⟨fun hb ↦ hne (Prod.ext rfl hb), fun v₁ v₂ hv ↦ (hdec (0, v₁) (0, v₂)
          (Prod.ext (add_zero 0).symm hv)).imp (congrArg Prod.snd) (congrArg Prod.snd)⟩⟩
    · have hb : b = 0 := congrArg Prod.snd h2; subst hb
      refine Or.inl ⟨addIrreducible_iff_of_subsingleton_addUnits.mpr
        ⟨fun ha ↦ hne (Prod.ext ha rfl), fun u₁ u₂ hu ↦ (hdec (u₁, 0) (u₂, 0)
          (Prod.ext hu (add_zero 0).symm)).imp (congrArg Prod.fst) (congrArg Prod.fst)⟩, rfl⟩
  · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩)
    · refine ⟨fun h ↦ ha.ne_zero (congrArg Prod.fst h), fun u v huv ↦ ?_⟩
      have hb0 : u.2 + v.2 = 0 := (congrArg Prod.snd huv).symm
      have hu2 : u.2 = 0 := (subsingleton_addUnits_iff S).mp inferInstance u.2 v.2 hb0
      have hv2 : v.2 = 0 :=
        (subsingleton_addUnits_iff S).mp inferInstance v.2 u.2 (add_comm u.2 v.2 ▸ hb0)
      exact ((addIrreducible_iff_of_subsingleton_addUnits.mp ha).2 u.1 v.1
        (congrArg Prod.fst huv)).imp (fun hu1 ↦ Prod.ext hu1 hu2) (fun hv1 ↦ Prod.ext hv1 hv2)
    · refine ⟨fun h ↦ hb.ne_zero (congrArg Prod.snd h), fun u v huv ↦ ?_⟩
      have ha0 : u.1 + v.1 = 0 := (congrArg Prod.fst huv).symm
      have hu1 : u.1 = 0 := (subsingleton_addUnits_iff R).mp inferInstance u.1 v.1 ha0
      have hv1 : v.1 = 0 :=
        (subsingleton_addUnits_iff R).mp inferInstance v.1 u.1 (add_comm u.1 v.1 ▸ ha0)
      exact ((addIrreducible_iff_of_subsingleton_addUnits.mp hb).2 u.2 v.2
        (congrArg Prod.snd huv)).imp (fun hu2 ↦ Prod.ext hu1 hu2) (fun hv2 ↦ Prod.ext hv1 hv2)

private noncomputable def prodAtomEquiv (M N : Type*) [AddCommMonoid M] [AddCommMonoid N] :
    {c : ReducedAddMonoid (M × N) // AddIrreducible c} ≃
      {a : ReducedAddMonoid M // AddIrreducible a} ⊕
        {b : ReducedAddMonoid N // AddIrreducible b} where
  toFun c := by
    classical
    let p := prodReducedAddEquiv M N c.1
    have hp : AddIrreducible p := c.2.map (prodReducedAddEquiv M N)
    exact if hb : p.2 = 0 then
      Sum.inl ⟨p.1, (addIrreducible_prod_iff.mp hp).elim And.left fun h ↦ absurd hb h.2.ne_zero⟩
    else Sum.inr ⟨p.2, (addIrreducible_prod_iff.mp hp).elim (fun h ↦ absurd h.2 hb) And.right⟩
  invFun s := match s with
    | Sum.inl a => ⟨(prodReducedAddEquiv M N).symm (a.1, 0),
        (addIrreducible_prod_iff.mpr (Or.inl ⟨a.2, rfl⟩)).map (prodReducedAddEquiv M N).symm⟩
    | Sum.inr b => ⟨(prodReducedAddEquiv M N).symm (0, b.1),
        (addIrreducible_prod_iff.mpr (Or.inr ⟨rfl, b.2⟩)).map (prodReducedAddEquiv M N).symm⟩
  left_inv c := by
    classical
    apply Subtype.ext; dsimp only; split_ifs with hb
    · exact (prodReducedAddEquiv M N).symm_apply_eq.mpr (Prod.ext rfl hb.symm)
    · rcases addIrreducible_prod_iff.mp (c.2.map (prodReducedAddEquiv M N)) with ⟨_, hb0⟩ | ⟨ha, _⟩
      · exact absurd hb0 hb
      · exact (prodReducedAddEquiv M N).symm_apply_eq.mpr (Prod.ext ha.symm rfl)
  right_inv s := by
    classical
    rcases s with a | b
    · dsimp only; simp only [AddEquiv.apply_symm_apply, ↓reduceDIte]
    · dsimp only; have hne : b.1 ≠ 0 := b.2.ne_zero
      simp only [AddEquiv.apply_symm_apply]; rw [dite_eq_right_of_eq_false (eq_false hne)]

private noncomputable def prodAddFactorizationEquiv (M N : Type*)
    [AddCommMonoid M] [AddCommMonoid N] :
    AddFactorization (M × N) ≃+ AddFactorization M × AddFactorization N :=
  (Finsupp.domCongr (prodAtomEquiv M N)).trans Finsupp.sumFinsuppAddEquivProdFinsupp

private lemma prodAddFactorizationEquiv_single_inl {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) (n : ℕ) :
    prodAddFactorizationEquiv M N (Finsupp.single ((prodAtomEquiv M N).symm (Sum.inl a)) n) =
      (Finsupp.single a n, 0) := by
  rw [prodAddFactorizationEquiv, AddEquiv.trans_apply, PaperLib.Finsupp.domCongr_single,
    Equiv.apply_symm_apply]
  ext x <;> simp

private lemma prodAddFactorizationEquiv_single_inr {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (b : {b : ReducedAddMonoid N // AddIrreducible b}) (n : ℕ) :
    prodAddFactorizationEquiv M N (Finsupp.single ((prodAtomEquiv M N).symm (Sum.inr b)) n) =
      (0, Finsupp.single b n) := by
  rw [prodAddFactorizationEquiv, AddEquiv.trans_apply, PaperLib.Finsupp.domCongr_single,
    Equiv.apply_symm_apply]
  ext x <;> simp

private lemma prodReducedAddEquiv_addFactorizationMap {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] (z : AddFactorization (M × N)) :
    prodReducedAddEquiv M N (addFactorizationMap (M × N) z) =
      (addFactorizationMap M (prodAddFactorizationEquiv M N z).1,
        addFactorizationMap N (prodAddFactorizationEquiv M N z).2) := by
  refine z.induction (by simp only [map_zero, Prod.zero_eq_mk]) fun c n _ _ _ ih ↦ ?_
  have hc : c = (prodAtomEquiv M N).symm (prodAtomEquiv M N c) :=
    ((prodAtomEquiv M N).symm_apply_apply c).symm
  rcases hpc : prodAtomEquiv M N c with a | b
  · rw [hpc] at hc
    have hce : c.1 = (prodReducedAddEquiv M N).symm (a.1, 0) := by rw [hc]; rfl
    rw [map_add (addFactorizationMap (M × N)), addFactorizationMap_single,
      map_add (prodReducedAddEquiv M N), map_nsmul (prodReducedAddEquiv M N), hce,
      (prodReducedAddEquiv M N).apply_symm_apply, ih, map_add (prodAddFactorizationEquiv M N),
      hc, prodAddFactorizationEquiv_single_inl]
    ext <;> simp [addFactorizationMap_single]
  · rw [hpc] at hc
    have hce : c.1 = (prodReducedAddEquiv M N).symm (0, b.1) := by rw [hc]; rfl
    rw [map_add (addFactorizationMap (M × N)), addFactorizationMap_single,
      map_add (prodReducedAddEquiv M N), map_nsmul (prodReducedAddEquiv M N), hce,
      (prodReducedAddEquiv M N).apply_symm_apply, ih, map_add (prodAddFactorizationEquiv M N),
      hc, prodAddFactorizationEquiv_single_inr]
    ext <;> simp [addFactorizationMap_single]

private lemma mem_addFactorizationsOf_prod {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {x : M} {y : N} {z : AddFactorization (M × N)} :
    z ∈ addFactorizationsOf (x, y) ↔
      (prodAddFactorizationEquiv M N z).1 ∈ addFactorizationsOf x ∧
        (prodAddFactorizationEquiv M N z).2 ∈ addFactorizationsOf y := by
  rw [mem_addFactorizationsOf_iff, mem_addFactorizationsOf_iff, mem_addFactorizationsOf_iff,
    ← (prodReducedAddEquiv M N).injective.eq_iff, prodReducedAddEquiv_addFactorizationMap]
  exact Prod.ext_iff

private lemma prod_addFactorizationLength {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (z : AddFactorization (M × N)) :
    addFactorizationLength (M × N) z =
      addFactorizationLength M (prodAddFactorizationEquiv M N z).1 +
        addFactorizationLength N (prodAddFactorizationEquiv M N z).2 := by
  refine z.induction (by simp) fun c n _ _ _ ih ↦ ?_
  have hc : c = (prodAtomEquiv M N).symm (prodAtomEquiv M N c) :=
    ((prodAtomEquiv M N).symm_apply_apply c).symm
  rcases hpc : prodAtomEquiv M N c with a | b <;> rw [hpc] at hc
  · rw [map_add (addFactorizationLength (M × N)), addFactorizationLength_single, ih,
      map_add (prodAddFactorizationEquiv M N), hc, prodAddFactorizationEquiv_single_inl]
    simp only [Prod.fst_add, Prod.snd_add, map_add, addFactorizationLength_single, zero_add]; omega
  · rw [map_add (addFactorizationLength (M × N)), addFactorizationLength_single, ih,
      map_add (prodAddFactorizationEquiv M N), hc, prodAddFactorizationEquiv_single_inr]
    simp only [Prod.fst_add, Prod.snd_add, map_add, addFactorizationLength_single, zero_add]; omega

private lemma prodAddFactorizationEquiv_tsub {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (z₁ z₂ : AddFactorization (M × N)) :
    prodAddFactorizationEquiv M N (z₁ - z₂) =
      ((prodAddFactorizationEquiv M N z₁).1 - (prodAddFactorizationEquiv M N z₂).1,
        (prodAddFactorizationEquiv M N z₁).2 - (prodAddFactorizationEquiv M N z₂).2) := by
  ext a <;> simp [prodAddFactorizationEquiv, Finsupp.domCongr_apply]

private lemma addFactorizationDist_prod_eq_fst {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {z₁ z₂ : AddFactorization (M × N)}
    (hsnd : (prodAddFactorizationEquiv M N z₁).2 = (prodAddFactorizationEquiv M N z₂).2) :
    addFactorizationDist z₁ z₂ =
      addFactorizationDist (prodAddFactorizationEquiv M N z₁).1
        (prodAddFactorizationEquiv M N z₂).1 := by
  simp only [addFactorizationDist_def, prod_addFactorizationLength,
    prodAddFactorizationEquiv_tsub, hsnd, tsub_self, map_zero, add_zero]

private lemma single_inl_le_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) (z : AddFactorization (M × N)) :
    Finsupp.single ((prodAtomEquiv M N).symm (Sum.inl a)) 1 ≤ z ↔
      Finsupp.single a 1 ≤ (prodAddFactorizationEquiv M N z).1 := by
  let φ := prodAddFactorizationEquiv M N
  have hprod : ∀ (p q : AddFactorization M × AddFactorization N), p ≤ q ↔ ∃ d, p + d = q :=
    fun p q ↦
      ⟨fun ⟨h1, h2⟩ ↦ let ⟨d1, hd1⟩ := exists_add_of_le h1; let ⟨d2, hd2⟩ := exists_add_of_le h2
        ⟨(d1, d2), Prod.ext hd1.symm hd2.symm⟩,
        fun ⟨d, hd⟩ ↦ hd ▸ ⟨le_self_add, le_self_add⟩⟩
  have hiff : ∀ u v : AddFactorization (M × N), u ≤ v ↔ φ u ≤ φ v := fun u v ↦ by
    rw [finsupp_le_iff_exists_add_local u v, hprod]
    exact ⟨fun ⟨d, hd⟩ ↦ ⟨φ d, by rw [← map_add, hd]⟩,
      fun ⟨d, hd⟩ ↦ ⟨φ.symm d, φ.injective (by rw [map_add, φ.apply_symm_apply, hd])⟩⟩
  rw [hiff, prodAddFactorizationEquiv_single_inl]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, zero_le⟩⟩

private lemma localTameDegree_prod_inl {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) :
    localTameDegree ((prodAtomEquiv M N).symm (Sum.inl a)) = localTameDegree a := by
  let φ := prodAddFactorizationEquiv M N
  refine le_antisymm ?_ ?_
  · rw [localTameDegree_le_iff]
    rintro ⟨x, y⟩ z hz ⟨w₀, hw₀, ha_w₀⟩
    obtain ⟨hx, hy⟩ := mem_addFactorizationsOf_prod.mp hz
    have ha_w₀' : Finsupp.single a 1 ≤ (φ w₀).1 := (single_inl_le_iff a w₀).mp ha_w₀
    obtain ⟨w₁, hw₁, ha_w₁, hdist⟩ := (localTameDegree_le_iff.mp le_rfl) x (φ z).1 hx
      ⟨(φ w₀).1, (mem_addFactorizationsOf_prod.mp hw₀).1, ha_w₀'⟩
    let w := φ.symm (w₁, (φ z).2)
    refine ⟨w, mem_addFactorizationsOf_prod.mpr (by rw [φ.apply_symm_apply]; exact ⟨hw₁, hy⟩),
      (single_inl_le_iff a w).mpr (by simpa [φ, w] using ha_w₁), ?_⟩
    rw [addFactorizationDist_prod_eq_fst (by simp [φ, w])]
    simpa [φ, w] using hdist
  · rw [localTameDegree_le_iff]
    intro x z₁ hz₁ ⟨w₁₀, hw₁₀, ha_w₁₀⟩
    have hz0 : (0 : AddFactorization N) ∈ addFactorizationsOf (0 : N) := by
      rw [addFactorizationsOf_zero]; exact Set.mem_singleton 0
    let z := φ.symm (z₁, 0)
    let w₀ := φ.symm (w₁₀, 0)
    have hz : z ∈ addFactorizationsOf (x, (0 : N)) :=
      mem_addFactorizationsOf_prod.mpr (by rw [φ.apply_symm_apply]; exact ⟨hz₁, hz0⟩)
    have hw₀ : w₀ ∈ addFactorizationsOf (x, (0 : N)) :=
      mem_addFactorizationsOf_prod.mpr (by rw [φ.apply_symm_apply]; exact ⟨hw₁₀, hz0⟩)
    obtain ⟨w, hw_mem, ha_w, hdist⟩ := (localTameDegree_le_iff.mp le_rfl) (x, (0 : N)) z hz
      ⟨w₀, hw₀, (single_inl_le_iff a w₀).mpr (by simpa [φ, w₀] using ha_w₁₀)⟩
    obtain ⟨hw₁, hw₂⟩ := mem_addFactorizationsOf_prod.mp hw_mem
    rw [addFactorizationsOf_zero, Set.mem_singleton_iff] at hw₂
    rw [addFactorizationDist_prod_eq_fst (by simp [φ, z, hw₂])] at hdist
    refine ⟨(φ w).1, hw₁, (single_inl_le_iff a w).mp ha_w, by simpa [φ, z] using hdist⟩

private lemma localTameDegree_prod_inr {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (b : {b : ReducedAddMonoid N // AddIrreducible b}) :
    localTameDegree ((prodAtomEquiv M N).symm (Sum.inr b)) = localTameDegree b := by
  let e : M × N ≃+ N × M := AddEquiv.prodComm
  have he : PaperLib.AddEquiv.addIrreducibleReducedEquiv e ((prodAtomEquiv M N).symm (Sum.inr b)) =
      (prodAtomEquiv N M).symm (Sum.inl b) := by
    apply Subtype.ext
    rw [PaperLib.AddEquiv.coe_addIrreducibleReducedEquiv e]
    obtain ⟨y, hy⟩ := toReduced_surjective b.1
    have h1 : ((prodAtomEquiv M N).symm (Sum.inr b)).1 = toReduced ((0 : M), y) := by
      apply (prodReducedAddEquiv M N).injective
      change (prodReducedAddEquiv M N) ((prodReducedAddEquiv M N).symm (0, b.1)) =
        prodReducedAddEquiv M N (toReduced (0, y))
      rw [(prodReducedAddEquiv M N).apply_symm_apply]
      change (0, b.1) = (toReduced (0 : M), toReduced y)
      rw [map_zero, hy]
    have h2 : ((prodAtomEquiv N M).symm (Sum.inl b)).1 = toReduced (y, (0 : M)) := by
      apply (prodReducedAddEquiv N M).injective
      change (prodReducedAddEquiv N M) ((prodReducedAddEquiv N M).symm (b.1, 0)) =
        prodReducedAddEquiv N M (toReduced (y, 0))
      rw [(prodReducedAddEquiv N M).apply_symm_apply]
      change (b.1, 0) = (toReduced y, toReduced (0 : M))
      rw [map_zero, hy]
    rw [h1, h2, PaperLib.AddEquiv.toReducedAddEquiv_toReduced e]
    rfl
  rw [← AddEquiv.localTameDegree_congr e ((prodAtomEquiv M N).symm (Sum.inr b)), he]
  exact localTameDegree_prod_inl b

/-- The tame degree of a binary product equals the supremum of the factor tame degrees. -/
theorem tameDegree_prod (M N : Type*) [AddCommMonoid M] [AddCommMonoid N] :
    tameDegree (M × N) = tameDegree M ⊔ tameDegree N := by
  rw [tameDegree_def, tameDegree_def, tameDegree_def]
  refine le_antisymm (iSup_le fun c ↦ ?_) (sup_le (iSup_le fun a ↦ ?_) (iSup_le fun b ↦ ?_))
  · have hc : c = (prodAtomEquiv M N).symm (prodAtomEquiv M N c) :=
      ((prodAtomEquiv M N).symm_apply_apply c).symm
    rcases hs : prodAtomEquiv M N c with a | b <;> rw [hs] at hc
    · rw [hc, localTameDegree_prod_inl]
      exact (le_iSup (fun a ↦ localTameDegree a) a).trans le_sup_left
    · rw [hc, localTameDegree_prod_inr]
      exact (le_iSup (fun b ↦ localTameDegree b) b).trans le_sup_right
  · rw [← localTameDegree_prod_inl (M := M) (N := N) a]
    exact le_iSup (fun c ↦ localTameDegree c) ((prodAtomEquiv M N).symm (Sum.inl a))
  · rw [← localTameDegree_prod_inr (M := M) (N := N) b]
    exact le_iSup (fun c ↦ localTameDegree c) ((prodAtomEquiv M N).symm (Sum.inr b))

/-- Splitting off a free commutative monoid factor `P →₀ ℕ` does not change the tame degree. -/
theorem tameDegree_finsupp_prod (P T : Type*) [AddCommMonoid T] :
    tameDegree ((P →₀ ℕ) × T) = tameDegree T := by
  rw [tameDegree_prod, tameDegree_eq_zero_of_isUniqueFactorizationAddMonoid]
  exact bot_sup_eq _

/-- Splitting off any set `P` of pairwise non-associated additive primes in an atomic cancellative
monoid `M` preserves the tame degree. -/
theorem tameDegree_eq_tameDegree_submonoid_of_primes {M : Type*} [AddCancelCommMonoid M]
    [IsAtomicAddMonoid M] (P : Set M) (hP : ∀ p ∈ P, AddPrime p)
    (hP_nonassoc : P.Pairwise fun p q ↦ ¬ AddAssociated p q) :
    tameDegree M = tameDegree (primeComplSubmonoid P hP) :=
  ((primeSplittingAddEquiv P hP hP_nonassoc).tameDegree_congr).trans
    (tameDegree_finsupp_prod P _)

end Products

section Witnesses

/-- The tame degree of `(ℕ, +, 0)` is `0`. -/
theorem tameDegree_nat : tameDegree ℕ = 0 :=
  tameDegree_eq_zero_of_isUniqueFactorizationAddMonoid ℕ

private lemma addIrreducible_cuspSubmonoid_iff (a : AffineAddMonoid.cuspSubmonoid) :
    AddIrreducible a ↔ a.1 = 2 ∨ a.1 = 3 := by
  rw [addIrreducible_iff_of_subsingleton_addUnits]
  constructor
  · rintro ⟨ha0, hdec⟩
    have ha1 : a.1 ≠ 1 := AffineAddMonoid.mem_cuspSubmonoid_iff.mp a.2
    have hne0 : a.1 ≠ 0 := fun h0 ↦ ha0 (Subtype.ext h0)
    by_contra hnot
    have hge4 : 4 ≤ a.1 := by omega
    rcases hdec ⟨2, AffineAddMonoid.mem_cuspSubmonoid_iff.mpr (by decide)⟩
        ⟨a.1 - 2, AffineAddMonoid.mem_cuspSubmonoid_iff.mpr (by omega)⟩
        (Subtype.ext (by dsimp; omega)) with hu | hv
    · have : (2 : ℕ) = 0 := congrArg Subtype.val hu; omega
    · have : a.1 - 2 = 0 := congrArg Subtype.val hv; omega
  · intro ha
    refine ⟨fun h0 ↦ by have : a.1 = 0 := congrArg Subtype.val h0; rcases ha with h | h <;> omega,
      fun ⟨un, hu⟩ ⟨vn, hv⟩ huv ↦ ?_⟩
    have hsum : a.1 = un + vn := congrArg Subtype.val huv
    have hu1 : un ≠ 1 := AffineAddMonoid.mem_cuspSubmonoid_iff.mp hu
    have hv1 : vn ≠ 1 := AffineAddMonoid.mem_cuspSubmonoid_iff.mp hv
    rcases (by rcases ha with h | h <;> omega : un = 0 ∨ vn = 0) with rfl | rfl <;> simp

private lemma cuspSubmonoid_toReduced_inj :
    Injective (toReduced (M := AffineAddMonoid.cuspSubmonoid)) := fun a b hab ↦ by
  obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hab
  rw [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu; exact hu

/-- The numerical cusp submonoid `C_{2,3} = ⟨2, 3⟩_ℕ` has tame degree `3`. -/
theorem tameDegree_cuspSubmonoid : tameDegree AffineAddMonoid.cuspSubmonoid = 3 := by
  let C := AffineAddMonoid.cuspSubmonoid
  have hcancel : IsCancelAdd C :=
    { add_left_cancel := fun _ _ _ h ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val h))
      add_right_cancel := fun _ _ _ h ↦ Subtype.ext (add_right_cancel (congrArg Subtype.val h)) }
  have hge3 : 3 ≤ tameDegree C := by
    rw [← catenaryDegree_cuspSubmonoid]
    exact catenaryDegree_le_tameDegree
  let a₂ : C := ⟨2, by simp [C]⟩
  let a₃ : C := ⟨3, by simp [C]⟩
  have ha₂ : AddIrreducible a₂ := (addIrreducible_cuspSubmonoid_iff a₂).mpr (Or.inl rfl)
  have ha₃ : AddIrreducible a₃ := (addIrreducible_cuspSubmonoid_iff a₃).mpr (Or.inr rfl)
  let r₂ : {b : ReducedAddMonoid C // AddIrreducible b} :=
    ⟨toReduced a₂, addIrreducible_toReduced_iff.mpr ha₂⟩
  let r₃ : {b : ReducedAddMonoid C // AddIrreducible b} :=
    ⟨toReduced a₃, addIrreducible_toReduced_iff.mpr ha₃⟩
  have hr23 : r₂ ≠ r₃ := fun h ↦ by
    have : (2 : ℕ) = 3 :=
      congrArg Subtype.val (cuspSubmonoid_toReduced_inj (congrArg Subtype.val h))
    omega
  have hatom : ∀ b : {b : ReducedAddMonoid C // AddIrreducible b}, b = r₂ ∨ b = r₃ := fun b ↦ by
    obtain ⟨x, hx⟩ := toReduced_surjective b.1
    rcases (addIrreducible_cuspSubmonoid_iff x).mp
        (addIrreducible_toReduced_iff.mp (hx ▸ b.2)) with hx2 | hx3
    · exact Or.inl (Subtype.ext (hx.symm.trans (congrArg toReduced (Subtype.ext hx2))))
    · exact Or.inr (Subtype.ext (hx.symm.trans (congrArg toReduced (Subtype.ext hx3))))
  have hdecomp : ∀ z : AddFactorization C,
      z = Finsupp.single r₂ (z r₂) + Finsupp.single r₃ (z r₃) := fun z ↦ by
    ext b; rw [Finsupp.add_apply]
    rcases hatom b with rfl | rfl <;> simp [hr23, hr23.symm]
  have hmem_iff : ∀ (x : C) (z : AddFactorization C),
      z ∈ addFactorizationsOf x ↔ 2 * z r₂ + 3 * z r₃ = x.1 := fun x z ↦ by
    rw [mem_addFactorizationsOf_iff]
    have hmap : addFactorizationMap C z = toReduced ((z r₂) • a₂ + (z r₃) • a₃) := by
      conv_lhs => rw [hdecomp z]
      rw [map_add, addFactorizationMap_single, addFactorizationMap_single, map_add,
        map_nsmul, map_nsmul]
    rw [hmap, cuspSubmonoid_toReduced_inj.eq_iff, Subtype.ext_iff]
    change z r₂ * 2 + z r₃ * 3 = x.1 ↔ _; omega
  have hlen : ∀ z : AddFactorization C, addFactorizationLength C z = z r₂ + z r₃ := fun z ↦ by
    conv_lhs => rw [hdecomp z]
    rw [map_add, addFactorizationLength_single, addFactorizationLength_single]
  have hdist : ∀ z₁ z₂ : AddFactorization C,
      addFactorizationDist z₁ z₂ =
        ((z₁ r₂ - z₂ r₂) + (z₁ r₃ - z₂ r₃)) ⊔ ((z₂ r₂ - z₁ r₂) + (z₂ r₃ - z₁ r₃)) :=
    fun z₁ z₂ ↦ by simp only [addFactorizationDist_def, hlen, Finsupp.tsub_apply]
  have hle3 : tameDegree C ≤ 3 := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, tameDegree_le_natCast_iff]
    intro b x z hz ⟨w₀, hw₀, hb_w₀⟩
    rcases hatom b with rfl | rfl
    · by_cases hz2 : 1 ≤ z r₂
      · exact ⟨z, hz, (single_one_le_iff r₂ z).mpr hz2, by simp⟩
      have hzx := (hmem_iff x z).mp hz
      have hwx := (hmem_iff x w₀).mp hw₀
      have hw2 : 1 ≤ w₀ r₂ := (single_one_le_iff r₂ w₀).mp hb_w₀
      have hz3_ge2 : 2 ≤ z r₃ := by omega
      let w : AddFactorization C := Finsupp.single r₂ 3 + Finsupp.single r₃ (z r₃ - 2)
      have hw_eval : w r₂ = 3 ∧ w r₃ = z r₃ - 2 := by simp [w, hr23, hr23.symm]
      refine ⟨w, (hmem_iff x w).mpr (by rw [hw_eval.1, hw_eval.2]; omega),
        (single_one_le_iff r₂ w).mpr (by omega), ?_⟩
      rw [hdist, hw_eval.1, hw_eval.2]; omega
    · by_cases hz3 : 1 ≤ z r₃
      · exact ⟨z, hz, (single_one_le_iff r₃ z).mpr hz3, by simp⟩
      have hzx := (hmem_iff x z).mp hz
      have hwx := (hmem_iff x w₀).mp hw₀
      have hw3 : 1 ≤ w₀ r₃ := (single_one_le_iff r₃ w₀).mp hb_w₀
      have hz2_ge3 : 3 ≤ z r₂ := by omega
      let w : AddFactorization C := Finsupp.single r₂ (z r₂ - 3) + Finsupp.single r₃ 2
      have hw_eval : w r₂ = z r₂ - 3 ∧ w r₃ = 2 := by simp [w, hr23, hr23.symm]
      refine ⟨w, (hmem_iff x w).mpr (by rw [hw_eval.1, hw_eval.2]; omega),
        (single_one_le_iff r₃ w).mpr (by omega), ?_⟩
      rw [hdist, hw_eval.1, hw_eval.2]; omega
  exact le_antisymm hle3 hge3

end Witnesses

end AddCommMonoid
