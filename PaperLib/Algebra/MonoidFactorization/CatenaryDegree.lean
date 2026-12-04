module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.Algebra.MonoidFactorization.Basic
public import Mathlib.Data.Finsupp.Order

import PaperLib.Algebra.Group.Equiv.FinsuppAut

/-!
# Catenary Degree of Commutative Monoids

This module develops the factorization distance, factorization chains, elementwise and global
catenary degrees, equivariance and reduction invariance, binary product and prime-splitting
formulas, and explicit computations for `ℕ` and the numerical cusp monoid `⟨2, 3⟩_ℕ`.

## Main declarations

- `AddCommMonoid.addFactorizationDist`, `AddCommMonoid.addFactorizationDist_eq_zero_iff`,
  `AddCommMonoid.addFactorizationDist_symm`, `AddCommMonoid.addFactorizationDist_triangle`,
  `AddCommMonoid.addFactorizationDist_add_left`, `AddCommMonoid.addFactorizationDist_add_right`,
  `AddEquiv.addFactorizationDist_addFactorizationEquiv`,
  `AddCommMonoid.addFactorizationDist_reduced`: factorization metric and invariance lemmas.
- `AddCommMonoid.IsFactorizationChain`, `AddCommMonoid.IsChainConnected`,
  `AddCommMonoid.catenaryDegreeOf`, `AddCommMonoid.positiveCatenaryDegrees`,
  `AddCommMonoid.catenaryDegree`: chains, connectivity, and catenary degree invariants.
- `AddCommMonoid.catenaryDegree_eq_iSup`, `AddCommMonoid.two_le_catenaryDegreeOf_of_pos`,
  `AddCommMonoid.catenaryDegree_eq_zero_iff_isUniqueFactorizationAddMonoid`,
  `AddEquiv.catenaryDegree_congr`, `AddCommMonoid.reducedAddMonoid_catenaryDegree`: structural
  characterizations and isomorphism/reduction invariance.
- `AddCommMonoid.catenaryDegree_prod`, `AddCommMonoid.catenaryDegree_finsupp_prod`,
  `AddCommMonoid.AddAssociated`, `AddCommMonoid.AddPrime`,
  `AddCommMonoid.primeComplSubmonoid`, `AddCommMonoid.primeSumHom`,
  `AddCommMonoid.primeSplittingAddEquiv`,
  `AddCommMonoid.catenaryDegree_eq_catenaryDegree_submonoid_of_primes`: binary product and
  prime-splitting theorems.
- `AddCommMonoid.catenaryDegree_nat`, `AddCommMonoid.catenaryDegree_cuspSubmonoid`: explicit
  catenary degrees `0` and `3`.
-/

@[expose] public section

open Function PaperLib
open _root_.PaperLib.AddCommMonoid

/-! ### Factorization Distance -/

namespace AddCommMonoid

section Distance

private lemma finsupp_le_iff_exists_add {α : Type*} (f g : α →₀ ℕ) :
    f ≤ g ↔ ∃ w : α →₀ ℕ, f + w = g :=
  ⟨fun h ↦ let ⟨w, hw⟩ := exists_add_of_le h; ⟨w, hw.symm⟩, fun ⟨_, hw⟩ ↦ hw ▸ le_self_add⟩

private lemma addEquiv_finsupp_le_iff {α β : Type*} (φ : (α →₀ ℕ) ≃+ (β →₀ ℕ))
    (f g : α →₀ ℕ) : φ f ≤ φ g ↔ f ≤ g := by
  rw [finsupp_le_iff_exists_add, finsupp_le_iff_exists_add]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨φ.symm w, φ.injective (by rw [map_add, φ.apply_symm_apply, hw])⟩,
    fun ⟨w, hw⟩ ↦ ⟨φ w, by rw [← map_add, hw]⟩⟩

private lemma finsupp_inf_add_tsub {α : Type*} (f g : α →₀ ℕ) : f ⊓ g + (f - g) = f := by
  ext a; simp only [Finsupp.add_apply, Finsupp.inf_apply, Finsupp.tsub_apply]; omega

private lemma addEquiv_finsupp_tsub {α β : Type*} (φ : (α →₀ ℕ) ≃+ (β →₀ ℕ))
    (f g : α →₀ ℕ) : φ (f - g) = φ f - φ g := by
  have hinf : φ (f ⊓ g) = φ f ⊓ φ g := by
    refine le_antisymm (le_inf ((addEquiv_finsupp_le_iff φ _ _).mpr inf_le_left)
      ((addEquiv_finsupp_le_iff φ _ _).mpr inf_le_right)) ?_
    rw [← φ.apply_symm_apply (φ f ⊓ φ g), addEquiv_finsupp_le_iff]
    exact le_inf ((addEquiv_finsupp_le_iff φ _ _).mp
        (by rw [φ.apply_symm_apply]; exact inf_le_left))
      ((addEquiv_finsupp_le_iff φ _ _).mp (by rw [φ.apply_symm_apply]; exact inf_le_right))
  exact add_left_cancel (a := φ (f ⊓ g)) (by
    rw [← map_add, finsupp_inf_add_tsub, hinf, finsupp_inf_add_tsub])

private lemma addEquiv_addFactorizationLength {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (φ : AddFactorization M ≃+ AddFactorization N) (z : AddFactorization M) :
    addFactorizationLength N (φ z) = addFactorizationLength M z := by
  refine z.induction (by simp) fun a n _ _ _ ih ↦ ?_
  obtain ⟨b, hb⟩ := (PaperLib.Finsupp.addIrreducible_iff_mem_range_single_one _).mp
    ((PaperLib.Finsupp.addIrreducible_single_one a).map φ)
  have hsingle : addFactorizationLength N (φ (Finsupp.single a n)) = n := by
    rw [show Finsupp.single a n = n • Finsupp.single a 1 by simp, map_nsmul, ← hb, map_nsmul,
      addFactorizationLength_single, smul_eq_mul, mul_one]
  rw [map_add φ, map_add, map_add, hsingle, addFactorizationLength_single, ih]

variable {M : Type*} [AddCommMonoid M]

/-- The factorization distance `max |z₁ - z₂| |z₂ - z₁|` on `AddFactorization M`. -/
noncomputable def addFactorizationDist (z₁ z₂ : AddFactorization M) : ℕ :=
  addFactorizationLength M (z₁ - z₂) ⊔ addFactorizationLength M (z₂ - z₁)

/-- Definitional unfolding of `AddCommMonoid.addFactorizationDist`. -/
lemma addFactorizationDist_def (z₁ z₂ : AddFactorization M) :
    addFactorizationDist z₁ z₂ =
      addFactorizationLength M (z₁ - z₂) ⊔ addFactorizationLength M (z₂ - z₁) := rfl

/-- The factorization distance from a factorization to itself is `0`. -/
@[simp, grind =]
lemma addFactorizationDist_self (z : AddFactorization M) : addFactorizationDist z z = 0 := by
  simp [addFactorizationDist_def]

/-- Two factorizations have distance `0` if and only if they are equal. -/
@[simp, grind =]
lemma addFactorizationDist_eq_zero_iff {z₁ z₂ : AddFactorization M} :
    addFactorizationDist z₁ z₂ = 0 ↔ z₁ = z₂ := by
  rw [addFactorizationDist_def, ← Nat.le_zero, sup_le_iff, Nat.le_zero, Nat.le_zero,
    addFactorizationLength_eq_zero_iff, addFactorizationLength_eq_zero_iff,
    tsub_eq_zero_iff_le, tsub_eq_zero_iff_le]
  exact le_antisymm_iff.symm

/-- Symmetry of `addFactorizationDist`. -/
lemma addFactorizationDist_symm (z₁ z₂ : AddFactorization M) :
    addFactorizationDist z₁ z₂ = addFactorizationDist z₂ z₁ := sup_comm _ _

/-- Triangle inequality for `addFactorizationDist`. -/
theorem addFactorizationDist_triangle (z₁ z₂ z₃ : AddFactorization M) :
    addFactorizationDist z₁ z₃ ≤ addFactorizationDist z₁ z₂ + addFactorizationDist z₂ z₃ := by
  have hle : ∀ u v w : AddFactorization M, addFactorizationLength M (u - w) ≤
      addFactorizationLength M (u - v) + addFactorizationLength M (v - w) := fun u v w ↦ by
    obtain ⟨d, hd⟩ := exists_add_of_le (show u - w ≤ (u - v) + (v - w) from fun a ↦ by
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega)
    rw [← map_add, hd, map_add]; exact Nat.le_add_right _ _
  rw [addFactorizationDist_def, addFactorizationDist_def, addFactorizationDist_def]
  exact sup_le ((hle z₁ z₂ z₃).trans (Nat.add_le_add le_sup_left le_sup_left))
    ((hle z₃ z₂ z₁).trans ((Nat.add_le_add le_sup_right le_sup_right).trans_eq (Nat.add_comm _ _)))

/-- Left translation invariance of `addFactorizationDist`. -/
@[simp, grind =]
lemma addFactorizationDist_add_left (z z₁ z₂ : AddFactorization M) :
    addFactorizationDist (z + z₁) (z + z₂) = addFactorizationDist z₁ z₂ := by
  have hsub : ∀ u v : AddFactorization M, (z + u) - (z + v) = u - v := fun u v ↦ by
    ext a; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
  simp only [addFactorizationDist_def, hsub]

/-- Right translation invariance of `addFactorizationDist`. -/
@[simp, grind =]
lemma addFactorizationDist_add_right (z₁ z₂ z : AddFactorization M) :
    addFactorizationDist (z₁ + z) (z₂ + z) = addFactorizationDist z₁ z₂ := by
  rw [add_comm z₁ z, add_comm z₂ z, addFactorizationDist_add_left]

/-- Distance from `0` on the left equals factorization length. -/
@[simp]
lemma addFactorizationDist_zero_left (z : AddFactorization M) :
    addFactorizationDist 0 z = addFactorizationLength M z := by simp [addFactorizationDist_def]

/-- Distance from `0` on the right equals factorization length. -/
@[simp]
lemma addFactorizationDist_zero_right (z : AddFactorization M) :
    addFactorizationDist z 0 = addFactorizationLength M z := by simp [addFactorizationDist_def]

private lemma addEquiv_addFactorizationDist {N : Type*} [AddCommMonoid N]
    (φ : AddFactorization M ≃+ AddFactorization N) (z₁ z₂ : AddFactorization M) :
    addFactorizationDist (φ z₁) (φ z₂) = addFactorizationDist z₁ z₂ := by
  simp only [addFactorizationDist_def, ← addEquiv_finsupp_tsub φ,
    addEquiv_addFactorizationLength φ]

/-- Reduction invariance of `addFactorizationDist` under `addFactorizationReducedEquiv`. -/
@[simp, grind =]
theorem addFactorizationDist_reduced (z₁ z₂ : AddFactorization M) :
    addFactorizationDist (addFactorizationReducedEquiv M z₁) (addFactorizationReducedEquiv M z₂) =
      addFactorizationDist z₁ z₂ :=
  addEquiv_addFactorizationDist (addFactorizationReducedEquiv M) z₁ z₂

private lemma eq_single_one_of_length_eq_one {z : AddFactorization M}
    (hz : addFactorizationLength M z = 1) :
    ∃ a : {a : ReducedAddMonoid M // AddIrreducible a}, z = Finsupp.single a 1 := by
  have hne : z ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hz; omega
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hza_pos : 1 ≤ z a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
  have hsplit : z = Finsupp.single a (z a) + z.erase a := (Finsupp.single_add_erase a z).symm
  have hlen : z a + addFactorizationLength M (z.erase a) = 1 := by
    calc z a + addFactorizationLength M (z.erase a)
        = addFactorizationLength M (Finsupp.single a (z a) + z.erase a) := by
          rw [map_add, addFactorizationLength_single]
      _ = 1 := by rw [← hsplit, hz]
  have hza1 : z a = 1 := by omega
  have herase0 : z.erase a = 0 := addFactorizationLength_eq_zero_iff.mp (by omega)
  exact ⟨a, by rw [hsplit, hza1, herase0, add_zero]⟩

/-- In a cancellative monoid, two factorizations of the same element at distance `≤ 1` coincide. -/
theorem eq_of_mem_addFactorizationsOf_of_addFactorizationDist_le_one [IsCancelAdd M] {x : M}
    {z₁ z₂ : AddFactorization M} (hz₁ : z₁ ∈ addFactorizationsOf x)
    (hz₂ : z₂ ∈ addFactorizationsOf x) (hdist : addFactorizationDist z₁ z₂ ≤ 1) :
    z₁ = z₂ := by
  rw [mem_addFactorizationsOf_iff] at hz₁ hz₂
  have hmap_eq : addFactorizationMap M (z₁ - z₂) = addFactorizationMap M (z₂ - z₁) :=
    add_left_cancel (a := addFactorizationMap M (z₁ ⊓ z₂)) (by
      rw [← map_add, ← map_add, finsupp_inf_add_tsub, inf_comm z₁ z₂, finsupp_inf_add_tsub,
        hz₁, hz₂])
  rw [addFactorizationDist_def] at hdist
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_sup_left.trans hdist) with h0 | h1
  · have hd1 : z₁ - z₂ = 0 := addFactorizationLength_eq_zero_iff.mp h0
    have hd2 : z₂ - z₁ = 0 :=
      (addFactorizationMap_eq_zero_iff (z₂ - z₁)).mp (by rw [← hmap_eq, hd1, map_zero])
    exact le_antisymm (tsub_eq_zero_iff_le.mp hd1) (tsub_eq_zero_iff_le.mp hd2)
  · have hne2 : z₂ - z₁ ≠ 0 := fun h0 ↦ by
      have hd1 := (addFactorizationMap_eq_zero_iff (z₁ - z₂)).mp (by rw [hmap_eq, h0, map_zero])
      rw [hd1, map_zero] at h1; omega
    have h2 : addFactorizationLength M (z₂ - z₁) = 1 := le_antisymm (le_sup_right.trans hdist)
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt addFactorizationLength_eq_zero_iff.mp hne2)))
    obtain ⟨a, ha⟩ := eq_single_one_of_length_eq_one h1
    obtain ⟨b, hb⟩ := eq_single_one_of_length_eq_one h2
    have hab : a = b := Subtype.ext <| by
      have hm := hmap_eq
      rw [ha, hb, addFactorizationMap_single, addFactorizationMap_single, one_nsmul, one_nsmul]
        at hm
      exact hm
    have h1' : (z₁ - z₂) a = 1 := by rw [ha, Finsupp.single_eq_same]
    have h2' : (z₂ - z₁) a = 1 := by rw [hb, ← hab, Finsupp.single_eq_same]
    simp only [Finsupp.tsub_apply] at h1' h2'; omega

end Distance

end AddCommMonoid

namespace AddEquiv

/-- An additive equivalence preserves factorization distance under `addFactorizationEquiv`. -/
@[simp, grind =]
theorem addFactorizationDist_addFactorizationEquiv {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] (e : M ≃+ N) (z₁ z₂ : AddFactorization M) :
    AddCommMonoid.addFactorizationDist (PaperLib.AddEquiv.addFactorizationEquiv e z₁)
        (PaperLib.AddEquiv.addFactorizationEquiv e z₂) =
      AddCommMonoid.addFactorizationDist z₁ z₂ :=
  AddCommMonoid.addEquiv_addFactorizationDist (PaperLib.AddEquiv.addFactorizationEquiv e) z₁ z₂

end AddEquiv

/-! ### Factorization Chains and Chain Connectivity -/

namespace AddCommMonoid

section Chains

variable {M : Type*} [AddCommMonoid M]

/-- `γ : Fin (k + 1) → AddFactorization M` is an `m`-chain of `x` if all entries lie in
`addFactorizationsOf x` and consecutive steps have distance at most `m`. -/
def IsFactorizationChain (x : M) (m : ℕ) {k : ℕ}
    (γ : Fin (k + 1) → AddFactorization M) : Prop :=
  (∀ i : Fin (k + 1), γ i ∈ addFactorizationsOf x) ∧
    ∀ i : Fin k, addFactorizationDist (γ i.castSucc) (γ i.succ) ≤ m

/-- Definitional unfolding of `AddCommMonoid.IsFactorizationChain`. -/
lemma isFactorizationChain_def (x : M) (m : ℕ) {k : ℕ}
    (γ : Fin (k + 1) → AddFactorization M) :
    IsFactorizationChain x m γ ↔ (∀ i : Fin (k + 1), γ i ∈ addFactorizationsOf x) ∧
      ∀ i : Fin k, addFactorizationDist (γ i.castSucc) (γ i.succ) ≤ m := Iff.rfl

/-- Characterization of `AddCommMonoid.IsFactorizationChain`. -/
@[simp, grind =]
lemma isFactorizationChain_iff {x : M} {m k : ℕ} {γ : Fin (k + 1) → AddFactorization M} :
    IsFactorizationChain x m γ ↔ (∀ i : Fin (k + 1), γ i ∈ addFactorizationsOf x) ∧
      ∀ i : Fin k, addFactorizationDist (γ i.castSucc) (γ i.succ) ≤ m := Iff.rfl

/-- Every entry of an `m`-chain of `x` belongs to `addFactorizationsOf x`. -/
lemma IsFactorizationChain.mem {x : M} {m k : ℕ} {γ : Fin (k + 1) → AddFactorization M}
    (hγ : IsFactorizationChain x m γ) (i : Fin (k + 1)) : γ i ∈ addFactorizationsOf x := hγ.1 i

/-- Consecutive entries of an `m`-chain have distance at most `m`. -/
lemma IsFactorizationChain.dist_le {x : M} {m k : ℕ} {γ : Fin (k + 1) → AddFactorization M}
    (hγ : IsFactorizationChain x m γ) (i : Fin k) :
    addFactorizationDist (γ i.castSucc) (γ i.succ) ≤ m := hγ.2 i

/-- Monotonicity of `IsFactorizationChain` in the step bound `m`. -/
lemma IsFactorizationChain.mono {x : M} {m n k : ℕ} {γ : Fin (k + 1) → AddFactorization M}
    (hmn : m ≤ n) (hγ : IsFactorizationChain x m γ) : IsFactorizationChain x n γ :=
  ⟨hγ.1, fun i ↦ (hγ.2 i).trans hmn⟩

/-- Reversing an `m`-chain yields an `m`-chain. -/
lemma IsFactorizationChain.rev {x : M} {m k : ℕ} {γ : Fin (k + 1) → AddFactorization M}
    (hγ : IsFactorizationChain x m γ) :
    IsFactorizationChain x m (fun i : Fin (k + 1) ↦ γ i.rev) :=
  ⟨fun i ↦ hγ.1 i.rev, fun i ↦ by
    dsimp only; rw [Fin.rev_castSucc, Fin.rev_succ, addFactorizationDist_symm]; exact hγ.2 i.rev⟩

/-- Right translation of an `m`-chain of `x` by `w ∈ addFactorizationsOf y`. -/
lemma IsFactorizationChain.add_right {x y : M} {m k : ℕ}
    {γ : Fin (k + 1) → AddFactorization M} (hγ : IsFactorizationChain x m γ)
    {w : AddFactorization M} (hw : w ∈ addFactorizationsOf y) :
    IsFactorizationChain (x + y) m (fun i ↦ γ i + w) :=
  ⟨fun i ↦ add_mem_addFactorizationsOf_add (hγ.1 i) hw,
    fun i ↦ by rw [addFactorizationDist_add_right]; exact hγ.2 i⟩

/-- Left translation of an `m`-chain of `y` by `w ∈ addFactorizationsOf x`. -/
lemma IsFactorizationChain.add_left {x y : M} {m k : ℕ}
    {γ : Fin (k + 1) → AddFactorization M} (hγ : IsFactorizationChain y m γ)
    {w : AddFactorization M} (hw : w ∈ addFactorizationsOf x) :
    IsFactorizationChain (x + y) m (fun i ↦ w + γ i) := by
  rw [add_comm x y]; simpa only [add_comm w _] using hγ.add_right hw

/-- Two factorizations `z₁, z₂` of `x` are `m`-chain-connected if an `m`-chain of `x` joins
`z₁` to `z₂`. -/
def IsChainConnected (x : M) (m : ℕ) (z₁ z₂ : AddFactorization M) : Prop :=
  ∃ (k : ℕ) (γ : Fin (k + 1) → AddFactorization M),
    γ 0 = z₁ ∧ γ (Fin.last k) = z₂ ∧ IsFactorizationChain x m γ

/-- Definitional unfolding of `AddCommMonoid.IsChainConnected`. -/
lemma isChainConnected_def (x : M) (m : ℕ) (z₁ z₂ : AddFactorization M) :
    IsChainConnected x m z₁ z₂ ↔ ∃ (k : ℕ) (γ : Fin (k + 1) → AddFactorization M),
      γ 0 = z₁ ∧ γ (Fin.last k) = z₂ ∧ IsFactorizationChain x m γ := Iff.rfl

/-- Characterization of `AddCommMonoid.IsChainConnected`. -/
lemma isChainConnected_iff {x : M} {m : ℕ} {z₁ z₂ : AddFactorization M} :
    IsChainConnected x m z₁ z₂ ↔ ∃ (k : ℕ) (γ : Fin (k + 1) → AddFactorization M),
      γ 0 = z₁ ∧ γ (Fin.last k) = z₂ ∧ IsFactorizationChain x m γ := Iff.rfl

/-- The left endpoint of an `m`-chain connection lies in `addFactorizationsOf x`. -/
lemma IsChainConnected.mem_left {x : M} {m : ℕ} {z₁ z₂ : AddFactorization M}
    (h : IsChainConnected x m z₁ z₂) : z₁ ∈ addFactorizationsOf x :=
  let ⟨_, _, h0, _, hγ⟩ := h; h0 ▸ hγ.mem 0

/-- The right endpoint of an `m`-chain connection lies in `addFactorizationsOf x`. -/
lemma IsChainConnected.mem_right {x : M} {m : ℕ} {z₁ z₂ : AddFactorization M}
    (h : IsChainConnected x m z₁ z₂) : z₂ ∈ addFactorizationsOf x :=
  let ⟨k, _, _, hlast, hγ⟩ := h; hlast ▸ hγ.mem (Fin.last k)

/-- Reflexivity of `IsChainConnected` on `addFactorizationsOf x`. -/
lemma IsChainConnected.refl {x : M} {m : ℕ} {z : AddFactorization M}
    (hz : z ∈ addFactorizationsOf x) : IsChainConnected x m z z :=
  ⟨0, fun _ ↦ z, rfl, rfl, fun _ ↦ hz, fun i ↦ Fin.elim0 i⟩

/-- Any two factorizations of `x` at distance at most `m` are `m`-chain-connected. -/
lemma IsChainConnected.of_dist_le {x : M} {m : ℕ} {z₁ z₂ : AddFactorization M}
    (hz₁ : z₁ ∈ addFactorizationsOf x) (hz₂ : z₂ ∈ addFactorizationsOf x)
    (hdist : addFactorizationDist z₁ z₂ ≤ m) : IsChainConnected x m z₁ z₂ :=
  ⟨1, fun i ↦ if i = 0 then z₁ else z₂, rfl, by simp,
    fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i; exact hdist⟩

/-- Symmetry of `IsChainConnected`. -/
lemma IsChainConnected.symm {x : M} {m : ℕ} {z₁ z₂ : AddFactorization M}
    (h : IsChainConnected x m z₁ z₂) : IsChainConnected x m z₂ z₁ :=
  let ⟨k, γ, h0, hlast, hγ⟩ := h
  ⟨k, fun i ↦ γ i.rev, by dsimp only; rw [Fin.rev_zero, hlast],
    by dsimp only; rw [Fin.rev_last, h0], hγ.rev⟩

private lemma isChainConnected_snoc {x : M} {m : ℕ} {z₁ z₂ z₃ : AddFactorization M}
    (h : IsChainConnected x m z₁ z₂) (hz₃ : z₃ ∈ addFactorizationsOf x)
    (hdist : addFactorizationDist z₂ z₃ ≤ m) : IsChainConnected x m z₁ z₃ := by
  obtain ⟨k, γ, h0, hlast, hγ⟩ := h
  refine ⟨k + 1, Fin.snoc γ z₃, by simpa only [Fin.snoc_apply_zero] using h0, by simp,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hz₃
    | cast j => simpa only [Fin.snoc_castSucc] using hγ.mem j
  · induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast] using hdist
    | cast j =>
      have hcs : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hγ.dist_le j

/-- Transitivity of `IsChainConnected` via chain concatenation. -/
lemma IsChainConnected.trans {x : M} {m : ℕ} {z₁ z₂ z₃ : AddFactorization M}
    (h₁ : IsChainConnected x m z₁ z₂) (h₂ : IsChainConnected x m z₂ z₃) :
    IsChainConnected x m z₁ z₃ := by
  obtain ⟨k, γ, h0, hlast, hγ⟩ := h₂
  induction k generalizing z₃ with
  | zero => simpa only [Fin.last_zero, h0, ← hlast] using h₁
  | succ k ih =>
    exact isChainConnected_snoc (ih (fun j ↦ γ j.castSucc) h0 rfl
      ⟨fun j ↦ hγ.mem j.castSucc, fun j ↦ hγ.dist_le j.castSucc⟩)
      (hlast ▸ hγ.mem (Fin.last (k + 1))) (hlast ▸ hγ.dist_le (Fin.last k))

/-- Monotonicity of `IsChainConnected` in the step bound `m`. -/
lemma IsChainConnected.mono {x : M} {m n : ℕ} {z₁ z₂ : AddFactorization M}
    (hmn : m ≤ n) (h : IsChainConnected x m z₁ z₂) : IsChainConnected x n z₁ z₂ :=
  let ⟨k, γ, h0, hlast, hγ⟩ := h; ⟨k, γ, h0, hlast, hγ.mono hmn⟩

/-- Two factorizations of `x` are `0`-chain-connected iff they lie in `addFactorizationsOf x`
and are equal. -/
@[simp, grind =]
lemma isChainConnected_zero_iff {x : M} {z₁ z₂ : AddFactorization M} :
    IsChainConnected x 0 z₁ z₂ ↔ z₁ ∈ addFactorizationsOf x ∧ z₁ = z₂ := by
  constructor
  · rintro ⟨k, γ, h0, hlast, hγ⟩
    refine ⟨h0 ▸ hγ.mem 0, ?_⟩
    have hconst : ∀ j : Fin (k + 1), γ j = γ 0 := fun ⟨j, hj⟩ ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hstep := hγ.dist_le ⟨j, by omega⟩
        rw [Nat.le_zero, addFactorizationDist_eq_zero_iff] at hstep
        exact hstep.symm.trans (ih (by omega))
    rw [← h0, ← hlast, hconst (Fin.last k)]
  · rintro ⟨hz₁, rfl⟩; exact IsChainConnected.refl hz₁

/-- Right translation of an `m`-chain connection by `w ∈ addFactorizationsOf y`. -/
lemma IsChainConnected.add_right {x y : M} {m : ℕ} {z₁ z₂ w : AddFactorization M}
    (h : IsChainConnected x m z₁ z₂) (hw : w ∈ addFactorizationsOf y) :
    IsChainConnected (x + y) m (z₁ + w) (z₂ + w) :=
  let ⟨k, γ, h0, hlast, hγ⟩ := h
  ⟨k, fun i ↦ γ i + w, by simp [h0], by simp [hlast], hγ.add_right hw⟩

/-- Left translation of an `m`-chain connection by `w ∈ addFactorizationsOf x`. -/
lemma IsChainConnected.add_left {x y : M} {m : ℕ} {z₁ z₂ w : AddFactorization M}
    (h : IsChainConnected y m z₁ z₂) (hw : w ∈ addFactorizationsOf x) :
    IsChainConnected (x + y) m (w + z₁) (w + z₂) :=
  let ⟨k, γ, h0, hlast, hγ⟩ := h
  ⟨k, fun i ↦ w + γ i, by simp [h0], by simp [hlast], hγ.add_left hw⟩

end Chains

end AddCommMonoid

/-! ### Elementwise and Global Catenary Degrees -/

namespace AddCommMonoid

section CatenaryDegree

variable {M : Type*} [AddCommMonoid M]

/-- The catenary degree `catenaryDegreeOf x : ℕ∞` of `x : M`. -/
noncomputable def catenaryDegreeOf (x : M) : ℕ∞ :=
  sInf { N : ℕ∞ | ∀ z₁ ∈ addFactorizationsOf x, ∀ z₂ ∈ addFactorizationsOf x,
    ∃ (k : ℕ) (γ : Fin (k + 1) → AddFactorization M),
      γ 0 = z₁ ∧ γ (Fin.last k) = z₂ ∧ (∀ i, γ i ∈ addFactorizationsOf x) ∧
        ∀ i : Fin k, (addFactorizationDist (γ i.castSucc) (γ i.succ) : ℕ∞) ≤ N }

/-- Definitional unfolding of `AddCommMonoid.catenaryDegreeOf`. -/
lemma catenaryDegreeOf_def (x : M) :
    catenaryDegreeOf x =
      sInf { N : ℕ∞ | ∀ z₁ ∈ addFactorizationsOf x, ∀ z₂ ∈ addFactorizationsOf x,
        ∃ (k : ℕ) (γ : Fin (k + 1) → AddFactorization M),
          γ 0 = z₁ ∧ γ (Fin.last k) = z₂ ∧ (∀ i, γ i ∈ addFactorizationsOf x) ∧
            ∀ i : Fin k, (addFactorizationDist (γ i.castSucc) (γ i.succ) : ℕ∞) ≤ N } := rfl

/-- Upper-bound characterization of `catenaryDegreeOf x` for any `N : ℕ∞`. -/
theorem catenaryDegreeOf_le_iff {x : M} {N : ℕ∞} :
    catenaryDegreeOf x ≤ N ↔
      ∀ z₁ ∈ addFactorizationsOf x, ∀ z₂ ∈ addFactorizationsOf x,
        ∃ (k : ℕ) (γ : Fin (k + 1) → AddFactorization M),
          γ 0 = z₁ ∧ γ (Fin.last k) = z₂ ∧ (∀ i, γ i ∈ addFactorizationsOf x) ∧
            ∀ i : Fin k, (addFactorizationDist (γ i.castSucc) (γ i.succ) : ℕ∞) ≤ N := by
  let S : Set ℕ∞ :=
    { N' : ℕ∞ | ∀ z₁ ∈ addFactorizationsOf x, ∀ z₂ ∈ addFactorizationsOf x,
      ∃ (k : ℕ) (γ : Fin (k + 1) → AddFactorization M),
        γ 0 = z₁ ∧ γ (Fin.last k) = z₂ ∧ (∀ i, γ i ∈ addFactorizationsOf x) ∧
          ∀ i : Fin k, (addFactorizationDist (γ i.castSucc) (γ i.succ) : ℕ∞) ≤ N' }
  have htop : ⊤ ∈ S := fun z₁ hz₁ z₂ hz₂ ↦
    ⟨1, fun i ↦ if i = 0 then z₁ else z₂, rfl, by simp,
      fun i ↦ by fin_cases i <;> assumption, fun _ ↦ le_top⟩
  refine ⟨fun hle z₁ hz₁ z₂ hz₂ ↦ ?_, fun hN ↦ sInf_le hN⟩
  obtain ⟨k, γ, h0, hlast, hmemγ, hdist⟩ := csInf_mem ⟨⊤, htop⟩ z₁ hz₁ z₂ hz₂
  exact ⟨k, γ, h0, hlast, hmemγ, fun i ↦ (hdist i).trans hle⟩

/-- Upper-bound characterization of `catenaryDegreeOf x ≤ (m : ℕ∞)` via `IsChainConnected`. -/
theorem catenaryDegreeOf_le_natCast_iff {x : M} {m : ℕ} :
    catenaryDegreeOf x ≤ (m : ℕ∞) ↔
      ∀ z₁ ∈ addFactorizationsOf x, ∀ z₂ ∈ addFactorizationsOf x,
        IsChainConnected x m z₁ z₂ := by
  rw [catenaryDegreeOf_le_iff]; simp only [Nat.cast_le, IsChainConnected, IsFactorizationChain]

/-- Lower-bound characterization `(m : ℕ∞) < catenaryDegreeOf x`. -/
theorem natCast_lt_catenaryDegreeOf_iff {x : M} {m : ℕ} :
    (m : ℕ∞) < catenaryDegreeOf x ↔
      ∃ z₁ ∈ addFactorizationsOf x, ∃ z₂ ∈ addFactorizationsOf x,
        ¬ IsChainConnected x m z₁ z₂ := by
  rw [← not_le, catenaryDegreeOf_le_natCast_iff]; push Not; rfl

/-- An element has catenary degree `0` iff its factorization set is a subsingleton. -/
theorem catenaryDegreeOf_eq_zero_iff {x : M} :
    catenaryDegreeOf x = 0 ↔ (addFactorizationsOf x).Subsingleton := by
  rw [← le_zero_iff, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, catenaryDegreeOf_le_natCast_iff]
  simp only [isChainConnected_zero_iff]
  exact ⟨fun h z₁ hz₁ z₂ hz₂ ↦ (h z₁ hz₁ z₂ hz₂).2, fun h z₁ hz₁ z₂ hz₂ ↦ ⟨hz₁, h hz₁ hz₂⟩⟩

/-- The zero element has catenary degree `0`. -/
lemma catenaryDegreeOf_zero : catenaryDegreeOf (0 : M) = 0 := by
  rw [catenaryDegreeOf_eq_zero_iff, addFactorizationsOf_zero]; exact Set.subsingleton_singleton

end CatenaryDegree

end AddCommMonoid

section UnitAndAtom

open _root_.AddCommMonoid

namespace IsAddUnit

/-- Every additive unit has catenary degree `0`. -/
@[simp]
theorem catenaryDegreeOf_eq_zero {M : Type*} [AddCommMonoid M] {u : M} (hu : IsAddUnit u) :
    catenaryDegreeOf u = 0 := by
  rw [catenaryDegreeOf_eq_zero_iff, PaperLib.IsAddUnit.addFactorizationsOf_eq hu]
  exact Set.subsingleton_singleton

end IsAddUnit

namespace AddIrreducible

/-- Every additive atom has catenary degree `0`. -/
@[simp]
theorem catenaryDegreeOf_eq_zero {M : Type*} [AddCommMonoid M] {a : M} (ha : AddIrreducible a) :
    catenaryDegreeOf a = 0 := by
  rw [catenaryDegreeOf_eq_zero_iff, PaperLib.AddIrreducible.addFactorizationsOf_eq ha]
  exact Set.subsingleton_singleton

end AddIrreducible

end UnitAndAtom

namespace AddCommMonoid

section CatenaryDegree

variable {M : Type*} [AddCommMonoid M]

/-- In a cancellative monoid, every nonzero element catenary degree is at least `2`. -/
theorem two_le_catenaryDegreeOf_of_pos [IsCancelAdd M] {x : M}
    (hx : 0 < catenaryDegreeOf x) : 2 ≤ catenaryDegreeOf x := by
  by_contra! hlt
  have hle1 : catenaryDegreeOf x ≤ ((1 : ℕ) : ℕ∞) := Order.le_of_lt_succ hlt
  rw [catenaryDegreeOf_le_natCast_iff] at hle1
  have hsub : (addFactorizationsOf x).Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦ by
    obtain ⟨k, γ, rfl, rfl, hγ⟩ := hle1 z₁ hz₁ z₂ hz₂
    have hconst : ∀ j : Fin (k + 1), γ j = γ 0 := fun ⟨j, hj⟩ ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hstep := eq_of_mem_addFactorizationsOf_of_addFactorizationDist_le_one
          (hγ.mem _) (hγ.mem _) (hγ.dist_le ⟨j, by omega⟩)
        exact hstep.symm.trans (ih (by omega))
    exact (hconst (Fin.last k)).symm
  exact hx.ne' (catenaryDegreeOf_eq_zero_iff.mpr hsub)

variable (M) in
/-- The set of strictly positive element catenary degrees of `M`. -/
noncomputable def positiveCatenaryDegrees : Set ℕ∞ :=
  { c : ℕ∞ | ∃ x : M, catenaryDegreeOf x = c ∧ 0 < c }

variable (M) in
/-- Definitional unfolding of `AddCommMonoid.positiveCatenaryDegrees`. -/
lemma positiveCatenaryDegrees_def :
    positiveCatenaryDegrees M = { c : ℕ∞ | ∃ x : M, catenaryDegreeOf x = c ∧ 0 < c } := rfl

/-- Membership criterion for `AddCommMonoid.positiveCatenaryDegrees M`. -/
@[simp, grind =]
lemma mem_positiveCatenaryDegrees_iff {c : ℕ∞} :
    c ∈ positiveCatenaryDegrees M ↔ ∃ x : M, catenaryDegreeOf x = c ∧ 0 < c := Iff.rfl

variable (M) in
/-- The global catenary degree `catenaryDegree M : ℕ∞`. -/
noncomputable def catenaryDegree : ℕ∞ := sSup (positiveCatenaryDegrees M)

variable (M) in
/-- Definitional unfolding of `AddCommMonoid.catenaryDegree`. -/
lemma catenaryDegree_def : catenaryDegree M = sSup (positiveCatenaryDegrees M) := rfl

variable (M) in
/-- The catenary degree of `M` equals `⨆ x : M, catenaryDegreeOf x`. -/
theorem catenaryDegree_eq_iSup : catenaryDegree M = ⨆ x : M, catenaryDegreeOf x := by
  rw [catenaryDegree_def]
  refine le_antisymm (sSup_le fun c hc ↦ ?_) (iSup_le fun x ↦ ?_)
  · obtain ⟨x, rfl, _⟩ := mem_positiveCatenaryDegrees_iff.mp hc
    exact le_iSup (fun y : M ↦ catenaryDegreeOf y) x
  · rcases eq_or_ne (catenaryDegreeOf x) 0 with hx0 | hxne
    · rw [hx0]; exact bot_le
    · exact le_sSup ⟨x, rfl, pos_iff_ne_zero.mpr hxne⟩

/-- Every element's catenary degree is at most the global catenary degree of `M`. -/
theorem catenaryDegreeOf_le_catenaryDegree (x : M) : catenaryDegreeOf x ≤ catenaryDegree M := by
  rw [catenaryDegree_eq_iSup]; exact le_iSup (fun y : M ↦ catenaryDegreeOf y) x

/-- Upper-bound characterization of `catenaryDegree M ≤ N`. -/
theorem catenaryDegree_le_iff {N : ℕ∞} :
    catenaryDegree M ≤ N ↔ ∀ x : M, catenaryDegreeOf x ≤ N := by
  rw [catenaryDegree_eq_iSup, iSup_le_iff]

/-- Upper-bound characterization of `catenaryDegree M ≤ (m : ℕ∞)`. -/
theorem catenaryDegree_le_natCast_iff {m : ℕ} :
    catenaryDegree M ≤ (m : ℕ∞) ↔
      ∀ (x : M), ∀ z₁ ∈ addFactorizationsOf x, ∀ z₂ ∈ addFactorizationsOf x,
        IsChainConnected x m z₁ z₂ := by
  simp only [catenaryDegree_le_iff, catenaryDegreeOf_le_natCast_iff]

/-- The global catenary degree of `M` is `0` iff every element has at most one factorization. -/
theorem catenaryDegree_eq_zero_iff :
    catenaryDegree M = 0 ↔ ∀ x : M, (addFactorizationsOf x).Subsingleton := by
  simp only [catenaryDegree_eq_iSup, ENat.iSup_eq_zero, catenaryDegreeOf_eq_zero_iff]

/-- An atomic additive commutative monoid has catenary degree `0` iff it is a UFM. -/
theorem catenaryDegree_eq_zero_iff_isUniqueFactorizationAddMonoid [IsAtomicAddMonoid M] :
    catenaryDegree M = 0 ↔ IsUniqueFactorizationAddMonoid M := by
  rw [catenaryDegree_eq_zero_iff, isUniqueFactorizationAddMonoid_iff]
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- In a cancellative monoid, a strictly positive catenary degree is at least `2`. -/
theorem two_le_catenaryDegree_of_pos [IsCancelAdd M] (hM : 0 < catenaryDegree M) :
    2 ≤ catenaryDegree M := by
  have hex : ∃ x : M, 0 < catenaryDegreeOf x := by
    by_contra! h0
    have hz : catenaryDegree M = 0 := by
      rw [catenaryDegree_eq_iSup, ENat.iSup_eq_zero]
      exact fun x ↦ le_zero_iff.mp (h0 x)
    exact hM.ne' hz
  obtain ⟨x, hx⟩ := hex
  exact (two_le_catenaryDegreeOf_of_pos hx).trans (catenaryDegreeOf_le_catenaryDegree x)

end CatenaryDegree

end AddCommMonoid

/-! ### Equivalence and Reduction Invariance -/

section EquivAndReduction

open _root_.AddCommMonoid

namespace AddEquiv

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

private lemma mem_addFactorizationsOf_addFactorizationEquiv (e : M ≃+ N) (x : M)
    (z : AddFactorization M) :
    PaperLib.AddEquiv.addFactorizationEquiv e z ∈ addFactorizationsOf (e x) ↔
      z ∈ addFactorizationsOf x := by
  rw [mem_addFactorizationsOf_iff, mem_addFactorizationsOf_iff,
    PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e,
    ← PaperLib.AddEquiv.toReducedAddEquiv_toReduced e x,
    (PaperLib.AddEquiv.toReducedAddEquiv e).injective.eq_iff]

/-- An additive equivalence `e : M ≃+ N` preserves `IsChainConnected`. -/
theorem isChainConnected_iff (e : M ≃+ N) {x : M} {m : ℕ} {z₁ z₂ : AddFactorization M} :
    IsChainConnected (e x) m (PaperLib.AddEquiv.addFactorizationEquiv e z₁)
        (PaperLib.AddEquiv.addFactorizationEquiv e z₂) ↔
      IsChainConnected x m z₁ z₂ := by
  constructor
  · rintro ⟨k, γ, h0, hlast, hγ⟩
    refine ⟨k, fun i ↦ (PaperLib.AddEquiv.addFactorizationEquiv e).symm (γ i),
      by simp [h0], by simp [hlast], fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [← mem_addFactorizationsOf_addFactorizationEquiv e x,
        (PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply]; exact hγ.mem i
    · dsimp only
      rw [← e.addFactorizationDist_addFactorizationEquiv,
        (PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply,
        (PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply]
      exact hγ.dist_le i
  · rintro ⟨k, γ, h0, hlast, hγ⟩
    exact ⟨k, fun i ↦ PaperLib.AddEquiv.addFactorizationEquiv e (γ i),
      by simp [h0], by simp [hlast],
      fun i ↦ (mem_addFactorizationsOf_addFactorizationEquiv e x _).mpr (hγ.mem i),
      fun i ↦ by dsimp only; rw [e.addFactorizationDist_addFactorizationEquiv]; exact hγ.dist_le i⟩

private lemma catenaryDegreeOf_le_of_equiv {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : AddFactorization A ≃+ AddFactorization B) {a : A} {b : B}
    (hmem : ∀ z : AddFactorization A, φ z ∈ addFactorizationsOf b ↔ z ∈ addFactorizationsOf a) :
    catenaryDegreeOf b ≤ catenaryDegreeOf a := by
  rw [catenaryDegreeOf_le_iff]
  intro w₁ hw₁ w₂ hw₂
  have hle : catenaryDegreeOf a ≤ catenaryDegreeOf a := le_rfl
  rw [catenaryDegreeOf_le_iff] at hle
  obtain ⟨k, γ, h0, hlast, hmemγ, hdist⟩ := hle (φ.symm w₁)
    (by rw [← hmem, φ.apply_symm_apply]; exact hw₁)
    (φ.symm w₂) (by rw [← hmem, φ.apply_symm_apply]; exact hw₂)
  refine ⟨k, fun i ↦ φ (γ i), by simp [h0], by simp [hlast],
    fun i ↦ (hmem _).mpr (hmemγ i), fun i ↦ ?_⟩
  simpa [addEquiv_addFactorizationDist φ] using hdist i

private lemma catenaryDegreeOf_eq_of_equiv {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : AddFactorization A ≃+ AddFactorization B) {a : A} {b : B}
    (hmem : ∀ z : AddFactorization A, φ z ∈ addFactorizationsOf b ↔ z ∈ addFactorizationsOf a) :
    catenaryDegreeOf b = catenaryDegreeOf a :=
  le_antisymm (catenaryDegreeOf_le_of_equiv φ hmem)
    (catenaryDegreeOf_le_of_equiv φ.symm fun w ↦ by rw [← hmem (φ.symm w), φ.apply_symm_apply])

/-- An additive equivalence preserves elementwise catenary degrees. -/
theorem catenaryDegreeOf_congr (e : M ≃+ N) (x : M) :
    catenaryDegreeOf (e x) = catenaryDegreeOf x :=
  catenaryDegreeOf_eq_of_equiv (PaperLib.AddEquiv.addFactorizationEquiv e)
    (mem_addFactorizationsOf_addFactorizationEquiv e x)

/-- An additive equivalence `e : M ≃+ N` preserves the global catenary degree. -/
theorem catenaryDegree_congr (e : M ≃+ N) : catenaryDegree M = catenaryDegree N := by
  rw [catenaryDegree_eq_iSup, catenaryDegree_eq_iSup]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun y ↦ ?_)
  · rw [← e.catenaryDegreeOf_congr x]; exact le_iSup (fun y : N ↦ catenaryDegreeOf y) (e x)
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.catenaryDegreeOf_congr x]; exact le_iSup (fun x : M ↦ catenaryDegreeOf x) x

end AddEquiv

namespace AddCommMonoid

private noncomputable def reducedSelfEquiv (M : Type*) [AddCommMonoid M] :
    ReducedAddMonoid M ≃+ ReducedAddMonoid (ReducedAddMonoid M) :=
  AddEquiv.ofBijective toReduced
    ⟨fun a b hab ↦ by
      obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hab
      rw [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu; exact hu,
    toReduced_surjective⟩

private noncomputable def factorReducedEquivLocal (M : Type*) [AddCommMonoid M] :
    AddFactorization M ≃+ AddFactorization (ReducedAddMonoid M) :=
  Finsupp.domCongr
    { toFun := fun a ↦ ⟨reducedSelfEquiv M a.1, a.2.map (reducedSelfEquiv M)⟩
      invFun := fun b ↦ ⟨(reducedSelfEquiv M).symm b.1, b.2.map (reducedSelfEquiv M).symm⟩
      left_inv := fun a ↦ Subtype.ext ((reducedSelfEquiv M).symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext ((reducedSelfEquiv M).apply_symm_apply b.1) }

private lemma mem_addFactorizationsOf_factorReducedEquivLocal (M : Type*) [AddCommMonoid M]
    (x : M) (z : AddFactorization M) :
    factorReducedEquivLocal M z ∈ addFactorizationsOf (toReduced x) ↔
      z ∈ addFactorizationsOf x := by
  have hmap : addFactorizationMap (ReducedAddMonoid M) (factorReducedEquivLocal M z) =
      reducedSelfEquiv M (addFactorizationMap M z) := by
    refine z.induction (by simp only [map_zero]) fun a n _ _ _ ih ↦ ?_
    have hsingle : factorReducedEquivLocal M (Finsupp.single a n) =
        Finsupp.single ⟨reducedSelfEquiv M a.1, a.2.map (reducedSelfEquiv M)⟩ n :=
      PaperLib.Finsupp.domCongr_single _ a n
    rw [map_add (factorReducedEquivLocal M), map_add, hsingle, addFactorizationMap_single, ih,
      map_add (addFactorizationMap M), addFactorizationMap_single, map_add (reducedSelfEquiv M),
      map_nsmul (reducedSelfEquiv M)]
  rw [mem_addFactorizationsOf_iff, mem_addFactorizationsOf_iff, hmap]
  change reducedSelfEquiv M (addFactorizationMap M z) = reducedSelfEquiv M (toReduced x) ↔ _
  exact (reducedSelfEquiv M).injective.eq_iff

/-- The catenary degree is invariant under passing to `ReducedAddMonoid M`. -/
theorem reducedAddMonoid_catenaryDegree (M : Type*) [AddCommMonoid M] :
    catenaryDegree (ReducedAddMonoid M) = catenaryDegree M := by
  rw [catenaryDegree_eq_iSup, catenaryDegree_eq_iSup]
  refine le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun x ↦ ?_)
  · obtain ⟨x, rfl⟩ := toReduced_surjective y
    rw [AddEquiv.catenaryDegreeOf_eq_of_equiv (factorReducedEquivLocal M)
      (mem_addFactorizationsOf_factorReducedEquivLocal M x)]
    exact le_iSup (fun z : M ↦ catenaryDegreeOf z) x
  · rw [← AddEquiv.catenaryDegreeOf_eq_of_equiv (factorReducedEquivLocal M)
      (mem_addFactorizationsOf_factorReducedEquivLocal M x)]
    exact le_iSup (fun y : ReducedAddMonoid M ↦ catenaryDegreeOf y) (toReduced x)

end AddCommMonoid

end EquivAndReduction

/-! ### Direct Product and Prime-Splitting Formulas -/

namespace AddCommMonoid

section Products

private noncomputable def prodReducedAddEquiv (M N : Type*) [AddCommMonoid M] [AddCommMonoid N] :
    ReducedAddMonoid (M × N) ≃+ ReducedAddMonoid M × ReducedAddMonoid N :=
  let fwd : ReducedAddMonoid (M × N) →+ ReducedAddMonoid M × ReducedAddMonoid N :=
    (unitAddCon (M × N)).lift
      { toFun := fun p ↦ (toReduced p.1, toReduced p.2)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp } fun _ _ hab ↦ by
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
      have hunit : IsAddUnit ((u : M), (0 : N)) := ⟨⟨(u, 0), ((-u : AddUnits M), 0),
        Prod.ext u.add_neg (add_zero 0), Prod.ext u.neg_add (add_zero 0)⟩, rfl⟩
      exact toReduced_eq_iff.mpr ⟨hunit.addUnit, Prod.ext (by simpa using hu) (add_zero 0)⟩
  let inv2 : ReducedAddMonoid N →+ ReducedAddMonoid (M × N) :=
    (unitAddCon N).lift (toReduced.comp (AddMonoidHom.inr M N)) fun _ _ hab ↦ by
      obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
      have hunit : IsAddUnit ((0 : M), (u : N)) := ⟨⟨(0, u), (0, (-u : AddUnits N)),
        Prod.ext (add_zero 0) u.add_neg, Prod.ext (add_zero 0) u.neg_add⟩, rfl⟩
      exact toReduced_eq_iff.mpr ⟨hunit.addUnit, Prod.ext (add_zero 0) (by simpa using hu)⟩
  AddMonoidHom.toAddEquiv fwd (inv1.coprod inv2)
    (AddMonoidHom.ext fun x ↦ by
      induction x using ReducedAddMonoid.induction_on with | h p =>
        change toReduced (p.1, (0 : N)) + toReduced ((0 : M), p.2) = toReduced p
        rw [← map_add]; exact congrArg toReduced (Prod.ext (add_zero p.1) (zero_add p.2)))
    (AddMonoidHom.ext fun ⟨x, y⟩ ↦ by
      induction x using ReducedAddMonoid.induction_on with | h a =>
        induction y using ReducedAddMonoid.induction_on with | h b =>
          change fwd (toReduced (a, (0 : N)) + toReduced ((0 : M), b)) = (toReduced a, toReduced b)
          rw [← map_add]; exact Prod.ext (congrArg toReduced (add_zero a))
            (congrArg toReduced (zero_add b)))

private lemma addIrreducible_prod_iff {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [Subsingleton (AddUnits R)] [Subsingleton (AddUnits S)] {a : R} {b : S} :
    AddIrreducible (a, b) ↔ (AddIrreducible a ∧ b = 0) ∨ (a = 0 ∧ AddIrreducible b) := by
  have hsub : Subsingleton (AddUnits (R × S)) := (subsingleton_addUnits_iff (R × S)).mpr
    fun u v huv ↦ Prod.ext
      ((subsingleton_addUnits_iff R).mp inferInstance u.1 v.1 (congrArg Prod.fst huv))
      ((subsingleton_addUnits_iff S).mp inferInstance u.2 v.2 (congrArg Prod.snd huv))
  rw [addIrreducible_iff_of_subsingleton_addUnits]
  constructor
  · rintro ⟨hne, hdec⟩
    rcases hdec (a, 0) (0, b) (Prod.ext (add_zero a).symm (zero_add b).symm) with h1 | h2
    · obtain rfl : a = 0 := congrArg Prod.fst h1
      exact Or.inr ⟨rfl, addIrreducible_iff_of_subsingleton_addUnits.mpr
        ⟨fun hb ↦ hne (Prod.ext rfl hb), fun v₁ v₂ hv ↦ (hdec (0, v₁) (0, v₂)
          (Prod.ext (add_zero 0).symm hv)).imp (congrArg Prod.snd) (congrArg Prod.snd)⟩⟩
    · obtain rfl : b = 0 := congrArg Prod.snd h2
      exact Or.inl ⟨addIrreducible_iff_of_subsingleton_addUnits.mpr
        ⟨fun ha ↦ hne (Prod.ext ha rfl), fun u₁ u₂ hu ↦ (hdec (u₁, 0) (u₂, 0)
          (Prod.ext hu (add_zero 0).symm)).imp (congrArg Prod.fst) (congrArg Prod.fst)⟩, rfl⟩
  · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩)
    · refine ⟨fun h ↦ ha.ne_zero (congrArg Prod.fst h), fun u v huv ↦ ?_⟩
      have hb0 : u.2 + v.2 = 0 := (congrArg Prod.snd huv).symm
      have hu2 : u.2 = 0 := (subsingleton_addUnits_iff S).mp inferInstance u.2 v.2 hb0
      have hv2 : v.2 = 0 :=
        (subsingleton_addUnits_iff S).mp inferInstance v.2 u.2 (add_comm u.2 v.2 ▸ hb0)
      exact ((addIrreducible_iff_of_subsingleton_addUnits.mp ha).2 u.1 v.1
        (congrArg Prod.fst huv)).imp (fun h1 ↦ Prod.ext h1 hu2) (fun h2 ↦ Prod.ext h2 hv2)
    · refine ⟨fun h ↦ hb.ne_zero (congrArg Prod.snd h), fun u v huv ↦ ?_⟩
      have ha0 : u.1 + v.1 = 0 := (congrArg Prod.fst huv).symm
      have hu1 : u.1 = 0 := (subsingleton_addUnits_iff R).mp inferInstance u.1 v.1 ha0
      have hv1 : v.1 = 0 :=
        (subsingleton_addUnits_iff R).mp inferInstance v.1 u.1 (add_comm u.1 v.1 ▸ ha0)
      exact ((addIrreducible_iff_of_subsingleton_addUnits.mp hb).2 u.2 v.2
        (congrArg Prod.snd huv)).imp (fun h1 ↦ Prod.ext hu1 h1) (fun h2 ↦ Prod.ext hv1 h2)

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
    · dsimp only; simp only [AddEquiv.apply_symm_apply]
      rw [dite_eq_right_of_eq_false (eq_false b.2.ne_zero)]

private noncomputable def prodAddFactorizationEquiv (M N : Type*)
    [AddCommMonoid M] [AddCommMonoid N] :
    AddFactorization (M × N) ≃+ AddFactorization M × AddFactorization N :=
  (Finsupp.domCongr (prodAtomEquiv M N)).trans Finsupp.sumFinsuppAddEquivProdFinsupp

private lemma prodAddFactorizationEquiv_single_inl {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) (n : ℕ) :
    prodAddFactorizationEquiv M N (Finsupp.single ((prodAtomEquiv M N).symm (Sum.inl a)) n) =
      (Finsupp.single a n, 0) := by
  rw [prodAddFactorizationEquiv, AddEquiv.trans_apply, PaperLib.Finsupp.domCongr_single,
    Equiv.apply_symm_apply]; ext x <;> simp

private lemma prodAddFactorizationEquiv_single_inr {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (b : {b : ReducedAddMonoid N // AddIrreducible b}) (n : ℕ) :
    prodAddFactorizationEquiv M N (Finsupp.single ((prodAtomEquiv M N).symm (Sum.inr b)) n) =
      (0, Finsupp.single b n) := by
  rw [prodAddFactorizationEquiv, AddEquiv.trans_apply, PaperLib.Finsupp.domCongr_single,
    Equiv.apply_symm_apply]; ext x <;> simp

private lemma prodReducedAddEquiv_addFactorizationMap {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] (z : AddFactorization (M × N)) :
    prodReducedAddEquiv M N (addFactorizationMap (M × N) z) =
      (addFactorizationMap M (prodAddFactorizationEquiv M N z).1,
        addFactorizationMap N (prodAddFactorizationEquiv M N z).2) := by
  refine z.induction (by simp only [map_zero, Prod.zero_eq_mk]) fun c n _ _ _ ih ↦ ?_
  have hc : c = (prodAtomEquiv M N).symm (prodAtomEquiv M N c) :=
    ((prodAtomEquiv M N).symm_apply_apply c).symm
  rcases hpc : prodAtomEquiv M N c with a | b <;> rw [hpc] at hc
  · have hce : c.1 = (prodReducedAddEquiv M N).symm (a.1, 0) := by rw [hc]; rfl
    rw [map_add (addFactorizationMap (M × N)), addFactorizationMap_single,
      map_add (prodReducedAddEquiv M N), map_nsmul (prodReducedAddEquiv M N), hce,
      (prodReducedAddEquiv M N).apply_symm_apply, ih, map_add (prodAddFactorizationEquiv M N),
      hc, prodAddFactorizationEquiv_single_inl]; ext <;> simp [addFactorizationMap_single]
  · have hce : c.1 = (prodReducedAddEquiv M N).symm (0, b.1) := by rw [hc]; rfl
    rw [map_add (addFactorizationMap (M × N)), addFactorizationMap_single,
      map_add (prodReducedAddEquiv M N), map_nsmul (prodReducedAddEquiv M N), hce,
      (prodReducedAddEquiv M N).apply_symm_apply, ih, map_add (prodAddFactorizationEquiv M N),
      hc, prodAddFactorizationEquiv_single_inr]; ext <;> simp [addFactorizationMap_single]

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

private lemma addFactorizationDist_prod_eq_snd {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {z₁ z₂ : AddFactorization (M × N)}
    (hfst : (prodAddFactorizationEquiv M N z₁).1 = (prodAddFactorizationEquiv M N z₂).1) :
    addFactorizationDist z₁ z₂ =
      addFactorizationDist (prodAddFactorizationEquiv M N z₁).2
        (prodAddFactorizationEquiv M N z₂).2 := by
  simp only [addFactorizationDist_def, prod_addFactorizationLength,
    prodAddFactorizationEquiv_tsub, hfst, tsub_self, map_zero, zero_add]

private lemma catenaryDegreeOf_prod_zero {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (x : M) : catenaryDegreeOf (x, (0 : N)) = catenaryDegreeOf x := by
  let φ := prodAddFactorizationEquiv M N
  refine le_antisymm ?_ ?_
  · rw [catenaryDegreeOf_le_iff]; intro z₁ hz₁ z₂ hz₂
    obtain ⟨hx₁, hy₁⟩ := mem_addFactorizationsOf_prod.mp hz₁
    obtain ⟨hx₂, hy₂⟩ := mem_addFactorizationsOf_prod.mp hz₂
    rw [addFactorizationsOf_zero, Set.mem_singleton_iff] at hy₁ hy₂
    have hle := catenaryDegreeOf_le_iff.mp (le_refl (catenaryDegreeOf x))
    obtain ⟨k, γ, h0, hlast, hmem, hdist⟩ := hle _ hx₁ _ hx₂
    refine ⟨k, fun i ↦ φ.symm (γ i, 0),
      φ.injective (by rw [φ.apply_symm_apply]; exact Prod.ext h0 hy₁.symm),
      φ.injective (by rw [φ.apply_symm_apply]; exact Prod.ext hlast hy₂.symm),
      fun i ↦ mem_addFactorizationsOf_prod.mpr
        (by rw [φ.apply_symm_apply, addFactorizationsOf_zero]; exact ⟨hmem i, rfl⟩),
      fun i ↦ ?_⟩
    have hsnd : (φ (φ.symm (γ i.castSucc, 0))).2 = (φ (φ.symm (γ i.succ, 0))).2 := by
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
    rw [addFactorizationDist_prod_eq_fst hsnd, φ.apply_symm_apply, φ.apply_symm_apply]
    exact hdist i
  · rw [catenaryDegreeOf_le_iff]; intro u₁ hu₁ u₂ hu₂
    have hle := catenaryDegreeOf_le_iff.mp (le_refl (catenaryDegreeOf (x, (0 : N))))
    have hz : ∀ u ∈ addFactorizationsOf x, φ.symm (u, 0) ∈ addFactorizationsOf (x, (0 : N)) :=
      fun u hu ↦ mem_addFactorizationsOf_prod.mpr
        (by rw [φ.apply_symm_apply, addFactorizationsOf_zero]; exact ⟨hu, rfl⟩)
    obtain ⟨k, γ, h0, hlast, hmem, hdist⟩ := hle _ (hz u₁ hu₁) _ (hz u₂ hu₂)
    refine ⟨k, fun i ↦ (φ (γ i)).1, by simp [φ, h0], by simp [φ, hlast],
      fun i ↦ (mem_addFactorizationsOf_prod.mp (hmem i)).1, fun i ↦ ?_⟩
    have hsnd : ∀ j, (φ (γ j)).2 = 0 := fun j ↦ by
      have h := (mem_addFactorizationsOf_prod.mp (hmem j)).2
      rwa [addFactorizationsOf_zero, Set.mem_singleton_iff] at h
    rw [← addFactorizationDist_prod_eq_fst ((hsnd i.castSucc).trans (hsnd i.succ).symm)]
    exact hdist i

private lemma catenaryDegreeOf_zero_prod {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (y : N) : catenaryDegreeOf ((0 : M), y) = catenaryDegreeOf y := by
  let e : M × N ≃+ N × M := AddEquiv.prodComm
  rw [← e.catenaryDegreeOf_congr ((0 : M), y)]; exact catenaryDegreeOf_prod_zero y

private lemma catenaryDegreeOf_prod_le {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (x : M) (y : N) : catenaryDegreeOf (x, y) ≤ catenaryDegreeOf x ⊔ catenaryDegreeOf y := by
  rcases eq_top_or_lt_top (catenaryDegreeOf x) with hx | hx; · rw [hx, top_sup_eq]; exact le_top
  rcases eq_top_or_lt_top (catenaryDegreeOf y) with hy | hy; · rw [hy, sup_top_eq]; exact le_top
  lift catenaryDegreeOf x to ℕ using hx.ne with m₁ hm₁
  lift catenaryDegreeOf y to ℕ using hy.ne with m₂ hm₂
  have h1 : catenaryDegreeOf x ≤ (m₁ : ℕ∞) := hm₁.symm.le
  have h2 : catenaryDegreeOf y ≤ (m₂ : ℕ∞) := hm₂.symm.le
  rw [catenaryDegreeOf_le_natCast_iff] at h1 h2
  have hle : catenaryDegreeOf (x, y) ≤ ((m₁ ⊔ m₂ : ℕ) : ℕ∞) := by
    rw [catenaryDegreeOf_le_natCast_iff]; intro z₁ hz₁ z₂ hz₂
    let φ := prodAddFactorizationEquiv M N
    obtain ⟨hx₁, hy₁⟩ := mem_addFactorizationsOf_prod.mp hz₁
    obtain ⟨hx₂, hy₂⟩ := mem_addFactorizationsOf_prod.mp hz₂
    obtain ⟨k₁, γ₁, h₁0, h₁last, hγ₁⟩ := h1 _ hx₁ _ hx₂
    obtain ⟨k₂, γ₂, h₂0, h₂last, hγ₂⟩ := h2 _ hy₁ _ hy₂
    have hc1 : IsChainConnected (x, y) (m₁ ⊔ m₂) z₁ (φ.symm ((φ z₂).1, (φ z₁).2)) := by
      refine ⟨k₁, fun i ↦ φ.symm (γ₁ i, (φ z₁).2),
        φ.injective (by rw [φ.apply_symm_apply]; exact Prod.ext h₁0 rfl),
        φ.injective (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact Prod.ext h₁last rfl),
        fun i ↦ mem_addFactorizationsOf_prod.mpr
          (by rw [φ.apply_symm_apply]; exact ⟨hγ₁.mem i, hy₁⟩),
        fun i ↦ ?_⟩
      have hsnd : (φ (φ.symm (γ₁ i.castSucc, (φ z₁).2))).2 =
          (φ (φ.symm (γ₁ i.succ, (φ z₁).2))).2 := by rw [φ.apply_symm_apply, φ.apply_symm_apply]
      rw [addFactorizationDist_prod_eq_fst hsnd, φ.apply_symm_apply, φ.apply_symm_apply]
      exact (hγ₁.dist_le i).trans le_sup_left
    have hc2 : IsChainConnected (x, y) (m₁ ⊔ m₂) (φ.symm ((φ z₂).1, (φ z₁).2)) z₂ := by
      refine ⟨k₂, fun i ↦ φ.symm ((φ z₂).1, γ₂ i),
        φ.injective (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact Prod.ext rfl h₂0),
        φ.injective (by rw [φ.apply_symm_apply]; exact Prod.ext rfl h₂last),
        fun i ↦ mem_addFactorizationsOf_prod.mpr
          (by rw [φ.apply_symm_apply]; exact ⟨hx₂, hγ₂.mem i⟩),
        fun i ↦ ?_⟩
      have hfst : (φ (φ.symm ((φ z₂).1, γ₂ i.castSucc))).1 =
          (φ (φ.symm ((φ z₂).1, γ₂ i.succ))).1 := by rw [φ.apply_symm_apply, φ.apply_symm_apply]
      rw [addFactorizationDist_prod_eq_snd hfst, φ.apply_symm_apply, φ.apply_symm_apply]
      exact (hγ₂.dist_le i).trans le_sup_right
    exact hc1.trans hc2
  have hmax : ((m₁ ⊔ m₂ : ℕ) : ℕ∞) = (m₁ : ℕ∞) ⊔ (m₂ : ℕ∞) := by
    rcases le_total m₁ m₂ with h | h <;> simp [h]
  rw [hmax] at hle; exact hle

/-- The catenary degree of a binary product equals the supremum of the factor catenary degrees. -/
theorem catenaryDegree_prod (M N : Type*) [AddCommMonoid M] [AddCommMonoid N] :
    catenaryDegree (M × N) = catenaryDegree M ⊔ catenaryDegree N := by
  rw [catenaryDegree_eq_iSup, catenaryDegree_eq_iSup, catenaryDegree_eq_iSup]
  refine le_antisymm (iSup_le fun ⟨x, y⟩ ↦ (catenaryDegreeOf_prod_le x y).trans
      (sup_le ((le_iSup _ x).trans le_sup_left) ((le_iSup _ y).trans le_sup_right)))
    (sup_le (iSup_le fun x ↦ ?_) (iSup_le fun y ↦ ?_))
  · rw [← catenaryDegreeOf_prod_zero (N := N) x]
    exact le_iSup (fun p : M × N ↦ catenaryDegreeOf p) (x, 0)
  · rw [← catenaryDegreeOf_zero_prod (M := M) y]
    exact le_iSup (fun p : M × N ↦ catenaryDegreeOf p) (0, y)

/-- Splitting off a free commutative monoid factor `P →₀ ℕ` does not change the catenary degree. -/
theorem catenaryDegree_finsupp_prod (P T : Type*) [AddCommMonoid T] :
    catenaryDegree ((P →₀ ℕ) × T) = catenaryDegree T := by
  rw [catenaryDegree_prod]
  have hfree : catenaryDegree (P →₀ ℕ) = 0 :=
    catenaryDegree_eq_zero_iff_isUniqueFactorizationAddMonoid.mpr inferInstance
  rw [hfree]; exact bot_sup_eq _

end Products

section PrimeSplitting

/-- Two elements `x, y : M` are additively associated if `x + (u : M) = y` for some
`u : AddUnits M`. -/
def AddAssociated {M : Type*} [AddMonoid M] (x y : M) : Prop :=
  ∃ u : AddUnits M, x + (u : M) = y

/-- Definitional unfolding of `AddCommMonoid.AddAssociated`. -/
lemma addAssociated_def {M : Type*} [AddMonoid M] (x y : M) :
    AddAssociated x y ↔ ∃ u : AddUnits M, x + (u : M) = y := Iff.rfl

/-- Characterization of `AddCommMonoid.AddAssociated`. -/
lemma addAssociated_iff {M : Type*} [AddMonoid M] {x y : M} :
    AddAssociated x y ↔ ∃ u : AddUnits M, x + (u : M) = y := Iff.rfl

/-- Reflexivity of `AddAssociated`. -/
@[refl]
protected lemma AddAssociated.refl {M : Type*} [AddMonoid M] (x : M) : AddAssociated x x :=
  ⟨0, add_zero x⟩

/-- Reflexivity of `AddAssociated` (implicit binder). -/
@[simp]
protected lemma AddAssociated.rfl {M : Type*} [AddMonoid M] {x : M} : AddAssociated x x :=
  AddAssociated.refl x

/-- Symmetry of `AddAssociated`. -/
@[symm]
protected lemma AddAssociated.symm {M : Type*} [AddMonoid M] {x y : M}
    (h : AddAssociated x y) : AddAssociated y x := by
  obtain ⟨u, rfl⟩ := h; exact ⟨-u, by rw [add_assoc, AddUnits.add_neg, add_zero]⟩

/-- Commutativity of `AddAssociated`. -/
lemma AddAssociated.comm {M : Type*} [AddMonoid M] {x y : M} :
    AddAssociated x y ↔ AddAssociated y x := ⟨AddAssociated.symm, AddAssociated.symm⟩

/-- Transitivity of `AddAssociated`. -/
@[trans]
protected lemma AddAssociated.trans {M : Type*} [AddMonoid M] {x y z : M}
    (h₁ : AddAssociated x y) (h₂ : AddAssociated y z) : AddAssociated x z := by
  obtain ⟨u, rfl⟩ := h₁; obtain ⟨v, rfl⟩ := h₂
  exact ⟨u + v, by rw [AddUnits.val_add, add_assoc]⟩

/-- Two elements map to the same element in `ReducedAddMonoid M` iff they are additively
associated. -/
theorem toReduced_eq_iff_addAssociated {M : Type*} [AddCommMonoid M] {a b : M} :
    toReduced a = toReduced b ↔ AddAssociated a b := toReduced_eq_iff

/-- An element `p : M` is *additively prime* if it is not an additive unit and whenever `p`
additively divides `a + b`, it additively divides `a` or `b`. -/
structure AddPrime {M : Type*} [AddCommMonoid M] (p : M) : Prop where
  /-- An additive prime is not an additive unit. -/
  not_isAddUnit : ¬ IsAddUnit p
  /-- If `p` additively divides `a + b`, then `p` additively divides `a` or `b`. -/
  add_dvd_or_dvd : ∀ a b : M, (∃ c : M, a + b = p + c) →
    (∃ c : M, a = p + c) ∨ (∃ c : M, b = p + c)

/-- Explicit characterization of `AddCommMonoid.AddPrime`. -/
lemma addPrime_iff {M : Type*} [AddCommMonoid M] {p : M} :
    AddPrime p ↔
      ¬ IsAddUnit p ∧ ∀ a b : M, (∃ c : M, a + b = p + c) →
        (∃ c : M, a = p + c) ∨ (∃ c : M, b = p + c) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every additive prime is nonzero. -/
lemma AddPrime.ne_zero {M : Type*} [AddCommMonoid M] {p : M} (hp : AddPrime p) : p ≠ 0 := by
  rintro rfl; exact hp.not_isAddUnit isAddUnit_zero

/-- In a cancellative additive commutative monoid, every additive prime is additively irreducible.
-/
theorem AddPrime.addIrreducible {M : Type*} [AddCancelCommMonoid M] {p : M} (hp : AddPrime p) :
    AddIrreducible p := by
  refine ⟨hp.not_isAddUnit, fun a b hab ↦ ?_⟩
  rcases hp.add_dvd_or_dvd a b ⟨0, (add_zero p).symm ▸ hab.symm⟩ with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hcb : c + b = 0 := (add_left_cancel (a := p)
      (by rw [add_zero, ← add_assoc, ← hc, hab])).symm
    exact Or.inr ⟨⟨b, c, add_comm b c ▸ hcb, hcb⟩, rfl⟩
  · have hac : a + c = 0 := (add_left_cancel (a := p)
      (by rw [add_zero, add_left_comm, ← hc, hab])).symm
    exact Or.inl ⟨⟨a, c, hac, add_comm a c ▸ hac⟩, rfl⟩

/-- Reduction preserves additive primality. -/
theorem AddPrime.toReduced {M : Type*} [AddCommMonoid M] {p : M} (hp : AddPrime p) :
    AddPrime (toReduced p) := by
  refine ⟨by rw [isAddUnit_iff_eq_zero, toReduced_eq_zero_iff]; exact hp.not_isAddUnit, ?_⟩
  rintro u v ⟨r, hr⟩
  obtain ⟨a, rfl⟩ := toReduced_surjective u
  obtain ⟨b, rfl⟩ := toReduced_surjective v
  obtain ⟨c, rfl⟩ := toReduced_surjective r
  rw [← map_add, ← map_add, toReduced_eq_iff] at hr
  obtain ⟨w, hw⟩ := hr
  have hab : a + b = p + (c + ((-w : AddUnits M) : M)) := by
    have h1 := congrArg (· + ((-w : AddUnits M) : M)) hw
    rw [add_assoc (a + b) (w : M), AddUnits.add_neg, add_zero] at h1; rw [h1, add_assoc]
  rcases hp.add_dvd_or_dvd a b ⟨_, hab⟩ with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact Or.inl ⟨AddCommMonoid.toReduced d, by rw [← map_add, hd]⟩
  · exact Or.inr ⟨AddCommMonoid.toReduced d, by rw [← map_add, hd]⟩

private lemma addPrime_not_add_dvd_zero {M : Type*} [AddCommMonoid M] {p : M}
    (hp : AddPrime p) (c : M) : (0 : M) ≠ p + c := fun h0 ↦
  hp.not_isAddUnit ⟨⟨p, c, h0.symm, (add_comm c p).trans h0.symm⟩, rfl⟩

private lemma addPrime_dvd_of_nsmul_eq {M : Type*} [AddCommMonoid M] {q x : M}
    (hq : AddPrime q) {n : ℕ} {c : M} (hc : n • x = q + c) : ∃ d : M, x = q + d := by
  induction n generalizing c with
  | zero => rw [zero_nsmul] at hc; exact absurd hc (addPrime_not_add_dvd_zero hq c)
  | succ m ih =>
    rw [succ_nsmul'] at hc
    exact (hq.add_dvd_or_dvd x (m • x) ⟨c, hc⟩).elim id fun ⟨d, hd⟩ ↦ ih hd

/-- The submonoid of elements of `M` not additively divisible by any prime in `P`. -/
def primeComplSubmonoid {M : Type*} [AddCommMonoid M] (P : Set M)
    (hP : ∀ p ∈ P, AddPrime p) : AddSubmonoid M where
  carrier := { x : M | ∀ p ∈ P, ¬ ∃ y : M, x = p + y }
  zero_mem' p hp := fun ⟨y, hy⟩ ↦
    (hP p hp).not_isAddUnit ⟨⟨p, y, hy.symm, (add_comm y p).trans hy.symm⟩, rfl⟩
  add_mem' {x y} hx hy p hp := fun ⟨z, hz⟩ ↦
    (hP p hp).add_dvd_or_dvd x y ⟨z, hz⟩ |>.elim (hx p hp) (hy p hp)

/-- Definitional unfolding of `AddCommMonoid.primeComplSubmonoid`. -/
lemma primeComplSubmonoid_def {M : Type*} [AddCommMonoid M] (P : Set M)
    (hP : ∀ p ∈ P, AddPrime p) :
    (primeComplSubmonoid P hP : Set M) = { x : M | ∀ p ∈ P, ¬ ∃ y : M, x = p + y } := rfl

/-- Membership characterization for `AddCommMonoid.primeComplSubmonoid`. -/
@[simp, grind =]
lemma mem_primeComplSubmonoid_iff {M : Type*} [AddCommMonoid M] (P : Set M)
    (hP : ∀ p ∈ P, AddPrime p) {x : M} :
    x ∈ primeComplSubmonoid P hP ↔ ∀ p ∈ P, ¬ ∃ y : M, x = p + y := Iff.rfl

/-- Canonical evaluation homomorphism `(P →₀ ℕ) →+ M` summing formal combinations of `P`. -/
noncomputable def primeSumHom {M : Type*} [AddCommMonoid M] (P : Set M) : (P →₀ ℕ) →+ M :=
  Finsupp.liftAddHom fun p : P ↦
    { toFun := fun n ↦ n • (p : M), map_zero' := zero_nsmul _, map_add' := add_nsmul _ }

/-- Evaluating `primeSumHom P` on a singleton yields `n • (p : M)`. -/
@[simp, grind =]
lemma primeSumHom_single {M : Type*} [AddCommMonoid M] (P : Set M) (p : P) (n : ℕ) :
    primeSumHom P (Finsupp.single p n) = n • (p : M) :=
  Finsupp.liftAddHom_apply_single _ p n

private lemma not_prime_dvd_primeSumHom_of_notMem {M : Type*} [AddCancelCommMonoid M]
    (P : Set M) (hP : ∀ p ∈ P, AddPrime p)
    (hP_nonassoc : P.Pairwise fun p q ↦ ¬ AddAssociated p q)
    {q : P} {g : P →₀ ℕ} (hq : q ∉ g.support) (c : M) :
    primeSumHom P g ≠ q.1 + c := by
  classical
  induction g using Finsupp.induction generalizing c with
  | zero => rw [map_zero]; exact addPrime_not_add_dvd_zero (hP q.1 q.2) c
  | single_add p n h _ _ ih =>
    intro heq
    have hq_not_h : q ∉ h.support := fun hqh ↦ hq <| by
      rw [Finsupp.mem_support_iff] at hqh ⊢; rw [Finsupp.add_apply]; omega
    have hpq : p ≠ q := fun hp ↦ hq <| by
      subst hp; rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    rw [map_add, primeSumHom_single] at heq
    rcases (hP q.1 q.2).add_dvd_or_dvd (n • p.1) (primeSumHom P h) ⟨c, heq⟩ with
      ⟨d, hd⟩ | ⟨d, hd⟩
    · obtain ⟨d', hd'⟩ := addPrime_dvd_of_nsmul_eq (hP q.1 q.2) hd
      rcases (hP p.1 p.2).addIrreducible.isAddUnit_or_isAddUnit hd' with hqu | hdu
      · exact (hP q.1 q.2).not_isAddUnit hqu
      · exact hP_nonassoc q.2 p.2 (Subtype.coe_ne_coe.mpr hpq.symm)
          ⟨hdu.addUnit, by rw [IsAddUnit.addUnit_spec, hd']⟩
    · exact ih hq_not_h d hd

private lemma exists_prime_split_factor {M : Type*} [AddCommMonoid M] (P : Set M)
    (z : AddFactorization M) :
    ∃ (f : P →₀ ℕ) (zT : AddFactorization M),
      (∀ b ∈ zT.support, ¬ ∃ p ∈ P, b.1 = toReduced p) ∧
        toReduced (primeSumHom P f) + addFactorizationMap M zT = addFactorizationMap M z := by
  classical
  refine z.induction ⟨0, 0, fun b hb ↦ by simp at hb, by simp⟩ fun a n g _ _ ih ↦ ?_
  obtain ⟨f, zT, hzT, hsum⟩ := ih
  by_cases ha : ∃ p ∈ P, a.1 = toReduced p
  · obtain ⟨p, hpP, hap⟩ := ha
    refine ⟨Finsupp.single ⟨p, hpP⟩ n + f, zT, hzT, ?_⟩
    rw [map_add (primeSumHom P), primeSumHom_single, map_add toReduced, map_nsmul toReduced,
      ← hap, add_assoc, hsum, map_add (addFactorizationMap M), addFactorizationMap_single]
  · refine ⟨f, Finsupp.single a n + zT, fun b hb ↦ ?_, ?_⟩
    · exact (Finset.mem_union.mp (Finsupp.support_add hb)).elim
        (fun hb1 ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hb1)) ▸ ha) (hzT b)
    · rw [map_add (addFactorizationMap M), addFactorizationMap_single,
        map_add (addFactorizationMap M), addFactorizationMap_single, ← hsum]; ac_rfl

private lemma not_prime_dvd_addFactorizationMap {M : Type*} [AddCommMonoid M]
    (P : Set M) (hP : ∀ p ∈ P, AddPrime p) {w : AddFactorization M}
    (hw : ∀ b ∈ w.support, ¬ ∃ q ∈ P, b.1 = toReduced q) {p : M} (hp : p ∈ P)
    (r : ReducedAddMonoid M) : addFactorizationMap M w ≠ toReduced p + r := by
  classical
  have hpred : AddPrime (toReduced p) := (hP p hp).toReduced
  induction w using Finsupp.induction generalizing r with
  | zero => rw [map_zero]; exact addPrime_not_add_dvd_zero hpred r
  | single_add b n g _ _ ih =>
    intro heq
    have hbg : ∀ c ∈ g.support, ¬ ∃ q ∈ P, c.1 = toReduced q := fun c hc ↦ hw c <| by
      rw [Finsupp.mem_support_iff] at hc ⊢; rw [Finsupp.add_apply]; omega
    have hbp : ¬ ∃ q ∈ P, b.1 = toReduced q := hw b <| by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    rw [map_add, addFactorizationMap_single] at heq
    rcases hpred.add_dvd_or_dvd (n • b.1) (addFactorizationMap M g) ⟨r, heq⟩ with
      ⟨r', hr'⟩ | ⟨r', hr'⟩
    · obtain ⟨s, hs⟩ := addPrime_dvd_of_nsmul_eq hpred hr'
      rcases (addIrreducible_iff_of_subsingleton_addUnits.mp b.2).2 (toReduced p) s hs with
        hp0 | hs0
      · exact hpred.ne_zero hp0
      · rw [hs0, add_zero] at hs; exact hbp ⟨p, hp, hs⟩
    · exact ih hbg r' hr'

/-- The prime-splitting evaluation homomorphism `(P →₀ ℕ) × primeComplSubmonoid P hP →+ M` is
bijective. -/
theorem primeSplitting_bijective {M : Type*} [AddCancelCommMonoid M]
    [IsAtomicAddMonoid M] (P : Set M) (hP : ∀ p ∈ P, AddPrime p)
    (hP_nonassoc : P.Pairwise fun p q ↦ ¬ AddAssociated p q) :
    Function.Bijective ((primeSumHom P).coprod (primeComplSubmonoid P hP).subtype) := by
  classical
  let φ := (primeSumHom P).coprod (primeComplSubmonoid P hP).subtype
  have hle : ∀ (f₁ f₂ : P →₀ ℕ) (t₁ t₂ : primeComplSubmonoid P hP),
      φ (f₁, t₁) = φ (f₂, t₂) → f₁ ≤ f₂ := by
    intro f₁ f₂ t₁ t₂ heq q; by_contra! hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hd' : f₁ q = f₂ q + 1 + d := by omega
    have hsum1 : primeSumHom P f₁ = f₁ q • q.1 + primeSumHom P (f₁.erase q) := by
      conv_lhs => rw [← Finsupp.single_add_erase q f₁, map_add, primeSumHom_single]
    have hsum2 : primeSumHom P f₂ = f₂ q • q.1 + primeSumHom P (f₂.erase q) := by
      conv_lhs => rw [← Finsupp.single_add_erase q f₂, map_add, primeSumHom_single]
    change primeSumHom P f₁ + t₁.1 = primeSumHom P f₂ + t₂.1 at heq
    rw [hsum1, hsum2, hd', add_nsmul, add_nsmul, one_nsmul] at heq
    have hc := add_left_cancel (a := f₂ q • q.1) (by
      calc f₂ q • q.1 + (q.1 + (d • q.1 + primeSumHom P (f₁.erase q) + t₁.1))
          = (f₂ q • q.1 + q.1 + d • q.1 + primeSumHom P (f₁.erase q)) + t₁.1 := by ac_rfl
        _ = f₂ q • q.1 + primeSumHom P (f₂.erase q) + t₂.1 := heq
        _ = f₂ q • q.1 + (primeSumHom P (f₂.erase q) + t₂.1) := add_assoc _ _ _)
    rcases (hP q.1 q.2).add_dvd_or_dvd (primeSumHom P (f₂.erase q)) t₂.1 ⟨_, hc.symm⟩ with
      ⟨c, hc'⟩ | ⟨c, hc'⟩
    · exact not_prime_dvd_primeSumHom_of_notMem P hP hP_nonassoc
        (Finsupp.notMem_support_iff.mpr (Finsupp.erase_same (a := q) (f := f₂))) c hc'
    · exact t₂.2 q.1 q.2 ⟨c, hc'⟩
  refine ⟨fun ⟨f₁, t₁⟩ ⟨f₂, t₂⟩ heq ↦ ?_, fun x ↦ ?_⟩
  · have hf : f₁ = f₂ := le_antisymm (hle f₁ f₂ t₁ t₂ heq) (hle f₂ f₁ t₂ t₁ heq.symm)
    subst hf; exact Prod.ext rfl (Subtype.ext (add_left_cancel (a := primeSumHom P f₁) heq))
  · obtain ⟨z, hz⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty x
    obtain ⟨f, zT, hzT, hsum⟩ := exists_prime_split_factor P z
    obtain ⟨t₀, ht₀⟩ := toReduced_surjective (addFactorizationMap M zT)
    have hx_red : toReduced (primeSumHom P f + t₀) = toReduced x := by
      rw [map_add, ht₀, hsum, mem_addFactorizationsOf_iff.mp hz]
    obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hx_red
    refine ⟨(f, ⟨t₀ + (u : M), fun p hp ⟨y, hy⟩ ↦ ?_⟩), ?_⟩
    · have ht : toReduced (t₀ + (u : M)) = addFactorizationMap M zT := by
        rw [map_add, toReduced_eq_zero_iff.mpr u.isAddUnit, add_zero, ht₀]
      exact not_prime_dvd_addFactorizationMap P hP hzT hp (toReduced y) (by rw [← ht, hy, map_add])
    · change primeSumHom P f + (t₀ + (u : M)) = x; rw [← add_assoc, hu]

/-- Canonical prime-splitting isomorphism `M ≃+ (P →₀ ℕ) × primeComplSubmonoid P hP` for an
atomic cancellative monoid `M` and a set `P` of pairwise non-associated additive primes. -/
noncomputable def primeSplittingAddEquiv {M : Type*} [AddCancelCommMonoid M]
    [IsAtomicAddMonoid M] (P : Set M) (hP : ∀ p ∈ P, AddPrime p)
    (hP_nonassoc : P.Pairwise fun p q ↦ ¬ AddAssociated p q) :
    M ≃+ (P →₀ ℕ) × primeComplSubmonoid P hP :=
  (AddEquiv.ofBijective ((primeSumHom P).coprod (primeComplSubmonoid P hP).subtype)
    (primeSplitting_bijective P hP hP_nonassoc)).symm

/-- Evaluation of `(primeSplittingAddEquiv P hP hP_nonassoc).symm`. -/
@[simp, grind =]
theorem primeSplittingAddEquiv_symm_apply {M : Type*} [AddCancelCommMonoid M]
    [IsAtomicAddMonoid M] (P : Set M) (hP : ∀ p ∈ P, AddPrime p)
    (hP_nonassoc : P.Pairwise fun p q ↦ ¬ AddAssociated p q)
    (p : (P →₀ ℕ) × primeComplSubmonoid P hP) :
    (primeSplittingAddEquiv P hP hP_nonassoc).symm p = primeSumHom P p.1 + (p.2 : M) := rfl

/-- Splitting off any set `P` of pairwise non-associated additive primes in an atomic cancellative
monoid `M` preserves the catenary degree. -/
theorem catenaryDegree_eq_catenaryDegree_submonoid_of_primes {M : Type*} [AddCancelCommMonoid M]
    [IsAtomicAddMonoid M] (P : Set M) (hP : ∀ p ∈ P, AddPrime p)
    (hP_nonassoc : P.Pairwise fun p q ↦ ¬ AddAssociated p q) :
    catenaryDegree M = catenaryDegree (primeComplSubmonoid P hP) :=
  ((primeSplittingAddEquiv P hP hP_nonassoc).catenaryDegree_congr).trans
    (catenaryDegree_finsupp_prod P _)

end PrimeSplitting

end AddCommMonoid

/-! ### Concrete Witnesses -/

namespace AddCommMonoid

section Witnesses

/-- The catenary degree of `(ℕ, +, 0)` is `0`. -/
theorem catenaryDegree_nat : catenaryDegree ℕ = 0 :=
  catenaryDegree_eq_zero_iff_isUniqueFactorizationAddMonoid.mpr inferInstance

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
    rcases (by rcases ha with h | h <;> omega : un = 0 ∨ vn = 0) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma cuspSubmonoid_toReduced_inj :
    Injective (toReduced (M := AffineAddMonoid.cuspSubmonoid)) := fun a b hab ↦ by
  obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hab
  rw [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu; exact hu

/-- The numerical cusp submonoid `C_{2,3} = ⟨2, 3⟩_ℕ` has catenary degree `3`. -/
theorem catenaryDegree_cuspSubmonoid : catenaryDegree AffineAddMonoid.cuspSubmonoid = 3 := by
  let C := AffineAddMonoid.cuspSubmonoid
  let a₂ : C := ⟨2, by simp [C]⟩; let a₃ : C := ⟨3, by simp [C]⟩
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
  have hdecomp : ∀ z : AddFactorization C,
      z = Finsupp.single r₂ (z r₂) + Finsupp.single r₃ (z r₃) := fun z ↦ by
    ext b; rw [Finsupp.add_apply]; obtain ⟨x, hx⟩ := toReduced_surjective b.1
    rcases (addIrreducible_cuspSubmonoid_iff x).mp
        (addIrreducible_toReduced_iff.mp (hx ▸ b.2)) with hx2 | hx3
    · have hb : b = r₂ := Subtype.ext (hx.symm.trans (congrArg toReduced (Subtype.ext hx2)))
      subst hb; simp [hr23]
    · have hb : b = r₃ := Subtype.ext (hx.symm.trans (congrArg toReduced (Subtype.ext hx3)))
      subst hb; simp [hr23.symm]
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
  have hdist : ∀ z₁ z₂ : AddFactorization C, addFactorizationDist z₁ z₂ =
      ((z₁ r₂ - z₂ r₂) + (z₁ r₃ - z₂ r₃)) ⊔ ((z₂ r₂ - z₁ r₂) + (z₂ r₃ - z₁ r₃)) :=
    fun z₁ z₂ ↦ by simp only [addFactorizationDist_def, hlen, Finsupp.tsub_apply]
  have hle3 : catenaryDegree C ≤ 3 := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, catenaryDegree_le_natCast_iff]
    have hdir : ∀ (x : C) (z₁ z₂ : AddFactorization C), z₁ ∈ addFactorizationsOf x →
        z₂ ∈ addFactorizationsOf x → z₂ r₂ ≤ z₁ r₂ → IsChainConnected x 3 z₁ z₂ := by
      intro x z₁ z₂ hz₁ hz₂ hle; rw [hmem_iff] at hz₁ hz₂
      let m := (z₁ r₂ - z₂ r₂) / 3
      have hm1 : z₁ r₂ = z₂ r₂ + 3 * m := by omega
      have hm2 : z₂ r₃ = z₁ r₃ + 2 * m := by omega
      let γ : Fin (m + 1) → AddFactorization C := fun i ↦
        Finsupp.single r₂ (z₂ r₂ + 3 * (m - i.1)) + Finsupp.single r₃ (z₁ r₃ + 2 * i.1)
      have hγ_eval : ∀ i : Fin (m + 1),
          γ i r₂ = z₂ r₂ + 3 * (m - i.1) ∧ γ i r₃ = z₁ r₃ + 2 * i.1 := fun i ↦ by
        dsimp only [γ]; simp [hr23, hr23.symm]
      refine ⟨m, γ, by rw [hdecomp z₁]; dsimp only [γ]; simp [hm1],
        by rw [hdecomp z₂]; dsimp only [γ]; simp [hm2],
        fun i ↦ by rw [hmem_iff, (hγ_eval i).1, (hγ_eval i).2]; omega, fun i ↦ ?_⟩
      rw [hdist, (hγ_eval i.castSucc).1, (hγ_eval i.castSucc).2,
        (hγ_eval i.succ).1, (hγ_eval i.succ).2]
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    intro x z₁ hz₁ z₂ hz₂
    rcases le_total (z₂ r₂) (z₁ r₂) with hle | hle
    · exact hdir x z₁ z₂ hz₁ hz₂ hle
    · exact (hdir x z₂ z₁ hz₂ hz₁ hle).symm
  have hge3 : 3 ≤ catenaryDegree C := by
    let x₆ : C := ⟨6, by simp [C]⟩
    let z₁ : AddFactorization C := Finsupp.single r₂ 3
    let z₂ : AddFactorization C := Finsupp.single r₃ 2
    have hz₁ : z₁ ∈ addFactorizationsOf x₆ := by rw [hmem_iff]; simp [z₁, x₆, hr23]
    have hz₂ : z₂ ∈ addFactorizationsOf x₆ := by rw [hmem_iff]; simp [z₂, x₆, hr23.symm]
    have hd12 : addFactorizationDist z₁ z₂ = 3 := by rw [hdist]; simp [z₁, z₂, hr23, hr23.symm]
    have hnot2 : ¬ IsChainConnected x₆ 2 z₁ z₂ := by
      rintro ⟨k, γ, h0, hlast, hγ⟩
      have hconst : ∀ j : Fin (k + 1), γ j = z₁ := fun ⟨j, hj⟩ ↦ by
        induction j with
        | zero => exact h0
        | succ j ih =>
          have hmemj := (hmem_iff x₆ _).mp (hγ.mem ⟨j + 1, hj⟩)
          have hpair : γ ⟨j + 1, hj⟩ = z₁ ∨ γ ⟨j + 1, hj⟩ = z₂ := by
            have hz : γ ⟨j + 1, hj⟩ r₂ = 3 ∧ γ ⟨j + 1, hj⟩ r₃ = 0 ∨
                γ ⟨j + 1, hj⟩ r₂ = 0 ∧ γ ⟨j + 1, hj⟩ r₃ = 2 := by
              change 2 * γ ⟨j + 1, hj⟩ r₂ + 3 * γ ⟨j + 1, hj⟩ r₃ = 6 at hmemj; omega
            rcases hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · left; rw [hdecomp (γ ⟨j + 1, hj⟩), h2, h3, Finsupp.single_zero, add_zero]
            · right; rw [hdecomp (γ ⟨j + 1, hj⟩), h2, h3, Finsupp.single_zero, zero_add]
          rcases hpair with h1 | h2
          · exact h1
          · have hstep := hγ.dist_le ⟨j, by omega⟩
            have hprev : γ (⟨j, by omega⟩ : Fin k).castSucc = z₁ := ih (by omega)
            have hnext : γ (⟨j, by omega⟩ : Fin k).succ = z₂ := h2
            rw [hprev, hnext, hd12] at hstep; omega
      have h12 : z₂ = z₁ := hlast.symm.trans (hconst (Fin.last k))
      rw [h12, addFactorizationDist_self] at hd12; omega
    exact (Order.succ_le_of_lt (natCast_lt_catenaryDegreeOf_iff.mpr
      ⟨z₁, hz₁, z₂, hz₂, hnot2⟩)).trans (catenaryDegreeOf_le_catenaryDegree x₆)
  exact le_antisymm hle3 hge3

end Witnesses

end AddCommMonoid
