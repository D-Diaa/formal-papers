module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Index Subrings of $\mathbb{Z}^n$, Subring Counts, and Coprime Multiplicativity

This module formalizes the finite-index unital subring counting function $f_n(k)$ on
$\mathbb{Z}^n = (\mathrm{Fin}\ n \to \mathbb{Z})$, finiteness of index-$k$ subrings for $k > 0$,
exact evaluations in dimensions $n \in \{0, 1, 2\}$, and Chinese Remainder Theorem
multiplicativity $f_n(k_1 k_2) = f_n(k_1) f_n(k_2)$ for coprime $k_1, k_2 \in \mathbb{N}$.

## Main declarations

- `NumberTheory.modRingHom`, `NumberTheory.modClosure`, `NumberTheory.pairSubring`:
  coordinatewise reduction modulo $k$, modular thickening $S + k\mathbb{Z}^n$, and pair-congruence
  subrings $\{x \in \mathbb{Z}^n \mid x_i \equiv x_j \pmod{k}\}$.
- `NumberTheory.subringCount`, `NumberTheory.subringCount_def`,
  `NumberTheory.subringCount_eq_natCard`, `NumberTheory.finite_subring_index_eq`,
  `NumberTheory.finite_subring_finiteIndex_eq`, `NumberTheory.subringCount_zero`,
  `NumberTheory.subringCount_one`, `NumberTheory.subringCount_zero_dim`,
  `NumberTheory.subringCount_one_dim`, `NumberTheory.subring_two_eq_pairSubring`,
  `NumberTheory.subringCount_two`, `NumberTheory.natCard_subring_two_index_zero`:
  finite-index subring counts $f_n(k)$, finiteness, and evaluations for $k \in \{0, 1\}$ and
  $n \in \{0, 1, 2\}$.
- `NumberTheory.subringIndexEquivProd`, `NumberTheory.subringCount_mul_of_coprime`:
  explicit Chinese Remainder Theorem bijection and coprime multiplicativity of $f_n$.
-/

@[expose] public section

namespace NumberTheory

section SubringHelpers

/-- Coordinatewise reduction homomorphism $(\mathrm{Fin}\ n \to \mathbb{Z}) \to+*
(\mathrm{Fin}\ n \to \mathrm{ZMod}\ k)$ modulo $k$. -/
def modRingHom (n k : ℕ) : (Fin n → ℤ) →+* (Fin n → ZMod k) :=
  RingHom.compLeft (Int.castRingHom (ZMod k)) (Fin n)

/-- Definitional unfolding of `NumberTheory.modRingHom`. -/
lemma modRingHom_def (n k : ℕ) :
    modRingHom n k = RingHom.compLeft (Int.castRingHom (ZMod k)) (Fin n) := rfl

/-- Coordinate evaluation of `NumberTheory.modRingHom`. -/
@[simp, grind =]
lemma modRingHom_apply (n k : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    modRingHom n k x i = (x i : ZMod k) := rfl

/-- Coordinatewise reduction modulo $k$ is surjective. -/
lemma modRingHom_surjective (n k : ℕ) : Function.Surjective (modRingHom n k) := by
  intro y
  refine ⟨fun i ↦ ZMod.cast (y i), ?_⟩
  ext i
  exact ZMod.intCast_zmod_cast (y i)

/-- Characterization of membership in the additive kernel of `NumberTheory.modRingHom`. -/
lemma mem_ker_modRingHom_iff {n k : ℕ} {x : Fin n → ℤ} :
    x ∈ (modRingHom n k).toAddMonoidHom.ker ↔ ∀ i, (k : ℤ) ∣ x i := by
  simp [AddMonoidHom.mem_ker, funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- For $k > 0$, the additive kernel of `NumberTheory.modRingHom n k` has index $k^n$. -/
lemma index_ker_modRingHom (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (modRingHom n k).toAddMonoidHom.ker.index = k ^ n := by
  have : NeZero k := ⟨hk.ne'⟩
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective _ (modRingHom_surjective n k),
    AddSubgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_pi_const, ZMod.card]

/-- Any finite-index subring $S \le \mathbb{Z}^n$ of index $k$ contains $k \cdot x$ for all
$x \in \mathbb{Z}^n$. -/
lemma nsmul_mem_of_index_eq {n k : ℕ} {S : Subring (Fin n → ℤ)}
    (hS : S.toAddSubgroup.index = k) (x : Fin n → ℤ) : k • x ∈ S := by
  rw [← hS]
  exact AddSubgroup.nsmul_index_mem S.toAddSubgroup x

/-- If $S \le \mathbb{Z}^n$ has additive index $k$, then the additive kernel of reduction modulo
$k$ is contained in $S$. -/
lemma ker_modRingHom_le_of_index_eq {n k : ℕ} {S : Subring (Fin n → ℤ)}
    (hS : S.toAddSubgroup.index = k) :
    (modRingHom n k).toAddMonoidHom.ker ≤ S.toAddSubgroup := by
  intro x hx
  rw [mem_ker_modRingHom_iff] at hx
  have hmul : x = k • (fun i ↦ x i / k) := by
    ext i
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact (Int.mul_ediv_cancel' (hx i)).symm
  rw [hmul]
  exact nsmul_mem_of_index_eq hS _

/-- Modular thickening $S + k \mathbb{Z}^n$ of a subring $S \le \mathbb{Z}^n$ modulo $k$, realized
as the preimage of the image of $S$ under `NumberTheory.modRingHom n k`. -/
def modClosure (n k : ℕ) (S : Subring (Fin n → ℤ)) : Subring (Fin n → ℤ) :=
  (S.map (modRingHom n k)).comap (modRingHom n k)

/-- Definitional unfolding of `NumberTheory.modClosure`. -/
lemma modClosure_def (n k : ℕ) (S : Subring (Fin n → ℤ)) :
    modClosure n k S = (S.map (modRingHom n k)).comap (modRingHom n k) := rfl

/-- Membership characterization for `NumberTheory.modClosure`: $x \in \mathrm{modClosure}\ n\ k\ S$
iff $x$ is congruent modulo $k$ coordinatewise to some $s \in S$. -/
@[simp, grind =]
lemma mem_modClosure {n k : ℕ} {S : Subring (Fin n → ℤ)} {x : Fin n → ℤ} :
    x ∈ modClosure n k S ↔ ∃ s ∈ S, ∀ i, (s i : ZMod k) = (x i : ZMod k) := by
  simp [modClosure, funext_iff]

/-- Every subring $S \le \mathbb{Z}^n$ is contained in `NumberTheory.modClosure n k S`. -/
lemma le_modClosure (n k : ℕ) (S : Subring (Fin n → ℤ)) : S ≤ modClosure n k S :=
  fun x hx ↦ mem_modClosure.mpr ⟨x, hx, fun _ ↦ rfl⟩

/-- As an additive subgroup, `NumberTheory.modClosure n k S` equals
$S + \ker(\mathrm{modRingHom}\ n\ k)$. -/
lemma modClosure_toAddSubgroup (n k : ℕ) (S : Subring (Fin n → ℤ)) :
    (modClosure n k S).toAddSubgroup =
      S.toAddSubgroup ⊔ (modRingHom n k).toAddMonoidHom.ker := by
  ext x
  rw [Subring.mem_toAddSubgroup, mem_modClosure, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨s, hs, hmod⟩
    refine ⟨s, hs, x - s, ?_, add_sub_cancel s x⟩
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    ext i
    exact (hmod i).symm
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨s, hs, fun i ↦ ?_⟩
    rw [AddMonoidHom.mem_ker] at ht
    have hti : (t i : ZMod k) = 0 := by simpa using congr_fun ht i
    simp [hti]

/-- If $S \le \mathbb{Z}^n$ has additive index $k$, then `NumberTheory.modClosure n k S = S`. -/
lemma modClosure_eq_self_of_index_eq {n k : ℕ} {S : Subring (Fin n → ℤ)}
    (hS : S.toAddSubgroup.index = k) : modClosure n k S = S := by
  apply Subring.comap_map_eq_self
  intro x hx
  have hx' : x ∈ (modRingHom n k).toAddMonoidHom.ker := by
    simpa [AddMonoidHom.mem_ker] using hx
  exact ker_modRingHom_le_of_index_eq hS hx'

/-- Pair-congruence subring $\{x \in \mathbb{Z}^n \mid x_i \equiv x_j \pmod{k}\}$ of
$\mathbb{Z}^n$. -/
def pairSubring (n k : ℕ) (i j : Fin n) : Subring (Fin n → ℤ) :=
  RingHom.eqLocus
    ((Int.castRingHom (ZMod k)).comp (Pi.evalRingHom (fun _ ↦ ℤ) i))
    ((Int.castRingHom (ZMod k)).comp (Pi.evalRingHom (fun _ ↦ ℤ) j))

/-- Definitional unfolding of `NumberTheory.pairSubring`. -/
lemma pairSubring_def (n k : ℕ) (i j : Fin n) :
    pairSubring n k i j =
      RingHom.eqLocus
        ((Int.castRingHom (ZMod k)).comp (Pi.evalRingHom (fun _ ↦ ℤ) i))
        ((Int.castRingHom (ZMod k)).comp (Pi.evalRingHom (fun _ ↦ ℤ) j)) :=
  rfl

/-- Membership characterization for `NumberTheory.pairSubring`. -/
@[simp, grind =]
lemma mem_pairSubring {n k : ℕ} {i j : Fin n} {x : Fin n → ℤ} :
    x ∈ pairSubring n k i j ↔ (x i : ZMod k) = (x j : ZMod k) :=
  Iff.rfl

/-- Symmetry of `NumberTheory.pairSubring` in its two coordinate indices. -/
lemma pairSubring_symm (n k : ℕ) (i j : Fin n) :
    pairSubring n k i j = pairSubring n k j i := by
  ext x
  simp [eq_comm]

/-- For $k > 0$ and distinct indices $i \ne j$, `NumberTheory.pairSubring n k i j` has additive
index $k$ in $\mathbb{Z}^n$. -/
lemma pairSubring_index {n k : ℕ} (hk : 0 < k) {i j : Fin n} (hij : i ≠ j) :
    (pairSubring n k i j).toAddSubgroup.index = k := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  let φ : (Fin n → ℤ) →+ ZMod k :=
    ((Int.castAddHom (ZMod k)).comp (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i)) -
      ((Int.castAddHom (ZMod k)).comp (Pi.evalAddMonoidHom (fun _ ↦ ℤ) j))
  have hker : φ.ker = (pairSubring n k i j).toAddSubgroup := by
    ext x
    simp [φ, AddMonoidHom.mem_ker, sub_eq_zero]
  have hsurj : Function.Surjective φ := by
    intro a
    refine ⟨fun t ↦ if t = i then ZMod.cast a else 0, ?_⟩
    simp [φ, hij.symm]
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective _ hsurj,
    AddSubgroup.card_top, Nat.card_zmod]

end SubringHelpers

section SubringCount

/-- Number of finite-index unital subrings $S \le \mathbb{Z}^n$ of additive index $k$, denoted
$f_n(k)$. Requiring `AddSubgroup.FiniteIndex` prevents `AddSubgroup.index = 0` (Mathlib's
sentinel for infinite index) from capturing infinite-index subrings such as the diagonal
$\mathbb{Z} \cdot (1, 1) \le \mathbb{Z}^2$ at $k = 0$. -/
noncomputable def subringCount (n k : ℕ) : ℕ :=
  Nat.card {S : Subring (Fin n → ℤ) // S.toAddSubgroup.FiniteIndex ∧ S.toAddSubgroup.index = k}

/-- Definitional unfolding of `NumberTheory.subringCount`. -/
lemma subringCount_def (n k : ℕ) :
    subringCount n k = Nat.card
      {S : Subring (Fin n → ℤ) // S.toAddSubgroup.FiniteIndex ∧ S.toAddSubgroup.index = k} :=
  rfl

/-- For every $k > 0$, `NumberTheory.subringCount n k` equals the cardinality of the subtype of
subrings $S \le \mathbb{Z}^n$ with `S.toAddSubgroup.index = k`. -/
lemma subringCount_eq_natCard {n k : ℕ} (hk : 0 < k) :
    subringCount n k = Nat.card {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = k} := by
  rw [subringCount_def]
  refine Nat.card_congr ?_
  exact Equiv.subtypeEquivRight fun S ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hk.ne'⟩, h⟩⟩

/-- For every dimension $n \in \mathbb{N}$, there are no finite-index subrings of index $0$:
$f_n(0) = 0$. -/
@[simp, grind =]
theorem subringCount_zero (n : ℕ) : subringCount n 0 = 0 := by
  rw [subringCount_def]
  have : IsEmpty
      {S : Subring (Fin n → ℤ) // S.toAddSubgroup.FiniteIndex ∧ S.toAddSubgroup.index = 0} :=
    ⟨fun ⟨_, hfin, h0⟩ ↦ hfin.index_ne_zero h0⟩
  exact Nat.card_of_isEmpty

/-- For every $n \in \mathbb{N}$ and $k > 0$, the type of unital subrings $S \le \mathbb{Z}^n$
of additive index $k$ is finite. -/
theorem finite_subring_index_eq (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Finite {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = k} := by
  have : NeZero k := ⟨hk.ne'⟩
  let φ : {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = k} →
      Set (Fin n → ZMod k) :=
    fun S ↦ (S.1.map (modRingHom n k) : Set (Fin n → ZMod k))
  have hφ : Function.Injective φ := by
    rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ h
    ext1
    have hmap : S₁.map (modRingHom n k) = S₂.map (modRingHom n k) :=
      SetLike.coe_injective h
    calc
      S₁ = modClosure n k S₁ := (modClosure_eq_self_of_index_eq hS₁).symm
      _ = (S₂.map (modRingHom n k)).comap (modRingHom n k) := by rw [modClosure_def, hmap]
      _ = S₂ := modClosure_eq_self_of_index_eq hS₂
  exact Finite.of_injective φ hφ

/-- For every $n, k \in \mathbb{N}$, the type of finite-index unital subrings $S \le \mathbb{Z}^n$
of index $k$ is finite. -/
theorem finite_subring_finiteIndex_eq (n k : ℕ) : Finite
    {S : Subring (Fin n → ℤ) // S.toAddSubgroup.FiniteIndex ∧ S.toAddSubgroup.index = k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : IsEmpty
        {S : Subring (Fin n → ℤ) // S.toAddSubgroup.FiniteIndex ∧ S.toAddSubgroup.index = 0} :=
      ⟨fun ⟨_, hfin, h0⟩ ↦ hfin.index_ne_zero h0⟩
    infer_instance
  · have := finite_subring_index_eq n hk
    exact Finite.of_equiv _
      (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hk.ne'⟩, h⟩⟩).symm

/-- For every dimension $n \in \mathbb{N}$, the only subring of $\mathbb{Z}^n$ of index $1$ is
$\mathbb{Z}^n$ itself, so $f_n(1) = 1$. -/
@[simp, grind =]
theorem subringCount_one (n : ℕ) : subringCount n 1 = 1 := by
  rw [subringCount_eq_natCard Nat.one_pos]
  have : Unique {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = 1} :=
    { default := ⟨⊤, by simp⟩
      uniq := fun ⟨S, hS⟩ ↦ by
        ext1
        rwa [← Subring.toAddSubgroup_eq_top, ← AddSubgroup.index_eq_one] }
  exact Nat.card_unique

/-- In dimension $n = 0$, every subring of $\mathbb{Z}^0$ equals $\top$, so $f_0(k) = 0$ for all
$k > 1$. -/
theorem subringCount_zero_dim {k : ℕ} (hk : 1 < k) : subringCount 0 k = 0 := by
  rw [subringCount_eq_natCard (Nat.zero_lt_of_lt hk)]
  have : IsEmpty {S : Subring (Fin 0 → ℤ) // S.toAddSubgroup.index = k} := by
    refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
    have htop : S = ⊤ := S.eq_top_iff'.mpr fun x ↦ by
      rw [Subsingleton.elim x 0]
      exact S.zero_mem
    have h1 : S.toAddSubgroup.index = 1 := by simp [htop]
    omega
  exact Nat.card_of_isEmpty

/-- In dimension $n = 1$, every unital subring of $\mathbb{Z}^1$ equals $\top$, so $f_1(k) = 0$ for
all $k > 1$. -/
theorem subringCount_one_dim {k : ℕ} (hk : 1 < k) : subringCount 1 k = 0 := by
  rw [subringCount_eq_natCard (Nat.zero_lt_of_lt hk)]
  have : IsEmpty {S : Subring (Fin 1 → ℤ) // S.toAddSubgroup.index = k} := by
    refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
    have htop : S = ⊤ := S.eq_top_iff'.mpr fun x ↦ by
      have hx : x = (x 0) • (1 : Fin 1 → ℤ) := by
        ext i
        rw [Fin.eq_zero i]
        simp
      rw [hx]
      exact S.zsmul_mem S.one_mem (x 0)
    have h1 : S.toAddSubgroup.index = 1 := by simp [htop]
    omega
  exact Nat.card_of_isEmpty

/-- In dimension $n = 2$, every unital subring $S \le \mathbb{Z}^2$ of index $k > 0$ equals
`NumberTheory.pairSubring 2 k 0 1`, i.e. $\{(x_0, x_1) \in \mathbb{Z}^2 \mid x_0 \equiv x_1
\pmod{k}\}$. -/
theorem subring_two_eq_pairSubring {k : ℕ} (hk : 0 < k) {S : Subring (Fin 2 → ℤ)}
    (hS : S.toAddSubgroup.index = k) : S = pairSubring 2 k 0 1 := by
  let e : ℤ →+ (Fin 2 → ℤ) ⧸ S.toAddSubgroup :=
    { toFun := fun m ↦ QuotientAddGroup.mk ![m, 0]
      map_zero' := by
        have h0 : (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
        rw [h0, QuotientAddGroup.mk_zero]
      map_add' := fun a b ↦ by
        have hadd : (![a + b, 0] : Fin 2 → ℤ) = ![a, 0] + ![b, 0] := by
          ext i; fin_cases i <;> simp
        rw [hadd, QuotientAddGroup.mk_add] }
  have hsurj : Function.Surjective e := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      refine ⟨x 0 - x 1, ?_⟩
      change QuotientAddGroup.mk ![x 0 - x 1, 0] = QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq]
      have hdiff : -![x 0 - x 1, 0] + x = (x 1) • (1 : Fin 2 → ℤ) := by
        ext i
        fin_cases i <;> simp [sub_eq_add_neg, add_comm]
      rw [hdiff]
      exact S.zsmul_mem S.one_mem (x 1)
  have hker_idx : e.ker.index = k := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective _ hsurj,
      AddSubgroup.card_top, ← AddSubgroup.index_eq_card, hS]
  have hle : AddSubgroup.zmultiples (k : ℤ) ≤ e.ker := by
    rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk ![((k : ℕ) : ℤ), 0] = 0
    rw [QuotientAddGroup.eq_zero_iff]
    have hk_eq : (![((k : ℕ) : ℤ), 0] : Fin 2 → ℤ) = k • ![1, 0] := by
      ext i; fin_cases i <;> simp
    rw [hk_eq]
    exact nsmul_mem_of_index_eq hS ![1, 0]
  have : e.ker.FiniteIndex := ⟨hker_idx ▸ hk.ne'⟩
  have hker_eq : AddSubgroup.zmultiples (k : ℤ) = e.ker := AddSubgroup.eq_of_index_dvd_index
    hle (by rw [Int.index_zmultiples, Int.natAbs_natCast, hker_idx])
  ext x
  rw [mem_pairSubring, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hx_decomp : x = (x 1) • (1 : Fin 2 → ℤ) + ![x 0 - x 1, 0] := by
    ext i; fin_cases i <;> simp
  have hx_mem : x ∈ S ↔ ![x 0 - x 1, 0] ∈ S := by
    constructor
    · intro hx
      have hsub := S.sub_mem hx (S.zsmul_mem S.one_mem (x 1))
      convert hsub using 1
      ext i; fin_cases i <;> simp
    · intro hx
      rw [hx_decomp]
      exact S.add_mem (S.zsmul_mem S.one_mem (x 1)) hx
  rw [hx_mem]
  have hmem_ker : ![x 0 - x 1, 0] ∈ S ↔ (x 0 - x 1) ∈ e.ker := by
    change ![x 0 - x 1, 0] ∈ S ↔ QuotientAddGroup.mk ![x 0 - x 1, 0] = 0
    rw [QuotientAddGroup.eq_zero_iff]
    rfl
  rw [hmem_ker, ← hker_eq, AddSubgroup.mem_zmultiples_iff, dvd_sub_comm]
  change (∃ c : ℤ, c * (k : ℤ) = x 0 - x 1) ↔ (k : ℤ) ∣ x 0 - x 1
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by linarith⟩, fun ⟨c, hc⟩ ↦ ⟨c, by linarith⟩⟩

/-- For every $k > 0$, there is a unique unital subring of $\mathbb{Z}^2$ of index $k$, namely
`NumberTheory.pairSubring 2 k 0 1`; hence $f_2(k) = 1$. -/
theorem subringCount_two {k : ℕ} (hk : 0 < k) : subringCount 2 k = 1 := by
  rw [subringCount_eq_natCard hk]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have : Unique {S : Subring (Fin 2 → ℤ) // S.toAddSubgroup.index = k} :=
    { default := ⟨pairSubring 2 k 0 1, pairSubring_index hk h01⟩
      uniq := fun ⟨S, hS⟩ ↦ Subtype.ext (subring_two_eq_pairSubring hk hS) }
  exact Nat.card_unique

/-- Boundary check for Mathlib's totalized `AddSubgroup.index`: without the `FiniteIndex` guard in
`NumberTheory.subringCount`, the subtype $\{S \le \mathbb{Z}^2 \mid S.\mathrm{index} = 0\}$ is
a singleton consisting of the infinite-index subring $\bot = \mathbb{Z} \cdot (1, 1)$, so its
cardinality is $1$ rather than $0$. -/
theorem natCard_subring_two_index_zero :
    Nat.card {S : Subring (Fin 2 → ℤ) // S.toAddSubgroup.index = 0} = 1 := by
  have hbot_idx : (⊥ : Subring (Fin 2 → ℤ)).toAddSubgroup.index = 0 := by
    rw [AddSubgroup.index_eq_zero_iff_infinite]
    let q : (Fin 2 → ℤ) ⧸ (⊥ : Subring (Fin 2 → ℤ)).toAddSubgroup → ℤ :=
      QuotientAddGroup.lift _ (Pi.evalAddMonoidHom (fun _ ↦ ℤ) 0 -
        Pi.evalAddMonoidHom (fun _ ↦ ℤ) 1) fun x hx ↦ by
          rcases Subring.mem_bot.mp hx with ⟨m, rfl⟩
          simp
    have hq_surj : Function.Surjective q := fun m ↦
      ⟨QuotientAddGroup.mk ![m, 0], by simp [q]⟩
    exact Infinite.of_surjective q hq_surj
  have huniq : ∀ S : Subring (Fin 2 → ℤ), S.toAddSubgroup.index = 0 → S = ⊥ := by
    intro S hS
    by_contra hne
    have hex : ∃ x ∈ S, x 0 ≠ x 1 := by
      by_contra hforall
      push Not at hforall
      apply hne
      apply le_antisymm _ bot_le
      intro x hx
      rw [Subring.mem_bot]
      refine ⟨x 0, funext fun i ↦ ?_⟩
      fin_cases i
      · rfl
      · simpa using hforall x hx
    rcases hex with ⟨x, hxS, hne01⟩
    let d : ℤ := x 0 - x 1
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne01
    have hy : ![d, 0] ∈ S := by
      have hsub := S.sub_mem hxS (S.zsmul_mem S.one_mem (x 1))
      convert hsub using 1
      ext i; fin_cases i <;> simp [d]
    have hz : ![0, d] ∈ S := by
      have hsub := S.sub_mem (S.zsmul_mem S.one_mem d) hy
      convert hsub using 1
      ext i; fin_cases i <;> simp
    let m : ℕ := d.natAbs
    have hm_pos : 0 < m := Int.natAbs_pos.mpr hd0
    have hker_le : (modRingHom 2 m).toAddMonoidHom.ker ≤ S.toAddSubgroup := by
      intro w hw
      rw [mem_ker_modRingHom_iff] at hw
      have hd_dvd : ∀ i, d ∣ w i := fun i ↦ Int.dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (hw i)
      have hw_eq : w = (w 0 / d) • ![d, 0] + (w 1 / d) • ![0, d] := by
        ext i
        fin_cases i
        · simp [Int.ediv_mul_cancel (hd_dvd 0)]
        · simp [Int.ediv_mul_cancel (hd_dvd 1)]
      rw [hw_eq]
      exact S.add_mem (S.zsmul_mem hy (w 0 / d)) (S.zsmul_mem hz (w 1 / d))
    have hdvd : S.toAddSubgroup.index ∣ m ^ 2 := by
      rw [← index_ker_modRingHom 2 hm_pos]
      exact AddSubgroup.index_dvd_of_le hker_le
    rw [hS, zero_dvd_iff] at hdvd
    exact (pow_ne_zero 2 hm_pos.ne') hdvd
  have : Unique {S : Subring (Fin 2 → ℤ) // S.toAddSubgroup.index = 0} :=
    { default := ⟨⊥, hbot_idx⟩
      uniq := fun ⟨S, hS⟩ ↦ Subtype.ext (huniq S hS) }
  exact Nat.card_unique

end SubringCount

section Multiplicativity

/-- For coprime $k_1, k_2 \in \mathbb{N}$ and a subring $S \le \mathbb{Z}^n$ of index $k_1 k_2$,
intersecting the modular thickenings modulo $k_1$ and $k_2$ recovers $S$. -/
lemma modClosure_inf_eq_self {n k₁ k₂ : ℕ} (hk : Nat.Coprime k₁ k₂)
    {S : Subring (Fin n → ℤ)} (hS : S.toAddSubgroup.index = k₁ * k₂) :
    modClosure n k₁ S ⊓ modClosure n k₂ S = S := by
  apply le_antisymm _ (le_inf (le_modClosure n k₁ S) (le_modClosure n k₂ S))
  intro x hx
  rw [Subring.mem_inf, mem_modClosure, mem_modClosure] at hx
  rcases hx with ⟨⟨s₁, hs₁, hmod₁⟩, ⟨s₂, hs₂, hmod₂⟩⟩
  let u : ℤ := Nat.gcdA k₁ k₂
  let v : ℤ := Nat.gcdB k₁ k₂
  have hbez : (1 : ℤ) = (k₁ : ℤ) * u + (k₂ : ℤ) * v := by
    have hg := Nat.gcd_eq_gcd_ab k₁ k₂
    rwa [hk.gcd_eq_one, Nat.cast_one] at hg
  have hdvd₁ : ∀ i, (k₁ : ℤ) ∣ x i - s₁ i := fun i ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub (s₁ i) (x i) k₁).mp (hmod₁ i)
  have hdvd₂ : ∀ i, (k₂ : ℤ) ∣ x i - s₂ i := fun i ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub (s₂ i) (x i) k₂).mp (hmod₂ i)
  let d₁ : Fin n → ℤ := fun i ↦ (x i - s₁ i) / k₁
  let d₂ : Fin n → ℤ := fun i ↦ (x i - s₂ i) / k₂
  have hmul₁ : ∀ i, (k₁ : ℤ) * d₁ i = x i - s₁ i := fun i ↦ Int.mul_ediv_cancel' (hdvd₁ i)
  have hmul₂ : ∀ i, (k₂ : ℤ) * d₂ i = x i - s₂ i := fun i ↦ Int.mul_ediv_cancel' (hdvd₂ i)
  have hx_eq : x = (u * (k₁ : ℤ)) • s₂ + (v * (k₂ : ℤ)) • s₁ +
      (k₁ * k₂) • (u • d₂ + v • d₁) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    have h1 := hmul₁ i
    have h2 := hmul₂ i
    calc
      x i = ((k₁ : ℤ) * u + (k₂ : ℤ) * v) * x i := by rw [← hbez, one_mul]
      _ = u * (k₁ : ℤ) * s₂ i + v * (k₂ : ℤ) * s₁ i +
          (u * (k₁ : ℤ) * (x i - s₂ i) + v * (k₂ : ℤ) * (x i - s₁ i)) := by ring
      _ = u * (k₁ : ℤ) * s₂ i + v * (k₂ : ℤ) * s₁ i +
          (u * (k₁ : ℤ) * ((k₂ : ℤ) * d₂ i) + v * (k₂ : ℤ) * ((k₁ : ℤ) * d₁ i)) := by
            rw [h1, h2]
      _ = u * (k₁ : ℤ) * s₂ i + v * (k₂ : ℤ) * s₁ i +
          (k₁ : ℤ) * (k₂ : ℤ) * (u * d₂ i + v * d₁ i) := by ring
  rw [hx_eq]
  exact S.add_mem
    (S.add_mem (S.zsmul_mem hs₂ (u * k₁)) (S.zsmul_mem hs₁ (v * k₂)))
    (nsmul_mem_of_index_eq hS (u • d₂ + v • d₁))

/-- For coprime $k_1, k_2 > 0$ and a subring $S \le \mathbb{Z}^n$ of index $k_1 k_2$, the modular
thickenings modulo $k_1$ and $k_2$ have indices $k_1$ and $k_2$ respectively. -/
lemma modClosure_index_of_coprime {n k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk : Nat.Coprime k₁ k₂) {S : Subring (Fin n → ℤ)}
    (hS : S.toAddSubgroup.index = k₁ * k₂) :
    (modClosure n k₁ S).toAddSubgroup.index = k₁ ∧
      (modClosure n k₂ S).toAddSubgroup.index = k₂ := by
  have hdvd_left : ∀ {a b : ℕ}, Nat.Coprime a b → ∀ {T : Subring (Fin n → ℤ)},
      T.toAddSubgroup.index = a * b → 0 < a → (modClosure n a T).toAddSubgroup.index ∣ a := by
    intro a b hab T hT ha
    have h1 : (modClosure n a T).toAddSubgroup.index ∣ a * b := by
      rw [← hT]
      exact AddSubgroup.index_dvd_of_le (le_modClosure n a T)
    have h2 : (modClosure n a T).toAddSubgroup.index ∣ a ^ n := by
      rw [← index_ker_modRingHom n ha]
      apply AddSubgroup.index_dvd_of_le
      rw [modClosure_toAddSubgroup]
      exact le_sup_right
    have hcop : Nat.Coprime (modClosure n a T).toAddSubgroup.index b :=
      (hab.pow_left n).coprime_dvd_left h2
    exact hcop.dvd_of_dvd_mul_right h1
  have hd₁ : (modClosure n k₁ S).toAddSubgroup.index ∣ k₁ := hdvd_left hk hS hk₁
  have hd₂ : (modClosure n k₂ S).toAddSubgroup.index ∣ k₂ :=
    hdvd_left hk.symm (by rwa [mul_comm]) hk₂
  have hle₁ : (modClosure n k₁ S).toAddSubgroup.index ≤ k₁ := Nat.le_of_dvd hk₁ hd₁
  have hle₂ : (modClosure n k₂ S).toAddSubgroup.index ≤ k₂ := Nat.le_of_dvd hk₂ hd₂
  have hmul_le : k₁ * k₂ ≤
      (modClosure n k₁ S).toAddSubgroup.index * (modClosure n k₂ S).toAddSubgroup.index := by
    have hto : ∀ A B : Subring (Fin n → ℤ),
        (A ⊓ B).toAddSubgroup = A.toAddSubgroup ⊓ B.toAddSubgroup := fun _ _ ↦ rfl
    have hinf_eq : S.toAddSubgroup =
        (modClosure n k₁ S).toAddSubgroup ⊓ (modClosure n k₂ S).toAddSubgroup := by
      rw [← hto, modClosure_inf_eq_self hk hS]
    rw [← hS, hinf_eq]
    exact AddSubgroup.index_inf_le
  have hge₁ : k₁ ≤ (modClosure n k₁ S).toAddSubgroup.index := by
    refine Nat.le_of_mul_le_mul_right ?_ hk₂
    exact hmul_le.trans (Nat.mul_le_mul_left _ hle₂)
  have hge₂ : k₂ ≤ (modClosure n k₂ S).toAddSubgroup.index := by
    refine Nat.le_of_mul_le_mul_left ?_ hk₁
    exact hmul_le.trans (Nat.mul_le_mul_right _ hle₁)
  exact ⟨le_antisymm hle₁ hge₁, le_antisymm hle₂ hge₂⟩

/-- For coprime $k_1, k_2 \in \mathbb{N}$ and subrings $S_1, S_2 \le \mathbb{Z}^n$ of indices
$k_1, k_2$, the modular thickening of $S_1 \cap S_2$ modulo $k_1$ recovers $S_1$. -/
lemma modClosure_inf_left {n k₁ k₂ : ℕ} (hk : Nat.Coprime k₁ k₂)
    {S₁ S₂ : Subring (Fin n → ℤ)} (hS₁ : S₁.toAddSubgroup.index = k₁)
    (hS₂ : S₂.toAddSubgroup.index = k₂) :
    modClosure n k₁ (S₁ ⊓ S₂) = S₁ := by
  apply le_antisymm
  · calc
      modClosure n k₁ (S₁ ⊓ S₂) ≤ modClosure n k₁ S₁ := by
        intro x hx
        rw [mem_modClosure] at hx ⊢
        rcases hx with ⟨s, hs, hmod⟩
        exact ⟨s, hs.1, hmod⟩
      _ = S₁ := modClosure_eq_self_of_index_eq hS₁
  · intro x hx
    rw [mem_modClosure]
    let u : ℤ := Nat.gcdA k₁ k₂
    let v : ℤ := Nat.gcdB k₁ k₂
    have hbez : (1 : ℤ) = (k₁ : ℤ) * u + (k₂ : ℤ) * v := by
      have hg := Nat.gcd_eq_gcd_ab k₁ k₂
      rwa [hk.gcd_eq_one, Nat.cast_one] at hg
    have hv_mem : (v * (k₂ : ℤ)) • x ∈ S₂ := by
      have hv_eq : (v * (k₂ : ℤ)) • x = v • (k₂ • x) := by
        ext i
        simp only [Pi.smul_apply]
        simp only [smul_eq_mul, nsmul_eq_mul]
        ring
      rw [hv_eq]
      exact S₂.zsmul_mem (nsmul_mem_of_index_eq hS₂ x) v
    refine ⟨(v * (k₂ : ℤ)) • x, ⟨S₁.zsmul_mem hx (v * k₂), hv_mem⟩, fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨u * x i, ?_⟩
    calc
      x i - v * (k₂ : ℤ) * x i = (1 - (k₂ : ℤ) * v) * x i := by ring
      _ = (k₁ : ℤ) * u * x i := by
            have h1 : 1 - (k₂ : ℤ) * v = (k₁ : ℤ) * u := by linarith
            rw [h1]
      _ = (k₁ : ℤ) * (u * x i) := by ring

/-- For coprime $k_1, k_2 > 0$ and subrings $S_1, S_2 \le \mathbb{Z}^n$ of indices $k_1, k_2$,
their intersection $S_1 \cap S_2$ has additive index $k_1 k_2$. -/
lemma inf_index_eq_mul {n k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk : Nat.Coprime k₁ k₂) {S₁ S₂ : Subring (Fin n → ℤ)}
    (hS₁ : S₁.toAddSubgroup.index = k₁) (hS₂ : S₂.toAddSubgroup.index = k₂) :
    (S₁ ⊓ S₂).toAddSubgroup.index = k₁ * k₂ := by
  have hto : (S₁ ⊓ S₂).toAddSubgroup = S₁.toAddSubgroup ⊓ S₂.toAddSubgroup := rfl
  have hd₁ : k₁ ∣ (S₁ ⊓ S₂).toAddSubgroup.index := by
    rw [hto, ← hS₁]
    exact AddSubgroup.index_dvd_of_le inf_le_left
  have hd₂ : k₂ ∣ (S₁ ⊓ S₂).toAddSubgroup.index := by
    rw [hto, ← hS₂]
    exact AddSubgroup.index_dvd_of_le inf_le_right
  have hdvd : k₁ * k₂ ∣ (S₁ ⊓ S₂).toAddSubgroup.index := hk.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hle : (S₁ ⊓ S₂).toAddSubgroup.index ≤ k₁ * k₂ := by
    rw [hto, ← hS₁, ← hS₂]
    exact AddSubgroup.index_inf_le
  have hne : (S₁ ⊓ S₂).toAddSubgroup.index ≠ 0 := by
    rw [hto]
    exact AddSubgroup.index_inf_ne_zero (hS₁ ▸ hk₁.ne') (hS₂ ▸ hk₂.ne')
  exact le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)

/-- Chinese Remainder Theorem bijection between unital subrings $S \le \mathbb{Z}^n$ of index
$k_1 k_2$ and pairs $(S_1, S_2)$ of subrings of indices $k_1$ and $k_2$, for coprime $k_1, k_2 > 0$.
The forward map sends $S \mapsto (S + k_1\mathbb{Z}^n, S + k_2\mathbb{Z}^n)$ and the inverse sends
$(S_1, S_2) \mapsto S_1 \cap S_2$. -/
def subringIndexEquivProd (n : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk : Nat.Coprime k₁ k₂) :
    {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = k₁ * k₂} ≃
      {S₁ : Subring (Fin n → ℤ) // S₁.toAddSubgroup.index = k₁} ×
        {S₂ : Subring (Fin n → ℤ) // S₂.toAddSubgroup.index = k₂} where
  toFun S :=
    (⟨modClosure n k₁ S.1, (modClosure_index_of_coprime hk₁ hk₂ hk S.2).1⟩,
     ⟨modClosure n k₂ S.1, (modClosure_index_of_coprime hk₁ hk₂ hk S.2).2⟩)
  invFun p := ⟨p.1.1 ⊓ p.2.1, inf_index_eq_mul hk₁ hk₂ hk p.1.2 p.2.2⟩
  left_inv S := Subtype.ext (modClosure_inf_eq_self hk S.2)
  right_inv p := by
    ext x
    · exact SetLike.ext_iff.mp (modClosure_inf_left hk p.1.2 p.2.2) x
    · dsimp only
      rw [inf_comm]
      exact SetLike.ext_iff.mp (modClosure_inf_left hk.symm p.2.2 p.1.2) x

/-- First component evaluation of `NumberTheory.subringIndexEquivProd`. -/
@[simp, grind =]
lemma subringIndexEquivProd_apply_fst (n : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk : Nat.Coprime k₁ k₂)
    (S : {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = k₁ * k₂}) :
    ((subringIndexEquivProd n hk₁ hk₂ hk S).1 : Subring (Fin n → ℤ)) = modClosure n k₁ S.1 := rfl

/-- Second component evaluation of `NumberTheory.subringIndexEquivProd`. -/
@[simp, grind =]
lemma subringIndexEquivProd_apply_snd (n : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk : Nat.Coprime k₁ k₂)
    (S : {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = k₁ * k₂}) :
    ((subringIndexEquivProd n hk₁ hk₂ hk S).2 : Subring (Fin n → ℤ)) = modClosure n k₂ S.1 := rfl

/-- Inverse evaluation of `NumberTheory.subringIndexEquivProd` as intersection of subrings. -/
@[simp, grind =]
lemma subringIndexEquivProd_symm_apply (n : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk : Nat.Coprime k₁ k₂)
    (p : {S₁ : Subring (Fin n → ℤ) // S₁.toAddSubgroup.index = k₁} ×
      {S₂ : Subring (Fin n → ℤ) // S₂.toAddSubgroup.index = k₂}) :
    (((subringIndexEquivProd n hk₁ hk₂ hk).symm p :
      {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = k₁ * k₂}) : Subring (Fin n → ℤ)) =
      p.1.1 ⊓ p.2.1 := rfl

/-- Chinese Remainder Theorem multiplicativity of `NumberTheory.subringCount`: for any
$n \in \mathbb{N}$ and coprime $k_1, k_2 \in \mathbb{N}$,
$f_n(k_1 k_2) = f_n(k_1) f_n(k_2)$. -/
theorem subringCount_mul_of_coprime (n : ℕ) {k₁ k₂ : ℕ} (hk : Nat.Coprime k₁ k₂) :
    subringCount n (k₁ * k₂) = subringCount n k₁ * subringCount n k₂ := by
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · simp
  rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
  · simp
  rw [subringCount_eq_natCard (Nat.mul_pos hk₁ hk₂), subringCount_eq_natCard hk₁,
    subringCount_eq_natCard hk₂, ← Nat.card_prod]
  exact Nat.card_congr (subringIndexEquivProd n hk₁ hk₂ hk)

end Multiplicativity

end NumberTheory
