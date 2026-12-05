module

public import PaperLib.SetTheory.FineStructureDeterminacy.RelDefinableCode

import PaperLib.SetTheory.CumulativeHierarchy.Ackermann

/-!
# Real Encoding, Relativized Countability, and Choice-Free Uncountability in Inner Models

Zermelo–Fraenkel theory of subsets of $\omega$ as reals in `ZFSet.{u}`, the trace
$\mathbb{R}^M = \mathcal{P}(\omega) \cap M$ of reals inside a class `M : ZFClass.{u}`, its
equivalence with $\{0, 1\}$-valued Baire sequences in $\omega^\omega$, and choice-free
countability, Dedekind infinitude, and Cantor's diagonal theorem inside transitive
$\mathrm{ZF}$-models, proved under standard Lean axioms (following T. Jech, *Set Theory*, 3rd
Millennium ed., Springer, 2003, Chapters 3, 13, and 25):
1. **Subsets of $\omega$ as reals in `ZFSet.{u}` (`ZFSet.natSetToZFSet`, `ZFSet.zfSetToNatSet`)**:
   mutually inverse Boolean algebra encodings between `Set ℕ` and subsets of `ZFSet.omega`,
   injectivity, preservation of `∅`, `Set.univ`, unions, intersections, set differences,
   singletons, insertions, and complements in `ZFSet.omega`, and Cartesian-product decomposition
   of `ZFSet.baireRealToZFSet (x.indicator 1)`.
2. **Hereditarily finite sets and reals of a class (`ZFClass.realsOf`)**:
   containment `ZFSet.vonNeumann Ordinal.omega0 ⊆ M` and finite-subset closure in rudimentarily
   closed classes `M`, `M.realsOf = ZFSet.omega.powerset.sep (· ∈ M) ∈ M`, equivalence
   `natSetToZFSet x ∈ M ↔ baireRealToZFSet (x.indicator 1) ∈ M` in transitive
   $\mathrm{ZF}$-models, and `constructibleReals.realsOf = ZFSet.omega.powerset` in
   $L(\mathbb{R})$.
3. **Set-theoretic surjections, relativized countability, and Cantor's theorem in $\mathrm{ZF}$**:
   `ZFSet.IsZFSurjection`, `ZFClass.IsOmegaCountableIn`, `ZFClass.IsDedekindInfiniteIn`, choice-free
   equivalence between injections into `ZFSet.omega` and surjections from `ZFSet.omega` via least
   preimages on $\omega$, Dedekind infinitude of `M.realsOf`, and choice-free Cantor
   uncountability `¬ M.IsOmegaCountableIn M.realsOf`.

## Main declarations
* `ZFSet.zfNat_eq_toZFSet`, `ZFSet.natSetToZFSet`, `ZFSet.zfSetToNatSet`,
  `ZFSet.zfNat_mem_natSetToZFSet_iff`, `ZFSet.mem_natSetToZFSet_iff`,
  `ZFSet.mem_zfSetToNatSet_iff`, `ZFSet.zfSetToNatSet_natSetToZFSet`,
  `ZFSet.natSetToZFSet_zfSetToNatSet`, `ZFSet.natSetToZFSet_subset_omega`,
  `ZFSet.natSetToZFSet_injective`, `ZFSet.natSetToZFSet_empty`, `ZFSet.natSetToZFSet_univ`,
  `ZFSet.natSetToZFSet_union`, `ZFSet.natSetToZFSet_inter`, `ZFSet.natSetToZFSet_sdiff`,
  `ZFSet.natSetToZFSet_compl`, `ZFSet.baireRealToZFSet_indicator_eq`,
  `ZFSet.natSetToZFSet_mem_constructibleReals`.
* `ZFClass.vonNeumann_omega0_subset_of_isRudimentaryClosed`,
  `ZFClass.natSetToZFSet_mem_of_finite`, `ZFClass.realsOf`, `ZFClass.realsOf_mem`,
  `ZFClass.mem_realsOf_iff`, `ZFClass.natSetToZFSet_mem_realsOf_iff`,
  `ZFClass.exists_natSetToZFSet_eq_of_mem_realsOf`, `ZFClass.empty_mem_realsOf`,
  `ZFClass.omega_mem_realsOf`, `ZFClass.baireRealToZFSet_indicator_mem_of_natSetToZFSet_mem`,
  `ZFClass.natSetToZFSet_mem_iff_baireRealToZFSet_indicator_mem`,
  `ZFClass.realsOf_constructibleReals`, `ZFClass.mem_realsOf_constructibleReals_iff`.
* `ZFSet.IsZFSurjection`, `ZFSet.IsZFBijection.isZFSurjection`, `ZFSet.zfComp_isZFSurjection`,
  `ZFSet.isFunc_mkFnNat`, `ZFSet.isZFInjection_mkFnNat`,
  `ZFClass.isClassDefinable_isZFSurjection`, `ZFClass.IsOmegaCountableIn`,
  `ZFClass.IsDedekindInfiniteIn`, `ZFClass.isOmegaCountableIn_empty`,
  `ZFClass.IsOmegaCountableIn.mono`, `ZFClass.isOmegaCountableIn_omega`,
  `ZFClass.isDedekindInfiniteIn_omega`,
  `ZFClass.isOmegaCountableIn_iff_empty_or_exists_isZFSurjection`,
  `ZFClass.IsDedekindInfiniteIn.mono`, `ZFClass.IsDedekindInfiniteIn.exists_ne`,
  `ZFClass.IsDedekindInfiniteIn.nonempty`, `ZFClass.IsDedekindInfiniteIn.not_subsingleton`,
  `ZFClass.isDedekindInfiniteIn_of_mkFnNat_mem`, `ZFClass.isDedekindInfiniteIn_realsOf`,
  `ZFClass.not_isOmegaCountableIn_realsOf`.

## Formalization notes
None.
-/

public section

universe u

/-! ### 1. Subsets of $\omega$ as Reals in `ZFSet.{u}` -/

namespace ZFSet

/-- For every `n : ℕ`, `ZFSet.zfNat.{u} n` coincides with `(n : Ordinal.{u}).toZFSet`. -/
theorem zfNat_eq_toZFSet : ∀ n : ℕ, zfNat.{u} n = (n : Ordinal.{u}).toZFSet
  | 0 => by rw [zfNat_zero, Nat.cast_zero, Ordinal.toZFSet_zero]
  | n + 1 => by
    rw [zfNat_succ, zfNat_eq_toZFSet n, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]

/-- Canonical `ZFSet.{u}` encoding of a subset `x : Set ℕ` as `{z ∈ ω | ∃ n ∈ x, z = zfNat n}`. -/
noncomputable def natSetToZFSet (x : Set ℕ) : ZFSet.{u} :=
  ZFSet.omega.sep fun z ↦ ∃ n ∈ x, z = zfNat.{u} n

theorem natSetToZFSet_def (x : Set ℕ) :
    natSetToZFSet.{u} x = ZFSet.omega.sep fun z ↦ ∃ n ∈ x, z = zfNat.{u} n := by rfl

/-- Decode a set `z : ZFSet.{u}` to the subset `{n : ℕ | zfNat.{u} n ∈ z}` of `ℕ`. -/
def zfSetToNatSet (z : ZFSet.{u}) : Set ℕ := {n : ℕ | zfNat.{u} n ∈ z}

theorem zfSetToNatSet_def (z : ZFSet.{u}) : zfSetToNatSet z = {n : ℕ | zfNat.{u} n ∈ z} := by rfl

@[simp, grind =] theorem zfNat_mem_natSetToZFSet_iff {x : Set ℕ} {n : ℕ} :
    zfNat.{u} n ∈ natSetToZFSet.{u} x ↔ n ∈ x := by
  simp only [natSetToZFSet, mem_sep, zfNat_inj, exists_eq_right']
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨zfNat_mem_omega n, h⟩⟩

@[grind =] theorem mem_natSetToZFSet_iff {x : Set ℕ} {z : ZFSet.{u}} :
    z ∈ natSetToZFSet.{u} x ↔ ∃ n ∈ x, z = zfNat.{u} n := by
  simp only [natSetToZFSet, mem_sep]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨n, hn, hz⟩ ↦ ⟨hz ▸ zfNat_mem_omega n, n, hn, hz⟩⟩

@[simp, grind =] theorem mem_zfSetToNatSet_iff {z : ZFSet.{u}} {n : ℕ} :
    n ∈ zfSetToNatSet z ↔ zfNat.{u} n ∈ z := by rfl

/-- `zfSetToNatSet` is a left inverse to `natSetToZFSet`. -/
@[simp, grind =] theorem zfSetToNatSet_natSetToZFSet (x : Set ℕ) :
    zfSetToNatSet (natSetToZFSet.{u} x) = x := by ext n; simp

/-- On subsets `z ⊆ ZFSet.omega`, `natSetToZFSet` is a right inverse to `zfSetToNatSet`. -/
theorem natSetToZFSet_zfSetToNatSet {z : ZFSet.{u}} (hz : z ⊆ ZFSet.omega) :
    natSetToZFSet.{u} (zfSetToNatSet z) = z := by
  ext w; rw [mem_natSetToZFSet_iff]
  refine ⟨fun ⟨n, hn, hw⟩ ↦ hw ▸ mem_zfSetToNatSet_iff.mp hn, fun hw ↦ ?_⟩
  obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp (hz hw); exact ⟨n, hw, rfl⟩

/-- Every encoded subset `natSetToZFSet x` is a subset of `ZFSet.omega`. -/
@[simp] theorem natSetToZFSet_subset_omega (x : Set ℕ) :
    natSetToZFSet.{u} x ⊆ ZFSet.omega := sep_subset

/-- The encoding `natSetToZFSet` of subsets of `ℕ` in `ZFSet.{u}` is injective. -/
theorem natSetToZFSet_injective : Function.Injective natSetToZFSet.{u} :=
  fun x y h ↦ by rw [← zfSetToNatSet_natSetToZFSet.{u} x, h, zfSetToNatSet_natSetToZFSet]

@[simp] theorem natSetToZFSet_inj {x y : Set ℕ} :
    natSetToZFSet.{u} x = natSetToZFSet.{u} y ↔ x = y := natSetToZFSet_injective.eq_iff

@[simp] theorem natSetToZFSet_empty : natSetToZFSet.{u} ∅ = ∅ := by
  ext z; simp [mem_natSetToZFSet_iff]

@[simp] theorem natSetToZFSet_univ : natSetToZFSet.{u} Set.univ = ZFSet.omega := by
  ext z; rw [mem_natSetToZFSet_iff, mem_omega_iff_exists_zfNat]; simp

/-- `natSetToZFSet` preserves binary unions. -/
theorem natSetToZFSet_union (x y : Set ℕ) :
    natSetToZFSet.{u} (x ∪ y) = natSetToZFSet.{u} x ∪ natSetToZFSet.{u} y := by
  ext z; simp only [mem_union, mem_natSetToZFSet_iff, Set.mem_union]
  exact ⟨fun ⟨n, hxy, hz⟩ ↦ hxy.elim (fun hx ↦ Or.inl ⟨n, hx, hz⟩) (fun hy ↦ Or.inr ⟨n, hy, hz⟩),
    fun h ↦ h.elim (fun ⟨n, hx, hz⟩ ↦ ⟨n, Or.inl hx, hz⟩) (fun ⟨n, hy, hz⟩ ↦ ⟨n, Or.inr hy, hz⟩)⟩

/-- `natSetToZFSet` preserves binary intersections. -/
theorem natSetToZFSet_inter (x y : Set ℕ) :
    natSetToZFSet.{u} (x ∩ y) = natSetToZFSet.{u} x ∩ natSetToZFSet.{u} y := by
  ext z; simp only [mem_inter, mem_natSetToZFSet_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨n, ⟨hx, hy⟩, hz⟩ ↦ ⟨⟨n, hx, hz⟩, ⟨n, hy, hz⟩⟩, ?_⟩
  rintro ⟨⟨n, hx, rfl⟩, ⟨m, hy, hnm⟩⟩; exact ⟨n, ⟨hx, zfNat_injective hnm ▸ hy⟩, rfl⟩

/-- `natSetToZFSet` preserves set differences. -/
theorem natSetToZFSet_sdiff (x y : Set ℕ) :
    natSetToZFSet.{u} (x \ y) = natSetToZFSet.{u} x \ natSetToZFSet.{u} y := by
  ext z; simp only [mem_sdiff, mem_natSetToZFSet_iff, Set.mem_sdiff]; constructor
  · rintro ⟨n, ⟨hx, hny⟩, rfl⟩
    exact ⟨⟨n, hx, rfl⟩, fun ⟨m, hy, hnm⟩ ↦ hny (zfNat_injective hnm ▸ hy)⟩
  · rintro ⟨⟨n, hx, rfl⟩, hny⟩; exact ⟨n, ⟨hx, fun hy ↦ hny ⟨n, hy, rfl⟩⟩, rfl⟩

/-- `natSetToZFSet` maps set complements in `ℕ` to relative complements in `ZFSet.omega`. -/
theorem natSetToZFSet_compl (x : Set ℕ) :
    natSetToZFSet.{u} xᶜ = ZFSet.omega \ natSetToZFSet.{u} x := by
  rw [show (xᶜ : Set ℕ) = Set.univ \ x by ext; simp, natSetToZFSet_sdiff, natSetToZFSet_univ]

/-- `natSetToZFSet` maps singletons `{n}` to `{zfNat n}`. -/
theorem natSetToZFSet_singleton (n : ℕ) : natSetToZFSet.{u} {n} = {zfNat.{u} n} := by
  ext z; simp [mem_natSetToZFSet_iff]

/-- `natSetToZFSet` commutes with `insert`. -/
theorem natSetToZFSet_insert (n : ℕ) (x : Set ℕ) :
    natSetToZFSet.{u} (insert n x) = insert (zfNat.{u} n) (natSetToZFSet.{u} x) := by
  rw [Set.insert_eq, natSetToZFSet_union, natSetToZFSet_singleton, insert_eq]

/-- Explicit decomposition of the Baire-space encoding `baireRealToZFSet (x.indicator 1)` of a
characteristic function as a union of two Cartesian products. -/
theorem baireRealToZFSet_indicator_eq (x : Set ℕ) :
    baireRealToZFSet.{u} (x.indicator 1) =
      (natSetToZFSet.{u} x).prod {zfNat.{u} 1} ∪
        (ZFSet.omega \ natSetToZFSet.{u} x).prod {zfNat.{u} 0} := by
  ext p; rw [mem_baireRealToZFSet_iff, mem_union]; constructor
  · rintro ⟨n, rfl⟩
    rw [← zfNat_eq_toZFSet n, ← zfNat_eq_toZFSet (x.indicator 1 n)]
    by_cases hn : n ∈ x
    · exact Or.inl (by simp [hn])
    · exact Or.inr (by simp [zfNat_mem_omega, hn])
  · rintro (hp | hp)
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
      obtain ⟨n, hn, rfl⟩ := mem_natSetToZFSet_iff.mp ha
      obtain rfl := mem_singleton.mp hb; exact ⟨n, by simp [zfNat_eq_toZFSet, hn]⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
      obtain ⟨haω, han⟩ := mem_sdiff.mp ha
      obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp haω
      have hn : n ∉ x := fun h ↦ han (zfNat_mem_natSetToZFSet_iff.mpr h)
      obtain rfl := mem_singleton.mp hb; exact ⟨n, by simp [zfNat_eq_toZFSet, hn]⟩

end ZFSet

/-! ### 2. Hereditarily Finite Sets, `ZFClass.realsOf`, and the $L(\mathbb{R})$ Bridge -/

namespace ZFClass

private noncomputable def ackermannPrefix (m : ℕ) : ℕ → ZFSet.{u}
  | 0 => ∅
  | r + 1 => if m.testBit r then insert (ZFSet.ackermann.{u} r) (ackermannPrefix m r)
             else ackermannPrefix m r

private lemma mem_ackermannPrefix_iff (m : ℕ) :
    ∀ {r : ℕ} {z : ZFSet.{u}},
      z ∈ ackermannPrefix.{u} m r ↔ ∃ k < r, m.testBit k = true ∧ ZFSet.ackermann.{u} k = z
  | 0, z => by simp [ackermannPrefix]
  | r + 1, z => by
    dsimp only [ackermannPrefix]; split_ifs with hbit
    · rw [ZFSet.mem_insert_iff, mem_ackermannPrefix_iff m]; constructor
      · rintro (rfl | ⟨k, hkr, hkbit, rfl⟩)
        · exact ⟨r, Nat.lt_succ_self r, hbit, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hkr, hkbit, rfl⟩
      · rintro ⟨k, hkr, hkbit, rfl⟩
        exact (Nat.lt_succ_iff_lt_or_eq.mp hkr).elim (fun h ↦ Or.inr ⟨k, h, hkbit, rfl⟩)
          fun h ↦ Or.inl (h ▸ rfl)
    · rw [mem_ackermannPrefix_iff m]
      refine ⟨fun ⟨k, hkr, hkbit, hEq⟩ ↦ ⟨k, Nat.lt_succ_of_lt hkr, hkbit, hEq⟩, ?_⟩
      rintro ⟨k, hkr, hkbit, hEq⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hkr).elim (fun h ↦ ⟨k, h, hkbit, hEq⟩)
        fun h ↦ absurd (h ▸ hkbit) hbit

private lemma ackermannPrefix_self (m : ℕ) : ackermannPrefix.{u} m m = ZFSet.ackermann.{u} m := by
  ext z; rw [mem_ackermannPrefix_iff, ZFSet.mem_ackermann_iff]
  exact ⟨fun ⟨k, _, hk, hEq⟩ ↦ ⟨k, hk, hEq⟩, fun ⟨k, hk, hEq⟩ ↦
    ⟨k, Nat.lt_of_lt_of_le k.lt_two_pow_self (Nat.ge_two_pow_of_testBit hk), hk, hEq⟩⟩

private lemma ackermann_mem_of_isRudimentaryClosed {M : ZFClass.{u}}
    (hM : M.IsRudimentaryClosed) : ∀ m : ℕ, ZFSet.ackermann.{u} m ∈ M := fun m ↦ by
  refine Nat.strong_induction_on m fun m ih ↦ ?_
  rw [← ackermannPrefix_self m]
  suffices hpref : ∀ r ≤ m, ackermannPrefix.{u} m r ∈ M from hpref m le_rfl
  intro r hr; induction r with
  | zero => exact hM.empty_mem
  | succ r ihr =>
    have hrm : r < m := Nat.lt_of_succ_le hr
    dsimp only [ackermannPrefix]; split_ifs
    · exact hM.insert_mem (ih r hrm) (ihr hrm.le)
    · exact ihr hrm.le

/-- Every rudimentarily closed class `M` contains all hereditarily finite sets
`ZFSet.vonNeumann Ordinal.omega0`. -/
theorem vonNeumann_omega0_subset_of_isRudimentaryClosed {M : ZFClass.{u}}
    (hM : M.IsRudimentaryClosed) : (ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u}) ⊆ M := by
  intro z hz; obtain ⟨n, rfl⟩ := ZFSet.mem_vonNeumann_omega0_iff_exists_ackermann.mp hz
  exact ackermann_mem_of_isRudimentaryClosed hM n

/-- Every rudimentarily closed class `M` contains `ZFSet.natSetToZFSet x` for every finite subset
`x ⊆ ℕ`. -/
theorem natSetToZFSet_mem_of_finite {M : ZFClass.{u}} (hM : M.IsRudimentaryClosed) {x : Set ℕ}
    (hx : x.Finite) : ZFSet.natSetToZFSet.{u} x ∈ M := by
  refine Set.Finite.induction_on x hx (by simpa using hM.empty_mem) fun {n s} _ _ ih ↦ ?_
  rw [ZFSet.natSetToZFSet_insert]
  exact hM.insert_mem (ZFSet.zfNat_eq_toZFSet n ▸ hM.natCast_toZFSet_mem n) ih

/-- The set $\mathbb{R}^M = \mathcal{P}(\omega) \cap M$ of reals (subsets of `ZFSet.omega`)
belonging to a class `M : ZFClass.{u}`. -/
noncomputable def realsOf (M : ZFClass.{u}) : ZFSet.{u} := ZFSet.omega.powerset.sep (· ∈ M)

theorem realsOf_def (M : ZFClass.{u}) : M.realsOf = ZFSet.omega.powerset.sep (· ∈ M) := by rfl

/-- In any transitive $\mathrm{ZF}$-model `M`, `M.realsOf` is an element of `M`. -/
theorem realsOf_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : M.realsOf ∈ M :=
  hM.satisfiesPowerset.powerset_sep_mem hM.isRudimentaryClosed.omega_mem

@[simp, grind =] theorem mem_realsOf_iff {M : ZFClass.{u}} {z : ZFSet.{u}} :
    z ∈ M.realsOf ↔ z ⊆ ZFSet.omega ∧ z ∈ M := by
  simp [realsOf, ZFSet.mem_sep, ZFSet.mem_powerset]

@[grind =] theorem natSetToZFSet_mem_realsOf_iff {M : ZFClass.{u}} {x : Set ℕ} :
    ZFSet.natSetToZFSet.{u} x ∈ M.realsOf ↔ ZFSet.natSetToZFSet.{u} x ∈ M := by simp

/-- Every element `z ∈ M.realsOf` has the form `ZFSet.natSetToZFSet x` for some `x : Set ℕ` with
`ZFSet.natSetToZFSet x ∈ M`. -/
theorem exists_natSetToZFSet_eq_of_mem_realsOf {M : ZFClass.{u}} {z : ZFSet.{u}}
    (hz : z ∈ M.realsOf) :
    ∃ x : Set ℕ, ZFSet.natSetToZFSet.{u} x ∈ M ∧ z = ZFSet.natSetToZFSet.{u} x := by
  obtain ⟨hzω, hzM⟩ := mem_realsOf_iff.mp hz
  have hEq := (ZFSet.natSetToZFSet_zfSetToNatSet hzω).symm
  exact ⟨ZFSet.zfSetToNatSet z, hEq ▸ hzM, hEq⟩

/-- In any rudimentarily closed class `M`, `∅` belongs to `M.realsOf`. -/
theorem empty_mem_realsOf {M : ZFClass.{u}} (hM : M.IsRudimentaryClosed) : ∅ ∈ M.realsOf :=
  mem_realsOf_iff.mpr ⟨ZFSet.empty_subset _, hM.empty_mem⟩

/-- In any rudimentarily closed class `M`, `ZFSet.omega` belongs to `M.realsOf`. -/
theorem omega_mem_realsOf {M : ZFClass.{u}} (hM : M.IsRudimentaryClosed) :
    ZFSet.omega ∈ M.realsOf :=
  mem_realsOf_iff.mpr ⟨subset_rfl, hM.omega_mem⟩

/-- In any rudimentarily closed class `M`, if `natSetToZFSet x ∈ M` then the encoded
characteristic sequence `baireRealToZFSet (x.indicator 1)` also belongs to `M`. -/
theorem baireRealToZFSet_indicator_mem_of_natSetToZFSet_mem {M : ZFClass.{u}}
    (hM : M.IsRudimentaryClosed) {x : Set ℕ} (hx : ZFSet.natSetToZFSet.{u} x ∈ M) :
    ZFSet.baireRealToZFSet.{u} (x.indicator 1) ∈ M := by
  rw [ZFSet.baireRealToZFSet_indicator_eq]
  have h0 : ZFSet.zfNat.{u} 0 ∈ M := ZFSet.zfNat_eq_toZFSet 0 ▸ hM.natCast_toZFSet_mem 0
  have h1 : ZFSet.zfNat.{u} 1 ∈ M := ZFSet.zfNat_eq_toZFSet 1 ▸ hM.natCast_toZFSet_mem 1
  exact hM.union_mem (hM.prod_mem hx (hM.singleton_mem h1))
    (hM.prod_mem (hM.sdiff_mem hM.omega_mem hx) (hM.singleton_mem h0))

/-- In any transitive $\mathrm{ZF}$-model `M`, a subset `x : Set ℕ` has `natSetToZFSet x ∈ M` if
and only if its characteristic sequence `baireRealToZFSet (x.indicator 1)` belongs to `M`. -/
theorem natSetToZFSet_mem_iff_baireRealToZFSet_indicator_mem {M : ZFClass.{u}}
    (hM : M.IsZFModel) (x : Set ℕ) :
    ZFSet.natSetToZFSet.{u} x ∈ M ↔ ZFSet.baireRealToZFSet.{u} (x.indicator 1) ∈ M := by
  refine ⟨baireRealToZFSet_indicator_mem_of_natSetToZFSet_mem hM.isRudimentaryClosed, fun hf ↦ ?_⟩
  have h1 : ZFSet.zfNat.{u} 1 ∈ M :=
    ZFSet.zfNat_eq_toZFSet 1 ▸ hM.isRudimentaryClosed.natCast_toZFSet_mem 1
  let P : ZFSet.{u} → Prop :=
    fun z ↦ ZFSet.pair z (ZFSet.zfNat.{u} 1) ∈ ZFSet.baireRealToZFSet.{u} (x.indicator 1)
  have hdef : M.IsClassDefinable 1 (fun xs ↦ P (xs 0).1) :=
    (isClassDefinable_pairMem_const hM.isTransitiveClass ⟨_, hf⟩ 1 0).fix ⟨ZFSet.zfNat.{u} 1, h1⟩
  have hsep := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
    hM.isRudimentaryClosed.omega_mem (P := P) hdef
  suffices hEq : ZFSet.omega.sep P = ZFSet.natSetToZFSet.{u} x from hEq ▸ hsep
  ext z; rw [ZFSet.mem_sep, ZFSet.mem_natSetToZFSet_iff]; dsimp only [P]
  rw [ZFSet.mem_baireRealToZFSet_iff]; constructor
  · rintro ⟨_, m, hm⟩
    rw [← ZFSet.zfNat_eq_toZFSet m, ← ZFSet.zfNat_eq_toZFSet (x.indicator 1 m),
      ZFSet.pair_inj, ZFSet.zfNat_inj] at hm
    obtain ⟨rfl, hval⟩ := hm; exact ⟨m, by by_contra hnm; simp [hnm] at hval, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨ZFSet.zfNat_mem_omega n, n, by simp [ZFSet.zfNat_eq_toZFSet, hn]⟩

end ZFClass

namespace ZFSet

/-- Every encoded subset `natSetToZFSet x` of `ℕ` belongs to Gödel's inner model
`ZFSet.constructibleReals` ($L(\mathbb{R})$). -/
theorem natSetToZFSet_mem_constructibleReals (x : Set ℕ) :
    natSetToZFSet.{u} x ∈ constructibleReals.{u} :=
  (ZFClass.natSetToZFSet_mem_iff_baireRealToZFSet_indicator_mem
    isInnerModel_constructibleReals.isZFModel x).mpr
    (baireRealToZFSet_mem_constructibleReals (x.indicator 1))

end ZFSet

namespace ZFClass

/-- The set of reals of Gödel's inner model $L(\mathbb{R})$ equals the full ambient power set
`ZFSet.omega.powerset`. -/
@[simp] theorem realsOf_constructibleReals :
    ZFSet.constructibleReals.{u}.realsOf = ZFSet.omega.powerset := by
  ext z; rw [mem_realsOf_iff, ZFSet.mem_powerset]
  exact ⟨fun h ↦ h.1, fun hz ↦
    ⟨hz, ZFSet.natSetToZFSet_zfSetToNatSet hz ▸
      ZFSet.natSetToZFSet_mem_constructibleReals (ZFSet.zfSetToNatSet z)⟩⟩

/-- A set `z : ZFSet.{u}` belongs to `constructibleReals.realsOf` if and only if
`z ⊆ ZFSet.omega`. -/
@[grind =] theorem mem_realsOf_constructibleReals_iff {z : ZFSet.{u}} :
    z ∈ ZFSet.constructibleReals.{u}.realsOf ↔ z ⊆ ZFSet.omega := by simp

end ZFClass

/-! ### 3. Surjections, Relativized Countability, and Cantor's Theorem in $\mathrm{ZF}$ -/

namespace ZFSet

/-- `IsZFSurjection x y f` asserts that `f` is a set-theoretic function from `x` to `y` whose
range is all of `y`. -/
def IsZFSurjection (x y f : ZFSet.{u}) : Prop := IsFunc x y f ∧ ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f

theorem isZFSurjection_def (x y f : ZFSet.{u}) :
    IsZFSurjection x y f = (IsFunc x y f ∧ ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f) := by rfl

@[simp, grind =] theorem isZFSurjection_iff {x y f : ZFSet.{u}} :
    IsZFSurjection x y f ↔ IsFunc x y f ∧ ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f := by rfl

/-- Every set-theoretic bijection is a set-theoretic surjection. -/
theorem IsZFBijection.isZFSurjection {x y f : ZFSet.{u}} (hf : IsZFBijection x y f) :
    IsZFSurjection x y f := by rw [isZFBijection_iff] at hf; exact ⟨hf.1, hf.2.2⟩

/-- Characterization of `IsZFBijection` as the conjunction of `IsZFInjection` and
`IsZFSurjection`. -/
theorem isZFBijection_iff_isZFInjection_and_isZFSurjection {x y f : ZFSet.{u}} :
    IsZFBijection x y f ↔ IsZFInjection x y f ∧ IsZFSurjection x y f := by
  rw [isZFBijection_iff, isZFInjection_iff, isZFSurjection_iff]; tauto

/-- The empty set is a set-theoretic surjection from `∅` onto `∅`. -/
theorem isZFSurjection_empty : IsZFSurjection (∅ : ZFSet.{u}) (∅ : ZFSet.{u}) ∅ :=
  ⟨⟨empty_subset _, fun _ hz ↦ (notMem_empty _ hz).elim⟩, fun _ hz ↦ (notMem_empty _ hz).elim⟩

/-- Any set receiving a set-theoretic surjection from `∅` is empty. -/
theorem eq_empty_of_isZFSurjection_empty {y f : ZFSet.{u}} (hf : IsZFSurjection ∅ y f) :
    y = ∅ := by
  ext b; refine ⟨fun hb ↦ ?_, fun hb ↦ (notMem_empty _ hb).elim⟩
  obtain ⟨a, ha, _⟩ := hf.2 b hb; exact (notMem_empty a ha).elim

/-- Set-theoretic surjections compose via `ZFSet.zfComp`. -/
theorem zfComp_isZFSurjection {A B C f g : ZFSet.{u}}
    (hf : IsZFSurjection A B f) (hg : IsZFSurjection B C g) :
    IsZFSurjection A C (zfComp A C f g) := by
  refine ⟨⟨zfComp_def A C f g ▸ sep_subset, fun a ha ↦ ?_⟩, fun c hc ↦ ?_⟩
  · obtain ⟨b, hfb, hbu⟩ := hf.1.2 a ha
    have hbB : b ∈ B := (pair_mem_prod.mp (hf.1.1 hfb)).2
    obtain ⟨c, hgc, hcu⟩ := hg.1.2 b hbB
    have hcC : c ∈ C := (pair_mem_prod.mp (hg.1.1 hgc)).2
    refine ⟨c, ?_, fun c' hc' ↦ ?_⟩
    · dsimp only; rw [zfComp_def, mem_sep]
      exact ⟨pair_mem_prod.mpr ⟨ha, hcC⟩, a, b, c, rfl, hfb, hgc⟩
    · dsimp only at hc'; rw [zfComp_def, mem_sep] at hc'
      obtain ⟨_, a', b', c'', hp, hfb', hgc'⟩ := hc'
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hp
      obtain rfl : b' = b := hbu b' hfb'
      exact hcu c' hgc'
  · obtain ⟨b, hbB, hbc⟩ := hg.2 c hc
    obtain ⟨a, haA, hab⟩ := hf.2 b hbB
    exact ⟨a, haA, zfComp_def A C f g ▸ mem_sep.mpr ⟨pair_mem_prod.mpr ⟨haA, hc⟩,
      a, b, c, rfl, hab, hbc⟩⟩

/-- Whenever every term `g n` belongs to `s`, `mkFnNat g` is a set-theoretic function from
`ZFSet.omega` into `s`. -/
theorem isFunc_mkFnNat {s : ZFSet.{u}} {g : ℕ → ZFSet.{u}} (hg : ∀ n, g n ∈ s) :
    IsFunc ZFSet.omega s (mkFnNat g) := by
  refine ⟨fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := mem_mkFnNat_iff.mp hp
    exact pair_mem_prod.mpr ⟨zfNat_mem_omega n, hg n⟩
  · obtain ⟨n, rfl⟩ := mem_omega_iff_exists_zfNat.mp hz
    exact ⟨g n, pair_mem_mkFnNat_iff.mpr rfl, fun _ hy ↦ pair_mem_mkFnNat_iff.mp hy⟩

/-- Whenever `g : ℕ → ZFSet.{u}` is injective and maps into `s`, `mkFnNat g` is a set-theoretic
injection from `ZFSet.omega` into `s`. -/
theorem isZFInjection_mkFnNat {s : ZFSet.{u}} {g : ℕ → ZFSet.{u}}
    (hg : ∀ n, g n ∈ s) (hinj : Function.Injective g) :
    IsZFInjection ZFSet.omega s (mkFnNat g) := by
  rw [isZFInjection_iff]; refine ⟨isFunc_mkFnNat hg, fun a₁ ha₁ a₂ ha₂ b h₁ h₂ ↦ ?_⟩
  obtain ⟨n₁, rfl⟩ := mem_omega_iff_exists_zfNat.mp ha₁
  obtain ⟨n₂, rfl⟩ := mem_omega_iff_exists_zfNat.mp ha₂
  rw [hinj ((pair_mem_mkFnNat_iff.mp h₁).symm.trans (pair_mem_mkFnNat_iff.mp h₂))]

end ZFSet

namespace ZFClass

/-- `ZFSet.IsZFSurjection` is first-order class-definable over any transitive class `M`. -/
theorem isClassDefinable_isZFSurjection {M : ZFClass.{u}} (hM : M.IsTransitiveClass) :
    M.IsClassDefinable 3 (fun xs ↦ ZFSet.IsZFSurjection (xs 0).1 (xs 1).1 (xs 2).1) := by
  refine IsClassDefinable.congr ?_ ((isClassDefinable_isFunc hM).and
    (IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).imp
      (IsClassDefinable.ex ((IsClassDefinable.of_mem 0 2).and
        ((isClassDefinable_pairMem hM).relabel (![0, 1, 4] : Fin 3 → Fin 5)))))))
  intro xs; rw [ZFSet.isZFSurjection_iff]
  refine and_congr_right' ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨a, ha, hab⟩ := h b.1 hb; exact ⟨⟨a, hM.mem_of_mem (xs 0).2 ha⟩, ha, hab⟩
  · obtain ⟨a, ha, hab⟩ := h ⟨b, hM.mem_of_mem (xs 1).2 hb⟩ hb; exact ⟨a.1, ha, hab⟩

/-- `M.IsOmegaCountableIn s` asserts that `M` contains a set-theoretic injection from `s` into
`ZFSet.omega`. -/
def IsOmegaCountableIn (M : ZFClass.{u}) (s : ZFSet.{u}) : Prop :=
  ∃ f ∈ M, ZFSet.IsZFInjection s ZFSet.omega f

theorem isOmegaCountableIn_def (M : ZFClass.{u}) (s : ZFSet.{u}) :
    M.IsOmegaCountableIn s = (∃ f ∈ M, ZFSet.IsZFInjection s ZFSet.omega f) := by rfl

@[simp, grind =] theorem isOmegaCountableIn_iff {M : ZFClass.{u}} {s : ZFSet.{u}} :
    M.IsOmegaCountableIn s ↔ ∃ f ∈ M, ZFSet.IsZFInjection s ZFSet.omega f := by rfl

/-- `M.IsDedekindInfiniteIn s` asserts that `M` contains a set-theoretic injection from
`ZFSet.omega` into `s` (relativized Dedekind infinitude in `M`). -/
def IsDedekindInfiniteIn (M : ZFClass.{u}) (s : ZFSet.{u}) : Prop :=
  ∃ f ∈ M, ZFSet.IsZFInjection ZFSet.omega s f

theorem isDedekindInfiniteIn_def (M : ZFClass.{u}) (s : ZFSet.{u}) :
    M.IsDedekindInfiniteIn s = (∃ f ∈ M, ZFSet.IsZFInjection ZFSet.omega s f) := by rfl

@[simp, grind =] theorem isDedekindInfiniteIn_iff {M : ZFClass.{u}} {s : ZFSet.{u}} :
    M.IsDedekindInfiniteIn s ↔ ∃ f ∈ M, ZFSet.IsZFInjection ZFSet.omega s f := by rfl

/-- In any rudimentarily closed class `M`, the empty set is countable in `M`. -/
theorem isOmegaCountableIn_empty {M : ZFClass.{u}} (hM : M.IsRudimentaryClosed) :
    M.IsOmegaCountableIn ∅ := ⟨∅, hM.empty_mem, ZFSet.isZFInjection_empty ZFSet.omega⟩

/-- Relativized countability in a rudimentarily closed class `M` is downward closed under subsets
`s ⊆ t` belonging to `M`. -/
theorem IsOmegaCountableIn.mono {M : ZFClass.{u}} (hM : M.IsRudimentaryClosed) {s t : ZFSet.{u}}
    (hst : s ⊆ t) (hs : s ∈ M) (ht : M.IsOmegaCountableIn t) : M.IsOmegaCountableIn s := by
  obtain ⟨f, hfM, hft⟩ := ht; rw [ZFSet.isZFInjection_iff] at hft
  refine ⟨f ∩ s.prod ZFSet.omega, hM.inter_mem hfM (hM.prod_mem hs hM.omega_mem), ?_⟩
  rw [ZFSet.isZFInjection_iff]
  refine ⟨⟨fun _ hz ↦ (ZFSet.mem_inter.mp hz).2, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h₁ h₂ ↦
    hft.2 a₁ (hst ha₁) a₂ (hst ha₂) b (ZFSet.mem_inter.mp h₁).1 (ZFSet.mem_inter.mp h₂).1⟩
  obtain ⟨b, hab, hbu⟩ := hft.1.2 a (hst ha)
  have hbω : b ∈ ZFSet.omega := (ZFSet.pair_mem_prod.mp (hft.1.1 hab)).2
  exact ⟨b, ZFSet.mem_inter.mpr ⟨hab, ZFSet.pair_mem_prod.mpr ⟨ha, hbω⟩⟩,
    fun b' hb' ↦ hbu b' (ZFSet.mem_inter.mp hb').1⟩

private lemma diag_omega_mem_and_bijection {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ∃ d ∈ M, ZFSet.IsZFBijection ZFSet.omega ZFSet.omega d := by
  have hω : ZFSet.omega ∈ M := hM.isRudimentaryClosed.omega_mem
  let P : ZFSet.{u} → Prop := fun p ↦ ∃ z ∈ ZFSet.omega, p = ZFSet.pair z z
  have hdef : M.IsClassDefinable 1 (fun xs ↦ P (xs 0).1) := by
    refine IsClassDefinable.congr ?_
      (IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨ZFSet.omega, hω⟩).and
        ((isClassDefinable_isPair hM.isTransitiveClass).relabel (![0, 0, 1] : Fin 3 → Fin 2))))
    exact fun _ ↦ ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, hM.isRudimentaryClosed.mem_of_mem_omega hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩
  let d : ZFSet.{u} := (ZFSet.omega.prod ZFSet.omega).sep P
  have hdM : d ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
    (hM.isRudimentaryClosed.prod_mem hω hω) (P := P) hdef
  have hpair : ∀ a b : ZFSet.{u}, ZFSet.pair a b ∈ d ↔ a ∈ ZFSet.omega ∧ b = a := by
    intro a b; simp only [d, P, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_inj]; constructor
    · rintro ⟨⟨ha, _⟩, z, _, rfl, rfl⟩; exact ⟨ha, rfl⟩
    · rintro ⟨ha, rfl⟩; exact ⟨⟨ha, ha⟩, _, ha, rfl, rfl⟩
  exact ⟨d, hdM, ZFSet.isZFBijection_iff.mpr ⟨⟨ZFSet.sep_subset, fun a ha ↦
    ⟨a, (hpair a a).mpr ⟨ha, rfl⟩, fun b hb ↦ ((hpair a b).mp hb).2⟩⟩,
    fun a₁ _ a₂ _ b h₁ h₂ ↦ ((hpair a₁ b).mp h₁).2.symm.trans ((hpair a₂ b).mp h₂).2,
    fun b hb ↦ ⟨b, hb, (hpair b b).mpr ⟨hb, rfl⟩⟩⟩⟩

/-- In any transitive $\mathrm{ZF}$-model `M`, `ZFSet.omega` is countable in `M`. -/
theorem isOmegaCountableIn_omega {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsOmegaCountableIn ZFSet.omega :=
  let ⟨d, hdM, hd⟩ := diag_omega_mem_and_bijection hM; ⟨d, hdM, hd.isZFInjection⟩

/-- In any transitive $\mathrm{ZF}$-model `M`, `ZFSet.omega` is Dedekind-infinite in `M`. -/
theorem isDedekindInfiniteIn_omega {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsDedekindInfiniteIn ZFSet.omega :=
  let ⟨d, hdM, hd⟩ := diag_omega_mem_and_bijection hM; ⟨d, hdM, hd.isZFInjection⟩

/-- **Choice-Free Characterization of Relativized Countability**: for any transitive
$\mathrm{ZF}$-model `M` and `s ∈ M`, `M.IsOmegaCountableIn s` holds if and only if either `s = ∅` or
`M` contains a set-theoretic surjection from `ZFSet.omega` onto `s`. -/
theorem isOmegaCountableIn_iff_empty_or_exists_isZFSurjection {M : ZFClass.{u}} (hM : M.IsZFModel)
    {s : ZFSet.{u}} (hs : s ∈ M) :
    M.IsOmegaCountableIn s ↔ s = ∅ ∨ ∃ g ∈ M, ZFSet.IsZFSurjection ZFSet.omega s g := by
  have hω : ZFSet.omega ∈ M := hM.isRudimentaryClosed.omega_mem
  constructor
  · rintro ⟨f, hfM, hf⟩
    by_cases hs0 : s = ∅
    · exact Or.inl hs0
    refine Or.inr ?_
    have hex : ∃ s₀, s₀ ∈ s := by
      by_contra! h
      exact hs0 (ZFSet.ext fun z ↦
        ⟨fun hz ↦ (h z hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩)
    obtain ⟨s₀, hs₀⟩ := hex
    have hs₀M : s₀ ∈ M := hM.isTransitiveClass.mem_of_mem hs hs₀
    rw [ZFSet.isZFInjection_iff] at hf
    let P : ZFSet.{u} → Prop := fun p ↦
      ∃ n ∈ ZFSet.omega, ∃ b ∈ s, p = ZFSet.pair n b ∧
        (ZFSet.pair b n ∈ f ∨ ((¬ ∃ a ∈ s, ZFSet.pair a n ∈ f) ∧ b = s₀))
    have hPdef : M.IsClassDefinable 1 (fun xs ↦ P (xs 0).1) := by
      have hsub : M.IsClassDefinable 3
          (fun ys ↦ ∃ a : M, a.1 ∈ s ∧ ZFSet.pair a.1 (ys 1).1 ∈ f) :=
        IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨s, hs⟩).and
          (isClassDefinable_pairMem_const hM.isTransitiveClass ⟨f, hfM⟩ 0 2))
      have hbody : M.IsClassDefinable 3 (fun ys ↦ (ys 2).1 = ZFSet.pair (ys 1).1 (ys 0).1 ∧
          (ZFSet.pair (ys 0).1 (ys 1).1 ∈ f ∨
            ((¬ ∃ a : M, a.1 ∈ s ∧ ZFSet.pair a.1 (ys 1).1 ∈ f) ∧ ys 0 = ⟨s₀, hs₀M⟩))) :=
        ((isClassDefinable_isPair hM.isTransitiveClass).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
          ((isClassDefinable_pairMem_const hM.isTransitiveClass ⟨f, hfM⟩ 0 1).or
            (hsub.not.and (IsClassDefinable.of_const_eq 0 ⟨s₀, hs₀M⟩)))
      refine IsClassDefinable.congr ?_
        (IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨ZFSet.omega, hω⟩).and
          (IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨s, hs⟩).and hbody))))
      intro xs; constructor
      · rintro ⟨n, hn, b, hb, hp, hcase⟩
        exact ⟨⟨n, hM.isTransitiveClass.mem_of_mem hω hn⟩, hn,
          ⟨b, hM.isTransitiveClass.mem_of_mem hs hb⟩, hb, hp,
          hcase.imp id fun ⟨hna, hbs⟩ ↦ ⟨fun ⟨a, ha, haf⟩ ↦ hna ⟨a.1, ha, haf⟩, Subtype.ext hbs⟩⟩
      · rintro ⟨n, hn, b, hb, hp, hcase⟩
        exact ⟨n.1, hn, b.1, hb, hp, hcase.imp id fun ⟨hna, hbs⟩ ↦
          ⟨fun ⟨a, ha, haf⟩ ↦ hna ⟨⟨a, hM.isTransitiveClass.mem_of_mem hs ha⟩, ha, haf⟩,
            congrArg Subtype.val hbs⟩⟩
    let g : ZFSet.{u} := (ZFSet.omega.prod s).sep P
    have hgM : g ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
      (hM.isRudimentaryClosed.prod_mem hω hs) (P := P) hPdef
    have hpair : ∀ n b : ZFSet.{u}, ZFSet.pair n b ∈ g ↔
        n ∈ ZFSet.omega ∧ b ∈ s ∧
          (ZFSet.pair b n ∈ f ∨ ((¬ ∃ a ∈ s, ZFSet.pair a n ∈ f) ∧ b = s₀)) := by
      intro n b; simp only [g, P, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_inj]; constructor
      · rintro ⟨⟨hn, hb⟩, n', _, b', _, ⟨rfl, rfl⟩, hc⟩; exact ⟨hn, hb, hc⟩
      · rintro ⟨hn, hb, hc⟩; exact ⟨⟨hn, hb⟩, n, hn, b, hb, ⟨rfl, rfl⟩, hc⟩
    refine ⟨g, hgM, ⟨⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩, fun b hb ↦ ?_⟩⟩
    · by_cases hex_a : ∃ a ∈ s, ZFSet.pair a n ∈ f
      · obtain ⟨a, ha, han⟩ := hex_a
        refine ⟨a, (hpair n a).mpr ⟨hn, ha, Or.inl han⟩, fun b hb ↦ ?_⟩
        rcases ((hpair n b).mp hb).2.2 with hbn | ⟨hnot, _⟩
        · exact hf.2 b ((hpair n b).mp hb).2.1 a ha n hbn han
        · exact (hnot ⟨a, ha, han⟩).elim
      · refine ⟨s₀, (hpair n s₀).mpr ⟨hn, hs₀, Or.inr ⟨hex_a, rfl⟩⟩, fun b hb ↦ ?_⟩
        rcases ((hpair n b).mp hb).2.2 with hbn | ⟨_, hbs⟩
        · exact (hex_a ⟨b, ((hpair n b).mp hb).2.1, hbn⟩).elim
        · exact hbs
    · obtain ⟨n, hbn, _⟩ := hf.1.2 b hb
      have hnω : n ∈ ZFSet.omega := (ZFSet.pair_mem_prod.mp (hf.1.1 hbn)).2
      exact ⟨n, hnω, (hpair n b).mpr ⟨hnω, hb, Or.inl hbn⟩⟩
  · rintro (rfl | ⟨g, hgM, hg⟩)
    · exact isOmegaCountableIn_empty hM.isRudimentaryClosed
    · rw [ZFSet.isZFSurjection_iff] at hg
      let Q : ZFSet.{u} → Prop := fun p ↦
        ∃ a ∈ s, ∃ n ∈ ZFSet.omega, p = ZFSet.pair a n ∧
          ZFSet.pair n a ∈ g ∧ ∀ m ∈ n, ZFSet.pair m a ∉ g
      have hQdef : M.IsClassDefinable 1 (fun xs ↦ Q (xs 0).1) := by
        have hmin : M.IsClassDefinable 3
            (fun ys ↦ ∀ m : M, m.1 ∈ (ys 0).1 → ZFSet.pair m.1 (ys 1).1 ∉ g) :=
          IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
            (isClassDefinable_pairMem_const hM.isTransitiveClass ⟨g, hgM⟩ 0 2).not)
        have hpr : M.IsClassDefinable 3
            (fun ys ↦ (ys 2).1 = ZFSet.pair (ys 1).1 (ys 0).1) :=
          (isClassDefinable_isPair hM.isTransitiveClass).relabel (![1, 0, 2] : Fin 3 → Fin 3)
        have hbody : M.IsClassDefinable 3 (fun ys ↦ (ys 2).1 = ZFSet.pair (ys 1).1 (ys 0).1 ∧
            ZFSet.pair (ys 0).1 (ys 1).1 ∈ g ∧
            ∀ m : M, m.1 ∈ (ys 0).1 → ZFSet.pair m.1 (ys 1).1 ∉ g) :=
          hpr.and ((isClassDefinable_pairMem_const hM.isTransitiveClass ⟨g, hgM⟩ 0 1).and hmin)
        have hexω : M.IsClassDefinable 2
            (fun ys ↦ ∃ n : M, n.1 ∈ ZFSet.omega ∧ (ys 1).1 = ZFSet.pair (ys 0).1 n.1 ∧
              ZFSet.pair n.1 (ys 0).1 ∈ g ∧ ∀ m : M, m.1 ∈ n.1 → ZFSet.pair m.1 (ys 0).1 ∉ g) :=
          IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨ZFSet.omega, hω⟩).and hbody)
        refine IsClassDefinable.congr ?_
          (IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨s, hs⟩).and hexω))
        intro xs; constructor
        · rintro ⟨a, ha, n, hn, hp, hng, hmin_n⟩
          exact ⟨⟨a, hM.isTransitiveClass.mem_of_mem hs ha⟩, ha,
            ⟨n, hM.isTransitiveClass.mem_of_mem hω hn⟩, hn, hp, hng, fun m hm ↦ hmin_n m.1 hm⟩
        · rintro ⟨a, ha, n, hn, hp, hng, hmin_n⟩
          exact ⟨a.1, ha, n.1, hn, hp, hng,
            fun m hm ↦ hmin_n ⟨m, hM.isTransitiveClass.mem_of_mem n.2 hm⟩ hm⟩
      let f : ZFSet.{u} := (s.prod ZFSet.omega).sep Q
      have hfM : f ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
        (hM.isRudimentaryClosed.prod_mem hs hω) (P := Q) hQdef
      have hpair : ∀ a n : ZFSet.{u}, ZFSet.pair a n ∈ f ↔
          a ∈ s ∧ n ∈ ZFSet.omega ∧ ZFSet.pair n a ∈ g ∧ ∀ m ∈ n, ZFSet.pair m a ∉ g := by
        intro a n; simp only [f, Q, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_inj]
        constructor
        · rintro ⟨⟨ha, hn⟩, a', _, n', _, ⟨rfl, rfl⟩, hng, hm⟩; exact ⟨ha, hn, hng, hm⟩
        · rintro ⟨ha, hn, hng, hm⟩; exact ⟨⟨ha, hn⟩, a, ha, n, hn, ⟨rfl, rfl⟩, hng, hm⟩
      refine ⟨f, hfM, ZFSet.isZFInjection_iff.mpr ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩,
        fun a₁ _ a₂ _ n h₁ h₂ ↦ ?_⟩⟩
      · classical
        have hex_k : ∃ k : ℕ, ZFSet.pair (ZFSet.zfNat.{u} k) a ∈ g := by
          obtain ⟨w, hwω, hwg⟩ := hg.2 a ha
          obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hwω; exact ⟨k, hwg⟩
        let k₀ := Nat.find hex_k
        have hk₀ : ZFSet.pair (ZFSet.zfNat.{u} k₀) a ∈ g := Nat.find_spec hex_k
        have hmin₀ : ∀ m ∈ ZFSet.zfNat.{u} k₀, ZFSet.pair m a ∉ g := by
          intro m hm; obtain ⟨i, hi, rfl⟩ := ZFSet.mem_zfNat_iff.mp hm
          exact Nat.find_min hex_k hi
        refine ⟨ZFSet.zfNat.{u} k₀,
          (hpair a _).mpr ⟨ha, ZFSet.zfNat_mem_omega k₀, hk₀, hmin₀⟩, fun n hn ↦ ?_⟩
        obtain ⟨_, hnω, hng, hmin_n⟩ := (hpair a n).mp hn
        obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
        rcases lt_trichotomy k k₀ with hlt | rfl | hgt
        · exact (Nat.find_min hex_k hlt hng).elim
        · rfl
        · exact (hmin_n _ (ZFSet.zfNat_mem_zfNat_iff.mpr hgt) hk₀).elim
      · obtain ⟨_, hnω, h₁g, _⟩ := (hpair a₁ n).mp h₁
        obtain ⟨_, _, h₂g, _⟩ := (hpair a₂ n).mp h₂
        obtain ⟨_, _, hbu⟩ := hg.1.2 n hnω
        exact (hbu a₁ h₁g).trans (hbu a₂ h₂g).symm

/-- Upward monotonicity of relativized Dedekind infinitude under set inclusion `s ⊆ t`. -/
theorem IsDedekindInfiniteIn.mono {M : ZFClass.{u}} {s t : ZFSet.{u}}
    (hst : s ⊆ t) (hs : M.IsDedekindInfiniteIn s) : M.IsDedekindInfiniteIn t := by
  obtain ⟨f, hfM, hf⟩ := hs; rw [ZFSet.isZFInjection_iff] at hf
  refine ⟨f, hfM, ZFSet.isZFInjection_iff.mpr ⟨⟨?_, hf.1.2⟩, hf.2⟩⟩
  intro p hp; obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
  exact ZFSet.pair_mem_prod.mpr ⟨ha, hst hb⟩

/-- Every set `s` that is Dedekind-infinite in `M` contains two distinct elements. -/
theorem IsDedekindInfiniteIn.exists_ne {M : ZFClass.{u}} {s : ZFSet.{u}}
    (h : M.IsDedekindInfiniteIn s) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨f, _, hf⟩ := h; rw [ZFSet.isZFInjection_iff] at hf
  obtain ⟨a, ha, _⟩ := hf.1.2 (ZFSet.zfNat.{u} 0) (ZFSet.zfNat_mem_omega 0)
  obtain ⟨b, hb, _⟩ := hf.1.2 (ZFSet.zfNat.{u} 1) (ZFSet.zfNat_mem_omega 1)
  refine ⟨a, (ZFSet.pair_mem_prod.mp (hf.1.1 ha)).2, b, (ZFSet.pair_mem_prod.mp (hf.1.1 hb)).2,
    fun hab ↦ Nat.zero_ne_one (ZFSet.zfNat_injective
      (hf.2 _ (ZFSet.zfNat_mem_omega 0) _ (ZFSet.zfNat_mem_omega 1) b (hab ▸ ha) hb))⟩

/-- Every set `s` that is Dedekind-infinite in `M` is nonempty. -/
theorem IsDedekindInfiniteIn.nonempty {M : ZFClass.{u}} {s : ZFSet.{u}}
    (h : M.IsDedekindInfiniteIn s) : s ≠ ∅ := by
  rintro rfl; obtain ⟨a, ha, _⟩ := h.exists_ne; exact ZFSet.notMem_empty a ha

/-- No set `s` that is Dedekind-infinite in `M` can be a subsingleton. -/
theorem IsDedekindInfiniteIn.not_subsingleton {M : ZFClass.{u}} {s : ZFSet.{u}}
    (h : M.IsDedekindInfiniteIn s) : ¬ (s : Set ZFSet.{u}).Subsingleton :=
  fun hsub ↦ let ⟨_, ha, _, hb, hab⟩ := h.exists_ne; hab (hsub ha hb)

/-- If an injective sequence `g : ℕ → ZFSet.{u}` into `s` has its graph `ZFSet.mkFnNat g` in `M`,
then `s` is Dedekind-infinite in `M`. -/
theorem isDedekindInfiniteIn_of_mkFnNat_mem {M : ZFClass.{u}} {s : ZFSet.{u}}
    {g : ℕ → ZFSet.{u}} (hgM : ZFSet.mkFnNat g ∈ M) (hgs : ∀ n, g n ∈ s)
    (hinj : Function.Injective g) : M.IsDedekindInfiniteIn s :=
  ⟨ZFSet.mkFnNat g, hgM, ZFSet.isZFInjection_mkFnNat hgs hinj⟩

/-- In any transitive $\mathrm{ZF}$-model `M`, `M.realsOf` is Dedekind-infinite in `M`. -/
theorem isDedekindInfiniteIn_realsOf {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsDedekindInfiniteIn M.realsOf := by
  have hω : ZFSet.omega ∈ M := hM.isRudimentaryClosed.omega_mem
  have hR : M.realsOf ∈ M := realsOf_mem hM
  let P : ZFSet.{u} → Prop := fun p ↦ ∃ n ∈ ZFSet.omega, p = ZFSet.pair n {n}
  have hfdef : M.IsClassDefinable 1 (fun xs ↦ P (xs 0).1) := by
    have hsing : M.IsClassDefinable 3 (fun ys ↦ (ys 0).1 = ({(ys 1).1} : ZFSet.{u})) :=
      IsClassDefinable.congr (fun ys ↦ by simp [ZFSet.ext_iff])
        ((isClassDefinable_isUpair hM.isTransitiveClass).relabel (![1, 1, 0] : Fin 3 → Fin 3))
    have hbody : M.IsClassDefinable 2
        (fun ys ↦ ∃ r : M, r.1 = ({(ys 0).1} : ZFSet.{u}) ∧ (ys 1).1 = ZFSet.pair (ys 0).1 r.1) :=
      IsClassDefinable.ex (hsing.and
        ((isClassDefinable_isPair hM.isTransitiveClass).relabel (![1, 0, 2] : Fin 3 → Fin 3)))
    refine IsClassDefinable.congr ?_
      (IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨ZFSet.omega, hω⟩).and hbody))
    intro xs; constructor
    · rintro ⟨n, hn, hp⟩
      have hnM : n ∈ M := hM.isRudimentaryClosed.mem_of_mem_omega hn
      exact ⟨⟨n, hnM⟩, hn, ⟨{n}, hM.isRudimentaryClosed.singleton_mem hnM⟩, rfl, hp⟩
    · rintro ⟨n, hn, r, hr, hp⟩; exact ⟨n.1, hn, hr ▸ hp⟩
  let f : ZFSet.{u} := (ZFSet.omega.prod M.realsOf).sep P
  have hfM : f ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
    (hM.isRudimentaryClosed.prod_mem hω hR) (P := P) hfdef
  have hsing_mem : ∀ n ∈ ZFSet.omega, ({n} : ZFSet.{u}) ∈ M.realsOf := fun n hn ↦
    mem_realsOf_iff.mpr ⟨fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ hn,
      hM.isRudimentaryClosed.singleton_mem (hM.isRudimentaryClosed.mem_of_mem_omega hn)⟩
  have hpair : ∀ n r : ZFSet.{u}, ZFSet.pair n r ∈ f ↔ n ∈ ZFSet.omega ∧ r = {n} := by
    intro n r; simp only [f, P, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_inj]; constructor
    · rintro ⟨⟨hn, _⟩, n', _, rfl, rfl⟩; exact ⟨hn, rfl⟩
    · rintro ⟨hn, rfl⟩; exact ⟨⟨hn, hsing_mem _ hn⟩, _, hn, rfl, rfl⟩
  refine ⟨f, hfM, ZFSet.isZFInjection_iff.mpr ⟨⟨ZFSet.sep_subset, fun n hn ↦
    ⟨{n}, (hpair n {n}).mpr ⟨hn, rfl⟩, fun r hr ↦ ((hpair n r).mp hr).2⟩⟩,
    fun a₁ _ a₂ _ b h₁ h₂ ↦ ?_⟩⟩
  have heq : ({a₁} : ZFSet.{u}) = {a₂} := ((hpair a₁ b).mp h₁).2.symm.trans ((hpair a₂ b).mp h₂).2
  exact ZFSet.mem_singleton.mp (heq ▸ ZFSet.mem_singleton.mpr rfl)

/-- **Choice-Free Cantor Diagonal Theorem**: in any transitive $\mathrm{ZF}$-model `M`, the set of
reals `M.realsOf` is not countable in `M`. -/
theorem not_isOmegaCountableIn_realsOf {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ¬ M.IsOmegaCountableIn M.realsOf := by
  have hR : M.realsOf ∈ M := realsOf_mem hM
  intro hcnt
  rcases (isOmegaCountableIn_iff_empty_or_exists_isZFSurjection hM hR).mp hcnt with
    hEq | ⟨g, hgM, hg⟩
  · exact ZFSet.notMem_empty ∅ (hEq ▸ empty_mem_realsOf hM.isRudimentaryClosed)
  · rw [ZFSet.isZFSurjection_iff] at hg
    let P : ZFSet.{u} → Prop := fun n ↦ ∀ r ∈ M.realsOf, ZFSet.pair n r ∈ g → n ∉ r
    have hddef : M.IsClassDefinable 1 (fun xs ↦ P (xs 0).1) := by
      refine IsClassDefinable.congr ?_
        (IsClassDefinable.all ((IsClassDefinable.of_mem_const 0 ⟨M.realsOf, hR⟩).imp
          ((isClassDefinable_pairMem_const hM.isTransitiveClass ⟨g, hgM⟩ 1 0).imp
            (IsClassDefinable.of_mem 1 0).not)))
      exact fun _ ↦ ⟨fun h r hr hpr ↦ h r.1 hr hpr,
        fun h r hr hpr ↦ h ⟨r, hM.isTransitiveClass.mem_of_mem hR hr⟩ hr hpr⟩
    let d : ZFSet.{u} := ZFSet.omega.sep P
    have hdM : d ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
      hM.isRudimentaryClosed.omega_mem (P := P) hddef
    have hdR : d ∈ M.realsOf := mem_realsOf_iff.mpr ⟨ZFSet.sep_subset, hdM⟩
    obtain ⟨n, hnω, hnd⟩ := hg.2 d hdR
    obtain ⟨_, _, hbu⟩ := hg.1.2 n hnω
    have hnd_iff : n ∈ d ↔ n ∉ d := by
      refine ⟨fun h ↦ (ZFSet.mem_sep.mp h).2 d hdR hnd, fun hnot ↦ ZFSet.mem_sep.mpr ⟨hnω, ?_⟩⟩
      intro r _ hnr; exact (hbu r hnr).trans (hbu d hnd).symm ▸ hnot
    exact iff_not_self hnd_iff

end ZFClass
