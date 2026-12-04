module

public import PaperLib.GroupTheory.Geometric.SubgroupSeparability
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

/-!
# Profinite Topology on the Integers and Inverse-System Compatibility

Arithmetic cosets, profinite topology, divisibility closure, and `ZMod` inverse-system
compatibility on `ℤ`, together with bridges to `Group.profiniteTopology (Multiplicative ℤ)` and to
the topological ring of profinite integers `Additive TauCeti.zHat`.

1. **Arithmetic cosets and profinite topology on `ℤ`**: `Int.profiniteBasicCoset z k` represents
   the coset `z + kℤ`. A subset `U ⊆ ℤ` satisfies `Int.IsProfiniteOpen U` when every `z ∈ U`
   admits a nonzero modulus `k : ℤ` with `z + kℤ ⊆ U`. Packaging `Int.IsProfiniteOpen` into the
   explicit topology `Int.profiniteTopology : TopologicalSpace ℤ` (kept as a `def` rather than a
   global `TopologicalSpace ℤ` instance so the discrete topology on `ℤ` never collides) recovers
   the pullback of `Group.profiniteTopology (Multiplicative ℤ)` along `Multiplicative.ofAdd`.
2. **Clopen cosets, divisibility closure, and punctured-integer density**: every basic coset
   `z + kℤ` with `k ≠ 0` is both profinite-open and profinite-closed; topological closure in
   `Int.profiniteTopology` coincides with the divisibility closure `Int.profiniteClosure A`;
   singletons and finite subsets of `ℤ` are profinite-closed without being profinite-open; and
   every punctured integer set `Set.univ \ {j₀}` has profinite closure `Set.univ` and is therefore
   not profinite-closed.
3. **Inverse-system compatibility, thread subring, and bridge to `Additive TauCeti.zHat`**:
   positive-moduli compatible residue families `Int.IsProfiniteCompatible` along `ZMod.castHom`
   assemble into the subring `Int.profiniteThreadSubring : Subring (∀ n : ℕ+, ZMod n)`, which is
   topologically and algebraically isomorphic to `Additive TauCeti.zHat.{0}` via
   `Int.zHatRingEquivProfiniteThread` and `Int.zHatHomeomorphProfiniteThread`; the canonical
   diagonal ring homomorphism `Int.profiniteThreadOfIntRingHom : ℤ →+* Int.profiniteThreadSubring`
   (and `Int.profiniteOfIntRingHom`) is injective with dense image in the product subspace topology
   (with explicit finite-modulus simultaneous approximation
   `Int.IsProfiniteCompatible.exists_profiniteOfInt_eq_on_finset`), and `Int.profiniteOfInt`
   detects `Int.profiniteClosure`.

## Main declarations

- `Int.profiniteBasicCoset`, `Int.profiniteBasicCoset_def`, `Int.mem_profiniteBasicCoset_iff`,
  `Int.self_mem_profiniteBasicCoset`, `Int.mem_profiniteBasicCoset_iff_dvd`: arithmetic cosets
  `z + kℤ`.
- `Int.IsProfiniteOpen`, `Int.isProfiniteOpen_def`, `Int.isProfiniteOpen_iff`,
  `Int.isProfiniteOpen_empty`, `Int.isProfiniteOpen_univ`, `Int.IsProfiniteOpen.inter`,
  `Int.isProfiniteOpen_sUnion`: open sets in the profinite topology on `ℤ`.
- `Int.profiniteTopology`, `Int.profiniteTopology_def`, `Int.isOpen_profiniteTopology_iff`,
  `Int.IsProfiniteClosed`, `Int.isProfiniteClosed_def`, `Int.isProfiniteClosed_iff`,
  `Int.isClosed_profiniteTopology_iff`,
  `Int.profiniteTopology_eq_induced_groupProfiniteTopology`: explicit profinite `TopologicalSpace ℤ`
  and identification with the topology induced from `Group.profiniteTopology (Multiplicative ℤ)`.
- `Int.isProfiniteOpen_profiniteBasicCoset`, `Int.isProfiniteClosed_profiniteBasicCoset`,
  `Int.profiniteClosure`, `Int.profiniteClosure_def`, `Int.mem_profiniteClosure_iff`,
  `Int.closure_profiniteTopology_eq_profiniteClosure`, `Int.subset_profiniteClosure`,
  `Int.profiniteClosure_mono`, `Int.profiniteClosure_idem`,
  `Int.profiniteClosure_eq_self_iff_isProfiniteClosed`: clopen cosets and divisibility closure.
- `Int.isProfiniteClosed_singleton`, `Int.IsProfiniteClosed.of_finite`,
  `Int.not_isProfiniteOpen_singleton`, `Int.profiniteClosure_univ_diff_singleton`,
  `Int.not_isProfiniteClosed_univ_diff_singleton`, `Int.exists_isProfiniteOpen_nontrivial`,
  `Int.exists_not_isProfiniteOpen`, `Int.exists_isProfiniteClosed_nontrivial`,
  `Int.exists_not_isProfiniteClosed`: finite closed sets, punctured-integer density, and
  `[Nontrivial]` witnesses.
- `Int.IsProfiniteCompatible`, `Int.isProfiniteCompatible_def`, `Int.isProfiniteCompatible_iff`,
  `Int.profiniteOfInt`, `Int.profiniteOfInt_def`, `Int.profiniteOfInt_apply`,
  `Int.profiniteOfIntRingHom`, `Int.isProfiniteCompatible_profiniteOfInt`,
  `Int.isProfiniteCompatible_zero`, `Int.isProfiniteCompatible_one`,
  `Int.IsProfiniteCompatible.add`, `Int.IsProfiniteCompatible.neg`,
  `Int.IsProfiniteCompatible.sub`, `Int.IsProfiniteCompatible.mul`,
  `Int.not_isProfiniteCompatible_ite`, `Int.exists_isProfiniteCompatible_nontrivial`,
  `Int.exists_not_isProfiniteCompatible`,
  `Int.IsProfiniteCompatible.exists_profiniteOfInt_eq_on_finset`, `Int.profiniteOfInt_injective`,
  `Int.mem_profiniteClosure_iff_exists_profiniteOfInt_eq`: positive-moduli `ZMod` compatibility,
  subring closure, simultaneous congruence approximation, and divisibility-closure detection.
- `Int.profiniteThreadSubring`, `Int.mem_profiniteThreadSubring_iff`,
  `Int.isProfiniteCompatible_iff_mem_profiniteThreadSubring`, `Int.profiniteOfZHat`,
  `Int.isProfiniteCompatible_profiniteOfZHat`, `Int.existsUnique_zHat_toZMod_eq`,
  `Int.isProfiniteCompatible_iff_exists_zHat_toZMod_eq`, `Int.zHat_toZMod_intCast`,
  `Int.zHatRingEquivProfiniteThread`, `Int.continuous_zHatRingEquivProfiniteThread`,
  `Int.continuous_zHatRingEquivProfiniteThread_symm`, `Int.zHatHomeomorphProfiniteThread`,
  `Int.profiniteThreadOfIntRingHom`, `Int.profiniteThreadOfIntRingHom_injective`,
  `Int.denseRange_profiniteThreadOfIntRingHom`: compatible positive-moduli subring, topological
  ring equivalence with `Additive TauCeti.zHat.{0}`, and injective dense integer diagonal ring
  homomorphism.
-/

public section

namespace Int

/-! ### Arithmetic Cosets and Profinite Topology on `ℤ` -/

section Topology

/-- The basic arithmetic coset `z + kℤ = {w : ℤ | ∃ m : ℤ, w = z + k * m}` in `ℤ`. -/
def profiniteBasicCoset (z k : ℤ) : Set ℤ :=
  {w : ℤ | ∃ m : ℤ, w = z + k * m}

/-- Definitional unfolding of `Int.profiniteBasicCoset`. -/
theorem profiniteBasicCoset_def (z k : ℤ) :
    profiniteBasicCoset z k = {w : ℤ | ∃ m : ℤ, w = z + k * m} := by
  rfl

/-- Membership characterization of `Int.profiniteBasicCoset z k`. -/
@[simp, grind =]
theorem mem_profiniteBasicCoset_iff {w z k : ℤ} :
    w ∈ profiniteBasicCoset z k ↔ ∃ m : ℤ, w = z + k * m := by
  rfl

/-- Every integer `z` belongs to its own basic arithmetic coset `z + kℤ`. -/
theorem self_mem_profiniteBasicCoset (z k : ℤ) : z ∈ profiniteBasicCoset z k :=
  ⟨0, by rw [mul_zero, add_zero]⟩

/-- Membership of `w` in `Int.profiniteBasicCoset z k` is equivalent to `k ∣ w - z`. -/
theorem mem_profiniteBasicCoset_iff_dvd {w z k : ℤ} :
    w ∈ profiniteBasicCoset z k ↔ k ∣ w - z :=
  exists_congr fun _ ↦ sub_eq_iff_eq_add'.symm

/-- A subset `U ⊆ ℤ` is open in the profinite topology on `ℤ` if every `z ∈ U` admits a nonzero
modulus `k : ℤ` whose arithmetic coset `z + kℤ` is contained in `U`. -/
def IsProfiniteOpen (U : Set ℤ) : Prop :=
  ∀ z ∈ U, ∃ k : ℤ, k ≠ 0 ∧ ∀ m : ℤ, z + k * m ∈ U

/-- Definitional unfolding of `Int.IsProfiniteOpen`. -/
theorem isProfiniteOpen_def (U : Set ℤ) :
    IsProfiniteOpen U = (∀ z ∈ U, ∃ k : ℤ, k ≠ 0 ∧ ∀ m : ℤ, z + k * m ∈ U) := by
  rfl

/-- Equivalence characterization of `Int.IsProfiniteOpen`. -/
@[simp, grind =]
theorem isProfiniteOpen_iff {U : Set ℤ} :
    IsProfiniteOpen U ↔ ∀ z ∈ U, ∃ k : ℤ, k ≠ 0 ∧ ∀ m : ℤ, z + k * m ∈ U := by
  rfl

/-- The empty subset of `ℤ` is profinite-open. -/
theorem isProfiniteOpen_empty : IsProfiniteOpen ∅ :=
  fun _ hz ↦ False.elim hz

/-- The full set `Set.univ : Set ℤ` is profinite-open. -/
theorem isProfiniteOpen_univ : IsProfiniteOpen Set.univ :=
  fun _ _ ↦ ⟨1, one_ne_zero, fun _ ↦ trivial⟩

/-- Binary intersections of profinite-open subsets of `ℤ` are profinite-open. -/
theorem IsProfiniteOpen.inter {U V : Set ℤ} (hU : IsProfiniteOpen U) (hV : IsProfiniteOpen V) :
    IsProfiniteOpen (U ∩ V) := by
  intro z hz
  obtain ⟨k₁, hk₁, hm₁⟩ := hU z hz.1
  obtain ⟨k₂, hk₂, hm₂⟩ := hV z hz.2
  refine ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, fun m ↦ ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    exact hm₁ (k₂ * m)
  · rw [mul_comm k₁ k₂, mul_assoc]
    exact hm₂ (k₁ * m)

/-- Arbitrary unions of profinite-open subsets of `ℤ` are profinite-open. -/
theorem isProfiniteOpen_sUnion {S : Set (Set ℤ)} (hS : ∀ t ∈ S, IsProfiniteOpen t) :
    IsProfiniteOpen (⋃₀ S) := by
  rintro z ⟨U, hUS, hzU⟩
  obtain ⟨k, hk, hm⟩ := hS U hUS z hzU
  exact ⟨k, hk, fun m ↦ ⟨U, hUS, hm m⟩⟩

/-- The profinite topology on `ℤ`, whose open sets are characterized by `Int.IsProfiniteOpen`.
Kept as an explicit definition rather than a global `TopologicalSpace ℤ` instance so the discrete
topology on `ℤ` never collides with it. -/
@[instance_reducible]
def profiniteTopology : TopologicalSpace ℤ where
  IsOpen := IsProfiniteOpen
  isOpen_univ := isProfiniteOpen_univ
  isOpen_inter := fun _ _ h₁ h₂ ↦ h₁.inter h₂
  isOpen_sUnion := fun _ hS ↦ isProfiniteOpen_sUnion hS

/-- Definitional unfolding of `Int.profiniteTopology`. -/
theorem profiniteTopology_def :
    profiniteTopology =
      { IsOpen := IsProfiniteOpen
        isOpen_univ := isProfiniteOpen_univ
        isOpen_inter := fun _ _ h₁ h₂ ↦ h₁.inter h₂
        isOpen_sUnion := fun _ hS ↦ isProfiniteOpen_sUnion hS } := by
  rfl

/-- A subset `U ⊆ ℤ` is open in `Int.profiniteTopology` if and only if `Int.IsProfiniteOpen U`
holds. -/
theorem isOpen_profiniteTopology_iff {U : Set ℤ} :
    @IsOpen ℤ profiniteTopology U ↔ IsProfiniteOpen U := by
  rfl

/-- A subset `A ⊆ ℤ` is closed in the profinite topology on `ℤ` if its complement `Aᶜ` is
profinite-open. -/
def IsProfiniteClosed (A : Set ℤ) : Prop :=
  IsProfiniteOpen Aᶜ

/-- Definitional unfolding of `Int.IsProfiniteClosed`. -/
theorem isProfiniteClosed_def (A : Set ℤ) :
    IsProfiniteClosed A = IsProfiniteOpen Aᶜ := by
  rfl

/-- Equivalence characterization of `Int.IsProfiniteClosed`. -/
@[simp, grind =]
theorem isProfiniteClosed_iff {A : Set ℤ} :
    IsProfiniteClosed A ↔ IsProfiniteOpen Aᶜ := by
  rfl

/-- A subset `A ⊆ ℤ` is closed in `Int.profiniteTopology` if and only if `Int.IsProfiniteClosed A`
holds. -/
theorem isClosed_profiniteTopology_iff {A : Set ℤ} :
    @IsClosed ℤ profiniteTopology A ↔ IsProfiniteClosed A := by
  let _ : TopologicalSpace ℤ := profiniteTopology
  exact isOpen_compl_iff.symm

/-- `Int.profiniteTopology` coincides with the topology on `ℤ` induced from
`Group.profiniteTopology (Multiplicative ℤ)` along `Multiplicative.ofAdd`. -/
theorem profiniteTopology_eq_induced_groupProfiniteTopology :
    Int.profiniteTopology =
      TopologicalSpace.induced Multiplicative.ofAdd
        (Group.profiniteTopology (Multiplicative ℤ)) := by
  rw [TopologicalSpace.ext_iff]
  intro s
  change IsProfiniteOpen s ↔
    ∃ t : Set (Multiplicative ℤ),
      @IsOpen (Multiplicative ℤ) (Group.profiniteTopology (Multiplicative ℤ)) t ∧
        Multiplicative.ofAdd ⁻¹' t = s
  constructor
  · intro hs
    refine ⟨Multiplicative.toAdd ⁻¹' s, ?_, rfl⟩
    rw [Group.isOpen_profiniteTopology_iff]
    intro x hx
    obtain ⟨k, hk, hm⟩ := hs (Multiplicative.toAdd x) hx
    let d : ℕ := k.natAbs
    have : NeZero d := ⟨Int.natAbs_ne_zero.mpr hk⟩
    let φ : Multiplicative ℤ →* Multiplicative (ZMod d) :=
      AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod d))
    have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
    refine ⟨.ofSubgroup φ.ker, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hhy : φ y = 1 := hy
    have hcast : ((Multiplicative.toAdd y : ℤ) : ZMod d) = 0 :=
      congrArg Multiplicative.toAdd hhy
    obtain ⟨m, hm_eq⟩ := Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hcast)
    change Multiplicative.toAdd x + Multiplicative.toAdd y ∈ s
    rw [hm_eq]
    exact hm m
  · rintro ⟨t, ht, rfl⟩ z hz
    rw [Group.isOpen_profiniteTopology_iff] at ht
    obtain ⟨N, hN⟩ := ht (Multiplicative.ofAdd z) hz
    let d : ℕ := N.toSubgroup.index
    refine ⟨(d : ℤ), Nat.cast_ne_zero.mpr N.toSubgroup.index_ne_zero, fun m ↦ ?_⟩
    have h1 : Multiplicative.ofAdd (1 : ℤ) ^ d ∈ N.toSubgroup :=
      N.toSubgroup.pow_index_mem (Multiplicative.ofAdd 1)
    have hm_mem : (Multiplicative.ofAdd (1 : ℤ) ^ d) ^ m ∈ N.toSubgroup :=
      N.toSubgroup.zpow_mem h1 m
    have hdm : Multiplicative.ofAdd ((d : ℤ) * m) ∈ (N : Set (Multiplicative ℤ)) := by
      have heq : (Multiplicative.ofAdd (1 : ℤ) ^ d) ^ m =
          Multiplicative.ofAdd ((d : ℤ) * m) := by
        rw [← ofAdd_nsmul, nsmul_one, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]
      rwa [← heq]
    exact hN ⟨Multiplicative.ofAdd ((d : ℤ) * m), hdm, (ofAdd_add z ((d : ℤ) * m)).symm⟩

end Topology

/-! ### Clopen Cosets, Divisibility Closure, and Punctured-Integer Density -/

section Closure

/-- Every basic arithmetic coset `z + kℤ` with `k ≠ 0` is profinite-open. -/
theorem isProfiniteOpen_profiniteBasicCoset (z : ℤ) {k : ℤ} (hk : k ≠ 0) :
    IsProfiniteOpen (profiniteBasicCoset z k) := by
  rintro w ⟨m₀, rfl⟩
  exact ⟨k, hk, fun m ↦ ⟨m₀ + m, by ring⟩⟩

/-- Every basic arithmetic coset `z + kℤ` with `k ≠ 0` is profinite-closed. -/
theorem isProfiniteClosed_profiniteBasicCoset (z : ℤ) {k : ℤ} (hk : k ≠ 0) :
    IsProfiniteClosed (profiniteBasicCoset z k) := by
  intro w hw
  refine ⟨k, hk, fun m ⟨m₀, hm₀⟩ ↦ hw ⟨m₀ - m, ?_⟩⟩
  linear_combination hm₀

/-- The profinite divisibility closure of `A ⊆ ℤ`, consisting of all `z : ℤ` that are congruent
modulo every positive `k : ℕ` to some element of `A`. -/
def profiniteClosure (A : Set ℤ) : Set ℤ :=
  {z : ℤ | ∀ k : ℕ, 0 < k → ∃ a ∈ A, (k : ℤ) ∣ z - a}

/-- Definitional unfolding of `Int.profiniteClosure`. -/
theorem profiniteClosure_def (A : Set ℤ) :
    profiniteClosure A = {z : ℤ | ∀ k : ℕ, 0 < k → ∃ a ∈ A, (k : ℤ) ∣ z - a} := by
  rfl

/-- Membership characterization of `Int.profiniteClosure A`. -/
@[simp, grind =]
theorem mem_profiniteClosure_iff {z : ℤ} {A : Set ℤ} :
    z ∈ profiniteClosure A ↔ ∀ k : ℕ, 0 < k → ∃ a ∈ A, (k : ℤ) ∣ z - a := by
  rfl

/-- Topological closure in `Int.profiniteTopology` coincides with the divisibility closure
`Int.profiniteClosure`. -/
theorem closure_profiniteTopology_eq_profiniteClosure (A : Set ℤ) :
    @closure ℤ Int.profiniteTopology A = profiniteClosure A := by
  let _ : TopologicalSpace ℤ := profiniteTopology
  ext z
  rw [mem_closure_iff, mem_profiniteClosure_iff]
  constructor
  · intro hz k hk
    have hk0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    obtain ⟨a, ⟨m, hm⟩, haA⟩ :=
      hz (profiniteBasicCoset z (k : ℤ))
        (isProfiniteOpen_profiniteBasicCoset z hk0)
        (self_mem_profiniteBasicCoset z (k : ℤ))
    exact ⟨a, haA, ⟨-m, by linear_combination -hm⟩⟩
  · intro hz o ho hzo
    obtain ⟨k, hk, hm⟩ := ho z hzo
    obtain ⟨a, haA, hdvd⟩ := hz k.natAbs (Int.natAbs_pos.mpr hk)
    obtain ⟨m, hm_eq⟩ := Int.natAbs_dvd.mp hdvd
    have ha_eq : a = z + k * (-m) := by linear_combination -hm_eq
    exact ⟨a, ha_eq ▸ hm (-m), haA⟩

/-- Every subset `A ⊆ ℤ` is contained in its profinite closure `Int.profiniteClosure A`. -/
theorem subset_profiniteClosure (A : Set ℤ) : A ⊆ profiniteClosure A :=
  fun a ha _ _ ↦ ⟨a, ha, by rw [sub_self]; exact dvd_zero _⟩

/-- `Int.profiniteClosure` is monotone with respect to subset inclusion. -/
theorem profiniteClosure_mono {A B : Set ℤ} (hAB : A ⊆ B) :
    profiniteClosure A ⊆ profiniteClosure B :=
  fun _ hz k hk ↦ let ⟨a, ha, hdvd⟩ := hz k hk; ⟨a, hAB ha, hdvd⟩

/-- `Int.profiniteClosure` is idempotent. -/
@[simp, grind =]
theorem profiniteClosure_idem (A : Set ℤ) :
    profiniteClosure (profiniteClosure A) = profiniteClosure A := by
  simp only [← closure_profiniteTopology_eq_profiniteClosure]
  exact @closure_closure ℤ profiniteTopology A

/-- A subset `A ⊆ ℤ` equals its profinite closure if and only if `A` is profinite-closed. -/
theorem profiniteClosure_eq_self_iff_isProfiniteClosed {A : Set ℤ} :
    profiniteClosure A = A ↔ IsProfiniteClosed A := by
  rw [← closure_profiniteTopology_eq_profiniteClosure, ← isClosed_profiniteTopology_iff]
  exact @closure_eq_iff_isClosed ℤ profiniteTopology A

/-- Every singleton `{a}` in `ℤ` is profinite-closed. -/
theorem isProfiniteClosed_singleton (a : ℤ) : IsProfiniteClosed {a} := by
  intro z hz
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
  refine ⟨2 * (z - a), mul_ne_zero two_ne_zero hza, fun m hm ↦ ?_⟩
  have hma : z + 2 * (z - a) * m = a := hm
  have h0 : (z - a) * (2 * m + 1) = 0 := by linear_combination hma
  rcases mul_eq_zero.mp h0 with h | h
  · exact hza h
  · omega

/-- Every finite subset of `ℤ` is profinite-closed. -/
theorem IsProfiniteClosed.of_finite {F : Set ℤ} (hF : F.Finite) : IsProfiniteClosed F := by
  let _ : TopologicalSpace ℤ := profiniteTopology
  have : T1Space ℤ := ⟨fun a ↦ isClosed_profiniteTopology_iff.mpr (isProfiniteClosed_singleton a)⟩
  exact isClosed_profiniteTopology_iff.mp hF.isClosed

/-- No singleton `{j₀}` in `ℤ` is profinite-open. -/
theorem not_isProfiniteOpen_singleton (j₀ : ℤ) : ¬ IsProfiniteOpen {j₀} := by
  intro h
  obtain ⟨k, hk, hm⟩ := h j₀ rfl
  have hk1 : j₀ + k * 1 = j₀ := hm 1
  exact hk (by omega)

/-- Removing a single integer `j₀` leaves a subset `Set.univ \ {j₀}` that is dense in the
profinite topology on `ℤ`. -/
theorem profiniteClosure_univ_diff_singleton (j₀ : ℤ) :
    profiniteClosure (Set.univ \ {j₀}) = Set.univ := by
  ext z
  simp only [mem_profiniteClosure_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
    true_and, iff_true]
  intro k hk
  by_cases hz : z = j₀
  · subst hz
    exact ⟨z + (k : ℤ), by omega, ⟨-1, by ring⟩⟩
  · exact ⟨z, hz, by rw [sub_self]; exact dvd_zero _⟩

/-- No punctured integer set `Set.univ \ {j₀}` is profinite-closed. -/
theorem not_isProfiniteClosed_univ_diff_singleton (j₀ : ℤ) :
    ¬ IsProfiniteClosed (Set.univ \ {j₀}) := by
  intro h
  have heq := profiniteClosure_eq_self_iff_isProfiniteClosed.mpr h
  rw [profiniteClosure_univ_diff_singleton] at heq
  have hj : j₀ ∈ (Set.univ : Set ℤ) := trivial
  rw [heq] at hj
  exact hj.2 rfl

/-- Non-vacuity positive witness: `2ℤ = Int.profiniteBasicCoset 0 2` is a nonempty proper
profinite-open subset of the nontrivial carrier `ℤ`. -/
theorem exists_isProfiniteOpen_nontrivial :
    ∃ U : Set ℤ, U.Nonempty ∧ U ≠ Set.univ ∧ IsProfiniteOpen U := by
  refine ⟨profiniteBasicCoset 0 2, ⟨0, self_mem_profiniteBasicCoset 0 2⟩, ?_,
    isProfiniteOpen_profiniteBasicCoset 0 two_ne_zero⟩
  intro huniv
  have h1 : (1 : ℤ) ∈ profiniteBasicCoset 0 2 := huniv ▸ trivial
  obtain ⟨m, hm⟩ := h1
  omega

/-- Non-tautology negative witness: `{0}` is not profinite-open in `ℤ`. -/
theorem exists_not_isProfiniteOpen : ∃ U : Set ℤ, ¬ IsProfiniteOpen U :=
  ⟨{0}, not_isProfiniteOpen_singleton 0⟩

/-- Non-vacuity positive witness: `{0}` is a nonempty proper profinite-closed subset of `ℤ`. -/
theorem exists_isProfiniteClosed_nontrivial :
    ∃ A : Set ℤ, A.Nonempty ∧ A ≠ Set.univ ∧ IsProfiniteClosed A := by
  refine ⟨{0}, ⟨0, rfl⟩, ?_, isProfiniteClosed_singleton 0⟩
  intro huniv
  have h1 : (1 : ℤ) ∈ ({0} : Set ℤ) := huniv ▸ trivial
  exact one_ne_zero h1

/-- Non-tautology negative witness: `Set.univ \ {0}` is not profinite-closed in `ℤ`. -/
theorem exists_not_isProfiniteClosed : ∃ A : Set ℤ, ¬ IsProfiniteClosed A :=
  ⟨Set.univ \ {0}, not_isProfiniteClosed_univ_diff_singleton 0⟩

end Closure

/-! ### Inverse-System Compatibility and Bridge to `Additive TauCeti.zHat` -/

section InverseSystem

/-- A family `x : ∀ k : ℕ, ZMod k` is inverse-system compatible across positive moduli whenever
`0 < m`, `0 < n`, and `m ∣ n` imply `ZMod.castHom h (ZMod m) (x n) = x m`. Restricting to positive
moduli avoids the infinite level `ZMod 0 = ℤ` (`m ∣ 0` for all `m`). -/
def IsProfiniteCompatible (x : ∀ k : ℕ, ZMod k) : Prop :=
  ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → (h : m ∣ n) → ZMod.castHom h (ZMod m) (x n) = x m

/-- Definitional unfolding of `Int.IsProfiniteCompatible`. -/
theorem isProfiniteCompatible_def (x : ∀ k : ℕ, ZMod k) :
    IsProfiniteCompatible x =
      ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → (h : m ∣ n) → ZMod.castHom h (ZMod m) (x n) = x m := by
  rfl

/-- Equivalence characterization of `Int.IsProfiniteCompatible`. -/
@[simp, grind =]
theorem isProfiniteCompatible_iff {x : ∀ k : ℕ, ZMod k} :
    IsProfiniteCompatible x ↔
      ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → (h : m ∣ n) → ZMod.castHom h (ZMod m) (x n) = x m := by
  rfl

/-- The canonical family of modular residues `(z : ZMod k)` associated to an integer `z : ℤ`. -/
def profiniteOfInt (z : ℤ) (k : ℕ) : ZMod k :=
  (z : ZMod k)

/-- Definitional unfolding of `Int.profiniteOfInt`. -/
theorem profiniteOfInt_def (z : ℤ) :
    profiniteOfInt z = fun k : ℕ ↦ (z : ZMod k) := by
  rfl

/-- Evaluating `Int.profiniteOfInt z` at modulus `k` gives `(z : ZMod k)`. -/
@[simp, grind =]
theorem profiniteOfInt_apply (z : ℤ) (k : ℕ) :
    profiniteOfInt z k = (z : ZMod k) := by
  rfl

/-- `Int.profiniteOfInt` bundled as the diagonal ring homomorphism `ℤ →+* ∀ k : ℕ, ZMod k`. -/
def profiniteOfIntRingHom : ℤ →+* ∀ k : ℕ, ZMod k :=
  RingHom.pi fun k : ℕ ↦ Int.castRingHom (ZMod k)

/-- Definitional unfolding of `Int.profiniteOfIntRingHom`. -/
theorem profiniteOfIntRingHom_def :
    profiniteOfIntRingHom = RingHom.pi fun k : ℕ ↦ Int.castRingHom (ZMod k) := by
  rfl

/-- Applying `Int.profiniteOfIntRingHom` to `z : ℤ` yields `Int.profiniteOfInt z`. -/
theorem profiniteOfIntRingHom_apply (z : ℤ) :
    profiniteOfIntRingHom z = profiniteOfInt z := by
  rfl

/-- Every integer `z : ℤ` induces a compatible residue family `Int.profiniteOfInt z`. -/
theorem isProfiniteCompatible_profiniteOfInt (z : ℤ) :
    IsProfiniteCompatible (profiniteOfInt z) :=
  fun _ _ _ _ h ↦ map_intCast (ZMod.castHom h _) z

/-- The zero family `0 : ∀ k : ℕ, ZMod k` is compatible. -/
theorem isProfiniteCompatible_zero : IsProfiniteCompatible 0 :=
  fun _ _ _ _ h ↦ map_zero (ZMod.castHom h _)

/-- The unit family `1 : ∀ k : ℕ, ZMod k` is compatible. -/
theorem isProfiniteCompatible_one : IsProfiniteCompatible 1 :=
  fun _ _ _ _ h ↦ map_one (ZMod.castHom h _)

/-- Pointwise addition preserves `Int.IsProfiniteCompatible`. -/
theorem IsProfiniteCompatible.add {x y : ∀ k : ℕ, ZMod k}
    (hx : IsProfiniteCompatible x) (hy : IsProfiniteCompatible y) :
    IsProfiniteCompatible (x + y) :=
  fun m n hm hn h ↦ by
    change ZMod.castHom h (ZMod m) (x n + y n) = x m + y m
    rw [map_add, hx hm hn h, hy hm hn h]

/-- Pointwise negation preserves `Int.IsProfiniteCompatible`. -/
theorem IsProfiniteCompatible.neg {x : ∀ k : ℕ, ZMod k} (hx : IsProfiniteCompatible x) :
    IsProfiniteCompatible (-x) :=
  fun m n hm hn h ↦ by
    change ZMod.castHom h (ZMod m) (-x n) = -x m
    rw [map_neg, hx hm hn h]

/-- Pointwise subtraction preserves `Int.IsProfiniteCompatible`. -/
theorem IsProfiniteCompatible.sub {x y : ∀ k : ℕ, ZMod k}
    (hx : IsProfiniteCompatible x) (hy : IsProfiniteCompatible y) :
    IsProfiniteCompatible (x - y) :=
  fun m n hm hn h ↦ by
    change ZMod.castHom h (ZMod m) (x n - y n) = x m - y m
    rw [map_sub, hx hm hn h, hy hm hn h]

/-- Pointwise multiplication preserves `Int.IsProfiniteCompatible`. -/
theorem IsProfiniteCompatible.mul {x y : ∀ k : ℕ, ZMod k}
    (hx : IsProfiniteCompatible x) (hy : IsProfiniteCompatible y) :
    IsProfiniteCompatible (x * y) :=
  fun m n hm hn h ↦ by
    change ZMod.castHom h (ZMod m) (x n * y n) = x m * y m
    rw [map_mul, hx hm hn h, hy hm hn h]

/-- Non-tautology negative witness: the indicator residue family taking `(1 : ZMod 2)` at `k = 2`
and `0` elsewhere is not compatible along `2 ∣ 4`. -/
theorem not_isProfiniteCompatible_ite :
    ¬ IsProfiniteCompatible (fun k : ℕ ↦ if k = 2 then (1 : ZMod k) else 0) := by
  intro h
  have hdvd : 2 ∣ 4 := ⟨2, rfl⟩
  have h24 := h (by decide : 0 < 2) (by decide : 0 < 4) hdvd
  have h4 : (if (4 : ℕ) = 2 then (1 : ZMod 4) else 0) = 0 := by decide
  have h2 : (if (2 : ℕ) = 2 then (1 : ZMod 2) else 0) = 1 := by decide
  dsimp only at h24
  rw [h4, h2, map_zero] at h24
  exact zero_ne_one h24

/-- Non-vacuity positive witness: `1 : ∀ k : ℕ, ZMod k` is a nonzero compatible residue family. -/
theorem exists_isProfiniteCompatible_nontrivial :
    ∃ x : ∀ k : ℕ, ZMod k, x ≠ 0 ∧ IsProfiniteCompatible x := by
  refine ⟨1, fun h0 ↦ ?_, isProfiniteCompatible_one⟩
  exact one_ne_zero (congrFun h0 2 : (1 : ZMod 2) = 0)

/-- Non-tautology negative witness: there exists a residue family violating
`Int.IsProfiniteCompatible`. -/
theorem exists_not_isProfiniteCompatible :
    ∃ x : ∀ k : ℕ, ZMod k, ¬ IsProfiniteCompatible x :=
  ⟨fun k : ℕ ↦ if k = 2 then (1 : ZMod k) else 0, not_isProfiniteCompatible_ite⟩

/-- Simultaneous finite-modulus approximation: for any compatible thread `x` and finite set `S` of
positive moduli, some integer `z : ℤ` matches `x` modulo every `k ∈ S` (realized modulo
`∏ k ∈ S, k ≥ 1`). -/
theorem IsProfiniteCompatible.exists_profiniteOfInt_eq_on_finset
    {x : ∀ k : ℕ, ZMod k} (hx : IsProfiniteCompatible x)
    (S : Finset ℕ) (hS : ∀ k ∈ S, 0 < k) :
    ∃ z : ℤ, ∀ k ∈ S, profiniteOfInt z k = x k := by
  let N : ℕ := ∏ k ∈ S, k
  have hN : 0 < N := Finset.prod_pos hS
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  refine ⟨((x N).val : ℤ), fun k hk ↦ ?_⟩
  have hdvd : k ∣ N := Finset.dvd_prod_of_mem _ hk
  rw [profiniteOfInt_apply, ← hx (hS k hk) hN hdvd, ← map_intCast (ZMod.castHom hdvd (ZMod k)),
    Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Two integers with the same modular reductions across `ZMod k` are equal. -/
theorem profiniteOfInt_injective : Function.Injective profiniteOfInt := by
  intro z₁ z₂ h
  by_contra hne
  let k : ℕ := (z₁ - z₂).natAbs + 1
  have hk : profiniteOfInt z₂ k = profiniteOfInt z₁ k := (congrFun h k).symm
  rw [profiniteOfInt_apply, profiniteOfInt_apply, ZMod.intCast_eq_intCast_iff_dvd_sub] at hk
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
    (Int.natCast_dvd.mp hk)
  omega

/-- Membership of `z` in `Int.profiniteClosure A` is equivalent to the existence, at every positive
modulus `k : ℕ`, of an element `a ∈ A` sharing the residue `Int.profiniteOfInt a k =
Int.profiniteOfInt z k`. -/
theorem mem_profiniteClosure_iff_exists_profiniteOfInt_eq {z : ℤ} {A : Set ℤ} :
    z ∈ profiniteClosure A ↔
      ∀ k : ℕ, 0 < k → ∃ a ∈ A, profiniteOfInt a k = profiniteOfInt z k := by
  rw [mem_profiniteClosure_iff]
  refine forall₂_congr fun k _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  rw [profiniteOfInt_apply, profiniteOfInt_apply, ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- The subring of inverse-system compatible positive-moduli threads in `∀ n : ℕ+, ZMod n`,
realizing the profinite completion `lim_{← n ≥ 1} ℤ/nℤ`. -/
def profiniteThreadSubring : Subring (∀ n : ℕ+, ZMod n) where
  carrier := {x | ∀ ⦃m n : ℕ+⦄ (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (x n) = x m}
  mul_mem' hx hy m n h := by
    change ZMod.castHom h (ZMod m) (_ * _) = _ * _
    rw [map_mul, hx h, hy h]
  one_mem' _ _ h := map_one (ZMod.castHom h _)
  add_mem' hx hy m n h := by
    change ZMod.castHom h (ZMod m) (_ + _) = _ + _
    rw [map_add, hx h, hy h]
  zero_mem' _ _ h := map_zero (ZMod.castHom h _)
  neg_mem' hx m n h := by
    change ZMod.castHom h (ZMod m) (-_) = -_
    rw [map_neg, hx h]

/-- Membership characterization of `Int.profiniteThreadSubring`. -/
@[simp, grind =]
theorem mem_profiniteThreadSubring_iff {x : ∀ n : ℕ+, ZMod n} :
    x ∈ profiniteThreadSubring ↔
      ∀ ⦃m n : ℕ+⦄ (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (x n) = x m := by
  rfl

/-- A family `x : ∀ k : ℕ, ZMod k` satisfies `Int.IsProfiniteCompatible` if and only if its
restriction to positive moduli belongs to `Int.profiniteThreadSubring`. -/
theorem isProfiniteCompatible_iff_mem_profiniteThreadSubring {x : ∀ k : ℕ, ZMod k} :
    IsProfiniteCompatible x ↔ (fun n : ℕ+ ↦ x n) ∈ profiniteThreadSubring :=
  ⟨fun hx m n h ↦ hx m.pos n.pos h, fun hx m n hm hn h ↦ hx (m := ⟨m, hm⟩) (n := ⟨n, hn⟩) h⟩

/-- The `ℕ`-indexed residue family attached to a profinite integer `a : Additive TauCeti.zHat.{0}`,
equal to `TauCeti.zHat.toZMod ⟨k, hk⟩ a` at positive moduli `0 < k` and `0` at `k = 0`. -/
noncomputable def profiniteOfZHat (a : Additive TauCeti.zHat.{0}) (k : ℕ) : ZMod k :=
  if hk : 0 < k then TauCeti.zHat.toZMod (⟨k, hk⟩ : ℕ+) a else 0

/-- Definitional unfolding of `Int.profiniteOfZHat`. -/
theorem profiniteOfZHat_def (a : Additive TauCeti.zHat.{0}) :
    profiniteOfZHat a =
      fun k : ℕ ↦ if hk : 0 < k then TauCeti.zHat.toZMod (⟨k, hk⟩ : ℕ+) a else 0 := by
  rfl

/-- Evaluating `Int.profiniteOfZHat a` at a positive modulus `n : ℕ+` yields
`TauCeti.zHat.toZMod n a`. -/
@[simp, grind =]
theorem profiniteOfZHat_coe_pnat (a : Additive TauCeti.zHat.{0}) (n : ℕ+) :
    profiniteOfZHat a n = TauCeti.zHat.toZMod n a := by
  cases n with | mk k hk => simp [profiniteOfZHat, hk]; rfl

/-- Evaluating `Int.profiniteOfZHat a` at modulus `0` yields `0`. -/
@[simp, grind =]
theorem profiniteOfZHat_zero (a : Additive TauCeti.zHat.{0}) :
    profiniteOfZHat a 0 = 0 := by
  simp [profiniteOfZHat]

/-- Every profinite integer `a : Additive TauCeti.zHat.{0}` induces a compatible residue family
`Int.profiniteOfZHat a`. -/
theorem isProfiniteCompatible_profiniteOfZHat (a : Additive TauCeti.zHat.{0}) :
    IsProfiniteCompatible (profiniteOfZHat a) := by
  rw [isProfiniteCompatible_iff_mem_profiniteThreadSubring, mem_profiniteThreadSubring_iff]
  intro m n h
  rw [profiniteOfZHat_coe_pnat, profiniteOfZHat_coe_pnat, ZMod.castHom_apply]
  exact TauCeti.zHat.cast_toZMod h a

/-- Every compatible residue family `x : ∀ k : ℕ, ZMod k` is realized across all positive moduli
`n : ℕ+` by a unique profinite integer `a : Additive TauCeti.zHat.{0}`. -/
theorem existsUnique_zHat_toZMod_eq {x : ∀ k : ℕ, ZMod k} (hx : IsProfiniteCompatible x) :
    ∃! a : Additive TauCeti.zHat.{0}, ∀ n : ℕ+, TauCeti.zHat.toZMod n a = x n :=
  TauCeti.zHat.existsUnique_forall_toZMod_eq.{0} (fun n : ℕ+ ↦ x n) fun m n h ↦
    hx m.pos n.pos h

/-- A family `x : ∀ k : ℕ, ZMod k` is inverse-system compatible across positive moduli if and only
if its positive-moduli coordinates arise via `TauCeti.zHat.toZMod` from some profinite integer
`a : Additive TauCeti.zHat.{0}`. -/
theorem isProfiniteCompatible_iff_exists_zHat_toZMod_eq {x : ∀ k : ℕ, ZMod k} :
    IsProfiniteCompatible x ↔
      ∃ a : Additive TauCeti.zHat.{0}, ∀ n : ℕ+, TauCeti.zHat.toZMod n a = x n := by
  rw [isProfiniteCompatible_iff_mem_profiniteThreadSubring, mem_profiniteThreadSubring_iff]
  refine ⟨fun hx ↦ (TauCeti.zHat.existsUnique_forall_toZMod_eq.{0} _ fun _ _ h ↦ hx h).exists, ?_⟩
  rintro ⟨a, ha⟩ m n h
  rw [← ha n, ← ha m, ZMod.castHom_apply]
  exact TauCeti.zHat.cast_toZMod h a

/-- Reducing the canonical cast of `z : ℤ` in `Additive TauCeti.zHat.{0}` modulo `n : ℕ+` recovers
`Int.profiniteOfInt z n`. -/
theorem zHat_toZMod_intCast (z : ℤ) (n : ℕ+) :
    TauCeti.zHat.toZMod n (z : Additive TauCeti.zHat.{0}) = profiniteOfInt z n := by
  rw [map_intCast, profiniteOfInt_apply]

/-- Ring isomorphism between `Additive TauCeti.zHat.{0}` and the subring
`Int.profiniteThreadSubring` of compatible positive-moduli residue threads. -/
noncomputable def zHatRingEquivProfiniteThread :
    Additive TauCeti.zHat.{0} ≃+* profiniteThreadSubring :=
  RingEquiv.ofBijective
    ((RingHom.pi fun n : ℕ+ ↦ TauCeti.zHat.toZMod n).codRestrict profiniteThreadSubring
      fun a _ _ h ↦ TauCeti.zHat.cast_toZMod h a)
    ⟨fun _ _ hab ↦ TauCeti.zHat.ext_of_toZMod fun n ↦ congrFun (congrArg Subtype.val hab) n,
      fun ⟨x, hx⟩ ↦
        let ⟨a, ha, _⟩ := TauCeti.zHat.existsUnique_forall_toZMod_eq.{0} x fun _ _ h ↦ hx h
        ⟨a, Subtype.ext (funext ha)⟩⟩

/-- Coordinate formula for `Int.zHatRingEquivProfiniteThread` at a positive modulus `n : ℕ+`. -/
@[simp, grind =]
theorem zHatRingEquivProfiniteThread_apply_coe (a : Additive TauCeti.zHat.{0}) (n : ℕ+) :
    (zHatRingEquivProfiniteThread a : ∀ n : ℕ+, ZMod n) n = TauCeti.zHat.toZMod n a := by
  rfl

/-- Reducing `Int.zHatRingEquivProfiniteThread.symm x` modulo `n : ℕ+` recovers the `n`-th
coordinate of `x`. -/
@[simp, grind =]
theorem toZMod_zHatRingEquivProfiniteThread_symm (x : profiniteThreadSubring) (n : ℕ+) :
    TauCeti.zHat.toZMod n (zHatRingEquivProfiniteThread.symm x) =
      (x : ∀ n : ℕ+, ZMod n) n := by
  rw [← zHatRingEquivProfiniteThread_apply_coe, RingEquiv.apply_symm_apply]

/-- Continuity of `Int.zHatRingEquivProfiniteThread` for the subspace topology inherited from the
product topology on `∀ n : ℕ+, ZMod n`. -/
theorem continuous_zHatRingEquivProfiniteThread : Continuous zHatRingEquivProfiniteThread :=
  continuous_induced_rng.mpr (continuous_pi fun n ↦ TauCeti.zHat.continuous_toZMod n)

/-- Continuity of the inverse `Int.zHatRingEquivProfiniteThread.symm` from the product subspace
topology on `Int.profiniteThreadSubring` to `Additive TauCeti.zHat.{0}`. -/
theorem continuous_zHatRingEquivProfiniteThread_symm :
    Continuous zHatRingEquivProfiniteThread.symm :=
  TauCeti.zHat.continuous_iff_forall_continuous_toZMod.mpr fun n ↦
    ((continuous_apply n).comp continuous_subtype_val).congr fun x ↦
      (toZMod_zHatRingEquivProfiniteThread_symm x n).symm

/-- Homeomorphism between `Additive TauCeti.zHat.{0}` and `Int.profiniteThreadSubring` equipped with
the subspace topology of `∀ n : ℕ+, ZMod n`. -/
noncomputable def zHatHomeomorphProfiniteThread :
    Additive TauCeti.zHat.{0} ≃ₜ profiniteThreadSubring where
  toEquiv := zHatRingEquivProfiniteThread.toEquiv
  continuous_toFun := continuous_zHatRingEquivProfiniteThread
  continuous_invFun := continuous_zHatRingEquivProfiniteThread_symm

/-- Underlying function of `Int.zHatHomeomorphProfiniteThread`. -/
@[simp, grind =]
theorem coe_zHatHomeomorphProfiniteThread :
    (zHatHomeomorphProfiniteThread : Additive TauCeti.zHat.{0} → profiniteThreadSubring) =
      zHatRingEquivProfiniteThread := by
  rfl

/-- Underlying function of `Int.zHatHomeomorphProfiniteThread.symm`. -/
@[simp, grind =]
theorem coe_zHatHomeomorphProfiniteThread_symm :
    (zHatHomeomorphProfiniteThread.symm : profiniteThreadSubring → Additive TauCeti.zHat.{0}) =
      zHatRingEquivProfiniteThread.symm := by
  rfl

/-- The canonical diagonal ring homomorphism `ι : ℤ →+* Int.profiniteThreadSubring` sending each
integer `z` to its compatible thread of positive-moduli reductions `(z : ZMod n)`. -/
def profiniteThreadOfIntRingHom : ℤ →+* profiniteThreadSubring :=
  Int.castRingHom profiniteThreadSubring

/-- Definitional unfolding of `Int.profiniteThreadOfIntRingHom`. -/
theorem profiniteThreadOfIntRingHom_def :
    profiniteThreadOfIntRingHom = Int.castRingHom profiniteThreadSubring := by
  rfl

/-- Coordinate formula for `Int.profiniteThreadOfIntRingHom z` at a positive modulus `n : ℕ+`. -/
theorem profiniteThreadOfIntRingHom_apply_coe (z : ℤ) (n : ℕ+) :
    (profiniteThreadOfIntRingHom z : ∀ n : ℕ+, ZMod n) n = profiniteOfInt z n := by
  rfl

/-- `Int.zHatRingEquivProfiniteThread` intertwines the canonical integer casts into
`Additive TauCeti.zHat.{0}` and `Int.profiniteThreadSubring`. -/
theorem zHatRingEquivProfiniteThread_intCast (z : ℤ) :
    zHatRingEquivProfiniteThread (z : Additive TauCeti.zHat.{0}) =
      profiniteThreadOfIntRingHom z :=
  map_intCast zHatRingEquivProfiniteThread z

/-- The canonical diagonal ring homomorphism `Int.profiniteThreadOfIntRingHom` is injective. -/
theorem profiniteThreadOfIntRingHom_injective :
    Function.Injective profiniteThreadOfIntRingHom := by
  intro z₁ z₂ h
  refine Int.cast_injective (α := Additive TauCeti.zHat.{0}) ?_
  apply zHatRingEquivProfiniteThread.injective
  simpa only [zHatRingEquivProfiniteThread_intCast] using h

/-- The canonical diagonal ring homomorphism `Int.profiniteThreadOfIntRingHom` has dense image in
`Int.profiniteThreadSubring` for the subspace topology inherited from `∀ n : ℕ+, ZMod n`. -/
theorem denseRange_profiniteThreadOfIntRingHom : DenseRange profiniteThreadOfIntRingHom := by
  have hcomp : (profiniteThreadOfIntRingHom : ℤ → profiniteThreadSubring) =
      zHatRingEquivProfiniteThread ∘ (Int.cast : ℤ → Additive TauCeti.zHat.{0}) :=
    funext fun z ↦ (zHatRingEquivProfiniteThread_intCast z).symm
  rw [hcomp]
  exact zHatRingEquivProfiniteThread.surjective.denseRange.comp
    TauCeti.zHat.denseRange_intCast continuous_zHatRingEquivProfiniteThread

/-- Non-vacuity positive witness on `∀ n : ℕ+, ZMod n`: `(1 : ∀ n : ℕ+, ZMod n)` is a nonzero
element of `Int.profiniteThreadSubring`. -/
theorem exists_mem_profiniteThreadSubring_nontrivial :
    ∃ x : ∀ n : ℕ+, ZMod n, x ≠ 0 ∧ x ∈ profiniteThreadSubring := by
  refine ⟨1, fun h0 ↦ ?_, profiniteThreadSubring.one_mem⟩
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun h0 2)

/-- Non-tautology negative witness on `∀ n : ℕ+, ZMod n`: the indicator thread equal to `1` at
`n = 2` and `0` elsewhere does not belong to `Int.profiniteThreadSubring`. -/
theorem exists_notMem_profiniteThreadSubring :
    ∃ x : ∀ n : ℕ+, ZMod n, x ∉ profiniteThreadSubring := by
  let f : ∀ k : ℕ, ZMod k := fun k ↦ if k = 2 then (1 : ZMod k) else 0
  exact ⟨fun n : ℕ+ ↦ f n,
    mt isProfiniteCompatible_iff_mem_profiniteThreadSubring.mpr not_isProfiniteCompatible_ite⟩

end InverseSystem

end Int
