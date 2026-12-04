module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Lattice.Nat

/-!
# Orbit Stability Sets and Godelle's Theorem

This module formalizes the stable and attractive sets of an arbitrary self-map $\phi : A \to A$,
their inclusions from `Function.fixedPoints` and `Function.periodicPts`, and Godelle's theorem
characterizing when the stable and attractive sets coincide (Eddy Godelle, "The stable set of a
self-map", *Adv. in Appl. Math.* 45 (2010), no. 3, 438–448, Sections 2–3):
1. Set-theoretic orbit stability sets `Function.stableSet` and `Function.attractiveSet`, their
   `@[simp, grind =]` membership characterizations, and the intersection formula
   $\mathrm{Attr}(\phi) = \bigcap_{i \in \mathbb{N}} \mathrm{im}(\phi^i)$.
2. The inclusion chain $\mathrm{Fix}(\phi) \subseteq \mathrm{Per}(\phi) \subseteq
   \mathrm{Stab}(\phi) \subseteq \mathrm{Attr}(\phi)$ using Mathlib's `Function.fixedPoints`
   and `Function.periodicPts`, plus forward invariance of $\mathrm{Stab}(\phi)$ and
   $\mathrm{Attr}(\phi)$.
3. Godelle's theorem: $\phi(\mathrm{Stab}(\phi)) = \mathrm{Stab}(\phi)$, maximality of
   $\mathrm{Stab}(\phi)$ among subsets satisfying $\phi(B) = B$, and equality
   $\mathrm{Stab}(\phi) = \mathrm{Attr}(\phi)$ whenever $\phi$ is surjective, whenever $\phi$ is
   injective on $\mathrm{im}(\phi^n)$ for some $n \in \mathbb{N}$, or whenever $\phi$ is a linear
   endomorphism over a field with finite-dimensional kernel.
4. Concrete evaluations on `id` and `Nat.succ` as well as a universe-polymorphic strict separation
   witness showing $\mathrm{Stab}(\phi) \neq \mathrm{Attr}(\phi)$ in general.

## Main declarations

- `Function.stableSet`, `Function.attractiveSet`, `Function.attractiveSet_eq_iInter_range`:
  orbit stability sets and membership API.
- `Function.fixedPoints_subset_periodicPts`, `Function.periodicPts_subset_stableSet`,
  `Function.stableSet_subset_attractiveSet`: the fundamental inclusion chain.
- `Function.image_stableSet`, `Function.subset_stableSet_of_image_eq`,
  `Function.stableSet_eq_sUnion_image_eq`: invariance and maximality of the stable set.
- `Function.stableSet_eq_attractiveSet_of_surjective`,
  `Function.stableSet_eq_attractiveSet_of_injOn_range_iterate`,
  `LinearMap.stableSet_eq_attractiveSet_of_finiteDimensional_ker`,
  `LinearMap.stableSet_eq_attractiveSet_of_finiteDimensional`: Godelle's theorem in set-theoretic
  and linear-algebraic settings.
- `Function.stableSet_id`, `Function.attractiveSet_succ_eq_empty`,
  `Function.stableSet_succ_eq_empty`, `Function.exists_stableSet_ne_attractiveSet`: concrete
  computations and strict-inclusion separation witnesses.
-/

public section

namespace Function

section Sets

variable {A : Type*} (ϕ : A → A)

/-- The stable set of a self-map `ϕ : A → A`, consisting of all `a : A` admitting an infinite
backward orbit `(u i)_{i ∈ ℕ}` with `u 0 = a` and `ϕ (u (i + 1)) = u i` for all `i`. -/
@[expose] def stableSet : Set A :=
  {a : A | ∃ u : ℕ → A, u 0 = a ∧ ∀ i : ℕ, ϕ (u (i + 1)) = u i}

theorem stableSet_def :
    stableSet ϕ = {a : A | ∃ u : ℕ → A, u 0 = a ∧ ∀ i : ℕ, ϕ (u (i + 1)) = u i} :=
  rfl

@[simp, grind =]
theorem mem_stableSet_iff {ϕ : A → A} {a : A} :
    a ∈ stableSet ϕ ↔ ∃ u : ℕ → A, u 0 = a ∧ ∀ i : ℕ, ϕ (u (i + 1)) = u i :=
  Iff.rfl

/-- The attractive set of a self-map `ϕ : A → A`, consisting of all `a : A` lying in the image of
`ϕ^[i]` for every `i : ℕ`. -/
@[expose] def attractiveSet : Set A :=
  {a : A | ∀ i : ℕ, ∃ y : A, ϕ^[i] y = a}

theorem attractiveSet_def : attractiveSet ϕ = {a : A | ∀ i : ℕ, ∃ y : A, ϕ^[i] y = a} :=
  rfl

@[simp, grind =]
theorem mem_attractiveSet_iff {ϕ : A → A} {a : A} :
    a ∈ attractiveSet ϕ ↔ ∀ i : ℕ, ∃ y : A, ϕ^[i] y = a :=
  Iff.rfl

/-- The attractive set of `ϕ` equals the intersection of the ranges of all iterates `ϕ^[i]`. -/
theorem attractiveSet_eq_iInter_range : attractiveSet ϕ = ⋂ i : ℕ, Set.range (ϕ^[i]) := by
  ext a
  simp [mem_attractiveSet_iff, Set.mem_iInter, Set.mem_range]

end Sets

section Inclusions

variable {A : Type*} (ϕ : A → A)

/-- Every fixed point of `ϕ` is a periodic point of `ϕ`. -/
theorem fixedPoints_subset_periodicPts : fixedPoints ϕ ⊆ periodicPts ϕ := by
  intro a ha
  rw [mem_periodicPts]
  exact ⟨1, Nat.one_pos, by simpa [IsPeriodicPt, IsFixedPt] using mem_fixedPoints_iff.mp ha⟩

/-- Every periodic point of `ϕ` lies in the stable set of `ϕ`. -/
theorem periodicPts_subset_stableSet : periodicPts ϕ ⊆ stableSet ϕ := by
  intro a ha
  rcases mem_periodicPts.mp ha with ⟨n, hn, hna⟩
  change ϕ^[n] a = a at hna
  let u : ℕ → A
    | 0 => a
    | i + 1 => ϕ^[n - 1 - i % n] a
  refine ⟨u, rfl, ?_⟩
  intro i
  cases i with
  | zero =>
    simp only [u, Nat.zero_mod, Nat.sub_zero, ← iterate_succ_apply']
    have h1 : (n - 1).succ = n := by omega
    rw [h1, hna]
  | succ i =>
    simp only [u, ← iterate_succ_apply']
    have hlt1 : i % n < n := Nat.mod_lt i hn
    have h1 : (i + 1) % n = (i % n + 1) % n := by simp [Nat.add_mod]
    by_cases hwrap : i % n + 1 = n
    · have hmod : (i + 1) % n = 0 := by rw [h1, hwrap, Nat.mod_self]
      have heq1 : (n - 1 - (i + 1) % n).succ = n := by omega
      have heq2 : n - 1 - i % n = 0 := by omega
      rw [heq1, heq2, hna, iterate_zero_apply]
    · have hmod : (i + 1) % n = i % n + 1 := by
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have heq : (n - 1 - (i + 1) % n).succ = n - 1 - i % n := by omega
      rw [heq]

/-- Every point of the stable set of `ϕ` lies in the attractive set of `ϕ`. -/
theorem stableSet_subset_attractiveSet : stableSet ϕ ⊆ attractiveSet ϕ := by
  rintro a ⟨u, hu0, hu⟩ i
  refine ⟨u i, ?_⟩
  induction i with
  | zero => simpa using hu0
  | succ i ih =>
    rw [iterate_succ_apply, hu, ih]

/-- `ϕ` maps `Function.stableSet ϕ` into itself. -/
theorem mapsTo_stableSet : Set.MapsTo ϕ (stableSet ϕ) (stableSet ϕ) := by
  rintro a ⟨u, hu0, hu⟩
  let v : ℕ → A
    | 0 => ϕ a
    | i + 1 => u i
  refine ⟨v, rfl, ?_⟩
  intro i
  cases i with
  | zero => simp [v, hu0]
  | succ i => exact hu i

/-- `ϕ` maps `Function.attractiveSet ϕ` into itself. -/
theorem mapsTo_attractiveSet : Set.MapsTo ϕ (attractiveSet ϕ) (attractiveSet ϕ) := by
  intro a ha i
  rcases ha i with ⟨y, hy⟩
  refine ⟨ϕ y, ?_⟩
  calc ϕ^[i] (ϕ y) = ϕ^[i.succ] y := (iterate_succ_apply ϕ i y).symm
    _ = ϕ (ϕ^[i] y) := iterate_succ_apply' ϕ i y
    _ = ϕ a := congrArg ϕ hy

/-- The forward image `ϕ '' attractiveSet ϕ` is contained in `attractiveSet ϕ`. -/
theorem image_attractiveSet_subset : ϕ '' attractiveSet ϕ ⊆ attractiveSet ϕ :=
  (mapsTo_attractiveSet ϕ).image_subset

end Inclusions

section Godelle

variable {A : Type*}

/-- Godelle's invariance theorem: `ϕ '' stableSet ϕ = stableSet ϕ` for every self-map `ϕ`. -/
theorem image_stableSet (ϕ : A → A) : ϕ '' stableSet ϕ = stableSet ϕ := by
  apply Set.Subset.antisymm (mapsTo_stableSet ϕ).image_subset
  rintro a ⟨u, hu0, hu⟩
  refine ⟨u 1, ⟨fun i ↦ u (i + 1), rfl, fun i ↦ hu (i + 1)⟩, ?_⟩
  simpa [hu0] using hu 0

/-- Maximality of the stable set: any subset `B` satisfying `ϕ '' B = B` is contained in
`Function.stableSet ϕ`. -/
theorem subset_stableSet_of_image_eq {ϕ : A → A} {B : Set A} (hB : ϕ '' B = B) :
    B ⊆ stableSet ϕ := by
  intro a ha
  have hpre : ∀ x ∈ B, ∃ y ∈ B, ϕ y = x := by
    intro x hx
    have hx' : x ∈ ϕ '' B := hB.symm ▸ hx
    rcases hx' with ⟨y, hyB, hyx⟩
    exact ⟨y, hyB, hyx⟩
  choose g hg using hpre
  let s : ℕ → B := Nat.rec ⟨a, ha⟩ (fun _ b ↦ ⟨g b.1 b.2, (hg b.1 b.2).1⟩)
  refine ⟨fun i ↦ (s i).1, ?_, ?_⟩
  · dsimp [s]
  · intro i
    exact (hg (s i).1 (s i).2).2

/-- `Function.stableSet ϕ` is the union of all subsets `B` satisfying `ϕ '' B = B`. -/
theorem stableSet_eq_sUnion_image_eq (ϕ : A → A) :
    stableSet ϕ = ⋃₀ {B : Set A | ϕ '' B = B} := by
  apply Set.Subset.antisymm
  · exact Set.subset_sUnion_of_mem (image_stableSet ϕ)
  · exact Set.sUnion_subset fun _ hB ↦ subset_stableSet_of_image_eq hB

/-- If `ϕ` is surjective, then `Function.stableSet ϕ = Function.attractiveSet ϕ`. -/
theorem stableSet_eq_attractiveSet_of_surjective {ϕ : A → A} (hϕ : Function.Surjective ϕ) :
    stableSet ϕ = attractiveSet ϕ := by
  apply Set.Subset.antisymm (stableSet_subset_attractiveSet ϕ)
  intro a _
  exact subset_stableSet_of_image_eq (Set.image_univ.trans hϕ.range_eq) (Set.mem_univ a)

/-- Godelle's theorem for eventual injectivity: if `ϕ` is injective on `Set.range (ϕ^[n])` for
some `n : ℕ`, then `Function.stableSet ϕ = Function.attractiveSet ϕ`. -/
theorem stableSet_eq_attractiveSet_of_injOn_range_iterate {ϕ : A → A}
    (hϕ : ∃ n : ℕ, Set.InjOn ϕ (Set.range (ϕ^[n]))) :
    stableSet ϕ = attractiveSet ϕ := by
  apply Set.Subset.antisymm (stableSet_subset_attractiveSet ϕ)
  rcases hϕ with ⟨n, hinj⟩
  have himg : ϕ '' attractiveSet ϕ = attractiveSet ϕ := by
    apply Set.Subset.antisymm (image_attractiveSet_subset ϕ)
    intro a ha
    rcases ha (n + 1) with ⟨x, hx⟩
    refine ⟨ϕ^[n] x, ?_, by rw [← iterate_succ_apply' (f := ϕ) n x, hx]⟩
    intro i
    let k := max i n
    rcases ha (k + 1) with ⟨w, hw⟩
    have hk_mem : ϕ^[k] w ∈ Set.range (ϕ^[n]) := by
      refine ⟨ϕ^[k - n] w, ?_⟩
      rw [← iterate_add_apply, Nat.add_sub_of_le (le_max_right i n)]
    have hy_mem : ϕ^[n] x ∈ Set.range (ϕ^[n]) := ⟨x, rfl⟩
    have hphi_eq : ϕ (ϕ^[k] w) = ϕ (ϕ^[n] x) := by
      rw [← iterate_succ_apply' (f := ϕ) k w, hw, ← iterate_succ_apply' (f := ϕ) n x, hx]
    have hkw_eq : ϕ^[k] w = ϕ^[n] x := hinj hk_mem hy_mem hphi_eq
    refine ⟨ϕ^[k - i] w, ?_⟩
    rw [← iterate_add_apply, Nat.add_sub_of_le (le_max_left i n), hkw_eq]
  exact subset_stableSet_of_image_eq himg

end Godelle

section Examples

/-- Every element is stable under the identity map. -/
theorem stableSet_id {A : Type*} : stableSet (id : A → A) = Set.univ := by
  ext a
  simp only [mem_stableSet_iff, id_eq, Set.mem_univ, iff_true]
  exact ⟨fun _ ↦ a, rfl, fun _ ↦ rfl⟩

/-- The successor map on `ℕ` has empty attractive set. -/
theorem attractiveSet_succ_eq_empty : attractiveSet Nat.succ = ∅ := by
  ext a
  simp only [mem_attractiveSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨a + 1, ?_⟩
  rintro ⟨y, hy⟩
  have : Nat.succ^[a + 1] y = y + (a + 1) := by
    induction a + 1 with
    | zero => rfl
    | succ m ih => simp [iterate_succ_apply', ih, Nat.add_assoc]
  omega

/-- The successor map on `ℕ` has empty stable set. -/
theorem stableSet_succ_eq_empty : stableSet Nat.succ = ∅ :=
  Set.eq_empty_of_subset_empty
    (attractiveSet_succ_eq_empty ▸ stableSet_subset_attractiveSet Nat.succ)

private abbrev StrictWitnessDomain := {p : ℕ × ℕ // p.2 ≤ p.1} ⊕ ℕ

private def strictWitnessMap : StrictWitnessDomain → StrictWitnessDomain
  | Sum.inl ⟨(_, 0), _⟩ => Sum.inr 0
  | Sum.inl ⟨(n, k + 1), h⟩ => Sum.inl ⟨(n, k), Nat.le_of_succ_le h⟩
  | Sum.inr m => Sum.inr (m + 1)

private theorem iterate_strictWitnessMap_inl (n k : ℕ) (hk : k ≤ n) :
    ∀ j (hj : j ≤ k),
      strictWitnessMap^[j] (Sum.inl ⟨(n, k), hk⟩) = Sum.inl ⟨(n, k - j), by omega⟩
  | 0, _ => rfl
  | j + 1, hj => by
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    rw [iterate_succ_apply', iterate_strictWitnessMap_inl n k hk j hj']
    rcases Nat.exists_eq_succ_of_ne_zero (show k - j ≠ 0 by omega) with ⟨d, hd⟩
    have hd' : d = k - (j + 1) := by omega
    subst hd'
    simp only [hd]
    rfl

private theorem strictWitness_inr_zero_mem_attractiveSet :
    Sum.inr 0 ∈ attractiveSet strictWitnessMap := by
  intro i
  cases i with
  | zero => exact ⟨Sum.inr 0, rfl⟩
  | succ i =>
    refine ⟨Sum.inl ⟨(i, i), le_rfl⟩, ?_⟩
    have h0 : (⟨(i, i - i), by omega⟩ : {p : ℕ × ℕ // p.2 ≤ p.1}) =
        ⟨(i, 0), Nat.zero_le i⟩ := by
      ext <;> simp
    rw [iterate_succ_apply', iterate_strictWitnessMap_inl i i le_rfl i le_rfl, h0]
    rfl

private theorem strictWitness_inr_zero_not_mem_stableSet :
    Sum.inr 0 ∉ stableSet strictWitnessMap := by
  rintro ⟨u, hu0, hu⟩
  have hu1 : ∃ (n : ℕ) (hn : 0 ≤ n), u 1 = Sum.inl ⟨(n, 0), hn⟩ := by
    have h1 : strictWitnessMap (u 1) = Sum.inr 0 := hu0 ▸ hu 0
    cases hcase : u 1 with
    | inl p =>
      rcases p with ⟨⟨n, k⟩, hk⟩
      cases k with
      | zero => exact ⟨n, hk, rfl⟩
      | succ k =>
        rw [hcase] at h1
        simp [strictWitnessMap] at h1
    | inr m =>
      rw [hcase] at h1
      simp [strictWitnessMap] at h1
  rcases hu1 with ⟨n, hn, hun⟩
  have hchain : ∀ (j : ℕ) (hj : j ≤ n), u (j + 1) = Sum.inl ⟨(n, j), hj⟩ := by
    intro j hj
    induction j with
    | zero => exact hun
    | succ j ih =>
      have hj' : j ≤ n := Nat.le_of_succ_le hj
      have hstep : strictWitnessMap (u (j + 2)) = Sum.inl ⟨(n, j), hj'⟩ := ih hj' ▸ hu (j + 1)
      cases hcase : u (j + 2) with
      | inl p =>
        rcases p with ⟨⟨a, b⟩, hab⟩
        cases b with
        | zero =>
          rw [hcase] at hstep
          simp [strictWitnessMap] at hstep
        | succ b =>
          rw [hcase] at hstep
          simp only [strictWitnessMap, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          rfl
      | inr m =>
        rw [hcase] at hstep
        simp [strictWitnessMap] at hstep
  have hun_top : u (n + 1) = Sum.inl ⟨(n, n), le_rfl⟩ := hchain n le_rfl
  have hno : strictWitnessMap (u (n + 2)) = Sum.inl ⟨(n, n), le_rfl⟩ := hun_top ▸ hu (n + 1)
  cases hcase : u (n + 2) with
  | inl p =>
    rcases p with ⟨⟨a, b⟩, hab⟩
    cases b with
    | zero =>
      rw [hcase] at hno
      simp [strictWitnessMap] at hno
    | succ b =>
      rw [hcase] at hno
      simp only [strictWitnessMap, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hno
      rcases hno with ⟨rfl, rfl⟩
      omega
  | inr m =>
    rw [hcase] at hno
    simp [strictWitnessMap] at hno

section UniverseWitness

universe u

/-- Separation witness: in every universe `u`, there exists a self-map whose stable set is
strictly smaller than its attractive set. -/
theorem exists_stableSet_ne_attractiveSet :
    ∃ (A : Type u) (ϕ : A → A), stableSet ϕ ≠ attractiveSet ϕ := by
  let ϕ : ULift.{u} StrictWitnessDomain → ULift.{u} StrictWitnessDomain :=
    fun x ↦ ULift.up (strictWitnessMap x.down)
  have hiter : ∀ (i : ℕ) (x : ULift.{u} StrictWitnessDomain),
      ϕ^[i] x = ULift.up (strictWitnessMap^[i] x.down) := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      rw [iterate_succ_apply', iterate_succ_apply', ih x]
  refine ⟨ULift.{u} StrictWitnessDomain, ϕ, ?_⟩
  intro heq
  have hattr : ULift.up (Sum.inr 0) ∈ attractiveSet ϕ := by
    intro i
    rcases strictWitness_inr_zero_mem_attractiveSet i with ⟨y, hy⟩
    exact ⟨ULift.up y, by rw [hiter, hy]⟩
  have hstab : ULift.up (Sum.inr 0) ∈ stableSet ϕ := heq ▸ hattr
  rcases hstab with ⟨v, hv0, hv⟩
  exact strictWitness_inr_zero_not_mem_stableSet
    ⟨fun i ↦ (v i).down, congrArg ULift.down hv0, fun i ↦ congrArg ULift.down (hv i)⟩

end UniverseWitness

end Examples

end Function

namespace LinearMap

section FiniteDimensionalKer

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

private lemma range_pow_antitone (ϕ : A →ₗ[k] A) :
    Antitone (fun i : ℕ ↦ LinearMap.range (ϕ ^ i)) := by
  intro i j hij
  rcases Nat.exists_eq_add_of_le hij with ⟨d, rfl⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨(ϕ ^ d) x, ?_⟩
  simp only [pow_apply_eq_iterate, ← Function.iterate_add_apply]

/-- Godelle's theorem for linear endomorphisms with finite-dimensional kernel: if `ϕ : A →ₗ[k] A`
is a linear endomorphism over a field `k` whose kernel is finite-dimensional, then its stable set
and attractive set coincide. -/
theorem stableSet_eq_attractiveSet_of_finiteDimensional_ker
    (ϕ : A →ₗ[k] A) [FiniteDimensional k (LinearMap.ker ϕ)] :
    Function.stableSet ϕ = Function.attractiveSet ϕ := by
  apply Set.Subset.antisymm (Function.stableSet_subset_attractiveSet ϕ)
  let V : ℕ → Submodule k A := fun i ↦ LinearMap.range (ϕ ^ i) ⊓ LinearMap.ker ϕ
  have hV_anti : Antitone V := fun i j hij ↦ inf_le_inf_right _ (range_pow_antitone ϕ hij)
  have hV_le_ker : ∀ i : ℕ, V i ≤ LinearMap.ker ϕ := fun _ ↦ inf_le_right
  let S : Set ℕ := Set.range (fun i : ℕ ↦ Module.finrank k (V i))
  have hS_ne : S.Nonempty := ⟨Module.finrank k (V 0), 0, rfl⟩
  rcases Nat.sInf_mem hS_ne with ⟨N, hN⟩
  have hV_stab : ∀ i : ℕ, N ≤ i → V i = V N := by
    intro i hNi
    have hle : V i ≤ V N := hV_anti hNi
    have hfd_N : FiniteDimensional k (V N) := Submodule.finiteDimensional_of_le (hV_le_ker N)
    have hfr_le : Module.finrank k (V i) ≤ Module.finrank k (V N) := Submodule.finrank_mono hle
    have hfr_ge : Module.finrank k (V N) ≤ Module.finrank k (V i) :=
      hN.le.trans (Nat.sInf_le ⟨i, rfl⟩)
    exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hfr_le hfr_ge)
  have himg : ϕ '' Function.attractiveSet ϕ = Function.attractiveSet ϕ := by
    apply Set.Subset.antisymm (Function.image_attractiveSet_subset ϕ)
    intro a ha
    rcases ha (N + 1) with ⟨xN, hxN⟩
    let y : A := ϕ^[N] xN
    refine ⟨y, ?_, by simp only [y, ← Function.iterate_succ_apply' ϕ N xN, hxN]⟩
    intro i
    by_cases hiN : i ≤ N
    · refine ⟨ϕ^[N - i] xN, ?_⟩
      simp only [y, ← Function.iterate_add_apply, Nat.add_sub_of_le hiN]
    · have hNi : N ≤ i := Nat.le_of_not_ge hiN
      rcases ha (i + 1) with ⟨xi, hxi⟩
      let w : A := (ϕ ^ i) xi - (ϕ ^ N) xN
      have hw_ker : w ∈ LinearMap.ker ϕ := by
        rw [LinearMap.mem_ker, map_sub, pow_apply_eq_iterate, pow_apply_eq_iterate,
          ← Function.iterate_succ_apply' ϕ i xi, ← Function.iterate_succ_apply' ϕ N xN,
          hxi, hxN, sub_self]
      have hw_ran : w ∈ LinearMap.range (ϕ ^ N) := by
        refine Submodule.sub_mem _ ?_ ⟨xN, rfl⟩
        exact range_pow_antitone ϕ hNi ⟨xi, rfl⟩
      have hw_Vi : w ∈ V i := by
        rw [hV_stab i hNi]
        exact ⟨hw_ran, hw_ker⟩
      rcases hw_Vi.1 with ⟨u, hu⟩
      refine ⟨xi - u, ?_⟩
      rw [← pow_apply_eq_iterate, map_sub, hu]
      simp only [w, y, pow_apply_eq_iterate, sub_sub_cancel]
  exact Function.subset_stableSet_of_image_eq himg

/-- For any linear endomorphism `ϕ : A →ₗ[k] A` of a finite-dimensional vector space over a field
`k`, `Function.stableSet ϕ = Function.attractiveSet ϕ`. -/
theorem stableSet_eq_attractiveSet_of_finiteDimensional
    [FiniteDimensional k A] (ϕ : A →ₗ[k] A) :
    Function.stableSet ϕ = Function.attractiveSet ϕ :=
  stableSet_eq_attractiveSet_of_finiteDimensional_ker ϕ

end FiniteDimensionalKer

end LinearMap
