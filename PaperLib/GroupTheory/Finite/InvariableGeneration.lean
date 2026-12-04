module

public import Mathlib.GroupTheory.Nilpotent

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Order.Atoms.Finite

/-!
# Invariable Generation of Groups

An indexed family `g : ι → G` in a group `G` generates `G` *invariably*
(`PaperLib.Group.GeneratesInvariably g`) if replacing every generator `g i` independently by an
arbitrary conjugate `(x i)⁻¹ * g i * x i` still generates the entire group `G`. Introduced by
Dixon (1992) in computational Galois theory and developed systematically by Kantor, Lubotzky, and
Shalev (2011), Guralnick and Malle (2012), and Guralnick, Shareshian, and Woodroofe (2026),
invariable generation captures generation up to conjugacy.

This module establishes the core predicates for indexed families, subsets, ordered pairs, finite
tuples, two-element generation, and prime-order two-element generation, together with functoriality,
proper- and maximal-subgroup criteria, group-action orbit fixed-point obstructions, Sylow
same-prime obstructions, the finite nilpotent equivalence with ordinary generation, and canonical
positive and negative prime-order benchmarks on `Equiv.Perm (Fin 3)`,
`Multiplicative (ZMod 2 × ZMod 2)`, and `Equiv.Perm (Fin 4)`.

## Main declarations

- `PaperLib.Group.GeneratesInvariably`, `PaperLib.Group.GeneratesInvariablySet`,
  `PaperLib.Group.GeneratesInvariablyPair`, `PaperLib.Group.IsInvariablyGenerated`,
  `PaperLib.Group.IsInvariablyGeneratedByTwo`,
  `PaperLib.Group.IsInvariablyGeneratedByTwoPrimeOrder`: core invariable-generation predicates,
  unfolding APIs, functoriality under surjective homomorphisms and `MulEquiv`, and equivalence with
  ordinary generation on commutative groups.
- `PaperLib.Group.generatesInvariably_iff_forall_proper_subgroup`,
  `PaperLib.Group.generatesInvariably_iff_forall_isCoatom`,
  `PaperLib.Group.not_generatesInvariablyPair_of_mulAction_orbit`,
  `PaperLib.Group.not_generatesInvariablyPair_of_forall_orbit_fixed`: proper-subgroup,
  maximal-subgroup, and group-action fixed-point obstructions.
- `PaperLib.Group.isPGroup_of_generatesInvariably_of_exists_pow_eq_one`,
  `PaperLib.Group.orderOf_ne_of_generatesInvariablyPair_of_prime_of_dvd_natCard`,
  `PaperLib.Group.generatesInvariably_iff_closure_eq_top_of_isNilpotent`: Sylow same-prime
  obstructions and the Kantor–Lubotzky–Shalev finite nilpotent characterization.
- `PaperLib.Group.generatesInvariablyPair_of_lcm_orderOf_eq_natCard`,
  `PaperLib.Group.isInvariablyGeneratedByTwoPrimeOrder_perm_fin_three`,
  `PaperLib.Group.isInvariablyGeneratedByTwoPrimeOrder_zmod_two_prod`,
  `PaperLib.Group.not_isInvariablyGeneratedByTwoPrimeOrder_perm_fin_four`: least-common-multiple
  criterion and canonical positive and negative prime-order benchmarks.
-/

public section

namespace PaperLib

namespace Group

/-! ### Definitions and basic structural properties -/

section Defs

variable {G ι : Type*} [Group G]

/-- An indexed family `g : ι → G` *generates `G` invariably* if for every family `x : ι → G`,
the conjugates `(x i)⁻¹ * g i * x i` generate the full group `G`. -/
@[expose]
def GeneratesInvariably (g : ι → G) : Prop :=
  ∀ x : ι → G, Subgroup.closure (Set.range fun i ↦ (x i)⁻¹ * g i * x i) = ⊤

/-- Definitional unfolding of `PaperLib.Group.GeneratesInvariably`. -/
theorem generatesInvariably_def (g : ι → G) :
    GeneratesInvariably g =
      ∀ x : ι → G, Subgroup.closure (Set.range fun i ↦ (x i)⁻¹ * g i * x i) = ⊤ := rfl

/-- Logical characterization of `PaperLib.Group.GeneratesInvariably`. -/
theorem generatesInvariably_iff {g : ι → G} :
    GeneratesInvariably g ↔
      ∀ x : ι → G, Subgroup.closure (Set.range fun i ↦ (x i)⁻¹ * g i * x i) = ⊤ := Iff.rfl

/-- A subset `S : Set G` *generates `G` invariably* if its coercion family `(s : S) ↦ (s : G)`
generates `G` invariably. -/
@[expose]
def GeneratesInvariablySet (S : Set G) : Prop :=
  GeneratesInvariably (fun s : S ↦ (s : G))

/-- Definitional unfolding of `PaperLib.Group.GeneratesInvariablySet`. -/
theorem generatesInvariablySet_def (S : Set G) :
    GeneratesInvariablySet S = GeneratesInvariably (fun s : S ↦ (s : G)) := rfl

/-- Logical characterization of `PaperLib.Group.GeneratesInvariablySet`. -/
theorem generatesInvariablySet_iff {S : Set G} :
    GeneratesInvariablySet S ↔
      ∀ x : S → G, Subgroup.closure (Set.range fun s : S ↦ (x s)⁻¹ * (s : G) * x s) = ⊤ := Iff.rfl

/-- An ordered pair `(g, h)` of elements of `G` *generates `G` invariably* if for all `x, y : G`,
the conjugates `x⁻¹ * g * x` and `y⁻¹ * h * y` generate `G`. -/
@[expose]
def GeneratesInvariablyPair (g h : G) : Prop :=
  ∀ x y : G, Subgroup.closure ({x⁻¹ * g * x, y⁻¹ * h * y} : Set G) = ⊤

/-- Definitional unfolding of `PaperLib.Group.GeneratesInvariablyPair`. -/
theorem generatesInvariablyPair_def (g h : G) :
    GeneratesInvariablyPair g h =
      ∀ x y : G, Subgroup.closure ({x⁻¹ * g * x, y⁻¹ * h * y} : Set G) = ⊤ := rfl

/-- Logical characterization of `PaperLib.Group.GeneratesInvariablyPair`. -/
theorem generatesInvariablyPair_iff {g h : G} :
    GeneratesInvariablyPair g h ↔
      ∀ x y : G, Subgroup.closure ({x⁻¹ * g * x, y⁻¹ * h * y} : Set G) = ⊤ := Iff.rfl

variable (G) in
/-- A group `G` is *finitely invariably generated* (FIG; simply *invariably generated* when `G`
is finite) if some finite tuple `g : Fin n → G` generates `G` invariably. For infinite groups
this is stronger than general invariable generation (`GeneratesInvariablySet Set.univ`). -/
@[expose]
def IsInvariablyGenerated : Prop :=
  ∃ (n : ℕ) (g : Fin n → G), GeneratesInvariably g

variable (G) in
/-- Definitional unfolding of `PaperLib.Group.IsInvariablyGenerated`. -/
theorem isInvariablyGenerated_def :
    IsInvariablyGenerated G = ∃ (n : ℕ) (g : Fin n → G), GeneratesInvariably g := rfl

/-- Logical characterization of `PaperLib.Group.IsInvariablyGenerated`. -/
theorem isInvariablyGenerated_iff :
    IsInvariablyGenerated G ↔ ∃ (n : ℕ) (g : Fin n → G), GeneratesInvariably g := Iff.rfl

variable (G) in
/-- A group `G` is *invariably generated by two elements* if there exist `g, h : G` such that
`(g, h)` generates `G` invariably. -/
@[expose]
def IsInvariablyGeneratedByTwo : Prop :=
  ∃ g h : G, GeneratesInvariablyPair g h

variable (G) in
/-- Definitional unfolding of `PaperLib.Group.IsInvariablyGeneratedByTwo`. -/
theorem isInvariablyGeneratedByTwo_def :
    IsInvariablyGeneratedByTwo G = ∃ g h : G, GeneratesInvariablyPair g h := rfl

/-- Logical characterization of `PaperLib.Group.IsInvariablyGeneratedByTwo`. -/
theorem isInvariablyGeneratedByTwo_iff :
    IsInvariablyGeneratedByTwo G ↔ ∃ g h : G, GeneratesInvariablyPair g h := Iff.rfl

variable (G) in
/-- A group `G` is *invariably generated by two elements of prime order* if there exist `g, h : G`
of prime orders `orderOf g` and `orderOf h` such that `(g, h)` generates `G` invariably. -/
@[expose]
def IsInvariablyGeneratedByTwoPrimeOrder : Prop :=
  ∃ g h : G, (orderOf g).Prime ∧ (orderOf h).Prime ∧ GeneratesInvariablyPair g h

variable (G) in
/-- Definitional unfolding of `PaperLib.Group.IsInvariablyGeneratedByTwoPrimeOrder`. -/
theorem isInvariablyGeneratedByTwoPrimeOrder_def :
    IsInvariablyGeneratedByTwoPrimeOrder G =
      ∃ g h : G, (orderOf g).Prime ∧ (orderOf h).Prime ∧ GeneratesInvariablyPair g h := rfl

/-- Logical characterization of `PaperLib.Group.IsInvariablyGeneratedByTwoPrimeOrder`. -/
theorem isInvariablyGeneratedByTwoPrimeOrder_iff :
    IsInvariablyGeneratedByTwoPrimeOrder G ↔
      ∃ g h : G, (orderOf g).Prime ∧ (orderOf h).Prime ∧ GeneratesInvariablyPair g h := Iff.rfl

end Defs

private lemma range_vecPair {α : Type*} (a b : α) : Set.range ![a, b] = ({a, b} : Set α) := by
  ext z
  simp [or_comm, eq_comm]

section Basic

variable {G Q ι κ : Type*} [Group G] [Group Q]

/-- Equivalence between right-conjugate `(x i)⁻¹ * g i * x i` and left-conjugate
`x i * g i * (x i)⁻¹` formulations of `PaperLib.Group.GeneratesInvariably`. -/
theorem generatesInvariably_iff_mul_inv {g : ι → G} :
    GeneratesInvariably g ↔
      ∀ x : ι → G, Subgroup.closure (Set.range fun i ↦ x i * g i * (x i)⁻¹) = ⊤ := by
  rw [generatesInvariably_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa using h fun i ↦ (x i)⁻¹
  · simpa using h fun i ↦ (x i)⁻¹

/-- An invariably generating family generates `G` in the ordinary sense (`x i = 1`). -/
theorem GeneratesInvariably.closure_range_eq_top {g : ι → G} (hg : GeneratesInvariably g) :
    Subgroup.closure (Set.range g) = ⊤ := by
  simpa using hg fun _ ↦ 1

/-- An invariably generating subset generates `G` in the ordinary sense. -/
theorem GeneratesInvariablySet.closure_eq_top {S : Set G} (hS : GeneratesInvariablySet S) :
    Subgroup.closure S = ⊤ := by
  have h := GeneratesInvariably.closure_range_eq_top hS
  rwa [Subtype.range_coe] at h

/-- If the range of `g : ι → G` is contained in the range of `g' : κ → G`, then invariable
generation by `g` implies invariable generation by `g'`. -/
theorem GeneratesInvariably.mono_range {g : ι → G} {g' : κ → G}
    (hrange : Set.range g ⊆ Set.range g') (hg : GeneratesInvariably g) :
    GeneratesInvariably g' := by
  rw [generatesInvariably_iff] at hg ⊢
  intro y
  choose s hs using fun i ↦ hrange (Set.mem_range_self i)
  rw [eq_top_iff, ← hg fun i ↦ y (s i)]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨s i, by simp [hs i]⟩

/-- Two families with the same range in `G` simultaneously generate `G` invariably. -/
theorem generatesInvariably_congr_range {g : ι → G} {g' : κ → G}
    (hrange : Set.range g = Set.range g') :
    GeneratesInvariably g ↔ GeneratesInvariably g' :=
  ⟨GeneratesInvariably.mono_range hrange.le, GeneratesInvariably.mono_range hrange.ge⟩

/-- A family `g : ι → G` generates `G` invariably if and only if its range `Set.range g` generates
`G` invariably as a subset. -/
theorem generatesInvariablySet_range_iff {g : ι → G} :
    GeneratesInvariablySet (Set.range g) ↔ GeneratesInvariably g :=
  generatesInvariably_congr_range Subtype.range_coe

/-- Monotonicity of `PaperLib.Group.GeneratesInvariablySet` under subset inclusion. -/
theorem GeneratesInvariablySet.mono {S T : Set G} (hST : S ⊆ T)
    (hS : GeneratesInvariablySet S) : GeneratesInvariablySet T :=
  hS.mono_range (by simpa)

/-- If `g ∘ f` generates `G` invariably for any map `f : κ → ι`, then `g` generates `G`
invariably. -/
theorem GeneratesInvariably.of_comp {g : ι → G} {f : κ → ι}
    (hgf : GeneratesInvariably (g ∘ f)) : GeneratesInvariably g :=
  hgf.mono_range (Set.range_comp_subset_range f g)

/-- Reindexing along a surjective map `f : κ → ι` preserves and reflects invariable generation. -/
theorem generatesInvariably_comp_of_surjective {g : ι → G} {f : κ → ι}
    (hf : Function.Surjective f) :
    GeneratesInvariably (g ∘ f) ↔ GeneratesInvariably g :=
  generatesInvariably_congr_range (hf.range_comp g)

/-- Reindexing along an equivalence `e : κ ≃ ι` preserves and reflects invariable generation. -/
theorem generatesInvariably_comp_equiv_iff {g : ι → G} (e : κ ≃ ι) :
    GeneratesInvariably (g ∘ e) ↔ GeneratesInvariably g :=
  generatesInvariably_comp_of_surjective e.surjective

/-- Replacing each generator by a conjugate element preserves
`PaperLib.Group.GeneratesInvariably`. -/
theorem GeneratesInvariably.of_forall_isConj {g g' : ι → G}
    (hconj : ∀ i, IsConj (g i) (g' i)) (hg : GeneratesInvariably g) :
    GeneratesInvariably g' := by
  rw [generatesInvariably_iff] at hg ⊢
  choose c hc using fun i ↦ isConj_iff.mp (hconj i)
  intro x
  have hrew : (fun i ↦ (x i)⁻¹ * g' i * x i) =
      fun i ↦ ((c i)⁻¹ * x i)⁻¹ * g i * ((c i)⁻¹ * x i) := by
    ext i
    simp [← hc i, mul_assoc]
  rw [hrew]
  exact hg _

/-- Pointwise conjugate families simultaneously satisfy `PaperLib.Group.GeneratesInvariably`. -/
theorem generatesInvariably_congr_isConj {g g' : ι → G}
    (hconj : ∀ i, IsConj (g i) (g' i)) :
    GeneratesInvariably g ↔ GeneratesInvariably g' :=
  ⟨GeneratesInvariably.of_forall_isConj hconj,
    GeneratesInvariably.of_forall_isConj fun i ↦ (hconj i).symm⟩

/-- Pointwise conjugation by `c : ι → G` preserves and reflects
`PaperLib.Group.GeneratesInvariably`. -/
theorem GeneratesInvariably.congr_conj {g : ι → G} (c : ι → G) :
    GeneratesInvariably (fun i ↦ (c i)⁻¹ * g i * c i) ↔ GeneratesInvariably g :=
  (generatesInvariably_congr_isConj fun i ↦
    isConj_iff.mpr ⟨(c i)⁻¹, by simp [mul_assoc]⟩).symm

/-- Surjective group homomorphisms preserve `PaperLib.Group.GeneratesInvariably`. -/
theorem GeneratesInvariably.map_surjective {g : ι → G} (hg : GeneratesInvariably g)
    {φ : G →* Q} (hφ : Function.Surjective φ) :
    GeneratesInvariably (φ ∘ g) := by
  rw [generatesInvariably_iff] at hg ⊢
  intro y
  choose x hx using fun i ↦ hφ (y i)
  have htop : Subgroup.map φ
      (Subgroup.closure (Set.range fun i ↦ (x i)⁻¹ * g i * x i)) = ⊤ := by
    rw [hg x, Subgroup.map_top_of_surjective φ hφ]
  rw [MonoidHom.map_closure, ← Set.range_comp] at htop
  simpa [Function.comp_def, hx] using htop

/-- Equivalence between right-conjugate and left-conjugate formulations of
`PaperLib.Group.GeneratesInvariablyPair`. -/
theorem generatesInvariablyPair_iff_mul_inv {g h : G} :
    GeneratesInvariablyPair g h ↔
      ∀ x y : G, Subgroup.closure ({x * g * x⁻¹, y * h * y⁻¹} : Set G) = ⊤ := by
  rw [generatesInvariablyPair_iff]
  refine ⟨fun hgh x y ↦ ?_, fun hgh x y ↦ ?_⟩
  · simpa using hgh x⁻¹ y⁻¹
  · simpa using hgh x⁻¹ y⁻¹

/-- An ordered pair `(g, h)` generates `G` invariably if and only if the two-element tuple
`![g, h] : Fin 2 → G` generates `G` invariably. -/
theorem generatesInvariablyPair_iff_generatesInvariably {g h : G} :
    GeneratesInvariablyPair g h ↔ GeneratesInvariably ![g, h] := by
  rw [generatesInvariablyPair_iff, generatesInvariably_iff]
  refine ⟨fun hgh x ↦ ?_, fun hgh x y ↦ ?_⟩
  · have hrange : (Set.range fun i : Fin 2 ↦ (x i)⁻¹ * ![g, h] i * x i) =
        {(x 0)⁻¹ * g * x 0, (x 1)⁻¹ * h * x 1} := by
      ext z
      simp [Fin.exists_fin_two, eq_comm]
    rw [hrange]
    exact hgh (x 0) (x 1)
  · have hrange : (Set.range fun i : Fin 2 ↦ (![x, y] i)⁻¹ * ![g, h] i * ![x, y] i) =
        {x⁻¹ * g * x, y⁻¹ * h * y} := by
      ext z
      simp [Fin.exists_fin_two, eq_comm]
    rw [← hrange]
    exact hgh ![x, y]

/-- The two-element set `{g, h}` generates `G` invariably as a subset if and only if `(g, h)`
generates `G` invariably as a pair. -/
theorem generatesInvariablySet_pair_iff {g h : G} :
    GeneratesInvariablySet ({g, h} : Set G) ↔ GeneratesInvariablyPair g h := by
  rw [generatesInvariablyPair_iff_generatesInvariably, ← generatesInvariablySet_range_iff,
    range_vecPair]

/-- An invariably generating pair generates `G` in the ordinary sense (`x = y = 1`). -/
theorem GeneratesInvariablyPair.closure_pair_eq_top {g h : G}
    (hgh : GeneratesInvariablyPair g h) :
    Subgroup.closure ({g, h} : Set G) = ⊤ := by
  simpa using hgh 1 1

/-- Symmetry of `PaperLib.Group.GeneratesInvariablyPair`. -/
theorem GeneratesInvariablyPair.symm {g h : G} (hgh : GeneratesInvariablyPair g h) :
    GeneratesInvariablyPair h g := by
  intro x y
  simpa [Set.pair_comm] using hgh y x

/-- Commutativity of `PaperLib.Group.GeneratesInvariablyPair`. -/
theorem generatesInvariablyPair_comm {g h : G} :
    GeneratesInvariablyPair g h ↔ GeneratesInvariablyPair h g :=
  ⟨GeneratesInvariablyPair.symm, GeneratesInvariablyPair.symm⟩

/-- Conjugating the first entry preserves and reflects `PaperLib.Group.GeneratesInvariablyPair`. -/
theorem generatesInvariablyPair_conj_left {g h : G} (c : G) :
    GeneratesInvariablyPair (c⁻¹ * g * c) h ↔ GeneratesInvariablyPair g h := by
  rw [generatesInvariablyPair_iff_generatesInvariably,
    generatesInvariablyPair_iff_generatesInvariably]
  refine generatesInvariably_congr_isConj fun i ↦ ?_
  fin_cases i
  · exact isConj_iff.mpr ⟨c, by simp [mul_assoc]⟩
  · exact IsConj.refl h

/-- Conjugating the second entry preserves and reflects
`PaperLib.Group.GeneratesInvariablyPair`. -/
theorem generatesInvariablyPair_conj_right {g h : G} (c : G) :
    GeneratesInvariablyPair g (c⁻¹ * h * c) ↔ GeneratesInvariablyPair g h := by
  rw [generatesInvariablyPair_comm, generatesInvariablyPair_conj_left,
    generatesInvariablyPair_comm]

/-- Replacing both entries of a pair by conjugate elements preserves and reflects
`PaperLib.Group.GeneratesInvariablyPair`. -/
theorem generatesInvariablyPair_congr_isConj {g h g' h' : G}
    (hg : IsConj g g') (hh : IsConj h h') :
    GeneratesInvariablyPair g h ↔ GeneratesInvariablyPair g' h' := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hg
  obtain ⟨d, rfl⟩ := isConj_iff.mp hh
  have hc : c * g * c⁻¹ = c⁻¹⁻¹ * g * c⁻¹ := by simp
  have hd : d * h * d⁻¹ = d⁻¹⁻¹ * h * d⁻¹ := by simp
  rw [hc, hd, generatesInvariablyPair_conj_left, generatesInvariablyPair_conj_right]

/-- In a nontrivial group, at least one entry of an invariably generating pair is non-identity. -/
theorem GeneratesInvariablyPair.ne_one_or_ne_one [Nontrivial G] {g h : G}
    (hgh : GeneratesInvariablyPair g h) : g ≠ 1 ∨ h ≠ 1 := by
  by_contra! h1
  rcases h1 with ⟨rfl, rfl⟩
  have htop := hgh.closure_pair_eq_top
  simp only [Set.pair_eq_singleton, Subgroup.closure_singleton_one] at htop
  exact bot_ne_top htop

/-- If `(1, h)` generates `G` invariably, then `G` is cyclic. -/
theorem GeneratesInvariablyPair.isCyclic_of_eq_one_left {g h : G}
    (hgh : GeneratesInvariablyPair g h) (hg : g = 1) : IsCyclic G := by
  subst hg
  have htop := hgh.closure_pair_eq_top
  rw [Set.insert_eq, Subgroup.closure_union, Subgroup.closure_singleton_one, bot_sup_eq,
    ← Subgroup.zpowers_eq_closure] at htop
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨h, htop⟩

/-- If `(g, 1)` generates `G` invariably, then `G` is cyclic. -/
theorem GeneratesInvariablyPair.isCyclic_of_eq_one_right {g h : G}
    (hgh : GeneratesInvariablyPair g h) (hh : h = 1) : IsCyclic G :=
  hgh.symm.isCyclic_of_eq_one_left hh

/-- In a non-cyclic group, the first entry of any invariably generating pair is non-identity. -/
theorem GeneratesInvariablyPair.ne_one_left {g h : G} (hnc : ¬ IsCyclic G)
    (hgh : GeneratesInvariablyPair g h) : g ≠ 1 :=
  fun hg ↦ hnc (hgh.isCyclic_of_eq_one_left hg)

/-- In a non-cyclic group, the second entry of any invariably generating pair is non-identity. -/
theorem GeneratesInvariablyPair.ne_one_right {g h : G} (hnc : ¬ IsCyclic G)
    (hgh : GeneratesInvariablyPair g h) : h ≠ 1 :=
  fun hh ↦ hnc (hgh.isCyclic_of_eq_one_right hh)

/-- Surjective group homomorphisms preserve `PaperLib.Group.GeneratesInvariablyPair`. -/
theorem GeneratesInvariablyPair.map_surjective {g h : G} (hgh : GeneratesInvariablyPair g h)
    {φ : G →* Q} (hφ : Function.Surjective φ) :
    GeneratesInvariablyPair (φ g) (φ h) := by
  rw [generatesInvariablyPair_iff_generatesInvariably] at hgh ⊢
  have hcomp : (φ ∘ ![g, h]) = ![φ g, φ h] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact hgh.map_surjective hφ

/-- Every group invariably generated by two elements of prime order is invariably generated by
two elements. -/
theorem IsInvariablyGeneratedByTwoPrimeOrder.isInvariablyGeneratedByTwo
    (hG : IsInvariablyGeneratedByTwoPrimeOrder G) : IsInvariablyGeneratedByTwo G := by
  obtain ⟨g, h, -, -, hgh⟩ := hG
  exact ⟨g, h, hgh⟩

/-- Every group invariably generated by two elements is invariably generated (with `n = 2`). -/
theorem IsInvariablyGeneratedByTwo.isInvariablyGenerated
    (hG : IsInvariablyGeneratedByTwo G) : IsInvariablyGenerated G := by
  obtain ⟨g, h, hgh⟩ := hG
  exact ⟨2, ![g, h], generatesInvariablyPair_iff_generatesInvariably.mp hgh⟩

/-- Every group invariably generated by two elements of prime order is invariably generated. -/
theorem IsInvariablyGeneratedByTwoPrimeOrder.isInvariablyGenerated
    (hG : IsInvariablyGeneratedByTwoPrimeOrder G) : IsInvariablyGenerated G :=
  hG.isInvariablyGeneratedByTwo.isInvariablyGenerated

/-- Surjective group homomorphisms preserve `PaperLib.Group.IsInvariablyGenerated`. -/
theorem IsInvariablyGenerated.of_surjective (hG : IsInvariablyGenerated G)
    {φ : G →* Q} (hφ : Function.Surjective φ) : IsInvariablyGenerated Q := by
  obtain ⟨n, g, hg⟩ := hG
  exact ⟨n, φ ∘ g, hg.map_surjective hφ⟩

/-- Surjective group homomorphisms preserve `PaperLib.Group.IsInvariablyGeneratedByTwo`. -/
theorem IsInvariablyGeneratedByTwo.of_surjective (hG : IsInvariablyGeneratedByTwo G)
    {φ : G →* Q} (hφ : Function.Surjective φ) : IsInvariablyGeneratedByTwo Q := by
  obtain ⟨g, h, hgh⟩ := hG
  exact ⟨φ g, φ h, hgh.map_surjective hφ⟩

end Basic

end Group

section MulEquiv

variable {G H ι : Type*} [Group G] [Group H]

/-- Group isomorphisms preserve and reflect `PaperLib.Group.GeneratesInvariably`. -/
theorem MulEquiv.generatesInvariably_comp_iff (e : G ≃* H) {g : ι → G} :
    Group.GeneratesInvariably (e ∘ g) ↔ Group.GeneratesInvariably g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_surjective (φ := e.toMonoidHom) e.surjective⟩
  have h' := Group.GeneratesInvariably.map_surjective h
    (φ := e.symm.toMonoidHom) e.symm.surjective
  have hcomp : (e.symm.toMonoidHom ∘ (e ∘ g)) = g := by
    ext i
    simp
  rwa [hcomp] at h'

/-- Group isomorphisms preserve and reflect `PaperLib.Group.GeneratesInvariablyPair`. -/
theorem MulEquiv.generatesInvariablyPair_iff (e : G ≃* H) {g h : G} :
    Group.GeneratesInvariablyPair (e g) (e h) ↔ Group.GeneratesInvariablyPair g h := by
  refine ⟨fun hgh ↦ ?_, fun hgh ↦ hgh.map_surjective (φ := e.toMonoidHom) e.surjective⟩
  have h' := Group.GeneratesInvariablyPair.map_surjective hgh (φ := e.symm.toMonoidHom)
    e.symm.surjective
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using h'

/-- Group isomorphisms preserve and reflect `PaperLib.Group.IsInvariablyGenerated`. -/
theorem MulEquiv.isInvariablyGenerated_iff (e : G ≃* H) :
    Group.IsInvariablyGenerated G ↔ Group.IsInvariablyGenerated H :=
  ⟨fun h ↦ h.of_surjective (φ := e.toMonoidHom) e.surjective,
    fun h ↦ h.of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective⟩

/-- Group isomorphisms preserve and reflect `PaperLib.Group.IsInvariablyGeneratedByTwo`. -/
theorem MulEquiv.isInvariablyGeneratedByTwo_iff (e : G ≃* H) :
    Group.IsInvariablyGeneratedByTwo G ↔ Group.IsInvariablyGeneratedByTwo H :=
  ⟨fun h ↦ h.of_surjective (φ := e.toMonoidHom) e.surjective,
    fun h ↦ h.of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective⟩

/-- Group isomorphisms preserve and reflect
`PaperLib.Group.IsInvariablyGeneratedByTwoPrimeOrder`. -/
theorem MulEquiv.isInvariablyGeneratedByTwoPrimeOrder_iff (e : G ≃* H) :
    Group.IsInvariablyGeneratedByTwoPrimeOrder G ↔
      Group.IsInvariablyGeneratedByTwoPrimeOrder H := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, h, hg, hh, hgh⟩
    exact ⟨e g, e h, (e.orderOf_eq g).symm ▸ hg, (e.orderOf_eq h).symm ▸ hh,
      (MulEquiv.generatesInvariablyPair_iff e).mpr hgh⟩
  · rintro ⟨g, h, hg, hh, hgh⟩
    exact ⟨e.symm g, e.symm h, (e.symm.orderOf_eq g).symm ▸ hg,
      (e.symm.orderOf_eq h).symm ▸ hh, (MulEquiv.generatesInvariablyPair_iff e.symm).mpr hgh⟩

end MulEquiv

namespace Group

section Commutative

variable {G ι : Type*} [CommGroup G]

/-- In a commutative group, invariable generation by an indexed family coincides with ordinary
generation. -/
theorem generatesInvariably_iff_closure_range_eq_top {g : ι → G} :
    GeneratesInvariably g ↔ Subgroup.closure (Set.range g) = ⊤ := by
  refine ⟨GeneratesInvariably.closure_range_eq_top, fun h x ↦ ?_⟩
  have hconj : (fun i ↦ (x i)⁻¹ * g i * x i) = g := by
    ext i
    rw [mul_right_comm, inv_mul_cancel, one_mul]
  rwa [hconj]

/-- In a commutative group, invariable generation by a pair `(g, h)` coincides with ordinary
generation. -/
theorem generatesInvariablyPair_iff_closure_pair_eq_top {g h : G} :
    GeneratesInvariablyPair g h ↔ Subgroup.closure ({g, h} : Set G) = ⊤ := by
  refine ⟨GeneratesInvariablyPair.closure_pair_eq_top, fun hgh x y ↦ ?_⟩
  have hx : x⁻¹ * g * x = g := by rw [mul_right_comm, inv_mul_cancel, one_mul]
  have hy : y⁻¹ * h * y = h := by rw [mul_right_comm, inv_mul_cancel, one_mul]
  rwa [hx, hy]

end Commutative

/-! ### Subgroup, action, Sylow, and Frattini criteria -/

section Obstructions

variable {G ι α : Type*} [Group G]

/-- Proper-subgroup criterion: a family `g : ι → G` generates `G` invariably if and only if no
proper subgroup `H ≠ ⊤` contains a conjugate `(x i)⁻¹ * g i * x i` for every `i : ι`. -/
theorem generatesInvariably_iff_forall_proper_subgroup {g : ι → G} :
    GeneratesInvariably g ↔
      ∀ H : Subgroup G, H ≠ ⊤ → ¬ ∀ i : ι, ∃ x : G, x⁻¹ * g i * x ∈ H := by
  rw [generatesInvariably_iff]
  refine ⟨fun hg H hH hall ↦ ?_, fun h x ↦ ?_⟩
  · choose x hx using hall
    apply hH
    rw [eq_top_iff, ← hg x, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hx i
  · by_contra hne
    exact h _ hne fun i ↦ ⟨x i, Subgroup.subset_closure ⟨i, rfl⟩⟩

/-- Proper-subgroup criterion for pairs: `(g, h)` generates `G` invariably if and only if no
proper subgroup `H ≠ ⊤` contains conjugates of both `g` and `h`. -/
theorem generatesInvariablyPair_iff_forall_proper_subgroup {g h : G} :
    GeneratesInvariablyPair g h ↔
      ∀ H : Subgroup G, H ≠ ⊤ →
        ¬ ((∃ x : G, x⁻¹ * g * x ∈ H) ∧ (∃ y : G, y⁻¹ * h * y ∈ H)) := by
  rw [generatesInvariablyPair_iff_generatesInvariably,
    generatesInvariably_iff_forall_proper_subgroup]
  refine forall₂_congr fun H _ ↦ not_congr ?_
  simp [Fin.forall_fin_two]

/-- If a proper subgroup `H ≠ ⊤` contains a conjugate `(x i)⁻¹ * g i * x i` for every `i`, then
`g` does not generate `G` invariably. -/
theorem not_generatesInvariably_of_ne_top_of_mem_conj {H : Subgroup G} (hH : H ≠ ⊤)
    {g x : ι → G} (hmem : ∀ i : ι, (x i)⁻¹ * g i * x i ∈ H) :
    ¬ GeneratesInvariably g :=
  fun hg ↦ generatesInvariably_iff_forall_proper_subgroup.mp hg H hH fun i ↦ ⟨x i, hmem i⟩

/-- If a proper subgroup `H ≠ ⊤` contains an element conjugate to `g i` for every `i`, then `g`
does not generate `G` invariably. -/
theorem not_generatesInvariably_of_ne_top_of_isConj {H : Subgroup G} (hH : H ≠ ⊤)
    {g g' : ι → G} (hconj : ∀ i : ι, IsConj (g i) (g' i)) (hmem : ∀ i : ι, g' i ∈ H) :
    ¬ GeneratesInvariably g := by
  choose c hc using fun i ↦ isConj_iff.mp (hconj i)
  refine not_generatesInvariably_of_ne_top_of_mem_conj hH (x := fun i ↦ (c i)⁻¹) fun i ↦ ?_
  simpa [hc i] using hmem i

/-- If a proper subgroup `H ≠ ⊤` contains `x⁻¹ * g * x` and `y⁻¹ * h * y`, then `(g, h)` does not
generate `G` invariably. -/
theorem not_generatesInvariablyPair_of_ne_top_of_mem_conj {H : Subgroup G} (hH : H ≠ ⊤)
    {g h x y : G} (hg : x⁻¹ * g * x ∈ H) (hh : y⁻¹ * h * y ∈ H) :
    ¬ GeneratesInvariablyPair g h :=
  fun hgen ↦ generatesInvariablyPair_iff_forall_proper_subgroup.mp hgen H hH ⟨⟨x, hg⟩, ⟨y, hh⟩⟩

/-- If a proper subgroup `H ≠ ⊤` contains conjugates `g'` of `g` and `h'` of `h`, then `(g, h)`
does not generate `G` invariably. -/
theorem not_generatesInvariablyPair_of_ne_top_of_isConj {H : Subgroup G} (hH : H ≠ ⊤)
    {g h g' h' : G} (hg : IsConj g g') (hh : IsConj h h') (hg' : g' ∈ H) (hh' : h' ∈ H) :
    ¬ GeneratesInvariablyPair g h := by
  obtain ⟨x, rfl⟩ := isConj_iff.mp hg
  obtain ⟨y, rfl⟩ := isConj_iff.mp hh
  exact not_generatesInvariablyPair_of_ne_top_of_mem_conj hH (x := x⁻¹) (y := y⁻¹)
    (by simpa using hg') (by simpa using hh')

/-- Maximal-subgroup criterion for finite groups: a family `g : ι → G` generates `G` invariably
if and only if no maximal subgroup `M` (`IsCoatom M`) intersects every conjugacy class of `g`. -/
theorem generatesInvariably_iff_forall_isCoatom [Finite G] {g : ι → G} :
    GeneratesInvariably g ↔
      ∀ M : Subgroup G, IsCoatom M → ¬ ∀ i : ι, ∃ x : G, x⁻¹ * g i * x ∈ M := by
  rw [generatesInvariably_iff_forall_proper_subgroup]
  refine ⟨fun h M hM ↦ h M hM.1, fun h H hH hall ↦ ?_⟩
  obtain htop | ⟨M, hM, hHM⟩ := IsCoatomic.eq_top_or_exists_le_coatom H
  · exact hH htop
  · exact h M hM fun i ↦ let ⟨x, hx⟩ := hall i; ⟨x, hHM hx⟩

/-- Maximal-subgroup criterion for pairs in finite groups: `(g, h)` generates `G` invariably if
and only if no maximal subgroup `M` (`IsCoatom M`) contains conjugates of both `g` and `h`. -/
theorem generatesInvariablyPair_iff_forall_isCoatom [Finite G] {g h : G} :
    GeneratesInvariablyPair g h ↔
      ∀ M : Subgroup G, IsCoatom M →
        ¬ ((∃ x : G, x⁻¹ * g * x ∈ M) ∧ (∃ y : G, y⁻¹ * h * y ∈ M)) := by
  rw [generatesInvariablyPair_iff_generatesInvariably, generatesInvariably_iff_forall_isCoatom]
  refine forall₂_congr fun M _ ↦ not_congr ?_
  simp [Fin.forall_fin_two]

/-- Common-orbit fixed-point obstruction for families: if `G` acts on `α`, `a : α` has proper
stabilizer `MulAction.stabilizer G a ≠ ⊤`, and each `g i` fixes some element in
`MulAction.orbit G a`, then `g` does not generate `G` invariably. -/
theorem not_generatesInvariably_of_mulAction_orbit [MulAction G α] {a : α}
    (ha : MulAction.stabilizer G a ≠ ⊤) {g : ι → G}
    (hfix : ∀ i : ι, ∃ b ∈ MulAction.orbit G a, g i • b = b) :
    ¬ GeneratesInvariably g := by
  choose b hb hgb using hfix
  choose x hx using hb
  refine not_generatesInvariably_of_ne_top_of_mem_conj ha (x := x) fun i ↦ ?_
  have hxi : x i • a = b i := hx i
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hxi, hgb i, inv_smul_eq_iff, hxi]

/-- Common-orbit fixed-point obstruction for pairs: if `G` acts on `α`, `a : α` has proper
stabilizer `MulAction.stabilizer G a ≠ ⊤`, and both `g` and `h` fix elements in
`MulAction.orbit G a`, then `(g, h)` does not generate `G` invariably. -/
theorem not_generatesInvariablyPair_of_mulAction_orbit [MulAction G α] {a : α}
    (ha : MulAction.stabilizer G a ≠ ⊤) {g h : G}
    (hg : ∃ b ∈ MulAction.orbit G a, g • b = b)
    (hh : ∃ c ∈ MulAction.orbit G a, h • c = c) :
    ¬ GeneratesInvariablyPair g h := by
  rw [generatesInvariablyPair_iff_generatesInvariably]
  refine not_generatesInvariably_of_mulAction_orbit ha fun i ↦ ?_
  fin_cases i
  · exact hg
  · exact hh

/-- Every-orbit fixed-point obstruction: if `G` acts on `α` so that every point stabilizer is a
proper subgroup of `G`, every element of `G` fixes at least one point of `α`, and `g` fixes at
least one point in every `G`-orbit on `α`, then `(g, h)` fails to generate `G` invariably for
every `h : G`. -/
theorem not_generatesInvariablyPair_of_forall_orbit_fixed [MulAction G α]
    (hstab : ∀ a : α, MulAction.stabilizer G a ≠ ⊤)
    (hfix : ∀ y : G, ∃ a : α, y • a = a) {g : G}
    (hg : ∀ a : α, ∃ b ∈ MulAction.orbit G a, g • b = b) (h : G) :
    ¬ GeneratesInvariablyPair g h := by
  obtain ⟨a, ha⟩ := hfix h
  exact not_generatesInvariablyPair_of_mulAction_orbit (hstab a) (hg a)
    ⟨a, MulAction.mem_orbit_self a, ha⟩

/-- Sylow same-prime obstruction: in a finite group `G`, if `p` is prime and `(g i)` is an
invariably generating family of `p`-elements (`g i ^ p ^ k = 1`), then `G` is a `p`-group. -/
theorem isPGroup_of_generatesInvariably_of_exists_pow_eq_one [Finite G] {p : ℕ} (hp : p.Prime)
    {g : ι → G} (hgen : GeneratesInvariably g) (hpow : ∀ i : ι, ∃ k : ℕ, g i ^ p ^ k = 1) :
    IsPGroup p G := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  have hconjP : ∀ i : ι, ∃ x : G, x⁻¹ * g i * x ∈ (P : Subgroup G) := by
    intro i
    obtain ⟨k, hk⟩ := hpow i
    have hP_zpow : IsPGroup p (Subgroup.zpowers (g i)) := by
      rintro ⟨z, m, rfl⟩
      refine ⟨k, Subtype.ext ?_⟩
      push_cast
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
    obtain ⟨Q, hQ⟩ := hP_zpow.exists_le_sylow
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G Q P
    refine ⟨x⁻¹, ?_⟩
    have hmemQ : g i ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers (g i))
    have hmemP : MulAut.conj x (g i) ∈ (P : Subgroup G) := by
      rw [← hx, Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul (g i) (MulAut.conj x) (Q : Subgroup G) hmemQ
    simpa [MulAut.conj_apply] using hmemP
  have hPtop : (P : Subgroup G) = ⊤ := by
    by_contra hne
    exact generatesInvariably_iff_forall_proper_subgroup.mp hgen P hne hconjP
  intro z
  obtain ⟨k, hk⟩ := P.isPGroup ⟨z, hPtop ▸ Subgroup.mem_top z⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/-- In a finite group `G`, if `p` is prime and two elements `g, h` of order `p` generate `G`
invariably, then `G` is a `p`-group. -/
theorem isPGroup_of_generatesInvariablyPair_of_orderOf_eq_prime [Finite G] {g h : G} {p : ℕ}
    (hp : p.Prime) (hg : orderOf g = p) (hh : orderOf h = p)
    (hgen : GeneratesInvariablyPair g h) : IsPGroup p G := by
  refine isPGroup_of_generatesInvariably_of_exists_pow_eq_one hp
    (generatesInvariablyPair_iff_generatesInvariably.mp hgen) fun i ↦ ⟨1, ?_⟩
  fin_cases i
  · simp [← hg, pow_orderOf_eq_one]
  · simp [← hh, pow_orderOf_eq_one]

/-- In a finite group `G`, if `orderOf g` is prime, `G` is not an `(orderOf g)`-group, and `(g, h)`
generates `G` invariably, then `orderOf g ≠ orderOf h`. -/
theorem orderOf_ne_of_generatesInvariablyPair_of_prime_of_not_isPGroup [Finite G] {g h : G}
    (hg : (orderOf g).Prime) (hnot : ¬ IsPGroup (orderOf g) G)
    (hgen : GeneratesInvariablyPair g h) : orderOf g ≠ orderOf h :=
  fun heq ↦ hnot (isPGroup_of_generatesInvariablyPair_of_orderOf_eq_prime hg rfl heq.symm hgen)

/-- In a finite group `G`, if `orderOf g` is prime, `(g, h)` generates `G` invariably, and a prime
`q ≠ orderOf g` divides `Nat.card G`, then `orderOf g ≠ orderOf h`. -/
theorem orderOf_ne_of_generatesInvariablyPair_of_prime_of_dvd_natCard [Finite G] {g h : G}
    (hg : (orderOf g).Prime) {q : ℕ} (hq : q.Prime) (hne : q ≠ orderOf g)
    (hdvd : q ∣ Nat.card G) (hgen : GeneratesInvariablyPair g h) :
    orderOf g ≠ orderOf h := by
  refine orderOf_ne_of_generatesInvariablyPair_of_prime_of_not_isPGroup hg (fun hP ↦ hne ?_) hgen
  have : Fact (orderOf g).Prime := ⟨hg⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  rw [hk] at hdvd
  exact (Nat.prime_dvd_prime_iff_eq hq hg).mp (hq.dvd_of_dvd_pow hdvd)

/-- In a finite group `G` whose order is divisible by two distinct primes `p ≠ q`, if `orderOf g`
is prime and `(g, h)` generates `G` invariably, then `orderOf g ≠ orderOf h`. -/
theorem orderOf_ne_of_generatesInvariablyPair_of_two_primes_dvd_natCard [Finite G] {g h : G}
    (hg : (orderOf g).Prime) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpdvd : p ∣ Nat.card G) (hqdvd : q ∣ Nat.card G) (hgen : GeneratesInvariablyPair g h) :
    orderOf g ≠ orderOf h := by
  by_cases hpg : p = orderOf g
  · exact orderOf_ne_of_generatesInvariablyPair_of_prime_of_dvd_natCard hg hq
      (fun hqg ↦ hpq (hpg.trans hqg.symm)) hqdvd hgen
  · exact orderOf_ne_of_generatesInvariablyPair_of_prime_of_dvd_natCard hg hp hpg hpdvd hgen

/-- In a finite group `G` with `6 ∣ Nat.card G`, if `orderOf g` is prime and `(g, h)` generates
`G` invariably, then `orderOf g ≠ orderOf h`. -/
theorem orderOf_ne_of_generatesInvariablyPair_of_prime_of_six_dvd_natCard [Finite G] {g h : G}
    (hg : (orderOf g).Prime) (hdvd : 6 ∣ Nat.card G) (hgen : GeneratesInvariablyPair g h) :
    orderOf g ≠ orderOf h :=
  orderOf_ne_of_generatesInvariablyPair_of_two_primes_dvd_natCard hg Nat.prime_two Nat.prime_three
    (by decide) (dvd_trans ⟨3, rfl⟩ hdvd) (dvd_trans ⟨2, rfl⟩ hdvd) hgen

/-- Finite nilpotent characterization (Kantor–Lubotzky–Shalev): in a finite nilpotent group `G`,
an indexed family generates `G` invariably if and only if it generates `G` in the ordinary
sense. -/
theorem generatesInvariably_iff_closure_eq_top_of_isNilpotent [Finite G]
    [_root_.Group.IsNilpotent G] {g : ι → G} :
    GeneratesInvariably g ↔ Subgroup.closure (Set.range g) = ⊤ := by
  refine ⟨GeneratesInvariably.closure_range_eq_top, fun htop ↦ ?_⟩
  rw [generatesInvariably_iff_forall_isCoatom]
  intro M hM hall
  have hMnorm : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M
      _root_.Group.normalizerCondition_of_isNilpotent hM
  apply hM.1
  rw [eq_top_iff, ← htop, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, hx⟩ := hall i
  simpa [mul_assoc] using hMnorm.conj_mem _ hx x

/-- Finite nilpotent characterization for pairs: in a finite nilpotent group `G`, `(g, h)`
generates `G` invariably if and only if `{g, h}` generates `G` in the ordinary sense. -/
theorem generatesInvariablyPair_iff_closure_eq_top_of_isNilpotent [Finite G]
    [_root_.Group.IsNilpotent G] {g h : G} :
    GeneratesInvariablyPair g h ↔ Subgroup.closure ({g, h} : Set G) = ⊤ := by
  rw [generatesInvariablyPair_iff_generatesInvariably,
    generatesInvariably_iff_closure_eq_top_of_isNilpotent, range_vecPair]

end Obstructions

/-! ### Canonical positive and negative benchmarks -/

section Benchmarks

/-- In a finite group `G`, if `Nat.lcm (orderOf g) (orderOf h) = Nat.card G`, then `(g, h)`
generates `G` invariably. -/
theorem generatesInvariablyPair_of_lcm_orderOf_eq_natCard {G : Type*} [Group G] [Finite G]
    {g h : G} (hlcm : Nat.lcm (orderOf g) (orderOf h) = Nat.card G) :
    GeneratesInvariablyPair g h := by
  intro x y
  let H : Subgroup G := Subgroup.closure ({x⁻¹ * g * x, y⁻¹ * h * y} : Set G)
  let g' : H := ⟨x⁻¹ * g * x, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let h' : H := ⟨y⁻¹ * h * y, Subgroup.subset_closure (Set.mem_insert_of_mem _ (by simp))⟩
  have hg_ord : orderOf g' = orderOf g := by
    rw [Subgroup.orderOf_mk]
    simpa [MulAut.conj_apply] using (MulAut.conj x⁻¹).orderOf_eq g
  have hh_ord : orderOf h' = orderOf h := by
    rw [Subgroup.orderOf_mk]
    simpa [MulAut.conj_apply] using (MulAut.conj y⁻¹).orderOf_eq h
  have hdvd : Nat.card G ∣ Nat.card H := by
    rw [← hlcm]
    exact Nat.lcm_dvd (hg_ord ▸ orderOf_dvd_natCard g') (hh_ord ▸ orderOf_dvd_natCard h')
  have hle : Nat.card G ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos hdvd
  exact Subgroup.eq_top_of_card_eq H (le_antisymm (Subgroup.card_le_card_group H) hle)

/-- Positive nonabelian benchmark: `Equiv.Perm (Fin 3)` is invariably generated by two elements of
prime order (a transposition of order `2` and a `3`-cycle of order `3`). -/
theorem isInvariablyGeneratedByTwoPrimeOrder_perm_fin_three :
    IsInvariablyGeneratedByTwoPrimeOrder (Equiv.Perm (Fin 3)) := by
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let h : Equiv.Perm (Fin 3) := finRotate 3
  have hg : orderOf g = 2 := Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩
  have hh : orderOf h = 3 := by
    refine orderOf_eq_prime ?_ ?_
    · decide
    · decide
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  refine ⟨g, h, by rw [hg]; exact Nat.prime_two, by rw [hh]; exact Nat.prime_three,
    generatesInvariablyPair_of_lcm_orderOf_eq_natCard ?_⟩
  rw [hg, hh, hcard]
  decide

/-- Positive abelian benchmark: the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` is
invariably generated by two elements of prime order `2`. -/
theorem isInvariablyGeneratedByTwoPrimeOrder_zmod_two_prod :
    IsInvariablyGeneratedByTwoPrimeOrder (Multiplicative (ZMod 2 × ZMod 2)) := by
  let g : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let h : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have hg : orderOf g = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · decide
    · decide
  have hh : orderOf h = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · decide
    · decide
  refine ⟨g, h, by rw [hg]; exact Nat.prime_two, by rw [hh]; exact Nat.prime_two, ?_⟩
  rw [generatesInvariablyPair_iff_closure_pair_eq_top, eq_top_iff]
  rintro z -
  have hz : z = Multiplicative.ofAdd (Multiplicative.toAdd z) := rfl
  rw [hz]
  rcases Multiplicative.toAdd z with ⟨a, b⟩
  have hzmod : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hzmod a with rfl | rfl <;> rcases hzmod b with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton h))
  · exact Subgroup.subset_closure (Set.mem_insert g _)
  · have hmul : Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) = g * h := by decide
    rw [hmul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert g _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton h)))

private lemma prime_dvd_twenty_four_iff {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 24) :
    p = 2 ∨ p = 3 := by
  have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
  rw [h24] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)

private lemma exists_fixed_of_orderOf_eq_three_perm_fin_four {h : Equiv.Perm (Fin 4)}
    (hh : orderOf h = 3) : ∃ b : Fin 4, h b = b := by
  by_contra! hnofix
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let C : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers h
  have hCcard : Nat.card C = 3 ^ 1 := by
    rw [Nat.card_zpowers, hh, pow_one]
  have hmod := (IsPGroup.of_card hCcard).card_modEq_card_fixedPoints (Fin 4)
  have hempty : IsEmpty (MulAction.fixedPoints C (Fin 4)) :=
    ⟨fun ⟨b, hb⟩ ↦ hnofix b (hb ⟨h, Subgroup.mem_zpowers h⟩)⟩
  have hzero : Nat.card (MulAction.fixedPoints C (Fin 4)) = 0 :=
    Nat.card_eq_zero.mpr (Or.inl hempty)
  rw [Nat.card_fin, hzero] at hmod
  have hmod' : 4 % 3 = 0 % 3 := hmod
  omega

private lemma exists_ne_zero_ne_fin_four (a : Fin 4) : ∃ b : Fin 4, b ≠ 0 ∧ b ≠ a := by
  fin_cases a
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

private lemma eq_or_of_pairwise_ne_fin_four {a b c : Fin 4} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hba : b ≠ a) (hcb : c ≠ b) (hc0 : c ≠ 0) (hca : c ≠ a) (x : Fin 4) :
    x = 0 ∨ x = a ∨ x = b ∨ x = c := by
  simp only [Fin.ext_iff, Fin.val_zero] at ha0 hb0 hba hcb hc0 hca ⊢
  omega

private lemma exists_fixed_of_orderOf_eq_two_of_sign_neg_one_perm_fin_four
    {g : Equiv.Perm (Fin 4)} (hg : orderOf g = 2) (hsign : Equiv.Perm.sign g = -1) :
    ∃ a : Fin 4, g a = a := by
  by_contra! hnofix
  have hg2 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
  have hinv : ∀ x : Fin 4, g (g x) = x := fun x ↦ by
    simpa [sq] using Equiv.Perm.ext_iff.mp hg2 x
  have ha0 : g 0 ≠ 0 := hnofix 0
  obtain ⟨b, hb0, hba⟩ := exists_ne_zero_ne_fin_four (g 0)
  have hcb : g b ≠ b := hnofix b
  have hc0 : g b ≠ 0 := fun hc ↦ hba (by rw [← hinv b, hc])
  have hca : g b ≠ g 0 := fun hc ↦ hb0 (g.injective hc)
  have hdecomp : g = Equiv.swap 0 (g 0) * Equiv.swap b (g b) := by
    ext x
    rcases eq_or_of_pairwise_ne_fin_four ha0 hb0 hba hcb hc0 hca x with rfl | rfl | rfl | rfl
    · simp [Equiv.swap_apply_of_ne_of_ne hb0.symm hc0.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hba.symm hca.symm, hinv 0]
    · simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hc0 hca]
    · simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hba, hinv b]
  have hsign1 : Equiv.Perm.sign g = 1 := by
    rw [hdecomp, map_mul, Equiv.Perm.sign_swap ha0.symm, Equiv.Perm.sign_swap hcb.symm]
    decide
  rw [hsign1] at hsign
  exact absurd hsign (by decide)

private lemma not_generatesInvariablyPair_of_orderOf_two_three_perm_fin_four
    {g h : Equiv.Perm (Fin 4)} (hg : orderOf g = 2) (hh : orderOf h = 3) :
    ¬ GeneratesInvariablyPair g h := by
  have hh_sign : Equiv.Perm.sign h = 1 := by
    have hpow : (Equiv.Perm.sign h) ^ 3 = 1 := by
      rw [← map_pow, ← hh, pow_orderOf_eq_one, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign h) with hs | hs
    · exact hs
    · exfalso
      rw [hs] at hpow
      exact absurd hpow (by decide)
  have hh_alt : h ∈ alternatingGroup (Fin 4) := Equiv.Perm.mem_alternatingGroup.mpr hh_sign
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg_sign | hg_sign
  · have hg_alt : g ∈ alternatingGroup (Fin 4) := Equiv.Perm.mem_alternatingGroup.mpr hg_sign
    have halt_ne : alternatingGroup (Fin 4) ≠ ⊤ := by
      intro htop
      have hmem : Equiv.swap (0 : Fin 4) 1 ∈ alternatingGroup (Fin 4) :=
        htop ▸ Subgroup.mem_top _
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at hmem
      exact absurd hmem (by decide)
    exact not_generatesInvariablyPair_of_ne_top_of_mem_conj halt_ne (x := 1) (y := 1)
      (by simpa using hg_alt) (by simpa using hh_alt)
  · obtain ⟨a, ha⟩ := exists_fixed_of_orderOf_eq_two_of_sign_neg_one_perm_fin_four hg hg_sign
    obtain ⟨b, hb⟩ := exists_fixed_of_orderOf_eq_three_perm_fin_four hh
    have hstab_ne : MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) ≠ ⊤ := by
      intro htop
      have hmem : Equiv.swap (0 : Fin 4) 1 ∈
          MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) := htop ▸ Subgroup.mem_top _
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.swap_apply_left] at hmem
      exact absurd hmem (by decide)
    have horb : ∀ x : Fin 4, x ∈ MulAction.orbit (Equiv.Perm (Fin 4)) (0 : Fin 4) :=
      fun x ↦ ⟨Equiv.swap 0 x, Equiv.swap_apply_left 0 x⟩
    exact not_generatesInvariablyPair_of_mulAction_orbit hstab_ne
      ⟨a, horb a, ha⟩ ⟨b, horb b, hb⟩

/-- Negative nonabelian benchmark: `Equiv.Perm (Fin 4)` is not invariably generated by two
elements of prime order. -/
theorem not_isInvariablyGeneratedByTwoPrimeOrder_perm_fin_four :
    ¬ IsInvariablyGeneratedByTwoPrimeOrder (Equiv.Perm (Fin 4)) := by
  rintro ⟨g, h, hgp, hhp, hgen⟩
  have hcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hne : orderOf g ≠ orderOf h :=
    orderOf_ne_of_generatesInvariablyPair_of_prime_of_six_dvd_natCard hgp
      (by rw [hcard]; decide) hgen
  have hg23 : orderOf g = 2 ∨ orderOf g = 3 :=
    prime_dvd_twenty_four_iff hgp (hcard ▸ orderOf_dvd_natCard g)
  have hh23 : orderOf h = 2 ∨ orderOf h = 3 :=
    prime_dvd_twenty_four_iff hhp (hcard ▸ orderOf_dvd_natCard h)
  rcases hg23 with hg2 | hg3
  · rcases hh23 with hh2 | hh3
    · exact hne (hg2.trans hh2.symm)
    · exact not_generatesInvariablyPair_of_orderOf_two_three_perm_fin_four hg2 hh3 hgen
  · rcases hh23 with hh2 | hh3
    · exact not_generatesInvariablyPair_of_orderOf_two_three_perm_fin_four hh2 hg3 hgen.symm
    · exact hne (hg3.trans hh3.symm)

end Benchmarks

end Group

end PaperLib
