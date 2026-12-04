module

public import PaperLib.GroupTheory.Holomorph.Basic
public import PaperLib.GroupTheory.Holomorph.RegularSubgroup

/-!
# Bijective Crossed Homomorphisms, Regular Embeddings, and Byott's Translation

Building on regular subgroups of `Holomorph N` (`Holomorph.IsRegularSubgroup` in
`PaperLib.GroupTheory.Holomorph.RegularSubgroup`), this module develops the algebraic and
enumerative bridge between regular subgroups of the holomorph and Greither--Pareigis Hopf--Galois
structures:

1. **Complementarity and isomorphism transport**: `IsRegularSubgroup H` holds if and only if `H`
   is a subgroup complement to `Holomorph.autSubgroup N` in `Holomorph N` (for finite `N`,
   equivalently `Disjoint H (autSubgroup N)` and `Nat.card H = Nat.card N`), and regularity is
   invariant under `Holomorph.congr e` for any group isomorphism `e : N ≃* N'`.
2. **Regular embeddings and bijective crossed homomorphisms**: a homomorphism
   `φ : G →* Holomorph N` is a regular embedding (`IsRegularEmbedding φ`) when `φ` is injective
   and `φ.range` is regular, equivalently when `g ↦ (φ g).left` is bijective. Under Tsang's
   correspondence, regular embeddings and regular subgroups `H ∈ regularSubgroups G N` are
   classified by bijective crossed homomorphisms ($1$-cocycles) `g : G → N` twisted by
   `f : G →* MulAut N`, and by a theorem of Tsang and Qin the preimage `g ⁻¹' M` of any
   characteristic subgroup `M ≤ N` is realizable inside `Holomorph M`.
3. **Byott's Translation Theorem and orbit-stabilizer counts**: double counting bijections
   `β : G ≃ N` conjugating left translations of `G` into `Holomorph.toPerm` yields
   \[
     e(G, N) \cdot \lvert\mathrm{Aut}(N)\rvert = e'(G, N) \cdot \lvert\mathrm{Aut}(G)\rvert
   \]
   (`hopfGaloisCount_mul_card_mulAut`), relating the Greither--Pareigis count `hopfGaloisCount G N`
   to the holomorph regular subgroup count `regularSubgroupCount G N`, together with the
   orbit-stabilizer count
   `regularEmbeddingCount G N = regularSubgroupCount G N * Nat.card (MulAut G)`
   and isomorphism invariance of realizability and counts.

## Main declarations

* `Holomorph.isRegularSubgroup_iff_isComplement'_autSubgroup`,
  `Holomorph.isRegularSubgroup_iff_disjoint_autSubgroup_and_card_eq`,
  `Holomorph.isRegularSubgroup_map_congr`: complementarity, finite disjointness/cardinality, and
  isomorphism transport for regular subgroups of `Holomorph N`.
* `Holomorph.IsRegularEmbedding`, `Holomorph.isRegularEmbedding_iff_bijective_left`,
  `Holomorph.isRegularEmbedding_iff_ker_left_trivial`,
  `Holomorph.IsRegularEmbedding.comp_mulEquiv`, `Holomorph.IsRegularEmbedding.congr_comp`: regular
  embeddings $G \to \mathrm{Hol}(N)$ and their characterizations and transport laws.
* `Holomorph.IsRegularPermSubgroup`, `Holomorph.hopfGaloisSubgroups`, `Holomorph.hopfGaloisCount`,
  `Holomorph.regularSubgroups`, `Holomorph.regularSubgroupCount`, `Holomorph.regularEmbeddings`,
  `Holomorph.regularEmbeddingCount`, `Holomorph.IsRealizable`: Greither--Pareigis regular
  permutation subgroups, Byott's counts $e(G, N)$ and $e'(G, N)$, and realizability.
* `Holomorph.IsCrossedHom`, `Holomorph.IsBijectiveCrossedHom`, `Holomorph.ofCrossedHom`,
  `Holomorph.isRegularEmbedding_ofCrossedHom_iff`,
  `Holomorph.mem_regularSubgroups_iff_exists_bijectiveCrossedHom`,
  `Holomorph.IsBijectiveCrossedHom.characteristicPreimage`,
  `Holomorph.IsBijectiveCrossedHom.isRealizable_characteristicPreimage`: crossed homomorphisms,
  graph embeddings, classification of regular subgroups, and characteristic preimage realizability.
* `Holomorph.hopfGaloisCount_mul_card_mulAut`,
  `Holomorph.card_mulAut_dvd_regularSubgroupCount_mul`, `Holomorph.hopfGaloisCount_eq`,
  `Holomorph.regularEmbeddingCount_eq`, `Holomorph.regularEmbeddingCount_eq_hopfGaloisCount_mul`:
  Byott's Translation Theorem and regular-embedding orbit-stabilizer count.
* `Holomorph.isRealizable_iff_regularSubgroupCount_ne_zero`,
  `Holomorph.isRealizable_iff_hopfGaloisCount_ne_zero`,
  `Holomorph.isRealizable_iff_exists_bijectiveCrossedHom`, `Holomorph.isRealizable_self`,
  `Holomorph.regularSubgroupCount_congr`, `Holomorph.regularEmbeddingCount_congr`,
  `Holomorph.hopfGaloisCount_congr`, `Holomorph.isRealizable_congr`: realizability criteria and
  isomorphism invariance.
-/

public section

namespace Holomorph

/-! ### Complementarity and isomorphism transport for regular subgroups -/

section RegularSubgroupComplement

variable {N : Type*} [Group N]

/-- A subgroup `H` of `Holomorph N` is regular if and only if `H` is a subgroup complement to
`Holomorph.autSubgroup N` in `Holomorph N`. -/
theorem isRegularSubgroup_iff_isComplement'_autSubgroup (H : Subgroup (Holomorph N)) :
    IsRegularSubgroup H ↔ H.IsComplement' (autSubgroup N) := by
  rw [isRegularSubgroup_iff_bijective_projLeft, Subgroup.isComplement'_def,
    Subgroup.isComplement_iff_bijective]
  simp_rw [projLeft_def]
  constructor
  · intro hbij
    constructor
    · rintro ⟨h₁, a₁⟩ ⟨h₂, a₂⟩ heq
      have hleft : (h₁ : Holomorph N).left = (h₂ : Holomorph N).left := by
        have h' := congrArg SemidirectProduct.left heq
        simpa [mul_left, (mem_autSubgroup_iff _).mp a₁.2,
          (mem_autSubgroup_iff _).mp a₂.2] using h'
      have hh : h₁ = h₂ := hbij.1 hleft
      subst hh
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
    · intro z
      obtain ⟨h, hh⟩ := hbij.2 z.left
      have ha : SemidirectProduct.inr ((h : Holomorph N).right⁻¹ * z.right) ∈ autSubgroup N :=
        (mem_autSubgroup_iff _).mpr rfl
      refine ⟨(h, ⟨_, ha⟩), SemidirectProduct.ext ?_ ?_⟩
      · simpa [mul_left] using hh
      · simp
  · intro hbij
    constructor
    · intro h₁ h₂ hleft
      let α : MulAut N := (h₁ : Holomorph N).right⁻¹ * (h₂ : Holomorph N).right
      have ha : SemidirectProduct.inr α ∈ autSubgroup N := (mem_autSubgroup_iff _).mpr rfl
      have hmul : (h₁ : Holomorph N) * (⟨SemidirectProduct.inr α, ha⟩ : autSubgroup N) =
          (h₂ : Holomorph N) * 1 := by
        apply SemidirectProduct.ext
        · simpa [mul_left] using hleft
        · simp [α]
      exact (Prod.ext_iff.mp (hbij.1 (a₁ := (h₁, ⟨_, ha⟩)) (a₂ := (h₂, 1)) hmul)).1
    · intro n
      obtain ⟨⟨h, a⟩, ha⟩ := hbij.2 (SemidirectProduct.inl n)
      refine ⟨h, ?_⟩
      have h' := congrArg SemidirectProduct.left ha
      simpa [mul_left, (mem_autSubgroup_iff _).mp a.2] using h'

/-- When `N` is finite, a subgroup `H` of `Holomorph N` is regular if and only if `H` is disjoint
from `Holomorph.autSubgroup N` and `Nat.card H = Nat.card N`. -/
theorem isRegularSubgroup_iff_disjoint_autSubgroup_and_card_eq [Finite N]
    (H : Subgroup (Holomorph N)) :
    IsRegularSubgroup H ↔ Disjoint H (autSubgroup N) ∧ Nat.card H = Nat.card N := by
  rw [isRegularSubgroup_iff_isComplement'_autSubgroup,
    Subgroup.isComplement'_iff_card_mul_and_disjoint, card_autSubgroup, card_eq, and_comm]
  refine and_congr_right fun hdisj ↦ ?_
  have hpos : 0 < Nat.card (MulAut N) := Nat.card_pos
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hpos h,
    fun h ↦ congrArg (· * Nat.card (MulAut N)) h⟩

/-- Regularity of subgroups in `Holomorph` is preserved by the isomorphism `Holomorph.congr e`
induced by a group isomorphism `e : N ≃* N'`. -/
theorem isRegularSubgroup_map_congr {N' : Type*} [Group N'] (e : N ≃* N')
    (H : Subgroup (Holomorph N)) :
    IsRegularSubgroup (H.map (congr e).toMonoidHom) ↔ IsRegularSubgroup H := by
  rw [isRegularSubgroup_iff_bijective_projLeft, isRegularSubgroup_iff_bijective_projLeft]
  let φ : H ≃ H.map (congr e).toMonoidHom := ((congr e).subgroupMap H).toEquiv
  have hcomp :
      (fun k : H.map (congr e).toMonoidHom ↦ projLeft (k : Holomorph N')) ∘ φ =
        e.toEquiv ∘ (fun h : H ↦ projLeft (h : Holomorph N)) := by
    ext h
    change ((congr e (h : Holomorph N)).left) = e (h : Holomorph N).left
    simp
  rw [← Equiv.bijective_comp φ, hcomp, e.toEquiv.comp_bijective]

end RegularSubgroupComplement

/-! ### Regular embeddings into `Holomorph N` -/

section RegularEmbedding

variable {G N : Type*} [Group G] [Group N]

private lemma left_inv_mul_eq_one_iff (u v : Holomorph N) :
    (u⁻¹ * v).left = 1 ↔ u.left = v.left := by
  rw [mul_left, inv_left, SemidirectProduct.inv_right, ← map_mul, MulEquiv.map_eq_one_iff,
    inv_mul_eq_one]

/-- A group homomorphism `φ : G →* Holomorph N` is a **regular embedding** if it is injective and
its range `φ.range` is a regular subgroup of `Holomorph N`. -/
def IsRegularEmbedding (φ : G →* Holomorph N) : Prop :=
  Function.Injective φ ∧ IsRegularSubgroup φ.range

/-- Definitional unfolding of `Holomorph.IsRegularEmbedding`. -/
theorem isRegularEmbedding_def (φ : G →* Holomorph N) :
    IsRegularEmbedding φ = (Function.Injective φ ∧ IsRegularSubgroup φ.range) := by
  rfl

/-- Logical characterization of `Holomorph.IsRegularEmbedding`. -/
theorem isRegularEmbedding_iff (φ : G →* Holomorph N) :
    IsRegularEmbedding φ ↔ Function.Injective φ ∧ IsRegularSubgroup φ.range := by
  rfl

/-- A regular embedding is an injective homomorphism. -/
theorem IsRegularEmbedding.injective {φ : G →* Holomorph N} (hφ : IsRegularEmbedding φ) :
    Function.Injective φ :=
  hφ.1

/-- The range of a regular embedding is a regular subgroup of `Holomorph N`. -/
theorem IsRegularEmbedding.isRegularSubgroup_range {φ : G →* Holomorph N}
    (hφ : IsRegularEmbedding φ) : IsRegularSubgroup φ.range :=
  hφ.2

/-- A homomorphism `φ : G →* Holomorph N` is a regular embedding if and only if the left-coordinate
map `g ↦ (φ g).left` is bijective. -/
theorem isRegularEmbedding_iff_bijective_left (φ : G →* Holomorph N) :
    IsRegularEmbedding φ ↔ Function.Bijective fun g : G ↦ (φ g).left := by
  have hcomp :
      (fun h : φ.range ↦ (h : Holomorph N).left) ∘ φ.rangeRestrict =
        fun g : G ↦ (φ g).left := rfl
  constructor
  · rintro ⟨hinj, hreg⟩
    rw [← hcomp]
    have hrr : Function.Bijective φ.rangeRestrict :=
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    exact (isRegularSubgroup_iff_bijective_projLeft _).mp hreg |>.comp hrr
  · intro hbij
    have hinj : Function.Injective φ := fun a b hab ↦ hbij.1 (congrArg SemidirectProduct.left hab)
    have hrr : Function.Bijective φ.rangeRestrict :=
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    refine ⟨hinj, (isRegularSubgroup_iff_bijective_projLeft _).mpr ?_⟩
    rw [← hcomp] at hbij
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact congrArg (φ.rangeRestrict) (hbij.1 hab), fun y ↦ by
        obtain ⟨x, hx⟩ := hbij.2 y
        exact ⟨φ.rangeRestrict x, hx⟩⟩

/-- For finite groups `G` and `N` of equal cardinality, a homomorphism `φ : G →* Holomorph N` is a
regular embedding if and only if `(φ g).left = 1` implies `g = 1`. -/
theorem isRegularEmbedding_iff_ker_left_trivial [Finite N]
    (hcard : Nat.card G = Nat.card N) (φ : G →* Holomorph N) :
    IsRegularEmbedding φ ↔ ∀ g : G, (φ g).left = 1 → g = 1 := by
  rw [isRegularEmbedding_iff_bijective_left, Nat.bijective_iff_injective_and_card,
    and_iff_left hcard]
  constructor
  · intro hinj g hg
    exact hinj (hg.trans (by simp))
  · intro htriv a b hab
    have hmul : (φ (a⁻¹ * b)).left = 1 := by
      rw [map_mul, map_inv, left_inv_mul_eq_one_iff]
      exact hab
    exact inv_mul_eq_one.mp (htriv _ hmul)

/-- Precomposing a regular embedding `φ : G →* Holomorph N` with a group isomorphism `e : G' ≃* G`
yields a regular embedding `G' →* Holomorph N`. -/
theorem IsRegularEmbedding.comp_mulEquiv {G' : Type*} [Group G'] {φ : G →* Holomorph N}
    (hφ : IsRegularEmbedding φ) (e : G' ≃* G) :
    IsRegularEmbedding (φ.comp e.toMonoidHom) := by
  rw [isRegularEmbedding_iff_bijective_left] at hφ ⊢
  exact hφ.comp e.bijective

/-- Postcomposing a regular embedding `φ : G →* Holomorph N` with `Holomorph.congr e` for a group
isomorphism `e : N ≃* N'` yields a regular embedding `G →* Holomorph N'`. -/
theorem IsRegularEmbedding.congr_comp {N' : Type*} [Group N'] {φ : G →* Holomorph N}
    (hφ : IsRegularEmbedding φ) (e : N ≃* N') :
    IsRegularEmbedding ((congr e).toMonoidHom.comp φ) := by
  rw [isRegularEmbedding_iff_bijective_left] at hφ ⊢
  have hcomp :
      (fun g : G ↦ (((congr e).toMonoidHom.comp φ) g).left) =
        e ∘ (fun g : G ↦ (φ g).left) := by
    ext g
    simp
  rw [hcomp]
  exact e.bijective.comp hφ

end RegularEmbedding

/-! ### Regular permutation subgroups, Byott's counts, and realizability -/

section Definitions

/-- A subgroup `M` of `Equiv.Perm G` is a **regular permutation subgroup** if for every `x y : G`
there exists a unique permutation `σ : M` sending `x` to `y`. -/
def IsRegularPermSubgroup {G : Type*} (M : Subgroup (Equiv.Perm G)) : Prop :=
  ∀ x y : G, ∃! σ : M, (σ : Equiv.Perm G) x = y

/-- Definitional unfolding of `Holomorph.IsRegularPermSubgroup`. -/
theorem isRegularPermSubgroup_def {G : Type*} (M : Subgroup (Equiv.Perm G)) :
    IsRegularPermSubgroup M = ∀ x y : G, ∃! σ : M, (σ : Equiv.Perm G) x = y := by
  rfl

/-- A subgroup `M` of `Equiv.Perm G` (for a group `G`) is a regular permutation subgroup if and
only if evaluation at `1 : G` gives a bijection `M → G`. -/
theorem isRegularPermSubgroup_iff_bijective_eval_one {G : Type*} [Group G]
    (M : Subgroup (Equiv.Perm G)) :
    IsRegularPermSubgroup M ↔ Function.Bijective fun σ : M ↦ (σ : Equiv.Perm G) 1 := by
  constructor
  · intro hreg
    exact (Function.bijective_iff_existsUnique _).mpr (hreg 1)
  · intro hbij x y
    obtain ⟨σ₀, hσ₀⟩ := hbij.2 x
    have hcomp : Function.Bijective fun σ : M ↦ (σ : Equiv.Perm G) x := by
      have heq : (fun σ : M ↦ (σ : Equiv.Perm G) x) =
          (fun τ : M ↦ (τ : Equiv.Perm G) 1) ∘ Equiv.mulRight σ₀ := by
        ext σ
        simp [hσ₀]
      rw [heq]
      exact hbij.comp (Equiv.mulRight σ₀).bijective
    exact hcomp.existsUnique y

/-- The set of Greither--Pareigis Hopf--Galois subgroups for `(G, N)`: regular permutation
subgroups `M` of `Equiv.Perm G` normalized by `Holomorph.leftRegSubgroup G` and isomorphic to
`N`. -/
def hopfGaloisSubgroups (G N : Type*) [Group G] [Group N] : Set (Subgroup (Equiv.Perm G)) :=
  {M : Subgroup (Equiv.Perm G) |
    IsRegularPermSubgroup M ∧
      leftRegSubgroup G ≤ Subgroup.normalizer (M : Set (Equiv.Perm G)) ∧
      Nonempty (N ≃* M)}

/-- Membership characterization for `Holomorph.hopfGaloisSubgroups`. -/
@[simp, grind =]
theorem mem_hopfGaloisSubgroups_iff {G N : Type*} [Group G] [Group N]
    (M : Subgroup (Equiv.Perm G)) :
    M ∈ hopfGaloisSubgroups G N ↔
      IsRegularPermSubgroup M ∧
        leftRegSubgroup G ≤ Subgroup.normalizer (M : Set (Equiv.Perm G)) ∧
        Nonempty (N ≃* M) := by
  rfl

/-- Byott's count `e(G, N)`: the number of Greither--Pareigis regular permutation subgroups of
`Equiv.Perm G` normalized by `Holomorph.leftRegSubgroup G` and isomorphic to `N`. -/
noncomputable def hopfGaloisCount (G N : Type*) [Group G] [Group N] : ℕ :=
  Nat.card (hopfGaloisSubgroups G N)

/-- Definitional unfolding of `Holomorph.hopfGaloisCount`. -/
theorem hopfGaloisCount_def (G N : Type*) [Group G] [Group N] :
    hopfGaloisCount G N = Nat.card (hopfGaloisSubgroups G N) := by
  rfl

/-- The set of regular subgroups of `Holomorph N` isomorphic to `G`. -/
def regularSubgroups (G N : Type*) [Group G] [Group N] : Set (Subgroup (Holomorph N)) :=
  {H : Subgroup (Holomorph N) | IsRegularSubgroup H ∧ Nonempty (G ≃* H)}

/-- Membership characterization for `Holomorph.regularSubgroups`. -/
@[simp, grind =]
theorem mem_regularSubgroups_iff {G N : Type*} [Group G] [Group N]
    (H : Subgroup (Holomorph N)) :
    H ∈ regularSubgroups G N ↔ IsRegularSubgroup H ∧ Nonempty (G ≃* H) := by
  rfl

/-- Byott's count `e'(G, N)`: the number of regular subgroups of `Holomorph N` isomorphic to `G`. -/
noncomputable def regularSubgroupCount (G N : Type*) [Group G] [Group N] : ℕ :=
  Nat.card (regularSubgroups G N)

/-- Definitional unfolding of `Holomorph.regularSubgroupCount`. -/
theorem regularSubgroupCount_def (G N : Type*) [Group G] [Group N] :
    regularSubgroupCount G N = Nat.card (regularSubgroups G N) := by
  rfl

/-- The set of regular embeddings `G →* Holomorph N`. -/
def regularEmbeddings (G N : Type*) [Group G] [Group N] : Set (G →* Holomorph N) :=
  {φ : G →* Holomorph N | IsRegularEmbedding φ}

/-- Membership characterization for `Holomorph.regularEmbeddings`. -/
@[simp, grind =]
theorem mem_regularEmbeddings_iff {G N : Type*} [Group G] [Group N] (φ : G →* Holomorph N) :
    φ ∈ regularEmbeddings G N ↔ IsRegularEmbedding φ := by
  rfl

/-- The number of regular embeddings `G →* Holomorph N`. -/
noncomputable def regularEmbeddingCount (G N : Type*) [Group G] [Group N] : ℕ :=
  Nat.card (regularEmbeddings G N)

/-- Definitional unfolding of `Holomorph.regularEmbeddingCount`. -/
theorem regularEmbeddingCount_def (G N : Type*) [Group G] [Group N] :
    regularEmbeddingCount G N = Nat.card (regularEmbeddings G N) := by
  rfl

/-- A group `G` is **realizable** inside `Holomorph N` if `Holomorph N` contains a regular subgroup
isomorphic to `G`. -/
def IsRealizable (G N : Type*) [Group G] [Group N] : Prop :=
  (regularSubgroups G N).Nonempty

/-- Definitional unfolding of `Holomorph.IsRealizable`. -/
theorem isRealizable_def (G N : Type*) [Group G] [Group N] :
    IsRealizable G N = (regularSubgroups G N).Nonempty := by
  rfl

/-- Logical characterization of `Holomorph.IsRealizable`. -/
theorem isRealizable_iff (G N : Type*) [Group G] [Group N] :
    IsRealizable G N ↔ (regularSubgroups G N).Nonempty := by
  rfl

end Definitions

/-! ### Bijective crossed homomorphisms and Tsang--Qin characteristic preimages -/

section CrossedHom

variable {G N : Type*} [Group G] [Group N]

/-- A map `g : G → N` is a **crossed homomorphism** ($1$-cocycle) with respect to a group
homomorphism `f : G →* MulAut N` if `g (a * b) = g a * f a (g b)` for all `a, b : G`. -/
def IsCrossedHom (f : G →* MulAut N) (g : G → N) : Prop :=
  ∀ a b : G, g (a * b) = g a * f a (g b)

/-- Definitional unfolding of `Holomorph.IsCrossedHom`. -/
theorem isCrossedHom_def (f : G →* MulAut N) (g : G → N) :
    IsCrossedHom f g = ∀ a b : G, g (a * b) = g a * f a (g b) := by
  rfl

/-- Logical characterization of `Holomorph.IsCrossedHom`. -/
theorem isCrossedHom_iff (f : G →* MulAut N) (g : G → N) :
    IsCrossedHom f g ↔ ∀ a b : G, g (a * b) = g a * f a (g b) := by
  rfl

/-- A crossed homomorphism maps `1` to `1`. -/
theorem IsCrossedHom.map_one {f : G →* MulAut N} {g : G → N} (hg : IsCrossedHom f g) :
    g 1 = 1 := by
  have h1 : g 1 = g 1 * g 1 := by
    simpa using hg 1 1
  exact left_eq_mul.mp h1

/-- A crossed homomorphism satisfies `g a⁻¹ = f a⁻¹ (g a)⁻¹` for every `a : G`. -/
theorem IsCrossedHom.map_inv {f : G →* MulAut N} {g : G → N} (hg : IsCrossedHom f g) (a : G) :
    g a⁻¹ = f a⁻¹ (g a)⁻¹ := by
  have hmul : g a⁻¹ * f a⁻¹ (g a) = 1 := by
    rw [← hg a⁻¹ a, inv_mul_cancel, hg.map_one]
  rw [eq_inv_of_mul_eq_one_left hmul, ← _root_.map_inv (f a⁻¹) (g a)]

/-- A **bijective crossed homomorphism** is a crossed homomorphism `g : G → N` with respect to
`f : G →* MulAut N` such that `g` is bijective. -/
def IsBijectiveCrossedHom (f : G →* MulAut N) (g : G → N) : Prop :=
  IsCrossedHom f g ∧ Function.Bijective g

/-- Definitional unfolding of `Holomorph.IsBijectiveCrossedHom`. -/
theorem isBijectiveCrossedHom_def (f : G →* MulAut N) (g : G → N) :
    IsBijectiveCrossedHom f g = (IsCrossedHom f g ∧ Function.Bijective g) := by
  rfl

/-- Logical characterization of `Holomorph.IsBijectiveCrossedHom`. -/
theorem isBijectiveCrossedHom_iff (f : G →* MulAut N) (g : G → N) :
    IsBijectiveCrossedHom f g ↔ IsCrossedHom f g ∧ Function.Bijective g := by
  rfl

/-- The graph homomorphism `G →* Holomorph N` associated with a crossed homomorphism `(f, g)`,
sending `a ↦ ⟨g a, f a⟩`. -/
def ofCrossedHom (f : G →* MulAut N) (g : G → N) (hg : IsCrossedHom f g) : G →* Holomorph N where
  toFun a := ⟨g a, f a⟩
  map_one' := SemidirectProduct.ext hg.map_one (map_one f)
  map_mul' a b := SemidirectProduct.ext (hg a b) (map_mul f a b)

@[simp, grind =]
theorem ofCrossedHom_left (f : G →* MulAut N) (g : G → N) (hg : IsCrossedHom f g) (a : G) :
    (ofCrossedHom f g hg a).left = g a := by
  rfl

@[simp, grind =]
theorem ofCrossedHom_right (f : G →* MulAut N) (g : G → N) (hg : IsCrossedHom f g) (a : G) :
    (ofCrossedHom f g hg a).right = f a := by
  rfl

/-- The graph homomorphism `Holomorph.ofCrossedHom f g hg` is a regular embedding if and only if
`g` is bijective. -/
theorem isRegularEmbedding_ofCrossedHom_iff (f : G →* MulAut N) (g : G → N)
    (hg : IsCrossedHom f g) :
    IsRegularEmbedding (ofCrossedHom f g hg) ↔ Function.Bijective g := by
  rw [isRegularEmbedding_iff_bijective_left]
  simp only [ofCrossedHom_left]

/-- **Tsang's classification of regular subgroups**: a subgroup `H ≤ Holomorph N` belongs to
`Holomorph.regularSubgroups G N` if and only if `H` is the range of `Holomorph.ofCrossedHom f g hg`
for some bijective crossed homomorphism `(f, g)`. -/
theorem mem_regularSubgroups_iff_exists_bijectiveCrossedHom (H : Subgroup (Holomorph N)) :
    H ∈ regularSubgroups G N ↔
      ∃ (f : G →* MulAut N) (g : G → N) (hg : IsCrossedHom f g),
        Function.Bijective g ∧ H = (ofCrossedHom f g hg).range := by
  constructor
  · rintro ⟨hreg, ⟨e⟩⟩
    let φ : G →* Holomorph N := H.subtype.comp e.toMonoidHom
    let f : G →* MulAut N := SemidirectProduct.rightHom.comp φ
    let g : G → N := fun a ↦ (φ a).left
    have hg : IsCrossedHom f g := fun a b ↦ by
      simp only [g, map_mul, mul_left]
      rfl
    have hbij : Function.Bijective g :=
      ((isRegularSubgroup_iff_bijective_projLeft H).mp hreg).comp e.bijective
    refine ⟨f, g, hg, hbij, ?_⟩
    have hφ : ofCrossedHom f g hg = φ := by
      ext a
      · simp [g]
      · rfl
    rw [hφ]
    ext z
    constructor
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, by simp [φ]⟩
    · rintro ⟨a, rfl⟩
      exact (e a).2
  · rintro ⟨f, g, hg, hbij, rfl⟩
    have hreg : IsRegularEmbedding (ofCrossedHom f g hg) :=
      (isRegularEmbedding_ofCrossedHom_iff f g hg).mpr hbij
    exact ⟨hreg.isRegularSubgroup_range, ⟨MonoidHom.ofInjective hreg.injective⟩⟩

end CrossedHom

section CrossedHomExplicit

/-- A group `G` is realizable inside `Holomorph N` if and only if there exists a bijective crossed
homomorphism from `G` to `N`. -/
theorem isRealizable_iff_exists_bijectiveCrossedHom (G N : Type*) [Group G] [Group N] :
    IsRealizable G N ↔ ∃ (f : G →* MulAut N) (g : G → N), IsBijectiveCrossedHom f g := by
  rw [isRealizable_iff]
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨f, g, hg, hbij, -⟩ := (mem_regularSubgroups_iff_exists_bijectiveCrossedHom H).mp hH
    exact ⟨f, g, hg, hbij⟩
  · rintro ⟨f, g, hg, hbij⟩
    exact ⟨(ofCrossedHom f g hg).range,
      (mem_regularSubgroups_iff_exists_bijectiveCrossedHom _).mpr ⟨f, g, hg, hbij, rfl⟩⟩

end CrossedHomExplicit

section CrossedHom

variable {G N : Type*} [Group G] [Group N]

namespace IsBijectiveCrossedHom

/-- Given a bijective crossed homomorphism `(f, g)` from `G` to `N` and a characteristic subgroup
`M` of `N`, the preimage `g ⁻¹' (M : Set N)` is a subgroup of `G`. -/
def characteristicPreimage (f : G →* MulAut N) (g : G → N) (hg : IsBijectiveCrossedHom f g)
    (M : Subgroup N) [M.Characteristic] : Subgroup G where
  carrier := g ⁻¹' (M : Set N)
  one_mem' := by
    change g 1 ∈ M
    rw [hg.1.map_one]
    exact M.one_mem
  mul_mem' {a b} ha hb := by
    change g (a * b) ∈ M
    rw [hg.1 a b]
    exact M.mul_mem ha (Subgroup.characteristic_iff_le_comap.mp inferInstance (f a) hb)
  inv_mem' {a} ha := by
    change g a⁻¹ ∈ M
    rw [hg.1.map_inv]
    exact Subgroup.characteristic_iff_le_comap.mp inferInstance (f a⁻¹) (M.inv_mem ha)

end IsBijectiveCrossedHom

@[simp, grind =]
theorem mem_characteristicPreimage_iff (f : G →* MulAut N) (g : G → N)
    (hg : IsBijectiveCrossedHom f g) (M : Subgroup N) [M.Characteristic] (a : G) :
    a ∈ IsBijectiveCrossedHom.characteristicPreimage f g hg M ↔ g a ∈ M := by
  rfl

namespace IsBijectiveCrossedHom

/-- For a bijective crossed homomorphism `(f, g)` from `G` to `N` and a characteristic subgroup
`M` of `N`, `f` and `g` restrict to a bijective crossed homomorphism from
`characteristicPreimage f g hg M` to `M`. -/
theorem isBijectiveCrossedHom_characteristicPreimage (f : G →* MulAut N) (g : G → N)
    (hg : IsBijectiveCrossedHom f g) (M : Subgroup N) [M.Characteristic] :
    IsBijectiveCrossedHom
      ((MulAut.characteristic M).comp (f.comp (characteristicPreimage f g hg M).subtype))
      (fun x ↦ ⟨g x, (mem_characteristicPreimage_iff f g hg M x).mp x.2⟩) := by
  refine ⟨fun x y ↦ Subtype.ext ?_, ?_, ?_⟩
  · exact hg.1 (x : G) (y : G)
  · intro x y hxy
    exact Subtype.ext (hg.2.1 (congrArg Subtype.val hxy))
  · intro m
    obtain ⟨a, ha⟩ := hg.2.2 (m : N)
    have haM : a ∈ characteristicPreimage f g hg M :=
      (mem_characteristicPreimage_iff f g hg M a).mpr (ha ▸ m.2)
    exact ⟨⟨a, haM⟩, Subtype.ext ha⟩

/-- **Tsang--Qin characteristic preimage realizability**: if `(f, g)` is a bijective crossed
homomorphism from `G` to `N` and `M` is a characteristic subgroup of `N`, then the subgroup
`characteristicPreimage f g hg M` is realizable inside `Holomorph M`. -/
theorem isRealizable_characteristicPreimage (f : G →* MulAut N) (g : G → N)
    (hg : IsBijectiveCrossedHom f g) (M : Subgroup N) [M.Characteristic] :
    IsRealizable (characteristicPreimage f g hg M) M :=
  (isRealizable_iff_exists_bijectiveCrossedHom _ _).mpr
    ⟨_, _, isBijectiveCrossedHom_characteristicPreimage f g hg M⟩

end IsBijectiveCrossedHom

end CrossedHom

/-! ### Byott's translation theorem and orbit-stabilizer counts -/

section ByottTranslation

private lemma mulLeft_injective (G : Type*) [Group G] :
    Function.Injective (MulAction.toPermHom G G) := by
  intro a b hab
  have h1 := Equiv.Perm.ext_iff.mp hab 1
  simpa using h1

private noncomputable def mulEquivLeftRegSubgroup (G : Type*) [Group G] :
    G ≃* leftRegSubgroup G :=
  (MonoidHom.ofInjective (mulLeft_injective G)).trans
    (MulEquiv.subgroupCongr (leftRegSubgroup_def G).symm)

private lemma isRegularPermSubgroup_leftRegSubgroup (G : Type*) [Group G] :
    IsRegularPermSubgroup (leftRegSubgroup G) := by
  rw [isRegularPermSubgroup_iff_bijective_eval_one]
  have heq : (fun σ : leftRegSubgroup G ↦ (σ : Equiv.Perm G) 1) ∘
      (mulEquivLeftRegSubgroup G).toEquiv = id := by
    ext g
    simp [mulEquivLeftRegSubgroup, MonoidHom.ofInjective_apply]
  rw [← (mulEquivLeftRegSubgroup G).toEquiv.bijective_comp, heq]
  exact Function.bijective_id

private lemma isRegularSubgroup_iff_isRegularPermSubgroup_map_toPerm {N : Type*} [Group N]
    (H : Subgroup (Holomorph N)) :
    IsRegularSubgroup H ↔ IsRegularPermSubgroup (H.map (toPerm (G := N))) := by
  rw [isRegularSubgroup_iff_existsUnique_smul]
  let e : H ≃* H.map (toPerm (G := N)) :=
    H.equivMapOfInjective (toPerm (G := N)) toPerm_injective
  have hcoe : ∀ h : H, ((e h : H.map (toPerm (G := N))) : Equiv.Perm N) =
      toPerm (h : Holomorph N) := fun _ ↦ rfl
  refine forall₂_congr fun x y ↦ ?_
  constructor
  · rintro ⟨h, hh, huniq⟩
    refine ⟨e h, ?_, ?_⟩
    · dsimp only
      rw [hcoe, toPerm_apply, ← smul_def]
      exact hh
    · intro σ hσ
      have hσ' : ((e.symm σ : H) : Holomorph N) • x = y := by
        have h1 := congrArg (fun τ : Equiv.Perm N ↦ τ x)
          ((hcoe (e.symm σ)).symm.trans (congrArg Subtype.val (e.apply_symm_apply σ)))
        rw [toPerm_apply, ← smul_def] at h1
        exact h1.trans hσ
      exact (e.apply_symm_apply σ).symm.trans (congrArg e (huniq _ hσ'))
  · rintro ⟨σ, hσ, huniq⟩
    refine ⟨e.symm σ, ?_, ?_⟩
    · dsimp only
      have h1 := congrArg (fun τ : Equiv.Perm N ↦ τ x)
        ((hcoe (e.symm σ)).symm.trans (congrArg Subtype.val (e.apply_symm_apply σ)))
      rw [toPerm_apply, ← smul_def] at h1
      exact h1.trans hσ
    · intro h hh
      have heh : ((e h : H.map (toPerm (G := N))) : Equiv.Perm N) x = y := by
        rw [hcoe, toPerm_apply, ← smul_def]
        exact hh
      exact (e.symm_apply_apply h).symm.trans (congrArg e.symm (huniq _ heh))

private lemma isRegularPermSubgroup_map_permCongrHom {G G' : Type*} (e : G ≃ G')
    (M : Subgroup (Equiv.Perm G)) :
    IsRegularPermSubgroup (M.map e.permCongrHom.toMonoidHom) ↔ IsRegularPermSubgroup M := by
  let φ : M ≃* M.map e.permCongrHom.toMonoidHom := e.permCongrHom.subgroupMap M
  have hcoe : ∀ σ : M, ((φ σ : M.map e.permCongrHom.toMonoidHom) : Equiv.Perm G') =
      e.permCongr (σ : Equiv.Perm G) := fun _ ↦ rfl
  constructor
  · intro h x y
    obtain ⟨σ', hσ', huniq⟩ := h (e x) (e y)
    refine ⟨φ.symm σ', ?_, ?_⟩
    · dsimp only
      have h1 := congrArg (fun τ : Equiv.Perm G' ↦ e.symm (τ (e x)))
        ((hcoe (φ.symm σ')).symm.trans (congrArg Subtype.val (φ.apply_symm_apply σ')))
      rw [Equiv.permCongr_apply, e.symm_apply_apply, e.symm_apply_apply] at h1
      rw [h1, hσ', e.symm_apply_apply]
    · intro σ hσ
      have hσ' : ((φ σ : M.map e.permCongrHom.toMonoidHom) : Equiv.Perm G') (e x) = e y := by
        rw [hcoe, Equiv.permCongr_apply, e.symm_apply_apply, hσ]
      exact (φ.symm_apply_apply σ).symm.trans (congrArg φ.symm (huniq _ hσ'))
  · intro h x' y'
    obtain ⟨σ, hσ, huniq⟩ := h (e.symm x') (e.symm y')
    refine ⟨φ σ, ?_, ?_⟩
    · dsimp only
      rw [hcoe, Equiv.permCongr_apply, hσ, e.apply_symm_apply]
    · intro σ' hσ'
      have hσ'' : ((φ.symm σ' : M) : Equiv.Perm G) (e.symm x') = e.symm y' := by
        have h1 := congrArg (fun τ : Equiv.Perm G' ↦ e.symm (τ x'))
          ((hcoe (φ.symm σ')).symm.trans (congrArg Subtype.val (φ.apply_symm_apply σ')))
        rw [Equiv.permCongr_apply, e.symm_apply_apply, hσ'] at h1
        exact h1
      exact (φ.apply_symm_apply σ').symm.trans (congrArg φ (huniq _ hσ''))

private lemma mem_normalizer_map_iff_mem_normalizer {K K' : Type*} [Group K] [Group K']
    (Φ : K ≃* K') (M : Subgroup K) (k : K) :
    Φ k ∈ Subgroup.normalizer ((M.map Φ.toMonoidHom : Subgroup K') : Set K') ↔
      k ∈ Subgroup.normalizer (M : Set K) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.mem_normalizer_iff_map_conj_eq,
    Subgroup.map_map]
  have hcomp :
      (MulAut.conj (Φ k) : K' →* K').comp Φ.toMonoidHom =
        Φ.toMonoidHom.comp (MulAut.conj k : K →* K) := by
    ext x
    simp [MulAut.conj_apply]
  rw [hcomp, ← Subgroup.map_map]
  exact (Subgroup.map_injective Φ.injective).eq_iff

private def byottSet (G N : Type*) [Group G] [Group N] : Set (G ≃ N) :=
  {β : G ≃ N | ∀ g : G, β.permCongrHom (Equiv.mulLeft g) ∈ (toPerm (G := N)).range}

private lemma mem_byottSet_iff {G N : Type*} [Group G] [Group N] (β : G ≃ N) :
    β ∈ byottSet G N ↔
      leftRegSubgroup G ≤
        Subgroup.normalizer
          (((leftRegSubgroup N).map β.symm.permCongrHom.toMonoidHom : Subgroup (Equiv.Perm G)) :
            Set (Equiv.Perm G)) := by
  change (∀ g : G, β.permCongrHom (Equiv.mulLeft g) ∈ (toPerm (G := N)).range) ↔ _
  simp_rw [range_toPerm_eq_normalizer]
  constructor
  · intro h π hπ
    rcases (mem_leftRegSubgroup_iff π).mp hπ with ⟨g, rfl⟩
    have hnorm := h g
    have hinv : β.symm.permCongrHom (β.permCongrHom (Equiv.mulLeft g)) = Equiv.mulLeft g := by
      ext x
      simp [Equiv.permCongr_apply]
    rw [← hinv]
    exact (mem_normalizer_map_iff_mem_normalizer β.symm.permCongrHom (leftRegSubgroup N)
      (β.permCongrHom (Equiv.mulLeft g))).mpr hnorm
  · intro h g
    have hg : Equiv.mulLeft g ∈ leftRegSubgroup G := (mem_leftRegSubgroup_iff _).mpr ⟨g, rfl⟩
    have hnorm := (mem_normalizer_map_iff_mem_normalizer β.symm.permCongrHom (leftRegSubgroup N)
      (β.permCongrHom (Equiv.mulLeft g))).mp
    have hinv : β.symm.permCongrHom (β.permCongrHom (Equiv.mulLeft g)) = Equiv.mulLeft g := by
      ext x
      simp [Equiv.permCongr_apply]
    rw [hinv] at hnorm
    exact hnorm (h hg)

private lemma leftRegSubgroup_map_permCongrHom_le_range {G N : Type*} [Group G] [Group N]
    {β : G ≃ N} (hβ : β ∈ byottSet G N) :
    (leftRegSubgroup G).map β.permCongrHom.toMonoidHom ≤ (toPerm (G := N)).range := by
  rintro _ ⟨π, hπ, rfl⟩
  rcases (mem_leftRegSubgroup_iff π).mp hπ with ⟨g, rfl⟩
  exact hβ g

private def byottToHopf {G N : Type*} [Group G] [Group N]
    (β : byottSet G N) : hopfGaloisSubgroups G N :=
  ⟨(leftRegSubgroup N).map β.1.symm.permCongrHom.toMonoidHom,
    (isRegularPermSubgroup_map_permCongrHom β.1.symm (leftRegSubgroup N)).mpr
      (isRegularPermSubgroup_leftRegSubgroup N),
    (mem_byottSet_iff β.1).mp β.2,
    ⟨(mulEquivLeftRegSubgroup N).trans
      (β.1.symm.permCongrHom.subgroupMap (leftRegSubgroup N))⟩⟩

private noncomputable def byottToRegular {G N : Type*} [Group G] [Group N]
    (β : byottSet G N) : regularSubgroups G N :=
  let K : Subgroup (Equiv.Perm N) := (leftRegSubgroup G).map β.1.permCongrHom.toMonoidHom
  let H : Subgroup (Holomorph N) := K.comap (toPerm (G := N))
  have hK : H.map (toPerm (G := N)) = K :=
    Subgroup.map_comap_eq_self (leftRegSubgroup_map_permCongrHom_le_range β.2)
  have hregK : IsRegularPermSubgroup K :=
    (isRegularPermSubgroup_map_permCongrHom β.1 (leftRegSubgroup G)).mpr
      (isRegularPermSubgroup_leftRegSubgroup G)
  have hregH : IsRegularSubgroup H :=
    (isRegularSubgroup_iff_isRegularPermSubgroup_map_toPerm H).mpr (hK ▸ hregK)
  let e1 : G ≃* leftRegSubgroup G := mulEquivLeftRegSubgroup G
  let e2 : leftRegSubgroup G ≃* K := β.1.permCongrHom.subgroupMap (leftRegSubgroup G)
  let e3 : H ≃* K :=
    (H.equivMapOfInjective (toPerm (G := N)) toPerm_injective).trans
      (MulEquiv.subgroupCongr hK)
  ⟨H, hregH, ⟨e1.trans (e2.trans e3.symm)⟩⟩

private lemma byottHopfFiber_equiv {G N : Type*} [Group G] [Group N]
    (M : hopfGaloisSubgroups G N) :
    Nonempty ({β : byottSet G N // byottToHopf β = M} ≃ Holomorph N) := by
  obtain ⟨hreg, hnorm, ⟨e₀⟩⟩ := M.2
  let α₀ : N ≃ G :=
    e₀.toEquiv.trans
      (Equiv.ofBijective _ ((isRegularPermSubgroup_iff_bijective_eval_one M.1).mp hreg))
  let β₀ : G ≃ N := α₀.symm
  have hM₀ : (leftRegSubgroup N).map β₀.symm.permCongrHom.toMonoidHom = M.1 := by
    have heval : ∀ n : N, β₀.symm.permCongrHom (Equiv.mulLeft n) = (e₀ n : Equiv.Perm G) := by
      intro n
      ext x
      have hx : α₀ (β₀ x) = x := α₀.apply_symm_apply x
      calc
        β₀.symm.permCongrHom (Equiv.mulLeft n) x = α₀ (n * β₀ x) := rfl
        _ = ((e₀ (n * β₀ x) : M.1) : Equiv.Perm G) 1 := rfl
        _ = (e₀ n : Equiv.Perm G) (((e₀ (β₀ x) : M.1) : Equiv.Perm G) 1) := by
          simp [map_mul, Equiv.Perm.mul_apply]
        _ = (e₀ n : Equiv.Perm G) (α₀ (β₀ x)) := rfl
        _ = (e₀ n : Equiv.Perm G) x := by rw [hx]
    ext σ
    constructor
    · rintro ⟨π, hπ, rfl⟩
      rcases (mem_leftRegSubgroup_iff π).mp hπ with ⟨n, rfl⟩
      change β₀.symm.permCongrHom (Equiv.mulLeft n) ∈ M.1
      rw [heval n]
      exact (e₀ n).2
    · intro hσ
      obtain ⟨n, hn⟩ := e₀.surjective ⟨σ, hσ⟩
      refine ⟨Equiv.mulLeft n, (mem_leftRegSubgroup_iff _).mpr ⟨n, rfl⟩, ?_⟩
      change β₀.symm.permCongrHom (Equiv.mulLeft n) = σ
      rw [heval n, hn]
  have hmem_iff : ∀ δ : Equiv.Perm N,
      (leftRegSubgroup N).map (β₀.trans δ).symm.permCongrHom.toMonoidHom = M.1 ↔
        δ ∈ Subgroup.normalizer (leftRegSubgroup N : Set (Equiv.Perm N)) := by
    intro δ
    have htr : (β₀.trans δ).symm.permCongrHom =
        δ.symm.permCongrHom.trans β₀.symm.permCongrHom := by
      rw [Equiv.symm_trans, ← Equiv.permCongrHom_trans]
    rw [htr]
    change (leftRegSubgroup N).map
      (β₀.symm.permCongrHom.toMonoidHom.comp δ.symm.permCongrHom.toMonoidHom) = M.1 ↔ _
    rw [← Subgroup.map_map, ← hM₀,
      (Subgroup.map_injective β₀.symm.permCongrHom.injective).eq_iff]
    have hconj :
        δ.symm.permCongrHom.toMonoidHom = (MulAut.conj δ⁻¹ : Equiv.Perm N →* Equiv.Perm N) := by
      ext π x
      simp [Equiv.permCongr_eq_mul]
    rw [hconj, ← Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.inv_mem_iff]
  refine ⟨⟨fun ⟨⟨β, hβ⟩, hEq⟩ ↦ (mulEquivNormalizer N).symm ⟨β₀.symm.trans β, ?_⟩,
      fun w ↦ ⟨⟨β₀.trans (mulEquivNormalizer N w).1, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · have hMβ : (leftRegSubgroup N).map β.symm.permCongrHom.toMonoidHom = M.1 :=
      congrArg Subtype.val hEq
    have hβ' : β₀.trans (β₀.symm.trans β) = β := Equiv.ext fun x ↦ by simp
    exact (hmem_iff (β₀.symm.trans β)).mp (hβ'.symm ▸ hMβ)
  · rw [mem_byottSet_iff, (hmem_iff (mulEquivNormalizer N w).1).mpr (mulEquivNormalizer N w).2]
    exact hnorm
  · exact Subtype.ext ((hmem_iff (mulEquivNormalizer N w).1).mpr (mulEquivNormalizer N w).2)
  · rintro ⟨⟨β, hβ⟩, hEq⟩
    ext x
    simp
  · intro w
    apply (mulEquivNormalizer N).injective
    apply Subtype.ext
    ext x
    simp

private lemma byottRegularFiber_equiv {G N : Type*} [Group G] [Group N]
    (H : regularSubgroups G N) :
    Nonempty ({β : byottSet G N // byottToRegular β = H} ≃ Holomorph G) := by
  obtain ⟨hreg, ⟨e₀⟩⟩ := H.2
  let β₀ : G ≃ N :=
    e₀.toEquiv.trans
      (Equiv.ofBijective _ ((isRegularSubgroup_iff_bijective_projLeft H.1).mp hreg))
  have hH₀ : (leftRegSubgroup G).map β₀.permCongrHom.toMonoidHom =
      H.1.map (toPerm (G := N)) := by
    have heval : ∀ g : G, β₀.permCongrHom (Equiv.mulLeft g) = toPerm (e₀ g : Holomorph N) := by
      intro g
      ext y
      let x : G := β₀.symm y
      have hy : (e₀ x : Holomorph N).left = y := β₀.apply_symm_apply y
      calc
        β₀.permCongrHom (Equiv.mulLeft g) y = β₀ (g * x) := rfl
        _ = (e₀ (g * x) : Holomorph N).left := rfl
        _ = ((e₀ g : Holomorph N) * (e₀ x : Holomorph N)).left := by simp [map_mul]
        _ = (e₀ g : Holomorph N).left * (e₀ g : Holomorph N).right (e₀ x : Holomorph N).left := rfl
        _ = toPerm (e₀ g : Holomorph N) y := by rw [hy, toPerm_apply]
    ext σ
    constructor
    · rintro ⟨π, hπ, rfl⟩
      rcases (mem_leftRegSubgroup_iff π).mp hπ with ⟨g, rfl⟩
      change β₀.permCongrHom (Equiv.mulLeft g) ∈ H.1.map (toPerm (G := N))
      rw [heval g]
      exact ⟨(e₀ g : Holomorph N), (e₀ g).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨g, hg⟩ := e₀.surjective ⟨z, hz⟩
      refine ⟨Equiv.mulLeft g, (mem_leftRegSubgroup_iff _).mpr ⟨g, rfl⟩, ?_⟩
      change β₀.permCongrHom (Equiv.mulLeft g) = toPerm z
      rw [heval g, hg]
  have hmem_iff : ∀ γ : Equiv.Perm G,
      (leftRegSubgroup G).map (γ.trans β₀).permCongrHom.toMonoidHom =
        H.1.map (toPerm (G := N)) ↔
          γ ∈ Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
    intro γ
    rw [← Equiv.permCongrHom_trans]
    change (leftRegSubgroup G).map
      (β₀.permCongrHom.toMonoidHom.comp γ.permCongrHom.toMonoidHom) =
        H.1.map (toPerm (G := N)) ↔ _
    rw [← Subgroup.map_map, ← hH₀, (Subgroup.map_injective β₀.permCongrHom.injective).eq_iff]
    have hconj : γ.permCongrHom.toMonoidHom = (MulAut.conj γ : Equiv.Perm G →* Equiv.Perm G) := by
      ext π x
      simp [Equiv.permCongr_eq_mul, MulAut.conj_apply]
    rw [hconj, ← Subgroup.mem_normalizer_iff_map_conj_eq]
  have hfib_iff : ∀ β : byottSet G N,
      byottToRegular β = H ↔
        (leftRegSubgroup G).map β.1.permCongrHom.toMonoidHom = H.1.map (toPerm (G := N)) := by
    intro β
    constructor
    · intro hEq
      have hH : (((leftRegSubgroup G).map β.1.permCongrHom.toMonoidHom).comap
          (toPerm (G := N))) = H.1 := congrArg Subtype.val hEq
      rw [← hH, Subgroup.map_comap_eq_self (leftRegSubgroup_map_permCongrHom_le_range β.2)]
    · intro hEq
      apply Subtype.ext
      change (((leftRegSubgroup G).map β.1.permCongrHom.toMonoidHom).comap
        (toPerm (G := N))) = H.1
      rw [hEq, Subgroup.comap_map_eq_self_of_injective toPerm_injective]
  refine ⟨⟨fun ⟨⟨β, hβ⟩, hEq⟩ ↦ (mulEquivNormalizer G).symm ⟨β.trans β₀.symm, ?_⟩,
      fun w ↦ ⟨⟨(mulEquivNormalizer G w).1.trans β₀, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · have hEq' := (hfib_iff ⟨β, hβ⟩).mp hEq
    have hβ' : (β.trans β₀.symm).trans β₀ = β := Equiv.ext fun x ↦ by simp
    exact (hmem_iff (β.trans β₀.symm)).mp (hβ'.symm ▸ hEq')
  · intro g
    have hEq' :
        (leftRegSubgroup G).map ((mulEquivNormalizer G w).1.trans β₀).permCongrHom.toMonoidHom =
          H.1.map (toPerm (G := N)) :=
      (hmem_iff (mulEquivNormalizer G w).1).mpr (mulEquivNormalizer G w).2
    have hmem : ((mulEquivNormalizer G w).1.trans β₀).permCongrHom (Equiv.mulLeft g) ∈
        H.1.map (toPerm (G := N)) := by
      rw [← hEq']
      exact ⟨Equiv.mulLeft g, (mem_leftRegSubgroup_iff _).mpr ⟨g, rfl⟩, rfl⟩
    rcases Subgroup.mem_map.mp hmem with ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  · rw [hfib_iff]
    exact (hmem_iff (mulEquivNormalizer G w).1).mpr (mulEquivNormalizer G w).2
  · rintro ⟨⟨β, hβ⟩, hEq⟩
    ext x
    simp
  · intro w
    apply (mulEquivNormalizer G).injective
    apply Subtype.ext
    ext x
    simp

/-- **Byott's Translation Theorem**: for finite groups `G` and `N` of equal cardinality,
`hopfGaloisCount G N * Nat.card (MulAut N) = regularSubgroupCount G N * Nat.card (MulAut G)`. -/
theorem hopfGaloisCount_mul_card_mulAut {G N : Type*} [Group G] [Group N] [Finite G] [Finite N]
    (hcard : Nat.card G = Nat.card N) :
    hopfGaloisCount G N * Nat.card (MulAut N) =
      regularSubgroupCount G N * Nat.card (MulAut G) := by
  classical
  have hfinSubPerm : Finite (Subgroup (Equiv.Perm G)) :=
    Finite.of_injective (SetLike.coe : Subgroup (Equiv.Perm G) → Set (Equiv.Perm G))
      SetLike.coe_injective
  have hfinSubHol : Finite (Subgroup (Holomorph N)) :=
    Finite.of_injective (SetLike.coe : Subgroup (Holomorph N) → Set (Holomorph N))
      SetLike.coe_injective
  let _ : Fintype (hopfGaloisSubgroups G N) := Fintype.ofFinite _
  let _ : Fintype (regularSubgroups G N) := Fintype.ofFinite _
  have hS_hopf : Nat.card (byottSet G N) = hopfGaloisCount G N * Nat.card (Holomorph N) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (byottToHopf (G := G) (N := N))), Nat.card_sigma]
    have hfib : ∀ M : hopfGaloisSubgroups G N,
        Nat.card {β : byottSet G N // byottToHopf β = M} = Nat.card (Holomorph N) := fun M ↦
      Nat.card_congr (byottHopfFiber_equiv M).some
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card,
      hopfGaloisCount_def]
  have hS_reg : Nat.card (byottSet G N) = regularSubgroupCount G N * Nat.card (Holomorph G) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (byottToRegular (G := G) (N := N))), Nat.card_sigma]
    have hfib : ∀ H : regularSubgroups G N,
        Nat.card {β : byottSet G N // byottToRegular β = H} = Nat.card (Holomorph G) := fun H ↦
      Nat.card_congr (byottRegularFiber_equiv H).some
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card,
      regularSubgroupCount_def]
  have heq : hopfGaloisCount G N * (Nat.card N * Nat.card (MulAut N)) =
      regularSubgroupCount G N * (Nat.card G * Nat.card (MulAut G)) := by
    rw [← card_eq (G := N), ← card_eq (G := G), ← hS_hopf, hS_reg]
  rw [hcard] at heq
  have heq' : (hopfGaloisCount G N * Nat.card (MulAut N)) * Nat.card N =
      (regularSubgroupCount G N * Nat.card (MulAut G)) * Nat.card N := by
    calc
      (hopfGaloisCount G N * Nat.card (MulAut N)) * Nat.card N
          = hopfGaloisCount G N * (Nat.card N * Nat.card (MulAut N)) := by
              rw [mul_assoc, mul_comm (Nat.card (MulAut N)) (Nat.card N)]
      _ = regularSubgroupCount G N * (Nat.card N * Nat.card (MulAut G)) := heq
      _ = (regularSubgroupCount G N * Nat.card (MulAut G)) * Nat.card N := by
              rw [mul_assoc, mul_comm (Nat.card N) (Nat.card (MulAut G)), ← mul_assoc]
  exact Nat.mul_right_cancel Nat.card_pos heq'

/-- For finite groups `G` and `N` of equal cardinality, `Nat.card (MulAut N)` divides
`regularSubgroupCount G N * Nat.card (MulAut G)`. -/
theorem card_mulAut_dvd_regularSubgroupCount_mul {G N : Type*} [Group G] [Group N] [Finite G]
    [Finite N] (hcard : Nat.card G = Nat.card N) :
    Nat.card (MulAut N) ∣ regularSubgroupCount G N * Nat.card (MulAut G) :=
  ⟨hopfGaloisCount G N, (hopfGaloisCount_mul_card_mulAut hcard).symm.trans (mul_comm _ _)⟩

/-- Byott's explicit quotient formula: for finite groups `G` and `N` of equal cardinality,
`hopfGaloisCount G N = regularSubgroupCount G N * Nat.card (MulAut G) / Nat.card (MulAut N)`. -/
theorem hopfGaloisCount_eq {G N : Type*} [Group G] [Group N] [Finite G] [Finite N]
    (hcard : Nat.card G = Nat.card N) :
    hopfGaloisCount G N =
      regularSubgroupCount G N * Nat.card (MulAut G) / Nat.card (MulAut N) :=
  Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' (hopfGaloisCount_mul_card_mulAut hcard)

/-- For finite groups `G` and `N`, the number of regular embeddings `G →* Holomorph N` equals
`regularSubgroupCount G N * Nat.card (MulAut G)`. -/
theorem regularEmbeddingCount_eq (G N : Type*) [Group G] [Group N] [Finite G] [Finite N] :
    regularEmbeddingCount G N = regularSubgroupCount G N * Nat.card (MulAut G) := by
  classical
  have hfinHom : Finite (G →* Holomorph N) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hfinSubHol : Finite (Subgroup (Holomorph N)) :=
    Finite.of_injective (SetLike.coe : Subgroup (Holomorph N) → Set (Holomorph N))
      SetLike.coe_injective
  let _ : Fintype (regularSubgroups G N) := Fintype.ofFinite _
  let rangeMap : regularEmbeddings G N → regularSubgroups G N := fun ⟨φ, hφ⟩ ↦
    ⟨φ.range, hφ.isRegularSubgroup_range, ⟨MonoidHom.ofInjective hφ.injective⟩⟩
  rw [regularEmbeddingCount_def, ← Nat.card_congr (Equiv.sigmaFiberEquiv rangeMap),
    Nat.card_sigma]
  have hfib : ∀ H : regularSubgroups G N,
      Nat.card {φ : regularEmbeddings G N // rangeMap φ = H} = Nat.card (MulAut G) := by
    intro H
    obtain ⟨hreg, ⟨e₀⟩⟩ := H.2
    have heqv : {φ : regularEmbeddings G N // rangeMap φ = H} ≃ MulAut G :=
      { toFun := fun ⟨⟨φ, hφ⟩, hEq⟩ ↦
          let eφ : G ≃* H.1 :=
            (MonoidHom.ofInjective hφ.injective).trans
              (MulEquiv.subgroupCongr (congrArg Subtype.val hEq))
          eφ.trans e₀.symm
        invFun := fun α ↦
          let e' : G ≃* H.1 := α.trans e₀
          let φ : G →* Holomorph N := H.1.subtype.comp e'.toMonoidHom
          have hrange : φ.range = H.1 := by
            ext z
            constructor
            · rintro ⟨g, rfl⟩
              exact (e' g).2
            · intro hz
              exact ⟨e'.symm ⟨z, hz⟩, by simp [φ]⟩
          have hregφ : IsRegularEmbedding φ :=
            ⟨H.1.subtype_injective.comp e'.injective, hrange ▸ hreg⟩
          ⟨⟨φ, hregφ⟩, Subtype.ext hrange⟩
        left_inv := by
          rintro ⟨⟨φ, hφ⟩, hEq⟩
          apply Subtype.ext
          apply Subtype.ext
          refine MonoidHom.ext fun g ↦ ?_
          have h1 :
              ((e₀ (e₀.symm ((MulEquiv.subgroupCongr (congrArg Subtype.val hEq))
                (MonoidHom.ofInjective hφ.injective g))) : H.1) : Holomorph N) = φ g := by
            rw [e₀.apply_symm_apply]
            rfl
          exact h1
        right_inv := by
          intro α
          apply MulEquiv.ext
          intro g
          apply e₀.injective
          apply Subtype.ext
          have h2 : (e₀ (e₀.symm ⟨(H.1.subtype (e₀ (α g))), (e₀ (α g)).2⟩) : Holomorph N) =
              (e₀ (α g) : Holomorph N) := by
            rw [e₀.apply_symm_apply]
            rfl
          exact h2 }
    exact Nat.card_congr heqv
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card,
    regularSubgroupCount_def]

/-- For finite groups `G` and `N` of equal cardinality,
`regularEmbeddingCount G N = hopfGaloisCount G N * Nat.card (MulAut N)`. -/
theorem regularEmbeddingCount_eq_hopfGaloisCount_mul {G N : Type*} [Group G] [Group N] [Finite G]
    [Finite N] (hcard : Nat.card G = Nat.card N) :
    regularEmbeddingCount G N = hopfGaloisCount G N * Nat.card (MulAut N) := by
  rw [regularEmbeddingCount_eq, hopfGaloisCount_mul_card_mulAut hcard]

end ByottTranslation

/-! ### Realizability equivalences and isomorphism invariance -/

section RealizabilityAndCongr

/-- For a finite group `N`, `G` is realizable inside `Holomorph N` if and only if
`regularSubgroupCount G N ≠ 0`. -/
theorem isRealizable_iff_regularSubgroupCount_ne_zero (G N : Type*) [Group G] [Group N]
    [Finite N] :
    IsRealizable G N ↔ regularSubgroupCount G N ≠ 0 := by
  have hfinSubHol : Finite (Subgroup (Holomorph N)) :=
    Finite.of_injective (SetLike.coe : Subgroup (Holomorph N) → Set (Holomorph N))
      SetLike.coe_injective
  have hfinReg : Finite (regularSubgroups G N) := Subtype.finite
  rw [isRealizable_iff, regularSubgroupCount_def, ne_eq, Nat.card_eq_zero, not_or,
    not_isEmpty_iff, not_infinite_iff_finite, Set.nonempty_coe_sort, and_iff_left hfinReg]

/-- For finite groups `G` and `N` of equal cardinality, `G` is realizable inside `Holomorph N`
if and only if `hopfGaloisCount G N ≠ 0`. -/
theorem isRealizable_iff_hopfGaloisCount_ne_zero {G N : Type*} [Group G] [Group N] [Finite G]
    [Finite N] (hcard : Nat.card G = Nat.card N) :
    IsRealizable G N ↔ hopfGaloisCount G N ≠ 0 := by
  rw [isRealizable_iff_regularSubgroupCount_ne_zero]
  have heq := hopfGaloisCount_mul_card_mulAut hcard
  constructor
  · intro hne h0
    rw [h0, zero_mul] at heq
    rcases mul_eq_zero.mp heq.symm with hreg | haut
    · exact hne hreg
    · exact Nat.card_pos.ne' haut
  · intro hne h0
    rw [h0, zero_mul] at heq
    rcases mul_eq_zero.mp heq with hhg | haut
    · exact hne hhg
    · exact Nat.card_pos.ne' haut

/-- Every group `G` is realizable inside its own holomorph `Holomorph G`. -/
theorem isRealizable_self (G : Type*) [Group G] : IsRealizable G G := by
  rw [isRealizable_iff]
  refine ⟨translationSubgroup G, isRegularSubgroup_translationSubgroup G, ?_⟩
  have he : G ≃* (SemidirectProduct.inl : G →* Holomorph G).range :=
    MonoidHom.ofInjective SemidirectProduct.inl_injective
  rw [← translationSubgroup_def] at he
  exact ⟨he⟩

private def regularSubgroupsEquiv {G G' N N' : Type*} [Group G] [Group G'] [Group N] [Group N']
    (eG : G ≃* G') (eN : N ≃* N') :
    regularSubgroups G N ≃ regularSubgroups G' N' where
  toFun H :=
    ⟨H.1.map (congr eN).toMonoidHom,
      (isRegularSubgroup_map_congr eN H.1).mpr H.2.1,
      ⟨eG.symm.trans (H.2.2.some.trans ((congr eN).subgroupMap H.1))⟩⟩
  invFun H' :=
    ⟨H'.1.map (congr eN.symm).toMonoidHom,
      (isRegularSubgroup_map_congr eN.symm H'.1).mpr H'.2.1,
      ⟨eG.trans (H'.2.2.some.trans ((congr eN.symm).subgroupMap H'.1))⟩⟩
  left_inv H := by
    apply Subtype.ext
    change (H.1.map (congr eN).toMonoidHom).map (congr eN.symm).toMonoidHom = H.1
    rw [Subgroup.map_map]
    have hcomp : (congr eN.symm).toMonoidHom.comp (congr eN).toMonoidHom = MonoidHom.id _ := by
      ext z
      · simp
      · simp
    rw [hcomp, Subgroup.map_id]
  right_inv H' := by
    apply Subtype.ext
    change (H'.1.map (congr eN.symm).toMonoidHom).map (congr eN).toMonoidHom = H'.1
    rw [Subgroup.map_map]
    have hcomp : (congr eN).toMonoidHom.comp (congr eN.symm).toMonoidHom = MonoidHom.id _ := by
      ext z
      · simp
      · simp
    rw [hcomp, Subgroup.map_id]

/-- `Holomorph.regularSubgroupCount` is invariant under group isomorphisms `eG : G ≃* G'` and
`eN : N ≃* N'`. -/
theorem regularSubgroupCount_congr {G G' N N' : Type*} [Group G] [Group G'] [Group N] [Group N']
    (eG : G ≃* G') (eN : N ≃* N') :
    regularSubgroupCount G N = regularSubgroupCount G' N' :=
  Nat.card_congr (regularSubgroupsEquiv eG eN)

/-- `Holomorph.IsRealizable` is invariant under group isomorphisms `eG : G ≃* G'` and
`eN : N ≃* N'`. -/
theorem isRealizable_congr {G G' N N' : Type*} [Group G] [Group G'] [Group N] [Group N']
    (eG : G ≃* G') (eN : N ≃* N') :
    IsRealizable G N ↔ IsRealizable G' N' := by
  rw [isRealizable_iff, isRealizable_iff, ← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact (regularSubgroupsEquiv eG eN).nonempty_congr

/-- `Holomorph.regularEmbeddingCount` is invariant under group isomorphisms `eG : G ≃* G'` and
`eN : N ≃* N'`. -/
theorem regularEmbeddingCount_congr {G G' N N' : Type*} [Group G] [Group G'] [Group N] [Group N']
    (eG : G ≃* G') (eN : N ≃* N') :
    regularEmbeddingCount G N = regularEmbeddingCount G' N' := by
  let eqv : regularEmbeddings G N ≃ regularEmbeddings G' N' :=
    { toFun := fun ⟨φ, hφ⟩ ↦
        ⟨(congr eN).toMonoidHom.comp (φ.comp eG.symm.toMonoidHom),
          (hφ.comp_mulEquiv eG.symm).congr_comp eN⟩
      invFun := fun ⟨ψ, hψ⟩ ↦
        ⟨(congr eN.symm).toMonoidHom.comp (ψ.comp eG.toMonoidHom),
          (hψ.comp_mulEquiv eG).congr_comp eN.symm⟩
      left_inv := fun ⟨φ, _⟩ ↦ by
        apply Subtype.ext
        ext g
        · simp
        · simp
      right_inv := fun ⟨ψ, _⟩ ↦ by
        apply Subtype.ext
        ext g'
        · simp
        · simp }
  exact Nat.card_congr eqv

private lemma leftRegSubgroup_map_permCongrHom_mulEquiv {G G' : Type*} [Group G] [Group G']
    (eG : G ≃* G') :
    (leftRegSubgroup G).map eG.toEquiv.permCongrHom.toMonoidHom = leftRegSubgroup G' := by
  have heq : ∀ g : G,
      eG.toEquiv.permCongrHom.toMonoidHom (Equiv.mulLeft g) = Equiv.mulLeft (eG g) := by
    intro g
    ext x'
    simp [Equiv.permCongr_apply]
  ext π'
  constructor
  · rintro ⟨π, hπ, rfl⟩
    rcases (mem_leftRegSubgroup_iff π).mp hπ with ⟨g, rfl⟩
    rw [heq g]
    exact (mem_leftRegSubgroup_iff _).mpr ⟨eG g, rfl⟩
  · intro hπ'
    rcases (mem_leftRegSubgroup_iff π').mp hπ' with ⟨g', rfl⟩
    refine ⟨Equiv.mulLeft (eG.symm g'), (mem_leftRegSubgroup_iff _).mpr ⟨eG.symm g', rfl⟩, ?_⟩
    rw [heq, eG.apply_symm_apply]

private lemma hopfGalois_normalizer_congr {G G' : Type*} [Group G] [Group G'] (eG : G ≃* G')
    (M : Subgroup (Equiv.Perm G)) :
    leftRegSubgroup G' ≤
        Subgroup.normalizer
          ((M.map eG.toEquiv.permCongrHom.toMonoidHom : Subgroup (Equiv.Perm G')) :
            Set (Equiv.Perm G')) ↔
      leftRegSubgroup G ≤ Subgroup.normalizer (M : Set (Equiv.Perm G)) := by
  rw [← leftRegSubgroup_map_permCongrHom_mulEquiv eG, Subgroup.map_le_iff_le_comap]
  refine forall₂_congr fun π _ ↦ ?_
  exact mem_normalizer_map_iff_mem_normalizer eG.toEquiv.permCongrHom M π

/-- `Holomorph.hopfGaloisCount` is invariant under group isomorphisms `eG : G ≃* G'` and
`eN : N ≃* N'`. -/
theorem hopfGaloisCount_congr {G G' N N' : Type*} [Group G] [Group G'] [Group N] [Group N']
    (eG : G ≃* G') (eN : N ≃* N') :
    hopfGaloisCount G N = hopfGaloisCount G' N' := by
  let eqv : hopfGaloisSubgroups G N ≃ hopfGaloisSubgroups G' N' :=
    { toFun := fun M ↦
        ⟨M.1.map eG.toEquiv.permCongrHom.toMonoidHom,
          (isRegularPermSubgroup_map_permCongrHom eG.toEquiv M.1).mpr M.2.1,
          (hopfGalois_normalizer_congr eG M.1).mpr M.2.2.1,
          ⟨eN.symm.trans (M.2.2.2.some.trans (eG.toEquiv.permCongrHom.subgroupMap M.1))⟩⟩
      invFun := fun M' ↦
        ⟨M'.1.map eG.symm.toEquiv.permCongrHom.toMonoidHom,
          (isRegularPermSubgroup_map_permCongrHom eG.symm.toEquiv M'.1).mpr M'.2.1,
          (hopfGalois_normalizer_congr eG.symm M'.1).mpr M'.2.2.1,
          ⟨eN.trans (M'.2.2.2.some.trans (eG.symm.toEquiv.permCongrHom.subgroupMap M'.1))⟩⟩
      left_inv := fun M ↦ by
        apply Subtype.ext
        change (M.1.map eG.toEquiv.permCongrHom.toMonoidHom).map
          eG.symm.toEquiv.permCongrHom.toMonoidHom = M.1
        rw [Subgroup.map_map]
        have hcomp :
            eG.symm.toEquiv.permCongrHom.toMonoidHom.comp
              eG.toEquiv.permCongrHom.toMonoidHom = MonoidHom.id _ := by
          ext π x
          simp [Equiv.permCongr_apply]
        rw [hcomp, Subgroup.map_id]
      right_inv := fun M' ↦ by
        apply Subtype.ext
        change (M'.1.map eG.symm.toEquiv.permCongrHom.toMonoidHom).map
          eG.toEquiv.permCongrHom.toMonoidHom = M'.1
        rw [Subgroup.map_map]
        have hcomp :
            eG.toEquiv.permCongrHom.toMonoidHom.comp
              eG.symm.toEquiv.permCongrHom.toMonoidHom = MonoidHom.id _ := by
          ext π' x'
          simp [Equiv.permCongr_apply]
        rw [hcomp, Subgroup.map_id] }
  exact Nat.card_congr eqv

end RealizabilityAndCongr

end Holomorph
