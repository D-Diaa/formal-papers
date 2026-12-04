module

public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval

/-!
# Active and inert morphisms in the simplex category

This file develops the active-inert orthogonal factorization system on `SimplexCategory`.
A morphism `f : a ⟶ b` in `SimplexCategory` is *active* (`SimplexCategory.IsActive`) if its
underlying monotone map preserves both endpoints `0` and `Fin.last`, and *inert*
(`SimplexCategory.IsInert`) if it embeds `Fin (a.len + 1)` as a contiguous subinterval
`i ↦ f 0 + i` of `Fin (b.len + 1)`.

Every morphism `f : a ⟶ b` factors strictly uniquely through
`SimplexCategory.activeInertMid f = ⦋f (Fin.last a.len) - f 0⦌` as an active morphism
`SimplexCategory.activePart f` followed by an inert morphism `SimplexCategory.inertPart f`, and
active morphisms have the unique left lifting property with respect to inert morphisms.

## Main declarations

* `SimplexCategory.IsActive`, `SimplexCategory.active`: endpoint-preserving morphisms in
  `SimplexCategory` as a typeclass and as a `MorphismProperty`.
* `SimplexCategory.IsInert`, `SimplexCategory.inert`: contiguous-subinterval inclusions in
  `SimplexCategory` as a typeclass and as a `MorphismProperty`.
* `SimplexCategory.isInert_iff_val_succ`, `SimplexCategory.isInert_mk_iff_succ`: stepwise
  characterization of inert morphisms via unit successor steps.
* `SimplexCategory.isInert_δ_iff`, `SimplexCategory.isActive_δ_iff`: classification of active and
  inert coface maps `δ i`.
* `SimplexCategory.rev_map_subinterval`: action of the reversal involution `SimplexCategory.rev`
  on subinterval inclusions.
* `SimplexCategory.eq_subinterval_of_isInert`, `SimplexCategory.isInert_iff_exists_subinterval`,
  `SimplexCategory.isInert_iff_existsUnique_subinterval`: characterization of inert morphisms
  `⦋l⦌ ⟶ ⦋n⦌` as `SimplexCategory.subinterval` maps.
* `SimplexCategory.activeInertMid`, `SimplexCategory.activePart`, `SimplexCategory.inertPart`,
  `SimplexCategory.activePart_comp_inertPart`: canonical active-inert factorization of any
  morphism in `SimplexCategory`.
* `SimplexCategory.active_inert_fac_unique`,
  `SimplexCategory.eq_activePart_and_eq_inertPart_of_fac`: strict uniqueness of active-inert
  factorizations.
* `SimplexCategory.activeInertLift`, `SimplexCategory.existsUnique_lift_of_isActive_of_isInert`:
  explicit unique diagonal lift in any commutative square from an active morphism to an inert
  morphism.
* `SimplexCategory.activeInertMid_rev_map`, `SimplexCategory.activePart_rev_map`,
  `SimplexCategory.inertPart_rev_map`, `SimplexCategory.rev_map_inertPart_mk_eq_subinterval`,
  `SimplexCategory.eqToHom_comp_inertPart_rev_map_mk_eq_subinterval`: reversal symmetry of the
  canonical active-inert factorization.
-/

public section

open CategoryTheory Simplicial

namespace SimplexCategory

/-! ### Active and inert morphisms (`\label{def:active_inert_morphisms}`) -/

/-- A morphism `f : a ⟶ b` in `SimplexCategory` is *active* if its underlying monotone map sends
`0` to `0` and `Fin.last a.len` to `Fin.last b.len`. -/
class IsActive {a b : SimplexCategory} (f : a ⟶ b) : Prop where
  /-- An active morphism preserves the initial vertex `0`. -/
  map_zero : f.toOrderHom 0 = 0
  /-- An active morphism preserves the final vertex `Fin.last`. -/
  map_last : f.toOrderHom (Fin.last a.len) = Fin.last b.len

/-- A morphism `f : a ⟶ b` in `SimplexCategory` is *inert* if its underlying monotone map embeds
`Fin (a.len + 1)` as a contiguous subinterval starting at `f.toOrderHom 0`. -/
class IsInert {a b : SimplexCategory} (f : a ⟶ b) : Prop where
  /-- An inert morphism shifts every vertex index `i` by `(f.toOrderHom 0 : ℕ)`. -/
  val_apply (i : Fin (a.len + 1)) : (f.toOrderHom i : ℕ) = (f.toOrderHom 0 : ℕ) + (i : ℕ)

/-- The `MorphismProperty` of active morphisms in `SimplexCategory`. -/
@[expose]
def active : MorphismProperty SimplexCategory := fun _ _ f ↦ IsActive f

/-- The `MorphismProperty` of inert morphisms in `SimplexCategory`. -/
@[expose]
def inert : MorphismProperty SimplexCategory := fun _ _ f ↦ IsInert f

/-- Unfolded definition of `SimplexCategory.active`. -/
lemma active_def : active = fun _ _ f ↦ IsActive f := (rfl)

/-- Unfolded definition of `SimplexCategory.inert`. -/
lemma inert_def : inert = fun _ _ f ↦ IsInert f := (rfl)

/-- A morphism `f` belongs to `SimplexCategory.active` if and only if `IsActive f` holds. -/
@[simp, grind =]
lemma active_iff {a b : SimplexCategory} (f : a ⟶ b) : active f ↔ IsActive f := Iff.rfl

/-- A morphism `f` belongs to `SimplexCategory.inert` if and only if `IsInert f` holds. -/
@[simp, grind =]
lemma inert_iff {a b : SimplexCategory} (f : a ⟶ b) : inert f ↔ IsInert f := Iff.rfl

/-- Endpoint characterization of `SimplexCategory.IsActive`. -/
lemma isActive_iff {a b : SimplexCategory} (f : a ⟶ b) :
    IsActive f ↔ f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last a.len) = Fin.last b.len :=
  ⟨fun h ↦ ⟨h.map_zero, h.map_last⟩, fun ⟨h₀, h₁⟩ ↦ ⟨h₀, h₁⟩⟩

/-- Coordinate-shift characterization of `SimplexCategory.IsInert`. -/
lemma isInert_iff {a b : SimplexCategory} (f : a ⟶ b) :
    IsInert f ↔ ∀ i : Fin (a.len + 1), (f.toOrderHom i : ℕ) = (f.toOrderHom 0 : ℕ) + (i : ℕ) :=
  ⟨fun h ↦ h.val_apply, fun h ↦ ⟨h⟩⟩

/-! ### Stepwise characterization of inert morphisms (`\label{lem:inert_succ_iff}`) -/

/-- Stepwise characterization of `SimplexCategory.IsInert`: a morphism `f : a ⟶ b` is inert if and
only if it sends consecutive vertices to consecutive vertices. -/
lemma isInert_iff_val_succ {a b : SimplexCategory} (f : a ⟶ b) :
    IsInert f ↔
      ∀ i : Fin a.len, (f.toOrderHom i.succ : ℕ) = (f.toOrderHom i.castSucc : ℕ) + 1 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_⟩⟩
  · have hs := IsInert.val_apply (f := f) i.succ
    have hc := IsInert.val_apply (f := f) i.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc] at hs hc
    omega
  · induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [h j, ih, Fin.val_succ, Fin.val_castSucc]
      omega

/-- Stepwise `ℕ`-indexed characterization of `SimplexCategory.IsInert` on `f : ⦋m⦌ ⟶ ⦋n⦌`: `f` is
inert if and only if `f (k + 1) = f k + 1` for every `k : ℕ` with `k + 1 ≤ m`. -/
lemma isInert_mk_iff_succ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    IsInert f ↔
      ∀ (k : ℕ) (hk : k + 1 ≤ m),
        (f.toOrderHom ⟨k + 1, Nat.lt_succ_of_le hk⟩ : ℕ) =
          (f.toOrderHom ⟨k, Nat.lt_succ_of_lt hk⟩ : ℕ) + 1 := by
  rw [isInert_iff_val_succ]
  exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h i ↦ h i.1 i.isLt⟩

/-! ### Closure, generators, reversal, and non-vacuity (`\label{prop:active_inert_closure}`) -/

/-- Identity morphisms in `SimplexCategory` are active. -/
instance (a : SimplexCategory) : IsActive (𝟙 a) where
  map_zero := rfl
  map_last := rfl

/-- Active morphisms in `SimplexCategory` are closed under composition. -/
instance {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) [IsActive f] [IsActive g] :
    IsActive (f ≫ g) where
  map_zero := by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      IsActive.map_zero (f := f), IsActive.map_zero (f := g)]
  map_last := by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      IsActive.map_last (f := f), IsActive.map_last (f := g)]

/-- `SimplexCategory.active` is a multiplicative morphism property. -/
instance : active.IsMultiplicative where
  id_mem _ := by rw [active_iff]; infer_instance
  comp_mem _ _ hf hg := by
    rw [active_iff] at hf hg ⊢
    infer_instance

/-- Identity morphisms in `SimplexCategory` are inert. -/
instance (a : SimplexCategory) : IsInert (𝟙 a) where
  val_apply i := by simp

/-- Inert morphisms in `SimplexCategory` are closed under composition. -/
instance {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) [IsInert f] [IsInert g] :
    IsInert (f ≫ g) where
  val_apply i := by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [IsInert.val_apply (f := g) (f.toOrderHom i),
      IsInert.val_apply (f := g) (f.toOrderHom 0),
      IsInert.val_apply (f := f) i]
    omega

/-- `SimplexCategory.inert` is a multiplicative morphism property. -/
instance : inert.IsMultiplicative where
  id_mem _ := by rw [inert_iff]; infer_instance
  comp_mem _ _ hf hg := by
    rw [inert_iff] at hf hg ⊢
    infer_instance

/-- Every inert morphism in `SimplexCategory` is a monomorphism. -/
instance {a b : SimplexCategory} (f : a ⟶ b) [IsInert f] : Mono f := by
  rw [mono_iff_injective]
  intro i j hij
  have hi := IsInert.val_apply (f := f) i
  have hj := IsInert.val_apply (f := f) j
  have hval : (f.toOrderHom i : ℕ) = (f.toOrderHom j : ℕ) := congrArg Fin.val hij
  ext
  omega

/-- Every inert endomorphism in `SimplexCategory` is the identity. -/
lemma eq_id_of_isInert {a : SimplexCategory} (f : a ⟶ a) [IsInert f] : f = 𝟙 a :=
  eq_id_of_mono f

/-- A morphism that is both active and inert preserves simplex dimension. -/
lemma len_eq_of_isActive_of_isInert {a b : SimplexCategory} (f : a ⟶ b) [IsActive f] [IsInert f] :
    a.len = b.len := by
  have hlast := IsInert.val_apply (f := f) (Fin.last a.len)
  rw [IsActive.map_last (f := f), IsActive.map_zero (f := f)] at hlast
  simpa only [Fin.val_last, Fin.val_zero, zero_add] using hlast.symm

/-- A morphism that is both active and inert has equal domain and codomain. -/
lemma eq_of_isActive_of_isInert {a b : SimplexCategory} (f : a ⟶ b) [IsActive f] [IsInert f] :
    a = b :=
  SimplexCategory.ext (len_eq_of_isActive_of_isInert f)

/-- Every morphism that is both active and inert is an isomorphism. -/
lemma isIso_of_isActive_of_isInert {a b : SimplexCategory} (f : a ⟶ b) [IsActive f] [IsInert f] :
    IsIso f :=
  (isIso_iff_of_mono f).mpr (len_eq_of_isActive_of_isInert f)

/-- Every isomorphism in `SimplexCategory` is active. -/
lemma isActive_of_isIso {a b : SimplexCategory} (f : a ⟶ b) [IsIso f] : IsActive f := by
  obtain rfl : a = b := SimplexCategory.ext (len_eq_of_isIso f)
  rw [eq_id_of_isIso f]
  infer_instance

/-- Every isomorphism in `SimplexCategory` is inert. -/
lemma isInert_of_isIso {a b : SimplexCategory} (f : a ⟶ b) [IsIso f] : IsInert f := by
  obtain rfl : a = b := SimplexCategory.ext (len_eq_of_isIso f)
  rw [eq_id_of_isIso f]
  infer_instance

/-- Every `eqToHom` morphism in `SimplexCategory` is active. -/
instance {a b : SimplexCategory} (h : a = b) : IsActive (eqToHom h) :=
  isActive_of_isIso (eqToHom h)

/-- Every `eqToHom` morphism in `SimplexCategory` is inert. -/
instance {a b : SimplexCategory} (h : a = b) : IsInert (eqToHom h) :=
  isInert_of_isIso (eqToHom h)

/-- A morphism in `SimplexCategory` is both active and inert if and only if it is an
isomorphism. -/
lemma isActive_and_isInert_iff_isIso {a b : SimplexCategory} (f : a ⟶ b) :
    IsActive f ∧ IsInert f ↔ IsIso f :=
  ⟨fun ⟨_, _⟩ ↦ isIso_of_isActive_of_isInert f,
    fun _ ↦ ⟨isActive_of_isIso f, isInert_of_isIso f⟩⟩

/-- `SimplexCategory.active` respects isomorphisms. -/
instance : active.RespectsIso where
  precomp e (_ : IsIso e) f hf := by
    rw [active_iff] at hf ⊢
    have := isActive_of_isIso e
    infer_instance
  postcomp e (_ : IsIso e) f hf := by
    rw [active_iff] at hf ⊢
    have := isActive_of_isIso e
    infer_instance

/-- `SimplexCategory.inert` respects isomorphisms. -/
instance : inert.RespectsIso where
  precomp e (_ : IsIso e) f hf := by
    rw [inert_iff] at hf ⊢
    have := isInert_of_isIso e
    infer_instance
  postcomp e (_ : IsIso e) f hf := by
    rw [inert_iff] at hf ⊢
    have := isInert_of_isIso e
    infer_instance

/-- An endomorphism in `SimplexCategory` that is both active and inert is the identity. -/
lemma eq_id_of_isActive_of_isInert {a : SimplexCategory} (f : a ⟶ a) [IsActive f] [IsInert f] :
    f = 𝟙 a := by
  ext i : 3
  rw [Fin.ext_iff, IsInert.val_apply (f := f), IsActive.map_zero (f := f)]
  simp

/-- Every codegeneracy morphism `σ i : ⦋n + 1⦌ ⟶ ⦋n⦌` is active. -/
instance {n : ℕ} (i : Fin (n + 1)) : IsActive (σ i) where
  map_zero := Fin.predAbove_right_zero (i := i)
  map_last := Fin.predAbove_right_last

/-- The initial coface morphism `δ 0 : ⦋n⦌ ⟶ ⦋n + 1⦌` is inert. -/
instance instIsInertδZero {n : ℕ} : IsInert (δ (0 : Fin (n + 2))) where
  val_apply j := by
    simp only [δ, mkHom, Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe,
      Fin.succAboveOrderEmb_apply, Fin.succAbove_zero, Fin.val_succ, Fin.val_zero]
    omega

/-- The final coface morphism `δ (Fin.last (n + 1)) : ⦋n⦌ ⟶ ⦋n + 1⦌` is inert. -/
instance instIsInertδLast {n : ℕ} : IsInert (δ (Fin.last (n + 1))) where
  val_apply j := by
    simp [δ]

/-- A coface morphism `δ i : ⦋n⦌ ⟶ ⦋n + 1⦌` is inert if and only if `i` is an outer face index
(`0` or `Fin.last (n + 1)`). -/
lemma isInert_δ_iff {n : ℕ} (i : Fin (n + 2)) :
    IsInert (δ i) ↔ i = 0 ∨ i = Fin.last (n + 1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hi
    obtain ⟨hi0, hilast⟩ := hi
    have h0lt : (0 : Fin (n + 1)).castSucc < i := by
      simp only [Fin.castSucc_zero]
      exact Fin.pos_iff_ne_zero.mpr hi0
    have hlelast : i ≤ (Fin.last n).castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]
      have hne : (i : ℕ) ≠ n + 1 := fun hval ↦ hilast (Fin.ext hval)
      omega
    have h0 : ((δ i).toOrderHom 0 : ℕ) = 0 := by
      simp [δ, Fin.succAbove_of_castSucc_lt i 0 h0lt]
    have hlast : ((δ i).toOrderHom (Fin.last n) : ℕ) = n + 1 := by
      simp only [δ, mkHom, Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe,
        Fin.succAboveOrderEmb_apply, Fin.succAbove_of_le_castSucc _ _ hlelast,
        Fin.val_succ, Fin.val_last]
    have hinert := IsInert.val_apply (f := δ i) (Fin.last n)
    dsimp only [len_mk] at hinert
    rw [hlast, h0, Fin.val_last] at hinert
    omega
  · rintro (rfl | rfl) <;> infer_instance

/-- A coface morphism `δ i : ⦋n⦌ ⟶ ⦋n + 1⦌` is active if and only if `i` is an inner face index
(`0 < i` and `i < Fin.last (n + 1)`). -/
lemma isActive_δ_iff {n : ℕ} (i : Fin (n + 2)) :
    IsActive (δ i) ↔ 0 < i ∧ i < Fin.last (n + 1) := by
  rw [isActive_iff]
  dsimp only [len_mk, δ, mkHom]
  simp only [Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply]
  constructor
  · rintro ⟨h0, hlast⟩
    refine ⟨?_, ?_⟩
    · by_contra! hi0
      obtain rfl : i = 0 := Fin.le_zero_iff.mp hi0
      simp only [Fin.succAbove_zero, Fin.succ_ne_zero] at h0
    · by_contra! hilast
      obtain rfl : i = Fin.last (n + 1) := le_antisymm (Fin.le_last i) hilast
      rw [Fin.succAbove_last, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_last] at hlast
      omega
  · rintro ⟨h0, hlast⟩
    have h0' : (0 : Fin (n + 1)).castSucc < i := by simpa only [Fin.castSucc_zero] using h0
    have hlast' : i ≤ (Fin.last n).castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]
      rw [Fin.lt_def, Fin.val_last] at hlast
      omega
    exact ⟨Fin.succAbove_of_castSucc_lt i 0 h0',
      (Fin.succAbove_of_le_castSucc i (Fin.last n) hlast').trans (Fin.succ_last n)⟩

/-- Every inner coface morphism `δ i.succ.castSucc : ⦋n⦌ ⟶ ⦋n + 1⦌` (`i : Fin n`) is active. -/
instance {n : ℕ} (i : Fin n) : IsActive (δ i.succ.castSucc) :=
  (isActive_δ_iff i.succ.castSucc).mpr
    ⟨by simp [Fin.lt_def], by simp [Fin.lt_def]⟩

/-- The inner coface map `δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌` is not inert. -/
lemma not_isInert_δ_one : ¬ IsInert (δ (1 : Fin 3)) := by
  rw [isInert_δ_iff]
  decide

/-- Non-vacuity witness: there exists a morphism `⦋1⦌ ⟶ ⦋2⦌` that is active and not inert. -/
lemma exists_isActive_and_not_isInert : ∃ f : ⦋1⦌ ⟶ ⦋2⦌, IsActive f ∧ ¬ IsInert f :=
  ⟨δ (1 : Fin 3), (isActive_δ_iff (1 : Fin 3)).mpr (by decide), not_isInert_δ_one⟩

/-- The outer coface map `δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌` is not active. -/
lemma not_isActive_δ_zero : ¬ IsActive (δ (0 : Fin 3)) := by
  rw [isActive_δ_iff]
  decide

/-- Non-vacuity witness: there exists a morphism `⦋1⦌ ⟶ ⦋2⦌` that is inert and not active. -/
lemma exists_isInert_and_not_isActive : ∃ f : ⦋1⦌ ⟶ ⦋2⦌, IsInert f ∧ ¬ IsActive f :=
  ⟨δ (0 : Fin 3), inferInstance, not_isActive_δ_zero⟩

/-- Non-tautology witness: there exists a morphism `⦋1⦌ ⟶ ⦋2⦌` that is neither active nor inert. -/
lemma exists_not_isActive_and_not_isInert : ∃ f : ⦋1⦌ ⟶ ⦋2⦌, ¬ IsActive f ∧ ¬ IsInert f := by
  refine ⟨const ⦋1⦌ ⦋2⦌ 1, ?_, ?_⟩
  · rw [isActive_iff]
    decide
  · rw [isInert_iff]
    push Not
    exact ⟨1, by decide⟩

/-- The reversal functor `SimplexCategory.rev` preserves active morphisms. -/
instance {a b : SimplexCategory} (f : a ⟶ b) [IsActive f] : IsActive (rev.map f) where
  map_zero := by
    change (rev.map f).toOrderHom (a := a) (b := b) 0 = 0
    rw [rev_map_apply, Fin.rev_zero, IsActive.map_last (f := f), Fin.rev_last]
  map_last := by
    change (rev.map f).toOrderHom (a := a) (b := b) (Fin.last a.len) = Fin.last b.len
    rw [rev_map_apply, Fin.rev_last, IsActive.map_zero (f := f), Fin.rev_zero]

/-- Order reversal preserves and reflects active morphisms. -/
@[simp]
lemma isActive_rev_map_iff {a b : SimplexCategory} (f : a ⟶ b) :
    IsActive (rev.map f) ↔ IsActive f :=
  ⟨fun _ ↦ rev_map_rev_map f ▸ inferInstanceAs (IsActive (rev.map (rev.map f))),
    fun _ ↦ inferInstance⟩

/-- The reversal functor `SimplexCategory.rev` preserves inert morphisms. -/
instance {a b : SimplexCategory} (f : a ⟶ b) [IsInert f] : IsInert (rev.map f) where
  val_apply i := by
    let i' : Fin (a.len + 1) := i
    have hi_eq : (i : ℕ) = (i' : ℕ) := rfl
    rw [hi_eq]
    change ((rev.map f).toOrderHom (a := a) (b := b) i' : ℕ) =
      ((rev.map f).toOrderHom (a := a) (b := b) 0 : ℕ) + (i' : ℕ)
    have hlast := IsInert.val_apply (f := f) (Fin.last a.len)
    rw [Fin.val_last] at hlast
    have hbound : (f.toOrderHom 0 : ℕ) + a.len < b.len + 1 :=
      hlast ▸ (f.toOrderHom (Fin.last a.len)).isLt
    have hi := IsInert.val_apply (f := f) i'.rev
    rw [Fin.val_rev] at hi
    have := i'.isLt
    simp only [rev_map_apply, Fin.val_rev, Fin.rev_zero]
    rw [hi, hlast]
    omega

/-- Order reversal preserves and reflects inert morphisms. -/
@[simp]
lemma isInert_rev_map_iff {a b : SimplexCategory} (f : a ⟶ b) :
    IsInert (rev.map f) ↔ IsInert f :=
  ⟨fun _ ↦ rev_map_rev_map f ▸ inferInstanceAs (IsInert (rev.map (rev.map f))),
    fun _ ↦ inferInstance⟩

/-- Reversing the subinterval `[j, j + l]` in `⦋n⦌` yields the complementary subinterval
`[n - (j + l), n - j]`. -/
lemma rev_map_subinterval {n : ℕ} (j l : ℕ) (hjl : j + l ≤ n) :
    rev.map (subinterval j l hjl) = subinterval (n - (j + l)) l (by omega) := by
  ext i : 3
  let i' : Fin (l + 1) := i
  change ((rev.map (subinterval j l hjl)).toOrderHom (a := ⦋l⦌) (b := ⦋n⦌) i') =
    (subinterval (n - (j + l)) l (by omega)).toOrderHom i'
  rw [Fin.ext_iff]
  simp only [rev_map_apply, len_mk, Fin.val_rev, val_subinterval_toOrderHom_apply]
  have := i'.isLt
  omega

/-! ### Subinterval characterization of inert morphisms (`\label{prop:inert_subinterval_iff}`) -/

/-- Every subinterval morphism `subinterval j l hjl : ⦋l⦌ ⟶ ⦋n⦌` is inert. -/
instance {n : ℕ} (j l : ℕ) (hjl : j + l ≤ n) : IsInert (subinterval j l hjl) where
  val_apply i := by
    simp only [val_subinterval_toOrderHom_apply, Fin.val_zero, zero_add]
    omega

/-- For an inert morphism `f : a ⟶ b`, the starting vertex `(f.toOrderHom 0 : ℕ)` plus `a.len`
is at most `b.len`. -/
lemma val_zero_add_len_le_of_isInert {a b : SimplexCategory} (f : a ⟶ b) [IsInert f] :
    (f.toOrderHom 0 : ℕ) + a.len ≤ b.len := by
  have hlast := IsInert.val_apply (f := f) (Fin.last a.len)
  have := (f.toOrderHom (Fin.last a.len)).isLt
  rw [Fin.val_last] at hlast
  omega

/-- Every inert morphism `f : ⦋l⦌ ⟶ ⦋n⦌` is equal to `subinterval (f.toOrderHom 0) l _`. -/
lemma eq_subinterval_of_isInert {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) [IsInert f] :
    f = subinterval (f.toOrderHom 0) l (val_zero_add_len_le_of_isInert f) := by
  ext i : 3
  rw [Fin.ext_iff, IsInert.val_apply (f := f), val_subinterval_toOrderHom_apply]
  omega

/-- Two subinterval morphisms `⦋l⦌ ⟶ ⦋n⦌` coincide if and only if they have the same starting
vertex. -/
lemma subinterval_eq_iff {n : ℕ} {j₁ j₂ l : ℕ} (h₁ : j₁ + l ≤ n) (h₂ : j₂ + l ≤ n) :
    subinterval j₁ l h₁ = subinterval j₂ l h₂ ↔ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h0 := congrArg (fun g : ⦋l⦌ ⟶ ⦋n⦌ ↦ (g.toOrderHom 0 : ℕ)) h
  simpa only [val_subinterval_toOrderHom_apply, Fin.val_zero, zero_add] using h0

/-- A morphism `f : ⦋l⦌ ⟶ ⦋n⦌` is inert if and only if it is of the form `subinterval j l hjl`. -/
lemma isInert_iff_exists_subinterval {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) :
    IsInert f ↔ ∃ (j : ℕ) (hjl : j + l ≤ n), f = subinterval j l hjl :=
  ⟨fun _ ↦ ⟨f.toOrderHom 0, val_zero_add_len_le_of_isInert f, eq_subinterval_of_isInert f⟩,
    fun ⟨_, _, hf⟩ ↦ hf ▸ inferInstance⟩

/-- Every inert morphism `f : ⦋l⦌ ⟶ ⦋n⦌` has a unique starting index `j` expressing `f` as
`subinterval j l hjl`. -/
lemma existsUnique_subinterval_of_isInert {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) [IsInert f] :
    ∃! j : ℕ, ∃ hjl : j + l ≤ n, f = subinterval j l hjl := by
  refine ⟨f.toOrderHom 0, ⟨val_zero_add_len_le_of_isInert f, eq_subinterval_of_isInert f⟩, ?_⟩
  rintro j ⟨hj, hfj⟩
  exact ((subinterval_eq_iff hj (val_zero_add_len_le_of_isInert f)).mp
    (hfj.symm.trans (eq_subinterval_of_isInert f)))

/-- A morphism `f : ⦋l⦌ ⟶ ⦋n⦌` is inert if and only if there exists a unique starting index `j`
with `j + l ≤ n` and `f = subinterval j l hjl`. -/
lemma isInert_iff_existsUnique_subinterval {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) :
    IsInert f ↔ ∃! j : ℕ, ∃ hjl : j + l ≤ n, f = subinterval j l hjl :=
  ⟨fun _ ↦ existsUnique_subinterval_of_isInert f,
    fun h ↦ (isInert_iff_exists_subinterval f).mpr h.exists⟩

/-! ### Orthogonal active-inert factorization system (`\label{thm:active_inert_factorization}`) -/

/-- The intermediate simplex `⦋f (Fin.last a.len) - f 0⦌` in the canonical active-inert
factorization of `f : a ⟶ b`. -/
@[expose, implicit_reducible]
def activeInertMid {a b : SimplexCategory} (f : a ⟶ b) : SimplexCategory :=
  ⦋(f.toOrderHom (Fin.last a.len) : ℕ) - (f.toOrderHom 0 : ℕ)⦌

/-- Unfolded definition of `SimplexCategory.activeInertMid`. -/
lemma activeInertMid_def {a b : SimplexCategory} (f : a ⟶ b) :
    activeInertMid f = ⦋(f.toOrderHom (Fin.last a.len) : ℕ) - (f.toOrderHom 0 : ℕ)⦌ := (rfl)

/-- The combinatorial dimension of `activeInertMid f` is `f (Fin.last a.len) - f 0`. -/
@[simp, grind =]
lemma activeInertMid_len {a b : SimplexCategory} (f : a ⟶ b) :
    (activeInertMid f).len = (f.toOrderHom (Fin.last a.len) : ℕ) - (f.toOrderHom 0 : ℕ) := (rfl)

/-- The active factor `a ⟶ activeInertMid f` of a morphism `f : a ⟶ b` in `SimplexCategory`,
sending `i` to `f i - f 0`. -/
def activePart {a b : SimplexCategory} (f : a ⟶ b) : a ⟶ activeInertMid f :=
  Hom.mk
    { toFun := fun i ↦
        ⟨(f.toOrderHom i : ℕ) - (f.toOrderHom 0 : ℕ), by
          have hi : (f.toOrderHom i : ℕ) ≤ f.toOrderHom (Fin.last a.len) :=
            f.toOrderHom.monotone (Fin.le_last i)
          rw [activeInertMid_len]
          omega⟩
      monotone' := fun _ _ hij ↦ Nat.sub_le_sub_right (f.toOrderHom.monotone hij) _ }

/-- Unfolded definition of `SimplexCategory.activePart`. -/
lemma activePart_def {a b : SimplexCategory} (f : a ⟶ b) :
    activePart f = Hom.mk
      { toFun := fun i ↦
          ⟨(f.toOrderHom i : ℕ) - (f.toOrderHom 0 : ℕ), by
            have hi : (f.toOrderHom i : ℕ) ≤ f.toOrderHom (Fin.last a.len) :=
              f.toOrderHom.monotone (Fin.le_last i)
            rw [activeInertMid_len]
            omega⟩
        monotone' := fun _ _ hij ↦ Nat.sub_le_sub_right (f.toOrderHom.monotone hij) _ } := (rfl)

/-- Natural-number evaluation of `activePart f` at `i`: `(activePart f) i = f i - f 0`. -/
@[simp, grind =]
lemma val_activePart_toOrderHom_apply {a b : SimplexCategory} (f : a ⟶ b)
    (i : Fin (a.len + 1)) :
    ((activePart f).toOrderHom i : ℕ) = (f.toOrderHom i : ℕ) - (f.toOrderHom 0 : ℕ) := (rfl)

/-- The active factor `activePart f` of any morphism `f` is active. -/
instance {a b : SimplexCategory} (f : a ⟶ b) : IsActive (activePart f) where
  map_zero := by
    rw [Fin.ext_iff, val_activePart_toOrderHom_apply, Fin.val_zero, Nat.sub_self]
  map_last := by
    rw [Fin.ext_iff, val_activePart_toOrderHom_apply, Fin.val_last, activeInertMid_len]

/-- The inert factor `activeInertMid f ⟶ b` of a morphism `f : a ⟶ b` in `SimplexCategory`,
sending `r` to `r + f 0`. -/
def inertPart {a b : SimplexCategory} (f : a ⟶ b) : activeInertMid f ⟶ b :=
  Hom.mk
    { toFun := fun r ↦
        ⟨(r : ℕ) + (f.toOrderHom 0 : ℕ), by
          have : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom (Fin.last a.len) :=
            f.toOrderHom.monotone (Fin.zero_le _)
          have := (f.toOrderHom (Fin.last a.len)).isLt
          have : (r : ℕ) <
              ((f.toOrderHom (Fin.last a.len) : ℕ) - (f.toOrderHom 0 : ℕ)) + 1 := r.isLt
          omega⟩
      monotone' := fun _ _ hrs ↦ Nat.add_le_add_right hrs _ }

/-- Unfolded definition of `SimplexCategory.inertPart`. -/
lemma inertPart_def {a b : SimplexCategory} (f : a ⟶ b) :
    inertPart f = Hom.mk
      { toFun := fun r ↦
          ⟨(r : ℕ) + (f.toOrderHom 0 : ℕ), by
            have : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom (Fin.last a.len) :=
              f.toOrderHom.monotone (Fin.zero_le _)
            have := (f.toOrderHom (Fin.last a.len)).isLt
            have : (r : ℕ) <
                ((f.toOrderHom (Fin.last a.len) : ℕ) - (f.toOrderHom 0 : ℕ)) + 1 := r.isLt
            omega⟩
        monotone' := fun _ _ hrs ↦ Nat.add_le_add_right hrs _ } := (rfl)

/-- Natural-number evaluation of `inertPart f` at `r`: `(inertPart f) r = r + f 0`. -/
@[simp, grind =]
lemma val_inertPart_toOrderHom_apply {a b : SimplexCategory} (f : a ⟶ b)
    (r : Fin ((activeInertMid f).len + 1)) :
    ((inertPart f).toOrderHom r : ℕ) = (r : ℕ) + (f.toOrderHom 0 : ℕ) := (rfl)

/-- When the codomain of `f` is `⦋n⦌`, `inertPart f` is `subinterval (f.toOrderHom 0) _ _`. -/
lemma inertPart_mk_eq_subinterval {a : SimplexCategory} {n : ℕ} (f : a ⟶ ⦋n⦌) :
    inertPart f = subinterval (f.toOrderHom 0)
      ((f.toOrderHom (Fin.last a.len) : ℕ) - (f.toOrderHom 0 : ℕ))
      (by
        have : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom (Fin.last a.len) :=
          f.toOrderHom.monotone (Fin.zero_le _)
        have hlast := (f.toOrderHom (Fin.last a.len)).isLt
        dsimp only [len_mk] at hlast
        omega) := (rfl)

/-- The inert factor `inertPart f` of any morphism `f` is inert. -/
instance {a b : SimplexCategory} (f : a ⟶ b) : IsInert (inertPart f) where
  val_apply r := by
    simp only [val_inertPart_toOrderHom_apply, Fin.val_zero, zero_add]
    omega

/-- Every morphism `f : a ⟶ b` in `SimplexCategory` factors as `activePart f ≫ inertPart f`. -/
@[reassoc (attr := simp)]
lemma activePart_comp_inertPart {a b : SimplexCategory} (f : a ⟶ b) :
    activePart f ≫ inertPart f = f := by
  ext i : 3
  rw [Fin.ext_iff]
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    val_inertPart_toOrderHom_apply, val_activePart_toOrderHom_apply]
  have : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom i := f.toOrderHom.monotone (Fin.zero_le i)
  omega

/-- The canonical `MapFactorizationData` of `f : a ⟶ b` with respect to `active` and `inert`. -/
@[expose, simps]
def activeInertFactorizationData {a b : SimplexCategory} (f : a ⟶ b) :
    active.MapFactorizationData inert f where
  Z := activeInertMid f
  i := activePart f
  p := inertPart f
  fac := activePart_comp_inertPart f
  hi := (active_iff (activePart f)).mpr inferInstance
  hp := (inert_iff (inertPart f)).mpr inferInstance

/-- `SimplexCategory` admits active-inert factorizations in the sense of `MorphismProperty`. -/
instance : active.HasFactorization inert where
  nonempty_mapFactorizationData f := ⟨activeInertFactorizationData f⟩

/-- Any active-inert factorization `g ≫ h = f` of `f` has intermediate object
`activeInertMid f`. -/
lemma eq_activeInertMid_of_fac {a b c : SimplexCategory} {f : a ⟶ b} {g : a ⟶ c} {h : c ⟶ b}
    [IsActive g] [IsInert h] (hfac : g ≫ h = f) : c = activeInertMid f := by
  have h0 : h.toOrderHom 0 = f.toOrderHom 0 := by
    have h0' := congrArg (fun φ : a ⟶ b ↦ φ.toOrderHom 0) hfac
    simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      IsActive.map_zero (f := g)] using h0'
  have hlast : h.toOrderHom (Fin.last c.len) = f.toOrderHom (Fin.last a.len) := by
    have hlast' := congrArg (fun φ : a ⟶ b ↦ φ.toOrderHom (Fin.last a.len)) hfac
    simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      IsActive.map_last (f := g)] using hlast'
  have hinert := IsInert.val_apply (f := h) (Fin.last c.len)
  rw [hlast, h0, Fin.val_last] at hinert
  ext
  rw [activeInertMid_len]
  omega

/-- If `f : a ⟶ b` is active, then `activeInertMid f = b`. -/
lemma activeInertMid_eq_of_isActive {a b : SimplexCategory} (f : a ⟶ b) [IsActive f] :
    activeInertMid f = b :=
  (eq_activeInertMid_of_fac (Category.comp_id f)).symm

/-- If `f : a ⟶ b` is inert, then `activeInertMid f = a`. -/
lemma activeInertMid_eq_of_isInert {a b : SimplexCategory} (f : a ⟶ b) [IsInert f] :
    activeInertMid f = a :=
  (eq_activeInertMid_of_fac (Category.id_comp f)).symm

/-- Any active-inert factorization `g ≫ h = f` through `activeInertMid f` coincides strictly
with `(activePart f, inertPart f)`. -/
lemma eq_activePart_and_eq_inertPart_of_fac {a b : SimplexCategory} {f : a ⟶ b}
    {g : a ⟶ activeInertMid f} {h : activeInertMid f ⟶ b} [IsActive g] [IsInert h]
    (hfac : g ≫ h = f) : g = activePart f ∧ h = inertPart f := by
  have h0 : h.toOrderHom 0 = f.toOrderHom 0 := by
    have h0' := congrArg (fun φ : a ⟶ b ↦ φ.toOrderHom 0) hfac
    simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      IsActive.map_zero (f := g)] using h0'
  have hh : h = inertPart f := by
    ext r : 3
    rw [Fin.ext_iff, IsInert.val_apply (f := h), h0, val_inertPart_toOrderHom_apply]
    omega
  refine ⟨?_, hh⟩
  exact (cancel_mono (inertPart f)).mp (by rw [activePart_comp_inertPart, ← hh, hfac])

/-- Strict uniqueness of active-inert factorizations: any two active-inert factorizations of the
same morphism have equal intermediate objects and coincide via `eqToHom`. -/
lemma active_inert_fac_unique {a b c c' : SimplexCategory} {g₁ : a ⟶ c} {h₁ : c ⟶ b}
    {g₂ : a ⟶ c'} {h₂ : c' ⟶ b} [IsActive g₁] [IsInert h₁] [IsActive g₂] [IsInert h₂]
    (h : g₁ ≫ h₁ = g₂ ≫ h₂) :
    ∃ hc : c = c', g₁ ≫ eqToHom hc = g₂ ∧ eqToHom hc ≫ h₂ = h₁ := by
  have hc : c = c' := (eq_activeInertMid_of_fac h).trans (eq_activeInertMid_of_fac rfl).symm
  refine ⟨hc, ?_⟩
  subst hc
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hh : h₂ = h₁ := by
    have h0 : h₁.toOrderHom 0 = h₂.toOrderHom 0 := by
      have h0' := congrArg (fun φ : a ⟶ b ↦ φ.toOrderHom 0) h
      simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        IsActive.map_zero (f := g₁), IsActive.map_zero (f := g₂)] using h0'
    ext r : 3
    rw [Fin.ext_iff, IsInert.val_apply (f := h₂), IsInert.val_apply (f := h₁), h0]
  exact ⟨(cancel_mono h₁).mp (h.trans (hh ▸ rfl)), hh⟩

private lemma activeInertLift_ge {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v)
    (k : Fin (b.len + 1)) :
    (m.toOrderHom 0 : ℕ) ≤ v.toOrderHom k := by
  have hv0 : v.toOrderHom 0 = m.toOrderHom (u.toOrderHom 0) := by
    have h0 := congrArg (fun φ : a ⟶ y ↦ φ.toOrderHom 0) hcomm.symm
    simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      IsActive.map_zero (f := g)] using h0
  have := IsInert.val_apply (f := m) (u.toOrderHom 0)
  have hvk : (v.toOrderHom 0 : ℕ) ≤ v.toOrderHom k := v.toOrderHom.monotone (Fin.zero_le k)
  rw [hv0] at hvk
  omega

private lemma activeInertLift_bound {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v)
    (k : Fin (b.len + 1)) :
    (v.toOrderHom k : ℕ) - (m.toOrderHom 0 : ℕ) < x.len + 1 := by
  have hvlast : v.toOrderHom (Fin.last b.len) = m.toOrderHom (u.toOrderHom (Fin.last a.len)) := by
    have hlast := congrArg (fun φ : a ⟶ y ↦ φ.toOrderHom (Fin.last a.len)) hcomm.symm
    simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      IsActive.map_last (f := g)] using hlast
  have := IsInert.val_apply (f := m) (u.toOrderHom (Fin.last a.len))
  have := (u.toOrderHom (Fin.last a.len)).isLt
  have hvk : (v.toOrderHom k : ℕ) ≤ v.toOrderHom (Fin.last b.len) :=
    v.toOrderHom.monotone (Fin.le_last k)
  rw [hvlast] at hvk
  omega

/-- The explicit diagonal lift `b ⟶ x` in a commutative square `u ≫ m = g ≫ v` from an active
morphism `g : a ⟶ b` to an inert morphism `m : x ⟶ y`, sending `k` to `v k - m 0`. -/
def activeInertLift {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v) : b ⟶ x :=
  Hom.mk
    { toFun := fun k ↦
        ⟨(v.toOrderHom k : ℕ) - (m.toOrderHom 0 : ℕ), activeInertLift_bound hcomm k⟩
      monotone' := fun _ _ hk ↦ Nat.sub_le_sub_right (v.toOrderHom.monotone hk) _ }

/-- Unfolded definition of `SimplexCategory.activeInertLift`. -/
lemma activeInertLift_def {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v) :
    activeInertLift hcomm = Hom.mk
      { toFun := fun k ↦
          ⟨(v.toOrderHom k : ℕ) - (m.toOrderHom 0 : ℕ), by
            have hvlast : v.toOrderHom (Fin.last b.len) =
                m.toOrderHom (u.toOrderHom (Fin.last a.len)) := by
              have hlast := congrArg (fun φ : a ⟶ y ↦ φ.toOrderHom (Fin.last a.len)) hcomm.symm
              simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
                IsActive.map_last (f := g)] using hlast
            have := IsInert.val_apply (f := m) (u.toOrderHom (Fin.last a.len))
            have := (u.toOrderHom (Fin.last a.len)).isLt
            have hvk : (v.toOrderHom k : ℕ) ≤ v.toOrderHom (Fin.last b.len) :=
              v.toOrderHom.monotone (Fin.le_last k)
            rw [hvlast] at hvk
            omega⟩
        monotone' := fun _ _ hk ↦ Nat.sub_le_sub_right (v.toOrderHom.monotone hk) _ } := (rfl)

/-- Natural-number evaluation of `activeInertLift hcomm` at `k`: `v k - m 0`. -/
@[simp, grind =]
lemma val_activeInertLift_toOrderHom_apply {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v)
    (k : Fin (b.len + 1)) :
    ((activeInertLift hcomm).toOrderHom k : ℕ) =
      (v.toOrderHom k : ℕ) - (m.toOrderHom 0 : ℕ) := (rfl)

/-- Lower-right triangle of the active-inert diagonal lift: `activeInertLift hcomm ≫ m = v`. -/
@[reassoc (attr := simp)]
lemma activeInertLift_comp {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v) :
    activeInertLift hcomm ≫ m = v := by
  ext k : 3
  rw [Fin.ext_iff]
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  rw [IsInert.val_apply (f := m), val_activeInertLift_toOrderHom_apply]
  have := activeInertLift_ge hcomm k
  omega

/-- Upper-left triangle of the active-inert diagonal lift: `g ≫ activeInertLift hcomm = u`. -/
@[reassoc (attr := simp)]
lemma comp_activeInertLift {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v) :
    g ≫ activeInertLift hcomm = u := by
  apply (cancel_mono m).mp
  rw [Category.assoc, activeInertLift_comp, hcomm]

/-- Any morphism `l : b ⟶ x` satisfying `l ≫ m = v` in an active-inert commutative square equals
`activeInertLift hcomm`. -/
lemma eq_activeInertLift_of_comp {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v)
    {l : b ⟶ x} (hl : l ≫ m = v) : l = activeInertLift hcomm :=
  (cancel_mono m).mp (hl.trans (activeInertLift_comp hcomm).symm)

/-- Orthogonality of active and inert morphisms: every commutative square `u ≫ m = g ≫ v` with
`g` active and `m` inert admits a unique diagonal lift `l : b ⟶ x`. -/
lemma existsUnique_lift_of_isActive_of_isInert {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y}
    {g : a ⟶ b} {m : x ⟶ y} [IsActive g] [IsInert m] (hcomm : u ≫ m = g ≫ v) :
    ∃! l : b ⟶ x, g ≫ l = u ∧ l ≫ m = v :=
  ⟨activeInertLift hcomm, ⟨comp_activeInertLift hcomm, activeInertLift_comp hcomm⟩,
    fun _ ⟨_, hlm⟩ ↦ eq_activeInertLift_of_comp hcomm hlm⟩

/-- Every commutative square from an active morphism to an inert morphism in `SimplexCategory`
has a lift. -/
instance {a b x y : SimplexCategory} {u : a ⟶ x} {v : b ⟶ y} {g : a ⟶ b} {m : x ⟶ y}
    [IsActive g] [IsInert m] (sq : CommSq u g m v) : sq.HasLift :=
  ⟨⟨{ l := activeInertLift sq.w }⟩⟩

/-- Every active morphism in `SimplexCategory` has the left lifting property with respect to every
inert morphism. -/
instance {a b x y : SimplexCategory} (g : a ⟶ b) (m : x ⟶ y) [IsActive g] [IsInert m] :
    HasLiftingProperty g m :=
  ⟨fun sq ↦ ⟨⟨{ l := activeInertLift sq.w }⟩⟩⟩

/-! ### Reversal symmetry of factorizations (`\label{cor:active_inert_rev_factorization}`) -/

/-- Order reversal preserves the intermediate simplex `activeInertMid` of the canonical
active-inert factorization. -/
@[simp]
lemma activeInertMid_rev_map {a b : SimplexCategory} (f : a ⟶ b) :
    activeInertMid (rev.map f) = activeInertMid f := by
  have hfac : rev.map (activePart f) ≫ rev.map (inertPart f) = rev.map f := by
    rw [← rev.map_comp, activePart_comp_inertPart]
  exact (eq_activeInertMid_of_fac hfac).symm

/-- Order reversal preserves the dimension `(activeInertMid f).len` of the intermediate simplex in
the canonical active-inert factorization. -/
lemma activeInertMid_rev_map_len {a b : SimplexCategory} (f : a ⟶ b) :
    (activeInertMid (rev.map f)).len = (activeInertMid f).len :=
  congrArg len (activeInertMid_rev_map f)

private lemma rev_map_activePart_comp_inertPart_eq {a b : SimplexCategory} (f : a ⟶ b) :
    (rev.map (activePart f) ≫ eqToHom (activeInertMid_rev_map f).symm) ≫
      (eqToHom (activeInertMid_rev_map f) ≫ rev.map (inertPart f)) = rev.map f := by
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← rev.map_comp, activePart_comp_inertPart]

/-- The active factor of `rev.map f` agrees with `rev.map (activePart f)` up to `eqToHom`. -/
lemma activePart_rev_map {a b : SimplexCategory} (f : a ⟶ b) :
    activePart (rev.map f) =
      rev.map (activePart f) ≫ eqToHom (activeInertMid_rev_map f).symm :=
  (eq_activePart_and_eq_inertPart_of_fac (rev_map_activePart_comp_inertPart_eq f)).1.symm

/-- Composing `activePart (rev.map f)` with `eqToHom (activeInertMid_rev_map f)` yields
`rev.map (activePart f)`. -/
@[reassoc]
lemma activePart_rev_map_comp_eqToHom {a b : SimplexCategory} (f : a ⟶ b) :
    activePart (rev.map f) ≫ eqToHom (activeInertMid_rev_map f) = rev.map (activePart f) := by
  rw [activePart_rev_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The inert factor of `rev.map f` agrees with `rev.map (inertPart f)` up to `eqToHom`. -/
lemma inertPart_rev_map {a b : SimplexCategory} (f : a ⟶ b) :
    inertPart (rev.map f) =
      eqToHom (activeInertMid_rev_map f) ≫ rev.map (inertPart f) :=
  (eq_activePart_and_eq_inertPart_of_fac (rev_map_activePart_comp_inertPart_eq f)).2.symm

/-- Precomposing `inertPart (rev.map f)` with `eqToHom (activeInertMid_rev_map f).symm` yields
`rev.map (inertPart f)`. -/
@[reassoc]
lemma eqToHom_comp_inertPart_rev_map {a b : SimplexCategory} (f : a ⟶ b) :
    eqToHom (activeInertMid_rev_map f).symm ≫ inertPart (rev.map f) = rev.map (inertPart f) := by
  rw [inertPart_rev_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- For `f : a ⟶ ⦋n⦌`, reversing `inertPart f` yields the contiguous subinterval inclusion
starting at `n - f (Fin.last a.len)` of length `(activeInertMid f).len`. -/
lemma rev_map_inertPart_mk_eq_subinterval {a : SimplexCategory} {n : ℕ} (f : a ⟶ ⦋n⦌) :
    rev.map (inertPart f) =
      subinterval (n - (f.toOrderHom (Fin.last a.len) : ℕ)) (activeInertMid f).len
        (by
          have : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom (Fin.last a.len) :=
            f.toOrderHom.monotone (Fin.zero_le _)
          have hlast := (f.toOrderHom (Fin.last a.len)).isLt
          dsimp only [len_mk] at hlast
          rw [activeInertMid_len]
          omega) := by
  rw [inertPart_mk_eq_subinterval, rev_map_subinterval]
  refine (subinterval_eq_iff _ _).mpr ?_
  have : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom (Fin.last a.len) :=
    f.toOrderHom.monotone (Fin.zero_le _)
  omega

/-- For `f : ⦋m⦌ ⟶ ⦋n⦌`, `inertPart (rev.map f)` transported along `activeInertMid_rev_map f`
equals the contiguous subinterval inclusion starting at `n - f (Fin.last m)` of length
`(activeInertMid f).len`. -/
lemma eqToHom_comp_inertPart_rev_map_mk_eq_subinterval {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    eqToHom (activeInertMid_rev_map f).symm ≫ inertPart (rev.map f) =
      subinterval (n - (f.toOrderHom (Fin.last m) : ℕ)) (activeInertMid f).len
        (by
          have : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom (Fin.last m) :=
            f.toOrderHom.monotone (Fin.zero_le _)
          have hlast := (f.toOrderHom (Fin.last m)).isLt
          dsimp only [len_mk] at hlast
          rw [activeInertMid_len]
          dsimp only [len_mk]
          omega) :=
  (eqToHom_comp_inertPart_rev_map f).trans (rev_map_inertPart_mk_eq_subinterval f)

end SimplexCategory
