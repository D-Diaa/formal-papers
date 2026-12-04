module

public import Mathlib.Basic.Rel
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Basic

/-!
# Finite-Grid Domino Tiling Systems, Boundary Collapses, and Encodings

This module formalizes finite-grid tiling systems over an arbitrary tile alphabet `T : Type u`:

- **Point-boundary finite-grid tiling systems (`Tiling.FiniteGridTiling`,
  `Tiling.FiniteGridTiling.HasSolution`)**: structures `(origin, topEdge, rightEdge, horiz, vert)`
  with horizontal and vertical matching relations `SetRel T T` and existential solvability over
  positive grid dimensions `0 < n, 0 < m`, including subtraction-form boundary equivalence
  (`hasSolution_iff_sub`), equivalence invariance (`HasSolution.of_equiv`), transpose symmetry
  (`HasSolution.flip_iff`), and the exact characterization of strict single-tile boundary conditions
  (`FiniteGridTiling.hasSolution_iff_origin_eq` and `not_exists_two_by_two_isSolution`).
- **Set-boundary finite-grid tiling systems (`Tiling.BorderedGridTiling`,
  `Tiling.BorderedGridTiling.HasSolution`)**: generalizations equipping `topEdge, rightEdge : Set T`
  as boundary predicates so that corner cells `(n - 1, m - 1)` may lie in `topEdge ∩ rightEdge`,
  embedding `FiniteGridTiling` via singletons (`BorderedGridTiling.ofFiniteGridTiling`) while
  admitting non-degenerate $n \times m$ solutions for all $n, m \ge 1$.
- **Decidable finite-type concrete systems and primitive-recursive codings
  (`Tiling.FinGridTiling`, `Tiling.FinBorderedGridTiling`)**: explicit `Fin numTiles` systems
  with `Bool`-valued matching relations, decidable grid-solution checkers (`IsSolutionBool`), and
  `Primcodable` instances via `ℕ × ℕ × ℕ × ℕ × List Bool × List Bool`.
- **Positive and negative witnesses**: concrete $1 \times 1$ and $2 \times 2$ solved systems as well
  as negative non-solvability witnesses with separated origin/edge tiles, empty vertical matching,
  and forbidden origin transitions.

## Main declarations

- `Tiling.FiniteGridTiling`, `Tiling.FiniteGridTiling.IsSolution`,
  `Tiling.FiniteGridTiling.HasSolution`: point-boundary finite-grid tiling systems and solutions.
- `Tiling.FiniteGridTiling.hasSolution_iff_sub`,
  `Tiling.FiniteGridTiling.HasSolution.of_equiv`, `Tiling.FiniteGridTiling.HasSolution.flip_iff`,
  `Tiling.FiniteGridTiling.hasSolution_iff_origin_eq`:
  structural equivalences and single-tile boundary collapse.
- `Tiling.BorderedGridTiling`, `Tiling.BorderedGridTiling.IsSolution`,
  `Tiling.BorderedGridTiling.HasSolution`, `Tiling.BorderedGridTiling.ofFiniteGridTiling`:
  set-boundary finite-grid tiling systems supporting general $n \times m$ grids.
- `Tiling.FinGridTiling`, `Tiling.FinBorderedGridTiling`,
  `Tiling.FinBorderedGridTiling.IsSolutionBool`:
  decidable concrete systems and `Primcodable` instances.
-/

public section

namespace Tiling

universe u v

/-! ### 1. Point-Boundary Finite-Grid Tiling Systems -/

/-- A finite-grid tiling system over tile alphabet `T : Type u`, specifying distinguished tiles
`origin`, `topEdge`, `rightEdge` together with horizontal and vertical matching relations. -/
@[ext]
structure FiniteGridTiling (T : Type u) : Type u where
  /-- Designated origin tile required at coordinate `(0, 0)`. -/
  origin : T
  /-- Designated top-edge tile required along `j + 1 = m`. -/
  topEdge : T
  /-- Designated right-edge tile required along `i + 1 = n`. -/
  rightEdge : T
  /-- Horizontal adjacency matching relation `(t₁, t₂) ∈ horiz`. -/
  horiz : SetRel T T
  /-- Vertical adjacency matching relation `(t₁, t₂) ∈ vert`. -/
  vert : SetRel T T

namespace FiniteGridTiling

variable {T : Type u} {S : Type v}

/-- Predicate stating that `τ : Fin n → Fin m → T` is a valid tiling of an `n × m` grid
(`0 < n`, `0 < m`) for `sys : FiniteGridTiling T`. -/
def IsSolution (sys : FiniteGridTiling T) {n m : ℕ} (_hn : 0 < n) (_hm : 0 < m)
    (τ : Fin n → Fin m → T) : Prop :=
  (∀ (i : Fin n) (j : Fin m) (hi : i.1 + 1 < n), (τ i j, τ ⟨i.1 + 1, hi⟩ j) ∈ sys.horiz) ∧
  (∀ (i : Fin n) (j : Fin m) (hj : j.1 + 1 < m), (τ i j, τ i ⟨j.1 + 1, hj⟩) ∈ sys.vert) ∧
  (∀ (i : Fin n) (j : Fin m), τ i j = sys.origin ↔ i.1 = 0 ∧ j.1 = 0) ∧
  (∀ (i : Fin n) (j : Fin m), τ i j = sys.rightEdge ↔ i.1 + 1 = n) ∧
  (∀ (i : Fin n) (j : Fin m), τ i j = sys.topEdge ↔ j.1 + 1 = m)

/-- Definitional expansion of `FiniteGridTiling.IsSolution`. -/
lemma isSolution_def (sys : FiniteGridTiling T) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (τ : Fin n → Fin m → T) :
    sys.IsSolution hn hm τ =
      ((∀ (i : Fin n) (j : Fin m) (hi : i.1 + 1 < n),
          (τ i j, τ ⟨i.1 + 1, hi⟩ j) ∈ sys.horiz) ∧
       (∀ (i : Fin n) (j : Fin m) (hj : j.1 + 1 < m),
          (τ i j, τ i ⟨j.1 + 1, hj⟩) ∈ sys.vert) ∧
       (∀ (i : Fin n) (j : Fin m), τ i j = sys.origin ↔ i.1 = 0 ∧ j.1 = 0) ∧
       (∀ (i : Fin n) (j : Fin m), τ i j = sys.rightEdge ↔ i.1 + 1 = n) ∧
       (∀ (i : Fin n) (j : Fin m), τ i j = sys.topEdge ↔ j.1 + 1 = m)) := by rfl

/-- Unfolding characterization of `FiniteGridTiling.IsSolution`. -/
@[simp]
theorem isSolution_iff (sys : FiniteGridTiling T) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (τ : Fin n → Fin m → T) :
    sys.IsSolution hn hm τ ↔
      (∀ (i : Fin n) (j : Fin m) (hi : i.1 + 1 < n),
        (τ i j, τ ⟨i.1 + 1, hi⟩ j) ∈ sys.horiz) ∧
      (∀ (i : Fin n) (j : Fin m) (hj : j.1 + 1 < m),
        (τ i j, τ i ⟨j.1 + 1, hj⟩) ∈ sys.vert) ∧
      (∀ (i : Fin n) (j : Fin m), τ i j = sys.origin ↔ i.1 = 0 ∧ j.1 = 0) ∧
      (∀ (i : Fin n) (j : Fin m), τ i j = sys.rightEdge ↔ i.1 + 1 = n) ∧
      (∀ (i : Fin n) (j : Fin m), τ i j = sys.topEdge ↔ j.1 + 1 = m) := Iff.rfl

/-- Existence of a finite-grid tiling solution for `sys : FiniteGridTiling T`. -/
def HasSolution (sys : FiniteGridTiling T) : Prop :=
  ∃ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (τ : Fin n → Fin m → T), sys.IsSolution hn hm τ

/-- Definitional expansion of `FiniteGridTiling.HasSolution`. -/
lemma hasSolution_def (sys : FiniteGridTiling T) :
    sys.HasSolution =
      ∃ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (τ : Fin n → Fin m → T),
        sys.IsSolution hn hm τ := by rfl

/-- Unfolding characterization of `FiniteGridTiling.HasSolution`. -/
@[simp]
theorem hasSolution_iff (sys : FiniteGridTiling T) :
    sys.HasSolution ↔
      ∃ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (τ : Fin n → Fin m → T),
        sys.IsSolution hn hm τ := Iff.rfl

/-- Equivalence between `HasSolution` and the subtraction-indexed boundary formulation
`i < n - 1`, `j < m - 1`, `i = n - 1`, `j = m - 1`. -/
theorem hasSolution_iff_sub (sys : FiniteGridTiling T) :
    sys.HasSolution ↔
      ∃ (n m : ℕ) (_ : 0 < n) (_ : 0 < m) (τ : Fin n → Fin m → T),
        (∀ (i : Fin n) (j : Fin m) (hi : i.1 < n - 1),
          (τ i j, τ ⟨i.1 + 1, by omega⟩ j) ∈ sys.horiz) ∧
        (∀ (i : Fin n) (j : Fin m) (hj : j.1 < m - 1),
          (τ i j, τ i ⟨j.1 + 1, by omega⟩) ∈ sys.vert) ∧
        (∀ (i : Fin n) (j : Fin m), τ i j = sys.origin ↔ i.1 = 0 ∧ j.1 = 0) ∧
        (∀ (i : Fin n) (j : Fin m), τ i j = sys.rightEdge ↔ i.1 = n - 1) ∧
        (∀ (i : Fin n) (j : Fin m), τ i j = sys.topEdge ↔ j.1 = m - 1) := by
  constructor
  · rintro ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
    refine ⟨n, m, hn, hm, τ,
      fun i j hi ↦ hH i j (by omega),
      fun i j hj ↦ hV i j (by omega),
      hO,
      fun i j ↦ (hR i j).trans (by omega),
      fun i j ↦ (hT i j).trans (by omega)⟩
  · rintro ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
    refine ⟨n, m, hn, hm, τ,
      fun i j hi ↦ hH i j (by omega),
      fun i j hj ↦ hV i j (by omega),
      hO,
      fun i j ↦ (hR i j).trans (by omega),
      fun i j ↦ (hT i j).trans (by omega)⟩

/-- Transport a `FiniteGridTiling T` along an equivalence `e : T ≃ S`. -/
def map (e : T ≃ S) (sys : FiniteGridTiling T) : FiniteGridTiling S where
  origin := e sys.origin
  topEdge := e sys.topEdge
  rightEdge := e sys.rightEdge
  horiz := Prod.map e e '' sys.horiz
  vert := Prod.map e e '' sys.vert

/-- Definitional expansion of `FiniteGridTiling.map`. -/
lemma map_def (e : T ≃ S) (sys : FiniteGridTiling T) :
    sys.map e = {
      origin := e sys.origin, topEdge := e sys.topEdge, rightEdge := e sys.rightEdge,
      horiz := Prod.map e e '' sys.horiz, vert := Prod.map e e '' sys.vert } := by rfl

/-- Origin tile of `sys.map e`. -/
@[simp] theorem map_origin (e : T ≃ S) (sys : FiniteGridTiling T) :
    (sys.map e).origin = e sys.origin := by rfl

/-- Top-edge tile of `sys.map e`. -/
@[simp] theorem map_topEdge (e : T ≃ S) (sys : FiniteGridTiling T) :
    (sys.map e).topEdge = e sys.topEdge := by rfl

/-- Right-edge tile of `sys.map e`. -/
@[simp] theorem map_rightEdge (e : T ≃ S) (sys : FiniteGridTiling T) :
    (sys.map e).rightEdge = e sys.rightEdge := by rfl

/-- Horizontal membership in `sys.map e`. -/
@[simp] theorem mem_map_horiz (e : T ≃ S) (sys : FiniteGridTiling T) (a b : T) :
    (e a, e b) ∈ (sys.map e).horiz ↔ (a, b) ∈ sys.horiz := by
  constructor
  · rintro ⟨⟨a', b'⟩, hab, hpair⟩
    have ha : a' = a := e.injective (congrArg Prod.fst hpair)
    have hb : b' = b := e.injective (congrArg Prod.snd hpair)
    subst ha; subst hb; exact hab
  · intro hab; exact ⟨(a, b), hab, rfl⟩

/-- Vertical membership in `sys.map e`. -/
@[simp] theorem mem_map_vert (e : T ≃ S) (sys : FiniteGridTiling T) (a b : T) :
    (e a, e b) ∈ (sys.map e).vert ↔ (a, b) ∈ sys.vert := by
  constructor
  · rintro ⟨⟨a', b'⟩, hab, hpair⟩
    have ha : a' = a := e.injective (congrArg Prod.fst hpair)
    have hb : b' = b := e.injective (congrArg Prod.snd hpair)
    subst ha; subst hb; exact hab
  · intro hab; exact ⟨(a, b), hab, rfl⟩

/-- Mapping a `FiniteGridTiling` by `Equiv.refl T` is the identity. -/
@[simp] theorem map_refl (sys : FiniteGridTiling T) : sys.map (Equiv.refl T) = sys := by
  ext <;> simp [map]

/-- Solvability is preserved forward under an equivalence of tile alphabets. -/
theorem HasSolution.of_equiv (e : T ≃ S) {sys : FiniteGridTiling T}
    (h : sys.HasSolution) : (sys.map e).HasSolution := by
  rcases h with ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
  refine ⟨n, m, hn, hm, fun i j ↦ e (τ i j),
    fun i j hi ↦ (mem_map_horiz e sys _ _).mpr (hH i j hi),
    fun i j hj ↦ (mem_map_vert e sys _ _).mpr (hV i j hj),
    fun i j ↦ by simpa [e.apply_eq_iff_eq] using hO i j,
    fun i j ↦ by simpa [e.apply_eq_iff_eq] using hR i j,
    fun i j ↦ by simpa [e.apply_eq_iff_eq] using hT i j⟩

/-- Solvability is invariant under equivalence of tile alphabets. -/
theorem hasSolution_map_iff (e : T ≃ S) (sys : FiniteGridTiling T) :
    (sys.map e).HasSolution ↔ sys.HasSolution := by
  refine ⟨fun h ↦ ?_, HasSolution.of_equiv e⟩
  rcases h with ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
  refine ⟨n, m, hn, hm, fun i j ↦ e.symm (τ i j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi
    rw [← mem_map_horiz e sys]
    simpa using hH i j hi
  · intro i j hj
    rw [← mem_map_vert e sys]
    simpa using hV i j hj
  · intro i j; simpa [Equiv.symm_apply_eq] using hO i j
  · intro i j; simpa [Equiv.symm_apply_eq] using hR i j
  · intro i j; simpa [Equiv.symm_apply_eq] using hT i j

/-- Transpose a `FiniteGridTiling`, swapping `topEdge ↔ rightEdge` and `horiz ↔ vert`. -/
def flip (sys : FiniteGridTiling T) : FiniteGridTiling T where
  origin := sys.origin
  topEdge := sys.rightEdge
  rightEdge := sys.topEdge
  horiz := sys.vert
  vert := sys.horiz

/-- Definitional expansion of `FiniteGridTiling.flip`. -/
lemma flip_def (sys : FiniteGridTiling T) :
    sys.flip = {
      origin := sys.origin, topEdge := sys.rightEdge, rightEdge := sys.topEdge,
      horiz := sys.vert, vert := sys.horiz } := by rfl

/-- `FiniteGridTiling.flip` is involutive. -/
@[simp] theorem flip_flip (sys : FiniteGridTiling T) : sys.flip.flip = sys := by
  ext <;> simp [flip]

/-- Solvability of `sys.flip` is equivalent to solvability of `sys`. -/
theorem HasSolution.flip_iff (sys : FiniteGridTiling T) :
    sys.flip.HasSolution ↔ sys.HasSolution := by
  have forward : ∀ s : FiniteGridTiling T, s.HasSolution → s.flip.HasSolution := by
    rintro s ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
    exact ⟨m, n, hm, hn, fun j i ↦ τ i j,
      fun j i hj ↦ by simpa [flip] using hV i j hj,
      fun j i hi ↦ by simpa [flip] using hH i j hi,
      fun j i ↦ by simpa [flip] using (hO i j).trans and_comm,
      fun j i ↦ by simpa [flip] using hT i j,
      fun j i ↦ by simpa [flip] using hR i j⟩
  exact ⟨fun h ↦ flip_flip sys ▸ forward sys.flip h, forward sys⟩

/-- Under the strict single-tile boundary conditions `(t3)` and `(t4)`, every valid solution
forces `n = 1`, `m = 1`, and `origin = rightEdge = topEdge`. -/
theorem IsSolution.eq_one_one {sys : FiniteGridTiling T} {n m : ℕ} {hn : 0 < n} {hm : 0 < m}
    {τ : Fin n → Fin m → T} (h : sys.IsSolution hn hm τ) :
    n = 1 ∧ m = 1 ∧ sys.origin = sys.rightEdge ∧ sys.origin = sys.topEdge := by
  rcases h with ⟨_, _, hO, hR, hT⟩
  let iMax : Fin n := ⟨n - 1, by omega⟩
  let jMax : Fin m := ⟨m - 1, by omega⟩
  have hCornerR : τ iMax jMax = sys.rightEdge := (hR iMax jMax).mpr (by simp [iMax]; omega)
  have hCornerT : τ iMax jMax = sys.topEdge := (hT iMax jMax).mpr (by simp [jMax]; omega)
  have hRT : sys.rightEdge = sys.topEdge := hCornerR.symm.trans hCornerT
  have hBotR : τ iMax ⟨0, hm⟩ = sys.rightEdge := (hR iMax ⟨0, hm⟩).mpr (by simp [iMax]; omega)
  have hm1 : m = 1 := by
    have h0 := (hT iMax ⟨0, hm⟩).mp (hBotR.trans hRT)
    dsimp at h0
    omega
  have hLeftT : τ ⟨0, hn⟩ jMax = sys.topEdge := (hT ⟨0, hn⟩ jMax).mpr (by simp [jMax]; omega)
  have hn1 : n = 1 := by
    have h0 := (hR ⟨0, hn⟩ jMax).mp (hLeftT.trans hRT.symm)
    dsimp at h0
    omega
  have h00O : τ ⟨0, hn⟩ ⟨0, hm⟩ = sys.origin := (hO ⟨0, hn⟩ ⟨0, hm⟩).mpr ⟨rfl, rfl⟩
  have h00R : τ ⟨0, hn⟩ ⟨0, hm⟩ = sys.rightEdge := (hR ⟨0, hn⟩ ⟨0, hm⟩).mpr (by omega)
  have h00T : τ ⟨0, hn⟩ ⟨0, hm⟩ = sys.topEdge := (hT ⟨0, hn⟩ ⟨0, hm⟩).mpr (by omega)
  exact ⟨hn1, hm1, h00O.symm.trans h00R, h00O.symm.trans h00T⟩

/-- Exact characterization of `FiniteGridTiling.HasSolution`: a solution exists iff
`sys.origin = sys.rightEdge ∧ sys.origin = sys.topEdge`. -/
theorem hasSolution_iff_origin_eq (sys : FiniteGridTiling T) :
    sys.HasSolution ↔ sys.origin = sys.rightEdge ∧ sys.origin = sys.topEdge := by
  constructor
  · rintro ⟨n, m, hn, hm, τ, h⟩
    have h1 := h.eq_one_one
    exact ⟨h1.2.2.1, h1.2.2.2⟩
  · rintro ⟨hOR, hOT⟩
    refine ⟨1, 1, Nat.one_pos, Nat.one_pos, fun _ _ ↦ sys.origin,
      fun i _ hi ↦ by omega, fun _ j hj ↦ by omega,
      fun i j ↦ by simp [Fin.eq_zero],
      fun i j ↦ by simp [Fin.eq_zero, hOR],
      fun i j ↦ by simp [Fin.eq_zero, hOT]⟩

/-- No `2 × 2` grid can satisfy the strict single-tile boundary conditions of
`FiniteGridTiling.IsSolution`. -/
theorem not_exists_two_by_two_isSolution (T : Type u) :
    ¬ ∃ (sys : FiniteGridTiling T) (τ : Fin 2 → Fin 2 → T),
      sys.IsSolution (by decide) (by decide) τ := by
  rintro ⟨_, _, h⟩
  have := h.eq_one_one.1
  omega

end FiniteGridTiling

/-! ### 2. Set-Boundary Finite-Grid Tiling Systems (Arbitrary Grid Dimensions) -/

/-- A set-boundary finite-grid tiling system over tile alphabet `T : Type u`, where `topEdge` and
`rightEdge` are sets of boundary tiles so that corner cells `(n - 1, m - 1)` may simultaneously
satisfy both boundary conditions on grids of arbitrary dimension `n × m`. -/
@[ext]
structure BorderedGridTiling (T : Type u) : Type u where
  /-- Designated origin tile placed uniquely at `(0, 0)`. -/
  origin : T
  /-- Set of tiles allowed along the top boundary row `j + 1 = m`. -/
  topEdge : Set T
  /-- Set of tiles allowed along the right boundary column `i + 1 = n`. -/
  rightEdge : Set T
  /-- Horizontal adjacency matching relation `(t₁, t₂) ∈ horiz`. -/
  horiz : SetRel T T
  /-- Vertical adjacency matching relation `(t₁, t₂) ∈ vert`. -/
  vert : SetRel T T

namespace BorderedGridTiling

variable {T : Type u} {S : Type v}

/-- Predicate stating that `τ : Fin n → Fin m → T` is a valid tiling of an `n × m` grid
(`0 < n`, `0 < m`) for `sys : BorderedGridTiling T`. -/
def IsSolution (sys : BorderedGridTiling T) {n m : ℕ} (_hn : 0 < n) (_hm : 0 < m)
    (τ : Fin n → Fin m → T) : Prop :=
  (∀ (i : Fin n) (j : Fin m) (hi : i.1 + 1 < n), (τ i j, τ ⟨i.1 + 1, hi⟩ j) ∈ sys.horiz) ∧
  (∀ (i : Fin n) (j : Fin m) (hj : j.1 + 1 < m), (τ i j, τ i ⟨j.1 + 1, hj⟩) ∈ sys.vert) ∧
  (∀ (i : Fin n) (j : Fin m), τ i j = sys.origin ↔ i.1 = 0 ∧ j.1 = 0) ∧
  (∀ (i : Fin n) (j : Fin m), τ i j ∈ sys.rightEdge ↔ i.1 + 1 = n) ∧
  (∀ (i : Fin n) (j : Fin m), τ i j ∈ sys.topEdge ↔ j.1 + 1 = m)

/-- Definitional expansion of `BorderedGridTiling.IsSolution`. -/
lemma isSolution_def (sys : BorderedGridTiling T) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (τ : Fin n → Fin m → T) :
    sys.IsSolution hn hm τ =
      ((∀ (i : Fin n) (j : Fin m) (hi : i.1 + 1 < n),
          (τ i j, τ ⟨i.1 + 1, hi⟩ j) ∈ sys.horiz) ∧
       (∀ (i : Fin n) (j : Fin m) (hj : j.1 + 1 < m),
          (τ i j, τ i ⟨j.1 + 1, hj⟩) ∈ sys.vert) ∧
       (∀ (i : Fin n) (j : Fin m), τ i j = sys.origin ↔ i.1 = 0 ∧ j.1 = 0) ∧
       (∀ (i : Fin n) (j : Fin m), τ i j ∈ sys.rightEdge ↔ i.1 + 1 = n) ∧
       (∀ (i : Fin n) (j : Fin m), τ i j ∈ sys.topEdge ↔ j.1 + 1 = m)) := by rfl

/-- Unfolding characterization of `BorderedGridTiling.IsSolution`. -/
@[simp]
theorem isSolution_iff (sys : BorderedGridTiling T) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (τ : Fin n → Fin m → T) :
    sys.IsSolution hn hm τ ↔
      (∀ (i : Fin n) (j : Fin m) (hi : i.1 + 1 < n),
        (τ i j, τ ⟨i.1 + 1, hi⟩ j) ∈ sys.horiz) ∧
      (∀ (i : Fin n) (j : Fin m) (hj : j.1 + 1 < m),
        (τ i j, τ i ⟨j.1 + 1, hj⟩) ∈ sys.vert) ∧
      (∀ (i : Fin n) (j : Fin m), τ i j = sys.origin ↔ i.1 = 0 ∧ j.1 = 0) ∧
      (∀ (i : Fin n) (j : Fin m), τ i j ∈ sys.rightEdge ↔ i.1 + 1 = n) ∧
      (∀ (i : Fin n) (j : Fin m), τ i j ∈ sys.topEdge ↔ j.1 + 1 = m) := Iff.rfl

/-- Existence of a finite-grid tiling solution for `sys : BorderedGridTiling T`. -/
def HasSolution (sys : BorderedGridTiling T) : Prop :=
  ∃ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (τ : Fin n → Fin m → T), sys.IsSolution hn hm τ

/-- Definitional expansion of `BorderedGridTiling.HasSolution`. -/
lemma hasSolution_def (sys : BorderedGridTiling T) :
    sys.HasSolution =
      ∃ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (τ : Fin n → Fin m → T),
        sys.IsSolution hn hm τ := by rfl

/-- Unfolding characterization of `BorderedGridTiling.HasSolution`. -/
@[simp]
theorem hasSolution_iff (sys : BorderedGridTiling T) :
    sys.HasSolution ↔
      ∃ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (τ : Fin n → Fin m → T),
        sys.IsSolution hn hm τ := Iff.rfl

/-- Subtraction-indexed boundary equivalence for `BorderedGridTiling.HasSolution`. -/
theorem hasSolution_iff_sub (sys : BorderedGridTiling T) :
    sys.HasSolution ↔
      ∃ (n m : ℕ) (_ : 0 < n) (_ : 0 < m) (τ : Fin n → Fin m → T),
        (∀ (i : Fin n) (j : Fin m) (hi : i.1 < n - 1),
          (τ i j, τ ⟨i.1 + 1, by omega⟩ j) ∈ sys.horiz) ∧
        (∀ (i : Fin n) (j : Fin m) (hj : j.1 < m - 1),
          (τ i j, τ i ⟨j.1 + 1, by omega⟩) ∈ sys.vert) ∧
        (∀ (i : Fin n) (j : Fin m), τ i j = sys.origin ↔ i.1 = 0 ∧ j.1 = 0) ∧
        (∀ (i : Fin n) (j : Fin m), τ i j ∈ sys.rightEdge ↔ i.1 = n - 1) ∧
        (∀ (i : Fin n) (j : Fin m), τ i j ∈ sys.topEdge ↔ j.1 = m - 1) := by
  constructor
  · rintro ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
    refine ⟨n, m, hn, hm, τ,
      fun i j hi ↦ hH i j (by omega),
      fun i j hj ↦ hV i j (by omega),
      hO,
      fun i j ↦ (hR i j).trans (by omega),
      fun i j ↦ (hT i j).trans (by omega)⟩
  · rintro ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
    refine ⟨n, m, hn, hm, τ,
      fun i j hi ↦ hH i j (by omega),
      fun i j hj ↦ hV i j (by omega),
      hO,
      fun i j ↦ (hR i j).trans (by omega),
      fun i j ↦ (hT i j).trans (by omega)⟩

/-- Embed a `FiniteGridTiling T` into `BorderedGridTiling T` using singleton boundary sets. -/
def ofFiniteGridTiling (sys : FiniteGridTiling T) : BorderedGridTiling T where
  origin := sys.origin
  topEdge := {sys.topEdge}
  rightEdge := {sys.rightEdge}
  horiz := sys.horiz
  vert := sys.vert

/-- Definitional expansion of `BorderedGridTiling.ofFiniteGridTiling`. -/
lemma ofFiniteGridTiling_def (sys : FiniteGridTiling T) :
    ofFiniteGridTiling sys = {
      origin := sys.origin, topEdge := {sys.topEdge}, rightEdge := {sys.rightEdge},
      horiz := sys.horiz, vert := sys.vert } := by rfl

/-- Exact solvability equivalence between `FiniteGridTiling` and its singleton embedding. -/
theorem ofFiniteGridTiling_hasSolution_iff (sys : FiniteGridTiling T) :
    (ofFiniteGridTiling sys).HasSolution ↔ sys.HasSolution := Iff.rfl

/-- Transport a `BorderedGridTiling T` along an equivalence `e : T ≃ S`. -/
def map (e : T ≃ S) (sys : BorderedGridTiling T) : BorderedGridTiling S where
  origin := e sys.origin
  topEdge := e '' sys.topEdge
  rightEdge := e '' sys.rightEdge
  horiz := Prod.map e e '' sys.horiz
  vert := Prod.map e e '' sys.vert

/-- Definitional expansion of `BorderedGridTiling.map`. -/
lemma map_def (e : T ≃ S) (sys : BorderedGridTiling T) :
    sys.map e = {
      origin := e sys.origin, topEdge := e '' sys.topEdge, rightEdge := e '' sys.rightEdge,
      horiz := Prod.map e e '' sys.horiz, vert := Prod.map e e '' sys.vert } := by rfl

/-- Solvability of `BorderedGridTiling` is preserved by an equivalence of tile alphabets. -/
theorem HasSolution.of_equiv (e : T ≃ S) {sys : BorderedGridTiling T}
    (h : sys.HasSolution) : (sys.map e).HasSolution := by
  rcases h with ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
  refine ⟨n, m, hn, hm, fun i j ↦ e (τ i j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi
    simp only [map]
    exact ⟨(τ i j, τ ⟨i.1 + 1, hi⟩ j), hH i j hi, rfl⟩
  · intro i j hj
    simp only [map]
    exact ⟨(τ i j, τ i ⟨j.1 + 1, hj⟩), hV i j hj, rfl⟩
  · intro i j
    simp only [map, e.apply_eq_iff_eq]
    exact hO i j
  · intro i j
    simp only [map]
    constructor
    · rintro ⟨t, ht, hte⟩; exact (hR i j).mp (e.injective hte ▸ ht)
    · intro h'; exact ⟨τ i j, (hR i j).mpr h', rfl⟩
  · intro i j
    simp only [map]
    constructor
    · rintro ⟨t, ht, hte⟩; exact (hT i j).mp (e.injective hte ▸ ht)
    · intro h'; exact ⟨τ i j, (hT i j).mpr h', rfl⟩

/-- Transpose a `BorderedGridTiling`, swapping `topEdge ↔ rightEdge` and `horiz ↔ vert`. -/
def flip (sys : BorderedGridTiling T) : BorderedGridTiling T where
  origin := sys.origin
  topEdge := sys.rightEdge
  rightEdge := sys.topEdge
  horiz := sys.vert
  vert := sys.horiz

/-- Definitional expansion of `BorderedGridTiling.flip`. -/
lemma flip_def (sys : BorderedGridTiling T) :
    sys.flip = {
      origin := sys.origin, topEdge := sys.rightEdge, rightEdge := sys.topEdge,
      horiz := sys.vert, vert := sys.horiz } := by rfl

/-- `BorderedGridTiling.flip` is involutive. -/
@[simp] theorem flip_flip (sys : BorderedGridTiling T) : sys.flip.flip = sys := by
  ext <;> simp [flip]

/-- Solvability of `sys.flip` is equivalent to solvability of `sys`. -/
theorem HasSolution.flip_iff (sys : BorderedGridTiling T) :
    sys.flip.HasSolution ↔ sys.HasSolution := by
  have forward : ∀ s : BorderedGridTiling T, s.HasSolution → s.flip.HasSolution := by
    rintro s ⟨n, m, hn, hm, τ, hH, hV, hO, hR, hT⟩
    exact ⟨m, n, hm, hn, fun j i ↦ τ i j,
      fun j i hj ↦ by simpa [flip] using hV i j hj,
      fun j i hi ↦ by simpa [flip] using hH i j hi,
      fun j i ↦ by simpa [flip] using (hO i j).trans and_comm,
      fun j i ↦ by simpa [flip] using hT i j,
      fun j i ↦ by simpa [flip] using hR i j⟩
  exact ⟨fun h ↦ flip_flip sys ▸ forward sys.flip h, forward sys⟩

end BorderedGridTiling

/-! ### 3. Decidable Finite Systems and Primitive-Recursive Codings -/

/-- Decidable finite-type concrete point-boundary tiling system over `Fin numTiles`. -/
@[ext]
structure FinGridTiling : Type where
  /-- Number of distinct tiles (must be positive). -/
  numTiles : ℕ
  /-- Positivity witness `0 < numTiles`. -/
  pos : 0 < numTiles
  /-- Designated origin tile. -/
  origin : Fin numTiles
  /-- Designated top-edge tile. -/
  topEdge : Fin numTiles
  /-- Designated right-edge tile. -/
  rightEdge : Fin numTiles
  /-- Decidable horizontal matching matrix. -/
  horizDec : Fin numTiles → Fin numTiles → Bool
  /-- Decidable vertical matching matrix. -/
  vertDec : Fin numTiles → Fin numTiles → Bool

namespace FinGridTiling

/-- Underlying `FiniteGridTiling (Fin sys.numTiles)` of a concrete finite tiling system. -/
def toTiling (sys : FinGridTiling) : FiniteGridTiling (Fin sys.numTiles) where
  origin := sys.origin
  topEdge := sys.topEdge
  rightEdge := sys.rightEdge
  horiz := {p | sys.horizDec p.1 p.2 = true}
  vert := {p | sys.vertDec p.1 p.2 = true}

/-- Definitional expansion of `FinGridTiling.toTiling`. -/
lemma toTiling_def (sys : FinGridTiling) :
    sys.toTiling = {
      origin := sys.origin, topEdge := sys.topEdge, rightEdge := sys.rightEdge,
      horiz := {p | sys.horizDec p.1 p.2 = true},
      vert := {p | sys.vertDec p.1 p.2 = true} } := by rfl

/-- Solvability of a concrete `FinGridTiling`. -/
def HasSolution (sys : FinGridTiling) : Prop := sys.toTiling.HasSolution

/-- Definitional expansion of `FinGridTiling.HasSolution`. -/
lemma hasSolution_def (sys : FinGridTiling) :
    sys.HasSolution = sys.toTiling.HasSolution := by rfl

/-- Unfolding characterization of `FinGridTiling.HasSolution`. -/
@[simp] theorem hasSolution_iff (sys : FinGridTiling) :
    sys.HasSolution ↔ sys.toTiling.HasSolution := Iff.rfl

/-- Transpose of a concrete `FinGridTiling`. -/
@[expose] def flip (sys : FinGridTiling) : FinGridTiling where
  numTiles := sys.numTiles
  pos := sys.pos
  origin := sys.origin
  topEdge := sys.rightEdge
  rightEdge := sys.topEdge
  horizDec := sys.vertDec
  vertDec := sys.horizDec

/-- Definitional expansion of `FinGridTiling.flip`. -/
lemma flip_def (sys : FinGridTiling) :
    sys.flip = {
      numTiles := sys.numTiles, pos := sys.pos, origin := sys.origin,
      topEdge := sys.rightEdge, rightEdge := sys.topEdge,
      horizDec := sys.vertDec, vertDec := sys.horizDec } := by rfl

/-- Transposing commutes with `toTiling`. -/
@[simp] theorem toTiling_flip (sys : FinGridTiling) :
    sys.flip.toTiling = sys.toTiling.flip := by
  ext <;> simp [toTiling, flip, FiniteGridTiling.flip]

/-- Solvability of `sys.flip` is equivalent to solvability of `sys`. -/
theorem HasSolution.flip_iff (sys : FinGridTiling) :
    sys.flip.HasSolution ↔ sys.HasSolution := by
  rw [hasSolution_iff, toTiling_flip]
  exact FiniteGridTiling.HasSolution.flip_iff sys.toTiling

end FinGridTiling

/-- Primitive-recursive coding instance for `FinGridTiling`. -/
instance FinGridTiling.instPrimcodable : Primcodable FinGridTiling :=
  let listOfBoolMat {n : ℕ} (f : Fin n → Fin n → Bool) : List Bool :=
    List.ofFn fun p : Fin (n * n) ↦
      if hn : 0 < n then
        f ⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩ ⟨p.1 % n, Nat.mod_lt _ hn⟩
      else false
  let boolMatOfList (n : ℕ) (l : List Bool) : Fin n → Fin n → Bool :=
    fun i j ↦ l.getD (i.1 * n + j.1) false
  have listOfBoolMat_length {n : ℕ} (f : Fin n → Fin n → Bool) :
      (listOfBoolMat f).length = n * n := by simp [listOfBoolMat]
  have boolMatOfList_listOfBoolMat {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n → Bool) :
      boolMatOfList n (listOfBoolMat f) = f := by
    funext i j
    have hlt : i.1 * n + j.1 < n * n := by
      calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * n := (Nat.succ_mul i.1 n).symm
        _ ≤ n * n := Nat.mul_le_mul_right n i.2
    simp only [boolMatOfList, listOfBoolMat, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hn]
    have hdiv : (i.1 * n + j.1) / n = i.1 := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (i.1 * n + j.1) % n = j.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have hi : (⟨(i.1 * n + j.1) / n, Nat.div_lt_of_lt_mul hlt⟩ : Fin n) = i := Fin.ext hdiv
    have hj : (⟨(i.1 * n + j.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
    rw [hi, hj]
  have listOfBoolMat_boolMatOfList {n : ℕ} (hn : 0 < n) (l : List Bool)
      (hlen : l.length = n * n) :
      listOfBoolMat (boolMatOfList n l) = l := by
    apply List.ext_getElem
    · simp [listOfBoolMat_length, hlen]
    · intro k hk₁ hk₂
      simp only [listOfBoolMat, boolMatOfList, List.getElem_ofFn, hn, ↓reduceDIte]
      have hidx : k / n * n + k % n = k := by
        rw [mul_comm]; exact Nat.div_add_mod k n
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂, Option.getD_some]
  let codePred (c : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool) : Prop :=
    0 < c.1 ∧ c.2.1 < c.1 ∧ c.2.2.1 < c.1 ∧ c.2.2.2.1 < c.1 ∧
      c.2.2.2.2.1.length = c.1 * c.1 ∧ c.2.2.2.2.2.length = c.1 * c.1
  let _ : DecidablePred codePred :=
    fun c ↦ inferInstanceAs (Decidable (0 < c.1 ∧ c.2.1 < c.1 ∧ c.2.2.1 < c.1 ∧
      c.2.2.2.1 < c.1 ∧ c.2.2.2.2.1.length = c.1 * c.1 ∧ c.2.2.2.2.2.length = c.1 * c.1))
  have hpred : PrimrecPred codePred := by
    have h1 : Primrec (fun c : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool ↦ c.1) := Primrec.fst
    have h2 : Primrec (fun c : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool ↦ c.2.1) :=
      Primrec.fst.comp Primrec.snd
    have h3 : Primrec (fun c : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool ↦ c.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have h4 : Primrec (fun c : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool ↦ c.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have h5 : Primrec (fun c : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool ↦ c.2.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have h6 : Primrec (fun c : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool ↦ c.2.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hsq : Primrec (fun c : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool ↦ c.1 * c.1) :=
      Primrec.nat_mul.comp h1 h1
    refine PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) h1) <|
      PrimrecPred.and (Primrec.nat_lt.comp h2 h1) <|
      PrimrecPred.and (Primrec.nat_lt.comp h3 h1) <|
      PrimrecPred.and (Primrec.nat_lt.comp h4 h1) <|
      PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp h5) hsq)
        (Primrec.eq.comp (Primrec.list_length.comp h6) hsq)
  let equivCode : FinGridTiling ≃ Subtype codePred :=
    { toFun := fun sys ↦
        ⟨(sys.numTiles, sys.origin.1, sys.topEdge.1, sys.rightEdge.1,
            listOfBoolMat sys.horizDec, listOfBoolMat sys.vertDec),
          sys.pos, sys.origin.2, sys.topEdge.2, sys.rightEdge.2,
          listOfBoolMat_length _, listOfBoolMat_length _⟩
      invFun := fun c ↦
        { numTiles := c.1.1
          pos := c.2.1
          origin := ⟨c.1.2.1, c.2.2.1⟩
          topEdge := ⟨c.1.2.2.1, c.2.2.2.1⟩
          rightEdge := ⟨c.1.2.2.2.1, c.2.2.2.2.1⟩
          horizDec := boolMatOfList c.1.1 c.1.2.2.2.2.1
          vertDec := boolMatOfList c.1.1 c.1.2.2.2.2.2 }
      left_inv := fun sys ↦ by
        rcases sys with ⟨n, hn, o, t, r, h, v⟩
        simp [boolMatOfList_listOfBoolMat hn]
      right_inv := fun c ↦ by
        rcases c with ⟨⟨n, o, t, r, lH, lV⟩, hn, ho, ht, hr, hH, hV⟩
        ext <;> simp [listOfBoolMat_boolMatOfList hn _ hH, listOfBoolMat_boolMatOfList hn _ hV] }
  @Primcodable.ofEquiv _ _ (Primcodable.subtype hpred) equivCode

/-- Decidable finite-type concrete set-boundary tiling system over `Fin numTiles`. -/
@[ext]
structure FinBorderedGridTiling : Type where
  /-- Number of distinct tiles (must be positive). -/
  numTiles : ℕ
  /-- Positivity witness `0 < numTiles`. -/
  pos : 0 < numTiles
  /-- Designated origin tile. -/
  origin : Fin numTiles
  /-- Decidable top-edge membership predicate. -/
  topEdgeDec : Fin numTiles → Bool
  /-- Decidable right-edge membership predicate. -/
  rightEdgeDec : Fin numTiles → Bool
  /-- Decidable horizontal matching matrix. -/
  horizDec : Fin numTiles → Fin numTiles → Bool
  /-- Decidable vertical matching matrix. -/
  vertDec : Fin numTiles → Fin numTiles → Bool

namespace FinBorderedGridTiling

/-- Underlying `BorderedGridTiling (Fin sys.numTiles)` of a concrete finite bordered system. -/
def toTiling (sys : FinBorderedGridTiling) : BorderedGridTiling (Fin sys.numTiles) where
  origin := sys.origin
  topEdge := {t | sys.topEdgeDec t = true}
  rightEdge := {t | sys.rightEdgeDec t = true}
  horiz := {p | sys.horizDec p.1 p.2 = true}
  vert := {p | sys.vertDec p.1 p.2 = true}

/-- Definitional expansion of `FinBorderedGridTiling.toTiling`. -/
lemma toTiling_def (sys : FinBorderedGridTiling) :
    sys.toTiling = {
      origin := sys.origin,
      topEdge := {t | sys.topEdgeDec t = true},
      rightEdge := {t | sys.rightEdgeDec t = true},
      horiz := {p | sys.horizDec p.1 p.2 = true},
      vert := {p | sys.vertDec p.1 p.2 = true} } := by rfl

/-- Solvability of a concrete `FinBorderedGridTiling`. -/
def HasSolution (sys : FinBorderedGridTiling) : Prop := sys.toTiling.HasSolution

/-- Definitional expansion of `FinBorderedGridTiling.HasSolution`. -/
lemma hasSolution_def (sys : FinBorderedGridTiling) :
    sys.HasSolution = sys.toTiling.HasSolution := by rfl

/-- Unfolding characterization of `FinBorderedGridTiling.HasSolution`. -/
@[simp] theorem hasSolution_iff (sys : FinBorderedGridTiling) :
    sys.HasSolution ↔ sys.toTiling.HasSolution := Iff.rfl

/-- Boolean verification of whether `τ : Fin n → Fin m → Fin sys.numTiles` solves `sys`. -/
def IsSolutionBool (sys : FinBorderedGridTiling) {n m : ℕ} (_hn : 0 < n) (_hm : 0 < m)
    (τ : Fin n → Fin m → Fin sys.numTiles) : Bool :=
  (List.finRange n).all (fun i ↦ (List.finRange m).all fun j ↦
    (if hi : i.1 + 1 < n then sys.horizDec (τ i j) (τ ⟨i.1 + 1, hi⟩ j) else true) &&
    (if hj : j.1 + 1 < m then sys.vertDec (τ i j) (τ i ⟨j.1 + 1, hj⟩) else true) &&
    (decide (τ i j = sys.origin) == (decide (i.1 = 0) && decide (j.1 = 0))) &&
    (sys.rightEdgeDec (τ i j) == decide (i.1 + 1 = n)) &&
    (sys.topEdgeDec (τ i j) == decide (j.1 + 1 = m)))

/-- Definitional expansion of `FinBorderedGridTiling.IsSolutionBool`. -/
lemma isSolutionBool_def (sys : FinBorderedGridTiling) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (τ : Fin n → Fin m → Fin sys.numTiles) :
    sys.IsSolutionBool hn hm τ =
      ((List.finRange n).all fun i ↦ (List.finRange m).all fun j ↦
        (if hi : i.1 + 1 < n then sys.horizDec (τ i j) (τ ⟨i.1 + 1, hi⟩ j) else true) &&
        (if hj : j.1 + 1 < m then sys.vertDec (τ i j) (τ i ⟨j.1 + 1, hj⟩) else true) &&
        (decide (τ i j = sys.origin) == (decide (i.1 = 0) && decide (j.1 = 0))) &&
        (sys.rightEdgeDec (τ i j) == decide (i.1 + 1 = n)) &&
        (sys.topEdgeDec (τ i j) == decide (j.1 + 1 = m))) := by rfl

/-- `IsSolutionBool` evaluates to `true` iff `τ` satisfies `sys.toTiling.IsSolution`. -/
@[simp] theorem isSolutionBool_eq_true_iff (sys : FinBorderedGridTiling) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (τ : Fin n → Fin m → Fin sys.numTiles) :
    sys.IsSolutionBool hn hm τ = true ↔ sys.toTiling.IsSolution hn hm τ := by
  simp only [IsSolutionBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, beq_iff_eq, BorderedGridTiling.isSolution_iff, toTiling]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi; have h1 := (h i j).1.1.1.1; simpa [hi] using h1
    · intro i j hj; have h1 := (h i j).1.1.1.2; simpa [hj] using h1
    · intro i j
      have h1 := (h i j).1.1.2
      rwa [← Bool.decide_and, decide_eq_decide] at h1
    · intro i j
      have h1 := (h i j).1.2
      simp [h1]
    · intro i j
      have h1 := (h i j).2
      simp [h1]
  · rintro ⟨hH, hV, hO, hR, hT⟩ i j
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hi : i.1 + 1 < n
      · simp only [hi, ↓reduceDIte]; exact hH i j hi
      · simp [hi]
    · by_cases hj : j.1 + 1 < m
      · simp only [hj, ↓reduceDIte]; exact hV i j hj
      · simp [hj]
    · rw [← Bool.decide_and, decide_eq_decide]; exact hO i j
    · exact Bool.eq_iff_iff.mpr (by simpa using hR i j)
    · exact Bool.eq_iff_iff.mpr (by simpa using hT i j)

/-- Transpose of a concrete `FinBorderedGridTiling`. -/
@[expose] def flip (sys : FinBorderedGridTiling) : FinBorderedGridTiling where
  numTiles := sys.numTiles
  pos := sys.pos
  origin := sys.origin
  topEdgeDec := sys.rightEdgeDec
  rightEdgeDec := sys.topEdgeDec
  horizDec := sys.vertDec
  vertDec := sys.horizDec

/-- Definitional expansion of `FinBorderedGridTiling.flip`. -/
lemma flip_def (sys : FinBorderedGridTiling) :
    sys.flip = {
      numTiles := sys.numTiles, pos := sys.pos, origin := sys.origin,
      topEdgeDec := sys.rightEdgeDec, rightEdgeDec := sys.topEdgeDec,
      horizDec := sys.vertDec, vertDec := sys.horizDec } := by rfl

/-- Transposing commutes with `toTiling`. -/
@[simp] theorem toTiling_flip (sys : FinBorderedGridTiling) :
    sys.flip.toTiling = sys.toTiling.flip := by
  ext <;> simp [toTiling, flip, BorderedGridTiling.flip]

/-- Solvability of `sys.flip` is equivalent to solvability of `sys`. -/
theorem HasSolution.flip_iff (sys : FinBorderedGridTiling) :
    sys.flip.HasSolution ↔ sys.HasSolution := by
  rw [hasSolution_iff, toTiling_flip]
  exact BorderedGridTiling.HasSolution.flip_iff sys.toTiling

end FinBorderedGridTiling

/-- Primitive-recursive coding instance for `FinBorderedGridTiling`. -/
instance FinBorderedGridTiling.instPrimcodable : Primcodable FinBorderedGridTiling :=
  let listOfBoolVec {n : ℕ} (f : Fin n → Bool) : List Bool := List.ofFn f
  let boolVecOfList (n : ℕ) (l : List Bool) : Fin n → Bool := fun i ↦ l.getD i.1 false
  have boolVecOfList_listOfBoolVec {n : ℕ} (f : Fin n → Bool) :
      boolVecOfList n (listOfBoolVec f) = f := by
    funext i
    simp [boolVecOfList, listOfBoolVec, List.getD_eq_getElem?_getD]
  have listOfBoolVec_boolVecOfList {n : ℕ} (l : List Bool) (hlen : l.length = n) :
      listOfBoolVec (boolVecOfList n l) = l := by
    apply List.ext_getElem
    · simp [listOfBoolVec, hlen]
    · intro k hk₁ hk₂
      simp [listOfBoolVec, boolVecOfList, List.getD_eq_getElem?_getD, hk₂]
  let listOfBoolMat {n : ℕ} (f : Fin n → Fin n → Bool) : List Bool :=
    List.ofFn fun p : Fin (n * n) ↦
      if hn : 0 < n then
        f ⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩ ⟨p.1 % n, Nat.mod_lt _ hn⟩
      else false
  let boolMatOfList (n : ℕ) (l : List Bool) : Fin n → Fin n → Bool :=
    fun i j ↦ l.getD (i.1 * n + j.1) false
  have listOfBoolMat_length {n : ℕ} (f : Fin n → Fin n → Bool) :
      (listOfBoolMat f).length = n * n := by simp [listOfBoolMat]
  have boolMatOfList_listOfBoolMat {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n → Bool) :
      boolMatOfList n (listOfBoolMat f) = f := by
    funext i j
    have hlt : i.1 * n + j.1 < n * n := by
      calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * n := (Nat.succ_mul i.1 n).symm
        _ ≤ n * n := Nat.mul_le_mul_right n i.2
    simp only [boolMatOfList, listOfBoolMat, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hn]
    have hdiv : (i.1 * n + j.1) / n = i.1 := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (i.1 * n + j.1) % n = j.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have hi : (⟨(i.1 * n + j.1) / n, Nat.div_lt_of_lt_mul hlt⟩ : Fin n) = i := Fin.ext hdiv
    have hj : (⟨(i.1 * n + j.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
    rw [hi, hj]
  have listOfBoolMat_boolMatOfList {n : ℕ} (hn : 0 < n) (l : List Bool)
      (hlen : l.length = n * n) :
      listOfBoolMat (boolMatOfList n l) = l := by
    apply List.ext_getElem
    · simp [listOfBoolMat_length, hlen]
    · intro k hk₁ hk₂
      simp only [listOfBoolMat, boolMatOfList, List.getElem_ofFn, hn, ↓reduceDIte]
      have hidx : k / n * n + k % n = k := by
        rw [mul_comm]; exact Nat.div_add_mod k n
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂, Option.getD_some]
  let codePred (c : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool) : Prop :=
    0 < c.1 ∧ c.2.1 < c.1 ∧ c.2.2.1.length = c.1 ∧ c.2.2.2.1.length = c.1 ∧
      c.2.2.2.2.1.length = c.1 * c.1 ∧ c.2.2.2.2.2.length = c.1 * c.1
  let _ : DecidablePred codePred :=
    fun c ↦ inferInstanceAs (Decidable (0 < c.1 ∧ c.2.1 < c.1 ∧ c.2.2.1.length = c.1 ∧
      c.2.2.2.1.length = c.1 ∧ c.2.2.2.2.1.length = c.1 * c.1 ∧ c.2.2.2.2.2.length = c.1 * c.1))
  have hpred : PrimrecPred codePred := by
    have h1 : Primrec (fun c : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ↦ c.1) :=
      Primrec.fst
    have h2 : Primrec (fun c : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ↦ c.2.1) :=
      Primrec.fst.comp Primrec.snd
    have h3 :
        Primrec (fun c : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ↦ c.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have h4 :
        Primrec (fun c : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ↦ c.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have h5 : Primrec (fun c : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ↦
        c.2.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have h6 : Primrec (fun c : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ↦
        c.2.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hsq : Primrec (fun c : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool ↦
        c.1 * c.1) := Primrec.nat_mul.comp h1 h1
    refine PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) h1) <|
      PrimrecPred.and (Primrec.nat_lt.comp h2 h1) <|
      PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp h3) h1) <|
      PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp h4) h1) <|
      PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp h5) hsq)
        (Primrec.eq.comp (Primrec.list_length.comp h6) hsq)
  let equivCode : FinBorderedGridTiling ≃ Subtype codePred :=
    { toFun := fun sys ↦
        ⟨(sys.numTiles, sys.origin.1, listOfBoolVec sys.topEdgeDec, listOfBoolVec sys.rightEdgeDec,
            listOfBoolMat sys.horizDec, listOfBoolMat sys.vertDec),
          sys.pos, sys.origin.2, by simp [listOfBoolVec], by simp [listOfBoolVec],
          listOfBoolMat_length _, listOfBoolMat_length _⟩
      invFun := fun c ↦
        { numTiles := c.1.1
          pos := c.2.1
          origin := ⟨c.1.2.1, c.2.2.1⟩
          topEdgeDec := boolVecOfList c.1.1 c.1.2.2.1
          rightEdgeDec := boolVecOfList c.1.1 c.1.2.2.2.1
          horizDec := boolMatOfList c.1.1 c.1.2.2.2.2.1
          vertDec := boolMatOfList c.1.1 c.1.2.2.2.2.2 }
      left_inv := fun sys ↦ by
        rcases sys with ⟨n, hn, o, t, r, h, v⟩
        simp [boolVecOfList_listOfBoolVec, boolMatOfList_listOfBoolMat hn]
      right_inv := fun c ↦ by
        rcases c with ⟨⟨n, o, t, r, lH, lV⟩, hn, ho, ht, hr, hH, hV⟩
        ext <;> simp [listOfBoolVec_boolVecOfList _ ht, listOfBoolVec_boolVecOfList _ hr,
          listOfBoolMat_boolMatOfList hn _ hH, listOfBoolMat_boolMatOfList hn _ hV] }
  @Primcodable.ofEquiv _ _ (Primcodable.subtype hpred) equivCode

/-! ### 4. Positive and Negative Witnesses -/

/-- Positive `1 × 1` witness for `FinGridTiling.HasSolution`. -/
theorem exists_finGrid_hasSolution_one_by_one :
    ∃ sys : FinGridTiling, sys.numTiles = 2 ∧ sys.HasSolution := by
  let sys : FinGridTiling :=
    { numTiles := 2, pos := by decide, origin := 0, topEdge := 0, rightEdge := 0,
      horizDec := fun _ _ ↦ false, vertDec := fun _ _ ↦ false }
  refine ⟨sys, rfl, ?_⟩
  rw [FinGridTiling.hasSolution_iff, FinGridTiling.toTiling]
  rw [FiniteGridTiling.hasSolution_iff_origin_eq]
  exact ⟨rfl, rfl⟩

/-- Negative witness: a `FinGridTiling` with `origin ≠ topEdge` and empty `vert` has no
solution. -/
theorem exists_finGrid_not_hasSolution_origin_ne_topEdge :
    ∃ sys : FinGridTiling,
      sys.origin ≠ sys.topEdge ∧ sys.toTiling.vert = ∅ ∧ ¬ sys.HasSolution := by
  let sys : FinGridTiling :=
    { numTiles := 2, pos := by decide, origin := 0, topEdge := 1, rightEdge := 1,
      horizDec := fun _ _ ↦ true, vertDec := fun _ _ ↦ false }
  refine ⟨sys, by decide, ?_, ?_⟩
  · ext ⟨a, b⟩; simp [sys, FinGridTiling.toTiling]
  · intro h
    have heq := (FiniteGridTiling.hasSolution_iff_origin_eq sys.toTiling).mp h
    exact absurd heq.2 (by decide)

/-- Negative witness: a `FiniteGridTiling` with `origin ≠ rightEdge` and no outgoing horizontal
edges from `origin` has no solution. -/
theorem exists_finiteGridTiling_not_hasSolution_forbidden_origin :
    ∃ sys : FiniteGridTiling (Fin 2),
      sys.origin ≠ sys.rightEdge ∧ (∀ t, (sys.origin, t) ∉ sys.horiz) ∧ ¬ sys.HasSolution := by
  let sys : FiniteGridTiling (Fin 2) :=
    { origin := 0, topEdge := 0, rightEdge := 1, horiz := ∅, vert := Set.univ }
  refine ⟨sys, by decide, by simp [sys], ?_⟩
  intro h
  have heq := (FiniteGridTiling.hasSolution_iff_origin_eq sys).mp h
  exact absurd heq.1 (by decide)

/-- Positive `1 × 1` witness for `FinBorderedGridTiling.HasSolution`. -/
theorem exists_finBorderedGrid_hasSolution_one_by_one :
    ∃ sys : FinBorderedGridTiling, sys.numTiles = 2 ∧ sys.HasSolution := by
  let sys : FinBorderedGridTiling :=
    { numTiles := 2, pos := by decide, origin := 0,
      topEdgeDec := fun t ↦ decide (t = 0), rightEdgeDec := fun t ↦ decide (t = 0),
      horizDec := fun _ _ ↦ false, vertDec := fun _ _ ↦ false }
  refine ⟨sys, rfl, 1, 1, Nat.one_pos, Nat.one_pos, fun _ _ ↦ 0, ?_⟩
  exact (sys.isSolutionBool_eq_true_iff Nat.one_pos Nat.one_pos _).mp (by decide)

/-- Positive `2 × 2` witness for `FinBorderedGridTiling.HasSolution` with four distinct tiles. -/
theorem exists_finBorderedGrid_hasSolution_two_by_two :
    ∃ (sys : FinBorderedGridTiling) (τ : Fin 2 → Fin 2 → Fin sys.numTiles),
      sys.numTiles = 4 ∧ sys.toTiling.IsSolution (by decide) (by decide) τ := by
  let sys : FinBorderedGridTiling :=
    { numTiles := 4, pos := by decide, origin := 0,
      topEdgeDec := fun t ↦ decide (t = 2 ∨ t = 3),
      rightEdgeDec := fun t ↦ decide (t = 1 ∨ t = 3),
      horizDec := fun a b ↦ decide ((a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)),
      vertDec := fun a b ↦ decide ((a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3)) }
  let τ : Fin 2 → Fin 2 → Fin sys.numTiles :=
    fun i j ↦ match i.1, j.1 with
      | 0, 0 => 0
      | 1, 0 => 1
      | 0, 1 => 2
      | _, _ => 3
  refine ⟨sys, τ, rfl, ?_⟩
  exact (sys.isSolutionBool_eq_true_iff (by decide) (by decide) τ).mp (by decide)

/-- Negative witness: a `FinBorderedGridTiling` with `origin ∉ topEdge` and empty `vert` has no
solution. -/
theorem exists_finBorderedGrid_not_hasSolution_empty_vert :
    ∃ sys : FinBorderedGridTiling,
      sys.origin ∉ sys.toTiling.topEdge ∧ sys.toTiling.vert = ∅ ∧ ¬ sys.HasSolution := by
  let sys : FinBorderedGridTiling :=
    { numTiles := 2, pos := by decide, origin := 0,
      topEdgeDec := fun t ↦ decide (t = 1), rightEdgeDec := fun _ ↦ true,
      horizDec := fun _ _ ↦ true, vertDec := fun _ _ ↦ false }
  refine ⟨sys, by simp [sys, FinBorderedGridTiling.toTiling], ?_, ?_⟩
  · ext ⟨a, b⟩; simp [sys, FinBorderedGridTiling.toTiling]
  · rintro ⟨n, m, hn, hm, τ, _, hV, hO, _, hT⟩
    have h00 : τ ⟨0, hn⟩ ⟨0, hm⟩ = 0 := (hO ⟨0, hn⟩ ⟨0, hm⟩).mpr ⟨rfl, rfl⟩
    by_cases hm1 : m = 1
    · have ht := (hT ⟨0, hn⟩ ⟨0, hm⟩).mpr (by simp; omega)
      rw [h00] at ht
      simp [sys, FinBorderedGridTiling.toTiling] at ht
    · have hvert := hV ⟨0, hn⟩ ⟨0, hm⟩ (by simp; omega)
      simp [sys, FinBorderedGridTiling.toTiling] at hvert

/-- Negative witness: a `FinBorderedGridTiling` with `origin ∉ rightEdge` and no outgoing
horizontal transitions from `origin` has no solution even when vertical edges are nonempty. -/
theorem exists_finBorderedGrid_not_hasSolution_forbidden_origin :
    ∃ sys : FinBorderedGridTiling,
      sys.origin ∉ sys.toTiling.rightEdge ∧
      (∀ t, (sys.origin, t) ∉ sys.toTiling.horiz) ∧ ¬ sys.HasSolution := by
  let sys : FinBorderedGridTiling :=
    { numTiles := 2, pos := by decide, origin := 0,
      topEdgeDec := fun _ ↦ true, rightEdgeDec := fun t ↦ decide (t = 1),
      horizDec := fun _ _ ↦ false, vertDec := fun _ _ ↦ true }
  refine ⟨sys, by simp [sys, FinBorderedGridTiling.toTiling], ?_, ?_⟩
  · intro t; simp [sys, FinBorderedGridTiling.toTiling]
  · rintro ⟨n, m, hn, hm, τ, hH, _, hO, hR, _⟩
    have h00 : τ ⟨0, hn⟩ ⟨0, hm⟩ = 0 := (hO ⟨0, hn⟩ ⟨0, hm⟩).mpr ⟨rfl, rfl⟩
    by_cases hn1 : n = 1
    · have hr := (hR ⟨0, hn⟩ ⟨0, hm⟩).mpr (by simp; omega)
      rw [h00] at hr
      simp [sys, FinBorderedGridTiling.toTiling] at hr
    · have hhor := hH ⟨0, hn⟩ ⟨0, hm⟩ (by simp; omega)
      simp [sys, FinBorderedGridTiling.toTiling] at hhor

end Tiling
