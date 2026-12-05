module

public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Infinite Directed Geodesics and Directed Busemann Functions

Infinite and bi-infinite directed geodesics (including strict geodesics) and directed Busemann
functions on directed graphs (`Digraph V`, permitting self-loops unless excluded explicitly),
built on `TauCeti.ArrowWalk D.AdjHom`, `Digraph.edist`, and `WithTop (WithBot ℤ)`.

### Boundary regimes (`\label{rem:digraph_busemann_boundary}`)
Taking values in `WithTop (WithBot ℤ)` (`⊥` for $-\infty$, `⊤` for $+\infty$) avoids artificial
defaults for unreachable vertices (`⊤`) and arbitrarily fast shortcuts (`⊥`). The finite
projections `busemannToInt`, `busemannVal`, and `busemannIntVal` map `⊥` and `⊤` to `0` and agree
with the extended values whenever `≠ ⊤` and `≠ ⊥` (in particular, on strongly connected digraphs).

## Main declarations

- `Digraph.IsInfiniteGeodesic`, `Digraph.IsStrictInfiniteGeodesic`,
  `Digraph.IsBiInfiniteGeodesic`, `Digraph.IsStrictBiInfiniteGeodesic`,
  `Digraph.IsBiInfiniteGeodesic.toInfiniteGeodesic`, `Digraph.IsBiInfiniteGeodesic.shift`
- `Digraph.enatToBusemann`, `Digraph.busemannSubInt`, `Digraph.busemannSubIntOrderIso`,
  `Digraph.busemannAddOne`, `Digraph.busemannToInt`
- `Digraph.busemannTerm`, `Digraph.busemann`, `Digraph.busemannTermInt`, `Digraph.busemannInt`,
  `Digraph.IsInfiniteGeodesic.antitone_busemannTerm`,
  `Digraph.IsBiInfiniteGeodesic.busemannInt_eq_busemann`,
  `Digraph.busemannVal`, `Digraph.busemannIntVal`
- `Digraph.busemann_eq_top_iff`, `Digraph.busemann_lt_top_of_edist_ne_top`,
  `Digraph.IsInfiniteGeodesic.bot_lt_busemann_of_edist_ne_top`,
  `Digraph.IsStronglyConnected.busemann_ne_top_and_ne_bot`,
  `Digraph.busemann_le_busemann_add_one_of_adj`,
  `Digraph.IsInfiniteGeodesic.exists_adj_busemann_eq_add_one`,
  `Digraph.IsInfiniteGeodesic.isInfiniteGeodesic_of_busemann_step`
- `Digraph.Iso.busemann_eq`, `Digraph.Iso.busemannInt_eq`, `Digraph.busemannInt_shift`,
  `Digraph.Iso.busemannInt_apply_of_shift`
- `Digraph.directedLineInt`, `Digraph.directedRayWithIsolated`, `Digraph.shortcutRayDigraph`,
  `Digraph.detourRayDigraph`
-/

@[expose] public section

open Function TauCeti

namespace Digraph

/-! ### Section 1: Infinite and Bi-Infinite Directed Geodesics -/

section InfiniteGeodesics
variable {V W : Type*}

private def chainWalkNat {D : Digraph V} {γ : ℕ → V} (hadj : ∀ n, D.Adj (γ n) (γ (n + 1)))
    (m : ℕ) : ∀ k : ℕ, ArrowWalk D.AdjHom (γ m) (γ (m + k))
  | 0 => ArrowWalk.nil (γ m)
  | k + 1 => (chainWalkNat hadj m k).cons ⟨hadj (m + k)⟩

private lemma length_chainWalkNat {D : Digraph V} {γ : ℕ → V}
    (hadj : ∀ n, D.Adj (γ n) (γ (n + 1))) (m k : ℕ) : (chainWalkNat hadj m k).length = k := by
  induction k with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private lemma exists_adj_arrowWalk_length_eq_of_length_succ {D : Digraph V} {u w : V} {m : ℕ}
    (p : ArrowWalk D.AdjHom u w) (hp : p.length = m + 1) :
    ∃ v : V, D.Adj u v ∧ ∃ q : ArrowWalk D.AdjHom v w, q.length = m := by
  induction p generalizing m with
  | nil => simp at hp
  | @cons x y p' e ih =>
    have hp' : ArrowWalk.length p' = m := Nat.succ.inj hp
    cases m with
    | zero =>
      exact ⟨y, (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u x p' hp') ▸ e.down,
        ArrowWalk.nil y, rfl⟩
    | succ _ =>
      obtain ⟨v, huv, q', hq'⟩ := ih hp'
      exact ⟨v, huv, q'.cons e, congrArg Nat.succ hq'⟩

/-- Along any infinite directed walk `γ : ℕ → V`, `D.edist (γ m) (γ n) ≤ (n - m : ℕ)` for `m ≤ n`.
-/
theorem edist_le_sub_of_forall_adj {D : Digraph V} {γ : ℕ → V}
    (hadj : ∀ n, D.Adj (γ n) (γ (n + 1))) {m n : ℕ} (hmn : m ≤ n) :
    D.edist (γ m) (γ n) ≤ ((n - m : ℕ) : ℕ∞) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simpa [length_chainWalkNat hadj m k] using edist_le_length (chainWalkNat hadj m k)

/-- An infinite directed walk `γ : ℕ → V` in `D` is an *infinite directed geodesic* if consecutive
vertices are joined by an arc and `D.edist (γ m) (γ n) = (n - m : ℕ)` for all `m ≤ n`. -/
def IsInfiniteGeodesic (D : Digraph V) (γ : ℕ → V) : Prop :=
  (∀ n : ℕ, D.Adj (γ n) (γ (n + 1))) ∧
    ∀ m n : ℕ, m ≤ n → D.edist (γ m) (γ n) = ((n - m : ℕ) : ℕ∞)

/-- Definitional unfolding of `Digraph.IsInfiniteGeodesic`. -/
lemma isInfiniteGeodesic_def (D : Digraph V) (γ : ℕ → V) :
    D.IsInfiniteGeodesic γ = ((∀ n : ℕ, D.Adj (γ n) (γ (n + 1))) ∧
      ∀ m n : ℕ, m ≤ n → D.edist (γ m) (γ n) = ((n - m : ℕ) : ℕ∞)) := rfl

@[simp, grind =] theorem isInfiniteGeodesic_iff {D : Digraph V} {γ : ℕ → V} :
    D.IsInfiniteGeodesic γ ↔ (∀ n : ℕ, D.Adj (γ n) (γ (n + 1))) ∧
      ∀ m n : ℕ, m ≤ n → D.edist (γ m) (γ n) = ((n - m : ℕ) : ℕ∞) := .rfl

theorem IsInfiniteGeodesic.adj {D : Digraph V} {γ : ℕ → V} (hγ : D.IsInfiniteGeodesic γ) (n : ℕ) :
    D.Adj (γ n) (γ (n + 1)) := hγ.1 n

theorem IsInfiniteGeodesic.edist_eq {D : Digraph V} {γ : ℕ → V} (hγ : D.IsInfiniteGeodesic γ)
    {m n : ℕ} (hmn : m ≤ n) : D.edist (γ m) (γ n) = ((n - m : ℕ) : ℕ∞) := hγ.2 m n hmn

/-- To verify `D.IsInfiniteGeodesic γ`, it suffices to prove `(n - m : ℕ) ≤ D.edist (γ m) (γ n)`. -/
theorem isInfiniteGeodesic_of_le_edist {D : Digraph V} {γ : ℕ → V}
    (hadj : ∀ n : ℕ, D.Adj (γ n) (γ (n + 1)))
    (hle : ∀ m n : ℕ, m ≤ n → ((n - m : ℕ) : ℕ∞) ≤ D.edist (γ m) (γ n)) :
    D.IsInfiniteGeodesic γ :=
  ⟨hadj, fun m n hmn ↦ le_antisymm (edist_le_sub_of_forall_adj hadj hmn) (hle m n hmn)⟩

/-- Every infinite directed geodesic is injective. -/
theorem IsInfiniteGeodesic.injective {D : Digraph V} {γ : ℕ → V} (hγ : D.IsInfiniteGeodesic γ) :
    Injective γ := fun m n hmn ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h0 := hγ.edist_eq h.le; rw [hmn, edist_self] at h0
    exact absurd h0.symm (by norm_cast; omega)
  · have h0 := hγ.edist_eq h.le; rw [hmn, edist_self] at h0
    exact absurd h0.symm (by norm_cast; omega)

/-- Digraph isomorphisms preserve and reflect infinite directed geodesics. -/
theorem Iso.isInfiniteGeodesic_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {γ : ℕ → V} :
    E.IsInfiniteGeodesic (φ ∘ γ) ↔ D.IsInfiniteGeodesic γ := by
  simp only [Digraph.isInfiniteGeodesic_iff, Function.comp_apply, φ.map_rel_iff, φ.edist_eq]

/-- An infinite directed geodesic `γ : ℕ → V` is *strict* if for all `m ≤ n`, every directed walk
from `γ m` to `γ n` of length `n - m` has vertex sequence `(γ m, γ (m + 1), …, γ n)`. -/
def IsStrictInfiniteGeodesic (D : Digraph V) (γ : ℕ → V) : Prop :=
  D.IsInfiniteGeodesic γ ∧
    ∀ m n : ℕ, m ≤ n → ∀ p : ArrowWalk D.AdjHom (γ m) (γ n),
      p.length = n - m → p.vertices = (List.range (n - m + 1)).map fun i ↦ γ (m + i)

/-- Definitional unfolding of `Digraph.IsStrictInfiniteGeodesic`. -/
lemma isStrictInfiniteGeodesic_def (D : Digraph V) (γ : ℕ → V) :
    D.IsStrictInfiniteGeodesic γ = (D.IsInfiniteGeodesic γ ∧
      ∀ m n : ℕ, m ≤ n → ∀ p : ArrowWalk D.AdjHom (γ m) (γ n),
        p.length = n - m → p.vertices = (List.range (n - m + 1)).map fun i ↦ γ (m + i)) := rfl

@[simp, grind =] theorem isStrictInfiniteGeodesic_iff {D : Digraph V} {γ : ℕ → V} :
    D.IsStrictInfiniteGeodesic γ ↔ D.IsInfiniteGeodesic γ ∧
      ∀ m n : ℕ, m ≤ n → ∀ p : ArrowWalk D.AdjHom (γ m) (γ n),
        p.length = n - m → p.vertices = (List.range (n - m + 1)).map fun i ↦ γ (m + i) := .rfl

/-- A bi-infinite directed walk `γ : ℤ → V` in `D` is a *bi-infinite directed geodesic* if
consecutive vertices are joined by an arc and `D.edist (γ m) (γ n) = (n - m).toNat` for `m ≤ n`. -/
def IsBiInfiniteGeodesic (D : Digraph V) (γ : ℤ → V) : Prop :=
  (∀ n : ℤ, D.Adj (γ n) (γ (n + 1))) ∧
    ∀ m n : ℤ, m ≤ n → D.edist (γ m) (γ n) = ((n - m).toNat : ℕ∞)

/-- Definitional unfolding of `Digraph.IsBiInfiniteGeodesic`. -/
lemma isBiInfiniteGeodesic_def (D : Digraph V) (γ : ℤ → V) :
    D.IsBiInfiniteGeodesic γ = ((∀ n : ℤ, D.Adj (γ n) (γ (n + 1))) ∧
      ∀ m n : ℤ, m ≤ n → D.edist (γ m) (γ n) = ((n - m).toNat : ℕ∞)) := rfl

@[simp, grind =] theorem isBiInfiniteGeodesic_iff {D : Digraph V} {γ : ℤ → V} :
    D.IsBiInfiniteGeodesic γ ↔ (∀ n : ℤ, D.Adj (γ n) (γ (n + 1))) ∧
      ∀ m n : ℤ, m ≤ n → D.edist (γ m) (γ n) = ((n - m).toNat : ℕ∞) := .rfl

theorem IsBiInfiniteGeodesic.adj {D : Digraph V} {γ : ℤ → V} (hγ : D.IsBiInfiniteGeodesic γ)
    (n : ℤ) : D.Adj (γ n) (γ (n + 1)) := hγ.1 n

theorem IsBiInfiniteGeodesic.edist_eq {D : Digraph V} {γ : ℤ → V} (hγ : D.IsBiInfiniteGeodesic γ)
    {m n : ℤ} (hmn : m ≤ n) : D.edist (γ m) (γ n) = ((n - m).toNat : ℕ∞) := hγ.2 m n hmn

/-- To verify `D.IsBiInfiniteGeodesic γ`, it suffices to prove
`(n - m).toNat ≤ D.edist (γ m) (γ n)`. -/
theorem isBiInfiniteGeodesic_of_le_edist {D : Digraph V} {γ : ℤ → V}
    (hadj : ∀ n : ℤ, D.Adj (γ n) (γ (n + 1)))
    (hle : ∀ m n : ℤ, m ≤ n → ((n - m).toNat : ℕ∞) ≤ D.edist (γ m) (γ n)) :
    D.IsBiInfiniteGeodesic γ := by
  refine ⟨hadj, fun m n hmn ↦ le_antisymm ?_ (hle m n hmn)⟩
  let γ' : ℕ → V := fun k ↦ γ (m + k)
  have hlen := edist_le_sub_of_forall_adj (D := D) (γ := γ')
    (fun k ↦ by simpa [γ', Nat.cast_add, Nat.cast_one, add_assoc] using hadj (m + k))
    (Nat.zero_le (n - m).toNat)
  have hmn' : γ' (n - m).toNat = γ n := by
    simp only [γ', Int.toNat_of_nonneg (sub_nonneg.mpr hmn), add_sub_cancel]
  simpa [γ', hmn'] using hlen

/-- Every bi-infinite directed geodesic is injective. -/
theorem IsBiInfiniteGeodesic.injective {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) : Injective γ := fun m n hmn ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h0 := hγ.edist_eq h.le; rw [hmn, edist_self] at h0
    exact absurd h0.symm (by norm_cast; omega)
  · have h0 := hγ.edist_eq h.le; rw [hmn, edist_self] at h0
    exact absurd h0.symm (by norm_cast; omega)

/-- Restricting a bi-infinite directed geodesic `γ : ℤ → V` to `ℕ` yields an infinite geodesic. -/
theorem IsBiInfiniteGeodesic.toInfiniteGeodesic {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) : D.IsInfiniteGeodesic (fun n : ℕ ↦ γ n) := by
  refine ⟨fun n ↦ by simpa [Nat.cast_add, Nat.cast_one] using hγ.adj n, fun m n hmn ↦ ?_⟩
  have h := hγ.edist_eq (Int.ofNat_le.mpr hmn)
  rwa [show ((n : ℤ) - (m : ℤ)).toNat = n - m by omega] at h

/-- Shifting a bi-infinite directed geodesic by `k : ℤ` yields a bi-infinite directed geodesic. -/
theorem IsBiInfiniteGeodesic.shift {D : Digraph V} {γ : ℤ → V} (hγ : D.IsBiInfiniteGeodesic γ)
    (k : ℤ) : D.IsBiInfiniteGeodesic (fun n : ℤ ↦ γ (n + k)) :=
  ⟨fun n ↦ by simpa [add_right_comm] using hγ.adj (n + k),
    fun m n hmn ↦ by simpa [add_sub_add_right_eq_sub] using hγ.edist_eq (by omega : m + k ≤ n + k)⟩

/-- Digraph isomorphisms preserve and reflect bi-infinite directed geodesics. -/
theorem Iso.isBiInfiniteGeodesic_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {γ : ℤ → V} :
    E.IsBiInfiniteGeodesic (φ ∘ γ) ↔ D.IsBiInfiniteGeodesic γ := by
  simp only [Digraph.isBiInfiniteGeodesic_iff, Function.comp_apply, φ.map_rel_iff, φ.edist_eq]

/-- A bi-infinite directed geodesic `γ : ℤ → V` is *strict* if for all `m ≤ n`, every directed walk
from `γ m` to `γ n` of length `(n - m).toNat` has vertex sequence `(γ m, γ (m + 1), …, γ n)`. -/
def IsStrictBiInfiniteGeodesic (D : Digraph V) (γ : ℤ → V) : Prop :=
  D.IsBiInfiniteGeodesic γ ∧
    ∀ m n : ℤ, m ≤ n → ∀ p : ArrowWalk D.AdjHom (γ m) (γ n),
      p.length = (n - m).toNat →
        p.vertices = (List.range ((n - m).toNat + 1)).map fun i : ℕ ↦ γ (m + (i : ℤ))

/-- Definitional unfolding of `Digraph.IsStrictBiInfiniteGeodesic`. -/
lemma isStrictBiInfiniteGeodesic_def (D : Digraph V) (γ : ℤ → V) :
    D.IsStrictBiInfiniteGeodesic γ = (D.IsBiInfiniteGeodesic γ ∧
      ∀ m n : ℤ, m ≤ n → ∀ p : ArrowWalk D.AdjHom (γ m) (γ n),
        p.length = (n - m).toNat →
          p.vertices = (List.range ((n - m).toNat + 1)).map fun i : ℕ ↦ γ (m + (i : ℤ))) := rfl

@[simp, grind =] theorem isStrictBiInfiniteGeodesic_iff {D : Digraph V} {γ : ℤ → V} :
    D.IsStrictBiInfiniteGeodesic γ ↔ D.IsBiInfiniteGeodesic γ ∧
      ∀ m n : ℤ, m ≤ n → ∀ p : ArrowWalk D.AdjHom (γ m) (γ n),
        p.length = (n - m).toNat →
          p.vertices = (List.range ((n - m).toNat + 1)).map fun i : ℕ ↦ γ (m + (i : ℤ)) := .rfl

/-- Restricting a strict bi-infinite directed geodesic to `ℕ` yields a strict infinite geodesic. -/
theorem IsStrictBiInfiniteGeodesic.toStrictInfiniteGeodesic {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsStrictBiInfiniteGeodesic γ) : D.IsStrictInfiniteGeodesic (fun n : ℕ ↦ γ n) := by
  refine ⟨hγ.1.toInfiniteGeodesic, fun m n hmn p hp ↦ ?_⟩
  have hsub : ((n : ℤ) - (m : ℤ)).toNat = n - m := by omega
  simpa [hsub, Nat.cast_add] using hγ.2 m n (Int.ofNat_le.mpr hmn) p (by rwa [hsub])

/-- Shifting a strict bi-infinite directed geodesic by `k : ℤ` preserves strictness. -/
theorem IsStrictBiInfiniteGeodesic.shift {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsStrictBiInfiniteGeodesic γ) (k : ℤ) :
    D.IsStrictBiInfiniteGeodesic (fun n : ℤ ↦ γ (n + k)) := by
  refine ⟨hγ.1.shift k, fun m n hmn p hp ↦ ?_⟩
  have h := hγ.2 (m + k) (n + k) (by omega : m + k ≤ n + k) p
    (by simpa [add_sub_add_right_eq_sub])
  simpa [add_sub_add_right_eq_sub, add_right_comm] using h

end InfiniteGeodesics

/-! ### Section 2: Extended Codomain `WithTop (WithBot ℤ)` -/

section BusemannCodomain

/-- Canonical order embedding of `ℕ∞` into `WithTop (WithBot ℤ)`, mapping `⊤ ↦ ⊤` and `n ↦ n`. -/
def enatToBusemann (a : ℕ∞) : WithTop (WithBot ℤ) :=
  WithTop.map (fun n : ℕ ↦ ((n : ℤ) : WithBot ℤ)) a

/-- Definitional unfolding of `Digraph.enatToBusemann`. -/
lemma enatToBusemann_def (a : ℕ∞) :
    enatToBusemann a = WithTop.map (fun n : ℕ ↦ ((n : ℤ) : WithBot ℤ)) a := rfl

@[simp, grind =] theorem enatToBusemann_top : enatToBusemann ⊤ = ⊤ := rfl

@[simp, grind =] theorem enatToBusemann_coe (n : ℕ) :
    enatToBusemann (n : ℕ∞) = ((n : ℤ) : WithTop (WithBot ℤ)) := rfl

@[simp, grind =] theorem enatToBusemann_zero : enatToBusemann 0 = 0 := rfl

@[simp, grind =] theorem enatToBusemann_eq_top_iff {a : ℕ∞} : enatToBusemann a = ⊤ ↔ a = ⊤ := by
  cases a <;> simp

@[simp, grind =] theorem enatToBusemann_le_iff {a b : ℕ∞} :
    enatToBusemann a ≤ enatToBusemann b ↔ a ≤ b := by cases a <;> cases b <;> simp

/-- `enatToBusemann` is monotone. -/
theorem enatToBusemann_mono : Monotone enatToBusemann := fun _ _ h ↦ enatToBusemann_le_iff.mpr h

/-- Subtract `s : ℤ` in `WithTop (WithBot ℤ)`, fixing `⊤` and `⊥` and mapping `k ↦ k - s`. -/
def busemannSubInt (x : WithTop (WithBot ℤ)) (s : ℤ) : WithTop (WithBot ℤ) :=
  WithTop.map (WithBot.map fun k : ℤ ↦ k - s) x

/-- Definitional unfolding of `Digraph.busemannSubInt`. -/
lemma busemannSubInt_def (x : WithTop (WithBot ℤ)) (s : ℤ) :
    busemannSubInt x s = WithTop.map (WithBot.map fun k : ℤ ↦ k - s) x := rfl

@[simp, grind =] theorem busemannSubInt_top (s : ℤ) : busemannSubInt ⊤ s = ⊤ := rfl

@[simp, grind =] theorem busemannSubInt_bot (s : ℤ) : busemannSubInt ⊥ s = ⊥ := rfl

@[simp, grind =] theorem busemannSubInt_coe (k s : ℤ) :
    busemannSubInt ((k : ℤ) : WithTop (WithBot ℤ)) s = ((k - s : ℤ) : WithTop (WithBot ℤ)) := rfl

@[simp, grind =] theorem busemannSubInt_zero_left (s : ℤ) :
    busemannSubInt 0 s = ((-s : ℤ) : WithTop (WithBot ℤ)) := by simpa using busemannSubInt_coe 0 s

@[simp, grind =] theorem busemannSubInt_zero (x : WithTop (WithBot ℤ)) :
    busemannSubInt x 0 = x := by cases x with | top => rfl | coe y => cases y <;> simp

@[simp, grind =] theorem busemannSubInt_busemannSubInt (x : WithTop (WithBot ℤ)) (s t : ℤ) :
    busemannSubInt (busemannSubInt x s) t = busemannSubInt x (s + t) := by
  cases x with
  | top => rfl
  | coe y => cases y with | bot => rfl | coe _ => simp only [busemannSubInt_coe]; congr 2; omega

@[simp, grind =] theorem busemannSubInt_eq_top_iff {x : WithTop (WithBot ℤ)} {s : ℤ} :
    busemannSubInt x s = ⊤ ↔ x = ⊤ := by cases x with | top => simp | coe y => cases y <;> simp

@[simp, grind =] theorem busemannSubInt_le_iff {x y : WithTop (WithBot ℤ)} {s : ℤ} :
    busemannSubInt x s ≤ busemannSubInt y s ↔ x ≤ y := by
  cases x with
  | top => cases y with | top => simp | coe b => cases b <;> simp
  | coe a => cases a with
    | bot => cases y with | top => simp | coe b => cases b <;> simp
    | coe _ => cases y with | top => simp | coe b => cases b <;> simp

/-- Subtracting `s : ℤ` as an order automorphism of `WithTop (WithBot ℤ)`. -/
def busemannSubIntOrderIso (s : ℤ) : WithTop (WithBot ℤ) ≃o WithTop (WithBot ℤ) where
  toFun x := busemannSubInt x s
  invFun x := busemannSubInt x (-s)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := busemannSubInt_le_iff

@[simp] theorem busemannSubIntOrderIso_apply (s : ℤ) (x : WithTop (WithBot ℤ)) :
    busemannSubIntOrderIso s x = busemannSubInt x s := rfl

@[simp] theorem busemannSubIntOrderIso_symm_apply (s : ℤ) (x : WithTop (WithBot ℤ)) :
    (busemannSubIntOrderIso s).symm x = busemannSubInt x (-s) := rfl

/-- Integer translation in `WithTop (WithBot ℤ)` distributes over arbitrary infima. -/
theorem busemannSubInt_iInf {ι : Sort*} (f : ι → WithTop (WithBot ℤ)) (s : ℤ) :
    busemannSubInt (⨅ i, f i) s = ⨅ i, busemannSubInt (f i) s :=
  (busemannSubIntOrderIso s).map_iInf f

/-- Add `1` in `WithTop (WithBot ℤ)`, fixing `⊤` and `⊥` and mapping `k ↦ k + 1`. -/
def busemannAddOne (x : WithTop (WithBot ℤ)) : WithTop (WithBot ℤ) := busemannSubInt x (-1)

/-- Definitional unfolding of `Digraph.busemannAddOne`. -/
lemma busemannAddOne_def (x : WithTop (WithBot ℤ)) :
    busemannAddOne x = busemannSubInt x (-1) := rfl

@[simp, grind =] theorem busemannAddOne_top : busemannAddOne ⊤ = ⊤ := rfl

@[simp, grind =] theorem busemannAddOne_bot : busemannAddOne ⊥ = ⊥ := rfl

@[simp, grind =] theorem busemannAddOne_coe (k : ℤ) :
    busemannAddOne ((k : ℤ) : WithTop (WithBot ℤ)) = ((k + 1 : ℤ) : WithTop (WithBot ℤ)) := by
  simp [busemannAddOne_def, sub_neg_eq_add]

@[simp, grind =] theorem busemannAddOne_le_iff {x y : WithTop (WithBot ℤ)} :
    busemannAddOne x ≤ busemannAddOne y ↔ x ≤ y := busemannSubInt_le_iff

/-- `busemannAddOne` is monotone. -/
theorem busemannAddOne_mono : Monotone busemannAddOne := fun _ _ h ↦ busemannAddOne_le_iff.mpr h

/-- `busemannAddOne` distributes over arbitrary infima in `WithTop (WithBot ℤ)`. -/
theorem busemannAddOne_iInf {ι : Sort*} (f : ι → WithTop (WithBot ℤ)) :
    busemannAddOne (⨅ i, f i) = ⨅ i, busemannAddOne (f i) := busemannSubInt_iInf f (-1)

@[simp, grind =] theorem busemannSubInt_busemannAddOne_one (x : WithTop (WithBot ℤ)) :
    busemannSubInt (busemannAddOne x) 1 = x := by simp [busemannAddOne_def]

/-- Finite `ℤ`-valued projection on `WithTop (WithBot ℤ)` (`⊤ ↦ 0`, `⊥ ↦ 0`, `k ↦ k`). -/
def busemannToInt (x : WithTop (WithBot ℤ)) : ℤ := (x.untopD ⊥).unbotD 0

/-- Definitional unfolding of `Digraph.busemannToInt`. -/
lemma busemannToInt_def (x : WithTop (WithBot ℤ)) :
    busemannToInt x = (x.untopD ⊥).unbotD 0 := rfl

@[simp, grind =] theorem busemannToInt_top : busemannToInt ⊤ = 0 := rfl

@[simp, grind =] theorem busemannToInt_bot : busemannToInt ⊥ = 0 := rfl

@[simp, grind =] theorem busemannToInt_coe (k : ℤ) :
    busemannToInt ((k : ℤ) : WithTop (WithBot ℤ)) = k := rfl

/-- On any finite element (`x ≠ ⊤` and `x ≠ ⊥`), coercing `busemannToInt x` back recovers `x`. -/
theorem coe_busemannToInt_of_ne_top_of_ne_bot {x : WithTop (WithBot ℤ)} (htop : x ≠ ⊤)
    (hbot : x ≠ ⊥) : ((busemannToInt x : ℤ) : WithTop (WithBot ℤ)) = x := by
  cases x with
  | top => exact absurd rfl htop
  | coe y => cases y with | bot => exact absurd rfl hbot | coe _ => rfl

/-- `x : WithTop (WithBot ℤ)` satisfies `⊥ < x ∧ x < ⊤` iff `x` is the coercion of some `k : ℤ`. -/
theorem bot_lt_and_lt_top_iff_exists_coe {x : WithTop (WithBot ℤ)} :
    (⊥ < x ∧ x < ⊤) ↔ ∃ k : ℤ, x = ((k : ℤ) : WithTop (WithBot ℤ)) :=
  ⟨fun ⟨hbot, htop⟩ ↦ ⟨busemannToInt x,
      (coe_busemannToInt_of_ne_top_of_ne_bot htop.ne hbot.ne').symm⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ ⟨WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe k), WithTop.coe_lt_top _⟩⟩

/-- Every antitone sequence `f : ℕ → WithTop (WithBot ℤ)` with finite infimum `k` stabilizes at `k`
from some index `s₀` onward. -/
theorem exists_forall_ge_eq_of_antitone_iInf_eq_coe {f : ℕ → WithTop (WithBot ℤ)}
    (hf : Antitone f) {k : ℤ} (hinf : ⨅ s : ℕ, f s = ((k : ℤ) : WithTop (WithBot ℤ))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → f s = ((k : ℤ) : WithTop (WithBot ℤ)) := by
  have hlt : ⨅ s : ℕ, f s < ((k + 1 : ℤ) : WithTop (WithBot ℤ)) :=
    hinf ▸ WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (lt_add_one k))
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, f s₀ < ((k + 1 : ℤ) : WithTop (WithBot ℤ)) := by
    by_contra h; push Not at h; exact not_le_of_gt hlt (le_iInf h)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hge : ((k : ℤ) : WithTop (WithBot ℤ)) ≤ f s := hinf ▸ iInf_le f s
  have hle : f s < ((k + 1 : ℤ) : WithTop (WithBot ℤ)) := (hf hs).trans_lt hs₀
  cases hfs : f s with
  | top => exact absurd (hfs ▸ hle) (not_lt_of_ge le_top)
  | coe y => cases y with
    | bot => exact absurd (hfs ▸ hge) (not_le_of_gt (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe k)))
    | coe m =>
      have h1 : k ≤ m := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp (hfs ▸ hge))
      have h2 : m < k + 1 := WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp (hfs ▸ hle))
      rw [show m = k by omega]

end BusemannCodomain

/-! ### Section 3: Directed Busemann Functions -/

section DirectedBusemann
variable {V : Type*}

/-- The `s`-th Busemann approximant `D.edist v (γ s) - s` in `WithTop (WithBot ℤ)` for `γ : ℕ → V`.
-/
noncomputable def busemannTerm (D : Digraph V) (γ : ℕ → V) (v : V) (s : ℕ) :
    WithTop (WithBot ℤ) := busemannSubInt (enatToBusemann (D.edist v (γ s))) s

/-- Definitional unfolding of `Digraph.busemannTerm`. -/
lemma busemannTerm_def (D : Digraph V) (γ : ℕ → V) (v : V) (s : ℕ) :
    D.busemannTerm γ v s = busemannSubInt (enatToBusemann (D.edist v (γ s))) s := rfl

@[simp, grind =] theorem busemannTerm_eq_top_iff {D : Digraph V} {γ : ℕ → V} {v : V} {s : ℕ} :
    D.busemannTerm γ v s = ⊤ ↔ D.edist v (γ s) = ⊤ := by simp [busemannTerm_def]

private lemma busemannSubInt_edist_le_of_edist_le {D : Digraph V} {v x y : V} {s t : ℤ}
    (hst : s ≤ t) (hxy : D.edist x y ≤ ((t - s).toNat : ℕ∞)) :
    busemannSubInt (enatToBusemann (D.edist v y)) t ≤
      busemannSubInt (enatToBusemann (D.edist v x)) s := by
  have htri : D.edist v y ≤ D.edist v x + ((t - s).toNat : ℕ∞) :=
    (D.edist_triangle v x y).trans (add_le_add_right hxy _)
  cases hds : D.edist v x with
  | top => simp
  | coe ds =>
    rw [hds, ← Nat.cast_add] at htri
    lift D.edist v y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) htri with dt hdt
    have hle : dt ≤ ds + (t - s).toNat := Nat.cast_le.mp htri
    simp only [enatToBusemann_coe, busemannSubInt_coe, WithTop.coe_le_coe, WithBot.coe_le_coe]
    omega

/-- Along an infinite directed geodesic `γ`, `s ↦ D.edist v (γ s) - s` is antitone. -/
theorem IsInfiniteGeodesic.antitone_busemannTerm {D : Digraph V} {γ : ℕ → V}
    (hγ : D.IsInfiniteGeodesic γ) (v : V) : Antitone (D.busemannTerm γ v) :=
  fun s t hst ↦ busemannSubInt_edist_le_of_edist_le (Int.ofNat_le.mpr hst) <| by
    simpa [show ((t : ℤ) - (s : ℤ)).toNat = t - s by omega] using (hγ.edist_eq hst).le

/-- The directed Busemann function `D.busemann γ v = ⨅ s : ℕ, (D.edist v (γ s) - s)`. -/
noncomputable def busemann (D : Digraph V) (γ : ℕ → V) (v : V) : WithTop (WithBot ℤ) :=
  ⨅ s : ℕ, D.busemannTerm γ v s

/-- Definitional unfolding of `Digraph.busemann`. -/
lemma busemann_def (D : Digraph V) (γ : ℕ → V) (v : V) :
    D.busemann γ v = ⨅ s : ℕ, D.busemannTerm γ v s := rfl

theorem busemann_le_busemannTerm (D : Digraph V) (γ : ℕ → V) (v : V) (s : ℕ) :
    D.busemann γ v ≤ D.busemannTerm γ v s := iInf_le (D.busemannTerm γ v) s

theorem le_busemann_iff {D : Digraph V} {γ : ℕ → V} {v : V} {x : WithTop (WithBot ℤ)} :
    x ≤ D.busemann γ v ↔ ∀ s : ℕ, x ≤ D.busemannTerm γ v s := le_iInf_iff

/-- Along an infinite directed geodesic `γ`, `D.busemann γ (γ t) = -t` for all `t : ℕ`. -/
theorem IsInfiniteGeodesic.busemann_apply {D : Digraph V} {γ : ℕ → V}
    (hγ : D.IsInfiniteGeodesic γ) (t : ℕ) :
    D.busemann γ (γ t) = ((-(t : ℤ) : ℤ) : WithTop (WithBot ℤ)) := by
  refine le_antisymm
    ((D.busemann_le_busemannTerm γ (γ t) t).trans_eq (by simp [busemannTerm_def]))
    (le_busemann_iff.mpr fun s ↦ ?_)
  rcases le_total t s with hts | hst
  · rw [busemannTerm_def, hγ.edist_eq hts, enatToBusemann_coe, busemannSubInt_coe]
    simp only [WithTop.coe_le_coe, WithBot.coe_le_coe]; omega
  · exact (by simp [busemannTerm_def] :
      ((-(t : ℤ) : ℤ) : WithTop (WithBot ℤ)) = D.busemannTerm γ (γ t) t).trans_le
      (hγ.antitone_busemannTerm (γ t) hst)

/-- When `D.busemann γ u = k`, `D.busemannTerm γ u s` stabilizes at `k` for large `s`. -/
theorem IsInfiniteGeodesic.exists_forall_ge_busemannTerm_eq {D : Digraph V} {γ : ℕ → V}
    (hγ : D.IsInfiniteGeodesic γ) {u : V} {k : ℤ}
    (hk : D.busemann γ u = ((k : ℤ) : WithTop (WithBot ℤ))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → D.busemannTerm γ u s = ((k : ℤ) : WithTop (WithBot ℤ)) :=
  exists_forall_ge_eq_of_antitone_iInf_eq_coe (hγ.antitone_busemannTerm u) hk

/-- The `s`-th Busemann approximant `D.edist v (γ s) - s` in `WithTop (WithBot ℤ)` for `γ : ℤ → V`.
-/
noncomputable def busemannTermInt (D : Digraph V) (γ : ℤ → V) (v : V) (s : ℤ) :
    WithTop (WithBot ℤ) := busemannSubInt (enatToBusemann (D.edist v (γ s))) s

/-- Definitional unfolding of `Digraph.busemannTermInt`. -/
lemma busemannTermInt_def (D : Digraph V) (γ : ℤ → V) (v : V) (s : ℤ) :
    D.busemannTermInt γ v s = busemannSubInt (enatToBusemann (D.edist v (γ s))) s := rfl

@[simp, grind =] theorem busemannTermInt_eq_top_iff {D : Digraph V} {γ : ℤ → V} {v : V} {s : ℤ} :
    D.busemannTermInt γ v s = ⊤ ↔ D.edist v (γ s) = ⊤ := by simp [busemannTermInt_def]

/-- Along a bi-infinite directed geodesic `γ`, `s ↦ D.edist v (γ s) - s` is antitone. -/
theorem IsBiInfiniteGeodesic.antitone_busemannTermInt {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) (v : V) : Antitone (D.busemannTermInt γ v) :=
  fun _ _ hst ↦ busemannSubInt_edist_le_of_edist_le hst (hγ.edist_eq hst).le

/-- The directed Busemann function `D.busemannInt γ v = ⨅ s : ℤ, (D.edist v (γ s) - s)`. -/
noncomputable def busemannInt (D : Digraph V) (γ : ℤ → V) (v : V) : WithTop (WithBot ℤ) :=
  ⨅ s : ℤ, D.busemannTermInt γ v s

/-- Definitional unfolding of `Digraph.busemannInt`. -/
lemma busemannInt_def (D : Digraph V) (γ : ℤ → V) (v : V) :
    D.busemannInt γ v = ⨅ s : ℤ, D.busemannTermInt γ v s := rfl

theorem busemannInt_le_busemannTermInt (D : Digraph V) (γ : ℤ → V) (v : V) (s : ℤ) :
    D.busemannInt γ v ≤ D.busemannTermInt γ v s := iInf_le (D.busemannTermInt γ v) s

theorem le_busemannInt_iff {D : Digraph V} {γ : ℤ → V} {v : V} {x : WithTop (WithBot ℤ)} :
    x ≤ D.busemannInt γ v ↔ ∀ s : ℤ, x ≤ D.busemannTermInt γ v s := le_iInf_iff

/-- For every bi-infinite directed geodesic `γ : ℤ → V`, `D.busemannInt γ` coincides with
`D.busemann (fun n : ℕ ↦ γ n)`. -/
theorem IsBiInfiniteGeodesic.busemannInt_eq_busemann {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) (v : V) :
    D.busemannInt γ v = D.busemann (fun n : ℕ ↦ γ n) v :=
  le_antisymm (le_busemann_iff.mpr fun n ↦ D.busemannInt_le_busemannTermInt γ v n)
    (le_busemannInt_iff.mpr fun s ↦
      (D.busemann_le_busemannTerm (fun n : ℕ ↦ γ n) v s.toNat).trans
        (hγ.antitone_busemannTermInt v (Int.self_le_toNat s)))

/-- The `ℤ`-valued projection of `D.busemann γ v` (default `0` on `⊤` and `⊥`). -/
noncomputable def busemannVal (D : Digraph V) (γ : ℕ → V) (v : V) : ℤ :=
  busemannToInt (D.busemann γ v)

/-- Definitional unfolding of `Digraph.busemannVal`. -/
lemma busemannVal_def (D : Digraph V) (γ : ℕ → V) (v : V) :
    D.busemannVal γ v = busemannToInt (D.busemann γ v) := rfl

/-- The `ℤ`-valued projection of `D.busemannInt γ v` (default `0` on `⊤` and `⊥`). -/
noncomputable def busemannIntVal (D : Digraph V) (γ : ℤ → V) (v : V) : ℤ :=
  busemannToInt (D.busemannInt γ v)

/-- Definitional unfolding of `Digraph.busemannIntVal`. -/
lemma busemannIntVal_def (D : Digraph V) (γ : ℤ → V) (v : V) :
    D.busemannIntVal γ v = busemannToInt (D.busemannInt γ v) := rfl

end DirectedBusemann

/-! ### Section 4: Finiteness, Arc Step Inequality, and Geodesic Reconstruction -/

section FinitenessAndSteps
variable {V : Type*}

private lemma exists_edist_eq_of_busemannTerm_eq_coe {D : Digraph V} {γ : ℕ → V} {u : V} {s : ℕ}
    {k : ℤ} (h : D.busemannTerm γ u s = ((k : ℤ) : WithTop (WithBot ℤ))) :
    ∃ d : ℕ, D.edist u (γ s) = (d : ℕ∞) ∧ (d : ℤ) - (s : ℤ) = k := by
  have hne : D.edist u (γ s) ≠ ⊤ := fun htop ↦
    WithTop.coe_ne_top (h.symm.trans (busemannTerm_eq_top_iff.mpr htop))
  lift D.edist u (γ s) to ℕ using hne with d hd
  rw [busemannTerm_def, ← hd, enatToBusemann_coe, busemannSubInt_coe] at h
  exact ⟨d, rfl, WithBot.coe_inj.mp (WithTop.coe_inj.mp h)⟩

/-- `D.busemann γ v = ⊤` if and only if no vertex of `γ` is reachable from `v`. -/
theorem busemann_eq_top_iff {D : Digraph V} {γ : ℕ → V} {v : V} :
    D.busemann γ v = ⊤ ↔ ∀ s : ℕ, D.edist v (γ s) = ⊤ := by
  simp only [busemann_def, iInf_eq_top, busemannTerm_eq_top_iff]

/-- If `D.edist v (γ s) ≠ ⊤` for some `s : ℕ`, then `D.busemann γ v < ⊤`. -/
theorem busemann_lt_top_of_edist_ne_top {D : Digraph V} {γ : ℕ → V} {v : V} {s : ℕ}
    (hs : D.edist v (γ s) ≠ ⊤) : D.busemann γ v < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, busemann_eq_top_iff]; push Not; exact ⟨s, hs⟩

private lemma lower_bound_term_of_edist_eq_coe {D : Digraph V} {v x y : V} {s t : ℤ} {d : ℕ}
    (hst : s ≤ t) (hxy : D.edist x y = ((t - s).toNat : ℕ∞)) (hxv : D.edist x v = (d : ℕ∞)) :
    ((-(d : ℤ) - s : ℤ) : WithTop (WithBot ℤ)) ≤
      busemannSubInt (enatToBusemann (D.edist v y)) t := by
  cases hdt : D.edist v y with
  | top => simp
  | coe e =>
    have htri : ((t - s).toNat : ℕ∞) ≤ (d : ℕ∞) + (e : ℕ∞) :=
      hxy.symm.le.trans ((D.edist_triangle x v y).trans_eq (by rw [hxv, hdt]))
    have hnat : (t - s).toNat ≤ d + e := by exact_mod_cast htri
    simp only [enatToBusemann_coe, busemannSubInt_coe, WithTop.coe_le_coe, WithBot.coe_le_coe]
    omega

/-- Explicit lower bound for `D.busemann γ v` from `D.edist (γ s) v = d`. -/
theorem IsInfiniteGeodesic.le_busemann_of_edist_eq_coe {D : Digraph V} {γ : ℕ → V}
    (hγ : D.IsInfiniteGeodesic γ) {v : V} {s d : ℕ} (hs : D.edist (γ s) v = (d : ℕ∞)) :
    ((-(d : ℤ) - (s : ℤ) : ℤ) : WithTop (WithBot ℤ)) ≤ D.busemann γ v := by
  have hge : ∀ t : ℕ, s ≤ t →
      ((-(d : ℤ) - (s : ℤ) : ℤ) : WithTop (WithBot ℤ)) ≤ D.busemannTerm γ v t := fun t hst ↦
    lower_bound_term_of_edist_eq_coe (Int.ofNat_le.mpr hst)
      (by simpa [show ((t : ℤ) - (s : ℤ)).toNat = t - s by omega] using hγ.edist_eq hst) hs
  exact le_busemann_iff.mpr fun t ↦
    (le_total s t).elim (hge t) fun hts ↦ (hge s le_rfl).trans (hγ.antitone_busemannTerm v hts)

/-- Explicit lower bound for `D.busemann γ v` from reachability `D.edist (γ s) v ≠ ⊤`. -/
theorem IsInfiniteGeodesic.le_busemann_of_edist_ne_top {D : Digraph V} {γ : ℕ → V}
    (hγ : D.IsInfiniteGeodesic γ) {v : V} {s : ℕ} (hs : D.edist (γ s) v ≠ ⊤) :
    ((-((D.edist (γ s) v).toNat : ℤ) - (s : ℤ) : ℤ) : WithTop (WithBot ℤ)) ≤ D.busemann γ v :=
  hγ.le_busemann_of_edist_eq_coe (ENat.natCast_toNat hs).symm

/-- If `v` is reachable from `γ s` (`D.edist (γ s) v ≠ ⊤`), then `⊥ < D.busemann γ v`. -/
theorem IsInfiniteGeodesic.bot_lt_busemann_of_edist_ne_top {D : Digraph V} {γ : ℕ → V}
    (hγ : D.IsInfiniteGeodesic γ) {v : V} {s : ℕ} (hs : D.edist (γ s) v ≠ ⊤) :
    ⊥ < D.busemann γ v :=
  (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)).trans_le (hγ.le_busemann_of_edist_ne_top hs)

/-- In a strongly connected digraph, `D.busemann γ v` is finite (`≠ ⊤` and `≠ ⊥`). -/
theorem IsStronglyConnected.busemann_ne_top_and_ne_bot {D : Digraph V}
    (hD : D.IsStronglyConnected) {γ : ℕ → V} (hγ : D.IsInfiniteGeodesic γ) (v : V) :
    D.busemann γ v ≠ ⊤ ∧ D.busemann γ v ≠ ⊥ :=
  ⟨(busemann_lt_top_of_edist_ne_top (hD.edist_ne_top v (γ 0))).ne,
    (hγ.bot_lt_busemann_of_edist_ne_top (hD.edist_ne_top (γ 0) v)).ne'⟩

/-- In a strongly connected digraph, `D.busemannVal γ v` recovers `D.busemann γ v`. -/
@[grind =] theorem IsStronglyConnected.coe_busemannVal_eq_busemann {D : Digraph V}
    (hD : D.IsStronglyConnected) {γ : ℕ → V} (hγ : D.IsInfiniteGeodesic γ) (v : V) :
    ((D.busemannVal γ v : ℤ) : WithTop (WithBot ℤ)) = D.busemann γ v :=
  coe_busemannToInt_of_ne_top_of_ne_bot
    (hD.busemann_ne_top_and_ne_bot hγ v).1 (hD.busemann_ne_top_and_ne_bot hγ v).2

/-- `D.busemannInt γ v = ⊤` if and only if no vertex of `γ : ℤ → V` is reachable from `v`. -/
theorem busemannInt_eq_top_iff {D : Digraph V} {γ : ℤ → V} {v : V} :
    D.busemannInt γ v = ⊤ ↔ ∀ s : ℤ, D.edist v (γ s) = ⊤ := by
  simp only [busemannInt_def, iInf_eq_top, busemannTermInt_eq_top_iff]

/-- If `D.edist v (γ s) ≠ ⊤` for some `s : ℤ`, then `D.busemannInt γ v < ⊤`. -/
theorem busemannInt_lt_top_of_edist_ne_top {D : Digraph V} {γ : ℤ → V} {v : V} {s : ℤ}
    (hs : D.edist v (γ s) ≠ ⊤) : D.busemannInt γ v < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, busemannInt_eq_top_iff]; push Not; exact ⟨s, hs⟩

/-- Explicit lower bound for `D.busemannInt γ v` from `D.edist (γ s) v = d`. -/
theorem IsBiInfiniteGeodesic.le_busemannInt_of_edist_eq_coe {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) {v : V} {s : ℤ} {d : ℕ} (hs : D.edist (γ s) v = (d : ℕ∞)) :
    ((-(d : ℤ) - s : ℤ) : WithTop (WithBot ℤ)) ≤ D.busemannInt γ v :=
  le_busemannInt_iff.mpr fun t ↦ (le_total s t).elim
    (fun hst ↦ lower_bound_term_of_edist_eq_coe hst (hγ.edist_eq hst) hs)
    (fun hts ↦ (lower_bound_term_of_edist_eq_coe le_rfl (hγ.edist_eq le_rfl) hs).trans
      (hγ.antitone_busemannTermInt v hts))

/-- If `v` is reachable from `γ s` (`s : ℤ`), then `⊥ < D.busemannInt γ v`. -/
theorem IsBiInfiniteGeodesic.bot_lt_busemannInt_of_edist_ne_top {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) {v : V} {s : ℤ} (hs : D.edist (γ s) v ≠ ⊤) :
    ⊥ < D.busemannInt γ v :=
  (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)).trans_le
    (hγ.le_busemannInt_of_edist_eq_coe (ENat.natCast_toNat hs).symm)

/-- In a strongly connected digraph, `D.busemannInt γ v` is finite (`≠ ⊤` and `≠ ⊥`). -/
theorem IsStronglyConnected.busemannInt_ne_top_and_ne_bot {D : Digraph V}
    (hD : D.IsStronglyConnected) {γ : ℤ → V} (hγ : D.IsBiInfiniteGeodesic γ) (v : V) :
    D.busemannInt γ v ≠ ⊤ ∧ D.busemannInt γ v ≠ ⊥ := by
  rw [hγ.busemannInt_eq_busemann]; exact hD.busemann_ne_top_and_ne_bot hγ.toInfiniteGeodesic v

/-- In a strongly connected digraph, `D.busemannIntVal γ v` recovers `D.busemannInt γ v`. -/
@[grind =] theorem IsStronglyConnected.coe_busemannIntVal_eq_busemannInt {D : Digraph V}
    (hD : D.IsStronglyConnected) {γ : ℤ → V} (hγ : D.IsBiInfiniteGeodesic γ) (v : V) :
    ((D.busemannIntVal γ v : ℤ) : WithTop (WithBot ℤ)) = D.busemannInt γ v :=
  coe_busemannToInt_of_ne_top_of_ne_bot
    (hD.busemannInt_ne_top_and_ne_bot hγ v).1 (hD.busemannInt_ne_top_and_ne_bot hγ v).2

private lemma busemannTerm_le_add_one_of_adj {D : Digraph V} {u v w : V} (hadj : D.Adj u v)
    (s : ℤ) :
    busemannSubInt (enatToBusemann (D.edist u w)) s ≤
      busemannAddOne (busemannSubInt (enatToBusemann (D.edist v w)) s) := by
  have htri : D.edist u w ≤ 1 + D.edist v w :=
    (D.edist_triangle u v w).trans (add_le_add_left (edist_le_of_adj hadj) _)
  cases hdv : D.edist v w with
  | top => simp
  | coe d =>
    rw [hdv, show (1 : ℕ∞) + (d : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) by rw [add_comm]; norm_cast] at htri
    lift D.edist u w to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) htri with e he
    have hle : e ≤ d + 1 := Nat.cast_le.mp htri
    simp only [enatToBusemann_coe, busemannSubInt_coe, busemannAddOne_coe,
      WithTop.coe_le_coe, WithBot.coe_le_coe]
    omega

/-- **Arc step inequality**: if `(u, v)` is an arc of `D`, then
`D.busemann γ u ≤ busemannAddOne (D.busemann γ v)`. -/
theorem busemann_le_busemann_add_one_of_adj {D : Digraph V} {γ : ℕ → V} {u v : V}
    (hadj : D.Adj u v) : D.busemann γ u ≤ busemannAddOne (D.busemann γ v) := by
  rw [busemann_def, busemann_def, busemannAddOne_iInf]
  exact iInf_mono fun s ↦ busemannTerm_le_add_one_of_adj hadj s

/-- **Arc step inequality (bi-infinite)**: if `(u, v)` is an arc of `D`, then
`D.busemannInt γ u ≤ busemannAddOne (D.busemannInt γ v)`. -/
theorem busemannInt_le_busemannInt_add_one_of_adj {D : Digraph V} {γ : ℤ → V} {u v : V}
    (hadj : D.Adj u v) : D.busemannInt γ u ≤ busemannAddOne (D.busemannInt γ v) := by
  rw [busemannInt_def, busemannInt_def, busemannAddOne_iInf]
  exact iInf_mono fun s ↦ busemannTerm_le_add_one_of_adj hadj s

/-- **Existence of a tight outgoing arc**: whenever `D.busemann γ u` is finite along an infinite
directed geodesic `γ`, there exists `v` with `D.Adj u v` and
`D.busemann γ u = busemannAddOne (D.busemann γ v)`. -/
theorem IsInfiniteGeodesic.exists_adj_busemann_eq_add_one {D : Digraph V} {γ : ℕ → V}
    (hγ : D.IsInfiniteGeodesic γ) {u : V} (hbot : ⊥ < D.busemann γ u)
    (htop : D.busemann γ u < ⊤) :
    ∃ v : V, D.Adj u v ∧ D.busemann γ u = busemannAddOne (D.busemann γ v) := by
  obtain ⟨k, hk⟩ := bot_lt_and_lt_top_iff_exists_coe.mp ⟨hbot, htop⟩
  obtain ⟨s₀, hs₀⟩ := hγ.exists_forall_ge_busemannTerm_eq hk
  classical
  let s : ℕ := if u = γ s₀ then s₀ + 1 else s₀
  have hne : u ≠ γ s := by
    dsimp [s]; split_ifs with h
    · rw [h]; exact fun heq ↦ by have := hγ.injective heq; omega
    · exact h
  obtain ⟨d, hd, hdk⟩ := exists_edist_eq_of_busemannTerm_eq_coe
    (hs₀ s (by dsimp [s]; split_ifs <;> omega))
  have hd_pos : 0 < d := by
    have hpos := edist_pos_of_ne (D := D) hne; rw [hd] at hpos; exact_mod_cast hpos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  obtain ⟨p, -, hplen⟩ := exists_isPath_length_eq_of_edist_eq_coe hd
  obtain ⟨v, hadj, q, hqlen⟩ := exists_adj_arrowWalk_length_eq_of_length_succ p hplen
  have hdv_le : D.edist v (γ s) ≤ (m : ℕ∞) := hqlen ▸ edist_le_length q
  have hterm_v : D.busemannTerm γ v s ≤ ((k - 1 : ℤ) : WithTop (WithBot ℤ)) := by
    lift D.edist v (γ s) to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top m) hdv_le with r hr
    have hrm : r ≤ m := Nat.cast_le.mp hdv_le
    rw [busemannTerm_def, ← hr, enatToBusemann_coe, busemannSubInt_coe]
    simp only [WithTop.coe_le_coe, WithBot.coe_le_coe]; omega
  refine ⟨v, hadj, le_antisymm (busemann_le_busemann_add_one_of_adj hadj) ?_⟩
  exact ((busemannAddOne_mono (D.busemann_le_busemannTerm γ v s)).trans
    (busemannAddOne_mono hterm_v)).trans_eq (by simp [hk])

/-- **Existence of a tight outgoing arc (bi-infinite)**: whenever `D.busemannInt γ u` is finite
along a bi-infinite geodesic `γ`, there is `v` with `D.Adj u v` and
`D.busemannInt γ u = busemannAddOne (D.busemannInt γ v)`. -/
theorem IsBiInfiniteGeodesic.exists_adj_busemannInt_eq_add_one {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) {u : V} (hbot : ⊥ < D.busemannInt γ u)
    (htop : D.busemannInt γ u < ⊤) :
    ∃ v : V, D.Adj u v ∧ D.busemannInt γ u = busemannAddOne (D.busemannInt γ v) := by
  simp only [hγ.busemannInt_eq_busemann] at hbot htop ⊢
  exact hγ.toInfiniteGeodesic.exists_adj_busemann_eq_add_one hbot htop

/-- **Geodesic reconstruction from unit Busemann descent**: any infinite directed walk `p : ℕ → V`
starting at a finite Busemann value along which `D.busemann γ` decreases by `1` at each step is an
infinite directed geodesic. -/
theorem IsInfiniteGeodesic.isInfiniteGeodesic_of_busemann_step {D : Digraph V} {γ : ℕ → V}
    (hγ : D.IsInfiniteGeodesic γ) {p : ℕ → V} (hadj : ∀ n : ℕ, D.Adj (p n) (p (n + 1)))
    (hbot : ⊥ < D.busemann γ (p 0)) (htop : D.busemann γ (p 0) < ⊤)
    (hstep : ∀ n : ℕ, D.busemann γ (p n) = busemannAddOne (D.busemann γ (p (n + 1)))) :
    D.IsInfiniteGeodesic p := by
  obtain ⟨k, hk⟩ := bot_lt_and_lt_top_iff_exists_coe.mp ⟨hbot, htop⟩
  have hval : ∀ i : ℕ, D.busemann γ (p i) = ((k - (i : ℤ) : ℤ) : WithTop (WithBot ℤ)) := fun i ↦ by
    induction i with
    | zero => simpa using hk
    | succ i ih =>
      have h := congrArg (fun x ↦ busemannSubInt x 1) (hstep i)
      rw [busemannSubInt_busemannAddOne_one, ih, busemannSubInt_coe] at h
      rw [← h]; congr 2; omega
  refine isInfiniteGeodesic_of_le_edist hadj fun m n hmn ↦ ?_
  obtain ⟨s₁, hs₁⟩ := hγ.exists_forall_ge_busemannTerm_eq (hval m)
  obtain ⟨s₂, hs₂⟩ := hγ.exists_forall_ge_busemannTerm_eq (hval n)
  let σ : ℕ := max s₁ s₂
  obtain ⟨dm, hdm, hdm_eq⟩ := exists_edist_eq_of_busemannTerm_eq_coe (hs₁ σ (le_max_left s₁ s₂))
  obtain ⟨dn, hdn, hdn_eq⟩ := exists_edist_eq_of_busemannTerm_eq_coe (hs₂ σ (le_max_right s₁ s₂))
  have htri : (dm : ℕ∞) ≤ D.edist (p m) (p n) + (dn : ℕ∞) := by
    rw [← hdm, ← hdn]; exact D.edist_triangle (p m) (p n) (γ σ)
  cases hdmn : D.edist (p m) (p n) with
  | top => exact le_top
  | coe r =>
    rw [hdmn, ← Nat.cast_add] at htri
    have hle : dm ≤ r + dn := Nat.cast_le.mp htri
    exact_mod_cast (show n - m ≤ r by omega)

/-- **Geodesic reconstruction from unit Busemann descent (bi-infinite)**: any infinite directed
walk starting at a finite `busemannInt` value along which `D.busemannInt γ` decreases by `1` at
each step is an infinite directed geodesic. -/
theorem IsBiInfiniteGeodesic.isInfiniteGeodesic_of_busemannInt_step {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) {p : ℕ → V} (hadj : ∀ n : ℕ, D.Adj (p n) (p (n + 1)))
    (hbot : ⊥ < D.busemannInt γ (p 0)) (htop : D.busemannInt γ (p 0) < ⊤)
    (hstep : ∀ n : ℕ, D.busemannInt γ (p n) = busemannAddOne (D.busemannInt γ (p (n + 1)))) :
    D.IsInfiniteGeodesic p := by
  simp only [hγ.busemannInt_eq_busemann] at hbot htop hstep
  exact hγ.toInfiniteGeodesic.isInfiniteGeodesic_of_busemann_step hadj hbot htop hstep

end FinitenessAndSteps

/-! ### Section 5: Isomorphism Invariance and Translation Equivariance -/

section Equivariance
variable {V W : Type*}

/-- Digraph isomorphisms preserve `Digraph.busemann`. -/
theorem Iso.busemann_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (γ : ℕ → V) (v : V) :
    E.busemann (φ ∘ γ) (φ v) = D.busemann γ v := by
  simp only [busemann_def, busemannTerm_def, Function.comp_apply, φ.edist_eq]

/-- Digraph isomorphisms preserve `Digraph.busemannInt`. -/
theorem Iso.busemannInt_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (γ : ℤ → V) (v : V) :
    E.busemannInt (φ ∘ γ) (φ v) = D.busemannInt γ v := by
  simp only [busemannInt_def, busemannTermInt_def, Function.comp_apply, φ.edist_eq]

/-- Shifting `γ : ℤ → V` by `k` shifts `D.busemannInt γ` by `+k` (`busemannSubInt · (-k)`). -/
theorem busemannInt_shift (D : Digraph V) (γ : ℤ → V) (k : ℤ) (v : V) :
    D.busemannInt (fun s : ℤ ↦ γ (s + k)) v = busemannSubInt (D.busemannInt γ v) (-k) := by
  rw [busemannInt_def, busemannInt_def, busemannSubInt_iInf,
    ← (Equiv.addRight k).iInf_comp (g := fun t : ℤ ↦ busemannSubInt (D.busemannTermInt γ v t) (-k))]
  refine iInf_congr fun s ↦ ?_
  change D.busemannTermInt (fun s ↦ γ (s + k)) v s =
    busemannSubInt (D.busemannTermInt γ v (s + k)) (-k)
  simp [busemannTermInt_def]

/-- Along a bi-infinite directed geodesic `γ`, `D.busemannInt γ (γ t) = -t` for all `t : ℤ`. -/
theorem IsBiInfiniteGeodesic.busemannInt_apply {D : Digraph V} {γ : ℤ → V}
    (hγ : D.IsBiInfiniteGeodesic γ) (t : ℤ) :
    D.busemannInt γ (γ t) = ((-t : ℤ) : WithTop (WithBot ℤ)) := by
  have h0 : D.busemannInt (fun s : ℤ ↦ γ (s + t)) (γ (0 + t)) = 0 := by
    rw [(hγ.shift t).busemannInt_eq_busemann]
    simpa using (hγ.shift t).toInfiniteGeodesic.busemann_apply 0
  rw [zero_add, busemannInt_shift] at h0
  simpa using congrArg (fun x ↦ busemannSubInt x t) h0

/-- **Automorphism translation equivariance**: if `T : D.Iso D` satisfies
`∀ s : ℤ, T (γ s) = γ (s + k)`, then `D.busemannInt γ (T v) = busemannSubInt (D.busemannInt γ v) k`.
-/
theorem Iso.busemannInt_apply_of_shift {D : Digraph V} (T : D.Iso D) {γ : ℤ → V} {k : ℤ}
    (hT : ∀ s : ℤ, T (γ s) = γ (s + k)) (v : V) :
    D.busemannInt γ (T v) = busemannSubInt (D.busemannInt γ v) k := by
  have h1 : D.busemannInt γ v = busemannSubInt (D.busemannInt γ (T v)) (-k) := by
    rw [← T.busemannInt_eq γ v, show T ∘ γ = fun s : ℤ ↦ γ (s + k) from funext hT,
      busemannInt_shift]
  simpa using (congrArg (fun x ↦ busemannSubInt x k) h1).symm

/-- Finite `ℤ`-valued automorphism translation equivariance: if `D.busemannInt γ v` is finite and
`T : D.Iso D` translates `γ` by `k`, then `D.busemannIntVal γ (T v) = D.busemannIntVal γ v - k`. -/
theorem Iso.busemannIntVal_apply_of_shift {D : Digraph V} (T : D.Iso D) {γ : ℤ → V} {k : ℤ}
    (hT : ∀ s : ℤ, T (γ s) = γ (s + k)) {v : V}
    (htop : D.busemannInt γ v ≠ ⊤) (hbot : D.busemannInt γ v ≠ ⊥) :
    D.busemannIntVal γ (T v) = D.busemannIntVal γ v - k := by
  rw [busemannIntVal_def, T.busemannInt_apply_of_shift hT v,
    ← coe_busemannToInt_of_ne_top_of_ne_bot htop hbot, busemannSubInt_coe, busemannToInt_coe,
    busemannIntVal_def]

end Equivariance

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The infinite directed line on `ℤ`, with arcs `m → m + 1`. -/
def directedLineInt : Digraph ℤ where Adj m n := n = m + 1

/-- Definitional unfolding of `Digraph.directedLineInt`. -/
lemma directedLineInt_def : directedLineInt = ⟨fun m n ↦ n = m + 1⟩ := rfl

@[simp, grind =] theorem directedLineInt_adj (m n : ℤ) : directedLineInt.Adj m n ↔ n = m + 1 := .rfl

private lemma arrowWalk_directedLineInt {m n : ℤ} (p : ArrowWalk directedLineInt.AdjHom m n) :
    n = m + (ArrowWalk.length p : ℤ) ∧
      p.vertices = (List.range (ArrowWalk.length p + 1)).map fun i : ℕ ↦ m + (i : ℤ) := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hxy : y = x + 1 := e.down
    have hx : x = m + (ArrowWalk.length q : ℤ) := ih.1
    have hy : y = m + ((ArrowWalk.length q + 1 : ℕ) : ℤ) :=
      hxy.trans ((congrArg (· + 1) hx).trans (by push_cast; ring))
    refine ⟨hy, ?_⟩
    rw [ArrowWalk.vertices_cons, ih.2, List.concat_eq_append]
    change ((List.range (ArrowWalk.length q + 1)).map fun i : ℕ ↦ m + (i : ℤ)) ++ [y] =
      (List.range (ArrowWalk.length q + 1 + 1)).map fun i : ℕ ↦ m + (i : ℤ)
    rw [List.range_succ (n := ArrowWalk.length q + 1), List.map_append, List.map_singleton, hy]

/-- Positive witness on `ℤ`: `id` is a strict bi-infinite directed geodesic in `directedLineInt`. -/
theorem isStrictBiInfiniteGeodesic_directedLineInt_id :
    directedLineInt.IsStrictBiInfiniteGeodesic id := by
  have hbi : directedLineInt.IsBiInfiniteGeodesic id :=
    isBiInfiniteGeodesic_of_le_edist (fun _ ↦ rfl) fun m n hmn ↦ by
      rw [edist_def]; refine le_iInf fun p ↦ ?_
      have hend : n = m + (ArrowWalk.length p : ℤ) := (arrowWalk_directedLineInt p).1
      exact_mod_cast (show (n - m).toNat ≤ ArrowWalk.length p by omega)
  exact ⟨hbi, fun _ _ _ p hp ↦ by simpa [hp] using (arrowWalk_directedLineInt p).2⟩

/-- Evaluation of the directed Busemann function on `directedLineInt`: `v ↦ -v`. -/
theorem busemannInt_directedLineInt_id (v : ℤ) :
    directedLineInt.busemannInt id v = ((-v : ℤ) : WithTop (WithBot ℤ)) :=
  isStrictBiInfiniteGeodesic_directedLineInt_id.1.busemannInt_apply v

/-- Negative non-tautology witness on `ℤ`: the constant map `0` is not a bi-infinite geodesic. -/
theorem not_isBiInfiniteGeodesic_directedLineInt_const :
    ¬ directedLineInt.IsBiInfiniteGeodesic (fun _ : ℤ ↦ (0 : ℤ)) := fun h ↦ by
  have hadj := h.adj 0; simp at hadj

/-- The directed ray `some 0 → some 1 → …` on `Option ℕ` together with an isolated vertex `none`. -/
def directedRayWithIsolated : Digraph (Option ℕ) where
  Adj u v := ∃ n : ℕ, u = some n ∧ v = some (n + 1)

/-- Definitional unfolding of `Digraph.directedRayWithIsolated`. -/
lemma directedRayWithIsolated_def :
    directedRayWithIsolated = ⟨fun u v ↦ ∃ n : ℕ, u = some n ∧ v = some (n + 1)⟩ := rfl

@[simp, grind =] theorem directedRayWithIsolated_adj (u v : Option ℕ) :
    directedRayWithIsolated.Adj u v ↔ ∃ n : ℕ, u = some n ∧ v = some (n + 1) := .rfl

/-- Unreachable witness (`busemann = ⊤`) on `Option ℕ`: `Option.some` is an infinite geodesic in
`directedRayWithIsolated`, while `none` has Busemann value `⊤`. -/
theorem busemann_directedRayWithIsolated_none :
    directedRayWithIsolated.IsInfiniteGeodesic Option.some ∧
      directedRayWithIsolated.busemann Option.some none = ⊤ := by
  let φ : directedRayWithIsolated.Hom directedLineInt :=
    ⟨Option.elim' 0 (fun n : ℕ ↦ (n : ℤ)), by
      rintro u v ⟨n, rfl, rfl⟩; simp [directedLineInt_adj]⟩
  have hgeo : directedRayWithIsolated.IsInfiniteGeodesic Option.some :=
    isInfiniteGeodesic_of_le_edist (fun n ↦ ⟨n, rfl, rfl⟩) fun m n hmn ↦ by
      have hline := isStrictBiInfiniteGeodesic_directedLineInt_id.1.edist_eq (Int.ofNat_le.mpr hmn)
      simpa [φ, show ((n : ℤ) - (m : ℤ)).toNat = n - m by omega] using
        hline.symm.le.trans (φ.edist_le (some m) (some n))
  refine ⟨hgeo, busemann_eq_top_iff.mpr fun n ↦ edist_eq_top_iff_not_reflTransGen.mpr fun h ↦ ?_⟩
  cases h using Relation.ReflTransGen.head_induction_on with
  | head hadj _ _ => obtain ⟨_, hk, _⟩ := hadj; cases hk

/-- Shortcut-ray digraph on `ℕ ⊕ ℕ` realizing `busemann = ⊥`: an upper ray `inl n → inl (n + 1)`,
a lower ray `inr k → inr (k + 1)`, and bridges `inr k → inl (2 * k)`. -/
def shortcutRayDigraph : Digraph (ℕ ⊕ ℕ) where
  Adj u v :=
    (∃ n : ℕ, u = Sum.inl n ∧ v = Sum.inl (n + 1)) ∨
    (∃ k : ℕ, u = Sum.inr k ∧ v = Sum.inr (k + 1)) ∨
    (∃ k : ℕ, u = Sum.inr k ∧ v = Sum.inl (2 * k))

/-- Definitional unfolding of `Digraph.shortcutRayDigraph`. -/
lemma shortcutRayDigraph_def :
    shortcutRayDigraph = ⟨fun u v ↦ (∃ n : ℕ, u = Sum.inl n ∧ v = Sum.inl (n + 1)) ∨
      (∃ k : ℕ, u = Sum.inr k ∧ v = Sum.inr (k + 1)) ∨
      (∃ k : ℕ, u = Sum.inr k ∧ v = Sum.inl (2 * k))⟩ := rfl

@[simp, grind =] theorem shortcutRayDigraph_adj (u v : ℕ ⊕ ℕ) :
    shortcutRayDigraph.Adj u v ↔
      (∃ n : ℕ, u = Sum.inl n ∧ v = Sum.inl (n + 1)) ∨
      (∃ k : ℕ, u = Sum.inr k ∧ v = Sum.inr (k + 1)) ∨
      (∃ k : ℕ, u = Sum.inr k ∧ v = Sum.inl (2 * k)) := .rfl

private lemma arrowWalk_shortcutRayDigraph_inl {m : ℕ} {w : ℕ ⊕ ℕ}
    (p : ArrowWalk shortcutRayDigraph.AdjHom (Sum.inl m) w) :
    w = Sum.inl (m + ArrowWalk.length p) := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hxy := e.down; rw [ih] at hxy
    rcases hxy with ⟨n, h1, rfl⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · have hmn : m + ArrowWalk.length q = n := Sum.inl.inj h1
      change Sum.inl (n + 1) = Sum.inl (m + (ArrowWalk.length q + 1)); congr 1; omega
    · exact nomatch h1
    · exact nomatch h1

/-- Negative infinite witness (`busemann = ⊥`) on `ℕ ⊕ ℕ`: `Sum.inl` is an infinite directed
geodesic in `shortcutRayDigraph`, while `Sum.inr 0` has Busemann value `⊥`. -/
theorem busemann_shortcutRayDigraph_inr_zero :
    shortcutRayDigraph.IsInfiniteGeodesic Sum.inl ∧
      shortcutRayDigraph.busemann Sum.inl (Sum.inr 0) = ⊥ := by
  have hgeo : shortcutRayDigraph.IsInfiniteGeodesic Sum.inl :=
    isInfiniteGeodesic_of_le_edist (fun n ↦ Or.inl ⟨n, rfl, rfl⟩) fun m n hmn ↦ by
      rw [edist_def]; refine le_iInf fun p ↦ ?_
      have hend := Sum.inl.inj (arrowWalk_shortcutRayDigraph_inl p)
      exact_mod_cast (show n - m ≤ ArrowWalk.length p by omega)
  have hbot : shortcutRayDigraph.busemann Sum.inl (Sum.inr 0) = ⊥ := by
    refine le_antisymm ?_ bot_le
    have hupper : ∀ k : ℕ, shortcutRayDigraph.busemann Sum.inl (Sum.inr 0) ≤
        ((1 - (k : ℤ) : ℤ) : WithTop (WithBot ℤ)) := fun k ↦ by
      have hlow : shortcutRayDigraph.edist (Sum.inr 0) (Sum.inr k) ≤ (k : ℕ∞) := by
        simpa using edist_le_sub_of_forall_adj (D := shortcutRayDigraph) (γ := Sum.inr)
          (fun j ↦ Or.inr (Or.inl ⟨j, rfl, rfl⟩)) (Nat.zero_le k)
      have hdist : shortcutRayDigraph.edist (Sum.inr 0) (Sum.inl (2 * k)) ≤ ((k + 1 : ℕ) : ℕ∞) :=
        (shortcutRayDigraph.edist_triangle _ (Sum.inr k) _).trans <|
          (add_le_add hlow (edist_le_of_adj (D := shortcutRayDigraph)
            (Or.inr (Or.inr ⟨k, rfl, rfl⟩)))).trans_eq (by norm_cast)
      refine (shortcutRayDigraph.busemann_le_busemannTerm Sum.inl (Sum.inr 0) (2 * k)).trans ?_
      rw [busemannTerm_def]
      exact (busemannSubInt_le_iff.mpr (enatToBusemann_mono hdist)).trans_eq
        (by simp only [enatToBusemann_coe, busemannSubInt_coe]; congr 2; omega)
    cases hb : shortcutRayDigraph.busemann Sum.inl (Sum.inr 0) with
    | top => exact absurd (hb ▸ hupper 0) (not_le_of_gt (WithTop.coe_lt_top _))
    | coe y => cases y with
      | bot => rfl
      | coe m =>
        have hle : m ≤ 1 - ((Int.toNat (2 - m) : ℕ) : ℤ) :=
          WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp (hb ▸ hupper (Int.toNat (2 - m))))
        omega
  exact ⟨hgeo, hbot⟩

/-- The directed ray on `ℕ` augmented by a parallel length-2 detour `inl 0 → inr () → inl 2`. -/
def detourRayDigraph : Digraph (ℕ ⊕ Unit) where
  Adj u v :=
    (∃ n : ℕ, u = Sum.inl n ∧ v = Sum.inl (n + 1)) ∨
    (u = Sum.inl 0 ∧ v = Sum.inr ()) ∨ (u = Sum.inr () ∧ v = Sum.inl 2)

/-- Definitional unfolding of `Digraph.detourRayDigraph`. -/
lemma detourRayDigraph_def :
    detourRayDigraph = ⟨fun u v ↦ (∃ n : ℕ, u = Sum.inl n ∧ v = Sum.inl (n + 1)) ∨
      (u = Sum.inl 0 ∧ v = Sum.inr ()) ∨ (u = Sum.inr () ∧ v = Sum.inl 2)⟩ := rfl

@[simp, grind =] theorem detourRayDigraph_adj (u v : ℕ ⊕ Unit) :
    detourRayDigraph.Adj u v ↔
      (∃ n : ℕ, u = Sum.inl n ∧ v = Sum.inl (n + 1)) ∨
      (u = Sum.inl 0 ∧ v = Sum.inr ()) ∨ (u = Sum.inr () ∧ v = Sum.inl 2) := .rfl

/-- Separation witness on `ℕ ⊕ Unit`: `Sum.inl` is an infinite geodesic in `detourRayDigraph`,
but not a strict infinite geodesic. -/
theorem isInfiniteGeodesic_and_not_strict_detourRayDigraph :
    detourRayDigraph.IsInfiniteGeodesic Sum.inl ∧
      ¬ detourRayDigraph.IsStrictInfiniteGeodesic Sum.inl := by
  let φ : detourRayDigraph.Hom directedLineInt :=
    ⟨Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun _ ↦ (1 : ℤ)), by
      rintro u v (⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [directedLineInt_adj]⟩
  have hgeo : detourRayDigraph.IsInfiniteGeodesic Sum.inl :=
    isInfiniteGeodesic_of_le_edist (fun n ↦ Or.inl ⟨n, rfl, rfl⟩) fun m n hmn ↦ by
      have hline := isStrictBiInfiniteGeodesic_directedLineInt_id.1.edist_eq (Int.ofNat_le.mpr hmn)
      simpa [φ, show ((n : ℤ) - (m : ℤ)).toNat = n - m by omega] using
        hline.symm.le.trans (φ.edist_le (Sum.inl m) (Sum.inl n))
  refine ⟨hgeo, fun hstrict ↦ ?_⟩
  let p : ArrowWalk detourRayDigraph.AdjHom (Sum.inl 0) (Sum.inl 2) :=
    ((ArrowWalk.nil (Sum.inl 0)).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).cons
      ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have h1 := congrArg (fun l : List (ℕ ⊕ Unit) ↦ l[1]?) (hstrict.2 0 2 (by omega) p rfl)
  simp [p] at h1

end Witnesses

end Digraph
