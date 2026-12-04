/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.VertexSpan.Basic

/-!
# Multi-Agent Marches, Reversal, Extension, and Patience on Simple Graphs

Foundational theory for multi-agent graph marches on simple graphs `G : SimpleGraph V`:
weak walks, strict walks, marches, stages, orbits, minimum inter-agent distances, time reversal,
march extension, and patient (one-agent-at-a-time) marches.

## Main definitions

- `PaperLib.SimpleGraph.IsWeakWalk`, `PaperLib.SimpleGraph.IsStrictWalk`,
  `PaperLib.SimpleGraph.IsWeakMarch`, `PaperLib.SimpleGraph.marchStage`,
  `PaperLib.SimpleGraph.marchOrbit`, `PaperLib.SimpleGraph.pairEDistMin`,
  `PaperLib.SimpleGraph.marchEDistMin`, `PaperLib.SimpleGraph.IsCollisionFreeMarch`.
- `PaperLib.SimpleGraph.marchReverse`, `PaperLib.SimpleGraph.marchExtendWith`,
  `PaperLib.SimpleGraph.marchMatch`, `PaperLib.SimpleGraph.marchExtend`,
  `PaperLib.SimpleGraph.IsPatientMarch`.

## Main results

- `PaperLib.SimpleGraph.Connected.coe_pairDistMin_eq_pairEDistMin`,
  `PaperLib.SimpleGraph.isCollisionFreeMarch_iff_injective`,
  `PaperLib.SimpleGraph.IsCollisionFreeMarch.card_marchStage`,
  `PaperLib.SimpleGraph.IsCollisionFreeMarch.card_le`.
- `PaperLib.SimpleGraph.marchMatch_bijective`,
  `PaperLib.SimpleGraph.IsWeakMarch.marchReverse`,
  `PaperLib.SimpleGraph.IsCollisionFreeMarch.marchReverse`,
  `PaperLib.SimpleGraph.IsPatientMarch.marchReverse`,
  `PaperLib.SimpleGraph.IsWeakMarch.marchExtend`,
  `PaperLib.SimpleGraph.IsCollisionFreeMarch.marchExtend`,
  `PaperLib.SimpleGraph.IsPatientMarch.marchExtend`,
  `PaperLib.SimpleGraph.marchExtend_marchReverse_end`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- D. Kornhauser, G. L. Miller, and P. G. Spirakis, *Coordinating pebble motion on graphs, the
  diameter of permutation groups, and applications*, Proc. 25th FOCS (1984), 241–250,
  DOI `10.1109/sfcs.1984.715921`.
- R. M. Wilson, *Graph puzzles, homotopy, and the alternating group*, J. Combin. Theory Ser. B
  16 (1974), 86–96, DOI `10.1016/0095-8956(74)90098-7`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Weak Walks, Marches, Stages, Orbits, and Distances -/

section Marches

variable {V W : Type*}

/-- A weak `ℓ`-walk on `G` is a sequence `f : Fin (ℓ + 1) → V` such that consecutive vertices
are either equal or adjacent in `G`. -/
@[expose] def IsWeakWalk (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) : Prop :=
  ∀ t : Fin ℓ, G.AdjOrEq (f t.castSucc) (f t.succ)

theorem isWeakWalk_def (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) :
    IsWeakWalk G f = ∀ t : Fin ℓ, G.AdjOrEq (f t.castSucc) (f t.succ) := rfl

@[grind =] theorem isWeakWalk_iff (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) :
    IsWeakWalk G f ↔ ∀ t : Fin ℓ, G.AdjOrEq (f t.castSucc) (f t.succ) := Iff.rfl

/-- A strict `ℓ`-walk on `G` is a sequence `f : Fin (ℓ + 1) → V` whose consecutive vertices are
adjacent in `G`. -/
@[expose] def IsStrictWalk (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) : Prop :=
  ∀ t : Fin ℓ, G.Adj (f t.castSucc) (f t.succ)

theorem isStrictWalk_def (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) :
    IsStrictWalk G f = ∀ t : Fin ℓ, G.Adj (f t.castSucc) (f t.succ) := rfl

@[grind =] theorem isStrictWalk_iff (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) :
    IsStrictWalk G f ↔ ∀ t : Fin ℓ, G.Adj (f t.castSucc) (f t.succ) := Iff.rfl

/-- Every strict walk is a weak walk. -/
theorem IsStrictWalk.isWeakWalk {G : SimpleGraph V} {ℓ : ℕ} {f : Fin (ℓ + 1) → V}
    (hf : IsStrictWalk G f) : IsWeakWalk G f := fun t ↦ Or.inl (hf t)

/-- Monotonicity of `IsWeakWalk` under subgraph inclusion. -/
theorem IsWeakWalk.mono {G H : SimpleGraph V} (hGH : G ≤ H) {ℓ : ℕ} {f : Fin (ℓ + 1) → V}
    (hf : IsWeakWalk G f) : IsWeakWalk H f :=
  fun t ↦ (hf t).imp (fun h ↦ hGH h) id

/-- Transport of `IsWeakWalk` along a graph homomorphism. -/
theorem IsWeakWalk.map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →g H) {ℓ : ℕ}
    {f : Fin (ℓ + 1) → V} (hf : IsWeakWalk G f) : IsWeakWalk H (φ ∘ f) :=
  fun t ↦ (hf t).imp (fun h ↦ φ.map_adj h) (congrArg φ)

/-- A constant trajectory is a weak walk. -/
theorem isWeakWalk_const (G : SimpleGraph V) (ℓ : ℕ) (v : V) :
    IsWeakWalk G (fun _ : Fin (ℓ + 1) ↦ v) := fun _ ↦ Or.inr rfl

/-- Every `0`-step trajectory is a weak walk. -/
theorem isWeakWalk_zero (G : SimpleGraph V) (f : Fin 1 → V) : IsWeakWalk G f :=
  fun t ↦ t.elim0

/-- A weak `ℓ`-march of `p` agents on `G` is a family of `p` weak `ℓ`-walks. -/
@[expose] def IsWeakMarch (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) : Prop :=
  ∀ i : Fin p, IsWeakWalk G (F i)

theorem isWeakMarch_def (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    IsWeakMarch G F = ∀ i : Fin p, IsWeakWalk G (F i) := rfl

@[grind =] theorem isWeakMarch_iff (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) :
    IsWeakMarch G F ↔ ∀ i : Fin p, IsWeakWalk G (F i) := Iff.rfl

/-- Monotonicity of `IsWeakMarch` under subgraph inclusion. -/
theorem IsWeakMarch.mono {G H : SimpleGraph V} (hGH : G ≤ H) {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsWeakMarch G F) : IsWeakMarch H F :=
  fun i ↦ (hF i).mono hGH

/-- The `t`-th stage `F(t)` of a march `F`: the finite set of vertices occupied at time `t`. -/
noncomputable def marchStage {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V)
    (t : Fin (ℓ + 1)) : Finset V :=
  @Finset.image (Fin p) V (Classical.decEq V) (fun i ↦ F i t) Finset.univ

theorem marchStage_def {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) (t : Fin (ℓ + 1)) :
    marchStage F t =
      @Finset.image (Fin p) V (Classical.decEq V) (fun i ↦ F i t) Finset.univ := by rfl

@[simp, grind =] theorem mem_marchStage {p ℓ : ℕ} {F : Fin p → Fin (ℓ + 1) → V}
    {t : Fin (ℓ + 1)} {v : V} : v ∈ marchStage F t ↔ ∃ i : Fin p, F i t = v := by
  classical
  simp [marchStage_def]

/-- Coercion of `marchStage F t` to `Set V` is `Set.range (fun i ↦ F i t)`. -/
theorem coe_marchStage {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) (t : Fin (ℓ + 1)) :
    (marchStage F t : Set V) = Set.range (fun i ↦ F i t) := by
  ext v; simp

/-- The cardinality of `marchStage F t` is at most `p`. -/
theorem card_marchStage_le {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) (t : Fin (ℓ + 1)) :
    (marchStage F t).card ≤ p := by
  classical
  exact (Finset.card_image_le).trans_eq (Fintype.card_fin p)

/-- The orbit of a vertex `v` under a march `F`: all vertices visited by an agent starting at
`v` at stage `0`. -/
def marchOrbit {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) (v : V) : Set V :=
  {w : V | ∃ (s : Fin p) (t : Fin (ℓ + 1)), F s 0 = v ∧ F s t = w}

theorem marchOrbit_def {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) (v : V) :
    marchOrbit F v = {w : V | ∃ (s : Fin p) (t : Fin (ℓ + 1)), F s 0 = v ∧ F s t = w} := by rfl

@[simp, grind =] theorem mem_marchOrbit {p ℓ : ℕ} {F : Fin p → Fin (ℓ + 1) → V} {v w : V} :
    w ∈ marchOrbit F v ↔ ∃ (s : Fin p) (t : Fin (ℓ + 1)), F s 0 = v ∧ F s t = w := by rfl

/-- If `F · 0` is injective, the orbit of `F s 0` under `F` is `Set.range (F s)`. -/
theorem marchOrbit_eq_range_of_injective {p ℓ : ℕ} {F : Fin p → Fin (ℓ + 1) → V}
    (hinj : Function.Injective (fun i ↦ F i 0)) (s : Fin p) :
    marchOrbit F (F s 0) = Set.range (F s) := by
  ext w; simp only [mem_marchOrbit, Set.mem_range]
  exact ⟨fun ⟨s', t, hs', ht⟩ ↦ ⟨t, (hinj hs') ▸ ht⟩, fun ⟨t, ht⟩ ↦ ⟨s, t, rfl, ht⟩⟩

/-- Every vertex in `marchStage F 0` belongs to its own orbit. -/
theorem self_mem_marchOrbit {p ℓ : ℕ} {F : Fin p → Fin (ℓ + 1) → V} {v : V}
    (hv : v ∈ marchStage F 0) : v ∈ marchOrbit F v := by
  obtain ⟨s, hs⟩ := mem_marchStage.mp hv
  exact ⟨s, 0, hs, hs⟩

/-- Extended minimum graph distance in `G` between two vertex maps `f, g : W → V`. -/
noncomputable def pairEDistMin (G : SimpleGraph V) {W : Type*} (f g : W → V) : ℕ∞ :=
  ⨅ w : W, G.edist (f w) (g w)

theorem pairEDistMin_def (G : SimpleGraph V) {W : Type*} (f g : W → V) :
    pairEDistMin G f g = ⨅ w : W, G.edist (f w) (g w) := by rfl

/-- `pairEDistMin G f g` is at most `G.edist (f w) (g w)` for every `w`. -/
theorem pairEDistMin_le (G : SimpleGraph V) {W : Type*} (f g : W → V) (w : W) :
    pairEDistMin G f g ≤ G.edist (f w) (g w) := iInf_le _ w

/-- Lower-bound characterization of `pairEDistMin`. -/
theorem le_pairEDistMin_iff (G : SimpleGraph V) {W : Type*} (f g : W → V) {d : ℕ∞} :
    d ≤ pairEDistMin G f g ↔ ∀ w : W, d ≤ G.edist (f w) (g w) := le_iInf_iff

/-- Symmetry of `pairEDistMin`. -/
theorem pairEDistMin_comm (G : SimpleGraph V) {W : Type*} (f g : W → V) :
    pairEDistMin G f g = pairEDistMin G g f := by
  simp only [pairEDistMin_def, G.edist_comm]

/-- On a connected graph with nonempty index type `W`, `pairEDistMin` is the cast of
`pairDistMin`. -/
theorem Connected.coe_pairDistMin_eq_pairEDistMin {G : SimpleGraph V} (hG : G.Connected)
    {W : Type*} [Nonempty W] (f g : W → V) :
    (G.pairDistMin f g : ℕ∞) = pairEDistMin G f g := by
  obtain ⟨w₀, hw₀⟩ := G.exists_dist_eq_pairDistMin f g
  refine le_antisymm (le_iInf fun w ↦ ?_) ?_
  · rw [← (hG (f w) (g w)).coe_dist_eq_edist, Nat.cast_le]
    exact G.pairDistMin_le f g w
  · calc pairEDistMin G f g ≤ G.edist (f w₀) (g w₀) := pairEDistMin_le G f g w₀
      _ = G.dist (f w₀) (g w₀) := ((hG (f w₀) (g w₀)).coe_dist_eq_edist).symm
      _ = G.pairDistMin f g := by rw [hw₀]

/-- `1 ≤ pairEDistMin G f g` holds iff `f` and `g` never coincide. -/
theorem one_le_pairEDistMin_iff (G : SimpleGraph V) {W : Type*} (f g : W → V) :
    1 ≤ pairEDistMin G f g ↔ ∀ w : W, f w ≠ g w := by
  rw [le_pairEDistMin_iff]
  simp only [Order.one_le_iff_ne_zero, ne_eq, edist_eq_zero_iff]

/-- Minimum pairwise graph distance `m_G(F)` of a march `F` (`⊤` when `p ≤ 1`). -/
noncomputable def marchEDistMin (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) : ℕ∞ :=
  ⨅ (i : Fin p) (j : Fin p) (_ : i ≠ j), pairEDistMin G (F i) (F j)

theorem marchEDistMin_def (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    marchEDistMin G F =
      ⨅ (i : Fin p) (j : Fin p) (_ : i ≠ j), pairEDistMin G (F i) (F j) := by rfl

/-- For at most one agent (`p ≤ 1`), `marchEDistMin` equals `⊤` (`∞`). -/
theorem marchEDistMin_eq_top_of_le_one (G : SimpleGraph V) {p ℓ : ℕ} (hp : p ≤ 1)
    (F : Fin p → Fin (ℓ + 1) → V) : marchEDistMin G F = ⊤ := by
  rw [marchEDistMin_def, iInf_eq_top]; intro i
  rw [iInf_eq_top]; intro j
  rw [iInf_eq_top]; intro hij
  exact absurd (Fin.ext (by omega) : i = j) hij

/-- Upper bound on `marchEDistMin` from any pair of distinct agents at any stage. -/
theorem marchEDistMin_le (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V)
    {i j : Fin p} (hij : i ≠ j) (t : Fin (ℓ + 1)) :
    marchEDistMin G F ≤ G.edist (F i t) (F j t) :=
  (iInf₂_le i j).trans ((iInf_le _ hij).trans (pairEDistMin_le G (F i) (F j) t))

/-- Lower-bound characterization of `marchEDistMin`. -/
theorem le_marchEDistMin_iff (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V)
    {d : ℕ∞} :
    d ≤ marchEDistMin G F ↔ ∀ ⦃i j : Fin p⦄, i ≠ j → ∀ t : Fin (ℓ + 1),
      d ≤ G.edist (F i t) (F j t) := by
  simp only [marchEDistMin_def, le_iInf_iff, le_pairEDistMin_iff]

/-- `1 ≤ marchEDistMin G F` holds iff at every stage `t`, all agents occupy distinct vertices. -/
theorem one_le_marchEDistMin_iff (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    1 ≤ marchEDistMin G F ↔ ∀ t : Fin (ℓ + 1), Function.Injective (fun i ↦ F i t) := by
  rw [le_marchEDistMin_iff]
  simp only [Order.one_le_iff_ne_zero, ne_eq, edist_eq_zero_iff]
  exact ⟨fun h t i j hij ↦ by_contra fun hne ↦ h hne t hij,
    fun h i j hij t hEq ↦ hij (h t hEq)⟩

/-- A weak march `F` is collision-free if `1 ≤ marchEDistMin G F`. -/
@[expose] def IsCollisionFreeMarch (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) : Prop :=
  IsWeakMarch G F ∧ 1 ≤ marchEDistMin G F

theorem isCollisionFreeMarch_def (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    IsCollisionFreeMarch G F = (IsWeakMarch G F ∧ 1 ≤ marchEDistMin G F) := rfl

/-- Characterization of `IsCollisionFreeMarch` via stagewise injectivity. -/
@[simp, grind =] theorem isCollisionFreeMarch_iff_injective (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) :
    IsCollisionFreeMarch G F ↔
      IsWeakMarch G F ∧ ∀ t : Fin (ℓ + 1), Function.Injective (fun i ↦ F i t) := by
  rw [isCollisionFreeMarch_def, one_le_marchEDistMin_iff]

/-- Every stage of a collision-free march has exact cardinality `p`. -/
theorem IsCollisionFreeMarch.card_marchStage {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsCollisionFreeMarch G F) (t : Fin (ℓ + 1)) :
    (marchStage F t).card = p := by
  classical
  have hinj := (isCollisionFreeMarch_iff_injective G F).mp hF |>.2 t
  rw [marchStage_def, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- A collision-free march on a finite graph has at most `Fintype.card V` agents. -/
theorem IsCollisionFreeMarch.card_le [Fintype V] {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsCollisionFreeMarch G F) :
    p ≤ Fintype.card V := by
  have h0 := hF.card_marchStage 0
  have hle : (marchStage F 0).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Monotonicity of `IsCollisionFreeMarch` under subgraph inclusion. -/
theorem IsCollisionFreeMarch.mono {G H : SimpleGraph V} (hGH : G ≤ H) {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsCollisionFreeMarch G F) :
    IsCollisionFreeMarch H F := by
  rw [isCollisionFreeMarch_iff_injective] at hF ⊢
  exact ⟨hF.1.mono hGH, hF.2⟩

end Marches

/-! ### 2. Reversal, Extension, and Patient Marches -/

section ReverseExtendPatient

variable {V : Type*}

/-- Time reversal `F⁻¹` of a march `F` of length `ℓ`: `F⁻¹ i t = F i (ℓ - t)`. -/
def marchReverse {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    Fin p → Fin (ℓ + 1) → V :=
  fun i t ↦ F i t.rev

theorem marchReverse_def {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    marchReverse F = fun i t ↦ F i t.rev := by rfl

@[simp, grind =] theorem marchReverse_apply {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V)
    (i : Fin p) (t : Fin (ℓ + 1)) : marchReverse F i t = F i t.rev := by rfl

@[simp] theorem marchReverse_marchReverse {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    marchReverse (marchReverse F) = F := by
  ext i t; simp

/-- Stage `t` of `marchReverse F` equals stage `t.rev` of `F`. -/
theorem marchStage_marchReverse {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) (t : Fin (ℓ + 1)) :
    marchStage (marchReverse F) t = marchStage F t.rev := by rfl

private lemma rev_castSucc_succ_pair {ℓ : ℕ} (t : Fin ℓ) :
    let u : Fin ℓ := ⟨ℓ - 1 - t.val, by omega⟩
    (t.castSucc.rev = u.succ) ∧ (t.succ.rev = u.castSucc) := by
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp <;> omega

/-- Reversal preserves weak marches. -/
theorem IsWeakMarch.marchReverse {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsWeakMarch G F) :
    IsWeakMarch G (PaperLib.SimpleGraph.marchReverse F) := by
  intro i t
  obtain ⟨h1, h2⟩ := rev_castSucc_succ_pair t
  simp only [marchReverse_apply, h1, h2]
  exact adjOrEq_symm (hF i ⟨ℓ - 1 - t.val, by omega⟩)

/-- Reversal preserves `marchEDistMin`. -/
@[simp] theorem marchEDistMin_marchReverse (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) :
    marchEDistMin G (marchReverse F) = marchEDistMin G F := by
  refine le_antisymm ?_ ?_ <;> rw [le_marchEDistMin_iff] <;> intro i j hij t
  · simpa using marchEDistMin_le G (marchReverse F) hij t.rev
  · exact marchEDistMin_le G F hij t.rev

/-- Reversal preserves collision-free marches. -/
theorem IsCollisionFreeMarch.marchReverse {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsCollisionFreeMarch G F) :
    IsCollisionFreeMarch G (PaperLib.SimpleGraph.marchReverse F) :=
  ⟨hF.1.marchReverse, by simpa using hF.2⟩

/-- Extension of `F₁` by `F₂` along an explicit agent matching `σ : Fin p → Fin p`. -/
def marchExtendWith {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V) (σ : Fin p → Fin p) :
    Fin p → Fin (ℓ₁ + ℓ₂ + 1) → V :=
  fun s t ↦ if h : t.val ≤ ℓ₁ then F₁ s ⟨t.val, Nat.lt_succ_of_le h⟩
    else F₂ (σ s) ⟨t.val - ℓ₁, by omega⟩

theorem marchExtendWith_apply_le {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V) (σ : Fin p → Fin p) (s : Fin p)
    {t : Fin (ℓ₁ + ℓ₂ + 1)} (ht : t.val ≤ ℓ₁) :
    marchExtendWith F₁ F₂ σ s t = F₁ s ⟨t.val, Nat.lt_succ_of_le ht⟩ := by
  simp only [marchExtendWith, ht, ↓reduceDIte]

theorem marchExtendWith_apply_ge {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V) (σ : Fin p → Fin p)
    (hmatch : ∀ s : Fin p, F₁ s (Fin.last ℓ₁) = F₂ (σ s) 0) (s : Fin p)
    {t : Fin (ℓ₁ + ℓ₂ + 1)} (ht : ℓ₁ ≤ t.val) :
    marchExtendWith F₁ F₂ σ s t = F₂ (σ s) ⟨t.val - ℓ₁, by omega⟩ := by
  by_cases hle : t.val ≤ ℓ₁
  · have hEq : t.val = ℓ₁ := Nat.le_antisymm hle ht
    rw [marchExtendWith_apply_le _ _ _ _ hle]
    have h1 : (⟨t.val, Nat.lt_succ_of_le hle⟩ : Fin (ℓ₁ + 1)) = Fin.last ℓ₁ := Fin.ext hEq
    have h2 : (⟨t.val - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) = 0 := by
      simp only [Fin.ext_iff, Fin.val_zero]; omega
    rw [h1, h2]
    exact hmatch s
  · simp only [marchExtendWith, hle, ↓reduceDIte]

/-- Matching permutation `Fin p → Fin p` aligning `F₁ · (Fin.last ℓ₁)` with `F₂ · 0`. -/
noncomputable def marchMatch {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V)
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0) : Fin p → Fin p :=
  fun s ↦ Classical.choose (mem_marchStage.mp (heq ▸ mem_marchStage.mpr ⟨s, rfl⟩))

theorem marchMatch_spec {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V)
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0) (s : Fin p) :
    F₂ (marchMatch F₁ F₂ heq s) 0 = F₁ s (Fin.last ℓ₁) :=
  Classical.choose_spec (mem_marchStage.mp (heq ▸ mem_marchStage.mpr ⟨s, rfl⟩))

/-- When `F₁` is injective at its end stage and `F₂` at stage `0`, `marchMatch` is bijective. -/
theorem marchMatch_bijective {p ℓ₁ ℓ₂ : ℕ} {F₁ : Fin p → Fin (ℓ₁ + 1) → V}
    {F₂ : Fin p → Fin (ℓ₂ + 1) → V} (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0)
    (h1 : Function.Injective (fun s ↦ F₁ s (Fin.last ℓ₁))) :
    Function.Bijective (marchMatch F₁ F₂ heq) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, rfl⟩
  apply h1; dsimp only
  rw [← marchMatch_spec F₁ F₂ heq a, ← marchMatch_spec F₁ F₂ heq b, hab]

/-- Extension `F₂ F₁` of a march `F₁` by `F₂` when `F₁(ℓ₁) = F₂(0)`. -/
noncomputable def marchExtend {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V)
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0) :
    Fin p → Fin (ℓ₁ + ℓ₂ + 1) → V :=
  marchExtendWith F₁ F₂ (marchMatch F₁ F₂ heq)

theorem marchExtend_def {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V)
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0) :
    marchExtend F₁ F₂ heq = marchExtendWith F₁ F₂ (marchMatch F₁ F₂ heq) := by rfl

theorem marchExtend_apply_le {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V)
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0) (s : Fin p)
    {t : Fin (ℓ₁ + ℓ₂ + 1)} (ht : t.val ≤ ℓ₁) :
    marchExtend F₁ F₂ heq s t = F₁ s ⟨t.val, Nat.lt_succ_of_le ht⟩ :=
  marchExtendWith_apply_le _ _ _ s ht

theorem marchExtend_apply_ge {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V)
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0) (s : Fin p)
    {t : Fin (ℓ₁ + ℓ₂ + 1)} (ht : ℓ₁ ≤ t.val) :
    marchExtend F₁ F₂ heq s t = F₂ (marchMatch F₁ F₂ heq s) ⟨t.val - ℓ₁, by omega⟩ :=
  marchExtendWith_apply_ge _ _ _ (fun k ↦ (marchMatch_spec F₁ F₂ heq k).symm) s ht

/-- Extension along a matching preserves weak marches. -/
theorem IsWeakMarch.marchExtendWith {G : SimpleGraph V} {p ℓ₁ ℓ₂ : ℕ}
    {F₁ : Fin p → Fin (ℓ₁ + 1) → V} {F₂ : Fin p → Fin (ℓ₂ + 1) → V} {σ : Fin p → Fin p}
    (h1 : IsWeakMarch G F₁) (h2 : IsWeakMarch G F₂)
    (hmatch : ∀ s : Fin p, F₁ s (Fin.last ℓ₁) = F₂ (σ s) 0) :
    IsWeakMarch G (PaperLib.SimpleGraph.marchExtendWith F₁ F₂ σ) := by
  intro s t
  by_cases ht : t.val < ℓ₁
  · have hle1 : t.castSucc.val ≤ ℓ₁ := by simp; omega
    have hle2 : t.succ.val ≤ ℓ₁ := by simp; omega
    rw [marchExtendWith_apply_le _ _ _ _ hle1, marchExtendWith_apply_le _ _ _ _ hle2]
    exact h1 s ⟨t.val, ht⟩
  · have hge1 : ℓ₁ ≤ t.castSucc.val := by simp; omega
    have hge2 : ℓ₁ ≤ t.succ.val := by simp; omega
    rw [marchExtendWith_apply_ge _ _ _ hmatch _ hge1,
      marchExtendWith_apply_ge _ _ _ hmatch _ hge2]
    have ht2 : t.val - ℓ₁ < ℓ₂ := by omega
    have hstep := h2 (σ s) ⟨t.val - ℓ₁, ht2⟩
    have hidx1 : (⟨t.castSucc.val - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) =
        (⟨t.val - ℓ₁, ht2⟩ : Fin ℓ₂).castSucc := by ext; simp
    have hidx2 : (⟨t.succ.val - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) =
        (⟨t.val - ℓ₁, ht2⟩ : Fin ℓ₂).succ := by ext; simp; omega
    rwa [hidx1, hidx2]

/-- Extension preserves weak marches. -/
theorem IsWeakMarch.marchExtend {G : SimpleGraph V} {p ℓ₁ ℓ₂ : ℕ}
    {F₁ : Fin p → Fin (ℓ₁ + 1) → V} {F₂ : Fin p → Fin (ℓ₂ + 1) → V}
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0)
    (h1 : IsWeakMarch G F₁) (h2 : IsWeakMarch G F₂) :
    IsWeakMarch G (PaperLib.SimpleGraph.marchExtend F₁ F₂ heq) :=
  h1.marchExtendWith h2 (fun s ↦ (marchMatch_spec F₁ F₂ heq s).symm)

/-- Extension along an injective matching preserves collision-free marches. -/
theorem IsCollisionFreeMarch.marchExtendWith {G : SimpleGraph V} {p ℓ₁ ℓ₂ : ℕ}
    {F₁ : Fin p → Fin (ℓ₁ + 1) → V} {F₂ : Fin p → Fin (ℓ₂ + 1) → V} {σ : Fin p → Fin p}
    (h1 : IsCollisionFreeMarch G F₁) (h2 : IsCollisionFreeMarch G F₂)
    (hσ : Function.Injective σ)
    (hmatch : ∀ s : Fin p, F₁ s (Fin.last ℓ₁) = F₂ (σ s) 0) :
    IsCollisionFreeMarch G (PaperLib.SimpleGraph.marchExtendWith F₁ F₂ σ) := by
  rw [isCollisionFreeMarch_iff_injective] at h1 h2 ⊢
  refine ⟨h1.1.marchExtendWith h2.1 hmatch, fun t a b hab ↦ ?_⟩
  dsimp only at hab
  by_cases ht : t.val ≤ ℓ₁
  · rw [marchExtendWith_apply_le _ _ _ _ ht, marchExtendWith_apply_le _ _ _ _ ht] at hab
    exact h1.2 _ hab
  · have hge : ℓ₁ ≤ t.val := by omega
    rw [marchExtendWith_apply_ge _ _ _ hmatch _ hge,
      marchExtendWith_apply_ge _ _ _ hmatch _ hge] at hab
    exact hσ (h2.2 _ hab)

/-- Extension preserves collision-free marches. -/
theorem IsCollisionFreeMarch.marchExtend {G : SimpleGraph V} {p ℓ₁ ℓ₂ : ℕ}
    {F₁ : Fin p → Fin (ℓ₁ + 1) → V} {F₂ : Fin p → Fin (ℓ₂ + 1) → V}
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0)
    (h1 : IsCollisionFreeMarch G F₁) (h2 : IsCollisionFreeMarch G F₂) :
    IsCollisionFreeMarch G (PaperLib.SimpleGraph.marchExtend F₁ F₂ heq) :=
  h1.marchExtendWith h2 (marchMatch_bijective heq
    ((isCollisionFreeMarch_iff_injective G F₁).mp h1 |>.2 _)).injective
    (fun s ↦ (marchMatch_spec F₁ F₂ heq s).symm)

/-- The end stage of `marchExtend F₁ F₂ heq` equals the end stage of `F₂` when `F₁` is
collision-free. -/
theorem marchStage_marchExtend_last {G : SimpleGraph V} {p ℓ₁ ℓ₂ : ℕ}
    {F₁ : Fin p → Fin (ℓ₁ + 1) → V} {F₂ : Fin p → Fin (ℓ₂ + 1) → V}
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0)
    (h1 : IsCollisionFreeMarch G F₁) :
    marchStage (marchExtend F₁ F₂ heq) (Fin.last (ℓ₁ + ℓ₂)) =
      marchStage F₂ (Fin.last ℓ₂) := by
  have hbij := marchMatch_bijective heq
    ((isCollisionFreeMarch_iff_injective G F₁).mp h1 |>.2 _)
  ext v; simp only [mem_marchStage]
  constructor
  · rintro ⟨s, hs⟩
    rw [marchExtend_apply_ge _ _ _ _ (by simp)] at hs
    refine ⟨marchMatch F₁ F₂ heq s, ?_⟩
    simpa [Fin.last] using hs
  · rintro ⟨k, hk⟩
    obtain ⟨s, rfl⟩ := hbij.surjective k
    refine ⟨s, ?_⟩
    rw [marchExtend_apply_ge _ _ _ _ (by simp)]
    simpa [Fin.last] using hk

/-- Every vertex in `marchOrbit F₁ v` stays in `marchOrbit (marchExtend F₁ F₂ heq) v`. -/
theorem marchOrbit_subset_marchExtend_left {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V)
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0) (v : V) :
    marchOrbit F₁ v ⊆ marchOrbit (marchExtend F₁ F₂ heq) v := by
  rintro w ⟨s, t, hs0, hst⟩
  refine ⟨s, ⟨t.val, by omega⟩, ?_, ?_⟩
  · rw [marchExtend_apply_le _ _ _ _ (by simp)]; exact hs0
  · rw [marchExtend_apply_le _ _ _ _ (by dsimp; omega)]; exact hst

/-- A vertex `w` in the orbit of `F₁ s (Fin.last ℓ₁)` under `F₂` lies in the orbit of
`F₁ s 0` under `marchExtend F₁ F₂ heq`. -/
theorem marchOrbit_marchExtend_of_end {p ℓ₁ ℓ₂ : ℕ} (F₁ : Fin p → Fin (ℓ₁ + 1) → V)
    (F₂ : Fin p → Fin (ℓ₂ + 1) → V)
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0)
    (h2inj : Function.Injective (fun k ↦ F₂ k 0)) (s : Fin p) {w : V}
    (hw : w ∈ marchOrbit F₂ (F₁ s (Fin.last ℓ₁))) :
    w ∈ marchOrbit (marchExtend F₁ F₂ heq) (F₁ s 0) := by
  obtain ⟨k, t, hk0, hkt⟩ := hw
  have hk_eq : k = marchMatch F₁ F₂ heq s :=
    h2inj (hk0.trans (marchMatch_spec F₁ F₂ heq s).symm)
  refine ⟨s, ⟨ℓ₁ + t.val, by omega⟩, ?_, ?_⟩
  · rw [marchExtend_apply_le _ _ _ _ (by simp)]; rfl
  · rw [marchExtend_apply_ge _ _ _ _ (by dsimp; omega)]
    simpa [hk_eq] using hkt

/-- In a collision-free march `F`, extending `F` with `marchReverse F` returns every agent to
its exact starting vertex. -/
theorem marchExtend_marchReverse_end {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsCollisionFreeMarch G F) :
    let heq : marchStage F (Fin.last ℓ) = marchStage (marchReverse F) 0 := by
      rw [marchStage_marchReverse, Fin.rev_zero]
    ∀ s : Fin p,
      marchExtend F (marchReverse F) heq s (Fin.last (ℓ + ℓ)) = F s 0 := by
  intro heq s
  have hinj := (isCollisionFreeMarch_iff_injective G F).mp hF |>.2 (Fin.last ℓ)
  have hm : marchMatch F (marchReverse F) heq s = s := by
    apply hinj
    simpa [marchReverse_apply, Fin.rev_zero] using marchMatch_spec F (marchReverse F) heq s
  rw [marchExtend_apply_ge _ _ _ _ (by simp), hm, marchReverse_apply]
  have hrev : (⟨(Fin.last (ℓ + ℓ)).val - ℓ, by omega⟩ : Fin (ℓ + 1)).rev = 0 := by
    ext; simp [Fin.rev]
  rw [hrev]

/-- A weak `ℓ`-march `F` is patient if at each step `t`, exactly one agent moves along an edge
of `G` while all other agents stay put. -/
@[expose] def IsPatientMarch (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) : Prop :=
  ∀ t : Fin ℓ, ∃ i : Fin p,
    G.Adj (F i t.castSucc) (F i t.succ) ∧ ∀ j : Fin p, j ≠ i → F j t.castSucc = F j t.succ

theorem isPatientMarch_def (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    IsPatientMarch G F =
      ∀ t : Fin ℓ, ∃ i : Fin p,
        G.Adj (F i t.castSucc) (F i t.succ) ∧ ∀ j : Fin p, j ≠ i → F j t.castSucc = F j t.succ :=
  rfl

@[grind =] theorem isPatientMarch_iff (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) :
    IsPatientMarch G F ↔
      ∀ t : Fin ℓ, ∃ i : Fin p,
        G.Adj (F i t.castSucc) (F i t.succ) ∧ ∀ j : Fin p, j ≠ i → F j t.castSucc = F j t.succ :=
  Iff.rfl

/-- Every patient march is a weak march. -/
theorem IsPatientMarch.isWeakMarch {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsPatientMarch G F) : IsWeakMarch G F := by
  intro i t
  obtain ⟨k, hadj, hstay⟩ := hF t
  by_cases hik : i = k
  · subst hik; exact Or.inl hadj
  · exact Or.inr (hstay i hik)

/-- A `1`-agent patient march is a strict walk. -/
theorem IsPatientMarch.isStrictWalk_of_one {G : SimpleGraph V} {ℓ : ℕ}
    {F : Fin 1 → Fin (ℓ + 1) → V} (hF : IsPatientMarch G F) : IsStrictWalk G (F 0) := by
  intro t
  obtain ⟨i, hadj, _⟩ := hF t
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact hadj

/-- Monotonicity of `IsPatientMarch` under subgraph inclusion. -/
theorem IsPatientMarch.mono {G H : SimpleGraph V} (hGH : G ≤ H) {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsPatientMarch G F) : IsPatientMarch H F := by
  intro t
  obtain ⟨i, hadj, hstay⟩ := hF t
  exact ⟨i, hGH hadj, hstay⟩

/-- Reversal preserves patient marches. -/
theorem IsPatientMarch.marchReverse {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsPatientMarch G F) :
    IsPatientMarch G (PaperLib.SimpleGraph.marchReverse F) := by
  intro t
  obtain ⟨h1, h2⟩ := rev_castSucc_succ_pair t
  obtain ⟨i, hadj, hstay⟩ := hF ⟨ℓ - 1 - t.val, by omega⟩
  refine ⟨i, ?_, fun j hj ↦ ?_⟩ <;> simp only [marchReverse_apply, h1, h2]
  · exact hadj.symm
  · exact (hstay j hj).symm

/-- Extension along a matching preserves patient marches. -/
theorem IsPatientMarch.marchExtendWith {G : SimpleGraph V} {p ℓ₁ ℓ₂ : ℕ}
    {F₁ : Fin p → Fin (ℓ₁ + 1) → V} {F₂ : Fin p → Fin (ℓ₂ + 1) → V} {σ : Fin p → Fin p}
    (h1 : IsPatientMarch G F₁) (h2 : IsPatientMarch G F₂)
    (hσ : Function.Bijective σ)
    (hmatch : ∀ s : Fin p, F₁ s (Fin.last ℓ₁) = F₂ (σ s) 0) :
    IsPatientMarch G (PaperLib.SimpleGraph.marchExtendWith F₁ F₂ σ) := by
  intro t
  by_cases ht : t.val < ℓ₁
  · have hle1 : t.castSucc.val ≤ ℓ₁ := by simp; omega
    have hle2 : t.succ.val ≤ ℓ₁ := by simp; omega
    obtain ⟨i, hadj, hstay⟩ := h1 ⟨t.val, ht⟩
    refine ⟨i, ?_, fun j hj ↦ ?_⟩ <;>
      rw [marchExtendWith_apply_le _ _ _ _ hle1, marchExtendWith_apply_le _ _ _ _ hle2]
    · exact hadj
    · exact hstay j hj
  · have hge1 : ℓ₁ ≤ t.castSucc.val := by simp; omega
    have hge2 : ℓ₁ ≤ t.succ.val := by simp; omega
    obtain ⟨k, hadj, hstay⟩ := h2 ⟨t.val - ℓ₁, by omega⟩
    obtain ⟨i, rfl⟩ := hσ.surjective k
    have ht2 : t.val - ℓ₁ < ℓ₂ := by omega
    have hidx1 : (⟨t.castSucc.val - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) =
        (⟨t.val - ℓ₁, ht2⟩ : Fin ℓ₂).castSucc := by ext; simp
    have hidx2 : (⟨t.succ.val - ℓ₁, by omega⟩ : Fin (ℓ₂ + 1)) =
        (⟨t.val - ℓ₁, ht2⟩ : Fin ℓ₂).succ := by ext; simp; omega
    refine ⟨i, ?_, fun j hj ↦ ?_⟩ <;>
      rw [marchExtendWith_apply_ge _ _ _ hmatch _ hge1,
        marchExtendWith_apply_ge _ _ _ hmatch _ hge2, hidx1, hidx2]
    · exact hadj
    · exact hstay (σ j) (fun hEq ↦ hj (hσ.injective hEq))

/-- Extension preserves patient marches when `F₁` is collision-free at its final stage. -/
theorem IsPatientMarch.marchExtend {G : SimpleGraph V} {p ℓ₁ ℓ₂ : ℕ}
    {F₁ : Fin p → Fin (ℓ₁ + 1) → V} {F₂ : Fin p → Fin (ℓ₂ + 1) → V}
    (heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0)
    (h1 : IsPatientMarch G F₁) (h2 : IsPatientMarch G F₂)
    (h1inj : Function.Injective (fun s ↦ F₁ s (Fin.last ℓ₁))) :
    IsPatientMarch G (PaperLib.SimpleGraph.marchExtend F₁ F₂ heq) :=
  h1.marchExtendWith h2 (marchMatch_bijective heq h1inj)
    (fun s ↦ (marchMatch_spec F₁ F₂ heq s).symm)

/-- At each step of a patient march, at most one agent changes position. -/
theorem IsPatientMarch.eq_of_move {G : SimpleGraph V} {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsPatientMarch G F) {t : Fin ℓ} {i k : Fin p}
    (hi : F i t.castSucc ≠ F i t.succ) (hk : F k t.castSucc ≠ F k t.succ) : i = k := by
  obtain ⟨m, _, hstay⟩ := hF t
  have him : i = m := by_contra fun hne ↦ hi (hstay i hne)
  have hkm : k = m := by_contra fun hne ↦ hk (hstay k hne)
  exact him.trans hkm.symm

end ReverseExtendPatient

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: a `2`-agent patient
collision-free `1`-march on `K₃` with `marchEDistMin = 1`. -/
private theorem patientMarch_top_fin_three_witness :
    let F : Fin 2 → Fin 2 → Fin 3 := ![ ![0, 2], ![1, 1] ]
    IsPatientMarch (⊤ : SimpleGraph (Fin 3)) F ∧
      IsCollisionFreeMarch (⊤ : SimpleGraph (Fin 3)) F ∧
      marchEDistMin (⊤ : SimpleGraph (Fin 3)) F = 1 := by
  intro F
  have hpat : IsPatientMarch (⊤ : SimpleGraph (Fin 3)) F := fun t ↦ by
    fin_cases t
    exact ⟨0, by decide, fun j hj ↦ by fin_cases j <;> simp_all [F]⟩
  have hinj : ∀ t : Fin 2, Function.Injective (fun i ↦ F i t) := fun t a b hab ↦ by
    fin_cases t <;> fin_cases a <;> fin_cases b <;> simp_all [F]
  have hcf : IsCollisionFreeMarch (⊤ : SimpleGraph (Fin 3)) F :=
    (isCollisionFreeMarch_iff_injective _ F).mpr ⟨hpat.isWeakMarch, hinj⟩
  have hdist : marchEDistMin (⊤ : SimpleGraph (Fin 3)) F = 1 := by
    refine le_antisymm ?_ hcf.2
    calc marchEDistMin (⊤ : SimpleGraph (Fin 3)) F
        ≤ (⊤ : SimpleGraph (Fin 3)).edist (F 0 0) (F 1 0) :=
          marchEDistMin_le (⊤ : SimpleGraph (Fin 3)) F (by decide : (0 : Fin 2) ≠ 1) 0
      _ = 1 := edist_eq_one_iff_adj.mpr (by decide)
  exact ⟨hpat, hcf, hdist⟩

/-- Negative sharpness witness on `K₃`: simultaneous movement of two agents along edges is a
collision-free weak march but fails patience. -/
private theorem not_isPatientMarch_simul_top_fin_three_witness :
    let F : Fin 2 → Fin 2 → Fin 3 := ![ ![0, 1], ![1, 2] ]
    IsCollisionFreeMarch (⊤ : SimpleGraph (Fin 3)) F ∧
      ¬ IsPatientMarch (⊤ : SimpleGraph (Fin 3)) F := by
  intro F
  have hw : IsWeakMarch (⊤ : SimpleGraph (Fin 3)) F := fun i t ↦ by
    fin_cases i <;> fin_cases t <;> exact Or.inl (by decide)
  have hinj : ∀ t : Fin 2, Function.Injective (fun i ↦ F i t) := fun t a b hab ↦ by
    fin_cases t <;> fin_cases a <;> fin_cases b <;> simp_all [F]
  refine ⟨(isCollisionFreeMarch_iff_injective _ F).mpr ⟨hw, hinj⟩, fun hpat ↦ ?_⟩
  obtain ⟨i, -, hstay⟩ := hpat 0
  fin_cases i
  · exact absurd (hstay 1 (by decide)) (by decide)
  · exact absurd (hstay 0 (by decide)) (by decide)

end Witnesses

end PaperLib.SimpleGraph
