module

public import PaperLib.Combinatorics.CoarseWiring.Basic
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SimpleGraph.HatGuessing
public import PaperLib.InformationTheory.LocallyRepairableCode.BlockLocality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Storage Codes on Graphs: Definitions, Parity Codes, and Locality

This module defines storage codes on simple graphs over arbitrary fields, code rates, binary
storage codes with parity repair functions, the bridge from bounded vertex degree
(`SimpleGraph.HasMaxDegreeLE`) to coordinate repair locality (`TauCeti.HasLocality`), and binary
storage capacities `PaperLib.SimpleGraph.binaryStorageCapacity` and
`PaperLib.SimpleGraph.nonIsolatedBinaryStorageCapacity` (using `SimpleGraph.HasNoIsolatedVertices`).

## Main definitions

- `PaperLib.SimpleGraph.storageCode`: the set of vertex assignments `c : V → F` recoverable at
  every vertex `v` via `f v (fun u : G.neighborSet v ↦ c u.1) = c v`.
- `PaperLib.InformationTheory.graphCodeRate`: base-`q` logarithmic rate
  `Real.logb (Fintype.card F) (Nat.card C) / Fintype.card V` for `C : Set (V → F)`.
- `PaperLib.LinearCode.codeRate`: linear dimension rate
  `(Module.finrank F C : ℝ) / Fintype.card V` for `C : TauCeti.LinearCode F V`.
- `PaperLib.SimpleGraph.binaryStorageCode`: the binary linear code
  `{c : V → ZMod 2 | ∀ v, c v = ∑ u : G.neighborSet v, c u.1}`.
- `PaperLib.SimpleGraph.binaryStorageCapacity`: capacity `C_{n,r}` of binary storage codes on
  `n`-vertex simple graphs of maximum degree at most `r`.
- `PaperLib.SimpleGraph.nonIsolatedBinaryStorageCapacity`: capacity of binary storage codes on
  `n`-vertex simple graphs without isolated vertices and of maximum degree at most `r`.

## Main results

- `PaperLib.SimpleGraph.storageCode_eq_setOf_hatStrategy_eval_eq`: equivalence with hat-guessing
  strategies.
- `PaperLib.SimpleGraph.storageCode_mono_le`, `PaperLib.SimpleGraph.Iso.storageCode_equiv`:
  monotonicity under subgraphs and transport along graph isomorphisms.
- `PaperLib.InformationTheory.graphCodeRate_coe_eq_codeRate`: equality of the logarithmic and
  linear rates on linear codes over finite fields.
- `PaperLib.SimpleGraph.coe_binaryStorageCode_eq_storageCode`,
  `PaperLib.SimpleGraph.binaryStorageCode_eq_checkedBy_neighborhoodMatrix`: characterization of
  binary parity storage codes as general storage codes and as kernels of closed neighborhood
  matrices.
- `PaperLib.SimpleGraph.hasNoIsolatedVertices_iff_one_le_degree`,
  `PaperLib.SimpleGraph.storageCode_hasLocality`,
  `PaperLib.SimpleGraph.binaryStorageCode_hasLocality`: degree-to-locality bridge.
- `PaperLib.SimpleGraph.binaryStorageCapacity_le_one`,
  `PaperLib.SimpleGraph.nonIsolatedBinaryStorageCapacity_le_one`,
  `PaperLib.SimpleGraph.rate_le_binaryStorageCapacity`,
  `PaperLib.SimpleGraph.rate_le_nonIsolatedBinaryStorageCapacity`,
  `PaperLib.SimpleGraph.nonIsolatedBinaryStorageCapacity_le_binaryStorageCapacity`: basic capacity
  bounds.

## References

- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.
- K. Shanmugam and A. G. Dimakis, *Bounding multiple unicasts through index coding and locally
  repairable codes*, IEEE International Symposium on Information Theory (ISIT), 2014,
  doi:10.1109/isit.2014.6874842.
- A. Mazumdar, A. McGregor, and S. Vorotnikova, *Storage capacity as an information-theoretic
  vertex cover and the index coding rate*, IEEE Trans. Inform. Theory 65 (2019), 5580–5591,
  doi:10.1109/tit.2019.2910026.

## Tags

storage codes, locally repairable codes, coding theory, simple graphs, linear codes, code rate
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. General Storage Codes on Graphs -/

section GeneralStorageCode

variable {V W F : Type*} (G : _root_.SimpleGraph V)

/-- The storage code on `G` over `F` associated with local repair functions
`f : ∀ v : V, (G.neighborSet v → F) → F`, consisting of all `c : V → F` satisfying
`f v (fun u : G.neighborSet v ↦ c u.1) = c v` for every vertex `v`. -/
def storageCode (f : ∀ v : V, (G.neighborSet v → F) → F) : Set (V → F) :=
  {c : V → F | ∀ v : V, f v (fun u : G.neighborSet v ↦ c u.1) = c v}

/-- Definitional expansion of `PaperLib.SimpleGraph.storageCode`. -/
theorem storageCode_def (f : ∀ v : V, (G.neighborSet v → F) → F) :
    storageCode G f = {c : V → F | ∀ v : V, f v (fun u : G.neighborSet v ↦ c u.1) = c v} := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.storageCode`. -/
@[grind =]
theorem mem_storageCode_iff {f : ∀ v : V, (G.neighborSet v → F) → F} {c : V → F} :
    c ∈ storageCode G f ↔ ∀ v : V, f v (fun u : G.neighborSet v ↦ c u.1) = c v := by
  rfl

/-- A storage code on `G` with repair functions `S.guess` coincides with the set of vertex
assignments on which the hat-guessing strategy `S` guesses every vertex correctly. -/
theorem storageCode_eq_setOf_hatStrategy_eval_eq (S : G.HatStrategy F) :
    storageCode G S.guess = {c : V → F | ∀ v : V, S.eval c v = c v} := by
  rfl

/-- Any storage code on a subgraph `G₁ ≤ G₂` is also a storage code on `G₂` via restriction of
local neighborhoods. -/
theorem storageCode_mono_le {G₁ G₂ : _root_.SimpleGraph V} (hle : G₁ ≤ G₂)
    (f : ∀ v : V, (G₁.neighborSet v → F) → F) :
    ∃ g : ∀ v : V, (G₂.neighborSet v → F) → F, storageCode G₁ f = storageCode G₂ g := by
  refine ⟨fun v x ↦ f v (fun u ↦ x ⟨u.1, hle u.2⟩), ?_⟩
  ext c
  simp only [mem_storageCode_iff]

/-- Graph isomorphisms transport storage codes along coordinate precomposition. -/
theorem Iso.storageCode_equiv {H : _root_.SimpleGraph W} (e : G ≃g H)
    (f : ∀ v : V, (G.neighborSet v → F) → F) :
    ∃ g : ∀ w : W, (H.neighborSet w → F) → F,
      ∀ c : W → F, c ∈ storageCode H g ↔ (c ∘ e) ∈ storageCode G f := by
  refine ⟨fun w x ↦ f (e.symm w) (fun u ↦ x ⟨e u.1, by
    have hadj : H.Adj (e (e.symm w)) (e u.1) := e.map_adj_iff.mpr u.2
    rwa [e.apply_symm_apply] at hadj⟩), fun c ↦ ?_⟩
  simp only [mem_storageCode_iff, Function.comp_apply]
  have hcongr : ∀ {x y : V} (hxy : x = y) (g₁ : G.neighborSet x → F) (g₂ : G.neighborSet y → F),
      (∀ u, g₁ ⟨u.1, hxy.symm ▸ u.2⟩ = g₂ u) → f x g₁ = f y g₂ := by
    rintro x y rfl g₁ g₂ hg
    congr 1
    exact funext hg
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · have hv := h (e v)
    rw [← hv]
    exact hcongr (e.symm_apply_apply v).symm _ _ fun _ ↦ rfl
  · simpa only [e.apply_symm_apply] using h (e.symm w)

end GeneralStorageCode

end PaperLib.SimpleGraph

/-! ### 2. Code Rates for Set and Linear Codes -/

namespace PaperLib.InformationTheory

/-- Logarithmic rate `log_q |C| / n` of a code `C : Set (V → F)` over a finite alphabet `F` of
size `q = Fintype.card F` on `n = Fintype.card V` coordinates. -/
noncomputable def graphCodeRate (F : Type*) [Fintype F] {V : Type*} [Fintype V]
    (C : Set (V → F)) : ℝ :=
  Real.logb (Fintype.card F) (Nat.card C) / Fintype.card V

/-- Definitional expansion of `PaperLib.InformationTheory.graphCodeRate`. -/
theorem graphCodeRate_def (F : Type*) [Fintype F] {V : Type*} [Fintype V]
    (C : Set (V → F)) :
    graphCodeRate F C = Real.logb (Fintype.card F) (Nat.card C) / Fintype.card V := by
  rfl

@[simp, grind =]
theorem graphCodeRate_empty (F : Type*) [Fintype F] {V : Type*} [Fintype V] :
    graphCodeRate F (∅ : Set (V → F)) = 0 := by
  simp [graphCodeRate_def]

@[simp, grind =]
theorem graphCodeRate_isEmpty (F : Type*) [Fintype F] {V : Type*} [Fintype V]
    [IsEmpty V] (C : Set (V → F)) :
    graphCodeRate F C = 0 := by
  simp [graphCodeRate_def]

theorem graphCodeRate_nonneg (F : Type*) [Fintype F] [Nontrivial F] {V : Type*} [Fintype V]
    (C : Set (V → F)) :
    0 ≤ graphCodeRate F C := by
  rw [graphCodeRate_def]
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rcases Nat.eq_zero_or_pos (Nat.card C) with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ Nat.card C := Nat.one_le_cast.mpr hpos
    exact div_nonneg (Real.logb_nonneg hq h1) (Nat.cast_nonneg _)

theorem graphCodeRate_le_one (F : Type*) [Fintype F] [Nontrivial F] {V : Type*} [Fintype V]
    (C : Set (V → F)) :
    graphCodeRate F C ≤ 1 := by
  classical
  rw [graphCodeRate_def]
  rcases isEmpty_or_nonempty V with hemp | hne
  · simp
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hn_pos]
    rcases Nat.eq_zero_or_pos (Nat.card C) with h0 | hpos
    · simp only [h0, Nat.cast_zero, Real.logb_zero]
      exact Nat.cast_nonneg _
    · have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
      have hcard_le : Nat.card C ≤ Fintype.card F ^ Fintype.card V := by
        calc
          Nat.card C ≤ Nat.card (V → F) := Nat.card_le_card_of_injective _ Subtype.val_injective
          _ = Fintype.card F ^ Fintype.card V := by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun]
      have hcast_le : (Nat.card C : ℝ) ≤ (Fintype.card F : ℝ) ^ Fintype.card V := by
        exact_mod_cast hcard_le
      calc
        Real.logb (Fintype.card F) (Nat.card C)
            ≤ Real.logb (Fintype.card F) ((Fintype.card F : ℝ) ^ Fintype.card V) :=
          Real.logb_le_logb_of_le hq (Nat.cast_pos.mpr hpos) hcast_le
        _ = Fintype.card V := by
          rw [← Real.rpow_natCast, Real.logb_rpow (by positivity) hq.ne']

end PaperLib.InformationTheory

namespace PaperLib.LinearCode

open TauCeti

/-- Linear rate `dim_F(C) / n` of a linear code `C : LinearCode F V`. -/
noncomputable def codeRate (F : Type*) [Field F] {V : Type*} [Fintype V]
    (C : LinearCode F V) : ℝ :=
  (Module.finrank F C : ℝ) / Fintype.card V

/-- Definitional expansion of `PaperLib.LinearCode.codeRate`. -/
theorem codeRate_def (F : Type*) [Field F] {V : Type*} [Fintype V] (C : LinearCode F V) :
    codeRate F C = (Module.finrank F C : ℝ) / Fintype.card V := by
  rfl

@[simp, grind =]
theorem codeRate_bot (F : Type*) [Field F] {V : Type*} [Fintype V] :
    codeRate F (⊥ : LinearCode F V) = 0 := by
  simp [codeRate_def]

@[simp, grind =]
theorem codeRate_isEmpty (F : Type*) [Field F] {V : Type*} [Fintype V] [IsEmpty V]
    (C : LinearCode F V) :
    codeRate F C = 0 := by
  simp [codeRate_def]

theorem codeRate_nonneg (F : Type*) [Field F] {V : Type*} [Fintype V] (C : LinearCode F V) :
    0 ≤ codeRate F C := by
  rw [codeRate_def]
  positivity

theorem codeRate_le_one (F : Type*) [Field F] {V : Type*} [Fintype V] (C : LinearCode F V) :
    codeRate F C ≤ 1 := by
  rw [codeRate_def]
  rcases isEmpty_or_nonempty V with hemp | hne
  · simp
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hn_pos]
    have hfin : Module.finrank F C ≤ Module.finrank F (V → F) := Submodule.finrank_le C
    rw [Module.finrank_fintype_fun_eq_card] at hfin
    exact_mod_cast hfin

end PaperLib.LinearCode

namespace PaperLib.InformationTheory

/-- For a linear code `C` over a finite field `F`, the base-`q` logarithmic rate coincides with
the normalized linear dimension `dim_F(C) / |V|`. -/
theorem graphCodeRate_coe_eq_codeRate (F : Type*) [Field F] [Fintype F] {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode F V) :
    graphCodeRate F (C : Set (V → F)) = PaperLib.LinearCode.codeRate F C := by
  rw [graphCodeRate_def, PaperLib.LinearCode.codeRate_def]
  let b := Module.finBasis F C
  have hcard : Nat.card (C : Set (V → F)) = Fintype.card F ^ Module.finrank F C := by
    change Nat.card C = _
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rw [hcard, Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow (by positivity) hq.ne']

end PaperLib.InformationTheory

/-! ### 3. Binary Storage Codes with Parity Repair, Locality, and Capacity -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section BinaryParityCode

variable {V : Type*} (G : _root_.SimpleGraph V) [Fintype V]

/-- The binary storage code `C_G` on a finite simple graph `G` with parity repair functions,
consisting of all `c : V → ZMod 2` satisfying `c v = ∑ u ∈ N_G(v), c u` for every `v : V`. -/
noncomputable def binaryStorageCode : TauCeti.LinearCode (ZMod 2) V where
  carrier := {c : V → ZMod 2 |
    let _ := Classical.decRel G.Adj
    ∀ v : V, c v = ∑ u ∈ G.neighborFinset v, c u}
  zero_mem' v := by simp
  add_mem' {c d} hc hd v := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hc hd ⊢
    rw [Finset.sum_add_distrib, hc v, hd v]
  smul_mem' a {c} hc v := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hc ⊢
    rw [← Finset.mul_sum, hc v]

/-- Definitional expansion of `PaperLib.SimpleGraph.binaryStorageCode`. -/
theorem binaryStorageCode_def :
    (binaryStorageCode G : Set (V → ZMod 2)) = {c : V → ZMod 2 |
      let _ := Classical.decRel G.Adj
      ∀ v : V, c v = ∑ u ∈ G.neighborFinset v, c u} := by
  rfl

/-- Membership in `binaryStorageCode G` in terms of `G.neighborFinset`. -/
theorem mem_binaryStorageCode_iff_finset [∀ v : V, Fintype (G.neighborSet v)] {c : V → ZMod 2} :
    c ∈ binaryStorageCode G ↔ ∀ v : V, c v = ∑ u ∈ G.neighborFinset v, c u := by
  rw [← SetLike.mem_coe, binaryStorageCode_def, Set.mem_ofPred_eq]
  dsimp only
  refine forall_congr' fun v ↦ ?_
  have h : ∀ (f₁ f₂ : Fintype (G.neighborSet v)),
      (c v = ∑ u ∈ @G.neighborFinset V v f₁, c u) ↔
      (c v = ∑ u ∈ @G.neighborFinset V v f₂, c u) := fun f₁ f₂ ↦ by
    rw [Subsingleton.elim f₁ f₂]
  exact h _ (‹∀ v : V, Fintype (G.neighborSet v)› v)

/-- Membership in `binaryStorageCode G` in terms of `G.neighborSet`. -/
@[grind =]
theorem mem_binaryStorageCode_iff [∀ v : V, Fintype (G.neighborSet v)] {c : V → ZMod 2} :
    c ∈ binaryStorageCode G ↔ ∀ v : V, c v = ∑ u : G.neighborSet v, c u.1 := by
  rw [mem_binaryStorageCode_iff_finset]
  refine forall_congr' fun v ↦ ?_
  have hsum : (∑ u : G.neighborSet v, c u.1) = ∑ u ∈ G.neighborFinset v, c u := by
    rw [← Finset.sum_coe_sort (G.neighborFinset v)]
    exact Fintype.sum_equiv
      ⟨fun u ↦ ⟨u.1, (G.mem_neighborFinset v u.1).mpr u.2⟩,
       fun u ↦ ⟨u.1, (G.mem_neighborFinset v u.1).mp u.2⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      (fun u : G.neighborSet v ↦ c u.1)
      (fun u : ↥(G.neighborFinset v) ↦ c u.1) fun _ ↦ rfl
  rw [hsum]

/-- As a set, `binaryStorageCode G` equals the general storage code on `G` over `ZMod 2` whose
repair function at each vertex is the neighborhood parity sum. -/
theorem coe_binaryStorageCode_eq_storageCode [∀ v : V, Fintype (G.neighborSet v)] :
    (binaryStorageCode G : Set (V → ZMod 2)) =
      storageCode G (fun v (x : G.neighborSet v → ZMod 2) ↦ ∑ u : G.neighborSet v, x u) := by
  ext c
  simp only [SetLike.mem_coe, mem_binaryStorageCode_iff, mem_storageCode_iff, eq_comm]

/-- `binaryStorageCode G` is the linear code checked by the closed neighborhood (augmented
adjacency) matrix `neighborhoodMatrix G (ZMod 2)`. -/
theorem binaryStorageCode_eq_checkedBy_neighborhoodMatrix [DecidableEq V] [DecidableRel G.Adj] :
    binaryStorageCode G = (neighborhoodMatrix G (ZMod 2)).checkedBy := by
  ext c
  rw [mem_binaryStorageCode_iff_finset, Matrix.mem_checkedBy_iff, funext_iff]
  refine forall_congr' fun v ↦ ?_
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  rw [Pi.zero_apply, neighborhoodMatrix_mulVec_apply G c v, add_eq_zero_iff_eq_neg, hneg]

end BinaryParityCode

section LocalityAndCapacity

variable {V : Type*}

/-- Characterization of `SimpleGraph.HasNoIsolatedVertices` via positive vertex degrees. -/
theorem hasNoIsolatedVertices_iff_one_le_degree (G : _root_.SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)] :
    G.HasNoIsolatedVertices ↔ ∀ v : V, 1 ≤ G.degree v := by
  rw [hasNoIsolatedVertices_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← G.card_neighborFinset_eq_degree, Finset.one_le_card]
  simp [Finset.Nonempty]

/-- Any storage code on a graph `G` with maximum degree at most `r` is a coordinate-locally
repairable block code of locality `r`. -/
theorem storageCode_hasLocality {F : Type*} (G : _root_.SimpleGraph V)
    {r : ℕ} (hloc : G.HasMaxDegreeLE r) (f : ∀ v : V, (G.neighborSet v → F) → F) :
    TauCeti.HasLocality (storageCode G f) r := by
  rw [TauCeti.hasLocality_iff_forall_eq_of_eq_on]
  intro v
  have hfin : (G.neighborSet v).Finite := hloc.finite_neighborSet v
  refine ⟨hfin.toFinset, fun hv ↦ G.ne_of_adj (hfin.mem_toFinset.mp hv) rfl, ?_,
    fun x y hx hy hxy ↦ ?_⟩
  · have hle : (hfin.toFinset.card : ℕ∞) ≤ r :=
      hfin.encard_eq_coe_toFinset_card ▸ hloc v
    exact_mod_cast hle
  · rw [mem_storageCode_iff] at hx hy
    rw [← hx v, ← hy v]
    congr 1
    ext u
    exact hxy u.1 (hfin.mem_toFinset.mpr u.2)

/-- The binary storage code on a finite graph `G` with maximum degree at most `r` has coordinate
locality `r` in the sense of `TauCeti.HasLocality`. -/
theorem binaryStorageCode_hasLocality (G : _root_.SimpleGraph V) [Fintype V]
    {r : ℕ} (hloc : G.HasMaxDegreeLE r) :
    TauCeti.HasLocality (binaryStorageCode G : Set (V → ZMod 2)) r := by
  classical
  rw [coe_binaryStorageCode_eq_storageCode]
  exact storageCode_hasLocality G hloc _

/-- Capacity `C_{n,r}` of binary storage codes on `n`-vertex simple graphs of maximum degree at
most `r`. -/
noncomputable def binaryStorageCapacity (n r : ℕ) : ℝ :=
  sSup {R : ℝ | ∃ G : _root_.SimpleGraph (Fin n),
    G.HasMaxDegreeLE r ∧ PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) = R}

/-- Capacity of binary storage codes on `n`-vertex simple graphs without isolated vertices and of
maximum degree at most `r`. -/
noncomputable def nonIsolatedBinaryStorageCapacity (n r : ℕ) : ℝ :=
  sSup {R : ℝ | ∃ G : _root_.SimpleGraph (Fin n),
    G.HasNoIsolatedVertices ∧ G.HasMaxDegreeLE r ∧
      PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) = R}

/-- Definitional expansion of `PaperLib.SimpleGraph.binaryStorageCapacity`. -/
theorem binaryStorageCapacity_def (n r : ℕ) :
    binaryStorageCapacity n r =
      sSup {R : ℝ | ∃ G : _root_.SimpleGraph (Fin n),
        G.HasMaxDegreeLE r ∧ PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) = R} := by
  rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.nonIsolatedBinaryStorageCapacity`. -/
theorem nonIsolatedBinaryStorageCapacity_def (n r : ℕ) :
    nonIsolatedBinaryStorageCapacity n r =
      sSup {R : ℝ | ∃ G : _root_.SimpleGraph (Fin n),
        G.HasNoIsolatedVertices ∧ G.HasMaxDegreeLE r ∧
          PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) = R} := by
  rfl

theorem binaryStorageCapacity_le_one (n r : ℕ) :
    binaryStorageCapacity n r ≤ 1 := by
  rw [binaryStorageCapacity_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro R ⟨G, _, rfl⟩
  exact PaperLib.LinearCode.codeRate_le_one (ZMod 2) (binaryStorageCode G)

theorem nonIsolatedBinaryStorageCapacity_le_one (n r : ℕ) :
    nonIsolatedBinaryStorageCapacity n r ≤ 1 := by
  rw [nonIsolatedBinaryStorageCapacity_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro R ⟨G, _, _, rfl⟩
  exact PaperLib.LinearCode.codeRate_le_one (ZMod 2) (binaryStorageCode G)

theorem rate_le_binaryStorageCapacity {n r : ℕ} (G : _root_.SimpleGraph (Fin n))
    (hloc : G.HasMaxDegreeLE r) :
    PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) ≤ binaryStorageCapacity n r := by
  rw [binaryStorageCapacity_def]
  refine le_csSup ⟨1, ?_⟩ ⟨G, hloc, rfl⟩
  rintro R ⟨H, _, rfl⟩
  exact PaperLib.LinearCode.codeRate_le_one (ZMod 2) (binaryStorageCode H)

theorem rate_le_nonIsolatedBinaryStorageCapacity {n r : ℕ} (G : _root_.SimpleGraph (Fin n))
    (hiso : G.HasNoIsolatedVertices) (hloc : G.HasMaxDegreeLE r) :
    PaperLib.LinearCode.codeRate (ZMod 2) (binaryStorageCode G) ≤
      nonIsolatedBinaryStorageCapacity n r := by
  rw [nonIsolatedBinaryStorageCapacity_def]
  refine le_csSup ⟨1, ?_⟩ ⟨G, hiso, hloc, rfl⟩
  rintro R ⟨H, _, _, rfl⟩
  exact PaperLib.LinearCode.codeRate_le_one (ZMod 2) (binaryStorageCode H)

theorem nonIsolatedBinaryStorageCapacity_le_binaryStorageCapacity (n r : ℕ) :
    nonIsolatedBinaryStorageCapacity n r ≤ binaryStorageCapacity n r := by
  rw [nonIsolatedBinaryStorageCapacity_def, binaryStorageCapacity_def]
  refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
  · rintro R ⟨G, _, hloc, rfl⟩
    refine le_csSup ⟨1, ?_⟩ ⟨G, hloc, rfl⟩
    rintro _ ⟨K, _, rfl⟩
    exact PaperLib.LinearCode.codeRate_le_one (ZMod 2) (binaryStorageCode K)
  · rintro R ⟨G, _, rfl⟩
    exact PaperLib.LinearCode.codeRate_nonneg (ZMod 2) (binaryStorageCode G)

end LocalityAndCapacity

end PaperLib.SimpleGraph
