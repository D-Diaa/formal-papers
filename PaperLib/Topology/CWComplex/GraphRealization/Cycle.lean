module

public import PaperLib.Topology.CWComplex.GraphRealization.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic

/-!
# Cycle Multigraphs and Explicit Circle Homeomorphisms

For every integer `k ≥ 2`, this module constructs the canonical `k`-cycle multigraph
`PaperLib.Graph.cycleMultigraph k` on `ZMod k` (including the digon `k = 2` with two parallel edges
joining `0` and `1`), establishes its vertex/edge cardinalities, looplessness, multigraph
connectedness, and vanishing Euler characteristic `χ(|C_k|) = 0`, and constructs the explicit
topological homeomorphisms `|C_k| ≃ₜ AddCircle (k : ℝ)` and `|C_k| ≃ₜ Circle`.

## Main definitions

- `PaperLib.Graph.cycleMultigraph`: canonical `k`-cycle multigraph on `ZMod k`.
- `PaperLib.Graph.cycleRealizationHomeomorphAddCircle`,
  `PaperLib.Graph.cycleRealizationHomeomorphCircle`: explicit homeomorphisms
  `|C_k| ≃ₜ AddCircle (k : ℝ)` and `|C_k| ≃ₜ Circle` for `k ≥ 2`.

## Main results

- `PaperLib.Graph.vertexSet_cycleMultigraph`, `PaperLib.Graph.edgeSet_cycleMultigraph`,
  `PaperLib.Graph.isLink_cycleMultigraph_iff`: vertex/edge sets and link characterization of `C_k`.
- `PaperLib.Graph.loopless_cycleMultigraph`, `PaperLib.Graph.connected_cycleMultigraph`,
  `PaperLib.Graph.eulerChar_cycleMultigraph_realization`: looplessness, connectedness, and
  vanishing Euler characteristic of `C_k` for `k ≥ 2`.

## References

- J. H. C. Whitehead, *Combinatorial homotopy. I*, Bull. Amer. Math. Soc. 55 (1949), 213–245,
  `doi:10.1090/s0002-9904-1949-09175-9`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, `ISBN 0-521-79540-0`.
- W. S. Massey, *A Basic Course in Algebraic Topology*, Graduate Texts in Mathematics 127,
  Springer-Verlag, New York, 1991, `doi:10.1007/978-1-4939-9063-4`.
-/

public section

noncomputable section

open Function Set Topology
open scoped unitInterval Graph

namespace PaperLib.Graph

/-! ### 1. Canonical `k`-Cycle Multigraph on `ZMod k` -/

/-- Canonical `k`-cycle multigraph `C_k` on `ZMod k`, with `k` vertices and `k` edges where edge
`e : ZMod k` links vertices `e` and `e + 1` (for `k = 2`, this is the digon with two parallel
edges between `0` and `1`). -/
@[expose] def cycleMultigraph (k : ℕ) : Graph (ZMod k) (ZMod k) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u w := (u = e ∧ w = e + 1) ∨ (u = e + 1 ∧ w = e)
  isLink_symm _ _ := ⟨by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem vertexSet_cycleMultigraph (k : ℕ) :
    V(cycleMultigraph k) = Set.univ := rfl

@[simp, grind =]
theorem edgeSet_cycleMultigraph (k : ℕ) :
    E(cycleMultigraph k) = Set.univ := rfl

@[simp, grind =]
theorem isLink_cycleMultigraph_iff {k : ℕ} (e u w : ZMod k) :
    (cycleMultigraph k).IsLink e u w ↔ (u = e ∧ w = e + 1) ∨ (u = e + 1 ∧ w = e) := Iff.rfl

private lemma zmod_add_one_ne_self {k : ℕ} (hk : 2 ≤ k) (e : ZMod k) :
    e ≠ e + 1 := by
  intro h
  have h1 : (1 : ZMod k) = 0 := by
    have := congrArg (fun x ↦ x - e) h
    simpa using this.symm
  have : Fact (1 < k) := ⟨by omega⟩
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_one k, ZMod.val_zero] at hval
  exact Nat.one_ne_zero hval

/-- For `k ≥ 2`, `cycleMultigraph k` has no loops (`¬ IsLink e u u`). -/
theorem loopless_cycleMultigraph {k : ℕ} (hk : 2 ≤ k) :
    (cycleMultigraph k).Loopless where
  not_isLoopAt e u h := by
    rcases h with ⟨rfl, h2⟩ | ⟨h1, rfl⟩
    · exact zmod_add_one_ne_self hk u h2
    · exact zmod_add_one_ne_self hk u h1

private lemma simpleGraph_reachable_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (v : ↥V(cycleMultigraph k)) :
    (cycleMultigraph k).toSimpleGraph.Reachable ⟨0, Set.mem_univ 0⟩ v := by
  rcases v with ⟨v, hv⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ZMod k) = v := ⟨v.val, ZMod.natCast_zmod_val v⟩
  induction m with
  | zero =>
    simp only [Nat.cast_zero]
    exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    have hadj : (cycleMultigraph k).toSimpleGraph.Adj
        ⟨(m : ZMod k), Set.mem_univ _⟩ ⟨((m + 1 : ℕ) : ZMod k), Set.mem_univ _⟩ := by
      rw [_root_.Graph.toSimpleGraph_adj]
      refine ⟨fun heq ↦ zmod_add_one_ne_self hk (m : ZMod k)
        (by simpa [Nat.cast_add] using congrArg Subtype.val heq), (m : ZMod k), ?_⟩
      exact Or.inl ⟨rfl, by push_cast; rfl⟩
    exact ih (Set.mem_univ _) |>.trans hadj.reachable

/-- For `k ≥ 2`, `cycleMultigraph k` is a connected multigraph. -/
theorem connected_cycleMultigraph {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    (cycleMultigraph k).Connected := by
  rw [_root_.Graph.connected_iff_toSimpleGraph_connected]
  have : Nonempty ↥V(cycleMultigraph k) := ⟨⟨0, Set.mem_univ 0⟩⟩
  refine ⟨fun u v ↦ (simpleGraph_reachable_zero hk u).symm.trans
    (simpleGraph_reachable_zero hk v)⟩

/-- The geometric realization of `cycleMultigraph k` has Euler characteristic `0`. -/
theorem eulerChar_cycleMultigraph_realization (k : ℕ) [NeZero k] :
    TauCeti.eulerChar (Realization (cycleMultigraph k)) = 0 := by
  rw [eulerChar_realization, vertexSet_cycleMultigraph, edgeSet_cycleMultigraph, sub_self]

/-! ### 2. Explicit Circle Homeomorphisms `|C_k| ≃ₜ AddCircle (k : ℝ) ≃ₜ Circle` -/

section CircleHomeomorph

private lemma addCircle_coe_zmod_val_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (e : ZMod k) :
    (((e.val : ℝ) + 1 : ℝ) : AddCircle (k : ℝ)) =
      ((((e + 1).val : ℝ)) : AddCircle (k : ℝ)) := by
  have : Fact (1 < k) := ⟨by omega⟩
  have hmod : (e.val + 1) % k = (e + 1).val := by
    rw [ZMod.val_add, ZMod.val_one k]
  have hdiv : k * ((e.val + 1) / k) + (e + 1).val = e.val + 1 := by
    rw [← hmod]
    exact Nat.div_add_mod (e.val + 1) k
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  refine ⟨((e.val + 1) / k : ℕ), ?_⟩
  have hle : (e + 1).val ≤ e.val + 1 := by omega
  have hnat : (e.val + 1) / k * k = e.val + 1 - (e + 1).val :=
    Nat.eq_sub_of_add_eq (by rw [mul_comm]; exact hdiv)
  calc (((e.val + 1) / k : ℕ) : ℤ) • (k : ℝ)
      = (((e.val + 1) / k * k : ℕ) : ℝ) := by rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
    _ = (((e.val + 1 - (e + 1).val : ℕ) : ℝ)) := congrArg Nat.cast hnat
    _ = (e.val : ℝ) + 1 - ((e + 1).val : ℝ) := by rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]

private def cycleCircleVertexMap (k : ℕ)
    (v : ↥V(cycleMultigraph k)) : AddCircle (k : ℝ) :=
  ((v.1.val : ℝ) : AddCircle (k : ℝ))

private def cycleIntervalCoord (k : ℕ) (e : ↥E(cycleMultigraph k))
    (t : unitInterval) : ℝ :=
  if (edgeSrc (cycleMultigraph k) e).1 = e.1 then
    (e.1.val : ℝ) + (t : ℝ)
  else
    (e.1.val : ℝ) + 1 - (t : ℝ)

private def cycleCircleEdgePath (k : ℕ) (e : ↥E(cycleMultigraph k)) :
    C(unitInterval, AddCircle (k : ℝ)) where
  toFun t := (cycleIntervalCoord k e t : AddCircle (k : ℝ))
  continuous_toFun := by
    dsimp only [cycleIntervalCoord]
    split_ifs <;> exact continuous_quotient_mk'.comp (by fun_prop)

private lemma cycleCircleEdgePath_apply (k : ℕ)
    (e : ↥E(cycleMultigraph k)) (t : unitInterval) :
    cycleCircleEdgePath k e t = (cycleIntervalCoord k e t : AddCircle (k : ℝ)) := rfl

private lemma cycleCircleEdgePath_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (e : ↥E(cycleMultigraph k)) :
    cycleCircleEdgePath k e 0 = cycleCircleVertexMap k (edgeSrc (cycleMultigraph k) e) := by
  have hlink := isLink_edgeSrc_edgeTgt (cycleMultigraph k) e
  rw [isLink_cycleMultigraph_iff] at hlink
  rw [cycleCircleEdgePath_apply]
  dsimp only [cycleIntervalCoord, cycleCircleVertexMap]
  split_ifs with hsrc
  · rw [hsrc, Set.Icc.coe_zero, add_zero]
  · have hsrc1 : (edgeSrc (cycleMultigraph k) e).1 = e.1 + 1 := by
      rcases hlink with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact False.elim (hsrc h1)
      · exact h1
    rw [hsrc1, Set.Icc.coe_zero, sub_zero, addCircle_coe_zmod_val_add_one hk e.1]

private lemma cycleCircleEdgePath_one {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (e : ↥E(cycleMultigraph k)) :
    cycleCircleEdgePath k e 1 = cycleCircleVertexMap k (edgeTgt (cycleMultigraph k) e) := by
  have hlink := isLink_edgeSrc_edgeTgt (cycleMultigraph k) e
  rw [isLink_cycleMultigraph_iff] at hlink
  rw [cycleCircleEdgePath_apply]
  dsimp only [cycleIntervalCoord, cycleCircleVertexMap]
  split_ifs with hsrc
  · have htgt1 : (edgeTgt (cycleMultigraph k) e).1 = e.1 + 1 := by
      rcases hlink with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact False.elim (zmod_add_one_ne_self hk e.1 (hsrc.symm.trans h1))
    rw [htgt1, Set.Icc.coe_one, addCircle_coe_zmod_val_add_one hk e.1]
  · have htgt0 : (edgeTgt (cycleMultigraph k) e).1 = e.1 := by
      rcases hlink with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact False.elim (hsrc h1)
      · exact h2
    rw [htgt0, Set.Icc.coe_one]
    ring_nf

private lemma addCircle_coe_injOn_Ico {p : ℝ} (hp : 0 < p) :
    Set.InjOn (fun r : ℝ ↦ (r : AddCircle p)) (Set.Ico 0 p) := by
  intro x hx y hy hxy
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hxy
  rcases hxy with ⟨n, hn⟩
  have hlt1 : -p < x - y := by linarith [hx.1, hy.2]
  have hlt2 : x - y < p := by linarith [hx.2, hy.1]
  rw [← hn, zsmul_eq_mul] at hlt1 hlt2
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt : (n : ℝ) < (1 : ℝ) := by nlinarith
  have hn_int : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast hn_gt, by exact_mod_cast hn_lt⟩
  have hn0 : n = 0 := by omega
  subst hn0
  simp at hn
  linarith

private lemma exists_mem_Ico_addCircle_coe_eq {p : ℝ} (hp : 0 < p) (z : AddCircle p) :
    ∃ r ∈ Set.Ico 0 p, (r : AddCircle p) = z := by
  refine Quotient.inductionOn' z fun x ↦ ?_
  refine ⟨Int.fract (x / p) * p, ?_, ?_⟩
  · constructor
    · exact mul_nonneg (Int.fract_nonneg _) hp.le
    · exact (mul_lt_iff_lt_one_left hp).mpr (Int.fract_lt_one _)
  · rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-⌊x / p⌋, ?_⟩
    rw [Int.fract, sub_mul, div_mul_cancel₀ _ hp.ne', zsmul_eq_mul]
    push_cast
    ring

private lemma cycleIntervalCoord_mem_Ioo {k : ℕ} (e : ↥E(cycleMultigraph k))
    {t : unitInterval} (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    cycleIntervalCoord k e t ∈ Set.Ioo (e.1.val : ℝ) ((e.1.val : ℝ) + 1) := by
  dsimp only [cycleIntervalCoord]
  split_ifs <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

private lemma cycleIntervalCoord_mem_Ico {k : ℕ} [NeZero k] (e : ↥E(cycleMultigraph k))
    {t : unitInterval} (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    cycleIntervalCoord k e t ∈ Set.Ico (0 : ℝ) (k : ℝ) := by
  have hioo := cycleIntervalCoord_mem_Ioo e ht
  have hval_nonneg : (0 : ℝ) ≤ (e.1.val : ℝ) := Nat.cast_nonneg _
  have hval_lt : e.1.val + 1 ≤ k := Nat.succ_le_of_lt (ZMod.val_lt e.1)
  have hval_lt_real : (e.1.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hval_lt
  exact ⟨le_trans hval_nonneg hioo.1.le, lt_of_lt_of_le hioo.2 hval_lt_real⟩

private lemma cycleIntervalCoord_injOn {k : ℕ} (e : ↥E(cycleMultigraph k)) :
    Set.InjOn (cycleIntervalCoord k e) {t : unitInterval | (t : ℝ) ∈ Set.Ioo 0 1} := by
  intro t₁ _ t₂ _ h
  dsimp only [cycleIntervalCoord] at h
  split_ifs at h
  · exact Subtype.ext (by linarith)
  · exact Subtype.ext (by linarith)

private lemma bijective_liftUnitInterval_cycleCircle {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    Bijective (Realization.liftUnitInterval (cycleMultigraph k)
      (cycleCircleVertexMap k) (cycleCircleEdgePath k)
      (cycleCircleEdgePath_zero hk) (cycleCircleEdgePath_one hk)) := by
  have hp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine Realization.bijective_of_unitInterval_cells ?_ ?_ ?_ ?_ ?_
  · intro v₁ v₂ hv
    simp only [Function.comp_apply, Realization.liftUnitInterval_vertexIncl] at hv
    have hval_eq : (v₁.1.val : ℝ) = (v₂.1.val : ℝ) :=
      addCircle_coe_injOn_Ico hp
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt v₁.1)⟩
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt v₂.1)⟩ hv
    exact Subtype.ext (ZMod.val_injective k (Nat.cast_injective hval_eq))
  · intro e t₁ ht₁ t₂ ht₂ h
    simp only [Function.comp_apply, Realization.liftUnitInterval_edgePath,
      cycleCircleEdgePath_apply] at h
    exact cycleIntervalCoord_injOn e ht₁ ht₂
      (addCircle_coe_injOn_Ico hp
        (cycleIntervalCoord_mem_Ico e ht₁) (cycleIntervalCoord_mem_Ico e ht₂) h)
  · intro e
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨v, hv⟩
    simp only [Function.comp_apply, Realization.liftUnitInterval_edgePath,
      Realization.liftUnitInterval_vertexIncl, cycleCircleEdgePath_apply] at hv
    have hreal : cycleIntervalCoord k e t = (v.1.val : ℝ) :=
      addCircle_coe_injOn_Ico hp (cycleIntervalCoord_mem_Ico e ht)
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt v.1)⟩ hv.symm
    have hioo := cycleIntervalCoord_mem_Ioo e ht
    rw [hreal] at hioo
    have hlt1 : e.1.val < v.1.val := Nat.cast_lt.mp hioo.1
    have hlt2 : v.1.val < e.1.val + 1 := by exact_mod_cast hioo.2
    omega
  · intro e₁ e₂ hee
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h⟩
    simp only [Function.comp_apply, Realization.liftUnitInterval_edgePath,
      cycleCircleEdgePath_apply] at h
    have hreal : cycleIntervalCoord k e₂ t₂ = cycleIntervalCoord k e₁ t₁ :=
      addCircle_coe_injOn_Ico hp
        (cycleIntervalCoord_mem_Ico e₂ ht₂) (cycleIntervalCoord_mem_Ico e₁ ht₁) h
    have h1 := cycleIntervalCoord_mem_Ioo e₁ ht₁
    have h2 := cycleIntervalCoord_mem_Ioo e₂ ht₂
    rw [hreal] at h2
    have hlt1 : e₁.1.val < e₂.1.val + 1 := by exact_mod_cast h1.1.trans h2.2
    have hlt2 : e₂.1.val < e₁.1.val + 1 := by exact_mod_cast h2.1.trans h1.2
    exact hee (Subtype.ext (ZMod.val_injective k (by omega)))
  · rw [Set.eq_univ_iff_forall]
    intro z
    obtain ⟨r, hr, rfl⟩ := exists_mem_Ico_addCircle_coe_eq hp z
    by_cases hnat : ∃ j : ℕ, j < k ∧ (j : ℝ) = r
    · rcases hnat with ⟨j, hjk, rfl⟩
      left
      let v : ↥V(cycleMultigraph k) := ⟨(j : ZMod k), Set.mem_univ _⟩
      refine ⟨v, ?_⟩
      simp only [Function.comp_apply, Realization.liftUnitInterval_vertexIncl,
        cycleCircleVertexMap, v, ZMod.val_natCast_of_lt hjk]
    · right
      rw [Set.mem_iUnion]
      let j : ℕ := ⌊r⌋₊
      have hj_le : (j : ℝ) ≤ r := Nat.floor_le hr.1
      have hr_lt_succ : r < (j : ℝ) + 1 := Nat.lt_floor_add_one r
      have hjk : j < k := by
        have : (j : ℝ) < (k : ℝ) := lt_of_le_of_lt hj_le hr.2
        exact Nat.cast_lt.mp this
      have hj_ne : (j : ℝ) ≠ r := fun h ↦ hnat ⟨j, hjk, h⟩
      have hj_lt : (j : ℝ) < r := lt_of_le_of_ne hj_le hj_ne
      let e : ↥E(cycleMultigraph k) := ⟨(j : ZMod k), Set.mem_univ _⟩
      have heval : (e.1.val : ℝ) = (j : ℝ) := by
        simp [e, ZMod.val_natCast_of_lt hjk]
      refine ⟨e, ?_⟩
      by_cases hsrc : (edgeSrc (cycleMultigraph k) e).1 = e.1
      · let t : unitInterval := ⟨r - (j : ℝ), ⟨by linarith, by linarith⟩⟩
        refine ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
        simp only [Function.comp_apply, Realization.liftUnitInterval_edgePath,
          cycleCircleEdgePath_apply, cycleIntervalCoord, ite_eq_left hsrc, heval]
        congr 1
        dsimp [t]
        ring
      · let t : unitInterval := ⟨(j : ℝ) + 1 - r, ⟨by linarith, by linarith⟩⟩
        refine ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
        simp only [Function.comp_apply, Realization.liftUnitInterval_edgePath,
          cycleCircleEdgePath_apply, cycleIntervalCoord, ite_eq_right hsrc, heval]
        congr 1
        dsimp [t]
        ring

/-- **Explicit additive-circle homeomorphism for cycle realizations.** For every integer `k ≥ 2`,
the geometric realization `|(cycleMultigraph k)|` is homeomorphic to `AddCircle (k : ℝ)`. -/
def cycleRealizationHomeomorphAddCircle (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    Realization (cycleMultigraph k) ≃ₜ AddCircle (k : ℝ) :=
  Realization.homeomorphOfLiftUnitInterval (cycleMultigraph k)
    (cycleCircleVertexMap k) (cycleCircleEdgePath k)
    (cycleCircleEdgePath_zero hk) (cycleCircleEdgePath_one hk)
    (bijective_liftUnitInterval_cycleCircle hk)

/-- **Explicit unit-circle homeomorphism for cycle realizations.** For every integer `k ≥ 2`, the
geometric realization `|(cycleMultigraph k)|` is homeomorphic to the unit circle `Circle`. -/
def cycleRealizationHomeomorphCircle (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    Realization (cycleMultigraph k) ≃ₜ Circle :=
  (cycleRealizationHomeomorphAddCircle k hk).trans
    (AddCircle.homeomorphCircle (Nat.cast_ne_zero.mpr (by omega)))

end CircleHomeomorph

end PaperLib.Graph
