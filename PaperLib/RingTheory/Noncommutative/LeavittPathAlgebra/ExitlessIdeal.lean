module

public import PaperLib.Algebra.GraphAlgebra.HereditaryIdeal
public import PaperLib.RingTheory.Noncommutative.LeavittPathAlgebra.PathBasis
public import Mathlib.RingTheory.SimpleRing.Basic

import PaperLib.RingTheory.Noncommutative.LeavittPathAlgebra.RealReduction

/-!
# Hereditary Saturated Traces and Exitless Cycle Ideals

For a commutative ring `k` and a quiver `V` (with finite or infinite vertex set `V`), this module
establishes the two structural obstructions to simplicity of
`PaperLib.Quiver.NonUnitalLeavittPathAlgebra k V`:

1. **Hereditary and saturated vertex traces and complement quotients**:
   for any two-sided ideal `J` of `NonUnitalLeavittPathAlgebra k V`, its vertex trace
   `vertexTrace k J := {u : V | vertex k u ∈ J}` is hereditary and saturated
   (`isHereditarySaturated_vertexTrace`). Conversely, for any row-finite quiver `V` and hereditary
   saturated subset `H : Set V`, `hereditaryQuotientHom` projects `NonUnitalLeavittPathAlgebra k V`
   onto `NonUnitalLeavittPathAlgebra k (Quiver.ComplSubquiver H)`, forcing `H = ∅ ∨ H = Set.univ`
   whenever `NonUnitalLeavittPathAlgebra k V` is simple
   (`isHereditarySaturated_eq_empty_or_univ_of_isSimpleRing`).
2. **Pure polynomial generation of the unit ideal**:
   if `V` satisfies Condition (L) (`EveryCycleHasExit V`) with only trivial hereditary saturated
   subsets, any two-sided ideal over a field `K` containing a nonzero element of `ghostPathSpan K V`
   or `realPathSpan K V` equals `⊤` (`eq_top_of_mem_ghostPathSpan`,
   `eq_top_of_mem_realPathSpan`).
3. **Exitless cycle ideal properness**:
   if `c : Quiver.Path v v` is a cycle without an exit (`c.IsCycle ∧ ¬c.HasExit`) and
   `[Nontrivial k]`, then `TwoSidedIdeal.span {vertex k v + ghostPath k c}` is nonzero yet omits
   `vertex k v` (`vertex_notMem_span_vertex_add_ghostPath`), forcing `Quiver.EveryCycleHasExit V`
   whenever `NonUnitalLeavittPathAlgebra k V` is simple (`everyCycleHasExit_of_isSimpleRing`).
   All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.vertexTrace`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.isHereditarySet_vertexTrace`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.isSaturatedSet_vertexTrace`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.isHereditarySaturated_vertexTrace`.
* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.hereditaryQuotientHom`, and
  `isHereditarySaturated_eq_empty_or_univ_of_isSimpleRing`.
* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.eq_top_of_mem_ghostPathSpan`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.eq_top_of_mem_realPathSpan`.
* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.vertex_notMem_span_vertex_add_ghostPath`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.everyCycleHasExit_of_isSimpleRing`.

## References

* Gene D. Abrams and Gonzalo Aranda Pino, *The Leavitt path algebras of arbitrary graphs* (2008).
* Gene D. Abrams, Pere Ara, and Mercedes Siles Molina, *Leavitt Path Algebras*, Springer-Verlag,
  London (2017), doi:10.1007/978-1-4471-7344-1.
-/

public section

open scoped BigOperators DirectSum Pointwise

universe u v w

namespace PaperLib.Quiver.NonUnitalLeavittPathAlgebra

open _root_.Quiver

/-! ### 1. Hereditary & saturated vertex traces and complement quotients -/

section VertexTraceAndComplement

variable (k : Type w) [CommRing k] {V : Type u} [_root_.Quiver.{v} V]

/-- Vertex trace `J ∩ E⁰ := {u : V | vertex k u ∈ J}` of a two-sided ideal `J` of
`NonUnitalLeavittPathAlgebra k V`. -/
@[expose] def vertexTrace (J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra k V)) : Set V :=
  {u : V | vertex k u ∈ J}

/-- Definitional set-comprehension formula for `vertexTrace k J`. -/
theorem vertexTrace_def (J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra k V)) :
    vertexTrace k J = {u : V | vertex k u ∈ J} := rfl

/-- For every two-sided ideal `J`, `vertexTrace k J` is hereditary (`u ∈ J ∩ E⁰` and `e : u ⟶ v`
imply `v ∈ J ∩ E⁰`). -/
theorem isHereditarySet_vertexTrace (J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra k V)) :
    IsHereditarySet (vertexTrace k J) := by
  intro u v hu ⟨e⟩
  change vertex k v ∈ J
  have hv : vertex k v = arrow k e * vertex k u * ghostArrow k e := by
    rw [mul_assoc, vertex_mul_ghostArrow, arrow_mul_ghostArrow_self]
  rw [hv]
  exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hu)

/-- For every two-sided ideal `J`, `vertexTrace k J` is saturated at all regular vertices. -/
theorem isSaturatedSet_vertexTrace (J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra k V)) :
    IsSaturatedSet (vertexTrace k J) := by
  intro u hu hstar
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  let _ := Fintype.ofFinite (Star u)
  change vertex k u ∈ J
  rw [vertex_eq_sum_star k hu]
  refine sum_mem fun x _ ↦ ?_
  have hx : vertex k x.1 ∈ J := hstar x
  have hterm : ghostArrow k x.2 * arrow k x.2 = ghostArrow k x.2 * vertex k x.1 * arrow k x.2 := by
    rw [ghostArrow_mul_vertex]
  rw [hterm]
  exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hx)

/-- For every two-sided ideal `J` of `NonUnitalLeavittPathAlgebra k V`, `vertexTrace k J` is both
hereditary and saturated. -/
theorem isHereditarySaturated_vertexTrace (J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra k V)) :
    IsHereditarySaturated (vertexTrace k J) :=
  ⟨isHereditarySet_vertexTrace k J, isSaturatedSet_vertexTrace k J⟩

private noncomputable def complVert (H : Set V) (u : V) :
    NonUnitalLeavittPathAlgebra k (ComplSubquiver H) :=
  by classical exact if hu : u ∉ H then vertex k (⟨u, hu⟩ : ComplSubquiver H) else 0

private noncomputable def complArr (H : Set V) ⦃u v : V⦄ (e : u ⟶ v) :
    NonUnitalLeavittPathAlgebra k (ComplSubquiver H) :=
  by classical exact if h : u ∉ H ∧ v ∉ H then arrow k (ComplSubquiver.ofHom h.1 h.2 e) else 0

private noncomputable def complGhost (H : Set V) ⦃u v : V⦄ (e : u ⟶ v) :
    NonUnitalLeavittPathAlgebra k (ComplSubquiver H) :=
  by classical exact if h : u ∉ H ∧ v ∉ H then ghostArrow k (ComplSubquiver.ofHom h.1 h.2 e) else 0

private theorem isNonUnitalCuntzKriegerFamily_compl (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    IsNonUnitalCuntzKriegerFamily (complVert k H) (complArr k H) (complGhost k H) := by
  classical
  refine ⟨fun u ↦ ?_, fun {u v} hne ↦ ?_, fun {u v} e ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun {u v} e ↦ ?_, fun {u v₁ v₂} e f hstar ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hu : u ∉ H
    · simp only [complVert, dite_eq_left hu, vertex_mul_self]
    · simp only [complVert, dite_eq_right hu, zero_mul]
  · by_cases hu : u ∉ H
    · by_cases hv : v ∉ H
      · simp only [complVert, dite_eq_left hu, dite_eq_left hv]
        exact vertex_mul_of_ne k fun heq ↦ hne (congrArg Subtype.val heq)
      · simp only [complVert, dite_eq_right hv, mul_zero]
    · simp only [complVert, dite_eq_right hu, zero_mul]
  · by_cases huv : u ∉ H ∧ v ∉ H
    · simp only [complVert, complArr, dite_eq_left huv.2, dite_eq_left huv, vertex_mul_arrow]
    · simp only [complArr, dite_eq_right huv, mul_zero]
  · by_cases huv : u ∉ H ∧ v ∉ H
    · simp only [complVert, complArr, dite_eq_left huv.1, dite_eq_left huv, arrow_mul_vertex]
    · simp only [complArr, dite_eq_right huv, zero_mul]
  · by_cases huv : u ∉ H ∧ v ∉ H
    · simp only [complVert, complGhost, dite_eq_left huv.1, dite_eq_left huv, vertex_mul_ghostArrow]
    · simp only [complGhost, dite_eq_right huv, mul_zero]
  · by_cases huv : u ∉ H ∧ v ∉ H
    · simp only [complVert, complGhost, dite_eq_left huv.2, dite_eq_left huv, ghostArrow_mul_vertex]
    · simp only [complGhost, dite_eq_right huv, zero_mul]
  · by_cases hv : v ∉ H
    · have hu : u ∉ H := fun huH ↦ hv (hH.1.mem_of_hom huH e)
      have huv : u ∉ H ∧ v ∉ H := ⟨hu, hv⟩
      simp only [complArr, complGhost, complVert, dite_eq_left huv, dite_eq_left hv,
        arrow_mul_ghostArrow_self]
    · have hnot : ¬ (u ∉ H ∧ v ∉ H) := fun hc ↦ hv hc.2
      simp only [complArr, complVert, dite_eq_right hnot, dite_eq_right hv, zero_mul]
  · by_cases h₁ : u ∉ H ∧ v₁ ∉ H
    · by_cases h₂ : u ∉ H ∧ v₂ ∉ H
      · simp only [complArr, complGhost, dite_eq_left h₁, dite_eq_left h₂]
        refine arrow_mul_ghostArrow_of_star_ne k _ _ fun heq ↦ hstar ?_
        obtain ⟨hsub, he⟩ := Sigma.mk.inj heq
        have hv : v₁ = v₂ := congrArg Subtype.val hsub
        subst hv; cases eq_of_heq he; rfl
      · simp only [complGhost, dite_eq_right h₂, mul_zero]
    · simp only [complArr, dite_eq_right h₁, zero_mul]
  · have _ : Finite (Star u) := hrow u
    let _ := Fintype.ofFinite (Star u)
    rw [finsum_eq_sum_of_fintype]
    by_cases huH : u ∉ H
    · let u' : ComplSubquiver H := ⟨u, huH⟩
      have hu'_reg : IsRegularVertex u' :=
        (isRegularVertex_complSubquiver_iff hrow hH.2 u').mpr hu
      have _ : Finite (Star u') := (hrow.complSubquiver H) u'
      let _ := Fintype.ofFinite (Star u')
      simp only [complVert, dite_eq_left huH]
      rw [vertex_eq_sum_star k hu'_reg]
      let emb := ComplSubquiver.starEmbedding u'
      have hsum_emb :
          (∑ y : Star u', ghostArrow k y.2 * arrow k y.2) =
            ∑ y : Star u', complGhost k H (emb y).2 * complArr k H (emb y).2 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rcases y with ⟨⟨v, hv⟩, e⟩
        have huv : u'.1 ∉ H ∧ v ∉ H := ⟨huH, hv⟩
        change ghostArrow k (ComplSubquiver.ofHom huH hv e) *
            arrow k (ComplSubquiver.ofHom huH hv e) =
          complGhost k H (emb ⟨⟨v, hv⟩, e⟩).2 * complArr k H (emb ⟨⟨v, hv⟩, e⟩).2
        dsimp only [emb]
        rw [ComplSubquiver.starEmbedding_def]
        simp only [complGhost, complArr, dite_eq_left huv]
      rw [hsum_emb]
      exact Fintype.sum_of_injective emb emb.injective
        (fun y ↦ complGhost k H (emb y).2 * complArr k H (emb y).2)
        (fun x ↦ complGhost k H x.2 * complArr k H x.2)
        (fun x hx ↦ by
          rcases x with ⟨v, e⟩
          have hvH : v ∈ H := by
            by_contra hvNot
            exact hx ⟨⟨⟨v, hvNot⟩, e⟩, rfl⟩
          have hnot : ¬ (u'.1 ∉ H ∧ v ∉ H) := fun hc ↦ hc.2 hvH
          simp only [complGhost, dite_eq_right hnot, zero_mul])
        (fun _ ↦ rfl)
    · simp only [complVert, dite_eq_right huH]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnot : ¬ (u ∉ H ∧ x.1 ∉ H) := fun hc ↦ huH hc.1
      simp only [complGhost, dite_eq_right hnot, zero_mul]

/-- Canonical quotient homomorphism `NonUnitalLeavittPathAlgebra k V →ₙₐ[k]
NonUnitalLeavittPathAlgebra k (ComplSubquiver H)` associated to a hereditary saturated set `H` in a
row-finite quiver `V`. -/
noncomputable def hereditaryQuotientHom (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    NonUnitalLeavittPathAlgebra k V →ₙₐ[k] NonUnitalLeavittPathAlgebra k (ComplSubquiver H) :=
  lift k (complVert k H) (complArr k H) (complGhost k H)
    (isNonUnitalCuntzKriegerFamily_compl k hrow hH)

/-- `hereditaryQuotientHom` sends `vertex k u` to `0` for `u ∈ H`. -/
theorem hereditaryQuotientHom_vertex_of_mem (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) {u : V} (hu : u ∈ H) :
    hereditaryQuotientHom k hrow hH (vertex k u) = 0 := by
  classical
  have hnot : ¬ u ∉ H := fun h ↦ h hu
  rw [hereditaryQuotientHom, lift_vertex]
  simp only [complVert, dite_eq_right hnot]

/-- `hereditaryQuotientHom` sends `vertex k u` to `vertex k ⟨u, hu⟩` for `u ∉ H`. -/
theorem hereditaryQuotientHom_vertex_of_notMem (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) {u : V} (hu : u ∉ H) :
    hereditaryQuotientHom k hrow hH (vertex k u) = vertex k (⟨u, hu⟩ : ComplSubquiver H) := by
  classical
  rw [hereditaryQuotientHom, lift_vertex]
  simp only [complVert, dite_eq_left hu]

/-- `hereditaryQuotientHom` sends `arrow k e` (`u, v ∉ H`) to
`arrow k (ComplSubquiver.ofHom ...)`. -/
theorem hereditaryQuotientHom_arrow_of_notMem (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) {u v : V} (hu : u ∉ H) (hv : v ∉ H) (e : u ⟶ v) :
    hereditaryQuotientHom k hrow hH (arrow k e) = arrow k (ComplSubquiver.ofHom hu hv e) := by
  classical
  have huv : u ∉ H ∧ v ∉ H := ⟨hu, hv⟩
  rw [hereditaryQuotientHom, lift_arrow]
  simp only [complArr, dite_eq_left huv]

/-- `hereditaryQuotientHom` sends `ghostArrow k e` (`u, v ∉ H`) to
`ghostArrow k (ComplSubquiver.ofHom ...)`. -/
theorem hereditaryQuotientHom_ghostArrow_of_notMem (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) {u v : V} (hu : u ∉ H) (hv : v ∉ H) (e : u ⟶ v) :
    hereditaryQuotientHom k hrow hH (ghostArrow k e) =
      ghostArrow k (ComplSubquiver.ofHom hu hv e) := by
  classical
  have huv : u ∉ H ∧ v ∉ H := ⟨hu, hv⟩
  rw [hereditaryQuotientHom, lift_ghostArrow]
  simp only [complGhost, dite_eq_left huv]

/-- **Necessity of trivial hereditary saturated sets**: if `NonUnitalLeavittPathAlgebra k V` is a
simple ring and `V` is row-finite, then `V` is nonempty and every hereditary saturated subset of
`V` is `∅` or `Set.univ`. -/
theorem isHereditarySaturated_eq_empty_or_univ_of_isSimpleRing
    [IsSimpleRing (NonUnitalLeavittPathAlgebra k V)] (hrow : IsRowFinite V) :
    Nonempty V ∧ ∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ := by
  have _ : Nontrivial (NonUnitalLeavittPathAlgebra k V) := IsSimpleRing.instNontrivial
  have _ : Nontrivial k := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (NonUnitalLeavittPathAlgebra k V)
    apply hxy
    calc x = (1 : k) • x := (one_smul k x).symm
      _ = (0 : k) • x := by rw [h10]
      _ = 0 := zero_smul k x
      _ = (0 : k) • y := (zero_smul k y).symm
      _ = (1 : k) • y := by rw [← h10]
      _ = y := one_smul k y
  have hne_V : Nonempty V := by
    by_contra hempty
    have _ : IsEmpty V := not_nonempty_iff.mp hempty
    exact not_subsingleton (NonUnitalLeavittPathAlgebra k V) inferInstance
  refine ⟨hne_V, fun H hH ↦ ?_⟩
  by_contra hproper
  push Not at hproper
  obtain ⟨⟨u₀, hu₀⟩, hne_univ⟩ := hproper
  have hex_not : ∃ w₀ : V, w₀ ∉ H := by
    by_contra hall; push Not at hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  obtain ⟨w₀, hw₀⟩ := hex_not
  let φ := hereditaryQuotientHom k hrow hH
  let J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra k V) := TwoSidedIdeal.ker φ
  rcases eq_bot_or_eq_top J with hbot | htop
  · have hu₀_J : vertex k u₀ ∈ J := by
      rw [TwoSidedIdeal.mem_ker]
      exact hereditaryQuotientHom_vertex_of_mem k hrow hH hu₀
    rw [hbot, TwoSidedIdeal.mem_bot] at hu₀_J
    exact vertex_ne_zero k u₀ hu₀_J
  · have hw₀_J : vertex k w₀ ∈ J := by rw [htop]; trivial
    rw [TwoSidedIdeal.mem_ker] at hw₀_J
    change φ (vertex k w₀) = 0 at hw₀_J
    rw [hereditaryQuotientHom_vertex_of_notMem k hrow hH hw₀] at hw₀_J
    exact vertex_ne_zero k (⟨w₀, hw₀⟩ : ComplSubquiver H) hw₀_J

end VertexTraceAndComplement

section PurePolynomialIdeals

variable (K : Type w) [Field K] {V : Type u} [_root_.Quiver.{v} V]

/-- If `EveryCycleHasExit V` and the only hereditary saturated sets of `V` are `∅` and `Set.univ`,
then any two-sided ideal `J` containing a nonzero element of `ghostPathSpan K V` equals `⊤`. -/
theorem eq_top_of_mem_ghostPathSpan
    (hHS : ∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ)
    (hL : EveryCycleHasExit V) {J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra K V)}
    {α : NonUnitalLeavittPathAlgebra K V} (hαJ : α ∈ J)
    (hα : α ∈ ghostPathSpan K V) (hne : α ≠ 0) : J = ⊤ := by
  obtain ⟨v₀, hv₀⟩ := exists_vertex_mem_of_mem_ghostPathSpan K hL hαJ hα hne
  rcases hHS (vertexTrace K J) (isHereditarySaturated_vertexTrace K J) with hemp | huniv
  · have : v₀ ∈ (∅ : Set V) := hemp ▸ hv₀
    exact False.elim this
  · exact eq_top_of_forall_vertex_mem K fun v ↦
      show v ∈ vertexTrace K J by rw [huniv]; trivial

/-- If `EveryCycleHasExit V` and the only hereditary saturated sets of `V` are `∅` and `Set.univ`,
then any two-sided ideal `J` containing a nonzero element of `realPathSpan K V` equals `⊤`. -/
theorem eq_top_of_mem_realPathSpan
    (hHS : ∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ)
    (hL : EveryCycleHasExit V) {J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra K V)}
    {α : NonUnitalLeavittPathAlgebra K V} (hαJ : α ∈ J)
    (hα : α ∈ realPathSpan K V) (hne : α ≠ 0) : J = ⊤ := by
  obtain ⟨v₀, hv₀⟩ := exists_vertex_mem_of_mem_realPathSpan K hL hαJ hα hne
  rcases hHS (vertexTrace K J) (isHereditarySaturated_vertexTrace K J) with hemp | huniv
  · have : v₀ ∈ (∅ : Set V) := hemp ▸ hv₀
    exact False.elim this
  · exact eq_top_of_forall_vertex_mem K fun v ↦
      show v ∈ vertexTrace K J by rw [huniv]; trivial

end PurePolynomialIdeals

/-! ### 2. Exitless cycle ideal properness -/

section ExitlessCycleIdeal

variable (k : Type w) [CommRing k] {V : Type u} [_root_.Quiver.{v} V]

private noncomputable def exitlessCornerSpan {v : V} (c : Path v v) :
    Submodule k (NonUnitalLeavittPathAlgebra k V) :=
  Submodule.span k
    ({z | ∃ m : ℕ, z = ghostPath k (c.loopPow m)} ∪
     {z | ∃ n : ℕ, z = realPath k (c.loopPow n)})

private theorem ghostPath_loopPow_mul_realPath_loopPow {v : V} {c : Path v v}
    (hno : ¬ c.HasExit) (m n : ℕ) :
    ghostPath k (c.loopPow m) * realPath k (c.loopPow n) =
      if n ≤ m then ghostPath k (c.loopPow (m - n)) else realPath k (c.loopPow (n - m)) := by
  by_cases hle : n ≤ m
  · rw [ite_eq_left hle]
    have hm : c.loopPow m = (c.loopPow (m - n)).comp (c.loopPow n) := by
      rw [← Path.loopPow_add, Nat.sub_add_cancel hle]
    rw [hm, ghostPath_comp, mul_assoc,
      ghostPath_mul_realPath_eq_vertex_of_not_hasExit k _ (Path.not_hasExit_loopPow hno n),
      ghostPath_mul_vertex]
  · rw [ite_eq_right hle]
    have hn : c.loopPow n = (c.loopPow (n - m)).comp (c.loopPow m) := by
      rw [← Path.loopPow_add, Nat.sub_add_cancel (Nat.le_of_not_ge hle)]
    rw [hn, realPath_comp, ← mul_assoc,
      ghostPath_mul_realPath_eq_vertex_of_not_hasExit k _ (Path.not_hasExit_loopPow hno m),
      vertex_mul_realPath]

private theorem realPath_loopPow_mul_ghostPath_loopPow {v : V} {c : Path v v}
    (m n : ℕ) :
    realPath k (c.loopPow n) * ghostPath k (c.loopPow m) =
      if n ≤ m then ghostPath k (c.loopPow (m - n)) else realPath k (c.loopPow (n - m)) := by
  by_cases hle : n ≤ m
  · rw [ite_eq_left hle]
    have hm : c.loopPow m = (c.loopPow n).comp (c.loopPow (m - n)) := by
      rw [← Path.loopPow_add, Nat.add_sub_of_le hle]
    rw [hm, realPath_mul_ghostPath_comp]
  · rw [ite_eq_right hle]
    have hn : c.loopPow n = (c.loopPow m).comp (c.loopPow (n - m)) := by
      rw [← Path.loopPow_add, Nat.add_sub_of_le (Nat.le_of_not_ge hle)]
    rw [hn, realPath_comp_mul_ghostPath]

private theorem corner_mem_exitlessCornerSpan {v : V} {c : Path v v}
    (hc : c.IsCycle) (hno : ¬ c.HasExit) (x : NonUnitalLeavittPathAlgebra k V) :
    vertex k v * x * vertex k v ∈ exitlessCornerSpan k c := by
  have htop : x ∈ Submodule.span k (normalFormSet k V) := by
    rw [span_normalFormSet_eq_top]; trivial
  induction htop using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u₁, u₂, w, α₁, β₁, rfl⟩ := h
    rw [normalFormMonomial_def]
    by_cases hu₂ : v = u₂
    · subst hu₂
      by_cases hu₁ : u₁ = v
      · subst hu₁
        obtain ⟨N, r, _, _, hno_r⟩ :=
          Path.exists_comp_eq_loopPow_of_isCycle_not_hasExit hc hno β₁
        have hmid : ghostPath k β₁ * realPath k α₁ =
            ghostPath k (β₁.comp r) * realPath k (α₁.comp r) := by
          calc ghostPath k β₁ * realPath k α₁
            _ = ghostPath k β₁ * vertex k w * realPath k α₁ := by rw [ghostPath_mul_vertex]
            _ = ghostPath k β₁ * (ghostPath k r * realPath k r) * realPath k α₁ := by
                rw [ghostPath_mul_realPath_eq_vertex_of_not_hasExit k r hno_r]
            _ = (ghostPath k β₁ * ghostPath k r) * (realPath k r * realPath k α₁) := by
                simp only [mul_assoc]
            _ = ghostPath k (β₁.comp r) * realPath k (α₁.comp r) := by
                rw [ghostPath_comp, realPath_comp]
        rw [← mul_assoc, vertex_mul_ghostPath, mul_assoc, realPath_mul_vertex, hmid,
          Path.eq_loopPow_of_isCycle_not_hasExit hc hno (β₁.comp r),
          Path.eq_loopPow_of_isCycle_not_hasExit hc hno (α₁.comp r),
          ghostPath_loopPow_mul_realPath_loopPow k hno]
        split_ifs
        · exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
        · exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)
      · have h0 : ghostPath k β₁ * realPath k α₁ * vertex k v = 0 := by
          rw [← realPath_mul_vertex k α₁, mul_assoc (ghostPath k β₁),
            mul_assoc (realPath k α₁), vertex_mul_of_ne k hu₁, mul_zero, mul_zero]
        rw [mul_assoc, h0, mul_zero]
        exact Submodule.zero_mem _
    · rw [← mul_assoc, ← vertex_mul_ghostPath k β₁, ← mul_assoc (vertex k v),
        vertex_mul_of_ne k hu₂, zero_mul, zero_mul, zero_mul]
      exact Submodule.zero_mem _
  | zero => rw [mul_zero, zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ =>
    rw [mul_add, add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih =>
    rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ r ih

private theorem mul_mem_exitlessCornerSpan {v : V} {c : Path v v} (hno : ¬ c.HasExit)
    {x y : NonUnitalLeavittPathAlgebra k V}
    (hx : x ∈ exitlessCornerSpan k c) (hy : y ∈ exitlessCornerSpan k c) :
    x * y ∈ exitlessCornerSpan k c := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb =>
      rcases ha with ⟨m, rfl⟩ | ⟨n, rfl⟩ <;> rcases hb with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · rw [← ghostPath_comp, ← Path.loopPow_add]
        exact Submodule.subset_span (Or.inl ⟨m + p, rfl⟩)
      · rw [ghostPath_loopPow_mul_realPath_loopPow k hno]
        split_ifs
        exacts [Submodule.subset_span (Or.inl ⟨_, rfl⟩), Submodule.subset_span (Or.inr ⟨_, rfl⟩)]
      · rw [realPath_loopPow_mul_ghostPath_loopPow k]
        split_ifs
        exacts [Submodule.subset_span (Or.inl ⟨_, rfl⟩), Submodule.subset_span (Or.inr ⟨_, rfl⟩)]
      · rw [← realPath_comp, ← Path.loopPow_add]
        exact Submodule.subset_span (Or.inr ⟨q + n, rfl⟩)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

private noncomputable def exitlessAltPiece {v : V} (c : Path v v) (d : ℤ) :
    grade k V d →ₗ[k] NonUnitalLeavittPathAlgebra k V :=
  let L : ℤ := c.length
  if (L ∣ d) then
    let q : ℤ := d / L
    if 0 ≤ q then
      let n : ℕ := q.toNat
      { toFun := fun u ↦ ((-1 : k) ^ n) • (u.1 * ghostPath k (c.loopPow n))
        map_add' := fun a b ↦ by simp only [Submodule.coe_add, add_mul, smul_add]
        map_smul' := fun r a ↦ by
          simp only [Submodule.coe_smul_of_tower, smul_mul_assoc, RingHom.id_apply]
          rw [smul_comm] }
    else
      let m : ℕ := (-q).toNat
      { toFun := fun u ↦ ((-1 : k) ^ m) • (realPath k (c.loopPow m) * u.1)
        map_add' := fun a b ↦ by simp only [Submodule.coe_add, mul_add, smul_add]
        map_smul' := fun r a ↦ by
          simp only [Submodule.coe_smul_of_tower, mul_smul_comm, RingHom.id_apply]
          rw [smul_comm] }
  else 0

private noncomputable def exitlessAltMap {v : V} (c : Path v v) :
    NonUnitalLeavittPathAlgebra k V →ₗ[k] NonUnitalLeavittPathAlgebra k V :=
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap (grade k V)) (isInternal_grade k V)
  (DirectSum.toModule k ℤ (NonUnitalLeavittPathAlgebra k V) (exitlessAltPiece k c)).comp
    E.symm.toLinearMap

private theorem exitlessAltMap_of_mem_grade {v : V} (c : Path v v) {d : ℤ}
    {x : NonUnitalLeavittPathAlgebra k V} (hx : x ∈ grade k V d) :
    exitlessAltMap k c x = exitlessAltPiece k c d ⟨x, hx⟩ := by
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap (grade k V)) (isInternal_grade k V)
  have hsymm : E.symm x = DirectSum.lof k ℤ (fun n ↦ grade k V n) d ⟨x, hx⟩ := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (grade k V) d ⟨x, hx⟩).symm
  change DirectSum.toModule k ℤ _ (exitlessAltPiece k c) (E.symm x) = _
  rw [hsymm, DirectSum.toModule_lof]

private theorem exitlessAltMap_ghostPath_loopPow {v : V} {c : Path v v}
    (hc : c.IsCycle) (m : ℕ) :
    exitlessAltMap k c (ghostPath k (c.loopPow m)) = ((-1 : k) ^ m) • vertex k v := by
  have hmem := ghostPath_mem_grade k (c.loopPow m)
  rw [Path.length_loopPow] at hmem
  rw [exitlessAltMap_of_mem_grade k c hmem]
  have hL_pos : (0 : ℤ) < (c.length : ℤ) := Int.natCast_pos.mpr hc.length_pos
  have hL_ne : (c.length : ℤ) ≠ 0 := ne_of_gt hL_pos
  have hd_eq : -((m * c.length : ℕ) : ℤ) = (-(m : ℤ)) * (c.length : ℤ) := by push_cast; ring
  have hdvd : (c.length : ℤ) ∣ -((m * c.length : ℕ) : ℤ) := ⟨-(m : ℤ), by rw [hd_eq, mul_comm]⟩
  have hdiv : (-((m * c.length : ℕ) : ℤ)) / (c.length : ℤ) = -(m : ℤ) := by
    rw [hd_eq, Int.mul_ediv_cancel _ hL_ne]
  simp only [exitlessAltPiece, hdvd, ite_true]
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · have hq_neg : ¬ (0 : ℤ) ≤ (-((m * c.length : ℕ) : ℤ)) / (c.length : ℤ) := by
      rw [hdiv]; omega
    simp only [hq_neg, ite_false, LinearMap.coe_mk, AddHom.coe_mk]
    have htoNat : (-((-((m * c.length : ℕ) : ℤ)) / (c.length : ℤ))).toNat = m := by
      rw [hdiv, neg_neg, Int.toNat_natCast]
    rw [htoNat, realPath_mul_ghostPath_self]

private theorem exitlessAltMap_realPath_loopPow {v : V} {c : Path v v}
    (hc : c.IsCycle) (n : ℕ) :
    exitlessAltMap k c (realPath k (c.loopPow n)) = ((-1 : k) ^ n) • vertex k v := by
  have hmem := realPath_mem_grade k (c.loopPow n)
  rw [Path.length_loopPow] at hmem
  rw [exitlessAltMap_of_mem_grade k c hmem]
  have hL_pos : (0 : ℤ) < (c.length : ℤ) := Int.natCast_pos.mpr hc.length_pos
  have hL_ne : (c.length : ℤ) ≠ 0 := ne_of_gt hL_pos
  have hd_eq : ((n * c.length : ℕ) : ℤ) = (n : ℤ) * (c.length : ℤ) := by push_cast; rfl
  have hdvd : (c.length : ℤ) ∣ ((n * c.length : ℕ) : ℤ) := ⟨(n : ℤ), by rw [hd_eq, mul_comm]⟩
  have hdiv : (((n * c.length : ℕ) : ℤ)) / (c.length : ℤ) = (n : ℤ) := by
    rw [hd_eq, Int.mul_ediv_cancel _ hL_ne]
  have hq_nonneg : (0 : ℤ) ≤ (((n * c.length : ℕ) : ℤ)) / (c.length : ℤ) := by rw [hdiv]; omega
  simp only [exitlessAltPiece, hdvd, hq_nonneg, ite_true, LinearMap.coe_mk, AddHom.coe_mk]
  have htoNat : ((((n * c.length : ℕ) : ℤ)) / (c.length : ℤ)).toNat = n := by
    rw [hdiv, Int.toNat_natCast]
  rw [htoNat, realPath_mul_ghostPath_self]

private theorem exitlessAltMap_mul_gen_eq_zero {v : V} {c : Path v v}
    (hc : c.IsCycle) (hno : ¬ c.HasExit) {x y : NonUnitalLeavittPathAlgebra k V}
    (hx : x ∈ exitlessCornerSpan k c) (hy : y ∈ exitlessCornerSpan k c) :
    exitlessAltMap k c (x * (vertex k v + ghostPath k c) * y) = 0 := by
  have hcomm_one : ∀ z ∈ exitlessCornerSpan k c,
      z * (vertex k v + ghostPath k c) = (vertex k v + ghostPath k c) * z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨m, rfl⟩ | ⟨n, rfl⟩
      · rw [mul_add, add_mul, ghostPath_mul_vertex, vertex_mul_ghostPath]
        have hc1 : ghostPath k c = ghostPath k (c.loopPow 1) := by simp
        rw [hc1, ← ghostPath_comp, ← ghostPath_comp, ← Path.loopPow_add, ← Path.loopPow_add,
          Nat.add_comm]
      · rw [mul_add, add_mul, realPath_mul_vertex, vertex_mul_realPath]
        have hc1 : ghostPath k c = ghostPath k (c.loopPow 1) := by simp
        rw [hc1, realPath_loopPow_mul_ghostPath_loopPow k 1 n,
          ghostPath_loopPow_mul_realPath_loopPow k hno 1 n]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul, ih₁, ih₂, ← mul_add]
    | smul r _ _ ih => rw [smul_mul_assoc, mul_smul_comm, ih]
  have hrew : x * (vertex k v + ghostPath k c) * y = (x * y) * (vertex k v + ghostPath k c) := by
    rw [mul_assoc, ← hcomm_one y hy, ← mul_assoc]
  rw [hrew]
  have hxy : x * y ∈ exitlessCornerSpan k c := mul_mem_exitlessCornerSpan k hno hx hy
  generalize x * y = z at hxy ⊢
  induction hxy using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨m, rfl⟩ | ⟨n, rfl⟩
    · have h1 : ghostPath k (c.loopPow m) * (vertex k v + ghostPath k c) =
          ghostPath k (c.loopPow m) + ghostPath k (c.loopPow (m + 1)) := by
        rw [mul_add, ghostPath_mul_vertex, ← ghostPath_comp, ← Path.loopPow_succ]
      rw [h1, map_add, exitlessAltMap_ghostPath_loopPow k hc m,
        exitlessAltMap_ghostPath_loopPow k hc (m + 1), ← add_smul]
      have h0 : (-1 : k) ^ m + (-1 : k) ^ (m + 1) = 0 := by ring
      rw [h0, zero_smul]
    · cases n with
      | zero =>
        have h1 : realPath k (c.loopPow 0) * (vertex k v + ghostPath k c) =
            ghostPath k (c.loopPow 0) + ghostPath k (c.loopPow 1) := by
          simp [Path.loopPow_zero, mul_add]
        rw [h1, map_add, exitlessAltMap_ghostPath_loopPow k hc 0,
          exitlessAltMap_ghostPath_loopPow k hc 1, ← add_smul]
        have h0 : (-1 : k) ^ 0 + (-1 : k) ^ 1 = 0 := by ring
        rw [h0, zero_smul]
      | succ n' =>
        have h1 : realPath k (c.loopPow (n' + 1)) * (vertex k v + ghostPath k c) =
            realPath k (c.loopPow (n' + 1)) + realPath k (c.loopPow n') := by
          rw [mul_add, realPath_mul_vertex]
          congr 1
          have hc1 : ghostPath k c = ghostPath k (c.loopPow 1) := by simp
          rw [hc1, realPath_loopPow_mul_ghostPath_loopPow k 1 (n' + 1)]
          by_cases hn' : n' = 0
          · subst hn'
            simp [Path.loopPow_zero]
          · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
        rw [h1, map_add, exitlessAltMap_realPath_loopPow k hc (n' + 1),
          exitlessAltMap_realPath_loopPow k hc n', ← add_smul]
        have h0 : (-1 : k) ^ (n' + 1) + (-1 : k) ^ n' = 0 := by ring
        rw [h0, zero_smul]
  | zero => rw [zero_mul, map_zero]
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, add_zero]
  | smul r _ _ ih => rw [smul_mul_assoc, map_smul, ih, smul_zero]

/-- **Exitless cycle ideal properness**: if `c : Path v v` is an exitless cycle and `k` is
nontrivial, then `vertex k v + ghostPath k c ≠ 0` and
`vertex k v ∉ TwoSidedIdeal.span {vertex k v + ghostPath k c}`. -/
theorem vertex_notMem_span_vertex_add_ghostPath [Nontrivial k] {v : V} {c : Path v v}
    (hc : c.IsCycle) (hno : ¬ c.HasExit) :
    vertex k v + ghostPath k c ≠ 0 ∧
      vertex k v ∉ TwoSidedIdeal.span {vertex k v + ghostPath k c} := by
  let α := vertex k v + ghostPath k c
  have hα_ne : α ≠ 0 := by
    intro h0
    have hp := congrArg (gradeProj k V 0) h0
    rw [map_zero, map_add, gradeProj_of_mem k V (vertex_mem_grade_zero k v) 0, ite_eq_left rfl,
      gradeProj_of_mem k V (ghostPath_mem_grade k c) 0,
      ite_eq_right (by have := hc.length_pos; omega), add_zero] at hp
    exact vertex_ne_zero k v hp
  refine ⟨hα_ne, fun hv_mem ↦ ?_⟩
  rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure_nonunital] at hv_mem
  have hv_in : vertex k v ∈ exitlessCornerSpan k c :=
    Submodule.subset_span (Or.inl ⟨0, by rw [Path.loopPow_zero, ghostPath_nil]⟩)
  have hα_abs : vertex k v * α * vertex k v = α := by
    dsimp only [α]
    rw [mul_add, add_mul, vertex_mul_self, vertex_mul_self, vertex_mul_ghostPath,
      ghostPath_mul_vertex]
  let Sα : Set (NonUnitalLeavittPathAlgebra k V) := {α}
  let U : Set (NonUnitalLeavittPathAlgebra k V) := Set.univ
  have hkill : ∀ z ∈ AddSubgroup.closure
      (Sα ∪ Sα * U ∪ U * Sα ∪ U * Sα * U),
      exitlessAltMap k c (vertex k v * z * vertex k v) = 0 := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem w hw =>
      rcases hw with ((rfl | ⟨_, rfl, b, -, rfl⟩) | ⟨a, -, _, rfl, rfl⟩) |
          ⟨_, ⟨a, -, _, rfl, rfl⟩, b, -, rfl⟩
      · have h1 : vertex k v * α * vertex k v =
            vertex k v * (vertex k v + ghostPath k c) * vertex k v := rfl
        rw [h1]
        exact exitlessAltMap_mul_gen_eq_zero k hc hno hv_in hv_in
      · have h1 : vertex k v * (α * b) * vertex k v =
            vertex k v * (vertex k v + ghostPath k c) * (vertex k v * b * vertex k v) :=
          calc vertex k v * (α * b) * vertex k v
            _ = vertex k v * ((vertex k v * α * vertex k v) * b) * vertex k v := by rw [hα_abs]
            _ = vertex k v * α * (vertex k v * b * vertex k v) := by
              simp only [← mul_assoc, vertex_mul_self]
        rw [h1]
        exact exitlessAltMap_mul_gen_eq_zero k hc hno hv_in
          (corner_mem_exitlessCornerSpan k hc hno b)
      · have h1 : vertex k v * (a * α) * vertex k v =
            (vertex k v * a * vertex k v) * (vertex k v + ghostPath k c) * vertex k v :=
          calc vertex k v * (a * α) * vertex k v
            _ = vertex k v * (a * (vertex k v * α * vertex k v)) * vertex k v := by rw [hα_abs]
            _ = (vertex k v * a * vertex k v) * α * vertex k v := by
              simp only [mul_assoc, vertex_mul_self]
        rw [h1]
        exact exitlessAltMap_mul_gen_eq_zero k hc hno
          (corner_mem_exitlessCornerSpan k hc hno a) hv_in
      · have h1 : vertex k v * (a * α * b) * vertex k v =
            (vertex k v * a * vertex k v) * (vertex k v + ghostPath k c) *
              (vertex k v * b * vertex k v) :=
          calc vertex k v * (a * α * b) * vertex k v
            _ = vertex k v * (a * (vertex k v * α * vertex k v) * b) * vertex k v := by
              rw [hα_abs]
            _ = (vertex k v * a * vertex k v) * α * (vertex k v * b * vertex k v) := by
              simp only [← mul_assoc]
        rw [h1]
        exact exitlessAltMap_mul_gen_eq_zero k hc hno
          (corner_mem_exitlessCornerSpan k hc hno a)
          (corner_mem_exitlessCornerSpan k hc hno b)
    | zero => rw [mul_zero, zero_mul, map_zero]
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add, add_mul, map_add, ih₁, ih₂, add_zero]
    | neg _ _ ih => rw [mul_neg, neg_mul, map_neg, ih, neg_zero]
  have hzero := hkill (vertex k v) hv_mem
  rw [vertex_mul_self, vertex_mul_self] at hzero
  have hone : exitlessAltMap k c (vertex k v) = vertex k v := by
    simpa using exitlessAltMap_ghostPath_loopPow k hc 0
  rw [hone] at hzero
  exact vertex_ne_zero k v hzero

/-- **Necessity of Condition (L)**: if `NonUnitalLeavittPathAlgebra k V` is a simple ring, then
every cycle in `V` has an exit (`EveryCycleHasExit V`). -/
theorem everyCycleHasExit_of_isSimpleRing [IsSimpleRing (NonUnitalLeavittPathAlgebra k V)] :
    EveryCycleHasExit V := by
  have _ : Nontrivial (NonUnitalLeavittPathAlgebra k V) := IsSimpleRing.instNontrivial
  have _ : Nontrivial k := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (NonUnitalLeavittPathAlgebra k V)
    apply hxy
    calc x = (1 : k) • x := (one_smul k x).symm
      _ = (0 : k) • x := by rw [h10]
      _ = 0 := zero_smul k x
      _ = (0 : k) • y := (zero_smul k y).symm
      _ = (1 : k) • y := by rw [← h10]
      _ = y := one_smul k y
  intro v c hc
  by_contra hno
  obtain ⟨hα_ne, hv_not⟩ := vertex_notMem_span_vertex_add_ghostPath k hc hno
  let J := TwoSidedIdeal.span {vertex k v + ghostPath k c}
  rcases eq_bot_or_eq_top J with hbot | htop
  · have hmem : vertex k v + ghostPath k c ∈ J := TwoSidedIdeal.subset_span rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    exact hα_ne hmem
  · exact hv_not (by change vertex k v ∈ J; rw [htop]; trivial)

end ExitlessCycleIdeal

end PaperLib.Quiver.NonUnitalLeavittPathAlgebra
