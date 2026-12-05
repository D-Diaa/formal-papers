module

public import PaperLib.Algebra.GraphAlgebra.HereditaryIdeal
public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Reduction
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Lattice.Nat

import TauCeti.RepresentationTheory.Quiver.FirstArrow

/-!
# Hereditary-Saturated Closures, Quotient Quivers, Disjoint Cycles, and Comet Graphs

Combinatorial quiver theory for hereditary-saturated closures, complement quotient quivers,
graphs with disjoint cycles, chains of cycle classes, and comet graphs:

1. **Hereditary-saturated closure and saturation layers**: `saturationLayer`,
   `coe_hereditarySaturatedClosure_eq_iUnion`, and path-absorption laws for
   `Quiver.hereditarySaturatedClosure`.
2. **Complement quotient correspondence and sink preservation**: `HereditarySaturatedSet.quotient`,
   `HereditarySaturatedSet.complOrderIso`, `ComplSubquiver.doubleQuotientToCompl` /
   `complToDoubleQuotient`, sink-freeness preservation, and `sinkEquivComplSubquiverOfNoExitCycles`.
3. **Disjoint cycles and cycle classes**: `HasDisjointCycles`, `BasedCycle`, `IsRotation`,
   `CycleClass` (`vertices`, `HasExit`, `Reaches`, `ReachesSink`),
   `basedCycleEquivComplSubquiverOfSinks`, `cycleClassEquivComplSubquiverOfSinks`, disjointness,
   strict-order properties, and finiteness.
4. **Chains of cycles, maximal chain invariants, and comet graphs**: `IsCycleChain`,
   `IsExitCycleChain`, `IsSinkCycleChain`, `maxCycleChainLength`, `maxExitCycleChainLength`,
   `maxSinkCycleChainLength`, the exit/sink maximal-chain equivalence and integer maximum formula,
   `IsMultiHeadedComet`, `IsComet`, finite sink-free characterizations, and nontrivial witnesses.

## Main declarations

* `Quiver.saturationLayer`, `Quiver.hereditarySaturatedClosure_mono`,
  `Quiver.hereditarySaturatedClosure_eq_self`, `Quiver.hereditarySaturatedClosure_coe`,
  `Quiver.coe_hereditarySaturatedClosure_eq_iUnion`,
  `Quiver.exists_path_mem_of_mem_hereditarySaturatedClosure`,
  `Quiver.forall_path_exists_path_mem_of_mem_hereditarySaturatedClosure`,
  `Quiver.exists_length_forall_path_mem_of_mem_hereditarySaturatedClosure`.
* `Quiver.HereditarySaturatedSet.quotient`, `Quiver.HereditarySaturatedSet.complOrderIso`,
  `Quiver.ComplSubquiver.doubleQuotientToCompl`, `Quiver.ComplSubquiver.complToDoubleQuotient`,
  `Quiver.hasNoSinks_complSubquiver_of_hasNoSinks`,
  `Quiver.hasNoSinks_complSubquiver_of_sinks_subset`,
  `Quiver.sinkEquivComplSubquiverOfNoExitCycles`.
* `Quiver.HasDisjointCycles`, `Quiver.BasedCycle`, `Quiver.CycleClass`,
  `Quiver.basedCycleEquivComplSubquiverOfSinks`, `Quiver.cycleClassEquivComplSubquiverOfSinks`,
  `Quiver.HasDisjointCycles.disjoint_vertices`, `Quiver.HasDisjointCycles.reaches_asymm`,
  `Quiver.HasDisjointCycles.reaches_trans`, `Quiver.HasDisjointCycles.finite_cycleClass`.
* `Quiver.IsCycleChain`, `Quiver.IsExitCycleChain`, `Quiver.IsSinkCycleChain`,
  `Quiver.maxCycleChainLength`, `Quiver.maxExitCycleChainLength`,
  `Quiver.maxSinkCycleChainLength`,
  `Quiver.HasDisjointCycles.maxExitCycleChainLength_eq_iff_maxSinkCycleChainLength_eq`,
  `Quiver.HasDisjointCycles.max_two_mul_cycleChain_eq_ite`,
  `Quiver.HasDisjointCycles.hasExit_iff_exists_reaches`, `Quiver.IsMultiHeadedComet`,
  `Quiver.IsComet`, `Quiver.hasDisjointCycles_of_forall_not_hasExit`,
  `Quiver.HasDisjointCycles.maxCycleChainLength_le_one_iff_isMultiHeadedComet`,
  `Quiver.HasDisjointCycles.maxCycleChainLength_eq_zero_iff_isEmpty`.
-/

public section
universe u v
namespace Quiver

/-! ### 1. Hereditary-saturated closure, saturation layers, and path absorption -/
section HereditarySaturatedClosure
variable {V : Type u} [Quiver.{v} V]

/-- `hereditarySaturatedClosure` is monotone with respect to subset inclusion. -/
theorem hereditarySaturatedClosure_mono {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    hereditarySaturatedClosure S₁ ≤ hereditarySaturatedClosure S₂ :=
  hereditarySaturatedClosure_le_iff.mpr (h.trans (subset_hereditarySaturatedClosure S₂))

/-- The hereditary-saturated closure of a hereditary-saturated set `S` is `ofSet S hS`. -/
theorem hereditarySaturatedClosure_eq_self {S : Set V} (hS : IsHereditarySaturated S) :
    hereditarySaturatedClosure S = HereditarySaturatedSet.ofSet S hS :=
  le_antisymm (hereditarySaturatedClosure_le_iff.mpr Set.Subset.rfl)
    (subset_hereditarySaturatedClosure S)

@[simp] theorem hereditarySaturatedClosure_coe (H : HereditarySaturatedSet V) :
    hereditarySaturatedClosure (H : Set V) = H :=
  hereditarySaturatedClosure_eq_self H.isHereditarySaturated

/-- The `n`-th saturation layer built recursively from `S : Set V`. -/
@[expose] def saturationLayer (S : Set V) : ℕ → Set V
  | 0 => S
  | n + 1 =>
    saturationLayer S n ∪ {v : V | IsRegularVertex v ∧ ∀ s : Star v, s.1 ∈ saturationLayer S n}

@[simp, grind =] theorem saturationLayer_zero (S : Set V) : saturationLayer S 0 = S := (rfl)

@[simp, grind =] theorem saturationLayer_succ (S : Set V) (n : ℕ) :
    saturationLayer S (n + 1) =
      saturationLayer S n ∪ {v : V | IsRegularVertex v ∧ ∀ s : Star v, s.1 ∈ saturationLayer S n} :=
  (rfl)

/-- Saturation layers form a monotone chain in `ℕ`. -/
theorem saturationLayer_mono (S : Set V) : Monotone (saturationLayer S) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

/-- Every saturation layer of a hereditary set is hereditary. -/
theorem isHereditarySet_saturationLayer {S : Set V} (hS : IsHereditarySet S) (n : ℕ) :
    IsHereditarySet (saturationLayer S n) := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rintro u v (hu | ⟨_, hall⟩) ⟨e⟩
    · exact Or.inl (ih hu ⟨e⟩)
    · exact Or.inl (hall ⟨v, e⟩)

/-- The countable union of all saturation layers of a hereditary set is hereditary and saturated. -/
theorem isHereditarySaturated_iUnion_saturationLayer {S : Set V} (hS : IsHereditarySet S) :
    IsHereditarySaturated (⋃ n, saturationLayer S n) := by
  refine ⟨fun u v hu he ↦ ?_, fun u hu hs ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨n, isHereditarySet_saturationLayer hS n hn he⟩
  · classical
    have _ : Finite (Star u) := hu.2; let _ := Fintype.ofFinite (Star u)
    choose f hf using fun s : Star u ↦ Set.mem_iUnion.mp (hs s)
    refine Set.mem_iUnion.mpr ⟨Finset.univ.sup f + 1, Or.inr ⟨hu, fun s ↦ ?_⟩⟩
    exact saturationLayer_mono S (Finset.le_sup (f := f) (Finset.mem_univ s)) (hf s)

/-- The hereditary-saturated closure of a hereditary set `S` is the union of its saturation
layers. -/
theorem coe_hereditarySaturatedClosure_eq_iUnion {S : Set V} (hS : IsHereditarySet S) :
    (hereditarySaturatedClosure S : Set V) = ⋃ n, saturationLayer S n := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun n ↦ ?_)
  · let K : HereditarySaturatedSet V :=
      HereditarySaturatedSet.ofSet (⋃ n, saturationLayer S n)
        (isHereditarySaturated_iUnion_saturationLayer hS)
    exact (hereditarySaturatedClosure_le_iff (H := K)).mpr fun v hv ↦ Set.mem_iUnion.mpr ⟨0, hv⟩
  · induction n with
    | zero => exact subset_hereditarySaturatedClosure S
    | succ n ih =>
      exact Set.union_subset ih fun v ⟨hreg, hall⟩ ↦
        (hereditarySaturatedClosure S).mem_of_star hreg fun s ↦ ih (hall s)

private lemma exists_path_mem_of_mem_saturationLayer {S : Set V} (n : ℕ) {v : V}
    (hv : v ∈ saturationLayer S n) : ∃ (w : V) (_ : Path v w), w ∈ S := by
  induction n generalizing v with
  | zero => exact ⟨v, Path.nil, hv⟩
  | succ n ih =>
    rcases hv with hv | ⟨hreg, hall⟩
    · exact ih hv
    · obtain ⟨⟨b, e⟩⟩ := hreg.1; obtain ⟨w, q, hw⟩ := ih (hall ⟨b, e⟩)
      exact ⟨w, e.toPath.comp q, hw⟩

/-- Every vertex in the hereditary-saturated closure of a hereditary set `S` reaches a vertex in
`S`. -/
theorem exists_path_mem_of_mem_hereditarySaturatedClosure {S : Set V} (hS : IsHereditarySet S)
    {v : V} (hv : v ∈ hereditarySaturatedClosure S) : ∃ (w : V) (_ : Path v w), w ∈ S := by
  have hv' : v ∈ (hereditarySaturatedClosure S : Set V) := hv
  rw [coe_hereditarySaturatedClosure_eq_iUnion hS, Set.mem_iUnion] at hv'
  obtain ⟨n, hn⟩ := hv'; exact exists_path_mem_of_mem_saturationLayer n hn

/-- Every vertex reachable from a vertex in `hereditarySaturatedClosure S` (for hereditary `S`)
still reaches a vertex in `S`. -/
theorem forall_path_exists_path_mem_of_mem_hereditarySaturatedClosure {S : Set V}
    (hS : IsHereditarySet S) {v : V} (hv : v ∈ hereditarySaturatedClosure S) {u : V}
    (p : Path v u) : ∃ (w : V) (_ : Path u w), w ∈ S :=
  exists_path_mem_of_mem_hereditarySaturatedClosure hS
    ((hereditarySaturatedClosure S).mem_of_path hv p)

private lemma firstArrow_of_length_pos {u w : V} (p : Path u w) (hp : 0 < p.length) :
    ∃ (b : V) (e : u ⟶ b) (q : Path b w), e.toPath.comp q = p := by
  cases hsplit : TauCeti.pathFirstArrowEquiv u w p with
  | inl h =>
    obtain ⟨rfl⟩ := h
    have hnil : p = Path.nil := by
      simpa [hsplit] using ((TauCeti.pathFirstArrowEquiv u u).left_inv p).symm
    subst hnil; simp at hp
  | inr s =>
    obtain ⟨b, e, q⟩ := s
    exact ⟨b, e, q, by simpa [hsplit] using (TauCeti.pathFirstArrowEquiv u w).left_inv p⟩

private lemma mem_of_mem_saturationLayer_of_le_length {S : Set V} (hS : IsHereditarySet S) (n : ℕ)
    {v : V} (hv : v ∈ saturationLayer S n) {w : V} (p : Path v w) (hp : n ≤ p.length) :
    w ∈ S := by
  induction n generalizing v with
  | zero => exact hS.mem_of_path hv p
  | succ n ih =>
    rcases hv with hv | ⟨_, hall⟩
    · exact ih hv p (Nat.le_of_succ_le hp)
    · obtain ⟨b, e, q, hp_eq⟩ := firstArrow_of_length_pos p (by omega)
      have hlen := congrArg Path.length hp_eq
      simp only [Path.length_comp, Path.length_toPath] at hlen; exact ih (hall ⟨b, e⟩) q (by omega)

/-- For hereditary `S` and `v ∈ hereditarySaturatedClosure S`, there exists a length threshold `l`
such that every path of length at least `l` starting at `v` ends in `S`. -/
theorem exists_length_forall_path_mem_of_mem_hereditarySaturatedClosure {S : Set V}
    (hS : IsHereditarySet S) {v : V} (hv : v ∈ hereditarySaturatedClosure S) :
    ∃ l : ℕ, ∀ {w : V} (p : Path v w), l ≤ p.length → w ∈ S := by
  have hv' : v ∈ (hereditarySaturatedClosure S : Set V) := hv
  rw [coe_hereditarySaturatedClosure_eq_iUnion hS, Set.mem_iUnion] at hv'
  obtain ⟨n, hn⟩ := hv'; exact ⟨n, fun p hp ↦ mem_of_mem_saturationLayer_of_le_length hS n hn p hp⟩
end HereditarySaturatedClosure

/-! ### 2. Complement quotient correspondence and sink preservation -/
section QuotientCorrespondence
variable {V : Type u} [Quiver.{v} V]

namespace HereditarySaturatedSet
/-- For a row-finite quiver `V` and hereditary saturated sets `H ≤ K`, the image of `K` in
`ComplSubquiver (H : Set V)` is hereditary and saturated. -/
@[expose] def quotient (hrow : IsRowFinite V) (H K : HereditarySaturatedSet V) (hHK : H ≤ K) :
    HereditarySaturatedSet (ComplSubquiver (H : Set V)) :=
  ofSet {u : ComplSubquiver (H : Set V) | u.1 ∈ K} <| by
    refine ⟨fun _ _ hu ⟨e⟩ ↦ K.mem_of_hom hu e, fun u hu hs ↦ ?_⟩
    refine K.mem_of_star ((H.isRegularVertex_complSubquiver_iff hrow u).mp hu) fun t ↦ ?_
    by_cases ht : t.1 ∈ H
    · exact hHK ht
    · exact hs ⟨⟨t.1, ht⟩, t.2⟩

lemma quotient_def (hrow : IsRowFinite V) (H K : HereditarySaturatedSet V) (hHK : H ≤ K) :
    (quotient hrow H K hHK : Set (ComplSubquiver (H : Set V))) =
      {u : ComplSubquiver (H : Set V) | u.1 ∈ K} := (rfl)

@[simp, grind =] theorem mem_quotient_iff (hrow : IsRowFinite V) (H K : HereditarySaturatedSet V)
    (hHK : H ≤ K) {u : ComplSubquiver (H : Set V)} : u ∈ quotient hrow H K hHK ↔ u.1 ∈ K := Iff.rfl

/-- Pull a hereditary saturated set `L` of `ComplSubquiver (H : Set V)` back to a hereditary
saturated superset of `H` in a row-finite quiver `V`. -/
@[expose] def liftCompl (hrow : IsRowFinite V) (H : HereditarySaturatedSet V)
    (L : HereditarySaturatedSet (ComplSubquiver (H : Set V))) : HereditarySaturatedSet V :=
  ofSet {v : V | ∀ hv : v ∉ H, (⟨v, hv⟩ : ComplSubquiver (H : Set V)) ∈ L} <| by
    refine ⟨fun u v hu ⟨e⟩ hv ↦ ?_, fun u hu hs huH ↦ ?_⟩
    · have huH : u ∉ H := fun hu' ↦ hv (H.mem_of_hom hu' e)
      exact L.mem_of_hom (hu huH) (ComplSubquiver.ofHom huH hv e)
    · let u' : ComplSubquiver (H : Set V) := ⟨u, huH⟩
      exact L.mem_of_star ((H.isRegularVertex_complSubquiver_iff hrow u').mpr hu)
        fun s ↦ hs (ComplSubquiver.starEmbedding u' s) s.1.2

@[simp, grind =] theorem mem_liftCompl_iff (hrow : IsRowFinite V) (H : HereditarySaturatedSet V)
    (L : HereditarySaturatedSet (ComplSubquiver (H : Set V))) {v : V} :
    v ∈ liftCompl hrow H L ↔ ∀ hv : v ∉ H, (⟨v, hv⟩ : ComplSubquiver (H : Set V)) ∈ L := Iff.rfl

/-- Every lifted hereditary saturated set contains `H`. -/
theorem le_liftCompl (hrow : IsRowFinite V) (H : HereditarySaturatedSet V)
    (L : HereditarySaturatedSet (ComplSubquiver (H : Set V))) : H ≤ liftCompl hrow H L :=
  fun _ hv hnot ↦ False.elim (hnot hv)

/-- **Quotient lattice correspondence**: for a row-finite quiver `V` and
`H : HereditarySaturatedSet V`, hereditary saturated supersets of `H` correspond
order-isomorphically to hereditary saturated vertex sets of `ComplSubquiver (H : Set V)`. -/
@[expose] def complOrderIso (hrow : IsRowFinite V) (H : HereditarySaturatedSet V) :
    {K : HereditarySaturatedSet V // H ≤ K} ≃o HereditarySaturatedSet (ComplSubquiver (H : Set V))
    where
  toFun K := quotient hrow H K.1 K.2
  invFun L := ⟨liftCompl hrow H L, le_liftCompl hrow H L⟩
  left_inv K := Subtype.ext <| ext fun v ↦ by
    by_cases hv : v ∈ H
    · exact ⟨fun _ ↦ K.2 hv, fun _ hnot ↦ False.elim (hnot hv)⟩
    · exact ⟨fun h ↦ h hv, fun h _ ↦ h⟩
  right_inv L := ext fun u ↦ ⟨fun h ↦ h u.2, fun h _ ↦ h⟩
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun hle v hv₁ ↦ ?_, fun hle _ hu ↦ hle hu⟩
    by_cases hv : v ∈ H
    · exact K₂.2 hv
    · exact hle (x := ⟨v, hv⟩) hv₁

@[simp, grind =] theorem complOrderIso_apply (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) (K : {K : HereditarySaturatedSet V // H ≤ K}) :
    complOrderIso hrow H K = quotient hrow H K.1 K.2 := (rfl)

@[simp, grind =] theorem complOrderIso_symm_apply (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) (L : HereditarySaturatedSet (ComplSubquiver (H : Set V))) :
    ((complOrderIso hrow H).symm L : HereditarySaturatedSet V) = liftCompl hrow H L := (rfl)
end HereditarySaturatedSet

namespace ComplSubquiver
/-- Canonical `Prefunctor` from the iterated complement subquiver to
`ComplSubquiver (K : Set V)`. -/
@[expose] def doubleQuotientToCompl (hrow : IsRowFinite V) {H K : HereditarySaturatedSet V}
    (hHK : H ≤ K) :
    ComplSubquiver ((HereditarySaturatedSet.complOrderIso hrow H ⟨K, hHK⟩ :
      HereditarySaturatedSet (ComplSubquiver (H : Set V))) : Set (ComplSubquiver (H : Set V))) ⥤q
      ComplSubquiver (K : Set V) where
  obj x := ⟨x.1.1, x.2⟩
  map e := e

/-- Inverse `Prefunctor` from `ComplSubquiver (K : Set V)` to the iterated complement subquiver. -/
@[expose] def complToDoubleQuotient (hrow : IsRowFinite V) {H K : HereditarySaturatedSet V}
    (hHK : H ≤ K) :
    ComplSubquiver (K : Set V) ⥤q
      ComplSubquiver ((HereditarySaturatedSet.complOrderIso hrow H ⟨K, hHK⟩ :
        HereditarySaturatedSet (ComplSubquiver (H : Set V))) : Set (ComplSubquiver (H : Set V)))
    where
  obj y := ⟨⟨y.1, fun hvH ↦ y.2 (hHK hvH)⟩, y.2⟩
  map e := e

@[simp] theorem doubleQuotientToCompl_comp_complToDoubleQuotient (hrow : IsRowFinite V)
    {H K : HereditarySaturatedSet V} (hHK : H ≤ K) :
    doubleQuotientToCompl hrow hHK ⋙q complToDoubleQuotient hrow hHK = 𝟭q _ := rfl

@[simp] theorem complToDoubleQuotient_comp_doubleQuotientToCompl (hrow : IsRowFinite V)
    {H K : HereditarySaturatedSet V} (hHK : H ≤ K) :
    complToDoubleQuotient hrow hHK ⋙q doubleQuotientToCompl hrow hHK = 𝟭q _ := rfl

/-- `ComplSubquiver.incl H` is injective on directed paths. -/
theorem incl_mapPath_injective (H : Set V) {u v : ComplSubquiver H} :
    Function.Injective ((incl H).mapPath (a := u) (b := v)) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil =>
    cases p₂ with | nil => rfl | cons _ _ =>
      have hl := congrArg Path.length h; rw [Prefunctor.length_mapPath,
        Prefunctor.length_mapPath] at hl; simp at hl
  | cons p₁' e₁ ih =>
    cases p₂ with
    | nil =>
      have hl := congrArg Path.length h; rw [Prefunctor.length_mapPath,
        Prefunctor.length_mapPath] at hl; simp at hl
    | cons p₂' e₂ =>
      simp only [Prefunctor.mapPath_cons] at h
      have hmid := Subtype.ext (Path.obj_eq_of_cons_eq_cons h); subst hmid
      have he : (incl H).map e₁ = (incl H).map e₂ := eq_of_heq (Path.hom_heq_of_cons_eq_cons h)
      rw [incl_map, incl_map] at he; rw [ih (eq_of_heq (Path.heq_of_cons_eq_cons h)), he]

/-- `ComplSubquiver.incl H` preserves and reflects vertex-simple cycles. -/
theorem isCycle_incl_mapPath_iff (H : Set V) {u : ComplSubquiver H} (c : Path u u) :
    ((incl H).mapPath c).IsCycle ↔ c.IsCycle := by
  rw [Path.isCycle_iff, Path.isCycle_iff, Prefunctor.length_mapPath, Prefunctor.vertices_mapPath,
    ← List.map_dropLast, List.nodup_map_iff (f := (incl H).obj) Subtype.val_injective]

/-- Lift a path `p : Path u v` whose vertices all avoid `H` into `ComplSubquiver H`. -/
@[expose] def liftPath (H : Set V) {u : V} : ∀ {v : V} (p : Path u v)
    (hp : ∀ x ∈ p.vertices, x ∉ H),
    Path (⟨u, hp u (Path.start_mem_vertices p)⟩ : ComplSubquiver H)
      ⟨v, hp v (Path.end_mem_vertices p)⟩
  | _, .nil, _ => Path.nil
  | _, .cons q e, hp =>
    let hq : ∀ x ∈ q.vertices, x ∉ H :=
      fun x hx ↦ hp x ((Path.mem_vertices_cons q e).mpr (Or.inl hx))
    (liftPath H q hq).cons (ofHom (hq _ (Path.end_mem_vertices q))
      (hp _ (Path.end_mem_vertices _)) e)

@[simp, grind =] theorem incl_mapPath_liftPath (H : Set V) {u v : V} (p : Path u v)
    (hp : ∀ x ∈ p.vertices, x ∉ H) : (incl H).mapPath (liftPath H p hp) = p := by
  induction p with
  | nil => rfl
  | cons q e ih => simp only [liftPath, Prefunctor.mapPath_cons, incl_map_ofHom]; rw [ih]; rfl
end ComplSubquiver

/-- Passing to the complement of any hereditary saturated set in a row-finite sink-free quiver
preserves sink-freeness. -/
theorem hasNoSinks_complSubquiver_of_hasNoSinks (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) (hns : HasNoSinks V) : HasNoSinks (ComplSubquiver (H : Set V)) :=
  fun u hu ↦ hns u.1 ((H.isSink_complSubquiver_iff hrow u).mp hu)

/-- If a hereditary saturated set `H` in a row-finite quiver `V` contains all sinks of `V`, then
`ComplSubquiver (H : Set V)` has no sinks. -/
theorem hasNoSinks_complSubquiver_of_sinks_subset (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) (hsinks : ∀ v : V, TauCeti.Quiver.IsSink v → v ∈ H) :
    HasNoSinks (ComplSubquiver (H : Set V)) :=
  fun u hu ↦ u.2 (hsinks u.1 ((H.isSink_complSubquiver_iff hrow u).mp hu))

/-- The set of all sinks of a quiver is hereditary. -/
theorem isHereditarySet_sinks : IsHereditarySet {v : V | TauCeti.Quiver.IsSink v} :=
  fun _ _ hu ⟨e⟩ ↦ (hu.isEmpty_hom _).elim e

private lemma noExit_firstArrow_eq {u v : V} {c : Path u u} (hc : c.IsCycle) (hno : ¬ c.HasExit)
    (e : u ⟶ v) : ∃ q : Path v u, e.toPath.comp q = c := by
  obtain ⟨x, f, q, hc_eq⟩ := firstArrow_of_length_pos c hc.length_pos
  have hstar : (⟨v, e⟩ : Star u) = ⟨x, f⟩ := by
    by_contra hne
    exact hno (hc_eq ▸ (Path.hasExit_comp f.toPath q).mpr
      (Or.inl ((Path.hasExit_toPath f).mpr ⟨v, e, hne⟩)))
  obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq he; exact ⟨q, hc_eq⟩

/-- The set of base vertices of cycles without exits is hereditary. -/
theorem isHereditarySet_noExitCycleBases :
    IsHereditarySet {v : V | ∃ c : Path v v, c.IsCycle ∧ ¬ c.HasExit} := by
  rintro u v ⟨c, hc, hno⟩ ⟨e⟩; obtain ⟨q, hc_eq⟩ := noExit_firstArrow_eq hc hno e
  refine ⟨q.comp e.toPath, (Path.isCycle_comp_comm e.toPath q).mp (hc_eq.symm ▸ hc), fun hx ↦ ?_⟩
  rw [Path.hasExit_comp, or_comm, ← Path.hasExit_comp, hc_eq] at hx; exact hno hx

/-- No sink belongs to the hereditary-saturated closure of the base vertices of exitless cycles. -/
theorem notMem_hereditarySaturatedClosure_noExitCycleBases_of_isSink {s : V}
    (hs : TauCeti.Quiver.IsSink s) :
    s ∉ hereditarySaturatedClosure {v : V | ∃ c : Path v v, c.IsCycle ∧ ¬ c.HasExit} := by
  intro hmem
  obtain ⟨_, p, _, hc, -⟩ :=
    exists_path_mem_of_mem_hereditarySaturatedClosure isHereditarySet_noExitCycleBases hmem
  obtain rfl := hs.eq_of_path p; exact hc.not_isSink hs

/-- In a row-finite quiver `V`, taking the complement of the hereditary-saturated closure of all
exitless-cycle vertices preserves sinks bijectively via `ComplSubquiver.incl`. -/
@[expose] def sinkEquivComplSubquiverOfNoExitCycles (hrow : IsRowFinite V) :
    {u : ComplSubquiver (hereditarySaturatedClosure
      {v : V | ∃ c : Path v v, c.IsCycle ∧ ¬ c.HasExit} : Set V) // TauCeti.Quiver.IsSink u} ≃
      {v : V // TauCeti.Quiver.IsSink v} where
  toFun u := ⟨u.1.1, ((hereditarySaturatedClosure _).isSink_complSubquiver_iff hrow u.1).mp u.2⟩
  invFun v :=
    ⟨⟨v.1, notMem_hereditarySaturatedClosure_noExitCycleBases_of_isSink v.2⟩,
      ((hereditarySaturatedClosure _).isSink_complSubquiver_iff hrow _).mpr v.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem sinkEquivComplSubquiverOfNoExitCycles_apply (hrow : IsRowFinite V)
    (u : {u : ComplSubquiver (hereditarySaturatedClosure
      {v : V | ∃ c : Path v v, c.IsCycle ∧ ¬ c.HasExit} : Set V) // TauCeti.Quiver.IsSink u}) :
    (sinkEquivComplSubquiverOfNoExitCycles hrow u).1 = u.1.1 := (rfl)

@[simp, grind =] theorem sinkEquivComplSubquiverOfNoExitCycles_symm_apply (hrow : IsRowFinite V)
    (v : {v : V // TauCeti.Quiver.IsSink v}) :
    ((sinkEquivComplSubquiverOfNoExitCycles hrow).symm v).1.1 = v.1 := (rfl)
end QuotientCorrespondence

/-! ### 3. Disjoint cycles, cycle classes, rotation equivalence, and cycle preservation -/
section DisjointCyclesAndCycleClasses
variable {V : Type u} [Quiver.{v} V]
variable (V) in
/-- A quiver `V` has *disjoint cycles* if every vertex is the base of at most one vertex-simple
cycle. -/
@[expose] def HasDisjointCycles : Prop :=
  ∀ (v : V) (c₁ c₂ : Path v v), c₁.IsCycle → c₂.IsCycle → c₁ = c₂

variable (V) in
lemma hasDisjointCycles_def :
    HasDisjointCycles V = ∀ (v : V) (c₁ c₂ : Path v v), c₁.IsCycle → c₂.IsCycle → c₁ = c₂ := (rfl)

@[simp, grind =] theorem hasDisjointCycles_iff :
    HasDisjointCycles V ↔ ∀ (v : V) (c₁ c₂ : Path v v), c₁.IsCycle → c₂.IsCycle → c₁ = c₂ := Iff.rfl

/-- Having disjoint cycles is inherited by every complement subquiver `ComplSubquiver H`. -/
theorem HasDisjointCycles.complSubquiver (h : HasDisjointCycles V) (H : Set V) :
    HasDisjointCycles (ComplSubquiver H) := fun u c₁ c₂ hc₁ hc₂ ↦
  ComplSubquiver.incl_mapPath_injective H <|
    h u.1 ((ComplSubquiver.incl H).mapPath c₁) ((ComplSubquiver.incl H).mapPath c₂)
      ((ComplSubquiver.isCycle_incl_mapPath_iff H c₁).mpr hc₁)
      ((ComplSubquiver.isCycle_incl_mapPath_iff H c₂).mpr hc₂)

variable (V) in
/-- The type of vertex-simple cycles in `V` equipped with their base vertex. -/
abbrev BasedCycle : Type (max u v) := Σ v : V, {c : Path v v // c.IsCycle}

private lemma path_eq_of_comp_eq_comp_of_length_eq {u x₁ x₂ w : V}
    {a₁ : Path u x₁} {b₁ : Path x₁ w} {a₂ : Path u x₂} {b₂ : Path x₂ w}
    (hcomp : a₁.comp b₁ = a₂.comp b₂) (hlen : a₁.length = a₂.length) :
    x₁ = x₂ ∧ HEq a₁ a₂ ∧ HEq b₁ b₂ := by
  induction b₁ with
  | nil =>
    cases b₂ with
    | nil => exact ⟨rfl, heq_of_eq hcomp, .rfl⟩
    | cons _ _ => have hl := congrArg Path.length hcomp; simp at hl; omega
  | cons _ e₁ ih =>
    cases b₂ with
    | nil => have hl := congrArg Path.length hcomp; simp at hl; omega
    | cons _ e₂ =>
      simp only [Path.comp_cons] at hcomp
      have hy := Path.obj_eq_of_cons_eq_cons hcomp; subst hy
      have he : e₁ = e₂ := eq_of_heq (Path.hom_heq_of_cons_eq_cons hcomp); subst he
      obtain ⟨hx, ha, hb⟩ := ih (eq_of_heq (Path.heq_of_cons_eq_cons hcomp))
      subst hx; cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, .rfl, .rfl⟩

namespace BasedCycle
/-- Two based cycles are equivalent under *cyclic rotation* if they decompose as `p.comp q` and
`q.comp p`. -/
@[expose] def IsRotation (c₁ c₂ : BasedCycle V) : Prop :=
  ∃ (p : Path c₁.1 c₂.1) (q : Path c₂.1 c₁.1), c₁.2.1 = p.comp q ∧ c₂.2.1 = q.comp p

@[simp, grind =] theorem isRotation_iff {c₁ c₂ : BasedCycle V} :
    IsRotation c₁ c₂ ↔
      ∃ (p : Path c₁.1 c₂.1) (q : Path c₂.1 c₁.1), c₁.2.1 = p.comp q ∧ c₂.2.1 = q.comp p := Iff.rfl

/-- Cyclic rotation on `BasedCycle V` is an equivalence relation. -/
theorem isRotation_equivalence : Equivalence (IsRotation (V := V)) where
  refl c := ⟨Path.nil, c.2.1, by simp, by simp⟩
  symm := fun ⟨p, q, h₁, h₂⟩ ↦ ⟨q, p, h₂, h₁⟩
  trans := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨p₁, q₁, h₁, h₂⟩ ⟨p₂, q₂, h₃, h₄⟩
    have hmid : q₁.comp p₁ = p₂.comp q₂ := h₂.symm.trans h₃
    rcases le_total q₁.length p₂.length with hle | hle
    · obtain ⟨_, r₁, r₂, rfl, hr₁⟩ := p₂.exists_eq_comp_of_le_length hle
      rw [Path.comp_assoc] at hmid
      obtain ⟨hw, hr, hp⟩ := path_eq_of_comp_eq_comp_of_length_eq hmid hr₁.symm
      subst hw; cases eq_of_heq hr; have hp₁ : p₁ = r₂.comp q₂ := eq_of_heq hp
      exact ⟨r₂, q₂.comp q₁, by rw [h₁, hp₁, Path.comp_assoc], by rw [h₄, Path.comp_assoc]⟩
    · obtain ⟨_, r₁, r₂, rfl, hr₁⟩ := q₁.exists_eq_comp_of_le_length hle
      rw [Path.comp_assoc] at hmid
      obtain ⟨hw, hr, hq⟩ := path_eq_of_comp_eq_comp_of_length_eq hmid hr₁
      subst hw; cases eq_of_heq hr; have hq₂ : r₂.comp p₁ = q₂ := eq_of_heq hq
      exact ⟨p₁.comp r₁, r₂, by rw [h₁, Path.comp_assoc], by rw [h₄, ← hq₂, Path.comp_assoc]⟩

variable (V) in
/-- The setoid of based cycles modulo cyclic rotation. -/
@[expose] def rotationSetoid : Setoid (BasedCycle V) := ⟨IsRotation, isRotation_equivalence⟩
end BasedCycle

variable (V) in
/-- Unbased *cycle classes* in `V`: vertex-simple cycles modulo cyclic rotation. -/
@[expose] def CycleClass : Type (max u v) := Quotient (BasedCycle.rotationSetoid V)

private lemma start_mem_dropLast_of_length_pos {u v : V} {p : Path u v} (hp : 0 < p.length) :
    u ∈ p.vertices.dropLast := by
  have h0 : 0 < p.vertices.dropLast.length := by
    rw [List.length_dropLast, Path.vertices_length]; omega
  have hm := List.getElem_mem h0; rwa [List.getElem_dropLast, Path.getElem_vertices_zero] at hm

private lemma mem_vertices_iff_mem_dropLast_of_length_pos {v : V} {c : Path v v}
    (hc : 0 < c.length) {x : V} : x ∈ c.vertices ↔ x ∈ c.vertices.dropLast := by
  conv_lhs => rw [← Path.dropLast_append_end_eq c]
  rw [List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ h.elim id fun hxv ↦ hxv ▸ start_mem_dropLast_of_length_pos hc, Or.inl⟩

namespace CycleClass
/-- Form the cycle class of a vertex-simple cycle `c : Path v v`. -/
@[expose] def mk {v : V} (c : Path v v) (hc : c.IsCycle) : CycleClass V :=
  Quotient.mk (BasedCycle.rotationSetoid V) ⟨v, c, hc⟩

/-- Two cycles define the same cycle class iff they are cyclic rotations of each other. -/
theorem mk_eq_mk_iff {v₁ v₂ : V} {c₁ : Path v₁ v₁} {c₂ : Path v₂ v₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) :
    mk c₁ hc₁ = mk c₂ hc₂ ↔ BasedCycle.IsRotation ⟨v₁, c₁, hc₁⟩ ⟨v₂, c₂, hc₂⟩ :=
  Quotient.eq (r := BasedCycle.rotationSetoid V)

/-- The set of vertices visited by a cycle class `C : CycleClass V`. -/
@[expose] def vertices (C : CycleClass V) : Set V :=
  Quotient.liftOn C (fun c ↦ {x : V | x ∈ c.2.1.vertices}) fun c₁ c₂ ⟨p, q, h₁, h₂⟩ ↦ by
    ext x; change x ∈ c₁.2.1.vertices ↔ x ∈ c₂.2.1.vertices
    rw [mem_vertices_iff_mem_dropLast_of_length_pos c₁.2.2.length_pos,
      mem_vertices_iff_mem_dropLast_of_length_pos c₂.2.2.length_pos, h₁, h₂, Path.vertices_comp,
      Path.vertices_comp, List.dropLast_append_of_ne_nil q.vertices_ne_nil,
      List.dropLast_append_of_ne_nil p.vertices_ne_nil]
    exact List.perm_append_comm.mem_iff

@[simp, grind =] theorem mem_vertices_mk {v : V} (c : Path v v) (hc : c.IsCycle) {x : V} :
    x ∈ (mk c hc).vertices ↔ x ∈ c.vertices := Iff.rfl

/-- The base vertex of a cycle belongs to its cycle class's vertex set. -/
theorem base_mem_vertices {v : V} (c : Path v v) (hc : c.IsCycle) : v ∈ (mk c hc).vertices :=
  Path.start_mem_vertices c

/-- Every cycle class visits at least one vertex. -/
theorem vertices_nonempty (C : CycleClass V) : C.vertices.Nonempty :=
  Quotient.inductionOn C fun c ↦ ⟨c.1, Path.start_mem_vertices c.2.1⟩

/-- Every vertex `u ∈ C.vertices` is the base vertex of a representative cycle of `C`. -/
theorem exists_rep_at {C : CycleClass V} {u : V} (hu : u ∈ C.vertices) :
    ∃ (c : Path u u) (hc : c.IsCycle), C = mk c hc := by
  induction C using Quotient.inductionOn with
  | h c₀ =>
    rcases c₀ with ⟨_, c₀, hc₀⟩; obtain ⟨p, q, hcomp⟩ := c₀.exists_eq_comp_of_mem_vertices hu
    have hrot : (q.comp p).IsCycle := (Path.isCycle_comp_comm p q).mp (hcomp ▸ hc₀)
    exact ⟨q.comp p, hrot, (mk_eq_mk_iff hc₀ hrot).mpr ⟨p, q, hcomp, rfl⟩⟩

/-- Any two vertices in the same cycle class reach each other. -/
theorem reachable_of_mem_vertices {C : CycleClass V} {u w : V} (hu : u ∈ C.vertices)
    (hw : w ∈ C.vertices) : Reachable u w := by
  obtain ⟨c, _, rfl⟩ := exists_rep_at hu
  obtain ⟨p, -, -⟩ := c.exists_eq_comp_of_mem_vertices hw; exact p.reachable

/-- No vertex lying on a cycle class is a sink. -/
theorem not_isSink_of_mem_vertices {C : CycleClass V} {u : V} (hu : u ∈ C.vertices) :
    ¬ TauCeti.Quiver.IsSink u := by obtain ⟨_, hc, rfl⟩ := exists_rep_at hu; exact hc.not_isSink

/-- A cycle class `C` *has an exit* if its representative cycles have an exit. -/
@[expose] def HasExit (C : CycleClass V) : Prop :=
  Quotient.liftOn C (fun c ↦ c.2.1.HasExit) fun c₁ c₂ ⟨p, q, h₁, h₂⟩ ↦ propext <| by
    rw [h₁, h₂, Path.hasExit_comp, Path.hasExit_comp, or_comm]

@[simp, grind =] theorem hasExit_mk {v : V} (c : Path v v) (hc : c.IsCycle) :
    (mk c hc).HasExit ↔ c.HasExit := Iff.rfl

/-- The vertex set of an exitless cycle class is hereditary. -/
theorem isHereditarySet_vertices_of_not_hasExit {C : CycleClass V} (hC : ¬ C.HasExit) :
    IsHereditarySet C.vertices := by
  rintro u w hu ⟨e⟩; obtain ⟨c, hc, rfl⟩ := exists_rep_at hu
  obtain ⟨q, hc_eq⟩ := noExit_firstArrow_eq hc hC e
  rw [mem_vertices_mk, ← hc_eq, Path.vertices_comp, List.mem_append]
  exact Or.inr (Path.start_mem_vertices q)

private lemma exists_comp_of_not_hasExit_of_le_length {u w w' : V} (p : Path u w)
    (hp : ¬ p.HasExit) (q : Path u w') (hlen : p.length ≤ q.length) :
    ∃ r : Path w w', q = p.comp r := by
  suffices ∀ (n : ℕ) {u w w' : V} (p : Path u w), p.length = n → ¬ p.HasExit →
      ∀ (q : Path u w'), n ≤ q.length → ∃ r : Path w w', q = p.comp r from
    this p.length p rfl hp q hlen
  intro n; induction n with
  | zero =>
    intro _ _ _ p hl _ q _; cases p with | nil => exact ⟨q, by simp⟩ | cons _ _ => simp at hl
  | succ n ih =>
    intro u w w' p hp_len hp q hq_len
    obtain ⟨x, e, p', rfl⟩ := firstArrow_of_length_pos p (by omega)
    obtain ⟨y, f, q', rfl⟩ := firstArrow_of_length_pos q (by omega)
    rw [Path.hasExit_comp, not_or] at hp
    have hstar : (⟨y, f⟩ : Star u) = ⟨x, e⟩ := by
      by_contra hne; exact hp.1 ((Path.hasExit_toPath e).mpr ⟨y, f, hne⟩)
    obtain ⟨rfl, hf⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq hf
    simp only [Path.length_comp, Path.length_toPath] at hp_len hq_len
    obtain ⟨r, rfl⟩ := ih p' (by omega) hp.2 q' (by omega); exact ⟨r, (Path.comp_assoc _ _ _).symm⟩

private lemma comp_right_eq_nil_of_isCycle {v : V} {p q : Path v v}
    (hp : 0 < p.length) (hpq : (p.comp q).IsCycle) : q = Path.nil := by
  have hnd := hpq.2
  rw [Path.vertices_comp, List.dropLast_append_of_ne_nil q.vertices_ne_nil,
    List.nodup_append] at hnd
  refine (Path.length_eq_zero_iff q).mp ?_; by_contra hqpos
  exact hnd.2.2 v (start_mem_dropLast_of_length_pos hp) v
    (start_mem_dropLast_of_length_pos (Nat.pos_of_ne_zero hqpos)) rfl

private lemma eq_of_not_hasExit_isCycle {v : V} {c₁ c₂ : Path v v} (hc₁ : c₁.IsCycle)
    (hc₂ : c₂.IsCycle) (hno : ¬ c₁.HasExit) : c₁ = c₂ := by
  rcases le_total c₁.length c₂.length with hle | hle
  · obtain ⟨r, rfl⟩ := exists_comp_of_not_hasExit_of_le_length c₁ hno c₂ hle
    obtain rfl := comp_right_eq_nil_of_isCycle hc₁.length_pos hc₂; simp
  · obtain ⟨w, p, q, rfl, hp_len⟩ := c₁.exists_eq_comp_of_le_length hle
    rw [Path.hasExit_comp, not_or] at hno
    obtain ⟨r, hr⟩ := exists_comp_of_not_hasExit_of_le_length p hno.1 c₂ hp_len.le
    have hr0 : r.length = 0 := by
      have hlen := congrArg Path.length hr; rw [Path.length_comp, hp_len] at hlen; omega
    obtain rfl : w = v := Path.eq_of_length_zero r hr0
    obtain rfl : r = Path.nil := (Path.length_eq_zero_iff r).mp hr0
    simp only [Path.comp_nil] at hr; subst hr
    obtain rfl := comp_right_eq_nil_of_isCycle hc₂.length_pos hc₁; simp

/-- An exitless cycle class is uniquely determined by any vertex it contains. -/
theorem eq_of_not_hasExit_of_mem_vertices {C D : CycleClass V} (hC : ¬ C.HasExit) {u : V}
    (huC : u ∈ C.vertices) (huD : u ∈ D.vertices) : C = D := by
  obtain ⟨c₁, hc₁, rfl⟩ := exists_rep_at huC; obtain ⟨c₂, hc₂, rfl⟩ := exists_rep_at huD
  obtain rfl := eq_of_not_hasExit_isCycle hc₁ hc₂ hC; rfl

/-- Cycle class `C₁` *reaches* `C₂` if `C₁ ≠ C₂` and some vertex of `C₁` reaches some vertex of
`C₂`. -/
@[expose] def Reaches (C₁ C₂ : CycleClass V) : Prop :=
  C₁ ≠ C₂ ∧ ∃ u ∈ C₁.vertices, ∃ v ∈ C₂.vertices, Nonempty (Path u v)

@[simp, grind =] theorem reaches_iff {C₁ C₂ : CycleClass V} :
    C₁.Reaches C₂ ↔ C₁ ≠ C₂ ∧ ∃ u ∈ C₁.vertices, ∃ v ∈ C₂.vertices, Nonempty (Path u v) := Iff.rfl

/-- `C₁.Reaches C₂` iff `C₁ ≠ C₂` and every vertex of `C₁` reaches every vertex of `C₂`. -/
theorem reaches_iff_forall {C₁ C₂ : CycleClass V} :
    C₁.Reaches C₂ ↔ C₁ ≠ C₂ ∧ ∀ u ∈ C₁.vertices, ∀ v ∈ C₂.vertices, Nonempty (Path u v) := by
  refine ⟨fun ⟨hne, u₀, hu₀, v₀, hv₀, ⟨p⟩⟩ ↦ ⟨hne, fun u hu v hv ↦ ?_⟩, fun ⟨hne, hall⟩ ↦ ?_⟩
  · obtain ⟨p₁⟩ := C₁.reachable_of_mem_vertices hu hu₀
    obtain ⟨p₂⟩ := C₂.reachable_of_mem_vertices hv₀ hv; exact ⟨(p₁.comp p).comp p₂⟩
  · obtain ⟨u, hu⟩ := C₁.vertices_nonempty; obtain ⟨v, hv⟩ := C₂.vertices_nonempty
    exact ⟨hne, u, hu, v, hv, hall u hu v hv⟩

/-- `CycleClass.Reaches` is irreflexive. -/
theorem not_reaches_self (C : CycleClass V) : ¬ C.Reaches C := fun h ↦ h.1 rfl

/-- Any cycle class that reaches a distinct cycle class must have an exit. -/
theorem Reaches.hasExit {C₁ C₂ : CycleClass V} (h : C₁.Reaches C₂) : C₁.HasExit := by
  by_contra hno; obtain ⟨hne, u, hu, v, hv, ⟨p⟩⟩ := h
  exact hne (eq_of_not_hasExit_of_mem_vertices hno
    ((isHereditarySet_vertices_of_not_hasExit hno).mem_of_path hu p) hv)

/-- A cycle class `C` *reaches a sink* if some vertex of `C` has a directed path to a sink. -/
@[expose] def ReachesSink (C : CycleClass V) : Prop :=
  ∃ u ∈ C.vertices, ∃ s : V, TauCeti.Quiver.IsSink s ∧ Nonempty (Path u s)

@[simp, grind =] theorem reachesSink_iff {C : CycleClass V} :
    C.ReachesSink ↔ ∃ u ∈ C.vertices, ∃ s : V, TauCeti.Quiver.IsSink s ∧ Nonempty (Path u s) :=
  Iff.rfl

/-- Every cycle class that reaches a sink has an exit. -/
theorem ReachesSink.hasExit {C : CycleClass V} (h : C.ReachesSink) : C.HasExit := by
  by_contra hno; obtain ⟨u, hu, s, hs, ⟨p⟩⟩ := h
  exact C.not_isSink_of_mem_vertices
    ((isHereditarySet_vertices_of_not_hasExit hno).mem_of_path hu p) hs
end CycleClass

private def pathPow {v : V} (c : Path v v) : ℕ → Path v v
  | 0 => Path.nil
  | n + 1 => (pathPow c n).comp c

/-- No vertex of a vertex-simple cycle belongs to the hereditary-saturated closure of all sinks. -/
theorem notMem_hereditarySaturatedClosure_sinks_of_isCycle {v : V} {c : Path v v}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.vertices) :
    x ∉ hereditarySaturatedClosure {u : V | TauCeti.Quiver.IsSink u} := by
  intro hxH; obtain ⟨-, p₂, -⟩ := c.exists_eq_comp_of_mem_vertices hx
  have hvH := (hereditarySaturatedClosure _).mem_of_path hxH p₂
  obtain ⟨l, hl⟩ :=
    exists_length_forall_path_mem_of_mem_hereditarySaturatedClosure isHereditarySet_sinks hvH
  have hlen : ∀ n, (pathPow c n).length = n * c.length := fun n ↦ by
    induction n with | zero => simp [pathPow] | succ n ih => simp [pathPow, ih, Nat.succ_mul]
  exact hc.not_isSink (hl (pathPow c l) (by rw [hlen]; exact Nat.le_mul_of_pos_right l hc.1))

/-- `ComplSubquiver.incl` induces a bijection between based cycles in the complement of the
hereditary-saturated closure of all sinks and based cycles in `V`. -/
@[expose] def basedCycleEquivComplSubquiverOfSinks :
    BasedCycle (ComplSubquiver (hereditarySaturatedClosure
      {v : V | TauCeti.Quiver.IsSink v} : Set V)) ≃ BasedCycle V where
  toFun c := ⟨c.1.1, (ComplSubquiver.incl _).mapPath c.2.1,
    (ComplSubquiver.isCycle_incl_mapPath_iff _ c.2.1).mpr c.2.2⟩
  invFun c :=
    let hnot : ∀ x ∈ c.2.1.vertices,
        x ∉ (hereditarySaturatedClosure {v : V | TauCeti.Quiver.IsSink v} : Set V) :=
      fun _ hx ↦ notMem_hereditarySaturatedClosure_sinks_of_isCycle c.2.2 hx
    let c' := ComplSubquiver.liftPath _ c.2.1 hnot
    ⟨⟨c.1, hnot c.1 (Path.start_mem_vertices c.2.1)⟩, c',
      (ComplSubquiver.isCycle_incl_mapPath_iff _ c').mp <| by
        rw [ComplSubquiver.incl_mapPath_liftPath]; exact c.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ Sigma.ext (Subtype.ext rfl) <| heq_of_eq <| Subtype.ext <|
    ComplSubquiver.incl_mapPath_injective _ (ComplSubquiver.incl_mapPath_liftPath _ _ _)
  right_inv := fun ⟨_, c, _⟩ ↦ Sigma.ext rfl <| heq_of_eq <| Subtype.ext <|
    ComplSubquiver.incl_mapPath_liftPath _ c _

@[simp, grind =] theorem basedCycleEquivComplSubquiverOfSinks_apply
    (c : BasedCycle (ComplSubquiver (hereditarySaturatedClosure
      {v : V | TauCeti.Quiver.IsSink v} : Set V))) :
    basedCycleEquivComplSubquiverOfSinks c =
      ⟨c.1.1, (ComplSubquiver.incl _).mapPath c.2.1,
        (ComplSubquiver.isCycle_incl_mapPath_iff _ c.2.1).mpr c.2.2⟩ := (rfl)

/-- `ComplSubquiver.incl` induces a bijection between cycle classes in the complement of the
hereditary-saturated closure of all sinks and cycle classes in `V`. -/
@[expose] def cycleClassEquivComplSubquiverOfSinks :
    CycleClass (ComplSubquiver (hereditarySaturatedClosure
      {v : V | TauCeti.Quiver.IsSink v} : Set V)) ≃ CycleClass V :=
  Quotient.congr basedCycleEquivComplSubquiverOfSinks fun c₁ c₂ ↦ by
    let H : Set V := (hereditarySaturatedClosure {v : V | TauCeti.Quiver.IsSink v} : Set V)
    constructor
    · rintro ⟨p, q, h₁, h₂⟩
      refine ⟨(ComplSubquiver.incl H).mapPath p, (ComplSubquiver.incl H).mapPath q, ?_, ?_⟩
      · change (ComplSubquiver.incl H).mapPath c₁.2.1 = _; rw [h₁, Prefunctor.mapPath_comp]; rfl
      · change (ComplSubquiver.incl H).mapPath c₂.2.1 = _; rw [h₂, Prefunctor.mapPath_comp]; rfl
    · rintro ⟨p, q, h₁, h₂⟩
      change Path c₁.1.1 c₂.1.1 at p; change Path c₂.1.1 c₁.1.1 at q
      let c₁' : Path c₁.1.1 c₁.1.1 := (ComplSubquiver.incl H).mapPath c₁.2.1
      let c₂' : Path c₂.1.1 c₂.1.1 := (ComplSubquiver.incl H).mapPath c₂.2.1
      have h₁' : c₁' = p.comp q := h₁; have h₂' : c₂' = q.comp p := h₂
      have hmem_not : ∀ {x : V}, x ∈ c₁'.vertices → x ∉ H := fun {x} hx ↦ by
        change x ∈ ((ComplSubquiver.incl H).mapPath c₁.2.1).vertices at hx
        rw [Prefunctor.vertices_mapPath, List.mem_map] at hx
        obtain ⟨u, -, rfl⟩ := hx; exact u.2
      have hp_not : ∀ x ∈ p.vertices, x ∉ H := fun x hx ↦ hmem_not <| by
        rw [h₁', Path.vertices_comp, List.mem_append]
        rw [← Path.dropLast_append_end_eq p, List.mem_append, List.mem_singleton] at hx
        exact hx.elim Or.inl fun h ↦ Or.inr (h ▸ Path.start_mem_vertices q)
      have hq_not : ∀ x ∈ q.vertices, x ∉ H := fun x hx ↦ hmem_not <| by
        rw [h₁', Path.vertices_comp, List.mem_append]; exact Or.inr hx
      refine ⟨ComplSubquiver.liftPath H p hp_not, ComplSubquiver.liftPath H q hq_not, ?_, ?_⟩
      · exact ComplSubquiver.incl_mapPath_injective H <| h₁'.trans <| by
          rw [Prefunctor.mapPath_comp]
          exact congrArg₂ Path.comp (ComplSubquiver.incl_mapPath_liftPath H p hp_not).symm
            (ComplSubquiver.incl_mapPath_liftPath H q hq_not).symm
      · exact ComplSubquiver.incl_mapPath_injective H <| h₂'.trans <| by
          rw [Prefunctor.mapPath_comp]
          exact congrArg₂ Path.comp (ComplSubquiver.incl_mapPath_liftPath H q hq_not).symm
            (ComplSubquiver.incl_mapPath_liftPath H p hp_not).symm

@[simp, grind =] theorem cycleClassEquivComplSubquiverOfSinks_apply_mk
    {u : ComplSubquiver (hereditarySaturatedClosure {v : V | TauCeti.Quiver.IsSink v} : Set V)}
    (c : Path u u) (hc : c.IsCycle) :
    cycleClassEquivComplSubquiverOfSinks (CycleClass.mk c hc) =
      CycleClass.mk ((ComplSubquiver.incl _).mapPath c)
        ((ComplSubquiver.isCycle_incl_mapPath_iff _ c).mpr hc) := (rfl)

private lemma isCycle_toPath_comp {u x : V} (e : u ⟶ x) {s : Path x u}
    (hu : u ∉ s.vertices.dropLast) (hs : s.vertices.dropLast.Nodup) :
    (e.toPath.comp s).IsCycle := by
  refine ⟨by simp, ?_⟩
  have hdl : (e.toPath.comp s).vertices.dropLast = u :: s.vertices.dropLast := by
    rw [Path.vertices_comp, Path.vertices_toPath, List.dropLast_cons_of_ne_nil (by simp),
      List.dropLast_singleton, List.singleton_append,
      List.dropLast_cons_of_ne_nil s.vertices_ne_nil]
  rw [hdl, List.nodup_cons]; exact ⟨hu, hs⟩

private lemma exists_nodup_path_of_reachable {a b : V} (h : Reachable a b) :
    ∃ p : Path a b, p.vertices.Nodup := by
  classical
  have hshort : ∀ {a b : V} (p : Path a b),
      ¬ p.vertices.Nodup → ∃ q : Path a b, q.length < p.length := by
    intro a b p; induction p with
    | nil => intro h; simp at h
    | @cons y z p' e ih =>
      intro h; rw [Path.vertices_cons, List.nodup_concat] at h
      by_cases hz : z ∈ p'.vertices
      · obtain ⟨q₁, _, hcomp⟩ := p'.exists_eq_comp_of_mem_vertices hz
        have := congrArg Path.length hcomp; rw [Path.length_comp] at this
        exact ⟨q₁, by simp; omega⟩
      · obtain ⟨q', hq'⟩ := ih fun hnd ↦ h ⟨hz, hnd⟩; exact ⟨q'.cons e, by simp; omega⟩
  obtain ⟨p₀⟩ := h
  suffices ∀ (n : ℕ) (p : Path a b), p.length = n → ∃ q : Path a b, q.vertices.Nodup from
    this p₀.length p₀ rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro p hlen; by_cases hnd : p.vertices.Nodup
  · exact ⟨p, hnd⟩
  · obtain ⟨q, hq⟩ := hshort p hnd; exact ih q.length (hlen ▸ hq) q rfl

namespace HasDisjointCycles
/-- In a quiver with disjoint cycles, distinct cycle classes have disjoint vertex sets. -/
theorem disjoint_vertices (h : HasDisjointCycles V) {C₁ C₂ : CycleClass V} (hne : C₁ ≠ C₂) :
    Disjoint C₁.vertices C₂.vertices := by
  rw [Set.disjoint_left]; intro w hw₁ hw₂
  obtain ⟨c₁, hc₁, rfl⟩ := CycleClass.exists_rep_at hw₁
  obtain ⟨c₂, hc₂, rfl⟩ := CycleClass.exists_rep_at hw₂
  obtain rfl := h w c₁ c₂ hc₁ hc₂; exact hne rfl

/-- In a quiver with disjoint cycles, an arrow leaving a cycle class `C` can never return to
`C`. -/
theorem not_reachable_of_hom_notMem (h : HasDisjointCycles V) {C : CycleClass V} {u x : V}
    (hu : u ∈ C.vertices) (e : u ⟶ x) (hx : x ∉ C.vertices) : ¬ Reachable x u := by
  intro hreach; obtain ⟨s, hs⟩ := exists_nodup_path_of_reachable hreach
  have hs' := hs; rw [← Path.dropLast_append_end_eq s, List.nodup_append] at hs'
  have hc' := isCycle_toPath_comp e (fun hm ↦ hs'.2.2 u hm u (List.mem_singleton_self u) rfl) hs'.1
  obtain ⟨c₁, hc₁, rfl⟩ := CycleClass.exists_rep_at hu
  obtain rfl := h u c₁ (e.toPath.comp s) hc₁ hc'
  refine hx ?_; rw [CycleClass.mem_vertices_mk, Path.vertices_comp, List.mem_append]
  exact Or.inr (Path.start_mem_vertices s)

/-- In a quiver with disjoint cycles, `CycleClass.Reaches` is asymmetric. -/
theorem reaches_asymm (h : HasDisjointCycles V) {C₁ C₂ : CycleClass V}
    (h₁₂ : C₁.Reaches C₂) : ¬ C₂.Reaches C₁ := by
  classical
  intro h₂₁
  have hex : ∃ n : ℕ, ∃ u ∈ C₁.vertices, ∃ v ∈ C₂.vertices, ∃ p : Path u v, p.length = n := by
    obtain ⟨-, u, hu, v, hv, ⟨p⟩⟩ := h₁₂; exact ⟨p.length, u, hu, v, hv, p, rfl⟩
  obtain ⟨u, hu, v, hv, p, hp_len⟩ := Nat.find_spec hex
  by_cases hp0 : p.length = 0
  · obtain rfl := Path.eq_of_length_zero p hp0
    exact Set.disjoint_left.mp (h.disjoint_vertices h₁₂.1) hu hv
  · obtain ⟨x, e, p', hp_eq⟩ := firstArrow_of_length_pos p (Nat.pos_of_ne_zero hp0)
    have hx_not : x ∉ C₁.vertices := fun hx ↦ by
      have hl := congrArg Path.length hp_eq; simp only [Path.length_comp, Path.length_toPath] at hl
      exact Nat.find_min hex (by omega) ⟨x, hx, v, hv, p', rfl⟩
    obtain ⟨q⟩ := (CycleClass.reaches_iff_forall.mp h₂₁).2 v hv u hu
    exact h.not_reachable_of_hom_notMem hu e hx_not (p'.reachable.trans q.reachable)

/-- In a quiver with disjoint cycles, `CycleClass.Reaches` is transitive. -/
theorem reaches_trans (h : HasDisjointCycles V) {C₁ C₂ C₃ : CycleClass V}
    (h₁₂ : C₁.Reaches C₂) (h₂₃ : C₂.Reaches C₃) : C₁.Reaches C₃ := by
  refine CycleClass.reaches_iff_forall.mpr ⟨fun heq ↦ h.reaches_asymm h₁₂ (heq ▸ h₂₃),
    fun u hu w hw ↦ ?_⟩
  obtain ⟨v, hv⟩ := C₂.vertices_nonempty
  obtain ⟨p⟩ := (CycleClass.reaches_iff_forall.mp h₁₂).2 u hu v hv
  obtain ⟨q⟩ := (CycleClass.reaches_iff_forall.mp h₂₃).2 v hv w hw; exact ⟨p.comp q⟩

private lemma pickVertex_injective (h : HasDisjointCycles V) :
    Function.Injective (fun C : CycleClass V ↦ C.vertices_nonempty.some) := fun C₁ C₂ heq ↦ by
  by_contra hne; dsimp only at heq
  have hm₂ := C₂.vertices_nonempty.some_mem; rw [← heq] at hm₂
  exact Set.disjoint_left.mp (h.disjoint_vertices hne) C₁.vertices_nonempty.some_mem hm₂

/-- Every quiver with finitely many vertices and disjoint cycles has finitely many cycle classes. -/
theorem finite_cycleClass [Finite V] (h : HasDisjointCycles V) : Finite (CycleClass V) :=
  Finite.of_injective _ h.pickVertex_injective

/-- In a quiver with disjoint cycles, the number of cycle classes is at most `Nat.card V`. -/
theorem card_cycleClass_le [Finite V] (h : HasDisjointCycles V) :
    Nat.card (CycleClass V) ≤ Nat.card V := Nat.card_le_card_of_injective _ h.pickVertex_injective

/-- In a quiver with disjoint cycles, every exit of a cycle class `C` provides an arrow leaving
`C.vertices`. -/
theorem exists_hom_notMem_of_hasExit (h : HasDisjointCycles V) {C : CycleClass V}
    (hC : C.HasExit) : ∃ u ∈ C.vertices, ∃ z : V, z ∉ C.vertices ∧ Nonempty (u ⟶ z) := by
  induction C using Quotient.inductionOn with
  | h c₀ =>
    rcases c₀ with ⟨_, c₀, hc₀⟩; change c₀.HasExit at hC
    change ∃ u ∈ (CycleClass.mk c₀ hc₀).vertices,
      ∃ z : V, z ∉ (CycleClass.mk c₀ hc₀).vertices ∧ Nonempty (u ⟶ z)
    obtain ⟨x, _, z, p₁, e, p₂, f, hc_eq, hne⟩ := Path.hasExit_iff.mp hC
    have hx_mem : x ∈ (CycleClass.mk c₀ hc₀).vertices := by
      rw [CycleClass.mem_vertices_mk, hc_eq, Path.vertices_comp, List.mem_append,
        Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
      exact Or.inl (Path.end_mem_vertices p₁)
    refine ⟨x, hx_mem, z, fun hz_mem ↦ ?_, ⟨f⟩⟩
    have hc_rot : c₀ = p₁.comp (e.toPath.comp p₂) := by
      rw [← Path.comp_assoc, Path.comp_toPath_eq_cons, ← hc_eq]
    let c_x : Path x x := (e.toPath.comp p₂).comp p₁
    have hc_x : c_x.IsCycle := (Path.isCycle_comp_comm p₁ (e.toPath.comp p₂)).mp (hc_rot ▸ hc₀)
    have hcx_rep : CycleClass.mk c₀ hc₀ = CycleClass.mk c_x hc_x :=
      (CycleClass.mk_eq_mk_iff hc₀ hc_x).mpr ⟨p₁, e.toPath.comp p₂, hc_rot, rfl⟩
    by_cases hzx : z = x
    · subst hzx
      exact hne (Path.star_mk_eq_of_toPath_comp_eq (p₁ := Path.nil) (p₂ := p₂.comp p₁) <| by
        simpa [c_x, Path.comp_assoc] using h z f.toPath c_x (Path.isCycle_toPath f) hc_x)
    · rw [hcx_rep, CycleClass.mem_vertices_mk] at hz_mem
      obtain ⟨q₁, q₂, hq_comp⟩ := c_x.exists_eq_comp_of_mem_vertices hz_mem
      have hq₁_pos : 0 < q₁.length := Nat.pos_of_ne_zero fun h0 ↦
        hzx (Path.eq_of_length_zero q₁ h0).symm
      have hc_nd := hc_x.2
      rw [hq_comp, Path.vertices_comp, List.dropLast_append_of_ne_nil q₂.vertices_ne_nil,
        List.nodup_append] at hc_nd
      have hc' : (f.toPath.comp q₂).IsCycle := isCycle_toPath_comp f
        (fun hm ↦ hc_nd.2.2 x (start_mem_dropLast_of_length_pos hq₁_pos) x hm rfl) hc_nd.2.1
      exact hne (Path.star_mk_eq_of_toPath_comp_eq (p₁ := q₂) (p₂ := p₂.comp p₁) <| by
        simpa [c_x, Path.comp_assoc] using h x (f.toPath.comp q₂) c_x hc' hc_x)
end HasDisjointCycles
end DisjointCyclesAndCycleClasses

/-! ### 4. Chains of cycles, numerical invariants, and comet graphs -/
section CycleChainsAndComets
variable {V : Type u} [Quiver.{v} V]
/-- A list of cycle classes is a *cycle chain* if consecutive classes are linked by
`CycleClass.Reaches`. -/
@[expose] def IsCycleChain (L : List (CycleClass V)) : Prop := L.IsChain CycleClass.Reaches

@[simp, grind =] theorem isCycleChain_iff {L : List (CycleClass V)} :
    IsCycleChain L ↔ L.IsChain CycleClass.Reaches := Iff.rfl

/-- An *exit cycle chain* is a cycle chain whose last cycle (if any) has an exit. -/
@[expose] def IsExitCycleChain (L : List (CycleClass V)) : Prop :=
  IsCycleChain L ∧ ∀ C ∈ L.getLast?, C.HasExit

@[simp, grind =] theorem isExitCycleChain_iff {L : List (CycleClass V)} :
    IsExitCycleChain L ↔ IsCycleChain L ∧ ∀ C ∈ L.getLast?, C.HasExit := Iff.rfl

/-- A *sink cycle chain* is a cycle chain whose last cycle (if any) reaches a sink. -/
@[expose] def IsSinkCycleChain (L : List (CycleClass V)) : Prop :=
  IsCycleChain L ∧ ∀ C ∈ L.getLast?, C.ReachesSink

@[simp, grind =] theorem isSinkCycleChain_iff {L : List (CycleClass V)} :
    IsSinkCycleChain L ↔ IsCycleChain L ∧ ∀ C ∈ L.getLast?, C.ReachesSink := Iff.rfl

/-- Every sink cycle chain is an exit cycle chain. -/
theorem IsSinkCycleChain.isExitCycleChain {L : List (CycleClass V)} (h : IsSinkCycleChain L) :
    IsExitCycleChain L := ⟨h.1, fun _ hC ↦ (h.2 _ hC).hasExit⟩

variable (V) in
/-- Maximum length of a chain of cycle classes in `V`. -/
noncomputable def maxCycleChainLength : ℕ :=
  sSup {n : ℕ | ∃ L : List (CycleClass V), IsCycleChain L ∧ L.length = n}

variable (V) in
/-- Maximum length of an exit cycle chain in `V`. -/
noncomputable def maxExitCycleChainLength : ℕ :=
  sSup {n : ℕ | ∃ L : List (CycleClass V), IsExitCycleChain L ∧ L.length = n}

variable (V) in
/-- Maximum length of a sink cycle chain in `V`. -/
noncomputable def maxSinkCycleChainLength : ℕ :=
  sSup {n : ℕ | ∃ L : List (CycleClass V), IsSinkCycleChain L ∧ L.length = n}

private lemma exists_closed_subpath_subset_vertices_of_not_nodup {a b : V} {q : Path a b}
    (h : ¬ q.vertices.Nodup) :
    ∃ (w : V) (r : Path w w),
      0 < r.length ∧ r.length ≤ q.length ∧ ∀ x ∈ r.vertices, x ∈ q.vertices := by
  induction q with
  | nil => simp at h
  | @cons y z q' f ih =>
    rw [Path.vertices_cons, List.nodup_concat] at h
    by_cases hz : z ∈ q'.vertices
    · obtain ⟨_, q₂, hcomp⟩ := q'.exists_eq_comp_of_mem_vertices hz
      have := congrArg Path.length hcomp; rw [Path.length_comp] at this
      refine ⟨z, q₂.cons f, by simp, by simp; omega, fun x hx ↦ ?_⟩
      rw [Path.mem_vertices_cons] at hx ⊢
      exact hx.elim
        (fun hx ↦ Or.inl (by rw [hcomp, Path.vertices_comp, List.mem_append]; exact Or.inr hx))
        Or.inr
    · obtain ⟨w, r, hpos, hle, hsub⟩ := ih fun hnd ↦ h ⟨hz, hnd⟩
      exact ⟨w, r, hpos, Nat.le_succ_of_le hle,
        fun x hx ↦ (Path.mem_vertices_cons q' f).mpr (Or.inl (hsub x hx))⟩

private lemma exists_isCycle_mem_vertices_of_length_pos {v : V} {c : Path v v}
    (hc : 0 < c.length) : ∃ (w : V) (c' : Path w w), c'.IsCycle ∧ w ∈ c.vertices := by
  classical
  suffices ∀ (n : ℕ) {v : V} (c : Path v v), c.length = n → 0 < n →
      ∃ (w : V) (c' : Path w w), c'.IsCycle ∧ w ∈ c.vertices from this c.length c rfl hc
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro v c hlen hpos; by_cases hnd : c.vertices.dropLast.Nodup
  · exact ⟨v, c, ⟨hlen ▸ hpos, hnd⟩, Path.start_mem_vertices c⟩
  · cases c with
    | nil => simp at hlen; omega
    | cons p e =>
      rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat] at hnd
      obtain ⟨_, r, hr_pos, hr_le, hsub⟩ := exists_closed_subpath_subset_vertices_of_not_nodup hnd
      obtain ⟨x, c', hc', hx⟩ := ih r.length (by simp at hlen; omega) r rfl hr_pos
      exact ⟨x, c', hc', (Path.mem_vertices_cons p e).mpr (Or.inl (hsub x hx))⟩

private lemma exists_isCycle_reachable_of_infinitePath [Finite V] (γ : InfinitePath V) :
    ∃ (w : V) (c : Path w w), c.IsCycle ∧ Reachable γ.head w := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite γ.vertex
  have ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ γ.vertex i = γ.vertex j :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨a, b, h, hab⟩) fun h ↦ ⟨b, a, h, hab.symm⟩
  let p : Path (γ.vertex i) (γ.vertex i) := (γ.segmentPath hij.le).cast rfl heq.symm
  have hp_len : p.length = j - i := by
    have hcast : ∀ {a b : V} (q : Path a b) (h : b = a), (q.cast rfl h).length = q.length := by
      intro _ _ _ h; subst h; rfl
    rw [hcast, InfinitePath.length_segmentPath]
  obtain ⟨w, c, hc, hw⟩ := exists_isCycle_mem_vertices_of_length_pos (c := p) (by omega)
  obtain ⟨q, -, -⟩ := p.exists_eq_comp_of_mem_vertices hw
  exact ⟨w, c, hc, (γ.reachable_vertex i).trans q.reachable⟩

namespace HasDisjointCycles
private lemma pairwise_reaches_of_isCycleChain (h : HasDisjointCycles V)
    {L : List (CycleClass V)} (hL : IsCycleChain L) : L.Pairwise CycleClass.Reaches := by
  induction L with
  | nil => exact .nil
  | cons C L ih =>
    rw [isCycleChain_iff, List.isChain_cons] at hL
    refine List.pairwise_cons.mpr ⟨fun D hD ↦ ?_, ih hL.2⟩
    cases L with
    | nil => simp at hD
    | cons E _ =>
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact hL.1 D rfl
      · exact h.reaches_trans (hL.1 E rfl) ((List.pairwise_cons.mp (ih hL.2)).1 D hD')

/-- In a finite-vertex quiver with disjoint cycles, every cycle chain has length at most
`Nat.card V`. -/
theorem length_le_card_of_isCycleChain [Finite V] (h : HasDisjointCycles V)
    {L : List (CycleClass V)} (hL : IsCycleChain L) : L.length ≤ Nat.card V := by
  classical
  have hnd : L.Nodup := List.nodup_iff_pairwise_ne.mpr
    ((h.pairwise_reaches_of_isCycleChain hL).imp fun hrel ↦ hrel.1)
  have _ : Finite (CycleClass V) := h.finite_cycleClass; let _ := Fintype.ofFinite (CycleClass V)
  calc L.length ≤ Fintype.card (CycleClass V) := hnd.length_le_card
    _ = Nat.card (CycleClass V) := Nat.card_eq_fintype_card.symm
    _ ≤ Nat.card V := h.card_cycleClass_le

private lemma bddAbove_chainLengths [Finite V] (h : HasDisjointCycles V)
    {P : List (CycleClass V) → Prop} (hP : ∀ L, P L → IsCycleChain L) :
    BddAbove {n : ℕ | ∃ L : List (CycleClass V), P L ∧ L.length = n} :=
  ⟨Nat.card V, fun _ ⟨L, hL, hn⟩ ↦ hn ▸ h.length_le_card_of_isCycleChain (hP L hL)⟩

/-- Every cycle chain has length at most `maxCycleChainLength V`. -/
theorem length_le_maxCycleChainLength [Finite V] (h : HasDisjointCycles V)
    {L : List (CycleClass V)} (hL : IsCycleChain L) : L.length ≤ maxCycleChainLength V :=
  le_csSup (h.bddAbove_chainLengths fun _ ↦ id) ⟨L, hL, rfl⟩

/-- Every exit cycle chain has length at most `maxExitCycleChainLength V`. -/
theorem length_le_maxExitCycleChainLength [Finite V] (h : HasDisjointCycles V)
    {L : List (CycleClass V)} (hL : IsExitCycleChain L) : L.length ≤ maxExitCycleChainLength V :=
  le_csSup (h.bddAbove_chainLengths fun _ hE ↦ hE.1) ⟨L, hL, rfl⟩

/-- Every sink cycle chain has length at most `maxSinkCycleChainLength V`. -/
theorem length_le_maxSinkCycleChainLength [Finite V] (h : HasDisjointCycles V)
    {L : List (CycleClass V)} (hL : IsSinkCycleChain L) : L.length ≤ maxSinkCycleChainLength V :=
  le_csSup (h.bddAbove_chainLengths fun _ hS ↦ hS.1) ⟨L, hL, rfl⟩

/-- `maxCycleChainLength V` is attained by a cycle chain. -/
theorem exists_isCycleChain_length_eq [Finite V] (h : HasDisjointCycles V) :
    ∃ L : List (CycleClass V), IsCycleChain L ∧ L.length = maxCycleChainLength V :=
  Nat.sSup_mem (s := {n : ℕ | ∃ L : List (CycleClass V), IsCycleChain L ∧ L.length = n})
    ⟨0, [], List.isChain_nil, rfl⟩ (h.bddAbove_chainLengths fun _ ↦ id)

/-- `maxExitCycleChainLength V` is attained by an exit cycle chain. -/
theorem exists_isExitCycleChain_length_eq [Finite V] (h : HasDisjointCycles V) :
    ∃ L : List (CycleClass V), IsExitCycleChain L ∧ L.length = maxExitCycleChainLength V :=
  Nat.sSup_mem (s := {n : ℕ | ∃ L : List (CycleClass V), IsExitCycleChain L ∧ L.length = n})
    ⟨0, [], ⟨List.isChain_nil, by simp⟩, rfl⟩ (h.bddAbove_chainLengths fun _ hE ↦ hE.1)

/-- `maxSinkCycleChainLength V` is attained by a sink cycle chain. -/
theorem exists_isSinkCycleChain_length_eq [Finite V] (h : HasDisjointCycles V) :
    ∃ L : List (CycleClass V), IsSinkCycleChain L ∧ L.length = maxSinkCycleChainLength V :=
  Nat.sSup_mem (s := {n : ℕ | ∃ L : List (CycleClass V), IsSinkCycleChain L ∧ L.length = n})
    ⟨0, [], ⟨List.isChain_nil, by simp⟩, rfl⟩ (h.bddAbove_chainLengths fun _ hS ↦ hS.1)

/-- In a finite-vertex quiver with disjoint cycles,
`maxSinkCycleChainLength V ≤ maxExitCycleChainLength V`. -/
theorem maxSinkCycleChainLength_le_maxExitCycleChainLength [Finite V] (h : HasDisjointCycles V) :
    maxSinkCycleChainLength V ≤ maxExitCycleChainLength V :=
  csSup_le_csSup (h.bddAbove_chainLengths fun _ hE ↦ hE.1)
    ⟨0, [], ⟨List.isChain_nil, by simp⟩, rfl⟩ fun _ ⟨L, hL, hn⟩ ↦ ⟨L, hL.isExitCycleChain, hn⟩

/-- In a finite-vertex quiver with disjoint cycles,
`maxExitCycleChainLength V ≤ maxCycleChainLength V`. -/
theorem maxExitCycleChainLength_le_maxCycleChainLength [Finite V] (h : HasDisjointCycles V) :
    maxExitCycleChainLength V ≤ maxCycleChainLength V :=
  csSup_le_csSup (h.bddAbove_chainLengths fun _ ↦ id)
    ⟨0, [], ⟨List.isChain_nil, by simp⟩, rfl⟩ fun _ ⟨L, hL, hn⟩ ↦ ⟨L, hL.1, hn⟩

/-- In a finite-vertex quiver with disjoint cycles, any cycle class with an exit either reaches
another cycle class or reaches a sink. -/
theorem exists_reaches_or_reachesSink_of_hasExit [Finite V] (h : HasDisjointCycles V)
    {C : CycleClass V} (hC : C.HasExit) : (∃ D : CycleClass V, C.Reaches D) ∨ C.ReachesSink := by
  by_contra hneither; push Not at hneither; obtain ⟨hno_reach, hno_sink⟩ := hneither
  obtain ⟨u, hu, z, hz, ⟨e⟩⟩ := h.exists_hom_notMem_of_hasExit hC
  have hnot_sink : ∀ x : {w : V // Reachable z w}, ¬ TauCeti.Quiver.IsSink x.1 :=
    fun ⟨w, hzw⟩ hw_sink ↦ hno_sink ⟨u, hu, w, hw_sink, ⟨Classical.choice (e.reachable.trans hzw)⟩⟩
  let step : ∀ x : {w : V // Reachable z w}, Σ y : {w : V // Reachable z w}, x.1 ⟶ y.1 := fun x ↦
    let s : Star x.1 := Classical.choice (not_isSink_iff_nonempty_star.mp (hnot_sink x))
    ⟨⟨s.1, x.2.trans s.2.reachable⟩, s.2⟩
  let seq : ℕ → {w : V // Reachable z w} :=
    fun n ↦ Nat.rec ⟨z, Reachable.refl z⟩ (fun _ x ↦ (step x).1) n
  obtain ⟨w, c', hc', hzw⟩ := exists_isCycle_reachable_of_infinitePath
    ⟨fun n ↦ (seq n).1, fun n ↦ (step (seq n)).2⟩
  let D : CycleClass V := CycleClass.mk c' hc'
  have hne : C ≠ D := fun heq ↦ h.not_reachable_of_hom_notMem hu e hz
    (hzw.trans (C.reachable_of_mem_vertices (heq ▸ CycleClass.base_mem_vertices c' hc') hu))
  obtain ⟨p⟩ := e.reachable.trans hzw
  exact hno_reach D ⟨hne, u, hu, w, CycleClass.base_mem_vertices c' hc', ⟨p⟩⟩

/-- In a finite-vertex sink-free quiver with disjoint cycles, a cycle class has an exit iff it
reaches another cycle class. -/
theorem hasExit_iff_exists_reaches [Finite V] (h : HasDisjointCycles V) (hns : HasNoSinks V)
    (C : CycleClass V) : C.HasExit ↔ ∃ D : CycleClass V, C.Reaches D :=
  ⟨fun hC ↦ (h.exists_reaches_or_reachesSink_of_hasExit hC).elim id
    fun ⟨_, _, s, hs, _⟩ ↦ False.elim (hns s hs), fun ⟨_, hCD⟩ ↦ hCD.hasExit⟩

/-- **Exit/sink maximal-chain equivalence**: in a finite-vertex quiver with disjoint cycles,
`maxExitCycleChainLength V = maxCycleChainLength V` iff
`maxSinkCycleChainLength V = maxCycleChainLength V`. -/
theorem maxExitCycleChainLength_eq_iff_maxSinkCycleChainLength_eq [Finite V]
    (h : HasDisjointCycles V) :
    maxExitCycleChainLength V = maxCycleChainLength V ↔
      maxSinkCycleChainLength V = maxCycleChainLength V := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ le_antisymm h.maxExitCycleChainLength_le_maxCycleChainLength
    (heq ▸ h.maxSinkCycleChainLength_le_maxExitCycleChainLength)⟩
  obtain ⟨L, hL, hlen⟩ := h.exists_isExitCycleChain_length_eq; rw [heq] at hlen
  cases hlast : L.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp hlast, List.length_nil] at hlen
    have hle := h.maxSinkCycleChainLength_le_maxExitCycleChainLength.trans
      h.maxExitCycleChainLength_le_maxCycleChainLength; omega
  | some C =>
    rcases h.exists_reaches_or_reachesSink_of_hasExit (hL.2 C (by simp [hlast])) with
      ⟨D, hCD⟩ | hCsink
    · have hchain : IsCycleChain (L ++ [D]) := by
        rw [isCycleChain_iff, List.isChain_append]
        refine ⟨hL.1, List.isChain_singleton D, fun x hx y hy ↦ ?_⟩
        rw [hlast, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hx hy; exact hCD
      have hle := h.length_le_maxCycleChainLength hchain
      simp only [List.length_append, List.length_singleton, hlen] at hle; omega
    · have hLsink : IsSinkCycleChain L := ⟨hL.1, fun C' hC' ↦ by
        rw [hlast, Option.mem_def, Option.some.injEq] at hC'; exact hC' ▸ hCsink⟩
      exact le_antisymm (h.maxSinkCycleChainLength_le_maxExitCycleChainLength.trans
        h.maxExitCycleChainLength_le_maxCycleChainLength)
        (hlen ▸ h.length_le_maxSinkCycleChainLength hLsink)

/-- **Integer maximum chain invariant formula**: in a finite-vertex quiver with disjoint cycles,
`max (2 d₁ - 1) (2 d₂)` equals `2 d₁` if `d₁ = d₂'` and `2 d₁ - 1` otherwise. -/
theorem max_two_mul_cycleChain_eq_ite [Finite V] (h : HasDisjointCycles V) :
    max (2 * (maxCycleChainLength V : ℤ) - 1) (2 * (maxExitCycleChainLength V : ℤ)) =
      if maxCycleChainLength V = maxSinkCycleChainLength V then
        2 * (maxCycleChainLength V : ℤ)
      else 2 * (maxCycleChainLength V : ℤ) - 1 := by
  have hle := h.maxExitCycleChainLength_le_maxCycleChainLength
  have hiff := h.maxExitCycleChainLength_eq_iff_maxSinkCycleChainLength_eq
  split_ifs with hs
  · rw [hiff.mpr hs.symm]; omega
  · have hne : maxExitCycleChainLength V ≠ maxCycleChainLength V := fun heq ↦ hs (hiff.mp heq).symm
    omega
end HasDisjointCycles

variable (V) in
/-- A quiver `V` is a *multi-headed comet* if it has disjoint cycles, no sinks, and no cycle class
has an exit. -/
@[expose] def IsMultiHeadedComet : Prop :=
  HasDisjointCycles V ∧ HasNoSinks V ∧ ∀ C : CycleClass V, ¬ C.HasExit

@[simp, grind =] theorem isMultiHeadedComet_iff :
    IsMultiHeadedComet V ↔ HasDisjointCycles V ∧ HasNoSinks V ∧ ∀ C : CycleClass V, ¬ C.HasExit :=
  Iff.rfl

variable (V) in
/-- A quiver `V` is a *comet* if it is a multi-headed comet with a unique cycle class. -/
@[expose] def IsComet : Prop := IsMultiHeadedComet V ∧ Nonempty (Unique (CycleClass V))

@[simp, grind =] theorem isComet_iff :
    IsComet V ↔ IsMultiHeadedComet V ∧ Nonempty (Unique (CycleClass V)) := Iff.rfl

/-- If no cycle class in `V` has an exit, then `V` automatically has disjoint cycles. -/
theorem hasDisjointCycles_of_forall_not_hasExit (h : ∀ C : CycleClass V, ¬ C.HasExit) :
    HasDisjointCycles V := fun _ c₁ _ hc₁ hc₂ ↦
  CycleClass.eq_of_not_hasExit_isCycle hc₁ hc₂ (h (CycleClass.mk c₁ hc₁))

/-- A sink-free quiver in which no cycle class has an exit is a multi-headed comet. -/
theorem isMultiHeadedComet_of_hasNoSinks_of_forall_not_hasExit (hns : HasNoSinks V)
    (h : ∀ C : CycleClass V, ¬ C.HasExit) : IsMultiHeadedComet V :=
  ⟨hasDisjointCycles_of_forall_not_hasExit h, hns, h⟩

/-- In a finite-vertex sink-free quiver with disjoint cycles, `maxCycleChainLength V ≤ 1` iff `V`
is a multi-headed comet. -/
theorem HasDisjointCycles.maxCycleChainLength_le_one_iff_isMultiHeadedComet [Finite V]
    (h : HasDisjointCycles V) (hns : HasNoSinks V) :
    maxCycleChainLength V ≤ 1 ↔ IsMultiHeadedComet V := by
  refine ⟨fun hle ↦ ⟨h, hns, fun C hC ↦ ?_⟩, fun ⟨_, _, hno⟩ ↦ ?_⟩
  · obtain ⟨D, hCD⟩ := (h.hasExit_iff_exists_reaches hns C).mp hC
    have h2 := h.length_le_maxCycleChainLength (List.isChain_pair.mpr hCD)
    simp only [List.length_cons, List.length_nil] at h2; omega
  · obtain ⟨L, hL, hlen⟩ := h.exists_isCycleChain_length_eq; rw [← hlen]
    cases L with
    | nil => simp
    | cons C L' =>
      cases L' with
      | nil => simp
      | cons _ _ => exact False.elim (hno C (List.isChain_cons_cons.mp hL).1.hasExit)

/-- In a finite-vertex sink-free quiver with disjoint cycles, `maxCycleChainLength V = 0` iff `V`
is empty. -/
theorem HasDisjointCycles.maxCycleChainLength_eq_zero_iff_isEmpty [Finite V]
    (h : HasDisjointCycles V) (hns : HasNoSinks V) :
    maxCycleChainLength V = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ⟨fun v ↦ ?_⟩, fun hemp ↦ ?_⟩
  · obtain ⟨γ, -⟩ := hasNoSinks_iff_forall_exists_infinitePath.mp hns v
    obtain ⟨_, c, hc, -⟩ := exists_isCycle_reachable_of_infinitePath γ
    have h1 := h.length_le_maxCycleChainLength (List.isChain_singleton (CycleClass.mk c hc))
    simp only [List.length_singleton, h0] at h1; omega
  · obtain ⟨L, -, hlen⟩ := h.exists_isCycleChain_length_eq
    cases L with
    | nil => exact hlen.symm
    | cons C _ => obtain ⟨v, -⟩ := C.vertices_nonempty; exact hemp.elim v

/-- Every finite-vertex comet quiver has `maxCycleChainLength V = 1`. -/
theorem IsComet.maxCycleChainLength_eq_one [Finite V] (h : IsComet V) :
    maxCycleChainLength V = 1 := by
  obtain ⟨hmulti, ⟨huniq⟩⟩ := h
  have hle := (hmulti.1.maxCycleChainLength_le_one_iff_isMultiHeadedComet hmulti.2.1).mpr hmulti
  have hge := hmulti.1.length_le_maxCycleChainLength (List.isChain_singleton huniq.default)
  simp only [List.length_singleton] at hge; omega
end CycleChainsAndComets

/-! ### 5. Nontrivial positive and negative witnesses -/
section DisjointCyclesWitnesses
/-- No cycle class in `DisjointTwoLoopsQuiver` has an exit. -/
theorem not_hasExit_disjointTwoLoopsQuiver (C : CycleClass DisjointTwoLoopsQuiver) :
    ¬ C.HasExit := by
  induction C using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨_, c, _⟩; change ¬ c.HasExit; rintro ⟨_, _, _, -, e, -, f, -, hne⟩
    cases e with | up hy => cases f with | up hz => subst hy hz; exact hne rfl

/-- Positive nontrivial witness: `DisjointTwoLoopsQuiver` has disjoint cycles. -/
theorem hasDisjointCycles_disjointTwoLoopsQuiver : HasDisjointCycles DisjointTwoLoopsQuiver :=
  hasDisjointCycles_of_forall_not_hasExit not_hasExit_disjointTwoLoopsQuiver

/-- Negative nontrivial witness: `CompleteTwoQuiver` does not have disjoint cycles. -/
theorem not_hasDisjointCycles_completeTwoQuiver : ¬ HasDisjointCycles CompleteTwoQuiver := by
  intro h; let u : CompleteTwoQuiver := false; let w : CompleteTwoQuiver := true
  let c₁ : Path u u := @Hom.toPath CompleteTwoQuiver _ u u ()
  let c₂ : Path u u := (@Hom.toPath CompleteTwoQuiver _ u w ()).cons (() : w ⟶ u)
  have hc₂ : c₂.IsCycle := ⟨by simp [c₂], by have huw : u ≠ w := Bool.noConfusion; simp [c₂, huw]⟩
  have hlen := congrArg Path.length (h u c₁ c₂ (Path.isCycle_toPath _) hc₂); simp [c₁, c₂] at hlen

/-- Positive nontrivial witness: `DisjointTwoLoopsQuiver` is a multi-headed comet. -/
theorem isMultiHeadedComet_disjointTwoLoopsQuiver : IsMultiHeadedComet DisjointTwoLoopsQuiver :=
  isMultiHeadedComet_of_hasNoSinks_of_forall_not_hasExit
    hasNoSinks_disjointTwoLoopsQuiver not_hasExit_disjointTwoLoopsQuiver

/-- Negative nontrivial witness: `DisjointTwoLoopsQuiver` is not a comet. -/
theorem not_isComet_disjointTwoLoopsQuiver : ¬ IsComet DisjointTwoLoopsQuiver := by
  rintro ⟨-, ⟨huniq⟩⟩
  let u : DisjointTwoLoopsQuiver := false; let w : DisjointTwoLoopsQuiver := true
  let C₁ : CycleClass DisjointTwoLoopsQuiver :=
    CycleClass.mk (@Hom.toPath DisjointTwoLoopsQuiver _ u u ⟨rfl⟩) (Path.isCycle_toPath _)
  let C₂ : CycleClass DisjointTwoLoopsQuiver :=
    CycleClass.mk (@Hom.toPath DisjointTwoLoopsQuiver _ w w ⟨rfl⟩) (Path.isCycle_toPath _)
  have hw_mem : w ∈ C₁.vertices := by
    rw [(huniq.uniq C₁).trans (huniq.uniq C₂).symm]; exact CycleClass.base_mem_vertices _ _
  rw [CycleClass.mem_vertices_mk, Path.vertices_toPath] at hw_mem
  exact (List.mem_cons.mp hw_mem).elim Bool.noConfusion fun h ↦
    Bool.noConfusion (List.mem_singleton.mp h)

/-- Combined nontrivial positive and negative existence witness for `Quiver.HasDisjointCycles`. -/
theorem exists_nontrivial_hasDisjointCycles_and_not :
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V), HasDisjointCycles V) ∧
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V), ¬ HasDisjointCycles V) :=
  ⟨⟨DisjointTwoLoopsQuiver, inferInstance, inferInstance, hasDisjointCycles_disjointTwoLoopsQuiver⟩,
   ⟨CompleteTwoQuiver, inferInstance, inferInstance, not_hasDisjointCycles_completeTwoQuiver⟩⟩

/-- Combined nontrivial positive and negative existence witness for `Quiver.IsComet`. -/
theorem exists_nontrivial_isComet_and_not :
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V), IsComet V) ∧
    (∃ (V : Type) (_ : Quiver.{0} V) (_ : Nontrivial V), ¬ IsComet V) := by
  refine ⟨?_, ⟨DisjointTwoLoopsQuiver, inferInstance, inferInstance,
    not_isComet_disjointTwoLoopsQuiver⟩⟩
  let q : Quiver.{0} Bool := ⟨fun _ b ↦ PLift (b = true)⟩
  have hns : @HasNoSinks Bool q := fun u hu ↦
    (@TauCeti.Quiver.IsSink.isEmpty_hom Bool q u hu true).elim ⟨rfl⟩
  have hnoexit : ∀ C : @CycleClass Bool q, ¬ @CycleClass.HasExit Bool q C := fun C ↦ by
    induction C using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨_, c, _⟩; change ¬ @Path.HasExit Bool q _ _ c
      rintro ⟨_, _, _, -, e, -, f, -, hne⟩
      cases e with | up hy => cases f with | up hz => subst hy hz; exact hne rfl
  have hmulti := @isMultiHeadedComet_of_hasNoSinks_of_forall_not_hasExit Bool q hns hnoexit
  let loop : @Path Bool q true true := @Hom.toPath Bool q true true ⟨rfl⟩
  have hloop : @Path.IsCycle Bool q true loop := @Path.isCycle_toPath Bool q true ⟨rfl⟩
  refine ⟨Bool, q, inferInstance, hmulti, ⟨⟨⟨@CycleClass.mk Bool q true loop hloop⟩, fun C ↦ ?_⟩⟩⟩
  induction C using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨v, c, hc⟩
    cases c with
    | nil => exact absurd hc (@Path.not_isCycle_nil Bool q v)
    | @cons x _ p e =>
      have hv : v = true := e.down; subst hv
      have heq : @Path.cons Bool q true x true p e = loop := hmulti.1 true _ loop hc hloop
      exact congrArg (Quotient.mk (@BasedCycle.rotationSetoid Bool q))
        (Sigma.ext rfl (heq_of_eq (Subtype.ext heq)))
end DisjointCyclesWitnesses

end Quiver
