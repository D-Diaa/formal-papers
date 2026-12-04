module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.CanonicalMap
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarEmbed
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarExistence
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarOmit
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models

import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.GluePlanar
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarity
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Combinatorics.Compactness

/-!
# Kuratowski–Wagner Theorem, Infinite Compactness, and Planarity Obstructions

Develops the full Kuratowski--Wagner planarity characterization under standard Lean axioms across
finite and arbitrary (possibly infinite) simple graphs on canonical `SimpleGraph` carriers:

1. **Finite planar-map existence & five-way equivalence**:
   - `SimpleGraph.IsKuratowskiPlanar.to_isWagnerPlanar` and
     `SimpleGraph.isKuratowskiPlanar_iff_isWagnerPlanar`: full equivalence of Kuratowski
     topological-minor exclusion and Wagner minor exclusion on arbitrary vertex types.
   - `SimpleGraph.IsWagnerPlanar.exists_isPlanarMap`: every finite Wagner-planar graph (without
     any `3`-connectedness restriction) admits a genus-`0` combinatorial planar map
     `SimpleGraph.IsPlanarMap`, proved via edge-maximal Kuratowski-planar extensions and `m = 1`
     facial path gluing along `2`-separators.
   - `SimpleGraph.exists_isPlanarMap_iff_isWagnerPlanar`,
     `SimpleGraph.exists_isPlanarMap_iff_isTopologicallyPlanar`,
     `SimpleGraph.isTopologicallyPlanar_iff_straightLine_drawing`, and
     `SimpleGraph.tfae_planar_finite`: five-way equivalence for finite graphs between topological
     planarity in `ℂ`, straight-line planar drawings, Kuratowski planarity, Wagner planarity, and
     genus-`0` planar map existence.
2. **Infinite compactness & locally finite rotation schemes**:
   - `SimpleGraph.isMinor_iff_exists_finite_induce` and
     `SimpleGraph.isTopologicalMinor_iff_exists_finite_induce`: finite-witness compactness for
     finite minors and topological minors in arbitrary host graphs.
   - `SimpleGraph.isWagnerPlanar_iff_forall_finite_induce`,
     `SimpleGraph.isKuratowskiPlanar_iff_forall_finite_induce`,
     `SimpleGraph.isWagnerPlanar_iff_forall_finite_isTopologicallyPlanar`,
     `SimpleGraph.isWagnerPlanar_iff_forall_finite_straightLine_drawing`,
     `SimpleGraph.isWagnerPlanar_iff_forall_finite_exists_isPlanarMap`, and
     `SimpleGraph.tfae_planar_infinite`: infinite compactness characterizations on `Type u`.
   - `SimpleGraph.IsWagnerPlanar.exists_isLocalPlanarScheme`,
     `SimpleGraph.IsLocalPlanarScheme.isWagnerPlanar`, and
     `SimpleGraph.exists_isLocalPlanarScheme_iff_isWagnerPlanar`: Rado-selection compactness bridge
     showing every connected locally finite Wagner-planar graph admits a locally planar rotation
     scheme, and conversely.
3. **Forbidden-minor obstruction set of planarity**:
   - `SimpleGraph.isMinorClosedPred_isWagnerPlanar`,
     `SimpleGraph.isMinorClosedPred_isTopologicallyPlanar`,
     `SimpleGraph.isMinorMinimalObstruction_isWagnerPlanar_iff`,
     `SimpleGraph.isMinorMinimalObstruction_isTopologicallyPlanar_iff`,
     `SimpleGraph.minorObstructionSet_isWagnerPlanar`, and
     `SimpleGraph.minorObstructionSet_isTopologicallyPlanar`: characterization of the skeletal
     forbidden-minor obstruction set as `{skeletalRepr K₅, skeletalRepr K₃,₃}`.
4. **Concrete positive and sharpness witnesses**:
   - Positive witnesses on `completeGraph (Fin 4)` and `Combinatorics.Grid.rectGridGraph 3 3`,
     and negative/sharpness witnesses on `completeGraph (Fin 5)`,
     `completeBipartiteGraph (Fin 3) (Fin 3)`, and `SimpleGraph.petersenGraph`.
-/

public section

namespace SimpleGraph

/-! ### 1. Kuratowski–Wagner Equivalence and Finite Planar-Map Existence -/

section FinitePlanarity

universe u

/-- Under standard Lean axioms, every Kuratowski-planar simple graph on an arbitrary vertex type
is Wagner-planar (excludes `K₅` and `K₃,₃` as minors). -/
theorem IsKuratowskiPlanar.to_isWagnerPlanar {V : Type*} {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) : G.IsWagnerPlanar := by
  have hdeg : ∀ w : Fin 3 ⊕ Fin 3,
      ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet w).ncard ≤ 3 := by
    rintro (i | j)
    · refine (Set.ncard_le_ncard (t := Set.range Sum.inr) fun x hx ↦ ?_).trans
        (by rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin])
      rcases x with _ | j
      · simp [mem_neighborSet] at hx
      · exact ⟨j, rfl⟩
    · refine (Set.ncard_le_ncard (t := Set.range Sum.inl) fun x hx ↦ ?_).trans
        (by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin])
      rcases x with i | _
      · exact ⟨i, rfl⟩
      · simp [mem_neighborSet] at hx
  have hnot33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    rw [isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
      (fun _ ↦ Set.toFinite _) hdeg]
    exact hG.not_isTopologicalMinor_completeBipartiteGraph_fin3
  refine ⟨fun h5 ↦ ?_, hnot33⟩
  rcases isTopologicalMinor_completeGraph_fin5_or_isMinor_completeBipartiteGraph_fin3 h5 with
    ht5 | hm33
  · exact hG.not_isTopologicalMinor_completeGraph_fin5 ht5
  · exact hnot33 hm33

/-- Under standard Lean axioms, a simple graph on an arbitrary vertex type is Kuratowski-planar if
and only if it is Wagner-planar. -/
theorem isKuratowskiPlanar_iff_isWagnerPlanar {V : Type*} (G : SimpleGraph V) :
    G.IsKuratowskiPlanar ↔ G.IsWagnerPlanar :=
  ⟨IsKuratowskiPlanar.to_isWagnerPlanar, IsWagnerPlanar.isKuratowskiPlanar⟩

private lemma exists_isPlanarMap_glue_two_sep {W : Type*} [Finite W] {M : SimpleGraph W}
    {x y : W} (hxy_ne : x ≠ y) (hxy_adj : M.Adj x y)
    {A B : Set W} (hdisj : Disjoint A B) (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B)
    (hcov : ∀ v : W, v ∈ A ∨ v ∈ B ∨ v = x ∨ v = y)
    (hnoedge : ∀ ⦃u v : W⦄, M.Adj u v → u ∈ A → v ∈ B → False)
    {R₁ : (M.induce (A ∪ ({x, y} : Set W))).RotationScheme} (hP₁ : IsPlanarMap R₁)
    {R₂ : (M.induce (B ∪ ({x, y} : Set W))).RotationScheme} (hP₂ : IsPlanarMap R₂) :
    ∃ R : M.RotationScheme, IsPlanarMap R := by
  classical
  let S₁ : Set W := A ∪ ({x, y} : Set W)
  let S₂ : Set W := B ∪ ({x, y} : Set W)
  let p₁ : Fin 2 → S₁ := ![⟨x, Or.inr (Or.inl rfl)⟩, ⟨y, Or.inr (Or.inr rfl)⟩]
  let p₂ : Fin 2 → S₂ := ![⟨x, Or.inr (Or.inl rfl)⟩, ⟨y, Or.inr (Or.inr rfl)⟩]
  have hp₁_inj : Function.Injective p₁ := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy_ne (congrArg Subtype.val h)).elim
    · exact (hxy_ne (congrArg Subtype.val h).symm).elim
    · rfl
  have hp₂_inj : Function.Injective p₂ := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy_ne (congrArg Subtype.val h)).elim
    · exact (hxy_ne (congrArg Subtype.val h).symm).elim
    · rfl
  have hp₁_adj : ∀ i j : Fin 2,
      (M.induce S₁).Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp
    · simp [p₁, hxy_adj]
    · simp [p₁, hxy_adj.symm]
    · simp
  have hp₂_adj : ∀ i j : Fin 2,
      (M.induce S₂).Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp
    · simp [p₂, hxy_adj]
    · simp [p₂, hxy_adj.symm]
    · simp
  have hPglue : IsPlanarMap
      (glueRot R₁ R₂ (m := 1) le_rfl hp₁_inj hp₂_inj hp₁_adj hp₂_adj
        (fun i hi ↦ (by omega : False).elim) (fun i hi ↦ (by omega : False).elim)) :=
    glueRot_isPlanarMap hP₁ hP₂ le_rfl hp₁_inj hp₂_inj hp₁_adj hp₂_adj
      (fun i hi ↦ (by omega : False).elim) (fun i hi ↦ (by omega : False).elim)
  have hnot_range_p₂ : ∀ w : W, w ∈ B → ∀ hw : w ∈ S₂, ⟨w, hw⟩ ∉ Set.range p₂ := by
    rintro w hwB _ ⟨i, hi⟩
    have hval : (p₂ i).1 = w := congrArg Subtype.val hi
    fin_cases i
    · change x = w at hval
      exact hxB (hval ▸ hwB)
    · change y = w at hval
      exact hyB (hval ▸ hwB)
  have hS₂_of_not_range : ∀ u : {v : S₂ // v ∉ Set.range p₂}, u.1.1 ∈ B := by
    rintro ⟨⟨w, hwS₂⟩, hnot⟩
    rcases hwS₂ with hwB | hwxy
    · exact hwB
    · exfalso
      rcases hwxy with rfl | rfl
      · exact hnot ⟨0, Subtype.ext rfl⟩
      · exact hnot ⟨1, Subtype.ext rfl⟩
  let toW : GlueV S₁ p₂ → W := Sum.elim Subtype.val (fun u ↦ u.1.1)
  let fromW : W → GlueV S₁ p₂ := fun w ↦
    if hw : w ∈ S₁ then .inl ⟨w, hw⟩
    else
      have hwB : w ∈ B := by
        rcases hcov w with h | h | rfl | rfl
        · exact (hw (Or.inl h)).elim
        · exact h
        · exact (hw (Or.inr (Or.inl rfl))).elim
        · exact (hw (Or.inr (Or.inr rfl))).elim
      .inr ⟨⟨w, Or.inl hwB⟩, hnot_range_p₂ w hwB (Or.inl hwB)⟩
  have hleft : Function.LeftInverse fromW toW := by
    rintro (⟨w, hw⟩ | ⟨⟨w, hwS₂⟩, hnot⟩)
    · simp [toW, fromW, hw]
    · have hwB : w ∈ B := hS₂_of_not_range ⟨⟨w, hwS₂⟩, hnot⟩
      have hwS₁ : w ∉ S₁ := by
        rintro (hwA | hwxy)
        · exact Set.disjoint_left.mp hdisj hwA hwB
        · rcases hwxy with rfl | rfl
          · exact hxB hwB
          · exact hyB hwB
      simp [toW, fromW, hwS₁]
  have hright : Function.RightInverse fromW toW := by
    intro w
    by_cases hw : w ∈ S₁ <;> simp [toW, fromW, hw]
  let e : glueGraph (M.induce S₁) (M.induce S₂) p₁ p₂ ≃g M :=
    { toFun := toW
      invFun := fromW
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro u v
        rcases u with ⟨u, huS₁⟩ | ⟨⟨u, huS₂⟩, hun⟩ <;>
          rcases v with ⟨v, hvS₁⟩ | ⟨⟨v, hvS₂⟩, hvn⟩
        · rfl
        · have hvB : v ∈ B := hS₂_of_not_range ⟨⟨v, hvS₂⟩, hvn⟩
          constructor
          · intro hadj
            change M.Adj u v at hadj
            rcases huS₁ with huA | huxy
            · exact (hnoedge hadj huA hvB).elim
            · rcases huxy with rfl | rfl
              · exact ⟨0, rfl, hadj⟩
              · exact ⟨1, rfl, hadj⟩
          · rintro ⟨i, hi, hadj⟩
            have hux : u = (p₁ i).1 := congrArg Subtype.val hi.symm
            have hpx : (p₁ i).1 = (p₂ i).1 := by fin_cases i <;> rfl
            change M.Adj u v
            rw [hux, hpx]
            exact hadj
        · have huB : u ∈ B := hS₂_of_not_range ⟨⟨u, huS₂⟩, hun⟩
          constructor
          · intro hadj
            change M.Adj u v at hadj
            rcases hvS₁ with hvA | hvxy
            · exact (hnoedge hadj.symm hvA huB).elim
            · rcases hvxy with rfl | rfl
              · exact ⟨0, rfl, hadj⟩
              · exact ⟨1, rfl, hadj⟩
          · rintro ⟨i, hi, hadj⟩
            have hvx : v = (p₁ i).1 := congrArg Subtype.val hi.symm
            have hpx : (p₁ i).1 = (p₂ i).1 := by fin_cases i <;> rfl
            change M.Adj u v
            rw [hvx, hpx]
            exact hadj
        · rfl }
  exact ⟨e.mapRotationScheme _, e.isPlanarMap_mapRotationScheme.mpr hPglue⟩

/-- **Finite Planar-Map Existence Theorem**: every finite Wagner-planar simple graph admits a
genus-`0` combinatorial planar map (`SimpleGraph.IsPlanarMap`), without any `3`-connectedness
assumption. -/
theorem IsWagnerPlanar.exists_isPlanarMap {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : ∃ R : G.RotationScheme, IsPlanarMap R := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (K : SimpleGraph W),
      Nat.card W = n → K.IsWagnerPlanar → ∃ R : K.RotationScheme, IsPlanarMap R from
    h (Nat.card V) G rfl hG
  intro n
  refine Nat.strongRecOn (motive := fun k ↦ ∀ {W : Type u} [Finite W] (K : SimpleGraph W),
      Nat.card W = k → K.IsWagnerPlanar → ∃ R : K.RotationScheme, IsPlanarMap R) n fun n ih ↦ ?_
  intro W _ K hn hKW
  by_cases h4 : Nat.card W ≤ 4
  · let eqv : W ≃ Fin (Nat.card W) := Finite.equivFin W
    let f : W → Fin 4 := fun w ↦ Fin.castLE h4 (eqv w)
    have hf : Function.Injective f := (Fin.castLE_injective h4).comp eqv.injective
    have hadj : ∀ ⦃u v : W⦄, K.Adj u v → (completeGraph (Fin 4)).Adj (f u) (f v) :=
      fun _ _ h ↦ hf.ne h.ne
    exact isPlanarMap_k4RotationScheme.exists_of_isMinor (IsMinor.of_injective_of_adj hf hadj)
  · have h5 : 5 ≤ Nat.card W := by omega
    obtain ⟨M, hKM, hMK, hmax⟩ := exists_maximal_isKuratowskiPlanar hKW.isKuratowskiPlanar
    have hMW : M.IsWagnerPlanar := hMK.to_isWagnerPlanar
    by_cases h3 : M.IsVertexConnected 3
    · obtain ⟨RM, hPRM⟩ := exists_isPlanarMap_of_threeConnected_isWagnerPlanar h3 hMW
      exact hPRM.exists_of_le hKM
    · have h2 : M.IsVertexConnected 2 :=
        isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK (by omega) hmax
      rw [isVertexConnected_iff] at h3
      push Not at h3
      have hcard_enat : (3 : ENat) + 1 ≤ ENat.card W := by
        rw [ENat.card_eq_coe_natCard]
        exact_mod_cast (show 4 ≤ Nat.card W by omega)
      obtain ⟨s, hs_lt, hdisc⟩ := h3 hcard_enat
      have hs_ge2 : (2 : ENat) ≤ s.encard := by
        by_contra hlt2
        push Not at hlt2
        exact hdisc ((isVertexConnected_iff.mp h2).2 hlt2)
      have hs_eq2 : s.encard = 2 := by
        have hfin : s.Finite := Set.toFinite s
        rw [← hfin.cast_ncard_eq] at hs_lt hs_ge2 ⊢
        have h1 : s.ncard < 3 := by exact_mod_cast hs_lt
        have h2' : 2 ≤ s.ncard := by exact_mod_cast hs_ge2
        exact_mod_cast (show s.ncard = 2 by omega)
      obtain ⟨x, y, hxy_ne, rfl⟩ := Set.encard_eq_two.mp hs_eq2
      obtain ⟨hxy_adj, A, B, hAne, hBne, hdisj, hxA, hyA, hxB, hyB, hcov, hnoedge⟩ :=
        adj_of_two_separator_of_maximal_isKuratowskiPlanar hMK (by omega) hmax hxy_ne hdisc
      have hSA_lt : Nat.card ↥(A ∪ ({x, y} : Set W)) < n := by
        obtain ⟨b₀, hb₀B⟩ := hBne
        have hsub : A ∪ ({x, y} : Set W) ⊂ Set.univ := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦ ?_⟩
          have hb₀ : b₀ ∈ A ∪ ({x, y} : Set W) := heq.symm ▸ Set.mem_univ b₀
          rcases hb₀ with hbA | rfl | rfl
          · exact Set.disjoint_left.mp hdisj hbA hb₀B
          · exact hxB hb₀B
          · exact hyB hb₀B
        rw [Nat.card_coe_set_eq, ← hn, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      have hSB_lt : Nat.card ↥(B ∪ ({x, y} : Set W)) < n := by
        obtain ⟨a₀, ha₀A⟩ := hAne
        have hsub : B ∪ ({x, y} : Set W) ⊂ Set.univ := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦ ?_⟩
          have ha₀ : a₀ ∈ B ∪ ({x, y} : Set W) := heq.symm ▸ Set.mem_univ a₀
          rcases ha₀ with haB | rfl | rfl
          · exact Set.disjoint_left.mp hdisj ha₀A haB
          · exact hxA ha₀A
          · exact hyA ha₀A
        rw [Nat.card_coe_set_eq, ← hn, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      obtain ⟨R₁, hP₁⟩ := ih _ hSA_lt (M.induce (A ∪ {x, y})) rfl
        (hMW.of_isMinor (isMinor_induce M _))
      obtain ⟨R₂, hP₂⟩ := ih _ hSB_lt (M.induce (B ∪ {x, y})) rfl
        (hMW.of_isMinor (isMinor_induce M _))
      obtain ⟨RM, hPRM⟩ := exists_isPlanarMap_glue_two_sep hxy_ne hxy_adj hdisj hxA hyA hxB hyB
        hcov hnoedge hP₁ hP₂
      exact hPRM.exists_of_le hKM

/-- A finite simple graph admits a genus-`0` combinatorial planar map if and only if it is
Wagner-planar. -/
theorem exists_isPlanarMap_iff_isWagnerPlanar {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ R : G.RotationScheme, IsPlanarMap R) ↔ G.IsWagnerPlanar :=
  ⟨fun ⟨_, hP⟩ ↦ hP.isWagnerPlanar, IsWagnerPlanar.exists_isPlanarMap⟩

/-- Every finite Kuratowski-planar simple graph admits a straight-line planar drawing in `ℂ`. -/
private lemma isKuratowskiPlanar_exists_straightLine {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) :
    ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
  exists_straightLine_planarDrawing_of_isKuratowskiPlanar
    (fun _ hH ↦ hH.to_isWagnerPlanar) hG

/-- A finite simple graph admits a topological planar drawing in `ℂ` if and only if it admits a
straight-line planar drawing in `ℂ`. -/
theorem isTopologicallyPlanar_iff_straightLine_drawing {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔
      ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
  ⟨fun h ↦ isKuratowskiPlanar_exists_straightLine h.isKuratowskiPlanar,
    fun ⟨ν, hD⟩ ↦ isTopologicallyPlanar_iff.mpr ⟨ν, _, hD⟩⟩

/-- A finite simple graph admits a genus-`0` combinatorial planar map if and only if it is
topologically planar in `ℂ`. -/
theorem exists_isPlanarMap_iff_isTopologicallyPlanar {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ R : G.RotationScheme, IsPlanarMap R) ↔ G.IsTopologicallyPlanar := by
  rw [exists_isPlanarMap_iff_isWagnerPlanar]
  exact ⟨fun hW ↦ (isTopologicallyPlanar_iff_straightLine_drawing G).mpr
      (isKuratowskiPlanar_exists_straightLine hW.isKuratowskiPlanar),
    IsTopologicallyPlanar.isWagnerPlanar⟩

/-- **Unified Finite Planarity Characterization (Kuratowski--Wagner--Fáry--Rotation-Map)**:
for every finite simple graph `G`, topological planarity in `ℂ`, straight-line planar drawing in
`ℂ`, Kuratowski topological-minor exclusion, Wagner minor exclusion, and existence of a genus-`0`
combinatorial planar map are all equivalent. -/
theorem tfae_planar_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsTopologicallyPlanar,
      ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)),
      G.IsKuratowskiPlanar,
      G.IsWagnerPlanar,
      ∃ R : G.RotationScheme, IsPlanarMap R
    ] := by
  tfae_have 1 → 3 := IsTopologicallyPlanar.isKuratowskiPlanar
  tfae_have 3 → 2 := isKuratowskiPlanar_exists_straightLine
  tfae_have 2 → 1 := fun ⟨ν, hD⟩ ↦ isTopologicallyPlanar_iff.mpr ⟨ν, _, hD⟩
  tfae_have 3 ↔ 4 := isKuratowskiPlanar_iff_isWagnerPlanar G
  tfae_have 5 ↔ 4 := exists_isPlanarMap_iff_isWagnerPlanar G
  tfae_finish

end FinitePlanarity

/-! ### 2. Infinite Compactness and Locally Finite Rotation Schemes -/

section InfiniteCompactness

universe u

/-- A finite simple graph `H` is a minor of `G` if and only if it is a minor of some finite
induced subgraph `G.induce (S : Set V)`. -/
theorem isMinor_iff_exists_finite_induce {W : Type*} {V : Type u} [Finite W]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    IsMinor H G ↔ ∃ S : Finset V, IsMinor H (G.induce (S : Set V)) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨_, hS⟩ ↦ hS.trans (isMinor_induce G _)⟩
  classical
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (isMinor_iff H G).mp hmin
  let r : W → V := fun a ↦ (hBne a).choose
  have hr : ∀ a, r a ∈ B a := fun a ↦ (hBne a).choose_spec
  let pairWit : ∀ a b : W, H.Adj a b → {p : V × V // p.1 ∈ B a ∧ p.2 ∈ B b ∧ G.Adj p.1 p.2} :=
    fun a b hab ↦
      let h := hBadj hab
      ⟨(h.choose, h.choose_spec.2.choose),
        h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2⟩
  let pts : W → Set V := fun a ↦
    {r a} ∪ ⋃ (b : W) (hab : H.Adj a b), {(pairWit a b hab).1.1} ∪
      ⋃ (b' : W) (hba : H.Adj b' a), {(pairWit b' a hba).1.2}
  have hpts_sub : ∀ a, pts a ⊆ B a := by
    intro a x hx
    rcases hx with rfl | hx
    · exact hr a
    · rcases Set.mem_iUnion₂.mp hx with ⟨b, hab, rfl | hx'⟩
      · exact (pairWit a b hab).2.1
      · rcases Set.mem_iUnion₂.mp hx' with ⟨b', hba, rfl⟩
        exact (pairWit b' a hba).2.2.1
  have hpts_fin : ∀ a, (pts a).Finite := fun a ↦
    (Set.finite_singleton _).union
      (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
        (Set.finite_singleton _).union
          (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _))
  let walkSet : ∀ a, pts a → Set V := fun a x ↦
    let w := ((hBconn a).preconnected ⟨r a, hr a⟩ ⟨x.1, hpts_sub a x.2⟩).some
    {v : V | ∃ y ∈ w.support, y.1 = v}
  let B' : W → Set V := fun a ↦ {r a} ∪ ⋃ x : pts a, walkSet a x
  have hB'_sub : ∀ a, B' a ⊆ B a := by
    intro a v hv
    rcases hv with rfl | hv
    · exact hr a
    · obtain ⟨_, y, _, rfl⟩ := Set.mem_iUnion.mp hv
      exact y.2
  have hB'_fin : ∀ a, (B' a).Finite := fun a ↦ by
    have _ : Finite (pts a) := (hpts_fin a).to_subtype
    refine (Set.finite_singleton _).union (Set.finite_iUnion fun x ↦ ?_)
    let w := ((hBconn a).preconnected ⟨r a, hr a⟩ ⟨x.1, hpts_sub a x.2⟩).some
    exact ((List.finite_toSet w.support).image Subtype.val).subset
      (fun _ ⟨y, hy, hye⟩ ↦ ⟨y, hy, hye⟩)
  have hB'_pts : ∀ a, pts a ⊆ B' a := fun a x hx ↦ by
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩)
    let w := ((hBconn a).preconnected ⟨r a, hr a⟩ ⟨x, hpts_sub a hx⟩).some
    exact ⟨⟨x, hpts_sub a hx⟩, w.end_mem_support, rfl⟩
  have hB'_conn : ∀ a, (G.induce (B' a)).Connected := fun a ↦ by
    refine (connected_iff _).mpr ⟨fun y₁ y₂ ↦ ?_, ⟨⟨r a, Or.inl rfl⟩⟩⟩
    have hto : ∀ y : B' a, (G.induce (B' a)).Reachable ⟨r a, Or.inl rfl⟩ y := fun y ↦ by
      rcases y.2 with hy | hy
      · have heq : y = ⟨r a, Or.inl rfl⟩ := Subtype.ext hy
        rw [heq]
      · obtain ⟨x, z, hz_mem, hzv⟩ := Set.mem_iUnion.mp hy
        let w := ((hBconn a).preconnected ⟨r a, hr a⟩ ⟨x.1, hpts_sub a x.2⟩).some
        let w' := w.takeUntil z hz_mem
        let p : (G.induce (B' a)).Walk ⟨r a, Or.inl rfl⟩
            ⟨z.1, Or.inr (Set.mem_iUnion.mpr ⟨x, z, hz_mem, rfl⟩)⟩ :=
          (w'.map { toFun := Subtype.val, map_rel' := id }).induce (B' a) (fun v hv ↦ by
            rw [Walk.support_map] at hv
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
            exact Or.inr (Set.mem_iUnion.mpr
              ⟨x, u, w.support_takeUntil_subset_support hz_mem hu, rfl⟩))
        have hy_eq : (⟨z.1, Or.inr (Set.mem_iUnion.mpr ⟨x, z, hz_mem, rfl⟩)⟩ : B' a) = y :=
          Subtype.ext hzv
        exact hy_eq ▸ ⟨p⟩
    exact (hto y₁).symm.trans (hto y₂)
  have hUfin : (⋃ a : W, B' a).Finite := Set.finite_iUnion hB'_fin
  let S : Finset V := hUfin.toFinset
  have hmemS : ∀ a v, v ∈ B' a → v ∈ (S : Set V) := fun a v hv ↦
    hUfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨a, hv⟩)
  refine ⟨S, (isMinor_iff H (G.induce (S : Set V))).mpr
    ⟨fun a ↦ {x : S | x.1 ∈ B' a}, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    exact ⟨⟨r a, hmemS a (r a) (Or.inl rfl)⟩, Or.inl rfl⟩
  · intro a
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_,
      ⟨⟨⟨r a, hmemS a (r a) (Or.inl rfl)⟩, Or.inl rfl⟩⟩⟩
    obtain ⟨w⟩ := (hB'_conn a).preconnected ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
    let φ : G.induce (B' a) →g (G.induce (S : Set V)).induce {z : S | z.1 ∈ B' a} :=
      { toFun := fun z ↦ ⟨⟨z.1, hmemS a z.1 z.2⟩, z.2⟩
        map_rel' := id }
    exact ⟨w.map φ⟩
  · intro a b hab
    exact Set.disjoint_left.mpr fun x hxa hxb ↦
      Set.disjoint_left.mp (hBdisj hab) (hB'_sub a hxa) (hB'_sub b hxb)
  · intro a b hab
    have hp1 : (pairWit a b hab).1.1 ∈ B' a :=
      hB'_pts a (Or.inr (Set.mem_iUnion₂.mpr ⟨b, hab, Or.inl rfl⟩))
    have hp2 : (pairWit a b hab).1.2 ∈ B' b :=
      hB'_pts b (Or.inr (Set.mem_iUnion₂.mpr ⟨a, hab.symm, Or.inr
        (Set.mem_iUnion₂.mpr ⟨a, hab, rfl⟩)⟩))
    exact ⟨⟨(pairWit a b hab).1.1, hmemS a _ hp1⟩, hp1,
      ⟨(pairWit a b hab).1.2, hmemS b _ hp2⟩, hp2, (pairWit a b hab).2.2.2⟩

/-- A finite simple graph `H` is a topological minor of `G` if and only if it is a topological
minor of some finite induced subgraph `G.induce (S : Set V)`. -/
theorem isTopologicalMinor_iff_exists_finite_induce {W : Type*} {V : Type u} [Finite W]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    IsTopologicalMinor H G ↔ ∃ S : Finset V, IsTopologicalMinor H (G.induce (S : Set V)) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨S, hS⟩ ↦ hS.trans (Copy.induce G (S : Set V)).isTopologicalMinor⟩
  classical
  obtain ⟨hinj, P, -, hpath, havoid, hdisj⟩ := (isTopologicalMinorModel_iff H G f).mp hf
  let U : Set V := Set.range f ∪
    ⋃ (u : W) (v : W) (h : H.Adj u v), {x : V | x ∈ (P h).support}
  have hUfin : U.Finite := (Set.finite_range f).union
    (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
      Set.finite_iUnion fun h ↦ (P h).support.finite_toSet)
  let S : Finset V := hUfin.toFinset
  let fS : W → S := fun w ↦ ⟨f w, hUfin.mem_toFinset.mpr (Or.inl ⟨w, rfl⟩)⟩
  have hfS_inj : Function.Injective fS := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  let PS : ∀ ⦃u v : W⦄, H.Adj u v → (G.induce (S : Set V)).Walk (fS u) (fS v) := fun u v h ↦
    (P h).induce (S : Set V) fun x hx ↦
      hUfin.mem_toFinset.mpr (Or.inr (Set.mem_iUnion₂.mpr ⟨u, v, Set.mem_iUnion.mpr ⟨h, hx⟩⟩))
  have hsup : ∀ ⦃u v : W⦄ (h : H.Adj u v), (PS h).support.map Subtype.val = (P h).support := by
    intro u v h
    rw [Walk.support_induce]
    exact List.unattach_attachWith
  refine ⟨S, fS, IsTopologicalMinorModel.of_unsymmetrized hfS_inj PS ?_ ?_ ?_⟩
  · intro u v h
    rw [Walk.isPath_def]
    exact List.Nodup.of_map Subtype.val (by rw [hsup h]; exact (hpath h).support_nodup)
  · intro u v h w hw
    have hw' : f w ∈ (P h).support := by
      rw [← hsup h]
      exact List.mem_map.mpr ⟨fS w, hw, rfl⟩
    exact havoid h w hw'
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    have hz₁' : z.1 ∈ (P h₁).support := by
      rw [← hsup h₁]; exact List.mem_map.mpr ⟨z, hz₁, rfl⟩
    have hz₂' : z.1 ∈ (P h₂).support := by
      rw [← hsup h₂]; exact List.mem_map.mpr ⟨z, hz₂, rfl⟩
    obtain ⟨h1, h2⟩ := hdisj h₁ h₂ hne z.1 hz₁' hz₂'
    exact ⟨h1.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h),
      h2.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)⟩

/-- **Infinite Compactness (Wagner Form)**: an arbitrary (possibly infinite) simple graph is
Wagner-planar if and only if every finite induced subgraph is Wagner-planar. -/
theorem isWagnerPlanar_iff_forall_finite_induce {V : Type u} (G : SimpleGraph V) :
    G.IsWagnerPlanar ↔ ∀ S : Finset V, (G.induce (S : Set V)).IsWagnerPlanar := by
  simp only [isWagnerPlanar_iff]
  constructor
  · intro ⟨h5, h33⟩ S
    exact ⟨fun h ↦ h5 (h.trans (isMinor_induce G _)),
      fun h ↦ h33 (h.trans (isMinor_induce G _))⟩
  · intro h
    refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
    · obtain ⟨S, hS⟩ := isMinor_iff_exists_finite_induce.mp h5
      exact (h S).1 hS
    · obtain ⟨S, hS⟩ := isMinor_iff_exists_finite_induce.mp h33
      exact (h S).2 hS

/-- **Infinite Compactness (Kuratowski Form)**: an arbitrary (possibly infinite) simple graph is
Kuratowski-planar if and only if every finite induced subgraph is Kuratowski-planar. -/
theorem isKuratowskiPlanar_iff_forall_finite_induce {V : Type u} (G : SimpleGraph V) :
    G.IsKuratowskiPlanar ↔ ∀ S : Finset V, (G.induce (S : Set V)).IsKuratowskiPlanar := by
  simp only [isKuratowskiPlanar_iff]
  constructor
  · intro ⟨h5, h33⟩ S
    exact ⟨fun h ↦ h5 (h.trans (Copy.induce G (S : Set V)).isTopologicalMinor),
      fun h ↦ h33 (h.trans (Copy.induce G (S : Set V)).isTopologicalMinor)⟩
  · intro h
    refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
    · obtain ⟨S, hS⟩ := isTopologicalMinor_iff_exists_finite_induce.mp h5
      exact (h S).1 hS
    · obtain ⟨S, hS⟩ := isTopologicalMinor_iff_exists_finite_induce.mp h33
      exact (h S).2 hS

/-- An arbitrary simple graph is Wagner-planar if and only if every finite induced subgraph is
topologically planar in `ℂ`. -/
theorem isWagnerPlanar_iff_forall_finite_isTopologicallyPlanar {V : Type u} (G : SimpleGraph V) :
    G.IsWagnerPlanar ↔ ∀ S : Finset V, (G.induce (S : Set V)).IsTopologicallyPlanar := by
  rw [isWagnerPlanar_iff_forall_finite_induce]
  refine forall_congr' fun S ↦ ?_
  exact (tfae_planar_finite (G.induce (S : Set V))).out 4 1

/-- An arbitrary simple graph is Wagner-planar if and only if every finite induced subgraph admits
a straight-line planar drawing in `ℂ`. -/
theorem isWagnerPlanar_iff_forall_finite_straightLine_drawing {V : Type u} (G : SimpleGraph V) :
    G.IsWagnerPlanar ↔
      ∀ S : Finset V, ∃ ν : ↥(S : Set V) → ℂ,
        (G.induce (S : Set V)).IsPlanarDrawing ν
          (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  rw [isWagnerPlanar_iff_forall_finite_induce]
  refine forall_congr' fun S ↦ ?_
  exact (tfae_planar_finite (G.induce (S : Set V))).out 4 2

/-- An arbitrary simple graph is Wagner-planar if and only if every finite induced subgraph admits
a genus-`0` combinatorial planar map. -/
theorem isWagnerPlanar_iff_forall_finite_exists_isPlanarMap {V : Type u} (G : SimpleGraph V) :
    G.IsWagnerPlanar ↔
      ∀ S : Finset V, ∃ R : (G.induce (S : Set V)).RotationScheme, IsPlanarMap R := by
  rw [isWagnerPlanar_iff_forall_finite_induce]
  refine forall_congr' fun S ↦ ?_
  exact (tfae_planar_finite (G.induce (S : Set V))).out 4 5

/-- **Unified Infinite Planarity Characterization**: on an arbitrary vertex type `V : Type u`,
Kuratowski planarity, Wagner planarity, finite-induced Kuratowski/Wagner/topological/straight-line
planarity, and finite-induced planar-map existence are all equivalent. -/
theorem tfae_planar_infinite {V : Type u} (G : SimpleGraph V) :
    List.TFAE [
      G.IsKuratowskiPlanar,
      G.IsWagnerPlanar,
      ∀ S : Finset V, (G.induce (S : Set V)).IsKuratowskiPlanar,
      ∀ S : Finset V, (G.induce (S : Set V)).IsWagnerPlanar,
      ∀ S : Finset V, (G.induce (S : Set V)).IsTopologicallyPlanar,
      ∀ S : Finset V, ∃ ν : ↥(S : Set V) → ℂ,
        (G.induce (S : Set V)).IsPlanarDrawing ν
          (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)),
      ∀ S : Finset V, ∃ R : (G.induce (S : Set V)).RotationScheme, IsPlanarMap R
    ] := by
  tfae_have 1 ↔ 2 := isKuratowskiPlanar_iff_isWagnerPlanar G
  tfae_have 1 ↔ 3 := isKuratowskiPlanar_iff_forall_finite_induce G
  tfae_have 2 ↔ 4 := isWagnerPlanar_iff_forall_finite_induce G
  tfae_have 2 ↔ 5 := isWagnerPlanar_iff_forall_finite_isTopologicallyPlanar G
  tfae_have 2 ↔ 6 := isWagnerPlanar_iff_forall_finite_straightLine_drawing G
  tfae_have 2 ↔ 7 := isWagnerPlanar_iff_forall_finite_exists_isPlanarMap G
  tfae_finish

/-- Every connected, locally finite Wagner-planar simple graph admits a locally planar rotation
scheme, constructed by Rado compactness over genus-`0` planar maps on closed neighborhoods. -/
theorem IsWagnerPlanar.exists_isLocalPlanarScheme {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (hW : G.IsWagnerPlanar) :
    ∃ R : G.RotationScheme, G.IsLocalPlanarScheme R := by
  classical
  have : ∀ v : V, Finite {d : G.Dart // d.fst = v} := fun v ↦
    Finite.of_injective
      (fun d : {d : G.Dart // d.fst = v} ↦
        (⟨d.1.snd, by have hadj := d.1.adj; rwa [d.2] at hadj⟩ : G.neighborSet v))
      (fun ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ heq ↦ by
        have hsnd : d₁.snd = d₂.snd := congrArg Subtype.val heq
        exact Subtype.ext (Dart.ext _ _ (Prod.ext (h₁.trans h₂.symm) hsnd)))
  let β : V → Type u := fun v ↦
    {σ : Equiv.Perm {d : G.Dart // d.fst = v} // ∀ d₁ d₂, σ.SameCycle d₁ d₂}
  have _ : ∀ v : V, Finite (β v) := fun _ ↦ Subtype.finite
  let Fs : Finset V → Set V := fun s ↦ closedNbhd G (s : Set V)
  have hFs_fin : ∀ s : Finset V, (Fs s).Finite := fun s ↦ closedNbhd_finite G s.finite_toSet
  have hPlanarMap_s : ∀ s : Finset V,
      ∃ R : (G.induce (Fs s)).RotationScheme, IsPlanarMap R := by
    intro s
    have _ : Finite (Fs s) := (hFs_fin s).to_subtype
    exact (hW.of_isMinor (isMinor_induce G (Fs s))).exists_isPlanarMap
  let Rs : ∀ s : Finset V, (G.induce (Fs s)).RotationScheme := fun s ↦ (hPlanarMap_s s).choose
  have hPRs : ∀ s : Finset V, IsPlanarMap (Rs s) := fun s ↦ (hPlanarMap_s s).choose_spec
  let dartEquivAt : ∀ (s : Finset V) (v : s),
      {d : G.Dart // d.fst = v.1} ≃
        {d : (G.induce (Fs s)).Dart // d.fst = ⟨v.1, Or.inl v.2⟩} := fun s v ↦
    { toFun := fun ⟨d, hd⟩ ↦
        ⟨⟨(⟨v.1, Or.inl v.2⟩,
            ⟨d.snd, Or.inr (Set.mem_biUnion v.2 (by have h := d.adj; rwa [hd] at h))⟩),
          by have h := d.adj; rwa [hd] at h⟩, rfl⟩
      invFun := fun ⟨d, hd⟩ ↦
        ⟨⟨(v.1, d.snd.1), by have h := d.adj; rw [hd] at h; exact h⟩, rfl⟩
      left_inv := fun ⟨d, hd⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext hd.symm rfl))
      right_inv := fun ⟨d, hd⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext hd.symm rfl)) }
  let g : (s : Finset V) → (v : s) → β v.1 := fun s v ↦
    let e := dartEquivAt s v
    let permF : Equiv.Perm {d : (G.induce (Fs s)).Dart // d.fst = ⟨v.1, Or.inl v.2⟩} :=
      { toFun := fun d ↦ ⟨(Rs s).rot d.1, ((Rs s).fst_rot d.1).trans d.2⟩
        invFun := fun d ↦ ⟨(Rs s).rot.symm d.1, ((Rs s).fst_rot_symm d.1).trans d.2⟩
        left_inv := fun d ↦ Subtype.ext ((Rs s).rot.symm_apply_apply d.1)
        right_inv := fun d ↦ Subtype.ext ((Rs s).rot.apply_symm_apply d.1) }
    ⟨e.symm.permCongr permF, by
      intro d₁ d₂
      suffices hsc : permF.SameCycle (e d₁) (e d₂) by
        obtain ⟨k, hk⟩ := hsc
        refine ⟨k, ?_⟩
        have hpow : (e.symm.permCongr permF) ^ k = e.symm.permCongr (permF ^ k) :=
          (map_zpow (Equiv.permCongrHom e.symm) permF k).symm
        rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm, hk, e.symm_apply_apply]
      obtain ⟨k, hk⟩ := (Rs s).sameCycle_of_fst_eq ((e d₁).2.trans (e d₂).2.symm)
      refine ⟨k, Subtype.ext ?_⟩
      have hpow : ∀ m : ℤ, ((permF ^ m) (e d₁)).1 = ((Rs s).rot ^ m) (e d₁).1 := by
        intro m
        induction m using Int.induction_on with
        | zero => rfl
        | succ n ih =>
          rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one,
            Equiv.Perm.mul_apply]
          exact congrArg (Rs s).rot ih
        | pred n ih =>
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
            zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          exact congrArg (Rs s).rot.symm ih
      exact (hpow k).trans hk⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype g
  let rotG : Equiv.Perm G.Dart :=
    { toFun := fun d ↦ ((χ d.fst).1 ⟨d, rfl⟩).1
      invFun := fun d ↦ ((χ d.fst).1.symm ⟨d, rfl⟩).1
      left_inv := fun d ↦ by
        have hgen : ∀ {v : V} (hv : ((χ d.fst).1 ⟨d, rfl⟩).1.fst = v)
            (hv' : d.fst = v),
            ((χ v).1.symm ⟨((χ d.fst).1 ⟨d, rfl⟩).1, hv⟩).1 = d := by
          intro v hv hv'
          cases hv'
          have hsub : (⟨((χ d.fst).1 ⟨d, rfl⟩).1, hv⟩ : {d' : G.Dart // d'.fst = d.fst}) =
              (χ d.fst).1 ⟨d, rfl⟩ := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
        exact hgen rfl ((χ d.fst).1 ⟨d, rfl⟩).2.symm
      right_inv := fun d ↦ by
        have hgen : ∀ {v : V} (hv : ((χ d.fst).1.symm ⟨d, rfl⟩).1.fst = v)
            (hv' : d.fst = v),
            ((χ v).1 ⟨((χ d.fst).1.symm ⟨d, rfl⟩).1, hv⟩).1 = d := by
          intro v hv hv'
          cases hv'
          have hsub :
              (⟨((χ d.fst).1.symm ⟨d, rfl⟩).1, hv⟩ : {d' : G.Dart // d'.fst = d.fst}) =
                (χ d.fst).1.symm ⟨d, rfl⟩ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        exact hgen rfl ((χ d.fst).1.symm ⟨d, rfl⟩).2.symm }
  let R : G.RotationScheme :=
    { rot := rotG
      fst_rot := fun d ↦ ((χ d.fst).1 ⟨d, rfl⟩).2
      sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
        obtain ⟨k, hk⟩ := (χ d₁.fst).2 ⟨d₁, rfl⟩ ⟨d₂, hfst.symm⟩
        refine ⟨k, ?_⟩
        have hrot_gen : ∀ {v : V} {d : G.Dart} (hd : d.fst = v),
            rotG d = ((χ v).1 ⟨d, hd⟩).1 := fun hd ↦ by cases hd; rfl
        have hrotsym_gen : ∀ {v : V} {d : G.Dart} (hd : d.fst = v),
            rotG.symm d = ((χ v).1.symm ⟨d, hd⟩).1 := fun hd ↦ by cases hd; rfl
        have hpow : ∀ (m : ℤ) (d : G.Dart) (hd : d.fst = d₁.fst),
            (rotG ^ m) d = (((χ d₁.fst).1 ^ m) ⟨d, hd⟩).1 := by
          intro m
          induction m using Int.induction_on with
          | zero => intro d hd; rfl
          | succ n ih =>
            intro d hd
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, ih d hd]
            exact hrot_gen (((χ d₁.fst).1 ^ n) ⟨d, hd⟩).2
          | pred n ih =>
            intro d hd
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
              zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih d hd]
            exact hrotsym_gen (((χ d₁.fst).1 ^ (- (n : ℤ))) ⟨d, hd⟩).2
        exact (hpow k d₁ rfl).trans (congrArg Subtype.val hk) }
  refine ⟨R, (isLocalPlanarScheme_and_isWagnerPlanar_of_finite_embed G hconn R fun F hFfin ↦ ?_).1⟩
  obtain ⟨t, hst, ht⟩ := hχ hFfin.toFinset
  have _ : Finite (Fs t) := (hFs_fin t).to_subtype
  let ι : F → Fs t := fun x ↦ ⟨x.1, Or.inl (hst (hFfin.mem_toFinset.mpr x.2))⟩
  refine ⟨Fs t, inferInstance, G.induce (Fs t), Rs t, ι, hPRs t,
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Fs t → V) h),
    fun _ _ ↦ Iff.rfl, fun x hxint ↦ ?_⟩
  refine ⟨fun u hu ↦ ?_, fun d hdx y hdy hadj ↦ ?_⟩
  · exact ⟨⟨u.1, hxint u.1 hu⟩, Subtype.ext rfl⟩
  · have hxr_adj : G.Adj x.1 (R.rot d).snd := by
      have h1 := R.fst_rot d
      rw [hdx] at h1
      have h2 := (R.rot d).adj
      rw [h1] at h2
      exact h2
    refine ⟨⟨(R.rot d).snd, hxint (R.rot d).snd hxr_adj⟩, ?_, rfl⟩
    have hx_mem : x.1 ∈ hFfin.toFinset := hFfin.mem_toFinset.mpr x.2
    have hrot_gen : ∀ {v : V} (hv : v ∈ hFfin.toFinset) (hv_eq : d.fst = v),
        R.rot d = ((g t (Set.inclusion hst ⟨v, hv⟩)).1 ⟨d, hv_eq⟩).1 := by
      intro v hv hv_eq
      cases hv_eq
      exact congrArg (fun z : β d.fst ↦ (z.1 ⟨d, rfl⟩).1) (ht ⟨d.fst, hv⟩)
    have hrot_eq := hrot_gen hx_mem hdx
    have hsnd := congrArg (fun z : G.Dart ↦ z.snd) hrot_eq
    have hd_dart : (dartEquivAt t (Set.inclusion hst ⟨x.1, hx_mem⟩) ⟨d, hdx⟩).1 =
        ⟨(ι x, ι y), hadj⟩ := by
      apply Dart.ext; apply Prod.ext
      · rfl
      · exact Subtype.ext hdy
    have hg_snd : ((g t (Set.inclusion hst ⟨x.1, hx_mem⟩)).1 ⟨d, hdx⟩).1.snd =
        ((Rs t).rot ⟨(ι x, ι y), hadj⟩).snd.1 := by
      change (((Rs t).rot (dartEquivAt t (Set.inclusion hst ⟨x.1, hx_mem⟩) ⟨d, hdx⟩).1)).snd.1 =
        _
      rw [hd_dart]
    exact Subtype.ext (hsnd.trans hg_snd).symm

private lemma isVertexConnected_two_induce_of_topologicalMinorModel {W : Type*} {V : Type u}
    [Finite W] {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (h4 : 4 ≤ Nat.card W) (hdeg1 : ∀ w : W, ∃ u : W, H.Adj w u)
    (hdelV : ∀ u₀ : W, (H.induce ({u₀}ᶜ : Set W)).Preconnected)
    (hdelE : ∀ a b : W, H.Adj a b → (H.deleteEdges {s(a, b)}).Preconnected)
    (hf : IsTopologicalMinorModel H G f) :
    ∃ B : Set V, B.Finite ∧ 4 ≤ B.encard ∧ (G.induce B).IsVertexConnected 2 ∧
      IsTopologicalMinor H (G.induce B) := by
  classical
  obtain ⟨hinj, P, hsymm, hpath, havoid, hdisj⟩ := (isTopologicalMinorModel_iff H G f).mp hf
  let B : Set V := ⋃ (u : W) (v : W) (h : H.Adj u v), {x : V | x ∈ (P h).support}
  have hBfin : B.Finite := Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
    Set.finite_iUnion fun h ↦ (P h).support.finite_toSet
  have hf_mem : ∀ w : W, f w ∈ B := fun w ↦ by
    obtain ⟨u, hwu⟩ := hdeg1 w
    exact Set.mem_iUnion₂.mpr ⟨w, u, Set.mem_iUnion.mpr ⟨hwu, (P hwu).start_mem_support⟩⟩
  have hB4 : (4 : ENat) ≤ B.encard := by
    have hle : ENat.card W ≤ ENat.card B :=
      @ENat.card_le_card_of_injective W B (fun w : W ↦ (⟨f w, hf_mem w⟩ : B))
        (fun _ _ h ↦ hinj (congrArg Subtype.val h))
    rw [ENat.card_coe_set_eq] at hle
    rw [ENat.card_eq_coe_natCard] at hle
    exact le_trans (by exact_mod_cast h4) hle
  have hmem_walk : ∀ ⦃u v : W⦄ (h : H.Adj u v) ⦃z : V⦄, z ∈ (P h).support → z ∈ B :=
    fun u v h _ hz ↦ Set.mem_iUnion₂.mpr ⟨u, v, Set.mem_iUnion.mpr ⟨h, hz⟩⟩
  have hHB : IsTopologicalMinor H (G.induce B) := by
    refine ⟨fun w ↦ ⟨f w, hf_mem w⟩, IsTopologicalMinorModel.of_unsymmetrized
      (fun _ _ h ↦ hinj (congrArg Subtype.val h))
      (fun u v h ↦ (P h).induce B fun x hx ↦ hmem_walk h hx) ?_ ?_ ?_⟩
    · intro u v h
      rw [Walk.isPath_def]
      have hsup : ((P h).induce B fun x hx ↦ hmem_walk h hx).support.map Subtype.val =
          (P h).support := by
        rw [Walk.support_induce]
        exact List.unattach_attachWith
      exact List.Nodup.of_map Subtype.val (by rw [hsup]; exact (hpath h).support_nodup)
    · intro u v h w hw
      have hsup : ((P h).induce B fun x hx ↦ hmem_walk h hx).support.map Subtype.val =
          (P h).support := by
        rw [Walk.support_induce]
        exact List.unattach_attachWith
      exact havoid h w (hsup ▸ List.mem_map.mpr ⟨⟨f w, hf_mem w⟩, hw, rfl⟩)
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
      have hsup₁ : ((P h₁).induce B fun x hx ↦ hmem_walk h₁ hx).support.map Subtype.val =
          (P h₁).support := by
        rw [Walk.support_induce]
        exact List.unattach_attachWith
      have hsup₂ : ((P h₂).induce B fun x hx ↦ hmem_walk h₂ hx).support.map Subtype.val =
          (P h₂).support := by
        rw [Walk.support_induce]
        exact List.unattach_attachWith
      obtain ⟨h1, h2⟩ := hdisj h₁ h₂ hne z.1
        (hsup₁ ▸ List.mem_map.mpr ⟨z, hz₁, rfl⟩)
        (hsup₂ ▸ List.mem_map.mpr ⟨z, hz₂, rfl⟩)
      exact ⟨h1.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h),
        h2.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)⟩
  refine ⟨B, hBfin, hB4, ?_, hHB⟩
  have hreach_of_walk : ∀ {z₀ x₀ y₀ : V} (p : G.Walk x₀ y₀)
      (hpB : ∀ v ∈ p.support, v ∈ B) (hpz : z₀ ∉ p.support)
      (hzB : z₀ ∈ B) (hxB : x₀ ∈ B) (hyB : y₀ ∈ B)
      (hxne : (⟨x₀, hxB⟩ : B) ≠ ⟨z₀, hzB⟩) (hyne : (⟨y₀, hyB⟩ : B) ≠ ⟨z₀, hzB⟩),
      ((G.induce B).induce ({⟨z₀, hzB⟩}ᶜ : Set B)).Reachable
        ⟨⟨x₀, hxB⟩, hxne⟩ ⟨⟨y₀, hyB⟩, hyne⟩ := by
    intro z₀ x₀ y₀ p hpB hpz hzB hxB hyB hxne hyne
    let pB := p.induce B hpB
    have hpBz : (⟨z₀, hzB⟩ : B) ∉ pB.support := fun hz ↦ by
      have hz' : z₀ ∈ pB.support.map Subtype.val := List.mem_map.mpr ⟨⟨z₀, hzB⟩, hz, rfl⟩
      have hsup : pB.support.map Subtype.val = p.support := by
        rw [Walk.support_induce]
        exact List.unattach_attachWith
      exact hpz (hsup ▸ hz')
    exact ⟨pB.induce ({⟨z₀, hzB⟩}ᶜ : Set B) fun v hv hveq ↦ hpBz (hveq ▸ hv)⟩
  have hdisj_td : ∀ {u v : V} {p : G.Walk u v} (hp : p.IsPath) {x : V} (hx : x ∈ p.support)
      {z : V}, z ≠ x → z ∈ (p.takeUntil x hx).support → z ∈ (p.dropUntil x hx).support → False := by
    intro u v p hp x hx z hzx hz1 hz2
    have hz2' : z ∈ (p.dropUntil x hx).support.tail := by
      cases hq : p.dropUntil x hx with
      | nil =>
        rw [hq, Walk.support_nil, List.mem_singleton] at hz2
        exact (hzx hz2).elim
      | cons _ r =>
        rw [hq, Walk.support_cons, List.mem_cons] at hz2
        rcases hz2 with rfl | h
        · exact (hzx rfl).elim
        · simp [h]
    have hnd : ((p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail).Nodup := by
      rw [← Walk.support_append, p.take_spec hx]
      exact hp.support_nodup
    exact (List.nodup_append.mp hnd).2.2 z hz1 z hz2' rfl
  have havoid_one : ∀ (z₀ : B), ∀ (x y : B), (hx : x ≠ z₀) → (hy : y ≠ z₀) →
      ((G.induce B).induce ({z₀}ᶜ : Set B)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro z₀
    let reachZ := fun (x y : {v : B // v ≠ z₀}) ↦
      ((G.induce B).induce ({z₀}ᶜ : Set B)).Reachable x y
    by_cases hbranch : ∃ u₀ : W, f u₀ = z₀.1
    · obtain ⟨u₀, hu₀⟩ := hbranch
      have hbranch_reach : ∀ u v : W, (hu : u ≠ u₀) → (hv : v ≠ u₀) →
          reachZ
            ⟨⟨f u, hf_mem u⟩,
              fun h ↦ hu (hinj ((congrArg Subtype.val h).trans hu₀.symm))⟩
            ⟨⟨f v, hf_mem v⟩,
              fun h ↦ hv (hinj ((congrArg Subtype.val h).trans hu₀.symm))⟩ := by
        intro u v hu hv
        obtain ⟨q₀⟩ := hdelV u₀ ⟨u, hu⟩ ⟨v, hv⟩
        suffices h : ∀ {a b : ({u₀}ᶜ : Set W)},
            (H.induce ({u₀}ᶜ : Set W)).Walk a b →
            reachZ
              ⟨⟨f a.1, hf_mem a.1⟩,
                fun h ↦ a.2 (hinj ((congrArg Subtype.val h).trans hu₀.symm))⟩
              ⟨⟨f b.1, hf_mem b.1⟩,
                fun h ↦ b.2 (hinj ((congrArg Subtype.val h).trans hu₀.symm))⟩ from h q₀
        intro a b q
        induction q with
        | nil => exact Reachable.rfl
        | @cons a b c hab _ ih =>
          have hStep : reachZ
              ⟨⟨f a.1, hf_mem a.1⟩,
                fun h ↦ a.2 (hinj ((congrArg Subtype.val h).trans hu₀.symm))⟩
              ⟨⟨f b.1, hf_mem b.1⟩,
                fun h ↦ b.2 (hinj ((congrArg Subtype.val h).trans hu₀.symm))⟩ := by
            refine hreach_of_walk (P hab) (fun _ h ↦ hmem_walk hab h) (fun hz ↦ ?_)
              z₀.2 _ _ _ _
            rcases havoid hab u₀ (hu₀.symm ▸ hz) with h | h
            · exact a.2 h.symm
            · exact b.2 h.symm
          exact hStep.trans ih
      have hto_branch : ∀ x : {v : B // v ≠ z₀},
          ∃ w : W, ∃ hw : w ≠ u₀,
            reachZ x ⟨⟨f w, hf_mem w⟩,
              fun h ↦ hw (hinj ((congrArg Subtype.val h).trans hu₀.symm))⟩ := by
        rintro ⟨⟨x, hxB⟩, hxz⟩
        simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hxB
        obtain ⟨a, b, hab, hxp⟩ := hxB
        have hx_ne_z : x ≠ z₀.1 := fun h ↦ hxz (Subtype.ext h)
        by_cases ha : a = u₀
        · have hb : b ≠ u₀ := by subst ha; exact hab.ne.symm
          refine ⟨b, hb, hreach_of_walk ((P hab).dropUntil x hxp)
            (fun _ h ↦ hmem_walk hab ((P hab).support_dropUntil_subset_support hxp h))
            (fun hz ↦ ?_) z₀.2 _ _ hxz _⟩
          have hz_fa : z₀.1 = f a := hu₀.symm.trans (congrArg f ha.symm)
          have hzt : z₀.1 ∈ ((P hab).takeUntil x hxp).support := by
            rw [hz_fa]
            exact ((P hab).takeUntil x hxp).start_mem_support
          exact hdisj_td (hpath hab) hxp hx_ne_z.symm hzt hz
        · refine ⟨a, ha, (hreach_of_walk ((P hab).takeUntil x hxp)
            (fun _ h ↦ hmem_walk hab ((P hab).support_takeUntil_subset_support hxp h))
            (fun hz ↦ ?_) z₀.2 _ _ _ hxz).symm⟩
          have hz' : f u₀ ∈ (P hab).support := by
            rw [hu₀]
            exact (P hab).support_takeUntil_subset_support hxp hz
          rcases havoid hab u₀ hz' with h | h
          · exact ha h.symm
          · have hz_fb : z₀.1 = f b := hu₀.symm.trans (congrArg f h)
            have hzd : z₀.1 ∈ ((P hab).dropUntil x hxp).support := by
              rw [hz_fb]
              exact ((P hab).dropUntil x hxp).end_mem_support
            exact hdisj_td (hpath hab) hxp hx_ne_z.symm hz hzd
      intro x y hx hy
      obtain ⟨w₁, hw₁, hr₁⟩ := hto_branch ⟨x, hx⟩
      obtain ⟨w₂, hw₂, hr₂⟩ := hto_branch ⟨y, hy⟩
      exact hr₁.trans ((hbranch_reach w₁ w₂ hw₁ hw₂).trans hr₂.symm)
    · push Not at hbranch
      have hzB' := z₀.2
      simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hzB'
      obtain ⟨a, b, hab, hzp⟩ := hzB'
      have hbranch_reach : ∀ u v : W,
          reachZ ⟨⟨f u, hf_mem u⟩, fun h ↦ hbranch u (congrArg Subtype.val h)⟩
            ⟨⟨f v, hf_mem v⟩, fun h ↦ hbranch v (congrArg Subtype.val h)⟩ := by
        intro u v
        obtain ⟨q⟩ := hdelE a b hab u v
        induction q with
        | nil => exact Reachable.rfl
        | @cons x y z hxy _ ih =>
          have hxy' : H.Adj x y := (deleteEdges_adj.mp hxy).1
          have hne : s(x, y) ≠ s(a, b) := by
            have h := (deleteEdges_adj.mp hxy).2
            rwa [Set.mem_singleton_iff] at h
          have hStep : reachZ
              ⟨⟨f x, hf_mem x⟩, fun h ↦ hbranch x (congrArg Subtype.val h)⟩
              ⟨⟨f y, hf_mem y⟩, fun h ↦ hbranch y (congrArg Subtype.val h)⟩ := by
            refine hreach_of_walk (P hxy') (fun _ h ↦ hmem_walk hxy' h) (fun hz ↦ ?_)
              z₀.2 _ _ _ _
            obtain ⟨h1, _⟩ := hdisj hab hxy' hne.symm z₀.1 hzp hz
            rcases h1 with h | h
            · exact hbranch a h.symm
            · exact hbranch b h.symm
          exact hStep.trans ih
      have hto_branch : ∀ x : {v : B // v ≠ z₀},
          ∃ w : W, reachZ x ⟨⟨f w, hf_mem w⟩, fun h ↦ hbranch w (congrArg Subtype.val h)⟩ := by
        rintro ⟨⟨x, hxB⟩, hxz⟩
        simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hxB
        obtain ⟨c, d, hcd, hxp⟩ := hxB
        have hx_ne_z : x ≠ z₀.1 := fun h ↦ hxz (Subtype.ext h)
        by_cases hne : s(c, d) = s(a, b)
        · have hzcd : z₀.1 ∈ (P hcd).support := by
            rw [Sym2.eq_iff] at hne
            rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hzp
            · rw [hsymm hab, Walk.support_reverse, List.mem_reverse]
              exact hzp
          by_cases hzt : z₀.1 ∈ ((P hcd).takeUntil x hxp).support
          · refine ⟨d, hreach_of_walk ((P hcd).dropUntil x hxp)
              (fun _ h ↦ hmem_walk hcd ((P hcd).support_dropUntil_subset_support hxp h))
              (fun hzd ↦ hdisj_td (hpath hcd) hxp hx_ne_z.symm hzt hzd) z₀.2 _ _ hxz _⟩
          · refine ⟨c, (hreach_of_walk ((P hcd).takeUntil x hxp)
              (fun _ h ↦ hmem_walk hcd ((P hcd).support_takeUntil_subset_support hxp h))
              hzt z₀.2 _ _ _ hxz).symm⟩
        · refine ⟨c, (hreach_of_walk ((P hcd).takeUntil x hxp)
            (fun _ h ↦ hmem_walk hcd ((P hcd).support_takeUntil_subset_support hxp h))
            (fun hz ↦ ?_) z₀.2 _ _ _ hxz).symm⟩
          obtain ⟨h1, _⟩ := hdisj hab hcd (Ne.symm hne) z₀.1 hzp
            ((P hcd).support_takeUntil_subset_support hxp hz)
          rcases h1 with h | h
          · exact hbranch a h.symm
          · exact hbranch b h.symm
      intro x y hx hy
      obtain ⟨w₁, hr₁⟩ := hto_branch ⟨x, hx⟩
      obtain ⟨w₂, hr₂⟩ := hto_branch ⟨y, hy⟩
      exact hr₁.trans ((hbranch_reach w₁ w₂).trans hr₂.symm)
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have hle : (4 : ENat) ≤ ENat.card B := by
      rwa [ENat.card_coe_set_eq]
    exact le_trans (by decide : (2 : ENat) + 1 ≤ 4) hle
  · by_cases hne : s.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      have hs_eq : s = {z₀} := by
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hz₀⟩
        by_contra hne_z
        have hpair : ({z, z₀} : Set B).encard = 2 := Set.encard_pair hne_z
        have hsub : ({z, z₀} : Set B) ⊆ s := by
          intro w hw
          rcases hw with rfl | rfl <;> assumption
        have hle := Set.encard_le_encard hsub
        rw [hpair] at hle
        exact not_lt_of_ge hle hs
      subst hs_eq
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      exact havoid_one z₀ x y hx hy
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      rintro ⟨x, _⟩ ⟨y, _⟩
      have hcard3 : (3 : ENat) ≤ B.encard := le_trans (by decide : (3 : ENat) ≤ 4) hB4
      have hex : ∃ z₀ : B, z₀ ≠ x ∧ z₀ ≠ y := by
        by_contra hnone
        push Not at hnone
        have hsub : (Set.univ : Set B) ⊆ {x, y} := fun z _ ↦ by
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr (hnone z hzx)
        have hle : (Set.univ : Set B).encard ≤ ({x, y} : Set B).encard :=
          Set.encard_le_encard hsub
        rw [Set.encard_univ, ENat.card_coe_set_eq] at hle
        have h2 : ({x, y} : Set B).encard ≤ 2 :=
          (Set.encard_insert_le {y} x).trans (by rw [Set.encard_singleton]; decide)
        have h3 : (3 : ENat) ≤ 2 := hcard3.trans (hle.trans h2)
        revert h3; decide
      obtain ⟨z₀, hzx, hzy⟩ := hex
      obtain ⟨p⟩ := havoid_one z₀ x y hzx.symm hzy.symm
      let φ : (G.induce B).induce ({z₀}ᶜ : Set B) →g (G.induce B).induce (∅ᶜ : Set B) :=
        { toFun := fun v ↦ ⟨v.1, fun h ↦ h⟩
          map_rel' := id }
      exact ⟨p.map φ⟩

/-- Every connected, locally finite graph admitting a locally planar rotation scheme is
Wagner-planar. -/
theorem IsLocalPlanarScheme.isWagnerPlanar {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R) :
    G.IsWagnerPlanar := by
  have hcontra : ∀ {W : Type} [Finite W] (H : SimpleGraph W),
      4 ≤ Nat.card W → (∀ w : W, ∃ u : W, H.Adj w u) →
      (∀ u₀ : W, (H.induce ({u₀}ᶜ : Set W)).Preconnected) →
      (∀ a b : W, H.Adj a b → (H.deleteEdges {s(a, b)}).Preconnected) →
      ¬ H.IsWagnerPlanar → ¬ IsTopologicalMinor H G := by
    intro W _ H h4 hdeg1 hdelV hdelE hnotW ⟨f, hf⟩
    obtain ⟨B, hBfin, hB4, hB2, hHB⟩ :=
      isVertexConnected_two_induce_of_topologicalMinorModel h4 hdeg1 hdelV hdelE hf
    have hBne : B.Nonempty := by
      have hpos : (0 : ENat) < B.encard := lt_of_lt_of_le (by decide : (0 : ENat) < 4) hB4
      exact Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hpos
    obtain ⟨RB, hPRB, -⟩ :=
      hL ∅ B Set.finite_empty hBfin hB4 hB2 (fun _ h ↦ h.elim)
    have _ : Finite (G.CompContractV B) := finite_compContractV hconn hBfin hBne
    have hCW : (G.componentContract B).IsWagnerPlanar := hPRB.isWagnerPlanar
    let emb : G.induce B ↪g G.componentContract B :=
      { toFun := Sum.inl
        inj' := Sum.inl_injective
        map_rel_iff' := by
          intro a b
          exact componentContract_adj_inl_inl a b }
    exact hnotW (hCW.of_isMinor (hHB.isMinor.trans emb.isMinor))
  rw [← isKuratowskiPlanar_iff_isWagnerPlanar, isKuratowskiPlanar_iff]
  refine ⟨?_, ?_⟩
  · refine hcontra (completeGraph (Fin 5)) (by rw [Nat.card_fin]; omega)
      (fun w ↦ ⟨w + 1, by revert w; decide⟩) ?_ ?_ not_isWagnerPlanar_completeGraph_fin5
    · intro u₀ ⟨u, hu⟩ ⟨v, hv⟩
      by_cases huv : u = v
      · subst huv; exact Reachable.rfl
      · exact Adj.reachable (by simp [huv])
    · intro a b _ u v
      by_cases huv : u = v
      · subst huv; exact Reachable.rfl
      · have hex : ∃ c : Fin 5, c ∉ ({a, b, u, v} : Finset (Fin 5)) := by
          by_contra hnone
          push Not at hnone
          have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {a, b, u, v} := fun c _ ↦ hnone c
          have hcard := Finset.card_le_card hsub
          have h4 : ({a, b, u, v} : Finset (Fin 5)).card ≤ 4 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ (by simp))))))
          simp only [Finset.card_univ, Fintype.card_fin] at hcard
          omega
        obtain ⟨c, hc⟩ := hex
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        have huc : ((completeGraph (Fin 5)).deleteEdges {s(a, b)}).Adj u c := by
          rw [deleteEdges_adj]
          refine ⟨by simp [Ne.symm hc.2.2.1], fun h ↦ ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
          rcases h with ⟨_, hcb⟩ | ⟨_, hca⟩
          · exact hc.2.1 hcb
          · exact hc.1 hca
        have hcv : ((completeGraph (Fin 5)).deleteEdges {s(a, b)}).Adj c v := by
          rw [deleteEdges_adj]
          refine ⟨by simp [hc.2.2.2], fun h ↦ ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
          rcases h with ⟨hca, _⟩ | ⟨hcb, _⟩
          · exact hc.1 hca
          · exact hc.2.1 hcb
        exact huc.reachable.trans hcv.reachable
  · refine hcontra (completeBipartiteGraph (Fin 3) (Fin 3)) (by simp) ?_ ?_ ?_
      (fun h ↦ h.2 (IsMinor.refl _))
    · rintro (i | j)
      · exact ⟨Sum.inr 0, by simp⟩
      · exact ⟨Sum.inl 0, by simp⟩
    · rintro (i₀ | j₀)
      · have hto : ∀ u : ({Sum.inl i₀}ᶜ : Set (Fin 3 ⊕ Fin 3)),
            ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inl i₀}ᶜ)).Reachable
              ⟨Sum.inr 0, by simp⟩ u := by
          rintro ⟨u | u, hu⟩
          · exact (Adj.reachable (by simp)).symm
          · have hex : ∃ i₁ : Fin 3, i₁ ≠ i₀ := by fin_cases i₀ <;> [exact ⟨1, by decide⟩;
              exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
            obtain ⟨i₁, hi₁⟩ := hex
            have h1 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inl i₀}ᶜ)).Adj
                ⟨Sum.inr 0, by simp⟩ ⟨Sum.inl i₁, by simp [hi₁]⟩ := by simp
            have h2 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inl i₀}ᶜ)).Adj
                ⟨Sum.inl i₁, by simp [hi₁]⟩ ⟨Sum.inr u, hu⟩ := by simp
            exact h1.reachable.trans h2.reachable
        exact fun u v ↦ (hto u).symm.trans (hto v)
      · have hto : ∀ u : ({Sum.inr j₀}ᶜ : Set (Fin 3 ⊕ Fin 3)),
            ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inr j₀}ᶜ)).Reachable
              ⟨Sum.inl 0, by simp⟩ u := by
          rintro ⟨u | u, hu⟩
          · have hex : ∃ j₁ : Fin 3, j₁ ≠ j₀ := by fin_cases j₀ <;> [exact ⟨1, by decide⟩;
              exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
            obtain ⟨j₁, hj₁⟩ := hex
            have h1 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inr j₀}ᶜ)).Adj
                ⟨Sum.inl 0, by simp⟩ ⟨Sum.inr j₁, by simp [hj₁]⟩ := by simp
            have h2 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce ({Sum.inr j₀}ᶜ)).Adj
                ⟨Sum.inr j₁, by simp [hj₁]⟩ ⟨Sum.inl u, hu⟩ := by simp
            exact h1.reachable.trans h2.reachable
          · exact (Adj.reachable (by simp)).symm
        exact fun u v ↦ (hto u).symm.trans (hto v)
    · intro a b hab
      rcases a with i₀ | j₀ <;> rcases b with i₀' | j₀'
      · simp at hab
      · have hexI : ∃ i₁ : Fin 3, i₁ ≠ i₀ := by fin_cases i₀ <;> [exact ⟨1, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        have hexJ : ∃ j₁ : Fin 3, j₁ ≠ j₀' := by fin_cases j₀' <;> [exact ⟨1, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        obtain ⟨i₁, hi₁⟩ := hexI
        obtain ⟨j₁, hj₁⟩ := hexJ
        have hto : ∀ u : Fin 3 ⊕ Fin 3,
            ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
              {s(Sum.inl i₀, Sum.inr j₀')}).Reachable (Sum.inl i₁) u := by
          rintro (i | j)
          · have h1 : ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
                {s(Sum.inl i₀, Sum.inr j₀')}).Adj (Sum.inl i₁) (Sum.inr j₁) := by
              rw [deleteEdges_adj]; refine ⟨by simp, fun h ↦ ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hi₁ (Sum.inl.inj h1)
              · exact absurd h1 Sum.inl_ne_inr
            have h2 : ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
                {s(Sum.inl i₀, Sum.inr j₀')}).Adj (Sum.inr j₁) (Sum.inl i) := by
              rw [deleteEdges_adj]; refine ⟨by simp, fun h ↦ ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 Sum.inr_ne_inl
              · exact hj₁ (Sum.inr.inj h1)
            exact h1.reachable.trans h2.reachable
          · refine Adj.reachable ?_
            rw [deleteEdges_adj]; refine ⟨by simp, fun h ↦ ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hi₁ (Sum.inl.inj h1)
            · exact absurd h1 Sum.inl_ne_inr
        exact fun u v ↦ (hto u).symm.trans (hto v)
      · have hexI : ∃ i₁ : Fin 3, i₁ ≠ i₀' := by fin_cases i₀' <;> [exact ⟨1, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        have hexJ : ∃ j₁ : Fin 3, j₁ ≠ j₀ := by fin_cases j₀ <;> [exact ⟨1, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        obtain ⟨i₁, hi₁⟩ := hexI
        obtain ⟨j₁, hj₁⟩ := hexJ
        have hto : ∀ u : Fin 3 ⊕ Fin 3,
            ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
              {s(Sum.inr j₀, Sum.inl i₀')}).Reachable (Sum.inl i₁) u := by
          rintro (i | j)
          · have h1 : ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
                {s(Sum.inr j₀, Sum.inl i₀')}).Adj (Sum.inl i₁) (Sum.inr j₁) := by
              rw [deleteEdges_adj]; refine ⟨by simp, fun h ↦ ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 Sum.inl_ne_inr
              · exact hi₁ (Sum.inl.inj h1)
            have h2 : ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges
                {s(Sum.inr j₀, Sum.inl i₀')}).Adj (Sum.inr j₁) (Sum.inl i) := by
              rw [deleteEdges_adj]; refine ⟨by simp, fun h ↦ ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hj₁ (Sum.inr.inj h1)
              · exact absurd h1 Sum.inr_ne_inl
            exact h1.reachable.trans h2.reachable
          · refine Adj.reachable ?_
            rw [deleteEdges_adj]; refine ⟨by simp, fun h ↦ ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 Sum.inl_ne_inr
            · exact hi₁ (Sum.inl.inj h1)
        exact fun u v ↦ (hto u).symm.trans (hto v)
      · simp at hab

/-- A connected, locally finite simple graph admits a locally planar rotation scheme if and only if
it is Wagner-planar. -/
theorem exists_isLocalPlanarScheme_iff_isWagnerPlanar {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) :
    (∃ R : G.RotationScheme, G.IsLocalPlanarScheme R) ↔ G.IsWagnerPlanar :=
  ⟨fun ⟨_, hL⟩ ↦ hL.isWagnerPlanar G hconn, IsWagnerPlanar.exists_isLocalPlanarScheme G hconn⟩

end InfiniteCompactness

/-! ### 3. Forbidden-Minor Obstruction Set of Planarity -/

section ForbiddenMinorObstructions

universe u

/-- Wagner planarity is a minor-closed predicate on finite simple graphs. -/
theorem isMinorClosedPred_isWagnerPlanar :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsWagnerPlanar) := by
  intro _ _ _ _ _ _ hG hmin
  exact hG.of_isMinor hmin

/-- Topological planarity in `ℂ` is a minor-closed predicate on finite simple graphs. -/
theorem isMinorClosedPred_isTopologicallyPlanar :
    IsMinorClosedPred (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsTopologicallyPlanar) := by
  intro _ _ _ _ H G hG hmin
  have hGW : G.IsWagnerPlanar := ((tfae_planar_finite G).out 1 4).mp hG
  exact ((tfae_planar_finite H).out 1 4).mpr (hGW.of_isMinor hmin)

private lemma not_isMinor_completeGraph_fin5_completeBipartiteGraph_fin3 :
    ¬ IsMinor (completeGraph (Fin 5)) (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  intro hmin
  have hle := hmin.ncard_edgeSet_le
  have h5 : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    exact card_edgeFinset_top_eq_card_choose_two
  have h33 : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard ≤ 9 := by
    let f : Fin 3 × Fin 3 → Sym2 (Fin 3 ⊕ Fin 3) := fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
    refine (Set.ncard_le_ncard (t := Set.range f) ?_).trans ?_
    · rintro ⟨a | a, b | b⟩ h <;> simp at h
      · exact ⟨(a, b), rfl⟩
      · exact ⟨(b, a), Sym2.eq_swap⟩
    · rw [Set.ncard_range_of_injective]
      · simp
      · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact absurd h1 Sum.inl_ne_inr
  omega

/-- A finite simple graph `F` is a minor-minimal obstruction to Wagner planarity if and only if
`F` is isomorphic to `K₅` or `K₃,₃`. -/
theorem isMinorMinimalObstruction_isWagnerPlanar_iff {W : Type u} [Finite W]
    (F : SimpleGraph W) :
    IsMinorMinimalObstruction (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsWagnerPlanar) F ↔
      Nonempty (F ≃g completeGraph (Fin 5)) ∨
        Nonempty (F ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  constructor
  · rintro ⟨hnotW, hmin⟩
    by_cases h5 : IsMinor (completeGraph (Fin 5)) F
    · let G₅ := (skeletalRepr (completeGraph (Fin 5))).2
      obtain ⟨e₅₀⟩ := nonempty_iso_skeletalRepr (completeGraph (Fin 5))
      let e₅ : liftFinGraph.{u} G₅ ≃g completeGraph (Fin 5) :=
        (liftFinGraphIso.{u} G₅).trans e₅₀
      have hmin₅ : IsMinor (liftFinGraph.{u} G₅) F := e₅.isMinor_congr_left.mpr h5
      have hiso : Nonempty (liftFinGraph.{u} G₅ ≃g F) := by
        by_contra hniso
        exact not_isWagnerPlanar_completeGraph_fin5
          ((e₅.isWagnerPlanar_iff).mp (hmin hmin₅ hniso))
      exact Or.inl ⟨hiso.some.symm.trans e₅⟩
    · have h33 : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) F := by
        by_contra hnot33
        exact hnotW ((isWagnerPlanar_iff F).mpr ⟨h5, hnot33⟩)
      let G₃₃ := (skeletalRepr (completeBipartiteGraph (Fin 3) (Fin 3))).2
      obtain ⟨e₃₃₀⟩ := nonempty_iso_skeletalRepr (completeBipartiteGraph (Fin 3) (Fin 3))
      let e₃₃ : liftFinGraph.{u} G₃₃ ≃g completeBipartiteGraph (Fin 3) (Fin 3) :=
        (liftFinGraphIso.{u} G₃₃).trans e₃₃₀
      have hmin₃₃ : IsMinor (liftFinGraph.{u} G₃₃) F := e₃₃.isMinor_congr_left.mpr h33
      have hiso : Nonempty (liftFinGraph.{u} G₃₃ ≃g F) := by
        by_contra hniso
        exact ((e₃₃.isWagnerPlanar_iff).mp (hmin hmin₃₃ hniso)).2 (IsMinor.refl _)
      exact Or.inr ⟨hiso.some.symm.trans e₃₃⟩
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      refine ⟨fun hW ↦ not_isWagnerPlanar_completeGraph_fin5 ((e.isWagnerPlanar_iff).mp hW),
        fun U _ H hHF hniso ↦ ?_⟩
      by_contra hnot
      by_cases h5 : IsMinor (completeGraph (Fin 5)) H
      · exact hniso (hHF.nonempty_iso_of_isMinor (e.symm.isMinor_congr_left.mp h5))
      · have h33 : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) H := by
          by_contra hnot33
          exact hnot ((isWagnerPlanar_iff H).mpr ⟨h5, hnot33⟩)
        have hle := (h33.trans (hHF.trans e.toCopy.isMinor)).natCard_le
        simp at hle
    · obtain ⟨e⟩ := h
      refine ⟨fun hW ↦ ((e.isWagnerPlanar_iff).mp hW).2 (IsMinor.refl _),
        fun U _ H hHF hniso ↦ ?_⟩
      by_contra hnot
      by_cases h33 : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) H
      · exact hniso (hHF.nonempty_iso_of_isMinor (e.symm.isMinor_congr_left.mp h33))
      · have h5 : IsMinor (completeGraph (Fin 5)) H := by
          by_contra hnot5
          exact hnot ((isWagnerPlanar_iff H).mpr ⟨hnot5, h33⟩)
        exact not_isMinor_completeGraph_fin5_completeBipartiteGraph_fin3
          (h5.trans (hHF.trans e.toCopy.isMinor))

/-- A finite simple graph `F` is a minor-minimal obstruction to topological planarity in `ℂ` if and
only if `F` is isomorphic to `K₅` or `K₃,₃`. -/
theorem isMinorMinimalObstruction_isTopologicallyPlanar_iff {W : Type u} [Finite W]
    (F : SimpleGraph W) :
    IsMinorMinimalObstruction
        (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsTopologicallyPlanar) F ↔
      Nonempty (F ≃g completeGraph (Fin 5)) ∨
        Nonempty (F ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rw [← isMinorMinimalObstruction_isWagnerPlanar_iff F]
  simp only [isMinorMinimalObstruction_iff]
  refine and_congr (not_congr ((tfae_planar_finite F).out 1 4)) ?_
  refine forall_congr' fun U ↦ forall_congr' fun _ ↦ forall_congr' fun H ↦ ?_
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ (tfae_planar_finite H).out 1 4

/-- **Forbidden-Minor Obstruction Set of Planarity (Wagner Form)**: the skeletal minor-minimal
obstruction set for `SimpleGraph.IsWagnerPlanar` is `{skeletalRepr K₅, skeletalRepr K₃,₃}`. -/
theorem minorObstructionSet_isWagnerPlanar :
    minorObstructionSet (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsWagnerPlanar) =
      {skeletalRepr (completeGraph (Fin 5)),
        skeletalRepr (completeBipartiteGraph (Fin 3) (Fin 3))} := by
  ext F
  simp only [mem_minorObstructionSet_iff, isMinorMinimalObstruction_isWagnerPlanar_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have h5 : Nonempty (liftFinGraph.{u} F.2 ≃g completeGraph (Fin 5)) ↔
      Nonempty (F.2 ≃g completeGraph (Fin 5)) :=
    ⟨fun ⟨e⟩ ↦ ⟨(liftFinGraphIso.{u} F.2).symm.trans e⟩,
      fun ⟨e⟩ ↦ ⟨(liftFinGraphIso.{u} F.2).trans e⟩⟩
  have h33 : Nonempty (liftFinGraph.{u} F.2 ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ↔
      Nonempty (F.2 ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
    ⟨fun ⟨e⟩ ↦ ⟨(liftFinGraphIso.{u} F.2).symm.trans e⟩,
      fun ⟨e⟩ ↦ ⟨(liftFinGraphIso.{u} F.2).trans e⟩⟩
  rw [h5, h33, and_or_left]
  refine or_congr ?_ ?_
  · exact ⟨fun h ↦ (existsUnique_mem_skeletalFinGraphs_iso (completeGraph (Fin 5))).unique h
        ⟨skeletalRepr_mem_skeletalFinGraphs _, nonempty_iso_skeletalRepr _⟩,
      fun h ↦ h ▸ ⟨skeletalRepr_mem_skeletalFinGraphs _, nonempty_iso_skeletalRepr _⟩⟩
  · exact ⟨fun h ↦
        (existsUnique_mem_skeletalFinGraphs_iso (completeBipartiteGraph (Fin 3) (Fin 3))).unique h
          ⟨skeletalRepr_mem_skeletalFinGraphs _, nonempty_iso_skeletalRepr _⟩,
      fun h ↦ h ▸ ⟨skeletalRepr_mem_skeletalFinGraphs _, nonempty_iso_skeletalRepr _⟩⟩

/-- **Forbidden-Minor Obstruction Set of Planarity (Topological Form)**: the skeletal minor-minimal
obstruction set for `SimpleGraph.IsTopologicallyPlanar` is
`{skeletalRepr K₅, skeletalRepr K₃,₃}`. -/
theorem minorObstructionSet_isTopologicallyPlanar :
    minorObstructionSet (fun {X : Type u} (G : SimpleGraph X) ↦ G.IsTopologicallyPlanar) =
      {skeletalRepr (completeGraph (Fin 5)),
        skeletalRepr (completeBipartiteGraph (Fin 3) (Fin 3))} := by
  rw [← minorObstructionSet_isWagnerPlanar]
  ext F
  simp only [mem_minorObstructionSet_iff, isMinorMinimalObstruction_isTopologicallyPlanar_iff,
    isMinorMinimalObstruction_isWagnerPlanar_iff]
  rfl

end ForbiddenMinorObstructions

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- `K₄` admits a genus-`0` combinatorial planar map. -/
theorem exists_isPlanarMap_completeGraph_fin4 :
    ∃ R : (completeGraph (Fin 4)).RotationScheme, IsPlanarMap R :=
  ⟨k4RotationScheme, isPlanarMap_k4RotationScheme⟩

/-- The `3 × 3` rectangular grid graph is Kuratowski-planar. -/
theorem isKuratowskiPlanar_rectGridGraph_three_three :
    (Combinatorics.Grid.rectGridGraph 3 3).IsKuratowskiPlanar :=
  (isWagnerPlanar_rectGridGraph 3 3).isKuratowskiPlanar

/-- The `3 × 3` rectangular grid graph admits a straight-line planar drawing in `ℂ`. -/
theorem exists_straightLine_planarDrawing_rectGridGraph_three_three :
    ∃ ν : (Fin 3 × Fin 3) → ℂ,
      (Combinatorics.Grid.rectGridGraph 3 3).IsPlanarDrawing ν
        (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
  ((tfae_planar_finite (Combinatorics.Grid.rectGridGraph 3 3)).out 1 2).mp
    (isTopologicallyPlanar_rectGridGraph 3 3)

/-- The `3 × 3` rectangular grid graph admits a genus-`0` combinatorial planar map. -/
theorem exists_isPlanarMap_rectGridGraph_three_three :
    ∃ R : (Combinatorics.Grid.rectGridGraph 3 3).RotationScheme, IsPlanarMap R :=
  (isWagnerPlanar_rectGridGraph 3 3).exists_isPlanarMap

/-- `K₅` does not admit a genus-`0` combinatorial planar map. -/
theorem not_exists_isPlanarMap_completeGraph_fin5 :
    ¬ ∃ R : (completeGraph (Fin 5)).RotationScheme, IsPlanarMap R :=
  fun ⟨_, hP⟩ ↦ not_isWagnerPlanar_completeGraph_fin5 hP.isWagnerPlanar

/-- `K₅` does not admit a straight-line planar drawing in `ℂ`. -/
theorem not_exists_straightLine_planarDrawing_completeGraph_fin5 :
    ¬ ∃ ν : Fin 5 → ℂ,
      (completeGraph (Fin 5)).IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
  fun hD ↦ not_isTopologicallyPlanar_completeGraph_fin5
    (((tfae_planar_finite (completeGraph (Fin 5))).out 2 1).mp hD)

/-- `K₃,₃` is not Wagner-planar. -/
theorem not_isWagnerPlanar_completeBipartiteGraph_fin3_fin3 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsWagnerPlanar :=
  fun h ↦ h.2 (IsMinor.refl _)

/-- `K₃,₃` does not admit a genus-`0` combinatorial planar map. -/
theorem not_exists_isPlanarMap_completeBipartiteGraph_fin3 :
    ¬ ∃ R : (completeBipartiteGraph (Fin 3) (Fin 3)).RotationScheme, IsPlanarMap R :=
  fun ⟨_, hP⟩ ↦ not_isWagnerPlanar_completeBipartiteGraph_fin3_fin3 hP.isWagnerPlanar

/-- `K₃,₃` does not admit a straight-line planar drawing in `ℂ`. -/
theorem not_exists_straightLine_planarDrawing_completeBipartiteGraph_fin3 :
    ¬ ∃ ν : (Fin 3 ⊕ Fin 3) → ℂ,
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsPlanarDrawing ν
        (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
  fun hD ↦ not_isTopologicallyPlanar_completeBipartiteGraph_fin3
    (((tfae_planar_finite (completeBipartiteGraph (Fin 3) (Fin 3))).out 2 1).mp hD)

/-- The Petersen graph is not Wagner-planar (it contains `K₅` as a minor). -/
theorem not_isWagnerPlanar_petersenGraph : ¬ petersenGraph.IsWagnerPlanar :=
  fun h ↦ h.1 isMinor_completeGraph_fin5_petersenGraph

/-- The Petersen graph is not Kuratowski-planar. -/
theorem not_isKuratowskiPlanar_petersenGraph : ¬ petersenGraph.IsKuratowskiPlanar :=
  fun h ↦ not_isWagnerPlanar_petersenGraph h.to_isWagnerPlanar

/-- The Petersen graph does not admit a genus-`0` combinatorial planar map. -/
theorem not_exists_isPlanarMap_petersenGraph :
    ¬ ∃ R : petersenGraph.RotationScheme, IsPlanarMap R :=
  fun ⟨_, hP⟩ ↦ not_isWagnerPlanar_petersenGraph hP.isWagnerPlanar

/-- The Petersen graph does not admit a straight-line planar drawing in `ℂ`. -/
theorem not_exists_straightLine_planarDrawing_petersenGraph :
    ¬ ∃ ν : (Fin 5 × Bool) → ℂ,
      petersenGraph.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
  fun hD ↦ not_isTopologicallyPlanar_petersenGraph
    (((tfae_planar_finite petersenGraph).out 2 1).mp hD)

/-- Although `K₅` is not a topological minor of the Petersen graph, `K₃,₃` is a topological
minor of the Petersen graph. -/
theorem isTopologicalMinor_completeBipartiteGraph_fin3_petersenGraph :
    IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) petersenGraph := by
  by_contra hnot
  exact not_isKuratowskiPlanar_petersenGraph
    ⟨not_isTopologicalMinor_completeGraph_fin5_petersenGraph, hnot⟩

end Witnesses

end SimpleGraph
