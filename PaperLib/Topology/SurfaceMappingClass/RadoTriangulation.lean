module

public import PaperLib.Topology.SurfaceMappingClass.CellBoundaryPolygon
public import PaperLib.Topology.SurfaceMappingClass.PolygonMultiGluing

/-!
# Radó Triangulation to Polygonal Surface Word

This module combines the closed-surface topological disk decomposition from `SurfaceDiskCover`
(`exists_surfaceDiskPatch_two_cells`), the cell-boundary polygon reparametrization and vertex-link
connectedness from `CellBoundaryPolygon`, and the multi-polygon gluing reduction from
`PolygonMultiGluing` to prove that every compact connected Hausdorff topological 2-manifold is
homeomorphic to `PolygonQuotient w` for some closed surface word `w`.

## Main declarations

- `Homeomorph.MappingClassGroup.exists_surfaceWord_homeomorph_of_closed_surface`:
  every compact connected Hausdorff topological 2-manifold `S` is homeomorphic to
  `PolygonQuotient w` for some closed surface word `w` (`IsSurfaceWord w`).
-/

public section

open Function Metric Set Topology

namespace Homeomorph.MappingClassGroup

private lemma count_label_ofFn {n : ℕ} (f : Fin n → ℕ × Bool) (a : ℕ) :
    (List.ofFn f).count (a, true) + (List.ofFn f).count (a, false) =
      (Finset.univ.filter fun r : Fin n ↦ (f r).1 = a).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, List.count_cons]
    have hcard : (Finset.univ.filter fun r : Fin (n + 1) ↦ (f r).1 = a).card =
        (if (f 0).1 = a then 1 else 0) +
          (Finset.univ.filter fun r : Fin n ↦ (f r.succ).1 = a).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    rw [hcard, ← ih (fun r ↦ f r.succ)]
    rcases h0 : f 0 with ⟨b, s⟩
    by_cases hba : b = a <;> cases s <;> simp [hba] <;> omega

private lemma count_flatten_ofFn {m : ℕ} (w : Fin m → List (ℕ × Bool)) (x : ℕ × Bool) :
    (List.ofFn w).flatten.count x = ∑ i : Fin m, (w i).count x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.count_append, ih, Fin.sum_univ_succ]

/-- **Closed surface polygonalization (Radó triangulation)**: every compact, connected, Hausdorff
topological 2-manifold `S` is homeomorphic to `PolygonQuotient w` for some closed polygonal
surface word `w` (`IsSurfaceWord w`). -/
theorem exists_surfaceWord_homeomorph_of_closed_surface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) :
    ∃ w : List (ℕ × Bool), IsSurfaceWord w ∧ Nonempty (S ≃ₜ PolygonQuotient w) := by
  classical
  have hNonempty : Nonempty S := PathConnectedSpace.nonempty
  obtain ⟨P, hcov, htwo⟩ := exists_surfaceDiskPatch_two_cells (S := S) (E := E) hE
  obtain ⟨x₀⟩ := hNonempty
  -- Choose canonical edge parametrizations `γ e : Icc 0 1 → S` for every `e ∈ P.graph.edges`.
  have hγ_ex : ∀ e : Set S, ∃ g : Icc (0 : ℝ) 1 → S,
      e ∈ P.graph.edges → Continuous g ∧ Injective g ∧ range g = e ∧
        e ∩ (P.graph.verts : Set S) =
          {g ⟨0, le_rfl, zero_le_one⟩, g ⟨1, zero_le_one, le_rfl⟩} := fun e ↦ by
    by_cases he : e ∈ P.graph.edges
    · obtain ⟨u, _, v, _, _, p, hp_inj, hp_rng, hp_verts⟩ := P.graph.edge_arc e he
      refine ⟨p, fun _ ↦ ⟨p.continuous, hp_inj, hp_rng, ?_⟩⟩
      have h0 : p ⟨0, le_rfl, zero_le_one⟩ = u := p.source
      have h1 : p ⟨1, zero_le_one, le_rfl⟩ = v := p.target
      rw [h0, h1]; exact hp_verts
    · exact ⟨fun _ ↦ x₀, fun h ↦ (he h).elim⟩
  choose γ hγ using hγ_ex
  have hγ_cont : ∀ e ∈ P.graph.edges, Continuous (γ e) := fun e he ↦ (hγ e he).1
  have hγ_inj : ∀ e ∈ P.graph.edges, Injective (γ e) := fun e he ↦ (hγ e he).2.1
  have hγ_range : ∀ e ∈ P.graph.edges, range (γ e) = e := fun e he ↦ (hγ e he).2.2.1
  have hγ_verts : ∀ e ∈ P.graph.edges, e ∩ (P.graph.verts : Set S) =
      {γ e ⟨0, le_rfl, zero_le_one⟩, γ e ⟨1, zero_le_one, le_rfl⟩} := fun e he ↦ (hγ e he).2.2.2
  -- Number cells (`Fin m`) and edges (`edgeId : Set S → ℕ`).
  let m : ℕ := P.cells.card
  let cellEquiv : Fin m ≃ {C : Set S // C ∈ P.cells} := (P.cells.equivFin).symm
  let cellOf : Fin m → Set S := fun i ↦ (cellEquiv i).1
  have hcell_mem : ∀ i : Fin m, cellOf i ∈ P.cells := fun i ↦ (cellEquiv i).2
  have hcell_inj : Injective cellOf := fun i j h ↦ cellEquiv.injective (Subtype.ext h)
  have hcell_surj : ∀ C ∈ P.cells, ∃ i : Fin m, cellOf i = C := fun C hC ↦
    ⟨cellEquiv.symm ⟨C, hC⟩, by simp [cellOf]⟩
  have hm_pos : 0 < m := by
    have hx : x₀ ∈ P.carrier := hcov.symm ▸ mem_univ x₀
    obtain ⟨C, hC, _⟩ := mem_iUnion₂.mp (P.carrier_def ▸ hx)
    exact Finset.card_pos.mpr ⟨C, hC⟩
  let edgeEquiv : {e : Set S // e ∈ P.graph.edges} ≃ Fin P.graph.edges.card :=
    P.graph.edges.equivFin
  let edgeId : Set S → ℕ :=
    fun e ↦ if he : e ∈ P.graph.edges then (edgeEquiv ⟨e, he⟩).1 else 0
  have hedgeId_inj : ∀ {e₁ e₂ : Set S}, e₁ ∈ P.graph.edges → e₂ ∈ P.graph.edges →
      edgeId e₁ = edgeId e₂ → e₁ = e₂ := fun h1 h2 heq ↦ by
    simp only [edgeId, h1, h2, ↓reduceDIte] at heq
    exact congrArg Subtype.val (edgeEquiv.injective (Fin.ext heq))
  -- Parametrize each cell's boundary polygon via `exists_cell_polygon_param`.
  choose kOf hk2 edgeOf orientOf diskOf hedgeOf_mem hedgeOf_inj hedgeOf_iff hdisk_arc using
    fun i : Fin m ↦ exists_cell_polygon_param P γ hγ_cont hγ_inj hγ_range hγ_verts (hcell_mem i)
  -- Assemble the multi-polygon word list `ws` and the quotient map `q`.
  let wordOf : Fin m → List (ℕ × Bool) := fun i ↦
    List.ofFn fun r : Fin (kOf i) ↦ (edgeId (edgeOf i r), orientOf i r)
  let ws : List (List (ℕ × Bool)) := List.ofFn wordOf
  have hws_len : ws.length = m := List.length_ofFn
  have hcast_inj : ∀ {u v : Fin ws.length}, u.cast hws_len = v.cast hws_len → u = v :=
    fun h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  have hws_get : ∀ i : Fin ws.length, ws[i.1] = wordOf (i.cast hws_len) := fun i ↦ by
    dsimp only [ws]; exact List.getElem_ofFn _
  have hword_len : ∀ i : Fin m, (wordOf i).length = kOf i := fun _ ↦ List.length_ofFn
  have hws_entry_len : ∀ i : Fin ws.length, ws[i.1].length = kOf (i.cast hws_len) := fun i ↦ by
    rw [hws_get i, hword_len]
  have hws_getElem : ∀ (i : Fin ws.length) (r : Fin ws[i.1].length),
      ws[i.1][r.1] = (edgeId (edgeOf (i.cast hws_len) (r.cast (hws_entry_len i))),
        orientOf (i.cast hws_len) (r.cast (hws_entry_len i))) := fun i r ↦ by
    simp only [ws, List.getElem_ofFn, wordOf]; rfl
  have hshared_adj : ∀ {i j : Fin ws.length} {e : Set S}, e ∈ P.graph.edges →
      e ⊆ cellOf (i.cast hws_len) → e ⊆ cellOf (j.cast hws_len) →
      multiPolygonAdj ws i j := fun {i j e} he hi hj ↦ by
    obtain ⟨r₁, hr₁⟩ := (hedgeOf_iff _ e he).mp hi
    obtain ⟨r₂, hr₂⟩ := (hedgeOf_iff _ e he).mp hj
    refine (multiPolygonAdj_def ws i j).mpr
      ⟨(edgeId e, orientOf _ r₁), ?_, (edgeId e, orientOf _ r₂), ?_, rfl⟩
    · rw [hws_get i]; exact List.mem_ofFn.mpr ⟨r₁, by simp [hr₁]⟩
    · rw [hws_get j]; exact List.mem_ofFn.mpr ⟨r₂, by simp [hr₂]⟩
  let q : Fin ws.length × closedBall (0 : ℂ) 1 → S :=
    fun ⟨i, z⟩ ↦ (diskOf (i.cast hws_len) z : S)
  have hq_cont : Continuous q := continuous_of_fin_prod q fun i ↦
    continuous_subtype_val.comp (diskOf (i.cast hws_len)).continuous
  have hq_surj : Surjective q := fun x ↦ by
    have hx : x ∈ P.carrier := hcov.symm ▸ mem_univ x
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (P.carrier_def ▸ hx)
    obtain ⟨i, rfl⟩ := hcell_surj C hC
    let i' : Fin ws.length := i.cast hws_len.symm
    refine ⟨(i', (diskOf i).symm ⟨x, hxC⟩), ?_⟩
    have hi : i'.cast hws_len = i := by ext; rfl
    change (diskOf (i'.cast hws_len) ((diskOf i).symm ⟨x, hxC⟩) : S) = x
    rw [hi, (diskOf i).apply_symm_apply]
  have hD : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hq_quot : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hq_surj hq_cont
  have hrel_on_edge : ∀ {i j : Fin ws.length} {z₁ z₂ : closedBall (0 : ℂ) 1}
      {e : Set S} (he : e ∈ P.graph.edges) {t₀ : Icc (0 : ℝ) 1},
      e ⊆ cellOf (i.cast hws_len) → e ⊆ cellOf (j.cast hws_len) →
      q (i, z₁) = γ e t₀ → q (j, z₂) = γ e t₀ →
      Relation.EqvGen (multiPolygonRel ws) (i, z₁) (j, z₂) := by
    intro i j z₁ z₂ e he t₀ hi hj hq1 hq2
    by_cases hij : i = j
    · subst hij
      have hz : z₁ = z₂ :=
        (diskOf (i.cast hws_len)).injective (Subtype.ext (hq1.trans hq2.symm))
      subst hz; exact Relation.EqvGen.refl _
    · obtain ⟨r₁, hr₁⟩ := (hedgeOf_iff _ e he).mp hi
      obtain ⟨r₂, hr₂⟩ := (hedgeOf_iff _ e he).mp hj
      let k₁ : Fin ws[i.1].length := r₁.cast (hws_entry_len i).symm
      let k₂ : Fin ws[j.1].length := r₂.cast (hws_entry_len j).symm
      let t₁ : Icc (0 : ℝ) 1 := if orientOf (i.cast hws_len) r₁ then t₀ else flipUnit t₀
      let t₂ : Icc (0 : ℝ) 1 := if orientOf (j.cast hws_len) r₂ then t₀ else flipUnit t₀
      have hz1 : z₁ = polygonArc ws[i.1].length k₁ t₁ := by
        apply (diskOf (i.cast hws_len)).injective; apply Subtype.ext
        change q (i, z₁) = (diskOf (i.cast hws_len) (polygonArc ws[i.1].length k₁ t₁) : S)
        rw [polygonArc_cast (hws_entry_len i),
          show k₁.cast (hws_entry_len i) = r₁ from by ext; rfl, hdisk_arc, hr₁, hq1]
        dsimp only [t₁]; cases orientOf (i.cast hws_len) r₁ <;> simp
      have hz2 : z₂ = polygonArc ws[j.1].length k₂ t₂ := by
        apply (diskOf (j.cast hws_len)).injective; apply Subtype.ext
        change q (j, z₂) = (diskOf (j.cast hws_len) (polygonArc ws[j.1].length k₂ t₂) : S)
        rw [polygonArc_cast (hws_entry_len j),
          show k₂.cast (hws_entry_len j) = r₂ from by ext; rfl, hdisk_arc, hr₂, hq2]
        dsimp only [t₂]; cases orientOf (j.cast hws_len) r₂ <;> simp
      have ht2_eq :
          t₂ = if ws[i.1][k₁.1].2 = ws[j.1][k₂.1].2 then t₁ else flipUnit t₁ := by
        rw [hws_getElem i k₁, hws_getElem j k₂]
        have hc1 : k₁.cast (hws_entry_len i) = r₁ := by ext; rfl
        have hc2 : k₂.cast (hws_entry_len j) = r₂ := by ext; rfl
        rw [hc1, hc2]; dsimp only [t₁, t₂]
        cases orientOf (i.cast hws_len) r₁ <;> cases orientOf (j.cast hws_len) r₂ <;> simp
      refine Relation.EqvGen.rel _ _ ((multiPolygonRel_def _ _ _).mpr
        ⟨i, k₁, j, k₂, t₁, Or.inl hij, ?_, Prod.ext rfl hz1, Prod.ext rfl ?_⟩)
      · rw [hws_getElem i k₁, hws_getElem j k₂]
        have hc1 : k₁.cast (hws_entry_len i) = r₁ := by ext; rfl
        have hc2 : k₂.cast (hws_entry_len j) = r₂ := by ext; rfl
        rw [hc1, hc2, hr₁, hr₂]
      · rw [hz2, ht2_eq]; split_ifs <;> rfl
  -- Exact kernel equivalence between `multiPolygonQuotientMk ws` and `q`.
  have hker : ∀ x y : Fin ws.length × closedBall (0 : ℂ) 1,
      multiPolygonQuotientMk ws x = multiPolygonQuotientMk ws y ↔ q x = q y := by
    intro x y
    rw [multiPolygonQuotientMk_eq_iff]
    constructor
    · intro h
      induction h with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel _ _ hab =>
        rcases (multiPolygonRel_def _ _ _).mp hab with ⟨i, k, j, l, t, _, hlab, rfl, rfl⟩
        rw [hws_getElem i k, hws_getElem j l] at hlab ⊢
        let r₁ := k.cast (hws_entry_len i)
        let r₂ := l.cast (hws_entry_len j)
        have he_eq : edgeOf (i.cast hws_len) r₁ = edgeOf (j.cast hws_len) r₂ :=
          hedgeId_inj (hedgeOf_mem _ r₁) (hedgeOf_mem _ r₂) hlab
        change (diskOf (i.cast hws_len) (polygonArc ws[i.1].length k t) : S) =
          (diskOf (j.cast hws_len)
            (if orientOf (i.cast hws_len) r₁ = orientOf (j.cast hws_len) r₂
             then polygonArc ws[j.1].length l t
             else polygonArc ws[j.1].length l (flipUnit t)) : S)
        rw [polygonArc_cast (hws_entry_len i), hdisk_arc]
        dsimp only [r₁, r₂] at he_eq
        cases h1 : orientOf (i.cast hws_len) (k.cast (hws_entry_len i)) <;>
          cases h2 : orientOf (j.cast hws_len) (l.cast (hws_entry_len j)) <;>
          simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            polygonArc_cast (hws_entry_len j), hdisk_arc, h2, he_eq, flipUnit_flipUnit]
    · rcases x with ⟨i, z₁⟩; rcases y with ⟨j, z₂⟩; intro hq_eq
      set p : S := q (i, z₁)
      have hp1 : p ∈ cellOf (i.cast hws_len) := (diskOf (i.cast hws_len) z₁).2
      have hp2 : p ∈ cellOf (j.cast hws_len) := hq_eq ▸ (diskOf (j.cast hws_len) z₂).2
      by_cases hploc : p ∈ P.graph.locus
      · by_cases hpV : p ∈ (P.graph.verts : Set S)
        · have hlink := vertex_link_connected hE P hcov hpV
            (cellOf (i.cast hws_len)) (hcell_mem _) (cellOf (j.cast hws_len)) (hcell_mem _) hp1 hp2
          let adjV : Set S → Set S → Prop := fun C₁ C₂ ↦
            C₁ ∈ P.cells ∧ C₂ ∈ P.cells ∧
              ∃ e ∈ P.graph.edges, p ∈ e ∧ e ⊆ C₁ ∧ e ⊆ C₂
          have hwalk : ∀ C₁ C₂ : Set S, Relation.ReflTransGen adjV C₁ C₂ →
              ∀ (u v : Fin ws.length) (w₁ w₂ : closedBall (0 : ℂ) 1),
                cellOf (u.cast hws_len) = C₁ → cellOf (v.cast hws_len) = C₂ →
                q (u, w₁) = p → q (v, w₂) = p →
                Relation.EqvGen (multiPolygonRel ws) (u, w₁) (v, w₂) := by
            intro C₁ C₂ hrel; induction hrel with
            | refl =>
              intro u v w₁ w₂ hu hv hw1 hw2
              have huv : u = v := hcast_inj (hcell_inj (hu.trans hv.symm))
              subst huv
              have hw : w₁ = w₂ := (diskOf (u.cast hws_len)).injective
                (Subtype.ext (hw1.trans hw2.symm))
              subst hw; exact Relation.EqvGen.refl _
            | @tail Cm Cn _ hbc ih =>
              intro u v w₁ w₂ hu hv hw1 hw2
              obtain ⟨hCmP, _, e, heG, hpe, heCm, heCn⟩ := hbc
              obtain ⟨im, him⟩ := hcell_surj Cm hCmP
              let um : Fin ws.length := im.cast hws_len.symm
              have hum_cell : cellOf (um.cast hws_len) = Cm := by
                have : um.cast hws_len = im := by ext; rfl
                rw [this, him]
              let wm : closedBall (0 : ℂ) 1 :=
                (diskOf (um.cast hws_len)).symm ⟨p, hum_cell.symm ▸ heCm hpe⟩
              have hwm : q (um, wm) = p := congrArg Subtype.val
                ((diskOf (um.cast hws_len)).apply_symm_apply _)
              obtain ⟨t₀, ht₀⟩ : p ∈ range (γ e) := (hγ_range e heG).symm.subset hpe
              exact (ih u um w₁ wm hu hum_cell hw1 hwm).trans _ _ _
                (hrel_on_edge heG (hum_cell.symm ▸ heCm) (hv.symm ▸ heCn)
                  (hwm.trans ht₀.symm) (hw2.trans ht₀.symm))
          exact hwalk _ _ hlink i j z₁ z₂ rfl rfl rfl hq_eq.symm
        · obtain ⟨e, heG, hpe⟩ := mem_iUnion₂.mp (P.graph.locus_def ▸ hploc)
          have he1 : e ⊆ cellOf (i.cast hws_len) := by_contra fun hnot ↦
            disjoint_left.mp (P.disjoint_edge_sdiff_verts_cell_of_not_subset heG (hcell_mem _) hnot)
              ⟨hpe, hpV⟩ hp1
          have he2 : e ⊆ cellOf (j.cast hws_len) := by_contra fun hnot ↦
            disjoint_left.mp (P.disjoint_edge_sdiff_verts_cell_of_not_subset heG (hcell_mem _) hnot)
              ⟨hpe, hpV⟩ hp2
          obtain ⟨t₀, ht₀⟩ : p ∈ range (γ e) := (hγ_range e heG).symm.subset hpe
          exact hrel_on_edge heG he1 he2 ht₀.symm (hq_eq.symm.trans ht₀.symm)
      · have hij : i = j := by
          by_contra hne
          have hcne : cellOf (i.cast hws_len) ≠ cellOf (j.cast hws_len) := fun h ↦
            hne (hcast_inj (hcell_inj h))
          exact hploc (P.cell_disj _ (hcell_mem _) _ (hcell_mem _) hcne ⟨hp1, hp2⟩)
        subst hij
        have hz : z₁ = z₂ := (diskOf (i.cast hws_len)).injective (Subtype.ext hq_eq)
        subst hz; exact Relation.EqvGen.refl _
  -- Verify `ws ≠ []` and `IsMultiSurfaceWords ws`.
  have hws_ne : ws ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0; rw [hws_len, List.length_nil] at this; omega
  have hws_valid : IsMultiSurfaceWords ws := by
    refine (isMultiSurfaceWords_def ws).mpr ⟨?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      rw [hword_len i]; exact hk2 i
    · intro a
      rw [count_flatten_ofFn, count_flatten_ofFn, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin m, (wordOf i).count (a, true) + (wordOf i).count (a, false) =
          (Finset.univ.filter fun r : Fin (kOf i) ↦ edgeId (edgeOf i r) = a).card := fun i ↦
        count_label_ofFn (fun r ↦ (edgeId (edgeOf i r), orientOf i r)) a
      simp_rw [hterm]
      by_cases ha : ∃ e ∈ P.graph.edges, edgeId e = a
      · right
        obtain ⟨e, heG, rfl⟩ := ha
        obtain ⟨C₁, hC₁, C₂, hC₂, hneC, he₁, he₂, hall⟩ := htwo e heG
        obtain ⟨i₁, rfl⟩ := hcell_surj C₁ hC₁
        obtain ⟨i₂, rfl⟩ := hcell_surj C₂ hC₂
        have hi12 : i₁ ≠ i₂ := fun h ↦ hneC (congrArg cellOf h)
        have hcard_i : ∀ i : Fin m,
            (Finset.univ.filter fun r : Fin (kOf i) ↦ edgeId (edgeOf i r) = edgeId e).card =
              if i = i₁ ∨ i = i₂ then 1 else 0 := fun i ↦ by
          have hfilt : (Finset.univ.filter fun r : Fin (kOf i) ↦
              edgeId (edgeOf i r) = edgeId e) =
              Finset.univ.filter fun r : Fin (kOf i) ↦ edgeOf i r = e := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ hedgeId_inj (hedgeOf_mem i r) heG h, congrArg edgeId⟩
          rw [hfilt]
          by_cases hmem : i = i₁ ∨ i = i₂
          · simp only [hmem, ↓reduceIte]
            have hesub : e ⊆ cellOf i := hmem.elim (· ▸ he₁) (· ▸ he₂)
            obtain ⟨r₀, hr₀⟩ := (hedgeOf_iff i e heG).mp hesub
            have heq_sing :
                (Finset.univ.filter fun r : Fin (kOf i) ↦ edgeOf i r = e) = {r₀} := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h ↦ hedgeOf_inj i (h.trans hr₀.symm), fun h ↦ h ▸ hr₀⟩
            rw [heq_sing, Finset.card_singleton]
          · simp only [hmem, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro r _ hre
            have hesub : e ⊆ cellOf i := (hedgeOf_iff i e heG).mpr ⟨r, hre⟩
            rcases hall (cellOf i) (hcell_mem i) hesub with h | h
            · exact hmem (Or.inl (hcell_inj h))
            · exact hmem (Or.inr (hcell_inj h))
        simp_rw [hcard_i]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        have hpair :
            (Finset.univ.filter fun i : Fin m ↦ i = i₁ ∨ i = i₂) = {i₁, i₂} := by
          ext i; simp
        rw [hpair, Finset.card_pair hi12]
      · left
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hEq
        exact ha ⟨edgeOf i r, hedgeOf_mem i r, hEq⟩
    · intro i₀ j₀
      by_contra hnot
      let A : Finset (Fin ws.length) :=
        Finset.univ.filter fun i ↦ Relation.ReflTransGen (multiPolygonAdj ws) i₀ i
      let B : Finset (Fin ws.length) :=
        Finset.univ.filter fun i ↦ ¬ Relation.ReflTransGen (multiPolygonAdj ws) i₀ i
      let U_A : Set S := ⋃ i ∈ A, cellOf (i.cast hws_len)
      let U_B : Set S := ⋃ i ∈ B, cellOf (i.cast hws_len)
      have hUA_cl : IsClosed U_A :=
        isClosed_biUnion_finset fun i _ ↦ P.isClosed_cell (hcell_mem _)
      have hUB_cl : IsClosed U_B :=
        isClosed_biUnion_finset fun i _ ↦ P.isClosed_cell (hcell_mem _)
      have hcov_univ : (univ : Set S) ⊆ U_A ∪ U_B := fun x _ ↦ by
        obtain ⟨⟨i, z⟩, rfl⟩ := hq_surj x
        have hmem : q (i, z) ∈ cellOf (i.cast hws_len) := (diskOf (i.cast hws_len) z).2
        by_cases hrel : Relation.ReflTransGen (multiPolygonAdj ws) i₀ i
        · exact Or.inl (mem_iUnion₂.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, hmem⟩)
        · exact Or.inr (mem_iUnion₂.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, hmem⟩)
      have hdisj_univ : (univ : Set S) ∩ U_A ∩ U_B = ∅ := by
        ext x; simp only [univ_inter, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hxA hxB
        obtain ⟨ia, hia, hxa⟩ := mem_iUnion₂.mp hxA
        obtain ⟨ib, hib, hxb⟩ := mem_iUnion₂.mp hxB
        have hrelA := (Finset.mem_filter.mp hia).2
        have hrelB := (Finset.mem_filter.mp hib).2
        have hne : ia ≠ ib := fun h ↦ hrelB (h ▸ hrelA)
        have hcne : cellOf (ia.cast hws_len) ≠ cellOf (ib.cast hws_len) := fun h ↦
          hne (hcast_inj (hcell_inj h))
        have hxloc : x ∈ P.graph.locus :=
          P.cell_disj _ (hcell_mem _) _ (hcell_mem _) hcne ⟨hxa, hxb⟩
        by_cases hxV : x ∈ (P.graph.verts : Set S)
        · have hlink := vertex_link_connected hE P hcov hxV
            (cellOf (ia.cast hws_len)) (hcell_mem _) (cellOf (ib.cast hws_len)) (hcell_mem _)
            hxa hxb
          let adjV : Set S → Set S → Prop := fun C₁ C₂ ↦
            C₁ ∈ P.cells ∧ C₂ ∈ P.cells ∧
              ∃ e ∈ P.graph.edges, x ∈ e ∧ e ⊆ C₁ ∧ e ⊆ C₂
          have hstep : ∀ C₁ C₂ : Set S, Relation.ReflTransGen adjV C₁ C₂ →
              ∀ u v : Fin ws.length,
                cellOf (u.cast hws_len) = C₁ → cellOf (v.cast hws_len) = C₂ →
                Relation.ReflTransGen (multiPolygonAdj ws) u v := by
            intro C₁ C₂ hr; induction hr with
            | refl =>
              intro u v hu hv
              have huv : u = v := hcast_inj (hcell_inj (hu.trans hv.symm))
              subst huv; exact Relation.ReflTransGen.refl
            | @tail Cm Cn _ hbc ih =>
              intro u v hu hv
              obtain ⟨hCmP, _, e, heG, _, heCm, heCn⟩ := hbc
              obtain ⟨im, him⟩ := hcell_surj Cm hCmP
              let um : Fin ws.length := im.cast hws_len.symm
              have hum : cellOf (um.cast hws_len) = Cm := by
                have : um.cast hws_len = im := by ext; rfl
                rw [this, him]
              exact (ih u um hu hum).tail (hshared_adj heG (hum.symm ▸ heCm) (hv.symm ▸ heCn))
          exact hrelB (hrelA.trans (hstep _ _ hlink ia ib rfl rfl))
        · obtain ⟨e, heG, hxe⟩ := mem_iUnion₂.mp (P.graph.locus_def ▸ hxloc)
          have heA : e ⊆ cellOf (ia.cast hws_len) := by_contra fun hn ↦
            disjoint_left.mp (P.disjoint_edge_sdiff_verts_cell_of_not_subset heG (hcell_mem _) hn)
              ⟨hxe, hxV⟩ hxa
          have heB : e ⊆ cellOf (ib.cast hws_len) := by_contra fun hn ↦
            disjoint_left.mp (P.disjoint_edge_sdiff_verts_cell_of_not_subset heG (hcell_mem _) hn)
              ⟨hxe, hxV⟩ hxb
          exact hrelB (hrelA.tail (hshared_adj heG heA heB))
      have hneA : ((univ : Set S) ∩ U_A).Nonempty :=
        ⟨q (i₀, ⟨0, mem_closedBall_self zero_le_one⟩), mem_univ _,
          mem_iUnion₂.mpr ⟨i₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩,
            (diskOf (i₀.cast hws_len) _).2⟩⟩
      have hsubA := subset_left_of_isConnected_disjoint_closed
        ⟨⟨x₀, mem_univ x₀⟩, isPreconnected_univ⟩ hUA_cl hUB_cl hcov_univ hdisj_univ hneA
      have hxB :
          q (j₀, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ (univ : Set S) ∩ U_A ∩ U_B :=
        ⟨⟨mem_univ _, hsubA (mem_univ _)⟩,
          mem_iUnion₂.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩,
            (diskOf (j₀.cast hws_len) _).2⟩⟩
      rw [hdisj_univ] at hxB; exact hxB
  let eMulti : MultiPolygonQuotient ws ≃ₜ S :=
    homeomorphOfQuotientMaps (isQuotientMap_multiPolygonQuotientMk ws) hq_quot hker
  obtain ⟨w, hw, ⟨ePoly⟩⟩ :=
    multiPolygonQuotient_homeomorph_polygonQuotient hws_ne hws_valid
  exact ⟨w, hw, ⟨eMulti.symm.trans ePoly⟩⟩

end Homeomorph.MappingClassGroup
