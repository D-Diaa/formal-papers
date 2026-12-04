module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock

/-!
# Erdős–Rubin–Taylor Degree-Choosability

Characterization of degree-choosable finite connected simple graphs
(`SimpleGraph.IsDegreeChoosable`) via Gallai trees: every finite connected graph that is not a
Gallai tree (and in particular every finite good cycle) is degree-choosable, and no finite Gallai
tree is degree-choosable.

## Main declarations

- **Degree-choosability predicate and API**: `SimpleGraph.IsDegreeChoosable`,
  `SimpleGraph.isDegreeChoosable_def`, `SimpleGraph.isDegreeChoosable_iff`,
  `SimpleGraph.IsDegreeChoosable.hasListColoring`, `SimpleGraph.Iso.isDegreeChoosable_iff`.
- **Erdős–Rubin–Taylor Theorem**:
  `SimpleGraph.hasListColoring_of_connected_of_not_isGallaiTree`,
  `SimpleGraph.not_isDegreeChoosable_of_isGallaiTree`,
  `SimpleGraph.isDegreeChoosable_iff_not_isGallaiTree`,
  `SimpleGraph.IsGoodCycle.isDegreeChoosable`.
- **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.isDegreeChoosable_cycleGraph_four`,
  `SimpleGraph.not_isDegreeChoosable_top_two`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section DegreeChoosable

variable {V : Type*}

/-- A finite simple graph `G` is **degree-choosable** (`IsDegreeChoosable G`) if it admits an
`L`-list coloring for every list assignment `L : V → Finset ℕ` with `G.degree v ≤ (L v).card`
for all `v : V`. -/
def IsDegreeChoosable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) → G.HasListColoring L

/-- Definitional expansion of `SimpleGraph.IsDegreeChoosable`. -/
lemma isDegreeChoosable_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsDegreeChoosable =
      ∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) → G.HasListColoring L := rfl

/-- Logical characterization of `SimpleGraph.IsDegreeChoosable`. -/
@[simp, grind =]
theorem isDegreeChoosable_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsDegreeChoosable ↔
      ∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) → G.HasListColoring L :=
  Iff.rfl

/-- Polymorphic transfer: a degree-choosable graph admits an `L`-list coloring for lists taking
values in any color type `α`. -/
theorem IsDegreeChoosable.hasListColoring [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsDegreeChoosable) {α : Type*} {L : V → Finset α}
    (hdeg : ∀ v, G.degree v ≤ (L v).card) : G.HasListColoring L := by
  classical
  by_cases hV : IsEmpty V
  · exact hasListColoring_iff.mpr ⟨Coloring.ofIsEmpty, fun v ↦ isEmptyElim v⟩
  rw [not_isEmpty_iff] at hV
  let U : Finset α := Finset.univ.biUnion L; let φ : U ≃ Fin U.card := U.equivFin
  let L' : V → Finset ℕ := fun v ↦ (L v).attach.image
    fun x ↦ (φ ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩).val
  have hdeg' : ∀ v, G.degree v ≤ (L' v).card := fun v ↦ by
    have hinj : Function.Injective (fun x : {a // a ∈ L v} ↦
        (φ ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩).val) := fun x y h ↦
      Subtype.ext (Subtype.mk.inj (φ.injective (Fin.ext h)))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]; exact hdeg v
  obtain ⟨C, hC⟩ := hasListColoring_iff.mp (hG L' hdeg')
  have hU_ne : U.Nonempty := by
    obtain ⟨v₀⟩ := hV; obtain ⟨x, -⟩ := Finset.mem_image.mp (hC v₀)
    exact ⟨x.1, Finset.mem_biUnion.mpr ⟨v₀, Finset.mem_univ v₀, x.2⟩⟩
  let inv (n : ℕ) : α := if hn : n < U.card then (φ.symm ⟨n, hn⟩).1 else hU_ne.choose
  have hC_lt : ∀ v, C v < U.card := fun v ↦ by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hC v)
    rw [← hx]; exact (φ ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩).isLt
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun v ↦ inv (C v)) fun {u v} huv heq ↦ C.valid huv ?_, fun v ↦ ?_⟩
  · have h1 : inv (C u) = (φ.symm ⟨C u, hC_lt u⟩).1 := dite_eq_left (hC_lt u)
    have h2 : inv (C v) = (φ.symm ⟨C v, hC_lt v⟩).1 := dite_eq_left (hC_lt v)
    exact congrArg Fin.val (φ.symm.injective (Subtype.ext (h1 ▸ h2 ▸ heq)))
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hC v)
    have hval : (⟨C v, hC_lt v⟩ : Fin U.card) =
        φ ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩ := Fin.ext hx.symm
    change inv (C v) ∈ L v
    rw [show inv (C v) = (φ.symm ⟨C v, hC_lt v⟩).1 from dite_eq_left (hC_lt v), hval,
      φ.symm_apply_apply]
    exact x.2

private lemma hasListColoring_of_iso {W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {L : W → Finset α}
    (h : G.HasListColoring (fun v ↦ L (e v))) : H.HasListColoring L := by
  obtain ⟨c, hc⟩ := hasListColoring_iff.mp h
  exact hasListColoring_iff.mpr ⟨c.comp e.symm.toHom, fun w ↦ by simpa using hc (e.symm w)⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDegreeChoosable`. -/
theorem Iso.isDegreeChoosable_iff {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsDegreeChoosable ↔ H.IsDegreeChoosable := by
  refine ⟨fun h L hdeg ↦ hasListColoring_of_iso e (h.hasListColoring fun v ↦ ?_),
    fun h L hdeg ↦ hasListColoring_of_iso e.symm (h.hasListColoring fun w ↦ ?_)⟩
  · rw [← e.degree_eq v]; exact hdeg (e v)
  · rw [← e.symm.degree_eq w]; exact hdeg (e.symm w)

private lemma card_neighborFinset_filter_le_induce_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] (v : V) (hv : v ∈ S)
    (P : V → Prop) [DecidablePred P] (hPS : ∀ w, G.Adj v w → P w → w ∈ S) :
    ((G.neighborFinset v).filter P).card ≤ (G.induce S).degree ⟨v, hv⟩ := by
  classical
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (G.neighborFinset v).filter P ⊆ ((G.induce S).neighborFinset ⟨v, hv⟩).map emb :=
    fun w hw ↦ by
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, Subtype.exists] at hw ⊢
      exact ⟨w, hPS w hw.1 hw.2, hw.1, rfl⟩
  have hle := (Finset.card_le_card hsub).trans (Finset.card_map emb).le
  rwa [card_neighborFinset_eq_degree] at hle

private lemma hasListColoring_of_erase_singleton' {α : Type*} [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α} {u : V} {c₀ : α}
    (hc₀ : c₀ ∈ L u)
    (hsub : (G.induce ({u}ᶜ : Set V)).HasListColoring
      (fun x ↦ if G.Adj u x.1 then (L x.1).erase c₀ else L x.1)) :
    G.HasListColoring L := by
  classical
  obtain ⟨C, hC⟩ := hasListColoring_iff.mp hsub
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun x ↦ if hx : x = u then c₀ else C ⟨x, hx⟩) ?_, fun v ↦ ?_⟩
  · intro x y hxy; by_cases hx : x = u <;> by_cases hy : y = u
    · exact absurd (hx.trans hy.symm) hxy.ne
    · simp only [hx, hy, ↓reduceDIte]; have hCy := hC ⟨y, hy⟩
      simp only [show G.Adj u y from hx ▸ hxy, ↓reduceIte, Finset.mem_erase] at hCy
      exact hCy.1.symm
    · simp only [hx, hy, ↓reduceDIte]; have hCx := hC ⟨x, hx⟩
      simp only [show G.Adj u x from hy ▸ hxy.symm, ↓reduceIte, Finset.mem_erase] at hCx
      exact hCx.1
    · simp only [hx, hy, ↓reduceDIte]; exact C.valid hxy
  · by_cases hv : v = u
    · change (if hx : v = u then c₀ else C ⟨v, hx⟩) ∈ L v; simp [hv, hc₀]
    · change (if hx : v = u then c₀ else C ⟨v, hx⟩) ∈ L v; simp only [hv, ↓reduceDIte]
      have hCv := hC ⟨v, hv⟩; dsimp only at hCv; split_ifs at hCv
      · exact Finset.mem_of_mem_erase hCv
      · exact hCv

private lemma hasListColoring_of_connected_of_subset :
    ∀ (n : ℕ) {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (B : Set V) [Fintype B] (L : V → Finset α),
      Fintype.card V = n → G.Connected → (G.induce B).Connected →
      (∀ L' : B → Finset α, (∀ b : B, (G.induce B).degree b ≤ (L' b).card) →
        (G.induce B).HasListColoring L') →
      (∀ v, G.degree v ≤ (L v).card) → G.HasListColoring L := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V α _ G _ B _ L hn hconn hBconn hB_list hdeg; classical
    by_cases hsub : ∀ v : V, v ∈ B
    · let e : G ≃g G.induce B :=
        { toFun := fun v ↦ ⟨v, hsub v⟩, invFun := Subtype.val
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact hasListColoring_of_iso e.symm (hB_list (fun b ↦ L b.1) fun b ↦ by
        rw [← e.symm.degree_eq b]; exact hdeg b.1)
    · push Not at hsub
      let B_fin : Finset V := Finset.univ.filter (· ∈ B); obtain ⟨r₀⟩ := hBconn.nonempty
      have hBfin_ne : B_fin.Nonempty :=
        ⟨r₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₀.2⟩⟩
      let d (w : V) : ℕ := (B_fin.image (G.dist · w)).min' (Finset.image_nonempty.mpr hBfin_ne)
      have hd_le : ∀ r ∈ B, ∀ w : V, d w ≤ G.dist r w := fun r hr w ↦
        Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩)
      have hd_ex : ∀ w : V, ∃ r ∈ B, G.dist r w = d w := fun w ↦ by
        obtain ⟨r, hr, hdr⟩ :=
          Finset.mem_image.mp (Finset.min'_mem (B_fin.image (G.dist · w)) _)
        exact ⟨r, (Finset.mem_filter.mp hr).2, hdr⟩
      obtain ⟨w₀, hw₀⟩ := hsub
      obtain ⟨u, hu_mem, hmax_out⟩ := Finset.exists_max_image (Finset.univ.filter (· ∉ B)) d
        ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩⟩
      have huB : u ∉ B := (Finset.mem_filter.mp hu_mem).2
      have hmax : ∀ w : V, d w ≤ d u := fun w ↦
        if hw : w ∈ B then by have := hd_le w hw w; rw [dist_self] at this; omega
        else hmax_out w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
      have hur₀ : u ≠ r₀.1 := fun h ↦ huB (h ▸ r₀.2)
      have hu_deg_pos : 0 < G.degree u := by
        obtain ⟨p⟩ := hconn u r₀.1
        exact Finset.card_pos.mpr
          ⟨p.snd, (mem_neighborFinset G u p.snd).mpr (Walk.adj_snd (Walk.not_nil_of_ne hur₀))⟩
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le hu_deg_pos (hdeg u))
      let G' := G.induce ({u}ᶜ : Set V)
      have hconn' : G'.Connected := by
        have : Nonempty ({u}ᶜ : Set V) := ⟨⟨r₀.1, hur₀.symm⟩⟩
        have hreach_r₀ : ∀ w : ({u}ᶜ : Set V), G'.Reachable ⟨r₀.1, hur₀.symm⟩ w :=
          fun w ↦ by
            obtain ⟨r, hrB, hdr⟩ := hd_ex w.1
            let incl : G.induce B →g G' :=
              { toFun := fun z ↦ ⟨z.1, fun h ↦ huB (h ▸ z.2)⟩, map_rel' := id }
            obtain ⟨q⟩ := hBconn.preconnected r₀ ⟨r, hrB⟩
            obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r w.1
            have hu_notMem : u ∉ p.support := fun hu_mem ↦ by
              have hlt_len := p.length_takeUntil_lt_length hu_mem (fun h : u = w.1 ↦ w.2 h.symm)
              have hdu := (hd_le r hrB u).trans (dist_le (p.takeUntil u hu_mem))
              have hle := hmax w.1; omega
            exact Reachable.trans ⟨q.map incl⟩
              ⟨p.induce ({u}ᶜ : Set V) fun z hz hzu ↦ hu_notMem (hzu ▸ hz)⟩
        exact Connected.mk fun a b ↦ (hreach_r₀ a).symm.trans (hreach_r₀ b)
      let B' : Set ({u}ᶜ : Set V) := {x | x.1 ∈ B}
      let φ : G'.induce B' ≃g G.induce B :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun b ↦ ⟨⟨b.1, fun h ↦ huB (h ▸ b.2)⟩, b.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      let L' : ({u}ᶜ : Set V) → Finset α :=
        fun x ↦ if G.Adj u x.1 then (L x.1).erase c₀ else L x.1
      have hdeg' : ∀ x : ({u}ᶜ : Set V), G'.degree x ≤ (L' x).card := fun x ↦ by
        let emb : ({u}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub' : (G'.neighborFinset x).map emb ⊆ (G.neighborFinset x.1).erase u :=
          fun z hz ↦ by
            simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
              Finset.mem_erase, Subtype.exists] at hz ⊢
            obtain ⟨w, hw, hwx, rfl⟩ := hz; exact ⟨hw, hwx⟩
        have hdeg_le : G'.degree x ≤ ((G.neighborFinset x.1).erase u).card := by
          rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb]
          exact Finset.card_le_card hsub'
        by_cases hux : G.Adj u x.1
        · simp only [L', hux, ↓reduceIte]
          rw [Finset.card_erase_of_mem ((mem_neighborFinset G x.1 u).mpr hux.symm),
            card_neighborFinset_eq_degree] at hdeg_le
          have := Finset.pred_card_le_card_erase (s := L x.1) (a := c₀)
          have := hdeg x.1; omega
        · simp only [L', hux, ↓reduceIte]
          rw [Finset.erase_eq_of_notMem (fun h ↦ hux ((mem_neighborFinset G x.1 u).mp h).symm),
            card_neighborFinset_eq_degree] at hdeg_le
          exact hdeg_le.trans (hdeg x.1)
      have hcard_lt : Fintype.card ({u}ᶜ : Set V) < n := by
        rw [← hn]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ let ⟨z, hz⟩ := hsurj u; z.2 hz
      exact hasListColoring_of_erase_singleton' hc₀
        (ih _ hcard_lt G' B' L' rfl hconn' (φ.symm.connected_iff.mp hBconn)
          (fun L'' hdeg'' ↦ hasListColoring_of_iso φ.symm
            (hB_list (fun b ↦ L'' (φ.symm b)) fun b ↦ by
              rw [← φ.symm.degree_eq b]; exact hdeg'' (φ.symm b))) hdeg')

/-- **Erdős–Rubin–Taylor Theorem (sufficiency)**: every finite connected graph that is not a
Gallai tree admits an `L`-list coloring whenever `G.degree v ≤ (L v).card` for all `v : V`. -/
theorem hasListColoring_of_connected_of_not_isGallaiTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : Type*} {L : V → Finset α} (hconn : G.Connected)
    (hng : ¬ G.IsGallaiTree) (hdeg : ∀ v, G.degree v ≤ (L v).card) : G.HasListColoring L := by
  classical
  have hnf : ¬ G.IsGallaiForest := fun hf ↦ hng (isGallaiTree_iff.mpr ⟨hconn, hf⟩)
  rw [isGallaiForest_iff] at hnf; push Not at hnf; obtain ⟨B, hB, hncl, hnodd⟩ := hnf
  have hntop : G.induce B ≠ ⊤ := fun htop ↦ hncl fun x hx y hy hxy ↦
    show (G.induce B).Adj ⟨x, hx⟩ ⟨y, hy⟩ by
      rw [htop]; exact fun h ↦ hxy (congrArg Subtype.val h)
  exact hasListColoring_of_connected_of_subset _ G B L rfl hconn hB.connected
    (fun L' hdeg' ↦ hasListColoring_of_connected_of_not_isCutVertex
      hB.connected hB.not_isCutVertex hntop hnodd hdeg') hdeg

private lemma not_hasListColoring_top_const [Fintype V]
    {L₀ : Finset ℕ} (hcard : L₀.card < Fintype.card V) :
    ¬ (⊤ : SimpleGraph V).HasListColoring (fun _ ↦ L₀) := by
  intro h; obtain ⟨c, hc⟩ := hasListColoring_iff.mp h
  have hinj : Function.Injective c := fun x y hxy ↦ by by_contra hne; exact c.valid hne hxy
  have hle := Finset.card_le_card (s := Finset.univ.image c) (t := L₀) fun z hz ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hz; exact hc v
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hle; omega

private lemma not_hasListColoring_oddCycle_pair {k : ℕ} (hk3 : 3 ≤ k) (hodd : Odd k)
    {a b : ℕ} (hab : a ≠ b) :
    ¬ (cycleGraph k).HasListColoring (fun _ ↦ ({a, b} : Finset ℕ)) := by
  intro h; obtain ⟨c, hc⟩ := hasListColoring_iff.mp h
  let col : (cycleGraph k).Coloring (Fin 2) := Coloring.mk (fun v ↦ if c v = a then 0 else 1)
    fun {u v} huv heq ↦ c.valid huv (by
      rcases Finset.mem_insert.mp (hc u) with hu | hu <;>
        rcases Finset.mem_insert.mp (hc v) with hv | hv <;>
        simp_all [Finset.mem_singleton])
  have hle := col.colorable.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd k (by omega) hodd] at hle
  exact absurd hle (by decide)

private lemma not_isDegreeChoosable_ind :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsGallaiTree → ¬ G.IsDegreeChoosable := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hn hgt hdc; classical
    obtain ⟨hconn, hforest⟩ := isGallaiTree_iff.mp hgt
    by_cases hcut : ∃ v, G.IsCutVertex v
    · obtain ⟨B, -, -, hB, -, ⟨c, ⟨hcB, hc_cut⟩, huniq⟩, -⟩ :=
        exists_two_endblocks_of_exists_isCutVertex hconn hcut
      have huniq' : ∀ v ∈ B, G.IsCutVertex v → v = c := fun v hv hc ↦ huniq v ⟨hv, hc⟩
      let V' : Set V := (B \ {c})ᶜ; let G' := G.induce V'
      have hconn' : G'.Connected := connected_induce_compl_endblock_noncut hconn hB hcB huniq'
      have hforest' : G'.IsGallaiForest := isGallaiForest_iff.mpr fun D' hD' ↦ by
        let φ := isoInduceImage G V' D'
        have hD_conn : (G.induce (Subtype.val '' D')).Connected := φ.connected_iff.mp hD'.connected
        have hD_cut : ∀ w, ¬ (G.induce (Subtype.val '' D')).IsCutVertex w := fun w ↦ by
          obtain ⟨w', rfl⟩ := φ.surjective w; rw [φ.isCutVertex_iff]
          exact hD'.not_isCutVertex w'
        obtain ⟨B₀, hB₀, hDB₀⟩ := exists_isBlock_superset hD_conn hD_cut
        by_cases hEq : B₀ = B
        · left; intro x hx y hy hne; exfalso; apply hne; apply Subtype.ext
          have hxc : x.1 = c := by by_contra h; exact x.2 ⟨hEq ▸ hDB₀ ⟨x, hx, rfl⟩, h⟩
          have hyc : y.1 = c := by by_contra h; exact y.2 ⟨hEq ▸ hDB₀ ⟨y, hy, rfl⟩, h⟩
          exact hxc.trans hyc.symm
        · have hB₀_sub : B₀ ⊆ V' := fun x hxB₀ ⟨hxB, hxc⟩ ↦
            hxc (huniq' x hxB (hB₀.isCutVertex_of_ne hB hEq hxB₀ hxB))
          let B₀' : Set V' := Subtype.val ⁻¹' B₀
          let ψ : G'.induce B₀' ≃g G.induce B₀ :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun y ↦ ⟨⟨y.1, hB₀_sub y.2⟩, y.2⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
          have hD'eq : D' = B₀' := hD'.eq_of_subset (ψ.symm.connected_iff.mp hB₀.connected)
            (fun w ↦ by obtain ⟨w', rfl⟩ := ψ.symm.surjective w
                        rw [ψ.symm.isCutVertex_iff]; exact hB₀.not_isCutVertex w')
            fun x hx ↦ hDB₀ ⟨x, hx, rfl⟩
          subst hD'eq; rcases isGallaiForest_iff.mp hforest B₀ hB₀ with hcl | hodd
          · left; exact fun x hx y hy hne ↦ hcl hx hy fun h ↦ hne (Subtype.ext h)
          · right; exact (ψ.isOddCycle_iff).mpr hodd
      have : Nontrivial V := by
        obtain ⟨v₀, hv₀⟩ := hcut
        have hex : ∃ w₀, G.Adj v₀ w₀ := by
          by_contra h; push Not at h; exact hv₀.not_isIsolated h
        obtain ⟨w₀, hadj₀⟩ := hex; exact ⟨⟨v₀, w₀, hadj₀.ne⟩⟩
      obtain ⟨y₀, hy₀B, hy₀c⟩ := (hB.nontrivial_of_connected hconn).exists_ne c
      have hcard_lt : Fintype.card V' < n := by
        rw [← hn]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ let ⟨z, hz⟩ := hsurj y₀; z.2 (hz ▸ ⟨hy₀B, hy₀c⟩)
      have hndc' := ih _ hcard_lt G' rfl (isGallaiTree_iff.mpr ⟨hconn', hforest'⟩)
      rw [isDegreeChoosable_iff] at hndc'; push Not at hndc'
      obtain ⟨L', hdeg', hncol'⟩ := hndc'
      let M : ℕ := (Finset.univ.sup fun x : V' ↦ (L' x).sup id) + 1
      have hL'_lt : ∀ x : V', ∀ a ∈ L' x, a < M := fun x a ha ↦ by
        have h1 : a ≤ (L' x).sup id := Finset.le_sup (f := id) ha
        have h2 : (L' x).sup id ≤ Finset.univ.sup fun z : V' ↦ (L' z).sup id :=
          Finset.le_sup (f := fun z : V' ↦ (L' z).sup id) (Finset.mem_univ x)
        omega
      have hex_LB : ∃ L_B : Finset ℕ, (∀ a ∈ L_B, M ≤ a) ∧
          (∀ b : B, (G.induce B).degree b ≤ L_B.card) ∧
          ¬ (G.induce B).HasListColoring (fun _ ↦ L_B) := by
        rcases isGallaiForest_iff.mp hforest B hB with hcl | hodd
        · refine ⟨Finset.Ico M (M + (Fintype.card B - 1)), fun a ha ↦ (Finset.mem_Ico.mp ha).1,
            fun b ↦ ?_, ?_⟩
          · rw [Nat.card_Ico, show M + (Fintype.card B - 1) - M = Fintype.card B - 1 by omega]
            have := degree_lt_card_verts (G := G.induce B) b; omega
          · have htopB : G.induce B = ⊤ := eq_top_iff.mpr fun x y hxy ↦
              hcl x.2 y.2 fun h ↦ hxy (Subtype.ext h)
            have : Nonempty B := ⟨⟨c, hcB⟩⟩; rw [htopB]
            exact not_hasListColoring_top_const (by
              rw [Nat.card_Ico, show M + (Fintype.card B - 1) - M = Fintype.card B - 1 by omega]
              exact Nat.sub_lt Fintype.card_pos one_pos)
        · obtain ⟨k, hk3, hkodd, ⟨e⟩⟩ := isOddCycle_iff.mp hodd
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
          refine ⟨{M, M + 1}, fun a ha ↦ ?_, fun b ↦ ?_, fun h ↦ ?_⟩
          · rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact le_rfl
            · rw [Finset.mem_singleton.mp ha']; omega
          · rw [← e.degree_eq b, cycleGraph_degree_three_le, Finset.card_pair (by omega)]
          · exact not_hasListColoring_oddCycle_pair hk3 hkodd (by omega : M ≠ M + 1)
              (hasListColoring_of_iso e (by simpa using h))
      obtain ⟨L_B, hLB_ge, hLB_deg, hLB_ncol⟩ := hex_LB
      have hcV' : c ∈ V' := fun h ↦ h.2 rfl
      let L : V → Finset ℕ := fun v ↦
        if hv : v ∈ V' then (if v = c then L' ⟨v, hv⟩ ∪ L_B else L' ⟨v, hv⟩) else L_B
      have hdeg_L : ∀ v : V, G.degree v ≤ (L v).card := fun v ↦ by
        by_cases hvc : v = c
        · subst hvc
          have hsplit : G.degree v = ((G.neighborFinset v).filter (· ∈ V')).card +
              ((G.neighborFinset v).filter (· ∉ V')).card := by
            rw [← card_neighborFinset_eq_degree]
            exact (Finset.card_filter_add_card_filter_not
              (s := G.neighborFinset v) (· ∈ V')).symm
          have h1 := (card_neighborFinset_filter_le_induce_degree V' v hcV' (· ∈ V')
            fun _ _ h ↦ h).trans (hdeg' ⟨v, hcV'⟩)
          have h2 := (card_neighborFinset_filter_le_induce_degree B v hcB (· ∉ V')
            fun w _ hw ↦ not_not.mp fun h ↦ hw fun h' ↦ h h'.1).trans (hLB_deg ⟨v, hcB⟩)
          have hdisj : Disjoint (L' ⟨v, hcV'⟩) L_B :=
            Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
              have := hL'_lt ⟨v, hcV'⟩ a ha1; have := hLB_ge a ha2; omega
          simp only [L, hcV', ↓reduceDIte, ↓reduceIte, Finset.card_union_of_disjoint hdisj]
          omega
        · by_cases hvV' : v ∈ V'
          · have hvB : v ∉ B := fun hvB ↦ hvV' ⟨hvB, hvc⟩
            have h1 := card_neighborFinset_filter_le_induce_degree V' v hvV' (fun _ ↦ True)
              fun w hw _ ⟨hwB, hwc⟩ ↦ hvB (forall_adj_mem_isBlock_of_not_isCutVertex
                hB hwB (fun hcut_w ↦ hwc (huniq' w hwB hcut_w)) hw.symm)
            rw [Finset.filter_true, card_neighborFinset_eq_degree] at h1
            simp only [L, hvV', ↓reduceDIte, hvc, ↓reduceIte]
            exact h1.trans (hdeg' ⟨v, hvV'⟩)
          · have hvB : v ∈ B := not_not.mp fun h ↦ hvV' fun h' ↦ h h'.1
            have h1 := card_neighborFinset_filter_le_induce_degree B v hvB (fun _ ↦ True)
              fun w hw _ ↦ forall_adj_mem_isBlock_of_not_isCutVertex hB hvB
                (fun hcut_v ↦ hvc (huniq' v hvB hcut_v)) hw
            rw [Finset.filter_true, card_neighborFinset_eq_degree] at h1
            simp only [L, hvV', ↓reduceDIte]; exact h1.trans (hLB_deg ⟨v, hvB⟩)
      obtain ⟨col, hcol⟩ := hasListColoring_iff.mp (hdc L hdeg_L)
      by_cases hc_in : col c ∈ L' ⟨c, hcV'⟩
      · apply hncol'; refine hasListColoring_iff.mpr
          ⟨col.comp (Embedding.induce V').toHom, fun x ↦ ?_⟩
        by_cases hxc : x.1 = c
        · simpa [show x = ⟨c, hcV'⟩ from Subtype.ext hxc] using hc_in
        · simpa [L, x.2, hxc] using hcol x.1
      · apply hLB_ncol; refine hasListColoring_iff.mpr
          ⟨col.comp (Embedding.induce B).toHom, fun b ↦ ?_⟩
        by_cases hbc : b.1 = c
        · have hcolc := hcol c
          simp only [L, hcV', ↓reduceDIte, ↓reduceIte, Finset.mem_union] at hcolc
          simpa [hbc] using hcolc.resolve_left hc_in
        · have hbV' : b.1 ∉ V' := fun h ↦ h ⟨b.2, hbc⟩
          simpa [L, hbV'] using hcol b.1
    · push Not at hcut
      have hB : G.IsBlock Set.univ := isBlock_univ_of_forall_not_isCutVertex hconn hcut
      rcases isGallaiForest_iff.mp hforest Set.univ hB with hcl | hodd
      · have htop : G = ⊤ :=
          eq_top_iff.mpr fun u v huv ↦ hcl (Set.mem_univ u) (Set.mem_univ v) huv
        subst htop; have := hconn.nonempty
        let L₀ : Finset ℕ := Finset.range (Fintype.card V - 1)
        have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v ≤ L₀.card := fun v ↦ by
          rw [Finset.card_range]; have := degree_lt_card_verts (G := (⊤ : SimpleGraph V)) v; omega
        exact not_hasListColoring_top_const
          (by rw [Finset.card_range]; exact Nat.sub_lt Fintype.card_pos one_pos) (hdc _ hdeg)
      · obtain ⟨k, hk3, hkodd, ⟨e⟩⟩ :=
          isOddCycle_iff.mp ((G.induceUnivIso.isOddCycle_iff).mp hodd)
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        have hdeg : ∀ v : V, G.degree v ≤ ({0, 1} : Finset ℕ).card := fun v ↦ by
          rw [← e.degree_eq v, cycleGraph_degree_three_le, Finset.card_pair (by decide)]
        exact not_hasListColoring_oddCycle_pair hk3 hkodd (by decide : (0 : ℕ) ≠ 1)
          (hasListColoring_of_iso e (by simpa using hdc _ hdeg))

/-- **Erdős–Rubin–Taylor Theorem (necessity)**: no finite Gallai tree is degree-choosable. -/
theorem not_isDegreeChoosable_of_isGallaiTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hgt : G.IsGallaiTree) : ¬ G.IsDegreeChoosable :=
  not_isDegreeChoosable_ind (Fintype.card V) G rfl hgt

/-- **Erdős–Rubin–Taylor Characterization**: a finite connected simple graph is
degree-choosable if and only if it is not a Gallai tree. -/
theorem isDegreeChoosable_iff_not_isGallaiTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) : G.IsDegreeChoosable ↔ ¬ G.IsGallaiTree :=
  ⟨fun hdc hgt ↦ not_isDegreeChoosable_of_isGallaiTree hgt hdc,
    fun hng _ hdeg ↦ hasListColoring_of_connected_of_not_isGallaiTree hconn hng hdeg⟩

/-- Every finite good cycle is degree-choosable. -/
theorem IsGoodCycle.isDegreeChoosable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsGoodCycle) : G.IsDegreeChoosable :=
  (isDegreeChoosable_iff_not_isGallaiTree hG.connected).mpr hG.not_isGallaiTree

/-- Positive witness: `cycleGraph 4` is degree-choosable (it is not a Gallai tree). -/
theorem isDegreeChoosable_cycleGraph_four : (cycleGraph 4).IsDegreeChoosable :=
  (isDegreeChoosable_iff_not_isGallaiTree connected_cycleGraph_four).mpr
    fun h ↦ not_isGallaiForest_cycleGraph_four (isGallaiTree_iff.mp h).2

/-- Negative witness: `⊤ : SimpleGraph (Fin 2)` is not degree-choosable (it is a Gallai tree). -/
theorem not_isDegreeChoosable_top_two : ¬ (⊤ : SimpleGraph (Fin 2)).IsDegreeChoosable :=
  not_isDegreeChoosable_of_isGallaiTree isGallaiTree_top

end DegreeChoosable

end SimpleGraph
