module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CrossSep

/-!
# 4-Separation Wheel Decomposition (`fourSep_wheel_decomp`)

Given a minimal nontrivial 4-separation `(A, B)` of a finite connected internally 4-connected
graph `G` with a non-crossing outer cycle `C ⊆ A`, `SimpleGraph.fourSep_wheel_decomp` orders
`A ∩ B = {w₁, w₂, w₃, w₄}` cyclically via 4 pairwise vertex-disjoint paths in `G.induce A` to `C`,
and decomposes `G` into:

* **Side `B`** (`G_B` on `B` with added outer 4-cycle `w₁–w₂–w₃–w₄–w₁`): connected, has cycle
  `C_B = [w₁, w₂, w₃, w₄]`, non-crossing, weakly 4-connected, and admits no nontrivial
  4-separation with `C_B ⊆ X`.
* **Side `A`** (`G_A` on `Option A` with hub `none` adjacent to `w₁, w₂, w₃, w₄` plus rim 4-cycle
  `w₁–w₂–w₃–w₄–w₁`): connected, has cycle `C_A`, non-crossing, and weakly 4-connected — matching
  `MapReduction.exists_delete_wheel_center` directly.
* **Strict size witness**: two distinct vertices `x ≠ y ∈ B \ A`, giving `|Option A| < |U|`.

## Main declarations

* `SimpleGraph.fourSep_wheel_decomp`

## Source correspondence

standard Lean axioms Seymour–Robertson–Thomassen 4-separation wheel decomposition supporting
the planar/Wagner
minor induction in `PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section FourSepHelpers

variable {U : Type u}

/-- Four pairwise vertex-disjoint paths in `G.induce A` from `A ∩ B` to `C`, ordered in strictly
increasing cyclic order along `C`. -/
private lemma fourSep_paths_to_cycle [Finite U] {G : SimpleGraph U} {C : List U}
    (h4 : G.InternalFourConn C) {A B : Set U} (hsep : G.IsSeparation A B)
    (hCA : ∀ u ∈ C, u ∈ A) (hcard : (A ∩ B).encard = 4) (hBA_two : 2 ≤ (B \ A).encard) :
    ∃ (w₁ w₂ w₃ w₄ : U)
      (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B) (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B)
      (j₁ j₂ j₃ j₄ : Fin C.length)
      (Q₁ : (G.induce A).Walk ⟨w₁, hw1.1⟩ ⟨C.get j₁, hCA _ (List.get_mem C j₁)⟩)
      (Q₂ : (G.induce A).Walk ⟨w₂, hw2.1⟩ ⟨C.get j₂, hCA _ (List.get_mem C j₂)⟩)
      (Q₃ : (G.induce A).Walk ⟨w₃, hw3.1⟩ ⟨C.get j₃, hCA _ (List.get_mem C j₃)⟩)
      (Q₄ : (G.induce A).Walk ⟨w₄, hw4.1⟩ ⟨C.get j₄, hCA _ (List.get_mem C j₄)⟩),
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      A ∩ B = {w₁, w₂, w₃, w₄} ∧
      j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < j₄ ∧
      Q₁.IsPath ∧ Q₂.IsPath ∧ Q₃.IsPath ∧ Q₄.IsPath ∧
      Q₁.support.Disjoint Q₂.support ∧ Q₁.support.Disjoint Q₃.support ∧
      Q₁.support.Disjoint Q₄.support ∧ Q₂.support.Disjoint Q₃.support ∧
      Q₂.support.Disjoint Q₄.support ∧ Q₃.support.Disjoint Q₄.support := by
  classical
  let GA := G.induce A
  let SA : Set A := {a : A | a.1 ∈ A ∩ B}
  let CA : Set A := {a : A | a.1 ∈ C}
  obtain ⟨k, Sx, hpaths, hSx_fin, hSx_card, hSx_sep⟩ :=
    exists_disjointPaths_and_setSeparator_of_finite (H := GA)
      (Set.toFinite SA) (Set.toFinite CA)
  have hk4 : 4 ≤ k := by
    by_contra hlt
    obtain ⟨X', Y', hsep', hCX', hSY', hXY'⟩ := isSeparation_of_isSetSeparator
      (fun u hu v hv p ↦ let ⟨z, hz, hzS⟩ := hSx_sep v hv u hu p.reverse
        ⟨z, by rwa [Walk.support_reverse, List.mem_reverse] at hz, hzS⟩)
    obtain ⟨hsepG, hYX_inter, -⟩ := sep_lift_left (G := G) (S := A) hsep'.symm (fun _ _ h ↦ h)
      (fun u huA a ha hadj ↦ hsep.2 ⟨a.2, fun hB ↦ ha.2 (hSY' ⟨a.2, hB⟩)⟩
        ⟨(hsep.1.symm ▸ Set.mem_univ u).resolve_left huA, huA⟩ hadj.symm)
    have h3 : (Subtype.val '' X' ∩ (Subtype.val '' Y' ∪ Aᶜ)).encard ≤ 3 := by
      rw [Set.inter_comm, hYX_inter, Set.inter_comm, hXY']
      calc (Subtype.val '' Sx).encard ≤ Sx.encard := Set.encard_image_le _ _
        _ = (k : ℕ∞) := by rw [← hSx_fin.cast_ncard_eq, hSx_card]
        _ ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
    have hemp := h4 _ _ hsepG.symm (fun u huC ↦ ⟨⟨u, hCA u huC⟩, hCX' huC, rfl⟩) h3
    obtain ⟨v, -, hvA⟩ := (show (B \ A).Nonempty from Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, Set.encard_empty] at hBA_two; exact absurd hBA_two (by decide))
    have hv_in : v ∈ (Subtype.val '' Y' ∪ Aᶜ) \ Subtype.val '' X' :=
      ⟨.inr hvA, fun ⟨a, _, hav⟩ ↦ hvA (hav ▸ a.2)⟩
    rw [hemp] at hv_in; exact hv_in.elim
  obtain ⟨s₀, t₀, P₀, hs₀, ht₀, hP₀, -, hdisj₀⟩ := hpaths
  let emb : Fin 4 → Fin k := fun i ↦ ⟨i.1, by omega⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let s : Fin 4 → A := fun i ↦ s₀ (emb i)
  let t : Fin 4 → A := fun i ↦ t₀ (emb i)
  let P : ∀ i : Fin 4, GA.Walk (s i) (t i) := fun i ↦ P₀ (emb i)
  have hP_disj : ∀ {i j : Fin 4}, i ≠ j → (P i).support.Disjoint (P j).support := fun hij ↦
    hdisj₀ fun h ↦ hij (hemb h)
  have hidx_ex : ∀ i : Fin 4, ∃ j : Fin C.length, C.get j = (t i).1 := fun i ↦
    List.mem_iff_get.mp (ht₀ (emb i))
  choose idx hidx using hidx_ex
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    by_contra hne
    have hteq : t i = t j := Subtype.ext ((hidx i).symm.trans (hij ▸ hidx j))
    exact hP_disj hne (P i).end_mem_support (by rw [hteq]; exact (P j).end_mem_support)
  let Sidx : Finset (Fin C.length) := Finset.univ.image idx
  have hSidx_card : Sidx.card = 4 := by rw [Finset.card_image_of_injective _ hidx_inj]; simp
  let e : Fin 4 ≃o Sidx := Sidx.orderIsoOfFin hSidx_card
  have hσ_ex : ∀ m : Fin 4, ∃ i : Fin 4, idx i = (e m).1 := fun m ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (e m).2; exact ⟨i, hi⟩
  choose σ hσ using hσ_ex
  have hσ_inj : Function.Injective σ := fun m₁ m₂ hm ↦
    e.injective (Subtype.ext (by rw [← hσ m₁, ← hσ m₂, hm]))
  let w : Fin 4 → U := fun m ↦ (s (σ m)).1
  have hw_mem : ∀ m : Fin 4, w m ∈ A ∩ B := fun m ↦ hs₀ (emb (σ m))
  have hw_inj : Function.Injective w := fun m₁ m₂ hm ↦ by
    by_contra hne
    have hseq : s (σ m₁) = s (σ m₂) := Subtype.ext hm
    have hm2 : s (σ m₁) ∈ (P (σ m₂)).support := by rw [hseq]; exact (P (σ m₂)).start_mem_support
    exact hP_disj (fun h ↦ hne (hσ_inj h)) (P (σ m₁)).start_mem_support hm2
  have hAB_eq : A ∩ B = {w 0, w 1, w 2, w 3} := by
    have hsub : ({w 0, w 1, w 2, w 3} : Set U) ⊆ A ∩ B := by
      rintro u (rfl | rfl | rfl | rfl) <;> exact hw_mem _
    have hne : ∀ {i j : Fin 4}, i ≠ j → w i ≠ w j := fun h heq ↦ h (hw_inj heq)
    have h4w : ({w 0, w 1, w 2, w 3} : Set U).encard = 4 := by
      rw [Set.encard_insert_of_notMem (by simp [hne (by decide : (0 : Fin 4) ≠ 1),
            hne (by decide : (0 : Fin 4) ≠ 2), hne (by decide : (0 : Fin 4) ≠ 3)]),
        Set.encard_insert_of_notMem (by simp [hne (by decide : (1 : Fin 4) ≠ 2),
            hne (by decide : (1 : Fin 4) ≠ 3)]),
        Set.encard_pair (hne (by decide : (2 : Fin 4) ≠ 3))]; norm_num
    exact ((Set.toFinite (A ∩ B)).eq_of_subset_of_encard_le' hsub (by rw [h4w, hcard])).symm
  have hQ_end : ∀ m : Fin 4, t (σ m) = ⟨C.get (e m).1, hCA _ (List.get_mem C (e m).1)⟩ :=
    fun m ↦ Subtype.ext ((hidx (σ m)).symm.trans (congrArg C.get (hσ m)))
  let Q : ∀ m : Fin 4, GA.Walk ⟨w m, (hw_mem m).1⟩
      ⟨C.get (e m).1, hCA _ (List.get_mem C (e m).1)⟩ :=
    fun m ↦ (P (σ m)).copy rfl (hQ_end m)
  have hQ_path : ∀ m : Fin 4, (Q m).IsPath := fun m ↦ by
    rw [Walk.isPath_def, Walk.support_copy]; exact (hP₀ (emb (σ m))).support_nodup
  have hQ_disj : ∀ {m₁ m₂ : Fin 4}, m₁ ≠ m₂ → (Q m₁).support.Disjoint (Q m₂).support :=
    fun hne u h1 h2 ↦ by
      simp only [Q, Walk.support_copy] at h1 h2
      exact hP_disj (fun h ↦ hne (hσ_inj h)) h1 h2
  have hlt : ∀ {m₁ m₂ : Fin 4}, m₁ < m₂ → (e m₁).1 < (e m₂).1 := fun h ↦ e.strictMono h
  exact ⟨w 0, w 1, w 2, w 3, hw_mem 0, hw_mem 1, hw_mem 2, hw_mem 3,
    (e 0).1, (e 1).1, (e 2).1, (e 3).1, Q 0, Q 1, Q 2, Q 3,
    fun h ↦ absurd (hw_inj h) (by decide), fun h ↦ absurd (hw_inj h) (by decide),
    fun h ↦ absurd (hw_inj h) (by decide), fun h ↦ absurd (hw_inj h) (by decide),
    fun h ↦ absurd (hw_inj h) (by decide), fun h ↦ absurd (hw_inj h) (by decide),
    hAB_eq, hlt (by decide), hlt (by decide), hlt (by decide),
    hQ_path 0, hQ_path 1, hQ_path 2, hQ_path 3,
    hQ_disj (by decide), hQ_disj (by decide), hQ_disj (by decide),
    hQ_disj (by decide), hQ_disj (by decide), hQ_disj (by decide)⟩

/-- No two vertex-disjoint `G`-walks inside `B` can pair `w₁ ↔ w₃` and `w₂ ↔ w₄`. -/
private lemma fourSep_no_cross_in_B {G : SimpleGraph U} {C : List U}
    (hnc : G.NoCrossCycle C) {A B : Set U}
    {w₁ w₂ w₃ w₄ : U} (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B)
    (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B)
    (hAB_eq : A ∩ B = {w₁, w₂, w₃, w₄})
    {j₁ j₂ j₃ j₄ : Fin C.length} (h12 : j₁ < j₂) (h23 : j₂ < j₃) (h34 : j₃ < j₄)
    {hCA : ∀ u ∈ C, u ∈ A}
    (Q₁ : (G.induce A).Walk ⟨w₁, hw1.1⟩ ⟨C.get j₁, hCA _ (List.get_mem C j₁)⟩)
    (Q₂ : (G.induce A).Walk ⟨w₂, hw2.1⟩ ⟨C.get j₂, hCA _ (List.get_mem C j₂)⟩)
    (Q₃ : (G.induce A).Walk ⟨w₃, hw3.1⟩ ⟨C.get j₃, hCA _ (List.get_mem C j₃)⟩)
    (Q₄ : (G.induce A).Walk ⟨w₄, hw4.1⟩ ⟨C.get j₄, hCA _ (List.get_mem C j₄)⟩)
    (hd12 : Q₁.support.Disjoint Q₂.support) (hd14 : Q₁.support.Disjoint Q₄.support)
    (hd23 : Q₂.support.Disjoint Q₃.support) (hd34 : Q₃.support.Disjoint Q₄.support)
    (r₁ : G.Walk w₁ w₃) (r₂ : G.Walk w₂ w₄)
    (hr1B : ∀ u ∈ r₁.support, u ∈ B) (hr2B : ∀ u ∈ r₂.support, u ∈ B)
    (hr_disj : r₁.support.Disjoint r₂.support) : False := by
  let embA := (Embedding.induce (G := G) A).toHom
  let q₁ := Q₁.map embA
  let q₂ := Q₂.map embA
  let q₃ := Q₃.map embA
  let q₄ := Q₄.map embA
  have hmap_mem : ∀ {s t : A} (Q : (G.induce A).Walk s t) {u : U},
      u ∈ (Q.map embA).support → ∃ a ∈ Q.support, a.1 = u := fun Q u hu ↦ by
    have hm : u ∈ Q.support.map embA := Walk.support_map embA Q ▸ hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm; exact ⟨a, ha, rfl⟩
  have hQ_disj_map : ∀ {s₁ t₁ s₂ t₂ : A} (P₁ : (G.induce A).Walk s₁ t₁)
      (P₂ : (G.induce A).Walk s₂ t₂), P₁.support.Disjoint P₂.support →
      (P₁.map embA).support.Disjoint (P₂.map embA).support := fun P₁ P₂ hd u h1 h2 ↦ by
    obtain ⟨a, ha, rfl⟩ := hmap_mem P₁ h1; obtain ⟨b, hb, hab⟩ := hmap_mem P₂ h2
    exact hd ha (Subtype.ext hab ▸ hb)
  have hQ_nr : ∀ {s t : A} (Q : (G.induce A).Walk s t) {x y : U} (r : G.Walk x y),
      (∀ u ∈ r.support, u ∈ B) →
      (∀ a ∈ Q.support, a.1 ∈ ({w₁, w₂, w₃, w₄} : Set U) → a.1 ∉ r.support) →
      (Q.map embA).support.Disjoint r.support := by
    intro _ _ Q _ _ r hrB hno u huQ hur
    obtain ⟨a, ha, rfl⟩ := hmap_mem Q huQ; exact hno a ha (hAB_eq ▸ ⟨a.2, hrB a.1 hur⟩) hur
  have hQr2 : ∀ {s t : A} (Q : (G.induce A).Walk s t),
      Q.support.Disjoint Q₂.support → Q.support.Disjoint Q₄.support →
      (Q.map embA).support.Disjoint r₂.support := fun Q h2 h4 ↦
    hQ_nr Q r₂ hr2B fun a ha hS ↦ by
      rcases hS with h | h | h | h
      · exact h ▸ fun hm ↦ hr_disj r₁.start_mem_support hm
      · exact (h2 ha ((Subtype.ext h : a = ⟨w₂, hw2.1⟩) ▸ Q₂.start_mem_support)).elim
      · exact h ▸ fun hm ↦ hr_disj r₁.end_mem_support hm
      · exact (h4 ha ((Subtype.ext h : a = ⟨w₄, hw4.1⟩) ▸ Q₄.start_mem_support)).elim
  have hQr1 : ∀ {s t : A} (Q : (G.induce A).Walk s t),
      Q.support.Disjoint Q₁.support → Q.support.Disjoint Q₃.support →
      (Q.map embA).support.Disjoint r₁.support := fun Q h1 h3 ↦
    hQ_nr Q r₁ hr1B fun a ha hS ↦ by
      rcases hS with h | h | h | h
      · exact (h1 ha ((Subtype.ext h : a = ⟨w₁, hw1.1⟩) ▸ Q₁.start_mem_support)).elim
      · exact h ▸ fun hm ↦ hr_disj hm r₂.start_mem_support
      · exact (h3 ha ((Subtype.ext h : a = ⟨w₃, hw3.1⟩) ▸ Q₃.start_mem_support)).elim
      · exact h ▸ fun hm ↦ hr_disj hm r₂.end_mem_support
  refine noCross_contra_of_disjoint_walks hnc h12 h23 h34 rfl rfl rfl rfl
    ((q₁.reverse.append r₁).append q₃) ((q₂.reverse.append r₂).append q₄) fun u hu1 hu2 ↦ ?_
  have hsplit3 : ∀ {x y z t : U} (a : G.Walk y x) (b : G.Walk y z) (c : G.Walk z t),
      u ∈ ((a.reverse.append b).append c).support →
      u ∈ a.support ∨ u ∈ b.support ∨ u ∈ c.support := fun a b c hu ↦ by
    rcases (Walk.mem_support_append_iff _ _).mp hu with h12' | h3
    · rcases (Walk.mem_support_append_iff _ _).mp h12' with h1' | hr
      · exact .inl (List.mem_reverse.mp (Walk.support_reverse a ▸ h1'))
      · exact .inr (.inl hr)
    · exact .inr (.inr h3)
  rcases hsplit3 q₁ r₁ q₃ hu1 with h1 | h1 | h1 <;>
    rcases hsplit3 q₂ r₂ q₄ hu2 with h2 | h2 | h2
  · exact hQ_disj_map Q₁ Q₂ hd12 h1 h2
  · exact hQr2 Q₁ hd12 hd14 h1 h2
  · exact hQ_disj_map Q₁ Q₄ hd14 h1 h2
  · exact hQr1 Q₂ hd12.symm hd23 h2 h1
  · exact hr_disj h1 h2
  · exact hQr1 Q₄ hd14.symm hd34.symm h2 h1
  · exact hQ_disj_map Q₂ Q₃ hd23 h2 h1
  · exact hQr2 Q₃ hd23.symm hd34 h1 h2
  · exact hQ_disj_map Q₃ Q₄ hd34 h1 h2

/-- `G.induce (B \ A)` is connected and every vertex of `A ∩ B` has a neighbor in `B \ A`. -/
private lemma fourSep_interior_conn_and_attach [Finite U] {G : SimpleGraph U} {C : List U}
    (h4 : G.InternalFourConn C) {A B : Set U} (hsep : G.IsSeparation A B)
    (hCA : ∀ u ∈ C, u ∈ A) (hcard : (A ∩ B).encard = 4) (hBA_two : 2 ≤ (B \ A).encard)
    {w₁ w₂ w₃ w₄ : U} (h12 : w₁ ≠ w₂) (h14 : w₁ ≠ w₄) (h23 : w₂ ≠ w₃) (h34 : w₃ ≠ w₄)
    (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B) (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B)
    (hnoCrossB : ∀ (r₁ : G.Walk w₁ w₃) (r₂ : G.Walk w₂ w₄),
      (∀ u ∈ r₁.support, u ∈ B) → (∀ u ∈ r₂.support, u ∈ B) →
      r₁.support.Disjoint r₂.support → False) :
    (G.induce (B \ A)).Connected ∧
    (∀ w ∈ A ∩ B, ∃ v ∈ B \ A, G.Adj w v) ∧
    (∀ s t : U, s ∈ A ∩ B → t ∈ A ∩ B →
      ∃ r : G.Walk s t, ∀ u ∈ r.support, u = s ∨ u = t ∨ u ∈ B \ A) := by
  classical
  have hcomp_attach : ∀ (u : U) (hu : u ∈ B \ A),
      let Ku : Set U := {z : U | ∃ hz : z ∈ B \ A, (G.induce (B \ A)).Reachable ⟨u, hu⟩ ⟨z, hz⟩}
      ∀ w ∈ A ∩ B, ∃ z ∈ Ku, G.Adj w z := by
    intro u hu Ku w hw
    let N : Set U := {s : U | s ∈ A ∩ B ∧ ∃ z ∈ Ku, G.Adj z s}
    have hsepK : G.IsSeparation Kuᶜ (Ku ∪ N) := by
      refine ⟨by ext z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto,
        fun a ha b hb hadj ↦ ?_⟩
      have hbK : b ∈ Ku := hb.1.resolve_right fun hN ↦ hb.2 fun hK ↦ by
        obtain ⟨hbBA, -⟩ := hK; exact hbBA.2 hN.1.1
      obtain ⟨hbBA, hrb⟩ := hbK
      have haB : a ∈ B := by
        by_contra haB'
        exact hsep.2 ⟨(hsep.1.symm ▸ Set.mem_univ a).resolve_right haB', haB'⟩ hbBA hadj
      by_cases haA : a ∈ A
      · exact ha.2 (.inr ⟨⟨haA, haB⟩, b, ⟨hbBA, hrb⟩, hadj.symm⟩)
      · exact ha.1 ⟨⟨haB, haA⟩, hrb.trans
          (show (G.induce (B \ A)).Adj ⟨b, hbBA⟩ ⟨a, ⟨haB, haA⟩⟩ from hadj.symm).reachable⟩
    have hCK : ∀ z ∈ C, z ∈ Kuᶜ := fun z hzC ⟨hzBA, _⟩ ↦ hzBA.2 (hCA z hzC)
    have hKu_ne : ((Ku ∪ N) \ Kuᶜ).Nonempty :=
      ⟨u, .inl ⟨hu, .refl _⟩, fun h ↦ h ⟨hu, .refl _⟩⟩
    have hgt3 : ¬ (Kuᶜ ∩ (Ku ∪ N)).encard ≤ 3 := fun h3 ↦ by
      rw [h4 Kuᶜ (Ku ∪ N) hsepK hCK h3] at hKu_ne; exact Set.not_nonempty_empty hKu_ne
    have hKN : Kuᶜ ∩ (Ku ∪ N) = N := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun hN ↦ ⟨fun ⟨hzBA, _⟩ ↦ hzBA.2 hN.1.1, .inr hN⟩⟩
    rw [hKN] at hgt3
    have hN_card : (4 : ℕ∞) ≤ N.encard := by
      rw [← (Set.toFinite N).cast_ncard_eq] at hgt3 ⊢
      exact_mod_cast (show 3 < N.ncard by
        by_contra hle; exact hgt3 (by exact_mod_cast Nat.le_of_not_lt hle))
    have hN_eq : N = A ∩ B :=
      (Set.toFinite (A ∩ B)).eq_of_subset_of_encard_le' (fun _ h ↦ h.1) (hcard.symm ▸ hN_card)
    obtain ⟨-, z, hzK, hzw⟩ := hN_eq ▸ hw
    exact ⟨z, hzK, hzw.symm⟩
  have hBA_ne : (B \ A).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, Set.encard_empty] at hBA_two; exact absurd hBA_two (by decide)
  have hwalk_comp : ∀ {u₀ : ↑(B \ A)} {s t : U} {zs zt : ↑(B \ A)}
      (hs : G.Adj s zs.1) (ht : G.Adj t zt.1) (p : (G.induce (B \ A)).Walk zs zt)
      (hru : (G.induce (B \ A)).Reachable u₀ zs) (z : U),
      z ∈ (Walk.cons hs ((p.map (Embedding.induce (B \ A)).toHom).concat ht.symm)).support →
      z = s ∨ z = t ∨ ∃ hz : z ∈ B \ A, (G.induce (B \ A)).Reachable u₀ ⟨z, hz⟩ := by
    intro u₀ s t zs zt hs ht p hru z hz; classical
    rcases List.mem_cons.mp (Walk.support_cons hs _ ▸ hz) with rfl | hz
    · exact .inl rfl
    · rcases List.mem_append.mp (Walk.support_concat _ _ ▸ hz) with hz | hz
      · obtain ⟨a, ha, rfl⟩ :=
          List.mem_map.mp (Walk.support_map (Embedding.induce (B \ A)).toHom p ▸ hz)
        exact .inr (.inr ⟨a.2, hru.trans ⟨p.takeUntil a ha⟩⟩)
      · exact .inr (.inl (List.mem_singleton.mp hz))
  have hconn_BA : (G.induce (B \ A)).Connected := by
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, let ⟨u, hu⟩ := hBA_ne; ⟨⟨u, hu⟩⟩⟩
    by_contra hnr
    let Ku : Set U := {z : U | ∃ hz : z ∈ B \ A, (G.induce (B \ A)).Reachable u ⟨z, hz⟩}
    let Kv : Set U := {z : U | ∃ hz : z ∈ B \ A, (G.induce (B \ A)).Reachable v ⟨z, hz⟩}
    have hdisjK : Disjoint Ku Kv := Set.disjoint_left.mpr fun z ⟨hz1, hru⟩ ⟨hz2, hrv⟩ ↦
      hnr (hru.trans ((show (⟨z, hz1⟩ : ↑(B \ A)) = ⟨z, hz2⟩ from rfl) ▸ hrv.symm))
    obtain ⟨z1, ⟨hz1, hr1⟩, hw1z⟩ := hcomp_attach u.1 u.2 w₁ hw1
    obtain ⟨z3, ⟨hz3, hr3⟩, hw3z⟩ := hcomp_attach u.1 u.2 w₃ hw3
    obtain ⟨z2, ⟨hz2, hr2⟩, hw2z⟩ := hcomp_attach v.1 v.2 w₂ hw2
    obtain ⟨z4, ⟨hz4, hr4⟩, hw4z⟩ := hcomp_attach v.1 v.2 w₄ hw4
    obtain ⟨p13⟩ := hr1.symm.trans hr3; obtain ⟨p24⟩ := hr2.symm.trans hr4
    let r₁ : G.Walk w₁ w₃ :=
      .cons hw1z ((p13.map (Embedding.induce (B \ A)).toHom).concat hw3z.symm)
    let r₂ : G.Walk w₂ w₄ :=
      .cons hw2z ((p24.map (Embedding.induce (B \ A)).toHom).concat hw4z.symm)
    have hr1_mem := hwalk_comp hw1z hw3z p13 hr1
    have hr2_mem := hwalk_comp hw2z hw4z p24 hr2
    refine hnoCrossB r₁ r₂
      (fun z hz ↦ (hr1_mem z hz).elim (fun h ↦ h ▸ hw1.2) fun h ↦
        h.elim (fun h ↦ h ▸ hw3.2) fun ⟨hzBA, _⟩ ↦ hzBA.1)
      (fun z hz ↦ (hr2_mem z hz).elim (fun h ↦ h ▸ hw2.2) fun h ↦
        h.elim (fun h ↦ h ▸ hw4.2) fun ⟨hzBA, _⟩ ↦ hzBA.1)
      fun z hz1' hz2' ↦ ?_
    rcases hr1_mem z hz1' with rfl | rfl | hzK1 <;> rcases hr2_mem z hz2' with h | h | hzK2
    · exact h12 h
    · exact h14 h
    · exact hzK2.1.2 hw1.1
    · exact h23 h.symm
    · exact h34 h
    · exact hzK2.1.2 hw3.1
    · exact hzK1.1.2 (h ▸ hw2.1)
    · exact hzK1.1.2 (h ▸ hw4.1)
    · exact Set.disjoint_left.mp hdisjK hzK1 hzK2
  have hattach : ∀ w ∈ A ∩ B, ∃ v ∈ B \ A, G.Adj w v := fun w hw ↦ by
    obtain ⟨u, hu⟩ := hBA_ne
    obtain ⟨z, ⟨hzBA, -⟩, hwz⟩ := hcomp_attach u hu w hw
    exact ⟨z, hzBA, hwz⟩
  have hconnect : ∀ s t : U, s ∈ A ∩ B → t ∈ A ∩ B →
      ∃ r : G.Walk s t, ∀ u ∈ r.support, u = s ∨ u = t ∨ u ∈ B \ A := fun s t hs ht ↦ by
    obtain ⟨vs, hvs, hsv⟩ := hattach s hs
    obtain ⟨vt, hvt, htv⟩ := hattach t ht
    obtain ⟨p⟩ := hconn_BA.preconnected ⟨vs, hvs⟩ ⟨vt, hvt⟩
    refine ⟨.cons hsv ((p.map (Embedding.induce (B \ A)).toHom).concat htv.symm), fun z hz ↦ ?_⟩
    rcases hwalk_comp hsv htv p (.refl _) z hz with h | h | ⟨hzBA, _⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr hzBA)
  exact ⟨hconn_BA, hattach, hconnect⟩

/-- Parallel disjoint paths in `G[B]`: if `{a₁, a₂, b₁, b₂} = A ∩ B` cannot be crossed via
`a₁ ↔ b₂` and `b₁ ↔ a₂`, then there are vertex-disjoint `G`-walks `a₁ → a₂` and `b₁ → b₂` whose
interior vertices all lie in `B \ A`. -/
private lemma fourSep_parallel_paths_in_B [Finite U] {G : SimpleGraph U} {C : List U}
    (h4 : G.InternalFourConn C) {A B : Set U} (hsep : G.IsSeparation A B)
    (hCA : ∀ u ∈ C, u ∈ A) (hBA_two : 2 ≤ (B \ A).encard)
    {a₁ a₂ b₁ b₂ : U} (ha12 : a₁ ≠ a₂) (ha1b1 : a₁ ≠ b₁) (ha1b2 : a₁ ≠ b₂)
    (ha2b1 : a₂ ≠ b₁) (ha2b2 : a₂ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (hAB_eq : A ∩ B = {a₁, a₂, b₁, b₂})
    (hconnect : ∀ s t : U, s ∈ A ∩ B → t ∈ A ∩ B →
      ∃ r : G.Walk s t, ∀ u ∈ r.support, u = s ∨ u = t ∨ u ∈ B \ A)
    (hnoCross : ∀ (r₁ : G.Walk a₁ b₂) (r₂ : G.Walk b₁ a₂),
      (∀ u ∈ r₁.support, u ∈ B) → (∀ u ∈ r₂.support, u ∈ B) →
      r₁.support.Disjoint r₂.support → False) :
    ∃ (r₁ : G.Walk a₁ a₂) (r₂ : G.Walk b₁ b₂),
      r₁.support.Disjoint r₂.support ∧
      (∀ u ∈ r₁.support, u = a₁ ∨ u = a₂ ∨ u ∈ B \ A) ∧
      (∀ u ∈ r₂.support, u = b₁ ∨ u = b₂ ∨ u ∈ B \ A) := by
  classical
  have ha1 : a₁ ∈ A ∩ B := hAB_eq.symm ▸ by simp
  have ha2 : a₂ ∈ A ∩ B := hAB_eq.symm ▸ by simp
  have hb1 : b₁ ∈ A ∩ B := hAB_eq.symm ▸ by simp
  have hb2 : b₂ ∈ A ∩ B := hAB_eq.symm ▸ by simp
  let GB := G.induce B
  let X₀ : Set B := {⟨a₁, ha1.2⟩, ⟨b₁, hb1.2⟩}
  let Y₀ : Set B := {⟨a₂, ha2.2⟩, ⟨b₂, hb2.2⟩}
  obtain ⟨k, Sx, hpaths, hSx_fin, hSx_card, hSx_sep⟩ :=
    exists_disjointPaths_and_setSeparator_of_finite (H := GB)
      (Set.toFinite X₀) (Set.toFinite Y₀)
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hSx_sub : Sx.Subsingleton := by
      have hle : Sx.encard ≤ 1 := by
        rw [← hSx_fin.cast_ncard_eq, hSx_card]; exact_mod_cast (show k ≤ 1 by omega)
      exact Set.encard_le_one_iff_subsingleton.mp hle
    by_cases hSx_BA : ∃ z ∈ Sx, z.1 ∈ B \ A
    · obtain ⟨z, hzS, hzBA⟩ := hSx_BA
      have hSx_eq : Sx = {z} := Set.Subset.antisymm (fun w hw ↦ hSx_sub hw hzS)
        (Set.singleton_subset_iff.mpr hzS)
      have hv_ex : ∃ v ∈ B \ A, v ≠ z.1 := by
        by_contra hnone; push Not at hnone
        have hsub : B \ A ⊆ {z.1} := fun v hv ↦ hnone v hv
        exact absurd (hBA_two.trans ((Set.encard_le_encard hsub).trans
          (Set.encard_singleton z.1).le)) (by decide)
      obtain ⟨v, hvBA, hvz⟩ := hv_ex
      let D : Set U := (B \ A) \ {z.1}
      let Kv : Set U := {u : U | ∃ hu : u ∈ D, (G.induce D).Reachable ⟨v, ⟨hvBA, hvz⟩⟩ ⟨u, hu⟩}
      have hnot_both : ¬ ((∃ u ∈ Kv, G.Adj u a₁ ∨ G.Adj u b₁) ∧
          (∃ w ∈ Kv, G.Adj w a₂ ∨ G.Adj w b₂)) := by
        rintro ⟨⟨u, ⟨huD, hru⟩, hux⟩, ⟨w, ⟨hwD, hrw⟩, hwy⟩⟩
        obtain ⟨p⟩ := hru.symm.trans hrw
        let fDB : (G.induce D) →g GB := ⟨fun a ↦ ⟨a.1, a.2.1.1⟩, fun h ↦ h⟩
        let pB : GB.Walk ⟨u, huD.1.1⟩ ⟨w, hwD.1.1⟩ := p.map fDB
        have hpB_noz : ∀ a ∈ pB.support, a ≠ z := fun a ha haz ↦ by
          have hm : a ∈ p.support.map fDB := Walk.support_map fDB p ▸ ha
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
          exact x.2.2 (congrArg Subtype.val haz)
        have hstep : ∀ {x y : B} (hxX : x ∈ X₀) (hyY : y ∈ Y₀),
            GB.Adj x ⟨u, huD.1.1⟩ → GB.Adj ⟨w, hwD.1.1⟩ y → False := fun hxX hyY h1 h2 ↦ by
          obtain ⟨q, hq, hqS⟩ := hSx_sep _ hxX _ hyY (.cons h1 (pB.concat h2))
          have hqz : q.1 = z.1 := congrArg Subtype.val (Set.mem_singleton_iff.mp (hSx_eq ▸ hqS))
          simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false] at hq
          rcases hq with rfl | hq | rfl
          · rcases hxX with rfl | rfl
            · exact hzBA.2 (hqz ▸ ha1.1)
            · exact hzBA.2 (hqz ▸ hb1.1)
          · exact hpB_noz q hq (Subtype.ext hqz)
          · rcases hyY with rfl | rfl
            · exact hzBA.2 (hqz ▸ ha2.1)
            · exact hzBA.2 (hqz ▸ hb2.1)
        rcases hux with h1 | h1 <;> rcases hwy with h2 | h2 <;>
          first | exact hstep (.inl rfl) (.inl rfl) h1.symm h2
                | exact hstep (.inl rfl) (.inr rfl) h1.symm h2
                | exact hstep (.inr rfl) (.inl rfl) h1.symm h2
                | exact hstep (.inr rfl) (.inr rfl) h1.symm h2
      have hN_sub : (∀ u ∈ Kv, ∀ s : U, G.Adj u s → s ∉ Kv → s ∈ ({z.1, a₁, b₁} : Set U)) ∨
          (∀ u ∈ Kv, ∀ s : U, G.Adj u s → s ∉ Kv → s ∈ ({z.1, a₂, b₂} : Set U)) := by
        have hnbr : ∀ u ∈ Kv, ∀ s : U, G.Adj u s → s ∉ Kv →
            s = z.1 ∨ s = a₁ ∨ s = b₁ ∨ s = a₂ ∨ s = b₂ := by
          intro u ⟨huD, hru⟩ s hus hsK
          have hsB : s ∈ B := by
            by_contra hsB'
            exact hsep.2 ⟨(hsep.1.symm ▸ Set.mem_univ s).resolve_right hsB', hsB'⟩ huD.1 hus.symm
          by_cases hsA : s ∈ A
          · rcases (show s ∈ ({a₁, a₂, b₁, b₂} : Set U) from hAB_eq ▸ ⟨hsA, hsB⟩) with
              rfl | rfl | rfl | rfl <;> tauto
          · by_cases hsz : s = z.1
            · exact .inl hsz
            · exact (hsK ⟨⟨⟨hsB, hsA⟩, hsz⟩, hru.trans
                (show (G.induce D).Adj ⟨u, huD⟩ ⟨s, ⟨⟨hsB, hsA⟩, hsz⟩⟩ from hus).reachable⟩).elim
        by_cases h1 : ∃ u ∈ Kv, G.Adj u a₁ ∨ G.Adj u b₁
        · left; intro u hu s hus hsK
          rcases hnbr u hu s hus hsK with rfl | rfl | rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
          · exact (hnot_both ⟨h1, ⟨u, hu, .inl hus⟩⟩).elim
          · exact (hnot_both ⟨h1, ⟨u, hu, .inr hus⟩⟩).elim
        · right; intro u hu s hus hsK
          rcases hnbr u hu s hus hsK with rfl | rfl | rfl | rfl | rfl
          · exact .inl rfl
          · exact (h1 ⟨u, hu, .inl hus⟩).elim
          · exact (h1 ⟨u, hu, .inr hus⟩).elim
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
      have hcontra_S : ∀ x₁ x₂ : U, x₁ ∈ A → x₂ ∈ A →
          (∀ u ∈ Kv, ∀ s : U, G.Adj u s → s ∉ Kv → s ∈ ({z.1, x₁, x₂} : Set U)) → False := by
        intro x₁ x₂ hx₁ hx₂ hbd
        let S₀ : Set U := {z.1, x₁, x₂}
        have hdisjS : ∀ u ∈ Kv, u ∉ S₀ := fun u ⟨huD, _⟩ h ↦
          h.elim huD.2 fun h' ↦ h'.elim (fun h ↦ huD.1.2 (h ▸ hx₁)) (fun h ↦ huD.1.2 (h ▸ hx₂))
        have hsepK : G.IsSeparation Kvᶜ (Kv ∪ S₀) :=
          ⟨by ext s; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto,
           fun x hx y hy hxy ↦
            hx.2 (.inr (hbd y (hy.1.resolve_right fun hyS ↦ hy.2 fun hyK ↦ hdisjS y hyK hyS)
              x hxy.symm hx.1))⟩
        have hS₀ : S₀.encard ≤ 3 := calc S₀.encard
            ≤ ({x₁, x₂} : Set U).encard + 1 := Set.encard_insert_le _ _
          _ ≤ (({x₂} : Set U).encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
          _ = 3 := by simp; norm_num
        have hCK : ∀ u ∈ C, u ∈ Kvᶜ := fun u huC ⟨huD, _⟩ ↦ huD.1.2 (hCA u huC)
        have hsubK : Kvᶜ ∩ (Kv ∪ S₀) ⊆ S₀ := fun _ ⟨h1, h2⟩ ↦ h2.resolve_left h1
        have hemp := h4 Kvᶜ (Kv ∪ S₀) hsepK hCK ((Set.encard_le_encard hsubK).trans hS₀)
        have hv_in : v ∈ (Kv ∪ S₀) \ Kvᶜ :=
          ⟨.inl ⟨⟨hvBA, hvz⟩, .refl _⟩, fun h ↦ h ⟨⟨hvBA, hvz⟩, .refl _⟩⟩
        rw [hemp] at hv_in; exact hv_in.elim
      exact hN_sub.elim (hcontra_S a₁ b₁ ha1.1 hb1.1) (hcontra_S a₂ b₂ ha2.1 hb2.1)
    · push Not at hSx_BA
      have hpick : ∀ {x y : B}, x.1 ≠ y.1 → ∃ q : B, q ∈ ({x, y} : Set B) ∧ q ∉ Sx := fun hne ↦
        if h1 : _ ∈ Sx then ⟨_, .inr rfl, fun h2 ↦ hne (congrArg Subtype.val (hSx_sub h1 h2))⟩
        else ⟨_, .inl rfl, h1⟩
      obtain ⟨x, hxX, hxS⟩ := hpick (x := ⟨a₁, ha1.2⟩) (y := ⟨b₁, hb1.2⟩) ha1b1
      obtain ⟨y, hyY, hyS⟩ := hpick (x := ⟨a₂, ha2.2⟩) (y := ⟨b₂, hb2.2⟩) ha2b2
      have hxAB : x.1 ∈ A ∩ B := hxX.elim (fun h ↦ h ▸ ha1) (fun h ↦ h ▸ hb1)
      have hyAB : y.1 ∈ A ∩ B := hyY.elim (fun h ↦ h ▸ ha2) (fun h ↦ h ▸ hb2)
      obtain ⟨r, hr⟩ := hconnect x.1 y.1 hxAB hyAB
      let rB : GB.Walk x y := r.induce B fun u hu ↦
        (hr u hu).elim (fun h ↦ h ▸ x.2) fun h ↦ h.elim (fun h ↦ h ▸ y.2) fun hBA ↦ hBA.1
      obtain ⟨q, hq, hqS⟩ := hSx_sep x hxX y hyY rB
      have hqm : q.1 ∈ r.support := by
        have hm : q.1 ∈ rB.support.map Subtype.val := List.mem_map.mpr ⟨q, hq, rfl⟩
        simpa [rB] using hm
      rcases hr q.1 hqm with hqx | hqy | hqBA
      · exact hxS (Subtype.ext hqx ▸ hqS)
      · exact hyS (Subtype.ext hqy ▸ hqS)
      · exact hSx_BA q hqS hqBA
  obtain ⟨s₀, t₀, P₀, hs₀, ht₀, -, hint₀, hdisj₀⟩ := hpaths
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have hdj : (P₀ i0).support.Disjoint (P₀ i1).support := hdisj₀ hi01
  have hsne : s₀ i0 ≠ s₀ i1 := fun h ↦
    hdj (P₀ i0).start_mem_support (by rw [h]; exact (P₀ i1).start_mem_support)
  have htne : t₀ i0 ≠ t₀ i1 := fun h ↦
    hdj (P₀ i0).end_mem_support (by rw [h]; exact (P₀ i1).end_mem_support)
  have hmap_int : ∀ (i : Fin k) (u : U),
      u ∈ ((P₀ i).map (Embedding.induce B).toHom).support →
      u = (s₀ i).1 ∨ u = (t₀ i).1 ∨ u ∈ B \ A := fun i u hu ↦ by
    have hm : u ∈ (P₀ i).support.map (Embedding.induce B).toHom :=
      Walk.support_map (Embedding.induce B).toHom (P₀ i) ▸ hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    by_cases hvs : v = s₀ i
    · exact .inl (congrArg Subtype.val hvs)
    · by_cases hvt : v = t₀ i
      · exact .inr (.inl (congrArg Subtype.val hvt))
      · obtain ⟨hnX, hnY⟩ := hint₀ i v hv hvs hvt
        refine .inr (.inr ⟨v.2, fun hvA ↦ ?_⟩)
        have hvAB : v.1 ∈ ({a₁, a₂, b₁, b₂} : Set U) := hAB_eq ▸ ⟨hvA, v.2⟩
        rcases hvAB with h | h | h | h
        · exact hnX (.inl (Subtype.ext h))
        · exact hnY (.inl (Subtype.ext h))
        · exact hnX (.inr (Subtype.ext h))
        · exact hnY (.inr (Subtype.ext h))
  have hmap_disj : ((P₀ i0).map (Embedding.induce B).toHom).support.Disjoint
      ((P₀ i1).map (Embedding.induce B).toHom).support := fun u h1 h2 ↦ by
    obtain ⟨x, hx, rfl⟩ :=
      List.mem_map.mp (Walk.support_map (Embedding.induce B).toHom (P₀ i0) ▸ h1)
    obtain ⟨y, hy, hxy⟩ :=
      List.mem_map.mp (Walk.support_map (Embedding.induce B).toHom (P₀ i1) ▸ h2)
    exact hdj hx (Subtype.ext hxy ▸ hy)
  have hmk : ∀ (i j : Fin k) (hsi : s₀ i = ⟨a₁, ha1.2⟩) (hti : t₀ i = ⟨a₂, ha2.2⟩)
      (hsj : s₀ j = ⟨b₁, hb1.2⟩) (htj : t₀ j = ⟨b₂, hb2.2⟩),
      ((P₀ i).map (Embedding.induce B).toHom).support.Disjoint
        ((P₀ j).map (Embedding.induce B).toHom).support →
      ∃ (r₁ : G.Walk a₁ a₂) (r₂ : G.Walk b₁ b₂), r₁.support.Disjoint r₂.support ∧
        (∀ u ∈ r₁.support, u = a₁ ∨ u = a₂ ∨ u ∈ B \ A) ∧
        (∀ u ∈ r₂.support, u = b₁ ∨ u = b₂ ∨ u ∈ B \ A) := fun i j hsi hti hsj htj hd ↦
    ⟨((P₀ i).map (Embedding.induce B).toHom).copy (congrArg Subtype.val hsi)
        (congrArg Subtype.val hti),
     ((P₀ j).map (Embedding.induce B).toHom).copy (congrArg Subtype.val hsj)
        (congrArg Subtype.val htj),
     fun u h1 h2 ↦ hd (Walk.support_copy _ _ _ ▸ h1) (Walk.support_copy _ _ _ ▸ h2),
     fun u hu ↦ by simpa [hsi, hti] using hmap_int i u (Walk.support_copy _ _ _ ▸ hu),
     fun u hu ↦ by simpa [hsj, htj] using hmap_int j u (Walk.support_copy _ _ _ ▸ hu)⟩
  have hkill : ∀ (i j : Fin k) (hsi : s₀ i = ⟨a₁, ha1.2⟩) (hti : t₀ i = ⟨b₂, hb2.2⟩)
      (hsj : s₀ j = ⟨b₁, hb1.2⟩) (htj : t₀ j = ⟨a₂, ha2.2⟩),
      ((P₀ i).map (Embedding.induce B).toHom).support.Disjoint
        ((P₀ j).map (Embedding.induce B).toHom).support → False := fun i j hsi hti hsj htj hd ↦
    hnoCross (((P₀ i).map (Embedding.induce B).toHom).copy (congrArg Subtype.val hsi)
        (congrArg Subtype.val hti))
      (((P₀ j).map (Embedding.induce B).toHom).copy (congrArg Subtype.val hsj)
        (congrArg Subtype.val htj))
      (fun u hu ↦ by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp
          (Walk.support_map (Embedding.induce B).toHom (P₀ i) ▸ Walk.support_copy _ _ _ ▸ hu)
        exact x.2)
      (fun u hu ↦ by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp
          (Walk.support_map (Embedding.induce B).toHom (P₀ j) ▸ Walk.support_copy _ _ _ ▸ hu)
        exact x.2)
      (fun u h1 h2 ↦ hd (Walk.support_copy _ _ _ ▸ h1) (Walk.support_copy _ _ _ ▸ h2))
  rcases (show s₀ i0 = ⟨a₁, ha1.2⟩ ∨ s₀ i0 = ⟨b₁, hb1.2⟩ from hs₀ i0) with hs0 | hs0 <;>
    rcases (show s₀ i1 = ⟨a₁, ha1.2⟩ ∨ s₀ i1 = ⟨b₁, hb1.2⟩ from hs₀ i1) with hs1 | hs1 <;>
    rcases (show t₀ i0 = ⟨a₂, ha2.2⟩ ∨ t₀ i0 = ⟨b₂, hb2.2⟩ from ht₀ i0) with ht0 | ht0 <;>
    rcases (show t₀ i1 = ⟨a₂, ha2.2⟩ ∨ t₀ i1 = ⟨b₂, hb2.2⟩ from ht₀ i1) with ht1 | ht1
  all_goals first
    | exact (hsne (hs0.trans hs1.symm)).elim | exact (htne (ht0.trans ht1.symm)).elim
    | exact hmk i0 i1 hs0 ht0 hs1 ht1 hmap_disj
    | exact hmk i1 i0 hs1 ht1 hs0 ht0 hmap_disj.symm
    | exact (hkill i0 i1 hs0 ht0 hs1 ht1 hmap_disj).elim
    | exact (hkill i1 i0 hs1 ht1 hs0 ht0 hmap_disj.symm).elim

/-- Split a walk at the first vertex satisfying a predicate `P`. -/
private lemma walk_first_hit {V : Type*} {H : SimpleGraph V} (P : V → Prop)
    {a b : V} (p : H.Walk a b) (hex : ∃ z ∈ p.support, P z) :
    ∃ (s : V) (pre : H.Walk a s) (rem : H.Walk s b),
      P s ∧ p = pre.append rem ∧ (∀ z ∈ pre.support, z ≠ s → ¬ P z) ∧
      (∀ z ∈ pre.support.dropLast, ¬ P z) := by
  classical
  induction p with
  | nil =>
    obtain ⟨z, hz, hPz⟩ := hex
    rw [Walk.support_nil, List.mem_singleton] at hz; subst hz
    exact ⟨_, .nil, .nil, hPz, rfl, fun w hw hne ↦
      (hne (List.mem_singleton.mp (Walk.support_nil (G := H) ▸ hw))).elim, by simp⟩
  | @cons x y z hxy r ih =>
    by_cases hPx : P x
    · exact ⟨x, .nil, .cons hxy r, hPx, rfl, fun w hw hne ↦
        (hne (List.mem_singleton.mp (Walk.support_nil (G := H) ▸ hw))).elim, by simp⟩
    · obtain ⟨s, pre, rem, hPs, hr, hpre, hdrop⟩ := ih (let ⟨w, hw, hPw⟩ := hex
        (List.mem_cons.mp hw).elim (fun h ↦ (hPx (h ▸ hPw)).elim) (fun hwr ↦ ⟨w, hwr, hPw⟩))
      refine ⟨s, .cons hxy pre, rem, hPs, by rw [hr]; rfl, fun w hw hne ↦
        (List.mem_cons.mp hw).elim (fun h ↦ h ▸ hPx) (fun hwp ↦ hpre w hwp hne), fun w hw ↦ ?_⟩
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil pre),
        List.mem_cons] at hw
      exact hw.elim (fun h ↦ h ▸ hPx) (hdrop w)

/-- Uniqueness of splitting a `Nodup` list at a given element `s`. -/
private lemma nodup_split_unique {α : Type*} {l l₁ l₂ r₁ r₂ : List α} {s : α}
    (hnd : l.Nodup) (h1 : l = l₁ ++ s :: l₂) (h2 : l = r₁ ++ s :: r₂) :
    l₁ = r₁ ∧ l₂ = r₂ := by
  have heq : l₁ ++ s :: l₂ = r₁ ++ s :: r₂ := h1.symm.trans h2
  have hnot : ∀ {a b : List α}, l = a ++ s :: b → s ∉ a := fun ha h ↦ by
    rw [ha, List.nodup_append] at hnd; exact hnd.2.2 s h s (by simp) rfl
  have hlt_contra : ∀ {a₁ a₂ b₁ b₂ : List α}, a₁ ++ s :: a₂ = b₁ ++ s :: b₂ → s ∉ b₁ →
      a₁.length < b₁.length → False := by
    intro a₁ a₂ b₁ b₂ hab hsb hlt
    have hget : (a₁ ++ s :: a₂)[a₁.length]'(by simp) =
        (b₁ ++ s :: b₂)[a₁.length]'(by rw [← hab]; simp) := by simp [hab]
    have hL : (a₁ ++ s :: a₂)[a₁.length]'(by simp) = s := by
      rw [List.getElem_append_right (le_refl _)]; simp
    rw [hL, List.getElem_append_left hlt] at hget
    exact hsb (hget ▸ List.getElem_mem _)
  have hlen : l₁.length = r₁.length := by
    by_contra hne
    exact (lt_or_gt_of_ne hne).elim (hlt_contra heq (hnot h2)) (hlt_contra heq.symm (hnot h1))
  obtain ⟨hL, hR⟩ := List.append_inj heq hlen
  exact ⟨hL, (List.cons.inj hR).2⟩

/-- For `p = pre.append rem`, `p.support = pre.support.dropLast ++ s :: rem.support.tail`. -/
private lemma walk_support_append_split {V : Type*} {H : SimpleGraph V} {a s b : V}
    (pre : H.Walk a s) (rem : H.Walk s b) :
    (pre.append rem).support = pre.support.dropLast ++ s :: rem.support.tail := by
  have hrt : ∀ {x : V} (q : H.Walk x b), q.support = x :: q.support.tail := fun q ↦ by
    cases q <;> rfl
  induction pre with
  | nil =>
    rw [Walk.nil_append, Walk.support_nil, List.dropLast_singleton,
      List.nil_append, ← hrt rem]
  | @cons x y z hxy r ih =>
    rw [Walk.cons_append, Walk.support_cons, Walk.support_cons,
      List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r), List.cons_append, ih]

/-- Side A with a 4-wheel on `Option A` (reducible helper definition). -/
private abbrev fourWheelGraph (G : SimpleGraph U) (A : Set U) (w₁ w₂ w₃ w₄ : U) :
    SimpleGraph (Option A) :=
  SimpleGraph.fromRel fun a b ↦ match a, b with
    | some x, some y => G.Adj x.1 y.1 ∨ (x.1 = w₁ ∧ y.1 = w₂) ∨ (x.1 = w₂ ∧ y.1 = w₃) ∨
        (x.1 = w₃ ∧ y.1 = w₄) ∨ (x.1 = w₄ ∧ y.1 = w₁)
    | none, some y => y.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
    | some x, none => x.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
    | none, none => False

/-- Side A with a 4-wheel on `Option A` preserves `NoCrossCycle`. -/
private lemma fourSep_sideA_noCross [Finite U] {G : SimpleGraph U} {C : List U}
    (hnc : G.NoCrossCycle C) (h4 : G.InternalFourConn C) {A B : Set U}
    (hsep : G.IsSeparation A B) (hCA : ∀ u ∈ C, u ∈ A) (hcard : (A ∩ B).encard = 4)
    (hBA_two : 2 ≤ (B \ A).encard)
    {w₁ w₂ w₃ w₄ : U} (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄) (hAB_eq : A ∩ B = {w₁, w₂, w₃, w₄})
    (hconnect : ∀ s t : U, s ∈ A ∩ B → t ∈ A ∩ B →
      ∃ r : G.Walk s t, ∀ u ∈ r.support, u = s ∨ u = t ∨ u ∈ B \ A)
    (hnoCrossB : ∀ (r₁ : G.Walk w₁ w₃) (r₂ : G.Walk w₂ w₄),
      (∀ u ∈ r₁.support, u ∈ B) → (∀ u ∈ r₂.support, u ∈ B) →
      r₁.support.Disjoint r₂.support → False) :
    (fourWheelGraph G A w₁ w₂ w₃ w₄).NoCrossCycle (C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA) := by
  classical
  let G_A : SimpleGraph (Option A) := fourWheelGraph G A w₁ w₂ w₃ w₄
  let C_A : List (Option A) := C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA
  have hCA_len : C_A.length = C.length := List.length_pmap
  have hCA_get : ∀ i : Fin C_A.length,
      C_A.get i = some ⟨C.get ⟨i.1, hCA_len ▸ i.2⟩, hCA _ (List.get_mem C _)⟩ := fun i ↦ by
    dsimp only [C_A]; simp only [List.get_eq_getElem, List.getElem_pmap]
  let P_W : Option A → Prop := fun z ↦
    z = none ∨ ∃ a : A, z = some a ∧ a.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
  have hedge_old : ∀ x y : Option A, G_A.Adj x y → (¬ P_W x ∨ ¬ P_W y) →
      ∃ (a b : A), x = some a ∧ y = some b ∧ G.Adj a.1 b.1 := by
    intro x y hxy hnot
    cases x with
    | none => cases y with
      | none => exact (hxy.1 rfl).elim
      | some b => exact (hnot.elim (fun h ↦ h (.inl rfl))
          (fun h ↦ h (.inr ⟨b, rfl, hxy.2.elim id id⟩))).elim
    | some a => cases y with
      | none => exact (hnot.elim (fun h ↦ h (.inr ⟨a, rfl, hxy.2.elim id id⟩))
          (fun h ↦ h (.inl rfl))).elim
      | some b =>
        refine ⟨a, b, rfl, rfl, ?_⟩
        rcases hxy.2 with (h | hrim) | (h | hrim)
        · exact h
        · rcases hrim with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact (hnot.elim (fun h ↦ h (.inr ⟨a, rfl, by simp⟩))
              (fun h ↦ h (.inr ⟨b, rfl, by simp⟩))).elim
        · exact h.symm
        · rcases hrim with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact (hnot.elim (fun h ↦ h (.inr ⟨a, rfl, by simp⟩))
              (fun h ↦ h (.inr ⟨b, rfl, by simp⟩))).elim
  have hlift_path_pre : ∀ {x t : Option A} (w : G_A.Walk x t), w.IsPath →
      (∀ z ∈ w.support, z ≠ t → ¬ P_W z) → ∀ (ax : A), x = some ax →
      ∃ (at_ : A) (ht : t = some at_) (q : G.Walk ax.1 at_.1),
        ∀ u ∈ q.support, ∃ z : A, some z ∈ w.support ∧ z.1 = u := by
    intro x t w
    induction w with
    | nil =>
      intro _ _ ax hx; subst hx
      exact ⟨ax, rfl, .nil, fun u hu ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hu; exact ⟨ax, by simp, hu.symm⟩⟩
    | @cons x₁ y₁ z₁ hxy₁ r₁ ih =>
      intro hpath hno₁ ax hx₁; subst hx₁
      have hxz : some ax ≠ z₁ := fun h ↦ by
        have hnd := hpath.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (h ▸ r₁.end_mem_support)
      obtain ⟨a', b, ha', hy', hab⟩ :=
        hedge_old (some ax) y₁ hxy₁ (.inl (hno₁ (some ax) (by simp) hxz))
      subst hy'; have hax' : ax = a' := Option.some.inj ha'; subst hax'
      obtain ⟨at_, ht, q, hq⟩ := ih hpath.of_cons (fun u hu hne ↦
        hno₁ u (List.mem_cons_of_mem _ hu) hne) b rfl
      refine ⟨at_, ht, .cons hab q, fun u hu ↦ (List.mem_cons.mp hu).elim
        (fun h ↦ ⟨ax, by simp, h.symm⟩) fun huq ↦
          let ⟨z, hz, hzu⟩ := hq u huq; ⟨z, List.mem_cons_of_mem _ hz, hzu⟩⟩
  have hdiag_no_rim : ∀ a b : U,
      ((a = w₁ ∧ b = w₃) ∨ (a = w₃ ∧ b = w₁) ∨ (a = w₂ ∧ b = w₄) ∨ (a = w₄ ∧ b = w₂)) →
      ¬ ((a = w₁ ∧ b = w₂) ∨ (a = w₂ ∧ b = w₃) ∨ (a = w₃ ∧ b = w₄) ∨ (a = w₄ ∧ b = w₁)) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm,
        h34, h34.symm]
  have hsplit_path : ∀ {a b : A} (p : G_A.Walk (some a) (some b)), p.IsPath →
      (∃ s t : Option A, s(s, t) ∈ p.edges ∧
        ¬ ∃ (x y : A), s = some x ∧ t = some y ∧ G.Adj x.1 y.1) →
      ∃ (s₁ s₂ : A) (q₁ : G.Walk a.1 s₁.1) (q₂ : G.Walk s₂.1 b.1),
        s₁.1 ∈ ({w₁, w₂, w₃, w₄} : Set U) ∧ s₂.1 ∈ ({w₁, w₂, w₃, w₄} : Set U) ∧
        s₁ ≠ s₂ ∧ some s₁ ∈ p.support ∧ some s₂ ∈ p.support ∧
        (∀ u ∈ q₁.support, ∃ z : A, some z ∈ p.support ∧ z.1 = u) ∧
        (∀ u ∈ q₂.support, ∃ z : A, some z ∈ p.support ∧ z.1 = u) ∧
        (none ∉ p.support →
          ((s₁.1 = w₁ ∧ s₂.1 = w₃) ∨ (s₁.1 = w₃ ∧ s₂.1 = w₁) ∨
           (s₁.1 = w₂ ∧ s₂.1 = w₄) ∨ (s₁.1 = w₄ ∧ s₂.1 = w₂)) →
          ∃ z : A, some z ∈ p.support ∧ z ≠ s₁ ∧ z ≠ s₂ ∧
            z.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)) := by
    intro a b p hp ⟨e1, e2, he, hnew⟩
    have heP : P_W e1 ∧ P_W e2 := by
      constructor <;> (by_contra hnot; exact hnew (hedge_old e1 e2 (p.adj_of_mem_edges he) (by
        first | exact .inl hnot | exact .inr hnot)))
    obtain ⟨v₁, pre, rem, hPv₁, hpeq, hpre, -⟩ :=
      walk_first_hit P_W p ⟨e1, p.fst_mem_support_of_mem_edges he, heP.1⟩
    have hpre_sub : ∀ {x y z : Option A} (u : G_A.Walk x y) (v : G_A.Walk y z)
        (w : G_A.Walk x z), w.IsPath → w = u.append v → u.IsPath := by
      intro x y z u v w hw heq
      rw [Walk.isPath_def]; have hnd := hw.support_nodup
      rw [heq, walk_support_append_split] at hnd
      have hsub : u.support = u.support.dropLast ++ [y] := by simp
      rw [hsub]; exact hnd.sublist (List.Sublist.append (List.Sublist.refl _)
        (List.Sublist.cons_cons _ (List.nil_sublist _)))
    obtain ⟨s₁, rfl, q₁, hq₁⟩ := hlift_path_pre pre (hpre_sub pre rem p hp hpeq) hpre a rfl
    have hPW_S : ∀ z : A, P_W (some z) → z.1 ∈ ({w₁, w₂, w₃, w₄} : Set U) := fun z hP ↦
      hP.elim (fun h ↦ by cases h) fun ⟨_, hx, hxS⟩ ↦ Option.some.inj hx ▸ hxS
    obtain ⟨v₂, preR, remR, hPv₂, hpreq, hpreR, -⟩ := walk_first_hit P_W p.reverse
      ⟨e1, by rw [Walk.support_reverse, List.mem_reverse]; exact p.fst_mem_support_of_mem_edges he,
        heP.1⟩
    obtain ⟨s₂, rfl, q₂R, hq₂R⟩ :=
      hlift_path_pre preR (hpre_sub preR remR p.reverse hp.reverse hpreq) hpreR b rfl
    have hs1_mem : some s₁ ∈ p.support := by
      rw [hpeq]; exact (Walk.mem_support_append_iff _ _).mpr (.inl pre.end_mem_support)
    have hs2_mem : some s₂ ∈ p.support := by
      have : some s₂ ∈ p.reverse.support := by
        rw [hpreq]; exact (Walk.mem_support_append_iff _ _).mpr (.inl preR.end_mem_support)
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have hne12 : s₁ ≠ s₂ := by
      intro heq; subst heq
      have hsp1 : p.support = pre.support.dropLast ++ some s₁ :: rem.support.tail := by
        rw [hpeq]; exact walk_support_append_split pre rem
      have hsp2 : p.support =
          remR.support.tail.reverse ++ some s₁ :: preR.support.dropLast.reverse := by
        have hr : p.reverse.support = preR.support.dropLast ++ some s₁ :: remR.support.tail := by
          rw [hpreq]; exact walk_support_append_split preR remR
        have hrev := congrArg List.reverse hr
        rw [Walk.support_reverse, List.reverse_reverse, List.reverse_append, List.reverse_cons,
          List.append_assoc, List.singleton_append] at hrev
        exact hrev
      obtain ⟨-, hR⟩ := nodup_split_unique hp.support_nodup hsp1 hsp2
      have hall : ∀ z ∈ p.support, z ≠ some s₁ → ¬ P_W z := fun z hz hnz ↦ by
        rw [hsp1, List.mem_append, List.mem_cons] at hz
        rcases hz with hzL | rfl | hzR
        · exact hpre z (List.dropLast_subset _ hzL) hnz
        · exact (hnz rfl).elim
        · rw [hR, List.mem_reverse] at hzR
          exact hpreR z (List.dropLast_subset _ hzR) hnz
      have he1_eq : e1 = some s₁ := by
        by_contra hne; exact hall e1 (p.fst_mem_support_of_mem_edges he) hne heP.1
      have he2_eq : e2 = some s₁ := by
        by_contra hne; exact hall e2 (p.snd_mem_support_of_mem_edges he) hne heP.2
      exact G_A.ne_of_adj (p.adj_of_mem_edges he) (he1_eq.trans he2_eq.symm)
    refine ⟨s₁, s₂, q₁, q₂R.reverse, hPW_S s₁ hPv₁, hPW_S s₂ hPv₂, hne12, hs1_mem, hs2_mem,
      fun u hu ↦ let ⟨z, hz, hzu⟩ := hq₁ u hu
        ⟨z, hpeq ▸ (Walk.mem_support_append_iff _ _).mpr (.inl hz), hzu⟩,
      fun u hu ↦ let ⟨z, hz, hzu⟩ := hq₂R u (by rwa [Walk.support_reverse, List.mem_reverse] at hu)
        ⟨z, by
          have h' : some z ∈ p.reverse.support :=
            hpreq ▸ (Walk.mem_support_append_iff _ _).mpr (.inl hz)
          rwa [Walk.support_reverse, List.mem_reverse] at h', hzu⟩,
      fun hnoNone hdiag ↦ ?_⟩
    cases e1 with
    | none => exact (hnoNone (p.fst_mem_support_of_mem_edges he)).elim
    | some x =>
      cases e2 with
      | none => exact (hnoNone (p.snd_mem_support_of_mem_edges he)).elim
      | some y =>
        by_cases hxs : x = s₁ ∨ x = s₂
        · by_cases hys : y = s₁ ∨ y = s₂
          · exfalso
            have hxy_ne : x ≠ y := fun h ↦
              G_A.ne_of_adj (p.adj_of_mem_edges he) (congrArg Option.some h)
            have hrim : ((x.1 = w₁ ∧ y.1 = w₂) ∨ (x.1 = w₂ ∧ y.1 = w₃) ∨
                (x.1 = w₃ ∧ y.1 = w₄) ∨ (x.1 = w₄ ∧ y.1 = w₁)) ∨
                ((y.1 = w₁ ∧ x.1 = w₂) ∨ (y.1 = w₂ ∧ x.1 = w₃) ∨
                (y.1 = w₃ ∧ x.1 = w₄) ∨ (y.1 = w₄ ∧ x.1 = w₁)) := by
              rcases (p.adj_of_mem_edges he).2 with (h | h) | (h | h)
              · exact (hnew ⟨x, y, rfl, rfl, h⟩).elim
              · exact .inl h
              · exact (hnew ⟨x, y, rfl, rfl, h.symm⟩).elim
              · exact .inr h
            have hdiag_sym : ∀ {u v : U},
                ((u = w₁ ∧ v = w₃) ∨ (u = w₃ ∧ v = w₁) ∨
                 (u = w₂ ∧ v = w₄) ∨ (u = w₄ ∧ v = w₂)) →
                ((v = w₁ ∧ u = w₃) ∨ (v = w₃ ∧ u = w₁) ∨
                 (v = w₂ ∧ u = w₄) ∨ (v = w₄ ∧ u = w₂)) := fun h ↦ by
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact .inr (.inl ⟨h2, h1⟩)
              · exact .inl ⟨h2, h1⟩
              · exact .inr (.inr (.inr ⟨h2, h1⟩))
              · exact .inr (.inr (.inl ⟨h2, h1⟩))
            rcases hxs with rfl | rfl <;> rcases hys with rfl | rfl
            · exact hxy_ne rfl
            · exact hrim.elim (hdiag_no_rim _ _ hdiag) (hdiag_no_rim _ _ (hdiag_sym hdiag))
            · exact hrim.elim (hdiag_no_rim _ _ (hdiag_sym hdiag)) (hdiag_no_rim _ _ hdiag)
            · exact hxy_ne rfl
          · push Not at hys
            exact ⟨y, p.snd_mem_support_of_mem_edges he, hys.1, hys.2, hPW_S y heP.2⟩
        · push Not at hxs
          exact ⟨x, p.fst_mem_support_of_mem_edges he, hxs.1, hxs.2, hPW_S x heP.1⟩
  intro i₁ i₂ i₃ i₄ hi12 hi23 hi34 ⟨p₁, p₂, hp₁, hp₂, hdisj⟩
  let a₁ : A := ⟨C.get ⟨i₁.1, hCA_len ▸ i₁.2⟩, hCA _ (List.get_mem C _)⟩
  let a₂ : A := ⟨C.get ⟨i₂.1, hCA_len ▸ i₂.2⟩, hCA _ (List.get_mem C _)⟩
  let a₃ : A := ⟨C.get ⟨i₃.1, hCA_len ▸ i₃.2⟩, hCA _ (List.get_mem C _)⟩
  let a₄ : A := ⟨C.get ⟨i₄.1, hCA_len ▸ i₄.2⟩, hCA _ (List.get_mem C _)⟩
  let p₁' : G_A.Walk (some a₁) (some a₃) := p₁.copy (hCA_get i₁) (hCA_get i₃)
  let p₂' : G_A.Walk (some a₂) (some a₄) := p₂.copy (hCA_get i₂) (hCA_get i₄)
  have hp₁' : p₁'.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hp₁.support_nodup
  have hp₂' : p₂'.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hp₂.support_nodup
  have hdisj' : p₁'.support.Disjoint p₂'.support := by
    simpa only [p₁', p₂', Walk.support_copy] using hdisj
  let hasNew {x y : A} (p : G_A.Walk (some x) (some y)) : Prop :=
    ∃ s t : Option A, s(s, t) ∈ p.edges ∧ ¬ ∃ (u v : A), s = some u ∧ t = some v ∧ G.Adj u.1 v.1
  have hlift_old : ∀ {x y : A} (p : G_A.Walk (some x) (some y)), ¬ hasNew p →
      ∃ q : G.Walk x.1 y.1, ∀ u ∈ q.support, ∃ z : A, some z ∈ p.support ∧ z.1 = u := by
    intro x y p hno
    let f : Option A → U := fun z ↦ match z with | some a => a.1 | none => w₁
    obtain ⟨q, hq⟩ := walk_lift_edges (G := G) f p fun s t hst ↦ by
      by_contra hnot
      exact hno ⟨s, t, hst, fun ⟨u, v, hs, ht, huv⟩ ↦ hnot (hs ▸ ht ▸ huv)⟩
    have hne_none : ∀ {u' v' : Option A} (w' : G_A.Walk u' v'),
        u' ≠ none → (∀ s t, s(s, t) ∈ w'.edges → ∃ (a b : A), s = some a ∧ t = some b) →
        none ∉ w'.support := by
      intro u' v' w'
      induction w' with
      | nil => intro hu _ h; rw [Walk.support_nil, List.mem_singleton] at h; exact hu h.symm
      | @cons s₁ s₂ s₃ _ r' ih =>
        intro hu he h
        rcases List.mem_cons.mp h with h1 | h2
        · exact hu h1.symm
        · obtain ⟨-, b, -, rfl⟩ := he s₁ s₂ (by simp)
          exact ih (fun hc ↦ by cases hc) (fun s t hst ↦ he s t (by simp [hst])) h2
    refine ⟨q, fun u hu ↦ ?_⟩
    rw [hq] at hu; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    cases z with
    | some a => exact ⟨a, hz, rfl⟩
    | none =>
      exact (hne_none p (fun hc ↦ by cases hc) (fun s t hst ↦ by
        by_contra hn; exact hno ⟨s, t, hst, fun ⟨a, b, hs, ht, _⟩ ↦ hn ⟨a, b, hs, ht⟩⟩) hz).elim
  have hfinish_nc : ∀ (q₁ : G.Walk a₁.1 a₃.1) (q₂ : G.Walk a₂.1 a₄.1),
      q₁.support.Disjoint q₂.support → False :=
    noCross_contra_of_disjoint_walks hnc hi12 hi23 hi34 rfl rfl rfl rfl
  have hsplice_one : ∀ {x₁ y₁ x₂ y₂ : A} (pa : G_A.Walk (some x₁) (some y₁))
      (pb : G_A.Walk (some x₂) (some y₂)), pa.IsPath → hasNew pa → ¬ hasNew pb →
      pa.support.Disjoint pb.support →
      ∃ (qa : G.Walk x₁.1 y₁.1) (qb : G.Walk x₂.1 y₂.1), qa.support.Disjoint qb.support := by
    intro x₁ y₁ x₂ y₂ pa pb hpa ha hb hdj
    obtain ⟨s₁, t₁, qa1, qa2, hs1, ht1, -, hs1m, ht1m, hqa1, hqa2, -⟩ := hsplit_path pa hpa ha
    obtain ⟨r₁, hmr1⟩ := hconnect s₁.1 t₁.1 (hAB_eq.symm ▸ hs1) (hAB_eq.symm ▸ ht1)
    obtain ⟨qb, hqb⟩ := hlift_old pb hb
    refine ⟨(qa1.append r₁).append qa2, qb, fun u hu1 hu2 ↦ ?_⟩
    obtain ⟨z₂, hz₂, rfl⟩ := hqb u hu2
    rcases (Walk.mem_support_append_iff _ _).mp hu1 with h12' | hb'
    · rcases (Walk.mem_support_append_iff _ _).mp h12' with ha' | hr
      · obtain ⟨z₁, hz₁, hzeq⟩ := hqa1 z₂.1 ha'
        exact hdj hz₁ (congrArg Option.some (Subtype.ext hzeq) ▸ hz₂)
      · rcases hmr1 z₂.1 hr with h | h | hBA
        · exact hdj hs1m (congrArg Option.some (Subtype.ext h.symm) ▸ hz₂)
        · exact hdj ht1m (congrArg Option.some (Subtype.ext h.symm) ▸ hz₂)
        · exact hBA.2 z₂.2
    · obtain ⟨z₁, hz₁, hzeq⟩ := hqa2 z₂.1 hb'
      exact hdj hz₁ (congrArg Option.some (Subtype.ext hzeq) ▸ hz₂)
  by_cases h1 : hasNew p₁'
  · by_cases h2 : hasNew p₂'
    · obtain ⟨s₁, t₁, q1a, q1b, hs1, ht1, hne1, hs1m, ht1m, hq1a, hq1b, hrim1⟩ :=
        hsplit_path p₁' hp₁' h1
      obtain ⟨s₂, t₂, q2a, q2b, hs2, ht2, hne2, hs2m, ht2m, hq2a, hq2b, hrim2⟩ :=
        hsplit_path p₂' hp₂' h2
      have hne_p : ∀ {x y : A}, some x ∈ p₁'.support → some y ∈ p₂'.support → x.1 ≠ y.1 :=
        fun hx hy h ↦ hdisj' hx (congrArg Option.some (Subtype.ext h) ▸ hy)
      have hd_s1s2 : s₁.1 ≠ s₂.1 := hne_p hs1m hs2m
      have hd_s1t2 : s₁.1 ≠ t₂.1 := hne_p hs1m ht2m
      have hd_t1s2 : t₁.1 ≠ s₂.1 := hne_p ht1m hs2m
      have hd_t1t2 : t₁.1 ≠ t₂.1 := hne_p ht1m ht2m
      have hd_s1t1 : s₁.1 ≠ t₁.1 := fun h ↦ hne1 (Subtype.ext h)
      have hd_s2t2 : s₂.1 ≠ t₂.1 := fun h ↦ hne2 (Subtype.ext h)
      have hno5_gen : ∀ z : U, z ≠ s₁.1 → z ≠ t₁.1 → z ≠ s₂.1 → z ≠ t₂.1 →
          z ∉ ({w₁, w₂, w₃, w₄} : Set U) := fun z h1' h2' h3' h4' hzS ↦ by
        have h5 : ({z, s₁.1, t₁.1, s₂.1, t₂.1} : Set U) ⊆ {w₁, w₂, w₃, w₄} := by
          rintro u (rfl | rfl | rfl | rfl | rfl) <;> assumption
        have hcard5 : ({z, s₁.1, t₁.1, s₂.1, t₂.1} : Set U).encard = 5 := by
          rw [Set.encard_insert_of_notMem (by simp [h1', h2', h3', h4']),
            Set.encard_insert_of_notMem (by simp [hd_s1t1, hd_s1s2, hd_s1t2]),
            Set.encard_insert_of_notMem (by simp [hd_t1s2, hd_t1t2]),
            Set.encard_pair hd_s2t2]; norm_num
        have hle4 : ({w₁, w₂, w₃, w₄} : Set U).encard ≤ 4 := by rw [← hAB_eq, hcard]
        exact absurd ((hcard5 ▸ Set.encard_le_encard h5).trans hle4) (by decide)
      have hcover : ∀ z ∈ ({w₁, w₂, w₃, w₄} : Set U),
          z = s₁.1 ∨ z = t₁.1 ∨ z = s₂.1 ∨ z = t₂.1 := fun z hz ↦ by
        by_contra hc; push Not at hc; exact hno5_gen z hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hz
      have hrem : ∀ {x y : U}, x ∈ ({w₁, w₂, w₃, w₄} : Set U) → y ∈ ({w₁, w₂, w₃, w₄} : Set U) →
          x ≠ y → x ≠ s₁.1 → x ≠ t₁.1 → y ≠ s₁.1 → y ≠ t₁.1 →
          s₂.1 = x ∧ t₂.1 = y ∨ s₂.1 = y ∧ t₂.1 = x := by
        intro x y hx hy hxy hx1 hx2 hy1 hy2
        have hxm : x = s₂.1 ∨ x = t₂.1 :=
          (hcover x hx).elim (fun h ↦ (hx1 h).elim) fun h ↦ h.elim (fun h ↦ (hx2 h).elim) id
        have hym : y = s₂.1 ∨ y = t₂.1 :=
          (hcover y hy).elim (fun h ↦ (hy1 h).elim) fun h ↦ h.elim (fun h ↦ (hy2 h).elim) id
        rcases hxm with rfl | rfl <;> rcases hym with h | h
        · exact (hxy h.symm).elim
        · exact .inl ⟨rfl, h.symm⟩
        · exact .inr ⟨h.symm, rfl⟩
        · exact (hxy h.symm).elim
      have hnot_cross_pair : ¬ ((s₁.1 = w₁ ∧ t₁.1 = w₃) ∨ (s₁.1 = w₃ ∧ t₁.1 = w₁) ∨
          (s₁.1 = w₂ ∧ t₁.1 = w₄) ∨ (s₁.1 = w₄ ∧ t₁.1 = w₂)) := by
        intro hcross
        rcases (em (none ∈ p₁'.support)).elim (fun h ↦ Or.inr fun h' ↦ hdisj' h h') Or.inl with
          hn1 | hn2
        · obtain ⟨z, hzm, hzs, hzt, hzS⟩ := hrim1 hn1 hcross
          exact hno5_gen z.1 (fun h ↦ hzs (Subtype.ext h)) (fun h ↦ hzt (Subtype.ext h))
            (fun h ↦ hdisj' hzm (congrArg Option.some (Subtype.ext h) ▸ hs2m))
            (fun h ↦ hdisj' hzm (congrArg Option.some (Subtype.ext h) ▸ ht2m)) hzS
        · have hcross2 : (s₂.1 = w₁ ∧ t₂.1 = w₃) ∨ (s₂.1 = w₃ ∧ t₂.1 = w₁) ∨
              (s₂.1 = w₂ ∧ t₂.1 = w₄) ∨ (s₂.1 = w₄ ∧ t₂.1 = w₂) := by
            rcases hcross with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact .inr (.inr (hrem (by simp) (by simp) h24 (h1' ▸ h12.symm) (h2' ▸ h23)
                (h1' ▸ h14.symm) (h2' ▸ h34.symm)))
            · exact .inr (.inr (hrem (by simp) (by simp) h24 (h1' ▸ h23) (h2' ▸ h12.symm)
                (h1' ▸ h34.symm) (h2' ▸ h14.symm)))
            · exact (hrem (by simp) (by simp) h13 (h1' ▸ h12) (h2' ▸ h14)
                (h1' ▸ h23.symm) (h2' ▸ h34)).elim .inl (.inr ∘ .inl)
            · exact (hrem (by simp) (by simp) h13 (h1' ▸ h14) (h2' ▸ h12)
                (h1' ▸ h34) (h2' ▸ h23.symm)).elim .inl (.inr ∘ .inl)
          obtain ⟨z, hzm, hzs, hzt, hzS⟩ := hrim2 hn2 hcross2
          exact hno5_gen z.1
            (fun h ↦ hdisj' (congrArg Option.some (Subtype.ext h) ▸ hs1m) hzm)
            (fun h ↦ hdisj' (congrArg Option.some (Subtype.ext h) ▸ ht1m) hzm)
            (fun h ↦ hzs (Subtype.ext h)) (fun h ↦ hzt (Subtype.ext h)) hzS
      have hpar : ∃ (r₁ : G.Walk s₁.1 t₁.1) (r₂ : G.Walk s₂.1 t₂.1),
          r₁.support.Disjoint r₂.support ∧
          (∀ u ∈ r₁.support, u = s₁.1 ∨ u = t₁.1 ∨ u ∈ B \ A) ∧
          (∀ u ∈ r₂.support, u = s₂.1 ∨ u = t₂.1 ∨ u ∈ B \ A) := by
        have hAB_1 : A ∩ B = {w₁, w₂, w₄, w₃} := by
          rw [hAB_eq]; ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp,
            fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
        have hAB_2 : A ∩ B = {w₁, w₄, w₂, w₃} := by
          rw [hAB_eq]; ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp,
            fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
        obtain ⟨r12, r43, hd_a, hm12, hm43⟩ :=
          fourSep_parallel_paths_in_B h4 hsep hCA hBA_two h12 h14 h13 h24 h23 h34.symm
            hAB_1 hconnect
            (fun r₁ r₂ h1' h2' hd ↦ hnoCrossB r₁ r₂.reverse h1'
              (fun u hu ↦ h2' u (by rwa [Walk.support_reverse, List.mem_reverse] at hu))
              (fun u hu1 hu2 ↦ hd hu1 (by rwa [Walk.support_reverse, List.mem_reverse] at hu2)))
        obtain ⟨r14, r23, hd_b, hm14, hm23⟩ :=
          fourSep_parallel_paths_in_B h4 hsep hCA hBA_two h14 h12 h13 h24.symm h34.symm h23
            hAB_2 hconnect hnoCrossB
        have hpair : ∀ {x₁ y₁ x₂ y₂ : U} (r₁ : G.Walk x₁ y₁) (r₂ : G.Walk x₂ y₂),
            r₁.support.Disjoint r₂.support →
            (∀ u ∈ r₁.support, u = x₁ ∨ u = y₁ ∨ u ∈ B \ A) →
            (∀ u ∈ r₂.support, u = x₂ ∨ u = y₂ ∨ u ∈ B \ A) →
            ((s₁.1 = x₁ ∧ t₁.1 = y₁ ∨ s₁.1 = y₁ ∧ t₁.1 = x₁) ∧
              (s₂.1 = x₂ ∧ t₂.1 = y₂ ∨ s₂.1 = y₂ ∧ t₂.1 = x₂)) →
            ∃ (u₁ : G.Walk s₁.1 t₁.1) (u₂ : G.Walk s₂.1 t₂.1),
              u₁.support.Disjoint u₂.support ∧
              (∀ u ∈ u₁.support, u = s₁.1 ∨ u = t₁.1 ∨ u ∈ B \ A) ∧
              (∀ u ∈ u₂.support, u = s₂.1 ∨ u = t₂.1 ∨ u ∈ B \ A) := by
          intro x₁ y₁ x₂ y₂ r₁ r₂ hd h1' h2' ⟨hL, hR⟩
          have hrev : ∀ {x y : U} (r : G.Walk x y) {a b : U},
              (∀ u ∈ r.support, u = x ∨ u = y ∨ u ∈ B \ A) → (a = x ∧ b = y ∨ a = y ∧ b = x) →
              ∃ r' : G.Walk a b, (∀ u ∈ r'.support, u ∈ r.support) ∧
                (∀ u ∈ r'.support, u = a ∨ u = b ∨ u ∈ B \ A) := by
            rintro x y r a b hm (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨r, fun _ h ↦ h, hm⟩
            · exact ⟨r.reverse, fun u hu ↦ by rwa [Walk.support_reverse, List.mem_reverse] at hu,
                fun u hu ↦ by
                  rcases hm u (by rwa [Walk.support_reverse, List.mem_reverse] at hu) with
                    h | h | h
                  · exact .inr (.inl h)
                  · exact .inl h
                  · exact .inr (.inr h)⟩
          obtain ⟨u₁, hu1s, hu1m⟩ := hrev r₁ h1' hL; obtain ⟨u₂, hu2s, hu2m⟩ := hrev r₂ h2' hR
          exact ⟨u₁, u₂, fun u ha hb ↦ hd (hu1s u ha) (hu2s u hb), hu1m, hu2m⟩
        rcases hs1 with hs | hs | hs | hs <;> rcases ht1 with ht | ht | ht | ht
        · exact (hd_s1t1 (hs.trans ht.symm)).elim
        · exact hpair r12 r43 hd_a hm12 hm43 ⟨.inl ⟨hs, ht⟩, hrem (by simp) (by simp) h34.symm
            (hs ▸ h14.symm) (ht ▸ h24.symm) (hs ▸ h13.symm) (ht ▸ h23.symm)⟩
        · exact (hnot_cross_pair (.inl ⟨hs, ht⟩)).elim
        · exact hpair r14 r23 hd_b hm14 hm23 ⟨.inl ⟨hs, ht⟩, hrem (by simp) (by simp) h23
            (hs ▸ h12.symm) (ht ▸ h24) (hs ▸ h13.symm) (ht ▸ h34)⟩
        · exact hpair r12 r43 hd_a hm12 hm43 ⟨.inr ⟨hs, ht⟩, hrem (by simp) (by simp) h34.symm
            (hs ▸ h24.symm) (ht ▸ h14.symm) (hs ▸ h23.symm) (ht ▸ h13.symm)⟩
        · exact (hd_s1t1 (hs.trans ht.symm)).elim
        · exact hpair r23 r14 hd_b.symm hm23 hm14 ⟨.inl ⟨hs, ht⟩, hrem (by simp) (by simp) h14
            (hs ▸ h12) (ht ▸ h13) (hs ▸ h24.symm) (ht ▸ h34.symm)⟩
        · exact (hnot_cross_pair (.inr (.inr (.inl ⟨hs, ht⟩)))).elim
        · exact (hnot_cross_pair (.inr (.inl ⟨hs, ht⟩))).elim
        · exact hpair r23 r14 hd_b.symm hm23 hm14 ⟨.inr ⟨hs, ht⟩, hrem (by simp) (by simp) h14
            (hs ▸ h13) (ht ▸ h12) (hs ▸ h34.symm) (ht ▸ h24.symm)⟩
        · exact (hd_s1t1 (hs.trans ht.symm)).elim
        · exact hpair r43 r12 hd_a.symm hm43 hm12 ⟨.inr ⟨hs, ht⟩, hrem (by simp) (by simp) h12
            (hs ▸ h13) (ht ▸ h14) (hs ▸ h23) (ht ▸ h24)⟩
        · exact hpair r14 r23 hd_b hm14 hm23 ⟨.inr ⟨hs, ht⟩, hrem (by simp) (by simp) h23
            (hs ▸ h24) (ht ▸ h12.symm) (hs ▸ h34) (ht ▸ h13.symm)⟩
        · exact (hnot_cross_pair (.inr (.inr (.inr ⟨hs, ht⟩)))).elim
        · exact hpair r43 r12 hd_a.symm hm43 hm12 ⟨.inl ⟨hs, ht⟩, hrem (by simp) (by simp) h12
            (hs ▸ h14) (ht ▸ h13) (hs ▸ h24) (ht ▸ h23)⟩
        · exact (hd_s1t1 (hs.trans ht.symm)).elim
      obtain ⟨r₁, r₂, hdr, hmr1, hmr2⟩ := hpar
      refine hfinish_nc ((q1a.append r₁).append q1b) ((q2a.append r₂).append q2b) fun u hu1 hu2 ↦ ?_
      have hsp : ∀ {x y : A} {s t : A} {pa : G.Walk x.1 s.1} {r : G.Walk s.1 t.1}
          {pb : G.Walk t.1 y.1} {w : G_A.Walk (some x) (some y)},
          some s ∈ w.support → some t ∈ w.support →
          (∀ v ∈ pa.support, ∃ z : A, some z ∈ w.support ∧ z.1 = v) →
          (∀ v ∈ pb.support, ∃ z : A, some z ∈ w.support ∧ z.1 = v) →
          (∀ v ∈ r.support, v = s.1 ∨ v = t.1 ∨ v ∈ B \ A) →
          u ∈ ((pa.append r).append pb).support →
          (∃ z : A, some z ∈ w.support ∧ z.1 = u) ∨ u ∈ r.support ∧ u ∈ B \ A :=
        fun hsm htm hqa hqb hmr hu ↦ by
          rcases (Walk.mem_support_append_iff _ _).mp hu with h12' | hb
          · rcases (Walk.mem_support_append_iff _ _).mp h12' with ha | hr
            · exact .inl (hqa u ha)
            · rcases hmr u hr with rfl | rfl | hBA
              · exact .inl ⟨_, hsm, rfl⟩
              · exact .inl ⟨_, htm, rfl⟩
              · exact .inr ⟨hr, hBA⟩
          · exact .inl (hqb u hb)
      rcases hsp hs1m ht1m hq1a hq1b hmr1 hu1 with ⟨z₁, hz₁, rfl⟩ | ⟨hr1, hBA1⟩ <;>
        rcases hsp hs2m ht2m hq2a hq2b hmr2 hu2 with ⟨z₂, hz₂, hzeq⟩ | ⟨hr2, hBA2⟩
      · exact hdisj' hz₁ (congrArg Option.some (Subtype.ext hzeq) ▸ hz₂)
      · exact hBA2.2 z₁.2
      · exact hBA1.2 (hzeq ▸ z₂.2)
      · exact hdr hr1 hr2
    · obtain ⟨q₁, q₂, hd⟩ := hsplice_one p₁' p₂' hp₁' h1 h2 hdisj'
      exact hfinish_nc q₁ q₂ hd
  · by_cases h2 : hasNew p₂'
    · obtain ⟨q₂, q₁, hd⟩ := hsplice_one p₂' p₁' hp₂' h2 h1 hdisj'.symm
      exact hfinish_nc q₁ q₂ hd.symm
    · obtain ⟨q₁, hq₁⟩ := hlift_old p₁' h1; obtain ⟨q₂, hq₂⟩ := hlift_old p₂' h2
      refine hfinish_nc q₁ q₂ fun u hu1 hu2 ↦ ?_
      obtain ⟨z₁, hz₁, rfl⟩ := hq₁ u hu1; obtain ⟨z₂, hz₂, hzeq⟩ := hq₂ z₁.1 hu2
      exact hdisj' hz₁ (congrArg Option.some (Subtype.ext hzeq.symm) ▸ hz₂)

/-- Side A with a 4-wheel on `Option A` is weakly 4-connected relative to `C_A`. -/
private lemma fourSep_sideA_weakFourConn [Finite U] {G : SimpleGraph U} {C : List U}
    (h4 : G.InternalFourConn C) {A B : Set U} (hsep : G.IsSeparation A B)
    (hCA : ∀ u ∈ C, u ∈ A) (hBA_two : 2 ≤ (B \ A).encard)
    {w₁ w₂ w₃ w₄ : U} (h12 : w₁ ≠ w₂) (h14 : w₁ ≠ w₄) (h23 : w₂ ≠ w₃) (h34 : w₃ ≠ w₄)
    (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B) (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B)
    (hAB_eq : A ∩ B = {w₁, w₂, w₃, w₄}) :
    (fourWheelGraph G A w₁ w₂ w₃ w₄).WeakFourConn (C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA) := by
  classical
  let G_A : SimpleGraph (Option A) := fourWheelGraph G A w₁ w₂ w₃ w₄
  have hG_to_GA : ∀ a b : A, G.Adj a.1 b.1 → G_A.Adj (some a) (some b) := fun a b hab ↦
    ⟨fun h ↦ G.ne_of_adj hab (congrArg Subtype.val (Option.some.inj h)), .inl (.inl hab)⟩
  have hhub_adj : ∀ a : A, a.1 ∈ ({w₁, w₂, w₃, w₄} : Set U) → G_A.Adj none (some a) := fun a ha ↦
    ⟨(fun h ↦ by cases h), .inl ha⟩
  have hA12 : G_A.Adj (some ⟨w₁, hw1.1⟩) (some ⟨w₂, hw2.1⟩) :=
    ⟨fun h ↦ h12 (congrArg Subtype.val (Option.some.inj h)), .inl (.inr (.inl ⟨rfl, rfl⟩))⟩
  have hA23 : G_A.Adj (some ⟨w₂, hw2.1⟩) (some ⟨w₃, hw3.1⟩) :=
    ⟨fun h ↦ h23 (congrArg Subtype.val (Option.some.inj h)), .inl (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  have hA34 : G_A.Adj (some ⟨w₃, hw3.1⟩) (some ⟨w₄, hw4.1⟩) :=
    ⟨fun h ↦ h34 (congrArg Subtype.val (Option.some.inj h)),
      .inl (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
  have hA41 : G_A.Adj (some ⟨w₄, hw4.1⟩) (some ⟨w₁, hw1.1⟩) :=
    ⟨fun h ↦ h14.symm (congrArg Subtype.val (Option.some.inj h)),
      .inl (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩
  intro X Y hsepA hCAX h3A
  let X_A : Set U := {u : U | ∃ h : u ∈ A, some ⟨u, h⟩ ∈ X}
  let Y_A : Set U := {u : U | ∃ h : u ∈ A, some ⟨u, h⟩ ∈ Y}
  have hCA_XA : ∀ u ∈ C, u ∈ X_A := fun u huC ↦
    ⟨hCA u huC, hCAX _ (List.mem_pmap.mpr ⟨u, huC, rfl⟩)⟩
  have hXYA_union : X_A ∪ Y_A = A := by
    ext u; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro huA
      have hmem : some (⟨u, huA⟩ : A) ∈ X ∪ Y := hsepA.1.symm ▸ Set.mem_univ _
      exact hmem.elim (fun h ↦ .inl ⟨huA, h⟩) (fun h ↦ .inr ⟨huA, h⟩)
  have hno_A_edge : ∀ a ∈ X_A \ Y_A, ∀ b ∈ Y_A \ X_A, ¬ G.Adj a b := fun a ha b hb hab ↦ by
    obtain ⟨haA, haX⟩ := ha.1; obtain ⟨hbA, hbY⟩ := hb.1
    exact hsepA.2 ⟨haX, fun hY ↦ ha.2 ⟨haA, hY⟩⟩ ⟨hbY, fun hX ↦ hb.2 ⟨hbA, hX⟩⟩
      (hG_to_GA ⟨a, haA⟩ ⟨b, hbA⟩ hab)
  have hBA_ne : (B \ A).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, Set.encard_empty] at hBA_two; exact absurd hBA_two (by decide)
  have hsep_left : ∀ S₀ : Set U, (∀ w ∈ A ∩ B, w ∈ Y_A \ X_A → w ∈ S₀) →
      G.IsSeparation (X_A ∪ (B \ A) ∪ S₀) Y_A ∧
      (X_A ∪ (B \ A) ∪ S₀) ∩ Y_A ⊆ (X_A ∩ Y_A) ∪ S₀ := fun S₀ hS₀ ↦
    ⟨⟨by ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true]
         by_cases huA : u ∈ A
         · exact (hXYA_union.symm ▸ huA).elim (fun h ↦ .inl (.inl (.inl h))) .inr
         · exact .inl (.inl (.inr ⟨(hsep.1.symm ▸ Set.mem_univ u).resolve_left huA, huA⟩)),
      fun a ha b hb hab ↦ by
        have hbA : b ∈ A := hb.1.1
        have hbYA : b ∈ Y_A \ X_A := ⟨hb.1, fun hX ↦ hb.2 (.inl (.inl hX))⟩
        rcases ha.1 with (haX | haBA) | _
        · exact hno_A_edge a ⟨haX, ha.2⟩ b hbYA hab
        · exact hb.2 (.inr (hS₀ b ⟨hbA, by by_contra h; exact hsep.2 ⟨hbA, h⟩ haBA hab.symm⟩ hbYA))
        · by_cases haA : a ∈ A
          · exact hno_A_edge a ⟨(hXYA_union.symm ▸ haA).resolve_right ha.2, ha.2⟩ b hbYA hab
          · exact hsep.2 ⟨hbA, fun hbB ↦ hb.2 (.inr (hS₀ b ⟨hbA, hbB⟩ hbYA))⟩
              ⟨(hsep.1.symm ▸ Set.mem_univ a).resolve_left haA, haA⟩ hab.symm⟩,
     fun _ ⟨h1, hY⟩ ↦
       h1.elim (fun h ↦ h.elim (fun hX ↦ .inl ⟨hX, hY⟩) (fun hBA ↦ (hBA.2 hY.1).elim)) .inr⟩
  have hcontra_right : (∀ w ∈ A ∩ B, w ∈ Y_A) → (X_A ∩ Y_A).encard ≤ 3 → False := fun hSY h3 ↦ by
    have hsepR : G.IsSeparation X_A (Y_A ∪ (B \ A)) :=
      ⟨by ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true]
          by_cases huA : u ∈ A
          · exact (hXYA_union.symm ▸ huA).elim .inl (fun h ↦ .inr (.inl h))
          · exact .inr (.inr ⟨(hsep.1.symm ▸ Set.mem_univ u).resolve_left huA, huA⟩),
       fun a ha b hb hab ↦ by
        have haYA : a ∈ X_A \ Y_A := ⟨ha.1, fun hY ↦ ha.2 (.inl hY)⟩
        rcases hb.1 with hbY | hbBA
        · exact hno_A_edge a haYA b ⟨hbY, hb.2⟩ hab
        · exact haYA.2 (hSY a ⟨ha.1.1, by by_contra h; exact hsep.2 ⟨ha.1.1, h⟩ hbBA hab⟩)⟩
    have hsub : X_A ∩ (Y_A ∪ (B \ A)) ⊆ X_A ∩ Y_A := fun _ ⟨hX, hY⟩ ↦
      ⟨hX, hY.resolve_right fun hBA ↦ hBA.2 hX.1⟩
    have hemp := h4 X_A (Y_A ∪ (B \ A)) hsepR hCA_XA ((Set.encard_le_encard hsub).trans h3)
    obtain ⟨v, hvBA⟩ := hBA_ne
    have hv_in : v ∈ (Y_A ∪ (B \ A)) \ X_A := ⟨.inr hvBA, fun hX ↦ hvBA.2 hX.1⟩
    rw [hemp] at hv_in; exact hv_in.elim
  let projOpt : Option A → U := fun z ↦ match z with | some a => a.1 | none => w₁
  have hXYA_enc : (X_A ∩ Y_A).encard ≤ (X ∩ Y).encard :=
    (Set.encard_le_encard (show X_A ∩ Y_A ⊆ projOpt '' (X ∩ Y) from fun u ⟨⟨huA, huX⟩, ⟨_, huY⟩⟩ ↦
      ⟨some ⟨u, huA⟩, ⟨huX, huY⟩, rfl⟩)).trans (Set.encard_image_le projOpt _)
  by_cases hnoneY : none ∈ Y
  · by_cases hnoneX : none ∈ X
    · have hXYA_le2 : (X_A ∩ Y_A).encard ≤ 2 := by
        let T_opt : Set (Option A) := {z : Option A | ∃ a : A, z = some a ∧ a.1 ∈ X_A ∩ Y_A}
        have hT_sub : insert none T_opt ⊆ X ∩ Y := by
          rintro z (rfl | ⟨a, rfl, ⟨⟨_, hX⟩, ⟨_, hY⟩⟩⟩)
          · exact ⟨hnoneX, hnoneY⟩
          · exact ⟨hX, hY⟩
        have hT_add : T_opt.encard + 1 ≤ 3 := by
          rw [← Set.encard_insert_of_notMem (show none ∉ T_opt by rintro ⟨_, h, _⟩; cases h)]
          exact (Set.encard_le_encard hT_sub).trans h3A
        have hT_le2 : T_opt.encard ≤ 2 := by
          rw [← (Set.toFinite T_opt).cast_ncard_eq] at hT_add ⊢
          have : T_opt.ncard + 1 ≤ 3 := by exact_mod_cast hT_add
          exact_mod_cast (show T_opt.ncard ≤ 2 by omega)
        have hsub : X_A ∩ Y_A ⊆ projOpt '' T_opt := fun u ⟨⟨huA, huX⟩, ⟨_, huY⟩⟩ ↦
          ⟨some ⟨u, huA⟩, ⟨⟨u, huA⟩, rfl, ⟨⟨huA, huX⟩, ⟨huA, huY⟩⟩⟩, rfl⟩
        exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le projOpt _).trans hT_le2)
      let S_Y : Set U := {w : U | w ∈ A ∩ B ∧ w ∈ Y_A \ X_A}
      by_cases hSX : ∃ w ∈ A ∩ B, w ∈ X_A \ Y_A
      · obtain ⟨w, hwAB, hwXY⟩ := hSX
        have hSY_sub : S_Y.Subsingleton := by
          have hrim_no : ∀ (x y : A), G_A.Adj (some x) (some y) →
              x.1 ∈ X_A \ Y_A → y.1 ∉ Y_A \ X_A := fun x y hadj hx hy ↦
            hsepA.2 ⟨hx.1.2, fun h ↦ hx.2 ⟨x.2, h⟩⟩ ⟨hy.1.2, fun h ↦ hy.2 ⟨y.2, h⟩⟩ hadj
          have hchk : ∀ (x y₁ y₂ : A) (opp : U),
              x.1 ∈ X_A \ Y_A → G_A.Adj (some x) (some y₁) → G_A.Adj (some x) (some y₂) →
              (∀ z ∈ A ∩ B, z = x.1 ∨ z = y₁.1 ∨ z = y₂.1 ∨ z = opp) → S_Y.Subsingleton :=
            fun x y₁ y₂ opp hx h1 h2 hcov ↦ Set.subsingleton_singleton.anti fun z ⟨hzAB, hz⟩ ↦ by
              rcases hcov z hzAB with rfl | rfl | rfl | rfl
              · exact (hz.2 hx.1).elim
              · exact (hrim_no x y₁ h1 hx hz).elim
              · exact (hrim_no x y₂ h2 hx hz).elim
              · exact rfl
          rcases hAB_eq ▸ hwAB with rfl | rfl | rfl | rfl
          · exact hchk _ _ _ w₃ hwXY hA12 hA41.symm
              (fun z hz ↦ by rcases hAB_eq ▸ hz with rfl | rfl | rfl | rfl <;> tauto)
          · exact hchk _ _ _ w₄ hwXY hA12.symm hA23
              (fun z hz ↦ by rcases hAB_eq ▸ hz with rfl | rfl | rfl | rfl <;> tauto)
          · exact hchk _ _ _ w₁ hwXY hA23.symm hA34
              (fun z hz ↦ by rcases hAB_eq ▸ hz with rfl | rfl | rfl | rfl <;> tauto)
          · exact hchk _ _ _ w₂ hwXY hA41 hA34.symm
              (fun z hz ↦ by rcases hAB_eq ▸ hz with rfl | rfl | rfl | rfl <;> tauto)
        obtain ⟨hsepL, hsubL⟩ := hsep_left S_Y fun w hwAB hwYX ↦ ⟨hwAB, hwYX⟩
        have h3L : ((X_A ∪ (B \ A) ∪ S_Y) ∩ Y_A).encard ≤ 3 :=
          (Set.encard_le_encard hsubL).trans ((Set.encard_union_le _ _).trans
            ((add_le_add hXYA_le2 (Set.encard_le_one_iff_subsingleton.mpr hSY_sub)).trans
              (by norm_num)))
        have hemp := h4 _ _ hsepL (fun u huC ↦ .inl (.inl (hCA_XA u huC))) h3L
        have hmemS : ∀ a : A, some a ∈ Y \ X → a.1 ∈ S_Y := fun a ha ↦ by
          by_contra hnot
          have : a.1 ∈ Y_A \ (X_A ∪ (B \ A) ∪ S_Y) := ⟨⟨a.2, ha.1⟩, fun h ↦
            h.elim (fun h1 ↦ h1.elim (fun hX ↦ ha.2 hX.2) (fun hBA ↦ hBA.2 a.2)) hnot⟩
          rw [hemp] at this; exact this.elim
        rintro (rfl | a₁) hz₁ (rfl | a₂) hz₂
        · exact (hz₁.2 hnoneX).elim
        · exact (hz₁.2 hnoneX).elim
        · exact (hz₂.2 hnoneX).elim
        · exact congrArg Option.some (Subtype.ext (hSY_sub (hmemS a₁ hz₁) (hmemS a₂ hz₂)))
      · push Not at hSX
        exact (hcontra_right (fun w hwAB ↦ by
          by_contra hwY; exact hSX w hwAB ⟨(hXYA_union.symm ▸ hwAB.1).resolve_right hwY, hwY⟩)
          (hXYA_le2.trans (by decide))).elim
    · exact (hcontra_right (fun w hwAB ↦ ⟨hwAB.1, by
        by_contra hwY
        have hmem : some (⟨w, hwAB.1⟩ : A) ∈ X ∪ Y := hsepA.1.symm ▸ Set.mem_univ _
        exact hsepA.2 ⟨hmem.resolve_right hwY, hwY⟩ ⟨hnoneY, hnoneX⟩
          (hhub_adj ⟨w, hwAB.1⟩ (hAB_eq ▸ hwAB)).symm⟩) (hXYA_enc.trans h3A)).elim
  · have hnoneX : none ∈ X := (hsepA.1.symm ▸ Set.mem_univ none).resolve_right hnoneY
    obtain ⟨hsepL, hsubL⟩ := hsep_left ∅ fun w hwAB hwYX ↦
      (hsepA.2 ⟨hnoneX, hnoneY⟩ ⟨hwYX.1.2, fun hX ↦ hwYX.2 ⟨hwAB.1, hX⟩⟩
        (hhub_adj ⟨w, hwAB.1⟩ (hAB_eq ▸ hwAB))).elim
    have hemp := h4 _ _ hsepL (fun u huC ↦ .inl (.inl (hCA_XA u huC)))
      ((Set.encard_le_encard (by simpa using hsubL)).trans (hXYA_enc.trans h3A))
    rintro (rfl | a₁) hz₁ _ _
    · exact (hnoneY hz₁.1).elim
    · have : a₁.1 ∈ Y_A \ (X_A ∪ (B \ A) ∪ ∅) := ⟨⟨a₁.2, hz₁.1⟩, fun h ↦
        h.elim (fun h1 ↦ h1.elim (fun hX ↦ hz₁.2 hX.2) (fun hBA ↦ hBA.2 a₁.2)) id⟩
      rw [hemp] at this; exact this.elim

end FourSepHelpers

/-! ### Main Theorem: `SimpleGraph.fourSep_wheel_decomp` -/

/-- **Theorem 5 (`fourSep_wheel_decomp`)**: given a minimal nontrivial 4-separation `(A, B)` of a
connected internally 4-connected graph `G` with non-crossing outer cycle `C ⊆ A`, `A ∩ B` can be
ordered cyclically as `{w₁, w₂, w₃, w₄}` via 4 pairwise vertex-disjoint paths in `G.induce A` to
`C`, such that side `B` gets outer 4-cycle `C_B` with no nontrivial 4-separation, side `A` gets
a 4-wheel on `Option A`, and `B \ A` has at least two distinct vertices. -/
theorem fourSep_wheel_decomp {U : Type u} [Finite U] {G : SimpleGraph U} {C : List U}
    (hconn : G.Connected) (hC : G.HasCycle C) (hnc : G.NoCrossCycle C)
    (h4 : G.InternalFourConn C)
    (A B : Set U) (hsep : G.IsSeparation A B)
    (hCA : ∀ u ∈ C, u ∈ A) (hAB_ne : (A \ B).Nonempty)
    (hcard : (A ∩ B).encard = 4) (hBA_two : 2 ≤ (B \ A).encard)
    (hminimal : ∀ A' B' : Set U, G.IsSeparation A' B' → (∀ u ∈ C, u ∈ A') →
      (A' \ B').Nonempty → (A' ∩ B').encard ≤ 4 → 2 ≤ (B' \ A').encard →
      (B \ A).encard ≤ (B' \ A').encard) :
    ∃ (w₁ w₂ w₃ w₄ : U)
      (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B) (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B),
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      A ∩ B = {w₁, w₂, w₃, w₄} ∧
      (∃ (j₁ j₂ j₃ j₄ : Fin C.length)
         (Q₁ : (G.induce A).Walk ⟨w₁, hw1.1⟩ ⟨C.get j₁, hCA _ (List.get_mem C j₁)⟩)
         (Q₂ : (G.induce A).Walk ⟨w₂, hw2.1⟩ ⟨C.get j₂, hCA _ (List.get_mem C j₂)⟩)
         (Q₃ : (G.induce A).Walk ⟨w₃, hw3.1⟩ ⟨C.get j₃, hCA _ (List.get_mem C j₃)⟩)
         (Q₄ : (G.induce A).Walk ⟨w₄, hw4.1⟩ ⟨C.get j₄, hCA _ (List.get_mem C j₄)⟩),
        j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < j₄ ∧
        Q₁.IsPath ∧ Q₂.IsPath ∧ Q₃.IsPath ∧ Q₄.IsPath ∧
        Q₁.support.Disjoint Q₂.support ∧ Q₁.support.Disjoint Q₃.support ∧
        Q₁.support.Disjoint Q₄.support ∧ Q₂.support.Disjoint Q₃.support ∧
        Q₂.support.Disjoint Q₄.support ∧ Q₃.support.Disjoint Q₄.support) ∧
      (let G_B : SimpleGraph B := SimpleGraph.fromRel fun a b ↦
          G.Adj a.1 b.1 ∨
          (a.1 = w₁ ∧ b.1 = w₂) ∨ (a.1 = w₂ ∧ b.1 = w₃) ∨
          (a.1 = w₃ ∧ b.1 = w₄) ∨ (a.1 = w₄ ∧ b.1 = w₁)
       let C_B : List B := [⟨w₁, hw1.2⟩, ⟨w₂, hw2.2⟩, ⟨w₃, hw3.2⟩, ⟨w₄, hw4.2⟩]
       G_B.Connected ∧ G_B.HasCycle C_B ∧ G_B.NoCrossCycle C_B ∧ G_B.WeakFourConn C_B ∧
       (∀ X Y : Set B, G_B.IsSeparation X Y → (∀ u ∈ C_B, u ∈ X) →
         (X \ Y).Nonempty → (X ∩ Y).encard ≤ 4 → (Y \ X).encard ≤ 1)) ∧
      (let G_A : SimpleGraph (Option A) := SimpleGraph.fromRel fun a b ↦
          match a, b with
          | some x, some y => G.Adj x.1 y.1 ∨
              (x.1 = w₁ ∧ y.1 = w₂) ∨ (x.1 = w₂ ∧ y.1 = w₃) ∨
              (x.1 = w₃ ∧ y.1 = w₄) ∨ (x.1 = w₄ ∧ y.1 = w₁)
          | none, some y => y.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
          | some x, none => x.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
          | none, none => False
       let C_A : List (Option A) := C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA
       G_A.Connected ∧ G_A.HasCycle C_A ∧ G_A.NoCrossCycle C_A ∧ G_A.WeakFourConn C_A) ∧
      (∃ x y : U, x ∈ B \ A ∧ y ∈ B \ A ∧ x ≠ y) := by
  classical
  obtain ⟨w₁, w₂, w₃, w₄, hw1, hw2, hw3, hw4, j₁, j₂, j₃, j₄, Q₁, Q₂, Q₃, Q₄,
    h12, h13, h14, h23, h24, h34, hAB_eq, hj12, hj23, hj34,
    hQ1, hQ2, hQ3, hQ4, hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
    fourSep_paths_to_cycle h4 hsep hCA hcard hBA_two
  have hnoCrossB : ∀ (r₁ : G.Walk w₁ w₃) (r₂ : G.Walk w₂ w₄),
      (∀ u ∈ r₁.support, u ∈ B) → (∀ u ∈ r₂.support, u ∈ B) →
      r₁.support.Disjoint r₂.support → False :=
    fourSep_no_cross_in_B hnc hw1 hw2 hw3 hw4 hAB_eq hj12 hj23 hj34 Q₁ Q₂ Q₃ Q₄
      hd12 hd14 hd23 hd34
  obtain ⟨hconn_BA, hattach, hconnect⟩ :=
    fourSep_interior_conn_and_attach h4 hsep hCA hcard hBA_two h12 h14 h23 h34
      hw1 hw2 hw3 hw4 hnoCrossB
  let G_B : SimpleGraph B := SimpleGraph.fromRel fun a b ↦
    G.Adj a.1 b.1 ∨ (a.1 = w₁ ∧ b.1 = w₂) ∨ (a.1 = w₂ ∧ b.1 = w₃) ∨
      (a.1 = w₃ ∧ b.1 = w₄) ∨ (a.1 = w₄ ∧ b.1 = w₁)
  let C_B : List B := [⟨w₁, hw1.2⟩, ⟨w₂, hw2.2⟩, ⟨w₃, hw3.2⟩, ⟨w₄, hw4.2⟩]
  have hG_to_GB : ∀ a b : B, G.Adj a.1 b.1 → G_B.Adj a b := fun a b hab ↦
    ⟨fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h), .inl (.inl hab)⟩
  have hB12 : G_B.Adj ⟨w₁, hw1.2⟩ ⟨w₂, hw2.2⟩ :=
    ⟨fun h ↦ h12 (congrArg Subtype.val h), .inl (.inr (.inl ⟨rfl, rfl⟩))⟩
  have hB23 : G_B.Adj ⟨w₂, hw2.2⟩ ⟨w₃, hw3.2⟩ :=
    ⟨fun h ↦ h23 (congrArg Subtype.val h), .inl (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  have hB34 : G_B.Adj ⟨w₃, hw3.2⟩ ⟨w₄, hw4.2⟩ :=
    ⟨fun h ↦ h34 (congrArg Subtype.val h), .inl (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
  have hB41 : G_B.Adj ⟨w₄, hw4.2⟩ ⟨w₁, hw1.2⟩ :=
    ⟨fun h ↦ h14.symm (congrArg Subtype.val h), .inl (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩
  have hGB_conn : G_B.Connected := by
    have hreach : ∀ b : B, G_B.Reachable ⟨w₁, hw1.2⟩ b := fun b ↦ by
      by_cases hbA : b.1 ∈ A
      · have hbS : b.1 ∈ ({w₁, w₂, w₃, w₄} : Set U) := hAB_eq ▸ (⟨hbA, b.2⟩ : b.1 ∈ A ∩ B)
        rcases hbS with h | h | h | h
        · exact (Subtype.ext h : b = ⟨w₁, hw1.2⟩) ▸ .refl _
        · exact (Subtype.ext h : b = ⟨w₂, hw2.2⟩) ▸ hB12.reachable
        · exact (Subtype.ext h : b = ⟨w₃, hw3.2⟩) ▸ hB12.reachable.trans hB23.reachable
        · exact (Subtype.ext h : b = ⟨w₄, hw4.2⟩) ▸ hB41.symm.reachable
      · obtain ⟨v1, hv1BA, hw1v⟩ := hattach w₁ hw1
        obtain ⟨p⟩ := hconn_BA.preconnected ⟨v1, hv1BA⟩ ⟨b.1, ⟨b.2, hbA⟩⟩
        exact (hG_to_GB _ _ hw1v).reachable.trans
          ⟨p.map ⟨fun z ↦ ⟨z.1, z.2.1⟩, fun hab ↦ hG_to_GB _ _ hab⟩⟩
    exact (connected_iff G_B).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨⟨w₁, hw1.2⟩⟩⟩
  have hGB_cyc : G_B.HasCycle C_B := by
    refine ⟨by simp [C_B], by simp [C_B, Subtype.ext_iff, h12, h13, h14, h23, h24, h34], fun i ↦ ?_⟩
    rcases i with ⟨i, hi⟩
    have hi4 : i < 4 := by simpa [C_B] using hi
    interval_cases i
    · exact hB12
    · exact hB23
    · exact hB34
    · change G_B.Adj (C_B.get ⟨3, hi⟩) (C_B.get ⟨(3 + 1) % C_B.length, _⟩)
      simpa [C_B] using hB41
  have hGB_nc : G_B.NoCrossCycle C_B := by
    intro i₁ i₂ i₃ i₄ h12' h23' h34' ⟨p₁, p₂, _, _, hdisj⟩
    have hi_eq : i₁ = ⟨0, by simp [C_B]⟩ ∧ i₂ = ⟨1, by simp [C_B]⟩ ∧
        i₃ = ⟨2, by simp [C_B]⟩ ∧ i₄ = ⟨3, by simp [C_B]⟩ := by
      have h4i : i₄.1 < 4 := i₄.2
      have hi12 : i₁.1 < i₂.1 := h12'; have hi23 : i₂.1 < i₃.1 := h23'
      have hi34 : i₃.1 < i₄.1 := h34'
      exact ⟨Fin.ext (by change i₁.1 = 0; omega), Fin.ext (by change i₂.1 = 1; omega),
        Fin.ext (by change i₃.1 = 2; omega), Fin.ext (by change i₄.1 = 3; omega)⟩
    rcases hi_eq with ⟨rfl, rfl, rfl, rfl⟩
    have h_old : ∀ {s t : B} (p : G_B.Walk s t)
        (hno : ∀ a b : B, a ∈ p.support → b ∈ p.support →
          ¬ (((a.1 = w₁ ∨ a.1 = w₃) ∧ (b.1 = w₂ ∨ b.1 = w₄)) ∨
             ((b.1 = w₁ ∨ b.1 = w₃) ∧ (a.1 = w₂ ∨ a.1 = w₄))))
        (x y : B), s(x, y) ∈ p.edges → G.Adj x.1 y.1 := fun p hno x y hxy ↦ by
      by_contra hnot
      have hrim : ((x.1 = w₁ ∨ x.1 = w₃) ∧ (y.1 = w₂ ∨ y.1 = w₄)) ∨
          ((y.1 = w₁ ∨ y.1 = w₃) ∧ (x.1 = w₂ ∨ x.1 = w₄)) := by
        rcases (p.adj_of_mem_edges hxy).2 with
          (h | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)) |
          (h | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩))
        · exact (hnot h).elim
        · exact .inl ⟨.inl h1, .inl h2⟩
        · exact .inr ⟨.inr h2, .inl h1⟩
        · exact .inl ⟨.inr h1, .inr h2⟩
        · exact .inr ⟨.inl h2, .inr h1⟩
        · exact (hnot h.symm).elim
        · exact .inr ⟨.inl h1, .inl h2⟩
        · exact .inl ⟨.inr h2, .inl h1⟩
        · exact .inr ⟨.inr h1, .inr h2⟩
        · exact .inl ⟨.inl h2, .inr h1⟩
      exact hno x y (p.fst_mem_support_of_mem_edges hxy) (p.snd_mem_support_of_mem_edges hxy) hrim
    have h1_old := h_old p₁ fun x y hxm hym h ↦ by
      have hp2s : (⟨w₂, hw2.2⟩ : B) ∈ p₂.support := p₂.start_mem_support
      have hp2e : (⟨w₄, hw4.2⟩ : B) ∈ p₂.support := p₂.end_mem_support
      rcases h with ⟨-, h2 | h4'⟩ | ⟨-, h2 | h4'⟩
      · exact hdisj ((Subtype.ext h2 : y = ⟨w₂, hw2.2⟩) ▸ hym) hp2s
      · exact hdisj ((Subtype.ext h4' : y = ⟨w₄, hw4.2⟩) ▸ hym) hp2e
      · exact hdisj ((Subtype.ext h2 : x = ⟨w₂, hw2.2⟩) ▸ hxm) hp2s
      · exact hdisj ((Subtype.ext h4' : x = ⟨w₄, hw4.2⟩) ▸ hxm) hp2e
    have h2_old := h_old p₂ fun x y hxm hym h ↦ by
      have hp1s : (⟨w₁, hw1.2⟩ : B) ∈ p₁.support := p₁.start_mem_support
      have hp1e : (⟨w₃, hw3.2⟩ : B) ∈ p₁.support := p₁.end_mem_support
      rcases h with ⟨h1 | h3, -⟩ | ⟨h1 | h3, -⟩
      · exact hdisj hp1s ((Subtype.ext h1 : x = ⟨w₁, hw1.2⟩) ▸ hxm)
      · exact hdisj hp1e ((Subtype.ext h3 : x = ⟨w₃, hw3.2⟩) ▸ hxm)
      · exact hdisj hp1s ((Subtype.ext h1 : y = ⟨w₁, hw1.2⟩) ▸ hym)
      · exact hdisj hp1e ((Subtype.ext h3 : y = ⟨w₃, hw3.2⟩) ▸ hym)
    obtain ⟨r₁, hr₁⟩ := walk_lift_edges Subtype.val p₁ h1_old
    obtain ⟨r₂, hr₂⟩ := walk_lift_edges Subtype.val p₂ h2_old
    refine hnoCrossB r₁ r₂
      (fun u hu ↦ by rw [hr₁] at hu; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu; exact x.2)
      (fun u hu ↦ by rw [hr₂] at hu; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu; exact x.2)
      fun u hu1 hu2 ↦ by
        rw [hr₁] at hu1; rw [hr₂] at hu2
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu1; obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hu2
        exact hdisj hx (Subtype.ext hxy ▸ hy)
  have hB_lift_sep : ∀ (X Y : Set B), G_B.IsSeparation X Y → (∀ u ∈ C_B, u ∈ X) →
      G.IsSeparation (Subtype.val '' X ∪ Bᶜ) (Subtype.val '' Y) ∧
      (∀ u ∈ C, u ∈ Subtype.val '' X ∪ Bᶜ) ∧
      (Subtype.val '' X ∪ Bᶜ) ∩ Subtype.val '' Y = Subtype.val '' (X ∩ Y) ∧
      Subtype.val '' Y \ (Subtype.val '' X ∪ Bᶜ) = Subtype.val '' (Y \ X) ∧
      Subtype.val '' (Y \ X) ⊆ B \ A := by
    intro X Y hsepB hCBX
    have hS_in_X : ∀ b : B, b.1 ∈ A → b ∈ X := fun b hbA ↦ by
      have hbS : b.1 ∈ ({w₁, w₂, w₃, w₄} : Set U) := hAB_eq ▸ (⟨hbA, b.2⟩ : b.1 ∈ A ∩ B)
      rcases hbS with h | h | h | h
      · exact (Subtype.ext h : b = ⟨w₁, hw1.2⟩) ▸ hCBX _ (by simp [C_B])
      · exact (Subtype.ext h : b = ⟨w₂, hw2.2⟩) ▸ hCBX _ (by simp [C_B])
      · exact (Subtype.ext h : b = ⟨w₃, hw3.2⟩) ▸ hCBX _ (by simp [C_B])
      · exact (Subtype.ext h : b = ⟨w₄, hw4.2⟩) ▸ hCBX _ (by simp [C_B])
    obtain ⟨hsepG, hXY_int, hYX_dif⟩ := sep_lift_left (G := G) (S := B) hsepB hG_to_GB
      (fun u huB b hb hadj ↦ by
        have huA : u ∈ A := (hsep.1.symm ▸ Set.mem_univ u).resolve_right huB
        exact hsep.2 ⟨huA, huB⟩ ⟨b.2, fun hA ↦ hb.2 (hS_in_X b hA)⟩ hadj)
    refine ⟨hsepG, fun u huC ↦ ?_, hXY_int, hYX_dif, fun u ⟨b, hb, hbu⟩ ↦
      ⟨hbu ▸ b.2, fun hA ↦ hb.2 (hS_in_X b (hbu.symm ▸ hA))⟩⟩
    by_cases huB : u ∈ B
    · exact .inl ⟨⟨u, huB⟩, hS_in_X ⟨u, huB⟩ (hCA u huC), rfl⟩
    · exact .inr huB
  have hGB_w4 : G_B.WeakFourConn C_B := by
    intro X Y hsepB hCBX h3
    obtain ⟨hsepG, hCX, hXY_int, hYX_dif, -⟩ := hB_lift_sep X Y hsepB hCBX
    have hemp := h4 _ _ hsepG hCX (by rw [hXY_int]; exact (Set.encard_image_le _ _).trans h3)
    exact fun x hx _ _ ↦ by
      have hx' : x.1 ∈ (∅ : Set U) := hemp ▸ hYX_dif ▸ ⟨x, hx, rfl⟩
      exact hx'.elim
  have hGB_no4 : ∀ X Y : Set B, G_B.IsSeparation X Y → (∀ u ∈ C_B, u ∈ X) →
      (X \ Y).Nonempty → (X ∩ Y).encard ≤ 4 → (Y \ X).encard ≤ 1 := by
    intro X Y hsepB hCBX hXY_ne h4B
    by_contra hgt1
    have h2YX : (2 : ℕ∞) ≤ (Y \ X).encard := by
      have hfin : (Y \ X).Finite := Set.toFinite _
      rw [← hfin.cast_ncard_eq] at hgt1 ⊢
      have hlt : 1 < (Y \ X).ncard := by
        by_contra hle; exact hgt1 (by exact_mod_cast Nat.le_of_not_lt hle)
      exact_mod_cast hlt
    obtain ⟨hsepG, hCX, hXY_int, hYX_dif, hYX_sub⟩ := hB_lift_sep X Y hsepB hCBX
    have hXG_ne : ((Subtype.val '' X ∪ Bᶜ) \ Subtype.val '' Y).Nonempty := by
      obtain ⟨a, haA, haB⟩ := hAB_ne
      exact ⟨a, .inr haB, fun ⟨b, _, hba⟩ ↦ haB (hba ▸ b.2)⟩
    have hcard_eq : (Subtype.val '' Y \ (Subtype.val '' X ∪ Bᶜ)).encard = (Y \ X).encard := by
      rw [hYX_dif, Subtype.val_injective.encard_image]
    have hmin_le := hminimal _ _ hsepG hCX hXG_ne
      (by rw [hXY_int]; exact (Set.encard_image_le _ _).trans h4B) (hcard_eq.symm ▸ h2YX)
    have hYX_eq : Subtype.val '' (Y \ X) = B \ A :=
      (Set.toFinite (B \ A)).eq_of_subset_of_encard_le' hYX_sub (by rw [← hYX_dif]; exact hmin_le)
    obtain ⟨z, hzX, hzY⟩ := hXY_ne
    have hzA : z.1 ∈ A := by
      by_contra hzA'
      obtain ⟨y, hy, hyz⟩ := hYX_eq.symm ▸ (show z.1 ∈ B \ A from ⟨z.2, hzA'⟩)
      exact hzY (Subtype.ext hyz ▸ hy.1)
    obtain ⟨v, hvBA, hzv⟩ := hattach z.1 ⟨hzA, z.2⟩
    obtain ⟨y, hy, hyv⟩ := hYX_eq.symm ▸ hvBA
    exact hsepB.2 ⟨hzX, hzY⟩ hy (hG_to_GB z y (hyv.symm ▸ hzv))
  let G_A : SimpleGraph (Option A) := fourWheelGraph G A w₁ w₂ w₃ w₄
  let C_A : List (Option A) := C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA
  have hG_to_GA : ∀ a b : A, G.Adj a.1 b.1 → G_A.Adj (some a) (some b) := fun a b hab ↦
    ⟨fun h ↦ G.ne_of_adj hab (congrArg Subtype.val (Option.some.inj h)), .inl (.inl hab)⟩
  have hhub_adj : ∀ a : A, a.1 ∈ ({w₁, w₂, w₃, w₄} : Set U) → G_A.Adj none (some a) := fun a ha ↦
    ⟨(fun h ↦ by cases h), .inl ha⟩
  have hGA_conn : G_A.Connected := by
    have hreach_none : ∀ z : Option A, G_A.Reachable none z := fun z ↦ by
      cases z with
      | none => exact .refl _
      | some a =>
        obtain ⟨p⟩ := hconn.preconnected a.1 w₁
        obtain ⟨s, pre, -, hsAB, -, -, hdrop⟩ :=
          walk_first_hit (fun u ↦ u ∈ A ∩ B) p ⟨w₁, p.end_mem_support, hw1⟩
        have hpreA : ∀ u ∈ pre.support, u ∈ A := by
          have haux : ∀ {x y : U} (q : G.Walk x y), x ∈ A →
              (∀ u ∈ q.support.dropLast, u ∉ A ∩ B) → ∀ u ∈ q.support, u ∈ A := by
            intro x y q
            induction q with
            | nil => intro hx _ u hu; rw [Walk.support_nil, List.mem_singleton] at hu; exact hu ▸ hx
            | @cons x y z hxy r ih =>
              intro hx hno u hu
              have hx_nS : x ∉ A ∩ B := hno x (by
                rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]; simp)
              have hyA : y ∈ A := by
                by_contra hyA'
                exact hsep.2 ⟨hx, fun hxB ↦ hx_nS ⟨hx, hxB⟩⟩
                  ⟨(hsep.1.symm ▸ Set.mem_univ y).resolve_left hyA', hyA'⟩ hxy
              exact (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hx) (ih hyA (fun w hw ↦ hno w (by
                rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
                exact List.mem_cons_of_mem _ hw)) u)
          exact haux pre a.2 hdrop
        exact (hhub_adj ⟨s, hsAB.1⟩ (hAB_eq ▸ hsAB)).reachable.trans
          ⟨((pre.induce A hpreA).map ⟨Option.some, fun h ↦ hG_to_GA _ _ h⟩).reverse⟩
    exact (connected_iff G_A).mpr ⟨fun x y ↦ (hreach_none x).symm.trans (hreach_none y), ⟨none⟩⟩
  have hCA_len : C_A.length = C.length := List.length_pmap
  have hCA_get : ∀ i : Fin C_A.length,
      C_A.get i = some ⟨C.get ⟨i.1, hCA_len ▸ i.2⟩, hCA _ (List.get_mem C _)⟩ := fun i ↦ by
    dsimp only [C_A]; simp only [List.get_eq_getElem, List.getElem_pmap]
  have hGA_cyc : G_A.HasCycle C_A := by
    refine ⟨by rw [hCA_len]; exact hC.1, List.Nodup.of_map
      (fun x : Option A ↦ match x with | some a => a.1 | none => w₁)
      (by simpa [C_A, List.map_pmap] using hC.2.1), fun i ↦ ?_⟩
    rw [hCA_get, hCA_get]; apply hG_to_GA
    convert hC.2.2 ⟨i.1, hCA_len ▸ i.2⟩ using 2; exact Fin.ext (by simp [hCA_len])
  have hGA_nc : G_A.NoCrossCycle C_A := fourSep_sideA_noCross hnc h4 hsep hCA hcard hBA_two
    h12 h13 h14 h23 h24 h34 hAB_eq hconnect hnoCrossB
  have hGA_w4 : G_A.WeakFourConn C_A := fourSep_sideA_weakFourConn h4 hsep hCA hBA_two
    h12 h14 h23 h34 hw1 hw2 hw3 hw4 hAB_eq
  obtain ⟨xBA, hxBA, yBA, hyBA, hxyBA⟩ := Set.not_subsingleton_iff.mp fun hsub ↦
    absurd (hBA_two.trans (Set.encard_le_one_iff_subsingleton.mpr hsub)) (by decide)
  exact ⟨w₁, w₂, w₃, w₄, hw1, hw2, hw3, hw4, h12, h13, h14, h23, h24, h34, hAB_eq,
    ⟨j₁, j₂, j₃, j₄, Q₁, Q₂, Q₃, Q₄, hj12, hj23, hj34, hQ1, hQ2, hQ3, hQ4,
      hd12, hd13, hd14, hd23, hd24, hd34⟩,
    ⟨hGB_conn, hGB_cyc, hGB_nc, hGB_w4, hGB_no4⟩,
    ⟨hGA_conn, hGA_cyc, hGA_nc, hGA_w4⟩, ⟨xBA, yBA, hxBA, hyBA, hxyBA⟩⟩

end SimpleGraph
