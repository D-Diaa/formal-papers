module

public import PaperLib.Combinatorics.GraphMinor.VertexCrusade
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Tight Vertex Blockages and Minor-Model Extensions

Tight vertex blockages at width `k` in finite simple graphs and the Menger linkage extension lemma
lifting a minor model from a tight blockage `X` to a reachable superset `Y` of equal frontier size.

## Main definitions

* `PaperLib.SimpleGraph.IsTightVertexBlockage`: tight vertex blockages at width `k`.

## Main results

* `PaperLib.SimpleGraph.isTightVertexBlockage_of_card_vertexFrontier_eq_zero`,
  `PaperLib.SimpleGraph.isTightVertexBlockage_empty`,
  `PaperLib.SimpleGraph.IsTightVertexBlockage.of_subset_card_le`:
  basic closure and stability properties of tight vertex blockages.
* `PaperLib.SimpleGraph.IsTightVertexBlockage.exists_minorModel_extension`: extending a minor model
  anchored at the frontier of a tight vertex blockage `X` to a reachable superset `Y` of equal
  frontier size via Menger's theorem.
* `PaperLib.SimpleGraph.isTightVertexBlockage_completeGraph_fin3`: non-vacuity witness on `K₃`.

## References

* Daniel Bienstock, Neil Robertson, Paul D. Seymour, and Robin Thomas,
  *Quickly excluding a forest*, *J. Combin. Theory Ser. B* **52** (1991), no. 2, 274–283.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u v

/-! ### Tight vertex blockages -/

/-- A vertex subset `X` is a tight vertex blockage at width `k` in `G` if `X` is vertex-blockage
reachable at width `k` and no vertex-blockage reachable superset of `X` has strictly smaller
vertex frontier. -/
def IsTightVertexBlockage {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (X : Finset V) : Prop :=
  IsVertexBlockageReachable G k X ∧
    ∀ Y : Finset V, IsVertexBlockageReachable G k Y → X ⊆ Y →
      (vertexFrontier G X).card ≤ (vertexFrontier G Y).card

lemma isTightVertexBlockage_iff {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} :
    IsTightVertexBlockage G k X ↔
      IsVertexBlockageReachable G k X ∧
        ∀ Y : Finset V, IsVertexBlockageReachable G k Y → X ⊆ Y →
          (vertexFrontier G X).card ≤ (vertexFrontier G Y).card :=
  Iff.rfl

lemma isTightVertexBlockage_def {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (X : Finset V) :
    IsTightVertexBlockage G k X =
      (IsVertexBlockageReachable G k X ∧
        ∀ Y : Finset V, IsVertexBlockageReachable G k Y → X ⊆ Y →
          (vertexFrontier G X).card ≤ (vertexFrontier G Y).card) :=
  propext isTightVertexBlockage_iff

/-- A vertex-blockage reachable subset with empty vertex frontier is automatically tight. -/
theorem isTightVertexBlockage_of_card_vertexFrontier_eq_zero {V : Type u} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {X : Finset V} (hX : IsVertexBlockageReachable G k X)
    (hcard : (vertexFrontier G X).card = 0) : IsTightVertexBlockage G k X :=
  ⟨hX, fun _ _ _ ↦ by omega⟩

/-- The empty vertex subset is a tight vertex blockage at every width `k`. -/
theorem isTightVertexBlockage_empty {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsTightVertexBlockage G k ∅ :=
  isTightVertexBlockage_of_card_vertexFrontier_eq_zero (isVertexBlockageReachable_empty G k)
    (by simp)

/-- Any vertex-blockage reachable superset of a tight vertex blockage with frontier size at most
that of the blockage is itself tight and has the exact same frontier size. -/
theorem IsTightVertexBlockage.of_subset_card_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {X Y : Finset V} (hX : IsTightVertexBlockage G k X)
    (hY : IsVertexBlockageReachable G k Y) (hXY : X ⊆ Y)
    (hcard : (vertexFrontier G Y).card ≤ (vertexFrontier G X).card) :
    IsTightVertexBlockage G k Y ∧ (vertexFrontier G Y).card = (vertexFrontier G X).card := by
  have heq : (vertexFrontier G Y).card = (vertexFrontier G X).card :=
    le_antisymm hcard (hX.2 Y hY hXY)
  refine ⟨⟨hY, fun Z hZ hYZ ↦ ?_⟩, heq⟩
  rw [heq]
  exact hX.2 Z hZ (hXY.trans hYZ)

/-! ### Private helpers for Menger linkage extension -/

private lemma reachable_induce_mono {V : Type v} {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {u v : S} (p : (G.induce S).Walk u v) :
    (G.induce T).Reachable ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj _ ih =>
    exact (Adj.reachable (show (G.induce T).Adj ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ from hadj)).trans ih

private lemma reachable_induce_lift {V : Type v} {G : SimpleGraph V} {S T : Set V} {u v : S}
    (p : (G.induce S).Walk u v) (hp : ∀ z ∈ p.support, z.1 ∈ T) :
    (G.induce T).Reachable ⟨u.1, hp u (Walk.start_mem_support p)⟩
      ⟨v.1, hp v (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj p ih =>
    have hb : b.1 ∈ T := hp b (List.mem_cons_of_mem a (Walk.start_mem_support p))
    exact (Adj.reachable
      (show (G.induce T).Adj ⟨a.1, hp a (Walk.start_mem_support _)⟩ ⟨b.1, hb⟩ from hadj)).trans
      (ih fun z hz ↦ hp z (List.mem_cons_of_mem a hz))

private lemma card_filter_subtype_eq {V : Type v} [DecidableEq V] {W₀ F : Finset V}
    (hFW₀ : F ⊆ W₀) :
    (Finset.univ.filter fun u : (W₀ : Set V) ↦ u.1 ∈ F).card = F.card := by
  have himg : (Finset.univ.filter fun u : (W₀ : Set V) ↦ u.1 ∈ F).image Subtype.val = F := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
      Finset.mem_coe, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hFW₀ hx, hx⟩⟩
  calc
    (Finset.univ.filter fun u : (W₀ : Set V) ↦ u.1 ∈ F).card
        = ((Finset.univ.filter fun u : (W₀ : Set V) ↦ u.1 ∈ F).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ = F.card := congrArg Finset.card himg

private lemma frontier_card_le_separator {V : Type v} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {X Y : Finset V}
    (hX : IsTightVertexBlockage G k X) (hY : IsVertexBlockageReachable G k Y) (hXY : X ⊆ Y)
    {W₀ : Finset V} (hW₀ : W₀ = (Y \ X) ∪ vertexFrontier G X)
    (hW₀Y : W₀ ⊆ Y) (hfrX : vertexFrontier G X ⊆ W₀) (hfrY : vertexFrontier G Y ⊆ W₀)
    {A C S : Finset (W₀ : Set V)}
    (hA : A = Finset.univ.filter fun u : (W₀ : Set V) ↦ u.1 ∈ vertexFrontier G X)
    (hC : C = Finset.univ.filter fun u : (W₀ : Set V) ↦ u.1 ∈ vertexFrontier G Y)
    (hsep : ∀ u ∈ A, ∀ w ∈ C, ∀ p : (G.induce (W₀ : Set V)).Walk u w, ∃ z ∈ p.support, z ∈ S) :
    (vertexFrontier G X).card ≤ S.card := by
  classical
  by_contra hlt
  push Not at hlt
  let G₀ : SimpleGraph (W₀ : Set V) := G.induce (W₀ : Set V)
  let S_V : Finset V := S.image Subtype.val
  let R : Finset (W₀ : Set V) :=
    Finset.univ.filter fun w : (W₀ : Set V) ↦
      ∃ u ∈ A, ∃ p : G₀.Walk u w, ∀ z ∈ p.support, z ∉ S
  let R_V : Finset V := R.image Subtype.val
  let Z : Finset V := X ∪ S_V ∪ R_V
  have hXZ : X ⊆ Z := Finset.subset_union_left.trans Finset.subset_union_left
  have hS_VY : S_V ⊆ Y := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hW₀Y u.2
  have hR_VY : R_V ⊆ Y := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hW₀Y u.2
  have hZY : Z ⊆ Y := Finset.union_subset (Finset.union_subset hXY hS_VY) hR_VY
  have hfrZ : vertexFrontier G Z ⊆ S_V := by
    intro x hx
    by_contra hxS
    rcases mem_vertexFrontier_iff.mp hx with ⟨hxZ, y, hyZ, hadj⟩
    have hx_or : x ∈ X ∨ x ∈ R_V := by
      simp only [Z, Finset.mem_union] at hxZ
      tauto
    by_cases hyY : y ∈ Y
    · have hyX : y ∉ X := fun h ↦ hyZ (hXZ h)
      have hyW₀ : y ∈ W₀ := by
        rw [hW₀]
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyY, hyX⟩)
      have hyS : (⟨y, hyW₀⟩ : (W₀ : Set V)) ∉ S := fun h ↦
        hyZ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨y, hyW₀⟩, h, rfl⟩)))
      have hyR : (⟨y, hyW₀⟩ : (W₀ : Set V)) ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx_or with hxX | hxR
        · have hxfrX : x ∈ vertexFrontier G X := mem_vertexFrontier_iff.mpr ⟨hxX, y, hyX, hadj⟩
          have hxW₀ : x ∈ W₀ := hfrX hxfrX
          have hxA : (⟨x, hxW₀⟩ : (W₀ : Set V)) ∈ A := by
            rw [hA]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxfrX⟩
          have hxS' : (⟨x, hxW₀⟩ : (W₀ : Set V)) ∉ S := fun h ↦
            hxS (Finset.mem_image.mpr ⟨⟨x, hxW₀⟩, h, rfl⟩)
          have hadj₀ : G₀.Adj ⟨x, hxW₀⟩ ⟨y, hyW₀⟩ := hadj
          refine ⟨⟨x, hxW₀⟩, hxA, Walk.cons hadj₀ Walk.nil, ?_⟩
          intro z hz
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact hxS'
          · exact hyS
        · rcases Finset.mem_image.mp hxR with ⟨w, hwR, hwval⟩
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hwR
          rcases hwR with ⟨u, huA, p, hp⟩
          have hadj' : G₀.Adj w ⟨y, hyW₀⟩ := by
            change G.Adj w.1 y
            rw [hwval]
            exact hadj
          refine ⟨u, huA, p.concat hadj', ?_⟩
          intro z hz
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hp z hz
          · exact hyS
      exact hyZ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨y, hyW₀⟩, hyR, rfl⟩))
    · have hxfrY : x ∈ vertexFrontier G Y := mem_vertexFrontier_iff.mpr ⟨hZY hxZ, y, hyY, hadj⟩
      have hxW₀ : x ∈ W₀ := hfrY hxfrY
      have hxC : (⟨x, hxW₀⟩ : (W₀ : Set V)) ∈ C := by
        rw [hC]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxfrY⟩
      rcases hx_or with hxX | hxR
      · have hxfrX : x ∈ vertexFrontier G X := vertexFrontier_subset_of_subset hXY hxX hxfrY
        have hxA : (⟨x, hxW₀⟩ : (W₀ : Set V)) ∈ A := by
          rw [hA]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxfrX⟩
        rcases hsep ⟨x, hxW₀⟩ hxA ⟨x, hxW₀⟩ hxC Walk.nil with ⟨z, hz, hzS⟩
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact hxS (Finset.mem_image.mpr ⟨⟨x, hxW₀⟩, hzS, rfl⟩)
      · rcases Finset.mem_image.mp hxR with ⟨w, hwR, hwval⟩
        have hwC : w ∈ C := by
          have : w = ⟨x, hxW₀⟩ := Subtype.ext hwval
          rwa [this]
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hwR
        rcases hwR with ⟨u, huA, p, hp⟩
        rcases hsep u huA w hwC p with ⟨z, hz, hzS⟩
        exact hp z hz hzS
  have hcardZ : (vertexFrontier G Z).card < (vertexFrontier G X).card :=
    lt_of_le_of_lt ((Finset.card_le_card hfrZ).trans Finset.card_image_le) hlt
  have hZreach : IsVertexBlockageReachable G k Z :=
    hY.subset hZY (hcardZ.le.trans hX.1.card_vertexFrontier_le)
  exact (not_le_of_gt hcardZ) (hX.2 Z hZreach hXZ)

/-! ### Menger linkage extension of minor models -/

/-- If `X` is a tight vertex blockage at width `k` and `Y ⊇ X` is a vertex-blockage reachable
superset with the same vertex frontier cardinality, then any minor model of a finite graph `H` on
`|(vertexFrontier G X)|` vertices contained in `X` whose branch sets all meet `vertexFrontier G X`
can be extended to a minor model of `H` contained in `Y` whose branch sets all meet
`vertexFrontier G Y`. -/
theorem IsTightVertexBlockage.exists_minorModel_extension {W : Type u} {V : Type v}
    [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    {X Y : Finset V} {B : W → Set V}
    (hX : IsTightVertexBlockage G k X) (hY : IsVertexBlockageReachable G k Y)
    (hXY : X ⊆ Y) (hcard : (vertexFrontier G Y).card = (vertexFrontier G X).card)
    (hWcard : Fintype.card W = (vertexFrontier G X).card)
    (hB : IsMinorModel H G B) (hsub : ∀ w, B w ⊆ (X : Set V))
    (hfr : ∀ w, (B w ∩ (vertexFrontier G X : Set V)).Nonempty) :
    ∃ B' : W → Set V, IsMinorModel H G B' ∧ (∀ w, B' w ⊆ (Y : Set V)) ∧
      ∀ w, (B' w ∩ (vertexFrontier G Y : Set V)).Nonempty := by
  classical
  let W₀ : Finset V := (Y \ X) ∪ vertexFrontier G X
  have hW₀Y : W₀ ⊆ Y := Finset.union_subset Finset.sdiff_subset
    ((vertexFrontier_subset G X).trans hXY)
  have hfrX : vertexFrontier G X ⊆ W₀ := Finset.subset_union_right
  have hfrY : vertexFrontier G Y ⊆ W₀ := by
    intro u hu
    by_cases huX : u ∈ X
    · exact Finset.mem_union_right _ (vertexFrontier_subset_of_subset hXY huX hu)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨vertexFrontier_subset G Y hu, huX⟩)
  let G₀ : SimpleGraph (W₀ : Set V) := G.induce (W₀ : Set V)
  let A : Finset (W₀ : Set V) :=
    Finset.univ.filter fun u : (W₀ : Set V) ↦ u.1 ∈ vertexFrontier G X
  let C : Finset (W₀ : Set V) :=
    Finset.univ.filter fun u : (W₀ : Set V) ↦ u.1 ∈ vertexFrontier G Y
  have hAcard : A.card = (vertexFrontier G X).card := card_filter_subtype_eq hfrX
  obtain ⟨s, a, b, P, S, ha, hb, _, hint, hdisj, hsep, hScard⟩ :=
    exists_paths_setSeparator_card_eq (G := G₀) A C
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hmem : a i ∈ (P j).support := by
      rw [hij]
      exact Walk.start_mem_support (P j)
    exact List.disjoint_left.mp (hdisj hne) (Walk.start_mem_support (P i)) hmem
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    have hmem : b i ∈ (P j).support := by
      rw [hij]
      exact Walk.end_mem_support (P j)
    exact List.disjoint_left.mp (hdisj hne) (Walk.end_mem_support (P i)) hmem
  have hs_le : s ≤ (vertexFrontier G X).card := by
    have hsubC : Finset.univ.image b ⊆ C := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hb i
    calc
      s = (Finset.univ : Finset (Fin s)).card := (Fintype.card_fin s).symm
      _ = (Finset.univ.image b).card := (Finset.card_image_of_injective _ hb_inj).symm
      _ ≤ C.card := Finset.card_le_card hsubC
      _ = (vertexFrontier G Y).card := card_filter_subtype_eq hfrY
      _ = (vertexFrontier G X).card := hcard
  have hs_ge : (vertexFrontier G X).card ≤ s := by
    rw [← hScard]
    exact frontier_card_le_separator hX hY hXY rfl hW₀Y hfrX hfrY rfl rfl hsep
  have hs_eq : s = (vertexFrontier G X).card := le_antisymm hs_le hs_ge
  have ha_surj : ∀ u ∈ A, ∃ i : Fin s, a i = u := by
    have himgA : Finset.univ.image a = A := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact ha i
      · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin,
          hAcard, hs_eq]
    intro u hu
    rw [← himgA] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hclean : ∀ (i : Fin s), ∀ v ∈ (P i).support, v.1 ∈ X → v = a i := by
    intro i v hv hvX
    have hvfrX : v.1 ∈ vertexFrontier G X := by
      have hvW₀ : v.1 ∈ (Y \ X) ∪ vertexFrontier G X := v.2
      rcases Finset.mem_union.mp hvW₀ with hdiff | hfr'
      · exact ((Finset.mem_sdiff.mp hdiff).2 hvX).elim
      · exact hfr'
    have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvfrX⟩
    by_contra hva
    by_cases hvb : v = b i
    · rcases ha_surj v hvA with ⟨j, hj⟩
      have hne : i ≠ j := fun h ↦ hva (hj.symm.trans (congrArg a h.symm))
      exact List.disjoint_left.mp (hdisj hne) hv (hj ▸ Walk.start_mem_support (P j))
    · exact (hint i v hv hva hvb).1 hvA
  let r : W → V := fun w ↦ (hfr w).choose
  have hrB : ∀ w, r w ∈ B w := fun w ↦ (hfr w).choose_spec.1
  have hrfr : ∀ w, r w ∈ vertexFrontier G X := fun w ↦ (hfr w).choose_spec.2
  have hidx_exists : ∀ w, ∃ i : Fin s, a i = ⟨r w, hfrX (hrfr w)⟩ := fun w ↦
    ha_surj ⟨r w, hfrX (hrfr w)⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrfr w⟩)
  let idx : W → Fin s := fun w ↦ (hidx_exists w).choose
  have hidx_spec : ∀ w, a (idx w) = ⟨r w, hfrX (hrfr w)⟩ := fun w ↦ (hidx_exists w).choose_spec
  have hidx_inj : Function.Injective idx := by
    intro w₁ w₂ h
    by_contra hne
    have hr_eq : r w₁ = r w₂ := by
      have h1 := congrArg Subtype.val (hidx_spec w₁)
      have h2 := congrArg Subtype.val (hidx_spec w₂)
      rw [h] at h1
      exact h1.symm.trans h2
    exact Set.disjoint_left.mp (hB.disjoint hne) (hrB w₁) (hr_eq ▸ hrB w₂)
  have hidx_bij : Function.Bijective idx :=
    (Fintype.bijective_iff_injective_and_card idx).mpr
      ⟨hidx_inj, by rw [Fintype.card_fin, hWcard, hs_eq]⟩
  let e : W ≃ Fin s := Equiv.ofBijective idx hidx_bij
  have he_val : ∀ w, (a (e w)).1 = r w := fun w ↦ congrArg Subtype.val (hidx_spec w)
  let B' : W → Set V := fun w ↦ B w ∪ {x : V | ∃ z ∈ (P (e w)).support, z.1 = x}
  refine ⟨B', ?_, ?_, ?_⟩
  · refine (isMinorModel_iff H G B').mpr ⟨?_, ?_, ?_, ?_⟩
    · intro w
      exact ⟨r w, Or.inl (hrB w)⟩
    · intro w
      have hbase : r w ∈ B' w := Or.inl (hrB w)
      have hreach : ∀ u : B' w, (G.induce (B' w)).Reachable ⟨r w, hbase⟩ u := by
        rintro ⟨x, hx | ⟨z, hz, rfl⟩⟩
        · obtain ⟨q⟩ := (hB.connected w).preconnected ⟨r w, hrB w⟩ ⟨x, hx⟩
          exact reachable_induce_mono Set.subset_union_left q
        · let q := (P (e w)).takeUntil z hz
          have hq_sub : ∀ y ∈ q.support, y.1 ∈ B' w := fun y hy ↦
            Or.inr ⟨y, Walk.support_takeUntil_subset_support (P (e w)) hz hy, rfl⟩
          have hstart : (⟨(a (e w)).1, hq_sub _ (Walk.start_mem_support q)⟩ : B' w) =
              ⟨r w, hbase⟩ := Subtype.ext (he_val w)
          exact hstart ▸ reachable_induce_lift q hq_sub
      have : Nonempty (B' w) := ⟨⟨r w, hbase⟩⟩
      exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
    · intro w₁ w₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases hx₁ with hx₁ | ⟨z₁, hz₁, rfl⟩
      · rcases hx₂ with hx₂ | ⟨z₂, hz₂, rfl⟩
        · exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
        · have hz₂_eq : z₂ = a (e w₂) := hclean (e w₂) z₂ hz₂ (hsub w₁ hx₁)
          have hmem : z₂.1 ∈ B w₂ := by
            rw [hz₂_eq, he_val w₂]
            exact hrB w₂
          exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hmem
      · rcases hx₂ with hx₂ | ⟨z₂, hz₂, hval⟩
        · have hz₁_eq : z₁ = a (e w₁) := hclean (e w₁) z₁ hz₁ (hsub w₂ hx₂)
          have hmem : z₁.1 ∈ B w₁ := by
            rw [hz₁_eq, he_val w₁]
            exact hrB w₁
          exact Set.disjoint_left.mp (hB.disjoint hne) hmem hx₂
        · have hz_eq : z₁ = z₂ := Subtype.ext hval.symm
          exact List.disjoint_left.mp (hdisj (e.injective.ne hne)) hz₁ (hz_eq ▸ hz₂)
    · intro w₁ w₂ hadj
      rcases hB.exists_adj hadj with ⟨x, hx, y, hy, hxy⟩
      exact ⟨x, Or.inl hx, y, Or.inl hy, hxy⟩
  · intro w x hx
    rcases hx with hx | ⟨z, _, rfl⟩
    · exact hXY (hsub w hx)
    · exact hW₀Y z.2
  · intro w
    have hbC : (b (e w)).1 ∈ vertexFrontier G Y := by
      have h := hb (e w)
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    exact ⟨(b (e w)).1, Or.inr ⟨b (e w), Walk.end_mem_support (P (e w)), rfl⟩, hbC⟩

/-! ### Non-vacuity witness -/

/-- In the complete graph `K₃`, the singleton vertex set `{0}` is a tight vertex blockage
at width `1`. -/
theorem isTightVertexBlockage_completeGraph_fin3 :
    IsTightVertexBlockage (completeGraph (Fin 3)) 1 ({0} : Finset (Fin 3)) := by
  have hfr0 : (vertexFrontier (completeGraph (Fin 3)) ({0} : Finset (Fin 3))).card ≤ 1 := by
    calc
      (vertexFrontier (completeGraph (Fin 3)) ({0} : Finset (Fin 3))).card
          ≤ ({0} : Finset (Fin 3)).card := Finset.card_le_card (vertexFrontier_subset _ _)
      _ = 1 := Finset.card_singleton 0
  have hreach : IsVertexBlockageReachable (completeGraph (Fin 3)) 1 ({0} : Finset (Fin 3)) := by
    simpa using (isVertexBlockageReachable_empty (completeGraph (Fin 3)) 1).insert 0
      (by simpa using hfr0)
  refine ⟨hreach, fun Y hY h0Y ↦ ?_⟩
  by_cases hYuniv : Y = Finset.univ
  · subst hYuniv
    exact ((not_hasVertexCrusade_completeGraph_fin 1)
      ((isVertexBlockageReachable_univ_iff _ _).mp hY)).elim
  · obtain ⟨z, hzY⟩ : ∃ z : Fin 3, z ∉ Y := by
      by_contra hall
      push Not at hall
      exact hYuniv (Finset.eq_univ_iff_forall.mpr hall)
    have h0mem : (0 : Fin 3) ∈ Y := h0Y (Finset.mem_singleton_self 0)
    have h0fr : (0 : Fin 3) ∈ vertexFrontier (completeGraph (Fin 3)) Y :=
      mem_vertexFrontier_iff.mpr ⟨h0mem, z, hzY, fun h ↦ hzY (h ▸ h0mem)⟩
    exact hfr0.trans (Finset.one_le_card.mpr ⟨0, h0fr⟩)

end PaperLib.SimpleGraph
