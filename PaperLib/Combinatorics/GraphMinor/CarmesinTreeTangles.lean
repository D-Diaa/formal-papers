module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TightSeparationTree

/-!
# Carmesin--Hamann--Miraftab Canonical Tree of Tangles

Pure-proof under standard Lean axioms of the Carmesin--Hamann--Miraftab canonical tree-of-tangles
theorem for connected
locally finite simple graphs:

1. **Tangle closure, symmetry, and tightness**: monotonicity under `SimpleGraph.TSepLe`, join
   closure under `SimpleGraph.sepSup`, $\mathrm{Aut}(G)$-equivariance, and tightness of every
   minimum-order separation distinguishing two $m$-tangles.
2. **Canonical level-by-level nested separation system**: inductive construction of an
   $\mathrm{Aut}(G)$-invariant, symmetric, nested set of efficient distinguishers by choosing
   minimum-crossing-number distinguishers at each order $\ell < k$, uncrossing against previous
   levels and within level $\ell$ via crossing-number submodularity.
3. **Canonical tree of tangles**: converting the canonical nested family into a canonical tight
   distinct tree decomposition via `SimpleGraph.exists_canonicalTreeDecomposition_of_nested_tight`
   (or the trivial one-bag decomposition when the family is empty).

## Main declarations

* `SimpleGraph.IsTangle.mem_of_sepLe`, `SimpleGraph.IsTangle.sepSup_mem`,
  `SimpleGraph.IsTangle.exists_distinguishes_of_ne`, `SimpleGraph.tangleMap`
* `SimpleGraph.IsMinDistOrder`, `SimpleGraph.isTightSeparation_of_minDistOrder`
* `SimpleGraph.carmesin_exists_isCanonicalTreeOfTangles_proof`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Tangle Closure, Symmetry, and Tightness of Efficient Distinguishers -/

section TangleProperties

variable {V W : Type*}

private lemma IsSeparation.edge_subset_left_or_right {G : SimpleGraph V} {A B : Set V}
    (h : G.IsSeparation A B) {u v : V} (hadj : G.Adj u v) :
    (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · exact .inl ⟨huA, hvA⟩
  · have hvB := (h.mem_left_or_right v).resolve_left hvA
    exact .inr ⟨by by_contra huB; exact h.2 ⟨huA, huB⟩ ⟨hvB, hvA⟩ hadj, hvB⟩
  · have huB := (h.mem_left_or_right u).resolve_left huA
    exact .inr ⟨huB, by by_contra hvB; exact h.2 ⟨hvA, hvB⟩ ⟨huB, huA⟩ hadj.symm⟩
  · exact .inr ⟨(h.mem_left_or_right u).resolve_left huA,
      (h.mem_left_or_right v).resolve_left hvA⟩

private lemma enat_le_of_add_eq {a b : ℕ∞} {ℓ j : ℕ}
    (hsum : a + b = (ℓ : ℕ∞) + j) (hb : (j : ℕ∞) ≤ b) : a ≤ ℓ := by
  cases a with
  | top =>
    rw [top_add] at hsum
    exact (ENat.top_ne_natCast _ (hsum.trans (Nat.cast_add ℓ j).symm)).elim
  | coe na =>
    cases b with
    | top =>
      rw [add_top] at hsum
      exact (ENat.top_ne_natCast _ (hsum.trans (Nat.cast_add ℓ j).symm)).elim
    | coe nb =>
      have h1 : na + nb = ℓ + j := Nat.cast_injective (by simpa [Nat.cast_add] using hsum)
      have h2 : j ≤ nb := Nat.cast_le.mp hb
      exact Nat.cast_le.mpr (by omega)

/-- Downward closure of tangles under `SimpleGraph.TSepLe`. -/
theorem IsTangle.mem_of_sepLe {G : SimpleGraph V} {m : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle m 𝒯) {s t : Set V × Set V} (hs : s ∈ 𝒯)
    (ht : G.IsSeparation t.1 t.2) (hord : (t.1 ∩ t.2).encard < m) (hle : TSepLe t s) :
    t ∈ 𝒯 := by
  refine (hT.2.1 t.1 t.2 ht hord).resolve_right fun htsw ↦ ?_
  have hs_sep := (hT.1 s hs).1
  refine hT.2.2 s hs t.swap htsw t.swap htsw ⟨?_, fun u v hadj ↦ ?_⟩
  · ext x; simp only [Set.mem_union, Prod.fst_swap, Set.mem_univ, iff_true]
    exact (hs_sep.mem_left_or_right x).imp (fun h ↦ .inl h) (fun h ↦ hle.2 h)
  · rcases hs_sep.edge_subset_left_or_right hadj with h1 | h2
    · exact .inl h1
    · exact .inr (.inl ⟨hle.2 h2.1, hle.2 h2.2⟩)

/-- Join closure of tangles under `SimpleGraph.sepSup`. -/
theorem IsTangle.sepSup_mem {G : SimpleGraph V} {m : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle m 𝒯) {s t : Set V × Set V} (hs : s ∈ 𝒯) (ht : t ∈ 𝒯)
    (hord : ((sepSup s t).1 ∩ (sepSup s t).2).encard < m) : sepSup s t ∈ 𝒯 := by
  have hs_sep := (hT.1 s hs).1
  have ht_sep := (hT.1 t ht).1
  have hsup := hs_sep.sepSup ht_sep
  refine (hT.2.1 (sepSup s t).1 (sepSup s t).2 hsup hord).resolve_right fun hsw ↦ ?_
  refine hT.2.2 s hs t ht (sepSup s t).swap hsw ⟨?_, fun u v hadj ↦ ?_⟩
  · ext x; simp only [Set.mem_union, Prod.fst_swap, sepSup_snd, Set.mem_inter_iff,
      Set.mem_univ, iff_true]
    have h1 := hs_sep.mem_left_or_right x
    have h2 := ht_sep.mem_left_or_right x
    tauto
  · rcases hs_sep.edge_subset_left_or_right hadj with h1 | h1
    · exact .inl h1
    · rcases ht_sep.edge_subset_left_or_right hadj with h2 | h2
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)

/-- Distinct `m`-tangles are distinguished by some separation of order `< m`. -/
theorem IsTangle.exists_distinguishes_of_ne {G : SimpleGraph V} {m : ℕ}
    {𝒯₁ 𝒯₂ : Set (Set V × Set V)} (hT₁ : G.IsTangle m 𝒯₁) (hT₂ : G.IsTangle m 𝒯₂)
    (hne : 𝒯₁ ≠ 𝒯₂) :
    ∃ s : Set V × Set V, G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard < m ∧
      DistinguishesTangles s.1 s.2 𝒯₁ 𝒯₂ := by
  by_contra hno
  push Not at hno
  apply hne
  ext ⟨A, B⟩
  constructor
  · intro h1
    obtain ⟨hsep, hord⟩ := hT₁.1 (A, B) h1
    exact (hT₂.2.1 A B hsep hord).resolve_right fun h2 ↦ hno (A, B) hsep hord (.inl ⟨h1, h2⟩)
  · intro h2
    obtain ⟨hsep, hord⟩ := hT₂.1 (A, B) h2
    exact (hT₁.2.1 A B hsep hord).resolve_right fun h1 ↦ hno (A, B) hsep hord (.inr ⟨h1, h2⟩)

/-- Image of a tangle along a graph isomorphism. -/
def tangleMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (𝒯 : Set (Set V × Set V)) : Set (Set W × Set W) := sepMap e '' 𝒯

@[simp, grind =]
lemma mem_tangleMap_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {𝒯 : Set (Set V × Set V)} {s : Set W × Set W} :
    s ∈ tangleMap e 𝒯 ↔ sepMap e.symm s ∈ 𝒯 :=
  ⟨fun ⟨t, ht, h⟩ ↦ by rw [← h, sepMap_symm_apply]; exact ht,
    fun h ↦ ⟨sepMap e.symm s, h, sepMap_apply_symm e s⟩⟩

theorem IsTangle.tangleMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {m : ℕ}
    {𝒯 : Set (Set V × Set V)} (hT : G.IsTangle m 𝒯) :
    H.IsTangle m (SimpleGraph.tangleMap e 𝒯) := by
  refine ⟨?_, fun A B hsep hord ↦ ?_, fun p₁ h₁ p₂ h₂ p₃ h₃ hcov ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hsep, hord⟩ := hT.1 s hs
    exact ⟨hsep.sepMap e, by rw [sepMap_encard_inter]; exact hord⟩
  · have hsep' := hsep.sepMap (s := (A, B)) e.symm
    have hord' : ((sepMap e.symm (A, B)).1 ∩ (sepMap e.symm (A, B)).2).encard < m := by
      rw [sepMap_encard_inter]; exact hord
    rcases hT.2.1 _ _ hsep' hord' with h | h
    · exact .inl (mem_tangleMap_iff e |>.mpr h)
    · exact .inr (mem_tangleMap_iff e |>.mpr h)
  · obtain ⟨q₁, hq₁, rfl⟩ := h₁
    obtain ⟨q₂, hq₂, rfl⟩ := h₂
    obtain ⟨q₃, hq₃, rfl⟩ := h₃
    refine hT.2.2 q₁ hq₁ q₂ hq₂ q₃ hq₃ ⟨?_, fun u v hadj ↦ ?_⟩
    · ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
      have hx : e x ∈ (sepMap e q₁).1 ∪ (sepMap e q₂).1 ∪ (sepMap e q₃).1 :=
        hcov.1.symm ▸ Set.mem_univ (e x)
      simp only [Set.mem_union, sepMap_fst, Set.mem_image] at hx
      rcases hx with (⟨a, ha, heq⟩ | ⟨a, ha, heq⟩) | ⟨a, ha, heq⟩
      · exact .inl (.inl (e.injective heq ▸ ha))
      · exact .inl (.inr (e.injective heq ▸ ha))
      · exact .inr (e.injective heq ▸ ha)
    · rcases hcov.2 (e.map_rel_iff.mpr hadj) with
        ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ | ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ | ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
      · exact .inl ⟨e.injective h1 ▸ ha, e.injective h2 ▸ hb⟩
      · exact .inr (.inl ⟨e.injective h1 ▸ ha, e.injective h2 ▸ hb⟩)
      · exact .inr (.inr ⟨e.injective h1 ▸ ha, e.injective h2 ▸ hb⟩)

theorem distinguishesTangles_tangleMap_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {s : Set V × Set V} {𝒯₁ 𝒯₂ : Set (Set V × Set V)} :
    DistinguishesTangles (sepMap e s).1 (sepMap e s).2 (tangleMap e 𝒯₁) (tangleMap e 𝒯₂) ↔
      DistinguishesTangles s.1 s.2 𝒯₁ 𝒯₂ := by
  have hmem : ∀ (u : Set V × Set V) (𝒯 : Set (Set V × Set V)),
      sepMap e u ∈ tangleMap e 𝒯 ↔ u ∈ 𝒯 := fun u 𝒯 ↦ by
    rw [mem_tangleMap_iff, sepMap_symm_apply]
  have h1 : ((sepMap e s).1, (sepMap e s).2) = sepMap e s := rfl
  have h2 : ((sepMap e s).2, (sepMap e s).1) = sepMap e s.swap := rfl
  simp only [distinguishesTangles_iff, h1, h2, hmem]; rfl

/-- `IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂` states that `𝒯₁, 𝒯₂` are `m`-tangles whose minimum distinguishing
separation order is `ℓ`. -/
def IsMinDistOrder (G : SimpleGraph V) (m ℓ : ℕ) (𝒯₁ 𝒯₂ : Set (Set V × Set V)) : Prop :=
  G.IsTangle m 𝒯₁ ∧ G.IsTangle m 𝒯₂ ∧
  (∃ s : Set V × Set V, G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard = ℓ ∧
    DistinguishesTangles s.1 s.2 𝒯₁ 𝒯₂) ∧
  ∀ ⦃A B : Set V⦄, G.IsSeparation A B → DistinguishesTangles A B 𝒯₁ 𝒯₂ →
    (ℓ : ℕ∞) ≤ (A ∩ B).encard

@[simp, grind =]
lemma isMinDistOrder_iff {G : SimpleGraph V} {m ℓ : ℕ} {𝒯₁ 𝒯₂ : Set (Set V × Set V)} :
    IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂ ↔
      G.IsTangle m 𝒯₁ ∧ G.IsTangle m 𝒯₂ ∧
      (∃ s : Set V × Set V, G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard = ℓ ∧
        DistinguishesTangles s.1 s.2 𝒯₁ 𝒯₂) ∧
      ∀ ⦃A B : Set V⦄, G.IsSeparation A B → DistinguishesTangles A B 𝒯₁ 𝒯₂ →
        (ℓ : ℕ∞) ≤ (A ∩ B).encard := Iff.rfl

theorem IsMinDistOrder.symm {G : SimpleGraph V} {m ℓ : ℕ} {𝒯₁ 𝒯₂ : Set (Set V × Set V)}
    (h : IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂) : IsMinDistOrder G m ℓ 𝒯₂ 𝒯₁ := by
  obtain ⟨h1, h2, ⟨s, hsep, hc, hd⟩, hmin⟩ := h
  refine ⟨h2, h1, ⟨s, hsep, hc, hd.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩)⟩,
    fun A B hAB hABd ↦
      hmin hAB (hABd.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩))⟩

theorem IsMinDistOrder.lt {G : SimpleGraph V} {m ℓ : ℕ} {𝒯₁ 𝒯₂ : Set (Set V × Set V)}
    (h : IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂) : ℓ < m := by
  obtain ⟨h1, -, ⟨s, -, hc, hd⟩, -⟩ := h
  have hlt : (s.1 ∩ s.2).encard < m :=
    hd.elim (fun h ↦ h1.encard_lt h.1) (fun h ↦ by simpa [Set.inter_comm] using h1.encard_lt h.1)
  rw [hc] at hlt
  exact Nat.cast_lt.mp hlt

theorem IsMinDistOrder.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {m ℓ : ℕ} {𝒯₁ 𝒯₂ : Set (Set V × Set V)} (h : IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂) :
    IsMinDistOrder H m ℓ (tangleMap e 𝒯₁) (tangleMap e 𝒯₂) := by
  obtain ⟨h1, h2, ⟨s, hsep, hc, hd⟩, hmin⟩ := h
  refine ⟨h1.tangleMap e, h2.tangleMap e,
    ⟨sepMap e s, hsep.sepMap e, by rw [sepMap_encard_inter]; exact hc,
      (distinguishesTangles_tangleMap_iff e).mpr hd⟩,
    fun A B hAB hABd ↦ ?_⟩
  have hpre := hmin (hAB.sepMap (s := (A, B)) e.symm)
    ((distinguishesTangles_tangleMap_iff e).mp (by simpa [sepMap_apply_symm] using hABd))
  rw [← sepMap_encard_inter e.symm (A, B)]
  exact hpre

theorem exists_isMinDistOrder_of_ne {G : SimpleGraph V} {m : ℕ} {𝒯₁ 𝒯₂ : Set (Set V × Set V)}
    (hT₁ : G.IsTangle m 𝒯₁) (hT₂ : G.IsTangle m 𝒯₂) (hne : 𝒯₁ ≠ 𝒯₂) :
    ∃ ℓ < m, IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂ := by
  classical
  have hex : ∃ n : ℕ, ∃ s : Set V × Set V, G.IsSeparation s.1 s.2 ∧
      (s.1 ∩ s.2).encard = n ∧ DistinguishesTangles s.1 s.2 𝒯₁ 𝒯₂ := by
    obtain ⟨s, hsep, hord, hd⟩ := hT₁.exists_distinguishes_of_ne hT₂ hne
    cases hc : (s.1 ∩ s.2).encard with
    | top => simp [hc] at hord
    | coe n => exact ⟨n, s, hsep, hc, hd⟩
  let ℓ := Nat.find hex
  have hℓ_spec := Nat.find_spec hex
  have hmin : IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂ := by
    refine ⟨hT₁, hT₂, hℓ_spec, fun A B hAB hd ↦ ?_⟩
    cases hc : (A ∩ B).encard with
    | top => exact le_top
    | coe n => exact Nat.cast_le.mpr (Nat.find_min' hex ⟨(A, B), hAB, hc, hd⟩)
  exact ⟨ℓ, hmin.lt, hmin⟩

private lemma exists_full_componentCompl_of_minDistOrder {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {m ℓ : ℕ} {𝒯₁ 𝒯₂ : Set (Set V × Set V)}
    (hmin : IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂) {A B : Set V}
    (hAB₁ : (A, B) ∈ 𝒯₁) (hBA₂ : (B, A) ∈ 𝒯₂) (hcard : (A ∩ B).encard = ℓ) :
    ∃ C : G.ComponentCompl (A ∩ B), (C : Set V) ⊆ B \ A ∧ ∀ s ∈ A ∩ B, ∃ v ∈ C, G.Adj s v := by
  classical
  obtain ⟨hT₁, hT₂, -, hle_min⟩ := hmin
  have hsep : G.IsSeparation A B := (hT₁.1 (A, B) hAB₁).1
  have hord : (A ∩ B).encard < m := hT₁.encard_lt hAB₁
  have hSfin : (A ∩ B).Finite := Set.encard_lt_top_iff.mp (hord.trans_le le_top)
  have _ : Finite (G.ComponentCompl (A ∩ B)) := finite_componentCompl_of_finite hconn hSfin
  let S : Set V := A ∩ B
  have hsep_of_union : ∀ (F : Finset (G.ComponentCompl S)),
      let U : Set V := ⋃ C ∈ F, (C : Set V)
      G.IsSeparation (Uᶜ) (S ∪ U) ∧ (Uᶜ ∩ (S ∪ U)) ⊆ S := by
    intro F U
    have hUS_disj : Disjoint U S := Set.disjoint_left.mpr fun x hxU hxS ↦ by
      obtain ⟨C, -, hxC⟩ := Set.mem_iUnion₂.mp hxU
      exact C.notMem_of_mem hxC hxS
    refine ⟨⟨?_, fun u hu v hv hadj ↦ ?_⟩, fun x ⟨hx1, hx2⟩ ↦ hx2.resolve_right hx1⟩
    · ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
    · have hvU : v ∈ U := by
        rcases hv.1 with hvS | hvU
        · exact (hv.2 (fun h ↦ Set.disjoint_left.mp hUS_disj h hvS)).elim
        · exact hvU
      have huNotU : u ∉ U := hu.1
      have huNotS : u ∉ S := fun huS ↦ hu.2 (.inl huS)
      obtain ⟨C, hCF, hvC⟩ := Set.mem_iUnion₂.mp hvU
      exact huNotU (Set.mem_biUnion hCF (C.mem_of_adj v u hvC huNotS hadj.symm))
  have hfind_comp : ∀ (F : Finset (G.ComponentCompl S)),
      ((⋃ C ∈ F, (C : Set V))ᶜ, S ∪ ⋃ C ∈ F, (C : Set V)) ∈ 𝒯₁ →
      ∃ C ∈ F, ((C : Set V)ᶜ, S ∪ (C : Set V)) ∈ 𝒯₁ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro hmem
      have hne := hT₁.right_nonempty hmem
      simp at hne
    | @insert C F' _ ih =>
      intro hmem
      let X : Set V := (C : Set V)
      let Y : Set V := ⋃ D ∈ F', (D : Set V)
      have hXY_eq : (⋃ D ∈ insert C F', (D : Set V)) = X ∪ Y := by
        ext v; simp [X, Y]
      have hsepX := hsep_of_union {C}
      have hsepY := hsep_of_union F'
      have hXeq : (⋃ D ∈ ({C} : Finset _), (D : Set V)) = X := by ext v; simp [X]
      rw [hXeq] at hsepX
      have hordX : ((S ∪ X) ∩ Xᶜ).encard < m := by
        rw [Set.inter_comm]
        exact (Set.encard_le_encard hsepX.2).trans_lt hord
      have hordY : ((S ∪ Y) ∩ Yᶜ).encard < m := by
        rw [Set.inter_comm]
        exact (Set.encard_le_encard hsepY.2).trans_lt hord
      rcases hT₁.2.1 (S ∪ X) Xᶜ hsepX.1.symm hordX with hSX | hXc
      · rcases hT₁.2.1 (S ∪ Y) Yᶜ hsepY.1.symm hordY with hSY | hYc
        · exfalso
          refine hT₁.2.2 _ hmem _ hSX _ hSY ⟨?_, fun u v hadj ↦ ?_⟩
          · ext x; rw [hXY_eq]
            simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
          · by_cases huX : u ∈ X
            · have hvSX : v ∈ S ∪ X := by
                by_cases hvS : v ∈ S
                · exact .inl hvS
                · exact .inr (C.mem_of_adj u v huX hvS hadj)
              exact .inr (.inl ⟨.inr huX, hvSX⟩)
            · by_cases hvX : v ∈ X
              · have huSX : u ∈ S ∪ X := by
                  by_cases huS : u ∈ S
                  · exact .inl huS
                  · exact .inr (C.mem_of_adj v u hvX huS hadj.symm)
                exact .inr (.inl ⟨huSX, .inr hvX⟩)
              · by_cases huY : u ∈ Y
                · have hvSY : v ∈ S ∪ Y := by
                    by_cases hvS : v ∈ S
                    · exact .inl hvS
                    · obtain ⟨D, hDF', huD⟩ := Set.mem_iUnion₂.mp huY
                      exact .inr (Set.mem_biUnion hDF' (D.mem_of_adj u v huD hvS hadj))
                  exact .inr (.inr ⟨.inr huY, hvSY⟩)
                · by_cases hvY : v ∈ Y
                  · have huSY : u ∈ S ∪ Y := by
                      by_cases huS : u ∈ S
                      · exact .inl huS
                      · obtain ⟨D, hDF', hvD⟩ := Set.mem_iUnion₂.mp hvY
                        exact .inr (Set.mem_biUnion hDF' (D.mem_of_adj v u hvD huS hadj.symm))
                    exact .inr (.inr ⟨huSY, .inr hvY⟩)
                  · exact .inl ⟨by rw [hXY_eq]; simp [huX, huY], by rw [hXY_eq]; simp [hvX, hvY]⟩
        · obtain ⟨D, hDF', hDmem⟩ := ih hYc
          exact ⟨D, Finset.mem_insert_of_mem hDF', hDmem⟩
      · exact ⟨C, Finset.mem_insert_self C F', hXc⟩
  have hFBfin : {C : G.ComponentCompl S | (C : Set V) ⊆ B \ A}.Finite := Set.toFinite _
  let FB : Finset (G.ComponentCompl S) := hFBfin.toFinset
  have hFB_union : (⋃ C ∈ FB, (C : Set V)) = B \ A := by
    ext v
    simp only [FB, hFBfin.mem_toFinset, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨C, hCB, hvC⟩; exact hCB hvC
    · intro hvBA
      have hvNotS : v ∉ S := fun h ↦ hvBA.2 h.1
      refine ⟨G.componentComplMk hvNotS, ?_, G.componentComplMk_mem hvNotS⟩
      rcases hsep.componentCompl_subset_left_or_right (G.componentComplMk hvNotS) with hL | hR
      · exact (hvBA.2 (hL (G.componentComplMk_mem hvNotS)).1).elim
      · exact hR
  have hcompl_eq : (⋃ C ∈ FB, (C : Set V))ᶜ = A := by
    rw [hFB_union]; ext v
    have hcov := hsep.mem_left_or_right v
    simp only [Set.mem_compl_iff, Set.mem_sdiff]; tauto
  have hunion_eq : S ∪ (⋃ C ∈ FB, (C : Set V)) = B := by
    rw [hFB_union]; ext v
    simp only [S, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  obtain ⟨C, hCFB, hCmem⟩ := hfind_comp FB (by rwa [hcompl_eq, hunion_eq])
  have hCsub : (C : Set V) ⊆ B \ A := hFBfin.mem_toFinset.mp hCFB
  let S₂ : Set V := {s ∈ S | ∃ u ∈ C, G.Adj s u}
  have hS₂_sub : S₂ ⊆ S := Set.sep_subset _ _
  have hS₂_sep : G.IsSeparation (C : Set V)ᶜ (S₂ ∪ (C : Set V)) := by
    refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
    · ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
    · have hvC : v ∈ C := hv.1.resolve_left fun hvS₂ ↦ hv.2 (C.notMem_of_mem · (hS₂_sub hvS₂))
      have huNotC : u ∉ C := hu.1
      have huNotS₂ : u ∉ S₂ := fun h ↦ hu.2 (.inl h)
      by_cases huS : u ∈ S
      · exact huNotS₂ ⟨huS, v, hvC, hadj⟩
      · exact huNotC (C.mem_of_adj v u hvC huS hadj.symm)
  have hS₂_inter : (C : Set V)ᶜ ∩ (S₂ ∪ (C : Set V)) = S₂ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ hx2.resolve_right hx1,
      fun hx ↦ ⟨fun hxC ↦ C.notMem_of_mem hxC (hS₂_sub hx), .inl hx⟩⟩
  have hS₂_ord : ((C : Set V)ᶜ ∩ (S₂ ∪ (C : Set V))).encard < m := by
    rw [hS₂_inter]; exact (Set.encard_le_encard hS₂_sub).trans_lt hord
  have hS₂_in1 : ((C : Set V)ᶜ, S₂ ∪ (C : Set V)) ∈ 𝒯₁ := by
    refine (hT₁.2.1 _ _ hS₂_sep hS₂_ord).resolve_right fun hsw ↦ ?_
    refine hT₁.2.2 _ hCmem _ hsw _ hsw ⟨?_, fun u v hadj ↦ ?_⟩
    · ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
    · by_cases huC : u ∈ C
      · have hvS₂ : v ∈ S₂ ∪ (C : Set V) := by
          by_cases hvS : v ∈ S
          · exact .inl ⟨hvS, u, huC, hadj.symm⟩
          · exact .inr (C.mem_of_adj u v huC hvS hadj)
        exact .inr (.inl ⟨.inr huC, hvS₂⟩)
      · by_cases hvC : v ∈ C
        · have huS₂ : u ∈ S₂ ∪ (C : Set V) := by
            by_cases huS : u ∈ S
            · exact .inl ⟨huS, v, hvC, hadj⟩
            · exact .inr (C.mem_of_adj v u hvC huS hadj.symm)
          exact .inr (.inl ⟨huS₂, .inr hvC⟩)
        · exact .inl ⟨huC, hvC⟩
  have hS₂_in2 : (S₂ ∪ (C : Set V), (C : Set V)ᶜ) ∈ 𝒯₂ := by
    refine hT₂.mem_of_sepLe hBA₂ hS₂_sep.symm (by rwa [Set.inter_comm]) ⟨?_, ?_⟩
    · exact Set.union_subset (hS₂_sub.trans Set.inter_subset_right) (hCsub.trans Set.sdiff_subset)
    · intro x hxA hxC; exact (hCsub hxC).2 hxA
  have hge : (ℓ : ℕ∞) ≤ S₂.encard := by
    rw [← hS₂_inter]; exact hle_min hS₂_sep (.inl ⟨hS₂_in1, hS₂_in2⟩)
  rw [← hcard] at hge
  have hS₂_eq : S₂ = S := by
    refine Set.eq_of_subset_of_ncard_le hS₂_sub ?_ hSfin
    have hS₂fin : S₂.Finite := hSfin.subset hS₂_sub
    rw [← hSfin.cast_ncard_eq, ← hS₂fin.cast_ncard_eq] at hge
    exact Nat.cast_le.mp hge
  refine ⟨C, hCsub, fun s hs ↦ ?_⟩
  have hsS : s ∈ S := hs
  rw [← hS₂_eq] at hsS
  exact hsS.2

/-- Every minimum-order separation distinguishing two $m$-tangles in a connected locally finite
graph is tight. -/
theorem isTightSeparation_of_minDistOrder {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {m ℓ : ℕ} {𝒯₁ 𝒯₂ : Set (Set V × Set V)}
    (hmin : IsMinDistOrder G m ℓ 𝒯₁ 𝒯₂) {A B : Set V}
    (hsep : G.IsSeparation A B) (hcard : (A ∩ B).encard = ℓ)
    (hdist : DistinguishesTangles A B 𝒯₁ 𝒯₂) : G.IsTightSeparation A B := by
  have hcast : ∀ {S₁ S₂ : Set V} (heq : S₁ = S₂) (C : G.ComponentCompl S₁),
      ((heq ▸ C : G.ComponentCompl S₂) : Set V) = (C : Set V) := by
    rintro S₁ _ rfl C; rfl
  have hbuild : ∀ {𝒯₁' 𝒯₂' : Set (Set V × Set V)}, IsMinDistOrder G m ℓ 𝒯₁' 𝒯₂' →
      (A, B) ∈ 𝒯₁' → (B, A) ∈ 𝒯₂' → G.IsTightSeparation A B := fun hmin' h1 h2 ↦ by
    obtain ⟨C₂, hC₂, hn₂⟩ := exists_full_componentCompl_of_minDistOrder hconn hmin' h1 h2 hcard
    obtain ⟨C₁, hC₁, hn₁⟩ := exists_full_componentCompl_of_minDistOrder hconn hmin'.symm h2 h1
      (by rwa [Set.inter_comm])
    have hcomm : B ∩ A = A ∩ B := Set.inter_comm B A
    refine ⟨hsep, hcomm ▸ C₁, C₂, by rw [hcast hcomm C₁]; exact hC₁, hC₂, fun s hs ↦ ?_, hn₂⟩
    obtain ⟨u, hu, hadj⟩ := hn₁ s ⟨hs.2, hs.1⟩
    have hu' : u ∈ ((hcomm ▸ C₁ : G.ComponentCompl (A ∩ B)) : Set V) := by
      rw [hcast hcomm C₁]; exact hu
    exact ⟨u, hu', hadj⟩
  rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hbuild hmin h1 h2
  · exact hbuild hmin.symm h2 h1

end TangleProperties

/-! ### 2. Canonical Level-by-Level Nested Separation System -/

section CanonicalSystem

variable {V : Type u}

private def DistPairAt (G : SimpleGraph V) (k ℓ : ℕ)
    (p : Set (Set V × Set V) × Set (Set V × Set V)) : Prop :=
  ∃ m ≤ k, IsMinDistOrder G m ℓ p.1 p.2

private def candSet (G : SimpleGraph V) (k ℓ : ℕ) (prev : Set (Set V × Set V)) :
    Set (Set V × Set V) :=
  {s | G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard = ℓ ∧
    (∃ p, DistPairAt G k ℓ p ∧ DistinguishesTangles s.1 s.2 p.1 p.2) ∧
    ∀ t ∈ prev, TSepNested s t}

private noncomputable def crossCount (C : Set (Set V × Set V)) (s : Set V × Set V) : ℕ :=
  {r ∈ C | ¬ TSepNested r s}.ncard

private def minCrossSet (G : SimpleGraph V) (k ℓ : ℕ) (prev : Set (Set V × Set V)) :
    Set (Set V × Set V) :=
  let C := candSet G k ℓ prev
  {s ∈ C | ∃ p, DistPairAt G k ℓ p ∧ DistinguishesTangles s.1 s.2 p.1 p.2 ∧
    ∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 p.1 p.2 → crossCount C s ≤ crossCount C s'}

private def canonicalSepSystem (G : SimpleGraph V) (k : ℕ) : ℕ → Set (Set V × Set V)
  | 0 => ∅
  | ℓ + 1 => canonicalSepSystem G k ℓ ∪ minCrossSet G k ℓ (canonicalSepSystem G k ℓ)

private lemma distPairAt_map_iso {G : SimpleGraph V} (g : G ≃g G) {k ℓ : ℕ}
    {p : Set (Set V × Set V) × Set (Set V × Set V)} (h : DistPairAt G k ℓ p) :
    DistPairAt G k ℓ (tangleMap g p.1, tangleMap g p.2) :=
  let ⟨m, hm, hmin⟩ := h; ⟨m, hm, hmin.map_iso g⟩

private lemma distinguishesTangles_swap_left {A B : Set V} {𝒯₁ 𝒯₂ : Set (Set V × Set V)} :
    DistinguishesTangles B A 𝒯₁ 𝒯₂ ↔ DistinguishesTangles A B 𝒯₁ 𝒯₂ := by
  simp only [distinguishesTangles_iff]; tauto

private lemma distinguishesTangles_swap_right {A B : Set V} {𝒯₁ 𝒯₂ : Set (Set V × Set V)} :
    DistinguishesTangles A B 𝒯₂ 𝒯₁ ↔ DistinguishesTangles A B 𝒯₁ 𝒯₂ := by
  simp only [distinguishesTangles_iff]; tauto

private lemma crossCount_swap (C : Set (Set V × Set V)) (s : Set V × Set V) :
    crossCount C s.swap = crossCount C s := by
  simp only [crossCount, sepNested_swap_right]

private lemma crossCount_map_iso {G : SimpleGraph V} (g : G ≃g G) {C : Set (Set V × Set V)}
    (hC : ∀ r, r ∈ C ↔ sepMap g r ∈ C) (s : Set V × Set V) :
    crossCount C (sepMap g s) = crossCount C s := by
  simp only [crossCount]
  have himg : sepMap g '' {r ∈ C | ¬ TSepNested r s} = {r ∈ C | ¬ TSepNested r (sepMap g s)} := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r₀, ⟨hr₀C, hnc⟩, rfl⟩
      exact ⟨(hC r₀).mp hr₀C, fun hn ↦ hnc ((sepMap_nested_iff g).mp hn)⟩
    · rintro ⟨hrC, hnc⟩
      refine ⟨sepMap g.symm r, ⟨(hC _).mpr (by simpa using hrC), fun hn ↦ hnc ?_⟩,
        sepMap_apply_symm g r⟩
      have := (sepMap_nested_iff g).mpr hn; simpa using this
  rw [← himg, Set.ncard_image_of_injective _ (sepMap_injective g)]

private lemma exists_min_nat_val {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℕ) :
    ∃ a ∈ S, ∀ b ∈ S, f a ≤ f b := by
  classical
  have hex : ∃ n : ℕ, ∃ a ∈ S, f a = n := ⟨f hS.some, hS.some, hS.some_mem, rfl⟩
  obtain ⟨a, haS, hfa⟩ := Nat.find_spec hex
  exact ⟨a, haS, fun b hbS ↦ hfa ▸ Nat.find_min' hex ⟨b, hbS, rfl⟩⟩

private lemma exists_cand_of_prev {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    {k ℓ : ℕ} {prev : Set (Set V × Set V)}
    (hprev_eff : ∀ s ∈ prev, ∃ j < ℓ, G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard = j ∧
      ∃ p, DistPairAt G k j p ∧ DistinguishesTangles s.1 s.2 p.1 p.2)
    (hprev_symm : ∀ s ∈ prev, s.swap ∈ prev)
    (hprev_nest : ∀ s ∈ prev, ∀ t ∈ prev, TSepNested s t)
    {p : Set (Set V × Set V) × Set (Set V × Set V)} (hp : DistPairAt G k ℓ p) :
    ∃ s ∈ candSet G k ℓ prev, DistinguishesTangles s.1 s.2 p.1 p.2 := by
  classical
  obtain ⟨m, hmk, hmin⟩ := hp
  have hℓm : ℓ < m := hmin.lt
  let E : Set (Set V × Set V) :=
    {s | G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard = ℓ ∧ DistinguishesTangles s.1 s.2 p.1 p.2}
  have hEne : E.Nonempty := hmin.2.2.1
  have hfin_prev : ∀ s ∈ E, {t ∈ prev | ¬ TSepNested t s}.Finite := fun s hs ↦ by
    have hfinAB : (s.1 ∩ s.2).Finite :=
      Set.encard_ne_top_iff.mp (hs.2.1 ▸ ENat.natCast_ne_top ℓ)
    refine (finite_isTightSeparation_crossing hconn k hs.1 hfinAB).subset ?_
    rintro t ⟨ht_prev, hnc⟩
    obtain ⟨j, hjℓ, ht_sep, ht_card, q, ⟨mq, hmqk, hqmin⟩, hqd⟩ := hprev_eff t ht_prev
    refine ⟨isTightSeparation_of_minDistOrder hconn hqmin ht_sep ht_card hqd, ?_, hnc⟩
    rw [ht_card]; exact Nat.cast_lt.mpr (hjℓ.trans (hℓm.trans_le hmk))
  obtain ⟨s, hsE, hs_min⟩ := exists_min_nat_val hEne (fun s ↦ {t ∈ prev | ¬ TSepNested t s}.ncard)
  by_cases hcross : ∃ t ∈ prev, ¬ TSepNested t s
  · exfalso
    obtain ⟨t, ht_prev, hnc⟩ := hcross
    obtain ⟨j, hjℓ, ht_sep, ht_card, q, ⟨mq, -, hqmin⟩, hqd⟩ := hprev_eff t ht_prev
    have hjm : j < m := hjℓ.trans hℓm
    have hord_t_m : (t.1 ∩ t.2).encard < m := ht_card ▸ Nat.cast_lt.mpr hjm
    have hsame_t : (t ∈ p.1 ∧ t ∈ p.2) ∨ (t.swap ∈ p.1 ∧ t.swap ∈ p.2) := by
      rcases hmin.1.2.1 t.1 t.2 ht_sep hord_t_m with h1 | h1 <;>
      rcases hmin.2.1.2.1 t.1 t.2 ht_sep hord_t_m with h2 | h2
      · exact .inl ⟨h1, h2⟩
      · have hge := hmin.2.2.2 ht_sep (.inl ⟨h1, h2⟩)
        rw [ht_card] at hge; exact (not_le_of_gt (Nat.cast_lt.mpr hjℓ) hge).elim
      · have hge := hmin.2.2.2 ht_sep (.inr ⟨h1, h2⟩)
        rw [ht_card] at hge; exact (not_le_of_gt (Nat.cast_lt.mpr hjℓ) hge).elim
      · exact .inr ⟨h1, h2⟩
    have hstep : ∀ (s₀ t₀ : Set V × Set V) (q₁ q₂ : Set (Set V × Set V)),
        (s₀ = s ∨ s₀ = s.swap) → s₀ ∈ E → t₀ ∈ prev → ¬ TSepNested t₀ s₀ →
        G.IsSeparation t₀.1 t₀.2 → (t₀.1 ∩ t₀.2).encard = j →
        IsMinDistOrder G mq j q₁ q₂ →
        s₀ ∈ p.1 → s₀.swap ∈ p.2 → t₀ ∈ p.1 → t₀ ∈ p.2 → t₀ ∈ q₁ → t₀.swap ∈ q₂ →
        False := by
      intro s₀ t₀ q₁ q₂ hs₀_eq hs₀E ht₀_prev hnc₀ ht₀_sep ht₀_card hqmin₀
        hs₀1 hs₀2 ht₀1 ht₀2 ht₀q1 ht₀q2
      have hjm' : j < mq := hqmin₀.lt
      let z₁ := sepInf s₀ t₀
      let z₂ := sepInf s₀.swap t₀
      let x := sepSup s₀ t₀
      let y := sepSup s₀.swap t₀
      have hz₁_sep : G.IsSeparation z₁.1 z₁.2 := hs₀E.1.sepInf ht₀_sep
      have hz₂_sep : G.IsSeparation z₂.1 z₂.2 := hs₀E.1.symm.sepInf ht₀_sep
      have hx_sep : G.IsSeparation x.1 x.2 := hs₀E.1.sepSup ht₀_sep
      have hy_sep : G.IsSeparation y.1 y.2 := hs₀E.1.symm.sepSup ht₀_sep
      have hnot_both_lt : ¬ ((z₁.1 ∩ z₁.2).encard < j ∧ (z₂.1 ∩ z₂.2).encard < j) := by
        rintro ⟨hz1_lt, hz2_lt⟩
        have hz1_m : (z₁.1 ∩ z₁.2).encard < mq := hz1_lt.trans (Nat.cast_lt.mpr hjm')
        have hz2_m : (z₂.1 ∩ z₂.2).encard < mq := hz2_lt.trans (Nat.cast_lt.mpr hjm')
        have hz1_q1 : z₁ ∈ q₁ :=
          hqmin₀.1.mem_of_sepLe ht₀q1 hz₁_sep hz1_m (sepInf_le_right s₀ t₀)
        have hz2_q1 : z₂ ∈ q₁ :=
          hqmin₀.1.mem_of_sepLe ht₀q1 hz₂_sep hz2_m (sepInf_le_right s₀.swap t₀)
        have hz1_q2 : z₁ ∈ q₂ := (hqmin₀.2.1.2.1 z₁.1 z₁.2 hz₁_sep hz1_m).resolve_right fun hsw ↦
          not_le_of_gt hz1_lt (hqmin₀.2.2.2 hz₁_sep (.inl ⟨hz1_q1, hsw⟩))
        have hz2_q2 : z₂ ∈ q₂ := (hqmin₀.2.1.2.1 z₂.1 z₂.2 hz₂_sep hz2_m).resolve_right fun hsw ↦
          not_le_of_gt hz2_lt (hqmin₀.2.2.2 hz₂_sep (.inl ⟨hz2_q1, hsw⟩))
        refine hqmin₀.2.1.2.2 z₁ hz1_q2 z₂ hz2_q2 t₀.swap ht₀q2 ⟨?_, fun u v hadj ↦ ?_⟩
        · ext w; simp only [z₁, z₂, sepInf_fst, Prod.fst_swap, Set.mem_union, Set.mem_inter_iff,
            Set.mem_univ, iff_true]
          have h1 := hs₀E.1.mem_left_or_right w
          have h2 := ht₀_sep.mem_left_or_right w
          tauto
        · rcases ht₀_sep.edge_subset_left_or_right hadj with ht1 | ht2
          · rcases hs₀E.1.edge_subset_left_or_right hadj with hs1 | hs2
            · exact .inl ⟨⟨hs1.1, ht1.1⟩, ⟨hs1.2, ht1.2⟩⟩
            · exact .inr (.inl ⟨⟨hs2.1, ht1.1⟩, ⟨hs2.2, ht1.2⟩⟩)
          · exact .inr (.inr ht2)
      have hbetter : ∀ (w : Set V × Set V), w ∈ E →
          (∀ r ∈ prev, TSepNested r s₀ → TSepNested r w) → TSepNested t₀ w → False := by
        intro w hwE hpres ht₀w
        have hsub : {r ∈ prev | ¬ TSepNested r w} ⊂ {r ∈ prev | ¬ TSepNested r s₀} := by
          refine Set.ssubset_iff_subset_ne.mpr
            ⟨fun r ⟨hrp, hrnw⟩ ↦ ⟨hrp, fun hrs ↦ hrnw (hpres r hrp hrs)⟩, fun heq ↦ ?_⟩
          have : t₀ ∈ {r ∈ prev | ¬ TSepNested r w} := heq ▸ ⟨ht₀_prev, hnc₀⟩
          exact this.2 ht₀w
        have hlt := Set.ncard_lt_ncard hsub (hfin_prev s₀ hs₀E)
        have hmin_s₀ :
            {r ∈ prev | ¬ TSepNested r s}.ncard = {r ∈ prev | ¬ TSepNested r s₀}.ncard := by
          rcases hs₀_eq with rfl | rfl
          · rfl
          · simp only [sepNested_swap_right]
        exact not_le_of_gt hlt (hmin_s₀ ▸ hs_min w hwE)
      rcases not_and_or.mp hnot_both_lt with hz1_ge | hz2_ge
      · push Not at hz1_ge
        have hsum := hs₀E.1.encard_sepSup_add_encard_sepInf ht₀_sep
        rw [hs₀E.2.1, ht₀_card] at hsum
        have hx_le : (x.1 ∩ x.2).encard ≤ ℓ := enat_le_of_add_eq hsum hz1_ge
        have hx_m : (x.1 ∩ x.2).encard < m := hx_le.trans_lt (Nat.cast_lt.mpr hℓm)
        have hx1 : x ∈ p.1 := hmin.1.sepSup_mem hs₀1 ht₀1 hx_m
        have hx2 : x.swap ∈ p.2 := hmin.2.1.mem_of_sepLe hs₀2 hx_sep.symm
          (by rwa [Set.inter_comm]) (le_sepSup_left s₀ t₀).swap
        have hx_ge : (ℓ : ℕ∞) ≤ (x.1 ∩ x.2).encard := hmin.2.2.2 hx_sep (.inl ⟨hx1, hx2⟩)
        have hxE : x ∈ E := ⟨hx_sep, le_antisymm hx_le hx_ge, .inl ⟨hx1, hx2⟩⟩
        exact hbetter x hxE
          (fun r hrp hrs ↦ TSepNested.sepSup_of_not_nested hrs (hprev_nest r hrp t₀ ht₀_prev)
            (fun h ↦ hnc₀ h.symm)) (.inl (le_sepSup_right s₀ t₀))
      · push Not at hz2_ge
        have hsum := hs₀E.1.symm.encard_sepSup_add_encard_sepInf (s := s₀.swap) ht₀_sep
        have hsw_c : s₀.swap.1 ∩ s₀.swap.2 = s₀.1 ∩ s₀.2 := Set.inter_comm _ _
        rw [hsw_c, hs₀E.2.1, ht₀_card] at hsum
        have hy_le : (y.1 ∩ y.2).encard ≤ ℓ := enat_le_of_add_eq hsum hz2_ge
        have hy_m : (y.1 ∩ y.2).encard < m := hy_le.trans_lt (Nat.cast_lt.mpr hℓm)
        have hy2 : y ∈ p.2 := hmin.2.1.sepSup_mem hs₀2 ht₀2 hy_m
        have hy1 : y.swap ∈ p.1 := hmin.1.mem_of_sepLe hs₀1 hy_sep.symm (by rwa [Set.inter_comm])
          (by simpa only [Prod.swap_swap] using (le_sepSup_left s₀.swap t₀).swap)
        have hy_ge : (ℓ : ℕ∞) ≤ (y.1 ∩ y.2).encard := hmin.2.2.2 hy_sep (.inr ⟨hy1, hy2⟩)
        have hyE : y ∈ E := ⟨hy_sep, le_antisymm hy_le hy_ge, .inr ⟨hy1, hy2⟩⟩
        exact hbetter y hyE (fun r hrp hrs ↦ TSepNested.sepSup_of_not_nested
          (sepNested_swap_right.mpr hrs) (hprev_nest r hrp t₀ ht₀_prev)
          (fun h ↦ hnc₀ (sepNested_swap_right.mp h.symm))) (.inl (le_sepSup_right s₀.swap t₀))
    have hs_swE : s.swap ∈ E :=
      ⟨hsE.1.symm, by simpa [Set.inter_comm] using hsE.2.1,
        distinguishesTangles_swap_left.mpr hsE.2.2⟩
    have hnc_tl : ¬ TSepNested t.swap s := sepNested_swap_left.not.mpr hnc
    have hnc_sr : ¬ TSepNested t s.swap := sepNested_swap_right.not.mpr hnc
    have hnc_both : ¬ TSepNested t.swap s.swap := sepNested_swap_left.not.mpr hnc_sr
    rcases hsE.2.2 with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;>
    rcases hsame_t with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;>
    rcases hqd with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · exact hstep s t q.1 q.2 (.inl rfl) hsE ht_prev hnc ht_sep ht_card hqmin
        hs1 hs2 ht1 ht2 hq1 hq2
    · exact hstep s t q.2 q.1 (.inl rfl) hsE ht_prev hnc ht_sep ht_card hqmin.symm
        hs1 hs2 ht1 ht2 hq2 hq1
    · exact hstep s t.swap q.2 q.1 (.inl rfl) hsE (hprev_symm t ht_prev) hnc_tl
        ht_sep.symm (by simpa [Set.inter_comm] using ht_card) hqmin.symm hs1 hs2 ht1 ht2 hq2 hq1
    · exact hstep s t.swap q.1 q.2 (.inl rfl) hsE (hprev_symm t ht_prev) hnc_tl
        ht_sep.symm (by simpa [Set.inter_comm] using ht_card) hqmin hs1 hs2 ht1 ht2 hq1 hq2
    · exact hstep s.swap t q.1 q.2 (.inr rfl) hs_swE ht_prev hnc_sr
        ht_sep ht_card hqmin hs1 hs2 ht1 ht2 hq1 hq2
    · exact hstep s.swap t q.2 q.1 (.inr rfl) hs_swE ht_prev hnc_sr
        ht_sep ht_card hqmin.symm hs1 hs2 ht1 ht2 hq2 hq1
    · exact hstep s.swap t.swap q.2 q.1 (.inr rfl) hs_swE (hprev_symm t ht_prev) hnc_both
        ht_sep.symm (by simpa [Set.inter_comm] using ht_card) hqmin.symm hs1 hs2 ht1 ht2 hq2 hq1
    · exact hstep s.swap t.swap q.1 q.2 (.inr rfl) hs_swE (hprev_symm t ht_prev) hnc_both
        ht_sep.symm (by simpa [Set.inter_comm] using ht_card) hqmin hs1 hs2 ht1 ht2 hq1 hq2
  · push Not at hcross
    exact ⟨s, ⟨hsE.1, hsE.2.1, ⟨p, ⟨m, hmk, hmin⟩, hsE.2.2⟩, fun t ht ↦ (hcross t ht).symm⟩,
      hsE.2.2⟩

private lemma minCrossSet_nested {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    {k ℓ : ℕ} {prev : Set (Set V × Set V)}
    {s₁ s₂ : Set V × Set V} (hs₁ : s₁ ∈ minCrossSet G k ℓ prev)
    (hs₂ : s₂ ∈ minCrossSet G k ℓ prev) : TSepNested s₁ s₂ := by
  classical
  by_contra hnc
  let C := candSet G k ℓ prev
  have hfinC : ∀ s ∈ C, {r ∈ C | ¬ TSepNested r s}.Finite := fun s hs ↦ by
    have hfinAB : (s.1 ∩ s.2).Finite := Set.encard_ne_top_iff.mp (hs.2.1 ▸ ENat.natCast_ne_top ℓ)
    refine (finite_isTightSeparation_crossing hconn k hs.1 hfinAB).subset ?_
    rintro r ⟨hrC, hrnc⟩
    obtain ⟨q, ⟨mq, hmqk, hqmin⟩, hqd⟩ := hrC.2.2.1
    exact ⟨isTightSeparation_of_minDistOrder hconn hqmin hrC.1 hrC.2.1 hqd,
      hrC.2.1 ▸ Nat.cast_lt.mpr (hqmin.lt.trans_le hmqk), hrnc⟩
  have hC_swap : ∀ {s : Set V × Set V}, s ∈ C → s.swap ∈ C := fun {s} hs ↦
    ⟨hs.1.symm, by simpa [Set.inter_comm] using hs.2.1,
      let ⟨q, hq, hd⟩ := hs.2.2.1; ⟨q, hq, distinguishesTangles_swap_left.mpr hd⟩,
      fun t ht ↦ sepNested_swap_left.mpr (hs.2.2.2 t ht)⟩
  have hcase_same : ∀ {a b : Set V × Set V} {m₁ m₂ : ℕ} {𝒯₁ 𝒯₂ 𝒯₃ 𝒯₄ : Set (Set V × Set V)},
      a ∈ C → b ∈ C → ¬ TSepNested a b →
      m₁ ≤ k → IsMinDistOrder G m₁ ℓ 𝒯₁ 𝒯₂ →
      m₂ ≤ k → IsMinDistOrder G m₂ ℓ 𝒯₃ 𝒯₄ →
      (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₁ 𝒯₂ → crossCount C a ≤ crossCount C s') →
      (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₃ 𝒯₄ → crossCount C b ≤ crossCount C s') →
      a ∈ 𝒯₁ → a.swap ∈ 𝒯₂ → b ∈ 𝒯₁ → b ∈ 𝒯₂ →
      a ∈ 𝒯₃ → a ∈ 𝒯₄ → b ∈ 𝒯₃ → b.swap ∈ 𝒯₄ → False := by
    intro a b m₁ m₂ 𝒯₁ 𝒯₂ 𝒯₃ 𝒯₄ haC hbC hnab hm₁ hmin₁ hm₂ hmin₂ hmina hminb
      ha1 ha2 hb1 hb2 ha3 ha4 hb3 hb4
    let u := sepInf a b.swap
    let v := sepSup a b.swap
    have hu_sep : G.IsSeparation u.1 u.2 := haC.1.sepInf hbC.1.symm
    have hv_sep : G.IsSeparation v.1 v.2 := haC.1.sepSup hbC.1.symm
    have hsum := haC.1.encard_sepSup_add_encard_sepInf (t := b.swap) hbC.1.symm
    have hsw_c : b.swap.1 ∩ b.swap.2 = b.1 ∩ b.2 := Set.inter_comm _ _
    rw [haC.2.1, hsw_c, hbC.2.1] at hsum
    have hu_ge : (ℓ : ℕ∞) ≤ (u.1 ∩ u.2).encard := by
      by_contra hlt; push Not at hlt
      have hlt1 : (u.1 ∩ u.2).encard < m₁ := hlt.trans (Nat.cast_lt.mpr hmin₁.lt)
      have hu1 : u ∈ 𝒯₁ := hmin₁.1.mem_of_sepLe ha1 hu_sep hlt1 (sepInf_le_left a b.swap)
      have hu2 : u.swap ∈ 𝒯₂ := by
        have hsw : u.swap = sepSup a.swap b := by simp [u]
        rw [hsw]
        exact hmin₁.2.1.sepSup_mem ha2 hb2
          (by rw [← hsw, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]; exact hlt1)
      exact not_le_of_gt hlt (hmin₁.2.2.2 hu_sep (.inl ⟨hu1, hu2⟩))
    have hv_ge : (ℓ : ℕ∞) ≤ (v.1 ∩ v.2).encard := by
      by_contra hlt; push Not at hlt
      have hlt2 : (v.1 ∩ v.2).encard < m₂ := hlt.trans (Nat.cast_lt.mpr hmin₂.lt)
      have hv4 : v ∈ 𝒯₄ := hmin₂.2.1.sepSup_mem ha4 hb4 hlt2
      have hv3 : v.swap ∈ 𝒯₃ := hmin₂.1.mem_of_sepLe hb3 hv_sep.symm
        (by rwa [Set.inter_comm])
        (by simpa only [Prod.swap_swap] using (le_sepSup_right a b.swap).swap)
      exact not_le_of_gt hlt (hmin₂.2.2.2 hv_sep (.inr ⟨hv3, hv4⟩))
    have huv_eq : (u.1 ∩ u.2).encard = ℓ ∧ (v.1 ∩ v.2).encard = ℓ :=
      ⟨le_antisymm (enat_le_of_add_eq
        (add_comm (v.1 ∩ v.2).encard (u.1 ∩ u.2).encard ▸ hsum) hv_ge) hu_ge,
        le_antisymm (enat_le_of_add_eq hsum hu_ge) hv_ge⟩
    have hu_dist : DistinguishesTangles u.1 u.2 𝒯₁ 𝒯₂ := by
      have hlt1 : (u.1 ∩ u.2).encard < m₁ := huv_eq.1 ▸ Nat.cast_lt.mpr hmin₁.lt
      refine .inl ⟨hmin₁.1.mem_of_sepLe ha1 hu_sep hlt1 (sepInf_le_left a b.swap), ?_⟩
      have hsw : u.swap = sepSup a.swap b := by simp [u]
      change u.swap ∈ 𝒯₂; rw [hsw]
      exact hmin₁.2.1.sepSup_mem ha2 hb2
        (by rw [← hsw, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]; exact hlt1)
    have hv_dist : DistinguishesTangles v.1 v.2 𝒯₃ 𝒯₄ := by
      have hlt2 : (v.1 ∩ v.2).encard < m₂ := huv_eq.2 ▸ Nat.cast_lt.mpr hmin₂.lt
      exact .inr ⟨hmin₂.1.mem_of_sepLe hb3 hv_sep.symm (by rwa [Set.inter_comm])
        (by have h := (le_sepSup_right a b.swap).swap; rw [Prod.swap_swap] at h; exact h),
        hmin₂.2.1.sepSup_mem ha4 hb4 hlt2⟩
    have hnab_r : ¬ TSepNested a b.swap := sepNested_swap_right.not.mpr hnab
    have huC : u ∈ C := ⟨hu_sep, huv_eq.1, ⟨(𝒯₁, 𝒯₂), ⟨m₁, hm₁, hmin₁⟩, hu_dist⟩,
      fun r hr ↦ (TSepNested.sepInf_of_not_nested (haC.2.2.2 r hr).symm
        (sepNested_swap_right.mpr (hbC.2.2.2 r hr).symm) hnab_r).symm⟩
    have hvC : v ∈ C := ⟨hv_sep, huv_eq.2, ⟨(𝒯₃, 𝒯₄), ⟨m₂, hm₂, hmin₂⟩, hv_dist⟩,
      fun r hr ↦ (TSepNested.sepSup_of_not_nested (haC.2.2.2 r hr).symm
        (sepNested_swap_right.mpr (hbC.2.2.2 r hr).symm) hnab_r).symm⟩
    have hlt_cr := ncard_crossing_sepInf_add_sepSup_lt haC hnab_r
      (hfinC a haC) (hfinC b.swap (hC_swap hbC))
    have hle1 := hmina u huC hu_dist
    have hle2 := hminb v hvC hv_dist
    have hcrb : crossCount C b.swap = crossCount C b := crossCount_swap C b
    dsimp only [crossCount, u, v] at hle1 hle2 hcrb
    omega
  have hcase_opp : ∀ {a b : Set V × Set V} {m₁ m₂ : ℕ} {𝒯₁ 𝒯₂ 𝒯₃ 𝒯₄ : Set (Set V × Set V)},
      a ∈ C → b ∈ C → ¬ TSepNested a b →
      m₁ ≤ k → IsMinDistOrder G m₁ ℓ 𝒯₁ 𝒯₂ →
      m₂ ≤ k → IsMinDistOrder G m₂ ℓ 𝒯₃ 𝒯₄ →
      (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₁ 𝒯₂ → crossCount C a ≤ crossCount C s') →
      (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₃ 𝒯₄ → crossCount C b ≤ crossCount C s') →
      a ∈ 𝒯₁ → a.swap ∈ 𝒯₂ → b ∈ 𝒯₁ → b.swap ∈ 𝒯₂ →
      (DistinguishesTangles a.1 a.2 𝒯₃ 𝒯₄ ∨
        (a ∈ 𝒯₃ ∧ a ∈ 𝒯₄ ∧ b ∈ 𝒯₃ ∧ b.swap ∈ 𝒯₄) ∨
        (a.swap ∈ 𝒯₃ ∧ a.swap ∈ 𝒯₄ ∧ b ∈ 𝒯₃ ∧ b.swap ∈ 𝒯₄)) → False := by
    intro a b m₁ m₂ 𝒯₁ 𝒯₂ 𝒯₃ 𝒯₄ haC hbC hnab hm₁ hmin₁ hm₂ hmin₂ hmina hminb
      ha1 ha2 hb1 hb2 hor
    let u := sepInf a b
    let v := sepSup a b
    have hu_sep : G.IsSeparation u.1 u.2 := haC.1.sepInf hbC.1
    have hv_sep : G.IsSeparation v.1 v.2 := haC.1.sepSup hbC.1
    have hsum := haC.1.encard_sepSup_add_encard_sepInf hbC.1
    rw [haC.2.1, hbC.2.1] at hsum
    have hu_ge : (ℓ : ℕ∞) ≤ (u.1 ∩ u.2).encard := by
      by_contra hlt; push Not at hlt
      have hlt1 : (u.1 ∩ u.2).encard < m₁ := hlt.trans (Nat.cast_lt.mpr hmin₁.lt)
      have hu1 : u ∈ 𝒯₁ := hmin₁.1.mem_of_sepLe ha1 hu_sep hlt1 (sepInf_le_left a b)
      have hu2 : u.swap ∈ 𝒯₂ := by
        rw [sepInf_swap]
        exact hmin₁.2.1.sepSup_mem ha2 hb2
          (by rw [← sepInf_swap, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]; exact hlt1)
      exact not_le_of_gt hlt (hmin₁.2.2.2 hu_sep (.inl ⟨hu1, hu2⟩))
    have hv_ge : (ℓ : ℕ∞) ≤ (v.1 ∩ v.2).encard := by
      by_contra hlt; push Not at hlt
      have hlt1 : (v.1 ∩ v.2).encard < m₁ := hlt.trans (Nat.cast_lt.mpr hmin₁.lt)
      have hv1 : v ∈ 𝒯₁ := hmin₁.1.sepSup_mem ha1 hb1 hlt1
      have hv2 : v.swap ∈ 𝒯₂ := hmin₁.2.1.mem_of_sepLe ha2 hv_sep.symm
        (by rwa [Set.inter_comm]) (le_sepSup_left a b).swap
      exact not_le_of_gt hlt (hmin₁.2.2.2 hv_sep (.inl ⟨hv1, hv2⟩))
    have huv_eq : (u.1 ∩ u.2).encard = ℓ ∧ (v.1 ∩ v.2).encard = ℓ :=
      ⟨le_antisymm (enat_le_of_add_eq
        (add_comm (v.1 ∩ v.2).encard (u.1 ∩ u.2).encard ▸ hsum) hv_ge) hu_ge,
        le_antisymm (enat_le_of_add_eq hsum hu_ge) hv_ge⟩
    have hu_dist1 : DistinguishesTangles u.1 u.2 𝒯₁ 𝒯₂ := by
      have hlt1 : (u.1 ∩ u.2).encard < m₁ := huv_eq.1 ▸ Nat.cast_lt.mpr hmin₁.lt
      refine .inl ⟨hmin₁.1.mem_of_sepLe ha1 hu_sep hlt1 (sepInf_le_left a b), ?_⟩
      change u.swap ∈ 𝒯₂; rw [sepInf_swap]
      exact hmin₁.2.1.sepSup_mem ha2 hb2
        (by rw [← sepInf_swap, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]; exact hlt1)
    have hv_dist1 : DistinguishesTangles v.1 v.2 𝒯₁ 𝒯₂ := by
      have hlt1 : (v.1 ∩ v.2).encard < m₁ := huv_eq.2 ▸ Nat.cast_lt.mpr hmin₁.lt
      exact .inl ⟨hmin₁.1.sepSup_mem ha1 hb1 hlt1,
        hmin₁.2.1.mem_of_sepLe ha2 hv_sep.symm (by rwa [Set.inter_comm]) (le_sepSup_left a b).swap⟩
    have huC : u ∈ C := ⟨hu_sep, huv_eq.1, ⟨(𝒯₁, 𝒯₂), ⟨m₁, hm₁, hmin₁⟩, hu_dist1⟩,
      fun r hr ↦ (TSepNested.sepInf_of_not_nested (haC.2.2.2 r hr).symm
        (hbC.2.2.2 r hr).symm hnab).symm⟩
    have hvC : v ∈ C := ⟨hv_sep, huv_eq.2, ⟨(𝒯₁, 𝒯₂), ⟨m₁, hm₁, hmin₁⟩, hv_dist1⟩,
      fun r hr ↦ (TSepNested.sepSup_of_not_nested (haC.2.2.2 r hr).symm
        (hbC.2.2.2 r hr).symm hnab).symm⟩
    have hlt_cr := ncard_crossing_sepInf_add_sepSup_lt haC hnab (hfinC a haC) (hfinC b hbC)
    have hle_au := hmina u huC hu_dist1
    have hle_av := hmina v hvC hv_dist1
    dsimp only [crossCount, u, v] at hle_au hle_av
    rcases hor with had2 | ⟨ha3, ha4, hb3, hb4⟩ | ⟨ha3, ha4, hb3, hb4⟩
    · have hle_ba := hminb a haC had2
      dsimp only [crossCount] at hle_ba; omega
    · have hv_dist2 : DistinguishesTangles v.1 v.2 𝒯₃ 𝒯₄ := by
        have hlt2 : (v.1 ∩ v.2).encard < m₂ := huv_eq.2 ▸ Nat.cast_lt.mpr hmin₂.lt
        exact .inl ⟨hmin₂.1.sepSup_mem ha3 hb3 hlt2,
          hmin₂.2.1.mem_of_sepLe hb4 hv_sep.symm (by rwa [Set.inter_comm])
            (le_sepSup_right a b).swap⟩
      have hle_bv := hminb v hvC hv_dist2
      dsimp only [crossCount, v] at hle_bv; omega
    · have hu_dist2 : DistinguishesTangles u.1 u.2 𝒯₃ 𝒯₄ := by
        have hlt2 : (u.1 ∩ u.2).encard < m₂ := huv_eq.1 ▸ Nat.cast_lt.mpr hmin₂.lt
        refine .inl ⟨hmin₂.1.mem_of_sepLe hb3 hu_sep hlt2 (sepInf_le_right a b), ?_⟩
        change u.swap ∈ 𝒯₄; rw [sepInf_swap]
        exact hmin₂.2.1.sepSup_mem ha4 hb4
          (by rw [← sepInf_swap, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]; exact hlt2)
      have hle_bu := hminb u huC hu_dist2
      dsimp only [crossCount, u] at hle_bu; omega
  obtain ⟨hs₁C, p₁, ⟨m₁, hm₁, hmin₁⟩, hd₁, hmin_cr₁⟩ := hs₁
  obtain ⟨hs₂C, p₂, ⟨m₂, hm₂, hmin₂⟩, hd₂, hmin_cr₂⟩ := hs₂
  have hord2_m1 : (s₂.1 ∩ s₂.2).encard < m₁ := hs₂C.2.1 ▸ Nat.cast_lt.mpr hmin₁.lt
  have hord1_m2 : (s₁.1 ∩ s₁.2).encard < m₂ := hs₁C.2.1 ▸ Nat.cast_lt.mpr hmin₂.lt
  have hdispatch_opp : ∀ {a b : Set V × Set V} {m₁ m₂ : ℕ} {𝒯₁ 𝒯₂ 𝒯₃ 𝒯₄ : Set (Set V × Set V)},
      a ∈ C → b ∈ C → ¬ TSepNested a b →
      m₁ ≤ k → IsMinDistOrder G m₁ ℓ 𝒯₁ 𝒯₂ →
      m₂ ≤ k → IsMinDistOrder G m₂ ℓ 𝒯₃ 𝒯₄ →
      (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₁ 𝒯₂ → crossCount C a ≤ crossCount C s') →
      (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₃ 𝒯₄ → crossCount C b ≤ crossCount C s') →
      DistinguishesTangles a.1 a.2 𝒯₁ 𝒯₂ →
      DistinguishesTangles b.1 b.2 𝒯₁ 𝒯₂ →
      DistinguishesTangles b.1 b.2 𝒯₃ 𝒯₄ → False := by
    intro a b m₁ m₂ 𝒯₁ 𝒯₂ 𝒯₃ 𝒯₄ haC hbC hnab hm₁ hmin₁ hm₂ hmin₂ hmina hminb hda1 hdb1 hdb2
    have haligned : ∀ {a' b' : Set V × Set V} {𝒯₃' 𝒯₄' : Set (Set V × Set V)},
        a' ∈ C → b' ∈ C → ¬ TSepNested a' b' →
        IsMinDistOrder G m₂ ℓ 𝒯₃' 𝒯₄' →
        (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₁ 𝒯₂ → crossCount C a' ≤ crossCount C s') →
        (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₃' 𝒯₄' → crossCount C b' ≤ crossCount C s') →
        a' ∈ 𝒯₁ → a'.swap ∈ 𝒯₂ → b' ∈ 𝒯₁ → b'.swap ∈ 𝒯₂ → b' ∈ 𝒯₃' → b'.swap ∈ 𝒯₄' → False := by
      intro a' b' 𝒯₃' 𝒯₄' ha' hb' hnab' hmin₂' hmina' hminb' ha1 ha2 hb1 hb2 hb3 hb4
      have hord : (a'.1 ∩ a'.2).encard < m₂ := ha'.2.1 ▸ Nat.cast_lt.mpr hmin₂'.lt
      have hor' : DistinguishesTangles a'.1 a'.2 𝒯₃' 𝒯₄' ∨
          (a' ∈ 𝒯₃' ∧ a' ∈ 𝒯₄' ∧ b' ∈ 𝒯₃' ∧ b'.swap ∈ 𝒯₄') ∨
          (a'.swap ∈ 𝒯₃' ∧ a'.swap ∈ 𝒯₄' ∧ b' ∈ 𝒯₃' ∧ b'.swap ∈ 𝒯₄') := by
        rcases hmin₂'.1.2.1 a'.1 a'.2 ha'.1 hord with h1 | h1 <;>
        rcases hmin₂'.2.1.2.1 a'.1 a'.2 ha'.1 hord with h2 | h2
        · exact .inr (.inl ⟨h1, h2, hb3, hb4⟩)
        · exact .inl (.inl ⟨h1, h2⟩)
        · exact .inl (.inr ⟨h1, h2⟩)
        · exact .inr (.inr ⟨h1, h2, hb3, hb4⟩)
      exact hcase_opp ha' hb' hnab' hm₁ hmin₁ hm₂ hmin₂' hmina' hminb' ha1 ha2 hb1 hb2 hor'
    have hminb_sw : ∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₄ 𝒯₃ →
        crossCount C b ≤ crossCount C s' :=
      fun s' hs' hd ↦ hminb s' hs' (distinguishesTangles_swap_right.mp hd)
    have hmina_sw : ∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₁ 𝒯₂ →
        crossCount C a.swap ≤ crossCount C s' :=
      fun s' hs' hd ↦ by rw [crossCount_swap]; exact hmina s' hs' hd
    have hminb_bsw : ∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₃ 𝒯₄ →
        crossCount C b.swap ≤ crossCount C s' :=
      fun s' hs' hd ↦ by rw [crossCount_swap]; exact hminb s' hs' hd
    have hminb_both : ∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 𝒯₄ 𝒯₃ →
        crossCount C b.swap ≤ crossCount C s' :=
      fun s' hs' hd ↦ by rw [crossCount_swap]; exact hminb_sw s' hs' hd
    have hnab_r : ¬ TSepNested a b.swap := sepNested_swap_right.not.mpr hnab
    have hnab_l : ¬ TSepNested a.swap b := sepNested_swap_left.not.mpr hnab
    have hnab_b : ¬ TSepNested a.swap b.swap := sepNested_swap_left.not.mpr hnab_r
    rcases hda1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases hdb1 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
    rcases hdb2 with ⟨hb3, hb4⟩ | ⟨hb3, hb4⟩
    · exact haligned haC hbC hnab hmin₂ hmina hminb ha1 ha2 hb1 hb2 hb3 hb4
    · exact haligned haC hbC hnab hmin₂.symm hmina hminb_sw ha1 ha2 hb1 hb2 hb4 hb3
    · exact haligned haC (hC_swap hbC) hnab_r hmin₂.symm hmina hminb_both ha1 ha2 hb1 hb2 hb4 hb3
    · exact haligned haC (hC_swap hbC) hnab_r hmin₂ hmina hminb_bsw ha1 ha2 hb1 hb2 hb3 hb4
    · exact haligned (hC_swap haC) hbC hnab_l hmin₂ hmina_sw hminb ha1 ha2 hb1 hb2 hb3 hb4
    · exact haligned (hC_swap haC) hbC hnab_l hmin₂.symm hmina_sw hminb_sw ha1 ha2 hb1 hb2 hb4 hb3
    · exact haligned (hC_swap haC) (hC_swap hbC) hnab_b hmin₂.symm hmina_sw hminb_both
        ha1 ha2 hb1 hb2 hb4 hb3
    · exact haligned (hC_swap haC) (hC_swap hbC) hnab_b hmin₂ hmina_sw hminb_bsw
        ha1 ha2 hb1 hb2 hb3 hb4
  by_cases hd21 : DistinguishesTangles s₂.1 s₂.2 p₁.1 p₁.2
  · exact hdispatch_opp hs₁C hs₂C hnc hm₁ hmin₁ hm₂ hmin₂ hmin_cr₁ hmin_cr₂ hd₁ hd21 hd₂
  by_cases hd12 : DistinguishesTangles s₁.1 s₁.2 p₂.1 p₂.2
  · exact hdispatch_opp hs₂C hs₁C (fun h ↦ hnc h.symm) hm₂ hmin₂ hm₁ hmin₁ hmin_cr₂ hmin_cr₁
      hd₂ hd12 hd₁
  have hsame2 : (s₂ ∈ p₁.1 ∧ s₂ ∈ p₁.2) ∨ (s₂.swap ∈ p₁.1 ∧ s₂.swap ∈ p₁.2) := by
    rcases hmin₁.1.2.1 s₂.1 s₂.2 hs₂C.1 hord2_m1 with h1 | h1 <;>
    rcases hmin₁.2.1.2.1 s₂.1 s₂.2 hs₂C.1 hord2_m1 with h2 | h2
    · exact .inl ⟨h1, h2⟩
    · exact (hd21 (.inl ⟨h1, h2⟩)).elim
    · exact (hd21 (.inr ⟨h1, h2⟩)).elim
    · exact .inr ⟨h1, h2⟩
  have hsame1 : (s₁ ∈ p₂.1 ∧ s₁ ∈ p₂.2) ∨ (s₁.swap ∈ p₂.1 ∧ s₁.swap ∈ p₂.2) := by
    rcases hmin₂.1.2.1 s₁.1 s₁.2 hs₁C.1 hord1_m2 with h1 | h1 <;>
    rcases hmin₂.2.1.2.1 s₁.1 s₁.2 hs₁C.1 hord1_m2 with h2 | h2
    · exact .inl ⟨h1, h2⟩
    · exact (hd12 (.inl ⟨h1, h2⟩)).elim
    · exact (hd12 (.inr ⟨h1, h2⟩)).elim
    · exact .inr ⟨h1, h2⟩
  have hsame_align : ∀ {a b : Set V × Set V},
      a ∈ C → b ∈ C → ¬ TSepNested a b →
      (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 p₁.1 p₁.2 → crossCount C a ≤ crossCount C s') →
      (∀ s' ∈ C, DistinguishesTangles s'.1 s'.2 p₂.1 p₂.2 → crossCount C b ≤ crossCount C s') →
      DistinguishesTangles a.1 a.2 p₁.1 p₁.2 → DistinguishesTangles b.1 b.2 p₂.1 p₂.2 →
      b ∈ p₁.1 → b ∈ p₁.2 → a ∈ p₂.1 → a ∈ p₂.2 → False := by
    intro a b haC hbC hnab hmina hminb hda hdb hb1 hb2 ha3 ha4
    rcases hda with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hdb with ⟨hb3, hb4⟩ | ⟨hb3, hb4⟩
    · exact hcase_same haC hbC hnab hm₁ hmin₁ hm₂ hmin₂ hmina hminb
        ha1 ha2 hb1 hb2 ha3 ha4 hb3 hb4
    · exact hcase_same haC hbC hnab hm₁ hmin₁ hm₂ hmin₂.symm hmina
        (fun s' hs' hd ↦ hminb s' hs' (distinguishesTangles_swap_right.mp hd))
        ha1 ha2 hb1 hb2 ha4 ha3 hb4 hb3
    · exact hcase_same haC hbC hnab hm₁ hmin₁.symm hm₂ hmin₂
        (fun s' hs' hd ↦ hmina s' hs' (distinguishesTangles_swap_right.mp hd)) hminb
        ha2 ha1 hb2 hb1 ha3 ha4 hb3 hb4
    · exact hcase_same haC hbC hnab hm₁ hmin₁.symm hm₂ hmin₂.symm
        (fun s' hs' hd ↦ hmina s' hs' (distinguishesTangles_swap_right.mp hd))
        (fun s' hs' hd ↦ hminb s' hs' (distinguishesTangles_swap_right.mp hd))
        ha2 ha1 hb2 hb1 ha4 ha3 hb4 hb3
  have hnc_r : ¬ TSepNested s₁ s₂.swap := sepNested_swap_right.not.mpr hnc
  have hnc_l : ¬ TSepNested s₁.swap s₂ := sepNested_swap_left.not.mpr hnc
  have hnc_b : ¬ TSepNested s₁.swap s₂.swap := sepNested_swap_left.not.mpr hnc_r
  rcases hsame1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hsame2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exact hsame_align hs₁C hs₂C hnc hmin_cr₁ hmin_cr₂ hd₁ hd₂ h2a h2b h1a h1b
  · exact hsame_align hs₁C (hC_swap hs₂C) hnc_r hmin_cr₁
      (fun s' hs' hd ↦ by rw [crossCount_swap]; exact hmin_cr₂ s' hs' hd)
      hd₁ (distinguishesTangles_swap_left.mpr hd₂) h2a h2b h1a h1b
  · exact hsame_align (hC_swap hs₁C) hs₂C hnc_l
      (fun s' hs' hd ↦ by rw [crossCount_swap]; exact hmin_cr₁ s' hs' hd) hmin_cr₂
      (distinguishesTangles_swap_left.mpr hd₁) hd₂ h2a h2b h1a h1b
  · exact hsame_align (hC_swap hs₁C) (hC_swap hs₂C) hnc_b
      (fun s' hs' hd ↦ by rw [crossCount_swap]; exact hmin_cr₁ s' hs' hd)
      (fun s' hs' hd ↦ by rw [crossCount_swap]; exact hmin_cr₂ s' hs' hd)
      (distinguishesTangles_swap_left.mpr hd₁) (distinguishesTangles_swap_left.mpr hd₂)
      h2a h2b h1a h1b

private lemma canonicalSepSystem_props {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (k : ℕ) :
    ∀ ℓ : ℕ,
      (∀ s ∈ canonicalSepSystem G k ℓ,
        ∃ j < ℓ, G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard = j ∧
        ∃ p, DistPairAt G k j p ∧ DistinguishesTangles s.1 s.2 p.1 p.2) ∧
      (∀ s ∈ canonicalSepSystem G k ℓ, s.swap ∈ canonicalSepSystem G k ℓ) ∧
      (∀ s ∈ canonicalSepSystem G k ℓ, ∀ t ∈ canonicalSepSystem G k ℓ, TSepNested s t) ∧
      (∀ (g : G ≃g G), ∀ s ∈ canonicalSepSystem G k ℓ, sepMap g s ∈ canonicalSepSystem G k ℓ) ∧
      (∀ j < ℓ, ∀ p, DistPairAt G k j p →
        ∃ s ∈ canonicalSepSystem G k ℓ, (s.1 ∩ s.2).encard = j ∧
          DistinguishesTangles s.1 s.2 p.1 p.2) := by
  intro ℓ
  induction ℓ with
  | zero =>
    exact ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ _ h ↦ h.elim,
      fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ ℓ ih =>
    obtain ⟨heff, hsymm, hnest, haut, hcomp⟩ := ih
    let prev := canonicalSepSystem G k ℓ
    let C := candSet G k ℓ prev
    let M := minCrossSet G k ℓ prev
    have hC_aut : ∀ (g : G ≃g G) (s : Set V × Set V), s ∈ C ↔ sepMap g s ∈ C := by
      have hdir : ∀ (g : G ≃g G) {s : Set V × Set V}, s ∈ C → sepMap g s ∈ C := by
        intro g s ⟨hsep, hcard, ⟨p, hp, hd⟩, hpn⟩
        refine ⟨hsep.sepMap g, by rw [sepMap_encard_inter]; exact hcard,
          ⟨(tangleMap g p.1, tangleMap g p.2), distPairAt_map_iso g hp,
            (distinguishesTangles_tangleMap_iff g).mpr hd⟩,
          fun t ht ↦ ?_⟩
        have hpre : sepMap g.symm t ∈ prev := haut g.symm t ht
        have := (sepMap_nested_iff g).mpr (hpn _ hpre)
        simpa using this
      intro g s
      exact ⟨hdir g, fun h ↦ by simpa using hdir g.symm h⟩
    have hM_aut : ∀ (g : G ≃g G) {s : Set V × Set V}, s ∈ M → sepMap g s ∈ M := by
      intro g s ⟨hsC, p, hp, hd, hmin⟩
      refine ⟨(hC_aut g s).mp hsC, (tangleMap g p.1, tangleMap g p.2), distPairAt_map_iso g hp,
        (distinguishesTangles_tangleMap_iff g).mpr hd, fun s' hs'C hs'd ↦ ?_⟩
      have hs'pre : sepMap g.symm s' ∈ C := (hC_aut g _).mpr (by simpa using hs'C)
      have hs'd_pre : DistinguishesTangles (sepMap g.symm s').1 (sepMap g.symm s').2 p.1 p.2 :=
        (distinguishesTangles_tangleMap_iff g).mp (by simpa using hs'd)
      have h1 := crossCount_map_iso g (hC_aut g) s
      have h2 := crossCount_map_iso g (hC_aut g) (sepMap g.symm s')
      rw [sepMap_apply_symm] at h2
      change crossCount C (sepMap g s) ≤ crossCount C s'
      rw [h1, h2]
      exact hmin _ hs'pre hs'd_pre
    have hM_symm : ∀ s ∈ M, s.swap ∈ M := by
      rintro s ⟨⟨hsep, hcard, ⟨q, hq, hqd⟩, hpn⟩, p, hp, hd, hmin⟩
      refine ⟨⟨hsep.symm, by simpa [Set.inter_comm] using hcard,
        ⟨q, hq, distinguishesTangles_swap_left.mpr hqd⟩,
        fun t ht ↦ sepNested_swap_left.mpr (hpn t ht)⟩,
        p, hp, distinguishesTangles_swap_left.mpr hd, fun s' hs'C hs'd ↦ ?_⟩
      rw [crossCount_swap]; exact hmin s' hs'C hs'd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro s (hs | hs)
      · obtain ⟨j, hj, rest⟩ := heff s hs; exact ⟨j, Nat.lt_succ_of_lt hj, rest⟩
      · exact ⟨ℓ, Nat.lt_succ_self ℓ, hs.1.1, hs.1.2.1, hs.1.2.2.1⟩
    · rintro s (hs | hs)
      · exact .inl (hsymm s hs)
      · exact .inr (hM_symm s hs)
    · rintro s (hs | hs) t (ht | ht)
      · exact hnest s hs t ht
      · exact (ht.1.2.2.2 s hs).symm
      · exact hs.1.2.2.2 t ht
      · exact minCrossSet_nested hconn hs ht
    · rintro g s (hs | hs)
      · exact .inl (haut g s hs)
      · exact .inr (hM_aut g hs)
    · intro j hj p hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · obtain ⟨s, hs, hc, hd⟩ := hcomp j hlt p hp
        exact ⟨s, .inl hs, hc, hd⟩
      · have hne : {s ∈ C | DistinguishesTangles s.1 s.2 p.1 p.2}.Nonempty :=
          exists_cand_of_prev hconn heff hsymm hnest hp
        obtain ⟨s, ⟨hsC, hsd⟩, hs_min⟩ := exists_min_nat_val hne (crossCount C)
        exact ⟨s, .inr ⟨hsC, p, hp, hsd, fun s' hs'C hs'd ↦ hs_min s' ⟨hs'C, hs'd⟩⟩, hsC.2.1, hsd⟩

end CanonicalSystem

/-! ### 3. Main Theorem Proof -/

/-- Pure-proof under standard Lean axioms of
`SimpleGraph.carmesin_exists_isCanonicalTreeOfTangles`. -/
theorem carmesin_exists_isCanonicalTreeOfTangles_proof {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) {k : ℕ} (_hk : 1 ≤ k) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecomposition T X ∧ G.IsCanonicalTreeOfTangles T X k := by
  let 𝒩 := canonicalSepSystem G k k
  obtain ⟨heff, hsymm, hnest, haut, hcomp⟩ := canonicalSepSystem_props hconn k k
  by_cases hne : 𝒩.Nonempty
  · have htight : ∀ ⦃s⦄, s ∈ 𝒩 → G.IsTightSeparation s.1 s.2 := fun s hs ↦ by
      obtain ⟨j, -, hsep, hc, p, ⟨m, -, hmin⟩, hd⟩ := heff s hs
      exact isTightSeparation_of_minDistOrder hconn hmin hsep hc hd
    have hord : ∀ ⦃s⦄, s ∈ 𝒩 → (s.1 ∩ s.2).encard < k := fun s hs ↦ by
      obtain ⟨j, hjk, -, hc, -⟩ := heff s hs
      exact hc ▸ Nat.cast_lt.mpr hjk
    obtain ⟨I, T, X, hcan, htightT, hdistT, hmem𝒩, hsurj𝒩⟩ :=
      exists_canonicalTreeDecomposition_of_nested_tight hconn hne (fun _ h ↦ hsymm _ h) htight hord
        (fun _ _ h₁ h₂ ↦ hnest _ h₁ _ h₂) (fun g _ h ↦ haut g _ h)
    refine ⟨I, T, X, hcan.1, hcan, htightT, hdistT, ?_, ?_⟩
    · intro m hmk 𝒯₁ 𝒯₂ hT₁ hT₂ hneT
      obtain ⟨ℓ, hℓm, hmin⟩ := exists_isMinDistOrder_of_ne hT₁ hT₂ hneT
      obtain ⟨s, hs𝒩, hsc, hsd⟩ := hcomp ℓ (hℓm.trans_le hmk) (𝒯₁, 𝒯₂) ⟨m, hmk, hmin⟩
      obtain ⟨a, c, hac, heq⟩ := hsurj𝒩 s hs𝒩
      exact ⟨a, c, hac, heq ▸ hsd, fun A' B' hAB' hd' ↦ by rw [heq, hsc]; exact hmin.2.2.2 hAB' hd'⟩
    · intro a c hac
      obtain ⟨j, -, -, -, p, ⟨m, hmk, hmin⟩, hd⟩ := heff _ (hmem𝒩 hac)
      exact ⟨m, p.1, p.2, hmk, hmin.1, hmin.2.1, hd⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : ∀ m ≤ k, ∀ 𝒯₁ 𝒯₂ : Set (Set V × Set V),
        G.IsTangle m 𝒯₁ → G.IsTangle m 𝒯₂ → 𝒯₁ = 𝒯₂ := by
      intro m hmk 𝒯₁ 𝒯₂ hT₁ hT₂
      by_contra hneT
      obtain ⟨ℓ, hℓm, hmin⟩ := exists_isMinDistOrder_of_ne hT₁ hT₂ hneT
      obtain ⟨s, hs𝒩, -⟩ := hcomp ℓ (hℓm.trans_le hmk) (𝒯₁, 𝒯₂) ⟨m, hmk, hmin⟩
      exact Set.notMem_empty s (hne ▸ hs𝒩)
    have h := isCanonicalTreeOfTangles_trivial_of_subsingleton (G := G) (k := k) hsub
    exact ⟨ULift.{u} (Fin 1), ⊥, fun _ ↦ Set.univ, h.1.1, h⟩

end SimpleGraph
