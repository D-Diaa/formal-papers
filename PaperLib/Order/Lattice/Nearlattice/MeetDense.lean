module

public import PaperLib.Order.Lattice.Nearlattice.Filter

/-!
# Finitely Meet-Dense Nearlattice Homomorphisms and Celani–Calomino Filter Isomorphism

This module develops the theory of *finitely meet-dense* nearlattice homomorphisms, filter pullback
(`PaperLib.NearlatticeFilter.comap`) and filter pushforward (`PaperLib.NearlatticeFilter.map`),
the principal-upset image identity $e[\uparrow a] = \uparrow e(a)$, Celani and Calomino's Filter
Isomorphism Theorem (2016), and the canonical finitely meet-dense distributive lattice extension of
any distributive nearlattice via Halaš prime ideals.

When a distributive nearlattice $(A, \sqcup, \top)$ embeds into a distributive lattice
$(L, \sqcup, \sqcap, \top)$ with greatest element $\top$ via an injective nearlattice homomorphism
$e : A \to L$ such that every element of $L$ is the greatest lower bound of $e[s]$ for some finite
subset $s \subseteq A$, filter pushforward $F \mapsto \mathrm{Fig}_L(e[F])$ and filter pullback
$G \mapsto e^{-1}[G]$ form mutually inverse order (and hence bounded complete lattice) isomorphisms
$\mathrm{Fi}(A) \simeq \mathrm{Fi}(L)$.

## Main definitions

- `PaperLib.NearlatticeHom.IsFinitelyMeetDense`: finitely meet-dense nearlattice homomorphisms.
- `PaperLib.NearlatticeFilter.comap`, `PaperLib.NearlatticeFilter.map`,
  `PaperLib.NearlatticeFilter.mapOrderIso`: filter pullback, filter pushforward, and their order
  isomorphism `PaperLib.NearlatticeFilter A ≃o PaperLib.NearlatticeFilter L`.
- `PaperLib.NearlatticeHom.iciOrderIso`: upset order isomorphism $\uparrow a \simeq \uparrow e(a)$.
- `PaperLib.IsDistribNearlattice.MeetDenseLattice`,
  `PaperLib.IsDistribNearlattice.toMeetDenseLattice`,
  `PaperLib.IsDistribNearlattice.filterOrderIsoMeetDenseLattice`: canonical finitely meet-dense
  distributive lattice extension $L(A)$ constructed via nearlattice prime ideals.
- `PaperLib.CoatomFan.toBoolProdHom`, `PaperLib.CoatomFan.filterOrderIsoBoolProd`: concrete
  non-lattice domain realization (`PaperLib.CoatomFan → Bool × Bool`).

## Main results

- `PaperLib.NearlatticeHom.isFinitelyMeetDense_def`,
  `PaperLib.NearlatticeHom.IsFinitelyMeetDense.id`,
  `PaperLib.NearlatticeHom.IsFinitelyMeetDense.of_surjective`,
  `PaperLib.NearlatticeHom.IsFinitelyMeetDense.comp`,
  `PaperLib.NearlatticeEquiv.isFinitelyMeetDense_toNearlatticeHom`,
  `PaperLib.NearlatticeHom.isFinitelyMeetDense_iff_finset_inf`: closure properties and `Finset.inf`
  characterization of finitely meet-dense homomorphisms on lattices with `⊤`.
- `PaperLib.NearlatticeFilter.gc_map_comap`, `PaperLib.NearlatticeFilter.map_principal`,
  `PaperLib.NearlatticeFilter.comap_principal_of_injective`,
  `PaperLib.NearlatticeFilter.map_top_of_isFinitelyMeetDense`: Galois connection and action on
  principal and extremal filters.
- `PaperLib.NearlatticeHom.image_Ici_eq`, `PaperLib.NearlatticeFilter.generate_image_Ici`:
  principal-upset image identity $e[\uparrow a] = \uparrow e(a)$.
- `PaperLib.NearlatticeFilter.comap_map`, `PaperLib.NearlatticeFilter.map_comap`: Celani–Calomino
  Filter Isomorphism Theorem (2016).
- `PaperLib.IsDistribNearlattice.isFinitelyMeetDense_toMeetDenseLattice`,
  `PaperLib.IsDistribNearlattice.toMeetDenseLattice_injective`,
  `PaperLib.IsDistribNearlattice.exists_injective_isFinitelyMeetDense`: properties and existence of
  the canonical finitely meet-dense distributive lattice extension.
- `PaperLib.CoatomFan.toBoolProdHom_injective`,
  `PaperLib.CoatomFan.isFinitelyMeetDense_toBoolProdHom`,
  `PaperLib.NearlatticeFilter.exists_injective_map_comap_ne`,
  `PaperLib.NearlatticeFilter.exists_isFinitelyMeetDense_comap_map_ne`: sharpness witnesses for
  finite meet-density and injectivity.

## References

- S. Celani and I. Calomino, *On homomorphic images and the free distributive lattice extension of
  a distributive nearlattice*, Reports on Mathematical Logic (2016),
  DOI `10.4467/20842589RM.16.005.5282`.
- S. A. Celani and I. Calomino, *Stone style duality for distributive nearlattices*, Algebra
  Universalis (2014), DOI `10.1007/s00012-014-0269-0`.
- R. Halaš, *Subdirectly irreducible distributive nearlattices*, Miskolc Mathematical Notes (2006),
  DOI `10.18514/mmn.2006.140`.
- L. J. González, *The Free Distributive Semilattice Extension of a Distributive Poset*, Order
  (2018), DOI `10.1007/s11083-018-9471-6`.
-/

public section

namespace PaperLib

/-! ### Finitely meet-dense nearlattice homomorphisms -/

namespace NearlatticeHom

section Basic
variable {A B C : Type*} [SemilatticeSup A] [OrderTop A]
  [SemilatticeSup B] [OrderTop B] [SemilatticeSup C] [OrderTop C]

/-- A nearlattice homomorphism `e : NearlatticeHom A B` is **finitely meet-dense** if every element
`u : B` is the greatest lower bound in `B` of `e '' s` for some finite subset `s : Set A` (with
$\inf \emptyset = \top$). -/
@[expose] def IsFinitelyMeetDense (e : NearlatticeHom A B) : Prop :=
  ∀ u : B, ∃ s : Set A, s.Finite ∧ IsGLB (e '' s) u

/-- Definitional unfolding of `NearlatticeHom.IsFinitelyMeetDense`. -/
theorem isFinitelyMeetDense_def (e : NearlatticeHom A B) :
    e.IsFinitelyMeetDense ↔ ∀ u : B, ∃ s : Set A, s.Finite ∧ IsGLB (e '' s) u := Iff.rfl

/-- Extract a finite subset `s : Set A` whose image under a finitely meet-dense homomorphism `e`
has greatest lower bound `u`. -/
theorem IsFinitelyMeetDense.exists_finite_isGLB {e : NearlatticeHom A B}
    (he : e.IsFinitelyMeetDense) (u : B) :
    ∃ s : Set A, s.Finite ∧ IsGLB (e '' s) u :=
  he u

/-- Every surjective nearlattice homomorphism is finitely meet-dense (using singleton sets). -/
theorem IsFinitelyMeetDense.of_surjective {e : NearlatticeHom A B}
    (he : Function.Surjective e) : e.IsFinitelyMeetDense := fun u ↦
  let ⟨a, ha⟩ := he u
  ⟨{a}, Set.finite_singleton a, by rw [Set.image_singleton, ha]; exact isGLB_singleton⟩

/-- The identity nearlattice homomorphism on `A` is finitely meet-dense. -/
@[simp] theorem IsFinitelyMeetDense.id : (NearlatticeHom.id A).IsFinitelyMeetDense :=
  of_surjective Function.surjective_id

/-- Composition of finitely meet-dense nearlattice homomorphisms is finitely meet-dense whenever
the intermediate carrier `B` is a nearlattice. -/
theorem IsFinitelyMeetDense.comp [IsNearlattice B] {g : NearlatticeHom B C}
    {f : NearlatticeHom A B} (hg : g.IsFinitelyMeetDense) (hf : f.IsFinitelyMeetDense) :
    (g.comp f).IsFinitelyMeetDense := by
  intro u
  have haux (t : Set B) (ht_fin : t.Finite) :
      ∃ s : Set A, s.Finite ∧ lowerBounds ((g.comp f) '' s) = lowerBounds (g '' t) := by
    induction t, ht_fin using Set.Finite.induction_on with
    | empty =>
      exact ⟨∅, Set.finite_empty, by simp⟩
    | @insert b t₀ _ _ ih =>
      obtain ⟨s₀, hs₀_fin, hs₀_lb⟩ := ih
      obtain ⟨sb, hsb_fin, hsb_glb⟩ := hf b
      have hgb : IsGLB ((g.comp f) '' sb) (g b) := by
        have h := g.map_isGLB_finite (hsb_fin.image f) hsb_glb
        rwa [← Set.image_comp] at h
      refine ⟨sb ∪ s₀, hsb_fin.union hs₀_fin, ?_⟩
      ext w
      rw [Set.image_union, lowerBounds_union, Set.mem_inter_iff, hs₀_lb,
        Set.image_insert_eq, lowerBounds_insert, Set.mem_inter_iff, Set.mem_Iic]
      exact and_congr_left' ⟨fun hw ↦ hgb.2 hw, fun hw _ hx ↦ hw.trans (hgb.1 hx)⟩
  obtain ⟨t, ht_fin, ht_glb⟩ := hg u
  obtain ⟨s, hs_fin, hslb⟩ := haux t ht_fin
  exact ⟨s, hs_fin, by rw [IsGLB, hslb]; exact ht_glb⟩

end Basic

section Lattice
variable {A L : Type*} [SemilatticeSup A] [OrderTop A] [Lattice L] [OrderTop L]

/-- Into a lattice `L` with greatest element `⊤`, a nearlattice homomorphism
`e : NearlatticeHom A L` is finitely meet-dense if and only if every element of `L` is of the form
`s.inf e` for some `s : Finset A`. -/
theorem isFinitelyMeetDense_iff_finset_inf {e : NearlatticeHom A L} :
    e.IsFinitelyMeetDense ↔ ∀ u : L, ∃ s : Finset A, s.inf e = u := by
  refine ⟨fun he u ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨s, hs_fin, hs_glb⟩ := he u
    refine ⟨hs_fin.toFinset, ?_⟩
    have himg : e '' (hs_fin.toFinset : Set A) = e '' s := by rw [hs_fin.coe_toFinset]
    exact Finset.isGLB_inf.unique (himg.symm ▸ hs_glb)
  · obtain ⟨s, rfl⟩ := h u
    exact ⟨s, s.finite_toSet, Finset.isGLB_inf⟩

end Lattice

end NearlatticeHom

namespace NearlatticeEquiv
variable {A B C : Type*} [SemilatticeSup A] [OrderTop A]
  [SemilatticeSup B] [OrderTop B] [SemilatticeSup C] [OrderTop C]

/-- Every nearlattice isomorphism is finitely meet-dense when viewed as a `NearlatticeHom`. -/
@[simp] theorem isFinitelyMeetDense_toNearlatticeHom (e : NearlatticeEquiv A B) :
    e.toNearlatticeHom.IsFinitelyMeetDense :=
  NearlatticeHom.IsFinitelyMeetDense.of_surjective (EquivLike.surjective e)

/-- Precomposing with a nearlattice isomorphism preserves and reflects finite meet-density. -/
@[simp] theorem isFinitelyMeetDense_comp_toNearlatticeHom_iff (e : NearlatticeEquiv A B)
    (f : NearlatticeHom B C) :
    (f.comp e.toNearlatticeHom).IsFinitelyMeetDense ↔ f.IsFinitelyMeetDense := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨s, hs_fin, hs_glb⟩ := h u
    refine ⟨e '' s, hs_fin.image e, ?_⟩
    rwa [← Set.image_comp]
  · obtain ⟨t, ht_fin, ht_glb⟩ := h u
    refine ⟨e.symm '' t, ht_fin.image e.symm, ?_⟩
    have himg : (f.comp e.toNearlatticeHom) '' (e.symm '' t) = f '' t := by
      ext c
      simp only [Set.mem_image, NearlatticeHom.comp_apply, toNearlatticeHom_apply]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hc⟩ ↦ ⟨b, hb, by rwa [apply_symm_apply] at hc⟩,
        fun ⟨b, hb, hc⟩ ↦ ⟨e.symm b, ⟨b, hb, rfl⟩, by rwa [apply_symm_apply]⟩⟩
    rwa [himg]

/-- Postcomposing with a nearlattice isomorphism preserves and reflects finite meet-density. -/
@[simp] theorem isFinitelyMeetDense_toNearlatticeHom_comp_iff (f : NearlatticeHom A B)
    (e : NearlatticeEquiv B C) :
    (e.toNearlatticeHom.comp f).IsFinitelyMeetDense ↔ f.IsFinitelyMeetDense := by
  refine ⟨fun h b ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨s, hs_fin, hs_glb⟩ := h (e b)
    refine ⟨s, hs_fin, e.isGLB_image_iff.mp ?_⟩
    rwa [← Set.image_comp]
  · obtain ⟨s, hs_fin, hs_glb⟩ := h (e.symm c)
    refine ⟨s, hs_fin, ?_⟩
    have heglb : IsGLB (e '' (f '' s)) (e (e.symm c)) := e.isGLB_image_iff.mpr hs_glb
    rwa [apply_symm_apply, ← Set.image_comp] at heglb

end NearlatticeEquiv

/-! ### Filter pullback (`NearlatticeFilter.comap`) and pushforward (`NearlatticeFilter.map`) -/

namespace NearlatticeFilter

section MapComap
variable {A B C : Type*} [SemilatticeSup A] [OrderTop A]
  [SemilatticeSup B] [OrderTop B] [SemilatticeSup C] [OrderTop C]

/-- **Filter pullback** $e^{-1}[G]$ of `G : NearlatticeFilter B` along `e : NearlatticeHom A B`. -/
@[expose] def comap (e : NearlatticeHom A B) (G : NearlatticeFilter B) : NearlatticeFilter A where
  carrier := e ⁻¹' G
  top_mem' := by change e ⊤ ∈ G; rw [map_top]; exact G.top_mem
  upper' _ _ hxy hx := G.mem_of_le (OrderHomClass.mono e hxy) hx
  isGLB_mem' {_ _ _} hx hy hm := G.isGLB_mem hx hy (e.map_isGLB hm)

/-- Definitional carrier formula for `NearlatticeFilter.comap`. -/
theorem comap_def (e : NearlatticeHom A B) (G : NearlatticeFilter B) :
    (G.comap e).carrier = e ⁻¹' G := rfl

@[simp, norm_cast, grind =] theorem coe_comap (e : NearlatticeHom A B) (G : NearlatticeFilter B) :
    (G.comap e : Set A) = e ⁻¹' G := rfl

@[simp, grind =] theorem mem_comap {e : NearlatticeHom A B} {G : NearlatticeFilter B} {x : A} :
    x ∈ G.comap e ↔ e x ∈ G := Iff.rfl

/-- `NearlatticeFilter.comap e` is monotone with respect to filter inclusion. -/
theorem comap_mono (e : NearlatticeHom A B) : Monotone (comap e) :=
  fun _ _ h _ hx ↦ h hx

@[simp] theorem comap_top (e : NearlatticeHom A B) :
    (⊤ : NearlatticeFilter B).comap e = ⊤ := rfl

@[simp] theorem comap_inf (e : NearlatticeHom A B) (G₁ G₂ : NearlatticeFilter B) :
    (G₁ ⊓ G₂).comap e = G₁.comap e ⊓ G₂.comap e := rfl

@[simp] theorem comap_id (F : NearlatticeFilter A) :
    F.comap (NearlatticeHom.id A) = F := rfl

/-- Contravariant functoriality of `NearlatticeFilter.comap` under composition. -/
theorem comap_comp (g : NearlatticeHom B C) (f : NearlatticeHom A B) (H : NearlatticeFilter C) :
    H.comap (g.comp f) = (H.comap g).comap f := rfl

/-- Along an injective nearlattice homomorphism `e`, pulling back `principal (e a)` recovers
`principal a`. -/
theorem comap_principal_of_injective {e : NearlatticeHom A B} (he : Function.Injective e) (a : A) :
    (principal (e a)).comap e = principal a := by
  ext x; simp [e.le_iff_le_of_injective he]

/-- Along an injective nearlattice homomorphism `e`, pulling back the least filter `⊥ = {⊤}`
recovers `⊥ = {⊤}`. -/
theorem comap_bot_of_injective {e : NearlatticeHom A B} (he : Function.Injective e) :
    (⊥ : NearlatticeFilter B).comap e = ⊥ := by
  rw [← principal_top, ← map_top e, comap_principal_of_injective he, principal_top]

/-- **Filter pushforward** $\mathrm{Fig}_B(e[F])$ of `F : NearlatticeFilter A` along
`e : NearlatticeHom A B`, defined as the nearlattice filter generated by `e '' F`. -/
@[expose] def map (e : NearlatticeHom A B) (F : NearlatticeFilter A) : NearlatticeFilter B :=
  generate (e '' (F : Set A))

/-- Definitional formula for `NearlatticeFilter.map`. -/
theorem map_def (e : NearlatticeHom A B) (F : NearlatticeFilter A) :
    F.map e = generate (e '' (F : Set A)) := rfl

/-- The set-theoretic image `e '' F` is contained in the pushforward filter `F.map e`. -/
theorem image_subset_map (e : NearlatticeHom A B) (F : NearlatticeFilter A) :
    e '' (F : Set A) ⊆ F.map e :=
  subset_generate _

/-- If `x ∈ F`, then `e x ∈ F.map e`. -/
theorem mem_map_of_mem (e : NearlatticeHom A B) {F : NearlatticeFilter A} {x : A} (hx : x ∈ F) :
    e x ∈ F.map e :=
  image_subset_map e F (Set.mem_image_of_mem e hx)

/-- Filter pushforward `map e` and filter pullback `comap e` form a Galois connection. -/
theorem gc_map_comap (e : NearlatticeHom A B) :
    GaloisConnection (NearlatticeFilter.map e) (NearlatticeFilter.comap e) :=
  fun _ _ ↦ generate_le_iff.trans Set.image_subset_iff

@[simp, grind =] theorem map_le_iff {e : NearlatticeHom A B} {F : NearlatticeFilter A}
    {G : NearlatticeFilter B} :
    F.map e ≤ G ↔ F ≤ G.comap e :=
  gc_map_comap e F G

/-- `NearlatticeFilter.map e` is monotone with respect to filter inclusion. -/
theorem map_mono (e : NearlatticeHom A B) : Monotone (map e) :=
  (gc_map_comap e).monotone_l

@[simp] theorem comap_sInf (e : NearlatticeHom A B) (S : Set (NearlatticeFilter B)) :
    (sInf S).comap e = ⨅ G ∈ S, G.comap e :=
  (gc_map_comap e).u_sInf

@[simp] theorem comap_iInf {ι : Sort*} (e : NearlatticeHom A B) (g : ι → NearlatticeFilter B) :
    (⨅ i, g i).comap e = ⨅ i, (g i).comap e :=
  (gc_map_comap e).u_iInf

@[simp] theorem map_bot (e : NearlatticeHom A B) :
    (⊥ : NearlatticeFilter A).map e = ⊥ :=
  (gc_map_comap e).l_bot

@[simp] theorem map_sup (e : NearlatticeHom A B) (F₁ F₂ : NearlatticeFilter A) :
    (F₁ ⊔ F₂).map e = F₁.map e ⊔ F₂.map e :=
  (gc_map_comap e).l_sup

@[simp] theorem map_sSup (e : NearlatticeHom A B) (S : Set (NearlatticeFilter A)) :
    (sSup S).map e = ⨆ F ∈ S, F.map e :=
  (gc_map_comap e).l_sSup

@[simp] theorem map_iSup {ι : Sort*} (e : NearlatticeHom A B) (f : ι → NearlatticeFilter A) :
    (⨆ i, f i).map e = ⨆ i, (f i).map e :=
  (gc_map_comap e).l_iSup

/-- Pushing forward a generated filter `generate X` along `e` yields `generate (e '' X)`. -/
@[simp] theorem map_generate (e : NearlatticeHom A B) (X : Set A) :
    (generate X).map e = generate (e '' X) :=
  eq_of_forall_ge_iff fun _ ↦ by simp [Set.image_subset_iff]

/-- For any nearlattice homomorphism `e : NearlatticeHom A B` and `a : A`, the filter generated by
`e '' Set.Ici a` is the principal filter `principal (e a)`. -/
theorem generate_image_Ici (e : NearlatticeHom A B) (a : A) :
    generate (e '' Set.Ici a) = principal (e a) := by
  refine le_antisymm (generate_le_iff.mpr ?_) (principal_le_iff.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_principal.mpr (OrderHomClass.mono e hx)
  · exact subset_generate _ ⟨a, le_rfl, rfl⟩

/-- Pushing forward `principal a` along any nearlattice homomorphism `e` yields
`principal (e a)`. -/
@[simp] theorem map_principal (e : NearlatticeHom A B) (a : A) :
    (principal a).map e = principal (e a) :=
  generate_image_Ici e a

@[simp] theorem map_id (F : NearlatticeFilter A) :
    F.map (NearlatticeHom.id A) = F := by
  rw [map_def, NearlatticeHom.coe_id, Set.image_id, generate_coe]

/-- Covariant functoriality of `NearlatticeFilter.map` under composition. -/
theorem map_comp (g : NearlatticeHom B C) (f : NearlatticeHom A B) (F : NearlatticeFilter A) :
    F.map (g.comp f) = (F.map f).map g :=
  eq_of_forall_ge_iff fun _ ↦ by simp [comap_comp]

/-- Along a finitely meet-dense nearlattice homomorphism `e` into a nearlattice `B`, pushing
forward the improper filter `⊤` yields `⊤`. -/
theorem map_top_of_isFinitelyMeetDense [IsNearlattice B] {e : NearlatticeHom A B}
    (he : e.IsFinitelyMeetDense) :
    (⊤ : NearlatticeFilter A).map e = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨s, hs_fin, hs_glb⟩ := he u
  have hsub : e '' s ⊆ (⊤ : NearlatticeFilter A).map e := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_map_of_mem e (mem_top x)
  exact ((⊤ : NearlatticeFilter A).map e).isGLB_finite_mem (hs_fin.image e) hsub hs_glb

end MapComap

end NearlatticeFilter

/-! ### Principal-upset image identity and Celani–Calomino Filter Isomorphism -/

namespace NearlatticeHom
variable {A L : Type*} [SemilatticeSup A] [OrderTop A] [IsNearlattice A]
  [SemilatticeSup L] [OrderTop L]

/-- **Principal-upset image identity**: if `e : NearlatticeHom A L` is an injective finitely
meet-dense nearlattice homomorphism out of a nearlattice `A`, then `e '' Set.Ici a = Set.Ici (e a)`
for every `a : A`. -/
theorem image_Ici_eq {e : NearlatticeHom A L} (he_inj : Function.Injective e)
    (he_dense : e.IsFinitelyMeetDense) (a : A) :
    e '' Set.Ici a = Set.Ici (e a) := by
  refine Set.Subset.antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact OrderHomClass.mono e hx
  · obtain ⟨s, hs_fin, hs_glb⟩ := he_dense u
    have has : a ∈ lowerBounds s := fun x hx ↦
      (e.le_iff_le_of_injective he_inj).mp (hu.trans (hs_glb.1 (Set.mem_image_of_mem e hx)))
    obtain ⟨y, hy_glb⟩ := IsNearlattice.exists_isGLB_of_finite_bddBelow hs_fin ⟨a, has⟩
    exact ⟨y, hy_glb.2 has, (e.map_isGLB_finite hs_fin hy_glb).unique hs_glb⟩

/-- Order isomorphism `Set.Ici a ≃o Set.Ici (e a)` induced on principal upsets by an injective
finitely meet-dense nearlattice homomorphism `e : NearlatticeHom A L` out of a nearlattice `A`. -/
@[expose] noncomputable def iciOrderIso {e : NearlatticeHom A L} (he_inj : Function.Injective e)
    (he_dense : e.IsFinitelyMeetDense) (a : A) :
    Set.Ici a ≃o Set.Ici (e a) where
  toEquiv := Equiv.ofBijective (fun x : Set.Ici a ↦ ⟨e x.1, OrderHomClass.mono e x.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (he_inj (congrArg Subtype.val h)), fun u ↦ by
      have hu : u.1 ∈ e '' Set.Ici a := by
        rw [e.image_Ici_eq he_inj he_dense a]
        exact u.2
      obtain ⟨y, hy, hyu⟩ := hu
      exact ⟨⟨y, hy⟩, Subtype.ext hyu⟩⟩
  map_rel_iff' := e.le_iff_le_of_injective he_inj

@[simp, grind =] theorem coe_iciOrderIso_apply {e : NearlatticeHom A L}
    (he_inj : Function.Injective e) (he_dense : e.IsFinitelyMeetDense) (a : A) (x : Set.Ici a) :
    ((e.iciOrderIso he_inj he_dense a x) : L) = e x.1 := rfl

@[simp, grind =] theorem map_coe_iciOrderIso_symm_apply {e : NearlatticeHom A L}
    (he_inj : Function.Injective e) (he_dense : e.IsFinitelyMeetDense) (a : A)
    (u : Set.Ici (e a)) :
    e ((e.iciOrderIso he_inj he_dense a).symm u).1 = u.1 :=
  congrArg Subtype.val ((e.iciOrderIso he_inj he_dense a).apply_symm_apply u)

end NearlatticeHom

namespace NearlatticeFilter

section CelaniCalomino

/-- Left-inverse identity $e^{-1}[\mathrm{Fig}_L(e[F])] = F$ of the Celani–Calomino theorem: along
any injective nearlattice homomorphism `e : NearlatticeHom A L` from a nearlattice `A` into a
distributive lattice `L` with greatest element `⊤`, pulling back `F.map e` recovers `F`. -/
theorem comap_map {A L : Type*} [SemilatticeSup A] [OrderTop A] [IsNearlattice A]
    [DistribLattice L] [OrderTop L] {e : NearlatticeHom A L} (he_inj : Function.Injective e)
    (F : NearlatticeFilter A) :
    (F.map e).comap e = F := by
  refine le_antisymm (fun x hx ↦ ?_) ((gc_map_comap e).le_u_l F)
  rw [mem_comap, map_def, mem_generate_iff_of_distribLattice] at hx
  obtain ⟨T, hT_fin, hTF, mL, hmL_glb, hmL_le⟩ := hx
  let s : Set A := e ⁻¹' T
  have hs_fin : s.Finite := hT_fin.preimage he_inj.injOn
  have hsF : s ⊆ F := fun y hy ↦ by
    obtain ⟨z, hzF, hzy⟩ := hTF hy
    exact he_inj hzy ▸ hzF
  have hes : e '' s = T := by
    refine Set.Subset.antisymm (Set.image_preimage_subset e T) fun t ht ↦ ?_
    obtain ⟨z, _, rfl⟩ := hTF ht
    exact ⟨z, ht, rfl⟩
  let sx : Set A := (x ⊔ ·) '' s
  have hsx_fin : sx.Finite := hs_fin.image (x ⊔ ·)
  have hsx_F : sx ⊆ F := by
    rintro _ ⟨y, hy, rfl⟩
    exact F.mem_of_le le_sup_right (hsF hy)
  have hsx_bdd : BddBelow sx := ⟨x, by rintro _ ⟨_, _, rfl⟩; exact le_sup_left⟩
  obtain ⟨m, hm_glb⟩ := IsNearlattice.exists_isGLB_of_finite_bddBelow hsx_fin hsx_bdd
  have hmF : m ∈ F := F.isGLB_finite_mem hsx_fin hsx_F hm_glb
  have hem_glb : IsGLB (e '' sx) (e m) := e.map_isGLB_finite hsx_fin hm_glb
  have himg : e '' sx = (e x ⊔ ·) '' T := by
    rw [← hes]
    ext u
    simp only [sx, Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ by rw [SupHomClass.map_sup]
  have hex_glb : IsGLB ((e x ⊔ ·) '' T) (e x) := by
    have h := IsDistribNearlattice.sup_isGLB_finite hT_fin hmL_glb (e x)
    rwa [sup_eq_left.mpr hmL_le] at h
  have hmx : m = x := he_inj ((himg ▸ hem_glb).unique hex_glb)
  exact hmx ▸ hmF

/-- Right-inverse identity $\mathrm{Fig}_L(e[e^{-1}[G]]) = G$ of the Celani–Calomino theorem: along
any finitely meet-dense nearlattice homomorphism `e : NearlatticeHom A L` into a nearlattice `L`,
pushing forward `G.comap e` recovers `G`. -/
theorem map_comap {A L : Type*} [SemilatticeSup A] [OrderTop A]
    [SemilatticeSup L] [OrderTop L] [IsNearlattice L] {e : NearlatticeHom A L}
    (he_dense : e.IsFinitelyMeetDense) (G : NearlatticeFilter L) :
    (G.comap e).map e = G := by
  refine le_antisymm ((gc_map_comap e).l_u_le G) fun u hu ↦ ?_
  obtain ⟨s, hs_fin, hs_glb⟩ := he_dense u
  have hsub : e '' s ⊆ (G.comap e).map e := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_map_of_mem e
      (mem_comap.mpr (G.mem_of_le (hs_glb.1 (Set.mem_image_of_mem e hy)) hu))
  exact ((G.comap e).map e).isGLB_finite_mem (hs_fin.image e) hsub hs_glb

/-- **Celani–Calomino Filter Isomorphism Theorem (2016)**: an injective finitely meet-dense
nearlattice homomorphism `e : NearlatticeHom A L` from a nearlattice `A` into a distributive
lattice `L` with greatest element `⊤` induces a canonical order isomorphism (and hence bounded
complete lattice isomorphism) `NearlatticeFilter A ≃o NearlatticeFilter L` via filter pushforward
`map e` and filter pullback `comap e`. -/
@[expose] def mapOrderIso {A L : Type*} [SemilatticeSup A] [OrderTop A] [IsNearlattice A]
    [DistribLattice L] [OrderTop L] {e : NearlatticeHom A L} (he_inj : Function.Injective e)
    (he_dense : e.IsFinitelyMeetDense) :
    NearlatticeFilter A ≃o NearlatticeFilter L :=
  { toFun := map e
    invFun := comap e
    left_inv := comap_map he_inj
    right_inv := map_comap he_dense
    map_rel_iff' := fun {F₁ F₂} ↦
      ⟨fun h ↦ by
        have hc : (F₁.map e).comap e ≤ (F₂.map e).comap e := comap_mono e h
        rwa [comap_map he_inj, comap_map he_inj] at hc,
       fun h ↦ map_mono e h⟩ }

@[simp, grind =] theorem mapOrderIso_apply {A L : Type*} [SemilatticeSup A] [OrderTop A]
    [IsNearlattice A] [DistribLattice L] [OrderTop L] {e : NearlatticeHom A L}
    (he_inj : Function.Injective e) (he_dense : e.IsFinitelyMeetDense) (F : NearlatticeFilter A) :
    mapOrderIso he_inj he_dense F = F.map e := rfl

@[simp, grind =] theorem mapOrderIso_symm_apply {A L : Type*} [SemilatticeSup A] [OrderTop A]
    [IsNearlattice A] [DistribLattice L] [OrderTop L] {e : NearlatticeHom A L}
    (he_inj : Function.Injective e) (he_dense : e.IsFinitelyMeetDense) (G : NearlatticeFilter L) :
    (mapOrderIso he_inj he_dense).symm G = G.comap e := rfl

end CelaniCalomino

end NearlatticeFilter

/-! ### Canonical realization via nearlattice prime ideals -/

namespace IsDistribNearlattice

section CanonicalExtension
universe u
variable (A : Type u) [SemilatticeSup A] [OrderTop A]

private lemma primeAvoid_top :
    ({P : {I : Order.Ideal A // Order.Ideal.IsNearlatticePrime I} | (⊤ : A) ∉ P.1}) = Set.univ :=
  Set.eq_univ_of_forall fun P ↦ P.2.top_notMem

private lemma primeAvoid_sup (a b : A) :
    ({P : {I : Order.Ideal A // Order.Ideal.IsNearlatticePrime I} | a ⊔ b ∉ P.1}) =
      {P | a ∉ P.1} ∪ {P | b ∉ P.1} := by
  ext P
  change a ⊔ b ∉ P.1 ↔ a ∉ P.1 ∨ b ∉ P.1
  exact ⟨fun hab ↦ Classical.or_iff_not_imp_left.mpr fun ha hb ↦
      hab (P.1.sup_mem (not_not.mp ha) hb),
    fun h hab ↦ h.elim (fun ha ↦ ha (P.1.lower le_sup_left hab))
      (fun hb ↦ hb (P.1.lower le_sup_right hab))⟩

private lemma primeAvoid_isGLB {a b m : A} (hm : IsGLB {a, b} m) :
    ({P : {I : Order.Ideal A // Order.Ideal.IsNearlatticePrime I} | m ∉ P.1}) =
      {P | a ∉ P.1} ∩ {P | b ∉ P.1} := by
  ext P
  change m ∉ P.1 ↔ a ∉ P.1 ∧ b ∉ P.1
  refine ⟨fun hmP ↦ ⟨fun ha ↦ hmP (P.1.lower (hm.1 (Set.mem_insert a {b})) ha),
      fun hb ↦ hmP (P.1.lower (hm.1 (Set.mem_insert_of_mem a rfl)) hb)⟩,
    fun ⟨ha, hb⟩ hmP ↦ (P.2.mem_or_mem hm hmP).elim ha hb⟩

private lemma exists_finite_iInter_union {s₁ s₂ : Set A} (hs₁ : s₁.Finite) (hs₂ : s₂.Finite) :
    ∃ s : Set A, s.Finite ∧
      (⋂ x ∈ s₁, {P : {I : Order.Ideal A // Order.Ideal.IsNearlatticePrime I} | x ∉ P.1}) ∪
        (⋂ y ∈ s₂, {P | y ∉ P.1}) =
      ⋂ z ∈ s, {P | z ∉ P.1} := by
  induction s₁, hs₁ using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅, Set.finite_empty, by simp⟩
  | @insert a t₁ _ _ ih =>
    obtain ⟨s₀, hs₀_fin, hs₀_eq⟩ := ih
    refine ⟨((a ⊔ ·) '' s₂) ∪ s₀, (hs₂.image (a ⊔ ·)).union hs₀_fin, ?_⟩
    rw [Set.biInter_insert, Set.inter_union_distrib_right, hs₀_eq]
    have hleft : ({P : {I : Order.Ideal A // Order.Ideal.IsNearlatticePrime I} | a ∉ P.1}) ∪
        (⋂ y ∈ s₂, {P | y ∉ P.1}) = ⋂ z ∈ (a ⊔ ·) '' s₂, {P | z ∉ P.1} := by
      ext P
      simp only [Set.mem_union, Set.mem_iInter, Set.mem_image, forall_exists_index, and_imp]
      refine ⟨fun h z y hy hzy ↦ ?_, fun h ↦ ?_⟩
      · subst hzy
        rw [primeAvoid_sup]
        exact h.elim Or.inl fun h₂ ↦ Or.inr (h₂ y hy)
      · by_cases ha : a ∉ P.1
        · exact Or.inl ha
        · refine Or.inr fun y hy ↦ ?_
          have hay := h (a ⊔ y) y hy rfl
          rw [primeAvoid_sup] at hay
          exact hay.resolve_left ha
    rw [hleft]
    ext P
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, or_imp, forall_and]

/-- The canonical finitely meet-dense distributive lattice extension $L(A)$ of a join-semilattice
`A` with greatest element $\top$, whose elements are subsets of nearlattice prime ideals of `A`
realized as finite intersections $\bigcap_{x \in s} \{P \mid x \notin P\}$. -/
@[ext]
structure MeetDenseLattice : Type u where
  /-- Underlying set of nearlattice prime ideals of `A`. -/
  carrier : Set {P : Order.Ideal A // Order.Ideal.IsNearlatticePrime P}
  /-- Witness that `carrier` is a finite intersection of prime-ideal avoidance sets. -/
  exists_finite_eq' : ∃ s : Set A, s.Finite ∧ carrier = ⋂ x ∈ s, {P | x ∉ P.1}

namespace MeetDenseLattice
variable {A}

/-- `DistribLattice` structure on `MeetDenseLattice A` via set union and set intersection. -/
instance instDistribLattice : DistribLattice (MeetDenseLattice A) where
  le U V := U.carrier ⊆ V.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := MeetDenseLattice.ext (Set.Subset.antisymm h₁ h₂)
  sup U V :=
    { carrier := U.carrier ∪ V.carrier
      exists_finite_eq' := by
        obtain ⟨s₁, hs₁, hU⟩ := U.exists_finite_eq'
        obtain ⟨s₂, hs₂, hV⟩ := V.exists_finite_eq'
        obtain ⟨s, hs, hUV⟩ := exists_finite_iInter_union A hs₁ hs₂
        exact ⟨s, hs, by rw [hU, hV, hUV]⟩ }
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf U V :=
    { carrier := U.carrier ∩ V.carrier
      exists_finite_eq' := by
        obtain ⟨s₁, hs₁, hU⟩ := U.exists_finite_eq'
        obtain ⟨s₂, hs₂, hV⟩ := V.exists_finite_eq'
        refine ⟨s₁ ∪ s₂, hs₁.union hs₂, ?_⟩
        ext P
        rw [hU, hV]
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, or_imp, forall_and] }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf U V W _ h := by
    rcases h with ⟨h₁ | h₂, h₃ | h₄⟩
    · exact Or.inl h₁
    · exact Or.inl h₁
    · exact Or.inl h₃
    · exact Or.inr ⟨h₂, h₄⟩

/-- `OrderTop` structure on `MeetDenseLattice A`, with `⊤` given by `Set.univ`. -/
instance instOrderTop : OrderTop (MeetDenseLattice A) where
  top := ⟨Set.univ, ∅, Set.finite_empty, by simp⟩
  le_top _ := Set.subset_univ _

/-- Every element of `MeetDenseLattice A` is a finite intersection of prime-ideal avoidance sets. -/
theorem exists_finite_eq (U : MeetDenseLattice A) :
    ∃ s : Set A, s.Finite ∧ U.carrier = ⋂ x ∈ s, {P | x ∉ P.1} :=
  U.exists_finite_eq'

@[simp] lemma carrier_le_carrier {U V : MeetDenseLattice A} :
    U.carrier ⊆ V.carrier ↔ U ≤ V := Iff.rfl

@[simp] lemma carrier_top : (⊤ : MeetDenseLattice A).carrier = Set.univ := rfl

@[simp] lemma carrier_sup (U V : MeetDenseLattice A) :
    (U ⊔ V).carrier = U.carrier ∪ V.carrier := rfl

@[simp] lemma carrier_inf (U V : MeetDenseLattice A) :
    (U ⊓ V).carrier = U.carrier ∩ V.carrier := rfl

end MeetDenseLattice

/-- Canonical finitely meet-dense nearlattice homomorphism $e_A : A \to L(A)$ sending `a : A` to
the prime-ideal avoidance set $\{P \in \mathcal{X}(A) \mid a \notin P\}$. -/
@[expose] def toMeetDenseLattice : NearlatticeHom A (MeetDenseLattice A) where
  toFun a := ⟨{P | a ∉ P.1}, {a}, Set.finite_singleton a, by simp⟩
  map_sup' a b := by exact MeetDenseLattice.ext (primeAvoid_sup A a b)
  map_top' := by exact MeetDenseLattice.ext (primeAvoid_top A)
  map_isGLB' {x y m} hm := by
    have hinf : (⟨{P | m ∉ P.1}, {m}, Set.finite_singleton m, by simp⟩ : MeetDenseLattice A) =
        ⟨{P | x ∉ P.1}, {x}, Set.finite_singleton x, by simp⟩ ⊓
        ⟨{P | y ∉ P.1}, {y}, Set.finite_singleton y, by simp⟩ :=
      MeetDenseLattice.ext (primeAvoid_isGLB A hm)
    rw [hinf]
    exact isGLB_pair

section
variable {A}

@[simp, grind =] theorem carrier_toMeetDenseLattice_apply (a : A) :
    (toMeetDenseLattice A a).carrier = {P | a ∉ P.1} := rfl

/-- The canonical nearlattice homomorphism `toMeetDenseLattice A` is finitely meet-dense. -/
@[simp] theorem isFinitelyMeetDense_toMeetDenseLattice :
    (toMeetDenseLattice A).IsFinitelyMeetDense := by
  intro U
  obtain ⟨s, hs_fin, hU⟩ := U.exists_finite_eq
  refine ⟨s, hs_fin, ?_, fun W hW ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change U.carrier ⊆ {P | x ∉ P.1}
    rw [hU]
    exact Set.biInter_subset_of_mem hx
  · change W.carrier ⊆ U.carrier
    rw [hU]
    exact Set.subset_iInter₂ fun x hx ↦ hW (Set.mem_image_of_mem (toMeetDenseLattice A) hx)

/-- For a distributive nearlattice `A`, the canonical nearlattice homomorphism
`toMeetDenseLattice A` is injective (by Halaš's Prime Ideal Separation Theorem). -/
theorem toMeetDenseLattice_injective [IsDistribNearlattice A] :
    Function.Injective (toMeetDenseLattice A) := by
  intro a b hab
  have hcarrier :
      ({P : {I : Order.Ideal A // Order.Ideal.IsNearlatticePrime I} | a ∉ P.1}) =
        {P | b ∉ P.1} :=
    congrArg MeetDenseLattice.carrier hab
  have hle : ∀ x y : A,
      ({P : {I : Order.Ideal A // Order.Ideal.IsNearlatticePrime I} | x ∉ P.1}) ⊆
        {P | y ∉ P.1} → x ≤ y := by
    intro x y hsub
    by_contra hxy
    obtain ⟨P, hP, hyP, hxP⟩ := exists_isNearlatticePrime_mem_notMem hxy
    exact @hsub ⟨P, hP⟩ hxP hyP
  exact le_antisymm (hle a b hcarrier.le) (hle b a hcarrier.ge)

end

/-- **Existence of an injective finitely meet-dense distributive lattice extension**: every
distributive nearlattice `A : Type u` admits an injective finitely meet-dense nearlattice
homomorphism into a distributive lattice `L : Type u` with greatest element `⊤`. -/
theorem exists_injective_isFinitelyMeetDense [IsDistribNearlattice A] :
    ∃ (L : Type u) (_ : DistribLattice L) (_ : OrderTop L) (e : NearlatticeHom A L),
      Function.Injective e ∧ e.IsFinitelyMeetDense :=
  ⟨MeetDenseLattice A, inferInstance, inferInstance, toMeetDenseLattice A,
    toMeetDenseLattice_injective, isFinitelyMeetDense_toMeetDenseLattice⟩

/-- Canonical order isomorphism `NearlatticeFilter A ≃o NearlatticeFilter (MeetDenseLattice A)`
for any distributive nearlattice `A`. -/
@[expose] def filterOrderIsoMeetDenseLattice [IsDistribNearlattice A] :
    NearlatticeFilter A ≃o NearlatticeFilter (MeetDenseLattice A) :=
  NearlatticeFilter.mapOrderIso toMeetDenseLattice_injective
    isFinitelyMeetDense_toMeetDenseLattice

end CanonicalExtension

@[simp, grind =] theorem filterOrderIsoMeetDenseLattice_apply {A : Type*} [SemilatticeSup A]
    [OrderTop A] [IsDistribNearlattice A] (F : NearlatticeFilter A) :
    filterOrderIsoMeetDenseLattice A F = F.map (toMeetDenseLattice A) := rfl

@[simp, grind =] theorem filterOrderIsoMeetDenseLattice_symm_apply {A : Type*} [SemilatticeSup A]
    [OrderTop A] [IsDistribNearlattice A] (G : NearlatticeFilter (MeetDenseLattice A)) :
    (filterOrderIsoMeetDenseLattice A).symm G = G.comap (toMeetDenseLattice A) := rfl

end IsDistribNearlattice

/-! ### Concrete domain benchmark (`CoatomFan`) and hypothesis sharpness -/

namespace CoatomFan

/-- Explicit injective finitely meet-dense nearlattice homomorphism from the non-lattice
semi-Boolean distributive nearlattice `CoatomFan` into the four-element Boolean square
`Bool × Bool`, sending `top ↦ (true, true)`, `left ↦ (true, false)`, `right ↦ (false, true)`. -/
@[expose] def toBoolProdHom : NearlatticeHom CoatomFan (Bool × Bool) where
  toFun
    | top => (true, true)
    | left => (true, false)
    | right => (false, true)
  map_sup' x y := by cases x <;> cases y <;> rfl
  map_top' := rfl
  map_isGLB' {x y m} hm := by
    let f : CoatomFan → Bool × Bool := fun
      | top => (true, true)
      | left => (true, false)
      | right => (false, true)
    change IsGLB {f x, f y} (f m)
    have hmx : m ≤ x := hm.1 (Set.mem_insert x {y})
    have hmy : m ≤ y := hm.1 (Set.mem_insert_of_mem x rfl)
    have htop_right (z : CoatomFan) : IsGLB {z, top} z :=
      ⟨fun _ hw ↦ hw.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ Set.mem_singleton_iff.mp h ▸ le_top),
       fun _ hw ↦ hw (Set.mem_insert z {top})⟩
    have htop_left (z : CoatomFan) : IsGLB {top, z} z := by
      rw [Set.pair_comm]; exact htop_right z
    cases x with
    | top =>
      rw [hm.unique (htop_left y)]
      have hfy : f y = (true, true) ⊓ f y := by cases y <;> rfl
      rw [hfy]; exact isGLB_pair
    | left =>
      cases y with
      | top =>
        rw [hm.unique (htop_right left)]
        exact isGLB_pair
      | left =>
        rw [Set.pair_eq_singleton] at hm ⊢
        rw [hm.unique isGLB_singleton]
        exact isGLB_singleton
      | right =>
        cases m <;> first | exact absurd hmx (by decide) | exact absurd hmy (by decide)
    | right =>
      cases y with
      | top =>
        rw [hm.unique (htop_right right)]
        exact isGLB_pair
      | left =>
        cases m <;> first | exact absurd hmx (by decide) | exact absurd hmy (by decide)
      | right =>
        rw [Set.pair_eq_singleton] at hm ⊢
        rw [hm.unique isGLB_singleton]
        exact isGLB_singleton

@[simp, grind =] theorem toBoolProdHom_top : toBoolProdHom top = (true, true) := rfl

@[simp, grind =] theorem toBoolProdHom_left : toBoolProdHom left = (true, false) := rfl

@[simp, grind =] theorem toBoolProdHom_right : toBoolProdHom right = (false, true) := rfl

/-- `CoatomFan.toBoolProdHom` is injective. -/
theorem toBoolProdHom_injective : Function.Injective toBoolProdHom := by
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all

/-- `CoatomFan.toBoolProdHom` is finitely meet-dense in `Bool × Bool` (with `(false, false)`
realized as the binary meet of `toBoolProdHom left` and `toBoolProdHom right`). -/
theorem isFinitelyMeetDense_toBoolProdHom : toBoolProdHom.IsFinitelyMeetDense := by
  rw [NearlatticeHom.isFinitelyMeetDense_iff_finset_inf]
  rintro ⟨_ | _, _ | _⟩
  · exact ⟨{left, right}, by decide⟩
  · exact ⟨{right}, rfl⟩
  · exact ⟨{left}, rfl⟩
  · exact ⟨∅, rfl⟩

/-- Concrete instantiation of the Celani–Calomino filter isomorphism on the non-lattice
semi-Boolean distributive nearlattice `CoatomFan`:
`NearlatticeFilter CoatomFan ≃o NearlatticeFilter (Bool × Bool)`. -/
@[expose] def filterOrderIsoBoolProd :
    NearlatticeFilter CoatomFan ≃o NearlatticeFilter (Bool × Bool) :=
  NearlatticeFilter.mapOrderIso toBoolProdHom_injective isFinitelyMeetDense_toBoolProdHom

@[simp, grind =] theorem filterOrderIsoBoolProd_apply (F : NearlatticeFilter CoatomFan) :
    filterOrderIsoBoolProd F = F.map toBoolProdHom := rfl

@[simp, grind =] theorem filterOrderIsoBoolProd_symm_apply
    (G : NearlatticeFilter (Bool × Bool)) :
    filterOrderIsoBoolProd.symm G = G.comap toBoolProdHom := rfl

end CoatomFan

namespace NearlatticeFilter

private lemma map_sup_of_monotone_linearOrder {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (x y : α) : f (x ⊔ y) = f x ⊔ f y := by
  rcases le_total x y with hxy | hyx
  · rw [sup_eq_right.mpr hxy, sup_eq_right.mpr (hf hxy)]
  · rw [sup_eq_left.mpr hyx, sup_eq_left.mpr (hf hyx)]

private lemma map_inf_of_monotone_linearOrder {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (x y : α) : f (x ⊓ y) = f x ⊓ f y := by
  rcases le_total x y with hxy | hyx
  · rw [inf_eq_left.mpr hxy, inf_eq_left.mpr (hf hxy)]
  · rw [inf_eq_right.mpr hyx, inf_eq_right.mpr (hf hyx)]

/-- **Sharpness of finite meet-density in `map_comap`**: there exist an injective nearlattice
homomorphism `e : NearlatticeHom Bool (Fin 3)` (`false ↦ 1`, `true ↦ 2`) that is not finitely
meet-dense and a filter `G : NearlatticeFilter (Fin 3)` (`principal 0`) for which
`(G.comap e).map e ≠ G`. -/
theorem exists_injective_map_comap_ne :
    ∃ (e : NearlatticeHom Bool (Fin 3)) (G : NearlatticeFilter (Fin 3)),
      Function.Injective e ∧ ¬ e.IsFinitelyMeetDense ∧ (G.comap e).map e ≠ G := by
  let f : Bool → Fin 3 := fun b ↦ if b then 2 else 1
  have hf_mono : Monotone f := fun x y hxy ↦ by
    cases x <;> cases y <;> first | decide | exact absurd hxy (by decide)
  let e : NearlatticeHom Bool (Fin 3) :=
    { toFun := f
      map_sup' := map_sup_of_monotone_linearOrder hf_mono
      map_top' := rfl
      map_isGLB' := fun {_ _ _} hm ↦ by
        rw [hm.unique isGLB_pair, map_inf_of_monotone_linearOrder hf_mono]
        exact isGLB_pair }
  refine ⟨e, principal 0, ?_, ?_, ?_⟩
  · rintro (_ | _) (_ | _) h
    · rfl
    · change (1 : Fin 3) = 2 at h; exact absurd h (by decide)
    · change (2 : Fin 3) = 1 at h; exact absurd h (by decide)
    · rfl
  · rw [NearlatticeHom.isFinitelyMeetDense_iff_finset_inf]
    intro h
    obtain ⟨s, hs⟩ := h 0
    have hle : (1 : Fin 3) ≤ s.inf e := Finset.le_inf fun b _ ↦ by
      change (1 : Fin 3) ≤ if b then 2 else 1
      cases b <;> decide
    rw [hs] at hle
    exact absurd hle (by decide)
  · intro heq
    have hcomap : (principal (0 : Fin 3)).comap e = principal false :=
      SetLike.ext fun b ↦ by
        rw [mem_comap, mem_principal, mem_principal]
        change (0 : Fin 3) ≤ (if b then 2 else 1) ↔ false ≤ b
        cases b <;> decide
    rw [hcomap, map_principal] at heq
    have h0 : (0 : Fin 3) ∈ principal (e false) := heq ▸ mem_principal.mpr le_rfl
    have h10 : (1 : Fin 3) ≤ 0 := mem_principal.mp h0
    exact absurd h10 (by decide)

/-- **Sharpness of injectivity in `comap_map`**: there exist a finitely meet-dense nearlattice
homomorphism `e : NearlatticeHom (Fin 3) Bool` (`0 ↦ false`, `1 ↦ true`, `2 ↦ true`) that is not
injective and a filter `F : NearlatticeFilter (Fin 3)` (`⊥`) for which `(F.map e).comap e ≠ F`. -/
theorem exists_isFinitelyMeetDense_comap_map_ne :
    ∃ (e : NearlatticeHom (Fin 3) Bool) (F : NearlatticeFilter (Fin 3)),
      e.IsFinitelyMeetDense ∧ ¬ Function.Injective e ∧ (F.map e).comap e ≠ F := by
  let f : Fin 3 → Bool := fun i ↦ decide (1 ≤ i)
  have hf_mono : Monotone f := fun i j hij ↦ by
    dsimp only [f]
    by_cases h1 : (1 : Fin 3) ≤ i
    · rw [decide_eq_true h1, decide_eq_true (h1.trans hij)]
    · rw [decide_eq_false h1]
      exact Bool.false_le _
  let e : NearlatticeHom (Fin 3) Bool :=
    { toFun := f
      map_sup' := map_sup_of_monotone_linearOrder hf_mono
      map_top' := rfl
      map_isGLB' := fun {_ _ _} hm ↦ by
        rw [hm.unique isGLB_pair, map_inf_of_monotone_linearOrder hf_mono]
        exact isGLB_pair }
  refine ⟨e, ⊥, NearlatticeHom.IsFinitelyMeetDense.of_surjective ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro hinj
    have h12 : e 1 = e 2 := rfl
    exact absurd (hinj h12) (by decide)
  · intro heq
    rw [map_bot] at heq
    have h1 : (1 : Fin 3) ∈ (⊥ : NearlatticeFilter Bool).comap e := mem_comap.mpr (mem_bot.mpr rfl)
    rw [heq, mem_bot] at h1
    exact absurd h1 (by decide)

end NearlatticeFilter

end PaperLib
