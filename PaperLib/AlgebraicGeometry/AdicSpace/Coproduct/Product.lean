module

public import PaperLib.RingTheory.Huber.Prod
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair

/-!
# Product Decompositions of `Spv`, `cont`, and `spa`

This module establishes the clopen binary-product decompositions of valuation spectra `Spv`,
continuous valuation loci `cont`, adic spectra `spa`, and Huber pair products `S.prod T`.

## Main declarations

* `TauCeti.ValuationSpectrum.isEmbedding_comap_of_surjective`,
  `TauCeti.ValuationSpectrum.isEmbedding_comap_fst`,
  `TauCeti.ValuationSpectrum.isEmbedding_comap_snd`,
  `TauCeti.ValuationSpectrum.isOpenEmbedding_comap_fst`,
  `TauCeti.ValuationSpectrum.isOpenEmbedding_comap_snd`: open topological embeddings induced by
  surjective ring homomorphisms and product projections on `Spv`.
* `TauCeti.ValuationSpectrum.range_comap_fst`, `TauCeti.ValuationSpectrum.range_comap_snd`,
  `TauCeti.ValuationSpectrum.isClopen_basicOpen_fst_idem`,
  `TauCeti.ValuationSpectrum.isClopen_basicOpen_snd_idem`: clopen basic-open partition of
  `Spv (A × B)`.
* `TauCeti.ValuationSpectrum.prodHomeomorph`, `TauCeti.ValuationSpectrum.contProdHomeomorph`,
  `TauCeti.ValuationSpectrum.spaProdHomeomorph`, `TauCeti.ValuationSpectrum.spaPairProdHomeomorph`:
  canonical clopen disjoint-union homeomorphisms on `Spv`, `cont`, `spa`, and `Huber.Pair.prod`.
-/

public section

open TopologicalSpace Topology

private theorem isEmbedding_sumMap {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {f : X → Y} {g : Z → W}
    (hf : IsEmbedding f) (hg : IsEmbedding g) : IsEmbedding (Sum.map f g) := by
  have h : Sum.map f g = Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g) :=
    funext fun x ↦ by cases x <;> rfl
  rw [h]
  exact (IsEmbedding.inl.comp hf).sumElim (IsEmbedding.inr.comp hg)
    (Set.isCompl_range_inl_range_inr.disjoint.mono
      (isClosed_range_inl.closure_subset_iff.mpr (Set.range_comp_subset_range _ _))
      (Set.range_comp_subset_range _ _))
    (Set.isCompl_range_inl_range_inr.disjoint.mono
      (Set.range_comp_subset_range _ _)
      (isClosed_range_inr.closure_subset_iff.mpr (Set.range_comp_subset_range _ _)))

namespace TauCeti.ValuationSpectrum
section SpvProd
variable {A B : Type*} [CommRing A] [CommRing B]

/-- Pullback along any surjective ring homomorphism is a topological embedding on `Spv`. -/
theorem isEmbedding_comap_of_surjective {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Surjective φ) : IsEmbedding (comap φ) where
  eq_induced := by
    simp only [instTopologicalSpace_eq_generateFrom, induced_generateFrom_eq]
    congr 1; ext U
    refine ⟨?_, ?_⟩
    · rintro ⟨f', s', rfl⟩
      obtain ⟨f, rfl⟩ := hφ f'; obtain ⟨s, rfl⟩ := hφ s'
      exact ⟨_, ⟨f, s, rfl⟩, comap_preimage_basicOpen φ f s⟩
    · rintro ⟨_, ⟨f, s, rfl⟩, rfl⟩
      exact ⟨_, _, comap_preimage_basicOpen φ f s⟩
  injective := comap_injective hφ

/-- Pullback along the first projection `A × B →+* A` is a topological embedding on `Spv`. -/
theorem isEmbedding_comap_fst : IsEmbedding (comap (RingHom.fst A B)) :=
  isEmbedding_comap_of_surjective Prod.fst_surjective

/-- Pullback along the second projection `A × B →+* B` is a topological embedding on `Spv`. -/
theorem isEmbedding_comap_snd : IsEmbedding (comap (RingHom.snd A B)) :=
  isEmbedding_comap_of_surjective Prod.snd_surjective

private theorem range_comap_eq_basicOpen_of_idem {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Surjective φ) {e : R} (h1e : 1 - e ∈ RingHom.ker φ)
    (hmul : ∀ x ∈ RingHom.ker φ, e * x = 0) : Set.range (comap φ) = basicOpen e e := by
  rw [range_comap_of_surjective hφ, basicOpen_self]
  ext v; simp only [Set.mem_ofPred_eq, ← mem_supp_iff]
  refine ⟨fun h he ↦ (inferInstance : v.supp.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr
    ((add_sub_cancel e 1).symm ▸ v.supp.add_mem he (h h1e))), fun he x hx ↦
      ((inferInstance : v.supp.IsPrime).mem_or_mem
        (hmul x hx ▸ v.supp.zero_mem)).resolve_left he⟩

/-- The range of `comap (RingHom.fst A B)` in `Spv (A × B)` is `basicOpen (1, 0) (1, 0)`. -/
theorem range_comap_fst :
    Set.range (comap (RingHom.fst A B)) = basicOpen ((1 : A), (0 : B)) ((1 : A), (0 : B)) :=
  range_comap_eq_basicOpen_of_idem Prod.fst_surjective (by simp)
    fun x hx ↦ Prod.ext (by simpa [RingHom.mem_ker] using hx) (zero_mul _)

/-- The range of `comap (RingHom.snd A B)` in `Spv (A × B)` is `basicOpen (0, 1) (0, 1)`. -/
theorem range_comap_snd :
    Set.range (comap (RingHom.snd A B)) = basicOpen ((0 : A), (1 : B)) ((0 : A), (1 : B)) :=
  range_comap_eq_basicOpen_of_idem Prod.snd_surjective (by simp)
    fun x hx ↦ Prod.ext (zero_mul _) (by simpa [RingHom.mem_ker] using hx)

/-- Pullback along `RingHom.fst A B` is an open topological embedding into `Spv (A × B)`. -/
theorem isOpenEmbedding_comap_fst : IsOpenEmbedding (comap (RingHom.fst A B)) :=
  ⟨isEmbedding_comap_fst, range_comap_fst (A := A) (B := B) ▸ isOpen_basicOpen _ _⟩

/-- Pullback along `RingHom.snd A B` is an open topological embedding into `Spv (A × B)`. -/
theorem isOpenEmbedding_comap_snd : IsOpenEmbedding (comap (RingHom.snd A B)) :=
  ⟨isEmbedding_comap_snd, range_comap_snd (A := A) (B := B) ▸ isOpen_basicOpen _ _⟩

/-- The basic opens `Spv(A × B)((1, 0)/(1, 0))` and `Spv(A × B)((0, 1)/(0, 1))` are disjoint. -/
theorem disjoint_basicOpen_idem_prod :
    Disjoint (basicOpen ((1 : A), (0 : B)) ((1 : A), (0 : B)))
      (basicOpen ((0 : A), (1 : B)) ((0 : A), (1 : B))) := by
  rw [Set.disjoint_left, basicOpen_self, basicOpen_self]
  intro v h10 h01
  simp only [Set.mem_ofPred_eq, ← mem_supp_iff] at h10 h01
  have hmul : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) = 0 := by ext <;> simp
  exact ((inferInstance : v.supp.IsPrime).mem_or_mem (hmul ▸ v.supp.zero_mem)).elim h10 h01

/-- The basic opens `Spv(A × B)((1, 0)/(1, 0))` and `Spv(A × B)((0, 1)/(0, 1))` cover
`Spv (A × B)`. -/
theorem union_basicOpen_idem_prod :
    basicOpen ((1 : A), (0 : B)) ((1 : A), (0 : B)) ∪
      basicOpen ((0 : A), (1 : B)) ((0 : A), (1 : B)) = Set.univ := by
  rw [basicOpen_self, basicOpen_self]
  ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, ← mem_supp_iff]
  by_contra! h
  have hsum : (1 : A × B) = (1, 0) + (0, 1) := by ext <;> simp
  exact (inferInstance : v.supp.IsPrime).ne_top
    ((Ideal.eq_top_iff_one _).mpr (hsum ▸ v.supp.add_mem h.1 h.2))

/-- The basic open `Spv(A × B)((1, 0)/(1, 0))` is clopen in `Spv (A × B)`. -/
theorem isClopen_basicOpen_fst_idem :
    IsClopen (basicOpen ((1 : A), (0 : B)) ((1 : A), (0 : B))) :=
  isClopen_of_disjoint_cover_open union_basicOpen_idem_prod.ge
    (isOpen_basicOpen _ _) (isOpen_basicOpen _ _) disjoint_basicOpen_idem_prod

/-- The basic open `Spv(A × B)((0, 1)/(0, 1))` is clopen in `Spv (A × B)`. -/
theorem isClopen_basicOpen_snd_idem :
    IsClopen (basicOpen ((0 : A), (1 : B)) ((0 : A), (1 : B))) :=
  isClopen_of_disjoint_cover_open (Set.union_comm _ _ ▸ union_basicOpen_idem_prod).ge
    (isOpen_basicOpen _ _) (isOpen_basicOpen _ _) disjoint_basicOpen_idem_prod.symm

variable (A B) in
/-- Canonical homeomorphism `Spv (A × B) ≃ₜ Spv A ⊕ Spv B`. -/
noncomputable def prodHomeomorph : Spv (A × B) ≃ₜ Spv A ⊕ Spv B :=
  ((isOpenEmbedding_comap_fst.sumElim isOpenEmbedding_comap_snd
    (Sum.elim_injective.mpr ⟨isEmbedding_comap_fst.injective, isEmbedding_comap_snd.injective,
      fun w₁ w₂ h ↦ Set.disjoint_left.mp disjoint_basicOpen_idem_prod
        (range_comap_fst (A := A) (B := B) ▸ Set.mem_range_self w₁)
        (range_comap_snd (A := A) (B := B) ▸ (h ▸ Set.mem_range_self w₂))⟩)
  ).toHomeomorphOfSurjective fun v ↦ by
    have hv : v ∈ Set.univ := Set.mem_univ v
    rw [← union_basicOpen_idem_prod, ← range_comap_fst, ← range_comap_snd] at hv
    exact hv.elim (fun ⟨w, hw⟩ ↦ ⟨.inl w, hw⟩) (fun ⟨w, hw⟩ ↦ ⟨.inr w, hw⟩)).symm

@[simp, grind =] theorem prodHomeomorph_symm_inl (w : Spv A) :
    (prodHomeomorph A B).symm (.inl w) = comap (RingHom.fst A B) w := (rfl)

@[simp, grind =] theorem prodHomeomorph_symm_inr (w : Spv B) :
    (prodHomeomorph A B).symm (.inr w) = comap (RingHom.snd A B) w := (rfl)

@[simp, grind =] theorem prodHomeomorph_comap_fst (w : Spv A) :
    prodHomeomorph A B (comap (RingHom.fst A B) w) = .inl w :=
  (prodHomeomorph A B).apply_symm_apply (.inl w)

@[simp, grind =] theorem prodHomeomorph_comap_snd (w : Spv B) :
    prodHomeomorph A B (comap (RingHom.snd A B) w) = .inr w :=
  (prodHomeomorph A B).apply_symm_apply (.inr w)

private noncomputable def restrictProdHomeomorph {P : Set (Spv (A × B))}
    {PA : Set (Spv A)} {PB : Set (Spv B)}
    (hfst : ∀ w, comap (RingHom.fst A B) w ∈ P ↔ w ∈ PA)
    (hsnd : ∀ w, comap (RingHom.snd A B) w ∈ P ↔ w ∈ PB) : ↥P ≃ₜ ↥PA ⊕ ↥PB :=
  ((IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.mp (by
      have hcomp : Subtype.val ∘
          (Sum.elim (fun w : ↥PA ↦ (⟨comap (RingHom.fst A B) w.1, (hfst w.1).mpr w.2⟩ : ↥P))
            (fun w : ↥PB ↦ (⟨comap (RingHom.snd A B) w.1, (hsnd w.1).mpr w.2⟩ : ↥P))) =
          (prodHomeomorph A B).symm ∘ Sum.map Subtype.val Subtype.val := by
        funext x; rcases x with w | w <;> rfl
      rw [hcomp]
      exact (prodHomeomorph A B).symm.isEmbedding.comp
        (isEmbedding_sumMap .subtypeVal .subtypeVal))).toHomeomorphOfSurjective
    fun ⟨v, hv⟩ ↦ by
      obtain ⟨w | w, hw⟩ := (prodHomeomorph A B).symm.surjective v
      · rw [prodHomeomorph_symm_inl] at hw; subst hw
        exact ⟨.inl ⟨w, (hfst w).mp hv⟩, rfl⟩
      · rw [prodHomeomorph_symm_inr] at hw; subst hw
        exact ⟨.inr ⟨w, (hsnd w).mp hv⟩, rfl⟩).symm
end SpvProd

section ContSpaProd
variable {A B : Type*} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

/-- Pullback along `RingHom.fst A B` preserves and reflects continuity of valuations. -/
@[grind =] theorem comap_fst_mem_cont_iff (w : ValuationSpectrum A) :
    comap (RingHom.fst A B) w ∈ cont (A × B) ↔ w ∈ cont A := by
  refine ⟨fun hw ↦ ?_,
    fun hw ↦ (mem_cont_iff _).mpr (((mem_cont_iff w).mp hw).comap continuous_fst)⟩
  rw [mem_cont_iff, isContinuous_def, Valuation.isContinuous_def] at hw ⊢
  intro b
  convert (hw (b, 0)).preimage (continuous_id.prodMk (continuous_const (y := (0 : B)))) using 1
  ext a; simp [valuation_lt_iff]

/-- Pullback along `RingHom.snd A B` preserves and reflects continuity of valuations. -/
@[grind =] theorem comap_snd_mem_cont_iff (w : ValuationSpectrum B) :
    comap (RingHom.snd A B) w ∈ cont (A × B) ↔ w ∈ cont B := by
  refine ⟨fun hw ↦ ?_,
    fun hw ↦ (mem_cont_iff _).mpr (((mem_cont_iff w).mp hw).comap continuous_snd)⟩
  rw [mem_cont_iff, isContinuous_def, Valuation.isContinuous_def] at hw ⊢
  intro b
  convert (hw (0, b)).preimage ((continuous_const (y := (0 : A))).prodMk continuous_id) using 1
  ext y; simp [valuation_lt_iff]

variable (A B) in
/-- Canonical homeomorphism `cont (A × B) ≃ₜ cont A ⊕ cont B` restricting `prodHomeomorph A B`. -/
noncomputable def contProdHomeomorph : ↥(cont (A × B)) ≃ₜ ↥(cont A) ⊕ ↥(cont B) :=
  restrictProdHomeomorph comap_fst_mem_cont_iff comap_snd_mem_cont_iff

@[simp, grind =] theorem contProdHomeomorph_symm_inl_coe (w : ↥(cont A)) :
    (((contProdHomeomorph A B).symm (.inl w) : ↥(cont (A × B))) : Spv (A × B)) =
      comap (RingHom.fst A B) w.1 := (rfl)

@[simp, grind =] theorem contProdHomeomorph_symm_inr_coe (w : ↥(cont B)) :
    (((contProdHomeomorph A B).symm (.inr w) : ↥(cont (A × B))) : Spv (A × B)) =
      comap (RingHom.snd A B) w.1 := (rfl)

@[simp, grind =] theorem contProdHomeomorph_comap_fst (w : ↥(cont A)) :
    contProdHomeomorph A B ⟨comap (RingHom.fst A B) w.1, (comap_fst_mem_cont_iff w.1).mpr w.2⟩ =
      .inl w := (contProdHomeomorph A B).apply_symm_apply (.inl w)

@[simp, grind =] theorem contProdHomeomorph_comap_snd (w : ↥(cont B)) :
    contProdHomeomorph A B ⟨comap (RingHom.snd A B) w.1, (comap_snd_mem_cont_iff w.1).mpr w.2⟩ =
      .inr w := (contProdHomeomorph A B).apply_symm_apply (.inr w)

section SpaProd
variable (Aplus : Subring A) (Bplus : Subring B)

/-- Pullback along `RingHom.fst A B` preserves and reflects membership in
`spa (Aplus.prod Bplus)`. -/
@[grind =] theorem comap_fst_mem_spa_prod_iff (w : ValuationSpectrum A) :
    comap (RingHom.fst A B) w ∈ spa (Aplus.prod Bplus) ↔ w ∈ spa Aplus := by
  simp only [mem_spa_iff, ← mem_cont_iff, comap_fst_mem_cont_iff, Subring.mem_prod,
    comap_vle, RingHom.coe_fst, Prod.fst_one]
  exact and_congr_right fun _ ↦
    ⟨fun h a ha ↦ h (a, 0) ⟨ha, Bplus.zero_mem⟩, fun h p hp ↦ h p.1 hp.1⟩

/-- Pullback along `RingHom.snd A B` preserves and reflects membership in
`spa (Aplus.prod Bplus)`. -/
@[grind =] theorem comap_snd_mem_spa_prod_iff (w : ValuationSpectrum B) :
    comap (RingHom.snd A B) w ∈ spa (Aplus.prod Bplus) ↔ w ∈ spa Bplus := by
  simp only [mem_spa_iff, ← mem_cont_iff, comap_snd_mem_cont_iff, Subring.mem_prod,
    comap_vle, RingHom.coe_snd, Prod.snd_one]
  exact and_congr_right fun _ ↦
    ⟨fun h b hb ↦ h (0, b) ⟨Aplus.zero_mem, hb⟩, fun h p hp ↦ h p.2 hp.2⟩

/-- Canonical homeomorphism `spa (Aplus.prod Bplus) ≃ₜ spa Aplus ⊕ spa Bplus`. -/
noncomputable def spaProdHomeomorph :
    ↥(spa (Aplus.prod Bplus)) ≃ₜ ↥(spa Aplus) ⊕ ↥(spa Bplus) :=
  restrictProdHomeomorph (comap_fst_mem_spa_prod_iff Aplus Bplus)
    (comap_snd_mem_spa_prod_iff Aplus Bplus)

@[simp, grind =] theorem spaProdHomeomorph_symm_inl (w : ↥(spa Aplus)) :
    (spaProdHomeomorph Aplus Bplus).symm (.inl w) =
      spaComap (RingHom.fst A B) continuous_fst (Aplus.prod Bplus) Aplus
        (fun _ ha ↦ (Subring.mem_prod.mp ha).1) w :=
  Subtype.ext (spaComap_val (RingHom.fst A B) continuous_fst (Aplus.prod Bplus) Aplus _ w).symm

@[simp, grind =] theorem spaProdHomeomorph_symm_inr (w : ↥(spa Bplus)) :
    (spaProdHomeomorph Aplus Bplus).symm (.inr w) =
      spaComap (RingHom.snd A B) continuous_snd (Aplus.prod Bplus) Bplus
        (fun _ hb ↦ (Subring.mem_prod.mp hb).2) w :=
  Subtype.ext (spaComap_val (RingHom.snd A B) continuous_snd (Aplus.prod Bplus) Bplus _ w).symm

@[simp, grind =] theorem spaProdHomeomorph_spaComap_fst (w : ↥(spa Aplus)) :
    spaProdHomeomorph Aplus Bplus (spaComap (RingHom.fst A B) continuous_fst (Aplus.prod Bplus)
      Aplus (fun _ ha ↦ (Subring.mem_prod.mp ha).1) w) = .inl w := by
  rw [← spaProdHomeomorph_symm_inl, Homeomorph.apply_symm_apply]

@[simp, grind =] theorem spaProdHomeomorph_spaComap_snd (w : ↥(spa Bplus)) :
    spaProdHomeomorph Aplus Bplus (spaComap (RingHom.snd A B) continuous_snd (Aplus.prod Bplus)
      Bplus (fun _ hb ↦ (Subring.mem_prod.mp hb).2) w) = .inr w := by
  rw [← spaProdHomeomorph_symm_inr, Homeomorph.apply_symm_apply]
end SpaProd

section PairProd
variable [IsTopologicalRing A] [Huber.IsHuberRing A] [IsTopologicalRing B] [Huber.IsHuberRing B]
  (S : Huber.Pair A) (T : Huber.Pair B)

/-- Specialization of `spaProdHomeomorph` to the binary product `S.prod T` of Huber pairs. -/
noncomputable def spaPairProdHomeomorph :
    ↥(spa (S.prod T).plus) ≃ₜ ↥(spa S.plus) ⊕ ↥(spa T.plus) :=
  spaProdHomeomorph S.plus T.plus

/-- Left summand of `(spaPairProdHomeomorph S T).symm` is `(Huber.Pair.Hom.fst S T).spaComap`. -/
@[grind =] theorem spaPairProdHomeomorph_symm_inl (w : ↥(spa S.plus)) :
    (spaPairProdHomeomorph S T).symm (.inl w) = (Huber.Pair.Hom.fst S T).spaComap w := by
  rw [Huber.Pair.Hom.spaComap_def]; exact spaProdHomeomorph_symm_inl S.plus T.plus w

/-- Right summand of `(spaPairProdHomeomorph S T).symm` is `(Huber.Pair.Hom.snd S T).spaComap`. -/
@[grind =] theorem spaPairProdHomeomorph_symm_inr (w : ↥(spa T.plus)) :
    (spaPairProdHomeomorph S T).symm (.inr w) = (Huber.Pair.Hom.snd S T).spaComap w := by
  rw [Huber.Pair.Hom.spaComap_def]; exact spaProdHomeomorph_symm_inr S.plus T.plus w

/-- `spaPairProdHomeomorph S T` maps `(Huber.Pair.Hom.fst S T).spaComap w` to `Sum.inl w`. -/
@[grind =] theorem spaPairProdHomeomorph_spaComap_fst (w : ↥(spa S.plus)) :
    spaPairProdHomeomorph S T ((Huber.Pair.Hom.fst S T).spaComap w) = .inl w := by
  rw [← spaPairProdHomeomorph_symm_inl, Homeomorph.apply_symm_apply]

/-- `spaPairProdHomeomorph S T` maps `(Huber.Pair.Hom.snd S T).spaComap w` to `Sum.inr w`. -/
@[grind =] theorem spaPairProdHomeomorph_spaComap_snd (w : ↥(spa T.plus)) :
    spaPairProdHomeomorph S T ((Huber.Pair.Hom.snd S T).spaComap w) = .inr w := by
  rw [← spaPairProdHomeomorph_symm_inr, Homeomorph.apply_symm_apply]
end PairProd
end ContSpaProd
end TauCeti.ValuationSpectrum
end
