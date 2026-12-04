module

public import PaperLib.Order.DistributiveLattice.PriestleyDuality.Basic
public import Mathlib.Order.Category.BddDistLat

/-!
# Categorical Priestley Duality Between `BddDistLatᵒᵖ` and `PaperLib.Order.PriestleySpaceCat`

This module lifts point-set and algebraic Priestley duality from
`PaperLib.Order.DistributiveLattice.PriestleyDuality.Basic` to the concrete category
`PaperLib.Order.PriestleySpaceCat.{u}` of compact partially ordered Priestley spaces and continuous
monotone maps (`ContinuousOrderHom`), proves arrow and epi–mono / order-embedding morphism
dualities, establishes the categorical equivalence
`PaperLib.BddDistLat.priestleyDualityEquivalence :`
`BddDistLat.{u}ᵒᵖ ≌ PaperLib.Order.PriestleySpaceCat.{u}`,
and gives concrete nontrivial witnesses on `Fin 3`, `Bool`, and non-isomorphic continuous monotone
bijections. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Order.PriestleySpaceCat`, `PaperLib.Order.PriestleySpaceCat.of`,
  `PaperLib.Order.PriestleySpaceCat.Hom`, `PaperLib.Order.PriestleySpaceCat.ofHom`,
  `PaperLib.Order.PriestleySpaceCat.isoOfHomeomorph`,
  `PaperLib.Order.PriestleySpaceCat.isoOfContinuousBijective`: concrete category of compact
  Priestley spaces and continuous monotone maps.
- `PaperLib.PriestleySpace.evalContinuousOrderHom`,
  `PaperLib.PriestleySpace.evalSymmContinuousOrderHom`,
  `PaperLib.ContinuousOrderHom.comapEquiv`: continuous monotone point-evaluation morphisms and
  contravariant arrow duality bijection.
- `PaperLib.BddDistLat.priestleySpecFunctor`,
  `PaperLib.Order.PriestleySpaceCat.clopenUpperSetFunctor`,
  `PaperLib.BddDistLat.priestleyDualityUnitIso`,
  `PaperLib.BddDistLat.priestleyDualityCounitIso`,
  `PaperLib.BddDistLat.priestleyDualityEquivalence`: contravariant Priestley duality functors,
  natural isomorphisms, and categorical equivalence
  `BddDistLat.{u}ᵒᵖ ≌ PaperLib.Order.PriestleySpaceCat.{u}`.

## Main results

- `PaperLib.Order.PriestleySpaceCat.isIso_iff_bijective_and_map_le_iff`: characterization of
  categorical isomorphisms in `PaperLib.Order.PriestleySpaceCat` as bijective order-embeddings.
- `PaperLib.PriestleySpace.comap_comapClopenUpperSet_evalSpectrum`,
  `PaperLib.Order.PriestleySpectrum.surjective_comap_iff_injective`,
  `PaperLib.ContinuousOrderHom.injective_comapClopenUpperSet_iff_surjective`,
  `PaperLib.ContinuousOrderHom.surjective_comapClopenUpperSet_iff_map_le_iff`,
  `PaperLib.Order.PriestleySpectrum.map_le_iff_comap_iff_surjective`: arrow and epi–mono /
  order-embedding morphism dualities.
- `PaperLib.BddDistLat.instIsEquivalencePriestleySpecFunctor`,
  `PaperLib.Order.PriestleySpaceCat.instIsEquivalenceClopenUpperSetFunctor`: equivalence instances
  for the contravariant Priestley duality functors.
- `PaperLib.BddDistLat.priestleyDualityUnitIso_fin3_nontrivial`,
  `PaperLib.BddDistLat.priestleyDualityCounitIso_bool_nontrivial`,
  `PaperLib.BddDistLat.priestleyDuality_fin3_direct`,
  `PaperLib.Order.PriestleySpaceCat.exists_bijective_hom_not_isIso`: concrete nontrivial
  witnesses on `Fin 3` and `Bool`, and a continuous monotone bijection failing `IsIso`.

## References

- [H. A. Priestley, *Ordered topological spaces and the representation of distributive lattices*]
  (1972), Proc. London Math. Soc. (3) **24**(3), 507–530, doi:10.1112/plms/s3-24.3.507.
- [W. H. Cornish, *On H. Priestley's dual of the category of bounded distributive lattices*]
  (1975), Mat. Vesnik **12**(27), 329–332.
- [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Second edition, Cambridge University Press, doi:10.1017/CBO9780511809088, ISBN 0-521-78451-4,
  MR1902334.
- [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications,
  ISBN 0-486-80903-X, Zbl 1348.18001.

## Tags

Priestley duality, Priestley space, distributive lattice, equivalence of categories, Stone duality
-/

public section

open CategoryTheory Opposite PaperLib.Order

universe u

namespace PaperLib

/-! ### Arrow duality and epi–mono / order-embedding characterizations -/

section ArrowDuality

namespace PriestleySpace

section EvalMaps

variable {X : Type*} [Preorder X] [TopologicalSpace X]

variable (X) in
/-- Forward point-evaluation map `X →Co PriestleySpectrum (_root_.ClopenUpperSet X)` as a
`ContinuousOrderHom`. -/
@[expose] def evalContinuousOrderHom : X →Co PriestleySpectrum (_root_.ClopenUpperSet X) where
  toFun := evalSpectrum
  monotone' := monotone_evalSpectrum
  continuous_toFun := continuous_evalSpectrum

/-- Pointwise evaluation of `PaperLib.PriestleySpace.evalContinuousOrderHom X` equals
`evalSpectrum`. -/
@[simp, grind =] lemma evalContinuousOrderHom_apply (x : X) :
    evalContinuousOrderHom X x = evalSpectrum x := rfl

end EvalMaps

section EvalSymm

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
  [_root_.PriestleySpace X]

variable (X) in
/-- Inverse point-evaluation map `PriestleySpectrum (_root_.ClopenUpperSet X) →Co X` as a
`ContinuousOrderHom`. -/
@[expose] noncomputable def evalSymmContinuousOrderHom :
    PriestleySpectrum (_root_.ClopenUpperSet X) →Co X where
  toFun := (evalOrderIso X).symm
  monotone' := (evalOrderIso X).symm.monotone
  continuous_toFun := (evalHomeomorph X).symm.continuous

/-- Pointwise evaluation of `PaperLib.PriestleySpace.evalSymmContinuousOrderHom X`. -/
@[simp, grind =] lemma evalSymmContinuousOrderHom_apply
    (P : PriestleySpectrum (_root_.ClopenUpperSet X)) :
    evalSymmContinuousOrderHom X P = (evalOrderIso X).symm P := rfl

/-- Left inverse identity `evalSymmContinuousOrderHom X ∘ evalContinuousOrderHom X = id`. -/
@[simp, grind =] lemma evalSymmContinuousOrderHom_comp_evalContinuousOrderHom :
    (evalSymmContinuousOrderHom X).comp (evalContinuousOrderHom X) =
      _root_.ContinuousOrderHom.id X :=
  _root_.ContinuousOrderHom.ext fun x ↦ (evalOrderIso X).symm_apply_apply x

/-- Right inverse identity `evalContinuousOrderHom X ∘ evalSymmContinuousOrderHom X = id`. -/
@[simp, grind =] lemma evalContinuousOrderHom_comp_evalSymmContinuousOrderHom :
    (evalContinuousOrderHom X).comp (evalSymmContinuousOrderHom X) =
      _root_.ContinuousOrderHom.id (PriestleySpectrum (_root_.ClopenUpperSet X)) :=
  _root_.ContinuousOrderHom.ext fun P ↦ (evalOrderIso X).apply_symm_apply P

end EvalSymm

/-- Naturality of point evaluation `PaperLib.PriestleySpace.evalSpectrum` with respect to
`PaperLib.Order.PriestleySpectrum.comap` and
`PaperLib.ContinuousOrderHom.comapClopenUpperSet`. -/
@[simp, grind =] theorem comap_comapClopenUpperSet_evalSpectrum {X Y : Type*}
    [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]
    (f : X →Co Y) (x : X) :
    PriestleySpectrum.comap (ContinuousOrderHom.comapClopenUpperSet f) (evalSpectrum x) =
      evalSpectrum (f x) :=
  PriestleySpectrum.ext fun _ ↦ Iff.rfl

end PriestleySpace

section ComapEquiv

variable (X Y : Type*) [Preorder X] [TopologicalSpace X]
  [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [_root_.PriestleySpace Y]

/-- Contravariant arrow duality bijection between continuous monotone maps `X →Co Y` and bounded
lattice homomorphisms
`BoundedLatticeHom (_root_.ClopenUpperSet Y) (_root_.ClopenUpperSet X)`. -/
@[expose] noncomputable def ContinuousOrderHom.comapEquiv :
    (X →Co Y) ≃ BoundedLatticeHom (_root_.ClopenUpperSet Y) (_root_.ClopenUpperSet X) where
  toFun := ContinuousOrderHom.comapClopenUpperSet
  invFun ψ := (PriestleySpace.evalSymmContinuousOrderHom Y).comp
    ((PriestleySpectrum.comap ψ).comp (PriestleySpace.evalContinuousOrderHom X))
  left_inv f := _root_.ContinuousOrderHom.ext fun x ↦ by
    apply PriestleySpace.evalSpectrum_injective
    change PriestleySpace.evalSpectrum ((PriestleySpace.evalOrderIso Y).symm
      (PriestleySpectrum.comap (ContinuousOrderHom.comapClopenUpperSet f)
        (PriestleySpace.evalSpectrum x))) = _
    rw [PriestleySpace.comap_comapClopenUpperSet_evalSpectrum,
      ← PriestleySpace.evalOrderIso_apply, (PriestleySpace.evalOrderIso Y).apply_symm_apply]
  right_inv ψ := BoundedLatticeHom.ext fun U ↦ SetLike.ext fun x ↦ by
    change (PriestleySpace.evalOrderIso Y).symm
      (PriestleySpectrum.comap ψ (PriestleySpace.evalSpectrum x)) ∈ U ↔ x ∈ ψ U
    rw [PriestleySpace.mem_evalOrderIso_symm_iff, PriestleySpectrum.mem_comap,
      PriestleySpace.mem_evalSpectrum_iff]

/-- Definitional unfolding of `PaperLib.ContinuousOrderHom.comapEquiv`. -/
lemma ContinuousOrderHom.comapEquiv_def :
    (ContinuousOrderHom.comapEquiv X Y : (X →Co Y) → _) =
      ContinuousOrderHom.comapClopenUpperSet := rfl

variable {X Y}

/-- Forward evaluation of `PaperLib.ContinuousOrderHom.comapEquiv`. -/
@[simp, grind =] lemma ContinuousOrderHom.comapEquiv_apply (f : X →Co Y) :
    ContinuousOrderHom.comapEquiv X Y f = ContinuousOrderHom.comapClopenUpperSet f := rfl

/-- Pointwise evaluation of `(PaperLib.ContinuousOrderHom.comapEquiv X Y).symm`. -/
@[simp, grind =] lemma ContinuousOrderHom.comapEquiv_symm_apply
    (ψ : BoundedLatticeHom (_root_.ClopenUpperSet Y) (_root_.ClopenUpperSet X)) (x : X) :
    (ContinuousOrderHom.comapEquiv X Y).symm ψ x =
      (PriestleySpace.evalOrderIso Y).symm
        (PriestleySpectrum.comap ψ (PriestleySpace.evalSpectrum x)) := rfl

end ComapEquiv

namespace Order

namespace PriestleySpectrum

/-- Unconditional surjective–injective Priestley morphism duality:
`PaperLib.Order.PriestleySpectrum.comap h` is surjective if and only if `h : D → E` is
injective. -/
theorem surjective_comap_iff_injective {D E : Type*} [DistribLattice D] [BoundedOrder D]
    [DistribLattice E] [BoundedOrder E] (h : BoundedLatticeHom D E) :
    Function.Surjective (comap h) ↔ Function.Injective h := by
  refine ⟨fun hsurj a₁ a₂ ha ↦ ?_, fun hinj P ↦ ?_⟩
  · have hall : ∀ P : _root_.Order.PFilter D, P.IsPrime → (a₁ ∈ P ↔ a₂ ∈ P) := fun P hP ↦ by
      obtain ⟨Q, hQ⟩ := hsurj ⟨P, hP⟩
      have h1 : a₁ ∈ (⟨P, hP⟩ : PriestleySpectrum D) ↔ h a₁ ∈ Q := by rw [← hQ, mem_comap]
      have h2 : a₂ ∈ (⟨P, hP⟩ : PriestleySpectrum D) ↔ h a₂ ∈ Q := by rw [← hQ, mem_comap]
      exact h1.trans ((by rw [ha] : h a₁ ∈ Q ↔ h a₂ ∈ Q).trans h2.symm)
    exact le_antisymm
      (_root_.Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ↦ (hall P hP).mp)
      (_root_.Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ↦ (hall P hP).mpr)
  · let F₀ : _root_.Order.PFilter E := _root_.Order.IsPFilter.toPFilter <|
      _root_.Order.IsPFilter.of_def (F := {e : E | ∃ a ∈ P, h a ≤ e})
        ⟨⊤, ⊤, P.top_mem, le_top⟩
        (fun e₁ ⟨a₁, ha₁, hle₁⟩ e₂ ⟨a₂, ha₂, hle₂⟩ ↦
          ⟨e₁ ⊓ e₂, ⟨a₁ ⊓ a₂, P.inf_mem_iff.mpr ⟨ha₁, ha₂⟩,
            (map_inf h a₁ a₂).le.trans (inf_le_inf hle₁ hle₂)⟩, inf_le_left, inf_le_right⟩)
        (fun hle ⟨a, ha, hle₁⟩ ↦ ⟨a, ha, hle₁.trans hle⟩)
    let I₀ : _root_.Order.Ideal E :=
      { carrier := {e : E | ∃ b : D, b ∉ P ∧ e ≤ h b}
        lower' := fun _ _ hle ⟨b, hbP, hle₁⟩ ↦ ⟨b, hbP, hle.trans hle₁⟩
        nonempty' := ⟨⊥, ⊥, P.bot_notMem, bot_le⟩
        directed' := fun e₁ ⟨b₁, hb₁, hle₁⟩ e₂ ⟨b₂, hb₂, hle₂⟩ ↦
          ⟨e₁ ⊔ e₂, ⟨b₁ ⊔ b₂, fun hsup ↦ (P.sup_mem_iff.mp hsup).elim hb₁ hb₂,
            (sup_le_sup hle₁ hle₂).trans (map_sup h b₁ b₂).ge⟩, le_sup_left, le_sup_right⟩ }
    have hdisj : Disjoint (F₀ : Set E) (I₀ : Set E) := by
      rw [Set.disjoint_left]
      rintro e ⟨a, haP, hae⟩ ⟨b, hbP, heb⟩
      have hab : h (a ⊓ b) = h a := by
        rw [map_inf, inf_eq_left]
        exact hae.trans heb
      have hab_eq : a ⊓ b = a := hinj hab
      exact hbP (P.mem_of_le (hab_eq ▸ inf_le_right) haP)
    obtain ⟨Q₀, hQ₀, hFQ, hQI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    refine ⟨⟨Q₀, hQ₀⟩, ext fun a ↦ ⟨fun haQ ↦ ?_, fun haP ↦ hFQ ⟨a, haP, le_rfl⟩⟩⟩
    by_contra haP
    exact Set.disjoint_left.mp hQI haQ ⟨a, haP, le_rfl⟩

end PriestleySpectrum

end Order

namespace ContinuousOrderHom

private lemma exists_clopen_sep_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {P : Set Y → Prop}
    (hP_biInter : ∀ (s : Finset K₂) (D : K₂ → Set Y), (∀ i ∈ s, P (D i)) → P (⋂ i ∈ s, D i))
    (hP_biUnion : ∀ (s : Finset K₁) (D : K₁ → Set Y), (∀ i ∈ s, P (D i)) → P (⋃ i ∈ s, D i))
    (hsep : ∀ x ∈ K₁, ∀ y ∈ K₂, ∃ D : Set Y, P D ∧ IsClopen D ∧ f x ∈ D ∧ f y ∉ D) :
    ∃ V : Set Y, P V ∧ IsClopen V ∧ (∀ x ∈ K₁, f x ∈ V) ∧ (∀ y ∈ K₂, f y ∉ V) := by
  have hpt : ∀ x : K₁, ∃ C : Set Y, P C ∧ IsClopen C ∧ f x.1 ∈ C ∧ ∀ y ∈ K₂, f y ∉ C := fun x ↦ by
    choose D hDP hDcl hfxD hfyD using fun y : K₂ ↦ hsep x.1 x.2 y.1 y.2
    obtain ⟨s, hs⟩ := hK₂.elim_finite_subcover (fun y : K₂ ↦ (f ⁻¹' D y)ᶜ)
      (fun y ↦ (hDcl y).compl.isOpen.preimage hf)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hfyD ⟨y, hy⟩⟩)
    refine ⟨⋂ y ∈ s, D y, hP_biInter s D fun y _ ↦ hDP y, isClopen_biInter_finset fun y _ ↦ hDcl y,
      Set.mem_iInter₂.mpr fun y _ ↦ hfxD y, fun y hy hmem ↦ ?_⟩
    obtain ⟨z, hzs, hfz⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact hfz (Set.mem_iInter₂.mp hmem z hzs)
  choose C hCP hCcl hfxC hfyC using hpt
  obtain ⟨t, ht⟩ := hK₁.elim_finite_subcover (fun x : K₁ ↦ f ⁻¹' C x)
    (fun x ↦ (hCcl x).isOpen.preimage hf) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hfxC ⟨x, hx⟩⟩)
  refine ⟨⋃ x ∈ t, C x, hP_biUnion t C fun x _ ↦ hCP x, isClopen_biUnion_finset fun x _ ↦ hCcl x,
    fun x hx ↦ ?_, fun y hy hmem ↦ ?_⟩
  · obtain ⟨u, hut, hxu⟩ := Set.mem_iUnion₂.mp (ht hx); exact Set.mem_iUnion₂.mpr ⟨u, hut, hxu⟩
  · obtain ⟨u, -, hyu⟩ := Set.mem_iUnion₂.mp hmem; exact hfyC u y hy hyu

section EpiMono

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
  [_root_.PriestleySpace X] [PartialOrder Y] [TopologicalSpace Y] [_root_.PriestleySpace Y]

omit [_root_.PriestleySpace X] in
/-- Contravariant injective–surjective duality for continuous monotone maps between compact
Priestley spaces: `comapClopenUpperSet f` is injective iff `f` is surjective. -/
theorem injective_comapClopenUpperSet_iff_surjective (f : X →Co Y) :
    Function.Injective (comapClopenUpperSet f) ↔ Function.Surjective f := by
  refine ⟨fun hinj y ↦ ?_, fun hsurj _ _ h ↦ SetLike.ext fun y ↦ ?_⟩
  · by_contra hy
    let K : Set X := f ⁻¹' Set.Iic y
    have hKcl : IsClosed K := (_root_.PriestleySpace.isClosed_Iic y).preimage f.continuous_toFun
    have hsepV : ∀ x : K, ∃ V : _root_.ClopenUpperSet Y, y ∈ V ∧ f x.1 ∉ V := fun x ↦ by
      have hnotle : ¬ y ≤ f x.1 := fun hle ↦ hy ⟨x.1, le_antisymm x.2 hle⟩
      obtain ⟨s, hscl, hsup, hys, hfxs⟩ := exists_isClopen_upper_of_not_le hnotle
      exact ⟨_root_.ClopenUpperSet.ofIsClopen s hscl hsup, hys, hfxs⟩
    choose V hyV hfxV using hsepV
    obtain ⟨s, hs⟩ := hKcl.isCompact.elim_finite_subcover
      (fun x : K ↦ (f ⁻¹' (V x : Set Y))ᶜ)
      (fun x ↦ (V x).isClopen.compl.isOpen.preimage f.continuous_toFun)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hfxV ⟨x, hx⟩⟩)
    classical
    let V₀ : _root_.ClopenUpperSet Y := s.inf V
    have hyV₀ : y ∈ V₀ := _root_.ClopenUpperSet.mem_finsetInf_iff.mpr fun x _ ↦ hyV x
    have hnot_le_of_V₀ : ∀ x : X, f x ∈ V₀ → ¬ f x ≤ y := fun x hxV₀ hle ↦ by
      obtain ⟨z, hzs, hfz⟩ := Set.mem_iUnion₂.mp (hs hle)
      exact hfz (_root_.ClopenUpperSet.mem_finsetInf_iff.mp hxV₀ z hzs)
    let L : Set X := f ⁻¹' (V₀ : Set Y)
    have hLcl : IsClosed L := V₀.isClopen.isClosed.preimage f.continuous_toFun
    have hsepU : ∀ x : L, ∃ U : _root_.ClopenUpperSet Y, f x.1 ∈ U ∧ y ∉ U := fun x ↦ by
      obtain ⟨u, hucl, huup, hfxu, hyu⟩ := exists_isClopen_upper_of_not_le (hnot_le_of_V₀ x.1 x.2)
      exact ⟨_root_.ClopenUpperSet.ofIsClopen u hucl huup, hfxu, hyu⟩
    choose U hfxU hyU using hsepU
    obtain ⟨t, ht⟩ := hLcl.isCompact.elim_finite_subcover
      (fun x : L ↦ f ⁻¹' (U x : Set Y))
      (fun x ↦ (U x).isClopen.isOpen.preimage f.continuous_toFun)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hfxU ⟨x, hx⟩⟩)
    let U₀ : _root_.ClopenUpperSet Y := t.sup U
    have hyU₀ : y ∉ U₀ := fun hmem ↦ by
      obtain ⟨z, -, hzy⟩ := _root_.ClopenUpperSet.mem_finsetSup_iff.mp hmem
      exact hyU z hzy
    have hVUeq : comapClopenUpperSet f (V₀ ⊓ U₀) = comapClopenUpperSet f V₀ := by
      refine SetLike.ext fun x ↦ ?_
      simp only [mem_comapClopenUpperSet_iff, _root_.ClopenUpperSet.mem_inf_iff,
        and_iff_left_iff_imp]
      intro hxV₀
      obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht hxV₀)
      exact _root_.ClopenUpperSet.mem_finsetSup_iff.mpr ⟨z, hzt, hxz⟩
    have hVinf : V₀ ⊓ U₀ = V₀ := hinj hVUeq
    have hyinf : y ∈ V₀ ⊓ U₀ := by rw [hVinf]; exact hyV₀
    exact hyU₀ (_root_.ClopenUpperSet.mem_inf_iff.mp hyinf).2
  · obtain ⟨x, rfl⟩ := hsurj y
    exact SetLike.ext_iff.mp h x

/-- Surjectivity of `comapClopenUpperSet f` characterizes order-embedding maps between compact
Priestley spaces: `comapClopenUpperSet f` is surjective iff `∀ x₁ x₂, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂`. -/
theorem surjective_comapClopenUpperSet_iff_map_le_iff (f : X →Co Y) :
    Function.Surjective (comapClopenUpperSet f) ↔ ∀ x₁ x₂ : X, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂ := by
  refine ⟨fun hsurj x₁ x₂ ↦ ⟨fun hle ↦ ?_, fun hle ↦ f.monotone' hle⟩, fun hle U ↦ ?_⟩
  · by_contra hnot
    obtain ⟨s, hscl, hsup, hx₁, hx₂⟩ := exists_isClopen_upper_of_not_le hnot
    obtain ⟨V, hV⟩ := hsurj (_root_.ClopenUpperSet.ofIsClopen s hscl hsup)
    have h1 : f x₁ ∈ V := (SetLike.ext_iff.mp hV x₁).mpr hx₁
    have h2 : f x₂ ∈ V := V.upper hle h1
    exact hx₂ ((SetLike.ext_iff.mp hV x₂).mp h2)
  · obtain ⟨V, hVup, hVcl, hVin, hVout⟩ := exists_clopen_sep_of_isCompact f.continuous_toFun
      U.isClopen.isClosed.isCompact U.isClopen.compl.isClosed.isCompact
      (P := IsUpperSet) (fun _ _ h ↦ isUpperSet_iInter₂ h) (fun _ _ h ↦ isUpperSet_iUnion₂ h)
      fun x hx y hy ↦ by
        obtain ⟨D, hDcl, hDup, hfx, hfy⟩ := exists_isClopen_upper_of_not_le
          (fun hxy ↦ hy (U.upper ((hle x y).mp hxy) hx))
        exact ⟨D, hDup, hDcl, hfx, hfy⟩
    exact ⟨_root_.ClopenUpperSet.ofIsClopen V hVcl hVup, SetLike.ext fun x ↦
      ⟨fun hx ↦ Classical.not_not.mp fun hnx ↦ hVout x hnx hx, hVin x⟩⟩

end EpiMono

end ContinuousOrderHom

namespace Order

namespace PriestleySpectrum

/-- Order-embedding dual of `PaperLib.Order.PriestleySpectrum.comap h`: `comap h` preserves and
reflects the inclusion order iff `h : D → E` is surjective. -/
theorem map_le_iff_comap_iff_surjective {D E : Type*} [DistribLattice D] [BoundedOrder D]
    [DistribLattice E] [BoundedOrder E] (h : BoundedLatticeHom D E) :
    (∀ P Q : PriestleySpectrum E, comap h P ≤ comap h Q ↔ P ≤ Q) ↔ Function.Surjective h := by
  rw [← ContinuousOrderHom.surjective_comapClopenUpperSet_iff_map_le_iff]
  refine ⟨fun hsurj b ↦ ?_, fun hsurj U ↦ ?_⟩
  · obtain ⟨U, hU⟩ := hsurj (clopenUpperSetOrderIso E b)
    refine ⟨(clopenUpperSetOrderIso D).symm U, (clopenUpperSetOrderIso E).injective ?_⟩
    rw [← comapClopenUpperSet_comap_clopenUpperSetOrderIso, OrderIso.apply_symm_apply, hU]
  · obtain ⟨a, ha⟩ := hsurj ((clopenUpperSetOrderIso E).symm U)
    exact ⟨clopenUpperSetOrderIso D a, by
      rw [comapClopenUpperSet_comap_clopenUpperSetOrderIso, ha, OrderIso.apply_symm_apply]⟩

end PriestleySpectrum

end Order

end ArrowDuality

/-! ### Concrete category `PaperLib.Order.PriestleySpaceCat` -/

namespace Order

/-- The concrete category of compact partially ordered Priestley spaces and continuous monotone maps
(`ContinuousOrderHom`). -/
structure PriestleySpaceCat where
  /-- The underlying compact Priestley space carrier type. -/
  carrier : Type u
  /-- Partial order structure on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Topology on `carrier`. -/
  [topSpace : TopologicalSpace carrier]
  /-- Compactness witness for `carrier`. -/
  [compactSpace : CompactSpace carrier]
  /-- Priestley separation witness for `carrier`. -/
  [priestleySpace : _root_.PriestleySpace carrier]

attribute [instance] PriestleySpaceCat.partialOrder PriestleySpaceCat.topSpace
  PriestleySpaceCat.compactSpace PriestleySpaceCat.priestleySpace

namespace PriestleySpaceCat

/-- Coercion from `PaperLib.Order.PriestleySpaceCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort PriestleySpaceCat.{u} (Type u) := ⟨PriestleySpaceCat.carrier⟩

attribute [coe] PriestleySpaceCat.carrier

/-- Construct a bundled object of `PaperLib.Order.PriestleySpaceCat.{u}` from a compact Priestley
space. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [_root_.PriestleySpace X] : PriestleySpaceCat.{u} := ⟨X⟩

/-- Underlying type of `PaperLib.Order.PriestleySpaceCat.of X` is `X`. -/
theorem coe_of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [_root_.PriestleySpace X] : (of X : Type u) = X := rfl

/-- Bundled morphisms in `PaperLib.Order.PriestleySpaceCat.{u}`. -/
@[ext] structure Hom (X Y : PriestleySpaceCat.{u}) where
  /-- The underlying continuous monotone map. -/
  hom' : _root_.ContinuousOrderHom X Y

/-- Category structure on `PaperLib.Order.PriestleySpaceCat.{u}` with morphisms
`ContinuousOrderHom`. -/
instance instCategory : Category PriestleySpaceCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨_root_.ContinuousOrderHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `PaperLib.Order.PriestleySpaceCat.{u}` over
`ContinuousOrderHom`. -/
instance instConcreteCategory :
    ConcreteCategory PriestleySpaceCat.{u} (_root_.ContinuousOrderHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Underlying `ContinuousOrderHom` of a morphism in `PaperLib.Order.PriestleySpaceCat.{u}`. -/
abbrev Hom.hom {X Y : PriestleySpaceCat.{u}} (f : Hom X Y) : _root_.ContinuousOrderHom X Y :=
  ConcreteCategory.hom (C := PriestleySpaceCat.{u}) f

section Morphisms

variable {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
  [_root_.PriestleySpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y]
  [_root_.PriestleySpace Y]

/-- Bundle a `ContinuousOrderHom` as a morphism in `PaperLib.Order.PriestleySpaceCat.{u}`. -/
abbrev ofHom (f : _root_.ContinuousOrderHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := PriestleySpaceCat.{u}) f

/-- Underlying `ContinuousOrderHom` of `PaperLib.Order.PriestleySpaceCat.ofHom f` is `f`. -/
lemma hom_ofHom (f : _root_.ContinuousOrderHom X Y) : (ofHom f).hom = f := rfl

/-- Pointwise evaluation of `PaperLib.Order.PriestleySpaceCat.ofHom f`. -/
lemma ofHom_apply (f : _root_.ContinuousOrderHom X Y) (x : X) : (ofHom f) x = f x := rfl

end Morphisms

/-- Coercion of `𝟙 X` in `PaperLib.Order.PriestleySpaceCat` is `id`. -/
lemma coe_id {X : PriestleySpaceCat.{u}} : (𝟙 X : X → X) = id := rfl

/-- Coercion of `f ≫ g` in `PaperLib.Order.PriestleySpaceCat` is `g ∘ f`. -/
lemma coe_comp {X Y Z : PriestleySpaceCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = g ∘ f := rfl

/-- Morphism extensionality in `PaperLib.Order.PriestleySpaceCat.{u}`. -/
@[ext] lemma ext {X Y : PriestleySpaceCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w

/-- Morphism extensionality via underlying `ContinuousOrderHom`. -/
@[ext] lemma hom_ext {X Y : PriestleySpaceCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) :
    f = g := Hom.ext hf

/-- Underlying `ContinuousOrderHom` of `𝟙 X` is `_root_.ContinuousOrderHom.id X`. -/
lemma hom_id {X : PriestleySpaceCat.{u}} :
    (𝟙 X : X ⟶ X).hom = _root_.ContinuousOrderHom.id X := rfl

/-- Underlying `ContinuousOrderHom` of `f ≫ g` is `g.hom.comp f.hom`. -/
lemma hom_comp {X Y Z : PriestleySpaceCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Rewrapping `f.hom` via `ofHom` recovers `f`. -/
lemma ofHom_hom {X Y : PriestleySpaceCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Default inhabitant of `PaperLib.Order.PriestleySpaceCat.{u}`. -/
instance instInhabited : Inhabited PriestleySpaceCat.{u} := ⟨of PUnit⟩

/-- Construct a categorical isomorphism in `PaperLib.Order.PriestleySpaceCat.{u}` from a
homeomorphism `e : X ≃ₜ Y` that preserves and reflects the partial order. -/
@[expose, simps hom inv]
def isoOfHomeomorph {X Y : PriestleySpaceCat.{u}} (e : X ≃ₜ Y)
    (hle : ∀ x₁ x₂ : X, e x₁ ≤ e x₂ ↔ x₁ ≤ x₂) : X ≅ Y where
  hom := ofHom ⟨⟨e, fun _ _ h ↦ (hle _ _).mpr h⟩, e.continuous⟩
  inv := ofHom
    ⟨⟨e.symm, fun y₁ y₂ h ↦ (hle (e.symm y₁) (e.symm y₂)).mp <| by
      simpa only [Homeomorph.apply_symm_apply] using h⟩, e.symm.continuous⟩
  hom_inv_id := ext e.symm_apply_apply
  inv_hom_id := ext e.apply_symm_apply

/-- Any bijective morphism `f : X ⟶ Y` in `PaperLib.Order.PriestleySpaceCat.{u}` that reflects
the order (`∀ x₁ x₂, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂`) induces an isomorphism `X ≅ Y`. -/
@[expose] noncomputable def isoOfContinuousBijective {X Y : PriestleySpaceCat.{u}} (f : X ⟶ Y)
    (hbij : Function.Bijective f) (hle : ∀ x₁ x₂ : X, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂) : X ≅ Y :=
  isoOfHomeomorph (PriestleySpace.homeomorphOfContinuousBijective f f.hom.continuous_toFun hbij) hle

/-- Pointwise evaluation of `(isoOfContinuousBijective f hbij hle).hom` equals `f`. -/
@[simp, grind =] lemma isoOfContinuousBijective_hom_apply {X Y : PriestleySpaceCat.{u}}
    (f : X ⟶ Y) (hbij : Function.Bijective f) (hle : ∀ x₁ x₂ : X, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂)
    (x : X) :
    (isoOfContinuousBijective f hbij hle).hom x = f x := rfl

/-- A morphism `f : X ⟶ Y` in `PaperLib.Order.PriestleySpaceCat.{u}` is an isomorphism if and only
if it is bijective and order-reflecting (`∀ x₁ x₂, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂`). -/
theorem isIso_iff_bijective_and_map_le_iff {X Y : PriestleySpaceCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f ∧ ∀ x₁ x₂ : X, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂ := by
  refine ⟨fun ⟨g, hfg, hgf⟩ ↦ ⟨⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩, fun x₁ x₂ ↦ ?_⟩,
    fun ⟨hbij, hle⟩ ↦ ?_⟩
  · have hx := congrArg (fun k : X ⟶ X ↦ k x₁) hfg
    have hy := congrArg (fun k : X ⟶ X ↦ k x₂) hfg
    simp only [coe_comp, Function.comp_apply, coe_id, id_eq] at hx hy
    exact hx.symm.trans ((congrArg g h).trans hy)
  · refine ⟨g y, ?_⟩
    have hy := congrArg (fun k : Y ⟶ Y ↦ k y) hgf
    simpa only [coe_comp, Function.comp_apply, coe_id, id_eq] using hy
  · refine ⟨fun hle ↦ ?_, fun hle ↦ f.hom.monotone' hle⟩
    have hg : g (f x₁) ≤ g (f x₂) := g.hom.monotone' hle
    have hx₁ : g (f x₁) = x₁ := congrArg (fun k : X ⟶ X ↦ k x₁) hfg
    have hx₂ : g (f x₂) = x₂ := congrArg (fun k : X ⟶ X ↦ k x₂) hfg
    rwa [hx₁, hx₂] at hg
  · have hEq : f = (isoOfContinuousBijective f hbij hle).hom := ext fun _ ↦ rfl
    rw [hEq]
    infer_instance

end PriestleySpaceCat

end Order

/-! ### Contravariant Priestley duality functors and categorical equivalence -/

section CategoricalDuality

namespace BddDistLat

/-- Contravariant Priestley spectrum functor
`BddDistLat.{u}ᵒᵖ ⥤ PaperLib.Order.PriestleySpaceCat.{u}` sending a bounded distributive lattice
`D` to `PaperLib.Order.PriestleySpectrum D.unop` and a morphism `f` to its spectral pullback
`PaperLib.Order.PriestleySpectrum.comap f.unop.hom`. -/
@[expose] noncomputable def priestleySpecFunctor :
    _root_.BddDistLat.{u}ᵒᵖ ⥤ PriestleySpaceCat.{u} where
  obj D := PriestleySpaceCat.of (PriestleySpectrum D.unop)
  map f := PriestleySpaceCat.ofHom (PriestleySpectrum.comap f.unop.hom)
  map_id _ := PriestleySpaceCat.hom_ext PriestleySpectrum.comap_id
  map_comp _ _ := PriestleySpaceCat.hom_ext (PriestleySpectrum.comap_comp _ _)

/-- Object action of `PaperLib.BddDistLat.priestleySpecFunctor`. -/
@[simp, grind =] lemma priestleySpecFunctor_obj (D : _root_.BddDistLat.{u}ᵒᵖ) :
    priestleySpecFunctor.obj D = PriestleySpaceCat.of (PriestleySpectrum D.unop) := rfl

/-- Morphism action of `PaperLib.BddDistLat.priestleySpecFunctor`. -/
@[simp, grind =] lemma priestleySpecFunctor_map {D E : _root_.BddDistLat.{u}ᵒᵖ} (f : D ⟶ E) :
    priestleySpecFunctor.map f = PriestleySpaceCat.ofHom (PriestleySpectrum.comap f.unop.hom) :=
  rfl

/-- Pointwise evaluation of `PaperLib.BddDistLat.priestleySpecFunctor.map f`. -/
lemma priestleySpecFunctor_map_apply {D E : _root_.BddDistLat.{u}ᵒᵖ} (f : D ⟶ E)
    (P : PriestleySpectrum D.unop) :
    priestleySpecFunctor.map f P = PriestleySpectrum.comap f.unop.hom P := rfl

end BddDistLat

namespace Order

namespace PriestleySpaceCat

/-- Contravariant clopen-upper-set functor
`PaperLib.Order.PriestleySpaceCat.{u} ⥤ BddDistLat.{u}ᵒᵖ` sending a compact Priestley space `X`
to `(BddDistLat.of (_root_.ClopenUpperSet X))ᵒᵖ` and a morphism `g` to
`(BddDistLat.ofHom (PaperLib.ContinuousOrderHom.comapClopenUpperSet g.hom)).op`. -/
@[expose] def clopenUpperSetFunctor :
    PriestleySpaceCat.{u} ⥤ _root_.BddDistLat.{u}ᵒᵖ where
  obj X := Opposite.op (_root_.BddDistLat.of (_root_.ClopenUpperSet X))
  map g := (_root_.BddDistLat.ofHom (ContinuousOrderHom.comapClopenUpperSet g.hom)).op
  map_id _ :=
    Quiver.Hom.unop_inj (_root_.BddDistLat.hom_ext ContinuousOrderHom.comapClopenUpperSet_id)
  map_comp _ _ := Quiver.Hom.unop_inj
    (_root_.BddDistLat.hom_ext (ContinuousOrderHom.comapClopenUpperSet_comp _ _))

/-- Object action of `PaperLib.Order.PriestleySpaceCat.clopenUpperSetFunctor`. -/
@[simp, grind =] lemma clopenUpperSetFunctor_obj (X : PriestleySpaceCat.{u}) :
    clopenUpperSetFunctor.obj X =
      Opposite.op (_root_.BddDistLat.of (_root_.ClopenUpperSet X)) := rfl

/-- Morphism action of `PaperLib.Order.PriestleySpaceCat.clopenUpperSetFunctor`. -/
@[simp, grind =] lemma clopenUpperSetFunctor_map {X Y : PriestleySpaceCat.{u}} (g : X ⟶ Y) :
    clopenUpperSetFunctor.map g =
      (_root_.BddDistLat.ofHom (ContinuousOrderHom.comapClopenUpperSet g.hom)).op := rfl

/-- Pointwise evaluation of `(PaperLib.Order.PriestleySpaceCat.clopenUpperSetFunctor.map g).unop`.
-/
lemma clopenUpperSetFunctor_map_unop_apply {X Y : PriestleySpaceCat.{u}} (g : X ⟶ Y)
    (V : _root_.ClopenUpperSet Y) :
    (clopenUpperSetFunctor.map g).unop V = ContinuousOrderHom.comapClopenUpperSet g.hom V := rfl

end PriestleySpaceCat

end Order

namespace BddDistLat

/-- Unit natural isomorphism
`𝟭 BddDistLat.{u}ᵒᵖ ≅`
`PaperLib.BddDistLat.priestleySpecFunctor ⋙ PaperLib.Order.PriestleySpaceCat.clopenUpperSetFunctor`
of categorical Priestley duality, induced pointwise by
`PaperLib.Order.PriestleySpectrum.clopenUpperSetOrderIso`. -/
@[expose] noncomputable def priestleyDualityUnitIso :
    𝟭 _root_.BddDistLat.{u}ᵒᵖ ≅
      priestleySpecFunctor.{u} ⋙ PriestleySpaceCat.clopenUpperSetFunctor.{u} :=
  NatIso.ofComponents
    (fun D ↦ (_root_.BddDistLat.Iso.mk (PriestleySpectrum.clopenUpperSetOrderIso D.unop)).symm.op)
    (fun {D E} f ↦ Quiver.Hom.unop_inj <| _root_.BddDistLat.ext fun U ↦ by
      change f.unop.hom ((PriestleySpectrum.clopenUpperSetOrderIso E.unop).symm U) =
        (PriestleySpectrum.clopenUpperSetOrderIso D.unop).symm
          (ContinuousOrderHom.comapClopenUpperSet (PriestleySpectrum.comap f.unop.hom) U)
      apply (PriestleySpectrum.clopenUpperSetOrderIso D.unop).injective
      rw [OrderIso.apply_symm_apply]
      conv_rhs => rw [← (PriestleySpectrum.clopenUpperSetOrderIso E.unop).apply_symm_apply U]
      exact (PriestleySpectrum.comapClopenUpperSet_comap_clopenUpperSetOrderIso f.unop.hom _).symm)

/-- Definitional component formula for `PaperLib.BddDistLat.priestleyDualityUnitIso`. -/
lemma priestleyDualityUnitIso_app_def (D : _root_.BddDistLat.{u}ᵒᵖ) :
    priestleyDualityUnitIso.app D =
      (_root_.BddDistLat.Iso.mk (PriestleySpectrum.clopenUpperSetOrderIso D.unop)).symm.op := rfl

/-- Forward naturality component of `PaperLib.BddDistLat.priestleyDualityUnitIso`. -/
@[simp, grind =] lemma priestleyDualityUnitIso_hom_app (D : _root_.BddDistLat.{u}ᵒᵖ) :
    priestleyDualityUnitIso.hom.app D =
      (_root_.BddDistLat.ofHom ((PriestleySpectrum.clopenUpperSetOrderIso D.unop).symm :
        BoundedLatticeHom (_root_.ClopenUpperSet (PriestleySpectrum D.unop)) D.unop)).op := rfl

/-- Inverse naturality component of `PaperLib.BddDistLat.priestleyDualityUnitIso`. -/
@[simp, grind =] lemma priestleyDualityUnitIso_inv_app (D : _root_.BddDistLat.{u}ᵒᵖ) :
    priestleyDualityUnitIso.inv.app D =
      (_root_.BddDistLat.ofHom (PriestleySpectrum.clopenUpperSetOrderIso D.unop :
        BoundedLatticeHom D.unop (_root_.ClopenUpperSet (PriestleySpectrum D.unop)))).op := rfl

/-- Pointwise evaluation of `(PaperLib.BddDistLat.priestleyDualityUnitIso.hom.app D).unop`. -/
lemma priestleyDualityUnitIso_hom_app_unop_apply (D : _root_.BddDistLat.{u}ᵒᵖ)
    (U : _root_.ClopenUpperSet (PriestleySpectrum D.unop)) :
    (priestleyDualityUnitIso.hom.app D).unop U =
      (PriestleySpectrum.clopenUpperSetOrderIso D.unop).symm U := rfl

/-- Pointwise evaluation of `(PaperLib.BddDistLat.priestleyDualityUnitIso.inv.app D).unop`. -/
lemma priestleyDualityUnitIso_inv_app_unop_apply (D : _root_.BddDistLat.{u}ᵒᵖ) (a : D.unop) :
    (priestleyDualityUnitIso.inv.app D).unop a = PriestleySpectrum.basicClopenUpper a := rfl

/-- Counit natural isomorphism
`PaperLib.Order.PriestleySpaceCat.clopenUpperSetFunctor ⋙`
`PaperLib.BddDistLat.priestleySpecFunctor ≅ 𝟭 PaperLib.Order.PriestleySpaceCat`
of categorical Priestley duality, induced pointwise by
`PaperLib.PriestleySpace.evalHomeomorph`. -/
@[expose] noncomputable def priestleyDualityCounitIso :
    PriestleySpaceCat.clopenUpperSetFunctor.{u} ⋙ priestleySpecFunctor.{u} ≅
      𝟭 PriestleySpaceCat.{u} :=
  NatIso.ofComponents
    (fun X ↦ (PriestleySpaceCat.isoOfHomeomorph (PriestleySpace.evalHomeomorph X)
      fun _ _ ↦ PriestleySpace.evalSpectrum_le_iff).symm)
    (fun {X Y} g ↦ PriestleySpaceCat.ext fun P ↦ by
      let P' : PriestleySpectrum (_root_.ClopenUpperSet X) := P
      apply (PriestleySpace.evalOrderIso Y).injective
      have h1 : PriestleySpace.evalOrderIso Y ((PriestleySpace.evalHomeomorph Y).symm
          (PriestleySpectrum.comap (ContinuousOrderHom.comapClopenUpperSet g.hom) P')) =
          PriestleySpectrum.comap (ContinuousOrderHom.comapClopenUpperSet g.hom) P' := by
        rw [PriestleySpace.evalHomeomorph_symm_eq_evalOrderIso_symm]
        exact (PriestleySpace.evalOrderIso Y).apply_symm_apply _
      have h2 : PriestleySpace.evalSpectrum ((PriestleySpace.evalHomeomorph X).symm P') = P' :=
        PriestleySpace.evalSpectrum_evalHomeomorph_symm P'
      change PriestleySpace.evalOrderIso Y ((PriestleySpace.evalHomeomorph Y).symm
          (PriestleySpectrum.comap (ContinuousOrderHom.comapClopenUpperSet g.hom) P')) =
        PriestleySpace.evalOrderIso Y (g ((PriestleySpace.evalHomeomorph X).symm P'))
      rw [h1, PriestleySpace.evalOrderIso_apply,
        ← PriestleySpace.comap_comapClopenUpperSet_evalSpectrum g.hom, h2])

/-- Definitional component formula for `PaperLib.BddDistLat.priestleyDualityCounitIso`. -/
lemma priestleyDualityCounitIso_app_def (X : PriestleySpaceCat.{u}) :
    priestleyDualityCounitIso.app X =
      (PriestleySpaceCat.isoOfHomeomorph (PriestleySpace.evalHomeomorph X)
        fun _ _ ↦ PriestleySpace.evalSpectrum_le_iff).symm := rfl

/-- Pointwise evaluation of `PaperLib.BddDistLat.priestleyDualityCounitIso.hom.app X`. -/
@[grind =] lemma priestleyDualityCounitIso_hom_app_apply (X : PriestleySpaceCat.{u})
    (P : PriestleySpectrum (_root_.ClopenUpperSet X)) :
    priestleyDualityCounitIso.hom.app X P = (PriestleySpace.evalHomeomorph X).symm P := rfl

/-- Pointwise evaluation of `PaperLib.BddDistLat.priestleyDualityCounitIso.inv.app X`. -/
@[grind =] lemma priestleyDualityCounitIso_inv_app_apply (X : PriestleySpaceCat.{u})
    (x : X) :
    priestleyDualityCounitIso.inv.app X x = PriestleySpace.evalSpectrum x := rfl

/-- **Categorical Priestley Duality**: the opposite of `BddDistLat.{u}` is equivalent to
`PaperLib.Order.PriestleySpaceCat.{u}` via `PaperLib.BddDistLat.priestleySpecFunctor` and
`PaperLib.Order.PriestleySpaceCat.clopenUpperSetFunctor`, with unit
`PaperLib.BddDistLat.priestleyDualityUnitIso` and counit
`PaperLib.BddDistLat.priestleyDualityCounitIso`. -/
@[expose] noncomputable def priestleyDualityEquivalence :
    _root_.BddDistLat.{u}ᵒᵖ ≌ PriestleySpaceCat.{u} where
  functor := priestleySpecFunctor.{u}
  inverse := PriestleySpaceCat.clopenUpperSetFunctor.{u}
  unitIso := priestleyDualityUnitIso.{u}
  counitIso := priestleyDualityCounitIso.{u}
  functor_unitIso_comp D := by
    ext P
    let P' : PriestleySpectrum D.unop := P
    let Q : PriestleySpectrum (_root_.ClopenUpperSet (PriestleySpectrum D.unop)) :=
      PriestleySpectrum.comap
        ((PriestleySpectrum.clopenUpperSetOrderIso D.unop).symm :
          BoundedLatticeHom (_root_.ClopenUpperSet (PriestleySpectrum D.unop)) D.unop) P'
    apply (PriestleySpace.evalHomeomorph (PriestleySpectrum D.unop)).injective
    change PriestleySpace.evalHomeomorph (PriestleySpectrum D.unop)
        ((PriestleySpace.evalHomeomorph (PriestleySpectrum D.unop)).symm Q) =
      PriestleySpace.evalHomeomorph (PriestleySpectrum D.unop) P'
    rw [Homeomorph.apply_symm_apply]
    apply PriestleySpectrum.ext
    intro U
    change (PriestleySpectrum.clopenUpperSetOrderIso D.unop).symm U ∈ P' ↔ P' ∈ U
    exact PriestleySpectrum.mem_clopenUpperSetOrderIso_symm_iff

/-- Functor projection of `PaperLib.BddDistLat.priestleyDualityEquivalence`. -/
@[simp, grind =] lemma priestleyDualityEquivalence_functor :
    priestleyDualityEquivalence.{u}.functor = priestleySpecFunctor.{u} := rfl

/-- Inverse projection of `PaperLib.BddDistLat.priestleyDualityEquivalence`. -/
@[simp, grind =] lemma priestleyDualityEquivalence_inverse :
    priestleyDualityEquivalence.{u}.inverse = PriestleySpaceCat.clopenUpperSetFunctor.{u} := rfl

/-- Unit isomorphism projection of `PaperLib.BddDistLat.priestleyDualityEquivalence`. -/
@[simp, grind =] lemma priestleyDualityEquivalence_unitIso :
    priestleyDualityEquivalence.{u}.unitIso = priestleyDualityUnitIso.{u} := rfl

/-- Counit isomorphism projection of `PaperLib.BddDistLat.priestleyDualityEquivalence`. -/
@[simp, grind =] lemma priestleyDualityEquivalence_counitIso :
    priestleyDualityEquivalence.{u}.counitIso = priestleyDualityCounitIso.{u} := rfl

/-- `PaperLib.BddDistLat.priestleySpecFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalencePriestleySpecFunctor :
    priestleySpecFunctor.{u}.IsEquivalence :=
  priestleyDualityEquivalence.{u}.isEquivalence_functor

end BddDistLat

namespace Order

namespace PriestleySpaceCat

/-- `PaperLib.Order.PriestleySpaceCat.clopenUpperSetFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceClopenUpperSetFunctor :
    clopenUpperSetFunctor.{u}.IsEquivalence :=
  BddDistLat.priestleyDualityEquivalence.{u}.isEquivalence_inverse

end PriestleySpaceCat

end Order

end CategoricalDuality

/-! ### Nontrivial concrete witnesses -/

section Witnesses

namespace BddDistLat

/-- Concrete nontrivial non-Boolean algebraic witness: on the three-element distributive lattice
`D = BddDistLat.of (PUnit.{u + 1} → Fin 3)`, `D` is nontrivial and non-complemented, the unit
isomorphism `PaperLib.BddDistLat.priestleyDualityUnitIso` strictly separates `0 < 1 < 2` and
round-trips every element, and `priestleySpecFunctor.obj (op D)` carries strictly comparable prime
filters. -/
theorem priestleyDualityUnitIso_fin3_nontrivial :
    let D : _root_.BddDistLat.{u} := _root_.BddDistLat.of (PUnit.{u + 1} → Fin 3)
    let a0 : D := fun _ ↦ (0 : Fin 3)
    let a1 : D := fun _ ↦ (1 : Fin 3)
    let a2 : D := fun _ ↦ (2 : Fin 3)
    Nontrivial D ∧
      (¬ ∃ c : D, a1 ⊓ c = ⊥ ∧ a1 ⊔ c = ⊤) ∧
      (priestleyDualityUnitIso.inv.app (Opposite.op D)).unop a0 <
        (priestleyDualityUnitIso.inv.app (Opposite.op D)).unop a1 ∧
      (priestleyDualityUnitIso.inv.app (Opposite.op D)).unop a1 <
        (priestleyDualityUnitIso.inv.app (Opposite.op D)).unop a2 ∧
      (∀ a : D,
        (priestleyDualityUnitIso.hom.app (Opposite.op D)).unop
          ((priestleyDualityUnitIso.inv.app (Opposite.op D)).unop a) = a) ∧
      ∃ P Q : priestleySpecFunctor.obj (Opposite.op D), P < Q := by
  intro D a0 a1 a2
  refine ⟨⟨⟨a0, a1, fun h ↦ by
      have h01 : (0 : Fin 3) = 1 := congrFun h PUnit.unit
      exact absurd h01 (by decide)⟩⟩, ?_, ?_, ?_, fun a ↦ ?_, ?_⟩
  · rintro ⟨c, hbot, htop⟩
    have hb : (1 : Fin 3) ⊓ c PUnit.unit = 0 := congrFun hbot PUnit.unit
    have ht : (1 : Fin 3) ⊔ c PUnit.unit = 2 := congrFun htop PUnit.unit
    rcases (by omega : c PUnit.unit = 0 ∨ c PUnit.unit = 1 ∨ c PUnit.unit = 2) with
      hcv | hcv | hcv <;> rw [hcv] at hb ht
    · exact absurd ht (by decide)
    · exact absurd ht (by decide)
    · exact absurd hb (by decide)
  · rw [priestleyDualityUnitIso_inv_app_unop_apply, priestleyDualityUnitIso_inv_app_unop_apply]
    refine lt_of_le_of_ne
      (PriestleySpectrum.basicClopenUpper_le_iff.mpr fun _ ↦ (by decide : (0 : Fin 3) ≤ 1)) ?_
    intro h
    have h01 := PriestleySpectrum.basicClopenUpper_injective h
    exact absurd (congrFun h01 PUnit.unit) (by decide)
  · rw [priestleyDualityUnitIso_inv_app_unop_apply, priestleyDualityUnitIso_inv_app_unop_apply]
    refine lt_of_le_of_ne
      (PriestleySpectrum.basicClopenUpper_le_iff.mpr fun _ ↦ (by decide : (1 : Fin 3) ≤ 2)) ?_
    intro h
    have h12 := PriestleySpectrum.basicClopenUpper_injective h
    exact absurd (congrFun h12 PUnit.unit) (by decide)
  · rw [priestleyDualityUnitIso_inv_app_unop_apply, priestleyDualityUnitIso_hom_app_unop_apply]
    exact (PriestleySpectrum.clopenUpperSetOrderIso D).symm_apply_apply a
  · have h21 : ¬ a2 ≤ a1 := fun hle ↦ by
      have h21' : (2 : Fin 3) ≤ 1 := hle PUnit.unit
      exact absurd h21' (by decide)
    have h10 : ¬ a1 ≤ a0 := fun hle ↦ by
      have h10' : (1 : Fin 3) ≤ 0 := hle PUnit.unit
      exact absurd h10' (by decide)
    obtain ⟨F₁, hF₁, -, h1F₁⟩ := _root_.Order.PFilter.exists_isPrime_mem_notMem_of_not_le h21
    obtain ⟨F₂, hF₂, h1F₂, -⟩ := _root_.Order.PFilter.exists_isPrime_mem_notMem_of_not_le h10
    let P : PriestleySpectrum D := ⟨F₁, hF₁⟩
    let Q : PriestleySpectrum D := ⟨F₂, hF₂⟩
    refine ⟨P, Q, lt_of_le_of_ne (fun x hxP ↦ ?_) fun hPQ ↦
      h1F₁ (show a1 ∈ P from hPQ.symm ▸ (show a1 ∈ Q from h1F₂))⟩
    have hcases : x PUnit.unit = 0 ∨ x PUnit.unit = 1 ∨ x PUnit.unit = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hxbot : x = ⊥ := funext fun _ ↦ h0
      exact False.elim (P.bot_notMem (hxbot ▸ hxP))
    · have hxa1 : x = a1 := funext fun _ ↦ h1
      exact False.elim (h1F₁ (hxa1 ▸ hxP))
    · have hxtop : x = ⊤ := funext fun _ ↦ h2
      exact hxtop ▸ Q.top_mem

/-- Concrete nontrivial spatial witness: on the two-point discrete Priestley space
`X = PaperLib.Order.PriestleySpaceCat.of (PUnit.{u + 1} → Bool)`, `X` is nontrivial and the
counit isomorphism `PaperLib.BddDistLat.priestleyDualityCounitIso` strictly orders
`const false < const true` and round-trips every point. -/
theorem priestleyDualityCounitIso_bool_nontrivial :
    let X : PriestleySpaceCat.{u} := PriestleySpaceCat.of (PUnit.{u + 1} → Bool)
    let x0 : X := fun _ ↦ false
    let x1 : X := fun _ ↦ true
    Nontrivial X ∧
      priestleyDualityCounitIso.inv.app X x0 <
        priestleyDualityCounitIso.inv.app X x1 ∧
      ∀ x : X,
        priestleyDualityCounitIso.hom.app X (priestleyDualityCounitIso.inv.app X x) = x := by
  intro X x0 x1
  refine ⟨⟨⟨x0, x1, fun h ↦ Bool.false_ne_true (congrFun h PUnit.unit)⟩⟩, ?_, fun x ↦ ?_⟩
  · rw [priestleyDualityCounitIso_inv_app_apply, priestleyDualityCounitIso_inv_app_apply]
    refine lt_of_le_of_ne
      (PriestleySpace.evalSpectrum_le_iff.mpr fun _ ↦ by simp [x0, x1]) ?_
    intro h
    exact Bool.false_ne_true (congrFun (PriestleySpace.evalSpectrum_injective h) PUnit.unit)
  · rw [priestleyDualityCounitIso_inv_app_apply, priestleyDualityCounitIso_hom_app_apply]
    exact PriestleySpace.evalHomeomorph_symm_evalSpectrum x

/-- Direct universe-`0` witness on the three-element chain `Fin 3` in both `BddDistLat.{0}` and
`PaperLib.Order.PriestleySpaceCat.{0}`. -/
theorem priestleyDuality_fin3_direct :
    let D : _root_.BddDistLat.{0} := _root_.BddDistLat.of (Fin 3)
    let X : PriestleySpaceCat.{0} := PriestleySpaceCat.of (Fin 3)
    (priestleyDualityUnitIso.inv.app (Opposite.op D)).unop (0 : Fin 3) <
      (priestleyDualityUnitIso.inv.app (Opposite.op D)).unop (1 : Fin 3) ∧
    (priestleyDualityUnitIso.inv.app (Opposite.op D)).unop (1 : Fin 3) <
      (priestleyDualityUnitIso.inv.app (Opposite.op D)).unop (2 : Fin 3) ∧
    priestleyDualityCounitIso.inv.app X (0 : Fin 3) <
      priestleyDualityCounitIso.inv.app X (2 : Fin 3) ∧
    ∀ x : X, priestleyDualityCounitIso.hom.app X (priestleyDualityCounitIso.inv.app X x) = x := by
  intro D X
  refine ⟨?_, ?_, ?_, fun x ↦ ?_⟩
  · rw [priestleyDualityUnitIso_inv_app_unop_apply, priestleyDualityUnitIso_inv_app_unop_apply]
    refine lt_of_le_of_ne (PriestleySpectrum.basicClopenUpper_le_iff.mpr (by decide)) ?_
    intro h
    exact absurd (PriestleySpectrum.basicClopenUpper_injective h) (by decide)
  · rw [priestleyDualityUnitIso_inv_app_unop_apply, priestleyDualityUnitIso_inv_app_unop_apply]
    refine lt_of_le_of_ne (PriestleySpectrum.basicClopenUpper_le_iff.mpr (by decide)) ?_
    intro h
    exact absurd (PriestleySpectrum.basicClopenUpper_injective h) (by decide)
  · rw [priestleyDualityCounitIso_inv_app_apply, priestleyDualityCounitIso_inv_app_apply]
    refine lt_of_le_of_ne (PriestleySpace.evalSpectrum_le_iff.mpr (by decide)) ?_
    intro h
    exact absurd (PriestleySpace.evalSpectrum_injective h) (by decide)
  · rw [priestleyDualityCounitIso_inv_app_apply, priestleyDualityCounitIso_hom_app_apply]
    exact PriestleySpace.evalHomeomorph_symm_evalSpectrum x

end BddDistLat

namespace Order

namespace PriestleySpaceCat

/-- Two-element type `Fin 2` equipped with the discrete equality partial order and discrete
topology, used to witness a bijective `PaperLib.Order.PriestleySpaceCat` morphism that is not an
isomorphism. -/
private def FinTwoDiscreteOrder : Type := Fin 2

namespace FinTwoDiscreteOrder

/-- Equivalence between `FinTwoDiscreteOrder` and `Fin 2`. -/
private def equivFin : FinTwoDiscreteOrder ≃ Fin 2 := Equiv.refl _

/-- Finite instance on `FinTwoDiscreteOrder`. -/
private instance instFintype : Fintype FinTwoDiscreteOrder := Fintype.ofEquiv (Fin 2) equivFin.symm

/-- Discrete equality partial order (`a ≤ b ↔ a = b`) on `FinTwoDiscreteOrder`. -/
private instance instPartialOrder : PartialOrder FinTwoDiscreteOrder where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ hab hbc := hab.trans hbc
  le_antisymm _ _ hab _ := hab

/-- Discrete topology on `FinTwoDiscreteOrder`. -/
private instance instTopologicalSpace : TopologicalSpace FinTwoDiscreteOrder := ⊥

/-- `FinTwoDiscreteOrder` has the discrete topology. -/
private instance instDiscreteTopology : DiscreteTopology FinTwoDiscreteOrder := ⟨rfl⟩

end FinTwoDiscreteOrder

/-- Separation witness: there exists a bijective morphism in `PaperLib.Order.PriestleySpaceCat.{0}`
that is not an isomorphism (namely the identity bijection from discrete-ordered `Fin 2` to
chain-ordered `Fin 2`), demonstrating that order-reflection is strictly required for `IsIso`. -/
theorem exists_bijective_hom_not_isIso :
    ∃ (X Y : PriestleySpaceCat.{0}) (f : X ⟶ Y),
      Function.Bijective f ∧ ¬ IsIso f := by
  let X : PriestleySpaceCat.{0} := of FinTwoDiscreteOrder
  let Y : PriestleySpaceCat.{0} := of (Fin 2)
  let f : X ⟶ Y := ofHom
    ⟨⟨FinTwoDiscreteOrder.equivFin, fun {a b} hab ↦ by
        have heq : a = b := hab
        subst heq
        exact le_rfl⟩,
      continuous_of_discreteTopology⟩
  refine ⟨X, Y, f, FinTwoDiscreteOrder.equivFin.bijective, fun hiso ↦ ?_⟩
  obtain ⟨-, hle⟩ := (isIso_iff_bijective_and_map_le_iff f).mp hiso
  have h01 : (FinTwoDiscreteOrder.equivFin.symm 0 : FinTwoDiscreteOrder) ≤
      FinTwoDiscreteOrder.equivFin.symm 1 :=
    (hle (FinTwoDiscreteOrder.equivFin.symm 0) (FinTwoDiscreteOrder.equivFin.symm 1)).mp
      (by decide : (0 : Fin 2) ≤ 1)
  have heq : (0 : Fin 2) = 1 := h01
  exact absurd heq (by decide)

end PriestleySpaceCat

end Order

end Witnesses

end PaperLib
