/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Equivariant.MackeyFunctor

/-!
# Pullback of Dress–Green Mackey Functors Along Injective Group Homomorphisms

Functorial pullback of Dress–Green Mackey functors along any injective group homomorphism
`φ : H →* G` between finite groups over a semiring `R`, together with naturality isomorphisms,
levelwise isomorphism construction, preservation of constant and cohomological Mackey functors,
and unit/composition coherence isomorphisms.

## Main definitions

- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullback`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackHom`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackCongr`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyMkIsoOfCongr`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackIdIso`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackCompIso`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackConstIso`

## Main results

- `PaperLib.AlgebraicTopology.Equivariant.mackeyConj_congr_elem`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullback_mackey`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullback_obj`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullback_res_apply`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullback_tr_apply`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullback_conj_apply`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackHom_app`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackHom_id`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackHom_comp`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackConstIso_hom_app`
- `PaperLib.AlgebraicTopology.Equivariant.mackeyPullbackConstIso_inv_app`
- `PaperLib.AlgebraicTopology.Equivariant.isCohomological_mackeyPullback`

## References

- A. W. M. Dress (1973), *Contributions to the theory of induced representations*,
  Lecture Notes in Math. 342, Springer-Verlag, 1973, 183–240, doi:10.1007/bfb0073727.
- J. P. May et al. (1996), *Equivariant Homotopy and Cohomology Theory*, CBMS Reg. Conf. Ser.
  Math. 91, Amer. Math. Soc., 1996, doi:10.1090/cbms/091.
-/

public section

open CategoryTheory
open _root_.AlgebraicTopology (MackeyFunctor map_conj_one_eq map_conj_inf_map_conj_inv_eq)

namespace PaperLib.AlgebraicTopology.Equivariant

universe u u₁ u₂ v₁ w

section PullbackAux

variable {H : Type u₁} [Group H] {G : Type u₂} [Group G]

/-- Pushing subgroup conjugation along a group homomorphism `φ : H →* G`. -/
private lemma map_hom_conj (φ : H →* G) (K L : Subgroup H) (g : H)
    (h : K.map (MulAut.conj g).toMonoidHom = L) :
    (K.map φ).map (MulAut.conj (φ g)).toMonoidHom = L.map φ := by
  rw [← h, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

private noncomputable def mapInjectiveDoubleCosetEquiv (φ : H →* G)
    (hφ : Function.Injective φ) {A B C : Subgroup H} :
    DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C) ≃
      DoubleCoset.Quotient ((B.map φ).subgroupOf (C.map φ) : Set (C.map φ))
        ((A.map φ).subgroupOf (C.map φ) : Set (C.map φ)) := by
  let eC := Subgroup.equivMapOfInjective C φ hφ
  have hmem : ∀ (S : Subgroup H) (c : C),
      c ∈ S.subgroupOf C ↔ eC c ∈ (S.map φ).subgroupOf (C.map φ) := fun S c ↦ by
    change (c : H) ∈ S ↔ φ (c : H) ∈ S.map φ
    simp [Subgroup.mem_map, hφ.eq_iff]
  refine Equiv.ofBijective
    (Quotient.lift (fun c : C ↦ DoubleCoset.mk _ _ (eC c)) fun _ _ hr ↦ by
      obtain ⟨b, hb, a, ha, heq⟩ := DoubleCoset.eq.mp (Quotient.sound hr)
      exact DoubleCoset.eq.mpr ⟨eC b, (hmem B b).mp hb, eC a, (hmem A a).mp ha,
        by rw [← map_mul, ← map_mul, heq]⟩)
    ⟨?_, ?_⟩
  · refine fun D₁ D₂ ↦ Quotient.inductionOn₂' D₁ D₂ fun _ _ hD ↦ ?_
    obtain ⟨b, hb, a, ha, heq⟩ := DoubleCoset.eq.mp hD
    exact DoubleCoset.eq.mpr ⟨eC.symm b, (hmem B _).mpr (by simpa using hb),
      eC.symm a, (hmem A _).mpr (by simpa using ha), eC.injective (by simpa [map_mul] using heq)⟩
  · exact fun D ↦ Quotient.inductionOn' D fun y ↦
      ⟨DoubleCoset.mk _ _ (eC.symm y), by change DoubleCoset.mk _ _ (eC (eC.symm y)) = _; simp⟩

private lemma congrObj_res {R : Type v₁} [Semiring R] [Finite G]
    (M : MackeyFunctor.{v₁, u₂, w} R G) {K K' L L' : Subgroup G}
    (hKL : K ≤ L) (hK'L' : K' ≤ L') (hK : K = K') (hL : L = L') :
    (M.congrObj hK).toLinearMap.comp (M.res hKL) =
      (M.res hK'L').comp (M.congrObj hL).toLinearMap := by
  subst hK hL; ext; simp

private lemma congrObj_tr {R : Type v₁} [Semiring R] [Finite G]
    (M : MackeyFunctor.{v₁, u₂, w} R G) {K K' L L' : Subgroup G}
    (hKL : K ≤ L) (hK'L' : K' ≤ L') (hK : K = K') (hL : L = L') :
    (M.congrObj hL).toLinearMap.comp (M.tr hKL) =
      (M.tr hK'L').comp (M.congrObj hK).toLinearMap := by
  subst hK hL; ext; simp

private lemma congrObj_conj {R : Type v₁} [Semiring R] [Finite G]
    (M : MackeyFunctor.{v₁, u₂, w} R G) {H₁ H₁' K₁ K₁' : Subgroup G} (g : G)
    (h : H₁.map (MulAut.conj g).toMonoidHom = K₁)
    (h' : H₁'.map (MulAut.conj g).toMonoidHom = K₁') (hH : H₁ = H₁') (hK : K₁ = K₁') :
    (M.congrObj hK).toLinearMap.comp (M.conj g h) =
      (M.conj g h').comp (M.congrObj hH).toLinearMap := by
  subst hH hK; ext; simp

/-- Conjugation maps on a Mackey functor depend only on the value of the conjugating element. -/
lemma mackeyConj_congr_elem {R : Type v₁} [Semiring R] [Finite G]
    (M : MackeyFunctor.{v₁, u₂, w} R G) {H₁ K₁ : Subgroup G} {g₁ g₂ : G} (hg : g₁ = g₂)
    (h₁ : H₁.map (MulAut.conj g₁).toMonoidHom = K₁)
    (h₂ : H₁.map (MulAut.conj g₂).toMonoidHom = K₁) : M.conj g₁ h₁ = M.conj g₂ h₂ := by
  subst hg; rfl

/-- Double-coset Mackey decomposition along subgroups pushed forward by an injective
`φ : H →* G`. -/
theorem mackeyPullback_mackey {R : Type v₁} [Semiring R] [Finite H] [Finite G]
    (φ : H →* G) (hφ : Function.Injective φ) (M : MackeyFunctor.{v₁, u₂, w} R G)
    {A B C : Subgroup H} (hAC : A ≤ C) (hBC : B ≤ C) :
    (M.res (Subgroup.map_mono hBC : B.map φ ≤ C.map φ)).comp
        (M.tr (Subgroup.map_mono hAC : A.map φ ≤ C.map φ)) =
      ∑ᶠ D : DoubleCoset.Quotient
          (B.subgroupOf C : Set C) (A.subgroupOf C : Set C),
        (M.tr (Subgroup.map_mono (inf_le_left :
            B ⊓ A.map (MulAut.conj ((Quotient.out D : C) : H)).toMonoidHom ≤ B))).comp
          ((M.conj (φ ((Quotient.out D : C) : H))
              (show ((A ⊓ B.map (MulAut.conj ((Quotient.out D : C) : H)⁻¹).toMonoidHom).map
                    φ).map (MulAut.conj (φ ((Quotient.out D : C) : H))).toMonoidHom =
                  (B ⊓ A.map (MulAut.conj ((Quotient.out D : C) : H)).toMonoidHom).map φ by
                rw [← map_conj_inf_map_conj_inv_eq A B _, Subgroup.map_map, Subgroup.map_map]
                congr 1; ext x; simp [MulAut.conj_apply])).comp
            (M.res (Subgroup.map_mono (inf_le_left :
              A ⊓ B.map (MulAut.conj ((Quotient.out D : C) : H)⁻¹).toMonoidHom ≤ A)))) := by
  classical
  let e := mapInjectiveDoubleCosetEquiv φ hφ (A := A) (B := B) (C := C)
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C))
  let _ := Fintype.ofFinite (DoubleCoset.Quotient
    ((B.map φ).subgroupOf (C.map φ) : Set (C.map φ))
    ((A.map φ).subgroupOf (C.map φ) : Set (C.map φ)))
  let r : _ → C.map φ := fun D' ↦
    ⟨φ ((Quotient.out (e.symm D') : C) : H), Subgroup.mem_map_of_mem φ (Quotient.out (e.symm D')).2⟩
  have hr : ∀ D', DoubleCoset.mk ((B.map φ).subgroupOf (C.map φ))
      ((A.map φ).subgroupOf (C.map φ)) (r D') = D' := fun D' ↦ by
    change e (DoubleCoset.mk _ _ (Quotient.out (e.symm D'))) = D'
    rw [DoubleCoset.out_eq', e.apply_symm_apply]
  rw [M.res_comp_tr_eq_finsum_transversal (Subgroup.map_mono hAC) (Subgroup.map_mono hBC) r hr,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← e.sum_comp]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  set s : H := (Quotient.out D : C).1
  have hrs : (r (e D) : G) = φ s := by
    change φ ((Quotient.out (e.symm (e D)) : C) : H) = _; rw [e.symm_apply_apply]
  have hdom : (A ⊓ B.map (MulAut.conj s⁻¹).toMonoidHom).map φ =
      A.map φ ⊓ (B.map φ).map (MulAut.conj (φ s)⁻¹).toMonoidHom := by
    rw [Subgroup.map_inf_eq _ _ φ hφ, ← map_hom_conj φ B _ s⁻¹ rfl, map_inv]
  have hcod : (B ⊓ A.map (MulAut.conj s).toMonoidHom).map φ =
      B.map φ ⊓ (A.map φ).map (MulAut.conj (φ s)).toMonoidHom := by
    rw [Subgroup.map_inf_eq _ _ φ hφ, map_hom_conj φ A _ s rfl]
  have hres : M.res (inf_le_left : _ ≤ A.map φ) = (M.congrObj hdom).toLinearMap.comp
      (M.res (Subgroup.map_mono (inf_le_left : A ⊓ B.map (MulAut.conj s⁻¹).toMonoidHom ≤ A))) := by
    simpa using (congrObj_res M (Subgroup.map_mono inf_le_left) inf_le_left hdom rfl).symm
  have htr : M.tr (Subgroup.map_mono (inf_le_left : B ⊓ A.map (MulAut.conj s).toMonoidHom ≤ B)) =
      (M.tr inf_le_left).comp (M.congrObj hcod).toLinearMap := by
    simpa using congrObj_tr M (Subgroup.map_mono inf_le_left) inf_le_left hcod rfl
  have hconj := congrObj_conj M (φ s) (map_hom_conj φ _ _ s (map_conj_inf_map_conj_inv_eq A B s))
    (map_conj_inf_map_conj_inv_eq (A.map φ) (B.map φ) (φ s)) hdom hcod
  rw [hrs, MackeyFunctor.mackeySummand_def, htr, hres]
  ext m
  exact congrArg (M.tr inf_le_left) (DFunLike.congr_fun hconj.symm (M.res _ m))

end PullbackAux

section PullbackDef

variable {R : Type v₁} [Semiring R] {H : Type u₁} [Group H] [Finite H]
  {G : Type u₂} [Group G] [Finite G]

/-- Pullback of a `G`-Mackey functor `M` along an injective homomorphism `φ : H →* G`:
`(mackeyPullback M φ hφ).obj K = M.obj (K.map φ)`. -/
@[expose] def mackeyPullback (M : MackeyFunctor.{v₁, u₂, w} R G) (φ : H →* G)
    (hφ : Function.Injective φ) : MackeyFunctor.{v₁, u₁, w} R H where
  obj K := M.obj (K.map φ)
  res h := M.res (Subgroup.map_mono h)
  tr h := M.tr (Subgroup.map_mono h)
  conj g h := M.conj (φ g)
    (by rw [← h, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply])
  res_refl K := M.res_refl (K.map φ)
  res_comp h₁ h₂ := M.res_comp (Subgroup.map_mono h₁) (Subgroup.map_mono h₂)
  tr_refl K := M.tr_refl (K.map φ)
  tr_comp h₁ h₂ := M.tr_comp (Subgroup.map_mono h₁) (Subgroup.map_mono h₂)
  conj_one K _ :=
    (mackeyConj_congr_elem M (map_one φ) _ (map_conj_one_eq _)).trans (M.conj_one (K.map φ) _)
  conj_mul g₁ g₂ h₁ h₂ h :=
    (M.conj_mul (φ g₁) (φ g₂)
      (by rw [← h₁, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply])
      (by rw [← h₂, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply])
      (by rw [← map_mul, ← h, Subgroup.map_map, Subgroup.map_map]
          congr 1; ext x; simp [MulAut.conj_apply])).trans
      (mackeyConj_congr_elem M (map_mul φ g₂ g₁).symm _ _)
  conj_mem hg _ := M.conj_mem (Subgroup.mem_map_of_mem φ hg) _
  conj_res g hKL hK hL hK'L' := M.conj_res (φ g) (Subgroup.map_mono hKL)
    (by rw [← hK, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply])
    (by rw [← hL, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply])
    (Subgroup.map_mono hK'L')
  conj_tr g hKL hK hL hK'L' := M.conj_tr (φ g) (Subgroup.map_mono hKL)
    (by rw [← hK, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply])
    (by rw [← hL, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply])
    (Subgroup.map_mono hK'L')
  mackey hAC hBC := mackeyPullback_mackey φ hφ M hAC hBC

/-- Underlying module of `(mackeyPullback M φ hφ).obj K` is `M.obj (K.map φ)`. -/
theorem mackeyPullback_obj (M : MackeyFunctor.{v₁, u₂, w} R G) (φ : H →* G)
    (hφ : Function.Injective φ) (K : Subgroup H) :
    (mackeyPullback M φ hφ).obj K = M.obj (K.map φ) := rfl

/-- Restriction on `mackeyPullback M φ hφ` acts as `M.res` on image subgroups. -/
@[simp, grind =] theorem mackeyPullback_res_apply (M : MackeyFunctor.{v₁, u₂, w} R G) (φ : H →* G)
    (hφ : Function.Injective φ) {K L : Subgroup H} (h : K ≤ L)
    (x : (mackeyPullback M φ hφ).obj L) :
    (mackeyPullback M φ hφ).res h x = M.res (Subgroup.map_mono h) x := rfl

/-- Transfer on `mackeyPullback M φ hφ` acts as `M.tr` on image subgroups. -/
@[simp, grind =] theorem mackeyPullback_tr_apply (M : MackeyFunctor.{v₁, u₂, w} R G) (φ : H →* G)
    (hφ : Function.Injective φ) {K L : Subgroup H} (h : K ≤ L)
    (x : (mackeyPullback M φ hφ).obj K) :
    (mackeyPullback M φ hφ).tr h x = M.tr (Subgroup.map_mono h) x := rfl

/-- Conjugation on `mackeyPullback M φ hφ` acts as `M.conj (φ g)` on image subgroups. -/
@[simp, grind =] theorem mackeyPullback_conj_apply (M : MackeyFunctor.{v₁, u₂, w} R G)
    (φ : H →* G) (hφ : Function.Injective φ) {K L : Subgroup H} (g : H)
    (h : K.map (MulAut.conj g).toMonoidHom = L) (x : (mackeyPullback M φ hφ).obj K) :
    (mackeyPullback M φ hφ).conj g h x = M.conj (φ g)
      (by rw [← h, Subgroup.map_map, Subgroup.map_map]; congr 1; ext y; simp [MulAut.conj_apply])
      x := rfl

/-- Action of Mackey functor pullback along an injective `φ : H →* G` on morphisms. -/
@[expose] def mackeyPullbackHom {M N : MackeyFunctor.{v₁, u₂, w} R G} (η : M ⟶ N) (φ : H →* G)
    (hφ : Function.Injective φ) : mackeyPullback M φ hφ ⟶ mackeyPullback N φ hφ :=
  ⟨fun K ↦ η.app (K.map φ), fun h ↦ η.naturality_res (Subgroup.map_mono h),
    fun h ↦ η.naturality_tr (Subgroup.map_mono h),
    fun g h ↦ η.naturality_conj (φ g)
      (by rw [← h, Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply])⟩

/-- Component of `mackeyPullbackHom η φ hφ` at `K` is `η.app (K.map φ)`. -/
@[simp, grind =] theorem mackeyPullbackHom_app {M N : MackeyFunctor.{v₁, u₂, w} R G} (η : M ⟶ N)
    (φ : H →* G) (hφ : Function.Injective φ) (K : Subgroup H) :
    (mackeyPullbackHom η φ hφ).app K = η.app (K.map φ) := rfl

/-- Pullback sends the identity morphism to the identity morphism. -/
@[simp] theorem mackeyPullbackHom_id (M : MackeyFunctor.{v₁, u₂, w} R G) (φ : H →* G)
    (hφ : Function.Injective φ) :
    mackeyPullbackHom (𝟙 M) φ hφ = 𝟙 (mackeyPullback M φ hφ) :=
  MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)

/-- Pullback preserves composition of Mackey functor morphisms. -/
@[simp] theorem mackeyPullbackHom_comp {M N P : MackeyFunctor.{v₁, u₂, w} R G}
    (η : M ⟶ N) (θ : N ⟶ P) (φ : H →* G) (hφ : Function.Injective φ) :
    mackeyPullbackHom (η ≫ θ) φ hφ = mackeyPullbackHom η φ hφ ≫ mackeyPullbackHom θ φ hφ :=
  MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)

end PullbackDef

section PullbackFunctor

/-- Functor `MackeyFunctor R G ⥤ MackeyFunctor R H` given by pullback along an injective
homomorphism `φ : H →* G`. -/
@[expose] def mackeyPullbackFunctor (R : Type v₁) [Semiring R]
    {H : Type u₁} [Group H] [Finite H] {G : Type u₂} [Group G] [Finite G]
    (φ : H →* G) (hφ : Function.Injective φ) :
    MackeyFunctor.{v₁, u₂, w} R G ⥤ MackeyFunctor.{v₁, u₁, w} R H where
  obj M := mackeyPullback M φ hφ
  map η := mackeyPullbackHom η φ hφ
  map_id M := mackeyPullbackHom_id M φ hφ
  map_comp η θ := mackeyPullbackHom_comp η θ φ hφ

end PullbackFunctor

section PullbackIso

variable {R : Type v₁} [Semiring R] {H : Type u₁} [Group H] [Finite H]
  {G : Type u₂} [Group G] [Finite G]

/-- Naturality isomorphism `mackeyPullback M φ hφ ≅ mackeyPullback M ψ hψ` whenever `φ = ψ`. -/
def mackeyPullbackCongr (M : MackeyFunctor.{v₁, u₂, w} R G) {φ ψ : H →* G}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (h : φ = ψ) :
    mackeyPullback M φ hφ ≅ mackeyPullback M ψ hψ := by
  subst h; exact Iso.refl _

/-- Construct an isomorphism of `H`-Mackey functors from levelwise `R`-linear equivalences. -/
@[expose] def mackeyMkIsoOfCongr {M N : MackeyFunctor.{v₁, u₁, w} R H}
    (e : ∀ K, M.obj K ≃ₗ[R] N.obj K)
    (hres : ∀ {K L} (h : K ≤ L),
      (e K).toLinearMap.comp (M.res h) = (N.res h).comp (e L).toLinearMap)
    (htr : ∀ {K L} (h : K ≤ L),
      (e L).toLinearMap.comp (M.tr h) = (N.tr h).comp (e K).toLinearMap)
    (hconj : ∀ {K L} (g : H) (h : K.map (MulAut.conj g).toMonoidHom = L),
      (e L).toLinearMap.comp (M.conj g h) = (N.conj g h).comp (e K).toLinearMap) : M ≅ N where
  hom := ⟨fun K ↦ (e K).toLinearMap, @hres, @htr, @hconj⟩
  inv := ⟨fun K ↦ (e K).symm.toLinearMap,
    fun {K L} h ↦ LinearMap.ext fun x ↦ (e K).injective <| by
      simpa using (DFunLike.congr_fun (hres h) ((e L).symm x)).symm,
    fun {K L} h ↦ LinearMap.ext fun x ↦ (e L).injective <| by
      simpa using (DFunLike.congr_fun (htr h) ((e K).symm x)).symm,
    fun {K L} g h ↦ LinearMap.ext fun x ↦ (e L).injective <| by
      simpa using (DFunLike.congr_fun (hconj g h) ((e K).symm x)).symm⟩
  hom_inv_id :=
    MackeyFunctor.Hom.ext (funext fun K ↦ LinearMap.ext fun x ↦ (e K).symm_apply_apply x)
  inv_hom_id :=
    MackeyFunctor.Hom.ext (funext fun K ↦ LinearMap.ext fun x ↦ (e K).apply_symm_apply x)

/-- Canonical isomorphism `mackeyPullback M (MonoidHom.id G) injective_id ≅ M`. -/
def mackeyPullbackIdIso (M : MackeyFunctor.{v₁, u₂, w} R G) :
    mackeyPullback M (MonoidHom.id G) Function.injective_id ≅ M :=
  mackeyMkIsoOfCongr (fun K ↦ M.congrObj (Subgroup.map_id K))
    (fun h ↦ congrObj_res M (Subgroup.map_mono h) h (Subgroup.map_id _) (Subgroup.map_id _))
    (fun h ↦ congrObj_tr M (Subgroup.map_mono h) h (Subgroup.map_id _) (Subgroup.map_id _))
    (fun g h ↦
      congrObj_conj M g (map_hom_conj _ _ _ g h) h (Subgroup.map_id _) (Subgroup.map_id _))

/-- Canonical composition isomorphism for iterated Mackey functor pullback along `φ : F →* H` and
`ψ : H →* G`. -/
def mackeyPullbackCompIso {F : Type u} [Group F] [Finite F]
    (M : MackeyFunctor.{v₁, u₂, w} R G) (φ : F →* H) (hφ : Function.Injective φ)
    (ψ : H →* G) (hψ : Function.Injective ψ) :
    mackeyPullback (mackeyPullback M ψ hψ) φ hφ ≅ mackeyPullback M (ψ.comp φ) (hψ.comp hφ) :=
  mackeyMkIsoOfCongr (fun K ↦ M.congrObj (Subgroup.map_map K ψ φ))
    (fun h ↦ congrObj_res M (Subgroup.map_mono (Subgroup.map_mono h)) (Subgroup.map_mono h)
      (Subgroup.map_map _ ψ φ) (Subgroup.map_map _ ψ φ))
    (fun h ↦ congrObj_tr M (Subgroup.map_mono (Subgroup.map_mono h)) (Subgroup.map_mono h)
      (Subgroup.map_map _ ψ φ) (Subgroup.map_map _ ψ φ))
    (fun g h ↦ congrObj_conj M (ψ (φ g)) (map_hom_conj ψ _ _ (φ g) (map_hom_conj φ _ _ g h))
      (map_hom_conj (ψ.comp φ) _ _ g h) (Subgroup.map_map _ ψ φ) (Subgroup.map_map _ ψ φ))

/-- Canonical isomorphism between `mackeyPullback (const R G A) φ hφ` and `const R H A`. -/
@[expose] noncomputable def mackeyPullbackConstIso (φ : H →* G) (hφ : Function.Injective φ)
    (A : Type w) [AddCommMonoid A] [Module R A] :
    mackeyPullback (MackeyFunctor.const R G A) φ hφ ≅ MackeyFunctor.const R H A :=
  mackeyMkIsoOfCongr (fun _ ↦ LinearEquiv.refl R A) (fun _ ↦ rfl)
    (fun {K L} _ ↦ LinearMap.ext fun a ↦ by
      change (K.map φ).relIndex (L.map φ) • a = K.relIndex L • a
      rw [Subgroup.relIndex_map_map_of_injective K L hφ]) (fun _ _ ↦ rfl)

/-- Forward component of `mackeyPullbackConstIso` at `K` is `LinearMap.id`. -/
@[simp, grind =] theorem mackeyPullbackConstIso_hom_app (φ : H →* G) (hφ : Function.Injective φ)
    (A : Type w) [AddCommMonoid A] [Module R A] (K : Subgroup H) :
    (mackeyPullbackConstIso (R := R) φ hφ A).hom.app K = LinearMap.id := rfl

/-- Inverse component of `mackeyPullbackConstIso` at `K` is `LinearMap.id`. -/
@[simp, grind =] theorem mackeyPullbackConstIso_inv_app (φ : H →* G) (hφ : Function.Injective φ)
    (A : Type w) [AddCommMonoid A] [Module R A] (K : Subgroup H) :
    (mackeyPullbackConstIso (R := R) φ hφ A).inv.app K = LinearMap.id := rfl

/-- Pulling back a cohomological `G`-Mackey functor along an injective `φ : H →* G` yields a
cohomological `H`-Mackey functor. -/
theorem isCohomological_mackeyPullback {M : MackeyFunctor.{v₁, u₂, w} R G}
    (hM : M.IsCohomological) (φ : H →* G) (hφ : Function.Injective φ) :
    (mackeyPullback M φ hφ).IsCohomological := fun K L hKL ↦ by
  have h := hM (Subgroup.map_mono hKL : K.map φ ≤ L.map φ)
  rwa [Subgroup.relIndex_map_map_of_injective K L hφ] at h

end PullbackIso

end PaperLib.AlgebraicTopology.Equivariant
