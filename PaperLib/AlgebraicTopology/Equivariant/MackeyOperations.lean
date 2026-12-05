module

public import PaperLib.AlgebraicTopology.Equivariant.MackeyFunctor

/-!
# Restriction, Weyl-Trivial Induction, and Shift Kernels on Mackey Functors

Subgroup restriction `MackeyFunctor.restrict`, Weyl-triviality `MackeyFunctor.IsWeylTrivial`,
conjugation endomorphisms `MackeyFunctor.conjEndHom`, subgroup induction `MackeyFunctor.ind` on
finite commutative groups, adjunction unit `MackeyFunctor.toIndRestrict`, comparable-subgroup
object equivalences, and cyclic `1 - γ` shift-kernel identifications.

## Main declarations

- `restrict`, `restrictHom`, `restrictTopEquiv`, `IsCohomological.restrict`: restriction to
  `H ≤ G`, functoriality, top value, and cohomologicality.
- `IsWeylTrivial`, `IsWeylTrivial.conj_eq_congrObj`, `IsWeylTrivial.restrict`,
  `isWeylTrivial_const`, `isWeylTrivial_topSkyscraper`, `conjEndHom`: Weyl-trivial Mackey functors
  and conjugation endomorphisms.
- `projCoset`, `ind`, `indHom`, `toIndRestrict`, `indObjEquivOfLe`, `indObjEquivOfGe`,
  `indObjTopEquiv`, `indRestrictObjEquivOfLe`, `indRestrictObjEquivOfGe`, `indRestrictObjTopEquiv`:
  induction on finite commutative groups, adjunction unit, and object equivalences.
- `indShiftEnd`, `kerIdSubIndShiftEndEquiv`, `kerIdSubIndShiftEndTopEquiv`,
  `kerIdSubIndShiftEndEquivTop`, `exists_nontrivial_isWeylTrivial`,
  `exists_nontrivial_not_isWeylTrivial`, `exists_nontrivial_kerIdSubIndShiftEndEquiv`: shift
  endomorphisms, kernel identifications for `Subgroup.zpowers g = ⊤`, and `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Pointwise
universe v u w

namespace AlgebraicTopology
namespace MackeyFunctor

section Aux
variable {R : Type v} [Semiring R] {G : Type u} [Group G] [Finite G]
variable (M : MackeyFunctor.{v, u, w} R G)

private lemma congrObj_trans_apply {J K L : Subgroup G} (h₁ : J = K) (h₂ : K = L) (m : M.obj J) :
    M.congrObj h₂ (M.congrObj h₁ m) = M.congrObj (h₁.trans h₂) m := by subst h₁ h₂; simp

private lemma congrObj_comp_res {K K' L L' : Subgroup G} (hKL : K ≤ L) (hK'L' : K' ≤ L')
    (hK : K = K') (hL : L = L') : (M.congrObj hK).toLinearMap.comp (M.res hKL) =
      (M.res hK'L').comp (M.congrObj hL).toLinearMap := by subst hK hL; ext; simp

private lemma congrObj_comp_tr {K K' L L' : Subgroup G} (hKL : K ≤ L) (hK'L' : K' ≤ L')
    (hK : K = K') (hL : L = L') : (M.congrObj hL).toLinearMap.comp (M.tr hKL) =
      (M.tr hK'L').comp (M.congrObj hK).toLinearMap := by subst hK hL; ext; simp

private lemma congrObj_comp_conj {H H' K K' : Subgroup G} (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (h' : H'.map (MulAut.conj g).toMonoidHom = K')
    (hH : H = H') (hK : K = K') : (M.congrObj hK).toLinearMap.comp (M.conj g h) =
      (M.conj g h').comp (M.congrObj hH).toLinearMap := by subst hH hK; ext; simp
end Aux

section SubgroupAux
variable {G : Type u} [Group G]

/-- Pushing subgroup conjugation inside `H ≤ G` along `H.subtype` yields conjugation in `G`. -/
private lemma map_subtype_conj {H : Subgroup G} (K L : Subgroup H) (g : H)
    (h : K.map (MulAut.conj g).toMonoidHom = L) :
    (K.map H.subtype).map (MulAut.conj (g : G)).toMonoidHom = L.map H.subtype := by
  rw [← h, Subgroup.map_map, Subgroup.map_map]; rfl

private noncomputable def mapSubtypeDoubleCosetEquiv {H : Subgroup G} {A B C : Subgroup H} :
    DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C) ≃ DoubleCoset.Quotient
      ((B.map H.subtype).subgroupOf (C.map H.subtype) : Set (C.map H.subtype))
      ((A.map H.subtype).subgroupOf (C.map H.subtype) : Set (C.map H.subtype)) := by
  let eC := Subgroup.equivMapOfInjective C H.subtype H.subtype_injective
  have hmem : ∀ (S : Subgroup H) (c : C), c ∈ S.subgroupOf C ↔
      eC c ∈ (S.map H.subtype).subgroupOf (C.map H.subtype) := fun S c ↦ by
    change (c : H) ∈ S ↔ ((c : H) : G) ∈ S.map H.subtype; simp
  refine Equiv.ofBijective
    (Quotient.lift (fun c : C ↦ DoubleCoset.mk _ _ (eC c)) fun _ _ hrel ↦ by
      obtain ⟨b, hb, a, ha, heq⟩ := DoubleCoset.eq.mp (Quotient.sound hrel)
      exact DoubleCoset.eq.mpr ⟨eC b, (hmem B b).mp hb, eC a, (hmem A a).mp ha,
        by rw [← map_mul, ← map_mul, heq]⟩) ⟨?_, ?_⟩
  · refine fun D₁ D₂ ↦ Quotient.inductionOn₂' D₁ D₂ fun _ _ hD ↦ ?_
    obtain ⟨b, hb, a, ha, heq⟩ := DoubleCoset.eq.mp hD
    exact DoubleCoset.eq.mpr ⟨eC.symm b, (hmem B _).mpr (by simpa using hb),
      eC.symm a, (hmem A _).mpr (by simpa using ha), eC.injective (by simpa [map_mul] using heq)⟩
  · exact fun D ↦ Quotient.inductionOn' D fun y ↦
      ⟨DoubleCoset.mk _ _ (eC.symm y), by change DoubleCoset.mk _ _ (eC (eC.symm y)) = _; simp⟩
end SubgroupAux

section RestrictAndWeyl
variable {R : Type v} [Semiring R] {G : Type u} [Group G] [Finite G]

/-- Double-coset Mackey decomposition along subgroups of `H ≤ G` mapped via `H.subtype`. -/
theorem restrict_mackey (M : MackeyFunctor.{v, u, w} R G) (H : Subgroup G)
    {A B C : Subgroup H} (hAC : A ≤ C) (hBC : B ≤ C) :
    (M.res (Subgroup.map_mono hBC)).comp (M.tr (Subgroup.map_mono hAC)) =
      ∑ᶠ D : DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C),
        (M.tr (Subgroup.map_mono (inf_le_left :
            B ⊓ A.map (MulAut.conj ((Quotient.out D : C) : H)).toMonoidHom ≤ B))).comp
          ((M.conj (((Quotient.out D : C) : H) : G)
              (show ((A ⊓ B.map (MulAut.conj ((Quotient.out D : C) : H)⁻¹).toMonoidHom).map
                    H.subtype).map (MulAut.conj (((Quotient.out D : C) : H) : G)).toMonoidHom =
                  (B ⊓ A.map (MulAut.conj ((Quotient.out D : C) : H)).toMonoidHom).map H.subtype by
                rw [← map_conj_inf_map_conj_inv_eq A B _,
                  Subgroup.map_map, Subgroup.map_map]; rfl)).comp
            (M.res (Subgroup.map_mono (inf_le_left :
              A ⊓ B.map (MulAut.conj ((Quotient.out D : C) : H)⁻¹).toMonoidHom ≤ A)))) := by
  classical
  let e := mapSubtypeDoubleCosetEquiv (H := H) (A := A) (B := B) (C := C)
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C))
  let _ := Fintype.ofFinite (DoubleCoset.Quotient
    ((B.map H.subtype).subgroupOf (C.map H.subtype) : Set (C.map H.subtype))
    ((A.map H.subtype).subgroupOf (C.map H.subtype) : Set (C.map H.subtype)))
  let r : _ → C.map H.subtype := fun D' ↦
    ⟨((Quotient.out (e.symm D') : C) : G), Subgroup.mem_map_of_mem _ (Quotient.out (e.symm D')).2⟩
  have hr : ∀ D', DoubleCoset.mk ((B.map H.subtype).subgroupOf (C.map H.subtype))
      ((A.map H.subtype).subgroupOf (C.map H.subtype)) (r D') = D' := fun D' ↦ by
    change e (DoubleCoset.mk _ _ (Quotient.out (e.symm D'))) = D'
    rw [DoubleCoset.out_eq', e.apply_symm_apply]
  have hinf : ∀ X Y : Subgroup H, (X ⊓ Y).map H.subtype = X.map H.subtype ⊓ Y.map H.subtype :=
    fun X Y ↦ Subgroup.map_inf_eq X Y H.subtype H.subtype_injective
  rw [M.res_comp_tr_eq_finsum_transversal (Subgroup.map_mono hAC) (Subgroup.map_mono hBC) r hr,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← e.sum_comp]
  refine Finset.sum_congr rfl fun D _ ↦ ?_; set s : H := (Quotient.out D : C).1
  have hrs : (r (e D) : G) = (s : G) := by
    change (((Quotient.out (e.symm (e D)) : C) : H) : G) = _; rw [e.symm_apply_apply]
  have hdom : (A ⊓ B.map (MulAut.conj s⁻¹).toMonoidHom).map H.subtype =
      A.map H.subtype ⊓ (B.map H.subtype).map (MulAut.conj (s : G)⁻¹).toMonoidHom := by
    rw [hinf, ← map_subtype_conj B _ s⁻¹ rfl]; rfl
  have hcod : (B ⊓ A.map (MulAut.conj s).toMonoidHom).map H.subtype =
      B.map H.subtype ⊓ (A.map H.subtype).map (MulAut.conj (s : G)).toMonoidHom := by
    rw [hinf, map_subtype_conj A _ s rfl]
  have hres : M.res (inf_le_left : _ ≤ A.map H.subtype) = (M.congrObj hdom).toLinearMap.comp
      (M.res (Subgroup.map_mono (inf_le_left : A ⊓ B.map (MulAut.conj s⁻¹).toMonoidHom ≤ A))) := by
    simpa using (congrObj_comp_res M (Subgroup.map_mono inf_le_left) inf_le_left hdom rfl).symm
  have htr :
      M.tr (Subgroup.map_mono (inf_le_left : B ⊓ A.map (MulAut.conj s).toMonoidHom ≤ B)) =
      (M.tr inf_le_left).comp (M.congrObj hcod).toLinearMap := by
    simpa using congrObj_comp_tr M (Subgroup.map_mono inf_le_left) inf_le_left hcod rfl
  have hconj := congrObj_comp_conj M (s : G)
    (map_subtype_conj _ _ s (map_conj_inf_map_conj_inv_eq A B s))
    (map_conj_inf_map_conj_inv_eq (A.map H.subtype) (B.map H.subtype) (s : G)) hdom hcod
  rw [hrs, mackeySummand_def, htr, hres]
  ext m; exact congrArg (M.tr inf_le_left) (DFunLike.congr_fun hconj.symm (M.res _ m))

/-- Restriction of a `G`-Mackey functor `M` to `H ≤ G`:
`(M.restrict H).obj K = M.obj (K.map H.subtype)`. -/
def restrict (M : MackeyFunctor.{v, u, w} R G) (H : Subgroup G) : MackeyFunctor.{v, u, w} R H where
  obj K := M.obj (K.map H.subtype)
  res h := M.res (Subgroup.map_mono h)
  tr h := M.tr (Subgroup.map_mono h)
  conj g h := M.conj (g : G) (by rw [← h, Subgroup.map_map, Subgroup.map_map]; rfl)
  res_refl K := M.res_refl (K.map H.subtype)
  res_comp h₁ h₂ := M.res_comp (Subgroup.map_mono h₁) (Subgroup.map_mono h₂)
  tr_refl K := M.tr_refl (K.map H.subtype)
  tr_comp h₁ h₂ := M.tr_comp (Subgroup.map_mono h₁) (Subgroup.map_mono h₂)
  conj_one K _ := M.conj_one (K.map H.subtype) (map_conj_one_eq _)
  conj_mul g₁ g₂ h₁ h₂ h := M.conj_mul (g₁ : G) (g₂ : G)
    (by rw [← h₁, Subgroup.map_map, Subgroup.map_map]; rfl)
    (by rw [← h₂, Subgroup.map_map, Subgroup.map_map]; rfl)
    (by rw [← h, Subgroup.map_map, Subgroup.map_map]; rfl)
  conj_mem hg _ := M.conj_mem (Subgroup.mem_map_of_mem H.subtype hg) _
  conj_res g hKL hK hL hK'L' := M.conj_res (g : G) (Subgroup.map_mono hKL)
    (by rw [← hK, Subgroup.map_map, Subgroup.map_map]; rfl)
    (by rw [← hL, Subgroup.map_map, Subgroup.map_map]; rfl) (Subgroup.map_mono hK'L')
  conj_tr g hKL hK hL hK'L' := M.conj_tr (g : G) (Subgroup.map_mono hKL)
    (by rw [← hK, Subgroup.map_map, Subgroup.map_map]; rfl)
    (by rw [← hL, Subgroup.map_map, Subgroup.map_map]; rfl) (Subgroup.map_mono hK'L')
  mackey hAC hBC := restrict_mackey M H hAC hBC

/-- Action of subgroup restriction to `H ≤ G` on morphisms of Mackey functors. -/
def restrictHom {M N : MackeyFunctor.{v, u, w} R G} (η : Hom M N) (H : Subgroup G) :
    Hom (M.restrict H) (N.restrict H) :=
  ⟨fun K ↦ η.app (K.map H.subtype), fun h ↦ η.naturality_res (Subgroup.map_mono h),
    fun h ↦ η.naturality_tr (Subgroup.map_mono h),
    fun g h ↦ η.naturality_conj (g : G) (by rw [← h, Subgroup.map_map, Subgroup.map_map]; rfl)⟩

/-- Canonical `R`-linear equivalence `(M.restrict H).obj ⊤ ≃ₗ[R] M.obj H`. -/
def restrictTopEquiv (M : MackeyFunctor.{v, u, w} R G) (H : Subgroup G) :
    (M.restrict H).obj ⊤ ≃ₗ[R] M.obj H :=
  M.congrObj ((Subgroup.map_top H.subtype).trans H.range_subtype)

section RestrictAPI
variable (M : MackeyFunctor.{v, u, w} R G) (H : Subgroup G)
/-- Underlying module of `(M.restrict H).obj K` is `M.obj (K.map H.subtype)`. -/
theorem restrict_obj (K : Subgroup H) : (M.restrict H).obj K = M.obj (K.map H.subtype) := rfl

@[simp, grind =] theorem restrict_res_apply {K L : Subgroup H} (h : K ≤ L)
    (x : (M.restrict H).obj L) : (M.restrict H).res h x = M.res (Subgroup.map_mono h) x := rfl

@[simp, grind =] theorem restrict_tr_apply {K L : Subgroup H} (h : K ≤ L)
    (x : (M.restrict H).obj K) : (M.restrict H).tr h x = M.tr (Subgroup.map_mono h) x := rfl

@[simp, grind =] theorem restrict_conj_apply {K L : Subgroup H} (g : H)
    (h : K.map (MulAut.conj g).toMonoidHom = L) (x : (M.restrict H).obj K) :
    (M.restrict H).conj g h x =
      M.conj (g : G) (by rw [← h, Subgroup.map_map, Subgroup.map_map]; rfl) x := rfl

@[simp, grind =] theorem restrictHom_id : restrictHom (Hom.id M) H = Hom.id (M.restrict H) := rfl

/-- Definitional formula for `M.restrictTopEquiv H` via `M.congrObj`. -/
theorem restrictTopEquiv_def :
    M.restrictTopEquiv H = M.congrObj ((Subgroup.map_top H.subtype).trans H.range_subtype) := rfl

@[simp, grind =] theorem restrictTopEquiv_apply (x : (M.restrict H).obj ⊤) :
    M.restrictTopEquiv H x = M.congrObj ((Subgroup.map_top H.subtype).trans H.range_subtype) x :=
  rfl

@[simp, grind =] theorem restrictTopEquiv_symm_apply (x : M.obj H) : (M.restrictTopEquiv H).symm x =
    (M.congrObj ((Subgroup.map_top H.subtype).trans H.range_subtype)).symm x := rfl
end RestrictAPI

@[simp, grind =] theorem restrictHom_app {M N : MackeyFunctor.{v, u, w} R G} (η : Hom M N)
    (H : Subgroup G) (K : Subgroup H) : (restrictHom η H).app K = η.app (K.map H.subtype) := rfl

@[simp, grind =] theorem restrictHom_comp {M N P : MackeyFunctor.{v, u, w} R G}
    (η : Hom M N) (θ : Hom N P) (H : Subgroup G) :
    restrictHom (η.comp θ) H = (restrictHom η H).comp (restrictHom θ H) := rfl

/-- Restriction of a cohomological Mackey functor to any subgroup `H ≤ G` is cohomological. -/
theorem IsCohomological.restrict {M : MackeyFunctor.{v, u, w} R G} (hM : M.IsCohomological)
    (H : Subgroup G) : (M.restrict H).IsCohomological := fun K L hKL ↦ by
  have h := hM (Subgroup.map_mono hKL : K.map H.subtype ≤ L.map H.subtype)
  rwa [Subgroup.relIndex_map_map_of_injective K L H.subtype_injective] at h

/-- A Mackey functor `M` is Weyl-trivial if every normalizer element `g` normalizing `K` acts as
`LinearMap.id` on `M(K)`. -/
def IsWeylTrivial (M : MackeyFunctor.{v, u, w} R G) : Prop :=
  ∀ (K : Subgroup G) (g : G) (h : K.map (MulAut.conj g).toMonoidHom = K), M.conj g h = LinearMap.id

@[simp, grind =] theorem isWeylTrivial_iff (M : MackeyFunctor.{v, u, w} R G) :
    M.IsWeylTrivial ↔ ∀ (K : Subgroup G) (g : G) (h : K.map (MulAut.conj g).toMonoidHom = K),
      M.conj g h = LinearMap.id := Iff.rfl

/-- Restriction of a Weyl-trivial Mackey functor to any subgroup `H ≤ G` is Weyl-trivial. -/
theorem IsWeylTrivial.restrict {M : MackeyFunctor.{v, u, w} R G} (hM : M.IsWeylTrivial)
    (H : Subgroup G) : (M.restrict H).IsWeylTrivial := fun K g h ↦ LinearMap.ext fun x ↦
  DFunLike.congr_fun ((isWeylTrivial_iff M).mp hM (K.map H.subtype) (g : G)
    (map_subtype_conj K K g h)) x

variable (R G) in
/-- The constant Mackey functor `const R G A` is Weyl-trivial. -/
theorem isWeylTrivial_const (A : Type w) [AddCommMonoid A] [Module R A] :
    (const R G A).IsWeylTrivial := fun _ g h ↦ LinearMap.ext fun a ↦ const_conj_apply R G A g h a

variable (R G) in
/-- The top-skyscraper Mackey functor `topSkyscraper R G A` is Weyl-trivial. -/
theorem isWeylTrivial_topSkyscraper (A : Type w) [AddCommMonoid A] [Module R A] :
    (topSkyscraper R G A).IsWeylTrivial := fun K g h ↦ by
  by_cases hK : K = ⊤
  · subst hK; exact (topSkyscraper R G A).conj_mem (Subgroup.mem_top g) h
  · have _ := subsingleton_topSkyscraper_obj R G A hK
    exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
end RestrictAndWeyl

section CommSubgroupAux
variable {G : Type u} [CommGroup G]

/-- In a commutative group `G`, conjugating any subgroup `K` by `g : G` fixes `K`. -/
private lemma map_conj_comm (K : Subgroup G) (g : G) :
    K.map (MulAut.conj g).toMonoidHom = K := by ext x; simp [MulAut.conj_apply]

private lemma inv_mul_right_quot_rel (a b q₀ : G) : (a⁻¹ * q₀)⁻¹ * (b⁻¹ * q₀) = (a⁻¹ * b)⁻¹ := by
  rw [mul_inv_rev, inv_inv, mul_comm b⁻¹ q₀, mul_assoc, mul_left_comm q₀⁻¹ a, inv_mul_cancel_left,
    mul_inv_rev, inv_inv, mul_comm]

private lemma quotientMulEquivOfEq_rfl_symm {N : Subgroup G} (q : G ⧸ N) :
    (QuotientGroup.quotientMulEquivOfEq (rfl : N = N)).symm q = q :=
  QuotientGroup.induction_on q fun _ ↦ rfl

/-- Canonical coset projection `G ⧸ (K ⊔ H) → G ⧸ (L ⊔ H)` induced by `K ≤ L`. -/
def projCoset {K L H : Subgroup G} (hKL : K ≤ L) : G ⧸ (K ⊔ H) → G ⧸ (L ⊔ H) :=
  QuotientGroup.map (K ⊔ H) (L ⊔ H) (MonoidHom.id G) (sup_le_sup_right hKL H)

/-- Definitional formula for `projCoset` via `QuotientGroup.map`. -/
theorem projCoset_def {K L H : Subgroup G} (hKL : K ≤ L) : projCoset (H := H) hKL =
    QuotientGroup.map (K ⊔ H) (L ⊔ H) (MonoidHom.id G) (sup_le_sup_right hKL H) := rfl

@[simp, grind =] theorem projCoset_mk {K L H : Subgroup G} (hKL : K ≤ L) (g : G) :
    projCoset (H := H) hKL (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

@[simp, grind =] theorem projCoset_one {K L H : Subgroup G} (hKL : K ≤ L) :
    projCoset (H := H) hKL 1 = 1 := rfl

private lemma projCoset_smul {K L H : Subgroup G} (hKL : K ≤ L) (g : G) (q : G ⧸ (K ⊔ H)) :
    projCoset hKL (g • q) = g • projCoset hKL q := QuotientGroup.induction_on q fun _ ↦ rfl

@[simp, grind =] theorem projCoset_refl (K H : Subgroup G) (q : G ⧸ (K ⊔ H)) :
    projCoset (H := H) (le_rfl : K ≤ K) q = q := QuotientGroup.induction_on q fun _ ↦ rfl

@[simp, grind =] theorem projCoset_comp {J K L H : Subgroup G} (hJK : J ≤ K) (hKL : K ≤ L)
    (q : G ⧸ (J ⊔ H)) : projCoset (H := H) hKL (projCoset hJK q) = projCoset (hJK.trans hKL) q :=
  QuotientGroup.induction_on q fun _ ↦ rfl

private noncomputable def fiberProjCosetEquiv {K L H : Subgroup G} (hKL : K ≤ L) (q : G ⧸ (L ⊔ H))
    (q₀ : G) (hq₀ : (QuotientGroup.mk q₀ : G ⧸ (L ⊔ H)) = q) :
    L ⧸ (K ⊔ (L ⊓ H)).subgroupOf L ≃ {x : G ⧸ (K ⊔ H) // projCoset hKL x = q} := by
  refine Equiv.ofBijective (Quotient.lift (fun l : L ↦
      ⟨(QuotientGroup.mk ((l : G)⁻¹ * q₀) : G ⧸ (K ⊔ H)), by
        rw [projCoset_mk, ← hq₀, QuotientGroup.eq]
        simpa [inv_mul_right_quot_rel (l : G) 1 q₀] using Subgroup.mem_sup_left l.2⟩)
      fun _ _ hrel ↦ Subtype.ext (QuotientGroup.eq.mpr <| by
        rw [inv_mul_right_quot_rel]
        exact (K ⊔ H).inv_mem (sup_le_sup_left inf_le_right K
          (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel))))) ⟨?_, ?_⟩
  · refine fun u₁ u₂ ↦ Quotient.inductionOn₂' u₁ u₂ fun l₁ l₂ hu ↦ QuotientGroup.eq.mpr ?_
    have hm := QuotientGroup.eq.mp (congrArg Subtype.val hu); rw [inv_mul_right_quot_rel] at hm
    obtain ⟨k, hk, h, hh, hkh⟩ := Subgroup.mem_sup.mp ((K ⊔ H).inv_mem hm)
    have hl₁₂ : (l₁ : G)⁻¹ * l₂ = k * h := by simpa only [inv_inv] using hkh.symm
    have hhL : h ∈ L := (show h = k⁻¹ * ((l₁ : G)⁻¹ * l₂) by rw [hl₁₂, inv_mul_cancel_left]) ▸
      L.mul_mem (L.inv_mem (hKL hk)) (L.mul_mem (L.inv_mem l₁.2) l₂.2)
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, hl₁₂]
    exact Subgroup.mul_mem_sup hk ⟨hhL, hh⟩
  · rintro ⟨x, hx⟩; refine QuotientGroup.induction_on x (fun g hx ↦ ?_) hx
    rw [projCoset_mk, ← hq₀] at hx
    obtain ⟨l, hl, h, hh, hlh⟩ := Subgroup.mem_sup.mp (QuotientGroup.eq.mp hx)
    refine ⟨QuotientGroup.mk ⟨l, hl⟩, Subtype.ext (QuotientGroup.eq.mpr ?_)⟩
    have hq_eq : q₀ = g * (l * h) := by rw [← mul_inv_cancel_left g q₀, ← hlh]
    have heq : (l⁻¹ * q₀)⁻¹ * g = h⁻¹ := by
      rw [hq_eq, mul_comm g (l * h), ← mul_assoc, inv_mul_cancel_left, mul_inv_rev,
        mul_right_comm, inv_mul_cancel, one_mul]
    rw [heq]; exact Subgroup.mem_sup_right (H.inv_mem hh)

private noncomputable def quotientCommDoubleCosetEquiv {A B C : Subgroup G} (hAC : A ≤ C)
    (hBC : B ≤ C) : DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C) ≃
      C ⧸ (A ⊔ B).subgroupOf C := by
  refine Equiv.ofBijective
    (Quotient.lift (fun c : C ↦ QuotientGroup.mk c) fun c₁ c₂ hrel ↦ ?_) ⟨?_, ?_⟩
  · obtain ⟨b, hb, a, ha, heq⟩ := DoubleCoset.eq.mp (Quotient.sound hrel)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      show (c₂ : G) = (b : G) * c₁ * a by simpa [Subgroup.coe_mul] using congrArg Subtype.val heq,
      mul_comm (b : G) c₁, mul_assoc, inv_mul_cancel_left, mul_comm]
    exact Subgroup.mul_mem_sup ha hb
  · refine fun D₁ D₂ ↦ Quotient.inductionOn₂' D₁ D₂ fun c₁ c₂ hD ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Subgroup.mem_sup.mp (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hD))
    refine DoubleCoset.eq.mpr ⟨⟨b, hBC hb⟩, hb, ⟨a, hAC ha⟩, ha, Subtype.ext ?_⟩
    have hc₂ : (c₂ : G) = (c₁ : G) * (a * b) := by
      rw [← mul_inv_cancel_left (c₁ : G) c₂, ← Subgroup.coe_inv, ← Subgroup.coe_mul, ← hab]
    simpa [Subgroup.coe_mul, mul_assoc, mul_comm, mul_left_comm] using hc₂
  · exact fun q ↦ QuotientGroup.induction_on q fun c ↦ ⟨DoubleCoset.mk _ _ c, rfl⟩

private noncomputable def supModularityQuotientEquiv {P Q S C : Subgroup G}
    (hQS : Q ≤ S) (hSC : S ≤ C) : S ⧸ ((P ⊓ S) ⊔ Q).subgroupOf S ≃
      (P ⊔ S).subgroupOf C ⧸ ((P ⊔ Q).subgroupOf C).subgroupOf ((P ⊔ S).subgroupOf C) := by
  let N_PS := (P ⊔ S).subgroupOf C; let N_PQ := (P ⊔ Q).subgroupOf C
  let f : S →* N_PS ⧸ N_PQ.subgroupOf N_PS := (QuotientGroup.mk' (N_PQ.subgroupOf N_PS)).comp
    ⟨⟨fun s ↦ ⟨⟨(s : G), hSC s.2⟩, Subgroup.mem_sup_right s.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hker : f.ker = ((P ⊓ S) ⊔ Q).subgroupOf S := by
    ext s; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_sup,
      Subgroup.mem_inf, f, N_PQ]
    exact ⟨fun ⟨p, hp, q, hq, hpq⟩ ↦ ⟨p, ⟨hp, (show p = (s : G) * q⁻¹ by
        rw [← hpq, mul_inv_cancel_right]) ▸ S.mul_mem s.2 (S.inv_mem (hQS hq))⟩, q, hq, hpq⟩,
      fun ⟨p, ⟨hp, _⟩, q, hq, hpq⟩ ↦ ⟨p, hp, q, hq, hpq⟩⟩
  have hsurj : Function.Surjective f := fun u ↦ QuotientGroup.induction_on u fun z ↦ by
    obtain ⟨p, hp, s, hs, hps⟩ := Subgroup.mem_sup.mp z.2
    refine ⟨⟨s, hs⟩, QuotientGroup.eq.mpr ?_⟩; change s⁻¹ * C.subtype z.1 ∈ P ⊔ Q
    rw [← hps, mul_comm p s, inv_mul_cancel_left]; exact Subgroup.mem_sup_left hp
  exact ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)).toEquiv

private def subgroupOfInfQuotientEquiv {A B C H : Subgroup G} (hAC : A ≤ C) :
    C.subgroupOf H ⧸ (A.subgroupOf H ⊔ B.subgroupOf H).subgroupOf (C.subgroupOf H) ≃
      ↥(C ⊓ H) ⧸ ((A ⊓ (C ⊓ H)) ⊔ (B ⊓ H)).subgroupOf (C ⊓ H) := by
  let CH : Subgroup G := C ⊓ H
  let e : C.subgroupOf H ≃* CH := ⟨⟨fun u ↦ ⟨(u : G), ⟨u.2, u.1.2⟩⟩,
    fun v ↦ ⟨⟨(v : G), v.2.2⟩, v.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hmem : ∀ u : C.subgroupOf H, u ∈ (A.subgroupOf H ⊔ B.subgroupOf H).subgroupOf _ ↔
      e u ∈ ((A ⊓ CH) ⊔ (B ⊓ H)).subgroupOf CH := fun u ↦ by
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_sup, Subgroup.mem_inf, Subtype.ext_iff, e, CH]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨(a : G), ⟨ha, hAC ha, a.2⟩, (b : G), ⟨hb, b.2⟩, hab⟩,
      fun ⟨a, ⟨ha, _, haH⟩, b, ⟨hb, hbH⟩, hab⟩ ↦ ⟨⟨a, haH⟩, ha, ⟨b, hbH⟩, hb, hab⟩⟩
  exact ⟨Quotient.map' e fun _ _ h ↦ by
      rw [QuotientGroup.leftRel_apply] at h ⊢; rw [← map_inv, ← map_mul]; exact (hmem _).mp h,
    Quotient.map' e.symm fun _ _ h ↦ by
      rw [QuotientGroup.leftRel_apply] at h ⊢; rw [← map_inv, ← map_mul]
      exact (hmem _).mpr (by simpa using h),
    fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl,
    fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl⟩
end CommSubgroupAux

section Induction
variable {R : Type v} [Semiring R] {G : Type u} [CommGroup G] [Finite G]

/-- Over a finite commutative group `G`, every conjugation map of a Weyl-trivial Mackey functor `M`
agrees with `M.congrObj`. -/
theorem IsWeylTrivial.conj_eq_congrObj {M : MackeyFunctor.{v, u, w} R G} (hM : M.IsWeylTrivial)
    {H K : Subgroup G} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K) :
    M.conj g h =
      (M.congrObj (by rw [← h]; ext x; simp [MulAut.conj_apply])).toLinearMap := by
  have hHK : H = K := (map_conj_comm H g).symm.trans h; subst hHK
  rw [(isWeylTrivial_iff M).mp hM H g h, M.congrObj_rfl]; rfl

private lemma weylTrivial_mackey_term_eq {A' B' I J₁ J₂ : Subgroup G}
    (M : MackeyFunctor.{v, u, w} R G) (hM : M.IsWeylTrivial) (hJ₁ : J₁ = I) (hJ₂ : J₂ = I)
    (hIA : I ≤ A') (hIB : I ≤ B') (hJ₁A : J₁ ≤ A') (hJ₂B : J₂ ≤ B') (s : G)
    (hc : J₁.map (MulAut.conj s).toMonoidHom = J₂) (y : M.obj A') :
    M.tr hJ₂B (M.conj s hc (M.res hJ₁A y)) = M.tr hIB (M.res hIA y) := by
  subst hJ₁ hJ₂; rw [(isWeylTrivial_iff M).mp hM _ s hc, LinearMap.id_apply]

/-- Conjugation endomorphism `conjEndHom N g : Hom N N` of a Mackey functor `N` over a finite
commutative group `G`, with component `N.conj g` at every subgroup `K ≤ G`. -/
def conjEndHom (N : MackeyFunctor.{v, u, w} R G) (g : G) : Hom N N where
  app K := N.conj g (by ext x; simp [MulAut.conj_apply])
  naturality_res h := N.conj_res g h (by ext x; simp [MulAut.conj_apply])
    (by ext x; simp [MulAut.conj_apply]) h
  naturality_tr h := N.conj_tr g h (by ext x; simp [MulAut.conj_apply])
    (by ext x; simp [MulAut.conj_apply]) h
  naturality_conj {H K} x h := by
    have hHK : H = K := by rw [← h]; ext y; simp [MulAut.conj_apply]
    subst hHK
    rw [N.conj_mul x g h (by ext y; simp [MulAut.conj_apply]) (by ext y; simp [MulAut.conj_apply]),
      N.conj_mul g x (by ext y; simp [MulAut.conj_apply]) h (by ext y; simp [MulAut.conj_apply])]
    simp only [mul_comm g x]

@[simp, grind =] theorem conjEndHom_app (N : MackeyFunctor.{v, u, w} R G) (g : G) (K : Subgroup G) :
    (conjEndHom N g).app K = N.conj g (by ext x; simp [MulAut.conj_apply]) := rfl

@[simp, grind =] theorem conjEndHom_one (N : MackeyFunctor.{v, u, w} R G) :
    conjEndHom N 1 = Hom.id N := Hom.ext <| funext fun K ↦ N.conj_one K (map_conj_comm K 1)

@[simp, grind =] theorem conjEndHom_mul (N : MackeyFunctor.{v, u, w} R G) (g₁ g₂ : G) :
    conjEndHom N (g₁ * g₂) = (conjEndHom N g₁).comp (conjEndHom N g₂) := by
  ext K m; simpa [mul_comm g₁ g₂] using (DFunLike.congr_fun (N.conj_mul g₁ g₂
    (map_conj_comm K g₁) (map_conj_comm K g₂) (map_conj_comm K (g₂ * g₁))) m).symm

/-- When `g ∈ K`, `(conjEndHom N g).app K` acts as `LinearMap.id` on `N(K)`. -/
theorem conjEndHom_app_of_mem (N : MackeyFunctor.{v, u, w} R G) {K : Subgroup G} {g : G}
    (hg : g ∈ K) : (conjEndHom N g).app K = LinearMap.id := N.conj_mem hg (map_conj_comm K g)

/-- For a Weyl-trivial Mackey functor `N`, every `conjEndHom N g` is the identity morphism. -/
theorem IsWeylTrivial.conjEndHom_eq_id {N : MackeyFunctor.{v, u, w} R G} (hN : N.IsWeylTrivial)
    (g : G) : conjEndHom N g = Hom.id N :=
  Hom.ext <| funext fun K ↦ (isWeylTrivial_iff N).mp hN K g (map_conj_comm K g)

private lemma ind_mackey_term_eq {A B H I₁ I₂ : Subgroup G} (M : MackeyFunctor.{v, u, w} R H)
    (hI₁ : I₁ = A ⊓ B) (hI₂ : I₂ = A ⊓ B) (hI₁A : I₁ ≤ A) (hI₂B : I₂ ≤ B) (s : G)
    (hsub : I₁.subgroupOf H = I₂.subgroupOf H) (hsup : I₁ ⊔ H = I₂ ⊔ H)
    (f : (G ⧸ (A ⊔ H)) → M.obj (A.subgroupOf H)) (q : G ⧸ (B ⊔ H)) :
    (∑ᶠ y : {y : G ⧸ (I₂ ⊔ H) // projCoset hI₂B y = q},
      M.tr (Subgroup.subgroupOf_mono H hI₂B) (M.congrObj hsub (M.res (Subgroup.subgroupOf_mono H
        hI₁A) (f (projCoset hI₁A (s⁻¹ • (QuotientGroup.quotientMulEquivOfEq hsup).symm y.1)))))) =
    ∑ᶠ y : {y : G ⧸ ((A ⊓ B) ⊔ H) // projCoset (inf_le_right : A ⊓ B ≤ B) y = q},
      M.tr (Subgroup.subgroupOf_mono H (inf_le_right : A ⊓ B ≤ B))
        (M.res (Subgroup.subgroupOf_mono H (inf_le_left : A ⊓ B ≤ A))
          (f (projCoset (inf_le_left : A ⊓ B ≤ A) (s⁻¹ • y.1)))) := by
  subst hI₁ hI₂; refine finsum_congr fun _ ↦ ?_
  simp only [congrObj_rfl, LinearEquiv.refl_apply, quotientMulEquivOfEq_rfl_symm]

private lemma ind_mackey_eq {A B C H : Subgroup G} (M : MackeyFunctor.{v, u, w} R H)
    (hM : M.IsWeylTrivial) (hAC : A ≤ C) (hBC : B ≤ C)
    (f : (G ⧸ (A ⊔ H)) → M.obj (A.subgroupOf H)) (q : G ⧸ (B ⊔ H)) :
    M.res (Subgroup.subgroupOf_mono H hBC)
      (∑ᶠ x : {x : G ⧸ (A ⊔ H) // projCoset hAC x = projCoset hBC q},
        M.tr (Subgroup.subgroupOf_mono H hAC) (f x.1)) =
    ∑ᶠ D : DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C),
      ∑ᶠ y : {y : G ⧸ ((B ⊓ A.map (MulAut.conj ((Quotient.out D : C) : G)).toMonoidHom) ⊔ H) //
          projCoset (inf_le_left :
            B ⊓ A.map (MulAut.conj ((Quotient.out D : C) : G)).toMonoidHom ≤ B) y = q},
        M.tr (Subgroup.subgroupOf_mono H inf_le_left)
          (M.congrObj (congrArg (·.subgroupOf H) ((map_conj_comm _ _).symm.trans
              (map_conj_inf_map_conj_inv_eq A B ((Quotient.out D : C) : G))))
            (M.res (Subgroup.subgroupOf_mono H inf_le_left)
              (f (projCoset inf_le_left (((Quotient.out D : C) : G)⁻¹ •
                (QuotientGroup.quotientMulEquivOfEq (congrArg (· ⊔ H)
                  ((map_conj_comm _ _).symm.trans
                    (map_conj_inf_map_conj_inv_eq A B ((Quotient.out D : C) : G))))).symm
                    y.1))))) := by classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C))
  let _ := Fintype.ofFinite (DoubleCoset.Quotient
    ((B.subgroupOf H).subgroupOf (C.subgroupOf H) : Set (C.subgroupOf H))
    ((A.subgroupOf H).subgroupOf (C.subgroupOf H) : Set (C.subgroupOf H)))
  set term : (G ⧸ (A ⊔ H)) → M.obj (B.subgroupOf H) := fun x ↦
    M.tr (Subgroup.subgroupOf_mono H (inf_le_right : A ⊓ B ≤ B))
      (M.res (Subgroup.subgroupOf_mono H (inf_le_left : A ⊓ B ≤ A)) (f x))
  let N₀ := (A ⊔ (B ⊓ H)).subgroupOf C
  let φ : C ⧸ N₀ → G ⧸ (A ⊔ H) := Quotient.lift
    (fun c : C ↦ QuotientGroup.mk ((c : G)⁻¹ * q.out)) fun _ _ hrel ↦ QuotientGroup.eq.mpr <| by
      rw [inv_mul_right_quot_rel]
      exact (A ⊔ H).inv_mem (sup_le_sup_left inf_le_right A
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)))
  have hlhs_m : ∀ z : M.obj (A.subgroupOf H),
      M.res (Subgroup.subgroupOf_mono H hBC) (M.tr (Subgroup.subgroupOf_mono H hAC) z) =
        ∑ _d : DoubleCoset.Quotient
          ((B.subgroupOf H).subgroupOf (C.subgroupOf H) : Set (C.subgroupOf H))
          ((A.subgroupOf H).subgroupOf (C.subgroupOf H) : Set (C.subgroupOf H)),
          M.tr (Subgroup.subgroupOf_mono H (inf_le_right : A ⊓ B ≤ B))
            (M.res (Subgroup.subgroupOf_mono H (inf_le_left : A ⊓ B ≤ A)) z) := fun z ↦ by
    have hm := DFunLike.congr_fun
      (M.mackey (Subgroup.subgroupOf_mono H hAC) (Subgroup.subgroupOf_mono H hBC)) z
    rw [LinearMap.comp_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply] at hm
    rw [hm]; refine Finset.sum_congr rfl fun _ _ ↦ weylTrivial_mackey_term_eq M hM
      (by rw [map_conj_comm]; rfl) (by rw [map_conj_comm, inf_comm]; rfl)
      (Subgroup.subgroupOf_mono H inf_le_left) (Subgroup.subgroupOf_mono H inf_le_right)
      inf_le_left inf_le_left _ _ z
  have hqC : (QuotientGroup.mk q.out : G ⧸ (C ⊔ H)) = projCoset hBC q := by
    rw [← projCoset_mk hBC q.out, QuotientGroup.out_eq']
  let eLHS := (Subgroup.quotientEquivProdOfLE
    (Subgroup.subgroupOf_mono C (sup_le_sup_left (inf_le_inf_right H hBC) A) : N₀ ≤ _)).trans
    (Equiv.prodCongr (fiberProjCosetEquiv hAC (projCoset hBC q) q.out hqC)
      ((supModularityQuotientEquiv (inf_le_inf_right H hBC) inf_le_left).symm.trans
        ((subgroupOfInfQuotientEquiv hAC).symm.trans (quotientCommDoubleCosetEquiv
          (Subgroup.subgroupOf_mono H hAC) (Subgroup.subgroupOf_mono H hBC)).symm)))
  have hlhs : M.res (Subgroup.subgroupOf_mono H hBC)
      (∑ᶠ x : {x : G ⧸ (A ⊔ H) // projCoset hAC x = projCoset hBC q},
        M.tr (Subgroup.subgroupOf_mono H hAC) (f x.1)) = ∑ u : C ⧸ N₀, term (φ u) := by
    rw [finsum_eq_sum_of_fintype, map_sum]
    simp_rw [hlhs_m, ← Fintype.sum_prod_type', ← eLHS.sum_comp]
    exact Finset.sum_congr rfl fun u _ ↦ QuotientGroup.induction_on u fun _ ↦ rfl
  let eDC := quotientCommDoubleCosetEquiv hAC hBC
  let f₂ : C ⧸ (A ⊔ B).subgroupOf C → C := fun w ↦ Quotient.out (eDC.symm w)
  have hf₂ : Function.RightInverse f₂ QuotientGroup.mk := fun w ↦ by
    change eDC (DoubleCoset.mk (B.subgroupOf C) (A.subgroupOf C) (Quotient.out (eDC.symm w))) = w
    rw [DoubleCoset.out_eq', eDC.apply_symm_apply]
  let eFibB := fiberProjCosetEquiv (inf_le_right : A ⊓ B ≤ B) q q.out (QuotientGroup.out_eq' q)
  let eRHS_inv := (Equiv.prodCongr eDC (supModularityQuotientEquiv inf_le_left hBC)).trans
    (Subgroup.quotientEquivProdOfLE'
      (Subgroup.subgroupOf_mono C (sup_le_sup_left inf_le_left A) : N₀ ≤ _) f₂ hf₂).symm
  rw [hlhs, finsum_eq_sum_of_fintype]
  trans ∑ D : DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C),
      ∑ w : B ⧸ ((A ⊓ B) ⊔ (B ⊓ H)).subgroupOf B,
        term (projCoset (inf_le_left : A ⊓ B ≤ A) (((Quotient.out D : C) : G)⁻¹ • (eFibB w).1))
  · rw [← Fintype.sum_prod_type', ← eRHS_inv.sum_comp]
    refine Finset.sum_congr rfl fun ⟨D, w⟩ _ ↦ QuotientGroup.induction_on w fun b ↦ ?_
    have he : eRHS_inv (D, QuotientGroup.mk b) =
        (QuotientGroup.mk (Quotient.out D * ⟨(b : G), hBC b.2⟩) : C ⧸ N₀) := by
      change (QuotientGroup.mk (f₂ (eDC D) * ⟨(b : G), hBC b.2⟩) : C ⧸ N₀) = _
      exact congrArg (fun c : C ↦ (QuotientGroup.mk (c * ⟨(b : G), hBC b.2⟩) : C ⧸ N₀))
        (congrArg Quotient.out (eDC.symm_apply_apply D))
    have hcoset : projCoset (inf_le_left : A ⊓ B ≤ A)
        (((Quotient.out D : C) : G)⁻¹ • (eFibB (QuotientGroup.mk b)).1) =
        QuotientGroup.mk (((Quotient.out D : C) : G)⁻¹ * ((b : G)⁻¹ * q.out)) := rfl
    rw [he, hcoset]
    exact congrArg term (congrArg QuotientGroup.mk (by rw [Subgroup.coe_mul, mul_inv, mul_assoc]))
  · refine Finset.sum_congr rfl fun D _ ↦ Eq.symm ?_
    rw [ind_mackey_term_eq M (by rw [map_conj_comm]) (by rw [map_conj_comm, inf_comm])
      inf_le_left inf_le_left ((Quotient.out D : C) : G) _ _ f q,
      finsum_eq_sum_of_fintype, ← eFibB.sum_comp]

/-- Induction `MackeyFunctor.ind H M hM` of a Weyl-trivial `H`-Mackey functor `M` up to a finite
commutative group `G`, with `(ind H M hM).obj K = (G ⧸ (K ⊔ H)) → M.obj (K.subgroupOf H)`. -/
noncomputable def ind (H : Subgroup G) (M : MackeyFunctor.{v, u, w} R H) (hM : M.IsWeylTrivial) :
    MackeyFunctor.{v, u, max u w} R G where
  obj K := (G ⧸ (K ⊔ H)) → M.obj (K.subgroupOf H)
  res hKL := ⟨⟨fun f q ↦ M.res (Subgroup.subgroupOf_mono H hKL) (f (projCoset hKL q)),
    fun _ _ ↦ funext fun _ ↦ map_add _ _ _⟩, fun _ _ ↦ funext fun _ ↦ map_smul _ _ _⟩
  tr hKL := ⟨⟨fun f q ↦ ∑ᶠ x : {x : G ⧸ (_ ⊔ H) // projCoset hKL x = q},
      M.tr (Subgroup.subgroupOf_mono H hKL) (f x.1), fun _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, map_add]
      exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)⟩,
    fun r _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
      exact (smul_finsum' r (Set.toFinite _)).symm⟩
  conj {K L} g h := ⟨⟨fun f q ↦
      M.congrObj (congrArg (fun S : Subgroup G ↦ S.subgroupOf H)
          (show K = L by rw [← h]; ext x; simp [MulAut.conj_apply]))
        (f (g⁻¹ • (QuotientGroup.quotientMulEquivOfEq
          (congrArg (· ⊔ H) (show K = L by rw [← h]; ext x; simp [MulAut.conj_apply]))).symm q)),
    fun _ _ ↦ funext fun _ ↦ map_add _ _ _⟩, fun _ _ ↦ funext fun _ ↦ map_smul _ _ _⟩
  res_refl K := LinearMap.ext fun f ↦ funext fun q ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    rw [projCoset_refl, M.res_refl_apply]
  res_comp h₁ h₂ := LinearMap.ext fun f ↦ funext fun q ↦ by
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [projCoset_comp, M.res_comp_apply]
  tr_refl K := LinearMap.ext fun f ↦ funext fun q ↦ by
    let _ : Unique {x : G ⧸ (K ⊔ H) // projCoset (le_rfl : K ≤ K) x = q} := ⟨⟨⟨q,
      projCoset_refl K H q⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext ((projCoset_refl K H x).symm.trans hx)⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    rw [finsum_unique]; exact M.tr_refl_apply _ (f q)
  tr_comp {J K L} hJK hKL := LinearMap.ext fun f ↦ funext fun q ↦ by classical
    let _ := Fintype.ofFinite G
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp_rw [finsum_eq_sum_of_fintype, map_sum, M.tr_comp_apply]
    let e : (Σ y : {y : G ⧸ (K ⊔ H) // projCoset hKL y = q},
          {x : G ⧸ (J ⊔ H) // projCoset hJK x = y.1}) ≃
        {x : G ⧸ (J ⊔ H) // projCoset (hJK.trans hKL) x = q} :=
      ⟨fun p ↦ ⟨p.2.1, (projCoset_comp hJK hKL p.2.1).symm.trans
          ((congrArg (projCoset hKL) p.2.2).trans p.1.2)⟩,
        fun x ↦ ⟨⟨projCoset hJK x.1, (projCoset_comp hJK hKL x.1).trans x.2⟩, ⟨x.1, rfl⟩⟩,
        by rintro ⟨⟨y, _⟩, ⟨x, hx⟩⟩; have hxy : projCoset hJK x = y := hx; subst hxy; rfl,
        fun ⟨_, _⟩ ↦ rfl⟩
    rw [(Fintype.sum_sigma (f := fun p : (Σ y : {y : G ⧸ (K ⊔ H) // projCoset hKL y = q},
      {x : G ⧸ (J ⊔ H) // projCoset hJK x = y.1}) ↦
        M.tr (Subgroup.subgroupOf_mono H (hJK.trans hKL)) (f p.2.1))).symm, ← e.sum_comp]; rfl
  conj_one K _ := LinearMap.ext fun f ↦ funext fun q ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    simp only [inv_one, one_smul, congrObj_rfl, LinearEquiv.refl_apply,
      quotientMulEquivOfEq_rfl_symm]
  conj_mul {K L P} g₁ g₂ h₁ h₂ _ := LinearMap.ext fun f ↦ funext fun q ↦ by
    have hKL : K = L := by rw [← h₁]; ext x; simp [MulAut.conj_apply]
    have hLP : L = P := by rw [← h₂]; ext x; simp [MulAut.conj_apply]
    subst hKL hLP
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [congrObj_rfl, LinearEquiv.refl_apply, mul_inv_rev, mul_smul,
      quotientMulEquivOfEq_rfl_symm]
  conj_mem {K} {g} hg _ := LinearMap.ext fun f ↦ funext fun q ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    simp only [congrObj_rfl, LinearEquiv.refl_apply, quotientMulEquivOfEq_rfl_symm]
    refine congrArg f (QuotientGroup.induction_on q fun x ↦ ?_)
    change QuotientGroup.mk (g⁻¹ * x) = QuotientGroup.mk x
    have heq : (g⁻¹ * x)⁻¹ * x = g := by
      rw [mul_inv_rev, inv_inv, mul_comm x⁻¹ g, mul_assoc, inv_mul_cancel, mul_one]
    rw [QuotientGroup.eq, heq]; exact Subgroup.mem_sup_left hg
  conj_res {K L K' L'} g hKL hK hL _ := LinearMap.ext fun f ↦ funext fun q ↦ by
    have hKK' : K = K' := by rw [← hK]; ext x; simp [MulAut.conj_apply]
    have hLL' : L = L' := by rw [← hL]; ext x; simp [MulAut.conj_apply]
    subst hKK' hLL'
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [congrObj_rfl, LinearEquiv.refl_apply, quotientMulEquivOfEq_rfl_symm, projCoset_smul]
  conj_tr {K L K' L'} g hKL hK hL _ := LinearMap.ext fun f ↦ funext fun q ↦ by classical
    let _ := Fintype.ofFinite G
    have hKK' : K = K' := by rw [← hK]; ext x; simp [MulAut.conj_apply]
    have hLL' : L = L' := by rw [← hL]; ext x; simp [MulAut.conj_apply]
    subst hKK' hLL'
    let q' := (QuotientGroup.quotientMulEquivOfEq (rfl : L ⊔ H = L ⊔ H)).symm q
    have hq' : q' = q := quotientMulEquivOfEq_rfl_symm q
    change M.congrObj rfl (∑ᶠ x : {x : G ⧸ (K ⊔ H) // projCoset hKL x = g⁻¹ • q'},
        M.tr (Subgroup.subgroupOf_mono H hKL) (f x.1)) =
      ∑ᶠ x : {x : G ⧸ (K ⊔ H) // projCoset hKL x = q}, M.tr (Subgroup.subgroupOf_mono H hKL)
        (M.congrObj rfl (f (g⁻¹ • (QuotientGroup.quotientMulEquivOfEq rfl).symm x.1)))
    rw [M.congrObj_rfl, LinearEquiv.refl_apply, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    let e : {x : G ⧸ (K ⊔ H) // projCoset hKL x = q} ≃
        {x : G ⧸ (K ⊔ H) // projCoset hKL x = g⁻¹ • q'} :=
      ⟨fun x ↦ ⟨g⁻¹ • x.1, by rw [projCoset_smul, x.2, hq']⟩,
        fun y ↦ ⟨g • y.1, by rw [projCoset_smul, y.2, hq', smul_inv_smul]⟩,
        fun ⟨x, _⟩ ↦ Subtype.ext (smul_inv_smul g x), fun ⟨y, _⟩ ↦ Subtype.ext (inv_smul_smul g y)⟩
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [congrObj_rfl, LinearEquiv.refl_apply, quotientMulEquivOfEq_rfl_symm]; rfl
  mackey {A B C} hAC hBC := LinearMap.ext fun f ↦ funext fun q ↦ by classical
    let _ := Fintype.ofFinite
      (DoubleCoset.Quotient (B.subgroupOf C : Set C) (A.subgroupOf C : Set C))
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ind_mackey_eq M hM hAC hBC f q, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      LinearMap.sum_apply, Finset.sum_apply]; rfl

section IndAPI
variable (H : Subgroup G) (M : MackeyFunctor.{v, u, w} R H) (hM : M.IsWeylTrivial)
/-- Underlying module of `(ind H M hM).obj K` is `(G ⧸ (K ⊔ H)) → M.obj (K.subgroupOf H)`. -/
theorem ind_obj (K : Subgroup G) :
    (ind H M hM).obj K = ((G ⧸ (K ⊔ H)) → M.obj (K.subgroupOf H)) := rfl

@[simp, grind =] theorem ind_res_apply {K L : Subgroup G} (hKL : K ≤ L) (f : (ind H M hM).obj L)
    (q : G ⧸ (K ⊔ H)) :
    (ind H M hM).res hKL f q = M.res (Subgroup.subgroupOf_mono H hKL) (f (projCoset hKL q)) := rfl

@[simp, grind =] theorem ind_tr_apply {K L : Subgroup G} (hKL : K ≤ L) (f : (ind H M hM).obj K)
    (q : G ⧸ (L ⊔ H)) :
    (ind H M hM).tr hKL f q = ∑ᶠ x : {x : G ⧸ (K ⊔ H) // projCoset hKL x = q},
      M.tr (Subgroup.subgroupOf_mono H hKL) (f x.1) := rfl

@[simp, grind =] theorem ind_conj_apply {K L : Subgroup G} (g : G)
    (h : K.map (MulAut.conj g).toMonoidHom = L) (f : (ind H M hM).obj K) (q : G ⧸ (L ⊔ H)) :
    (ind H M hM).conj g h f q =
      M.congrObj (congrArg (fun S : Subgroup G ↦ S.subgroupOf H)
          (show K = L by rw [← h]; ext x; simp [MulAut.conj_apply]))
        (f (g⁻¹ • (QuotientGroup.quotientMulEquivOfEq
          (congrArg (· ⊔ H) (show K = L by rw [← h]; ext x; simp [MulAut.conj_apply]))).symm q)) :=
  rfl

/-- Self-conjugation on `(ind H M hM).obj K` acts by coset translation `q ↦ f (g⁻¹ • q)`. -/
theorem ind_conj_self_apply (K : Subgroup G) (g : G) (h : K.map (MulAut.conj g).toMonoidHom = K)
    (f : (ind H M hM).obj K) (q : G ⧸ (K ⊔ H)) :
    (ind H M hM).conj g h f q = f (g⁻¹ • q) := by
  rw [ind_conj_apply, M.congrObj_rfl, LinearEquiv.refl_apply, quotientMulEquivOfEq_rfl_symm]

/-- When `K ≤ H`, `(ind H M hM).obj K` is `R`-linearly equivalent to `(G ⧸ H) → M(K)`. -/
noncomputable def indObjEquivOfLe {K : Subgroup G} (hKH : K ≤ H) :
    (ind H M hM).obj K ≃ₗ[R] ((G ⧸ H) → M.obj (K.subgroupOf H)) where
  toFun f q := f ((QuotientGroup.quotientMulEquivOfEq (sup_of_le_right hKH)).symm q)
  invFun f q := f (QuotientGroup.quotientMulEquivOfEq (sup_of_le_right hKH) q)
  left_inv f := funext fun q ↦ by simp only [MulEquiv.symm_apply_apply]
  right_inv f := funext fun q ↦ by simp only [MulEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem indObjEquivOfLe_apply {K : Subgroup G} (hKH : K ≤ H)
    (f : (ind H M hM).obj K) (q : G ⧸ H) : indObjEquivOfLe H M hM hKH f q =
      f ((QuotientGroup.quotientMulEquivOfEq (sup_of_le_right hKH)).symm q) := rfl

@[simp, grind =] theorem indObjEquivOfLe_symm_apply {K : Subgroup G} (hKH : K ≤ H)
    (f : (G ⧸ H) → M.obj (K.subgroupOf H)) (q : G ⧸ (K ⊔ H)) :
    (indObjEquivOfLe H M hM hKH).symm f q =
      f (QuotientGroup.quotientMulEquivOfEq (sup_of_le_right hKH) q) := rfl

/-- When `H ≤ K`, `(ind H M hM).obj K` is `R`-linearly equivalent to `(G ⧸ K) → M(⊤)`. -/
noncomputable def indObjEquivOfGe {K : Subgroup G} (hHK : H ≤ K) :
    (ind H M hM).obj K ≃ₗ[R] ((G ⧸ K) → M.obj ⊤) where
  toFun f q := M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK)
    (f ((QuotientGroup.quotientMulEquivOfEq (sup_of_le_left hHK)).symm q))
  invFun f q := (M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK)).symm
    (f (QuotientGroup.quotientMulEquivOfEq (sup_of_le_left hHK) q))
  left_inv f := funext fun q ↦ by
    dsimp only; rw [MulEquiv.symm_apply_apply]; exact (M.congrObj _).symm_apply_apply (f q)
  right_inv f := funext fun q ↦ by
    simp only [MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp, grind =] theorem indObjEquivOfGe_apply {K : Subgroup G} (hHK : H ≤ K)
    (f : (ind H M hM).obj K) (q : G ⧸ K) : indObjEquivOfGe H M hM hHK f q =
      M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK)
        (f ((QuotientGroup.quotientMulEquivOfEq (sup_of_le_left hHK)).symm q)) := rfl

@[simp, grind =] theorem indObjEquivOfGe_symm_apply {K : Subgroup G} (hHK : H ≤ K)
    (f : (G ⧸ K) → M.obj ⊤) (q : G ⧸ (K ⊔ H)) : (indObjEquivOfGe H M hM hHK).symm f q =
      (M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK)).symm
        (f (QuotientGroup.quotientMulEquivOfEq (sup_of_le_left hHK) q)) := rfl

/-- Canonical `R`-linear equivalence `(ind H M hM).obj ⊤ ≃ₗ[R] M(⊤)` by evaluation at `1`. -/
noncomputable def indObjTopEquiv : (ind H M hM).obj ⊤ ≃ₗ[R] M.obj ⊤ where
  toFun f := f 1
  invFun m _ := m
  left_inv f := funext fun q ↦ congrArg f <| QuotientGroup.induction_on q fun g ↦
    ((QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_sup_left (Subgroup.mem_top g))).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem indObjTopEquiv_apply (f : (ind H M hM).obj ⊤) :
    indObjTopEquiv H M hM f = f 1 := rfl

@[simp, grind =] theorem indObjTopEquiv_symm_apply (m : M.obj ⊤)
    (q : G ⧸ ((⊤ : Subgroup G) ⊔ H)) : (indObjTopEquiv H M hM).symm m q = m := rfl
end IndAPI

/-- Action of subgroup induction `ind H` on morphisms between Weyl-trivial `H`-Mackey functors. -/
noncomputable def indHom (H : Subgroup G) {M N : MackeyFunctor.{v, u, w} R H}
    (hM : M.IsWeylTrivial) (hN : N.IsWeylTrivial) (η : Hom M N) :
    Hom (ind H M hM) (ind H N hN) where
  app K := ⟨⟨fun f q ↦ η.app (K.subgroupOf H) (f q),
    fun _ _ ↦ funext fun _ ↦ map_add _ _ _⟩, fun _ _ ↦ funext fun _ ↦ map_smul _ _ _⟩
  naturality_res hKL := LinearMap.ext fun f ↦ funext fun q ↦
    DFunLike.congr_fun (η.naturality_res (Subgroup.subgroupOf_mono H hKL)) (f (projCoset hKL q))
  naturality_tr {K L} hKL := LinearMap.ext fun f ↦ funext fun q ↦ by classical
    let _ := Fintype.ofFinite G
    let f' : (ind H N hN).obj K := fun x ↦ η.app (K.subgroupOf H) (f x)
    change η.app (L.subgroupOf H) ((ind H M hM).tr hKL f q) = (ind H N hN).tr hKL f' q
    rw [ind_tr_apply, ind_tr_apply, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦
      DFunLike.congr_fun (η.naturality_tr (Subgroup.subgroupOf_mono H hKL)) (f x.1)
  naturality_conj {K L} g h := LinearMap.ext fun f ↦ funext fun q ↦ by
    have hKL : K = L := by rw [← h]; ext x; simp [MulAut.conj_apply]
    subst hKL
    let f' : (ind H N hN).obj K := fun x ↦ η.app (K.subgroupOf H) (f x)
    change η.app (K.subgroupOf H) ((ind H M hM).conj g h f q) = (ind H N hN).conj g h f' q
    rw [ind_conj_self_apply, ind_conj_self_apply]

@[simp, grind =] theorem indHom_app_apply (H : Subgroup G) {M N : MackeyFunctor.{v, u, w} R H}
    (hM : M.IsWeylTrivial) (hN : N.IsWeylTrivial) (η : Hom M N) (K : Subgroup G)
    (f : (ind H M hM).obj K) (q : G ⧸ (K ⊔ H)) :
    (indHom H hM hN η).app K f q = η.app (K.subgroupOf H) (f q) := rfl

@[simp, grind =] theorem indHom_id (H : Subgroup G) (M : MackeyFunctor.{v, u, w} R H)
    (hM : M.IsWeylTrivial) : indHom H hM hM (Hom.id M) = Hom.id (ind H M hM) := rfl

theorem indHom_comp (H : Subgroup G) {M N P : MackeyFunctor.{v, u, w} R H}
    (hM : M.IsWeylTrivial) (hN : N.IsWeylTrivial) (hP : P.IsWeylTrivial)
    (η : Hom M N) (θ : Hom N P) :
    indHom H hM hP (η.comp θ) = (indHom H hM hN η).comp (indHom H hN hP θ) := rfl

/-- Adjunction unit morphism `M ⟶ ind H (M.restrict H) (hM.restrict H)` for a Weyl-trivial
`G`-Mackey functor `M` and subgroup `H ≤ G`. -/
noncomputable def toIndRestrict (M : MackeyFunctor.{v, u, max u w} R G) (hM : M.IsWeylTrivial)
    (H : Subgroup G) : Hom M (ind H (M.restrict H) (hM.restrict H)) where
  app K := ⟨⟨fun m _ ↦ M.congrObj (Subgroup.subgroupOf_map_subtype K H).symm
      (M.res (inf_le_left : K ⊓ H ≤ K) m),
      fun _ _ ↦ funext fun _ ↦ by simp only [map_add]; rfl⟩,
    fun _ _ ↦ funext fun _ ↦ by simp only [map_smul, RingHom.id_apply]; rfl⟩
  naturality_res {K L} hKL := LinearMap.ext fun m ↦ funext fun _ ↦ by
    change M.congrObj (Subgroup.subgroupOf_map_subtype K H).symm
        (M.res (inf_le_left : K ⊓ H ≤ K) (M.res hKL m)) =
      M.res (Subgroup.map_mono (Subgroup.subgroupOf_mono H hKL))
        (M.congrObj (Subgroup.subgroupOf_map_subtype L H).symm
          (M.res (inf_le_left : L ⊓ H ≤ L) m))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, M.res_comp_apply] using
      DFunLike.congr_fun (congrObj_comp_res M (inf_le_inf_right H hKL)
        (Subgroup.map_mono (Subgroup.subgroupOf_mono H hKL))
        (Subgroup.subgroupOf_map_subtype K H).symm (Subgroup.subgroupOf_map_subtype L H).symm)
        (M.res (inf_le_left : L ⊓ H ≤ L) m)
  naturality_tr {K L} hKL := LinearMap.ext fun m ↦ funext fun q ↦ by classical
    let _ := Fintype.ofFinite G
    let _ := Fintype.ofFinite
      (DoubleCoset.Quotient ((L ⊓ H).subgroupOf L : Set L) (K.subgroupOf L : Set L))
    change M.congrObj (Subgroup.subgroupOf_map_subtype L H).symm
        (M.res (inf_le_left : L ⊓ H ≤ L) (M.tr hKL m)) =
      ∑ᶠ x : {x : G ⧸ (K ⊔ H) // projCoset hKL x = q},
        M.tr (Subgroup.map_mono (Subgroup.subgroupOf_mono H hKL))
          (M.congrObj (Subgroup.subgroupOf_map_subtype K H).symm
            (M.res (inf_le_left : K ⊓ H ≤ K) m))
    have hm := DFunLike.congr_fun (M.mackey hKL (inf_le_left : L ⊓ H ≤ L)) m
    rw [LinearMap.comp_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply] at hm
    rw [hm, map_sum, finsum_eq_sum_of_fintype]
    let e := (quotientCommDoubleCosetEquiv hKL (inf_le_left : L ⊓ H ≤ L)).trans
      (fiberProjCosetEquiv hKL q q.out (QuotientGroup.out_eq' q))
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun D _ ↦ ?_
    change M.congrObj (Subgroup.subgroupOf_map_subtype L H).symm
      (M.tr inf_le_left (M.conj ((Quotient.out D : L) : G)
        (map_conj_inf_map_conj_inv_eq K (L ⊓ H) _) (M.res inf_le_left m))) = _
    have hc₁ : (L ⊓ H).map (MulAut.conj ((Quotient.out D : L) : G)⁻¹).toMonoidHom = L ⊓ H := by
      ext x; simp
    have hc₂ : K.map (MulAut.conj ((Quotient.out D : L) : G)).toMonoidHom = K := by
      ext x; simp [MulAut.conj_apply]
    rw [weylTrivial_mackey_term_eq M hM
      (by rw [hc₁, ← inf_assoc, inf_of_le_left hKL])
      (by rw [hc₂, inf_comm, ← inf_assoc, inf_of_le_left hKL])
      (inf_le_left : K ⊓ H ≤ K) (inf_le_inf_right H hKL : K ⊓ H ≤ L ⊓ H)
      inf_le_left inf_le_left _ _ m]
    exact DFunLike.congr_fun (congrObj_comp_tr M (inf_le_inf_right H hKL)
      (Subgroup.map_mono (Subgroup.subgroupOf_mono H hKL))
      (Subgroup.subgroupOf_map_subtype K H).symm (Subgroup.subgroupOf_map_subtype L H).symm)
      (M.res (inf_le_left : K ⊓ H ≤ K) m)
  naturality_conj {K L} g h := LinearMap.ext fun m ↦ funext fun q ↦ by
    have hKL : K = L := by rw [← h]; ext x; simp [MulAut.conj_apply]
    subst hKL
    let f' : (ind H (M.restrict H) (hM.restrict H)).obj K :=
      fun _ ↦ M.congrObj (Subgroup.subgroupOf_map_subtype K H).symm
        (M.res (inf_le_left : K ⊓ H ≤ K) m)
    change M.congrObj (Subgroup.subgroupOf_map_subtype K H).symm
        (M.res (inf_le_left : K ⊓ H ≤ K) (M.conj g h m)) =
      (ind H (M.restrict H) (hM.restrict H)).conj g h f' q
    rw [(isWeylTrivial_iff M).mp hM K g h, LinearMap.id_apply, ind_conj_self_apply]

@[simp, grind =] theorem toIndRestrict_app_apply (M : MackeyFunctor.{v, u, max u w} R G)
    (hM : M.IsWeylTrivial) (H K : Subgroup G) (m : M.obj K) (q : G ⧸ (K ⊔ H)) :
    (toIndRestrict M hM H).app K m q =
      M.congrObj (Subgroup.subgroupOf_map_subtype K H).symm
        (M.res (inf_le_left : K ⊓ H ≤ K) m) := rfl

section IndRestrictAPI
variable (M : MackeyFunctor.{v, u, w} R G) (hM : M.IsWeylTrivial) (H : Subgroup G)

/-- When `K ≤ H`, `(ind H (M.restrict H) _).obj K ≃ₗ[R] ((G ⧸ H) → M.obj K)`. -/
noncomputable def indRestrictObjEquivOfLe {K : Subgroup G} (hKH : K ≤ H) :
    (ind H (M.restrict H) (hM.restrict H)).obj K ≃ₗ[R] ((G ⧸ H) → M.obj K) where
  toFun f q := M.congrObj (Subgroup.map_subgroupOf_eq_of_le hKH)
    (f ((QuotientGroup.quotientMulEquivOfEq (sup_of_le_right hKH)).symm q))
  invFun f q := (M.congrObj (Subgroup.map_subgroupOf_eq_of_le hKH)).symm
    (f (QuotientGroup.quotientMulEquivOfEq (sup_of_le_right hKH) q))
  left_inv f := funext fun q ↦ by
    dsimp only; rw [MulEquiv.symm_apply_apply]; exact (M.congrObj _).symm_apply_apply (f q)
  right_inv f := funext fun q ↦ by
    simp only [MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp, grind =] theorem indRestrictObjEquivOfLe_apply {K : Subgroup G} (hKH : K ≤ H)
    (f : (ind H (M.restrict H) (hM.restrict H)).obj K) (q : G ⧸ H) :
    indRestrictObjEquivOfLe M hM H hKH f q = M.congrObj (Subgroup.map_subgroupOf_eq_of_le hKH)
      (f ((QuotientGroup.quotientMulEquivOfEq (sup_of_le_right hKH)).symm q)) := rfl

@[simp, grind =] theorem indRestrictObjEquivOfLe_symm_apply {K : Subgroup G} (hKH : K ≤ H)
    (f : (G ⧸ H) → M.obj K) (q : G ⧸ (K ⊔ H)) :
    (indRestrictObjEquivOfLe M hM H hKH).symm f q =
      (M.congrObj (Subgroup.map_subgroupOf_eq_of_le hKH)).symm
        (f (QuotientGroup.quotientMulEquivOfEq (sup_of_le_right hKH) q)) := rfl

/-- When `H ≤ K`, `(ind H (M.restrict H) _).obj K ≃ₗ[R] ((G ⧸ K) → M.obj H)`. -/
noncomputable def indRestrictObjEquivOfGe {K : Subgroup G} (hHK : H ≤ K) :
    (ind H (M.restrict H) (hM.restrict H)).obj K ≃ₗ[R] ((G ⧸ K) → M.obj H) where
  toFun f q := M.congrObj ((Subgroup.subgroupOf_map_subtype K H).trans (inf_of_le_right hHK))
    (f ((QuotientGroup.quotientMulEquivOfEq (sup_of_le_left hHK)).symm q))
  invFun f q :=
    (M.congrObj ((Subgroup.subgroupOf_map_subtype K H).trans (inf_of_le_right hHK))).symm
      (f (QuotientGroup.quotientMulEquivOfEq (sup_of_le_left hHK) q))
  left_inv f := funext fun q ↦ by
    dsimp only; rw [MulEquiv.symm_apply_apply]; exact (M.congrObj _).symm_apply_apply (f q)
  right_inv f := funext fun q ↦ by
    simp only [MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp, grind =] theorem indRestrictObjEquivOfGe_apply {K : Subgroup G} (hHK : H ≤ K)
    (f : (ind H (M.restrict H) (hM.restrict H)).obj K) (q : G ⧸ K) :
    indRestrictObjEquivOfGe M hM H hHK f q =
      M.congrObj ((Subgroup.subgroupOf_map_subtype K H).trans (inf_of_le_right hHK))
        (f ((QuotientGroup.quotientMulEquivOfEq (sup_of_le_left hHK)).symm q)) := rfl

@[simp, grind =] theorem indRestrictObjEquivOfGe_symm_apply {K : Subgroup G} (hHK : H ≤ K)
    (f : (G ⧸ K) → M.obj H) (q : G ⧸ (K ⊔ H)) :
    (indRestrictObjEquivOfGe M hM H hHK).symm f q =
      (M.congrObj ((Subgroup.subgroupOf_map_subtype K H).trans (inf_of_le_right hHK))).symm
        (f (QuotientGroup.quotientMulEquivOfEq (sup_of_le_left hHK) q)) := rfl

/-- Canonical `R`-linear equivalence `(ind H (M.restrict H) _).obj ⊤ ≃ₗ[R] M.obj H`. -/
noncomputable def indRestrictObjTopEquiv :
    (ind H (M.restrict H) (hM.restrict H)).obj ⊤ ≃ₗ[R] M.obj H :=
  (indObjTopEquiv H (M.restrict H) (hM.restrict H)).trans (M.restrictTopEquiv H)

@[simp, grind =] theorem indRestrictObjTopEquiv_apply
    (f : (ind H (M.restrict H) (hM.restrict H)).obj ⊤) :
    indRestrictObjTopEquiv M hM H f = M.restrictTopEquiv H (f 1) := rfl

@[simp, grind =] theorem indRestrictObjTopEquiv_symm_apply (m : M.obj H)
    (q : G ⧸ ((⊤ : Subgroup G) ⊔ H)) :
    (indRestrictObjTopEquiv M hM H).symm m q = (M.restrictTopEquiv H).symm m := rfl
end IndRestrictAPI

section ToIndRestrictEval
variable (M : MackeyFunctor.{v, u, max u w} R G) (hM : M.IsWeylTrivial) (H : Subgroup G)

/-- Under `indRestrictObjEquivOfLe`, `(toIndRestrict M hM H).app K` (`K ≤ H`) is constant `m`. -/
@[simp, grind =] theorem indRestrictObjEquivOfLe_toIndRestrict_app {K : Subgroup G} (hKH : K ≤ H)
    (m : M.obj K) :
    indRestrictObjEquivOfLe M hM H hKH ((toIndRestrict M hM H).app K m) = fun _ ↦ m := by
  refine funext fun _ ↦ (congrObj_trans_apply M (Subgroup.subgroupOf_map_subtype K H).symm
    (Subgroup.map_subgroupOf_eq_of_le hKH) _).trans ?_
  simpa using DFunLike.congr_fun
    (congrObj_comp_res M (inf_le_left : K ⊓ H ≤ K) le_rfl (inf_of_le_left hKH) rfl) m

/-- Under `indRestrictObjEquivOfGe`, `(toIndRestrict M hM H).app K` (`H ≤ K`) is
`m ↦ fun _ ↦ M.res hHK m`. -/
@[simp, grind =] theorem indRestrictObjEquivOfGe_toIndRestrict_app {K : Subgroup G} (hHK : H ≤ K)
    (m : M.obj K) :
    indRestrictObjEquivOfGe M hM H hHK ((toIndRestrict M hM H).app K m) =
      fun _ ↦ M.res hHK m :=
  funext fun _ ↦ (congrObj_trans_apply M (Subgroup.subgroupOf_map_subtype K H).symm
    ((Subgroup.subgroupOf_map_subtype K H).trans (inf_of_le_right hHK)) _).trans <| by
      simpa using DFunLike.congr_fun
        (congrObj_comp_res M (inf_le_left : K ⊓ H ≤ K) hHK (inf_of_le_right hHK) rfl) m

/-- Under `indRestrictObjTopEquiv`, `(toIndRestrict M hM H).app ⊤` agrees with `M.res le_top`. -/
theorem indRestrictObjTopEquiv_toIndRestrict_app_top (m : M.obj ⊤) :
    indRestrictObjTopEquiv M hM H ((toIndRestrict M hM H).app ⊤ m) =
      M.res (le_top : H ≤ ⊤) m := by
  refine (congrObj_trans_apply M (Subgroup.subgroupOf_map_subtype (⊤ : Subgroup G) H).symm
    ((Subgroup.map_top H.subtype).trans H.range_subtype) _).trans ?_
  simpa using DFunLike.congr_fun
    (congrObj_comp_res M (inf_le_left : (⊤ : Subgroup G) ⊓ H ≤ ⊤) (le_top : H ≤ ⊤)
      (top_inf_eq H) rfl) m
end ToIndRestrictEval
end Induction

section ShiftKernel
variable {R : Type v} [Ring R] {G : Type u} [CommGroup G] [Finite G]

/-- Over a ring `R`, each module `N.obj K` of a Mackey functor carries a canonical `AddCommGroup`
structure extending `N.addCommMonoid K`. -/
instance instAddCommGroupObj {G' : Type u} [Group G'] [Finite G']
    (N : MackeyFunctor.{v, u, w} R G') (K : Subgroup G') : AddCommGroup (N.obj K) :=
  Module.addCommMonoidToAddCommGroup R

section ShiftKernelAPI
variable (H : Subgroup G) (M : MackeyFunctor.{v, u, w} R H) (hM : M.IsWeylTrivial)

/-- Coset-shift endomorphism `indShiftEnd H M hM g : Hom (ind H M hM) (ind H M hM)` induced by
`conjEndHom` along `g ∈ G`. -/
noncomputable def indShiftEnd (g : G) : Hom (ind H M hM) (ind H M hM) := conjEndHom (ind H M hM) g

/-- Definitional formula for `indShiftEnd` as `conjEndHom (ind H M hM) g`. -/
theorem indShiftEnd_def (g : G) : indShiftEnd H M hM g = conjEndHom (ind H M hM) g := rfl

@[simp, grind =] theorem indShiftEnd_app_apply (g : G) (K : Subgroup G) (f : (ind H M hM).obj K)
    (q : G ⧸ (K ⊔ H)) : (indShiftEnd H M hM g).app K f q = f (g⁻¹ • q) :=
  ind_conj_self_apply H M hM K g (map_conj_comm K g) f q

@[simp, grind =] theorem indShiftEnd_app_top (g : G) :
    (indShiftEnd H M hM g).app ⊤ = LinearMap.id :=
  conjEndHom_app_of_mem (ind H M hM) (Subgroup.mem_top g)

/-- On `G`-fixed points (`K = ⊤`), `LinearMap.id - (indShiftEnd H M hM g).app ⊤ = 0`. -/
@[grind =] theorem id_sub_indShiftEnd_app_top (g : G) :
    LinearMap.id - (indShiftEnd H M hM g).app ⊤ = 0 := by rw [indShiftEnd_app_top, sub_self]

private lemma mem_ker_id_sub_indShiftEnd_iff {K : Subgroup G} {g : G}
    (hg : Subgroup.zpowers g = ⊤) (f : (ind H M hM).obj K) :
    f ∈ LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app K) ↔ ∀ q, f q = f 1 := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨fun hf q ↦ ?_,
    fun hf ↦ funext fun q ↦ by rw [indShiftEnd_app_apply, hf q, hf (g⁻¹ • q)]⟩
  have hfix : ∀ x, f (g⁻¹ • x) = f x := fun x ↦ by
    rw [← indShiftEnd_app_apply H M hM g K f x, ← hf]
  have hzpow : ∀ (n : ℤ) x, f ((g ^ n) • x) = f x := fun n ↦
    Int.induction_on n (fun _ ↦ by simp)
      (fun _ ih _ ↦ by rw [zpow_add_one, mul_smul, ih]; simpa using (hfix (g • _)).symm)
      (fun _ ih _ ↦ by rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_comm, mul_smul, hfix, ih])
  refine QuotientGroup.induction_on q fun x ↦ ?_
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg.symm ▸ Subgroup.mem_top x)
  simpa [show (QuotientGroup.mk (g ^ n) : G ⧸ (K ⊔ H)) = (g ^ n) • 1 by
    change QuotientGroup.mk (g ^ n) = QuotientGroup.mk ((g ^ n) * 1); rw [mul_one]] using hzpow n 1

/-- Canonical `R`-linear equivalence `ker(id - (indShiftEnd H M hM g).app ⊤) ≃ₗ[R] M(⊤)`. -/
noncomputable def kerIdSubIndShiftEndTopEquiv (g : G) :
    LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app ⊤) ≃ₗ[R] M.obj ⊤ where
  toFun x := indObjTopEquiv H M hM x.1
  invFun m := ⟨(indObjTopEquiv H M hM).symm m, by
    rw [id_sub_indShiftEnd_app_top, LinearMap.ker_zero]; trivial⟩
  left_inv x := Subtype.ext ((indObjTopEquiv H M hM).symm_apply_apply x.1)
  right_inv m := (indObjTopEquiv H M hM).apply_symm_apply m
  map_add' x y := map_add (indObjTopEquiv H M hM) x.1 y.1
  map_smul' r x := map_smul (indObjTopEquiv H M hM) r x.1

@[simp, grind =] theorem kerIdSubIndShiftEndTopEquiv_apply (g : G)
    (x : LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app ⊤)) :
    kerIdSubIndShiftEndTopEquiv H M hM g x = x.1 1 := rfl

@[simp, grind =] theorem coe_kerIdSubIndShiftEndTopEquiv_symm_apply (g : G) (m : M.obj ⊤)
    (q : G ⧸ ((⊤ : Subgroup G) ⊔ H)) :
    ((kerIdSubIndShiftEndTopEquiv H M hM g).symm m : (ind H M hM).obj ⊤) q = m := rfl

/-- When `Subgroup.zpowers g = ⊤` and `H ≤ K`, `(ind H M hM).res (le_top : K ≤ ⊤)` restricts
to an `R`-linear equivalence on `ker(id - indShiftEnd)`. -/
noncomputable def kerIdSubIndShiftEndEquiv {g : G} (hg : Subgroup.zpowers g = ⊤) {K : Subgroup G}
    (hHK : H ≤ K) :
    LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app ⊤) ≃ₗ[R]
      LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app K) where
  toFun x := ⟨(ind H M hM).res (le_top : K ≤ ⊤) x.1, by
    rw [mem_ker_id_sub_indShiftEnd_iff H M hM hg]; intro q
    have hq : projCoset (H := H) (le_top : K ≤ ⊤) q = 1 := QuotientGroup.induction_on q fun a ↦
      (QuotientGroup.eq_one_iff a).mpr (Subgroup.mem_sup_left (Subgroup.mem_top a))
    simp [hq]⟩
  invFun y := ⟨fun _ ↦ (M.congrObj (Subgroup.top_subgroupOf H)).symm
      (M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK) (y.1 1)), by
    rw [id_sub_indShiftEnd_app_top, LinearMap.ker_zero]; trivial⟩
  left_inv x := Subtype.ext <| funext fun q ↦ by
    have hcomp := DFunLike.congr_fun (congrObj_comp_res M (Subgroup.subgroupOf_mono H le_top)
      (le_rfl : (⊤ : Subgroup H) ≤ ⊤) (Subgroup.subgroupOf_eq_top.mpr hHK)
      (Subgroup.top_subgroupOf H)) (x.1 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, M.res_refl_apply] at hcomp
    have hq : q = 1 := QuotientGroup.induction_on q fun a ↦
      (QuotientGroup.eq_one_iff a).mpr (Subgroup.mem_sup_left (Subgroup.mem_top a))
    exact (congrArg (M.congrObj (Subgroup.top_subgroupOf H)).symm hcomp).trans
      (((M.congrObj (Subgroup.top_subgroupOf H)).symm_apply_apply (x.1 1)).trans
        (congrArg x.1 hq.symm))
  right_inv y := Subtype.ext <| funext fun q ↦ by
    let eK := M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK)
    let eT := M.congrObj (Subgroup.top_subgroupOf H)
    have hcomp := DFunLike.congr_fun (congrObj_comp_res M (Subgroup.subgroupOf_mono H le_top)
      (le_rfl : (⊤ : Subgroup H) ≤ ⊤) (Subgroup.subgroupOf_eq_top.mpr hHK)
      (Subgroup.top_subgroupOf H)) (eT.symm (eK (y.1 1)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, M.res_refl_apply] at hcomp
    exact (eK.injective (hcomp.trans (eT.apply_symm_apply (eK (y.1 1))))).trans
      ((mem_ker_id_sub_indShiftEnd_iff H M hM hg y.1).mp y.2 q).symm
  map_add' x y := Subtype.ext (map_add ((ind H M hM).res (le_top : K ≤ ⊤)) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul ((ind H M hM).res (le_top : K ≤ ⊤)) r x.1)

@[simp, grind =] theorem coe_kerIdSubIndShiftEndEquiv_apply {g : G} (hg : Subgroup.zpowers g = ⊤)
    {K : Subgroup G} (hHK : H ≤ K)
    (x : LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app ⊤)) :
    ((kerIdSubIndShiftEndEquiv H M hM hg hHK x) : (ind H M hM).obj K) =
      (ind H M hM).res (le_top : K ≤ ⊤) x.1 := rfl

@[simp, grind =] theorem coe_kerIdSubIndShiftEndEquiv_symm_apply {g : G}
    (hg : Subgroup.zpowers g = ⊤) {K : Subgroup G} (hHK : H ≤ K)
    (y : LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app K))
    (q : G ⧸ ((⊤ : Subgroup G) ⊔ H)) :
    ((kerIdSubIndShiftEndEquiv H M hM hg hHK).symm y : (ind H M hM).obj ⊤) q =
      (M.congrObj (Subgroup.top_subgroupOf H)).symm
        (M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK) (y.1 1)) := rfl

/-- When `Subgroup.zpowers g = ⊤` and `H ≤ K`,
`ker(id - (indShiftEnd H M hM g).app K) ≃ₗ[R] M(⊤)`. -/
noncomputable def kerIdSubIndShiftEndEquivTop {g : G} (hg : Subgroup.zpowers g = ⊤)
    {K : Subgroup G} (hHK : H ≤ K) :
    LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app K) ≃ₗ[R] M.obj ⊤ :=
  (kerIdSubIndShiftEndEquiv H M hM hg hHK).symm.trans (kerIdSubIndShiftEndTopEquiv H M hM g)

@[simp, grind =] theorem kerIdSubIndShiftEndEquivTop_apply {g : G} (hg : Subgroup.zpowers g = ⊤)
    {K : Subgroup G} (hHK : H ≤ K)
    (y : LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app K)) :
    kerIdSubIndShiftEndEquivTop H M hM hg hHK y =
      M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK) (y.1 1) := by
  let m : M.obj ⊤ := M.congrObj (Subgroup.subgroupOf_eq_top.mpr hHK) (y.1 1)
  have htop : Subgroup.top_subgroupOf H = (rfl : (⊤ : Subgroup H) = ⊤) := Subsingleton.elim _ _
  exact (congrArg (fun p ↦ (M.congrObj p).symm m) htop).trans
    (congrArg (fun e : M.obj ⊤ ≃ₗ[R] M.obj ⊤ ↦ e.symm m) (M.congrObj_rfl ⊤))

@[simp, grind =] theorem coe_kerIdSubIndShiftEndEquivTop_symm_apply {g : G}
    (hg : Subgroup.zpowers g = ⊤) {K : Subgroup G} (hHK : H ≤ K) (m : M.obj ⊤) :
    ((kerIdSubIndShiftEndEquivTop H M hM hg hHK).symm m : (ind H M hM).obj K) =
      (ind H M hM).res (le_top : K ≤ ⊤) ((indObjTopEquiv H M hM).symm m) := rfl
end ShiftKernelAPI
end ShiftKernel

section Witnesses
/-- The constant Mackey functor on `Multiplicative (ZMod 3)` is Weyl-trivial. -/
theorem isWeylTrivial_const_int_zmod3 : (const ℤ (Multiplicative (ZMod 3)) ℤ).IsWeylTrivial :=
  isWeylTrivial_const ℤ (Multiplicative (ZMod 3)) ℤ

/-- Inducing `const ℤ ⊥ ℤ` from `⊥` to `Multiplicative (ZMod 3)` is not Weyl-trivial. -/
theorem not_isWeylTrivial_ind_bot_const_int_zmod3 :
    ¬ (ind (⊥ : Subgroup (Multiplicative (ZMod 3)))
        (const ℤ (⊥ : Subgroup (Multiplicative (ZMod 3))) ℤ)
        (isWeylTrivial_const ℤ _ ℤ)).IsWeylTrivial := by classical
  intro hw; set G₃ := Multiplicative (ZMod 3); set H₀ : Subgroup G₃ := ⊥
  let M₀ := const ℤ H₀ ℤ; let g : G₃ := Multiplicative.ofAdd (1 : ZMod 3)
  have _ : Nontrivial (M₀.obj ((⊥ : Subgroup G₃).subgroupOf H₀)) :=
    (const_obj ℤ H₀ ℤ _).symm ▸ (inferInstance : Nontrivial ℤ)
  obtain ⟨m₁, hm₁⟩ := exists_ne (0 : M₀.obj ((⊥ : Subgroup G₃).subgroupOf H₀))
  let f : (ind H₀ M₀ (isWeylTrivial_const ℤ H₀ ℤ)).obj ⊥ := fun q ↦ if q = 1 then m₁ else 0
  have heq := congrFun (DFunLike.congr_fun
    ((isWeylTrivial_iff _).mp hw ⊥ g (map_conj_comm ⊥ g)) f) 1
  rw [ind_conj_self_apply, LinearMap.id_apply] at heq
  have hne : g⁻¹ • (1 : G₃ ⧸ ((⊥ : Subgroup G₃) ⊔ H₀)) ≠ 1 := fun hc ↦ by
    have hmem : (g⁻¹ * 1)⁻¹ * 1 ∈ (⊥ : Subgroup G₃) ⊔ H₀ := QuotientGroup.eq.mp hc
    rw [mul_one, mul_one, inv_inv, bot_sup_eq, Subgroup.mem_bot] at hmem
    exact one_ne_zero (Multiplicative.ofAdd.injective hmem)
  exact hm₁ (by simpa [f, hne] using heq.symm)

/-- `[Nontrivial]` witness of a Weyl-trivial Mackey functor on `Multiplicative (ZMod 3)`. -/
theorem exists_nontrivial_isWeylTrivial :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (M : MackeyFunctor.{0, 0, 0} ℤ G),
      Nontrivial G ∧ Nontrivial (M.obj ⊤) ∧ M.IsWeylTrivial :=
  ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, const ℤ (Multiplicative (ZMod 3)) ℤ,
    inferInstance,
    (const_obj ℤ (Multiplicative (ZMod 3)) ℤ ⊤).symm ▸ (inferInstance : Nontrivial ℤ),
    isWeylTrivial_const_int_zmod3⟩

/-- `[Nontrivial]` witness of a non-Weyl-trivial Mackey functor on `Multiplicative (ZMod 3)`. -/
theorem exists_nontrivial_not_isWeylTrivial :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (M : MackeyFunctor.{0, 0, 0} ℤ G),
      Nontrivial G ∧ Nontrivial (M.obj ⊤) ∧ ¬ M.IsWeylTrivial :=
  let H₀ : Subgroup (Multiplicative (ZMod 3)) := ⊥
  let _ : Nontrivial ((const ℤ H₀ ℤ).obj ⊤) :=
    (const_obj ℤ H₀ ℤ ⊤).symm ▸ (inferInstance : Nontrivial ℤ)
  ⟨Multiplicative (ZMod 3), inferInstance, inferInstance,
    ind H₀ (const ℤ H₀ ℤ) (isWeylTrivial_const ℤ H₀ ℤ), inferInstance,
    (indObjTopEquiv H₀ (const ℤ H₀ ℤ) (isWeylTrivial_const ℤ H₀ ℤ)).toEquiv.nontrivial,
    not_isWeylTrivial_ind_bot_const_int_zmod3⟩

/-- Active `[Nontrivial]` witness for `kerIdSubIndShiftEndEquiv` on `Multiplicative (ZMod 3)`. -/
theorem exists_nontrivial_kerIdSubIndShiftEndEquiv :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (H K : Subgroup G)
      (M : MackeyFunctor.{0, 0, 0} ℤ H) (hM : M.IsWeylTrivial) (g : G),
      Subgroup.zpowers g = ⊤ ∧ H ≤ K ∧ Nontrivial G ∧ H ≠ K ∧
        Nontrivial (LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app K)) ∧
        Nonempty (LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app ⊤) ≃ₗ[ℤ]
          LinearMap.ker (LinearMap.id - (indShiftEnd H M hM g).app K)) := by
  let G₃ := Multiplicative (ZMod 3); let g : G₃ := Multiplicative.ofAdd (1 : ZMod 3)
  let H₀ : Subgroup G₃ := ⊥
  let _ : Nontrivial ((const ℤ H₀ ℤ).obj ⊤) :=
    (const_obj ℤ H₀ ℤ ⊤).symm ▸ (inferInstance : Nontrivial ℤ)
  have hg : Subgroup.zpowers g = ⊤ := top_unique fun x _ ↦
    Subgroup.mem_zpowers_iff.mpr ⟨((Multiplicative.toAdd x).val : ℤ),
      Multiplicative.toAdd.injective (by
        change ((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod 3) = _; simp)⟩
  have hbt : (⊥ : Subgroup G₃) ≠ ⊤ := fun h ↦ one_ne_zero <|
    Multiplicative.ofAdd.injective (Subgroup.mem_bot.mp (h.symm ▸ Subgroup.mem_top g))
  exact ⟨G₃, inferInstance, inferInstance, ⊥, ⊤, const ℤ _ ℤ, isWeylTrivial_const ℤ _ ℤ,
    g, hg, bot_le, inferInstance, hbt,
    (kerIdSubIndShiftEndEquivTop ⊥ (const ℤ _ ℤ) (isWeylTrivial_const ℤ _ ℤ)
      hg (bot_le : (⊥ : Subgroup G₃) ≤ ⊤)).toEquiv.nontrivial,
    ⟨kerIdSubIndShiftEndEquiv ⊥ (const ℤ _ ℤ) (isWeylTrivial_const ℤ _ ℤ) hg bot_le⟩⟩
end Witnesses

end MackeyFunctor
end AlgebraicTopology
