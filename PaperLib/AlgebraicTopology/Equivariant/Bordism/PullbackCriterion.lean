module

public import PaperLib.AlgebraicTopology.Equivariant.MackeyFunctor
public import PaperLib.AlgebraicTopology.Equivariant.Bordism.NormalDataRing
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Localization.Basic

import Mathlib.Tactic.Group

/-!
# Adjacent-Family Exactness, Fixed-Point Pullback Squares, and Mackey Transfer Obstructions

Domain-general homological and categorical criteria underlying geometric versus homotopy-theoretic
equivariant bordism:

1. Adjacent-family Conner–Floyd / tom Dieck exactness criteria
   (`PaperLib.AlgebraicTopology.injective_relMap_iff_eq_zero`,
   `PaperLib.AlgebraicTopology.injective_comp_relMap_iff_eq_zero`,
   `PaperLib.AlgebraicTopology.surjective_boundary_iff_eq_zero`,
   `PaperLib.AlgebraicTopology.geomPush_eq_zero_of_homPush_eq_zero`).
2. Categorical pullback bridge `PaperLib.AlgebraicTopology.isPullback_commRingCat_of_existsUnique`
   in `CommRingCat`, the two-row exact-ladder fixed-point pullback theorem
   (`PaperLib.AlgebraicTopology.fixedPointLadder_comm`,
   `PaperLib.AlgebraicTopology.injective_geomFixedPoint_of_ladder`,
   `PaperLib.AlgebraicTopology.fixedPointLadder_existsUnique`,
   `PaperLib.AlgebraicTopology.isPullback_fixedPointSquare_commRingCat`), and the optimal
   image-intersection $R$-algebra isomorphism
   `PaperLib.AlgebraicTopology.fixedPointIntersectionAlgEquiv`.
3. Universal Euler-class localization factorization
   (`PaperLib.AlgebraicTopology.eulerLocalizationLiftAlgHom`,
   `PaperLib.AlgebraicTopology.eulerLocalizationLiftAlgHom_unique`,
   `PaperLib.AlgebraicTopology.injective_of_eulerLocalizationLift_injective`).
4. Bundling–integrality pasted pullback theorem
   (`PaperLib.AlgebraicTopology.bundlingIntegrality_existsUnique`,
   `PaperLib.AlgebraicTopology.isPullback_bundlingIntegrality_commRingCat`).
5. Dress–Green Mackey double-coset transfer obstruction to fixed-point injectivity on finite groups
   (`PaperLib.AlgebraicTopology.mackey_res_tr_top_eq_index_smul`,
   `PaperLib.AlgebraicTopology.mackey_transfer_ne_zero_mem_ker_of_proper_index`).
6. Relative disk-bundle polynomial algebra, relative Pontryagin–Thom transformation,
   Whitney-antipode square commutativity, and fiber-product exact-sequence realizations.

## Main definitions

- `PaperLib.AlgebraicTopology.fixedPointIntersectionAlgEquiv`: canonical $R$-algebra isomorphism
  $\Omega \simeq_R \mathrm{im}(\phi_{\mathrm{hom}}') \cap \mathrm{im}(\mathrm{incl})$.
- `PaperLib.AlgebraicTopology.eulerLocalizationLiftAlgHom`: universal $R$-algebra lift to an
  Euler-class localization.
- `PaperLib.AlgebraicTopology.fixedPointComponentTensor`,
  `PaperLib.AlgebraicTopology.DiskBundleGen`, `PaperLib.AlgebraicTopology.RelGeomBordism`,
  `PaperLib.AlgebraicTopology.kappaGeomAlgEquiv`, `PaperLib.AlgebraicTopology.kappaHomAlgEquiv`,
  `PaperLib.AlgebraicTopology.relPontryaginThom`: relative disk-bundle bordism model and fixed-point
  comparison maps.
- `PaperLib.AlgebraicTopology.fiberProdSubalgebra`, `PaperLib.AlgebraicTopology.fiberProdFst`,
  `PaperLib.AlgebraicTopology.fiberProdSnd`, `PaperLib.AlgebraicTopology.fiberProdMapRight`,
  `PaperLib.AlgebraicTopology.fiberProdBdryHom`: fiber-product $R$-subalgebra and boundary
  homomorphism.

## Main results

- `PaperLib.AlgebraicTopology.injective_relMap_iff_eq_zero`,
  `PaperLib.AlgebraicTopology.injective_comp_relMap_iff_eq_zero`,
  `PaperLib.AlgebraicTopology.surjective_boundary_iff_eq_zero`,
  `PaperLib.AlgebraicTopology.geomPush_eq_zero_of_homPush_eq_zero`: adjacent-family exactness
  criteria.
- `PaperLib.AlgebraicTopology.isPullback_commRingCat_of_existsUnique`,
  `PaperLib.AlgebraicTopology.fixedPointLadder_existsUnique`,
  `PaperLib.AlgebraicTopology.isPullback_fixedPointSquare_commRingCat`: exact-ladder fixed-point
  pullback criterion in `CommRingCat`.
- `PaperLib.AlgebraicTopology.eulerLocalizationLiftAlgHom_unique`,
  `PaperLib.AlgebraicTopology.injective_of_eulerLocalizationLift_injective`: localization
  factorization uniqueness and injectivity criterion.
- `PaperLib.AlgebraicTopology.bundlingIntegrality_existsUnique`,
  `PaperLib.AlgebraicTopology.isPullback_bundlingIntegrality_commRingCat`: pasted
  bundling–integrality pullback theorem.
- `PaperLib.AlgebraicTopology.mackey_res_tr_top_eq_index_smul`,
  `PaperLib.AlgebraicTopology.mackey_transfer_ne_zero_mem_ker_of_proper_index`: Mackey transfer
  obstruction to fixed-point injectivity.
- `PaperLib.AlgebraicTopology.fixedPointSum_mem_geometricConeRange`,
  `PaperLib.AlgebraicTopology.kappaSquare_comm`,
  `PaperLib.AlgebraicTopology.injective_relPontryaginThom`,
  `PaperLib.AlgebraicTopology.tomDieck_fixedPointSquare_comm_of_rank`,
  `PaperLib.AlgebraicTopology.exact_zero_fiberProdSnd`,
  `PaperLib.AlgebraicTopology.exact_fiberProdSnd_fiberProdBdryHom`: relative disk-bundle square
  commutativity and fiber-product exactness.

## References

- P. E. Conner and E. E. Floyd, *Differentiable Periodic Maps*, Springer-Verlag, 1964,
  DOI `10.1007/978-3-662-41633-4`.
- R. E. Stong, *Equivariant bordism and $(\mathbb{Z}_2)^k$ actions*,
  Duke Math. J. 37 (1970), 779–785, DOI `10.1215/s0012-7094-70-03793-2`.
- T. tom Dieck, *Bordism of $G$-manifolds and integrality theorems*,
  Topology 9 (1970), 345–358, DOI `10.1016/0040-9383(70)90058-3`.
- T. Bröcker and E. C. Hook, *Stable equivariant bordism*,
  Math. Z. 129 (1972), 269–277, DOI `10.1007/bf01187353`.
- T. tom Dieck, *Transformation Groups and Representation Theory*, Springer-Verlag, 1979,
  DOI `10.1007/bfb0085965`.
- J. P. May et al., *Equivariant Homotopy and Cohomology Theory*, CBMS Regional Conference
  Series in Mathematics 91, American Mathematical Society, 1996, DOI `10.1090/cbms/091`.
- D. Sinha, *Computations of complex equivariant bordism rings*,
  Amer. J. Math. 123 (2001), 577–605, DOI `10.1353/ajm.2001.0028`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace PaperLib.AlgebraicTopology

/-! ### 1. Conner–Floyd / tom Dieck Adjacent-Family Exactness Criteria -/

section ConnerFloydKernel

/-- In an exact pair $P \xrightarrow{i} A \xrightarrow{j} Q$ of additive groups, $j$ is injective
if and only if $i = 0$. -/
theorem injective_relMap_iff_eq_zero {P A Q : Type*} [AddCommGroup P] [AddCommGroup A]
    [AddCommGroup Q] {i : P →+ A} {j : A →+ Q} (hex : Function.Exact i j) :
    Function.Injective j ↔ i = 0 := by
  rw [injective_iff_map_eq_zero j]
  constructor
  · intro hinj
    ext p
    exact hinj (i p) (hex.apply_apply_eq_zero p)
  · intro hi0 a ha
    rcases (hex a).mp ha with ⟨p, rfl⟩
    rw [hi0, AddMonoidHom.zero_apply]

/-- Composing $j : A \to_+ Q$ with an injective fixed-point homomorphism $\kappa : Q \to_+ \Lambda$,
$\kappa \circ j$ is injective if and only if $i = 0$. -/
theorem injective_comp_relMap_iff_eq_zero {P A Q Λ : Type*} [AddCommGroup P] [AddCommGroup A]
    [AddCommGroup Q] [AddCommGroup Λ] {i : P →+ A} {j : A →+ Q} {κ : Q →+ Λ}
    (hex : Function.Exact i j) (hκ : Function.Injective κ) :
    Function.Injective (κ.comp j) ↔ i = 0 := by
  have heq : Function.Injective (κ.comp j) ↔ Function.Injective j :=
    ⟨fun h a b hab ↦ h (by simp [hab]), fun h ↦ hκ.comp h⟩
  exact heq.trans (injective_relMap_iff_eq_zero hex)

/-- In an exact pair $Q \xrightarrow{\partial} P \xrightarrow{i} A$, the boundary $\partial$ is
surjective if and only if $i = 0$. -/
theorem surjective_boundary_iff_eq_zero {Q P A : Type*} [AddCommGroup Q] [AddCommGroup P]
    [AddCommGroup A] {bdryMap : Q →+ P} {i : P →+ A} (hex : Function.Exact bdryMap i) :
    Function.Surjective bdryMap ↔ i = 0 := by
  constructor
  · intro hsurj
    ext p
    rcases hsurj p with ⟨q, rfl⟩
    exact hex.apply_apply_eq_zero q
  · intro hi0 p
    exact (hex p).mp (by rw [hi0, AddMonoidHom.zero_apply])

/-- If $\Psi \circ i_{\mathrm{geom}} = i_{\mathrm{hom}} \circ \Psi_P$, $i_{\mathrm{hom}} = 0$, and
$\Psi$ is injective, then $i_{\mathrm{geom}} = 0$. -/
theorem geomPush_eq_zero_of_homPush_eq_zero {Pg Ω Ph M : Type*} [AddCommGroup Pg] [AddCommGroup Ω]
    [AddCommGroup Ph] [AddCommGroup M] {iGeom : Pg →+ Ω} {iHom : Ph →+ M}
    {ΨP : Pg →+ Ph} {Ψ : Ω →+ M} (hcomm : Ψ.comp iGeom = iHom.comp ΨP)
    (hiHom : iHom = 0) (hΨ : Function.Injective Ψ) : iGeom = 0 := by
  ext p
  apply hΨ
  have hc := DFunLike.congr_fun hcomm p
  simp only [AddMonoidHom.comp_apply, hiHom, AddMonoidHom.zero_apply, map_zero] at hc ⊢
  exact hc

end ConnerFloydKernel

/-! ### 2. Categorical Fixed-Point Pullback Criterion and Optimal Subalgebra Intersection -/

section FixedPointPullback

/-- **Elementwise-to-categorical pullback bridge in `CommRingCat`**: any commutative square of
commutative ring homomorphisms satisfying unique elementwise pullback lifting is a categorical
pullback square (`CategoryTheory.IsPullback`) in `CommRingCat`. -/
theorem isPullback_commRingCat_of_existsUnique.{u} {P X Y Z : Type u} [CommRing P] [CommRing X]
    [CommRing Y] [CommRing Z] (fst : P →+* X) (snd : P →+* Y) (f : X →+* Z) (g : Y →+* Z)
    (hcomm : f.comp fst = g.comp snd)
    (hpb : ∀ (x : X) (y : Y), f x = g y → ∃! p : P, fst p = x ∧ snd p = y) :
    IsPullback (CommRingCat.ofHom fst) (CommRingCat.ofHom snd)
      (CommRingCat.ofHom f) (CommRingCat.ofHom g) := by
  have hw : CommRingCat.ofHom fst ≫ CommRingCat.ofHom f =
      CommRingCat.ofHom snd ≫ CommRingCat.ofHom g :=
    CommRingCat.hom_ext hcomm
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm1 hm2 ↦ ?_)⟩⟩
  · have hcond : ∀ t : s.pt, f (s.fst.hom t) = g (s.snd.hom t) := fun t ↦
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) t
    let u : s.pt → P := fun t ↦ Classical.choose (hpb (s.fst.hom t) (s.snd.hom t) (hcond t)).exists
    have hu : ∀ t : s.pt, fst (u t) = s.fst.hom t ∧ snd (u t) = s.snd.hom t := fun t ↦
      Classical.choose_spec (hpb (s.fst.hom t) (s.snd.hom t) (hcond t)).exists
    have huniq : ∀ (t : s.pt) (q : P), fst q = s.fst.hom t → snd q = s.snd.hom t → q = u t :=
      fun t q h1 h2 ↦ (hpb (s.fst.hom t) (s.snd.hom t) (hcond t)).unique ⟨h1, h2⟩ (hu t)
    refine CommRingCat.ofHom
      { toFun := u
        map_one' := (huniq 1 1 (by simp) (by simp)).symm
        map_mul' := fun a b ↦ (huniq (a * b) (u a * u b)
          (by simp [(hu a).1, (hu b).1]) (by simp [(hu a).2, (hu b).2])).symm
        map_zero' := (huniq 0 0 (by simp) (by simp)).symm
        map_add' := fun a b ↦ (huniq (a + b) (u a + u b)
          (by simp [(hu a).1, (hu b).1]) (by simp [(hu a).2, (hu b).2])).symm }
  · apply CommRingCat.hom_ext; ext t
    exact (Classical.choose_spec (hpb (s.fst.hom t) (s.snd.hom t)
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) t)).exists).1
  · apply CommRingCat.hom_ext; ext t
    exact (Classical.choose_spec (hpb (s.fst.hom t) (s.snd.hom t)
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) t)).exists).2
  · apply CommRingCat.hom_ext; ext t
    have hm1' : fst (m.hom t) = s.fst.hom t :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm1) t
    have hm2' : snd (m.hom t) = s.snd.hom t :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm2) t
    have hcond := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) t
    exact (hpb (s.fst.hom t) (s.snd.hom t) hcond).unique ⟨hm1', hm2'⟩
      (Classical.choose_spec (hpb (s.fst.hom t) (s.snd.hom t) hcond).exists)

/-- Commutativity $\phi_{\mathrm{hom}}' \circ \Psi = \mathrm{incl} \circ \phi_{\mathrm{geom}}$ of
the fixed-point comparison square from naturality of the Pontryagin–Thom ladder. -/
theorem fixedPointLadder_comm {Ω Qg M Qh Γ Λ : Type*} [AddCommGroup Ω] [AddCommGroup Qg]
    [AddCommGroup M] [AddCommGroup Qh] [AddCommGroup Γ] [AddCommGroup Λ]
    {jGeom : Ω →+ Qg} {jHom : M →+ Qh} {Ψ : Ω →+ M} {ΨQ : Qg →+ Qh}
    {κGeom : Qg →+ Γ} {κHom : Qh →+ Λ} {incl : Γ →+ Λ}
    (hj : jHom.comp Ψ = ΨQ.comp jGeom) (hκ : incl.comp κGeom = κHom.comp ΨQ) :
    (κHom.comp jHom).comp Ψ = incl.comp (κGeom.comp jGeom) := by
  rw [AddMonoidHom.comp_assoc, hj, ← AddMonoidHom.comp_assoc, ← hκ, AddMonoidHom.comp_assoc]

/-- Injectivity of the geometric fixed-point homomorphism
$\phi_{\mathrm{geom}} = \kappa_{\mathrm{geom}} \circ j_{\mathrm{geom}}$ when $i_{\mathrm{geom}} = 0$
and $\kappa_{\mathrm{geom}}$ is injective. -/
theorem injective_geomFixedPoint_of_ladder {Pg Ω Qg Γ : Type*} [AddCommGroup Pg] [AddCommGroup Ω]
    [AddCommGroup Qg] [AddCommGroup Γ] {iGeom : Pg →+ Ω} {jGeom : Ω →+ Qg} {κGeom : Qg →+ Γ}
    (hex : Function.Exact iGeom jGeom) (hi0 : iGeom = 0) (hκ : Function.Injective κGeom) :
    Function.Injective (κGeom.comp jGeom) :=
  (injective_comp_relMap_iff_eq_zero hex hκ).mpr hi0

/-- **Two-row exact-ladder fixed-point pullback theorem**: if $i_{\mathrm{geom}} = 0$,
$i_{\mathrm{hom}} = 0$, $\Psi_{P'}$ is injective (e.g. a split monomorphism),
$\kappa_{\mathrm{geom}}$ is bijective, and $\kappa_{\mathrm{hom}}$ is injective, then for every
$(m, \gamma) \in M \times \Gamma$ with $\phi_{\mathrm{hom}}'(m) = \mathrm{incl}(\gamma)$, there
exists a unique $x \in \Omega$ with $\Psi(x) = m$ and $\phi_{\mathrm{geom}}(x) = \gamma$. -/
theorem fixedPointLadder_existsUnique {Pg Ω Qg Pg' Ph M Qh Ph' Γ Λ : Type*}
    [AddCommGroup Pg] [AddCommGroup Ω] [AddCommGroup Qg] [AddCommGroup Pg']
    [AddCommGroup Ph] [AddCommGroup M] [AddCommGroup Qh] [AddCommGroup Ph']
    [AddCommGroup Γ] [AddCommGroup Λ]
    {iGeom : Pg →+ Ω} {jGeom : Ω →+ Qg} {bdryGeom : Qg →+ Pg'}
    {iHom : Ph →+ M} {jHom : M →+ Qh} {bdryHom : Qh →+ Ph'}
    {Ψ : Ω →+ M} {ΨQ : Qg →+ Qh} {ΨP' : Pg' →+ Ph'}
    {κGeom : Qg →+ Γ} {κHom : Qh →+ Λ} {incl : Γ →+ Λ}
    (hexG1 : Function.Exact iGeom jGeom) (hexG2 : Function.Exact jGeom bdryGeom)
    (hexH1 : Function.Exact iHom jHom) (hexH2 : Function.Exact jHom bdryHom)
    (hiG : iGeom = 0) (hiH : iHom = 0)
    (hj_comm : jHom.comp Ψ = ΨQ.comp jGeom)
    (hbdry_comm : bdryHom.comp ΨQ = ΨP'.comp bdryGeom)
    (hκ_comm : incl.comp κGeom = κHom.comp ΨQ)
    (hΨP' : Function.Injective ΨP')
    (hκG_bij : Function.Bijective κGeom)
    (hκH_inj : Function.Injective κHom) :
    ∀ (m : M) (γ : Γ), (κHom.comp jHom) m = incl γ →
      ∃! x : Ω, Ψ x = m ∧ (κGeom.comp jGeom) x = γ := by
  have hφG_inj : Function.Injective (κGeom.comp jGeom) :=
    injective_geomFixedPoint_of_ladder hexG1 hiG hκG_bij.1
  have hφH_inj : Function.Injective (κHom.comp jHom) :=
    injective_geomFixedPoint_of_ladder hexH1 hiH hκH_inj
  have hsq_comm := fixedPointLadder_comm hj_comm hκ_comm
  intro m γ hmatch
  rcases hκG_bij.2 γ with ⟨qg, rfl⟩
  have hj_eq : jHom m = ΨQ qg := by
    apply hκH_inj
    have hk : incl (κGeom qg) = κHom (ΨQ qg) := DFunLike.congr_fun hκ_comm qg
    exact hmatch.trans hk
  have hbdry0 : bdryGeom qg = 0 := by
    apply hΨP'
    have hd : bdryHom (ΨQ qg) = ΨP' (bdryGeom qg) := DFunLike.congr_fun hbdry_comm qg
    rw [← hd, ← hj_eq, hexH2.apply_apply_eq_zero m, map_zero]
  rcases (hexG2 qg).mp hbdry0 with ⟨x, hxq⟩
  have hφx : (κGeom.comp jGeom) x = κGeom qg := by simp [hxq]
  have hΨx : Ψ x = m := by
    apply hφH_inj
    have hc := DFunLike.congr_fun hsq_comm x
    simp only [AddMonoidHom.comp_apply] at hc ⊢
    rw [hc, hxq]
    exact hmatch.symm
  refine ⟨x, ⟨hΨx, hφx⟩, fun x' ⟨_, hφx'⟩ ↦ hφG_inj (hφx'.trans hφx.symm)⟩

/-- Categorical pullback upgrade for $R$-algebra fixed-point squares in `CommRingCat`. -/
theorem isPullback_fixedPointSquare_commRingCat.{u} {R : Type*} [CommRing R]
    {Ω M Γ Λ : Type u} [CommRing Ω] [CommRing M] [CommRing Γ] [CommRing Λ]
    [Algebra R Ω] [Algebra R M] [Algebra R Γ] [Algebra R Λ]
    (Ψ : Ω →ₐ[R] M) (φGeom : Ω →ₐ[R] Γ) (φHom' : M →ₐ[R] Λ) (incl : Γ →ₐ[R] Λ)
    (hcomm : φHom'.comp Ψ = incl.comp φGeom)
    (hpb : ∀ (m : M) (γ : Γ), φHom' m = incl γ → ∃! x : Ω, Ψ x = m ∧ φGeom x = γ) :
    IsPullback (CommRingCat.ofHom Ψ.toRingHom) (CommRingCat.ofHom φGeom.toRingHom)
      (CommRingCat.ofHom φHom'.toRingHom) (CommRingCat.ofHom incl.toRingHom) :=
  isPullback_commRingCat_of_existsUnique Ψ.toRingHom φGeom.toRingHom φHom'.toRingHom
    incl.toRingHom (congrArg AlgHom.toRingHom hcomm) hpb

/-- **Optimal subalgebra intersection isomorphism**: when $(\Psi, \phi_{\mathrm{geom}},
\phi_{\mathrm{hom}}', \mathrm{incl})$ is an $R$-algebra pullback square with injective
$\phi_{\mathrm{hom}}'$ and $\mathrm{incl}$, $\Omega$ is canonically isomorphic as an $R$-algebra to
$\mathrm{im}(\phi_{\mathrm{hom}}') \cap \mathrm{im}(\mathrm{incl}) \subseteq \Lambda$. -/
def fixedPointIntersectionAlgEquiv {R Ω M Γ Λ : Type*} [CommRing R]
    [CommRing Ω] [CommRing M] [CommRing Γ] [CommRing Λ]
    [Algebra R Ω] [Algebra R M] [Algebra R Γ] [Algebra R Λ]
    (Ψ : Ω →ₐ[R] M) (φGeom : Ω →ₐ[R] Γ) (φHom' : M →ₐ[R] Λ) (incl : Γ →ₐ[R] Λ)
    (hcomm : φHom'.comp Ψ = incl.comp φGeom)
    (hφHom' : Function.Injective φHom') (hincl : Function.Injective incl)
    (hpb : ∀ (m : M) (γ : Γ), φHom' m = incl γ → ∃! x : Ω, Ψ x = m ∧ φGeom x = γ) :
    Ω ≃ₐ[R] ↥(φHom'.range ⊓ incl.range) := by
  let toSub : Ω →ₐ[R] ↥(φHom'.range ⊓ incl.range) :=
    (φHom'.comp Ψ).codRestrict (φHom'.range ⊓ incl.range) fun x ↦
      ⟨⟨Ψ x, rfl⟩, ⟨φGeom x, (DFunLike.congr_fun hcomm x).symm⟩⟩
  refine AlgEquiv.ofBijective toSub ⟨fun x₁ x₂ h ↦ ?_, fun z ↦ ?_⟩
  · have hval : φHom' (Ψ x₁) = φHom' (Ψ x₂) := congrArg Subtype.val h
    have hΨ : Ψ x₁ = Ψ x₂ := hφHom' hval
    have h1 : incl (φGeom x₁) = incl (φGeom x₂) := by
      have c1 := DFunLike.congr_fun hcomm x₁
      have c2 := DFunLike.congr_fun hcomm x₂
      exact c1.symm.trans (hval.trans c2)
    have hφ : φGeom x₁ = φGeom x₂ := hincl h1
    exact (hpb (Ψ x₂) (φGeom x₂) (DFunLike.congr_fun hcomm x₂)).unique ⟨hΨ, hφ⟩ ⟨rfl, rfl⟩
  · rcases z with ⟨w, ⟨m, rfl⟩, ⟨γ, hγ⟩⟩
    rcases (hpb m γ hγ.symm).exists with ⟨x, hΨx, _⟩
    exact ⟨x, Subtype.ext (congrArg φHom' hΨx)⟩

@[simp, grind =]
theorem coe_fixedPointIntersectionAlgEquiv_apply {R Ω M Γ Λ : Type*} [CommRing R]
    [CommRing Ω] [CommRing M] [CommRing Γ] [CommRing Λ]
    [Algebra R Ω] [Algebra R M] [Algebra R Γ] [Algebra R Λ]
    (Ψ : Ω →ₐ[R] M) (φGeom : Ω →ₐ[R] Γ) (φHom' : M →ₐ[R] Λ) (incl : Γ →ₐ[R] Λ)
    (hcomm : φHom'.comp Ψ = incl.comp φGeom)
    (hφHom' : Function.Injective φHom') (hincl : Function.Injective incl)
    (hpb : ∀ (m : M) (γ : Γ), φHom' m = incl γ → ∃! x : Ω, Ψ x = m ∧ φGeom x = γ) (x : Ω) :
    ((fixedPointIntersectionAlgEquiv Ψ φGeom φHom' incl hcomm hφHom' hincl hpb x) : Λ) =
      φHom' (Ψ x) := by
  rfl

end FixedPointPullback

/-! ### 3. Abstract Euler-Class Localization Factorization -/

section EulerLocalizationFactorization

/-- Universal $R$-algebra lift $\widetilde{\Phi} : S_M^{-1} M \toₐ[R] \Lambda$ of an $R$-algebra
homomorphism $\phi : M \toₐ[R] \Lambda$ sending every $s \in S_M$ to a unit in $\Lambda$. -/
def eulerLocalizationLiftAlgHom {R M Λ : Type*} [CommRing R] [CommRing M] [CommRing Λ]
    [Algebra R M] [Algebra R Λ] (S : Submonoid M) (Mloc : Type*) [CommRing Mloc]
    [Algebra M Mloc] [Algebra R Mloc] [IsScalarTower R M Mloc] [IsLocalization S Mloc]
    (φ : M →ₐ[R] Λ) (hS : ∀ s : S, IsUnit (φ s)) :
    Mloc →ₐ[R] Λ where
  toRingHom := IsLocalization.lift (M := S) (g := φ.toRingHom) hS
  commutes' r := by
    change (IsLocalization.lift (M := S) (g := φ.toRingHom) hS) (algebraMap R Mloc r) =
      algebraMap R Λ r
    rw [IsScalarTower.algebraMap_apply R M Mloc r, IsLocalization.lift_eq]
    exact φ.commutes r

@[simp, grind =]
theorem eulerLocalizationLiftAlgHom_algebraMap {R M Λ : Type*} [CommRing R] [CommRing M]
    [CommRing Λ] [Algebra R M] [Algebra R Λ] (S : Submonoid M) (Mloc : Type*) [CommRing Mloc]
    [Algebra M Mloc] [Algebra R Mloc] [IsScalarTower R M Mloc] [IsLocalization S Mloc]
    (φ : M →ₐ[R] Λ) (hS : ∀ s : S, IsUnit (φ s)) (m : M) :
    eulerLocalizationLiftAlgHom S Mloc φ hS (algebraMap M Mloc m) = φ m :=
  IsLocalization.lift_eq hS m

theorem eulerLocalizationLiftAlgHom_comp {R M Λ : Type*} [CommRing R] [CommRing M]
    [CommRing Λ] [Algebra R M] [Algebra R Λ] (S : Submonoid M) (Mloc : Type*) [CommRing Mloc]
    [Algebra M Mloc] [Algebra R Mloc] [IsScalarTower R M Mloc] [IsLocalization S Mloc]
    (φ : M →ₐ[R] Λ) (hS : ∀ s : S, IsUnit (φ s)) :
    (eulerLocalizationLiftAlgHom S Mloc φ hS).comp (IsScalarTower.toAlgHom R M Mloc) = φ := by
  ext m; exact eulerLocalizationLiftAlgHom_algebraMap S Mloc φ hS m

/-- Uniqueness of the $R$-algebra lift $\widetilde{\Phi} : S_M^{-1} M \toₐ[R] \Lambda$. -/
theorem eulerLocalizationLiftAlgHom_unique {R M Λ : Type*} [CommRing R] [CommRing M]
    [CommRing Λ] [Algebra R M] [Algebra R Λ] (S : Submonoid M) (Mloc : Type*) [CommRing Mloc]
    [Algebra M Mloc] [Algebra R Mloc] [IsScalarTower R M Mloc] [IsLocalization S Mloc]
    (φ : M →ₐ[R] Λ) (hS : ∀ s : S, IsUnit (φ s)) (ψ : Mloc →ₐ[R] Λ)
    (hψ : ψ.comp (IsScalarTower.toAlgHom R M Mloc) = φ) :
    ψ = eulerLocalizationLiftAlgHom S Mloc φ hS := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext S
  ext m
  have hm := DFunLike.congr_fun hψ m
  simpa [eulerLocalizationLiftAlgHom_algebraMap] using hm

/-- **Injectivity criterion via Euler localization**: if $\lambda : M \to S_M^{-1} M$ is injective
and the induced lift $\widetilde{\Phi} : S_M^{-1} M \to \Lambda$ is injective (e.g. an isomorphism),
then $\phi : M \to \Lambda$ is injective. -/
theorem injective_of_eulerLocalizationLift_injective {R M Λ : Type*} [CommRing R]
    [CommRing M] [CommRing Λ] [Algebra R M] [Algebra R Λ] (S : Submonoid M) (Mloc : Type*)
    [CommRing Mloc] [Algebra M Mloc] [Algebra R Mloc] [IsScalarTower R M Mloc]
    [IsLocalization S Mloc] (φ : M →ₐ[R] Λ) (hS : ∀ s : S, IsUnit (φ s))
    (hloc : Function.Injective (algebraMap M Mloc))
    (hlift : Function.Injective (eulerLocalizationLiftAlgHom S Mloc φ hS)) :
    Function.Injective φ := by
  intro m₁ m₂ h
  apply hloc
  apply hlift
  rw [eulerLocalizationLiftAlgHom_algebraMap, eulerLocalizationLiftAlgHom_algebraMap, h]

end EulerLocalizationFactorization

/-! ### 4. Bundling–Integrality Pullback Pasting -/

section BundlingIntegrality

/-- Outer square commutativity $\lambda_B \circ (\eta \circ \Psi) = (\eta_{\mathrm{loc}} \circ
\mathrm{incl}) \circ \phi_{\mathrm{geom}}$. -/
theorem bundlingIntegrality_comm {R Ω M Γ Λ B Bloc : Type*} [CommRing R]
    [CommRing Ω] [CommRing M] [CommRing Γ] [CommRing Λ] [CommRing B] [CommRing Bloc]
    [Algebra R Ω] [Algebra R M] [Algebra R Γ] [Algebra R Λ] [Algebra R B] [Algebra R Bloc]
    {Ψ : Ω →ₐ[R] M} {φGeom : Ω →ₐ[R] Γ} {φHom' : M →ₐ[R] Λ} {incl : Γ →ₐ[R] Λ}
    {η : M →ₐ[R] B} {ηLoc : Λ →ₐ[R] Bloc} {locB : B →ₐ[R] Bloc}
    (htop : φHom'.comp Ψ = incl.comp φGeom) (hbot : ηLoc.comp φHom' = locB.comp η) :
    locB.comp (η.comp Ψ) = (ηLoc.comp incl).comp φGeom := by
  rw [← AlgHom.comp_assoc, ← hbot, AlgHom.comp_assoc, htop, ← AlgHom.comp_assoc]

/-- **Bundling–integrality pasted pullback lifting**: combining a fixed-point pullback square with
tom Dieck's Borel integrality theorem yields unique elementwise pullback lifting for the outer
bundling square. -/
theorem bundlingIntegrality_existsUnique {R Ω M Γ Λ B Bloc : Type*} [CommRing R]
    [CommRing Ω] [CommRing M] [CommRing Γ] [CommRing Λ] [CommRing B] [CommRing Bloc]
    [Algebra R Ω] [Algebra R M] [Algebra R Γ] [Algebra R Λ] [Algebra R B] [Algebra R Bloc]
    {Ψ : Ω →ₐ[R] M} {φGeom : Ω →ₐ[R] Γ} {φHom' : M →ₐ[R] Λ} {incl : Γ →ₐ[R] Λ}
    {η : M →ₐ[R] B} {ηLoc : Λ →ₐ[R] Bloc} {locB : B →ₐ[R] Bloc}
    (hpb_top : ∀ (m : M) (γ : Γ), φHom' m = incl γ → ∃! x : Ω, Ψ x = m ∧ φGeom x = γ)
    (htop : φHom'.comp Ψ = incl.comp φGeom)
    (hbot : ηLoc.comp φHom' = locB.comp η)
    (hφHom'_inj : Function.Injective φHom')
    (hlocB_inj : Function.Injective locB)
    (hint : ∀ z : Λ, ηLoc z ∈ Set.range locB → z ∈ Set.range φHom') :
    ∀ (b : B) (γ : Γ), locB b = (ηLoc.comp incl) γ →
      ∃! x : Ω, (η.comp Ψ) x = b ∧ φGeom x = γ := by
  intro b γ hmatch
  have hz_mem : incl γ ∈ Set.range φHom' := hint (incl γ) ⟨b, hmatch⟩
  rcases hz_mem with ⟨m, hm⟩
  have hηm : η m = b := by
    apply hlocB_inj
    have hb : ηLoc (φHom' m) = locB (η m) := DFunLike.congr_fun hbot m
    exact hb.symm.trans (by simpa [hm] using hmatch.symm)
  rcases hpb_top m γ hm with ⟨x, ⟨hΨx, hφx⟩, huniq⟩
  refine ⟨x, ⟨by simp [hΨx, hηm], hφx⟩, fun x' ⟨_, hφx'⟩ ↦ huniq x' ⟨?_, hφx'⟩⟩
  apply hφHom'_inj
  have hc := DFunLike.congr_fun htop x'
  simp only [AlgHom.comp_apply] at hc
  rw [hc, hφx', ← hm]

/-- Categorical `CommRingCat` pullback upgrade for the pasted bundling–integrality square. -/
theorem isPullback_bundlingIntegrality_commRingCat.{u} {R : Type*} [CommRing R]
    {Ω M Γ Λ B Bloc : Type u} [CommRing Ω] [CommRing M] [CommRing Γ] [CommRing Λ]
    [CommRing B] [CommRing Bloc] [Algebra R Ω] [Algebra R M] [Algebra R Γ] [Algebra R Λ]
    [Algebra R B] [Algebra R Bloc]
    (Ψ : Ω →ₐ[R] M) (φGeom : Ω →ₐ[R] Γ) (φHom' : M →ₐ[R] Λ) (incl : Γ →ₐ[R] Λ)
    (η : M →ₐ[R] B) (ηLoc : Λ →ₐ[R] Bloc) (locB : B →ₐ[R] Bloc)
    (hpb_top : ∀ (m : M) (γ : Γ), φHom' m = incl γ → ∃! x : Ω, Ψ x = m ∧ φGeom x = γ)
    (htop : φHom'.comp Ψ = incl.comp φGeom)
    (hbot : ηLoc.comp φHom' = locB.comp η)
    (hφHom'_inj : Function.Injective φHom')
    (hlocB_inj : Function.Injective locB)
    (hint : ∀ z : Λ, ηLoc z ∈ Set.range locB → z ∈ Set.range φHom') :
    IsPullback (CommRingCat.ofHom (η.comp Ψ).toRingHom) (CommRingCat.ofHom φGeom.toRingHom)
      (CommRingCat.ofHom locB.toRingHom) (CommRingCat.ofHom (ηLoc.comp incl).toRingHom) :=
  isPullback_commRingCat_of_existsUnique _ _ _ _
    (congrArg AlgHom.toRingHom (bundlingIntegrality_comm htop hbot))
    (bundlingIntegrality_existsUnique hpb_top htop hbot hφHom'_inj hlocB_inj hint)

end BundlingIntegrality

/-! ### 5. Dress–Green Mackey Double-Coset Transfer Obstruction -/

section MackeyTransferObstruction

open _root_.AlgebraicTopology (MackeyFunctor map_conj_inf_map_conj_inv_eq)

private lemma normal_map_conj_self {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (g : G) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ‹H.Normal›.conj_mem y hy g,
    fun hx ↦ ⟨g⁻¹ * x * g, ?_, by group⟩⟩
  simpa [mul_assoc] using ‹H.Normal›.conj_mem x hx g⁻¹

private lemma tr_conj_res_eq_of_eq {R G : Type*} [Semiring R] [Group G] [Finite G]
    (M : MackeyFunctor R G) {H K₁ K₂ : Subgroup G} (g : G)
    (h1 : K₁ ≤ H) (h2 : K₂ ≤ H) (hc : K₂.map (MulAut.conj g).toMonoidHom = K₁)
    (he1 : K₁ = H) (he2 : K₂ = H)
    (hweyl : ∀ (g : G) (hg : H.map (MulAut.conj g).toMonoidHom = H), M.conj g hg = LinearMap.id)
    (e : M.obj H) :
    M.tr h1 (M.conj g hc (M.res h2 e)) = e := by
  subst he1; subst he2
  rw [hweyl g hc, LinearMap.id_apply, M.res_refl_apply, M.tr_refl_apply]

/-- For a normal subgroup $H \trianglelefteq G$ of a finite group $G$ on which a Mackey functor $M$
acts Weyl-trivially, the Mackey double-coset formula gives
$\mathrm{res}_H^\top(\mathrm{tr}_H^\top(e)) = [G : H] \cdot e$. -/
theorem mackey_res_tr_top_eq_index_smul {R G : Type*} [Semiring R] [Group G] [Finite G]
    (M : MackeyFunctor R G) (H : Subgroup G) [H.Normal]
    (hweyl : ∀ (g : G) (hg : H.map (MulAut.conj g).toMonoidHom = H), M.conj g hg = LinearMap.id)
    (e : M.obj H) :
    M.res (le_top : H ≤ ⊤) (M.tr (le_top : H ≤ ⊤) e) = H.index • e := by
  classical
  let topG : Subgroup G := ⊤
  let DC := DoubleCoset.Quotient (H.subgroupOf topG : Set topG) (H.subgroupOf topG : Set topG)
  let _ : Fintype DC := Fintype.ofFinite DC
  have hcomp := DFunLike.congr_fun (M.mackey (le_top : H ≤ topG) (le_top : H ≤ topG)) e
  rw [LinearMap.comp_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply] at hcomp
  have hterm : ∀ D : DC,
      ((M.tr (inf_le_left :
          H ⊓ H.map (MulAut.conj ((Quotient.out D : topG) : G)).toMonoidHom ≤ H)).comp
        ((M.conj ((Quotient.out D : topG) : G) (map_conj_inf_map_conj_inv_eq H H _)).comp
          (M.res (inf_le_left :
            H ⊓ H.map (MulAut.conj ((Quotient.out D : topG) : G)⁻¹).toMonoidHom ≤ H)))) e = e := by
    intro D
    let g : G := (Quotient.out D : topG)
    exact tr_conj_res_eq_of_eq M g inf_le_left inf_le_left (map_conj_inf_map_conj_inv_eq H H g)
      (by rw [normal_map_conj_self H g, inf_idem])
      (by rw [normal_map_conj_self H g⁻¹, inf_idem]) hweyl e
  rw [hcomp, Finset.sum_congr rfl fun D _ ↦ hterm D, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card DC = H.index := by
    have hidx : (H.subgroupOf topG).index = H.index := by
      change H.relIndex ⊤ = H.index
      exact H.relIndex_top_right
    rw [← hidx, TauCeti.index_eq_sum_relIndex_mackeySubgroup (H.subgroupOf topG)
      (H.subgroupOf topG)]
    have h1 : ∀ D : DC,
        (TauCeti.mackeySubgroup (Quotient.out D) (H.subgroupOf topG)
          (H.subgroupOf topG)).relIndex (H.subgroupOf topG) = 1 := by
      intro D
      have hsub : TauCeti.mackeySubgroup (Quotient.out D) (H.subgroupOf topG)
          (H.subgroupOf topG) = H.subgroupOf topG := by
        ext x
        simp only [TauCeti.mem_mackeySubgroup_iff, Subgroup.mem_subgroupOf]
        refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
        have hnorm : ((Quotient.out D : topG) : G)⁻¹ * (x : G) *
            ((Quotient.out D : topG) : G) ∈ H := by
          simpa [mul_assoc] using
            ‹H.Normal›.conj_mem (x : G) hx ((Quotient.out D : topG) : G)⁻¹
        simpa [Subgroup.coe_mul] using hnorm
      rw [hsub, Subgroup.relIndex_self]
    rw [Finset.sum_congr rfl fun D _ ↦ h1 D, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one]
  rw [hcard]

/-- **Mackey transfer obstruction to fixed-point injectivity**: if $H \trianglelefteq G$ is a
normal subgroup on which $M$ acts Weyl-trivially, $\phi_G(\mathrm{tr}_H^\top(e)) = 0$, and
$[G : H] \cdot \phi_H(e) \neq 0$, then $c = \mathrm{tr}_H^\top(e) \in M(\top)$ satisfies $c \neq 0$,
$\mathrm{res}_H^\top(c) = [G : H] \cdot e \neq 0$, $\phi_G(c) = 0$, and $\phi_G$ is not
injective. -/
theorem mackey_transfer_ne_zero_mem_ker_of_proper_index {R G ΛG ΛH : Type*} [Semiring R]
    [Group G] [Finite G] [AddCommMonoid ΛG] [AddCommMonoid ΛH]
    (M : MackeyFunctor R G) (H : Subgroup G) [H.Normal]
    (hweyl : ∀ (g : G) (hg : H.map (MulAut.conj g).toMonoidHom = H), M.conj g hg = LinearMap.id)
    (φG : M.obj ⊤ →+ ΛG) (φH : M.obj H →+ ΛH)
    (htr_ker : ∀ y : M.obj H, φG (M.tr (le_top : H ≤ ⊤) y) = 0)
    {e : M.obj H} (hne : H.index • φH e ≠ 0) :
    M.tr (le_top : H ≤ ⊤) e ≠ 0 ∧
      M.res (le_top : H ≤ ⊤) (M.tr (le_top : H ≤ ⊤) e) = H.index • e ∧
      φG (M.tr (le_top : H ≤ ⊤) e) = 0 ∧
      ¬ Function.Injective φG := by
  have hres := mackey_res_tr_top_eq_index_smul M H hweyl e
  have hc_ne : M.tr (le_top : H ≤ ⊤) e ≠ 0 := by
    intro hc0
    apply hne
    have h0 : φH (M.res (le_top : H ≤ ⊤) (M.tr (le_top : H ≤ ⊤) e)) = 0 := by
      rw [hc0, map_zero, map_zero]
    rwa [hres, map_nsmul] at h0
  have hφG0 : φG (M.tr (le_top : H ≤ ⊤) e) = 0 := htr_ker e
  refine ⟨hc_ne, hres, hφG0, fun hinj ↦ hc_ne (hinj (hφG0.trans φG.map_zero.symm))⟩

end MackeyTransferObstruction

/-! ### 6. Relative Disk-Bundle Square and Fiber-Product Realizations -/

section RelativeDiskBundleAndFiberProd

/-- Fixed-point normal-bundle contribution $b_F = \overline{b}_F \otimes \prod_V e_V^{-|E_V|} \in
T_R(J)$ of a connected fixed-point component $F \subset M^G$ with normal bundle ranks `rankE`. -/
@[expose] def fixedPointComponentTensor (R : Type*) [CommRing R] (J : Type*) (rankE : J →₀ ℕ)
    (bBar : ClassifyingPolyRing R J) : FixedPointTensorRing R J :=
  AddMonoidAlgebra.single (natToIntFinsuppHom J rankE) bBar

/-- For any representation-rank function `rankV : J → ℕ` and any finite family of fixed-point
components $F_s \subset M^G$ ($s \in S$) whose classifying bordism classes $\overline{b}_{F_s}$
have factor degree bounded by `rankE s`, the total fixed-point class
$\sum_{s \in S} \Xi_\rho(b_{F_s})$ lies in the geometric cone $\mathrm{im}(\mathrm{incl})$. -/
theorem fixedPointSum_mem_geometricConeRange (R : Type*) [CommRing R] {J ι : Type*}
    (rankV : J → ℕ) (S : Finset ι) (rankE : ι → (J →₀ ℕ)) (bBar : ι → ClassifyingPolyRing R J)
    (hbound : ∀ s ∈ S, HasFactorDegreeLE (rankE s) (bBar s)) :
    (∑ s ∈ S, kochmanNormalDataAlgEquiv R rankV
      (fixedPointComponentTensor R J (rankE s) (bBar s))) ∈
      (geometricConeIncl R rankV).range :=
  Subalgebra.sum_mem (geometricConeIncl R rankV).range fun s hs ↦
    (kochman_mem_range_geometricConeIncl_iff rankV (rankE s) (bBar s)).mpr (hbound s hs)

/-- Disk-bundle polynomial generators for relative $(\mathcal{A}, \mathcal{P})$ geometric bordism
associated to nontrivial irreducible representations $J$ of ranks `rankV : J → ℕ`:
- `Sum.inl V` represents the point disk bundle $[D(V \to \mathrm{pt})]$;
- `Sum.inr ⟨V, d, hd⟩` ($d \ge \rho(V) + 1$) represents the projective-space disk bundle
  $[D(\gamma^1 \otimes V \to \mathbb{P}^{d - \rho(V)})]$. -/
abbrev DiskBundleGen {J : Type*} (rankV : J → ℕ) : Type _ :=
  J ⊕ NormalDataVar rankV

/-- Relative $(\mathcal{A}, \mathcal{P})$ geometric disk-bundle polynomial $R$-algebra
generated by point and projective-space disk bundles for `rankV : J → ℕ`. -/
abbrev RelGeomBordism (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) : Type _ :=
  MvPolynomial (DiskBundleGen rankV) R

/-- Forward $R$-algebra homomorphism of `kappaGeomAlgEquiv`. -/
def kappaGeomToFun (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    RelGeomBordism R rankV →ₐ[R] GeometricConeRing R rankV :=
  MvPolynomial.aeval fun g ↦
    match g with
    | Sum.inl V => AddMonoidAlgebra.single (Finsupp.single V 1) 1
    | Sum.inr v => AddMonoidAlgebra.single 0 (MvPolynomial.X v)

/-- Inverse $R$-algebra homomorphism of `kappaGeomAlgEquiv`. -/
def kappaGeomInvFun (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    GeometricConeRing R rankV →ₐ[R] RelGeomBordism R rankV :=
  let onPoly : MvPolynomial (NormalDataVar rankV) R →ₐ[R] RelGeomBordism R rankV :=
    MvPolynomial.aeval fun v ↦ MvPolynomial.X (Sum.inr v)
  let monHom : Multiplicative (J →₀ ℕ) →* RelGeomBordism R rankV :=
    { toFun := fun m ↦ (Multiplicative.toAdd m).prod fun V n ↦ MvPolynomial.X (Sum.inl V) ^ n
      map_one' := by
        change ((0 : J →₀ ℕ).prod fun V n ↦
          (MvPolynomial.X (Sum.inl V) : RelGeomBordism R rankV) ^ n) = 1
        exact Finsupp.prod_zero_index
      map_mul' := fun m₁ m₂ ↦ by
        have hm : Multiplicative.toAdd (m₁ * m₂) =
            Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂ := rfl
        rw [hm]
        exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _) }
  AddMonoidAlgebra.liftNCAlgHom onPoly monHom fun _ _ ↦ Commute.all _ _

/-- Relative geometric fixed-point $R$-algebra isomorphism
$\kappa_{\mathrm{geom}} : \mathrm{RelGeomBordism}(R, \rho) \simeq_R \Gamma_R(\rho)$. -/
def kappaGeomAlgEquiv (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    RelGeomBordism R rankV ≃ₐ[R] GeometricConeRing R rankV := by
  refine AlgEquiv.ofAlgHom (kappaGeomToFun R rankV) (kappaGeomInvFun R rankV) ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext'
    · refine MonoidHom.ext fun m ↦ ?_
      induction m using Multiplicative.rec with | ofAdd α =>
      induction α using Finsupp.induction_linear with
      | zero =>
        change kappaGeomToFun R rankV (kappaGeomInvFun R rankV (AddMonoidAlgebra.single 0 1)) =
          AddMonoidAlgebra.single 0 1
        have h1 : (AddMonoidAlgebra.single (0 : J →₀ ℕ)
            (1 : MvPolynomial (NormalDataVar rankV) R)) = 1 := rfl
        rw [h1, map_one, map_one]
      | add f g hf hg =>
        have hmul : (AddMonoidAlgebra.single (f + g)
            (1 : MvPolynomial (NormalDataVar rankV) R)) =
            AddMonoidAlgebra.single f 1 * AddMonoidAlgebra.single g 1 := by
          classical rw [AddMonoidAlgebra.single_mul_single, mul_one]
        change kappaGeomToFun R rankV (kappaGeomInvFun R rankV (AddMonoidAlgebra.single f 1)) =
          AddMonoidAlgebra.single f 1 at hf
        change kappaGeomToFun R rankV (kappaGeomInvFun R rankV (AddMonoidAlgebra.single g 1)) =
          AddMonoidAlgebra.single g 1 at hg
        change kappaGeomToFun R rankV
            (kappaGeomInvFun R rankV (AddMonoidAlgebra.single (f + g) 1)) =
          AddMonoidAlgebra.single (f + g) 1
        rw [hmul, map_mul, map_mul]
        exact congrArg₂ (· * ·) hf hg
      | single V n =>
        change kappaGeomToFun R rankV
            (kappaGeomInvFun R rankV (AddMonoidAlgebra.single (Finsupp.single V n) 1)) =
          AddMonoidAlgebra.single (Finsupp.single V n) 1
        have hinv : kappaGeomInvFun R rankV (AddMonoidAlgebra.single (Finsupp.single V n) 1) =
            (MvPolynomial.X (Sum.inl V) : RelGeomBordism R rankV) ^ n := by
          simp [kappaGeomInvFun, Finsupp.prod_single_index]
        rw [hinv, map_pow]
        have hto : kappaGeomToFun R rankV (MvPolynomial.X (Sum.inl V)) =
            AddMonoidAlgebra.single (Finsupp.single V 1) 1 := by simp [kappaGeomToFun]
        rw [hto]
        classical rw [AddMonoidAlgebra.single_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one]
    · apply MvPolynomial.algHom_ext
      intro v
      change kappaGeomToFun R rankV
          (kappaGeomInvFun R rankV (AddMonoidAlgebra.single 0 (MvPolynomial.X v))) =
        AddMonoidAlgebra.single 0 (MvPolynomial.X v)
      have hinv : kappaGeomInvFun R rankV (AddMonoidAlgebra.single 0 (MvPolynomial.X v)) =
          MvPolynomial.X (Sum.inr v) := by
        simp [kappaGeomInvFun, Finsupp.prod_zero_index]
      rw [hinv]
      simp [kappaGeomToFun]
  · apply MvPolynomial.algHom_ext
    rintro (V | v)
    · change kappaGeomInvFun R rankV (kappaGeomToFun R rankV (MvPolynomial.X (Sum.inl V))) =
        MvPolynomial.X (Sum.inl V)
      have hto : kappaGeomToFun R rankV (MvPolynomial.X (Sum.inl V)) =
          AddMonoidAlgebra.single (Finsupp.single V 1) 1 := by simp [kappaGeomToFun]
      rw [hto]
      simp [kappaGeomInvFun, Finsupp.prod_single_index]
    · change kappaGeomInvFun R rankV (kappaGeomToFun R rankV (MvPolynomial.X (Sum.inr v))) =
        MvPolynomial.X (Sum.inr v)
      have hto : kappaGeomToFun R rankV (MvPolynomial.X (Sum.inr v)) =
          AddMonoidAlgebra.single 0 (MvPolynomial.X v) := by simp [kappaGeomToFun]
      rw [hto]
      simp [kappaGeomInvFun, Finsupp.prod_zero_index]

/-- Evaluation of `kappaGeomAlgEquiv` on a point disk-bundle generator `Sum.inl V`. -/
@[simp]
theorem kappaGeomAlgEquiv_inl (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) (V : J) :
    kappaGeomAlgEquiv R rankV (MvPolynomial.X (Sum.inl V)) =
      AddMonoidAlgebra.single (Finsupp.single V 1) 1 := by
  simp [kappaGeomAlgEquiv, kappaGeomToFun]

/-- Evaluation of `kappaGeomAlgEquiv` on a projective disk-bundle generator `Sum.inr v`. -/
@[simp]
theorem kappaGeomAlgEquiv_inr (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ)
    (v : NormalDataVar rankV) :
    kappaGeomAlgEquiv R rankV (MvPolynomial.X (Sum.inr v)) =
      AddMonoidAlgebra.single 0 (MvPolynomial.X v) := by
  simp [kappaGeomAlgEquiv, kappaGeomToFun]

/-- Relative homotopy fixed-point $R$-algebra isomorphism
$\kappa_{\mathrm{hom}} : T_R(J) \simeq_R \Lambda_R(\rho)$. -/
@[expose] def kappaHomAlgEquiv (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    FixedPointTensorRing R J ≃ₐ[R] NormalDataRing R rankV :=
  kochmanNormalDataAlgEquiv R rankV

/-- Evaluation of `kappaHomAlgEquiv` on an Euler class $1 \otimes e_V$. -/
theorem kappaHomAlgEquiv_euler (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) (V : J) :
    kappaHomAlgEquiv R rankV (AddMonoidAlgebra.single (Finsupp.single V (-1 : ℤ)) 1) =
      normalEuler R rankV V := by
  simp [kappaHomAlgEquiv, normalEuler_def]

/-- Relative Pontryagin–Thom $R$-algebra homomorphism
$\Psi_{[\mathcal{A}, \mathcal{P}]} : \mathrm{RelGeomBordism}(R, \rho) \to_R T_R(J)$, mapping each
projective disk bundle $D(\gamma^1 \otimes V \to \mathbb{P}^{d - \rho(V)})$ via its tangential
stable normal bundle (`whitneyAntipodeSeq R V (d - rankV V)`) rather than its normal bundle. -/
def relPontryaginThom (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    RelGeomBordism R rankV →ₐ[R] FixedPointTensorRing R J :=
  MvPolynomial.aeval fun g ↦
    match g with
    | Sum.inl V => AddMonoidAlgebra.single (Finsupp.single V 1) 1
    | Sum.inr v =>
      AddMonoidAlgebra.single (Finsupp.single v.rep 1)
        (whitneyAntipodeSeq R v.rep (v.deg - rankV v.rep))

/-- Relative Whitney-antipode normal-vs-tangential cancellation for arbitrary irreducible
representation ranks `rankV : J → ℕ`:
$(\iota \circ \kappa_{\mathrm{hom}}) \circ \Psi_{[\mathcal{A}, \mathcal{P}]} =
\mathrm{incl} \circ \kappa_{\mathrm{geom}}$. -/
theorem kappaSquare_comm (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    ((normalDataInvolution R rankV).toAlgHom.comp (kappaHomAlgEquiv R rankV).toAlgHom).comp
        (relPontryaginThom R rankV) =
      (geometricConeIncl R rankV).comp (kappaGeomAlgEquiv R rankV).toAlgHom := by
  apply MvPolynomial.algHom_ext
  rintro (V | ⟨V, d, hd⟩)
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, relPontryaginThom, MvPolynomial.aeval_X,
      kappaHomAlgEquiv, kochmanNormalDataAlgEquiv_laurentSingle, ← normalEulerInv_def,
      normalDataInvolution_normalEulerInv, kappaGeomAlgEquiv_inl]
    change normalEulerInv R rankV V =
      AddMonoidAlgebra.mapDomainAlgHom R (MvPolynomial (NormalDataVar rankV) R)
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
        (AddMonoidAlgebra.single (Finsupp.single V 1) 1)
    simp [normalEulerInv_def]
  · have hd' : rankV V + 1 ≤ d := hd
    let m : ℕ+ := ⟨d - rankV V, by omega⟩
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, relPontryaginThom, MvPolynomial.aeval_X,
      kappaHomAlgEquiv, normalDataInvolution_kochman, tensorWhitneyAntipode_single,
      kappaGeomAlgEquiv_inr]
    change kochmanNormalDataAlgEquiv R rankV
      (AddMonoidAlgebra.single (Finsupp.single V 1)
        (whitneyAntipode R J (whitneyAntipodeSeq R V m.1))) = _
    rw [← whitneyAntipode_classifyingGen R V m, whitneyAntipode_involutive R J,
      ← kochmanNormalDataAlgEquiv_symm_normalVar R rankV V d hd', AlgEquiv.apply_symm_apply]
    symm
    change AddMonoidAlgebra.mapDomainAlgHom R (MvPolynomial (NormalDataVar rankV) R)
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
        (AddMonoidAlgebra.single 0 (MvPolynomial.X ⟨V, d, hd⟩)) =
      normalVar R rankV V d hd'
    simp [normalVar_def]

/-- Injectivity of the relative Pontryagin–Thom homomorphism `relPontryaginThom` for arbitrary
representation ranks `rankV : J → ℕ`. -/
theorem injective_relPontryaginThom (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    Function.Injective (relPontryaginThom R rankV) := by
  intro x y hxy
  have hcomm := DFunLike.congr_fun (kappaSquare_comm R rankV)
  have heq : geometricConeIncl R rankV (kappaGeomAlgEquiv R rankV x) =
      geometricConeIncl R rankV (kappaGeomAlgEquiv R rankV y) :=
    (hcomm x).symm.trans (by rw [AlgHom.comp_apply, AlgHom.comp_apply, hxy]; exact hcomm y)
  exact (kappaGeomAlgEquiv R rankV).injective (injective_geometricConeIncl R rankV heq)

/-- Commutativity of tom Dieck's fixed-point square
$(\iota \circ \phi_{\mathrm{hom}}) \circ \Psi = \mathrm{incl} \circ \phi_{\mathrm{geom}}$ for
arbitrary irreducible representation ranks `rankV : J → ℕ`. -/
theorem tomDieck_fixedPointSquare_comm_of_rank (R : Type*) [CommRing R] {J ΩG MG : Type*}
    [CommRing ΩG] [CommRing MG] [Algebra R ΩG] [Algebra R MG] (rankV : J → ℕ)
    (jGeom : ΩG →ₐ[R] RelGeomBordism R rankV)
    (jHom : MG →ₐ[R] FixedPointTensorRing R J)
    (Ψ : ΩG →ₐ[R] MG)
    (hj_comm : jHom.comp Ψ = (relPontryaginThom R rankV).comp jGeom) :
    (((normalDataInvolution R rankV).toAlgHom.comp
        (kappaHomAlgEquiv R rankV).toAlgHom).comp jHom).comp Ψ =
      (geometricConeIncl R rankV).comp ((kappaGeomAlgEquiv R rankV).toAlgHom.comp jGeom) := by
  rw [AlgHom.comp_assoc, hj_comm, ← AlgHom.comp_assoc, kappaSquare_comm R rankV, AlgHom.comp_assoc]

/-- Fiber-product $R$-subalgebra `{(b, x) ∈ B × X | f b = g x}` of two $R$-algebra homomorphisms. -/
@[expose] def fiberProdSubalgebra {R B X L : Type*} [CommRing R] [CommRing B] [CommRing X]
    [CommRing L] [Algebra R B] [Algebra R X] [Algebra R L]
    (f : B →ₐ[R] L) (g : X →ₐ[R] L) : Subalgebra R (B × X) :=
  AlgHom.equalizer (f.comp (AlgHom.fst R B X)) (g.comp (AlgHom.snd R B X))

/-- Membership characterization for `fiberProdSubalgebra`. -/
theorem mem_fiberProdSubalgebra_iff {R B X L : Type*} [CommRing R] [CommRing B]
    [CommRing X] [CommRing L] [Algebra R B] [Algebra R X] [Algebra R L]
    (f : B →ₐ[R] L) (g : X →ₐ[R] L) (p : B × X) :
    p ∈ fiberProdSubalgebra f g ↔ f p.1 = g p.2 :=
  Iff.rfl

/-- First projection $R$-algebra homomorphism from `fiberProdSubalgebra f g` to `B`. -/
@[expose] def fiberProdFst {R B X L : Type*} [CommRing R] [CommRing B] [CommRing X] [CommRing L]
    [Algebra R B] [Algebra R X] [Algebra R L]
    (f : B →ₐ[R] L) (g : X →ₐ[R] L) : fiberProdSubalgebra f g →ₐ[R] B :=
  (AlgHom.fst R B X).comp (fiberProdSubalgebra f g).val

/-- Second projection $R$-algebra homomorphism from `fiberProdSubalgebra f g` to `X`. -/
@[expose] def fiberProdSnd {R B X L : Type*} [CommRing R] [CommRing B] [CommRing X] [CommRing L]
    [Algebra R B] [Algebra R X] [Algebra R L]
    (f : B →ₐ[R] L) (g : X →ₐ[R] L) : fiberProdSubalgebra f g →ₐ[R] X :=
  (AlgHom.snd R B X).comp (fiberProdSubalgebra f g).val

/-- Functorial $R$-algebra map on the right factor of `fiberProdSubalgebra` induced by `h : X → Y`
satisfying `gY ∘ h = gX`. -/
def fiberProdMapRight {R B X Y L : Type*} [CommRing R] [CommRing B] [CommRing X]
    [CommRing Y] [CommRing L] [Algebra R B] [Algebra R X] [Algebra R Y] [Algebra R L]
    (f : B →ₐ[R] L) (gX : X →ₐ[R] L) (gY : Y →ₐ[R] L) (h : X →ₐ[R] Y)
    (hcomm : gY.comp h = gX) :
    fiberProdSubalgebra f gX →ₐ[R] fiberProdSubalgebra f gY :=
  ((fiberProdFst f gX).prod (h.comp (fiberProdSnd f gX))).codRestrict
    (fiberProdSubalgebra f gY) fun x ↦ by
      have hx : f x.1.1 = gX x.1.2 := x.2
      have hc : gY (h x.1.2) = gX x.1.2 := DFunLike.congr_fun hcomm x.1.2
      exact hx.trans hc.symm

/-- Injectivity of `fiberProdMapRight` when the right-factor map `h` is injective. -/
theorem injective_fiberProdMapRight {R B X Y L : Type*} [CommRing R] [CommRing B]
    [CommRing X] [CommRing Y] [CommRing L] [Algebra R B] [Algebra R X] [Algebra R Y] [Algebra R L]
    {f : B →ₐ[R] L} {gX : X →ₐ[R] L} {gY : Y →ₐ[R] L} {h : X →ₐ[R] Y}
    (hcomm : gY.comp h = gX) (hh : Function.Injective h) :
    Function.Injective (fiberProdMapRight f gX gY h hcomm) := by
  intro x y hxy
  have hb : x.1.1 = y.1.1 := congrArg (fun u : fiberProdSubalgebra f gY ↦ u.1.1) hxy
  have hx2 : h x.1.2 = h y.1.2 := congrArg (fun u : fiberProdSubalgebra f gY ↦ u.1.2) hxy
  exact Subtype.ext (Prod.ext hb (hh hx2))

/-- Injectivity of `e ∘ fiberProdSnd f gX` when `f` is injective and `e` is an equivalence. -/
theorem injective_equiv_comp_fiberProdSnd {R B X Y L : Type*} [CommRing R] [CommRing B]
    [CommRing X] [CommRing Y] [CommRing L] [Algebra R B] [Algebra R X] [Algebra R Y] [Algebra R L]
    (f : B →ₐ[R] L) (hf : Function.Injective f) (gX : X →ₐ[R] L) (e : X ≃ₐ[R] Y) :
    Function.Injective (e.toAlgHom.comp (fiberProdSnd f gX)) := by
  intro x y hxy
  have h2 : x.1.2 = y.1.2 := e.injective hxy
  have h1 : x.1.1 = y.1.1 := hf (x.2.trans ((congrArg gX h2).trans y.2.symm))
  exact Subtype.ext (Prod.ext h1 h2)

/-- Image characterization of `e ∘ fiberProdSnd locB (SinvEta ∘ e)` as the integrality locus
`{x ∈ Λ | SinvEta x ∈ Set.range locB}`. -/
theorem range_equiv_comp_fiberProdSnd {R B T Λ L : Type*} [CommRing R] [CommRing B]
    [CommRing T] [CommRing Λ] [CommRing L] [Algebra R B] [Algebra R T] [Algebra R Λ] [Algebra R L]
    (locB : B →ₐ[R] L) (SinvEta : Λ →ₐ[R] L) (e : T ≃ₐ[R] Λ) :
    Set.range (e.toAlgHom.comp (fiberProdSnd locB (SinvEta.comp e.toAlgHom))) =
      {x : Λ | SinvEta x ∈ Set.range locB} := by
  ext x
  change (∃ m : fiberProdSubalgebra locB (SinvEta.comp e.toAlgHom), e m.1.2 = x) ↔
    SinvEta x ∈ Set.range locB
  refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ ⟨m.1.1, m.2⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  refine ⟨⟨(b, e.symm x), ?_⟩, e.apply_symm_apply x⟩
  change locB b = SinvEta (e (e.symm x))
  rw [e.apply_symm_apply]
  exact hb

/-- Quotient boundary homomorphism $X \to_+ L / \mathrm{im}(f)$ measuring the obstruction to
lifting an element of $X$ into `fiberProdSubalgebra f g`. -/
def fiberProdBdryHom {R B X L : Type*} [CommRing R] [CommRing B] [CommRing X] [CommRing L]
    [Algebra R B] [Algebra R X] [Algebra R L] (f : B →ₐ[R] L) (g : X →ₐ[R] L) :
    X →+ (L ⧸ f.toRingHom.toAddMonoidHom.range) :=
  (QuotientAddGroup.mk' f.toRingHom.toAddMonoidHom.range).comp g.toRingHom.toAddMonoidHom

/-- Left exactness `0 → fiberProdSubalgebra f g → X` when `f : B → L` is injective. -/
theorem exact_zero_fiberProdSnd {R B X L : Type*} [CommRing R] [CommRing B] [CommRing X]
    [CommRing L] [Algebra R B] [Algebra R X] [Algebra R L]
    {f : B →ₐ[R] L} (hf : Function.Injective f) (g : X →ₐ[R] L) :
    Function.Exact (0 : PUnit →+ fiberProdSubalgebra f g)
      (fiberProdSnd f g).toRingHom.toAddMonoidHom := by
  intro m
  change (fiberProdSnd f g m = 0) ↔ ∃ u : PUnit, (0 : PUnit →+ fiberProdSubalgebra f g) u = m
  refine ⟨fun hm2 ↦ ⟨PUnit.unit, ?_⟩, fun ⟨_, hu⟩ ↦ by rw [← hu]; rfl⟩
  have hm2' : m.1.2 = 0 := hm2
  have hm_eq : f m.1.1 = g m.1.2 := m.2
  have hm1' : m.1.1 = 0 := hf (by rw [hm_eq, hm2', map_zero, map_zero])
  exact (Subtype.ext (Prod.ext hm1' hm2')).symm

/-- Middle exactness `fiberProdSubalgebra f g → X → L / im(f)` at `X`. -/
theorem exact_fiberProdSnd_fiberProdBdryHom {R B X L : Type*} [CommRing R] [CommRing B]
    [CommRing X] [CommRing L] [Algebra R B] [Algebra R X] [Algebra R L]
    (f : B →ₐ[R] L) (g : X →ₐ[R] L) :
    Function.Exact (fiberProdSnd f g).toRingHom.toAddMonoidHom (fiberProdBdryHom f g) := by
  intro x
  change QuotientAddGroup.mk' f.toRingHom.toAddMonoidHom.range (g x) = 0 ↔
    ∃ m : fiberProdSubalgebra f g, m.1.2 = x
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨⟨(b, x), hb⟩, rfl⟩, fun ⟨m, hm⟩ ↦ ⟨m.1.1, hm ▸ m.2⟩⟩

end RelativeDiskBundleAndFiberProd

end PaperLib.AlgebraicTopology

end
