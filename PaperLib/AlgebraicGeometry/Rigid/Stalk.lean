module

public import PaperLib.AlgebraicGeometry.Rigid.AffinoidLaurentDescent
public import TauCeti.RingTheory.Affinoid.Subdomain.Completion
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.Topology.GTopology.StalkMap

import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Functorial Coordinate Presheaves, Local Stalks, Infinitesimal Jets, and Adic Completions

Coordinate presheaf pullbacks, filtered-colimit stalks $\mathcal{O}_{\mathrm{Sp}(A), x}$, locality,
faithful flatness over $A_{\mathfrak{m}_x}$, jet/adic completion equivalences, and Tate origin
witnesses for classical affinoid $K$-algebras (`Fact (IsAffinoidAlgebra K _)`).

## Main declarations

- `TauCeti.surjective_of_residue_comp`, `TauCeti.isLocalRing_of_residue_isUnit_iff`,
  `TauCeti.maximalIdeal_eq_ker_of_residue_isUnit_iff`,
  `TauCeti.comap_maximalIdeal_eq_of_residue_comp`,
  `TauCeti.residueFieldAlgEquivOfResidue`.
- `TauCeti.AffinoidSubdomain.ringPresheaf`, `AlgHom.weakAffinoidPresheafMap`,
  `AlgHom.weakAffinoidRingPresheafMap`, `TauCeti.AffinoidSubdomain.stalk`,
  `TauCeti.AffinoidSubdomain.germ`, `TauCeti.AffinoidSubdomain.toStalk`,
  `TauCeti.AffinoidSubdomain.stalkResidue`, `AlgHom.weakAffinoidStalkMap`,
  `AlgHom.weakAffinoidStalkAlgHom`.
- `TauCeti.AffinoidSubdomain.isUnit_germ_iff`, `TauCeti.AffinoidSubdomain.instIsLocalRingStalk`,
  `TauCeti.AffinoidSubdomain.stalkResidueFieldAlgEquiv`, `TauCeti.AffinoidSubdomain.locToStalk`,
  `TauCeti.AffinoidSubdomain.flat_toStalk`, `TauCeti.AffinoidSubdomain.faithfullyFlat_locToStalk`,
  `TauCeti.AffinoidSubdomain.quotientMaximalIdealPowStalkAlgEquiv`,
  `TauCeti.AffinoidSubdomain.adicCompletionStalkAlgEquiv`, `TauCeti.AffinoidSubdomain.tateOrigin`.
-/

public section

open CategoryTheory Opposite TauCeti AdicCompletion _root_.MvPowerSeries

universe u v

namespace TauCeti

section LocalRingOfResidue
variable {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A]
  {R : Type*} [CommRing R] [Algebra K R] {x : MaximalSpectrum A}

/-- A $K$-algebra map $R \to A / \mathfrak{m}_x$ composing with $\iota : A \to R$ to the quotient
projection is surjective. -/
theorem surjective_of_residue_comp {ι : A →ₐ[K] R} {ev : R →ₐ[K] (A ⧸ x.asIdeal)}
    (hcomp : ∀ a : A, ev (ι a) = Ideal.Quotient.mk x.asIdeal a) : Function.Surjective ev :=
  fun q ↦ let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective q; ⟨ι a, (hcomp a).trans ha⟩

/-- A $K$-algebra $R$ with a map $\mathrm{ev} : R \to A / \mathfrak{m}_x$ whose nonvanishing locus
equals $R^\times$ is a local ring. -/
theorem isLocalRing_of_residue_isUnit_iff {ev : R →ₐ[K] (A ⧸ x.asIdeal)}
    (hunit : ∀ z : R, IsUnit z ↔ ev z ≠ 0) : IsLocalRing R := by
  let _ := Ideal.Quotient.field x.asIdeal
  have _ : Nontrivial R := ev.toRingHom.domain_nontrivial
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  rw [mem_nonunits_iff, hunit, not_not] at ha hb ⊢
  rw [map_add, ha, hb, add_zero]

/-- If units of a local $K$-algebra $R$ are characterized by nonvanishing under
$\mathrm{ev} : R \to A / \mathfrak{m}_x$, then $\mathfrak{m}_R = \ker(\mathrm{ev})$. -/
theorem maximalIdeal_eq_ker_of_residue_isUnit_iff [IsLocalRing R]
    {ev : R →ₐ[K] (A ⧸ x.asIdeal)} (hunit : ∀ z : R, IsUnit z ↔ ev z ≠ 0) :
    IsLocalRing.maximalIdeal R = RingHom.ker ev.toRingHom := by
  ext z
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit, not_not, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- Pulling back the maximal ideal of $R$ along $\iota : A \to R$ recovers $\mathfrak{m}_x$ when
$\mathrm{ev} \circ \iota$ is the quotient map and units are characterized by $\mathrm{ev} \ne 0$. -/
theorem comap_maximalIdeal_eq_of_residue_comp [IsLocalRing R]
    {ι : A →ₐ[K] R} {ev : R →ₐ[K] (A ⧸ x.asIdeal)}
    (hcomp : ∀ a : A, ev (ι a) = Ideal.Quotient.mk x.asIdeal a)
    (hunit : ∀ z : R, IsUnit z ↔ ev z ≠ 0) :
    (IsLocalRing.maximalIdeal R).comap ι = x.asIdeal := by
  ext a
  rw [maximalIdeal_eq_ker_of_residue_isUnit_iff hunit, Ideal.mem_comap, RingHom.mem_ker]
  change ev (ι a) = 0 ↔ a ∈ x.asIdeal
  rw [hcomp, Ideal.Quotient.eq_zero_iff_mem]

/-- Canonical $K$-algebra isomorphism `ResidueField R ≃ₐ[K] A ⧸ x.asIdeal` induced by
$\mathrm{ev} : R \to A / \mathfrak{m}_x$ and $\iota : A \to R$. -/
noncomputable def residueFieldAlgEquivOfResidue [IsLocalRing R]
    (ι : A →ₐ[K] R) (ev : R →ₐ[K] (A ⧸ x.asIdeal))
    (hcomp : ∀ a : A, ev (ι a) = Ideal.Quotient.mk x.asIdeal a)
    (hunit : ∀ z : R, IsUnit z ↔ ev z ≠ 0) :
    IsLocalRing.ResidueField R ≃ₐ[K] (A ⧸ x.asIdeal) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal R) ev
      (fun _ hz ↦ by rwa [maximalIdeal_eq_ker_of_residue_isUnit_iff hunit] at hz))
    (Ideal.quotientMapₐ (IsLocalRing.maximalIdeal R) ι
      (comap_maximalIdeal_eq_of_residue_comp hcomp hunit).ge)
    (Ideal.Quotient.algHom_ext K <| AlgHom.ext hcomp)
    (Ideal.Quotient.algHom_ext K <| AlgHom.ext fun z ↦ by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ev z)
      change Ideal.quotientMapₐ (IsLocalRing.maximalIdeal R) ι
          (comap_maximalIdeal_eq_of_residue_comp hcomp hunit).ge (ev z) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) z
      rw [← ha]; refine Ideal.Quotient.eq.mpr ?_
      rw [maximalIdeal_eq_ker_of_residue_isUnit_iff hunit, RingHom.mem_ker]
      change ev (ι a - z) = 0
      rw [map_sub, hcomp, ha, sub_self])

/-- Evaluation of `residueFieldAlgEquivOfResidue` on a residue class equals `ev`. -/
@[simp] theorem residueFieldAlgEquivOfResidue_residue [IsLocalRing R]
    (ι : A →ₐ[K] R) (ev : R →ₐ[K] (A ⧸ x.asIdeal))
    (hcomp : ∀ a : A, ev (ι a) = Ideal.Quotient.mk x.asIdeal a)
    (hunit : ∀ z : R, IsUnit z ↔ ev z ≠ 0) (z : R) :
    residueFieldAlgEquivOfResidue ι ev hcomp hunit (IsLocalRing.residue R z) = ev z := by rfl

/-- Evaluation of `(residueFieldAlgEquivOfResidue ...).symm` on a quotient class equals the
residue of `ι`. -/
@[simp] theorem residueFieldAlgEquivOfResidue_symm_mk [IsLocalRing R]
    (ι : A →ₐ[K] R) (ev : R →ₐ[K] (A ⧸ x.asIdeal))
    (hcomp : ∀ a : A, ev (ι a) = Ideal.Quotient.mk x.asIdeal a)
    (hunit : ∀ z : R, IsUnit z ↔ ev z ≠ 0) (a : A) :
    (residueFieldAlgEquivOfResidue ι ev hcomp hunit).symm (Ideal.Quotient.mk x.asIdeal a) =
      IsLocalRing.residue R (ι a) := by rfl

end LocalRingOfResidue

end TauCeti

namespace TauCeti.AffinoidSubdomain

open PaperLib.AffinoidSubdomain

section RingPresheaf
variable {K : Type v} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]

/-- Ring-valued coordinate presheaf on classical affinoid subdomains of $\mathrm{Sp}(A)$. -/
@[expose] noncomputable def ringPresheaf : (AffinoidSubdomain K A)ᵒᵖ ⥤ CommRingCat.{u} :=
  presheaf ⋙ forget₂ (CommAlgCat.{u} K) CommRingCat.{u}

/-- Functor composition formula for `ringPresheaf`. -/
theorem ringPresheaf_def :
    ringPresheaf (K := K) (A := A) = presheaf ⋙ forget₂ (CommAlgCat.{u} K) CommRingCat.{u} := rfl

/-- Sections of `ringPresheaf` over an affinoid subdomain $U$ equal `CommRingCat.of U.sections`. -/
@[simp] theorem ringPresheaf_obj (U : AffinoidSubdomain K A) :
    (ringPresheaf (K := K) (A := A)).obj (op U) = CommRingCat.of U.sections := rfl

/-- Restriction morphism of `ringPresheaf` for an inclusion $U \le V$ of affinoid subdomains. -/
@[simp] theorem ringPresheaf_map {U V : AffinoidSubdomain K A} (h : U ≤ V) :
    (ringPresheaf (K := K) (A := A)).map (homOfLE h).op =
      CommRingCat.ofHom (restrict h).toRingHom := rfl

private theorem mem_of_asIdeal_le {x : MaximalSpectrum A} {U : AffinoidSubdomain K A}
    (hx : x ∈ U) (y : MaximalSpectrum A) (hy : x.asIdeal ≤ y.asIdeal) :
    y ∈ (U : Set (MaximalSpectrum A)) := by
  rwa [← MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top hy)]

private theorem mem_setEmbedding_of_mem {x : MaximalSpectrum A} {U : AffinoidSubdomain K A}
    (hx : x ∈ U) : x ∈ setEmbedding U := by rw [setEmbedding_apply]; exact hx
end RingPresheaf

section Stalk
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- Classical affinoid stalk $\mathcal{O}_{\mathrm{Sp}(A), x}$ at $x \in \mathrm{Sp}(A)$. -/
@[expose] noncomputable def stalk (x : MaximalSpectrum A) : CommRingCat.{u} :=
  ((weakGTopology (K := K) (A := A)).point x).presheafFiber.obj ringPresheaf

/-- Site-fiber formula for `stalk x`. -/
theorem stalk_def (x : MaximalSpectrum A) : stalk (K := K) x =
    ((weakGTopology (K := K) (A := A)).point x).presheafFiber.obj ringPresheaf := rfl

/-- Canonical $K$-algebra structure on `stalk x` induced via the global germ map on $\top$. -/
noncomputable instance instAlgebraStalk (x : MaximalSpectrum A) : Algebra K (stalk (K := K) x) :=
  RingHom.toAlgebra ((((weakGTopology (K := K) (A := A)).point x).toPresheafFiber ⊤
    ((weakGTopology (K := K) (A := A)).pointElement x
      (by rw [setEmbedding_apply]; exact SetLike.mem_coe.mp (by simp))) ringPresheaf).hom.comp
    (algebraMap K (⊤ : AffinoidSubdomain K A).sections))

private theorem algebraMap_stalk_eq (x : MaximalSpectrum A) (U : AffinoidSubdomain K A)
    (hx : x ∈ U) (c : K) : algebraMap K (stalk (K := K) x) c =
      (((weakGTopology (K := K) (A := A)).point x).toPresheafFiber U
        ((weakGTopology (K := K) (A := A)).pointElement x (mem_setEmbedding_of_mem hx))
        ringPresheaf).hom (algebraMap K U.sections c) := by
  have hw := ((weakGTopology (K := K) (A := A)).point x).toPresheafFiber_w_apply
    (homOfLE (le_top : U ≤ ⊤))
    ((weakGTopology (K := K) (A := A)).pointElement x (mem_setEmbedding_of_mem hx))
    ringPresheaf (algebraMap K (⊤ : AffinoidSubdomain K A).sections c)
  rw [Subsingleton.elim (((weakGTopology (K := K) (A := A)).point x).fiber.map
    (homOfLE (le_top : U ≤ ⊤)) _) ((weakGTopology (K := K) (A := A)).pointElement x
    (by rw [setEmbedding_apply]; exact SetLike.mem_coe.mp (by simp)))] at hw
  exact hw.symm.trans (congrArg _ (AlgHom.commutes (restrict (le_top : U ≤ ⊤)) c))

/-- Canonical $K$-algebra germ map $\mathcal{O}(U) \toₐ[K] \mathcal{O}_{\mathrm{Sp}(A), x}$. -/
noncomputable def germ (x : MaximalSpectrum A) (U : AffinoidSubdomain K A) (hx : x ∈ U) :
    U.sections →ₐ[K] stalk (K := K) x where
  toRingHom := (((weakGTopology (K := K) (A := A)).point x).toPresheafFiber U
    ((weakGTopology (K := K) (A := A)).pointElement x (by rw [setEmbedding_apply]; exact hx))
    ringPresheaf).hom
  commutes' c := (algebraMap_stalk_eq x U hx c).symm

/-- Underlying ring homomorphism formula for `germ x U hx`. -/
theorem germ_def (x : MaximalSpectrum A) (U : AffinoidSubdomain K A) (hx : x ∈ U) :
    (germ x U hx).toRingHom = (((weakGTopology (K := K) (A := A)).point x).toPresheafFiber U
      ((weakGTopology (K := K) (A := A)).pointElement x (by rw [setEmbedding_apply]; exact hx))
      ringPresheaf).hom := by rfl

/-- Global germ $K$-algebra homomorphism $\iota_x : A \toₐ[K] \mathcal{O}_{\mathrm{Sp}(A), x}$. -/
@[expose] noncomputable def toStalk (x : MaximalSpectrum A) : A →ₐ[K] stalk (K := K) x :=
  (germ x ⊤ (SetLike.mem_coe.mp (by simp))).comp (⊤ : AffinoidSubdomain K A).toSections

/-- Definition of `toStalk x` via the top affinoid subdomain. -/
theorem toStalk_def (x : MaximalSpectrum A) : toStalk (K := K) x =
    (germ x ⊤ (SetLike.mem_coe.mp (by simp))).comp (⊤ : AffinoidSubdomain K A).toSections := rfl

/-- Taking the germ at $x$ commutes with restriction of sections along $U \le V$. -/
@[simp] theorem germ_restrict (x : MaximalSpectrum A) {U V : AffinoidSubdomain K A} (h : U ≤ V)
    (hx : x ∈ U) (s : V.sections) : germ x U hx (restrict h s) = germ x V (h hx) s := by
  have hw := ((weakGTopology (K := K) (A := A)).point x).toPresheafFiber_w_apply (homOfLE h)
    ((weakGTopology (K := K) (A := A)).pointElement x (mem_setEmbedding_of_mem hx)) ringPresheaf s
  rwa [Subsingleton.elim (((weakGTopology (K := K) (A := A)).point x).fiber.map (homOfLE h) _)
    ((weakGTopology (K := K) (A := A)).pointElement x (mem_setEmbedding_of_mem (h hx)))] at hw

/-- The germ at $x$ of a global element $a \in A$ restricted to $U \ni x$ equals `toStalk x a`. -/
@[simp] theorem germ_toSections (x : MaximalSpectrum A) (U : AffinoidSubdomain K A) (hx : x ∈ U)
    (a : A) : germ x U hx (U.toSections a) = toStalk x a := by
  rw [toStalk_def, AlgHom.comp_apply, ← germ_restrict x (le_top : U ≤ ⊤) hx, restrict_toSections]

/-- Every element of `stalk x` is the germ of a section over some affinoid subdomain $U \ni x$. -/
theorem exists_germ_eq (x : MaximalSpectrum A) (z : stalk (K := K) x) :
    ∃ (U : AffinoidSubdomain K A) (hx : x ∈ U) (s : U.sections), germ x U hx s = z := by
  obtain ⟨U, hx, s, rfl⟩ :=
    (weakGTopology (K := K) (A := A)).exists_toPresheafFiber_pointElement_eq (P := ringPresheaf) z
  exact ⟨U, SetLike.mem_coe.mp (by rwa [← setEmbedding_apply]), s, congrArg (fun p ↦
    (((weakGTopology (K := K) (A := A)).point x).toPresheafFiber U p ringPresheaf) s)
    (Subsingleton.elim _ _)⟩

/-- Sections over subdomains containing $x$ have equal germs iff they agree on a smaller one. -/
theorem germ_eq_germ_iff {x : MaximalSpectrum A} {U V : AffinoidSubdomain K A} (hU : x ∈ U)
    (hV : x ∈ V) (s : U.sections) (t : V.sections) : germ x U hU s = germ x V hV t ↔
      ∃ (W : AffinoidSubdomain K A) (hWU : W ≤ U) (hWV : W ≤ V),
        x ∈ W ∧ restrict hWU s = restrict hWV t :=
  ((weakGTopology (K := K) (A := A)).toPresheafFiber_pointElement_eq_iff
    (P := ringPresheaf) (mem_setEmbedding_of_mem hU) (mem_setEmbedding_of_mem hV) s t).trans
    ⟨fun ⟨W, hWU, hWV, hxW, hst⟩ ↦
      ⟨W, hWU, hWV, SetLike.mem_coe.mp (by rwa [← setEmbedding_apply]), hst⟩,
    fun ⟨W, hWU, hWV, hxW, hst⟩ ↦ ⟨W, hWU, hWV, mem_setEmbedding_of_mem hxW, hst⟩⟩

section LiftQuotient
variable (x : MaximalSpectrum A) {I : Ideal A}
  (e : ∀ (U : AffinoidSubdomain K A), x ∈ U → (A ⧸ I) ≃ₐ[K] (U.sections ⧸ I.map U.toSections))
private noncomputable def liftStalkQuotientCocone (U : AffinoidSubdomain K A)
    (h : ((weakGTopology (K := K) (A := A)).point x).fiber.obj U) :
    (ringPresheaf (K := K) (A := A)).obj (op U) ⟶ CommRingCat.of (A ⧸ I) :=
  CommRingCat.ofHom (((e U (SetLike.mem_coe.mp (by simpa only [setEmbedding_apply] using
    h.down.down))).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K (I.map U.toSections))).toRingHom)

private theorem liftStalkQuotientCocone_w
    (he : ∀ (U : AffinoidSubdomain K A) (hx : x ∈ U) (a : A),
      e U hx (Ideal.Quotient.mk I a) = Ideal.Quotient.mk (I.map U.toSections) (U.toSections a))
    ⦃U V : AffinoidSubdomain K A⦄ (f : U ⟶ V)
    (h : ((weakGTopology (K := K) (A := A)).point x).fiber.obj U) :
    (ringPresheaf (K := K) (A := A)).map f.op ≫ liftStalkQuotientCocone x e U h =
      liftStalkQuotientCocone x e V
        (((weakGTopology (K := K) (A := A)).point x).fiber.map f h) := by
  have hsub (W : AffinoidSubdomain K A) (hx : x ∈ W) (a : A) :
      (e W hx).symm (Ideal.Quotient.mk (I.map W.toSections) (W.toSections a)) =
        Ideal.Quotient.mk I a := (e W hx).injective (by simp [he])
  apply CommRingCat.hom_ext; apply RingHom.ext; intro s
  have hxU : x ∈ U := SetLike.mem_coe.mp (by simpa only [setEmbedding_apply] using h.down.down)
  have h_eq : (((e U hxU).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K (I.map U.toSections))).comp
      (restrict (leOfHom f))) = ((e V (leOfHom f hxU)).symm.toAlgHom.comp
        (Ideal.Quotient.mkₐ K (I.map V.toSections))) := by
    apply V.isAffinoidSubdomainMap.algHom_ext (hA.out.quotient I); ext a; simp [hsub]
  exact DFunLike.congr_fun h_eq s

private noncomputable def liftStalkQuotient
    (he : ∀ (U : AffinoidSubdomain K A) (hx : x ∈ U) (a : A),
      e U hx (Ideal.Quotient.mk I a) = Ideal.Quotient.mk (I.map U.toSections) (U.toSections a)) :
    stalk (K := K) x →ₐ[K] (A ⧸ I) where
  toRingHom := (((weakGTopology (K := K) (A := A)).point x).presheafFiberDesc
    (liftStalkQuotientCocone x e) (liftStalkQuotientCocone_w x e he)).hom
  commutes' c := (congrArg (fun k ↦ k (algebraMap K (⊤ : AffinoidSubdomain K A).sections c))
    (((weakGTopology (K := K) (A := A)).point x).toPresheafFiber_presheafFiberDesc
      (liftStalkQuotientCocone x e) (liftStalkQuotientCocone_w x e he) ⊤
      ((weakGTopology (K := K) (A := A)).pointElement x
        (mem_setEmbedding_of_mem (SetLike.mem_coe.mp (by simp)))))).trans
    (((e ⊤ (SetLike.mem_coe.mp (by simp))).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ K (I.map (⊤ : AffinoidSubdomain K A).toSections))).commutes c)

private theorem liftStalkQuotient_germ
    (he : ∀ (U : AffinoidSubdomain K A) (hx : x ∈ U) (a : A),
      e U hx (Ideal.Quotient.mk I a) = Ideal.Quotient.mk (I.map U.toSections) (U.toSections a))
    (U : AffinoidSubdomain K A) (hx : x ∈ U) (s : U.sections) :
    liftStalkQuotient x e he (germ x U hx s) =
      (e U hx).symm (Ideal.Quotient.mk (I.map U.toSections) s) :=
  congrArg (fun k ↦ k s)
    (((weakGTopology (K := K) (A := A)).point x).toPresheafFiber_presheafFiberDesc
      (liftStalkQuotientCocone x e) (liftStalkQuotientCocone_w x e he) U
      ((weakGTopology (K := K) (A := A)).pointElement x (mem_setEmbedding_of_mem hx)))

private theorem liftStalkQuotient_toStalk
    (he : ∀ (U : AffinoidSubdomain K A) (hx : x ∈ U) (a : A),
      e U hx (Ideal.Quotient.mk I a) = Ideal.Quotient.mk (I.map U.toSections) (U.toSections a))
    (a : A) : liftStalkQuotient x e he (toStalk x a) = Ideal.Quotient.mk I a := by
  rw [toStalk_def, AlgHom.comp_apply, liftStalkQuotient_germ]
  exact (e ⊤ (SetLike.mem_coe.mp (by simp))).injective (by simp [he])
end LiftQuotient

/-- Stalk residue evaluation $\mathrm{ev}_x : \mathcal{O}_{\mathrm{Sp}(A), x} \toₐ[K]
A / \mathfrak{m}_x$. -/
noncomputable def stalkResidue (x : MaximalSpectrum A) : stalk (K := K) x →ₐ[K] (A ⧸ x.asIdeal) :=
  liftStalkQuotient x (fun U hx ↦ U.isAffinoidSubdomainMap.quotientAlgEquiv hA.out
    (mem_of_asIdeal_le hx)) (fun _ _ _ ↦ by simp)

/-- Evaluation of `stalkResidue x` on a germ $\mathrm{germ}_{U, x}(s)$ via the subdomain
residue isomorphism $A / \mathfrak{m}_x \simeq \mathcal{O}(U) / \mathfrak{m}_x \mathcal{O}(U)$. -/
@[simp] theorem stalkResidue_germ (x : MaximalSpectrum A) (U : AffinoidSubdomain K A) (hx : x ∈ U)
    (s : U.sections) : stalkResidue (K := K) x (germ x U hx s) =
      (U.isAffinoidSubdomainMap.quotientAlgEquiv hA.out (fun y hy ↦ by
        rwa [← MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top hy)])).symm
        (Ideal.Quotient.mk (x.asIdeal.map U.toSections) s) :=
  liftStalkQuotient_germ x _ _ U hx s

/-- Evaluating `stalkResidue x` on `toStalk x a` yields the quotient class of $a$ in
$A / \mathfrak{m}_x$. -/
@[simp] theorem stalkResidue_toStalk (x : MaximalSpectrum A) (a : A) :
    AffinoidSubdomain.stalkResidue (K := K) x (AffinoidSubdomain.toStalk x a) =
      Ideal.Quotient.mk x.asIdeal a :=
  liftStalkQuotient_toStalk x _ _ a

/-- The stalk residue evaluation `stalkResidue x` is surjective. -/
theorem stalkResidue_surjective (x : MaximalSpectrum A) :
    Function.Surjective (AffinoidSubdomain.stalkResidue (K := K) x) :=
  surjective_of_residue_comp (stalkResidue_toStalk x)

/-- A germ $\mathrm{germ}_{U, x}(f)$ is a unit iff its residue at $x$ is nonzero. -/
theorem isUnit_germ_iff {x : MaximalSpectrum A} {U : AffinoidSubdomain K A} (hx : x ∈ U)
    (f : U.sections) : IsUnit (germ x U hx f) ↔ stalkResidue x (germ x U hx f) ≠ 0 := by
  let _ := Ideal.Quotient.field x.asIdeal
  refine ⟨fun hu hzero ↦ (hu.map (stalkResidue x)).ne_zero hzero, fun hne ↦ ?_⟩
  rw [stalkResidue_germ, map_ne_zero_iff _ (AlgEquiv.injective _), ne_eq,
    Ideal.Quotient.eq_zero_iff_mem] at hne
  obtain ⟨c, hc0, hcf⟩ := NormedField.exists_norm_lt K (lt_of_le_of_ne
    (pointNorm_nonneg (x := ⟨_, U.isAffinoidSubdomainMap.isMaximal_map hA.out hx⟩) f)
    (Ne.symm (by rwa [ne_eq, U.isAffinoidAlgebra.pointNorm_eq_zero_iff])))
  let W := relLaurentGe U (c⁻¹ • f)
  have hxW : x ∈ W := mem_relLaurentGe_iff.mpr ⟨⟨_,
    U.isAffinoidSubdomainMap.isMaximal_map hA.out hx⟩, by
    rw [MaximalSpectrum.pointNorm_smul, norm_inv]; exact (one_le_inv_mul₀ hc0).mpr hcf.le,
    MaximalSpectrum.ext ((IsAffinoidAlgebra.maximalSpectrumComap_asIdeal _ _ _).trans
      (U.isAffinoidSubdomainMap.comap_map_of_mem hA.out hx))⟩
  have hWU : W ≤ U := relLaurentGe_le U (c⁻¹ • f)
  rw [← germ_restrict x hWU hxW f]; refine IsUnit.map (germ x W hxW) ?_
  rw [W.isAffinoidAlgebra.isUnit_iff_forall_pointNorm_ne_zero]; intro w
  obtain ⟨y', hy'1, hy'eq⟩ := mem_relLaurentGe_iff.mp
    (W.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨w, rfl⟩)
  have hcomp : U.isAffinoidAlgebra.maximalSpectrumComap U.toSections
      (W.isAffinoidAlgebra.maximalSpectrumComap (restrict hWU) w) =
      W.isAffinoidAlgebra.maximalSpectrumComap W.toSections w := by
    simpa [restrict_comp_toSections] using (congr_fun
      (IsAffinoidAlgebra.maximalSpectrumComap_comp U.isAffinoidAlgebra W.isAffinoidAlgebra
        U.toSections (restrict hWU)) w).symm
  rw [← W.isAffinoidAlgebra.pointNorm_maximalSpectrumComap (restrict hWU) w f,
    U.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out (hcomp.trans hy'eq.symm)]
  intro hf0; rw [y'.pointNorm_smul, hf0, mul_zero] at hy'1; linarith

/-- An element $z \in \mathcal{O}_{\mathrm{Sp}(A), x}$ is a unit iff $\mathrm{ev}_x(z) \ne 0$. -/
theorem isUnit_iff_stalkResidue_ne_zero {x : MaximalSpectrum A}
    (z : AffinoidSubdomain.stalk (K := K) x) :
    IsUnit z ↔ AffinoidSubdomain.stalkResidue x z ≠ 0 :=
  let ⟨_, hx, f, h⟩ := exists_germ_eq x z; h ▸ isUnit_germ_iff hx f

/-- Every classical affinoid stalk $\mathcal{O}_{\mathrm{Sp}(A), x}$ is a local ring. -/
instance instIsLocalRingStalk (x : MaximalSpectrum A) : IsLocalRing (stalk (K := K) x) :=
  isLocalRing_of_residue_isUnit_iff (isUnit_iff_stalkResidue_ne_zero (K := K) (x := x))

/-- The maximal ideal of $\mathcal{O}_{\mathrm{Sp}(A), x}$ is the kernel of `stalkResidue x`. -/
theorem maximalIdeal_stalk_eq_ker (x : MaximalSpectrum A) :
    IsLocalRing.maximalIdeal (AffinoidSubdomain.stalk (K := K) x) =
      RingHom.ker (AffinoidSubdomain.stalkResidue x).toRingHom :=
  maximalIdeal_eq_ker_of_residue_isUnit_iff isUnit_iff_stalkResidue_ne_zero

private theorem map_le_ker_of_germ {x : MaximalSpectrum A} {I : Ideal A} {U : AffinoidSubdomain K A}
    (hx : x ∈ U) {f : U.sections} (hf : f ∈ I.map U.toSections) :
    germ x U hx f ∈ I.map (toStalk (K := K) x).toRingHom := by
  refine Submodule.span_induction (fun s hs ↦ ?_) (by simp)
    (fun s t _ _ hs ht ↦ by rw [map_add]; exact Ideal.add_mem _ hs ht)
    (fun r s _ hs ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hs) hf
  obtain ⟨a, ha, rfl⟩ := hs; rw [germ_toSections]
  exact Ideal.mem_map_of_mem (toStalk x).toRingHom ha

/-- The maximal ideal of `stalk x` equals $\mathfrak{m}_x \mathcal{O}_{\mathrm{Sp}(A), x}$. -/
theorem maximalIdeal_stalk_eq_map (x : MaximalSpectrum A) :
    IsLocalRing.maximalIdeal (stalk (K := K) x) = x.asIdeal.map (toStalk (K := K) x).toRingHom := by
  rw [maximalIdeal_stalk_eq_ker]; refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.mpr
    fun a ha ↦ ?_)
  · obtain ⟨U, hx, f, rfl⟩ := exists_germ_eq x z
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, stalkResidue_germ,
      map_eq_zero_iff _ (AlgEquiv.injective _), Ideal.Quotient.eq_zero_iff_mem] at hz
    exact map_le_ker_of_germ hx hz
  · rw [Ideal.mem_comap, RingHom.mem_ker]; change stalkResidue (K := K) x (toStalk x a) = 0
    rwa [stalkResidue_toStalk, Ideal.Quotient.eq_zero_iff_mem]

/-- Pulling back the maximal ideal of `stalk x` along `toStalk x` recovers `x.asIdeal`. -/
@[simp] theorem comap_maximalIdeal_toStalk (x : MaximalSpectrum A) :
    (IsLocalRing.maximalIdeal (AffinoidSubdomain.stalk (K := K) x)).comap
        (AffinoidSubdomain.toStalk x) = x.asIdeal :=
  comap_maximalIdeal_eq_of_residue_comp (stalkResidue_toStalk x) isUnit_iff_stalkResidue_ne_zero

/-- Canonical $K$-algebra isomorphism between `ResidueField (stalk x)` and $A / \mathfrak{m}_x$. -/
noncomputable def stalkResidueFieldAlgEquiv (x : MaximalSpectrum A) :
    IsLocalRing.ResidueField (stalk (K := K) x) ≃ₐ[K] (A ⧸ x.asIdeal) :=
  residueFieldAlgEquivOfResidue (toStalk x) (stalkResidue x)
    (stalkResidue_toStalk x) isUnit_iff_stalkResidue_ne_zero

/-- Forward $K$-algebra homomorphism formula for `stalkResidueFieldAlgEquiv x`. -/
theorem stalkResidueFieldAlgEquiv_def (x : MaximalSpectrum A) :
    (stalkResidueFieldAlgEquiv (K := K) x).toAlgHom =
      Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal (stalk (K := K) x)) (stalkResidue x)
        (fun _ hz ↦ by rwa [maximalIdeal_stalk_eq_ker] at hz) := by rfl

/-- `stalkResidueFieldAlgEquiv x` sends the stalk residue class of $z$ to `stalkResidue x z`. -/
@[simp] theorem stalkResidueFieldAlgEquiv_residue (x : MaximalSpectrum A)
    (z : AffinoidSubdomain.stalk (K := K) x) :
    AffinoidSubdomain.stalkResidueFieldAlgEquiv x
        (IsLocalRing.residue (AffinoidSubdomain.stalk (K := K) x) z) =
      AffinoidSubdomain.stalkResidue x z :=
  residueFieldAlgEquivOfResidue_residue (toStalk x) (stalkResidue x)
    (stalkResidue_toStalk x) isUnit_iff_stalkResidue_ne_zero z

/-- `(stalkResidueFieldAlgEquiv x).symm` sends $a \bmod \mathfrak{m}_x$ to the residue of
`toStalk x a`. -/
@[simp] theorem stalkResidueFieldAlgEquiv_symm_mk (x : MaximalSpectrum A) (a : A) :
    (AffinoidSubdomain.stalkResidueFieldAlgEquiv (K := K) x).symm
        (Ideal.Quotient.mk x.asIdeal a) =
      IsLocalRing.residue (AffinoidSubdomain.stalk (K := K) x)
        (AffinoidSubdomain.toStalk x a) :=
  residueFieldAlgEquivOfResidue_symm_mk (toStalk x) (stalkResidue x)
    (stalkResidue_toStalk x) isUnit_iff_stalkResidue_ne_zero a

/-- The residue field of every classical affinoid stalk is finite-dimensional over $K$. -/
instance instFiniteDimensionalStalkResidueField (x : MaximalSpectrum A) :
    FiniteDimensional K (IsLocalRing.ResidueField (stalk (K := K) x)) := by
  have := hA.out.finite_quotient_of_isMaximal x.asIdeal
  exact Module.Finite.equiv (stalkResidueFieldAlgEquiv (K := K) x).symm.toLinearEquiv

/-- Every $s \in A \setminus \mathfrak{m}_x$ maps to a unit in $\mathcal{O}_{\mathrm{Sp}(A), x}$. -/
theorem isUnit_toStalk_of_not_mem {x : MaximalSpectrum A} {s : A} (hs : s ∉ x.asIdeal) :
    IsUnit (toStalk (K := K) x s) := by
  rwa [isUnit_iff_stalkResidue_ne_zero, stalkResidue_toStalk, ne_eq,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Canonical $K$-algebra map $A_{\mathfrak{m}_x} \toₐ[K] \mathcal{O}_{\mathrm{Sp}(A), x}$. -/
noncomputable def locToStalk (x : MaximalSpectrum A) :
    Localization.AtPrime x.asIdeal →ₐ[K] stalk (K := K) x where
  toRingHom := IsLocalization.lift (M := x.asIdeal.primeCompl) (g := (toStalk x).toRingHom)
    (fun s ↦ isUnit_toStalk_of_not_mem (Ideal.mem_primeCompl_iff.mp s.2))
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply K A (Localization.AtPrime x.asIdeal)]
    exact (IsLocalization.lift_eq (M := x.asIdeal.primeCompl)
      (fun s ↦ isUnit_toStalk_of_not_mem (Ideal.mem_primeCompl_iff.mp s.2))
      (algebraMap K A c)).trans ((toStalk x).commutes c)

/-- Underlying ring homomorphism formula for `locToStalk x`. -/
theorem locToStalk_def (x : MaximalSpectrum A) : (locToStalk (K := K) x).toRingHom =
    IsLocalization.lift (M := x.asIdeal.primeCompl) (g := (toStalk x).toRingHom)
      (fun s ↦ isUnit_toStalk_of_not_mem (Ideal.mem_primeCompl_iff.mp s.2)) := by rfl

/-- `locToStalk x` composed with localization $A \to A_{\mathfrak{m}_x}$ equals `toStalk x`. -/
@[simp] theorem locToStalk_algebraMap (x : MaximalSpectrum A) (a : A) :
    locToStalk (K := K) x (algebraMap A (Localization.AtPrime x.asIdeal) a) = toStalk x a :=
  IsLocalization.lift_eq (M := x.asIdeal.primeCompl)
    (fun s ↦ isUnit_toStalk_of_not_mem (Ideal.mem_primeCompl_iff.mp s.2)) a

/-- Uniqueness of the $K$-algebra morphism factoring `toStalk x` through $A_{\mathfrak{m}_x}$. -/
theorem eq_locToStalk {x : MaximalSpectrum A} (ψ : Localization.AtPrime x.asIdeal →ₐ[K] stalk x)
    (hψ : ∀ a : A, ψ (algebraMap A _ a) = toStalk (K := K) x a) : ψ = locToStalk x :=
  AlgHom.toRingHom_injective ((IsLocalization.lift_unique (M := x.asIdeal.primeCompl)
    (fun s ↦ isUnit_toStalk_of_not_mem (Ideal.mem_primeCompl_iff.mp s.2)) hψ).symm)

/-- The comparison $\lambda_x : A_{\mathfrak{m}_x} \to \mathcal{O}_{\mathrm{Sp}(A), x}$ is local. -/
instance isLocalRingHom_locToStalk (x : MaximalSpectrum A) :
    IsLocalHom (locToStalk (K := K) x) := by
  have hloc : IsLocalHom (locToStalk (K := K) x).toRingHom :=
    ((IsLocalRing.local_hom_tfae (locToStalk (K := K) x).toRingHom).out 3 1).mp (by
      rw [Ideal.map_le_iff_le_comap,
        ← Localization.AtPrime.map_eq_maximalIdeal (I := x.asIdeal), Ideal.map_le_iff_le_comap]
      intro a ha; rw [Ideal.mem_comap, Ideal.mem_comap]
      change locToStalk (K := K) x (algebraMap A _ a) ∈ IsLocalRing.maximalIdeal (stalk (K := K) x)
      rw [locToStalk_algebraMap, maximalIdeal_stalk_eq_map]
      exact Ideal.mem_map_of_mem (toStalk x).toRingHom ha)
  exact ⟨hloc.map_nonunit⟩

private theorem finset_inf_mem {ι : Type*} (s : Finset ι) (U : ι → AffinoidSubdomain K A)
    {x : MaximalSpectrum A} (hx : ∀ i ∈ s, x ∈ U i) : x ∈ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact SetLike.mem_coe.mp (by simp)
  | insert a t _ ih =>
    rw [Finset.inf_insert, mem_inf]
    exact ⟨hx a (Finset.mem_insert_self a t), ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)⟩

/-- Flatness of classical affinoid stalks over the ambient affinoid algebra $A$. -/
theorem flat_toStalk (x : MaximalSpectrum A) : (toStalk (K := K) x).toRingHom.Flat := by
  algebraize [(toStalk (K := K) x).toRingHom]
  refine Module.Flat.of_forall_isTrivialRelation fun {n} f z hrel ↦ ?_
  classical
  choose U hxU s hs using fun i ↦ exists_germ_eq x (z i)
  let V : AffinoidSubdomain K A := Finset.univ.inf U
  have hxV : x ∈ V := finset_inf_mem Finset.univ U fun i _ ↦ hxU i
  let sV : Fin n → V.sections := fun i ↦ restrict (Finset.inf_le (Finset.mem_univ i)) (s i)
  have hsV (i : Fin n) : germ x V hxV (sV i) = z i := by rw [germ_restrict, hs]
  have hsum : germ x V hxV (∑ i, V.toSections (f i) * sV i) = germ x V hxV 0 := by
    rw [map_zero, map_sum]
    have hterm (i : Fin n) : germ x V hxV (V.toSections (f i) * sV i) = f i • z i := by
      rw [map_mul, germ_toSections, hsV]; rfl
    simp_rw [hterm]; exact hrel
  obtain ⟨W, hWV, _, hxW, hW_eq⟩ := (germ_eq_germ_iff hxV hxV _ _).mp hsum
  rw [map_zero, map_sum] at hW_eq
  let S : Type u := W.sections
  let sW : Fin n → S := fun i ↦ restrict hWV (sV i)
  have hsW (i : Fin n) : germ x W hxW (sW i) = z i := by rw [germ_restrict, hsV]
  let _ : Algebra A S := W.toSections.toRingHom.toAlgebra
  have _ : Module.Flat A S := W.isAffinoidSubdomainMap.flat hA.out
  have hW_eq' : ∑ i, W.toSections (f i) * sW i = 0 := by
    simpa only [map_mul, restrict_toSections, sW] using hW_eq
  obtain ⟨k, a, yW, hyW, hfa⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := S) hW_eq'
  refine ⟨k, a, fun j ↦ germ x W hxW (yW j), fun i ↦ ?_, hfa⟩
  rw [← hsW i, hyW i, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change germ x W hxW (W.toSections (a i j) * yW j) = toStalk x (a i j) * germ x W hxW (yW j)
  rw [map_mul, germ_toSections]

/-- Flatness of $\lambda_x : A_{\mathfrak{m}_x} \to \mathcal{O}_{\mathrm{Sp}(A), x}$. -/
theorem flat_locToStalk (x : MaximalSpectrum A) : (locToStalk (K := K) x).toRingHom.Flat := by
  have hflat : (toStalk (K := K) x).toRingHom.Flat := flat_toStalk x
  algebraize [(toStalk (K := K) x).toRingHom, (locToStalk (K := K) x).toRingHom]
  have _ : IsScalarTower A (Localization.AtPrime x.asIdeal) (stalk (K := K) x) :=
    .of_algebraMap_eq fun a ↦ (locToStalk_algebraMap (K := K) x a).symm
  exact (Module.flat_iff_of_isLocalization (Localization.AtPrime x.asIdeal)
    x.asIdeal.primeCompl (stalk (K := K) x)).mpr hflat

/-- Faithful flatness of $\lambda_x : A_{\mathfrak{m}_x} \to \mathcal{O}_{\mathrm{Sp}(A), x}$. -/
theorem faithfullyFlat_locToStalk (x : MaximalSpectrum A) :
    (locToStalk (K := K) x).toRingHom.FaithfullyFlat := by
  have hflat : (locToStalk (K := K) x).toRingHom.Flat := flat_locToStalk x
  have hloc : IsLocalHom (locToStalk (K := K) x).toRingHom := isLocalHom_toRingHom (locToStalk x)
  algebraize [(locToStalk (K := K) x).toRingHom]
  have _ : IsLocalHom (algebraMap (Localization.AtPrime x.asIdeal) (stalk (K := K) x)) := hloc
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- `locToStalk x` is injective (even when $A$ has nilpotents). -/
theorem locToStalk_injective (x : MaximalSpectrum A) :
    Function.Injective (locToStalk (K := K) x) := (faithfullyFlat_locToStalk (K := K) x).injective

/-- When $A$ is an integral domain, `toStalk x` is injective at every classical point $x$. -/
theorem toStalk_injective [IsDomain A] (x : MaximalSpectrum A) :
    Function.Injective (toStalk (K := K) x) := fun _ _ h ↦
  IsLocalization.injective (Localization.AtPrime x.asIdeal) x.asIdeal.primeCompl_le_nonZeroDivisors
    (locToStalk_injective (K := K) x (by simpa only [locToStalk_algebraMap] using h))

/-- Powers of the stalk maximal ideal equal $\mathfrak{m}_x^n \mathcal{O}_{\mathrm{Sp}(A), x}$. -/
theorem maximalIdeal_stalk_pow_eq_map (x : MaximalSpectrum A) (n : ℕ) :
    IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n =
      (x.asIdeal ^ n).map (toStalk (K := K) x).toRingHom := by
  rw [maximalIdeal_stalk_eq_map, Ideal.map_pow]

private noncomputable def stalkJetAlgHom (x : MaximalSpectrum A) (n : ℕ) :
    stalk (K := K) x →ₐ[K] (A ⧸ x.asIdeal ^ n) :=
  liftStalkQuotient x (fun U hx ↦ U.isAffinoidSubdomainMap.quotientPowAlgEquiv hA.out hx n)
    (fun _ _ _ ↦ by simp)

private theorem stalkJetAlgHom_eq_zero_of_mem (x : MaximalSpectrum A) (n : ℕ)
    {z : stalk (K := K) x} (hz : z ∈ IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n) :
    stalkJetAlgHom x n z = 0 := by
  rw [maximalIdeal_stalk_pow_eq_map] at hz
  refine Submodule.span_induction (fun s hs ↦ ?_) (by simp)
    (fun s t _ _ hs ht ↦ by rw [map_add, hs, ht, add_zero])
    (fun r s _ hs ↦ by rw [smul_eq_mul, map_mul, hs, mul_zero]) hz
  obtain ⟨a, ha, rfl⟩ := hs; change stalkJetAlgHom x n (toStalk x a) = 0
  rwa [stalkJetAlgHom, liftStalkQuotient_toStalk, Ideal.Quotient.eq_zero_iff_mem]

private theorem le_comap_maximalIdeal_stalk (x : MaximalSpectrum A) :
    x.asIdeal ≤ (IsLocalRing.maximalIdeal (stalk (K := K) x)).comap (toStalk x) :=
  (comap_maximalIdeal_toStalk (K := K) x).ge

private theorem pow_le_comap_maximalIdeal_pow (x : MaximalSpectrum A) (n : ℕ) :
    x.asIdeal ^ n ≤ (IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n).comap (toStalk x) :=
  (Ideal.pow_right_mono (le_comap_maximalIdeal_stalk x) n).trans (Ideal.le_comap_pow _ n)

/-- Infinitesimal jet $K$-algebra equivalence on `stalk x` modulo $n$-th maximal-ideal powers. -/
noncomputable def quotientMaximalIdealPowStalkAlgEquiv (x : MaximalSpectrum A) (n : ℕ) :
    (A ⧸ x.asIdeal ^ n) ≃ₐ[K]
      (stalk (K := K) x ⧸ IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n) :=
  AlgEquiv.ofAlgHom
    (Ideal.quotientMapₐ (IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n) (toStalk x)
      (pow_le_comap_maximalIdeal_pow x n))
    (Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n)
      (stalkJetAlgHom x n) (fun _ hz ↦ stalkJetAlgHom_eq_zero_of_mem x n hz))
    (Ideal.Quotient.algHom_ext K <| AlgHom.ext fun z ↦ by
      obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq x z
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
        ((U.isAffinoidSubdomainMap.quotientPowAlgEquiv hA.out hx n).symm
          (Ideal.Quotient.mk ((x.asIdeal ^ n).map U.toSections) s))
      change Ideal.quotientMapₐ (IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n) (toStalk x)
          (pow_le_comap_maximalIdeal_pow x n) (stalkJetAlgHom x n (germ x U hx s)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n) (germ x U hx s)
      rw [stalkJetAlgHom, liftStalkQuotient_germ, ← ha]; refine Ideal.Quotient.eq.mpr ?_
      change toStalk x a - germ x U hx s ∈ IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n
      rw [← germ_toSections x U hx a, ← map_sub, maximalIdeal_stalk_pow_eq_map]
      exact map_le_ker_of_germ hx (Ideal.Quotient.eq.mp (by
        simpa only [IsAffinoidSubdomainMap.quotientPowAlgEquiv_mk, AlgEquiv.apply_symm_apply]
          using congrArg (U.isAffinoidSubdomainMap.quotientPowAlgEquiv hA.out hx n) ha)))
    (Ideal.Quotient.algHom_ext K <| AlgHom.ext (liftStalkQuotient_toStalk x _ _))

/-- Forward $K$-algebra homomorphism formula for `quotientMaximalIdealPowStalkAlgEquiv x n`. -/
theorem quotientMaximalIdealPowStalkAlgEquiv_def (x : MaximalSpectrum A) (n : ℕ) :
    (quotientMaximalIdealPowStalkAlgEquiv (K := K) x n).toAlgHom =
      Ideal.quotientMapₐ (IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n) (toStalk x)
        (by exact (Ideal.pow_right_mono (comap_maximalIdeal_toStalk (K := K) x).ge
          n).trans (Ideal.le_comap_pow _ n)) := by rfl

/-- `quotientMaximalIdealPowStalkAlgEquiv x n` maps $a \bmod \mathfrak{m}_x^n$ to the class of
`toStalk x a` modulo $\mathfrak{m}_{\mathrm{Sp}(A), x}^n$. -/
@[simp] theorem quotientMaximalIdealPowStalkAlgEquiv_mk (x : MaximalSpectrum A) (n : ℕ) (a : A) :
    quotientMaximalIdealPowStalkAlgEquiv (K := K) x n (Ideal.Quotient.mk (x.asIdeal ^ n) a) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n) (toStalk x a) := by rfl

/-- Action of `(quotientMaximalIdealPowStalkAlgEquiv x n).symm` on the jet class of a germ. -/
@[simp] theorem quotientMaximalIdealPowStalkAlgEquiv_symm_mk_germ (x : MaximalSpectrum A) (n : ℕ)
    (U : AffinoidSubdomain K A) (hx : x ∈ U) (s : U.sections) :
    (quotientMaximalIdealPowStalkAlgEquiv (K := K) x n).symm
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (stalk (K := K) x) ^ n) (germ x U hx s)) =
      (U.isAffinoidSubdomainMap.quotientPowAlgEquiv hA.out hx n).symm
        (Ideal.Quotient.mk ((x.asIdeal ^ n).map U.toSections) s) :=
  liftStalkQuotient_germ x _ _ U hx s

/-- Maximal-adic completion $K$-algebra equivalence between `A` at `x` and `stalk x`. -/
noncomputable def adicCompletionStalkAlgEquiv (x : MaximalSpectrum A) :
    AdicCompletion x.asIdeal A ≃ₐ[K]
      AdicCompletion (IsLocalRing.maximalIdeal (stalk (K := K) x)) (stalk (K := K) x) := by
  let e := quotientMaximalIdealPowStalkAlgEquiv (K := K) x
  have he (n : ℕ) (a : A) : e n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (toStalk x a) := rfl
  have heval (n : ℕ) (z : AdicCompletion x.asIdeal A) :
      evalₐ (IsLocalRing.maximalIdeal (stalk (K := K) x)) n
        (mapₐ (toStalk x) (le_comap_maximalIdeal_stalk x) z) = e n (evalₐ x.asIdeal n z) := by
    rw [evalₐ_mapₐ]; obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ x.asIdeal n z)
    rw [← ha, he]; exact Ideal.quotientMap_mk
  let g (n : ℕ) : AdicCompletion (IsLocalRing.maximalIdeal (stalk (K := K) x)) (stalk (K := K) x)
      →ₐ[K] A ⧸ x.asIdeal ^ n := (e n).symm.toAlgHom.comp
    ((evalₐ (IsLocalRing.maximalIdeal (stalk (K := K) x)) n).restrictScalars K)
  have hg {m n : ℕ} (hle : m ≤ n) :
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)).comp (g n) = g m := by
    ext z; apply (e m).injective
    have htr (w : A ⧸ x.asIdeal ^ n) : e m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) w) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (e n w) := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w; simp [he]
    simp only [AlgHom.comp_apply, g, AlgEquiv.coe_toAlgHom, AlgHom.restrictScalars_apply,
      Ideal.Quotient.factorₐ_apply, htr, AlgEquiv.apply_symm_apply]; exact factor_evalₐ hle z
  refine AlgEquiv.ofAlgHom (mapₐ (toStalk x) (le_comap_maximalIdeal_stalk x))
    (liftAlgHom x.asIdeal g hg) (AlgHom.ext fun z ↦ ext_evalₐ fun n ↦ ?_)
    (AlgHom.ext fun z ↦ ext_evalₐ fun n ↦ ?_)
  · rw [AlgHom.comp_apply, AlgHom.id_apply, heval, evalₐ_liftAlgHom]; exact (e n).apply_symm_apply _
  · rw [AlgHom.comp_apply, AlgHom.id_apply, evalₐ_liftAlgHom]
    dsimp only [g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.restrictScalars_apply]
    rw [heval]; exact (e n).symm_apply_apply _

/-- The underlying $K$-algebra map of `adicCompletionStalkAlgEquiv x` is the functorial
completion map induced by `toStalk x`. -/
@[simp] theorem toAlgHom_adicCompletionStalkAlgEquiv (x : MaximalSpectrum A) :
    (adicCompletionStalkAlgEquiv (K := K) x).toAlgHom =
      mapₐ (toStalk x) (by exact (comap_maximalIdeal_toStalk (K := K) x).ge) := by rfl

/-- `adicCompletionStalkAlgEquiv x` maps canonical elements `of x.asIdeal A a` via `toStalk x`. -/
@[simp] theorem adicCompletionStalkAlgEquiv_of (x : MaximalSpectrum A) (a : A) :
    adicCompletionStalkAlgEquiv (K := K) x (of x.asIdeal A a) =
      of (IsLocalRing.maximalIdeal (stalk (K := K) x)) (stalk (K := K) x) (toStalk x a) :=
  mapₐ_of (toStalk x) (le_comap_maximalIdeal_stalk x) a

/-- Evaluating `adicCompletionStalkAlgEquiv x z` at level $n$ intertwines `evalₐ` with
`quotientMaximalIdealPowStalkAlgEquiv x n`. -/
@[simp] theorem evalₐ_adicCompletionStalkAlgEquiv (x : MaximalSpectrum A) (n : ℕ)
    (z : AdicCompletion x.asIdeal A) :
    evalₐ (IsLocalRing.maximalIdeal (stalk (K := K) x)) n
        (adicCompletionStalkAlgEquiv (K := K) x z) =
      quotientMaximalIdealPowStalkAlgEquiv (K := K) x n (evalₐ x.asIdeal n z) := by
  rw [show adicCompletionStalkAlgEquiv (K := K) x z =
    mapₐ (toStalk x) (le_comap_maximalIdeal_stalk x) z from rfl, evalₐ_mapₐ]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ x.asIdeal n z)
  rw [← ha, quotientMaximalIdealPowStalkAlgEquiv_mk]; exact Ideal.quotientMap_mk
end Stalk

section TateOrigin

local instance instFactIsAffinoidAlgebraTateStalk {K : Type*} [NormedField K]
    [IsUltrametricDist K] {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate

variable (K : Type v) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
private noncomputable def evalTateZero :
    IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) →ₐ[K] K where
  toRingHom := restrictedEval₂ (RingHom.id K) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ by simp)
  commutes' _ := by simp

/-- Classical origin $x_0 = \ker(\mathrm{ev}_0) \in \mathrm{Sp}(K\langle X_0 \rangle)$. -/
noncomputable def tateOrigin :
    MaximalSpectrum (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  isAffinoidAlgebra_self.maximalSpectrumComap (evalTateZero K) ⟨⊥, Ideal.bot_isMaximal⟩
variable {K}
/-- The maximal ideal of `tateOrigin K` is the kernel of restricted evaluation at $0 \in K$. -/
theorem tateOrigin_def : (tateOrigin K).asIdeal =
    RingHom.ker (restrictedEval₂ (RingHom.id K) (fun _ : Fin 1 ↦ (0 : K))
      (fun _ ↦ le_rfl) (fun _ ↦ by simp)) := by ext f; simp [tateOrigin, evalTateZero]

/-- Membership in `(tateOrigin K).asIdeal` is equivalent to vanishing at $0 \in K$. -/
@[simp] theorem mem_tateOrigin_asIdeal_iff
    {f : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))} : f ∈ (tateOrigin K).asIdeal ↔
      restrictedEval₂ (RingHom.id K) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ by simp) f = 0 := by
  simp [tateOrigin, evalTateZero]

/-- The classical stalk $\mathcal{O}_{\mathrm{Sp}(T_1(K)), x_0}$ at the origin is nontrivial. -/
theorem nontrivial_stalk_tateOrigin : Nontrivial (stalk (K := K) (tateOrigin K)) := inferInstance

/-- The coordinate $X_0 \in K\langle X_0 \rangle$ maps to a nonzero germ at `tateOrigin K`. -/
theorem toStalk_tateOrigin_X_ne_zero :
    toStalk (K := K) (tateOrigin K) ⟨X 0, isRestricted_X (fun _ : Fin 1 ↦ (1 : ℝ)) 0⟩ ≠ 0 := by
  let X₀ : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) := ⟨X 0, isRestricted_X _ 0⟩
  intro h0
  have hX0 : X₀ = 0 := toStalk_injective (K := K) (tateOrigin K) (h0.trans (map_zero _).symm)
  have hev1 : restrictedEval₂ (RingHom.id K) (fun _ ↦ (1 : K)) (fun _ ↦ le_rfl)
      (fun _ ↦ by simp) X₀ = 1 := by simp [X₀]
  rw [hX0, map_zero] at hev1; exact zero_ne_one hev1

/-- The germ $\iota_{x_0}(X_0)$ at `tateOrigin K` is not a unit in `stalk (tateOrigin K)`. -/
theorem not_isUnit_toStalk_tateOrigin_X : ¬ IsUnit (toStalk (K := K) (tateOrigin K)
    ⟨X 0, isRestricted_X (fun _ : Fin 1 ↦ (1 : ℝ)) 0⟩) := by
  rw [isUnit_iff_stalkResidue_ne_zero, stalkResidue_toStalk, not_not,
    Ideal.Quotient.eq_zero_iff_mem, mem_tateOrigin_asIdeal_iff]; simp

/-- The maximal ideal of `stalk (tateOrigin K)` is nonzero. -/
theorem maximalIdeal_stalk_tateOrigin_ne_bot :
    IsLocalRing.maximalIdeal (stalk (K := K) (tateOrigin K)) ≠ ⊥ := fun hbot ↦
  toStalk_tateOrigin_X_ne_zero <| Ideal.mem_bot.mp <| hbot ▸
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr not_isUnit_toStalk_tateOrigin_X)

/-- The classical stalk $\mathcal{O}_{\mathrm{Sp}(T_1(K)), x_0}$ at the origin is not a field. -/
theorem not_isField_stalk_tateOrigin : ¬ IsField (stalk (K := K) (tateOrigin K)) :=
  mt IsLocalRing.isField_iff_maximalIdeal_eq.mp maximalIdeal_stalk_tateOrigin_ne_bot

/-- $1 - X_0 \in K\langle X_0 \rangle$ maps to a unit in `stalk (tateOrigin K)`. -/
theorem isUnit_toStalk_tateOrigin_one_sub_X : IsUnit (toStalk (K := K) (tateOrigin K)
    (1 - ⟨X 0, isRestricted_X (fun _ : Fin 1 ↦ (1 : ℝ)) 0⟩)) :=
  isUnit_toStalk_of_not_mem (by rw [mem_tateOrigin_asIdeal_iff, map_sub, map_one]; simp)
end TateOrigin

end TauCeti.AffinoidSubdomain

namespace AlgHom
section Functoriality
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C]
  [hA : Fact (IsAffinoidAlgebra K A)] [hB : Fact (IsAffinoidAlgebra K B)]
  [hC : Fact (IsAffinoidAlgebra K C)]

/-- Coordinate presheaf pullback $\varphi^\sharp$ along $\varphi : A \toₐ[K] B$. -/
@[expose] noncomputable def weakAffinoidPresheafMap (φ : A →ₐ[K] B) :
    AffinoidSubdomain.presheaf (K := K) (A := A) ⟶
      φ.weakAffinoidMap.comapFunctor.op ⋙ AffinoidSubdomain.presheaf where
  app U := CommAlgCat.ofHom
    ((AffinoidSubdomain.restrict (by simp)).comp (U.unop.comapSections φ))
  naturality {U V} f := by
    apply CommAlgCat.hom_ext
    apply U.unop.isAffinoidSubdomainMap.algHom_ext
      (φ.weakAffinoidMap.comapFunctor.op.obj V).unop.isAffinoidAlgebra
    ext a; exact ((congrArg (AffinoidSubdomain.restrict _) ((congrArg (V.unop.comapSections φ)
      (AffinoidSubdomain.restrict_toSections (leOfHom f.unop) a)).trans
      (V.unop.comapSections_toSections φ a))).trans
      (AffinoidSubdomain.restrict_toSections _ (φ a))).trans
      (((congrArg (AffinoidSubdomain.restrict (leOfHom (φ.weakAffinoidMap.comapFunctor.map f.unop)))
        ((congrArg (AffinoidSubdomain.restrict _) (U.unop.comapSections_toSections φ a)).trans
          (AffinoidSubdomain.restrict_toSections _ (φ a)))).trans
        (AffinoidSubdomain.restrict_toSections _ (φ a))).symm)

/-- Component formula for `weakAffinoidPresheafMap φ` on an affinoid subdomain $U$. -/
theorem weakAffinoidPresheafMap_def (φ : A →ₐ[K] B) (U : AffinoidSubdomain K A) :
    φ.weakAffinoidPresheafMap.app (op U) =
      CommAlgCat.ofHom ((AffinoidSubdomain.restrict (by simp)).comp (U.comapSections φ)) := rfl

/-- Underlying $K$-algebra homomorphism of `(weakAffinoidPresheafMap φ).app (op U)`. -/
@[grind =] theorem weakAffinoidPresheafMap_app_hom (φ : A →ₐ[K] B)
    (U : AffinoidSubdomain K A) : (φ.weakAffinoidPresheafMap.app (op U)).hom =
      (AffinoidSubdomain.restrict (by simp)).comp (U.comapSections φ) := rfl

/-- Pointwise evaluation of `(weakAffinoidPresheafMap φ).app (op U)` on a section $s$. -/
@[simp, grind =] theorem weakAffinoidPresheafMap_app_apply (φ : A →ₐ[K] B)
    (U : AffinoidSubdomain K A) (s : U.sections) : φ.weakAffinoidPresheafMap.app (op U) s =
      AffinoidSubdomain.restrict (by simp) (U.comapSections φ s) := rfl

/-- Compatibility of `weakAffinoidPresheafMap φ` with global-to-subdomain maps `toSections`. -/
@[grind =] theorem weakAffinoidPresheafMap_app_toSections (φ : A →ₐ[K] B)
    (U : AffinoidSubdomain K A) (a : A) :
    φ.weakAffinoidPresheafMap.app (op U) (U.toSections a) =
      (φ.weakAffinoidMap.comapFunctor.obj U).toSections (φ a) :=
  (congrArg (AffinoidSubdomain.restrict _) (U.comapSections_toSections φ a)).trans
    (AffinoidSubdomain.restrict_toSections _ (φ a))

/-- Coordinate presheaf pullback on `ringPresheaf` along $\varphi : A \toₐ[K] B$. -/
@[expose] noncomputable def weakAffinoidRingPresheafMap (φ : A →ₐ[K] B) :
    AffinoidSubdomain.ringPresheaf (K := K) (A := A) ⟶
      φ.weakAffinoidMap.comapFunctor.op ⋙ AffinoidSubdomain.ringPresheaf :=
  Functor.whiskerRight φ.weakAffinoidPresheafMap (forget₂ (CommAlgCat.{u} K) CommRingCat.{u})

/-- Whiskering formula for `weakAffinoidRingPresheafMap φ`. -/
theorem weakAffinoidRingPresheafMap_def (φ : A →ₐ[K] B) :
    φ.weakAffinoidRingPresheafMap = Functor.whiskerRight φ.weakAffinoidPresheafMap
      (forget₂ (CommAlgCat.{u} K) CommRingCat.{u}) := rfl

/-- Component of `weakAffinoidRingPresheafMap φ` on an affinoid subdomain $U$. -/
@[simp, grind =] theorem weakAffinoidRingPresheafMap_app (φ : A →ₐ[K] B)
    (U : AffinoidSubdomain K A) : φ.weakAffinoidRingPresheafMap.app (op U) = CommRingCat.ofHom
      ((AffinoidSubdomain.restrict (by simp)).comp (U.comapSections φ)).toRingHom := rfl

/-- Pointwise evaluation of `(weakAffinoidRingPresheafMap φ).app (op U)` on $s$. -/
@[grind =] theorem weakAffinoidRingPresheafMap_app_apply (φ : A →ₐ[K] B)
    (U : AffinoidSubdomain K A) (s : U.sections) : φ.weakAffinoidRingPresheafMap.app (op U) s =
      AffinoidSubdomain.restrict (by simp) (U.comapSections φ s) := rfl

/-- Compatibility of `weakAffinoidRingPresheafMap φ` with global-to-subdomain maps `toSections`. -/
@[grind =] theorem weakAffinoidRingPresheafMap_app_toSections (φ : A →ₐ[K] B)
    (U : AffinoidSubdomain K A) (a : A) :
    φ.weakAffinoidRingPresheafMap.app (op U) (U.toSections a) =
      (φ.weakAffinoidMap.comapFunctor.obj U).toSections (φ a) :=
  φ.weakAffinoidPresheafMap_app_toSections U a

private theorem presheaf_eqToHom_op_eq_map {D : Type u} [CommRing D] [Algebra K D]
    {U V : AffinoidSubdomain K D} (h : V = U) :
    eqToHom (show (AffinoidSubdomain.presheaf (K := K) (A := D)).obj (op U) =
        (AffinoidSubdomain.presheaf (K := K) (A := D)).obj (op V) by rw [h]) =
      (AffinoidSubdomain.presheaf (K := K) (A := D)).map (homOfLE (le_of_eq h)).op := by
  rw [← eqToHom_map (AffinoidSubdomain.presheaf (K := K) (A := D)) (congrArg op h.symm)]
  exact congrArg (AffinoidSubdomain.presheaf (K := K) (A := D)).map (Subsingleton.elim _ _)

/-- Identity law for `weakAffinoidPresheafMap`. -/
@[simp] theorem weakAffinoidPresheafMap_id : (AlgHom.id K A).weakAffinoidPresheafMap =
    eqToHom (by rw [weakAffinoidMap_id, GTopology.ContinuousMap.comapFunctor_id]; rfl) := by
  ext ⟨U⟩ : 2
  have hU : (AlgHom.id K A).weakAffinoidMap.comapFunctor.obj U = U := by simp
  rw [eqToHom_app, presheaf_eqToHom_op_eq_map hU]; apply CommAlgCat.hom_ext
  apply U.isAffinoidSubdomainMap.algHom_ext
    ((AlgHom.id K A).weakAffinoidMap.comapFunctor.obj U).isAffinoidAlgebra
  ext a; exact ((AlgHom.id K A).weakAffinoidPresheafMap_app_toSections U a).trans
    (AffinoidSubdomain.restrict_toSections (le_of_eq hU) a).symm

/-- Composition law for `weakAffinoidPresheafMap`. -/
theorem weakAffinoidPresheafMap_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (ψ.comp φ).weakAffinoidPresheafMap = φ.weakAffinoidPresheafMap ≫
      Functor.whiskerLeft φ.weakAffinoidMap.comapFunctor.op ψ.weakAffinoidPresheafMap ≫
      (Functor.associator φ.weakAffinoidMap.comapFunctor.op
        ψ.weakAffinoidMap.comapFunctor.op AffinoidSubdomain.presheaf).inv ≫
      eqToHom (by rw [weakAffinoidMap_comp, GTopology.ContinuousMap.comapFunctor_comp]; rfl) := by
  ext ⟨U⟩ : 2
  have hU : (ψ.comp φ).weakAffinoidMap.comapFunctor.obj U =
      ψ.weakAffinoidMap.comapFunctor.obj (φ.weakAffinoidMap.comapFunctor.obj U) := by simp
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Category.id_comp, eqToHom_app, presheaf_eqToHom_op_eq_map hU]; apply CommAlgCat.hom_ext
  apply U.isAffinoidSubdomainMap.algHom_ext
    ((ψ.comp φ).weakAffinoidMap.comapFunctor.obj U).isAffinoidAlgebra
  ext a; exact ((ψ.comp φ).weakAffinoidPresheafMap_app_toSections U a).trans
    (((congrArg (AffinoidSubdomain.restrict (le_of_eq hU))
      ((congrArg (ψ.weakAffinoidPresheafMap.app (op (φ.weakAffinoidMap.comapFunctor.obj U)))
        (φ.weakAffinoidPresheafMap_app_toSections U a)).trans
        (ψ.weakAffinoidPresheafMap_app_toSections _ (φ a)))).trans
      (AffinoidSubdomain.restrict_toSections (le_of_eq hU) (ψ (φ a)))).symm)

/-- Identity law for `weakAffinoidRingPresheafMap`. -/
@[simp] theorem weakAffinoidRingPresheafMap_id : (AlgHom.id K A).weakAffinoidRingPresheafMap =
    eqToHom (by rw [weakAffinoidMap_id, GTopology.ContinuousMap.comapFunctor_id]; rfl) := by
  ext U : 2; rw [weakAffinoidRingPresheafMap, Functor.whiskerRight_app, weakAffinoidPresheafMap_id,
    eqToHom_app, eqToHom_map, eqToHom_app]; rfl

/-- Composition law for `weakAffinoidRingPresheafMap`. -/
theorem weakAffinoidRingPresheafMap_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (ψ.comp φ).weakAffinoidRingPresheafMap = φ.weakAffinoidRingPresheafMap ≫
      Functor.whiskerLeft φ.weakAffinoidMap.comapFunctor.op ψ.weakAffinoidRingPresheafMap ≫
      (Functor.associator φ.weakAffinoidMap.comapFunctor.op
        ψ.weakAffinoidMap.comapFunctor.op AffinoidSubdomain.ringPresheaf).inv ≫
      eqToHom (by rw [weakAffinoidMap_comp, GTopology.ContinuousMap.comapFunctor_comp]; rfl) := by
  ext U : 2
  rw [weakAffinoidRingPresheafMap, Functor.whiskerRight_app, weakAffinoidPresheafMap_comp]
  simp only [NatTrans.comp_app, Functor.map_comp, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.id_comp, eqToHom_app, eqToHom_map]; rfl

private theorem stalk_eqToHom_germ {D : Type u} [CommRing D] [Algebra K D]
    [Fact (IsAffinoidAlgebra K D)] {x x' : MaximalSpectrum D} (h : x = x')
    (U : AffinoidSubdomain K D) (hx : x ∈ U) (s : U.sections) :
    (eqToHom (by rw [AffinoidSubdomain.stalk_def, AffinoidSubdomain.stalk_def, h]) :
      AffinoidSubdomain.stalk (K := K) x ⟶ AffinoidSubdomain.stalk (K := K) x')
      (AffinoidSubdomain.germ x U hx s) = AffinoidSubdomain.germ x' U (h ▸ hx) s := by
  subst h; rfl

/-- Induced stalk morphism $\varphi^\sharp_y$ in `CommRingCat.{u}` along $\varphi$. -/
@[expose] noncomputable def weakAffinoidStalkMap (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    AffinoidSubdomain.stalk (K := K) (hB.out.maximalSpectrumComap φ y) ⟶
      AffinoidSubdomain.stalk (K := K) y :=
  eqToHom (by simp [AffinoidSubdomain.stalk_def]) ≫
    φ.weakAffinoidMap.stalkMap φ.weakAffinoidRingPresheafMap y

/-- Explicit `GTopology.ContinuousMap.stalkMap` formula for `weakAffinoidStalkMap φ y`. -/
theorem weakAffinoidStalkMap_def (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    φ.weakAffinoidStalkMap y = eqToHom (by simp [AffinoidSubdomain.stalk_def]) ≫
      φ.weakAffinoidMap.stalkMap φ.weakAffinoidRingPresheafMap y := rfl

/-- Action of `weakAffinoidStalkMap φ y` on the germ of a section $s \in \mathcal{O}(U)$. -/
@[simp] theorem weakAffinoidStalkMap_germ (φ : A →ₐ[K] B) (y : MaximalSpectrum B)
    (U : AffinoidSubdomain K A) (hy : hB.out.maximalSpectrumComap φ y ∈ U) (s : U.sections) :
    φ.weakAffinoidStalkMap y (AffinoidSubdomain.germ (hB.out.maximalSpectrumComap φ y) U hy s) =
      AffinoidSubdomain.germ y (U.comap φ) ((AffinoidSubdomain.mem_comap U φ y).mpr hy)
        (U.comapSections φ s) := by
  let pA := (AffinoidSubdomain.weakGTopology (K := K) (A := A)).pointElement (φ.weakAffinoidMap y)
    (by rw [weakAffinoidMap_apply, AffinoidSubdomain.setEmbedding_apply]; exact hy)
  have h0 : φ.weakAffinoidStalkMap y
      (AffinoidSubdomain.germ (hB.out.maximalSpectrumComap φ y) U hy s) =
      (((AffinoidSubdomain.weakGTopology (K := K) (A := A)).point
        (φ.weakAffinoidMap y)).toPresheafFiber U pA AffinoidSubdomain.ringPresheaf ≫
        φ.weakAffinoidMap.stalkMap φ.weakAffinoidRingPresheafMap y) s := by
    change φ.weakAffinoidMap.stalkMap φ.weakAffinoidRingPresheafMap y
      ((eqToHom _ : AffinoidSubdomain.stalk (K := K) (hB.out.maximalSpectrumComap φ y) ⟶
        AffinoidSubdomain.stalk (K := K) (φ.weakAffinoidMap y))
        (AffinoidSubdomain.germ _ U hy s)) = _
    rw [stalk_eqToHom_germ (φ.weakAffinoidMap_apply y).symm]
    exact congrArg (φ.weakAffinoidMap.stalkMap φ.weakAffinoidRingPresheafMap y)
      (congrArg (fun p ↦ (((AffinoidSubdomain.weakGTopology (K := K) (A := A)).point
        (φ.weakAffinoidMap y)).toPresheafFiber U p AffinoidSubdomain.ringPresheaf) s)
        (Subsingleton.elim _ _))
  refine (h0.trans (congrArg (fun k ↦ k s)
    (φ.weakAffinoidMap.toPresheafFiber_stalkMap φ.weakAffinoidRingPresheafMap y U pA))).trans
    (Eq.trans ?_ (AffinoidSubdomain.germ_restrict y
      (show φ.weakAffinoidMap.comapFunctor.obj U ≤ U.comap φ by simp)
      (by simpa using hy) (U.comapSections φ s)))
  exact congrArg (fun p ↦ (((AffinoidSubdomain.weakGTopology (K := K) (A := B)).point
    y).toPresheafFiber (φ.weakAffinoidMap.comapFunctor.obj U) p AffinoidSubdomain.ringPresheaf)
    (AffinoidSubdomain.restrict _ (U.comapSections φ s))) (Subsingleton.elim _ _)

/-- `weakAffinoidStalkMap φ y` intertwines `toStalk` with $\varphi : A \toₐ[K] B$. -/
@[simp] theorem weakAffinoidStalkMap_toStalk (φ : A →ₐ[K] B) (y : MaximalSpectrum B) (a : A) :
    φ.weakAffinoidStalkMap y (AffinoidSubdomain.toStalk (hB.out.maximalSpectrumComap φ y) a) =
      AffinoidSubdomain.toStalk y (φ a) := by
  rw [← AffinoidSubdomain.germ_toSections (hB.out.maximalSpectrumComap φ y) ⊤
    (SetLike.mem_coe.mp (by simp)), weakAffinoidStalkMap_germ,
    AffinoidSubdomain.comapSections_toSections, AffinoidSubdomain.germ_toSections]

/-- Induced $K$-algebra stalk homomorphism $\varphi^\sharp_y$ along $\varphi : A \toₐ[K] B$. -/
noncomputable def weakAffinoidStalkAlgHom (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    AffinoidSubdomain.stalk (K := K) (hB.out.maximalSpectrumComap φ y) →ₐ[K]
      AffinoidSubdomain.stalk (K := K) y where
  toRingHom := (φ.weakAffinoidStalkMap y).hom
  commutes' c := by
    rw [← (AffinoidSubdomain.toStalk (K := K) (hB.out.maximalSpectrumComap φ y)).commutes c,
      ← (AffinoidSubdomain.toStalk (K := K) y).commutes c, ← φ.commutes c]
    exact φ.weakAffinoidStalkMap_toStalk y (algebraMap K A c)

/-- Underlying ring homomorphism formula for `weakAffinoidStalkAlgHom φ y`. -/
theorem weakAffinoidStalkAlgHom_def (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    (φ.weakAffinoidStalkAlgHom y).toRingHom = (φ.weakAffinoidStalkMap y).hom := by rfl

/-- Action of `weakAffinoidStalkAlgHom φ y` on the germ of a section $s \in \mathcal{O}(U)$. -/
@[simp] theorem weakAffinoidStalkAlgHom_germ (φ : A →ₐ[K] B) (y : MaximalSpectrum B)
    (U : AffinoidSubdomain K A) (hy : hB.out.maximalSpectrumComap φ y ∈ U) (s : U.sections) :
    φ.weakAffinoidStalkAlgHom y
      (AffinoidSubdomain.germ (hB.out.maximalSpectrumComap φ y) U hy s) =
      AffinoidSubdomain.germ y (U.comap φ) ((AffinoidSubdomain.mem_comap U φ y).mpr hy)
        (U.comapSections φ s) := φ.weakAffinoidStalkMap_germ y U hy s

/-- `weakAffinoidStalkAlgHom φ y` intertwines `toStalk` with $\varphi : A \toₐ[K] B$. -/
@[simp] theorem weakAffinoidStalkAlgHom_toStalk (φ : A →ₐ[K] B) (y : MaximalSpectrum B) (a : A) :
    φ.weakAffinoidStalkAlgHom y
      (AffinoidSubdomain.toStalk (hB.out.maximalSpectrumComap φ y) a) =
      AffinoidSubdomain.toStalk y (φ a) := φ.weakAffinoidStalkMap_toStalk y a

/-- Identity functoriality law for `weakAffinoidStalkMap` in `CommRingCat.{u}`. -/
@[simp] theorem weakAffinoidStalkMap_id (x : MaximalSpectrum A) :
    (AlgHom.id K A).weakAffinoidStalkMap x =
      eqToHom (by simp [AffinoidSubdomain.stalk_def]) := by
  apply CommRingCat.hom_ext; ext z
  obtain ⟨U, hx, s, rfl⟩ := AffinoidSubdomain.exists_germ_eq
    (hA.out.maximalSpectrumComap (AlgHom.id K A) x) z
  change (AlgHom.id K A).weakAffinoidStalkMap x (AffinoidSubdomain.germ _ U hx s) =
    (eqToHom _ : AffinoidSubdomain.stalk (K := K) _ ⟶ AffinoidSubdomain.stalk (K := K) x)
      (AffinoidSubdomain.germ _ U hx s)
  have hx_eq : hA.out.maximalSpectrumComap (AlgHom.id K A) x = x := by simp
  rw [weakAffinoidStalkMap_germ, stalk_eqToHom_germ hx_eq,
    ← AffinoidSubdomain.germ_restrict x (le_of_eq U.comap_id.symm) (hx_eq ▸ hx)]
  exact congrArg (AffinoidSubdomain.germ x U (hx_eq ▸ hx))
    (DFunLike.congr_fun U.restrict_comapSections_id s)

/-- Composition functoriality law for `weakAffinoidStalkMap` in `CommRingCat.{u}`. -/
theorem weakAffinoidStalkMap_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) (z : MaximalSpectrum C) :
    (ψ.comp φ).weakAffinoidStalkMap z =
      eqToHom (by simp [AffinoidSubdomain.stalk_def,
        IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]) ≫
        φ.weakAffinoidStalkMap (hC.out.maximalSpectrumComap ψ z) ≫
        ψ.weakAffinoidStalkMap z := by
  apply CommRingCat.hom_ext; ext w
  obtain ⟨U, hz, s, rfl⟩ := AffinoidSubdomain.exists_germ_eq
    (hC.out.maximalSpectrumComap (ψ.comp φ) z) w
  change (ψ.comp φ).weakAffinoidStalkMap z (AffinoidSubdomain.germ _ U hz s) =
    ψ.weakAffinoidStalkMap z (φ.weakAffinoidStalkMap (hC.out.maximalSpectrumComap ψ z)
      ((eqToHom _ : AffinoidSubdomain.stalk (K := K) _ ⟶ AffinoidSubdomain.stalk (K := K) _)
        (AffinoidSubdomain.germ _ U hz s)))
  have hz_eq : hC.out.maximalSpectrumComap (ψ.comp φ) z =
      hB.out.maximalSpectrumComap φ (hC.out.maximalSpectrumComap ψ z) := by
    simp [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]
  rw [stalk_eqToHom_germ hz_eq, weakAffinoidStalkMap_germ, weakAffinoidStalkMap_germ,
    weakAffinoidStalkMap_germ, ← AffinoidSubdomain.germ_restrict z
      (le_of_eq (U.comap_comp φ ψ).symm) ((AffinoidSubdomain.mem_comap (U.comap φ) ψ z).mpr
        ((AffinoidSubdomain.mem_comap U φ _).mpr (hz_eq ▸ hz)))]
  exact congrArg (AffinoidSubdomain.germ z ((U.comap φ).comap ψ) _)
    (DFunLike.congr_fun (U.comapSections_comp φ ψ) s)

/-- Pointwise identity law for `weakAffinoidStalkAlgHom`. -/
@[simp] theorem weakAffinoidStalkAlgHom_id_apply (x : MaximalSpectrum A)
    (w : AffinoidSubdomain.stalk (K := K) (hA.out.maximalSpectrumComap (AlgHom.id K A) x)) :
    (AlgHom.id K A).weakAffinoidStalkAlgHom x w =
      (eqToHom (by simp [AffinoidSubdomain.stalk_def]) :
        AffinoidSubdomain.stalk (K := K) (hA.out.maximalSpectrumComap (AlgHom.id K A) x) ⟶
          AffinoidSubdomain.stalk (K := K) x) w := by
  change (AlgHom.id K A).weakAffinoidStalkMap x w = _; rw [weakAffinoidStalkMap_id]

/-- Pointwise composition law for `weakAffinoidStalkAlgHom`. -/
theorem weakAffinoidStalkAlgHom_comp_apply (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) (z : MaximalSpectrum C)
    (w : AffinoidSubdomain.stalk (K := K) (hC.out.maximalSpectrumComap (ψ.comp φ) z)) :
    (ψ.comp φ).weakAffinoidStalkAlgHom z w = ψ.weakAffinoidStalkAlgHom z
      (φ.weakAffinoidStalkAlgHom (hC.out.maximalSpectrumComap ψ z) ((eqToHom (by simp
        [AffinoidSubdomain.stalk_def, IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]) :
        AffinoidSubdomain.stalk (K := K) (hC.out.maximalSpectrumComap (ψ.comp φ) z) ⟶
          AffinoidSubdomain.stalk (K := K) _) w)) := by
  change (ψ.comp φ).weakAffinoidStalkMap z w = _; rw [weakAffinoidStalkMap_comp]; rfl

/-- Compatibility of `weakAffinoidStalkAlgHom` with stalk residue evaluation. -/
@[simp] theorem stalkResidue_weakAffinoidStalkAlgHom (φ : A →ₐ[K] B) (y : MaximalSpectrum B)
    (z : AffinoidSubdomain.stalk (K := K) (hB.out.maximalSpectrumComap φ y)) :
    AffinoidSubdomain.stalkResidue y (φ.weakAffinoidStalkAlgHom y z) =
      Ideal.quotientMapₐ y.asIdeal φ (by rw [IsAffinoidAlgebra.maximalSpectrumComap_asIdeal])
        (AffinoidSubdomain.stalkResidue (hB.out.maximalSpectrumComap φ y) z) := by
  obtain ⟨U, hx, s, rfl⟩ := AffinoidSubdomain.exists_germ_eq (hB.out.maximalSpectrumComap φ y) z
  have hhom : (AffinoidSubdomain.stalkResidue (K := K) y).comp
      ((AffinoidSubdomain.germ y (U.comap φ) ((AffinoidSubdomain.mem_comap U φ y).mpr hx)).comp
        (U.comapSections φ)) =
      (Ideal.quotientMapₐ y.asIdeal φ
        (by rw [IsAffinoidAlgebra.maximalSpectrumComap_asIdeal])).comp
        ((AffinoidSubdomain.stalkResidue (K := K) (hB.out.maximalSpectrumComap φ y)).comp
          (AffinoidSubdomain.germ (hB.out.maximalSpectrumComap φ y) U hx)) := by
    apply U.isAffinoidSubdomainMap.algHom_ext (hB.out.quotient y.asIdeal); ext a; simp
  simpa only [AlgHom.comp_apply, weakAffinoidStalkAlgHom_germ] using DFunLike.congr_fun hhom s

/-- `weakAffinoidStalkAlgHom φ y` is a local homomorphism. -/
instance isLocalRingHom_weakAffinoidStalkAlgHom (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    IsLocalHom (φ.weakAffinoidStalkAlgHom y) where
  map_nonunit z hz := by
    rw [AffinoidSubdomain.isUnit_iff_stalkResidue_ne_zero] at hz ⊢
    intro h0; rw [stalkResidue_weakAffinoidStalkAlgHom, h0, map_zero] at hz; exact hz rfl

/-- `(weakAffinoidStalkMap φ y).hom` is a local ring homomorphism. -/
instance isLocalRingHom_weakAffinoidStalkMap (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    IsLocalHom (φ.weakAffinoidStalkMap y).hom :=
  isLocalHom_toRingHom (φ.weakAffinoidStalkAlgHom y)
end Functoriality
end AlgHom
