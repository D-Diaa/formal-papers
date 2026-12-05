module

public import PaperLib.AlgebraicGeometry.Rigid.ModuleGluing
public import PaperLib.RingTheory.Affinoid.WeierstrassDomain

import PaperLib.Topology.Sheaves.GTopology.Sheaf
import Mathlib.Algebra.Category.AlgCat.Limits
import TauCeti.RingTheory.Affinoid.QuotientNorm

/-!
# Multi-Generator Laurent Covers, Huber–BGR Refinements, and Tate's Sheaf Theorem

Following Bosch, Güntzer, and Remmert, §§7.2.4, 8.2.1, and 9.1.4, we prove Tate's degree-zero sheaf
theorem and module sheaf gluing on the rational affinoid site via a type-valued descent pipeline.

## Main declarations
- `laurentSign`, `relRational`, `RationalSubdomain`, `rationalGTopology`, `presheaf`,
  `modulePresheaf`, `isSheaf_presheaf`, `isSheaf_ringPresheaf`, `isSheaf_modulePresheaf`.
-/
public section
open CategoryTheory CategoryTheory.Limits Opposite _root_.MvPowerSeries
namespace TauCeti.AffinoidSubdomain
open PaperLib.AffinoidSubdomain
universe u w
section SectionsFact
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]
/-- `Fact (IsAffinoidAlgebra K V.sections)` witness for a subdomain's coordinate algebra
(delegating to `instFactIsAffinoidAlgebraSections`). -/
theorem instFactIsAffinoidAlgebraAffinoidSubdomainSections (V : AffinoidSubdomain K A) :
    Fact (IsAffinoidAlgebra K V.sections) := instFactIsAffinoidAlgebraSections V

private theorem maximalSpectrumComap_restrict_apply {W V : AffinoidSubdomain K A} (hWV : W ≤ V)
    (w : MaximalSpectrum W.sections) : V.isAffinoidAlgebra.maximalSpectrumComap V.toSections
      (W.isAffinoidAlgebra.maximalSpectrumComap (restrict hWV) w) =
      W.isAffinoidAlgebra.maximalSpectrumComap W.toSections w := by
  simpa [restrict_comp_toSections] using (congr_fun (IsAffinoidAlgebra.maximalSpectrumComap_comp
    V.isAffinoidAlgebra W.isAffinoidAlgebra V.toSections (restrict hWV)) w).symm

private theorem map_homOfLE_comp {P : (AffinoidSubdomain K A)ᵒᵖ ⥤ Type w}
    {U V W : AffinoidSubdomain K A} (hUV : U ≤ V) (hVW : V ≤ W) (x : P.obj (op W)) :
    P.map (homOfLE hUV).op (P.map (homOfLE hVW).op x) = P.map (homOfLE (hUV.trans hVW)).op x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp,
    Subsingleton.elim (homOfLE hUV ≫ homOfLE hVW) (homOfLE (hUV.trans hVW))]
end SectionsFact
section MultiLaurent
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
/-- Pushforward of `Z : AffinoidSubdomain K V.sections` to `AffinoidSubdomain K A`. -/
noncomputable def mapSubdomain (V : AffinoidSubdomain K A) (Z : AffinoidSubdomain K V.sections) :
    AffinoidSubdomain K A := ⟨V.isAffinoidAlgebra.maximalSpectrumComap V.toSections '' (Z : Set _),
      _, _, V.isAffinoidSubdomainMap.comp hA.out Z.isAffinoidSubdomainMap⟩

/-- Definitional carrier formula for `V.mapSubdomain Z`. -/
theorem mapSubdomain_def (V : AffinoidSubdomain K A) (Z) : (V.mapSubdomain Z).carrier =
    V.isAffinoidAlgebra.maximalSpectrumComap V.toSections '' (Z : Set _) := (rfl)

/-- Set coercion of `V.mapSubdomain Z` as the spectral image of `Z`. -/
@[simp] theorem coe_mapSubdomain (V : AffinoidSubdomain K A) (Z) : (V.mapSubdomain Z : Set _) =
    V.isAffinoidAlgebra.maximalSpectrumComap V.toSections '' (Z : Set _) := (rfl)

/-- Pointwise membership characterization of `V.mapSubdomain Z`. -/
@[grind =] theorem mem_mapSubdomain {V : AffinoidSubdomain K A} {Z} {x} :
    x ∈ V.mapSubdomain Z ↔ ∃ y ∈ Z, V.isAffinoidAlgebra.maximalSpectrumComap V.toSections y = x :=
  Iff.rfl

/-- The pushforward subdomain `V.mapSubdomain Z` is contained in `V`. -/
theorem mapSubdomain_le (V : AffinoidSubdomain K A) (Z) : V.mapSubdomain Z ≤ V :=
  (Set.image_subset_range _ _).trans V.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset

/-- Pushforward `V.mapSubdomain` is monotone in its subdomain argument. -/
theorem mapSubdomain_mono (V : AffinoidSubdomain K A) {Z₁ Z₂} (h : Z₁ ≤ Z₂) :
    V.mapSubdomain Z₁ ≤ V.mapSubdomain Z₂ := Set.image_mono h

/-- Pushing forward `⊤` along `V` recovers `V`. -/
@[simp] theorem mapSubdomain_top (V : AffinoidSubdomain K A) : V.mapSubdomain ⊤ = V :=
  SetLike.coe_injective <| by rw [coe_mapSubdomain, coe_top, Set.image_univ,
    V.isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out]

private theorem exists_comap_of_mem {V : AffinoidSubdomain K A} {x} (hx : x ∈ V) :
    ∃ y, V.isAffinoidAlgebra.maximalSpectrumComap V.toSections y = x :=
  Set.mem_range.mp ((V.isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out).symm ▸ hx)

private theorem top_mapSubdomain_comap (Z : AffinoidSubdomain K A) :
    (⊤ : AffinoidSubdomain K A).mapSubdomain (Z.comap (⊤ : AffinoidSubdomain K A).toSections) = Z :=
  SetLike.coe_injective <| by
    rw [coe_mapSubdomain, coe_comap, Set.image_preimage_eq_iff,
      (⊤ : AffinoidSubdomain K A).isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out, coe_top]
    exact Set.subset_univ _

/-- Transitivity identity `W.mapSubdomain (Z.comap (restrict hWV)) = W ⊓ V.mapSubdomain Z`. -/
theorem mapSubdomain_comap_restrict {W V : AffinoidSubdomain K A} (hWV : W ≤ V)
    (Z : AffinoidSubdomain K V.sections) :
    W.mapSubdomain (Z.comap (restrict hWV)) = W ⊓ V.mapSubdomain Z := by
  ext x; simp only [mem_mapSubdomain, mem_comap, mem_inf]
  refine ⟨fun ⟨w, hw, hx⟩ ↦ ⟨hx ▸ W.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset
    ⟨w, rfl⟩, _, hw, (maximalSpectrumComap_restrict_apply hWV w).trans hx⟩,
    fun ⟨hW, y, hy, hx⟩ ↦ ?_⟩
  subst hx; obtain ⟨w, hw⟩ := exists_comap_of_mem hW
  exact ⟨w, V.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out
    ((maximalSpectrumComap_restrict_apply hWV w).trans hw) ▸ hy, hw⟩

/-- Multi-generator classical Laurent subdomain $U(f, \varepsilon) \subseteq \mathrm{Sp}(A)$. -/
noncomputable def laurentSign : {n : ℕ} → (Fin n → A) → (Fin n → Bool) → AffinoidSubdomain K A
  | 0, _, _ => ⊤
  | _ + 1, f, ε => (if ε 0 then laurentLe (f 0) else laurentGe (f 0)) ⊓
      laurentSign (fun i ↦ f i.succ) (fun i ↦ ε i.succ)

/-- Set coercion of the multi-generator Laurent subdomain `laurentSign f ε`. -/
@[simp] theorem coe_laurentSign {n : ℕ} (f : Fin n → A) (ε : Fin n → Bool) :
    ((laurentSign f ε : AffinoidSubdomain K A) : Set _) =
      {x | ∀ i, if ε i then pointNorm K x (f i) ≤ 1 else 1 ≤ pointNorm K x (f i)} := by
  induction n with
  | zero => ext x; simp [laurentSign]
  | succ n ih => ext x; simp only [laurentSign, coe_inf, ih, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Fin.forall_fin_succ]; cases ε 0 <;> simp

/-- Carrier formula for the multi-generator Laurent subdomain `laurentSign f ε`. -/
theorem laurentSign_def {n : ℕ} (f : Fin n → A) (ε) : (laurentSign f ε : AffinoidSubdomain K A).1 =
    {x | ∀ i, if ε i then pointNorm K x (f i) ≤ 1 else 1 ≤ pointNorm K x (f i)} :=
  coe_laurentSign f ε

/-- Pointwise membership characterization of `laurentSign f ε`. -/
@[grind =] theorem mem_laurentSign {n : ℕ} {f : Fin n → A} {ε} {x} :
    x ∈ (laurentSign f ε : AffinoidSubdomain K A) ↔
      ∀ i, if ε i then pointNorm K x (f i) ≤ 1 else 1 ≤ pointNorm K x (f i) := by
  rw [← SetLike.mem_coe, coe_laurentSign, Set.mem_ofPred_eq]

/-- Contravariant pullback commutes with multi-generator Laurent subdomains. -/
@[simp, grind =] theorem comap_laurentSign {n : ℕ} (f : Fin n → A) (ε : Fin n → Bool)
    {B : Type u} [CommRing B] [Algebra K B] [Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    (laurentSign f ε : AffinoidSubdomain K A).comap φ = laurentSign (φ ∘ f) ε := by
  ext x; simp [mem_laurentSign]

/-- Relative multi-generator Laurent subdomain $V(f, \varepsilon) \subseteq V$. -/
noncomputable def relLaurentSign (V : AffinoidSubdomain K A) {n : ℕ} (f : Fin n → V.sections)
    (ε : Fin n → Bool) : AffinoidSubdomain K A := V.mapSubdomain (laurentSign f ε)

/-- Definitional unfolding of `V.relLaurentSign f ε` via `V.mapSubdomain`. -/
theorem relLaurentSign_def (V : AffinoidSubdomain K A) {n : ℕ} (f : Fin n → V.sections) (ε) :
    V.relLaurentSign f ε = V.mapSubdomain (laurentSign f ε) := (rfl)

/-- Set coercion of the relative multi-generator Laurent subdomain `V.relLaurentSign f ε`. -/
@[simp] theorem coe_relLaurentSign (V : AffinoidSubdomain K A) {n : ℕ} (f : Fin n → V.sections)
    (ε) : (V.relLaurentSign f ε : Set _) = V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
      {y | ∀ i, if ε i then pointNorm K y (f i) ≤ 1 else 1 ≤ pointNorm K y (f i)} := by
  rw [relLaurentSign_def, coe_mapSubdomain, coe_laurentSign]

/-- Pointwise membership characterization of `V.relLaurentSign f ε`. -/
theorem mem_relLaurentSign_iff {V : AffinoidSubdomain K A} {n : ℕ} {f : Fin n → V.sections} {ε}
    {x} : x ∈ V.relLaurentSign f ε ↔ ∃ y, (∀ i, if ε i then pointNorm K y (f i) ≤ 1
      else 1 ≤ pointNorm K y (f i)) ∧
        V.isAffinoidAlgebra.maximalSpectrumComap V.toSections y = x := by
  rw [← SetLike.mem_coe, coe_relLaurentSign, Set.mem_image]; rfl

/-- The relative multi-generator Laurent subdomain `V.relLaurentSign f ε` lies in `V`. -/
theorem relLaurentSign_le (V : AffinoidSubdomain K A) {n : ℕ} (f : Fin n → V.sections) (ε) :
    V.relLaurentSign f ε ≤ V := mapSubdomain_le V _

/-- Restricting `V.relLaurentSign f ε` to `W ≤ V` equals the intersection with `W`. -/
theorem relLaurentSign_restrict {W V : AffinoidSubdomain K A} (hWV : W ≤ V) {n : ℕ}
    (f : Fin n → V.sections) (ε) :
    W.relLaurentSign (restrict hWV ∘ f) ε = W ⊓ V.relLaurentSign f ε := by
  rw [relLaurentSign_def, relLaurentSign_def, ← comap_laurentSign, mapSubdomain_comap_restrict]

/-- Relative multi-generator Laurent subdomains over `⊤` recover global `laurentSign`. -/
@[simp] theorem top_relLaurentSign_toSections {n : ℕ} (f : Fin n → A) (ε : Fin n → Bool) :
    (⊤ : AffinoidSubdomain K A).relLaurentSign ((⊤ : AffinoidSubdomain K A).toSections ∘ f) ε =
      laurentSign f ε := by rw [relLaurentSign_def, ← comap_laurentSign, top_mapSubdomain_comap]

private theorem relLaurentSign_cons_aux {W V : AffinoidSubdomain K A} (hWV : W ≤ V) {b : Bool}
    {n : ℕ} (f : Fin (n + 1) → V.sections) (ε' : Fin n → Bool)
    (hW : (W : Set _) = V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
      {y | if b then pointNorm K y (f 0) ≤ 1 else 1 ≤ pointNorm K y (f 0)}) :
    W.relLaurentSign (fun i ↦ restrict hWV (f i.succ)) ε' = V.relLaurentSign f (Fin.cons b ε') := by
  rw [show (fun i : Fin n ↦ restrict hWV (f i.succ)) = restrict hWV ∘ (f ·.succ) from rfl,
    relLaurentSign_restrict]; apply SetLike.coe_injective; rw [coe_inf, hW, coe_relLaurentSign,
    coe_relLaurentSign, ← Set.image_inter
      (V.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out)]
  congr 1; ext y; simp [Fin.forall_fin_succ]

/-- Inductive step for `relLaurentSign` at sign `true`. -/
theorem relLaurentLe_relLaurentSign (V : AffinoidSubdomain K A) {n : ℕ}
    (f : Fin (n + 1) → V.sections) (ε') : (relLaurentLe V (f 0)).relLaurentSign
      (restrict (relLaurentLe_le V _) <| f ·.succ) ε' = V.relLaurentSign f (Fin.cons true ε') :=
  relLaurentSign_cons_aux (relLaurentLe_le V (f 0)) f ε' (coe_relLaurentLe V (f 0))

/-- Inductive step for `relLaurentSign` at sign `false`. -/
theorem relLaurentGe_relLaurentSign (V : AffinoidSubdomain K A) {n : ℕ}
    (f : Fin (n + 1) → V.sections) (ε') : (relLaurentGe V (f 0)).relLaurentSign
      (restrict (relLaurentGe_le V _) <| f ·.succ) ε' = V.relLaurentSign f (Fin.cons false ε') :=
  relLaurentSign_cons_aux (relLaurentGe_le V (f 0)) f ε' (coe_relLaurentGe V (f 0))

/-- `{V(f, ε)}_ε` covers `V` in `weakGTopology`. -/
theorem weakGTopology_covers_relLaurentSign (V : AffinoidSubdomain K A) {n : ℕ}
    (f : Fin n → V.sections) : (weakGTopology (K := K) (A := A)).Covers V
      (Set.range fun ε : Fin n → Bool ↦ V.relLaurentSign f ε) := by classical
  rw [weakGTopology_covers_iff_of_finite (Set.finite_range _), Set.sUnion_image, Set.biUnion_range]
  refine Set.Subset.antisymm (Set.iUnion_subset fun ε ↦ relLaurentSign_le V f ε) fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := exists_comap_of_mem hx; refine Set.mem_iUnion.mpr
    ⟨fun i ↦ decide (pointNorm K y (f i) ≤ 1), mem_relLaurentSign_iff.mpr ⟨y, fun i ↦ ?_, rfl⟩⟩
  by_cases h : pointNorm K y (f i) ≤ 1 <;> simp [h, le_of_not_ge]

/-- `{U(f, ε)}_ε` covers `⊤` in `weakGTopology`. -/
theorem weakGTopology_covers_laurentSign {n : ℕ} (f : Fin n → A) :
    (weakGTopology (K := K) (A := A)).Covers ⊤ (Set.range (laurentSign f)) := by
  simpa only [top_relLaurentSign_toSections] using weakGTopology_covers_relLaurentSign
    (⊤ : AffinoidSubdomain K A) ((⊤ : AffinoidSubdomain K A).toSections ∘ f)

/-- Relative rational affinoid subdomain inside $V \subseteq \mathrm{Sp}(A)$. -/
noncomputable def relRational (V : AffinoidSubdomain K A) {m : ℕ} (g : V.sections)
    (f : Fin m → V.sections) (hf : Ideal.span (insert g (Set.range f)) = ⊤) :
    AffinoidSubdomain K A := V.mapSubdomain (rational g f hf)

/-- Definitional unfolding of `V.relRational g f hf` via `V.mapSubdomain`. -/
theorem relRational_def (V : AffinoidSubdomain K A) {m : ℕ} (g) (f : Fin m → V.sections) (hf) :
    V.relRational g f hf = V.mapSubdomain (rational g f hf) := (rfl)

/-- Set coercion of the relative rational subdomain `V.relRational g f hf`. -/
@[simp] theorem coe_relRational (V : AffinoidSubdomain K A) {m : ℕ} (g) (f : Fin m → V.sections)
    (hf) : (V.relRational g f hf : Set _) =
      V.isAffinoidAlgebra.maximalSpectrumComap V.toSections '' rationalDomain K g f := by
  rw [relRational_def, coe_mapSubdomain, coe_rational]

/-- The relative rational subdomain `V.relRational g f hf` is contained in `V`. -/
theorem relRational_le (V : AffinoidSubdomain K A) {m : ℕ} (g) (f : Fin m → V.sections) (hf) :
    V.relRational g f hf ≤ V := mapSubdomain_le V _

/-- Restricting `V.relRational g f hf` to `W ≤ V` equals the intersection with `W`. -/
theorem relRational_restrict {W V : AffinoidSubdomain K A} (hWV : W ≤ V) {m : ℕ}
    (g : V.sections) (f : Fin m → V.sections) (hf : Ideal.span (insert g (Set.range f)) = ⊤) :
    W.relRational (restrict hWV g) (restrict hWV ∘ f)
      (by rw [Set.range_comp, ← Set.image_insert_eq, ← Ideal.map_span, hf, Ideal.map_top]) =
      W ⊓ V.relRational g f hf := by
  rw [relRational_def, relRational_def, ← comap_rational, mapSubdomain_comap_restrict]

/-- Relative rational subdomains over `⊤` recover global `AffinoidSubdomain.rational`. -/
@[simp] theorem top_relRational_toSections {m : ℕ} (g : A) (f : Fin m → A)
    (hf : Ideal.span (insert g (Set.range f)) = ⊤) :
    (⊤ : AffinoidSubdomain K A).relRational ((⊤ : AffinoidSubdomain K A).toSections g)
      ((⊤ : AffinoidSubdomain K A).toSections ∘ f)
      (by rw [Set.range_comp, ← Set.image_insert_eq, ← Ideal.map_span, hf, Ideal.map_top]) =
      rational g f hf := by rw [relRational_def, ← comap_rational, top_mapSubdomain_comap]

/-- Relative standard rational cover admissibility in `weakGTopology`. -/
theorem weakGTopology_covers_relRationalSelf (V : AffinoidSubdomain K A) {n : ℕ}
    (g : Fin n → V.sections) (hg : Ideal.span (Set.range g) = ⊤) :
    (weakGTopology (K := K) (A := A)).Covers V (Set.range fun i : Fin n ↦
      V.relRational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)])) := by
  rw [weakGTopology_covers_iff_of_finite (Set.finite_range _), Set.sUnion_image, Set.biUnion_range]
  simp only [coe_relRational, ← Set.image_iUnion,
    (V.isAffinoidAlgebra.iUnion_rationalDomain_self_eq_univ_iff g).mpr hg, Set.image_univ,
    V.isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out]
end MultiLaurent
end TauCeti.AffinoidSubdomain
namespace TauCeti
universe u
section RationalSite
variable (K : Type*) [NontriviallyNormedField K] (A : Type u) [CommRing A] [Algebra K A]
/-- The bundled poset $\mathrm{Rat}(\mathrm{Sp}(A))$ of rational subdomains of $\mathrm{Sp}(A)$. -/
structure RationalSubdomain where
  /-- The underlying set of classical points in $\mathrm{Sp}(A)$. -/
  carrier : Set (MaximalSpectrum A)
  /-- Witness that `carrier` is a rational domain of $\mathrm{Sp}(A)$. -/
  isRationalDomain : IsRationalDomain K carrier
namespace RationalSubdomain
variable {K A}
/-- Set-like coercion of `RationalSubdomain K A` to subsets of `MaximalSpectrum A`. -/
instance : SetLike (RationalSubdomain K A) (MaximalSpectrum A) where
  coe := carrier; coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/-- Extensionality for `RationalSubdomain K A` by classical point membership. -/
@[ext] theorem ext {U V : RationalSubdomain K A} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h

/-- Subset-inclusion partial order on `RationalSubdomain K A`. -/
instance : PartialOrder (RationalSubdomain K A) := .ofSetLike _

/-- Order embedding of `RationalSubdomain K A` into `Set (MaximalSpectrum A)`. -/
def setEmbedding : RationalSubdomain K A ↪o Set (MaximalSpectrum A) :=
  .ofMapLEIff (↑) (fun _ _ ↦ SetLike.coe_subset_coe)

/-- Definitional unfolding of `RationalSubdomain.setEmbedding`. -/
theorem setEmbedding_def :
    RationalSubdomain.setEmbedding (K := K) (A := A) =
      .ofMapLEIff (↑) (fun _ _ ↦ SetLike.coe_subset_coe) := (rfl)

/-- Underlying set of `RationalSubdomain.setEmbedding U`. -/
@[simp, grind =] theorem setEmbedding_apply (U : RationalSubdomain K A) :
    setEmbedding U = (U : Set _) := (rfl)

/-- Construct a bundled `RationalSubdomain K A` from unit-ideal generators `g` and `f`. -/
def ofRational {m : ℕ} (g : A) (f : Fin m → A) (hf : Ideal.span (insert g (Set.range f)) = ⊤) :
    RationalSubdomain K A := ⟨rationalDomain K g f, isRationalDomain_rationalDomain hf⟩

/-- Definitional carrier formula for `ofRational g f hf`. -/
theorem ofRational_def {m : ℕ} (g : A) (f : Fin m → A) (hf) :
    (ofRational g f hf : RationalSubdomain K A).1 = rationalDomain K g f := (rfl)

/-- Set coercion of `ofRational g f hf` is `rationalDomain K g f`. -/
@[simp] theorem coe_ofRational {m : ℕ} (g : A) (f : Fin m → A) (hf) :
    ((ofRational g f hf : RationalSubdomain K A) : Set _) = rationalDomain K g f := (rfl)

/-- Pointwise membership characterization of `ofRational g f hf`. -/
@[grind =] theorem mem_ofRational {m : ℕ} {g : A} {f : Fin m → A} {hf} {x} :
    x ∈ (ofRational g f hf : RationalSubdomain K A) ↔
      pointNorm K x g ≠ 0 ∧ ∀ i, pointNorm K x (f i) ≤ pointNorm K x g := mem_rationalDomain

/-- Bounded-order structure on `RationalSubdomain K A` (`⊤ = Set.univ`, `⊥ = ∅`). -/
instance : BoundedOrder (RationalSubdomain K A) where
  top := ⟨Set.univ, IsRationalDomain.univ⟩; le_top _ := Set.subset_univ _
  bot := ⟨∅, IsRationalDomain.empty⟩; bot_le _ := Set.empty_subset _

/-- Set coercion of the top rational subdomain `⊤` is `Set.univ`. -/
@[simp] theorem coe_top : ((⊤ : RationalSubdomain K A) : Set (MaximalSpectrum A)) = Set.univ := rfl

/-- Set coercion of the bottom rational subdomain `⊥` is `∅`. -/
@[simp] theorem coe_bot : ((⊥ : RationalSubdomain K A) : Set (MaximalSpectrum A)) = ∅ := rfl

/-- Every classical point of $\mathrm{Sp}(A)$ belongs to `⊤`. -/
@[simp] theorem mem_top (x : MaximalSpectrum A) : x ∈ (⊤ : RationalSubdomain K A) := Set.mem_univ x

/-- No classical point of $\mathrm{Sp}(A)$ belongs to `⊥`. -/
@[simp] theorem not_mem_bot (x) : x ∉ (⊥ : RationalSubdomain K A) := Set.notMem_empty x
section Preimage
variable [IsUltrametricDist K] [CompleteSpace K] {B C : Type u} [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [hB : Fact (IsAffinoidAlgebra K B)] [hC : Fact (IsAffinoidAlgebra K C)]
/-- Contravariant pullback of a rational subdomain along $\varphi : A \to B$. -/
noncomputable def comap (U : RationalSubdomain K A) (φ : A →ₐ[K] B) : RationalSubdomain K B :=
  ⟨hB.out.maximalSpectrumComap φ ⁻¹' (U : Set _), U.isRationalDomain.preimage hB.out φ⟩

/-- Definitional carrier formula for `U.comap φ`. -/
theorem comap_def (U : RationalSubdomain K A) (φ : A →ₐ[K] B) :
    (U.comap φ).1 = hB.out.maximalSpectrumComap φ ⁻¹' U := (rfl)

/-- Set coercion of `U.comap φ` as the preimage under `maximalSpectrumComap φ`. -/
@[simp] theorem coe_comap (U : RationalSubdomain K A) (φ : A →ₐ[K] B) :
    (U.comap φ : Set _) = hB.out.maximalSpectrumComap φ ⁻¹' U := (rfl)

/-- Pointwise membership characterization of `U.comap φ`. -/
@[simp] theorem mem_comap (U : RationalSubdomain K A) (φ : A →ₐ[K] B) (x) :
    x ∈ U.comap φ ↔ hB.out.maximalSpectrumComap φ x ∈ U := Iff.rfl

/-- Contravariant pullback `comap · φ` is monotone in the rational subdomain. -/
theorem comap_mono {U V : RationalSubdomain K A} (h : U ≤ V) (φ : A →ₐ[K] B) :
    U.comap φ ≤ V.comap φ := Set.preimage_mono h

/-- Contravariant functoriality of `RationalSubdomain.comap` under composition. -/
@[simp] theorem comap_comp (U : RationalSubdomain K A) (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    U.comap (ψ.comp φ) = (U.comap φ).comap ψ := by
  ext x; simp [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]
end Preimage
section WithAffinoid
variable [IsUltrametricDist K] [CompleteSpace K] [Fact (IsAffinoidAlgebra K A)]
  {B : Type u} [CommRing B] [Algebra K B] [hB : Fact (IsAffinoidAlgebra K B)]
/-- Binary intersections of rational subdomains form rational subdomains. -/
noncomputable instance : SemilatticeInf (RationalSubdomain K A) where
  inf U V := ⟨(U : Set _) ∩ V, U.isRationalDomain.inter Fact.out V.isRationalDomain⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂

/-- Set coercion of the binary intersection `U ⊓ V` of rational subdomains. -/
@[simp] theorem coe_inf (U V : RationalSubdomain K A) :
    (↑(U ⊓ V) : Set (MaximalSpectrum A)) = (U : Set _) ∩ V := (rfl)

/-- Pointwise membership characterization of `U ⊓ V`. -/
@[simp] theorem mem_inf (U V : RationalSubdomain K A) (x) : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

/-- Canonical order embedding from `RationalSubdomain K A` into `AffinoidSubdomain K A`. -/
noncomputable def toAffinoidSubdomain : RationalSubdomain K A ↪o AffinoidSubdomain K A where
  toFun U := ⟨U.carrier, by
    have hA : IsAffinoidAlgebra K A := Fact.out; let _ := hA.residueNormedCommRing
    let _ := hA.residueNormedAlgebra; have := hA.isUltrametricDist_residueNormedCommRing
    have := hA.completeSpace_residueNormedCommRing
    obtain ⟨_, g, f, hsub⟩ := U.isRationalDomain.exists_isAffinoidSubdomainMap hA
    exact ⟨CommAlgCat.of K (RationalFraction g f), IsScalarTower.toAlgHom K A _, hsub⟩⟩
  inj' _ _ h := SetLike.coe_injective (congrArg AffinoidSubdomain.carrier h)
  map_rel_iff' := Iff.rfl

/-- Definitional carrier identity for `U.toAffinoidSubdomain`. -/
theorem toAffinoidSubdomain_def (U : RationalSubdomain K A) :
    U.toAffinoidSubdomain.1 = U.1 := (rfl)

/-- Set coercion of `U.toAffinoidSubdomain` equals `(U : Set (MaximalSpectrum A))`. -/
@[simp] theorem coe_toAffinoidSubdomain (U : RationalSubdomain K A) :
    (U.toAffinoidSubdomain : Set (MaximalSpectrum A)) = U := (rfl)

/-- Pointwise membership in `U.toAffinoidSubdomain` agrees with membership in `U`. -/
@[simp] theorem mem_toAffinoidSubdomain (U : RationalSubdomain K A) (x) :
    x ∈ U.toAffinoidSubdomain ↔ x ∈ U := Iff.rfl

/-- `toAffinoidSubdomain` preserves `⊤`. -/
@[simp] theorem toAffinoidSubdomain_top : (⊤ : RationalSubdomain K A).toAffinoidSubdomain = ⊤ :=
  SetLike.coe_injective <| by rw [coe_toAffinoidSubdomain, coe_top, AffinoidSubdomain.coe_top]

/-- `toAffinoidSubdomain` preserves `⊥`. -/
@[simp] theorem toAffinoidSubdomain_bot : (⊥ : RationalSubdomain K A).toAffinoidSubdomain = ⊥ :=
  SetLike.coe_injective <| by rw [coe_toAffinoidSubdomain, coe_bot, AffinoidSubdomain.coe_bot]

/-- `toAffinoidSubdomain` preserves binary intersections. -/
@[simp] theorem toAffinoidSubdomain_inf (U V : RationalSubdomain K A) :
    (U ⊓ V).toAffinoidSubdomain = U.toAffinoidSubdomain ⊓ V.toAffinoidSubdomain := by ext x; simp

/-- `toAffinoidSubdomain` sends `ofRational g f hf` to
`PaperLib.AffinoidSubdomain.rational g f hf`. -/
@[simp] theorem toAffinoidSubdomain_ofRational {m : ℕ} (g : A) (f : Fin m → A) (hf) :
    (ofRational g f hf : RationalSubdomain K A).toAffinoidSubdomain =
      PaperLib.AffinoidSubdomain.rational g f hf := by
  ext x; simp [mem_ofRational]

/-- `toAffinoidSubdomain` commutes with contravariant pullback `comap · φ`. -/
@[simp] theorem toAffinoidSubdomain_comap (U : RationalSubdomain K A) (φ : A →ₐ[K] B) :
    (U.comap φ).toAffinoidSubdomain = U.toAffinoidSubdomain.comap φ := by ext x; simp

/-- Pulling back a rational subdomain along `AlgHom.id K A` is the identity. -/
@[simp] theorem comap_id (U : RationalSubdomain K A) : U.comap (AlgHom.id K A) = U := by ext x; simp

/-- Transitivity of rational subdomains along $\mathrm{Sp}(\mathcal{O}(V)) \to \mathrm{Sp}(A)$. -/
noncomputable def mapSubdomain (V : RationalSubdomain K A)
    (W : RationalSubdomain K V.toAffinoidSubdomain.sections) : RationalSubdomain K A :=
  ⟨V.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap V.toAffinoidSubdomain.toSections ''
    (W : Set _), IsRationalDomain.image (Fact.out : IsAffinoidAlgebra K A)
      V.toAffinoidSubdomain.isAffinoidSubdomainMap V.isRationalDomain W.isRationalDomain⟩

/-- Definitional carrier formula for `V.mapSubdomain W`. -/
theorem mapSubdomain_def (V : RationalSubdomain K A) (W) : (V.mapSubdomain W).carrier =
    V.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
      V.toAffinoidSubdomain.toSections '' (W : Set _) := (rfl)

/-- Set coercion of `V.mapSubdomain W` as the spectral image of `W`. -/
@[simp] theorem coe_mapSubdomain (V : RationalSubdomain K A) (W) : (V.mapSubdomain W : Set _) =
    V.toAffinoidSubdomain.isAffinoidAlgebra.maximalSpectrumComap
      V.toAffinoidSubdomain.toSections '' (W : Set _) := (rfl)

/-- `toAffinoidSubdomain` commutes with `mapSubdomain`. -/
@[simp] theorem toAffinoidSubdomain_mapSubdomain (V : RationalSubdomain K A) (W) :
    (V.mapSubdomain W).toAffinoidSubdomain =
      V.toAffinoidSubdomain.mapSubdomain W.toAffinoidSubdomain := by ext x; rfl

/-- The rational affinoid $G$-topology on $\mathrm{Rat}(\mathrm{Sp}(A))$. -/
noncomputable def rationalGTopology : GTopology (setEmbedding (K := K) (A := A)) :=
  GTopology.finiteCovers _ (by simp) (fun U V ↦ by simp)

/-- Definitional unfolding of `rationalGTopology` via `GTopology.finiteCovers`. -/
theorem rationalGTopology_def : rationalGTopology (K := K) (A := A) =
    GTopology.finiteCovers _ (by simp) (fun U V ↦ by simp) := (rfl)

/-- Admissible covering characterization in `rationalGTopology`. -/
@[grind =] theorem rationalGTopology_covers_iff {U : RationalSubdomain K A} {S} :
    rationalGTopology.Covers U S ↔ (∀ V ∈ S, V ≤ U) ∧ ∃ R ⊆ S, R.Finite ∧
      ⋃₀ ((fun V : RationalSubdomain K A ↦ (V : Set (MaximalSpectrum A))) '' R) = (U : Set _) := by
  simp only [rationalGTopology, GTopology.finiteCovers_covers_iff, setEmbedding_apply]

/-- A finite family of rational subdomains covers `U` iff its union equals `U`. -/
theorem rationalGTopology_covers_iff_of_finite {U : RationalSubdomain K A} {S} (hS : S.Finite) :
    rationalGTopology.Covers U S ↔
      ⋃₀ ((fun V : RationalSubdomain K A ↦ (V : Set (MaximalSpectrum A))) '' S) = (U : Set _) := by
  simp only [rationalGTopology, GTopology.finiteCovers_covers_iff_of_finite _ _ _ hS,
    setEmbedding_apply]

/-- Contravariant pullback along `φ` preserves admissible covers in `rationalGTopology`. -/
theorem covers_comap {U : RationalSubdomain K A} {S : Set (RationalSubdomain K A)}
    (h : rationalGTopology.Covers U S) (φ : A →ₐ[K] B) :
    rationalGTopology.Covers (U.comap φ) ((fun V ↦ V.comap φ) '' S) := by
  rw [rationalGTopology_covers_iff] at h ⊢; obtain ⟨hSU, R, hRS, hfin, hR⟩ := h
  refine ⟨by rintro _ ⟨V, hV, rfl⟩; exact comap_mono (hSU V hV) φ,
    (fun V ↦ V.comap φ) '' R, Set.image_mono hRS, hfin.image _, ?_⟩
  simpa only [Set.image_image, coe_comap, Set.sUnion_image, Set.biUnion_image,
    Set.preimage_iUnion] using congrArg (hB.out.maximalSpectrumComap φ ⁻¹' ·) hR

/-- The rational coordinate presheaf $\mathcal{O}_{\mathrm{rat}}$ of commutative $K$-algebras. -/
@[expose] noncomputable def presheaf : (RationalSubdomain K A)ᵒᵖ ⥤ CommAlgCat.{u} K :=
  toAffinoidSubdomain.monotone.functor.op ⋙ AffinoidSubdomain.presheaf

/-- Definitional unfolding of `RationalSubdomain.presheaf`. -/
theorem presheaf_def : presheaf (K := K) (A := A) =
    toAffinoidSubdomain.monotone.functor.op ⋙ AffinoidSubdomain.presheaf := (rfl)

/-- Object values of `RationalSubdomain.presheaf` are subdomain coordinate algebras. -/
@[simp] theorem presheaf_obj (U : RationalSubdomain K A) :
    presheaf.obj (op U) = U.toAffinoidSubdomain.sections := (rfl)

/-- Restriction morphisms of `RationalSubdomain.presheaf` are `AffinoidSubdomain.restrict`. -/
@[simp] theorem presheaf_map_hom {U V : RationalSubdomain K A} (h : U ≤ V) :
    (presheaf.map (homOfLE h).op).hom =
      AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone h) := (rfl)

/-- The underlying commutative-ring coordinate presheaf on `RationalSubdomain K A`. -/
@[expose] noncomputable def ringPresheaf : (RationalSubdomain K A)ᵒᵖ ⥤ CommRingCat.{u} :=
  presheaf (K := K) (A := A) ⋙ forget₂ (CommAlgCat.{u} K) CommRingCat.{u}

/-- Definitional unfolding of `RationalSubdomain.ringPresheaf`. -/
theorem ringPresheaf_def : ringPresheaf (K := K) (A := A) = presheaf ⋙ forget₂ _ _ := (rfl)

/-- Object values of `RationalSubdomain.ringPresheaf` are subdomain coordinate rings. -/
@[simp] theorem ringPresheaf_obj (U : RationalSubdomain K A) :
    ringPresheaf.obj (op U) = .of U.toAffinoidSubdomain.sections := rfl

/-- Restriction morphisms of `RationalSubdomain.ringPresheaf` as ring homomorphisms. -/
@[simp] theorem ringPresheaf_map {U V : RationalSubdomain K A} (h : U ≤ V) :
    ringPresheaf.map (homOfLE h).op =
      CommRingCat.ofHom (AffinoidSubdomain.restrict (toAffinoidSubdomain.monotone h)).toRingHom :=
  rfl

/-- Canonical $K$-algebra isomorphism $\mathcal{O}_{\mathrm{rat}}(\top) \simeq_K A$. -/
noncomputable def globalSectionsAlgEquiv :
    ((presheaf (K := K) (A := A)).obj (op ⊤) : Type u) ≃ₐ[K] A :=
  ((⊤ : RationalSubdomain K A).toAffinoidSubdomain).sectionsAlgEquiv
    (by simpa using IsAffinoidSubdomainMap.id (Fact.out : IsAffinoidAlgebra K A))

/-- Definitional unfolding of `RationalSubdomain.globalSectionsAlgEquiv`. -/
theorem globalSectionsAlgEquiv_def : globalSectionsAlgEquiv (K := K) (A := A) =
    ((⊤ : RationalSubdomain K A).toAffinoidSubdomain).sectionsAlgEquiv (φ := AlgHom.id K A)
      (by simpa using IsAffinoidSubdomainMap.id (Fact.out : IsAffinoidAlgebra K A)) := (rfl)

/-- `globalSectionsAlgEquiv` sends the canonical global section of `a` back to `a`. -/
@[simp] theorem globalSectionsAlgEquiv_toSections (a : A) : globalSectionsAlgEquiv (K := K) (A := A)
    ((⊤ : RationalSubdomain K A).toAffinoidSubdomain.toSections a) = a :=
  AffinoidSubdomain.sectionsAlgEquiv_toSections _ _ a

/-- Inverse of `globalSectionsAlgEquiv` is the global augmentation `toSections`. -/
@[simp] theorem globalSectionsAlgEquiv_symm_apply (a : A) : (globalSectionsAlgEquiv (K := K)
    (A := A)).symm a = (⊤ : RationalSubdomain K A).toAffinoidSubdomain.toSections a :=
  AffinoidSubdomain.sectionsAlgEquiv_symm_apply _ _ a
end WithAffinoid
section TateWitness
variable [IsUltrametricDist K] [CompleteSpace K]
local instance instFactIsAffinoidAlgebraTateRationalSite {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate

/-- On $K\langle X_0 \rangle$, for any $c \in K$, $R(c^{-1} X_0 / 1)$ strictly exceeds `⊥`. -/
theorem bot_lt_ofRational_tate_scaledX (c : K) :
    (⊥ : RationalSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) <
      ofRational 1 (fun _ : Fin 1 ↦ algebraMap K _ c⁻¹ * ⟨X 0, isRestricted_X _ 0⟩)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one) := by
  rw [← toAffinoidSubdomain.lt_iff_lt, toAffinoidSubdomain_bot, toAffinoidSubdomain_ofRational]
  convert PaperLib.AffinoidSubdomain.bot_lt_laurentLe_tate_scaledX (K := K) c using 1; ext; simp

/-- On $K\langle X_0 \rangle$, for $0 < \|c\| < 1$, $R(c^{-1} X_0 / 1)$ is strictly below `⊤`. -/
theorem ofRational_tate_scaledX_lt_top {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    (ofRational 1 (fun _ : Fin 1 ↦ algebraMap K _ c⁻¹ * ⟨X 0, isRestricted_X _ 0⟩)
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one) :
      RationalSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) < ⊤ := by
  rw [← toAffinoidSubdomain.lt_iff_lt, toAffinoidSubdomain_top, toAffinoidSubdomain_ofRational]
  convert PaperLib.AffinoidSubdomain.laurentLe_tate_scaledX_lt_top hc₀ hc₁ using 1; ext; simp
end TateWitness
end RationalSubdomain
end RationalSite
end TauCeti
namespace AlgHom
open TauCeti
universe u
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [hA : Fact (IsAffinoidAlgebra K A)]
  [hB : Fact (IsAffinoidAlgebra K B)] [hC : Fact (IsAffinoidAlgebra K C)]
/-- Continuous map of rational affinoid sites induced by $\varphi : A \to B$. -/
noncomputable def rationalAffinoidMap (φ : A →ₐ[K] B) :
    (RationalSubdomain.rationalGTopology (K := K) (A := B)).ContinuousMap
      (RationalSubdomain.rationalGTopology (K := K) (A := A)) :=
  ⟨hB.out.maximalSpectrumComap φ, fun U ↦ U.comap φ, fun _ ↦ by simp,
    fun h ↦ RationalSubdomain.covers_comap h φ⟩

/-- Underlying map of `φ.rationalAffinoidMap` is `maximalSpectrumComap φ`. -/
theorem rationalAffinoidMap_def (φ : A →ₐ[K] B) :
    ⇑φ.rationalAffinoidMap = hB.out.maximalSpectrumComap φ := (rfl)

/-- Evaluation of `φ.rationalAffinoidMap` at a maximal ideal `x`. -/
@[simp, grind =] theorem rationalAffinoidMap_apply (φ : A →ₐ[K] B) (x) :
    φ.rationalAffinoidMap x = hB.out.maximalSpectrumComap φ x := (rfl)

/-- Preimage action of `φ.rationalAffinoidMap` on a rational subdomain `U`. -/
@[simp] theorem rationalAffinoidMap_comap (φ : A →ₐ[K] B) (U) :
    φ.rationalAffinoidMap.comap U = U.comap φ := (rfl)

/-- `AlgHom.id K A` induces the identity continuous map on `rationalGTopology`. -/
@[simp] theorem rationalAffinoidMap_id : (AlgHom.id K A).rationalAffinoidMap = .id _ := by ext; simp

/-- Contravariant functoriality of `AlgHom.rationalAffinoidMap` under composition. -/
@[simp] theorem rationalAffinoidMap_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (ψ.comp φ).rationalAffinoidMap = φ.rationalAffinoidMap.comp ψ.rationalAffinoidMap := by
  ext x; simp [IsAffinoidAlgebra.maximalSpectrumComap_comp hB.out hC.out]
end AlgHom
namespace TauCeti.IsAffinoidAlgebra
universe u
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]
/-- **Ultrametric Bézout uniform lower bound** on an affinoid $K$-algebra $A$. -/
theorem exists_norm_lt_pointNorm_of_span_eq_top (hA : IsAffinoidAlgebra K A) {n : ℕ}
    (g : Fin n → A) (hg : Ideal.span (Set.range g) = ⊤) : ∃ c : K, 0 < ‖c‖ ∧ ‖c‖ < 1 ∧
      ∀ x : MaximalSpectrum A, ∃ i : Fin n, ‖c‖ < pointNorm K x (g i) := by classical
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hg ▸ Submodule.mem_top : (1 : A) ∈ _)
  let M : ℝ := 1 + ∑ i : Fin n, supSeminorm K (a i)
  have hnn (j : Fin n) : 0 ≤ supSeminorm K (a j) := supSeminorm_nonneg (a j)
  have hM_ge : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hnn j)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  obtain ⟨w, hw0, hw1⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hM_pos) hw1
  have hk_ne : k ≠ 0 := fun h ↦ (inv_le_one_of_one_le₀ hM_ge).not_gt (by simpa [h] using hk)
  refine ⟨w ^ k, by rw [norm_pow]; exact pow_pos hw0 k,
    by rw [norm_pow]; exact pow_lt_one₀ hw0.le hw1 hk_ne, fun x ↦ ?_⟩; by_contra! hle
  have hterm (i : Fin n) : pointNorm K x (a i * g i) < 1 := by
    have hai : supSeminorm K (a i) < M := by
      have := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i); linarith
    rw [hA.pointNorm_mul]; exact (mul_le_mul (hA.pointNorm_le_supSeminorm x _)
      ((hle i).trans ((norm_pow w k).trans_lt hk).le) (pointNorm_nonneg _) (hnn i)).trans_lt
      ((mul_inv_lt_iff₀ hM_pos).mpr (by simpa using hai))
  have hsum_lt (s : Finset (Fin n)) : pointNorm K x (∑ i ∈ s, a i * g i) < 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih => rw [Finset.sum_insert his]; exact
        (hA.pointNorm_add_le x _ _).trans_lt (max_lt (hterm i) ih)
  exact lt_irrefl 1 (by simpa [ha] using hsum_lt Finset.univ)

/-- **Huber–BGR standard rational product refinement** of any finite rational cover. -/
theorem exists_span_eq_top_forall_rationalDomain_subset (hA : IsAffinoidAlgebra K A)
    {m : ℕ} (r : Fin m → ℕ) (g : Fin m → A) (f : ∀ k : Fin m, Fin (r k) → A)
    (hspan : ∀ k : Fin m, Ideal.span (insert (g k) (Set.range (f k))) = ⊤)
    (hcov : (⋃ k : Fin m, rationalDomain K (g k) (f k)) = Set.univ) :
    ∃ (N : ℕ) (S : Fin N → A), Ideal.span (Set.range S) = ⊤ ∧
      ∀ i : Fin N, ∃ k : Fin m, rationalDomain K (S i) S ⊆ rationalDomain K (g k) (f k) := by
  classical
  let h (k : Fin m) : Fin (r k + 1) → A := Fin.cons (g k) (f k)
  let e := Fintype.equivFin {σ : ∀ k : Fin m, Fin (r k + 1) // ∃ k : Fin m, σ k = 0}
  let S : Fin (Fintype.card _) → A := fun i ↦ ∏ k : Fin m, h k ((e.symm i).1 k)
  have hp_s (x : MaximalSpectrum A) (φ : Fin m → A) (t : Finset (Fin m)) :
      pointNorm K x (∏ k ∈ t, φ k) = ∏ k ∈ t, pointNorm K x (φ k) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert k t hkt ih => rw [Finset.prod_insert hkt, Finset.prod_insert hkt, hA.pointNorm_mul, ih]
  have hp (x : MaximalSpectrum A) (φ : Fin m → A) := hp_s x φ Finset.univ
  refine ⟨_, S, ?_, fun i ↦ ?_⟩
  · rw [← hA.iUnion_rationalDomain_self_eq_univ_iff, Set.eq_univ_iff_forall]; intro x
    rw [mem_iUnion_rationalDomain_self]
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    choose idx hidx using fun k : Fin m ↦ (mem_iUnion_rationalDomain_self (h k) x).mp
      (Set.eq_univ_iff_forall.mp ((hA.iUnion_rationalDomain_self_eq_univ_iff (h k)).mpr
        (by simpa [h] using hspan k)) x)
    refine ⟨e ⟨Function.update idx l 0, l, by simp⟩, ?_⟩
    dsimp only [S]; rw [Equiv.symm_apply_apply, hp, Finset.prod_ne_zero_iff]
    intro k _; rcases eq_or_ne k l with rfl | hkl <;>
      [simpa [h] using (mem_rationalDomain.mp hl).1; simpa [hkl] using hidx k]
  · obtain ⟨⟨σ, ⟨k₀, hk₀⟩⟩, rfl⟩ := e.surjective i; refine ⟨k₀, fun x hx ↦ ?_⟩
    obtain ⟨hx0, hxle⟩ := mem_rationalDomain.mp hx
    have hSi : S (e ⟨σ, ⟨k₀, hk₀⟩⟩) = ∏ k, h k (σ k) := by simp [S]
    rw [hSi, hp, Finset.prod_ne_zero_iff] at hx0
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    rcases eq_or_ne l k₀ with rfl | hlk₀
    · exact hl
    · refine mem_rationalDomain.mpr
        ⟨by simpa [h, hk₀] using hx0 k₀ (Finset.mem_univ k₀), fun j ↦ ?_⟩
      let σ₁ := Function.update σ l 0; let σ₂ := Function.update σ₁ k₀ j.succ
      have hupd (τ : ∀ k, Fin (r k + 1)) (a : Fin m) (v : Fin (r a + 1)) :
          ∏ k, pointNorm K x (h k (Function.update τ a v k)) =
            pointNorm K x (h a v) * ∏ k ∈ Finset.univ.erase a, pointNorm K x (h k (τ k)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
        refine congrArg (_ * ·) (Finset.prod_congr rfl fun k hk ↦ ?_)
        simp [(Finset.mem_erase.mp hk).1]
      have hle₁ : ∏ k, pointNorm K x (h k (σ k)) ≤ ∏ k, pointNorm K x (h k (σ₁ k)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), hupd σ l 0]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ ↦ pointNorm_nonneg _)
        simpa [h] using Fin.cases le_rfl (mem_rationalDomain.mp hl).2 (σ l)
      have hpos₁ (k : Fin m) : 0 < pointNorm K x (h k (σ₁ k)) := by
        rcases eq_or_ne k l with rfl | hkl
        · simpa [σ₁, h] using (pointNorm_nonneg _).lt_of_ne' (mem_rationalDomain.mp hl).1
        · simpa [σ₁, hkl] using (pointNorm_nonneg _).lt_of_ne' (hx0 k (Finset.mem_univ k))
      have hle₂ : ∏ k, pointNorm K x (h k (σ₂ k)) ≤ ∏ k, pointNorm K x (h k (σ₁ k)) := by
        refine le_trans ?_ hle₁; simpa [S, hSi, hp] using hxle (e ⟨σ₂, l, by simp [σ₂, σ₁, hlk₀]⟩)
      rw [hupd σ₁ k₀ j.succ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)] at hle₂
      simpa [σ₁, hlk₀.symm, hk₀, h] using le_of_mul_le_mul_right hle₂
        (Finset.prod_pos fun k _ ↦ hpos₁ k)
end TauCeti.IsAffinoidAlgebra
namespace TauCeti.AffinoidSubdomain
open PaperLib.AffinoidSubdomain
universe u w
private theorem exists_fin_greatest_of_total : ∀ {n : ℕ}, 0 < n → ∀ (r : Fin n → Fin n → Prop),
    (∀ i, r i i) → (∀ i j k, r i j → r j k → r i k) → (∀ i j, r i j ∨ r j i) →
      ∃ i₀ : Fin n, ∀ j : Fin n, r j i₀
  | 1, _, _, hrefl, _, _ => ⟨0, Fin.forall_fin_one.mpr (hrefl 0)⟩
  | m + 2, _, r, hrefl, htrans, htotal =>
    let ⟨i₁, hi₁⟩ := exists_fin_greatest_of_total (Nat.succ_pos m) (r ·.castSucc ·.castSucc)
      (fun a ↦ hrefl a.castSucc) (fun a b c ↦ htrans a.castSucc b.castSucc c.castSucc)
      (fun a b ↦ htotal a.castSucc b.castSucc)
    (htotal (Fin.last (m + 1)) i₁.castSucc).elim (⟨i₁.castSucc, Fin.lastCases · hi₁⟩)
      fun hlast ↦ ⟨Fin.last (m + 1), Fin.lastCases (hrefl _) fun a ↦ htrans _ _ _ (hi₁ a) hlast⟩
section SheafPipeline
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
section GeneralPresheaf
variable {P : (AffinoidSubdomain K A)ᵒᵖ ⥤ Type w} (h0 : Nonempty (P.obj (op ⊥)))
  (hsep : ∀ V S, weakGTopology.Covers V S → Presieve.IsSeparatedFor P (GTopology.coverPresieve V S))
  (hlaurent : ∀ (V : AffinoidSubdomain K A) (f : V.sections),
    Presieve.IsSheafFor P (GTopology.coverPresieve V {relLaurentLe V f, relLaurentGe V f}))
include h0 hsep in private theorem isSheafFor_bot_of_separated {V : AffinoidSubdomain K A}
    (hV : V = ⊥) {R : Set (AffinoidSubdomain K A)} (hRV : ∀ U ∈ R, U ≤ V) :
    Presieve.IsSheafFor P (GTopology.coverPresieve V R) := by
  subst hV; obtain ⟨x₀⟩ := h0; have huniq (y : P.obj (op ⊥)) : y = x₀ :=
    (PaperLib.GTopology.isSeparatedFor_coverPresieve_iff P
      (fun _ (h : _ ∈ (∅ : Set _)) ↦ False.elim h)).mp
      (hsep ⊥ ∅ (weakGTopology_covers_empty_iff.mpr rfl)) y x₀ (fun _ h ↦ False.elim h)
  rw [PaperLib.GTopology.isSheafFor_coverPresieve_iff P hRV]; exact fun _ _ ↦ ⟨x₀, fun U hU ↦ by
    obtain rfl : U = ⊥ := le_bot_iff.mp (hRV U hU); exact (huniq _).trans (huniq _).symm,
    fun y _ ↦ huniq y⟩

include hsep in private theorem isSheafFor_of_refinement {V : AffinoidSubdomain K A} {R S}
    (hR_sub : ∀ U ∈ R, U ≤ V) (hS_cov : weakGTopology.Covers V S)
    (hS_sheaf : Presieve.IsSheafFor P (GTopology.coverPresieve V S))
    (href : ∀ W ∈ S, ∃ U ∈ R, W ≤ U) : Presieve.IsSheafFor P (GTopology.coverPresieve V R) := by
  rw [Presieve.isSheafFor_iff_generate]
  have hle : (Sieve.generate (GTopology.coverPresieve V S) : Presieve V) ≤
      Sieve.generate (GTopology.coverPresieve V R) := fun Z f ⟨W, g, h, hW, _⟩ ↦ by
    obtain ⟨U, hU, hWU⟩ := href W ((GTopology.coverPresieve_apply S h).mp hW)
    exact ⟨U, g ≫ homOfLE hWU, homOfLE (hR_sub U hU),
      (GTopology.coverPresieve_apply R _).mpr hU, Subsingleton.elim _ _⟩
  refine Presieve.isSheafFor_subsieve_aux P hle
    ((Presieve.isSheafFor_iff_generate _).mp hS_sheaf) fun Y f _ ↦ ?_
  have hleY : GTopology.coverPresieve Y ((fun W ↦ W ⊓ Y) '' S) ≤
      ((Sieve.generate (GTopology.coverPresieve V S)).pullback f : Presieve Y) := fun Z g hg ↦ by
    obtain ⟨W, hW, hZ⟩ := (GTopology.coverPresieve_apply _ g).mp hg
    exact ⟨W, homOfLE (hZ.ge.trans inf_le_left), homOfLE (weakGTopology.subset hS_cov W hW),
      (GTopology.coverPresieve_apply S _).mpr hW, Subsingleton.elim _ _⟩
  exact fun x t₁ t₂ ht₁ ht₂ ↦ hsep Y _ (weakGTopology.restriction hS_cov Y (leOfHom f))
    (x.restrict hleY) t₁ t₂ (Presieve.isAmalgamation_restrict hleY x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hleY x t₂ ht₂)

include hsep in private theorem isSheafFor_of_intermediate_cover {V : AffinoidSubdomain K A} {R S}
    (hR_cov : weakGTopology.Covers V R) (hS_cov : weakGTopology.Covers V S)
    (hS_sheaf : Presieve.IsSheafFor P (GTopology.coverPresieve V S))
    (hW_sheaf : ∀ W ∈ S, Presieve.IsSheafFor P (GTopology.coverPresieve W ((fun U ↦ U ⊓ W) '' R))) :
    Presieve.IsSheafFor P (GTopology.coverPresieve V R) := by
  have hRV := weakGTopology.subset hR_cov; have hSV := weakGTopology.subset hS_cov
  have hsub {T : Set (AffinoidSubdomain K A)} {Y : AffinoidSubdomain K A} :
      ∀ Z ∈ (fun U ↦ U ⊓ Y) '' T, Z ≤ Y := by rintro _ ⟨_, -, rfl⟩; exact inf_le_right
  rw [PaperLib.GTopology.isSheafFor_coverPresieve_iff P hRV]; intro s hs
  refine existsUnique_of_exists_of_unique ?_ fun y₁ y₂ hy₁ hy₂ ↦
    (PaperLib.GTopology.isSeparatedFor_coverPresieve_iff P hRV).mp (hsep V R hR_cov) y₁ y₂
      fun U hU ↦ (hy₁ U hU).trans (hy₂ U hU).symm
  have hglueW (W : AffinoidSubdomain K A) (hW : W ∈ S) : ∃ t : P.obj (op W), ∀ U (hU : U ∈ R),
      P.map (homOfLE (inf_le_right : U ⊓ W ≤ W)).op t =
        P.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op (s U hU) := by
    let sW : ∀ Z ∈ (fun U ↦ U ⊓ W) '' R, P.obj (op Z) := fun Z hZ ↦
      P.map (homOfLE (hZ.choose_spec.2.ge.trans inf_le_left)).op (s hZ.choose hZ.choose_spec.1)
    obtain ⟨t, ht, -⟩ :=
      (PaperLib.GTopology.isSheafFor_coverPresieve_iff P hsub).mp (hW_sheaf W hW) sW
      (fun Z₁ h₁ Z₂ h₂ ↦ by
        have hle : Z₁ ⊓ Z₂ ≤ h₁.choose ⊓ h₂.choose :=
          le_inf (inf_le_left.trans (h₁.choose_spec.2.ge.trans inf_le_left))
            (inf_le_right.trans (h₂.choose_spec.2.ge.trans inf_le_left))
        dsimp only [sW]; rw [map_homOfLE_comp, map_homOfLE_comp, ← map_homOfLE_comp hle inf_le_left,
          ← map_homOfLE_comp hle inf_le_right, hs _ h₁.choose_spec.1 _ h₂.choose_spec.1])
    refine ⟨t, fun U hU ↦ ?_⟩; have hm : U ⊓ W ∈ (fun U' ↦ U' ⊓ W) '' R := ⟨U, hU, rfl⟩
    have hle : U ⊓ W ≤ hm.choose ⊓ U := le_inf (hm.choose_spec.2.ge.trans inf_le_left) inf_le_left
    simpa only [sW, ← map_homOfLE_comp hle inf_le_left, hs _ hm.choose_spec.1 U hU,
      map_homOfLE_comp] using ht (U ⊓ W) hm
  choose t ht using hglueW
  obtain ⟨x, hx, -⟩ := (PaperLib.GTopology.isSheafFor_coverPresieve_iff P hSV).mp hS_sheaf t
    (fun W₁ h₁ W₂ h₂ ↦ by
      refine (PaperLib.GTopology.isSeparatedFor_coverPresieve_iff P hsub).mp (hsep (W₁ ⊓ W₂) _
        (weakGTopology.restriction hR_cov _ (inf_le_left.trans (hSV W₁ h₁)))) _ _ ?_
      rintro _ ⟨U, hU, rfl⟩; rw [map_homOfLE_comp, map_homOfLE_comp,
        ← map_homOfLE_comp (inf_le_inf_left U inf_le_left : U ⊓ (W₁ ⊓ W₂) ≤ U ⊓ W₁) inf_le_right,
        ← map_homOfLE_comp (inf_le_inf_left U inf_le_right : U ⊓ (W₁ ⊓ W₂) ≤ U ⊓ W₂) inf_le_right,
        ht W₁ h₁ U hU, ht W₂ h₂ U hU, map_homOfLE_comp, map_homOfLE_comp])
  refine ⟨x, fun U hU ↦ (PaperLib.GTopology.isSeparatedFor_coverPresieve_iff P hsub).mp
    (hsep U _ (weakGTopology.restriction hS_cov U (hRV U hU))) _ _ ?_⟩
  rintro _ ⟨W, hW, rfl⟩; rw [map_homOfLE_comp, ← map_homOfLE_comp (inf_le_left : W ⊓ U ≤ W)
    (hSV W hW), hx W hW, ← map_homOfLE_comp (le_inf inf_le_right inf_le_left : W ⊓ U ≤ U ⊓ W)
    inf_le_right, ht W hW U hU, map_homOfLE_comp]

include hsep hlaurent in
/-- **Multi-generator Laurent sheaf gluing for general type-valued presheaves.** -/
theorem isSheafFor_relLaurentSign_of_laurentPair {n : ℕ} (V : AffinoidSubdomain K A)
    (f : Fin n → V.sections) : Presieve.IsSheafFor P
      (GTopology.coverPresieve V (Set.range fun ε : Fin n → Bool ↦ V.relLaurentSign f ε)) := by
  induction n generalizing V with
  | zero =>
    rw [(by ext; simp [relLaurentSign_def, laurentSign] :
      (Set.range fun ε : Fin 0 → _ ↦ V.relLaurentSign f ε) = {V}),
      PaperLib.GTopology.isSheafFor_coverPresieve_iff P
        (fun _ hW ↦ (Set.mem_singleton_iff.mp hW).le)]
    refine fun s _ ↦ ⟨s V (Set.mem_singleton V), fun W hW ↦ ?_, fun y hy ↦ by simpa using hy V rfl⟩
    obtain rfl : W = V := Set.mem_singleton_iff.mp hW; simp
  | succ n ih =>
    have hstep (W : AffinoidSubdomain K A) (hWV : W ≤ V) (b : Bool)
        (heq : ∀ ε', W.relLaurentSign (fun i ↦ restrict hWV (f i.succ)) ε' =
          V.relLaurentSign f (Fin.cons b ε')) : Presieve.IsSheafFor P (GTopology.coverPresieve W
            ((fun U ↦ U ⊓ W) '' Set.range fun ε : Fin (n + 1) → Bool ↦ V.relLaurentSign f ε)) :=
      isSheafFor_of_refinement hsep (by rintro _ ⟨_, -, rfl⟩; exact inf_le_right)
        (weakGTopology_covers_relLaurentSign W (fun i ↦ restrict hWV (f i.succ)))
        (ih W (fun i ↦ restrict hWV (f i.succ))) (by rintro _ ⟨ε', rfl⟩; exact
          ⟨_, ⟨_, ⟨Fin.cons b ε', rfl⟩, rfl⟩, le_inf (heq ε').le (relLaurentSign_le W _ ε')⟩)
    refine isSheafFor_of_intermediate_cover hsep (weakGTopology_covers_relLaurentSign V f)
      (weakGTopology_covers_relLaurentPair V (f 0)) (hlaurent V (f 0)) fun W hW ↦ ?_
    rcases Set.mem_insert_iff.mp hW with rfl | hW'
    · exact hstep _ (relLaurentLe_le V (f 0)) true (relLaurentLe_relLaurentSign V f)
    · exact Set.mem_singleton_iff.mp hW' ▸ hstep _ (relLaurentGe_le V _) false
        (relLaurentGe_relLaurentSign V f)

include hsep hlaurent in
/-- Global specialization of `isSheafFor_relLaurentSign_of_laurentPair` over `⊤`. -/
theorem isSheafFor_laurentSign_of_laurentPair {n : ℕ} (f : Fin n → A) :
    Presieve.IsSheafFor P (GTopology.coverPresieve ⊤ (Set.range (laurentSign f))) := by
  simpa only [top_relLaurentSign_toSections] using isSheafFor_relLaurentSign_of_laurentPair
    hsep hlaurent ⊤ ((⊤ : AffinoidSubdomain K A).toSections ∘ f)

/-- Global pairwise-ratio Laurent refinement for unit tuples in $A$. -/
theorem exists_laurentSign_ratio_le_rational {n : ℕ} (hn : 0 < n) (g : Fin n → A)
    (hu : ∀ i : Fin n, IsUnit (g i)) (hg : Ideal.span (Set.range g) = ⊤)
    (ε : Fin (n * n) → Bool) : ∃ i₀ : Fin n, (laurentSign (fun k : Fin (n * n) ↦
        g (finProdFinEquiv.symm k).1 * ↑(hu (finProdFinEquiv.symm k).2).unit⁻¹) ε :
        AffinoidSubdomain K A) ≤
      rational (g i₀) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i₀)]) := by
  let ratios : Fin (n * n) → A :=
    fun k ↦ g (finProdFinEquiv.symm k).1 * ↑(hu (finProdFinEquiv.symm k).2).unit⁻¹
  let W : AffinoidSubdomain K A := laurentSign ratios ε
  have hu_pos (y : MaximalSpectrum A) (i : Fin n) : 0 < pointNorm K y (g i) :=
    (pointNorm_nonneg _).lt_of_ne' (hA.out.isUnit_iff_forall_pointNorm_ne_zero.mp (hu i) y)
  have hcancel (y : MaximalSpectrum A) (p q : Fin n) :
      pointNorm K y (g p) * pointNorm K y (↑(hu q).unit⁻¹ : A) * pointNorm K y (g q) =
        pointNorm K y (g p) := by
    rw [mul_assoc, ← hA.out.pointNorm_mul, IsUnit.val_inv_mul (hu q), pointNorm_one, mul_one]
  have htot (p q : Fin n) : (∀ y ∈ W, pointNorm K y (g p) ≤ pointNorm K y (g q)) ∨
      (∀ y ∈ W, pointNorm K y (g q) ≤ pointNorm K y (g p)) := by
    cases hε : ε (finProdFinEquiv (p, q)) <;> [right; left] <;> intro y hy <;>
      have hk := mem_laurentSign.mp hy (finProdFinEquiv (p, q)) <;>
      simp only [hε, ratios, Equiv.symm_apply_apply, hA.out.pointNorm_mul] at hk <;>
      simpa only [one_mul, hcancel] using mul_le_mul_of_nonneg_right hk (hu_pos y q).le
  obtain ⟨i₀, hi₀⟩ := exists_fin_greatest_of_total hn _ (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ h1 h2 y hy ↦ (h1 y hy).trans (h2 y hy)) htot
  exact ⟨i₀, fun y hy ↦ mem_rational.mpr ⟨(hu_pos y i₀).ne', fun j ↦ hi₀ j y hy⟩⟩

/-- **Pairwise-ratio Laurent refinement for unit-generated standard rational covers.** -/
theorem exists_relLaurentSign_ratio_le_relRational (V : AffinoidSubdomain K A) {n : ℕ}
    (hn : 0 < n) (g : Fin n → V.sections) (hu : ∀ i : Fin n, IsUnit (g i))
    (hg : Ideal.span (Set.range g) = ⊤) (ε : Fin (n * n) → Bool) :
    ∃ i₀ : Fin n, V.relLaurentSign (fun k : Fin (n * n) ↦
        g (finProdFinEquiv.symm k).1 * ↑(hu (finProdFinEquiv.symm k).2).unit⁻¹) ε ≤
      V.relRational (g i₀) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i₀)]) :=
  (exists_laurentSign_ratio_le_rational (K := K) hn g hu hg ε).imp fun _ ↦ mapSubdomain_mono V

include h0 hsep hlaurent in
/-- **Unit-generated standard rational gluing for general type-valued presheaves.** -/
theorem isSheafFor_relRationalSelf_of_isUnit_of_laurentPair (V : AffinoidSubdomain K A) {n : ℕ}
    (g : Fin n → V.sections) (hu : ∀ i : Fin n, IsUnit (g i)) (hg : Ideal.span (Set.range g) = ⊤) :
    Presieve.IsSheafFor P (GTopology.coverPresieve V (Set.range fun i : Fin n ↦
      V.relRational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmem : (1 : V.sections) ∈ Ideal.span (Set.range g) := hg ▸ Submodule.mem_top
    rw [Matrix.range_empty, Ideal.span_empty, Ideal.mem_bot] at hmem
    have : Subsingleton V.sections := subsingleton_of_zero_eq_one hmem.symm
    refine isSheafFor_bot_of_separated h0 hsep (SetLike.coe_injective <| by
      rw [← V.isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out, coe_bot,
        Set.eq_empty_iff_forall_notMem]; rintro _ ⟨y, -⟩
      exact y.isMaximal.ne_top (Subsingleton.elim _ _)) (by rintro _ ⟨i, -⟩; exact Fin.elim0 i)
  · refine isSheafFor_of_refinement hsep (by rintro _ ⟨i, rfl⟩; exact relRational_le V (g i) g _)
      (weakGTopology_covers_relLaurentSign V _)
      (isSheafFor_relLaurentSign_of_laurentPair hsep hlaurent V _) fun _ ⟨ε, hε⟩ ↦ hε ▸
        (exists_relLaurentSign_ratio_le_relRational V hn g hu hg ε).elim
          fun i₀ hi₀ ↦ ⟨_, ⟨i₀, rfl⟩, hi₀⟩

include h0 hsep hlaurent in
/-- **Standard rational cover gluing for general type-valued presheaves (relative form).** -/
theorem isSheafFor_relRationalSelf_of_laurentPair (V : AffinoidSubdomain K A) {n : ℕ}
    (g : Fin n → V.sections) (hg : Ideal.span (Set.range g) = ⊤) :
    Presieve.IsSheafFor P (GTopology.coverPresieve V (Set.range fun i : Fin n ↦
      V.relRational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]))) := by classical
  obtain ⟨c, hc0, _, hc_lt⟩ := V.isAffinoidAlgebra.exists_norm_lt_pointNorm_of_span_eq_top g hg
  let sc : Fin n → V.sections := fun i ↦ algebraMap K V.sections c⁻¹ * g i
  refine isSheafFor_of_intermediate_cover hsep (weakGTopology_covers_relRationalSelf V g hg)
    (weakGTopology_covers_relLaurentSign V sc)
    (isSheafFor_relLaurentSign_of_laurentPair hsep hlaurent V sc) ?_
  rintro _ ⟨ε, rfl⟩; let W := V.relLaurentSign sc ε; have hWV : W ≤ V := relLaurentSign_le V sc ε
  have hnormW (w : MaximalSpectrum W.sections) (i : Fin n) :
      if ε i then pointNorm K w (restrict hWV (g i)) ≤ ‖c‖
      else ‖c‖ ≤ pointNorm K w (restrict hWV (g i)) := by
    obtain ⟨y, hy, hyw⟩ := mem_relLaurentSign_iff.mp
      (W.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨w, rfl⟩)
    have hwy : W.isAffinoidAlgebra.maximalSpectrumComap (restrict hWV) w = y :=
      V.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out
        ((maximalSpectrumComap_restrict_apply hWV w).trans hyw.symm)
    have hi := hy i; rw [← hwy, IsAffinoidAlgebra.pointNorm_maximalSpectrumComap] at hi
    simp only [sc, map_mul, W.isAffinoidAlgebra.pointNorm_mul, AlgHom.commutes,
      pointNorm_algebraMap, norm_inv] at hi
    cases hεi : ε i <;> simp only [hεi, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
      [simpa using (le_inv_mul_iff₀ hc0).mp hi; simpa using (inv_mul_le_iff₀ hc0).mp hi]
  by_cases hall : ∀ i : Fin n, ε i = true
  · have hWbot : W = ⊥ := SetLike.coe_injective <| by
      rw [coe_bot, Set.eq_empty_iff_forall_notMem]; intro x hx
      obtain ⟨y, hy, -⟩ := mem_relLaurentSign_iff.mp hx; obtain ⟨i, hi⟩ := hc_lt y; have h1 := hy i
      simp only [hall i, ↓reduceIte, sc, V.isAffinoidAlgebra.pointNorm_mul,
        pointNorm_algebraMap, norm_inv] at h1
      exact hi.not_ge (by simpa using (inv_mul_le_iff₀ hc0).mp h1)
    exact isSheafFor_bot_of_separated h0 hsep hWbot (by rintro _ ⟨_, -, rfl⟩; exact inf_le_right)
  · push Not at hall; obtain ⟨j₀, hj₀_ne⟩ := hall
    let eJ := (Fintype.equivFin {j : Fin n // ε j = false}).symm
    let gW : Fin (Fintype.card _) → W.sections := fun q ↦ restrict hWV (g (eJ q).1)
    have huW (q : Fin (Fintype.card _)) : IsUnit (gW q) :=
      W.isAffinoidAlgebra.isUnit_iff_forall_pointNorm_ne_zero.mpr fun w ↦
        (hc0.trans_le (by simpa [(eJ q).2] using hnormW w (eJ q).1)).ne'
    have hspanW : Ideal.span (Set.range gW) = ⊤ := Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨eJ.symm ⟨j₀, Bool.eq_false_iff.mpr hj₀_ne⟩, rfl⟩) (huW _)
    have hpiece_eq (q : Fin (Fintype.card _)) :
        W.relRational (gW q) gW (by rwa [Set.insert_eq_of_mem (Set.mem_range_self q)]) =
          V.relRational (g (eJ q).1) g
            (by rwa [Set.insert_eq_of_mem (Set.mem_range_self (eJ q).1)]) ⊓ W := by
      rw [inf_comm, ← relRational_restrict hWV]; apply SetLike.coe_injective
      rw [coe_relRational, coe_relRational]; congr 1; ext w
      simp only [mem_rationalDomain, Function.comp_apply, gW]
      refine ⟨fun ⟨hw0, hwle⟩ ↦ ⟨hw0, fun i ↦ ?_⟩, fun ⟨hw0, hwle⟩ ↦ ⟨hw0, fun q' ↦ hwle (eJ q').1⟩⟩
      cases hεi : ε i
      · simpa [Equiv.apply_symm_apply] using hwle (eJ.symm ⟨i, hεi⟩)
      · exact (by simpa [hεi] using hnormW w i : _ ≤ ‖c‖).trans
          (by simpa [(eJ q).2] using hnormW w (eJ q).1)
    refine isSheafFor_of_refinement hsep (by rintro _ ⟨_, -, rfl⟩; exact inf_le_right)
      (weakGTopology_covers_relRationalSelf W gW hspanW)
      (isSheafFor_relRationalSelf_of_isUnit_of_laurentPair h0 hsep hlaurent W gW huW hspanW)
      fun _ ⟨q, hq⟩ ↦ hq ▸ ⟨_, ⟨_, ⟨(eJ q).1, rfl⟩, rfl⟩, (hpiece_eq q).le⟩

private theorem range_top_relRational {n : ℕ} (g : Fin n → A) (hg : Ideal.span (Set.range g) = ⊤) :
    (Set.range fun i ↦ (⊤ : AffinoidSubdomain K A).relRational
      (((⊤ : AffinoidSubdomain K A).toSections ∘ g) i) ((⊤ : AffinoidSubdomain K A).toSections ∘ g)
      (by rw [Set.insert_eq_of_mem (Set.mem_range_self i), Set.range_comp, ← Ideal.map_span, hg,
        Ideal.map_top])) = Set.range fun i ↦
      rational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]) :=
  congrArg Set.range <| funext fun i ↦ top_relRational_toSections (K := K) (g i) g _

include h0 hsep hlaurent in
/-- **Standard rational cover gluing for general type-valued presheaves (global form over `⊤`).** -/
theorem isSheafFor_rationalSelf_of_laurentPair {n : ℕ} (g : Fin n → A)
    (hg : Ideal.span (Set.range g) = ⊤) : Presieve.IsSheafFor P (GTopology.coverPresieve ⊤
      (Set.range fun i ↦
        rational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]))) := by
  rw [← range_top_relRational g hg]
  exact isSheafFor_relRationalSelf_of_laurentPair h0 hsep hlaurent ⊤
    ((⊤ : AffinoidSubdomain K A).toSections ∘ g)
    (by rw [Set.range_comp, ← Ideal.map_span, hg, Ideal.map_top])
end GeneralPresheaf
private theorem nonempty_presheaf_bot :
    Nonempty ((presheaf (K := K) (A := A) ⋙ forget _).obj (op ⊥)) :=
  ⟨(0 : (⊥ : AffinoidSubdomain K A).sections)⟩

private theorem weakGTopology_isSeparatedFor_presheaf (V : AffinoidSubdomain K A) (S)
    (hS : weakGTopology.Covers V S) : Presieve.IsSeparatedFor
      (presheaf (K := K) (A := A) ⋙ forget (CommAlgCat.{u} K)) (GTopology.coverPresieve V S) := by
  classical
  obtain ⟨hSV, R, hRS, hfin, hR⟩ := weakGTopology_covers_iff.mp hS
  let _ : Fintype R := hfin.fintype
  refine isSeparatedFor_of_finite_cover (fun U : R ↦ U.1) (fun U ↦ hSV U.1 (hRS U.2))
    (fun x hx ↦ ?_) _ (fun U ↦ (GTopology.coverPresieve_apply S _).mpr (hRS U.2))
  obtain ⟨_, ⟨U, hUR, rfl⟩, hxU⟩ := Set.mem_sUnion.mp
    (hR.symm ▸ (hx : x ∈ (V : Set _)) : x ∈ ⋃₀ ((fun W : AffinoidSubdomain K A ↦ (W : Set _)) '' R))
  exact ⟨⟨U, hUR⟩, hxU⟩

/-- **Multi-generator relative Laurent sheaf gluing for the coordinate presheaf.** -/
theorem isSheafFor_relLaurentSign (V : AffinoidSubdomain K A) {n : ℕ} (f : Fin n → V.sections) :
    Presieve.IsSheafFor (presheaf ⋙ forget (CommAlgCat.{u} K))
      (GTopology.coverPresieve V (Set.range fun ε : Fin n → Bool ↦ V.relLaurentSign f ε)) :=
  isSheafFor_relLaurentSign_of_laurentPair weakGTopology_isSeparatedFor_presheaf
    isSheafFor_relLaurentPair V f

/-- **Multi-generator global Laurent sheaf gluing for the coordinate presheaf.** -/
theorem isSheafFor_laurentSign {n : ℕ} (f : Fin n → A) : Presieve.IsSheafFor
    (presheaf (K := K) ⋙ forget _) (GTopology.coverPresieve ⊤ (Set.range (laurentSign f))) :=
  isSheafFor_laurentSign_of_laurentPair weakGTopology_isSeparatedFor_presheaf
    isSheafFor_relLaurentPair f

/-- **Unit-generated standard rational cover sheaf gluing for the coordinate presheaf.** -/
theorem isSheafFor_rationalSelf_of_isUnit {n : ℕ} (g : Fin n → A) (hu : ∀ i, IsUnit (g i))
    (hg : Ideal.span (Set.range g) = ⊤) : Presieve.IsSheafFor
      (presheaf (K := K) (A := A) ⋙ forget _) (GTopology.coverPresieve ⊤ (Set.range fun i ↦
        rational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]))) := by
  rw [← range_top_relRational g hg]
  exact isSheafFor_relRationalSelf_of_isUnit_of_laurentPair nonempty_presheaf_bot
    weakGTopology_isSeparatedFor_presheaf isSheafFor_relLaurentPair ⊤
    ((⊤ : AffinoidSubdomain K A).toSections ∘ g) (fun i ↦ (hu i).map _)
    (by rw [Set.range_comp, ← Ideal.map_span, hg, Ideal.map_top])

/-- **Relative standard rational cover sheaf gluing for the coordinate presheaf.** -/
theorem isSheafFor_relRationalSelf (V : AffinoidSubdomain K A) {n : ℕ} (g : Fin n → V.sections)
    (hg : Ideal.span (Set.range g) = ⊤) : Presieve.IsSheafFor (presheaf ⋙ forget _)
      (GTopology.coverPresieve V (Set.range fun i ↦
        V.relRational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]))) :=
  isSheafFor_relRationalSelf_of_laurentPair nonempty_presheaf_bot
    weakGTopology_isSeparatedFor_presheaf isSheafFor_relLaurentPair V g hg

/-- **Standard rational cover sheaf gluing for the coordinate presheaf.** -/
theorem isSheafFor_rationalSelf {n : ℕ} (g : Fin n → A) (hg : Ideal.span (Set.range g) = ⊤) :
    Presieve.IsSheafFor (presheaf (K := K) (A := A) ⋙ forget _) (GTopology.coverPresieve ⊤
      (Set.range fun i ↦
        rational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]))) :=
  isSheafFor_rationalSelf_of_laurentPair nonempty_presheaf_bot
    weakGTopology_isSeparatedFor_presheaf isSheafFor_relLaurentPair g hg
end SheafPipeline
section ModuleSheafPipeline
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]
  (M : Type u) [AddCommGroup M] [Module A M]
private theorem nonempty_modulePresheaf_bot :
    Nonempty ((modulePresheaf (K := K) (A := A) M ⋙ forget (ModuleCat.{u} K)).obj (op ⊥)) :=
  ⟨(0 : (⊥ : AffinoidSubdomain K A).moduleSections M)⟩

/-- **Multi-generator relative Laurent sheaf gluing for $\widetilde{M}$.** -/
theorem isSheafFor_modulePresheaf_relLaurentSign (V : AffinoidSubdomain K A) {n : ℕ}
    (f : Fin n → V.sections) : Presieve.IsSheafFor (modulePresheaf M ⋙ forget (ModuleCat.{u} K))
      (GTopology.coverPresieve V (Set.range fun ε : Fin n → Bool ↦ V.relLaurentSign f ε)) :=
  isSheafFor_relLaurentSign_of_laurentPair (fun _ _ h ↦ isSeparatedFor_modulePresheaf_of_covers h M)
    (isSheafFor_modulePresheaf_relLaurentPair · · M) V f

/-- **Multi-generator global Laurent sheaf gluing for $\widetilde{M}$.** -/
theorem isSheafFor_modulePresheaf_laurentSign {n : ℕ} (f : Fin n → A) : Presieve.IsSheafFor
    (modulePresheaf (K := K) M ⋙ forget _)
      (GTopology.coverPresieve ⊤ (Set.range (laurentSign f))) :=
  isSheafFor_laurentSign_of_laurentPair (fun _ _ h ↦ isSeparatedFor_modulePresheaf_of_covers h M)
    (isSheafFor_modulePresheaf_relLaurentPair · · M) f

/-- **Relative standard rational cover sheaf gluing for $\widetilde{M}$.** -/
theorem isSheafFor_modulePresheaf_relRationalSelf (V : AffinoidSubdomain K A) {n : ℕ}
    (g : Fin n → V.sections) (hg : Ideal.span (Set.range g) = ⊤) :
    Presieve.IsSheafFor (modulePresheaf M ⋙ forget (ModuleCat.{u} K)) (GTopology.coverPresieve V
      (Set.range fun i : Fin n ↦
        V.relRational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]))) :=
  isSheafFor_relRationalSelf_of_laurentPair (nonempty_modulePresheaf_bot (K := K) M)
    (fun _ _ h ↦ isSeparatedFor_modulePresheaf_of_covers h M)
    (isSheafFor_modulePresheaf_relLaurentPair · · M) V g hg

/-- **Global standard rational cover sheaf gluing for $\widetilde{M}$.** -/
theorem isSheafFor_modulePresheaf_rationalSelf {n : ℕ} (g : Fin n → A)
    (hg : Ideal.span (Set.range g) = ⊤) : Presieve.IsSheafFor
      (modulePresheaf (K := K) M ⋙ forget _) (GTopology.coverPresieve ⊤ (Set.range fun i : Fin n ↦
        rational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)]))) :=
  isSheafFor_rationalSelf_of_laurentPair (nonempty_modulePresheaf_bot (K := K) M)
    (fun _ _ h ↦ isSeparatedFor_modulePresheaf_of_covers h M)
    (isSheafFor_modulePresheaf_relLaurentPair · · M) g hg
end ModuleSheafPipeline
end TauCeti.AffinoidSubdomain
namespace TauCeti.RationalSubdomain
universe u w
section RingSheaf
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]
/-- **Rational-site sheaf criterion from two-piece Laurent descent.** -/
theorem isSheaf_rationalGTopology_of_laurentPair {P : (AffinoidSubdomain K A)ᵒᵖ ⥤ Type w}
    (h0 : Nonempty (P.obj (op ⊥))) (hsep : ∀ V S, AffinoidSubdomain.weakGTopology.Covers V S →
      Presieve.IsSeparatedFor P (GTopology.coverPresieve V S))
    (hlaurent : ∀ (V : AffinoidSubdomain K A) (f : V.sections),
      Presieve.IsSheafFor P (GTopology.coverPresieve V
        {PaperLib.AffinoidSubdomain.relLaurentLe V f,
          PaperLib.AffinoidSubdomain.relLaurentGe V f})) :
    Presieve.IsSheaf (rationalGTopology (K := K) (A := A)).grothendieckTopology
      (toAffinoidSubdomain.monotone.functor.op ⋙ P) := by classical
  rw [PaperLib.GTopology.isSheaf_iff_pairwise_intersections rationalGTopology]; intro U S hS s hs
  obtain ⟨hSU, R₀, hR₀S, hfin, hR₀_union⟩ := rationalGTopology_covers_iff.mp hS
  let _ : Fintype R₀ := hfin.fintype; let V : AffinoidSubdomain K A := U.toAffinoidSubdomain
  let eR : Fin (Fintype.card R₀) ≃ R₀ := (Fintype.equivFin R₀).symm
  choose r g f hspan hpre_eq using fun k : Fin (Fintype.card R₀) ↦
    isRationalDomain_iff.mp ((eR k).1.isRationalDomain.preimage V.isAffinoidAlgebra V.toSections)
  have hcovV : (⋃ k : Fin (Fintype.card R₀), rationalDomain K (g k) (f k)) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hyU : V.isAffinoidAlgebra.maximalSpectrumComap V.toSections y ∈ (U : Set _) :=
      V.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩
    obtain ⟨_, ⟨W, hWR₀, rfl⟩, hyW⟩ := Set.mem_sUnion.mp (hR₀_union ▸ hyU)
    exact ⟨eR.symm ⟨W, hWR₀⟩, by rwa [← hpre_eq, Equiv.apply_symm_apply]⟩
  obtain ⟨N, T, hT_span, hT_ref⟩ :=
    V.isAffinoidAlgebra.exists_span_eq_top_forall_rationalDomain_subset r g f hspan hcovV
  let S_aff : Set (AffinoidSubdomain K A) := toAffinoidSubdomain '' S
  have hS_aff_sub : ∀ Z ∈ S_aff, Z ≤ V := fun _ ⟨W, hWS, h⟩ ↦
    h ▸ toAffinoidSubdomain.monotone (hSU W hWS)
  have hsheaf_S : Presieve.IsSheafFor P (GTopology.coverPresieve V S_aff) :=
    AffinoidSubdomain.isSheafFor_of_refinement hsep hS_aff_sub
      (AffinoidSubdomain.weakGTopology_covers_relRationalSelf V T hT_span)
      (AffinoidSubdomain.isSheafFor_relRationalSelf_of_laurentPair h0 hsep hlaurent V T hT_span)
      (by rintro _ ⟨i, rfl⟩; obtain ⟨k, hk⟩ := hT_ref i
          refine ⟨(eR k).1.toAffinoidSubdomain, ⟨(eR k).1, hR₀S (eR k).2, rfl⟩, fun x hx ↦ ?_⟩
          rw [← SetLike.mem_coe, AffinoidSubdomain.coe_relRational] at hx
          obtain ⟨y, hy, rfl⟩ := hx; exact (hpre_eq k ▸ hk hy : _ ∈ (eR k).1.carrier))
  let s_aff : ∀ Z ∈ S_aff, P.obj (op Z) := fun Z hZ ↦
    P.map (homOfLE hZ.choose_spec.2.ge).op (s hZ.choose hZ.choose_spec.1)
  have hs_aux {W' W : RationalSubdomain K A} (hW') (hW)
      (he : W'.toAffinoidSubdomain = W.toAffinoidSubdomain) :
      P.map (homOfLE he.ge).op (s W' hW') = s W hW := by
    obtain rfl : W' = W := toAffinoidSubdomain.injective he
    exact (P.map_id (op W'.toAffinoidSubdomain)).symm ▸ rfl
  have hs_aff_eq (W) (hW : W ∈ S) : s_aff W.toAffinoidSubdomain ⟨W, hW, rfl⟩ = s W hW :=
    hs_aux (⟨W, hW, rfl⟩ : _ ∈ S_aff).choose_spec.1 hW (⟨W, hW, rfl⟩ : _ ∈ S_aff).choose_spec.2
  obtain ⟨x, hx, huniq⟩ :=
    (PaperLib.GTopology.isSheafFor_coverPresieve_iff P hS_aff_sub).mp hsheaf_S s_aff
    (by rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩; rw [hs_aff_eq W₁ hW₁, hs_aff_eq W₂ hW₂]
        have hinf := (toAffinoidSubdomain_inf W₁ W₂).symm
        have hcomp : P.map (homOfLE hinf.le).op
            (P.map (homOfLE (toAffinoidSubdomain.monotone (inf_le_left : W₁ ⊓ W₂ ≤ W₁))).op
              (s W₁ hW₁)) = P.map (homOfLE hinf.le).op
            (P.map (homOfLE (toAffinoidSubdomain.monotone (inf_le_right : W₁ ⊓ W₂ ≤ W₂))).op
              (s W₂ hW₂)) := congrArg (P.map (homOfLE hinf.le).op) (hs W₁ hW₁ W₂ hW₂)
        rwa [AffinoidSubdomain.map_homOfLE_comp, AffinoidSubdomain.map_homOfLE_comp] at hcomp)
  exact ⟨x, fun W hW ↦ (hx _ ⟨W, hW, rfl⟩).trans (hs_aff_eq W hW),
    fun y hy ↦ huniq y (by rintro _ ⟨W, hW, rfl⟩; exact (hy W hW).trans (hs_aff_eq W hW).symm)⟩

private theorem isSheaf_type_presheaf : Presieve.IsSheaf
    (rationalGTopology (K := K) (A := A)).grothendieckTopology
      (presheaf (K := K) (A := A) ⋙ forget (CommAlgCat.{u} K)) :=
  isSheaf_rationalGTopology_of_laurentPair AffinoidSubdomain.nonempty_presheaf_bot
    AffinoidSubdomain.weakGTopology_isSeparatedFor_presheaf
    PaperLib.AffinoidSubdomain.isSheafFor_relLaurentPair

/-- **Tate's Sheaf Theorem on the Rational Affinoid Site** (retaining all nilpotents). -/
theorem isSheaf_presheaf : Presheaf.IsSheaf
    (rationalGTopology (K := K) (A := A)).grothendieckTopology (presheaf (K := K) (A := A)) := by
  let _ : HasLimitsOfSize.{u, u} (AlgCat.{u} K) := AlgCat.hasLimitsOfSize.{u, u, _}
  have : ReflectsLimitsOfSize.{u, u} (forget (AlgCat.{u} K)) :=
    reflectsLimits_of_reflectsIsomorphisms
  have halg := (PaperLib.GTopology.isSheaf_iff_isSheaf_comp_type
    (rationalGTopology (K := K) (A := A)) (forget (AlgCat.{u} K))
    (presheaf ⋙ forget₂ _ (AlgCat.{u} K))).mpr isSheaf_type_presheaf
  rw [Presheaf.isSheaf_iff_isLimit] at halg ⊢; intro _ S hS; obtain ⟨hc⟩ := halg S hS
  exact ⟨IsLimit.ofFaithful (forget₂ (CommAlgCat.{u} K) (AlgCat.{u} K)) hc
    (fun s ↦ CommAlgCat.ofHom (hc.lift ((forget₂ _ _).mapCone s)).hom) (fun _ ↦ rfl)⟩

/-- **Tate's Sheaf Theorem (commutative-ring form).** -/
theorem isSheaf_ringPresheaf : Presheaf.IsSheaf
    (rationalGTopology (K := K) (A := A)).grothendieckTopology (ringPresheaf (K := K) (A := A)) :=
  have : ReflectsLimitsOfSize.{u, u} (forget CommRingCat.{u}) :=
    reflectsLimits_of_reflectsIsomorphisms
  (PaperLib.GTopology.isSheaf_iff_isSheaf_comp_type rationalGTopology (forget _) _).mpr
    isSheaf_type_presheaf
end RingSheaf
section ModuleSheaf
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]
  (M : Type u) [AddCommGroup M] [Module A M]
/-- Associated algebraic module presheaf $\widetilde{M}|_{\mathrm{Rat}(\mathrm{Sp}(A))}$. -/
@[expose] noncomputable def modulePresheaf : (RationalSubdomain K A)ᵒᵖ ⥤ ModuleCat.{u} K :=
  toAffinoidSubdomain.monotone.functor.op ⋙ AffinoidSubdomain.modulePresheaf (K := K) (A := A) M

/-- Definitional unfolding of `RationalSubdomain.modulePresheaf M`. -/
theorem modulePresheaf_def : modulePresheaf (K := K) (A := A) M =
    toAffinoidSubdomain.monotone.functor.op ⋙ AffinoidSubdomain.modulePresheaf M := rfl

/-- Underlying type of `(modulePresheaf M).obj (op U)` is `moduleSections M`. -/
@[simp] theorem modulePresheaf_obj (U : RationalSubdomain K A) :
    ((modulePresheaf M).obj (op U) : Type u) = U.toAffinoidSubdomain.moduleSections M := rfl

/-- Restriction morphisms of `RationalSubdomain.modulePresheaf M` are `moduleRestrictK`. -/
@[simp] theorem modulePresheaf_map {U V : RationalSubdomain K A} (h : U ≤ V) :
    ((modulePresheaf M).map (homOfLE h).op).hom =
      AffinoidSubdomain.moduleRestrictK (toAffinoidSubdomain.monotone h) M := (rfl)

/-- Global sections of `RationalSubdomain.modulePresheaf M` canonically recover $M$. -/
noncomputable def globalModuleSectionsLinearEquiv :
    (⊤ : RationalSubdomain K A).toAffinoidSubdomain.moduleSections M ≃ₗ[A] M :=
  ({ AffinoidSubdomain.moduleRestrict (le_of_eq toAffinoidSubdomain_top.symm) M with
    invFun := AffinoidSubdomain.moduleRestrict (le_of_eq toAffinoidSubdomain_top) M
    left_inv := fun z ↦ (AffinoidSubdomain.moduleRestrict_trans _ _ M z).trans (by simp)
    right_inv := fun z ↦ (AffinoidSubdomain.moduleRestrict_trans _ _ M z).trans (by simp) } :
    _ ≃ₗ[A] _).trans (AffinoidSubdomain.globalModuleSectionsLinearEquiv (K := K) (A := A) M)

/-- Definitional unfolding of `RationalSubdomain.globalModuleSectionsLinearEquiv M`. -/
theorem globalModuleSectionsLinearEquiv_def (z) :
    globalModuleSectionsLinearEquiv (K := K) (A := A) M z =
      AffinoidSubdomain.globalModuleSectionsLinearEquiv (K := K) (A := A) M
        (AffinoidSubdomain.moduleRestrict (le_of_eq toAffinoidSubdomain_top.symm) M z) := (rfl)

/-- Action of `RationalSubdomain.globalModuleSectionsLinearEquiv M` on a pure tensor. -/
@[simp, grind =] theorem globalModuleSectionsLinearEquiv_tmul (s) (m : M) :
    globalModuleSectionsLinearEquiv (K := K) M (s ⊗ₜ[A] m) =
      AffinoidSubdomain.globalSectionsAlgEquiv Fact.out
        (AffinoidSubdomain.restrict (le_of_eq toAffinoidSubdomain_top.symm) s) • m := by
  rw [globalModuleSectionsLinearEquiv_def, AffinoidSubdomain.moduleRestrict_tmul,
    AffinoidSubdomain.globalModuleSectionsLinearEquiv_tmul]

/-- `globalModuleSectionsLinearEquiv M` is left-inverse to `toModuleSections M`. -/
@[grind =] theorem globalModuleSectionsLinearEquiv_toModuleSections (m : M) :
    globalModuleSectionsLinearEquiv (K := K) M
      ((⊤ : RationalSubdomain K A).toAffinoidSubdomain.toModuleSections M m) = m := by
  rw [globalModuleSectionsLinearEquiv_def, AffinoidSubdomain.moduleRestrict_toModuleSections,
    AffinoidSubdomain.globalModuleSectionsLinearEquiv_toModuleSections]

/-- Inverse of `globalModuleSectionsLinearEquiv M` is `toModuleSections M`. -/
@[simp] theorem globalModuleSectionsLinearEquiv_symm_apply (m : M) :
    (globalModuleSectionsLinearEquiv (K := K) M).symm m =
      (⊤ : RationalSubdomain K A).toAffinoidSubdomain.toModuleSections M m :=
  (globalModuleSectionsLinearEquiv (K := K) M).injective <| by
    rw [LinearEquiv.apply_symm_apply, globalModuleSectionsLinearEquiv_toModuleSections]

/-- **Kiehl-type algebraic module sheaf theorem on `rationalGTopology`.** -/
theorem isSheaf_modulePresheaf : Presheaf.IsSheaf
    (rationalGTopology (K := K) (A := A)).grothendieckTopology (modulePresheaf M) := by
  have : ReflectsLimitsOfSize.{u, u} (forget (ModuleCat.{u} K)) := inferInstanceAs <|
    ReflectsLimitsOfSize.{u, u} (forget₂ (ModuleCat.{u} K) AddCommGrpCat.{u} ⋙ forget _)
  exact (PaperLib.GTopology.isSheaf_iff_isSheaf_comp_type rationalGTopology (forget _)
    (modulePresheaf M)).mpr
    (isSheaf_rationalGTopology_of_laurentPair (AffinoidSubdomain.nonempty_modulePresheaf_bot
      (K := K) M) (fun _ _ hS ↦ AffinoidSubdomain.isSeparatedFor_modulePresheaf_of_covers hS M)
      (AffinoidSubdomain.isSheafFor_modulePresheaf_relLaurentPair · · M))
end ModuleSheaf
end TauCeti.RationalSubdomain
