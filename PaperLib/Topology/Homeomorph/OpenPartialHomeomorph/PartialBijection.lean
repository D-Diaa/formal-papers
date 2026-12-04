module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Sober

/-!
# Local Homeomorphism Sobriety, Partial Bijections, and Open Partial Homeomorphism Graphs

This module establishes separation and sobriety transfer along local homeomorphisms, the direct
image map and Frobenius reciprocity on open-set frames for open maps, the relational calculus of
partial identities and partial bijections on `SetRel`, and the graph-quotient equivalence between
bundled open partial homeomorphisms modulo `OpenPartialHomeomorph.EqOnSource` and open partial
homeomorphism relations. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.IsLocalHomeomorph.t0Space`, `PaperLib.IsLocalHomeomorph.quasiSober`,
  `PaperLib.IsLocalHomeomorph.t0Space_and_quasiSober`: transfer of $T_0$, quasi-sober, and sober
  separation from target to domain along a local homeomorphism.
- `PaperLib.TopologicalSpace.Opens.directImage`,
  `PaperLib.TopologicalSpace.Opens.galoisConnection_directImage_comap`,
  `PaperLib.TopologicalSpace.Opens.directImage_inf_comap`: direct-image map $\varphi_!$ on open
  subsets for an open map, its left adjunction to `TopologicalSpace.Opens.comap`, and Frobenius
  reciprocity.
- `PaperLib.SetRel.partialId`, `PaperLib.SetRel.IsPartialBijection`: partial identity relations
  $\Delta_U$ and single-valued injective relations, together with subset, converse, composition,
  intersection, idempotence, and restriction characterizations.
- `PaperLib.SetRel.IsOpenPartialHomeomorphRel`, `PaperLib.OpenPartialHomeomorph.graph`,
  `PaperLib.OpenPartialHomeomorph.graph_eq_graph_iff_eqOnSource`: open partial homeomorphism
  relations and the relational graph $\Gamma(e)$ of a bundled `OpenPartialHomeomorph`, identifying
  two bundled open partial homeomorphisms precisely up to `EqOnSource`.
- `PaperLib.SetRel.IsOpenPartialHomeomorphRel.toOpenPartialHomeomorph`,
  `PaperLib.SetRel.IsOpenPartialHomeomorphRel.toOpenPartialHomeomorphSelf`,
  `PaperLib.OpenPartialHomeomorph.quotientEqOnSourceEquiv`: reconstruction of a bundled
  `OpenPartialHomeomorph` from an open partial homeomorphism relation when
  `IsEmpty X ↔ IsEmpty Y`, and the induced equivalence on the quotient modulo `eqOnSourceSetoid`.

## References

- S. Vickers, *Topology via Logic*, Cambridge University Press (1989), ISBN 0-521-57651-2.
- J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, New Mathematical Monographs,
  Cambridge University Press (2013), DOI 10.1017/cbo9781139524438.
- M. V. Lawson, *Inverse Semigroups, the Theory of Partial Symmetries*, World Scientific (1998),
  ISBN 981-02-3316-7.
- N. Bourbaki, *General Topology*, Springer-Verlag (1995), DOI 10.1007/978-3-642-61701-0.
-/

public section

namespace PaperLib

section LocalHomeomorphisms

open Set TopologicalSpace

namespace IsLocalHomeomorph

/-- If $\varphi \colon X \to B$ is a local homeomorphism into a $T_0$ space $B$, then $X$ is a
$T_0$ space. -/
theorem t0Space {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {φ : X → B} (hφ : _root_.IsLocalHomeomorph φ) [T0Space B] : T0Space X := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  obtain ⟨e, hxe, rfl⟩ := hφ x
  exact e.injOn hxe ((hxy.mem_open_iff e.open_source).mp hxe) (hxy.map hφ.continuous).eq

/-- If $\varphi \colon X \to B$ is a local homeomorphism into a quasi-sober space $B$, then $X$ is
quasi-sober. -/
theorem quasiSober {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {φ : X → B} (hφ : _root_.IsLocalHomeomorph φ) [QuasiSober B] : QuasiSober X := by
  let U : X → Opens X := fun x ↦ ⟨(hφ x).choose.source, (hφ x).choose.open_source⟩
  have : ∀ x : X, QuasiSober (U x) := fun x ↦ (hφ x).choose.isOpenEmbedding_restrict.quasiSober
  have hU_cover : IsOpenCover U := IsOpenCover.of_sets (fun x ↦ (hφ x).choose.open_source)
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, (hφ x).choose_spec.1⟩)
  exact hU_cover.quasiSober

/-- If $\varphi \colon X \to B$ is a local homeomorphism into a sober space $B$ (modeled by
`[T0Space B] [QuasiSober B]`), then $X$ is sober (`T0Space X ∧ QuasiSober X`). -/
theorem t0Space_and_quasiSober {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] {φ : X → B} (hφ : _root_.IsLocalHomeomorph φ) [T0Space B]
    [QuasiSober B] : T0Space X ∧ QuasiSober X :=
  ⟨t0Space hφ, quasiSober hφ⟩

end IsLocalHomeomorph

namespace TopologicalSpace.Opens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Direct-image map $\varphi_! \colon \Omega(X) \to \Omega(Y)$ on open subsets induced by an open
map $\varphi \colon X \to Y$. -/
@[expose]
def directImage (φ : X → Y) (hφ : IsOpenMap φ) (U : _root_.TopologicalSpace.Opens X) :
    _root_.TopologicalSpace.Opens Y :=
  ⟨φ '' U, hφ U U.isOpen⟩

/-- Definitional characterization of `PaperLib.TopologicalSpace.Opens.directImage`. -/
lemma directImage_def (φ : X → Y) (hφ : IsOpenMap φ) (U : _root_.TopologicalSpace.Opens X) :
    directImage φ hφ U = ⟨φ '' U, hφ U U.isOpen⟩ :=
  rfl

/-- The underlying set of `directImage φ hφ U` is the image `φ '' U`. -/
@[simp, norm_cast, grind =]
lemma coe_directImage (φ : X → Y) (hφ : IsOpenMap φ) (U : _root_.TopologicalSpace.Opens X) :
    ((directImage φ hφ U : _root_.TopologicalSpace.Opens Y) : Set Y) = φ '' U :=
  rfl

/-- Membership in `directImage φ hφ U` is equivalent to membership in the set image `φ '' U`. -/
@[simp, grind =]
lemma mem_directImage_iff {φ : X → Y} {hφ : IsOpenMap φ} {U : _root_.TopologicalSpace.Opens X}
    {y : Y} : y ∈ directImage φ hφ U ↔ y ∈ φ '' U :=
  Iff.rfl

/-- Direct image of open subsets under an open map is monotone with respect to inclusion. -/
theorem directImage_mono {φ : X → Y} (hφ : IsOpenMap φ) :
    Monotone (directImage φ hφ) :=
  fun _ _ hUV ↦ Set.image_mono hUV

/-- For a continuous open map $\varphi \colon X \to Y$, the direct-image map $\varphi_!$ on open
subsets is left adjoint to the preimage frame homomorphism $\varphi^{-1}$. -/
theorem galoisConnection_directImage_comap {φ : X → Y} (hcont : Continuous φ)
    (hopen : IsOpenMap φ) :
    GaloisConnection (directImage φ hopen) (_root_.TopologicalSpace.Opens.comap ⟨φ, hcont⟩) :=
  fun U V ↦ by
    simp only [IsConcreteLE.le_iff, mem_directImage_iff, _root_.TopologicalSpace.Opens.mem_comap]
    exact Set.image_subset_iff

/-- Frobenius reciprocity $\varphi_!(U \cap \varphi^{-1}(V)) = \varphi_!(U) \cap V$ for the
direct-image and preimage maps on opens associated with a continuous open map $\varphi$. -/
theorem directImage_inf_comap {φ : X → Y} (hcont : Continuous φ) (hopen : IsOpenMap φ)
    (U : _root_.TopologicalSpace.Opens X) (V : _root_.TopologicalSpace.Opens Y) :
    directImage φ hopen (U ⊓ _root_.TopologicalSpace.Opens.comap ⟨φ, hcont⟩ V) =
      directImage φ hopen U ⊓ V :=
  _root_.TopologicalSpace.Opens.ext (Set.image_inter_preimage φ U V)

end TopologicalSpace.Opens

end LocalHomeomorphisms

section PartialBijections

open Set

namespace SetRel

/-- Partial identity relation $\Delta_U = \{(x, y) \in X \times X \mid x \in U \land x = y\}$ on a
subset $U \subseteq X$. -/
@[expose]
def partialId {X : Type*} (U : Set X) : _root_.SetRel X X :=
  {p : X × X | p.1 ∈ U ∧ p.1 = p.2}

/-- Definitional characterization of `PaperLib.SetRel.partialId`. -/
lemma partialId_def {X : Type*} (U : Set X) :
    partialId U = {p : X × X | p.1 ∈ U ∧ p.1 = p.2} :=
  rfl

/-- A pair `(x, y)` lies in `PaperLib.SetRel.partialId U` if and only if `x ∈ U` and `x = y`. -/
@[simp, grind =]
lemma mem_partialId_iff {X : Type*} {U : Set X} {x y : X} :
    (x, y) ∈ partialId U ↔ x ∈ U ∧ x = y :=
  Iff.rfl

/-- The partial identity on the empty set is the empty relation. -/
@[simp, grind =]
lemma partialId_empty {X : Type*} : partialId (∅ : Set X) = ∅ := by
  ext ⟨x, y⟩
  simp

/-- The partial identity on the universal set equals `SetRel.id`. -/
@[simp, grind =]
lemma partialId_univ {X : Type*} : partialId (Set.univ : Set X) = _root_.SetRel.id := by
  ext ⟨x, y⟩
  simp

/-- The domain of $\Delta_U$ is $U$. -/
@[simp, grind =]
lemma dom_partialId {X : Type*} (U : Set X) : (partialId U).dom = U := by
  ext x
  simp

/-- The range (`SetRel.cod`) of $\Delta_U$ is $U$. -/
@[simp, grind =]
lemma cod_partialId {X : Type*} (U : Set X) : (partialId U).cod = U := by
  ext y
  simp [eq_comm]

/-- Every partial identity $\Delta_U$ is symmetric ($\Delta_U^{-1} = \Delta_U$). -/
@[simp, grind =]
lemma inv_partialId {X : Type*} (U : Set X) : (partialId U).inv = partialId U := by
  ext ⟨x, y⟩
  simp only [_root_.SetRel.mem_inv, mem_partialId_iff]
  exact ⟨fun ⟨hy, hyx⟩ ↦ ⟨hyx ▸ hy, hyx.symm⟩, fun ⟨hx, hxy⟩ ↦ ⟨hxy ▸ hx, hxy.symm⟩⟩

/-- Relational preimage of $V$ under $\Delta_U$ equals $U \cap V$. -/
@[simp, grind =]
lemma preimage_partialId {X : Type*} (U V : Set X) : (partialId U).preimage V = U ∩ V := by
  ext x
  simp only [_root_.SetRel.mem_preimage, mem_partialId_iff, mem_inter_iff]
  exact ⟨fun ⟨_, hyV, hxU, hxy⟩ ↦ ⟨hxU, hxy ▸ hyV⟩, fun ⟨hxU, hxV⟩ ↦ ⟨x, hxV, hxU, rfl⟩⟩

/-- Relational image of $V$ under $\Delta_U$ equals $U \cap V$. -/
@[simp, grind =]
lemma image_partialId {X : Type*} (U V : Set X) : (partialId U).image V = U ∩ V := by
  ext y
  simp only [_root_.SetRel.mem_image, mem_partialId_iff, mem_inter_iff]
  exact ⟨fun ⟨_, hxV, hxU, hxy⟩ ↦ ⟨hxy ▸ hxU, hxy ▸ hxV⟩, fun ⟨hyU, hyV⟩ ↦ ⟨y, hyV, hyU, rfl⟩⟩

/-- Inclusion of partial identities $\Delta_U \subseteq \Delta_V$ is equivalent to
$U \subseteq V$. -/
@[simp, grind =]
lemma partialId_subset_partialId_iff {X : Type*} {U V : Set X} :
    partialId U ⊆ partialId V ↔ U ⊆ V :=
  ⟨fun h x hx ↦ (@h (x, x) ⟨hx, rfl⟩).1, fun h ⟨_, _⟩ ⟨hx, hxy⟩ ↦ ⟨h hx, hxy⟩⟩

/-- Relational composition of two partial identities equals the partial identity of their
intersection: $\Delta_U \circ \Delta_V = \Delta_{U \cap V}$. -/
@[simp, grind =]
theorem partialId_comp_partialId {X : Type*} (U V : Set X) :
    (partialId U).comp (partialId V) = partialId (U ∩ V) := by
  ext ⟨x, y⟩
  simp only [_root_.SetRel.mem_comp, mem_partialId_iff, mem_inter_iff]
  exact ⟨fun ⟨_, ⟨hxU, rfl⟩, ⟨hxV, hxy⟩⟩ ↦ ⟨⟨hxU, hxV⟩, hxy⟩,
    fun ⟨⟨hxU, hxV⟩, hxy⟩ ↦ ⟨x, ⟨hxU, rfl⟩, ⟨hxV, hxy⟩⟩⟩

/-- Left composition with a partial identity $\Delta_U$ restricts a relation $R$ to pairs whose
first coordinate lies in $U$: $\Delta_U \circ R = \{(x, y) \in R \mid x \in U\}$. -/
theorem partialId_comp {X Y : Type*} (U : Set X) (R : _root_.SetRel X Y) :
    (partialId U).comp R = {p : X × Y | p.1 ∈ U ∧ p ∈ R} := by
  ext ⟨x, y⟩
  simp only [_root_.SetRel.mem_comp, mem_partialId_iff, mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨hxU, rfl⟩, hxy⟩ ↦ ⟨hxU, hxy⟩, fun ⟨hxU, hxy⟩ ↦ ⟨x, ⟨hxU, rfl⟩, hxy⟩⟩

/-- Right composition with a partial identity $\Delta_W$ restricts a relation $R$ to pairs whose
second coordinate lies in $W$: $R \circ \Delta_W = \{(x, y) \in R \mid y \in W\}$. -/
theorem comp_partialId {X Y : Type*} (R : _root_.SetRel X Y) (W : Set Y) :
    R.comp (partialId W) = {p : X × Y | p ∈ R ∧ p.2 ∈ W} := by
  ext ⟨x, y⟩
  simp only [_root_.SetRel.mem_comp, mem_partialId_iff, mem_ofPred_eq]
  exact ⟨fun ⟨_, hxz, ⟨hzW, rfl⟩⟩ ↦ ⟨hxz, hzW⟩, fun ⟨hxy, hyW⟩ ↦ ⟨y, hxy, hyW, rfl⟩⟩

/-- Taking partial identities commutes with arbitrary indexed unions:
$\Delta_{\bigcup_i U_i} = \bigcup_i \Delta_{U_i}$. -/
theorem partialId_iUnion {X : Type*} {ι : Sort*} (U : ι → Set X) :
    partialId (⋃ i, U i) = ⋃ i, partialId (U i) := by
  ext ⟨x, y⟩
  simp only [mem_partialId_iff, mem_iUnion]
  exact ⟨fun ⟨⟨i, hxi⟩, hxy⟩ ↦ ⟨i, hxi, hxy⟩, fun ⟨i, hxi, hxy⟩ ↦ ⟨⟨i, hxi⟩, hxy⟩⟩

/-- A relation $R \subseteq X \times Y$ is a *partial bijection* if it is single-valued and
injective. -/
@[expose]
def IsPartialBijection {X Y : Type*} (R : _root_.SetRel X Y) : Prop :=
  (∀ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂) ∧
    (∀ ⦃x₁ x₂ : X⦄ ⦃y : Y⦄, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂)

/-- Definitional characterization of `PaperLib.SetRel.IsPartialBijection`. -/
lemma isPartialBijection_def {X Y : Type*} (R : _root_.SetRel X Y) :
    IsPartialBijection R =
      ((∀ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂) ∧
        (∀ ⦃x₁ x₂ : X⦄ ⦃y : Y⦄, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂)) :=
  rfl

/-- Characterization of `PaperLib.SetRel.IsPartialBijection` by single-valuedness and
injectivity. -/
@[grind =]
lemma isPartialBijection_iff {X Y : Type*} {R : _root_.SetRel X Y} :
    IsPartialBijection R ↔
      (∀ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂) ∧
        (∀ ⦃x₁ x₂ : X⦄ ⦃y : Y⦄, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂) :=
  Iff.rfl

/-- The empty relation $\emptyset \subseteq X \times Y$ is a partial bijection. -/
theorem isPartialBijection_empty {X Y : Type*} : IsPartialBijection (∅ : _root_.SetRel X Y) :=
  ⟨fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩

/-- Every partial identity $\Delta_U$ ($U \subseteq X$) is a partial bijection. -/
theorem isPartialBijection_partialId {X : Type*} (U : Set X) :
    IsPartialBijection (partialId U) :=
  ⟨fun _ _ _ h₁ h₂ ↦ h₁.2.symm.trans h₂.2, fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩

/-- The diagonal relation $\Delta_X$ (`SetRel.id`) is a partial bijection. -/
theorem isPartialBijection_id {X : Type*} :
    IsPartialBijection (_root_.SetRel.id : _root_.SetRel X X) := by
  rw [← partialId_univ]
  exact isPartialBijection_partialId Set.univ

namespace IsPartialBijection

variable {X Y Z : Type*} {R S : _root_.SetRel X Y} {T : _root_.SetRel Y Z}

/-- Any subrelation of a partial bijection is a partial bijection. -/
theorem mono (hR : IsPartialBijection R) (hSR : S ⊆ R) : IsPartialBijection S :=
  ⟨fun _ _ _ h₁ h₂ ↦ hR.1 (hSR h₁) (hSR h₂), fun _ _ _ h₁ h₂ ↦ hR.2 (hSR h₁) (hSR h₂)⟩

/-- The relational converse $R^{-1}$ of a partial bijection is a partial bijection. -/
theorem inv (hR : IsPartialBijection R) : IsPartialBijection R.inv :=
  ⟨fun _ _ _ h₁ h₂ ↦ hR.2 h₁ h₂, fun _ _ _ h₁ h₂ ↦ hR.1 h₁ h₂⟩

/-- The relational composition $R \circ T$ of two partial bijections is a partial bijection. -/
theorem comp (hR : IsPartialBijection R) (hT : IsPartialBijection T) :
    IsPartialBijection (R.comp T) :=
  ⟨fun _ _ _ ⟨_, hxy₁, hy₁z₁⟩ ⟨_, hxy₂, hy₂z₂⟩ ↦ hT.1 (hR.1 hxy₁ hxy₂ ▸ hy₁z₁) hy₂z₂,
    fun _ _ _ ⟨_, hx₁y₁, hy₁z⟩ ⟨_, hx₂y₂, hy₂z⟩ ↦ hR.2 hx₁y₁ (hT.2 hy₁z hy₂z ▸ hx₂y₂)⟩

/-- For any partial bijection $R$, $R^{-1} \circ R = \Delta_{\mathrm{ran}(R)}$. -/
theorem inv_comp_self_eq_partialId_cod (hR : IsPartialBijection R) :
    R.inv.comp R = partialId R.cod := by
  ext ⟨y₁, y₂⟩
  simp only [_root_.SetRel.mem_comp, _root_.SetRel.mem_inv, mem_partialId_iff,
    _root_.SetRel.mem_cod]
  exact ⟨fun ⟨x, hxy₁, hxy₂⟩ ↦ ⟨⟨x, hxy₁⟩, hR.1 hxy₁ hxy₂⟩,
    fun ⟨⟨x, hxy₁⟩, hy⟩ ↦ ⟨x, hxy₁, hy ▸ hxy₁⟩⟩

/-- For any partial bijection $R$, $R \circ R^{-1} = \Delta_{\mathrm{dom}(R)}$. -/
theorem self_comp_inv_eq_partialId_dom (hR : IsPartialBijection R) :
    R.comp R.inv = partialId R.dom := by
  ext ⟨x₁, x₂⟩
  simp only [_root_.SetRel.mem_comp, _root_.SetRel.mem_inv, mem_partialId_iff,
    _root_.SetRel.mem_dom]
  exact ⟨fun ⟨y, hx₁y, hx₂y⟩ ↦ ⟨⟨y, hx₁y⟩, hR.2 hx₁y hx₂y⟩,
    fun ⟨⟨y, hx₁y⟩, hx⟩ ↦ ⟨y, hx₁y, hx ▸ hx₁y⟩⟩

/-- Every partial bijection $R$ satisfies the regularity identity $R \circ R^{-1} \circ R = R$. -/
theorem comp_inv_comp_self (hR : IsPartialBijection R) : (R.comp R.inv).comp R = R := by
  ext ⟨x, z⟩
  simp only [_root_.SetRel.mem_comp, _root_.SetRel.mem_inv]
  exact ⟨fun ⟨y, ⟨w, hxw, hyw⟩, hyz⟩ ↦ hR.2 hxw hyw ▸ hyz, fun hxz ↦ ⟨x, ⟨z, hxz, hxz⟩, hxz⟩⟩

/-- Relational image under a partial bijection preserves binary intersections:
$R(U_1 \cap U_2) = R(U_1) \cap R(U_2)$. -/
theorem image_inter (hR : IsPartialBijection R) (U₁ U₂ : Set X) :
    R.image (U₁ ∩ U₂) = R.image U₁ ∩ R.image U₂ := by
  refine Subset.antisymm R.image_inter_subset ?_
  rintro y ⟨⟨x₁, hx₁, hxy₁⟩, ⟨x₂, hx₂, hxy₂⟩⟩
  exact ⟨x₁, ⟨hx₁, hR.2 hxy₁ hxy₂ ▸ hx₂⟩, hxy₁⟩

/-- Relational preimage under a partial bijection preserves binary intersections:
$R^{-1}(V_1 \cap V_2) = R^{-1}(V_1) \cap R^{-1}(V_2)$. -/
theorem preimage_inter (hR : IsPartialBijection R) (V₁ V₂ : Set Y) :
    R.preimage (V₁ ∩ V₂) = R.preimage V₁ ∩ R.preimage V₂ := by
  simpa only [_root_.SetRel.image_inv] using hR.inv.image_inter V₁ V₂

/-- Every idempotent partial bijection $R \subseteq X \times X$ ($R \circ R = R$) equals the
partial identity $\Delta_{\mathrm{dom}(R)}$ on its domain. -/
theorem eq_partialId_dom_of_comp_self {R : _root_.SetRel X X} (hR : IsPartialBijection R)
    (hRR : R.comp R = R) : R = partialId R.dom := by
  ext ⟨x, y⟩
  simp only [mem_partialId_iff, _root_.SetRel.mem_dom]
  refine ⟨fun hxy ↦ ?_, fun ⟨⟨z, hxz⟩, hxy⟩ ↦ ?_⟩
  · have hxy' : (x, y) ∈ R.comp R := hRR.symm ▸ hxy
    rcases hxy' with ⟨z, hxz, hzy⟩
    have hzy_eq : z = y := hR.1 hxz hxy
    exact ⟨⟨y, hxy⟩, hR.2 hxy (hzy_eq ▸ hzy)⟩
  · subst hxy
    have hxz' : (x, z) ∈ R.comp R := hRR.symm ▸ hxz
    rcases hxz' with ⟨w, hxw, hwz⟩
    have hzx : z = x := hR.2 (hR.1 hxz hxw ▸ hwz) hxz
    exact hzx ▸ hxz

/-- An endorelation $R \subseteq X \times X$ that is a partial bijection satisfies
$R \circ R = R$ if and only if $R = \Delta_{\mathrm{dom}(R)}$. -/
theorem comp_self_eq_self_iff {R : _root_.SetRel X X} (hR : IsPartialBijection R) :
    R.comp R = R ↔ R = partialId R.dom :=
  ⟨hR.eq_partialId_dom_of_comp_self, fun h ↦
    (congrArg₂ _root_.SetRel.comp h h).trans ((partialId_comp_partialId R.dom R.dom).trans
      (by rw [Set.inter_self]; exact h.symm))⟩

/-- For partial bijections $S$ and $R$, inclusion $S \subseteq R$ holds if and only if
$S = R \circ S^{-1} \circ S$. -/
theorem sub_iff_eq_comp_inv_comp (hS : IsPartialBijection S) (hR : IsPartialBijection R) :
    S ⊆ R ↔ S = (R.comp S.inv).comp S := by
  refine ⟨fun hSR ↦ Subset.antisymm ?_ ?_, fun h_eq ⟨x, y⟩ hxy ↦ ?_⟩
  · rintro ⟨x, y⟩ hxy
    simp only [_root_.SetRel.mem_comp, _root_.SetRel.mem_inv]
    exact ⟨x, ⟨y, hSR hxy, hxy⟩, hxy⟩
  · rintro ⟨x, y⟩ h
    simp only [_root_.SetRel.mem_comp, _root_.SetRel.mem_inv] at h
    rcases h with ⟨z, ⟨w, hxwR, hzwS⟩, hzyS⟩
    have hxz : x = z := hR.2 hxwR (hSR hzwS)
    exact hxz ▸ hzyS
  · have hxy' : (x, y) ∈ (R.comp S.inv).comp S := h_eq ▸ hxy
    simp only [_root_.SetRel.mem_comp, _root_.SetRel.mem_inv] at hxy'
    rcases hxy' with ⟨z, ⟨w, hxwR, hzwS⟩, hzyS⟩
    have hwy : w = y := hS.1 hzwS hzyS
    exact hwy ▸ hxwR

/-- For a partial bijection $R \subseteq X \times Y$ and any relation $S \subseteq X \times Y$,
inclusion $S \subseteq R$ holds if and only if $S = \Delta_{\mathrm{dom}(S)} \circ R$. -/
theorem sub_iff_eq_partialId_dom_comp (hR : IsPartialBijection R) :
    S ⊆ R ↔ S = (partialId S.dom).comp R := by
  rw [partialId_comp]
  refine ⟨fun hSR ↦ Subset.antisymm (fun ⟨x, y⟩ hxy ↦ ⟨⟨y, hxy⟩, hSR hxy⟩) ?_,
    fun h_eq ⟨x, y⟩ hxy ↦ ((Set.ext_iff.mp h_eq (x, y)).mp hxy).2⟩
  rintro ⟨x, y⟩ ⟨⟨y', hxy'⟩, hxyR⟩
  exact hR.1 (hSR hxy') hxyR ▸ hxy'

end IsPartialBijection

end SetRel

end PartialBijections

section OpenPartialHomeomorphRelations

open Set

section Relations

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace SetRel

/-- An *open partial homeomorphism relation* between topological spaces $X$ and $Y$ is a partial
bijection whose relational preimage and relational image preserve open subsets. -/
@[expose]
def IsOpenPartialHomeomorphRel (R : _root_.SetRel X Y) : Prop :=
  IsPartialBijection R ∧
    (∀ ⦃U : Set Y⦄, IsOpen U → IsOpen (R.preimage U)) ∧
      (∀ ⦃U : Set X⦄, IsOpen U → IsOpen (R.image U))

/-- Definitional characterization of `PaperLib.SetRel.IsOpenPartialHomeomorphRel`. -/
lemma isOpenPartialHomeomorphRel_def (R : _root_.SetRel X Y) :
    IsOpenPartialHomeomorphRel R =
      (IsPartialBijection R ∧
        (∀ ⦃U : Set Y⦄, IsOpen U → IsOpen (R.preimage U)) ∧
          (∀ ⦃U : Set X⦄, IsOpen U → IsOpen (R.image U))) :=
  rfl

/-- Characterization of `PaperLib.SetRel.IsOpenPartialHomeomorphRel` as a partial bijection
preserving open sets under relational preimage and relational image. -/
@[grind =]
lemma isOpenPartialHomeomorphRel_iff {R : _root_.SetRel X Y} :
    IsOpenPartialHomeomorphRel R ↔
      IsPartialBijection R ∧
        (∀ ⦃U : Set Y⦄, IsOpen U → IsOpen (R.preimage U)) ∧
          (∀ ⦃U : Set X⦄, IsOpen U → IsOpen (R.image U)) :=
  Iff.rfl

/-- The empty relation $\emptyset \subseteq X \times Y$ is an open partial homeomorphism
relation. -/
theorem isOpenPartialHomeomorphRel_empty :
    IsOpenPartialHomeomorphRel (∅ : _root_.SetRel X Y) :=
  ⟨isPartialBijection_empty,
    fun U _ ↦ by simp only [_root_.SetRel.preimage_empty_left]; exact isOpen_empty,
    fun U _ ↦ by simp only [_root_.SetRel.image_empty_left]; exact isOpen_empty⟩

/-- For every open subset $U \subseteq X$, the partial identity $\Delta_U$ is an open partial
homeomorphism relation on $X$. -/
theorem isOpenPartialHomeomorphRel_partialId {U : Set X} (hU : IsOpen U) :
    IsOpenPartialHomeomorphRel (partialId U) :=
  ⟨isPartialBijection_partialId U,
    fun _ hV ↦ by rw [preimage_partialId]; exact hU.inter hV,
    fun _ hV ↦ by rw [image_partialId]; exact hU.inter hV⟩

/-- The diagonal relation $\Delta_X$ (`SetRel.id`) is an open partial homeomorphism relation on
$X$. -/
theorem isOpenPartialHomeomorphRel_id :
    IsOpenPartialHomeomorphRel (_root_.SetRel.id : _root_.SetRel X X) := by
  rw [← partialId_univ]
  exact isOpenPartialHomeomorphRel_partialId isOpen_univ

namespace IsOpenPartialHomeomorphRel

variable {R : _root_.SetRel X Y} {T : _root_.SetRel Y Z}

/-- The domain $\mathrm{dom}(R)$ of an open partial homeomorphism relation is open. -/
theorem isOpen_dom (hR : IsOpenPartialHomeomorphRel R) : IsOpen R.dom := by
  rw [← R.preimage_univ_right]
  exact hR.2.1 isOpen_univ

/-- The range $\mathrm{ran}(R)$ (`SetRel.cod`) of an open partial homeomorphism relation is
open. -/
theorem isOpen_cod (hR : IsOpenPartialHomeomorphRel R) : IsOpen R.cod := by
  rw [← R.image_univ_right]
  exact hR.2.2 isOpen_univ

/-- The relational converse $R^{-1}$ of an open partial homeomorphism relation is an open partial
homeomorphism relation. -/
theorem inv (hR : IsOpenPartialHomeomorphRel R) :
    IsOpenPartialHomeomorphRel R.inv :=
  ⟨hR.1.inv, fun _ hU ↦ by rw [_root_.SetRel.preimage_inv]; exact hR.2.2 hU,
    fun _ hU ↦ by rw [_root_.SetRel.image_inv]; exact hR.2.1 hU⟩

/-- The relational composition $R \circ T$ of open partial homeomorphism relations is an open
partial homeomorphism relation. -/
theorem comp (hR : IsOpenPartialHomeomorphRel R)
    (hT : IsOpenPartialHomeomorphRel T) :
    IsOpenPartialHomeomorphRel (R.comp T) :=
  ⟨hR.1.comp hT.1,
    fun _ hU ↦ by rw [_root_.SetRel.preimage_comp]; exact hR.2.1 (hT.2.1 hU),
    fun _ hU ↦ by rw [_root_.SetRel.image_comp]; exact hT.2.2 (hR.2.2 hU)⟩

/-- Left restriction $\Delta_U \circ R$ of an open partial homeomorphism relation to an open subset
$U \subseteq X$ is an open partial homeomorphism relation. -/
theorem partialId_comp (hR : IsOpenPartialHomeomorphRel R) {U : Set X} (hU : IsOpen U) :
    IsOpenPartialHomeomorphRel ((partialId U).comp R) :=
  (isOpenPartialHomeomorphRel_partialId hU).comp hR

/-- Right restriction $R \circ \Delta_V$ of an open partial homeomorphism relation to an open
subset $V \subseteq Y$ is an open partial homeomorphism relation. -/
theorem comp_partialId (hR : IsOpenPartialHomeomorphRel R) {V : Set Y} (hV : IsOpen V) :
    IsOpenPartialHomeomorphRel (R.comp (partialId V)) :=
  hR.comp (isOpenPartialHomeomorphRel_partialId hV)

end IsOpenPartialHomeomorphRel

end SetRel

namespace OpenPartialHomeomorph

/-- Relational graph $\Gamma(e) = \{(x, y) \in X \times Y \mid x \in \mathrm{source}(e) \land
e(x) = y\}$ of a bundled `OpenPartialHomeomorph` between $X$ and $Y$. -/
@[expose]
def graph (e : _root_.OpenPartialHomeomorph X Y) : _root_.SetRel X Y :=
  {p : X × Y | p.1 ∈ e.source ∧ e p.1 = p.2}

/-- Definitional characterization of `PaperLib.OpenPartialHomeomorph.graph`. -/
lemma graph_def (e : _root_.OpenPartialHomeomorph X Y) :
    graph e = {p : X × Y | p.1 ∈ e.source ∧ e p.1 = p.2} :=
  rfl

/-- A pair `(x, y)` lies in `graph e` if and only if `x ∈ e.source` and `e x = y`. -/
@[simp, grind =]
lemma mem_graph_iff (e : _root_.OpenPartialHomeomorph X Y) {x : X} {y : Y} :
    (x, y) ∈ graph e ↔ x ∈ e.source ∧ e x = y :=
  Iff.rfl

/-- The relational domain of `graph e` equals `e.source`. -/
@[simp, grind =]
lemma graph_dom (e : _root_.OpenPartialHomeomorph X Y) : (graph e).dom = e.source := by
  ext x
  simp

/-- The relational range (`SetRel.cod`) of `graph e` equals `e.target`. -/
@[simp, grind =]
lemma graph_cod (e : _root_.OpenPartialHomeomorph X Y) : (graph e).cod = e.target := by
  ext y
  simp only [_root_.SetRel.mem_cod, mem_graph_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_source hx,
    fun hy ↦ ⟨e.symm y, e.map_target hy, e.right_inv hy⟩⟩

variable (X) in
/-- The relational graph of `OpenPartialHomeomorph.refl X` is `SetRel.id`. -/
@[simp, grind =]
lemma graph_refl : graph (_root_.OpenPartialHomeomorph.refl X) = _root_.SetRel.id := by
  ext ⟨x, y⟩
  simp

/-- The relational graph of `OpenPartialHomeomorph.ofSet U hU` is `PaperLib.SetRel.partialId U`. -/
@[simp, grind =]
lemma graph_ofSet (U : Set X) (hU : IsOpen U) :
    graph (_root_.OpenPartialHomeomorph.ofSet U hU) = SetRel.partialId U := by
  ext ⟨x, y⟩
  simp

/-- The relational graph of `e.symm` equals the converse `(graph e).inv`. -/
@[simp, grind =]
lemma graph_symm (e : _root_.OpenPartialHomeomorph X Y) : graph e.symm = (graph e).inv := by
  ext ⟨y, x⟩
  simp only [mem_graph_iff, _root_.SetRel.mem_inv, _root_.OpenPartialHomeomorph.symm_source]
  exact ⟨fun ⟨hy, hyx⟩ ↦ ⟨hyx ▸ e.map_target hy, by rw [← hyx]; exact e.right_inv hy⟩,
    fun ⟨hx, hxy⟩ ↦ ⟨hxy ▸ e.map_source hx, by rw [← hxy]; exact e.left_inv hx⟩⟩

/-- The relational graph of a composition `e.trans e'` equals the relational composition
$\Gamma(e) \circ \Gamma(e')$. -/
theorem graph_trans (e : _root_.OpenPartialHomeomorph X Y)
    (e' : _root_.OpenPartialHomeomorph Y Z) :
    graph (e.trans e') = (graph e).comp (graph e') := by
  ext ⟨x, z⟩
  simp only [mem_graph_iff, _root_.SetRel.mem_comp, _root_.OpenPartialHomeomorph.trans_source,
    mem_inter_iff, mem_preimage, _root_.OpenPartialHomeomorph.trans_apply]
  exact ⟨fun ⟨⟨hx, hex⟩, hz⟩ ↦ ⟨e x, ⟨hx, rfl⟩, hex, hz⟩,
    fun ⟨_, ⟨hx, rfl⟩, hex, hz⟩ ↦ ⟨⟨hx, hex⟩, hz⟩⟩

/-- Restricting a bundled `OpenPartialHomeomorph` to an open set $U$ via `restrOpen` corresponds to
left relational composition with $\Delta_U$. -/
theorem graph_restrOpen (e : _root_.OpenPartialHomeomorph X Y) (U : Set X) (hU : IsOpen U) :
    graph (e.restrOpen U hU) = (SetRel.partialId U).comp (graph e) := by
  rw [SetRel.partialId_comp]
  ext ⟨x, y⟩
  simp only [mem_graph_iff, _root_.OpenPartialHomeomorph.restrOpen_source, mem_inter_iff,
    _root_.OpenPartialHomeomorph.coe_restrOpen, mem_ofPred_eq]
  exact ⟨fun ⟨⟨hxs, hxU⟩, hxy⟩ ↦ ⟨hxU, hxs, hxy⟩, fun ⟨hxU, hxs, hxy⟩ ↦ ⟨⟨hxs, hxU⟩, hxy⟩⟩

/-- Restricting a bundled `OpenPartialHomeomorph` via `restr` to an open subset $U \subseteq X$
corresponds to left relational composition with $\Delta_U$. -/
theorem graph_restr (e : _root_.OpenPartialHomeomorph X Y) {U : Set X} (hU : IsOpen U) :
    graph (e.restr U) = (SetRel.partialId U).comp (graph e) := by
  rw [SetRel.partialId_comp]
  ext ⟨x, y⟩
  simp only [mem_graph_iff, e.restr_source' U hU, mem_inter_iff,
    _root_.OpenPartialHomeomorph.restr_apply, mem_ofPred_eq]
  exact ⟨fun ⟨⟨hxs, hxU⟩, hxy⟩ ↦ ⟨hxU, hxs, hxy⟩, fun ⟨hxU, hxs, hxy⟩ ↦ ⟨⟨hxs, hxU⟩, hxy⟩⟩

/-- The relational graph of any bundled `OpenPartialHomeomorph` satisfies
`PaperLib.SetRel.IsOpenPartialHomeomorphRel`. -/
theorem isOpenPartialHomeomorphRel_graph (e : _root_.OpenPartialHomeomorph X Y) :
    SetRel.IsOpenPartialHomeomorphRel (graph e) := by
  refine ⟨⟨fun _ _ _ h₁ h₂ ↦ h₁.2.symm.trans h₂.2,
    fun _ _ _ h₁ h₂ ↦ e.injOn h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)⟩, fun U hU ↦ ?_, fun U hU ↦ ?_⟩
  · have h_eq : (graph e).preimage U = e.source ∩ e ⁻¹' U := by
      ext x
      simp only [_root_.SetRel.mem_preimage, mem_graph_iff, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨_, hyU, hx, hxy⟩ ↦ ⟨hx, hxy ▸ hyU⟩, fun ⟨hx, hex⟩ ↦ ⟨e x, hex, hx, rfl⟩⟩
    rw [h_eq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source hU
  · have h_eq : (graph e).image U = e '' (e.source ∩ U) := by
      ext y
      simp only [_root_.SetRel.mem_image, mem_graph_iff, mem_image, mem_inter_iff]
      exact ⟨fun ⟨x, hxU, hxs, hxy⟩ ↦ ⟨x, ⟨hxs, hxU⟩, hxy⟩,
        fun ⟨x, ⟨hxs, hxU⟩, hxy⟩ ↦ ⟨x, hxU, hxs, hxy⟩⟩
    rw [h_eq]
    exact e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left

/-- Two bundled open partial homeomorphisms have equal relational graphs if and only if they are
source-equivalent (`e₁ ≈ e₂`). -/
@[grind =]
theorem graph_eq_graph_iff_eqOnSource {e₁ e₂ : _root_.OpenPartialHomeomorph X Y} :
    graph e₁ = graph e₂ ↔ e₁ ≈ e₂ := by
  refine ⟨fun h ↦ ⟨?_, fun x hx ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← graph_dom e₁, ← graph_dom e₂, h]
  · have hmem : (x, e₁ x) ∈ graph e₂ := h ▸ ⟨hx, rfl⟩
    exact hmem.2.symm
  · ext ⟨x, y⟩
    simp only [mem_graph_iff]
    exact ⟨fun ⟨hx, hxy⟩ ↦ ⟨h.1 ▸ hx, (h.2 hx).symm.trans hxy⟩,
      fun ⟨hx, hxy⟩ ↦ ⟨h.1.symm ▸ hx, (h.2 (h.1.symm ▸ hx)).trans hxy⟩⟩

end OpenPartialHomeomorph

end Relations

section Reconstruction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace SetRel.IsOpenPartialHomeomorphRel

/-- Reconstructs a bundled `OpenPartialHomeomorph X Y` whose graph equals $R$ from an open partial
homeomorphism relation $R \subseteq X \times Y$ under the emptiness-compatibility condition
`IsEmpty X ↔ IsEmpty Y`. -/
noncomputable def toOpenPartialHomeomorph {R : _root_.SetRel X Y}
    (hR : IsOpenPartialHomeomorphRel R) (hXY : IsEmpty X ↔ IsEmpty Y) :
    _root_.OpenPartialHomeomorph X Y where
  toFun x := by
    classical
    exact if hx : x ∈ R.dom then hx.choose else
      (not_isEmpty_iff.mp fun hY ↦ (hXY.mpr hY).false x).some
  invFun y := by
    classical
    exact if hy : y ∈ R.cod then hy.choose else
      (not_isEmpty_iff.mp fun hX ↦ (hXY.mp hX).false y).some
  source := R.dom
  target := R.cod
  map_source' x hx := by
    classical
    simp only [hx, ↓reduceDIte]
    exact ⟨x, hx.choose_spec⟩
  map_target' y hy := by
    classical
    simp only [hy, ↓reduceDIte]
    exact ⟨y, hy.choose_spec⟩
  left_inv' x hx := by
    classical
    have hxy : (x, hx.choose) ∈ R := hx.choose_spec
    have hy : hx.choose ∈ R.cod := ⟨x, hxy⟩
    simp only [hx, hy, ↓reduceDIte]
    exact hR.1.2 hy.choose_spec hxy
  right_inv' y hy := by
    classical
    have hxy : (hy.choose, y) ∈ R := hy.choose_spec
    have hx : hy.choose ∈ R.dom := ⟨y, hxy⟩
    simp only [hy, hx, ↓reduceDIte]
    exact hR.1.1 hx.choose_spec hxy
  open_source := hR.isOpen_dom
  open_target := hR.isOpen_cod
  continuousOn_toFun := by
    classical
    rw [continuousOn_iff']
    intro V hV
    refine ⟨R.preimage V, hR.2.1 hV, ?_⟩
    ext x
    simp only [mem_inter_iff, Set.mem_preimage, _root_.SetRel.mem_preimage]
    refine ⟨fun ⟨hxV, hx⟩ ↦ ?_, fun ⟨⟨y, hyV, hxy⟩, hx⟩ ↦ ⟨?_, hx⟩⟩
    · simp only [hx, ↓reduceDIte] at hxV
      exact ⟨⟨hx.choose, hxV, hx.choose_spec⟩, hx⟩
    · simp only [hx, ↓reduceDIte]
      rwa [hR.1.1 hx.choose_spec hxy]
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff']
    intro U hU
    refine ⟨R.image U, hR.2.2 hU, ?_⟩
    ext y
    simp only [mem_inter_iff, Set.mem_preimage, _root_.SetRel.mem_image]
    refine ⟨fun ⟨hyU, hy⟩ ↦ ?_, fun ⟨⟨x, hxU, hxy⟩, hy⟩ ↦ ⟨?_, hy⟩⟩
    · simp only [hy, ↓reduceDIte] at hyU
      exact ⟨⟨hy.choose, hyU, hy.choose_spec⟩, hy⟩
    · simp only [hy, ↓reduceDIte]
      rwa [hR.1.2 hy.choose_spec hxy]

/-- The source of `hR.toOpenPartialHomeomorph hXY` equals `R.dom`. -/
@[simp, grind =]
lemma toOpenPartialHomeomorph_source {R : _root_.SetRel X Y}
    (hR : IsOpenPartialHomeomorphRel R) (hXY : IsEmpty X ↔ IsEmpty Y) :
    (hR.toOpenPartialHomeomorph hXY).source = R.dom := by
  rfl

/-- The target of `hR.toOpenPartialHomeomorph hXY` equals `R.cod`. -/
@[simp, grind =]
lemma toOpenPartialHomeomorph_target {R : _root_.SetRel X Y}
    (hR : IsOpenPartialHomeomorphRel R) (hXY : IsEmpty X ↔ IsEmpty Y) :
    (hR.toOpenPartialHomeomorph hXY).target = R.cod := by
  rfl

/-- For $x \in \mathrm{dom}(R)$, a pair $(x, y)$ belongs to $R$ if and only if the reconstructed
open partial homeomorphism sends $x$ to $y$. -/
theorem mem_graph_iff_toOpenPartialHomeomorph_apply {R : _root_.SetRel X Y}
    (hR : IsOpenPartialHomeomorphRel R) (hXY : IsEmpty X ↔ IsEmpty Y) {x : X} {y : Y}
    (hx : x ∈ R.dom) :
    (x, y) ∈ R ↔ hR.toOpenPartialHomeomorph hXY x = y := by
  classical
  have hchoose : hR.toOpenPartialHomeomorph hXY x = hx.choose := by
    change (if hx' : x ∈ R.dom then hx'.choose else _) = hx.choose
    simp only [hx, ↓reduceDIte]
  rw [hchoose]
  exact ⟨fun hxy ↦ hR.1.1 hx.choose_spec hxy, fun hy ↦ hy ▸ hx.choose_spec⟩

/-- The relational graph of `hR.toOpenPartialHomeomorph hXY` recovers $R$. -/
@[simp, grind =]
lemma graph_toOpenPartialHomeomorph {R : _root_.SetRel X Y}
    (hR : IsOpenPartialHomeomorphRel R) (hXY : IsEmpty X ↔ IsEmpty Y) :
    OpenPartialHomeomorph.graph (hR.toOpenPartialHomeomorph hXY) = R := by
  ext ⟨x, y⟩
  simp only [OpenPartialHomeomorph.mem_graph_iff, toOpenPartialHomeomorph_source]
  exact ⟨fun ⟨hx, hy⟩ ↦ (hR.mem_graph_iff_toOpenPartialHomeomorph_apply hXY hx).mpr hy,
    fun hxy ↦ ⟨⟨y, hxy⟩, (hR.mem_graph_iff_toOpenPartialHomeomorph_apply hXY ⟨y, hxy⟩).mp hxy⟩⟩

/-- Specialization of `toOpenPartialHomeomorph` to an open partial homeomorphism endorelation
$R \subseteq X \times X$ without any extra emptiness hypothesis. -/
noncomputable def toOpenPartialHomeomorphSelf {R : _root_.SetRel X X}
    (hR : IsOpenPartialHomeomorphRel R) : _root_.OpenPartialHomeomorph X X :=
  hR.toOpenPartialHomeomorph Iff.rfl

/-- Definitional characterization of
`PaperLib.SetRel.IsOpenPartialHomeomorphRel.toOpenPartialHomeomorphSelf`. -/
lemma toOpenPartialHomeomorphSelf_def {R : _root_.SetRel X X}
    (hR : IsOpenPartialHomeomorphRel R) :
    hR.toOpenPartialHomeomorphSelf = hR.toOpenPartialHomeomorph Iff.rfl := by
  rfl

/-- The source of `hR.toOpenPartialHomeomorphSelf` equals `R.dom`. -/
@[simp, grind =]
lemma toOpenPartialHomeomorphSelf_source {R : _root_.SetRel X X}
    (hR : IsOpenPartialHomeomorphRel R) :
    hR.toOpenPartialHomeomorphSelf.source = R.dom := by
  rfl

/-- The target of `hR.toOpenPartialHomeomorphSelf` equals `R.cod`. -/
@[simp, grind =]
lemma toOpenPartialHomeomorphSelf_target {R : _root_.SetRel X X}
    (hR : IsOpenPartialHomeomorphRel R) :
    hR.toOpenPartialHomeomorphSelf.target = R.cod := by
  rfl

/-- The relational graph of `hR.toOpenPartialHomeomorphSelf` recovers $R$. -/
@[simp, grind =]
lemma graph_toOpenPartialHomeomorphSelf {R : _root_.SetRel X X}
    (hR : IsOpenPartialHomeomorphRel R) :
    OpenPartialHomeomorph.graph hR.toOpenPartialHomeomorphSelf = R :=
  hR.graph_toOpenPartialHomeomorph Iff.rfl

end SetRel.IsOpenPartialHomeomorphRel

namespace OpenPartialHomeomorph

/-- Canonical equivalence between the quotient of bundled `OpenPartialHomeomorph X Y` modulo
`OpenPartialHomeomorph.eqOnSourceSetoid` and the subtype of open partial homeomorphism relations
between $X$ and $Y$, when `IsEmpty X ↔ IsEmpty Y`. -/
noncomputable def quotientEqOnSourceEquiv (hXY : IsEmpty X ↔ IsEmpty Y) :
    Quotient (_root_.OpenPartialHomeomorph.eqOnSourceSetoid (X := X) (Y := Y)) ≃
      {R : _root_.SetRel X Y // SetRel.IsOpenPartialHomeomorphRel R} where
  toFun := Quotient.lift (fun e ↦ ⟨graph e, isOpenPartialHomeomorphRel_graph e⟩)
    fun _ _ h ↦ Subtype.ext (graph_eq_graph_iff_eqOnSource.mpr h)
  invFun R := Quotient.mk'' (R.2.toOpenPartialHomeomorph hXY)
  left_inv := Quotient.ind fun e ↦ Quotient.sound
    (graph_eq_graph_iff_eqOnSource.mp
      ((isOpenPartialHomeomorphRel_graph e).graph_toOpenPartialHomeomorph hXY))
  right_inv R := Subtype.ext (R.2.graph_toOpenPartialHomeomorph hXY)

/-- Evaluation of `PaperLib.OpenPartialHomeomorph.quotientEqOnSourceEquiv` on a quotient class
`Quotient.mk'' e`. -/
@[simp, grind =]
lemma quotientEqOnSourceEquiv_mk (hXY : IsEmpty X ↔ IsEmpty Y)
    (e : _root_.OpenPartialHomeomorph X Y) :
    quotientEqOnSourceEquiv hXY (Quotient.mk'' e) =
      ⟨graph e, isOpenPartialHomeomorphRel_graph e⟩ := by
  rfl

/-- Evaluation of the inverse of `PaperLib.OpenPartialHomeomorph.quotientEqOnSourceEquiv` on an
open partial homeomorphism relation. -/
@[simp, grind =]
lemma quotientEqOnSourceEquiv_symm_apply (hXY : IsEmpty X ↔ IsEmpty Y)
    (R : {R : _root_.SetRel X Y // SetRel.IsOpenPartialHomeomorphRel R}) :
    (quotientEqOnSourceEquiv hXY).symm R = Quotient.mk'' (R.2.toOpenPartialHomeomorph hXY) := by
  rfl

end OpenPartialHomeomorph

end Reconstruction

end OpenPartialHomeomorphRelations

section ConcreteWitnesses

namespace SetRel

private lemma negReal_graph_ne_id :
    OpenPartialHomeomorph.graph (Homeomorph.neg ℝ).toOpenPartialHomeomorph ≠ _root_.SetRel.id := by
  intro h
  have hmem : ((1 : ℝ), (-1 : ℝ)) ∈ (_root_.SetRel.id : _root_.SetRel ℝ ℝ) := by
    rw [← h, OpenPartialHomeomorph.mem_graph_iff]
    exact ⟨Set.mem_univ _, by norm_num⟩
  rw [_root_.SetRel.mem_id] at hmem
  norm_num at hmem

/-- Nontrivial off-diagonal non-identity positive witness for `PaperLib.SetRel.IsPartialBijection`
on $\mathbb{R}$ via negation $x \mapsto -x$. -/
theorem exists_nontrivial_isPartialBijection :
    ∃ (X : Type) (_ : Nontrivial X) (R : _root_.SetRel X X) (x y : X) (_ : x ≠ y) (_ : (x, y) ∈ R)
      (_ : R ≠ _root_.SetRel.id), IsPartialBijection R :=
  ⟨ℝ, inferInstance, OpenPartialHomeomorph.graph (Homeomorph.neg ℝ).toOpenPartialHomeomorph, 1, -1,
    by norm_num, ⟨Set.mem_univ _, by norm_num⟩, negReal_graph_ne_id,
    (OpenPartialHomeomorph.isOpenPartialHomeomorphRel_graph
      (Homeomorph.neg ℝ).toOpenPartialHomeomorph).1⟩

/-- Negative witness showing that `PaperLib.SetRel.IsPartialBijection` is not tautological: the
full Cartesian square $\mathbb{R} \times \mathbb{R}$ is not single-valued. -/
theorem not_isPartialBijection_univ_real :
    ¬ IsPartialBijection (Set.univ : _root_.SetRel ℝ ℝ) := by
  intro hbij
  have h01 : (0 : ℝ) = 1 :=
    (isPartialBijection_iff.mp hbij).1 (x := 0) (y₁ := 0) (y₂ := 1) trivial trivial
  exact zero_ne_one h01

/-- Existential negative witness for `PaperLib.SetRel.IsPartialBijection` on a nontrivial type. -/
theorem exists_not_isPartialBijection :
    ∃ (X : Type) (_ : Nontrivial X) (R : _root_.SetRel X X), ¬ IsPartialBijection R :=
  ⟨ℝ, inferInstance, Set.univ, not_isPartialBijection_univ_real⟩

/-- Nontrivial off-diagonal non-identity positive witness for
`PaperLib.SetRel.IsOpenPartialHomeomorphRel` on the non-discrete space $\mathbb{R}$ via negation
$x \mapsto -x$. -/
theorem exists_nontrivial_isOpenPartialHomeomorphRel :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (_ : ¬ DiscreteTopology X)
      (R : _root_.SetRel X X) (x y : X) (_ : x ≠ y) (_ : (x, y) ∈ R)
      (_ : R ≠ _root_.SetRel.id), IsOpenPartialHomeomorphRel R :=
  ⟨ℝ, inferInstance, inferInstance,
    fun h ↦ not_subsingleton ℝ (@DenselyOrdered.subsingleton_of_discreteTopology ℝ _ _ _ _ h),
    OpenPartialHomeomorph.graph (Homeomorph.neg ℝ).toOpenPartialHomeomorph, 1, -1, by norm_num,
    ⟨Set.mem_univ _, by norm_num⟩, negReal_graph_ne_id,
    OpenPartialHomeomorph.isOpenPartialHomeomorphRel_graph
      (Homeomorph.neg ℝ).toOpenPartialHomeomorph⟩

/-- Negative witness showing that `PaperLib.SetRel.IsOpenPartialHomeomorphRel` is strictly stronger
than `PaperLib.SetRel.IsPartialBijection`: the singleton partial identity $\Delta_{\{0\}}$ on
$\mathbb{R}$ is a partial bijection whose domain $\{0\}$ is not open. -/
theorem not_isOpenPartialHomeomorphRel_partialId_singleton_zero :
    ¬ IsOpenPartialHomeomorphRel (partialId ({(0 : ℝ)} : Set ℝ)) := by
  intro hR
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := by
    rw [← dom_partialId ({(0 : ℝ)} : Set ℝ)]
    exact hR.isOpen_dom
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- Existential negative witness showing that `PaperLib.SetRel.IsOpenPartialHomeomorphRel` is
strictly stronger than `PaperLib.SetRel.IsPartialBijection` on a nontrivial non-discrete
topological space. -/
theorem exists_not_isOpenPartialHomeomorphRel :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (_ : ¬ DiscreteTopology X)
      (R : _root_.SetRel X X) (_ : IsPartialBijection R), ¬ IsOpenPartialHomeomorphRel R :=
  ⟨ℝ, inferInstance, inferInstance,
    fun h ↦ not_subsingleton ℝ (@DenselyOrdered.subsingleton_of_discreteTopology ℝ _ _ _ _ h),
    partialId ({(0 : ℝ)} : Set ℝ), isPartialBijection_partialId _,
    not_isOpenPartialHomeomorphRel_partialId_singleton_zero⟩

end SetRel

end ConcreteWitnesses

end PaperLib

end
