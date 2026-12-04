module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.CompactOpen
import TauCeti.AlgebraicTopology.Sphere.Contractible

/-!
# Collapsed Sphere Bundles Over Disks and Radial Indentation

Point-set and homotopy-theoretic infrastructure for **fiber-collapsed products**
$(B \times F) / {\sim_K}$ and **collapsed sphere bundles** $(D^k \times S^m) / {\sim_K}$ over
closed Euclidean disks $D^k \subseteq \mathbb{R}^k$ with sphere fibers $S^m \subseteq
\mathbb{R}^{m+1}$ for all $k, m \in \mathbb{N}$ (including $k = 0$ and $m = 0$).

## Main declarations

- `TauCeti.collapsedProdRel`, `TauCeti.collapsedProdSetoid`, `TauCeti.CollapsedProd`: general
  quotient $(B \times F) / {\sim_K}$ with `mk`, `desc`, `proj`, closed/proper quotient map,
  $T_2$ separation without base compactness, fiber/open trivializations, strong deformation
  retraction lifting, homeomorphism transfer `congr`, and empty-collapse trivialization.
- `TauCeti.closedDisk`, `TauCeti.openDisk`, `TauCeti.unitSphere`, `TauCeti.collapsedSphereRel`,
  `TauCeti.collapsedSphereSetoid`, `TauCeti.CollapsedSphereBundle`,
  `TauCeti.collapsedSphereBundleOpenTriv`: canonical Euclidean carriers.
- `TauCeti.euclideanAppend`, `TauCeti.euclideanSplitLeft`, `TauCeti.euclideanSplitRight`:
  isometric coordinate splitting $\mathbb{R}^{k+n} \cong \mathbb{R}^k \times \mathbb{R}^n$.
- `TauCeti.indentRadius`, `TauCeti.indentMapVal`, `TauCeti.indentMap`, `TauCeti.indentEmbed`,
  `TauCeti.isClosedEmbedding_indentEmbed`: radial indentation and closed embedding into $S^{k+m}$.
- `TauCeti.openIndentComplement`, `TauCeti.openIndentComplementHomeomorph`,
  `TauCeti.collapsedSphereBundleHomeoCompl`, `TauCeti.indentCollarPiece`,
  `TauCeti.indentCollarPieceHomeomorph`: explicit open collar complement
  $(S^{k-1} \setminus K) \times \mathring{D}^{m+1} \simeq_t \Omega_K$ and component decomposition.
- `TauCeti.fullCollapseMap`, `TauCeti.collapsedSphereBundleFullHomeo`: full boundary collapse
  homeomorphism $(D^k \times S^m) / {\sim_{S^{k-1}}} \simeq_t S^{k+m}$.
- `TauCeti.contractibleSpace_sphere_compl_ball`, `TauCeti.contractibleSpace_sphere_sdiff_ball`:
  contractibility of $S(E) \setminus B(p, r)$ for $0 < r \le 2$ with sharpness at $r = 0$, $r > 2$.
- `TauCeti.collapsedSphereBundleTransfer`: disk/polytope transfer and concrete witnesses.
-/

public section
noncomputable section

open Metric Real Set Topology unitInterval

universe u v

namespace TauCeti

private def homeomorphOfBijectiveOpen {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Function.Bijective f) (hc : Continuous f) (ho : IsOpenMap f) : α ≃ₜ β :=
  let e := Equiv.ofBijective f hf
  { toEquiv := e, continuous_toFun := hc
    continuous_invFun := continuous_def.2 fun s hs ↦ by
      have h : e.invFun ⁻¹' s = f '' s := by
        ext y; obtain ⟨x, rfl⟩ := hf.2 y; change e.symm (e x) ∈ s ↔ f x ∈ f '' s
        simp [hf.1.eq_iff]
      rw [h]; exact ho s hs }

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddGroup E] {v : E}
    (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := (sq_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg v])

/-! ### 1. General fiber-collapsed products -/

section CollapsedProdDef

/-- Binary relation on $B \times F$ identifying $(x_1, s_1)$ and $(x_2, s_2)$ whenever $x_1 = x_2$
and either $s_1 = s_2$ or $x_1 \in K$. -/
def collapsedProdRel {B : Type u} {F : Type v} (K : Set B) (p q : B × F) : Prop :=
  p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ∈ K)

theorem collapsedProdRel_def {B : Type u} {F : Type v} (K : Set B) (p q : B × F) :
    collapsedProdRel K p q = (p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ∈ K)) := by rfl

theorem collapsedProdRel_iff_or {B : Type u} {F : Type v} (K : Set B) (p q : B × F) :
    collapsedProdRel K p q ↔ (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.1 ∈ K) := by
  simp only [collapsedProdRel, and_or_left]

/-- Equivalence relation (`Setoid`) on $B \times F$ collapsing fibers over $K \subseteq B$. -/
def collapsedProdSetoid {B : Type u} {F : Type v} (K : Set B) : Setoid (B × F) where
  r := collapsedProdRel K
  iseqv :=
    { refl _ := ⟨rfl, .inl rfl⟩
      symm := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, rfl | hK⟩; exacts [⟨rfl, .inl rfl⟩, ⟨rfl, .inr hK⟩]
      trans := by
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, h₁⟩ ⟨rfl, h₂⟩
        rcases h₁ with rfl | hK; exacts [⟨rfl, h₂⟩, ⟨rfl, .inr hK⟩] }

@[simp]
theorem collapsedProdSetoid_rel_iff {B : Type u} {F : Type v} {K : Set B} {p q : B × F} :
    (collapsedProdSetoid (F := F) K).r p q ↔ collapsedProdRel K p q := by rfl

/-- The **fiber-collapsed product** $(B \times F) / {\sim_K}$, collapsing $\{x\} \times F$ to a
point for every $x \in K$. -/
@[expose]
def CollapsedProd (B : Type u) (F : Type v) (K : Set B) : Type (max u v) :=
  Quotient (collapsedProdSetoid (F := F) K)

end CollapsedProdDef

namespace CollapsedProd
section Basic
variable {B : Type u} {F : Type v} {K : Set B}

instance instTopologicalSpace [TopologicalSpace B] [TopologicalSpace F] :
    TopologicalSpace (CollapsedProd B F K) :=
  inferInstanceAs (TopologicalSpace (Quotient (collapsedProdSetoid (F := F) K)))

/-- Canonical quotient map $q \colon B \times F \twoheadrightarrow (B \times F) / {\sim_K}$. -/
def mk (p : B × F) : CollapsedProd B F K := Quotient.mk (collapsedProdSetoid (F := F) K) p

theorem mk_def (p : B × F) :
    (mk p : CollapsedProd B F K) = Quotient.mk (collapsedProdSetoid (F := F) K) p := by rfl

@[simp, grind =]
theorem mk_eq_mk_iff {p q : B × F} :
    (mk p : CollapsedProd B F K) = mk q ↔ p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ∈ K) := by
  exact Quotient.eq (r := collapsedProdSetoid (F := F) K) (x := p) (y := q)

theorem mk_eq_of_mem {x : B} (hx : x ∈ K) (s₁ s₂ : F) :
    (mk (x, s₁) : CollapsedProd B F K) = mk (x, s₂) := mk_eq_mk_iff.2 ⟨rfl, .inr hx⟩

@[elab_as_elim]
theorem inductionOn {motive : CollapsedProd B F K → Prop} (z : CollapsedProd B F K)
    (h : ∀ p : B × F, motive (mk p)) : motive z := Quotient.inductionOn z h

theorem mk_surjective : Function.Surjective (mk : B × F → CollapsedProd B F K) :=
  Quotient.mk_surjective

/-- Universal descent from `B × F` to `CollapsedProd B F K`. -/
def desc {Z : Sort*} (f : B × F → Z) (hf : ∀ x ∈ K, ∀ s₁ s₂ : F, f (x, s₁) = f (x, s₂)) :
    CollapsedProd B F K → Z :=
  Quotient.lift f fun ⟨x₁, s₁⟩ ⟨_, s₂⟩ ⟨hx, hs⟩ ↦ by
    cases hx; rcases hs with rfl | hxK; exacts [rfl, hf x₁ hxK s₁ s₂]

@[simp, grind =]
theorem desc_mk {Z : Sort*} (f : B × F → Z)
    (hf : ∀ x ∈ K, ∀ s₁ s₂ : F, f (x, s₁) = f (x, s₂)) (p : B × F) :
    desc f hf (mk p) = f p := by rfl

/-- Base projection $\pi \colon (B \times F) / {\sim_K} \to B$. -/
def proj : CollapsedProd B F K → B := desc Prod.fst fun _ _ _ _ ↦ rfl

@[simp, grind =]
theorem proj_mk (p : B × F) : proj (mk p : CollapsedProd B F K) = p.1 := by rfl

theorem surjective_proj [Nonempty F] : Function.Surjective (proj : CollapsedProd B F K → B) :=
  fun x ↦ let ⟨s₀⟩ := ‹Nonempty F›; ⟨mk (x, s₀), proj_mk _⟩

@[simp]
theorem preimage_mk_proj (s : Set B) :
    (mk : B × F → CollapsedProd B F K) ⁻¹' (proj ⁻¹' s) = s ×ˢ univ := by ext ⟨_, _⟩; simp

/-- Over any point `x ∈ K`, the fiber `proj ⁻¹' {x}` is a subsingleton. -/
theorem subsingleton_fiber_of_mem {x : B} (hx : x ∈ K) :
    Subsingleton {z : CollapsedProd B F K // proj z = x} :=
  ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ Subtype.ext <| by
    induction z₁ using inductionOn with | h p₁ =>
    induction z₂ using inductionOn with | h p₂ =>
    rcases p₁ with ⟨x₁, s₁⟩; rcases p₂ with ⟨x₂, s₂⟩
    simp only [proj_mk] at hz₁ hz₂; subst hz₁; subst hz₂; exact mk_eq_of_mem hx s₁ s₂⟩

/-- Over any point `x ∈ K`, the fiber `proj ⁻¹' {x}` is `Unique` when `F` is nonempty. -/
@[instance_reducible]
def uniqueFiberOfMem [Nonempty F] {x : B} (hx : x ∈ K) :
    Unique {z : CollapsedProd B F K // proj z = x} :=
  { default := ⟨mk (x, Classical.arbitrary F), proj_mk _⟩
    uniq := fun z ↦ (subsingleton_fiber_of_mem hx).elim z _ }

theorem openCover_eq_univ {V : Set B} (hKV : K ⊆ V) :
    (proj : CollapsedProd B F K → B) ⁻¹' Kᶜ ∪ proj ⁻¹' V = univ := by
  ext z; simp only [mem_union, mem_preimage, mem_compl_iff, mem_univ, iff_true]
  by_cases h : proj z ∈ K; exacts [.inr (hKV h), .inl h]

theorem openCover_inter_eq (V : Set B) :
    (proj : CollapsedProd B F K → B) ⁻¹' Kᶜ ∩ proj ⁻¹' V = proj ⁻¹' (V \ K) := by
  ext z; simp [and_comm]

section Topology
variable [TopologicalSpace B] [TopologicalSpace F]

theorem isQuotientMap_mk : IsQuotientMap (mk : B × F → CollapsedProd B F K) :=
  isQuotientMap_quotient_mk'

theorem continuous_mk : Continuous (mk : B × F → CollapsedProd B F K) := continuous_quotient_mk'

theorem continuous_desc {Z : Type*} [TopologicalSpace Z] {f : B × F → Z}
    (hf : ∀ x ∈ K, ∀ s₁ s₂ : F, f (x, s₁) = f (x, s₂)) (hcont : Continuous f) :
    Continuous (desc f hf) := hcont.quotient_lift _

theorem continuous_proj : Continuous (proj : CollapsedProd B F K → B) :=
  continuous_desc _ continuous_fst

instance instCompactSpace [CompactSpace B] [CompactSpace F] :
    CompactSpace (CollapsedProd B F K) :=
  ⟨by rw [← mk_surjective.range_eq]; exact isCompact_range continuous_mk⟩

/-- The quotient map `mk` is a closed map whenever `F` is compact and `K` is closed. -/
theorem isClosedMap_mk [CompactSpace F] (hK : IsClosed K) :
    IsClosedMap (mk : B × F → CollapsedProd B F K) := by
  intro C hC; rw [← isQuotientMap_mk.isClosed_preimage]
  have hpre : (mk : B × F → CollapsedProd B F K) ⁻¹' (mk '' C) =
      C ∪ ((K ∩ Prod.fst '' C) ×ˢ univ) := by
    ext ⟨x, s⟩; refine ⟨?_, ?_⟩
    · rintro ⟨⟨x', s'⟩, hm, heq⟩; rcases mk_eq_mk_iff.1 heq with ⟨rfl, rfl | hxK⟩
      exacts [.inl hm, .inr ⟨⟨hxK, ⟨(x', s'), hm, rfl⟩⟩, trivial⟩]
    · rintro (hm | ⟨⟨hxK, ⟨⟨x', s'⟩, hm, rfl⟩⟩, _⟩)
      exacts [⟨(x, s), hm, rfl⟩, ⟨(x', s'), hm, mk_eq_of_mem hxK s' s⟩]
  rw [hpre]; exact hC.union ((hK.inter (isClosedMap_fst_of_compactSpace C hC)).prod isClosed_univ)

/-- The quotient map `mk` is a proper map whenever `F` is compact and `K` is closed. -/
theorem isProperMap_mk [CompactSpace F] (hK : IsClosed K) :
    IsProperMap (mk : B × F → CollapsedProd B F K) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_mk, isClosedMap_mk hK, fun z ↦ ?_⟩
  induction z using inductionOn with | h p =>
  rcases p with ⟨x, s⟩
  by_cases hx : x ∈ K
  · have hpre : (mk : B × F → CollapsedProd B F K) ⁻¹' {mk (x, s)} = {x} ×ˢ univ := by
      ext ⟨_, _⟩; simp only [mem_preimage, mem_singleton_iff, mk_eq_mk_iff, mem_prod, mem_univ,
        and_true]; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, .inr (h ▸ hx)⟩⟩
    rw [hpre]; exact isCompact_singleton.prod isCompact_univ
  · have hpre : (mk : B × F → CollapsedProd B F K) ⁻¹' {mk (x, s)} = {(x, s)} := by
      ext ⟨_, _⟩; simp only [mem_preimage, mem_singleton_iff, mk_eq_mk_iff, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_right (h1 ▸ hx)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, .inl h2⟩⟩
    rw [hpre]; exact isCompact_singleton

private theorem isOpen_mk_image_of_disjoint {W : Set (B × F)} (hW : IsOpen W)
    (hdisj : ∀ p ∈ W, p.1 ∉ K) : IsOpen ((mk : B × F → CollapsedProd B F K) '' W) := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  have hpre : (mk : B × F → CollapsedProd B F K) ⁻¹' (mk '' W) = W := by
    ext ⟨x, s⟩; refine ⟨?_, fun h ↦ ⟨(x, s), h, rfl⟩⟩
    rintro ⟨⟨x', s'⟩, hm, heq⟩; rcases mk_eq_mk_iff.1 heq with ⟨rfl, rfl | hxK⟩
    exacts [hm, False.elim (hdisj (x', s') hm hxK)]
  rw [hpre]; exact hW

/-- `CollapsedProd B F K` is Hausdorff (`T2Space`) whenever `B` and `F` are Hausdorff and `K` is
closed (with no compactness assumption on `B` or `F`). -/
theorem t2Space_of_isClosed [T2Space B] [T2Space F] (hK : IsClosed K) :
    T2Space (CollapsedProd B F K) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  induction z₁ using inductionOn with | h p₁ =>
  induction z₂ using inductionOn with | h p₂ =>
  rcases p₁ with ⟨x₁, s₁⟩; rcases p₂ with ⟨x₂, s₂⟩
  by_cases hx : x₁ = x₂
  · subst hx; have hxK : x₁ ∉ K := fun h ↦ hne (mk_eq_of_mem h s₁ s₂)
    obtain ⟨W₁, W₂, hW₁, hW₂, hs₁, hs₂, hd⟩ :=
      t2_separation (show s₁ ≠ s₂ from fun h ↦ hne (by rw [h]))
    refine ⟨mk '' (Kᶜ ×ˢ W₁), mk '' (Kᶜ ×ˢ W₂),
      isOpen_mk_image_of_disjoint (hK.isOpen_compl.prod hW₁) (fun _ hp ↦ hp.1),
      isOpen_mk_image_of_disjoint (hK.isOpen_compl.prod hW₂) (fun _ hp ↦ hp.1),
      ⟨(x₁, s₁), ⟨hxK, hs₁⟩, rfl⟩, ⟨(x₁, s₂), ⟨hxK, hs₂⟩, rfl⟩, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨⟨_, _⟩, ⟨_, ht₁⟩, rfl⟩ ⟨⟨_, _⟩, ⟨hy₂, ht₂⟩, heq⟩
    rcases mk_eq_mk_iff.1 heq with ⟨rfl, rfl | hyK⟩
    exacts [Set.disjoint_left.1 hd ht₁ ht₂, hy₂ hyK]
  · obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hd⟩ := t2_separation hx
    exact ⟨proj ⁻¹' U₁, proj ⁻¹' U₂, hU₁.preimage continuous_proj, hU₂.preimage continuous_proj,
      hx₁, hx₂, hd.preimage proj⟩

/-- The collapsed locus `proj ⁻¹' K` is canonically homeomorphic to `K` when `F` is nonempty. -/
def preimageCollapseHomeomorph [Nonempty F] :
    ↥((proj : CollapsedProd B F K → B) ⁻¹' K) ≃ₜ K := by
  let s₀ : F := Classical.arbitrary F
  exact
    { toFun := fun z ↦ ⟨proj z.1, z.2⟩
      invFun := fun x ↦ ⟨mk (x.1, s₀), by rw [mem_preimage, proj_mk]; exact x.2⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        induction z using inductionOn with | h p =>
        rcases p with ⟨x, s⟩; exact mk_eq_of_mem (by simpa [proj_mk] using hz) s₀ s
      right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun := (continuous_proj.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_mk.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk
          fun x ↦ by simp [x.2] }

@[simp, grind =]
theorem preimageCollapseHomeomorph_apply [Nonempty F]
    (z : ↥((proj : CollapsedProd B F K → B) ⁻¹' K)) :
    (preimageCollapseHomeomorph z : B) = proj z.1 := by rfl

/-- Over any open set `U ⊆ B` disjoint from `K`, `proj ⁻¹' U` is homeomorphic to `U × F`. -/
def preimageOpenHomeomorph {U : Set B} (hU : IsOpen U) (hdisj : Disjoint U K) :
    ↥U × F ≃ₜ ↥((proj : CollapsedProd B F K → B) ⁻¹' U) := by
  let f : ↥U × F → ↥((proj : CollapsedProd B F K → B) ⁻¹' U) :=
    fun p ↦ ⟨mk (p.1.1, p.2), by rw [mem_preimage, proj_mk]; exact p.1.2⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun ⟨⟨_, hx₁⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      rcases mk_eq_mk_iff.1 (congrArg Subtype.val h) with ⟨rfl, rfl | hxK⟩
      exacts [rfl, False.elim (Set.disjoint_left.1 hdisj hx₁ hxK)],
     fun ⟨z, hz⟩ ↦ by
      induction z using inductionOn with | h p => exact ⟨(⟨p.1, by simpa using hz⟩, p.2), rfl⟩⟩
  have hf_open : IsOpenMap f := fun W hW ↦ by
    rw [isOpen_induced_iff]
    let emb : ↥U × F → B × F := Prod.map Subtype.val id
    have hemb : IsOpenEmbedding emb := hU.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    refine ⟨mk '' (emb '' W), isOpen_mk_image_of_disjoint (hemb.isOpenMap W hW)
      (by rintro _ ⟨⟨⟨_, hx⟩, _⟩, _, rfl⟩ hxK; exact Set.disjoint_left.1 hdisj hx hxK), ?_⟩
    ext ⟨z, hz⟩; induction z using inductionOn with | h p =>
    rcases p with ⟨x, s⟩; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨⟨y, hy⟩, t⟩, hm, rfl⟩, heq⟩; rcases mk_eq_mk_iff.1 heq with ⟨rfl, rfl | hyK⟩
      exacts [⟨(⟨y, hy⟩, t), hm, rfl⟩, False.elim (Set.disjoint_left.1 hdisj hy hyK)]
    · rintro ⟨⟨⟨y, hy⟩, t⟩, hm, heq⟩
      rcases mk_eq_mk_iff.1 (congrArg Subtype.val heq) with ⟨rfl, rfl | hyK⟩
      exacts [⟨(y, t), ⟨(⟨y, hy⟩, t), hm, rfl⟩, rfl⟩, False.elim (Set.disjoint_left.1 hdisj hy hyK)]
  exact homeomorphOfBijectiveOpen hf_bij ((continuous_mk.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _) hf_open

@[simp, grind =]
theorem preimageOpenHomeomorph_apply {U : Set B} (hU : IsOpen U) (hdisj : Disjoint U K)
    (p : ↥U × F) : (preimageOpenHomeomorph (F := F) hU hdisj p).1 = mk (p.1.1, p.2) := by rfl

/-- Over the uncollapsed open complement `Kᶜ` (when `K` is closed), `proj ⁻¹' Kᶜ ≃ₜ Kᶜ × F`. -/
def preimageComplHomeomorph (hK : IsClosed K) :
    ↥(Kᶜ) × F ≃ₜ ↥((proj : CollapsedProd B F K → B) ⁻¹' Kᶜ) :=
  preimageOpenHomeomorph hK.isOpen_compl disjoint_compl_left

@[grind =]
theorem preimageComplHomeomorph_apply (hK : IsClosed K) (p : ↥(Kᶜ) × F) :
    (preimageComplHomeomorph (F := F) hK p).1 = mk (p.1.1, p.2) := by rfl

/-- Over any point `x ∉ K` (with `K` closed), the fiber `{z // proj z = x}` is homeomorphic to
`F`. -/
def fiberHomeomorphOfNotMem (hK : IsClosed K) {x : B} (hx : x ∉ K) :
    {z : CollapsedProd B F K // proj z = x} ≃ₜ F := by
  let e := preimageComplHomeomorph (F := F) hK
  exact
    { toFun := fun z ↦ (e.symm ⟨z.1, by rw [mem_preimage, z.2]; exact hx⟩).2
      invFun := fun s ↦ ⟨mk (x, s), proj_mk _⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        induction z using inductionOn with | h p =>
        rcases p with ⟨x', s'⟩; simp only [proj_mk] at hz; subst hz
        have hmem : (⟨mk (x', s'), by rw [mem_preimage, proj_mk]; exact hx⟩ :
            ↥((proj : CollapsedProd B F K → B) ⁻¹' Kᶜ)) = e (⟨x', hx⟩, s') :=
          Subtype.ext (preimageComplHomeomorph_apply hK (⟨x', hx⟩, s')).symm
        dsimp only; rw [hmem, e.symm_apply_apply]
      right_inv := fun s ↦ by
        have hmem : (⟨mk (x, s), by rw [mem_preimage, proj_mk]; exact hx⟩ :
            ↥((proj : CollapsedProd B F K → B) ⁻¹' Kᶜ)) = e (⟨x, hx⟩, s) :=
          Subtype.ext (preimageComplHomeomorph_apply hK (⟨x, hx⟩, s)).symm
        dsimp only; rw [hmem, e.symm_apply_apply]
      continuous_toFun := continuous_snd.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun z ↦ by rw [mem_preimage, z.2]; exact hx))
      continuous_invFun :=
        (continuous_mk.comp (continuous_const.prodMk continuous_id)).subtype_mk _ }

@[simp, grind =]
theorem fiberHomeomorphOfNotMem_symm_apply (hK : IsClosed K) {x : B} (hx : x ∉ K) (s : F) :
    ((fiberHomeomorphOfNotMem (F := F) hK hx).symm s).1 = mk (x, s) := by rfl

/-- For closed `K` and open `V`, `(proj ⁻¹' Kᶜ) ∩ (proj ⁻¹' V)` is homeomorphic to `(V \ K) × F`. -/
def openCoverInterHomeomorph (hK : IsClosed K) {V : Set B} (hV : IsOpen V) :
    ↥(V \ K) × F ≃ₜ ↥((proj : CollapsedProd B F K → B) ⁻¹' Kᶜ ∩ proj ⁻¹' V) :=
  (preimageOpenHomeomorph (hV.sdiff hK) disjoint_sdiff_self_left).trans
    (Homeomorph.setCongr (openCover_inter_eq V).symm)

/-- Restriction of `mk` to `V × F → proj ⁻¹' V` is a quotient map whenever `V` is open. -/
theorem isQuotientMap_mk_restrict {V : Set B} (hV : IsOpen V) :
    IsQuotientMap (fun p : ↥V × F ↦
      (⟨mk (p.1.1, p.2), by rw [mem_preimage, proj_mk]; exact p.1.2⟩ :
        ↥((proj : CollapsedProd B F K → B) ⁻¹' V))) := by
  have h1 := isQuotientMap_mk.restrictPreimage_isOpen
    (hV.preimage (continuous_proj (B := B) (F := F) (K := K)))
  let e : ↥V × F ≃ₜ ↥((mk : B × F → CollapsedProd B F K) ⁻¹' (proj ⁻¹' V)) :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2), by rw [mem_preimage, mem_preimage, proj_mk]; exact p.1.2⟩
      invFun := fun q ↦ (⟨q.1.1, by simpa using q.2⟩, q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk
          fun p ↦ by simp [p.1.2]
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk
        fun q ↦ by simpa using q.2).prodMk (continuous_snd.comp continuous_subtype_val) }
  exact h1.comp e.isQuotientMap

/-- Lift a continuous homotopy `H : I × V → V` preserving `K` to `proj ⁻¹' V` when `V` is open. -/
def liftHomotopy {V : Set B} (hV : IsOpen V) (H : C(I × ↥V, ↥V))
    (hK_pres : ∀ (t : I) (x : ↥V), (x : B) ∈ K → (H (t, x) : B) ∈ K) :
    C(I × ↥((proj : CollapsedProd B F K → B) ⁻¹' V),
      ↥((proj : CollapsedProd B F K → B) ⁻¹' V)) where
  toFun p := by
    classical
    exact desc (fun q : B × F ↦
      if hq : q.1 ∈ V then
        (⟨mk ((H (p.1, ⟨q.1, hq⟩) : B), q.2), by simp [(H (p.1, ⟨q.1, hq⟩)).2]⟩ :
          ↥((proj : CollapsedProd B F K → B) ⁻¹' V))
      else p.2)
      (fun x hx s₁ s₂ ↦ by
        by_cases hxV : x ∈ V
        · simp only [hxV, ↓reduceDIte]
          exact Subtype.ext (mk_eq_of_mem (hK_pres p.1 ⟨x, hxV⟩ hx) s₁ s₂)
        · simp only [hxV, ↓reduceDIte]) p.2.1
  continuous_toFun := by
    classical
    refine (isQuotientMap_mk_restrict (K := K) (F := F) hV).continuous_lift_prod_right ?_
    have hfun : Continuous (fun p : I × (↥V × F) ↦
        (⟨mk ((H (p.1, p.2.1) : B), p.2.2), by simp [(H (p.1, p.2.1)).2]⟩ :
          ↥((proj : CollapsedProd B F K → B) ⁻¹' V))) :=
      (continuous_mk.comp ((continuous_subtype_val.comp (H.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))).subtype_mk _
    exact hfun.congr fun ⟨_, ⟨_, hx⟩, _⟩ ↦ by simp [desc_mk, hx]

@[simp, grind =]
theorem liftHomotopy_mk {V : Set B} (hV : IsOpen V) (H : C(I × ↥V, ↥V))
    (hK_pres : ∀ (t : I) (x : ↥V), (x : B) ∈ K → (H (t, x) : B) ∈ K)
    (t : I) (x : ↥V) (s : F) :
    liftHomotopy hV H hK_pres (t, ⟨mk (x.1, s), by simp [x.2]⟩) =
      ⟨mk ((H (t, x) : B), s), by simp [(H (t, x)).2]⟩ := by
  classical simp [liftHomotopy, desc_mk, x.2]

theorem liftHomotopy_zero {V : Set B} (hV : IsOpen V) (H : C(I × ↥V, ↥V))
    (hK_pres : ∀ (t : I) (x : ↥V), (x : B) ∈ K → (H (t, x) : B) ∈ K)
    (h0 : ∀ x : ↥V, H (0, x) = x) (z : ↥((proj : CollapsedProd B F K → B) ⁻¹' V)) :
    liftHomotopy hV H hK_pres (0, z) = z := by
  rcases z with ⟨z, hz⟩; induction z using inductionOn with | h p =>
  rcases p with ⟨x, s⟩
  have h := congrArg Subtype.val
    (liftHomotopy_mk (F := F) hV H hK_pres 0 ⟨x, by simpa using hz⟩ s)
  exact Subtype.ext (by simpa [h0] using h)

theorem liftHomotopy_fixed {V : Set B} (hV : IsOpen V) (H : C(I × ↥V, ↥V))
    (hfix : ∀ (t : I) (x : ↥V), (x : B) ∈ K → H (t, x) = x)
    (t : I) (z : ↥((proj : CollapsedProd B F K → B) ⁻¹' V)) (hzK : proj z.1 ∈ K) :
    liftHomotopy hV H (fun t x hx ↦ (hfix t x hx).symm ▸ hx) (t, z) = z := by
  rcases z with ⟨z, hz⟩; induction z using inductionOn with | h p =>
  rcases p with ⟨x, s⟩
  have h := congrArg Subtype.val (liftHomotopy_mk (F := F) hV H
    (fun t x hx ↦ (hfix t x hx).symm ▸ hx) t ⟨x, by simpa using hz⟩ s)
  exact Subtype.ext (by simpa [hfix t ⟨x, by simpa using hz⟩ (by simpa using hzK)] using h)

/-- If an open neighborhood `V ⊇ K` strongly deformation retracts onto `K`, then `proj ⁻¹' V` is
homotopy equivalent to `K` (when `F` is nonempty). -/
def homotopyEquivOfStrongDeformationRetract [Nonempty F] {V : Set B} (hV : IsOpen V)
    (hKV : K ⊆ V) (H : C(I × ↥V, ↥V)) (h0 : ∀ x : ↥V, H (0, x) = x)
    (h1 : ∀ x : ↥V, (H (1, x) : B) ∈ K)
    (hfix : ∀ (t : I) (x : ↥V), (x : B) ∈ K → H (t, x) = x) :
    ContinuousMap.HomotopyEquiv ↥((proj : CollapsedProd B F K → B) ⁻¹' V) ↥K := by
  let s₀ : F := Classical.arbitrary F
  have hKp : ∀ (t : I) (x : ↥V), (x : B) ∈ K → (H (t, x) : B) ∈ K :=
    fun t x hx ↦ (hfix t x hx).symm ▸ hx
  let Ht := liftHomotopy (F := F) hV H hKp
  let toFun : C(↥((proj : CollapsedProd B F K → B) ⁻¹' V), ↥K) :=
    ⟨fun z ↦ ⟨(H (1, ⟨proj z.1, z.2⟩) : B), h1 ⟨proj z.1, z.2⟩⟩,
     (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk
       ((continuous_proj.comp continuous_subtype_val).subtype_mk fun z ↦ z.2)))).subtype_mk _⟩
  let invFun : C(↥K, ↥((proj : CollapsedProd B F K → B) ⁻¹' V)) :=
    ⟨fun x ↦ ⟨mk (x.1, s₀), by rw [mem_preimage, proj_mk]; exact hKV x.2⟩,
     (continuous_mk.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk
       fun x ↦ by simp [hKV x.2]⟩
  exact
    { toFun := toFun, invFun := invFun
      left_inv := ⟨{
        toFun := fun p ↦ Ht (unitInterval.symm p.1, p.2)
        continuous_toFun := Ht.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun ⟨z, hz⟩ ↦ by
          induction z using inductionOn with | h p =>
          rcases p with ⟨x, s⟩; have hxv : x ∈ V := by simpa using hz
          have h := congrArg Subtype.val (liftHomotopy_mk (F := F) hV H hKp 1 ⟨x, hxv⟩ s)
          apply Subtype.ext
          change (Ht (unitInterval.symm 0, ⟨mk (x, s), hz⟩)).1 =
            mk ((H (1, ⟨proj (mk (x, s)), hz⟩) : B), s₀)
          rw [unitInterval.symm_zero]; dsimp only [Ht]
          rw [show (⟨mk (x, s), hz⟩ : ↥((proj : CollapsedProd B F K → B) ⁻¹' V)) =
              ⟨mk ((⟨x, hxv⟩ : ↥V).1, s), by simp [hxv]⟩ from rfl, h]
          simp only [proj_mk]; exact mk_eq_of_mem (h1 ⟨x, hxv⟩) s s₀
        map_one_left := fun z ↦ by
          change Ht (unitInterval.symm 1, z) = z; rw [unitInterval.symm_one]
          exact liftHomotopy_zero hV H hKp h0 z }⟩
      right_inv := ⟨{
        toFun := fun p ↦ p.2, continuous_toFun := continuous_snd
        map_zero_left := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          simp only [ContinuousMap.comp_apply, toFun, invFun, ContinuousMap.coe_mk, proj_mk]
          exact (congrArg Subtype.val (hfix 1 ⟨x, hKV hx⟩ hx)).symm
        map_one_left := fun _ ↦ rfl }⟩ }

/-- Functorial homeomorphism induced by base and fiber homeomorphisms preserving `K`. -/
def congr {B₁ B₂ F₁ F₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace F₁] [TopologicalSpace F₂] {K₁ : Set B₁} {K₂ : Set B₂}
    (φ : B₁ ≃ₜ B₂) (ψ : F₁ ≃ₜ F₂) (hK : ∀ x, x ∈ K₁ ↔ φ x ∈ K₂) :
    CollapsedProd B₁ F₁ K₁ ≃ₜ CollapsedProd B₂ F₂ K₂ :=
  { toFun := desc (fun p ↦ mk (φ p.1, ψ p.2))
      (fun x hx s₁ s₂ ↦ mk_eq_of_mem ((hK x).1 hx) (ψ s₁) (ψ s₂))
    invFun := desc (fun q ↦ mk (φ.symm q.1, ψ.symm q.2))
      (fun y hy t₁ t₂ ↦
        mk_eq_of_mem ((hK (φ.symm y)).2 (by simpa using hy)) (ψ.symm t₁) (ψ.symm t₂))
    left_inv := fun z ↦ by induction z using inductionOn with | h p => simp
    right_inv := fun z ↦ by induction z using inductionOn with | h q => simp
    continuous_toFun := continuous_desc _ (continuous_mk.comp
      ((φ.continuous.comp continuous_fst).prodMk (ψ.continuous.comp continuous_snd)))
    continuous_invFun := continuous_desc _ (continuous_mk.comp
      ((φ.symm.continuous.comp continuous_fst).prodMk (ψ.symm.continuous.comp continuous_snd))) }

@[simp, grind =]
theorem congr_mk {B₁ B₂ F₁ F₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace F₁] [TopologicalSpace F₂] {K₁ : Set B₁} {K₂ : Set B₂}
    (φ : B₁ ≃ₜ B₂) (ψ : F₁ ≃ₜ F₂) (hK : ∀ x, x ∈ K₁ ↔ φ x ∈ K₂) (p : B₁ × F₁) :
    congr φ ψ hK (mk p) = mk (φ p.1, ψ p.2) := by rfl

/-- When `K = ∅`, `CollapsedProd B F ∅` is homeomorphic to `B × F`. -/
def homeomorphProdOfEmpty : CollapsedProd B F (∅ : Set B) ≃ₜ B × F :=
  { toFun := desc id (fun _ hx _ _ ↦ False.elim hx), invFun := mk
    left_inv := fun z ↦ by induction z using inductionOn with | h p => rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_desc _ continuous_id, continuous_invFun := continuous_mk }

@[simp, grind =]
theorem homeomorphProdOfEmpty_mk (p : B × F) :
    homeomorphProdOfEmpty (mk p : CollapsedProd B F ∅) = p := by rfl

end Topology
end Basic
end CollapsedProd

/-! ### 2. Canonical Euclidean carriers and isometric coordinate split -/

section EuclideanCarriers

/-- Closed unit disk $D^k = \overline{B}(0, 1) \subseteq \mathbb{R}^k$. -/
abbrev closedDisk (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  closedBall (0 : EuclideanSpace ℝ (Fin k)) 1

/-- Open unit disk $\mathring{D}^k = B(0, 1) \subseteq \mathbb{R}^k$. -/
abbrev openDisk (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  ball (0 : EuclideanSpace ℝ (Fin k)) 1

/-- Unit sphere $S^{k-1} = S(0, 1) \subseteq \mathbb{R}^k$ (empty when $k = 0$). -/
abbrev unitSphere (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  sphere (0 : EuclideanSpace ℝ (Fin k)) 1

/-- Equivalence relation on $D^k \times S^m$ collapsing each sphere fiber over $x \in K$. -/
abbrev collapsedSphereRel (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k)))
    (p q : closedDisk k × unitSphere (m + 1)) : Prop := collapsedProdRel (Subtype.val ⁻¹' K) p q

/-- Setoid on $D^k \times S^m$ collapsing each sphere fiber over $x \in K$. -/
abbrev collapsedSphereSetoid (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k))) :
    Setoid (closedDisk k × unitSphere (m + 1)) := collapsedProdSetoid (Subtype.val ⁻¹' K)

/-- The **collapsed sphere bundle** $(D^k \times S^m) / {\sim_K}$ over $D^k$. -/
abbrev CollapsedSphereBundle (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k))) : Type :=
  CollapsedProd (closedDisk k) (unitSphere (m + 1)) (Subtype.val ⁻¹' K)

/-- Canonical basepoint $e_0 = (1, 0, \dots, 0) \in S^m \subseteq \mathbb{R}^{m+1}$. -/
def unitSphereBasepoint (m : ℕ) : unitSphere (m + 1) :=
  ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩

instance instNonemptyUnitSphere (m : ℕ) : Nonempty (unitSphere (m + 1)) :=
  ⟨unitSphereBasepoint m⟩

/-- Open subspace trivialization of `CollapsedSphereBundle k m K` over `closedDisk k \ K`. -/
def collapsedSphereBundleOpenTriv (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsClosed K) :
    ↥(closedDisk k \ K) × unitSphere (m + 1) ≃ₜ
      ↥((CollapsedProd.proj : CollapsedSphereBundle k m K → closedDisk k) ⁻¹'
        (Subtype.val ⁻¹' K)ᶜ) :=
  let eBase : ↥(closedDisk k \ K) ≃ₜ ↥((Subtype.val ⁻¹' K : Set (closedDisk k))ᶜ) :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  (eBase.prodCongr (Homeomorph.refl _)).trans
    (CollapsedProd.preimageComplHomeomorph (hK.preimage continuous_subtype_val))

/-- Concatenate vectors in $\mathbb{R}^k$ and $\mathbb{R}^n$ into $\mathbb{R}^{k+n}$. -/
def euclideanAppend (k n : ℕ) (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (k + n)) := WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y))

/-- Left projection $\mathbb{R}^{k+n} \to \mathbb{R}^k$. -/
def euclideanSplitLeft (k n : ℕ) (z : EuclideanSpace ℝ (Fin (k + n))) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ z (Fin.castAdd n i)

/-- Right projection $\mathbb{R}^{k+n} \to \mathbb{R}^n$. -/
def euclideanSplitRight (k n : ℕ) (z : EuclideanSpace ℝ (Fin (k + n))) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ z (Fin.natAdd k j)

@[simp, grind =]
theorem euclideanAppend_castAdd (k n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    euclideanAppend k n x y (Fin.castAdd n i) = x i := by simp [euclideanAppend, Fin.append_left]

@[simp, grind =]
theorem euclideanAppend_natAdd (k n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    euclideanAppend k n x y (Fin.natAdd k j) = y j := by simp [euclideanAppend, Fin.append_right]

@[simp, grind =]
theorem euclideanSplitLeft_euclideanAppend (k n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin n)) :
    euclideanSplitLeft k n (euclideanAppend k n x y) = x := by ext i; simp [euclideanSplitLeft]

@[simp, grind =]
theorem euclideanSplitRight_euclideanAppend (k n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin n)) :
    euclideanSplitRight k n (euclideanAppend k n x y) = y := by ext j; simp [euclideanSplitRight]

@[simp, grind =]
theorem euclideanAppend_split (k n : ℕ) (z : EuclideanSpace ℝ (Fin (k + n))) :
    euclideanAppend k n (euclideanSplitLeft k n z) (euclideanSplitRight k n z) = z := by
  ext i; refine Fin.addCases (fun _ ↦ by simp [euclideanSplitLeft])
    (fun _ ↦ by simp [euclideanSplitRight]) i

theorem norm_sq_euclideanAppend (k n : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin n)) : ‖euclideanAppend k n x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

theorem norm_sq_eq_split (k n : ℕ) (z : EuclideanSpace ℝ (Fin (k + n))) :
    ‖z‖ ^ 2 = ‖euclideanSplitLeft k n z‖ ^ 2 + ‖euclideanSplitRight k n z‖ ^ 2 := by
  conv_lhs => rw [← euclideanAppend_split k n z]; exact norm_sq_euclideanAppend k n _ _

theorem norm_euclideanSplitLeft_le_one {k n : ℕ} {z : EuclideanSpace ℝ (Fin (k + n))}
    (hz : ‖z‖ = 1) : ‖euclideanSplitLeft k n z‖ ≤ 1 := by
  have h := norm_sq_eq_split k n z; rw [hz, one_pow] at h
  nlinarith [norm_nonneg (euclideanSplitLeft k n z), sq_nonneg ‖euclideanSplitRight k n z‖]

theorem continuous_euclideanSplitLeft (k n : ℕ) : Continuous (euclideanSplitLeft k n) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castAdd n i))

theorem continuous_euclideanSplitRight (k n : ℕ) : Continuous (euclideanSplitRight k n) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Fin.natAdd k j))

theorem continuous_euclideanAppend (k n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
      euclideanAppend k n p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · exact ((PiLp.continuous_apply 2 _ a).comp continuous_fst).congr fun _ ↦ by
      simp [Fin.append_left]
  · exact ((PiLp.continuous_apply 2 _ b).comp continuous_snd).congr fun _ ↦ by
      simp [Fin.append_right]

end EuclideanCarriers

/-! ### 3. Radial indentation function and disk contraction -/

section RadialIndentation
variable {k : ℕ}

/-- Continuous indentation depth $r_K(u) \in [0, 1/4]$ on $\mathbb{R}^k$. -/
def indentRadius (K : Set (EuclideanSpace ℝ (Fin k))) (u : EuclideanSpace ℝ (Fin k)) : ℝ := by
  classical exact if K.Nonempty then (1 / 4 : ℝ) * min 1 (Metric.infDist u K) else (1 / 4 : ℝ)

theorem indentRadius_of_nonempty {K : Set (EuclideanSpace ℝ (Fin k))} (h : K.Nonempty)
    (u : EuclideanSpace ℝ (Fin k)) : indentRadius K u = (1 / 4 : ℝ) * min 1 (Metric.infDist u K) :=
  by classical simp [indentRadius, h]

@[simp, grind =]
theorem indentRadius_empty (u : EuclideanSpace ℝ (Fin k)) :
    indentRadius (∅ : Set (EuclideanSpace ℝ (Fin k))) u = 1 / 4 := by classical simp [indentRadius]

theorem indentRadius_nonneg (K : Set (EuclideanSpace ℝ (Fin k))) (u : EuclideanSpace ℝ (Fin k)) :
    0 ≤ indentRadius K u := by
  by_cases h : K.Nonempty
  · rw [indentRadius_of_nonempty h]
    exact mul_nonneg (by norm_num) (le_min zero_le_one infDist_nonneg)
  · rw [Set.not_nonempty_iff_eq_empty.1 h, indentRadius_empty]; norm_num

theorem indentRadius_le (K : Set (EuclideanSpace ℝ (Fin k))) (u : EuclideanSpace ℝ (Fin k)) :
    indentRadius K u ≤ 1 / 4 := by
  by_cases h : K.Nonempty
  · rw [indentRadius_of_nonempty h]; exact mul_le_of_le_one_right (by norm_num) (min_le_left _ _)
  · rw [Set.not_nonempty_iff_eq_empty.1 h, indentRadius_empty]

theorem indentRadius_eq_zero_of_mem {K : Set (EuclideanSpace ℝ (Fin k))}
    {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ K) : indentRadius K u = 0 := by
  rw [indentRadius_of_nonempty ⟨u, hu⟩, infDist_zero_of_mem hu, min_eq_right zero_le_one, mul_zero]

theorem indentRadius_eq_zero_iff {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsClosed K)
    (u : EuclideanSpace ℝ (Fin k)) : indentRadius K u = 0 ↔ u ∈ K := by
  by_cases hne : K.Nonempty
  · rw [indentRadius_of_nonempty hne]; constructor
    · intro h; have hm : min 1 (infDist u K) = 0 := by linarith
      have h0 : infDist u K = 0 := by
        rcases min_choice (1 : ℝ) (infDist u K) with hc | hc <;> linarith
      exact (hK.mem_iff_infDist_zero hne).2 h0
    · intro hu; rw [infDist_zero_of_mem hu, min_eq_right zero_le_one, mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, indentRadius_empty]; norm_num

theorem indentRadius_pos_iff {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsClosed K)
    (u : EuclideanSpace ℝ (Fin k)) : 0 < indentRadius K u ↔ u ∉ K := by
  rw [← indentRadius_eq_zero_iff hK u]; exact (indentRadius_nonneg K u).lt_iff_ne'

theorem continuous_indentRadius (K : Set (EuclideanSpace ℝ (Fin k))) :
    Continuous (indentRadius K) := by
  by_cases hne : K.Nonempty
  · exact (continuous_const.mul (continuous_const.min (continuous_infDist_pt K))).congr
      fun u ↦ (indentRadius_of_nonempty hne u).symm
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact continuous_const.congr fun u ↦ (indentRadius_empty u).symm

/-- Radial contraction $\psi_K \colon \mathbb{R}^k \to \mathbb{R}^k$: $\psi_K(0) = 0$ and
$\psi_K(x) = (1 - r_K(\|x\|^{-1} x)) x$ for $x \neq 0$. -/
def indentMapVal (K : Set (EuclideanSpace ℝ (Fin k))) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) := by
  classical exact if x = 0 then 0 else (1 - indentRadius K (‖x‖⁻¹ • x)) • x

@[simp, grind =]
theorem indentMapVal_zero (K : Set (EuclideanSpace ℝ (Fin k))) : indentMapVal K 0 = 0 := by
  classical simp [indentMapVal]

theorem indentMapVal_of_ne_zero (K : Set (EuclideanSpace ℝ (Fin k)))
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) :
    indentMapVal K x = (1 - indentRadius K (‖x‖⁻¹ • x)) • x := by classical simp [indentMapVal, hx]

theorem norm_indentMapVal_of_ne_zero (K : Set (EuclideanSpace ℝ (Fin k)))
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) :
    ‖indentMapVal K x‖ = (1 - indentRadius K (‖x‖⁻¹ • x)) * ‖x‖ := by
  rw [indentMapVal_of_ne_zero K hx, norm_smul, Real.norm_of_nonneg]
  linarith [indentRadius_le K (‖x‖⁻¹ • x)]

theorem norm_indentMapVal_ge (K : Set (EuclideanSpace ℝ (Fin k))) (x : EuclideanSpace ℝ (Fin k)) :
    (3 / 4 : ℝ) * ‖x‖ ≤ ‖indentMapVal K x‖ := by
  by_cases hx : x = 0; · simp [hx]
  rw [norm_indentMapVal_of_ne_zero K hx]; nlinarith [indentRadius_le K (‖x‖⁻¹ • x), norm_nonneg x]

theorem norm_indentMapVal_le (K : Set (EuclideanSpace ℝ (Fin k))) (x : EuclideanSpace ℝ (Fin k)) :
    ‖indentMapVal K x‖ ≤ ‖x‖ := by
  by_cases hx : x = 0; · simp [hx]
  rw [norm_indentMapVal_of_ne_zero K hx]
  nlinarith [indentRadius_nonneg K (‖x‖⁻¹ • x), norm_nonneg x]

@[simp, grind =]
theorem indentMapVal_eq_zero_iff (K : Set (EuclideanSpace ℝ (Fin k)))
    (x : EuclideanSpace ℝ (Fin k)) : indentMapVal K x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hge := norm_indentMapVal_ge K x; rw [h, norm_zero] at hge
  exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg x))

theorem dir_indentMapVal (K : Set (EuclideanSpace ℝ (Fin k)))
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) :
    ‖indentMapVal K x‖⁻¹ • indentMapVal K x = ‖x‖⁻¹ • x := by
  have hc : 0 < 1 - indentRadius K (‖x‖⁻¹ • x) := by linarith [indentRadius_le K (‖x‖⁻¹ • x)]
  rw [norm_indentMapVal_of_ne_zero K hx, indentMapVal_of_ne_zero K hx, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem continuous_indentMapVal (K : Set (EuclideanSpace ℝ (Fin k))) :
    Continuous (indentMapVal K) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [indentMapVal_zero, dist_zero_right] at *; exact (norm_indentMapVal_le K y).trans_lt hy
  · refine ContinuousAt.congr ?_ (by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy; exact (indentMapVal_of_ne_zero K hy).symm)
    have hnorm := (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
    exact (continuousAt_const.sub ((continuous_indentRadius K).continuousAt.comp hnorm)).smul
      continuousAt_id

theorem injective_indentMapVal (K : Set (EuclideanSpace ℝ (Fin k))) :
    Function.Injective (indentMapVal K) := by
  intro x₁ x₂ h
  by_cases hx₁ : x₁ = 0
  · subst hx₁; exact ((indentMapVal_eq_zero_iff K x₂).1 (h.symm.trans (indentMapVal_zero K))).symm
  · have hx₂ : x₂ ≠ 0 := fun h0 ↦ hx₁ ((indentMapVal_eq_zero_iff K x₁).1 (by simp [h, h0]))
    have hdir : ‖x₁‖⁻¹ • x₁ = ‖x₂‖⁻¹ • x₂ := by
      rw [← dir_indentMapVal K hx₁, ← dir_indentMapVal K hx₂, h]
    rw [indentMapVal_of_ne_zero K hx₁, indentMapVal_of_ne_zero K hx₂, hdir] at h
    exact smul_right_injective _ (by linarith [indentRadius_le K (‖x₂‖⁻¹ • x₂)]) h

theorem mem_image_indentMapVal_closedDisk_iff (K : Set (EuclideanSpace ℝ (Fin k)))
    (y : EuclideanSpace ℝ (Fin k)) :
    y ∈ indentMapVal K '' closedDisk k ↔ y = 0 ∨ ‖y‖ ≤ 1 - indentRadius K (‖y‖⁻¹ • y) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0; · exact .inl (by simp [hx0])
    right; rw [dir_indentMapVal K hx0, norm_indentMapVal_of_ne_zero K hx0]
    exact mul_le_of_le_one_right (by linarith [indentRadius_le K (‖x‖⁻¹ • x)])
      (mem_closedBall_zero_iff.1 hx)
  · rintro (rfl | hle)
    · exact ⟨0, mem_closedBall_self zero_le_one, indentMapVal_zero K⟩
    · by_cases hy : y = 0; · exact ⟨0, mem_closedBall_self zero_le_one, by simp [hy]⟩
      set c := 1 - indentRadius K (‖y‖⁻¹ • y)
      have hc : 0 < c := by linarith [indentRadius_le K (‖y‖⁻¹ • y)]
      let x := c⁻¹ • y
      have hxn : ‖x‖ = c⁻¹ * ‖y‖ := by simp [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
      have hdir : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := by
        rw [hxn, mul_inv_rev, inv_inv]; simp [x, smul_smul, mul_assoc, mul_inv_cancel₀ hc.ne']
      refine ⟨x, mem_closedBall_zero_iff.2 (by rw [hxn]; exact (inv_mul_le_iff₀ hc).2 (by simpa)),
        ?_⟩
      rw [indentMapVal_of_ne_zero K (smul_ne_zero (inv_ne_zero hc.ne') hy), hdir]
      simp [c, smul_smul, mul_inv_cancel₀ hc.ne']

theorem norm_indentMapVal_eq_one_iff {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsClosed K)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ closedDisk k) :
    ‖indentMapVal K x‖ = 1 ↔ ‖x‖ = 1 ∧ x ∈ K := by
  have hxle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx; constructor
  · intro h1; have hx0 : x ≠ 0 := by intro h; simp [h] at h1
    have hxn : ‖x‖ = 1 := le_antisymm hxle (h1 ▸ norm_indentMapVal_le K x)
    rw [norm_indentMapVal_of_ne_zero K hx0, hxn, mul_one, inv_one, one_smul] at h1
    exact ⟨hxn, (indentRadius_eq_zero_iff hK x).1 (by linarith)⟩
  · rintro ⟨hxn, hxK⟩
    rw [norm_indentMapVal_of_ne_zero K (norm_ne_zero_iff.1 (by linarith)), hxn, inv_one, one_smul,
      indentRadius_eq_zero_of_mem hxK]; norm_num

@[simp, grind =]
theorem indentMapVal_unitSphere (x : EuclideanSpace ℝ (Fin k)) :
    indentMapVal (unitSphere k) x = x := by
  by_cases hx : x = 0; · simp [hx]
  have hu : ‖x‖⁻¹ • x ∈ unitSphere k := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  rw [indentMapVal_of_ne_zero _ hx, indentRadius_eq_zero_of_mem hu, sub_zero, one_smul]

/-- Restricted radial contraction $\psi_K \colon D^k \to D^k$. -/
def indentMap (K : Set (EuclideanSpace ℝ (Fin k))) (x : closedDisk k) : closedDisk k :=
  ⟨indentMapVal K x.1, mem_closedBall_zero_iff.2
    ((norm_indentMapVal_le K x.1).trans (mem_closedBall_zero_iff.1 x.2))⟩

theorem continuous_indentMap (K : Set (EuclideanSpace ℝ (Fin k))) : Continuous (indentMap K) :=
  ((continuous_indentMapVal K).comp continuous_subtype_val).subtype_mk _

theorem injective_indentMap (K : Set (EuclideanSpace ℝ (Fin k))) :
    Function.Injective (indentMap K) := fun _ _ h ↦
  Subtype.ext (injective_indentMapVal K (congrArg Subtype.val h))

@[simp, grind =]
theorem coe_indentMap (K : Set (EuclideanSpace ℝ (Fin k))) (x : closedDisk k) :
    ((indentMap K x : closedDisk k) : EuclideanSpace ℝ (Fin k)) = indentMapVal K x.1 := by rfl

end RadialIndentation

/-! ### 4. Indented embedding and open collar complement -/

section IndentedEmbedding

private lemma norm_append_sqrt_one_sub {k m : ℕ} {y : EuclideanSpace ℝ (Fin k)}
    (hy : ‖y‖ ≤ 1) {s : EuclideanSpace ℝ (Fin (m + 1))} (hs : ‖s‖ = 1) :
    ‖euclideanAppend k (m + 1) y (√(1 - ‖y‖ ^ 2) • s)‖ = 1 :=
  norm_eq_one_of_sq <| by
    rw [norm_sq_euclideanAppend, norm_smul, hs, mul_one, Real.norm_of_nonneg (sqrt_nonneg _),
      sq_sqrt (by nlinarith [norm_nonneg y])]; ring

private lemma unit_smul_mem_sphere {k : ℕ} {y : EuclideanSpace ℝ (Fin k)} (hy : y ≠ 0) :
    ‖y‖⁻¹ • y ∈ unitSphere k := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

private lemma split_pyth_sphere {k n : ℕ} (z : unitSphere (k + n)) :
    ‖euclideanSplitLeft k n z.1‖ ^ 2 + ‖euclideanSplitRight k n z.1‖ ^ 2 = 1 := by
  have h := norm_sq_eq_split k n z.1
  rw [mem_sphere_zero_iff_norm.1 z.2, one_pow] at h; exact h.symm

/-- Raw indented sphere map $D^k \times S^m \to S^{k+m}$. -/
def indentEmbedRaw (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k)))
    (p : closedDisk k × unitSphere (m + 1)) : unitSphere (k + (m + 1)) :=
  ⟨euclideanAppend k (m + 1) (indentMapVal K p.1.1) (√(1 - ‖indentMapVal K p.1.1‖ ^ 2) • p.2.1),
    mem_sphere_zero_iff_norm.2 <| norm_append_sqrt_one_sub
      ((norm_indentMapVal_le K p.1.1).trans (mem_closedBall_zero_iff.1 p.1.2))
      (mem_sphere_zero_iff_norm.1 p.2.2)⟩

theorem continuous_indentEmbedRaw (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k))) :
    Continuous (indentEmbedRaw k m K) := by
  have h1 : Continuous (fun p : closedDisk k × unitSphere (m + 1) ↦ indentMapVal K p.1.1) :=
    (continuous_indentMapVal K).comp (continuous_subtype_val.comp continuous_fst)
  exact ((continuous_euclideanAppend k (m + 1)).comp (h1.prodMk
    (((continuous_const.sub (h1.norm.pow 2)).sqrt).smul
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

/-- Indented embedding `CollapsedSphereBundle k m K → unitSphere (k + m + 1)` for `K ⊆ S^{k-1}`. -/
def indentEmbed (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k))) (hK : K ⊆ unitSphere k) :
    CollapsedSphereBundle k m K → unitSphere (k + (m + 1)) :=
  CollapsedProd.desc (indentEmbedRaw k m K) fun x hx _ _ ↦ by
    have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 (hK hx)
    have hn : ‖indentMapVal K x.1‖ = 1 := by
      rw [norm_indentMapVal_of_ne_zero K (norm_ne_zero_iff.1 (by linarith)), hx1, inv_one, one_smul,
        indentRadius_eq_zero_of_mem hx]; norm_num
    apply Subtype.ext; simp [indentEmbedRaw, hn]

@[simp, grind =]
theorem indentEmbed_mk (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k))) (hK : K ⊆ unitSphere k)
    (p : closedDisk k × unitSphere (m + 1)) :
    (indentEmbed k m K hK (CollapsedProd.mk p) : EuclideanSpace ℝ (Fin (k + (m + 1)))) =
      euclideanAppend k (m + 1) (indentMapVal K p.1.1)
        (√(1 - ‖indentMapVal K p.1.1‖ ^ 2) • p.2.1) := by rfl

theorem continuous_indentEmbed (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k)))
    (hK : K ⊆ unitSphere k) : Continuous (indentEmbed k m K hK) :=
  CollapsedProd.continuous_desc _ (continuous_indentEmbedRaw k m K)

/-- `indentEmbed` is injective whenever `K` is closed and contained in `unitSphere k`. -/
theorem injective_indentEmbed (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK_closed : IsClosed K) (hK_sub : K ⊆ unitSphere k) :
    Function.Injective (indentEmbed k m K hK_sub) := by
  intro z₁ z₂ heq
  induction z₁ using CollapsedProd.inductionOn with | h p₁ =>
  induction z₂ using CollapsedProd.inductionOn with | h p₂ =>
  rcases p₁ with ⟨x₁, s₁⟩; rcases p₂ with ⟨x₂, s₂⟩
  have hval := congrArg Subtype.val heq
  have hx : x₁ = x₂ := Subtype.ext (injective_indentMapVal K
    (by simpa [indentEmbed_mk] using congrArg (euclideanSplitLeft k (m + 1)) hval))
  subst hx
  have hR : √(1 - ‖indentMapVal K x₁.1‖ ^ 2) • s₁.1 = √(1 - ‖indentMapVal K x₁.1‖ ^ 2) • s₂.1 := by
    simpa [indentEmbed_mk] using congrArg (euclideanSplitRight k (m + 1)) hval
  by_cases h1 : ‖indentMapVal K x₁.1‖ = 1
  · exact CollapsedProd.mk_eq_of_mem (x := x₁) (K := Subtype.val ⁻¹' K)
      ((norm_indentMapVal_eq_one_iff hK_closed x₁.2).1 h1).2 s₁ s₂
  · have hlt := lt_of_le_of_ne ((norm_indentMapVal_le K x₁.1).trans
      (mem_closedBall_zero_iff.1 x₁.2)) h1
    have hpos : 0 < √(1 - ‖indentMapVal K x₁.1‖ ^ 2) :=
      sqrt_pos.2 (by nlinarith [norm_nonneg (indentMapVal K x₁.1)])
    rw [Subtype.ext (smul_right_injective _ hpos.ne' hR)]

/-- `indentEmbed` is a closed embedding whenever `K` is closed and contained in `unitSphere k`. -/
theorem isClosedEmbedding_indentEmbed (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK_closed : IsClosed K) (hK_sub : K ⊆ unitSphere k) :
    IsClosedEmbedding (indentEmbed k m K hK_sub) :=
  (continuous_indentEmbed k m K hK_sub).isClosedEmbedding
    (injective_indentEmbed k m hK_closed hK_sub)

/-- The open collar complement $\Omega_K \subseteq S^{k+m}$ of points $(y, w)$ with $y \neq 0$ and
$\|y\| > 1 - r_K(\|y\|^{-1} y)$. -/
def openIndentComplement (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k))) :
    Set (unitSphere (k + (m + 1))) :=
  {z | euclideanSplitLeft k (m + 1) z.1 ≠ 0 ∧
    1 - indentRadius K (‖euclideanSplitLeft k (m + 1) z.1‖⁻¹ •
      euclideanSplitLeft k (m + 1) z.1) < ‖euclideanSplitLeft k (m + 1) z.1‖}

@[simp, grind =]
theorem mem_openIndentComplement_iff {k m : ℕ} {K : Set (EuclideanSpace ℝ (Fin k))}
    {z : unitSphere (k + (m + 1))} :
    z ∈ openIndentComplement k m K ↔
      euclideanSplitLeft k (m + 1) z.1 ≠ 0 ∧
        1 - indentRadius K (‖euclideanSplitLeft k (m + 1) z.1‖⁻¹ •
          euclideanSplitLeft k (m + 1) z.1) < ‖euclideanSplitLeft k (m + 1) z.1‖ := by rfl

/-- Exact range of `indentEmbed`: the complement of `openIndentComplement k m K`. -/
theorem range_indentEmbed (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k))) (hK : K ⊆ unitSphere k) :
    range (indentEmbed k m K hK) = (openIndentComplement k m K)ᶜ := by
  ext z; set y := euclideanSplitLeft k (m + 1) z.1; set w := euclideanSplitRight k (m + 1) z.1
  have hpyth : ‖y‖ ^ 2 + ‖w‖ ^ 2 = 1 := split_pyth_sphere z
  constructor
  · rintro ⟨q, rfl⟩; induction q using CollapsedProd.inductionOn with | h p =>
    intro ⟨hy0, hlt⟩
    have hmem : euclideanSplitLeft k (m + 1) (indentEmbed k m K hK (CollapsedProd.mk p)).1 ∈
        indentMapVal K '' closedDisk k := ⟨p.1.1, p.1.2, by simp [indentEmbed_mk]⟩
    rcases (mem_image_indentMapVal_closedDisk_iff K _).1 hmem with h0 | hle
    exacts [hy0 h0, by linarith]
  · intro hnot
    have hle : y = 0 ∨ ‖y‖ ≤ 1 - indentRadius K (‖y‖⁻¹ • y) := by
      by_cases hy0 : y = 0; · exact .inl hy0
      exact .inr (le_of_not_gt fun hlt ↦ hnot ⟨hy0, hlt⟩)
    obtain ⟨x, hxm, hxy⟩ := (mem_image_indentMapVal_closedDisk_iff K y).2 hle
    by_cases hy1 : ‖y‖ = 1
    · have hw0 : w = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg w])
      refine ⟨CollapsedProd.mk (⟨x, hxm⟩, unitSphereBasepoint m), Subtype.ext ?_⟩
      rw [indentEmbed_mk, hxy, hy1, one_pow, sub_self, sqrt_zero, zero_smul, ← hw0]
      exact euclideanAppend_split k (m + 1) z.1
    · have hylt := lt_of_le_of_ne
        (norm_euclideanSplitLeft_le_one (mem_sphere_zero_iff_norm.1 z.2)) hy1
      set ρ := √(1 - ‖y‖ ^ 2)
      have hρp : 0 < ρ := sqrt_pos.2 (by nlinarith [norm_nonneg y])
      have hwn : ‖w‖ = ρ := by rw [← sqrt_sq (norm_nonneg w)]; congr 1; linarith
      let s : unitSphere (m + 1) := ⟨ρ⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρp.le), hwn,
          inv_mul_cancel₀ hρp.ne']⟩
      refine ⟨CollapsedProd.mk (⟨x, hxm⟩, s), Subtype.ext ?_⟩
      rw [indentEmbed_mk, hxy, show √(1 - ‖y‖ ^ 2) • s.1 = w from by
        change ρ • (ρ⁻¹ • w) = w; rw [smul_smul, mul_inv_cancel₀ hρp.ne', one_smul]]
      exact euclideanAppend_split k (m + 1) z.1

theorem isOpen_openIndentComplement (k m : ℕ) (K : Set (EuclideanSpace ℝ (Fin k))) :
    IsOpen (openIndentComplement k m K) := by
  have hL : Continuous (fun z : unitSphere (k + (m + 1)) ↦ euclideanSplitLeft k (m + 1) z.1) :=
    (continuous_euclideanSplitLeft k (m + 1)).comp continuous_subtype_val
  rw [isOpen_iff_mem_nhds]; intro z ⟨hz0, hzlt⟩
  have hdir := ((hL.norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hz0)).smul hL.continuousAt
  have hlt := (continuousAt_const.sub
    ((continuous_indentRadius K).continuousAt.comp hdir)).eventually_lt hL.norm.continuousAt hzlt
  filter_upwards [(isOpen_ne.preimage hL).mem_nhds hz0, hlt] with _ h1 h2; exact ⟨h1, h2⟩

/-- Homeomorphism identifying `CollapsedSphereBundle k m K` with `(openIndentComplement k m K)ᶜ`. -/
def collapsedSphereBundleHomeoCompl (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK_closed : IsClosed K) (hK_sub : K ⊆ unitSphere k) :
    CollapsedSphereBundle k m K ≃ₜ ↥((openIndentComplement k m K)ᶜ) :=
  ((isClosedEmbedding_indentEmbed k m hK_closed hK_sub).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (range_indentEmbed k m K hK_sub))

@[simp, grind =]
theorem coe_collapsedSphereBundleHomeoCompl (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK_closed : IsClosed K) (hK_sub : K ⊆ unitSphere k) (z : CollapsedSphereBundle k m K) :
    ((collapsedSphereBundleHomeoCompl k m hK_closed hK_sub z :
        ↥((openIndentComplement k m K)ᶜ)) : unitSphere (k + (m + 1))) =
      indentEmbed k m K hK_sub z := by rfl

/-- Collar radius $\rho_K(u) = \sqrt{1 - (1 - r_K(u))^2}$ controlling open-ball fiber size. -/
def indentRho {k : ℕ} (K : Set (EuclideanSpace ℝ (Fin k))) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  √(1 - (1 - indentRadius K u) ^ 2)

private lemma indentRho_pos {k : ℕ} {K : Set (EuclideanSpace ℝ (Fin k))}
    {u : EuclideanSpace ℝ (Fin k)} (hr : 0 < indentRadius K u) : 0 < indentRho K u :=
  sqrt_pos.2 (by have := indentRadius_le K u; nlinarith)

private lemma indentRho_sq {k : ℕ} (K : Set (EuclideanSpace ℝ (Fin k)))
    (u : EuclideanSpace ℝ (Fin k)) : indentRho K u ^ 2 = 1 - (1 - indentRadius K u) ^ 2 :=
  sq_sqrt (by nlinarith [indentRadius_nonneg K u, indentRadius_le K u])

theorem continuous_indentRho {k : ℕ} (K : Set (EuclideanSpace ℝ (Fin k))) :
    Continuous (indentRho K) :=
  (continuous_const.sub ((continuous_const.sub (continuous_indentRadius K)).pow 2)).sqrt

private lemma collar_rad_gt {k m : ℕ} {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsClosed K)
    {u : EuclideanSpace ℝ (Fin k)} (huK : u ∉ K) {v : EuclideanSpace ℝ (Fin (m + 1))}
    (hv : v ∈ openDisk (m + 1)) :
    (1 - indentRadius K u) ^ 2 < 1 - indentRho K u ^ 2 * ‖v‖ ^ 2 := by
  have hρ := indentRho_pos ((indentRadius_pos_iff hK u).2 huK)
  have hvlt : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
  have hvsq : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
  have hpos : 0 < indentRho K u ^ 2 := sq_pos_of_pos hρ
  rw [indentRho_sq] at hpos ⊢; nlinarith

/-- Explicit homeomorphism `(unitSphere k \ K) × openDisk (m + 1) ≃ₜ openIndentComplement k m K`. -/
def openIndentComplementHomeomorph (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK : IsClosed K) :
    ↥(unitSphere k \ K) × openDisk (m + 1) ≃ₜ ↥(openIndentComplement k m K) :=
  let rad (u : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
    √(1 - indentRho K u ^ 2 * ‖v‖ ^ 2)
  have hrad_pos : ∀ (u : ↥(unitSphere k \ K)) (v : openDisk (m + 1)), 0 < rad u.1 v.1 := fun u v ↦
    sqrt_pos.2 (by linarith [collar_rad_gt hK u.2.2 v.2, sq_nonneg (1 - indentRadius K u.1)])
  have hdir_fwd : ∀ (u : ↥(unitSphere k \ K)) (v : openDisk (m + 1)),
      ‖rad u.1 v.1 • u.1‖⁻¹ • (rad u.1 v.1 • u.1) = u.1 := fun u v ↦ by
    have hp := hrad_pos u v
    have hn : ‖rad u.1 v.1 • u.1‖ = rad u.1 v.1 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2.1, mul_one, Real.norm_of_nonneg hp.le]
    rw [hn, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  { toFun := fun ⟨u, v⟩ ↦
      have hp := hrad_pos u v; have hρ := indentRho_pos ((indentRadius_pos_iff hK u.1).2 u.2.2)
      have hu1 := mem_sphere_zero_iff_norm.1 u.2.1
      have hnn : 0 ≤ 1 - indentRho K u.1 ^ 2 * ‖v.1‖ ^ 2 := by
        linarith [collar_rad_gt hK u.2.2 v.2, sq_nonneg (1 - indentRadius K u.1)]
      ⟨⟨euclideanAppend k (m + 1) (rad u.1 v.1 • u.1) (indentRho K u.1 • v.1),
        mem_sphere_zero_iff_norm.2 <| norm_eq_one_of_sq <| by
          rw [norm_sq_euclideanAppend, norm_smul, norm_smul, hu1, mul_one,
            Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hρ.le, mul_pow, sq_sqrt hnn]; ring⟩, by
        rw [mem_openIndentComplement_iff, euclideanSplitLeft_euclideanAppend, hdir_fwd u v]
        have hn : ‖rad u.1 v.1 • u.1‖ = rad u.1 v.1 := by
          rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hp.le]
        refine ⟨norm_ne_zero_iff.1 (by rw [hn]; exact hp.ne'), ?_⟩
        rw [hn]; refine lt_of_pow_lt_pow_left₀ 2 hp.le ?_
        rw [sq_sqrt hnn]; exact collar_rad_gt hK u.2.2 v.2⟩
    invFun := fun ⟨z, hz0, hzlt⟩ ↦
      let y := euclideanSplitLeft k (m + 1) z.1; let w := euclideanSplitRight k (m + 1) z.1
      let u := ‖y‖⁻¹ • y
      have hyle := norm_euclideanSplitLeft_le_one (mem_sphere_zero_iff_norm.1 z.2)
      have hρ := indentRho_pos (u := u) (by linarith)
      have hpyth : ‖y‖ ^ 2 + ‖w‖ ^ 2 = 1 := split_pyth_sphere z
      have hwlt : ‖w‖ < indentRho K u := by
        have h1 : (1 - indentRadius K u) ^ 2 < ‖y‖ ^ 2 := by nlinarith [indentRadius_le K u]
        have h2 : ‖w‖ ^ 2 < indentRho K u ^ 2 := by rw [indentRho_sq]; linarith
        nlinarith [norm_nonneg w]
      (⟨u, unit_smul_mem_sphere hz0, fun h ↦ by linarith [indentRadius_eq_zero_of_mem h]⟩,
        ⟨(indentRho K u)⁻¹ • w, by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
          exact (inv_mul_lt_one₀ hρ).2 hwlt⟩)
    left_inv := fun ⟨u, v⟩ ↦ by
      have hρ := indentRho_pos ((indentRadius_pos_iff hK u.1).2 u.2.2)
      refine Prod.ext (Subtype.ext (by simpa using hdir_fwd u v)) (Subtype.ext ?_)
      simp only [euclideanSplitLeft_euclideanAppend, euclideanSplitRight_euclideanAppend]
      rw [hdir_fwd u v, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    right_inv := fun ⟨z, hz0, hzlt⟩ ↦ by
      apply Subtype.ext ∘ Subtype.ext
      set y := euclideanSplitLeft k (m + 1) z.1; set w := euclideanSplitRight k (m + 1) z.1
      set u := ‖y‖⁻¹ • y; have hyp : 0 < ‖y‖ := norm_pos_iff.2 hz0
      have hyle := norm_euclideanSplitLeft_le_one (mem_sphere_zero_iff_norm.1 z.2)
      have hρ := indentRho_pos (u := u) (by linarith)
      have hpyth : ‖y‖ ^ 2 + ‖w‖ ^ 2 = 1 := split_pyth_sphere z
      have h1 : 1 - indentRho K u ^ 2 * ‖(indentRho K u)⁻¹ • w‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), mul_pow, ← mul_assoc,
          inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne'), one_mul]; linarith
      change euclideanAppend k (m + 1) (rad u ((indentRho K u)⁻¹ • w) • u)
        (indentRho K u • ((indentRho K u)⁻¹ • w)) = z.1
      rw [show rad u ((indentRho K u)⁻¹ • w) = ‖y‖ by simp [rad, h1, sqrt_sq hyp.le],
        smul_smul, mul_inv_cancel₀ hyp.ne', one_smul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      exact euclideanAppend_split k (m + 1) z.1
    continuous_toFun := by
      have hu : Continuous (fun p : ↥(unitSphere k \ K) × openDisk (m + 1) ↦ p.1.1) :=
        continuous_subtype_val.comp continuous_fst
      have hv : Continuous (fun p : ↥(unitSphere k \ K) × openDisk (m + 1) ↦ p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      have hρ := (continuous_indentRho K).comp hu
      exact (((continuous_euclideanAppend k (m + 1)).comp
        ((((continuous_const.sub ((hρ.pow 2).mul (hv.norm.pow 2))).sqrt).smul hu).prodMk
          (hρ.smul hv))).subtype_mk _).subtype_mk _
    continuous_invFun := by
      have hsub : Continuous (fun z : ↥(openIndentComplement k m K) ↦ z.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hL := (continuous_euclideanSplitLeft k (m + 1)).comp hsub
      have hR := (continuous_euclideanSplitRight k (m + 1)).comp hsub
      have hu := (hL.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 z.2.1).smul hL
      have hρ_ne : ∀ z : ↥(openIndentComplement k m K),
          indentRho K (‖euclideanSplitLeft k (m + 1) z.1.1‖⁻¹ •
            euclideanSplitLeft k (m + 1) z.1.1) ≠ 0 := fun z ↦ by
        have := norm_euclideanSplitLeft_le_one (mem_sphere_zero_iff_norm.1 z.1.2)
        exact (indentRho_pos (by linarith [z.2.2])).ne'
      exact (hu.subtype_mk _).prodMk
        ((((continuous_indentRho K).comp hu).inv₀ hρ_ne).smul hR |>.subtype_mk _) }

@[simp, grind =]
theorem coe_openIndentComplementHomeomorph (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK : IsClosed K) (u : ↥(unitSphere k \ K)) (v : openDisk (m + 1)) :
    (((openIndentComplementHomeomorph k m hK (u, v) : ↥(openIndentComplement k m K)) :
        unitSphere (k + (m + 1))) : EuclideanSpace ℝ (Fin (k + (m + 1)))) =
      euclideanAppend k (m + 1) (√(1 - indentRho K u.1 ^ 2 * ‖v.1‖ ^ 2) • u.1)
        (indentRho K u.1 • v.1) := by rfl

@[simp, grind =]
theorem coe_openIndentComplementHomeomorph_symm_fst (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK : IsClosed K) (z : ↥(openIndentComplement k m K)) :
    ((openIndentComplementHomeomorph k m hK).symm z).1.1 =
      ‖euclideanSplitLeft k (m + 1) z.1.1‖⁻¹ • euclideanSplitLeft k (m + 1) z.1.1 := by rfl

/-- Collar piece of `openIndentComplement k m K` lying over a subset `C ⊆ unitSphere k \ K`. -/
def indentCollarPiece (k m : ℕ) (K C : Set (EuclideanSpace ℝ (Fin k))) :
    Set (unitSphere (k + (m + 1))) :=
  {z ∈ openIndentComplement k m K |
    ‖euclideanSplitLeft k (m + 1) z.1‖⁻¹ • euclideanSplitLeft k (m + 1) z.1 ∈ C}

@[simp, grind =]
theorem mem_indentCollarPiece_iff {k m : ℕ} {K C : Set (EuclideanSpace ℝ (Fin k))}
    {z : unitSphere (k + (m + 1))} :
    z ∈ indentCollarPiece k m K C ↔ z ∈ openIndentComplement k m K ∧
      ‖euclideanSplitLeft k (m + 1) z.1‖⁻¹ • euclideanSplitLeft k (m + 1) z.1 ∈ C := by rfl

/-- `indentCollarPiece k m K C` is open in `S^{k+m}` whenever `C` is open in `S^{k-1} \ K`. -/
theorem isOpen_indentCollarPiece (k m : ℕ) {K C : Set (EuclideanSpace ℝ (Fin k))}
    (hK : IsClosed K) (hC : IsOpen (Subtype.val ⁻¹' C : Set ↥(unitSphere k \ K))) :
    IsOpen (indentCollarPiece k m K C) := by
  let e := openIndentComplementHomeomorph k m hK
  have hsub : IsOpen (Subtype.val ⁻¹' indentCollarPiece k m K C :
      Set ↥(openIndentComplement k m K)) := by
    have hpre : (e.symm ⁻¹' ((Subtype.val ⁻¹' C : Set ↥(unitSphere k \ K)) ×ˢ univ)) =
        (Subtype.val ⁻¹' indentCollarPiece k m K C : Set ↥(openIndentComplement k m K)) := by
      ext ⟨z, hz⟩; simp only [mem_preimage, mem_prod, mem_univ, and_true, mem_indentCollarPiece_iff,
        e, coe_openIndentComplementHomeomorph_symm_fst, hz, true_and]
    rw [← hpre]; exact (hC.prod isOpen_univ).preimage e.symm.continuous
  have hopen := (isOpen_openIndentComplement k m K).isOpenEmbedding_subtypeVal
  rw [hopen.isOpen_iff_image_isOpen] at hsub
  convert hsub using 1; ext z
  simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun hz ↦ ⟨hz.1, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩

/-- Homeomorphism `C × openDisk (m + 1) ≃ₜ indentCollarPiece k m K C` for `C ⊆ S^{k-1} \ K`. -/
def indentCollarPieceHomeomorph (k m : ℕ) {K C : Set (EuclideanSpace ℝ (Fin k))}
    (hK : IsClosed K) (hC : C ⊆ unitSphere k \ K) :
    ↥C × openDisk (m + 1) ≃ₜ ↥(indentCollarPiece k m K C) :=
  { toFun := fun p ↦ ⟨(openIndentComplementHomeomorph k m hK (⟨p.1.1, hC p.1.2⟩, p.2)).1,
      (openIndentComplementHomeomorph k m hK (⟨p.1.1, hC p.1.2⟩, p.2)).2, by
        have h1 := congrArg (fun q ↦ q.1.1)
          ((openIndentComplementHomeomorph k m hK).symm_apply_apply (⟨p.1.1, hC p.1.2⟩, p.2))
        rw [coe_openIndentComplementHomeomorph_symm_fst] at h1; exact h1.symm ▸ p.1.2⟩
    invFun := fun z ↦ (⟨((openIndentComplementHomeomorph k m hK).symm ⟨z.1, z.2.1⟩).1.1, by
      rw [coe_openIndentComplementHomeomorph_symm_fst]; exact z.2.2⟩,
      ((openIndentComplementHomeomorph k m hK).symm ⟨z.1, z.2.1⟩).2)
    left_inv := fun ⟨⟨u, hu⟩, v⟩ ↦ by
      have hv := (openIndentComplementHomeomorph k m hK).symm_apply_apply (⟨u, hC hu⟩, v)
      exact Prod.ext (Subtype.ext (congrArg (fun q ↦ q.1.1) hv))
        (Subtype.ext (congrArg (fun q ↦ q.2.1) hv))
    right_inv := fun ⟨z, hz, hzC⟩ ↦ Subtype.ext <| by
      have heq : (⟨((openIndentComplementHomeomorph k m hK).symm ⟨z, hz⟩).1.1,
          hC (by rw [coe_openIndentComplementHomeomorph_symm_fst]; exact hzC)⟩,
          ((openIndentComplementHomeomorph k m hK).symm ⟨z, hz⟩).2) =
          (openIndentComplementHomeomorph k m hK).symm ⟨z, hz⟩ := by ext <;> rfl
      simpa using (congrArg (fun p ↦ (openIndentComplementHomeomorph k m hK p).1) heq).trans
        (congrArg Subtype.val ((openIndentComplementHomeomorph k m hK).apply_symm_apply ⟨z, hz⟩))
    continuous_toFun :=
      (continuous_subtype_val.comp ((openIndentComplementHomeomorph k m hK).continuous.comp
        (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
          continuous_snd))).subtype_mk _
    continuous_invFun :=
      have hs := (openIndentComplementHomeomorph k m hK).symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun z : ↥(indentCollarPiece k m K C) ↦ z.2.1)
      ((continuous_subtype_val.comp (continuous_fst.comp hs)).subtype_mk _).prodMk
        (continuous_snd.comp hs) }

theorem pairwise_disjoint_indentCollarPiece {ι : Type*} (k m : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin k))) {C : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Pairwise (Function.onFun Disjoint C)) :
    Pairwise (Function.onFun Disjoint fun i ↦ indentCollarPiece k m K (C i)) := fun _ _ hij ↦
  Set.disjoint_left.2 fun _ hi hj ↦ Set.disjoint_left.1 (hdisj hij) hi.2 hj.2

theorem iUnion_indentCollarPiece_eq {ι : Type*} (k m : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin k))) {C : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hcover : (⋃ i, C i) = unitSphere k \ K) :
    (⋃ i, indentCollarPiece k m K (C i)) = openIndentComplement k m K := by
  ext z; simp only [mem_iUnion, mem_indentCollarPiece_iff]
  refine ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ?_⟩
  set u := ‖euclideanSplitLeft k (m + 1) z.1‖⁻¹ • euclideanSplitLeft k (m + 1) z.1
  have huK : u ∉ K := fun h ↦ by
    have := norm_euclideanSplitLeft_le_one (mem_sphere_zero_iff_norm.1 z.2)
    linarith [indentRadius_eq_zero_of_mem h, hz.2]
  have hu : u ∈ ⋃ i, C i := by rw [hcover]; exact ⟨unit_smul_mem_sphere hz.1, huK⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hu; exact ⟨i, hz, hi⟩

end IndentedEmbedding

/-! ### 5. Full boundary collapse theorem -/

section FullCollapse

@[simp, grind =]
theorem openIndentComplement_unitSphere (k m : ℕ) :
    openIndentComplement k m (unitSphere k) = ∅ := by
  ext z; simp only [mem_openIndentComplement_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hy0; rw [indentRadius_eq_zero_of_mem (unit_smul_mem_sphere hy0), sub_zero]
  exact norm_euclideanSplitLeft_le_one (mem_sphere_zero_iff_norm.1 z.2)

/-- Explicit full collapse map $(D^k \times S^m) / {\sim_{S^{k-1}}} \to S^{k+m}$. -/
def fullCollapseMap (k m : ℕ) :
    CollapsedSphereBundle k m (unitSphere k) → unitSphere (k + (m + 1)) :=
  CollapsedProd.desc
    (fun p ↦ ⟨euclideanAppend k (m + 1) p.1.1 (√(1 - ‖p.1.1‖ ^ 2) • p.2.1),
      mem_sphere_zero_iff_norm.2 <| norm_append_sqrt_one_sub
        (mem_closedBall_zero_iff.1 p.1.2) (mem_sphere_zero_iff_norm.1 p.2.2)⟩)
    fun x hx _ _ ↦ by apply Subtype.ext; simp [mem_sphere_zero_iff_norm.1 hx]

@[simp, grind =]
theorem fullCollapseMap_mk (k m : ℕ) (p : closedDisk k × unitSphere (m + 1)) :
    (fullCollapseMap k m (CollapsedProd.mk p) : EuclideanSpace ℝ (Fin (k + (m + 1)))) =
      euclideanAppend k (m + 1) p.1.1 (√(1 - ‖p.1.1‖ ^ 2) • p.2.1) := by rfl

theorem fullCollapseMap_eq_indentEmbed (k m : ℕ) :
    fullCollapseMap k m = indentEmbed k m (unitSphere k) Subset.rfl := by
  ext z i; induction z using CollapsedProd.inductionOn with | h p =>
  simp [indentEmbed_mk, fullCollapseMap_mk]

/-- Canonical homeomorphism $(D^k \times S^m) / {\sim_{S^{k-1}}} \simeq_t S^{k+m}$ valid for all
$k, m \in \mathbb{N}$ (including $k = 0$ and $m = 0$). -/
def collapsedSphereBundleFullHomeo (k m : ℕ) :
    CollapsedSphereBundle k m (unitSphere k) ≃ₜ unitSphere (k + (m + 1)) :=
  (collapsedSphereBundleHomeoCompl k m isClosed_sphere Subset.rfl).trans <|
    (Homeomorph.setCongr (by rw [openIndentComplement_unitSphere, compl_empty])).trans
      (Homeomorph.Set.univ (unitSphere (k + (m + 1))))

@[simp, grind =]
theorem collapsedSphereBundleFullHomeo_mk (k m : ℕ) (p : closedDisk k × unitSphere (m + 1)) :
    (collapsedSphereBundleFullHomeo k m (CollapsedProd.mk p) :
        EuclideanSpace ℝ (Fin (k + (m + 1)))) =
      euclideanAppend k (m + 1) p.1.1 (√(1 - ‖p.1.1‖ ^ 2) • p.2.1) := by
  change (indentEmbed k m (unitSphere k) Subset.rfl (CollapsedProd.mk p) :
    EuclideanSpace ℝ (Fin (k + (m + 1)))) = _; simp [indentEmbed_mk]

@[simp, grind =]
theorem proj_collapsedSphereBundleFullHomeo_symm (k m : ℕ) (y : unitSphere (k + (m + 1))) :
    ((CollapsedProd.proj ((collapsedSphereBundleFullHomeo k m).symm y) : closedDisk k) :
        EuclideanSpace ℝ (Fin k)) = euclideanSplitLeft k (m + 1) y.1 := by
  obtain ⟨p, hp⟩ := CollapsedProd.mk_surjective ((collapsedSphereBundleFullHomeo k m).symm y)
  rw [← hp, CollapsedProd.proj_mk]
  have hy : collapsedSphereBundleFullHomeo k m (CollapsedProd.mk p) = y := by
    rw [hp, Homeomorph.apply_symm_apply]
  simpa using congrArg (fun w : unitSphere (k + (m + 1)) ↦ euclideanSplitLeft k (m + 1) w.1) hy

end FullCollapse

/-! ### 6. Contractibility of the unit sphere minus an open metric ball -/

section SphereComplBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma smul_sub_smul_ne_zero_ip {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1)
    (hxp : x ≠ p) (u : ℝ) : (1 - u) • x - u • p ≠ 0 := by
  intro h; have h' : (1 - u) • x = u • p := sub_eq_zero.1 h
  have habs : |1 - u| = |u| := by
    simpa [norm_smul, hx, hp, Real.norm_eq_abs] using congrArg norm h'
  have hu : u = 1 / 2 := by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) habs; simp only [sq_abs] at hsq; nlinarith
  apply hxp; have h2 := congrArg (fun w : E ↦ (2 : ℝ) • w) h'
  rw [smul_smul, smul_smul, hu] at h2; norm_num at h2; exact h2

private lemma inner_segment_le_inner_mul_norm {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    inner ℝ ((1 - u) • x - u • p) p ≤ inner ℝ x p * ‖(1 - u) • x - u • p‖ := by
  set c := inner ℝ x p; set v := (1 - u) • x - u • p
  have hc_sq : c ^ 2 ≤ 1 := by
    have := abs_le.1 (by simpa [hx, hp] using abs_real_inner_le_norm x p); nlinarith
  have hvp : inner ℝ v p = (1 - u) * c - u := by simp [v, inner_sub_left, inner_smul_left, hp, c]
  have hv_sq : ‖v‖ ^ 2 = (1 - u) ^ 2 + u ^ 2 - 2 * u * (1 - u) * c := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu1),
      Real.norm_of_nonneg hu0, hx, hp, mul_one, mul_one, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, c]; ring
  have hid : c ^ 2 * ‖v‖ ^ 2 - (inner ℝ v p) ^ 2 = (c ^ 2 - 1) * u * (u - 2 * (1 - u) * c) := by
    rw [hv_sq, hvp]; ring
  by_cases hc0 : c ≤ 0
  · have hprod : (c ^ 2 - 1) * u * (u - 2 * (1 - u) * c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0) (by nlinarith)
    have h1 := mul_nonneg (neg_nonneg.2 hc0) (norm_nonneg v)
    have h2 : 0 ≤ -inner ℝ v p := by rw [hvp]; nlinarith
    nlinarith [hid, hprod]
  · push Not at hc0
    by_cases hvp0 : inner ℝ v p ≤ 0; · exact hvp0.trans (mul_nonneg hc0.le (norm_nonneg v))
    push Not at hvp0
    have hprod : 0 ≤ (c ^ 2 - 1) * u * (u - 2 * (1 - u) * c) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0)
        (by rw [hvp] at hvp0; linarith)
    have h1 := mul_nonneg hc0.le (norm_nonneg v); nlinarith [hid, hprod]

/-- Removing an open metric ball $B(p, r)$ of radius $0 < r \le 2$ from $S(E)$ leaves a
**contractible** space in any real inner product space $E$. -/
theorem contractibleSpace_sphere_compl_ball (p : sphere (0 : E) 1) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2) :
    ContractibleSpace ((Metric.ball p r)ᶜ : Set (sphere (0 : E) 1)) := by
  refine (contractible_iff_id_nullhomotopic _).2 ?_
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hneg : -p ∈ (Metric.ball p r)ᶜ := by
    rw [mem_compl_iff, mem_ball, not_lt, Subtype.dist_eq, dist_eq_norm, coe_neg_sphere,
      show (-(p : E) - (p : E)) = (-2 : ℝ) • (p : E) by module, norm_smul,
      Real.norm_of_nonpos (by norm_num), neg_neg, hp, mul_one]; exact hr2
  have hseg : ∀ z : I × ↥((Metric.ball p r)ᶜ : Set (sphere (0 : E) 1)),
      (1 - (z.1 : ℝ)) • (z.2.1 : E) - (z.1 : ℝ) • (p : E) ≠ 0 := fun ⟨u, ⟨q, hq⟩⟩ ↦
    smul_sub_smul_ne_zero_ip (mem_sphere_zero_iff_norm.1 q.2) hp
      (fun h ↦ hq (by rw [mem_ball, Subtype.dist_eq, h, dist_self]; exact hr0)) u
  let F : I × ↥((Metric.ball p r)ᶜ : Set (sphere (0 : E) 1)) → E :=
    fun z ↦ (1 - (z.1 : ℝ)) • (z.2.1 : E) - (z.1 : ℝ) • (p : E)
  have hFc : Continuous F :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).sub
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  let G : I × ↥((Metric.ball p r)ᶜ : Set (sphere (0 : E) 1)) → E := fun z ↦ ‖F z‖⁻¹ • F z
  have hGs : ∀ z, G z ∈ sphere (0 : E) 1 := fun z ↦ by
    rw [mem_sphere_zero_iff_norm]; simp only [G, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hseg z))
  have hGc : ∀ z, (⟨G z, hGs z⟩ : sphere (0 : E) 1) ∈ (Metric.ball p r)ᶜ := by
    rintro ⟨u, ⟨q, hq⟩⟩
    have hqd : r ≤ ‖(q : E) - (p : E)‖ := by
      simpa [mem_compl_iff, mem_ball, Subtype.dist_eq, dist_eq_norm] using hq
    rw [mem_compl_iff, mem_ball, not_lt, Subtype.dist_eq, dist_eq_norm]
    have hq1 := mem_sphere_zero_iff_norm.1 q.2
    have hnp : 0 < ‖F (u, ⟨q, hq⟩)‖ := norm_pos_iff.2 (hseg (u, ⟨q, hq⟩))
    have hin : inner ℝ (G (u, ⟨q, hq⟩)) (p : E) ≤ inner ℝ (q : E) (p : E) := by
      change inner ℝ (‖F (u, ⟨q, hq⟩)‖⁻¹ • F (u, ⟨q, hq⟩)) (p : E) ≤ _
      rw [inner_smul_left, conj_trivial]
      calc ‖F (u, ⟨q, hq⟩)‖⁻¹ * inner ℝ (F (u, ⟨q, hq⟩)) (p : E)
          ≤ ‖F (u, ⟨q, hq⟩)‖⁻¹ * (inner ℝ (q : E) (p : E) * ‖F (u, ⟨q, hq⟩)‖) :=
            mul_le_mul_of_nonneg_left (inner_segment_le_inner_mul_norm hq1 hp u.2.1 u.2.2)
              (inv_nonneg.2 hnp.le)
        _ = inner ℝ (q : E) (p : E) := by field_simp [hnp.ne']
    have hsq1 : ‖G (u, ⟨q, hq⟩) - (p : E)‖ ^ 2 = 2 - 2 * inner ℝ (G (u, ⟨q, hq⟩)) (p : E) := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 (hGs _), hp]; ring
    have hsq2 : ‖(q : E) - (p : E)‖ ^ 2 = 2 - 2 * inner ℝ (q : E) (p : E) := by
      rw [norm_sub_sq_real, hq1, hp]; ring
    have hsq := sq_le_sq' (by linarith [norm_nonneg ((q : E) - p)]) hqd
    nlinarith [norm_nonneg (G (u, ⟨q, hq⟩) - (p : E))]
  refine ⟨⟨-p, hneg⟩, ⟨{
    toFun := fun z ↦ ⟨⟨G z, hGs z⟩, hGc z⟩
    continuous_toFun := (((hFc.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (hseg z)).smul hFc).subtype_mk
      hGs).subtype_mk hGc
    map_zero_left := fun ⟨q, _⟩ ↦ Subtype.ext <| Subtype.ext <| by
      simp [G, F, mem_sphere_zero_iff_norm.1 q.2]
    map_one_left := fun _ ↦ Subtype.ext <| Subtype.ext <| by simp [G, F, hp] }⟩⟩

/-- Ambient set-difference version: `sphere (0 : E) 1 \ Metric.ball (p : E) r` is contractible. -/
theorem contractibleSpace_sphere_sdiff_ball (p : sphere (0 : E) 1) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2) :
    ContractibleSpace ↥(sphere (0 : E) 1 \ Metric.ball (p : E) r) := by
  let _ := contractibleSpace_sphere_compl_ball p hr0 hr2
  let e : ((Metric.ball p r)ᶜ : Set (sphere (0 : E) 1)) ≃ₜ
      ↥(sphere (0 : E) 1 \ Metric.ball (p : E) r) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (by simpa [mem_ball, Subtype.dist_eq] using h)⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (by simpa [mem_ball, Subtype.dist_eq] using h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.symm.contractibleSpace

/-- Sharpness at $r = 0$: removing the empty ball leaves $S(E)$, which is not contractible. -/
theorem not_contractibleSpace_sphere_compl_ball_zero [FiniteDimensional ℝ E] [Nontrivial E]
    (p : sphere (0 : E) 1) : ¬ ContractibleSpace ((Metric.ball p 0)ᶜ : Set (sphere (0 : E) 1)) := by
  intro h; let _ := h
  have e : ((Metric.ball p 0)ᶜ : Set (sphere (0 : E) 1)) ≃ₜ sphere (0 : E) 1 :=
    (Homeomorph.setCongr (by rw [Metric.ball_zero, compl_empty])).trans (Homeomorph.Set.univ _)
  exact not_contractibleSpace_sphere e.symm.contractibleSpace

omit [InnerProductSpace ℝ E] in
/-- Sharpness for $r > 2$: removing an open ball of radius $> 2$ leaves the empty set. -/
theorem not_contractibleSpace_sphere_compl_ball_of_two_lt (p : sphere (0 : E) 1) {r : ℝ}
    (hr : 2 < r) : ¬ ContractibleSpace ((Metric.ball p r)ᶜ : Set (sphere (0 : E) 1)) := by
  intro h; let _ := h
  obtain ⟨q, hq⟩ := (inferInstance : Nonempty ((Metric.ball p r)ᶜ : Set (sphere (0 : E) 1))).some
  apply hq; rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
  have h1 := norm_sub_le (q : E) (p : E)
  rw [mem_sphere_zero_iff_norm.1 q.2, mem_sphere_zero_iff_norm.1 p.2] at h1; linarith

end SphereComplBall

/-! ### 7. Polytope/disk transfer lemma and concrete witnesses -/

section TransferAndWitnesses

/-- Transfer homeomorphism for a space $P$ homeomorphic to the closed unit disk $D^k$. -/
def collapsedSphereBundleTransfer {P : Type*} [TopologicalSpace P] {k m : ℕ}
    {K_P : Set P} {K : Set (EuclideanSpace ℝ (Fin k))}
    (φ : P ≃ₜ closedDisk k) (hK : ∀ p : P, p ∈ K_P ↔ (φ p : EuclideanSpace ℝ (Fin k)) ∈ K) :
    CollapsedProd P (unitSphere (m + 1)) K_P ≃ₜ CollapsedSphereBundle k m K :=
  CollapsedProd.congr φ (Homeomorph.refl _) hK

@[simp, grind =]
theorem collapsedSphereBundleTransfer_mk {P : Type*} [TopologicalSpace P] {k m : ℕ}
    {K_P : Set P} {K : Set (EuclideanSpace ℝ (Fin k))}
    (φ : P ≃ₜ closedDisk k) (hK : ∀ p : P, p ∈ K_P ↔ (φ p : EuclideanSpace ℝ (Fin k)) ∈ K)
    (p : P × unitSphere (m + 1)) :
    collapsedSphereBundleTransfer φ hK (CollapsedProd.mk p) = CollapsedProd.mk (φ p.1, p.2) := by
  rfl

/-- Negative witness ($K = \emptyset$): without collapsing, the bundle is $D^k \times S^m$. -/
def collapsedSphereBundleEmptyHomeomorph (k m : ℕ) :
    CollapsedSphereBundle k m ∅ ≃ₜ closedDisk k × unitSphere (m + 1) :=
  CollapsedProd.homeomorphProdOfEmpty

/-- Negative witness ($K = \emptyset$, $k \ge 1$): the open collar complement is nonempty. -/
theorem openIndentComplement_empty_nonempty (k m : ℕ) :
    (openIndentComplement (k + 1) m ∅).Nonempty := by
  let e0 : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by
    rw [show e0 = PiLp.single 2 (0 : Fin (k + 1)) (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
  refine ⟨⟨euclideanAppend (k + 1) (m + 1) e0 0, mem_sphere_zero_iff_norm.2 <| norm_eq_one_of_sq <|
    by rw [norm_sq_euclideanAppend, he0, norm_zero]; norm_num⟩, ?_, ?_⟩
  · simp only [euclideanSplitLeft_euclideanAppend]; exact norm_ne_zero_iff.1 (by linarith)
  · simp only [euclideanSplitLeft_euclideanAppend, he0, indentRadius_empty]; norm_num

/-- Positive witness ($k = 1, m = 0$): $(D^1 \times S^0) / {\sim_{S^0}} \simeq_t S^1$. -/
def collapsedSphereBundleWitnessOneZero :
    CollapsedSphereBundle 1 0 (unitSphere 1) ≃ₜ unitSphere 2 :=
  collapsedSphereBundleFullHomeo 1 0

/-- Positive witness ($k = 2, m = 2$): $(D^2 \times S^2) / {\sim_{S^1}} \simeq_t S^4$. -/
def collapsedSphereBundleWitnessTwoTwo :
    CollapsedSphereBundle 2 2 (unitSphere 2) ≃ₜ unitSphere 5 :=
  collapsedSphereBundleFullHomeo 2 2

/-- Positive witness ($k = 3, m = 2$): $(D^3 \times S^2) / {\sim_{S^2}} \simeq_t S^5$. -/
def collapsedSphereBundleWitnessThreeTwo :
    CollapsedSphereBundle 3 2 (unitSphere 3) ≃ₜ unitSphere 6 :=
  collapsedSphereBundleFullHomeo 3 2

/-- Edge-case witness ($k = 0, m = 2$): $(D^0 \times S^2) / {\sim_{\emptyset}} \simeq_t S^2$. -/
def collapsedSphereBundleWitnessZeroTwo :
    CollapsedSphereBundle 0 2 (unitSphere 0) ≃ₜ unitSphere 3 :=
  collapsedSphereBundleFullHomeo 0 2

/-- Non-vacuity witness: over $0 \notin K$ ($K \subseteq S^{k-1}$), antipodal points differ. -/
theorem collapsedSphereBundle_rel_witness (k m : ℕ) {K : Set (EuclideanSpace ℝ (Fin k))}
    (hK : K ⊆ unitSphere k) :
    (CollapsedProd.mk ((⟨0, mem_closedBall_self zero_le_one⟩ : closedDisk k),
        unitSphereBasepoint m) : CollapsedSphereBundle k m K) ≠
      CollapsedProd.mk ((⟨0, mem_closedBall_self zero_le_one⟩ : closedDisk k),
        -unitSphereBasepoint m) := by
  intro heq; rcases CollapsedProd.mk_eq_mk_iff.1 heq with ⟨_, hEq | h0K⟩
  · have hv := congrArg (fun s : unitSphere (m + 1) ↦ (s.1 : EuclideanSpace ℝ (Fin (m + 1))) 0) hEq
    simp [unitSphereBasepoint, coe_neg_sphere] at hv; linarith
  · have h := mem_sphere_zero_iff_norm.1 (hK h0K); simp at h

end TransferAndWitnesses
end TauCeti
end
