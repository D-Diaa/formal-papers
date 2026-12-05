module

public import TauCeti.Topology.FiberBundle.Associated.Map
public import TauCeti.Topology.FiberBundle.Associated.Pullback
public import TauCeti.Topology.FiberBundle.Prod

/-!
# Global Sections of Associated Bundles and Frame-Equivariant Maps

Given a principal $G$-bundle $P \to B$ and a continuous left $G$-space $F$, global sections of the
associated fiber bundle $P \times_G F \to B$ correspond bijectively to frame-equivariant maps
$\varphi : P \to F$ satisfying $\varphi(p \cdot g) = g^{-1} \cdot \varphi(p)$, restricting when
inversion in $G$ is continuous to a bijection between continuous global sections and continuous
frame-equivariant maps. This module establishes the set-theoretic and topological correspondences,
naturality under equivariant fiber maps and pullbacks, and trivial-bundle and fiberwise-product
identifications. Adjoint bundles, linear section modules, and separation witnesses are developed in
`PaperLib.Topology.FiberBundle.AssociatedLinear`.

## Main declarations

- `Bundle.AssociatedBundle.IsFrameEquivariant`, `Bundle.AssociatedBundle.toEquivariant`,
  `Bundle.AssociatedBundle.ofEquivariant`,
  `Bundle.AssociatedBundle.sectionEquivFrameEquivariant`,
  `Bundle.AssociatedBundle.contSectionEquivFrameEquivariant`
- `Bundle.AssociatedBundle.mapContSection`, `Bundle.AssociatedBundle.pullbackContSection`,
  `Bundle.AssociatedBundle.trivialPrincipalHomeomorph`,
  `Bundle.AssociatedBundle.trivialContSectionEquiv`,
  `Bundle.AssociatedBundle.trivialFrameEquivariantEquiv`,
  `Bundle.AssociatedBundle.prodEquiv`, `Bundle.AssociatedBundle.prodHomeomorph`,
  `Bundle.AssociatedBundle.prodContSectionEquiv`,
  `Bundle.AssociatedBundle.frameEquivariantProdEquiv`
-/

public section

noncomputable section

open Bundle Filter MulOpposite Set Topology

namespace Bundle.AssociatedBundle

open TauCeti
open TauCeti.AssociatedBundle

/-! ### Frame-equivariant maps on principal total spaces -/

section FrameEquivariant

variable {G B F : Type*} [Group G] {P : B → Type*} [∀ b, MulAction Gᵐᵒᵖ (P b)] [MulAction G F]

variable (G) in
/-- A map `φ : TotalSpace G P → F` is *frame-equivariant* if translating the frame on the right by
`g : G` transforms the fiber coordinate by `g⁻¹` on the left:
`φ ⟨b, op g • p⟩ = g⁻¹ • φ ⟨b, p⟩` for all `b : B`, `p : P b`, and `g : G`. -/
def IsFrameEquivariant (φ : TotalSpace G P → F) : Prop :=
  ∀ (b : B) (p : P b) (g : G), φ ⟨b, op g • p⟩ = g⁻¹ • φ ⟨b, p⟩

/-- Definitional expansion of `IsFrameEquivariant`. -/
theorem isFrameEquivariant_def {φ : TotalSpace G P → F} :
    IsFrameEquivariant G φ = ∀ (b : B) (p : P b) (g : G), φ ⟨b, op g • p⟩ = g⁻¹ • φ ⟨b, p⟩ := (rfl)

/-- Characterization of `IsFrameEquivariant` by right-frame translation. -/
@[grind =] theorem isFrameEquivariant_iff {φ : TotalSpace G P → F} :
    IsFrameEquivariant G φ ↔
      ∀ (b : B) (p : P b) (g : G), φ ⟨b, op g • p⟩ = g⁻¹ • φ ⟨b, p⟩ := Iff.rfl

/-- Pointwise equivariance rule for a frame-equivariant map. -/
theorem IsFrameEquivariant.apply_smul {φ : TotalSpace G P → F} (hφ : IsFrameEquivariant G φ)
    (b : B) (p : P b) (g : G) : φ ⟨b, op g • p⟩ = g⁻¹ • φ ⟨b, p⟩ := hφ b p g

/-- A frame-equivariant map satisfies `g • φ ⟨b, op g • p⟩ = φ ⟨b, p⟩`. -/
theorem IsFrameEquivariant.smul_apply_smul {φ : TotalSpace G P → F}
    (hφ : IsFrameEquivariant G φ) (b : B) (p : P b) (g : G) :
    g • φ ⟨b, op g • p⟩ = φ ⟨b, p⟩ := by rw [hφ.apply_smul, smul_inv_smul]

/-- Equivalent characterization of `IsFrameEquivariant` in the form
`g • φ ⟨b, op g • p⟩ = φ ⟨b, p⟩`. -/
theorem isFrameEquivariant_iff_smul_eq {φ : TotalSpace G P → F} :
    IsFrameEquivariant G φ ↔ ∀ (b : B) (p : P b) (g : G), g • φ ⟨b, op g • p⟩ = φ ⟨b, p⟩ := by
  refine ⟨fun h b p g ↦ h.smul_apply_smul b p g, fun h b p g ↦ ?_⟩
  rw [← h b p g, inv_smul_smul]

/-- Total-space right-action form of `IsFrameEquivariant`. -/
theorem IsFrameEquivariant.apply_op_smul {φ : TotalSpace G P → F}
    (hφ : IsFrameEquivariant G φ) (x : TotalSpace G P) (g : G) :
    φ (op g • x) = g⁻¹ • φ x := hφ x.proj x.2 g

/-- Characterization of `IsFrameEquivariant` via the right `G`-action on `TotalSpace G P`. -/
theorem isFrameEquivariant_iff_op_smul {φ : TotalSpace G P → F} :
    IsFrameEquivariant G φ ↔ ∀ (x : TotalSpace G P) (g : G), φ (op g • x) = g⁻¹ • φ x :=
  ⟨fun h x g ↦ h x.proj x.2 g, fun h b p g ↦ h ⟨b, p⟩ g⟩

/-- Congruence of `IsFrameEquivariant` under pointwise equality of maps. -/
theorem IsFrameEquivariant.congr {φ ψ : TotalSpace G P → F} (hφ : IsFrameEquivariant G φ)
    (h : ∀ x, φ x = ψ x) : IsFrameEquivariant G ψ := by
  intro b p g
  rw [← h, ← h, hφ.apply_smul]

/-- Pointwise equal maps have equivalent frame-equivariance predicates. -/
theorem isFrameEquivariant_congr {φ ψ : TotalSpace G P → F} (h : ∀ x, φ x = ψ x) :
    IsFrameEquivariant G φ ↔ IsFrameEquivariant G ψ :=
  ⟨fun hφ ↦ hφ.congr h, fun hψ ↦ hψ.congr fun x ↦ (h x).symm⟩

/-- A constant map valued in a `G`-fixed point of `F` is frame-equivariant. -/
theorem isFrameEquivariant_const_of_mem_fixedPoints {v : F} (hv : v ∈ MulAction.fixedPoints G F) :
    IsFrameEquivariant G (fun _ : TotalSpace G P ↦ v) := by
  intro _ _ g
  exact (hv g⁻¹).symm

/-- Over any nonempty fiber `P b₀`, the constant map at `v : F` is frame-equivariant if and only if
`v` is fixed by `G`. -/
theorem isFrameEquivariant_const_iff {b₀ : B} (p₀ : P b₀) {v : F} :
    IsFrameEquivariant G (fun _ : TotalSpace G P ↦ v) ↔ v ∈ MulAction.fixedPoints G F := by
  refine ⟨fun h g ↦ ?_, isFrameEquivariant_const_of_mem_fixedPoints⟩
  simpa only [inv_inv] using (h b₀ p₀ g⁻¹).symm

/-- Postcomposition with a `G`-equivariant map `f : F →[G] F'` preserves frame-equivariance. -/
theorem IsFrameEquivariant.comp_mulActionHom {F' : Type*} [MulAction G F'] (f : F →[G] F')
    {φ : TotalSpace G P → F} (hφ : IsFrameEquivariant G φ) : IsFrameEquivariant G (f ∘ φ) := by
  intro b p g
  simp only [Function.comp_apply, hφ.apply_smul, f.map_smul]

/-- Postcomposition with an injective `G`-equivariant map reflects and preserves
frame-equivariance. -/
theorem isFrameEquivariant_comp_of_injective {F' : Type*} [MulAction G F'] (f : F →[G] F')
    (hf : Function.Injective f) {φ : TotalSpace G P → F} :
    IsFrameEquivariant G (f ∘ φ) ↔ IsFrameEquivariant G φ := by
  refine ⟨fun h b p g ↦ hf ?_, fun h ↦ h.comp_mulActionHom f⟩
  simpa only [Function.comp_apply, f.map_smul] using h b p g

/-- Precomposition with the canonical lift `Pullback.lift u` of a principal pullback preserves
frame-equivariance. -/
theorem IsFrameEquivariant.comp_pullbackLift {B' : Type*} (u : B' → B)
    {φ : TotalSpace G P → F} (hφ : IsFrameEquivariant G φ) :
    IsFrameEquivariant G (φ ∘ Pullback.lift u) := by
  intro b' p g
  exact hφ (u b') p g

/-- Precomposition with a family of right `G`-equivariant fiber maps preserves
frame-equivariance. -/
theorem IsFrameEquivariant.comp_equivariantFiberMap {B' : Type*} {u : B' → B}
    {Q : B' → Type*} [∀ b', MulAction Gᵐᵒᵖ (Q b')] (Ψ : ∀ b', Q b' → P (u b'))
    (hΨ : ∀ (b' : B') (q : Q b') (g : G), Ψ b' (op g • q) = op g • Ψ b' q)
    {φ : TotalSpace G P → F} (hφ : IsFrameEquivariant G φ) :
    IsFrameEquivariant G (fun z : TotalSpace G Q ↦ φ ⟨u z.proj, Ψ z.proj z.2⟩) := by
  intro b' q g
  dsimp only
  rw [hΨ, hφ.apply_smul]

/-- Pairing two maps into a product `G`-space is frame-equivariant if and only if both components
are frame-equivariant. -/
theorem isFrameEquivariant_prodMk_iff {F₁ F₂ : Type*} [MulAction G F₁] [MulAction G F₂]
    {φ₁ : TotalSpace G P → F₁} {φ₂ : TotalSpace G P → F₂} :
    IsFrameEquivariant G (fun x ↦ (φ₁ x, φ₂ x)) ↔
      IsFrameEquivariant G φ₁ ∧ IsFrameEquivariant G φ₂ := by
  simp only [isFrameEquivariant_iff, Prod.smul_mk, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨fun b p g ↦ (h b p g).1, fun b p g ↦ (h b p g).2⟩,
    fun h b p g ↦ ⟨h.1 b p g, h.2 b p g⟩⟩

end FrameEquivariant

/-! ### Set-theoretic and topological section equivalences -/

section SectionEquivAlgebraic

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [MulAction G F]

/-- In a principal bundle, a frame-equivariant map transforms across two frames over the same base
point by the principal division map. -/
theorem IsFrameEquivariant.apply_eq_division_smul {φ : TotalSpace G P → F}
    (hφ : IsFrameEquivariant G φ) {b : B} (p q : P b) :
    φ ⟨b, p⟩ = PrincipalBundle.division G p q • φ ⟨b, q⟩ := by
  have h := hφ b q (PrincipalBundle.division G q p)
  rw [PrincipalBundle.smul_division, PrincipalBundle.inv_division] at h
  exact h

end SectionEquivAlgebraic

section SectionEquiv

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

variable (G) in
/-- The frame-equivariant map `TotalSpace G P → F` associated with a global section `s : ∀ b,
AssociatedBundle G P F b`, sending `⟨b, p⟩` to the unique `v : F` with `mk G p v = s b`. -/
def toEquivariant (s : ∀ b, AssociatedBundle G P F b) (x : TotalSpace G P) : F :=
  (Equiv.ofBijective (mk G x.2) (mk_bijective x.2)).symm (s x.proj)

/-- Definitional expansion of `toEquivariant`. -/
theorem toEquivariant_def (s : ∀ b, AssociatedBundle G P F b) (x : TotalSpace G P) :
    toEquivariant G s x = (Equiv.ofBijective (mk G x.2) (mk_bijective x.2)).symm (s x.proj) := (rfl)

/-- Representing a section value `s b` in the frame `p` via `toEquivariant G s ⟨b, p⟩`. -/
@[simp, grind =] theorem mk_toEquivariant (s : ∀ b, AssociatedBundle G P F b) {b : B} (p : P b) :
    mk G p (toEquivariant G s ⟨b, p⟩) = s b :=
  (Equiv.ofBijective (mk G p) (mk_bijective p)).apply_symm_apply (s b)

/-- Characterization of `toEquivariant G s ⟨b, p⟩` as the unique fiber coordinate representing
`s b` in the frame `p`. -/
theorem toEquivariant_eq_iff {s : ∀ b, AssociatedBundle G P F b} {b : B} {p : P b} {v : F} :
    toEquivariant G s ⟨b, p⟩ = v ↔ mk G p v = s b := by
  rw [← (mk_bijective (G := G) (F := F) p).1.eq_iff, mk_toEquivariant, eq_comm]

/-- For every section `s` and every principal frame `p : P b`, there exists a unique `v : F` with
`mk G p v = s b`. -/
theorem existsUnique_mk_eq (s : ∀ b, AssociatedBundle G P F b) {b : B} (p : P b) :
    ∃! v : F, mk G p v = s b :=
  ⟨toEquivariant G s ⟨b, p⟩, mk_toEquivariant s p, fun _ hv ↦ (toEquivariant_eq_iff.mpr hv).symm⟩

/-- Pointwise division formula for `toEquivariant G s ⟨b, p⟩` when `s b = mk G q w`. -/
theorem toEquivariant_of_eq_mk {s : ∀ b, AssociatedBundle G P F b} {b : B} (p : P b)
    {q : P b} {w : F} (hs : s b = mk G q w) :
    toEquivariant G s ⟨b, p⟩ = PrincipalBundle.division G p q • w := by
  rw [toEquivariant_eq_iff, hs, mk_eq_mk_iff]

/-- Evaluation of `toEquivariant` on a section given pointwise by `x ↦ mk G (q x) (w x)`. -/
@[simp] theorem toEquivariant_mk (q : ∀ b, P b) (w : B → F) (b : B) (p : P b) :
    toEquivariant G (fun x ↦ mk G (q x) (w x)) ⟨b, p⟩ = PrincipalBundle.division G p (q b) • w b :=
  toEquivariant_of_eq_mk p rfl

/-- Right-frame equivariance of `toEquivariant G s`. -/
@[simp, grind =]
theorem toEquivariant_smul (s : ∀ b, AssociatedBundle G P F b) (b : B) (p : P b) (g : G) :
    toEquivariant G s ⟨b, op g • p⟩ = g⁻¹ • toEquivariant G s ⟨b, p⟩ := by
  rw [toEquivariant_eq_iff, mk_smul_inv_smul, mk_toEquivariant]

/-- For every global section `s` of `AssociatedBundle G P F`, `toEquivariant G s` is
frame-equivariant. -/
theorem isFrameEquivariant_toEquivariant (s : ∀ b, AssociatedBundle G P F b) :
    IsFrameEquivariant G (toEquivariant G s) := toEquivariant_smul s

/-- `toEquivariant` is injective on global sections of `AssociatedBundle G P F`. -/
theorem toEquivariant_injective : Function.Injective (toEquivariant G (P := P) (F := F)) := by
  intro s₁ s₂ h
  funext b
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  rw [← mk_toEquivariant s₁ p, ← mk_toEquivariant s₂ p, congrFun h ⟨b, p⟩]

/-- The global section of `AssociatedBundle G P F` descended from a frame-equivariant map
`φ : TotalSpace G P → F`. At each `b : B`, `[p, φ ⟨b, p⟩]` is constant along the single
`Gᵐᵒᵖ`-orbit `P b` (`ofEquivariant_eq_mk`). -/
def ofEquivariant (φ : TotalSpace G P → F) (hφ : IsFrameEquivariant G φ) (b : B) :
    AssociatedBundle G P F b :=
  Quotient.liftOn'
    (Quotient.mk'' ((FiberBundle.homeomorphAt G P b).symm 1) :
      MulAction.orbitRel.Quotient Gᵐᵒᵖ (P b)) (fun p : P b ↦ mk G p (φ ⟨b, p⟩))
    (by
      rintro p q ⟨g, rfl⟩; induction g using MulOpposite.rec' with
      | h g => dsimp only; rw [hφ.apply_smul, mk_smul_inv_smul])

/-- Definitional evaluation of `ofEquivariant` in the preferred identity-coordinate frame at `b`. -/
theorem ofEquivariant_def (φ : TotalSpace G P → F) (hφ : IsFrameEquivariant G φ) (b : B) :
    ofEquivariant φ hφ b = mk G ((FiberBundle.homeomorphAt G P b).symm 1)
        (φ ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩) := (rfl)

/-- The section `ofEquivariant φ hφ` equals `mk G p (φ ⟨b, p⟩)` in every principal frame `p : P b`,
independently of the choice of `p`. -/
theorem ofEquivariant_eq_mk (φ : TotalSpace G P → F) (hφ : IsFrameEquivariant G φ)
    {b : B} (p : P b) : ofEquivariant φ hφ b = mk G p (φ ⟨b, p⟩) := by
  rw [ofEquivariant_def, mk_eq_mk_iff]
  exact hφ.apply_eq_division_smul _ p

/-- Round-trip identity `toEquivariant G (ofEquivariant φ hφ) x = φ x`. -/
@[simp, grind =]
theorem toEquivariant_ofEquivariant (φ : TotalSpace G P → F) (hφ : IsFrameEquivariant G φ)
    (x : TotalSpace G P) : toEquivariant G (ofEquivariant φ hφ) x = φ x := by
  rcases x with ⟨b, p⟩
  rw [toEquivariant_eq_iff, ofEquivariant_eq_mk φ hφ p]

/-- Round-trip identity `ofEquivariant (toEquivariant G s) _ b = s b`. -/
@[simp, grind =] theorem ofEquivariant_toEquivariant (s : ∀ b, AssociatedBundle G P F b) (b : B) :
    ofEquivariant (toEquivariant G s) (isFrameEquivariant_toEquivariant s) b = s b := by
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  rw [ofEquivariant_eq_mk _ _ p, mk_toEquivariant]

variable (G P F) in
/-- Set-theoretic equivalence between global sections of `AssociatedBundle G P F` and
frame-equivariant maps `TotalSpace G P → F`, requiring no continuity assumptions on the group
operations of `G`. -/
def sectionEquivFrameEquivariant :
    (∀ b, AssociatedBundle G P F b) ≃ {φ : TotalSpace G P → F // IsFrameEquivariant G φ} where
  toFun s := ⟨toEquivariant G s, isFrameEquivariant_toEquivariant s⟩
  invFun φ := ofEquivariant φ.1 φ.2
  left_inv s := funext (ofEquivariant_toEquivariant s)
  right_inv φ := Subtype.ext (funext (toEquivariant_ofEquivariant φ.1 φ.2))

/-- Definitional forward formula for `sectionEquivFrameEquivariant`. -/
theorem sectionEquivFrameEquivariant_def (s : ∀ b, AssociatedBundle G P F b) :
    (sectionEquivFrameEquivariant G P F s).1 = toEquivariant G s := (rfl)

/-- Forward evaluation formula for `sectionEquivFrameEquivariant`. -/
@[simp, grind =] theorem sectionEquivFrameEquivariant_apply (s : ∀ b, AssociatedBundle G P F b)
    (x : TotalSpace G P) : (sectionEquivFrameEquivariant G P F s).1 x = toEquivariant G s x := (rfl)

/-- Inverse evaluation formula for `sectionEquivFrameEquivariant`. -/
@[simp, grind =] theorem sectionEquivFrameEquivariant_symm_apply
    (φ : {φ : TotalSpace G P → F // IsFrameEquivariant G φ}) (b : B) :
    (sectionEquivFrameEquivariant G P F).symm φ b = ofEquivariant φ.1 φ.2 b := (rfl)

/-- Every continuous frame-equivariant map `φ : TotalSpace G P → F` descends to a continuous global
section `ofEquivariant φ hφ` of `AssociatedBundle G P F`, with no continuity assumptions on the
group operations of `G`. -/
theorem continuous_totalSpaceMk_ofEquivariant (φ : TotalSpace G P → F)
    (hφ : IsFrameEquivariant G φ) (hcont : Continuous φ) : Continuous fun b : B ↦
      (⟨b, ofEquivariant φ hφ b⟩ : TotalSpace F (AssociatedBundle G P F)) := by
  rw [(FiberBundle.isQuotientMap_proj G P).continuous_iff]
  refine (Continuous.totalSpaceMk_associatedBundleMk
    (f := π G P) (p := fun x : TotalSpace G P ↦ x.2) continuous_id hcont).congr fun x ↦ ?_
  rcases x with ⟨b, p⟩
  exact congrArg (TotalSpace.mk b) (ofEquivariant_eq_mk φ hφ p).symm

/-- When inversion in `G` is continuous, the frame-equivariant map `toEquivariant G s` associated
with any continuous global section `s` of `AssociatedBundle G P F` is continuous on
`TotalSpace G P`. -/
theorem continuous_toEquivariant [ContinuousInv G] {s : ∀ b, AssociatedBundle G P F b}
    (hs : Continuous fun b : B ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))) :
    Continuous (toEquivariant G s) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  set e := trivializationAt G P x₀.proj
  set eA := trivializationAt F (AssociatedBundle G P F) x₀.proj
  have hb₀ : x₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt G P x₀.proj
  have heA : eA.baseSet = e.baseSet := baseSet_trivializationAt x₀.proj
  have hg : ContinuousAt (fun x : TotalSpace G P ↦ (e x).2⁻¹) x₀ :=
    (continuous_snd.continuousAt.comp (e.continuousAt (e.mem_source.mpr hb₀))).inv
  have hsA : ContinuousAt (fun x : TotalSpace G P ↦ (eA ⟨x.proj, s x.proj⟩).2) x₀ :=
    continuous_snd.continuousAt.comp <| (eA.continuousAt (eA.mem_source.mpr (heA ▸ hb₀))).comp
        (hs.comp (FiberBundle.continuous_proj G P)).continuousAt
  refine (hg.smul hsA).congr ?_
  filter_upwards [(FiberBundle.continuous_proj G P).continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hb₀)] with x hx
  rcases x with ⟨b, p⟩
  change (e ⟨b, p⟩).2⁻¹ • (eA ⟨b, s b⟩).2 = toEquivariant G s ⟨b, p⟩
  rw [← mk_toEquivariant s p, trivializationAt_mk_snd hx p, inv_smul_smul]

/-- Assuming `[ContinuousInv G]`, a global section `s` of `AssociatedBundle G P F` is continuous if
and only if its associated frame-equivariant map `toEquivariant G s` is continuous. -/
theorem continuous_section_iff_continuous_toEquivariant [ContinuousInv G]
    {s : ∀ b, AssociatedBundle G P F b} :
    Continuous (fun b : B ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))) ↔
      Continuous (toEquivariant G s) :=
  ⟨continuous_toEquivariant, fun h ↦ by
    simpa only [ofEquivariant_toEquivariant] using
      continuous_totalSpaceMk_ofEquivariant (toEquivariant G s)
        (isFrameEquivariant_toEquivariant s) h⟩

/-- Assuming `[ContinuousInv G]`, the section `ofEquivariant φ hφ` is continuous if and only if
`φ` is continuous on `TotalSpace G P`. -/
theorem continuous_ofEquivariant_iff [ContinuousInv G] {φ : TotalSpace G P → F}
    (hφ : IsFrameEquivariant G φ) : Continuous (fun b : B ↦
        (⟨b, ofEquivariant φ hφ b⟩ : TotalSpace F (AssociatedBundle G P F))) ↔ Continuous φ := by
  rw [continuous_section_iff_continuous_toEquivariant]
  have h : toEquivariant G (ofEquivariant φ hφ) = φ := funext (toEquivariant_ofEquivariant φ hφ)
  rw [h]

variable (G P F) in
/-- Equivalence between continuous global sections of `AssociatedBundle G P F` and continuous
frame-equivariant maps `C(TotalSpace G P, F)`. -/
def contSectionEquivFrameEquivariant [ContinuousInv G] : {s : ∀ b, AssociatedBundle G P F b //
        Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))} ≃
      {φ : C(TotalSpace G P, F) // IsFrameEquivariant G ⇑φ} where
  toFun s := ⟨⟨toEquivariant G s.1, continuous_toEquivariant s.2⟩,
    isFrameEquivariant_toEquivariant s.1⟩
  invFun φ := ⟨ofEquivariant φ.1 φ.2,
    continuous_totalSpaceMk_ofEquivariant φ.1 φ.2 φ.1.continuous⟩
  left_inv s := Subtype.ext (funext (ofEquivariant_toEquivariant s.1))
  right_inv φ := Subtype.ext (ContinuousMap.ext (toEquivariant_ofEquivariant φ.1 φ.2))

/-- Definitional forward formula for `contSectionEquivFrameEquivariant`. -/
theorem contSectionEquivFrameEquivariant_def [ContinuousInv G]
    (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))}) :
    ⇑(contSectionEquivFrameEquivariant G P F s).1 = toEquivariant G s.1 := (rfl)

/-- Forward evaluation formula for `contSectionEquivFrameEquivariant`. -/
@[simp, grind =] theorem contSectionEquivFrameEquivariant_apply [ContinuousInv G]
    (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))}) (x : TotalSpace G P) :
    (contSectionEquivFrameEquivariant G P F s).1 x = toEquivariant G s.1 x := (rfl)

/-- Inverse evaluation formula for `contSectionEquivFrameEquivariant`. -/
@[simp, grind =] theorem contSectionEquivFrameEquivariant_symm_apply [ContinuousInv G]
    (φ : {φ : C(TotalSpace G P, F) // IsFrameEquivariant G ⇑φ}) (b : B) :
    ((contSectionEquivFrameEquivariant G P F).symm φ).1 b = ofEquivariant φ.1 φ.2 b := (rfl)

end SectionEquiv

/-! ### Functoriality, pullbacks, trivial principal bundles, and fiberwise products -/

section Functoriality

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F F' : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']

/-- Naturality of `toEquivariant` under pushforward along a `G`-equivariant fiber map. -/
@[simp]
theorem toEquivariant_map (f : F →[G] F') (s : ∀ b, AssociatedBundle G P F b) (x : TotalSpace G P) :
    toEquivariant G (fun b ↦ map f (s b)) x = f (toEquivariant G s x) := by
  rcases x with ⟨b, p⟩
  rw [toEquivariant_eq_iff, ← map_mk, mk_toEquivariant]

/-- Naturality of `ofEquivariant` under postcomposition with a `G`-equivariant fiber map. -/
@[simp, grind =] theorem ofEquivariant_comp_mulActionHom (f : F →[G] F') (φ : TotalSpace G P → F)
    (hφ : IsFrameEquivariant G φ) (b : B) :
    ofEquivariant (f ∘ φ) (hφ.comp_mulActionHom f) b = map f (ofEquivariant φ hφ b) := by
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  rw [ofEquivariant_eq_mk _ _ p, ofEquivariant_eq_mk _ _ p, map_mk, Function.comp_apply]

/-- Pushforward of a continuous global section of `AssociatedBundle G P F` along a continuous
`G`-equivariant fiber map `f : F →[G] F'`. -/
def mapContSection (f : F →[G] F') (hf : Continuous f) (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))}) :
    {s' : ∀ b, AssociatedBundle G P F' b //
      Continuous fun b ↦ (⟨b, s' b⟩ : TotalSpace F' (AssociatedBundle G P F'))} :=
  ⟨fun b ↦ map f (s.1 b),
    ((continuous_totalSpaceMap (P := P) f hf).comp s.2).congr fun b ↦ by
      obtain ⟨p, w, hw⟩ := exists_mk (s.1 b)
      simp only [Function.comp_apply, ← hw, totalSpaceMap_mk, map_mk]⟩

/-- Evaluation formula for `mapContSection`. -/
@[simp, grind =] theorem mapContSection_apply (f : F →[G] F') (hf : Continuous f)
    (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))}) (b : B) :
    (mapContSection f hf s).1 b = map f (s.1 b) := (rfl)

/-- Naturality of `contSectionEquivFrameEquivariant` under postcomposition with a continuous
`G`-equivariant map `f : F →[G] F'`. -/
theorem contSectionEquivFrameEquivariant_mapContSection [ContinuousInv G]
    (f : F →[G] F') (hf : Continuous f) (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))}) :
    (contSectionEquivFrameEquivariant G P F' (mapContSection f hf s)).1 =
      (⟨f, hf⟩ : C(F, F')).comp (contSectionEquivFrameEquivariant G P F s).1 := by
  ext x
  rw [contSectionEquivFrameEquivariant_apply]
  have hsec : (mapContSection f hf s).1 = fun b ↦ map f (s.1 b) :=
    funext (mapContSection_apply f hf s)
  rw [hsec, toEquivariant_map]; rfl

end Functoriality

section Pullback

variable {G B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [Group G] [TopologicalSpace G] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- Naturality of `toEquivariant` under pullback along a continuous base map `u`. -/
@[simp] theorem toEquivariant_pullback (u : K) (s : ∀ b, AssociatedBundle G P F b)
    (z : TotalSpace G ((u : B' → B) *ᵖ P)) : toEquivariant G (fun x : B' ↦ (pullbackEquiv u x).symm
        (show ((u : B' → B) *ᵖ (AssociatedBundle G P F)) x from s (u x))) z =
      toEquivariant G s (Pullback.lift (u : B' → B) z) := by
  rcases z with ⟨x, p⟩
  rw [toEquivariant_eq_iff, Pullback.lift_mk (F := G) (E := P) (u : B' → B) x p]
  apply (pullbackEquiv u x).injective
  rw [pullbackEquiv_mk (G := G) (P := P) (F := F) u x p, Equiv.apply_symm_apply]
  exact mk_toEquivariant s (show P (u x) from p)

/-- Naturality of `ofEquivariant` under precomposition with `Pullback.lift u`. -/
@[simp, grind =] theorem ofEquivariant_comp_pullbackLift (u : K) (φ : TotalSpace G P → F)
    (hφ : IsFrameEquivariant G φ) (x : B') :
    ofEquivariant (φ ∘ Pullback.lift (u : B' → B)) (hφ.comp_pullbackLift (u : B' → B)) x =
      (pullbackEquiv u x).symm
        (show ((u : B' → B) *ᵖ (AssociatedBundle G P F)) x from ofEquivariant φ hφ (u x)) := by
  let p : ((u : B' → B) *ᵖ P) x := (FiberBundle.homeomorphAt G P (u x)).symm 1
  rw [ofEquivariant_eq_mk (P := (u : B' → B) *ᵖ P) _ _ p,
    ofEquivariant_eq_mk (P := P) _ _ p, Function.comp_apply,
    Pullback.lift_mk (F := G) (E := P) (u : B' → B) x p]
  exact (pullbackEquiv_symm_mk (G := G) (P := P) (F := F) u x p (φ ⟨u x, p⟩)).symm

/-- Pullback of a continuous global section of `AssociatedBundle G P F` along a continuous base map
`u : C(B', B)` into a continuous global section of `AssociatedBundle G (⇑u *ᵖ P) F`. -/
def pullbackContSection (u : C(B', B)) (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))}) :
    {s' : ∀ x, AssociatedBundle G (⇑u *ᵖ P) F x //
      Continuous fun x ↦ (⟨x, s' x⟩ : TotalSpace F (AssociatedBundle G (⇑u *ᵖ P) F))} :=
  ⟨fun x ↦ (pullbackEquiv u x).symm
      (show (⇑u *ᵖ (AssociatedBundle G P F)) x from s.1 (u x)),
    (((pullbackHomeomorph (G := G) (P := P) (F := F) u).symm.continuous.comp
      ((Pullback.continuous_iff (F := F) (E := AssociatedBundle G P F) (f := ⇑u) (g := fun x : B' ↦
          (⟨x, show (⇑u *ᵖ (AssociatedBundle G P F)) x from s.1 (u x)⟩ :
            TotalSpace F (⇑u *ᵖ (AssociatedBundle G P F))))).mpr
        ⟨continuous_id, s.2.comp u.continuous⟩)).congr fun x ↦
      pullbackHomeomorph_symm_apply u ⟨x, show (⇑u *ᵖ (AssociatedBundle G P F)) x from s.1 (u x)⟩)⟩

/-- Evaluation formula for `pullbackContSection`. -/
@[simp, grind =] theorem pullbackContSection_apply (u : C(B', B))
    (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))}) (x : B') :
    (pullbackContSection u s).1 x =
      (pullbackEquiv u x).symm (show (⇑u *ᵖ (AssociatedBundle G P F)) x from s.1 (u x)) := (rfl)

/-- Pullback of continuous global sections along `u : C(B', B)` corresponds under
`contSectionEquivFrameEquivariant` to precomposition with `Pullback.lift u`. -/
theorem contSectionEquivFrameEquivariant_pullbackContSection [ContinuousInv G] (u : C(B', B))
    (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))}) :
    (contSectionEquivFrameEquivariant G (⇑u *ᵖ P) F (pullbackContSection u s)).1 =
      (contSectionEquivFrameEquivariant G P F s).1.comp
        ⟨Pullback.lift ⇑u, Pullback.continuous_lift G P u⟩ := by
  ext z
  rw [contSectionEquivFrameEquivariant_apply]
  have hsec : (pullbackContSection u s).1 = fun x : B' ↦ (pullbackEquiv u x).symm
        (show (⇑u *ᵖ (AssociatedBundle G P F)) x from s.1 (u x)) :=
    funext (pullbackContSection_apply u s)
  rw [hsec, toEquivariant_pullback]; rfl

end Pullback

section TrivialPrincipal

variable {G B F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

private theorem trivial_unit_coord_mk (b : B) (g : Bundle.Trivial B G b) (v : F) :
    (Equiv.ofBijective (mk G (P := Bundle.Trivial B G) (F := F) (1 : Bundle.Trivial B G b))
      (mk_bijective (G := G) (P := Bundle.Trivial B G) (F := F)
        (1 : Bundle.Trivial B G b))).symm (mk G (P := Bundle.Trivial B G) g v) = g • v := by
  let e := Equiv.ofBijective (mk G (P := Bundle.Trivial B G) (F := F) (1 : Bundle.Trivial B G b))
    (mk_bijective (G := G) (P := Bundle.Trivial B G) (F := F) (1 : Bundle.Trivial B G b))
  apply e.injective
  rw [e.apply_symm_apply]
  change mk G (P := Bundle.Trivial B G) (F := F) g v =
    mk G (P := Bundle.Trivial B G) (F := F) (1 : Bundle.Trivial B G b) (g • v)
  rw [← mk_smul]
  have hg : op g • (1 : Bundle.Trivial B G b) = g := one_mul g
  rw [hg]

variable (G B F) in
/-- Canonical homeomorphism `(B × G) ×_G F ≃ₜ B × F` over `B` sending `⟨b, mk G g v⟩` to
`(b, g • v)`, with inverse sending `(b, w)` to `⟨b, mk G 1 w⟩`. -/
def trivialPrincipalHomeomorph :
    TotalSpace F (AssociatedBundle G (Bundle.Trivial B G) F) ≃ₜ B × F where
  toFun z := (z.proj,
    (Equiv.ofBijective (mk G (P := Bundle.Trivial B G) (1 : Bundle.Trivial B G z.proj))
      (mk_bijective (1 : Bundle.Trivial B G z.proj))).symm z.2)
  invFun x := ⟨x.1, mk G (P := Bundle.Trivial B G) (1 : Bundle.Trivial B G x.1) x.2⟩
  left_inv z := by
    rcases z with ⟨b, y⟩
    exact congrArg (TotalSpace.mk b)
      ((Equiv.ofBijective (mk G (P := Bundle.Trivial B G) (1 : Bundle.Trivial B G b))
        (mk_bijective (1 : Bundle.Trivial B G b))).apply_symm_apply y)
  right_inv x := by
    rcases x with ⟨b, w⟩
    exact Prod.ext rfl
      ((Equiv.ofBijective (mk G (P := Bundle.Trivial B G) (1 : Bundle.Trivial B G b))
        (mk_bijective (1 : Bundle.Trivial B G b))).symm_apply_apply w)
  continuous_toFun := by
    rw [(isOpenQuotientMap_totalSpaceMk_mk G (Bundle.Trivial B G) F).isQuotientMap.continuous_iff]
    have hprod := (Bundle.Trivial.homeomorphProd B G).continuous.comp
      (continuous_fst : Continuous (Prod.fst : TotalSpace G (Bundle.Trivial B G) × F → _))
    refine (hprod.fst.prodMk (hprod.snd.smul continuous_snd)).congr fun x ↦ ?_
    rcases x with ⟨⟨b, g⟩, v⟩
    exact Prod.ext rfl (trivial_unit_coord_mk b g v).symm
  continuous_invFun := by
    have hp : Continuous fun x : B × F ↦ TotalSpace.mk' G x.1 (1 : Bundle.Trivial B G x.1) :=
      ((Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
        (continuous_fst.prodMk (continuous_const (y := (1 : G))))).congr fun _ ↦ rfl
    exact Continuous.totalSpaceMk_associatedBundleMk hp continuous_snd

/-- `trivialPrincipalHomeomorph` preserves the base projection. -/
@[simp, grind =] theorem trivialPrincipalHomeomorph_fst
    (z : TotalSpace F (AssociatedBundle G (Bundle.Trivial B G) F)) :
    (trivialPrincipalHomeomorph G B F z).1 = z.proj := (rfl)

/-- Evaluation of `trivialPrincipalHomeomorph` on a quotient element `⟨b, mk G g v⟩`. -/
@[simp, grind =] theorem trivialPrincipalHomeomorph_mk (b : B) (g : Bundle.Trivial B G b) (v : F) :
    trivialPrincipalHomeomorph G B F ⟨b, mk G (P := Bundle.Trivial B G) g v⟩ = (b, g • v) :=
  Prod.ext rfl (trivial_unit_coord_mk b g v)

/-- Evaluation of the inverse of `trivialPrincipalHomeomorph` on a pair in `B × F`. -/
@[simp, grind =] theorem trivialPrincipalHomeomorph_symm_apply (x : B × F) :
    (trivialPrincipalHomeomorph G B F).symm x =
      ⟨x.1, mk G (P := Bundle.Trivial B G) (1 : Bundle.Trivial B G x.1) x.2⟩ := (rfl)

variable (G B F) in
/-- Continuous global sections of `(B × G) ×_G F` correspond bijectively to `C(B, F)` via
`trivialPrincipalHomeomorph`, without any continuity assumption on the group operations of `G`. -/
def trivialContSectionEquiv : {s : ∀ b, AssociatedBundle G (Bundle.Trivial B G) F b //
        Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G (Bundle.Trivial B G) F))} ≃
      C(B, F) where
  toFun s := ⟨fun b ↦ (trivialPrincipalHomeomorph G B F ⟨b, s.1 b⟩).2,
    continuous_snd.comp ((trivialPrincipalHomeomorph G B F).continuous.comp s.2)⟩
  invFun f := ⟨fun b ↦ mk G (P := Bundle.Trivial B G) (1 : Bundle.Trivial B G b) (f b),
    ((trivialPrincipalHomeomorph G B F).symm.continuous.comp
      (continuous_id.prodMk f.continuous)).congr fun _ ↦ rfl⟩
  left_inv s := by
    ext b
    have h := (trivialPrincipalHomeomorph G B F).symm_apply_apply ⟨b, s.1 b⟩
    exact TotalSpace.mk_injective b h
  right_inv f := by
    ext b
    exact congrArg Prod.snd (trivialPrincipalHomeomorph_mk b (1 : G) (f b)) |>.trans (one_smul G _)

/-- Forward evaluation formula for `trivialContSectionEquiv`. -/
@[simp, grind =] theorem trivialContSectionEquiv_apply
    (s : {s : ∀ b, AssociatedBundle G (Bundle.Trivial B G) F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G (Bundle.Trivial B G) F))})
    (b : B) :
    trivialContSectionEquiv G B F s b = (trivialPrincipalHomeomorph G B F ⟨b, s.1 b⟩).2 := (rfl)

/-- Inverse evaluation formula for `trivialContSectionEquiv`. -/
@[simp, grind =] theorem trivialContSectionEquiv_symm_apply (f : C(B, F)) (b : B) :
    ((trivialContSectionEquiv G B F).symm f).1 b =
      mk G (P := Bundle.Trivial B G) (1 : Bundle.Trivial B G b) (f b) := (rfl)

variable (G B F) in
/-- Evaluation along the identity section `b ↦ ⟨b, 1⟩` identifies continuous frame-equivariant maps
`TotalSpace G (Bundle.Trivial B G) → F` with `C(B, F)`, with inverse sending `f` to
`⟨b, g⟩ ↦ g⁻¹ • f b`. -/
def trivialFrameEquivariantEquiv [ContinuousInv G] :
    {φ : C(TotalSpace G (Bundle.Trivial B G), F) // IsFrameEquivariant G ⇑φ} ≃ C(B, F) where
  toFun φ := ⟨fun b ↦ φ.1 ⟨b, (1 : Bundle.Trivial B G b)⟩,
    φ.1.continuous.comp (((Bundle.Trivial.homeomorphProd B G).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : G))))).congr fun _ ↦ rfl)⟩
  invFun f :=
    ⟨⟨fun x ↦ x.2⁻¹ • f x.proj, by
      have hp := (Bundle.Trivial.homeomorphProd B G).continuous
      exact hp.snd.inv.smul (f.continuous.comp hp.fst)⟩, fun b p g ↦ by
        change (op g • p)⁻¹ • f b = g⁻¹ • (p⁻¹ • f b); rw [op_smul_eq_mul, mul_inv_rev, mul_smul]⟩
  left_inv φ := by
    ext ⟨b, g⟩
    have hg : op g • (1 : Bundle.Trivial B G b) = g := one_mul g
    simpa only [ContinuousMap.coe_mk, hg] using (φ.2 b (1 : G) g).symm
  right_inv f := by
    ext b
    change (1 : G)⁻¹ • f b = f b
    rw [inv_one, one_smul]

/-- Forward evaluation formula for `trivialFrameEquivariantEquiv`. -/
@[simp, grind =] theorem trivialFrameEquivariantEquiv_apply [ContinuousInv G]
    (φ : {φ : C(TotalSpace G (Bundle.Trivial B G), F) // IsFrameEquivariant G ⇑φ}) (b : B) :
    trivialFrameEquivariantEquiv G B F φ b = φ.1 ⟨b, (1 : Bundle.Trivial B G b)⟩ := (rfl)

/-- Inverse evaluation formula for `trivialFrameEquivariantEquiv`. -/
@[simp, grind =] theorem trivialFrameEquivariantEquiv_symm_apply [ContinuousInv G] (f : C(B, F))
    (x : TotalSpace G (Bundle.Trivial B G)) :
    ((trivialFrameEquivariantEquiv G B F).symm f).1 x = x.2⁻¹ • f x.proj := (rfl)

/-- Compatibility of `contSectionEquivFrameEquivariant` on `Bundle.Trivial B G` with
`trivialContSectionEquiv` and `trivialFrameEquivariantEquiv`. -/
theorem trivialFrameEquivariantEquiv_comp_contSectionEquiv [ContinuousInv G]
    (s : {s : ∀ b, AssociatedBundle G (Bundle.Trivial B G) F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G (Bundle.Trivial B G) F))}) :
    trivialFrameEquivariantEquiv G B F
        (contSectionEquivFrameEquivariant G (Bundle.Trivial B G) F s) =
      trivialContSectionEquiv G B F s := by
  ext b; rfl

end TrivialPrincipal

section Product

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F₁ F₂ : Type*} [TopologicalSpace F₁] [MulAction G F₁] [ContinuousSMul G F₁]
  [TopologicalSpace F₂] [MulAction G F₂] [ContinuousSMul G F₂]

variable (G P F₁ F₂) in
/-- Fiberwise equivalence between `AssociatedBundle G P (F₁ × F₂)` and the fiberwise product
`AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂` sending `mk G p (v₁, v₂)` to
`(mk G p v₁, mk G p v₂)`. -/
def prodEquiv (b : B) :
    AssociatedBundle G P (F₁ × F₂) b ≃ (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂) b where
  toFun z := (map ⟨Prod.fst, fun _ _ ↦ rfl⟩ z, map ⟨Prod.snd, fun _ _ ↦ rfl⟩ z)
  invFun y :=
    let p := (FiberBundle.homeomorphAt G P b).symm 1
    mk G p ((Equiv.ofBijective (mk G p) (mk_bijective p)).symm y.1,
        (Equiv.ofBijective (mk G p) (mk_bijective p)).symm y.2)
  left_inv z := by
    let p := (FiberBundle.homeomorphAt G P b).symm 1
    obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (mk_bijective (G := G) (F := F₁ × F₂) p).2 z
    simp only [map_mk]
    exact congrArg (mk G p) (Prod.ext
        ((Equiv.ofBijective (mk G p) (mk_bijective p)).symm_apply_apply v₁)
        ((Equiv.ofBijective (mk G p) (mk_bijective p)).symm_apply_apply v₂))
  right_inv y := by
    rcases y with ⟨y₁, y₂⟩
    let p := (FiberBundle.homeomorphAt G P b).symm 1
    obtain ⟨v₁, rfl⟩ := (mk_bijective (G := G) (F := F₁) p).2 y₁
    obtain ⟨v₂, rfl⟩ := (mk_bijective (G := G) (F := F₂) p).2 y₂
    simp only [map_mk]
    exact Prod.ext
      (congrArg (mk G p) ((Equiv.ofBijective (mk G p) (mk_bijective p)).symm_apply_apply v₁))
      (congrArg (mk G p) ((Equiv.ofBijective (mk G p) (mk_bijective p)).symm_apply_apply v₂))

/-- Definitional forward formula for `prodEquiv`. -/
theorem prodEquiv_apply {b : B} (z : AssociatedBundle G P (F₁ × F₂) b) :
    prodEquiv G P F₁ F₂ b z =
      (map ⟨Prod.fst, fun _ _ ↦ rfl⟩ z, map ⟨Prod.snd, fun _ _ ↦ rfl⟩ z) := (rfl)

/-- Action of `prodEquiv` on a quotient representative `mk G p v`. -/
@[simp, grind =] theorem prodEquiv_mk {b : B} (p : P b) (v : F₁ × F₂) :
    prodEquiv G P F₁ F₂ b (mk G p v) = (mk G p v.1, mk G p v.2) := by
  rw [prodEquiv_apply, map_mk, map_mk]; rfl

/-- Action of `(prodEquiv ...).symm` on a pair of quotient representatives in the same frame `p`. -/
@[simp, grind =] theorem prodEquiv_symm_mk {b : B} (p : P b) (v₁ : F₁) (v₂ : F₂) :
    (prodEquiv G P F₁ F₂ b).symm (mk G p v₁, mk G p v₂) = mk G p (v₁, v₂) := by
  apply (prodEquiv G P F₁ F₂ b).injective
  rw [Equiv.apply_symm_apply, prodEquiv_mk]

variable (G P F₁ F₂) in
/-- Canonical homeomorphism `P ×_G (F₁ × F₂) ≃ₜ (P ×_G F₁) ×_B (P ×_G F₂)` over `B` sending
`⟨b, mk G p (v₁, v₂)⟩` to `⟨b, (mk G p v₁, mk G p v₂)⟩`. -/
def prodHomeomorph :
    TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂)) ≃ₜ
      TotalSpace (F₁ × F₂) (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂) where
  toFun z := ⟨z.proj, prodEquiv G P F₁ F₂ z.proj z.2⟩
  invFun w := ⟨w.proj, (prodEquiv G P F₁ F₂ w.proj).symm w.2⟩
  left_inv z := by
    rcases z with ⟨b, y⟩
    exact congrArg (TotalSpace.mk b) ((prodEquiv G P F₁ F₂ b).symm_apply_apply y)
  right_inv w := by
    rcases w with ⟨b, y⟩
    exact congrArg (TotalSpace.mk b) ((prodEquiv G P F₁ F₂ b).apply_symm_apply y)
  continuous_toFun :=
    (FiberBundle.Prod.isInducing_diag F₁ (AssociatedBundle G P F₁)
      F₂ (AssociatedBundle G P F₂)).continuous_iff.mpr <|
      ((continuous_totalSpaceMap (P := P) ⟨Prod.fst, fun _ _ ↦ rfl⟩ continuous_fst).prodMk
        (continuous_totalSpaceMap (P := P) ⟨Prod.snd, fun _ _ ↦ rfl⟩ continuous_snd)).congr
        fun z ↦ by
          rcases z with ⟨b, y⟩
          obtain ⟨p, w, rfl⟩ := exists_mk y
          simp only [Function.comp_apply, totalSpaceMap_mk, prodEquiv_mk]; rfl
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
    have hproj : Continuous fun w :
        TotalSpace (F₁ × F₂) (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂) ↦ w.proj :=
      (FiberBundle.continuous_proj F₁ (AssociatedBundle G P F₁)).comp
        FiberBundle.Prod.continuous_totalSpaceFst
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨hproj.continuousAt, ?_⟩
    set e := trivializationAt G P w₀.proj
    set e₁ := trivializationAt F₁ (AssociatedBundle G P F₁) w₀.proj
    set e₂ := trivializationAt F₂ (AssociatedBundle G P F₂) w₀.proj
    have hb₀ : w₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt G P w₀.proj
    have h₁ : ContinuousAt (fun w : TotalSpace (F₁ × F₂)
        (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂) ↦ (e₁ ⟨w.proj, w.2.1⟩).2) w₀ :=
      continuous_snd.continuousAt.comp <|
        (e₁.continuousAt (e₁.mem_source.mpr (by rwa [baseSet_trivializationAt]))).comp
          FiberBundle.Prod.continuous_totalSpaceFst.continuousAt
    have h₂ : ContinuousAt (fun w : TotalSpace (F₁ × F₂)
        (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂) ↦ (e₂ ⟨w.proj, w.2.2⟩).2) w₀ :=
      continuous_snd.continuousAt.comp <|
        (e₂.continuousAt (e₂.mem_source.mpr (by rwa [baseSet_trivializationAt]))).comp
          FiberBundle.Prod.continuous_totalSpaceSnd.continuousAt
    refine (h₁.prodMk h₂).congr ?_
    filter_upwards [hproj.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hb₀)] with w hw
    rcases w with ⟨b, y₁, y₂⟩
    let p := (FiberBundle.homeomorphAt G P b).symm 1
    obtain ⟨v₁, rfl⟩ := (mk_bijective (G := G) (F := F₁) p).2 y₁
    obtain ⟨v₂, rfl⟩ := (mk_bijective (G := G) (F := F₂) p).2 y₂
    change ((e₁ ⟨b, mk G p v₁⟩).2, (e₂ ⟨b, mk G p v₂⟩).2) =
      (trivializationAt (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂)) w₀.proj
        ⟨b, (prodEquiv G P F₁ F₂ b).symm (mk G p v₁, mk G p v₂)⟩).2
    rw [prodEquiv_symm_mk, trivializationAt_mk_snd hw, trivializationAt_mk_snd hw,
      trivializationAt_mk_snd hw]
    rfl

/-- Definitional action of `prodHomeomorph` via `prodEquiv`. -/
theorem prodHomeomorph_apply (z : TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂))) :
    prodHomeomorph G P F₁ F₂ z = ⟨z.proj, prodEquiv G P F₁ F₂ z.proj z.2⟩ := (rfl)

/-- Definitional action of `(prodHomeomorph G P F₁ F₂).symm` via `(prodEquiv ...).symm`. -/
theorem prodHomeomorph_symm_apply
    (w : TotalSpace (F₁ × F₂) (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂)) :
    (prodHomeomorph G P F₁ F₂).symm w = ⟨w.proj, (prodEquiv G P F₁ F₂ w.proj).symm w.2⟩ := (rfl)

/-- `prodHomeomorph` preserves the base projection. -/
@[simp, grind =]
theorem prodHomeomorph_proj (z : TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂))) :
    (prodHomeomorph G P F₁ F₂ z).proj = z.proj := (rfl)

/-- Action of `prodHomeomorph` on a quotient representative `⟨b, mk G p v⟩`. -/
@[simp, grind =] theorem prodHomeomorph_mk {b : B} (p : P b) (v : F₁ × F₂) :
    prodHomeomorph G P F₁ F₂ ⟨b, mk G p v⟩ = ⟨b, (mk G p v.1, mk G p v.2)⟩ := by
  rw [prodHomeomorph_apply, prodEquiv_mk]

/-- The inverse of `prodHomeomorph` preserves the base projection. -/
@[simp, grind =] theorem prodHomeomorph_symm_proj
    (w : TotalSpace (F₁ × F₂) (AssociatedBundle G P F₁ ×ᵇ AssociatedBundle G P F₂)) :
    ((prodHomeomorph G P F₁ F₂).symm w).proj = w.proj := (rfl)

/-- Action of `(prodHomeomorph ...).symm` on paired representatives in the same frame. -/
@[simp, grind =] theorem prodHomeomorph_symm_mk {b : B} (p : P b) (v₁ : F₁) (v₂ : F₂) :
    (prodHomeomorph G P F₁ F₂).symm ⟨b, (mk G p v₁, mk G p v₂)⟩ = ⟨b, mk G p (v₁, v₂)⟩ := by
  rw [prodHomeomorph_symm_apply, prodEquiv_symm_mk]

/-- Compatibility of `toEquivariant` with pairing two sections via `(prodEquiv ...).symm`. -/
@[simp] theorem toEquivariant_prodEquiv_symm (s₁ : ∀ b, AssociatedBundle G P F₁ b)
    (s₂ : ∀ b, AssociatedBundle G P F₂ b) (x : TotalSpace G P) :
    toEquivariant G (fun b ↦ (prodEquiv G P F₁ F₂ b).symm (s₁ b, s₂ b)) x =
      (toEquivariant G s₁ x, toEquivariant G s₂ x) := by
  rcases x with ⟨b, p⟩
  rw [toEquivariant_eq_iff, ← prodEquiv_symm_mk, mk_toEquivariant, mk_toEquivariant]

variable (G P F₁ F₂) in
/-- Equivalence between continuous global sections of `AssociatedBundle G P (F₁ × F₂)` and pairs of
continuous global sections of `AssociatedBundle G P F₁` and `AssociatedBundle G P F₂`. -/
def prodContSectionEquiv : {s : ∀ b, AssociatedBundle G P (F₁ × F₂) b //
        Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂)))} ≃
      {s₁ : ∀ b, AssociatedBundle G P F₁ b //
          Continuous fun b ↦ (⟨b, s₁ b⟩ : TotalSpace F₁ (AssociatedBundle G P F₁))} ×
        {s₂ : ∀ b, AssociatedBundle G P F₂ b //
          Continuous fun b ↦ (⟨b, s₂ b⟩ : TotalSpace F₂ (AssociatedBundle G P F₂))} where
  toFun s :=
    let h := (prodHomeomorph G P F₁ F₂).continuous.comp s.2
    (⟨fun b ↦ (prodEquiv G P F₁ F₂ b (s.1 b)).1,
        (FiberBundle.Prod.continuous_totalSpaceFst.comp h).congr fun _ ↦ rfl⟩,
      ⟨fun b ↦ (prodEquiv G P F₁ F₂ b (s.1 b)).2,
        (FiberBundle.Prod.continuous_totalSpaceSnd.comp h).congr fun _ ↦ rfl⟩)
  invFun s :=
    ⟨fun b ↦ (prodEquiv G P F₁ F₂ b).symm (s.1.1 b, s.2.1 b),
      ((prodHomeomorph G P F₁ F₂).symm.continuous.comp <|
        (FiberBundle.Prod.isInducing_diag F₁ (AssociatedBundle G P F₁)
          F₂ (AssociatedBundle G P F₂)).continuous_iff.mpr (s.1.2.prodMk s.2.2)).congr
        fun b ↦ prodHomeomorph_symm_apply ⟨b, (s.1.1 b, s.2.1 b)⟩⟩
  left_inv s := Subtype.ext (funext fun b ↦ (prodEquiv G P F₁ F₂ b).symm_apply_apply (s.1 b))
  right_inv s := Prod.ext
    (Subtype.ext (funext fun b ↦
      congrArg Prod.fst ((prodEquiv G P F₁ F₂ b).apply_symm_apply (s.1.1 b, s.2.1 b))))
    (Subtype.ext (funext fun b ↦
      congrArg Prod.snd ((prodEquiv G P F₁ F₂ b).apply_symm_apply (s.1.1 b, s.2.1 b))))

/-- First-component evaluation formula for `prodContSectionEquiv`. -/
@[simp, grind =] theorem prodContSectionEquiv_fst_apply
    (s : {s : ∀ b, AssociatedBundle G P (F₁ × F₂) b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂)))})
    (b : B) :
    ((prodContSectionEquiv G P F₁ F₂ s).1).1 b = (prodEquiv G P F₁ F₂ b (s.1 b)).1 := (rfl)

/-- Second-component evaluation formula for `prodContSectionEquiv`. -/
@[simp, grind =] theorem prodContSectionEquiv_snd_apply
    (s : {s : ∀ b, AssociatedBundle G P (F₁ × F₂) b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂)))})
    (b : B) :
    ((prodContSectionEquiv G P F₁ F₂ s).2).1 b = (prodEquiv G P F₁ F₂ b (s.1 b)).2 := (rfl)

/-- Inverse evaluation formula for `prodContSectionEquiv`. -/
@[simp, grind =] theorem prodContSectionEquiv_symm_apply
    (s : {s₁ : ∀ b, AssociatedBundle G P F₁ b //
        Continuous fun b ↦ (⟨b, s₁ b⟩ : TotalSpace F₁ (AssociatedBundle G P F₁))} ×
      {s₂ : ∀ b, AssociatedBundle G P F₂ b //
        Continuous fun b ↦ (⟨b, s₂ b⟩ : TotalSpace F₂ (AssociatedBundle G P F₂))}) (b : B) :
    ((prodContSectionEquiv G P F₁ F₂).symm s).1 b =
      (prodEquiv G P F₁ F₂ b).symm (s.1.1 b, s.2.1 b) := (rfl)

end Product

section FrameEquivariantProd

variable {G B : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  {F₁ F₂ : Type*} [TopologicalSpace F₁] [MulAction G F₁] [TopologicalSpace F₂] [MulAction G F₂]

variable (G P F₁ F₂) in
/-- Equivalence between continuous frame-equivariant maps into `F₁ × F₂` and pairs of continuous
frame-equivariant maps into `F₁` and `F₂`. -/
def frameEquivariantProdEquiv : {φ : C(TotalSpace G P, F₁ × F₂) // IsFrameEquivariant G ⇑φ} ≃
      {φ₁ : C(TotalSpace G P, F₁) // IsFrameEquivariant G ⇑φ₁} ×
        {φ₂ : C(TotalSpace G P, F₂) // IsFrameEquivariant G ⇑φ₂} where
  toFun φ :=
    (⟨⟨fun x ↦ (φ.1 x).1, continuous_fst.comp φ.1.continuous⟩,
        (isFrameEquivariant_prodMk_iff.mp φ.2).1⟩,
      ⟨⟨fun x ↦ (φ.1 x).2, continuous_snd.comp φ.1.continuous⟩,
        (isFrameEquivariant_prodMk_iff.mp φ.2).2⟩)
  invFun φ := ⟨φ.1.1.prodMk φ.2.1, isFrameEquivariant_prodMk_iff.mpr ⟨φ.1.2, φ.2.2⟩⟩
  left_inv _ := Subtype.ext (ContinuousMap.ext fun _ ↦ Prod.eta _)
  right_inv _ := Prod.ext (Subtype.ext (ContinuousMap.ext fun _ ↦ rfl))
    (Subtype.ext (ContinuousMap.ext fun _ ↦ rfl))

/-- First-component evaluation formula for `frameEquivariantProdEquiv`. -/
@[simp, grind =] theorem frameEquivariantProdEquiv_fst_apply
    (φ : {φ : C(TotalSpace G P, F₁ × F₂) // IsFrameEquivariant G ⇑φ}) (x : TotalSpace G P) :
    ((frameEquivariantProdEquiv G P F₁ F₂ φ).1).1 x = (φ.1 x).1 := (rfl)

/-- Second-component evaluation formula for `frameEquivariantProdEquiv`. -/
@[simp, grind =] theorem frameEquivariantProdEquiv_snd_apply
    (φ : {φ : C(TotalSpace G P, F₁ × F₂) // IsFrameEquivariant G ⇑φ}) (x : TotalSpace G P) :
    ((frameEquivariantProdEquiv G P F₁ F₂ φ).2).1 x = (φ.1 x).2 := (rfl)

/-- Inverse evaluation formula for `frameEquivariantProdEquiv`. -/
@[simp, grind =] theorem frameEquivariantProdEquiv_symm_apply
    (φ : {φ₁ : C(TotalSpace G P, F₁) // IsFrameEquivariant G ⇑φ₁} ×
      {φ₂ : C(TotalSpace G P, F₂) // IsFrameEquivariant G ⇑φ₂}) (x : TotalSpace G P) :
    ((frameEquivariantProdEquiv G P F₁ F₂).symm φ).1 x = (φ.1.1 x, φ.2.1 x) := (rfl)

end FrameEquivariantProd

section ProductSectionCompat

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F₁ F₂ : Type*} [TopologicalSpace F₁] [MulAction G F₁] [ContinuousSMul G F₁]
  [TopologicalSpace F₂] [MulAction G F₂] [ContinuousSMul G F₂]

/-- Compatibility of `contSectionEquivFrameEquivariant` with fiberwise products. -/
theorem contSectionEquivFrameEquivariant_prod [ContinuousInv G]
    (s : {s : ∀ b, AssociatedBundle G P (F₁ × F₂) b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (F₁ × F₂) (AssociatedBundle G P (F₁ × F₂)))}) :
    frameEquivariantProdEquiv G P F₁ F₂ (contSectionEquivFrameEquivariant G P (F₁ × F₂) s) =
      (contSectionEquivFrameEquivariant G P F₁ (prodContSectionEquiv G P F₁ F₂ s).1,
        contSectionEquivFrameEquivariant G P F₂ (prodContSectionEquiv G P F₁ F₂ s).2) := by
  obtain ⟨spair, rfl⟩ := (prodContSectionEquiv G P F₁ F₂).symm.surjective s
  rw [Equiv.apply_symm_apply]
  have hsec : ((prodContSectionEquiv G P F₁ F₂).symm spair).1 =
      fun b ↦ (prodEquiv G P F₁ F₂ b).symm (spair.1.1 b, spair.2.1 b) :=
    funext (prodContSectionEquiv_symm_apply spair)
  refine Prod.ext (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
    (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
  · change (toEquivariant G ((prodContSectionEquiv G P F₁ F₂).symm spair).1 x).1 =
      toEquivariant G spair.1.1 x
    rw [hsec, toEquivariant_prodEquiv_symm]
  · change (toEquivariant G ((prodContSectionEquiv G P F₁ F₂).symm spair).1 x).2 =
      toEquivariant G spair.2.1 x
    rw [hsec, toEquivariant_prodEquiv_symm]

end ProductSectionCompat

end Bundle.AssociatedBundle

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.AssociatedBundle

@[reducible] alias IsFrameEquivariant :=
  Bundle.AssociatedBundle.IsFrameEquivariant

alias isFrameEquivariant_def :=
  Bundle.AssociatedBundle.isFrameEquivariant_def

alias isFrameEquivariant_iff :=
  Bundle.AssociatedBundle.isFrameEquivariant_iff

alias IsFrameEquivariant.apply_smul :=
  Bundle.AssociatedBundle.IsFrameEquivariant.apply_smul

alias IsFrameEquivariant.smul_apply_smul :=
  Bundle.AssociatedBundle.IsFrameEquivariant.smul_apply_smul

alias isFrameEquivariant_iff_smul_eq :=
  Bundle.AssociatedBundle.isFrameEquivariant_iff_smul_eq

alias IsFrameEquivariant.apply_op_smul :=
  Bundle.AssociatedBundle.IsFrameEquivariant.apply_op_smul

alias isFrameEquivariant_iff_op_smul :=
  Bundle.AssociatedBundle.isFrameEquivariant_iff_op_smul

alias IsFrameEquivariant.congr :=
  Bundle.AssociatedBundle.IsFrameEquivariant.congr

alias isFrameEquivariant_congr :=
  Bundle.AssociatedBundle.isFrameEquivariant_congr

alias isFrameEquivariant_const_of_mem_fixedPoints :=
  Bundle.AssociatedBundle.isFrameEquivariant_const_of_mem_fixedPoints

alias isFrameEquivariant_const_iff :=
  Bundle.AssociatedBundle.isFrameEquivariant_const_iff

alias IsFrameEquivariant.comp_mulActionHom :=
  Bundle.AssociatedBundle.IsFrameEquivariant.comp_mulActionHom

alias isFrameEquivariant_comp_of_injective :=
  Bundle.AssociatedBundle.isFrameEquivariant_comp_of_injective

alias IsFrameEquivariant.comp_pullbackLift :=
  Bundle.AssociatedBundle.IsFrameEquivariant.comp_pullbackLift

alias IsFrameEquivariant.comp_equivariantFiberMap :=
  Bundle.AssociatedBundle.IsFrameEquivariant.comp_equivariantFiberMap

alias isFrameEquivariant_prodMk_iff :=
  Bundle.AssociatedBundle.isFrameEquivariant_prodMk_iff

alias IsFrameEquivariant.apply_eq_division_smul :=
  Bundle.AssociatedBundle.IsFrameEquivariant.apply_eq_division_smul

@[reducible] alias toEquivariant :=
  Bundle.AssociatedBundle.toEquivariant

alias toEquivariant_def :=
  Bundle.AssociatedBundle.toEquivariant_def

alias mk_toEquivariant :=
  Bundle.AssociatedBundle.mk_toEquivariant

alias toEquivariant_eq_iff :=
  Bundle.AssociatedBundle.toEquivariant_eq_iff

alias existsUnique_mk_eq :=
  Bundle.AssociatedBundle.existsUnique_mk_eq

alias toEquivariant_of_eq_mk :=
  Bundle.AssociatedBundle.toEquivariant_of_eq_mk

alias toEquivariant_mk :=
  Bundle.AssociatedBundle.toEquivariant_mk

alias toEquivariant_smul :=
  Bundle.AssociatedBundle.toEquivariant_smul

alias isFrameEquivariant_toEquivariant :=
  Bundle.AssociatedBundle.isFrameEquivariant_toEquivariant

alias toEquivariant_injective :=
  Bundle.AssociatedBundle.toEquivariant_injective

@[reducible] alias ofEquivariant :=
  Bundle.AssociatedBundle.ofEquivariant

alias ofEquivariant_def :=
  Bundle.AssociatedBundle.ofEquivariant_def

alias ofEquivariant_eq_mk :=
  Bundle.AssociatedBundle.ofEquivariant_eq_mk

alias toEquivariant_ofEquivariant :=
  Bundle.AssociatedBundle.toEquivariant_ofEquivariant

alias ofEquivariant_toEquivariant :=
  Bundle.AssociatedBundle.ofEquivariant_toEquivariant

@[reducible] alias sectionEquivFrameEquivariant :=
  Bundle.AssociatedBundle.sectionEquivFrameEquivariant

alias sectionEquivFrameEquivariant_def :=
  Bundle.AssociatedBundle.sectionEquivFrameEquivariant_def

alias sectionEquivFrameEquivariant_apply :=
  Bundle.AssociatedBundle.sectionEquivFrameEquivariant_apply

alias sectionEquivFrameEquivariant_symm_apply :=
  Bundle.AssociatedBundle.sectionEquivFrameEquivariant_symm_apply

alias continuous_totalSpaceMk_ofEquivariant :=
  Bundle.AssociatedBundle.continuous_totalSpaceMk_ofEquivariant

alias continuous_toEquivariant :=
  Bundle.AssociatedBundle.continuous_toEquivariant

alias continuous_section_iff_continuous_toEquivariant :=
  Bundle.AssociatedBundle.continuous_section_iff_continuous_toEquivariant

alias continuous_ofEquivariant_iff :=
  Bundle.AssociatedBundle.continuous_ofEquivariant_iff

@[reducible] alias contSectionEquivFrameEquivariant :=
  Bundle.AssociatedBundle.contSectionEquivFrameEquivariant

alias contSectionEquivFrameEquivariant_def :=
  Bundle.AssociatedBundle.contSectionEquivFrameEquivariant_def

alias contSectionEquivFrameEquivariant_apply :=
  Bundle.AssociatedBundle.contSectionEquivFrameEquivariant_apply

alias contSectionEquivFrameEquivariant_symm_apply :=
  Bundle.AssociatedBundle.contSectionEquivFrameEquivariant_symm_apply

alias toEquivariant_map :=
  Bundle.AssociatedBundle.toEquivariant_map

alias ofEquivariant_comp_mulActionHom :=
  Bundle.AssociatedBundle.ofEquivariant_comp_mulActionHom

@[reducible] alias mapContSection :=
  Bundle.AssociatedBundle.mapContSection

alias mapContSection_apply :=
  Bundle.AssociatedBundle.mapContSection_apply

alias contSectionEquivFrameEquivariant_mapContSection :=
  Bundle.AssociatedBundle.contSectionEquivFrameEquivariant_mapContSection

alias toEquivariant_pullback :=
  Bundle.AssociatedBundle.toEquivariant_pullback

alias ofEquivariant_comp_pullbackLift :=
  Bundle.AssociatedBundle.ofEquivariant_comp_pullbackLift

@[reducible] alias pullbackContSection :=
  Bundle.AssociatedBundle.pullbackContSection

alias pullbackContSection_apply :=
  Bundle.AssociatedBundle.pullbackContSection_apply

alias contSectionEquivFrameEquivariant_pullbackContSection :=
  Bundle.AssociatedBundle.contSectionEquivFrameEquivariant_pullbackContSection

@[reducible] alias trivialPrincipalHomeomorph :=
  Bundle.AssociatedBundle.trivialPrincipalHomeomorph

alias trivialPrincipalHomeomorph_fst :=
  Bundle.AssociatedBundle.trivialPrincipalHomeomorph_fst

alias trivialPrincipalHomeomorph_mk :=
  Bundle.AssociatedBundle.trivialPrincipalHomeomorph_mk

alias trivialPrincipalHomeomorph_symm_apply :=
  Bundle.AssociatedBundle.trivialPrincipalHomeomorph_symm_apply

@[reducible] alias trivialContSectionEquiv :=
  Bundle.AssociatedBundle.trivialContSectionEquiv

alias trivialContSectionEquiv_apply :=
  Bundle.AssociatedBundle.trivialContSectionEquiv_apply

alias trivialContSectionEquiv_symm_apply :=
  Bundle.AssociatedBundle.trivialContSectionEquiv_symm_apply

@[reducible] alias trivialFrameEquivariantEquiv :=
  Bundle.AssociatedBundle.trivialFrameEquivariantEquiv

alias trivialFrameEquivariantEquiv_apply :=
  Bundle.AssociatedBundle.trivialFrameEquivariantEquiv_apply

alias trivialFrameEquivariantEquiv_symm_apply :=
  Bundle.AssociatedBundle.trivialFrameEquivariantEquiv_symm_apply

alias trivialFrameEquivariantEquiv_comp_contSectionEquiv :=
  Bundle.AssociatedBundle.trivialFrameEquivariantEquiv_comp_contSectionEquiv

@[reducible] alias prodEquiv :=
  Bundle.AssociatedBundle.prodEquiv

alias prodEquiv_apply :=
  Bundle.AssociatedBundle.prodEquiv_apply

alias prodEquiv_mk :=
  Bundle.AssociatedBundle.prodEquiv_mk

alias prodEquiv_symm_mk :=
  Bundle.AssociatedBundle.prodEquiv_symm_mk

@[reducible] alias prodHomeomorph :=
  Bundle.AssociatedBundle.prodHomeomorph

alias prodHomeomorph_apply :=
  Bundle.AssociatedBundle.prodHomeomorph_apply

alias prodHomeomorph_symm_apply :=
  Bundle.AssociatedBundle.prodHomeomorph_symm_apply

alias prodHomeomorph_proj :=
  Bundle.AssociatedBundle.prodHomeomorph_proj

alias prodHomeomorph_mk :=
  Bundle.AssociatedBundle.prodHomeomorph_mk

alias prodHomeomorph_symm_proj :=
  Bundle.AssociatedBundle.prodHomeomorph_symm_proj

alias prodHomeomorph_symm_mk :=
  Bundle.AssociatedBundle.prodHomeomorph_symm_mk

alias toEquivariant_prodEquiv_symm :=
  Bundle.AssociatedBundle.toEquivariant_prodEquiv_symm

@[reducible] alias prodContSectionEquiv :=
  Bundle.AssociatedBundle.prodContSectionEquiv

alias prodContSectionEquiv_fst_apply :=
  Bundle.AssociatedBundle.prodContSectionEquiv_fst_apply

alias prodContSectionEquiv_snd_apply :=
  Bundle.AssociatedBundle.prodContSectionEquiv_snd_apply

alias prodContSectionEquiv_symm_apply :=
  Bundle.AssociatedBundle.prodContSectionEquiv_symm_apply

@[reducible] alias frameEquivariantProdEquiv :=
  Bundle.AssociatedBundle.frameEquivariantProdEquiv

alias frameEquivariantProdEquiv_fst_apply :=
  Bundle.AssociatedBundle.frameEquivariantProdEquiv_fst_apply

alias frameEquivariantProdEquiv_snd_apply :=
  Bundle.AssociatedBundle.frameEquivariantProdEquiv_snd_apply

alias frameEquivariantProdEquiv_symm_apply :=
  Bundle.AssociatedBundle.frameEquivariantProdEquiv_symm_apply

alias contSectionEquivFrameEquivariant_prod :=
  Bundle.AssociatedBundle.contSectionEquivFrameEquivariant_prod

end TauCeti.AssociatedBundle
