module

public import PaperLib.Geometry.Diffeology.Basic
public import PaperLib.Geometry.Diffeology.Algebra
public import PaperLib.Geometry.Diffeology.Groupoid
public import TauCeti.Geometry.Diffeology.Quotient
public import TauCeti.Geometry.Diffeology.Subduction
public import Mathlib.Algebra.Group.Action.Opposite

/-!
# Diffeological Principal Bundles, Associated Bundles, Atiyah Groupoids, and 1-Cocycles

Reusable theory of **diffeological principal bundles** over arbitrary diffeological spaces and
diffeological groups, proved under standard Lean axioms: local trivializations and principal
bundles (`PrincipalLocalTriv`, `PrincipalBundle`), fiberwise division and subduction projection,
morphisms, equivalences, isomorphism classes, trivial bundles (`TrivialPrincipalTotal`, `trivial`),
quotient bundles and extensions (`QuotientTotal`, `quotient`, `IsExtension`), associated bundles,
pushforward, inner group bundles, Atiyah groupoids (`atiyahGroupoid`), smooth 1-cocycles
(`DSmoothGroupCocycle`, `cocycleOfTriv`), and concrete witnesses.
-/

public section
noncomputable section

open Function Set TauCeti.Diffeology
open scoped ContDiff Topology Diffeology

universe u v w

namespace Diffeology

private lemma op_inv_smul_op_smul {G T : Type*} [Group G] [MulAction Gᵐᵒᵖ T] (g : G) (p : T) :
    MulOpposite.op g⁻¹ • (MulOpposite.op g • p) = p := by
  rw [smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]

private lemma dSmooth_quotient_fiberProd {X₁ X₂ X₃ : Type*}
    [DiffeologicalSpace X₁] [DiffeologicalSpace X₂] [DiffeologicalSpace X₃]
    {s₁ : Setoid X₁} {s₂ : Setoid X₂} {s₃ : Setoid X₃} {R : Quotient s₁ → Quotient s₂ → Prop}
    (op : Quotient s₁ → Quotient s₂ → Quotient s₃)
    (liftOp : ∀ (x : X₁) (y : X₂), R (Quotient.mk s₁ x) (Quotient.mk s₂ y) → X₃)
    (hop : ∀ x y (h : R (Quotient.mk s₁ x) (Quotient.mk s₂ y)),
      Quotient.mk s₃ (liftOp x y h) = op (Quotient.mk s₁ x) (Quotient.mk s₂ y))
    (hplot : ∀ {m : ℕ} (a : EuclideanSpace ℝ (Fin m) → X₁) (b : EuclideanSpace ℝ (Fin m) → X₂),
      IsPlot a → IsPlot b →
      (h : ∀ y, R (Quotient.mk s₁ (a y)) (Quotient.mk s₂ (b y))) →
      IsPlot (fun y ↦ liftOp (a y) (b y) (h y))) :
    DSmooth (fun q : {xy : Quotient s₁ × Quotient s₂ // R xy.1 xy.2} ↦ op q.1.1 q.1.2) := by
  intro n γ hγ; have h12 := isPlot_prod_iff.mp (isPlot_subtype_iff.mp hγ)
  rw [isPlot_quotient_iff s₃, locallyLifts_iff]; intro z₀ _
  obtain ⟨v₁, hv₁, hz₁, _, l₁, hl₁, heq₁⟩ :=
    locallyLifts_iff.mp ((isPlot_quotient_iff s₁).mp h12.1) z₀ (mem_univ z₀)
  obtain ⟨v₂, hv₂, hz₂, _, l₂, hl₂, heq₂⟩ :=
    locallyLifts_iff.mp ((isPlot_quotient_iff s₂).mp h12.2) z₀ (mem_univ z₀)
  have hRz : ∀ z ∈ v₁ ∩ v₂, R (Quotient.mk s₁ (l₁ z)) (Quotient.mk s₂ (l₂ z)) := fun z hz ↦ by
    have h1 : Quotient.mk s₁ (l₁ z) = (γ z).1.1 := heq₁ hz.1
    have h2 : Quotient.mk s₂ (l₂ z) = (γ z).1.2 := heq₂ hz.2
    rw [h1, h2]; exact (γ z).2
  classical
  let lift : EuclideanSpace ℝ (Fin n) → X₃ := fun z ↦
    if h : R (Quotient.mk s₁ (l₁ z)) (Quotient.mk s₂ (l₂ z)) then
      liftOp (l₁ z) (l₂ z) h else liftOp (l₁ z₀) (l₂ z₀) (hRz z₀ ⟨hz₁, hz₂⟩)
  refine ⟨v₁ ∩ v₂, hv₁.inter hv₂, ⟨hz₁, hz₂⟩, subset_univ _, lift, ?_, fun z hz ↦ ?_⟩
  · rw [isPlotOn_iff]; intro m f hf hs
    have hR : ∀ y, R (Quotient.mk s₁ (l₁ (f y))) (Quotient.mk s₂ (l₂ (f y))) :=
      fun y ↦ hRz (f y) (hf (mem_univ y))
    rw [show lift ∘ f = fun y ↦ liftOp (l₁ (f y)) (l₂ (f y)) (hR y) from
      funext fun y ↦ by simp [lift, hR y]]
    exact hplot (l₁ ∘ f) (l₂ ∘ f) ((hl₁.mono inter_subset_left).isPlot_comp hf hs)
      ((hl₂.mono inter_subset_right).isPlot_comp hf hs) hR
  · change Quotient.mk s₃ (lift z) = op (γ z).1.1 (γ z).1.2
    have h1 : Quotient.mk s₁ (l₁ z) = (γ z).1.1 := heq₁ hz.1
    have h2 : Quotient.mk s₂ (l₂ z) = (γ z).1.2 := heq₂ hz.2
    simp only [lift, hRz z hz, ↓reduceDIte]; rw [hop _ _ (hRz z hz), h1, h2]

/-! ### 1. Local trivializations and diffeological principal bundles -/

/-- A local trivialization of a diffeological space `P` with right `G`-action over `B` along
`proj : P → B`: a `D`-open `baseSet` with a right-`G`-equivariant diffeomorphism
`(proj ⁻¹' baseSet) ≃ᵈ (baseSet × G)` over `baseSet`. -/
structure PrincipalLocalTriv (G B P : Type*) [Group G] [DiffeologicalSpace G]
    [DiffeologicalSpace B] [DiffeologicalSpace P] [MulAction Gᵐᵒᵖ P] (proj : P → B) where
  /-- The `D`-open subset of `B` over which the bundle is trivialized. -/
  baseSet : Set B
  /-- Openness of `baseSet` in the `D`-topology of `B`. -/
  isOpen_baseSet : IsOpen[dTopology] baseSet
  /-- Equivariant diffeomorphism trivializing the preimage of `baseSet`. -/
  equiv : (proj ⁻¹' baseSet) ≃ᵈ (baseSet × G)
  /-- Compatibility of the first coordinate of `equiv` with `proj`. -/
  proj_equiv : ∀ x : proj ⁻¹' baseSet, ((equiv x).1 : B) = proj x.1
  /-- Right `G`-equivariance of `equiv`. -/
  equiv_smul : ∀ (x : proj ⁻¹' baseSet) (g : G) (hx : proj (MulOpposite.op g • x.1) ∈ baseSet),
    equiv ⟨MulOpposite.op g • x.1, hx⟩ = ((equiv x).1, (equiv x).2 * g)

namespace PrincipalLocalTriv
section Basic
variable {G B P : Type*} [Group G] [DiffeologicalSpace G]
  [DiffeologicalSpace B] [DiffeologicalSpace P] [MulAction Gᵐᵒᵖ P] {proj : P → B}
  (τ : PrincipalLocalTriv G B P proj)

/-- Projection of the inverse trivialization recovers the base coordinate. -/
theorem proj_equiv_symm (y : τ.baseSet × G) : proj (τ.equiv.symm y).1 = (y.1 : B) := by
  simpa using (τ.proj_equiv (τ.equiv.symm y)).symm
/-- Right `G`-equivariance of the inverse trivialization. -/
theorem equiv_symm_smul (hproj : ∀ (p : P) (g : G), proj (MulOpposite.op g • p) = proj p)
    (y : τ.baseSet × G) (g : G) :
    (τ.equiv.symm (y.1, y.2 * g)).1 = MulOpposite.op g • (τ.equiv.symm y).1 := by
  have hx : proj (MulOpposite.op g • (τ.equiv.symm y).1) ∈ τ.baseSet := by
    rw [hproj, τ.proj_equiv_symm]; exact y.1.2
  have h := τ.equiv_smul (τ.equiv.symm y) g hx; rw [τ.equiv.apply_symm_apply] at h
  exact congrArg Subtype.val (τ.equiv.injective (by simpa using h.symm) :
    τ.equiv.symm (y.1, y.2 * g) = ⟨MulOpposite.op g • (τ.equiv.symm y).1, hx⟩)
/-- Canonical local smooth section `b ↦ τ⁻¹(b, 1)` associated to a local trivialization. -/
def sectionAt (b : τ.baseSet) : P := (τ.equiv.symm (b, 1)).1
/-- Unapplied definition of `PrincipalLocalTriv.sectionAt`. -/
theorem sectionAt_def : τ.sectionAt = fun b ↦ (τ.equiv.symm (b, 1)).1 := by rfl
/-- Evaluation of `PrincipalLocalTriv.sectionAt`. -/
@[simp, grind =] theorem sectionAt_apply (b : τ.baseSet) :
    τ.sectionAt b = (τ.equiv.symm (b, 1)).1 := by rfl
/-- The local section `τ.sectionAt` is a section of `proj`. -/
theorem proj_sectionAt (b : τ.baseSet) : proj (τ.sectionAt b) = b.1 := τ.proj_equiv_symm (b, 1)
/-- The local section `τ.sectionAt : τ.baseSet → P` is diffeologically smooth. -/
@[fun_prop] theorem dSmooth_sectionAt : DSmooth τ.sectionAt :=
  dSmooth_subtype_val.comp (τ.equiv.dSmooth_symm.comp (dSmooth_id.prodMk dSmooth_const))
/-- A local section evaluated at a point of a second trivialization lies in its preimage. -/
theorem sectionAt_mem_preimage (τ₂ : PrincipalLocalTriv G B P proj) {b : B}
    (h₁ : b ∈ τ.baseSet) (h₂ : b ∈ τ₂.baseSet) : τ.sectionAt ⟨b, h₁⟩ ∈ proj ⁻¹' τ₂.baseSet := by
  change proj (τ.sectionAt ⟨b, h₁⟩) ∈ τ₂.baseSet; rw [τ.proj_sectionAt]; exact h₂
end Basic
end PrincipalLocalTriv

/-- A diffeological principal `G`-bundle `proj : P → B` over a diffeological base `B` with
diffeological structure group `G`. -/
structure PrincipalBundle (G B P : Type*) [Group G] [DiffeologicalSpace G]
    [IsDiffeologicalGroup G] [DiffeologicalSpace B] [DiffeologicalSpace P]
    [MulAction Gᵐᵒᵖ P] where
  /-- Bundle projection onto the base space `B`. -/
  proj : P → B
  /-- Diffeological smoothness of the bundle projection. -/
  dSmooth_proj : DSmooth proj
  /-- Diffeological smoothness of the right principal action `(p, g) ↦ op g • p`. -/
  dSmooth_smul : DSmooth (fun p : P × G ↦ MulOpposite.op p.2 • p.1)
  /-- Invariance of the bundle projection under the right `G`-action. -/
  proj_smul : ∀ (p : P) (g : G), proj (MulOpposite.op g • p) = proj p
  /-- Existence of a local trivialization around every point of the base space `B`. -/
  localTriv : ∀ b : B, ∃ τ : PrincipalLocalTriv G B P proj, b ∈ τ.baseSet

attribute [simp] PrincipalBundle.proj_smul

namespace PrincipalBundle
section Basic
variable {G B T : Type*} [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
  [DiffeologicalSpace B] [DiffeologicalSpace T] [MulAction Gᵐᵒᵖ T]

/-- The projection of a diffeological principal bundle is surjective. -/
theorem surjective_proj (P : PrincipalBundle G B T) : Surjective P.proj := fun b ↦ by
  obtain ⟨τ, hb⟩ := P.localTriv b; exact ⟨τ.sectionAt ⟨b, hb⟩, τ.proj_sectionAt ⟨b, hb⟩⟩
/-- The right `G`-action on the total space of a diffeological principal bundle is free. -/
theorem smul_eq_smul_iff (P : PrincipalBundle G B T) (p : T) (g₁ g₂ : G) :
    MulOpposite.op g₁ • p = MulOpposite.op g₂ • p ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨τ, hp⟩ := P.localTriv (P.proj p)
  have h1 : P.proj (MulOpposite.op g₁ • p) ∈ τ.baseSet := by simpa using hp
  have hτ := congrArg (fun x : P.proj ⁻¹' τ.baseSet ↦ (τ.equiv x).2)
    (Subtype.ext h : (⟨MulOpposite.op g₁ • p, h1⟩ : P.proj ⁻¹' τ.baseSet) = ⟨_, h ▸ h1⟩)
  rw [τ.equiv_smul ⟨p, hp⟩ g₁ h1, τ.equiv_smul ⟨p, hp⟩ g₂ (h ▸ h1)] at hτ; exact mul_left_cancel hτ

private lemma smul_triv_ratio (P : PrincipalBundle G B T) {p q : T} (h : P.proj p = P.proj q)
    (τ : PrincipalLocalTriv G B T P.proj) (hp : P.proj p ∈ τ.baseSet) :
    MulOpposite.op ((τ.equiv ⟨p, hp⟩).2⁻¹ * (τ.equiv ⟨q, show P.proj q ∈ τ.baseSet from h ▸ hp⟩).2)
      • p = q := by
  let x : P.proj ⁻¹' τ.baseSet := ⟨p, hp⟩
  let y : P.proj ⁻¹' τ.baseSet := ⟨q, show P.proj q ∈ τ.baseSet from h ▸ hp⟩
  have hmem : P.proj (MulOpposite.op ((τ.equiv x).2⁻¹ * (τ.equiv y).2) • p) ∈ τ.baseSet := by
    rw [P.proj_smul]; exact hp
  have hτ : τ.equiv ⟨_, hmem⟩ = τ.equiv y := by
    rw [τ.equiv_smul x _ hmem, show (τ.equiv x).1 = (τ.equiv y).1 from
      Subtype.ext (by rw [τ.proj_equiv x, τ.proj_equiv y]; exact h),
      ← mul_assoc, mul_inv_cancel, one_mul]
  exact congrArg Subtype.val (τ.equiv.injective hτ)

/-- The right `G`-action is simply transitive on every fiber. -/
theorem existsUnique_smul_eq (P : PrincipalBundle G B T) {p q : T} (h : P.proj p = P.proj q) :
    ∃! g : G, MulOpposite.op g • p = q := by
  obtain ⟨τ, hp⟩ := P.localTriv (P.proj p)
  exact ⟨_, P.smul_triv_ratio h τ hp, fun g hg ↦
    (P.smul_eq_smul_iff p g _).mp (hg.trans (P.smul_triv_ratio h τ hp).symm)⟩
/-- The unique structure-group element sending `p` to `q` in the same fiber. -/
def division (P : PrincipalBundle G B T) {p q : T} (h : P.proj p = P.proj q) : G :=
  (P.existsUnique_smul_eq h).exists.choose
/-- Definition of `PrincipalBundle.division` via choice from `existsUnique_smul_eq`. -/
theorem division_def (P : PrincipalBundle G B T) {p q : T} (h : P.proj p = P.proj q) :
    P.division h = (P.existsUnique_smul_eq h).exists.choose := by rfl
/-- Action identity characterizing `P.division h`: `op (P.division h) • p = q`. -/
@[simp, grind =] theorem smul_division (P : PrincipalBundle G B T) {p q : T}
    (h : P.proj p = P.proj q) : MulOpposite.op (P.division h) • p = q :=
  (P.existsUnique_smul_eq h).exists.choose_spec
/-- Characterization of `P.division h`: `g = P.division h` iff `op g • p = q`. -/
theorem eq_division_iff (P : PrincipalBundle G B T) {p q : T} (h : P.proj p = P.proj q) (g : G) :
    g = P.division h ↔ MulOpposite.op g • p = q :=
  ⟨fun hg ↦ by rw [hg, P.smul_division h],
   fun hg ↦ (P.smul_eq_smul_iff p g (P.division h)).mp (hg.trans (P.smul_division h).symm)⟩
/-- Division of a point by itself is the identity element `1 : G`. -/
@[simp, grind =] theorem division_self (P : PrincipalBundle G B T) (p : T) :
    P.division (rfl : P.proj p = P.proj p) = 1 := ((P.eq_division_iff rfl 1).mpr (by simp)).symm
/-- Right equivariance of `division` in the second argument. -/
@[simp, grind =] theorem division_smul_right (P : PrincipalBundle G B T) {p q : T}
    (h : P.proj p = P.proj q) (g : G) :
    P.division (h.trans (P.proj_smul q g).symm) = P.division h * g := by
  symm; rw [P.eq_division_iff, MulOpposite.op_mul, mul_smul, P.smul_division h]
/-- Left equivariance of `division` in the first argument. -/
@[simp, grind =] theorem division_smul_left (P : PrincipalBundle G B T) {p q : T}
    (h : P.proj p = P.proj q) (g : G) :
    P.division ((P.proj_smul p g).trans h) = g⁻¹ * P.division h := by
  symm; rw [P.eq_division_iff, smul_smul, ← MulOpposite.op_mul, mul_inv_cancel_left,
    P.smul_division h]
/-- Cocycle multiplicativity of `division` along a fiber triple `p, q, r`. -/
theorem division_mul_division (P : PrincipalBundle G B T) {p q r : T} (hpq : P.proj p = P.proj q)
    (hqr : P.proj q = P.proj r) : P.division hpq * P.division hqr = P.division (hpq.trans hqr) := by
  rw [P.eq_division_iff, MulOpposite.op_mul, mul_smul, P.smul_division hpq, P.smul_division hqr]
/-- Symmetry (inversion) of `division`. -/
@[simp, grind =] theorem inv_division (P : PrincipalBundle G B T) {p q : T}
    (h : P.proj p = P.proj q) : (P.division h)⁻¹ = P.division h.symm :=
  (P.eq_division_iff h.symm _).mpr <| (congrArg (MulOpposite.op (P.division h)⁻¹ • ·)
    (P.smul_division h).symm).trans (op_inv_smul_op_smul _ _)

private lemma division_conj_eq (P : PrincipalBundle G B T) {p₁ q₁ p₂ q₂ : T} {k₁ k₂ : G}
    (hp : MulOpposite.op k₁ • p₁ = p₂) (hq : MulOpposite.op k₂ • q₁ = q₂)
    (h₁ : P.proj p₁ = P.proj q₁) (h₂ : P.proj p₂ = P.proj q₂) :
    P.division h₂ = k₁⁻¹ * P.division h₁ * k₂ := by
  symm; rw [P.eq_division_iff, ← hp, ← hq, MulOpposite.op_mul, MulOpposite.op_mul,
    mul_smul, mul_smul, op_inv_smul_op_smul, P.smul_division h₁]

/-- The fiberwise division map `{pq : T × T // P.proj pq.1 = P.proj pq.2} → G` is smooth. -/
@[fun_prop] theorem dSmooth_division (P : PrincipalBundle G B T) :
    DSmooth (fun x : {pq : T × T // P.proj pq.1 = P.proj pq.2} ↦ P.division x.2) := by
  intro n γ hγ
  have hpq := isPlot_prod_iff.mp (isPlot_subtype_iff.mp hγ)
  refine DiffeologicalSpace.locality fun z₀ ↦ ?_
  obtain ⟨τ, hz₀⟩ := P.localTriv (P.proj (γ z₀).1.1)
  refine ⟨(fun z ↦ P.proj (γ z).1.1) ⁻¹' τ.baseSet,
    isOpen_iff_preimages_plots.mp τ.isOpen_baseSet n _ (P.dSmooth_proj n _ hpq.1), hz₀,
    fun {m} f hf hs ↦ ?_⟩
  let py : EuclideanSpace ℝ (Fin m) → P.proj ⁻¹' τ.baseSet := fun y ↦ ⟨(γ (f y)).1.1, hf y⟩
  let qy : EuclideanSpace ℝ (Fin m) → P.proj ⁻¹' τ.baseSet :=
    fun y ↦ ⟨(γ (f y)).1.2, show P.proj _ ∈ τ.baseSet from (γ (f y)).2 ▸ hf y⟩
  have hp : IsPlot py := isPlot_subtype_iff.mpr (DiffeologicalSpace.plot_reparam hpq.1 hs)
  have hq : IsPlot qy := isPlot_subtype_iff.mpr (DiffeologicalSpace.plot_reparam hpq.2 hs)
  have hprod :
      IsPlot (fun y : EuclideanSpace ℝ (Fin m) ↦ (τ.equiv (py y)).2⁻¹ * (τ.equiv (qy y)).2) :=
    dSmooth_mul m (fun y ↦ ((τ.equiv (py y)).2⁻¹, (τ.equiv (qy y)).2))
      (isPlot_prod_iff.mpr ⟨(dSmooth_inv.comp (dSmooth_snd.comp τ.equiv.dSmooth)) m _ hp,
        (dSmooth_snd.comp τ.equiv.dSmooth) m _ hq⟩)
  change IsPlot (fun y : EuclideanSpace ℝ (Fin m) ↦ P.division (γ (f y)).2); convert hprod using 1
  exact funext fun y ↦ ((P.eq_division_iff (γ (f y)).2 _).mpr
    (P.smul_triv_ratio (γ (f y)).2 τ (hf y))).symm

/-- The projection `P.proj : T → B` of a diffeological principal bundle is a subduction. -/
theorem isSubduction_proj (P : PrincipalBundle G B T) : IsSubduction P.proj where
  surjective := P.surjective_proj; dSmooth := P.dSmooth_proj
  locallyLifts {n p} hp := by
    rw [locallyLifts_iff]; intro z _; obtain ⟨τ, hz⟩ := P.localTriv (p z); classical
    let lift : EuclideanSpace ℝ (Fin n) → T := fun x ↦
      if hx : p x ∈ τ.baseSet then τ.sectionAt ⟨p x, hx⟩ else τ.sectionAt ⟨p z, hz⟩
    refine ⟨p ⁻¹' τ.baseSet, isOpen_iff_preimages_plots.mp τ.isOpen_baseSet n p hp, hz,
      subset_univ _, lift, ?_, fun x hx ↦ ?_⟩
    · rw [isPlotOn_iff]; intro m f hf hs
      rw [show lift ∘ f = fun y ↦ τ.sectionAt ⟨p (f y), hf (mem_univ y)⟩ from
        funext fun y ↦ by simp [lift, show p (f y) ∈ τ.baseSet from hf (mem_univ y)]]
      exact τ.dSmooth_sectionAt m _ (isPlot_subtype_iff.mpr (DiffeologicalSpace.plot_reparam hp hs))
    · change P.proj (lift x) = p x
      simp only [lift, show p x ∈ τ.baseSet from hx, ↓reduceDIte, τ.proj_sectionAt]
end Basic

/-! ### 2. Morphisms, equivalences, isomorphism classes, and trivial bundles -/

/-- A morphism of diffeological principal bundles over `α : G₁ →* G₂` and `f : B₁ → B₂`. -/
structure Morphism {G₁ B₁ T₁ G₂ B₂ T₂ : Type*}
    [Group G₁] [DiffeologicalSpace G₁] [IsDiffeologicalGroup G₁]
    [DiffeologicalSpace B₁] [DiffeologicalSpace T₁] [MulAction G₁ᵐᵒᵖ T₁]
    [Group G₂] [DiffeologicalSpace G₂] [IsDiffeologicalGroup G₂]
    [DiffeologicalSpace B₂] [DiffeologicalSpace T₂] [MulAction G₂ᵐᵒᵖ T₂]
    (P₁ : PrincipalBundle G₁ B₁ T₁) (P₂ : PrincipalBundle G₂ B₂ T₂)
    (α : G₁ →* G₂) (f : B₁ → B₂) where
  /-- Underlying map on total spaces. -/
  toFun : T₁ → T₂
  /-- Diffeological smoothness of `toFun`. -/
  dSmooth_toFun : DSmooth toFun
  /-- Compatibility with the bundle projections over `f`. -/
  proj_toFun : ∀ p : T₁, P₂.proj (toFun p) = f (P₁.proj p)
  /-- Equivariance with respect to `α : G₁ →* G₂`. -/
  toFun_smul : ∀ (p : T₁) (g : G₁), toFun (MulOpposite.op g • p) = MulOpposite.op (α g) • toFun p

namespace Morphism
variable {G₁ B₁ T₁ G₂ B₂ T₂ G₃ B₃ T₃ : Type*}
  [Group G₁] [DiffeologicalSpace G₁] [IsDiffeologicalGroup G₁]
  [DiffeologicalSpace B₁] [DiffeologicalSpace T₁] [MulAction G₁ᵐᵒᵖ T₁]
  [Group G₂] [DiffeologicalSpace G₂] [IsDiffeologicalGroup G₂]
  [DiffeologicalSpace B₂] [DiffeologicalSpace T₂] [MulAction G₂ᵐᵒᵖ T₂]
  [Group G₃] [DiffeologicalSpace G₃] [IsDiffeologicalGroup G₃]
  [DiffeologicalSpace B₃] [DiffeologicalSpace T₃] [MulAction G₃ᵐᵒᵖ T₃]
  {P₁ : PrincipalBundle G₁ B₁ T₁} {P₂ : PrincipalBundle G₂ B₂ T₂}
  {P₃ : PrincipalBundle G₃ B₃ T₃} {α : G₁ →* G₂} {f : B₁ → B₂}
/-- `FunLike` instance viewing a principal bundle morphism as a map on total spaces. -/
instance instFunLike : FunLike (Morphism P₁ P₂ α f) T₁ T₂ where
  coe φ := φ.toFun; coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr
/-- Two principal bundle morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {φ₁ φ₂ : Morphism P₁ P₂ α f} (h : ∀ p, φ₁ p = φ₂ p) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h
/-- The induced base map `f : B₁ → B₂` of any principal bundle morphism is smooth. -/
theorem dSmooth_base (φ : Morphism P₁ P₂ α f) : DSmooth f := by
  rw [P₁.isSubduction_proj.dSmooth_iff, show f ∘ P₁.proj = P₂.proj ∘ φ.toFun from
    funext fun p ↦ (φ.proj_toFun p).symm]
  exact P₂.dSmooth_proj.comp φ.dSmooth_toFun
/-- Identity morphism on a diffeological principal bundle. -/
protected def id (P : PrincipalBundle G₁ B₁ T₁) : Morphism P P (MonoidHom.id G₁) _root_.id where
  toFun := _root_.id; dSmooth_toFun := dSmooth_id; proj_toFun _ := rfl; toFun_smul _ _ := rfl
/-- Evaluation of the identity morphism. -/
@[simp, grind =] theorem id_apply (P : PrincipalBundle G₁ B₁ T₁) (p : T₁) : Morphism.id P p = p :=
  by rfl
/-- Composition of principal bundle morphisms. -/
def comp {β : G₂ →* G₃} {g : B₂ → B₃} (ψ : Morphism P₂ P₃ β g) (φ : Morphism P₁ P₂ α f) :
    Morphism P₁ P₃ (β.comp α) (g ∘ f) where
  toFun := ψ.toFun ∘ φ.toFun; dSmooth_toFun := ψ.dSmooth_toFun.comp φ.dSmooth_toFun
  proj_toFun p := by simp [ψ.proj_toFun, φ.proj_toFun]
  toFun_smul p a := by simp [φ.toFun_smul, ψ.toFun_smul]
/-- Evaluation of a composite principal bundle morphism. -/
@[simp, grind =] theorem comp_apply {β : G₂ →* G₃} {g : B₂ → B₃}
    (ψ : Morphism P₂ P₃ β g) (φ : Morphism P₁ P₂ α f) (p : T₁) : (ψ.comp φ) p = ψ (φ p) := by rfl
end Morphism

/-- An equivalence (isomorphism) of diffeological principal `G`-bundles over the same base `B`. -/
structure Equiv {G B T₁ T₂ : Type*}
    [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G] [DiffeologicalSpace B]
    [DiffeologicalSpace T₁] [MulAction Gᵐᵒᵖ T₁] [DiffeologicalSpace T₂] [MulAction Gᵐᵒᵖ T₂]
    (P₁ : PrincipalBundle G B T₁) (P₂ : PrincipalBundle G B T₂) where
  /-- Underlying diffeomorphism of total spaces. -/
  toDDiffeomorph : T₁ ≃ᵈ T₂
  /-- Compatibility with the bundle projections. -/
  proj_toFun : ∀ p : T₁, P₂.proj (toDDiffeomorph p) = P₁.proj p
  /-- Right `G`-equivariance. -/
  toFun_smul : ∀ (p : T₁) (g : G),
    toDDiffeomorph (MulOpposite.op g • p) = MulOpposite.op g • toDDiffeomorph p

namespace Equiv
variable {G B T₁ T₂ T₃ : Type*}
  [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G] [DiffeologicalSpace B]
  [DiffeologicalSpace T₁] [MulAction Gᵐᵒᵖ T₁] [DiffeologicalSpace T₂] [MulAction Gᵐᵒᵖ T₂]
  [DiffeologicalSpace T₃] [MulAction Gᵐᵒᵖ T₃]
  {P₁ : PrincipalBundle G B T₁} {P₂ : PrincipalBundle G B T₂} {P₃ : PrincipalBundle G B T₃}
/-- `EquivLike` instance for principal bundle equivalences. -/
instance instEquivLike : EquivLike (Equiv P₁ P₂) T₁ T₂ where
  coe e := e.toDDiffeomorph; inv e := e.toDDiffeomorph.symm
  left_inv e := e.toDDiffeomorph.symm_apply_apply; right_inv e := e.toDDiffeomorph.apply_symm_apply
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DDiffeomorph.ext (congrFun h)
/-- Two principal bundle equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Equiv P₁ P₂} (h : ∀ p, e₁ p = e₂ p) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
/-- Reflexive (identity) equivalence on a principal bundle. -/
@[refl] protected def refl (P : PrincipalBundle G B T₁) : Equiv P P where
  toDDiffeomorph := DDiffeomorph.refl T₁; proj_toFun _ := rfl; toFun_smul _ _ := rfl
/-- Evaluation of `PrincipalBundle.Equiv.refl`. -/
@[simp, grind =] theorem refl_apply (P : PrincipalBundle G B T₁) (p : T₁) : Equiv.refl P p = p :=
  by rfl
/-- Inverse of a principal bundle equivalence. -/
@[symm] protected def symm (e : Equiv P₁ P₂) : Equiv P₂ P₁ where
  toDDiffeomorph := e.toDDiffeomorph.symm
  proj_toFun p := by simpa using (e.proj_toFun (e.toDDiffeomorph.symm p)).symm
  toFun_smul p g := by apply e.toDDiffeomorph.injective; simp [e.toFun_smul]
/-- Evaluation of `e.symm` agrees with `e.toDDiffeomorph.symm`. -/
@[simp, grind =] theorem symm_apply (e : Equiv P₁ P₂) (p : T₂) :
    e.symm p = e.toDDiffeomorph.symm p := by rfl
/-- Composition (transitivity) of principal bundle equivalences. -/
@[trans] protected def trans (e₁ : Equiv P₁ P₂) (e₂ : Equiv P₂ P₃) : Equiv P₁ P₃ where
  toDDiffeomorph := e₁.toDDiffeomorph.trans e₂.toDDiffeomorph
  proj_toFun p := by simp [e₂.proj_toFun, e₁.proj_toFun]
  toFun_smul p g := by simp [e₁.toFun_smul, e₂.toFun_smul]
/-- Evaluation of a composite principal bundle equivalence. -/
@[simp, grind =] theorem trans_apply (e₁ : Equiv P₁ P₂) (e₂ : Equiv P₂ P₃) (p : T₁) :
    (e₁.trans e₂) p = e₂ (e₁ p) := by rfl
/-- Forgetful map from a principal bundle equivalence to a morphism over `id`. -/
def toMorphism (e : Equiv P₁ P₂) : Morphism P₁ P₂ (MonoidHom.id G) id where
  toFun := e.toDDiffeomorph; dSmooth_toFun := e.toDDiffeomorph.dSmooth
  proj_toFun := e.proj_toFun; toFun_smul := e.toFun_smul
/-- Evaluation of `e.toMorphism`. -/
@[simp, grind =] theorem toMorphism_apply (e : Equiv P₁ P₂) (p : T₁) : e.toMorphism p = e p := by
  rfl
end Equiv
end PrincipalBundle

/-- A bundled diffeological principal `G`-bundle over a fixed base `B`. -/
structure PrincipalBundleOver (G : Type u) (B : Type v) [Group G] [DiffeologicalSpace G]
    [IsDiffeologicalGroup G] [DiffeologicalSpace B] where
  /-- Underlying total space. -/
  TotalSpace : Type w
  /-- Diffeological structure on the total space. -/
  instDiff : DiffeologicalSpace TotalSpace
  /-- Right `G`-action on the total space. -/
  instAct : MulAction Gᵐᵒᵖ TotalSpace
  /-- Principal `G`-bundle structure over `B`. -/
  bundle : PrincipalBundle G B TotalSpace

namespace PrincipalBundleOver
/-- Diffeological structure on the total space of a bundled principal bundle. -/
instance instDiffeologicalSpaceTotalSpace {G : Type u} {B : Type v} [Group G]
    [DiffeologicalSpace G] [IsDiffeologicalGroup G] [DiffeologicalSpace B]
    (P : PrincipalBundleOver.{u, v, w} G B) : DiffeologicalSpace P.TotalSpace := P.instDiff
/-- Right `G`-action on the total space of a bundled principal bundle. -/
instance instMulActionTotalSpace {G : Type u} {B : Type v} [Group G] [DiffeologicalSpace G]
    [IsDiffeologicalGroup G] [DiffeologicalSpace B] (P : PrincipalBundleOver.{u, v, w} G B) :
    MulAction Gᵐᵒᵖ P.TotalSpace := P.instAct
/-- Isomorphism setoid on bundled diffeological principal `G`-bundles over `B`. -/
def setoid (G : Type u) (B : Type v) [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
    [DiffeologicalSpace B] : Setoid (PrincipalBundleOver.{u, v, w} G B) where
  r P₁ P₂ := Nonempty (PrincipalBundle.Equiv P₁.bundle P₂.bundle)
  iseqv :=
    { refl := fun P ↦ ⟨PrincipalBundle.Equiv.refl P.bundle⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩, trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }
/-- Isomorphism classes of diffeological principal `G`-bundles over `B`. -/
abbrev IsoClass (G : Type u) (B : Type v) [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
    [DiffeologicalSpace B] : Type (max u v (w + 1)) := Quotient (setoid.{u, v, w} G B)
variable {G : Type u} {B : Type v} [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
  [DiffeologicalSpace B]
/-- Characterization of the equivalence relation in `PrincipalBundleOver.setoid`. -/
theorem setoid_r_iff (P₁ P₂ : PrincipalBundleOver.{u, v, w} G B) :
    (setoid.{u, v, w} G B).r P₁ P₂ ↔ Nonempty (PrincipalBundle.Equiv P₁.bundle P₂.bundle) := by rfl
/-- Constructor mapping a bundled principal bundle to its isomorphism class. -/
abbrev IsoClass.mk (P : PrincipalBundleOver.{u, v, w} G B) : IsoClass.{u, v, w} G B :=
  Quotient.mk (setoid.{u, v, w} G B) P
/-- Two bundled principal bundles represent the same isomorphism class iff they are equivalent. -/
@[simp, grind =] theorem IsoClass.mk_eq_mk_iff (P₁ P₂ : PrincipalBundleOver.{u, v, w} G B) :
    IsoClass.mk P₁ = IsoClass.mk P₂ ↔ Nonempty (PrincipalBundle.Equiv P₁.bundle P₂.bundle) :=
  Quotient.eq (r := setoid.{u, v, w} G B)
end PrincipalBundleOver

/-- Dedicated total space `B × G` for the trivial diffeological principal `G`-bundle over `B`,
carrying its own diffeology and right `G`-action without adding an orphan instance on `B × G`. -/
@[ext] structure TrivialPrincipalTotal (B G : Type*) where
  /-- Base coordinate. -/
  base : B
  /-- Fiber coordinate in the structure group `G`. -/
  fiber : G

namespace TrivialPrincipalTotal
section Diff
variable {B G : Type*} [DiffeologicalSpace B] [DiffeologicalSpace G]
/-- Diffeological structure on `TrivialPrincipalTotal B G`, induced from `B × G`. -/
instance instDiffeologicalSpace : DiffeologicalSpace (TrivialPrincipalTotal B G) :=
  inducedDiffeology (fun x : TrivialPrincipalTotal B G ↦ (x.base, x.fiber))
/-- Canonical diffeomorphism `TrivialPrincipalTotal B G ≃ᵈ B × G`. -/
def toProdDDiffeomorph : TrivialPrincipalTotal B G ≃ᵈ B × G where
  toFun x := (x.base, x.fiber); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl
  dSmooth_toFun := dSmooth_inducedDiffeology_dom _
  dSmooth_invFun := (dSmooth_inducedDiffeology_rng _ _).mpr dSmooth_id
/-- Evaluation of `toProdDDiffeomorph`. -/
@[simp, grind =] theorem toProdDDiffeomorph_apply (x : TrivialPrincipalTotal B G) :
    toProdDDiffeomorph x = (x.base, x.fiber) := by rfl
/-- Evaluation of `toProdDDiffeomorph.symm`. -/
@[simp, grind =] theorem toProdDDiffeomorph_symm_apply (p : B × G) :
    toProdDDiffeomorph.symm p = ⟨p.1, p.2⟩ := by rfl
/-- Smoothness of `TrivialPrincipalTotal.base`. -/
@[fun_prop] theorem dSmooth_base : DSmooth (base : TrivialPrincipalTotal B G → B) :=
  dSmooth_fst.comp toProdDDiffeomorph.dSmooth
/-- Smoothness of `TrivialPrincipalTotal.fiber`. -/
@[fun_prop] theorem dSmooth_fiber : DSmooth (fiber : TrivialPrincipalTotal B G → G) :=
  dSmooth_snd.comp toProdDDiffeomorph.dSmooth
/-- Smoothness of the constructor `(b, g) ↦ ⟨b, g⟩`. -/
@[fun_prop] theorem dSmooth_mk :
    DSmooth (fun p : B × G ↦ (⟨p.1, p.2⟩ : TrivialPrincipalTotal B G)) :=
  toProdDDiffeomorph.dSmooth_symm
end Diff
section Act
variable {B G : Type*} [Monoid G]
/-- Right `G`-action on `TrivialPrincipalTotal B G`: `op g • ⟨b, h⟩ = ⟨b, h * g⟩`. -/
instance instMulAction : MulAction Gᵐᵒᵖ (TrivialPrincipalTotal B G) where
  smul g x := ⟨x.base, x.fiber * g.unop⟩
  one_smul x := by cases x; exact TrivialPrincipalTotal.ext rfl (mul_one _)
  mul_smul g₁ g₂ x := by cases x; exact TrivialPrincipalTotal.ext rfl (mul_assoc _ _ _).symm
/-- Action formula on `TrivialPrincipalTotal B G`. -/
@[simp, grind =] theorem op_smul_mk (g : G) (b : B) (h : G) :
    MulOpposite.op g • (⟨b, h⟩ : TrivialPrincipalTotal B G) = ⟨b, h * g⟩ := by rfl
/-- Base coordinate of an acted point in `TrivialPrincipalTotal B G`. -/
@[simp, grind =] theorem op_smul_base (g : G) (x : TrivialPrincipalTotal B G) :
    (MulOpposite.op g • x).base = x.base := by rfl
/-- Fiber coordinate of an acted point in `TrivialPrincipalTotal B G`. -/
@[simp, grind =] theorem op_smul_fiber (g : G) (x : TrivialPrincipalTotal B G) :
    (MulOpposite.op g • x).fiber = x.fiber * g := by rfl
end Act
end TrivialPrincipalTotal

namespace PrincipalBundle
/-- The trivial diffeological principal `G`-bundle over `B` on `TrivialPrincipalTotal B G`. -/
def trivial (G B : Type*) [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
    [DiffeologicalSpace B] : PrincipalBundle G B (TrivialPrincipalTotal B G) where
  proj x := x.base; dSmooth_proj := TrivialPrincipalTotal.dSmooth_base
  dSmooth_smul := TrivialPrincipalTotal.dSmooth_mk.comp
    ((TrivialPrincipalTotal.dSmooth_base.comp dSmooth_fst).prodMk
      ((TrivialPrincipalTotal.dSmooth_fiber.comp dSmooth_fst).mul dSmooth_snd))
  proj_smul _ _ := rfl
  localTriv b := ⟨{
    baseSet := Set.univ, isOpen_baseSet := @isOpen_univ B dTopology
    equiv := {
      toFun := fun x ↦ (⟨x.1.base, Set.mem_univ _⟩, x.1.fiber)
      invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, Set.mem_univ _⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      dSmooth_toFun :=
        ((TrivialPrincipalTotal.dSmooth_base.comp dSmooth_subtype_val).subtype_mk _).prodMk
          (TrivialPrincipalTotal.dSmooth_fiber.comp dSmooth_subtype_val)
      dSmooth_invFun := (TrivialPrincipalTotal.dSmooth_mk.comp
        ((dSmooth_subtype_val.comp dSmooth_fst).prodMk dSmooth_snd)).subtype_mk _ }
    proj_equiv := fun _ ↦ rfl, equiv_smul := fun _ _ _ ↦ rfl }, Set.mem_univ b⟩
section TrivialLemmas
variable {G B : Type*} [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
  [DiffeologicalSpace B]
/-- Evaluation of `(PrincipalBundle.trivial G B).proj`. -/
@[simp, grind =] theorem trivial_proj (x : TrivialPrincipalTotal B G) :
    (PrincipalBundle.trivial G B).proj x = x.base := by rfl
/-- Division in the trivial bundle equals `x.fiber⁻¹ * y.fiber`. -/
@[simp, grind =] theorem trivial_division {x y : TrivialPrincipalTotal B G}
    (h : (PrincipalBundle.trivial G B).proj x = (PrincipalBundle.trivial G B).proj y) :
    (PrincipalBundle.trivial G B).division h = x.fiber⁻¹ * y.fiber :=
  ((PrincipalBundle.trivial G B).eq_division_iff h _).mpr
    (TrivialPrincipalTotal.ext h (mul_inv_cancel_left _ _)) |>.symm
end TrivialLemmas

/-! ### 3. Quotient principal bundles and principal bundle extensions -/
section QuotientBundle
variable {G B T : Type*} [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
  [DiffeologicalSpace B] [DiffeologicalSpace T] [MulAction Gᵐᵒᵖ T]
/-- Orbit equivalence relation on `T` for the right action of a subgroup `K ≤ G`. -/
def quotientSetoid (_P : PrincipalBundle G B T) (K : Subgroup G) : Setoid T where
  r p q := ∃ k : K, MulOpposite.op (k : G) • p = q
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨k, hk⟩ ↦ ⟨k⁻¹, by rw [← hk, Subgroup.coe_inv, op_inv_smul_op_smul]⟩
      trans := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₁ * k₂, by
        rw [← h₂, ← h₁, smul_smul, ← MulOpposite.op_mul, Subgroup.coe_mul]⟩ }
/-- Characterization of the orbit equivalence relation in `PrincipalBundle.quotientSetoid`. -/
@[simp] theorem quotientSetoid_r_iff (P : PrincipalBundle G B T) (K : Subgroup G) {p q : T} :
    (P.quotientSetoid K).r p q ↔ ∃ k : K, MulOpposite.op (k : G) • p = q := by rfl
/-- Total space `T / K` of the quotient principal bundle modulo a subgroup `K ≤ G`. -/
abbrev QuotientTotal (P : PrincipalBundle G B T) (K : Subgroup G) : Type _ :=
  Quotient (P.quotientSetoid K)
namespace QuotientTotal
variable {P : PrincipalBundle G B T} {K : Subgroup G}
/-- Quotient projection `T → QuotientTotal P K`. -/
abbrev mk (p : T) : QuotientTotal P K := Quotient.mk (P.quotientSetoid K) p
/-- The quotient projection `QuotientTotal.mk` is diffeologically smooth. -/
@[fun_prop] theorem dSmooth_mk : DSmooth (mk : T → QuotientTotal P K) :=
  (isSubduction_quotient_mk (P.quotientSetoid K)).dSmooth
/-- Equality characterization in `QuotientTotal P K`. -/
theorem mk_eq_mk_iff {p q : T} :
    mk (P := P) (K := K) p = mk q ↔ ∃ k : K, MulOpposite.op (k : G) • p = q :=
  Quotient.eq (r := P.quotientSetoid K)
/-- Right action by elements of `K` leaves classes in `QuotientTotal P K` unchanged. -/
@[simp] theorem mk_smul_mem (p : T) {k : G} (hk : k ∈ K) :
    mk (P := P) (K := K) (MulOpposite.op k • p) = mk p :=
  mk_eq_mk_iff.mpr ⟨⟨k⁻¹, K.inv_mem hk⟩, op_inv_smul_op_smul k p⟩
/-- Induced right action of `(G ⧸ K)ᵐᵒᵖ` on `QuotientTotal P K` when `K` is normal in `G`. -/
instance instMulAction [K.Normal] : MulAction (G ⧸ K)ᵐᵒᵖ (QuotientTotal P K) where
  smul g q := Quotient.liftOn₂ q g.unop
    (fun p a ↦ mk (P := P) (K := K) (MulOpposite.op a • p))
    (fun p₁ a₁ p₂ a₂ hr ha ↦ by
      obtain ⟨k, hk⟩ := (P.quotientSetoid_r_iff K).mp hr
      have hconj : a₁⁻¹ * (k : G) * a₁ ∈ K := by
        simpa [mul_assoc] using (inferInstance : K.Normal).conj_mem' (k : G) k.2 a₁
      refine mk_eq_mk_iff.mpr ⟨⟨a₁⁻¹ * (k : G) * a₁ * (a₁⁻¹ * a₂),
        K.mul_mem hconj ((QuotientGroup.leftRel_apply).mp ha)⟩, ?_⟩
      rw [← hk, smul_smul, smul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]; congr 2; group)
  one_smul q := Quotient.inductionOn q fun p ↦ by
    change mk (P := P) (K := K) (MulOpposite.op (1 : G) • p) = mk p; simp
  mul_smul g₁ g₂ q := by
    rcases g₁ with ⟨g₁⟩; rcases g₂ with ⟨g₂⟩
    exact Quotient.inductionOn₃ g₁ g₂ q fun a₁ a₂ p ↦
      congrArg (mk (P := P) (K := K)) ((congrArg (· • p) (MulOpposite.op_mul a₂ a₁)).trans
        (mul_smul (MulOpposite.op a₁) _ p))
/-- Formula for the right `(G ⧸ K)`-action on `QuotientTotal P K`. -/
@[simp] theorem op_smul_mk [K.Normal] (g : G) (p : T) :
    MulOpposite.op (QuotientGroup.mk g : G ⧸ K) • mk (P := P) (K := K) p =
      mk (P := P) (K := K) (MulOpposite.op g • p) := by rfl
/-- Bundle projection `QuotientTotal P K → B`. -/
def proj : QuotientTotal P K → B :=
  Quotient.lift P.proj fun _ _ ⟨_, hk⟩ ↦ by rw [← hk, P.proj_smul]
/-- Evaluation of `QuotientTotal.proj` on a class. -/
@[simp, grind =] theorem proj_mk (p : T) : proj (P := P) (K := K) (mk p) = P.proj p := by rfl
/-- Smoothness of `QuotientTotal.proj`. -/
@[fun_prop] theorem dSmooth_proj : DSmooth (proj (P := P) (K := K)) :=
  P.dSmooth_proj.quotient_lift _
end QuotientTotal

/-- Quotient diffeological principal `(G ⧸ K)`-bundle `T / K → B` for `K ◁ G`. -/
def quotient (P : PrincipalBundle G B T) (K : Subgroup G) [K.Normal] :
    PrincipalBundle (G ⧸ K) B (QuotientTotal P K) where
  proj := QuotientTotal.proj; dSmooth_proj := QuotientTotal.dSmooth_proj
  dSmooth_smul := (((isSubduction_quotient_mk (P.quotientSetoid K)).prodMap
    (isSubduction_quotientGroup_mk K)).dSmooth_iff _).mpr
      (QuotientTotal.dSmooth_mk.comp P.dSmooth_smul)
  proj_smul q g := Quotient.inductionOn₂ q g fun p a ↦ P.proj_smul p a
  localTriv b := by
    obtain ⟨τ, hb⟩ := P.localTriv b; classical
    let toFunLift : QuotientTotal P K → τ.baseSet × (G ⧸ K) := Quotient.lift
      (fun p ↦ if hp : P.proj p ∈ τ.baseSet then
        ((τ.equiv ⟨p, hp⟩).1, (QuotientGroup.mk (τ.equiv ⟨p, hp⟩).2 : G ⧸ K)) else (⟨b, hb⟩, 1))
      (fun p₁ p₂ ⟨k, hk⟩ ↦ by
        have hiff : P.proj p₁ ∈ τ.baseSet ↔ P.proj p₂ ∈ τ.baseSet := by rw [← hk, P.proj_smul]
        by_cases hp₁ : P.proj p₁ ∈ τ.baseSet
        · have hp₂ := hiff.mp hp₁; simp only [hp₁, hp₂, ↓reduceDIte]
          have hτ := τ.equiv_smul ⟨p₁, hp₁⟩ k (hk.symm ▸ hp₂)
          rw [show (⟨MulOpposite.op (k : G) • p₁, hk.symm ▸ hp₂⟩ : P.proj ⁻¹' τ.baseSet) =
            ⟨p₂, hp₂⟩ from Subtype.ext hk] at hτ
          refine Prod.ext (congrArg Prod.fst hτ).symm
            (Quotient.sound (by simp [QuotientGroup.leftRel_apply, congrArg Prod.snd hτ])).symm
        · simp only [hp₁, mt hiff.mpr hp₁, ↓reduceDIte])
    let toFun : (QuotientTotal.proj (P := P) (K := K) ⁻¹' τ.baseSet) → τ.baseSet × (G ⧸ K) :=
      fun x ↦ toFunLift x.1
    let invFun : τ.baseSet × (G ⧸ K) → (QuotientTotal.proj (P := P) (K := K) ⁻¹' τ.baseSet) :=
      fun y ↦ ⟨Quotient.liftOn y.2
        (fun g ↦ QuotientTotal.mk (P := P) (K := K) (τ.equiv.symm (y.1, g)).1)
        (fun g₁ g₂ hg ↦ by
          have heq := τ.equiv_symm_smul P.proj_smul (y.1, g₁) (g₁⁻¹ * g₂)
          rw [mul_inv_cancel_left] at heq
          rw [heq, QuotientTotal.mk_smul_mem _ ((QuotientGroup.leftRel_apply).mp hg)]),
        Quotient.inductionOn y.2 fun g ↦ (τ.proj_equiv_symm (y.1, g)).symm ▸ y.1.2⟩
    have hto : ∀ (p : T) (hp : P.proj p ∈ τ.baseSet), toFun ⟨QuotientTotal.mk p, hp⟩ =
        ((τ.equiv ⟨p, hp⟩).1, QuotientGroup.mk (τ.equiv ⟨p, hp⟩).2) := fun p hp ↦ by
      change (if hp' : P.proj p ∈ τ.baseSet then _ else _) = _; simp only [hp, ↓reduceDIte]
    refine ⟨{
      baseSet := τ.baseSet, isOpen_baseSet := τ.isOpen_baseSet
      equiv := {
        toFun := toFun, invFun := invFun
        left_inv := fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun p hp ↦ Subtype.ext <| by
          rw [hto p hp]; exact congrArg QuotientTotal.mk (Subtype.ext_iff.mp
            (τ.equiv.symm_apply_apply ⟨p, hp⟩))) hq
        right_inv := fun ⟨y, gq⟩ ↦ Quotient.inductionOn gq fun g ↦ by
          have hm : P.proj (τ.equiv.symm (y, g)).1 ∈ τ.baseSet :=
            (τ.proj_equiv_symm (y, g)).symm ▸ y.2
          rw [show invFun (y, QuotientGroup.mk g) =
            ⟨QuotientTotal.mk (τ.equiv.symm (y, g)).1, hm⟩ from Subtype.ext rfl, hto,
            show (⟨(τ.equiv.symm (y, g)).1, hm⟩ : P.proj ⁻¹' τ.baseSet) = τ.equiv.symm (y, g) from
              Subtype.ext rfl, τ.equiv.apply_symm_apply]
        dSmooth_toFun := by
          let S := QuotientTotal.proj (P := P) (K := K) ⁻¹' τ.baseSet
          rw [((isSubduction_quotient_mk (P.quotientSetoid K)).restrictPreimage S).dSmooth_iff,
            show toFun ∘ S.restrictPreimage (QuotientTotal.mk (P := P) (K := K)) =
              fun x : P.proj ⁻¹' τ.baseSet ↦ ((τ.equiv x).1, QuotientGroup.mk (τ.equiv x).2) from
              funext fun ⟨p, hp⟩ ↦ hto p hp]
          exact (dSmooth_fst.comp τ.equiv.dSmooth).prodMk
            ((dSmooth_quotientGroup_mk K).comp (dSmooth_snd.comp τ.equiv.dSmooth))
        dSmooth_invFun := by
          rw [((DDiffeomorph.refl τ.baseSet).isSubduction.prodMap
            (isSubduction_quotientGroup_mk K)).dSmooth_iff]
          exact (QuotientTotal.dSmooth_mk.comp
            (dSmooth_subtype_val.comp τ.equiv.dSmooth_symm)).subtype_mk _ }
      proj_equiv := fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun p hp ↦
        (congrArg (fun z : τ.baseSet × (G ⧸ K) ↦ z.1.1) (hto p hp)).trans
          (τ.proj_equiv ⟨p, hp⟩)) hq
      equiv_smul := fun ⟨q, hq⟩ gq hx ↦ Quotient.inductionOn₂ q gq (fun p g hp hx' ↦ by
        change toFun ⟨QuotientTotal.mk (MulOpposite.op g • p), hx'⟩ =
          ((toFun ⟨QuotientTotal.mk p, hp⟩).1, (toFun ⟨QuotientTotal.mk p, hp⟩).2 *
            QuotientGroup.mk g)
        rw [hto _ hx', hto _ hp, τ.equiv_smul ⟨p, hp⟩ g hx']; rfl) hq hx }, hb⟩

/-- Evaluation of `(P.quotient K).proj` on a quotient class. -/
@[simp, grind =] theorem quotient_proj_mk (P : PrincipalBundle G B T) (K : Subgroup G) [K.Normal]
    (p : T) : (P.quotient K).proj (QuotientTotal.mk p) = P.proj p := by rfl
/-- A principal `G`-bundle `P` is an extension of a principal `(G ⧸ K)`-bundle `R` along `K ◁ G`
if `P.quotient K` is equivalent to `R`. -/
def IsExtension (P : PrincipalBundle G B T) (K : Subgroup G) [K.Normal] {S : Type*}
    [DiffeologicalSpace S] [MulAction (G ⧸ K)ᵐᵒᵖ S] (R : PrincipalBundle (G ⧸ K) B S) : Prop :=
  Nonempty (Equiv (P.quotient K) R)
/-- Unapplied definition of `PrincipalBundle.IsExtension`. -/
theorem isExtension_def (P : PrincipalBundle G B T) (K : Subgroup G) [K.Normal] {S : Type*}
    [DiffeologicalSpace S] [MulAction (G ⧸ K)ᵐᵒᵖ S] (R : PrincipalBundle (G ⧸ K) B S) :
    P.IsExtension K R = Nonempty (Equiv (P.quotient K) R) := by rfl
/-- Characterization of `PrincipalBundle.IsExtension`. -/
@[simp, grind =] theorem isExtension_iff (P : PrincipalBundle G B T) (K : Subgroup G) [K.Normal]
    {S : Type*} [DiffeologicalSpace S] [MulAction (G ⧸ K)ᵐᵒᵖ S]
    (R : PrincipalBundle (G ⧸ K) B S) :
    P.IsExtension K R ↔ Nonempty (Equiv (P.quotient K) R) := by rfl
end QuotientBundle

/-- Canonical equivalence `(trivial G B).quotient K ≃ trivial (G ⧸ K) B` for any `K ◁ G`. -/
def quotientTrivialEquiv (G B : Type*) [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
    [DiffeologicalSpace B] (K : Subgroup G) [K.Normal] :
    Equiv ((PrincipalBundle.trivial G B).quotient K) (PrincipalBundle.trivial (G ⧸ K) B) := by
  let f : B × (G ⧸ K) → QuotientTotal (PrincipalBundle.trivial G B) K := fun p ↦
    Quotient.liftOn p.2
      (fun g ↦ QuotientTotal.mk (P := PrincipalBundle.trivial G B) (K := K) ⟨p.1, g⟩)
      (fun g₁ g₂ hg ↦ by
        rw [show (⟨p.1, g₂⟩ : TrivialPrincipalTotal B G) = MulOpposite.op (g₁⁻¹ * g₂) • ⟨p.1, g₁⟩
          from TrivialPrincipalTotal.ext rfl (mul_inv_cancel_left g₁ g₂).symm,
          QuotientTotal.mk_smul_mem _ ((QuotientGroup.leftRel_apply).mp hg)])
  have hf : DSmooth f :=
    (((DDiffeomorph.refl B).isSubduction.prodMap
      (isSubduction_quotientGroup_mk K)).dSmooth_iff _).mpr
      (QuotientTotal.dSmooth_mk.comp TrivialPrincipalTotal.dSmooth_mk)
  exact {
    toDDiffeomorph := {
      toFun := Quotient.lift
        (fun x : TrivialPrincipalTotal B G ↦ ⟨x.base, QuotientGroup.mk x.fiber⟩)
        (fun x y ⟨k, hk⟩ ↦ TrivialPrincipalTotal.ext
          (by simpa using congrArg TrivialPrincipalTotal.base hk)
          (by rw [← congrArg TrivialPrincipalTotal.fiber hk]
              exact Quotient.sound (by simp [QuotientGroup.leftRel_apply])))
      invFun := fun y ↦ f (y.base, y.fiber)
      left_inv := fun q ↦ Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, gq⟩ ↦ Quotient.inductionOn gq fun _ ↦ rfl
      dSmooth_toFun := (TrivialPrincipalTotal.dSmooth_mk.comp
        (TrivialPrincipalTotal.dSmooth_base.prodMk
          ((dSmooth_quotientGroup_mk K).comp TrivialPrincipalTotal.dSmooth_fiber))).quotient_lift _
      dSmooth_invFun := hf.comp TrivialPrincipalTotal.toProdDDiffeomorph.dSmooth }
    proj_toFun := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
    toFun_smul := fun q gq ↦ Quotient.inductionOn₂ q gq fun _ _ ↦ rfl }

/-- Evaluation of `PrincipalBundle.quotientTrivialEquiv` on a quotient class. -/
@[simp, grind =] theorem quotientTrivialEquiv_apply_mk (G B : Type*) [Group G]
    [DiffeologicalSpace G] [IsDiffeologicalGroup G] [DiffeologicalSpace B]
    (K : Subgroup G) [K.Normal] (x : TrivialPrincipalTotal B G) :
    quotientTrivialEquiv G B K (QuotientTotal.mk x) = ⟨x.base, QuotientGroup.mk x.fiber⟩ := by
  rfl

/-- Evaluation of `(PrincipalBundle.quotientTrivialEquiv G B K).symm` on a coset representative. -/
@[simp, grind =] theorem quotientTrivialEquiv_symm_apply (G B : Type*) [Group G]
    [DiffeologicalSpace G] [IsDiffeologicalGroup G] [DiffeologicalSpace B]
    (K : Subgroup G) [K.Normal] (b : B) (g : G) :
    (quotientTrivialEquiv G B K).toDDiffeomorph.symm ⟨b, QuotientGroup.mk g⟩ =
      QuotientTotal.mk (P := PrincipalBundle.trivial G B) (K := K) ⟨b, g⟩ := by
  rfl

/-- The trivial principal `G`-bundle is an extension of the trivial `(G ⧸ K)`-bundle along every
normal subgroup `K ◁ G`. -/
theorem isExtension_trivial (G B : Type*) [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
    [DiffeologicalSpace B] (K : Subgroup G) [K.Normal] :
    (PrincipalBundle.trivial G B).IsExtension K (PrincipalBundle.trivial (G ⧸ K) B) :=
  ⟨quotientTrivialEquiv G B K⟩

/-! ### 4. Associated bundles, pushforward, inner group bundles, and Atiyah groupoids -/
section Associated
variable {G B T : Type*} [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
  [DiffeologicalSpace B] [DiffeologicalSpace T] [MulAction Gᵐᵒᵖ T]
/-- Equivalence relation on `T × F` defining `P ×_G F = (T × F) / G`. -/
def associatedSetoid (_P : PrincipalBundle G B T) (F : Type*) [MulAction G F] :
    Setoid (T × F) where
  r x y := ∃ g : G, MulOpposite.op g • x.1 = y.1 ∧ g⁻¹ • x.2 = y.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨g, h1, h2⟩ ↦ ⟨g⁻¹, by rw [← h1, op_inv_smul_op_smul], by simp [← h2]⟩
      trans := fun ⟨g₁, h1, h2⟩ ⟨g₂, h3, h4⟩ ↦ ⟨g₁ * g₂,
        by rw [← h3, ← h1, smul_smul, ← MulOpposite.op_mul], by simp [← h4, ← h2, mul_smul]⟩ }
/-- Characterization of the equivalence relation in `PrincipalBundle.associatedSetoid`. -/
@[simp] theorem associatedSetoid_r_iff (P : PrincipalBundle G B T) (F : Type*) [MulAction G F]
    {x y : T × F} :
    (P.associatedSetoid F).r x y ↔ ∃ g : G, MulOpposite.op g • x.1 = y.1 ∧ g⁻¹ • x.2 = y.2 := by
  rfl
/-- Total space `P ×_G F = (T × F) / G` of the associated diffeological bundle with fiber `F`. -/
abbrev AssociatedTotal (P : PrincipalBundle G B T) (F : Type*) [MulAction G F] : Type _ :=
  Quotient (P.associatedSetoid F)
namespace AssociatedTotal
variable {P : PrincipalBundle G B T} {F : Type*} [MulAction G F]
/-- Quotient constructor `[p, v]` for the associated bundle. -/
abbrev mk (p : T) (v : F) : AssociatedTotal P F := Quotient.mk (P.associatedSetoid F) (p, v)
/-- The quotient map `(p, v) ↦ [p, v]` is diffeologically smooth. -/
@[fun_prop] theorem dSmooth_mk [DiffeologicalSpace F] :
    DSmooth (fun x : T × F ↦ mk (P := P) x.1 x.2) :=
  (isSubduction_quotient_mk (P.associatedSetoid F)).dSmooth
/-- Equality characterization in `AssociatedTotal P F`. -/
theorem mk_eq_mk_iff {p₁ p₂ : T} {v₁ v₂ : F} :
    mk (P := P) p₁ v₁ = mk p₂ v₂ ↔ ∃ g : G, MulOpposite.op g • p₁ = p₂ ∧ g⁻¹ • v₁ = v₂ :=
  Quotient.eq (r := P.associatedSetoid F)
/-- Fundamental balancing identity `[op g • p, v] = [p, g • v]`. -/
@[simp] theorem mk_smul (p : T) (g : G) (v : F) :
    mk (P := P) (MulOpposite.op g • p) v = mk p (g • v) :=
  mk_eq_mk_iff.mpr ⟨g⁻¹, op_inv_smul_op_smul g p, by simp⟩
/-- Bundle projection `AssociatedTotal P F → B`. -/
def proj : AssociatedTotal P F → B :=
  Quotient.lift (fun x : T × F ↦ P.proj x.1) fun _ _ ⟨_, h1, _⟩ ↦ by rw [← h1, P.proj_smul]
/-- Evaluation of `AssociatedTotal.proj` on a class. -/
@[simp, grind =] theorem proj_mk (p : T) (v : F) : proj (P := P) (mk p v) = P.proj p := by rfl
/-- Smoothness of `AssociatedTotal.proj`. -/
@[fun_prop] theorem dSmooth_proj [DiffeologicalSpace F] : DSmooth (proj (P := P) (F := F)) :=
  (P.dSmooth_proj.comp dSmooth_fst).quotient_lift _
end AssociatedTotal

section Pushforward
variable {H : Type*} [Group H]
/-- Equivalence relation on `T × H` for change of structure group along `α : G →* H`. -/
def pushforwardSetoid (_P : PrincipalBundle G B T) (α : G →* H) : Setoid (T × H) where
  r x y := ∃ g : G, MulOpposite.op g • x.1 = y.1 ∧ (α g)⁻¹ * x.2 = y.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨g, h1, h2⟩ ↦ ⟨g⁻¹, by rw [← h1, op_inv_smul_op_smul], by simp [← h2]⟩
      trans := fun ⟨g₁, h1, h2⟩ ⟨g₂, h3, h4⟩ ↦ ⟨g₁ * g₂,
        by rw [← h3, ← h1, smul_smul, ← MulOpposite.op_mul], by simp [← h4, ← h2, mul_assoc]⟩ }
/-- Characterization of the equivalence relation in `PrincipalBundle.pushforwardSetoid`. -/
@[simp] theorem pushforwardSetoid_r_iff (P : PrincipalBundle G B T) (α : G →* H) {x y : T × H} :
    (P.pushforwardSetoid α).r x y ↔
      ∃ g : G, MulOpposite.op g • x.1 = y.1 ∧ (α g)⁻¹ * x.2 = y.2 := by rfl
/-- Total space `P ×_α H = (T × H) / G` of the pushforward principal `H`-bundle along `α`. -/
abbrev PushforwardTotal (P : PrincipalBundle G B T) (α : G →* H) : Type _ :=
  Quotient (P.pushforwardSetoid α)
namespace PushforwardTotal
variable {P : PrincipalBundle G B T} {α : G →* H}
/-- Quotient constructor `[p, h]` for `PushforwardTotal P α`. -/
abbrev mk (p : T) (h : H) : PushforwardTotal P α := Quotient.mk (P.pushforwardSetoid α) (p, h)
/-- The quotient projection `(p, h) ↦ [p, h]` is diffeologically smooth. -/
@[fun_prop] theorem dSmooth_mk [DiffeologicalSpace H] :
    DSmooth (fun x : T × H ↦ mk (P := P) (α := α) x.1 x.2) :=
  (isSubduction_quotient_mk (P.pushforwardSetoid α)).dSmooth
/-- Equality characterization in `PushforwardTotal P α`. -/
theorem mk_eq_mk_iff {p₁ p₂ : T} {h₁ h₂ : H} :
    mk (P := P) (α := α) p₁ h₁ = mk p₂ h₂ ↔
      ∃ g : G, MulOpposite.op g • p₁ = p₂ ∧ (α g)⁻¹ * h₁ = h₂ :=
  Quotient.eq (r := P.pushforwardSetoid α)
/-- Balancing identity `[op g • p, h] = [p, α g * h]` in `PushforwardTotal P α`. -/
@[simp] theorem mk_smul (p : T) (g : G) (h : H) :
    mk (P := P) (α := α) (MulOpposite.op g • p) h = mk p (α g * h) :=
  mk_eq_mk_iff.mpr ⟨g⁻¹, op_inv_smul_op_smul g p, by simp⟩
/-- Right `H`-action on `PushforwardTotal P α`: `op h' • [p, h] = [p, h * h']`. -/
instance instMulAction : MulAction Hᵐᵒᵖ (PushforwardTotal P α) where
  smul h' x := Quotient.liftOn x (fun ph ↦ mk (P := P) (α := α) ph.1 (ph.2 * h'.unop))
    (fun _ _ hr ↦ by
      obtain ⟨g, h1, h2⟩ := (P.pushforwardSetoid_r_iff α).mp hr
      exact mk_eq_mk_iff.mpr ⟨g, h1, by rw [← mul_assoc, h2]⟩)
  one_smul x := Quotient.inductionOn x fun ⟨p, h⟩ ↦ congrArg (mk p) (mul_one h)
  mul_smul h₁ h₂ x := Quotient.inductionOn x fun ⟨p, h⟩ ↦
    congrArg (mk p) (mul_assoc h h₂.unop h₁.unop).symm
/-- Action formula on `PushforwardTotal P α`. -/
@[simp] theorem op_smul_mk (h' : H) (p : T) (h : H) :
    MulOpposite.op h' • mk (P := P) (α := α) p h = mk p (h * h') := by rfl
/-- Bundle projection `PushforwardTotal P α → B`. -/
def proj : PushforwardTotal P α → B :=
  Quotient.lift (fun x : T × H ↦ P.proj x.1) fun _ _ ⟨_, h1, _⟩ ↦ by rw [← h1, P.proj_smul]
/-- Evaluation of `PushforwardTotal.proj` on a class. -/
@[simp, grind =] theorem proj_mk (p : T) (h : H) :
    proj (P := P) (α := α) (mk p h) = P.proj p := by rfl
/-- Smoothness of `PushforwardTotal.proj`. -/
@[fun_prop] theorem dSmooth_proj [DiffeologicalSpace H] : DSmooth (proj (P := P) (α := α)) :=
  (P.dSmooth_proj.comp dSmooth_fst).quotient_lift _
end PushforwardTotal

/-- Pushforward (change of structure group) of a diffeological principal `G`-bundle along a smooth
group homomorphism `α : G →* H`. -/
def pushforward [DiffeologicalSpace H] [IsDiffeologicalGroup H]
    (P : PrincipalBundle G B T) (α : G →* H) (hα : DSmooth α) :
    PrincipalBundle H B (PushforwardTotal P α) where
  proj := PushforwardTotal.proj; dSmooth_proj := PushforwardTotal.dSmooth_proj
  dSmooth_smul := (((isSubduction_quotient_mk (P.pushforwardSetoid α)).prodMap
    (DDiffeomorph.refl H).isSubduction).dSmooth_iff _).mpr (PushforwardTotal.dSmooth_mk.comp
      ((dSmooth_fst.comp dSmooth_fst).prodMk ((dSmooth_snd.comp dSmooth_fst).mul dSmooth_snd)))
  proj_smul x _ := Quotient.inductionOn x fun ⟨_, _⟩ ↦ rfl
  localTriv b := by
    obtain ⟨τ, hb⟩ := P.localTriv b; classical
    let toFunLift : PushforwardTotal P α → τ.baseSet × H := Quotient.lift
      (fun ph ↦ if hp : P.proj ph.1 ∈ τ.baseSet then
        ((τ.equiv ⟨ph.1, hp⟩).1, α (τ.equiv ⟨ph.1, hp⟩).2 * ph.2) else (⟨b, hb⟩, 1))
      (fun ph₁ ph₂ ⟨g, h1, h2⟩ ↦ by
        have hiff : P.proj ph₁.1 ∈ τ.baseSet ↔ P.proj ph₂.1 ∈ τ.baseSet := by rw [← h1, P.proj_smul]
        by_cases hp₁ : P.proj ph₁.1 ∈ τ.baseSet
        · have hp₂ := hiff.mp hp₁; simp only [hp₁, hp₂, ↓reduceDIte]
          have hτ := τ.equiv_smul ⟨ph₁.1, hp₁⟩ g (h1.symm ▸ hp₂)
          rw [show (⟨MulOpposite.op g • ph₁.1, h1.symm ▸ hp₂⟩ : P.proj ⁻¹' τ.baseSet) =
            ⟨ph₂.1, hp₂⟩ from Subtype.ext h1] at hτ
          refine Prod.ext (congrArg Prod.fst hτ).symm ?_
          rw [congrArg Prod.snd hτ, ← h2, map_mul, mul_assoc, mul_inv_cancel_left]
        · simp only [hp₁, mt hiff.mpr hp₁, ↓reduceDIte])
    let toFun : (PushforwardTotal.proj (P := P) (α := α) ⁻¹' τ.baseSet) → τ.baseSet × H :=
      fun x ↦ toFunLift x.1
    let invFun : τ.baseSet × H → (PushforwardTotal.proj (P := P) (α := α) ⁻¹' τ.baseSet) :=
      fun y ↦ ⟨PushforwardTotal.mk (P := P) (α := α) (τ.sectionAt y.1) y.2, by
        change P.proj (τ.sectionAt y.1) ∈ τ.baseSet; rw [τ.proj_sectionAt]; exact y.1.2⟩
    have hto : ∀ (p : T) (h : H) (hp : P.proj p ∈ τ.baseSet), toFun ⟨PushforwardTotal.mk p h, hp⟩ =
        ((τ.equiv ⟨p, hp⟩).1, α (τ.equiv ⟨p, hp⟩).2 * h) := fun p h hp ↦ by
      change (if hp' : P.proj p ∈ τ.baseSet then _ else _) = _; simp only [hp, ↓reduceDIte]
    refine ⟨{
      baseSet := τ.baseSet, isOpen_baseSet := τ.isOpen_baseSet
      equiv := {
        toFun := toFun, invFun := invFun
        left_inv := fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun ⟨p, h⟩ hp ↦ Subtype.ext <| by
          rw [hto p h hp]; change PushforwardTotal.mk (P := P) (α := α)
            (τ.sectionAt (τ.equiv ⟨p, hp⟩).1) (α (τ.equiv ⟨p, hp⟩).2 * h) = _
          rw [← PushforwardTotal.mk_smul]; congr 1
          have heq := τ.equiv_symm_smul P.proj_smul ((τ.equiv ⟨p, hp⟩).1, (1 : G))
            (τ.equiv ⟨p, hp⟩).2
          dsimp only at heq; rw [one_mul, Prod.mk.eta, τ.equiv.symm_apply_apply] at heq
          exact heq.symm) hq
        right_inv := fun ⟨y, h⟩ ↦ by
          have hm : P.proj (τ.sectionAt y) ∈ τ.baseSet := (τ.proj_sectionAt y).symm ▸ y.2
          rw [show invFun (y, h) = ⟨PushforwardTotal.mk (τ.sectionAt y) h, hm⟩ from rfl, hto,
            show (⟨τ.sectionAt y, hm⟩ : P.proj ⁻¹' τ.baseSet) = τ.equiv.symm (y, 1) from
              Subtype.ext rfl, τ.equiv.apply_symm_apply]; simp
        dSmooth_toFun := by
          let S := PushforwardTotal.proj (P := P) (α := α) ⁻¹' τ.baseSet
          rw [((isSubduction_quotient_mk (P.pushforwardSetoid α)).restrictPreimage S).dSmooth_iff,
            show toFun ∘ S.restrictPreimage (fun x : T × H ↦ PushforwardTotal.mk x.1 x.2) =
              fun x : {ph : T × H // P.proj ph.1 ∈ τ.baseSet} ↦
                ((τ.equiv ⟨x.1.1, x.2⟩).1, α (τ.equiv ⟨x.1.1, x.2⟩).2 * x.1.2) from
              funext fun ⟨⟨p, h⟩, hp⟩ ↦ hto p h hp]
          have hfst : DSmooth (fun x : {ph : T × H // P.proj ph.1 ∈ τ.baseSet} ↦
              (⟨x.1.1, x.2⟩ : P.proj ⁻¹' τ.baseSet)) :=
            (dSmooth_fst.comp dSmooth_subtype_val).subtype_mk _
          exact (dSmooth_fst.comp (τ.equiv.dSmooth.comp hfst)).prodMk
            ((hα.comp (dSmooth_snd.comp (τ.equiv.dSmooth.comp hfst))).mul
              (dSmooth_snd.comp dSmooth_subtype_val))
        dSmooth_invFun := (PushforwardTotal.dSmooth_mk.comp
          ((τ.dSmooth_sectionAt.comp dSmooth_fst).prodMk dSmooth_snd)).subtype_mk _ }
      proj_equiv := fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun ⟨p, h⟩ hp ↦
        (congrArg (fun z : τ.baseSet × H ↦ z.1.1) (hto p h hp)).trans (τ.proj_equiv ⟨p, hp⟩)) hq
      equiv_smul := fun ⟨q, hq⟩ h' hx ↦ Quotient.inductionOn q (fun ⟨p, h⟩ hp hx' ↦ by
        change toFun ⟨PushforwardTotal.mk p (h * h'), hx'⟩ =
          ((toFun ⟨PushforwardTotal.mk p h, hp⟩).1, (toFun ⟨PushforwardTotal.mk p h, hp⟩).2 * h')
        rw [hto p (h * h') hx', hto p h hp, mul_assoc]) hq hx }, hb⟩

/-- Evaluation of `(P.pushforward α hα).proj` on a class. -/
@[simp, grind =] theorem pushforward_proj_mk [DiffeologicalSpace H] [IsDiffeologicalGroup H]
    (P : PrincipalBundle G B T) (α : G →* H) (hα : DSmooth α) (p : T) (h : H) :
    (P.pushforward α hα).proj (PushforwardTotal.mk p h) = P.proj p := by rfl
end Pushforward

/-! #### Inner (conjugation) group bundle -/

section InnerGroup
/-- Conjugation orbit equivalence relation on `T × G` defining `c_G(P) = (T × G) / G`. -/
def innerGroupSetoid (_P : PrincipalBundle G B T) : Setoid (T × G) where
  r x y := ∃ k : G, MulOpposite.op k • x.1 = y.1 ∧ k⁻¹ * x.2 * k = y.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨k, h1, h2⟩ ↦ ⟨k⁻¹, by rw [← h1, op_inv_smul_op_smul], by rw [← h2]; group⟩
      trans := fun ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ ↦ ⟨k₁ * k₂,
        by rw [← h3, ← h1, smul_smul, ← MulOpposite.op_mul], by rw [← h4, ← h2]; group⟩ }
/-- Conjugation orbit characterization in `PrincipalBundle.innerGroupSetoid`. -/
@[simp] theorem innerGroupSetoid_r_iff (P : PrincipalBundle G B T) {x y : T × G} :
    P.innerGroupSetoid.r x y ↔
      ∃ k : G, MulOpposite.op k • x.1 = y.1 ∧ k⁻¹ * x.2 * k = y.2 := by rfl
/-- Total space `c_G(P) = (T × G) / G` of the inner (conjugation) group bundle. -/
abbrev InnerGroupTotal (P : PrincipalBundle G B T) : Type _ := Quotient P.innerGroupSetoid

namespace InnerGroupTotal
variable {P : PrincipalBundle G B T}
/-- Quotient constructor `[p, g]` for `InnerGroupTotal P`. -/
abbrev mk (p : T) (g : G) : InnerGroupTotal P := Quotient.mk P.innerGroupSetoid (p, g)
/-- The quotient map `(p, g) ↦ [p, g]` is diffeologically smooth. -/
@[fun_prop] theorem dSmooth_mk : DSmooth (fun x : T × G ↦ mk (P := P) x.1 x.2) :=
  (isSubduction_quotient_mk P.innerGroupSetoid).dSmooth
/-- Equality characterization in `InnerGroupTotal P`. -/
theorem mk_eq_mk_iff {p₁ p₂ : T} {g₁ g₂ : G} :
    mk (P := P) p₁ g₁ = mk p₂ g₂ ↔ ∃ k : G, MulOpposite.op k • p₁ = p₂ ∧ k⁻¹ * g₁ * k = g₂ :=
  Quotient.eq (r := P.innerGroupSetoid)
/-- Conjugation balancing identity `[op k • p, g] = [p, k * g * k⁻¹]`. -/
@[simp] theorem mk_smul (p : T) (k g : G) :
    mk (P := P) (MulOpposite.op k • p) g = mk p (k * g * k⁻¹) :=
  mk_eq_mk_iff.mpr ⟨k⁻¹, op_inv_smul_op_smul k p, by group⟩
/-- Bundle projection `InnerGroupTotal P → B`. -/
def proj : InnerGroupTotal P → B :=
  Quotient.lift (fun x : T × G ↦ P.proj x.1) fun _ _ ⟨_, h1, _⟩ ↦ by rw [← h1, P.proj_smul]
/-- Evaluation of `InnerGroupTotal.proj`. -/
@[simp, grind =] theorem proj_mk (p : T) (g : G) : proj (P := P) (mk p g) = P.proj p := by rfl
/-- Smoothness of `InnerGroupTotal.proj`. -/
@[fun_prop] theorem dSmooth_proj : DSmooth (proj (P := P)) :=
  (P.dSmooth_proj.comp dSmooth_fst).quotient_lift _
/-- Fiberwise identity section `b ↦ [p, 1]` of `InnerGroupTotal P`. -/
def one (b : B) : InnerGroupTotal P := mk (P := P) (P.surjective_proj b).choose 1
/-- Formula for `InnerGroupTotal.one` at `P.proj p`. -/
@[simp, grind =] theorem one_proj (p : T) : one (P := P) (P.proj p) = mk p 1 :=
  have h := (P.surjective_proj (P.proj p)).choose_spec
  mk_eq_mk_iff.mpr ⟨P.division h, P.smul_division h, by group⟩
/-- Projection of `InnerGroupTotal.one b` is `b`. -/
@[simp, grind =] theorem proj_one (b : B) : proj (P := P) (one b) = b := by
  obtain ⟨p, rfl⟩ := P.surjective_proj b; simp
/-- Smoothness of the fiberwise identity section `InnerGroupTotal.one`. -/
@[fun_prop] theorem dSmooth_one : DSmooth (one (P := P)) := by
  rw [P.isSubduction_proj.dSmooth_iff, show one (P := P) ∘ P.proj = fun p ↦ mk p 1 from
    funext one_proj]
  exact dSmooth_mk.comp (dSmooth_id.prodMk dSmooth_const)
/-- Fiberwise inversion `[p, g] ↦ [p, g⁻¹]` on `InnerGroupTotal P`. -/
def inv : InnerGroupTotal P → InnerGroupTotal P :=
  Quotient.lift (fun x : T × G ↦ mk (P := P) x.1 x.2⁻¹) fun _ _ ⟨k, h1, h2⟩ ↦
    mk_eq_mk_iff.mpr ⟨k, h1, by rw [← h2]; group⟩
/-- Formula for `InnerGroupTotal.inv` on a class. -/
@[simp, grind =] theorem inv_mk (p : T) (g : G) : inv (P := P) (mk p g) = mk p g⁻¹ := by rfl
/-- Projection of `InnerGroupTotal.inv x` is `x.proj`. -/
@[simp, grind =] theorem proj_inv (x : InnerGroupTotal P) : proj (P := P) (inv x) = proj x :=
  Quotient.inductionOn x fun _ ↦ rfl
/-- Smoothness of fiberwise inversion `InnerGroupTotal.inv`. -/
@[fun_prop] theorem dSmooth_inv : DSmooth (inv (P := P)) :=
  (dSmooth_mk.comp (dSmooth_fst.prodMk dSmooth_snd.inv)).quotient_lift _
/-- Fiberwise multiplication on `InnerGroupTotal P`: `[p, g₁] · [p, g₂] = [p, g₁ * g₂]`. -/
def mul : InnerGroupTotal P → InnerGroupTotal P → InnerGroupTotal P := by
  classical
  refine Quotient.lift₂
    (fun x y : T × G ↦ if h : P.proj x.1 = P.proj y.1 then
        mk (P := P) x.1 (x.2 * (P.division h * y.2 * (P.division h)⁻¹)) else mk x.1 x.2)
    (fun x₁ y₁ x₂ y₂ ⟨k₁, hx1, hx2⟩ ⟨k₂, hy1, hy2⟩ ↦ ?_)
  have hiff : P.proj x₁.1 = P.proj y₁.1 ↔ P.proj x₂.1 = P.proj y₂.1 := by
    rw [← hx1, ← hy1, P.proj_smul, P.proj_smul]
  by_cases h₁ : P.proj x₁.1 = P.proj y₁.1
  · have h₂ := hiff.mp h₁; simp only [h₁, h₂, ↓reduceDIte]
    exact mk_eq_mk_iff.mpr ⟨k₁, hx1, by rw [← hx2, ← hy2, P.division_conj_eq hx1 hy1 h₁ h₂]; group⟩
  · simp only [h₁, mt hiff.mpr h₁, ↓reduceDIte]; exact mk_eq_mk_iff.mpr ⟨k₁, hx1, hx2⟩
/-- Fiberwise multiplication formula `[p, g₁] · [p, g₂] = [p, g₁ * g₂]`. -/
@[simp, grind =] theorem mul_mk (p : T) (g₁ g₂ : G) :
    mul (P := P) (mk p g₁) (mk p g₂) = mk p (g₁ * g₂) := by
  classical
  change (if h : P.proj p = P.proj p then
    mk (P := P) p (g₁ * (P.division h * g₂ * (P.division h)⁻¹)) else mk p g₁) = _; simp
/-- Projection of `InnerGroupTotal.mul x y` equals `x.proj`. -/
@[simp, grind =] theorem proj_mul (x y : InnerGroupTotal P) : proj (P := P) (mul x y) = proj x :=
  Quotient.inductionOn₂ x y fun ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ↦ by
    classical
    change proj (P := P) (if h : P.proj p₁ = P.proj p₂ then
      mk p₁ (g₁ * (P.division h * g₂ * (P.division h)⁻¹)) else mk p₁ g₁) = P.proj p₁
    split_ifs <;> rfl
/-- Left identity law for `InnerGroupTotal.mul`. -/
@[simp, grind =] theorem one_mul (x : InnerGroupTotal P) : mul (P := P) (one (proj x)) x = x :=
  Quotient.inductionOn x fun ⟨_, _⟩ ↦ by simp
/-- Right identity law for `InnerGroupTotal.mul`. -/
@[simp, grind =] theorem mul_one (x : InnerGroupTotal P) : mul (P := P) x (one (proj x)) = x :=
  Quotient.inductionOn x fun ⟨_, _⟩ ↦ by simp
/-- Left inverse law for `InnerGroupTotal.mul`. -/
@[simp, grind =] theorem inv_mul_cancel (x : InnerGroupTotal P) :
    mul (P := P) (inv x) x = one (proj x) :=
  Quotient.inductionOn x fun ⟨_, _⟩ ↦ by simp
/-- Right inverse law for `InnerGroupTotal.mul`. -/
@[simp, grind =] theorem mul_inv_cancel (x : InnerGroupTotal P) :
    mul (P := P) x (inv x) = one (proj x) :=
  Quotient.inductionOn x fun ⟨_, _⟩ ↦ by simp
/-- Associativity of fiberwise multiplication `InnerGroupTotal.mul` on a common fiber. -/
theorem mul_assoc {x y z : InnerGroupTotal P} (hxy : proj x = proj y) (hyz : proj y = proj z) :
    mul (P := P) (mul x y) z = mul x (mul y z) :=
  Quotient.inductionOn₃ x y z (fun ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨p₃, g₃⟩ h₁₂ h₂₃ ↦ by
    have h2 : mk (P := P) p₂ g₂ = mk p₁ (P.division h₁₂ * g₂ * (P.division h₁₂)⁻¹) := by
      rw [← mk_smul, P.smul_division h₁₂]
    have h3 : mk (P := P) p₃ g₃ =
        mk p₁ (P.division (h₁₂.trans h₂₃) * g₃ * (P.division (h₁₂.trans h₂₃))⁻¹) := by
      rw [← mk_smul, P.smul_division (h₁₂.trans h₂₃)]
    change mul (mul (mk p₁ g₁) (mk p₂ g₂)) (mk p₃ g₃) =
      mul (mk p₁ g₁) (mul (mk p₂ g₂) (mk p₃ g₃))
    rw [h2, h3]; simp [_root_.mul_assoc]) hxy hyz
/-- Smoothness of fiberwise multiplication on the fiber product of `InnerGroupTotal P`. -/
@[fun_prop] theorem dSmooth_mul :
    DSmooth (fun q : {xy : InnerGroupTotal P × InnerGroupTotal P // proj xy.1 = proj xy.2} ↦
      mul (P := P) q.1.1 q.1.2) :=
  dSmooth_quotient_fiberProd (R := fun x y ↦ proj (P := P) x = proj y) mul
    (fun x y h ↦ (x.1, x.2 * (P.division h * y.2 * (P.division h)⁻¹)))
    (fun x y h ↦ by
      classical
      change mk (P := P) x.1 _ = (if h' : P.proj x.1 = P.proj y.1 then
        mk x.1 (x.2 * (P.division h' * y.2 * (P.division h')⁻¹)) else mk x.1 x.2)
      simp only [show P.proj x.1 = P.proj y.1 from h, ↓reduceDIte])
    (fun {m} a b ha hb h ↦ by
      have ha' := isPlot_prod_iff.mp ha; have hb' := isPlot_prod_iff.mp hb
      have hdiv : IsPlot (fun y ↦ P.division (h y)) := P.dSmooth_division m
        (fun y ↦ ⟨((a y).1, (b y).1), h y⟩)
        (isPlot_subtype_iff.mpr (isPlot_prod_iff.mpr ⟨ha'.1, hb'.1⟩))
      have h2 := Diffeology.dSmooth_mul m (fun y ↦ (P.division (h y) * (b y).2,
        (P.division (h y))⁻¹)) (isPlot_prod_iff.mpr ⟨Diffeology.dSmooth_mul m
          (fun y ↦ (P.division (h y), (b y).2))
          (isPlot_prod_iff.mpr ⟨hdiv, hb'.2⟩), Diffeology.dSmooth_inv m _ hdiv⟩)
      exact isPlot_prod_iff.mpr ⟨ha'.1, Diffeology.dSmooth_mul m
        (fun y ↦ ((a y).2, _)) (isPlot_prod_iff.mpr ⟨ha'.2, h2⟩)⟩)
/-- Fiberwise action of `InnerGroupTotal P` on `AssociatedTotal P F`:
`[p, g] · [p, v] = [p, g • v]`. -/
def act {F : Type*} [MulAction G F] :
    InnerGroupTotal P → AssociatedTotal P F → AssociatedTotal P F := by
  classical
  refine Quotient.lift₂
    (fun (x : T × G) (a : T × F) ↦ if h : P.proj x.1 = P.proj a.1 then
        AssociatedTotal.mk (P := P) x.1 (x.2 • (P.division h • a.2))
      else AssociatedTotal.mk a.1 a.2)
    (fun x₁ a₁ x₂ a₂ ⟨k₁, hx1, hx2⟩ ⟨k₂, ha1, ha2⟩ ↦ ?_)
  have hiff : P.proj x₁.1 = P.proj a₁.1 ↔ P.proj x₂.1 = P.proj a₂.1 := by
    rw [← hx1, ← ha1, P.proj_smul, P.proj_smul]
  by_cases h₁ : P.proj x₁.1 = P.proj a₁.1
  · have h₂ := hiff.mp h₁; simp only [h₁, h₂, ↓reduceDIte]
    exact AssociatedTotal.mk_eq_mk_iff.mpr ⟨k₁, hx1,
      by rw [← hx2, ← ha2, P.division_conj_eq hx1 ha1 h₁ h₂]; simp [mul_smul]⟩
  · simp only [h₁, mt hiff.mpr h₁, ↓reduceDIte]
    exact AssociatedTotal.mk_eq_mk_iff.mpr ⟨k₂, ha1, ha2⟩
/-- Evaluation formula `[p, g] · [p, v] = [p, g • v]` for the inner group bundle action. -/
@[simp, grind =] theorem act_mk {F : Type*} [MulAction G F] (p : T) (g : G) (v : F) :
    act (P := P) (mk p g) (AssociatedTotal.mk p v) = AssociatedTotal.mk p (g • v) := by
  classical
  change (if h : P.proj p = P.proj p then
    AssociatedTotal.mk (P := P) p (g • (P.division h • v)) else AssociatedTotal.mk p v) = _; simp
/-- The inner group bundle action preserves base fibers. -/
@[simp, grind =] theorem proj_act {F : Type*} [MulAction G F]
    (x : InnerGroupTotal P) (a : AssociatedTotal P F) :
    AssociatedTotal.proj (act (P := P) x a) = AssociatedTotal.proj a :=
  Quotient.inductionOn₂ x a fun ⟨p₁, g⟩ ⟨p₂, v⟩ ↦ by
    classical
    change AssociatedTotal.proj (if h : P.proj p₁ = P.proj p₂ then
      AssociatedTotal.mk (P := P) p₁ (g • (P.division h • v)) else AssociatedTotal.mk p₂ v) = _
    split_ifs with h
    · simpa using h
    · rfl
/-- Identity law `[p, 1] · a = a` for the inner group bundle action. -/
@[simp, grind =] theorem one_act {F : Type*} [MulAction G F] (a : AssociatedTotal P F) :
    act (P := P) (one (AssociatedTotal.proj a)) a = a :=
  Quotient.inductionOn a fun ⟨_, _⟩ ↦ by simp
/-- Associativity `(x · y) · a = x · (y · a)` on a common fiber. -/
theorem mul_act {F : Type*} [MulAction G F] {x y : InnerGroupTotal P} {a : AssociatedTotal P F}
    (hxy : proj x = proj y) (hya : proj y = AssociatedTotal.proj a) :
    act (P := P) (mul x y) a = act x (act y a) :=
  Quotient.inductionOn₃ x y a (fun ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨p₃, v⟩ h₁₂ h₂₃ ↦ by
    have h2 : mk (P := P) p₂ g₂ = mk p₁ (P.division h₁₂ * g₂ * (P.division h₁₂)⁻¹) := by
      rw [← mk_smul, P.smul_division h₁₂]
    have h3 : AssociatedTotal.mk (P := P) p₃ v =
        AssociatedTotal.mk p₁ (P.division (h₁₂.trans h₂₃) • v) := by
      rw [← AssociatedTotal.mk_smul, P.smul_division (h₁₂.trans h₂₃)]
    change act (mul (mk p₁ g₁) (mk p₂ g₂)) (AssociatedTotal.mk p₃ v) =
      act (mk p₁ g₁) (act (mk p₂ g₂) (AssociatedTotal.mk p₃ v))
    rw [h2, h3]; simp [mul_smul]) hxy hya
/-- Smoothness of the fiberwise action of `InnerGroupTotal P` on `AssociatedTotal P F`. -/
@[fun_prop] theorem dSmooth_act {F : Type*} [DiffeologicalSpace F] [MulAction G F]
    [DSmoothSMul G F] :
    DSmooth (fun q : {xa : InnerGroupTotal P × AssociatedTotal P F //
        proj xa.1 = AssociatedTotal.proj xa.2} ↦ act (P := P) q.1.1 q.1.2) :=
  dSmooth_quotient_fiberProd (R := fun x a ↦ proj (P := P) x = AssociatedTotal.proj a) act
    (fun x a h ↦ (x.1, x.2 • (P.division h • a.2)))
    (fun x a h ↦ by
      classical
      change AssociatedTotal.mk (P := P) x.1 _ = (if h' : P.proj x.1 = P.proj a.1 then
        AssociatedTotal.mk x.1 (x.2 • (P.division h' • a.2)) else AssociatedTotal.mk a.1 a.2)
      simp only [show P.proj x.1 = P.proj a.1 from h, ↓reduceDIte])
    (fun {m} a b ha hb h ↦ by
      have ha' := isPlot_prod_iff.mp ha; have hb' := isPlot_prod_iff.mp hb
      have hdiv : IsPlot (fun y ↦ P.division (h y)) := P.dSmooth_division m
        (fun y ↦ ⟨((a y).1, (b y).1), h y⟩)
        (isPlot_subtype_iff.mpr (isPlot_prod_iff.mpr ⟨ha'.1, hb'.1⟩))
      exact isPlot_prod_iff.mpr ⟨ha'.1,
        Diffeology.dSmooth_smul m (fun y ↦ ((a y).2, P.division (h y) • (b y).2))
          (isPlot_prod_iff.mpr ⟨ha'.2, Diffeology.dSmooth_smul m
            (fun y ↦ (P.division (h y), (b y).2)) (isPlot_prod_iff.mpr ⟨hdiv, hb'.2⟩)⟩)⟩)
end InnerGroupTotal
end InnerGroup

/-! #### Atiyah (gauge) groupoid -/

section Atiyah
/-- Diagonal right `G`-orbit equivalence relation on `T × T` defining `At(P) = (T × T) / G`. -/
def atiyahSetoid (_P : PrincipalBundle G B T) : Setoid (T × T) where
  r x y := ∃ g : G, MulOpposite.op g • x.1 = y.1 ∧ MulOpposite.op g • x.2 = y.2
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨g, h1, h2⟩ ↦
        ⟨g⁻¹, by rw [← h1, op_inv_smul_op_smul], by rw [← h2, op_inv_smul_op_smul]⟩
      trans := fun ⟨g₁, h1, h2⟩ ⟨g₂, h3, h4⟩ ↦ ⟨g₁ * g₂,
        by rw [← h3, ← h1, smul_smul, ← MulOpposite.op_mul],
        by rw [← h4, ← h2, smul_smul, ← MulOpposite.op_mul]⟩ }
/-- Characterization of the diagonal orbit relation in `PrincipalBundle.atiyahSetoid`. -/
@[simp] theorem atiyahSetoid_r_iff (P : PrincipalBundle G B T) {x y : T × T} :
    P.atiyahSetoid.r x y ↔
      ∃ g : G, MulOpposite.op g • x.1 = y.1 ∧ MulOpposite.op g • x.2 = y.2 := by rfl
/-- Arrow space `At(P) = (T × T) / G` of the Atiyah (gauge) groupoid of `P`. -/
abbrev AtiyahTotal (P : PrincipalBundle G B T) : Type _ := Quotient P.atiyahSetoid

namespace AtiyahTotal
variable {P : PrincipalBundle G B T}
/-- Quotient constructor `[p, q]` for an arrow in `AtiyahTotal P`. -/
abbrev mk (p q : T) : AtiyahTotal P := Quotient.mk P.atiyahSetoid (p, q)
/-- The quotient map `(p, q) ↦ [p, q]` is diffeologically smooth. -/
@[fun_prop] theorem dSmooth_mk : DSmooth (fun x : T × T ↦ mk (P := P) x.1 x.2) :=
  (isSubduction_quotient_mk P.atiyahSetoid).dSmooth
/-- Equality characterization in `AtiyahTotal P`. -/
theorem mk_eq_mk_iff {p₁ q₁ p₂ q₂ : T} :
    mk (P := P) p₁ q₁ = mk p₂ q₂ ↔
      ∃ g : G, MulOpposite.op g • p₁ = p₂ ∧ MulOpposite.op g • q₁ = q₂ :=
  Quotient.eq (r := P.atiyahSetoid)
/-- Diagonal `G`-invariance `[op g • p, op g • q] = [p, q]`. -/
@[simp] theorem mk_smul (p q : T) (g : G) :
    mk (P := P) (MulOpposite.op g • p) (MulOpposite.op g • q) = mk p q :=
  mk_eq_mk_iff.mpr ⟨g⁻¹, op_inv_smul_op_smul g p, op_inv_smul_op_smul g q⟩
/-- Source map `src [p, q] = P.proj q`. -/
def src : AtiyahTotal P → B :=
  Quotient.lift (fun x : T × T ↦ P.proj x.2) fun _ _ ⟨_, _, h2⟩ ↦ by rw [← h2, P.proj_smul]
/-- Target map `tgt [p, q] = P.proj p`. -/
def tgt : AtiyahTotal P → B :=
  Quotient.lift (fun x : T × T ↦ P.proj x.1) fun _ _ ⟨_, h1, _⟩ ↦ by rw [← h1, P.proj_smul]
/-- Evaluation of `AtiyahTotal.src`. -/
@[simp, grind =] theorem src_mk (p q : T) : src (P := P) (mk p q) = P.proj q := by rfl
/-- Evaluation of `AtiyahTotal.tgt`. -/
@[simp, grind =] theorem tgt_mk (p q : T) : tgt (P := P) (mk p q) = P.proj p := by rfl
/-- Smoothness of `AtiyahTotal.src`. -/
@[fun_prop] theorem dSmooth_src : DSmooth (src (P := P)) :=
  (P.dSmooth_proj.comp dSmooth_snd).quotient_lift _
/-- Smoothness of `AtiyahTotal.tgt`. -/
@[fun_prop] theorem dSmooth_tgt : DSmooth (tgt (P := P)) :=
  (P.dSmooth_proj.comp dSmooth_fst).quotient_lift _
/-- Unit map `unit b = [p, p]` for any `p` with `P.proj p = b`. -/
def unit (b : B) : AtiyahTotal P :=
  mk (P := P) (P.surjective_proj b).choose (P.surjective_proj b).choose
/-- Formula for `AtiyahTotal.unit` at `P.proj p`. -/
@[simp, grind =] theorem unit_proj (p : T) : unit (P := P) (P.proj p) = mk p p :=
  have h := (P.surjective_proj (P.proj p)).choose_spec
  mk_eq_mk_iff.mpr ⟨P.division h, P.smul_division h, P.smul_division h⟩
/-- Smoothness of `AtiyahTotal.unit`. -/
@[fun_prop] theorem dSmooth_unit : DSmooth (unit (P := P)) := by
  rw [P.isSubduction_proj.dSmooth_iff, show unit (P := P) ∘ P.proj = fun p ↦ mk p p from
    funext unit_proj]
  exact dSmooth_mk.comp (dSmooth_id.prodMk dSmooth_id)
/-- Inversion `inv [p, q] = [q, p]`. -/
def inv : AtiyahTotal P → AtiyahTotal P :=
  Quotient.lift (fun x : T × T ↦ mk (P := P) x.2 x.1) fun _ _ ⟨g, h1, h2⟩ ↦
    mk_eq_mk_iff.mpr ⟨g, h2, h1⟩
/-- Evaluation of `AtiyahTotal.inv`. -/
@[simp, grind =] theorem inv_mk (p q : T) : inv (P := P) (mk p q) = mk q p := by rfl
/-- Smoothness of `AtiyahTotal.inv`. -/
@[fun_prop] theorem dSmooth_inv : DSmooth (inv (P := P)) :=
  (dSmooth_mk.comp (dSmooth_snd.prodMk dSmooth_fst)).quotient_lift _
/-- Partial multiplication on `AtiyahTotal P`: `[p, q] · [q, r] = [p, r]`. -/
def mul : AtiyahTotal P → AtiyahTotal P → AtiyahTotal P := by
  classical
  refine Quotient.lift₂
    (fun x y : T × T ↦ if h : P.proj y.1 = P.proj x.2 then
        mk (P := P) x.1 (MulOpposite.op (P.division h) • y.2) else mk x.1 x.2)
    (fun x₁ y₁ x₂ y₂ ⟨k₁, hx1, hx2⟩ ⟨k₂, hy1, hy2⟩ ↦ ?_)
  have hiff : P.proj y₁.1 = P.proj x₁.2 ↔ P.proj y₂.1 = P.proj x₂.2 := by
    rw [← hx2, ← hy1, P.proj_smul, P.proj_smul]
  by_cases h₁ : P.proj y₁.1 = P.proj x₁.2
  · have h₂ := hiff.mp h₁; simp only [h₁, h₂, ↓reduceDIte]
    refine mk_eq_mk_iff.mpr ⟨k₁, hx1, ?_⟩
    rw [← hy2, P.division_conj_eq hy1 hx2 h₁ h₂, MulOpposite.op_mul, MulOpposite.op_mul,
      mul_smul, mul_smul, op_inv_smul_op_smul]
  · simp only [h₁, mt hiff.mpr h₁, ↓reduceDIte]; exact mk_eq_mk_iff.mpr ⟨k₁, hx1, hx2⟩
/-- Evaluation of `AtiyahTotal.mul` on matching representatives `[p, q] · [q, r] = [p, r]`. -/
@[simp, grind =] theorem mul_mk (p q r : T) : mul (P := P) (mk p q) (mk q r) = mk p r := by
  classical
  change (if h : P.proj q = P.proj q then
    mk (P := P) p (MulOpposite.op (P.division h) • r) else mk p q) = _; simp
/-- Smoothness of `AtiyahTotal.mul` on composable pairs `{q // src q.1 = tgt q.2}`. -/
@[fun_prop] theorem dSmooth_mul :
    DSmooth (fun q : {xy : AtiyahTotal P × AtiyahTotal P // src xy.1 = tgt xy.2} ↦
      mul (P := P) q.1.1 q.1.2) :=
  dSmooth_quotient_fiberProd (R := fun x y ↦ src (P := P) x = tgt y) mul
    (fun x y h ↦ (x.1, MulOpposite.op (P.division h.symm) • y.2))
    (fun x y h ↦ by
      classical
      change AtiyahTotal.mk (P := P) x.1 _ = (if h' : P.proj y.1 = P.proj x.2 then
        AtiyahTotal.mk x.1 (MulOpposite.op (P.division h') • y.2) else AtiyahTotal.mk x.1 x.2)
      simp only [show P.proj y.1 = P.proj x.2 from h.symm, ↓reduceDIte])
    (fun {m} a b ha hb h ↦ by
      have ha' := isPlot_prod_iff.mp ha; have hb' := isPlot_prod_iff.mp hb
      exact isPlot_prod_iff.mpr ⟨ha'.1,
        P.dSmooth_smul m (fun y ↦ ((b y).2, P.division (h y).symm)) (isPlot_prod_iff.mpr
          ⟨hb'.2, P.dSmooth_division m (fun y ↦ ⟨((b y).1, (a y).2), (h y).symm⟩)
            (isPlot_subtype_iff.mpr (isPlot_prod_iff.mpr ⟨hb'.1, ha'.2⟩))⟩)⟩)
end AtiyahTotal

private lemma atiyah_align (P : PrincipalBundle G B T) {q q' r : T} (h : P.proj q' = P.proj q) :
    AtiyahTotal.mk (P := P) q' r = AtiyahTotal.mk q (MulOpposite.op (P.division h) • r) := by
  rw [← AtiyahTotal.mk_smul q' r (P.division h), P.smul_division h]
/-- The Atiyah (gauge) diffeological groupoid `At(P) = (T × T) / G ⇉ B`. -/
def atiyahGroupoid (P : PrincipalBundle G B T) : DiffeologicalGroupoid B (AtiyahTotal P) where
  src := AtiyahTotal.src; tgt := AtiyahTotal.tgt; unit := AtiyahTotal.unit
  inv := AtiyahTotal.inv; mul := AtiyahTotal.mul
  src_unit b := by obtain ⟨p, rfl⟩ := P.surjective_proj b; simp
  tgt_unit b := by obtain ⟨p, rfl⟩ := P.surjective_proj b; simp
  src_mul {x y} hxy := Quotient.inductionOn₂ x y (fun ⟨p, q⟩ ⟨q', r⟩ h ↦ by
    change AtiyahTotal.src (AtiyahTotal.mul (AtiyahTotal.mk p q) (AtiyahTotal.mk q' r)) = _
    rw [atiyah_align P h.symm, AtiyahTotal.mul_mk]; simp) hxy
  tgt_mul {x y} hxy := Quotient.inductionOn₂ x y (fun ⟨p, q⟩ ⟨q', r⟩ h ↦ by
    change AtiyahTotal.tgt (AtiyahTotal.mul (AtiyahTotal.mk p q) (AtiyahTotal.mk q' r)) = _
    rw [atiyah_align P h.symm, AtiyahTotal.mul_mk]; rfl) hxy
  mul_unit_right x := Quotient.inductionOn x fun ⟨_, _⟩ ↦ by simp
  mul_unit_left x := Quotient.inductionOn x fun ⟨_, _⟩ ↦ by simp
  mul_assoc {x y z} hxy hyz := Quotient.inductionOn₃ x y z (fun ⟨p, q⟩ ⟨q', r⟩ ⟨r', s⟩ h₁ h₂ ↦ by
    have h₂' : P.proj r' = P.proj (MulOpposite.op (P.division h₁.symm) • r) := by
      simpa using h₂.symm
    change AtiyahTotal.mul (AtiyahTotal.mul (AtiyahTotal.mk p q) (AtiyahTotal.mk q' r))
        (AtiyahTotal.mk r' s) = AtiyahTotal.mul (AtiyahTotal.mk p q)
        (AtiyahTotal.mul (AtiyahTotal.mk q' r) (AtiyahTotal.mk r' s))
    rw [atiyah_align P h₁.symm, atiyah_align P h₂']; simp) hxy hyz
  src_inv x := Quotient.inductionOn x fun _ ↦ rfl; tgt_inv x := Quotient.inductionOn x fun _ ↦ rfl
  mul_inv_right x := Quotient.inductionOn x fun ⟨_, _⟩ ↦ by simp
  mul_inv_left x := Quotient.inductionOn x fun ⟨_, _⟩ ↦ by simp
  dSmooth_src := AtiyahTotal.dSmooth_src; dSmooth_tgt := AtiyahTotal.dSmooth_tgt
  dSmooth_unit := AtiyahTotal.dSmooth_unit; dSmooth_inv := AtiyahTotal.dSmooth_inv
  dSmooth_mul := AtiyahTotal.dSmooth_mul
/-- Source formula for `P.atiyahGroupoid`. -/
@[simp, grind =] theorem atiyahGroupoid_src_mk (P : PrincipalBundle G B T) (p q : T) :
    P.atiyahGroupoid.src (AtiyahTotal.mk p q) = P.proj q := by rfl
/-- Target formula for `P.atiyahGroupoid`. -/
@[simp, grind =] theorem atiyahGroupoid_tgt_mk (P : PrincipalBundle G B T) (p q : T) :
    P.atiyahGroupoid.tgt (AtiyahTotal.mk p q) = P.proj p := by rfl
/-- Unit formula for `P.atiyahGroupoid`. -/
@[simp, grind =] theorem atiyahGroupoid_unit_proj (P : PrincipalBundle G B T) (p : T) :
    P.atiyahGroupoid.unit (P.proj p) = AtiyahTotal.mk p p := AtiyahTotal.unit_proj p
/-- Inversion formula for `P.atiyahGroupoid`. -/
@[simp, grind =] theorem atiyahGroupoid_inv_mk (P : PrincipalBundle G B T) (p q : T) :
    P.atiyahGroupoid.inv (AtiyahTotal.mk p q) = AtiyahTotal.mk q p := by rfl
/-- Multiplication formula for `P.atiyahGroupoid`. -/
@[simp, grind =] theorem atiyahGroupoid_mul_mk (P : PrincipalBundle G B T) (p q r : T) :
    P.atiyahGroupoid.mul (AtiyahTotal.mk p q) (AtiyahTotal.mk q r) = AtiyahTotal.mk p r :=
  AtiyahTotal.mul_mk p q r
end Atiyah
end Associated
end PrincipalBundle

/-! ### 5. Diffeological 1-cocycles -/

/-- A diffeologically smooth `G`-valued Čech 1-cocycle relative to a `D`-open cover `U` of `B`. -/
structure DSmoothGroupCocycle (G : Type*) [Group G] [DiffeologicalSpace G]
    {B ι : Type*} [DiffeologicalSpace B] (U : ι → Set B) where
  /-- Each cover set `U i` is open in the `D`-topology of `B`. -/
  isOpen : ∀ i, IsOpen[dTopology] (U i)
  /-- The family `U` covers the base space `B`. -/
  cover : ⋃ i, U i = Set.univ
  /-- Transition functions `val i j : B → G` on pairwise overlaps `U i ∩ U j`. -/
  val : ι → ι → B → G
  /-- Smoothness of each transition function restricted to `U i ∩ U j`. -/
  dSmooth_val : ∀ i j, DSmooth ((U i ∩ U j).domRestrict (val i j))
  /-- Cocycle identity `val j k b * val i j b = val i k b` on triple overlaps. -/
  cocycle : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → val j k b * val i j b = val i k b

namespace DSmoothGroupCocycle
variable {G B ι : Type*} [Group G] [DiffeologicalSpace G] [DiffeologicalSpace B] {U : ι → Set B}
/-- Diagonal values of a smooth 1-cocycle equal `1` on `U i`. -/
@[simp, grind =] theorem val_self (c : DSmoothGroupCocycle G U) (i : ι) {b : B} (hb : b ∈ U i) :
    c.val i i b = 1 := by
  simpa using mul_left_cancel ((c.cocycle i i i b ⟨⟨hb, hb⟩, hb⟩).trans (mul_one _).symm)
/-- Antisymmetry of a smooth 1-cocycle: `val j i b = (val i j b)⁻¹` on `U i ∩ U j`. -/
theorem val_symm (c : DSmoothGroupCocycle G U) (i j : ι) {b : B} (hb : b ∈ U i ∩ U j) :
    c.val j i b = (c.val i j b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa [c.val_self i hb.1] using c.cocycle i j i b ⟨hb, hb.1⟩)
/-- Two smooth 1-cocycles on `U` are cohomologous if they differ by a smooth 0-cochain. -/
def IsCohomologous (c₁ c₂ : DSmoothGroupCocycle G U) : Prop :=
  ∃ h : ι → B → G, (∀ i, DSmooth ((U i).domRestrict (h i))) ∧
    ∀ i j b, b ∈ U i ∩ U j → c₂.val i j b = h j b * c₁.val i j b * (h i b)⁻¹
/-- Unapplied definition of `DSmoothGroupCocycle.IsCohomologous`. -/
theorem isCohomologous_def (c₁ c₂ : DSmoothGroupCocycle G U) : IsCohomologous c₁ c₂ =
    ∃ h : ι → B → G, (∀ i, DSmooth ((U i).domRestrict (h i))) ∧
      ∀ i j b, b ∈ U i ∩ U j → c₂.val i j b = h j b * c₁.val i j b * (h i b)⁻¹ := by rfl
/-- Characterization of `DSmoothGroupCocycle.IsCohomologous`. -/
theorem isCohomologous_iff (c₁ c₂ : DSmoothGroupCocycle G U) : IsCohomologous c₁ c₂ ↔
    ∃ h : ι → B → G, (∀ i, DSmooth ((U i).domRestrict (h i))) ∧
      ∀ i j b, b ∈ U i ∩ U j → c₂.val i j b = h j b * c₁.val i j b * (h i b)⁻¹ := by rfl
/-- Reflexivity of cocycle cohomology. -/
@[refl] theorem IsCohomologous.refl (c : DSmoothGroupCocycle G U) : IsCohomologous c c :=
  ⟨fun _ _ ↦ 1, fun _ ↦ dSmooth_const, fun _ _ _ _ ↦ by simp⟩
/-- Symmetry of cocycle cohomology when `G` is a diffeological group. -/
@[symm] theorem IsCohomologous.symm [IsDiffeologicalGroup G] {c₁ c₂ : DSmoothGroupCocycle G U}
    (hc : IsCohomologous c₁ c₂) : IsCohomologous c₂ c₁ :=
  have ⟨h, hs, hr⟩ := hc
  ⟨fun i b ↦ (h i b)⁻¹, fun i ↦ (hs i).inv, fun i j b hb ↦ by rw [hr i j b hb]; group⟩
/-- Transitivity of cocycle cohomology when `G` is a diffeological group. -/
@[trans] theorem IsCohomologous.trans [IsDiffeologicalGroup G] {c₁ c₂ c₃ : DSmoothGroupCocycle G U}
    (h₁₂ : IsCohomologous c₁ c₂) (h₂₃ : IsCohomologous c₂ c₃) : IsCohomologous c₁ c₃ :=
  have ⟨h₁, hs₁, hr₁⟩ := h₁₂; have ⟨h₂, hs₂, hr₂⟩ := h₂₃
  ⟨fun i b ↦ h₂ i b * h₁ i b, fun i ↦ (hs₂ i).mul (hs₁ i),
    fun i j b hb ↦ by rw [hr₂ i j b hb, hr₁ i j b hb]; group⟩
end DSmoothGroupCocycle

namespace PrincipalBundle
section Cocycle
variable {G B T ι : Type*} [Group G] [DiffeologicalSpace G] [IsDiffeologicalGroup G]
  [DiffeologicalSpace B] [DiffeologicalSpace T] [MulAction Gᵐᵒᵖ T]

/-- Extract a diffeologically smooth 1-cocycle from a covering family of local trivializations. -/
@[expose]
def cocycleOfTriv (P : PrincipalBundle G B T) (τ : ι → PrincipalLocalTriv G B T P.proj)
    (hcover : ⋃ i, (τ i).baseSet = Set.univ) : DSmoothGroupCocycle G (fun i ↦ (τ i).baseSet) where
  isOpen i := (τ i).isOpen_baseSet; cover := hcover
  val i j b := by
    classical
    exact if h : b ∈ (τ i).baseSet ∩ (τ j).baseSet then
      ((τ j).equiv ⟨(τ i).sectionAt ⟨b, h.1⟩, (τ i).sectionAt_mem_preimage (τ j) h.1 h.2⟩).2 else 1
  dSmooth_val i j := by
    classical
    rw [show ((τ i).baseSet ∩ (τ j).baseSet).domRestrict _ =
        fun x : ↑((τ i).baseSet ∩ (τ j).baseSet) ↦ ((τ j).equiv
          ⟨(τ i).sectionAt ⟨x.1, x.2.1⟩, (τ i).sectionAt_mem_preimage (τ j) x.2.1 x.2.2⟩).2 from
      funext fun x ↦ by simp [Set.domRestrict, x.2]]
    exact dSmooth_snd.comp ((τ j).equiv.dSmooth.comp
      (((τ i).dSmooth_sectionAt.comp (dSmooth_subtype_val.subtype_mk _)).subtype_mk _))
  cocycle i j k b hb := by
    classical
    simp only [hb.1, show b ∈ (τ j).baseSet ∩ (τ k).baseSet from ⟨hb.1.2, hb.2⟩,
      show b ∈ (τ i).baseSet ∩ (τ k).baseSet from ⟨hb.1.1, hb.2⟩, ↓reduceDIte]
    have hrel : ∀ (a c : ι) (ha : b ∈ (τ a).baseSet) (hc : b ∈ (τ c).baseSet),
        MulOpposite.op ((τ c).equiv
          ⟨(τ a).sectionAt ⟨b, ha⟩, (τ a).sectionAt_mem_preimage (τ c) ha hc⟩).2 •
          (τ c).sectionAt ⟨b, hc⟩ = (τ a).sectionAt ⟨b, ha⟩ := fun a c ha hc ↦ by
      let x : P.proj ⁻¹' (τ c).baseSet :=
        ⟨(τ a).sectionAt ⟨b, ha⟩, (τ a).sectionAt_mem_preimage (τ c) ha hc⟩
      have h1 := (τ c).equiv_symm_smul P.proj_smul (⟨b, hc⟩, (1 : G)) ((τ c).equiv x).2
      rw [one_mul, show (⟨b, hc⟩, ((τ c).equiv x).2) = (τ c).equiv x from
        Prod.ext (Subtype.ext (by rw [(τ c).proj_equiv, (τ a).proj_sectionAt])).symm rfl,
        (τ c).equiv.symm_apply_apply] at h1; exact h1.symm
    exact (P.smul_eq_smul_iff ((τ k).sectionAt ⟨b, hb.2⟩) _ _).mp
      (by rw [MulOpposite.op_mul, mul_smul, hrel j k hb.1.2 hb.2, hrel i j hb.1.1 hb.1.2,
        hrel i k hb.1.1 hb.2])

/-- Evaluation formula for `PrincipalBundle.cocycleOfTriv` on a pairwise overlap. -/
theorem cocycleOfTriv_val_of_mem (P : PrincipalBundle G B T)
    (τ : ι → PrincipalLocalTriv G B T P.proj) (hcover : ⋃ i, (τ i).baseSet = Set.univ)
    (i j : ι) {b : B} (hb : b ∈ (τ i).baseSet ∩ (τ j).baseSet) :
    (P.cocycleOfTriv τ hcover).val i j b = ((τ j).equiv
        ⟨(τ i).sectionAt ⟨b, hb.1⟩, (τ i).sectionAt_mem_preimage (τ j) hb.1 hb.2⟩).2 := by
  classical
  change (if h : b ∈ (τ i).baseSet ∩ (τ j).baseSet then ((τ j).equiv
    ⟨(τ i).sectionAt ⟨b, h.1⟩, (τ i).sectionAt_mem_preimage (τ j) h.1 h.2⟩).2 else 1) = _
  simp only [hb, ↓reduceDIte]
end Cocycle

/-! ### 6. Positive and negative witnesses -/

section Witnesses
/-- Negative fiber witness: distinct points in the same fiber have non-identity division element. -/
theorem division_ne_one_of_ne {G B T : Type*} [Group G] [DiffeologicalSpace G]
    [IsDiffeologicalGroup G] [DiffeologicalSpace B] [DiffeologicalSpace T] [MulAction Gᵐᵒᵖ T]
    (P : PrincipalBundle G B T) {p q : T} (h : P.proj p = P.proj q) (hne : p ≠ q) :
    P.division h ≠ 1 := fun hone ↦ hne <| by
  have hs := P.smul_division h; rw [hone, MulOpposite.op_one, one_smul] at hs; exact hs

/-- Concrete 0-axiom positive and negative witness on the trivial `Multiplicative ℝ`-bundle over
`ℝ`: witnesses `PrincipalBundle.trivial`, `IsExtension` over `⊥` and `⊤`, nontriviality of the
Atiyah groupoid `At(P)`, and non-identity fiber division `P.division h ≠ 1`. -/
theorem exists_trivial_multiplicativeReal_witness :
    ∃ (dG : DiffeologicalSpace (Multiplicative ℝ))
      (hG : @IsDiffeologicalGroup (Multiplicative ℝ) dG _),
      let P := @PrincipalBundle.trivial (Multiplicative ℝ) ℝ _ dG hG _
      P.IsExtension (⊥ : Subgroup (Multiplicative ℝ))
          (@PrincipalBundle.trivial (Multiplicative ℝ ⧸ (⊥ : Subgroup (Multiplicative ℝ))) ℝ
            _ (@instDiffeologicalSpaceQuotientGroup _ _ dG ⊥)
            (@instIsDiffeologicalGroupQuotient _ _ dG hG ⊥ _) _) ∧
      P.IsExtension (⊤ : Subgroup (Multiplicative ℝ))
          (@PrincipalBundle.trivial (Multiplicative ℝ ⧸ (⊤ : Subgroup (Multiplicative ℝ))) ℝ
            _ (@instDiffeologicalSpaceQuotientGroup _ _ dG ⊤)
            (@instIsDiffeologicalGroupQuotient _ _ dG hG ⊤ _) _) ∧
      Nontrivial (PrincipalBundle.AtiyahTotal P) ∧
      ∃ (p q : TrivialPrincipalTotal ℝ (Multiplicative ℝ)) (h : P.proj p = P.proj q),
        p ≠ q ∧ P.division h ≠ 1 := by
  let dG : DiffeologicalSpace (Multiplicative ℝ) :=
    inducedDiffeology (Multiplicative.toAdd : Multiplicative ℝ → ℝ)
  let _ : DiffeologicalSpace (Multiplicative ℝ) := dG
  have hmul : DSmoothMul (Multiplicative ℝ) := ⟨(dSmooth_inducedDiffeology_rng _ _).mpr <|
    (dSmooth_inducedDiffeology_dom Multiplicative.toAdd |>.comp dSmooth_fst).add_comp
      (dSmooth_inducedDiffeology_dom Multiplicative.toAdd |>.comp dSmooth_snd)⟩
  have hinv : DSmoothInv (Multiplicative ℝ) := ⟨(dSmooth_inducedDiffeology_rng _ _).mpr <|
    (dSmooth_inducedDiffeology_dom Multiplicative.toAdd).neg_comp⟩
  let hG : IsDiffeologicalGroup (Multiplicative ℝ) := { toDSmoothMul := hmul, toDSmoothInv := hinv }
  let P := PrincipalBundle.trivial (Multiplicative ℝ) ℝ
  let p : TrivialPrincipalTotal ℝ (Multiplicative ℝ) := ⟨0, Multiplicative.ofAdd 0⟩
  let q : TrivialPrincipalTotal ℝ (Multiplicative ℝ) := ⟨0, Multiplicative.ofAdd 1⟩
  have hne : p ≠ q := fun h ↦
    zero_ne_one (congrArg (fun x : TrivialPrincipalTotal ℝ (Multiplicative ℝ) ↦
      Multiplicative.toAdd x.fiber) h)
  have hpq : P.proj p = P.proj q := rfl
  exact ⟨dG, hG, isExtension_trivial (Multiplicative ℝ) ℝ ⊥,
    isExtension_trivial (Multiplicative ℝ) ℝ ⊤,
    ⟨⟨AtiyahTotal.mk (P := P) p p, AtiyahTotal.mk (P := P) p ⟨1, Multiplicative.ofAdd 0⟩,
      fun heq ↦ by have hsrc := congrArg (AtiyahTotal.src (P := P)) heq; simp [P, p] at hsrc⟩⟩,
    ⟨p, q, hpq, hne, P.division_ne_one_of_ne hpq hne⟩⟩
end Witnesses
end PrincipalBundle
end Diffeology
