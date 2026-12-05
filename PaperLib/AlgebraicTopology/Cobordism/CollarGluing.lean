module

public import PaperLib.CategoryTheory.Limits.ArrowCorrespondence.CospanMapping
public import Mathlib.Topology.UnitInterval

/-!
# Topological Collar Gluings, Restricted Defect Cospans, and Bar-to-Co-Čech Equivalences

This module develops topological collar gluings $M = M_1 \cup_{M_0 \times \mathbb{R}} M_2$ via
continuous height functions $f \colon M \to [-1, 1]$ trivialized over $(-1, 1)$, explicit type
pushouts and restricted open-defect and pair-of-pants arrow cospans in
`CategoryTheory.Arrow (Type u)`, and combinatorial collar decompositions with the simplicial
degree-$k$ bar-to-co-Čech boundary equivalence and seam-boundary injectivity.

## Main declarations

- `ClosedSymUnitInterval`, `OpenSymUnitInterval`, `OpenSymUnitInterval.symmHomeomorph`,
  `openSymUnitIntervalHomeomorphReal`, `CollarGluing`, `CollarGluing.seam`,
  `CollarGluing.leftPiece`, `CollarGluing.rightPiece`, `CollarGluing.collarBand`,
  `CollarGluing.isOpen_leftPieceSet`, `CollarGluing.isOpen_rightPieceSet`,
  `CollarGluing.isOpen_collarBandSet`, `CollarGluing.leftPieceSet_union_rightPieceSet`,
  `CollarGluing.leftPieceSet_inter_rightPieceSet`, `CollarGluing.collarBandHomeomorphReal`,
  `unitIntervalCollarGluing`, `productCollarGluing`.
- `TypePushout`, `TypePushout.inl`, `TypePushout.inr`, `TypePushout.glue`, `TypePushout.desc`,
  `TypePushout.isPushout`, `TypePushout.inlSumEquiv`, `collarDefectCospan`,
  `isRestricted_collarDefectCospan`, `pairOfPantsCospan`, `isRestricted_pairOfPantsCospan`.
- `CollarDecomposition`, `barCylinderPrefix`, `iteratedBarBoundary`, `cocechBoundary`,
  `barCylinderPrefixEquiv`, `iteratedBarBoundaryEquiv`, `cocechBoundaryEquiv`,
  `iteratedBarBoundaryEquivCocech`, `barCylinderPrefixMap`, `iteratedBarBoundaryMap`,
  `cocechNerveBoundaryMap`, `multiSeamBoundaryMap_comp_iteratedBarBoundaryEquiv`,
  `multiSeamBoundaryMap_comp_cocechBoundaryEquiv`,
  `cocechNerveBoundaryMap_comp_iteratedBarBoundaryEquivCocech`, `IsInjectiveCollarDecomposition`,
  `typePushout_inl_injective_of_isInjective`, `seamBoundaryMap_injective_of_isInjective`.
-/

@[expose] public section

/-! ### Symmetric Unit Intervals and Topological Collar Gluings -/

section TopologicalCollarGluing

universe u

/-- Closed symmetric unit interval $[-1, 1] \subseteq \mathbb{R}$ with the subspace topology. -/
abbrev ClosedSymUnitInterval : Type := Set.Icc (-1 : ℝ) 1

namespace ClosedSymUnitInterval
/-- Canonical midpoint $0 \in [-1, 1]$ of `ClosedSymUnitInterval`. -/
noncomputable def midpoint : ClosedSymUnitInterval := ⟨0, by norm_num, by norm_num⟩

lemma midpoint_def : midpoint = ⟨0, by norm_num, by norm_num⟩ := rfl

@[simp, grind =] lemma coe_midpoint : (midpoint : ℝ) = 0 := rfl

/-- `ClosedSymUnitInterval` is inhabited by its midpoint $0$. -/
noncomputable scoped instance instInhabited : Inhabited ClosedSymUnitInterval := ⟨midpoint⟩

/-- `ClosedSymUnitInterval` is nontrivial ($-1 \neq 1$). -/
scoped instance instNontrivial : Nontrivial ClosedSymUnitInterval :=
  ⟨⟨⟨-1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
    fun h ↦ by have hv : (-1 : ℝ) = 1 := congrArg Subtype.val h; norm_num at hv⟩⟩
end ClosedSymUnitInterval

/-- Open symmetric unit interval $(-1, 1) \subseteq \mathbb{R}$ with the subspace topology. -/
abbrev OpenSymUnitInterval : Type := Set.Ioo (-1 : ℝ) 1

namespace OpenSymUnitInterval
/-- Canonical midpoint $0 \in (-1, 1)$ of `OpenSymUnitInterval`. -/
noncomputable def midpoint : OpenSymUnitInterval := ⟨0, by norm_num, by norm_num⟩

lemma midpoint_def : midpoint = ⟨0, by norm_num, by norm_num⟩ := rfl

@[simp, grind =] lemma coe_midpoint : (midpoint : ℝ) = 0 := rfl

/-- `OpenSymUnitInterval` is inhabited by its midpoint $0$. -/
noncomputable scoped instance instInhabited : Inhabited OpenSymUnitInterval := ⟨midpoint⟩

/-- `OpenSymUnitInterval` is nontrivial ($-1/2 \neq 1/2$). -/
scoped instance instNontrivial : Nontrivial OpenSymUnitInterval :=
  ⟨⟨⟨-1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    fun h ↦ by have hv : (-1 / 2 : ℝ) = 1 / 2 := congrArg Subtype.val h; norm_num at hv⟩⟩

/-- Orientation-reversing self-homeomorphism $t \mapsto -t$ of `OpenSymUnitInterval`. -/
def symmHomeomorph : OpenSymUnitInterval ≃ₜ OpenSymUnitInterval where
  toFun t := ⟨-t.1, neg_lt.mp (by simpa using t.2.2), neg_lt.mpr (by simpa using t.2.1)⟩
  invFun t := ⟨-t.1, neg_lt.mp (by simpa using t.2.2), neg_lt.mpr (by simpa using t.2.1)⟩
  left_inv t := by ext; simp
  right_inv t := by ext; simp
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

lemma symmHomeomorph_def (t : OpenSymUnitInterval) :
    symmHomeomorph t =
      ⟨-t.1, neg_lt.mp (by simpa using t.2.2), neg_lt.mpr (by simpa using t.2.1)⟩ := rfl

@[simp, grind =] lemma coe_symmHomeomorph (t : OpenSymUnitInterval) :
    (symmHomeomorph t : ℝ) = -(t : ℝ) := rfl

@[simp, grind =] lemma symmHomeomorph_symm : symmHomeomorph.symm = symmHomeomorph := rfl

@[simp, grind =] lemma symmHomeomorph_symmHomeomorph (t : OpenSymUnitInterval) :
    symmHomeomorph (symmHomeomorph t) = t := by ext; simp
end OpenSymUnitInterval

/-- Explicit algebraic homeomorphism $(-1, 1) \xrightarrow{\sim} \mathbb{R}$ given by
$t \mapsto t / (1 - |t|)$ with inverse $y \mapsto y / (1 + |y|)$. -/
noncomputable def openSymUnitIntervalHomeomorphReal : OpenSymUnitInterval ≃ₜ ℝ where
  toFun t := (t : ℝ) / (1 - |(t : ℝ)|)
  invFun y := ⟨y / (1 + |y|), by
    have hpos : 0 < 1 + |y| := by positivity
    exact abs_lt.mp (by rw [abs_div, abs_of_pos hpos, div_lt_one hpos]; linarith)⟩
  left_inv t := by
    ext; have hpos : 0 < 1 - |(t : ℝ)| := sub_pos.mpr (abs_lt.mpr t.2)
    have hne : 1 - |(t : ℝ)| ≠ 0 := hpos.ne'
    dsimp only; rw [abs_div, abs_of_pos hpos]
    have hden : 1 + |(t : ℝ)| / (1 - |(t : ℝ)|) = 1 / (1 - |(t : ℝ)|) := by field_simp [hne]; ring
    rw [hden]; field_simp [hne]
  right_inv y := by
    have hpos : 0 < 1 + |y| := by positivity
    have hne : 1 + |y| ≠ 0 := hpos.ne'
    dsimp only; rw [abs_div, abs_of_pos hpos]
    have hden : 1 - |y| / (1 + |y|) = 1 / (1 + |y|) := by field_simp [hne]; ring
    rw [hden]; field_simp [hne]
  continuous_toFun :=
    continuous_subtype_val.div (continuous_const.sub continuous_subtype_val.abs) fun t ↦
      (sub_pos.mpr (abs_lt.mpr t.2)).ne'
  continuous_invFun :=
    (continuous_id.div (continuous_const.add continuous_abs) fun y ↦
      (show (0 : ℝ) < 1 + |y| by positivity).ne').subtype_mk fun y ↦ by
      have hpos : 0 < 1 + |y| := by positivity
      exact abs_lt.mp (by change |y / (1 + |y|)| < 1; rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
                          linarith)

lemma openSymUnitIntervalHomeomorphReal_def (t : OpenSymUnitInterval) :
    openSymUnitIntervalHomeomorphReal t = (t : ℝ) / (1 - |(t : ℝ)|) := rfl

@[simp, grind =] lemma openSymUnitIntervalHomeomorphReal_apply (t : OpenSymUnitInterval) :
    openSymUnitIntervalHomeomorphReal t = (t : ℝ) / (1 - |(t : ℝ)|) := rfl

@[simp, grind =] lemma coe_openSymUnitIntervalHomeomorphReal_symm (y : ℝ) :
    (openSymUnitIntervalHomeomorphReal.symm y : ℝ) = y / (1 + |y|) := rfl

/-- A topological collar gluing on a space `M`, given by a continuous height map
$f \colon M \to [-1, 1]$ together with a homeomorphism trivializing the open collar band
$f^{-1}((-1, 1)) \simeq f^{-1}(0) \times (-1, 1)$ over $(-1, 1)$ and restricting to the identity
along the zero-level seam $f^{-1}(0)$. -/
structure CollarGluing (M : Type u) [TopologicalSpace M] where
  /-- The continuous height function $f \colon M \to [-1, 1]$. -/
  height : C(M, ClosedSymUnitInterval)
  /-- The trivialization $f^{-1}((-1, 1)) \xrightarrow{\sim} f^{-1}(0) \times (-1, 1)$. -/
  triv :
    {x : M // -1 < (height x : ℝ) ∧ (height x : ℝ) < 1} ≃ₜ
      {x : M // (height x : ℝ) = 0} × OpenSymUnitInterval
  /-- The trivialization commutes with projection to $(-1, 1)$ via `height`. -/
  triv_snd : ∀ x, ((triv x).2 : ℝ) = (height x.1 : ℝ)
  /-- Along the seam $f^{-1}(0)$, the trivialization restricts to $x \mapsto (x, 0)$. -/
  triv_zero :
    ∀ x : {x : M // (height x : ℝ) = 0},
      triv ⟨x.1, by norm_num [x.2]⟩ = (x, ⟨0, by norm_num⟩)

namespace CollarGluing

variable {M : Type u} [TopologicalSpace M] (G : CollarGluing M)

/-- The zero-level seam $M_0 = f^{-1}(0)$ of a topological collar gluing `G`. -/
abbrev seam : Type u := {x : M // (G.height x : ℝ) = 0}

/-- The left open collar piece $M_1 = f^{-1}([-1, 1))$ as a subspace of `M`. -/
abbrev leftPiece : Type u := {x : M // (G.height x : ℝ) < 1}

/-- The right open collar piece $M_2 = f^{-1}((-1, 1])$ as a subspace of `M`. -/
abbrev rightPiece : Type u := {x : M // -1 < (G.height x : ℝ)}

/-- The open collar band $f^{-1}((-1, 1))$ as a subspace of `M`. -/
abbrev collarBand : Type u := {x : M // -1 < (G.height x : ℝ) ∧ (G.height x : ℝ) < 1}

/-- The left open collar piece $M_1 = f^{-1}([-1, 1)) \subseteq M$ as a subset of `M`. -/
def leftPieceSet : Set M := {x : M | (G.height x : ℝ) < 1}

lemma leftPieceSet_def : G.leftPieceSet = {x : M | (G.height x : ℝ) < 1} := rfl

@[simp, grind =] lemma mem_leftPieceSet_iff (x : M) :
    x ∈ G.leftPieceSet ↔ (G.height x : ℝ) < 1 := Iff.rfl

/-- The right open collar piece $M_2 = f^{-1}((-1, 1]) \subseteq M$ as a subset of `M`. -/
def rightPieceSet : Set M := {x : M | -1 < (G.height x : ℝ)}

lemma rightPieceSet_def : G.rightPieceSet = {x : M | -1 < (G.height x : ℝ)} := rfl

@[simp, grind =] lemma mem_rightPieceSet_iff (x : M) :
    x ∈ G.rightPieceSet ↔ -1 < (G.height x : ℝ) := Iff.rfl

/-- The open collar band $f^{-1}((-1, 1)) \subseteq M$ as a subset of `M`. -/
def collarBandSet : Set M := {x : M | -1 < (G.height x : ℝ) ∧ (G.height x : ℝ) < 1}

lemma collarBandSet_def :
    G.collarBandSet = {x : M | -1 < (G.height x : ℝ) ∧ (G.height x : ℝ) < 1} := rfl

@[simp, grind =] lemma mem_collarBandSet_iff (x : M) :
    x ∈ G.collarBandSet ↔ -1 < (G.height x : ℝ) ∧ (G.height x : ℝ) < 1 := Iff.rfl

/-- The left piece $M_1 = f^{-1}([-1, 1))$ is open in `M`. -/
theorem isOpen_leftPieceSet : IsOpen G.leftPieceSet :=
  isOpen_lt (continuous_subtype_val.comp G.height.continuous) continuous_const

/-- The right piece $M_2 = f^{-1}((-1, 1])$ is open in `M`. -/
theorem isOpen_rightPieceSet : IsOpen G.rightPieceSet :=
  isOpen_lt continuous_const (continuous_subtype_val.comp G.height.continuous)

/-- The collar band $f^{-1}((-1, 1))$ is open in `M`. -/
theorem isOpen_collarBandSet : IsOpen G.collarBandSet :=
  G.isOpen_rightPieceSet.inter G.isOpen_leftPieceSet

/-- The open pieces $M_1 = f^{-1}([-1, 1))$ and $M_2 = f^{-1}((-1, 1])$ cover `M`. -/
theorem leftPieceSet_union_rightPieceSet : G.leftPieceSet ∪ G.rightPieceSet = Set.univ := by
  ext x; simp only [Set.mem_union, mem_leftPieceSet_iff, mem_rightPieceSet_iff, Set.mem_univ,
    iff_true]
  by_cases hx : (G.height x : ℝ) < 1
  · exact Or.inl hx
  · exact Or.inr (by linarith)

/-- The intersection $M_1 \cap M_2$ equals the open collar band $f^{-1}((-1, 1))$. -/
theorem leftPieceSet_inter_rightPieceSet : G.leftPieceSet ∩ G.rightPieceSet = G.collarBandSet := by
  ext x; simp only [Set.mem_inter_iff, mem_leftPieceSet_iff, mem_rightPieceSet_iff,
    mem_collarBandSet_iff]; exact and_comm

/-- Canonical homeomorphism $f^{-1}((-1, 1)) \xrightarrow{\sim} M_0 \times \mathbb{R}$ identifying
the open collar band with the real cylinder over the seam $M_0 = f^{-1}(0)$. -/
noncomputable def collarBandHomeomorphReal : G.collarBand ≃ₜ G.seam × ℝ :=
  G.triv.trans ((Homeomorph.refl G.seam).prodCongr openSymUnitIntervalHomeomorphReal)

lemma collarBandHomeomorphReal_def :
    G.collarBandHomeomorphReal =
      G.triv.trans ((Homeomorph.refl G.seam).prodCongr openSymUnitIntervalHomeomorphReal) := rfl

@[simp, grind =] lemma collarBandHomeomorphReal_apply (x : G.collarBand) :
    G.collarBandHomeomorphReal x = ((G.triv x).1, openSymUnitIntervalHomeomorphReal (G.triv x).2) :=
  rfl

@[simp, grind =] lemma collarBandHomeomorphReal_symm_apply (p : G.seam × ℝ) :
    G.collarBandHomeomorphReal.symm p =
      G.triv.symm (p.1, openSymUnitIntervalHomeomorphReal.symm p.2) := rfl

end CollarGluing

/-- Canonical topological collar gluing on $[-1, 1]$ with height map $\mathrm{id}_{[-1, 1]}$. -/
noncomputable def unitIntervalCollarGluing : CollarGluing ClosedSymUnitInterval where
  height := ContinuousMap.id ClosedSymUnitInterval
  triv :=
    { toFun := fun t ↦ (⟨ClosedSymUnitInterval.midpoint, rfl⟩, ⟨(t.1 : ℝ), t.2⟩)
      invFun := fun p ↦ ⟨⟨(p.2 : ℝ), le_of_lt p.2.2.1, le_of_lt p.2.2.2⟩, p.2.2⟩
      left_inv := fun t ↦ by ext; rfl
      right_inv := fun ⟨⟨_, hx⟩, _⟩ ↦ Prod.ext (Subtype.ext (Subtype.ext hx.symm)) rfl
      continuous_toFun :=
        continuous_const.prodMk ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _).subtype_mk _ }
  triv_snd := fun _ ↦ rfl
  triv_zero := fun ⟨_, hx⟩ ↦ Prod.ext (Subtype.ext (Subtype.ext hx.symm)) (Subtype.ext hx)

@[simp, grind =] lemma unitIntervalCollarGluing_height (t : ClosedSymUnitInterval) :
    unitIntervalCollarGluing.height t = t := rfl

/-- Canonical product topological collar gluing on $X \times [-1, 1]$ with height map given by the
second projection. -/
noncomputable def productCollarGluing (X : Type u) [TopologicalSpace X] :
    CollarGluing (X × ClosedSymUnitInterval) where
  height := ContinuousMap.snd
  triv :=
    { toFun := fun p ↦ (⟨(p.1.1, ClosedSymUnitInterval.midpoint), rfl⟩, ⟨(p.1.2 : ℝ), p.2⟩)
      invFun := fun q ↦ ⟨(q.1.1.1, ⟨(q.2 : ℝ), le_of_lt q.2.2.1, le_of_lt q.2.2.2⟩), q.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ht⟩, _⟩ ↦
        Prod.ext (Subtype.ext (Prod.ext rfl (Subtype.ext ht.symm))) rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _
          |>.prodMk ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
            |>.subtype_mk _)
      continuous_invFun :=
        (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _ }
  triv_snd := fun _ ↦ rfl
  triv_zero := fun ⟨⟨_, _⟩, ht⟩ ↦
    Prod.ext (Subtype.ext (Prod.ext rfl (Subtype.ext ht.symm))) (Subtype.ext ht)

@[simp, grind =] lemma productCollarGluing_height (X : Type u) [TopologicalSpace X]
    (p : X × ClosedSymUnitInterval) : (productCollarGluing X).height p = p.2 := rfl

end TopologicalCollarGluing

/-! ### Explicit Type Pushouts and Restricted Defect / Pair-of-Pants Arrow Cospans -/

section TypePushoutsAndDefectCospans

universe u v

open CategoryTheory Limits

/-- Elementary gluing relation on $B \oplus C$ identifying $\mathrm{inl}(f(a))$ with
$\mathrm{inr}(g(a))$ for each $a : A$. -/
inductive TypePushoutRel {A B C : Type u} (f : A → B) (g : A → C) : B ⊕ C → B ⊕ C → Prop
  /-- Glue the image of $a : A$ in $B$ to its image in $C$. -/
  | glue (a : A) : TypePushoutRel f g (Sum.inl (f a)) (Sum.inr (g a))

/-- Explicit pushout $B \sqcup_A C$ of a span $B \xleftarrow{f} A \xrightarrow{g} C$ in `Type u`,
constructed as the quotient of $B \oplus C$ by `TypePushoutRel f g`. -/
def TypePushout {A B C : Type u} (f : A → B) (g : A → C) : Type u := Quot (TypePushoutRel f g)

namespace TypePushout

section Basic

variable {A B C : Type u} (f : A → B) (g : A → C)

/-- Left canonical map $B \to B \sqcup_A C$ into `TypePushout f g`. -/
def inl (b : B) : TypePushout f g := Quot.mk (TypePushoutRel f g) (Sum.inl b)

lemma inl_def (b : B) : inl f g b = Quot.mk (TypePushoutRel f g) (Sum.inl b) := rfl

/-- Right canonical map $C \to B \sqcup_A C$ into `TypePushout f g`. -/
def inr (c : C) : TypePushout f g := Quot.mk (TypePushoutRel f g) (Sum.inr c)

lemma inr_def (c : C) : inr f g c = Quot.mk (TypePushoutRel f g) (Sum.inr c) := rfl

/-- Pushout gluing identity $\mathrm{inl}(f(a)) = \mathrm{inr}(g(a))$ in `TypePushout f g`. -/
theorem glue (a : A) : inl f g (f a) = inr f g (g a) := Quot.sound (TypePushoutRel.glue a)

/-- Universal eliminator $B \sqcup_A C \to Z$ induced by maps agreeing on $A$. -/
def desc {Z : Type v} (u : B → Z) (v : C → Z) (h : ∀ a : A, u (f a) = v (g a)) :
    TypePushout f g → Z := Quot.lift (Sum.elim u v) (by rintro _ _ ⟨a⟩; exact h a)

lemma desc_def {Z : Type v} (u : B → Z) (v : C → Z) (h : ∀ a : A, u (f a) = v (g a)) :
    desc f g u v h = Quot.lift (Sum.elim u v) (by rintro _ _ ⟨a⟩; exact h a) := rfl

@[simp, grind =] lemma desc_inl {Z : Type v} (u : B → Z) (v : C → Z)
    (h : ∀ a : A, u (f a) = v (g a)) (b : B) : desc f g u v h (inl f g b) = u b := rfl

@[simp, grind =] lemma desc_inr {Z : Type v} (u : B → Z) (v : C → Z)
    (h : ∀ a : A, u (f a) = v (g a)) (c : C) : desc f g u v h (inr f g c) = v c := rfl

/-- Uniqueness principle for maps out of `TypePushout f g`. -/
theorem hom_ext {Z : Type v} {f : A → B} {g : A → C} {φ ψ : TypePushout f g → Z}
    (hL : ∀ b, φ (inl f g b) = ψ (inl f g b)) (hR : ∀ c, φ (inr f g c) = ψ (inr f g c)) :
    φ = ψ := by
  funext z; refine Quot.inductionOn z fun s ↦ ?_
  cases s with | inl b => exact hL b | inr c => exact hR c

/-- Categorical pushout square in `Type u` witnessing `TypePushout f g`. -/
theorem isPushout :
    IsPushout (TypeCat.ofHom f) (TypeCat.ofHom g)
      (TypeCat.ofHom (inl f g)) (TypeCat.ofHom (inr f g)) := by
  refine IsPushout.mk' (by ext a; exact glue f g a) (fun Z φ φ' h₁ h₂ ↦ ?_) (fun Z u v huv ↦ ?_)
  · ext z
    exact congrFun (hom_ext (f := f) (g := g) (φ := φ) (ψ := φ')
      (fun b ↦ ConcreteCategory.congr_hom h₁ b) (fun c ↦ ConcreteCategory.congr_hom h₂ c)) z
  · exact ⟨TypeCat.ofHom (desc f g u v fun a ↦ ConcreteCategory.congr_hom huv a),
      by ext b; rfl, by ext c; rfl⟩

end Basic

variable {A B C : Type u}

/-- Explicit equivalence $B \sqcup_A (A \oplus C) \simeq B \oplus C$ along `Sum.inl`. -/
def inlSumEquiv (f : A → B) : TypePushout f (Sum.inl : A → A ⊕ C) ≃ B ⊕ C where
  toFun := desc f Sum.inl Sum.inl (Sum.elim (Sum.inl ∘ f) Sum.inr) (fun _ ↦ rfl)
  invFun := Sum.elim (inl f Sum.inl) (fun c ↦ inr f Sum.inl (Sum.inr c))
  left_inv z := Quot.inductionOn z fun s ↦ by
    rcases s with b | (a | c)
    · rfl
    · exact glue f Sum.inl a
    · rfl
  right_inv s := by rcases s with b | c <;> rfl

lemma inlSumEquiv_def (f : A → B) :
    (inlSumEquiv (C := C) f : TypePushout f (Sum.inl : A → A ⊕ C) → B ⊕ C) =
      desc f Sum.inl Sum.inl (Sum.elim (Sum.inl ∘ f) Sum.inr) (fun _ ↦ rfl) := rfl

@[simp, grind =] lemma inlSumEquiv_inl (f : A → B) (b : B) :
    inlSumEquiv (C := C) f (inl f Sum.inl b) = Sum.inl b := rfl

@[simp, grind =] lemma inlSumEquiv_inr_inl (f : A → B) (a : A) :
    inlSumEquiv (C := C) f (inr f Sum.inl (Sum.inl a)) = Sum.inl (f a) := rfl

@[simp, grind =] lemma inlSumEquiv_inr_inr (f : A → B) (c : C) :
    inlSumEquiv (C := C) f (inr f Sum.inl (Sum.inr c)) = Sum.inr c := rfl

@[simp, grind =] lemma inlSumEquiv_symm_inl (f : A → B) (b : B) :
    (inlSumEquiv (C := C) f).symm (Sum.inl b) = inl f Sum.inl b := rfl

@[simp, grind =] lemma inlSumEquiv_symm_inr (f : A → B) (c : C) :
    (inlSumEquiv (C := C) f).symm (Sum.inr c) = inr f Sum.inl (Sum.inr c) := rfl

end TypePushout

section DefectCospans

variable {N₀ N₁ M₂ B₂ B D C : Type u}

/-- Open-defect arrow cospan in `CategoryTheory.Arrow (Type u)` built from a span
$N_1 \xleftarrow{f_1} N_0 \xrightarrow{c_2} M_2$ and boundary map $b_2 : B_2 \to M_2$. -/
@[simps]
def collarDefectCospan (f₁ : N₀ → N₁) (c₂ : N₀ → M₂) (b₂ : B₂ → M₂) :
    Arrow.Cospan (Arrow.mk (TypeCat.ofHom f₁))
      (Arrow.mk (TypeCat.ofHom (TypePushout.inr f₁ c₂ ∘ b₂))) where
  apex := Arrow.mk (TypeCat.ofHom (TypePushout.inr f₁ c₂))
  leftLeg := Arrow.homMk (TypeCat.ofHom c₂) (TypeCat.ofHom (TypePushout.inl f₁ c₂))
    (by ext a; exact (TypePushout.glue f₁ c₂ a).symm)
  rightLeg := Arrow.homMk (TypeCat.ofHom b₂) (𝟙 (TypePushout f₁ c₂)) (by ext _; rfl)

lemma collarDefectCospan_def (f₁ : N₀ → N₁) (c₂ : N₀ → M₂) (b₂ : B₂ → M₂) :
    collarDefectCospan f₁ c₂ b₂ =
      ⟨Arrow.mk (TypeCat.ofHom (TypePushout.inr f₁ c₂)),
        Arrow.homMk (TypeCat.ofHom c₂) (TypeCat.ofHom (TypePushout.inl f₁ c₂))
          (by ext a; exact (TypePushout.glue f₁ c₂ a).symm),
        Arrow.homMk (TypeCat.ofHom b₂) (𝟙 (TypePushout f₁ c₂)) (by ext _; rfl)⟩ := rfl

/-- Every open-defect arrow cospan `collarDefectCospan` is a restricted arrow cospan. -/
theorem isRestricted_collarDefectCospan (f₁ : N₀ → N₁) (c₂ : N₀ → M₂) (b₂ : B₂ → M₂) :
    (collarDefectCospan f₁ c₂ b₂).IsRestricted :=
  ⟨TypePushout.isPushout f₁ c₂, inferInstanceAs (IsIso (𝟙 (TypePushout f₁ c₂)))⟩

/-- Pair-of-pants open-defect arrow cospan in `CategoryTheory.Arrow (Type u)` for $k$ embedded
disks with boundary map $b : B \to D$, attaching map $c : \mathrm{Fin}\, k \times B \to C$, and
outer boundary $b_{\mathrm{out}} : B \to C$. -/
def pairOfPantsCospan (k : ℕ) (b : B → D) (c : Fin k × B → C) (bOut : B → C) :
    Arrow.Cospan (Arrow.mk (TypeCat.ofHom (Prod.map (id : Fin k → Fin k) b)))
      (Arrow.mk (TypeCat.ofHom (TypePushout.inr (Prod.map (id : Fin k → Fin k) b) c ∘ bOut))) :=
  collarDefectCospan (Prod.map (id : Fin k → Fin k) b) c bOut

lemma pairOfPantsCospan_def (k : ℕ) (b : B → D) (c : Fin k × B → C) (bOut : B → C) :
    pairOfPantsCospan k b c bOut = collarDefectCospan (Prod.map (id : Fin k → Fin k) b) c bOut :=
  rfl

/-- Every $k$-disk pair-of-pants cospan `pairOfPantsCospan` is a restricted arrow cospan. -/
theorem isRestricted_pairOfPantsCospan (k : ℕ) (b : B → D) (c : Fin k × B → C) (bOut : B → C) :
    (pairOfPantsCospan k b c bOut).IsRestricted :=
  isRestricted_collarDefectCospan (Prod.map (id : Fin k → Fin k) b) c bOut

end DefectCospans

end TypePushoutsAndDefectCospans

/-! ### Combinatorial Collar Decompositions and Bar-to-Co-Čech Boundary Equivalences -/

section CombinatorialCollarDecomposition

universe u

/-- A combinatorial collar decomposition specifying two pieces $M_1, M_2$ glued along a common
seam $M_0$ via $c_1 : M_0 \to M_1$ and $c_2 : M_0 \to M_2$, together with exterior boundary maps
$b_1 : B_1 \to M_1$ and $b_2 : B_2 \to M_2$. -/
@[ext]
structure CollarDecomposition (B₁ B₂ M₀ M₁ M₂ : Type u) where
  /-- Left exterior boundary map $b_1 : B_1 \to M_1$. -/
  b₁ : B₁ → M₁
  /-- Left seam inclusion $c_1 : M_0 \to M_1$. -/
  c₁ : M₀ → M₁
  /-- Right seam inclusion $c_2 : M_0 \to M_2$. -/
  c₂ : M₀ → M₂
  /-- Right exterior boundary map $b_2 : B_2 \to M_2$. -/
  b₂ : B₂ → M₂

namespace CollarDecomposition

variable {B₁ B₂ M₀ M₁ M₂ : Type u} (D : CollarDecomposition B₁ B₂ M₀ M₁ M₂)

/-- The glued space $M_1 \sqcup_{M_0} M_2$ of a combinatorial collar decomposition `D`. -/
abbrev gluedSpace : Type u := TypePushout D.c₁ D.c₂

/-- Combined boundary map $B_1 \oplus M_0 \to M_1$ on the left piece. -/
def leftBoundaryMap : B₁ ⊕ M₀ → M₁ := Sum.elim D.b₁ D.c₁

lemma leftBoundaryMap_def : D.leftBoundaryMap = Sum.elim D.b₁ D.c₁ := rfl

@[simp, grind =] lemma leftBoundaryMap_inl (x : B₁) : D.leftBoundaryMap (Sum.inl x) = D.b₁ x := rfl

@[simp, grind =] lemma leftBoundaryMap_inr (x : M₀) : D.leftBoundaryMap (Sum.inr x) = D.c₁ x := rfl

/-- Combined boundary map $M_0 \oplus B_2 \to M_2$ on the right piece. -/
def rightBoundaryMap : M₀ ⊕ B₂ → M₂ := Sum.elim D.c₂ D.b₂

lemma rightBoundaryMap_def : D.rightBoundaryMap = Sum.elim D.c₂ D.b₂ := rfl

@[simp, grind =] lemma rightBoundaryMap_inl (x : M₀) : D.rightBoundaryMap (Sum.inl x) = D.c₂ x :=
  rfl

@[simp, grind =] lemma rightBoundaryMap_inr (x : B₂) : D.rightBoundaryMap (Sum.inr x) = D.b₂ x :=
  rfl

/-- Canonical seam map $M_0 \to D.\mathrm{gluedSpace}$ factoring through $M_1$. -/
def seamMap : M₀ → D.gluedSpace := TypePushout.inl D.c₁ D.c₂ ∘ D.c₁

lemma seamMap_def : D.seamMap = TypePushout.inl D.c₁ D.c₂ ∘ D.c₁ := rfl

@[simp, grind =] lemma seamMap_apply (x₀ : M₀) :
    D.seamMap x₀ = TypePushout.inl D.c₁ D.c₂ (D.c₁ x₀) := rfl

/-- The seam map into `D.gluedSpace` agrees with the right seam map $\mathrm{inr} \circ c_2$. -/
theorem seamMap_eq_inr (x₀ : M₀) : D.seamMap x₀ = TypePushout.inr D.c₁ D.c₂ (D.c₂ x₀) :=
  TypePushout.glue D.c₁ D.c₂ x₀

/-- Exterior boundary map $B_1 \oplus B_2 \to D.\mathrm{gluedSpace}$. -/
def exteriorBoundaryMap : B₁ ⊕ B₂ → D.gluedSpace :=
  Sum.elim (TypePushout.inl D.c₁ D.c₂ ∘ D.b₁) (TypePushout.inr D.c₁ D.c₂ ∘ D.b₂)

lemma exteriorBoundaryMap_def : D.exteriorBoundaryMap =
    Sum.elim (TypePushout.inl D.c₁ D.c₂ ∘ D.b₁) (TypePushout.inr D.c₁ D.c₂ ∘ D.b₂) := rfl

@[simp, grind =] lemma exteriorBoundaryMap_inl (x : B₁) :
    D.exteriorBoundaryMap (Sum.inl x) = TypePushout.inl D.c₁ D.c₂ (D.b₁ x) := rfl

@[simp, grind =] lemma exteriorBoundaryMap_inr (x : B₂) :
    D.exteriorBoundaryMap (Sum.inr x) = TypePushout.inr D.c₁ D.c₂ (D.b₂ x) := rfl

/-- Exterior-plus-seam boundary map $(B_1 \oplus B_2) \oplus M_0 \to D.\mathrm{gluedSpace}$. -/
def seamBoundaryMap : (B₁ ⊕ B₂) ⊕ M₀ → D.gluedSpace := Sum.elim D.exteriorBoundaryMap D.seamMap

lemma seamBoundaryMap_def : D.seamBoundaryMap = Sum.elim D.exteriorBoundaryMap D.seamMap := rfl

@[simp, grind =] lemma seamBoundaryMap_inl (b : B₁ ⊕ B₂) :
    D.seamBoundaryMap (Sum.inl b) = D.exteriorBoundaryMap b := rfl

@[simp, grind =] lemma seamBoundaryMap_inr (x₀ : M₀) :
    D.seamBoundaryMap (Sum.inr x₀) = D.seamMap x₀ := rfl

/-- Multi-seam boundary map $(B_1 \oplus B_2) \oplus (\mathrm{Fin}(k + 1) \times M_0) \to
D.\mathrm{gluedSpace}$ sending all $k + 1$ copies of $M_0$ via `seamMap`. -/
def multiSeamBoundaryMap (k : ℕ) : (B₁ ⊕ B₂) ⊕ (Fin (k + 1) × M₀) → D.gluedSpace :=
  Sum.elim D.exteriorBoundaryMap (fun p ↦ D.seamMap p.2)

lemma multiSeamBoundaryMap_def (k : ℕ) :
    D.multiSeamBoundaryMap k = Sum.elim D.exteriorBoundaryMap (fun p ↦ D.seamMap p.2) := rfl

@[simp, grind =] lemma multiSeamBoundaryMap_inl (k : ℕ) (b : B₁ ⊕ B₂) :
    D.multiSeamBoundaryMap k (Sum.inl b) = D.exteriorBoundaryMap b := rfl

@[simp, grind =] lemma multiSeamBoundaryMap_inr (k : ℕ) (p : Fin (k + 1) × M₀) :
    D.multiSeamBoundaryMap k (Sum.inr p) = D.seamMap p.2 := rfl

end CollarDecomposition

/-- Equivalence adjoining a last seam copy
$(A \oplus (\mathrm{Fin}(k + 1) \times M_0)) \oplus M_0 \simeq
A \oplus (\mathrm{Fin}(k + 2) \times M_0)$. -/
def sumSnocEquiv (A M₀ : Type u) (k : ℕ) :
    (A ⊕ (Fin (k + 1) × M₀)) ⊕ M₀ ≃ A ⊕ (Fin (k + 2) × M₀) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl a
    | Sum.inl (Sum.inr (j, x₀)) => Sum.inr (j.castSucc, x₀)
    | Sum.inr x₀ => Sum.inr (Fin.last (k + 1), x₀)
  invFun
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr (j, x₀) => Fin.lastCases (Sum.inr x₀) (fun i ↦ Sum.inl (Sum.inr (i, x₀))) j
  left_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr (j, _)) => Fin.lastCases_castSucc j
    | Sum.inr _ => Fin.lastCases_last
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (j, _) => Fin.lastCases (by simp) (fun _ ↦ by simp) j

/-- Equivalence swapping the second and third summands
$(A \oplus B) \oplus C \simeq (A \oplus C) \oplus B$. -/
def sumSwapRightEquiv (A B C : Type u) : (A ⊕ B) ⊕ C ≃ (A ⊕ C) ⊕ B where
  toFun | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a) | Sum.inl (Sum.inr b) => Sum.inr b
        | Sum.inr c => Sum.inl (Sum.inr c)
  invFun | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a) | Sum.inl (Sum.inr c) => Sum.inr c
         | Sum.inr b => Sum.inl (Sum.inr b)
  left_inv | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr _) | Sum.inr _ => rfl
  right_inv | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr _) | Sum.inr _ => rfl

section BarAndCocechSpaces

variable (B₁ B₂ E M₀ : Type u)

/-- Bundled recursion defining `barCylinderPrefix` together with its right seam inclusion. -/
def barCylinderPrefixAux : (k : ℕ) → Σ T : Type u, M₀ → T
  | 0 => ⟨B₁ ⊕ M₀, Sum.inr⟩
  | k + 1 =>
    ⟨TypePushout (barCylinderPrefixAux k).2 (Sum.inl : M₀ → M₀ ⊕ M₀),
      fun x₀ ↦ TypePushout.inr (barCylinderPrefixAux k).2 (Sum.inl : M₀ → M₀ ⊕ M₀) (Sum.inr x₀)⟩

/-- The $k$-cylinder prefix $\partial M_1 \sqcup_{M_0} \partial(M_0 \times I)^{\sqcup_{M_0} k}$. -/
def barCylinderPrefix (k : ℕ) : Type u := (barCylinderPrefixAux B₁ M₀ k).1

lemma barCylinderPrefix_def (k : ℕ) :
    barCylinderPrefix B₁ M₀ k = (barCylinderPrefixAux B₁ M₀ k).1 := rfl

lemma barCylinderPrefix_zero : barCylinderPrefix B₁ M₀ 0 = (B₁ ⊕ M₀) := rfl

/-- The rightmost seam inclusion $M_0 \to \mathrm{barCylinderPrefix}\, B_1\, M_0\, k$. -/
def barCylinderPrefixRight (k : ℕ) : M₀ → barCylinderPrefix B₁ M₀ k :=
  (barCylinderPrefixAux B₁ M₀ k).2

lemma barCylinderPrefixRight_def (k : ℕ) :
    barCylinderPrefixRight B₁ M₀ k = (barCylinderPrefixAux B₁ M₀ k).2 := rfl

lemma barCylinderPrefix_succ (k : ℕ) :
    barCylinderPrefix B₁ M₀ (k + 1) =
      TypePushout (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ M₀) := rfl

@[simp, grind =] lemma barCylinderPrefixRight_zero (x₀ : M₀) :
    barCylinderPrefixRight B₁ M₀ 0 x₀ = Sum.inr x₀ := rfl

@[simp, grind =] lemma barCylinderPrefixRight_succ (k : ℕ) (x₀ : M₀) :
    barCylinderPrefixRight B₁ M₀ (k + 1) x₀ =
      TypePushout.inr (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ M₀) (Sum.inr x₀) := rfl

/-- The degree-$k$ collar bar boundary
$\partial M_1 \sqcup_{M_0} \partial(M_0 \times I)^{\sqcup_{M_0} k} \sqcup_{M_0} \partial M_2$. -/
def iteratedBarBoundary (k : ℕ) : Type u :=
  TypePushout (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ B₂)

lemma iteratedBarBoundary_def (k : ℕ) :
    iteratedBarBoundary B₁ B₂ M₀ k =
      TypePushout (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ B₂) := rfl

/-- Bundled recursion defining `cocechBoundary` together with its exterior augmentation. -/
def cocechBoundaryAux : (k : ℕ) → Σ T : Type u, E → T
  | 0 => ⟨E ⊕ M₀, Sum.inl⟩
  | k + 1 =>
    ⟨TypePushout (cocechBoundaryAux k).2 (Sum.inl : E → E ⊕ M₀),
      fun e ↦ TypePushout.inr (cocechBoundaryAux k).2 (Sum.inl : E → E ⊕ M₀) (Sum.inl e)⟩

/-- The degree-$k$ co-Čech boundary nerve
$(E \oplus M_0) \sqcup_E \cdots \sqcup_E (E \oplus M_0)$ ($k + 1$ copies). -/
def cocechBoundary (k : ℕ) : Type u := (cocechBoundaryAux E M₀ k).1

lemma cocechBoundary_def (k : ℕ) : cocechBoundary E M₀ k = (cocechBoundaryAux E M₀ k).1 := rfl

lemma cocechBoundary_zero : cocechBoundary E M₀ 0 = (E ⊕ M₀) := rfl

/-- Canonical exterior augmentation $E \to \mathrm{cocechBoundary}\, E\, M_0\, k$. -/
def cocechAugmentation (k : ℕ) : E → cocechBoundary E M₀ k := (cocechBoundaryAux E M₀ k).2

lemma cocechAugmentation_def (k : ℕ) :
    cocechAugmentation E M₀ k = (cocechBoundaryAux E M₀ k).2 := rfl

lemma cocechBoundary_succ (k : ℕ) :
    cocechBoundary E M₀ (k + 1) =
      TypePushout (cocechAugmentation E M₀ k) (Sum.inl : E → E ⊕ M₀) := rfl

@[simp, grind =] lemma cocechAugmentation_zero (e : E) :
    cocechAugmentation E M₀ 0 e = Sum.inl e := rfl

@[simp, grind =] lemma cocechAugmentation_succ (k : ℕ) (e : E) :
    cocechAugmentation E M₀ (k + 1) e =
      TypePushout.inr (cocechAugmentation E M₀ k) (Sum.inl : E → E ⊕ M₀) (Sum.inl e) := rfl

/-- Explicit equivalence `barCylinderPrefix B₁ M₀ k ≃ B₁ ⊕ (Fin (k + 1) × M₀)`. -/
def barCylinderPrefixEquiv : (k : ℕ) → barCylinderPrefix B₁ M₀ k ≃ B₁ ⊕ (Fin (k + 1) × M₀)
  | 0 => (Equiv.refl B₁).sumCongr (Equiv.uniqueProd M₀ (Fin 1)).symm
  | k + 1 =>
    (TypePushout.inlSumEquiv (barCylinderPrefixRight B₁ M₀ k)).trans
      (((barCylinderPrefixEquiv k).sumCongr (Equiv.refl M₀)).trans (sumSnocEquiv B₁ M₀ k))

@[simp, grind =] lemma barCylinderPrefixEquiv_zero_inl (b₁ : B₁) :
    barCylinderPrefixEquiv B₁ M₀ 0 (Sum.inl b₁) = Sum.inl b₁ := rfl

@[simp, grind =] lemma barCylinderPrefixEquiv_zero_inr (x₀ : M₀) :
    barCylinderPrefixEquiv B₁ M₀ 0 (Sum.inr x₀) = Sum.inr (0, x₀) := rfl

@[simp, grind =] lemma barCylinderPrefixEquiv_apply_right :
    ∀ (k : ℕ) (x₀ : M₀),
      barCylinderPrefixEquiv B₁ M₀ k (barCylinderPrefixRight B₁ M₀ k x₀) =
        Sum.inr (Fin.last k, x₀)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Explicit equivalence `iteratedBarBoundary B₁ B₂ M₀ k ≃ (B₁ ⊕ B₂) ⊕ (Fin (k + 1) × M₀)`. -/
def iteratedBarBoundaryEquiv (k : ℕ) :
    iteratedBarBoundary B₁ B₂ M₀ k ≃ (B₁ ⊕ B₂) ⊕ (Fin (k + 1) × M₀) :=
  (TypePushout.inlSumEquiv (barCylinderPrefixRight B₁ M₀ k)).trans
    (((barCylinderPrefixEquiv B₁ M₀ k).sumCongr (Equiv.refl B₂)).trans
      (sumSwapRightEquiv B₁ (Fin (k + 1) × M₀) B₂))

lemma iteratedBarBoundaryEquiv_def (k : ℕ) :
    iteratedBarBoundaryEquiv B₁ B₂ M₀ k =
      (TypePushout.inlSumEquiv (barCylinderPrefixRight B₁ M₀ k)).trans
        (((barCylinderPrefixEquiv B₁ M₀ k).sumCongr (Equiv.refl B₂)).trans
          (sumSwapRightEquiv B₁ (Fin (k + 1) × M₀) B₂)) := rfl

/-- Explicit equivalence `cocechBoundary E M₀ k ≃ E ⊕ (Fin (k + 1) × M₀)`. -/
def cocechBoundaryEquiv : (k : ℕ) → cocechBoundary E M₀ k ≃ E ⊕ (Fin (k + 1) × M₀)
  | 0 => (Equiv.refl E).sumCongr (Equiv.uniqueProd M₀ (Fin 1)).symm
  | k + 1 =>
    (TypePushout.inlSumEquiv (cocechAugmentation E M₀ k)).trans
      (((cocechBoundaryEquiv k).sumCongr (Equiv.refl M₀)).trans (sumSnocEquiv E M₀ k))

@[simp, grind =] lemma cocechBoundaryEquiv_zero_inl (e : E) :
    cocechBoundaryEquiv E M₀ 0 (Sum.inl e) = Sum.inl e := rfl

@[simp, grind =] lemma cocechBoundaryEquiv_zero_inr (x₀ : M₀) :
    cocechBoundaryEquiv E M₀ 0 (Sum.inr x₀) = Sum.inr (0, x₀) := rfl

@[simp, grind =] lemma cocechBoundaryEquiv_augmentation :
    ∀ (k : ℕ) (e : E), cocechBoundaryEquiv E M₀ k (cocechAugmentation E M₀ k e) = Sum.inl e
  | 0, _ => rfl
  | k + 1, e => by
    change sumSnocEquiv E M₀ k
      (Sum.inl (cocechBoundaryEquiv E M₀ k (cocechAugmentation E M₀ k e))) = Sum.inl e
    rw [cocechBoundaryEquiv_augmentation k e]; rfl

/-- Canonical equivalence identifying the degree-$k$ collar bar boundary with the degree-$k$
co-Čech boundary nerve. -/
def iteratedBarBoundaryEquivCocech (k : ℕ) :
    iteratedBarBoundary B₁ B₂ M₀ k ≃ cocechBoundary (B₁ ⊕ B₂) M₀ k :=
  (iteratedBarBoundaryEquiv B₁ B₂ M₀ k).trans (cocechBoundaryEquiv (B₁ ⊕ B₂) M₀ k).symm

lemma iteratedBarBoundaryEquivCocech_def (k : ℕ) :
    iteratedBarBoundaryEquivCocech B₁ B₂ M₀ k =
      (iteratedBarBoundaryEquiv B₁ B₂ M₀ k).trans (cocechBoundaryEquiv (B₁ ⊕ B₂) M₀ k).symm :=
  rfl

@[simp, grind =] lemma cocechBoundaryEquiv_iteratedBarBoundaryEquivCocech (k : ℕ)
    (z : iteratedBarBoundary B₁ B₂ M₀ k) :
    cocechBoundaryEquiv (B₁ ⊕ B₂) M₀ k (iteratedBarBoundaryEquivCocech B₁ B₂ M₀ k z) =
      iteratedBarBoundaryEquiv B₁ B₂ M₀ k z :=
  (cocechBoundaryEquiv (B₁ ⊕ B₂) M₀ k).apply_symm_apply _

end BarAndCocechSpaces

section BoundaryMaps

variable {B₁ B₂ M₀ M₁ M₂ : Type u} (D : CollarDecomposition B₁ B₂ M₀ M₁ M₂)

/-- Bundled recursion constructing `barCylinderPrefixMap` with its seam value. -/
def barCylinderPrefixMapAux :
    (k : ℕ) →
      { f : barCylinderPrefix B₁ M₀ k → D.gluedSpace //
        ∀ x₀ : M₀, f (barCylinderPrefixRight B₁ M₀ k x₀) = D.seamMap x₀ }
  | 0 => ⟨TypePushout.inl D.c₁ D.c₂ ∘ D.leftBoundaryMap, fun _ ↦ rfl⟩
  | k + 1 =>
    let prev := barCylinderPrefixMapAux k
    ⟨TypePushout.desc (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ M₀)
      prev.1 (Sum.elim D.seamMap D.seamMap) prev.2, fun _ ↦ rfl⟩

/-- Canonical boundary map `barCylinderPrefix B₁ M₀ k → D.gluedSpace`. -/
def barCylinderPrefixMap (k : ℕ) : barCylinderPrefix B₁ M₀ k → D.gluedSpace :=
  (barCylinderPrefixMapAux D k).1

lemma barCylinderPrefixMap_def (k : ℕ) :
    barCylinderPrefixMap D k = (barCylinderPrefixMapAux D k).1 := rfl

@[simp, grind =] lemma barCylinderPrefixMap_zero (s : B₁ ⊕ M₀) :
    barCylinderPrefixMap D 0 s = TypePushout.inl D.c₁ D.c₂ (D.leftBoundaryMap s) := rfl

@[simp, grind =] lemma barCylinderPrefixMap_succ_inl (k : ℕ) (w : barCylinderPrefix B₁ M₀ k) :
    barCylinderPrefixMap D (k + 1)
      (TypePushout.inl (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ M₀) w) =
      barCylinderPrefixMap D k w := rfl

@[simp, grind =] lemma barCylinderPrefixMap_succ_inr (k : ℕ) (s : M₀ ⊕ M₀) :
    barCylinderPrefixMap D (k + 1)
      (TypePushout.inr (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ M₀) s) =
      Sum.elim D.seamMap D.seamMap s := rfl

@[simp, grind =] lemma barCylinderPrefixMap_right (k : ℕ) (x₀ : M₀) :
    barCylinderPrefixMap D k (barCylinderPrefixRight B₁ M₀ k x₀) = D.seamMap x₀ :=
  (barCylinderPrefixMapAux D k).2 x₀

/-- Canonical boundary map `iteratedBarBoundary B₁ B₂ M₀ k → D.gluedSpace`. -/
def iteratedBarBoundaryMap (k : ℕ) : iteratedBarBoundary B₁ B₂ M₀ k → D.gluedSpace :=
  TypePushout.desc (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ B₂)
    (barCylinderPrefixMap D k) (TypePushout.inr D.c₁ D.c₂ ∘ D.rightBoundaryMap)
    (fun x₀ ↦ (barCylinderPrefixMap_right D k x₀).trans (D.seamMap_eq_inr x₀))

lemma iteratedBarBoundaryMap_def (k : ℕ) :
    iteratedBarBoundaryMap D k =
      TypePushout.desc (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ B₂)
        (barCylinderPrefixMap D k) (TypePushout.inr D.c₁ D.c₂ ∘ D.rightBoundaryMap)
        (fun x₀ ↦ (barCylinderPrefixMap_right D k x₀).trans (D.seamMap_eq_inr x₀)) := rfl

@[simp, grind =] lemma iteratedBarBoundaryMap_inl (k : ℕ) (z : barCylinderPrefix B₁ M₀ k) :
    iteratedBarBoundaryMap D k
      (TypePushout.inl (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ B₂) z) =
      barCylinderPrefixMap D k z := rfl

@[simp, grind =] lemma iteratedBarBoundaryMap_inr (k : ℕ) (s : M₀ ⊕ B₂) :
    iteratedBarBoundaryMap D k
      (TypePushout.inr (barCylinderPrefixRight B₁ M₀ k) (Sum.inl : M₀ → M₀ ⊕ B₂) s) =
      TypePushout.inr D.c₁ D.c₂ (D.rightBoundaryMap s) := rfl

/-- Bundled recursion constructing `cocechNerveBoundaryMap` with its exterior value. -/
def cocechNerveBoundaryMapAux :
    (k : ℕ) →
      { f : cocechBoundary (B₁ ⊕ B₂) M₀ k → D.gluedSpace //
        ∀ b : B₁ ⊕ B₂, f (cocechAugmentation (B₁ ⊕ B₂) M₀ k b) = D.exteriorBoundaryMap b }
  | 0 => ⟨D.seamBoundaryMap, fun _ ↦ rfl⟩
  | k + 1 =>
    let prev := cocechNerveBoundaryMapAux k
    ⟨TypePushout.desc (cocechAugmentation (B₁ ⊕ B₂) M₀ k)
      (Sum.inl : B₁ ⊕ B₂ → (B₁ ⊕ B₂) ⊕ M₀) prev.1 D.seamBoundaryMap prev.2, fun _ ↦ rfl⟩

/-- Canonical boundary map `cocechBoundary (B₁ ⊕ B₂) M₀ k → D.gluedSpace`. -/
def cocechNerveBoundaryMap (k : ℕ) : cocechBoundary (B₁ ⊕ B₂) M₀ k → D.gluedSpace :=
  (cocechNerveBoundaryMapAux D k).1

lemma cocechNerveBoundaryMap_def (k : ℕ) :
    cocechNerveBoundaryMap D k = (cocechNerveBoundaryMapAux D k).1 := rfl

@[simp, grind =] lemma cocechNerveBoundaryMap_zero (s : (B₁ ⊕ B₂) ⊕ M₀) :
    cocechNerveBoundaryMap D 0 s = D.seamBoundaryMap s := rfl

@[simp, grind =] lemma cocechNerveBoundaryMap_succ_inl (k : ℕ)
    (w : cocechBoundary (B₁ ⊕ B₂) M₀ k) :
    cocechNerveBoundaryMap D (k + 1)
      (TypePushout.inl (cocechAugmentation (B₁ ⊕ B₂) M₀ k)
        (Sum.inl : B₁ ⊕ B₂ → (B₁ ⊕ B₂) ⊕ M₀) w) = cocechNerveBoundaryMap D k w := rfl

@[simp, grind =] lemma cocechNerveBoundaryMap_succ_inr (k : ℕ) (s : (B₁ ⊕ B₂) ⊕ M₀) :
    cocechNerveBoundaryMap D (k + 1)
      (TypePushout.inr (cocechAugmentation (B₁ ⊕ B₂) M₀ k)
        (Sum.inl : B₁ ⊕ B₂ → (B₁ ⊕ B₂) ⊕ M₀) s) = D.seamBoundaryMap s := rfl

@[simp, grind =] lemma cocechNerveBoundaryMap_augmentation (k : ℕ) (b : B₁ ⊕ B₂) :
    cocechNerveBoundaryMap D k (cocechAugmentation (B₁ ⊕ B₂) M₀ k b) =
      D.exteriorBoundaryMap b := (cocechNerveBoundaryMapAux D k).2 b

private lemma barCylinderPrefixMap_eq_comp_equiv :
    ∀ (k : ℕ) (z : barCylinderPrefix B₁ M₀ k),
      Sum.elim (TypePushout.inl D.c₁ D.c₂ ∘ D.b₁) (fun p : Fin (k + 1) × M₀ ↦ D.seamMap p.2)
        (barCylinderPrefixEquiv B₁ M₀ k z) = barCylinderPrefixMap D k z
  | 0, .inl _ | 0, .inr _ => rfl
  | k + 1, z => by
    refine Quot.inductionOn z fun s ↦ ?_
    rcases s with w | (x₀ | x₀)
    · have ih := barCylinderPrefixMap_eq_comp_equiv k w
      change Sum.elim (TypePushout.inl D.c₁ D.c₂ ∘ D.b₁) (fun p : Fin (k + 2) × M₀ ↦ D.seamMap p.2)
        (sumSnocEquiv B₁ M₀ k (Sum.inl (barCylinderPrefixEquiv B₁ M₀ k w))) =
        barCylinderPrefixMap D k w
      rcases h : barCylinderPrefixEquiv B₁ M₀ k w with b₁ | ⟨j, y₀⟩ <;> (rw [h] at ih; exact ih)
    · change Sum.elim (TypePushout.inl D.c₁ D.c₂ ∘ D.b₁) (fun p : Fin (k + 2) × M₀ ↦ D.seamMap p.2)
        (sumSnocEquiv B₁ M₀ k (Sum.inl (barCylinderPrefixEquiv B₁ M₀ k
          (barCylinderPrefixRight B₁ M₀ k x₀)))) = D.seamMap x₀
      rw [barCylinderPrefixEquiv_apply_right B₁ M₀ k x₀]; rfl
    · rfl

/-- Under `iteratedBarBoundaryEquiv`, `CollarDecomposition.multiSeamBoundaryMap` agrees with the
intrinsic recursive pushout boundary map `iteratedBarBoundaryMap`. -/
theorem multiSeamBoundaryMap_comp_iteratedBarBoundaryEquiv (k : ℕ)
    (z : iteratedBarBoundary B₁ B₂ M₀ k) :
    D.multiSeamBoundaryMap k (iteratedBarBoundaryEquiv B₁ B₂ M₀ k z) =
      iteratedBarBoundaryMap D k z := by
  refine Quot.inductionOn z fun s ↦ ?_
  rcases s with w | (x₀ | b₂)
  · have hw := barCylinderPrefixMap_eq_comp_equiv D k w
    change D.multiSeamBoundaryMap k (sumSwapRightEquiv B₁ (Fin (k + 1) × M₀) B₂
      (Sum.inl (barCylinderPrefixEquiv B₁ M₀ k w))) = barCylinderPrefixMap D k w
    rcases h : barCylinderPrefixEquiv B₁ M₀ k w with b₁ | ⟨j, y₀⟩ <;> (rw [h] at hw; exact hw)
  · change D.multiSeamBoundaryMap k (sumSwapRightEquiv B₁ (Fin (k + 1) × M₀) B₂
      (Sum.inl (barCylinderPrefixEquiv B₁ M₀ k (barCylinderPrefixRight B₁ M₀ k x₀)))) =
      TypePushout.inr D.c₁ D.c₂ (D.c₂ x₀)
    rw [barCylinderPrefixEquiv_apply_right B₁ M₀ k x₀]; exact D.seamMap_eq_inr x₀
  · rfl

/-- Under `cocechBoundaryEquiv`, `CollarDecomposition.multiSeamBoundaryMap` agrees with the
intrinsic recursive co-Čech boundary map `cocechNerveBoundaryMap`. -/
theorem multiSeamBoundaryMap_comp_cocechBoundaryEquiv :
    ∀ (k : ℕ) (z : cocechBoundary (B₁ ⊕ B₂) M₀ k),
      D.multiSeamBoundaryMap k (cocechBoundaryEquiv (B₁ ⊕ B₂) M₀ k z) =
        cocechNerveBoundaryMap D k z
  | 0, .inl _ | 0, .inr _ => rfl
  | k + 1, z => by
    refine Quot.inductionOn z fun s ↦ ?_
    rcases s with w | (b | x₀)
    · have ih := multiSeamBoundaryMap_comp_cocechBoundaryEquiv k w
      change D.multiSeamBoundaryMap (k + 1) (sumSnocEquiv (B₁ ⊕ B₂) M₀ k
        (Sum.inl (cocechBoundaryEquiv (B₁ ⊕ B₂) M₀ k w))) = cocechNerveBoundaryMap D k w
      rcases h : cocechBoundaryEquiv (B₁ ⊕ B₂) M₀ k w with b₀ | ⟨j, y₀⟩ <;> (rw [h] at ih; exact ih)
    · change D.multiSeamBoundaryMap (k + 1) (sumSnocEquiv (B₁ ⊕ B₂) M₀ k
        (Sum.inl (cocechBoundaryEquiv (B₁ ⊕ B₂) M₀ k (cocechAugmentation (B₁ ⊕ B₂) M₀ k b)))) =
        D.exteriorBoundaryMap b
      rw [cocechBoundaryEquiv_augmentation (B₁ ⊕ B₂) M₀ k b]; rfl
    · rfl

/-- Commutativity of `iteratedBarBoundaryEquivCocech` over $D.\mathrm{gluedSpace}$ between the
co-Čech nerve boundary map and the iterated bar boundary map. -/
theorem cocechNerveBoundaryMap_comp_iteratedBarBoundaryEquivCocech (k : ℕ) :
    cocechNerveBoundaryMap D k ∘ iteratedBarBoundaryEquivCocech B₁ B₂ M₀ k =
      iteratedBarBoundaryMap D k := by
  funext z
  rw [Function.comp_apply, ← multiSeamBoundaryMap_comp_cocechBoundaryEquiv D k
    (iteratedBarBoundaryEquivCocech B₁ B₂ M₀ k z),
    cocechBoundaryEquiv_iteratedBarBoundaryEquivCocech,
    multiSeamBoundaryMap_comp_iteratedBarBoundaryEquiv]

end BoundaryMaps

section InjectiveCollar

variable {B₁ B₂ M₀ M₁ M₂ : Type u}

/-- Propositional mixin asserting that both piece boundary maps $B_1 \oplus M_0 \to M_1$ and
$M_0 \oplus B_2 \to M_2$ of a combinatorial collar decomposition are injective. -/
class IsInjectiveCollarDecomposition (D : CollarDecomposition B₁ B₂ M₀ M₁ M₂) : Prop where
  /-- Injectivity of $B_1 \oplus M_0 \to M_1$. -/
  leftBoundaryMap_injective : Function.Injective D.leftBoundaryMap
  /-- Injectivity of $M_0 \oplus B_2 \to M_2$. -/
  rightBoundaryMap_injective : Function.Injective D.rightBoundaryMap

lemma isInjectiveCollarDecomposition_iff (D : CollarDecomposition B₁ B₂ M₀ M₁ M₂) :
    IsInjectiveCollarDecomposition D ↔
      Function.Injective D.leftBoundaryMap ∧ Function.Injective D.rightBoundaryMap :=
  ⟨fun h ↦ ⟨h.leftBoundaryMap_injective, h.rightBoundaryMap_injective⟩, fun ⟨hL, hR⟩ ↦ ⟨hL, hR⟩⟩

private noncomputable def collarGluedNormalForm (D : CollarDecomposition B₁ B₂ M₀ M₁ M₂)
    [hD : IsInjectiveCollarDecomposition D] :
    D.gluedSpace → M₁ ⊕ { m₂ : M₂ // m₂ ∉ Set.range D.c₂ } := by
  classical
  exact TypePushout.desc D.c₁ D.c₂ Sum.inl
    (fun m₂ ↦ if hm : m₂ ∈ Set.range D.c₂ then Sum.inl (D.c₁ hm.choose) else Sum.inr ⟨m₂, hm⟩)
    (fun x₀ ↦ by
      have hm : D.c₂ x₀ ∈ Set.range D.c₂ := ⟨x₀, rfl⟩
      have hx : hm.choose = x₀ := (hD.rightBoundaryMap_injective.comp Sum.inl_injective)
        hm.choose_spec
      simp only [hm, ↓reduceDIte, hx])

/-- In an injective collar decomposition (`IsInjectiveCollarDecomposition D`), the left piece
inclusion $M_1 \to D.\mathrm{gluedSpace}$ is injective. -/
theorem typePushout_inl_injective_of_isInjective {D : CollarDecomposition B₁ B₂ M₀ M₁ M₂}
    [IsInjectiveCollarDecomposition D] : Function.Injective (TypePushout.inl D.c₁ D.c₂) :=
  fun _ _ h ↦ Sum.inl.inj (congrArg (collarGluedNormalForm D) h)

/-- In an injective collar decomposition (`IsInjectiveCollarDecomposition D`), the combined
exterior-plus-seam boundary map $(B_1 \oplus B_2) \oplus M_0 \to D.\mathrm{gluedSpace}$ is
injective. -/
theorem seamBoundaryMap_injective_of_isInjective {D : CollarDecomposition B₁ B₂ M₀ M₁ M₂}
    [hD : IsInjectiveCollarDecomposition D] : Function.Injective D.seamBoundaryMap := by
  have hb₂_not_mem : ∀ b₂ : B₂, D.b₂ b₂ ∉ Set.range D.c₂ := by
    rintro b₂ ⟨x₀, hx₀⟩; exact Sum.inl_ne_inr (hD.rightBoundaryMap_injective hx₀)
  have hcomp : collarGluedNormalForm D ∘ D.seamBoundaryMap =
      Sum.map D.leftBoundaryMap (fun b₂ : B₂ ↦ (⟨D.b₂ b₂, hb₂_not_mem b₂⟩ :
        { m₂ : M₂ // m₂ ∉ Set.range D.c₂ })) ∘ sumSwapRightEquiv B₁ B₂ M₀ := by
    funext s
    rcases s with (b₁ | b₂) | x₀
    · rfl
    · classical
      simp only [Function.comp_apply, CollarDecomposition.seamBoundaryMap_inl,
        CollarDecomposition.exteriorBoundaryMap_inr, collarGluedNormalForm, TypePushout.desc_inr,
        hb₂_not_mem b₂, ↓reduceDIte]; rfl
    · rfl
  have hb₂_inj : Function.Injective (fun b₂ : B₂ ↦ (⟨D.b₂ b₂, hb₂_not_mem b₂⟩ :
      { m₂ : M₂ // m₂ ∉ Set.range D.c₂ })) :=
    fun _ _ h ↦ Sum.inr.inj (hD.rightBoundaryMap_injective (congrArg Subtype.val h))
  exact Function.Injective.of_comp (f := collarGluedNormalForm D) (by
    rw [hcomp]
    exact (hD.leftBoundaryMap_injective.sumMap hb₂_inj).comp (sumSwapRightEquiv B₁ B₂ M₀).injective)

end InjectiveCollar

/-- Concrete nontrivial injective collar decomposition with `Bool` boundary and seam carriers and
`Bool ⊕ Bool` pieces. -/
def boolInjectiveCollarDecomposition :
    CollarDecomposition Bool Bool Bool (Bool ⊕ Bool) (Bool ⊕ Bool) :=
  ⟨Sum.inl, Sum.inr, Sum.inl, Sum.inr⟩

/-- Witness that `boolInjectiveCollarDecomposition` satisfies `IsInjectiveCollarDecomposition`. -/
theorem isInjectiveCollarDecomposition_boolInjective :
    IsInjectiveCollarDecomposition boolInjectiveCollarDecomposition :=
  ⟨fun x y h ↦ by rcases x with a | a <;> rcases y with b | b <;> cases h <;> rfl,
   fun x y h ↦ by rcases x with a | a <;> rcases y with b | b <;> cases h <;> rfl⟩

/-- Concrete nontrivial non-injective collar decomposition on `Bool` where exterior boundary and
seam maps coincide. -/
def boolCollapsedCollarDecomposition : CollarDecomposition Bool Bool Bool Bool Bool :=
  ⟨id, id, id, id⟩

/-- Witness that `boolCollapsedCollarDecomposition` fails `IsInjectiveCollarDecomposition`. -/
theorem not_isInjectiveCollarDecomposition_boolCollapsed :
    ¬ IsInjectiveCollarDecomposition boolCollapsedCollarDecomposition := fun h ↦
  Sum.inl_ne_inr (h.leftBoundaryMap_injective (show
    boolCollapsedCollarDecomposition.leftBoundaryMap (Sum.inl true) =
      boolCollapsedCollarDecomposition.leftBoundaryMap (Sum.inr true) from rfl))

end CombinatorialCollarDecomposition
