module

public import Mathlib.Topology.UnitInterval

/-!
# Topological Open Collars and Asymptotic Frontier Partitions

This module develops topological open collars $c \colon H \times (0, 1) \to X$ modeled on open
product cylinders over arbitrary cross-section topological spaces $H$, functorial collar transport
and orientation reversal, asymptotic left and right adherence boundaries inside the topological
frontier, disjoint collar frontier partitions, compact-Hausdorff frontier decomposition, and
concrete cylinder boundary witnesses on $\mathrm{Bool} \times [0, 1]$.

## Main declarations

- `OpenUnitInterval`: the open real unit interval $(0, 1) \subseteq \mathbb{R}$ equipped with the
  Euclidean subspace topology, midpoint basepoint `OpenUnitInterval.midpoint`, `Inhabited` instance,
  and nontriviality `OpenUnitInterval.instNontrivial`.
- `OpenUnitInterval.symmHomeomorph`: orientation-reversing involutive self-homeomorphism
  $t \mapsto 1 - t$ of `OpenUnitInterval`.
- `OpenUnitInterval.subintervalHomeomorph`: affine rescaling homeomorphism from `OpenUnitInterval`
  onto $(\alpha, \beta) \subseteq (0, 1)$ for $0 \le \alpha < \beta \le 1$, with explicit forward
  formula $(1 - s)\alpha + s\beta$ and inverse $(t - \alpha)/(\beta - \alpha)$.
- `OpenCollar`: universe-polymorphic bundled open topological embedding
  $c \colon H \times (0, 1) \to X$, equipped with `FunLike` coercion, extensionality, and
  functorial constructors `OpenCollar.id`, `OpenCollar.postcomp`, `OpenCollar.mapTarget`,
  `OpenCollar.codRestrict`, and `OpenCollar.dual`.
- `OpenCollar.closureSet`, `OpenCollar.frontierSet`, `OpenCollar.leftBoundary`,
  `OpenCollar.rightBoundary`: collar image closure, topological frontier, and asymptotic adherence
  boundaries $\partial_- c = \bigcap_{\varepsilon > 0} \overline{c(H \times (0, \varepsilon))}$ and
  $\partial_+ c = \bigcap_{\varepsilon > 0} \overline{c(H \times (1 - \varepsilon, 1))}$.
- `OpenCollar.frontierSet_eq_leftBoundary_union_rightBoundary`: when $H$ is compact and $X$ is
  Hausdorff, $\mathrm{fr}_X(\mathrm{im}(c)) = \partial_- c \cup \partial_+ c$.
- `IsCollarBoundaryPartition`: disjoint asymptotic frontier partition
  $\mathrm{fr}_W(S) = \partial_- c_1 \cup \partial_+ c_2$ with
  $\partial_- c_1 \cap \partial_+ c_2 = \emptyset$.
- `unitCylinderCollar`, `isCollarBoundaryPartition_unitCylinder`,
  `not_isCollarBoundaryPartition_univ`: open cylinder collar on `Bool × unitInterval` witnessing
  satisfiability and non-triviality of `IsCollarBoundaryPartition`.
-/

@[expose] public section

/-! ### The Open Unit Interval and Rescaling Homeomorphisms -/

/-- The open real unit interval $(0, 1) \subseteq \mathbb{R}$ equipped with the Euclidean subspace
topology. -/
abbrev OpenUnitInterval : Type := Set.Ioo (0 : ℝ) 1

namespace OpenUnitInterval

/-- Canonical midpoint $1 / 2 \in (0, 1)$ of `OpenUnitInterval`. -/
noncomputable def midpoint : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `OpenUnitInterval.midpoint`. -/
theorem midpoint_def : midpoint = ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

/-- Real coordinate of `OpenUnitInterval.midpoint` equals $1 / 2$. -/
@[simp, grind =] theorem coe_midpoint : (midpoint : ℝ) = 1 / 2 := rfl

/-- `OpenUnitInterval` is inhabited with default point `OpenUnitInterval.midpoint`. -/
noncomputable instance instInhabited : Inhabited OpenUnitInterval := ⟨midpoint⟩

/-- The open unit interval $(0, 1)$ contains at least two distinct points ($1/3 \neq 2/3$). -/
instance instNontrivial : Nontrivial OpenUnitInterval :=
  ⟨⟨⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩, fun h ↦ by
    have hv : (1 / 3 : ℝ) = 2 / 3 := congrArg Subtype.val h
    norm_num at hv⟩⟩

/-- Explicit theorem witness that `OpenUnitInterval` has at least two distinct points. -/
theorem nontrivial : Nontrivial OpenUnitInterval := inferInstance

/-- The subtype coercion `OpenUnitInterval → ℝ` is an open topological embedding. -/
theorem isOpenEmbedding_coe : Topology.IsOpenEmbedding ((↑) : OpenUnitInterval → ℝ) :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- Orientation-reversing self-homeomorphism $\rho(t) = 1 - t$ of `OpenUnitInterval`. -/
def symmHomeomorph : OpenUnitInterval ≃ₜ OpenUnitInterval where
  toFun t := ⟨1 - t.1, sub_pos.mpr t.2.2, sub_lt_self 1 t.2.1⟩
  invFun t := ⟨1 - t.1, sub_pos.mpr t.2.2, sub_lt_self 1 t.2.1⟩
  left_inv t := by ext; ring
  right_inv t := by ext; ring
  continuous_toFun := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

/-- Definitional subtype formula for `OpenUnitInterval.symmHomeomorph` evaluated at $t$. -/
theorem symmHomeomorph_apply_def (t : OpenUnitInterval) :
    symmHomeomorph t = ⟨1 - t.1, sub_pos.mpr t.2.2, sub_lt_self 1 t.2.1⟩ := rfl

/-- Real coordinate formula for `OpenUnitInterval.symmHomeomorph`. -/
@[simp, grind =] theorem coe_symmHomeomorph (t : OpenUnitInterval) :
    (symmHomeomorph t : ℝ) = 1 - (t : ℝ) := rfl

/-- `OpenUnitInterval.symmHomeomorph` equals its own inverse homeomorphism. -/
@[simp, grind =] theorem symmHomeomorph_symm : symmHomeomorph.symm = symmHomeomorph := rfl

/-- Applying `OpenUnitInterval.symmHomeomorph` twice returns the original parameter. -/
@[simp, grind =] theorem symmHomeomorph_symmHomeomorph (t : OpenUnitInterval) :
    symmHomeomorph (symmHomeomorph t) = t := by ext; simp

/-- `OpenUnitInterval.symmHomeomorph` is an involution on `OpenUnitInterval`. -/
theorem involutive_symmHomeomorph : Function.Involutive symmHomeomorph :=
  symmHomeomorph_symmHomeomorph

/-- Affine rescaling homeomorphism $\sigma_{\alpha, \beta} \colon (0, 1) \xrightarrow{\sim}
(\alpha, \beta)$ onto the open subinterval $(\alpha, \beta) \subseteq (0, 1)$ for real numbers
$0 \le \alpha < \beta \le 1$, with explicit inverse $t \mapsto (t - \alpha)/(\beta - \alpha)$. -/
noncomputable def subintervalHomeomorph (α β : ℝ) (h0 : 0 ≤ α) (hαβ : α < β) (h1 : β ≤ 1) :
    OpenUnitInterval ≃ₜ {t : OpenUnitInterval // α < (t : ℝ) ∧ (t : ℝ) < β} where
  toFun s :=
    ⟨⟨(1 - s.1) * α + s.1 * β,
      ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩⟩,
      ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩⟩
  invFun t :=
    ⟨((t.1 : ℝ) - α) / (β - α),
      ⟨div_pos (sub_pos.mpr t.2.1) (sub_pos.mpr hαβ),
        (div_lt_one (sub_pos.mpr hαβ)).mpr (by linarith [t.2.2])⟩⟩
  left_inv s := by
    ext
    have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
    dsimp; field_simp; ring
  right_inv t := by
    ext
    have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
    dsimp; field_simp; ring
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _) _
  continuous_invFun := Continuous.subtype_mk
    (((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).div_const _) _

/-- Real coordinate formula for `OpenUnitInterval.subintervalHomeomorph`. -/
@[simp, grind =] theorem coe_subintervalHomeomorph (α β : ℝ) (h0 : 0 ≤ α) (hαβ : α < β)
    (h1 : β ≤ 1) (s : OpenUnitInterval) :
    ((subintervalHomeomorph α β h0 hαβ h1 s : OpenUnitInterval) : ℝ) =
      (1 - (s : ℝ)) * α + (s : ℝ) * β := rfl

/-- Real coordinate formula for the inverse of `OpenUnitInterval.subintervalHomeomorph`. -/
@[simp, grind =] theorem coe_subintervalHomeomorph_symm (α β : ℝ) (h0 : 0 ≤ α) (hαβ : α < β)
    (h1 : β ≤ 1) (t : {t : OpenUnitInterval // α < (t : ℝ) ∧ (t : ℝ) < β}) :
    ((subintervalHomeomorph α β h0 hαβ h1).symm t : ℝ) =
      (((t : OpenUnitInterval) : ℝ) - α) / (β - α) := rfl

/-- Composing `OpenUnitInterval.subintervalHomeomorph` with the open subtype inclusion into
`OpenUnitInterval` gives an open topological embedding $(0, 1) \to (0, 1)$. -/
theorem isOpenEmbedding_subinterval (α β : ℝ) (h0 : 0 ≤ α) (hαβ : α < β) (h1 : β ≤ 1) :
    Topology.IsOpenEmbedding
      (fun s : OpenUnitInterval ↦ (subintervalHomeomorph α β h0 hαβ h1 s : OpenUnitInterval)) := by
  have hopen : IsOpen {t : OpenUnitInterval | α < (t : ℝ) ∧ (t : ℝ) < β} :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  exact hopen.isOpenEmbedding_subtypeVal.comp (subintervalHomeomorph α β h0 hαβ h1).isOpenEmbedding

end OpenUnitInterval

/-! ### Topological Open Collars and Functorial Operations -/

section OpenCollars

universe u v w z

/-- An open collar modeled on a cross-section topological space $H$ inside an ambient topological
space $X$, consisting of an open topological embedding $c \colon H \times (0, 1) \to X$. -/
structure OpenCollar (H : Type u) (X : Type v)
    [TopologicalSpace H] [TopologicalSpace X] : Type (max u v) where
  /-- Underlying open cylinder map $H \times (0, 1) \to X$. -/
  toFun : H × OpenUnitInterval → X
  /-- Open-embedding property of `OpenCollar.toFun`. -/
  isOpenEmbedding_toFun : Topology.IsOpenEmbedding toFun

namespace OpenCollar

section Basic

variable {H : Type u} {X : Type v} [TopologicalSpace H] [TopologicalSpace X]

/-- `FunLike` coercion evaluating an `OpenCollar` on points of $H \times (0, 1)$. -/
instance instFunLike : FunLike (OpenCollar H X) (H × OpenUnitInterval) X where
  coe c := c.toFun
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; congr

/-- The `toFun` field of an `OpenCollar` agrees with its `FunLike` coercion. -/
@[simp, grind =] theorem toFun_eq_coe (c : OpenCollar H X) : c.toFun = c := rfl

/-- Coercing `OpenCollar.mk f hf` to a function recovers `f`. -/
@[simp, grind =] theorem coe_mk (f : H × OpenUnitInterval → X) (hf : Topology.IsOpenEmbedding f) :
    ⇑(⟨f, hf⟩ : OpenCollar H X) = f := rfl

/-- Two open collars with the same underlying map on $H \times (0, 1)$ coincide. -/
@[ext (iff := false)]
theorem ext {c₁ c₂ : OpenCollar H X} (h : ∀ p : H × OpenUnitInterval, c₁ p = c₂ p) :
    c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

/-- Two open collars are equal if and only if they agree pointwise on $H \times (0, 1)$. -/
theorem ext_iff {c₁ c₂ : OpenCollar H X} :
    c₁ = c₂ ↔ ∀ p : H × OpenUnitInterval, c₁ p = c₂ p :=
  DFunLike.ext_iff

/-- Every open collar is an open topological embedding $H \times (0, 1) \to X$. -/
theorem isOpenEmbedding (c : OpenCollar H X) : Topology.IsOpenEmbedding c :=
  c.isOpenEmbedding_toFun

/-- Every open collar is continuous. -/
theorem continuous (c : OpenCollar H X) : Continuous c := c.isOpenEmbedding.continuous

/-- Every open collar is injective. -/
theorem injective (c : OpenCollar H X) : Function.Injective c := c.isOpenEmbedding.injective

/-- Injectivity equivalence $c(p) = c(q) \iff p = q$ for an open collar. -/
@[simp, grind =] theorem apply_eq_apply_iff (c : OpenCollar H X) {p q : H × OpenUnitInterval} :
    c p = c q ↔ p = q := c.injective.eq_iff

/-- Every open collar is an open map. -/
theorem isOpenMap (c : OpenCollar H X) : IsOpenMap c := c.isOpenEmbedding.isOpenMap

/-- The image $\mathrm{im}(c)$ of any open collar is an open subset of the ambient space $X$. -/
theorem isOpen_range (c : OpenCollar H X) : IsOpen (Set.range c) :=
  c.isOpenEmbedding.isOpen_range

end Basic

section Constructors

/-- Identity open collar $\mathrm{id}_H \colon H \times (0, 1) \to H \times (0, 1)$ on the product
cylinder over $H$. -/
def id (H : Type u) [TopologicalSpace H] : OpenCollar H (H × OpenUnitInterval) where
  toFun := _root_.id
  isOpenEmbedding_toFun := .id

/-- Definitional unfolding of `OpenCollar.id` as the identity map on $H \times (0, 1)$. -/
theorem id_def (H : Type u) [TopologicalSpace H] :
    ⇑(OpenCollar.id H) = (_root_.id : H × OpenUnitInterval → H × OpenUnitInterval) := rfl

/-- Pointwise evaluation of `OpenCollar.id`. -/
@[simp, grind =] theorem id_apply {H : Type u} [TopologicalSpace H] (p : H × OpenUnitInterval) :
    OpenCollar.id H p = p := rfl

/-- The image of `OpenCollar.id H` is the entire product cylinder $H \times (0, 1)$. -/
@[simp, grind =] theorem range_id (H : Type u) [TopologicalSpace H] :
    Set.range (OpenCollar.id H) = Set.univ := Set.range_id

variable {H : Type u} {X : Type v} {Y : Type w} {Z : Type z}
  [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Postcomposition $(f \circ c)(p) = f(c(p))$ of an open collar $c \colon H \times (0, 1) \to X$
along an open topological embedding $f \colon X \to Y$. -/
def postcomp (c : OpenCollar H X) {f : X → Y} (hf : Topology.IsOpenEmbedding f) :
    OpenCollar H Y where
  toFun := f ∘ c
  isOpenEmbedding_toFun := hf.comp c.isOpenEmbedding

/-- Definitional unfolding of `OpenCollar.postcomp` as function composition $f \circ c$. -/
theorem postcomp_def (c : OpenCollar H X) {f : X → Y} (hf : Topology.IsOpenEmbedding f) :
    ⇑(c.postcomp hf) = f ∘ c := rfl

/-- Pointwise evaluation of `OpenCollar.postcomp`. -/
@[simp, grind =] theorem postcomp_apply (c : OpenCollar H X) {f : X → Y}
    (hf : Topology.IsOpenEmbedding f) (p : H × OpenUnitInterval) :
    c.postcomp hf p = f (c p) := rfl

/-- The image of `c.postcomp hf` is $f(\mathrm{im}(c))$. -/
@[simp, grind =] theorem range_postcomp (c : OpenCollar H X) {f : X → Y}
    (hf : Topology.IsOpenEmbedding f) :
    Set.range (c.postcomp hf) = f '' Set.range c := Set.range_comp f c

/-- Homeomorphism transport $(e \circ c)(p) = e(c(p))$ of an open collar along an ambient
homeomorphism $e \colon X \xrightarrow{\sim} Y$. -/
def mapTarget (c : OpenCollar H X) (e : X ≃ₜ Y) : OpenCollar H Y :=
  c.postcomp e.isOpenEmbedding

/-- Definitional unfolding of `OpenCollar.mapTarget` via `OpenCollar.postcomp`. -/
theorem mapTarget_def (c : OpenCollar H X) (e : X ≃ₜ Y) :
    c.mapTarget e = c.postcomp e.isOpenEmbedding := rfl

/-- Pointwise evaluation of `OpenCollar.mapTarget`. -/
@[simp, grind =] theorem mapTarget_apply (c : OpenCollar H X) (e : X ≃ₜ Y)
    (p : H × OpenUnitInterval) : c.mapTarget e p = e (c p) := rfl

/-- Transporting an open collar along `Homeomorph.refl X` returns the original open collar. -/
@[simp, grind =] theorem mapTarget_id (c : OpenCollar H X) :
    c.mapTarget (Homeomorph.refl X) = c := by ext p; rfl

/-- Transporting an open collar sequentially along $e_1$ and $e_2$ equals transporting along
`e₁.trans e₂`. -/
@[simp, grind =] theorem mapTarget_trans (c : OpenCollar H X) (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    (c.mapTarget e₁).mapTarget e₂ = c.mapTarget (e₁.trans e₂) := by ext p; rfl

/-- The image of `c.mapTarget e` is $e(\mathrm{im}(c))$. -/
@[simp, grind =] theorem range_mapTarget (c : OpenCollar H X) (e : X ≃ₜ Y) :
    Set.range (c.mapTarget e) = e '' Set.range c := Set.range_comp e c

/-- Codomain restriction $c|^U \colon H \times (0, 1) \to U$ of an open collar into an open subset
$U \subseteq X$ containing $\mathrm{im}(c)$. -/
def codRestrict (c : OpenCollar H X) {U : Set X} (hU : IsOpen U) (hsub : Set.range c ⊆ U) :
    OpenCollar H U where
  toFun p := ⟨c p, hsub ⟨p, rfl⟩⟩
  isOpenEmbedding_toFun :=
    Topology.IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal c.isOpenEmbedding

/-- Definitional unfolding of `OpenCollar.codRestrict`. -/
theorem codRestrict_def (c : OpenCollar H X) {U : Set X} (hU : IsOpen U)
    (hsub : Set.range c ⊆ U) :
    ⇑(c.codRestrict hU hsub) = fun p ↦ (⟨c p, hsub ⟨p, rfl⟩⟩ : U) := rfl

/-- Subtype-valued evaluation formula for `OpenCollar.codRestrict`. -/
theorem codRestrict_apply (c : OpenCollar H X) {U : Set X} (hU : IsOpen U)
    (hsub : Set.range c ⊆ U) (p : H × OpenUnitInterval) :
    c.codRestrict hU hsub p = ⟨c p, hsub ⟨p, rfl⟩⟩ := rfl

/-- Ambient value formula for `OpenCollar.codRestrict`. -/
@[simp, grind =] theorem coe_codRestrict_apply (c : OpenCollar H X) {U : Set X} (hU : IsOpen U)
    (hsub : Set.range c ⊆ U) (p : H × OpenUnitInterval) :
    (c.codRestrict hU hsub p : X) = c p := rfl

/-- Postcomposing `c.codRestrict hU hsub` with the open subtype inclusion $U \hookrightarrow X$
recovers $c$. -/
@[simp, grind =] theorem postcomp_subtypeVal_codRestrict (c : OpenCollar H X) {U : Set X}
    (hU : IsOpen U) (hsub : Set.range c ⊆ U) :
    (c.codRestrict hU hsub).postcomp hU.isOpenEmbedding_subtypeVal = c := by ext p; rfl

/-- The image of `c.codRestrict hU hsub` in $U$ is the preimage of $\mathrm{im}(c)$ under the
subtype inclusion $U \hookrightarrow X$. -/
@[simp, grind =] theorem range_codRestrict (c : OpenCollar H X) {U : Set X} (hU : IsOpen U)
    (hsub : Set.range c ⊆ U) :
    Set.range (c.codRestrict hU hsub) = ((↑) : U → X) ⁻¹' Set.range c := by
  ext ⟨x, hx⟩; simp [Subtype.ext_iff]

/-- Dual orientation-reversed open collar $c^{\mathrm{op}}(h, t) = c(h, 1 - t)$. -/
def dual (c : OpenCollar H X) : OpenCollar H X where
  toFun := c ∘ ((Homeomorph.refl H).prodCongr OpenUnitInterval.symmHomeomorph)
  isOpenEmbedding_toFun :=
    c.isOpenEmbedding.comp
      ((Homeomorph.refl H).prodCongr OpenUnitInterval.symmHomeomorph).isOpenEmbedding

/-- Definitional unfolding of `OpenCollar.dual`. -/
theorem dual_def (c : OpenCollar H X) :
    ⇑c.dual = fun p : H × OpenUnitInterval ↦ c (p.1, OpenUnitInterval.symmHomeomorph p.2) := rfl

/-- Pointwise evaluation of `OpenCollar.dual`. -/
@[simp, grind =] theorem dual_apply (c : OpenCollar H X) (p : H × OpenUnitInterval) :
    c.dual p = c (p.1, OpenUnitInterval.symmHomeomorph p.2) := rfl

/-- Reversing orientation twice recovers the original open collar:
$(c^{\mathrm{op}})^{\mathrm{op}} = c$. -/
@[simp, grind =] theorem dual_dual (c : OpenCollar H X) : c.dual.dual = c := by
  ext ⟨h, t⟩; simp

/-- Orientation reversal is injective on open collars: $c_1^{\mathrm{op}} = c_2^{\mathrm{op}}
\iff c_1 = c_2$. -/
@[simp, grind =] theorem dual_inj {c₁ c₂ : OpenCollar H X} : c₁.dual = c₂.dual ↔ c₁ = c₂ :=
  ⟨fun h ↦ by simpa using congrArg dual h, congrArg dual⟩

/-- Orientation reversal preserves the collar image: $\mathrm{im}(c^{\mathrm{op}}) =
\mathrm{im}(c)$. -/
@[simp, grind =] theorem range_dual (c : OpenCollar H X) : Set.range c.dual = Set.range c := by
  ext y
  refine ⟨?_, ?_⟩ <;> rintro ⟨⟨h, t⟩, rfl⟩
  · exact ⟨(h, OpenUnitInterval.symmHomeomorph t), rfl⟩
  · exact ⟨(h, OpenUnitInterval.symmHomeomorph t), by simp⟩

/-- Orientation reversal commutes with ambient homeomorphism transport `OpenCollar.mapTarget`. -/
@[simp, grind =] theorem mapTarget_dual (c : OpenCollar H X) (e : X ≃ₜ Y) :
    (c.mapTarget e).dual = c.dual.mapTarget e := by ext p; rfl

end Constructors

/-! ### Asymptotic Collar Boundaries and Frontier Decomposition -/

section Boundaries

variable {H : Type u} {X : Type v} {Y : Type w}
  [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y]

/-- Topological closure $\overline{\mathrm{im}(c)}$ of the image of an open collar in $X$. -/
def closureSet (c : OpenCollar H X) : Set X := closure (Set.range c)

/-- Definitional unfolding of `OpenCollar.closureSet`. -/
theorem closureSet_def (c : OpenCollar H X) : c.closureSet = closure (Set.range c) := rfl

/-- Membership characterization for `OpenCollar.closureSet`. -/
@[simp, grind =] theorem mem_closureSet_iff (c : OpenCollar H X) {x : X} :
    x ∈ c.closureSet ↔ x ∈ closure (Set.range c) := Iff.rfl

/-- Topological frontier $\mathrm{fr}_X(\mathrm{im}(c))$ of the image of an open collar in $X$. -/
def frontierSet (c : OpenCollar H X) : Set X := frontier (Set.range c)

/-- Definitional unfolding of `OpenCollar.frontierSet`. -/
theorem frontierSet_def (c : OpenCollar H X) : c.frontierSet = frontier (Set.range c) := rfl

/-- Membership characterization for `OpenCollar.frontierSet`. -/
@[simp, grind =] theorem mem_frontierSet_iff (c : OpenCollar H X) {x : X} :
    x ∈ c.frontierSet ↔ x ∈ frontier (Set.range c) := Iff.rfl

/-- Orientation reversal preserves the collar closure:
$\overline{\mathrm{im}(c^{\mathrm{op}})} = \overline{\mathrm{im}(c)}$. -/
@[simp, grind =] theorem closureSet_dual (c : OpenCollar H X) :
    c.dual.closureSet = c.closureSet := by simp [closureSet_def]

/-- Orientation reversal preserves the collar frontier:
$\mathrm{fr}_X(\mathrm{im}(c^{\mathrm{op}})) = \mathrm{fr}_X(\mathrm{im}(c))$. -/
@[simp, grind =] theorem frontierSet_dual (c : OpenCollar H X) :
    c.dual.frontierSet = c.frontierSet := by simp [frontierSet_def]

/-- Because an open collar has open image, its topological frontier equals its closure minus its
range: $\mathrm{fr}_X(\mathrm{im}(c)) = \overline{\mathrm{im}(c)} \setminus \mathrm{im}(c)$. -/
theorem frontierSet_eq_closureSet_diff_range (c : OpenCollar H X) :
    c.frontierSet = c.closureSet \ Set.range c :=
  c.isOpen_range.frontier_eq

/-- The image and frontier of an open collar are disjoint. -/
theorem disjoint_range_frontierSet (c : OpenCollar H X) :
    Disjoint (Set.range c) c.frontierSet := by
  rw [frontierSet_eq_closureSet_diff_range]
  exact disjoint_sdiff_self_right

/-- The union of the range and frontier of an open collar equals its closure. -/
theorem range_union_frontierSet (c : OpenCollar H X) :
    Set.range c ∪ c.frontierSet = c.closureSet := by
  rw [frontierSet_eq_closureSet_diff_range, closureSet_def, Set.union_sdiff_cancel subset_closure]

/-- Ambient homeomorphism transport commutes with `OpenCollar.closureSet`. -/
@[simp, grind =] theorem closureSet_mapTarget (c : OpenCollar H X) (e : X ≃ₜ Y) :
    (c.mapTarget e).closureSet = e '' c.closureSet := by
  rw [closureSet_def, closureSet_def, range_mapTarget, e.image_closure]

/-- Ambient homeomorphism transport commutes with `OpenCollar.frontierSet`. -/
@[simp, grind =] theorem frontierSet_mapTarget (c : OpenCollar H X) (e : X ≃ₜ Y) :
    (c.mapTarget e).frontierSet = e '' c.frontierSet := by
  rw [frontierSet_def, frontierSet_def, range_mapTarget, e.image_frontier]

/-- Left asymptotic boundary $\partial_- c = \bigcap_{\varepsilon > 0}
\overline{c(H \times (0, \varepsilon))}$ of an open collar $c$. -/
def leftBoundary (c : OpenCollar H X) : Set X :=
  ⋂ ε : Set.Ioi (0 : ℝ), closure (c '' {p : H × OpenUnitInterval | (p.2 : ℝ) < (ε : ℝ)})

/-- Definitional unfolding of `OpenCollar.leftBoundary`. -/
theorem leftBoundary_def (c : OpenCollar H X) :
    c.leftBoundary =
      ⋂ ε : Set.Ioi (0 : ℝ), closure (c '' {p : H × OpenUnitInterval | (p.2 : ℝ) < (ε : ℝ)}) :=
  rfl

/-- Right asymptotic boundary $\partial_+ c = \bigcap_{\varepsilon > 0}
\overline{c(H \times (1 - \varepsilon, 1))}$ of an open collar $c$. -/
def rightBoundary (c : OpenCollar H X) : Set X :=
  ⋂ ε : Set.Ioi (0 : ℝ), closure (c '' {p : H × OpenUnitInterval | 1 - (ε : ℝ) < (p.2 : ℝ)})

/-- Definitional unfolding of `OpenCollar.rightBoundary`. -/
theorem rightBoundary_def (c : OpenCollar H X) :
    c.rightBoundary =
      ⋂ ε : Set.Ioi (0 : ℝ),
        closure (c '' {p : H × OpenUnitInterval | 1 - (ε : ℝ) < (p.2 : ℝ)}) :=
  rfl

/-- Membership characterization for `OpenCollar.leftBoundary`. -/
@[simp, grind =] theorem mem_leftBoundary_iff {c : OpenCollar H X} {x : X} :
    x ∈ c.leftBoundary ↔
      ∀ ε : ℝ, 0 < ε → x ∈ closure (c '' {p : H × OpenUnitInterval | (p.2 : ℝ) < ε}) := by
  simp [leftBoundary_def]

/-- Membership characterization for `OpenCollar.rightBoundary`. -/
@[simp, grind =] theorem mem_rightBoundary_iff {c : OpenCollar H X} {x : X} :
    x ∈ c.rightBoundary ↔
      ∀ ε : ℝ, 0 < ε → x ∈ closure (c '' {p : H × OpenUnitInterval | 1 - ε < (p.2 : ℝ)}) := by
  simp [rightBoundary_def]

/-- The left asymptotic boundary of an open collar is closed in $X$. -/
theorem isClosed_leftBoundary (c : OpenCollar H X) : IsClosed c.leftBoundary :=
  isClosed_iInter fun _ ↦ isClosed_closure

/-- The right asymptotic boundary of an open collar is closed in $X$. -/
theorem isClosed_rightBoundary (c : OpenCollar H X) : IsClosed c.rightBoundary :=
  isClosed_iInter fun _ ↦ isClosed_closure

/-- Orientation reversal maps the left asymptotic boundary to the right asymptotic boundary:
$\partial_-(c^{\mathrm{op}}) = \partial_+ c$. -/
@[simp, grind =] theorem leftBoundary_dual (c : OpenCollar H X) :
    c.dual.leftBoundary = c.rightBoundary := by
  have himg : ∀ ε : ℝ, c.dual '' {p : H × OpenUnitInterval | (p.2 : ℝ) < ε} =
      c '' {q : H × OpenUnitInterval | 1 - ε < (q.2 : ℝ)} := fun ε ↦ by
    ext y; constructor
    · rintro ⟨⟨h, t⟩, ht, rfl⟩
      exact ⟨(h, OpenUnitInterval.symmHomeomorph t), by dsimp at ht ⊢; linarith, rfl⟩
    · rintro ⟨⟨h, t⟩, ht, rfl⟩
      exact ⟨(h, OpenUnitInterval.symmHomeomorph t), by dsimp at ht ⊢; linarith, by simp⟩
  ext x; simp only [mem_leftBoundary_iff, mem_rightBoundary_iff, himg]

/-- Orientation reversal maps the right asymptotic boundary to the left asymptotic boundary:
$\partial_+(c^{\mathrm{op}}) = \partial_- c$. -/
@[simp, grind =] theorem rightBoundary_dual (c : OpenCollar H X) :
    c.dual.rightBoundary = c.leftBoundary := by
  rw [← leftBoundary_dual, dual_dual]

/-- Ambient homeomorphism transport commutes with `OpenCollar.leftBoundary`. -/
@[simp, grind =] theorem leftBoundary_mapTarget (c : OpenCollar H X) (e : X ≃ₜ Y) :
    (c.mapTarget e).leftBoundary = e '' c.leftBoundary := by
  ext y; constructor
  · intro hy
    refine ⟨e.symm y, mem_leftBoundary_iff.mpr fun ε hε ↦ ?_, e.apply_symm_apply y⟩
    have hmem := mem_leftBoundary_iff.mp hy ε hε
    have himg : (c.mapTarget e) '' {p : H × OpenUnitInterval | (p.2 : ℝ) < ε} =
        e '' (c '' {p : H × OpenUnitInterval | (p.2 : ℝ) < ε}) := by ext z; simp [Set.mem_image]
    rw [himg, ← e.image_closure] at hmem
    rcases hmem with ⟨x, hx, rfl⟩; simpa using hx
  · rintro ⟨x, hx, rfl⟩
    refine mem_leftBoundary_iff.mpr fun ε hε ↦ ?_
    have himg : (c.mapTarget e) '' {p : H × OpenUnitInterval | (p.2 : ℝ) < ε} =
        e '' (c '' {p : H × OpenUnitInterval | (p.2 : ℝ) < ε}) := by ext z; simp [Set.mem_image]
    rw [himg, ← e.image_closure]
    exact ⟨x, mem_leftBoundary_iff.mp hx ε hε, rfl⟩

/-- Ambient homeomorphism transport commutes with `OpenCollar.rightBoundary`. -/
@[simp, grind =] theorem rightBoundary_mapTarget (c : OpenCollar H X) (e : X ≃ₜ Y) :
    (c.mapTarget e).rightBoundary = e '' c.rightBoundary := by
  rw [← leftBoundary_dual, mapTarget_dual, leftBoundary_mapTarget, leftBoundary_dual]

/-- Every point of the left asymptotic boundary $\partial_- c$ lies in the topological frontier
$\mathrm{fr}_X(\mathrm{im}(c))$. -/
theorem leftBoundary_subset_frontierSet (c : OpenCollar H X) :
    c.leftBoundary ⊆ c.frontierSet := by
  intro y hy
  rw [frontierSet_eq_closureSet_diff_range]
  have hy' := mem_leftBoundary_iff.mp hy
  refine ⟨closure_mono (Set.image_subset_range _ _) (hy' 1 zero_lt_one), ?_⟩
  rintro ⟨⟨h₀, t₀⟩, rfl⟩
  have hmem := hy' ((t₀ : ℝ) / 2) (half_pos t₀.2.1)
  let W : Set (H × OpenUnitInterval) :=
    Set.univ ×ˢ {t : OpenUnitInterval | (t₀ : ℝ) / 2 < (t : ℝ)}
  have hWopen : IsOpen W :=
    isOpen_univ.prod (isOpen_lt continuous_const continuous_subtype_val)
  rcases mem_closure_iff.mp hmem (c '' W) (c.isOpenMap W hWopen)
    ⟨(h₀, t₀), ⟨trivial, half_lt_self t₀.2.1⟩, rfl⟩ with ⟨_, ⟨p₁, hp₁W, rfl⟩, ⟨p₂, hp₂lt, heq⟩⟩
  obtain rfl : p₂ = p₁ := c.injective heq
  have hp₂lt' : (p₂.2 : ℝ) < (t₀ : ℝ) / 2 := hp₂lt
  exact absurd hp₂lt' (not_lt.mpr hp₁W.2.le)

/-- Every point of the right asymptotic boundary $\partial_+ c$ lies in the topological frontier
$\mathrm{fr}_X(\mathrm{im}(c))$. -/
theorem rightBoundary_subset_frontierSet (c : OpenCollar H X) :
    c.rightBoundary ⊆ c.frontierSet := by
  rw [← leftBoundary_dual, ← frontierSet_dual]
  exact c.dual.leftBoundary_subset_frontierSet

/-- The open collar image and its left asymptotic boundary are disjoint. -/
theorem disjoint_range_leftBoundary (c : OpenCollar H X) :
    Disjoint (Set.range c) c.leftBoundary :=
  c.disjoint_range_frontierSet.mono_right c.leftBoundary_subset_frontierSet

/-- The open collar image and its right asymptotic boundary are disjoint. -/
theorem disjoint_range_rightBoundary (c : OpenCollar H X) :
    Disjoint (Set.range c) c.rightBoundary :=
  c.disjoint_range_frontierSet.mono_right c.rightBoundary_subset_frontierSet

/-- When the cross-section $H$ is compact and the ambient space $X$ is Hausdorff, the topological
frontier of an open collar decomposes as the union of its left and right asymptotic boundaries:
$\mathrm{fr}_X(\mathrm{im}(c)) = \partial_- c \cup \partial_+ c$. -/
theorem frontierSet_eq_leftBoundary_union_rightBoundary [CompactSpace H] [T2Space X]
    (c : OpenCollar H X) : c.frontierSet = c.leftBoundary ∪ c.rightBoundary := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset c.leftBoundary_subset_frontierSet c.rightBoundary_subset_frontierSet)
  rintro y hy
  rw [frontierSet_eq_closureSet_diff_range] at hy
  rcases hy with ⟨hy_cl, hy_not⟩
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨hnotL, hnotR⟩
  simp only [mem_leftBoundary_iff, mem_rightBoundary_iff] at hnotL hnotR
  push Not at hnotL hnotR
  rcases hnotL with ⟨ε₁, hε₁, hy₁⟩
  rcases hnotR with ⟨ε₂, hε₂, hy₂⟩
  let δ : ℝ := min (min ε₁ ε₂) (1 / 3)
  have hδ_pos : 0 < δ := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hδ_le1 : δ ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le2 : δ ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  let S_left : Set (H × OpenUnitInterval) := {p | (p.2 : ℝ) < δ}
  let S_mid : Set (H × OpenUnitInterval) := {p | δ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 - δ}
  let S_right : Set (H × OpenUnitInterval) := {p | 1 - δ < (p.2 : ℝ)}
  have huniv : (Set.univ : Set (H × OpenUnitInterval)) = S_left ∪ S_mid ∪ S_right := by
    ext ⟨h, t⟩; simp only [Set.mem_univ, Set.mem_union, S_left, S_mid, S_right, true_iff]
    by_cases h1 : (t : ℝ) < δ; · exact Or.inl (Or.inl h1)
    by_cases h2 : 1 - δ < (t : ℝ); · exact Or.inr h2
    exact Or.inl (Or.inr ⟨not_lt.mp h1, not_lt.mp h2⟩)
  have hrange : Set.range c = c '' S_left ∪ c '' S_mid ∪ c '' S_right := by
    rw [← Set.image_univ, huniv, Set.image_union, Set.image_union]
  have hmid_compact : IsCompact (c '' S_mid) := by
    let f : H × Set.Icc δ (1 - δ) → H × OpenUnitInterval := fun q ↦
      (q.1, ⟨q.2.1, ⟨lt_of_lt_of_le hδ_pos q.2.2.1, by linarith [q.2.2.2, hδ_pos]⟩⟩)
    have hf_cont : Continuous f :=
      continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
    have hf_range : Set.range f = S_mid := by
      ext ⟨h, t⟩
      refine ⟨?_, fun ⟨ht1, ht2⟩ ↦ ⟨(h, ⟨t.1, ⟨ht1, ht2⟩⟩), rfl⟩⟩
      rintro ⟨⟨_, s⟩, heq⟩
      have hts : (s : ℝ) = (t : ℝ) := congrArg (fun q : H × OpenUnitInterval ↦ (q.2 : ℝ)) heq
      exact ⟨hts ▸ s.2.1, hts ▸ s.2.2⟩
    have hIcc : CompactSpace (Set.Icc δ (1 - δ)) := isCompact_iff_compactSpace.mp isCompact_Icc
    rw [← hf_range, ← Set.image_univ, ← Set.image_comp]
    exact isCompact_univ.image (c.continuous.comp hf_cont)
  have hy_mid : y ∉ closure (c '' S_mid) := by
    rw [hmid_compact.isClosed.closure_eq]
    exact fun hm ↦ hy_not (Set.image_subset_range _ _ hm)
  have hy_L : y ∉ closure (c '' S_left) := fun hm ↦
    hy₁ (closure_mono (Set.image_mono fun _ hp ↦ lt_of_lt_of_le hp hδ_le1) hm)
  have hy_R : y ∉ closure (c '' S_right) := fun hm ↦
    hy₂ (closure_mono (Set.image_mono fun p hp ↦ by
      have hp' : 1 - δ < (p.2 : ℝ) := hp
      dsimp; linarith) hm)
  rw [mem_closureSet_iff, hrange, closure_union, closure_union] at hy_cl
  rcases hy_cl with (hL | hM) | hR
  · exact hy_L hL
  · exact hy_mid hM
  · exact hy_R hR

end Boundaries

end OpenCollar

/-! ### Disjoint Collar Frontier Partitions -/

/-- Disjoint asymptotic boundary partition condition for a subset $S \subseteq W$ equipped with
open collars $c_1 \colon H_1 \times (0, 1) \to W$ and $c_2 \colon H_2 \times (0, 1) \to W$:
$\mathrm{fr}_W(S) = \partial_- c_1 \cup \partial_+ c_2$ and
$\partial_- c_1 \cap \partial_+ c_2 = \emptyset$. -/
def IsCollarBoundaryPartition {W : Type u} {H₁ : Type v} {H₂ : Type w}
    [TopologicalSpace W] [TopologicalSpace H₁] [TopologicalSpace H₂]
    (S : Set W) (c₁ : OpenCollar H₁ W) (c₂ : OpenCollar H₂ W) : Prop :=
  frontier S = c₁.leftBoundary ∪ c₂.rightBoundary ∧ Disjoint c₁.leftBoundary c₂.rightBoundary

/-- Propositional equality unfolding `IsCollarBoundaryPartition`. -/
theorem isCollarBoundaryPartition_def {W : Type u} {H₁ : Type v} {H₂ : Type w}
    [TopologicalSpace W] [TopologicalSpace H₁] [TopologicalSpace H₂]
    (S : Set W) (c₁ : OpenCollar H₁ W) (c₂ : OpenCollar H₂ W) :
    IsCollarBoundaryPartition S c₁ c₂ =
      (frontier S = c₁.leftBoundary ∪ c₂.rightBoundary ∧
        Disjoint c₁.leftBoundary c₂.rightBoundary) := rfl

/-- Definitional characterization of `IsCollarBoundaryPartition`. -/
@[simp, grind =] theorem isCollarBoundaryPartition_iff {W : Type u} {H₁ : Type v} {H₂ : Type w}
    [TopologicalSpace W] [TopologicalSpace H₁] [TopologicalSpace H₂]
    (S : Set W) (c₁ : OpenCollar H₁ W) (c₂ : OpenCollar H₂ W) :
    IsCollarBoundaryPartition S c₁ c₂ ↔
      frontier S = c₁.leftBoundary ∪ c₂.rightBoundary ∧
        Disjoint c₁.leftBoundary c₂.rightBoundary := Iff.rfl

/-- Reversing orientation and swapping the two collars preserves `IsCollarBoundaryPartition`. -/
theorem IsCollarBoundaryPartition.dual {W : Type u} {H₁ : Type v} {H₂ : Type w}
    [TopologicalSpace W] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {S : Set W} {c₁ : OpenCollar H₁ W} {c₂ : OpenCollar H₂ W}
    (h : IsCollarBoundaryPartition S c₁ c₂) :
    IsCollarBoundaryPartition S c₂.dual c₁.dual := by
  rw [isCollarBoundaryPartition_iff, OpenCollar.leftBoundary_dual,
    OpenCollar.rightBoundary_dual, Set.union_comm]
  exact ⟨h.1, h.2.symm⟩

/-- Transporting $S$, $c_1$, and $c_2$ along an ambient homeomorphism $e \colon W \xrightarrow{\sim}
W'$ preserves `IsCollarBoundaryPartition`. -/
theorem IsCollarBoundaryPartition.mapTarget {W : Type u} {H₁ : Type v} {H₂ : Type w} {W' : Type z}
    [TopologicalSpace W] [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace W']
    {S : Set W} {c₁ : OpenCollar H₁ W} {c₂ : OpenCollar H₂ W}
    (h : IsCollarBoundaryPartition S c₁ c₂) (e : W ≃ₜ W') :
    IsCollarBoundaryPartition (e '' S) (c₁.mapTarget e) (c₂.mapTarget e) := by
  rw [isCollarBoundaryPartition_iff, ← e.image_frontier, h.1, Set.image_union,
    OpenCollar.leftBoundary_mapTarget, OpenCollar.rightBoundary_mapTarget]
  exact ⟨rfl, Set.disjoint_image_of_injective e.injective h.2⟩

/-- When $H$ is compact and $W$ is Hausdorff, an open collar $c \colon H \times (0, 1) \to W$
forms a collar boundary partition of its own image if and only if its left and right asymptotic
boundaries are disjoint. -/
theorem isCollarBoundaryPartition_range_iff {W : Type u} {H : Type v}
    [TopologicalSpace W] [TopologicalSpace H] [CompactSpace H] [T2Space W]
    (c : OpenCollar H W) :
    IsCollarBoundaryPartition (Set.range c) c c ↔ Disjoint c.leftBoundary c.rightBoundary := by
  rw [isCollarBoundaryPartition_iff, ← OpenCollar.frontierSet_def,
    c.frontierSet_eq_leftBoundary_union_rightBoundary]
  exact ⟨And.right, fun h ↦ ⟨rfl, h⟩⟩

end OpenCollars

/-! ### Two-Component Closed Cylinder Collar Witnesses -/

section CylinderWitnesses

/-- Canonical open collar `Bool × (0, 1) → Bool × [0, 1]` embedding $(b, t) \mapsto (b, t)$ into
the two-component closed unit cylinder. -/
def unitCylinderCollar : OpenCollar Bool (Bool × unitInterval) where
  toFun p := (p.1, ⟨p.2.1, p.2.2.1.le, p.2.2.2.le⟩)
  isOpenEmbedding_toFun := by
    let U : Set unitInterval := {s : unitInterval | 0 < (s : ℝ) ∧ (s : ℝ) < 1}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    let e : OpenUnitInterval ≃ₜ U :=
      { toFun := fun t ↦ ⟨⟨t.1, t.2.1.le, t.2.2.le⟩, t.2⟩
        invFun := fun s ↦ ⟨s.1.1, s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
        continuous_invFun :=
          Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
    exact Topology.IsOpenEmbedding.id.prodMap
      (hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)

/-- Definitional unfolding of `unitCylinderCollar`. -/
theorem unitCylinderCollar_def :
    ⇑unitCylinderCollar =
      fun p : Bool × OpenUnitInterval ↦ (p.1, ⟨p.2.1, p.2.2.1.le, p.2.2.2.le⟩) := rfl

/-- Pointwise evaluation of `unitCylinderCollar`. -/
@[simp, grind =] theorem unitCylinderCollar_apply (p : Bool × OpenUnitInterval) :
    unitCylinderCollar p = (p.1, ⟨p.2.1, p.2.2.1.le, p.2.2.2.le⟩) := rfl

/-- On `Bool × unitInterval`, `(unitCylinderCollar, unitCylinderCollar)` forms a collar boundary
partition of `Set.range unitCylinderCollar`. -/
theorem isCollarBoundaryPartition_unitCylinder :
    IsCollarBoundaryPartition (Set.range unitCylinderCollar)
      unitCylinderCollar unitCylinderCollar := by
  rw [isCollarBoundaryPartition_range_iff]
  refine Set.disjoint_left.mpr fun ⟨b, s⟩ hL hR ↦ ?_
  have hL' : (s : ℝ) ≤ 1 / 3 := by
    have hcl : closure (unitCylinderCollar '' {p | (p.2 : ℝ) < 1 / 3}) ⊆
        {q : Bool × unitInterval | (q.2 : ℝ) ≤ 1 / 3} :=
      closure_minimal
        (by
          rintro _ ⟨⟨_, t⟩, ht, rfl⟩
          simp only [Set.mem_ofPred_eq] at ht
          simp only [unitCylinderCollar_apply, Set.mem_ofPred_eq]
          linarith)
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    exact hcl (OpenCollar.mem_leftBoundary_iff.mp hL (1 / 3) (by norm_num))
  have hR' : 2 / 3 ≤ (s : ℝ) := by
    have hcl : closure (unitCylinderCollar '' {p | 1 - 1 / 3 < (p.2 : ℝ)}) ⊆
        {q : Bool × unitInterval | 2 / 3 ≤ (q.2 : ℝ)} :=
      closure_minimal
        (by
          rintro _ ⟨⟨_, t⟩, ht, rfl⟩
          simp only [Set.mem_ofPred_eq] at ht
          simp only [unitCylinderCollar_apply, Set.mem_ofPred_eq]
          linarith)
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
    exact hcl (OpenCollar.mem_rightBoundary_iff.mp hR (1 / 3) (by norm_num))
  linarith

/-- On `Bool × unitInterval`, `(unitCylinderCollar, unitCylinderCollar)` does not form a collar
boundary partition of the full space `Set.univ`. -/
theorem not_isCollarBoundaryPartition_univ :
    ¬ IsCollarBoundaryPartition (Set.univ : Set (Bool × unitInterval))
      unitCylinderCollar unitCylinderCollar := by
  rintro ⟨hfr, -⟩
  rw [frontier_univ, ← unitCylinderCollar.frontierSet_eq_leftBoundary_union_rightBoundary] at hfr
  have hmem : (true, (0 : unitInterval)) ∈ unitCylinderCollar.frontierSet := by
    rw [unitCylinderCollar.frontierSet_eq_closureSet_diff_range]
    refine ⟨mem_closure_iff.mpr fun V hV hv ↦ ?_, ?_⟩
    · have hV' : Prod.mk true ⁻¹' V ∈ nhds (0 : unitInterval) :=
        (hV.preimage (Continuous.prodMk_right true)).mem_nhds hv
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hV'
      rcases hV' with ⟨B, hB, hBsub⟩
      rcases Metric.mem_nhds_iff.mp hB with ⟨ε, hε, hball⟩
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let sδ : unitInterval := ⟨δ, Set.mem_Icc.mpr ⟨hδ0.le, hδ1.le⟩⟩
      refine ⟨(true, sδ), hBsub (hball ?_), ⟨(true, ⟨δ, ⟨hδ0, hδ1⟩⟩), rfl⟩⟩
      have hsδ : (sδ : ℝ) = δ := rfl
      simp only [Metric.mem_ball, Real.dist_eq, Set.Icc.coe_zero, sub_zero, hsδ, abs_of_pos hδ0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · rintro ⟨⟨_, t⟩, heq⟩
      have ht : (t : ℝ) = 0 := congrArg (fun q : Bool × unitInterval ↦ (q.2 : ℝ)) heq
      linarith [t.2.1]
  rw [← hfr] at hmem
  exact hmem

/-- Nontrivial positive satisfiability witness for `IsCollarBoundaryPartition` on
`Bool × unitInterval`. -/
theorem exists_isCollarBoundaryPartition :
    ∃ S : Set (Bool × unitInterval),
      IsCollarBoundaryPartition S unitCylinderCollar unitCylinderCollar :=
  ⟨Set.range unitCylinderCollar, isCollarBoundaryPartition_unitCylinder⟩

/-- Nontrivial negative witness showing `IsCollarBoundaryPartition` is non-tautological on
`Bool × unitInterval`. -/
theorem exists_not_isCollarBoundaryPartition :
    ∃ S : Set (Bool × unitInterval),
      ¬ IsCollarBoundaryPartition S unitCylinderCollar unitCylinderCollar :=
  ⟨Set.univ, not_isCollarBoundaryPartition_univ⟩

end CylinderWitnesses
