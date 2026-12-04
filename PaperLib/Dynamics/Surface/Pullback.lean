module

public import PaperLib.Dynamics.Surface.Origami

/-!
# Orbit Sub-Origamis, Pullback Origamis, and Abhyankar–Hurwitz Ramification

This module develops monodromy-orbit restrictions (`Dynamics.Origami.orbitSuborigami`) of
combinatorial origamis, the pullback origami (`Dynamics.Origami.pullback`, or fake fibre product on
connected components) of two origami coverings $\pi_1 : O_1 \to B$ and $\pi_2 : O_2 \to B$ over a
common base origami $B$, its canonical covering projections onto $O_1$, $O_2$, and $B$, a
fiber-linking criterion for connectedness of `Dynamics.Origami.pullback` alongside both connected
and disconnected pullback witnesses (`Dynamics.Origami.twoSquareDoubleCover`,
`Dynamics.Origami.twoSquareVerticalCover`), the exact $\mathrm{lcm}$ vertex ramification formula on
arbitrary square sets, and the Abhyankar–Hurwitz $\gcd$ joint vertex-fiber cardinality formula on
finite square sets.

## Main declarations

- `Dynamics.Origami.orbitSuborigami`, `Dynamics.Origami.isCovering_orbitSuborigami_val`,
  `Dynamics.Origami.isConnected_orbitSuborigami`: restriction $O|_{M(O) \cdot s_0}$ of an origami to
  a monodromy orbit, its subtype covering map into $O$, and its unconditional connectedness.
- `Dynamics.Origami.PullbackSq`, `Dynamics.Origami.pullback`, `Dynamics.Origami.pullbackFst`,
  `Dynamics.Origami.pullbackSnd`, `Dynamics.Origami.pullbackBase`,
  `Dynamics.Origami.isCovering_pullbackFst`, `Dynamics.Origami.isCovering_pullbackSnd`,
  `Dynamics.Origami.isCovering_pullbackBase`: square-level fibre product
  $\mathrm{Sq}_1 \times_{\mathrm{Sq}_B} \mathrm{Sq}_2$, componentwise pullback origami
  $O_1 \times_B O_2$, and its three canonical covering projections.
- `Dynamics.Origami.cornerPerm_pullback_zpow_coe`, `Dynamics.Origami.isConnected_pullback`,
  `Dynamics.Origami.twoSquareDoubleCover`, `Dynamics.Origami.not_isConnected_pullback_self`,
  `Dynamics.Origami.twoSquareVerticalCover`,
  `Dynamics.Origami.isConnected_pullback_horizontal_vertical`: componentwise integer-iterate
  formula for $\sigma_{c, P}^k$, fiber-linking connectedness criterion, disconnected self-pullback
  witness justifying "fake fibre product", and connected transverse double-cover pullback witness.
- `Dynamics.Origami.vertexRamification_pullback`,
  `Dynamics.Origami.natCard_jointVertexFiber_pullback`,
  `Dynamics.Origami.card_filter_jointVertexFiber_pullback`: exact $\mathrm{lcm}$ ramification
  identity $e_P([x]_P) = \mathrm{lcm}(e_{O_1}([s_1]_{O_1}), e_{O_2}([s_2]_{O_2}))$ on arbitrary
  square sets and Abhyankar–Hurwitz $\gcd$ joint vertex-fiber count on finite square sets.
-/

@[expose] public section

namespace Dynamics

namespace Origami

section OrbitSuborigami

variable {Sq : Type*}

/-- The monodromy orbit `MulAction.orbit O.monodromySubgroup s₀` is invariant under the horizontal
gluing permutation `O.σa`. -/
lemma σa_mem_orbit_monodromySubgroup (O : Origami Sq) (s₀ : Sq) {s : Sq}
    (hs : s ∈ MulAction.orbit O.monodromySubgroup s₀) :
    O.σa s ∈ MulAction.orbit O.monodromySubgroup s₀ := by
  rcases hs with ⟨⟨g, hg⟩, rfl⟩
  exact ⟨⟨O.σa * g, Subgroup.mul_mem O.monodromySubgroup O.σa_mem_monodromySubgroup hg⟩, rfl⟩

/-- The monodromy orbit `MulAction.orbit O.monodromySubgroup s₀` is invariant under the inverse
horizontal gluing permutation `O.σa⁻¹`. -/
lemma σa_inv_mem_orbit_monodromySubgroup (O : Origami Sq) (s₀ : Sq) {s : Sq}
    (hs : s ∈ MulAction.orbit O.monodromySubgroup s₀) :
    O.σa⁻¹ s ∈ MulAction.orbit O.monodromySubgroup s₀ := by
  rcases hs with ⟨⟨g, hg⟩, rfl⟩
  exact ⟨⟨O.σa⁻¹ * g, Subgroup.mul_mem O.monodromySubgroup O.σa_inv_mem_monodromySubgroup hg⟩, rfl⟩

/-- The monodromy orbit `MulAction.orbit O.monodromySubgroup s₀` is invariant under the vertical
gluing permutation `O.σb`. -/
lemma σb_mem_orbit_monodromySubgroup (O : Origami Sq) (s₀ : Sq) {s : Sq}
    (hs : s ∈ MulAction.orbit O.monodromySubgroup s₀) :
    O.σb s ∈ MulAction.orbit O.monodromySubgroup s₀ := by
  rcases hs with ⟨⟨g, hg⟩, rfl⟩
  exact ⟨⟨O.σb * g, Subgroup.mul_mem O.monodromySubgroup O.σb_mem_monodromySubgroup hg⟩, rfl⟩

/-- The monodromy orbit `MulAction.orbit O.monodromySubgroup s₀` is invariant under the inverse
vertical gluing permutation `O.σb⁻¹`. -/
lemma σb_inv_mem_orbit_monodromySubgroup (O : Origami Sq) (s₀ : Sq) {s : Sq}
    (hs : s ∈ MulAction.orbit O.monodromySubgroup s₀) :
    O.σb⁻¹ s ∈ MulAction.orbit O.monodromySubgroup s₀ := by
  rcases hs with ⟨⟨g, hg⟩, rfl⟩
  exact ⟨⟨O.σb⁻¹ * g, Subgroup.mul_mem O.monodromySubgroup O.σb_inv_mem_monodromySubgroup hg⟩, rfl⟩

/-- Restriction $O|_{M(O) \cdot s_0}$ of an origami $O$ to the monodromy orbit
`MulAction.orbit O.monodromySubgroup s₀` of a square $s_0 \in \mathrm{Sq}$, forming the connected
component of $O$ containing $s_0$. -/
def orbitSuborigami (O : Origami Sq) (s₀ : Sq) :
    Origami (MulAction.orbit O.monodromySubgroup s₀) where
  σa :=
    { toFun := fun x ↦ ⟨O.σa x.1, O.σa_mem_orbit_monodromySubgroup s₀ x.2⟩
      invFun := fun x ↦ ⟨O.σa⁻¹ x.1, O.σa_inv_mem_orbit_monodromySubgroup s₀ x.2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  σb :=
    { toFun := fun x ↦ ⟨O.σb x.1, O.σb_mem_orbit_monodromySubgroup s₀ x.2⟩
      invFun := fun x ↦ ⟨O.σb⁻¹ x.1, O.σb_inv_mem_orbit_monodromySubgroup s₀ x.2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }

/-- Definitional formula for `O.orbitSuborigami s₀`. -/
lemma orbitSuborigami_def (O : Origami Sq) (s₀ : Sq) :
    O.orbitSuborigami s₀ =
      { σa :=
          { toFun := fun x ↦ ⟨O.σa x.1, O.σa_mem_orbit_monodromySubgroup s₀ x.2⟩
            invFun := fun x ↦ ⟨O.σa⁻¹ x.1, O.σa_inv_mem_orbit_monodromySubgroup s₀ x.2⟩
            left_inv := fun x ↦ Subtype.ext (by simp)
            right_inv := fun x ↦ Subtype.ext (by simp) }
        σb :=
          { toFun := fun x ↦ ⟨O.σb x.1, O.σb_mem_orbit_monodromySubgroup s₀ x.2⟩
            invFun := fun x ↦ ⟨O.σb⁻¹ x.1, O.σb_inv_mem_orbit_monodromySubgroup s₀ x.2⟩
            left_inv := fun x ↦ Subtype.ext (by simp)
            right_inv := fun x ↦ Subtype.ext (by simp) } } := rfl

/-- Underlying square evaluation of `(O.orbitSuborigami s₀).σa`. -/
@[simp, grind =]
lemma orbitSuborigami_σa_coe (O : Origami Sq) (s₀ : Sq)
    (x : MulAction.orbit O.monodromySubgroup s₀) :
    ((O.orbitSuborigami s₀).σa x : Sq) = O.σa x.1 := rfl

/-- Underlying square evaluation of `((O.orbitSuborigami s₀).σa).symm`. -/
@[simp, grind =]
lemma orbitSuborigami_σa_symm_coe (O : Origami Sq) (s₀ : Sq)
    (x : MulAction.orbit O.monodromySubgroup s₀) :
    (((O.orbitSuborigami s₀).σa).symm x : Sq) = O.σa⁻¹ x.1 := rfl

/-- Underlying square evaluation of `((O.orbitSuborigami s₀).σa)⁻¹`. -/
@[grind =]
lemma orbitSuborigami_σa_inv_coe (O : Origami Sq) (s₀ : Sq)
    (x : MulAction.orbit O.monodromySubgroup s₀) :
    (((O.orbitSuborigami s₀).σa)⁻¹ x : Sq) = O.σa⁻¹ x.1 := rfl

/-- Underlying square evaluation of `(O.orbitSuborigami s₀).σb`. -/
@[simp, grind =]
lemma orbitSuborigami_σb_coe (O : Origami Sq) (s₀ : Sq)
    (x : MulAction.orbit O.monodromySubgroup s₀) :
    ((O.orbitSuborigami s₀).σb x : Sq) = O.σb x.1 := rfl

/-- Underlying square evaluation of `((O.orbitSuborigami s₀).σb).symm`. -/
@[simp, grind =]
lemma orbitSuborigami_σb_symm_coe (O : Origami Sq) (s₀ : Sq)
    (x : MulAction.orbit O.monodromySubgroup s₀) :
    (((O.orbitSuborigami s₀).σb).symm x : Sq) = O.σb⁻¹ x.1 := rfl

/-- Underlying square evaluation of `((O.orbitSuborigami s₀).σb)⁻¹`. -/
@[grind =]
lemma orbitSuborigami_σb_inv_coe (O : Origami Sq) (s₀ : Sq)
    (x : MulAction.orbit O.monodromySubgroup s₀) :
    (((O.orbitSuborigami s₀).σb)⁻¹ x : Sq) = O.σb⁻¹ x.1 := rfl

/-- The canonical subtype inclusion `MulAction.orbit O.monodromySubgroup s₀ → Sq` is an origami
covering from `O.orbitSuborigami s₀` to $O$. -/
theorem isCovering_orbitSuborigami_val (O : Origami Sq) (s₀ : Sq) :
    IsCovering (O.orbitSuborigami s₀) O Subtype.val :=
  ⟨fun x ↦ orbitSuborigami_σa_coe O s₀ x, fun x ↦ orbitSuborigami_σb_coe O s₀ x⟩

/-- For every origami $O$ and base square $s_0 \in \mathrm{Sq}$, the monodromy-orbit restriction
`O.orbitSuborigami s₀` is connected. -/
theorem isConnected_orbitSuborigami (O : Origami Sq) (s₀ : Sq) :
    (O.orbitSuborigami s₀).IsConnected := by
  rw [isConnected_iff]
  let x₀ : MulAction.orbit O.monodromySubgroup s₀ := ⟨s₀, MulAction.mem_orbit_self s₀⟩
  refine ⟨⟨x₀⟩, ⟨fun x₁ x₂ ↦ ?_⟩⟩
  rcases x₁.2 with ⟨⟨g₁, hg₁⟩, hx₁⟩
  rcases x₂.2 with ⟨⟨g₂, hg₂⟩, hx₂⟩
  obtain ⟨h₁, hm₁, heq₁⟩ := (isCovering_orbitSuborigami_val O s₀).exists_monodromy_lift hg₁
  obtain ⟨h₂, hm₂, heq₂⟩ := (isCovering_orbitSuborigami_val O s₀).exists_monodromy_lift hg₂
  have hx₁' : h₁ x₀ = x₁ := Subtype.ext ((heq₁ x₀).trans hx₁)
  have hx₂' : h₂ x₀ = x₂ := Subtype.ext ((heq₂ x₀).trans hx₂)
  refine ⟨⟨h₂ * h₁⁻¹, Subgroup.mul_mem (O.orbitSuborigami s₀).monodromySubgroup hm₂
    (Subgroup.inv_mem (O.orbitSuborigami s₀).monodromySubgroup hm₁)⟩, ?_⟩
  change h₂ (h₁⁻¹ x₁) = x₂
  rw [← hx₁', ← hx₂']
  simp

end OrbitSuborigami

section PullbackDefs

variable {Sq₁ Sq₂ SqB : Type*}

/-- Square-level fibre product $\mathrm{Sq}_1 \times_{\mathrm{Sq}_B} \mathrm{Sq}_2 :=
\{(s_1, s_2) \in \mathrm{Sq}_1 \times \mathrm{Sq}_2 \mid \pi_1(s_1) = \pi_2(s_2)\}$ of two maps
$\pi_1 : \mathrm{Sq}_1 \to \mathrm{Sq}_B$ and $\pi_2 : \mathrm{Sq}_2 \to \mathrm{Sq}_B$. -/
abbrev PullbackSq (π₁ : Sq₁ → SqB) (π₂ : Sq₂ → SqB) : Type _ :=
  {x : Sq₁ × Sq₂ // π₁ x.1 = π₂ x.2}

/-- First coordinate projection $\mathrm{pr}_1 : \mathrm{Sq}_1 \times_{\mathrm{Sq}_B} \mathrm{Sq}_2
\to \mathrm{Sq}_1$. -/
def pullbackFst {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (x : PullbackSq π₁ π₂) : Sq₁ :=
  x.1.1

/-- Definitional formula for `pullbackFst`. -/
lemma pullbackFst_def {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (x : PullbackSq π₁ π₂) :
    pullbackFst x = x.1.1 := rfl

/-- Evaluation of `pullbackFst` on a pair `⟨(s₁, s₂), h⟩`. -/
@[simp, grind =]
lemma pullbackFst_mk {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (s₁ : Sq₁) (s₂ : Sq₂)
    (h : π₁ s₁ = π₂ s₂) :
    pullbackFst (⟨(s₁, s₂), h⟩ : PullbackSq π₁ π₂) = s₁ := rfl

/-- Second coordinate projection $\mathrm{pr}_2 : \mathrm{Sq}_1 \times_{\mathrm{Sq}_B} \mathrm{Sq}_2
\to \mathrm{Sq}_2$. -/
def pullbackSnd {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (x : PullbackSq π₁ π₂) : Sq₂ :=
  x.1.2

/-- Definitional formula for `pullbackSnd`. -/
lemma pullbackSnd_def {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (x : PullbackSq π₁ π₂) :
    pullbackSnd x = x.1.2 := rfl

/-- Evaluation of `pullbackSnd` on a pair `⟨(s₁, s₂), h⟩`. -/
@[simp, grind =]
lemma pullbackSnd_mk {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (s₁ : Sq₁) (s₂ : Sq₂)
    (h : π₁ s₁ = π₂ s₂) :
    pullbackSnd (⟨(s₁, s₂), h⟩ : PullbackSq π₁ π₂) = s₂ := rfl

/-- Composite base projection $\mathrm{pr}_B := \pi_1 \circ \mathrm{pr}_1 :
\mathrm{Sq}_1 \times_{\mathrm{Sq}_B} \mathrm{Sq}_2 \to \mathrm{Sq}_B$. -/
def pullbackBase {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (x : PullbackSq π₁ π₂) : SqB :=
  π₁ x.1.1

/-- Definitional formula for `pullbackBase`. -/
lemma pullbackBase_def {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (x : PullbackSq π₁ π₂) :
    pullbackBase x = π₁ x.1.1 := rfl

/-- Evaluation of `pullbackBase` on a pair `⟨(s₁, s₂), h⟩`. -/
@[simp, grind =]
lemma pullbackBase_mk {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB} (s₁ : Sq₁) (s₂ : Sq₂)
    (h : π₁ s₁ = π₂ s₂) :
    pullbackBase (⟨(s₁, s₂), h⟩ : PullbackSq π₁ π₂) = π₁ s₁ := rfl

/-- On `PullbackSq π₁ π₂`, the composite base projection `pullbackBase` also equals
$\pi_2 \circ \mathrm{pr}_2$. -/
lemma pullbackBase_eq_π₂_pullbackSnd {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (x : PullbackSq π₁ π₂) :
    pullbackBase x = π₂ (pullbackSnd x) := x.2

/-- The pullback origami (fake fibre product on connected components) $O_1 \times_B O_2$ on
`PullbackSq π₁ π₂` associated to two origami coverings $\pi_1 : O_1 \to B$ and $\pi_2 : O_2 \to B$
onto a common base origami $B$, with componentwise horizontal and vertical gluing permutations. -/
def pullback {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) :
    Origami (PullbackSq π₁ π₂) where
  σa :=
    { toFun := fun x ↦ ⟨(O₁.σa x.1.1, O₂.σa x.1.2), by rw [h₁.map_σa, x.2, ← h₂.map_σa]⟩
      invFun := fun x ↦ ⟨(O₁.σa⁻¹ x.1.1, O₂.σa⁻¹ x.1.2),
        by rw [h₁.map_σa_inv, x.2, ← h₂.map_σa_inv]⟩
      left_inv := fun x ↦ Subtype.ext (by ext <;> simp)
      right_inv := fun x ↦ Subtype.ext (by ext <;> simp) }
  σb :=
    { toFun := fun x ↦ ⟨(O₁.σb x.1.1, O₂.σb x.1.2), by rw [h₁.map_σb, x.2, ← h₂.map_σb]⟩
      invFun := fun x ↦ ⟨(O₁.σb⁻¹ x.1.1, O₂.σb⁻¹ x.1.2),
        by rw [h₁.map_σb_inv, x.2, ← h₂.map_σb_inv]⟩
      left_inv := fun x ↦ Subtype.ext (by ext <;> simp)
      right_inv := fun x ↦ Subtype.ext (by ext <;> simp) }

/-- Definitional formula for `pullback h₁ h₂`. -/
lemma pullback_def {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) :
    pullback h₁ h₂ =
      { σa :=
          { toFun := fun x ↦ ⟨(O₁.σa x.1.1, O₂.σa x.1.2), by rw [h₁.map_σa, x.2, ← h₂.map_σa]⟩
            invFun := fun x ↦ ⟨(O₁.σa⁻¹ x.1.1, O₂.σa⁻¹ x.1.2),
              by rw [h₁.map_σa_inv, x.2, ← h₂.map_σa_inv]⟩
            left_inv := fun x ↦ Subtype.ext (by ext <;> simp)
            right_inv := fun x ↦ Subtype.ext (by ext <;> simp) }
        σb :=
          { toFun := fun x ↦ ⟨(O₁.σb x.1.1, O₂.σb x.1.2), by rw [h₁.map_σb, x.2, ← h₂.map_σb]⟩
            invFun := fun x ↦ ⟨(O₁.σb⁻¹ x.1.1, O₂.σb⁻¹ x.1.2),
              by rw [h₁.map_σb_inv, x.2, ← h₂.map_σb_inv]⟩
            left_inv := fun x ↦ Subtype.ext (by ext <;> simp)
            right_inv := fun x ↦ Subtype.ext (by ext <;> simp) } } := rfl

/-- Underlying pair evaluation of `(pullback h₁ h₂).σa`. -/
@[simp, grind =]
lemma pullback_σa_coe {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    ((pullback h₁ h₂).σa x).1 = (O₁.σa x.1.1, O₂.σa x.1.2) := rfl

/-- Underlying pair evaluation of `((pullback h₁ h₂).σa).symm`. -/
@[simp, grind =]
lemma pullback_σa_symm_coe {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    (((pullback h₁ h₂).σa).symm x).1 = (O₁.σa⁻¹ x.1.1, O₂.σa⁻¹ x.1.2) := rfl

/-- Underlying pair evaluation of `((pullback h₁ h₂).σa)⁻¹`. -/
@[grind =]
lemma pullback_σa_inv_coe {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    (((pullback h₁ h₂).σa)⁻¹ x).1 = (O₁.σa⁻¹ x.1.1, O₂.σa⁻¹ x.1.2) := rfl

/-- Underlying pair evaluation of `(pullback h₁ h₂).σb`. -/
@[simp, grind =]
lemma pullback_σb_coe {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    ((pullback h₁ h₂).σb x).1 = (O₁.σb x.1.1, O₂.σb x.1.2) := rfl

/-- Underlying pair evaluation of `((pullback h₁ h₂).σb).symm`. -/
@[simp, grind =]
lemma pullback_σb_symm_coe {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    (((pullback h₁ h₂).σb).symm x).1 = (O₁.σb⁻¹ x.1.1, O₂.σb⁻¹ x.1.2) := rfl

/-- Underlying pair evaluation of `((pullback h₁ h₂).σb)⁻¹`. -/
@[grind =]
lemma pullback_σb_inv_coe {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    (((pullback h₁ h₂).σb)⁻¹ x).1 = (O₁.σb⁻¹ x.1.1, O₂.σb⁻¹ x.1.2) := rfl

/-- The first coordinate projection `pullbackFst` is an origami covering from `pullback h₁ h₂` to
$O_1$. -/
theorem isCovering_pullbackFst {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) :
    IsCovering (pullback h₁ h₂) O₁ pullbackFst :=
  ⟨fun x ↦ congrArg Prod.fst (pullback_σa_coe h₁ h₂ x),
    fun x ↦ congrArg Prod.fst (pullback_σb_coe h₁ h₂ x)⟩

/-- The second coordinate projection `pullbackSnd` is an origami covering from `pullback h₁ h₂` to
$O_2$. -/
theorem isCovering_pullbackSnd {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) :
    IsCovering (pullback h₁ h₂) O₂ pullbackSnd :=
  ⟨fun x ↦ congrArg Prod.snd (pullback_σa_coe h₁ h₂ x),
    fun x ↦ congrArg Prod.snd (pullback_σb_coe h₁ h₂ x)⟩

/-- The composite base projection `pullbackBase` is an origami covering from `pullback h₁ h₂` to
$B$. -/
theorem isCovering_pullbackBase {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) :
    IsCovering (pullback h₁ h₂) B pullbackBase :=
  h₁.comp (isCovering_pullbackFst h₁ h₂)

end PullbackDefs

section PullbackConnectednessAndLcm

variable {Sq₁ Sq₂ SqB : Type*}

/-- Componentwise evaluation of the corner permutation of `pullback h₁ h₂`. -/
@[simp, grind =]
lemma cornerPerm_pullback_coe {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    ((pullback h₁ h₂).cornerPerm x).1 = (O₁.cornerPerm x.1.1, O₂.cornerPerm x.1.2) :=
  Prod.ext ((isCovering_pullbackFst h₁ h₂).map_cornerPerm x)
    ((isCovering_pullbackSnd h₁ h₂).map_cornerPerm x)

/-- Integer powers $\sigma_{c, P}^k$ ($k \in \mathbb{Z}$) of the corner permutation of
`pullback h₁ h₂` act componentwise as $(\sigma_{c, 1}^k, \sigma_{c, 2}^k)$ on `PullbackSq π₁ π₂`. -/
@[simp, grind =]
theorem cornerPerm_pullback_zpow_coe {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (k : ℤ) (x : PullbackSq π₁ π₂) :
    (((pullback h₁ h₂).cornerPerm ^ k) x).1 =
      ((O₁.cornerPerm ^ k) x.1.1, (O₂.cornerPerm ^ k) x.1.2) :=
  Prod.ext ((isCovering_pullbackFst h₁ h₂).map_cornerPerm_zpow k x)
    ((isCovering_pullbackSnd h₁ h₂).map_cornerPerm_zpow k x)

/-- Fiber-linking criterion for connectedness of `pullback h₁ h₂`: if $O_1$ is connected, $\pi_2$ is
surjective, and there exists $s_0 \in \mathrm{Sq}_1$ such that all pairs $x, y \in P$ above $s_0$
lie in the same `monodromySubgroup` orbit of $P$, then `pullback h₁ h₂` is connected. -/
theorem isConnected_pullback {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂)
    (hconn₁ : O₁.IsConnected) (hsurj₂ : Function.Surjective π₂)
    {s₀ : Sq₁}
    (hfib : ∀ x y : PullbackSq π₁ π₂, x.1.1 = s₀ → y.1.1 = s₀ →
      y ∈ MulAction.orbit (pullback h₁ h₂).monodromySubgroup x) :
    (pullback h₁ h₂).IsConnected := by
  rw [isConnected_iff]
  obtain ⟨t₀, ht₀⟩ := hsurj₂ (π₁ s₀)
  refine ⟨⟨⟨(s₀, t₀), ht₀.symm⟩⟩, ⟨fun x₁ x₂ ↦ ?_⟩⟩
  obtain ⟨γ₁, hγ₁, hγs₁⟩ := hconn₁.exists_monodromy_apply x₁.1.1 s₀
  obtain ⟨γ₂, hγ₂, hγs₂⟩ := hconn₁.exists_monodromy_apply x₂.1.1 s₀
  obtain ⟨g₁, hg₁, hgf₁⟩ := (isCovering_pullbackFst h₁ h₂).exists_monodromy_lift hγ₁
  obtain ⟨g₂, hg₂, hgf₂⟩ := (isCovering_pullbackFst h₁ h₂).exists_monodromy_lift hγ₂
  have h1fst : (g₁ x₁).1.1 = s₀ := (hgf₁ x₁).trans hγs₁
  have h2fst : (g₂ x₂).1.1 = s₀ := (hgf₂ x₂).trans hγs₂
  rcases hfib (g₁ x₁) (g₂ x₂) h1fst h2fst with ⟨⟨g₀, hg₀⟩, hg₀_eq⟩
  refine ⟨⟨g₂⁻¹ * g₀ * g₁,
    Subgroup.mul_mem (pullback h₁ h₂).monodromySubgroup
      (Subgroup.mul_mem (pullback h₁ h₂).monodromySubgroup
        (Subgroup.inv_mem (pullback h₁ h₂).monodromySubgroup hg₂) hg₀) hg₁⟩, ?_⟩
  change g₂⁻¹ (g₀ (g₁ x₁)) = x₂
  have hg₀' : g₀ (g₁ x₁) = g₂ x₂ := hg₀_eq
  rw [hg₀']
  simp

/-- Exact $\mathrm{lcm}$ vertex ramification formula for `pullback h₁ h₂` (valid on arbitrary,
possibly infinite, square sets): for every $x = (s_1, s_2) \in \mathrm{Sq}_1 \times_{\mathrm{Sq}_B}
\mathrm{Sq}_2$, $e_P([x]_P) = \mathrm{lcm}(e_{O_1}([s_1]_{O_1}), e_{O_2}([s_2]_{O_2}))$. -/
theorem vertexRamification_pullback {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    (pullback h₁ h₂).vertexRamification ((pullback h₁ h₂).vertexMk x) =
      Nat.lcm (O₁.vertexRamification (O₁.vertexMk x.1.1))
        (O₂.vertexRamification (O₂.vertexMk x.1.2)) := by
  rw [vertexRamification_vertexMk, vertexRamification_vertexMk, vertexRamification_vertexMk]
  set σP := (pullback h₁ h₂).cornerPerm
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast, σP.minimalPeriod_dvd_iff_zpow_eq]
    set L := Nat.lcm (Function.minimalPeriod O₁.cornerPerm x.1.1)
      (Function.minimalPeriod O₂.cornerPerm x.1.2)
    have hL₁ : (O₁.cornerPerm ^ (L : ℤ)) x.1.1 = x.1.1 :=
      (O₁.cornerPerm.minimalPeriod_dvd_iff_zpow_eq x.1.1 L).mp
        (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left
          (Function.minimalPeriod O₁.cornerPerm x.1.1)
          (Function.minimalPeriod O₂.cornerPerm x.1.2)))
    have hL₂ : (O₂.cornerPerm ^ (L : ℤ)) x.1.2 = x.1.2 :=
      (O₂.cornerPerm.minimalPeriod_dvd_iff_zpow_eq x.1.2 L).mp
        (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right
          (Function.minimalPeriod O₁.cornerPerm x.1.1)
          (Function.minimalPeriod O₂.cornerPerm x.1.2)))
    exact Subtype.ext ((cornerPerm_pullback_zpow_coe h₁ h₂ L x).trans (Prod.ext hL₁ hL₂))
  · rw [Nat.lcm_dvd_iff]
    set M := Function.minimalPeriod σP x
    have hM : ((σP ^ (M : ℤ)) x).1 = x.1 := by
      rw [zpow_natCast, σP.pow_minimalPeriod]
    rw [cornerPerm_pullback_zpow_coe h₁ h₂ M x] at hM
    exact ⟨Int.natCast_dvd_natCast.mp
        ((O₁.cornerPerm.minimalPeriod_dvd_iff_zpow_eq x.1.1 M).mpr (congrArg Prod.fst hM)),
      Int.natCast_dvd_natCast.mp
        ((O₂.cornerPerm.minimalPeriod_dvd_iff_zpow_eq x.1.2 M).mpr (congrArg Prod.snd hM))⟩

/-- Relative vertex branching index of the first projection `pullbackFst : pullback h₁ h₂ → O₁` at
the vertex of $x = (s_1, s_2)$:
$e_{\mathrm{pr}_1}([x]_P) = \mathrm{lcm}(e_{O_1}([s_1]_{O_1}), e_{O_2}([s_2]_{O_2})) /
e_{O_1}([s_1]_{O_1})$. -/
theorem vertexBranchingIndex_pullbackFst {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    (isCovering_pullbackFst h₁ h₂).vertexBranchingIndex ((pullback h₁ h₂).vertexMk x) =
      Nat.lcm (O₁.vertexRamification (O₁.vertexMk x.1.1))
        (O₂.vertexRamification (O₂.vertexMk x.1.2)) /
        O₁.vertexRamification (O₁.vertexMk x.1.1) := by
  rw [IsCovering.vertexBranchingIndex_def, (isCovering_pullbackFst h₁ h₂).vertexMap_vertexMk,
    pullbackFst_def, vertexRamification_pullback]

/-- Relative vertex branching index of the second projection `pullbackSnd : pullback h₁ h₂ → O₂` at
the vertex of $x = (s_1, s_2)$:
$e_{\mathrm{pr}_2}([x]_P) = \mathrm{lcm}(e_{O_1}([s_1]_{O_1}), e_{O_2}([s_2]_{O_2})) /
e_{O_2}([s_2]_{O_2})$. -/
theorem vertexBranchingIndex_pullbackSnd {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂) (x : PullbackSq π₁ π₂) :
    (isCovering_pullbackSnd h₁ h₂).vertexBranchingIndex ((pullback h₁ h₂).vertexMk x) =
      Nat.lcm (O₁.vertexRamification (O₁.vertexMk x.1.1))
        (O₂.vertexRamification (O₂.vertexMk x.1.2)) /
        O₂.vertexRamification (O₂.vertexMk x.1.2) := by
  rw [IsCovering.vertexBranchingIndex_def, (isCovering_pullbackSnd h₁ h₂).vertexMap_vertexMk,
    pullbackSnd_def, vertexRamification_pullback]

end PullbackConnectednessAndLcm

section PullbackWitnesses

/-- The connected two-square horizontal double cover of `Origami.trivial` on `Fin 2`, with
$\sigma_a = (0\; 1)$ and $\sigma_b = 1$. -/
def twoSquareDoubleCover : Origami (Fin 2) :=
  ⟨Equiv.swap 0 1, 1⟩

/-- Definitional formula for `Origami.twoSquareDoubleCover`. -/
lemma twoSquareDoubleCover_def :
    twoSquareDoubleCover = ⟨Equiv.swap 0 1, 1⟩ := rfl

/-- Horizontal gluing permutation of `Origami.twoSquareDoubleCover`. -/
@[simp, grind =]
lemma twoSquareDoubleCover_σa : twoSquareDoubleCover.σa = Equiv.swap 0 1 := rfl

/-- Vertical gluing permutation of `Origami.twoSquareDoubleCover`. -/
@[simp, grind =]
lemma twoSquareDoubleCover_σb : twoSquareDoubleCover.σb = 1 := rfl

/-- The two-square horizontal double cover `twoSquareDoubleCover` is connected. -/
theorem isConnected_twoSquareDoubleCover : twoSquareDoubleCover.IsConnected := by
  rw [isConnected_iff]
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  fin_cases x <;> fin_cases y
  · exact ⟨1, rfl⟩
  · exact ⟨⟨Equiv.swap 0 1, twoSquareDoubleCover.σa_mem_monodromySubgroup⟩, by decide⟩
  · exact ⟨⟨Equiv.swap 0 1, twoSquareDoubleCover.σa_mem_monodromySubgroup⟩, by decide⟩
  · exact ⟨1, rfl⟩

/-- Self-pullback of `twoSquareDoubleCover` over `Origami.trivial` along `unitProjection (Fin 2)` is
disconnected (its diagonal and off-diagonal form two separate monodromy orbits), demonstrating
non-vacuity of the fiber-linking hypothesis in `isConnected_pullback` and justifying the terminology
"fake fibre product". -/
theorem not_isConnected_pullback_self :
    ¬ (pullback (isCovering_unitProjection twoSquareDoubleCover)
        (isCovering_unitProjection twoSquareDoubleCover)).IsConnected := by
  set P := pullback (isCovering_unitProjection twoSquareDoubleCover)
    (isCovering_unitProjection twoSquareDoubleCover)
  intro hconn
  have hdiag : ∀ g ∈ P.monodromySubgroup,
      ∀ x : PullbackSq (unitProjection (Fin 2)) (unitProjection (Fin 2)),
        (g x).1.1 = (g x).1.2 ↔ x.1.1 = x.1.2 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      intro x
      rcases hu with rfl | rfl
      · change (Equiv.swap (0 : Fin 2) 1 x.1.1 = Equiv.swap (0 : Fin 2) 1 x.1.2) ↔
          x.1.1 = x.1.2
        exact (Equiv.swap (0 : Fin 2) 1).injective.eq_iff
      · exact Iff.rfl
    | one => exact fun x ↦ Iff.rfl
    | mul u v hu hv ihu ihv => exact fun x ↦ (ihu (v x)).trans (ihv x)
    | inv u hu ihu =>
      intro x
      simpa using (ihu (u⁻¹ x)).symm
  obtain ⟨g, hg, hg_eq⟩ :=
    hconn.exists_monodromy_apply (⟨(0, 0), rfl⟩ : PullbackSq (unitProjection (Fin 2))
      (unitProjection (Fin 2))) ⟨(0, 1), rfl⟩
  have h01 : (0 : Fin 2) = 1 := by
    have hiff := (hdiag g hg ⟨(0, 0), rfl⟩).mpr rfl
    rw [hg_eq] at hiff
    exact hiff
  exact absurd h01 (by decide)

/-- The connected two-square vertical double cover of `Origami.trivial` on `Fin 2`, with
$\sigma_a = 1$ and $\sigma_b = (0\; 1)$. -/
def twoSquareVerticalCover : Origami (Fin 2) :=
  ⟨1, Equiv.swap 0 1⟩

/-- Definitional formula for `Origami.twoSquareVerticalCover`. -/
lemma twoSquareVerticalCover_def :
    twoSquareVerticalCover = ⟨1, Equiv.swap 0 1⟩ := rfl

/-- Horizontal gluing permutation of `Origami.twoSquareVerticalCover`. -/
@[simp, grind =]
lemma twoSquareVerticalCover_σa : twoSquareVerticalCover.σa = 1 := rfl

/-- Vertical gluing permutation of `Origami.twoSquareVerticalCover`. -/
@[simp, grind =]
lemma twoSquareVerticalCover_σb : twoSquareVerticalCover.σb = Equiv.swap 0 1 := rfl

/-- The two-square vertical double cover `twoSquareVerticalCover` is connected. -/
theorem isConnected_twoSquareVerticalCover : twoSquareVerticalCover.IsConnected := by
  rw [isConnected_iff]
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  fin_cases x <;> fin_cases y
  · exact ⟨1, rfl⟩
  · exact ⟨⟨Equiv.swap 0 1, twoSquareVerticalCover.σb_mem_monodromySubgroup⟩, by decide⟩
  · exact ⟨⟨Equiv.swap 0 1, twoSquareVerticalCover.σb_mem_monodromySubgroup⟩, by decide⟩
  · exact ⟨1, rfl⟩

/-- Pullback of the horizontal double cover `twoSquareDoubleCover` and the vertical double cover
`twoSquareVerticalCover` over `Origami.trivial` is connected, providing an active witness for
`isConnected_pullback` on nontrivial square sets (`Fin 2`). -/
theorem isConnected_pullback_horizontal_vertical :
    (pullback (isCovering_unitProjection twoSquareDoubleCover)
      (isCovering_unitProjection twoSquareVerticalCover)).IsConnected := by
  set P := pullback (isCovering_unitProjection twoSquareDoubleCover)
    (isCovering_unitProjection twoSquareVerticalCover)
  refine isConnected_pullback (isCovering_unitProjection twoSquareDoubleCover)
    (isCovering_unitProjection twoSquareVerticalCover) isConnected_twoSquareDoubleCover
    (fun u ↦ ⟨0, Subsingleton.elim (unitProjection (Fin 2) 0) u⟩) (s₀ := 0) ?_
  rintro ⟨⟨a, t₁⟩, ht₁⟩ ⟨⟨b, t₂⟩, ht₂⟩ (rfl : a = 0) (rfl : b = 0)
  fin_cases t₁ <;> fin_cases t₂
  · exact ⟨1, rfl⟩
  · refine ⟨⟨P.σb, P.σb_mem_monodromySubgroup⟩, Subtype.ext ?_⟩
    change (P.σb ⟨(0, 0), ht₁⟩).1 = (0, 1)
    rw [pullback_σb_coe]
    exact Prod.ext rfl (show Equiv.swap (0 : Fin 2) 1 0 = 1 by decide)
  · refine ⟨⟨P.σb, P.σb_mem_monodromySubgroup⟩, Subtype.ext ?_⟩
    change (P.σb ⟨(0, 1), ht₁⟩).1 = (0, 0)
    rw [pullback_σb_coe]
    exact Prod.ext rfl (show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide)
  · exact ⟨1, rfl⟩

/-- Disconnected pullback witness on nontrivial carriers: there exist connected origamis $O_1, O_2$
on `[Nontrivial]` square sets and coverings onto a common connected base origami $B$ whose pullback
`pullback h₁ h₂` is disconnected. -/
theorem exists_nontrivial_disconnected_pullback :
    ∃ (Sq₁ Sq₂ SqB : Type), Nontrivial Sq₁ ∧ Nontrivial Sq₂ ∧
      ∃ (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (B : Origami SqB)
        (π₁ : Sq₁ → SqB) (π₂ : Sq₂ → SqB)
        (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂),
        O₁.IsConnected ∧ O₂.IsConnected ∧ B.IsConnected ∧ ¬ (pullback h₁ h₂).IsConnected :=
  ⟨Fin 2, Fin 2, Unit, inferInstance, inferInstance,
    twoSquareDoubleCover, twoSquareDoubleCover, trivial,
    unitProjection (Fin 2), unitProjection (Fin 2),
    isCovering_unitProjection twoSquareDoubleCover,
    isCovering_unitProjection twoSquareDoubleCover,
    isConnected_twoSquareDoubleCover, isConnected_twoSquareDoubleCover, isConnected_trivial,
    not_isConnected_pullback_self⟩

/-- Connected pullback witness on nontrivial carriers: there exist connected origamis $O_1, O_2$ on
`[Nontrivial]` square sets and coverings onto a common connected base origami $B$ whose pullback
`pullback h₁ h₂` is connected. -/
theorem exists_nontrivial_connected_pullback :
    ∃ (Sq₁ Sq₂ SqB : Type), Nontrivial Sq₁ ∧ Nontrivial Sq₂ ∧
      ∃ (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (B : Origami SqB)
        (π₁ : Sq₁ → SqB) (π₂ : Sq₂ → SqB)
        (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂),
        O₁.IsConnected ∧ O₂.IsConnected ∧ B.IsConnected ∧ (pullback h₁ h₂).IsConnected :=
  ⟨Fin 2, Fin 2, Unit, inferInstance, inferInstance,
    twoSquareDoubleCover, twoSquareVerticalCover, trivial,
    unitProjection (Fin 2), unitProjection (Fin 2),
    isCovering_unitProjection twoSquareDoubleCover,
    isCovering_unitProjection twoSquareVerticalCover,
    isConnected_twoSquareDoubleCover, isConnected_twoSquareVerticalCover, isConnected_trivial,
    isConnected_pullback_horizontal_vertical⟩

end PullbackWitnesses

section AbhyankarHurwitz

private lemma natCard_vertexFiber_eq {Sq : Type*} [Finite Sq] (O : Origami Sq) (v : O.Vertices) :
    Nat.card {s : Sq // O.vertexMk s = v} = O.vertexRamification v := by
  cases nonempty_fintype Sq
  obtain ⟨x, rfl⟩ := O.vertexMk_surjective v
  classical
  rw [vertexRamification_vertexMk, ← O.cornerPerm.card_orbitSet_eq_minimalPeriod x,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun s ↦ ⟨s.1, ((O.vertexMk_eq_iff s.1 x).mp s.2).symm⟩
      invFun := fun s ↦ ⟨s.1, (O.vertexMk_eq_iff s.1 x).mpr s.2.symm⟩
      left_inv := fun s ↦ congrArg (fun t ↦ t) rfl
      right_inv := fun s ↦ congrArg (fun t ↦ t) rfl }

private lemma natCard_orbit_fiber_eq_vertexBranchingIndex
    {Sq SqB : Type*} [Finite Sq] [Finite SqB]
    {O : Origami Sq} {B : Origami SqB} {π : Sq → SqB}
    (hπ : IsCovering O B π) {v : O.Vertices} {w : B.Vertices}
    (hvw : hπ.vertexMap v = w) (t₀ : {t : SqB // B.vertexMk t = w}) :
    Nat.card {s : {s : Sq // O.vertexMk s = v} // π s.1 = t₀.1} =
      hπ.vertexBranchingIndex v := by
  cases nonempty_fintype Sq
  cases nonempty_fintype SqB
  classical
  set eB := B.vertexRamification w
  set b := hπ.vertexBranchingIndex v
  have heB_pos : 0 < eB := B.vertexRamification_pos w
  have he : O.vertexRamification v = eB * b := by
    rw [hπ.vertexRamification_eq_mul_vertexBranchingIndex v, hvw]
  have hconst : ∀ t₁ t₂ : {t : SqB // B.vertexMk t = w},
      Nat.card {s : {s : Sq // O.vertexMk s = v} // π s.1 = t₁.1} =
        Nat.card {s : {s : Sq // O.vertexMk s = v} // π s.1 = t₂.1} := fun t₁ t₂ ↦ by
    rcases (B.vertexMk_eq_iff t₁.1 t₂.1).mp (t₁.2.trans t₂.2.symm) with ⟨k, hk⟩
    refine Nat.card_congr
      { toFun := fun s ↦ ⟨⟨(O.cornerPerm ^ k) s.1.1,
          (O.vertexMk_cornerPerm_zpow_apply k s.1.1).trans s.1.2⟩,
          by rw [hπ.map_cornerPerm_zpow, s.2, hk]⟩
        invFun := fun s ↦ ⟨⟨(O.cornerPerm ^ (-k)) s.1.1,
          (O.vertexMk_cornerPerm_zpow_apply (-k) s.1.1).trans s.1.2⟩,
          by
            rw [hπ.map_cornerPerm_zpow, s.2, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add,
              neg_add_cancel, zpow_zero]
            rfl⟩
        left_inv := fun s ↦ Subtype.ext (Subtype.ext (by
          dsimp
          rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
          rfl))
        right_inv := fun s ↦ Subtype.ext (Subtype.ext (by
          dsimp
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
          rfl)) }
  have hsum : eB * b = eB * Nat.card {s : {s : Sq // O.vertexMk s = v} // π s.1 = t₀.1} := by
    let eOrb : {s : Sq // O.vertexMk s = v} ≃
        Σ t : {t : SqB // B.vertexMk t = w},
          {s : {s : Sq // O.vertexMk s = v} // π s.1 = t.1} :=
      { toFun := fun s ↦ ⟨⟨π s.1,
          (hπ.vertexMap_vertexMk s.1).symm.trans ((congrArg hπ.vertexMap s.2).trans hvw)⟩,
          ⟨s, rfl⟩⟩
        invFun := fun x ↦ x.2.1
        left_inv := fun s ↦ congrArg (fun t ↦ t) rfl
        right_inv := fun ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ ↦ by
          dsimp at hs
          subst hs
          rfl }
    have hcard : Nat.card {s : Sq // O.vertexMk s = v} = eB * b := by
      rw [natCard_vertexFiber_eq O v, he]
    rw [Nat.card_congr eOrb, Nat.card_eq_fintype_card, Fintype.card_sigma] at hcard
    have hfib_eq : ∀ t : {t : SqB // B.vertexMk t = w},
        Fintype.card {s : {s : Sq // O.vertexMk s = v} // π s.1 = t.1} =
          Nat.card {s : {s : Sq // O.vertexMk s = v} // π s.1 = t₀.1} := fun t ↦ by
      rw [← Nat.card_eq_fintype_card]
      exact hconst t t₀
    simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, natCard_vertexFiber_eq B w] at hcard
    exact hcard.symm
  exact Nat.eq_of_mul_eq_mul_left heB_pos hsum.symm

variable {Sq₁ Sq₂ SqB : Type*} [Finite Sq₁] [Finite Sq₂] [Finite SqB]

/-- Abhyankar–Hurwitz $\gcd$ joint vertex-fiber formula (`Nat.card` form): over finite square sets
`Sq₁`, `Sq₂`, `SqB`, for any vertices $v_1 \in V(O_1)$ and $v_2 \in V(O_2)$ mapping to the same base
vertex $(\pi_1)_*(v_1) = (\pi_2)_*(v_2)$ in $V(B)$, the cardinality of the joint vertex fiber in
$V(O_1 \times_B O_2)$ over $(v_1, v_2)$ equals $\gcd(e_{\pi_1}(v_1), e_{\pi_2}(v_2))$. -/
theorem natCard_jointVertexFiber_pullback
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂)
    {v₁ : O₁.Vertices} {v₂ : O₂.Vertices}
    (hv : h₁.vertexMap v₁ = h₂.vertexMap v₂) :
    Nat.card {u : (pullback h₁ h₂).Vertices //
        (isCovering_pullbackFst h₁ h₂).vertexMap u = v₁ ∧
        (isCovering_pullbackSnd h₁ h₂).vertexMap u = v₂} =
      Nat.gcd (h₁.vertexBranchingIndex v₁) (h₂.vertexBranchingIndex v₂) := by
  cases nonempty_fintype Sq₁
  cases nonempty_fintype Sq₂
  cases nonempty_fintype SqB
  classical
  set P := pullback h₁ h₂
  set pFst := isCovering_pullbackFst h₁ h₂
  set pSnd := isCovering_pullbackSnd h₁ h₂
  set w := h₁.vertexMap v₁
  set eB := B.vertexRamification w
  set b₁ := h₁.vertexBranchingIndex v₁
  set b₂ := h₂.vertexBranchingIndex v₂
  have heB_pos : 0 < eB := B.vertexRamification_pos w
  have hb₁_pos : 0 < b₁ := h₁.vertexBranchingIndex_pos v₁
  have hb₂_pos : 0 < b₂ := h₂.vertexBranchingIndex_pos v₂
  have he₁ : O₁.vertexRamification v₁ = eB * b₁ :=
    h₁.vertexRamification_eq_mul_vertexBranchingIndex v₁
  have he₂ : O₂.vertexRamification v₂ = eB * b₂ := by
    rw [h₂.vertexRamification_eq_mul_vertexBranchingIndex v₂, ← hv]
  let JSq := {x : PullbackSq π₁ π₂ // O₁.vertexMk x.1.1 = v₁ ∧ O₂.vertexMk x.1.2 = v₂}
  have hfib_orbit₁ : ∀ t : {t : SqB // B.vertexMk t = w},
      Nat.card {s₁ : {s₁ : Sq₁ // O₁.vertexMk s₁ = v₁} // π₁ s₁.1 = t.1} = b₁ :=
    natCard_orbit_fiber_eq_vertexBranchingIndex h₁ rfl
  have hfib_orbit₂ : ∀ t : {t : SqB // B.vertexMk t = w},
      Nat.card {s₂ : {s₂ : Sq₂ // O₂.vertexMk s₂ = v₂} // π₂ s₂.1 = t.1} = b₂ :=
    natCard_orbit_fiber_eq_vertexBranchingIndex h₂ hv.symm
  have hcard_JSq₁ : Nat.card JSq = eB * (b₁ * b₂) := by
    let eJSq₁ : JSq ≃ Σ t : {t : SqB // B.vertexMk t = w},
        {s₁ : {s₁ : Sq₁ // O₁.vertexMk s₁ = v₁} // π₁ s₁.1 = t.1} ×
        {s₂ : {s₂ : Sq₂ // O₂.vertexMk s₂ = v₂} // π₂ s₂.1 = t.1} :=
      { toFun := fun x ↦ ⟨⟨π₁ x.1.1.1,
          (h₁.vertexMap_vertexMk x.1.1.1).symm.trans (congrArg h₁.vertexMap x.2.1)⟩,
          (⟨⟨x.1.1.1, x.2.1⟩, rfl⟩, ⟨⟨x.1.1.2, x.2.2⟩, x.1.2.symm⟩)⟩
        invFun := fun y ↦ ⟨⟨(y.2.1.1.1, y.2.2.1.1), y.2.1.2.trans y.2.2.2.symm⟩,
          ⟨y.2.1.1.2, y.2.2.1.2⟩⟩
        left_inv := fun ⟨⟨⟨s₁, s₂⟩, h⟩, ⟨hs₁, hs₂⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨t, ht⟩, ⟨⟨⟨s₁, hs₁⟩, h₁'⟩, ⟨⟨s₂, hs₂⟩, h₂'⟩⟩⟩ ↦ by
          dsimp at h₁' h₂'
          subst h₁'
          ext <;> simp }
    rw [Nat.card_congr eJSq₁, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hprod : ∀ t : {t : SqB // B.vertexMk t = w},
        Fintype.card ({s₁ : {s₁ : Sq₁ // O₁.vertexMk s₁ = v₁} // π₁ s₁.1 = t.1} ×
          {s₂ : {s₂ : Sq₂ // O₂.vertexMk s₂ = v₂} // π₂ s₂.1 = t.1}) = b₁ * b₂ := fun t ↦ by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hfib_orbit₁ t, hfib_orbit₂ t]
    simp_rw [hprod, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      natCard_vertexFiber_eq B w]
    rfl
  let JF := {u : P.Vertices // pFst.vertexMap u = v₁ ∧ pSnd.vertexMap u = v₂}
  have hcard_JSq₂ : Nat.card JSq = Nat.card JF * Nat.lcm (eB * b₁) (eB * b₂) := by
    let eJSq₂ : JSq ≃ Σ u : JF, {x : PullbackSq π₁ π₂ // P.vertexMk x = u.1} :=
      { toFun := fun x ↦ ⟨⟨P.vertexMk x.1, x.2.1, x.2.2⟩, ⟨x.1, rfl⟩⟩
        invFun := fun y ↦ ⟨y.2.1,
          ⟨(pFst.vertexMap_vertexMk y.2.1).symm.trans
              ((congrArg pFst.vertexMap y.2.2).trans y.1.2.1),
           (pSnd.vertexMap_vertexMk y.2.1).symm.trans
              ((congrArg pSnd.vertexMap y.2.2).trans y.1.2.2)⟩⟩
        left_inv := fun x ↦ congrArg (fun t ↦ t) rfl
        right_inv := fun ⟨⟨u, hu₁, hu₂⟩, ⟨x, hx⟩⟩ ↦ by
          dsimp at hx
          subst hx
          rfl }
    rw [Nat.card_congr eJSq₂, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have horb : ∀ u : JF,
        Fintype.card {x : PullbackSq π₁ π₂ // P.vertexMk x = u.1} =
          Nat.lcm (eB * b₁) (eB * b₂) := fun u ↦ by
      obtain ⟨x, hx⟩ := P.vertexMk_surjective u.1
      have h1_eq : O₁.vertexMk x.1.1 = v₁ :=
        (pFst.vertexMap_vertexMk x).symm.trans ((congrArg pFst.vertexMap hx).trans u.2.1)
      have h2_eq : O₂.vertexMk x.1.2 = v₂ :=
        (pSnd.vertexMap_vertexMk x).symm.trans ((congrArg pSnd.vertexMap hx).trans u.2.2)
      rw [← Nat.card_eq_fintype_card, natCard_vertexFiber_eq P u.1, ← hx,
        vertexRamification_pullback, h1_eq, h2_eq, he₁, he₂]
    simp_rw [horb, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have heq_mul : Nat.card JF * Nat.lcm b₁ b₂ = b₁ * b₂ := by
    have h := hcard_JSq₂.symm.trans hcard_JSq₁
    rw [Nat.lcm_mul_left, ← mul_assoc, mul_comm (Nat.card JF) eB, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left heB_pos h
  have hlcm_pos : 0 < Nat.lcm b₁ b₂ :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hb₁_pos.ne' hb₂_pos.ne')
  exact Nat.eq_of_mul_eq_mul_right hlcm_pos (heq_mul.trans (Nat.gcd_mul_lcm b₁ b₂).symm)

/-- Abhyankar–Hurwitz $\gcd$ joint vertex-fiber formula (`Finset.filter` cardinality form): over
finite square sets `Sq₁`, `Sq₂`, `SqB`, for any vertices $v_1 \in V(O_1)$ and $v_2 \in V(O_2)$
mapping to the same base vertex $(\pi_1)_*(v_1) = (\pi_2)_*(v_2)$ in $V(B)$, the `Finset.filter`
cardinality of vertices $u \in V(O_1 \times_B O_2)$ with $(\mathrm{pr}_1)_*(u) = v_1$ and
$(\mathrm{pr}_2)_*(u) = v_2$ equals $\gcd(e_{\pi_1}(v_1), e_{\pi_2}(v_2))$. -/
theorem card_filter_jointVertexFiber_pullback
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {B : Origami SqB}
    {π₁ : Sq₁ → SqB} {π₂ : Sq₂ → SqB}
    (h₁ : IsCovering O₁ B π₁) (h₂ : IsCovering O₂ B π₂)
    [DecidableEq O₁.Vertices] [DecidableEq O₂.Vertices]
    {v₁ : O₁.Vertices} {v₂ : O₂.Vertices}
    (hv : h₁.vertexMap v₁ = h₂.vertexMap v₂) :
    (Finset.univ.filter (fun u : (pullback h₁ h₂).Vertices ↦
        (isCovering_pullbackFst h₁ h₂).vertexMap u = v₁ ∧
        (isCovering_pullbackSnd h₁ h₂).vertexMap u = v₂)).card =
      Nat.gcd (h₁.vertexBranchingIndex v₁) (h₂.vertexBranchingIndex v₂) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact natCard_jointVertexFiber_pullback h₁ h₂ hv

end AbhyankarHurwitz

end Origami

end Dynamics
