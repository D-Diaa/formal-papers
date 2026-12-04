module

public import PaperLib.Topology.FiberBundle.RankOneLocalSystem.Basic

/-!
# Rank-One Transition Cocycle and Local System Isomorphisms

Building on `PaperLib.RankOneLocalSystem.RankOneCocycle`, this module formalizes open-cover cocycle
isomorphisms (chartwise unit gauge transformations $\alpha_i : U_i \to R^\times$) between rank-one
transition cocycles relative to an open cover $U : I \to \mathrm{Opens}(X)$, locally constant
local system isomorphisms on topological spaces, groupoid operations (`refl`, `symm`, `trans`),
functorial pullbacks along continuous maps and unit push-outs, coboundary trivializations attached
to `∀ i : I, LocallyConstant ↥(U i) Rˣ` families, section transport, hom-bundle section
realizations in $\mathcal{L}_2 \otimes_R \mathcal{L}_1^{-1}$, and induced $R$-linear equivalences
on locally constant and compactly supported locally constant section submodules, all inside
`namespace PaperLib.RankOneLocalSystem`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RankOneLocalSystem.RankOneCocycleIso`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantIso`: cocycle isomorphisms with chartwise
  intertwining unit scalings on $U_i$ and the mixin class characterizing locally constant
  isomorphisms on topological spaces.
- `PaperLib.RankOneLocalSystem.RankOneCocycleIso.refl`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.symm`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.trans`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.pullback`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.mapUnits`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.ofCoboundary`: groupoid, functorial, and
  coboundary trivialization constructions.
- `PaperLib.RankOneLocalSystem.RankOneCocycleIso.mapSection`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.toHomSection`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.locallyConstantSectionLinearEquiv`, and
  `compactlySupportedLocallyConstantSectionLinearEquiv` (in
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso`): section transport, hom-bundle realization, and
  induced $R$-linear equivalences on locally constant and compactly supported locally constant
  section submodules.

## Main results

- `PaperLib.RankOneLocalSystem.RankOneCocycleIso.map_sectionOn`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.map_section`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.sectionSupport_mapSection`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.isSection_toHomSection`
- `PaperLib.RankOneLocalSystem.IsLocallyConstantIso.map_locallyConstantSection`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantIso.map_compactlySupportedLocallyConstantSection`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantIso.isLocallyConstantSection_toHomSection`
- `PaperLib.RankOneLocalSystem.exists_isLocallyConstantIso_nontrivial`,
  `PaperLib.RankOneLocalSystem.exists_not_isLocallyConstantIso`

## References

- P. Deligne, *Équations Différentielles à Points Singuliers Réguliers*, Lecture Notes in
  Mathematics 163, Springer, Berlin, 1970, DOI:10.1007/bfb0061194.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332, Springer, Berlin, 2006, DOI:10.1007/3-540-27950-4.
- D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer-Verlag,
  New York, 1994, DOI:10.1007/978-1-4757-2261-1.
-/

public section

namespace PaperLib.RankOneLocalSystem

section CocycleIsomorphisms

/-- Let $I$ be an index type, $X$ a topological space, $U : I \to \mathrm{Opens}(X)$ an open
cover, and $R$ a semiring. A `RankOneCocycleIso` represents a cocycle isomorphism (chartwise unit
gauge transformation) $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ between rank-one transition
cocycles via chartwise unit scaling maps $\alpha_i : U_i \to R^\times$ satisfying
$\alpha_i(x) g_{1,ij}(x) = g_{2,ij}(x) \alpha_j(x)$ on $U_i \cap U_j$. -/
structure RankOneCocycleIso {I X R : Type*} [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} [Semiring R]
    (L₁ L₂ : RankOneCocycle U R) where
  /-- Chartwise unit scaling maps $\alpha_i : U_i \to R^\times$. -/
  scale : ∀ i : I, ↥(U i) → Rˣ
  /-- Intertwining identity $\alpha_i(x) g_{1,ij}(x) = g_{2,ij}(x) \alpha_j(x)$ on
  $U_i \cap U_j$. -/
  scale_mul_transition' :
    ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      scale i ⟨x, hi⟩ * L₁.transition i j ⟨x, hi, hj⟩ =
        L₂.transition i j ⟨x, hi, hj⟩ * scale j ⟨x, hj⟩

namespace RankOneCocycleIso

variable {I X Y R S : Type*}

/-- Two cocycle isomorphisms coincide when their chartwise unit scaling maps agree pointwise. -/
@[ext] lemma ext [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} {α β : RankOneCocycleIso L₁ L₂}
    (h : ∀ (i : I) (x : ↥(U i)), α.scale i x = β.scale i x) : α = β := by
  cases α; cases β
  simp only [mk.injEq]
  funext i x; exact h i x

@[simp] lemma mk_scale [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (scale : ∀ i : I, ↥(U i) → Rˣ)
    (h_inter :
      ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
        scale i ⟨x, hi⟩ * L₁.transition i j ⟨x, hi, hj⟩ =
          L₂.transition i j ⟨x, hi, hj⟩ * scale j ⟨x, hj⟩)
    (i : I) (x : ↥(U i)) : (mk scale h_inter).scale i x = scale i x := by rfl

/-- Intertwining identity $\alpha_i(x) g_{1,ij}(x) = g_{2,ij}(x) \alpha_j(x)$ on $U_i \cap U_j$.
-/
lemma scale_mul_transition [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    α.scale i ⟨x, hi⟩ * L₁.transition i j ⟨x, hi, hj⟩ =
      L₂.transition i j ⟨x, hi, hj⟩ * α.scale j ⟨x, hj⟩ :=
  α.scale_mul_transition' i j x hi hj

/-- Identity cocycle isomorphism $\mathrm{id}_{\mathcal{L}} : \mathcal{L} \to \mathcal{L}$ with
constant unit scaling $1$. -/
def refl [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) : RankOneCocycleIso L L where
  scale _ _ := 1
  scale_mul_transition' _ _ _ _ _ := by rw [one_mul, mul_one]

lemma refl_def [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) :
    refl L = ⟨fun _ _ ↦ 1, fun _ _ _ _ _ ↦ by rw [one_mul, mul_one]⟩ := by rfl

@[simp, grind =] lemma refl_scale [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (i : I) (x : ↥(U i)) :
    (refl L).scale i x = 1 := by rfl

/-- Inverse cocycle isomorphism $\alpha^{-1} : \mathcal{L}_2 \to \mathcal{L}_1$ with inverted
chartwise unit scalings $\alpha_i(x)^{-1}$. -/
def symm [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) :
    RankOneCocycleIso L₂ L₁ where
  scale i x := (α.scale i x)⁻¹
  scale_mul_transition' i j x hi hj := by
    calc
      (α.scale i ⟨x, hi⟩)⁻¹ * L₂.transition i j ⟨x, hi, hj⟩ =
          (α.scale i ⟨x, hi⟩)⁻¹ * (L₂.transition i j ⟨x, hi, hj⟩ * α.scale j ⟨x, hj⟩) *
            (α.scale j ⟨x, hj⟩)⁻¹ := by
        rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      _ = (α.scale i ⟨x, hi⟩)⁻¹ * (α.scale i ⟨x, hi⟩ * L₁.transition i j ⟨x, hi, hj⟩) *
            (α.scale j ⟨x, hj⟩)⁻¹ := by
        rw [α.scale_mul_transition i j x hi hj]
      _ = L₁.transition i j ⟨x, hi, hj⟩ * (α.scale j ⟨x, hj⟩)⁻¹ := by
        rw [← mul_assoc (α.scale i ⟨x, hi⟩)⁻¹, inv_mul_cancel, one_mul]

lemma symm_def [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) :
    α.symm = ⟨fun i x ↦ (α.scale i x)⁻¹, fun i j x hi hj ↦ by
      calc
        (α.scale i ⟨x, hi⟩)⁻¹ * L₂.transition i j ⟨x, hi, hj⟩ =
            (α.scale i ⟨x, hi⟩)⁻¹ * (L₂.transition i j ⟨x, hi, hj⟩ * α.scale j ⟨x, hj⟩) *
              (α.scale j ⟨x, hj⟩)⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
        _ = (α.scale i ⟨x, hi⟩)⁻¹ * (α.scale i ⟨x, hi⟩ * L₁.transition i j ⟨x, hi, hj⟩) *
              (α.scale j ⟨x, hj⟩)⁻¹ := by
          rw [α.scale_mul_transition i j x hi hj]
        _ = L₁.transition i j ⟨x, hi, hj⟩ * (α.scale j ⟨x, hj⟩)⁻¹ := by
          rw [← mul_assoc (α.scale i ⟨x, hi⟩)⁻¹, inv_mul_cancel, one_mul]⟩ := by rfl

@[simp, grind =] lemma symm_scale [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (i : I) (x : ↥(U i)) :
    α.symm.scale i x = (α.scale i x)⁻¹ := by rfl

/-- Inverting a cocycle isomorphism twice recovers the original isomorphism. -/
@[simp, grind =] lemma symm_symm [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) : α.symm.symm = α :=
  ext fun i x ↦ _root_.inv_inv (α.scale i x)

@[simp, grind =] lemma symm_refl [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    (refl L).symm = refl L := ext fun _ _ ↦ inv_one

/-- Composition $\beta \circ \alpha : \mathcal{L}_1 \to \mathcal{L}_3$ of two cocycle isomorphisms
$\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ and $\beta : \mathcal{L}_2 \to \mathcal{L}_3$ with
product scaling $(\beta \circ \alpha)_i(x) = \beta_i(x) \alpha_i(x)$. -/
def trans [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ L₃ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (β : RankOneCocycleIso L₂ L₃) : RankOneCocycleIso L₁ L₃ where
  scale i x := β.scale i x * α.scale i x
  scale_mul_transition' i j x hi hj := by
    rw [mul_assoc, α.scale_mul_transition i j x hi hj, ← mul_assoc,
      β.scale_mul_transition i j x hi hj, mul_assoc]

lemma trans_def [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ L₃ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (β : RankOneCocycleIso L₂ L₃) :
    α.trans β = ⟨fun i x ↦ β.scale i x * α.scale i x, fun i j x hi hj ↦ by
      rw [mul_assoc, α.scale_mul_transition i j x hi hj, ← mul_assoc,
        β.scale_mul_transition i j x hi hj, mul_assoc]⟩ := by
  rfl

@[simp, grind =] lemma trans_scale [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ L₃ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (β : RankOneCocycleIso L₂ L₃) (i : I) (x : ↥(U i)) :
    (α.trans β).scale i x = β.scale i x * α.scale i x := by rfl

@[simp, grind =] lemma refl_trans [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) : (refl L₁).trans α = α :=
  ext fun i x ↦ mul_one (α.scale i x)

@[simp, grind =] lemma trans_refl [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) : α.trans (refl L₂) = α :=
  ext fun i x ↦ one_mul (α.scale i x)

/-- Associativity of composition of cocycle isomorphisms. -/
lemma trans_assoc [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ L₃ L₄ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (β : RankOneCocycleIso L₂ L₃) (γ : RankOneCocycleIso L₃ L₄) :
    (α.trans β).trans γ = α.trans (β.trans γ) :=
  ext fun i x ↦ (mul_assoc (γ.scale i x) (β.scale i x) (α.scale i x)).symm

@[simp, grind =] lemma trans_symm_self [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) : α.trans α.symm = refl L₁ :=
  ext fun i x ↦ inv_mul_cancel (α.scale i x)

@[simp, grind =] lemma symm_trans_self [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) : α.symm.trans α = refl L₂ :=
  ext fun i x ↦ mul_inv_cancel (α.scale i x)

/-- Pullback $f^*\alpha : f^*\mathcal{L}_1 \to f^*\mathcal{L}_2$ of a cocycle isomorphism along
a continuous map $f : C(X, Y)$ with scaling $(f^*\alpha)_i(x) = \alpha_i(f(x))$. -/
def pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L₁ L₂ : RankOneCocycle V R}
    (f : C(X, Y)) (α : RankOneCocycleIso L₁ L₂) :
    RankOneCocycleIso (L₁.pullback f) (L₂.pullback f) where
  scale i x := α.scale i ⟨f x.1, x.2⟩
  scale_mul_transition' i j x hi hj := by
    simp only [RankOneCocycle.pullback_transition]
    exact α.scale_mul_transition i j (f x) hi hj

lemma pullback_def [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L₁ L₂ : RankOneCocycle V R}
    (f : C(X, Y)) (α : RankOneCocycleIso L₁ L₂) :
    α.pullback f =
      ⟨fun i x ↦ α.scale i ⟨f x.1, x.2⟩,
        fun i j x hi hj ↦ by
          simp only [RankOneCocycle.pullback_transition]
          exact α.scale_mul_transition i j (f x) hi hj⟩ := by
  rfl

@[simp, grind =] lemma pullback_scale [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L₁ L₂ : RankOneCocycle V R}
    (f : C(X, Y)) (α : RankOneCocycleIso L₁ L₂) (i : I)
    (x : ↥(TopologicalSpace.Opens.comap f (V i))) :
    (α.pullback f).scale i x = α.scale i ⟨f x.1, x.2⟩ := by rfl

/-- Unit push-out $\rho_*\alpha : \rho_*\mathcal{L}_1 \to \rho_*\mathcal{L}_2$ of a cocycle
isomorphism along a multiplicative homomorphism $\rho : R^\times \to S^\times$. -/
def mapUnits [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (ρ : Rˣ →* Sˣ) (α : RankOneCocycleIso L₁ L₂) :
    RankOneCocycleIso (L₁.mapUnits ρ) (L₂.mapUnits ρ) where
  scale i x := ρ (α.scale i x)
  scale_mul_transition' i j x hi hj := by
    simp only [RankOneCocycle.mapUnits_transition, ← map_mul,
      α.scale_mul_transition i j x hi hj]

lemma mapUnits_def [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (ρ : Rˣ →* Sˣ) (α : RankOneCocycleIso L₁ L₂) :
    α.mapUnits ρ = ⟨fun i x ↦ ρ (α.scale i x), fun i j x hi hj ↦ by
      simp only [RankOneCocycle.mapUnits_transition, ← map_mul,
        α.scale_mul_transition i j x hi hj]⟩ := by
  rfl

@[simp, grind =] lemma mapUnits_scale [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (ρ : Rˣ →* Sˣ) (α : RankOneCocycleIso L₁ L₂) (i : I) (x : ↥(U i)) :
    (α.mapUnits ρ).scale i x = ρ (α.scale i x) := by rfl

/-- Coboundary trivialization from $\underline{R}$ to `RankOneCocycle.ofCoboundary U hU s`
attached to a chart-domain locally constant unit family
`s : ∀ i : I, LocallyConstant ↥(U i) Rˣ`, with scaling $\alpha_i(x) = s_i(x)$. -/
def ofCoboundary [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    RankOneCocycleIso (RankOneCocycle.trivial U R hU) (RankOneCocycle.ofCoboundary U hU s) where
  scale i x := s i x
  scale_mul_transition' i j x hi hj := by
    simp only [RankOneCocycle.trivial_transition, RankOneCocycle.ofCoboundary_transition,
      mul_one, mul_assoc, inv_mul_cancel]

lemma ofCoboundary_def [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    ofCoboundary U hU s =
      ⟨fun i x ↦ s i x, fun i j x hi hj ↦ by
        simp only [RankOneCocycle.trivial_transition, RankOneCocycle.ofCoboundary_transition,
          mul_one, mul_assoc, inv_mul_cancel]⟩ := by
  rfl

@[simp, grind =] lemma ofCoboundary_scale [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) (i : I) (x : ↥(U i)) :
    (ofCoboundary U hU s).scale i x = s i x := by rfl

/-- Section transport along a cocycle isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ over a
semiring $R$, acting on $\varphi : \forall i, U_i \to R$ by
$(\alpha \cdot \varphi)_i(x) = (\alpha_i(x) : R) \varphi_i(x)$. -/
def mapSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (φ : ∀ i : I, ↥(U i) → R) : ∀ i : I, ↥(U i) → R :=
  fun i x ↦ (α.scale i x : R) * φ i x

lemma mapSection_def [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (φ : ∀ i : I, ↥(U i) → R) :
    α.mapSection φ = fun i x ↦ (α.scale i x : R) * φ i x := by rfl

@[simp, grind =] lemma mapSection_apply [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (φ : ∀ i : I, ↥(U i) → R) (i : I) (x : ↥(U i)) :
    α.mapSection φ i x = (α.scale i x : R) * φ i x := by rfl

@[simp, grind =] lemma refl_mapSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (φ : ∀ i : I, ↥(U i) → R) :
    (refl L).mapSection φ = φ := by
  ext i x
  simp only [mapSection_apply, refl_scale, Units.val_one, one_mul]

/-- Functoriality of `RankOneCocycleIso.mapSection` under composition of cocycle isomorphisms. -/
lemma trans_mapSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ L₃ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (β : RankOneCocycleIso L₂ L₃) (φ : ∀ i : I, ↥(U i) → R) :
    (α.trans β).mapSection φ = β.mapSection (α.mapSection φ) := by
  ext i x
  simp only [mapSection_apply, trans_scale, Units.val_mul, mul_assoc]

@[simp, grind =] lemma symm_mapSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (φ : ∀ i : I, ↥(U i) → R) :
    α.symm.mapSection (α.mapSection φ) = φ := by
  ext i x
  simp only [mapSection_apply, symm_scale, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

@[simp, grind =] lemma mapSection_symm [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (ψ : ∀ i : I, ↥(U i) → R) :
    α.mapSection (α.symm.mapSection ψ) = ψ := by
  ext i x
  simp only [mapSection_apply, symm_scale, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mul]

/-- Section transport along a cocycle isomorphism preserves the global support `sectionSupport`
in $X$, by invertibility of the unit scaling factors $\alpha_i(x) \in R^\times$. -/
@[simp, grind =] lemma sectionSupport_mapSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (φ : ∀ i : I, ↥(U i) → R) :
    sectionSupport U (α.mapSection φ) = sectionSupport U φ := by
  ext x
  simp only [mem_sectionSupport, mapSection_apply]
  constructor
  · rintro ⟨i, hi, hne⟩
    exact ⟨i, hi, fun h0 ↦ hne (by rw [h0, mul_zero])⟩
  · rintro ⟨i, hi, hne⟩
    refine ⟨i, hi, fun h0 ↦ hne ?_⟩
    have h1 := congr_arg (fun r : R ↦ ((α.scale i ⟨x, hi⟩)⁻¹ : Rˣ) * r) h0
    simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      mul_zero] using h1

/-- Underlying $R$-valued chart family $h_\alpha : \forall i, U_i \to R$ of a cocycle isomorphism
$\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ over a semiring $R$, given by
$h_{\alpha, i}(x) = (\alpha_i(x) : R)$. -/
def toHomSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) :
    ∀ i : I, ↥(U i) → R :=
  fun i x ↦ (α.scale i x : R)

lemma toHomSection_def [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) :
    α.toHomSection = fun i x ↦ (α.scale i x : R) := by rfl

@[simp, grind =] lemma toHomSection_apply [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (i : I) (x : ↥(U i)) :
    α.toHomSection i x = (α.scale i x : R) := by rfl

/-- Pointwise multiplication by `RankOneCocycleIso.toHomSection` agrees with section transport
`RankOneCocycleIso.mapSection`. -/
lemma toHomSection_mul_eq_mapSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (φ : ∀ i : I, ↥(U i) → R) :
    α.toHomSection * φ = α.mapSection φ := by rfl

/-- Every cocycle isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ transports local sections
of $\mathcal{L}_1$ on $W \subseteq X$ to local sections of $\mathcal{L}_2$ on $W$. -/
lemma map_sectionOn [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    {W : Set X} {φ : ∀ i : I, ↥(U i) → R} (hφ : IsSectionOn L₁ W φ) :
    IsSectionOn L₂ W (α.mapSection φ) := by
  rw [isSectionOn_iff] at hφ ⊢
  intro i j x hx hi hj
  have h := congr_arg ((↑) : Rˣ → R) (α.scale_mul_transition i j x hi hj)
  simp only [Units.val_mul] at h
  simp only [mapSection_apply, hφ i j x hx hi hj, ← mul_assoc, h]

/-- Transport along $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ preserves local sections on
$W \subseteq X$ in both directions. -/
lemma isSectionOn_mapSection_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) {W : Set X} {φ : ∀ i : I, ↥(U i) → R} :
    IsSectionOn L₂ W (α.mapSection φ) ↔ IsSectionOn L₁ W φ :=
  ⟨fun h ↦ α.symm_mapSection φ ▸ α.symm.map_sectionOn h, α.map_sectionOn⟩

/-- Every cocycle isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ transports global sections
of $\mathcal{L}_1$ on $X$ to global sections of $\mathcal{L}_2$ on $X$. -/
lemma map_section [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    {φ : ∀ i : I, ↥(U i) → R} (hφ : IsSection L₁ φ) : IsSection L₂ (α.mapSection φ) := by
  rw [← isSectionOn_univ_iff]
  exact α.map_sectionOn (hφ.isSectionOn Set.univ)

/-- Transport along $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ preserves global sections on $X$ in
both directions. -/
lemma isSection_mapSection_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) {φ : ∀ i : I, ↥(U i) → R} :
    IsSection L₂ (α.mapSection φ) ↔ IsSection L₁ φ :=
  ⟨fun h ↦ α.symm_mapSection φ ▸ α.symm.map_section h, α.map_section⟩

end RankOneCocycleIso

end CocycleIsomorphisms

section LocallyConstantIsomorphisms

variable {I X Y R S : Type*}

/-- Mixin class asserting that a cocycle isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ on a
topological space $X$ relative to an open cover $U$ over a semiring $R$ has locally constant
chartwise scaling maps $x \mapsto (\alpha_i(x) : R)$ on $U_i$. -/
class IsLocallyConstantIso [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) : Prop where
  /-- Each chartwise scaling map $x \mapsto (\alpha_i(x) : R)$ is locally constant on $U_i$. -/
  isLocallyConstant_scale : ∀ i : I, IsLocallyConstant (fun x : ↥(U i) ↦ (α.scale i x : R))

@[grind =] lemma isLocallyConstantIso_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) :
    IsLocallyConstantIso α ↔
      ∀ i : I, IsLocallyConstant (fun x : ↥(U i) ↦ (α.scale i x : R)) :=
  ⟨fun h ↦ h.isLocallyConstant_scale, fun h ↦ ⟨h⟩⟩

/-- Each $R$-valued chart scaling map of a locally constant cocycle isomorphism is locally constant
on $U_i$. -/
lemma IsLocallyConstantIso.isLocallyConstant [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α) (i : I) :
    IsLocallyConstant (fun x : ↥(U i) ↦ (α.scale i x : R)) :=
  hα.isLocallyConstant_scale i

/-- Each $R^\times$-valued chart scaling map of a locally constant cocycle isomorphism is locally
constant on $U_i$. -/
lemma IsLocallyConstantIso.isLocallyConstant_units [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α) (i : I) :
    IsLocallyConstant (α.scale i) :=
  isLocallyConstant_units_of_val (hα.isLocallyConstant i)

namespace RankOneCocycleIso

/-- The identity cocycle isomorphism `RankOneCocycleIso.refl` on a topological space has locally
constant scaling. -/
instance instIsLocallyConstantIsoRefl [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    IsLocallyConstantIso (refl L) :=
  ⟨fun _ ↦ IsLocallyConstant.const 1⟩

/-- The identity cocycle isomorphism `RankOneCocycleIso.refl` satisfies `IsLocallyConstantIso`. -/
lemma isLocallyConstantIso_refl [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    IsLocallyConstantIso (refl L) := inferInstance

/-- Inverting a locally constant cocycle isomorphism preserves `IsLocallyConstantIso`. -/
instance instIsLocallyConstantIsoSymm [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) [hα : IsLocallyConstantIso α] :
    IsLocallyConstantIso α.symm :=
  ⟨fun i ↦ (hα.isLocallyConstant_units i).comp fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R)⟩

/-- Composing two locally constant cocycle isomorphisms preserves `IsLocallyConstantIso`. -/
instance instIsLocallyConstantIsoTrans [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ L₃ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (β : RankOneCocycleIso L₂ L₃)
    [hα : IsLocallyConstantIso α] [hβ : IsLocallyConstantIso β] :
    IsLocallyConstantIso (α.trans β) :=
  ⟨fun i ↦ (hβ.isLocallyConstant i).mul (hα.isLocallyConstant i)⟩

/-- Pushing a locally constant cocycle isomorphism forward along $\rho : R^\times \to S^\times$
preserves `IsLocallyConstantIso`. -/
instance instIsLocallyConstantIsoMapUnits [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (ρ : Rˣ →* Sˣ) (α : RankOneCocycleIso L₁ L₂) [hα : IsLocallyConstantIso α] :
    IsLocallyConstantIso (α.mapUnits ρ) :=
  ⟨fun i ↦ (hα.isLocallyConstant_units i).comp fun u : Rˣ ↦ (ρ u : S)⟩

/-- The coboundary trivialization `RankOneCocycleIso.ofCoboundary` has locally constant scaling. -/
instance instIsLocallyConstantIsoOfCoboundary [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    IsLocallyConstantIso (ofCoboundary U hU s) :=
  ⟨fun i ↦ (s i).isLocallyConstant.comp Units.val⟩

/-- Every coboundary trivialization `RankOneCocycleIso.ofCoboundary` satisfies
`IsLocallyConstantIso`. -/
lemma isLocallyConstantIso_ofCoboundary [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    IsLocallyConstantIso (ofCoboundary U hU s) := inferInstance

end RankOneCocycleIso

/-- The inverse of a locally constant cocycle isomorphism is locally constant. -/
lemma IsLocallyConstantIso.symm [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α) :
    IsLocallyConstantIso α.symm :=
  ⟨fun i ↦ (hα.isLocallyConstant_units i).comp fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R)⟩

/-- Inversion preserves `IsLocallyConstantIso` in both directions. -/
lemma isLocallyConstantIso_symm_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) :
    IsLocallyConstantIso α.symm ↔ IsLocallyConstantIso α :=
  ⟨fun h ↦ α.symm_symm ▸ h.symm, fun h ↦ h.symm⟩

/-- The composition of two locally constant cocycle isomorphisms is locally constant. -/
lemma IsLocallyConstantIso.trans [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ L₃ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} {β : RankOneCocycleIso L₂ L₃}
    (hα : IsLocallyConstantIso α) (hβ : IsLocallyConstantIso β) :
    IsLocallyConstantIso (α.trans β) :=
  ⟨fun i ↦ (hβ.isLocallyConstant i).mul (hα.isLocallyConstant i)⟩

/-- Pushing a locally constant cocycle isomorphism forward along $\rho : R^\times \to S^\times$
yields a locally constant cocycle isomorphism over $S$. -/
lemma IsLocallyConstantIso.mapUnits [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} (ρ : Rˣ →* Sˣ) {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α) :
    IsLocallyConstantIso (α.mapUnits ρ) :=
  ⟨fun i ↦ (hα.isLocallyConstant_units i).comp fun u : Rˣ ↦ (ρ u : S)⟩

/-- Pulling back a locally constant cocycle isomorphism along a continuous map $f : C(X, Y)$
yields a locally constant cocycle isomorphism on $X$. -/
lemma IsLocallyConstantIso.pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L₁ L₂ : RankOneCocycle V R} (f : C(X, Y))
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α) :
    IsLocallyConstantIso (α.pullback f) :=
  ⟨fun i ↦ (hα.isLocallyConstant i).comp_continuous
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)⟩

/-- Transport along a locally constant cocycle isomorphism preserves locally constant global
sections. -/
lemma IsLocallyConstantIso.map_locallyConstantSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α)
    {φ : ∀ i : I, ↥(U i) → R} (hφ : IsLocallyConstantSection L₁ φ) :
    IsLocallyConstantSection L₂ (α.mapSection φ) :=
  (isLocallyConstantSection_iff L₂ _).mpr
    ⟨α.map_section hφ.isSection, fun i ↦ (hα.isLocallyConstant i).mul (hφ.isLocallyConstant i)⟩

/-- Transport along a locally constant cocycle isomorphism preserves locally constant global
sections in both directions. -/
lemma IsLocallyConstantIso.isLocallyConstantSection_mapSection_iff [TopologicalSpace X]
    [Semiring R] {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α)
    {φ : ∀ i : I, ↥(U i) → R} :
    IsLocallyConstantSection L₂ (α.mapSection φ) ↔ IsLocallyConstantSection L₁ φ :=
  ⟨fun h ↦ α.symm_mapSection φ ▸ hα.symm.map_locallyConstantSection h,
    hα.map_locallyConstantSection⟩

/-- Transport along a locally constant cocycle isomorphism preserves compactly supported locally
constant global sections. -/
lemma IsLocallyConstantIso.map_compactlySupportedLocallyConstantSection [TopologicalSpace X]
    [Semiring R] {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α)
    {φ : ∀ i : I, ↥(U i) → R} (hφ : IsCompactlySupportedLocallyConstantSection L₁ φ) :
    IsCompactlySupportedLocallyConstantSection L₂ (α.mapSection φ) :=
  (isCompactlySupportedLocallyConstantSection_iff L₂ _).mpr
    ⟨hα.map_locallyConstantSection hφ.isLocallyConstantSection, by
      rw [α.sectionSupport_mapSection]
      exact hφ.isCompact_closure_sectionSupport⟩

/-- Transport along a locally constant cocycle isomorphism preserves compactly supported locally
constant global sections in both directions. -/
lemma IsLocallyConstantIso.isCompactlySupportedLocallyConstantSection_mapSection_iff
    [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} {α : RankOneCocycleIso L₁ L₂}
    (hα : IsLocallyConstantIso α) {φ : ∀ i : I, ↥(U i) → R} :
    IsCompactlySupportedLocallyConstantSection L₂ (α.mapSection φ) ↔
      IsCompactlySupportedLocallyConstantSection L₁ φ :=
  ⟨fun h ↦ α.symm_mapSection φ ▸ hα.symm.map_compactlySupportedLocallyConstantSection h,
    hα.map_compactlySupportedLocallyConstantSection⟩

end LocallyConstantIsomorphisms

section CommCocycleIsomorphisms

variable {I X R : Type*} [TopologicalSpace X] [CommSemiring R]

namespace RankOneCocycleIso

/-- Over a commutative semiring $R$, the underlying chart family `RankOneCocycleIso.toHomSection` of
any cocycle isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ is a global section of
$\mathcal{L}_2 \otimes_R \mathcal{L}_1^{-1}$. -/
lemma isSection_toHomSection {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) :
    IsSection (L₂.tensor L₁.inv) α.toHomSection := by
  rw [isSection_iff]
  intro i j x hi hj
  have hu : α.scale i ⟨x, hi⟩ =
      (L₂.transition i j ⟨x, hi, hj⟩ * (L₁.transition i j ⟨x, hi, hj⟩)⁻¹) *
        α.scale j ⟨x, hj⟩ := by
    calc
      α.scale i ⟨x, hi⟩ =
          (α.scale i ⟨x, hi⟩ * L₁.transition i j ⟨x, hi, hj⟩) *
            (L₁.transition i j ⟨x, hi, hj⟩)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = (L₂.transition i j ⟨x, hi, hj⟩ * α.scale j ⟨x, hj⟩) *
            (L₁.transition i j ⟨x, hi, hj⟩)⁻¹ := by
        rw [α.scale_mul_transition i j x hi hj]
      _ = (L₂.transition i j ⟨x, hi, hj⟩ * (L₁.transition i j ⟨x, hi, hj⟩)⁻¹) *
            α.scale j ⟨x, hj⟩ := by
        rw [mul_assoc, mul_comm (α.scale j ⟨x, hj⟩), ← mul_assoc]
  simpa only [toHomSection_apply, RankOneCocycle.tensor_transition,
    RankOneCocycle.inv_transition, Units.val_mul] using congr_arg ((↑) : Rˣ → R) hu

end RankOneCocycleIso

end CommCocycleIsomorphisms

section CommLocallyConstantIsomorphisms

variable {I X R : Type*} [TopologicalSpace X] [CommSemiring R]

/-- Over a commutative semiring $R$, if $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ is a locally
constant cocycle isomorphism on $X$, then `RankOneCocycleIso.toHomSection` is a locally constant
global section of $\mathcal{L}_2 \otimes_R \mathcal{L}_1^{-1}$. -/
lemma IsLocallyConstantIso.isLocallyConstantSection_toHomSection
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α) :
    IsLocallyConstantSection (L₂.tensor L₁.inv) α.toHomSection :=
  (isLocallyConstantSection_iff _ _).mpr ⟨α.isSection_toHomSection, hα.isLocallyConstant⟩

namespace RankOneCocycleIso

/-- Induced $R$-linear equivalence
$\Gamma^{\mathrm{lc}}(X, \mathcal{L}_1) \simeq_R \Gamma^{\mathrm{lc}}(X, \mathcal{L}_2)$ on
locally constant section submodules associated to a locally constant cocycle isomorphism
$\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ over a commutative semiring $R$. -/
def locallyConstantSectionLinearEquiv {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) [hα : IsLocallyConstantIso α] :
    locallyConstantSectionSubmodule L₁ ≃ₗ[R] locallyConstantSectionSubmodule L₂ where
  toFun φ := ⟨α.mapSection φ.1, mem_locallyConstantSectionSubmodule_iff.mpr
    (hα.map_locallyConstantSection (mem_locallyConstantSectionSubmodule_iff.mp φ.2))⟩
  invFun ψ := ⟨α.symm.mapSection ψ.1, mem_locallyConstantSectionSubmodule_iff.mpr
    (hα.symm.map_locallyConstantSection (mem_locallyConstantSectionSubmodule_iff.mp ψ.2))⟩
  left_inv φ := by
    ext i x
    exact congr_fun (congr_fun (α.symm_mapSection φ.1) i) x
  right_inv ψ := by
    ext i x
    exact congr_fun (congr_fun (α.mapSection_symm ψ.1) i) x
  map_add' φ₁ φ₂ := by
    ext i x
    exact mul_add (α.scale i x : R) (φ₁.1 i x) (φ₂.1 i x)
  map_smul' c φ := by
    ext i x
    exact mul_left_comm (α.scale i x : R) c (φ.1 i x)

lemma locallyConstantSectionLinearEquiv_def {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) [hα : IsLocallyConstantIso α] :
    (α.locallyConstantSectionLinearEquiv :
        locallyConstantSectionSubmodule L₁ → locallyConstantSectionSubmodule L₂) =
      fun φ ↦ ⟨α.mapSection φ.1, mem_locallyConstantSectionSubmodule_iff.mpr
        (hα.map_locallyConstantSection (mem_locallyConstantSectionSubmodule_iff.mp φ.2))⟩ := by
  rfl

@[simp, grind =] lemma locallyConstantSectionLinearEquiv_apply {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) [IsLocallyConstantIso α]
    (φ : locallyConstantSectionSubmodule L₁) (i : I) (x : ↥(U i)) :
    (α.locallyConstantSectionLinearEquiv φ).1 i x = (α.scale i x : R) * φ.1 i x := by rfl

@[simp, grind =] lemma locallyConstantSectionLinearEquiv_symm_apply
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) [IsLocallyConstantIso α]
    (ψ : locallyConstantSectionSubmodule L₂) (i : I) (x : ↥(U i)) :
    (α.locallyConstantSectionLinearEquiv.symm ψ).1 i x =
      ((α.scale i x)⁻¹ : Rˣ) * ψ.1 i x := by rfl

@[simp, grind =] lemma locallyConstantSectionLinearEquiv_refl
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    (refl L).locallyConstantSectionLinearEquiv =
      LinearEquiv.refl R (locallyConstantSectionSubmodule L) := by
  ext φ i x
  simp only [locallyConstantSectionLinearEquiv_apply, refl_scale, Units.val_one, one_mul,
    LinearEquiv.refl_apply]

/-- Inverting `RankOneCocycleIso.locallyConstantSectionLinearEquiv` agrees with the equivalence
induced by `α.symm`. -/
lemma locallyConstantSectionLinearEquiv_symm {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) [IsLocallyConstantIso α] :
    α.locallyConstantSectionLinearEquiv.symm = α.symm.locallyConstantSectionLinearEquiv := by
  ext ψ i x
  rfl

/-- Functoriality of `RankOneCocycleIso.locallyConstantSectionLinearEquiv` under composition of
locally constant cocycle isomorphisms. -/
lemma locallyConstantSectionLinearEquiv_trans {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ L₃ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (β : RankOneCocycleIso L₂ L₃) [IsLocallyConstantIso α] [IsLocallyConstantIso β] :
    (α.trans β).locallyConstantSectionLinearEquiv =
      α.locallyConstantSectionLinearEquiv.trans β.locallyConstantSectionLinearEquiv := by
  ext φ i x
  simp only [locallyConstantSectionLinearEquiv_apply, trans_scale, Units.val_mul, mul_assoc,
    LinearEquiv.trans_apply]

/-- Induced $R$-linear equivalence
$\Gamma_c^{\mathrm{lc}}(X, \mathcal{L}_1) \simeq_R \Gamma_c^{\mathrm{lc}}(X, \mathcal{L}_2)$
on compactly supported locally constant section submodules associated to a locally constant cocycle
isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$ over a commutative semiring $R$. -/
def compactlySupportedLocallyConstantSectionLinearEquiv {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) [hα : IsLocallyConstantIso α] :
    compactlySupportedLocallyConstantSectionSubmodule L₁ ≃ₗ[R]
      compactlySupportedLocallyConstantSectionSubmodule L₂ where
  toFun φ := ⟨α.mapSection φ.1, mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mpr
    (hα.map_compactlySupportedLocallyConstantSection
      (mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mp φ.2))⟩
  invFun ψ := ⟨α.symm.mapSection ψ.1, mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mpr
    (hα.symm.map_compactlySupportedLocallyConstantSection
      (mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mp ψ.2))⟩
  left_inv φ := by
    ext i x
    exact congr_fun (congr_fun (α.symm_mapSection φ.1) i) x
  right_inv ψ := by
    ext i x
    exact congr_fun (congr_fun (α.mapSection_symm ψ.1) i) x
  map_add' φ₁ φ₂ := by
    ext i x
    exact mul_add (α.scale i x : R) (φ₁.1 i x) (φ₂.1 i x)
  map_smul' c φ := by
    ext i x
    exact mul_left_comm (α.scale i x : R) c (φ.1 i x)

lemma compactlySupportedLocallyConstantSectionLinearEquiv_def
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) [hα : IsLocallyConstantIso α] :
    (α.compactlySupportedLocallyConstantSectionLinearEquiv :
        compactlySupportedLocallyConstantSectionSubmodule L₁ →
          compactlySupportedLocallyConstantSectionSubmodule L₂) =
      fun φ ↦
        ⟨α.mapSection φ.1, mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mpr
          (hα.map_compactlySupportedLocallyConstantSection
            (mem_compactlySupportedLocallyConstantSectionSubmodule_iff.mp φ.2))⟩ := by
  rfl

@[simp, grind =] lemma compactlySupportedLocallyConstantSectionLinearEquiv_apply
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) [IsLocallyConstantIso α]
    (φ : compactlySupportedLocallyConstantSectionSubmodule L₁) (i : I) (x : ↥(U i)) :
    (α.compactlySupportedLocallyConstantSectionLinearEquiv φ).1 i x =
      (α.scale i x : R) * φ.1 i x := by rfl

@[simp, grind =] lemma compactlySupportedLocallyConstantSectionLinearEquiv_symm_apply
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) [IsLocallyConstantIso α]
    (ψ : compactlySupportedLocallyConstantSectionSubmodule L₂) (i : I) (x : ↥(U i)) :
    (α.compactlySupportedLocallyConstantSectionLinearEquiv.symm ψ).1 i x =
      ((α.scale i x)⁻¹ : Rˣ) * ψ.1 i x := by rfl

@[simp, grind =] lemma compactlySupportedLocallyConstantSectionLinearEquiv_refl
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) :
    (refl L).compactlySupportedLocallyConstantSectionLinearEquiv =
      LinearEquiv.refl R (compactlySupportedLocallyConstantSectionSubmodule L) := by
  ext φ i x
  simp only [compactlySupportedLocallyConstantSectionLinearEquiv_apply, refl_scale, Units.val_one,
    one_mul, LinearEquiv.refl_apply]

/-- Inverting `RankOneCocycleIso.compactlySupportedLocallyConstantSectionLinearEquiv` agrees with
the equivalence induced by `α.symm`. -/
lemma compactlySupportedLocallyConstantSectionLinearEquiv_symm
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) [IsLocallyConstantIso α] :
    α.compactlySupportedLocallyConstantSectionLinearEquiv.symm =
      α.symm.compactlySupportedLocallyConstantSectionLinearEquiv := by
  ext ψ i x
  rfl

/-- Functoriality of `RankOneCocycleIso.compactlySupportedLocallyConstantSectionLinearEquiv` under
composition of locally constant cocycle isomorphisms. -/
lemma compactlySupportedLocallyConstantSectionLinearEquiv_trans
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ L₃ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (β : RankOneCocycleIso L₂ L₃)
    [IsLocallyConstantIso α] [IsLocallyConstantIso β] :
    (α.trans β).compactlySupportedLocallyConstantSectionLinearEquiv =
      α.compactlySupportedLocallyConstantSectionLinearEquiv.trans
        β.compactlySupportedLocallyConstantSectionLinearEquiv := by
  ext φ i x
  simp only [compactlySupportedLocallyConstantSectionLinearEquiv_apply, trans_scale, Units.val_mul,
    mul_assoc, LinearEquiv.trans_apply]

end RankOneCocycleIso

end CommLocallyConstantIsomorphisms

section NonVacuityWitnesses

/-- Spatially varying cocycle isomorphism from $\underline{\mathbb{R}}$ on
$\mathbb{Z} \times [0, 1]$ relative to `intUnitIntervalCover` to `intUnitIntervalTorsor` given by
$\alpha_i(n, t) = 2^{(|n| + 1) i} \in \mathbb{R}^\times$. -/
noncomputable def witnessRankOneCocycleIso :
    RankOneCocycleIso
      (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
      intUnitIntervalTorsor where
  scale i p := (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * i)
  scale_mul_transition' i j p _ _ := by
    simp only [RankOneCocycle.trivial_transition, intUnitIntervalTorsor_transition_eq,
      mul_one, ← zpow_add, ← mul_add, sub_add_cancel]

lemma witnessRankOneCocycleIso_def :
    witnessRankOneCocycleIso =
      ⟨fun i p ↦ (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * i),
        fun i j p _ _ ↦ by
          simp only [RankOneCocycle.trivial_transition, intUnitIntervalTorsor_transition_eq,
            mul_one, ← zpow_add, ← mul_add, sub_add_cancel]⟩ := by rfl

@[simp, grind =] lemma witnessRankOneCocycleIso_scale_eq (i : ℤ)
    (p : ↥(intUnitIntervalCover i)) :
    witnessRankOneCocycleIso.scale i p =
      (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * i) := by rfl

namespace RankOneCocycleIso

/-- `witnessRankOneCocycleIso` has locally constant scaling factors on
$\mathbb{Z} \times [0, 1]$. -/
instance instIsLocallyConstantIsoWitness : IsLocallyConstantIso witnessRankOneCocycleIso :=
  ⟨fun i ↦
    let h : IsLocallyConstant (fun p : ℤ × Set.Icc (0 : ℝ) 1 ↦
        (((Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.natAbs : ℤ) + 1) * i) : ℝˣ) : ℝ)) :=
      fun s ↦ (isOpen_discrete
        ((fun n : ℤ ↦
          (((Units.mk0 (2 : ℝ) two_ne_zero) ^ (((n.natAbs : ℤ) + 1) * i) : ℝˣ) : ℝ)) ⁻¹'
          s)).preimage continuous_fst
    h.comp_continuous continuous_subtype_val⟩

end RankOneCocycleIso

private lemma isLocallyConstantIso_witness :
    IsLocallyConstantIso witnessRankOneCocycleIso := inferInstance

/-- Scaling factor $\alpha_1(0, 0) = 2 \ne 1$ of `witnessRankOneCocycleIso`. -/
lemma witnessRankOneCocycleIso_scale_ne_one :
    (witnessRankOneCocycleIso.scale 1 ⟨intUnitIntervalBase, trivial⟩ : ℝ) ≠ 1 := by
  norm_num [witnessRankOneCocycleIso_scale_eq, intUnitIntervalBase_eq]

/-- Non-vacuity witness for `IsLocallyConstantIso` on $\mathbb{Z} \times [0, 1]$ with a
non-identically-$1$ scaling factor. -/
lemma exists_isLocallyConstantIso_nontrivial :
    ∃ α : RankOneCocycleIso
        (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        intUnitIntervalTorsor,
      (α.scale 1 ⟨intUnitIntervalBase, trivial⟩ : ℝ) ≠ 1 ∧ IsLocallyConstantIso α :=
  ⟨witnessRankOneCocycleIso, witnessRankOneCocycleIso_scale_ne_one, isLocallyConstantIso_witness⟩

/-- Non-tautology witness for `IsLocallyConstantIso` on $\mathbb{Z} \times [0, 1]$ via the
continuous non-locally-constant cocycle automorphism $\alpha_i(n, t) = t + 1$ of
$\underline{\mathbb{R}}$. -/
lemma exists_not_isLocallyConstantIso :
    ∃ α : RankOneCocycleIso
        (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover),
      ¬ IsLocallyConstantIso α := by
  refine ⟨{
    scale := fun _ p ↦ Units.mk0 ((p.1.2 : ℝ) + 1)
      (ne_of_gt (add_pos_of_nonneg_of_pos p.1.2.2.1 zero_lt_one))
    scale_mul_transition' := fun _ _ _ _ _ ↦ by
      simp only [RankOneCocycle.trivial_transition, mul_one, one_mul]
  }, fun h ↦ ?_⟩
  have hlc : IsLocallyConstant (fun p : ℤ × Set.Icc (0 : ℝ) 1 ↦
      ((Units.mk0 ((p.2 : ℝ) + 1)
        (ne_of_gt (add_pos_of_nonneg_of_pos p.2.2.1 zero_lt_one)) : ℝˣ) : ℝ)) :=
    (h.isLocallyConstant 0).comp_continuous (continuous_id.subtype_mk fun _ ↦ trivial)
  have heq := isLocallyConstant_apply_intUnitIntervalBase_eq_one hlc
  norm_num [intUnitIntervalBase_eq] at heq

end NonVacuityWitnesses

end PaperLib.RankOneLocalSystem
