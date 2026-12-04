module

public import PaperLib.Topology.FiberBundle.RankOneLocalSystem.Iso

/-!
# Torsor Sections of Rank-One Transition Cocycles

Building on `PaperLib.RankOneLocalSystem.RankOneCocycle` and
`PaperLib.RankOneLocalSystem.RankOneCocycleIso`, this module formalizes open-cover unit-valued
torsor sections (nonvanishing sections) of rank-one transition cocycles relative to an open cover
$U : I \to \mathrm{Opens}(X)$ over a semiring $R$, their functorial pullbacks along continuous
maps, unit push-outs, transport along cocycle isomorphisms, pointwise products and inverses over
commutative semirings, canonical equivalence with cocycle trivializations
$\underline{R} \to \mathcal{L}$, locally constant torsor sections on topological spaces,
coboundary torsor sections attached to `∀ i : I, LocallyConstant ↥(U i) Rˣ` families, the
canonical equivalence with `LocallyConstant X Rˣ` over a unique chart, and separating
realizations on $\mathbb{Z} \times [0, 1]$, all inside `namespace PaperLib.RankOneLocalSystem`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RankOneLocalSystem.TorsorSection`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantTorsorSection`: open-cover unit-valued global
  torsor sections satisfying the chart transition identity $s_i(x) = g_{ij}(x) s_j(x)$ on
  $U_i \cap U_j$, together with the mixin class characterizing locally constant torsor sections on
  topological spaces.
- `PaperLib.RankOneLocalSystem.TorsorSection.trivial`,
  `PaperLib.RankOneLocalSystem.TorsorSection.pullback`,
  `PaperLib.RankOneLocalSystem.TorsorSection.mapUnits`,
  `PaperLib.RankOneLocalSystem.TorsorSection.toSection`,
  `PaperLib.RankOneLocalSystem.TorsorSection.equivTrivialIso`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.mapTorsorSection`,
  `PaperLib.RankOneLocalSystem.TorsorSection.mul`,
  `PaperLib.RankOneLocalSystem.TorsorSection.inv`,
  `PaperLib.RankOneLocalSystem.TorsorSection.ofCoboundary`: algebraic, functorial,
  trivialization, and coboundary constructions on torsor sections.
- `PaperLib.RankOneLocalSystem.trivialLocallyConstantTorsorSectionEquiv`: canonical equivalence
  between locally constant torsor sections of $\underline{R}$ over a unique chart index and
  `LocallyConstant X Rˣ`.

## Main results

- `PaperLib.RankOneLocalSystem.TorsorSection.val_mul_inv_eq_transition`,
  `PaperLib.RankOneLocalSystem.TorsorSection.isSection_toSection`,
  `PaperLib.RankOneLocalSystem.TorsorSection.toSection_pullback`,
  `PaperLib.RankOneLocalSystem.RankOneCocycleIso.toSection_mapTorsorSection`
- `PaperLib.RankOneLocalSystem.IsLocallyConstantTorsorSection.isLocallyConstantSection_toSection`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantTorsorSection.mapUnits`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantTorsorSection.pullback`,
  `PaperLib.RankOneLocalSystem.IsLocallyConstantIso.map_torsorSection`
- `PaperLib.RankOneLocalSystem.exists_isLocallyConstantTorsorSection_nontrivial`,
  `PaperLib.RankOneLocalSystem.exists_not_isLocallyConstantTorsorSection`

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

section TorsorSections

/-- Let $I$ be an index type, $X$ a topological space, $U : I \to \mathrm{Opens}(X)$ an open
cover, and $R$ a semiring. A `TorsorSection` of a rank-one transition cocycle $\mathcal{L}$ on
$X$ represents a global unit-valued section $s$ of the underlying $R^\times$-torsor via chartwise
unit maps $s_i : U_i \to R^\times$ satisfying $s_i(x) = g_{ij}(x) s_j(x)$ on $U_i \cap U_j$. -/
structure TorsorSection {I X R : Type*} [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} [Semiring R] (L : RankOneCocycle U R) where
  /-- Chartwise unit values $s_i : U_i \to R^\times$. -/
  val : ∀ i : I, ↥(U i) → Rˣ
  /-- Chart transition identity $s_i(x) = g_{ij}(x) s_j(x)$ on $U_i \cap U_j$. -/
  val_eq_transition_mul' :
    ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      val i ⟨x, hi⟩ = L.transition i j ⟨x, hi, hj⟩ * val j ⟨x, hj⟩

namespace TorsorSection

variable {I X Y Z R S T : Type*}

/-- Two torsor sections of $\mathcal{L}$ coincide when their chartwise unit maps agree
pointwise. -/
@[ext] lemma ext [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} {s₁ s₂ : TorsorSection L}
    (h : ∀ (i : I) (x : ↥(U i)), s₁.val i x = s₂.val i x) : s₁ = s₂ := by
  cases s₁; cases s₂
  simp only [mk.injEq]
  funext i x; exact h i x

@[simp] lemma mk_val [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (val : ∀ i : I, ↥(U i) → Rˣ)
    (h_trans :
      ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
        val i ⟨x, hi⟩ = L.transition i j ⟨x, hi, hj⟩ * val j ⟨x, hj⟩)
    (i : I) (x : ↥(U i)) : (mk val h_trans).val i x = val i x := by rfl

/-- Chart transition identity $s_i(x) = g_{ij}(x) s_j(x)$ of a torsor section on
$U_i \cap U_j$. -/
lemma val_eq_transition_mul [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (s : TorsorSection L)
    (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    s.val i ⟨x, hi⟩ = L.transition i j ⟨x, hi, hj⟩ * s.val j ⟨x, hj⟩ :=
  s.val_eq_transition_mul' i j x hi hj

/-- Any torsor section $s$ of $\mathcal{L}$ expresses the transition cocycle as the coboundary
$s_i(x) s_j(x)^{-1} = g_{ij}(x)$ on $U_i \cap U_j$. -/
lemma val_mul_inv_eq_transition [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L)
    (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    s.val i ⟨x, hi⟩ * (s.val j ⟨x, hj⟩)⁻¹ = L.transition i j ⟨x, hi, hj⟩ := by
  rw [s.val_eq_transition_mul i j x hi hj, mul_assoc, mul_inv_cancel, mul_one]

/-- Constant unit torsor section $s_i(x) = 1$ of the trivial rank-one cocycle $\underline{R}$
relative to an open cover $U$. -/
def trivial [TopologicalSpace X] (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R]
    (hU : ⨆ i, U i = ⊤) : TorsorSection (RankOneCocycle.trivial U R hU) where
  val _ _ := 1
  val_eq_transition_mul' _ _ _ _ _ := by rw [RankOneCocycle.trivial_transition, one_mul]

lemma trivial_def [TopologicalSpace X] (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R]
    (hU : ⨆ i, U i = ⊤) :
    trivial U R hU =
      ⟨fun _ _ ↦ 1, fun _ _ _ _ _ ↦ by rw [RankOneCocycle.trivial_transition, one_mul]⟩ := by
  rfl

@[simp, grind =] lemma trivial_val [TopologicalSpace X] (U : I → TopologicalSpace.Opens X)
    (R : Type*) [Semiring R] (hU : ⨆ i, U i = ⊤) (i : I) (x : ↥(U i)) :
    (trivial U R hU).val i x = 1 := by rfl

/-- Canonical equivalence between torsor sections of $\mathcal{L}$ and cocycle trivialization
isomorphisms $\underline{R} \to \mathcal{L}$. -/
def equivTrivialIso [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) :
    TorsorSection L ≃ RankOneCocycleIso (RankOneCocycle.trivial U R L.cover) L where
  toFun s :=
    { scale := s.val
      scale_mul_transition' := fun i j x hi hj ↦ by
        rw [RankOneCocycle.trivial_transition, mul_one, s.val_eq_transition_mul i j x hi hj] }
  invFun α :=
    { val := α.scale
      val_eq_transition_mul' := fun i j x hi hj ↦ by
        simpa only [RankOneCocycle.trivial_transition, mul_one] using
          α.scale_mul_transition i j x hi hj }
  left_inv _ := by ext i x; rfl
  right_inv _ := by ext i x; rfl

lemma equivTrivialIso_def [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U R) :
    (equivTrivialIso L :
        TorsorSection L → RankOneCocycleIso (RankOneCocycle.trivial U R L.cover) L) =
      fun s ↦
        ⟨s.val, fun i j x hi hj ↦ by
          rw [RankOneCocycle.trivial_transition, mul_one,
            s.val_eq_transition_mul i j x hi hj]⟩ := by
  rfl

@[simp, grind =] lemma equivTrivialIso_apply_scale [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R) (s : TorsorSection L)
    (i : I) (x : ↥(U i)) : (equivTrivialIso L s).scale i x = s.val i x := by rfl

@[simp, grind =] lemma equivTrivialIso_symm_apply_val [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U R)
    (α : RankOneCocycleIso (RankOneCocycle.trivial U R L.cover) L) (i : I) (x : ↥(U i)) :
    ((equivTrivialIso L).symm α).val i x = α.scale i x := by rfl

/-- Pullback $f^*s$ of a torsor section $s$ of $\mathcal{L}$ along a continuous map $f : C(X, Y)$
with chart values $(f^*s)_i(x) = s_i(f(x))$ for $x \in f^{-1}(V_i)$. -/
def pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L : RankOneCocycle V R}
    (f : C(X, Y)) (s : TorsorSection L) :
    TorsorSection (L.pullback f) where
  val i x := s.val i ⟨f x.1, x.2⟩
  val_eq_transition_mul' i j x hi hj := by
    simp only [RankOneCocycle.pullback_transition]
    exact s.val_eq_transition_mul i j (f x) hi hj

lemma pullback_def [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L : RankOneCocycle V R}
    (f : C(X, Y)) (s : TorsorSection L) :
    s.pullback f =
      ⟨fun i x ↦ s.val i ⟨f x.1, x.2⟩,
        fun i j x hi hj ↦ by
          simp only [RankOneCocycle.pullback_transition]
          exact s.val_eq_transition_mul i j (f x) hi hj⟩ := by rfl

@[simp, grind =] lemma pullback_val [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L : RankOneCocycle V R}
    (f : C(X, Y)) (s : TorsorSection L) (i : I)
    (x : ↥(TopologicalSpace.Opens.comap f (V i))) :
    (s.pullback f).val i x = s.val i ⟨f x.1, x.2⟩ := by rfl

/-- `TorsorSection.equivTrivialIso` intertwines `TorsorSection.pullback` with
`RankOneCocycleIso.pullback` chartwise on unit scalings. -/
lemma equivTrivialIso_pullback_scale [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L : RankOneCocycle V R}
    (f : C(X, Y)) (s : TorsorSection L) (i : I)
    (x : ↥(TopologicalSpace.Opens.comap f (V i))) :
    (equivTrivialIso (L.pullback f) (s.pullback f)).scale i x =
      ((equivTrivialIso L s).pullback f).scale i x := by
  simp only [equivTrivialIso_apply_scale, pullback_val, RankOneCocycleIso.pullback_scale]

@[simp, grind =] lemma pullback_id_val [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L)
    (i : I) (x : ↥(U i)) :
    (s.pullback (ContinuousMap.id X)).val i x = s.val i x := by rfl

/-- Contravariant functoriality of `TorsorSection.pullback` under continuous map composition
on chartwise unit values. -/
lemma pullback_comp_val [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Semiring R]
    {W : I → TopologicalSpace.Opens Z} {L : RankOneCocycle W R}
    (g : C(Y, Z)) (f : C(X, Y)) (s : TorsorSection L) (i : I)
    (x : ↥(TopologicalSpace.Opens.comap (g.comp f) (W i))) :
    ((s.pullback g).pullback f).val i x = (s.pullback (g.comp f)).val i x := by rfl

/-- Unit push-out $\rho_*s$ of a torsor section $s$ of $\mathcal{L}$ along a multiplicative
homomorphism $\rho : R^\times \to S^\times$. -/
def mapUnits [TopologicalSpace X] [Semiring R] [Semiring S] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (ρ : Rˣ →* Sˣ) (s : TorsorSection L) :
    TorsorSection (L.mapUnits ρ) where
  val i x := ρ (s.val i x)
  val_eq_transition_mul' i j x hi hj := by
    simp only [RankOneCocycle.mapUnits_transition, ← map_mul,
      s.val_eq_transition_mul i j x hi hj]

lemma mapUnits_def [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    (ρ : Rˣ →* Sˣ) (s : TorsorSection L) :
    s.mapUnits ρ =
      ⟨fun i x ↦ ρ (s.val i x), fun i j x hi hj ↦ by
        simp only [RankOneCocycle.mapUnits_transition, ← map_mul,
          s.val_eq_transition_mul i j x hi hj]⟩ := by rfl

@[simp, grind =] lemma mapUnits_val [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    (ρ : Rˣ →* Sˣ) (s : TorsorSection L) (i : I) (x : ↥(U i)) :
    (s.mapUnits ρ).val i x = ρ (s.val i x) := by rfl

@[grind =] lemma mapUnits_id_val [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L)
    (i : I) (x : ↥(U i)) :
    (s.mapUnits (MonoidHom.id Rˣ)).val i x = s.val i x := by rfl

/-- Covariant functoriality of `TorsorSection.mapUnits` under homomorphism composition on
chartwise unit values. -/
lemma mapUnits_comp_val [TopologicalSpace X] [Semiring R] [Semiring S] [Semiring T]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    (σ : Sˣ →* Tˣ) (ρ : Rˣ →* Sˣ) (s : TorsorSection L) (i : I) (x : ↥(U i)) :
    ((s.mapUnits ρ).mapUnits σ).val i x = (s.mapUnits (σ.comp ρ)).val i x := by rfl

/-- Underlying $R$-valued chart family $(i, x) \mapsto (s_i(x) : R)$ on $U_i$ of a torsor
section $s$. -/
def toSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (s : TorsorSection L) : ∀ i : I, ↥(U i) → R :=
  fun i x ↦ (s.val i x : R)

lemma toSection_def [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (s : TorsorSection L) :
    s.toSection = fun i x ↦ (s.val i x : R) := by rfl

@[simp, grind =] lemma toSection_apply [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L)
    (i : I) (x : ↥(U i)) : s.toSection i x = (s.val i x : R) := by rfl

/-- Over a nontrivial semiring $R$, `TorsorSection.toSection` is pointwise nonzero at every chart
and point $x \in U_i$. -/
lemma toSection_ne_zero [TopologicalSpace X] [Semiring R] [Nontrivial R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L)
    (i : I) (x : ↥(U i)) : s.toSection i x ≠ 0 :=
  (s.val i x).ne_zero

/-- The underlying $R$-valued family of a torsor section $s$ of $\mathcal{L}$ is a global section
of $\mathcal{L}$. -/
lemma isSection_toSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (s : TorsorSection L) :
    IsSection L s.toSection := by
  rw [isSection_iff]
  intro i j x hi hj
  simpa only [toSection_apply, Units.val_mul] using
    congr_arg ((↑) : Rˣ → R) (s.val_eq_transition_mul i j x hi hj)

/-- `TorsorSection.toSection` commutes with base pullback along a continuous map $f : C(X, Y)$. -/
lemma toSection_pullback [TopologicalSpace X] [TopologicalSpace Y] [Semiring R]
    {V : I → TopologicalSpace.Opens Y} {L : RankOneCocycle V R} (f : C(X, Y))
    (s : TorsorSection L) : (s.pullback f).toSection = pullbackSection f s.toSection := by
  ext i x
  simp only [toSection_apply, pullback_val, pullbackSection_apply]

end TorsorSection

namespace RankOneCocycleIso

variable {I X R : Type*}

/-- Transport $\alpha \cdot s$ of a torsor section $s$ of $\mathcal{L}_1$ along a cocycle
isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$, given chartwise on $U_i$ by
$(\alpha \cdot s)_i(x) = \alpha_i(x) s_i(x)$. -/
def mapTorsorSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (s : TorsorSection L₁) : TorsorSection L₂ where
  val i x := α.scale i x * s.val i x
  val_eq_transition_mul' i j x hi hj := by
    rw [s.val_eq_transition_mul i j x hi hj, ← mul_assoc,
      α.scale_mul_transition i j x hi hj, mul_assoc]

lemma mapTorsorSection_def [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂) (s : TorsorSection L₁) :
    α.mapTorsorSection s =
      ⟨fun i x ↦ α.scale i x * s.val i x, fun i j x hi hj ↦ by
        rw [s.val_eq_transition_mul i j x hi hj, ← mul_assoc,
          α.scale_mul_transition i j x hi hj, mul_assoc]⟩ := by rfl

@[simp, grind =] lemma mapTorsorSection_val [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (s : TorsorSection L₁) (i : I) (x : ↥(U i)) :
    (α.mapTorsorSection s).val i x = α.scale i x * s.val i x := by rfl

@[simp, grind =] lemma refl_mapTorsorSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L) :
    (refl L).mapTorsorSection s = s := by
  ext i x
  simp only [mapTorsorSection_val, refl_scale, one_mul]

/-- Functoriality of `RankOneCocycleIso.mapTorsorSection` under composition of cocycle
isomorphisms. -/
lemma trans_mapTorsorSection [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ L₃ : RankOneCocycle U R} (α : RankOneCocycleIso L₁ L₂)
    (β : RankOneCocycleIso L₂ L₃) (s : TorsorSection L₁) :
    (α.trans β).mapTorsorSection s = β.mapTorsorSection (α.mapTorsorSection s) := by
  ext i x
  simp only [mapTorsorSection_val, trans_scale, mul_assoc]

@[simp, grind =] lemma symm_mapTorsorSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (s : TorsorSection L₁) :
    α.symm.mapTorsorSection (α.mapTorsorSection s) = s := by
  ext i x
  simp only [mapTorsorSection_val, symm_scale, ← mul_assoc, inv_mul_cancel, one_mul]

@[simp, grind =] lemma mapTorsorSection_symm [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (s : TorsorSection L₂) :
    α.mapTorsorSection (α.symm.mapTorsorSection s) = s := by
  ext i x
  simp only [mapTorsorSection_val, symm_scale, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Coercing `RankOneCocycleIso.mapTorsorSection` via `TorsorSection.toSection` agrees with
`RankOneCocycleIso.mapSection`. -/
lemma toSection_mapTorsorSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (s : TorsorSection L₁) :
    (α.mapTorsorSection s).toSection = α.mapSection s.toSection := by
  ext i x
  simp only [TorsorSection.toSection_apply, mapTorsorSection_val, mapSection_apply, Units.val_mul]

end RankOneCocycleIso

end TorsorSections

section CommTorsorSections

namespace TorsorSection

variable {I X R : Type*} [TopologicalSpace X] [CommSemiring R]

/-- Pointwise product $s_1 \cdot s_2$ of torsor sections of $\mathcal{L}_1$ and $\mathcal{L}_2$ as
a torsor section of $\mathcal{L}_1 \otimes_R \mathcal{L}_2$ over a commutative semiring $R$. -/
def mul {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (s₁ : TorsorSection L₁) (s₂ : TorsorSection L₂) : TorsorSection (L₁.tensor L₂) where
  val i x := s₁.val i x * s₂.val i x
  val_eq_transition_mul' i j x hi hj := by
    rw [s₁.val_eq_transition_mul i j x hi hj, s₂.val_eq_transition_mul i j x hi hj,
      RankOneCocycle.tensor_transition, mul_mul_mul_comm]

lemma mul_def {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (s₁ : TorsorSection L₁) (s₂ : TorsorSection L₂) :
    s₁.mul s₂ =
      ⟨fun i x ↦ s₁.val i x * s₂.val i x, fun i j x hi hj ↦ by
        rw [s₁.val_eq_transition_mul i j x hi hj, s₂.val_eq_transition_mul i j x hi hj,
          RankOneCocycle.tensor_transition, mul_mul_mul_comm]⟩ := by
  rfl

@[simp, grind =] lemma mul_val {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (s₁ : TorsorSection L₁) (s₂ : TorsorSection L₂) (i : I) (x : ↥(U i)) :
    (s₁.mul s₂).val i x = s₁.val i x * s₂.val i x := by rfl

/-- `TorsorSection.toSection` sends `TorsorSection.mul` to the pointwise product of underlying
global sections. -/
lemma toSection_mul {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (s₁ : TorsorSection L₁) (s₂ : TorsorSection L₂) :
    (s₁.mul s₂).toSection = s₁.toSection * s₂.toSection := by
  ext i x
  simp only [toSection_apply, mul_val, Pi.mul_apply, Units.val_mul]

/-- Pointwise inverse $s^{-1}$ of a torsor section of $\mathcal{L}$ as a torsor section of the dual
cocycle $\mathcal{L}^{-1}$ over a commutative semiring $R$. -/
def inv {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L) :
    TorsorSection L.inv where
  val i x := (s.val i x)⁻¹
  val_eq_transition_mul' i j x hi hj := by
    rw [s.val_eq_transition_mul i j x hi hj, RankOneCocycle.inv_transition, mul_inv]

lemma inv_def {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    (s : TorsorSection L) :
    s.inv =
      ⟨fun i x ↦ (s.val i x)⁻¹, fun i j x hi hj ↦ by
        rw [s.val_eq_transition_mul i j x hi hj, RankOneCocycle.inv_transition, mul_inv]⟩ := by rfl

@[simp, grind =] lemma inv_val {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    (s : TorsorSection L) (i : I) (x : ↥(U i)) :
    s.inv.val i x = (s.val i x)⁻¹ := by rfl

@[grind =] lemma inv_inv_val {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    (s : TorsorSection L) (i : I) (x : ↥(U i)) :
    s.inv.inv.val i x = s.val i x := _root_.inv_inv (s.val i x)

end TorsorSection

end CommTorsorSections

section LocallyConstantTorsorSections

variable {I X Y R S : Type*}

/-- Mixin class asserting that a torsor section $s$ of $\mathcal{L}$ on a topological space $X$
relative to an open cover $U$ over a semiring $R$ has locally constant chart maps
$x \mapsto (s_i(x) : R)$ on $U_i$. -/
class IsLocallyConstantTorsorSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L) : Prop where
  /-- Each chart map $x \mapsto (s_i(x) : R)$ is locally constant on $U_i$. -/
  isLocallyConstant_val : ∀ i : I, IsLocallyConstant (fun x : ↥(U i) ↦ (s.val i x : R))

@[grind =] lemma isLocallyConstantTorsorSection_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L) :
    IsLocallyConstantTorsorSection s ↔
      ∀ i : I, IsLocallyConstant (fun x : ↥(U i) ↦ (s.val i x : R)) :=
  ⟨fun h ↦ h.isLocallyConstant_val, fun h ↦ ⟨h⟩⟩

/-- Each $R$-valued chart map of a locally constant torsor section is locally constant on
$U_i$. -/
lemma IsLocallyConstantTorsorSection.isLocallyConstant [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} {s : TorsorSection L}
    (hs : IsLocallyConstantTorsorSection s) (i : I) :
    IsLocallyConstant (fun x : ↥(U i) ↦ (s.val i x : R)) :=
  hs.isLocallyConstant_val i

/-- Each $R^\times$-valued chart map of a locally constant torsor section is locally constant on
$U_i$. -/
lemma IsLocallyConstantTorsorSection.isLocallyConstant_units [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} {s : TorsorSection L}
    (hs : IsLocallyConstantTorsorSection s) (i : I) : IsLocallyConstant (s.val i) :=
  isLocallyConstant_units_of_val (hs.isLocallyConstant i)

/-- The underlying $R$-valued family of a locally constant torsor section $s$ of $\mathcal{L}$ is a
locally constant global section of $\mathcal{L}$. -/
lemma IsLocallyConstantTorsorSection.isLocallyConstantSection_toSection [TopologicalSpace X]
    [Semiring R] {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    {s : TorsorSection L} (hs : IsLocallyConstantTorsorSection s) :
    IsLocallyConstantSection L s.toSection :=
  (isLocallyConstantSection_iff L _).mpr ⟨s.isSection_toSection, hs.isLocallyConstant⟩

/-- Under `TorsorSection.equivTrivialIso`, locally constant torsor sections correspond to locally
constant cocycle trivialization isomorphisms. -/
lemma isLocallyConstantIso_equivTrivialIso_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (s : TorsorSection L) :
    IsLocallyConstantIso (TorsorSection.equivTrivialIso L s) ↔
      IsLocallyConstantTorsorSection s := by
  simp only [isLocallyConstantIso_iff, isLocallyConstantTorsorSection_iff,
    TorsorSection.equivTrivialIso_apply_scale L s]

/-- Under `(TorsorSection.equivTrivialIso L).symm`, locally constant cocycle trivializations
correspond to locally constant torsor sections. -/
lemma isLocallyConstantTorsorSection_equivTrivialIso_symm_iff [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R}
    (α : RankOneCocycleIso (RankOneCocycle.trivial U R L.cover) L) :
    IsLocallyConstantTorsorSection ((TorsorSection.equivTrivialIso L).symm α) ↔
      IsLocallyConstantIso α := by
  simp only [isLocallyConstantTorsorSection_iff, isLocallyConstantIso_iff,
    TorsorSection.equivTrivialIso_symm_apply_val]

namespace TorsorSection

/-- The trivial torsor section $1$ on a topological space relative to $U$ is locally constant. -/
instance instIsLocallyConstantTorsorSectionTrivial [TopologicalSpace X]
    (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R] (hU : ⨆ i, U i = ⊤) :
    IsLocallyConstantTorsorSection (trivial U R hU) :=
  ⟨fun _ ↦ IsLocallyConstant.const 1⟩

/-- The trivial torsor section `TorsorSection.trivial` satisfies
`IsLocallyConstantTorsorSection`. -/
lemma isLocallyConstantTorsorSection_trivial [TopologicalSpace X]
    (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R] (hU : ⨆ i, U i = ⊤) :
    IsLocallyConstantTorsorSection (trivial U R hU) := inferInstance

/-- Pushing a locally constant torsor section forward along $\rho : R^\times \to S^\times$
preserves `IsLocallyConstantTorsorSection`. -/
instance instIsLocallyConstantTorsorSectionMapUnits [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (ρ : Rˣ →* Sˣ)
    (s : TorsorSection L) [hs : IsLocallyConstantTorsorSection s] :
    IsLocallyConstantTorsorSection (s.mapUnits ρ) :=
  ⟨fun i ↦ (hs.isLocallyConstant_units i).comp fun u : Rˣ ↦ (ρ u : S)⟩

/-- Canonical coboundary torsor section of `RankOneCocycle.ofCoboundary U hU c` determined by a
chart-domain locally constant unit family `c : ∀ i : I, LocallyConstant ↥(U i) Rˣ`. -/
def ofCoboundary [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (c : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    TorsorSection (RankOneCocycle.ofCoboundary U hU c) where
  val i x := c i x
  val_eq_transition_mul' i j x hi hj := by
    simp only [RankOneCocycle.ofCoboundary_transition, mul_assoc, inv_mul_cancel, mul_one]

lemma ofCoboundary_def [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (c : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    ofCoboundary U hU c =
      ⟨fun i x ↦ c i x, fun i j x hi hj ↦ by
        simp only [RankOneCocycle.ofCoboundary_transition, mul_assoc, inv_mul_cancel,
          mul_one]⟩ := by
  rfl

@[simp, grind =] lemma ofCoboundary_val [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (c : ∀ i : I, LocallyConstant ↥(U i) Rˣ) (i : I) (x : ↥(U i)) :
    (ofCoboundary U hU c).val i x = c i x := by rfl

/-- The coboundary torsor section `TorsorSection.ofCoboundary` is locally constant. -/
instance instIsLocallyConstantTorsorSectionOfCoboundary [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (c : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    IsLocallyConstantTorsorSection (ofCoboundary U hU c) :=
  ⟨fun i ↦ (c i).isLocallyConstant.comp Units.val⟩

/-- Every coboundary torsor section `TorsorSection.ofCoboundary` satisfies
`IsLocallyConstantTorsorSection`. -/
lemma isLocallyConstantTorsorSection_ofCoboundary [TopologicalSpace X] [Semiring R]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤)
    (c : ∀ i : I, LocallyConstant ↥(U i) Rˣ) :
    IsLocallyConstantTorsorSection (ofCoboundary U hU c) :=
  inferInstance

end TorsorSection

/-- Pushing a locally constant torsor section forward along $\rho : R^\times \to S^\times$ yields a
locally constant torsor section over $S$. -/
lemma IsLocallyConstantTorsorSection.mapUnits [TopologicalSpace X] [Semiring R] [Semiring S]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U R} (ρ : Rˣ →* Sˣ)
    {s : TorsorSection L} (hs : IsLocallyConstantTorsorSection s) :
    IsLocallyConstantTorsorSection (s.mapUnits ρ) :=
  ⟨fun i ↦ (hs.isLocallyConstant_units i).comp fun u : Rˣ ↦ (ρ u : S)⟩

/-- Pulling back a locally constant torsor section along a continuous map $f : C(X, Y)$ yields a
locally constant torsor section on $X$. -/
lemma IsLocallyConstantTorsorSection.pullback [TopologicalSpace X] [TopologicalSpace Y]
    [Semiring R] {V : I → TopologicalSpace.Opens Y} {L : RankOneCocycle V R} (f : C(X, Y))
    {s : TorsorSection L} (hs : IsLocallyConstantTorsorSection s) :
    IsLocallyConstantTorsorSection (s.pullback f) :=
  ⟨fun i ↦ (hs.isLocallyConstant i).comp_continuous
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)⟩

namespace RankOneCocycleIso

/-- Transporting a locally constant torsor section along a locally constant cocycle isomorphism
preserves `IsLocallyConstantTorsorSection`. -/
instance instIsLocallyConstantTorsorSectionMapTorsorSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    (α : RankOneCocycleIso L₁ L₂) (s : TorsorSection L₁)
    [hα : IsLocallyConstantIso α] [hs : IsLocallyConstantTorsorSection s] :
    IsLocallyConstantTorsorSection (α.mapTorsorSection s) :=
  ⟨fun i ↦ (hα.isLocallyConstant i).mul (hs.isLocallyConstant i)⟩

end RankOneCocycleIso

/-- Transport along a locally constant cocycle isomorphism preserves locally constant torsor
sections. -/
lemma IsLocallyConstantIso.map_torsorSection [TopologicalSpace X] [Semiring R]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U R}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsLocallyConstantIso α)
    {s : TorsorSection L₁} (hs : IsLocallyConstantTorsorSection s) :
    IsLocallyConstantTorsorSection (α.mapTorsorSection s) :=
  ⟨fun i ↦ (hα.isLocallyConstant i).mul (hs.isLocallyConstant i)⟩

/-- Transport along a locally constant cocycle isomorphism preserves locally constant torsor
sections in both directions. -/
lemma IsLocallyConstantIso.isLocallyConstantTorsorSection_mapTorsorSection_iff
    [TopologicalSpace X] [Semiring R] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} {α : RankOneCocycleIso L₁ L₂}
    (hα : IsLocallyConstantIso α) {s : TorsorSection L₁} :
    IsLocallyConstantTorsorSection (α.mapTorsorSection s) ↔ IsLocallyConstantTorsorSection s :=
  ⟨fun h ↦ α.symm_mapTorsorSection s ▸ hα.symm.map_torsorSection h, hα.map_torsorSection⟩

/-- Over a unique chart index type $I$, locally constant torsor sections of $\underline{R}$ on $X$
relative to a covering $U$ are canonically equivalent to `LocallyConstant X Rˣ`. -/
def trivialLocallyConstantTorsorSectionEquiv [TopologicalSpace X] [Unique I]
    (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R] (hU : ⨆ i, U i = ⊤) :
    {s : TorsorSection (RankOneCocycle.trivial U R hU) // IsLocallyConstantTorsorSection s} ≃
      LocallyConstant X Rˣ where
  toFun s :=
    ⟨fun x : X ↦ s.1.val default ⟨x, ((iSup_unique (f := U)).symm.trans hU).symm ▸ trivial⟩,
      (s.2.isLocallyConstant_units default).comp_continuous (continuous_id.subtype_mk _)⟩
  invFun f :=
    ⟨⟨fun _ x ↦ f x.1, fun _ _ _ _ _ ↦ by rw [RankOneCocycle.trivial_transition, one_mul]⟩,
      ⟨fun _ ↦ (f.isLocallyConstant.comp Units.val).comp_continuous continuous_subtype_val⟩⟩
  left_inv s := by
    ext i x
    obtain rfl := Subsingleton.elim i default
    rfl
  right_inv _ := by ext x; rfl

lemma trivialLocallyConstantTorsorSectionEquiv_def [TopologicalSpace X] [Unique I]
    (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R] (hU : ⨆ i, U i = ⊤) :
    (trivialLocallyConstantTorsorSectionEquiv U R hU :
        {s : TorsorSection (RankOneCocycle.trivial U R hU) //
          IsLocallyConstantTorsorSection s} → LocallyConstant X Rˣ) =
      fun s ↦
        ⟨fun x : X ↦ s.1.val default ⟨x, ((iSup_unique (f := U)).symm.trans hU).symm ▸ trivial⟩,
          (s.2.isLocallyConstant_units default).comp_continuous (continuous_id.subtype_mk _)⟩ := by
  rfl

@[simp, grind =] lemma trivialLocallyConstantTorsorSectionEquiv_apply [TopologicalSpace X]
    [Unique I] (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R] (hU : ⨆ i, U i = ⊤)
    (s : {s : TorsorSection (RankOneCocycle.trivial U R hU) // IsLocallyConstantTorsorSection s})
    (x : X) :
    trivialLocallyConstantTorsorSectionEquiv U R hU s x =
      s.1.val default ⟨x, ((iSup_unique (f := U)).symm.trans hU).symm ▸ trivial⟩ := by rfl

@[simp, grind =] lemma trivialLocallyConstantTorsorSectionEquiv_symm_apply_val [TopologicalSpace X]
    [Unique I] (U : I → TopologicalSpace.Opens X) (R : Type*) [Semiring R] (hU : ⨆ i, U i = ⊤)
    (f : LocallyConstant X Rˣ) (i : I) (x : ↥(U i)) :
    ((trivialLocallyConstantTorsorSectionEquiv U R hU).symm f).1.val i x = f x.1 := by rfl

end LocallyConstantTorsorSections

section CommLocallyConstantTorsorSections

variable {I X R : Type*} [TopologicalSpace X] [CommSemiring R]

namespace TorsorSection

/-- Over a commutative semiring $R$, the product of locally constant torsor sections is locally
constant. -/
instance instIsLocallyConstantTorsorSectionMul {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} (s₁ : TorsorSection L₁) (s₂ : TorsorSection L₂)
    [h₁ : IsLocallyConstantTorsorSection s₁] [h₂ : IsLocallyConstantTorsorSection s₂] :
    IsLocallyConstantTorsorSection (s₁.mul s₂) :=
  ⟨fun i ↦ (h₁.isLocallyConstant i).mul (h₂.isLocallyConstant i)⟩

/-- Over a commutative semiring $R$, the inverse of a locally constant torsor section is locally
constant. -/
instance instIsLocallyConstantTorsorSectionInv {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} (s : TorsorSection L) [hs : IsLocallyConstantTorsorSection s] :
    IsLocallyConstantTorsorSection s.inv :=
  ⟨fun i ↦ (hs.isLocallyConstant_units i).comp fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R)⟩

end TorsorSection

/-- Over a commutative semiring $R$, the product of two locally constant torsor sections satisfies
`IsLocallyConstantTorsorSection`. -/
lemma IsLocallyConstantTorsorSection.mul {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U R} {s₁ : TorsorSection L₁} {s₂ : TorsorSection L₂}
    (h₁ : IsLocallyConstantTorsorSection s₁) (h₂ : IsLocallyConstantTorsorSection s₂) :
    IsLocallyConstantTorsorSection (s₁.mul s₂) :=
  ⟨fun i ↦ (h₁.isLocallyConstant i).mul (h₂.isLocallyConstant i)⟩

/-- Over a commutative semiring $R$, the inverse of a locally constant torsor section satisfies
`IsLocallyConstantTorsorSection`. -/
lemma IsLocallyConstantTorsorSection.inv {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U R} {s : TorsorSection L} (hs : IsLocallyConstantTorsorSection s) :
    IsLocallyConstantTorsorSection s.inv :=
  ⟨fun i ↦ (hs.isLocallyConstant_units i).comp fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R)⟩

end CommLocallyConstantTorsorSections

section NonVacuityWitnesses

/-- Spatially varying torsor section $s_i(n, t) = 2^{(|n| + 1) i} \in \mathbb{R}^\times$ of
`intUnitIntervalTorsor` on $\mathbb{Z} \times [0, 1]$ relative to `intUnitIntervalCover`. -/
noncomputable def witnessTorsorSection : TorsorSection intUnitIntervalTorsor where
  val i p := (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * i)
  val_eq_transition_mul' i j p _ _ := by
    simp only [intUnitIntervalTorsor_transition_eq, ← zpow_add, ← mul_add, sub_add_cancel]

lemma witnessTorsorSection_def :
    witnessTorsorSection =
      ⟨fun i p ↦ (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * i),
        fun i j p _ _ ↦ by
          simp only [intUnitIntervalTorsor_transition_eq, ← zpow_add, ← mul_add,
            sub_add_cancel]⟩ := by
  rfl

@[simp, grind =] lemma witnessTorsorSection_val_eq (i : ℤ)
    (p : ↥(intUnitIntervalCover i)) :
    witnessTorsorSection.val i p =
      (Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.1.natAbs : ℤ) + 1) * i) := by rfl

namespace TorsorSection

/-- `witnessTorsorSection` has locally constant chart components on $\mathbb{Z} \times [0, 1]$. -/
instance instIsLocallyConstantTorsorSectionWitness :
    IsLocallyConstantTorsorSection witnessTorsorSection :=
  ⟨fun i ↦
    let h : IsLocallyConstant (fun p : ℤ × Set.Icc (0 : ℝ) 1 ↦
        (((Units.mk0 (2 : ℝ) two_ne_zero) ^ (((p.1.natAbs : ℤ) + 1) * i) : ℝˣ) : ℝ)) :=
      fun s ↦ (isOpen_discrete
        ((fun n : ℤ ↦
          (((Units.mk0 (2 : ℝ) two_ne_zero) ^ (((n.natAbs : ℤ) + 1) * i) : ℝˣ) : ℝ)) ⁻¹'
          s)).preimage continuous_fst
    h.comp_continuous continuous_subtype_val⟩

end TorsorSection

private lemma isLocallyConstantTorsorSection_witness :
    IsLocallyConstantTorsorSection witnessTorsorSection := inferInstance

/-- Section value $s_1(0, 0) = 2 \ne 1$ of `witnessTorsorSection`. -/
lemma witnessTorsorSection_val_ne_one :
    (witnessTorsorSection.val 1 ⟨intUnitIntervalBase, trivial⟩ : ℝ) ≠ 1 := by
  norm_num [witnessTorsorSection_val_eq, intUnitIntervalBase_eq]

/-- Spatial variation $s_1(0, 0) \ne s_1(1, 0)$ of `witnessTorsorSection`. -/
lemma witnessTorsorSection_val_ne_shift :
    (witnessTorsorSection.val 1 ⟨intUnitIntervalBase, trivial⟩ : ℝ) ≠
      (witnessTorsorSection.val 1 ⟨intUnitIntervalShift, trivial⟩ : ℝ) := by
  norm_num [witnessTorsorSection_val_eq, intUnitIntervalBase_eq, intUnitIntervalShift_eq]

/-- Non-vacuity witness for `IsLocallyConstantTorsorSection` on the non-discrete space
$\mathbb{Z} \times [0, 1]$ with spatially varying section values. -/
lemma exists_isLocallyConstantTorsorSection_nontrivial :
    ∃ s : TorsorSection intUnitIntervalTorsor,
      (s.val 1 ⟨intUnitIntervalBase, trivial⟩ : ℝ) ≠ 1 ∧
      (s.val 1 ⟨intUnitIntervalBase, trivial⟩ : ℝ) ≠
        (s.val 1 ⟨intUnitIntervalShift, trivial⟩ : ℝ) ∧
      IsLocallyConstantTorsorSection s :=
  ⟨witnessTorsorSection, witnessTorsorSection_val_ne_one, witnessTorsorSection_val_ne_shift,
    isLocallyConstantTorsorSection_witness⟩

/-- Non-tautology witness for `IsLocallyConstantTorsorSection` on $\mathbb{Z} \times [0, 1]$ via
the continuous non-locally-constant torsor section $s_i(n, t) = t + 1$ of
$\underline{\mathbb{R}}$. -/
lemma exists_not_isLocallyConstantTorsorSection :
    ∃ s : TorsorSection (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover),
      ¬ IsLocallyConstantTorsorSection s := by
  refine ⟨{
    val := fun _ p ↦ Units.mk0 ((p.1.2 : ℝ) + 1)
      (ne_of_gt (add_pos_of_nonneg_of_pos p.1.2.2.1 zero_lt_one))
    val_eq_transition_mul' := fun _ _ _ _ _ ↦ by
      simp only [RankOneCocycle.trivial_transition, one_mul]
  }, fun h ↦ ?_⟩
  have hlc : IsLocallyConstant (fun p : ℤ × Set.Icc (0 : ℝ) 1 ↦
      ((Units.mk0 ((p.2 : ℝ) + 1)
        (ne_of_gt (add_pos_of_nonneg_of_pos p.2.2.1 zero_lt_one)) : ℝˣ) : ℝ)) :=
    (h.isLocallyConstant 0).comp_continuous (continuous_id.subtype_mk fun _ ↦ trivial)
  have heq := isLocallyConstant_apply_intUnitIntervalBase_eq_one hlc
  norm_num [intUnitIntervalBase_eq] at heq

end NonVacuityWitnesses

end PaperLib.RankOneLocalSystem
