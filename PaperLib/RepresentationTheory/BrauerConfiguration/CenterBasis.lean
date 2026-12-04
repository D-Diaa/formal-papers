module

public import PaperLib.RepresentationTheory.BrauerConfiguration.MultisetEquivalence
public import PaperLib.RepresentationTheory.BrauerConfiguration.ProjectiveHeart
public import PaperLib.RepresentationTheory.BrauerConfiguration.Symmetric
public import TauCeti.Algebra.Subalgebra.Center

/-!
# Reduced Brauer Configurations, Loops, and Central Basis Elements

This module introduces reduced Brauer configurations, pruned-quiver loop angles, exceptional
valency-$1$ vertices, and Sierra's explicit central basis index and linearly independent family for
the center $Z(\Lambda_\Gamma(k))$ (`Subalgebra.center k (Γ.BrauerAlgebra k)`) of a Brauer
configuration algebra (following A. Sierra, *J. Algebra* 510 (2018), 289--318):

1. **Reduced Brauer configurations**:
   - `BrauerConfiguration.IsReduced` and `MultisetBrauerConfiguration.IsReduced` assert the absence
     of truncated vertices ($\mathfrak{m}(w)\,\mathrm{val}(w) \neq 1$), automatically supplying
     `IsNondegenerate` and $\ell(h) \ge 2$ for every angle $h$ on a finite angle type $H$.
2. **Loops and exceptional valency-$1$ vertices**:
   - `BrauerConfiguration.IsLoopAngle` characterizes non-truncated angles $h \in H$ with
     $[\sigma(h)] = [h]$, in canonical bijection (`loopAngleEquiv`) with directed loops
     $\Sigma u : Q_0, (u \longrightarrow u)$ of the pruned Brauer quiver $Q_\Gamma$, counted by
     `BrauerConfiguration.numLoops`.
   - `BrauerConfiguration.IsValencyOneHighMult` characterizes vertices $w \in \Gamma_0$ of
     valency $1$ and multiplicity $\mathfrak{m}(w) > 1$, counted by `cardExceptionalVertices`,
     satisfying $|\Gamma_0| \le \sum_w \mathfrak{m}(w)$ and
     $|\mathcal{E}_\Gamma| \le \#\mathrm{Loops}(Q_\Gamma)$.
3. **Central basis index and linear independence**:
   - `BrauerConfiguration.CenterBasisIndex` indexes the four central families: $1$,
     polygon special cycles $\overline{C}_U$, vertex-orbit power sums
     $\sum_{h \in s^{-1}(w)} \overline{C(h, (r + 1)\,\mathrm{val}(w))}$
     ($0 \le r < \mathfrak{m}(w) - 1$), and loop duals $\overline{C(\sigma(h), \ell(h) - 1)}$ for
     loop angles with non-exceptional incident vertex.
   - `BrauerConfiguration.centerBasisElem_mem_center` proves every generator lies in
     `Subalgebra.center k (Γ.BrauerAlgebra k)` over an arbitrary commutative ring $k$, and
     `BrauerConfiguration.linearIndependent_centerBasisElem` establishes $k$-linear independence.

Spanning over connected reduced Brauer configurations and Sierra's center dimension formula are
developed in `PaperLib.RepresentationTheory.BrauerConfiguration.CenterDimension`.

## Main declarations

- `BrauerConfiguration.IsReduced`, `BrauerConfiguration.isReduced_iff`,
  `BrauerConfiguration.not_isTruncated_of_isReduced`,
  `BrauerConfiguration.instIsNondegenerateOfIsReduced`,
  `BrauerConfiguration.two_le_specialCycleLength_of_isReduced`.
- `MultisetBrauerConfiguration.IsReduced`, `MultisetBrauerConfiguration.isReduced_iff`,
  `MultisetBrauerConfiguration.not_isTruncated_of_isReduced`,
  `MultisetBrauerConfiguration.instIsNondegenerateOfIsReduced`,
  `MultisetBrauerConfiguration.isReduced_toBrauerConfiguration_iff`,
  `BrauerConfiguration.isReduced_toMultisetBrauerConfiguration_iff`.
- `BrauerConfiguration.IsLoopAngle`, `BrauerConfiguration.isLoopAngle_iff`,
  `BrauerConfiguration.isLoopAngle_iff_of_isReduced`, `BrauerConfiguration.loopAngleEquiv`,
  `BrauerConfiguration.numLoops`, `BrauerConfiguration.numLoops_eq_card_quiverLoops`.
- `BrauerConfiguration.IsValencyOneHighMult`, `BrauerConfiguration.isValencyOneHighMult_iff`,
  `BrauerConfiguration.IsValencyOneHighMult.not_isTruncated`,
  `BrauerConfiguration.IsValencyOneHighMult.isLoopAngle`,
  `BrauerConfiguration.cardExceptionalVertices`, `BrauerConfiguration.card_vertex_le_sum_m`,
  `BrauerConfiguration.exceptionalVertexAngleEquiv`,
  `BrauerConfiguration.cardExceptionalVertices_le_numLoops`.
- `BrauerConfiguration.CenterBasisIndex`, `BrauerConfiguration.centerBasisIndexEquiv`,
  `BrauerConfiguration.vertexPowerVal`, `BrauerConfiguration.loopDualVal`,
  `BrauerConfiguration.centerBasisVal`, `BrauerConfiguration.centerBasisElem_mem_center`,
  `BrauerConfiguration.centerBasisElem`, `BrauerConfiguration.linearIndependent_centerBasisElem`.
-/

public section

section ReducedConfigurations

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

/-- A Brauer configuration $\Gamma$ is *reduced* if it has no truncated vertices
($\mathfrak{m}(w)\,\mathrm{val}(w) \neq 1$ for every $w \in \Gamma_0$). -/
class IsReduced {H : Type*} (Γ : BrauerConfiguration H) : Prop where
  /-- Every vertex of $\Gamma$ is non-truncated. -/
  forall_not_isTruncated : ∀ w : Γ.Vertex, ¬ Γ.IsTruncated w

section BasicReducedAPI

variable {H : Type*}

/-- Unpacking characterization of `BrauerConfiguration.IsReduced`. -/
@[simp, grind =]
theorem isReduced_iff (Γ : BrauerConfiguration H) :
    Γ.IsReduced ↔ ∀ w : Γ.Vertex, ¬ Γ.IsTruncated w :=
  ⟨fun h ↦ h.forall_not_isTruncated, fun h ↦ ⟨h⟩⟩

/-- Explicit-parameter projection extracting `¬ Γ.IsTruncated w` from `[Γ.IsReduced]`. -/
theorem not_isTruncated_of_isReduced (Γ : BrauerConfiguration H) [hΓ : Γ.IsReduced]
    (w : Γ.Vertex) : ¬ Γ.IsTruncated w :=
  hΓ.forall_not_isTruncated w

/-- Every reduced Brauer configuration is automatically nondegenerate. -/
instance instIsNondegenerateOfIsReduced (Γ : BrauerConfiguration H) [hΓ : Γ.IsReduced] :
    Γ.IsNondegenerate :=
  Γ.isNondegenerate_of_forall_not_isTruncated hΓ.forall_not_isTruncated

/-- On a finite half-edge type $H$, every angle $h \in H$ of a reduced Brauer configuration
satisfies $2 \le \ell(h)$. -/
theorem two_le_specialCycleLength_of_isReduced [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsReduced] (h : H) : 2 ≤ Γ.specialCycleLength h :=
  (Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr
    (Γ.not_isTruncated_of_isReduced (Γ.s h))

end BasicReducedAPI

end BrauerConfiguration

namespace MultisetBrauerConfiguration

/-- A labeled-multiset Brauer configuration $M$ is *reduced* if it has no truncated vertices in
$\Gamma_0$. -/
class IsReduced {Γ₀ Γ₁ : Type*} (M : MultisetBrauerConfiguration Γ₀ Γ₁) : Prop where
  /-- Every vertex in $\Gamma_0$ is non-truncated. -/
  forall_not_isTruncated : ∀ u : Γ₀, ¬ M.IsTruncated u

section BasicMultisetReduced

variable {Γ₀ Γ₁ : Type*}

/-- Unpacking characterization of `MultisetBrauerConfiguration.IsReduced`. -/
@[simp, grind =]
theorem isReduced_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.IsReduced ↔ ∀ u : Γ₀, ¬ M.IsTruncated u :=
  ⟨fun h ↦ h.forall_not_isTruncated, fun h ↦ ⟨h⟩⟩

/-- Explicit-parameter projection extracting `¬ M.IsTruncated u` from `[M.IsReduced]`. -/
theorem not_isTruncated_of_isReduced (M : MultisetBrauerConfiguration Γ₀ Γ₁) [hM : M.IsReduced]
    (u : Γ₀) : ¬ M.IsTruncated u :=
  hM.forall_not_isTruncated u

/-- Every reduced labeled-multiset Brauer configuration is automatically nondegenerate. -/
instance instIsNondegenerateOfIsReduced (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    [hM : M.IsReduced] : M.IsNondegenerate :=
  M.isNondegenerate_of_forall_not_isTruncated hM.forall_not_isTruncated

/-- `M.toBrauerConfiguration` is reduced if and only if $M$ is reduced. -/
theorem isReduced_toBrauerConfiguration_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.IsReduced ↔ M.IsReduced := by
  rw [BrauerConfiguration.isReduced_iff, isReduced_iff]
  refine ⟨fun h u ↦ ?_, fun h w ↦ (M.isTruncated_toBrauerConfiguration_iff w).not.mpr (h _)⟩
  have hw := h (M.vertexEquiv.symm u)
  rwa [M.isTruncated_toBrauerConfiguration_iff, M.vertexEquiv.apply_symm_apply] at hw

/-- Typeclass propagation of `IsReduced` along `toBrauerConfiguration`. -/
instance instIsReducedToBrauerConfiguration (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    [M.IsReduced] : M.toBrauerConfiguration.IsReduced :=
  (M.isReduced_toBrauerConfiguration_iff).mpr inferInstance

end BasicMultisetReduced

end MultisetBrauerConfiguration

namespace BrauerConfiguration

/-- On a finite angle type $H$, `Γ.toMultisetBrauerConfiguration` is reduced if and only if
$\Gamma$ is reduced. -/
theorem isReduced_toMultisetBrauerConfiguration_iff {H : Type*} [Fintype H]
    (Γ : BrauerConfiguration H) :
    Γ.toMultisetBrauerConfiguration.IsReduced ↔ Γ.IsReduced := by
  rw [MultisetBrauerConfiguration.isReduced_iff, BrauerConfiguration.isReduced_iff]
  exact forall_congr' fun w ↦ (Γ.isTruncated_toMultisetBrauerConfiguration_iff w).not

/-- Typeclass propagation of `IsReduced` along `toMultisetBrauerConfiguration`. -/
instance instIsReducedToMultisetBrauerConfiguration {H : Type*} [Fintype H]
    (Γ : BrauerConfiguration H) [Γ.IsReduced] :
    Γ.toMultisetBrauerConfiguration.IsReduced :=
  (Γ.isReduced_toMultisetBrauerConfiguration_iff).mpr inferInstance

end BrauerConfiguration

end ReducedConfigurations

section LoopsAndExceptionalVertices

namespace BrauerConfiguration

open TauCeti TauCeti.Quiver

variable {H : Type*}

/-- An angle $h \in H$ of $\Gamma$ is a *loop angle* if its incident vertex $s(h)$ is non-truncated
and $\sigma(h)$ belongs to the same polygon as $h$ ($[\sigma(h)] = [h]$), i.e., $\alpha_h$ is a
loop arrow in the pruned Brauer quiver $Q_\Gamma$. -/
@[expose] def IsLoopAngle (Γ : BrauerConfiguration H) (h : H) : Prop :=
  ¬ Γ.IsTruncated (Γ.s h) ∧ Γ.polygonOf (Γ.σ h) = Γ.polygonOf h

/-- Definitional characterization of `BrauerConfiguration.IsLoopAngle`. -/
@[simp, grind =]
lemma isLoopAngle_iff (Γ : BrauerConfiguration H) (h : H) :
    Γ.IsLoopAngle h ↔ ¬ Γ.IsTruncated (Γ.s h) ∧ Γ.polygonOf (Γ.σ h) = Γ.polygonOf h :=
  Iff.rfl

/-- In a reduced Brauer configuration, $h \in H$ is a loop angle if and only if
$[\sigma(h)] = [h]$. -/
theorem isLoopAngle_iff_of_isReduced (Γ : BrauerConfiguration H) [Γ.IsReduced] (h : H) :
    Γ.IsLoopAngle h ↔ Γ.polygonOf (Γ.σ h) = Γ.polygonOf h := by
  rw [isLoopAngle_iff]
  exact and_iff_right (Γ.not_isTruncated_of_isReduced (Γ.s h))

/-- Decidable predicate instance for `BrauerConfiguration.IsLoopAngle` on a finite decidable
angle type with decidable $\psi$. -/
instance instDecidablePredIsLoopAngle [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] : DecidablePred Γ.IsLoopAngle :=
  fun h ↦ decidable_of_iff (¬ Γ.IsTruncated (Γ.s h) ∧ Γ.ψ (Γ.σ h) h) <| by
    rw [isLoopAngle_iff, Γ.polygonOf_eq_iff]

/-- Canonical bijection between loop angles $\{h \in H \mid \mathrm{IsLoopAngle}\, h\}$ and bundled
loop arrows $\Sigma u : Q_0, (u \longrightarrow u)$ in the pruned Brauer quiver $Q_\Gamma$. -/
@[expose] def loopAngleEquiv (Γ : BrauerConfiguration H) :
    {h : H // Γ.IsLoopAngle h} ≃ Σ u : Γ.QuiverVertex, (u ⟶ u) where
  toFun x :=
    ⟨Γ.qVertex x.1, ⟨x.1, x.2.1, rfl, QuiverVertex.ext x.2.2⟩⟩
  invFun y :=
    ⟨y.2.angle, y.2.not_isTruncated,
      (congrArg QuiverVertex.polygon y.2.target_eq).trans
        (congrArg QuiverVertex.polygon y.2.source_eq.symm)⟩
  left_inv x := by rcases x with ⟨h, _⟩; rfl
  right_inv y := by
    rcases y with ⟨⟨U⟩, ⟨h, ht, hsrc, htar⟩⟩
    have hU : U = Γ.polygonOf h := (congrArg QuiverVertex.polygon hsrc).symm
    subst hU
    rfl

/-- Forward vertex projection of `BrauerConfiguration.loopAngleEquiv`. -/
@[simp, grind =]
lemma loopAngleEquiv_fst (Γ : BrauerConfiguration H) (x : {h : H // Γ.IsLoopAngle h}) :
    (Γ.loopAngleEquiv x).1 = Γ.qVertex x.1 :=
  rfl

/-- Forward arrow-angle projection of `BrauerConfiguration.loopAngleEquiv`. -/
@[simp, grind =]
lemma loopAngleEquiv_snd_angle (Γ : BrauerConfiguration H) (x : {h : H // Γ.IsLoopAngle h}) :
    (Γ.loopAngleEquiv x).2.angle = x.1 :=
  rfl

/-- Inverse angle projection of `BrauerConfiguration.loopAngleEquiv`. -/
@[simp, grind =]
lemma loopAngleEquiv_symm_coe (Γ : BrauerConfiguration H) (y : Σ u : Γ.QuiverVertex, (u ⟶ u)) :
    ((Γ.loopAngleEquiv.symm y : {h : H // Γ.IsLoopAngle h}) : H) = y.2.angle :=
  rfl

/-- Number of loops $\#\mathrm{Loops}(Q_\Gamma)$ in the pruned Brauer quiver $Q_\Gamma$. -/
@[expose] def numLoops [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] : ℕ :=
  Fintype.card {h : H // Γ.IsLoopAngle h}

/-- Definitional unfolding of `BrauerConfiguration.numLoops`. -/
lemma numLoops_def [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    Γ.numLoops = Fintype.card {h : H // Γ.IsLoopAngle h} :=
  rfl

/-- `BrauerConfiguration.numLoops` equals the cardinality of the sigma type of quiver loops
$\Sigma u : Q_0, (u \longrightarrow u)$. -/
theorem numLoops_eq_card_quiverLoops [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] :
    let _ : ∀ u : Γ.QuiverVertex, Fintype (u ⟶ u) := fun u ↦ Arrow.instFintype Γ u u
    Γ.numLoops = Fintype.card (Σ u : Γ.QuiverVertex, (u ⟶ u)) := by
  let _ : ∀ u : Γ.QuiverVertex, Fintype (u ⟶ u) := fun u ↦ Arrow.instFintype Γ u u
  exact Fintype.card_congr Γ.loopAngleEquiv

/-- A vertex $w \in \Gamma_0$ is an *exceptional valency-$1$ vertex* (in the sense of Sierra) if
$\mathrm{val}(w) = 1$ and $\mathfrak{m}(w) > 1$. -/
@[expose] def IsValencyOneHighMult (Γ : BrauerConfiguration H) (w : Γ.Vertex) : Prop :=
  Γ.valency w = 1 ∧ 1 < Γ.m w

/-- Definitional characterization of `BrauerConfiguration.IsValencyOneHighMult`. -/
@[simp, grind =]
lemma isValencyOneHighMult_iff (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.IsValencyOneHighMult w ↔ Γ.valency w = 1 ∧ 1 < Γ.m w :=
  Iff.rfl

/-- Every vertex satisfying `BrauerConfiguration.IsValencyOneHighMult` is non-truncated. -/
theorem IsValencyOneHighMult.not_isTruncated {Γ : BrauerConfiguration H} {w : Γ.Vertex}
    (hw : Γ.IsValencyOneHighMult w) : ¬ Γ.IsTruncated w := by
  rw [Γ.isTruncated_iff, hw.1, mul_one]
  exact hw.2.ne'

/-- If $s(h)$ has valency $1$, then $\sigma(h) = h$. -/
lemma σ_apply_eq_self_of_valency_eq_one {Γ : BrauerConfiguration H} {h : H}
    (hv : Γ.valency (Γ.s h) = 1) : Γ.σ h = h := by
  simpa [hv] using Γ.σ_pow_valency_apply h

/-- If $s(h_1)$ has valency $1$, then $s(h_1) = s(h_2)$ holds if and only if $h_1 = h_2$. -/
lemma s_eq_iff_eq_of_valency_eq_one {Γ : BrauerConfiguration H} {h₁ h₂ : H}
    (hv : Γ.valency (Γ.s h₁) = 1) : Γ.s h₁ = Γ.s h₂ ↔ h₁ = h₂ := by
  rw [Γ.s_eq_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ h ▸ Equiv.Perm.SameCycle.rfl⟩
  rw [← hz]
  exact
    (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self
      (σ_apply_eq_self_of_valency_eq_one hv) z).symm

/-- Every angle incident to an exceptional valency-$1$ vertex is a loop angle. -/
theorem IsValencyOneHighMult.isLoopAngle {Γ : BrauerConfiguration H} {h : H}
    (hw : Γ.IsValencyOneHighMult (Γ.s h)) : Γ.IsLoopAngle h :=
  ⟨hw.not_isTruncated, by rw [σ_apply_eq_self_of_valency_eq_one hw.1]⟩

/-- Decidable predicate instance for `BrauerConfiguration.IsValencyOneHighMult` on a finite
decidable half-edge type. -/
instance instDecidablePredIsValencyOneHighMult [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) : DecidablePred Γ.IsValencyOneHighMult :=
  fun w ↦ decidable_of_iff ((Finset.univ.filter fun h : H ↦ Γ.s h = w).card = 1 ∧ 1 < Γ.m w) <| by
    rw [Γ.isValencyOneHighMult_iff, Γ.valency_eq_card_vertexFinset, Γ.vertexFinset_def]

/-- Number $|\mathcal{E}_\Gamma|$ of exceptional valency-$1$ vertices
$\{w \in \Gamma_0 \mid \mathrm{val}(w) = 1 \wedge \mathfrak{m}(w) > 1\}$. -/
@[expose] def cardExceptionalVertices [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) : ℕ :=
  Fintype.card {w : Γ.Vertex // Γ.IsValencyOneHighMult w}

/-- Definitional unfolding of `BrauerConfiguration.cardExceptionalVertices`. -/
lemma cardExceptionalVertices_def [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) :
    Γ.cardExceptionalVertices = Fintype.card {w : Γ.Vertex // Γ.IsValencyOneHighMult w} :=
  rfl

/-- Every vertex has multiplicity $\mathfrak{m}(w) \ge 1$, so $|\Gamma_0| \le \sum_{w \in \Gamma_0}
\mathfrak{m}(w)$. -/
theorem card_vertex_le_sum_m [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) :
    Fintype.card Γ.Vertex ≤ ∑ w : Γ.Vertex, Γ.m w := by
  calc Fintype.card Γ.Vertex = ∑ _w : Γ.Vertex, 1 := by simp
    _ ≤ ∑ w : Γ.Vertex, Γ.m w := Finset.sum_le_sum fun w _ ↦ Γ.one_le_m w

/-- Canonical bijection between exceptional valency-$1$ vertices and angles incident to exceptional
valency-$1$ vertices (all of which are loop angles). -/
noncomputable def exceptionalVertexAngleEquiv (Γ : BrauerConfiguration H) :
    {w : Γ.Vertex // Γ.IsValencyOneHighMult w} ≃ {h : H // Γ.IsValencyOneHighMult (Γ.s h)} where
  toFun w := ⟨(Γ.s_surjective w.1).choose, (Γ.s_surjective w.1).choose_spec.symm ▸ w.2⟩
  invFun h := ⟨Γ.s h.1, h.2⟩
  left_inv w := Subtype.ext (Γ.s_surjective w.1).choose_spec
  right_inv h := Subtype.ext <| by
    have hs : Γ.s (Γ.s_surjective (Γ.s h.1)).choose = Γ.s h.1 :=
      (Γ.s_surjective (Γ.s h.1)).choose_spec
    exact ((s_eq_iff_eq_of_valency_eq_one h.2.1).mp hs.symm).symm

/-- Every exceptional valency-$1$ vertex contributes a unique loop angle, so
$|\mathcal{E}_\Gamma| \le \#\mathrm{Loops}(Q_\Gamma)$. -/
theorem cardExceptionalVertices_le_numLoops [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    Γ.cardExceptionalVertices ≤ Γ.numLoops := by
  classical
  rw [cardExceptionalVertices_def, numLoops_def, Fintype.card_congr Γ.exceptionalVertexAngleEquiv]
  exact Fintype.card_le_of_injective
    (fun x : {h : H // Γ.IsValencyOneHighMult (Γ.s h)} ↦
      (⟨x.1, x.2.isLoopAngle⟩ : {h : H // Γ.IsLoopAngle h}))
    (fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : {h : H // Γ.IsLoopAngle h} → H) hxy))

end BrauerConfiguration

end LoopsAndExceptionalVertices

section CenterBasisCore

namespace BrauerConfiguration

open TauCeti

section CenterBasisDefs

variable {H : Type*}

/-- Index type $\mathcal{I}_Z(\Gamma)$ of Sierra's free $k$-basis of the center
$Z(\Lambda_\Gamma(k))$ of a reduced connected Brauer configuration algebra:
- `unit`: the multiplicative identity $1 = \sum_{U \in \Gamma_1} \overline{e}_U$;
- `specialCycle U`: the polygon special cycle $\overline{C}_U$ ($U \in \Gamma_1$);
- `vertexPower w r`: the full-orbit power sum
  $\sum_{h \in s^{-1}(w)} \overline{C(h, (r + 1)\,\mathrm{val}(w))}$ ($w \in \Gamma_0$,
  $0 \le r < \mathfrak{m}(w) - 1$);
- `loopDual h hloop hnot`: the loop-dual basis element
  $\overline{C(\sigma(h), \ell(h) - 1)}$ for each loop angle $h \in H$ whose incident vertex
  $s(h)$ is not an exceptional valency-$1$ vertex. -/
inductive CenterBasisIndex (Γ : BrauerConfiguration H) : Type _
  | unit : CenterBasisIndex Γ
  | specialCycle (U : Γ.Polygon) : CenterBasisIndex Γ
  | vertexPower (w : Γ.Vertex) (r : Fin (Γ.m w - 1)) : CenterBasisIndex Γ
  | loopDual (h : H) (hloop : Γ.IsLoopAngle h) (hnot : ¬ Γ.IsValencyOneHighMult (Γ.s h)) :
      CenterBasisIndex Γ

/-- Explicit decomposition equivalence for `BrauerConfiguration.CenterBasisIndex`. -/
@[expose] def centerBasisIndexEquiv (Γ : BrauerConfiguration H) :
    Γ.CenterBasisIndex ≃
      Unit ⊕ Γ.Polygon ⊕ (Σ w : Γ.Vertex, Fin (Γ.m w - 1)) ⊕
        {h : H // Γ.IsLoopAngle h ∧ ¬ Γ.IsValencyOneHighMult (Γ.s h)} where
  toFun
    | .unit => .inl ()
    | .specialCycle U => .inr (.inl U)
    | .vertexPower w r => .inr (.inr (.inl ⟨w, r⟩))
    | .loopDual h hl hn => .inr (.inr (.inr ⟨h, hl, hn⟩))
  invFun
    | .inl () => .unit
    | .inr (.inl U) => .specialCycle U
    | .inr (.inr (.inl x)) => .vertexPower x.1 x.2
    | .inr (.inr (.inr x)) => .loopDual x.1 x.2.1 x.2.2
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | U | ⟨w, r⟩ | ⟨h, hl, hn⟩ <;> rfl

/-- Projection extracting the angle of a `CenterBasisIndex.loopDual` constructor. -/
lemma centerBasisIndex_loopDual_inj {Γ : BrauerConfiguration H} {h₁ h₂ : H}
    {hl₁ : Γ.IsLoopAngle h₁} {hl₂ : Γ.IsLoopAngle h₂}
    {hn₁ : ¬ Γ.IsValencyOneHighMult (Γ.s h₁)} {hn₂ : ¬ Γ.IsValencyOneHighMult (Γ.s h₂)}
    (he : CenterBasisIndex.loopDual h₁ hl₁ hn₁ = CenterBasisIndex.loopDual h₂ hl₂ hn₂) :
    h₁ = h₂ := by
  cases he; rfl

/-- Projection extracting `(w, r)` from an equality of `CenterBasisIndex.vertexPower` values. -/
lemma centerBasisIndex_vertexPower_inj {Γ : BrauerConfiguration H} {w₁ w₂ : Γ.Vertex}
    {r₁ : Fin (Γ.m w₁ - 1)} {r₂ : Fin (Γ.m w₂ - 1)}
    (he : CenterBasisIndex.vertexPower w₁ r₁ = CenterBasisIndex.vertexPower w₂ r₂) :
    w₁ = w₂ ∧ (r₁ : ℕ) = (r₂ : ℕ) := by
  cases he; exact ⟨rfl, rfl⟩

/-- Finite index instance on `BrauerConfiguration.CenterBasisIndex` when $H$ is finite. -/
instance instFiniteCenterBasisIndex [Finite H] (Γ : BrauerConfiguration H) :
    Finite Γ.CenterBasisIndex :=
  Finite.of_equiv _ Γ.centerBasisIndexEquiv.symm

/-- `Fintype` instance on `BrauerConfiguration.CenterBasisIndex` when $H$ is finite and decidable
and $\psi$ is decidable. -/
instance instFintypeCenterBasisIndex [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] : Fintype Γ.CenterBasisIndex :=
  Fintype.ofEquiv _ Γ.centerBasisIndexEquiv.symm

/-- Classical decidable equality on `BrauerConfiguration.CenterBasisIndex`. -/
noncomputable instance instDecidableEqCenterBasisIndex (Γ : BrauerConfiguration H) :
    DecidableEq Γ.CenterBasisIndex := by
  classical
  exact Equiv.decidableEq Γ.centerBasisIndexEquiv

end CenterBasisDefs

section CenterBasisElements

variable {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

lemma vertexPower_pos (w : Γ.Vertex) (r : Fin (Γ.m w - 1)) :
    0 < (r.1 + 1) * Γ.valency w :=
  Nat.mul_pos (Nat.succ_pos _) (Γ.valency_pos w)

lemma vertexPower_lt (w : Γ.Vertex) (r : Fin (Γ.m w - 1)) {h : H} (hs : Γ.s h = w) :
    (r.1 + 1) * Γ.valency w < Γ.specialCycleLength h := by
  rw [Γ.specialCycleLength_apply, hs]
  have hr : r.1 + 1 < Γ.m w := by have := r.isLt; omega
  exact Nat.mul_lt_mul_of_pos_right hr (Γ.valency_pos w)

lemma loopDual_pos {h : H} (hloop : Γ.IsLoopAngle h) :
    0 < Γ.specialCycleLength h - 1 := by
  have hl := (Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr hloop.1
  omega

lemma loopDual_lt (h : H) :
    Γ.specialCycleLength h - 1 < Γ.specialCycleLength (Γ.σ h) := by
  rw [Γ.specialCycleLength_σ]
  have hpos := Γ.specialCycleLength_pos h
  omega

variable (k : Type*) [CommRing k] [Γ.IsReduced]

/-- Underlying element $\sum_{h \in s^{-1}(w)} \overline{C(h, (r + 1)\,\mathrm{val}(w))}$ in
$\Lambda_\Gamma(k)$ associated to a vertex-orbit power index $(w, r)$. -/
noncomputable def vertexPowerVal (w : Γ.Vertex) (r : Fin (Γ.m w - 1)) : Γ.BrauerAlgebra k :=
  let _ := Fintype.ofFinite {h : H // Γ.s h = w}
  ∑ h : {h : H // Γ.s h = w},
    (BasisIndex.properOrbit h.1 ((r.1 + 1) * Γ.valency w)
      (vertexPower_pos Γ w r) (vertexPower_lt Γ w r h.2)).toAlgebra k

/-- Definitional unfolding of `BrauerConfiguration.vertexPowerVal` as a sum over
`Γ.vertexFinset w` when $H$ carries `Fintype`. -/
lemma vertexPowerVal_eq_sum_vertexFinset {H' : Type*} [Fintype H'] (Γ' : BrauerConfiguration H')
    [Γ'.IsReduced] (w : Γ'.Vertex) (r : Fin (Γ'.m w - 1)) :
    Γ'.vertexPowerVal k w r =
      ∑ h ∈ (Γ'.vertexFinset w).attach,
        (BasisIndex.properOrbit h.1 ((r.1 + 1) * Γ'.valency w)
          (vertexPower_pos Γ' w r)
          (vertexPower_lt Γ' w r ((Γ'.mem_vertexFinset_iff).mp h.2))).toAlgebra k := by
  classical
  dsimp only [vertexPowerVal]
  let e : {h : H' // h ∈ Γ'.vertexFinset w} ≃ {h : H' // Γ'.s h = w} :=
    Equiv.subtypeEquivRight fun h ↦ Γ'.mem_vertexFinset_iff
  have hconv : (let _ := Fintype.ofFinite {h : H' // Γ'.s h = w}
      ∑ h : {h : H' // Γ'.s h = w},
        (BasisIndex.properOrbit h.1 ((r.1 + 1) * Γ'.valency w)
          (vertexPower_pos Γ' w r) (vertexPower_lt Γ' w r h.2)).toAlgebra k) =
      ∑ h : {h : H' // Γ'.s h = w},
        (BasisIndex.properOrbit h.1 ((r.1 + 1) * Γ'.valency w)
          (vertexPower_pos Γ' w r) (vertexPower_lt Γ' w r h.2)).toAlgebra k :=
    Finset.sum_congr (congrArg (@Finset.univ {h : H' // Γ'.s h = w}) (Subsingleton.elim _ _))
      fun _ _ ↦ rfl
  rw [hconv, ← e.sum_comp, ← Finset.sum_coe_sort_eq_attach]
  rfl

/-- Underlying element $\overline{C(\sigma(h), \ell(h) - 1)} \in \Lambda_\Gamma(k)$ associated to a
loop angle $h \in H$. -/
@[expose] noncomputable def loopDualVal (h : H) (hloop : Γ.IsLoopAngle h) :
    Γ.BrauerAlgebra k :=
  (BasisIndex.properOrbit (Γ.σ h) (Γ.specialCycleLength h - 1)
    (loopDual_pos Γ hloop) (loopDual_lt Γ h)).toAlgebra k

/-- Definitional unfolding of `BrauerConfiguration.loopDualVal`. -/
lemma loopDualVal_def (h : H) (hloop : Γ.IsLoopAngle h) :
    Γ.loopDualVal k h hloop =
      (BasisIndex.properOrbit (Γ.σ h) (Γ.specialCycleLength h - 1)
        (loopDual_pos Γ hloop) (loopDual_lt Γ h)).toAlgebra k :=
  rfl

/-- Realization map $\mathcal{I}_Z(\Gamma) \to \Lambda_\Gamma(k)$ sending each central basis index
to its element in $\Lambda_\Gamma(k)$. -/
@[expose] noncomputable def centerBasisVal : Γ.CenterBasisIndex → Γ.BrauerAlgebra k
  | .unit => 1
  | .specialCycle U => Γ.polygonSpecialCycle k U
  | .vertexPower w r => Γ.vertexPowerVal k w r
  | .loopDual h hloop _ => Γ.loopDualVal k h hloop

/-- Evaluation of `BrauerConfiguration.centerBasisVal` at `CenterBasisIndex.unit`. -/
@[simp, grind =]
lemma centerBasisVal_unit : Γ.centerBasisVal k .unit = 1 := rfl

/-- Evaluation of `BrauerConfiguration.centerBasisVal` at `CenterBasisIndex.specialCycle U`. -/
@[simp, grind =]
lemma centerBasisVal_specialCycle (U : Γ.Polygon) :
    Γ.centerBasisVal k (.specialCycle U) = Γ.polygonSpecialCycle k U := rfl

/-- Evaluation of `BrauerConfiguration.centerBasisVal` at
`CenterBasisIndex.vertexPower w r`. -/
@[simp, grind =]
lemma centerBasisVal_vertexPower (w : Γ.Vertex) (r : Fin (Γ.m w - 1)) :
    Γ.centerBasisVal k (.vertexPower w r) = Γ.vertexPowerVal k w r := rfl

/-- Evaluation of `BrauerConfiguration.centerBasisVal` at
`CenterBasisIndex.loopDual h hloop hnot`. -/
@[simp, grind =]
lemma centerBasisVal_loopDual (h : H) (hloop : Γ.IsLoopAngle h)
    (hnot : ¬ Γ.IsValencyOneHighMult (Γ.s h)) :
    Γ.centerBasisVal k (.loopDual h hloop hnot) = Γ.loopDualVal k h hloop := rfl

/-- Criterion for membership in `Subalgebra.center k (Γ.BrauerAlgebra k)` by commuting with every
normal-form basis element $b_\beta$ ($\beta \in \mathcal{B}_\Gamma$). -/
lemma mem_center_brauerAlgebra_iff {z : Γ.BrauerAlgebra k} :
    z ∈ Subalgebra.center k (Γ.BrauerAlgebra k) ↔
      ∀ b : Γ.BasisIndex, b.toAlgebra k * z = z * b.toAlgebra k := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun hz b ↦ hz (b.toAlgebra k), fun hb x ↦ ?_⟩
  classical
  cases nonempty_fintype H
  conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k x]
  conv_rhs => rw [← Γ.sum_coordLinear_smul_toAlgebra k x]
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_mul_assoc, mul_smul_comm, hb b]

lemma specialCycle_comm_toAlgebra (U : Γ.Polygon) (b : Γ.BasisIndex) :
    b.toAlgebra k * Γ.polygonSpecialCycle k U = Γ.polygonSpecialCycle k U * b.toAlgebra k := by
  classical
  cases b with
  | idem V =>
    rw [BasisIndex.toAlgebra_idem, ← BasisIndex.toAlgebra_specialCycle,
      Γ.vertexIdem_mul_toAlgebra k V (.specialCycle U),
      Γ.toAlgebra_mul_vertexIdem k (.specialCycle U) V,
      BasisIndex.targetPolygon_specialCycle, BasisIndex.sourcePolygon_specialCycle]
  | properOrbit h m hm₁ hm₂ =>
    rw [Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem k (fun _ hne ↦ by cases hne) U,
      Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem k U (fun _ hne ↦ by cases hne)]
  | specialCycle V =>
    rw [BasisIndex.toAlgebra_specialCycle,
      Γ.polygonSpecialCycle_mul_polygonSpecialCycle (k := k),
      Γ.polygonSpecialCycle_mul_polygonSpecialCycle (k := k)]

private lemma vertexPowerVal_comm_idem (w : Γ.Vertex) (r : Fin (Γ.m w - 1)) (U : Γ.Polygon) :
    Γ.vertexIdem k U * Γ.vertexPowerVal k w r = Γ.vertexPowerVal k w r * Γ.vertexIdem k U := by
  classical
  cases nonempty_fintype H
  rw [Γ.vertexPowerVal_eq_sum_vertexFinset k w r, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hs : Γ.s h.1 = w := (Γ.mem_vertexFinset_iff).mp h.2
  have hfix : (Γ.σ ^ ((r.1 + 1) * Γ.valency w)) h.1 = h.1 := by
    have hpow := (Γ.σ_pow_apply_eq_self_iff h.1 ((r.1 + 1) * Γ.valency (Γ.s h.1))).mpr
      (dvd_mul_left _ _)
    rwa [hs] at hpow
  rw [Γ.vertexIdem_mul_toAlgebra k U, Γ.toAlgebra_mul_vertexIdem k _ U,
    BasisIndex.targetPolygon_properOrbit, BasisIndex.sourcePolygon_properOrbit, hfix]

private lemma vertexPowerVal_comm_properOrbit (w : Γ.Vertex) (r : Fin (Γ.m w - 1))
    (f : H) (m' : ℕ) (hm'_pos : 0 < m') (hm'_lt : m' < Γ.specialCycleLength f) :
    (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k * Γ.vertexPowerVal k w r =
      Γ.vertexPowerVal k w r * (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k := by
  classical
  cases nonempty_fintype H
  let m := (r.1 + 1) * Γ.valency w
  rw [Γ.vertexPowerVal_eq_sum_vertexFinset k w r, Finset.mul_sum, Finset.sum_mul]
  by_cases hsf : Γ.s f = w
  · have hfix_all : ∀ x : H, Γ.s x = w → (Γ.σ ^ m) x = x := fun x hx ↦ by
      have hm_eq : m = (r.1 + 1) * Γ.valency (Γ.s x) := by rw [hx]
      rw [hm_eq]
      exact (Γ.σ_pow_apply_eq_self_iff x ((r.1 + 1) * Γ.valency (Γ.s x))).mpr (dvd_mul_left _ _)
    have hf_mem : f ∈ Γ.vertexFinset w := (Γ.mem_vertexFinset_iff).mpr hsf
    let g : H := (Γ.σ ^ m') f
    have hsg : Γ.s g = w := by dsimp only [g]; rw [Γ.s_σ_pow, hsf]
    have hg_mem : g ∈ Γ.vertexFinset w := (Γ.mem_vertexFinset_iff).mpr hsg
    have hlhs : ∑ h ∈ (Γ.vertexFinset w).attach,
        (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k *
          (BasisIndex.properOrbit h.1 m (vertexPower_pos Γ w r)
            (vertexPower_lt Γ w r ((Γ.mem_vertexFinset_iff).mp h.2))).toAlgebra k =
        (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k *
          (BasisIndex.properOrbit f m (vertexPower_pos Γ w r)
            (vertexPower_lt Γ w r hsf)).toAlgebra k := by
      have hterm : ∀ h ∈ (Γ.vertexFinset w).attach,
          (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k *
            (BasisIndex.properOrbit h.1 m (vertexPower_pos Γ w r)
              (vertexPower_lt Γ w r ((Γ.mem_vertexFinset_iff).mp h.2))).toAlgebra k =
          if h = ⟨f, hf_mem⟩ then
            (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k *
              (BasisIndex.properOrbit f m (vertexPower_pos Γ w r)
                (vertexPower_lt Γ w r hsf)).toAlgebra k
          else 0 := by
        intro h _
        by_cases he : h = ⟨f, hf_mem⟩
        · subst he; exact (ite_eq_left rfl).symm
        · rw [ite_eq_right he]
          have hs : Γ.s h.1 = w := (Γ.mem_vertexFinset_iff).mp h.2
          rw [Γ.properOrbit_mul_properOrbit k, hfix_all h.1 hs]
          exact ite_eq_right fun heq : f = h.1 ↦ he (Subtype.ext heq.symm)
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_attach _ ⟨f, hf_mem⟩)]
    have hrhs : ∑ h ∈ (Γ.vertexFinset w).attach,
        (BasisIndex.properOrbit h.1 m (vertexPower_pos Γ w r)
          (vertexPower_lt Γ w r ((Γ.mem_vertexFinset_iff).mp h.2))).toAlgebra k *
          (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k =
        (BasisIndex.properOrbit g m (vertexPower_pos Γ w r)
          (vertexPower_lt Γ w r hsg)).toAlgebra k *
          (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k := by
      have hterm : ∀ h ∈ (Γ.vertexFinset w).attach,
          (BasisIndex.properOrbit h.1 m (vertexPower_pos Γ w r)
            (vertexPower_lt Γ w r ((Γ.mem_vertexFinset_iff).mp h.2))).toAlgebra k *
            (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k =
          if h = ⟨g, hg_mem⟩ then
            (BasisIndex.properOrbit g m (vertexPower_pos Γ w r)
              (vertexPower_lt Γ w r hsg)).toAlgebra k *
              (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k
          else 0 := by
        intro h _
        by_cases he : h = ⟨g, hg_mem⟩
        · subst he; exact (ite_eq_left rfl).symm
        · rw [ite_eq_right he, Γ.properOrbit_mul_properOrbit k]
          exact ite_eq_right fun heq : h.1 = (Γ.σ ^ m') f ↦ he (Subtype.ext heq)
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_attach _ ⟨g, hg_mem⟩)]
    rw [hlhs, hrhs, Γ.properOrbit_mul_properOrbit k, Γ.properOrbit_mul_properOrbit k,
      hfix_all f hsf, ite_eq_left rfl, ite_eq_left rfl]
    have hcomm : m + m' = m' + m := Nat.add_comm m m'
    by_cases hsum : m + m' < Γ.specialCycleLength f
    · have hsum' : m' + m < Γ.specialCycleLength f := hcomm ▸ hsum
      rw [dite_eq_left hsum, dite_eq_left hsum']
      congr 1
      have hfn : ∀ n (hn₁ : 0 < n) (hn₂ : n < Γ.specialCycleLength f),
          m + m' = n → (BasisIndex.properOrbit f (m + m') (by omega) hsum : Γ.BasisIndex) =
            BasisIndex.properOrbit f n hn₁ hn₂ := by
        intro n hn₁ hn₂ heq; subst heq; rfl
      exact hfn (m' + m) (by omega) hsum' hcomm
    · rw [dite_eq_right hsum, dite_eq_right (hcomm ▸ hsum)]
      by_cases heq : m + m' = Γ.specialCycleLength f
      · rw [ite_eq_left heq, ite_eq_left (hcomm.symm.trans heq)]
      · rw [ite_eq_right heq, ite_eq_right (fun heq' ↦ heq (hcomm.trans heq'))]
  · have hlhs : ∑ h ∈ (Γ.vertexFinset w).attach,
        (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k *
          (BasisIndex.properOrbit h.1 m (vertexPower_pos Γ w r)
            (vertexPower_lt Γ w r ((Γ.mem_vertexFinset_iff).mp h.2))).toAlgebra k = 0 := by
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      rw [Γ.properOrbit_mul_properOrbit k]
      refine ite_eq_right fun heq ↦ hsf ?_
      rw [heq, Γ.s_σ_pow, (Γ.mem_vertexFinset_iff).mp h.2]
    have hrhs : ∑ h ∈ (Γ.vertexFinset w).attach,
        (BasisIndex.properOrbit h.1 m (vertexPower_pos Γ w r)
          (vertexPower_lt Γ w r ((Γ.mem_vertexFinset_iff).mp h.2))).toAlgebra k *
          (BasisIndex.properOrbit f m' hm'_pos hm'_lt).toAlgebra k = 0 := by
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      rw [Γ.properOrbit_mul_properOrbit k]
      refine ite_eq_right fun heq ↦ hsf ?_
      have hs := (Γ.mem_vertexFinset_iff).mp h.2
      rwa [heq, Γ.s_σ_pow] at hs
    rw [hlhs, hrhs]

private lemma loopDualVal_comm_toAlgebra (h : H) (hloop : Γ.IsLoopAngle h) (b : Γ.BasisIndex) :
    b.toAlgebra k * Γ.loopDualVal k h hloop = Γ.loopDualVal k h hloop * b.toAlgebra k := by
  classical
  have hl : 2 ≤ Γ.specialCycleLength h :=
    (Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr hloop.1
  have hend : (Γ.σ ^ (Γ.specialCycleLength h - 1)) (Γ.σ h) = h := by
    calc (Γ.σ ^ (Γ.specialCycleLength h - 1)) (Γ.σ h)
        = (Γ.σ ^ (Γ.specialCycleLength h - 1 + 1)) h := by rw [pow_succ, Equiv.Perm.mul_apply]
      _ = (Γ.σ ^ Γ.specialCycleLength h) h := by rw [Nat.sub_add_cancel (by omega)]
      _ = h := Γ.σ_pow_specialCycleLength_apply h
  have htarget : (BasisIndex.properOrbit (Γ.σ h) (Γ.specialCycleLength h - 1)
      (loopDual_pos Γ hloop) (loopDual_lt Γ h)).targetPolygon = Γ.polygonOf h := by
    rw [BasisIndex.targetPolygon_properOrbit, hend]
  have hsource : (BasisIndex.properOrbit (Γ.σ h) (Γ.specialCycleLength h - 1)
      (loopDual_pos Γ hloop) (loopDual_lt Γ h)).sourcePolygon = Γ.polygonOf h := by
    rw [BasisIndex.sourcePolygon_properOrbit, hloop.2]
  cases b with
  | idem U =>
    rw [BasisIndex.toAlgebra_idem, loopDualVal_def,
      Γ.vertexIdem_mul_toAlgebra k U, Γ.toAlgebra_mul_vertexIdem k _ U, htarget, hsource]
  | specialCycle U =>
    rw [BasisIndex.toAlgebra_specialCycle, loopDualVal_def,
      Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem k U (fun _ hne ↦ by cases hne),
      Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem k (fun _ hne ↦ by cases hne) U]
  | properOrbit f m' hm'_pos hm'_lt =>
    rw [loopDualVal_def]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm'_pos) with hm'1 | hm'_gt1
    · subst hm'1
      rw [Γ.properOrbit_mul_properOrbit k, Γ.properOrbit_mul_properOrbit k, hend, pow_one]
      by_cases hfh : f = h
      · subst hfh
        have hsum_eq : Γ.specialCycleLength f - 1 + 1 = Γ.specialCycleLength (Γ.σ f) := by
          rw [Γ.specialCycleLength_σ]; omega
        have hsum_eq' : 1 + (Γ.specialCycleLength f - 1) = Γ.specialCycleLength f := by omega
        have hnot_lt : ¬ (Γ.specialCycleLength f - 1 + 1 < Γ.specialCycleLength (Γ.σ f)) := by
          omega
        have hnot_lt' : ¬ (1 + (Γ.specialCycleLength f - 1) < Γ.specialCycleLength f) := by omega
        rw [ite_eq_left rfl, ite_eq_left rfl, dite_eq_right hnot_lt, dite_eq_right hnot_lt',
          ite_eq_left hsum_eq, ite_eq_left hsum_eq', hloop.2]
      · have hσne : Γ.σ h ≠ Γ.σ f := fun hc ↦ hfh (Γ.σ.injective hc.symm)
        rw [ite_eq_right hfh, ite_eq_right hσne]
    · rw [Γ.properOrbit_mul_properOrbit k, Γ.properOrbit_mul_properOrbit k, hend]
      have hlhs : (if f = h then
          if hsum : Γ.specialCycleLength h - 1 + m' < Γ.specialCycleLength (Γ.σ h) then
            (BasisIndex.properOrbit (Γ.σ h) (Γ.specialCycleLength h - 1 + m')
              (by omega) hsum).toAlgebra k
          else if Γ.specialCycleLength h - 1 + m' = Γ.specialCycleLength (Γ.σ h) then
            Γ.polygonSpecialCycle k (Γ.polygonOf (Γ.σ h))
          else 0
        else 0) = 0 := by
        by_cases hfh : f = h
        · subst hfh
          have hgt : Γ.specialCycleLength (Γ.σ f) < Γ.specialCycleLength f - 1 + m' := by
            rw [Γ.specialCycleLength_σ]; omega
          rw [ite_eq_left rfl, dite_eq_right (by omega), ite_eq_right (by omega)]
        · exact ite_eq_right hfh
      have hrhs : (if Γ.σ h = (Γ.σ ^ m') f then
          if hsum : m' + (Γ.specialCycleLength h - 1) < Γ.specialCycleLength f then
            (BasisIndex.properOrbit f (m' + (Γ.specialCycleLength h - 1))
              (by omega) hsum).toAlgebra k
          else if m' + (Γ.specialCycleLength h - 1) = Γ.specialCycleLength f then
            Γ.polygonSpecialCycle k (Γ.polygonOf f)
          else 0
        else 0) = 0 := by
        by_cases hmatch : Γ.σ h = (Γ.σ ^ m') f
        · have hlen_eq : Γ.specialCycleLength f = Γ.specialCycleLength h := by
            have hs : Γ.s (Γ.σ h) = Γ.s ((Γ.σ ^ m') f) := congrArg Γ.s hmatch
            rw [Γ.s_σ, Γ.s_σ_pow] at hs
            rw [Γ.specialCycleLength_apply, Γ.specialCycleLength_apply, hs]
          rw [ite_eq_left hmatch, dite_eq_right (by omega), ite_eq_right (by omega)]
        · exact ite_eq_right hmatch
      rw [hlhs, hrhs]

/-- Over any commutative ring $k$, every element `Γ.centerBasisVal k c` belongs to the center
`Subalgebra.center k (Γ.BrauerAlgebra k)`. -/
theorem centerBasisElem_mem_center (c : Γ.CenterBasisIndex) :
    Γ.centerBasisVal k c ∈ Subalgebra.center k (Γ.BrauerAlgebra k) := by
  rw [Γ.mem_center_brauerAlgebra_iff k]
  intro b
  cases c with
  | unit => simp
  | specialCycle U => exact specialCycle_comm_toAlgebra Γ k U b
  | vertexPower w r =>
    cases b with
    | idem U =>
      rw [BasisIndex.toAlgebra_idem]
      exact vertexPowerVal_comm_idem Γ k w r U
    | properOrbit f m' hm'_pos hm'_lt =>
      exact vertexPowerVal_comm_properOrbit Γ k w r f m' hm'_pos hm'_lt
    | specialCycle U =>
      rw [BasisIndex.toAlgebra_specialCycle]
      have hcomm : ∀ x : Γ.BasisIndex,
          Γ.polygonSpecialCycle k U * x.toAlgebra k = x.toAlgebra k * Γ.polygonSpecialCycle k U :=
        fun x ↦ (specialCycle_comm_toAlgebra Γ k U x).symm
      classical
      cases nonempty_fintype H
      rw [centerBasisVal_vertexPower, Γ.vertexPowerVal_eq_sum_vertexFinset k w r,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun h _ ↦ hcomm _
  | loopDual h hloop hnot => exact loopDualVal_comm_toAlgebra Γ k h hloop b

/-- Bundled central element in `Subalgebra.center k (Γ.BrauerAlgebra k)` attached to
$c \in \mathcal{I}_Z(\Gamma)$. -/
@[expose] noncomputable def centerBasisElem (c : Γ.CenterBasisIndex) :
    Subalgebra.center k (Γ.BrauerAlgebra k) :=
  ⟨Γ.centerBasisVal k c, Γ.centerBasisElem_mem_center k c⟩

/-- Coercing `BrauerConfiguration.centerBasisElem` to `Γ.BrauerAlgebra k` recovers
`BrauerConfiguration.centerBasisVal`. -/
@[simp, grind =]
lemma coe_centerBasisElem (c : Γ.CenterBasisIndex) :
    (Γ.centerBasisElem k c : Γ.BrauerAlgebra k) = Γ.centerBasisVal k c :=
  rfl

end CenterBasisElements

section LinearIndependence

variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsReduced]

omit [Γ.IsReduced] in
lemma vertexPower_ne_loopDual_length {w : Γ.Vertex} (r : Fin (Γ.m w - 1)) {h : H}
    (hs : Γ.s h = w) (hnot : ¬ Γ.IsValencyOneHighMult w) :
    (r.1 + 1) * Γ.valency w ≠ Γ.specialCycleLength h - 1 := by
  intro heq
  rw [Γ.specialCycleLength_apply, hs] at heq
  have hr : r.1 + 1 < Γ.m w := by have := r.isLt; omega
  have hv_pos : 0 < Γ.valency w := Γ.valency_pos w
  have hm_gt : 1 < Γ.m w := by omega
  have h1 : (Γ.m w - (r.1 + 1)) * Γ.valency w = 1 := by
    have hmul : Γ.m w * Γ.valency w =
        (r.1 + 1) * Γ.valency w + (Γ.m w - (r.1 + 1)) * Γ.valency w := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hr.le]
    have hmv_pos : 0 < Γ.m w * Γ.valency w := Nat.mul_pos (by omega) hv_pos
    omega
  have hv1 : Γ.valency w = 1 := (mul_eq_one.mp h1).2
  exact hnot ⟨hv1, hm_gt⟩

lemma coordLinear_idem_one (U : Γ.Polygon) :
    Γ.coordLinear k (.idem U) 1 = 1 := by
  classical
  cases nonempty_fintype H
  rw [← Γ.sum_vertexIdem k, map_sum, Finset.sum_eq_single U]
  · rw [← BasisIndex.toAlgebra_idem, Γ.coordLinear_toAlgebra_self k]
  · intro V _ hVU
    rw [← BasisIndex.toAlgebra_idem]
    exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ hVU (BasisIndex.idem.inj he).symm
  · intro habs; exact absurd (Finset.mem_univ U) habs

lemma coordLinear_properOrbit_one (h : H) (m : ℕ) (hm₁ : 0 < m)
    (hm₂ : m < Γ.specialCycleLength h) :
    Γ.coordLinear k (.properOrbit h m hm₁ hm₂) 1 = 0 := by
  classical
  cases nonempty_fintype H
  rw [← Γ.sum_vertexIdem k, map_sum]
  refine Finset.sum_eq_zero fun V _ ↦ ?_
  rw [← BasisIndex.toAlgebra_idem]
  exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he

lemma coordLinear_specialCycle_one (U : Γ.Polygon) :
    Γ.coordLinear k (.specialCycle U) 1 = 0 := by
  classical
  cases nonempty_fintype H
  rw [← Γ.sum_vertexIdem k, map_sum]
  refine Finset.sum_eq_zero fun V _ ↦ ?_
  rw [← BasisIndex.toAlgebra_idem]
  exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he

lemma coordLinear_vertexPowerVal_idem (w : Γ.Vertex) (r : Fin (Γ.m w - 1))
    (U : Γ.Polygon) :
    Γ.coordLinear k (.idem U) (Γ.vertexPowerVal k w r) = 0 := by
  classical
  cases nonempty_fintype H
  rw [Γ.vertexPowerVal_eq_sum_vertexFinset k w r, map_sum]
  exact Finset.sum_eq_zero fun h _ ↦ Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he

lemma coordLinear_vertexPowerVal_specialCycle (w : Γ.Vertex) (r : Fin (Γ.m w - 1))
    (U : Γ.Polygon) :
    Γ.coordLinear k (.specialCycle U) (Γ.vertexPowerVal k w r) = 0 := by
  classical
  cases nonempty_fintype H
  rw [Γ.vertexPowerVal_eq_sum_vertexFinset k w r, map_sum]
  exact Finset.sum_eq_zero fun h _ ↦ Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he

lemma coordLinear_vertexPowerVal_properOrbit_self (w : Γ.Vertex) (r : Fin (Γ.m w - 1))
    {h₀ : H} (hs₀ : Γ.s h₀ = w) :
    Γ.coordLinear k (.properOrbit h₀ ((r.1 + 1) * Γ.valency w)
      (vertexPower_pos Γ w r) (vertexPower_lt Γ w r hs₀)) (Γ.vertexPowerVal k w r) = 1 := by
  classical
  cases nonempty_fintype H
  have hmem : h₀ ∈ Γ.vertexFinset w := (Γ.mem_vertexFinset_iff).mpr hs₀
  rw [Γ.vertexPowerVal_eq_sum_vertexFinset k w r, map_sum,
    Finset.sum_eq_single ⟨h₀, hmem⟩]
  · exact Γ.coordLinear_toAlgebra_self k _
  · intro h _ hne
    refine Γ.coordLinear_toAlgebra_of_ne k fun he ↦ hne (Subtype.ext ?_)
    cases he; rfl
  · intro habs; exact absurd (Finset.mem_attach _ ⟨h₀, hmem⟩) habs

lemma coordLinear_vertexPowerVal_properOrbit_of_ne (w : Γ.Vertex) (r : Fin (Γ.m w - 1))
    {h₀ : H} {m₀ : ℕ} (hm₀_pos : 0 < m₀) (hm₀_lt : m₀ < Γ.specialCycleLength h₀)
    (hne : ¬ (Γ.s h₀ = w ∧ m₀ = (r.1 + 1) * Γ.valency w)) :
    Γ.coordLinear k (.properOrbit h₀ m₀ hm₀_pos hm₀_lt) (Γ.vertexPowerVal k w r) = 0 := by
  classical
  cases nonempty_fintype H
  rw [Γ.vertexPowerVal_eq_sum_vertexFinset k w r, map_sum]
  refine Finset.sum_eq_zero fun h _ ↦ Γ.coordLinear_toAlgebra_of_ne k fun he ↦ hne ?_
  cases he
  exact ⟨(Γ.mem_vertexFinset_iff).mp h.2, rfl⟩

/-- Representative basis functional $\psi(c) \in \mathcal{B}_\Gamma$ isolating each central basis
index $c \in \mathcal{I}_Z(\Gamma)$ against all other indices. -/
@[expose] noncomputable def isolatingBasisIndex : Γ.CenterBasisIndex → Γ.BasisIndex
  | .unit => .idem (Γ.polygonOf Γ.nonempty.some)
  | .specialCycle U => .specialCycle U
  | .vertexPower w r =>
    .properOrbit (Γ.s_surjective w).choose ((r.1 + 1) * Γ.valency w)
      (vertexPower_pos Γ w r) (vertexPower_lt Γ w r (Γ.s_surjective w).choose_spec)
  | .loopDual h hloop _ =>
    .properOrbit (Γ.σ h) (Γ.specialCycleLength h - 1) (loopDual_pos Γ hloop) (loopDual_lt Γ h)

omit [Γ.IsReduced] in
/-- Definitional unfolding of `BrauerConfiguration.isolatingBasisIndex` at `unit`. -/
@[simp, grind =]
lemma isolatingBasisIndex_unit :
    Γ.isolatingBasisIndex .unit = .idem (Γ.polygonOf Γ.nonempty.some) := rfl

omit [Γ.IsReduced] in
/-- Definitional unfolding of `BrauerConfiguration.isolatingBasisIndex` at `specialCycle`. -/
@[simp, grind =]
lemma isolatingBasisIndex_specialCycle (U : Γ.Polygon) :
    Γ.isolatingBasisIndex (.specialCycle U) = .specialCycle U := rfl

omit [Γ.IsReduced] in
/-- Definitional unfolding of `BrauerConfiguration.isolatingBasisIndex` at `vertexPower`. -/
@[simp, grind =]
lemma isolatingBasisIndex_vertexPower (w : Γ.Vertex) (r : Fin (Γ.m w - 1)) :
    Γ.isolatingBasisIndex (.vertexPower w r) =
      .properOrbit (Γ.s_surjective w).choose ((r.1 + 1) * Γ.valency w)
        (vertexPower_pos Γ w r) (vertexPower_lt Γ w r (Γ.s_surjective w).choose_spec) := rfl

omit [Γ.IsReduced] in
/-- Definitional unfolding of `BrauerConfiguration.isolatingBasisIndex` at `loopDual`. -/
@[simp, grind =]
lemma isolatingBasisIndex_loopDual (h : H) (hloop : Γ.IsLoopAngle h)
    (hnot : ¬ Γ.IsValencyOneHighMult (Γ.s h)) :
    Γ.isolatingBasisIndex (.loopDual h hloop hnot) =
      .properOrbit (Γ.σ h) (Γ.specialCycleLength h - 1)
        (loopDual_pos Γ hloop) (loopDual_lt Γ h) := rfl

/-- Evaluating `coordLinear` at `isolatingBasisIndex Γ c` on `centerBasisVal k c` returns `1`.
-/
lemma coordLinear_isolating_self (c : Γ.CenterBasisIndex) :
    Γ.coordLinear k (isolatingBasisIndex Γ c) (Γ.centerBasisVal k c) = 1 := by
  cases c with
  | unit => exact coordLinear_idem_one k Γ _
  | specialCycle U => exact Γ.coordLinear_toAlgebra_self k (.specialCycle U)
  | vertexPower w r =>
    exact coordLinear_vertexPowerVal_properOrbit_self k Γ w r (Γ.s_surjective w).choose_spec
  | loopDual h hloop hnot => exact Γ.coordLinear_toAlgebra_self k _

/-- Evaluating `coordLinear` at `isolatingBasisIndex Γ c` on `centerBasisVal k c'` vanishes
for `c ≠ c'`. -/
lemma coordLinear_isolating_of_ne {c c' : Γ.CenterBasisIndex} (hne : c ≠ c') :
    Γ.coordLinear k (isolatingBasisIndex Γ c) (Γ.centerBasisVal k c') = 0 := by
  cases c with
  | unit =>
    dsimp only [isolatingBasisIndex]
    cases c' with
    | unit => exact absurd rfl hne
    | specialCycle V =>
      rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle]
      exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he
    | vertexPower w r => exact coordLinear_vertexPowerVal_idem k Γ w r _
    | loopDual h hloop hnot =>
      rw [centerBasisVal_loopDual, loopDualVal_def]
      exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he
  | specialCycle U =>
    dsimp only [isolatingBasisIndex]
    cases c' with
    | unit => exact coordLinear_specialCycle_one k Γ U
    | specialCycle V =>
      rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle]
      exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦
        hne (congrArg CenterBasisIndex.specialCycle (BasisIndex.specialCycle.inj he))
    | vertexPower w r => exact coordLinear_vertexPowerVal_specialCycle k Γ w r U
    | loopDual h hloop hnot =>
      rw [centerBasisVal_loopDual, loopDualVal_def]
      exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he
  | vertexPower w r =>
    dsimp only [isolatingBasisIndex]
    let h₀ := (Γ.s_surjective w).choose
    have hs₀ : Γ.s h₀ = w := (Γ.s_surjective w).choose_spec
    cases c' with
    | unit => exact coordLinear_properOrbit_one k Γ h₀ _ _ _
    | specialCycle V =>
      rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle]
      exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he
    | vertexPower w' r' =>
      refine coordLinear_vertexPowerVal_properOrbit_of_ne k Γ w' r' _ _ fun ⟨hsw', hlen⟩ ↦ hne ?_
      have hw : w = w' := hs₀.symm.trans hsw'
      subst hw
      have hr : r = r' := by
        apply Fin.ext
        have hv_pos := Γ.valency_pos w
        have := Nat.eq_of_mul_eq_mul_right hv_pos hlen
        omega
      subst hr; rfl
    | loopDual h hloop hnot =>
      rw [centerBasisVal_loopDual, loopDualVal_def]
      refine Γ.coordLinear_toAlgebra_of_ne k fun he ↦ ?_
      have hh : h₀ = Γ.σ h := BasisIndex.properOrbit.inj he |>.1
      have hm : (r.1 + 1) * Γ.valency w = Γ.specialCycleLength h - 1 :=
        (BasisIndex.properOrbit.inj he).2
      have hsh : Γ.s h = w := by rw [← Γ.s_σ h, ← hh, hs₀]
      exact vertexPower_ne_loopDual_length Γ r hsh (hsh ▸ hnot) hm
  | loopDual h hloop hnot =>
    dsimp only [isolatingBasisIndex]
    cases c' with
    | unit => exact coordLinear_properOrbit_one k Γ (Γ.σ h) _ _ _
    | specialCycle V =>
      rw [centerBasisVal_specialCycle, ← BasisIndex.toAlgebra_specialCycle]
      exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ by cases he
    | vertexPower w' r' =>
      refine coordLinear_vertexPowerVal_properOrbit_of_ne k Γ w' r' _ _ fun ⟨hsw', hlen⟩ ↦ ?_
      have hsh : Γ.s h = w' := by rwa [Γ.s_σ] at hsw'
      exact vertexPower_ne_loopDual_length Γ r' hsh (hsh ▸ hnot) hlen.symm
    | loopDual h' hloop' hnot' =>
      rw [centerBasisVal_loopDual, loopDualVal_def]
      refine Γ.coordLinear_toAlgebra_of_ne k fun he ↦ hne ?_
      have hσ : Γ.σ h = Γ.σ h' := (BasisIndex.properOrbit.inj he).1
      have hh : h = h' := Γ.σ.injective hσ
      subst hh; rfl

/-- Over any commutative ring $k$ and any reduced Brauer configuration $\Gamma$ on a finite angle
type $H$ (without requiring connectedness), `Γ.centerBasisElem k` is $k$-linearly independent in
`Subalgebra.center k (Γ.BrauerAlgebra k)`. -/
theorem linearIndependent_centerBasisElem :
    LinearIndependent k (Γ.centerBasisElem k) := by
  rw [linearIndependent_iff']
  intro s μ hsum c hc
  have hval : ∑ c' ∈ s, μ c' • Γ.centerBasisVal k c' = 0 := by
    have hcoe := congrArg ((Subalgebra.center k (Γ.BrauerAlgebra k)).val) hsum
    simpa only [map_sum, map_smul, map_zero, Subalgebra.coe_val, coe_centerBasisElem] using hcoe
  have happ := congrArg (Γ.coordLinear k (isolatingBasisIndex Γ c)) hval
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at happ
  classical
  rw [Finset.sum_eq_single c] at happ
  · simpa only [coordLinear_isolating_self k Γ c, mul_one] using happ
  · intro c' _ hc'
    rw [coordLinear_isolating_of_ne k Γ (Ne.symm hc'), mul_zero]
  · intro habs; exact absurd hc habs

end LinearIndependence

end BrauerConfiguration

end CenterBasisCore
