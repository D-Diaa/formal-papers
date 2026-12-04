module

public import TauCeti.Topology.Constructions.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic

import TauCeti.Data.Set.Prod

/-!
# Constructions, Uniqueness Criteria, and Transitivity Obstructions for Moore Lifting Functions

This module develops categorical constructions, transport naturality, unique path-lifting
criteria, and an explicit Euclidean non-transitivity counterexample for
`TauCeti.MooreLiftingFunction`: identity, vertical composition, topological base change
(`Function.Pullback` / `ContinuousMap.pullbackFst`), and Cartesian products of Moore lifting
functions; transitivity permanence and factor reflection; compatibility of `fiberAct` and
`transport` along composite lifting functions; `PaperLib.ContinuousMap.HasUniqueMoorePathLift`
with automatic transitivity and criteria for injective, locally injective, and covering maps; and
the Euclidean quadratic-drift counterexample
`PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MooreLiftingFunction.id`, `PaperLib.MooreLiftingFunction.comp`,
  `PaperLib.MooreLiftingFunction.pullback`, `PaperLib.MooreLiftingFunction.prodMap`: identity,
  composite, base-change, and Cartesian-product Moore lifting functions.
- `PaperLib.ContinuousMap.HasUniqueMoorePathLift`: unique Moore path lifting property for a
  continuous map.
- `PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction`: quadratic-drift Moore lifting
  function for `ContinuousMap.fst : C(ℝ × ℝ, ℝ)`.

## Main results

- `PaperLib.MooreLiftingFunction.comp_assoc`, `PaperLib.MooreLiftingFunction.id_comp`,
  `PaperLib.MooreLiftingFunction.comp_id`: strict associativity and unit laws for vertical
  composition.
- `PaperLib.MooreLiftingFunction.isTransitive_id`,
  `PaperLib.MooreLiftingFunction.IsTransitive.comp`,
  `PaperLib.MooreLiftingFunction.IsTransitive.pullback`,
  `PaperLib.MooreLiftingFunction.IsTransitive.prodMap`,
  `PaperLib.MooreLiftingFunction.IsTransitive.of_prodMap_left`,
  `PaperLib.MooreLiftingFunction.IsTransitive.of_prodMap_right`,
  `PaperLib.MooreLiftingFunction.isTransitive_prodMap_iff`: transitivity permanence and factor
  reflection.
- `PaperLib.MooreLiftingFunction.id_fiberAct`, `PaperLib.MooreLiftingFunction.id_transport`,
  `PaperLib.MooreLiftingFunction.apply_comp_fiberAct`,
  `PaperLib.MooreLiftingFunction.apply_comp_transport`: compatibility of `fiberAct` and
  `transport` with identity and composite lifting functions.
- `PaperLib.ContinuousMap.HasUniqueMoorePathLift.subsingleton_mooreLiftingFunction`,
  `PaperLib.MooreLiftingFunction.eq_of_hasUniqueMoorePathLift`,
  `PaperLib.ContinuousMap.HasUniqueMoorePathLift.isTransitive`,
  `PaperLib.ContinuousMap.HasUniqueMoorePathLift.of_injective`,
  `PaperLib.ContinuousMap.hasUniqueMoorePathLift_id`,
  `PaperLib.ContinuousMap.HasUniqueMoorePathLift.comp`,
  `PaperLib.ContinuousMap.HasUniqueMoorePathLift.pullback`,
  `PaperLib.ContinuousMap.HasUniqueMoorePathLift.prodMap`,
  `PaperLib.ContinuousMap.HasUniqueMoorePathLift.of_isSeparatedMap_of_isLocallyInjective`,
  `PaperLib.ContinuousMap.HasUniqueMoorePathLift.of_locally_injective`,
  `PaperLib.IsCoveringMap.hasUniqueMoorePathLift`: uniqueness of lifting functions, automatic
  transitivity, and topological criteria for unique path lifting.
- `PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction_ne_fst`,
  `PaperLib.ContinuousMap.not_hasUniqueMoorePathLift_fst_real`,
  `PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction_fiberAct_mul_ne`,
  `PaperLib.MooreLiftingFunction.not_isTransitive_quadraticDriftLiftingFunction`: Euclidean
  counterexample to unique Moore path lifting and transitivity.

## References

- Witold Hurewicz, *On the concept of fiber space*, Proc. Natl. Acad. Sci. U.S.A. **41** (1955),
  no. 11, 956–961, `doi:10.1073/pnas.41.11.956`.
- Edwin H. Spanier, *Algebraic Topology*, Springer, New York, 1981,
  `doi:10.1007/978-1-4684-9322-1`.
- George W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics **61**,
  Springer, New York, 1978, `doi:10.1007/978-1-4612-6318-0`.

## Tags

Moore path, lifting function, transitive lifting, unique path lifting, covering map
-/

public section

open scoped NNReal Topology

namespace PaperLib

private lemma moorePath_trans_congr {X : Type*} [TopologicalSpace X]
    {γ₁ γ₂ δ₁ δ₂ : TauCeti.MoorePath X} (hγ : γ₁ = γ₂) (hδ : δ₁ = δ₂)
    (h₁ : γ₁.target = δ₁.source) (h₂ : γ₂.target = δ₂.source) :
    γ₁.trans δ₁ h₁ = γ₂.trans δ₂ h₂ := by subst hγ; subst hδ; rfl

private theorem comp_pullbackSnd_eq {B' E B : Type*} [TopologicalSpace B']
    [TopologicalSpace E] [TopologicalSpace B] (f : C(B', B)) (p : C(E, B)) :
    p.comp (ContinuousMap.pullbackSnd ⇑f ⇑p) =
      f.comp (ContinuousMap.pullbackFst ⇑f ⇑p) := by
  ext z; simp only [ContinuousMap.comp_apply, ContinuousMap.coe_pullbackSnd,
    ContinuousMap.coe_pullbackFst]; exact z.2.symm

/-! ### Categorical constructions and transitivity permanence on `MooreLiftingFunction` -/

namespace MooreLiftingFunction

open TauCeti

section Helpers

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- Congruence of `TauCeti.MooreLiftingFunction.lift` across equal starting points and equal base
paths. -/
theorem lift_congr (Φ : MooreLiftingFunction p) {e₁ e₂ : E} {γ₁ γ₂ : MoorePath B}
    (he : e₁ = e₂) (hγ : γ₁ = γ₂) (h₁ : γ₁.source = p e₁) (h₂ : γ₂.source = p e₂) :
    Φ.lift e₁ γ₁ h₁ = Φ.lift e₂ γ₂ h₂ := by subst he; subst hγ; rfl

/-- Two Moore lifting functions are equal when their `lift` operations agree everywhere. -/
theorem ext_lift {Φ Ψ : MooreLiftingFunction p}
    (h : ∀ e γ hγ, Φ.lift e γ hγ = Ψ.lift e γ hγ) : Φ = Ψ :=
  TauCeti.MooreLiftingFunction.ext <| ContinuousMap.ext fun x ↦ by
    rw [← x.mk_point_path, ← TauCeti.MooreLiftingFunction.lift_def,
      ← TauCeti.MooreLiftingFunction.lift_def]
    exact h x.point x.path x.source_path

end Helpers

section IdAndComp

/-- The identity Moore lifting function $\Phi_{\mathrm{id}_B}$ for $\mathrm{id}_B \in C(B, B)$,
sending $(b, \gamma)$ to $\gamma$. -/
def id (B : Type*) [TopologicalSpace B] : MooreLiftingFunction (ContinuousMap.id B) where
  toContinuousMap := ⟨MooreReplacement.path, MooreReplacement.continuous_path⟩
  source_apply' x := x.source_path
  map_apply' x := MoorePath.map_id x.path

/-- Definitional expansion of `PaperLib.MooreLiftingFunction.id B`. -/
theorem id_def (B : Type*) [TopologicalSpace B] :
    MooreLiftingFunction.id B =
      ⟨⟨MooreReplacement.path, MooreReplacement.continuous_path⟩,
        fun x ↦ x.source_path, fun x ↦ MoorePath.map_id x.path⟩ := by rfl

/-- Evaluating `(PaperLib.MooreLiftingFunction.id B).toContinuousMap` on `x` returns
`x.path`. -/
@[simp, grind =] theorem id_toContinuousMap_apply {B : Type*} [TopologicalSpace B]
    (x : MooreReplacement (ContinuousMap.id B)) :
    (MooreLiftingFunction.id B).toContinuousMap x = x.path := by rfl

/-- Lifting a Moore path `γ` along `PaperLib.MooreLiftingFunction.id B` returns `γ`
unchanged. -/
@[simp, grind =] theorem id_lift {B : Type*} [TopologicalSpace B] (b : B) (γ : MoorePath B)
    (h : γ.source = (ContinuousMap.id B) b) : (MooreLiftingFunction.id B).lift b γ h = γ := by
  rw [TauCeti.MooreLiftingFunction.lift_def, id_toContinuousMap_apply, MooreReplacement.path_mk]

/-- The identity Moore lifting function $\Phi_{\mathrm{id}_B}$ is transitive. -/
@[simp] theorem isTransitive_id {B : Type*} [TopologicalSpace B] :
    (MooreLiftingFunction.id B).IsTransitive where
  lift_trans _ _ _ _ _ := by simp

variable {G F E B : Type*} [TopologicalSpace G] [TopologicalSpace F]
  [TopologicalSpace E] [TopologicalSpace B]

/-- Vertical composition $\Psi \diamond \Phi$ of Moore lifting functions $\Psi$ for $q \in C(F, E)$
and $\Phi$ for $p \in C(E, B)$, given by $(\Psi \diamond \Phi)(z, \gamma) := \Psi(z, \Phi(q(z),
\gamma))$. -/
def comp {q : C(F, E)} {p : C(E, B)} (Ψ : MooreLiftingFunction q)
    (Φ : MooreLiftingFunction p) : MooreLiftingFunction (p.comp q) where
  toContinuousMap :=
    ⟨fun x ↦ Ψ.lift x.point (Φ.lift (q x.point) x.path x.source_path)
        (Φ.source_lift (q x.point) x.path x.source_path),
      Ψ.continuous_lift MooreReplacement.continuous_point
        (Φ.continuous_lift (q.continuous.comp MooreReplacement.continuous_point)
          MooreReplacement.continuous_path fun x ↦ x.source_path)
        fun x ↦ Φ.source_lift (q x.point) x.path x.source_path⟩
  source_apply' x := Ψ.source_lift _ _ _
  map_apply' x := by
    dsimp only [ContinuousMap.coe_mk]; rw [← MoorePath.map_map, Ψ.map_lift, Φ.map_lift]

/-- Definitional formula for the underlying continuous map of
`PaperLib.MooreLiftingFunction.comp Ψ Φ`. -/
theorem comp_def {q : C(F, E)} {p : C(E, B)} (Ψ : MooreLiftingFunction q)
    (Φ : MooreLiftingFunction p) :
    (comp Ψ Φ).toContinuousMap =
      ⟨fun x ↦ Ψ.lift x.point (Φ.lift (q x.point) x.path x.source_path)
          (Φ.source_lift (q x.point) x.path x.source_path),
        Ψ.continuous_lift MooreReplacement.continuous_point
          (Φ.continuous_lift (q.continuous.comp MooreReplacement.continuous_point)
            MooreReplacement.continuous_path fun x ↦ x.source_path)
          fun x ↦ Φ.source_lift (q x.point) x.path x.source_path⟩ := by rfl

/-- Lifting `γ` from `z` along `PaperLib.MooreLiftingFunction.comp Ψ Φ` lifts `γ` from `q z` via
`Φ` and then from `z` via `Ψ`. -/
@[simp, grind =] theorem comp_lift {q : C(F, E)} {p : C(E, B)} (Ψ : MooreLiftingFunction q)
    (Φ : MooreLiftingFunction p) (z : F) (γ : MoorePath B) (h : γ.source = (p.comp q) z) :
    (comp Ψ Φ).lift z γ h = Ψ.lift z (Φ.lift (q z) γ h) (Φ.source_lift (q z) γ h) := by
  rw [TauCeti.MooreLiftingFunction.lift_def, comp_def]; simp

/-- Composition of Moore lifting functions is strictly associative. -/
theorem comp_assoc {r : C(G, F)} {q : C(F, E)} {p : C(E, B)} (Θ : MooreLiftingFunction r)
    (Ψ : MooreLiftingFunction q) (Φ : MooreLiftingFunction p) :
    comp (comp Θ Ψ) Φ = comp Θ (comp Ψ Φ) := ext_lift fun _ _ _ ↦ by simp

/-- Left identity law $\Phi_{\mathrm{id}_E} \diamond \Phi = \Phi$ for Moore lifting functions. -/
@[simp, grind =] theorem id_comp {p : C(E, B)} (Φ : MooreLiftingFunction p) :
    comp (MooreLiftingFunction.id E) Φ = Φ :=
  ext_lift fun _ _ _ ↦ by simp only [comp_lift, id_lift]; exact lift_congr Φ rfl rfl _ _

/-- Right identity law $\Psi \diamond \Phi_{\mathrm{id}_E} = \Psi$ for Moore lifting functions. -/
@[simp, grind =] theorem comp_id {q : C(F, E)} (Ψ : MooreLiftingFunction q) :
    comp Ψ (MooreLiftingFunction.id E) = Ψ :=
  ext_lift fun _ _ _ ↦ by simp only [comp_lift, id_lift]; exact lift_congr Ψ rfl rfl _ _

/-- If $\Psi$ and $\Phi$ are transitive Moore lifting functions, then $\Psi \diamond \Phi$ is
transitive. -/
theorem IsTransitive.comp {q : C(F, E)} {p : C(E, B)} {Ψ : MooreLiftingFunction q}
    {Φ : MooreLiftingFunction p} (hΨ : Ψ.IsTransitive) (hΦ : Φ.IsTransitive) :
    (MooreLiftingFunction.comp Ψ Φ).IsTransitive where
  lift_trans z γ δ hγ h := by
    simp only [comp_lift]
    rw [lift_congr Ψ rfl (hΦ.lift_trans (q z) γ δ hγ h) _ (by simp), hΨ.lift_trans]
    exact moorePath_trans_congr rfl
      (lift_congr Ψ rfl (lift_congr Φ (by simp) rfl _ _) _ _) _ _

end IdAndComp

section Pullback

variable {B' E B : Type*} [TopologicalSpace B'] [TopologicalSpace E] [TopologicalSpace B]

private theorem pullback_source_map {p : C(E, B)} (f : C(B', B))
    (x : MooreReplacement (ContinuousMap.pullbackFst ⇑f ⇑p)) :
    (x.path.map f).source = p x.point.snd := by
  rw [MoorePath.source_map, x.source_path, ContinuousMap.coe_pullbackFst]
  exact x.point.2

private def pullbackPath {p : C(E, B)} (Φ : MooreLiftingFunction p) (f : C(B', B))
    (x : MooreReplacement (ContinuousMap.pullbackFst ⇑f ⇑p)) :
    MoorePath (Function.Pullback ⇑f ⇑p) where
  toFun t :=
    ⟨(x.path t, Φ.lift x.point.snd (x.path.map f) (pullback_source_map f x) t),
      by rw [Φ.apply_lift, MoorePath.map_apply]⟩
  continuous_toFun :=
    (x.path.continuous.prodMk
      (Φ.lift x.point.snd (x.path.map f) (pullback_source_map f x)).continuous).subtype_mk
      fun _ ↦ by rw [Φ.apply_lift, MoorePath.map_apply]
  length := x.path.length
  apply_of_length_le' t ht := by
    let hsrc := pullback_source_map f x
    have ht' : (Φ.lift x.point.snd (x.path.map f) hsrc).length ≤ t := by simpa using ht
    exact Subtype.ext <| Prod.ext ((x.path.apply_of_length_le ht).trans x.path.target_def)
      <| ((Φ.lift x.point.snd (x.path.map f) hsrc).apply_of_length_le ht').trans
        (by rw [MoorePath.target_def, Φ.length_lift, MoorePath.length_map])

private theorem continuous_pullbackPath {p : C(E, B)} (Φ : MooreLiftingFunction p) (f : C(B', B)) :
    Continuous (pullbackPath Φ f) :=
  MoorePath.continuous_iff.2
    ⟨(MoorePath.continuous_length.comp MooreReplacement.continuous_path :
        Continuous fun x : MooreReplacement (ContinuousMap.pullbackFst ⇑f ⇑p) ↦ x.path.length),
      (((MooreReplacement.continuous_path.comp continuous_fst).moorePath_eval
        continuous_snd).prodMk
        ((Φ.continuous_lift
          (Function.Pullback.continuous_snd.comp
            (MooreReplacement.continuous_point.comp continuous_fst))
          ((MoorePath.continuous_map f).comp
            (MooreReplacement.continuous_path.comp continuous_fst))
          fun y ↦ pullback_source_map f y.1).moorePath_eval
          continuous_snd)).subtype_mk fun y ↦ by
        dsimp only [Function.comp_apply]; rw [Φ.apply_lift, MoorePath.map_apply]⟩

/-- Base change (pullback) $f^*\Phi$ of a Moore lifting function $\Phi$ for $p \in C(E, B)$ along
$f \in C(B', B)$, yielding a Moore lifting function for `ContinuousMap.pullbackFst ⇑f ⇑p`
sending $((b', e), \gamma')$ to $t \mapsto (\gamma'(t), \Phi(e, f \circ \gamma')(t))$. -/
def pullback {p : C(E, B)} (Φ : MooreLiftingFunction p) (f : C(B', B)) :
    MooreLiftingFunction (ContinuousMap.pullbackFst ⇑f ⇑p) where
  toContinuousMap := ⟨pullbackPath Φ f, continuous_pullbackPath Φ f⟩
  source_apply' x := by
    rw [MoorePath.source_def]
    exact Function.Pullback.ext
      ((MoorePath.source_def _).symm.trans (by simp))
      ((MoorePath.source_def _).symm.trans (Φ.source_lift _ _ _))
  map_apply' x := MoorePath.ext (MoorePath.length_map _ _) fun t ↦ by
    rw [MoorePath.map_apply, ContinuousMap.coe_pullbackFst]; rfl

/-- Pointwise coordinate formula for
`(PaperLib.MooreLiftingFunction.pullback Φ f).toContinuousMap x t`. -/
theorem pullback_def {p : C(E, B)} (Φ : MooreLiftingFunction p) (f : C(B', B))
    (x : MooreReplacement (ContinuousMap.pullbackFst ⇑f ⇑p)) (t : ℝ≥0) :
    ((pullback Φ f).toContinuousMap x t : B' × E) =
      (x.path t, Φ.lift x.point.snd (x.path.map f)
        (by rw [MoorePath.source_map, x.source_path, ContinuousMap.coe_pullbackFst]
            exact x.point.2) t) := by
  rfl

/-- Evaluating `(PaperLib.MooreLiftingFunction.pullback Φ f).lift z γ' h` at `t` pairs `γ' t`
with the `Φ`-lift of `γ'.map f`. -/
@[simp, grind =] theorem coe_pullback_lift_apply {p : C(E, B)} (Φ : MooreLiftingFunction p)
    (f : C(B', B)) (z : Function.Pullback ⇑f ⇑p) (γ' : MoorePath B')
    (h : γ'.source = ContinuousMap.pullbackFst ⇑f ⇑p z) (t : ℝ≥0) :
    ((pullback Φ f).lift z γ' h t : B' × E) =
      (γ' t, Φ.lift z.snd (γ'.map f)
        (by rw [MoorePath.source_map, h, ContinuousMap.coe_pullbackFst]; exact z.2) t) := by
  rw [TauCeti.MooreLiftingFunction.lift_def, pullback_def]; simp

/-- Projecting a lifted path under `PaperLib.MooreLiftingFunction.pullback Φ f` via `pullbackSnd`
recovers the `Φ`-lift of `γ'.map f`. -/
@[simp, grind =] theorem map_pullbackSnd_pullback_lift {p : C(E, B)} (Φ : MooreLiftingFunction p)
    (f : C(B', B)) (z : Function.Pullback ⇑f ⇑p) (γ' : MoorePath B')
    (h : γ'.source = ContinuousMap.pullbackFst ⇑f ⇑p z) :
    ((pullback Φ f).lift z γ' h).map (ContinuousMap.pullbackSnd ⇑f ⇑p) =
      Φ.lift z.snd (γ'.map f)
        (by rw [MoorePath.source_map, h, ContinuousMap.coe_pullbackFst]; exact z.2) :=
  MoorePath.ext (by simp) fun t ↦ by
    rw [MoorePath.map_apply, ContinuousMap.coe_pullbackSnd]
    exact congrArg Prod.snd (coe_pullback_lift_apply Φ f z γ' h t)

/-- Base change preserves transitivity: if $\Phi$ is transitive, then $f^*\Phi$ is transitive. -/
theorem IsTransitive.pullback {p : C(E, B)} {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    (f : C(B', B)) : (MooreLiftingFunction.pullback Φ f).IsTransitive where
  lift_trans z γ' δ' hγ' h := by
    refine MoorePath.ext (by simp) fun t ↦ Subtype.ext ?_
    have hz : (γ'.map f).source = p z.snd := by
      rw [MoorePath.source_map, hγ', ContinuousMap.coe_pullbackFst]; exact z.2
    have hmap :
        Φ.lift z.snd ((γ'.trans δ' h).map f)
            (by rw [MoorePath.source_map, MoorePath.source_trans, hγ',
                  ContinuousMap.coe_pullbackFst]
                exact z.2) =
          (Φ.lift z.snd (γ'.map f) hz).trans
            (Φ.lift (Φ.lift z.snd (γ'.map f) hz).target (δ'.map f) (by simp [h]))
            (Φ.source_lift ..).symm := by
      rw [lift_congr Φ rfl (MoorePath.map_trans f γ' δ' h) _ (by simp [hz])]
      exact hΦ.lift_trans z.snd (γ'.map f) (δ'.map f) hz (by simp [h])
    have htgt : (((MooreLiftingFunction.pullback Φ f).lift z γ' hγ').target).snd =
        (Φ.lift z.snd (γ'.map f) hz).target := by
      rw [MoorePath.target_def, MoorePath.target_def, TauCeti.MooreLiftingFunction.length_lift,
        Φ.length_lift, MoorePath.length_map]
      exact congrArg Prod.snd (coe_pullback_lift_apply Φ f z γ' hγ' γ'.length)
    rw [coe_pullback_lift_apply, hmap, MoorePath.trans_apply, MoorePath.trans_apply,
      MoorePath.trans_apply]
    simp only [TauCeti.MooreLiftingFunction.length_lift, MoorePath.length_map]
    split_ifs
    · simp
    · simp only [coe_pullback_lift_apply]
      exact Prod.ext rfl <| congrArg (fun η : MoorePath E ↦ η (t - γ'.length))
        (lift_congr Φ htgt.symm rfl _ _)

end Pullback

section ProdMap

variable {E₁ B₁ E₂ B₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace B₁]
  [TopologicalSpace E₂] [TopologicalSpace B₂]

/-- Cartesian product $\Phi_1 \times \Phi_2$ of Moore lifting functions $\Phi_1$ for
$p_1 \in C(E_1, B_1)$ and $\Phi_2$ for $p_2 \in C(E_2, B_2)$, lifting $((e_1, e_2), \gamma)$ along
$p_1 \times p_2$ to $t \mapsto (\Phi_1(e_1, \pi_1 \circ \gamma)(t), \Phi_2(e_2, \pi_2 \circ
\gamma)(t))$ of duration $\ell(\gamma)$. -/
def prodMap {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)} (Φ₁ : MooreLiftingFunction p₁)
    (Φ₂ : MooreLiftingFunction p₂) : MooreLiftingFunction (p₁.prodMap p₂) where
  toContinuousMap :=
    { toFun x :=
        { toFun t :=
            (Φ₁.lift x.point.1 (x.path.map ContinuousMap.fst) (by simp) t,
              Φ₂.lift x.point.2 (x.path.map ContinuousMap.snd) (by simp) t)
          continuous_toFun :=
            (Φ₁.lift x.point.1 (x.path.map ContinuousMap.fst) (by simp)).continuous.prodMk
              (Φ₂.lift x.point.2 (x.path.map ContinuousMap.snd) (by simp)).continuous
          length := x.path.length
          apply_of_length_le' t ht := by
            let hs₁ : (x.path.map ContinuousMap.fst).source = p₁ x.point.1 := by simp
            let hs₂ : (x.path.map ContinuousMap.snd).source = p₂ x.point.2 := by simp
            have ht₁ : (Φ₁.lift x.point.1 (x.path.map ContinuousMap.fst) hs₁).length ≤ t := by
              simpa using ht
            have ht₂ : (Φ₂.lift x.point.2 (x.path.map ContinuousMap.snd) hs₂).length ≤ t := by
              simpa using ht
            exact Prod.ext
              (((Φ₁.lift x.point.1 (x.path.map ContinuousMap.fst) hs₁).apply_of_length_le ht₁).trans
                (by rw [MoorePath.target_def, Φ₁.length_lift, MoorePath.length_map]))
              (((Φ₂.lift x.point.2 (x.path.map ContinuousMap.snd) hs₂).apply_of_length_le ht₂).trans
                (by rw [MoorePath.target_def, Φ₂.length_lift, MoorePath.length_map])) }
      continuous_toFun := MoorePath.continuous_iff.2
        ⟨(MoorePath.continuous_length.comp MooreReplacement.continuous_path :
            Continuous fun x : MooreReplacement (p₁.prodMap p₂) ↦ x.path.length),
          ((Φ₁.continuous_lift
              (continuous_fst.comp (MooreReplacement.continuous_point.comp continuous_fst))
              ((MoorePath.continuous_map ContinuousMap.fst).comp
                (MooreReplacement.continuous_path.comp continuous_fst))
              fun _ ↦ by simp).moorePath_eval continuous_snd).prodMk
          ((Φ₂.continuous_lift
              (continuous_snd.comp (MooreReplacement.continuous_point.comp continuous_fst))
              ((MoorePath.continuous_map ContinuousMap.snd).comp
                (MooreReplacement.continuous_path.comp continuous_fst))
              fun _ ↦ by simp).moorePath_eval continuous_snd)⟩ }
  source_apply' x := by
    rw [MoorePath.source_def]
    exact Prod.ext ((MoorePath.source_def _).symm.trans (Φ₁.source_lift _ _ _))
      ((MoorePath.source_def _).symm.trans (Φ₂.source_lift _ _ _))
  map_apply' x := MoorePath.ext (MoorePath.length_map _ _) fun t ↦ by
    rw [MoorePath.map_apply]; dsimp only [ContinuousMap.coe_mk]
    rw [ContinuousMap.prodMap_apply, Prod.map_apply, Φ₁.apply_lift, Φ₂.apply_lift,
      MoorePath.map_apply, MoorePath.map_apply]
    exact Prod.mk.eta

/-- Pointwise coordinate formula for
`(PaperLib.MooreLiftingFunction.prodMap Φ₁ Φ₂).toContinuousMap x t`. -/
theorem prodMap_def {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)} (Φ₁ : MooreLiftingFunction p₁)
    (Φ₂ : MooreLiftingFunction p₂) (x : MooreReplacement (p₁.prodMap p₂)) (t : ℝ≥0) :
    (prodMap Φ₁ Φ₂).toContinuousMap x t =
      (Φ₁.lift x.point.1 (x.path.map ContinuousMap.fst) (by simp) t,
        Φ₂.lift x.point.2 (x.path.map ContinuousMap.snd) (by simp) t) := by rfl

/-- Evaluating `(PaperLib.MooreLiftingFunction.prodMap Φ₁ Φ₂).lift e γ h` at `t` pairs the
componentwise lifts under `Φ₁` and `Φ₂`. -/
@[simp, grind =] theorem prodMap_lift_apply {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)}
    (Φ₁ : MooreLiftingFunction p₁) (Φ₂ : MooreLiftingFunction p₂) (e : E₁ × E₂)
    (γ : MoorePath (B₁ × B₂)) (h : γ.source = (p₁.prodMap p₂) e) (t : ℝ≥0) :
    (prodMap Φ₁ Φ₂).lift e γ h t =
      (Φ₁.lift e.1 (γ.map ContinuousMap.fst) (by simpa using congrArg Prod.fst h) t,
        Φ₂.lift e.2 (γ.map ContinuousMap.snd) (by simpa using congrArg Prod.snd h) t) := by
  rw [TauCeti.MooreLiftingFunction.lift_def, prodMap_def]; simp

/-- Projecting a lift under `PaperLib.MooreLiftingFunction.prodMap Φ₁ Φ₂` to the first factor
recovers the `Φ₁`-lift of `γ.map ContinuousMap.fst`. -/
@[simp, grind =] theorem map_fst_prodMap_lift {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)}
    (Φ₁ : MooreLiftingFunction p₁) (Φ₂ : MooreLiftingFunction p₂) (e : E₁ × E₂)
    (γ : MoorePath (B₁ × B₂)) (h : γ.source = (p₁.prodMap p₂) e) :
    ((prodMap Φ₁ Φ₂).lift e γ h).map ContinuousMap.fst =
      Φ₁.lift e.1 (γ.map ContinuousMap.fst) (by simpa using congrArg Prod.fst h) :=
  MoorePath.ext (by simp) fun _ ↦ by simp

/-- Projecting a lift under `PaperLib.MooreLiftingFunction.prodMap Φ₁ Φ₂` to the second factor
recovers the `Φ₂`-lift of `γ.map ContinuousMap.snd`. -/
@[simp, grind =] theorem map_snd_prodMap_lift {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)}
    (Φ₁ : MooreLiftingFunction p₁) (Φ₂ : MooreLiftingFunction p₂) (e : E₁ × E₂)
    (γ : MoorePath (B₁ × B₂)) (h : γ.source = (p₁.prodMap p₂) e) :
    ((prodMap Φ₁ Φ₂).lift e γ h).map ContinuousMap.snd =
      Φ₂.lift e.2 (γ.map ContinuousMap.snd) (by simpa using congrArg Prod.snd h) :=
  MoorePath.ext (by simp) fun _ ↦ by simp

/-- If both $\Phi_1$ and $\Phi_2$ are transitive, then $\Phi_1 \times \Phi_2$ is transitive. -/
theorem IsTransitive.prodMap {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)} {Φ₁ : MooreLiftingFunction p₁}
    {Φ₂ : MooreLiftingFunction p₂} (h₁ : Φ₁.IsTransitive) (h₂ : Φ₂.IsTransitive) :
    (MooreLiftingFunction.prodMap Φ₁ Φ₂).IsTransitive where
  lift_trans e γ δ hγ h := by
    refine MoorePath.ext (by simp) fun t ↦ ?_
    have he₁ : (γ.map ContinuousMap.fst).source = p₁ e.1 := by simpa using congrArg Prod.fst hγ
    have he₂ : (γ.map ContinuousMap.snd).source = p₂ e.2 := by simpa using congrArg Prod.snd hγ
    have hm₁ : Φ₁.lift e.1 ((γ.trans δ h).map ContinuousMap.fst) (by simp [he₁]) =
        (Φ₁.lift e.1 (γ.map ContinuousMap.fst) he₁).trans
          (Φ₁.lift (Φ₁.lift e.1 (γ.map ContinuousMap.fst) he₁).target
            (δ.map ContinuousMap.fst) (by simp [← h])) (Φ₁.source_lift ..).symm := by
      rw [lift_congr Φ₁ rfl (MoorePath.map_trans ContinuousMap.fst γ δ h) _ (by simp [he₁])]
      exact h₁.lift_trans e.1 (γ.map ContinuousMap.fst) (δ.map ContinuousMap.fst) he₁
        (by simp [← h])
    have hm₂ : Φ₂.lift e.2 ((γ.trans δ h).map ContinuousMap.snd) (by simp [he₂]) =
        (Φ₂.lift e.2 (γ.map ContinuousMap.snd) he₂).trans
          (Φ₂.lift (Φ₂.lift e.2 (γ.map ContinuousMap.snd) he₂).target
            (δ.map ContinuousMap.snd) (by simp [← h])) (Φ₂.source_lift ..).symm := by
      rw [lift_congr Φ₂ rfl (MoorePath.map_trans ContinuousMap.snd γ δ h) _ (by simp [he₂])]
      exact h₂.lift_trans e.2 (γ.map ContinuousMap.snd) (δ.map ContinuousMap.snd) he₂
        (by simp [← h])
    have ht₁ : ((MooreLiftingFunction.prodMap Φ₁ Φ₂).lift e γ hγ).target.1 =
        (Φ₁.lift e.1 (γ.map ContinuousMap.fst) he₁).target := by simp [MoorePath.target_def]
    have ht₂ : ((MooreLiftingFunction.prodMap Φ₁ Φ₂).lift e γ hγ).target.2 =
        (Φ₂.lift e.2 (γ.map ContinuousMap.snd) he₂).target := by simp [MoorePath.target_def]
    rw [prodMap_lift_apply, hm₁, hm₂, MoorePath.trans_apply, MoorePath.trans_apply,
      MoorePath.trans_apply]
    simp only [TauCeti.MooreLiftingFunction.length_lift, MoorePath.length_map]
    split_ifs
    · simp
    · rw [prodMap_lift_apply]
      exact Prod.ext
        (congrArg (fun η : MoorePath E₁ ↦ η (t - γ.length)) (lift_congr Φ₁ ht₁.symm rfl _ _))
        (congrArg (fun η : MoorePath E₂ ↦ η (t - γ.length)) (lift_congr Φ₂ ht₂.symm rfl _ _))

private theorem isTransitive_of_retract {E B E' B' : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B']
    {p : C(E, B)} {p' : C(E', B')} {Φ : MooreLiftingFunction p} {Φ' : MooreLiftingFunction p'}
    (hΦ' : Φ'.IsTransitive) (ιE : E → E') (πE : C(E', E)) (ιB : C(B, B')) (πB : C(B', B))
    (hπEιE : ∀ e, πE (ιE e) = e) (hπBιB : πB.comp ιB = ContinuousMap.id B)
    (hp : ∀ e, p' (ιE e) = ιB (p e))
    (hπE : ∀ e' γ hγ' hγ, (Φ'.lift e' γ hγ').map πE = Φ.lift (πE e') (γ.map πB) hγ) :
    Φ.IsTransitive where
  lift_trans e γ δ hγ h := by
    have hmap (η : MoorePath B) : (η.map ιB).map πB = η := by
      rw [MoorePath.map_map, hπBιB, MoorePath.map_id]
    let Γ := γ.map ιB
    let Δ := δ.map ιB
    have hΓ : Γ.source = p' (ιE e) := by rw [MoorePath.source_map, hγ, hp]
    have hΓΔ : Γ.target = Δ.source := by rw [MoorePath.target_map, MoorePath.source_map, h]
    have hsrc : ((Γ.trans Δ hΓΔ).map πB).source = p (πE (ιE e)) := by
      rw [MoorePath.source_map, MoorePath.source_trans, MoorePath.source_map, hγ, hπEιE]
      exact congrArg (fun f : C(B, B) ↦ f (p e)) hπBιB
    have htr := (hπE (ιE e) (Γ.trans Δ hΓΔ) (by rw [MoorePath.source_trans, hΓ]) hsrc).symm.trans <|
      (congrArg (MoorePath.map πE) (hΦ'.lift_trans (ιE e) Γ Δ hΓ hΓΔ)).trans
        (MoorePath.map_trans πE _ _ _)
    have hL : Φ.lift e (γ.trans δ h) (by rw [MoorePath.source_trans, hγ]) =
        Φ.lift (πE (ιE e)) ((Γ.trans Δ hΓΔ).map πB) hsrc := by
      refine lift_congr Φ (hπEιE e).symm ?_ _ _
      rw [MoorePath.map_trans]
      exact (moorePath_trans_congr (hmap γ) (hmap δ) _ h).symm
    have hfst : (Φ'.lift (ιE e) Γ hΓ).map πE = Φ.lift e γ hγ :=
      (hπE (ιE e) Γ hΓ (by rw [hmap, hπEιE, hγ])).trans
        (lift_congr Φ (hπEιE e) (hmap γ) _ hγ)
    have htgt : πE (Φ'.lift (ιE e) Γ hΓ).target = (Φ.lift e γ hγ).target :=
      (MoorePath.target_map πE _).symm.trans (congrArg MoorePath.target hfst)
    exact (hL.trans htr).trans <| moorePath_trans_congr hfst
      ((hπE _ Δ _ (by rw [hmap, htgt, ← h, Φ.target_lift])).trans
        (lift_congr Φ htgt (hmap δ) _ _)) _ _

/-- Converse left-factor reflection: if $\Phi_1 \times \Phi_2$ is transitive and $E_2$ is nonempty,
then $\Phi_1$ is transitive. -/
theorem IsTransitive.of_prodMap_left {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)}
    {Φ₁ : MooreLiftingFunction p₁} {Φ₂ : MooreLiftingFunction p₂} [Nonempty E₂]
    (h : (MooreLiftingFunction.prodMap Φ₁ Φ₂).IsTransitive) : Φ₁.IsTransitive :=
  let ⟨e₂⟩ := ‹Nonempty E₂›
  isTransitive_of_retract h (·, e₂) ContinuousMap.fst
    ⟨(·, p₂ e₂), by fun_prop⟩ ContinuousMap.fst
    (fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun e γ hγ' _ ↦ map_fst_prodMap_lift Φ₁ Φ₂ e γ hγ')

/-- Converse right-factor reflection: if $\Phi_1 \times \Phi_2$ is transitive and $E_1$ is
nonempty, then $\Phi_2$ is transitive. -/
theorem IsTransitive.of_prodMap_right {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)}
    {Φ₁ : MooreLiftingFunction p₁} {Φ₂ : MooreLiftingFunction p₂} [Nonempty E₁]
    (h : (MooreLiftingFunction.prodMap Φ₁ Φ₂).IsTransitive) : Φ₂.IsTransitive :=
  let ⟨e₁⟩ := ‹Nonempty E₁›
  isTransitive_of_retract h (e₁, ·) ContinuousMap.snd
    ⟨(p₁ e₁, ·), by fun_prop⟩ ContinuousMap.snd
    (fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun e γ hγ' _ ↦ map_snd_prodMap_lift Φ₁ Φ₂ e γ hγ')

/-- When both total spaces $E_1$ and $E_2$ are nonempty, $\Phi_1 \times \Phi_2$ is transitive if
and only if both $\Phi_1$ and $\Phi_2$ are transitive. -/
@[grind =] theorem isTransitive_prodMap_iff {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)}
    {Φ₁ : MooreLiftingFunction p₁} {Φ₂ : MooreLiftingFunction p₂} [Nonempty E₁] [Nonempty E₂] :
    (prodMap Φ₁ Φ₂).IsTransitive ↔ Φ₁.IsTransitive ∧ Φ₂.IsTransitive :=
  ⟨fun h ↦ ⟨IsTransitive.of_prodMap_left h, IsTransitive.of_prodMap_right h⟩,
    fun ⟨h₁, h₂⟩ ↦ IsTransitive.prodMap h₁ h₂⟩

end ProdMap

/-! ### Compatibility of fiber operations and replacement transport -/

section FiberAndTransport

variable {F E B : Type*} [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]

/-- For the identity Moore lifting function on $B$, the fiber endpoint operation fixes the unique
point of $\mathrm{id}_B^{-1}(\{b\})$ under every Moore loop $\omega \in \Omega_b^M(B)$. -/
@[simp, grind =] theorem id_fiberAct (b : B) (f : {x : B // (ContinuousMap.id B) x = b})
    (ω : MooreLoopSpace B b) : (MooreLiftingFunction.id B).fiberAct b f ω = f :=
  Subtype.ext <| by simpa using f.2.symm

/-- Replacement-fiber transport along the identity Moore lifting function is constant at $b$. -/
@[simp, grind =] theorem id_transport (b : B) :
    (MooreLiftingFunction.id B).transport b = ContinuousMap.const _ ⟨b, rfl⟩ :=
  ContinuousMap.ext fun x ↦ Subtype.ext <| by
    change ((MooreLiftingFunction.id B).transport b x : B) = b
    exact (TauCeti.MooreLiftingFunction.coe_transport (MooreLiftingFunction.id B) b x).trans
      (by simp)

/-- Along $\Psi \diamond \Phi$, `fiberAct` projects under $q$ to `Φ.fiberAct`. -/
theorem apply_comp_fiberAct {q : C(F, E)} {p : C(E, B)} (Ψ : MooreLiftingFunction q)
    (Φ : MooreLiftingFunction p) (b : B) (z : {z : F // (p.comp q) z = b})
    (ω : MooreLoopSpace B b) :
    q ((comp Ψ Φ).fiberAct b z ω) = Φ.fiberAct b ⟨q z, z.2⟩ ω := by simp

/-- Along $\Psi \diamond \Phi$, replacement-fiber `transport` over $b$ projects under $q$ to
`Φ.transport b (MooreReplacement.Fiber.map q rfl x)`. -/
theorem apply_comp_transport {q : C(F, E)} {p : C(E, B)} (Ψ : MooreLiftingFunction q)
    (Φ : MooreLiftingFunction p) (b : B) (x : MooreReplacement.Fiber (p.comp q) b) :
    q ((comp Ψ Φ).transport b x) = Φ.transport b (MooreReplacement.Fiber.map q rfl x) := by simp

end FiberAndTransport

end MooreLiftingFunction

/-! ### Unique Moore path lifting and automatic transitivity -/

namespace ContinuousMap

open TauCeti

section UniqueMoorePathLift

variable {F E B B' E₁ B₁ E₂ B₂ : Type*} [TopologicalSpace F] [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace E₁] [TopologicalSpace B₁]
  [TopologicalSpace E₂] [TopologicalSpace B₂]

/-- A continuous map $p \in C(E, B)$ has **unique Moore path lifting** if any two Moore paths
$\Gamma_1, \Gamma_2 \in P^M(E)$ with $\Gamma_1(0) = \Gamma_2(0)$ and
$p \circ \Gamma_1 = p \circ \Gamma_2$ in $P^M(B)$ are equal. -/
def HasUniqueMoorePathLift (p : C(E, B)) : Prop :=
  ∀ ⦃Γ₁ Γ₂ : MoorePath E⦄, Γ₁.source = Γ₂.source → Γ₁.map p = Γ₂.map p → Γ₁ = Γ₂

/-- Characterization of `PaperLib.ContinuousMap.HasUniqueMoorePathLift p` by equality of Moore
paths with matching source and base projection. -/
@[grind =] theorem hasUniqueMoorePathLift_iff {p : C(E, B)} :
    HasUniqueMoorePathLift p ↔
      ∀ ⦃Γ₁ Γ₂ : MoorePath E⦄, Γ₁.source = Γ₂.source → Γ₁.map p = Γ₂.map p → Γ₁ = Γ₂ := Iff.rfl

/-- If $p$ has unique Moore path lifting, then `TauCeti.MooreLiftingFunction p` is a
subsingleton. -/
theorem HasUniqueMoorePathLift.subsingleton_mooreLiftingFunction {p : C(E, B)}
    (hp : HasUniqueMoorePathLift p) : Subsingleton (MooreLiftingFunction p) :=
  ⟨fun _ _ ↦ MooreLiftingFunction.ext_lift fun _ _ _ ↦ hp (by simp) (by simp)⟩

/-- Every Moore lifting function for a map with unique Moore path lifting is transitive. -/
theorem HasUniqueMoorePathLift.isTransitive {p : C(E, B)} (hp : HasUniqueMoorePathLift p)
    (Φ : MooreLiftingFunction p) : Φ.IsTransitive where
  lift_trans _ _ _ _ _ := hp (by simp) <| by
    rw [Φ.map_lift, MoorePath.map_trans]
    exact (moorePath_trans_congr (Φ.map_lift ..) (Φ.map_lift ..) _ _).symm

/-- Every injective continuous map $p \in C(E, B)$ has unique Moore path lifting. -/
theorem HasUniqueMoorePathLift.of_injective {p : C(E, B)} (hp : Function.Injective p) :
    HasUniqueMoorePathLift p := by
  rintro Γ₁ Γ₂ - hmap
  refine MoorePath.ext (by simpa using congrArg MoorePath.length hmap) fun t ↦ hp ?_
  simpa using congrArg (fun γ : MoorePath B ↦ γ t) hmap

/-- The identity map $\mathrm{id}_B \in C(B, B)$ has unique Moore path lifting. -/
theorem hasUniqueMoorePathLift_id : HasUniqueMoorePathLift (ContinuousMap.id B) :=
  HasUniqueMoorePathLift.of_injective Function.injective_id

/-- Unique Moore path lifting is closed under composition of continuous maps. -/
theorem HasUniqueMoorePathLift.comp {q : C(F, E)} {p : C(E, B)}
    (hq : HasUniqueMoorePathLift q) (hp : HasUniqueMoorePathLift p) :
    HasUniqueMoorePathLift (p.comp q) := fun _ _ hsrc hmap ↦
  hq hsrc <| hp (by simp [hsrc]) (by simpa using hmap)

/-- Unique Moore path lifting is preserved by topological base change along any $f \in C(B', B)$. -/
theorem HasUniqueMoorePathLift.pullback {p : C(E, B)} (hp : HasUniqueMoorePathLift p)
    (f : C(B', B)) : HasUniqueMoorePathLift (ContinuousMap.pullbackFst ⇑f ⇑p) := by
  intro Γ₁ Γ₂ hsrc hmap
  have hsnd : Γ₁.map (ContinuousMap.pullbackSnd ⇑f ⇑p) =
      Γ₂.map (ContinuousMap.pullbackSnd ⇑f ⇑p) := hp (by simp [hsrc]) <| by
    rw [MoorePath.map_map, MoorePath.map_map, comp_pullbackSnd_eq f p, ← MoorePath.map_map,
      ← MoorePath.map_map, hmap]
  exact MoorePath.ext (by simpa using congrArg MoorePath.length hmap) fun t ↦
    Function.Pullback.ext (by simpa using congrArg (fun γ : MoorePath B' ↦ γ t) hmap)
      (by simpa using congrArg (fun γ : MoorePath E ↦ γ t) hsnd)

/-- Unique Moore path lifting is preserved under Cartesian products of continuous maps. -/
theorem HasUniqueMoorePathLift.prodMap {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)}
    (hp₁ : HasUniqueMoorePathLift p₁) (hp₂ : HasUniqueMoorePathLift p₂) :
    HasUniqueMoorePathLift (p₁.prodMap p₂) := by
  intro Γ₁ Γ₂ hsrc hmap
  have h₁ : Γ₁.map ContinuousMap.fst = Γ₂.map ContinuousMap.fst := hp₁ (by simp [hsrc]) <| by
    have hf := congrArg (MoorePath.map ContinuousMap.fst) hmap
    rw [MoorePath.map_map, MoorePath.map_map] at hf ⊢; exact hf
  have h₂ : Γ₁.map ContinuousMap.snd = Γ₂.map ContinuousMap.snd := hp₂ (by simp [hsrc]) <| by
    have hs := congrArg (MoorePath.map ContinuousMap.snd) hmap
    rw [MoorePath.map_map, MoorePath.map_map] at hs ⊢; exact hs
  exact MoorePath.ext (by simpa using congrArg MoorePath.length hmap) fun t ↦ Prod.ext
    (by simpa using congrArg (fun γ : MoorePath E₁ ↦ γ t) h₁)
    (by simpa using congrArg (fun γ : MoorePath E₂ ↦ γ t) h₂)

/-- Every continuous map $p \in C(E, B)$ that is both separated (`TauCeti.IsSeparatedMap p`) and
locally injective (`TauCeti.IsLocallyInjective p`) has unique Moore path lifting. -/
theorem HasUniqueMoorePathLift.of_isSeparatedMap_of_isLocallyInjective {p : C(E, B)}
    (hsep : IsSeparatedMap p) (hloc : IsLocallyInjective p) : HasUniqueMoorePathLift p := by
  intro Γ₁ Γ₂ hsrc hmap
  have hcomp : (p : E → B) ∘ Γ₁ = (p : E → B) ∘ Γ₂ :=
    funext fun t ↦ by simpa using congrArg (fun γ : MoorePath B ↦ γ t) hmap
  have hzero : Γ₁ 0 = Γ₂ 0 := (Γ₁.source_def.symm.trans hsrc).trans Γ₂.source_def
  exact MoorePath.ext (by simpa using congrArg MoorePath.length hmap)
    (congrFun (hsep.eq_of_comp_eq hloc Γ₁.continuous Γ₂.continuous hcomp 0 hzero))

/-- If $E$ is Hausdorff (`T2Space E`) and $p \in C(E, B)$ is locally injective, then $p$ has unique
Moore path lifting. -/
theorem HasUniqueMoorePathLift.of_locally_injective [T2Space E] {p : C(E, B)}
    (hloc : ∀ e : E, ∃ U ∈ 𝓝 e, Set.InjOn p U) : HasUniqueMoorePathLift p :=
  HasUniqueMoorePathLift.of_isSeparatedMap_of_isLocallyInjective
    (T2Space.isSeparatedMap p) (isLocallyInjective_iff_nhds.mpr hloc)

end UniqueMoorePathLift

end ContinuousMap

namespace IsCoveringMap

open TauCeti

/-- Every covering map $p \in C(E, B)$ (with no separation assumptions on $E$ or $B$) has unique
Moore path lifting. -/
theorem hasUniqueMoorePathLift {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} (hp : IsCoveringMap p) : ContinuousMap.HasUniqueMoorePathLift p :=
  ContinuousMap.HasUniqueMoorePathLift.of_isSeparatedMap_of_isLocallyInjective
    hp.isSeparatedMap hp.isLocalHomeomorph.isLocallyInjective

end IsCoveringMap

/-! ### Quadratic-drift non-transitive lifting witness over `ℝ × ℝ → ℝ` -/

namespace MooreLiftingFunction

open TauCeti

/-- If $p$ has unique Moore path lifting, any two Moore lifting functions for $p$ are equal. -/
theorem eq_of_hasUniqueMoorePathLift {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} (hp : ContinuousMap.HasUniqueMoorePathLift p)
    (Φ Ψ : MooreLiftingFunction p) : Φ = Ψ :=
  have := hp.subsingleton_mooreLiftingFunction; Subsingleton.elim Φ Ψ

section QuadraticDriftWitness

/-- The quadratic-drift Moore lifting function $\Phi_{\mathrm{quad}}$ for
$\pi_1 \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, sending $((b, y), \gamma)$ to
$t \mapsto (\gamma(t),\, y + \min(t, \ell(\gamma))^2)$ of duration $\ell(\gamma)$. -/
noncomputable def quadraticDriftLiftingFunction :
    MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) where
  toContinuousMap :=
    { toFun x :=
        { toFun t := (x.path t, x.point.2 + (min (t : ℝ) (x.path.length : ℝ)) ^ 2)
          continuous_toFun := by fun_prop
          length := x.path.length
          apply_of_length_le' t ht := by
            refine Prod.ext ((x.path.apply_of_length_le ht).trans x.path.target_def) ?_
            have ht' : (x.path.length : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            rw [min_eq_right ht', min_self] }
      continuous_toFun := MoorePath.continuous_iff.2
        ⟨(MoorePath.continuous_length.comp MooreReplacement.continuous_path :
            Continuous fun x : MooreReplacement (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) ↦
              x.path.length),
          ((MooreReplacement.continuous_path.comp continuous_fst).moorePath_eval
            continuous_snd).prodMk
            (by fun_prop : Continuous fun q :
                MooreReplacement (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) × ℝ≥0 ↦
              q.1.point.2 + (min (q.2 : ℝ) (q.1.path.length : ℝ)) ^ 2)⟩ }
  source_apply' x := by
    rw [MoorePath.source_def]
    exact Prod.ext ((MoorePath.source_def _).symm.trans x.source_path) (by simp)
  map_apply' x := MoorePath.ext (MoorePath.length_map _ _) fun t ↦ by rw [MoorePath.map_apply]; rfl

/-- Pointwise coordinate formula for
`PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction.toContinuousMap x t`. -/
theorem quadraticDriftLiftingFunction_def
    (x : MooreReplacement (ContinuousMap.fst : C(ℝ × ℝ, ℝ))) (t : ℝ≥0) :
    quadraticDriftLiftingFunction.toContinuousMap x t =
      (x.path t, x.point.2 + (min (t : ℝ) (x.path.length : ℝ)) ^ 2) := by rfl

/-- Evaluating `PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction.lift e γ h` at `t`
gives `(γ t, e.2 + (min t γ.length)^2)`. -/
@[simp, grind =] theorem quadraticDriftLiftingFunction_lift_apply (e : ℝ × ℝ) (γ : MoorePath ℝ)
    (h : γ.source = (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) e) (t : ℝ≥0) :
    quadraticDriftLiftingFunction.lift e γ h t =
      (γ t, e.2 + (min (t : ℝ) (γ.length : ℝ)) ^ 2) := by
  rw [TauCeti.MooreLiftingFunction.lift_def, quadraticDriftLiftingFunction_def]; simp

/-- `PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction` is distinct from
`TauCeti.MooreLiftingFunction.fst ℝ`. -/
theorem quadraticDriftLiftingFunction_ne_fst :
    quadraticDriftLiftingFunction ≠ TauCeti.MooreLiftingFunction.fst ℝ := by
  intro heq
  have h0 : (MoorePath.constOfLength (0 : ℝ) 1).source =
      (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) (0, 0) := by simp
  have hval := congrArg
    (fun Φ : MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) ↦
      (Φ.lift (0, 0) (MoorePath.constOfLength 0 1) h0 1).2) heq
  simp at hval

/-- `TauCeti.MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ))` is nontrivial. -/
scoped instance instNontrivialMooreLiftingFunctionFstReal :
    Nontrivial (MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ))) :=
  ⟨⟨quadraticDriftLiftingFunction, TauCeti.MooreLiftingFunction.fst ℝ,
    quadraticDriftLiftingFunction_ne_fst⟩⟩

/-- Theorem form of
`Nontrivial (TauCeti.MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ)))`. -/
theorem nontrivial_mooreLiftingFunction_fst_real :
    Nontrivial (MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ))) :=
  instNontrivialMooreLiftingFunctionFstReal

/-- Evaluating `PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction.fiberAct` over $0$ on
$(0, y)$ and $c_{0, L}$ yields $(0, y + L^2)$. -/
theorem coe_quadraticDriftLiftingFunction_fiberAct_constOfLength (y : ℝ) (L : ℝ≥0) :
    (quadraticDriftLiftingFunction.fiberAct 0 ⟨(0, y), rfl⟩
        (MooreLoopSpace.constOfLength 0 L) : ℝ × ℝ) = (0, y + (L : ℝ) ^ 2) := by
  simp [MoorePath.target_def]

/-- Lifting $\omega_1 \cdot \omega_1$ ($\omega_1 := c_{0, 1}$) from $(0, 0)$ along
`PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction` ends at $(0, 4)$. -/
theorem coe_quadraticDriftLiftingFunction_fiberAct_mul_self_zero :
    (quadraticDriftLiftingFunction.fiberAct 0 ⟨(0, 0), rfl⟩
        (MooreLoopSpace.constOfLength 0 1 * MooreLoopSpace.constOfLength 0 1) : ℝ × ℝ) =
      (0, 4) := by
  rw [← MooreLoopSpace.constOfLength_add, coe_quadraticDriftLiftingFunction_fiberAct_constOfLength]
  ext <;> norm_num

/-- Iterating `PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction.fiberAct` twice along
$\omega_1 := c_{0, 1}$ from $(0, 0)$ passes through $(0, 1)$ and ends at $(0, 2)$. -/
theorem coe_quadraticDriftLiftingFunction_fiberAct_iter_zero :
    (quadraticDriftLiftingFunction.fiberAct 0
        (quadraticDriftLiftingFunction.fiberAct 0 ⟨(0, 0), rfl⟩ (MooreLoopSpace.constOfLength 0 1))
        (MooreLoopSpace.constOfLength 0 1) : ℝ × ℝ) = (0, 2) := by
  have h₁ : quadraticDriftLiftingFunction.fiberAct 0 ⟨(0, 0), rfl⟩
      (MooreLoopSpace.constOfLength 0 1) = ⟨(0, 1), rfl⟩ := by
    apply Subtype.ext
    rw [coe_quadraticDriftLiftingFunction_fiberAct_constOfLength]; ext <;> norm_num
  rw [h₁, coe_quadraticDriftLiftingFunction_fiberAct_constOfLength]; ext <;> norm_num

/-- Explicit failure of right-action associativity for
`PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction.fiberAct` on $(0, 0)$ along
$\omega_1 := c_{0, 1}$ (`(0, 4)` vs `(0, 2)`). -/
theorem quadraticDriftLiftingFunction_fiberAct_mul_ne :
    quadraticDriftLiftingFunction.fiberAct 0 ⟨(0, 0), rfl⟩
        (MooreLoopSpace.constOfLength 0 1 * MooreLoopSpace.constOfLength 0 1) ≠
      quadraticDriftLiftingFunction.fiberAct 0
        (quadraticDriftLiftingFunction.fiberAct 0 ⟨(0, 0), rfl⟩ (MooreLoopSpace.constOfLength 0 1))
        (MooreLoopSpace.constOfLength 0 1) := by
  intro heq
  have hval := congrArg (fun z : {e : ℝ × ℝ // (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) e = 0} ↦
    (z : ℝ × ℝ).2) heq
  rw [coe_quadraticDriftLiftingFunction_fiberAct_mul_self_zero,
    coe_quadraticDriftLiftingFunction_fiberAct_iter_zero] at hval
  norm_num at hval

/-- The continuous Moore lifting function
`PaperLib.MooreLiftingFunction.quadraticDriftLiftingFunction` is not transitive. -/
theorem not_isTransitive_quadraticDriftLiftingFunction :
    ¬ quadraticDriftLiftingFunction.IsTransitive := fun htr ↦
  quadraticDriftLiftingFunction_fiberAct_mul_ne
    (htr.fiberAct_mul 0 ⟨(0, 0), rfl⟩
      (MooreLoopSpace.constOfLength 0 1) (MooreLoopSpace.constOfLength 0 1))

/-! ### Non-vacuity and non-tautology witnesses on `ℝ` and `ℝ × ℝ` -/

private theorem exists_isTransitive_fst_real :
    ∃ Φ : MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ)), Φ.IsTransitive :=
  ⟨TauCeti.MooreLiftingFunction.fst ℝ, TauCeti.MooreLiftingFunction.isTransitive_fst⟩

private theorem exists_not_isTransitive_fst_real :
    ∃ Φ : MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ)), ¬ Φ.IsTransitive :=
  ⟨quadraticDriftLiftingFunction, not_isTransitive_quadraticDriftLiftingFunction⟩

private theorem exists_nontrivial_isTransitive :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B)
      (_ : Nontrivial E) (_ : Nontrivial B) (p : C(E, B)) (Φ : MooreLiftingFunction p),
      Φ.IsTransitive :=
  ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousMap.fst, TauCeti.MooreLiftingFunction.fst ℝ,
    TauCeti.MooreLiftingFunction.isTransitive_fst⟩

private theorem exists_nontrivial_not_isTransitive :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B)
      (_ : Nontrivial E) (_ : Nontrivial B) (p : C(E, B)) (Φ : MooreLiftingFunction p),
      ¬ Φ.IsTransitive :=
  ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousMap.fst, quadraticDriftLiftingFunction,
    not_isTransitive_quadraticDriftLiftingFunction⟩

end QuadraticDriftWitness

end MooreLiftingFunction

namespace ContinuousMap

open TauCeti

/-- The Euclidean projection $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$ does not have unique
Moore path lifting. -/
theorem not_hasUniqueMoorePathLift_fst_real :
    ¬ HasUniqueMoorePathLift (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) := fun hp ↦ by
  have := hp.subsingleton_mooreLiftingFunction
  have := MooreLiftingFunction.nontrivial_mooreLiftingFunction_fst_real
  exact false_of_nontrivial_of_subsingleton
    (MooreLiftingFunction (ContinuousMap.fst : C(ℝ × ℝ, ℝ)))

private theorem exists_hasUniqueMoorePathLift_real : ∃ p : C(ℝ, ℝ), HasUniqueMoorePathLift p :=
  ⟨ContinuousMap.id ℝ, hasUniqueMoorePathLift_id⟩

private theorem exists_not_hasUniqueMoorePathLift_real_prod :
    ∃ p : C(ℝ × ℝ, ℝ), ¬ HasUniqueMoorePathLift p :=
  ⟨ContinuousMap.fst, not_hasUniqueMoorePathLift_fst_real⟩

private theorem exists_nontrivial_hasUniqueMoorePathLift :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B)
      (_ : Nontrivial E) (_ : Nontrivial B) (p : C(E, B)), HasUniqueMoorePathLift p :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousMap.id ℝ, hasUniqueMoorePathLift_id⟩

private theorem exists_nontrivial_not_hasUniqueMoorePathLift :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B)
      (_ : Nontrivial E) (_ : Nontrivial B) (p : C(E, B)), ¬ HasUniqueMoorePathLift p :=
  ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousMap.fst, not_hasUniqueMoorePathLift_fst_real⟩

end ContinuousMap

end PaperLib
