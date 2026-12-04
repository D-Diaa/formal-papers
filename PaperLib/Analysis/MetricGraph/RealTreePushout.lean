module

public import PaperLib.Analysis.MetricGraph.RealTreeSubtree
public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Path.Arc

/-!
# Metric and Topological Pushouts of Real Trees Along Injective Paths

Given two metric trees $T_1, T_2$ (`Metric.IsRealTree`), an injective continuous path
$f_1 \in C([0, 1], T_1)$, and an arbitrary continuous path $f_2 \in C([0, 1], T_2)$, this module
constructs their pushout `Metric.RealTreePathPushout f₁ f₂` as the quotient of $T_1 \oplus T_2$ by
$f_1(t) \sim f_2(t)$ ($t \in [0, 1]$) and proves that it is again a metric tree whose metric
topology coincides with the topological pushout topology:

1. **Quotient carrier, arc homeomorphism, and normal-form decomposition**:
   using `Path.rangeHomeomorph` from `PaperLib.Topology.Path.Arc`, $A_1 \coloneqq
   \mathrm{range}(f_1)$ is compact, connected, and homeomorphic to $[0, 1]$, inducing the
   continuous transition map `Metric.realTreePushoutTransition : C(↥(Set.range f₁), T₂)` and a
   canonical bijection between `RealTreePathPushout f₁ f₂` and $(T_1 \setminus A_1) \oplus T_2$.
2. **Branch-attaching `MetricSpace` and `Metric.IsRealTree` structure**:
   via the nearest-point gate retraction $\pi_1 \colon T_1 \to A_1$ from
   `PaperLib.Analysis.MetricGraph.RealTreeSubtree`, `RealTreePathPushout f₁ f₂` carries the
   branch-attaching metric $d_P$ making `realTreePathPushoutInr : T₂ → RealTreePathPushout f₁ f₂`
   an isometry, satisfying Gromov's $0$-hyperbolic inequality (proved via basepoint Gromov
   products at `inr (f₂ 0)`) and `TauCeti.IsGeodesicSpace` (by concatenating entry geodesics on
   $T_1$ with geodesics on $T_2$).
3. **Topological pushout universal property and compactness transfer**:
   the $d_P$-metric topology coincides with the quotient topology on $(T_1 \oplus T_2) / {\sim}$
   (`Metric.isQuotientMap_sumElim_realTreePathPushout`,
   `Metric.RealTreePathPushout.topologicalSpace_eq_quot`), yielding continuity of
   `realTreePathPushoutInl`, the universal property `Metric.RealTreePathPushout.desc`, and
   `CompactSpace` transfer when $T_1$ and $T_2$ are compact.
4. **Canonical $1$-Lipschitz monotone gate-collapsing retraction**:
   `Metric.realTreePushoutRetract f₁ f₂ : RealTreePathPushout f₁ f₂ → T₂` fixes $T_2$, collapses
   each attached branch point $u \in T_1$ to $\varphi(\pi_1(u))$, is $1$-Lipschitz, is a
   `TopologicalSpace.IsMonotoneSurjection`, and satisfies
   $\mathrm{dist}(z, \mathrm{inr}(R(z))) \le C$ whenever $\mathrm{dist}(u, \pi_1(u)) \le C$ on
   $T_1$, alongside general retraction transfer `Metric.realTreePushoutRetractOf` and positive and
   negative witnesses.

All results are proved under standard Lean axioms.

## Main declarations

- `Metric.RealTreePathPushout`, `Metric.realTreePathPushoutInl`, `Metric.realTreePathPushoutInr`,
  `Metric.realTreePushoutTransition`: pushout quotient, canonical inclusions, and arc transition
  map.
- `Metric.instMetricSpaceRealTreePathPushout`, `Metric.instIsRealTreeRealTreePathPushout`,
  `Metric.dist_realTreePathPushoutInr_inr`, `Metric.dist_realTreePathPushoutInl_inr`,
  `Metric.dist_realTreePathPushoutInl_inl`, `Metric.isometry_realTreePathPushoutInr`:
  branch-attaching metric and real-tree instance.
- `Metric.continuous_realTreePathPushoutInl`, `Metric.isQuotientMap_sumElim_realTreePathPushout`,
  `Metric.RealTreePathPushout.topologicalSpace_eq_quot`, `Metric.RealTreePathPushout.desc`,
  `Metric.RealTreePathPushout.desc_unique`, `Metric.instCompactSpaceRealTreePathPushout`:
  quotient-topology coincidence, universal property, and compactness transfer.
- `Metric.realTreePushoutRetract`, `Metric.lipschitzWith_realTreePushoutRetract`,
  `Metric.dist_inr_realTreePushoutRetract_le`,
  `Metric.isMonotoneSurjection_realTreePushoutRetract`,
  `Metric.realTreePushoutRetractOf`: canonical gate-collapsing $1$-Lipschitz monotone retraction
  and general retraction transfer.
- `Metric.exists_nontrivial_realTreePathPushout`,
  `Metric.not_injective_realTreePathPushoutInr_of_const`: positive branching witness and sharpness
  of injectivity of $f_1$.
-/

public section

namespace Metric

/-! ### 1. Pushout Quotient Carrier and Canonical Inclusions -/

section PushoutCarrier

universe u₁ u₂

variable {T₁ : Type u₁} {T₂ : Type u₂} [TopologicalSpace T₁] [TopologicalSpace T₂]

/-- Generating identification relation on $T_1 \oplus T_2$ gluing $\mathrm{inl}(f_1(t))$ to
$\mathrm{inr}(f_2(t))$ for each $t \in [0, 1]$. -/
inductive RealTreePathPushoutStep (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) :
    T₁ ⊕ T₂ → T₁ ⊕ T₂ → Prop
  | glue (t : unitInterval) :
      RealTreePathPushoutStep f₁ f₂ (Sum.inl (f₁ t)) (Sum.inr (f₂ t))

/-- The path pushout of $T_1$ and $T_2$ along $f_1 \in C([0, 1], T_1)$ and
$f_2 \in C([0, 1], T_2)$, defined as the quotient of $T_1 \oplus T_2$ by
`RealTreePathPushoutStep f₁ f₂`. -/
@[expose]
def RealTreePathPushout (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) :
    Type (max u₁ u₂) :=
  Quot (RealTreePathPushoutStep f₁ f₂)

/-- Definitional unfolding of `Metric.RealTreePathPushout`. -/
theorem realTreePathPushout_def (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) :
    RealTreePathPushout f₁ f₂ = Quot (RealTreePathPushoutStep f₁ f₂) := by
  rfl

/-- Left canonical map $j_1 \colon T_1 \to \mathrm{RealTreePathPushout}\,f_1\,f_2$. -/
@[expose]
def realTreePathPushoutInl (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) (x : T₁) :
    RealTreePathPushout f₁ f₂ :=
  Quot.mk (RealTreePathPushoutStep f₁ f₂) (Sum.inl x)

/-- Right canonical map $j_2 \colon T_2 \to \mathrm{RealTreePathPushout}\,f_1\,f_2$. -/
@[expose]
def realTreePathPushoutInr (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) (y : T₂) :
    RealTreePathPushout f₁ f₂ :=
  Quot.mk (RealTreePathPushoutStep f₁ f₂) (Sum.inr y)

/-- Definitional unfolding of `Metric.realTreePathPushoutInl`. -/
theorem realTreePathPushoutInl_def (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂))
    (x : T₁) :
    realTreePathPushoutInl f₁ f₂ x = Quot.mk (RealTreePathPushoutStep f₁ f₂) (Sum.inl x) := by
  rfl

/-- Definitional unfolding of `Metric.realTreePathPushoutInr`. -/
theorem realTreePathPushoutInr_def (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂))
    (y : T₂) :
    realTreePathPushoutInr f₁ f₂ y = Quot.mk (RealTreePathPushoutStep f₁ f₂) (Sum.inr y) := by
  rfl

/-- Gluing relation $j_1(f_1(t)) = j_2(f_2(t))$ in `Metric.RealTreePathPushout f₁ f₂`. -/
@[simp, grind =]
theorem realTreePathPushoutInl_apply_eq_inr (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂))
    (t : unitInterval) :
    realTreePathPushoutInl f₁ f₂ (f₁ t) = realTreePathPushoutInr f₁ f₂ (f₂ t) :=
  Quot.sound (.glue t)

/-- Function-level gluing commutation $j_1 \circ f_1 = j_2 \circ f_2$. -/
theorem realTreePathPushoutInl_comp_eq_inr_comp
    (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) :
    realTreePathPushoutInl f₁ f₂ ∘ f₁ = realTreePathPushoutInr f₁ f₂ ∘ f₂ :=
  funext (realTreePathPushoutInl_apply_eq_inr f₁ f₂)

/-- Every point of `Metric.RealTreePathPushout f₁ f₂` lies in the image of
`realTreePathPushoutInl` or `realTreePathPushoutInr`. -/
theorem RealTreePathPushout.eq_inl_or_inr {f₁ : C(unitInterval, T₁)} {f₂ : C(unitInterval, T₂)}
    (z : RealTreePathPushout f₁ f₂) :
    (∃ x : T₁, z = realTreePathPushoutInl f₁ f₂ x) ∨
      ∃ y : T₂, z = realTreePathPushoutInr f₁ f₂ y :=
  Quot.inductionOn z fun s ↦ by
    cases s with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩

/-- `Metric.RealTreePathPushout f₁ f₂` is always nonempty (inhabited by `inr (f₂ 0)`). -/
instance instNonemptyRealTreePathPushout (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) :
    Nonempty (RealTreePathPushout f₁ f₂) :=
  ⟨realTreePathPushoutInr f₁ f₂ (f₂ 0)⟩

end PushoutCarrier

/-! ### 2. Arc Transition Map, Normal-Form Bijection, and Branch-Attaching Metric -/

section BranchMetric

universe u₁ u₂

variable {T₁ : Type u₁} {T₂ : Type u₂} [MetricSpace T₁] [MetricSpace T₂]

/-- The continuous transition map $\varphi = f_2 \circ f_1^{-1} \colon \mathrm{range}(f_1) \to
T_2$ along an injective continuous path $f_1 \in C([0, 1], T_1)$. -/
noncomputable def realTreePushoutTransition (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂)) :
    C(↥(Set.range f₁), T₂) :=
  f₂.comp ⟨((⟨f₁, rfl, rfl⟩ : Path (f₁ 0) (f₁ 1)).rangeHomeomorph hf₁).symm,
    ((⟨f₁, rfl, rfl⟩ : Path (f₁ 0) (f₁ 1)).rangeHomeomorph hf₁).continuous_symm⟩

/-- Definitional unfolding of `Metric.realTreePushoutTransition`. -/
theorem realTreePushoutTransition_def (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂)) :
    realTreePushoutTransition f₁ hf₁ f₂ =
      f₂.comp ⟨((⟨f₁, rfl, rfl⟩ : Path (f₁ 0) (f₁ 1)).rangeHomeomorph hf₁).symm,
        ((⟨f₁, rfl, rfl⟩ : Path (f₁ 0) (f₁ 1)).rangeHomeomorph hf₁).continuous_symm⟩ := by
  rfl

/-- Evaluating `Metric.realTreePushoutTransition` at $\langle f_1(t), h_t\rangle$ recovers
$f_2(t)$. -/
@[simp, grind =]
theorem realTreePushoutTransition_apply_coe (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂))
    (t : unitInterval) (ht : f₁ t ∈ Set.range f₁) :
    realTreePushoutTransition f₁ hf₁ f₂ ⟨f₁ t, ht⟩ = f₂ t := by
  let γ : Path (f₁ 0) (f₁ 1) := ⟨f₁, rfl, rfl⟩
  change f₂ ((γ.rangeHomeomorph hf₁).symm ⟨γ t, ht⟩) = f₂ t
  rw [Path.rangeHomeomorph_symm_apply_coe γ hf₁ t ht]

/-- For every $a \in \mathrm{range}(f_1)$, $j_1(a) = j_2(\varphi(a))$ in
`RealTreePathPushout f₁ f₂`. -/
theorem realTreePathPushoutInl_eq_inr_transition (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂)) (a : ↥(Set.range f₁)) :
    realTreePathPushoutInl f₁ f₂ (a : T₁) =
      realTreePathPushoutInr f₁ f₂ (realTreePushoutTransition f₁ hf₁ f₂ a) := by
  let γ : Path (f₁ 0) (f₁ 1) := ⟨f₁, rfl, rfl⟩
  let t := (γ.rangeHomeomorph hf₁).symm a
  have ha : f₁ t = (a : T₁) := Path.apply_rangeHomeomorph_symm γ hf₁ a
  have hφ : realTreePushoutTransition f₁ hf₁ f₂ a = f₂ t := rfl
  rw [← ha, hφ, realTreePathPushoutInl_apply_eq_inr]

private noncomputable def normSum (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) : T₁ ⊕ T₂ → ↥(Set.range f₁)ᶜ ⊕ T₂
  | Sum.inr y => Sum.inr y
  | Sum.inl x =>
    @dite _ (x ∈ Set.range f₁) (Classical.dec _)
      (fun hx ↦ Sum.inr (realTreePushoutTransition f₁ hf₁ f₂ ⟨x, hx⟩))
      (fun hx ↦ Sum.inl ⟨x, hx⟩)

private noncomputable def pushoutSumEquiv (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂)) :
    RealTreePathPushout f₁ f₂ ≃ ↥(Set.range f₁)ᶜ ⊕ T₂ where
  toFun := Quot.lift (normSum f₁ hf₁ f₂) (by
    rintro a b h
    cases h with
    | glue t =>
      have ht : f₁ t ∈ Set.range f₁ := Set.mem_range_self t
      dsimp only [normSum]
      simp only [ht, ↓reduceDIte, realTreePushoutTransition_apply_coe])
  invFun
    | Sum.inl u => realTreePathPushoutInl f₁ f₂ u.1
    | Sum.inr y => realTreePathPushoutInr f₁ f₂ y
  left_inv z :=
    Quot.inductionOn z fun s ↦ by
      cases s with
      | inr y => rfl
      | inl x =>
        change (match normSum f₁ hf₁ f₂ (Sum.inl x) with
          | Sum.inl u => realTreePathPushoutInl f₁ f₂ u.1
          | Sum.inr y => realTreePathPushoutInr f₁ f₂ y) = realTreePathPushoutInl f₁ f₂ x
        dsimp only [normSum]
        split_ifs with hx
        · exact (realTreePathPushoutInl_eq_inr_transition f₁ hf₁ f₂ ⟨x, hx⟩).symm
        · rfl
  right_inv w := by
    cases w with
    | inr y => rfl
    | inl u =>
      have hu : u.1 ∉ Set.range f₁ := u.2
      change normSum f₁ hf₁ f₂ (Sum.inl u.1) = Sum.inl u
      dsimp only [normSum]
      simp only [hu, ↓reduceDIte]

variable [IsRealTree T₁]

/-- Nearest-point gate retraction $\pi_1 \colon T_1 \to \mathrm{range}(f_1)$ onto the trace of
$f_1$. -/
noncomputable def realTreePathGate (f₁ : C(unitInterval, T₁)) (x : T₁) : ↥(Set.range f₁) :=
  realTreeGate (Set.range_nonempty f₁) (isCompact_range f₁.continuous)
    (isPreconnected_range f₁.continuous) x

/-- Definitional unfolding of `Metric.realTreePathGate`. -/
theorem realTreePathGate_def (f₁ : C(unitInterval, T₁)) (x : T₁) :
    realTreePathGate f₁ x =
      realTreeGate (Set.range_nonempty f₁) (isCompact_range f₁.continuous)
        (isPreconnected_range f₁.continuous) x := by
  rfl

/-- Continuity of `Metric.realTreePathGate f₁`. -/
theorem continuous_realTreePathGate (f₁ : C(unitInterval, T₁)) :
    Continuous (realTreePathGate f₁) :=
  continuous_realTreeGate (Set.range_nonempty f₁) (isCompact_range f₁.continuous)
    (isPreconnected_range f₁.continuous)

private noncomputable def inlInrDist (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) (u : T₁) (y : T₂) : ℝ :=
  dist u (realTreePathGate f₁ u : T₁) +
    dist (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u)) y

private noncomputable def inlInlDist (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) (u v : T₁) : ℝ :=
  @ite _ ((metricSegment T₁ u v ∩ Set.range f₁).Nonempty) (Classical.dec _)
    (dist u (realTreePathGate f₁ u : T₁) +
      dist (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u))
        (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v)) +
      dist (realTreePathGate f₁ v : T₁) v)
    (dist u v)

private lemma inlInlDist_of_nonempty (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) {u v : T₁}
    (h : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty) :
    inlInlDist f₁ hf₁ f₂ u v =
      dist u (realTreePathGate f₁ u : T₁) +
        dist (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u))
          (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v)) +
        dist (realTreePathGate f₁ v : T₁) v := by
  dsimp only [inlInlDist]
  simp only [h, ↓reduceIte]

private lemma inlInlDist_of_disjoint (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) {u v : T₁}
    (h : ¬ (metricSegment T₁ u v ∩ Set.range f₁).Nonempty) :
    inlInlDist f₁ hf₁ f₂ u v = dist u v := by
  dsimp only [inlInlDist]
  simp only [h, ↓reduceIte]

private noncomputable def modelDist (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) : (↥(Set.range f₁)ᶜ ⊕ T₂) → (↥(Set.range f₁)ᶜ ⊕ T₂) → ℝ
  | Sum.inr y₁, Sum.inr y₂ => dist y₁ y₂
  | Sum.inl u, Sum.inr y => inlInrDist f₁ hf₁ f₂ u.1 y
  | Sum.inr y, Sum.inl u => inlInrDist f₁ hf₁ f₂ u.1 y
  | Sum.inl u, Sum.inl v => inlInlDist f₁ hf₁ f₂ u.1 v.1

private lemma inlInlDist_le_bridge (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) (u v : T₁) :
    inlInlDist f₁ hf₁ f₂ u v ≤
      dist u (realTreePathGate f₁ u : T₁) +
        dist (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u))
          (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v)) +
        dist (realTreePathGate f₁ v : T₁) v := by
  by_cases h : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty
  · rw [inlInlDist_of_nonempty f₁ hf₁ f₂ h]
  · rw [inlInlDist_of_disjoint f₁ hf₁ f₂ h]
    have hgate : realTreePathGate f₁ u = realTreePathGate f₁ v :=
      realTreeGate_eq_of_disjoint_metricSegment _ _ _ h
    rw [hgate, dist_self, add_zero]
    exact dist_triangle u (realTreePathGate f₁ v : T₁) v

private lemma disjoint_trans {f₁ : C(unitInterval, T₁)} {u v w : T₁}
    (huv : ¬ (metricSegment T₁ u v ∩ Set.range f₁).Nonempty)
    (hvw : ¬ (metricSegment T₁ v w ∩ Set.range f₁).Nonempty) :
    ¬ (metricSegment T₁ u w ∩ Set.range f₁).Nonempty := by
  rintro ⟨z, hz_uw, hzA⟩
  rcases IsRealTree.metricSegment_subset_union u v w hz_uw with hz_uv | hz_vw
  · exact huv ⟨z, hz_uv, hzA⟩
  · exact hvw ⟨z, hz_vw, hzA⟩

private lemma inlInlDist_comm (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) (u v : T₁) :
    inlInlDist f₁ hf₁ f₂ u v = inlInlDist f₁ hf₁ f₂ v u := by
  by_cases h : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty
  · have h' : (metricSegment T₁ v u ∩ Set.range f₁).Nonempty := by
      rwa [metricSegment_comm]
    rw [inlInlDist_of_nonempty f₁ hf₁ f₂ h, inlInlDist_of_nonempty f₁ hf₁ f₂ h']
    linarith [dist_comm u (realTreePathGate f₁ u : T₁),
      dist_comm (realTreePathGate f₁ v : T₁) v,
      dist_comm (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u))
        (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v))]
  · have h' : ¬ (metricSegment T₁ v u ∩ Set.range f₁).Nonempty := by
      rwa [metricSegment_comm]
    rw [inlInlDist_of_disjoint f₁ hf₁ f₂ h, inlInlDist_of_disjoint f₁ hf₁ f₂ h', dist_comm]

private lemma modelDist_self (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) (p : ↥(Set.range f₁)ᶜ ⊕ T₂) :
    modelDist f₁ hf₁ f₂ p p = 0 := by
  cases p with
  | inr y => exact dist_self y
  | inl u =>
    have hdisj : ¬ (metricSegment T₁ u.1 u.1 ∩ Set.range f₁).Nonempty := by
      rw [metricSegment_self]
      rintro ⟨z, rfl : z = u.1, hzA⟩
      exact u.2 hzA
    change inlInlDist f₁ hf₁ f₂ u.1 u.1 = 0
    rw [inlInlDist_of_disjoint f₁ hf₁ f₂ hdisj, dist_self]

private lemma modelDist_comm (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) (p q : ↥(Set.range f₁)ᶜ ⊕ T₂) :
    modelDist f₁ hf₁ f₂ p q = modelDist f₁ hf₁ f₂ q p := by
  rcases p with u | y₁ <;> rcases q with v | y₂
  · exact inlInlDist_comm f₁ hf₁ f₂ u.1 v.1
  · rfl
  · rfl
  · exact dist_comm y₁ y₂

private lemma modelDist_triangle_inl_inl_inr (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂)) (u v : T₁) (y : T₂) :
    inlInrDist f₁ hf₁ f₂ u y ≤ inlInlDist f₁ hf₁ f₂ u v + inlInrDist f₁ hf₁ f₂ v y := by
  dsimp only [inlInrDist]
  by_cases huv : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty
  · rw [inlInlDist_of_nonempty f₁ hf₁ f₂ huv]
    linarith [dist_triangle (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u))
      (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v)) y,
      (dist_nonneg : 0 ≤ dist (realTreePathGate f₁ v : T₁) v),
      (dist_nonneg : 0 ≤ dist v (realTreePathGate f₁ v : T₁))]
  · rw [inlInlDist_of_disjoint f₁ hf₁ f₂ huv]
    have hgate : realTreePathGate f₁ u = realTreePathGate f₁ v :=
      realTreeGate_eq_of_disjoint_metricSegment _ _ _ huv
    rw [hgate]
    linarith [dist_triangle u v (realTreePathGate f₁ v : T₁)]

private lemma modelDist_triangle_inl_inl_inl (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂)) (u v w : T₁) :
    inlInlDist f₁ hf₁ f₂ u w ≤ inlInlDist f₁ hf₁ f₂ u v + inlInlDist f₁ hf₁ f₂ v w := by
  have hbr := inlInlDist_le_bridge f₁ hf₁ f₂ u w
  by_cases huv : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty <;>
    by_cases hvw : (metricSegment T₁ v w ∩ Set.range f₁).Nonempty
  · rw [inlInlDist_of_nonempty f₁ hf₁ f₂ huv, inlInlDist_of_nonempty f₁ hf₁ f₂ hvw]
    linarith [hbr,
      dist_triangle (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u))
        (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v))
        (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ w)),
      (dist_nonneg : 0 ≤ dist (realTreePathGate f₁ v : T₁) v),
      (dist_nonneg : 0 ≤ dist v (realTreePathGate f₁ v : T₁))]
  · rw [inlInlDist_of_nonempty f₁ hf₁ f₂ huv, inlInlDist_of_disjoint f₁ hf₁ f₂ hvw]
    have hgate : realTreePathGate f₁ v = realTreePathGate f₁ w :=
      realTreeGate_eq_of_disjoint_metricSegment _ _ _ hvw
    rw [hgate]
    linarith [hbr, dist_triangle (realTreePathGate f₁ w : T₁) v w]
  · rw [inlInlDist_of_disjoint f₁ hf₁ f₂ huv, inlInlDist_of_nonempty f₁ hf₁ f₂ hvw]
    have hgate : realTreePathGate f₁ u = realTreePathGate f₁ v :=
      realTreeGate_eq_of_disjoint_metricSegment _ _ _ huv
    rw [← hgate]
    linarith [hbr, dist_triangle u v (realTreePathGate f₁ u : T₁)]
  · have huw : ¬ (metricSegment T₁ u w ∩ Set.range f₁).Nonempty := disjoint_trans huv hvw
    rw [inlInlDist_of_disjoint f₁ hf₁ f₂ huw, inlInlDist_of_disjoint f₁ hf₁ f₂ huv,
      inlInlDist_of_disjoint f₁ hf₁ f₂ hvw]
    exact dist_triangle u v w

private lemma modelDist_triangle (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) (p q r : ↥(Set.range f₁)ᶜ ⊕ T₂) :
    modelDist f₁ hf₁ f₂ p r ≤ modelDist f₁ hf₁ f₂ p q + modelDist f₁ hf₁ f₂ q r := by
  rcases p with u | y₁ <;> rcases q with v | y₂ <;> rcases r with w | y₃
  · exact modelDist_triangle_inl_inl_inl f₁ hf₁ f₂ u.1 v.1 w.1
  · exact modelDist_triangle_inl_inl_inr f₁ hf₁ f₂ u.1 v.1 y₃
  · dsimp only [modelDist, inlInrDist]
    linarith [inlInlDist_le_bridge f₁ hf₁ f₂ u.1 w.1,
      dist_triangle (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u.1)) y₂
        (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ w.1)),
      dist_comm y₂ (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ w.1)),
      dist_comm w.1 (realTreePathGate f₁ w.1 : T₁)]
  · dsimp only [modelDist, inlInrDist]
    linarith [dist_triangle (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u.1)) y₂ y₃]
  · rw [modelDist_comm f₁ hf₁ f₂ (Sum.inr y₁) (Sum.inl w),
      modelDist_comm f₁ hf₁ f₂ (Sum.inr y₁) (Sum.inl v),
      modelDist_comm f₁ hf₁ f₂ (Sum.inl v) (Sum.inl w), add_comm]
    exact modelDist_triangle_inl_inl_inr f₁ hf₁ f₂ w.1 v.1 y₁
  · dsimp only [modelDist, inlInrDist]
    linarith [dist_triangle y₁
        (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v.1)) y₃,
      dist_comm (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v.1)) y₁,
      (dist_nonneg : 0 ≤ dist v.1 (realTreePathGate f₁ v.1 : T₁))]
  · dsimp only [modelDist, inlInrDist]
    linarith [dist_triangle y₁ y₂ (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ w.1)),
      dist_comm (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ w.1)) y₁,
      dist_comm (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ w.1)) y₂]
  · exact dist_triangle y₁ y₂ y₃

private lemma modelDist_eq_zero_imp (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) {p q : ↥(Set.range f₁)ᶜ ⊕ T₂}
    (h : modelDist f₁ hf₁ f₂ p q = 0) : p = q := by
  rcases p with u | y₁ <;> rcases q with v | y₂
  · change inlInlDist f₁ hf₁ f₂ u.1 v.1 = 0 at h
    by_cases huv : (metricSegment T₁ u.1 v.1 ∩ Set.range f₁).Nonempty
    · exfalso
      rw [inlInlDist_of_nonempty f₁ hf₁ f₂ huv] at h
      have hpos : 0 < dist u.1 (realTreePathGate f₁ u.1 : T₁) :=
        dist_realTreeGate_pos_of_notMem _ _ _ u.2
      linarith [(dist_nonneg :
        0 ≤ dist (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u.1))
          (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v.1))),
        (dist_nonneg : 0 ≤ dist (realTreePathGate f₁ v.1 : T₁) v.1)]
    · rw [inlInlDist_of_disjoint f₁ hf₁ f₂ huv] at h
      exact congrArg Sum.inl (Subtype.ext (dist_eq_zero.mp h))
  · exfalso
    dsimp only [modelDist, inlInrDist] at h
    have hpos : 0 < dist u.1 (realTreePathGate f₁ u.1 : T₁) :=
      dist_realTreeGate_pos_of_notMem _ _ _ u.2
    linarith [(dist_nonneg :
      0 ≤ dist (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u.1)) y₂)]
  · exfalso
    dsimp only [modelDist, inlInrDist] at h
    have hpos : 0 < dist v.1 (realTreePathGate f₁ v.1 : T₁) :=
      dist_realTreeGate_pos_of_notMem _ _ _ v.2
    linarith [(dist_nonneg :
      0 ≤ dist (realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ v.1)) y₁)]
  · exact congrArg Sum.inr (dist_eq_zero.mp h)

/-- Branch-attaching distance function $d_P$ on `Metric.RealTreePathPushout f₁ f₂`. -/
noncomputable def realTreePathPushoutDist (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂))
    (p q : RealTreePathPushout f₁ f₂) : ℝ :=
  modelDist f₁ hf₁ f₂ (pushoutSumEquiv f₁ hf₁ f₂ p) (pushoutSumEquiv f₁ hf₁ f₂ q)

/-- Metric axioms for `Metric.realTreePathPushoutDist`. -/
theorem realTreePathPushoutDist_axioms (f₁ : C(unitInterval, T₁))
    (hf₁ : Function.Injective f₁) (f₂ : C(unitInterval, T₂)) :
    (∀ p, realTreePathPushoutDist f₁ hf₁ f₂ p p = 0) ∧
      (∀ p q, realTreePathPushoutDist f₁ hf₁ f₂ p q = realTreePathPushoutDist f₁ hf₁ f₂ q p) ∧
      (∀ p q r, realTreePathPushoutDist f₁ hf₁ f₂ p r ≤
        realTreePathPushoutDist f₁ hf₁ f₂ p q + realTreePathPushoutDist f₁ hf₁ f₂ q r) ∧
      (∀ {p q}, realTreePathPushoutDist f₁ hf₁ f₂ p q = 0 → p = q) :=
  ⟨fun _ ↦ modelDist_self f₁ hf₁ f₂ _,
    fun _ _ ↦ modelDist_comm f₁ hf₁ f₂ _ _,
    fun _ _ _ ↦ modelDist_triangle f₁ hf₁ f₂ _ _ _,
    fun h ↦ (pushoutSumEquiv f₁ hf₁ f₂).injective (modelDist_eq_zero_imp f₁ hf₁ f₂ h)⟩

/-- Branch-attaching `MetricSpace` structure on `Metric.RealTreePathPushout f₁ f₂` when $f_1$ is
injective (`[Fact (Function.Injective f₁)]`). -/
noncomputable instance instMetricSpaceRealTreePathPushout
    (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) [Fact (Function.Injective f₁)] :
    MetricSpace (RealTreePathPushout f₁ f₂) where
  dist := realTreePathPushoutDist f₁ Fact.out f₂
  dist_self := (realTreePathPushoutDist_axioms f₁ Fact.out f₂).1
  dist_comm := (realTreePathPushoutDist_axioms f₁ Fact.out f₂).2.1
  dist_triangle := (realTreePathPushoutDist_axioms f₁ Fact.out f₂).2.2.1
  eq_of_dist_eq_zero := (realTreePathPushoutDist_axioms f₁ Fact.out f₂).2.2.2

section MetricFormulas

variable (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) [Fact (Function.Injective f₁)]

/-- Distance between two `inr` points in `RealTreePathPushout f₁ f₂` equals their distance in
$T_2$. -/
@[simp, grind =]
theorem dist_realTreePathPushoutInr_inr (y₁ y₂ : T₂) :
    dist (realTreePathPushoutInr f₁ f₂ y₁) (realTreePathPushoutInr f₁ f₂ y₂) = dist y₁ y₂ := by
  change modelDist f₁ Fact.out f₂ (Sum.inr y₁) (Sum.inr y₂) = dist y₁ y₂
  rfl

/-- `Metric.realTreePathPushoutInr` is an isometric embedding $T_2 \to
\mathrm{RealTreePathPushout}\,f_1\,f_2$. -/
theorem isometry_realTreePathPushoutInr : Isometry (realTreePathPushoutInr f₁ f₂) :=
  Isometry.of_dist_eq (dist_realTreePathPushoutInr_inr f₁ f₂)

/-- Distance between `inl u` and `inr y` in `RealTreePathPushout f₁ f₂` equals
$\mathrm{dist}(u, \pi_1(u)) + \mathrm{dist}(\varphi(\pi_1(u)), y)$ for all $u \in T_1$ and
$y \in T_2$. -/
@[simp, grind =]
theorem dist_realTreePathPushoutInl_inr (u : T₁) (y : T₂) :
    dist (realTreePathPushoutInl f₁ f₂ u) (realTreePathPushoutInr f₁ f₂ y) =
      dist u (realTreePathGate f₁ u : T₁) +
        dist (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u)) y := by
  change modelDist f₁ Fact.out f₂ (normSum f₁ Fact.out f₂ (Sum.inl u)) (Sum.inr y) = _
  dsimp only [normSum]
  split_ifs with hu
  · have hgate : realTreePathGate f₁ u = ⟨u, hu⟩ :=
      realTreeGate_eq_of_mem _ _ _ hu
    rw [hgate]
    simp [modelDist]
  · rfl

/-- Symmetric distance formula between `inr y` and `inl u` in `RealTreePathPushout f₁ f₂`. -/
@[simp, grind =]
theorem dist_realTreePathPushoutInr_inl (y : T₂) (u : T₁) :
    dist (realTreePathPushoutInr f₁ f₂ y) (realTreePathPushoutInl f₁ f₂ u) =
      dist u (realTreePathGate f₁ u : T₁) +
        dist (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u)) y := by
  rw [dist_comm, dist_realTreePathPushoutInl_inr]

/-- Bridge distance formula between `inl u` and `inl v` when $[u, v]_{T_1}$ meets
$\mathrm{range}(f_1)$. -/
theorem dist_realTreePathPushoutInl_inl_of_nonempty {u v : T₁}
    (h : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty) :
    dist (realTreePathPushoutInl f₁ f₂ u) (realTreePathPushoutInl f₁ f₂ v) =
      dist u (realTreePathGate f₁ u : T₁) +
        dist (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u))
          (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ v)) +
        dist (realTreePathGate f₁ v : T₁) v := by
  change modelDist f₁ Fact.out f₂ (normSum f₁ Fact.out f₂ (Sum.inl u))
    (normSum f₁ Fact.out f₂ (Sum.inl v)) = _
  dsimp only [normSum]
  by_cases hu : u ∈ Set.range f₁ <;> by_cases hv : v ∈ Set.range f₁
  · simp only [hu, hv, ↓reduceDIte]
    have hgu : realTreePathGate f₁ u = ⟨u, hu⟩ := realTreeGate_eq_of_mem _ _ _ hu
    have hgv : realTreePathGate f₁ v = ⟨v, hv⟩ := realTreeGate_eq_of_mem _ _ _ hv
    rw [hgu, hgv]
    simp [modelDist]
  · simp only [hu, hv, ↓reduceDIte]
    have hgu : realTreePathGate f₁ u = ⟨u, hu⟩ := realTreeGate_eq_of_mem _ _ _ hu
    rw [hgu]
    dsimp only [modelDist, inlInrDist]
    linarith [dist_self u, dist_comm v (realTreePathGate f₁ v : T₁),
      dist_comm (realTreePushoutTransition f₁ Fact.out f₂ ⟨u, hu⟩)
        (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ v))]
  · simp only [hu, hv, ↓reduceDIte]
    have hgv : realTreePathGate f₁ v = ⟨v, hv⟩ := realTreeGate_eq_of_mem _ _ _ hv
    rw [hgv]
    dsimp only [modelDist, inlInrDist]
    simp
  · simp only [hu, hv, ↓reduceDIte]
    exact inlInlDist_of_nonempty f₁ Fact.out f₂ h

/-- Same-branch distance formula between `inl u` and `inl v` when $[u, v]_{T_1}$ is disjoint from
$\mathrm{range}(f_1)$. -/
theorem dist_realTreePathPushoutInl_inl_of_disjoint {u v : T₁}
    (h : ¬ (metricSegment T₁ u v ∩ Set.range f₁).Nonempty) :
    dist (realTreePathPushoutInl f₁ f₂ u) (realTreePathPushoutInl f₁ f₂ v) = dist u v := by
  have hu : u ∉ Set.range f₁ := fun huA ↦ h ⟨u, left_mem_metricSegment u v, huA⟩
  have hv : v ∉ Set.range f₁ := fun hvA ↦ h ⟨v, right_mem_metricSegment u v, hvA⟩
  change modelDist f₁ Fact.out f₂ (normSum f₁ Fact.out f₂ (Sum.inl u))
    (normSum f₁ Fact.out f₂ (Sum.inl v)) = dist u v
  dsimp only [normSum]
  simp only [hu, hv, ↓reduceDIte]
  exact inlInlDist_of_disjoint f₁ Fact.out f₂ h

/-- Distance between `inl u` and `inl v` in `RealTreePathPushout f₁ f₂` for all $u, v \in T_1$. -/
theorem dist_realTreePathPushoutInl_inl (u v : T₁)
    [Decidable (metricSegment T₁ u v ∩ Set.range f₁).Nonempty] :
    dist (realTreePathPushoutInl f₁ f₂ u) (realTreePathPushoutInl f₁ f₂ v) =
      if (metricSegment T₁ u v ∩ Set.range f₁).Nonempty then
        dist u (realTreePathGate f₁ u : T₁) +
          dist (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u))
            (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ v)) +
          dist (realTreePathGate f₁ v : T₁) v
      else
        dist u v := by
  by_cases h : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty
  · simp only [h, ↓reduceIte, dist_realTreePathPushoutInl_inl_of_nonempty f₁ f₂ h]
  · simp only [h, ↓reduceIte, dist_realTreePathPushoutInl_inl_of_disjoint f₁ f₂ h]

end MetricFormulas

/-! ### 3. Gromov $0$-Hyperbolicity and Geodesic Structure (`Metric.IsRealTree`) -/

section IsRealTreePushout

private noncomputable def modelProj₂ (f₁ : C(unitInterval, T₁)) (hf₁ : Function.Injective f₁)
    (f₂ : C(unitInterval, T₂)) : ↥(Set.range f₁)ᶜ ⊕ T₂ → T₂
  | Sum.inr y => y
  | Sum.inl u => realTreePushoutTransition f₁ hf₁ f₂ (realTreePathGate f₁ u.1)

private noncomputable def modelBranchExcess (f₁ : C(unitInterval, T₁)) :
    (↥(Set.range f₁)ᶜ ⊕ T₂) → (↥(Set.range f₁)ᶜ ⊕ T₂) → ℝ
  | Sum.inl u, Sum.inl v =>
    @ite _ ((metricSegment T₁ u.1 v.1 ∩ Set.range f₁).Nonempty) (Classical.dec _)
      0 (gromovProduct (realTreePathGate f₁ u.1 : T₁) u.1 v.1)
  | _, _ => 0

private lemma gromovProduct_inr_model (f₁ : C(unitInterval, T₁))
    [Fact (Function.Injective f₁)] (f₂ : C(unitInterval, T₂)) (y₀ : T₂)
    (p q : RealTreePathPushout f₁ f₂) :
    gromovProduct (realTreePathPushoutInr f₁ f₂ y₀) p q =
      gromovProduct y₀
        (modelProj₂ f₁ Fact.out f₂ (pushoutSumEquiv f₁ Fact.out f₂ p))
        (modelProj₂ f₁ Fact.out f₂ (pushoutSumEquiv f₁ Fact.out f₂ q)) +
      modelBranchExcess f₁
        (pushoutSumEquiv f₁ Fact.out f₂ p) (pushoutSumEquiv f₁ Fact.out f₂ q) := by
  rcases hp : pushoutSumEquiv f₁ Fact.out f₂ p with u | y₁ <;>
    rcases hq : pushoutSumEquiv f₁ Fact.out f₂ q with v | y₂
  · have hp_eq : p = realTreePathPushoutInl f₁ f₂ u.1 := by
      rw [← (pushoutSumEquiv f₁ Fact.out f₂).symm_apply_apply p, hp]; rfl
    have hq_eq : q = realTreePathPushoutInl f₁ f₂ v.1 := by
      rw [← (pushoutSumEquiv f₁ Fact.out f₂).symm_apply_apply q, hq]; rfl
    rw [hp_eq, hq_eq]
    dsimp only [modelProj₂, modelBranchExcess]
    by_cases huv : (metricSegment T₁ u.1 v.1 ∩ Set.range f₁).Nonempty
    · simp only [huv, ↓reduceIte, add_zero]
      rw [gromovProduct_eq, gromovProduct_eq,
        dist_realTreePathPushoutInr_inl, dist_realTreePathPushoutInr_inl,
        dist_realTreePathPushoutInl_inl_of_nonempty f₁ f₂ huv]
      linarith [dist_comm (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u.1)) y₀,
        dist_comm (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ v.1)) y₀,
        dist_comm (realTreePathGate f₁ v.1 : T₁) v.1]
    · simp only [huv, ↓reduceIte]
      have hgate : realTreePathGate f₁ u.1 = realTreePathGate f₁ v.1 :=
        realTreeGate_eq_of_disjoint_metricSegment _ _ _ huv
      rw [gromovProduct_eq, gromovProduct_eq, gromovProduct_eq,
        dist_realTreePathPushoutInr_inl, dist_realTreePathPushoutInr_inl,
        dist_realTreePathPushoutInl_inl_of_disjoint f₁ f₂ huv, hgate, dist_self]
      linarith [dist_comm (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ v.1)) y₀,
        dist_comm (realTreePathGate f₁ v.1 : T₁) u.1,
        dist_comm (realTreePathGate f₁ v.1 : T₁) v.1]
  · have hp_eq : p = realTreePathPushoutInl f₁ f₂ u.1 := by
      rw [← (pushoutSumEquiv f₁ Fact.out f₂).symm_apply_apply p, hp]; rfl
    have hq_eq : q = realTreePathPushoutInr f₁ f₂ y₂ := by
      rw [← (pushoutSumEquiv f₁ Fact.out f₂).symm_apply_apply q, hq]; rfl
    rw [hp_eq, hq_eq]
    dsimp only [modelProj₂, modelBranchExcess]
    rw [add_zero, gromovProduct_eq, gromovProduct_eq, dist_realTreePathPushoutInr_inl,
      dist_realTreePathPushoutInr_inr, dist_realTreePathPushoutInl_inr]
    linarith [dist_comm (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u.1)) y₀]
  · have hp_eq : p = realTreePathPushoutInr f₁ f₂ y₁ := by
      rw [← (pushoutSumEquiv f₁ Fact.out f₂).symm_apply_apply p, hp]; rfl
    have hq_eq : q = realTreePathPushoutInl f₁ f₂ v.1 := by
      rw [← (pushoutSumEquiv f₁ Fact.out f₂).symm_apply_apply q, hq]; rfl
    rw [hp_eq, hq_eq]
    dsimp only [modelProj₂, modelBranchExcess]
    rw [add_zero, gromovProduct_eq, gromovProduct_eq, dist_realTreePathPushoutInr_inr,
      dist_realTreePathPushoutInr_inl, dist_realTreePathPushoutInr_inl]
    linarith [dist_comm (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ v.1)) y₀,
      dist_comm (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ v.1)) y₁]
  · have hp_eq : p = realTreePathPushoutInr f₁ f₂ y₁ := by
      rw [← (pushoutSumEquiv f₁ Fact.out f₂).symm_apply_apply p, hp]; rfl
    have hq_eq : q = realTreePathPushoutInr f₁ f₂ y₂ := by
      rw [← (pushoutSumEquiv f₁ Fact.out f₂).symm_apply_apply q, hq]; rfl
    rw [hp_eq, hq_eq]
    dsimp only [modelProj₂, modelBranchExcess]
    rw [add_zero, gromovProduct_eq, gromovProduct_eq, dist_realTreePathPushoutInr_inr,
      dist_realTreePathPushoutInr_inr, dist_realTreePathPushoutInr_inr]

private lemma isGromovHyperbolicWith_zero_pushout [IsRealTree T₂] (f₁ : C(unitInterval, T₁))
    [Fact (Function.Injective f₁)] (f₂ : C(unitInterval, T₂)) :
    IsGromovHyperbolicWith 0 (RealTreePathPushout f₁ f₂) := by
  let y₀ : T₂ := f₂ 0
  let e := pushoutSumEquiv f₁ Fact.out f₂
  let π₂ := modelProj₂ f₁ Fact.out f₂
  have hnonneg : ∀ p q : RealTreePathPushout f₁ f₂,
      gromovProduct y₀ (π₂ (e p)) (π₂ (e q)) ≤
        gromovProduct (realTreePathPushoutInr f₁ f₂ y₀) p q := fun p q ↦ by
    rw [gromovProduct_inr_model]
    rcases e p with u | _ <;> rcases e q with v | _
    · dsimp only [modelBranchExcess]
      split_ifs
      · linarith
      · linarith [gromovProduct_nonneg (realTreePathGate f₁ u.1 : T₁) u.1 v.1]
    · dsimp only [modelBranchExcess]; linarith
    · dsimp only [modelBranchExcess]; linarith
    · dsimp only [modelBranchExcess]; linarith
  have heq_of_not_same : ∀ {a b : RealTreePathPushout f₁ f₂},
      (¬ ∃ u v : ↥(Set.range f₁)ᶜ,
        e a = Sum.inl u ∧ e b = Sum.inl v ∧
          ¬ (metricSegment T₁ u.1 v.1 ∩ Set.range f₁).Nonempty) →
      gromovProduct (realTreePathPushoutInr f₁ f₂ y₀) a b =
        gromovProduct y₀ (π₂ (e a)) (π₂ (e b)) := fun {a b} hnot ↦ by
    rw [gromovProduct_inr_model]
    rcases ha : e a with u | _ <;> rcases hb : e b with v | _
    · have hinter : (metricSegment T₁ u.1 v.1 ∩ Set.range f₁).Nonempty :=
        Classical.not_not.mp fun hdisj ↦ hnot ⟨u, v, ha, hb, hdisj⟩
      dsimp only [modelBranchExcess]
      simp only [hinter, ↓reduceIte, add_zero]
      rfl
    · dsimp only [modelBranchExcess]; exact add_zero _
    · dsimp only [modelBranchExcess]; exact add_zero _
    · dsimp only [modelBranchExcess]; exact add_zero _
  simpa only [mul_zero] using
    IsGromovHyperbolicWith.of_basepoint le_rfl (realTreePathPushoutInr f₁ f₂ y₀) fun p q r ↦ by
      rw [sub_zero]
      have hT₂ := IsRealTree.min_le_gromovProduct y₀ (π₂ (e p)) (π₂ (e q)) (π₂ (e r))
      by_cases hsame_pq : ∃ u v : ↥(Set.range f₁)ᶜ,
          e p = Sum.inl u ∧ e q = Sum.inl v ∧ ¬ (metricSegment T₁ u.1 v.1 ∩ Set.range f₁).Nonempty
      · by_cases hsame_qr : ∃ v' w : ↥(Set.range f₁)ᶜ,
            e q = Sum.inl v' ∧ e r = Sum.inl w ∧
              ¬ (metricSegment T₁ v'.1 w.1 ∩ Set.range f₁).Nonempty
        · obtain ⟨u, v, hp, hq, huv⟩ := hsame_pq
          obtain ⟨v', w, hq', hr, hvw⟩ := hsame_qr
          have hvv' : v = v' := Sum.inl.inj (hq.symm.trans hq')
          subst hvv'
          have huw : ¬ (metricSegment T₁ u.1 w.1 ∩ Set.range f₁).Nonempty :=
            disjoint_trans huv hvw
          have hgu : realTreePathGate f₁ u.1 = realTreePathGate f₁ v.1 :=
            realTreeGate_eq_of_disjoint_metricSegment _ _ _ huv
          have hgw : realTreePathGate f₁ v.1 = realTreePathGate f₁ w.1 :=
            realTreeGate_eq_of_disjoint_metricSegment _ _ _ hvw
          have h1 := gromovProduct_inr_model f₁ f₂ y₀ p q
          have h2 := gromovProduct_inr_model f₁ f₂ y₀ q r
          have h3 := gromovProduct_inr_model f₁ f₂ y₀ p r
          rw [hp, hq] at h1
          rw [hq, hr] at h2
          rw [hp, hr] at h3
          dsimp only [π₂, modelProj₂, modelBranchExcess] at h1 h2 h3
          simp only [huv, hvw, huw, ↓reduceIte] at h1 h2 h3
          rw [hgu] at h1 h3
          rw [← hgw] at h2 h3
          have hT₁ := IsRealTree.min_le_gromovProduct
            (realTreePathGate f₁ v.1 : T₁) u.1 v.1 w.1
          rcases min_le_iff.mp hT₁ with hle | hle
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_right _ _).trans (by linarith)
        · obtain ⟨u, v, hp, hq, huv⟩ := hsame_pq
          have hgu : realTreePathGate f₁ u.1 = realTreePathGate f₁ v.1 :=
            realTreeGate_eq_of_disjoint_metricSegment _ _ _ huv
          have hπpq : π₂ (e p) = π₂ (e q) := by
            rw [hp, hq]; dsimp only [π₂, modelProj₂]; rw [hgu]
          have hqr_eq := heq_of_not_same hsame_qr
          exact (min_le_right _ _).trans
            ((hqr_eq.trans (by rw [hπpq])).trans_le (hnonneg p r))
      · by_cases hsame_qr : ∃ v' w : ↥(Set.range f₁)ᶜ,
            e q = Sum.inl v' ∧ e r = Sum.inl w ∧
              ¬ (metricSegment T₁ v'.1 w.1 ∩ Set.range f₁).Nonempty
        · obtain ⟨v, w, hq, hr, hvw⟩ := hsame_qr
          have hgw : realTreePathGate f₁ v.1 = realTreePathGate f₁ w.1 :=
            realTreeGate_eq_of_disjoint_metricSegment _ _ _ hvw
          have hπqr : π₂ (e q) = π₂ (e r) := by
            rw [hq, hr]; dsimp only [π₂, modelProj₂]; rw [hgw]
          have hpq_eq := heq_of_not_same hsame_pq
          exact (min_le_left _ _).trans
            ((hpq_eq.trans (by rw [hπqr])).trans_le (hnonneg p r))
        · rw [heq_of_not_same hsame_pq, heq_of_not_same hsame_qr]
          exact hT₂.trans (hnonneg p r)

private lemma exists_isGeodesicSegment_concat {X : Type*} [MetricSpace X] {x m z : X}
    (hm : m ∈ metricSegment X x z)
    (h₁ : ∃ γ₁ : ℝ → X, TauCeti.IsGeodesicSegment γ₁ x m)
    (h₂ : ∃ γ₂ : ℝ → X, TauCeti.IsGeodesicSegment γ₂ m z) :
    ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x z := by
  obtain ⟨γ₁, hγ₁⟩ := h₁
  obtain ⟨γ₂, hγ₂⟩ := h₂
  by_cases hxm : dist x m = 0
  · exact ⟨γ₂, (dist_eq_zero.mp hxm).symm ▸ hγ₂⟩
  · by_cases hmz : dist m z = 0
    · exact ⟨γ₁, dist_eq_zero.mp hmz ▸ hγ₁⟩
    · have hL₁ : 0 < dist x m := lt_of_le_of_ne dist_nonneg (Ne.symm hxm)
      have hL₂ : 0 < dist m z := lt_of_le_of_ne dist_nonneg (Ne.symm hmz)
      have hsum : dist x m + dist m z = dist x z := mem_metricSegment_iff.mp hm
      have hL : 0 < dist x z := by linarith
      let α : ℝ := dist x m / dist x z
      have hα_pos : 0 < α := div_pos hL₁ hL
      have hα_lt : α < 1 := (div_lt_one hL).mpr (by linarith)
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
      have hαL : α * dist x z = dist x m := div_mul_cancel₀ _ hL.ne'
      have h1αL : (1 - α) * dist x z = dist m z := by linarith
      classical
      let γ : ℝ → X := fun t ↦ if t ≤ α then γ₁ (t / α) else γ₂ ((t - α) / (1 - α))
      have hγ0 : γ 0 = x := by
        dsimp only [γ]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hα_pos.le).elim, zero_div, hγ₁.source]
      have hγ1 : γ 1 = z := by
        dsimp only [γ]
        rw [ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge h hα_lt).elim,
          div_self h1α_pos.ne', hγ₂.target]
      refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le hγ0 hγ1 fun s hs t ht hst ↦ ?_⟩
      dsimp only [γ]
      by_cases htα : t ≤ α
      · have hsα : s ≤ α := hst.trans htα
        rw [ite_eq_left_iff.mpr fun h ↦ (h hsα).elim,
          ite_eq_left_iff.mpr fun h ↦ (h htα).elim,
          hγ₁.dist_eq (s / α) ⟨div_nonneg hs.1 hα_pos.le, (div_le_one hα_pos).mpr hsα⟩
            (t / α) ⟨div_nonneg ht.1 hα_pos.le, (div_le_one hα_pos).mpr htα⟩,
          show |s / α - t / α| = (t - s) / α by
            rw [← sub_div, abs_div, abs_of_pos hα_pos, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hst)],
          div_mul_eq_mul_div, ← hαL]
        exact le_of_eq (by field_simp [hα_pos.ne'])
      · by_cases hsα : s ≤ α
        · have ht_gt : α < t := lt_of_not_ge htα
          rw [ite_eq_left_iff.mpr fun h ↦ (h hsα).elim,
            ite_eq_right_iff.mpr fun h ↦ (htα h).elim]
          have hd1 : dist (γ₁ (s / α)) m = (α - s) * dist x z := by
            rw [← hγ₁.target,
              hγ₁.dist_eq (s / α) ⟨div_nonneg hs.1 hα_pos.le, (div_le_one hα_pos).mpr hsα⟩
                1 ⟨zero_le_one, le_rfl⟩,
              show |s / α - 1| = (α - s) / α by
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hα_pos).mpr hsα))]
                field_simp [hα_pos.ne'],
              div_mul_eq_mul_div, ← hαL]
            field_simp [hα_pos.ne']
          have hd2 : dist m (γ₂ ((t - α) / (1 - α))) = (t - α) * dist x z := by
            rw [← hγ₂.source,
              hγ₂.dist_eq 0 ⟨le_rfl, zero_le_one⟩
                ((t - α) / (1 - α)) ⟨div_nonneg (sub_nonneg.mpr ht_gt.le) h1α_pos.le,
                  (div_le_one h1α_pos).mpr (by linarith [ht.2])⟩,
              zero_sub, abs_neg,
              abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht_gt.le) h1α_pos.le),
              div_mul_eq_mul_div, ← h1αL]
            field_simp [h1α_pos.ne']
          linarith [dist_triangle (γ₁ (s / α)) m (γ₂ ((t - α) / (1 - α)))]
        · have hs_gt : α < s := lt_of_not_ge hsα
          have ht_gt : α < t := lt_of_not_ge htα
          rw [ite_eq_right_iff.mpr fun h ↦ (hsα h).elim,
            ite_eq_right_iff.mpr fun h ↦ (htα h).elim,
            hγ₂.dist_eq ((s - α) / (1 - α))
                ⟨div_nonneg (sub_nonneg.mpr hs_gt.le) h1α_pos.le,
                  (div_le_one h1α_pos).mpr (by linarith [hs.2])⟩
              ((t - α) / (1 - α))
                ⟨div_nonneg (sub_nonneg.mpr ht_gt.le) h1α_pos.le,
                  (div_le_one h1α_pos).mpr (by linarith [ht.2])⟩,
            show |(s - α) / (1 - α) - (t - α) / (1 - α)| = (t - s) / (1 - α) by
              rw [← sub_div, show (s - α) - (t - α) = s - t by ring, abs_div,
                abs_of_pos h1α_pos, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)],
            div_mul_eq_mul_div, ← h1αL]
          exact le_of_eq (by field_simp [h1α_pos.ne'])

private lemma exists_isGeodesicSegment_of_isometryOn_segment {X : Type*} [MetricSpace X]
    {g : T₁ → X} {u v : T₁}
    (hiso : ∀ z₁ ∈ metricSegment T₁ u v, ∀ z₂ ∈ metricSegment T₁ u v,
      dist (g z₁) (g z₂) = dist z₁ z₂) :
    ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ (g u) (g v) := by
  obtain ⟨γ₀, hγ₀⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u v
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  refine ⟨fun t ↦ g (γ₀ (clamp t)), ?_, ?_, fun s hs t ht ↦ ?_⟩
  · change g (γ₀ (max 0 (min 1 0))) = g u
    rw [min_eq_right zero_le_one, max_self, hγ₀.source]
  · change g (γ₀ (max 0 (min 1 1))) = g v
    rw [min_self, max_eq_right zero_le_one, hγ₀.target]
  · have hs' : clamp s = s := by dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have ht' : clamp t = t := by dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
    rw [hs', ht', hiso _ (hγ₀.apply_mem_metricSegment hs) _ (hγ₀.apply_mem_metricSegment ht),
      hiso u (left_mem_metricSegment u v) v (right_mem_metricSegment u v),
      hγ₀.dist_eq s hs t ht]

private lemma dist_inl_eq_on_entry_segment (f₁ : C(unitInterval, T₁))
    [Fact (Function.Injective f₁)] (f₂ : C(unitInterval, T₂)) (u : T₁)
    {z₁ z₂ : T₁} (hz₁ : z₁ ∈ metricSegment T₁ u (realTreePathGate f₁ u : T₁))
    (hz₂ : z₂ ∈ metricSegment T₁ u (realTreePathGate f₁ u : T₁)) :
    dist (realTreePathPushoutInl f₁ f₂ z₁) (realTreePathPushoutInl f₁ f₂ z₂) = dist z₁ z₂ := by
  let a := realTreePathGate f₁ u
  have hg_eq : ∀ z ∈ metricSegment T₁ u (a : T₁), realTreePathGate f₁ z = a := fun z hz ↦ by
    rw [eq_comm, realTreePathGate_def, eq_realTreeGate_iff]
    intro y hy
    have huy : dist u y = dist u (a : T₁) + dist (a : T₁) y := by
      dsimp only [a]
      rw [realTreePathGate_def]
      exact dist_eq_dist_add_dist_realTreeGate _ _ _ u hy
    have hz_eq := mem_metricSegment_iff.mp hz
    exact mem_metricSegment_iff.mpr
      (by linarith [dist_triangle z (a : T₁) y, dist_triangle u z y])
  by_cases hinter : (metricSegment T₁ z₁ z₂ ∩ Set.range f₁).Nonempty
  · rw [dist_realTreePathPushoutInl_inl_of_nonempty f₁ f₂ hinter]
    obtain ⟨w, hw_seg, hwA⟩ := hinter
    have hw_ua : w ∈ metricSegment T₁ u (a : T₁) :=
      (PaperLib.Metric.isRealSubtree_metricSegment u (a : T₁)).2 z₁ hz₁ z₂ hz₂ hw_seg
    have hwa : w = (a : T₁) := Set.mem_singleton_iff.mp
      ((metricSegment_realTreeGate_inter_eq_singleton _ _ _ u) ▸ ⟨hw_ua, hwA⟩)
    rw [hwa] at hw_seg
    rw [hg_eq z₁ hz₁, hg_eq z₂ hz₂, dist_self]
    have hz₁_eq : dist u z₁ + dist z₁ (a : T₁) = dist u (a : T₁) := mem_metricSegment_iff.mp hz₁
    have hz₂_eq : dist u z₂ + dist z₂ (a : T₁) = dist u (a : T₁) := mem_metricSegment_iff.mp hz₂
    have hw_eq : dist z₁ (a : T₁) + dist (a : T₁) z₂ = dist z₁ z₂ :=
      mem_metricSegment_iff.mp hw_seg
    have hcases : z₁ = (a : T₁) ∨ z₂ = (a : T₁) := by
      rcases le_max_iff.mp (IsRealTree.four_point_ineq u (a : T₁) z₁ z₂) with h1 | h2
      · exact Or.inl (dist_eq_zero.mp (by
          linarith [dist_comm (a : T₁) z₂, (dist_nonneg : 0 ≤ dist z₁ (a : T₁))]))
      · exact Or.inr (dist_eq_zero.mp (by
          linarith [dist_comm (a : T₁) z₁, dist_comm (a : T₁) z₂,
            (dist_nonneg : 0 ≤ dist z₂ (a : T₁))]))
    rcases hcases with rfl | rfl
    · simp [dist_comm]
    · simp
  · exact dist_realTreePathPushoutInl_inl_of_disjoint f₁ f₂ hinter

private lemma exists_isGeodesicSegment_pushout [IsRealTree T₂] (f₁ : C(unitInterval, T₁))
    [Fact (Function.Injective f₁)] (f₂ : C(unitInterval, T₂))
    (p q : RealTreePathPushout f₁ f₂) :
    ∃ γ : ℝ → RealTreePathPushout f₁ f₂, TauCeti.IsGeodesicSegment γ p q := by
  have hinr_inr : ∀ y₁ y₂ : T₂,
      ∃ γ : ℝ → RealTreePathPushout f₁ f₂,
        TauCeti.IsGeodesicSegment γ
          (realTreePathPushoutInr f₁ f₂ y₁) (realTreePathPushoutInr f₁ f₂ y₂) := fun y₁ y₂ ↦ by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y₁ y₂
    exact ⟨_, hγ.comp_isometry (isometry_realTreePathPushoutInr f₁ f₂)⟩
  have hinl_gate : ∀ u : T₁,
      ∃ γ : ℝ → RealTreePathPushout f₁ f₂,
        TauCeti.IsGeodesicSegment γ (realTreePathPushoutInl f₁ f₂ u)
          (realTreePathPushoutInr f₁ f₂
            (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u))) := fun u ↦ by
    rw [← realTreePathPushoutInl_eq_inr_transition f₁ Fact.out f₂ (realTreePathGate f₁ u)]
    exact exists_isGeodesicSegment_of_isometryOn_segment fun _ hz₁ _ hz₂ ↦
      dist_inl_eq_on_entry_segment f₁ f₂ u hz₁ hz₂
  have hinl_inr : ∀ (u : T₁) (y : T₂),
      ∃ γ : ℝ → RealTreePathPushout f₁ f₂,
        TauCeti.IsGeodesicSegment γ
          (realTreePathPushoutInl f₁ f₂ u) (realTreePathPushoutInr f₁ f₂ y) := fun u y ↦ by
    refine exists_isGeodesicSegment_concat
      (m := realTreePathPushoutInr f₁ f₂
        (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u))) ?_
      (hinl_gate u) (hinr_inr _ y)
    rw [mem_metricSegment_iff, dist_realTreePathPushoutInl_inr,
      dist_realTreePathPushoutInr_inr, dist_realTreePathPushoutInl_inr, dist_self, add_zero]
  have hsymm : ∀ {a b : RealTreePathPushout f₁ f₂},
      (∃ γ : ℝ → RealTreePathPushout f₁ f₂, TauCeti.IsGeodesicSegment γ a b) →
      ∃ γ : ℝ → RealTreePathPushout f₁ f₂, TauCeti.IsGeodesicSegment γ b a :=
    fun ⟨_, hγ⟩ ↦ ⟨_, hγ.reverse⟩
  rcases RealTreePathPushout.eq_inl_or_inr p with ⟨u, rfl⟩ | ⟨y₁, rfl⟩ <;>
    rcases RealTreePathPushout.eq_inl_or_inr q with ⟨v, rfl⟩ | ⟨y₂, rfl⟩
  · by_cases hinter : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty
    · refine exists_isGeodesicSegment_concat
        (m := realTreePathPushoutInr f₁ f₂
          (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u))) ?_
        (hinl_gate u) (hsymm (hinl_inr v _))
      rw [mem_metricSegment_iff, dist_realTreePathPushoutInl_inr, dist_self, add_zero,
        dist_realTreePathPushoutInr_inl,
        dist_realTreePathPushoutInl_inl_of_nonempty f₁ f₂ hinter]
      linarith [dist_comm (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ v))
          (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u)),
        dist_comm v (realTreePathGate f₁ v : T₁)]
    · refine exists_isGeodesicSegment_of_isometryOn_segment fun z₁ hz₁ z₂ hz₂ ↦ ?_
      have hdisj : ¬ (metricSegment T₁ z₁ z₂ ∩ Set.range f₁).Nonempty := by
        rintro ⟨w, hw, hwA⟩
        exact hinter ⟨w, (PaperLib.Metric.isRealSubtree_metricSegment u v).2 z₁ hz₁ z₂ hz₂ hw, hwA⟩
      exact dist_realTreePathPushoutInl_inl_of_disjoint f₁ f₂ hdisj
  · exact hinl_inr u y₂
  · exact hsymm (hinl_inr v y₁)
  · exact hinr_inr y₁ y₂

/-- `Metric.RealTreePathPushout f₁ f₂` is an $\mathbb{R}$-tree (`Metric.IsRealTree`) whenever
$T_1, T_2$ are $\mathbb{R}$-trees and $f_1$ is injective. -/
instance instIsRealTreeRealTreePathPushout [IsRealTree T₂]
    (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) [Fact (Function.Injective f₁)] :
    IsRealTree (RealTreePathPushout f₁ f₂) where
  exists_isGeodesicSegment := exists_isGeodesicSegment_pushout f₁ f₂
  isGromovHyperbolicWith_zero := isGromovHyperbolicWith_zero_pushout f₁ f₂

end IsRealTreePushout

/-! ### 4. Quotient Topology Coincidence, Universal Property, and Compactness -/

section PushoutTopology

variable (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) [Fact (Function.Injective f₁)]

/-- Continuity of `Metric.realTreePathPushoutInr`. -/
theorem continuous_realTreePathPushoutInr : Continuous (realTreePathPushoutInr f₁ f₂) :=
  (isometry_realTreePathPushoutInr f₁ f₂).continuous

/-- Continuity of `Metric.realTreePathPushoutInl` into the $d_P$-metric topology. -/
theorem continuous_realTreePathPushoutInl : Continuous (realTreePathPushoutInl f₁ f₂) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  by_cases hu₀ : u₀ ∈ Set.range f₁
  · let φ := realTreePushoutTransition f₁ Fact.out f₂
    have hcont : Continuous (fun u : T₁ ↦ φ (realTreePathGate f₁ u)) :=
      φ.continuous.comp (continuous_realTreePathGate f₁)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (ε / 2) (by positivity)
    refine ⟨min (ε / 2) δ₁, lt_min (by positivity) hδ₁_pos, fun u hu ↦ ?_⟩
    have hgu₀ : realTreePathGate f₁ u₀ = ⟨u₀, hu₀⟩ := realTreeGate_eq_of_mem _ _ _ hu₀
    rw [realTreePathPushoutInl_eq_inr_transition f₁ Fact.out f₂ ⟨u₀, hu₀⟩,
      dist_realTreePathPushoutInl_inr]
    have h1 : dist u (realTreePathGate f₁ u : T₁) ≤ dist u u₀ :=
      dist_realTreeGate_le _ _ _ u hu₀
    have h2 : dist (φ (realTreePathGate f₁ u)) (φ ⟨u₀, hu₀⟩) < ε / 2 := by
      rw [← hgu₀]
      exact hδ₁ (hu.trans_le (min_le_right _ _))
    have h3 : dist u u₀ < ε / 2 := hu.trans_le (min_le_left _ _)
    linarith
  · have hr₀ : 0 < dist u₀ (realTreePathGate f₁ u₀ : T₁) :=
      dist_realTreeGate_pos_of_notMem _ _ _ hu₀
    refine ⟨min ε (dist u₀ (realTreePathGate f₁ u₀ : T₁)), lt_min hε hr₀, fun u hu ↦ ?_⟩
    have hdisj : ¬ (metricSegment T₁ u u₀ ∩ Set.range f₁).Nonempty := by
      rintro ⟨z, hz_seg, hzA⟩
      have h1 := mem_metricSegment_iff.mp hz_seg
      have h2 : dist u₀ (realTreePathGate f₁ u₀ : T₁) ≤ dist u₀ z := by
        rw [realTreePathGate_def]
        exact dist_realTreeGate_le _ _ _ u₀ hzA
      have h3 : dist u u₀ < dist u₀ (realTreePathGate f₁ u₀ : T₁) :=
        hu.trans_le (min_le_right _ _)
      linarith [dist_comm u₀ z, (dist_nonneg : 0 ≤ dist u z)]
    rw [dist_realTreePathPushoutInl_inl_of_disjoint f₁ f₂ hdisj]
    exact hu.trans_le (min_le_left _ _)

/-- **Quotient map theorem**: the canonical projection
$\mathrm{Sum.elim}\,j_1\,j_2 \colon T_1 \oplus T_2 \to \mathrm{RealTreePathPushout}\,f_1\,f_2$
is a topological quotient map with respect to the $d_P$-metric topology. -/
theorem isQuotientMap_sumElim_realTreePathPushout :
    Topology.IsQuotientMap
      (Sum.elim (realTreePathPushoutInl f₁ f₂) (realTreePathPushoutInr f₁ f₂)) := by
  let q := Sum.elim (realTreePathPushoutInl f₁ f₂) (realTreePathPushoutInr f₁ f₂)
  have hq_surj : Function.Surjective q := fun z ↦ by
    rcases RealTreePathPushout.eq_inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  have hq_cont : Continuous q :=
    (continuous_realTreePathPushoutInl f₁ f₂).sumElim (continuous_realTreePathPushoutInr f₁ f₂)
  rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
  refine ⟨fun U ↦ ⟨fun hpre ↦ ?_, fun hU ↦ hU.preimage hq_cont⟩, hq_surj⟩
  have hU₁ : IsOpen (realTreePathPushoutInl f₁ f₂ ⁻¹' U) :=
    hpre.preimage continuous_inl
  have hU₂ : IsOpen (realTreePathPushoutInr f₁ f₂ ⁻¹' U) :=
    hpre.preimage continuous_inr
  rw [Metric.isOpen_iff]
  intro p hp
  let e := pushoutSumEquiv f₁ Fact.out f₂
  rcases hep : e p with u | y₀
  · have hp_eq : p = realTreePathPushoutInl f₁ f₂ u.1 := by
      rw [← e.symm_apply_apply p, hep]; rfl
    rw [hp_eq] at hp ⊢
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hU₁ u.1 hp
    have hr₀ : 0 < dist u.1 (realTreePathGate f₁ u.1 : T₁) :=
      dist_realTreeGate_pos_of_notMem _ _ _ u.2
    refine ⟨min δ₁ (dist u.1 (realTreePathGate f₁ u.1 : T₁)), lt_min hδ₁_pos hr₀, fun z hz ↦ ?_⟩
    rw [mem_ball] at hz
    rcases hez : e z with v | y
    · have hz_eq : z = realTreePathPushoutInl f₁ f₂ v.1 := by
        rw [← e.symm_apply_apply z, hez]; rfl
      rw [hz_eq] at hz ⊢
      by_cases hinter : (metricSegment T₁ v.1 u.1 ∩ Set.range f₁).Nonempty
      · exfalso
        rw [dist_realTreePathPushoutInl_inl_of_nonempty f₁ f₂ hinter] at hz
        have hlt : dist u.1 (realTreePathGate f₁ u.1 : T₁) <
            dist u.1 (realTreePathGate f₁ u.1 : T₁) := by
          linarith [hz.trans_le (min_le_right _ _),
            dist_comm (realTreePathGate f₁ u.1 : T₁) u.1,
            (dist_nonneg : 0 ≤ dist v.1 (realTreePathGate f₁ v.1 : T₁)),
            (dist_nonneg : 0 ≤ dist (realTreePushoutTransition f₁ Fact.out f₂
              (realTreePathGate f₁ v.1))
              (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u.1)))]
        exact lt_irrefl _ hlt
      · rw [dist_realTreePathPushoutInl_inl_of_disjoint f₁ f₂ hinter] at hz
        exact hδ₁ (mem_ball.mpr (hz.trans_le (min_le_left _ _)))
    · exfalso
      have hz_eq : z = realTreePathPushoutInr f₁ f₂ y := by
        rw [← e.symm_apply_apply z, hez]; rfl
      rw [hz_eq, dist_realTreePathPushoutInr_inl] at hz
      have hlt : dist u.1 (realTreePathGate f₁ u.1 : T₁) <
          dist u.1 (realTreePathGate f₁ u.1 : T₁) := by
        linarith [hz.trans_le (min_le_right _ _),
          (dist_nonneg : 0 ≤ dist
            (realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u.1)) y)]
      exact lt_irrefl _ hlt
  · have hp_eq : p = realTreePathPushoutInr f₁ f₂ y₀ := by
      rw [← e.symm_apply_apply p, hep]; rfl
    rw [hp_eq] at hp ⊢
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hU₂ y₀ hp
    let φ := realTreePushoutTransition f₁ Fact.out f₂
    have : CompactSpace ↥(Set.range f₁) :=
      isCompact_iff_compactSpace.mp (isCompact_range f₁.continuous)
    have hlocal : ∀ a : ↥(Set.range f₁), ∃ (V : Set ↥(Set.range f₁)) (ρ : ℝ),
        IsOpen V ∧ a ∈ V ∧ 0 < ρ ∧
          ∀ u : T₁, realTreePathGate f₁ u ∈ V →
            dist (realTreePathPushoutInl f₁ f₂ u) (realTreePathPushoutInr f₁ f₂ y₀) < ρ →
            u ∈ realTreePathPushoutInl f₁ f₂ ⁻¹' U := by
      intro a
      by_cases hφa : φ a = y₀
      · have haU : a.1 ∈ realTreePathPushoutInl f₁ f₂ ⁻¹' U := by
          change realTreePathPushoutInl f₁ f₂ a.1 ∈ U
          rw [realTreePathPushoutInl_eq_inr_transition f₁ Fact.out f₂ a, hφa]
          exact hp
        obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU₁ a.1 haU
        refine ⟨{b | dist b.1 a.1 < r / 2}, r / 2,
          isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const,
          by simp [hr_pos], half_pos hr_pos, fun u huV hdu ↦ hrU (mem_ball.mpr ?_)⟩
        rw [dist_realTreePathPushoutInl_inr] at hdu
        have hu_gate : dist u (realTreePathGate f₁ u : T₁) < r / 2 := by
          linarith [(dist_nonneg : 0 ≤ dist (φ (realTreePathGate f₁ u)) y₀)]
        have hb : dist (realTreePathGate f₁ u : T₁) a.1 < r / 2 := huV
        linarith [dist_triangle u (realTreePathGate f₁ u : T₁) a.1]
      · let r : ℝ := dist (φ a) y₀ / 2
        have hr_pos : 0 < r := half_pos (dist_pos.mpr hφa)
        refine ⟨{b | r < dist (φ b) y₀}, r,
          isOpen_lt continuous_const (φ.continuous.dist continuous_const),
          by dsimp [r]; linarith [dist_pos.mpr hφa], hr_pos, fun u huV hdu ↦ ?_⟩
        exfalso
        rw [dist_realTreePathPushoutInl_inr] at hdu
        have hb : r < dist (φ (realTreePathGate f₁ u)) y₀ := huV
        linarith [(dist_nonneg : 0 ≤ dist u (realTreePathGate f₁ u : T₁))]
    choose V ρ hV_open haV hρ_pos hV_sub using hlocal
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
      fun a _ ↦ Set.mem_iUnion.mpr ⟨a, haV a⟩
    classical
    let a₀ : ↥(Set.range f₁) := ⟨f₁ 0, Set.mem_range_self 0⟩
    let s' : Finset ↥(Set.range f₁) := insert a₀ s
    let ρ_min : ℝ := s'.inf' (Finset.insert_nonempty _ _) ρ
    have hρ_min_pos : 0 < ρ_min :=
      (Finset.lt_inf'_iff _).mpr fun a _ ↦ hρ_pos a
    refine ⟨min δ₂ ρ_min, lt_min hδ₂_pos hρ_min_pos, fun z hz ↦ ?_⟩
    rw [mem_ball] at hz
    rcases RealTreePathPushout.eq_inl_or_inr z with ⟨u, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨a, ha_mem⟩ := Set.mem_iUnion.mp (hs_cov (Set.mem_univ (realTreePathGate f₁ u)))
      obtain ⟨has, huV⟩ := Set.mem_iUnion.mp ha_mem
      have hle : ρ_min ≤ ρ a :=
        Finset.inf'_le ρ (Finset.mem_insert_of_mem has)
      exact hV_sub a u huV ((hz.trans_le (min_le_right _ _)).trans_le hle)
    · rw [dist_realTreePathPushoutInr_inr] at hz
      exact hδ₂ (mem_ball.mpr (hz.trans_le (min_le_left _ _)))

/-- Compactness transfer: if $T_1$ and $T_2$ are compact, then `RealTreePathPushout f₁ f₂` is
compact. -/
instance instCompactSpaceRealTreePathPushout [CompactSpace T₁] [CompactSpace T₂] :
    CompactSpace (RealTreePathPushout f₁ f₂) := by
  refine ⟨?_⟩
  rw [← Set.range_eq_univ.mpr (isQuotientMap_sumElim_realTreePathPushout f₁ f₂).surjective]
  exact isCompact_range (isQuotientMap_sumElim_realTreePathPushout f₁ f₂).continuous

end PushoutTopology

namespace RealTreePathPushout

/-- The $d_P$-metric topology on `RealTreePathPushout f₁ f₂` equals the quotient pushout topology
coinduced from $T_1 \oplus T_2$. -/
theorem topologicalSpace_eq_quot
    (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) [Fact (Function.Injective f₁)] :
    (inferInstance : TopologicalSpace (RealTreePathPushout f₁ f₂)) =
      TopologicalSpace.coinduced (Quot.mk (RealTreePathPushoutStep f₁ f₂))
        instTopologicalSpaceSum := by
  have hq := (isQuotientMap_sumElim_realTreePathPushout f₁ f₂).eq_coinduced
  have hfun : Sum.elim (realTreePathPushoutInl f₁ f₂) (realTreePathPushoutInr f₁ f₂) =
      Quot.mk (RealTreePathPushoutStep f₁ f₂) := by
    ext s; cases s <;> rfl
  rwa [hfun] at hq

/-- **Universal property of `RealTreePathPushout`**: continuous maps $g_1 \in C(T_1, Z)$ and
$g_2 \in C(T_2, Z)$ agreeing along $(f_1, f_2)$ descend to a bundled continuous map
`RealTreePathPushout.desc f₁ f₂ g₁ g₂ hg : C(RealTreePathPushout f₁ f₂, Z)`. -/
@[expose]
def desc (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) [Fact (Function.Injective f₁)]
    {Z : Type*} [TopologicalSpace Z]
    (g₁ : C(T₁, Z)) (g₂ : C(T₂, Z)) (hg : ∀ t : unitInterval, g₁ (f₁ t) = g₂ (f₂ t)) :
    C(RealTreePathPushout f₁ f₂, Z) where
  toFun := Quot.lift (Sum.elim g₁ g₂) (by
    rintro a b h
    cases h with
    | glue t => exact hg t)
  continuous_toFun := by
    let F : RealTreePathPushout f₁ f₂ → Z := Quot.lift (Sum.elim g₁ g₂) (by
      rintro a b h
      cases h with
      | glue t => exact hg t)
    change Continuous F
    rw [(isQuotientMap_sumElim_realTreePathPushout f₁ f₂).continuous_iff]
    have hcomp : F ∘ Sum.elim (realTreePathPushoutInl f₁ f₂) (realTreePathPushoutInr f₁ f₂) =
        Sum.elim g₁ g₂ := by
      ext s; cases s <;> rfl
    rw [hcomp]
    exact g₁.continuous.sumElim g₂.continuous

/-- Evaluating `RealTreePathPushout.desc` on `realTreePathPushoutInl f₁ f₂ x` gives `g₁ x`. -/
@[simp, grind =]
theorem desc_inl (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂))
    [Fact (Function.Injective f₁)] {Z : Type*} [TopologicalSpace Z]
    (g₁ : C(T₁, Z)) (g₂ : C(T₂, Z)) (hg : ∀ t : unitInterval, g₁ (f₁ t) = g₂ (f₂ t)) (x : T₁) :
    desc f₁ f₂ g₁ g₂ hg (realTreePathPushoutInl f₁ f₂ x) = g₁ x := by
  rfl

/-- Evaluating `RealTreePathPushout.desc` on `realTreePathPushoutInr f₁ f₂ y` gives `g₂ y`. -/
@[simp, grind =]
theorem desc_inr (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂))
    [Fact (Function.Injective f₁)] {Z : Type*} [TopologicalSpace Z]
    (g₁ : C(T₁, Z)) (g₂ : C(T₂, Z)) (hg : ∀ t : unitInterval, g₁ (f₁ t) = g₂ (f₂ t)) (y : T₂) :
    desc f₁ f₂ g₁ g₂ hg (realTreePathPushoutInr f₁ f₂ y) = g₂ y := by
  rfl

/-- Uniqueness of maps out of `RealTreePathPushout f₁ f₂` determined on `inl` and `inr`. -/
theorem desc_unique (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂))
    [Fact (Function.Injective f₁)] {Z : Type*} [TopologicalSpace Z]
    (g₁ : C(T₁, Z)) (g₂ : C(T₂, Z)) (hg : ∀ t : unitInterval, g₁ (f₁ t) = g₂ (f₂ t))
    {h : C(RealTreePathPushout f₁ f₂, Z)}
    (hl : ∀ x : T₁, h (realTreePathPushoutInl f₁ f₂ x) = g₁ x)
    (hr : ∀ y : T₂, h (realTreePathPushoutInr f₁ f₂ y) = g₂ y) :
    h = desc f₁ f₂ g₁ g₂ hg := by
  ext z
  rcases RealTreePathPushout.eq_inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · simp [hl x]
  · simp [hr y]

end RealTreePathPushout

/-! ### 5. Canonical Gate-Collapsing $1$-Lipschitz Monotone Retraction -/

section PushoutRetractions

variable (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) [Fact (Function.Injective f₁)]

/-- The **canonical gate-collapsing retraction**
$R \colon \mathrm{RealTreePathPushout}\,f_1\,f_2 \to T_2$, fixing $T_2$ (`inr y ↦ y`) and sending
every branch point `inl u` ($u \in T_1$) to $\varphi(\pi_1(u))$. -/
noncomputable def realTreePushoutRetract : RealTreePathPushout f₁ f₂ → T₂ :=
  RealTreePathPushout.desc f₁ f₂
    ((realTreePushoutTransition f₁ Fact.out f₂).comp
      ⟨realTreePathGate f₁, continuous_realTreePathGate f₁⟩)
    (ContinuousMap.id T₂)
    fun t ↦ by
      change realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ (f₁ t)) = f₂ t
      have ht : f₁ t ∈ Set.range f₁ := Set.mem_range_self t
      have hg : realTreePathGate f₁ (f₁ t) = ⟨f₁ t, ht⟩ := realTreeGate_eq_of_mem _ _ _ ht
      rw [hg, realTreePushoutTransition_apply_coe]

/-- Definitional unfolding of `Metric.realTreePushoutRetract` via `RealTreePathPushout.desc`. -/
theorem realTreePushoutRetract_def (z : RealTreePathPushout f₁ f₂) :
    realTreePushoutRetract f₁ f₂ z =
      RealTreePathPushout.desc f₁ f₂
        ((realTreePushoutTransition f₁ Fact.out f₂).comp
          ⟨realTreePathGate f₁, continuous_realTreePathGate f₁⟩)
        (ContinuousMap.id T₂)
        (fun t ↦ by
          have ht : f₁ t ∈ Set.range f₁ := Set.mem_range_self t
          have hg : realTreePathGate f₁ (f₁ t) = ⟨f₁ t, ht⟩ := realTreeGate_eq_of_mem _ _ _ ht
          change realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ (f₁ t)) = f₂ t
          rw [hg, realTreePushoutTransition_apply_coe]) z := by
  rfl

/-- `Metric.realTreePushoutRetract` is the identity on `realTreePathPushoutInr`. -/
@[simp, grind =]
theorem realTreePushoutRetract_inr (y : T₂) :
    realTreePushoutRetract f₁ f₂ (realTreePathPushoutInr f₁ f₂ y) = y := by
  rfl

/-- `Metric.realTreePushoutRetract` maps `realTreePathPushoutInl f₁ f₂ u` to
$\varphi(\pi_1(u))$. -/
@[simp, grind =]
theorem realTreePushoutRetract_inl (u : T₁) :
    realTreePushoutRetract f₁ f₂ (realTreePathPushoutInl f₁ f₂ u) =
      realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u) := by
  rfl

/-- `Metric.realTreePushoutRetract` is $1$-Lipschitz with respect to $d_P$. -/
theorem lipschitzWith_realTreePushoutRetract :
    LipschitzWith 1 (realTreePushoutRetract f₁ f₂) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul]
  rcases RealTreePathPushout.eq_inl_or_inr p with ⟨u, rfl⟩ | ⟨y₁, rfl⟩ <;>
    rcases RealTreePathPushout.eq_inl_or_inr q with ⟨v, rfl⟩ | ⟨y₂, rfl⟩
  · rw [realTreePushoutRetract_inl, realTreePushoutRetract_inl]
    by_cases huv : (metricSegment T₁ u v ∩ Set.range f₁).Nonempty
    · rw [dist_realTreePathPushoutInl_inl_of_nonempty f₁ f₂ huv]
      linarith [(dist_nonneg : 0 ≤ dist u (realTreePathGate f₁ u : T₁)),
        (dist_nonneg : 0 ≤ dist (realTreePathGate f₁ v : T₁) v)]
    · rw [dist_realTreePathPushoutInl_inl_of_disjoint f₁ f₂ huv]
      have hgate : realTreePathGate f₁ u = realTreePathGate f₁ v :=
        realTreeGate_eq_of_disjoint_metricSegment _ _ _ huv
      rw [hgate, dist_self]
      exact dist_nonneg
  · rw [realTreePushoutRetract_inl, realTreePushoutRetract_inr, dist_realTreePathPushoutInl_inr]
    linarith [(dist_nonneg : 0 ≤ dist u (realTreePathGate f₁ u : T₁))]
  · rw [realTreePushoutRetract_inr, realTreePushoutRetract_inl, dist_realTreePathPushoutInr_inl,
      dist_comm y₁]
    linarith [(dist_nonneg : 0 ≤ dist v (realTreePathGate f₁ v : T₁))]
  · rw [realTreePushoutRetract_inr, realTreePushoutRetract_inr, dist_realTreePathPushoutInr_inr]

/-- Continuity of `Metric.realTreePushoutRetract`. -/
theorem continuous_realTreePushoutRetract : Continuous (realTreePushoutRetract f₁ f₂) :=
  (lipschitzWith_realTreePushoutRetract f₁ f₂).continuous

/-- Displacement bound for `Metric.realTreePushoutRetract`: if every $u \in T_1$ lies within
distance $C$ of $\mathrm{range}(f_1)$, then $\mathrm{dist}(z, j_2(R(z))) \le C$ for every
$z \in \mathrm{RealTreePathPushout}\,f_1\,f_2$. -/
theorem dist_inr_realTreePushoutRetract_le {C : ℝ}
    (hC : ∀ u : T₁, dist u (realTreePathGate f₁ u : T₁) ≤ C)
    (z : RealTreePathPushout f₁ f₂) :
    dist z (realTreePathPushoutInr f₁ f₂ (realTreePushoutRetract f₁ f₂ z)) ≤ C := by
  have hC_nonneg : 0 ≤ C := by
    have h0 := hC (f₁ 0)
    rw [realTreePathGate_def, realTreeGate_coe_of_mem _ _ _ (Set.mem_range_self 0),
      dist_self] at h0
    exact h0
  rcases RealTreePathPushout.eq_inl_or_inr z with ⟨u, rfl⟩ | ⟨y, rfl⟩
  · rw [realTreePushoutRetract_inl, dist_realTreePathPushoutInl_inr, dist_self, add_zero]
    exact hC u
  · rw [realTreePushoutRetract_inr, dist_self]
    exact hC_nonneg

/-- `Metric.realTreePushoutRetract` is a monotone surjection
(`TopologicalSpace.IsMonotoneSurjection`). -/
theorem isMonotoneSurjection_realTreePushoutRetract :
    TopologicalSpace.IsMonotoneSurjection (realTreePushoutRetract f₁ f₂) := by
  refine ⟨continuous_realTreePushoutRetract f₁ f₂,
    fun y ↦ ⟨realTreePathPushoutInr f₁ f₂ y, realTreePushoutRetract_inr f₁ f₂ y⟩, fun y ↦ ?_⟩
  refine ⟨⟨realTreePathPushoutInr f₁ f₂ y, realTreePushoutRetract_inr f₁ f₂ y⟩, ?_⟩
  refine isPreconnected_of_forall (realTreePathPushoutInr f₁ f₂ y) fun z hz ↦ ?_
  rcases RealTreePathPushout.eq_inl_or_inr z with ⟨u, rfl⟩ | ⟨y', rfl⟩
  · have hy_eq : realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ u) = y := hz
    let a := realTreePathGate f₁ u
    refine ⟨realTreePathPushoutInl f₁ f₂ '' metricSegment T₁ (a : T₁) u, ?_, ?_,
      ⟨u, right_mem_metricSegment (a : T₁) u, rfl⟩,
      (IsRealTree.isConnected_metricSegment (a : T₁) u).isPreconnected.image _
        (continuous_realTreePathPushoutInl f₁ f₂).continuousOn⟩
    · rintro _ ⟨w, hw, rfl⟩
      change realTreePushoutTransition f₁ Fact.out f₂ (realTreePathGate f₁ w) = y
      have hgw : realTreePathGate f₁ w = a := by
        rw [eq_comm, realTreePathGate_def, eq_realTreeGate_iff]
        intro b hb
        have hub : dist u b = dist u (a : T₁) + dist (a : T₁) b := by
          dsimp only [a]
          rw [realTreePathGate_def]
          exact dist_eq_dist_add_dist_realTreeGate _ _ _ u hb
        have hw_eq := mem_metricSegment_iff.mp (metricSegment_comm (a : T₁) u ▸ hw)
        exact mem_metricSegment_iff.mpr
          (by linarith [dist_triangle w (a : T₁) b, dist_triangle u w b])
      rw [hgw, hy_eq]
    · refine ⟨(a : T₁), left_mem_metricSegment (a : T₁) u, ?_⟩
      rw [realTreePathPushoutInl_eq_inr_transition f₁ Fact.out f₂ a, hy_eq]
  · have hy' : y' = y := hz
    rw [hy']
    exact ⟨{realTreePathPushoutInr f₁ f₂ y},
      Set.singleton_subset_iff.mpr (realTreePushoutRetract_inr f₁ f₂ y),
      Set.mem_singleton _, Set.mem_singleton _, isPreconnected_singleton⟩

/-- General continuous retraction transfer: any continuous retraction $r_1 \in C(T_1, [0, 1])$
satisfying $r_1(f_1(t)) = t$ induces a continuous retraction
`realTreePushoutRetractOf f₁ f₂ r₁ hr₁ : C(RealTreePathPushout f₁ f₂, T₂)` extending $f_2 \circ
r_1$ on $T_1$ and the identity on $T_2$. -/
@[expose]
def realTreePushoutRetractOf (r₁ : C(T₁, unitInterval))
    (hr₁ : ∀ t : unitInterval, r₁ (f₁ t) = t) :
    C(RealTreePathPushout f₁ f₂, T₂) :=
  RealTreePathPushout.desc f₁ f₂ (f₂.comp r₁) (ContinuousMap.id T₂)
    fun t ↦ by simp [hr₁ t]

/-- `Metric.realTreePushoutRetractOf` fixes `realTreePathPushoutInr`. -/
@[simp, grind =]
theorem realTreePushoutRetractOf_inr (r₁ : C(T₁, unitInterval))
    (hr₁ : ∀ t : unitInterval, r₁ (f₁ t) = t) (y : T₂) :
    realTreePushoutRetractOf f₁ f₂ r₁ hr₁ (realTreePathPushoutInr f₁ f₂ y) = y := by
  rfl

/-- `Metric.realTreePushoutRetractOf` acts as $f_2 \circ r_1$ on `realTreePathPushoutInl`. -/
@[simp, grind =]
theorem realTreePushoutRetractOf_inl (r₁ : C(T₁, unitInterval))
    (hr₁ : ∀ t : unitInterval, r₁ (f₁ t) = t) (x : T₁) :
    realTreePushoutRetractOf f₁ f₂ r₁ hr₁ (realTreePathPushoutInl f₁ f₂ x) = f₂ (r₁ x) := by
  rfl

end PushoutRetractions

end BranchMetric

/-! ### 6. Positive Branching Witness and Non-Injective Sharpness -/

section Witnesses

private def shiftLeftMap : C(unitInterval, Set.Icc (-1 : ℝ) 1) where
  toFun t := ⟨(t : ℝ) - 1, by linarith [t.2.1], by linarith [t.2.2]⟩
  continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

private lemma injective_shiftLeftMap : Function.Injective shiftLeftMap := fun s t h ↦ by
  have hv : (s : ℝ) - 1 = (t : ℝ) - 1 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

/-- Positive witness: there exist compact metric trees $T_1, T_2$, an injective path
$f_1 \in C([0, 1], T_1)$, and a continuous path $f_2 \in C([0, 1], T_2)$ whose pushout
`RealTreePathPushout f₁ f₂` is nontrivial, compact, and a metric tree. -/
theorem exists_nontrivial_realTreePathPushout :
    ∃ (T₁ T₂ : Type) (_ : MetricSpace T₁) (_ : IsRealTree T₁) (_ : CompactSpace T₁)
      (_ : MetricSpace T₂) (_ : IsRealTree T₂) (_ : CompactSpace T₂)
      (f₁ : C(unitInterval, T₁)) (f₂ : C(unitInterval, T₂)) (_ : Fact (Function.Injective f₁)),
      Nontrivial (RealTreePathPushout f₁ f₂) ∧
        CompactSpace (RealTreePathPushout f₁ f₂) ∧
        IsRealTree (RealTreePathPushout f₁ f₂) := by
  let _ : Fact (Function.Injective shiftLeftMap) := ⟨injective_shiftLeftMap⟩
  let f₂ := ContinuousMap.const unitInterval (0 : unitInterval)
  refine ⟨Set.Icc (-1 : ℝ) 1, unitInterval, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, shiftLeftMap, f₂, ‹_›,
    ⟨realTreePathPushoutInr shiftLeftMap f₂ 0,
      realTreePathPushoutInr shiftLeftMap f₂ 1, fun h ↦ ?_⟩, inferInstance, inferInstance⟩
  exact zero_ne_one ((isometry_realTreePathPushoutInr shiftLeftMap f₂).injective h)

/-- Negative sharpness witness: when $f_1 \in C([0, 1], [0, 1])$ is the constant map $0$ (not
injective) and $f_2 = \mathrm{id}_{[0, 1]}$, `realTreePathPushoutInr f₁ f₂` collapses $0$ and $1$
and is not injective. -/
theorem not_injective_realTreePathPushoutInr_of_const :
    ¬ Function.Injective
      (realTreePathPushoutInr (ContinuousMap.const unitInterval (0 : unitInterval))
        (ContinuousMap.id unitInterval)) := by
  intro hinj
  let f₁ := ContinuousMap.const unitInterval (0 : unitInterval)
  let f₂ := ContinuousMap.id unitInterval
  have h0 : realTreePathPushoutInl f₁ f₂ 0 = realTreePathPushoutInr f₁ f₂ 0 :=
    realTreePathPushoutInl_apply_eq_inr f₁ f₂ 0
  have h1 : realTreePathPushoutInl f₁ f₂ 0 = realTreePathPushoutInr f₁ f₂ 1 :=
    realTreePathPushoutInl_apply_eq_inr f₁ f₂ 1
  exact zero_ne_one (hinj (h0.symm.trans h1))

end Witnesses

end Metric
