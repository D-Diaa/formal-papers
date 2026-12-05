module

public import PaperLib.Analysis.CStarCategory.FunctorCategory
public import PaperLib.Analysis.CStarCategory.Multiplier

/-!
# Non-Degenerate $C^*$-Functors, Multiplier Equivalences, and Direct Sums

This module develops non-degenerate $C^*$-functors `CStarFunctor.IsNonDegenerate` and
`CStarFunctor.IsNonDegenerateTo`, the uniform-boundedness dense-net criterion, the canonical
unique ultrastrongly-continuous unital extension `CStarFunctor.extendMultiplier`, the five-way
equivalence `CStarFunctor.isNonDegenerate_tfae`, composition `CStarFunctor.compNonDegenerate`,
lifting of `BoundedNatTrans`, unitary multiplier equivalences `UnitaryMultiplierEquivalence` and
`CStarFunctor.IsUnitaryMultiplierEquivalence`, multiplier direct sums
`CStarCategory.IsMultiplierDirectSum` (their finite coincidence with $*$-direct sums in
`A.multiplier` and preservation under non-degenerate functors), and `[Nontrivial]` non-vacuity
witnesses.

## Main declarations

* `CStarCategory.tendsto_zero_of_dense_of_bdd`, `CStarCategory.tendsto_id_of_dense_of_bdd`
* `CStarFunctor.leftActionSpan`, `CStarFunctor.rightActionSpan`, `CStarFunctor.IsNonDegenerate`,
  `CStarFunctor.IsNonDegenerateTo`, `CStarFunctor.IsUltrastrongContinuousOnBounded`
* `CStarFunctor.extendMultiplier`, `CStarFunctor.extendMultiplier_unique`,
  `CStarFunctor.isNonDegenerate_tfae`, `CStarFunctor.isNonDegenerate_iff_tendsto_ultrastrong`,
  `CStarFunctor.compNonDegenerate`, `CStarFunctor.compNonDegenerate_assoc`
* `BoundedNatTrans.extendMultiplier`, `BoundedNatTrans.restrictKappa`,
  `UnitaryMultiplierEquivalence`, `CStarFunctor.IsUnitaryMultiplierEquivalence`
* `CStarCategory.IsMultiplierDirectSum`, `CStarCategory.isMultiplierDirectSum_iff_fintype`,
  `CStarFunctor.preserves_isMultiplierDirectSum`
* Non-vacuity witnesses: `kappa_isNonDegenerate_ofCStarAlgebra_complex`,
  `not_isNonDegenerate_zeroFunctor_complex`, `isMultiplierDirectSum_unit_complex`,
  `not_isMultiplierDirectSum_zero_complex`
-/

@[expose] public section

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

open Filter Topology

/-! ### Uniformly bounded net convergence on dense subsets -/

namespace CStarCategory

/-- If `T : ι → (E →L[𝕜] W)` is eventually uniformly bounded along a filter `l` and
converges pointwise to `0` on a dense subset `D ⊆ E`, then `T i v → 0` for every `v : E`. -/
theorem tendsto_zero_of_dense_of_bdd {𝕜 E W : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
    {ι : Type*} {l : Filter ι} {D : Set E} (hD : Dense D) (T : ι → (E →L[𝕜] W))
    (hbdd : ∃ K : ℝ, ∀ᶠ i in l, ‖T i‖ ≤ K)
    (hzero : ∀ d ∈ D, Tendsto (fun i ↦ T i d) l (𝓝 0)) (v : E) :
    Tendsto (fun i ↦ T i v) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := hbdd; set M : ℝ := max K 0 + 1; have hM : 0 < M := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨d, hdv, hdD⟩ := Metric.dense_iff.mp hD v (ε / (2 * M)) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdv
  have hd0 : ∀ᶠ i in l, ‖T i d‖ < ε / 2 := by
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp (hzero d hdD)) (ε / 2) (half_pos hε)
  filter_upwards [hK, hd0] with i hiK hid; rw [dist_zero_right]
  have h1 : ‖T i (v - d)‖ ≤ M * (ε / (2 * M)) := (T i).le_opNorm _ |>.trans
    (mul_le_mul (hiK.trans (by linarith [le_max_left K 0])) hdv.le (norm_nonneg _) hM.le)
  calc ‖T i v‖ = ‖T i (v - d) + T i d‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖T i (v - d)‖ + ‖T i d‖ := norm_add_le _ _
    _ < ε := by rw [show M * (ε / (2 * M)) = ε / 2 by field_simp] at h1; linarith

/-- If `U : ι → (E →L[𝕜] E)` is eventually uniformly bounded along `l` and `U i d → d` on
a dense subset `D ⊆ E`, then `U i v → v` for every `v : E`. -/
theorem tendsto_id_of_dense_of_bdd {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {ι : Type*} {l : Filter ι} {D : Set E}
    (hD : Dense D) (U : ι → (E →L[𝕜] E)) (hbdd : ∃ K : ℝ, ∀ᶠ i in l, ‖U i‖ ≤ K)
    (hid : ∀ d ∈ D, Tendsto (fun i ↦ U i d) l (𝓝 d)) (v : E) :
    Tendsto (fun i ↦ U i v) l (𝓝 v) := by
  obtain ⟨K, hK⟩ := hbdd
  simpa [tendsto_sub_nhds_zero_iff] using tendsto_zero_of_dense_of_bdd hD
    (fun i ↦ U i - ContinuousLinearMap.id 𝕜 E) ⟨K + 1, by
      filter_upwards [hK] with i hi
      exact (norm_sub_le _ _).trans (add_le_add hi ContinuousLinearMap.norm_id_le)⟩
    (fun d hd ↦ by simpa [tendsto_sub_nhds_zero_iff] using hid d hd) v

private lemma exists_tendsto_of_dense_of_bdd {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {ι : Type*} {l : Filter ι} [l.NeBot] {D : Set E} (hD : Dense D)
    (T : ι → (E →L[ℂ] W)) {K : ℝ} (hK : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (hconv : ∀ d ∈ D, ∃ w : W, Tendsto (fun i ↦ T i d) l (𝓝 w)) (v : E) :
    ∃ w : W, Tendsto (fun i ↦ T i v) l (𝓝 w) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
  set M : ℝ := max K 0 + 1; have hM : 0 < M := by positivity
  obtain ⟨d, hdv, hdD⟩ := Metric.dense_iff.mp hD v (ε / (4 * M)) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdv; obtain ⟨w, hw⟩ := hconv d hdD
  refine ⟨(fun i ↦ T i v) '' { i | ‖T i‖ ≤ K ∧ dist (T i d) w < ε / 4 },
    Filter.image_mem_map (hK.and (Metric.tendsto_nhds.mp hw (ε / 4) (by positivity))), ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have hbd : ∀ k, ‖T k‖ ≤ K → ‖T k (v - d)‖ ≤ ε / 4 := fun k hk ↦
    (T k).le_opNorm _ |>.trans ((mul_le_mul (hk.trans (by linarith [le_max_left K 0]))
      hdv.le (norm_nonneg _) hM.le).trans_eq (by field_simp))
  have h2 : ‖T j (d - v)‖ ≤ ε / 4 := by
    rw [← neg_sub v d, map_neg, norm_neg]; exact hbd j hj.1
  rw [dist_eq_norm, show T i v - T j v = T i (v - d) + (T i d - w) + (w - T j d) + T j (d - v)
    by simp only [map_sub]; abel]
  grw [norm_add_le, norm_add_le, norm_add_le, hbd i hi.1, h2]
  linarith [show ‖T i d - w‖ < ε / 4 by simpa [dist_eq_norm] using hi.2,
    show ‖w - T j d‖ < ε / 4 by simpa [dist_eq_norm, norm_sub_rev] using hj.2]

private lemma continuous_starHom (D : CStarCategory.{u, v}) (x y : D.Obj) :
    Continuous (@D.starHom x y) :=
  (Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← D.starHom_sub, D.norm_starHom]).continuous

private lemma comp_sum {D : CStarCategory.{u, v}} {x y z : D.Obj} {ι : Type*} (s : Finset ι)
    (f : D.Hom y z) (g : ι → D.Hom x y) :
    D.comp f (∑ i ∈ s, g i) = ∑ i ∈ s, D.comp f (g i) := map_sum (D.compCLM f) g s

private lemma sum_comp {D : CStarCategory.{u, v}} {x y z : D.Obj} {ι : Type*} (s : Finset ι)
    (f : ι → D.Hom y z) (g : D.Hom x y) :
    D.comp (∑ i ∈ s, f i) g = ∑ i ∈ s, D.comp (f i) g :=
  map_sum ((D.compCLM (x := x) (y := y) (z := z)).flip g) f s

private lemma starHom_sum {D : CStarCategory.{u, v}} {x y : D.Obj} {ι : Type*} (s : Finset ι)
    (f : ι → D.Hom x y) : D.starHom (∑ i ∈ s, f i) = ∑ i ∈ s, D.starHom (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, D.starHom_add, ih]

end CStarCategory

/-! ### Non-degenerate $C^*$-functors and equivalent characterizations -/

namespace CStarFunctor

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
variable {C : CStarCategory.{u₃, v₃}}

/-- Complex linear span of `F(A(y, y)) ∘ B(F(x), F(y))` inside `B(F(x), F(y))`. -/
noncomputable def leftActionSpan (F : CStarFunctor A B.multiplier) (x y : A.Obj) :
    Submodule ℂ (B.Hom (F.obj x) (F.obj y)) :=
  Submodule.span ℂ { c | ∃ (a : A.Hom y y) (b : B.Hom (F.obj x) (F.obj y)),
    (F.map a).actLeft b = c }

lemma leftActionSpan_def (F : CStarFunctor A B.multiplier) (x y : A.Obj) :
    F.leftActionSpan x y = Submodule.span ℂ
      { c | ∃ (a : A.Hom y y) (b : B.Hom (F.obj x) (F.obj y)), (F.map a).actLeft b = c } := rfl

/-- Complex linear span of `B(F(x), F(y)) ∘ F(A(x, x))` inside `B(F(x), F(y))`. -/
noncomputable def rightActionSpan (F : CStarFunctor A B.multiplier) (x y : A.Obj) :
    Submodule ℂ (B.Hom (F.obj x) (F.obj y)) :=
  Submodule.span ℂ { c | ∃ (a : A.Hom x x) (b : B.Hom (F.obj x) (F.obj y)),
    (F.map a).actRight b = c }

lemma rightActionSpan_def (F : CStarFunctor A B.multiplier) (x y : A.Obj) :
    F.rightActionSpan x y = Submodule.span ℂ
      { c | ∃ (a : A.Hom x x) (b : B.Hom (F.obj x) (F.obj y)), (F.map a).actRight b = c } := rfl

/-- A $C^*$-functor `F : A → B.multiplier` is *non-degenerate* if for all `x, y : A.Obj`, the
subspace spanned by `F(A(y, y)) ∘ B(F(x), F(y))` is norm-dense in `B(F(x), F(y))`. -/
def IsNonDegenerate (F : CStarFunctor A B.multiplier) : Prop :=
  ∀ x y : A.Obj, (F.leftActionSpan x y).topologicalClosure = ⊤

lemma isNonDegenerate_def (F : CStarFunctor A B.multiplier) :
    F.IsNonDegenerate = (∀ x y : A.Obj, (F.leftActionSpan x y).topologicalClosure = ⊤) := rfl

@[simp, grind =] lemma isNonDegenerate_iff (F : CStarFunctor A B.multiplier) :
    F.IsNonDegenerate ↔
      ∀ x y : A.Obj, (F.leftActionSpan x y).topologicalClosure = ⊤ := Iff.rfl

/-- A $C^*$-functor `F : A → B` is *non-degenerate* if `κ_B ∘ F : A → B.multiplier` is
non-degenerate. -/
def IsNonDegenerateTo (F : CStarFunctor A B) : Prop :=
  ((CStarCategory.kappa B).comp F).IsNonDegenerate

lemma isNonDegenerateTo_def (F : CStarFunctor A B) :
    F.IsNonDegenerateTo = ((CStarCategory.kappa B).comp F).IsNonDegenerate := rfl

@[simp, grind =] lemma isNonDegenerateTo_iff (F : CStarFunctor A B) :
    F.IsNonDegenerateTo ↔ ((CStarCategory.kappa B).comp F).IsNonDegenerate := Iff.rfl

/-- Ultrastrong continuity of a $C^*$-functor `G : A.multiplier → B.multiplier` on every
norm-bounded ball `Metric.closedBall 0 R`. -/
def IsUltrastrongContinuousOnBounded (G : CStarFunctor A.multiplier B.multiplier) : Prop :=
  ∀ (x y : A.Obj) (R : ℝ),
    @ContinuousOn (A.multiplier.Hom x y) (B.multiplier.Hom (G.obj x) (G.obj y))
      (A.ultrastrongTopology x y) (B.ultrastrongTopology (G.obj x) (G.obj y))
      (@G.map x y) (Metric.closedBall 0 R)

lemma isUltrastrongContinuousOnBounded_def (G : CStarFunctor A.multiplier B.multiplier) :
    G.IsUltrastrongContinuousOnBounded = (∀ (x y : A.Obj) (R : ℝ),
      @ContinuousOn (A.multiplier.Hom x y) (B.multiplier.Hom (G.obj x) (G.obj y))
        (A.ultrastrongTopology x y) (B.ultrastrongTopology (G.obj x) (G.obj y))
        (@G.map x y) (Metric.closedBall 0 R)) := rfl

@[simp, grind =] lemma isUltrastrongContinuousOnBounded_iff
    (G : CStarFunctor A.multiplier B.multiplier) :
    G.IsUltrastrongContinuousOnBounded ↔ ∀ (x y : A.Obj) (R : ℝ),
      @ContinuousOn (A.multiplier.Hom x y) (B.multiplier.Hom (G.obj x) (G.obj y))
        (A.ultrastrongTopology x y) (B.ultrastrongTopology (G.obj x) (G.obj y))
        (@G.map x y) (Metric.closedBall 0 R) := Iff.rfl

private lemma dense_of_topologicalClosure_eq_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Submodule ℂ E} (hS : S.topologicalClosure = ⊤) :
    Dense (S : Set E) := by rw [dense_iff_closure_eq, ← S.topologicalClosure_coe, hS]; rfl

lemma dense_leftActionSpan_of_isNonDegenerate {F : CStarFunctor A B.multiplier}
    (hF : F.IsNonDegenerate) (x y : A.Obj) :
    Dense (F.leftActionSpan x y : Set (B.Hom (F.obj x) (F.obj y))) :=
  dense_of_topologicalClosure_eq_top (hF x y)

private lemma starHom_mem_rightActionSpan (F : CStarFunctor A B.multiplier) {x y : A.Obj}
    {d : B.Hom (F.obj x) (F.obj y)} (hd : d ∈ F.leftActionSpan x y) :
    B.starHom d ∈ F.rightActionSpan y x := by
  induction hd using Submodule.span_induction with
  | mem _ h => obtain ⟨a, b, rfl⟩ := h; exact Submodule.subset_span ⟨A.starHom a, B.starHom b,
      by rw [F.map_starHom, ← MultiplierHom.starHom_actLeft]⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [B.starHom_add, Submodule.add_mem _ h₁ h₂]
  | smul _ _ _ h₁ => simp [B.starHom_smul, Submodule.smul_mem _ _ h₁]

private lemma starHom_mem_leftActionSpan (F : CStarFunctor A B.multiplier) {x y : A.Obj}
    {d : B.Hom (F.obj y) (F.obj x)} (hd : d ∈ F.rightActionSpan y x) :
    B.starHom d ∈ F.leftActionSpan x y := by
  induction hd using Submodule.span_induction with
  | mem _ h => obtain ⟨a, b, rfl⟩ := h; exact Submodule.subset_span ⟨A.starHom a, B.starHom b,
      by rw [F.map_starHom, ← MultiplierHom.starHom_actRight]⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [B.starHom_add, Submodule.add_mem _ h₁ h₂]
  | smul _ _ _ h₁ => simp [B.starHom_smul, Submodule.smul_mem _ _ h₁]

/-- Symmetry of non-degeneracy via involution: `F.IsNonDegenerate` holds if and only if
`F.rightActionSpan x y` is norm-dense in `B.Hom (F.obj x) (F.obj y)` for all `x, y : A.Obj`. -/
theorem isNonDegenerate_iff_rightActionSpan (F : CStarFunctor A B.multiplier) :
    F.IsNonDegenerate ↔ ∀ x y : A.Obj, (F.rightActionSpan x y).topologicalClosure = ⊤ :=
  ⟨fun h x y ↦ Submodule.eq_top_iff'.mpr fun c ↦ closure_mono
      (by rintro _ ⟨_, hd, rfl⟩; exact starHom_mem_rightActionSpan F hd)
      (image_closure_subset_closure_image (CStarCategory.continuous_starHom B _ _)
        ⟨B.starHom c, by change B.starHom c ∈ (F.leftActionSpan y x).topologicalClosure
                         rw [h y x]; trivial, B.starHom_involutive c⟩),
    fun h x y ↦ Submodule.eq_top_iff'.mpr fun c ↦ closure_mono
      (by rintro _ ⟨_, hd, rfl⟩; exact starHom_mem_leftActionSpan F hd)
      (image_closure_subset_closure_image (CStarCategory.continuous_starHom B _ _)
        ⟨B.starHom c, by change B.starHom c ∈ (F.rightActionSpan y x).topologicalClosure
                         rw [h y x]; trivial, B.starHom_involutive c⟩)⟩

lemma dense_rightActionSpan_of_isNonDegenerate {F : CStarFunctor A B.multiplier}
    (hF : F.IsNonDegenerate) (x y : A.Obj) :
    Dense (F.rightActionSpan x y : Set (B.Hom (F.obj x) (F.obj y))) :=
  dense_of_topologicalClosure_eq_top ((isNonDegenerate_iff_rightActionSpan F).mp hF x y)

private lemma closure_leftSpan_eq_top_of_end {F : CStarFunctor A B.multiplier}
    (hEnd : ∀ y : A.Obj, (F.leftActionSpan y y).topologicalClosure = ⊤)
    (w : B.Obj) (y : A.Obj) :
    (Submodule.span ℂ
      { c | ∃ (a : A.Hom y y) (b : B.Hom w (F.obj y)), (F.map a).actLeft b = c }
    ).topologicalClosure = ⊤ := by
  rw [Submodule.eq_top_iff']; intro b; obtain ⟨s, t, -, -, rfl, -⟩ := B.exists_comp_left_eq b
  refine closure_mono ?_ (image_closure_subset_closure_image
    ((B.compCLM (x := w) (y := F.obj y) (z := F.obj y)).flip t).continuous
    ⟨s, by change s ∈ (F.leftActionSpan y y).topologicalClosure; rw [hEnd y]; trivial, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  induction hu using Submodule.span_induction with
  | mem _ h => obtain ⟨a, c, rfl⟩ := h
               exact Submodule.subset_span ⟨a, B.comp c t, (F.map a).actLeft_comp c t⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    change B.comp (_ + _) t ∈ _; rw [B.add_comp]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h₁ =>
    change B.comp (_ • _) t ∈ _; rw [B.smul_comp]; exact Submodule.smul_mem _ _ h₁

/-- A $C^*$-functor `F : A → B.multiplier` is non-degenerate if and only if the span of
`F(A(y, y)) ∘ B(w, F(y))` is dense in `B.Hom w (F.obj y)` for every `w : B.Obj` and
`y : A.Obj`. -/
theorem isNonDegenerate_iff_forall_hom_left (F : CStarFunctor A B.multiplier) :
    F.IsNonDegenerate ↔ ∀ (w : B.Obj) (y : A.Obj), (Submodule.span ℂ
      { c | ∃ (a : A.Hom y y) (b : B.Hom w (F.obj y)), (F.map a).actLeft b = c }
    ).topologicalClosure = ⊤ :=
  ⟨fun hF w y ↦ closure_leftSpan_eq_top_of_end (fun z ↦ hF z z) w y,
    fun h x y ↦ h (F.obj x) y⟩

/-- Endomorphism characterization of non-degeneracy: `F : A → B.multiplier` is non-degenerate if
and only if `F.leftActionSpan x x` is norm-dense in `B.Hom (F.obj x) (F.obj x)` for all
`x : A.Obj`. -/
theorem isNonDegenerate_iff_end (F : CStarFunctor A B.multiplier) :
    F.IsNonDegenerate ↔ ∀ x : A.Obj, (F.leftActionSpan x x).topologicalClosure = ⊤ :=
  ⟨fun h x ↦ h x x, fun h x y ↦ closure_leftSpan_eq_top_of_end h (F.obj x) y⟩

/-- General two-object span characterization of non-degeneracy: `F : A → B.multiplier` is
non-degenerate if and only if `{ (F.map a).actLeft b | a : A.Hom w y, b : B.Hom z (F.obj w) }` has
dense $\mathbb{C}$-span in `B.Hom z (F.obj y)` for all `z : B.Obj` and `y : A.Obj`. -/
theorem isNonDegenerate_iff_exists_hom_left (F : CStarFunctor A B.multiplier) :
    F.IsNonDegenerate ↔ ∀ (z : B.Obj) (y : A.Obj), (Submodule.span ℂ
      { c | ∃ (w : A.Obj) (a : A.Hom w y) (b : B.Hom z (F.obj w)), (F.map a).actLeft b = c }
    ).topologicalClosure = ⊤ :=
  ⟨fun hF z y ↦ top_le_iff.mp (((isNonDegenerate_iff_forall_hom_left F).mp hF z y).symm.trans_le
      (Submodule.topologicalClosure_mono
        (Submodule.span_mono fun _ ⟨a, b, hc⟩ ↦ ⟨y, a, b, hc⟩))),
    fun h x y ↦ top_le_iff.mp ((h (F.obj x) y).symm.trans_le
      (Submodule.topologicalClosure_mono (Submodule.span_le.mpr (by
        rintro _ ⟨w, a, b, rfl⟩; obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq a
        rw [F.map_comp, CStarCategory.multiplier_comp, MultiplierHom.actLeft_comp_multiplier]
        exact Submodule.subset_span ⟨s, (F.map t).actLeft b, rfl⟩))))⟩

private lemma clm_eq_on_dense_span {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {S : Set E}
    (hS : Dense (Submodule.span ℂ S : Set E)) (f g : E →L[ℂ] W)
    (hgen : ∀ d ∈ S, f d = g d) (x : E) : f x = g x :=
  congrFun (Continuous.ext_on hS f.continuous g.continuous fun _ hd ↦
    (Submodule.span_le (p := LinearMap.eqLocus f.toLinearMap g.toLinearMap).mpr hgen) hd) x

/-- When `A` is unital, a $C^*$-functor `F : A → B.multiplier` is non-degenerate if and only if
it is unital. -/
theorem isNonDegenerate_iff_isUnitalFunctor [A.HasIdentities] (F : CStarFunctor A B.multiplier) :
    F.IsNonDegenerate ↔ F.IsUnitalFunctor :=
  ⟨fun hF y ↦ MultiplierHom.ext_left (ContinuousLinearMap.ext fun b ↦
    clm_eq_on_dense_span (dense_leftActionSpan_of_isNonDegenerate hF y y)
      (F.map (A.idObj y)).left (ContinuousLinearMap.id ℂ _) (by
        rintro _ ⟨a, b₀, rfl⟩
        change (F.map (A.idObj y)).left ((F.map a).actLeft b₀) = (F.map a).actLeft b₀
        rw [← MultiplierHom.actLeft_eq_left, ← MultiplierHom.actLeft_comp_multiplier,
          ← CStarCategory.multiplier_comp, ← F.map_comp, A.idObj_comp]) b),
    fun hF x y ↦ Submodule.eq_top_iff'.mpr fun b ↦ Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨A.idObj y, b, by rw [hF y]; exact MultiplierHom.actLeft_id b⟩)⟩

/-- When `A` and `B` are both unital, a $C^*$-functor `F : A → B` is non-degenerate
(`IsNonDegenerateTo`) if and only if it is unital. -/
theorem isNonDegenerateTo_iff_isUnitalFunctor [A.HasIdentities] [B.HasIdentities]
    (F : CStarFunctor A B) : F.IsNonDegenerateTo ↔ F.IsUnitalFunctor := by
  rw [isNonDegenerateTo_iff, isNonDegenerate_iff_isUnitalFunctor]
  refine forall_congr' fun x ↦ ?_
  have hk : (CStarCategory.kappa B).map (B.idObj (F.obj x)) = B.multiplier.idObj (F.obj x) :=
    B.multiplierEquivOfHasIdentities.isUnital_functor (F.obj x)
  exact ⟨fun h ↦ CStarCategory.kappa_isFaithful B (h.trans hk.symm), fun h ↦ by
    change (CStarCategory.kappa B).map (F.map (A.idObj x)) = B.multiplier.idObj (F.obj x)
    rw [h, hk]⟩

/-! ### Multiplier extension and the five-way TFAE characterization -/

private lemma tendsto_actLeft_of_tendsto {B : CStarCategory.{u₂, v₂}} {w u v : B.Obj}
    {ι : Type*} {f : ι → MultiplierHom B u v} {l : Filter ι} {m : MultiplierHom B u v}
    (hf : Tendsto f l (𝓝 m)) (b : B.Hom w u) :
    Tendsto (fun i ↦ (f i).actLeft b) l (𝓝 (m.actLeft b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦
    MultiplierHom.actLeft_sub_multiplier (f i) m b ▸ MultiplierHom.norm_actLeft_le (f i - m) b)
    (by simpa using hf.mul_const ‖b‖)

private lemma tendsto_actRight_of_tendsto {B : CStarCategory.{u₂, v₂}} {u v z : B.Obj}
    {ι : Type*} {f : ι → MultiplierHom B u v} {l : Filter ι} {m : MultiplierHom B u v}
    (hf : Tendsto f l (𝓝 m)) (b : B.Hom v z) :
    Tendsto (fun i ↦ (f i).actRight b) l (𝓝 (m.actRight b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦
    MultiplierHom.actRight_sub_multiplier (f i) m b ▸ MultiplierHom.norm_actRight_le (f i - m) b)
    (by simpa using hf.mul_const ‖b‖)

private lemma tendsto_zero_on_span {ι E W : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup W] [NormedSpace ℂ W] {l : Filter ι} {S : Set E}
    (T : ι → E →L[ℂ] W) (hgen : ∀ d ∈ S, Tendsto (fun i ↦ T i d) l (𝓝 0))
    {d : E} (hd : d ∈ Submodule.span ℂ S) : Tendsto (fun i ↦ T i d) l (𝓝 0) := by
  induction hd using Submodule.span_induction with
  | mem x hx => exact hgen x hx | zero => simp [tendsto_const_nhds]
  | add _ _ _ _ hx hy => simpa [map_add] using hx.add hy
  | smul c _ _ hx => simpa [map_smul] using hx.const_smul c

private lemma exists_tendsto_on_span {ι E W : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup W] [NormedSpace ℂ W] {l : Filter ι} {S : Set E}
    (T : ι → E →L[ℂ] W)
    (hgen : ∀ d ∈ S, ∃ w : W, Tendsto (fun i ↦ T i d) l (𝓝 w)) {d : E}
    (hd : d ∈ Submodule.span ℂ S) : ∃ w : W, Tendsto (fun i ↦ T i d) l (𝓝 w) := by
  induction hd using Submodule.span_induction with
  | mem x hx => exact hgen x hx | zero => exact ⟨0, by simp [tendsto_const_nhds]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨w₁, hw₁⟩ := hx; obtain ⟨w₂, hw₂⟩ := hy
    exact ⟨w₁ + w₂, by simpa [map_add] using hw₁.add hw₂⟩
  | smul c _ _ hx =>
    obtain ⟨w₁, hw₁⟩ := hx
    exact ⟨c • w₁, by simpa [map_smul] using hw₁.const_smul c⟩

private lemma tendsto_actLeft_approxUnit_of_isNonDegenerate {F : CStarFunctor A B.multiplier}
    (hF : F.IsNonDegenerate) {w : B.Obj} {y : A.Obj} {l : Filter (A.Hom y y)}
    (hl : l.IsApproximateUnit) (hbdd : ∃ K : ℝ, ∀ᶠ e in l, ‖e‖ ≤ K)
    (b : B.Hom w (F.obj y)) : Tendsto (fun e : A.Hom y y ↦ (F.map e).actLeft b) l (𝓝 b) := by
  obtain ⟨K, hK⟩ := hbdd
  refine CStarCategory.tendsto_id_of_dense_of_bdd
    (dense_of_topologicalClosure_eq_top ((isNonDegenerate_iff_forall_hom_left F).mp hF w y))
    (fun e ↦ (CStarCategory.multiplierArrayEquiv (F.map e)).left w)
    ⟨K, by filter_upwards [hK] with e he
           exact (CStarCategory.norm_multiplierArrayEquiv_left_le (F.map e) w).trans
             ((F.norm_map_le e).trans he)⟩ (fun d hd ↦ ?_) b
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_on_span
    (fun e ↦ (CStarCategory.multiplierArrayEquiv (F.map e)).left w -
      ContinuousLinearMap.id ℂ (B.Hom w (F.obj y)))
    (by rintro _ ⟨a, b₀, rfl⟩
        simp only [sub_apply, ContinuousLinearMap.id_apply, tendsto_sub_nhds_zero_iff]
        exact (tendsto_actLeft_of_tendsto (((F.continuous_map y y).tendsto a).comp
          (hl.tendsto_mul_right a)) b₀).congr fun e ↦ by
            change (F.map (A.comp e a)).actLeft b₀ = (F.map e).actLeft ((F.map a).actLeft b₀)
            rw [F.map_comp, CStarCategory.multiplier_comp,
              MultiplierHom.actLeft_comp_multiplier]) hd

private lemma tendsto_actRight_approxUnit_of_isNonDegenerate {F : CStarFunctor A B.multiplier}
    (hF : F.IsNonDegenerate) {x : A.Obj} {z : B.Obj} {l : Filter (A.Hom x x)}
    (hl : l.IsApproximateUnit) (hbdd : ∃ K : ℝ, ∀ᶠ e in l, ‖e‖ ≤ K)
    (b : B.Hom (F.obj x) z) : Tendsto (fun e : A.Hom x x ↦ (F.map e).actRight b) l (𝓝 b) := by
  have hl_star : (l.map (@A.starHom x x)).IsApproximateUnit :=
    { tendsto_mul_left := fun m ↦ (Filter.tendsto_map'_iff.mpr <|
        (((CStarCategory.continuous_starHom A _ _).tendsto _).comp
          (hl.tendsto_mul_right (A.starHom m))).congr
          (fun e ↦ by simp [A.end_mul_def, A.starHom_comp])).trans (by simp)
      tendsto_mul_right := fun m ↦ (Filter.tendsto_map'_iff.mpr <|
        (((CStarCategory.continuous_starHom A _ _).tendsto _).comp
          (hl.tendsto_mul_left (A.starHom m))).congr
          (fun e ↦ by simp [A.end_mul_def, A.starHom_comp])).trans (by simp)
      neBot := @Filter.map_neBot _ _ l _ hl.neBot }
  obtain ⟨K, hK⟩ := hbdd
  have hL := tendsto_actLeft_approxUnit_of_isNonDegenerate hF hl_star
    ⟨K, by rw [Filter.eventually_map]; filter_upwards [hK] with e he; simpa using he⟩
    (B.starHom b)
  rw [Filter.tendsto_map'_iff] at hL
  exact (((CStarCategory.continuous_starHom B _ _).tendsto (B.starHom b)).comp hL).congr
    (fun e ↦ by simp [F.map_starHom, MultiplierHom.actLeft_starHom]) |>.trans
    (by rw [B.starHom_involutive])

private lemma norm_map_right_le {F : CStarFunctor A B.multiplier} {x y : A.Obj}
    (m : MultiplierHom A x y) {e : A.Hom y y} (he : ‖e‖ ≤ 1) :
    ‖F.map (m.right e)‖ ≤ ‖m‖ := by
  rw [m.norm_eq_norm_right]
  exact (F.norm_map_le _).trans ((m.right.le_opNorm e).trans
    (mul_le_of_le_one_right (norm_nonneg _) he))

private lemma norm_map_left_le {F : CStarFunctor A B.multiplier} {x y : A.Obj}
    (m : MultiplierHom A x y) {e : A.Hom x x} (he : ‖e‖ ≤ 1) :
    ‖F.map (m.left e)‖ ≤ ‖m‖ :=
  (F.norm_map_le _).trans ((m.left.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he))

lemma tendsto_extendLeft {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    {x y : A.Obj} (m : MultiplierHom A x y) (b : B.Hom (F.obj x) (F.obj x)) :
    ∃ w : B.Hom (F.obj x) (F.obj y),
      Tendsto (fun e : A.Hom y y ↦ (F.map (m.right e)).actLeft b)
        (CStarAlgebra.approximateUnit (A.Hom y y)) (𝓝 w) := by
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom y y)
  simpa only [MultiplierHom.actLeft_eq_left] using CStarCategory.exists_tendsto_of_dense_of_bdd
    (dense_leftActionSpan_of_isNonDegenerate hF x x) (fun e ↦ (F.map (m.right e)).left)
    (K := ‖m‖) (by filter_upwards [hl.eventually_norm] with e he; exact norm_map_right_le m he)
    (fun _ hd ↦ exists_tendsto_on_span _ (by
      rintro _ ⟨a, b₀, rfl⟩
      exact ⟨(F.map (m.left a)).actLeft b₀, (tendsto_actLeft_approxUnit_of_isNonDegenerate hF
        hl.toIsApproximateUnit ⟨1, hl.eventually_norm⟩ _).congr fun e ↦ by
          rw [← MultiplierHom.actLeft_eq_left (F.map (m.right e)),
            ← MultiplierHom.actLeft_comp_multiplier, ← CStarCategory.multiplier_comp,
            ← F.map_comp, ← m.central, F.map_comp, CStarCategory.multiplier_comp,
            MultiplierHom.actLeft_comp_multiplier]⟩) hd) b

lemma tendsto_extendRight {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    {x y : A.Obj} (m : MultiplierHom A x y) (c : B.Hom (F.obj y) (F.obj y)) :
    ∃ w : B.Hom (F.obj x) (F.obj y),
      Tendsto (fun e : A.Hom x x ↦ (F.map (m.left e)).actRight c)
        (CStarAlgebra.approximateUnit (A.Hom x x)) (𝓝 w) := by
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
  simpa only [MultiplierHom.actRight_eq_right] using CStarCategory.exists_tendsto_of_dense_of_bdd
    (dense_rightActionSpan_of_isNonDegenerate hF y y) (fun e ↦ (F.map (m.left e)).right)
    (K := ‖m‖) (by filter_upwards [hl.eventually_norm] with e he
                   rw [← (F.map (m.left e)).norm_eq_norm_right]; exact norm_map_left_le m he)
    (fun _ hd ↦ exists_tendsto_on_span _ (by
      rintro _ ⟨g, c₀, rfl⟩
      exact ⟨(F.map (m.right g)).actRight c₀, (tendsto_actRight_approxUnit_of_isNonDegenerate hF
        hl.toIsApproximateUnit ⟨1, hl.eventually_norm⟩ _).congr fun e ↦ by
          rw [← MultiplierHom.actRight_eq_right (F.map (m.left e)),
            ← MultiplierHom.actRight_comp_multiplier, ← CStarCategory.multiplier_comp,
            ← F.map_comp, m.central, F.map_comp, CStarCategory.multiplier_comp,
            MultiplierHom.actRight_comp_multiplier]⟩) hd) c

/-- Left multiplier component of `extendMultiplierMap hF m`. -/
noncomputable def extendLeftCLM {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    {x y : A.Obj} (m : MultiplierHom A x y) :
    B.Hom (F.obj x) (F.obj x) →L[ℂ] B.Hom (F.obj x) (F.obj y) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ (tendsto_extendLeft hF m b).choose
      map_add' := fun b₁ b₂ ↦ tendsto_nhds_unique (tendsto_extendLeft hF m _).choose_spec
        (((tendsto_extendLeft hF m b₁).choose_spec.add (tendsto_extendLeft hF m
          b₂).choose_spec).congr fun _ ↦ (MultiplierHom.actLeft_add _ _ _).symm)
      map_smul' := fun r b ↦ tendsto_nhds_unique (tendsto_extendLeft hF m _).choose_spec
        (((tendsto_extendLeft hF m b).choose_spec.const_smul r).congr fun _ ↦
          (MultiplierHom.actLeft_smul _ _ _).symm) }
    ‖m‖ fun b ↦ le_of_tendsto ((continuous_norm.tendsto _).comp
      (tendsto_extendLeft hF m b).choose_spec) (by
        filter_upwards [(CStarAlgebra.increasingApproximateUnit (A.Hom y y)).eventually_norm]
          with e he
        exact (MultiplierHom.norm_actLeft_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_map_right_le m he) (norm_nonneg b)))

/-- Right multiplier component of `extendMultiplierMap hF m`. -/
noncomputable def extendRightCLM {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    {x y : A.Obj} (m : MultiplierHom A x y) :
    B.Hom (F.obj y) (F.obj y) →L[ℂ] B.Hom (F.obj x) (F.obj y) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ (tendsto_extendRight hF m c).choose
      map_add' := fun c₁ c₂ ↦ tendsto_nhds_unique (tendsto_extendRight hF m _).choose_spec
        (((tendsto_extendRight hF m c₁).choose_spec.add (tendsto_extendRight hF m
          c₂).choose_spec).congr fun _ ↦ (MultiplierHom.actRight_add _ _ _).symm)
      map_smul' := fun r c ↦ tendsto_nhds_unique (tendsto_extendRight hF m _).choose_spec
        (((tendsto_extendRight hF m c).choose_spec.const_smul r).congr fun _ ↦
          (MultiplierHom.actRight_smul _ _ _).symm) }
    ‖m‖ fun c ↦ le_of_tendsto ((continuous_norm.tendsto _).comp
      (tendsto_extendRight hF m c).choose_spec) (by
        filter_upwards [(CStarAlgebra.increasingApproximateUnit (A.Hom x x)).eventually_norm]
          with e he
        exact (MultiplierHom.norm_actRight_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_map_left_le m he) (norm_nonneg c)))

lemma extendLeftCLM_gen {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    {x y : A.Obj} (m : MultiplierHom A x y) (a : A.Hom x x) (b : B.Hom (F.obj x) (F.obj x)) :
    extendLeftCLM hF m ((F.map a).actLeft b) = (F.map (m.left a)).actLeft b := by
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom y y)
  exact tendsto_nhds_unique (tendsto_extendLeft hF m _).choose_spec
    ((tendsto_actLeft_approxUnit_of_isNonDegenerate hF hl.toIsApproximateUnit
      ⟨1, hl.eventually_norm⟩ _).congr fun e ↦ by
        rw [← MultiplierHom.actLeft_comp_multiplier, ← CStarCategory.multiplier_comp,
          ← F.map_comp, ← m.central, F.map_comp, CStarCategory.multiplier_comp,
          MultiplierHom.actLeft_comp_multiplier])

lemma extendRightCLM_gen {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    {x y : A.Obj} (m : MultiplierHom A x y) (g : A.Hom y y) (c : B.Hom (F.obj y) (F.obj y)) :
    extendRightCLM hF m ((F.map g).actRight c) = (F.map (m.right g)).actRight c := by
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
  exact tendsto_nhds_unique (tendsto_extendRight hF m _).choose_spec
    ((tendsto_actRight_approxUnit_of_isNonDegenerate hF hl.toIsApproximateUnit
      ⟨1, hl.eventually_norm⟩ _).congr fun e ↦ by
        rw [← MultiplierHom.actRight_comp_multiplier, ← CStarCategory.multiplier_comp,
          ← F.map_comp, m.central, F.map_comp, CStarCategory.multiplier_comp,
          MultiplierHom.actRight_comp_multiplier])

/-- Multiplier morphism extension of `m : MultiplierHom A x y` along a non-degenerate
$C^*$-functor `F : A → B.multiplier`. -/
noncomputable def extendMultiplierMap {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    {x y : A.Obj} (m : MultiplierHom A x y) : MultiplierHom B (F.obj x) (F.obj y) where
  left := extendLeftCLM hF m; right := extendRightCLM hF m
  central b c := by
    exact clm_eq_on_dense_span (dense_rightActionSpan_of_isNonDegenerate hF y y)
      (((B.compCLM (x := F.obj x) (y := F.obj x) (z := F.obj y)).flip b).comp
        (extendRightCLM hF m))
      ((B.compCLM (x := F.obj x) (y := F.obj y) (z := F.obj y)).flip (extendLeftCLM hF m b))
      (by rintro _ ⟨g, c₀, rfl⟩
          exact clm_eq_on_dense_span (dense_leftActionSpan_of_isNonDegenerate hF x x)
            (B.compCLM (x := F.obj x) (extendRightCLM hF m ((F.map g).actRight c₀)))
            ((B.compCLM (x := F.obj x) ((F.map g).actRight c₀)).comp (extendLeftCLM hF m))
            (by rintro _ ⟨a, b₀, rfl⟩
                change B.comp (extendRightCLM hF m ((F.map g).actRight c₀))
                    ((F.map a).actLeft b₀) =
                  B.comp ((F.map g).actRight c₀) (extendLeftCLM hF m ((F.map a).actLeft b₀))
                rw [extendRightCLM_gen, extendLeftCLM_gen, MultiplierHom.central_gen,
                  MultiplierHom.central_gen, ← MultiplierHom.actLeft_comp_multiplier,
                  ← MultiplierHom.actLeft_comp_multiplier, ← CStarCategory.multiplier_comp,
                  ← CStarCategory.multiplier_comp, ← F.map_comp, ← F.map_comp,
                  m.central]) b) c

lemma extendMultiplierMap_actLeft_gen {F : CStarFunctor A B.multiplier}
    (hF : F.IsNonDegenerate) {x y z : A.Obj} (m : MultiplierHom A y z) (s : A.Hom y y)
    (d : B.Hom (F.obj x) (F.obj y)) :
    (extendMultiplierMap hF m).actLeft ((F.map s).actLeft d) = (F.map (m.left s)).actLeft d := by
  obtain ⟨u, v, -, -, rfl, -⟩ := B.exists_comp_left_eq d
  rw [MultiplierHom.actLeft_comp, MultiplierHom.actLeft_comp, MultiplierHom.actLeft_comp,
    MultiplierHom.actLeft_eq_left (extendMultiplierMap hF m)]
  exact congrArg (B.comp · v) (extendLeftCLM_gen hF m s u)

lemma eq_of_left_eq_on_gen {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    {x y : A.Obj} {m₁ m₂ : MultiplierHom B (F.obj x) (F.obj y)}
    (h : ∀ (a : A.Hom x x) (b : B.Hom (F.obj x) (F.obj x)),
      m₁.left ((F.map a).actLeft b) = m₂.left ((F.map a).actLeft b)) : m₁ = m₂ :=
  MultiplierHom.ext_left (ContinuousLinearMap.ext fun b ↦
    clm_eq_on_dense_span (dense_leftActionSpan_of_isNonDegenerate hF x x) m₁.left m₂.left
      (by rintro _ ⟨a, b₀, rfl⟩; exact h a b₀) b)

/-- The unique unital $C^*$-functor `A.multiplier → B.multiplier` extending a non-degenerate
$C^*$-functor `F : A → B.multiplier`. -/
noncomputable def extendMultiplier (F : CStarFunctor A B.multiplier) (hF : F.IsNonDegenerate) :
    CStarFunctor A.multiplier B.multiplier where
  obj := F.obj; map := extendMultiplierMap hF
  map_add m₁ m₂ := eq_of_left_eq_on_gen hF fun a b ↦ by
    rw [MultiplierHom.add_left, add_apply]
    change extendLeftCLM hF (m₁ + m₂) ((F.map a).actLeft b) =
      extendLeftCLM hF m₁ ((F.map a).actLeft b) + extendLeftCLM hF m₂ ((F.map a).actLeft b)
    simp only [extendLeftCLM_gen, MultiplierHom.add_left, add_apply, F.map_add,
      MultiplierHom.actLeft_add_multiplier]
  map_smul c m := eq_of_left_eq_on_gen hF fun a b ↦ by
    rw [MultiplierHom.smul_left, smul_apply]
    change extendLeftCLM hF (c • m) ((F.map a).actLeft b) =
      c • extendLeftCLM hF m ((F.map a).actLeft b)
    simp only [extendLeftCLM_gen, MultiplierHom.smul_left, smul_apply, F.map_smul,
      MultiplierHom.actLeft_smul_multiplier]
  map_comp m₂ m₁ := eq_of_left_eq_on_gen hF fun a b ↦ by
    rw [MultiplierHom.comp_left]
    change extendLeftCLM hF (A.multiplier.comp m₂ m₁) ((F.map a).actLeft b) =
      (extendMultiplierMap hF m₂).actLeft (extendLeftCLM hF m₁ ((F.map a).actLeft b))
    obtain ⟨s, t, -, -, hst, -⟩ := A.exists_comp_left_eq (m₁.left a)
    rw [extendLeftCLM_gen, extendLeftCLM_gen, MultiplierHom.comp_left, hst,
      MultiplierHom.actLeft_comp, MultiplierHom.actLeft_eq_left m₂ s, F.map_comp, F.map_comp,
      CStarCategory.multiplier_comp, CStarCategory.multiplier_comp,
      MultiplierHom.actLeft_comp_multiplier, MultiplierHom.actLeft_comp_multiplier,
      extendMultiplierMap_actLeft_gen]
  map_starHom m := eq_of_left_eq_on_gen hF fun g b ↦ by
    rw [MultiplierHom.starHom_left]
    change extendLeftCLM hF (A.multiplier.starHom m) ((F.map g).actLeft b) =
      B.starHom ((extendRightCLM hF m) (B.starHom ((F.map g).actLeft b)))
    rw [extendLeftCLM_gen, MultiplierHom.starHom_left, F.map_starHom,
      CStarCategory.multiplier_starHom, MultiplierHom.actLeft_starHom,
      show B.starHom ((F.map g).actLeft b) = (F.map (A.starHom g)).actRight (B.starHom b) by
        rw [F.map_starHom, CStarCategory.multiplier_starHom]
        exact MultiplierHom.starHom_actLeft _ _,
      extendRightCLM_gen]

@[simp, grind =] lemma extendMultiplier_obj (F : CStarFunctor A B.multiplier)
    (hF : F.IsNonDegenerate) (x : A.Obj) : (F.extendMultiplier hF).obj x = F.obj x := rfl

/-- `F.extendMultiplier hF` agrees with `F` on morphisms in the image of `kappa A`. -/
@[simp, grind =] theorem extendMultiplier_map_kappa (F : CStarFunctor A B.multiplier)
    (hF : F.IsNonDegenerate) {x y : A.Obj} (a : A.Hom x y) :
    (F.extendMultiplier hF).map ((CStarCategory.kappa A).map a) = F.map a := by
  let k_a : A.multiplier.Hom x y := (CStarCategory.kappa A).map a
  change extendMultiplierMap hF k_a = F.map a; refine eq_of_left_eq_on_gen hF fun f b ↦ ?_
  change extendLeftCLM hF k_a ((F.map f).actLeft b) = (F.map a).left ((F.map f).actLeft b)
  rw [extendLeftCLM_gen, CStarCategory.kappa_map_left A a f, F.map_comp,
    CStarCategory.multiplier_comp, MultiplierHom.actLeft_comp_multiplier,
    MultiplierHom.actLeft_eq_left]

/-- `F.extendMultiplier hF` extends `F` along `kappa A`. -/
theorem extendMultiplier_comp_kappa (F : CStarFunctor A B.multiplier) (hF : F.IsNonDegenerate) :
    (F.extendMultiplier hF).comp (CStarCategory.kappa A) = F :=
  CStarFunctor.ext rfl (heq_of_eq (funext fun _ ↦ funext fun _ ↦ funext
    (F.extendMultiplier_map_kappa hF)))

/-- `F.extendMultiplier hF` is a unital $C^*$-functor. -/
theorem extendMultiplier_isUnitalFunctor (F : CStarFunctor A B.multiplier)
    (hF : F.IsNonDegenerate) : (F.extendMultiplier hF).IsUnitalFunctor := fun x ↦ by
  change extendMultiplierMap hF (A.multiplier.idObj x) = B.multiplier.idObj (F.obj x)
  refine eq_of_left_eq_on_gen hF fun a b ↦ ?_
  change extendLeftCLM hF (A.multiplier.idObj x) ((F.map a).actLeft b) =
    (B.multiplier.idObj (F.obj x)).left ((F.map a).actLeft b)
  rw [extendLeftCLM_gen, CStarCategory.multiplier_idObj, CStarCategory.multiplier_idObj,
    MultiplierHom.id_left, ContinuousLinearMap.id_apply, MultiplierHom.id_left,
    ContinuousLinearMap.id_apply, MultiplierHom.actLeft_eq_left]

/-- `F.extendMultiplier hF` is ultrastrongly continuous on every norm-bounded ball. -/
theorem extendMultiplier_isUltrastrongContinuousOnBounded (F : CStarFunctor A B.multiplier)
    (hF : F.IsNonDegenerate) : (F.extendMultiplier hF).IsUltrastrongContinuousOnBounded := by
  intro x y R m _; let _ : TopologicalSpace (A.multiplier.Hom x y) := A.ultrastrongTopology x y
  let l : Filter (A.multiplier.Hom x y) := 𝓝[Metric.closedBall (0 : A.multiplier.Hom x y) R] m
  have hl_t : Tendsto (fun t ↦ t - m) l (𝓝 (0 : A.multiplier.Hom x y)) := by
    have h1 := (tendsto_id : Tendsto _root_.id l l).mono_right nhdsWithin_le_nhds
    rw [A.tendsto_ultrastrong_iff_end] at h1 ⊢
    exact ⟨fun a ↦ by simpa [tendsto_sub_nhds_zero_iff] using h1.1 a,
      fun b ↦ by simpa [tendsto_sub_nhds_zero_iff] using h1.2 b⟩
  have hl_bdd : ∀ᶠ t in l, ‖t - m‖ ≤ R + ‖m‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    linarith [norm_sub_le t m,
      show ‖t‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using ht]
  let g : A.multiplier.Hom x y → B.multiplier.Hom (F.obj x) (F.obj y) :=
    fun t ↦ (F.extendMultiplier hF).map t
  have hsub : Tendsto (fun t ↦ g (t - m)) l
      (@nhds _ (B.ultrastrongTopology (F.obj x) (F.obj y)) 0) := by
    rw [B.tendsto_ultrastrong_iff_end]; rw [A.tendsto_ultrastrong_iff_end] at hl_t
    refine ⟨fun b ↦ CStarCategory.tendsto_zero_of_dense_of_bdd
        (dense_leftActionSpan_of_isNonDegenerate hF x x) (fun t ↦ (g (t - m)).left)
        ⟨R + ‖m‖, by filter_upwards [hl_bdd] with t ht; rw [← MultiplierHom.norm_def]
                     exact ((F.extendMultiplier hF).norm_map_le (t - m)).trans ht⟩
        (fun _ hd ↦ tendsto_zero_on_span _ (by
          rintro _ ⟨a, b₀, rfl⟩
          have hta := F.map_zero ▸ ((F.continuous_map x y).tendsto 0).comp
            (by simpa only [MultiplierHom.zero_left, zero_apply] using hl_t.1 a)
          exact ((tendsto_actLeft_of_tendsto hta b₀).congr fun t ↦
            (extendLeftCLM_gen hF (t - m) a b₀).symm).trans (by simp)) hd) b,
      fun c ↦ CStarCategory.tendsto_zero_of_dense_of_bdd
        (dense_rightActionSpan_of_isNonDegenerate hF y y) (fun t ↦ (g (t - m)).right)
        ⟨R + ‖m‖, by
          filter_upwards [hl_bdd] with t ht; rw [← MultiplierHom.norm_eq_norm_right]
          exact ((F.extendMultiplier hF).norm_map_le (t - m)).trans ht⟩
        (fun _ hd ↦ tendsto_zero_on_span _ (by
          rintro _ ⟨g₀, c₀, rfl⟩
          have htg := F.map_zero ▸ ((F.continuous_map x y).tendsto 0).comp
            (by simpa only [MultiplierHom.zero_right, zero_apply] using hl_t.2 g₀)
          exact ((tendsto_actRight_of_tendsto htg c₀).congr fun t ↦
            (extendRightCLM_gen hF (t - m) g₀ c₀).symm).trans (by simp)) hd) c⟩
  change Tendsto g l (@nhds _ (B.ultrastrongTopology (F.obj x) (F.obj y)) (g m))
  rw [B.tendsto_ultrastrong_iff_end] at hsub ⊢
  refine ⟨fun b ↦ tendsto_sub_nhds_zero_iff.mp ?_, fun c ↦ tendsto_sub_nhds_zero_iff.mp ?_⟩
  · simpa only [MultiplierHom.zero_left, zero_apply] using (hsub.1 b).congr fun t ↦ by
      dsimp only [g]; rw [(F.extendMultiplier hF).map_sub, MultiplierHom.sub_left]; rfl
  · simpa only [MultiplierHom.zero_right, zero_apply] using (hsub.2 c).congr fun t ↦ by
      dsimp only [g]; rw [(F.extendMultiplier hF).map_sub, MultiplierHom.sub_right]; rfl

/-- Uniqueness of the multiplier extension: any $C^*$-functor `G : A.multiplier → B.multiplier`
satisfying `G ∘ κ_A = F` (for non-degenerate `F`) equals `F.extendMultiplier hF`. -/
theorem extendMultiplier_unique {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate)
    (G : CStarFunctor A.multiplier B.multiplier) (hG : G.comp (CStarCategory.kappa A) = F) :
    G = F.extendMultiplier hF := by
  have hobj : G.obj = F.obj := congrArg CStarFunctor.obj hG
  cases G with | mk obj map map_add map_smul map_comp map_starHom =>
  dsimp only at hobj; subst hobj
  have hmap_k : ∀ {x y : A.Obj} (a : A.Hom x y), map ((CStarCategory.kappa A).map a) = F.map a :=
    fun {x y} a ↦ congrFun (congrFun (congrFun (eq_of_heq (CStarFunctor.mk.inj hG).2) x) y) a
  refine CStarFunctor.ext rfl (heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun m ↦
    eq_of_left_eq_on_gen hF fun a b ↦ ?_))
  change (map m).left ((F.map a).actLeft b) = extendLeftCLM hF m ((F.map a).actLeft b)
  rw [extendLeftCLM_gen]
  have hmk : A.multiplier.comp m ((CStarCategory.kappa A).map a) =
      (CStarCategory.kappa A).map (m.left a) := by
    simpa [MultiplierHom.actLeft_eq_left] using CStarCategory.comp_kappa_map A m a
  have hcomp : B.multiplier.comp (map m) (F.map a) = F.map (m.left a) := by
    rw [← hmap_k a, ← hmap_k (m.left a)]
    exact (map_comp m ((CStarCategory.kappa A).map a)).symm.trans (congrArg map hmk)
  simpa [MultiplierHom.comp_left] using
    congrArg (fun t : MultiplierHom B (F.obj x) (F.obj y) ↦ t.left b) hcomp

private lemma tendsto_ultrastrong_closedBall {G : CStarFunctor A.multiplier B.multiplier}
    (hG : G.IsUltrastrongContinuousOnBounded) {x y : A.Obj} {R : ℝ}
    {m : A.multiplier.Hom x y} (hm : m ∈ Metric.closedBall (0 : A.multiplier.Hom x y) R)
    {ι : Type*} {l : Filter ι} {f : ι → A.multiplier.Hom x y}
    (ht : Tendsto f l (@nhds _ (A.ultrastrongTopology x y) m))
    (hbdd : ∀ᶠ i in l, f i ∈ Metric.closedBall (0 : A.multiplier.Hom x y) R) :
    Tendsto (fun i ↦ G.map (f i)) l
      (@nhds _ (B.ultrastrongTopology (G.obj x) (G.obj y)) (G.map m)) :=
  (@ContinuousWithinAt.tendsto _ _ (A.ultrastrongTopology x y)
    (B.ultrastrongTopology (G.obj x) (G.obj y)) _ _ _ (hG x y R m hm)).comp
    (@tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ _
      (A.ultrastrongTopology x y) _ _ _ _ ht hbdd)

/-- Any unital $C^*$-functor `G : A.multiplier → B.multiplier` that is ultrastrongly continuous on
norm-bounded subsets restricts along `kappa A` to a non-degenerate $C^*$-functor. -/
theorem isNonDegenerate_comp_kappa_of_isUnital_of_isUltrastrongContinuous
    (G : CStarFunctor A.multiplier B.multiplier) (hGunital : G.IsUnitalFunctor)
    (hGcont : G.IsUltrastrongContinuousOnBounded) :
    (G.comp (CStarCategory.kappa A)).IsNonDegenerate := by
  rw [isNonDegenerate_iff_end]; intro y; rw [Submodule.eq_top_iff']; intro b
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom y y)
  have ht_G := tendsto_ultrastrong_closedBall hGcont
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact ContinuousLinearMap.norm_id_le :
      A.multiplier.idObj y ∈ Metric.closedBall (0 : A.multiplier.Hom y y) 1)
    (f := fun e : A.Hom y y ↦ ((CStarCategory.kappa A).map e : A.multiplier.Hom y y))
    (A.tendsto_kappa_approxUnit_idObj_ultrastrong hl.toIsApproximateUnit) (by
      filter_upwards [hl.eventually_norm] with e he
      change dist ((CStarCategory.kappa A).map e : A.multiplier.Hom y y) 0 ≤ 1
      rw [dist_zero_right, CStarCategory.norm_kappa_map]; exact he)
  rw [hGunital y] at ht_G; let b' : B.Hom (G.obj y) (G.obj y) := b
  have hb := (B.tendsto_ultrastrong_iff.mp ht_G).1 (G.obj y) b'
  rw [CStarCategory.multiplier_idObj, MultiplierHom.actLeft_id] at hb
  exact mem_closure_of_tendsto hb
    (Eventually.of_forall fun e ↦ Submodule.subset_span ⟨e, b', rfl⟩)

/-- Five-way equivalence characterizing non-degenerate $C^*$-functors `F : A → B.multiplier`. -/
theorem isNonDegenerate_tfae (F : CStarFunctor A B.multiplier) :
    List.TFAE
      [ F.IsNonDegenerate,
        ∀ x y : A.Obj, (F.rightActionSpan x y).topologicalClosure = ⊤,
        ∀ (x y : A.Obj) (l : Filter (A.Hom y y)),
          l.IsApproximateUnit → (∃ K : ℝ, ∀ᶠ e in l, ‖e‖ ≤ K) →
          ∀ b : B.Hom (F.obj x) (F.obj y), Tendsto (fun e ↦ (F.map e).actLeft b) l (𝓝 b),
        ∀ (x y : A.Obj) (l : Filter (A.Hom x x)),
          l.IsApproximateUnit → (∃ K : ℝ, ∀ᶠ e in l, ‖e‖ ≤ K) →
          ∀ b : B.Hom (F.obj x) (F.obj y), Tendsto (fun e ↦ (F.map e).actRight b) l (𝓝 b),
        ∃! G : CStarFunctor A.multiplier B.multiplier,
          G.comp (CStarCategory.kappa A) = F ∧ G.IsUnitalFunctor ∧
            G.IsUltrastrongContinuousOnBounded ] := by
  tfae_have 1 ↔ 2 := isNonDegenerate_iff_rightActionSpan F
  tfae_have 1 → 3 := fun hF _ _ _ hl hbdd b ↦
    tendsto_actLeft_approxUnit_of_isNonDegenerate hF hl hbdd b
  tfae_have 1 → 4 := fun hF _ _ _ hl hbdd b ↦
    tendsto_actRight_approxUnit_of_isNonDegenerate hF hl hbdd b
  tfae_have 3 → 1 := fun h3 x y ↦ Submodule.eq_top_iff'.mpr fun b ↦
    let hl := CStarAlgebra.increasingApproximateUnit (A.Hom y y)
    mem_closure_of_tendsto (h3 x y _ hl.toIsApproximateUnit ⟨1, hl.eventually_norm⟩ b)
      (Eventually.of_forall fun e ↦ Submodule.subset_span ⟨e, b, rfl⟩)
  tfae_have 4 → 2 := fun h4 x y ↦ Submodule.eq_top_iff'.mpr fun b ↦
    let hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
    mem_closure_of_tendsto (h4 x y _ hl.toIsApproximateUnit ⟨1, hl.eventually_norm⟩ b)
      (Eventually.of_forall fun e ↦ Submodule.subset_span ⟨e, b, rfl⟩)
  tfae_have 1 → 5 := fun hF ↦ ⟨F.extendMultiplier hF, ⟨F.extendMultiplier_comp_kappa hF,
      F.extendMultiplier_isUnitalFunctor hF,
      F.extendMultiplier_isUltrastrongContinuousOnBounded hF⟩,
    fun G ⟨hG, _, _⟩ ↦ extendMultiplier_unique hF G hG⟩
  tfae_have 5 → 1 := fun ⟨G, ⟨hG, hGunital, hGcont⟩, _⟩ ↦ hG ▸
    isNonDegenerate_comp_kappa_of_isUnital_of_isUltrastrongContinuous G hGunital hGcont
  tfae_finish

/-- Characterization of non-degeneracy via ultrastrong convergence of bounded approximate units to
the identity multiplier on every object. -/
theorem isNonDegenerate_iff_tendsto_ultrastrong (F : CStarFunctor A B.multiplier) :
    F.IsNonDegenerate ↔ ∀ (x : A.Obj) (l : Filter (A.Hom x x)),
      l.IsApproximateUnit → (∃ K : ℝ, ∀ᶠ e in l, ‖e‖ ≤ K) → Tendsto (@F.map x x) l
        (@nhds _ (B.ultrastrongTopology (F.obj x) (F.obj x)) (B.multiplier.idObj (F.obj x))) := by
  refine ⟨fun hF x l hl hbdd ↦ B.tendsto_ultrastrong_iff.mpr
    ⟨fun _ b ↦ by simpa using tendsto_actLeft_approxUnit_of_isNonDegenerate hF hl hbdd b,
     fun _ b ↦ by simpa using tendsto_actRight_approxUnit_of_isNonDegenerate hF hl hbdd b⟩,
    fun h ↦ (isNonDegenerate_iff_end F).mpr fun x ↦ Submodule.eq_top_iff'.mpr fun b ↦ ?_⟩
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
  exact mem_closure_of_tendsto (by simpa using (B.tendsto_ultrastrong_iff.mp
      (h x _ hl.toIsApproximateUnit ⟨1, hl.eventually_norm⟩)).1 (F.obj x) b)
    (Eventually.of_forall fun e ↦ Submodule.subset_span ⟨e, b, rfl⟩)

/-- Every increasing approximate unit of `A.Hom x x` is mapped by a non-degenerate functor
`F : A → B.multiplier` to a net converging ultrastrongly to `B.multiplier.idObj (F.obj x)`. -/
theorem tendsto_ultrastrong_of_isIncreasingApproximateUnit
    {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate) {x : A.Obj}
    {l : Filter (A.Hom x x)} (hl : l.IsIncreasingApproximateUnit) : Tendsto (@F.map x x) l
      (@nhds _ (B.ultrastrongTopology (F.obj x) (F.obj x)) (B.multiplier.idObj (F.obj x))) :=
  (isNonDegenerate_iff_tendsto_ultrastrong F).mp hF x l hl.toIsApproximateUnit
    ⟨1, hl.eventually_norm⟩

/-- The canonical embedding `kappa A : A → A.multiplier` is non-degenerate. -/
theorem kappa_isNonDegenerate (A : CStarCategory.{u, v}) :
    (CStarCategory.kappa A).IsNonDegenerate :=
  ((isNonDegenerate_tfae (CStarCategory.kappa A)).out 3 1).mp fun _ _ _ hl _ b ↦
    (A.tendsto_comp_approxUnit_left b hl).congr fun e ↦ (CStarCategory.actLeft_kappa A e b).symm

/-- The multiplier extension of `kappa A : A → A.multiplier` is `CStarFunctor.id A.multiplier`. -/
@[simp, grind =] theorem extendMultiplier_kappa (A : CStarCategory.{u, v}) :
    (CStarCategory.kappa A).extendMultiplier (kappa_isNonDegenerate A) =
      CStarFunctor.id A.multiplier :=
  (extendMultiplier_unique (kappa_isNonDegenerate A) (CStarFunctor.id A.multiplier)
    (by ext <;> rfl)).symm

/-- Every full $C^*$-functor `F : A → B` is non-degenerate (`IsNonDegenerateTo`). In particular,
every full and faithful $C^*$-functor (such as `A.toAdditiveHull`) is non-degenerate. -/
theorem isNonDegenerateTo_of_isFull {F : CStarFunctor A B} (hFull : F.IsFull) :
    F.IsNonDegenerateTo := by
  rw [isNonDegenerateTo_iff, isNonDegenerate_iff_end]; intro x; rw [Submodule.eq_top_iff']; intro b
  have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x); obtain ⟨a, rfl⟩ := hFull b
  exact mem_closure_of_tendsto ((((F.continuous_map x x).tendsto a).comp
      (hl.toIsApproximateUnit.tendsto_mul_right a)).congr (fun e ↦ by
        simp [A.end_mul_def, F.map_comp]))
    (Eventually.of_forall fun e ↦ Submodule.subset_span
      ⟨e, F.map a, CStarCategory.actLeft_kappa B _ _⟩)

/-! ### Composition of non-degenerate $C^*$-functors and `BoundedNatTrans` lifting -/

/-- Composition of non-degenerate functors `G : B → C.multiplier` and `F : A → B.multiplier`,
defined as `(G.extendMultiplier hG).comp F : A → C.multiplier`. -/
noncomputable def compNonDegenerate (G : CStarFunctor B C.multiplier) (hG : G.IsNonDegenerate)
    (F : CStarFunctor A B.multiplier) : CStarFunctor A C.multiplier :=
  (G.extendMultiplier hG).comp F

lemma compNonDegenerate_def (G : CStarFunctor B C.multiplier) (hG : G.IsNonDegenerate)
    (F : CStarFunctor A B.multiplier) :
    G.compNonDegenerate hG F = (G.extendMultiplier hG).comp F := rfl

@[simp, grind =] lemma compNonDegenerate_obj (G : CStarFunctor B C.multiplier)
    (hG : G.IsNonDegenerate) (F : CStarFunctor A B.multiplier) (x : A.Obj) :
    (G.compNonDegenerate hG F).obj x = G.obj (F.obj x) := rfl

@[simp, grind =] lemma compNonDegenerate_map (G : CStarFunctor B C.multiplier)
    (hG : G.IsNonDegenerate) (F : CStarFunctor A B.multiplier) {x y : A.Obj} (a : A.Hom x y) :
    (G.compNonDegenerate hG F).map a = (G.extendMultiplier hG).map (F.map a) := rfl

/-- Composition of ultrastrongly-continuous-on-bounded $C^*$-functors is ultrastrongly continuous
on bounded subsets. -/
theorem IsUltrastrongContinuousOnBounded.comp
    {G : CStarFunctor B.multiplier C.multiplier} {F : CStarFunctor A.multiplier B.multiplier}
    (hG : G.IsUltrastrongContinuousOnBounded) (hF : F.IsUltrastrongContinuousOnBounded) :
    (G.comp F).IsUltrastrongContinuousOnBounded := fun x y R ↦
  @ContinuousOn.comp _ _ _ (A.ultrastrongTopology x y)
    (B.ultrastrongTopology (F.obj x) (F.obj y))
    (C.ultrastrongTopology (G.obj (F.obj x)) (G.obj (F.obj y))) _ _ _ _
    (hG (F.obj x) (F.obj y) R) (hF x y R) fun m hm ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢; exact (F.norm_map_le m).trans hm

private lemma comp_extendMultiplier_comp_kappa {G : CStarFunctor B C.multiplier}
    (hG : G.IsNonDegenerate) {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate) :
    ((G.extendMultiplier hG).comp (F.extendMultiplier hF)).comp (CStarCategory.kappa A) =
      G.compNonDegenerate hG F :=
  CStarFunctor.ext rfl (heq_of_eq (funext fun _ ↦ funext fun _ ↦ funext fun a ↦
    congrArg (G.extendMultiplier hG).map (F.extendMultiplier_map_kappa hF a)))

/-- The composition of two non-degenerate $C^*$-functors is non-degenerate. -/
theorem isNonDegenerate_compNonDegenerate {G : CStarFunctor B C.multiplier}
    (hG : G.IsNonDegenerate) {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate) :
    (G.compNonDegenerate hG F).IsNonDegenerate :=
  (comp_extendMultiplier_comp_kappa hG hF) ▸
    isNonDegenerate_comp_kappa_of_isUnital_of_isUltrastrongContinuous
      ((G.extendMultiplier hG).comp (F.extendMultiplier hF))
      (fun x ↦ by dsimp only [CStarFunctor.comp_obj, CStarFunctor.comp_map]
                  rw [F.extendMultiplier_isUnitalFunctor hF x, G.extendMultiplier_isUnitalFunctor])
      ((G.extendMultiplier_isUltrastrongContinuousOnBounded hG).comp
        (F.extendMultiplier_isUltrastrongContinuousOnBounded hF))

/-- Multiplier extension commutes with composition of non-degenerate functors. -/
theorem extendMultiplier_compNonDegenerate {G : CStarFunctor B C.multiplier}
    (hG : G.IsNonDegenerate) {F : CStarFunctor A B.multiplier} (hF : F.IsNonDegenerate) :
    (G.compNonDegenerate hG F).extendMultiplier (isNonDegenerate_compNonDegenerate hG hF) =
      (G.extendMultiplier hG).comp (F.extendMultiplier hF) :=
  (extendMultiplier_unique (isNonDegenerate_compNonDegenerate hG hF)
    ((G.extendMultiplier hG).comp (F.extendMultiplier hF))
    (comp_extendMultiplier_comp_kappa hG hF)).symm

/-- Associativity of non-degenerate functor composition. -/
theorem compNonDegenerate_assoc {D : CStarCategory.{u, v}}
    (H : CStarFunctor C D.multiplier) (hH : H.IsNonDegenerate)
    (G : CStarFunctor B C.multiplier) (hG : G.IsNonDegenerate) (F : CStarFunctor A B.multiplier) :
    (H.compNonDegenerate hH G).compNonDegenerate (isNonDegenerate_compNonDegenerate hH hG) F =
      H.compNonDegenerate hH (G.compNonDegenerate hG F) := by
  rw [compNonDegenerate_def, extendMultiplier_compNonDegenerate hH hG]; ext <;> rfl

/-- Left unit law for `compNonDegenerate` with `CStarCategory.kappa B`. -/
@[simp, grind =] theorem kappa_compNonDegenerate (F : CStarFunctor A B.multiplier) :
    (CStarCategory.kappa B).compNonDegenerate (kappa_isNonDegenerate B) F = F := by
  change ((CStarCategory.kappa B).extendMultiplier (kappa_isNonDegenerate B)).comp F = F
  rw [extendMultiplier_kappa, CStarFunctor.id_comp]

/-- Right unit law for `compNonDegenerate` with `CStarCategory.kappa A`. -/
@[simp, grind =] theorem compNonDegenerate_kappa (G : CStarFunctor A B.multiplier)
    (hG : G.IsNonDegenerate) : G.compNonDegenerate hG (CStarCategory.kappa A) = G :=
  G.extendMultiplier_comp_kappa hG

end CStarFunctor

/-! ### Lifting `BoundedNatTrans` to multiplier extensions -/

namespace BoundedNatTrans

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

/-- Every bounded natural transformation `η : BoundedNatTrans F₁ F₂` between non-degenerate
functors `F₁, F₂ : A → B.multiplier` extends uniquely to a bounded natural transformation
`(F₁.extendMultiplier h₁) ⟹ (F₂.extendMultiplier h₂)` with equal components. -/
def extendMultiplier {F₁ F₂ : CStarFunctor A B.multiplier} (h₁ : F₁.IsNonDegenerate)
    (h₂ : F₂.IsNonDegenerate) (η : BoundedNatTrans F₁ F₂) :
    BoundedNatTrans (F₁.extendMultiplier h₁) (F₂.extendMultiplier h₂) where
  app := η.app
  naturality {x y} m := by
    have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
    have hm_mem : m ∈ Metric.closedBall (0 : A.multiplier.Hom x y) (‖m‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hbdd : ∀ᶠ e in CStarAlgebra.approximateUnit (A.Hom x x),
        ((CStarCategory.kappa A).map (m.left e) : A.multiplier.Hom x y) ∈
          Metric.closedBall (0 : A.multiplier.Hom x y) (‖m‖ + 1) := by
      filter_upwards [hl.eventually_norm] with e he
      change dist ((CStarCategory.kappa A).map (m.left e) : A.multiplier.Hom x y) 0 ≤ ‖m‖ + 1
      rw [dist_zero_right, CStarCategory.norm_kappa_map]
      exact ((m.left.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)).trans
        (by rw [MultiplierHom.norm_def m]; linarith)
    have h1 := (CStarFunctor.tendsto_ultrastrong_closedBall
      (F₁.extendMultiplier_isUltrastrongContinuousOnBounded h₁) hm_mem
      (A.tendsto_kappa_left_approxUnit_ultrastrong m) hbdd).congr
      (fun e ↦ F₁.extendMultiplier_map_kappa h₁ (m.left e))
    have h2 := (CStarFunctor.tendsto_ultrastrong_closedBall
      (F₂.extendMultiplier_isUltrastrongContinuousOnBounded h₂) hm_mem
      (A.tendsto_kappa_left_approxUnit_ultrastrong m) hbdd).congr
      (fun e ↦ F₂.extendMultiplier_map_kappa h₂ (m.left e))
    exact @tendsto_nhds_unique _ _ (B.ultrastrongTopology (F₁.obj x) (F₂.obj y))
      (B.t2Space_ultrastrongTopology (F₁.obj x) (F₂.obj y)) _ _ _ _ _
      ((@Continuous.tendsto _ _ (B.ultrastrongTopology (F₁.obj x) (F₁.obj y))
        (B.ultrastrongTopology (F₁.obj x) (F₂.obj y)) _
        (B.continuous_comp_left_ultrastrongTopology (η.app y)) _).comp h1)
      (((@Continuous.tendsto _ _ (B.ultrastrongTopology (F₂.obj x) (F₂.obj y))
        (B.ultrastrongTopology (F₁.obj x) (F₂.obj y)) _
        (B.continuous_comp_right_ultrastrongTopology (η.app x)) _).comp h2).congr
        fun e ↦ (η.naturality (m.left e)).symm)
  bdd := η.bdd

@[simp, grind =] lemma extendMultiplier_app {F₁ F₂ : CStarFunctor A B.multiplier}
    (h₁ : F₁.IsNonDegenerate) (h₂ : F₂.IsNonDegenerate) (η : BoundedNatTrans F₁ F₂)
    (x : A.Obj) : (η.extendMultiplier h₁ h₂).app x = η.app x := rfl

/-- Restriction of a bounded natural transformation between extensions along `kappa A`. -/
def restrictKappa {F₁ F₂ : CStarFunctor A B.multiplier} (h₁ : F₁.IsNonDegenerate)
    (h₂ : F₂.IsNonDegenerate)
    (θ : BoundedNatTrans (F₁.extendMultiplier h₁) (F₂.extendMultiplier h₂)) :
    BoundedNatTrans F₁ F₂ where
  app := θ.app
  naturality {x y} a := by
    have hnat := θ.naturality ((CStarCategory.kappa A).map a)
    rwa [CStarFunctor.extendMultiplier_map_kappa, CStarFunctor.extendMultiplier_map_kappa] at hnat
  bdd := θ.bdd

@[simp, grind =] lemma restrictKappa_app {F₁ F₂ : CStarFunctor A B.multiplier}
    (h₁ : F₁.IsNonDegenerate) (h₂ : F₂.IsNonDegenerate)
    (θ : BoundedNatTrans (F₁.extendMultiplier h₁) (F₂.extendMultiplier h₂)) (x : A.Obj) :
    (restrictKappa h₁ h₂ θ).app x = θ.app x := rfl

@[simp, grind =] lemma restrictKappa_extendMultiplier {F₁ F₂ : CStarFunctor A B.multiplier}
    (h₁ : F₁.IsNonDegenerate) (h₂ : F₂.IsNonDegenerate) (η : BoundedNatTrans F₁ F₂) :
    restrictKappa h₁ h₂ (η.extendMultiplier h₁ h₂) = η := rfl

/-- Uniqueness of the lift `η.extendMultiplier h₁ h₂`: any bounded natural transformation
between `F₁.extendMultiplier h₁` and `F₂.extendMultiplier h₂` restricting to `η` equals
`η.extendMultiplier`. -/
theorem extendMultiplier_unique {F₁ F₂ : CStarFunctor A B.multiplier}
    (h₁ : F₁.IsNonDegenerate) (h₂ : F₂.IsNonDegenerate) (η : BoundedNatTrans F₁ F₂)
    (θ : BoundedNatTrans (F₁.extendMultiplier h₁) (F₂.extendMultiplier h₂))
    (hθ : restrictKappa h₁ h₂ θ = η) : θ = η.extendMultiplier h₁ h₂ :=
  BoundedNatTrans.ext <| funext fun x ↦
    congrArg (fun ζ : BoundedNatTrans F₁ F₂ ↦ ζ.app x) hθ

@[simp, grind =] lemma extendMultiplier_id {F : CStarFunctor A B.multiplier}
    (hF : F.IsNonDegenerate) : (BoundedNatTrans.id F).extendMultiplier hF hF =
      BoundedNatTrans.id (F.extendMultiplier hF) := rfl

lemma extendMultiplier_comp {F₁ F₂ F₃ : CStarFunctor A B.multiplier}
    (h₁ : F₁.IsNonDegenerate) (h₂ : F₂.IsNonDegenerate) (h₃ : F₃.IsNonDegenerate)
    (η : BoundedNatTrans F₂ F₃) (θ : BoundedNatTrans F₁ F₂) :
    (η.comp θ).extendMultiplier h₁ h₃ =
      (η.extendMultiplier h₂ h₃).comp (θ.extendMultiplier h₁ h₂) := rfl

@[simp, grind =] lemma extendMultiplier_starHom {F₁ F₂ : CStarFunctor A B.multiplier}
    (h₁ : F₁.IsNonDegenerate) (h₂ : F₂.IsNonDegenerate) (η : BoundedNatTrans F₁ F₂) :
    η.starHom.extendMultiplier h₂ h₁ = (η.extendMultiplier h₁ h₂).starHom := rfl

@[simp, grind =] lemma norm_extendMultiplier {F₁ F₂ : CStarFunctor A B.multiplier}
    (h₁ : F₁.IsNonDegenerate) (h₂ : F₂.IsNonDegenerate) (η : BoundedNatTrans F₁ F₂) :
    ‖η.extendMultiplier h₁ h₂‖ = ‖η‖ := rfl

end BoundedNatTrans

/-! ### Unitary multiplier equivalences -/

/-- A unitary multiplier equivalence between $C^*$-categories `A` and `B` is a unitary
equivalence between `A.multiplier` and `B.multiplier` whose forward and backward functors are
ultrastrongly continuous on norm-bounded subsets. -/
structure UnitaryMultiplierEquivalence (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂})
    extends CStarCategory.UnitaryEquivalence A.multiplier B.multiplier where
  /-- Forward `A.multiplier → B.multiplier` is ultrastrongly continuous on bounded sets. -/
  isUltrastrongContinuous_functor : functor.IsUltrastrongContinuousOnBounded
  /-- Inverse `B.multiplier → A.multiplier` is ultrastrongly continuous on bounded sets. -/
  isUltrastrongContinuous_inverse : inverse.IsUltrastrongContinuousOnBounded

namespace UnitaryMultiplierEquivalence

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
variable {C : CStarCategory.{u₃, v₃}}

/-- Reflexive unitary multiplier equivalence on `A`. -/
noncomputable def refl (A : CStarCategory.{u, v}) : UnitaryMultiplierEquivalence A A where
  toUnitaryEquivalence := CStarCategory.UnitaryEquivalence.refl A.multiplier
  isUltrastrongContinuous_functor _ _ _ := @continuousOn_id _ (A.ultrastrongTopology _ _) _
  isUltrastrongContinuous_inverse _ _ _ := @continuousOn_id _ (A.ultrastrongTopology _ _) _

@[simp, grind =] lemma refl_functor (A : CStarCategory.{u, v}) :
    (refl A).functor = CStarFunctor.id A.multiplier := rfl

@[simp, grind =] lemma refl_inverse (A : CStarCategory.{u, v}) :
    (refl A).inverse = CStarFunctor.id A.multiplier := rfl

lemma symm_naturality {D : CStarCategory.{u, v}} [D.HasIdentities]
    {x₁ x₂ y₁ y₂ : D.Obj} {a : D.Hom x₁ y₁} {b : D.Hom x₂ y₂}
    {ux : D.UnitaryIso x₁ x₂} {uy : D.UnitaryIso y₁ y₂}
    (h : D.comp uy.hom a = D.comp b ux.hom) : D.comp uy.symm.hom b = D.comp a ux.symm.hom := by
  have h1 := congrArg (fun t ↦ D.comp (D.starHom uy.hom) (D.comp t (D.starHom ux.hom))) h
  rw [← D.comp_assoc (D.starHom uy.hom) (D.comp uy.hom a), ← D.comp_assoc (D.starHom uy.hom)
    uy.hom a, uy.starHom_comp_hom, D.idObj_comp, D.comp_assoc b ux.hom (D.starHom ux.hom),
    ux.hom_comp_starHom, D.comp_idObj] at h1; exact h1.symm

/-- Symmetry of unitary multiplier equivalences. -/
noncomputable def symm (e : UnitaryMultiplierEquivalence A B) :
    UnitaryMultiplierEquivalence B A where
  functor := e.inverse; inverse := e.functor
  isUnital_functor := e.isUnital_inverse; isUnital_inverse := e.isUnital_functor
  unitIso y := (e.counitIso y).symm
  unitIso_naturality g := symm_naturality (D := B.multiplier) (e.counitIso_naturality g)
  counitIso x := (e.unitIso x).symm
  counitIso_naturality f := symm_naturality (D := A.multiplier) (e.unitIso_naturality f)
  isUltrastrongContinuous_functor := e.isUltrastrongContinuous_inverse
  isUltrastrongContinuous_inverse := e.isUltrastrongContinuous_functor

@[simp, grind =] lemma symm_functor (e : UnitaryMultiplierEquivalence A B) :
    e.symm.functor = e.inverse := rfl

@[simp, grind =] lemma symm_inverse (e : UnitaryMultiplierEquivalence A B) :
    e.symm.inverse = e.functor := rfl

/-- Image of a `UnitaryIso` under a unital $C^*$-functor. -/
def mapUnitaryIso {D₁ : CStarCategory.{u₁, v₁}} {D₂ : CStarCategory.{u₂, v₂}}
    [D₁.HasIdentities] [D₂.HasIdentities] (F : CStarFunctor D₁ D₂) (hF : F.IsUnitalFunctor)
    {x y : D₁.Obj} (u : D₁.UnitaryIso x y) : D₂.UnitaryIso (F.obj x) (F.obj y) where
  hom := F.map u.hom
  starHom_comp_hom := by rw [← F.map_starHom, ← F.map_comp, u.starHom_comp_hom, hF x]
  hom_comp_starHom := by rw [← F.map_starHom, ← F.map_comp, u.hom_comp_starHom, hF y]

@[simp, grind =] lemma mapUnitaryIso_hom {D₁ : CStarCategory.{u₁, v₁}}
    {D₂ : CStarCategory.{u₂, v₂}} [D₁.HasIdentities] [D₂.HasIdentities]
    (F : CStarFunctor D₁ D₂) (hF : F.IsUnitalFunctor) {x y : D₁.Obj}
    (u : D₁.UnitaryIso x y) : (mapUnitaryIso F hF u).hom = F.map u.hom := rfl

/-- Transitivity (composition) of unitary multiplier equivalences. -/
noncomputable def trans (e₁ : UnitaryMultiplierEquivalence A B)
    (e₂ : UnitaryMultiplierEquivalence B C) : UnitaryMultiplierEquivalence A C where
  functor := e₂.functor.comp e₁.functor; inverse := e₁.inverse.comp e₂.inverse
  isUnital_functor x := by
    change e₂.functor.map (e₁.functor.map (A.multiplier.idObj x)) = _
    rw [e₁.isUnital_functor x, e₂.isUnital_functor (e₁.functor.obj x)]; rfl
  isUnital_inverse z := by
    change e₁.inverse.map (e₂.inverse.map (C.multiplier.idObj z)) = _
    rw [e₂.isUnital_inverse z, e₁.isUnital_inverse (e₂.inverse.obj z)]; rfl
  unitIso x := (e₁.unitIso x).trans
    (mapUnitaryIso e₁.inverse e₁.isUnital_inverse (e₂.unitIso (e₁.functor.obj x)))
  unitIso_naturality {x y} f := by
    change A.multiplier.comp (A.multiplier.comp (e₁.inverse.map
      (e₂.unitIso (e₁.functor.obj y)).hom) (e₁.unitIso y).hom) f = _
    rw [A.multiplier.comp_assoc, e₁.unitIso_naturality f, ← A.multiplier.comp_assoc,
      ← e₁.inverse.map_comp, e₂.unitIso_naturality (e₁.functor.map f),
      e₁.inverse.map_comp, A.multiplier.comp_assoc]; rfl
  counitIso z := (mapUnitaryIso e₂.functor e₂.isUnital_functor
    (e₁.counitIso (e₂.inverse.obj z))).trans (e₂.counitIso z)
  counitIso_naturality {x y} g := by
    change C.multiplier.comp (C.multiplier.comp (e₂.counitIso y).hom
        (e₂.functor.map (e₁.counitIso (e₂.inverse.obj y)).hom))
        (e₂.functor.map (e₁.functor.map (e₁.inverse.map (e₂.inverse.map g)))) = _
    rw [C.multiplier.comp_assoc, ← e₂.functor.map_comp, e₁.counitIso_naturality
      (e₂.inverse.map g), e₂.functor.map_comp, ← C.multiplier.comp_assoc,
      e₂.counitIso_naturality g, C.multiplier.comp_assoc]; rfl
  isUltrastrongContinuous_functor :=
    e₂.isUltrastrongContinuous_functor.comp e₁.isUltrastrongContinuous_functor
  isUltrastrongContinuous_inverse :=
    e₁.isUltrastrongContinuous_inverse.comp e₂.isUltrastrongContinuous_inverse

@[simp, grind =] lemma trans_functor (e₁ : UnitaryMultiplierEquivalence A B)
    (e₂ : UnitaryMultiplierEquivalence B C) :
    (e₁.trans e₂).functor = e₂.functor.comp e₁.functor := rfl

@[simp, grind =] lemma trans_inverse (e₁ : UnitaryMultiplierEquivalence A B)
    (e₂ : UnitaryMultiplierEquivalence B C) :
    (e₁.trans e₂).inverse = e₁.inverse.comp e₂.inverse := rfl

/-- Two $C^*$-categories `A` and `B` admit a `UnitaryMultiplierEquivalence` if and only if
`A.multiplier` and `B.multiplier` admit a `UnitaryEquivalence` whose forward and inverse functors
are ultrastrongly continuous on norm-bounded subsets. -/
theorem nonempty_iff (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂}) :
    Nonempty (UnitaryMultiplierEquivalence A B) ↔
      ∃ e : CStarCategory.UnitaryEquivalence A.multiplier B.multiplier,
        e.functor.IsUltrastrongContinuousOnBounded ∧
          e.inverse.IsUltrastrongContinuousOnBounded :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toUnitaryEquivalence, e.isUltrastrongContinuous_functor,
      e.isUltrastrongContinuous_inverse⟩, fun ⟨e, hf, hi⟩ ↦ ⟨⟨e, hf, hi⟩⟩⟩

/-- The restricted functor `e.functor ∘ κ_A : A → B.multiplier` is non-degenerate. -/
theorem isNonDegenerate_functor_comp_kappa (e : UnitaryMultiplierEquivalence A B) :
    (e.functor.comp (CStarCategory.kappa A)).IsNonDegenerate :=
  CStarFunctor.isNonDegenerate_comp_kappa_of_isUnital_of_isUltrastrongContinuous
    e.functor e.isUnital_functor e.isUltrastrongContinuous_functor

/-- The restricted inverse functor `e.inverse ∘ κ_B : B → A.multiplier` is non-degenerate. -/
theorem isNonDegenerate_inverse_comp_kappa (e : UnitaryMultiplierEquivalence A B) :
    (e.inverse.comp (CStarCategory.kappa B)).IsNonDegenerate :=
  CStarFunctor.isNonDegenerate_comp_kappa_of_isUnital_of_isUltrastrongContinuous
    e.inverse e.isUnital_inverse e.isUltrastrongContinuous_inverse

end UnitaryMultiplierEquivalence

namespace CStarFunctor

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
variable {C : CStarCategory.{u₃, v₃}}

/-- A $C^*$-functor `F : A → B.multiplier` is a *unitary multiplier equivalence* if `F` is
non-degenerate and there exists a non-degenerate $C^*$-functor `G : B → A.multiplier` whose
multiplier extensions `F.extendMultiplier` and `G.extendMultiplier` form a unitary equivalence
between `A.multiplier` and `B.multiplier`. -/
def IsUnitaryMultiplierEquivalence (F : CStarFunctor A B.multiplier) : Prop :=
  ∃ (hF : F.IsNonDegenerate) (G : CStarFunctor B A.multiplier) (hG : G.IsNonDegenerate)
    (e : CStarCategory.UnitaryEquivalence A.multiplier B.multiplier),
      e.functor = F.extendMultiplier hF ∧ e.inverse = G.extendMultiplier hG

lemma isUnitaryMultiplierEquivalence_def (F : CStarFunctor A B.multiplier) :
    F.IsUnitaryMultiplierEquivalence =
      (∃ (hF : F.IsNonDegenerate) (G : CStarFunctor B A.multiplier) (hG : G.IsNonDegenerate)
        (e : CStarCategory.UnitaryEquivalence A.multiplier B.multiplier),
          e.functor = F.extendMultiplier hF ∧ e.inverse = G.extendMultiplier hG) := rfl

lemma isUnitaryMultiplierEquivalence_iff (F : CStarFunctor A B.multiplier) :
    F.IsUnitaryMultiplierEquivalence ↔
      ∃ (hF : F.IsNonDegenerate) (G : CStarFunctor B A.multiplier) (hG : G.IsNonDegenerate)
        (e : CStarCategory.UnitaryEquivalence A.multiplier B.multiplier),
          e.functor = F.extendMultiplier hF ∧ e.inverse = G.extendMultiplier hG := Iff.rfl

/-- A $C^*$-functor `F : A → B` is a *unitary multiplier equivalence* if `κ_B ∘ F` is a unitary
multiplier equivalence `A → B.multiplier`. -/
def IsUnitaryMultiplierEquivalenceTo (F : CStarFunctor A B) : Prop :=
  ((CStarCategory.kappa B).comp F).IsUnitaryMultiplierEquivalence

lemma isUnitaryMultiplierEquivalenceTo_def (F : CStarFunctor A B) :
    F.IsUnitaryMultiplierEquivalenceTo =
      ((CStarCategory.kappa B).comp F).IsUnitaryMultiplierEquivalence := rfl

@[simp, grind =] lemma isUnitaryMultiplierEquivalenceTo_iff (F : CStarFunctor A B) :
    F.IsUnitaryMultiplierEquivalenceTo ↔
      ((CStarCategory.kappa B).comp F).IsUnitaryMultiplierEquivalence := Iff.rfl

/-- Every `F : CStarFunctor A B.multiplier` satisfying `F.IsUnitaryMultiplierEquivalence` is
non-degenerate. -/
theorem IsUnitaryMultiplierEquivalence.isNonDegenerate {F : CStarFunctor A B.multiplier}
    (h : F.IsUnitaryMultiplierEquivalence) : F.IsNonDegenerate := h.choose

/-- Upgrade `F.IsUnitaryMultiplierEquivalence` to a `UnitaryMultiplierEquivalence`. -/
noncomputable def IsUnitaryMultiplierEquivalence.toUnitaryMultiplierEquivalence
    {F : CStarFunctor A B.multiplier} (h : F.IsUnitaryMultiplierEquivalence) :
    UnitaryMultiplierEquivalence A B :=
  let hF := h.choose; let hG := h.choose_spec.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose_spec.choose
  let he := h.choose_spec.choose_spec.choose_spec.choose_spec
  { toUnitaryEquivalence := e
    isUltrastrongContinuous_functor :=
      he.1 ▸ F.extendMultiplier_isUltrastrongContinuousOnBounded hF
    isUltrastrongContinuous_inverse :=
      he.2 ▸ h.choose_spec.choose.extendMultiplier_isUltrastrongContinuousOnBounded hG }

/-- The canonical embedding `kappa A : A → A.multiplier` is a unitary multiplier equivalence. -/
theorem kappa_isUnitaryMultiplierEquivalence (A : CStarCategory.{u, v}) :
    (CStarCategory.kappa A).IsUnitaryMultiplierEquivalence :=
  ⟨kappa_isNonDegenerate A, CStarCategory.kappa A, kappa_isNonDegenerate A,
    CStarCategory.UnitaryEquivalence.refl A.multiplier,
    (extendMultiplier_kappa A).symm, (extendMultiplier_kappa A).symm⟩

/-- Composition of unitary multiplier equivalences is a unitary multiplier equivalence. -/
theorem IsUnitaryMultiplierEquivalence.compNonDegenerate
    {G : CStarFunctor B C.multiplier} (hG : G.IsUnitaryMultiplierEquivalence)
    {F : CStarFunctor A B.multiplier} (hF : F.IsUnitaryMultiplierEquivalence) :
    (G.compNonDegenerate hG.isNonDegenerate F).IsUnitaryMultiplierEquivalence := by
  have ⟨hF', F', hF'', eF, heF₁, heF₂⟩ := hF
  have ⟨hG', G', hG'', eG, heG₁, heG₂⟩ := hG
  let uF : UnitaryMultiplierEquivalence A B := ⟨eF,
    heF₁ ▸ F.extendMultiplier_isUltrastrongContinuousOnBounded hF',
    heF₂ ▸ F'.extendMultiplier_isUltrastrongContinuousOnBounded hF''⟩
  let uG : UnitaryMultiplierEquivalence B C := ⟨eG,
    heG₁ ▸ G.extendMultiplier_isUltrastrongContinuousOnBounded hG',
    heG₂ ▸ G'.extendMultiplier_isUltrastrongContinuousOnBounded hG''⟩
  refine ⟨isNonDegenerate_compNonDegenerate hG.isNonDegenerate hF',
    F'.compNonDegenerate hF'' G', isNonDegenerate_compNonDegenerate hF'' hG'',
    (uF.trans uG).toUnitaryEquivalence, ?_, ?_⟩
  · change eG.functor.comp eF.functor = _
    have hcomp : eG.functor.comp eF.functor =
        (G.extendMultiplier hG').comp (F.extendMultiplier hF') := by rw [heG₁, heF₁]
    rw [hcomp, ← extendMultiplier_compNonDegenerate hG' hF']
  · change eF.inverse.comp eG.inverse = _
    rw [heF₂, heG₂]; exact (extendMultiplier_compNonDegenerate hF'' hG'').symm

end CStarFunctor

namespace UnitaryMultiplierEquivalence

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

/-- Every `UnitaryMultiplierEquivalence A B` induces `IsUnitaryMultiplierEquivalence` on
`e.functor ∘ κ_A`. -/
theorem isUnitaryMultiplierEquivalence (e : UnitaryMultiplierEquivalence A B) :
    (e.functor.comp (CStarCategory.kappa A)).IsUnitaryMultiplierEquivalence :=
  ⟨e.isNonDegenerate_functor_comp_kappa, e.inverse.comp (CStarCategory.kappa B),
    e.isNonDegenerate_inverse_comp_kappa, e.toUnitaryEquivalence,
    CStarFunctor.extendMultiplier_unique _ e.functor rfl,
    CStarFunctor.extendMultiplier_unique _ e.inverse rfl⟩

/-- `A` and `B` admit a `UnitaryMultiplierEquivalence` if and only if there exists a $C^*$-functor
`F : A → B.multiplier` that is a unitary multiplier equivalence. -/
theorem nonempty_iff_exists_isUnitaryMultiplierEquivalence (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) : Nonempty (UnitaryMultiplierEquivalence A B) ↔
      ∃ F : CStarFunctor A B.multiplier, F.IsUnitaryMultiplierEquivalence :=
  ⟨fun ⟨e⟩ ↦ ⟨e.functor.comp (CStarCategory.kappa A), e.isUnitaryMultiplierEquivalence⟩,
    fun ⟨_, hF⟩ ↦ ⟨hF.toUnitaryMultiplierEquivalence⟩⟩

end UnitaryMultiplierEquivalence

/-! ### Multiplier direct sums and preservation by non-degenerate functors -/

namespace CStarCategory

/-- Every star projection in a $C^*$-category has norm at most `1`. -/
theorem norm_isStarProjection_le_one (B : CStarCategory.{u, v}) {s : B.Obj} {p : B.Hom s s}
    (hp : B.IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 = ‖p‖ := by rw [← B.norm_star_comp_self, hp.2, hp.1]
  nlinarith [norm_nonneg p]

/-- Any finite sum of pairwise orthogonal star projections in a $C^*$-category is a star
projection. -/
theorem isStarProjection_sum_of_orthogonal (B : CStarCategory.{u, v}) {ι : Type w} {s : B.Obj}
    (p : ι → B.Hom s s) (hp : ∀ i : ι, B.IsStarProjection (p i))
    (horth : ∀ i j : ι, i ≠ j → B.comp (p i) (p j) = 0) (K : Finset ι) :
    B.IsStarProjection (∑ i ∈ K, p i) := by
  classical
  refine ⟨?_, by rw [starHom_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hp i).2⟩
  rw [sum_comp]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [comp_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
    (fun hni ↦ absurd hi hni)]; exact (hp i).1

/-- Every finite sum of pairwise orthogonal star projections has norm at most `1`. -/
theorem norm_sum_orthogonal_isStarProjection_le_one (B : CStarCategory.{u, v}) {ι : Type w}
    {s : B.Obj} (p : ι → B.Hom s s) (hp : ∀ i : ι, B.IsStarProjection (p i))
    (horth : ∀ i j : ι, i ≠ j → B.comp (p i) (p j) = 0) (K : Finset ι) :
    ‖∑ i ∈ K, p i‖ ≤ 1 :=
  B.norm_isStarProjection_le_one (B.isStarProjection_sum_of_orthogonal p hp horth K)

/-- An object `s : A.Obj` equipped with multiplier morphisms `inc i : A.multiplier.Hom (x i) s` is
a *multiplier direct sum* of `(x i)_{i : ι}` if each `inc i` is an isometry, the `inc i` are
mutually orthogonal (`i ≠ j → (inc i)^* ∘ inc j = 0`), and the finite partial sums
`∑ i ∈ F, inc i ∘ (inc i)^*` converge ultrastrongly to `A.multiplier.idObj s`. -/
def IsMultiplierDirectSum (A : CStarCategory.{u, v}) {ι : Type w} (x : ι → A.Obj) (s : A.Obj)
    (inc : ∀ i : ι, A.multiplier.Hom (x i) s) : Prop :=
  (∀ i : ι, A.multiplier.IsIsometry (inc i)) ∧
  (∀ i j : ι, i ≠ j → A.multiplier.comp (A.multiplier.starHom (inc i)) (inc j) = 0) ∧
  Tendsto (fun F : Finset ι ↦
      ∑ i ∈ F, A.multiplier.comp (inc i) (A.multiplier.starHom (inc i)))
    atTop (@nhds _ (A.ultrastrongTopology s s) (A.multiplier.idObj s))

lemma isMultiplierDirectSum_def (A : CStarCategory.{u, v}) {ι : Type w} (x : ι → A.Obj)
    (s : A.Obj) (inc : ∀ i : ι, A.multiplier.Hom (x i) s) :
    A.IsMultiplierDirectSum x s inc = ((∀ i : ι, A.multiplier.IsIsometry (inc i)) ∧
      (∀ i j : ι, i ≠ j → A.multiplier.comp (A.multiplier.starHom (inc i)) (inc j) = 0) ∧
      Tendsto (fun F : Finset ι ↦
          ∑ i ∈ F, A.multiplier.comp (inc i) (A.multiplier.starHom (inc i)))
        atTop (@nhds _ (A.ultrastrongTopology s s) (A.multiplier.idObj s))) := rfl

@[simp, grind =] lemma isMultiplierDirectSum_iff (A : CStarCategory.{u, v}) {ι : Type w}
    (x : ι → A.Obj) (s : A.Obj) (inc : ∀ i : ι, A.multiplier.Hom (x i) s) :
    A.IsMultiplierDirectSum x s inc ↔ (∀ i : ι, A.multiplier.IsIsometry (inc i)) ∧
      (∀ i j : ι, i ≠ j → A.multiplier.comp (A.multiplier.starHom (inc i)) (inc j) = 0) ∧
      Tendsto (fun F : Finset ι ↦
          ∑ i ∈ F, A.multiplier.comp (inc i) (A.multiplier.starHom (inc i)))
        atTop (@nhds _ (A.ultrastrongTopology s s) (A.multiplier.idObj s)) := Iff.rfl

/-- Mutual orthogonality is automatic in a multiplier direct sum: if each `inc i` is an isometry
and `∑_{i ∈ F} inc i ∘ (inc i)^* → idObj s` ultrastrongly, then `IsMultiplierDirectSum`
holds. -/
theorem isMultiplierDirectSum_of_isIsometry (A : CStarCategory.{u, v}) {ι : Type w}
    (x : ι → A.Obj) (s : A.Obj) (inc : ∀ i : ι, A.multiplier.Hom (x i) s)
    (hiso : ∀ i : ι, A.multiplier.IsIsometry (inc i))
    (htend : Tendsto
      (fun F : Finset ι ↦ ∑ i ∈ F, A.multiplier.comp (inc i) (A.multiplier.starHom (inc i)))
      atTop (@nhds _ (A.ultrastrongTopology s s) (A.multiplier.idObj s))) :
    A.IsMultiplierDirectSum x s inc := by
  classical
  refine ⟨hiso, fun j i hji ↦ MultiplierHom.ext_left (ContinuousLinearMap.ext fun a ↦ ?_), htend⟩
  let b : A.Hom (x i) s := (inc i).left a
  have hisoi : (inc i).starHom.comp (inc i) = _ := hiso i
  have hbb : A.comp (A.starHom b) b = A.comp (A.starHom a) a := by
    simpa [b, hisoi] using (MultiplierHom.star_comp_starHom_comp_left (inc i) (inc i) a).symm
  have h_quad : Tendsto (fun F : Finset ι ↦ A.comp (A.starHom b)
        ((∑ k ∈ F, A.multiplier.comp (inc k) (A.multiplier.starHom (inc k))).actLeft b) -
        A.comp (A.starHom a) a) atTop (𝓝 0) := by
    rw [← hbb, tendsto_sub_nhds_zero_iff]
    exact ((A.compCLM (x := x i) (A.starHom b)).continuous.tendsto b).comp
      (by simpa using (A.tendsto_ultrastrong_iff.mp htend).1 (x i) b)
  have hterm : ∀ k : ι,
      A.comp (A.starHom b) ((A.multiplier.comp (inc k) (A.multiplier.starHom (inc k))).actLeft b) =
      A.comp (A.starHom ((inc k).starHom.actLeft b)) ((inc k).starHom.actLeft b) := fun k ↦ by
    simpa [MultiplierHom.starHom_involutive] using
      MultiplierHom.star_comp_starHom_comp_actLeft (inc k).starHom (inc k).starHom b
  have hterm_i : (inc i).starHom.actLeft b = a := by
    change (inc i).starHom.actLeft ((inc i).left a) = a
    rw [← MultiplierHom.comp_left, hisoi, CStarCategory.multiplier_idObj, MultiplierHom.id_left,
      ContinuousLinearMap.id_apply]
  let c : A.Hom (x i) (x i) :=
    A.comp (A.starHom ((inc j).starHom.actLeft b)) ((inc j).starHom.actLeft b)
  have hc_norm : ‖c‖ = 0 := le_antisymm (ge_of_tendsto
    (by simpa only [norm_zero, Function.comp_def] using (continuous_norm.tendsto 0).comp h_quad)
    (by filter_upwards [Filter.eventually_ge_atTop ({i, j} : Finset ι)] with F hF
        refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (A.star_comp_self_nonneg _)
        rw [MultiplierHom.actLeft_sum_multiplier, comp_sum]; simp_rw [hterm]
        rw [← Finset.add_sum_erase _ _ (hF (by simp) : i ∈ F), hterm_i, add_sub_cancel_left,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, hF (by simp)⟩)]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ A.star_comp_self_nonneg _)))
    (norm_nonneg c)
  simpa [b, MultiplierHom.comp_left] using A.star_comp_self_eq_zero_iff.mp (norm_eq_zero.mp hc_norm)

/-- Over a finite index type `ι`, the ultrastrong limit of `∑ i ∈ F, p i` along `Finset ι`
coincides with the exact equality `∑ i : ι, p i = m` in `A.multiplier`. -/
theorem tendsto_finset_sum_ultrastrong_iff_eq {ι : Type w} [Fintype ι] (A : CStarCategory.{u, v})
    {s : A.Obj} (p : ι → A.multiplier.Hom s s) (m : A.multiplier.Hom s s) :
    Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, p i) atTop
        (@nhds _ (A.ultrastrongTopology s s) m) ↔ (∑ i : ι, p i) = m := by
  let _ : TopologicalSpace (A.multiplier.Hom s s) := A.ultrastrongTopology s s
  have _ : T2Space (A.multiplier.Hom s s) := A.t2Space_ultrastrongTopology s s
  have hconst : Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, p i) atTop (𝓝 (∑ i : ι, p i)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (Finset.univ : Finset ι)] with F hF
      rw [Finset.eq_univ_iff_forall.mpr fun i ↦ hF (Finset.mem_univ i)])
  exact ⟨fun ht ↦ tendsto_nhds_unique hconst ht, fun h ↦ h ▸ hconst⟩

/-- Over a finite index type `ι`, a multiplier direct sum in `A` coincides with a finite
$*$-direct sum in the unital $C^*$-category `A.multiplier`. -/
theorem isMultiplierDirectSum_iff_fintype {ι : Type w} [Fintype ι] (A : CStarCategory.{u, v})
    (x : ι → A.Obj) (s : A.Obj) (inc : ∀ i : ι, A.multiplier.Hom (x i) s) :
    A.IsMultiplierDirectSum x s inc ↔ (∀ i : ι, A.multiplier.IsIsometry (inc i)) ∧
      (∑ i : ι, A.multiplier.comp (inc i) (A.multiplier.starHom (inc i))) =
        A.multiplier.idObj s :=
  ⟨fun h ↦ ⟨h.1, (A.tendsto_finset_sum_ultrastrong_iff_eq _ _).mp h.2.2⟩,
   fun ⟨hiso, hsum⟩ ↦ A.isMultiplierDirectSum_of_isIsometry x s inc hiso
     ((A.tendsto_finset_sum_ultrastrong_iff_eq _ _).mpr hsum)⟩

end CStarCategory

namespace CStarFunctor

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

/-- Every non-degenerate $C^*$-functor `F : A → B.multiplier` preserves multiplier direct sums via
its canonical extension `F.extendMultiplier hF`. -/
theorem preserves_isMultiplierDirectSum (F : CStarFunctor A B.multiplier) (hF : F.IsNonDegenerate)
    {ι : Type w} {x : ι → A.Obj} {s : A.Obj} {inc : ∀ i : ι, A.multiplier.Hom (x i) s}
    (hsum : A.IsMultiplierDirectSum x s inc) :
    B.IsMultiplierDirectSum (fun i ↦ F.obj (x i)) (F.obj s)
      (fun i ↦ (F.extendMultiplier hF).map (inc i)) := by
  classical
  let G := F.extendMultiplier hF; obtain ⟨hiso, horth, htend⟩ := hsum
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · change B.multiplier.comp (B.multiplier.starHom (G.map (inc i))) (G.map (inc i)) =
      B.multiplier.idObj (G.obj (x i))
    rw [← G.map_starHom, ← G.map_comp, hiso i, F.extendMultiplier_isUnitalFunctor hF (x i)]
  · change B.multiplier.comp (B.multiplier.starHom (G.map (inc i))) (G.map (inc j)) = 0
    rw [← G.map_starHom, ← G.map_comp, horth i j hij, G.map_zero]
  · let p : ι → A.multiplier.Hom s s :=
      fun i ↦ A.multiplier.comp (inc i) (A.multiplier.starHom (inc i))
    have hp_proj : ∀ i, A.multiplier.IsStarProjection (p i) := fun i ↦
      ⟨by rw [A.multiplier.comp_assoc (inc i),
        ← A.multiplier.comp_assoc (A.multiplier.starHom (inc i)),
        hiso i, A.multiplier.idObj_comp], by simp [p]⟩
    have hp_orth : ∀ i j, i ≠ j → A.multiplier.comp (p i) (p j) = 0 := fun i j hij ↦ by
      change A.multiplier.comp (A.multiplier.comp (inc i) _) (A.multiplier.comp (inc j) _) = 0
      rw [A.multiplier.comp_assoc (inc i),
        ← A.multiplier.comp_assoc (A.multiplier.starHom (inc i)),
        horth i j hij, A.multiplier.zero_comp, A.multiplier.comp_zero]
    have ht_G := tendsto_ultrastrong_closedBall
      (F.extendMultiplier_isUltrastrongContinuousOnBounded hF)
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact ContinuousLinearMap.norm_id_le :
        A.multiplier.idObj s ∈ Metric.closedBall (0 : A.multiplier.Hom s s) 1) htend
      (Eventually.of_forall fun K ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact A.multiplier.norm_sum_orthogonal_isStarProjection_le_one p hp_proj hp_orth K)
    rw [F.extendMultiplier_isUnitalFunctor hF s] at ht_G
    refine ht_G.congr fun K ↦ ?_; change G.map (∑ i ∈ K, p i) = _
    rw [← G.mapCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [G.mapCLM_apply]; simp [p, G.map_comp, G.map_starHom]; rfl

end CStarFunctor

/-! ### Non-vacuity witnesses -/

namespace CStarCategory

/-- Positive non-vacuity witness: `kappa (ofCStarAlgebra ℂ)` is non-degenerate on a nontrivial
$C^*$-category. -/
theorem kappa_isNonDegenerate_ofCStarAlgebra_complex :
    Nontrivial ((ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      (kappa (ofCStarAlgebra.{0, 0} ℂ)).IsNonDegenerate :=
  ⟨inferInstanceAs (Nontrivial ℂ), CStarFunctor.kappa_isNonDegenerate _⟩

/-- Negative non-vacuity witness: there exists a $C^*$-functor from `ofCStarAlgebra ℂ` into
`(ofCStarAlgebra ℂ).multiplier` that is not non-degenerate (namely the zero functor). -/
theorem not_isNonDegenerate_zeroFunctor_complex :
    Nontrivial ((ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      ∃ F : CStarFunctor (ofCStarAlgebra.{0, 0} ℂ) (ofCStarAlgebra.{0, 0} ℂ).multiplier,
        ¬ F.IsNonDegenerate := by
  let u : (ofCStarAlgebra.{0, 0} ℂ).Obj := PUnit.unit
  let Z : CStarFunctor (ofCStarAlgebra.{0, 0} ℂ) (ofCStarAlgebra.{0, 0} ℂ).multiplier :=
    { obj := fun _ ↦ u, map := fun _ ↦ 0, map_add := fun _ _ ↦ by simp
      map_smul := fun _ _ ↦ by simp
      map_comp := fun _ _ ↦ MultiplierHom.ext_left (ContinuousLinearMap.ext fun _ ↦ by simp)
      map_starHom := fun _ ↦ MultiplierHom.ext_left (ContinuousLinearMap.ext fun _ ↦ by simp) }
  refine ⟨inferInstanceAs (Nontrivial ℂ), Z, fun hZ ↦ ?_⟩
  have hbot : Z.leftActionSpan u u ≤ ⊥ := Submodule.span_le.mpr (by
    rintro _ ⟨a, b, rfl⟩; dsimp only [Z]; rw [MultiplierHom.actLeft_zero_multiplier]
    exact Submodule.zero_mem _)
  have hmem : (1 : ℂ) ∈ closure ({0} : Set ℂ) := closure_mono (fun x hx ↦ hbot hx)
    (by change (1 : ℂ) ∈ (Z.leftActionSpan u u).topologicalClosure; rw [hZ u u]; trivial)
  rw [isClosed_singleton.closure_eq] at hmem; exact one_ne_zero hmem

/-- Positive non-vacuity witness for multiplier direct sums: a single object `PUnit.unit` with
identity inclusion in `(ofCStarAlgebra ℂ).multiplier` is a multiplier direct sum over `PUnit`. -/
theorem isMultiplierDirectSum_unit_complex :
    Nontrivial ((ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      (ofCStarAlgebra.{0, 0} ℂ).IsMultiplierDirectSum (fun _ : PUnit.{1} ↦ PUnit.unit)
        PUnit.unit (fun _ ↦ (ofCStarAlgebra.{0, 0} ℂ).multiplier.idObj PUnit.unit) := by
  let A := ofCStarAlgebra.{0, 0} ℂ; let u : A.Obj := PUnit.unit
  refine ⟨inferInstanceAs (Nontrivial ℂ), (isMultiplierDirectSum_iff_fintype A
    (fun _ : PUnit.{1} ↦ u) u (fun _ ↦ A.multiplier.idObj u)).mpr ⟨fun _ ↦ ?_, by
      rw [Finset.univ_unique, Finset.sum_singleton, A.multiplier.starHom_idObj,
        A.multiplier.comp_idObj]⟩⟩
  change A.multiplier.comp (A.multiplier.starHom (A.multiplier.idObj u)) (A.multiplier.idObj u) = _
  rw [A.multiplier.starHom_idObj, A.multiplier.idObj_comp]

/-- Negative non-vacuity witness for multiplier direct sums: the zero family of multiplier maps
on `PUnit` in `ofCStarAlgebra ℂ` fails `IsMultiplierDirectSum`. -/
theorem not_isMultiplierDirectSum_zero_complex :
    Nontrivial ((ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      ¬ (ofCStarAlgebra.{0, 0} ℂ).IsMultiplierDirectSum (fun _ : PUnit.{1} ↦ PUnit.unit)
        PUnit.unit (fun _ ↦ (kappa (ofCStarAlgebra.{0, 0} ℂ)).map (0 : ℂ)) := by
  let A := ofCStarAlgebra.{0, 0} ℂ; let u : A.Obj := PUnit.unit
  refine ⟨inferInstanceAs (Nontrivial ℂ), fun hsum ↦ ?_⟩
  have hiso : A.multiplier.IsIsometry ((kappa A).map (0 : A.Hom u u)) := hsum.1 PUnit.unit
  rw [(kappa A).map_zero, isIsometry_iff (A := A.multiplier), A.multiplier.comp_zero] at hiso
  have h1 := congrArg (fun m : MultiplierHom A u u ↦ (m.left (1 : A.Hom u u) : ℂ)) hiso
  exact zero_ne_one (show (0 : ℂ) = 1 from h1)

end CStarCategory
