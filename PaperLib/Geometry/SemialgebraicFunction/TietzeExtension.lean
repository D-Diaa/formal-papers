module

public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.Geometry.SemialgebraicFunction.Basic

/-!
# Semialgebraic Tietze–Urysohn Extension and Maximal Spectrum Restriction

This module develops closed semialgebraic zero sets and separation, the Delfs–Knebusch
semialgebraic Tietze–Urysohn extension theorem, and the induced closed topological embedding of
maximal spectra for bounded continuous semialgebraic functions on a semialgebraic set
$X \subseteq \mathbb{R}^\sigma$:

1. **Closed semialgebraic zero sets and separation** (`Bochnak--Coste--Roy 1998`, Prop. 2.2.8;
   `Fernando--Gamboa 2012`, Cor. 2.4): realization of any relatively closed semialgebraic subset
   $Z \subseteq X$ as the exact zero locus of a function $f \in \mathcal{S}^*(X)$ with
   $0 \le f \le 1$, and Urysohn separation of disjoint relatively closed semialgebraic subsets
   $C_1, C_2 \subseteq X$.
2. **Delfs–Knebusch semialgebraic Tietze–Urysohn extension theorem** (`Delfs--Knebusch 1984`;
   `Bochnak--Coste--Roy 1998`, Prop. 2.6.9): norm-preserving extension of any
   $g \in \mathcal{S}^*(Z)$ on a relatively closed semialgebraic subset $Z \subseteq X$ to
   $F \in \mathcal{S}^*(X)$, yielding surjectivity of the restriction $\mathbb{R}$-algebra
   homomorphism $\mathcal{S}^*(X) \to_{\mathbb{R}} \mathcal{S}^*(Z)$.
3. **Maximal spectrum closure homeomorphism** (`Fernando--Gamboa 2012`, 6.3–6.5): the contravariant
   contraction map $\mathrm{Max}(\mathcal{S}^*(Z)) \to \mathrm{Max}(\mathcal{S}^*(X))$ is a closed
   embedding identifying $\mathrm{Max}(\mathcal{S}^*(Z))$ homeomorphically with the Zariski closure
   of the image of $Z$ under fixed maximal ideals.
4. **Domain-authentic witnesses**: positive endpoint-interpolation witness on $[0, 1] \subseteq
   \mathbb{R}^1$ and negative witness showing that $x \mapsto 1/x$ on $(0, 1] \subseteq [0, 1]$
   admits no continuous extension.

## Main declarations

- `Semialgebraic.exists_mem_boundedSemialgebraicSubalgebra_zeroSet_eq`
- `Semialgebraic.exists_mem_boundedSemialgebraicSubalgebra_eq_zero_eq_one_of_disjoint`
- `Semialgebraic.exists_mem_boundedSemialgebraicSubalgebra_restrict_eq_of_abs_le`
- `Semialgebraic.exists_mem_boundedSemialgebraicSubalgebra_restrict_eq`
- `Semialgebraic.restrictBoundedSemialgebraicHom`
- `Semialgebraic.restrictBoundedSemialgebraic_surjective`
- `Semialgebraic.maximalSpectrumRestrictMap`
- `Semialgebraic.isClosedEmbedding_maximalSpectrumRestrictMap`
- `Semialgebraic.range_maximalSpectrumRestrictMap_eq_zeroLocus_ker`
- `Semialgebraic.range_maximalSpectrumRestrictMap_eq_closure`
- `Semialgebraic.denseRange_fixedMaximalIdeal_boundedSemialgebraicSubalgebra`
- `Semialgebraic.maximalSpectrumRestrictHomeomorphClosure`
- `Semialgebraic.exists_mem_boundedSemialgebraicSubalgebra_unitIntervalFinOne_eq_endpoints`
- `Semialgebraic.not_exists_continuous_extension_inv_halfOpenUnitIntervalFinOne`
-/

@[expose] public section

open Filter MvPolynomial Set TauCeti Topology

namespace Semialgebraic

/-! ### 1. Closed semialgebraic zero sets and Urysohn separation -/

section ZeroSetAndSeparation

variable {σ : Type*}

private lemma mem_of_euclidInfDist_eq_zero [Fintype σ] {X Z : Set (σ → ℝ)} (hZX : Z ⊆ X)
    (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) (hZne : Z.Nonempty)
    {x : ↥X} (hd : euclidInfDist Z x.1 = 0) : x.1 ∈ Z := by
  obtain ⟨y, hy_cl, hdist⟩ := exists_mem_closure_euclidInfDist_eq_dist hZne x.1
  rw [hd, eq_comm, dist_eq_zero] at hdist
  have hxy : x.1 = y := funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ σ ↦ v i) hdist
  have hx_sub : x ∈ _root_.closure (Subtype.val ⁻¹' Z : Set ↥X) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Subtype.image_preimage_coe, inter_eq_right.mpr hZX, mem_preimage, hxy]
    exact hy_cl
  rwa [hZclosed.closure_eq] at hx_sub

private lemma euclidInfDist_pos_of_notMem [Fintype σ] {X Z : Set (σ → ℝ)} (hZX : Z ⊆ X)
    (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) (hZne : Z.Nonempty)
    {x : ↥X} (hxZ : x.1 ∉ Z) : 0 < euclidInfDist Z x.1 :=
  lt_of_le_of_ne (euclidInfDist_nonneg Z x.1) fun h0 ↦
    hxZ (mem_of_euclidInfDist_eq_zero hZX hZclosed hZne h0.symm)

private lemma isSemialgebraicOn_euclidInfDist [Fintype σ] {X Z : Set (σ → ℝ)}
    (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z) :
    IsSemialgebraicOn (fun x (_ : Unit) ↦ euclidInfDist Z x) X :=
  hZ.isSemialgebraicMap_euclidInfDist.isSemialgebraicOn hX

/-- Every relatively closed semialgebraic subset $Z \subseteq X$ is the zero locus of a bounded
continuous semialgebraic function $f \in \mathcal{S}^*(X)$ with $0 \le f \le 1$. -/
theorem exists_mem_boundedSemialgebraicSubalgebra_zeroSet_eq [Finite σ]
    {X : Set (σ → ℝ)} (hX : IsSemialgebraic X) {Z : Set (σ → ℝ)} (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) :
    ∃ f ∈ boundedSemialgebraicSubalgebra X hX,
      (∀ x : ↥X, 0 ≤ f x ∧ f x ≤ 1) ∧ {x : ↥X | f x = 0} = Subtype.val ⁻¹' Z := by
  have : Fintype σ := Fintype.ofFinite σ
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · refine ⟨1, (boundedSemialgebraicSubalgebra X hX).one_mem, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    ext x; simp
  · let d : (σ → ℝ) → ℝ := euclidInfDist Z
    have hd_cont : Continuous fun x : ↥X ↦ d x.1 :=
      (continuous_euclidInfDist Z).comp continuous_subtype_val
    let f : C(↥X, ℝ) := ⟨fun x : ↥X ↦ d x.1 / (1 + d x.1 ^ 2),
      hd_cont.div (continuous_const.add (hd_cont.pow 2))
        fun x ↦ (by positivity : (0 : ℝ) < 1 + d x.1 ^ 2).ne'⟩
    have hd_on : IsSemialgebraicOn (fun x (_ : Unit) ↦ d x) X :=
      isSemialgebraicOn_euclidInfDist hX hZ
    have hden_on : IsSemialgebraicOn (fun x (_ : Unit) ↦ 1 + d x ^ 2) X :=
      (isSemialgebraicOn_const (fun _ ↦ (1 : ℝ)) hX).add
        ((hd_on.mul hd_on).congr fun _ _ ↦ funext fun _ ↦ by simp [sq])
    have hf_semi : f ∈ semialgebraicSubalgebra X hX := by
      refine continuousMap_mem_semialgebraicSubalgebra (hd_on.div₀ hden_on) fun x _ ↦ ?_
      have hne : 1 + d x ^ 2 ≠ 0 := by positivity
      simp [f, hne]
    have hf_bounds : ∀ x : ↥X, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦ by
      have hnn : 0 ≤ d x.1 := euclidInfDist_nonneg Z x.1
      have hpos : 0 < 1 + d x.1 ^ 2 := by positivity
      exact ⟨div_nonneg hnn hpos.le, (div_le_one hpos).mpr (by nlinarith [sq_nonneg (d x.1 - 1)])⟩
    have hf_bdd : f ∈ boundedSemialgebraicSubalgebra X hX :=
      mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
        ⟨hf_semi, 1, fun x ↦ by rw [abs_of_nonneg (hf_bounds x).1]; exact (hf_bounds x).2⟩
    refine ⟨f, hf_bdd, hf_bounds, Set.ext fun x ↦ ?_⟩
    have hpos : (1 : ℝ) + d x.1 ^ 2 ≠ 0 := by positivity
    simp only [mem_ofPred_eq, mem_preimage, f, ContinuousMap.coe_mk, div_eq_zero_iff, hpos,
      or_false]
    exact ⟨mem_of_euclidInfDist_eq_zero hZX hZclosed hZne, euclidInfDist_eq_zero_of_mem⟩

/-- **Semialgebraic Urysohn separation**: for disjoint relatively closed semialgebraic subsets
$C_1, C_2 \subseteq X$, there exists $f \in \mathcal{S}^*(X)$ with $0 \le f \le 1$, $f|_{C_1} = 0$,
and $f|_{C_2} = 1$. -/
theorem exists_mem_boundedSemialgebraicSubalgebra_eq_zero_eq_one_of_disjoint [Finite σ]
    {X : Set (σ → ℝ)} (hX : IsSemialgebraic X) {C₁ C₂ : Set (σ → ℝ)}
    (hC₁ : IsSemialgebraic C₁) (hC₂ : IsSemialgebraic C₂)
    (hC₁X : C₁ ⊆ X) (hC₂X : C₂ ⊆ X)
    (hC₁closed : IsClosed (Subtype.val ⁻¹' C₁ : Set ↥X))
    (hC₂closed : IsClosed (Subtype.val ⁻¹' C₂ : Set ↥X))
    (hdisj : Disjoint C₁ C₂) :
    ∃ f ∈ boundedSemialgebraicSubalgebra X hX,
      (∀ x : ↥X, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x : ↥X, x.1 ∈ C₁ → f x = 0) ∧
      (∀ x : ↥X, x.1 ∈ C₂ → f x = 1) := by
  have : Fintype σ := Fintype.ofFinite σ
  rcases C₁.eq_empty_or_nonempty with rfl | hC₁ne
  · exact ⟨1, (boundedSemialgebraicSubalgebra X hX).one_mem,
      fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ h ↦ h.elim, fun _ _ ↦ rfl⟩
  rcases C₂.eq_empty_or_nonempty with rfl | hC₂ne
  · exact ⟨0, (boundedSemialgebraicSubalgebra X hX).zero_mem,
      fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ rfl, fun _ h ↦ h.elim⟩
  let d₁ : (σ → ℝ) → ℝ := euclidInfDist C₁
  let d₂ : (σ → ℝ) → ℝ := euclidInfDist C₂
  have hd_pos : ∀ x : ↥X, 0 < d₁ x.1 + d₂ x.1 := fun x ↦ by
    refine lt_of_le_of_ne
      (add_nonneg (euclidInfDist_nonneg C₁ x.1) (euclidInfDist_nonneg C₂ x.1)) fun h0 ↦ ?_
    have hd1 : d₁ x.1 = 0 := by
      have := euclidInfDist_nonneg C₁ x.1; have := euclidInfDist_nonneg C₂ x.1; linarith
    have hd2 : d₂ x.1 = 0 := by
      have := euclidInfDist_nonneg C₁ x.1; have := euclidInfDist_nonneg C₂ x.1; linarith
    exact Set.disjoint_left.mp hdisj
      (mem_of_euclidInfDist_eq_zero hC₁X hC₁closed hC₁ne hd1)
      (mem_of_euclidInfDist_eq_zero hC₂X hC₂closed hC₂ne hd2)
  let f : C(↥X, ℝ) := ⟨fun x : ↥X ↦ d₁ x.1 / (d₁ x.1 + d₂ x.1),
    ((continuous_euclidInfDist C₁).comp continuous_subtype_val).div
      (((continuous_euclidInfDist C₁).comp continuous_subtype_val).add
        ((continuous_euclidInfDist C₂).comp continuous_subtype_val))
      fun x ↦ (hd_pos x).ne'⟩
  have hd₁_on := isSemialgebraicOn_euclidInfDist hX hC₁
  have hd₂_on := isSemialgebraicOn_euclidInfDist hX hC₂
  have hf_semi : f ∈ semialgebraicSubalgebra X hX := by
    refine continuousMap_mem_semialgebraicSubalgebra (hd₁_on.div₀ (hd₁_on.add hd₂_on)) fun x hx ↦ ?_
    have hne : d₁ x + d₂ x ≠ 0 := (hd_pos ⟨x, hx⟩).ne'
    change (if d₁ x + d₂ x = 0 then 0 else d₁ x / (d₁ x + d₂ x)) = d₁ x / (d₁ x + d₂ x)
    simp [hne]
  have hf_bounds : ∀ x : ↥X, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦
    ⟨div_nonneg (euclidInfDist_nonneg C₁ x.1) (hd_pos x).le,
      (div_le_one (hd_pos x)).mpr (le_add_of_nonneg_right (euclidInfDist_nonneg C₂ x.1))⟩
  have hf_bdd : f ∈ boundedSemialgebraicSubalgebra X hX :=
    mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
      ⟨hf_semi, 1, fun x ↦ by rw [abs_of_nonneg (hf_bounds x).1]; exact (hf_bounds x).2⟩
  refine ⟨f, hf_bdd, hf_bounds, fun x hx₁ ↦ ?_, fun x hx₂ ↦ ?_⟩
  · simp [f, show d₁ x.1 = 0 from euclidInfDist_eq_zero_of_mem hx₁]
  · have h0 : d₂ x.1 = 0 := euclidInfDist_eq_zero_of_mem hx₂
    have h1 : d₁ x.1 ≠ 0 := by have := hd_pos x; linarith
    simp [f, h0, div_self h1]

end ZeroSetAndSeparation

/-! ### 2. Delfs–Knebusch semialgebraic Tietze–Urysohn extension theorem -/

section TietzeExtension

variable {σ : Type*}

private lemma isSemialgebraicOn_of_inf_spec [Finite σ] {s Z : Set (σ → ℝ)}
    (hs : IsSemialgebraic s) {f : (σ → ℝ) → ℝ}
    (R : (σ → ℝ) → (σ → ℝ) → ℝ → Prop)
    (hR₁ : IsSemialgebraic (((fun w : (σ ⊕ Unit) ⊕ σ → ℝ ↦ w ∘ Sum.inr) ⁻¹' Z) ∩
      {w : (σ ⊕ Unit) ⊕ σ → ℝ |
        R (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) (w (Sum.inl (Sum.inr ())))}))
    (hR₂ : IsSemialgebraic (((fun w : ((σ ⊕ Unit) ⊕ Unit) ⊕ σ → ℝ ↦ w ∘ Sum.inr) ⁻¹' Z) ∩
      {w : ((σ ⊕ Unit) ⊕ Unit) ⊕ σ → ℝ |
        R (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)
          (w (Sum.inl (Sum.inl (Sum.inr ()))) + w (Sum.inl (Sum.inr ())))}))
    (hspec : ∀ x ∈ s, ∀ r : ℝ, f x = r ↔
      (∀ z ∈ Z, ¬ R x z r) ∧ ∀ ε : ℝ, 0 < ε → ∃ z ∈ Z, R x z (r + ε)) :
    IsSemialgebraicOn (fun (x : σ → ℝ) (_ : Unit) ↦ f x) s := by
  have := Fintype.ofFinite σ
  rw [isSemialgebraicOn_iff_graph]
  let hD₂ := hR₁.compl
  let hD₃ := (isSemialgebraic_eval_nonpos
      (MvPolynomial.X (Sum.inr ()) : MvPolynomial ((σ ⊕ Unit) ⊕ Unit) ℝ))
    |>.union hR₂.setOf_exists_sumElim
  convert ((hs.preimage_comp Sum.inl).inter hD₂.setOf_forall_sumElim).inter
    hD₃.setOf_forall_sumElim using 1
  ext w; rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
  simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_union, eval_X,
    Sum.elim_comp_inr]
  refine ⟨fun ⟨hxs, hfr⟩ ↦ ?_,
    fun ⟨⟨hxs, hle⟩, hlt⟩ ↦ ⟨hxs, funext fun _ ↦ (hspec _ hxs _).mpr ⟨?_, ?_⟩⟩⟩
  · obtain ⟨hle, hlt⟩ := (hspec _ hxs _).mp (congrFun hfr ())
    refine ⟨⟨hxs, fun z ⟨hzZ, hd⟩ ↦ hle z hzZ hd⟩, fun e ↦ ?_⟩
    exact if he : 0 < e () then let ⟨z, hzZ, hz⟩ := hlt (e ()) he; Or.inr ⟨z, hzZ, hz⟩
      else Or.inl (not_lt.1 he)
  · exact fun z hzZ hd ↦ hle z ⟨hzZ, hd⟩
  · exact fun ε hε ↦ (hlt (fun _ ↦ ε)).resolve_left (by simp [hε.not_ge])

private noncomputable def dkTerm [Fintype σ] {Z : Set (σ → ℝ)} (g : ↥Z → ℝ) (M : ℝ)
    (x : σ → ℝ) (z : ↥Z) : ℝ :=
  g z + 2 * M * (dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) / euclidInfDist Z x - 1)

private noncomputable def dkExt [Fintype σ] {Z : Set (σ → ℝ)} (g : ↥Z → ℝ) (M : ℝ)
    (x : σ → ℝ) : ℝ :=
  @dite ℝ (x ∈ Z) (Classical.propDecidable _) (fun hz ↦ g ⟨x, hz⟩) fun _ ↦
    sInf (Set.range (dkTerm g M x))

private lemma dkExt_of_mem [Fintype σ] {Z : Set (σ → ℝ)} (g : ↥Z → ℝ) (M : ℝ)
    {x : σ → ℝ} (hx : x ∈ Z) : dkExt g M x = g ⟨x, hx⟩ := by
  dsimp only [dkExt]; split_ifs; rfl

private lemma dkExt_of_notMem [Fintype σ] {Z : Set (σ → ℝ)} (g : ↥Z → ℝ) (M : ℝ)
    {x : σ → ℝ} (hx : x ∉ Z) : dkExt g M x = sInf (Set.range (dkTerm g M x)) := by
  dsimp only [dkExt]; split_ifs; rfl

private lemma dkTerm_ge_neg [Fintype σ] {Z : Set (σ → ℝ)} {g : ↥Z → ℝ} {M : ℝ} (hM : 0 < M)
    (hg : ∀ z : ↥Z, |g z| ≤ M) {x : σ → ℝ} (hdx : 0 < euclidInfDist Z x) (z : ↥Z) :
    -M ≤ dkTerm g M x z := by
  have hle : euclidInfDist Z x ≤ dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) := by
    rw [euclidInfDist_def]
    exact Metric.infDist_le_dist_of_mem (mem_image_of_mem (WithLp.toLp 2) z.2)
  have hratio : 0 ≤ dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) / euclidInfDist Z x - 1 :=
    sub_nonneg.mpr ((one_le_div hdx).mpr hle)
  have hgz : -M ≤ g z := (abs_le.mp (hg z)).1
  have hmul : 0 ≤ 2 * M * (dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) / euclidInfDist Z x - 1) :=
    mul_nonneg (by positivity) hratio
  dsimp only [dkTerm]; linarith

private lemma dkExt_bddBelow [Fintype σ] {Z : Set (σ → ℝ)} {g : ↥Z → ℝ} {M : ℝ} (hM : 0 < M)
    (hg : ∀ z : ↥Z, |g z| ≤ M) {x : σ → ℝ} (hdx : 0 < euclidInfDist Z x) :
    BddBelow (Set.range (dkTerm g M x)) :=
  ⟨-M, by rintro _ ⟨z, rfl⟩; exact dkTerm_ge_neg hM hg hdx z⟩

private lemma exists_lt_euclidInfDist_add [Fintype σ] {Z : Set (σ → ℝ)} (hZne : Z.Nonempty)
    (x : σ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ z : ↥Z, dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) < euclidInfDist Z x + η := by
  rw [euclidInfDist_def]
  obtain ⟨_, ⟨z, hz, rfl⟩, hdist⟩ :=
    (Metric.infDist_lt_iff (hZne.image (WithLp.toLp 2))).mp (lt_add_of_pos_right _ hη)
  exact ⟨⟨z, hz⟩, hdist⟩

private lemma dkExt_abs_le [Fintype σ] {Z : Set (σ → ℝ)} (hZne : Z.Nonempty) {g : ↥Z → ℝ}
    {M : ℝ} (hM : 0 < M) (hg : ∀ z : ↥Z, |g z| ≤ M) {x : σ → ℝ}
    (hdx : x ∈ Z ∨ 0 < euclidInfDist Z x) :
    |dkExt g M x| ≤ M := by
  by_cases hxZ : x ∈ Z
  · rw [dkExt_of_mem g M hxZ]; exact hg ⟨x, hxZ⟩
  · rw [dkExt_of_notMem g M hxZ]
    have hpos : 0 < euclidInfDist Z x := hdx.resolve_left hxZ
    have : Nonempty ↥Z := hZne.to_subtype
    have hlow : -M ≤ sInf (Set.range (dkTerm g M x)) :=
      le_csInf (Set.range_nonempty (dkTerm g M x))
        (by rintro _ ⟨z, rfl⟩; exact dkTerm_ge_neg hM hg hpos z)
    have hhigh : sInf (Set.range (dkTerm g M x)) ≤ M := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let η : ℝ := ε * euclidInfDist Z x / (2 * M)
      have hη : 0 < η := by positivity
      obtain ⟨z, hz⟩ := exists_lt_euclidInfDist_add hZne x hη
      have hle := csInf_le (dkExt_bddBelow hM hg hpos) ⟨z, rfl⟩
      have hgz : g z ≤ M := (abs_le.mp (hg z)).2
      have hdiv : dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) / euclidInfDist Z x - 1 <
          ε / (2 * M) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
        have hmul : η = ε / (2 * M) * euclidInfDist Z x := by dsimp [η]; ring
        linarith
      have h2M : 2 * M * (dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) / euclidInfDist Z x - 1) <
          ε := by
        calc 2 * M * (dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) / euclidInfDist Z x - 1)
            < 2 * M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdiv (by positivity)
          _ = ε := by field_simp
      dsimp only [dkTerm] at hle; linarith
    exact abs_le.mpr ⟨hlow, hhigh⟩

private lemma dkExt_sub_le_off_Z [Fintype σ] {Z : Set (σ → ℝ)} (hZne : Z.Nonempty)
    {g : ↥Z → ℝ} {M : ℝ} (hM : 0 < M) (hg : ∀ z : ↥Z, |g z| ≤ M)
    {x₁ x₂ : σ → ℝ} (hx₁ : x₁ ∉ Z) (hx₂ : x₂ ∉ Z)
    (hd₁ : 0 < euclidInfDist Z x₁) (hd₂ : 0 < euclidInfDist Z x₂) :
    dkExt g M x₁ ≤ dkExt g M x₂ +
      8 * M / euclidInfDist Z x₁ * dist (WithLp.toLp 2 x₁) (WithLp.toLp 2 x₂) := by
  have : Nonempty ↥Z := hZne.to_subtype
  rw [dkExt_of_notMem g M hx₁, dkExt_of_notMem g M hx₂]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let η : ℝ := min ε (2 * M)
  have hη : 0 < η := lt_min hε (by positivity)
  obtain ⟨_, ⟨z, rfl⟩, hterm₂⟩ :=
    exists_lt_of_csInf_lt (Set.range_nonempty (dkTerm g M x₂)) (lt_add_of_pos_right _ hη)
  have hhigh₂ : sInf (Set.range (dkTerm g M x₂)) ≤ M := by
    have habs := dkExt_abs_le hZne hM hg (Or.inr hd₂)
    rw [dkExt_of_notMem g M hx₂] at habs; exact (abs_le.mp habs).2
  have hz_le3 : dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1) / euclidInfDist Z x₂ ≤ 3 := by
    have hgz : -M ≤ g z := (abs_le.mp (hg z)).1
    have hη_le : η ≤ 2 * M := min_le_right _ _
    have hlt3M : dkTerm g M x₂ z < 3 * M := by linarith
    dsimp only [dkTerm] at hlt3M
    have hsub2 : dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1) / euclidInfDist Z x₂ - 1 < 2 := by
      nlinarith
    linarith
  let D := dist (WithLp.toLp 2 x₁) (WithLp.toLp 2 x₂)
  have htri₁ : dist (WithLp.toLp 2 x₁) (WithLp.toLp 2 z.1) ≤
      dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1) + D := by
    have h := dist_triangle (WithLp.toLp 2 x₁) (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1)
    dsimp only [D]; linarith
  have htri₂ : euclidInfDist Z x₂ ≤ euclidInfDist Z x₁ + D := by
    dsimp only [D]
    rw [euclidInfDist_def, euclidInfDist_def]
    have h := Metric.infDist_le_infDist_add_dist (x := WithLp.toLp 2 x₂) (y := WithLp.toLp 2 x₁)
      (s := WithLp.toLp 2 '' Z)
    rw [dist_comm] at h; exact h
  have hdiff : dkTerm g M x₁ z - dkTerm g M x₂ z ≤ 8 * M / euclidInfDist Z x₁ * D := by
    have hId : dkTerm g M x₁ z - dkTerm g M x₂ z =
        2 * M / euclidInfDist Z x₁ *
          ((dist (WithLp.toLp 2 x₁) (WithLp.toLp 2 z.1) -
            dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1)) +
           dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1) / euclidInfDist Z x₂ *
            (euclidInfDist Z x₂ - euclidInfDist Z x₁)) := by
      dsimp only [dkTerm]; field_simp [hd₁.ne', hd₂.ne']; ring
    rw [hId]
    have htermB : dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1) / euclidInfDist Z x₂ *
        (euclidInfDist Z x₂ - euclidInfDist Z x₁) ≤ 3 * D := by
      rcases le_total 0 (euclidInfDist Z x₂ - euclidInfDist Z x₁) with hsub | hsub
      · exact mul_le_mul hz_le3 (by linarith) hsub (by norm_num)
      · have hnp : dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1) / euclidInfDist Z x₂ *
            (euclidInfDist Z x₂ - euclidInfDist Z x₁) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg dist_nonneg hd₂.le) hsub
        have : 0 ≤ D := dist_nonneg; linarith
    have hbr : (dist (WithLp.toLp 2 x₁) (WithLp.toLp 2 z.1) -
          dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1)) +
         dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1) / euclidInfDist Z x₂ *
          (euclidInfDist Z x₂ - euclidInfDist Z x₁) ≤ 4 * D := by linarith
    calc 2 * M / euclidInfDist Z x₁ *
          ((dist (WithLp.toLp 2 x₁) (WithLp.toLp 2 z.1) -
            dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1)) +
           dist (WithLp.toLp 2 x₂) (WithLp.toLp 2 z.1) / euclidInfDist Z x₂ *
            (euclidInfDist Z x₂ - euclidInfDist Z x₁))
        ≤ 2 * M / euclidInfDist Z x₁ * (4 * D) := mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = 8 * M / euclidInfDist Z x₁ * D := by ring
  have hle₁ := csInf_le (dkExt_bddBelow hM hg hd₁) ⟨z, rfl⟩
  have hη_le_ε : η ≤ ε := min_le_left _ _
  linarith

private lemma continuous_dkExt_on [Fintype σ] {X Z : Set (σ → ℝ)} (hZX : Z ⊆ X)
    (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) (hZne : Z.Nonempty)
    {g : C(↥Z, ℝ)} {M : ℝ} (hM : 0 < M) (hg : ∀ z : ↥Z, |g z| ≤ M) :
    Continuous (fun x : ↥X ↦ dkExt g M x.1) := by
  have : Nonempty ↥Z := hZne.to_subtype
  let φX : ↥X → EuclideanSpace ℝ σ := fun x ↦ WithLp.toLp 2 x.1
  have hφX : Continuous φX := (PiLp.continuous_toLp 2 fun _ : σ ↦ ℝ).comp continuous_subtype_val
  let φZ : ↥Z → EuclideanSpace ℝ σ := fun z ↦ WithLp.toLp 2 z.1
  have hφZ_ind : Topology.IsInducing φZ :=
    ((PiLp.homeomorph 2 (fun _ : σ ↦ ℝ)).symm.isInducing).comp Topology.IsInducing.subtypeVal
  rw [continuous_iff_continuousAt]; intro x₀
  by_cases hx₀Z : x₀.1 ∈ Z
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let z₀ : ↥Z := ⟨x₀.1, hx₀Z⟩
    have hg_nhds : ∀ᶠ z in 𝓝 z₀, dist (g z) (g z₀) < ε / 2 :=
      Metric.tendsto_nhds.mp (g.continuous.continuousAt (x := z₀)).tendsto (ε / 2) (half_pos hε)
    rw [hφZ_ind.nhds_eq_comap, Filter.eventually_comap, Metric.eventually_nhds_iff] at hg_nhds
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := hg_nhds
    let δ : ℝ := δ₁ / 3
    have hδ : 0 < δ := by positivity
    filter_upwards [Metric.tendsto_nhds.mp (hφX.continuousAt (x := x₀)).tendsto δ hδ] with x hx_dist
    rw [Real.dist_eq, dkExt_of_mem g M hx₀Z, abs_lt]
    by_cases hxZ : x.1 ∈ Z
    · have hx_lt_δ₁ : dist (φZ ⟨x.1, hxZ⟩) (φZ z₀) < δ₁ := by
        change dist (φX x) (φX x₀) < δ₁; dsimp only [δ] at hx_dist; linarith
      have hlt := hδ₁_ball hx_lt_δ₁ ⟨x.1, hxZ⟩ rfl
      rw [dkExt_of_mem g M hxZ]; rw [Real.dist_eq, abs_lt] at hlt
      exact ⟨by linarith, by linarith⟩
    · have hdx_pos : 0 < euclidInfDist Z x.1 := euclidInfDist_pos_of_notMem hZX hZclosed hZne hxZ
      have hdx_lt : euclidInfDist Z x.1 < δ := by
        rw [euclidInfDist_def]
        exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem (WithLp.toLp 2) hx₀Z)).trans_lt
          hx_dist
      rw [dkExt_of_notMem g M hxZ]
      refine ⟨?_, ?_⟩
      · have hle_inf : g z₀ - ε / 2 ≤ sInf (Set.range (dkTerm g M x.1)) := by
          refine le_csInf (Set.range_nonempty (dkTerm g M x.1)) ?_
          rintro _ ⟨z, rfl⟩
          by_cases hz_near : dist (φZ z) (φZ z₀) < δ₁
          · have hgz := (abs_lt.mp (by simpa [Real.dist_eq] using hδ₁_ball hz_near z rfl)).1
            have hle_d : euclidInfDist Z x.1 ≤ dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) := by
              rw [euclidInfDist_def]
              exact Metric.infDist_le_dist_of_mem (mem_image_of_mem (WithLp.toLp 2) z.2)
            have hmul : 0 ≤ 2 * M *
                (dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) / euclidInfDist Z x.1 - 1) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr ((one_le_div hdx_pos).mpr hle_d))
            dsimp only [dkTerm]; linarith
          · push Not at hz_near
            have htri : dist (φZ z) (φZ z₀) ≤
                dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) +
                  dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 x₀.1) := by
              simpa [φZ, z₀, dist_comm] using
                dist_triangle (WithLp.toLp 2 z.1) (WithLp.toLp 2 x.1) (WithLp.toLp 2 x₀.1)
            have hgt2 : 2 * euclidInfDist Z x.1 ≤
                dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) := by
              dsimp only [δ] at hdx_lt hx_dist; linarith
            have hratio : 1 ≤
                dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) / euclidInfDist Z x.1 - 1 := by
              rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hdx_pos]; exact hgt2
            have hgz_low : -M ≤ g z := (abs_le.mp (hg z)).1
            have hgz₀_high : g z₀ ≤ M := (abs_le.mp (hg z₀)).2
            have hmul : 2 * M ≤ 2 * M *
                (dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) / euclidInfDist Z x.1 - 1) := by
              nlinarith
            dsimp only [dkTerm]; linarith
        linarith
      · let η : ℝ := min δ (ε * euclidInfDist Z x.1 / (4 * M))
        have hη : 0 < η := lt_min hδ (by positivity)
        obtain ⟨z, hz⟩ := exists_lt_euclidInfDist_add hZne x.1 hη
        have hz_near : dist (φZ z) (φZ z₀) < δ₁ := by
          have htri : dist (φZ z) (φZ z₀) ≤
              dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) +
                dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 x₀.1) := by
            simpa [φZ, z₀, dist_comm] using
              dist_triangle (WithLp.toLp 2 z.1) (WithLp.toLp 2 x.1) (WithLp.toLp 2 x₀.1)
          have hη_le : η ≤ δ := min_le_left _ _
          dsimp only [δ] at hdx_lt hx_dist hη_le; linarith
        have hgz := (abs_lt.mp (by simpa [Real.dist_eq] using hδ₁_ball hz_near z rfl)).2
        have hdiv : dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) / euclidInfDist Z x.1 - 1 <
            ε / (4 * M) := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hdx_pos]
          have hη2 : η ≤ ε / (4 * M) * euclidInfDist Z x.1 := by
            calc η ≤ ε * euclidInfDist Z x.1 / (4 * M) := min_le_right _ _
              _ = ε / (4 * M) * euclidInfDist Z x.1 := by ring
          linarith
        have h2M : 2 * M *
            (dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) / euclidInfDist Z x.1 - 1) < ε / 2 := by
          calc 2 * M * (dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 z.1) / euclidInfDist Z x.1 - 1)
              < 2 * M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hdiv (by positivity)
            _ = ε / 2 := by field_simp; norm_num
        have hle := csInf_le (dkExt_bddBelow hM hg hdx_pos) ⟨z, rfl⟩
        dsimp only [dkTerm] at hle; linarith
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hd₀ : 0 < euclidInfDist Z x₀.1 := euclidInfDist_pos_of_notMem hZX hZclosed hZne hx₀Z
    let L : ℝ := 16 * M / euclidInfDist Z x₀.1
    have hL : 0 < L := by positivity
    let δ : ℝ := min (euclidInfDist Z x₀.1 / 2) (ε / L)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (hφX.continuousAt (x := x₀)).tendsto δ hδ] with x hx_dist
    have hx_half : dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 x₀.1) < euclidInfDist Z x₀.1 / 2 :=
      hx_dist.trans_le (min_le_left _ _)
    have hxZ : x.1 ∉ Z := fun hx_mem ↦ by
      have hle : euclidInfDist Z x₀.1 ≤ dist (WithLp.toLp 2 x₀.1) (WithLp.toLp 2 x.1) := by
        rw [euclidInfDist_def]
        exact Metric.infDist_le_dist_of_mem (mem_image_of_mem (WithLp.toLp 2) hx_mem)
      rw [dist_comm] at hle; linarith
    have hdx : 0 < euclidInfDist Z x.1 := euclidInfDist_pos_of_notMem hZX hZclosed hZne hxZ
    have hdx_ge : euclidInfDist Z x₀.1 / 2 ≤ euclidInfDist Z x.1 := by
      rw [euclidInfDist_def] at hx_half
      rw [euclidInfDist_def, euclidInfDist_def]
      have h := Metric.infDist_le_infDist_add_dist
        (x := WithLp.toLp 2 x₀.1) (y := WithLp.toLp 2 x.1) (s := WithLp.toLp 2 '' Z)
      rw [dist_comm] at h; linarith
    have hinv_le : 8 * M / euclidInfDist Z x.1 ≤ L := by
      rw [div_le_iff₀ hdx]
      calc 8 * M = L * (euclidInfDist Z x₀.1 / 2) := by dsimp [L]; field_simp [hd₀.ne']; ring
        _ ≤ L * euclidInfDist Z x.1 := mul_le_mul_of_nonneg_left hdx_ge hL.le
    have hinv₀_le : 8 * M / euclidInfDist Z x₀.1 ≤ L :=
      div_le_div_of_nonneg_right (by linarith) hd₀.le
    have h1 := dkExt_sub_le_off_Z hZne hM hg hxZ hx₀Z hdx hd₀
    have h2 := dkExt_sub_le_off_Z hZne hM hg hx₀Z hxZ hd₀ hdx
    rw [dist_comm (WithLp.toLp 2 x₀.1)] at h2
    have hLip : |dkExt g M x.1 - dkExt g M x₀.1| ≤
        L * dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 x₀.1) := by
      rw [abs_le]
      have : 0 ≤ dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 x₀.1) := dist_nonneg
      exact ⟨by nlinarith, by nlinarith⟩
    rw [Real.dist_eq]
    calc |dkExt g M x.1 - dkExt g M x₀.1|
        ≤ L * dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 x₀.1) := hLip
      _ < L * δ := mul_lt_mul_of_pos_left hx_dist hL
      _ ≤ L * (ε / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
      _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma isSemialgebraicOn_dkExt [Fintype σ] {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X)
    (hZ : IsSemialgebraic Z) (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X))
    (hZne : Z.Nonempty) {g : boundedSemialgebraicSubalgebra Z hZ} {M : ℝ} (hM : 0 < M)
    (hg : ∀ z : ↥Z, |g.1 z| ≤ M) :
    IsSemialgebraicOn (fun (x : σ → ℝ) (_ : Unit) ↦ dkExt g.1 M x) X := by
  have : Nonempty ↥Z := hZne.to_subtype
  let Gext : (σ → ℝ) → Unit → ℝ := fun z _ ↦
    @dite ℝ (z ∈ Z) (Classical.propDecidable _) (fun hz ↦ g.1 ⟨z, hz⟩) fun _ ↦ 0
  have hGext : IsSemialgebraicOn Gext Z := mem_semialgebraicSubalgebra_iff.mp g.2.1
  let R : (σ → ℝ) → (σ → ℝ) → ℝ → Prop := fun x z r ↦
    0 < r - Gext z () + 2 * M ∧
      4 * M ^ 2 * ∑ i : σ, (x i - z i) ^ 2 < (r - Gext z () + 2 * M) ^ 2 * euclidInfDist Z x ^ 2
  let T : Set (Fin 3 → ℝ) := {u | 0 < u 0 ∧ 4 * M ^ 2 * u 2 < u 0 ^ 2 * u 1 ^ 2}
  have hT : IsSemialgebraic T := by
    convert (isSemialgebraic_eval_pos (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ)).inter
      (isSemialgebraic_eval_lt (C (4 * M ^ 2) * MvPolynomial.X 2)
        (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) using 1
    ext u; simp [T]
  have hd_map : IsSemialgebraicMap (fun (x : σ → ℝ) (_ : Unit) ↦ euclidInfDist Z x) :=
    hZ.isSemialgebraicMap_euclidInfDist
  have hpull : ∀ (τ : Type _) [Fintype τ] (px pz : (τ → ℝ) → σ → ℝ) (pr : (τ → ℝ) → ℝ),
      IsSemialgebraic (pz ⁻¹' Z) → IsSemialgebraicMap px → IsSemialgebraicMap pz →
      IsSemialgebraicOn (fun w (_ : Unit) ↦ pr w) (pz ⁻¹' Z) →
      IsSemialgebraicOn (fun w (_ : Unit) ↦ ∑ i : σ, (px w i - pz w i) ^ 2) (pz ⁻¹' Z) →
      IsSemialgebraic ((pz ⁻¹' Z) ∩ {w | R (px w) (pz w) (pr w)}) := by
    intro τ _ px pz pr hpzZ hpx hpz hpr hsum
    let Φ : (τ → ℝ) → Fin 3 → ℝ := fun w ↦
      ![pr w - Gext (pz w) () + 2 * M, euclidInfDist Z (px w), ∑ i : σ, (px w i - pz w i) ^ 2]
    have hΦ : IsSemialgebraicOn Φ (pz ⁻¹' Z) := by
      refine IsSemialgebraicOn.pi hpzZ fun j ↦ ?_
      fin_cases j
      · have hg' : IsSemialgebraicOn (fun w (_ : Unit) ↦ Gext (pz w) ()) (pz ⁻¹' Z) :=
          hGext.comp (hpz.isSemialgebraicOn hpzZ) fun _ hz ↦ hz
        exact ((hpr.sub hg').add (isSemialgebraicOn_const (fun _ ↦ 2 * M) hpzZ)).congr
          fun _ _ ↦ funext fun _ ↦ by simp [Φ]
      · exact ((hd_map.comp hpx).isSemialgebraicOn hpzZ).congr
          fun _ _ ↦ funext fun _ ↦ by simp [Φ]
      · exact hsum.congr fun _ _ ↦ funext fun _ ↦ by simp [Φ]
    convert hΦ.isSemialgebraic_inter_preimage hT using 1
    ext w; simp [R, T, Φ]
  have hR₁ := hpull ((σ ⊕ Unit) ⊕ σ)
    (fun w ↦ w ∘ Sum.inl ∘ Sum.inl)
    (fun w ↦ w ∘ Sum.inr)
    (fun w ↦ w (Sum.inl (Sum.inr ())))
    (hZ.preimage_comp Sum.inr)
    (by simpa [Function.comp_def] using
      isSemialgebraicMap_eval (fun i : σ ↦ MvPolynomial.X (Sum.inl (Sum.inl i))))
    (by simpa [Function.comp_def] using
      isSemialgebraicMap_eval (fun i : σ ↦ MvPolynomial.X (Sum.inr i)))
    ((isSemialgebraicOn_eval (fun _ : Unit ↦ MvPolynomial.X (Sum.inl (Sum.inr ())))
      (hZ.preimage_comp Sum.inr)).congr fun _ _ ↦ funext fun _ ↦ by simp)
    ((isSemialgebraicOn_eval
      (fun _ : Unit ↦ ∑ i : σ, (MvPolynomial.X (Sum.inl (Sum.inl i)) -
        MvPolynomial.X (Sum.inr i)) ^ 2)
      (hZ.preimage_comp Sum.inr)).congr fun _ _ ↦ funext fun _ ↦ by simp)
  have hR₂ := hpull (((σ ⊕ Unit) ⊕ Unit) ⊕ σ)
    (fun w ↦ w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl)
    (fun w ↦ w ∘ Sum.inr)
    (fun w ↦ w (Sum.inl (Sum.inl (Sum.inr ()))) + w (Sum.inl (Sum.inr ())))
    (hZ.preimage_comp Sum.inr)
    (by simpa [Function.comp_def] using
      isSemialgebraicMap_eval (fun i : σ ↦ MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl i)))))
    (by simpa [Function.comp_def] using
      isSemialgebraicMap_eval (fun i : σ ↦ MvPolynomial.X (Sum.inr i)))
    ((isSemialgebraicOn_eval (fun _ : Unit ↦
        MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr ()))) + MvPolynomial.X (Sum.inl (Sum.inr ())))
      (hZ.preimage_comp Sum.inr)).congr fun _ _ ↦ funext fun _ ↦ by simp)
    ((isSemialgebraicOn_eval
      (fun _ : Unit ↦ ∑ i : σ, (MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl i))) -
        MvPolynomial.X (Sum.inr i)) ^ 2)
      (hZ.preimage_comp Sum.inr)).congr fun _ _ ↦ funext fun _ ↦ by simp)
  have hoff : IsSemialgebraicOn (fun (x : σ → ℝ) (_ : Unit) ↦ dkExt g.1 M x) (X \ Z) := by
    refine isSemialgebraicOn_of_inf_spec (hX.sdiff hZ) R hR₁ hR₂ fun x hx r ↦ ?_
    have hdx : 0 < euclidInfDist Z x :=
      euclidInfDist_pos_of_notMem hZX hZclosed hZne (x := ⟨x, hx.1⟩) hx.2
    have hR_iff : ∀ (z : ↥Z) (t : ℝ), R x z.1 t ↔ dkTerm g.1 M x z < t := fun z t ↦ by
      have hGz : Gext z.1 () = g.1 z := by
        dsimp only [Gext]; split_ifs with h
        · rfl
        · exact absurd z.2 h
      have hdist_sq : dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1) ^ 2 =
          ∑ i : σ, (x i - z.1 i) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.dist_eq, sq_abs]
      dsimp only [R, dkTerm]; rw [hGz, ← hdist_sq]
      let A := dist (WithLp.toLp 2 x) (WithLp.toLp 2 z.1)
      let D := euclidInfDist Z x
      let B := t - g.1 z + 2 * M
      change 0 < B ∧ 4 * M ^ 2 * A ^ 2 < B ^ 2 * D ^ 2 ↔ g.1 z + 2 * M * (A / D - 1) < t
      have hlin : g.1 z + 2 * M * (A / D - 1) < t ↔ 2 * M * A < B * D := by
        constructor
        · intro h
          have h1 : 2 * M * (A / D) < B := by dsimp only [B]; linarith
          have h2 : 2 * M * A / D < B := by linarith [show 2 * M * (A / D) = 2 * M * A / D by ring]
          exact (div_lt_iff₀ hdx).mp h2
        · intro h
          have h2 : 2 * M * (A / D) < B := by
            rw [show 2 * M * (A / D) = 2 * M * A / D by ring]; exact (div_lt_iff₀ hdx).mpr h
          dsimp only [B] at h2; linarith
      rw [hlin]
      refine ⟨fun ⟨hB, hsq⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · have hBD : 0 < B * D := mul_pos hB hdx
        nlinarith [sq_nonneg (2 * M * A - B * D)]
      · have h2MA : 0 ≤ 2 * M * A := mul_nonneg (by positivity) dist_nonneg
        have hBD : 0 < B * D := h2MA.trans_lt hlt
        have hB : 0 < B := pos_of_mul_pos_left hBD hdx.le
        have hsq : (2 * M * A) ^ 2 < (B * D) ^ 2 := pow_lt_pow_left₀ hlt h2MA (by decide : 2 ≠ 0)
        exact ⟨hB, by linarith [show (2 * M * A) ^ 2 = 4 * M ^ 2 * A ^ 2 by ring,
          show (B * D) ^ 2 = B ^ 2 * D ^ 2 by ring]⟩
    rw [dkExt_of_notMem g.1 M hx.2]
    refine ⟨fun heq ↦ ⟨fun z hzZ hR ↦ ?_, fun ε hε ↦ ?_⟩, fun ⟨hle, hlt⟩ ↦ ?_⟩
    · have hlt := (hR_iff ⟨z, hzZ⟩ r).mp hR
      have hle := csInf_le (dkExt_bddBelow hM hg hdx) ⟨⟨z, hzZ⟩, rfl⟩
      linarith
    · obtain ⟨_, ⟨z, rfl⟩, hy⟩ := exists_lt_of_csInf_lt
        (Set.range_nonempty (dkTerm g.1 M x)) (heq ▸ lt_add_of_pos_right r hε)
      rw [heq] at hy; exact ⟨z.1, z.2, (hR_iff z (r + ε)).mpr hy⟩
    · refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
        (le_csInf (Set.range_nonempty (dkTerm g.1 M x)) ?_)
      · obtain ⟨z, hzZ, hR⟩ := hlt ε hε
        exact (csInf_le (dkExt_bddBelow hM hg hdx) ⟨⟨z, hzZ⟩, rfl⟩).trans_lt
          ((hR_iff ⟨z, hzZ⟩ (r + ε)).mp hR)
      · rintro _ ⟨z, rfl⟩
        exact not_lt.mp fun hlt' ↦ hle z.1 z.2 ((hR_iff z r).mpr hlt')
  have hZ_inter : X ∩ Z = Z := inter_eq_right.mpr hZX
  refine IsSemialgebraicOn.glue (hZ_inter ▸ hGext) hoff ?_ (fun _ _ ↦ rfl)
  intro x hx
  have hxZ : x ∈ Z := hZ_inter ▸ hx
  funext _; dsimp only; rw [dkExt_of_mem g.1 M hxZ]; dsimp only [Gext]; split_ifs; rfl

/-- **Norm-preserving Delfs–Knebusch semialgebraic Tietze–Urysohn extension theorem**
(`Delfs--Knebusch 1984`; `Bochnak--Coste--Roy 1998`, Prop. 2.6.9): if $Z \subseteq X$ is a
relatively closed semialgebraic subset and $g \in \mathcal{S}^*(Z)$ satisfies $|g(z)| \le M$ for
all $z \in Z$ ($M \ge 0$), then there exists $F \in \mathcal{S}^*(X)$ restricting to $g$ on $Z$
and satisfying $|F(x)| \le M$ for all $x \in X$. -/
theorem exists_mem_boundedSemialgebraicSubalgebra_restrict_eq_of_abs_le [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X))
    (g : boundedSemialgebraicSubalgebra Z hZ) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ z : ↥Z, |g.1 z| ≤ M) :
    ∃ F : boundedSemialgebraicSubalgebra X hX,
      (∀ z : ↥Z, F.1 ⟨z.1, hZX z.2⟩ = g.1 z) ∧ (∀ x : ↥X, |F.1 x| ≤ M) := by
  have : Fintype σ := Fintype.ofFinite σ
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · exact ⟨0, fun z ↦ z.2.elim, fun _ ↦ by simp [hM]⟩
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · exact ⟨0, fun z ↦ by simp [abs_nonpos_iff.mp (hg z)], fun _ ↦ by simp⟩
  let FC : C(↥X, ℝ) := ⟨fun x : ↥X ↦ dkExt g.1 M x.1,
    continuous_dkExt_on hZX hZclosed hZne hMpos hg⟩
  have hF_semi : FC ∈ semialgebraicSubalgebra X hX :=
    continuousMap_mem_semialgebraicSubalgebra
      (isSemialgebraicOn_dkExt hX hZ hZX hZclosed hZne hMpos hg) fun _ _ ↦ rfl
  have hF_abs : ∀ x : ↥X, |FC x| ≤ M := fun x ↦ by
    refine dkExt_abs_le hZne hMpos hg (x := x.1) ?_
    by_cases hxZ : x.1 ∈ Z
    · exact Or.inl hxZ
    · exact Or.inr (euclidInfDist_pos_of_notMem hZX hZclosed hZne hxZ)
  refine ⟨⟨FC, mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr ⟨hF_semi, M, hF_abs⟩⟩,
    fun z ↦ ?_, hF_abs⟩
  change dkExt g.1 M z.1 = g.1 z; exact dkExt_of_mem g.1 M z.2

/-- **Delfs–Knebusch semialgebraic Tietze–Urysohn extension theorem**: every bounded continuous
semialgebraic function $g \in \mathcal{S}^*(Z)$ on a relatively closed semialgebraic subset
$Z \subseteq X$ extends to a function $F \in \mathcal{S}^*(X)$. -/
theorem exists_mem_boundedSemialgebraicSubalgebra_restrict_eq [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X))
    (g : boundedSemialgebraicSubalgebra Z hZ) :
    ∃ F : boundedSemialgebraicSubalgebra X hX,
      ∀ z : ↥Z, F.1 ⟨z.1, hZX z.2⟩ = g.1 z := by
  obtain ⟨M₀, hM₀⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp g.2).2
  obtain ⟨F, hF, _⟩ := exists_mem_boundedSemialgebraicSubalgebra_restrict_eq_of_abs_le
    hX hZ hZX hZclosed g (le_max_right M₀ 0) fun z ↦ (hM₀ z).trans (le_max_left M₀ 0)
  exact ⟨F, hF⟩

/-- Restriction $\mathbb{R}$-algebra homomorphism
$\mathcal{S}^*(X) \to_{\mathbb{R}} \mathcal{S}^*(Z)$ along an inclusion $Z \subseteq X$ of
semialgebraic sets. -/
noncomputable def restrictBoundedSemialgebraicHom
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) :
    boundedSemialgebraicSubalgebra X hX →ₐ[ℝ] boundedSemialgebraicSubalgebra Z hZ where
  toFun f :=
    ⟨f.1.comp ⟨Set.inclusion hZX, continuous_inclusion hZX⟩, by
      obtain ⟨C, hC⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp f.2).2
      refine mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr ⟨?_, C, fun z ↦ hC ⟨z.1, hZX z.2⟩⟩
      exact ((mem_semialgebraicSubalgebra_iff.mp f.2.1).mono hZ hZX).congr fun x hx ↦
        funext fun _ ↦ by simp [hx, hZX hx]⟩
  map_one' := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  commutes' _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Definitional unfolding of `Semialgebraic.restrictBoundedSemialgebraicHom`. -/
lemma restrictBoundedSemialgebraicHom_def
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (f : boundedSemialgebraicSubalgebra X hX) :
    restrictBoundedSemialgebraicHom hX hZ hZX f =
      ⟨f.1.comp ⟨Set.inclusion hZX, continuous_inclusion hZX⟩, by
        obtain ⟨C, hC⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp f.2).2
        refine mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr ⟨?_, C, fun z ↦ hC ⟨z.1, hZX z.2⟩⟩
        exact ((mem_semialgebraicSubalgebra_iff.mp f.2.1).mono hZ hZX).congr fun x hx ↦
          funext fun _ ↦ by simp [hx, hZX hx]⟩ := rfl

/-- Pointwise evaluation of `Semialgebraic.restrictBoundedSemialgebraicHom`. -/
@[simp, grind =]
theorem restrictBoundedSemialgebraicHom_apply
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (f : boundedSemialgebraicSubalgebra X hX) (z : ↥Z) :
    (restrictBoundedSemialgebraicHom hX hZ hZX f).1 z = f.1 ⟨z.1, hZX z.2⟩ := rfl

/-- Surjectivity of `restrictBoundedSemialgebraicHom` when $Z \subseteq X$ is relatively closed
and $\sigma$ is finite (`Delfs--Knebusch 1984`; `Bochnak--Coste--Roy 1998`, Prop. 2.6.9). -/
theorem restrictBoundedSemialgebraic_surjective [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) :
    Function.Surjective (restrictBoundedSemialgebraicHom hX hZ hZX) := fun g ↦ by
  obtain ⟨F, hF⟩ := exists_mem_boundedSemialgebraicSubalgebra_restrict_eq hX hZ hZX hZclosed g
  exact ⟨F, Subtype.ext (ContinuousMap.ext hF)⟩

end TietzeExtension

/-! ### 3. Maximal spectrum closure homeomorphism -/

section MaximalSpectrumRestriction

variable {σ : Type*}

private noncomputable def fixedMaximalSpectrumPt {X : Set (σ → ℝ)} (hX : IsSemialgebraic X)
    (x : ↥X) : MaximalSpectrum (boundedSemialgebraicSubalgebra X hX) :=
  ⟨fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x, isMaximal_fixedMaximalIdeal _ x⟩

/-- Contravariant restriction map
$\mathrm{Max}(\mathcal{S}^*(Z)) \to \mathrm{Max}(\mathcal{S}^*(X))$ induced by ideal contraction
along `restrictBoundedSemialgebraicHom hX hZ hZX` (`Fernando--Gamboa 2012`, 6.3–6.5). -/
noncomputable def maximalSpectrumRestrictMap [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) :
    MaximalSpectrum (boundedSemialgebraicSubalgebra Z hZ) →
      MaximalSpectrum (boundedSemialgebraicSubalgebra X hX) :=
  let _ : (restrictBoundedSemialgebraicHom hX hZ hZX).toRingHom.IsMaximalContracting :=
    .of_surjective (restrictBoundedSemialgebraic_surjective hX hZ hZX hZclosed)
  MaximalSpectrum.comap (restrictBoundedSemialgebraicHom hX hZ hZX).toRingHom

/-- Definitional unfolding of `Semialgebraic.maximalSpectrumRestrictMap`. -/
lemma maximalSpectrumRestrictMap_def [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) :
    maximalSpectrumRestrictMap hX hZ hZX hZclosed =
      let _ : (restrictBoundedSemialgebraicHom hX hZ hZX).toRingHom.IsMaximalContracting :=
        .of_surjective (restrictBoundedSemialgebraic_surjective hX hZ hZX hZclosed)
      MaximalSpectrum.comap (restrictBoundedSemialgebraicHom hX hZ hZX).toRingHom := rfl

/-- Underlying maximal ideal of `maximalSpectrumRestrictMap hX hZ hZX hZclosed m`. -/
@[simp, grind =]
theorem maximalSpectrumRestrictMap_asIdeal [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X))
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra Z hZ)) :
    (maximalSpectrumRestrictMap hX hZ hZX hZclosed m).asIdeal =
      m.asIdeal.comap (restrictBoundedSemialgebraicHom hX hZ hZX).toRingHom := rfl

/-- `maximalSpectrumRestrictMap hX hZ hZX hZclosed` is a closed topological embedding. -/
theorem isClosedEmbedding_maximalSpectrumRestrictMap [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) :
    Topology.IsClosedEmbedding (maximalSpectrumRestrictMap hX hZ hZX hZclosed) :=
  MaximalSpectrum.isClosedEmbedding_comap_of_surjective
    (restrictBoundedSemialgebraic_surjective hX hZ hZX hZclosed)

/-- The image of `maximalSpectrumRestrictMap hX hZ hZX hZclosed` equals the Zariski zero locus of
the restriction kernel. -/
theorem range_maximalSpectrumRestrictMap_eq_zeroLocus_ker [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) :
    Set.range (maximalSpectrumRestrictMap hX hZ hZX hZclosed) =
      MaximalSpectrum.zeroLocus
        (RingHom.ker (restrictBoundedSemialgebraicHom hX hZ hZX).toRingHom :
          Set (boundedSemialgebraicSubalgebra X hX)) :=
  MaximalSpectrum.range_comap_of_surjective
    (restrictBoundedSemialgebraic_surjective hX hZ hZX hZclosed)

/-- The image of `maximalSpectrumRestrictMap hX hZ hZX hZclosed` coincides with the Zariski closure
in $\mathrm{Max}(\mathcal{S}^*(X))$ of the image of $Z$ under fixed maximal ideals
(`Fernando--Gamboa 2012`, 6.3–6.5). -/
theorem range_maximalSpectrumRestrictMap_eq_closure [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) :
    Set.range (maximalSpectrumRestrictMap hX hZ hZX hZclosed) =
      _root_.closure ((fun x : ↥X ↦
        (⟨fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x,
          isMaximal_fixedMaximalIdeal _ x⟩ :
          MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))) '' (Subtype.val ⁻¹' Z)) := by
  let ιX := fixedMaximalSpectrumPt hX
  let ιZ := fixedMaximalSpectrumPt hZ
  let T : Set (MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) := ιX '' (Subtype.val ⁻¹' Z)
  have hT_sub : T ⊆ Set.range (maximalSpectrumRestrictMap hX hZ hZX hZclosed) := by
    rintro _ ⟨x, hxZ, rfl⟩
    refine ⟨ιZ ⟨x.1, hxZ⟩, MaximalSpectrum.ext (Ideal.ext fun f ↦ ?_)⟩
    rw [maximalSpectrumRestrictMap_asIdeal, Ideal.mem_comap]
    simp only [ιX, ιZ, fixedMaximalSpectrumPt, mem_fixedMaximalIdeal_iff]; rfl
  have hcl_sub : _root_.closure T ⊆ Set.range (maximalSpectrumRestrictMap hX hZ hZX hZclosed) :=
    (isClosedEmbedding_maximalSpectrumRestrictMap hX hZ hZX hZclosed)
      |>.isClosed_range.closure_subset_iff.mpr hT_sub
  have hker_eq : MaximalSpectrum.vanishingIdeal T =
      RingHom.ker (restrictBoundedSemialgebraicHom hX hZ hZX).toRingHom := by
    ext f
    rw [MaximalSpectrum.mem_vanishingIdeal, RingHom.mem_ker]
    refine ⟨fun hvan ↦ Subtype.ext (ContinuousMap.ext fun z ↦
        hvan _ ⟨⟨z.1, hZX z.2⟩, z.2, rfl⟩), fun hker _ ⟨x, hxZ, hx_eq⟩ ↦ hx_eq ▸ ?_⟩
    exact congrArg (fun g : boundedSemialgebraicSubalgebra Z hZ ↦ g.1 ⟨x.1, hxZ⟩) hker
  rw [range_maximalSpectrumRestrictMap_eq_zeroLocus_ker, ← hker_eq,
    MaximalSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  rfl

/-- Density of fixed maximal ideals in $\mathrm{Max}(\mathcal{S}^*(X))$
(`Fernando--Gamboa 2012`, Cor. 6.5). -/
theorem denseRange_fixedMaximalIdeal_boundedSemialgebraicSubalgebra [Finite σ]
    {X : Set (σ → ℝ)} (hX : IsSemialgebraic X) :
    DenseRange (fun x : ↥X ↦
      (⟨fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x,
        isMaximal_fixedMaximalIdeal _ x⟩ :
        MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))) := by
  have hXcl : IsClosed (Subtype.val ⁻¹' X : Set ↥X) := by
    convert (isClosed_univ : IsClosed (Set.univ : Set ↥X)) using 1; ext x; simp
  have heq := range_maximalSpectrumRestrictMap_eq_closure hX hX subset_rfl hXcl
  have hsurj : Function.Surjective (maximalSpectrumRestrictMap hX hX subset_rfl hXcl) := fun m ↦ by
    refine ⟨m, MaximalSpectrum.ext (Ideal.ext fun f ↦ ?_)⟩
    rw [maximalSpectrumRestrictMap_asIdeal, Ideal.mem_comap]
    have hid : restrictBoundedSemialgebraicHom hX hX subset_rfl f = f :=
      Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
    change restrictBoundedSemialgebraicHom hX hX subset_rfl f ∈ m.asIdeal ↔ f ∈ m.asIdeal
    rw [hid]
  rw [DenseRange, ← Set.image_univ,
    show (Set.univ : Set ↥X) = Subtype.val ⁻¹' X by ext x; simp,
    dense_iff_closure_eq, ← heq, hsurj.range_eq]

/-- **Maximal spectrum closure homeomorphism** (`Fernando--Gamboa 2012`, 6.3–6.5): for a relatively
closed semialgebraic subset $Z \subseteq X$, `maximalSpectrumRestrictMap` induces a homeomorphism
from $\mathrm{Max}(\mathcal{S}^*(Z))$ onto the Zariski closure in $\mathrm{Max}(\mathcal{S}^*(X))$
of the image of $Z$ under fixed maximal ideals. -/
noncomputable def maximalSpectrumRestrictHomeomorphClosure [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X)) :
    MaximalSpectrum (boundedSemialgebraicSubalgebra Z hZ) ≃ₜ
      _root_.closure ((fun x : ↥X ↦
        (⟨fixedMaximalIdeal (boundedSemialgebraicSubalgebra X hX) x,
          isMaximal_fixedMaximalIdeal _ x⟩ :
          MaximalSpectrum (boundedSemialgebraicSubalgebra X hX))) '' (Subtype.val ⁻¹' Z)) :=
  (isClosedEmbedding_maximalSpectrumRestrictMap hX hZ hZX hZclosed).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_maximalSpectrumRestrictMap_eq_closure hX hZ hZX hZclosed))

/-- Coercion to $\mathrm{Max}(\mathcal{S}^*(X))$ of
`maximalSpectrumRestrictHomeomorphClosure`. -/
@[simp, grind =]
theorem maximalSpectrumRestrictHomeomorphClosure_apply_coe [Finite σ]
    {X Z : Set (σ → ℝ)} (hX : IsSemialgebraic X) (hZ : IsSemialgebraic Z)
    (hZX : Z ⊆ X) (hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set ↥X))
    (m : MaximalSpectrum (boundedSemialgebraicSubalgebra Z hZ)) :
    (maximalSpectrumRestrictHomeomorphClosure hX hZ hZX hZclosed m :
      MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)) =
      maximalSpectrumRestrictMap hX hZ hZX hZclosed m := rfl

end MaximalSpectrumRestriction

/-! ### 4. Domain-authentic positive and negative witnesses -/

section Witnesses

private def boundaryUnitIntervalFinOne : Set (Fin 1 → ℝ) :=
  {x : Fin 1 → ℝ | x 0 = 0 ∨ x 0 = 1}

private lemma isSemialgebraic_boundaryUnitIntervalFinOne :
    IsSemialgebraic boundaryUnitIntervalFinOne := by
  convert (isSemialgebraic_eval_eq_zero (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)).union
    (isSemialgebraic_eval_eq (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) 1) using 1
  ext x; simp [boundaryUnitIntervalFinOne]

private lemma boundaryUnitIntervalFinOne_subset :
    boundaryUnitIntervalFinOne ⊆ ({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)) := by
  intro x hx
  rcases hx with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma isClosed_boundaryUnitIntervalFinOne :
    IsClosed (Subtype.val ⁻¹' boundaryUnitIntervalFinOne :
      Set ↥({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ))) :=
  ((isClosed_eq (continuous_apply 0) continuous_const).union
    (isClosed_eq (continuous_apply 0) continuous_const)).preimage continuous_subtype_val

/-- Positive witness on $[0, 1] \subseteq \mathbb{R}^1$: for any prescribed endpoint values
$a, b \in \mathbb{R}$, there exists $F \in \mathcal{S}^*([0, 1])$ interpolating $F(0) = a$ and
$F(1) = b$ with $|F(x)| \le \max(|a|, |b|)$ on $[0, 1]$. -/
theorem exists_mem_boundedSemialgebraicSubalgebra_unitIntervalFinOne_eq_endpoints (a b : ℝ) :
    ∃ F : boundedSemialgebraicSubalgebra {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
        isSemialgebraic_unitIntervalFinOne,
      F.1 ⟨fun _ ↦ 0, by simp⟩ = a ∧
      F.1 ⟨fun _ ↦ 1, by simp⟩ = b ∧
      ∀ x : ↥({x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)),
        |F.1 x| ≤ max |a| |b| := by
  let gC : C(↥boundaryUnitIntervalFinOne, ℝ) :=
    ⟨fun z ↦ a + (b - a) * z.1 0, continuous_const.add
      (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val))⟩
  have hg_semi : gC ∈ semialgebraicSubalgebra boundaryUnitIntervalFinOne
      isSemialgebraic_boundaryUnitIntervalFinOne := by
    convert eval_mem_semialgebraicSubalgebra isSemialgebraic_boundaryUnitIntervalFinOne
      (C a + C (b - a) * MvPolynomial.X 0) using 1
    ext z; simp [gC]
  have hg_abs : ∀ z : ↥boundaryUnitIntervalFinOne, |gC z| ≤ max |a| |b| := fun z ↦ by
    rcases z.2 with h0 | h1
    · simp [gC, h0]
    · simp [gC, h1]
  let g : boundedSemialgebraicSubalgebra boundaryUnitIntervalFinOne
      isSemialgebraic_boundaryUnitIntervalFinOne :=
    ⟨gC, mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr ⟨hg_semi, max |a| |b|, hg_abs⟩⟩
  obtain ⟨F, hF_eq, hF_abs⟩ := exists_mem_boundedSemialgebraicSubalgebra_restrict_eq_of_abs_le
    isSemialgebraic_unitIntervalFinOne isSemialgebraic_boundaryUnitIntervalFinOne
    boundaryUnitIntervalFinOne_subset isClosed_boundaryUnitIntervalFinOne g
    (le_trans (abs_nonneg a) (le_max_left |a| |b|)) hg_abs
  refine ⟨F, ?_, ?_, hF_abs⟩
  · simpa [g, gC] using hF_eq ⟨fun _ ↦ 0, Or.inl rfl⟩
  · simpa [g, gC] using hF_eq ⟨fun _ ↦ 1, Or.inr rfl⟩

/-- Semialgebraicity of the half-open unit interval $(0, 1]$ in `Fin 1 → ℝ`. -/
theorem isSemialgebraic_halfOpenUnitIntervalFinOne :
    IsSemialgebraic ({x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ 1} : Set (Fin 1 → ℝ)) := by
  convert (isSemialgebraic_eval_pos (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)).inter
    (isSemialgebraic_eval_nonneg (1 - MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)) using 1
  ext x; simp [sub_nonneg]

/-- Negative witness on $(0, 1] \subseteq [0, 1] \subseteq \mathbb{R}^1$: the reciprocal function
$x \mapsto (x_0)^{-1}$ lies in $\mathcal{S}((0, 1])$, yet $(0, 1]$ is not closed in $[0, 1]$ and
$(x_0)^{-1}$ admits no continuous extension to $[0, 1]$ (nor any extension in
$\mathcal{S}^*([0, 1])$). -/
theorem not_exists_continuous_extension_inv_halfOpenUnitIntervalFinOne :
    let U : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ 1}
    let I : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
    (∃ g : semialgebraicSubalgebra U isSemialgebraic_halfOpenUnitIntervalFinOne,
      ∀ x : ↥U, g.1 x = (x.1 0)⁻¹) ∧
    ¬ IsClosed (Subtype.val ⁻¹' U : Set ↥I) ∧
    ¬ ∃ F : C(↥I, ℝ), ∀ x : ↥U, F ⟨x.1, ⟨x.2.1.le, x.2.2⟩⟩ = (x.1 0)⁻¹ := by
  intro U I
  refine ⟨?_, ?_, ?_⟩
  · let gC : C(↥U, ℝ) :=
      ⟨fun x : ↥U ↦ (x.1 0)⁻¹,
        ((continuous_apply 0).comp continuous_subtype_val).inv₀ fun x ↦ x.2.1.ne'⟩
    have hg_semi : gC ∈ semialgebraicSubalgebra U isSemialgebraic_halfOpenUnitIntervalFinOne := by
      have hid : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ x 0) U :=
        (isSemialgebraicOn_eval (fun _ : Unit ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ))
          isSemialgebraic_halfOpenUnitIntervalFinOne).congr fun _ _ ↦ funext fun _ ↦ by simp
      exact continuousMap_mem_semialgebraicSubalgebra (hid.inv fun _ hx ↦ hx.1.ne')
        fun _ _ ↦ rfl
    exact ⟨⟨gC, hg_semi⟩, fun _ ↦ rfl⟩
  · intro hcl
    let x₀ : ↥I := ⟨fun _ ↦ 0, by simp [I]⟩
    have hx₀_cl : x₀ ∈ _root_.closure (Subtype.val ⁻¹' U : Set ↥I) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      let t : ℝ := min (ε / 2) 1
      have ht_pos : 0 < t := lt_min (half_pos hε) zero_lt_one
      have ht_lt : t < ε := (min_le_left (ε / 2) 1).trans_lt (half_lt_self hε)
      refine ⟨⟨fun _ ↦ t, ⟨ht_pos.le, min_le_right _ _⟩⟩, ⟨ht_pos, min_le_right _ _⟩, ?_⟩
      rw [Subtype.dist_eq, dist_pi_lt_iff hε]; intro i; fin_cases i
      simpa [x₀, Real.dist_eq, abs_of_pos ht_pos] using ht_lt
    have hx₀_pre : x₀ ∈ (Subtype.val ⁻¹' U : Set ↥I) := by rwa [hcl.closure_eq] at hx₀_cl
    exact lt_irrefl 0 hx₀_pre.1
  · rintro ⟨F, hF⟩
    let x₀ : ↥I := ⟨fun _ ↦ 0, by simp [I]⟩
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp (F.continuous.continuousAt (x := x₀)).tendsto 1 zero_lt_one)
    let t : ℝ := min (δ / 2) (1 / (|F x₀| + 2))
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by positivity)
    have ht_lt_δ : t < δ := (min_le_left (δ / 2) _).trans_lt (half_lt_self hδ)
    have ht_le1 : t ≤ 1 := (min_le_right _ _).trans
      ((div_le_one (by positivity : (0 : ℝ) < |F x₀| + 2)).mpr (by linarith [abs_nonneg (F x₀)]))
    let xt : ↥I := ⟨fun _ ↦ t, ⟨ht_pos.le, ht_le1⟩⟩
    have hdist : dist xt x₀ < δ := by
      rw [Subtype.dist_eq, dist_pi_lt_iff hδ]; intro i; fin_cases i
      simpa [xt, x₀, Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ
    have hF_close : |F xt - F x₀| < 1 := by simpa [Real.dist_eq] using hδ_ball hdist
    have hF_val : F xt = t⁻¹ := hF ⟨fun _ ↦ t, ⟨ht_pos, ht_le1⟩⟩
    have hinv_gt : |F x₀| + 2 ≤ t⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ ht_pos]
      have hmul : t * (|F x₀| + 2) ≤ 1 := by
        calc t * (|F x₀| + 2) ≤ (1 / (|F x₀| + 2)) * (|F x₀| + 2) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = 1 := div_mul_cancel₀ 1 (by positivity)
      linarith
    have hsub_le : |F xt - F x₀| ≥ |F xt| - |F x₀| := abs_sub_abs_le_abs_sub (F xt) (F x₀)
    rw [hF_val] at hF_close hsub_le
    rw [abs_of_pos (inv_pos.mpr ht_pos)] at hsub_le
    linarith

end Witnesses

end Semialgebraic
