module

public import PaperLib.Geometry.Metric.CATZeroSplitting.FlatTorus
public import PaperLib.MeasureTheory.OptimalTransport.ArensEells

/-!
# Sturm / Cartan $L^2$-Barycenters and Equivariant Homotopy Equivalence

This module constructs the canonical Sturm / Cartan $L^2$-barycenter on complete $\mathrm{CAT}(0)$
metric spaces and applies it to establish equivariant homotopy equivalence of $\mathrm{CAT}(0)$
lattices, together with positive and negative witnesses on $\mathbb{R}$ and $\mathbb{R}^2$:

1. **Sturm / Cartan $L^2$-Barycenter**:
   - `Metric.catZeroEnergy`, `Metric.catZeroBarycenter`: the unique minimizer of
     $z \mapsto \int d(z, x)^2\,d\mu(x)$ for finitely supported probability measures on a complete
     $\mathrm{CAT}(0)$ space.
   - `Metric.catZeroBarycenter_variance_le`: Sturm's variance inequality
     $E_\mu(b(\mu)) + d(b(\mu), z)^2 \le E_\mu(z)$.
   - `Metric.catZeroBarycenter_map_isometryEquiv`: $\mathrm{Isom}(X)$-equivariance
     $b(g_*\mu) = g(b(\mu))$.
   - `Metric.lipschitzWith_one_catZeroBarycenter`: Sturm's $1$-Lipschitz contraction with respect
     to the $1$-Wasserstein distance on `OptimalTransport.FiniteProbMeasure X`.
2. **Equivariant Homotopy Equivalence of $\mathrm{CAT}(0)$ Lattices (`[CS23, Thm 5.4]`)**:
   - `Metric.exists_equivariant_homotopyEquiv_of_isCocompactAction`: two isomorphic metrically
     proper cocompact $\mathrm{CAT}(0)$ lattices admit continuous equivariant mutual homotopy
     inverses with continuous equivariant geodesic homotopies.
3. **Nontrivial Positive and Negative Witnesses** on $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Metric.catZeroEnergy`, `Metric.catZeroBarycenter`, `Metric.catZeroBarycenter_variance_le`,
  `Metric.eq_catZeroBarycenter_of_isMin`, `Metric.catZeroBarycenter_dirac`,
  `Metric.catZeroBarycenter_map_isometryEquiv`, `Metric.lipschitzWith_one_catZeroBarycenter`,
  `Metric.isLipschitzBarycenter_catZeroBarycenter`.
- `Metric.exists_equivariant_homotopyEquiv_of_isCocompactAction`.
- `Metric.witness_addOne_real`, `Metric.witness_neg_real`,
  `Metric.witness_intLattice_euclidean2`.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace Metric

/-! ### 1. Sturm / Cartan $L^2$-Barycenter on Complete $\mathrm{CAT}(0)$ Spaces -/

section Barycenter

variable {X : Type*} [MetricSpace X]

/-- The $L^2$-variance (Fréchet) energy $z \mapsto \int d(z, x)^2\,d\mu(x)$ of a finitely supported
probability measure $\mu$ on a metric space $X$. -/
def catZeroEnergy (μ : OptimalTransport.FiniteProbMeasure X) (z : X) : ℝ :=
  μ.integral (fun x ↦ dist z x ^ 2)

theorem catZeroEnergy_def (μ : OptimalTransport.FiniteProbMeasure X) (z : X) :
    catZeroEnergy μ z = μ.integral (fun x ↦ dist z x ^ 2) := (rfl)

private lemma catZeroEnergy_nonneg (μ : OptimalTransport.FiniteProbMeasure X) (z : X) :
    0 ≤ catZeroEnergy μ z := by
  rw [catZeroEnergy_def, OptimalTransport.FiniteProbMeasure.integral_def]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ.nonneg x) (sq_nonneg _)

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (c : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_catZeroEnergy (μ : OptimalTransport.FiniteProbMeasure X) :
    Continuous (catZeroEnergy μ) := by
  have heq : catZeroEnergy μ = fun z ↦ ∑ x ∈ μ.toFun.support, μ.toFun x * dist z x ^ 2 := rfl
  rw [heq]
  exact continuous_sum_finset _ _ fun x _ ↦
    continuous_const.mul ((continuous_id.dist continuous_const).pow 2)

private lemma catZeroEnergy_geodesic_le [TauCeti.IsCATZeroSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) (y₁ y₂ : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    catZeroEnergy μ (TauCeti.catZeroGeodesic y₁ y₂ t) + t * (1 - t) * dist y₁ y₂ ^ 2 ≤
      (1 - t) * catZeroEnergy μ y₁ + t * catZeroEnergy μ y₂ := by
  have hpt (x : X) : dist (TauCeti.catZeroGeodesic y₁ y₂ t) x ^ 2 + t * (1 - t) * dist y₁ y₂ ^ 2 ≤
      (1 - t) * dist y₁ x ^ 2 + t * dist y₂ x ^ 2 := by
    have h := (TauCeti.isGeodesicSegment_catZeroGeodesic y₁ y₂).dist_sq_le x ht
    rw [dist_comm x y₁, dist_comm x y₂, dist_comm x (TauCeti.catZeroGeodesic y₁ y₂ t)] at h
    linarith
  have hint := μ.integral_mono hpt
  rw [μ.integral_add, μ.integral_const, μ.integral_add, μ.integral_smul, μ.integral_smul] at hint
  exact hint

private lemma existsUnique_min_catZeroEnergy [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    ∃! b : X, ∀ z : X, catZeroEnergy μ b + dist b z ^ 2 ≤ catZeroEnergy μ z := by
  let x₀ : X := μ.support_nonempty.choose
  set E₀ := sInf (range (catZeroEnergy μ))
  have hne_rng : (range (catZeroEnergy μ)).Nonempty := ⟨catZeroEnergy μ x₀, x₀, rfl⟩
  have hbdd : BddBelow (range (catZeroEnergy μ)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact catZeroEnergy_nonneg μ z⟩
  have hE₀_le (z : X) : E₀ ≤ catZeroEnergy μ z := csInf_le hbdd ⟨z, rfl⟩
  have hex_seq (n : ℕ) : ∃ z : X, catZeroEnergy μ z < E₀ + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt hne_rng
      (lt_add_of_pos_right E₀ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨z, hz⟩
  choose u hu using hex_seq
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmid := catZeroEnergy_geodesic_le μ (u m) (u n) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h1 : E₀ ≤ catZeroEnergy μ (TauCeti.catZeroGeodesic (u m) (u n) (1 / 2)) := hE₀_le _
    have hm1 : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    have hn1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have hlt_N : 1 / ((N : ℝ) + 1) < ε ^ 2 / 4 := by
      have hpos : 0 < (N : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      have : 4 / ε ^ 2 < (N : ℝ) + 1 := hN.trans (by linarith)
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).1 this
      linarith
    have hlt_m : 1 / ((m : ℝ) + 1) < ε ^ 2 / 4 :=
      (one_div_le_one_div_of_le (by positivity) hm1).trans_lt hlt_N
    have hlt_n : 1 / ((n : ℝ) + 1) < ε ^ 2 / 4 :=
      (one_div_le_one_div_of_le (by positivity) hn1).trans_lt hlt_N
    have hsq : dist (u m) (u n) ^ 2 < ε ^ 2 := by
      have := hu m; have := hu n; linarith
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hEb : catZeroEnergy μ b = E₀ := by
    have hlim : Tendsto (fun n : ℕ ↦ E₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 E₀) := by
      simpa using (tendsto_const_nhds (x := E₀)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle : catZeroEnergy μ b ≤ E₀ :=
      le_of_tendsto_of_tendsto ((continuous_catZeroEnergy μ).tendsto b |>.comp hb) hlim
        (Eventually.of_forall fun n ↦ (hu n).le)
    exact le_antisymm hle (hE₀_le b)
  have hvar (z : X) : catZeroEnergy μ b + dist b z ^ 2 ≤ catZeroEnergy μ z := by
    have hstep (n : ℕ) : (1 - 1 / ((n : ℝ) + 2)) * dist b z ^ 2 ≤
        catZeroEnergy μ z - catZeroEnergy μ b := by
      set t : ℝ := 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h1 := catZeroEnergy_geodesic_le μ b z ⟨ht0.le, ht1⟩
      have h2 : catZeroEnergy μ b ≤ catZeroEnergy μ (TauCeti.catZeroGeodesic b z t) :=
        hEb.symm ▸ hE₀_le _
      have h3 : t * ((1 - t) * dist b z ^ 2) ≤ t * (catZeroEnergy μ z - catZeroEnergy μ b) := by
        linarith
      exact le_of_mul_le_mul_left h3 ht0
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h0.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * dist b z ^ 2) atTop
        (𝓝 (dist b z ^ 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const (dist b z ^ 2)
    have hle := le_of_tendsto hlim (Eventually.of_forall hstep)
    linarith
  refine ⟨b, hvar, fun b' hb' ↦ ?_⟩
  have h1 := hvar b'
  have h2 := hb' b
  rw [dist_comm] at h2
  have h0 : dist b b' = 0 := by nlinarith [dist_nonneg (x := b) (y := b')]
  exact (dist_eq_zero.1 h0).symm

/-- The **Sturm / Cartan $L^2$-barycenter** of a finitely supported probability measure $\mu$ on a
complete $\mathrm{CAT}(0)$ metric space $X$, defined as the unique minimizer of
$z \mapsto \int d(z, x)^2\,d\mu(x)$. -/
noncomputable def catZeroBarycenter [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) : X :=
  (existsUnique_min_catZeroEnergy μ).choose

/-- **Sturm's Variance Inequality** for `catZeroBarycenter`. -/
theorem catZeroBarycenter_variance_le [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) (z : X) :
    catZeroEnergy μ (catZeroBarycenter μ) + dist (catZeroBarycenter μ) z ^ 2 ≤
      catZeroEnergy μ z :=
  (existsUnique_min_catZeroEnergy μ).choose_spec.1 z

/-- Uniqueness characterization of `catZeroBarycenter`: any point minimizing `catZeroEnergy μ`
equals `catZeroBarycenter μ`. -/
theorem eq_catZeroBarycenter_of_isMin [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    {μ : OptimalTransport.FiniteProbMeasure X} {b : X}
    (hb : ∀ z : X, catZeroEnergy μ b ≤ catZeroEnergy μ z) :
    b = catZeroBarycenter μ := by
  have h1 := catZeroBarycenter_variance_le μ b
  have h2 := hb (catZeroBarycenter μ)
  have h0 : dist (catZeroBarycenter μ) b = 0 := by
    nlinarith [dist_nonneg (x := catZeroBarycenter μ) (y := b)]
  exact (dist_eq_zero.1 h0).symm

/-- The Sturm/Cartan barycenter of a Dirac mass $\delta_x$ is $x$. -/
@[simp] theorem catZeroBarycenter_dirac [CompleteSpace X] [TauCeti.IsCATZeroSpace X] (x : X) :
    catZeroBarycenter (OptimalTransport.FiniteProbMeasure.dirac x) = x :=
  (eq_catZeroBarycenter_of_isMin fun z ↦ by
    simp only [catZeroEnergy_def, OptimalTransport.FiniteProbMeasure.integral_dirac, dist_self,
      zero_pow two_ne_zero]
    exact sq_nonneg _).symm

/-- **Isometry equivariance** of the Sturm/Cartan $L^2$-barycenter on a complete $\mathrm{CAT}(0)$
space: $b(g_*\mu) = g(b(\mu))$ for every $g \in \mathrm{Isom}(X)$. -/
theorem catZeroBarycenter_map_isometryEquiv [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
    (g : X ≃ᵢ X) (μ : OptimalTransport.FiniteProbMeasure X) :
    catZeroBarycenter (μ.map g) = g (catZeroBarycenter μ) := by
  refine (eq_catZeroBarycenter_of_isMin fun z ↦ ?_).symm
  simp only [catZeroEnergy_def, OptimalTransport.FiniteProbMeasure.integral_map]
  change μ.integral (fun x ↦ dist (g (catZeroBarycenter μ)) (g x) ^ 2) ≤
    μ.integral (fun x ↦ dist z (g x) ^ 2)
  have h1 : μ.integral (fun x ↦ dist (g (catZeroBarycenter μ)) (g x) ^ 2) =
      catZeroEnergy μ (catZeroBarycenter μ) := by
    simp only [catZeroEnergy_def, g.dist_eq]
  have h2 : μ.integral (fun x ↦ dist z (g x) ^ 2) = catZeroEnergy μ (g.symm z) := by
    simp only [catZeroEnergy_def]; congr 1; ext x
    rw [← g.dist_eq (g.symm z) x, g.apply_symm_apply]
  rw [h1, h2]
  have hvar := catZeroBarycenter_variance_le μ (g.symm z)
  linarith [sq_nonneg (dist (catZeroBarycenter μ) (g.symm z))]

/-- **Sturm's $1$-Lipschitz Contraction Theorem**: on a complete $\mathrm{CAT}(0)$ metric space,
the $L^2$-barycenter map $\mathcal{P}_{\mathrm{fin}}(X) \to X$ is $1$-Lipschitz with respect to
the $1$-Wasserstein distance. -/
theorem lipschitzWith_one_catZeroBarycenter [CompleteSpace X] [TauCeti.IsCATZeroSpace X] :
    LipschitzWith 1 (catZeroBarycenter (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  rw [NNReal.coe_one, one_mul, OptimalTransport.FiniteProbMeasure.dist_def,
    OptimalTransport.FiniteProbMeasure.wassersteinDist_def]
  refine le_csInf ⟨_, OptimalTransport.FiniteProbMeasure.prodCoupling μ ν,
    OptimalTransport.FiniteProbMeasure.isCoupling_prodCoupling μ ν, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  set b₁ := catZeroBarycenter μ; set b₂ := catZeroBarycenter ν
  have h1 := catZeroBarycenter_variance_le μ b₂
  have h2 := catZeroBarycenter_variance_le ν b₁
  rw [dist_comm b₂ b₁] at h2
  have hsum : 2 * dist b₁ b₂ ^ 2 ≤
      (catZeroEnergy μ b₂ - catZeroEnergy μ b₁) + (catZeroEnergy ν b₁ - catZeroEnergy ν b₂) := by
    linarith
  have hrew : (catZeroEnergy μ b₂ - catZeroEnergy μ b₁) +
      (catZeroEnergy ν b₁ - catZeroEnergy ν b₂) =
      π.sum (fun p w ↦ w * (dist b₂ p.1 ^ 2 + dist b₁ p.2 ^ 2 -
        dist b₁ p.1 ^ 2 - dist b₂ p.2 ^ 2)) := by
    simp only [catZeroEnergy_def, ← hπ.sum_fst, ← hπ.sum_snd, Finsupp.sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hquad : π.sum (fun p w ↦ w * (dist b₂ p.1 ^ 2 + dist b₁ p.2 ^ 2 -
      dist b₁ p.1 ^ 2 - dist b₂ p.2 ^ 2)) ≤
      2 * dist b₁ b₂ * π.sum (fun p w ↦ w * dist p.1 p.2) := by
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hq := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le b₁ p.1 b₂ p.2
    rw [dist_comm p.1 b₂] at hq
    have hpt : dist b₂ p.1 ^ 2 + dist b₁ p.2 ^ 2 - dist b₁ p.1 ^ 2 - dist b₂ p.2 ^ 2 ≤
        2 * dist b₁ b₂ * dist p.1 p.2 := by linarith
    have hw : 0 ≤ π p := hπ.1 p
    have hmul := mul_le_mul_of_nonneg_left hpt hw
    linarith
  have hineq : 2 * dist b₁ b₂ ^ 2 ≤ 2 * dist b₁ b₂ * π.sum (fun p w ↦ w * dist p.1 p.2) :=
    hsum.trans (hrew ▸ hquad)
  rcases (dist_nonneg (x := b₁) (y := b₂)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hπ.1 p) dist_nonneg
  · nlinarith

/-- Every complete $\mathrm{CAT}(0)$ metric space admits a $1$-Lipschitz barycenter map
(`OptimalTransport.IsLipschitzBarycenter X 1 catZeroBarycenter`). -/
theorem isLipschitzBarycenter_catZeroBarycenter [CompleteSpace X] [TauCeti.IsCATZeroSpace X] :
    OptimalTransport.IsLipschitzBarycenter X 1 (catZeroBarycenter (X := X)) :=
  (OptimalTransport.isLipschitzBarycenter_iff X 1 _).2
    ⟨lipschitzWith_one_catZeroBarycenter, catZeroBarycenter_dirac⟩

end Barycenter

/-! ### 2. Equivariant Homotopy Equivalence of $\mathrm{CAT}(0)$ Lattices -/

section EquivariantHomotopy

private lemma exists_equivariant_continuous_map {X₁ X₂ : Type*} [MetricSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompleteSpace X₂] [TauCeti.IsCATZeroSpace X₂] [Nonempty X₂]
    {Γ₁ : Subgroup (X₁ ≃ᵢ X₁)} {Γ₂ : Subgroup (X₂ ≃ᵢ X₂)} (hprop₁ : IsMetricProperAction Γ₁)
    (hco₁ : IsCocompactAction Γ₁) (φ : Γ₁ →* Γ₂) :
    ∃ F : X₁ → X₂, Continuous F ∧ ∀ (g : Γ₁) (x : X₁), F (g.1 x) = (φ g).1 (F x) := by
  classical
  obtain ⟨x₁⟩ := ‹Nonempty X₁›
  obtain ⟨x₂⟩ := ‹Nonempty X₂›
  obtain ⟨D, hD, hcov⟩ := isCocompactAction_iff.1 hco₁
  let wRaw (x : X₁) (g : Γ₁) : ℝ := max 0 (D + 1 - dist x (g.1 x₁))
  have hw_nonneg (x : X₁) (g : Γ₁) : 0 ≤ wRaw x g := le_max_left _ _
  have hw_supp_fin (x₀ : X₁) :
      ∃ S : Finset Γ₁, ∀ x ∈ Metric.ball x₀ 1, ∀ g : Γ₁, g ∉ S → wRaw x g = 0 := by
    let R : ℝ := dist x₁ x₀ + D + 2
    have hfin : ({g : X₁ ≃ᵢ X₁ | g ∈ Γ₁ ∧ dist x₁ (g x₁) ≤ R} : Set (X₁ ≃ᵢ X₁)).Finite :=
      isMetricProperAction_iff.1 hprop₁ x₁ R
    have hpre : ({g : Γ₁ | dist x₁ (g.1 x₁) ≤ R} : Set Γ₁).Finite :=
      hfin.preimage Subtype.val_injective.injOn |>.subset fun g hg ↦ ⟨g.2, hg⟩
    refine ⟨hpre.toFinset, fun x hx g hg ↦ ?_⟩
    have hgt : R < dist x₁ (g.1 x₁) := by
      by_contra hle; push Not at hle
      exact hg (hpre.mem_toFinset.2 hle)
    have hdist : D + 1 ≤ dist x (g.1 x₁) := by
      have ht1 := dist_triangle x₁ x₀ (g.1 x₁)
      have ht2 := dist_triangle x₀ x (g.1 x₁)
      have hx1 : dist x x₀ < 1 := Metric.mem_ball.1 hx
      rw [dist_comm x₀ x] at ht2
      linarith
    simp only [wRaw, max_eq_left_iff]; linarith
  have hfin_supp (x : X₁) : ({g : Γ₁ | wRaw x g ≠ 0} : Set Γ₁).Finite := by
    obtain ⟨S, hS⟩ := hw_supp_fin x
    exact S.finite_toSet.subset fun g hg ↦ by
      by_contra hnot; exact hg (hS x (Metric.mem_ball_self zero_lt_one) g hnot)
  let wFinsupp (x : X₁) : Γ₁ →₀ ℝ := Finsupp.ofSupportFinite (wRaw x) (hfin_supp x)
  have hZ_ge_one (x : X₁) : 1 ≤ (wFinsupp x).sum (fun _ v ↦ v) := by
    obtain ⟨g, hg, hgx⟩ := hcov x₁ x
    rw [dist_comm] at hgx
    have hwg : 1 ≤ wRaw x ⟨g, hg⟩ := by
      simp only [wRaw, le_max_iff]; right; linarith
    have hmem : (⟨g, hg⟩ : Γ₁) ∈ (wFinsupp x).support := by
      rw [Finsupp.mem_support_iff]; change wRaw x ⟨g, hg⟩ ≠ 0; linarith
    exact hwg.trans (Finset.single_le_sum (fun h _ ↦ hw_nonneg x h) hmem)
  have hZ_pos (x : X₁) : 0 < (wFinsupp x).sum (fun _ v ↦ v) :=
    lt_of_lt_of_le zero_lt_one (hZ_ge_one x)
  let pFinsupp (x : X₁) : Γ₁ →₀ ℝ := ((wFinsupp x).sum (fun _ v ↦ v))⁻¹ • wFinsupp x
  let μ (x : X₁) : OptimalTransport.FiniteProbMeasure X₂ :=
    { toFun := (pFinsupp x).mapDomain (fun g : Γ₁ ↦ (φ g).1 x₂)
      nonneg := fun y ↦ by
        rw [Finsupp.mapDomain, Finsupp.sum_apply]
        refine Finset.sum_nonneg fun g _ ↦ ?_
        dsimp only
        rw [Finsupp.single_apply]; split_ifs
        · exact mul_nonneg (inv_nonneg.2 (hZ_pos x).le) (hw_nonneg x g)
        · exact le_rfl
      sum_eq_one := by
        change ((pFinsupp x).mapDomain (fun g : Γ₁ ↦ (φ g).1 x₂)).sum (fun _ r ↦ r) = 1
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        dsimp only [pFinsupp]
        rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
        simp only [smul_eq_mul, ← Finsupp.mul_sum]
        exact inv_mul_cancel₀ (hZ_pos x).ne' }
  have hμ_int (x : X₁) (f : X₂ → ℝ) :
      (μ x).integral f = ((wFinsupp x).sum (fun _ v ↦ v))⁻¹ *
        (wFinsupp x).sum (fun g v ↦ v * f ((φ g).1 x₂)) := by
    rw [OptimalTransport.FiniteProbMeasure.integral_def]
    change ((pFinsupp x).mapDomain (fun g : Γ₁ ↦ (φ g).1 x₂)).sum (fun y r ↦ r * f y) = _
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    dsimp only [pFinsupp]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
  have hμ_equiv (γ : Γ₁) (x : X₁) : μ (γ.1 x) = (μ x).map (φ γ).1 := by
    ext y
    simp only [OptimalTransport.FiniteProbMeasure.map_toFun]
    change ((pFinsupp (γ.1 x)).mapDomain (fun g : Γ₁ ↦ (φ g).1 x₂)) y =
      (((pFinsupp x).mapDomain (fun g : Γ₁ ↦ (φ g).1 x₂)).mapDomain (φ γ).1) y
    rw [← Finsupp.mapDomain_comp]
    have hw_shift (g : Γ₁) : wRaw (γ.1 x) g = wRaw x (γ⁻¹ * g) := by
      simp only [wRaw]; congr 2
      rw [← γ.1.dist_eq x ((γ⁻¹ * g).1 x₁)]
      congr 1; change g.1 x₁ = (γ.1 * (γ.1⁻¹ * g.1)) x₁; simp
    have hZ_eq : (wFinsupp (γ.1 x)).sum (fun _ v ↦ v) = (wFinsupp x).sum (fun _ v ↦ v) := by
      have hmap : (wFinsupp (γ.1 x)).mapDomain (fun g : Γ₁ ↦ γ⁻¹ * g) = wFinsupp x := by
        ext g
        have heq : g = γ⁻¹ * (γ * g) := by simp
        conv_lhs => rw [heq]
        rw [Finsupp.mapDomain_apply_of_injective
          (fun a b (hab : γ⁻¹ * a = γ⁻¹ * b) ↦ mul_left_cancel hab)]
        change wRaw (γ.1 x) (γ * g) = wRaw x g
        rw [hw_shift]; simp
      have h1 := Finsupp.sum_mapDomain_index (f := fun g : Γ₁ ↦ γ⁻¹ * g)
        (s := wFinsupp (γ.1 x)) (h := fun _ v ↦ v) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hmap] at h1; exact h1.symm
    have hp_map : (pFinsupp x).mapDomain (fun g : Γ₁ ↦ γ * g) = pFinsupp (γ.1 x) := by
      ext g
      have heq : g = γ * (γ⁻¹ * g) := by simp
      conv_lhs => rw [heq]
      rw [Finsupp.mapDomain_apply_of_injective
        (fun a b (hab : γ * a = γ * b) ↦ mul_left_cancel hab)]
      simp only [pFinsupp, Finsupp.smul_apply, smul_eq_mul, hZ_eq]
      congr 1; change wRaw x (γ⁻¹ * g) = wRaw (γ.1 x) g; exact (hw_shift g).symm
    have hcomp_eq : ((φ γ).1 ∘ fun g : Γ₁ ↦ (φ g).1 x₂) =
        (fun g : Γ₁ ↦ (φ g).1 x₂) ∘ (fun g : Γ₁ ↦ γ * g) := by
      ext g; simp only [Function.comp_apply, map_mul]; rfl
    rw [hcomp_eq, Finsupp.mapDomain_comp, hp_map]
  have hμ_cont : Continuous μ := by
    rw [continuous_iff_continuousAt]; intro x₀
    obtain ⟨S, hS⟩ := hw_supp_fin x₀
    have hsum_on (x : X₁) (hx : x ∈ Metric.ball x₀ 1) (h : Γ₁ → ℝ → ℝ)
        (h0 : ∀ g, h g 0 = 0) :
        (wFinsupp x).sum h = ∑ g ∈ S, h g (wRaw x g) := by
      rw [Finsupp.sum]
      refine Finset.sum_subset (fun g hg ↦ ?_) (fun g _ hg ↦ ?_)
      · by_contra hnot
        exact (Finsupp.mem_support_iff.1 hg) (hS x hx g hnot)
      · rw [Finsupp.notMem_support_iff.1 hg]; exact h0 g
    let pS (x : X₁) (g : Γ₁) : ℝ := wRaw x g / ∑ h ∈ S, wRaw x h
    have hdist_le (x : X₁) (hx : x ∈ Metric.ball x₀ 1) :
        dist (μ x) (μ x₀) ≤ ∑ g ∈ S, |pS x g - pS x₀ g| * dist ((φ g).1 x₂) x₂ := by
      rw [OptimalTransport.FiniteProbMeasure.dist_eq_krNorm_sub,
        OptimalTransport.ZeroMassSignedMeasure.norm_def,
        OptimalTransport.ZeroMassSignedMeasure.krNorm_def]
      refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le, by simp⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      rw [OptimalTransport.ZeroMassSignedMeasure.integral_ofSub]
      have hconst : (μ x).integral (fun _ ↦ f x₂) = (μ x₀).integral (fun _ ↦ f x₂) := by
        simp [OptimalTransport.FiniteProbMeasure.integral_const]
      have hsub_f : (μ x).integral f - (μ x₀).integral f =
          (μ x).integral (fun y ↦ f y - f x₂) - (μ x₀).integral (fun y ↦ f y - f x₂) := by
        rw [OptimalTransport.FiniteProbMeasure.integral_sub,
          OptimalTransport.FiniteProbMeasure.integral_sub, hconst]; ring
      rw [hsub_f, hμ_int x, hμ_int x₀,
        hsum_on x hx (fun _ v ↦ v) (fun _ ↦ rfl),
        hsum_on x hx (fun g v ↦ v * (f ((φ g).1 x₂) - f x₂)) (fun _ ↦ zero_mul _),
        hsum_on x₀ (Metric.mem_ball_self zero_lt_one) (fun _ v ↦ v) (fun _ ↦ rfl),
        hsum_on x₀ (Metric.mem_ball_self zero_lt_one)
          (fun g v ↦ v * (f ((φ g).1 x₂) - f x₂)) (fun _ ↦ zero_mul _)]
      have hrew : (∑ g ∈ S, wRaw x g)⁻¹ * (∑ g ∈ S, wRaw x g * (f ((φ g).1 x₂) - f x₂)) -
          (∑ g ∈ S, wRaw x₀ g)⁻¹ * (∑ g ∈ S, wRaw x₀ g * (f ((φ g).1 x₂) - f x₂)) =
          ∑ g ∈ S, (pS x g - pS x₀ g) * (f ((φ g).1 x₂) - f x₂) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, pS, div_eq_inv_mul]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hrew]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using hf.dist_le_mul ((φ g).1 x₂) x₂) (abs_nonneg _)
    have hcont_w (g : Γ₁) : Continuous (fun x : X₁ ↦ wRaw x g) :=
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
    have hcont_den : Continuous (fun x : X₁ ↦ ∑ h ∈ S, wRaw x h) :=
      continuous_sum_finset S (fun h x ↦ wRaw x h) fun h _ ↦ hcont_w h
    have hden_pos : ∑ h ∈ S, wRaw x₀ h ≠ 0 := by
      have := hZ_pos x₀
      rw [hsum_on x₀ (Metric.mem_ball_self zero_lt_one) (fun _ v ↦ v) (fun _ ↦ rfl)] at this
      exact this.ne'
    have hcont_pS (g : Γ₁) : ContinuousAt (fun x : X₁ ↦ pS x g) x₀ :=
      (hcont_w g).continuousAt.div hcont_den.continuousAt hden_pos
    have hlim : Tendsto (fun x : X₁ ↦ ∑ g ∈ S, |pS x g - pS x₀ g| * dist ((φ g).1 x₂) x₂)
        (𝓝 x₀) (𝓝 0) := by
      have h0 : (∑ g ∈ S, (0 : ℝ)) = 0 := Finset.sum_const_zero
      rw [← h0]
      exact tendsto_sum_finset S
        (fun g x ↦ |pS x g - pS x₀ g| * dist ((φ g).1 x₂) x₂) (fun _ ↦ 0) fun g _ ↦ by
          have h1 : Tendsto (fun x ↦ |pS x g - pS x₀ g|) (𝓝 x₀) (𝓝 0) := by
            simpa using ((hcont_pS g).tendsto.sub (tendsto_const_nhds (x := pS x₀ g))).abs
          simpa using h1.mul (tendsto_const_nhds (x := dist ((φ g).1 x₂) x₂))
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.tendsto_nhds_nhds.1 hlim ε hε
    refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun x hx ↦ ?_⟩
    have hx_ball : x ∈ Metric.ball x₀ 1 := Metric.mem_ball.2 (hx.trans_le (min_le_right _ _))
    have h1 := hdist_le x hx_ball
    have h2 := hclose (hx.trans_le (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) dist_nonneg)] at h2
    exact h1.trans_lt h2
  refine ⟨fun x ↦ catZeroBarycenter (μ x),
    lipschitzWith_one_catZeroBarycenter.continuous.comp hμ_cont, fun g x ↦ ?_⟩
  dsimp only
  rw [hμ_equiv g x, catZeroBarycenter_map_isometryEquiv]

/-- **Equivariant Homotopy Equivalence of $\mathrm{CAT}(0)$ Lattices** (`[CS23, Thm 5.4]`):
given metrically proper cocompact isometric actions of $\Gamma_1$ on a complete $\mathrm{CAT}(0)$
space $X_1$ and $\Gamma_2$ on a complete $\mathrm{CAT}(0)$ space $X_2$ together with a group
isomorphism $\varphi : \Gamma_1 \simeq^* \Gamma_2$, there exist continuous equivariant maps
$F : X_1 \to X_2$ and $G : X_2 \to X_1$ and continuous equivariant homotopies
$G \circ F \simeq \mathrm{id}_{X_1}$ and $F \circ G \simeq \mathrm{id}_{X_2}$. -/
theorem exists_equivariant_homotopyEquiv_of_isCocompactAction
    {X₁ X₂ : Type*} [MetricSpace X₁] [CompleteSpace X₁] [TauCeti.IsCATZeroSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompleteSpace X₂] [TauCeti.IsCATZeroSpace X₂] [Nonempty X₂]
    {Γ₁ : Subgroup (X₁ ≃ᵢ X₁)} {Γ₂ : Subgroup (X₂ ≃ᵢ X₂)}
    (hprop₁ : IsMetricProperAction Γ₁) (hco₁ : IsCocompactAction Γ₁)
    (hprop₂ : IsMetricProperAction Γ₂) (hco₂ : IsCocompactAction Γ₂)
    (φ : Γ₁ ≃* Γ₂) :
    ∃ (F : X₁ → X₂) (G : X₂ → X₁)
      (H₁ : Icc (0 : ℝ) 1 × X₁ → X₁) (H₂ : Icc (0 : ℝ) 1 × X₂ → X₂),
      Continuous F ∧ Continuous G ∧ Continuous H₁ ∧ Continuous H₂ ∧
      (∀ (g : Γ₁) (x : X₁), F (g.1 x) = (φ g).1 (F x)) ∧
      (∀ (g : Γ₂) (y : X₂), G (g.1 y) = (φ.symm g).1 (G y)) ∧
      (∀ x : X₁, H₁ (⟨0, left_mem_Icc.2 zero_le_one⟩, x) = G (F x)) ∧
      (∀ x : X₁, H₁ (⟨1, right_mem_Icc.2 zero_le_one⟩, x) = x) ∧
      (∀ (t : Icc (0 : ℝ) 1) (g : Γ₁) (x : X₁), H₁ (t, g.1 x) = g.1 (H₁ (t, x))) ∧
      (∀ y : X₂, H₂ (⟨0, left_mem_Icc.2 zero_le_one⟩, y) = F (G y)) ∧
      (∀ y : X₂, H₂ (⟨1, right_mem_Icc.2 zero_le_one⟩, y) = y) ∧
      (∀ (t : Icc (0 : ℝ) 1) (g : Γ₂) (y : X₂), H₂ (t, g.1 y) = g.1 (H₂ (t, y))) := by
  obtain ⟨F, hF_cont, hF_eq⟩ := exists_equivariant_continuous_map hprop₁ hco₁ φ.toMonoidHom
  obtain ⟨G, hG_cont, hG_eq⟩ := exists_equivariant_continuous_map hprop₂ hco₂ φ.symm.toMonoidHom
  let H₁ : Icc (0 : ℝ) 1 × X₁ → X₁ := fun p ↦ TauCeti.catZeroGeodesic (G (F p.2)) p.2 p.1.1
  let H₂ : Icc (0 : ℝ) 1 × X₂ → X₂ := fun p ↦ TauCeti.catZeroGeodesic (F (G p.2)) p.2 p.1.1
  have hH₁_cont : Continuous H₁ := TauCeti.continuous_catZeroGeodesic.comp
    ((hG_cont.comp (hF_cont.comp continuous_snd)).prodMk
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)))
  have hH₂_cont : Continuous H₂ := TauCeti.continuous_catZeroGeodesic.comp
    ((hF_cont.comp (hG_cont.comp continuous_snd)).prodMk
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)))
  refine ⟨F, G, H₁, H₂, hF_cont, hG_cont, hH₁_cont, hH₂_cont, hF_eq, hG_eq,
    fun x ↦ TauCeti.catZeroGeodesic_zero _ _, fun x ↦ TauCeti.catZeroGeodesic_one _ _,
    fun t g x ↦ ?_,
    fun y ↦ TauCeti.catZeroGeodesic_zero _ _, fun y ↦ TauCeti.catZeroGeodesic_one _ _,
    fun t g y ↦ ?_⟩
  · change TauCeti.catZeroGeodesic (G (F (g.1 x))) (g.1 x) t.1 =
      g.1 (TauCeti.catZeroGeodesic (G (F x)) x t.1)
    rw [hF_eq g x]
    change TauCeti.catZeroGeodesic (G ((φ g).1 (F x))) (g.1 x) t.1 = _
    rw [hG_eq (φ g) (F x)]
    change TauCeti.catZeroGeodesic ((φ.symm (φ g)).1 (G (F x))) (g.1 x) t.1 = _
    rw [φ.symm_apply_apply]
    exact (catZeroGeodesic_isometryEquiv g.1 (G (F x)) x t.1).symm
  · change TauCeti.catZeroGeodesic (F (G (g.1 y))) (g.1 y) t.1 =
      g.1 (TauCeti.catZeroGeodesic (F (G y)) y t.1)
    rw [hG_eq g y]
    change TauCeti.catZeroGeodesic (F ((φ.symm g).1 (G y))) (g.1 y) t.1 = _
    rw [hF_eq (φ.symm g) (G y)]
    change TauCeti.catZeroGeodesic ((φ (φ.symm g)).1 (F (G y))) (g.1 y) t.1 = _
    rw [φ.apply_symm_apply]
    exact (catZeroGeodesic_isometryEquiv g.1 (F (G y)) y t.1).symm

end EquivariantHomotopy

/-! ### 3. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on $\mathbb{R}$: unit translation $x \mapsto x + 1$ is hyperbolic with
translation length $1$, minimal set `Set.univ`, and axis `id`. -/
theorem witness_addOne_real :
    let g : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight 1
    IsHyperbolic g ∧ translationLength g = 1 ∧ minSet g = univ ∧ IsAxis g id := by
  let g : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight 1
  have hdist (x : ℝ) : dist x (g x) = 1 := by simp [g]
  have hτ : translationLength g = 1 :=
    le_antisymm ((translationLength_le_dist g 0).trans_eq (hdist 0))
      (le_translationLength fun x ↦ (hdist x).ge)
  have hmin : minSet g = univ := by
    ext x; simp [mem_minSet_iff, hdist, hτ]
  have hhyp : IsHyperbolic g := isHyperbolic_iff.2
    ⟨isSemisimple_iff.2 ⟨0, by rw [hmin]; trivial⟩, by rw [hτ]; norm_num⟩
  have haxis : IsAxis g id := isAxis_iff.2
    ⟨isIsometricLine_iff.2 fun s t ↦ by simp [Real.dist_eq], fun t ↦ by simp [g, hτ]⟩
  exact ⟨hhyp, hτ, hmin, haxis⟩

/-- Negative witness on $\mathbb{R}$: reflection $x \mapsto -x$ is elliptic (not hyperbolic) with
translation length $0$ and minimal set $\{0\}$. -/
theorem witness_neg_real :
    let r : ℝ ≃ᵢ ℝ := IsometryEquiv.neg ℝ
    IsElliptic r ∧ ¬ IsHyperbolic r ∧ translationLength r = 0 ∧ minSet r = {0} := by
  let r : ℝ ≃ᵢ ℝ := IsometryEquiv.neg ℝ
  have hell : IsElliptic r := isElliptic_iff.2 ⟨0, by simp [r]⟩
  have hτ : translationLength r = 0 := hell.translationLength_eq_zero
  have hnhyp : ¬ IsHyperbolic r := fun h ↦ by linarith [(isHyperbolic_iff.1 h).2]
  have hmin : minSet r = {0} := by
    ext x; simp only [mem_minSet_iff, hτ, mem_singleton_iff, dist_eq_zero]
    constructor
    · intro hx; change x = -x at hx; linarith
    · rintro rfl; simp [r]
  exact ⟨hell, hnhyp, hτ, hmin⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the $\mathbb{Z}^2$-translation lattice acts
metrically properly and cocompactly with common minimal set `Set.univ`. -/
theorem witness_intLattice_euclidean2 :
    let φ : Multiplicative (Fin 2 → ℤ) →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun z ↦ IsometryEquiv.addRight
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (Multiplicative.toAdd z i : ℝ)))
        map_one' := by ext u i; simp
        map_mul' := fun z₁ z₂ ↦ by ext u i; simp; ring }
    IsMetricProperAction φ.range ∧ IsCocompactAction φ.range ∧ commonMinSet φ.range = univ := by
  let φ : Multiplicative (Fin 2 → ℤ) →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun z ↦ IsometryEquiv.addRight
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ (Multiplicative.toAdd z i : ℝ)))
      map_one' := by ext u i; simp
      map_mul' := fun z₁ z₂ ↦ by ext u i; simp; ring }
  have hprop : IsMetricProperAction φ.range := isMetricProperAction_iff.2 fun x r ↦ by
    have hsub : {g | g ∈ φ.range ∧ dist x (g x) ≤ r} ⊆
        φ '' {z : Multiplicative (Fin 2 → ℤ) |
          ∀ i : Fin 2, |(Multiplicative.toAdd z i : ℝ)| ≤ r} := by
      rintro g ⟨⟨z, rfl⟩, hd⟩
      refine ⟨z, fun i ↦ ?_, rfl⟩
      have h1 : |(Multiplicative.toAdd z i : ℝ)| ≤ dist x (φ z x) := by
        have hsq : (Multiplicative.toAdd z i : ℝ) ^ 2 ≤ dist x (φ z x) ^ 2 := by
          rw [PiLp.dist_sq_eq_of_L2]
          refine (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq' ?_
          simp [φ, sq_abs]
        nlinarith [abs_nonneg (Multiplicative.toAdd z i : ℝ),
          sq_abs (Multiplicative.toAdd z i : ℝ), dist_nonneg (x := x) (y := φ z x)]
      exact h1.trans hd
    have hfin_box : ({z : Multiplicative (Fin 2 → ℤ) |
        ∀ i : Fin 2, |(Multiplicative.toAdd z i : ℝ)| ≤ r}).Finite := by
      let B : Set ℤ := Set.Icc (-⌈max 0 r⌉) ⌈max 0 r⌉
      have hB : B.Finite := Set.finite_Icc _ _
      have hpi : (Set.univ.pi fun _ : Fin 2 ↦ B).Finite := Set.Finite.pi fun _ ↦ hB
      exact (hpi.preimage Multiplicative.toAdd.injective.injOn).subset fun z hz i _ ↦ by
        have hi := abs_le.1 ((hz i).trans (le_max_right 0 r))
        have hceil := Int.le_ceil (max 0 r)
        constructor
        · exact_mod_cast (show (-(⌈max 0 r⌉ : ℝ)) ≤ (Multiplicative.toAdd z i : ℝ) by linarith)
        · exact_mod_cast (show (Multiplicative.toAdd z i : ℝ) ≤ (⌈max 0 r⌉ : ℝ) by linarith)
    exact (hfin_box.image φ).subset hsub
  have hco : IsCocompactAction φ.range := isCocompactAction_iff.2 ⟨2, by norm_num, fun x y ↦ by
    let z : Fin 2 → ℤ := fun i ↦ ⌊y.ofLp i - x.ofLp i⌋
    refine ⟨φ (Multiplicative.ofAdd z), ⟨Multiplicative.ofAdd z, rfl⟩, ?_⟩
    have hsq : dist (φ (Multiplicative.ofAdd z) x) y ^ 2 ≤ 2 ^ 2 := by
      rw [PiLp.dist_sq_eq_of_L2]
      have hterm (i : Fin 2) :
          dist ((φ (Multiplicative.ofAdd z) x).ofLp i) (y.ofLp i) ^ 2 ≤ 1 := by
        have h1 : (z i : ℝ) ≤ y.ofLp i - x.ofLp i := Int.floor_le _
        have h2 : y.ofLp i - x.ofLp i < (z i : ℝ) + 1 := Int.lt_floor_add_one _
        change |(x.ofLp i + (z i : ℝ)) - y.ofLp i| ^ 2 ≤ 1
        rw [sq_abs]; nlinarith
      calc ∑ i : Fin 2, dist ((φ (Multiplicative.ofAdd z) x).ofLp i) (y.ofLp i) ^ 2
          ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 := by norm_num
        _ ≤ 2 ^ 2 := by norm_num
    nlinarith [dist_nonneg (x := φ (Multiplicative.ofAdd z) x) (y := y)]⟩
  have hmin : commonMinSet φ.range = univ := by
    ext x; simp only [mem_commonMinSet_iff, mem_univ, iff_true]
    rintro _ ⟨z, rfl⟩
    rw [mem_minSet_iff]
    have hconst (u : EuclideanSpace ℝ (Fin 2)) :
        dist u (φ z u) = ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i ↦ (Multiplicative.toAdd z i : ℝ))‖ := by
      change dist u (u + (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i ↦ (Multiplicative.toAdd z i : ℝ))) = _
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    exact le_antisymm ((hconst x).le.trans (le_translationLength fun u ↦ (hconst u).ge))
      (translationLength_le_dist _ x)
  exact ⟨hprop, hco, hmin⟩

end Witnesses

end Metric
