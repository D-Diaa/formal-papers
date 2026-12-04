module

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex

/-!
# Distance Spectral Radius, Transmission Regularity, and Property `*`

This module develops, under standard Lean axioms, the real distance spectral radius
`PaperLib.SimpleGraph.distanceSpectralRadius` of finite simple graphs, `t`-transmission-regular
and transmission-regular graphs (`PaperLib.SimpleGraph.IsTransmissionRegularOfDegree`,
`PaperLib.SimpleGraph.IsConstantTransmission`), the exact spectral-radius evaluation on
transmission-regular graphs, the Senbagamalar–Baskar Babujee–Gutman non-dominating-edge condition
`PaperLib.SimpleGraph.HasPropertyStar` (Property `*`), exact complement distances, connectivity,
diameter, vertex transmissions, distance spectral radius, and Wiener index under Property `*`, and
the Gutman–Lu–Boutiche diameter and degree-sum sufficient criteria together with
hypothesis-sharpness examples on `⊥`, `cycleGraph 5`, and `cycleGraph 4`.

## Main definitions

* `PaperLib.SimpleGraph.distanceSpectralRadius`: the real spectral radius of `G.distanceMatrix ℝ`.
* `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree`: predicate that every vertex has
  transmission `t`.
* `PaperLib.SimpleGraph.IsConstantTransmission`: predicate that `G` is `t`-transmission-regular
  for some `t : ℕ`.
* `PaperLib.SimpleGraph.HasPropertyStar`: Property `*`, requiring every adjacent pair `u`, `v` to
  admit a vertex `w` adjacent to neither `u` nor `v`.

## Main results

* **Distance matrix and distance spectral radius**:
  `PaperLib.SimpleGraph.distanceMatrix_bot`,
  `PaperLib.SimpleGraph.distanceMatrix_mulVec_apply`,
  `PaperLib.SimpleGraph.distanceMatrix_mulVec_one_apply`,
  `PaperLib.SimpleGraph.distanceSpectralRadius_def`,
  `PaperLib.SimpleGraph.distanceSpectralRadius_nonneg`,
  `PaperLib.SimpleGraph.distanceSpectralRadius_isEmpty`,
  `PaperLib.SimpleGraph.distanceSpectralRadius_bot`,
  `PaperLib.SimpleGraph.distanceSpectralRadius_subsingleton`,
  `PaperLib.SimpleGraph.distanceSpectralRadius_eq_maxEigenvalue`,
  `PaperLib.SimpleGraph.maxEigenvalue_distanceMatrix_nonneg`,
  `PaperLib.SimpleGraph.Iso.distanceSpectralRadius_eq`.
* **Transmission-regular graphs**:
  `PaperLib.SimpleGraph.isTransmissionRegularOfDegree_def`,
  `PaperLib.SimpleGraph.isTransmissionRegularOfDegree_iff`,
  `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree.transmission_eq`,
  `PaperLib.SimpleGraph.Iso.isTransmissionRegularOfDegree_iff`,
  `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree.two_mul_wienerIndex`,
  `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree.wienerIndex_eq`,
  `PaperLib.SimpleGraph.isTransmissionRegularOfDegree_bot`,
  `PaperLib.SimpleGraph.isTransmissionRegularOfDegree_top`,
  `PaperLib.SimpleGraph.isConstantTransmission_def`,
  `PaperLib.SimpleGraph.isConstantTransmission_iff`,
  `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree.isConstantTransmission`,
  `PaperLib.SimpleGraph.Iso.isConstantTransmission_iff`,
  `PaperLib.SimpleGraph.isConstantTransmission_bot`,
  `PaperLib.SimpleGraph.isConstantTransmission_top`,
  `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree.distanceMatrix_mulVec_one`,
  `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree.distanceSpectralRadius_eq`,
  `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree.maxEigenvalue_distanceMatrix_eq`,
  `PaperLib.SimpleGraph.distanceSpectralRadius_top`.
* **Property `*` and complement geometry**:
  `PaperLib.SimpleGraph.hasPropertyStar_def`,
  `PaperLib.SimpleGraph.hasPropertyStar_iff`,
  `PaperLib.SimpleGraph.hasPropertyStar_bot`,
  `PaperLib.SimpleGraph.Iso.hasPropertyStar_iff`,
  `PaperLib.SimpleGraph.HasPropertyStar.exists_adj_compl_of_adj`,
  `PaperLib.SimpleGraph.HasPropertyStar.edist_compl_of_adj`,
  `PaperLib.SimpleGraph.HasPropertyStar.dist_compl_of_adj`,
  `PaperLib.SimpleGraph.HasPropertyStar.edist_compl_of_ne_of_not_adj`,
  `PaperLib.SimpleGraph.HasPropertyStar.dist_compl_of_ne_of_not_adj`,
  `PaperLib.SimpleGraph.HasPropertyStar.edist_compl`,
  `PaperLib.SimpleGraph.HasPropertyStar.dist_compl`,
  `PaperLib.SimpleGraph.HasPropertyStar.connected_compl`,
  `PaperLib.SimpleGraph.HasPropertyStar.ediam_compl_eq_two`,
  `PaperLib.SimpleGraph.HasPropertyStar.diam_compl_eq_two`,
  `PaperLib.SimpleGraph.hasPropertyStar_bot_fin_four_and_diam_compl`,
  `PaperLib.SimpleGraph.HasPropertyStar.transmission_compl`,
  `PaperLib.SimpleGraph.HasPropertyStar.isTransmissionRegularOfDegree_compl`,
  `PaperLib.SimpleGraph.HasPropertyStar.isConstantTransmission_compl`,
  `PaperLib.SimpleGraph.HasPropertyStar.distanceSpectralRadius_compl_eq_natCast`,
  `PaperLib.SimpleGraph.HasPropertyStar.distanceSpectralRadius_compl_eq`,
  `PaperLib.SimpleGraph.HasPropertyStar.wienerIndex_compl`.
* **Sufficient criteria and sharpness examples**:
  `PaperLib.SimpleGraph.Connected.hasPropertyStar_of_four_le_ediam`,
  `PaperLib.SimpleGraph.Connected.hasPropertyStar_of_four_le_diam`,
  `PaperLib.SimpleGraph.hasPropertyStar_of_add_degree_lt_card`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.hasPropertyStar_of_two_mul_lt_card`,
  `PaperLib.SimpleGraph.hasPropertyStar_cycleGraph_five_and_diam`,
  `PaperLib.SimpleGraph.not_hasPropertyStar_cycleGraph_four`.

## References

* M. Aouchiche and P. Hansen, *Distance spectra of graphs: A survey*, Linear Algebra and its
  Applications (2014), doi:10.1016/j.laa.2014.06.010.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, New York, 2011,
  doi:10.1007/978-1-4614-1939-6.
* H. Lin, Y. Hong, J. Wang, and J. Shu, *On the distance spectrum of graphs*, Linear Algebra and
  its Applications (2013), doi:10.1016/j.laa.2013.04.019.
* D. Stevanović and G. Indulal, *The distance spectrum and energy of the compositions of regular
  graphs*, Applied Mathematics Letters (2009), doi:10.1016/j.aml.2008.11.007.
-/

public section

open scoped Finset Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Distance Spectral Radius and Transmission-Regular Graphs -/

section DistanceSpectralRadius

variable {V W : Type*}

/-- The all-pairs distance matrix of the edgeless graph `⊥` is `0`. -/
@[simp] theorem distanceMatrix_bot (R : Type*) [AddMonoidWithOne R] :
    (⊥ : SimpleGraph V).distanceMatrix R = 0 := by ext u v; simp

/-- Coordinate action of `G.distanceMatrix R` on a vector `x : V → R`. -/
theorem distanceMatrix_mulVec_apply [Fintype V] {R : Type*} [NonAssocSemiring R]
    (G : SimpleGraph V) (x : V → R) (u : V) :
    (G.distanceMatrix R *ᵥ x) u = ∑ v : V, (G.dist u v : R) * x v := by
  simp [Matrix.mulVec, dotProduct]

/-- Applying `G.distanceMatrix ℝ` to the all-ones vector recovers vertex transmissions. -/
theorem distanceMatrix_mulVec_one_apply [Fintype V] (G : SimpleGraph V) (u : V) :
    (G.distanceMatrix ℝ *ᵥ fun _ ↦ (1 : ℝ)) u = (G.transmission u : ℝ) := by
  rw [distanceMatrix_mulVec_apply, transmission_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_one _

/-- The *distance spectral radius* `ρ(G)` of a finite simple graph `G`, defined as the real
spectral radius of its real all-pairs distance matrix `G.distanceMatrix ℝ` (`0` when `V` is
empty). -/
noncomputable def distanceSpectralRadius [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).realSpectralRadius

/-- Definitional unfolding of `PaperLib.SimpleGraph.distanceSpectralRadius`. -/
theorem distanceSpectralRadius_def [Fintype V] (G : SimpleGraph V) :
    distanceSpectralRadius G = (G.distanceMatrix ℝ).realSpectralRadius := by rfl

/-- Nonnegativity of `PaperLib.SimpleGraph.distanceSpectralRadius`. -/
theorem distanceSpectralRadius_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ distanceSpectralRadius G :=
  (G.distanceMatrix ℝ).realSpectralRadius_nonneg

/-- On an empty vertex type, the distance spectral radius is `0`. -/
@[simp] theorem distanceSpectralRadius_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    distanceSpectralRadius G = 0 :=
  (G.distanceMatrix ℝ).realSpectralRadius_isEmpty

/-- The edgeless graph `⊥` on any finite vertex type has distance spectral radius `0`. -/
@[simp] theorem distanceSpectralRadius_bot [Fintype V] :
    distanceSpectralRadius (⊥ : SimpleGraph V) = 0 := by
  rw [distanceSpectralRadius_def, distanceMatrix_bot, Matrix.realSpectralRadius_zero]

/-- On any subsingleton vertex type, the distance spectral radius is `0`. -/
theorem distanceSpectralRadius_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    distanceSpectralRadius G = 0 := by
  have hzero : G.distanceMatrix ℝ = 0 := by
    ext u v; rw [Subsingleton.elim v u, distanceMatrix_self, Matrix.zero_apply]
  rw [distanceSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, `distanceSpectralRadius G` equals the largest real eigenvalue
`maxEigenvalue` of `G.distanceMatrix ℝ`. -/
theorem distanceSpectralRadius_eq_maxEigenvalue [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    distanceSpectralRadius G = (G.isSymm_distanceMatrix ℝ).maxEigenvalue := by
  rw [distanceSpectralRadius_def]
  exact (G.isSymm_distanceMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    G.distanceMatrix_nonneg

/-- On a nonempty finite vertex type, the largest real eigenvalue of `G.distanceMatrix ℝ` is
nonnegative. -/
theorem maxEigenvalue_distanceMatrix_nonneg [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 ≤ (G.isSymm_distanceMatrix ℝ).maxEigenvalue :=
  (distanceSpectralRadius_eq_maxEigenvalue G) ▸ distanceSpectralRadius_nonneg G

private lemma iso_distanceSpectralRadius_le [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    distanceSpectralRadius G ≤ distanceSpectralRadius H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [distanceSpectralRadius_isEmpty, distanceSpectralRadius_isEmpty]
  · have : Nonempty W := hV.map e
    obtain ⟨v, hv1, heig⟩ :=
      (G.isSymm_distanceMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    rw [← distanceSpectralRadius_eq_maxEigenvalue G] at heig
    let w : W → ℝ := fun a ↦ v (e.toEquiv.symm a)
    have hw1 : w ⬝ᵥ w = 1 := by
      simpa only [dotProduct, w] using
        (Fintype.sum_equiv e.toEquiv.symm (fun a ↦ v (e.toEquiv.symm a) * v (e.toEquiv.symm a))
          (fun i ↦ v i * v i) fun _ ↦ rfl).trans hv1
    have hDw_vec : ∀ a : W,
        (H.distanceMatrix ℝ *ᵥ w) a =
          (G.distanceMatrix ℝ *ᵥ v) (e.toEquiv.symm a) := fun a ↦ by
      rw [← e.reindex_distanceMatrix ℝ, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w]
      rfl
    have hDw : w ⬝ᵥ (H.distanceMatrix ℝ *ᵥ w) = v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, hDw_vec, w]
      exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    have hG_ray : v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = distanceSpectralRadius G := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hH_ray : w ⬝ᵥ (H.distanceMatrix ℝ *ᵥ w) ≤ distanceSpectralRadius H * (w ⬝ᵥ w) := by
      rw [distanceSpectralRadius_eq_maxEigenvalue H]
      exact (H.isSymm_distanceMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul w
    rw [hDw, hG_ray, hw1, mul_one] at hH_ray
    exact hH_ray

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.distanceSpectralRadius`. -/
theorem Iso.distanceSpectralRadius_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    distanceSpectralRadius G = distanceSpectralRadius H :=
  le_antisymm (iso_distanceSpectralRadius_le e) (iso_distanceSpectralRadius_le e.symm)

end DistanceSpectralRadius

section TransmissionRegular

variable {V W : Type*}

/-- A finite simple graph `G` is `t`-*transmission-regular* if every vertex has transmission `t`. -/
@[expose] def IsTransmissionRegularOfDegree [Fintype V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ v : V, G.transmission v = t

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree`. -/
theorem isTransmissionRegularOfDegree_def [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    IsTransmissionRegularOfDegree G t = ∀ v : V, G.transmission v = t := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree` via vertex
transmissions. -/
@[grind =]
theorem isTransmissionRegularOfDegree_iff [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    IsTransmissionRegularOfDegree G t ↔ ∀ v : V, G.transmission v = t := Iff.rfl

/-- Every vertex in a `t`-transmission-regular graph has transmission `t`. -/
theorem IsTransmissionRegularOfDegree.transmission_eq [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (h : IsTransmissionRegularOfDegree G t) (v : V) : G.transmission v = t := h v

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsTransmissionRegularOfDegree`. -/
theorem Iso.isTransmissionRegularOfDegree_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    IsTransmissionRegularOfDegree G t ↔ IsTransmissionRegularOfDegree H t := by
  simp only [PaperLib.SimpleGraph.isTransmissionRegularOfDegree_iff]
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have he := e.transmission_eq (e.symm w); rw [e.apply_symm_apply] at he; rw [he, h]
  · rw [← e.transmission_eq v, h]

/-- Twice the Wiener index of a `t`-transmission-regular graph equals `|V| * t`. -/
theorem IsTransmissionRegularOfDegree.two_mul_wienerIndex [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (h : IsTransmissionRegularOfDegree G t) : 2 * G.wienerIndex = Fintype.card V * t := by
  rw [G.two_mul_wienerIndex]; simp [h.transmission_eq]

/-- The Wiener index of a `t`-transmission-regular graph equals `|V| * t / 2`. -/
theorem IsTransmissionRegularOfDegree.wienerIndex_eq [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (h : IsTransmissionRegularOfDegree G t) : G.wienerIndex = Fintype.card V * t / 2 := by
  rw [wienerIndex_def]; simp [h.transmission_eq]

/-- The edgeless graph `⊥` on any finite vertex type is `0`-transmission-regular. -/
theorem isTransmissionRegularOfDegree_bot [Fintype V] :
    IsTransmissionRegularOfDegree (⊥ : SimpleGraph V) 0 := transmission_bot

/-- The complete graph `⊤` on any finite vertex type is `(|V| - 1)`-transmission-regular. -/
theorem isTransmissionRegularOfDegree_top [Fintype V] :
    IsTransmissionRegularOfDegree (⊤ : SimpleGraph V) (Fintype.card V - 1) := transmission_top

/-- A finite simple graph `G` is *transmission-regular* if it is `t`-transmission-regular for some
`t : ℕ`. -/
@[expose] def IsConstantTransmission [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ t : ℕ, IsTransmissionRegularOfDegree G t

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsConstantTransmission`. -/
theorem isConstantTransmission_def [Fintype V] (G : SimpleGraph V) :
    IsConstantTransmission G = ∃ t : ℕ, IsTransmissionRegularOfDegree G t := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsConstantTransmission`. -/
@[grind =]
theorem isConstantTransmission_iff [Fintype V] (G : SimpleGraph V) :
    IsConstantTransmission G ↔ ∃ t : ℕ, IsTransmissionRegularOfDegree G t := Iff.rfl

/-- Every `t`-transmission-regular graph is transmission-regular. -/
theorem IsTransmissionRegularOfDegree.isConstantTransmission [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (h : IsTransmissionRegularOfDegree G t) : IsConstantTransmission G := ⟨t, h⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsConstantTransmission`. -/
theorem Iso.isConstantTransmission_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsConstantTransmission G ↔ IsConstantTransmission H :=
  exists_congr fun t ↦ Iso.isTransmissionRegularOfDegree_iff e t

/-- The edgeless graph `⊥` on any finite vertex type is transmission-regular. -/
theorem isConstantTransmission_bot [Fintype V] :
    IsConstantTransmission (⊥ : SimpleGraph V) :=
  IsTransmissionRegularOfDegree.isConstantTransmission isTransmissionRegularOfDegree_bot

/-- The complete graph `⊤` on any finite vertex type is transmission-regular. -/
theorem isConstantTransmission_top [Fintype V] :
    IsConstantTransmission (⊤ : SimpleGraph V) :=
  IsTransmissionRegularOfDegree.isConstantTransmission isTransmissionRegularOfDegree_top

/-- For any `t`-transmission-regular finite simple graph `G`, the all-ones vector is an
eigenvector of `G.distanceMatrix ℝ` with eigenvalue `t`. -/
theorem IsTransmissionRegularOfDegree.distanceMatrix_mulVec_one [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (h : IsTransmissionRegularOfDegree G t) :
    (G.distanceMatrix ℝ) *ᵥ (fun _ ↦ (1 : ℝ)) = (t : ℝ) • (fun _ ↦ (1 : ℝ)) := by
  ext u
  rw [distanceMatrix_mulVec_one_apply, h.transmission_eq, Pi.smul_apply, smul_eq_mul, mul_one]

/-- On a nonempty finite vertex type, a `t`-transmission-regular graph has distance spectral
radius `t`. -/
theorem IsTransmissionRegularOfDegree.distanceSpectralRadius_eq [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} (h : IsTransmissionRegularOfDegree G t) :
    distanceSpectralRadius G = t := by
  rw [distanceSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distanceMatrix_nonneg
    (fun _ ↦ zero_lt_one) h.distanceMatrix_mulVec_one

/-- On a nonempty finite vertex type, the largest real eigenvalue of `G.distanceMatrix ℝ` for a
`t`-transmission-regular graph `G` equals `t`. -/
theorem IsTransmissionRegularOfDegree.maxEigenvalue_distanceMatrix_eq [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} (h : IsTransmissionRegularOfDegree G t) :
    (G.isSymm_distanceMatrix ℝ).maxEigenvalue = t := by
  rw [← distanceSpectralRadius_eq_maxEigenvalue G, h.distanceSpectralRadius_eq]

/-- On a nonempty finite vertex type, the complete graph `⊤` has distance spectral radius
`|V| - 1`. -/
theorem distanceSpectralRadius_top [Fintype V] [Nonempty V] :
    distanceSpectralRadius (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) - 1 := by
  rw [IsTransmissionRegularOfDegree.distanceSpectralRadius_eq isTransmissionRegularOfDegree_top,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end TransmissionRegular

/-! ### 2. Property `*` and Complement Distance Geometry -/

section PropertyStar

variable {V W : Type*}

/-- A simple graph `G` satisfies *Property `*`* (Senbagamalar–Baskar Babujee–Gutman, 2014) if
every pair of adjacent vertices `u` and `v` admits a vertex `w` adjacent in `G` to neither `u` nor
`v`. -/
@[expose] def HasPropertyStar (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∃ w : V, ¬ G.Adj w u ∧ ¬ G.Adj w v

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasPropertyStar`. -/
theorem hasPropertyStar_def (G : SimpleGraph V) :
    HasPropertyStar G = ∀ ⦃u v : V⦄, G.Adj u v → ∃ w : V, ¬ G.Adj w u ∧ ¬ G.Adj w v := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasPropertyStar`. -/
@[grind =]
theorem hasPropertyStar_iff (G : SimpleGraph V) :
    HasPropertyStar G ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ w : V, ¬ G.Adj w u ∧ ¬ G.Adj w v := Iff.rfl

/-- The edgeless graph `⊥` on any vertex type satisfies Property `*`. -/
theorem hasPropertyStar_bot : HasPropertyStar (⊥ : SimpleGraph V) :=
  fun _ _ h ↦ h.elim

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.HasPropertyStar`. -/
theorem Iso.hasPropertyStar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasPropertyStar G ↔ HasPropertyStar H := by
  simp only [PaperLib.SimpleGraph.hasPropertyStar_iff]
  refine ⟨fun h u' v' huv' ↦ ?_, fun h u v huv ↦ ?_⟩
  · have huv : G.Adj (e.symm u') (e.symm v') := e.symm.map_adj_iff.mpr huv'
    obtain ⟨w, hwu, hwv⟩ := h huv
    refine ⟨e w, fun hadj ↦ hwu (by simpa using e.symm.map_adj_iff.mpr hadj),
      fun hadj ↦ hwv (by simpa using e.symm.map_adj_iff.mpr hadj)⟩
  · obtain ⟨w', hw'u, hw'v⟩ := h (e.map_adj_iff.mpr huv)
    exact ⟨e.symm w', fun hadj ↦ hw'u (by simpa using e.map_adj_iff.mpr hadj),
      fun hadj ↦ hw'v (by simpa using e.map_adj_iff.mpr hadj)⟩

/-- Under Property `*`, every adjacent pair `u`, `v` in `G` has a common neighbor `w` in the
complement graph `Gᶜ`. -/
theorem HasPropertyStar.exists_adj_compl_of_adj {G : SimpleGraph V} (hG : HasPropertyStar G)
    {u v : V} (hadj : G.Adj u v) :
    ∃ w : V, Gᶜ.Adj u w ∧ Gᶜ.Adj w v := by
  obtain ⟨w, hwu, hwv⟩ := hG hadj
  have huw : u ≠ w := fun h ↦ hwv (h ▸ hadj)
  have hvw : w ≠ v := fun h ↦ hwu (h ▸ hadj.symm)
  exact ⟨w, (G.compl_adj u w).mpr ⟨huw, fun h ↦ hwu h.symm⟩, (G.compl_adj w v).mpr ⟨hvw, hwv⟩⟩

/-- Under Property `*`, adjacent vertices in `G` lie at extended distance `2` in `Gᶜ`. -/
theorem HasPropertyStar.edist_compl_of_adj {G : SimpleGraph V} (hG : HasPropertyStar G)
    {u v : V} (hadj : G.Adj u v) :
    Gᶜ.edist u v = 2 := by
  obtain ⟨w, huw, hwv⟩ := hG.exists_adj_compl_of_adj hadj
  exact edist_eq_two_iff.mpr
    ⟨hadj.ne, fun hc ↦ ((G.compl_adj u v).mp hc).2 hadj, ⟨w, ⟨huw, hwv.symm⟩⟩⟩

/-- Under Property `*`, adjacent vertices in `G` lie at shortest-path distance `2` in `Gᶜ`. -/
theorem HasPropertyStar.dist_compl_of_adj {G : SimpleGraph V} (hG : HasPropertyStar G)
    {u v : V} (hadj : G.Adj u v) : Gᶜ.dist u v = 2 := by
  rw [SimpleGraph.dist, hG.edist_compl_of_adj hadj]; rfl

/-- Distinct non-adjacent vertices in `G` lie at extended distance `1` in `Gᶜ`. -/
theorem HasPropertyStar.edist_compl_of_ne_of_not_adj {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : Gᶜ.edist u v = 1 :=
  edist_eq_one_iff_adj.mpr ((G.compl_adj u v).mpr ⟨hne, hnadj⟩)

/-- Distinct non-adjacent vertices in `G` lie at shortest-path distance `1` in `Gᶜ`. -/
theorem HasPropertyStar.dist_compl_of_ne_of_not_adj {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : Gᶜ.dist u v = 1 :=
  dist_eq_one_iff_adj.mpr ((G.compl_adj u v).mpr ⟨hne, hnadj⟩)

/-- Closed-form extended distance in the complement graph `Gᶜ` when `G` satisfies Property `*`. -/
theorem HasPropertyStar.edist_compl [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasPropertyStar G) (u v : V) :
    Gᶜ.edist u v = if u = v then 0 else if G.Adj u v then 2 else 1 := by
  split_ifs with huv hadj
  · exact huv ▸ edist_self
  · exact hG.edist_compl_of_adj hadj
  · exact HasPropertyStar.edist_compl_of_ne_of_not_adj huv hadj

/-- Closed-form shortest-path distance in the complement graph `Gᶜ` when `G` satisfies
Property `*`. -/
theorem HasPropertyStar.dist_compl [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasPropertyStar G) (u v : V) :
    Gᶜ.dist u v = if u = v then 0 else if G.Adj u v then 2 else 1 := by
  split_ifs with huv hadj
  · exact huv ▸ dist_self
  · exact hG.dist_compl_of_adj hadj
  · exact HasPropertyStar.dist_compl_of_ne_of_not_adj huv hadj

/-- On a nonempty vertex type, the complement `Gᶜ` of any graph `G` satisfying Property `*` is
connected. -/
theorem HasPropertyStar.connected_compl [Nonempty V] {G : SimpleGraph V}
    (hG : HasPropertyStar G) :
    Gᶜ.Connected := by
  refine (connected_iff Gᶜ).mpr ⟨fun u v ↦ ?_, ‹Nonempty V›⟩
  rcases eq_or_ne u v with rfl | hne
  · exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · exact reachable_of_edist_ne_top
        (by rw [hG.edist_compl_of_adj hadj]; exact ENat.natCast_ne_top 2)
    · exact ((G.compl_adj u v).mpr ⟨hne, hadj⟩).reachable

/-- If `G` satisfies Property `*` and has at least one edge, then `Gᶜ` has extended diameter `2`.
-/
theorem HasPropertyStar.ediam_compl_eq_two {G : SimpleGraph V} (hG : HasPropertyStar G)
    (he : G.edgeSet.Nonempty) :
    Gᶜ.ediam = 2 := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rcases eq_or_ne u v with rfl | hne
    · simp
    · by_cases hadj : G.Adj u v
      · rw [hG.edist_compl_of_adj hadj]
      · rw [HasPropertyStar.edist_compl_of_ne_of_not_adj hne hadj]
        decide
  · obtain ⟨e, he_mem⟩ := he
    induction e using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeSet.mp he_mem
      exact (hG.edist_compl_of_adj hadj₀) ▸ Gᶜ.edist_le_ediam

/-- If `G` satisfies Property `*` and has at least one edge, then `Gᶜ` has `ℕ`-valued diameter `2`.
-/
theorem HasPropertyStar.diam_compl_eq_two {G : SimpleGraph V} (hG : HasPropertyStar G)
    (he : G.edgeSet.Nonempty) :
    Gᶜ.diam = 2 := by
  rw [diam, hG.ediam_compl_eq_two he]
  rfl

/-- Sharpness of `G.edgeSet.Nonempty` in `PaperLib.SimpleGraph.HasPropertyStar.diam_compl_eq_two`:
the edgeless graph `⊥ : SimpleGraph (Fin 4)` satisfies Property `*`, whereas its complement `⊤` has
diameter `1`. -/
theorem hasPropertyStar_bot_fin_four_and_diam_compl :
    HasPropertyStar (⊥ : SimpleGraph (Fin 4)) ∧ (⊥ : SimpleGraph (Fin 4))ᶜ.diam = 1 :=
  ⟨hasPropertyStar_bot, by rw [compl_bot, diam_top]⟩

/-- Under Property `*` on a finite vertex type, every vertex `u` has complement transmission
`Gᶜ.transmission u = |V| - 1 + G.degree u`. -/
theorem HasPropertyStar.transmission_compl [Fintype V] {G : SimpleGraph V}
    (hG : HasPropertyStar G) (u : V) [Fintype (G.neighborSet u)] :
    Gᶜ.transmission u = Fintype.card V - 1 + G.degree u := by
  classical
  have hpt : ∀ v : V,
      Gᶜ.dist u v =
        (if v ∈ Finset.univ.erase u then 1 else 0) +
          (if v ∈ G.neighborFinset u then 1 else 0) := fun v ↦ by
    rcases eq_or_ne u v with rfl | hne
    · simp
    · by_cases hadj : G.Adj u v
      · have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
        simp [hne.symm, hmem, hG.dist_compl_of_adj hadj]
      · have hnmem : v ∉ G.neighborFinset u := (G.mem_neighborFinset u v).not.mpr hadj
        simp [hne.symm, hnmem, HasPropertyStar.dist_compl_of_ne_of_not_adj hne hadj]
  rw [transmission_def, Finset.sum_congr rfl fun v _ ↦ hpt v, Finset.sum_add_distrib]
  simp only [Finset.sum_boole, Nat.cast_id]
  have her : (Finset.univ.filter fun x : V ↦ x ∈ Finset.univ.erase u) = Finset.univ.erase u := by
    ext x; simp
  have hnb : (Finset.univ.filter fun x : V ↦ x ∈ G.neighborFinset u) = G.neighborFinset u := by
    ext x; simp
  rw [her, hnb, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    card_neighborFinset_eq_degree]

/-- If an `r`-regular finite simple graph `G` satisfies Property `*`, then `Gᶜ` is
`(|V| - 1 + r)`-transmission-regular. -/
theorem HasPropertyStar.isTransmissionRegularOfDegree_compl [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hG : HasPropertyStar G) (hr : G.IsRegularOfDegree r) :
    IsTransmissionRegularOfDegree Gᶜ (Fintype.card V - 1 + r) := fun u ↦ by
  rw [hG.transmission_compl u, hr u]

/-- If an `r`-regular finite simple graph `G` satisfies Property `*`, then `Gᶜ` is
transmission-regular. -/
theorem HasPropertyStar.isConstantTransmission_compl [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hG : HasPropertyStar G) (hr : G.IsRegularOfDegree r) :
    IsConstantTransmission Gᶜ :=
  IsTransmissionRegularOfDegree.isConstantTransmission (hG.isTransmissionRegularOfDegree_compl hr)

/-- Natural-cast form of the complement distance spectral radius of a nonempty `r`-regular finite
simple graph satisfying Property `*`. -/
theorem HasPropertyStar.distanceSpectralRadius_compl_eq_natCast [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hG : HasPropertyStar G)
    (hr : G.IsRegularOfDegree r) :
    distanceSpectralRadius Gᶜ = (Fintype.card V - 1 + r : ℕ) :=
  (hG.isTransmissionRegularOfDegree_compl hr).distanceSpectralRadius_eq

/-- Real-arithmetic form of the complement distance spectral radius of a nonempty `r`-regular
finite simple graph satisfying Property `*`: `ρ(Gᶜ) = |V| - 1 + r`. -/
theorem HasPropertyStar.distanceSpectralRadius_compl_eq [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hG : HasPropertyStar G) (hr : G.IsRegularOfDegree r) :
    distanceSpectralRadius Gᶜ = (Fintype.card V : ℝ) - 1 + r := by
  rw [hG.distanceSpectralRadius_compl_eq_natCast hr, Nat.cast_add, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one]

/-- Under Property `*` on a finite simple graph `G`, the Wiener index of `Gᶜ` equals
`(|V|).choose 2 + #G.edgeFinset`. -/
theorem HasPropertyStar.wienerIndex_compl [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : HasPropertyStar G) :
    Gᶜ.wienerIndex = (Fintype.card V).choose 2 + #G.edgeFinset := by
  classical
  have hedge_congr : ∀ (i₁ i₂ : Fintype G.edgeSet), @edgeFinset V G i₁ = @edgeFinset V G i₂ :=
    fun _ _ ↦ Finset.ext fun e ↦ by simp only [mem_edgeFinset]
  have h2w := Gᶜ.two_mul_wienerIndex
  have htr : ∀ u : V, Gᶜ.transmission u = Fintype.card V - 1 + G.degree u :=
    fun u ↦ hG.transmission_compl u
  simp only [htr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    G.sum_degrees_eq_twice_card_edges] at h2w
  rw [hedge_congr _ ‹Fintype G.edgeSet›] at h2w
  have hchoose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (Fintype.card V)))
  omega

end PropertyStar

/-! ### 3. Diameter and Degree-Sum Criteria for Property `*` -/

section CriteriaAndWitnesses

variable {V : Type*}

/-- **Gutman–Lu–Boutiche diameter criterion (extended diameter)**: every connected simple graph `G`
with `4 ≤ G.ediam` satisfies Property `*`. -/
theorem Connected.hasPropertyStar_of_four_le_ediam {G : SimpleGraph V} (hG : G.Connected)
    (hdiam : 4 ≤ G.ediam) :
    HasPropertyStar G := by
  intro u v huv
  by_contra hno
  push Not at hno
  have hdom : ∀ w : V, G.dist w u ≤ 1 ∨ G.dist w v ≤ 1 := fun w ↦ by
    by_cases hwu : G.Adj w u
    · exact Or.inl (dist_eq_one_iff_adj.mpr hwu).le
    · exact Or.inr (dist_eq_one_iff_adj.mpr (hno w hwu)).le
  have huv1 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
  have hed_le : G.ediam ≤ 3 := by
    refine ediam_le_of_edist_le fun x y ↦ ?_
    rw [← (hG x y).coe_dist_eq_edist]
    have hxy : G.dist x y ≤ 3 := by
      rcases hdom x with hxu | hxv <;> rcases hdom y with hyu | hyv
      · have htri : G.dist x y ≤ G.dist x u + G.dist u y := hG.dist_triangle
        rw [G.dist_comm (u := u) (v := y)] at htri; omega
      · have htri1 : G.dist x y ≤ G.dist x u + G.dist u y := hG.dist_triangle
        have htri2 : G.dist u y ≤ G.dist u v + G.dist v y := hG.dist_triangle
        rw [G.dist_comm (u := v) (v := y)] at htri2; omega
      · have htri1 : G.dist x y ≤ G.dist x v + G.dist v y := hG.dist_triangle
        have htri2 : G.dist v y ≤ G.dist v u + G.dist u y := hG.dist_triangle
        rw [G.dist_comm (u := v) (v := u), G.dist_comm (u := u) (v := y)] at htri2; omega
      · have htri : G.dist x y ≤ G.dist x v + G.dist v y := hG.dist_triangle
        rw [G.dist_comm (u := v) (v := y)] at htri; omega
    exact_mod_cast hxy
  exact absurd (hdiam.trans hed_le) (by decide)

/-- **Gutman–Lu–Boutiche diameter criterion (`ℕ`-valued diameter)**: every connected simple graph
`G` with `4 ≤ G.diam` satisfies Property `*`. -/
theorem Connected.hasPropertyStar_of_four_le_diam {G : SimpleGraph V} (hG : G.Connected)
    (hdiam : 4 ≤ G.diam) :
    HasPropertyStar G := by
  have hne_top : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
  have hed : (4 : ℕ∞) ≤ G.ediam := by
    rw [← natCast_diam_eq_ediam_iff.mpr hne_top]
    exact_mod_cast hdiam
  exact Connected.hasPropertyStar_of_four_le_ediam hG hed

/-- **Degree-sum criterion for Property `*`**: if `G.degree u + G.degree v < |V|` for every
adjacent pair `u`, `v` in a finite simple graph `G`, then `G` satisfies Property `*`. -/
theorem hasPropertyStar_of_add_degree_lt_card [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ ⦃u v : V⦄, G.Adj u v → G.degree u + G.degree v < Fintype.card V) :
    HasPropertyStar G := by
  classical
  intro u v huv
  let S : Finset V := G.neighborFinset u ∪ G.neighborFinset v
  have hcard : #S < #(Finset.univ : Finset V) := by
    calc #S
        ≤ #(G.neighborFinset u) + #(G.neighborFinset v) := Finset.card_union_le _ _
      _ = G.degree u + G.degree v := by
          rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
      _ < Fintype.card V := hdeg huv
      _ = #(Finset.univ : Finset V) := Finset.card_univ.symm
  have hex : ∃ w : V, w ∉ S := by
    by_contra! hall
    have hsub : (Finset.univ : Finset V) ⊆ S := fun w _ ↦ hall w
    exact hcard.not_ge (Finset.card_le_card hsub)
  obtain ⟨w, hw⟩ := hex
  rw [Finset.mem_union, not_or, mem_neighborFinset, mem_neighborFinset] at hw
  exact ⟨w, fun h ↦ hw.1 h.symm, fun h ↦ hw.2 h.symm⟩

/-- Every `d`-regular finite simple graph `G` with `2 * d < |V|` satisfies Property `*`. -/
theorem IsRegularOfDegree.hasPropertyStar_of_two_mul_lt_card [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 * d < Fintype.card V) :
    HasPropertyStar G := by
  refine hasPropertyStar_of_add_degree_lt_card fun u v _ ↦ ?_
  rw [hreg u, hreg v, ← two_mul]
  exact hd

/-- Non-reversibility witness for `PaperLib.SimpleGraph.Connected.hasPropertyStar_of_four_le_diam`:
the `5`-cycle `cycleGraph 5` satisfies Property `*`, while `(cycleGraph 5).diam = 2 < 4`. -/
theorem hasPropertyStar_cycleGraph_five_and_diam :
    HasPropertyStar (cycleGraph 5) ∧ (cycleGraph 5).diam = 2 := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 2)
  refine ⟨IsRegularOfDegree.hasPropertyStar_of_two_mul_lt_card hreg (by decide), ?_⟩
  simpa using (isSelfCentered_cycleGraph 5).diam_eq

/-- Sharpness witness for `2 * d < |V|` in
`PaperLib.SimpleGraph.IsRegularOfDegree.hasPropertyStar_of_two_mul_lt_card`: the `2`-regular
`4`-cycle `cycleGraph 4` (`2 * 2 = |Fin 4|`) does not satisfy Property `*`. -/
theorem not_hasPropertyStar_cycleGraph_four :
    ¬ HasPropertyStar (cycleGraph 4) ∧ (cycleGraph 4).IsRegularOfDegree 2 := by
  refine ⟨fun h ↦ ?_, fun _ ↦ cycleGraph_degree_three_le (n := 1)⟩
  obtain ⟨w, hw0, hw1⟩ := h (by decide : (cycleGraph 4).Adj 0 1)
  revert w hw0 hw1
  decide

end CriteriaAndWitnesses

end PaperLib.SimpleGraph
