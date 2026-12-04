module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyFiniteProper
public import PaperLib.GroupTheory.Geometric.Hyperbolic.GeodesicRays

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale Retraction and Injectivity on Locally Finite Homology of Rips Complexes

This module constructs a proper chain-level retraction from the locally finite oriented chains of
the Rips complex $P_T(G, S)$ onto $P_t(G, S)$ for any $\delta$-hyperbolic group $(G, d_S)$ and
scales $4\delta + 4 < t \le T$ over an arbitrary ring $R$, under standard Lean axioms. As
immediate consequences, any locally finite cycle in $P_t(G, S)$ that bounds in $P_T(G, S)$ already
bounds in $P_t(G, S)$, and the inclusion $P_t(G, S) \hookrightarrow P_T(G, S)$ induces an
injective map on locally finite homology $H_p^{\mathrm{LF}}(P_t(G, S); R) \to
H_p^{\mathrm{LF}}(P_T(G, S); R)$ in every degree $p \ge 0$.

## Main results

- `PaperLib.Group.ripsScaleIncl_maps_faces`: the identity on $G$ maps faces of $P_t(G, S)$ into
  $P_T(G, S)$ for $0 < t \le T$.
- `PaperLib.Group.exists_ripsScale_retraction`: existence of a proper locally finite chain map
  $\rho_\bullet : C_\bullet^{\mathrm{LF}}(P_T(G, S); R) \to C_\bullet^{\mathrm{LF}}(P_t(G, S); R)$
  retracting the scale inclusion for $4\delta + 4 < t \le T$.
- `PaperLib.Group.exists_ripsComplex_boundary_of_largerScale_boundary`: a locally finite chain in
  $P_t(G, S)$ whose pushforward bounds in $P_T(G, S)$ already bounds in $P_t(G, S)$.
- `PaperLib.Group.injective_locallyFiniteHomology_ripsScaleIncl`: injectivity of the
  scale-inclusion map on locally finite homology
  $H_p^{\mathrm{LF}}(P_t(G, S); R) \to H_p^{\mathrm{LF}}(P_T(G, S); R)$ for all $p \in \mathbb{N}$.

## References

* M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory*, Math. Sci. Res. Inst. Publ. 8,
  Springer (1987), 75--263, DOI: 10.1007/978-1-4613-9586-7_3.
* M. Bestvina and G. Mess, *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* **4**
  (1991), no. 3, 469--481, DOI: 10.2307/2939264.
* M. Bestvina, *Local homology properties of boundaries of groups*, *Michigan Math. J.* **43**
  (1996), no. 1, 123--139, DOI: 10.1307/mmj/1029005393.
-/

public section

open _root_.Group _root_.AbstractSimplicialComplex
open PaperLib.AbstractSimplicialComplex
  (locallyFiniteChainEquivCellFun locallyFiniteChainEquivCellFun_apply
   locallyFiniteBoundary_equivCellFun)
open PaperLib.AbstractSimplicialComplex.LocallyFiniteChain
  (properKernelMap locallyFiniteBoundary_properKernelMap properKernelMap_equivCellFun_of_subset)

namespace PaperLib.Group

universe u v

variable {G : Type u} [Group G] {S : Set G}

private theorem finset_map_id {α : Type*} (s : Finset α) :
    Finset.map ⟨id, Function.injective_id⟩ s = s := by
  ext x; simp

/-- For `0 < t ≤ T`, the identity on `G` maps every face of `ripsComplex hS t ht` into
`ripsComplex hS T hT`. -/
theorem ripsScaleIncl_maps_faces (hS : IsFiniteSymmGenSet S) {t T : ℝ}
    (ht : 0 < t) (hT : 0 < T) (htT : t ≤ T) :
    ∀ s ∈ (ripsComplex hS t ht).faces,
      Finset.map ⟨id, Function.injective_id⟩ s ∈ (ripsComplex hS T hT).faces := by
  intro s hs
  change s ∈ ripsComplex hS t ht at hs
  change Finset.map ⟨id, Function.injective_id⟩ s ∈ ripsComplex hS T hT
  rw [finset_map_id]
  rw [mem_ripsComplex_iff] at hs ⊢
  exact ⟨hs.1, fun x hx y hy ↦ (hs.2 x hx y hy).trans_le htT⟩

section ScaleRetractionConstruction

private theorem cayleyWordDist_le_of_mem_ripsComplex (hS : IsFiniteSymmGenSet S)
    {T : ℝ} {hT : 0 < T} {s : Finset G} (hs : s ∈ (ripsComplex hS T hT).faces)
    {x y : G} (hx : x ∈ s) (hy : y ∈ s) :
    cayleyWordDist S x y ≤ ⌊T⌋₊ + 1 := by
  have hlt : (cayleyWordDist S x y : ℝ) < T := ((mem_ripsComplex_iff hS).mp hs).2 x hx y hy
  have hlt' : (cayleyWordDist S x y : ℝ) < ((⌊T⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact hlt.trans (Nat.lt_floor_add_one T)
  exact (Nat.cast_lt.mp hlt').le

private theorem cayleyWordDist_triangle_le (hS : IsFiniteSymmGenSet S) (x y z : G) :
    cayleyWordDist S x z ≤ cayleyWordDist S x y + cayleyWordDist S y z := by
  let _ : MetricSpace G := hS.wordMetricSpace
  have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  simp only [hS.wordMetricSpace_dist] at htri
  exact_mod_cast htri

private theorem realizationCell_face_subset {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {p : ℕ}
    (s : K.RealizationCell (p + 1)) (j : Fin (p + 2)) :
    (s.face j).1.1 ⊆ s.1.1 := by
  intro v hv
  rw [← RealizationCell.image_vertexEmbedding] at hv ⊢
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  rw [RealizationCell.vertexEmbedding_face]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem realizationCell_vertexEmbedding_eq {ι : Type u} [LinearOrder ι]
    {K₁ K₂ : AbstractSimplicialComplex ι} {p : ℕ}
    (s₁ : K₁.RealizationCell p) (s₂ : K₂.RealizationCell p)
    (hval : s₁.1.1 = s₂.1.1) (i : Fin (p + 1)) :
    s₁.vertexEmbedding i = s₂.vertexEmbedding i := by
  have h1 := RealizationCell.strictMono_vertexEmbedding s₁
  have h2 := RealizationCell.strictMono_vertexEmbedding s₂
  have himg : Set.range s₁.vertexEmbedding = Set.range s₂.vertexEmbedding := by
    rw [← Set.image_univ, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      ← Finset.coe_image, RealizationCell.image_vertexEmbedding,
      RealizationCell.image_vertexEmbedding, hval]
  exact congrFun ((StrictMono.range_inj_of_wellFoundedLT h1 h2).mp himg) i

private theorem realizationCell_face_val_eq {ι : Type u} [LinearOrder ι]
    {K₁ K₂ : AbstractSimplicialComplex ι} {p : ℕ}
    (s₁ : K₁.RealizationCell (p + 1)) (s₂ : K₂.RealizationCell (p + 1))
    (hval : s₁.1.1 = s₂.1.1) (j : Fin (p + 2)) :
    (s₁.face j).1.1 = (s₂.face j).1.1 := by
  rw [← RealizationCell.image_vertexEmbedding, ← RealizationCell.image_vertexEmbedding]
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, RealizationCell.vertexEmbedding_face,
    Function.comp_apply, realizationCell_vertexEmbedding_eq s₁ s₂ hval]

private theorem finiteOrientedChainEquivOrdered_symm_single_ne_zero {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {p : ℕ}
    (d : K.RealizationCell p) (σ : K.OrientedSimplex p)
    (h : (finiteOrientedChainEquivOrdered K R p).symm (Finsupp.single d (1 : R)) σ ≠ 0) :
    σ.face = d := by
  by_contra hne
  apply h
  change ((elementaryChain ((canonicalOrientationChoice K p).simplex σ.face)) σ) •
    Finsupp.single d (1 : R) σ.face = 0
  rw [Finsupp.single_eq_of_ne hne, smul_zero]

private structure RipsRetractData [LinearOrder G] (hS : IsFiniteSymmGenSet S)
    {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (R : Type v) [Ring R] (p : ℕ) where
  fn : (ripsComplex hS T hT).RealizationCell p → (ripsComplex hS t ht).FiniteOrientedChain R p
  diag : ∀ (s : (ripsComplex hS T hT).RealizationCell p)
      (hs : s.1.1 ∈ (ripsComplex hS t ht).faces),
      finiteOrientedChainEquivOrdered (ripsComplex hS t ht) R p (fn s) =
        Finsupp.single ⟨⟨s.1.1, hs⟩, s.2⟩ 1
  supp : ∀ (s : (ripsComplex hS T hT).RealizationCell p)
      (σ : (ripsComplex hS t ht).OrientedSimplex p),
      fn s σ ≠ 0 → ∀ x ∈ s.1.1, ∀ v ∈ σ.face.1.1,
        cayleyWordDist S x v ≤ (2 * p + 1) * (⌊T⌋₊ + 1)
  cyc : ∀ s : (ripsComplex hS T hT).RealizationCell (p + 1),
      (∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ)) • fn (s.face j)) ∈
        (ripsComplex hS t ht).reducedFiniteOrientedCycles R p

private noncomputable def ripsRetractBase [LinearOrder G] (hS : IsFiniteSymmGenSet S)
    {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (R : Type v) [Ring R] :
    RipsRetractData hS ht hT R 0 := by
  let K := ripsComplex hS T hT
  let L := ripsComplex hS t ht
  have hmem0 : ∀ s : K.RealizationCell 0, s.1.1 ∈ L.faces := fun s ↦ by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
    change s.1.1 ∈ ripsComplex hS t ht
    rw [ha, mem_ripsComplex_iff]
    refine ⟨Finset.singleton_nonempty a, fun x hx y hy ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, cayleyWordDist_self,
      Nat.cast_zero]
    exact ht
  let fn0 : K.RealizationCell 0 → L.FiniteOrientedChain R 0 := fun s ↦
    (finiteOrientedChainEquivOrdered L R 0).symm (Finsupp.single ⟨⟨s.1.1, hmem0 s⟩, s.2⟩ 1)
  have hdiag0 : ∀ (s : K.RealizationCell 0) (hs : s.1.1 ∈ L.faces),
      finiteOrientedChainEquivOrdered L R 0 (fn0 s) = Finsupp.single ⟨⟨s.1.1, hs⟩, s.2⟩ 1 :=
    fun s hs ↦ by
      dsimp only [fn0]
      rw [LinearEquiv.apply_symm_apply]
  have haug0 : ∀ s : K.RealizationCell 0, L.finiteOrientedAugmentation R (fn0 s) = 1 := fun s ↦ by
    rw [finiteOrientedAugmentation_eq_ordered, hdiag0 s (hmem0 s),
      Finsupp.linearCombination_single, one_smul]
  refine ⟨fn0, hdiag0, fun s σ hσ x hx v hv ↦ ?_, fun s ↦ ?_⟩
  · have hface : σ.face = ⟨⟨s.1.1, hmem0 s⟩, s.2⟩ :=
      finiteOrientedChainEquivOrdered_symm_single_ne_zero L R _ σ hσ
    have hv' : v ∈ s.1.1 := congrArg (fun q : L.RealizationCell 0 ↦ q.1.1) hface ▸ hv
    have hle := cayleyWordDist_le_of_mem_ripsComplex hS s.1.2 hx hv'
    omega
  · change L.finiteOrientedAugmentation R
      (∑ j : Fin 2, ((-1 : R) ^ (j : ℕ)) • fn0 (s.face j)) = 0
    rw [map_sum]
    simp only [map_smul, haug0, smul_eq_mul, mul_one, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, pow_zero, pow_one, add_neg_cancel]

private noncomputable def ripsRetractStep [LinearOrder G] (hS : IsFiniteSymmGenSet S)
    {δ t T : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (htT : t ≤ T) (R : Type v) [Ring R] (q : ℕ)
    (prev : RipsRetractData hS (pos_of_hyperbolic_scale hS hδ ht_scale)
      ((pos_of_hyperbolic_scale hS hδ ht_scale).trans_le htT) R q) :
    let ht := pos_of_hyperbolic_scale hS hδ ht_scale
    let hT := ht.trans_le htT
    { next : RipsRetractData hS ht hT R (q + 1) //
      ∀ s : (ripsComplex hS T hT).RealizationCell (q + 1),
        (ripsComplex hS t ht).finiteOrientedBoundary R q (next.fn s) =
          ∑ j : Fin (q + 2), ((-1 : R) ^ (j : ℕ)) • prev.fn (s.face j) } := by
  classical
  let ht := pos_of_hyperbolic_scale hS hδ ht_scale
  let hT := ht.trans_le htT
  let K := ripsComplex hS T hT
  let L := ripsComplex hS t ht
  let D : ℕ := ⌊T⌋₊ + 1
  have hbuild : ∀ s : K.RealizationCell (q + 1),
      ∃ b : L.FiniteOrientedChain R (q + 1),
        (∀ hs : s.1.1 ∈ L.faces,
          finiteOrientedChainEquivOrdered L R (q + 1) b = Finsupp.single ⟨⟨s.1.1, hs⟩, s.2⟩ 1) ∧
        (∀ σ : L.OrientedSimplex (q + 1), b σ ≠ 0 →
          ∀ x ∈ s.1.1, ∀ v ∈ σ.face.1.1, cayleyWordDist S x v ≤ (2 * (q + 1) + 1) * D) ∧
        L.finiteOrientedBoundary R q b =
          ∑ j : Fin (q + 2), ((-1 : R) ^ (j : ℕ)) • prev.fn (s.face j) := by
    intro s
    by_cases hs : s.1.1 ∈ L.faces
    · let sL : L.RealizationCell (q + 1) := ⟨⟨s.1.1, hs⟩, s.2⟩
      refine ⟨(finiteOrientedChainEquivOrdered L R (q + 1)).symm (Finsupp.single sL 1),
        fun _ ↦ LinearEquiv.apply_symm_apply _ _, fun σ hσ x hx v hv ↦ ?_, ?_⟩
      · have hface : σ.face = sL :=
          finiteOrientedChainEquivOrdered_symm_single_ne_zero L R sL σ hσ
        have hv' : v ∈ s.1.1 := congrArg (fun q : L.RealizationCell (q + 1) ↦ q.1.1) hface ▸ hv
        have hle := cayleyWordDist_le_of_mem_ripsComplex hS s.1.2 hx hv'
        calc cayleyWordDist S x v ≤ D := hle
          _ ≤ (2 * (q + 1) + 1) * D := Nat.le_mul_of_pos_left D (by omega)
      · apply (finiteOrientedChainEquivOrdered L R q).injective
        rw [finiteOrientedChainEquivOrdered_boundary, LinearEquiv.apply_symm_apply,
          TauCeti.OrderedSimplicialChain.boundary_single_one,
          TauCeti.OrderedSimplicialChain.boundaryCell_def, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        have hsj : (s.face j).1.1 ∈ L.faces :=
          (mem_ripsComplex_iff hS).mpr ⟨((mem_ripsComplex_iff hS).mp (s.face j).1.2).1,
            fun x hx y hy ↦ ((mem_ripsComplex_iff hS).mp hs).2
              x (realizationCell_face_subset s j hx) y (realizationCell_face_subset s j hy)⟩
        rw [prev.diag (s.face j) hsj]
        congr 2
        exact RealizationCell.ext (realizationCell_face_val_eq sL s rfl j)
    · let cs : L.FiniteOrientedChain R q :=
        ∑ j : Fin (q + 2), ((-1 : R) ^ (j : ℕ)) • prev.fn (s.face j)
      obtain ⟨x₀, hx₀⟩ := ((mem_ripsComplex_iff hS).mp s.1.2).1
      have hsupp_cs : ∀ σ : L.OrientedSimplex q, cs σ ≠ 0 →
          ∀ v ∈ σ.face.1.1, cayleyWordDist S x₀ v ≤ (2 * q + 2) * D := by
        intro σ hσ v hv
        have hex : ∃ j : Fin (q + 2), prev.fn (s.face j) σ ≠ 0 := by
          by_contra hall; push Not at hall
          apply hσ
          have hsum_eval : ∀ (U : Finset (Fin (q + 2)))
              (f : Fin (q + 2) → L.FiniteOrientedChain R q),
              (∑ j ∈ U, f j) σ = ∑ j ∈ U, f j σ := fun U f ↦ by
            induction U using Finset.induction_on with
            | empty => rfl
            | insert a u ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              exact congrArg (f a σ + ·) ih
          have h0 : cs σ = ∑ j : Fin (q + 2), ((-1 : R) ^ (j : ℕ)) * prev.fn (s.face j) σ := by
            dsimp only [cs]
            rw [hsum_eval]
            exact Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [h0]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, mul_zero]
        obtain ⟨j, hj⟩ := hex
        obtain ⟨y, hy⟩ := ((mem_ripsComplex_iff hS).mp (s.face j).1.2).1
        have hy_s : y ∈ s.1.1 := realizationCell_face_subset s j hy
        have h1 : cayleyWordDist S x₀ y ≤ D :=
          cayleyWordDist_le_of_mem_ripsComplex hS s.1.2 hx₀ hy_s
        have h2 : cayleyWordDist S y v ≤ (2 * q + 1) * D := prev.supp (s.face j) σ hj y hy v hv
        have htri := cayleyWordDist_triangle_le hS x₀ y v
        calc cayleyWordDist S x₀ v ≤ cayleyWordDist S x₀ y + cayleyWordDist S y v := htri
          _ ≤ D + (2 * q + 1) * D := Nat.add_le_add h1 h2
          _ = (2 * q + 2) * D := by ring
      obtain ⟨b, hb_bd, hb_supp⟩ := exists_ripsComplex_boundary_of_reducedCycle_ball hS hδ ht_scale
        R x₀ ((2 * q + 2) * D) q cs (prev.cyc s) hsupp_cs
      refine ⟨b, fun hcontra ↦ absurd hcontra hs, fun σ hσ x hx v hv ↦ ?_, hb_bd⟩
      have h1 : cayleyWordDist S x x₀ ≤ D :=
        cayleyWordDist_le_of_mem_ripsComplex hS s.1.2 hx hx₀
      have h2 : cayleyWordDist S x₀ v ≤ (2 * q + 2) * D := hb_supp σ hσ v hv
      have htri := cayleyWordDist_triangle_le hS x x₀ v
      calc cayleyWordDist S x v ≤ cayleyWordDist S x x₀ + cayleyWordDist S x₀ v := htri
        _ ≤ D + (2 * q + 2) * D := Nat.add_le_add h1 h2
        _ = (2 * (q + 1) + 1) * D := by ring
  choose fnNext hdiagNext hsuppNext hbdNext using hbuild
  have hcycNext : ∀ t : K.RealizationCell (q + 2),
      (∑ j : Fin (q + 3), ((-1 : R) ^ (j : ℕ)) • fnNext (t.face j)) ∈
        L.reducedFiniteOrientedCycles R (q + 1) := by
    intro t
    change L.finiteOrientedBoundary R q
      (∑ j : Fin (q + 3), ((-1 : R) ^ (j : ℕ)) • fnNext (t.face j)) = 0
    rw [map_sum]
    simp_rw [map_smul, hbdNext]
    have hbb : TauCeti.OrderedSimplicialChain.boundary (K := K) R q
        (TauCeti.OrderedSimplicialChain.boundary (K := K) R (q + 1)
          (Finsupp.single t (1 : R))) = 0 :=
      LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) R q)
        (Finsupp.single t (1 : R))
    have hexpand :
        Finsupp.linearCombination R prev.fn
          (TauCeti.OrderedSimplicialChain.boundary (K := K) R q
            (TauCeti.OrderedSimplicialChain.boundary (K := K) R (q + 1)
              (Finsupp.single t (1 : R)))) =
        ∑ j : Fin (q + 3), ((-1 : R) ^ (j : ℕ)) •
          ∑ k : Fin (q + 2), ((-1 : R) ^ (k : ℕ)) • prev.fn ((t.face j).face k) := by
      rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
        TauCeti.OrderedSimplicialChain.boundaryCell_def, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
        TauCeti.OrderedSimplicialChain.boundaryCell_def, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, Finsupp.linearCombination_single, one_smul]
    rw [← hexpand, hbb, map_zero]
  exact ⟨⟨fnNext, hdiagNext, hsuppNext, hcycNext⟩, hbdNext⟩

private noncomputable def ripsRetract [LinearOrder G] (hS : IsFiniteSymmGenSet S)
    {δ t T : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (htT : t ≤ T) (R : Type v) [Ring R] :
    (p : ℕ) → RipsRetractData hS (pos_of_hyperbolic_scale hS hδ ht_scale)
      ((pos_of_hyperbolic_scale hS hδ ht_scale).trans_le htT) R p
  | 0 => ripsRetractBase hS (pos_of_hyperbolic_scale hS hδ ht_scale)
      ((pos_of_hyperbolic_scale hS hδ ht_scale).trans_le htT) R
  | q + 1 => (ripsRetractStep hS hδ ht_scale htT R q (ripsRetract hS hδ ht_scale htT R q)).1

private theorem ripsRetract_boundary [LinearOrder G] (hS : IsFiniteSymmGenSet S)
    {δ t T : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (htT : t ≤ T) (R : Type v) [Ring R] (q : ℕ)
    (s : (ripsComplex hS T ((pos_of_hyperbolic_scale hS hδ ht_scale).trans_le htT)).RealizationCell
      (q + 1)) :
    (ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)).finiteOrientedBoundary R q
        ((ripsRetract hS hδ ht_scale htT R (q + 1)).fn s) =
      ∑ j : Fin (q + 2), ((-1 : R) ^ (j : ℕ)) •
        (ripsRetract hS hδ ht_scale htT R q).fn (s.face j) :=
  (ripsRetractStep hS hδ ht_scale htT R q (ripsRetract hS hδ ht_scale htT R q)).2 s

end ScaleRetractionConstruction

/-- **Chain-Level Rips Scale Retraction Theorem**: for a `δ`-hyperbolic group `(G, d_S)` and scales
`4δ + 4 < t ≤ T`, there exists a family of `R`-linear maps on locally finite oriented chains
retracting the scale inclusion `P_t(G, S) ↪ P_T(G, S)` and commuting with the locally finite
boundary operator in every degree. -/
theorem exists_ripsScale_retraction (hS : IsFiniteSymmGenSet S) {δ t T : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (htT : t ≤ T) (R : Type v) [Ring R] :
    let ht := pos_of_hyperbolic_scale hS hδ ht_scale
    let hT : 0 < T := ht.trans_le htT
    ∃ ρ : ∀ p : ℕ, (ripsComplex hS T hT).LocallyFiniteChain R p →ₗ[R]
        (ripsComplex hS t ht).LocallyFiniteChain R p,
      (∀ (p : ℕ) (w : (ripsComplex hS T hT).LocallyFiniteChain R (p + 1)),
        locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R p (ρ (p + 1) w) =
          ρ p (locallyFiniteBoundary (isLocallyFinite_ripsComplex hS T hT) R p w)) ∧
      (∀ (p : ℕ) (c : (ripsComplex hS t ht).LocallyFiniteChain R p),
        ρ p (LocallyFiniteChain.pushforward Function.injective_id
          (ripsScaleIncl_maps_faces hS ht hT htT) R p c) = c) := by
  classical
  let ht := pos_of_hyperbolic_scale hS hδ ht_scale
  let hT : 0 < T := ht.trans_le htT
  let K := ripsComplex hS T hT
  let L := ripsComplex hS t ht
  let _ : LinearOrder G := PreAbstractSimplicialComplex.wellOrderLinearOrder G
  let ker : ∀ p : ℕ, K.RealizationCell p → L.RealizationCell p → R := fun p s d ↦
    finiteOrientedChainEquivOrdered L R p ((ripsRetract hS hδ ht_scale htT R p).fn s) d
  have hfin : ∀ (p : ℕ) (d : L.RealizationCell p), {s : K.RealizationCell p | ker p s d ≠
    0}.Finite := by
    intro p d
    obtain ⟨v₀, hv₀⟩ := ((mem_ripsComplex_iff hS).mp d.1.2).1
    let rad : ℝ := ((2 * p + 1) * (⌊T⌋₊ + 1) : ℕ)
    let ballFin := (hS.finite_closedBall_wordMetricSpace v₀ rad).toFinset
    have hsub : Set.image (fun s : K.RealizationCell p ↦ s.1.1)
        {s : K.RealizationCell p | ker p s d ≠ 0} ⊆ (ballFin.powerset : Set (Finset G)) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro x hx
      rw [Set.Finite.mem_toFinset]
      have hσ : (ripsRetract hS hδ ht_scale htT R p).fn s
          ((canonicalOrientationChoice L p).simplex d) ≠ 0 := hs
      have hdist := (ripsRetract hS hδ ht_scale htT R p).supp s
        ((canonicalOrientationChoice L p).simplex d) hσ x hx v₀ hv₀
      change @dist G hS.wordMetricSpace.toDist x v₀ ≤ rad
      rw [hS.wordMetricSpace_dist]
      dsimp only [rad]
      exact_mod_cast hdist
    have hinj : Function.Injective (fun s : K.RealizationCell p ↦ s.1.1) := fun _ _ h ↦
      RealizationCell.ext h
    exact ((ballFin.powerset.finite_toSet.subset hsub).preimage hinj.injOn).subset
      (Set.subset_preimage_image _ _)
  let ρ : ∀ p : ℕ, K.LocallyFiniteChain R p →ₗ[R] L.LocallyFiniteChain R p := fun p ↦
    properKernelMap (ker p) (hfin p)
  refine ⟨ρ, fun p w ↦ ?_, fun p c ↦ ?_⟩
  · -- Chain-map commutation via `locallyFiniteBoundary_properKernelMap`
    refine locallyFiniteBoundary_properKernelMap
      (isLocallyFinite_ripsComplex hS T hT) (isLocallyFinite_ripsComplex hS t ht)
      (ker (p + 1)) (hfin (p + 1)) (ker p) (hfin p) (fun s d ↦ ?_) w
    let b := (ripsRetract hS hδ ht_scale htT R (p + 1)).fn s
    have h1 := locallyFiniteBoundary_equivCellFun (isLocallyFinite_ripsComplex hS t ht) R p
      (FiniteOrientedChain.toLocallyFinite L R (p + 1) b) d
    rw [← toLocallyFinite_finiteOrientedBoundary (isLocallyFinite_ripsComplex hS t ht)] at h1
    have hker_eq : ∀ e, ker (p + 1) s e =
        locallyFiniteChainEquivCellFun L R (p + 1)
          (FiniteOrientedChain.toLocallyFinite L R (p + 1) b) e := fun e ↦ by
      rw [locallyFiniteChainEquivCellFun_apply]; rfl
    change _ = ∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ)) * ker p (s.face j) d
    simp_rw [hker_eq]
    rw [← h1, locallyFiniteChainEquivCellFun_apply]
    change finiteOrientedChainEquivOrdered L R p (L.finiteOrientedBoundary R p b) d = _
    rw [ripsRetract_boundary hS hδ ht_scale htT R p s, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  · -- Retraction property `ρ p (pushforward c) = c`
    let hMap := ripsScaleIncl_maps_faces hS ht hT htT
    apply (locallyFiniteChainEquivCellFun L R p).injective
    funext d
    have hdK_mem : d.1.1 ∈ K.faces := by
      have hm := hMap d.1.1 d.1.2
      rwa [finset_map_id] at hm
    let dK : K.RealizationCell p := ⟨⟨d.1.1, hdK_mem⟩, d.2⟩
    rw [properKernelMap_equivCellFun_of_subset (ker p) (hfin p) _ d
      (Finset.subset_insert dK _)]
    rw [Finset.sum_eq_single dK]
    · have hker_self : ker p dK d = 1 := by
        dsimp only [ker]
        rw [(ripsRetract hS hδ ht_scale htT R p).diag dK d.1.2, Finsupp.single_eq_same]
      rw [hker_self, mul_one, locallyFiniteChainEquivCellFun_apply,
        locallyFiniteChainEquivCellFun_apply]
      have hcan : OrientedSimplex.mapInjective (K₁ := L) (K₂ := K) Function.injective_id hMap
          ((canonicalOrientationChoice L p).simplex d) =
          (canonicalOrientationChoice K p).simplex dK := by
        change OrientedSimplex.mapInjective (K₁ := L) (K₂ := K) Function.injective_id hMap
            (OrientedSimplex.ofOrdering L d (canonicalOrdering d)) =
          OrientedSimplex.ofOrdering K dK (canonicalOrdering dK)
        rw [ofOrdering_eq_ofMap, ofOrdering_eq_ofMap, mapInjective_ofMap,
          OrientedSimplex.ofMap_eq_ofMap_iff]
        refine ⟨1, Subgroup.one_mem _, funext fun i ↦ ?_⟩
        change ((canonicalOrdering d) i).1 = ((canonicalOrdering dK) i).1
        rw [canonicalOrdering_apply_val, canonicalOrdering_apply_val]
        exact realizationCell_vertexEmbedding_eq d dK rfl i
      rw [← hcan]
      exact LocallyFiniteChain.pushforward_apply_mapInjective Function.injective_id hMap c
        ((canonicalOrientationChoice L p).simplex d)
    · intro s _ hne
      by_cases hsL : s.1.1 ∈ L.faces
      · have hker0 : ker p s d = 0 := by
          dsimp only [ker]
          rw [(ripsRetract hS hδ ht_scale htT R p).diag s hsL]
          have hne_cell : (⟨⟨s.1.1, hsL⟩, s.2⟩ : L.RealizationCell p) ≠ d := fun heq ↦
            hne (RealizationCell.ext (congrArg (fun q : L.RealizationCell p ↦ q.1.1) heq))
          exact Finsupp.single_eq_of_ne hne_cell.symm
        rw [hker0, mul_zero]
      · have hnot : ¬ ∃ σ : L.OrientedSimplex p,
            OrientedSimplex.mapInjective (K₁ := L) (K₂ := K) Function.injective_id hMap σ =
              (canonicalOrientationChoice K p).simplex s := by
          rintro ⟨σ, hσ⟩
          have hfv := congrArg (fun τ : K.OrientedSimplex p ↦ τ.face.1.1) hσ
          rw [mapInjective_face_val, finset_map_id] at hfv
          exact hsL (hfv ▸ σ.face.1.2)
        rw [locallyFiniteChainEquivCellFun_apply,
          LocallyFiniteChain.pushforward_apply_of_not_exists Function.injective_id hMap c _ hnot,
          zero_mul]
    · intro hnot
      exact absurd (Finset.mem_insert_self dK _) hnot

/-- If a locally finite `p`-chain in `ripsComplex hS t ht` (`4δ + 4 < t ≤ T`) pushes forward to a
locally finite boundary in `ripsComplex hS T hT`, then it is already a boundary in
`ripsComplex hS t ht`. -/
theorem exists_ripsComplex_boundary_of_largerScale_boundary
    (hS : IsFiniteSymmGenSet S) {δ t T : ℝ} {ht : 0 < t} {hT : 0 < T}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (htT : t ≤ T) (R : Type v) [Ring R] (p : ℕ)
    (z : (ripsComplex hS t ht).LocallyFiniteChain R p)
    (hw : ∃ w : (ripsComplex hS T hT).LocallyFiniteChain R (p + 1),
      locallyFiniteBoundary (isLocallyFinite_ripsComplex hS T hT) R p w =
        LocallyFiniteChain.pushforward Function.injective_id
          (ripsScaleIncl_maps_faces hS ht hT htT) R p z) :
    ∃ b : (ripsComplex hS t ht).LocallyFiniteChain R (p + 1),
      locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R p b = z := by
  obtain ⟨ρ, hcomm, hretract⟩ := exists_ripsScale_retraction hS hδ ht_scale htT R
  obtain ⟨w, hw_eq⟩ := hw
  refine ⟨ρ (p + 1) w, ?_⟩
  rw [hcomm p w, hw_eq, hretract p z]

/-- For a `δ`-hyperbolic group `(G, d_S)` and scales `4δ + 4 < t ≤ T`, the inclusion
`P_t(G, S) ↪ P_T(G, S)` induces an injective `R`-linear map on locally finite homology in every
degree `p : ℕ`. -/
theorem injective_locallyFiniteHomology_ripsScaleIncl
    (hS : IsFiniteSymmGenSet S) {δ t T : ℝ} {ht : 0 < t} {hT : 0 < T}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (htT : t ≤ T) (R : Type v) [Ring R] (p : ℕ) :
    Function.Injective
      (LocallyFiniteHomology.mapInjective Function.injective_id
        (ripsScaleIncl_maps_faces hS ht hT htT)
        (isLocallyFinite_ripsComplex hS t ht)
        (isLocallyFinite_ripsComplex hS T hT) R p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Submodule.Quotient.induction_on _ x (fun c hx ↦ ?_) hx
  have hcT : LocallyFiniteChain.pushforward Function.injective_id
      (ripsScaleIncl_maps_faces hS ht hT htT) R p c.1 ∈
      locallyFiniteCycles (isLocallyFinite_ripsComplex hS T hT) R p := by
    cases p with
    | zero => trivial
    | succ m =>
      change locallyFiniteBoundary (isLocallyFinite_ripsComplex hS T hT) R m
        (LocallyFiniteChain.pushforward Function.injective_id
          (ripsScaleIncl_maps_faces hS ht hT htT) R (m + 1) c.1) = 0
      rw [locallyFiniteBoundary_pushforward Function.injective_id
        (ripsScaleIncl_maps_faces hS ht hT htT)
        (isLocallyFinite_ripsComplex hS t ht) (isLocallyFinite_ripsComplex hS T hT) R m c.1]
      have hc0 : locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R m c.1 = 0 := c.2
      rw [hc0, map_zero]
  rw [LocallyFiniteHomology.mapInjective_mk _ _ _ _ R p c hcT] at hx
  change Submodule.Quotient.mk (⟨_, hcT⟩ : locallyFiniteCycles _ R p) = (0 : _ ⧸ _) at hx
  rw [Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨w, hw⟩ := hx
  change Submodule.Quotient.mk c = (0 : _ ⧸ _)
  rw [Submodule.Quotient.mk_eq_zero]
  exact exists_ripsComplex_boundary_of_largerScale_boundary hS hδ ht_scale htT R p c.1 ⟨w, hw⟩

end PaperLib.Group
