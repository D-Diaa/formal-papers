/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.GraphJacobian.Basic
public import PaperLib.Combinatorics.SimpleGraph.HarmonicCover.Defs
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis

import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Metric Cycle Space, Metric Jacobian Lattice, and the ABKS Volume Formula

This module develops the metric Jacobian lattice of a finite connected Serre graph `Γ` equipped
with an orientation `O` and positive edge lengths `ℓ : Γ.Edge → ℝ`, and proves the
An--Baker--Kuperberg--Shokrieh (ABKS) volume formula equating the squared covolume of the metric
Jacobian lattice with the evaluation of `jacobianPoly Γ` at `ℓ`.

## Main declarations

* `PaperLib.SerreGraph.IsOrientation.edge_bijOn`, `PaperLib.SerreGraph.IsOrientation.edgeEquiv`,
  `PaperLib.SerreGraph.IsOrientation.card_eq_card_edge`,
  `PaperLib.SerreGraph.IsOrientation.connected_supportGraph`: undirected edge bijection and
  support-graph connectivity from an orientation `O` of `Γ` (`IsOrientation` from
  `TauCeti.Combinatorics.Graph.Serre.Basic`).
* `PaperLib.SerreGraph.metricCycleEmbed`, `PaperLib.SerreGraph.metricCycleEmbed_injective`,
  `PaperLib.SerreGraph.inner_metricCycleEmbed`: the `√(ℓ e)`-scaled Euclidean embedding of
  `O`-chains into `EuclideanSpace ℝ O`.
* `PaperLib.SerreGraph.metricCycleSubspace`, `PaperLib.SerreGraph.metricJacobianLattice`,
  `PaperLib.SerreGraph.instDiscreteTopologyMetricJacobianLattice`,
  `PaperLib.SerreGraph.instIsZLatticeMetricJacobianLattice`,
  `PaperLib.SerreGraph.finrank_metricCycleSubspace`: the metric cycle subspace of dimension
  `PaperLib.HarmonicCover.genus Γ` and the full discrete metric Jacobian lattice inside it.
* `PaperLib.SerreGraph.abks_covolume_sq_eq_finsum`,
  `PaperLib.SerreGraph.abks_covolume_sq_eq_eval_jacobianPoly`: the ABKS volume formula via
  spanning forest fundamental cycle bases and the Cauchy--Binet determinant expansion.
* Concrete examples: `PaperLib.SerreGraph.finrank_metricCycleSubspace_rose_unit`,
  `PaperLib.SerreGraph.abks_covolume_sq_rose_unit`,
  `PaperLib.SerreGraph.finrank_metricCycleSubspace_thetaGraph`,
  `PaperLib.SerreGraph.abks_covolume_sq_thetaGraph`.

## References

* Y. An, M. Baker, G. Kuperberg, and F. Shokrieh, *Canonical representatives for divisor classes
  on tropical curves and the matrix--tree theorem*, Forum Math. Sigma 2 (2014), e24.
* R. Bacher, P. de la Harpe, and T. Nagnibeda, *The lattice of integral flows and the lattice of
  integral cuts on a finite graph*, Bull. Soc. Math. France 125 (1997), 167--198.
* S. Corry and D. Perkinson, *Divisors and Sandpiles*, Amer. Math. Soc., 2018.
-/

public section

open scoped Graph Matrix RealInnerProductSpace

universe u v

namespace PaperLib.SerreGraph

open TauCeti (SerreGraph)
open TauCeti.SerreGraph

/-! ### Orientations and Undirected Edge Bijection -/

section Orientation

variable {Γ : SerreGraph.{u, v}} {O : Set Γ.E}

/-- An orientation `O` of a Serre graph `Γ` maps bijectively onto `Γ.Edge` via `Γ.edge`. -/
theorem IsOrientation.edge_bijOn (hO : Γ.IsOrientation O) :
    Set.BijOn Γ.edge O Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun e₁ he₁ e₂ he₂ heq ↦ ?_, fun q _ ↦ ?_⟩
  · rcases (Γ.edge_eq_iff e₁ e₂).mp heq with rfl | hrev
    · rfl
    · exact False.elim (hO.rev_notMem_of_mem Γ e₂ he₂ (hrev ▸ he₁))
  · obtain ⟨e, rfl⟩ := Γ.edge_surjective q
    by_cases he : e ∈ O
    · exact ⟨e, he, rfl⟩
    · exact ⟨Γ.rev e, (hO.mem_rev_iff Γ e).mpr he, Γ.edge_rev e⟩

/-- The canonical equivalence `↥O ≃ Γ.Edge` induced by an orientation `O` of `Γ`. -/
noncomputable def IsOrientation.edgeEquiv (hO : Γ.IsOrientation O) : ↥O ≃ Γ.Edge :=
  Equiv.ofBijective (fun e : O ↦ Γ.edge e.1)
    ⟨fun e₁ e₂ h ↦ Subtype.ext ((IsOrientation.edge_bijOn hO).injOn e₁.2 e₂.2 h), fun q ↦ by
      obtain ⟨e, he, hq⟩ := (IsOrientation.edge_bijOn hO).surjOn (Set.mem_univ q)
      exact ⟨⟨e, he⟩, hq⟩⟩

/-- Forward evaluation of `IsOrientation.edgeEquiv hO`. -/
@[simp, grind =]
theorem IsOrientation.edgeEquiv_apply (hO : Γ.IsOrientation O) (e : O) :
    IsOrientation.edgeEquiv hO e = Γ.edge e.1 := by rfl

/-- Applying `Γ.edge` to `((IsOrientation.edgeEquiv hO).symm q).1` recovers `q`. -/
@[simp, grind =]
theorem IsOrientation.edge_edgeEquiv_symm (hO : Γ.IsOrientation O) (q : Γ.Edge) :
    Γ.edge ((IsOrientation.edgeEquiv hO).symm q).1 = q :=
  (IsOrientation.edgeEquiv hO).apply_symm_apply q

/-- An orientation of `Γ` has the same cardinality as `Γ.Edge`. -/
theorem IsOrientation.card_eq_card_edge (hO : Γ.IsOrientation O) :
    Nat.card O = Nat.card Γ.Edge :=
  Nat.card_congr (IsOrientation.edgeEquiv hO)

/-- The simple support graph of an orientation `O` of a connected Serre graph `Γ` is connected. -/
theorem IsOrientation.connected_supportGraph (hO : Γ.IsOrientation O) (hConn : Γ.Connected) :
    (Γ.supportGraph O).Connected := by
  obtain ⟨⟨v₀⟩, hpre⟩ := Γ.connected_iff.mp hConn
  refine (SimpleGraph.connected_iff_exists_forall_reachable (Γ.supportGraph O)).mpr ⟨v₀, fun v ↦ ?_⟩
  obtain ⟨p⟩ := (Γ.preconnected_iff.mp hpre) v₀ v
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons b c _q e ih =>
    by_cases hbc : b = c
    · subst hbc; exact ih
    · have hadj : (Γ.supportGraph O).Adj b c := by
        rw [Γ.supportGraph_adj]
        refine ⟨hbc, ?_⟩
        by_cases he : e.1 ∈ O
        · exact Or.inl ⟨e.1, he, e.2.1, e.2.2⟩
        · exact Or.inr ⟨Γ.rev e.1, (hO.mem_rev_iff Γ e.1).mpr he,
            by rw [Γ.src_rev]; exact e.2.2, by rw [Γ.tgt_rev]; exact e.2.1⟩
      exact ih.trans hadj.reachable

/-- The simple support graph of an orientation `O` of a connected Serre graph `Γ` has `1`
connected component. -/
theorem IsOrientation.card_connectedComponent_supportGraph (hO : Γ.IsOrientation O)
    (hConn : Γ.Connected) :
    Nat.card (Γ.supportGraph O).ConnectedComponent = 1 := by
  have hc := IsOrientation.connected_supportGraph hO hConn
  have : Nonempty Γ.V := hc.nonempty
  refine Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun c₁ c₂ ↦ by
      induction c₁ using SimpleGraph.ConnectedComponent.ind with | h v₁ =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with | h v₂ =>
      exact SimpleGraph.ConnectedComponent.sound (hc.preconnected v₁ v₂)⟩,
     ⟨(Γ.supportGraph O).connectedComponentMk hc.nonempty.some⟩⟩

end Orientation

/-! ### Metric Cycle Embedding, Subspace, and Metric Jacobian Lattice -/

section MetricJacobian

variable (Γ : SerreGraph.{u, v}) (O : Set Γ.E) (ℓ : Γ.Edge → ℝ)

/-- The `√(ℓ e)`-scaled linear embedding `(O → ℝ) →ₗ[ℝ] EuclideanSpace ℝ O` sending
`x ↦ (√(ℓ (Γ.edge e.1)) * x e)_{e ∈ O}`. -/
noncomputable def metricCycleEmbed : (O → ℝ) →ₗ[ℝ] EuclideanSpace ℝ O where
  toFun x := WithLp.toLp 2 (fun e ↦ √(ℓ (Γ.edge e.1)) * x e)
  map_add' x y := by ext e; simp [mul_add]
  map_smul' r x := by ext e; simp; ring

/-- Definitional unfolding of `PaperLib.SerreGraph.metricCycleEmbed`. -/
theorem metricCycleEmbed_def :
    (metricCycleEmbed Γ O ℓ : (O → ℝ) → EuclideanSpace ℝ O) =
      fun x ↦ WithLp.toLp 2 (fun e ↦ √(ℓ (Γ.edge e.1)) * x e) := by rfl

/-- Coordinatewise evaluation of `PaperLib.SerreGraph.metricCycleEmbed`. -/
@[simp, grind =]
theorem metricCycleEmbed_apply (x : O → ℝ) (e : O) :
    metricCycleEmbed Γ O ℓ x e = √(ℓ (Γ.edge e.1)) * x e := by rfl

/-- When all edge lengths are strictly positive, `metricCycleEmbed` is injective. -/
theorem metricCycleEmbed_injective {Γ : SerreGraph.{u, v}} {O : Set Γ.E} {ℓ : Γ.Edge → ℝ}
    (hℓ : ∀ e, 0 < ℓ e) : Function.Injective (metricCycleEmbed Γ O ℓ) := by
  intro x y hxy
  ext e
  have he := congrArg (fun v : EuclideanSpace ℝ O ↦ v e) hxy
  simp only [metricCycleEmbed_apply] at he
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hℓ (Γ.edge e.1))).ne' he

/-- For nonnegative edge lengths on a finite orientation `O`, the Euclidean inner product of
`metricCycleEmbed` images is the length-weighted coordinate inner product. -/
theorem inner_metricCycleEmbed {Γ : SerreGraph.{u, v}} {O : Set Γ.E} [Fintype O]
    {ℓ : Γ.Edge → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) (x y : O → ℝ) :
    ⟪metricCycleEmbed Γ O ℓ x, metricCycleEmbed Γ O ℓ y⟫ =
      ∑ e : O, ℓ (Γ.edge e.1) * x e * y e := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [metricCycleEmbed_apply, RCLike.inner_apply, conj_trivial]
  calc (√(ℓ (Γ.edge e.1)) * y e) * (√(ℓ (Γ.edge e.1)) * x e)
      = (√(ℓ (Γ.edge e.1)) * √(ℓ (Γ.edge e.1))) * x e * y e := by ring
    _ = ℓ (Γ.edge e.1) * x e * y e := by rw [Real.mul_self_sqrt (hℓ (Γ.edge e.1))]

/-- The real metric cycle subspace `H₁(Γ, ℝ) ⊆ EuclideanSpace ℝ O` spanned by the length-scaled
integral cycles. -/
noncomputable def metricCycleSubspace : Submodule ℝ (EuclideanSpace ℝ O) :=
  Submodule.span ℝ (Set.range fun c : Γ.cycleLattice O ↦
    metricCycleEmbed Γ O ℓ (fun e ↦ (c.1 e : ℝ)))

/-- Definitional unfolding of `PaperLib.SerreGraph.metricCycleSubspace`. -/
theorem metricCycleSubspace_def :
    metricCycleSubspace Γ O ℓ = Submodule.span ℝ (Set.range fun c : Γ.cycleLattice O ↦
      metricCycleEmbed Γ O ℓ (fun e ↦ (c.1 e : ℝ))) := by rfl

/-- The integral metric Jacobian lattice `H₁(Γ, ℤ)` embedded as a `ℤ`-submodule of
`metricCycleSubspace Γ O ℓ`. -/
noncomputable def metricJacobianLattice : Submodule ℤ (metricCycleSubspace Γ O ℓ) :=
  Submodule.span ℤ (Set.range fun c : Γ.cycleLattice O ↦
    (⟨metricCycleEmbed Γ O ℓ (fun e ↦ (c.1 e : ℝ)),
      Submodule.subset_span ⟨c, rfl⟩⟩ : metricCycleSubspace Γ O ℓ))

/-- Definitional unfolding of `PaperLib.SerreGraph.metricJacobianLattice`. -/
theorem metricJacobianLattice_def :
    metricJacobianLattice Γ O ℓ = Submodule.span ℤ (Set.range fun c : Γ.cycleLattice O ↦
      (⟨metricCycleEmbed Γ O ℓ (fun e ↦ (c.1 e : ℝ)), by
        rw [metricCycleSubspace_def]
        exact Submodule.subset_span ⟨c, rfl⟩⟩ : metricCycleSubspace Γ O ℓ)) := by rfl

private noncomputable def cycleToMetric : Γ.cycleLattice O →ₗ[ℤ] metricCycleSubspace Γ O ℓ where
  toFun c := ⟨metricCycleEmbed Γ O ℓ (fun e ↦ (c.1 e : ℝ)), Submodule.subset_span ⟨c, rfl⟩⟩
  map_add' c₁ c₂ := Subtype.ext (PiLp.ext fun e ↦ by
    simp only [metricCycleEmbed_apply, Submodule.coe_add, Finsupp.coe_add, Pi.add_apply,
      Int.cast_add, PiLp.add_apply]
    ring)
  map_smul' k c := Subtype.ext (PiLp.ext fun e ↦ by
    simp only [RingHom.id_apply]
    change √(ℓ (Γ.edge e.1)) * ((k • c.1) e : ℝ) =
      (k • (metricCycleEmbed Γ O ℓ fun e ↦ (c.1 e : ℝ))) e
    rw [PiLp.smul_apply, zsmul_eq_mul, metricCycleEmbed_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Int.cast_mul]
    ring)

private lemma cycleToMetric_apply (c : Γ.cycleLattice O) :
    (cycleToMetric Γ O ℓ c : EuclideanSpace ℝ O) =
      metricCycleEmbed Γ O ℓ (fun e ↦ (c.1 e : ℝ)) := rfl

private lemma metricJacobianLattice_eq_range :
    metricJacobianLattice Γ O ℓ = LinearMap.range (cycleToMetric Γ O ℓ) := by
  rw [metricJacobianLattice_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro _ ⟨c, rfl⟩; exact Submodule.subset_span ⟨c, rfl⟩

private def scaledIntGrid : Submodule ℤ (EuclideanSpace ℝ O) where
  carrier := {x : EuclideanSpace ℝ O | ∀ e : O, ∃ m : ℤ, x e = √(ℓ (Γ.edge e.1)) * (m : ℝ)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy e
    obtain ⟨mx, hmx⟩ := hx e; obtain ⟨my, hmy⟩ := hy e
    exact ⟨mx + my, by simp [hmx, hmy]; ring⟩
  smul_mem' := by
    intro c x hx e
    obtain ⟨mx, hmx⟩ := hx e
    exact ⟨c * mx, by simp [hmx]; ring⟩

/-- The metric Jacobian lattice `metricJacobianLattice Γ O ℓ` has the discrete topology. -/
instance instDiscreteTopologyMetricJacobianLattice [Finite O] :
    DiscreteTopology (metricJacobianLattice Γ O ℓ) := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  let S : Finset O := Finset.univ.filter fun e : O ↦ 0 < √(ℓ (Γ.edge e.1))
  have hM : DiscreteTopology (scaledIntGrid Γ O ℓ) := by
    by_cases hS : S.Nonempty
    · let c₀ : ℝ := S.inf' hS fun e ↦ √(ℓ (Γ.edge e.1))
      have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hS).mpr fun e he ↦ (Finset.mem_filter.mp he).2
      refine DiscreteTopology.of_forall_le_norm hc₀ fun x hx ↦ ?_
      have hxne : (x : EuclideanSpace ℝ O) ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
      obtain ⟨e, he⟩ := Function.ne_iff.mp
        (fun h ↦ hxne (PiLp.ext fun i ↦ congrFun h i))
      obtain ⟨m, hm⟩ := x.2 e
      have hsq : 0 < √(ℓ (Γ.edge e.1)) := by
        rcases lt_or_ge 0 (√(ℓ (Γ.edge e.1))) with hpos | hle
        · exact hpos
        · exfalso; apply he
          have h0 : √(ℓ (Γ.edge e.1)) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
          change (x : EuclideanSpace ℝ O) e = 0; simp [hm, h0]
      have hm_ne : m ≠ 0 := by
        intro hm0; apply he; change (x : EuclideanSpace ℝ O) e = 0; simp [hm, hm0]
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have hc₀_le : c₀ ≤ √(ℓ (Γ.edge e.1)) :=
        Finset.inf'_le (fun e : O ↦ √(ℓ (Γ.edge e.1)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩)
      have hnorm_e : c₀ ≤ ‖(x : EuclideanSpace ℝ O) e‖ := by
        rw [hm, Real.norm_eq_abs, abs_mul, abs_of_pos hsq]
        calc c₀ = c₀ * 1 := (mul_one c₀).symm
          _ ≤ √(ℓ (Γ.edge e.1)) * |(m : ℝ)| := mul_le_mul hc₀_le hm1 zero_le_one hsq.le
      exact hnorm_e.trans
        ((PiLp.norm_apply_le (x : EuclideanSpace ℝ O) e).trans_eq (Submodule.norm_coe x).symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have : Subsingleton (scaledIntGrid Γ O ℓ) := by
        refine ⟨fun x y ↦ Subtype.ext (PiLp.ext fun e ↦ ?_)⟩
        have h0 : √(ℓ (Γ.edge e.1)) = 0 := by
          by_contra hne
          have hpos : 0 < √(ℓ (Γ.edge e.1)) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
          have hmem : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          rw [hS] at hmem; exact Finset.notMem_empty e hmem
        obtain ⟨mx, hmx⟩ := x.2 e; obtain ⟨my, hmy⟩ := y.2 e
        simp [hmx, hmy, h0]
      infer_instance
  have hle : (metricJacobianLattice Γ O ℓ).map
      ((metricCycleSubspace Γ O ℓ).subtype.restrictScalars ℤ) ≤ scaledIntGrid Γ O ℓ := by
    rw [Submodule.map_le_iff_le_comap, metricJacobianLattice_def, Submodule.span_le]
    rintro _ ⟨c, rfl⟩ e
    exact ⟨c.1 e, rfl⟩
  let φ : metricJacobianLattice Γ O ℓ → scaledIntGrid Γ O ℓ :=
    fun w ↦ ⟨(w.1 : EuclideanSpace ℝ O), hle (Submodule.mem_map_of_mem w.2)⟩
  exact DiscreteTopology.of_continuous_injective (f := φ)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    fun w₁ w₂ h ↦ Subtype.ext (Subtype.ext (congrArg
      (fun z : scaledIntGrid Γ O ℓ ↦ (z : EuclideanSpace ℝ O)) h))

/-- The metric Jacobian lattice `metricJacobianLattice Γ O ℓ` is a full `ℤ`-lattice in
`metricCycleSubspace Γ O ℓ`. -/
instance instIsZLatticeMetricJacobianLattice [Fintype O] :
    IsZLattice ℝ (metricJacobianLattice Γ O ℓ) where
  span_top := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hmap : Submodule.map (metricCycleSubspace Γ O ℓ).subtype
        (Submodule.span ℝ (metricJacobianLattice Γ O ℓ : Set (metricCycleSubspace Γ O ℓ))) =
        metricCycleSubspace Γ O ℓ := by
      rw [Submodule.map_span]
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨w, -, rfl⟩; exact w.2
      · conv_lhs => rw [metricCycleSubspace_def]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨c, rfl⟩
        exact Submodule.subset_span
          ⟨cycleToMetric Γ O ℓ c, by rw [metricJacobianLattice_eq_range]; exact ⟨c, rfl⟩, rfl⟩
    have hx' : (x : EuclideanSpace ℝ O) ∈ Submodule.map (metricCycleSubspace Γ O ℓ).subtype
        (Submodule.span ℝ (metricJacobianLattice Γ O ℓ : Set (metricCycleSubspace Γ O ℓ))) :=
      hmap.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx'
    rwa [← Subtype.ext hyx]

private noncomputable def cycleLatticeBasis {Γ : SerreGraph.{u, v}} {O F : Set Γ.E}
    (hF : Γ.IsSpanningForest O F) : Module.Basis ↥(O \ F) ℤ (Γ.cycleLattice O) :=
  (hF.cycleBasis ℤ).map (LinearEquiv.ofEq _ _ cycleLattice_def.symm)

private lemma cycleLatticeBasis_apply_chord {Γ : SerreGraph.{u, v}} {O F : Set Γ.E}
    (hF : Γ.IsSpanningForest O F) (c d : ↥(O \ F)) :
    (cycleLatticeBasis hF c).1 ⟨d.1, d.2.1⟩ = Finsupp.single c (1 : ℤ) d :=
  hF.cycleBasis_apply_chord (R := ℤ) c d

private noncomputable def forestMetricBasis {Γ : SerreGraph.{u, v}} {O F : Set Γ.E}
    (hF : Γ.IsSpanningForest O F) {ℓ : Γ.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    Module.Basis ↥(O \ F) ℝ (metricCycleSubspace Γ O ℓ) := by
  classical
  let b := cycleLatticeBasis hF
  let v : ↥(O \ F) → metricCycleSubspace Γ O ℓ := fun c ↦ cycleToMetric Γ O ℓ (b c)
  have hv_indep : LinearIndependent ℝ v := by
    refine linearIndependent_iff'.mpr fun s g hg d hd ↦ ?_
    have hsum : ∑ c ∈ s, g c • (v c : EuclideanSpace ℝ O) = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
        congrArg Subtype.val hg
    have hlin : ∑ c ∈ s, g c • (v c : EuclideanSpace ℝ O) =
        metricCycleEmbed Γ O ℓ (∑ c ∈ s, g c • fun e ↦ ((b c).1 e : ℝ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul]; rfl
    rw [hlin, ← map_zero (metricCycleEmbed Γ O ℓ)] at hsum
    have hzero := congrFun (metricCycleEmbed_injective hℓ hsum) ⟨d.1, d.2.1⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hzero
    have hchord : ∀ c ∈ s, ((b c).1 ⟨d.1, d.2.1⟩ : ℝ) = if c = d then 1 else 0 := fun c _ ↦ by
      rw [cycleLatticeBasis_apply_chord hF c d, Finsupp.single_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [hchord c hc]] at hzero
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hd, ↓reduceIte] at hzero
    exact hzero
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hsub : metricCycleSubspace Γ O ℓ ≤
        Submodule.map (metricCycleSubspace Γ O ℓ).subtype (Submodule.span ℝ (Set.range v)) := by
      conv_lhs => rw [metricCycleSubspace_def]
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have hc_eq := (b.linearCombination_repr c).symm
      have hc_span : cycleToMetric Γ O ℓ c ∈ Submodule.span ℝ (Set.range v) := by
        rw [hc_eq, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [map_sum]
        refine Submodule.sum_mem _ fun d _ ↦ ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
      exact ⟨cycleToMetric Γ O ℓ c, hc_span, rfl⟩
    intro x _
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hsub x.2)
    rwa [← Subtype.ext hyx]
  exact Module.Basis.mk hv_indep hv_span

private noncomputable def cycleToMetricEquiv {Γ : SerreGraph.{u, v}} {O : Set Γ.E}
    {ℓ : Γ.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    Γ.cycleLattice O ≃ₗ[ℤ] metricJacobianLattice Γ O ℓ := by
  refine LinearEquiv.ofBijective
    ((cycleToMetric Γ O ℓ).codRestrict (metricJacobianLattice Γ O ℓ) fun c ↦ by
      rw [metricJacobianLattice_eq_range]; exact ⟨c, rfl⟩) ⟨fun c₁ c₂ h ↦ ?_, fun w ↦ ?_⟩
  · have h1 := congrArg (fun x : metricJacobianLattice Γ O ℓ ↦ (x.1 : EuclideanSpace ℝ O)) h
    simp only [LinearMap.codRestrict_apply, cycleToMetric_apply] at h1
    have h2 := metricCycleEmbed_injective hℓ h1
    exact Subtype.ext (Finsupp.ext fun e ↦ Int.cast_injective (α := ℝ) (congrFun h2 e))
  · obtain ⟨c, hc⟩ := (metricJacobianLattice_eq_range Γ O ℓ ▸ w.2 :
      w.1 ∈ LinearMap.range (cycleToMetric Γ O ℓ))
    exact ⟨c, Subtype.ext hc⟩

private noncomputable def forestLatticeBasis {Γ : SerreGraph.{u, v}} {O F : Set Γ.E}
    (hF : Γ.IsSpanningForest O F) {ℓ : Γ.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    Module.Basis ↥(O \ F) ℤ (metricJacobianLattice Γ O ℓ) :=
  (cycleLatticeBasis hF).map (cycleToMetricEquiv hℓ)

private lemma forestLatticeBasis_apply {Γ : SerreGraph.{u, v}} {O F : Set Γ.E}
    (hF : Γ.IsSpanningForest O F) {ℓ : Γ.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) (c : ↥(O \ F)) :
    ((forestLatticeBasis hF hℓ c : metricCycleSubspace Γ O ℓ) : EuclideanSpace ℝ O) =
      metricCycleEmbed Γ O ℓ (fun e ↦ ((cycleLatticeBasis hF c).1 e : ℝ)) := rfl

/-- For a finite connected Serre graph `Γ` with orientation `O` and positive edge lengths `ℓ`,
the real dimension of `metricCycleSubspace Γ O ℓ` equals `PaperLib.HarmonicCover.genus Γ`. -/
theorem finrank_metricCycleSubspace {Γ : SerreGraph.{u, v}} [Finite Γ.V] {O : Set Γ.E} [Finite O]
    (hO : Γ.IsOrientation O) (hConn : Γ.Connected) {ℓ : Γ.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    Module.finrank ℝ (metricCycleSubspace Γ O ℓ) = PaperLib.HarmonicCover.genus Γ := by
  obtain ⟨F, hF⟩ := Γ.exists_spanningForest O
  have : Finite ↥(O \ F) := Set.Finite.to_subtype ((Set.toFinite O).subset Set.sdiff_subset)
  rw [Module.finrank_eq_nat_card_basis (forestMetricBasis hF hℓ)]
  have hforest := hF.card_add_card_connectedComponent
  rw [IsOrientation.card_connectedComponent_supportGraph hO hConn] at hforest
  have hchord := Set.ncard_sdiff_add_ncard_of_subset hF.subset (Set.toFinite O)
  simp only [Nat.card_coe_set_eq] at hforest ⊢
  rw [PaperLib.HarmonicCover.genus_def, ← IsOrientation.card_eq_card_edge hO, Nat.card_coe_set_eq]
  omega

end MetricJacobian

/-! ### The ABKS Volume Formula -/

section ABKS

private lemma orderEmb_eq_of_range_eq {α β : Type*} [Finite α] [LinearOrder α] [LinearOrder β]
    {f g : α ↪o β} (h : Set.range f = Set.range g) : f = g := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : (α ↪o β) → α → Finset β := fun h₀ x ↦ (Finset.univ.image h₀).filter (· < h₀ x)
  have hcard : ∀ (h₀ : α ↪o β) (x : α),
      (Finset.univ.filter (· < x)).card = (S h₀ x).card := fun h₀ x ↦ by
    refine Finset.card_nbij (fun y ↦ h₀ y) (fun y hy ↦ ?_) (fun _ _ _ _ heq ↦ h₀.injective heq)
      (fun z hz ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h₀.lt_iff_lt.mpr hy⟩)
    · dsimp only [S] at hz
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hz
      obtain ⟨⟨y, -, rfl⟩, hy⟩ := hz
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h₀.lt_iff_lt.mp hy⟩), rfl⟩
  have hlt_aux : ∀ {f₀ g₀ : α ↪o β}, Set.range f₀ = Set.range g₀ → ∀ x, ¬ f₀ x < g₀ x := by
    intro f₀ g₀ hfg x hlt
    have hmem_range : ∀ z : β, z ∈ Finset.univ.image f₀ ↔ z ∈ Finset.univ.image g₀ := fun z ↦ by
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using
        Set.ext_iff.mp hfg z
    have hsub : S f₀ x ⊂ S g₀ x := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
      · dsimp only [S] at hz ⊢
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨(hmem_range z).mp hz.1, hz.2.trans hlt⟩
      · have hfx : f₀ x ∈ S g₀ x := Finset.mem_filter.mpr
          ⟨(hmem_range (f₀ x)).mp (Finset.mem_image_of_mem _ (Finset.mem_univ x)), hlt⟩
        rw [← heq] at hfx
        exact (lt_irrefl (f₀ x)) (Finset.mem_filter.mp hfx).2
    have hlt_card := Finset.card_lt_card hsub
    rw [← hcard f₀ x, ← hcard g₀ x] at hlt_card
    exact lt_irrefl _ hlt_card
  ext x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_aux h x hlt
  · exact hlt_aux h.symm x hgt

private lemma supportGraph_reachable_iff_toGraph_restrict {Γ : SerreGraph.{u, v}} (T : Set Γ.E)
    (u v : Γ.V) :
    (Γ.supportGraph T).Reachable u v ↔ (Γ.toGraph.restrict (Γ.edge '' T)).Reachable u v := by
  have hadj : ∀ {a b : Γ.V}, a ≠ b →
      ((Γ.supportGraph T).Adj a b ↔ ∃ q, (Γ.toGraph.restrict (Γ.edge '' T)).IsLink q a b) := by
    intro a b hab
    rw [Γ.supportGraph_adj]
    simp only [hab, ne_eq, not_false_eq_true, true_and, Graph.restrict_isLink, Set.mem_image,
      Γ.toGraph_isLink]
    constructor
    · rintro (⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩)
      · exact ⟨Γ.edge e, ⟨e, he, rfl⟩, by rw [Γ.edgeEnds_edge]⟩
      · exact ⟨Γ.edge e, ⟨e, he, rfl⟩, by rw [Γ.edgeEnds_edge, Sym2.eq_swap]⟩
    · rintro ⟨q, ⟨e, he, rfl⟩, hlk⟩
      rw [Γ.edgeEnds_edge, Sym2.eq_iff] at hlk
      rcases hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e, he, h1, h2⟩
      · exact Or.inr ⟨e, he, h1, h2⟩
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hwalk : ∀ {a b : Γ.V}, (Γ.supportGraph T).Walk a b →
        (Γ.toGraph.restrict (Γ.edge '' T)).Reachable a b := by
      intro a b w
      induction w with
      | nil => exact Graph.Reachable.refl (by simp)
      | @cons a b c hab _ ih =>
        obtain ⟨q, hq⟩ := (hadj hab.ne).mp hab
        exact hq.reachable.trans ih
    exact hwalk p
  · obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp h
    have hwalk : ∀ {a b : Γ.V}, (Γ.toGraph.restrict (Γ.edge '' T)).Walk a b →
        (Γ.supportGraph T).Reachable a b := by
      intro a b w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons a b c q hq _ ih =>
        by_cases hab : a = b
        · subst hab; exact ih
        · exact ((hadj hab).mpr ⟨q, hq⟩).reachable.trans ih
    exact hwalk w

private lemma connected_toGraph_restrict_iff_card_connectedComponent {Γ : SerreGraph.{u, v}}
    (hConn : Γ.Connected) (T : Set Γ.E) :
    (Γ.toGraph.restrict (Γ.edge '' T)).Connected ↔
      Nat.card (Γ.supportGraph T).ConnectedComponent = 1 := by
  obtain ⟨⟨v₀⟩, _⟩ := Γ.connected_iff.mp hConn
  have : Nonempty Γ.V := ⟨v₀⟩
  rw [Graph.connected_iff_forall_reachable]
  constructor
  · rintro ⟨-, hr⟩
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun c₁ c₂ ↦ ?_⟩,
      ⟨(Γ.supportGraph T).connectedComponentMk v₀⟩⟩
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | h v₁ =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | h v₂ =>
    exact SimpleGraph.ConnectedComponent.sound
      ((supportGraph_reachable_iff_toGraph_restrict T v₁ v₂).mpr (hr (by simp) (by simp)))
  · intro hc
    obtain ⟨_u, _huniq⟩ := Nat.card_eq_one_iff_unique.mp hc
    refine ⟨⟨v₀, by simp⟩, fun x y _ _ ↦ ?_⟩
    exact (supportGraph_reachable_iff_toGraph_restrict T x y).mp
      (SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _))

private lemma isSpanningForest_of_card_connectedComponent_eq_one {Γ : SerreGraph.{u, v}}
    [Finite Γ.V] {O T : Set Γ.E} [Finite O] (hTO : T ⊆ O)
    (hTcard : Nat.card T + 1 = Nat.card Γ.V)
    (hc : Nat.card (Γ.supportGraph T).ConnectedComponent = 1) :
    Γ.IsSpanningForest O T := by
  classical
  have hTfin : T.Finite := (Set.toFinite O).subset hTO
  let H := Γ.supportGraph T
  obtain ⟨H', hH'le, hH'acyc, hH'reach⟩ := H.exists_isAcyclic_reachable_eq_le
  have hH'comp : Nat.card H'.ConnectedComponent = 1 := by
    change Nat.card H.ConnectedComponent = 1 at hc
    rw [← Nat.card_congr (H.connectedComponentEquivOfReachableEq hH'reach.symm), hc]
  have hH'card := hH'acyc.ncard_edgeSet_add_card_connectedComponent
  rw [hH'comp] at hH'card
  let T₀ : Set Γ.E := {e | e ∈ T ∧ Γ.src e ≠ Γ.tgt e}
  have hT₀sub : T₀ ⊆ T := fun _ h ↦ h.1
  have hHedge : H.edgeSet = (fun e ↦ s(Γ.src e, Γ.tgt e)) '' T₀ := Γ.supportGraph_edgeSet T
  have hle1 : H'.edgeSet.ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hH'le) (Set.toFinite H.edgeSet)
  have hle2 : H.edgeSet.ncard ≤ T₀.ncard := by
    rw [hHedge]; exact Set.ncard_image_le (hTfin.subset hT₀sub)
  have hle3 : T₀.ncard ≤ T.ncard := Set.ncard_le_ncard hT₀sub hTfin
  have hTncard : T.ncard = Nat.card T := (Nat.card_coe_set_eq T).symm
  have hT₀eq : T₀ = T :=
    Set.eq_of_subset_of_ncard_le hT₀sub (by omega) hTfin
  have hsrc : ∀ e ∈ T, Γ.src e ≠ Γ.tgt e := fun e he ↦
    ((Set.ext_iff.mp hT₀eq e).mpr he).2
  have hinj : Set.InjOn (fun e ↦ s(Γ.src e, Γ.tgt e)) T := by
    let f : Γ.E → Sym2 Γ.V := fun e ↦ s(Γ.src e, Γ.tgt e)
    have himg : (hTfin.toFinset.image f : Set (Sym2 Γ.V)) = H.edgeSet := by
      rw [Finset.coe_image, hTfin.coe_toFinset, hHedge, hT₀eq]
    have hcard_fin : (hTfin.toFinset.image f).card = hTfin.toFinset.card := by
      rw [← Set.ncard_coe_finset, himg, ← Set.ncard_coe_finset, hTfin.coe_toFinset]; omega
    have hf := Finset.card_image_iff.mp hcard_fin
    intro x hx y hy hxy
    exact hf (hTfin.mem_toFinset.mpr hx) (hTfin.mem_toFinset.mpr hy) hxy
  have hHeq : H' = H := by
    apply SimpleGraph.edgeSet_injective
    exact Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hH'le) (by omega)
      (Set.toFinite H.edgeSet)
  have hAcyc : H.IsAcyclic := hHeq ▸ hH'acyc
  have hHreach : H.Reachable = (Γ.supportGraph O).Reachable := by
    ext x y
    constructor
    · exact fun h ↦ h.mono (Γ.supportGraph_mono hTO)
    · intro _
      obtain ⟨_, _huniq⟩ := Nat.card_eq_one_iff_unique.mp hc
      exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  exact ⟨hTO, hsrc, hinj, hAcyc, hHreach⟩

private lemma mem_spanningTreeSets_iff_isSpanningForest {Γ : SerreGraph.{u, v}} [Finite Γ.V]
    [Finite Γ.E] {O : Set Γ.E} (hO : Γ.IsOrientation O) (hConn : Γ.Connected)
    {T : Set Γ.E} (hTO : T ⊆ O) :
    Γ.edge '' T ∈ Γ.toGraph.spanningTreeSets ↔ Γ.IsSpanningForest O T := by
  have hVfin : Finite V(Γ.toGraph) := by rw [Γ.vertexSet_toGraph]; exact Set.finite_univ.to_subtype
  have hEfin : Finite E(Γ.toGraph) := by
    rw [Γ.edgeSet_toGraph]
    have : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
    exact Set.finite_univ.to_subtype
  rw [Graph.mem_spanningTreeSets_iff_connected_and_ncard,
    connected_toGraph_restrict_iff_card_connectedComponent hConn]
  have hVcard : V(Γ.toGraph).ncard = Nat.card Γ.V := by rw [Γ.vertexSet_toGraph, Set.ncard_univ]
  have hTimg : (Γ.edge '' T).ncard = T.ncard :=
    ((IsOrientation.edge_bijOn hO).injOn.mono hTO).ncard_image
  rw [hVcard, hTimg]
  constructor
  · rintro ⟨_, hc, hcard⟩
    exact isSpanningForest_of_card_connectedComponent_eq_one hTO
      (by rwa [Nat.card_coe_set_eq]) hc
  · intro hT
    refine ⟨by simp, ?_, ?_⟩
    · obtain ⟨_u, _huniq⟩ := Nat.card_eq_one_iff_unique.mp
        (IsOrientation.card_connectedComponent_supportGraph hO hConn)
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun c₁ c₂ ↦ ?_⟩,
        ⟨(Γ.supportGraph T).connectedComponentMk (Γ.connected_iff.mp hConn).1.some⟩⟩
      induction c₁ using SimpleGraph.ConnectedComponent.ind with | h v₁ =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with | h v₂ =>
      exact SimpleGraph.ConnectedComponent.sound
        (hT.reachable_eq ▸ SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _))
    · have hforest := hT.card_add_card_connectedComponent
      rw [IsOrientation.card_connectedComponent_supportGraph hO hConn, Nat.card_coe_set_eq]
        at hforest
      exact hforest

private lemma card_sdiff_range_add_one {Γ : SerreGraph.{u, v}} [Finite Γ.V] {O F : Set Γ.E}
    [Finite O] (hO : Γ.IsOrientation O) (hConn : Γ.Connected) (hF : Γ.IsSpanningForest O F)
    (σ : ↥(O \ F) ↪ O) :
    Nat.card ↥(O \ Subtype.val '' Set.range σ) + 1 = Nat.card Γ.V := by
  let T : Set Γ.E := O \ Subtype.val '' Set.range σ
  have hS_sub : Subtype.val '' Set.range σ ⊆ O := by rintro _ ⟨e, -, rfl⟩; exact e.2
  have hS_card : (Subtype.val '' Set.range σ).ncard = (O \ F).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective
      (fun c : ↥(O \ F) ↦ ⟨(σ c).1, ⟨σ c, Set.mem_range_self c, rfl⟩⟩)
      ⟨fun c₁ c₂ h ↦ σ.injective (Subtype.ext (congrArg (fun x : ↥(Subtype.val '' Set.range σ) ↦
        x.1) h)),
       by rintro ⟨_, e, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩⟩).symm
  have hT_sum := Set.ncard_sdiff_add_ncard_of_subset hS_sub (Set.toFinite O)
  have hF_sum := Set.ncard_sdiff_add_ncard_of_subset hF.subset (Set.toFinite O)
  have hF_card := hF.card_add_card_connectedComponent
  rw [IsOrientation.card_connectedComponent_supportGraph hO hConn, Nat.card_coe_set_eq] at hF_card
  rw [Nat.card_coe_set_eq]
  change T.ncard + 1 = Nat.card Γ.V
  change T.ncard + (Subtype.val '' Set.range σ).ncard = O.ncard at hT_sum
  omega

private lemma det_chord_submatrix_sq_eq_one {Γ : SerreGraph.{u, v}} {O F : Set Γ.E}
    [Finite O] [Fintype ↥(O \ F)] [DecidableEq ↥(O \ F)] (hF : Γ.IsSpanningForest O F)
    {σ : ↥(O \ F) ↪ O} (hT : Γ.IsSpanningForest O (O \ Subtype.val '' Set.range σ)) :
    (((Matrix.of fun (c : ↥(O \ F)) (e : O) ↦ (cycleLatticeBasis hF c).1 e).submatrix
      id σ).det : ℝ) ^ 2 = 1 := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  let T : Set Γ.E := O \ Subtype.val '' Set.range σ
  have hT_iff : ∀ e : O, e.1 ∉ T ↔ e ∈ Set.range σ := fun e ↦ by
    simp only [T, Set.mem_sdiff, not_and, not_not, Set.mem_image, Set.mem_range]
    exact ⟨fun h ↦ by obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h e.2; exact ⟨c, Subtype.ext hc⟩,
      fun ⟨c, hc⟩ _ ↦ ⟨σ c, ⟨c, rfl⟩, congrArg (fun x : O ↦ x.1) hc⟩⟩
  let eσ : ↥(O \ F) ≃ ↥(O \ T) := Equiv.ofBijective
    (fun c ↦ ⟨(σ c).1, (σ c).2, (hT_iff (σ c)).mpr (Set.mem_range_self c)⟩)
    ⟨fun c₁ c₂ h ↦ σ.injective (Subtype.ext (congrArg (fun x : ↥(O \ T) ↦ x.1) h)),
     fun e ↦ by
       obtain ⟨c, hc⟩ := (hT_iff ⟨e.1, e.2.1⟩).mp e.2.2
       exact ⟨c, Subtype.ext (congrArg (fun x : O ↦ x.1) hc)⟩⟩
  let Φ : (↥(O \ F) → ℤ) ≃ₗ[ℤ] (↥(O \ F) → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ ↥(O \ F)).symm.trans
      ((cycleLatticeBasis hF).repr.symm.trans
        ((LinearEquiv.ofEq _ _ cycleLattice_def).trans
          ((hT.cycleEquiv ℤ).trans
            ((Finsupp.linearEquivFunOnFinite ℤ ℤ ↥(O \ T)).trans
              (LinearEquiv.funCongrLeft ℤ ℤ eσ)))))
  let M : Matrix ↥(O \ F) O ℤ :=
    Matrix.of fun (c : ↥(O \ F)) (e : O) ↦ (cycleLatticeBasis hF c).1 e
  have hΦ : LinearMap.toMatrix (Pi.basisFun ℤ ↥(O \ F)) (Pi.basisFun ℤ ↥(O \ F)) Φ.toLinearMap =
      (M.submatrix id σ)ᵀ := by
    ext d c
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearEquiv.coe_coe,
      Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    simp only [Φ, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, Pi.basisFun_apply]
    have hsingle : (Finsupp.linearEquivFunOnFinite ℤ ℤ ↥(O \ F)).symm (Pi.single c 1) =
        Finsupp.single c 1 := by
      ext x
      simp [Finsupp.single_apply]
    have hrepr : (cycleLatticeBasis hF).repr.symm (Finsupp.single c 1) =
        cycleLatticeBasis hF c := by
      rw [(cycleLatticeBasis hF).repr_symm_single c 1, one_smul]
    rw [hsingle, hrepr]
    change (hT.cycleEquiv ℤ (hF.cycleBasis ℤ c)) (eσ d) = M c (σ d)
    rw [hT.cycleEquiv_apply]
    rfl
  have hunit : IsUnit ((M.submatrix id σ)ᵀ).det := by
    rw [← hΦ]
    have hmul :
        LinearMap.toMatrix (Pi.basisFun ℤ ↥(O \ F)) (Pi.basisFun ℤ ↥(O \ F)) Φ.toLinearMap *
          LinearMap.toMatrix (Pi.basisFun ℤ ↥(O \ F)) (Pi.basisFun ℤ ↥(O \ F))
            Φ.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp]
      have hcomp : Φ.toLinearMap.comp Φ.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ Φ.apply_symm_apply x
      rw [hcomp, LinearMap.toMatrix_id]
    exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  rw [Matrix.det_transpose] at hunit
  rcases Int.isUnit_iff.mp hunit with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

private lemma det_chord_submatrix_eq_zero {Γ : SerreGraph.{u, v}} [Finite Γ.V] {O F : Set Γ.E}
    [Finite O] [Fintype ↥(O \ F)] [DecidableEq ↥(O \ F)] (hO : Γ.IsOrientation O)
    (hConn : Γ.Connected) (hF : Γ.IsSpanningForest O F) {σ : ↥(O \ F) ↪ O}
    (hge : 2 ≤ Nat.card (Γ.supportGraph (O \ Subtype.val '' Set.range σ)).ConnectedComponent) :
    ((Matrix.of fun (c : ↥(O \ F)) (e : O) ↦ (cycleLatticeBasis hF c).1 e).submatrix
      id σ).det = 0 := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  let T : Set Γ.E := O \ Subtype.val '' Set.range σ
  have hT_sub : T ⊆ O := Set.sdiff_subset
  have hT_card := card_sdiff_range_add_one hO hConn hF σ
  have hT_eq_card : Nat.card ↥(O \ Subtype.val '' Set.range σ) = Nat.card T := rfl
  have hfin_rank := Γ.finrank_ker_incidenceBoundary_add_card (O := T) (R := ℚ)
  have hge' : 2 ≤ Nat.card (Γ.supportGraph T).ConnectedComponent := hge
  have hpos : 0 < Module.finrank ℚ (Γ.incidenceBoundary T ℚ).ker := by omega
  obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.finrank_eq_zero.not.mp hpos.ne')
  let q_O : O →₀ ℚ := Finsupp.mapDomain (Set.inclusion hT_sub) q
  have hq_O_ker : Γ.incidenceBoundary O ℚ q_O = 0 := by
    rw [Γ.incidenceBoundary_mapDomain_inclusion hT_sub ℚ q]
    exact LinearMap.mem_ker.mp hq_mem
  have hq_O_ne : q_O ≠ 0 := fun h0 ↦ hq_ne
    (Finsupp.mapDomain_injective (Set.inclusion_injective hT_sub) (by simpa [q_O] using h0))
  have hq_O_chord : ∀ d : ↥(O \ F), q_O (σ d) = 0 := fun d ↦ by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨e, he⟩
    have heT : (σ d).1 ∈ T := by rw [← congrArg Subtype.val he]; exact e.2
    exact heT.2 ⟨σ d, Set.mem_range_self d, rfl⟩
  let D : ℕ := ∏ e ∈ q_O.support, (q_O e).den
  have hD_pos : 0 < D := Finset.prod_pos fun e _ ↦ (q_O e).den_pos
  have hD_dvd : ∀ e : O, (q_O e).den ∣ D := fun e ↦ by
    by_cases he : e ∈ q_O.support
    · exact Finset.dvd_prod_of_mem _ he
    · rw [Finsupp.notMem_support_iff.mp he, Rat.den_zero]; exact one_dvd D
  let z : O →₀ ℤ := q_O.mapRange
    (fun r : ℚ ↦ if _hr : r.den ∣ D then r.num * ((D / r.den : ℕ) : ℤ) else 0) (by simp)
  have hz_rat : z.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero = (D : ℚ) • q_O := by
    ext e
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, z, hD_dvd e, ↓reduceDIte]
    have hden : ((q_O e).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q_O e).den_nz
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hD_dvd e) hden]
    have hmul : (q_O e).num / ((q_O e).den : ℚ) = q_O e := Rat.num_div_den (q_O e)
    calc ((q_O e).num : ℚ) * ((D : ℚ) / ((q_O e).den : ℚ))
        = (D : ℚ) * ((q_O e).num / ((q_O e).den : ℚ)) := by ring
      _ = (D : ℚ) * q_O e := by rw [hmul]
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h0 := hz_rat; rw [hz0, Finsupp.mapRange_zero] at h0
    exact hq_O_ne ((smul_eq_zero.mp h0.symm).resolve_left (by exact_mod_cast hD_pos.ne'))
  have hz_mem : z ∈ Γ.cycleLattice O := by
    rw [mem_cycleLattice_iff]
    have hmap : (Γ.incidenceBoundary O ℤ z).mapRange (Int.cast : ℤ → ℚ) Int.cast_zero = 0 := by
      rw [← Γ.incidenceBoundary_mapRange_intCast O z, hz_rat, map_smul, hq_O_ker, smul_zero]
    ext v
    exact Int.cast_injective (α := ℚ) (by simpa using Finsupp.ext_iff.mp hmap v)
  have hz_chord : ∀ d : ↥(O \ F), z (σ d) = 0 := fun d ↦ by
    simp [z, hq_O_chord d]
  let u : ↥(O \ F) → ℤ := fun c ↦ (cycleLatticeBasis hF).repr ⟨z, hz_mem⟩ c
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hz_ne
    have hrepr := (cycleLatticeBasis hF).sum_repr ⟨z, hz_mem⟩
    have hzero : ∑ c : ↥(O \ F), u c • cycleLatticeBasis hF c = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [u, congrFun hu0 c]
    rw [hzero] at hrepr
    exact congrArg Subtype.val hrepr.symm
  let A : Matrix ↥(O \ F) ↥(O \ F) ℤ :=
    (Matrix.of fun (c : ↥(O \ F)) (e : O) ↦ (cycleLatticeBasis hF c).1 e).submatrix id σ
  have hAu : Aᵀ *ᵥ u = 0 := by
    ext d
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Pi.zero_apply, A]
    have hsum_val : (∑ c : ↥(O \ F), u c • cycleLatticeBasis hF c : Γ.cycleLattice O).1 (σ d) =
        ∑ c : ↥(O \ F), u c * (cycleLatticeBasis hF c).1 (σ d) := by
      rw [Submodule.coe_sum]
      change (Finsupp.applyAddHom (σ d)) (∑ c : ↥(O \ F), u c • cycleLatticeBasis hF c :
          O →₀ ℤ) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change (u c • (cycleLatticeBasis hF c).1) (σ d) = _
      rw [Finsupp.smul_apply, smul_eq_mul]
    have hrepr := congrArg (fun x : Γ.cycleLattice O ↦ x.1 (σ d))
      ((cycleLatticeBasis hF).sum_repr ⟨z, hz_mem⟩)
    change (∑ c : ↥(O \ F), u c • cycleLatticeBasis hF c : Γ.cycleLattice O).1 (σ d) = z (σ d)
      at hrepr
    rw [hsum_val, hz_chord d] at hrepr
    rw [← hrepr]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hdet_u : Aᵀ.det • u = 0 := by
    calc Aᵀ.det • u = (Aᵀ.adjugate * Aᵀ) *ᵥ u := by
          rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = Aᵀ.adjugate *ᵥ (Aᵀ *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hAu, Matrix.mulVec_zero]
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hu_ne
  rw [← Matrix.det_transpose A]
  exact (mul_eq_zero.mp (congrFun hdet_u c)).resolve_right hc

/-- Evaluating `jacobianPoly Γ` mapped into `ℝ` at `ℓ : Γ.Edge → ℝ` equals the spanning-tree
complementary length product sum. -/
theorem eval_map_jacobianPoly (Γ : SerreGraph.{u, v}) [Finite Γ.E] (ℓ : Γ.Edge → ℝ) :
    MvPolynomial.eval ℓ ((jacobianPoly Γ).map (Int.castRingHom ℝ)) =
      ∑ᶠ T ∈ Γ.toGraph.spanningTreeSets, ∏ᶠ e ∈ Set.univ \ T, ℓ e := by
  classical
  have hEfin : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  have hEGfin : Finite E(Γ.toGraph) := by rw [Γ.edgeSet_toGraph]; exact Set.finite_univ.to_subtype
  rw [jacobianPoly_def,
    finsum_mem_eq_finite_toFinset_sum _ Γ.toGraph.finite_spanningTreeSets,
    finsum_mem_eq_finite_toFinset_sum _ Γ.toGraph.finite_spanningTreeSets,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite (Set.univ \ T)),
    finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite (Set.univ \ T)),
    map_prod, map_prod]
  exact Finset.prod_congr rfl fun e _ ↦ by simp

/-- **ABKS Volume Formula (spanning-tree sum form):** for any finite connected Serre graph `Γ`,
orientation `O`, and positive edge lengths `ℓ : Γ.Edge → ℝ`, the squared covolume of
`metricJacobianLattice Γ O ℓ` equals `∑_{T ∈ 𝓣(Γ)} ∏_{e ∉ T} ℓ(e)`. -/
theorem abks_covolume_sq_eq_finsum (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {O : Set Γ.E} [Fintype O] (hO : Γ.IsOrientation O) (hConn : Γ.Connected)
    {ℓ : Γ.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    ZLattice.covolume (metricJacobianLattice Γ O ℓ) ^ 2 =
      ∑ᶠ T ∈ Γ.toGraph.spanningTreeSets, ∏ᶠ e ∈ Set.univ \ T, ℓ e := by
  classical
  obtain ⟨F, hF⟩ := Γ.exists_spanningForest O
  let chords := ↥(O \ F)
  let _ : LinearOrder chords := LinearOrder.lift' (Fintype.equivFin chords) (Equiv.injective _)
  let _ : LinearOrder O := LinearOrder.lift' (Fintype.equivFin O) (Equiv.injective _)
  let b_lat := forestLatticeBasis hF hℓ
  rw [ZLattice.covolume_sq_eq_det_gram (metricJacobianLattice Γ O ℓ) b_lat]
  let B_int : Matrix chords O ℤ := Matrix.of fun c e ↦ (cycleLatticeBasis hF c).1 e
  let B_scaled : Matrix chords O ℝ := Matrix.of fun c e ↦ √(ℓ (Γ.edge e.1)) * (B_int c e : ℝ)
  have hgram : (Matrix.gram ℝ fun c ↦ (b_lat c : metricCycleSubspace Γ O ℓ)) =
      B_scaled * B_scaledᵀ := by
    ext i j
    rw [Matrix.gram_apply, Submodule.coe_inner, forestLatticeBasis_apply, forestLatticeBasis_apply,
      inner_metricCycleEmbed (fun e ↦ (hℓ e).le), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [B_scaled, B_int, Matrix.transpose_apply, Matrix.of_apply]
    have hsq : √(ℓ (Γ.edge e.1)) * √(ℓ (Γ.edge e.1)) = ℓ (Γ.edge e.1) :=
      Real.mul_self_sqrt (hℓ (Γ.edge e.1)).le
    calc ℓ (Γ.edge e.1) * ((cycleLatticeBasis hF i).1 e : ℝ) *
          ((cycleLatticeBasis hF j).1 e : ℝ)
        = (√(ℓ (Γ.edge e.1)) * √(ℓ (Γ.edge e.1))) *
            ((cycleLatticeBasis hF i).1 e : ℝ) * ((cycleLatticeBasis hF j).1 e : ℝ) := by rw [hsq]
      _ = (√(ℓ (Γ.edge e.1)) * ((cycleLatticeBasis hF i).1 e : ℝ)) *
            (√(ℓ (Γ.edge e.1)) * ((cycleLatticeBasis hF j).1 e : ℝ)) := by ring
  rw [hgram]
  have hcb := Matrix.det_mul_eq_sum_orderEmb B_scaled B_scaledᵀ
  rw [show (B_scaled * B_scaledᵀ).det =
      ∑ e : chords ↪o O, (B_scaled.submatrix id e).det * (B_scaledᵀ.submatrix e id).det from by
    convert hcb]
  let T_of : (chords ↪o O) → Set Γ.E := fun σ ↦ O \ Subtype.val '' Set.range σ
  have hterm : ∀ σ : chords ↪o O,
      (B_scaled.submatrix id σ).det * (B_scaledᵀ.submatrix σ id).det =
        if Nat.card (Γ.supportGraph (T_of σ)).ConnectedComponent = 1
          then ∏ᶠ e ∈ Set.univ \ (Γ.edge '' T_of σ), ℓ e else 0 := by
    intro σ
    have htrans : (B_scaledᵀ.submatrix σ id).det = (B_scaled.submatrix id σ).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
    rw [htrans, ← sq]
    let D_σ : Matrix chords chords ℝ := Matrix.diagonal fun d ↦ √(ℓ (Γ.edge (σ d).1))
    have hfac : B_scaled.submatrix id σ =
        ((B_int.submatrix id σ).map (Int.cast : ℤ → ℝ)) * D_σ := by
      ext c d
      simp [B_scaled, D_σ, Matrix.mul_diagonal, mul_comm]
    have hdet_sq : (B_scaled.submatrix id σ).det ^ 2 =
        ((B_int.submatrix id σ).det : ℝ) ^ 2 * ∏ d : chords, ℓ (Γ.edge (σ d).1) := by
      have hmap : (B_int.submatrix id σ).map (Int.cast : ℤ → ℝ) =
          (Int.castRingHom ℝ).mapMatrix (B_int.submatrix id σ) := rfl
      rw [hfac, Matrix.det_mul, hmap, ← RingHom.map_det, Matrix.det_diagonal,
        mul_pow, ← Finset.prod_pow]
      simp only [eq_intCast]
      congr 1
      refine Finset.prod_congr rfl fun d _ ↦ Real.sq_sqrt (hℓ (Γ.edge (σ d).1)).le
    have hprod_eq : (∏ d : chords, ℓ (Γ.edge (σ d).1)) =
        ∏ᶠ e ∈ Set.univ \ (Γ.edge '' T_of σ), ℓ e := by
      have himg : (fun d : chords ↦ Γ.edge (σ d).1) '' Set.univ =
          Set.univ \ (Γ.edge '' T_of σ) := by
        ext q
        simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_sdiff, T_of]
        constructor
        · rintro ⟨d, rfl⟩ ⟨e, ⟨heO, henot⟩, heq⟩
          exact henot ⟨σ d, Set.mem_range_self d,
            ((IsOrientation.edge_bijOn hO).injOn heO (σ d).2 heq).symm⟩
        · intro hnot
          obtain ⟨e, heO, rfl⟩ := (IsOrientation.edge_bijOn hO).surjOn (Set.mem_univ q)
          by_cases he : e ∈ Subtype.val '' Set.range σ
          · obtain ⟨e', ⟨d, rfl⟩, rfl⟩ := he; exact ⟨d, rfl⟩
          · exact False.elim (hnot ⟨e, ⟨heO, he⟩, rfl⟩)
      have hinj : Function.Injective (fun d : chords ↦ Γ.edge (σ d).1) := fun d₁ d₂ h ↦
        σ.injective (Subtype.ext ((IsOrientation.edge_bijOn hO).injOn (σ d₁).2 (σ d₂).2 h))
      have hfin_diff : (Set.univ \ Γ.edge '' T_of σ).Finite := Set.toFinite _
      rw [finprod_mem_eq_finite_toFinset_prod _ hfin_diff]
      exact Finset.prod_nbij (fun d : chords ↦ Γ.edge (σ d).1)
        (fun d _ ↦ hfin_diff.mem_toFinset.mpr (himg ▸ ⟨d, Set.mem_univ d, rfl⟩))
        (fun _ _ _ _ h ↦ hinj h)
        (fun q hq ↦ by
          obtain ⟨d, -, rfl⟩ := himg ▸ hfin_diff.mem_toFinset.mp hq
          exact ⟨d, Finset.mem_univ d, rfl⟩)
        fun _ _ ↦ rfl
    rw [hdet_sq, hprod_eq]
    by_cases hc : Nat.card (Γ.supportGraph (T_of σ)).ConnectedComponent = 1
    · simp only [hc, ↓reduceIte]
      have hT_card := card_sdiff_range_add_one hO hConn hF σ.toEmbedding
      have hT : Γ.IsSpanningForest O (T_of σ) :=
        isSpanningForest_of_card_connectedComponent_eq_one Set.sdiff_subset hT_card hc
      have h1 : ((B_int.submatrix id σ).det : ℝ) ^ 2 = 1 :=
        det_chord_submatrix_sq_eq_one hF (σ := σ.toEmbedding) hT
      rw [h1, one_mul]
    · simp only [hc, ↓reduceIte]
      have : Nonempty Γ.V := (Γ.connected_iff.mp hConn).1
      have hpos : 1 ≤ Nat.card (Γ.supportGraph (T_of σ)).ConnectedComponent := Nat.card_pos
      have hge : 2 ≤ Nat.card (Γ.supportGraph (T_of σ)).ConnectedComponent := by omega
      have h0 : (B_int.submatrix id σ).det = 0 :=
        det_chord_submatrix_eq_zero hO hConn hF (σ := σ.toEmbedding) hge
      rw [show ((B_int.submatrix id σ).det : ℝ) = 0 by exact_mod_cast h0]
      simp
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.sum_filter]
  have hEfin : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  have hEGfin : Finite E(Γ.toGraph) := by rw [Γ.edgeSet_toGraph]; exact Set.finite_univ.to_subtype
  rw [finsum_mem_eq_finite_toFinset_sum _ Γ.toGraph.finite_spanningTreeSets]
  refine Finset.sum_nbij (fun σ ↦ Γ.edge '' T_of σ) (fun σ hσ ↦ ?_) (fun σ₁ _h₁ σ₂ _h₂ h ↦ ?_)
    (fun T' hT' ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Γ.toGraph.finite_spanningTreeSets.mem_toFinset,
      mem_spanningTreeSets_iff_isSpanningForest hO hConn Set.sdiff_subset]
    exact isSpanningForest_of_card_connectedComponent_eq_one Set.sdiff_subset
      (card_sdiff_range_add_one hO hConn hF σ.toEmbedding) (Finset.mem_filter.mp hσ).2
  · apply orderEmb_eq_of_range_eq
    have hT_eq : T_of σ₁ = T_of σ₂ :=
      ((IsOrientation.edge_bijOn hO).injOn.image_eq_image_iff Set.sdiff_subset Set.sdiff_subset).mp
        h
    have hcompl : ∀ σ : chords ↪o O, O \ T_of σ = Subtype.val '' Set.range σ := fun σ ↦ by
      ext e; simp only [T_of, Set.mem_sdiff, not_and, not_not, Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨he, h'⟩ ↦ h' he, fun ⟨e', he', heq⟩ ↦ ⟨heq ▸ e'.2, fun _ ↦ ⟨e', he', heq⟩⟩⟩
    have hS_eq := (hcompl σ₁).symm.trans (hT_eq ▸ hcompl σ₂)
    ext e
    have hmem := Set.ext_iff.mp hS_eq e.1
    simp only [Set.mem_image, Set.mem_range] at hmem
    exact ⟨fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, ⟨d, rfl⟩, hx⟩ := hmem.mp ⟨σ₁ y, ⟨y, rfl⟩, hy ▸ rfl⟩
        exact ⟨d, Subtype.ext hx⟩,
      fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, ⟨d, rfl⟩, hx⟩ := hmem.mpr ⟨σ₂ y, ⟨y, rfl⟩, hy ▸ rfl⟩
        exact ⟨d, Subtype.ext hx⟩⟩
  · rw [Finset.mem_coe, Γ.toGraph.finite_spanningTreeSets.mem_toFinset] at hT'
    let T : Set Γ.E := O ∩ Γ.edge ⁻¹' T'
    have hTO : T ⊆ O := Set.inter_subset_left
    have hTimg : Γ.edge '' T = T' := by
      ext q
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, T]
      refine ⟨fun ⟨_e, ⟨_, heT'⟩, heq⟩ ↦ heq ▸ heT', fun hq ↦ ?_⟩
      obtain ⟨e, heO, rfl⟩ := (IsOrientation.edge_bijOn hO).surjOn (Set.mem_univ q)
      exact ⟨e, ⟨heO, hq⟩, rfl⟩
    have hT : Γ.IsSpanningForest O T :=
      (mem_spanningTreeSets_iff_isSpanningForest hO hConn hTO).mp (hTimg.symm ▸ hT')
    have hF_sum := Set.ncard_sdiff_add_ncard_of_subset hF.subset (Set.toFinite O)
    have hT_sum := Set.ncard_sdiff_add_ncard_of_subset hT.subset (Set.toFinite O)
    have hF_card := hF.card_add_card_connectedComponent
    have hT_card := hT.card_add_card_connectedComponent
    rw [IsOrientation.card_connectedComponent_supportGraph hO hConn] at hF_card hT_card
    simp only [Nat.card_coe_set_eq] at hF_card hT_card
    have hSfin : {e : O | e.1 ∈ O \ T}.Finite := Set.toFinite _
    let S : Finset O := hSfin.toFinset
    have hScard : S.card = Fintype.card chords := by
      rw [← Set.ncard_coe_finset, hSfin.coe_toFinset]
      have heqv : {e : O | e.1 ∈ O \ T} ≃ ↥(O \ T) :=
        ⟨fun e ↦ ⟨e.1.1, e.2⟩, fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Nat.card_coe_set_eq, Nat.card_congr heqv, Nat.card_coe_set_eq,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      omega
    let σ : chords ↪o O :=
      RelEmbedding.trans (Fintype.orderIsoFinOfCardEq chords hScard.symm).symm.toOrderEmbedding
        (S.orderEmbOfFin rfl)
    have hTσ : T_of σ = T := by
      have hrange : Set.range σ = (S : Set O) := by
        ext x
        simp only [σ, Set.mem_range, Finset.mem_coe]
        constructor
        · rintro ⟨c, rfl⟩
          exact Finset.orderEmbOfFin_mem S rfl _
        · intro hx
          obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨x, hx⟩
          exact ⟨(Fintype.orderIsoFinOfCardEq chords hScard.symm) i,
            by simpa [RelEmbedding.trans_apply] using Subtype.ext_iff.mp hi⟩
      have hmem : ∀ x : O, x ∈ Set.range σ ↔ x.1 ∈ O \ T := fun x ↦ by
        rw [hrange, Finset.mem_coe]; exact hSfin.mem_toFinset
      ext e
      simp only [T_of, Set.mem_sdiff, Set.mem_image]
      refine ⟨fun ⟨heO, hnot⟩ ↦ by_contra fun heT ↦ ?_,
        fun heT ↦ ⟨hTO heT, ?_⟩⟩
      · exact hnot ⟨⟨e, heO⟩, (hmem ⟨e, heO⟩).mpr ⟨heO, heT⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ((hmem x).mp hx).2 heT
    refine ⟨σ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
      by dsimp only; rw [hTσ, hTimg]⟩
    rw [hTσ, ← connected_toGraph_restrict_iff_card_connectedComponent hConn, hTimg]
    exact (Graph.mem_spanningTreeSets_iff_connected_and_ncard.mp hT').2.1

/-- **ABKS Volume Formula (An--Baker--Kuperberg--Shokrieh, Theorem 5.2):** for any finite connected
Serre graph `Γ`, orientation `O`, and positive edge lengths `ℓ : Γ.Edge → ℝ`, the squared covolume
of the metric Jacobian lattice equals
`MvPolynomial.eval ℓ ((jacobianPoly Γ).map (Int.castRingHom ℝ))`. -/
theorem abks_covolume_sq_eq_eval_jacobianPoly (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {O : Set Γ.E} [Fintype O] (hO : Γ.IsOrientation O) (hConn : Γ.Connected)
    {ℓ : Γ.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    ZLattice.covolume (metricJacobianLattice Γ O ℓ) ^ 2 =
      MvPolynomial.eval ℓ ((jacobianPoly Γ).map (Int.castRingHom ℝ)) :=
  (abks_covolume_sq_eq_finsum Γ hO hConn hℓ).trans (eval_map_jacobianPoly Γ ℓ).symm

end ABKS

/-! ### Concrete Examples -/

section Examples

/-- A rose on a `Fintype` petal type has a `Fintype` dart set. -/
local instance instFintypeRoseDartMetricVol (α : Type*) [Fintype α] : Fintype (rose α).E :=
  inferInstanceAs (Fintype (α × Bool))

/-- A rose on a finite petal type has finitely many darts. -/
local instance instFiniteRoseDartMetricVol (α : Type*) [Finite α] : Finite (rose α).E :=
  inferInstanceAs (Finite (α × Bool))

private theorem rose_unit_metric_jacobian_witness {ℓ : (rose Unit).Edge → ℝ}
    (hℓ : ∀ e, 0 < ℓ e) :
    let e₀ := (rose Unit).edge ((), true)
    (rose Unit).IsOrientation {e | e.2 = true} ∧
      Module.finrank ℝ (metricCycleSubspace (rose Unit) {e | e.2 = true} ℓ) = 1 ∧
      ZLattice.covolume (metricJacobianLattice (rose Unit) {e | e.2 = true} ℓ) ^ 2 = ℓ e₀ := by
  intro e₀
  have hO : (rose Unit).IsOrientation {e | e.2 = true} := rose_isOrientation Unit
  have hConn : (rose Unit).Connected := rose_connected Unit
  have hpoly := jacobianPoly_rose_unit
  have hgenus : PaperLib.HarmonicCover.genus (rose Unit) = 1 := by
    rw [PaperLib.HarmonicCover.genus_def]
    have hE : Nat.card (rose Unit).Edge = 1 := by
      rw [← IsOrientation.card_eq_card_edge hO, Nat.card_eq_fintype_card]
      let eqv : ↥({e : (rose Unit).E | e.2 = true}) ≃ Unit :=
        { toFun := fun e ↦ e.1.1
          invFun := fun u ↦ ⟨(u, true), rfl⟩
          left_inv := fun ⟨⟨⟨⟩, b⟩, hb⟩ ↦ by
            have hb' : b = true := hb
            subst hb'; rfl
          right_inv := fun ⟨⟩ ↦ rfl }
      exact Fintype.card_congr eqv
    have hV : Nat.card (rose Unit).V = 1 := Nat.card_unique
    rw [hE, hV]
  refine ⟨hO, ?_, ?_⟩
  · rw [finrank_metricCycleSubspace hO hConn hℓ, hgenus]
  · rw [abks_covolume_sq_eq_eval_jacobianPoly (rose Unit) hO hConn hℓ, hpoly,
      MvPolynomial.map_X, MvPolynomial.eval_X]

/-- The real metric cycle subspace of `rose Unit` with positive edge lengths has dimension `1`. -/
theorem finrank_metricCycleSubspace_rose_unit {ℓ : (rose Unit).Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    Module.finrank ℝ (metricCycleSubspace (rose Unit) {e | e.2 = true} ℓ) = 1 :=
  (rose_unit_metric_jacobian_witness hℓ).2.1

/-- The squared covolume of the metric Jacobian lattice of `rose Unit` equals `ℓ e₀`. -/
theorem abks_covolume_sq_rose_unit {ℓ : (rose Unit).Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    ZLattice.covolume (metricJacobianLattice (rose Unit) {e | e.2 = true} ℓ) ^ 2 =
      ℓ ((rose Unit).edge ((), true)) :=
  (rose_unit_metric_jacobian_witness hℓ).2.2

private theorem thetaGraph_metric_jacobian_witness {ℓ : thetaGraph.Edge → ℝ}
    (hℓ : ∀ e, 0 < ℓ e) :
    let e₀ := thetaGraph.edge (0, false)
    let e₁ := thetaGraph.edge (1, false)
    let e₂ := thetaGraph.edge (2, false)
    thetaGraph.IsOrientation {e | e.2 = false} ∧
      Module.finrank ℝ (metricCycleSubspace thetaGraph {e | e.2 = false} ℓ) = 2 ∧
      ZLattice.covolume (metricJacobianLattice thetaGraph {e | e.2 = false} ℓ) ^ 2 =
        ℓ e₀ * ℓ e₁ + ℓ e₀ * ℓ e₂ + ℓ e₁ * ℓ e₂ := by
  intro e₀ e₁ e₂
  have hO : thetaGraph.IsOrientation {e | e.2 = false} := by
    rw [thetaGraph.isOrientation_iff]
    intro ⟨i, b⟩
    rw [thetaGraph_rev]
    cases b
    · exact ⟨fun _ h ↦ Bool.noConfusion h, fun _ ↦ rfl⟩
    · exact ⟨fun h _ ↦ Bool.noConfusion h, fun h ↦ False.elim (h rfl)⟩
  have hConn : thetaGraph.Connected := thetaGraph_connected
  have hpoly := jacobianPoly_thetaGraph
  have hgenus : PaperLib.HarmonicCover.genus thetaGraph = 2 := by
    rw [PaperLib.HarmonicCover.genus_def]
    have hE : Nat.card thetaGraph.Edge = 3 := by
      rw [← IsOrientation.card_eq_card_edge hO, Nat.card_eq_fintype_card]
      let eqv : ↥({e : thetaGraph.E | e.2 = false}) ≃ Fin 3 :=
        { toFun := fun e ↦ e.1.1
          invFun := fun i ↦ ⟨(i, false), rfl⟩
          left_inv := fun ⟨⟨i, b⟩, hb⟩ ↦ by
            have hb' : b = false := hb
            subst hb'; rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.card_congr eqv).trans (Fintype.card_fin 3)
    have hV : Nat.card thetaGraph.V = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
    rw [hE, hV]
  refine ⟨hO, ?_, ?_⟩
  · rw [finrank_metricCycleSubspace hO hConn hℓ, hgenus]
  · rw [abks_covolume_sq_eq_eval_jacobianPoly thetaGraph hO hConn hℓ, hpoly]
    simp only [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
    rfl

/-- The real metric cycle subspace of `thetaGraph` with positive edge lengths has dimension `2`. -/
theorem finrank_metricCycleSubspace_thetaGraph {ℓ : thetaGraph.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    Module.finrank ℝ (metricCycleSubspace thetaGraph {e | e.2 = false} ℓ) = 2 :=
  (thetaGraph_metric_jacobian_witness hℓ).2.1

/-- The squared covolume of the metric Jacobian lattice of `thetaGraph` equals
`ℓ e₀ * ℓ e₁ + ℓ e₀ * ℓ e₂ + ℓ e₁ * ℓ e₂`. -/
theorem abks_covolume_sq_thetaGraph {ℓ : thetaGraph.Edge → ℝ} (hℓ : ∀ e, 0 < ℓ e) :
    let e₀ := thetaGraph.edge (0, false)
    let e₁ := thetaGraph.edge (1, false)
    let e₂ := thetaGraph.edge (2, false)
    ZLattice.covolume (metricJacobianLattice thetaGraph {e | e.2 = false} ℓ) ^ 2 =
      ℓ e₀ * ℓ e₁ + ℓ e₀ * ℓ e₂ + ℓ e₁ * ℓ e₂ :=
  (thetaGraph_metric_jacobian_witness hℓ).2.2

end Examples

end PaperLib.SerreGraph
