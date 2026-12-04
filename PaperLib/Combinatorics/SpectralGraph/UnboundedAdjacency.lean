module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.CommonCoreResolvent
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Unbounded Adjacency Operators and Root Spectral Measures on Locally Finite Graphs

Finitely supported core `finitelySupportedSpan`, canonical basis vectors `lpBasisVec`, formal
adjacency operator `adjFormalDiff`, unbounded symmetric adjacency operator `adjOpPMap`,
bounded-degree continuous linear extension `adjOpCLMOfBddDegree`, unitary equivalence
`isoUnitaryEquiv` induced by graph isomorphisms, root spectral measures `rootSpectralMeasure`,
resolvent identities, finite-graph trace-to-root spectral measure bridge, and strong-resolvent
convergence of root spectral measures on locally finite simple graphs.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace Topology

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. Finitely Supported Core and Basis Vectors in Complex `ℓ²(V)` -/

/-- The subspace of finitely supported sequences in `lp (fun _ : V ↦ ℂ) 2`. -/
def finitelySupportedSpan (V : Type*) : Submodule ℂ (lp (fun _ : V ↦ ℂ) 2) where
  carrier := {f : lp (fun _ : V ↦ ℂ) 2 | (Function.support (f : V → ℂ)).Finite}
  zero_mem' := by
    change (Function.support (0 : V → ℂ)).Finite
    simp
  add_mem' {f g} hf hg := by
    change (Function.support ((f + g : lp (fun _ : V ↦ ℂ) 2) : V → ℂ)).Finite
    refine (hf.union hg).subset ?_
    intro x hx
    simp only [Set.mem_union, Function.mem_support, ne_eq, lp.coeFn_add, Pi.add_apply] at hx ⊢
    by_contra h
    push Not at h
    exact hx (by simp [h.1, h.2])
  smul_mem' c {f} hf := by
    change (Function.support ((c • f : lp (fun _ : V ↦ ℂ) 2) : V → ℂ)).Finite
    refine hf.subset ?_
    intro x hx
    simp only [Function.mem_support, ne_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢
    intro h0
    exact hx (by simp [h0])

theorem finitelySupportedSpan_def (V : Type*) :
    (finitelySupportedSpan V : Set (lp (fun _ : V ↦ ℂ) 2)) =
      {f : lp (fun _ : V ↦ ℂ) 2 | (Function.support (f : V → ℂ)).Finite} := by rfl

@[simp]
theorem mem_finitelySupportedSpan_iff (f : lp (fun _ : V ↦ ℂ) 2) :
    f ∈ finitelySupportedSpan V ↔ (Function.support (f : V → ℂ)).Finite := by rfl

theorem single_mem_finitelySupportedSpan [DecidableEq V] (v : V) (c : ℂ) :
    lp.single (E := fun _ : V ↦ ℂ) 2 v c ∈ finitelySupportedSpan V := by
  rw [mem_finitelySupportedSpan_iff]
  refine (Set.finite_singleton v).subset ?_
  intro x hx
  simp only [Function.mem_support, ne_eq, lp.coeFn_single, Pi.single_apply] at hx
  split_ifs at hx with h
  · exact h
  · exact False.elim (hx rfl)

theorem finitelySupportedSpan_eq_span_single [DecidableEq V] :
    finitelySupportedSpan V =
      Submodule.span ℂ (Set.range fun v : V => lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ)) := by
  apply le_antisymm
  · intro f hf
    rw [mem_finitelySupportedSpan_iff] at hf
    have hsum : f = ∑ v ∈ hf.toFinset, (f v) • lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ) := by
      ext x
      simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_single]
      rw [Finset.sum_eq_single x]
      · simp only [Pi.single_apply, ite_true, mul_one]
      · intro b _ hbx
        simp [hbx.symm]
      · intro hx
        simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, not_not] at hx
        simp [hx]
    rw [hsum]
    exact Submodule.sum_mem _ fun v _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact single_mem_finitelySupportedSpan v 1

theorem finitelySupportedSpan_eq_top [Finite V] :
    finitelySupportedSpan V = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_finitelySupportedSpan_iff]
  exact Set.toFinite _

theorem dense_finitelySupportedSpan (V : Type*) :
    Dense (finitelySupportedSpan V : Set (lp (fun _ : V ↦ ℂ) 2)) := by
  classical
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  rw [eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  ext v
  have hsingle : lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ) ∈ finitelySupportedSpan V :=
    single_mem_finitelySupportedSpan v 1
  have h0 := hg (lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ)) hsingle
  have hinner :
      ⟪lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ), g⟫_ℂ = g v := by
    rw [lp.inner_single_left]
    simp
  rw [hinner] at h0
  exact h0

/-- Canonical indicator basis vector `δ_v ∈ ℓ²(V)`. -/
def lpBasisVec (v : V) : lp (fun _ : V ↦ ℂ) 2 := by
  classical exact lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ)

theorem lpBasisVec_def [DecidableEq V] (v : V) :
    lpBasisVec v = lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ) := by
  classical
  ext x
  simp [lpBasisVec, Pi.single_apply]

@[simp]
theorem lpBasisVec_apply [DecidableEq V] (v x : V) :
    (lpBasisVec v : V → ℂ) x = if x = v then 1 else 0 := by
  rw [lpBasisVec_def]
  simp [Pi.single_apply]

theorem lpBasisVec_mem_finitelySupportedSpan (v : V) :
    lpBasisVec v ∈ finitelySupportedSpan V := by
  classical
  rw [lpBasisVec_def]
  exact single_mem_finitelySupportedSpan v 1

@[simp]
theorem norm_lpBasisVec (v : V) : ‖lpBasisVec v‖ = 1 := by
  classical
  rw [lpBasisVec_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  simp

@[simp]
theorem inner_lpBasisVec_left (v : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    ⟪lpBasisVec v, f⟫_ℂ = f v := by
  classical
  rw [lpBasisVec_def, lp.inner_single_left]
  simp

@[simp]
theorem inner_lpBasisVec_right (f : lp (fun _ : V ↦ ℂ) 2) (v : V) :
    ⟪f, lpBasisVec v⟫_ℂ = star (f v) := by
  rw [← inner_conj_symm, inner_lpBasisVec_left]
  simp

/-! ### 2. Formal Adjacency Action and Unbounded Operator `adjOpPMap` -/

/-- Formal adjacency operator `(G.adjFormalDiff hG f) x = ∑_{y ∼ x} f y` on `V → ℂ`. -/
def adjFormalDiff (G : SimpleGraph V) (hG : G.IsLocallyFinite) (f : V → ℂ) (x : V) : ℂ :=
  ∑ y ∈ (hG x).toFinset, f y

theorem adjFormalDiff_def (G : SimpleGraph V) (hG : G.IsLocallyFinite) (f : V → ℂ) (x : V) :
    G.adjFormalDiff hG f x = ∑ y ∈ (hG x).toFinset, f y := by rfl

@[simp]
theorem adjFormalDiff_zero (G : SimpleGraph V) (hG : G.IsLocallyFinite) (x : V) :
    G.adjFormalDiff hG 0 x = 0 := by
  simp [adjFormalDiff_def]

@[simp]
theorem adjFormalDiff_add (G : SimpleGraph V) (hG : G.IsLocallyFinite) (f g : V → ℂ) (x : V) :
    G.adjFormalDiff hG (f + g) x = G.adjFormalDiff hG f x + G.adjFormalDiff hG g x := by
  simp [adjFormalDiff_def, Finset.sum_add_distrib]

@[simp]
theorem adjFormalDiff_smul (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    (c : ℂ) (f : V → ℂ) (x : V) :
    G.adjFormalDiff hG (c • f) x = c * G.adjFormalDiff hG f x := by
  simp [adjFormalDiff_def, Finset.mul_sum]

theorem adjFormalDiff_single [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsLocallyFinite) (u x : V) :
    G.adjFormalDiff hG (Pi.single (M := fun _ => ℂ) u (1 : ℂ)) x =
      if G.Adj u x then 1 else 0 := by
  rw [adjFormalDiff_def]
  by_cases hadj : G.Adj u x
  · have hu : u ∈ (hG x).toFinset := by simpa using G.adj_symm hadj
    rw [Finset.sum_eq_single u]
    · simp [hadj]
    · intro y _ hyu
      simp [hyu]
    · intro hnu
      exact False.elim (hnu hu)
  · have h0 : ∀ y ∈ (hG x).toFinset, Pi.single (M := fun _ => ℂ) u (1 : ℂ) y = 0 := by
      intro y hy
      have hyu : y ≠ u := by
        intro heq
        subst heq
        exact hadj (G.adj_symm (by simpa using hy))
      simp [hyu]
    rw [Finset.sum_eq_zero h0]
    simp [hadj]

theorem finite_support_adjFormalDiff {G : SimpleGraph V} (hG : G.IsLocallyFinite)
    {f : V → ℂ} (hf : (Function.support f).Finite) :
    (Function.support (G.adjFormalDiff hG f)).Finite := by
  refine (hf.biUnion fun y _ => (hG y).toFinset.finite_toSet).subset ?_
  intro x hx
  rw [Function.mem_support, adjFormalDiff_def] at hx
  obtain ⟨y, hyN, hyf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  refine Set.mem_iUnion₂.mpr ⟨y, hyf, ?_⟩
  have hxy : G.Adj x y := by simpa using hyN
  simpa using G.adj_symm hxy

private theorem memℓp_adjFormalDiff_of_finite_support {G : SimpleGraph V}
    (hG : G.IsLocallyFinite) {f : V → ℂ} (hf : (Function.support f).Finite) :
    Memℓp (G.adjFormalDiff hG f) 2 :=
  (memℓp_zero (finite_support_adjFormalDiff hG hf)).of_exponent_ge (by norm_num)

/-- The unbounded symmetric adjacency operator `adjOpPMap G hG` on the finitely supported core
`finitelySupportedSpan V ⊆ lp (fun _ : V ↦ ℂ) 2`. -/
def adjOpPMap (G : SimpleGraph V) (hG : G.IsLocallyFinite) :
    lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2 where
  domain := finitelySupportedSpan V
  toFun :=
    { toFun := fun f =>
        ⟨G.adjFormalDiff hG (f : V → ℂ),
          memℓp_adjFormalDiff_of_finite_support hG f.property⟩
      map_add' := fun f g => by
        ext x
        exact G.adjFormalDiff_add hG f g x
      map_smul' := fun c f => by
        ext x
        exact G.adjFormalDiff_smul hG c f x }

@[simp]
theorem adjOpPMap_domain (G : SimpleGraph V) (hG : G.IsLocallyFinite) :
    (G.adjOpPMap hG).domain = finitelySupportedSpan V := by rfl

theorem adjOpPMap_apply (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    (f : (G.adjOpPMap hG).domain) (x : V) :
    (G.adjOpPMap hG f : V → ℂ) x = G.adjFormalDiff hG (f : V → ℂ) x := by rfl

theorem dense_adjOpPMap_domain (G : SimpleGraph V) (hG : G.IsLocallyFinite) :
    Dense ((G.adjOpPMap hG).domain : Set (lp (fun _ : V ↦ ℂ) 2)) :=
  dense_finitelySupportedSpan V

theorem isFormalAdjoint_adjOpPMap (G : SimpleGraph V) (hG : G.IsLocallyFinite) :
    (G.adjOpPMap hG).IsFormalAdjoint (G.adjOpPMap hG) := by
  classical
  intro f g
  have hSf : (Function.support (f : V → ℂ)).Finite := f.property
  have hSg : (Function.support (g : V → ℂ)).Finite := g.property
  let S : Finset V := hSf.toFinset ∪ hSg.toFinset
  have hSfS : ∀ x, x ∉ S → (f : V → ℂ) x = 0 := by
    intro x hx
    by_contra hne
    exact hx (Finset.mem_union_left _ (hSf.mem_toFinset.mpr hne))
  have hSgS : ∀ x, x ∉ S → (g : V → ℂ) x = 0 := by
    intro x hx
    by_contra hne
    exact hx (Finset.mem_union_right _ (hSg.mem_toFinset.mpr hne))
  have hlhs :
      ⟪(G.adjOpPMap hG f : lp (fun _ : V ↦ ℂ) 2), (g : lp (fun _ : V ↦ ℂ) 2)⟫_ℂ =
        ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then star ((f : V → ℂ) y) * (g : V → ℂ) x else 0 := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [adjOpPMap_apply, adjFormalDiff_def, sum_inner, ← Finset.sum_filter]
      have hinter : (hG x).toFinset ∩ S = S.filter (fun y => G.Adj x y) := by
        ext y
        simp [and_comm]
      have hsub :
          ∑ y ∈ (hG x).toFinset, ⟪(f : V → ℂ) y, (g : V → ℂ) x⟫_ℂ =
            ∑ y ∈ (hG x).toFinset ∩ S, ⟪(f : V → ℂ) y, (g : V → ℂ) x⟫_ℂ := by
        refine (Finset.sum_subset Finset.inter_subset_left fun y hy hny => ?_).symm
        have hyS : y ∉ S := fun hmem => hny (Finset.mem_inter.mpr ⟨hy, hmem⟩)
        simp [hSfS y hyS]
      rw [hsub, hinter]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [RCLike.inner_apply, mul_comm]
    · intro x hx
      simp [hSgS x hx]
  have hrhs :
      ⟪(f : lp (fun _ : V ↦ ℂ) 2), (G.adjOpPMap hG g : lp (fun _ : V ↦ ℂ) 2)⟫_ℂ =
        ∑ y ∈ S, ∑ x ∈ S, if G.Adj y x then star ((f : V → ℂ) y) * (g : V → ℂ) x else 0 := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [adjOpPMap_apply, adjFormalDiff_def, inner_sum, ← Finset.sum_filter]
      have hinter : (hG y).toFinset ∩ S = S.filter (fun x => G.Adj y x) := by
        ext x
        simp [and_comm]
      have hsub :
          ∑ x ∈ (hG y).toFinset, ⟪(f : V → ℂ) y, (g : V → ℂ) x⟫_ℂ =
            ∑ x ∈ (hG y).toFinset ∩ S, ⟪(f : V → ℂ) y, (g : V → ℂ) x⟫_ℂ := by
        refine (Finset.sum_subset Finset.inter_subset_left fun x hx hnx => ?_).symm
        have hxS : x ∉ S := fun hmem => hnx (Finset.mem_inter.mpr ⟨hx, hmem⟩)
        simp [hSgS x hxS]
      rw [hsub, hinter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [RCLike.inner_apply, mul_comm]
    · intro y hy
      simp [hSfS y hy]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [G.adj_comm x y]

theorem adjOpPMap_isClosable (G : SimpleGraph V) (hG : G.IsLocallyFinite) :
    (G.adjOpPMap hG).IsClosable :=
  (isFormalAdjoint_adjOpPMap G hG).isClosable (dense_adjOpPMap_domain G hG)

/-! ### 3. Bounded-Degree Adjacency Operator on Complex `ℓ²(V)` -/

private theorem card_toFinset_neighborSet_le {G : SimpleGraph V} (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) (x : V) :
    (hG x).toFinset.card ≤ D := by
  rw [← Set.ncard_eq_toFinset_card _ (hG x), Set.ncard_def]
  exact hdeg x

private theorem sum_adjFormalDiff_norm_rpow_le {G : SimpleGraph V} (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D)
    (f : lp (fun _ : V ↦ ℂ) 2) (S : Finset V) :
    ∑ x ∈ S, ‖G.adjFormalDiff hG (f : V → ℂ) x‖ ^ (2 : ℝ≥0∞).toReal ≤
      ((D : ℝ) * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  norm_cast
  let T : Finset V := S.biUnion fun x => (hG x).toFinset
  have hpt : ∀ x : V,
      ‖G.adjFormalDiff hG (f : V → ℂ) x‖ ^ (2 : ℕ) ≤
        (D : ℝ) * ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
    intro x
    rw [adjFormalDiff_def]
    calc ‖∑ y ∈ (hG x).toFinset, (f : V → ℂ) y‖ ^ (2 : ℕ)
        ≤ (∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((hG x).toFinset.card : ℝ) * ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (D : ℝ) * ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
          gcongr
          exact Nat.cast_le.mpr (card_toFinset_neighborSet_le hG hdeg x)
  have hsum : ∑ x ∈ S, ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) ≤
      (D : ℝ) * ‖f‖ ^ (2 : ℕ) := by
    have hrew : ∀ x ∈ S,
        ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) =
          ∑ y ∈ T, if G.Adj x y then ‖(f : V → ℂ) y‖ ^ (2 : ℕ) else 0 := by
      intro x hx
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp only [T, Finset.mem_filter, Finset.mem_biUnion, Set.Finite.mem_toFinset,
        mem_neighborSet]
      exact ⟨fun hy => ⟨⟨x, hx, hy⟩, hy⟩, fun ⟨_, hy⟩ => hy⟩
    calc ∑ x ∈ S, ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ)
        = ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then ‖(f : V → ℂ) y‖ ^ (2 : ℕ) else 0 :=
          Finset.sum_congr rfl hrew
      _ = ∑ y ∈ T, ∑ x ∈ S, if G.Adj x y then ‖(f : V → ℂ) y‖ ^ (2 : ℕ) else 0 :=
          Finset.sum_comm
      _ = ∑ y ∈ T, ((S.filter fun x => G.Adj y x).card : ℝ) * ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp_rw [G.adj_comm _ y, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T, (D : ℝ) * ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          gcongr
          have hsub : S.filter (fun x => G.Adj y x) ⊆ (hG y).toFinset := by
            intro x hx
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_neighborSet] at hx ⊢
            exact hx.2
          exact (Finset.card_le_card hsub).trans (card_toFinset_neighborSet_le hG hdeg y)
      _ = (D : ℝ) * ∑ y ∈ T, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by rw [← Finset.mul_sum]
      _ ≤ (D : ℝ) * ‖f‖ ^ (2 : ℕ) := by
          gcongr
          simpa using lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f T
  calc ∑ x ∈ S, ‖G.adjFormalDiff hG (f : V → ℂ) x‖ ^ (2 : ℕ)
      ≤ ∑ x ∈ S, (D : ℝ) * ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (D : ℝ) * ∑ x ∈ S, ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
        rw [← Finset.mul_sum]
    _ ≤ (D : ℝ) * ((D : ℝ) * ‖f‖ ^ (2 : ℕ)) := by gcongr
    _ = ((D : ℝ) * ‖f‖) ^ (2 : ℕ) := by ring

theorem memℓp_adjFormalDiff_of_bddDegree {G : SimpleGraph V} (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D)
    (f : lp (fun _ : V ↦ ℂ) 2) :
    Memℓp (G.adjFormalDiff hG (f : V → ℂ)) 2 :=
  memℓp_gen' (sum_adjFormalDiff_norm_rpow_le hG hdeg f)

/-- Bounded continuous linear adjacency operator on `lp (fun _ : V ↦ ℂ) 2` when degrees of `G` are
uniformly bounded by `D`. -/
def adjOpCLMOfBddDegree (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨G.adjFormalDiff hG (f : V → ℂ), memℓp_adjFormalDiff_of_bddDegree hG hdeg f⟩
      map_add' := fun f g => by
        ext x
        exact G.adjFormalDiff_add hG f g x
      map_smul' := fun c f => by
        ext x
        exact G.adjFormalDiff_smul hG c f x }
    D
    (fun f =>
      lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
        (sum_adjFormalDiff_norm_rpow_le hG hdeg f))

@[simp]
theorem adjOpCLMOfBddDegree_apply (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D)
    (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    (G.adjOpCLMOfBddDegree hG hdeg f : V → ℂ) x = G.adjFormalDiff hG (f : V → ℂ) x := by rfl

theorem norm_adjOpCLMOfBddDegree_le (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) :
    ‖G.adjOpCLMOfBddDegree hG hdeg‖ ≤ D :=
  LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg _) _

theorem isSelfAdjoint_adjOpCLMOfBddDegree (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) :
    IsSelfAdjoint (G.adjOpCLMOfBddDegree hG hdeg) := by
  let T := G.adjOpCLMOfBddDegree hG hdeg
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have hdense := dense_finitelySupportedSpan V
  let Φ : lp (fun _ : V ↦ ℂ) 2 × lp (fun _ : V ↦ ℂ) 2 → ℂ :=
    fun p => ⟪T p.1, p.2⟫_ℂ - ⟪p.1, T p.2⟫_ℂ
  have hcont : Continuous Φ :=
    ((T.continuous.comp continuous_fst).inner continuous_snd).sub
      (continuous_fst.inner (T.continuous.comp continuous_snd))
  have hdenseProd :
      Dense ((finitelySupportedSpan V : Set (lp (fun _ : V ↦ ℂ) 2)) ×ˢ
        (finitelySupportedSpan V : Set (lp (fun _ : V ↦ ℂ) 2))) :=
    hdense.prod hdense
  have hsub :
      ((finitelySupportedSpan V : Set (lp (fun _ : V ↦ ℂ) 2)) ×ˢ
        (finitelySupportedSpan V : Set (lp (fun _ : V ↦ ℂ) 2))) ⊆ Φ ⁻¹' {0} := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hsym := isFormalAdjoint_adjOpPMap G hG ⟨u, hu⟩ ⟨v, hv⟩
    change ⟪T u, v⟫_ℂ - ⟪u, T v⟫_ℂ = 0
    have hTu : T u = G.adjOpPMap hG ⟨u, hu⟩ := by
      ext z
      rfl
    have hTv : T v = G.adjOpPMap hG ⟨v, hv⟩ := by
      ext z
      rfl
    rw [hTu, hTv, hsym, sub_self]
  have hmem : (x, y) ∈ Φ ⁻¹' {0} :=
    (isClosed_singleton.preimage hcont).closure_subset_iff.mpr hsub
      (by rw [hdenseProd.closure_eq]; exact Set.mem_univ _)
  exact sub_eq_zero.mp (Set.mem_singleton_iff.mp hmem)

theorem adjOpPMap_le_toPMap_adjOpCLMOfBddDegree (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) :
    G.adjOpPMap hG ≤ ((G.adjOpCLMOfBddDegree hG hdeg : _ →ₗ[ℂ] _).toPMap ⊤) := by
  refine ⟨le_top, fun {x y} hxy => ?_⟩
  ext z
  change (G.adjOpPMap hG x : V → ℂ) z = (G.adjOpCLMOfBddDegree hG hdeg (y : _) : V → ℂ) z
  rw [adjOpPMap_apply, adjOpCLMOfBddDegree_apply, hxy]

theorem adjOpPMap_closure_eq_toPMap_of_bddDegree (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) :
    (G.adjOpPMap hG).closure = ((G.adjOpCLMOfBddDegree hG hdeg : _ →ₗ[ℂ] _).toPMap ⊤) := by
  set T := G.adjOpCLMOfBddDegree hG hdeg
  have hTclosed : (T.toLinearMap.toPMap ⊤).IsClosed := by
    let Ψ : lp (fun _ : V ↦ ℂ) 2 × lp (fun _ : V ↦ ℂ) 2 → lp (fun _ : V ↦ ℂ) 2 :=
      fun p => T p.1 - p.2
    have hcont : Continuous Ψ := (T.continuous.comp continuous_fst).sub continuous_snd
    have hEq :
        ((T.toLinearMap.toPMap ⊤).graph : Set (lp (fun _ : V ↦ ℂ) 2 × lp (fun _ : V ↦ ℂ) 2)) =
          Ψ ⁻¹' {0} := by
      ext ⟨a, b⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Ψ, sub_eq_zero]
      constructor
      · rintro ⟨⟨y, _⟩, rfl, rfl⟩
        rfl
      · intro h
        refine ⟨⟨a, trivial⟩, rfl, ?_⟩
        change T a = b
        exact h
    change IsClosed
      ((T.toLinearMap.toPMap ⊤).graph : Set (lp (fun _ : V ↦ ℂ) 2 × lp (fun _ : V ↦ ℂ) 2))
    rw [hEq]
    exact isClosed_singleton.preimage hcont
  have hle : (G.adjOpPMap hG).closure ≤ T.toLinearMap.toPMap ⊤ :=
    hTclosed.closure_eq ▸
      hTclosed.isClosable.closure_mono (adjOpPMap_le_toPMap_adjOpCLMOfBddDegree G hG hdeg)
  have hge : T.toLinearMap.toPMap ⊤ ≤ (G.adjOpPMap hG).closure := by
    have hmem_graph : ∀ x : lp (fun _ : V ↦ ℂ) 2,
        (x, T x) ∈ (G.adjOpPMap hG).closure.graph := by
      intro x
      have hmem : x ∈ closure (finitelySupportedSpan V : Set (lp (fun _ : V ↦ ℂ) 2)) := by
        rw [(dense_finitelySupportedSpan V).closure_eq]
        exact Set.mem_univ _
      obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
      have hT_tend : Tendsto (fun n => (u n, T (u n))) atTop (𝓝 (x, T x)) := by
        rw [nhds_prod_eq]
        exact hu_tend.prodMk (T.continuous.continuousAt.tendsto.comp hu_tend)
      have hgraph : ∀ n, (u n, T (u n)) ∈ ((G.adjOpPMap hG).graph : Set _) := fun n => by
        rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
        refine ⟨⟨u n, hu_mem n⟩, rfl, ?_⟩
        ext z
        rw [adjOpPMap_apply]
        exact (adjOpCLMOfBddDegree_apply G hG hdeg (u n) z).symm
      rw [← SetLike.mem_coe, ← (adjOpPMap_isClosable G hG).graph_closure_eq_closure_graph,
        Submodule.topologicalClosure_coe]
      exact mem_closure_of_tendsto hT_tend (Eventually.of_forall hgraph)
    refine ⟨fun x _ => ?_, fun {x y} hxy => ?_⟩
    · obtain ⟨y', hy1, _⟩ := (LinearPMap.mem_graph_iff _).mp (hmem_graph x)
      dsimp only at hy1
      rw [← hy1]
      exact y'.2
    · obtain ⟨y', hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp (hmem_graph (x : _))
      have hsub : y' = y := Subtype.ext (hy1.trans hxy)
      change T (x : lp (fun _ : V ↦ ℂ) 2) = (G.adjOpPMap hG).closure y
      rw [← hsub, hy2]
  exact le_antisymm hle hge

theorem isEssentiallySelfAdjoint_adjOpPMap_of_bddDegree (G : SimpleGraph V) (hG : G.IsLocallyFinite)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) :
    (G.adjOpPMap hG).IsEssentiallySelfAdjoint := by
  refine ⟨dense_adjOpPMap_domain G hG, adjOpPMap_isClosable G hG, ?_⟩
  rw [adjOpPMap_closure_eq_toPMap_of_bddDegree G hG hdeg]
  exact LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_adjOpCLMOfBddDegree G hG hdeg)

/-- Bounded adjacency operator on `lp (fun _ : V ↦ ℂ) 2` for finite vertex type `V`. -/
def adjOpCLMOfFintype [Fintype V] (G : SimpleGraph V) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  G.adjOpCLMOfBddDegree (IsLocallyFinite.of_finite G) (D := Fintype.card V) fun x => by
    classical
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _

/-- Definitional formula for `SimpleGraph.adjOpCLMOfFintype`. -/
theorem adjOpCLMOfFintype_def [Fintype V] (G : SimpleGraph V) :
    G.adjOpCLMOfFintype =
      G.adjOpCLMOfBddDegree (IsLocallyFinite.of_finite G) (D := Fintype.card V) (fun x => by
        classical
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_le _) := by rfl

/-- Coordinatewise evaluation of `SimpleGraph.adjOpCLMOfFintype`. -/
@[simp]
theorem adjOpCLMOfFintype_apply [Fintype V] (G : SimpleGraph V)
    (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    (G.adjOpCLMOfFintype f : V → ℂ) x =
      G.adjFormalDiff (IsLocallyFinite.of_finite G) (f : V → ℂ) x := by
  rw [adjOpCLMOfFintype_def, adjOpCLMOfBddDegree_apply]

theorem isSelfAdjoint_adjOpCLMOfFintype [Fintype V] (G : SimpleGraph V) :
    IsSelfAdjoint G.adjOpCLMOfFintype := by
  rw [adjOpCLMOfFintype_def]
  exact isSelfAdjoint_adjOpCLMOfBddDegree G (IsLocallyFinite.of_finite G) _

theorem adjOpPMap_eq_toPMap_of_fintype [Fintype V] (G : SimpleGraph V) :
    G.adjOpPMap (IsLocallyFinite.of_finite G) =
      ((G.adjOpCLMOfFintype : _ →ₗ[ℂ] _).toPMap ⊤) := by
  apply LinearPMap.ext
  · simp [finitelySupportedSpan_eq_top]
  · intro x hx hy
    ext z
    change (G.adjOpPMap (IsLocallyFinite.of_finite G) ⟨x, hx⟩ : V → ℂ) z =
      (G.adjOpCLMOfFintype x : V → ℂ) z
    rw [adjOpPMap_apply, adjOpCLMOfFintype_apply]

/-! ### 4. Graph Isomorphisms and Root Spectral Measures -/

/-- Unitary equivalence `ℓ²(V) ≃ₗᵢ[ℂ] ℓ²(W)` induced by a graph isomorphism `φ : G ≃g H`. -/
def isoUnitaryEquiv {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    lp (fun _ : V ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : W ↦ ℂ) 2 where
  toFun f := ⟨f ∘ φ.symm, by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (f ∘ φ.symm) 2
    rw [memℓp_gen_iff h2]
    exact (φ.symm.toEquiv.summable_iff).mpr ((lp.memℓp f).summable h2)⟩
  invFun g := ⟨g ∘ φ, by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (g ∘ φ) 2
    rw [memℓp_gen_iff h2]
    exact (φ.toEquiv.summable_iff).mpr ((lp.memℓp g).summable h2)⟩
  left_inv f := by
    ext x
    simp
  right_inv g := by
    ext y
    simp
  map_add' _ _ := by
    ext y
    rfl
  map_smul' _ _ := by
    ext y
    rfl
  norm_map' f := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    exact φ.symm.toEquiv.tsum_eq fun w => ‖(f : V → ℂ) w‖ ^ (2 : ℝ≥0∞).toReal

@[simp]
theorem isoUnitaryEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (f : lp (fun _ : V ↦ ℂ) 2) (w : W) :
    (isoUnitaryEquiv φ f : W → ℂ) w = f (φ.symm w) := by rfl

@[simp]
theorem isoUnitaryEquiv_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (g : lp (fun _ : W ↦ ℂ) 2) (v : V) :
    ((isoUnitaryEquiv φ).symm g : V → ℂ) v = g (φ v) := by rfl

@[simp]
theorem isoUnitaryEquiv_lpBasisVec {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (v : V) :
    isoUnitaryEquiv φ (lpBasisVec v) = lpBasisVec (φ v) := by
  classical
  ext w
  simp only [isoUnitaryEquiv_apply, lpBasisVec_apply]
  simp [φ.symm_apply_eq]

theorem adjFormalDiff_comp_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsLocallyFinite) (hH : H.IsLocallyFinite)
    (φ : G ≃g H) (f : V → ℂ) (w : W) :
    H.adjFormalDiff hH (f ∘ φ.symm) w = G.adjFormalDiff hG f (φ.symm w) := by
  rw [adjFormalDiff_def, adjFormalDiff_def]
  refine Finset.sum_bij (fun y _ => φ.symm y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Set.Finite.mem_toFinset, mem_neighborSet] at hy ⊢
    exact φ.symm.map_rel_iff.mpr hy
  · intro y₁ _ y₂ _ h
    exact φ.symm.injective h
  · intro z hz
    refine ⟨φ z, ?_, by simp⟩
    simp only [Set.Finite.mem_toFinset, mem_neighborSet] at hz ⊢
    exact (φ.symm.map_rel_iff.mp (by simpa using hz))
  · intro y _
    rfl

theorem unitaryConj_adjOpPMap {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsLocallyFinite) (hH : H.IsLocallyFinite) (φ : G ≃g H) :
    LinearPMap.unitaryConj (isoUnitaryEquiv φ) (G.adjOpPMap hG) = H.adjOpPMap hH := by
  let U := isoUnitaryEquiv φ
  apply LinearPMap.ext
  · ext g
    simp only [LinearPMap.mem_unitaryConj_domain_iff, adjOpPMap_domain,
      mem_finitelySupportedSpan_iff]
    constructor
    · intro hg
      refine (hg.image φ).subset ?_
      intro w hw
      simp only [Function.mem_support, ne_eq] at hw
      exact ⟨φ.symm w, by simpa using hw, by simp⟩
    · intro hg
      refine (hg.image φ.symm).subset ?_
      intro v hv
      simp only [Function.mem_support, ne_eq] at hv
      exact ⟨φ v, hv, by simp⟩
  · intro x hx hy
    ext w
    rw [LinearPMap.unitaryConj_apply, isoUnitaryEquiv_apply, adjOpPMap_apply, adjOpPMap_apply]
    have hcomp : H.adjFormalDiff hH (x : W → ℂ) w =
        H.adjFormalDiff hH (((U.symm x : lp (fun _ : V ↦ ℂ) 2) : V → ℂ) ∘ φ.symm) w := by
      congr 1
      ext z
      simp [U]
    rw [hcomp, adjFormalDiff_comp_iso hG hH φ]

/-- Root spectral measure `μ_{A, v}(E) = ⟨δ_v, 1_E(A) δ_v⟩` of a self-adjoint operator `A` on
`lp (fun _ : V ↦ ℂ) 2` at vertex `v : V`. -/
def rootSpectralMeasure {A : lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA : IsSelfAdjoint A) (v : V) : Measure ℝ :=
  (A.realSpectralPVM hA).diag (lpBasisVec v)

theorem rootSpectralMeasure_def {A : lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA : IsSelfAdjoint A) (v : V) :
    rootSpectralMeasure hA v = (A.realSpectralPVM hA).diag (lpBasisVec v) := by rfl

instance isProbabilityMeasure_rootSpectralMeasure
    {A : lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA : IsSelfAdjoint A) (v : V) :
    IsProbabilityMeasure (rootSpectralMeasure hA v) where
  measure_univ := by
    rw [rootSpectralMeasure_def, ProjValMeasure.diag_univ, eNorm_eq_nnNorm,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_lpBasisVec]
    simp

theorem resolventTransform_rootSpectralMeasure
    {A : lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hA : IsSelfAdjoint A) (v : V) {z : ℂ} (hz : z.im ≠ 0) :
    MeasureTheory.resolventTransform (rootSpectralMeasure hA v) z =
      - ⟪lpBasisVec v, A.resolvent z (lpBasisVec v)⟫_ℂ := by
  have hint :
      ∫ t : ℝ, (z - (t : ℂ))⁻¹ ∂(rootSpectralMeasure hA v) =
        ⟪lpBasisVec v, A.resolvent z (lpBasisVec v)⟫_ℂ := by
    rw [rootSpectralMeasure_def, LinearPMap.resolvent_eq_integral_realSpectralPVM hA hz,
      ← ProjValMeasure.integral_diag_eq_inner_integral]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    rw [ProjValMeasure.resolventSymbol_apply]
  rw [MeasureTheory.resolventTransform_def, ← hint, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [resolvent, Ring.inverse_eq_inv, Complex.coe_algebraMap]
  rw [neg_inv, neg_sub]

theorem rootSpectralMeasure_unitaryConj_iso
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {A : lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2}
    {B : lp (fun _ : W ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : W ↦ ℂ) 2}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hconj : LinearPMap.unitaryConj (isoUnitaryEquiv φ) A = B) (v : V) :
    rootSpectralMeasure hB (φ v) = rootSpectralMeasure hA v := by
  rw [rootSpectralMeasure_def, rootSpectralMeasure_def]
  have hU : IsSelfAdjoint (LinearPMap.unitaryConj (isoUnitaryEquiv φ) A) :=
    LinearPMap.isSelfAdjoint_unitaryConj hA
  have hPVM : B.realSpectralPVM hB = (A.realSpectralPVM hA).unitaryConj (isoUnitaryEquiv φ) := by
    rw [← LinearPMap.realSpectralPVM_unitaryConj (isoUnitaryEquiv φ) hA]
    congr 1
    exact hconj.symm
  rw [hPVM, ProjValMeasure.unitaryConj_diag]
  congr 1
  exact (isoUnitaryEquiv φ).symm_apply_eq.mpr (isoUnitaryEquiv_lpBasisVec φ v).symm

theorem rootSpectralMeasure_closure_adjOpPMap_eq_of_pointedIso
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsLocallyFinite) (hH : H.IsLocallyFinite)
    {v : V} {w : W} (e : PointedIso G v H w)
    (hGesa : (G.adjOpPMap hG).IsEssentiallySelfAdjoint) :
    (H.adjOpPMap hH).IsEssentiallySelfAdjoint ∧
      ∀ hHesa : (H.adjOpPMap hH).IsEssentiallySelfAdjoint,
        rootSpectralMeasure hHesa.isSelfAdjoint_closure w =
          rootSpectralMeasure hGesa.isSelfAdjoint_closure v := by
  have hconj : LinearPMap.unitaryConj (isoUnitaryEquiv e.toIso) (G.adjOpPMap hG) =
      H.adjOpPMap hH :=
    unitaryConj_adjOpPMap hG hH e.toIso
  have hHesa' : (H.adjOpPMap hH).IsEssentiallySelfAdjoint := by
    rw [← hconj]
    exact (LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff _ _).mpr hGesa
  refine ⟨hHesa', fun hHesa => ?_⟩
  have hcl : LinearPMap.unitaryConj (isoUnitaryEquiv e.toIso) (G.adjOpPMap hG).closure =
      (H.adjOpPMap hH).closure := by
    rw [← LinearPMap.closure_unitaryConj, hconj]
  rw [← e.map_root]
  exact rootSpectralMeasure_unitaryConj_iso e.toIso hGesa.isSelfAdjoint_closure
    hHesa.isSelfAdjoint_closure hcl v

/-! ### 5. Finite-Graph Trace-to-Root Measure Bridge (`(DOS-rewriting)`) -/

/-- Canonical isometric identification
`EuclideanSpace ℂ V ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) 2` for finite `V`. -/
def lpEuclideanEquiv (V : Type*) [Fintype V] :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) 2 where
  toFun x := ⟨x.ofLp, (memℓp_zero (Set.toFinite _)).of_exponent_ge (by norm_num)⟩
  invFun f := WithLp.toLp 2 (f : V → ℂ)
  left_inv x := by ext i; rfl
  right_inv f := by ext i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' x := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow, tsum_fintype]
    simp

@[simp]
theorem lpEuclideanEquiv_apply [Fintype V] (x : EuclideanSpace ℂ V) (v : V) :
    (lpEuclideanEquiv V x : V → ℂ) v = x.ofLp v := by rfl

@[simp]
theorem lpEuclideanEquiv_single [Fintype V] [DecidableEq V] (v : V) :
    lpEuclideanEquiv V (EuclideanSpace.single v (1 : ℂ)) = lpBasisVec v := by
  ext x
  simp [lpEuclideanEquiv_apply, PiLp.single_apply, lpBasisVec_apply]

theorem adjOpCLMOfFintype_lpEuclideanEquiv [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℂ V) :
    G.adjOpCLMOfFintype (lpEuclideanEquiv V x) =
      lpEuclideanEquiv V ((G.adjMatrix ℂ).toEuclideanLin x) := by
  ext v
  simp only [adjOpCLMOfFintype, adjOpCLMOfBddDegree_apply, adjFormalDiff_def,
    lpEuclideanEquiv_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [SimpleGraph.mem_neighborSet]

theorem spectralMeasure_adjMatrix_eq_avg_rootSpectralMeasure [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℂ).spectralMeasure (SimpleGraph.isHermitian_adjMatrix ℂ G) : Measure ℝ) =
      ((Fintype.card V : ℝ≥0∞)⁻¹) •
        Measure.sum fun v : V =>
          rootSpectralMeasure
            (LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_adjOpCLMOfFintype G)) v := by
  let hAdj := SimpleGraph.isHermitian_adjMatrix ℂ G
  let T := G.adjOpCLMOfFintype
  let hTsa : IsSelfAdjoint T := isSelfAdjoint_adjOpCLMOfFintype G
  let A : lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2 := (T : _ →ₗ[ℂ] _).toPMap ⊤
  let hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_toPMap_top hTsa
  let b : HilbertBasis V ℂ (lp (fun _ : V ↦ ℂ) 2) :=
    (hAdj.eigenvectorBasis.map (lpEuclideanEquiv V)).toHilbertBasis
  have hb_eig : ∀ i : V,
      ∃ h : b i ∈ A.domain, A ⟨b i, h⟩ = (hAdj.eigenvalues i : ℂ) • b i := fun i => by
    refine ⟨trivial, ?_⟩
    change T (b i) = (hAdj.eigenvalues i : ℂ) • b i
    have hbi : b i = lpEuclideanEquiv V (hAdj.eigenvectorBasis i) := by
      simp [b, OrthonormalBasis.coe_toHilbertBasis]
    rw [hbi, adjOpCLMOfFintype_lpEuclideanEquiv,
      Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis, map_smul]
    rfl
  have hPVM : A.realSpectralPVM hA = ProjValMeasure.eigenbasisPVM b hAdj.eigenvalues :=
    LinearPMap.realSpectralPVM_eq_eigenbasisPVM hA b hb_eig
  ext s hs
  rw [Matrix.spectralMeasure_apply (G.adjMatrix ℂ) hAdj hs]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.sum_apply _ hs]
  congr 1
  have hdiag : ∀ v : V,
      rootSpectralMeasure hA v s =
        ∑ i : V, (‖⟪b i, lpBasisVec v⟫_ℂ‖ₑ ^ 2) * Measure.dirac (hAdj.eigenvalues i) s := by
    intro v
    rw [rootSpectralMeasure_def, hPVM, ProjValMeasure.eigenbasisPVM_diag, Measure.sum_apply _ hs]
    rw [tsum_fintype]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hdiag]
  rw [tsum_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  have hsum_norm : ∑ v : V, ‖⟪b i, lpBasisVec v⟫_ℂ‖ₑ ^ 2 = 1 := by
    have hparseval : ∑ v : V, ‖(b i : V → ℂ) v‖ ^ 2 = 1 := by
      have hnorm : ‖b i‖ ^ 2 = 1 := by
        have horth := b.orthonormal.1 i
        rw [horth, one_pow]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hl2 : ‖b i‖ ^ 2 = ∑ v : V, ‖(b i : V → ℂ) v‖ ^ 2 := by
        have hr := lp.norm_rpow_eq_tsum h2 (b i)
        simpa [tsum_fintype] using hr
      rw [← hl2, hnorm]
    have heq_coord : ∀ v : V,
        ‖⟪b i, lpBasisVec v⟫_ℂ‖ₑ ^ 2 = ENNReal.ofReal (‖(b i : V → ℂ) v‖ ^ 2) := fun v => by
      have hnorm : ‖⟪b i, lpBasisVec v⟫_ℂ‖ = ‖(b i : V → ℂ) v‖ := by
        rw [inner_lpBasisVec_right, norm_star]
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hnorm,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [heq_coord]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => sq_nonneg _), hparseval, ENNReal.ofReal_one]
  rw [hsum_norm, one_mul]
  by_cases hi : hAdj.eigenvalues i ∈ s
  · simp [Set.indicator_of_mem hi, Measure.dirac_apply]
  · simp [Set.indicator_of_notMem hi, Measure.dirac_apply]

/-! ### 6. Strong-Resolvent Convergence on Locally Stabilizing Graphs -/

/-- Strong-resolvent convergence of root spectral measures when a family of locally finite
graphs `Gₙ` on a fixed vertex set `V` has stabilizing neighbor sets at every vertex and the
limiting adjacency operator is essentially self-adjoint. -/
theorem tendsto_rootSpectralMeasure_of_eventually_neighborSet_eq
    {ι : Type*} {l : Filter ι}
    {Gₙ : ι → SimpleGraph V} (hGₙ : ∀ n, (Gₙ n).IsLocallyFinite)
    {Aₙ : ι → lp (fun _ : V ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hAₙ : ∀ n, IsSelfAdjoint (Aₙ n))
    (hdom : ∀ n, ((Gₙ n).adjOpPMap (hGₙ n)) ≤ Aₙ n)
    {G : SimpleGraph V} (hG : G.IsLocallyFinite)
    (hGesa : (G.adjOpPMap hG).IsEssentiallySelfAdjoint)
    (hstab : ∀ y : V, ∀ᶠ n in l, (Gₙ n).neighborSet y = G.neighborSet y)
    (v : V) :
    Tendsto
      (fun n => (⟨rootSpectralMeasure (hAₙ n) v, inferInstance⟩ : FiniteMeasure ℝ))
      l
      (@nhds (FiniteMeasure ℝ) _
        ⟨rootSpectralMeasure hGesa.isSelfAdjoint_closure v, inferInstance⟩) := by
  classical
  have hres : ∀ z : ℂ, z.im ≠ 0 → ∀ x : lp (fun _ : V ↦ ℂ) 2,
      Tendsto (fun n => (Aₙ n).resolvent z x) l
        (𝓝 ((G.adjOpPMap hG).closure.resolvent z x)) := by
    intro z hz x
    refine LinearPMap.tendsto_resolvent_of_eventually_tendsto_on_core
      (Eventually.of_forall hAₙ) hGesa.isSelfAdjoint_closure
      (LinearPMap.le_closure _).1 ?_ ?_ hz x
    · have hdomR : (G.adjOpPMap hG).closure.domRestrict (finitelySupportedSpan V) =
          G.adjOpPMap hG := by
        apply LinearPMap.ext
        · ext u
          simp only [LinearPMap.domRestrict_domain, Submodule.mem_inf, adjOpPMap_domain,
            and_iff_left_iff_imp]
          intro hu
          exact (LinearPMap.le_closure _).1 hu
        · intro u hu₁ hu₂
          exact (LinearPMap.domRestrict_apply (x := ⟨u, hu₁⟩)
            (y := ⟨u, (LinearPMap.le_closure _).1 hu₂⟩) rfl).trans
            ((LinearPMap.le_closure (G.adjOpPMap hG)).2
              (x := ⟨u, hu₂⟩) (y := ⟨u, (LinearPMap.le_closure _).1 hu₂⟩) rfl).symm
      rw [← adjOpPMap_domain G hG] at hdomR
      rw [hdomR]
      exact hGesa
    · intro u ε hε
      have hSu : (Function.support (u : V → ℂ)).Finite := u.property
      let S : Finset V := hSu.toFinset
      have hev : ∀ᶠ n in l, ∀ y ∈ S, (Gₙ n).neighborSet y = G.neighborSet y :=
        (Filter.eventually_all_finset S).mpr fun y _ => hstab y
      filter_upwards [hev] with n hn
      have hu_dom : (u : lp (fun _ : V ↦ ℂ) 2) ∈ (Aₙ n).domain := (hdom n).1 u.2
      refine ⟨hu_dom, ?_⟩
      have hAn_eq : Aₙ n ⟨u.1, hu_dom⟩ = (Gₙ n).adjOpPMap (hGₙ n) ⟨u.1, u.2⟩ :=
        ((hdom n).2 rfl).symm
      have heq_vec : (Gₙ n).adjOpPMap (hGₙ n) ⟨u.1, u.2⟩ = G.adjOpPMap hG u := by
        ext x
        rw [adjOpPMap_apply, adjFormalDiff_def, adjOpPMap_apply, adjFormalDiff_def]
        have hinter_eq : (hGₙ n x).toFinset ∩ S = (hG x).toFinset ∩ S := by
          ext y
          simp only [Finset.mem_inter, Set.Finite.mem_toFinset, mem_neighborSet]
          constructor
          · rintro ⟨hxy, hyS⟩
            refine ⟨?_, hyS⟩
            have hy_eq := hn y hyS
            have hx_mem : x ∈ (Gₙ n).neighborSet y := (Gₙ n).adj_symm hxy
            rw [hy_eq] at hx_mem
            exact G.adj_symm hx_mem
          · rintro ⟨hxy, hyS⟩
            refine ⟨?_, hyS⟩
            have hy_eq := hn y hyS
            have hx_mem : x ∈ G.neighborSet y := G.adj_symm hxy
            rw [← hy_eq] at hx_mem
            exact (Gₙ n).adj_symm hx_mem
        have hs1 : ∑ y ∈ (hGₙ n x).toFinset, (u : V → ℂ) y =
            ∑ y ∈ (hGₙ n x).toFinset ∩ S, (u : V → ℂ) y :=
          (Finset.sum_subset Finset.inter_subset_left fun y hy hny => by
            have hyS : y ∉ S := fun hm => hny (Finset.mem_inter.mpr ⟨hy, hm⟩)
            by_contra h0
            exact hyS (hSu.mem_toFinset.mpr h0)).symm
        have hs2 : ∑ y ∈ (hG x).toFinset, (u : V → ℂ) y =
            ∑ y ∈ (hG x).toFinset ∩ S, (u : V → ℂ) y :=
          (Finset.sum_subset Finset.inter_subset_left fun y hy hny => by
            have hyS : y ∉ S := fun hm => hny (Finset.mem_inter.mpr ⟨hy, hm⟩)
            by_contra h0
            exact hyS (hSu.mem_toFinset.mpr h0)).symm
        rw [hs1, hs2, hinter_eq]
      rw [hAn_eq, heq_vec]
      have hcl_eq : (G.adjOpPMap hG).closure ⟨u.1, (LinearPMap.le_closure _).1 u.2⟩ =
          G.adjOpPMap hG u :=
        ((LinearPMap.le_closure (G.adjOpPMap hG)).2
          (x := u) (y := ⟨u.1, (LinearPMap.le_closure _).1 u.2⟩) rfl).symm
      rw [hcl_eq, sub_self, norm_zero]
      exact hε
  exact LinearPMap.tendsto_diag_finiteMeasure_realSpectralPVM_of_tendsto_resolvent
    hAₙ hGesa.isSelfAdjoint_closure (z₀ := Complex.I) (by simp) (hres Complex.I (by simp))
    (lpBasisVec v)

/-! ### 7. Nontrivial Finite-Graph Witnesses -/

theorem exists_rootSpectralMeasure_bot_fin2_witness :
    rootSpectralMeasure
      (LinearPMap.isSelfAdjoint_toPMap_top
        (isSelfAdjoint_adjOpCLMOfFintype (⊥ : SimpleGraph (Fin 2))))
      (0 : Fin 2) = Measure.dirac 0 := by
  classical
  let G : SimpleGraph (Fin 2) := ⊥
  let hA := LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_adjOpCLMOfFintype G)
  have hswap : PointedIso G (0 : Fin 2) G (1 : Fin 2) :=
    { toIso :=
        { toEquiv := Equiv.swap 0 1
          map_rel_iff' := by simp [G] }
      map_root' := by simp }
  have hconj : LinearPMap.unitaryConj (isoUnitaryEquiv hswap.toIso)
      ((G.adjOpCLMOfFintype : _ →ₗ[ℂ] _).toPMap ⊤) =
      ((G.adjOpCLMOfFintype : _ →ₗ[ℂ] _).toPMap ⊤) := by
    rw [← adjOpPMap_eq_toPMap_of_fintype G]
    exact unitaryConj_adjOpPMap _ _ hswap.toIso
  have heq : rootSpectralMeasure hA (1 : Fin 2) = rootSpectralMeasure hA (0 : Fin 2) := by
    rw [← hswap.map_root]
    exact rootSpectralMeasure_unitaryConj_iso hswap.toIso hA hA hconj 0
  have havg := spectralMeasure_adjMatrix_eq_avg_rootSpectralMeasure G
  have hzero_mat : G.adjMatrix ℂ = 0 := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply, G]
  have hspec0 :
      ((G.adjMatrix ℂ).spectralMeasure (SimpleGraph.isHermitian_adjMatrix ℂ G) : Measure ℝ) {0} =
        1 := by
    rw [Matrix.spectralMeasure_apply_singleton_zero, hzero_mat, Matrix.rank_zero]
    simp only [Fintype.card_fin, Nat.sub_zero, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hroot0 : rootSpectralMeasure hA (0 : Fin 2) {0} = 1 := by
    have hsum :
        ((G.adjMatrix ℂ).spectralMeasure
          (SimpleGraph.isHermitian_adjMatrix ℂ G) : Measure ℝ) {0} =
          ((2 : ℝ≥0∞)⁻¹) * (rootSpectralMeasure hA 0 {0} + rootSpectralMeasure hA 1 {0}) := by
      rw [havg, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.sum_apply _ (measurableSet_singleton 0), tsum_fintype, Fin.sum_univ_two,
        Fintype.card_fin, Nat.cast_ofNat]
    rw [hspec0, heq, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      one_mul] at hsum
    exact hsum.symm
  ext s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have hcompl : rootSpectralMeasure hA (0 : Fin 2) sᶜ = 0 := by
      have hle : sᶜ ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0x => hx (by simpa using h0x ▸ h0)
      have hc0 : rootSpectralMeasure hA (0 : Fin 2) ({0} : Set ℝ)ᶜ = 0 := by
        rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, hroot0,
          tsub_self]
      exact measure_mono_null hle hc0
    have hu := measure_add_measure_compl (s := s) (μ := rootSpectralMeasure hA (0 : Fin 2)) hs
    rw [hcompl, add_zero, measure_univ] at hu
    rw [hu]
    simp [h0]
  · have hle : s ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0x => h0 (by simpa using h0x ▸ hx)
    have hc0 : rootSpectralMeasure hA (0 : Fin 2) ({0} : Set ℝ)ᶜ = 0 := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, hroot0,
        tsub_self]
    rw [measure_mono_null hle hc0]
    simp [Measure.dirac_apply, h0]

theorem exists_rootSpectralMeasure_top_fin2_witness :
    rootSpectralMeasure
      (LinearPMap.isSelfAdjoint_toPMap_top
        (isSelfAdjoint_adjOpCLMOfFintype (⊤ : SimpleGraph (Fin 2))))
      (0 : Fin 2) ≠ Measure.dirac 0 := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤
  let hA := LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_adjOpCLMOfFintype G)
  have hswap : PointedIso G (0 : Fin 2) G (1 : Fin 2) :=
    { toIso :=
        { toEquiv := Equiv.swap 0 1
          map_rel_iff' := by
            intro a b
            fin_cases a <;> fin_cases b <;> simp [G] }
      map_root' := by simp }
  have hconj : LinearPMap.unitaryConj (isoUnitaryEquiv hswap.toIso)
      ((G.adjOpCLMOfFintype : _ →ₗ[ℂ] _).toPMap ⊤) =
      ((G.adjOpCLMOfFintype : _ →ₗ[ℂ] _).toPMap ⊤) := by
    rw [← adjOpPMap_eq_toPMap_of_fintype G]
    exact unitaryConj_adjOpPMap _ _ hswap.toIso
  have heq : rootSpectralMeasure hA (1 : Fin 2) = rootSpectralMeasure hA (0 : Fin 2) := by
    rw [← hswap.map_root]
    exact rootSpectralMeasure_unitaryConj_iso hswap.toIso hA hA hconj 0
  have havg := spectralMeasure_adjMatrix_eq_avg_rootSpectralMeasure G
  have hdet : (G.adjMatrix ℂ).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [G, SimpleGraph.adjMatrix_apply]
  have hrank : (G.adjMatrix ℂ).rank = 2 := by
    simpa using Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  have hspec0 :
      ((G.adjMatrix ℂ).spectralMeasure (SimpleGraph.isHermitian_adjMatrix ℂ G) : Measure ℝ) {0} =
        0 := by
    rw [Matrix.spectralMeasure_apply_singleton_zero, hrank]
    simp
  have hroot0 : rootSpectralMeasure hA (0 : Fin 2) {0} = 0 := by
    have hsum :
        ((G.adjMatrix ℂ).spectralMeasure
          (SimpleGraph.isHermitian_adjMatrix ℂ G) : Measure ℝ) {0} =
          ((2 : ℝ≥0∞)⁻¹) * (rootSpectralMeasure hA 0 {0} + rootSpectralMeasure hA 1 {0}) := by
      rw [havg, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.sum_apply _ (measurableSet_singleton 0), tsum_fintype, Fin.sum_univ_two,
        Fintype.card_fin, Nat.cast_ofNat]
    rw [hspec0, heq, ← two_mul] at hsum
    have hmul := hsum.symm
    have h0' : (2 : ℝ≥0∞)⁻¹ * (2 * rootSpectralMeasure hA 0 {0}) = 0 := hmul
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at h0'
    exact h0'
  intro hdir
  have h1 := congrArg (fun μ : Measure ℝ => μ {0}) hdir
  rw [hroot0] at h1
  simp at h1

end SimpleGraph
