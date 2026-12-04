module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.Combinatorics.SimpleGraph.PlanarIncidence.PLCrossingLemma
import PaperLib.Combinatorics.SimpleGraph.PlanarIncidence.RealAlgebraicArcs
import PaperLib.Combinatorics.SimpleGraph.PlanarIncidence.RealRootContinuation
import Mathlib.Data.Finset.Sort

/-!
# Unconditional Proof of the Pach–Sharir Real Plane-Curve Incidence Theorem

Constructs a piecewise-linear drawing of the consecutive-arc point graph over the common $x$-mesh
of a family of non-vertical irreducible real algebraic plane curves, bounds independent crossings
via affine Bézout (`PlaneIntersection`), and applies the piecewise-linear Crossing Lemma
(`PLCrossingLemma`) to prove the Pach–Sharir real algebraic plane-curve incidence theorem under
standard Lean axioms.

## Main results

- `PaperLib.PlanarIncidence.pach_sharir_real_irr_curve_incidences_proof`: unconditional proof of
  the Pach–Sharir real algebraic plane-curve incidence theorem under standard Lean axioms.

## References

- J. Pach and M. Sharir, *Repeated angles in the plane and related problems*, J. Combin. Theory
  Ser. A **59** (1992), 12–22.
- J. Pach and M. Sharir, *On the number of incidences between points and curves*, Combin. Probab.
  Comput. **7** (1998), 121–127.
- L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. **6** (1997), 353–358.
-/

public section

namespace PaperLib.PlanarIncidence

/-! ### 5. Unconditional Proof of the Pach–Sharir Real Plane-Curve Incidence Theorem -/

section PachSharirProof

private lemma nat_rpow_two_thirds_cube (n : ℕ) :
    ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hn]
  norm_num

private lemma card_incidences_le_of_M_lt_two {M : ℕ} (hM2 : M < 2)
    (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ)))
    (hK2M : ¬ ∃ A B, A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = 2 ∧ B.card = M ∧
      ∀ p ∈ A, ∀ γ ∈ B, p ∈ γ) :
    let _ := Classical.decPred fun pc : (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦ pc.1 ∈ pc.2
    ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card ≤ 𝒞.card := by
  classical
  dsimp only
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · have hP1 : P.card ≤ 1 := by
      by_contra hP2
      push Not at hP2
      obtain ⟨A, hAP, hA2⟩ := Finset.exists_subset_card_eq hP2
      exact hK2M ⟨A, ∅, hAP, Finset.empty_subset _, hA2, by simp,
        fun _ _ _ hγ ↦ (Finset.notMem_empty _ hγ).elim⟩
    calc ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card
        ≤ (P ×ˢ 𝒞).card := Finset.card_filter_le _ _
      _ = P.card * 𝒞.card := Finset.card_product _ _
      _ ≤ 1 * 𝒞.card := Nat.mul_le_mul_right _ hP1
      _ = 𝒞.card := one_mul _
  · have hM1' : M = 1 := by omega
    have heach : ∀ γ ∈ 𝒞, (P.filter fun p ↦ p ∈ γ).card ≤ 1 := by
      intro γ hγ
      by_contra hge2
      push Not at hge2
      obtain ⟨A, hAsub, hA2⟩ := Finset.exists_subset_card_eq hge2
      refine hK2M ⟨A, {γ}, hAsub.trans (Finset.filter_subset _ _),
        Finset.singleton_subset_iff.mpr hγ, hA2, by simp [hM1'], ?_⟩
      intro p hp γ' hγ'
      rw [Finset.mem_singleton.mp hγ']
      exact (Finset.mem_filter.mp (hAsub hp)).2
    have hsum : ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card =
        ∑ γ ∈ 𝒞, (P.filter fun p ↦ p ∈ γ).card := by
      simp only [Finset.card_filter, Finset.sum_product_right]
    rw [hsum]
    calc ∑ γ ∈ 𝒞, (P.filter fun p ↦ p ∈ γ).card
        ≤ ∑ _γ ∈ 𝒞, 1 := Finset.sum_le_sum heach
      _ = 𝒞.card := by simp

private def consecGraph {d : ℕ} (P : Finset (Fin 2 → ℝ)) (𝒞_nv : Finset (Set (Fin 2 → ℝ)))
    (decomp : ∀ γ : 𝒞_nv, CurveDecomp d γ.1) : SimpleGraph {p : Fin 2 → ℝ // p ∈ P} where
  Adj u v :=
    ∃ (γ : 𝒞_nv) (b : Σ j : Fin ((decomp γ).badX.card + 1), Fin ((decomp γ).branchCount j)),
      IsConsecOnBranch (decomp γ) P b u.1 v.1 ∨ IsConsecOnBranch (decomp γ) P b v.1 u.1
  symm := ⟨fun _ _ ⟨γ, b, h⟩ ↦ ⟨γ, b, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦
    h.elim (fun h ↦ lt_irrefl _ h.2.2.1) (fun h ↦ lt_irrefl _ h.2.2.1)⟩

private lemma indCrossingCount_consecGraph_le {d : ℕ}
    (P : Finset (Fin 2 → ℝ)) (𝒞 𝒞_nv : Finset (Set (Fin 2 → ℝ)))
    (hnv_sub : 𝒞_nv ⊆ 𝒞)
    (gOf : 𝒞 → MvPolynomial (Fin 2) ℝ)
    (hgIrr : ∀ γ : 𝒞, Irreducible (gOf γ))
    (hgDeg : ∀ γ : 𝒞, (gOf γ).totalDegree ≤ d)
    (hgZero : ∀ γ : 𝒞, γ.1 = MvPolynomial.zeroLocus ℝ (Ideal.span {gOf γ}))
    (decomp : ∀ γ : 𝒞_nv, CurveDecomp d γ.1)
    (xs : List ℝ) (hxs_strict : xs.Pairwise (· < ·))
    (eCurve : (consecGraph P 𝒞_nv decomp).edgeSet → 𝒞_nv)
    (eBranch : ∀ e : (consecGraph P 𝒞_nv decomp).edgeSet,
      Σ j : Fin ((decomp (eCurve e)).badX.card + 1), Fin ((decomp (eCurve e)).branchCount j))
    (eU eV : (consecGraph P 𝒞_nv decomp).edgeSet → {p : Fin 2 → ℝ // p ∈ P})
    (eSym : ∀ e, s(eU e, eV e) = e.1)
    (eConsec : ∀ e, IsConsecOnBranch (decomp (eCurve e)) P (eBranch e) (eU e).1 (eV e).1)
    (D : PLDrawing (consecGraph P 𝒞_nv decomp))
    (htrace_eq : ∀ {u v} (h : (consecGraph P 𝒞_nv decomp).Adj u v),
      let e : (consecGraph P 𝒞_nv decomp).edgeSet :=
        ⟨s(u, v), (consecGraph P 𝒞_nv decomp).mem_edgeSet.mpr h⟩
      plTrace (D.chain h) =
        plTrace (arcChain xs ((decomp (eCurve e)).branchFn (eBranch e).1 (eBranch e).2)
          ((eU e).1 0) ((eV e).1 0))) :
    D.indCrossingCount ≤ d ^ 2 * 𝒞_nv.card ^ 2 := by
  classical
  let V := {p : Fin 2 → ℝ // p ∈ P}
  let G := consecGraph P 𝒞_nv decomp
  let CrossTarget := Σ c : {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2},
    {w : Fin 2 → ℝ // w ∈ c.1.1.1 ∧ w ∈ c.1.2.1}
  have htarget_fin : ∀ c : {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2},
      {w : Fin 2 → ℝ | w ∈ c.1.1.1 ∧ w ∈ c.1.2.1}.Finite ∧
      Nat.card {w : Fin 2 → ℝ // w ∈ c.1.1.1 ∧ w ∈ c.1.2.1} ≤ d ^ 2 := by
    intro c
    have h1𝒞 := hnv_sub c.1.1.2
    have h2𝒞 := hnv_sub c.1.2.2
    have hrel := isRelPrime_of_distinct_irr_zeroLocus (hgIrr ⟨c.1.1.1, h1𝒞⟩)
      (hgIrr ⟨c.1.2.1, h2𝒞⟩) (by
        rw [← hgZero ⟨c.1.1.1, h1𝒞⟩, ← hgZero ⟨c.1.2.1, h2𝒞⟩]
        exact fun hEq ↦ c.2 (Subtype.ext hEq))
    have hset : {w : Fin 2 → ℝ | w ∈ c.1.1.1 ∧ w ∈ c.1.2.1} =
        {w : Fin 2 → ℝ | MvPolynomial.aeval w (gOf ⟨c.1.1.1, h1𝒞⟩) = 0 ∧
          MvPolynomial.aeval w (gOf ⟨c.1.2.1, h2𝒞⟩) = 0} := by
      ext w
      have hmem_z : ∀ γ : 𝒞, w ∈ γ.1 ↔ MvPolynomial.aeval w (gOf γ) = 0 := by
        intro γ
        rw [hgZero γ]
        constructor
        · intro hw; exact hw (gOf γ) (Ideal.subset_span (Set.mem_singleton _))
        · intro hw f hf
          rw [Ideal.mem_span_singleton] at hf
          rcases hf with ⟨q, rfl⟩
          rw [map_mul, hw, zero_mul]
      exact and_congr (hmem_z ⟨c.1.1.1, h1𝒞⟩) (hmem_z ⟨c.1.2.1, h2𝒞⟩)
    refine ⟨hset ▸ MvPolynomial.IsRelPrime.finite_commonAffineZeros ℝ hrel, ?_⟩
    have hcard_eq : Nat.card {w : Fin 2 → ℝ // w ∈ c.1.1.1 ∧ w ∈ c.1.2.1} =
        Nat.card {w : Fin 2 → ℝ // MvPolynomial.aeval w (gOf ⟨c.1.1.1, h1𝒞⟩) = 0 ∧
          MvPolynomial.aeval w (gOf ⟨c.1.2.1, h2𝒞⟩) = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ Set.ext_iff.mp hset w)
    rw [hcard_eq]
    calc Nat.card _ ≤ (gOf ⟨c.1.1.1, h1𝒞⟩).totalDegree * (gOf ⟨c.1.2.1, h2𝒞⟩).totalDegree :=
          MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℝ hrel
      _ ≤ d * d := Nat.mul_le_mul (hgDeg ⟨c.1.1.1, h1𝒞⟩) (hgDeg ⟨c.1.2.1, h2𝒞⟩)
      _ = d ^ 2 := (sq d).symm
  have htarget_finite : Finite CrossTarget := by
    let _ : ∀ c : {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2},
        Finite {w : Fin 2 → ℝ // w ∈ c.1.1.1 ∧ w ∈ c.1.2.1} :=
      fun c ↦ Set.Finite.to_subtype (htarget_fin c).1
    exact inferInstance
  have hrecover : ∀ {γ₁ γ₂ : 𝒞_nv} (_hγ : γ₁ = γ₂)
      {b₁ : Σ j : Fin ((decomp γ₁).badX.card + 1), Fin ((decomp γ₁).branchCount j)}
      {b₂ : Σ j : Fin ((decomp γ₂).badX.card + 1), Fin ((decomp γ₂).branchCount j)}
      {u₁ v₁ u₂ v₂ : V} {w : Fin 2 → ℝ},
      IsConsecOnBranch (decomp γ₁) P b₁ u₁.1 v₁.1 →
      IsConsecOnBranch (decomp γ₂) P b₂ u₂.1 v₂.1 →
      w ∈ γ₁.1 →
      w 0 ∈ gapInterval (decomp γ₁).badX b₁.1 →
      (decomp γ₁).branchFn b₁.1 b₁.2 (w 0) = w 1 →
      w 0 ∈ Set.Ioo (u₁.1 0) (v₁.1 0) →
      w 0 ∈ gapInterval (decomp γ₂).badX b₂.1 →
      (decomp γ₂).branchFn b₂.1 b₂.2 (w 0) = w 1 →
      w 0 ∈ Set.Ioo (u₂.1 0) (v₂.1 0) →
      u₁ = u₂ ∧ v₁ = v₂ := by
    rintro γ₁ _ rfl b₁ b₂ u₁ v₁ u₂ v₂ w hc₁ hc₂ hwγ hd₁ hf₁ hi₁ hd₂ hf₂ hi₂
    have huniq := (decomp γ₁).existsUnique_branch hwγ (notMem_of_mem_gapInterval hd₁)
    have hbeq : b₁ = b₂ := huniq.unique ⟨hd₁, hf₁⟩ ⟨hd₂, hf₂⟩
    subst hbeq
    obtain ⟨hu, hv⟩ := eq_of_isConsecOnBranch_inter_Ioo (decomp γ₁) hc₁ hc₂ hi₁ hi₂
    exact ⟨Subtype.ext hu, Subtype.ext hv⟩
  have hcr_wit : ∀ q : {q : Sym2 (Sym2 V) // D.IndCrosses q},
      ∃ (e₁ e₂ : G.edgeSet) (w : Fin 2 → ℝ),
        s(e₁.1, e₂.1) = q.1 ∧
        eCurve e₁ ≠ eCurve e₂ ∧
        w ∈ (eCurve e₁).1 ∧ w ∈ (eCurve e₂).1 ∧
        w 0 ∈ gapInterval (decomp (eCurve e₁)).badX (eBranch e₁).1 ∧
        (decomp (eCurve e₁)).branchFn (eBranch e₁).1 (eBranch e₁).2 (w 0) = w 1 ∧
        w 0 ∈ Set.Ioo ((eU e₁).1 0) ((eV e₁).1 0) ∧
        w 0 ∈ gapInterval (decomp (eCurve e₂)).badX (eBranch e₂).1 ∧
        (decomp (eCurve e₂)).branchFn (eBranch e₂).1 (eBranch e₂).2 (w 0) = w 1 ∧
        w 0 ∈ Set.Ioo ((eU e₂).1 0) ((eV e₂).1 0) := by
    rintro ⟨q, u₁, v₁, u₂, v₂, h₁, h₂, rfl, hdj, hnd⟩
    let e₁ : G.edgeSet := ⟨s(u₁, v₁), G.mem_edgeSet.mpr h₁⟩
    let e₂ : G.edgeSet := ⟨s(u₂, v₂), G.mem_edgeSet.mpr h₂⟩
    rw [htrace_eq h₁, htrace_eq h₂] at hnd
    have hc₁ := eConsec e₁
    have hc₂ := eConsec e₂
    have hu₁_dom := ((mem_branchPoints_iff _ _ _ _).mp hc₁.1).2.1
    have hv₁_dom := ((mem_branchPoints_iff _ _ _ _).mp hc₁.2.1).2.1
    have hu₂_dom := ((mem_branchPoints_iff _ _ _ _).mp hc₂.1).2.1
    have hv₂_dom := ((mem_branchPoints_iff _ _ _ _).mp hc₂.2.1).2.1
    obtain ⟨x, hx₁, hx₂, hfx⟩ := exists_eq_of_inter_arcChain hxs_strict
      (convex_gapInterval _ _) (convex_gapInterval _ _)
      ((decomp (eCurve e₁)).branchFn_cont _ _) ((decomp (eCurve e₂)).branchFn_cont _ _)
      hu₁_dom hv₁_dom hu₂_dom hv₂_dom hnd
    let w : Fin 2 → ℝ := ![x, (decomp (eCurve e₁)).branchFn (eBranch e₁).1 (eBranch e₁).2 x]
    have hx₁_dom : x ∈ gapInterval (decomp (eCurve e₁)).badX (eBranch e₁).1 :=
      (convex_gapInterval _ _).ordConnected.out hu₁_dom hv₁_dom hx₁
    have hx₂_dom : x ∈ gapInterval (decomp (eCurve e₂)).badX (eBranch e₂).1 :=
      (convex_gapInterval _ _).ordConnected.out hu₂_dom hv₂_dom hx₂
    have hw₁ : w ∈ (eCurve e₁).1 :=
      ((decomp (eCurve e₁)).branchFn_iff _ x hx₁_dom _).mpr ⟨_, rfl⟩
    have hw₂ : w ∈ (eCurve e₂).1 :=
      ((decomp (eCurve e₂)).branchFn_iff _ x hx₂_dom _).mpr ⟨_, hfx.symm⟩
    have hdisj_e : ∀ z : V, ¬ (z ∈ s(eU e₁, eV e₁) ∧ z ∈ s(eU e₂, eV e₂)) := by
      intro z ⟨hz1, hz2⟩
      rw [eSym e₁] at hz1
      rw [eSym e₂] at hz2
      exact hdj z ⟨hz1, hz2⟩
    have hx_ne_end : ∀ a : V, a ∈ s(eU e₁, eV e₁) → x ≠ a.1 0 := by
      intro a ha hx_eq
      have ha_bp : a.1 ∈ branchPoints (decomp (eCurve e₁)) P (eBranch e₁) := by
        rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact hc₁.1
        · exact hc₁.2.1
      have ha_eq : w = a.1 := by
        have hfn := ((mem_branchPoints_iff _ _ _ _).mp ha_bp).2.2
        ext i; fin_cases i
        · exact hx_eq
        · dsimp [w]; rw [hx_eq, hfn]
      have ha_bp2 : a.1 ∈ branchPoints (decomp (eCurve e₂)) P (eBranch e₂) := by
        refine (mem_branchPoints_iff _ _ _ _).mpr ⟨a.2, ?_, ?_⟩
        · rw [← hx_eq]; exact hx₂_dom
        · rw [← hx_eq, ← hfx]; exact congrArg (fun p : Fin 2 → ℝ ↦ p 1) ha_eq
      have ha_end2 : a = eU e₂ ∨ a = eV e₂ := by
        rcases eq_or_lt_of_le (hx_eq ▸ hx₂.1) with hlo | hlo
        · exact Or.inl (Subtype.ext (branchPoints_eq_of_x_eq _ ha_bp2 hc₂.1 hlo.symm))
        · rcases eq_or_lt_of_le (hx_eq ▸ hx₂.2) with hhi | hhi
          · exact Or.inr (Subtype.ext (branchPoints_eq_of_x_eq _ ha_bp2 hc₂.2.1 hhi))
          · exact (hc₂.2.2.2 a.1 ha_bp2 ⟨hlo, hhi⟩).elim
      exact hdisj_e a ⟨ha, Sym2.mem_iff.mpr ha_end2⟩
    have hx_ne_end2 : ∀ a : V, a ∈ s(eU e₂, eV e₂) → x ≠ a.1 0 := by
      intro a ha hx_eq
      have ha_bp : a.1 ∈ branchPoints (decomp (eCurve e₂)) P (eBranch e₂) := by
        rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact hc₂.1
        · exact hc₂.2.1
      have ha_eq : w = a.1 := by
        have hfn := ((mem_branchPoints_iff _ _ _ _).mp ha_bp).2.2
        ext i; fin_cases i
        · exact hx_eq
        · dsimp [w]; rw [hfx, hx_eq, hfn]
      have ha_bp1 : a.1 ∈ branchPoints (decomp (eCurve e₁)) P (eBranch e₁) := by
        refine (mem_branchPoints_iff _ _ _ _).mpr ⟨a.2, ?_, ?_⟩
        · rw [← hx_eq]; exact hx₁_dom
        · rw [← hx_eq]; exact congrArg (fun p : Fin 2 → ℝ ↦ p 1) ha_eq
      have ha_end1 : a = eU e₁ ∨ a = eV e₁ := by
        rcases eq_or_lt_of_le (hx_eq ▸ hx₁.1) with hlo | hlo
        · exact Or.inl (Subtype.ext (branchPoints_eq_of_x_eq _ ha_bp1 hc₁.1 hlo.symm))
        · rcases eq_or_lt_of_le (hx_eq ▸ hx₁.2) with hhi | hhi
          · exact Or.inr (Subtype.ext (branchPoints_eq_of_x_eq _ ha_bp1 hc₁.2.1 hhi))
          · exact (hc₁.2.2.2 a.1 ha_bp1 ⟨hlo, hhi⟩).elim
      exact hdisj_e a ⟨Sym2.mem_iff.mpr ha_end1, ha⟩
    have hx₁_oo : x ∈ Set.Ioo ((eU e₁).1 0) ((eV e₁).1 0) :=
      ⟨lt_of_le_of_ne hx₁.1 (hx_ne_end (eU e₁) (Sym2.mem_mk_left _ _)).symm,
       lt_of_le_of_ne hx₁.2 (hx_ne_end (eV e₁) (Sym2.mem_mk_right _ _))⟩
    have hx₂_oo : x ∈ Set.Ioo ((eU e₂).1 0) ((eV e₂).1 0) :=
      ⟨lt_of_le_of_ne hx₂.1 (hx_ne_end2 (eU e₂) (Sym2.mem_mk_left _ _)).symm,
       lt_of_le_of_ne hx₂.2 (hx_ne_end2 (eV e₂) (Sym2.mem_mk_right _ _))⟩
    have hcurve_ne : eCurve e₁ ≠ eCurve e₂ := by
      intro hEq
      obtain ⟨hu_eq, _⟩ := hrecover hEq hc₁ hc₂ hw₁ hx₁_dom rfl hx₁_oo hx₂_dom hfx.symm hx₂_oo
      exact hdisj_e (eU e₁) ⟨Sym2.mem_mk_left _ _,
        by rw [hu_eq]; exact Sym2.mem_mk_left _ _⟩
    exact ⟨e₁, e₂, w, rfl, hcurve_ne, hw₁, hw₂, hx₁_dom, rfl, hx₁_oo,
      hx₂_dom, hfx.symm, hx₂_oo⟩
  choose qE1 qE2 qW hqSym hqCne hqW1 hqW2 hqD1 hqF1 hqI1 hqD2 hqF2 hqI2 using hcr_wit
  let phi : {q : Sym2 (Sym2 V) // D.IndCrosses q} → CrossTarget := fun q ↦
    ⟨⟨(eCurve (qE1 q), eCurve (qE2 q)), hqCne q⟩, ⟨qW q, hqW1 q, hqW2 q⟩⟩
  have hphi_inj : Function.Injective phi := by
    intro q₁ q₂ hEq
    have hCeq : (eCurve (qE1 q₁), eCurve (qE2 q₁)) = (eCurve (qE1 q₂), eCurve (qE2 q₂)) :=
      congrArg (fun t : CrossTarget ↦ t.1.1) hEq
    have hC1 : eCurve (qE1 q₁) = eCurve (qE1 q₂) := congrArg Prod.fst hCeq
    have hC2 : eCurve (qE2 q₁) = eCurve (qE2 q₂) := congrArg Prod.snd hCeq
    have hWeq : qW q₁ = qW q₂ := congrArg (fun x : CrossTarget ↦ x.2.1) hEq
    have hE1 : (qE1 q₁).1 = (qE1 q₂).1 := by
      rw [← eSym (qE1 q₁), ← eSym (qE1 q₂)]
      obtain ⟨hu, hv⟩ := hrecover hC1 (eConsec (qE1 q₁)) (eConsec (qE1 q₂)) (hqW1 q₁)
        (hqD1 q₁) (hqF1 q₁) (hqI1 q₁) (hWeq ▸ hqD1 q₂) (hWeq ▸ hqF1 q₂) (hWeq ▸ hqI1 q₂)
      rw [hu, hv]
    have hE2 : (qE2 q₁).1 = (qE2 q₂).1 := by
      rw [← eSym (qE2 q₁), ← eSym (qE2 q₂)]
      obtain ⟨hu, hv⟩ := hrecover hC2 (eConsec (qE2 q₁)) (eConsec (qE2 q₂)) (hqW2 q₁)
        (hqD2 q₁) (hqF2 q₁) (hqI2 q₁) (hWeq ▸ hqD2 q₂) (hWeq ▸ hqF2 q₂) (hWeq ▸ hqI2 q₂)
      rw [hu, hv]
    exact Subtype.ext (by rw [← hqSym q₁, ← hqSym q₂, hE1, hE2])
  have hcard_le : D.indCrossingCount ≤ Nat.card CrossTarget := by
    have h1 : D.indCrossingCount = Nat.card {q : Sym2 (Sym2 V) // D.IndCrosses q} := rfl
    rw [h1]
    exact Nat.card_le_card_of_injective phi hphi_inj
  have htarget_card : Nat.card CrossTarget ≤ d ^ 2 * 𝒞_nv.card ^ 2 := by
    let _ : Fintype {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2} := inferInstance
    have hsum : Nat.card CrossTarget =
        ∑ c : {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2},
          Nat.card {w : Fin 2 → ℝ // w ∈ c.1.1.1 ∧ w ∈ c.1.2.1} := by
      have hfin : ∀ c : {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2},
          Finite {w : Fin 2 → ℝ // w ∈ c.1.1.1 ∧ w ∈ c.1.2.1} :=
        fun c ↦ Set.Finite.to_subtype (htarget_fin c).1
      rw [Nat.card_sigma]
    rw [hsum]
    calc ∑ c : {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2},
            Nat.card {w : Fin 2 → ℝ // w ∈ c.1.1.1 ∧ w ∈ c.1.2.1}
        ≤ ∑ _c : {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2}, d ^ 2 :=
          Finset.sum_le_sum fun c _ ↦ (htarget_fin c).2
      _ = Fintype.card {c : 𝒞_nv × 𝒞_nv // c.1 ≠ c.2} * d ^ 2 := by simp
      _ ≤ Fintype.card (𝒞_nv × 𝒞_nv) * d ^ 2 :=
          Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
      _ = d ^ 2 * 𝒞_nv.card ^ 2 := by
          rw [Fintype.card_prod, Fintype.card_coe, ← sq, mul_comm]
  exact hcard_le.trans htarget_card

private lemma card_incidences_nv_le {d M : ℕ} (hM2 : 2 ≤ M)
    (P : Finset (Fin 2 → ℝ)) (𝒞 𝒞_nv : Finset (Set (Fin 2 → ℝ)))
    (hnv_sub : 𝒞_nv ⊆ 𝒞)
    (hK2M : ¬ ∃ A B, A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = 2 ∧ B.card = M ∧
      ∀ p ∈ A, ∀ γ ∈ B, p ∈ γ)
    (decomp : ∀ γ : 𝒞_nv, CurveDecomp d γ.1) :
    let _ := Classical.decPred fun pc : (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦ pc.1 ∈ pc.2
    ((P ×ˢ 𝒞_nv).filter fun pc ↦ pc.1 ∈ pc.2).card ≤
      (M - 1) * (consecGraph P 𝒞_nv decomp).edgeSet.ncard +
        (2 * d ^ 3 + 2 * d ^ 2 + d) * 𝒞_nv.card := by
  classical
  dsimp only
  let V := {p : Fin 2 → ℝ // p ∈ P}
  let G := consecGraph P 𝒞_nv decomp
  let γEdges : 𝒞_nv → Finset (Sym2 V) := fun γ ↦
    G.edgeFinset.filter fun e ↦
      ∃ (b : Σ j : Fin ((decomp γ).badX.card + 1), Fin ((decomp γ).branchCount j)) (u v : V),
        s(u, v) = e ∧ IsConsecOnBranch (decomp γ) P b u.1 v.1
  have hper_curve : ∀ γ : 𝒞_nv,
      (P.filter fun p ↦ p ∈ γ.1).card ≤
        (γEdges γ).card + (2 * d ^ 3 + 2 * d ^ 2 + d) := by
    intro γ
    let Pbad := P.filter fun p ↦ p ∈ γ.1 ∧ p 0 ∈ (decomp γ).badX
    let Pgood := P.filter fun p ↦ p ∈ γ.1 ∧ p 0 ∉ (decomp γ).badX
    have hsplit : (P.filter fun p ↦ p ∈ γ.1).card ≤ Pbad.card + Pgood.card := by
      have hsub : P.filter (fun p ↦ p ∈ γ.1) ⊆ Pbad ∪ Pgood := by
        intro p hp
        obtain ⟨hpP, hpγ⟩ := Finset.mem_filter.mp hp
        by_cases hbx : p 0 ∈ (decomp γ).badX
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hpγ, hbx⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, hpγ, hbx⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hbad_le : Pbad.card ≤ d ^ 3 + d ^ 2 := by
      have hsub : Pbad ⊆ (decomp γ).badX.biUnion fun x ↦ Pbad.filter fun p ↦ p 0 = x := by
        intro p hp
        exact Finset.mem_biUnion.mpr ⟨p 0, (Finset.mem_filter.mp hp).2.2,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hfibre : ∀ x ∈ (decomp γ).badX, (Pbad.filter fun p ↦ p 0 = x).card ≤ d := by
        intro x _
        let fy : {p // p ∈ Pbad.filter fun p ↦ p 0 = x} →
            {y : ℝ // ![x, y] ∈ γ.1} := fun p ↦
          ⟨p.1 1, by
            have h1 := Finset.mem_filter.mp p.2
            have h2 := Finset.mem_filter.mp h1.1
            have hpeq : ![x, p.1 1] = p.1 := by
              ext i; fin_cases i
              · exact h1.2.symm
              · rfl
            rw [hpeq]; exact h2.2.1⟩
        have hfy_inj : Function.Injective fy := by
          intro p₁ p₂ hEq
          have hy : p₁.1 1 = p₂.1 1 := congrArg Subtype.val hEq
          have hx1 := (Finset.mem_filter.mp p₁.2).2
          have hx2 := (Finset.mem_filter.mp p₂.2).2
          refine Subtype.ext ?_
          ext i
          fin_cases i
          · exact hx1.trans hx2.symm
          · exact hy
        let _ : Finite {y : ℝ // ![x, y] ∈ γ.1} :=
          Set.Finite.to_subtype ((decomp γ).vert_card_le x).1
        calc (Pbad.filter fun p ↦ p 0 = x).card
            = Nat.card {p // p ∈ Pbad.filter fun p ↦ p 0 = x} := by
              rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          _ ≤ Nat.card {y : ℝ // ![x, y] ∈ γ.1} := Nat.card_le_card_of_injective fy hfy_inj
          _ ≤ d := ((decomp γ).vert_card_le x).2
      calc Pbad.card ≤ ∑ x ∈ (decomp γ).badX, (Pbad.filter fun p ↦ p 0 = x).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ (decomp γ).badX, d := Finset.sum_le_sum hfibre
        _ = (decomp γ).badX.card * d := by simp
        _ ≤ (d ^ 2 + d) * d := Nat.mul_le_mul_right d (decomp γ).badX_card
        _ = d ^ 3 + d ^ 2 := by ring
    have hgood_le : Pgood.card ≤ (γEdges γ).card + (d ^ 3 + d ^ 2 + d) := by
      let BIdx := Σ j : Fin ((decomp γ).badX.card + 1), Fin ((decomp γ).branchCount j)
      have hcov : Pgood ⊆ (Finset.univ : Finset BIdx).biUnion fun b ↦
          branchPoints (decomp γ) P b := by
        intro p hp
        obtain ⟨hpP, hpγ, hpnot⟩ := Finset.mem_filter.mp hp
        obtain ⟨b, ⟨hdom, hfn⟩, -⟩ := (decomp γ).existsUnique_branch hpγ hpnot
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
          (mem_branchPoints_iff _ _ _ _).mpr ⟨hpP, hdom, hfn⟩⟩
      let bEdges : BIdx → Finset (Sym2 V) := fun b ↦
        (Finset.univ : Finset (Sym2 V)).filter fun e ↦
          ∃ u v : V, s(u, v) = e ∧ IsConsecOnBranch (decomp γ) P b u.1 v.1
      have hbEdges_disj : Set.PairwiseDisjoint (Set.univ : Set BIdx) bEdges := by
        intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨-, u₁, v₁, rfl, hc₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨-, u₂, v₂, hsym, hc₂⟩ := Finset.mem_filter.mp he₂
        have hu_in : u₁.1 ∈ branchPoints (decomp γ) P b₂ := by
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hc₂.1
          · exact hc₂.2.1
        have hu_γ : u₁.1 ∈ γ.1 := mem_curve_of_mem_branchPoints (decomp γ) hc₁.1
        have hu₁_m := (mem_branchPoints_iff _ _ _ _).mp hc₁.1
        have hu₂_m := (mem_branchPoints_iff _ _ _ _).mp hu_in
        have huniq := (decomp γ).existsUnique_branch hu_γ (notMem_of_mem_gapInterval hu₁_m.2.1)
        exact hne (huniq.unique ⟨hu₁_m.2.1, hu₁_m.2.2⟩ ⟨hu₂_m.2.1, hu₂_m.2.2⟩)
      have hbEdges_sub : (Finset.univ : Finset BIdx).biUnion bEdges ⊆ γEdges γ := by
        intro e he
        obtain ⟨b, -, heb⟩ := Finset.mem_biUnion.mp he
        obtain ⟨-, u, v, rfl, hc⟩ := Finset.mem_filter.mp heb
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_, b, u, v, rfl, hc⟩
        exact G.mem_edgeSet.mpr ⟨γ, b, Or.inl hc⟩
      have hBIdx_card : Fintype.card BIdx ≤ d ^ 3 + d ^ 2 + d := by
        rw [Fintype.card_sigma]
        calc ∑ j : Fin ((decomp γ).badX.card + 1), Fintype.card (Fin ((decomp γ).branchCount j))
            = ∑ j : Fin ((decomp γ).badX.card + 1), (decomp γ).branchCount j := by simp
          _ ≤ ∑ _j : Fin ((decomp γ).badX.card + 1), d :=
              Finset.sum_le_sum fun j _ ↦ (decomp γ).branchCount_le j
          _ = ((decomp γ).badX.card + 1) * d := by simp
          _ ≤ (d ^ 2 + d + 1) * d :=
              Nat.mul_le_mul_right d (Nat.add_le_add_right (decomp γ).badX_card 1)
          _ = d ^ 3 + d ^ 2 + d := by ring
      calc Pgood.card
          ≤ ∑ b : BIdx, (branchPoints (decomp γ) P b).card :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ b : BIdx, ((bEdges b).card + 1) :=
            Finset.sum_le_sum fun b _ ↦ by
              convert card_branchPoints_le_consec_add_one (decomp γ) P b
        _ = (∑ b : BIdx, (bEdges b).card) + Fintype.card BIdx := by
            rw [Finset.sum_add_distrib]; simp
        _ = ((Finset.univ : Finset BIdx).biUnion bEdges).card + Fintype.card BIdx := by
            rw [Finset.card_biUnion
              (fun b₁ _ b₂ _ hne ↦ hbEdges_disj (by simp) (by simp) hne)]
        _ ≤ (γEdges γ).card + (d ^ 3 + d ^ 2 + d) :=
            Nat.add_le_add (Finset.card_le_card hbEdges_sub) hBIdx_card
    omega
  have hdouble : ∑ γ : 𝒞_nv, (γEdges γ).card ≤ (M - 1) * G.edgeSet.ncard := by
    have hswap : ∑ γ : 𝒞_nv, (γEdges γ).card =
        ∑ e ∈ G.edgeFinset, ((Finset.univ : Finset 𝒞_nv).filter fun γ ↦ e ∈ γEdges γ).card := by
      simp only [Finset.card_filter, γEdges]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      simp [he]
    rw [hswap]
    have hedge_mult : ∀ e ∈ G.edgeFinset,
        ((Finset.univ : Finset 𝒞_nv).filter fun γ ↦ e ∈ γEdges γ).card ≤ M - 1 := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv_ne : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      by_contra hge
      push Not at hge
      have hMle : M ≤ ((Finset.univ : Finset 𝒞_nv).filter fun γ ↦ s(u, v) ∈ γEdges γ).card := by
        omega
      obtain ⟨Bsub, hBsub, hBM⟩ := Finset.exists_subset_card_eq hMle
      let B : Finset (Set (Fin 2 → ℝ)) := Bsub.image Subtype.val
      have hBcard : B.card = M := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hBM]
      have hAcard : ({u.1, v.1} : Finset (Fin 2 → ℝ)).card = 2 :=
        Finset.card_pair fun hEq ↦ huv_ne (Subtype.ext hEq)
      refine hK2M ⟨{u.1, v.1}, B, ?_, ?_, hAcard, hBcard, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact u.2
        · rw [Finset.mem_singleton.mp hp]; exact v.2
      · intro γ hγ
        obtain ⟨γ', -, rfl⟩ := Finset.mem_image.mp hγ
        exact hnv_sub γ'.2
      · intro p hp γ hγ
        obtain ⟨γ', hγ'B, rfl⟩ := Finset.mem_image.mp hγ
        have hmemE : s(u, v) ∈ γEdges γ' := (Finset.mem_filter.mp (hBsub hγ'B)).2
        obtain ⟨-, b, u', v', hsym, hc⟩ := Finset.mem_filter.mp hmemE
        have hu'_γ : u'.1 ∈ γ'.1 := mem_curve_of_mem_branchPoints (decomp γ') hc.1
        have hv'_γ : v'.1 ∈ γ'.1 := mem_curve_of_mem_branchPoints (decomp γ') hc.2.1
        rcases Finset.mem_insert.mp hp with rfl | hp
        · rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hu'_γ
          · exact hv'_γ
        · rw [Finset.mem_singleton.mp hp]
          rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hv'_γ
          · exact hu'_γ
    calc ∑ e ∈ G.edgeFinset, ((Finset.univ : Finset 𝒞_nv).filter fun γ ↦ e ∈ γEdges γ).card
        ≤ ∑ _e ∈ G.edgeFinset, (M - 1) := Finset.sum_le_sum hedge_mult
      _ = G.edgeFinset.card * (M - 1) := by simp
      _ = (M - 1) * G.edgeSet.ncard := by
          rw [mul_comm, ← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  have hsum_nv : ((P ×ˢ 𝒞_nv).filter fun pc ↦ pc.1 ∈ pc.2).card =
      ∑ γ : 𝒞_nv, (P.filter fun p ↦ p ∈ γ.1).card := by
    have h1 : ((P ×ˢ 𝒞_nv).filter fun pc ↦ pc.1 ∈ pc.2).card =
        ∑ γ ∈ 𝒞_nv, (P.filter fun p ↦ p ∈ γ).card := by
      simp only [Finset.card_filter, Finset.sum_product_right]
    rw [h1, ← Finset.sum_coe_sort 𝒞_nv]
  rw [hsum_nv]
  calc ∑ γ : 𝒞_nv, (P.filter fun p ↦ p ∈ γ.1).card
      ≤ ∑ γ : 𝒞_nv, ((γEdges γ).card + (2 * d ^ 3 + 2 * d ^ 2 + d)) :=
        Finset.sum_le_sum fun γ _ ↦ hper_curve γ
    _ = (∑ γ : 𝒞_nv, (γEdges γ).card) + (2 * d ^ 3 + 2 * d ^ 2 + d) * 𝒞_nv.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          smul_eq_mul, mul_comm]
    _ ≤ (M - 1) * G.edgeSet.ncard + (2 * d ^ 3 + 2 * d ^ 2 + d) * 𝒞_nv.card :=
        Nat.add_le_add_right hdouble _

private lemma real_pach_sharir_algebra (d M inc pCard cCard eCard crCard : ℕ)
    (hcross : 4 * pCard < eCard → eCard ^ 3 ≤ 64 * crCard * pCard ^ 2)
    (hcr : crCard ≤ d ^ 2 * cCard ^ 2)
    (htot : inc ≤ pCard + M * eCard + (2 * d ^ 3 + 2 * d ^ 2 + d) * cCard) :
    (inc : ℝ) ≤
      (4 * (M : ℝ) * ((d : ℝ) + 1) + 2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + (d : ℝ) + 5) *
        ((pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ) + (pCard : ℝ) + (cCard : ℝ)) := by
  let C : ℝ := 4 * (M : ℝ) * ((d : ℝ) + 1) + 2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + (d : ℝ) + 5
  have hRHS_nonneg : 0 ≤ (pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hedge_real : (eCard : ℝ) ≤
      4 * (pCard : ℝ) +
        4 * ((d : ℝ) + 1) * (pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ) := by
    by_cases hsparse : eCard ≤ 4 * pCard
    · have h1 : (eCard : ℝ) ≤ 4 * (pCard : ℝ) := by exact_mod_cast hsparse
      have h2 : 0 ≤ 4 * ((d : ℝ) + 1) * (pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ) :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    · push Not at hsparse
      have hpow3 : (eCard : ℝ) ^ 3 ≤
          (4 * ((d : ℝ) + 1) * (pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
        have h1 : (eCard : ℝ) ^ 3 ≤ 64 * (crCard : ℝ) * (pCard : ℝ) ^ 2 := by
          exact_mod_cast hcross hsparse
        have h2 : (crCard : ℝ) ≤ (d : ℝ) ^ 2 * (cCard : ℝ) ^ 2 := by exact_mod_cast hcr
        have h5 : (d : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 := by
          have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith [sq_nonneg (d : ℝ)]
        have h6 : (4 * ((d : ℝ) + 1) * (pCard : ℝ) ^ (2 / 3 : ℝ) *
              (cCard : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
            64 * ((d : ℝ) + 1) ^ 3 * (pCard : ℝ) ^ 2 * (cCard : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, nat_rpow_two_thirds_cube, nat_rpow_two_thirds_cube]
          ring
        rw [h6]
        calc (eCard : ℝ) ^ 3
            ≤ 64 * (crCard : ℝ) * (pCard : ℝ) ^ 2 := h1
          _ ≤ 64 * ((d : ℝ) ^ 2 * (cCard : ℝ) ^ 2) * (pCard : ℝ) ^ 2 := by gcongr
          _ ≤ 64 * (((d : ℝ) + 1) ^ 3 * (cCard : ℝ) ^ 2) * (pCard : ℝ) ^ 2 := by gcongr
          _ = 64 * ((d : ℝ) + 1) ^ 3 * (pCard : ℝ) ^ 2 * (cCard : ℝ) ^ 2 := by ring
      have hroot : (eCard : ℝ) ≤
          4 * ((d : ℝ) + 1) * (pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ) :=
        le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
          (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hpow3
      linarith [show (0 : ℝ) ≤ 4 * (pCard : ℝ) by positivity]
  have htot_real : (inc : ℝ) ≤ (pCard : ℝ) + (M : ℝ) * (eCard : ℝ) +
      (2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + (d : ℝ)) * (cCard : ℝ) := by exact_mod_cast htot
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hP0 : (0 : ℝ) ≤ pCard := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ cCard := Nat.cast_nonneg _
  have hMe : (M : ℝ) * (eCard : ℝ) ≤
      4 * (M : ℝ) * (pCard : ℝ) +
        4 * (M : ℝ) * ((d : ℝ) + 1) *
          ((pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ)) := by
    calc (M : ℝ) * (eCard : ℝ)
        ≤ (M : ℝ) * (4 * (pCard : ℝ) +
            4 * ((d : ℝ) + 1) * (pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hedge_real hM0
      _ = 4 * (M : ℝ) * (pCard : ℝ) +
            4 * (M : ℝ) * ((d : ℝ) + 1) *
              ((pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ)) := by ring
  have hC_ge1 : 4 * (M : ℝ) * ((d : ℝ) + 1) ≤ C := by dsimp [C]; nlinarith [sq_nonneg (d : ℝ)]
  have hC_ge2 : 1 + 4 * (M : ℝ) ≤ C := by dsimp [C]; nlinarith [sq_nonneg (d : ℝ)]
  have hC_ge3 : 2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + (d : ℝ) ≤ C := by
    dsimp [C]; nlinarith [sq_nonneg (d : ℝ)]
  have h1 := mul_le_mul_of_nonneg_right hC_ge1 hRHS_nonneg
  have h2 := mul_le_mul_of_nonneg_right hC_ge2 hP0
  have h3 := mul_le_mul_of_nonneg_right hC_ge3 hC0
  change (inc : ℝ) ≤ C * ((pCard : ℝ) ^ (2 / 3 : ℝ) * (cCard : ℝ) ^ (2 / 3 : ℝ) +
    (pCard : ℝ) + (cCard : ℝ))
  linarith

/-- **Pach–Sharir real algebraic plane-curve incidence theorem (unconditional proof)**:
for every degree bound `d : ℕ` and multiplicity bound `M : ℕ`, there exists `C > 0` such that
every finite point set `P ⊆ ℝ²` and finite family `𝒞` of irreducible real algebraic plane curves
of degree at most `d` without a `K_{2, M}` incidence subconfiguration satisfies
`I(P, 𝒞) ≤ C · (|P|^{2/3} |𝒞|^{2/3} + |P| + |𝒞|)`. -/
theorem pach_sharir_real_irr_curve_incidences_proof (d M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
        (∀ γ ∈ 𝒞, ∃ g : MvPolynomial (Fin 2) ℝ,
          Irreducible g ∧ g.totalDegree ≤ d ∧
            γ = MvPolynomial.zeroLocus ℝ (Ideal.span {g})) →
        (¬ ∃ A B, A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = 2 ∧ B.card = M ∧
          ∀ p ∈ A, ∀ γ ∈ B, p ∈ γ) →
        let _ := Classical.decPred fun pc : (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦ pc.1 ∈ pc.2
        (((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  classical
  let C : ℝ := 4 * (M : ℝ) * ((d : ℝ) + 1) + 2 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + (d : ℝ) + 5
  refine ⟨C, by positivity, ?_⟩
  intro P 𝒞 h𝒞 hK2M
  dsimp only
  set inc := ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card
  have hRHS_nonneg : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases hM2 : M < 2
  · have hinc_le : inc ≤ 𝒞.card := by
      convert card_incidences_le_of_M_lt_two hM2 P 𝒞 hK2M
    have hC1 : (1 : ℝ) ≤ C := by dsimp [C]; nlinarith [show (0 : ℝ) ≤ d by positivity]
    have hinc_r : (inc : ℝ) ≤ (𝒞.card : ℝ) := by exact_mod_cast hinc_le
    nlinarith [show (0 : ℝ) ≤ P.card by positivity, show (0 : ℝ) ≤ 𝒞.card by positivity]
  push Not at hM2
  have hpoly : ∀ γ : 𝒞, ∃ g : MvPolynomial (Fin 2) ℝ,
      Irreducible g ∧ g.totalDegree ≤ d ∧ γ.1 = MvPolynomial.zeroLocus ℝ (Ideal.span {g}) :=
    fun γ ↦ h𝒞 γ.1 γ.2
  choose gOf hgIrr hgDeg hgZero using hpoly
  let 𝒞_vert : Finset (Set (Fin 2 → ℝ)) :=
    𝒞.filter fun γ ↦ ∃ h : γ ∈ 𝒞, (toBiv (gOf ⟨γ, h⟩)).natDegree = 0
  let 𝒞_nv : Finset (Set (Fin 2 → ℝ)) :=
    𝒞.filter fun γ ↦ ∃ h : γ ∈ 𝒞, 1 ≤ (toBiv (gOf ⟨γ, h⟩)).natDegree
  have h𝒞_split : inc ≤ ((P ×ˢ 𝒞_vert).filter fun pc ↦ pc.1 ∈ pc.2).card +
      ((P ×ˢ 𝒞_nv).filter fun pc ↦ pc.1 ∈ pc.2).card := by
    have hsub : (P ×ˢ 𝒞).filter (fun pc ↦ pc.1 ∈ pc.2) ⊆
        ((P ×ˢ 𝒞_vert).filter fun pc ↦ pc.1 ∈ pc.2) ∪
          ((P ×ˢ 𝒞_nv).filter fun pc ↦ pc.1 ∈ pc.2) := by
      intro pc hpc
      obtain ⟨hmem, hinc⟩ := Finset.mem_filter.mp hpc
      obtain ⟨hpP, hγ𝒞⟩ := Finset.mem_product.mp hmem
      by_cases hv : (toBiv (gOf ⟨pc.2, hγ𝒞⟩)).natDegree = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hpP, Finset.mem_filter.mpr ⟨hγ𝒞, hγ𝒞, hv⟩⟩, hinc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hpP, Finset.mem_filter.mpr ⟨hγ𝒞, hγ𝒞, by omega⟩⟩, hinc⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hvert_bound : ((P ×ˢ 𝒞_vert).filter fun pc ↦ pc.1 ∈ pc.2).card ≤ P.card := by
    have hsum : ((P ×ˢ 𝒞_vert).filter fun pc ↦ pc.1 ∈ pc.2).card =
        ∑ p ∈ P, (𝒞_vert.filter fun γ ↦ p ∈ γ).card := by
      simp only [Finset.card_filter, Finset.sum_product]
    rw [hsum]
    calc ∑ p ∈ P, (𝒞_vert.filter fun γ ↦ p ∈ γ).card
        ≤ ∑ _p ∈ P, 1 := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.card_le_one.mpr fun γ₁ h₁ γ₂ h₂ ↦ ?_
          obtain ⟨hγ₁v, hp₁⟩ := Finset.mem_filter.mp h₁
          obtain ⟨hγ₂v, hp₂⟩ := Finset.mem_filter.mp h₂
          obtain ⟨_, hγ₁𝒞, hv₁⟩ := Finset.mem_filter.mp hγ₁v
          obtain ⟨_, hγ₂𝒞, hv₂⟩ := Finset.mem_filter.mp hγ₂v
          by_contra hne
          have hdisj := disjoint_vertical_irr_curves (hgIrr ⟨γ₁, hγ₁𝒞⟩) (hgIrr ⟨γ₂, hγ₂𝒞⟩)
            hv₁ hv₂ (by rw [← hgZero ⟨γ₁, hγ₁𝒞⟩, ← hgZero ⟨γ₂, hγ₂𝒞⟩]; exact hne)
          exact Set.disjoint_left.mp hdisj
            ((hgZero ⟨γ₁, hγ₁𝒞⟩).subset hp₁) ((hgZero ⟨γ₂, hγ₂𝒞⟩).subset hp₂)
      _ = P.card := by simp
  have hnv_sub : 𝒞_nv ⊆ 𝒞 := Finset.filter_subset _ _
  have hnv_card_le : 𝒞_nv.card ≤ 𝒞.card := Finset.card_le_card hnv_sub
  have hdecomp_ex : ∀ γ : 𝒞_nv, Nonempty (CurveDecomp d γ.1) := by
    intro γ
    obtain ⟨_, hγ𝒞', hdeg1⟩ := Finset.mem_filter.mp γ.2
    have hZ := hgZero ⟨γ.1, hγ𝒞'⟩
    have := exists_curveDecomp (hgIrr ⟨γ.1, hγ𝒞'⟩) (hgDeg ⟨γ.1, hγ𝒞'⟩) hdeg1
    rwa [← hZ] at this
  let decomp : ∀ γ : 𝒞_nv, CurveDecomp d γ.1 := fun γ ↦ Classical.choice (hdecomp_ex γ)
  let V := {p : Fin 2 → ℝ // p ∈ P}
  let G := consecGraph P 𝒞_nv decomp
  let Xall : Finset ℝ := P.image (fun p ↦ p 0)
  let xs : List ℝ := Xall.sort (· ≤ ·)
  have hxs_strict : xs.Pairwise (· < ·) := by
    have hle := Xall.pairwise_sort (· ≤ ·)
    have hnd := Xall.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun hEq ↦ hij.ne ((List.Nodup.getElem_inj_iff hnd).mp hEq))
  have hmem_xs : ∀ p : V, p.1 0 ∈ xs := fun p ↦
    (Xall.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩)
  have hedge_wit : ∀ e : G.edgeSet,
      ∃ (γ : 𝒞_nv) (b : Σ j : Fin ((decomp γ).badX.card + 1), Fin ((decomp γ).branchCount j))
        (u v : V), s(u, v) = e.1 ∧ IsConsecOnBranch (decomp γ) P b u.1 v.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨γ, b, h⟩ := G.mem_edgeSet.mp he
    rcases h with h | h
    · exact ⟨γ, b, u, v, rfl, h⟩
    · exact ⟨γ, b, v, u, Sym2.eq_swap, h⟩
  choose eCurve eBranch eU eV eSym eConsec using hedge_wit
  let D : PLDrawing G := {
    pos := fun u ↦ u.1
    chain := fun u v h ↦
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
      if u.1 0 < v.1 0 then
        arcChain xs ((decomp (eCurve e)).branchFn (eBranch e).1 (eBranch e).2) (u.1 0) (v.1 0)
      else
        (arcChain xs ((decomp (eCurve e)).branchFn (eBranch e).1 (eBranch e).2) (v.1 0)
          (u.1 0)).reverse
    chain_length := fun u v h ↦ by
      dsimp only
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
      have hne_x : u.1 0 ≠ v.1 0 := by
        rcases Sym2.eq_iff.mp (eSym e) with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [← hu, ← hv]; exact (eConsec e).2.2.1.ne
        · rw [← hu, ← hv]; exact (eConsec e).2.2.1.ne'
      split_ifs with hlt
      · exact arcChain_length hxs_strict _ (hmem_xs u) (hmem_xs v) hlt
      · rw [List.length_reverse]
        exact arcChain_length hxs_strict _ (hmem_xs v) (hmem_xs u)
          (lt_of_le_of_ne (le_of_not_gt hlt) hne_x.symm)
    chain_head := fun u v h ↦ by
      dsimp only
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
      have heq_fn : ∀ w : V, w = eU e ∨ w = eV e →
          ![w.1 0, (decomp (eCurve e)).branchFn (eBranch e).1 (eBranch e).2 (w.1 0)] = w.1 := by
        intro w hw
        have hbp : w.1 ∈ branchPoints (decomp (eCurve e)) P (eBranch e) := by
          rcases hw with rfl | rfl
          · exact (eConsec e).1
          · exact (eConsec e).2.1
        have hfn := ((mem_branchPoints_iff _ _ _ _).mp hbp).2.2
        ext i; fin_cases i <;> simp [hfn]
      have hne_x : u.1 0 ≠ v.1 0 := by
        rcases Sym2.eq_iff.mp (eSym e) with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [← hu, ← hv]; exact (eConsec e).2.2.1.ne
        · rw [← hu, ← hv]; exact (eConsec e).2.2.1.ne'
      have hu_in : u = eU e ∨ u = eV e := by
        rcases Sym2.eq_iff.mp (eSym e) with ⟨hu, _⟩ | ⟨_, hv⟩
        · exact Or.inl hu.symm
        · exact Or.inr hv.symm
      split_ifs with hlt
      · rw [arcChain_head hxs_strict _ (hmem_xs u) hlt.le, heq_fn u hu_in]
      · rw [List.head?_reverse, arcChain_last hxs_strict _ (hmem_xs u)
          (lt_of_le_of_ne (le_of_not_gt hlt) hne_x.symm).le, heq_fn u hu_in]
    chain_last := fun u v h ↦ by
      dsimp only
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
      have heq_fn : ∀ w : V, w = eU e ∨ w = eV e →
          ![w.1 0, (decomp (eCurve e)).branchFn (eBranch e).1 (eBranch e).2 (w.1 0)] = w.1 := by
        intro w hw
        have hbp : w.1 ∈ branchPoints (decomp (eCurve e)) P (eBranch e) := by
          rcases hw with rfl | rfl
          · exact (eConsec e).1
          · exact (eConsec e).2.1
        have hfn := ((mem_branchPoints_iff _ _ _ _).mp hbp).2.2
        ext i; fin_cases i <;> simp [hfn]
      have hne_x : u.1 0 ≠ v.1 0 := by
        rcases Sym2.eq_iff.mp (eSym e) with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [← hu, ← hv]; exact (eConsec e).2.2.1.ne
        · rw [← hu, ← hv]; exact (eConsec e).2.2.1.ne'
      have hv_in : v = eU e ∨ v = eV e := by
        rcases Sym2.eq_iff.mp (eSym e) with ⟨_, hv⟩ | ⟨hu, _⟩
        · exact Or.inr hv.symm
        · exact Or.inl hu.symm
      split_ifs with hlt
      · rw [arcChain_last hxs_strict _ (hmem_xs v) hlt.le, heq_fn v hv_in]
      · rw [List.getLast?_reverse, arcChain_head hxs_strict _ (hmem_xs v)
          (lt_of_le_of_ne (le_of_not_gt hlt) hne_x.symm).le, heq_fn v hv_in]
    chain_symm := fun u v h ↦ by
      dsimp only
      have he_eq : (⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) =
          ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
      have hne_x : u.1 0 ≠ v.1 0 := by
        let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
        rcases Sym2.eq_iff.mp (eSym e) with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [← hu, ← hv]; exact (eConsec e).2.2.1.ne
        · rw [← hu, ← hv]; exact (eConsec e).2.2.1.ne'
      rw [he_eq]
      by_cases hlt : u.1 0 < v.1 0
      · have hgt : ¬ v.1 0 < u.1 0 := not_lt.mpr hlt.le
        simp only [hlt, hgt, ↓reduceIte]
      · have hgt : v.1 0 < u.1 0 := lt_of_le_of_ne (le_of_not_gt hlt) hne_x.symm
        simp only [hlt, hgt, ↓reduceIte, List.reverse_reverse] }
  have htrace_eq : ∀ {u v : V} (h : G.Adj u v),
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
      plTrace (D.chain h) =
        plTrace (arcChain xs ((decomp (eCurve e)).branchFn (eBranch e).1 (eBranch e).2)
          ((eU e).1 0) ((eV e).1 0)) := by
    intro u v h
    dsimp only [D]
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
    have hlt_e : (eU e).1 0 < (eV e).1 0 := (eConsec e).2.2.1
    rcases Sym2.eq_iff.mp (eSym e) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hlt : u.1 0 < v.1 0 := by rw [← hu, ← hv]; exact hlt_e
      simp only [e, hlt, ↓reduceIte, hu, hv]
    · have hgt : ¬ (u.1 0 < v.1 0) := by rw [← hu, ← hv]; exact not_lt.mpr hlt_e.le
      simp only [e, hgt, ↓reduceIte, hu, hv, plTrace_reverse]
  have hcr_bound : D.indCrossingCount ≤ d ^ 2 * 𝒞.card ^ 2 := by
    have h1 := indCrossingCount_consecGraph_le P 𝒞 𝒞_nv hnv_sub gOf hgIrr hgDeg hgZero
      decomp xs hxs_strict eCurve eBranch eU eV eSym eConsec D htrace_eq
    have h2 : 𝒞_nv.card ^ 2 ≤ 𝒞.card ^ 2 := Nat.pow_le_pow_left hnv_card_le 2
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  have hnv_inc_bound :
      ((P ×ˢ 𝒞_nv).filter fun pc ↦ pc.1 ∈ pc.2).card ≤
        (M - 1) * G.edgeSet.ncard + (2 * d ^ 3 + 2 * d ^ 2 + d) * 𝒞_nv.card := by
    convert card_incidences_nv_le hM2 P 𝒞 𝒞_nv hnv_sub hK2M decomp
  have hVcard : Nat.card V = P.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcross : 4 * P.card < G.edgeSet.ncard →
      G.edgeSet.ncard ^ 3 ≤ 64 * D.indCrossingCount * P.card ^ 2 := fun hlt ↦ by
    have h := D.ncard_edgeSet_pow_three_le_indCrossingCount (by rw [hVcard]; omega)
    rwa [hVcard] at h
  have htot : inc ≤ P.card + M * G.edgeSet.ncard + (2 * d ^ 3 + 2 * d ^ 2 + d) * 𝒞.card := by
    have h1 : (2 * d ^ 3 + 2 * d ^ 2 + d) * 𝒞_nv.card ≤
        (2 * d ^ 3 + 2 * d ^ 2 + d) * 𝒞.card := Nat.mul_le_mul_left _ hnv_card_le
    have h2 : (M - 1) * G.edgeSet.ncard ≤ M * G.edgeSet.ncard :=
      Nat.mul_le_mul_right _ (Nat.sub_le M 1)
    omega
  exact real_pach_sharir_algebra d M inc P.card 𝒞.card G.edgeSet.ncard D.indCrossingCount
    hcross hcr_bound htot

end PachSharirProof

end PaperLib.PlanarIncidence
