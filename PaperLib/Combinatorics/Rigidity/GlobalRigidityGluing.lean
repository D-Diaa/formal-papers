module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GortlerHealyThurston
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.AsimowRoth

public import PaperLib.Combinatorics.SimpleGraph.ChromaticCut
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generic Global Rigidity of Graphs, Vertex-Cut Gluing, and Global Linking

This module develops graph-level generic $d$-dimensional global rigidity, vertex-cut gluing across
complete overlaps of size at least $d + 1$, globally linked vertex pairs, and hyperplane-reflection
obstructions to global linking, all under standard Lean axioms:

1. **General-$d$ symbolic stress-rank specialization and generic invariance**:
   `EuclideanGeometry.exists_stressMatrix_rank_generic_of_exists_dim` generalizes symbolic
   Cramer/adjugate stress-basis specialization from $\mathbb{R}^2$ to arbitrary $\mathbb{R}^d$,
   yielding `EuclideanGeometry.isGloballyRigid_iff_of_isGenericConfig` for all finite graphs and
   all dimensions $d \in \mathbb{N}$.
2. **Graph-level generic global rigidity (`SimpleGraph.IsGloballyRigidGraph`)**:
   monotonicity, graph-isomorphism invariance, equivalence across all generic configurations,
   reduction to $d$-rigidity (`SimpleGraph.IsGloballyRigidGraph.isRigidGraph`), small-graph
   characterization (`SimpleGraph.isGloballyRigidGraph_iff_eq_top_of_card_le`), and Hendrickson's
   necessary conditions (`SimpleGraph.IsGloballyRigidGraph.hendrickson`).
3. **Gluing theorem (`SimpleGraph.isGloballyRigidGraph_sup_iff`)**:
   if $G_1$ and $G_2$ are supported on $S_1, S_2 \subseteq V$ with $S_1 \cup S_2 = V$,
   $|S_1|, |S_2| \ge d + 1$, and both $G_1[S_1]$ and $G_2[S_2]$ are globally $d$-rigid ($d \ge 1$),
   then $G_1 \sqcup G_2$ is globally $d$-rigid if and only if $|S_1 \cap S_2| \ge d + 1$.
4. **Globally linked pairs and closure**:
   `SimpleGraph.IsGloballyLinked` and `SimpleGraph.globallyLinkedClosure`, idempotence of the
   closure, edge-addition invariance for globally linked pairs, characterization of global rigidity
   via `globallyLinkedClosure G d = ⊤`, and the hyperplane-folding non-linking obstruction across
   vertex cuts of size at most $d$ (`SimpleGraph.not_isGloballyLinked_of_isSeparator`).
5. **Nontrivial witnesses**:
   $\mathrm{Fin}\,4$, $\mathrm{Fin}\,5$, and $\mathrm{Fin}\,6$ witnesses separating $K_4$,
   the planar diamond, two $K_3$'s glued along an edge, two $K_4$'s glued along a triangle, and
   two $K_4$'s glued along an edge in $\mathbb{R}^2$.

## Main declarations

* `EuclideanGeometry.exists_stressMatrix_rank_generic_of_exists_dim`,
  `EuclideanGeometry.isGloballyRigid_iff_of_isGenericConfig`
* `SimpleGraph.IsGloballyRigidGraph`, `SimpleGraph.isGloballyRigidGraph_iff_forall_isGenericConfig`,
  `SimpleGraph.IsGloballyRigidGraph.isRigidGraph`,
  `SimpleGraph.isGloballyRigidGraph_iff_eq_top_of_card_le`,
  `SimpleGraph.IsGloballyRigidGraph.hendrickson`, `SimpleGraph.isGloballyRigidGraph_sup_iff`
* `SimpleGraph.IsGloballyLinked`, `SimpleGraph.globallyLinkedClosure`,
  `SimpleGraph.le_globallyLinkedClosure`, `SimpleGraph.globallyLinkedClosure_idem`,
  `SimpleGraph.isGloballyRigidGraph_iff_globallyLinkedClosure_eq_top`,
  `SimpleGraph.isGloballyRigidGraph_addEdge_iff_of_isGloballyLinked`,
  `SimpleGraph.not_isGloballyLinked_of_isSeparator`
-/

public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

section StressRankPropagationDim

private def flatConfigDim {V : Type*} {d : ℕ} (p : V → EuclideanSpace ℝ (Fin d)) :
    V × Fin d → ℝ :=
  fun x ↦ p x.1 x.2

private def edgeStressDim {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : H.edgeSet → ℝ) : V → V → ℝ :=
  fun i j ↦ if h : H.Adj i j then w ⟨s(i, j), H.mem_edgeSet.mpr h⟩ else 0

private lemma isFrameworkStress_edgeStressDim {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : H.edgeSet → ℝ) : IsFrameworkStress H (edgeStressDim H w) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ by simp [edgeStressDim, hij]⟩
  by_cases h : H.Adj i j
  · have h' : H.Adj j i := h.symm
    simp only [edgeStressDim, h, h', ↓reduceDIte]
    congr 1; exact Subtype.ext Sym2.eq_swap
  · have h' : ¬ H.Adj j i := fun hji ↦ h hji.symm
    simp [edgeStressDim, h, h']

private noncomputable def eqMatrixPolyDim {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (d : ℕ) :
    Matrix (V × Fin d) H.edgeSet (MvPolynomial (V × Fin d) ℚ) :=
  Matrix.of fun vk e ↦
    ∑ u : V, if s(vk.1, u) = e.1 then
      MvPolynomial.X (vk.1, vk.2) - MvPolynomial.X (u, vk.2) else 0

private lemma aeval_eqMatrixPolyDim_mulVec {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V → EuclideanSpace ℝ (Fin d)) (w : H.edgeSet → ℝ) (v : V) (k : Fin d) :
    ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x)) *ᵥ w) (v, k) =
      (∑ u : V, edgeStressDim H w v u • (x v - x u)) k := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eqMatrixPolyDim, Matrix.of_apply,
    map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  change _ = (EuclideanSpace.proj k) (∑ u : V, edgeStressDim H w v u • (x v - x u))
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hadj : H.Adj v u
  · let e0 : H.edgeSet := ⟨s(v, u), H.mem_edgeSet.mpr hadj⟩
    rw [Finset.sum_eq_single e0]
    · simp only [e0, ↓reduceIte, map_sub, MvPolynomial.aeval_X, flatConfigDim,
        edgeStressDim, hadj, ↓reduceDIte, map_smul, smul_eq_mul]
      exact mul_comm _ _
    · intro e _ hne
      have hne' : s(v, u) ≠ e.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ e0)).elim
  · have hsum0 : ∑ e : H.edgeSet,
        MvPolynomial.aeval (flatConfigDim x)
          (if s(v, u) = e.1 then MvPolynomial.X (v, k) - MvPolynomial.X (u, k)
            else (0 : MvPolynomial (V × Fin d) ℚ)) * w e = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : s(v, u) ≠ e.1 := fun h ↦ hadj (by simpa [← h] using e.2)
      simp [hne]
    rw [hsum0]
    simp [edgeStressDim, hadj]

private noncomputable def stressMatrixRing {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (ω : V → V → R) : Matrix V V R :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, ω i k else -ω i j

private lemma map_stressMatrixRing {V R S : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [CommRing S] (f : R →+* S) (ω : V → V → R) :
    (stressMatrixRing ω).map f = stressMatrixRing (fun i j ↦ f (ω i j)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [stressMatrixRing, map_sum]
  · simp [stressMatrixRing, hij]

private lemma stressMatrixRing_eq_stressMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (ω : V → V → ℝ) : stressMatrixRing ω = stressMatrix ω := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [stressMatrixRing]
  · simp [stressMatrixRing, hij]

/-- **General-$d$ Symbolic Stress-Basis Specialization**: for arbitrary $d \in \mathbb{N}$ and
$|V| \ge d + 2$, if $H$ has an infinitesimally rigid affinely spanning realization $q_0$ admitting
an equilibrium stress $\omega_0$ with $\mathrm{rank}(\Omega(\omega_0)) + d + 1 = |V|$, then every
generic realization $p \colon V \to \mathbb{R}^d$ of $H$ also admits an equilibrium stress of
stress-matrix rank $|V| - (d + 1)$. -/
theorem exists_stressMatrix_rank_generic_of_exists_dim {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {H : SimpleGraph V} (hV : d + 2 ≤ Fintype.card V)
    {q₀ : V → EuclideanSpace ℝ (Fin d)} (hq₀_aff : affineSpan ℝ (Set.range q₀) = ⊤)
    (hq₀_rig : IsInfinitesimallyRigid H q₀)
    (hω₀ : ∃ ω₀ : V → V → ℝ, IsEquilibriumStress H q₀ ω₀ ∧
      (stressMatrix ω₀).rank + d + 1 = Fintype.card V)
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress H p ω ∧
      (stressMatrix ω).rank + d + 1 = Fintype.card V := by
  classical
  obtain ⟨ω₀, hω₀_eq, hω₀_rk⟩ := hω₀
  let r : ℕ := d * Fintype.card V - (d + 1).choose 2
  have hker_dim : ∀ x : V → EuclideanSpace ℝ (Fin d),
      Module.finrank ℝ (LinearMap.ker
        ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))).mulVecLin) =
      Module.finrank ℝ (equilibriumStressSubmodule H x) := fun x ↦ by
    let eStress : LinearMap.ker
        ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))).mulVecLin ≃ₗ[ℝ]
        equilibriumStressSubmodule H x :=
      { toFun := fun w ↦ ⟨edgeStressDim H w.1, ⟨isFrameworkStress_edgeStressDim H w.1, fun v ↦ by
          ext k
          have h0 := congr_fun w.2 (v, k)
          rw [Matrix.mulVecLin_apply, aeval_eqMatrixPolyDim_mulVec H x w.1 v k] at h0
          simpa using h0⟩⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext <| by
          ext i j; by_cases h : H.Adj i j <;> simp [edgeStressDim, h]
        map_smul' := fun c w ↦ Subtype.ext <| by
          ext i j; by_cases h : H.Adj i j <;> simp [edgeStressDim, h]
        invFun := fun ω ↦
          ⟨fun e ↦ Sym2.lift ⟨fun i j ↦ ω.1 i j, ω.2.isFrameworkStress.symm⟩ e.1, by
          rw [LinearMap.mem_ker]
          ext ⟨v, k⟩
          rw [Matrix.mulVecLin_apply, aeval_eqMatrixPolyDim_mulVec]
          have hsame : edgeStressDim H
              (fun e : H.edgeSet ↦
                Sym2.lift ⟨fun i j ↦ ω.1 i j, ω.2.isFrameworkStress.symm⟩ e.1) = ω.1 := by
            ext i j
            by_cases h : H.Adj i j
            · simp [edgeStressDim, h]
            · simp [edgeStressDim, h, ω.2.isFrameworkStress.eq_zero_of_not_adj h]
          rw [hsame, ω.2.sum_smul_sub_eq_zero v]
          rfl⟩
        left_inv := fun w ↦ Subtype.ext <| by
          ext ⟨e, he⟩
          induction e using Sym2.inductionOn with
          | _ i j =>
            have hij : H.Adj i j := H.mem_edgeSet.mp he
            simp [edgeStressDim, hij]
        right_inv := fun ω ↦ Subtype.ext <| by
          ext i j
          by_cases h : H.Adj i j
          · simp [edgeStressDim, h]
          · simp [edgeStressDim, h, ω.2.isFrameworkStress.eq_zero_of_not_adj h] }
    exact eStress.finrank_eq
  have hrank_A : ∀ x : V → EuclideanSpace ℝ (Fin d),
      ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))).rank =
        Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap H x)) := fun x ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, hker_dim x] at hrn
    have hdual := H.finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap x
    rw [Nat.card_eq_fintype_card] at hdual
    change ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))).rank +
      Module.finrank ℝ (equilibriumStressSubmodule H x) = Fintype.card H.edgeSet at hrn
    omega
  have hrk_q₀ : ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim q₀))).rank = r := by
    have hrig := (isInfinitesimallyRigid_iff_finrank_range_eq H hq₀_aff).mp hq₀_rig
    have hch : (d + 1).choose 2 = d * (d + 1) / 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
    rw [hrank_A q₀, hrig]
    dsimp only [r]
    rw [hch, Nat.mul_comm d (Fintype.card V)]
  have hrk_le : ∀ x : V → EuclideanSpace ℝ (Fin d),
      ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))).rank ≤ r := fun x ↦ by
    rw [hrank_A x]
    have h1 := H.finrank_range_asimowRothRigidityMap_le_rigidityRank x
    have h2 := H.rigidityRank_add_choose_le (d := d) (by omega)
    dsimp only [r]
    omega
  obtain ⟨rows, cols, hdet_q₀⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrk_q₀.ge
  let Asub_poly : Matrix (Fin r) (Fin r) (MvPolynomial (V × Fin d) ℚ) :=
    (eqMatrixPolyDim H d).submatrix rows cols
  let Δ_poly : MvPolynomial (V × Fin d) ℚ := Asub_poly.det
  have hΔ_eval : ∀ x : V → EuclideanSpace ℝ (Fin d),
      MvPolynomial.aeval (flatConfigDim x) Δ_poly =
        (((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))).submatrix
          rows cols).det := fun x ↦ by
    dsimp only [Δ_poly, Asub_poly]
    change (MvPolynomial.aeval (flatConfigDim x)).toRingHom _ = _
    rw [RingHom.map_det]
    rfl
  have hΔ_q₀_ne : MvPolynomial.aeval (flatConfigDim q₀) Δ_poly ≠ 0 := by
    rw [hΔ_eval q₀]; exact hdet_q₀
  have hΔ_poly_ne : Δ_poly ≠ 0 := fun h0 ↦ hΔ_q₀_ne (by rw [h0, map_zero])
  have hΔ_p_ne : MvPolynomial.aeval (flatConfigDim p) Δ_poly ≠ 0 := fun h0 ↦
    hΔ_poly_ne (algebraicIndependent_iff.mp hp Δ_poly h0)
  let N_cols := {e : H.edgeSet // e ∉ Set.range cols}
  let v_poly : N_cols → H.edgeSet → MvPolynomial (V × Fin d) ℚ := fun e₀ e ↦
    if h : e ∈ Set.range cols then
      -(Asub_poly.adjugate *ᵥ fun i : Fin r ↦ eqMatrixPolyDim H d (rows i) e₀.1) h.choose
    else if e = e₀.1 then Δ_poly else 0
  have hv_poly_cols : ∀ (e₀ : N_cols) (j : Fin r),
      v_poly e₀ (cols j) =
        -(Asub_poly.adjugate *ᵥ fun i : Fin r ↦ eqMatrixPolyDim H d (rows i) e₀.1) j :=
    fun e₀ j ↦ by
      have hmem : cols j ∈ Set.range cols := ⟨j, rfl⟩
      simp only [v_poly, hmem, ↓reduceDIte]
      have hch : hmem.choose = j := cols.injective hmem.choose_spec
      rw [hch]
  have hv_poly_nonbasic : ∀ (e₀ : N_cols) (e : H.edgeSet), e ∉ Set.range cols →
      v_poly e₀ e = if e = e₀.1 then Δ_poly else 0 := fun e₀ e he ↦ by
    simp only [v_poly, he, ↓reduceDIte]
  have hv_ker : ∀ (x : V → EuclideanSpace ℝ (Fin d)),
      MvPolynomial.aeval (flatConfigDim x) Δ_poly ≠ 0 → ∀ e₀ : N_cols,
      ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))) *ᵥ
        (fun e ↦ MvPolynomial.aeval (flatConfigDim x) (v_poly e₀ e)) = 0 := by
    intro x hΔx e₀
    let Ax := (eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim x))
    let vx : H.edgeSet → ℝ := fun e ↦ MvPolynomial.aeval (flatConfigDim x) (v_poly e₀ e)
    have hrows_zero : ∀ i : Fin r, (Ax *ᵥ vx) (rows i) = 0 := fun i ↦ by
      have hsplit : (Ax *ᵥ vx) (rows i) =
          (∑ j : Fin r, Ax (rows i) (cols j) * vx (cols j)) +
          Ax (rows i) e₀.1 * vx e₀.1 := by
        simp only [Matrix.mulVec, dotProduct]
        let S : Finset H.edgeSet := Finset.univ.image cols
        have he₀_notMem : e₀.1 ∉ S := by
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
          exact e₀.2
        have hsupp : ∀ e : H.edgeSet, e ∉ insert e₀.1 S → Ax (rows i) e * vx e = 0 := by
          intro e he
          have he1 : e ≠ e₀.1 := fun h ↦ he (Finset.mem_insert.mpr (Or.inl h))
          have he2 : e ∉ Set.range cols := by
            rintro ⟨j, rfl⟩
            exact he (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_image_of_mem cols (Finset.mem_univ j))))
          simp [vx, hv_poly_nonbasic e₀ e he2, he1]
        rw [← Finset.sum_subset (Finset.subset_univ (insert e₀.1 S))
          (fun e _ he ↦ hsupp e he)]
        rw [Finset.sum_insert he₀_notMem, add_comm]
        congr 1
        rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ cols.injective h)]
      rw [hsplit]
      have hvec : (∑ j : Fin r, Ax (rows i) (cols j) * vx (cols j)) =
          -((Ax.submatrix rows cols * (Ax.submatrix rows cols).adjugate) *ᵥ
            fun t : Fin r ↦ Ax (rows t) e₀.1) i := by
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hvj : vx (cols j) =
            -((Ax.submatrix rows cols).adjugate *ᵥ fun t : Fin r ↦ Ax (rows t) e₀.1) j := by
          dsimp only [vx]
          rw [hv_poly_cols e₀ j, map_neg]
          congr 1
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hadj : MvPolynomial.aeval (flatConfigDim x) (Asub_poly.adjugate j t) =
              (Ax.submatrix rows cols).adjugate j t := by
            have hm :=
              RingHom.map_adjugate (MvPolynomial.aeval (flatConfigDim x)).toRingHom Asub_poly
            exact congr_fun (congr_fun hm j) t
          rw [hadj]; rfl
        rw [hvj]
        simp only [Matrix.mulVec, dotProduct]
        ring
      rw [hvec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul]
      have hve₀ : vx e₀.1 = (Ax.submatrix rows cols).det := by
        dsimp only [vx]
        simp only [hv_poly_nonbasic e₀ e₀.1 e₀.2, ↓reduceIte, hΔ_eval x]
        rfl
      rw [hve₀]; ring
    have hli_rows : LinearIndependent ℝ (fun i : Fin r ↦ Ax (rows i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsub0 : (Ax.submatrix rows cols)ᵀ *ᵥ c = 0 := by
        ext j
        have hj := congr_fun hc (cols j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
      have hdet_ne : (Ax.submatrix rows cols)ᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose, ← hΔ_eval x]; exact hΔx
      exact fun i ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hsub0) i
    have hspan_eq : Submodule.span ℝ (Set.range (fun i : Fin r ↦ Ax (rows i))) =
        Submodule.span ℝ (Set.range Ax.row) := by
      refine Submodule.eq_of_le_of_finrank_le
        (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨rows i, hi⟩) ?_
      rw [finrank_span_eq_card hli_rows, Fintype.card_fin]
      have hrow_rk : Module.finrank ℝ (Submodule.span ℝ (Set.range Ax.row)) = Ax.rank := by
        rw [← Matrix.rank_transpose, Matrix.rank, Matrix.range_mulVecLin]; rfl
      rw [hrow_rk]; exact hrk_le x
    ext vk
    have hmem : Ax vk ∈ Submodule.span ℝ (Set.range (fun i : Fin r ↦ Ax (rows i))) := by
      rw [hspan_eq]
      exact Submodule.subset_span ⟨vk, rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    change Ax vk ⬝ᵥ vx = 0
    rw [← hc, Finsupp.sum]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum]
      have hi : ∑ j : H.edgeSet, Ax (rows i) j * vx j = 0 := hrows_zero i
      rw [hi, mul_zero]
  let w₀ : H.edgeSet → ℝ := fun e ↦
    Sym2.lift ⟨fun i j ↦ ω₀ i j, hω₀_eq.isFrameworkStress.symm⟩ e.1
  have hw₀_edge : edgeStressDim H w₀ = ω₀ := by
    ext i j
    by_cases h : H.Adj i j
    · simp [edgeStressDim, h, w₀]
    · simp [edgeStressDim, h, hω₀_eq.isFrameworkStress.eq_zero_of_not_adj h]
  have hw₀_ker :
      ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim q₀))) *ᵥ w₀ = 0 := by
    ext ⟨v, k⟩
    rw [aeval_eqMatrixPolyDim_mulVec, hw₀_edge, hω₀_eq.sum_smul_sub_eq_zero v]; rfl
  let c₀ : N_cols → ℝ := fun e₀ ↦ w₀ e₀.1 / MvPolynomial.aeval (flatConfigDim q₀) Δ_poly
  have hw₀_comb : w₀ = fun e ↦ ∑ e₀ : N_cols,
      c₀ e₀ * MvPolynomial.aeval (flatConfigDim q₀) (v_poly e₀ e) := by
    let diff : H.edgeSet → ℝ :=
      w₀ - fun e ↦ ∑ e₀ : N_cols, c₀ e₀ * MvPolynomial.aeval (flatConfigDim q₀) (v_poly e₀ e)
    have hdiff_nonbasic : ∀ e : H.edgeSet, e ∉ Set.range cols → diff e = 0 := fun e he ↦ by
      dsimp only [diff, Pi.sub_apply]
      rw [Finset.sum_eq_single (⟨e, he⟩ : N_cols)]
      · simp only [hv_poly_nonbasic ⟨e, he⟩ e he, ↓reduceIte]
        dsimp only [c₀]
        rw [div_mul_cancel₀ _ hΔ_q₀_ne, sub_self]
      · intro e₀ _ hne
        have hne' : e ≠ e₀.1 := fun h ↦ hne (Subtype.ext h.symm)
        rw [hv_poly_nonbasic e₀ e he]
        simp [hne']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hdiff_ker :
        ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim q₀))) *ᵥ diff = 0 := by
      rw [Matrix.mulVec_sub, hw₀_ker, zero_sub, neg_eq_zero]
      have hcomb_eq : (fun e ↦ ∑ e₀ : N_cols,
            c₀ e₀ * MvPolynomial.aeval (flatConfigDim q₀) (v_poly e₀ e)) =
          ∑ e₀ : N_cols,
            c₀ e₀ • (fun e ↦ MvPolynomial.aeval (flatConfigDim q₀) (v_poly e₀ e)) := by
        ext e; simp [Finset.sum_apply]
      rw [hcomb_eq, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun e₀ _ ↦ by
        rw [Matrix.mulVec_smul, hv_ker q₀ hΔ_q₀_ne e₀, smul_zero]
    have hsub_zero :
        (((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim q₀))).submatrix rows cols)
          *ᵥ (fun j : Fin r ↦ diff (cols j)) = 0 := by
      ext i
      have hi := congr_fun hdiff_ker (rows i)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hi ⊢
      let S : Finset H.edgeSet := Finset.univ.image cols
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ he ↦ by
        have hnot : e ∉ Set.range cols := by
          rintro ⟨j, rfl⟩; exact he (Finset.mem_image_of_mem cols (Finset.mem_univ j))
        rw [hdiff_nonbasic e hnot, mul_zero])] at hi
      rwa [Finset.sum_image (fun j₁ _ j₂ _ h ↦ cols.injective h)] at hi
    have hdiff_cols : ∀ j : Fin r, diff (cols j) = 0 :=
      fun j ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdet_q₀ hsub_zero) j
    ext e
    by_cases he : e ∈ Set.range cols
    · obtain ⟨j, rfl⟩ := he; exact sub_eq_zero.mp (hdiff_cols j)
    · exact sub_eq_zero.mp (hdiff_nonbasic e he)
  obtain ⟨ρ, γ, hminor_ne⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl (stressMatrix ω₀).rank)
  let W_sym : H.edgeSet → MvPolynomial (N_cols ⊕ (V × Fin d)) ℚ := fun e ↦
    ∑ e₀ : N_cols, MvPolynomial.X (Sum.inl e₀) * MvPolynomial.rename Sum.inr (v_poly e₀ e)
  let ω_sym : V → V → MvPolynomial (N_cols ⊕ (V × Fin d)) ℚ := fun i j ↦
    if h : H.Adj i j then W_sym ⟨s(i, j), H.mem_edgeSet.mpr h⟩ else 0
  let D_sym : MvPolynomial (N_cols ⊕ (V × Fin d)) ℚ :=
    ((stressMatrixRing ω_sym).submatrix ρ γ).det
  have hD_eval : ∀ (t : N_cols → ℝ) (x : V → EuclideanSpace ℝ (Fin d)),
      MvPolynomial.aeval (Sum.elim t (flatConfigDim x)) D_sym =
        ((stressMatrix (edgeStressDim H fun e ↦ ∑ e₀ : N_cols,
            t e₀ * MvPolynomial.aeval (flatConfigDim x) (v_poly e₀ e))).submatrix ρ γ).det := by
    intro t x
    dsimp only [D_sym]
    change (MvPolynomial.aeval (Sum.elim t (flatConfigDim x))).toRingHom _ = _
    rw [RingHom.map_det]
    congr 1
    have hω_eq : (fun u v ↦
        (MvPolynomial.aeval (Sum.elim t (flatConfigDim x))).toRingHom (ω_sym u v)) =
        edgeStressDim H (fun e ↦ ∑ e₀ : N_cols,
          t e₀ * MvPolynomial.aeval (flatConfigDim x) (v_poly e₀ e)) := by
      ext u v
      by_cases huv : H.Adj u v
      · simp only [ω_sym, huv, ↓reduceDIte, W_sym, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, MvPolynomial.aeval_rename,
          edgeStressDim]
        rfl
      · simp [ω_sym, huv, edgeStressDim]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
    change ((stressMatrixRing ω_sym).map
      (MvPolynomial.aeval (Sum.elim t (flatConfigDim x))).toRingHom) (ρ i) (γ j) = _
    rw [map_stressMatrixRing, hω_eq, stressMatrixRing_eq_stressMatrix]
  have hD_q₀_ne : MvPolynomial.aeval (Sum.elim c₀ (flatConfigDim q₀)) D_sym ≠ 0 := by
    rw [hD_eval c₀ q₀]
    have hsame : edgeStressDim H (fun e ↦ ∑ e₀ : N_cols,
        c₀ e₀ * MvPolynomial.aeval (flatConfigDim q₀) (v_poly e₀ e)) = ω₀ := by
      rw [← hw₀_comb, hw₀_edge]
    rw [hsame]; exact hminor_ne
  have hD_sym_ne : D_sym ≠ 0 := fun h0 ↦ hD_q₀_ne (by rw [h0, map_zero])
  let Q_sym : MvPolynomial N_cols (MvPolynomial (V × Fin d) ℚ) :=
    MvPolynomial.sumAlgEquiv ℚ N_cols (V × Fin d) D_sym
  have hQ_sym_ne : Q_sym ≠ 0 := fun h0 ↦
    hD_sym_ne ((MvPolynomial.sumAlgEquiv ℚ N_cols (V × Fin d)).injective
      (by simpa [Q_sym] using h0))
  let Q_p : MvPolynomial N_cols ℝ :=
    MvPolynomial.map (MvPolynomial.aeval (flatConfigDim p)).toRingHom Q_sym
  have hQ_p_ne : Q_p ≠ 0 := by
    intro h0
    apply hQ_sym_ne
    apply MvPolynomial.ext
    intro m
    have hm : Q_p.coeff m = 0 := by rw [h0]; simp
    rw [MvPolynomial.coeff_map] at hm
    change MvPolynomial.aeval (flatConfigDim p) (Q_sym.coeff m) = 0 at hm
    rw [AddMonoidAlgebra.coeff_zero]
    exact algebraicIndependent_iff.mp hp (Q_sym.coeff m) hm
  have hQ_p_eval : ∀ t : N_cols → ℝ,
      MvPolynomial.eval t Q_p =
        MvPolynomial.aeval (Sum.elim t (flatConfigDim p)) D_sym := fun t ↦ by
    let φ₁ : MvPolynomial (N_cols ⊕ (V × Fin d)) ℚ →+* ℝ :=
      (MvPolynomial.eval t).comp
        ((MvPolynomial.map (MvPolynomial.aeval (flatConfigDim p)).toRingHom).comp
          (MvPolynomial.sumAlgEquiv ℚ N_cols (V × Fin d)).toRingHom)
    let φ₂ : MvPolynomial (N_cols ⊕ (V × Fin d)) ℚ →+* ℝ :=
      (MvPolynomial.aeval (Sum.elim t (flatConfigDim p))).toRingHom
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.ringHom_ext
      · intro q; simp [φ₁, φ₂]
      · rintro (e₀ | x)
        · simp [φ₁, φ₂]
        · simp [φ₁, φ₂]
    exact congrArg (fun f : MvPolynomial (N_cols ⊕ (V × Fin d)) ℚ →+* ℝ ↦ f D_sym) hφ
  have hex : ∃ t₀ : N_cols → ℝ, MvPolynomial.eval t₀ Q_p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ_p_ne (MvPolynomial.funext fun t ↦ by rw [hall t, map_zero])
  obtain ⟨t₀, ht₀⟩ := hex
  let w_p : H.edgeSet → ℝ := fun e ↦
    ∑ e₀ : N_cols, t₀ e₀ * MvPolynomial.aeval (flatConfigDim p) (v_poly e₀ e)
  let ω_p : V → V → ℝ := edgeStressDim H w_p
  have hω_eq_p : IsEquilibriumStress H p ω_p := by
    refine ⟨isFrameworkStress_edgeStressDim H w_p, fun v ↦ ?_⟩
    have hker_p :
        ((eqMatrixPolyDim H d).map (MvPolynomial.aeval (flatConfigDim p))) *ᵥ w_p = 0 := by
      have hw_eq : w_p = ∑ e₀ : N_cols,
          t₀ e₀ • (fun e ↦ MvPolynomial.aeval (flatConfigDim p) (v_poly e₀ e)) := by
        ext e; simp [w_p, Finset.sum_apply]
      rw [hw_eq, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun e₀ _ ↦ by
        rw [Matrix.mulVec_smul, hv_ker p hΔ_p_ne e₀, smul_zero]
    ext k
    have h0 := congr_fun hker_p (v, k)
    rw [aeval_eqMatrixPolyDim_mulVec H p w_p v k] at h0
    simpa [ω_p] using h0
  have hdet_ne : ((stressMatrix ω_p).submatrix ρ γ).det ≠ 0 := by
    rw [← hD_eval t₀ p, ← hQ_p_eval t₀]; exact ht₀
  have hge : (stressMatrix ω₀).rank ≤ (stressMatrix ω_p).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨ρ, γ, hdet_ne⟩
  have hle := rank_stressMatrix_le_card_sub_succ (hp.affineSpan_eq_top (by omega)) hω_eq_p
  exact ⟨ω_p, hω_eq_p, by omega⟩

/-- **Generic invariance of Euclidean global rigidity across all finite graphs and all dimensions**:
under standard Lean axioms, for any two generic configurations $p, q \colon V \to \mathbb{R}^d$,
$(G, p)$ is globally rigid in $\mathbb{R}^d$ if and only if $(G, q)$ is globally rigid in
$\mathbb{R}^d$. -/
theorem isGloballyRigid_iff_of_isGenericConfig {V : Type*} [Finite V] (G : SimpleGraph V) {d : ℕ}
    {p q : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) (hq : IsGenericConfig q) :
    IsGloballyRigid G p ↔ IsGloballyRigid G q := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hcong : ∀ r₁ r₂ : V → EuclideanSpace ℝ (Fin 0), AreFrameworkCongruent r₁ r₂ :=
      fun r₁ r₂ i j ↦ by simp [Subsingleton.elim (r₁ i) (r₁ j), Subsingleton.elim (r₂ i) (r₂ j)]
    exact ⟨fun _ r _ ↦ hcong q r, fun _ r _ ↦ hcong p r⟩
  · by_cases hV : d + 2 ≤ Fintype.card V
    · suffices h : ∀ {p₁ p₂ : V → EuclideanSpace ℝ (Fin d)},
          IsGenericConfig p₁ → IsGenericConfig p₂ → IsGloballyRigid G p₁ → IsGloballyRigid G p₂
        from ⟨h hp hq, h hq hp⟩
      intro p₁ p₂ hp₁ hp₂ hglob
      have hrig : IsInfinitesimallyRigid G p₁ :=
        hp₁.isInfinitesimallyRigid_of_isLocallyRigid hglob.isLocallyRigid
      obtain ⟨ω₀, hω₀, hrank₀⟩ := gortlerHealyThurston_exists_stressMatrix_rank hd hV hp₁ hglob
      obtain ⟨ω, hω, hrank⟩ := exists_stressMatrix_rank_generic_of_exists_dim hV
        (hp₁.affineSpan_eq_top (by omega)) hrig ⟨ω₀, hω₀, hrank₀⟩ hp₂
      exact connelly_isGloballyRigid_of_stressMatrix_rank hd hV hp₂ hω hrank
    · rw [isGloballyRigid_iff_eq_top_of_card_le hp (by omega),
        isGloballyRigid_iff_eq_top_of_card_le hq (by omega)]

/-- Deterministic gluing of two globally rigid frameworks across a shared affinely spanning
overlap: if $S_1 \cup S_2 = V$, $(G_1[S_1], p|_{S_1})$ and $(G_2[S_2], p|_{S_2})$ are globally
rigid in $\mathbb{R}^d$, and $p(S_1 \cap S_2)$ affinely spans $\mathbb{R}^d$, then
$(G_1 \sqcup G_2, p)$ is globally rigid in $\mathbb{R}^d$. -/
theorem isGloballyRigid_sup_of_affineSpan_eq_top {V : Type*} {d : ℕ}
    {S₁ S₂ : Set V} (hunion : S₁ ∪ S₂ = Set.univ) {G₁ G₂ : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin d)}
    (hglob₁ : IsGloballyRigid (G₁.induce S₁) (fun x : S₁ ↦ p x.1))
    (hglob₂ : IsGloballyRigid (G₂.induce S₂) (fun x : S₂ ↦ p x.1))
    (hspan : affineSpan ℝ (Set.range (fun x : (S₁ ∩ S₂ : Set V) ↦ p x.1)) = ⊤) :
    IsGloballyRigid (G₁ ⊔ G₂) p := by
  intro q heq
  have heq₁ : AreFrameworkEquivalent (G₁.induce S₁) (fun x : S₁ ↦ p x.1) (fun x : S₁ ↦ q x.1) :=
    fun _ _ h ↦ heq (Or.inl h)
  have heq₂ : AreFrameworkEquivalent (G₂.induce S₂) (fun x : S₂ ↦ p x.1) (fun x : S₂ ↦ q x.1) :=
    fun _ _ h ↦ heq (Or.inr h)
  obtain ⟨Φ₁, hΦ₁⟩ := areFrameworkCongruent_iff_exists_affineIsometryEquiv.mp (hglob₁ _ heq₁)
  obtain ⟨Φ₂, hΦ₂⟩ := areFrameworkCongruent_iff_exists_affineIsometryEquiv.mp (hglob₂ _ heq₂)
  have hΦ_eq : Φ₁ = Φ₂ :=
    eq_of_affineIsometryEquiv_apply_eq_of_affineSpan_eq_top hspan fun x ↦
      (hΦ₁ ⟨x.1, x.2.1⟩).trans (hΦ₂ ⟨x.1, x.2.2⟩).symm
  refine areFrameworkCongruent_iff_exists_affineIsometryEquiv.mpr ⟨Φ₁, fun v ↦ ?_⟩
  have hv : v ∈ S₁ ∪ S₂ := hunion.symm ▸ Set.mem_univ v
  rcases hv with hv₁ | hv₂
  · exact hΦ₁ ⟨v, hv₁⟩
  · exact hΦ_eq ▸ hΦ₂ ⟨v, hv₂⟩

end StressRankPropagationDim

end EuclideanGeometry

namespace SimpleGraph

section GloballyRigidGraph

/-- A simple graph $G$ on $V$ is generically globally $d$-rigid
(`SimpleGraph.IsGloballyRigidGraph G d`) if there exists a generic configuration
$p \colon V \to \mathbb{R}^d$ at which $(G, p)$ is globally rigid. -/
def IsGloballyRigidGraph {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin d),
    EuclideanGeometry.IsGenericConfig p ∧ EuclideanGeometry.IsGloballyRigid G p

/-- Definitional unfolding of `SimpleGraph.IsGloballyRigidGraph`. -/
theorem isGloballyRigidGraph_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G.IsGloballyRigidGraph d =
      (∃ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericConfig p ∧ EuclideanGeometry.IsGloballyRigid G p) := by
  rfl

/-- Unfolding characterization of `SimpleGraph.IsGloballyRigidGraph`. -/
@[simp, grind =]
theorem isGloballyRigidGraph_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    G.IsGloballyRigidGraph d ↔
      ∃ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericConfig p ∧ EuclideanGeometry.IsGloballyRigid G p := by
  rfl

/-- On a finite vertex set $V$, $G$ is globally $d$-rigid iff $(G, p)$ is globally rigid at every
generic configuration $p \colon V \to \mathbb{R}^d$. -/
theorem isGloballyRigidGraph_iff_forall_isGenericConfig {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} :
    G.IsGloballyRigidGraph d ↔
      ∀ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericConfig p → EuclideanGeometry.IsGloballyRigid G p :=
  ⟨fun ⟨_, hp, hglob⟩ _ hq ↦
      (EuclideanGeometry.isGloballyRigid_iff_of_isGenericConfig G hp hq).mp hglob,
    fun hall ↦
      let ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
      ⟨p, hp, hall p hp⟩⟩

/-- Spanning-subgraph monotonicity of generic global $d$-rigidity ($G \le H$). -/
theorem IsGloballyRigidGraph.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) {d : ℕ}
    (hG : G.IsGloballyRigidGraph d) : H.IsGloballyRigidGraph d :=
  let ⟨p, hp, hglob⟩ := hG; ⟨p, hp, hglob.mono hle⟩

/-- Graph isomorphisms preserve generic global $d$-rigidity. -/
theorem Iso.isGloballyRigidGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) (d : ℕ) : G.IsGloballyRigidGraph d ↔ H.IsGloballyRigidGraph d :=
  ⟨fun ⟨p, hp, hglob⟩ ↦ ⟨p ∘ σ.symm,
      (EuclideanGeometry.isGenericConfig_comp_iso_iff σ.symm p).mpr hp,
      (EuclideanGeometry.isGloballyRigid_comp_iso_iff σ.symm p).mpr hglob⟩,
    fun ⟨q, hq, hglob⟩ ↦ ⟨q ∘ σ,
      (EuclideanGeometry.isGenericConfig_comp_iso_iff σ q).mpr hq,
      (EuclideanGeometry.isGloballyRigid_comp_iso_iff σ q).mpr hglob⟩⟩

/-- Every finite complete graph $K_V$ is generically globally $d$-rigid for every
$d \in \mathbb{N}$. -/
theorem isGloballyRigidGraph_top {V : Type*} [Finite V] (d : ℕ) :
    (⊤ : SimpleGraph V).IsGloballyRigidGraph d :=
  let ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
  ⟨p, hp, EuclideanGeometry.isGloballyRigid_top p⟩

/-- Every finite globally $d$-rigid graph is generically $d$-rigid. -/
theorem IsGloballyRigidGraph.isRigidGraph {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.IsGloballyRigidGraph d) : G.IsRigidGraph d :=
  let ⟨p, hp, hglob⟩ := hG
  ⟨p, hp.isInfinitesimallyRigid_of_isLocallyRigid hglob.isLocallyRigid⟩

/-- Small-graph characterization of generic global $d$-rigidity: on $|V| \le d + 1$ vertices,
$G$ is globally $d$-rigid if and only if $G = K_V$. -/
theorem isGloballyRigidGraph_iff_eq_top_of_card_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hV : Fintype.card V ≤ d + 1) : G.IsGloballyRigidGraph d ↔ G = ⊤ :=
  ⟨fun ⟨_, hp, hglob⟩ ↦ (EuclideanGeometry.isGloballyRigid_iff_eq_top_of_card_le hp hV).mp hglob,
    fun htop ↦ htop ▸ isGloballyRigidGraph_top d⟩

/-- **Hendrickson's necessary conditions for graph-level global rigidity**: for $d \ge 1$ and a
globally $d$-rigid finite graph $G$, either $|V| \le d + 1$ and $G = K_V$, or $|V| \ge d + 2$ and
$G$ is both $(d + 1)$-vertex-connected and redundantly $d$-rigid. -/
theorem IsGloballyRigidGraph.hendrickson {V : Type*} [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    {G : SimpleGraph V} (hG : G.IsGloballyRigidGraph d) :
    (Fintype.card V ≤ d + 1 ∧ G = ⊤) ∨
      (d + 2 ≤ Fintype.card V ∧ G.IsVertexConnected (d + 1) ∧ G.IsRedundantlyRigidGraph d) :=
  let ⟨_, hp, hglob⟩ := hG; hp.hendrickson_necessary hd hglob

/-- **Gluing theorem for global rigidity**: if $S_1 \cup S_2 = V$, $G_1$ and $G_2$ are supported on
$S_1$ and $S_2$ with $|S_1|, |S_2| \ge d + 1$ and $G_1[S_1], G_2[S_2]$ both globally $d$-rigid
($d \ge 1$), then $G_1 \sqcup G_2$ is globally $d$-rigid if and only if
$|S_1 \cap S_2| \ge d + 1$. -/
theorem isGloballyRigidGraph_sup_iff {V : Type*} [Finite V] {d : ℕ} (hd : 1 ≤ d)
    {S₁ S₂ : Set V} (hunion : S₁ ∪ S₂ = Set.univ)
    {G₁ G₂ : SimpleGraph V}
    (hG₁ : ∀ ⦃u v : V⦄, G₁.Adj u v → u ∈ S₁ ∧ v ∈ S₁)
    (hG₂ : ∀ ⦃u v : V⦄, G₂.Adj u v → u ∈ S₂ ∧ v ∈ S₂)
    (hrig₁ : (G₁.induce S₁).IsGloballyRigidGraph d)
    (hrig₂ : (G₂.induce S₂).IsGloballyRigidGraph d)
    (hS₁ : d + 1 ≤ S₁.ncard) (hS₂ : d + 1 ≤ S₂.ncard) :
    (G₁ ⊔ G₂).IsGloballyRigidGraph d ↔ d + 1 ≤ (S₁ ∩ S₂).ncard := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  constructor
  · intro hsup
    by_contra hlt
    push Not at hlt
    have hV2 : d + 2 ≤ Fintype.card V := by
      have hle₁ : S₁.ncard ≤ Fintype.card V := by
        simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
          Set.ncard_le_ncard (Set.subset_univ S₁) (Set.toFinite Set.univ)
      have hle₂ : S₂.ncard ≤ Fintype.card V := by
        simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
          Set.ncard_le_ncard (Set.subset_univ S₂) (Set.toFinite Set.univ)
      by_contra hV_le
      have hS₁_univ : S₁ = Set.univ := by
        have hfin : S₁.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [← Set.ncard_eq_toFinset_card']; omega)
        simpa [Set.toFinset_eq_univ] using hfin
      have hS₂_univ : S₂ = Set.univ := by
        have hfin : S₂.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [← Set.ncard_eq_toFinset_card']; omega)
        simpa [Set.toFinset_eq_univ] using hfin
      rw [hS₁_univ, hS₂_univ, Set.inter_self, Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
      omega
    rcases hsup.hendrickson hd with ⟨hbad, -⟩ | ⟨-, hconn, -⟩
    · omega
    · have ha : (S₁ \ S₂).Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h0
        have heq : S₁ ∩ S₂ = S₁ := Set.inter_eq_left.mpr h0
        rw [heq] at hlt
        omega
      have hb : (S₂ \ S₁).Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h0
        have heq : S₁ ∩ S₂ = S₂ := Set.inter_eq_right.mpr h0
        rw [heq] at hlt
        omega
      obtain ⟨a, ha₁, ha₂⟩ := ha
      obtain ⟨b, hb₂, hb₁⟩ := hb
      have henc : (S₁ ∩ S₂).encard < (d + 1 : ℕ∞) := by
        rw [← (Set.toFinite (S₁ ∩ S₂)).cast_ncard_eq]
        exact_mod_cast hlt
      have hprec := (isVertexConnected_iff.mp hconn).2 henc
      have ha_compl : a ∈ (S₁ ∩ S₂)ᶜ := fun h ↦ ha₂ h.2
      have hb_compl : b ∈ (S₁ ∩ S₂)ᶜ := fun h ↦ hb₁ h.1
      obtain ⟨w⟩ := hprec ⟨a, ha_compl⟩ ⟨b, hb_compl⟩
      have hwalk_stay : ∀ {x y : ↑(S₁ ∩ S₂)ᶜ},
          ((G₁ ⊔ G₂).induce (S₁ ∩ S₂)ᶜ).Walk x y → x.1 ∈ S₁ \ S₂ → y.1 ∈ S₁ \ S₂ := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons u v z huv _ ih =>
          intro hu
          apply ih
          rcases huv with h1 | h2
          · exact ⟨(hG₁ h1).2, fun hv₂ ↦ v.2 ⟨(hG₁ h1).2, hv₂⟩⟩
          · exact (hu.2 (hG₂ h2).1).elim
      exact (hwalk_stay w ⟨ha₁, ha₂⟩).2 hb₂
  · intro hinter
    obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
    have hp₁ : EuclideanGeometry.IsGenericConfig (fun x : S₁ ↦ p x.1) :=
      hp.comp_injective Subtype.coe_injective
    have hp₂ : EuclideanGeometry.IsGenericConfig (fun x : S₂ ↦ p x.1) :=
      hp.comp_injective Subtype.coe_injective
    have hp₁₂ : EuclideanGeometry.IsGenericConfig (fun x : (S₁ ∩ S₂ : Set V) ↦ p x.1) :=
      hp.comp_injective Subtype.coe_injective
    have hglob₁ := (isGloballyRigidGraph_iff_forall_isGenericConfig).mp hrig₁ _ hp₁
    have hglob₂ := (isGloballyRigidGraph_iff_forall_isGenericConfig).mp hrig₂ _ hp₂
    have hcard₁₂ : d + 1 ≤ Fintype.card (S₁ ∩ S₂ : Set V) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hinter
    exact ⟨p, hp, EuclideanGeometry.isGloballyRigid_sup_of_affineSpan_eq_top hunion hglob₁ hglob₂
      (hp₁₂.affineSpan_eq_top hcard₁₂)⟩

end GloballyRigidGraph

section GloballyLinked

/-- A vertex pair $(u, v)$ is **globally $d$-linked** in $G$
(`SimpleGraph.IsGloballyLinked G d u v`) if for every generic configuration
$p \colon V \to \mathbb{R}^d$ and every $G$-equivalent configuration
$q \colon V \to \mathbb{R}^d$, $\mathrm{dist}(p(u), p(v)) = \mathrm{dist}(q(u), q(v))$. -/
def IsGloballyLinked {V : Type*} (G : SimpleGraph V) (d : ℕ) (u v : V) : Prop :=
  ∀ p q : V → EuclideanSpace ℝ (Fin d),
    EuclideanGeometry.IsGenericConfig p →
    EuclideanGeometry.AreFrameworkEquivalent G p q →
    Dist.dist (p u) (p v) = Dist.dist (q u) (q v)

/-- Definitional unfolding of `SimpleGraph.IsGloballyLinked`. -/
theorem isGloballyLinked_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (u v : V) :
    G.IsGloballyLinked d u v =
      (∀ p q : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericConfig p →
        EuclideanGeometry.AreFrameworkEquivalent G p q →
        Dist.dist (p u) (p v) = Dist.dist (q u) (q v)) := by
  rfl

/-- Unfolding characterization of `SimpleGraph.IsGloballyLinked`. -/
@[simp, grind =]
theorem isGloballyLinked_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} {u v : V} :
    G.IsGloballyLinked d u v ↔
      ∀ p q : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericConfig p →
        EuclideanGeometry.AreFrameworkEquivalent G p q →
        Dist.dist (p u) (p v) = Dist.dist (q u) (q v) := by
  rfl

/-- Every vertex is globally $d$-linked to itself. -/
theorem IsGloballyLinked.refl {V : Type*} (G : SimpleGraph V) (d : ℕ) (u : V) :
    G.IsGloballyLinked d u u := fun _ _ _ _ ↦ by simp

/-- Global $d$-linking is symmetric in its endpoint pair. -/
theorem IsGloballyLinked.symm {V : Type*} {G : SimpleGraph V} {d : ℕ} {u v : V}
    (h : G.IsGloballyLinked d u v) : G.IsGloballyLinked d v u :=
  fun p q hp heq ↦ by rw [_root_.dist_comm (p v), _root_.dist_comm (q v)]; exact h p q hp heq

/-- Spanning-subgraph monotonicity of global $d$-linking ($G \le H$). -/
theorem IsGloballyLinked.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) {d : ℕ} {u v : V}
    (h : G.IsGloballyLinked d u v) : H.IsGloballyLinked d u v :=
  fun p q hp heq ↦ h p q hp (heq.mono hle)

/-- Adjacent vertices in $G$ are globally $d$-linked in $G$. -/
theorem IsGloballyLinked.of_adj {V : Type*} {G : SimpleGraph V} {d : ℕ} {u v : V}
    (hadj : G.Adj u v) : G.IsGloballyLinked d u v := fun _ _ _ heq ↦ by
  rw [_root_.dist_eq_norm, _root_.dist_eq_norm]; exact heq hadj

/-- The **globally $d$-linked closure** of $G$, obtained by connecting all distinct globally
$d$-linked vertex pairs. -/
def globallyLinkedClosure {V : Type*} (G : SimpleGraph V) (d : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.IsGloballyLinked d u v
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.globallyLinkedClosure`. -/
theorem globallyLinkedClosure_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G.globallyLinkedClosure d =
      { Adj := fun u v ↦ u ≠ v ∧ G.IsGloballyLinked d u v
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization of `SimpleGraph.globallyLinkedClosure`. -/
@[simp, grind =]
theorem globallyLinkedClosure_adj {V : Type*} {G : SimpleGraph V} {d : ℕ} {u v : V} :
    (G.globallyLinkedClosure d).Adj u v ↔ u ≠ v ∧ G.IsGloballyLinked d u v := by
  rfl

/-- Every graph is a spanning subgraph of its globally $d$-linked closure. -/
theorem le_globallyLinkedClosure {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G ≤ G.globallyLinkedClosure d :=
  fun _ _ hadj ↦ ⟨hadj.ne, IsGloballyLinked.of_adj hadj⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.globallyLinkedClosure`. -/
theorem globallyLinkedClosure_mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) (d : ℕ) :
    G.globallyLinkedClosure d ≤ H.globallyLinkedClosure d :=
  fun _ _ ⟨hne, h⟩ ↦ ⟨hne, h.mono hle⟩

/-- Idempotence of the globally $d$-linked closure operator. -/
theorem globallyLinkedClosure_idem {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    (G.globallyLinkedClosure d).globallyLinkedClosure d = G.globallyLinkedClosure d := by
  refine le_antisymm (fun u v ⟨hne, h⟩ ↦ ⟨hne, fun p q hp heq ↦ ?_⟩)
    (le_globallyLinkedClosure (G.globallyLinkedClosure d) d)
  have heq_cl : EuclideanGeometry.AreFrameworkEquivalent (G.globallyLinkedClosure d) p q := by
    intro a b hab
    rw [← _root_.dist_eq_norm, ← _root_.dist_eq_norm]
    exact hab.2 p q hp heq
  exact h p q hp heq_cl

/-- A finite graph $G$ is generically globally $d$-rigid if and only if its globally $d$-linked
closure is the complete graph $K_V$. -/
theorem isGloballyRigidGraph_iff_globallyLinkedClosure_eq_top {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} :
    G.IsGloballyRigidGraph d ↔ G.globallyLinkedClosure d = ⊤ := by
  constructor
  · intro hG
    ext u v
    simp only [globallyLinkedClosure_adj, top_adj, and_iff_left_iff_imp]
    intro _ p q hp heq
    have hglob := isGloballyRigidGraph_iff_forall_isGenericConfig.mp hG p hp
    have hcong := hglob q heq
    rw [_root_.dist_eq_norm, _root_.dist_eq_norm, hcong u v]
  · intro htop
    obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
    refine ⟨p, hp, fun q heq u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · have hadj : (G.globallyLinkedClosure d).Adj u v := by rw [htop]; exact huv
      rw [← _root_.dist_eq_norm, ← _root_.dist_eq_norm]
      exact hadj.2 p q hp heq

/-- Adding a globally $d$-linked edge $\{u, v\}$ to $G$ preserves and reflects generic global
$d$-rigidity. -/
theorem isGloballyRigidGraph_addEdge_iff_of_isGloballyLinked {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {u v : V} (hlink : G.IsGloballyLinked d u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsGloballyRigidGraph d ↔ G.IsGloballyRigidGraph d := by
  refine ⟨?_, IsGloballyRigidGraph.mono le_sup_left⟩
  rintro ⟨p, hp, hglob⟩
  refine ⟨p, hp, fun q heq ↦ hglob q fun a b hab ↦ ?_⟩
  rcases hab with hG | hE
  · exact heq hG
  · rw [fromEdgeSet_adj] at hE
    rcases Sym2.eq_iff.mp hE.1 with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
    · rw [hau, hbv, ← _root_.dist_eq_norm, ← _root_.dist_eq_norm]
      exact hlink p q hp heq
    · rw [hav, hbu, ← _root_.dist_eq_norm, ← _root_.dist_eq_norm, _root_.dist_comm (p v),
        _root_.dist_comm (q v)]
      exact hlink p q hp heq

private lemma sub_notMem_span_set_of_inGeneralPosition {V : Type*} {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : EuclideanSpace.InGeneralPosition p)
    {S : Finset V} (hS : S.card ≤ d) {s₀ z : V} (hs₀ : s₀ ∈ S) (hz : z ∉ S) :
    p z - p s₀ ∉ Submodule.span ℝ ((fun s ↦ p s - p s₀) '' (S : Set V)) := by
  classical
  let T : Finset V := insert z S
  have hTcard : T.card ≤ d + 1 := by rw [Finset.card_insert_of_notMem hz]; omega
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (fun x : T ↦ p x.1)
    ⟨s₀, Finset.mem_insert_of_mem hs₀⟩).mp (hp T hTcard)
  have hspan_le : Submodule.span ℝ ((fun s ↦ p s - p s₀) '' (S : Set V)) ≤
      Submodule.span ℝ ((fun s ↦ p s - p s₀) '' ((S.erase s₀ : Finset V) : Set V)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    by_cases hss₀ : s = s₀
    · subst hss₀; simp
    · exact Submodule.subset_span ⟨s, Finset.mem_erase.mpr ⟨hss₀, hs⟩, rfl⟩
  let S' : Set {x : T // x ≠ ⟨s₀, Finset.mem_insert_of_mem hs₀⟩} :=
    {k | k.1.1 ∈ S.erase s₀}
  have himg : (fun s ↦ p s - p s₀) '' ((S.erase s₀ : Finset V) : Set V) =
      (fun k : {x : T // x ≠ ⟨s₀, Finset.mem_insert_of_mem hs₀⟩} ↦ p k.1.1 -ᵥ p s₀) '' S' := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hss₀, hsS⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hs)
      exact ⟨⟨⟨s, Finset.mem_insert_of_mem hsS⟩, fun h ↦ hss₀ (congrArg Subtype.val h)⟩,
        Finset.mem_erase.mpr ⟨hss₀, hsS⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.1.1, hk, rfl⟩
  intro hmem
  have hz_ne : z ≠ s₀ := fun h ↦ hz (h ▸ hs₀)
  have hnot_mem : (⟨⟨z, Finset.mem_insert_self z S⟩,
      fun h ↦ hz_ne (congrArg Subtype.val h)⟩ :
      {x : T // x ≠ ⟨s₀, Finset.mem_insert_of_mem hs₀⟩}) ∉ S' := by
    simp [S', Finset.mem_erase, hz]
  have hmem' := hspan_le hmem
  rw [himg] at hmem'
  exact hli.notMem_span_image hnot_mem hmem'

private lemma exists_unit_orthogonal_inner_ne_zero {d : ℕ}
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ U) (hy : y ∉ U) :
    ∃ ν ∈ Uᗮ, ‖ν‖ = 1 ∧ ⟪ν, x⟫_ℝ ≠ 0 ∧ ⟪ν, y⟫_ℝ ≠ 0 := by
  let x' := Uᗮ.starProjection x
  let y' := Uᗮ.starProjection y
  have hne : ∀ {v : EuclideanSpace ℝ (Fin d)}, v ∉ U → Uᗮ.starProjection v ≠ 0 :=
    fun {v} hv h0 ↦ hv (by
      have hd : v = U.starProjection v + Uᗮ.starProjection v := by simp
      rw [hd, h0, add_zero]; exact Submodule.starProjection_apply_mem U v)
  have hx'_ne := hne hx
  have hy'_ne := hne hy
  have hproj : ∀ {z v : EuclideanSpace ℝ (Fin d)}, z ∈ Uᗮ →
      ⟪z, v⟫_ℝ = ⟪z, Uᗮ.starProjection v⟫_ℝ := fun hz ↦ by
    rw [← Submodule.inner_starProjection_left_eq_right, Uᗮ.starProjection_eq_self_iff.mpr hz]
  obtain ⟨w, hw_mem, hw_ne, hwx, hwy⟩ :
      ∃ w ∈ Uᗮ, w ≠ 0 ∧ ⟪w, x'⟫_ℝ ≠ 0 ∧ ⟪w, y'⟫_ℝ ≠ 0 := by
    by_cases hxy : ⟪x', y'⟫_ℝ ≠ 0
    · exact ⟨x', Submodule.starProjection_apply_mem Uᗮ x, hx'_ne,
        inner_self_ne_zero.mpr hx'_ne, hxy⟩
    · push Not at hxy
      refine ⟨x' + y', Uᗮ.add_mem (Submodule.starProjection_apply_mem Uᗮ x)
        (Submodule.starProjection_apply_mem Uᗮ y), fun h0 ↦ ?_, ?_, ?_⟩
      · have hxx : ⟪x', x' + y'⟫_ℝ = 0 := by rw [h0, inner_zero_right]
        rw [inner_add_right, hxy, add_zero, inner_self_eq_zero] at hxx; exact hx'_ne hxx
      · rw [inner_add_left, real_inner_comm x' y', hxy, add_zero]
        exact inner_self_ne_zero.mpr hx'_ne
      · rw [inner_add_left, hxy, zero_add]; exact inner_self_ne_zero.mpr hy'_ne
  refine ⟨‖w‖⁻¹ • w, Uᗮ.smul_mem ‖w‖⁻¹ hw_mem, norm_smul_inv_norm hw_ne, ?_, ?_⟩ <;>
    rw [hproj (Uᗮ.smul_mem ‖w‖⁻¹ hw_mem), real_inner_smul_left] <;>
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne)) (by assumption)

/-- **Hyperplane-reflection obstruction to global linking**: in dimension $d \ge 1$, if
$X \subseteq V$ has size at most $d$ and $u, v \notin X$ lie in distinct connected components of
$G - X$, then $(u, v)$ is not globally $d$-linked in $G$. -/
theorem not_isGloballyLinked_of_isSeparator {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) {X : Set V} (hX : X.encard ≤ d) {u v : V} (hu : u ∉ X) (hv : v ∉ X)
    (hnot : ¬ (G.induce Xᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ¬ G.IsGloballyLinked d u v := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
  let B : Set V := {w : V | ∃ hw : w ∉ X, (G.induce Xᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩}
  have hvB : v ∈ B := ⟨hv, Reachable.refl _⟩
  have huSB : u ∉ X ∪ B := by
    rintro (h | ⟨_, hvu⟩)
    · exact hu h
    · exact hnot hvu.symm
  have hcut : ∀ ⦃a b : V⦄, a ∉ X ∪ B → b ∈ B → ¬ G.Adj a b := by
    intro a b ha hb hab
    obtain ⟨hbX, hvb⟩ := hb
    have haX : a ∉ X := fun h ↦ ha (Or.inl h)
    have hba : (G.induce Xᶜ).Adj ⟨b, hbX⟩ ⟨a, haX⟩ := hab.symm
    exact ha (Or.inr ⟨haX, hvb.trans hba.reachable⟩)
  have huv : u ≠ v := fun heq ↦ by subst heq; exact hnot (Reachable.refl _)
  obtain ⟨x₀, ν, hν, hX_orth, hνu, hνv⟩ :
      ∃ (x₀ ν : EuclideanSpace ℝ (Fin d)), ‖ν‖ = 1 ∧
        (∀ s ∈ X, ⟪ν, p s - x₀⟫_ℝ = 0) ∧ ⟪ν, p u - x₀⟫_ℝ ≠ 0 ∧ ⟪ν, p v - x₀⟫_ℝ ≠ 0 := by
    rcases X.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · let w : EuclideanSpace ℝ (Fin d) := p u - p v
      have hw : w ≠ 0 := sub_ne_zero.mpr fun heq ↦ huv (hp.injective hd heq)
      have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      let x₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (p u + p v)
      let ν : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
      have hpu : p u - x₀ = (1 / 2 : ℝ) • w := by simp only [x₀, w]; module
      have hpv : p v - x₀ = -(1 / 2 : ℝ) • w := by simp only [x₀, w]; module
      have hww : ⟪w, w⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hw
      refine ⟨x₀, ν, norm_smul_inv_norm hw, fun _ h ↦ False.elim h, ?_, ?_⟩
      · rw [hpu, real_inner_smul_left, real_inner_smul_right]
        exact mul_ne_zero (inv_ne_zero hwn) (mul_ne_zero (by norm_num) hww)
      · rw [hpv, real_inner_smul_left, real_inner_smul_right]
        exact mul_ne_zero (inv_ne_zero hwn) (mul_ne_zero (by norm_num) hww)
    · let S : Finset V := X.toFinset
      have hs₀S : s₀ ∈ S := Set.mem_toFinset.mpr hs₀
      have hScard : S.card ≤ d := by
        have h1 : (S.card : ℕ∞) = X.encard := by
          rw [← Set.ncard_eq_toFinset_card', (Set.toFinite X).cast_ncard_eq]
        exact_mod_cast (h1 ▸ hX)
      have huS : u ∉ S := fun h ↦ hu (Set.mem_toFinset.mp h)
      have hvS : v ∉ S := fun h ↦ hv (Set.mem_toFinset.mp h)
      let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℝ ((fun s ↦ p s - p s₀) '' (S : Set V))
      obtain ⟨ν, hνU, hν, hνu, hνv⟩ := exists_unit_orthogonal_inner_ne_zero
        (sub_notMem_span_set_of_inGeneralPosition hp.inGeneralPosition hScard hs₀S huS)
        (sub_notMem_span_set_of_inGeneralPosition hp.inGeneralPosition hScard hs₀S hvS)
      have hX_orth : ∀ s ∈ X, ⟪ν, p s - p s₀⟫_ℝ = 0 := fun s hs ↦
        (U.mem_orthogonal' ν).mp hνU _
          (Submodule.subset_span ⟨s, Set.mem_toFinset.mpr hs, rfl⟩)
      exact ⟨p s₀, ν, hν, hX_orth, hνu, hνv⟩
  intro hlink
  let q := EuclideanGeometry.foldConfig B x₀ ν p
  have heq : EuclideanGeometry.AreFrameworkEquivalent G p q :=
    EuclideanGeometry.areFrameworkEquivalent_foldConfig hcut hν hX_orth
  have hdist : Dist.dist (p u) (p v) = Dist.dist (q u) (q v) := hlink p q hp heq
  rw [_root_.dist_eq_norm, _root_.dist_eq_norm] at hdist
  have hsq : ‖q u - q v‖ ^ 2 - ‖p u - p v‖ ^ 2 = 0 := by rw [← hdist, sub_self]
  rw [EuclideanGeometry.norm_foldConfig_sub_sq_sub hν p (fun h ↦ huSB (Or.inr h)) hvB] at hsq
  exact mul_ne_zero (mul_ne_zero (by norm_num) hνu) hνv hsq

/-- Any vertex separator $X$ of size at most $d$ in a finite graph $G$ yields a vertex pair
$(u, v)$ outside $X$ that is not globally $d$-linked in $G$ ($d \ge 1$). -/
theorem exists_not_isGloballyLinked_of_isSeparator {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) {X : Set V} (hsep : G.IsSeparator X) (hX : X.encard ≤ d) :
    ∃ u v : V, u ∉ X ∧ v ∉ X ∧ ¬ G.IsGloballyLinked d u v := by
  obtain ⟨u, v, hnot⟩ := isSeparator_iff_exists_not_reachable.mp hsep
  exact ⟨u.1, v.1, u.2, v.2, not_isGloballyLinked_of_isSeparator hd hX u.2 v.2 hnot⟩

end GloballyLinked

section NonVacuityWitnesses

/-- $K_4$ on `Fin 4` is generically globally $2$-rigid. -/
theorem isGloballyRigidGraph_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsGloballyRigidGraph 2 :=
  isGloballyRigidGraph_top 2

/-- The globally $2$-linked closure of $K_4$ on `Fin 4` equals $K_4$. -/
theorem globallyLinkedClosure_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).globallyLinkedClosure 2 = ⊤ :=
  isGloballyRigidGraph_iff_globallyLinkedClosure_eq_top.mp isGloballyRigidGraph_top_fin_four

/-- The planar diamond graph on `Fin 4` is not generically globally $2$-rigid. -/
theorem not_isGloballyRigidGraph_planarDiamondGraph :
    ¬ EuclideanGeometry.planarDiamondGraph.IsGloballyRigidGraph 2 := by
  rintro ⟨_, hp, hglob⟩
  exact EuclideanGeometry.not_isGloballyRigid_planarDiamondGraph_of_isGenericConfig hp hglob

/-- The non-adjacent pair $(0, 2)$ in the planar diamond graph on `Fin 4` is not globally
$2$-linked, witnessed by the $2$-vertex separator $\{1, 3\}$. -/
theorem not_isGloballyLinked_planarDiamondGraph_zero_two :
    ¬ EuclideanGeometry.planarDiamondGraph.IsGloballyLinked 2 0 2 := by
  let X : Set (Fin 4) := {1, 3}
  have hX : X.encard ≤ (2 : ℕ) := by
    have hcard : X.encard = 2 := Set.encard_pair (by decide : (1 : Fin 4) ≠ 3)
    rw [hcard]; exact le_rfl
  have hu : (0 : Fin 4) ∉ X := by simp [X]
  have hv : (2 : Fin 4) ∉ X := by simp [X]
  have hnot : ¬ (EuclideanGeometry.planarDiamondGraph.induce Xᶜ).Reachable ⟨0, hu⟩ ⟨2, hv⟩ := by
    intro hr
    let B : Set (Xᶜ : Set (Fin 4)) := {x | x.1 = 0}
    have hstay : ∀ {a b : (Xᶜ : Set (Fin 4))},
        (EuclideanGeometry.planarDiamondGraph.induce Xᶜ).Walk a b → a ∈ B → b ∈ B := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        apply ih
        rcases x with ⟨x, hx'⟩
        rcases y with ⟨y, hy'⟩
        change x = 0 at hx
        subst hx
        have hxy' : EuclideanGeometry.planarDiamondGraph.Adj 0 y := hxy
        rw [EuclideanGeometry.planarDiamondGraph_adj] at hxy'
        fin_cases y
        · exact (hxy'.1 rfl).elim
        · exact (hy' (by simp [X])).elim
        · exact (hxy'.2 (Or.inl ⟨rfl, rfl⟩)).elim
        · exact (hy' (by simp [X])).elim
    have h2 : (⟨2, hv⟩ : (Xᶜ : Set (Fin 4))) ∈ B := by
      rcases hr with ⟨w⟩
      exact hstay w rfl
    have h20 : (2 : Fin 4) = 0 := h2
    exact absurd h20 (by decide)
  exact not_isGloballyLinked_of_isSeparator (by decide) hX hu hv hnot

/-- The globally $2$-linked closure of the planar diamond graph on `Fin 4` equals itself. -/
theorem globallyLinkedClosure_planarDiamondGraph :
    EuclideanGeometry.planarDiamondGraph.globallyLinkedClosure 2 =
      EuclideanGeometry.planarDiamondGraph := by
  refine le_antisymm (fun u v ⟨hne, hlink⟩ ↦ ?_)
    (le_globallyLinkedClosure EuclideanGeometry.planarDiamondGraph 2)
  rw [EuclideanGeometry.planarDiamondGraph_adj]
  refine ⟨hne, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact not_isGloballyLinked_planarDiamondGraph_zero_two hlink
  · exact not_isGloballyLinked_planarDiamondGraph_zero_two hlink.symm

private lemma isGloballyRigidGraph_sup_fromRel_iff {n : ℕ} {S₁ S₂ : Set (Fin n)}
    (F₁ F₂ F₁₂ : Finset (Fin n)) (hF₁ : S₁ = F₁) (hF₂ : S₂ = F₂) (hF₁₂ : S₁ ∩ S₂ = F₁₂)
    (hunion : S₁ ∪ S₂ = Set.univ) (h1 : 3 ≤ F₁.card) (h2 : 3 ≤ F₂.card) :
    (SimpleGraph.fromRel (fun u v ↦ u ∈ S₁ ∧ v ∈ S₁) ⊔
      SimpleGraph.fromRel (fun u v ↦ u ∈ S₂ ∧ v ∈ S₂)).IsGloballyRigidGraph 2 ↔
      3 ≤ F₁₂.card := by
  have hG : ∀ S : Set (Fin n), ∀ ⦃u v : Fin n⦄,
      (SimpleGraph.fromRel (fun a b ↦ a ∈ S ∧ b ∈ S)).Adj u v → u ∈ S ∧ v ∈ S := by
    intro S u v huv; rcases huv with ⟨_, h | h⟩ <;> tauto
  have hrig : ∀ S : Set (Fin n),
      ((SimpleGraph.fromRel (fun a b ↦ a ∈ S ∧ b ∈ S)).induce S).IsGloballyRigidGraph 2 := by
    intro S
    have htop : (SimpleGraph.fromRel (fun a b ↦ a ∈ S ∧ b ∈ S)).induce S = ⊤ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, fromRel_adj, top_adj]
      exact ⟨fun h hne ↦ h.1 (congrArg Subtype.val hne),
        fun hne ↦ ⟨fun h ↦ hne (Subtype.ext h), Or.inl ⟨hu, hv⟩⟩⟩
    exact htop ▸ isGloballyRigidGraph_top 2
  rw [isGloballyRigidGraph_sup_iff (by decide : 1 ≤ 2) hunion (hG S₁) (hG S₂)
    (hrig S₁) (hrig S₂) (by simpa [hF₁, Set.ncard_coe_finset] using h1)
    (by simpa [hF₂, Set.ncard_coe_finset] using h2), hF₁₂, Set.ncard_coe_finset]

/-- Gluing witness on `Fin 4`: two triangles ($K_3$'s) on $\{0, 1, 3\}$ and $\{1, 2, 3\}$ glued
along the $2$-vertex overlap $\{1, 3\}$ fail global $2$-rigidity by
`isGloballyRigidGraph_sup_iff`. -/
theorem not_isGloballyRigidGraph_two_triangles_fin_four :
    let S₁ : Set (Fin 4) := {0, 1, 3}
    let S₂ : Set (Fin 4) := {1, 2, 3}
    let G₁ : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun u v ↦ u ∈ S₁ ∧ v ∈ S₁)
    let G₂ : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun u v ↦ u ∈ S₂ ∧ v ∈ S₂)
    ¬ (G₁ ⊔ G₂).IsGloballyRigidGraph 2 := by
  intro S₁ S₂ G₁ G₂
  rw [isGloballyRigidGraph_sup_fromRel_iff {0, 1, 3} {1, 2, 3} {1, 3}
    (by simp [S₁]) (by simp [S₂]) (by ext x; fin_cases x <;> simp [S₁, S₂])
    (by ext x; fin_cases x <;> simp [S₁, S₂]) (by decide) (by decide)]
  decide

/-- Gluing witness on `Fin 5`: two $K_4$'s on $\{0, 1, 2, 3\}$ and $\{1, 2, 3, 4\}$ glued along the
$3$-vertex triangle $\{1, 2, 3\}$ form a generically globally $2$-rigid graph. -/
theorem isGloballyRigidGraph_two_k4_fin_five :
    let S₁ : Set (Fin 5) := {0, 1, 2, 3}
    let S₂ : Set (Fin 5) := {1, 2, 3, 4}
    let G₁ : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun u v ↦ u ∈ S₁ ∧ v ∈ S₁)
    let G₂ : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun u v ↦ u ∈ S₂ ∧ v ∈ S₂)
    (G₁ ⊔ G₂).IsGloballyRigidGraph 2 := by
  intro S₁ S₂ G₁ G₂
  rw [isGloballyRigidGraph_sup_fromRel_iff {0, 1, 2, 3} {1, 2, 3, 4} {1, 2, 3}
    (by simp [S₁]) (by simp [S₂]) (by ext x; fin_cases x <;> simp [S₁, S₂])
    (by ext x; fin_cases x <;> simp [S₁, S₂]) (by decide) (by decide)]
  decide

/-- Gluing witness on `Fin 6`: two $K_4$'s on $\{0, 1, 2, 3\}$ and $\{2, 3, 4, 5\}$ glued along the
$2$-vertex edge $\{2, 3\}$ are not generically globally $2$-rigid. -/
theorem not_isGloballyRigidGraph_two_k4_fin_six :
    let S₁ : Set (Fin 6) := {0, 1, 2, 3}
    let S₂ : Set (Fin 6) := {2, 3, 4, 5}
    let G₁ : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun u v ↦ u ∈ S₁ ∧ v ∈ S₁)
    let G₂ : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun u v ↦ u ∈ S₂ ∧ v ∈ S₂)
    ¬ (G₁ ⊔ G₂).IsGloballyRigidGraph 2 := by
  intro S₁ S₂ G₁ G₂
  rw [isGloballyRigidGraph_sup_fromRel_iff {0, 1, 2, 3} {2, 3, 4, 5} {2, 3}
    (by simp [S₁]) (by simp [S₂]) (by ext x; fin_cases x <;> simp [S₁, S₂])
    (by ext x; fin_cases x <;> simp [S₁, S₂]) (by decide) (by decide)]
  decide

end NonVacuityWitnesses

end SimpleGraph
