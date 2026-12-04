module

public import PaperLib.LinearAlgebra.Matrix.CircuitImbalance.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal Self-Duality and Extended Subspace Duality for Circuit Imbalances

Orthogonal complement duality for circuit imbalance measures on subspaces `W ≤ (n → ℝ)` and
extended subspaces `extendedSubspace A = ker (A | -I_m)`, proved under standard Lean axioms:

1. **Dot-product orthogonal complement (`PaperLib.CircuitImbalance.dotOrthogonal`)**:
   definition, membership characterization, lattice extremes (`⊥`, `⊤`), antitonicity,
   complementarity (`isCompl_dotOrthogonal`), involution (`dotOrthogonal_dotOrthogonal`), and
   full-row-rank matrix kernel representation (`exists_repr_eq_dotOrthogonal`).
2. **Coordinate-permutation invariance**: invariance of `IsElementaryVector` and
   `circuitImbalance` under coordinate reindexing (`LinearEquiv.funCongrLeft`).
3. **Orthogonal self-duality (`PaperLib.CircuitImbalance.circuitImbalance_dotOrthogonal`)**:
   `circuitImbalance (dotOrthogonal W) = circuitImbalance W` for every `W : Submodule ℝ (n → ℝ)`.
4. **Extended dual subspace and column-deletion monotonicity**:
   `dotOrthogonal (extendedSubspace A) = ker (I_n | Aᵀ)`,
   `matrixCircuitImbalance (Matrix.fromCols Aᵀ 1) = circuitImbalance (extendedSubspace A)`,
   `matrixCircuitImbalance (Matrix.fromCols Aᵀ (Matrix.fromCols 1 (-1))) =`
   `circuitImbalance (extendedSubspace A)`, and monotonicity of `κ(A)`, `κ(X_A)`, and `κ̄(X_A)`
   under injective column submatrices.

## Main definitions

* `PaperLib.CircuitImbalance.dotOrthogonal`: standard dot-product orthogonal complement of a
  submodule `W ≤ (n → R)`.

## Main results

* `PaperLib.CircuitImbalance.dotOrthogonal_def`,
  `PaperLib.CircuitImbalance.mem_dotOrthogonal_iff`,
  `PaperLib.CircuitImbalance.dotOrthogonal_bot`,
  `PaperLib.CircuitImbalance.dotOrthogonal_top`,
  `PaperLib.CircuitImbalance.antitone_dotOrthogonal`,
  `PaperLib.CircuitImbalance.le_dotOrthogonal_dotOrthogonal`,
  `PaperLib.CircuitImbalance.isCompl_dotOrthogonal`,
  `PaperLib.CircuitImbalance.dotOrthogonal_dotOrthogonal`,
  `PaperLib.CircuitImbalance.exists_repr_eq_dotOrthogonal`.
* `PaperLib.CircuitImbalance.isElementaryVector_comap_funCongrLeft`,
  `PaperLib.CircuitImbalance.circuitImbalance_comap_funCongrLeft`,
  `PaperLib.CircuitImbalance.circuitImbalance_reindex`.
* `PaperLib.CircuitImbalance.circuitImbalance_dotOrthogonal`.
* `PaperLib.CircuitImbalance.extendedSubspace_dotOrthogonal`,
  `PaperLib.CircuitImbalance.matrixCircuitImbalance_fromCols_transpose_one`,
  `PaperLib.CircuitImbalance.matrixCircuitImbalance_mul_diagonal_abs_eq_one`,
  `PaperLib.CircuitImbalance.matrixCircuitImbalance_fromCols_transpose_one_neg_one`.
* `PaperLib.CircuitImbalance.matrixCircuitImbalance_colSubmatrix_le_of_inj`,
  `PaperLib.CircuitImbalance.matrixMaxCircuitImbalance_colSubmatrix_le_of_inj`,
  `PaperLib.CircuitImbalance.extendedSubspace_colSubmatrix_circuitImbalance_le`,
  `PaperLib.CircuitImbalance.extendedSubspace_colSubmatrix_maxCircuitImbalance_le`.

## References

* J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011.
  doi:10.1093/acprof:oso/9780198566946.001.0001
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  doi:10.1017/cbo9781139020411
* F. Ekbatani, B. Natura, and L. A. Végh, *Circuit imbalance measures and linear programming*, in
  *Surveys in Combinatorics 2022*, London Math. Soc. Lecture Note Ser. 481, Cambridge University
  Press, 2022, pp. 64–114. doi:10.1017/9781009093927.004
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.CircuitImbalance

/-! ### Dot-product orthogonal complement -/

section DotOrthogonal

/-- The dot-product orthogonal complement `{y | ∀ x ∈ W, dotProduct y x = 0}` of a submodule
`W ≤ (n → R)`. -/
def dotOrthogonal {R n : Type*} [Semiring R] [Fintype n] (W : Submodule R (n → R)) :
    Submodule R (n → R) where
  carrier := {y | ∀ x ∈ W, dotProduct y x = 0}
  zero_mem' := fun _ _ ↦ zero_dotProduct _
  add_mem' := fun hy₁ hy₂ x hx ↦ by rw [add_dotProduct, hy₁ x hx, hy₂ x hx, add_zero]
  smul_mem' := fun c _ hy x hx ↦ by rw [smul_dotProduct, hy x hx, smul_zero]

theorem dotOrthogonal_def {R n : Type*} [Semiring R] [Fintype n] (W : Submodule R (n → R)) :
    (dotOrthogonal W : Set (n → R)) = {y | ∀ x ∈ W, dotProduct y x = 0} := by
  rw [dotOrthogonal]
  rfl

@[grind =]
theorem mem_dotOrthogonal_iff {R n : Type*} [Semiring R] [Fintype n]
    {W : Submodule R (n → R)} {y : n → R} :
    y ∈ dotOrthogonal W ↔ ∀ x ∈ W, dotProduct y x = 0 := by
  rw [dotOrthogonal]
  exact Iff.rfl

@[simp]
theorem dotOrthogonal_bot {R n : Type*} [Semiring R] [Fintype n] :
    dotOrthogonal (⊥ : Submodule R (n → R)) = ⊤ := by
  ext y
  simp only [mem_dotOrthogonal_iff, Submodule.mem_bot, forall_eq, dotProduct_zero,
    Submodule.mem_top]

@[simp]
theorem dotOrthogonal_top {R n : Type*} [Semiring R] [Fintype n] :
    dotOrthogonal (⊤ : Submodule R (n → R)) = ⊥ := by
  classical
  ext y
  simp only [mem_dotOrthogonal_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  refine ⟨fun hy ↦ funext fun i ↦ ?_, fun h x ↦ by simp [h]⟩
  simpa using hy (Pi.single i (1 : R))

/-- Dot-product orthogonal complementation is antitone on submodules. -/
theorem antitone_dotOrthogonal {R n : Type*} [Semiring R] [Fintype n] :
    Antitone (dotOrthogonal (R := R) (n := n)) :=
  fun _ _ h _ hy x hx ↦ hy x (h hx)

/-- Every submodule is contained in its double dot-product orthogonal complement. -/
theorem le_dotOrthogonal_dotOrthogonal {R n : Type*} [CommSemiring R] [Fintype n]
    (W : Submodule R (n → R)) : W ≤ dotOrthogonal (dotOrthogonal W) :=
  fun x hx y hy ↦ by rw [dotProduct_comm, hy x hx]

/-- Over `ℝ`, every subspace `W ≤ (n → ℝ)` is complemented by `dotOrthogonal W`. -/
theorem isCompl_dotOrthogonal {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) :
    IsCompl W (dotOrthogonal W) := by
  refine isCompl_iff.mpr ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hvW hvO
    by_contra hv0
    exact (dotProduct_self_eq_zero.not.mpr hv0) (hvO v hvW)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let e := (EuclideanSpace.equiv n ℝ).symm
    let W' : Submodule ℝ (EuclideanSpace ℝ n) := W.map e.toLinearMap
    let u' : EuclideanSpace ℝ n := W'.starProjection (e x)
    let w' : EuclideanSpace ℝ n := e x - u'
    have huW : e.symm u' ∈ W := by
      obtain ⟨u, huW, hu_eq⟩ := Submodule.mem_map.mp (Submodule.starProjection_apply_mem W' (e x))
      have heq : e.symm u' = u := by simpa [u'] using congrArg e.symm hu_eq.symm
      rwa [heq]
    have hwO : e.symm w' ∈ dotOrthogonal W := fun v hvW ↦ by
      have hw'_orth : w' ∈ W'ᗮ := Submodule.sub_starProjection_mem_orthogonal (K := W') (e x)
      have hinner : @inner ℝ _ _ (e v) w' = 0 := hw'_orth (e v) (Submodule.mem_map_of_mem hvW)
      have hdot : dotProduct (e.symm w') v = @inner ℝ _ _ (e v) w' := by
        simp [e, PiLp.inner_apply, dotProduct]
      rw [hdot, hinner]
    have hsum : e.symm u' + e.symm w' = x := by
      rw [← map_add]
      simp [w', add_sub_cancel]
    rw [← hsum]
    exact Submodule.add_mem_sup huW hwO

@[simp]
theorem dotOrthogonal_dotOrthogonal {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) :
    dotOrthogonal (dotOrthogonal W) = W := by
  refine le_antisymm (fun y hy ↦ ?_) (le_dotOrthogonal_dotOrthogonal W)
  obtain ⟨w, hw, z, hz, rfl⟩ :=
    Submodule.mem_sup.mp ((codisjoint_iff.mp (isCompl_dotOrthogonal W).codisjoint).ge
      (Submodule.mem_top : y ∈ ⊤))
  have hz_orth : z ∈ dotOrthogonal (dotOrthogonal W) := by
    simpa [add_sub_cancel_left] using
      (dotOrthogonal (dotOrthogonal W)).sub_mem hy (le_dotOrthogonal_dotOrthogonal W hw)
  have hz0 : z = 0 := dotProduct_self_eq_zero.mp (hz_orth z hz)
  simpa [hz0] using hw

/-- Every subspace `W ≤ (n → ℝ)` is the kernel of a matrix `M : Matrix (Fin r) n ℝ` whose rows
form a basis of `dotOrthogonal W`. -/
theorem exists_repr_eq_dotOrthogonal {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) :
    ∃ (r : ℕ) (M : Matrix (Fin r) n ℝ),
      W = LinearMap.ker M.mulVecLin ∧
      dotOrthogonal W = LinearMap.range Mᵀ.mulVecLin ∧
      LinearIndependent ℝ M := by
  let b := Module.finBasis ℝ (dotOrthogonal W)
  refine ⟨Module.finrank ℝ (dotOrthogonal W), Matrix.of fun i j ↦ (b i : n → ℝ) j, ?_, ?_, ?_⟩
  · ext x
    have hx_orth : x ∈ W ↔ ∀ y ∈ dotOrthogonal W, dotProduct y x = 0 := by
      conv_lhs => rw [← dotOrthogonal_dotOrthogonal W]
      simp only [mem_dotOrthogonal_iff, dotProduct_comm]
    rw [hx_orth, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hx ↦ funext fun i ↦ hx (b i : n → ℝ) (b i).2, fun hx y hy ↦ ?_⟩
    have hmem : (⟨y, hy⟩ : dotOrthogonal W) ∈ Submodule.span ℝ (Set.range b) := by
      rw [b.span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hy_eq : y = ∑ i, c i • (b i : n → ℝ) := by
      have := congrArg Subtype.val hc
      simpa using this.symm
    rw [hy_eq, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hbi : dotProduct (b i : n → ℝ) x = 0 := by
      simpa [Matrix.mulVec] using congrFun hx i
    rw [smul_dotProduct, smul_eq_mul, hbi, mul_zero]
  · ext y
    rw [LinearMap.mem_range]
    have hmul : ∀ v : Fin (Module.finrank ℝ (dotOrthogonal W)) → ℝ,
        (Matrix.of fun i j ↦ (b i : n → ℝ) j)ᵀ *ᵥ v = ∑ i, v i • (b i : n → ℝ) := fun v ↦ by
      ext j
      simp [Matrix.mulVec, dotProduct, mul_comm]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hmem : (⟨y, hy⟩ : dotOrthogonal W) ∈ Submodule.span ℝ (Set.range b) := by
        rw [b.span_eq]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c, ?_⟩
      rw [Matrix.mulVecLin_apply, hmul]
      simpa using congrArg Subtype.val hc
    · rintro ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, hmul]
      exact Submodule.sum_mem _ fun i _ ↦ (dotOrthogonal W).smul_mem _ (b i).2
  · exact b.linearIndependent.map' (dotOrthogonal W).subtype (Submodule.ker_subtype _)

end DotOrthogonal

/-! ### Coordinate-permutation invariance -/

section Reindex

/-- Coordinate permutation preserves elementary vectors via `LinearEquiv.funCongrLeft`. -/
theorem isElementaryVector_comap_funCongrLeft {R M n n' : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (W : Submodule R (n → M)) (e : n ≃ n') {g : n' → M} :
    IsElementaryVector
        (W.comap (LinearEquiv.funCongrLeft R M e : (n' → M) →ₗ[R] (n → M))) g ↔
      IsElementaryVector W (g ∘ e) := by
  have hmem : ∀ u : n' → M,
      u ∈ W.comap (LinearEquiv.funCongrLeft R M e : (n' → M) →ₗ[R] (n → M)) ↔ u ∘ e ∈ W :=
    fun _ ↦ Iff.rfl
  have hsupp_comp : ∀ u : n' → M, Function.support (u ∘ e) = e ⁻¹' Function.support u :=
    fun _ ↦ rfl
  rw [isElementaryVector_iff, isElementaryVector_iff]
  refine ⟨fun ⟨hgW, hg0, hmin⟩ ↦ ⟨(hmem g).mp hgW, fun h0 ↦ hg0 (funext fun j ↦ by
      simpa using congrFun h0 (e.symm j)), fun h hhW hh0 hsub ↦ ?_⟩,
    fun ⟨hgW, hg0, hmin⟩ ↦ ⟨(hmem g).mpr hgW, fun h0 ↦ hg0 (by simp [h0]),
      fun h hhW hh0 hsub ↦ ?_⟩⟩
  · let h' : n' → M := h ∘ e.symm
    have hh'W : h' ∈ W.comap (LinearEquiv.funCongrLeft R M e : (n' → M) →ₗ[R] (n → M)) := by
      rw [hmem]
      simpa [h', Function.comp_assoc] using hhW
    have hh'0 : h' ≠ 0 := fun h0 ↦ hh0 (funext fun i ↦ by
      simpa [h'] using congrFun h0 (e i))
    have hh'sub : Function.support h' ⊆ Function.support g := fun j hj ↦ by
      have hmem' : e.symm j ∈ Function.support (g ∘ e) := hsub (by simpa [h'] using hj)
      simpa [Function.mem_support] using hmem'
    have heq := hmin h' hh'W hh'0 hh'sub
    ext i
    have := congrArg (e ⁻¹' ·) heq
    simpa [h', hsupp_comp] using Set.ext_iff.mp this i
  · have heq := hmin (h ∘ e) ((hmem h).mp hhW)
      (fun h0 ↦ hh0 (funext fun j ↦ by simpa using congrFun h0 (e.symm j)))
      (fun i hi ↦ hsub hi)
    ext j
    have := congrArg (fun S ↦ e.symm ⁻¹' S) heq
    simpa [Function.mem_support] using Set.ext_iff.mp this j

/-- Coordinate permutation invariance for `circuitImbalance` under `comap`. -/
theorem circuitImbalance_comap_funCongrLeft {n n' : Type*} (W : Submodule ℝ (n → ℝ))
    (e : n ≃ n') :
    circuitImbalance
        (W.comap (LinearEquiv.funCongrLeft ℝ ℝ e : (n' → ℝ) →ₗ[ℝ] (n → ℝ))) =
      circuitImbalance W := by
  let W' := W.comap (LinearEquiv.funCongrLeft ℝ ℝ e : (n' → ℝ) →ₗ[ℝ] (n → ℝ))
  have hset : ({(1 : ℝ)} ∪ {r : ℝ | ∃ g, IsElementaryVector W' g ∧
        ∃ i ∈ Function.support g, ∃ j ∈ Function.support g, r = |g j / g i|}) =
      ({(1 : ℝ)} ∪ {r : ℝ | ∃ g, IsElementaryVector W g ∧
        ∃ i ∈ Function.support g, ∃ j ∈ Function.support g, r = |g j / g i|}) := by
    ext r
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨g, hg, i, hi, j, hj, rfl⟩
      refine ⟨g ∘ e, (isElementaryVector_comap_funCongrLeft W e).mp hg, e.symm i, by simpa,
        e.symm j, by simpa, by simp⟩
    · rintro ⟨g, hg, i, hi, j, hj, rfl⟩
      have hg' : IsElementaryVector W' (g ∘ e.symm) :=
        (isElementaryVector_comap_funCongrLeft W e).mpr (by simpa [Function.comp_assoc] using hg)
      refine ⟨g ∘ e.symm, hg', e i, by simpa, e j, by simpa, by simp⟩
  rw [circuitImbalance_def, circuitImbalance_def, hset]

/-- Coordinate permutation invariance for `circuitImbalance` under `map`. -/
theorem circuitImbalance_reindex {n n' : Type*} (W : Submodule ℝ (n → ℝ)) (e : n ≃ n') :
    circuitImbalance
        (W.map (LinearEquiv.funCongrLeft ℝ ℝ e.symm : (n → ℝ) →ₗ[ℝ] (n' → ℝ))) =
      circuitImbalance W := by
  have hmap : W.map (LinearEquiv.funCongrLeft ℝ ℝ e.symm : (n → ℝ) →ₗ[ℝ] (n' → ℝ)) =
      W.comap (LinearEquiv.funCongrLeft ℝ ℝ e : (n' → ℝ) →ₗ[ℝ] (n → ℝ)) := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
    refine ⟨?_, fun hx ↦ ⟨x ∘ e, hx, by ext j; simp [LinearEquiv.funCongrLeft_apply]⟩⟩
    rintro ⟨y, hy, rfl⟩
    have hcomp :
        (LinearEquiv.funCongrLeft ℝ ℝ e) ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) y) = y := by
      ext i
      simp [LinearEquiv.funCongrLeft_apply]
    rwa [hcomp]
  rw [hmap, circuitImbalance_comap_funCongrLeft]

end Reindex

/-! ### Orthogonal self-duality -/

section SelfDuality

private lemma circuitImbalance_le_dotOrthogonal {n : Type*} [Fintype n]
    (W : Submodule ℝ (n → ℝ)) :
    circuitImbalance W ≤ circuitImbalance (dotOrthogonal W) := by
  classical
  refine circuitImbalance_le_of_forall (one_le_circuitImbalance _) ?_
  intro g hg i hi j hj
  by_cases hij : i = j
  · subst hij
    rw [div_self hi, abs_one]
    exact one_le_circuitImbalance _
  · obtain ⟨r, M, hW_ker, hW_range, hM_li⟩ := exists_repr_eq_dotOrthogonal W
    have hg_ker : IsElementaryVector (LinearMap.ker M.mulVecLin) g := by rwa [← hW_ker]
    have hli_sdiff : LinearIndepOn ℝ M.col (Function.support g \ {j}) :=
      hg_ker.linearIndepOn_col_sdiff hj
    let B : Set n := hli_sdiff.extend (Set.subset_univ _)
    have hsub_B : Function.support g \ {j} ⊆ B := hli_sdiff.subset_extend _
    have hli_B : LinearIndepOn ℝ M.col B := hli_sdiff.linearIndepOn_extend _
    have hspan_all : Submodule.span ℝ (M.col '' Set.univ) = ⊤ := by
      set S : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ (M.col '' Set.univ)
      have hS_orth : dotOrthogonal S = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hsum0 : ∑ a : Fin r, v a • M a = 0 := by
          ext k
          have hdot : dotProduct v (M.col k) = 0 :=
            hv (M.col k) (Submodule.subset_span ⟨k, Set.mem_univ k, rfl⟩)
          simpa [dotProduct, Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            hdot
        exact funext (Fintype.linearIndependent_iff.mp hM_li v hsum0)
      rw [← dotOrthogonal_dotOrthogonal S, hS_orth, dotOrthogonal_bot]
    have hspan_B : Submodule.span ℝ (M.col '' B) = ⊤ :=
      (hli_sdiff.span_image_extend_eq_span_image (Set.subset_univ _)).trans hspan_all
    let b : Module.Basis B ℝ (Fin r → ℝ) :=
      Module.Basis.mk hli_B.linearIndependent (by
        rw [Set.range_comp', Subtype.range_coe_subtype, Set.ofPred_mem_eq]
        exact hspan_B.ge)
    have hb_apply : ∀ b' : B, b b' = M.col (b' : n) := fun b' ↦ Module.Basis.mk_apply _ _ b'
    have hiB : i ∈ B := hsub_B ⟨hi, hij⟩
    let iB : B := ⟨i, hiB⟩
    let v : Fin r → ℝ := fun a ↦ b.coord iB (Pi.single a (1 : ℝ))
    have hv_dot : ∀ w : Fin r → ℝ, dotProduct v w = b.coord iB w := fun w ↦ by
      have hw : w = ∑ a : Fin r, w a • Pi.single a (1 : ℝ) := by
        ext a'; simp [Pi.single_apply]
      conv_rhs => rw [hw]
      simp [v, dotProduct, map_sum, map_smul, mul_comm]
    let h : n → ℝ := Mᵀ *ᵥ v
    have hhW : h ∈ dotOrthogonal W := by
      rw [hW_range]
      exact ⟨v, rfl⟩
    have hh_eval : ∀ k : n, h k = dotProduct v (M.col k) := fun k ↦ by
      simp [h, Matrix.mulVec, dotProduct, mul_comm]
    have hh_basis : ∀ b' : B, h (b' : n) = if b' = iB then 1 else 0 := fun b' ↦ by
      rw [hh_eval, ← hb_apply, hv_dot, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, eq_comm]
    have hhi : h i = 1 := by simpa [iB] using hh_basis iB
    have hh0 : h ≠ 0 := fun h0 ↦ one_ne_zero (hhi ▸ congrFun h0 i)
    have hh_elem : IsElementaryVector (dotOrthogonal W) h := by
      rw [isElementaryVector_iff]
      refine ⟨hhW, hh0, fun y hyW hy0 hysub ↦ ?_⟩
      obtain ⟨w, hw⟩ := hW_range ▸ hyW
      have hw_eq : y = Mᵀ *ᵥ w := hw.symm
      let d : Fin r → ℝ := w - y i • v
      have hd_zero : ∀ b' : B, dotProduct d (b b') = 0 := fun b' ↦ by
        rw [hb_apply, show dotProduct d (M.col (b' : n)) = (Mᵀ *ᵥ d) (b' : n) by
          simp [Matrix.mulVec, dotProduct, mul_comm]]
        have hMd : Mᵀ *ᵥ d = y - y i • h := by
          simp [d, h, hw_eq, Matrix.mulVec_sub, Matrix.mulVec_smul]
        rw [hMd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hbi : b' = iB
        · subst hbi; simp [iB, hhi]
        · have hb'_h : h (b' : n) = 0 := by simp [hh_basis b', hbi]
          have hb'_y : y (b' : n) = 0 := Function.notMem_support.mp fun hyb ↦
            (hysub hyb) hb'_h
          simp [hb'_y, hb'_h]
      have hd_all : ∀ u : Fin r → ℝ, dotProduct d u = 0 := fun u ↦ by
        have hu : u ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨c, rfl⟩ := hu
        simp [dotProduct_sum, dotProduct_smul, hd_zero]
      have hd0 : d = 0 := dotProduct_self_eq_zero.mp (hd_all d)
      have hy_eq : y = y i • h := by
        have hsub0 : y - y i • h = 0 := by
          calc y - y i • h = Mᵀ *ᵥ w - y i • (Mᵀ *ᵥ v) := by rw [hw_eq]
            _ = Mᵀ *ᵥ (w - y i • v) := by rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
            _ = Mᵀ *ᵥ d := rfl
            _ = 0 := by rw [hd0, Matrix.mulVec_zero]
        exact sub_eq_zero.mp hsub0
      have hyi0 : y i ≠ 0 := fun h0 ↦ hy0 (by rw [hy_eq, h0, zero_smul])
      ext k
      rw [hy_eq, Function.mem_support, Function.mem_support, Pi.smul_apply, smul_eq_mul,
        mul_ne_zero_iff]
      exact and_iff_right hyi0
    have hdot_hg : dotProduct h g = 0 := hhW g hg.mem
    have hsum_hg : dotProduct h g = h i * g i + h j * g j := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, h k * g k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          by_cases hkg : k ∈ Function.support g
          · have hkB : k ∈ B := hsub_B ⟨hkg, hkj⟩
            have hk_ne : (⟨k, hkB⟩ : B) ≠ iB := fun heq ↦ hki (congrArg Subtype.val heq)
            simp [hh_basis ⟨k, hkB⟩, hk_ne]
          · simp [Function.notMem_support.mp hkg]
      rw [hrest, add_zero]
    have hhj : h j = -g i / g j := by
      have h0 : g i + h j * g j = 0 := by
        simpa [hdot_hg, hhi] using hsum_hg.symm
      exact eq_div_of_mul_eq hj (by linarith)
    have hhj0 : j ∈ Function.support h := by
      rw [Function.mem_support, hhj]
      exact div_ne_zero (neg_ne_zero.mpr hi) hj
    have hhi0 : i ∈ Function.support h := by
      rw [Function.mem_support, hhi]
      exact one_ne_zero
    have hratio : |g j / g i| = |h i / h j| := by
      rw [hhi, hhj, one_div, inv_div, abs_div, abs_div, abs_neg]
    rw [hratio]
    exact hh_elem.abs_div_le_circuitImbalance hhj0 hhi0

/-- **Orthogonal self-duality of fractional circuit imbalance**: for every subspace
`W ≤ (n → ℝ)` with finite `n`, `κ(W⊥) = κ(W)`. -/
theorem circuitImbalance_dotOrthogonal {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) :
    circuitImbalance (dotOrthogonal W) = circuitImbalance W :=
  le_antisymm
    (by simpa [dotOrthogonal_dotOrthogonal] using
      circuitImbalance_le_dotOrthogonal (dotOrthogonal W))
    (circuitImbalance_le_dotOrthogonal W)

end SelfDuality

/-! ### Extended dual subspaces and column-deletion monotonicity -/

section ExtendedDual

/-- The dot-product orthogonal complement of `extendedSubspace A = ker (A | -I_m)` is
`ker (I_n | Aᵀ)`. -/
theorem extendedSubspace_dotOrthogonal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    dotOrthogonal (extendedSubspace A) =
      LinearMap.ker (Matrix.fromCols (1 : Matrix n n ℝ) Aᵀ).mulVecLin := by
  ext u
  rw [mem_dotOrthogonal_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have heval : (Matrix.fromCols (1 : Matrix n n ℝ) Aᵀ) *ᵥ u =
      u ∘ Sum.inl + Aᵀ *ᵥ (u ∘ Sum.inr) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  rw [heval]
  refine ⟨fun hu ↦ ?_, fun hu x hx ↦ ?_⟩
  · have hmem_bot : u ∘ Sum.inl + Aᵀ *ᵥ (u ∘ Sum.inr) ∈ (⊥ : Submodule ℝ (n → ℝ)) := by
      rw [← dotOrthogonal_top (R := ℝ) (n := n), mem_dotOrthogonal_iff]
      intro z _
      let x : n ⊕ m → ℝ := Sum.elim z (A *ᵥ z)
      have hx : x ∈ extendedSubspace A := by
        rw [mem_extendedSubspace_iff]
        ext i
        simp [x]
      have hdot := hu x hx
      have hdot_split : dotProduct u x =
          dotProduct (u ∘ Sum.inl + Aᵀ *ᵥ (u ∘ Sum.inr)) z := by
        simp only [dotProduct, Fintype.sum_sum_type, x, Sum.elim_inl, Sum.elim_inr,
          Pi.add_apply, Matrix.mulVec, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib,
          Function.comp_apply]
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rwa [hdot_split] at hdot
    exact (Submodule.mem_bot ℝ).mp hmem_bot
  · rw [mem_extendedSubspace_iff] at hx
    have hx_split : x = Sum.elim (x ∘ Sum.inl) (A *ᵥ (x ∘ Sum.inl)) := by
      ext (i | j)
      · rfl
      · exact (congrFun hx j).symm
    have hdot_split : dotProduct u x =
        dotProduct (u ∘ Sum.inl + Aᵀ *ᵥ (u ∘ Sum.inr)) (x ∘ Sum.inl) := by
      conv_lhs => rw [hx_split]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Matrix.mulVec, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib,
        Function.comp_apply]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot_split, hu, zero_dotProduct]

/-- **Extended dual subspace invariance**: `κ(Aᵀ | I_n) = κ(X_A)`. -/
theorem matrixCircuitImbalance_fromCols_transpose_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    matrixCircuitImbalance (Matrix.fromCols Aᵀ (1 : Matrix n n ℝ)) =
      circuitImbalance (extendedSubspace A) := by
  have hsub : Matrix.fromCols Aᵀ (1 : Matrix n n ℝ) =
      (Matrix.fromCols (1 : Matrix n n ℝ) Aᵀ).submatrix id (Equiv.sumComm m n) := by
    ext i (j | j) <;> simp
  rw [hsub, matrixCircuitImbalance_duplicateCol _ (Equiv.sumComm m n).surjective]
  change circuitImbalance (LinearMap.ker (Matrix.fromCols (1 : Matrix n n ℝ) Aᵀ).mulVecLin) = _
  rw [← extendedSubspace_dotOrthogonal A, circuitImbalance_dotOrthogonal]

/-- Scaling columns of `A` by signs `c : n → ℝ` (`∀ j, |c j| = 1`) preserves
`matrixCircuitImbalance`. -/
theorem matrixCircuitImbalance_mul_diagonal_abs_eq_one {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : n → ℝ} (hc : ∀ j, |c j| = 1) :
    matrixCircuitImbalance (A * Matrix.diagonal c) = matrixCircuitImbalance A := by
  have hc0 : ∀ j, c j ≠ 0 := fun j h0 ↦ by simpa [h0] using hc j
  have hratio : ∀ i j, |c i / c j| ≤ 1 := fun i j ↦ by
    rw [abs_div, hc i, hc j, div_one]
  refine le_antisymm ?_ ?_
  · simpa using matrixCircuitImbalance_mul_diagonal_le A hc0 le_rfl hratio
  · have hcc : A * Matrix.diagonal c * Matrix.diagonal c = A := by
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have hsq : (fun j ↦ c j * c j) = fun _ ↦ (1 : ℝ) := funext fun j ↦ by
        rcases abs_eq (zero_le_one' ℝ) |>.mp (hc j) with h1 | h1 <;> simp [h1]
      rw [hsq, Matrix.diagonal_one, Matrix.mul_one]
    have hle := matrixCircuitImbalance_mul_diagonal_le (A * Matrix.diagonal c) hc0 le_rfl hratio
    simpa [hcc] using hle

/-- **Three-block extended dual invariance**: `κ(Aᵀ | I_n | -I_n) = κ(X_A)`. -/
theorem matrixCircuitImbalance_fromCols_transpose_one_neg_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    matrixCircuitImbalance
        (Matrix.fromCols Aᵀ (Matrix.fromCols (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ))) =
      circuitImbalance (extendedSubspace A) := by
  let f : m ⊕ (n ⊕ n) → m ⊕ n := Sum.elim Sum.inl (Sum.elim Sum.inr Sum.inr)
  have hf : Function.Surjective f := fun x ↦ by
    rcases x with i | j
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (Sum.inl j), rfl⟩
  let c : m ⊕ (n ⊕ n) → ℝ := Sum.elim 1 (Sum.elim 1 (-1))
  have hc : ∀ k, |c k| = 1 := fun k ↦ by
    rcases k with _ | (j | j) <;> simp [c]
  have hprod : Matrix.fromCols Aᵀ (Matrix.fromCols (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ)) =
      (Matrix.fromCols Aᵀ (1 : Matrix n n ℝ)).submatrix id f * Matrix.diagonal c := by
    ext i (j | (j | j)) <;> simp [f, c, Matrix.mul_diagonal]
  rw [hprod, matrixCircuitImbalance_mul_diagonal_abs_eq_one _ hc,
    matrixCircuitImbalance_duplicateCol _ hf, matrixCircuitImbalance_fromCols_transpose_one]

end ExtendedDual

/-! ### Column-deletion monotonicity -/

section ColumnSubmatrix

private lemma mulVec_extend_of_inj {m n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) {f : n' → n} (hf : Function.Injective f) (g' : n' → ℝ) :
    (A.submatrix id f) *ᵥ g' = A *ᵥ Function.extend f g' 0 := by
  classical
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  conv_lhs =>
    arg 2
    ext k
    rw [← hf.extend_apply g' 0 k]
  rw [← Finset.sum_image (f := fun j ↦ A r j * Function.extend f g' 0 j)
      (fun k₁ _ k₂ _ h ↦ hf h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hj_range : j ∉ Set.range f :=
    fun ⟨k, hk⟩ ↦ hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  simp [Function.extend_apply' _ _ _ hj_range]

private lemma isElementaryVector_extend_of_inj {m n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) {f : n' → n} (hf : Function.Injective f) {g' : n' → ℝ}
    (hg' : IsElementaryVector (LinearMap.ker (A.submatrix id f).mulVecLin) g') :
    IsElementaryVector (LinearMap.ker A.mulVecLin) (Function.extend f g' 0) := by
  classical
  have hsupp : Function.support (Function.extend f g' 0) = f '' Function.support g' := by
    ext j
    simp only [Function.mem_support, Set.mem_image]
    refine ⟨fun hj ↦ ?_, fun ⟨k, hk, hfk⟩ ↦ by rwa [← hfk, hf.extend_apply]⟩
    by_cases hrange : j ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hrange
      exact ⟨k, by rwa [hf.extend_apply] at hj, rfl⟩
    · exact False.elim (hj (Function.extend_apply' _ _ _ hrange))
  rw [isElementaryVector_iff]
  refine ⟨?_, ?_, fun h hhW hh0 hsub ↦ ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← mulVec_extend_of_inj A hf g']
    simpa [LinearMap.mem_ker] using hg'.mem
  · obtain ⟨k, hk⟩ := hg'.support_nonempty
    exact fun h0 ↦ hk (by simpa [hf.extend_apply] using congrFun h0 (f k))
  · let h' : n' → ℝ := h ∘ f
    have h_ext : Function.extend f h' 0 = h := by
      ext j
      by_cases hrange : j ∈ Set.range f
      · obtain ⟨k, rfl⟩ := hrange
        exact hf.extend_apply _ _ _
      · rw [Function.extend_apply' _ _ _ hrange]
        by_contra hj
        obtain ⟨k, _, hfk⟩ := hsupp ▸ hsub (Function.mem_support.mpr fun h0 ↦ hj h0.symm)
        exact hrange ⟨k, hfk⟩
    have hh'ker : h' ∈ LinearMap.ker (A.submatrix id f).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_extend_of_inj A hf h', h_ext]
      simpa [LinearMap.mem_ker] using hhW
    have hh'0 : h' ≠ 0 := fun h0 ↦ hh0 (by rw [← h_ext, h0]; ext j; simp [Function.extend])
    have hh'sub : Function.support h' ⊆ Function.support g' := fun k hk ↦ by
      obtain ⟨k₀, hk₀, hfk⟩ := hsupp ▸ hsub (by simpa [h'] using hk)
      exact (hf hfk) ▸ hk₀
    have heq := hg'.support_minimal hh'ker hh'0 hh'sub
    rw [hsupp]
    ext j
    refine ⟨fun hj ↦ hsupp ▸ hsub hj, fun hj ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := hj
    have hk' : k ∈ Function.support h' := by rwa [heq]
    exact hk'

/-- **Column-deletion monotonicity for `κ(A)`**: restricting `A` to an injective column submatrix
`A.submatrix id f` does not increase `matrixCircuitImbalance`. -/
theorem matrixCircuitImbalance_colSubmatrix_le_of_inj {m n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) {f : n' → n} (hf : Function.Injective f) :
    matrixCircuitImbalance (A.submatrix id f) ≤ matrixCircuitImbalance A := by
  refine circuitImbalance_le_of_forall (one_le_circuitImbalance _) ?_
  intro g' hg' i' hi' j' hj'
  have hg := isElementaryVector_extend_of_inj A hf hg'
  have hi : f i' ∈ Function.support (Function.extend f g' 0) := by
    simpa [Function.mem_support, hf.extend_apply] using hi'
  have hj : f j' ∈ Function.support (Function.extend f g' 0) := by
    simpa [Function.mem_support, hf.extend_apply] using hj'
  simpa [hf.extend_apply] using hg.abs_div_le_circuitImbalance hi hj

/-- **Column-deletion monotonicity for `κ̄(A)`**: restricting `A` to an injective column submatrix
`A.submatrix id f` does not increase `matrixMaxCircuitImbalance`. -/
theorem matrixMaxCircuitImbalance_colSubmatrix_le_of_inj {m n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) {f : n' → n} (hf : Function.Injective f) :
    matrixMaxCircuitImbalance (A.submatrix id f) ≤ matrixMaxCircuitImbalance A := by
  classical
  change maxCircuitImbalance (LinearMap.ker (A.submatrix id f).mulVecLin) ≤
    maxCircuitImbalance (LinearMap.ker A.mulVecLin)
  rw [maxCircuitImbalance_def]
  refine csSup_le ⟨1, Set.mem_union_left _ (Set.mem_singleton 1)⟩ ?_
  rintro k (rfl | ⟨g', hg', i', rfl⟩)
  · exact one_le_maxCircuitImbalance _
  · let g : n → ℤ := Function.extend f g' 0
    have hcast : (fun j ↦ (g j : ℝ)) = Function.extend f (fun k ↦ (g' k : ℝ)) 0 := by
      ext j
      by_cases hrange : j ∈ Set.range f
      · obtain ⟨k, rfl⟩ := hrange
        simp [g, hf.extend_apply]
      · simp [g, Function.extend_apply' _ _ _ hrange]
    have hg_elem : IsElementaryVector (LinearMap.ker A.mulVecLin) (fun j ↦ (g j : ℝ)) := by
      rw [hcast]
      exact isElementaryVector_extend_of_inj A hf hg'.isElementaryVector
    have hgcd : Finset.univ.gcd (fun j ↦ (g j).natAbs) = 1 := by
      refine Nat.dvd_one.mp ?_
      rw [← hg'.gcd_eq_one]
      refine Finset.dvd_gcd fun k _ ↦ ?_
      simpa [g, hf.extend_apply] using
        Finset.gcd_dvd (f := fun j ↦ (g j).natAbs) (Finset.mem_univ (f k))
    have hg : IsPrimitiveIntElementary (LinearMap.ker A.mulVecLin) g :=
      isPrimitiveIntElementary_iff.mpr ⟨hg_elem, hgcd⟩
    simpa [g, hf.extend_apply] using hg.natAbs_le_maxCircuitImbalance (f i')

/-- **Extended-subspace column-deletion monotonicity for `κ(X_A)`**: restricting `A` to an
injective column submatrix `A.submatrix id f` does not increase
`circuitImbalance (extendedSubspace A)`. -/
theorem extendedSubspace_colSubmatrix_circuitImbalance_le {m n n' : Type*}
    [Fintype m] [Fintype n] [Fintype n'] [DecidableEq m]
    (A : Matrix m n ℝ) {f : n' → n} (hf : Function.Injective f) :
    circuitImbalance (extendedSubspace (A.submatrix id f)) ≤
      circuitImbalance (extendedSubspace A) := by
  have hsub : Matrix.fromCols (A.submatrix id f) (-1 : Matrix m m ℝ) =
      (Matrix.fromCols A (-1 : Matrix m m ℝ)).submatrix id (Sum.map f id) := by
    ext i (j | j) <;> simp
  rw [extendedSubspace_def, extendedSubspace_def, hsub]
  exact matrixCircuitImbalance_colSubmatrix_le_of_inj _ (hf.sumMap Function.injective_id)

/-- **Extended-subspace column-deletion monotonicity for `κ̄(X_A)`**: restricting `A` to an
injective column submatrix `A.submatrix id f` does not increase
`maxCircuitImbalance (extendedSubspace A)`. -/
theorem extendedSubspace_colSubmatrix_maxCircuitImbalance_le {m n n' : Type*}
    [Fintype m] [Fintype n] [Fintype n'] [DecidableEq m]
    (A : Matrix m n ℝ) {f : n' → n} (hf : Function.Injective f) :
    maxCircuitImbalance (extendedSubspace (A.submatrix id f)) ≤
      maxCircuitImbalance (extendedSubspace A) := by
  have hsub : Matrix.fromCols (A.submatrix id f) (-1 : Matrix m m ℝ) =
      (Matrix.fromCols A (-1 : Matrix m m ℝ)).submatrix id (Sum.map f id) := by
    ext i (j | j) <;> simp
  rw [extendedSubspace_def, extendedSubspace_def, hsub]
  exact matrixMaxCircuitImbalance_colSubmatrix_le_of_inj _ (hf.sumMap Function.injective_id)

end ColumnSubmatrix

/-! ### Nontrivial witnesses -/

section DualityWitnesses

private theorem dotOrthogonal_span_one_two :
    dotOrthogonal (Submodule.span ℝ {![(1 : ℝ), 2]}) = Submodule.span ℝ {![(-2 : ℝ), 1]} := by
  ext y
  rw [mem_dotOrthogonal_iff, Submodule.mem_span_singleton]
  refine ⟨fun hy ↦ ?_, fun ⟨c, hc⟩ x hx ↦ ?_⟩
  · have hy0 : dotProduct y ![(1 : ℝ), 2] = 0 := hy _ (Submodule.subset_span (Set.mem_singleton _))
    have hdot : y 0 + 2 * y 1 = 0 := by
      have := hy0
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] at this
      linarith
    refine ⟨y 1, ?_⟩
    ext i
    fin_cases i
    · simp; linarith
    · simp
  · rw [Submodule.mem_span_singleton] at hx
    obtain ⟨d, hd⟩ := hx
    rw [← hc, ← hd]
    simp [dotProduct, Fin.sum_univ_two]
    ring

private theorem not_mem_dotOrthogonal_span_one_two :
    ![(1 : ℝ), 1] ∉ dotOrthogonal (Submodule.span ℝ {![(1 : ℝ), 2]}) := fun h ↦ by
  have h0 := (mem_dotOrthogonal_iff.mp h) ![1, 2] (Submodule.subset_span (Set.mem_singleton _))
  simp [dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

private theorem circuitImbalance_span_one_two :
    circuitImbalance (Submodule.span ℝ {![(1 : ℝ), 2]}) = 2 := by
  set W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![(1 : ℝ), 2]}
  set g₀ : Fin 2 → ℝ := ![1, 2]
  have hg₀ : IsElementaryVector W g₀ := by
    rw [isElementaryVector_iff]
    refine ⟨Submodule.subset_span (Set.mem_singleton _),
      fun h0 ↦ by have := congrFun h0 0; norm_num [g₀] at this, fun h hhW hh0 _ ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hhW
    have hc : c ≠ 0 := fun h0 ↦ hh0 (by simp [h0])
    ext i
    rw [Function.mem_support, Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
    exact and_iff_right hc
  have hle : circuitImbalance W ≤ 2 := by
    refine circuitImbalance_le_of_forall (by norm_num) fun g hg i _ j _ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg.mem
    have hc : c ≠ 0 := fun h0 ↦ hg.ne_zero (by simp [h0])
    rw [show |(c • g₀) j / (c • g₀) i| = |g₀ j / g₀ i| by
      simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]]
    fin_cases i <;> fin_cases j <;> norm_num [g₀]
  have hge : 2 ≤ circuitImbalance W := by
    have hdiv := hg₀.abs_div_le_circuitImbalance
      (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (by simp [Function.mem_support, g₀]) (by simp [Function.mem_support, g₀])
    have hval : |g₀ 1 / g₀ 0| = 2 := by norm_num [g₀]
    linarith
  exact le_antisymm hle hge

private theorem circuitImbalance_dotOrthogonal_span_one_two :
    circuitImbalance (dotOrthogonal (Submodule.span ℝ {![(1 : ℝ), 2]})) = 2 := by
  rw [circuitImbalance_dotOrthogonal, circuitImbalance_span_one_two]

private theorem circuitImbalance_fromCols_transpose_one_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.replicateRow (Fin 1) ![(1 : ℝ), 2]
    matrixCircuitImbalance (Matrix.fromCols Aᵀ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 2 ∧
      circuitImbalance (extendedSubspace A) = 2 := by
  intro A
  have hdual := matrixCircuitImbalance_fromCols_transpose_one A
  have hX : circuitImbalance (extendedSubspace A) = 2 := by
    let g₀ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![1, 0] ![1]
    have hg₀ : IsElementaryVector (extendedSubspace A) g₀ := by
      rw [isElementaryVector_iff]
      refine ⟨?_, fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
        simpa [g₀] using congrFun h0 (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 1)), ?_⟩
      · rw [mem_extendedSubspace_iff]
        ext i; fin_cases i; simp [A, g₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro h hhW hh0 hsub
        rw [mem_extendedSubspace_iff] at hhW
        have h1 : h (Sum.inl 1) = 0 := Function.notMem_support.mp fun hm ↦
          (hsub hm) (by simp [g₀])
        have h0 : h (Sum.inr 0) = h (Sum.inl 0) := by
          have := congrFun hhW 0
          simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1] using this.symm
        have hinl0 : h (Sum.inl 0) ≠ 0 := fun hzero ↦ hh0 (funext fun x ↦ by
          rcases x with i | j
          · fin_cases i
            · exact hzero
            · exact h1
          · fin_cases j; exact h0.trans hzero)
        ext x
        rcases x with i | j
        · fin_cases i
          · simp [g₀, hinl0]
          · simp [g₀, h1]
        · fin_cases j
          · simp [g₀, h0, hinl0]
    have hg₁ : IsElementaryVector (extendedSubspace A) (Sum.elim ![(0 : ℝ), 1] ![2]) := by
      rw [isElementaryVector_iff]
      refine ⟨?_, fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
        simpa using congrFun h0 (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 1)), ?_⟩
      · rw [mem_extendedSubspace_iff]
        ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro h hhW hh0 hsub
        rw [mem_extendedSubspace_iff] at hhW
        have h0 : h (Sum.inl 0) = 0 := Function.notMem_support.mp fun hm ↦
          (hsub hm) (by simp)
        have h2 : h (Sum.inr 0) = 2 * h (Sum.inl 1) := by
          have := congrFun hhW 0
          simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0] using this.symm
        have hinl1 : h (Sum.inl 1) ≠ 0 := fun hzero ↦ hh0 (funext fun x ↦ by
          rcases x with i | j
          · fin_cases i
            · exact h0
            · exact hzero
          · fin_cases j; simp [h2, hzero])
        ext x
        rcases x with i | j
        · fin_cases i
          · simp [h0]
          · simp [hinl1]
        · fin_cases j
          · simp [h2, hinl1]
    have hle : circuitImbalance (extendedSubspace A) ≤ 2 := by
      refine circuitImbalance_le_of_forall (by norm_num) fun g hg i hi j hj ↦ ?_
      have hg_mem := mem_extendedSubspace_iff.mp hg.mem
      have hdot : g (Sum.inr 0) = g (Sum.inl 0) + 2 * g (Sum.inl 1) := by
        simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hg_mem 0).symm
      by_cases h0 : g (Sum.inl 0) = 0
      · have h1 : g (Sum.inl 1) ≠ 0 := fun h10 ↦ hg.ne_zero (funext fun x ↦ by
          rcases x with a | b
          · fin_cases a
            · exact h0
            · exact h10
          · fin_cases b; simp [hdot, h0, h10])
        have hmem_pair : ∀ k ∈ Function.support g, k = Sum.inl 1 ∨ k = Sum.inr 0 := fun k hk ↦ by
          rcases k with a | b
          · fin_cases a
            · exact False.elim (hk h0)
            · exact Or.inl rfl
          · fin_cases b; exact Or.inr rfl
        rcases hmem_pair j hj with rfl | rfl <;> rcases hmem_pair i hi with rfl | rfl
        · simp [h1]
        · rw [hdot, h0, zero_add, abs_div, abs_mul, abs_two]
          calc |g (Sum.inl 1)| / (2 * |g (Sum.inl 1)|) = 1 / 2 := by
                field_simp [abs_ne_zero.mpr h1]
            _ ≤ 2 := by norm_num
        · rw [hdot, h0, zero_add, abs_div, abs_mul, abs_two]
          calc 2 * |g (Sum.inl 1)| / |g (Sum.inl 1)| = 2 := by
                field_simp [abs_ne_zero.mpr h1]
            _ ≤ 2 := le_rfl
        · rw [div_self (show g (Sum.inr 0) ≠ 0 from hj), abs_one]; norm_num
      · by_cases h1 : g (Sum.inl 1) = 0
        · have hmem_pair : ∀ k ∈ Function.support g, k = Sum.inl 0 ∨ k = Sum.inr 0 := fun k hk ↦ by
            rcases k with a | b
            · fin_cases a
              · exact Or.inl rfl
              · exact False.elim (hk h1)
            · fin_cases b; exact Or.inr rfl
          rcases hmem_pair j hj with rfl | rfl <;> rcases hmem_pair i hi with rfl | rfl
          · simp [h0]
          · simp [hdot, h1, h0]
          · simp [hdot, h1, h0]
          · rw [div_self (show g (Sum.inr 0) ≠ 0 from hj), abs_one]; norm_num
        · have h2 : g (Sum.inr 0) = 0 := by
            by_contra h20
            have hsub : Function.support g₀ ⊆ Function.support g := by
              intro x hx
              rcases x with a | b
              · fin_cases a
                · exact h0
                · exact False.elim (hx (by simp [g₀]))
              · fin_cases b; exact h20
            have heq := hg.support_minimal hg₀.mem hg₀.ne_zero hsub
            have h1_supp : (Sum.inl 1 : Fin 2 ⊕ Fin 1) ∈ Function.support g := h1
            rw [← heq] at h1_supp
            simp [g₀] at h1_supp
          have hrel : g (Sum.inl 0) = -(2 * g (Sum.inl 1)) := by linarith
          have hmem_pair : ∀ k ∈ Function.support g, k = Sum.inl 0 ∨ k = Sum.inl 1 := fun k hk ↦ by
            rcases k with a | b
            · fin_cases a
              · exact Or.inl rfl
              · exact Or.inr rfl
            · fin_cases b; exact False.elim (hk h2)
          rcases hmem_pair j hj with rfl | rfl <;> rcases hmem_pair i hi with rfl | rfl
          · simp [h0]
          · rw [hrel, abs_div, abs_neg, abs_mul, abs_two]
            calc 2 * |g (Sum.inl 1)| / |g (Sum.inl 1)| = 2 := by
                  field_simp [abs_ne_zero.mpr h1]
              _ ≤ 2 := le_rfl
          · rw [hrel, abs_div, abs_neg, abs_mul, abs_two]
            calc |g (Sum.inl 1)| / (2 * |g (Sum.inl 1)|) = 1 / 2 := by
                  field_simp [abs_ne_zero.mpr h1]
              _ ≤ 2 := by norm_num
          · simp [h1]
    have hge : 2 ≤ circuitImbalance (extendedSubspace A) := by
      have hdiv := hg₁.abs_div_le_circuitImbalance
        (i := Sum.inl 1) (j := Sum.inr 0)
        (by simp [Function.mem_support]) (by simp [Function.mem_support])
      simpa using hdiv
    exact le_antisymm hle hge
  exact ⟨hdual.trans hX, hX⟩

end DualityWitnesses

end PaperLib.CircuitImbalance
