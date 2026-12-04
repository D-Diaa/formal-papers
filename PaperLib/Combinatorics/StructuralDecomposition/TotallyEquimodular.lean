module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularLattice

import PaperLib.Combinatorics.StructuralDecomposition.EquimodularDecomp
import PaperLib.Combinatorics.StructuralDecomposition.EquimodularStaircase
import PaperLib.Combinatorics.StructuralDecomposition.ThickInterlaceClass
import PaperLib.Combinatorics.StructuralDecomposition.ThickInterlaceIso
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith

/-!
# Simplicial te-Cones and the Chervet–Grappe–Vallée Triangulation Theorem

Theory (under standard Lean axioms) of simplicial totally equimodular cones (`Matrix.IsTeCone`),
saturated sublattices,
Hilbert bases, unimodular lattice simplices, regular unimodular Hilbert triangulations, coordinate
reindexing invariance, and rank-`≤ 1` / standard orthant base cases and full-line sharpness
counterexamples, together with the complete proof of the **Chervet–Grappe–Vallée Triangulation
Theorem** (*Math. Program.*, 2026) and its seven specializations.

## Main declarations

* `Matrix.rowCone`, `Matrix.IsTeCone`, `Matrix.saturatedSublattice`, `Matrix.hilbertBasis`,
  `Matrix.finsetCone`, `Matrix.IsUnimodularLatticeSimplex`,
  `Matrix.IsRegularUnimodularHilbertTriangulation`,
  `Matrix.HasRegularUnimodularHilbertTriangulation` (re-exported via `EquimodularLattice`)
* `Equiv.isTeCone_iff`, `Equiv.hasRegularUnimodularHilbertTriangulation_iff`
* `Matrix.hasRegularUnimodularHilbertTriangulation_rowCone_of_le_one`,
  `Matrix.hasRegularUnimodularHilbertTriangulation_of_rank_le_one`,
  `Matrix.isTeCone_nonnegOrthant`,
  `Matrix.hasRegularUnimodularHilbertTriangulation_nonnegOrthant`,
  `Matrix.not_hasRegularUnimodularHilbertTriangulation_univ_fin_one`
* `Matrix.chervetGrappeVallee_hasRegularUnimodularHilbertTriangulation`
* `Matrix.IsTeCone.hasRegularUnimodularHilbertTriangulation_of_rowBound`,
  `Matrix.IsTeCone.hasRegularUnimodularHilbertTriangulation_of_fullOrderBound`,
  `Matrix.rowCone_hasRegularUnimodularHilbertTriangulation_of_fullOrderBound`,
  `Matrix.IsTeCone.hasRegularUnimodularHilbertTriangulation_of_signedPerm`,
  `Matrix.rowCone_hasRegularUnimodularHilbertTriangulation_of_signedPerm`,
  `Matrix.IsTeCone.hasRegularUnimodularHilbertTriangulation_of_complementCore`,
  `Matrix.rowCone_hasRegularUnimodularHilbertTriangulation_of_complementCore`
-/

@[expose] public section

namespace Matrix

universe u v

/-! ### Coordinate-reindexing invariance -/

private def coordLinearEquiv {n n' : Type*} (R : Type*) [Semiring R] (e : n ≃ n') :
    (n → R) ≃ₗ[R] (n' → R) :=
  { toFun := (· ∘ e.symm), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := (· ∘ e), left_inv := fun _ ↦ by ext i; simp, right_inv := fun _ ↦ by ext j; simp }

private def coordVecEmb {n n' α : Type*} (e : n ≃ n') : (n → α) ↪ (n' → α) :=
  ⟨(· ∘ e.symm), fun _ _ h ↦ by ext i; simpa using congrFun h (e i)⟩

@[simp] private lemma coordVecEmb_apply {n n' α : Type*} (e : n ≃ n') (v : n → α) :
    coordVecEmb e v = v ∘ e.symm := rfl

private lemma comp_symm_comp {n n' α : Type*} (e : n ≃ n') (v : n → α) :
    (v ∘ e.symm) ∘ e = v := funext fun i ↦ by simp

private lemma mem_image_comp_symm_iff {n n' : Type*} (e : n ≃ n') {C : Set (n → ℝ)} {y : n' → ℝ} :
    y ∈ (fun x : n → ℝ ↦ x ∘ e.symm) '' C ↔ y ∘ e ∈ C :=
  ⟨fun ⟨_, hx, h⟩ ↦ by subst h; rwa [comp_symm_comp], fun hy ↦ ⟨y ∘ e, hy, by ext j; simp⟩⟩

private lemma image_comp_symm_symm {n n' : Type*} (e : n ≃ n') (C : Set (n → ℝ)) :
    (fun y : n' → ℝ ↦ y ∘ e.symm.symm) '' ((fun x : n → ℝ ↦ x ∘ e.symm) '' C) = C := by
  ext x; rw [mem_image_comp_symm_iff e.symm, mem_image_comp_symm_iff e, comp_symm_comp]

private lemma isTeCone_image_comp_symm {n n' : Type*} (e : n ≃ n') {C : Set (n → ℝ)}
    (hC : IsTeCone C) : IsTeCone ((fun x : n → ℝ ↦ x ∘ e.symm) '' C) := by
  rcases hC with ⟨k, A, hA, hli, rfl⟩; let L := coordLinearEquiv ℝ e
  refine ⟨k, A.submatrix id e.symm, hA.submatrix id e.symm, hli.map' L.toLinearMap L.ker, ?_⟩
  ext y; rw [mem_image_comp_symm_iff e, mem_rowCone_iff, mem_rowCone_iff]
  exact ⟨fun ⟨c, hc, hy⟩ ↦ ⟨c, hc, by ext j; simpa [Finset.sum_apply] using congrFun hy (e.symm j)⟩,
    fun ⟨c, hc, hy⟩ ↦ ⟨c, hc, by ext i; simpa [Finset.sum_apply] using congrFun hy (e i)⟩⟩

/-- Reindexing ambient coordinates along a bijection `e : n ≃ n'` preserves `Matrix.IsTeCone`. -/
theorem _root_.Equiv.isTeCone_iff {n n' : Type*} (e : n ≃ n') (C : Set (n → ℝ)) :
    Matrix.IsTeCone ((fun x : n → ℝ ↦ x ∘ e.symm) '' C) ↔ Matrix.IsTeCone C :=
  ⟨fun h ↦ image_comp_symm_symm e C ▸ isTeCone_image_comp_symm e.symm h, isTeCone_image_comp_symm e⟩

private lemma finsetCone_map_equiv {n n' : Type*} (e : n ≃ n') (σ : Finset (n → ℤ)) :
    finsetCone (σ.map (coordVecEmb e)) = (fun x : n → ℝ ↦ x ∘ e.symm) '' finsetCone σ := by
  ext y; rw [mem_image_comp_symm_iff e, mem_finsetCone_iff, mem_finsetCone_iff]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨fun v ↦ c (v ∘ e.symm),
      fun v hv ↦ hc _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩),
      by rw [h, Finset.sum_map]; ext i; simp [Finset.sum_apply]⟩,
    fun ⟨c, hc, hy⟩ ↦ ⟨fun w ↦ c (w ∘ e), fun w hw ↦ by
      rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩; simpa [comp_symm_comp] using hc v hv, by
      rw [Finset.sum_map]; ext j; have hj := congrFun hy (e.symm j)
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Equiv.apply_symm_apply] at hj ⊢
      rw [hj]; exact Finset.sum_congr rfl fun v _ ↦ by simp [comp_symm_comp]⟩⟩

private lemma mem_saturatedSublattice_image_iff {n n' : Type*} (e : n ≃ n')
    {C : Set (n → ℝ)} {w : n' → ℤ} :
    w ∈ saturatedSublattice ((fun x : n → ℝ ↦ x ∘ e.symm) '' C) ↔
      w ∘ e ∈ saturatedSublattice C := by
  let L := coordLinearEquiv ℝ e
  change (fun j ↦ (w j : ℝ)) ∈ Submodule.span ℝ (L.toLinearMap '' C) ↔ _
  rw [← Submodule.map_span L.toLinearMap C, mem_saturatedSublattice_iff]
  exact ⟨fun ⟨x, hx, hLx⟩ ↦ (show (fun i ↦ ((w ∘ e) i : ℝ)) = x from
      (congrArg L.symm hLx).symm.trans (L.symm_apply_apply x)) ▸ hx,
    fun hw ↦ ⟨fun i ↦ ((w ∘ e) i : ℝ), hw, by ext j; simp [L, coordLinearEquiv]⟩⟩

private lemma mem_hilbertBasis_image_iff {n n' : Type*} (e : n ≃ n') {C : Set (n → ℝ)}
    {w : n' → ℤ} :
    w ∈ hilbertBasis ((fun x : n → ℝ ↦ x ∘ e.symm) '' C) ↔ w ∘ e ∈ hilbertBasis C := by
  rw [mem_hilbertBasis_iff, mem_hilbertBasis_iff, mem_image_comp_symm_iff e]
  refine and_congr ⟨fun h h0 ↦ h (by ext j; simpa using congrFun h0 (e.symm j)),
      fun h h0 ↦ h (by ext i; simp [h0])⟩
    (and_congr Iff.rfl ⟨fun hall u v hu hv huv ↦ ?_, fun hall u' v' hu' hv' huv' ↦ ?_⟩)
  · rcases hall (u ∘ e.symm) (v ∘ e.symm) ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩
      (by ext j; simpa using congrFun huv (e.symm j)) with h | h <;>
      [left; right] <;> (ext i; simpa using congrFun h (e i))
  · rw [mem_image_comp_symm_iff e] at hu' hv'
    rcases hall (u' ∘ e) (v' ∘ e) hu' hv' (by ext i; simpa using congrFun huv' (e i)) with h | h <;>
      [left; right] <;> (ext j; simpa using congrFun h (e.symm j))

private lemma hasRegularUnimodularHilbertTriangulation_image {n n' : Type*} (e : n ≃ n')
    {C : Set (n → ℝ)} (hT : HasRegularUnimodularHilbertTriangulation C) :
    HasRegularUnimodularHilbertTriangulation ((fun x : n → ℝ ↦ x ∘ e.symm) '' C) := by
  classical
  rcases hT with ⟨T, hHilb, hSimp, hCover, hInter, ω, hω⟩
  let mapS : Finset (n → ℤ) → Finset (n' → ℤ) := fun σ ↦ σ.map (coordVecEmb e)
  let L := coordLinearEquiv ℝ e; let LZ := coordLinearEquiv ℤ e
  refine ⟨T.image mapS, fun τ hτ w hw ↦ ?_, fun τ hτ ↦ ?_, ?_, fun τ₁ h₁ τ₂ h₂ ↦ ?_,
    fun w ↦ ω (w ∘ e), fun τ hτ ↦ ?_⟩
  · rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩; rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    rw [mem_hilbertBasis_image_iff e]; simpa [comp_symm_comp] using hHilb σ hσ hv
  · rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩; rcases hSimp σ hσ with ⟨hli, hspan⟩
    let eσ : σ ≃ mapS σ :=
      { toFun := fun v ↦ ⟨coordVecEmb e v.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
        invFun := fun w ↦ ⟨w.1 ∘ e, by
          rcases Finset.mem_map.mp w.2 with ⟨v, hv, hvw⟩
          exact (hvw ▸ comp_symm_comp e v : w.1 ∘ e = v) ▸ hv⟩
        left_inv := fun v ↦ Subtype.ext (comp_symm_comp e v.1)
        right_inv := fun w ↦ Subtype.ext (by ext j; simp) }
    refine ⟨(linearIndependent_equiv eσ).mp (hli.map' L.toLinearMap L.ker), ?_⟩
    rw [show ((mapS σ : Finset (n' → ℤ)) : Set (n' → ℤ)) =
        (LZ : (n → ℤ) →ₗ[ℤ] (n' → ℤ)) '' (σ : Set (n → ℤ)) by
        ext w; simp [mapS, LZ, coordLinearEquiv], ← Submodule.map_span LZ.toLinearMap]
    ext w; rw [SetLike.mem_coe, Submodule.mem_map_equiv, mem_saturatedSublattice_image_iff e]
    change w ∘ e ∈ Submodule.span ℤ (σ : Set (n → ℤ)) ↔ w ∘ e ∈ saturatedSublattice C
    rw [← hspan, SetLike.mem_coe]
  · ext y; simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and,
      mapS, finsetCone_map_equiv, mem_image_comp_symm_iff e]
    simpa only [Set.mem_iUnion, exists_prop] using Set.ext_iff.mp hCover (y ∘ e)
  · rcases Finset.mem_image.mp h₁ with ⟨σ₁, hσ₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨σ₂, hσ₂, rfl⟩
    obtain ⟨ρ, hρ_mem, hρ_eq⟩ := hInter σ₁ hσ₁ σ₂ hσ₂
    refine ⟨mapS ρ, fun w ↦ by
      simp only [mapS, Finset.mem_map]
      exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨⟨v, ((hρ_mem v).mp hv).1, hvw⟩, ⟨v, ((hρ_mem v).mp hv).2, hvw⟩⟩,
        fun ⟨⟨v₁, hv₁, h1⟩, ⟨v₂, hv₂, h2⟩⟩ ↦ by
          obtain rfl := (coordVecEmb e).injective (h1.trans h2.symm)
          exact ⟨v₁, (hρ_mem v₁).mpr ⟨hv₁, hv₂⟩, h1⟩⟩, by
      ext y; simp only [mapS, finsetCone_map_equiv, Set.mem_inter_iff, mem_image_comp_symm_iff e]
      exact Set.ext_iff.mp hρ_eq (y ∘ e)⟩
  · rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩; obtain ⟨l, hl_eq, hl_lt⟩ := hω σ hσ
    have hve : ∀ v : n → ℤ, (fun j ↦ ((v (e.symm j) : ℤ) : ℝ)) ∘ e = fun j ↦ (v j : ℝ) :=
      fun _ ↦ by ext i; simp
    refine ⟨l.comp L.symm.toLinearMap, fun w hw ↦ by
        rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
        simpa [L, coordLinearEquiv, comp_symm_comp, hve] using hl_eq v hv,
      fun τ' hτ' w hw hw_not ↦ by
        rcases Finset.mem_image.mp hτ' with ⟨σ', hσ', rfl⟩
        rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
        simpa [L, coordLinearEquiv, comp_symm_comp, hve] using
          hl_lt σ' hσ' v hv fun hmem ↦ hw_not (Finset.mem_map.mpr ⟨v, hmem, rfl⟩)⟩

/-- Reindexing ambient coordinates along `e : n ≃ n'` preserves
`Matrix.HasRegularUnimodularHilbertTriangulation`. -/
theorem _root_.Equiv.hasRegularUnimodularHilbertTriangulation_iff {n n' : Type*} (e : n ≃ n')
    (C : Set (n → ℝ)) :
    Matrix.HasRegularUnimodularHilbertTriangulation ((fun x : n → ℝ ↦ x ∘ e.symm) '' C) ↔
      Matrix.HasRegularUnimodularHilbertTriangulation C :=
  ⟨fun h ↦ image_comp_symm_symm e C ▸ hasRegularUnimodularHilbertTriangulation_image e.symm h,
    hasRegularUnimodularHilbertTriangulation_image e⟩

/-! ### Base cases and sharpness witnesses (under standard Lean axioms) -/

private lemma finset_bezout_natAbs {β : Type*} (s : Finset β) (f : β → ℤ) :
    ∃ g : ℕ, (∀ b ∈ s, (g : ℤ) ∣ f b) ∧ ∃ μ : β → ℤ, (g : ℤ) = ∑ b ∈ s, μ b * f b := by
  classical
  refine Finset.induction_on s ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim, 0, by simp⟩
    fun x₀ s hx₀ ⟨g, hg_dvd, μ, hμ⟩ ↦ ⟨(f x₀).gcd (g : ℤ), fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact Int.gcd_dvd_left (f b) (g : ℤ)
      · exact (Int.gcd_dvd_right (f x₀) (g : ℤ)).trans (hg_dvd b hbs),
    fun b ↦ if b = x₀ then (f x₀).gcdA (g : ℤ) else (f x₀).gcdB (g : ℤ) * μ b, ?_⟩
  rw [Finset.sum_insert hx₀]; simp only [↓reduceIte]
  rw [show ∑ b ∈ s, (if b = x₀ then (f x₀).gcdA (g : ℤ) else (f x₀).gcdB (g : ℤ) * μ b) * f b =
      (f x₀).gcdB (g : ℤ) * ∑ b ∈ s, μ b * f b by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [ne_of_mem_of_not_mem hb hx₀, mul_assoc], ← hμ]
  linarith [Int.gcd_eq_gcd_ab (f x₀) (g : ℤ)]

private lemma intCast_fun_inj {n : Type*} {u v : n → ℤ}
    (h : (fun j ↦ (u j : ℝ)) = fun j ↦ (v j : ℝ)) : u = v := by ext j; exact_mod_cast congrFun h j

/-- Base case 1 (matrix form): every simplicial row cone `A.rowCone` with `k ≤ 1` rows over a
finite index type `n` unconditionally admits a regular unimodular Hilbert triangulation. -/
theorem hasRegularUnimodularHilbertTriangulation_rowCone_of_le_one {n : Type*} [Finite n]
    {k : ℕ} {A : Matrix (Fin k) n ℤ} (hk : k ≤ 1)
    (hli : LinearIndependent ℝ (fun i j ↦ (A i j : ℝ))) :
    HasRegularUnimodularHilbertTriangulation A.rowCone := by
  classical
  cases nonempty_fintype n
  rcases k with _ | _ | k
  · have hcone0 : A.rowCone = {(0 : n → ℝ)} := by ext x; simp [mem_rowCone_iff]
    refine hasRegularUnimodularHilbertTriangulation_singleton ∅ (by simp)
      ⟨linearIndependent_empty_type, ?_⟩ (by ext x; simp [hcone0])
    ext z; simp only [Finset.coe_empty, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot,
      mem_saturatedSublattice_iff, hcone0, Submodule.span_singleton_eq_bot.mpr rfl]
    exact ⟨fun h ↦ by ext j; simp [h], fun h ↦ intCast_fun_inj (by ext j; simpa using congrFun h j)⟩
  · set a : n → ℤ := A 0
    have ha_ne : a ≠ 0 := fun h0 ↦ hli.ne_zero 0 (by ext j; simp [a, h0])
    obtain ⟨g, hg_dvd, μ, hμ⟩ := finset_bezout_natAbs Finset.univ a
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ ha_ne (by
      subst hg0; ext j; exact zero_dvd_iff.mp (hg_dvd j (Finset.mem_univ j)))
    let v : n → ℤ := fun j ↦ a j / (g : ℤ)
    have ha_j : ∀ j, a j = (g : ℤ) * v j := fun j ↦ by
      simpa [v, mul_comm] using (Int.ediv_mul_cancel (hg_dvd j (Finset.mem_univ j))).symm
    have hdot : ∑ j : n, μ j * v j = 1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') (by
      rw [Finset.mul_sum, mul_one]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hμ.symm
      rw [ha_j j]; ring)
    have hv_ne : (fun j ↦ (v j : ℝ)) ≠ 0 := fun hv0 ↦ ha_ne (by
      ext j; rw [ha_j j, Int.cast_eq_zero.mp (congrFun hv0 j), mul_zero]; rfl)
    have hcone_eq : finsetCone {v} = A.rowCone := by
      ext x; rw [mem_finsetCone_iff, mem_rowCone_iff]
      have haR : (fun j ↦ (a j : ℝ)) = (g : ℝ) • fun j ↦ (v j : ℝ) := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul]; exact_mod_cast ha_j j
      have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
      refine ⟨fun ⟨c, hc, hx⟩ ↦ ⟨fun _ ↦ c v / g, fun _ ↦ div_nonneg (hc v (by simp)) hgR.le, by
          rw [hx, Finset.sum_singleton, Fin.sum_univ_one]
          change _ = (c v / g) • (fun j ↦ (a j : ℝ))
          rw [haR, ← mul_smul, div_mul_cancel₀ _ hgR.ne']⟩,
        fun ⟨c, hc, hx⟩ ↦ ⟨fun _ ↦ c 0 * g, fun _ _ ↦ mul_nonneg (hc 0) hgR.le, by
          rw [hx, Finset.sum_singleton, Fin.sum_univ_one]
          change c 0 • (fun j ↦ (a j : ℝ)) = _; rw [haR, mul_smul]⟩⟩
    have hv_cone : (fun j ↦ (v j : ℝ)) ∈ A.rowCone :=
      hcone_eq ▸ ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp⟩
    have hmu_dot : ∀ (z : n → ℤ) (c : ℝ), (fun j ↦ (z j : ℝ)) = c • (fun j ↦ (v j : ℝ)) →
        c = ((∑ j : n, μ j * z j : ℤ) : ℝ) := fun z c hcz ↦ by
      have hsumR : (∑ j : n, (μ j : ℝ) * (z j : ℝ)) = c * ∑ j : n, (μ j : ℝ) * (v j : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := congrFun hcz j; simp only [Pi.smul_apply, smul_eq_mul] at hj; rw [hj]; ring
      rw [show (∑ j : n, (μ j : ℝ) * (v j : ℝ)) = 1 by exact_mod_cast hdot, mul_one] at hsumR
      simpa using hsumR.symm
    have hv_mem : ∀ z ∈ saturatedSublattice A.rowCone, z = (∑ j : n, μ j * z j) • v := fun z hz ↦ by
      rw [mem_saturatedSublattice_iff, ← hcone_eq] at hz
      have hle : Submodule.span ℝ (finsetCone {v}) ≤ Submodule.span ℝ {(fun j ↦ (v j : ℝ))} :=
        Submodule.span_le.mpr fun _ ⟨_, _, hx⟩ ↦ by
          rw [hx, Finset.sum_singleton]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      obtain ⟨c, hcz⟩ := Submodule.mem_span_singleton.mp (hle hz)
      have hc := hmu_dot z c hcz.symm; apply intCast_fun_inj; ext j
      have hj := congrFun hcz.symm j; simp only [Pi.smul_apply, smul_eq_mul, hc] at hj
      exact_mod_cast hj
    have hv_hilb : v ∈ hilbertBasis A.rowCone := by
      refine ⟨fun h0 ↦ hv_ne (by ext j; simp [h0]), hv_cone, fun u w hu hw huw ↦ ?_⟩
      have hnn : ∀ z : n → ℤ, (fun j ↦ (z j : ℝ)) ∈ A.rowCone → 0 ≤ ∑ j : n, μ j * z j := by
        intro z hz; rw [← hcone_eq, mem_finsetCone_iff] at hz; rcases hz with ⟨c, hc, hcz⟩
        rw [Finset.sum_singleton] at hcz
        exact_mod_cast (hmu_dot z (c v) hcz ▸ hc v (Finset.mem_singleton_self v) :
          (0 : ℝ) ≤ ((∑ j : n, μ j * z j : ℤ) : ℝ))
      have hmu := hnn u hu; have hmw := hnn w hw
      have hsum1 : (∑ j : n, μ j * u j) + (∑ j : n, μ j * w j) = 1 := by
        rw [← Finset.sum_add_distrib, ← hdot]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [congrFun huw j]; simp; ring
      rcases (by omega : (∑ j : n, μ j * u j) = 0 ∨ (∑ j : n, μ j * w j) = 0) with h0 | h0
      · exact Or.inl (by rw [hv_mem u (Submodule.subset_span hu), h0, zero_smul])
      · exact Or.inr (by rw [hv_mem w (Submodule.subset_span hw), h0, zero_smul])
    have hv_li : LinearIndependent ℝ (fun x : ({v} : Finset (n → ℤ)) ↦ fun j ↦ (x.1 j : ℝ)) :=
      Fintype.linearIndependent_iff.mpr fun c hc x ↦
        (Subtype.ext (Finset.mem_singleton.mp x.2) : x = default) ▸ (by simpa [hv_ne] using hc)
    refine hasRegularUnimodularHilbertTriangulation_singleton {v} (by simp [hv_hilb])
      ⟨hv_li, ?_⟩ hcone_eq
    ext z; simp only [SetLike.mem_coe, Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨fun ⟨m, hm⟩ ↦ by
        rw [mem_saturatedSublattice_iff, ← hm, show (fun j ↦ ((m • v) j : ℝ)) =
          (m : ℝ) • fun j ↦ (v j : ℝ) by ext j; simp]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hv_cone),
      fun hz ↦ ⟨∑ j : n, μ j * z j, (hv_mem z hz).symm⟩⟩
  · omega

/-- Base case 1 (cone form): every te-cone `C ⊆ (n → ℝ)` with `finrank ≤ 1` unconditionally admits
a regular unimodular Hilbert triangulation. -/
theorem hasRegularUnimodularHilbertTriangulation_of_rank_le_one {n : Type*} [Finite n]
    {C : Set (n → ℝ)} (hC : IsTeCone C) (hrank : Module.finrank ℝ (Submodule.span ℝ C) ≤ 1) :
    HasRegularUnimodularHilbertTriangulation C := by
  rcases hC with ⟨k, A, _, hli, rfl⟩
  have hspan : Submodule.span ℝ A.rowCone =
      Submodule.span ℝ (Set.range fun i : Fin k ↦ fun j ↦ (A i j : ℝ)) :=
    le_antisymm (Submodule.span_le.mpr fun _ ⟨_, _, hx⟩ ↦ hx ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span (row_mem_rowCone A i))
  exact hasRegularUnimodularHilbertTriangulation_rowCone_of_le_one
    ((by rw [hspan, finrank_span_eq_card hli, Fintype.card_fin] :
      Module.finrank ℝ (Submodule.span ℝ A.rowCone) = k) ▸ hrank) hli

/-- Base case 2 (te-cone witness): the standard nonnegative orthant in `Fin m → ℝ` is a te-cone. -/
theorem isTeCone_nonnegOrthant (m : ℕ) : IsTeCone (1 : Matrix (Fin m) (Fin m) ℤ).rowCone := by
  refine ⟨m, 1, one_isTotallyUnimodular.isTotallyEquimodular, ?_, rfl⟩
  rw [show (fun i j : Fin m ↦ ((1 : Matrix (Fin m) (Fin m) ℤ) i j : ℝ)) = ⇑(Pi.basisFun ℝ (Fin m))
    by ext i j; rw [Pi.basisFun_apply]; by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]]
  exact (Pi.basisFun ℝ (Fin m)).linearIndependent

/-- Base case 2 (triangulation): the standard nonnegative orthant in `Fin m → ℝ` unconditionally
admits a regular unimodular Hilbert triangulation. -/
theorem hasRegularUnimodularHilbertTriangulation_nonnegOrthant (m : ℕ) :
    HasRegularUnimodularHilbertTriangulation (1 : Matrix (Fin m) (Fin m) ℤ).rowCone := by
  classical
  let eZ : Fin m → (Fin m → ℤ) := fun i ↦ Pi.single i (1 : ℤ)
  have heZ_inj : Function.Injective eZ := fun i j h ↦
    by_contra fun hne ↦ by simpa [eZ, hne] using congrFun h i
  let σ₀ : Finset (Fin m → ℤ) := Finset.univ.image eZ
  have hsum_eZ : ∀ (c : Fin m → ℝ), ∑ i : Fin m, c i • (fun j ↦ (eZ i j : ℝ)) = c := fun c ↦ by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun i _ hij ↦ by simp [eZ, Ne.symm hij]) (by simp)]; simp [eZ]
  have h1_eZ : ∀ (c : Fin m → ℝ),
      ∑ i : Fin m, c i • (fun j ↦ ((1 : Matrix (Fin m) (Fin m) ℤ) i j : ℝ)) = c := fun c ↦ by
    convert hsum_eZ c using 3 with i; ext j
    by_cases h : i = j <;> simp [Matrix.one_apply, eZ, h, Ne.symm]
  have hcone_nn : ∀ x : Fin m → ℝ, x ∈ (1 : Matrix (Fin m) (Fin m) ℤ).rowCone ↔ ∀ i, 0 ≤ x i :=
    fun x ↦ by
      simp only [mem_rowCone_iff, h1_eZ]; exact ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine hasRegularUnimodularHilbertTriangulation_singleton σ₀ (fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      refine ⟨fun h0 ↦ by simpa [eZ] using congrFun h0 i,
        (hcone_nn _).mpr fun j ↦ by by_cases h : j = i <;> simp [eZ, h], fun u w hu hw huw ↦ ?_⟩
      have huZ : ∀ j, 0 ≤ u j := fun j ↦ by exact_mod_cast (hcone_nn _).mp hu j
      have hwZ : ∀ j, 0 ≤ w j := fun j ↦ by exact_mod_cast (hcone_nn _).mp hw j
      have hc : ∀ j, j ≠ i → u j = 0 ∧ w j = 0 := fun j hji ↦ by
        have : u j + w j = 0 := by simpa [eZ, hji] using (congrFun huw j).symm
        have := huZ j; have := hwZ j; omega
      have : u i + w i = 1 := by simpa [eZ] using (congrFun huw i).symm
      have := huZ i; have := hwZ i
      rcases (by omega : u i = 0 ∨ w i = 0) with h0 | h0
      · exact Or.inl (by ext j; by_cases h : j = i <;> [exact h ▸ h0; exact (hc j h).1])
      · exact Or.inr (by ext j; by_cases h : j = i <;> [exact h ▸ h0; exact (hc j h).2]))
    ⟨?_, ?_⟩ ?_
  · let eqv : Fin m ≃ σ₀ := Equiv.ofBijective
      (fun i ↦ ⟨eZ i, Finset.mem_image_of_mem eZ (Finset.mem_univ i)⟩)
      ⟨fun _ _ h ↦ heZ_inj (congrArg Subtype.val h),
        fun ⟨_, hv⟩ ↦ by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
    refine (linearIndependent_equiv eqv).mp ?_
    rw [show ((fun v : σ₀ ↦ fun j ↦ (v.1 j : ℝ)) ∘ eqv) = ⇑(Pi.basisFun ℝ (Fin m)) by
      ext i j; rw [Pi.basisFun_apply]; change ((eZ i j : ℤ) : ℝ) = _
      by_cases h : j = i <;> simp [eZ, h]]
    exact (Pi.basisFun ℝ (Fin m)).linearIndependent
  · ext z; simp only [SetLike.mem_coe, mem_saturatedSublattice_iff]
    refine ⟨fun _ ↦ by
        rw [show Submodule.span ℝ (1 : Matrix (Fin m) (Fin m) ℤ).rowCone = ⊤ from
          eq_top_iff.mpr fun x _ ↦ pi_eq_sum_univ' x ▸ Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ (x i) (Submodule.subset_span ((hcone_nn _).mpr fun j ↦ by
              by_cases h : j = i <;> simp [h]))]; trivial,
      fun _ ↦ by
        rw [show z = ∑ i : Fin m, z i • eZ i by ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
          (fun i _ hij ↦ by simp [eZ, Ne.symm hij]) (by simp)]; simp [eZ]]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z i)
          (Submodule.subset_span (Finset.mem_image_of_mem eZ (Finset.mem_univ i)))⟩
  · ext x; rw [mem_finsetCone_iff, hcone_nn]
    refine ⟨fun ⟨c, hc, hx⟩ j ↦ by
        rw [hx, Finset.sum_image (fun _ _ _ _ h ↦ heZ_inj h), hsum_eZ (fun i ↦ c (eZ i))]
        exact hc (eZ j) (Finset.mem_image_of_mem eZ (Finset.mem_univ j)),
      fun hx ↦ ⟨Function.extend eZ x 0, fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; rw [heZ_inj.extend_apply]; exact hx i, by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ heZ_inj h)]
        simpa [heZ_inj.extend_apply] using (hsum_eZ x).symm⟩⟩

/-- Negative witness: the full space `Set.univ : Set (n → ℝ)` over any nonempty `n` is not a
simplicial te-cone. -/
theorem not_isTeCone_univ {n : Type*} [Nonempty n] :
    ¬ IsTeCone (Set.univ : Set (n → ℝ)) := by
  rintro ⟨k, A, _, hli, hC⟩
  rcases k with _ | k
  · have h1 : (fun _ : n ↦ (1 : ℝ)) ∈ A.rowCone := hC ▸ Set.mem_univ _
    rcases h1 with ⟨_, _, h1_eq⟩
    have := congrFun h1_eq (Classical.arbitrary n); norm_num at this
  · have hneg : (- ∑ i : Fin (k + 1), fun j : n ↦ (A i j : ℝ)) ∈ A.rowCone := hC ▸ Set.mem_univ _
    rcases hneg with ⟨c, hc, hneg_eq⟩
    have hsum0 : ∑ i : Fin (k + 1), (c i + 1) • (fun j : n ↦ (A i j : ℝ)) = 0 := by
      have : ∑ i : Fin (k + 1), (c i + 1) • (fun j : n ↦ (A i j : ℝ)) =
          (∑ i : Fin (k + 1), c i • (fun j : n ↦ (A i j : ℝ))) +
            ∑ i : Fin (k + 1), (fun j : n ↦ (A i j : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [add_smul, one_smul]
      rw [this, ← hneg_eq, neg_add_cancel]
    have h0 := Fintype.linearIndependent_iff.mp hli (fun i ↦ c i + 1) hsum0 0
    linarith [hc 0]

/-- Negative witness: `∅` is not a unimodular lattice simplex for `Set.univ : Set (n → ℝ)` over
any nonempty `n`. -/
theorem not_isUnimodularLatticeSimplex_empty_univ {n : Type*} [Nonempty n] :
    ¬ IsUnimodularLatticeSimplex (Set.univ : Set (n → ℝ)) ∅ := by
  rintro ⟨_, hspan⟩
  have h1 : (fun _ : n ↦ (1 : ℤ)) ∈ saturatedSublattice (Set.univ : Set (n → ℝ)) :=
    Submodule.subset_span (Set.mem_univ _)
  rw [← hspan, Finset.coe_empty, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 (Classical.arbitrary n))

/-- Sharpness: `Set.univ : Set (n → ℝ)` over any nonempty `n` has empty Hilbert basis and admits
no regular unimodular Hilbert triangulation. -/
theorem not_hasRegularUnimodularHilbertTriangulation_univ {n : Type*} [Nonempty n] :
    ¬ HasRegularUnimodularHilbertTriangulation (Set.univ : Set (n → ℝ)) := by
  classical
  rintro ⟨T, hHilb, _, hCover, _, _⟩
  let i₀ : n := Classical.arbitrary n
  let u : n → ℤ := fun j ↦ if j = i₀ then 1 else 0
  have hHilb_empty : hilbertBasis (Set.univ : Set (n → ℝ)) = ∅ := by
    ext z; simp only [mem_hilbertBasis_iff, Set.mem_univ, Set.mem_empty_iff_false, iff_false,
      not_and, not_forall]; intro _ _
    by_cases hneg1 : z i₀ = -1
    · refine ⟨z - u, u, trivial, trivial, by ext j; simp, ?_⟩
      rintro (h | h)
      · have := congrFun h i₀; simp only [Pi.sub_apply, Pi.zero_apply, u, ↓reduceIte] at this; omega
      · have := congrFun h i₀; simp [u] at this
    · refine ⟨z + u, -u, trivial, trivial, by ext j; simp, ?_⟩
      rintro (h | h)
      · have := congrFun h i₀; simp only [Pi.add_apply, Pi.zero_apply, u, ↓reduceIte] at this; omega
      · have := congrFun h i₀; simp [u] at this
  have h1_mem : (fun _ : n ↦ (1 : ℝ)) ∈ ⋃ σ ∈ T, finsetCone σ := hCover.symm ▸ trivial
  simp only [Set.mem_iUnion, exists_prop] at h1_mem
  rcases h1_mem with ⟨σ, hσ, _, _, h1_eq⟩
  have hσ_empty : σ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have := hHilb σ hσ hv; rwa [hHilb_empty] at this
  rw [hσ_empty, Finset.sum_empty] at h1_eq; have := congrFun h1_eq i₀; norm_num at this

/-- Negative witness: no finite family `T` is a regular unimodular Hilbert triangulation of
`Set.univ : Set (n → ℝ)` for nonempty `n`. -/
theorem not_isRegularUnimodularHilbertTriangulation_univ {n : Type*} [Nonempty n]
    (T : Finset (Finset (n → ℤ))) :
    ¬ IsRegularUnimodularHilbertTriangulation (Set.univ : Set (n → ℝ)) T :=
  fun hT ↦ not_hasRegularUnimodularHilbertTriangulation_univ ⟨T, hT⟩

/-- Sharpness: `Set.univ : Set (Fin 1 → ℝ)` has empty Hilbert basis and no regular triangulation. -/
theorem not_hasRegularUnimodularHilbertTriangulation_univ_fin_one :
    ¬ HasRegularUnimodularHilbertTriangulation (Set.univ : Set (Fin 1 → ℝ)) :=
  not_hasRegularUnimodularHilbertTriangulation_univ

/-! ### Chervet–Grappe–Vallée triangulation theorem and consequences -/

private lemma linearIndependent_int_rows_of_det_ne_zero {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ}
    (hdet : A.det ≠ 0) : LinearIndependent ℝ (fun i j ↦ (A i j : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hAR : (A.map (Int.cast : ℤ → ℝ)) * (A.adjugate.map (Int.cast : ℤ → ℝ)) =
      (A.det : ℝ) • 1 := by
    ext i j
    have h := congrFun (congrFun (mul_adjugate A) i) j
    simp only [Matrix.mul_apply, map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    exact_mod_cast h
  have hcA : c ᵥ* (A.map (Int.cast : ℤ → ℝ)) = 0 := by
    ext j
    have hj := congrFun hc j
    simpa [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hdet_c : (A.det : ℝ) • c = 0 := by
    calc (A.det : ℝ) • c = c ᵥ* ((A.det : ℝ) • 1) := by rw [vecMul_smul, vecMul_one]
      _ = (c ᵥ* (A.map (Int.cast : ℤ → ℝ))) ᵥ* (A.adjugate.map (Int.cast : ℤ → ℝ)) := by
          rw [← hAR, vecMul_vecMul]
      _ = 0 := by rw [hcA, zero_vecMul]
  have hdetR : (A.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  intro i
  exact (smul_eq_zero.mp (congrFun hdet_c i)).resolve_left hdetR

private lemma hasRegularUnimodularHilbertTriangulation_square_te
    (hbound : HasThickTeInterlaceRowBound.{0, 0} 6) :
    ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℤ),
      A.IsTotallyEquimodular → A.det ≠ 0 →
      HasRegularUnimodularHilbertTriangulation A.rowCone := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A hA hdet
    by_cases hk1 : k ≤ 1
    · exact hasRegularUnimodularHilbertTriangulation_rowCone_of_le_one hk1
        (linearIndependent_int_rows_of_det_ne_zero hdet)
    · have hk2 : 2 ≤ k := by omega
      rcases exists_block_decomp_or_connected (by omega : 1 ≤ k) hdet with
        hconn | ⟨k₁, k₂, hk1pos, hk2pos, hk_sum, er, ec, A₁, A₂, hblk, hdet₁, hdet₂⟩
      · obtain ⟨d, A', hd, hA_eq, hA'TE, hA'det, hA'conn, hA'01⟩ :=
          exists_scale_pmZeroOne_of_connected (by omega : 1 ≤ k) hA hdet hconn
        rw [hA_eq, rowCone_smul_pos hd]
        by_cases hno2 : ∀ f g : Fin 2 → Fin k, (A'.submatrix f g).det.natAbs ≤ 1
        · rcases minimally_nonTU_isolation hA'TE hA'det hA'01 hA'conn hno2 with
            h1 | ⟨h2, hadj, hcol⟩
          · exact hasRegularUnimodularHilbertTriangulation_of_det_natAbs_eq_one h1
          · exact hasRegularUnimodularHilbertTriangulation_of_det_natAbs_eq_two hk2 h2 hadj hcol
        · push Not at hno2
          obtain ⟨f, g, hgt1⟩ := hno2
          have hle2 : (A'.submatrix f g).det.natAbs ≤ 2 := by
            rw [det_fin_two]
            have h00 := hA'01 (f 0) (g 0)
            have h01 := hA'01 (f 0) (g 1)
            have h10 := hA'01 (f 1) (g 0)
            have h11 := hA'01 (f 1) (g 1)
            have hmul1 : (A' (f 0) (g 0) * A' (f 1) (g 1)).natAbs ≤ 1 := by
              rw [Int.natAbs_mul]; exact Nat.mul_le_mul h00 h11
            have hmul2 : (A' (f 0) (g 1) * A' (f 1) (g 0)).natAbs ≤ 1 := by
              rw [Int.natAbs_mul]; exact Nat.mul_le_mul h01 h10
            simp only [submatrix_apply]
            omega
          have hpm : A'.IsPMOneMatrix :=
            isPMOneMatrix_of_det_two_minor hA'TE hA'det hA'01 hA'conn
              (by omega : (A'.submatrix f g).det.natAbs = 2)
          by_cases hthin : ∀ r, 1 ≤ r → ∀ p q : Fin r → Fin k,
              (A'.submatrix p q).det ≠ 0 → (A'.submatrix p q).det.natAbs = 2 ^ (r - 1)
          · obtain ⟨M, hAM, hMA⟩ := exists_thin_pmOne_inv hk2 hA'det hthin
            exact hasRegularUnimodularHilbertTriangulation_of_thin_pmOne hk2 hpm hAM hMA
          · obtain ⟨r, p, q, hr1, hH⟩ :=
              exists_fullThickTeInterlace_submatrix_of_not_thin hpm hthin
            have hr6 : r ≤ 6 :=
              (hasThickTeInterlaceRowBound_iff_forall_fin.{0, 0} 6).mp hbound r _ hH
            have hclass := isSignedPermEquiv_thickInterlaceFour_or_Six hr1 hr6 hH
            have hsp := isSignedPermEquiv_H4_or_H6_of_submatrix hA'TE hA'det hpm hclass
            exact hasRegularUnimodularHilbertTriangulation_of_signedPerm_H4_or_H6 hsp
      · have hA₁TE : A₁.IsTotallyEquimodular := by
          have hsub : A₁ = (A.submatrix er ec).submatrix Sum.inl Sum.inl := by
            rw [hblk]; ext i j; rfl
          rw [hsub]
          exact (hA.submatrix er ec).submatrix Sum.inl Sum.inl
        have hA₂TE : A₂.IsTotallyEquimodular := by
          have hsub : A₂ = (A.submatrix er ec).submatrix Sum.inr Sum.inr := by
            rw [hblk]; ext i j; rfl
          rw [hsub]
          exact (hA.submatrix er ec).submatrix Sum.inr Sum.inr
        have hT₁ := ih k₁ (by omega) A₁ hA₁TE hdet₁
        have hT₂ := ih k₂ (by omega) A₂ hA₂TE hdet₂
        have hTblk : HasRegularUnimodularHilbertTriangulation (A.submatrix er ec).rowCone :=
          hblk ▸ hasRegularUnimodularHilbertTriangulation_fromBlocks hdet₁ hdet₂ hT₁ hT₂
        have hcone_img : (fun x : Fin k₁ ⊕ Fin k₂ → ℝ ↦ x ∘ ec.symm) ''
            (A.submatrix er ec).rowCone = A.rowCone := by
          ext x
          rw [mem_image_comp_symm_iff ec, mem_rowCone_iff, mem_rowCone_iff]
          constructor
          · rintro ⟨c, hc, hx⟩
            refine ⟨c ∘ er.symm, fun i ↦ hc (er.symm i), ?_⟩
            ext j
            have hj := congrFun hx (ec.symm j)
            simp only [Function.comp_apply, Equiv.apply_symm_apply, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, submatrix_apply] at hj ⊢
            rw [hj]
            exact Fintype.sum_equiv er (fun a ↦ c a * (A (er a) j : ℝ))
              (fun i ↦ c (er.symm i) * (A i j : ℝ)) (fun a ↦ by simp)
          · rintro ⟨c, hc, hx⟩
            refine ⟨c ∘ er, fun a ↦ hc (er a), ?_⟩
            ext b
            have hb := congrFun hx (ec b)
            simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              submatrix_apply] at hb ⊢
            rw [hb]
            exact (Fintype.sum_equiv er (fun a ↦ c (er a) * (A (er a) (ec b) : ℝ))
              (fun i ↦ c i * (A i (ec b) : ℝ)) (fun _ ↦ rfl)).symm
        rw [← hcone_img]
        exact (Equiv.hasRegularUnimodularHilbertTriangulation_iff ec
          (A.submatrix er ec).rowCone).mpr hTblk

/-- **Chervet–Grappe–Vallée Triangulation Theorem** (Chervet–Grappe–Vallée, *Math. Program.*,
2026): if every rectangular thick te-interlace over finite index types has at most `6` rows, then
every te-cone `C ⊆ (n → ℝ)` over a finite index type `n` admits a regular unimodular Hilbert
triangulation. -/
theorem chervetGrappeVallee_hasRegularUnimodularHilbertTriangulation
    {n : Type*} [Finite n] {C : Set (n → ℝ)}
    (hbound : HasThickTeInterlaceRowBound.{0, 0} 6) (hC : IsTeCone C) :
    HasRegularUnimodularHilbertTriangulation C := by
  rcases hC with ⟨k, A, hA, hli, rfl⟩
  obtain ⟨J, U, hBdet, hBU, hUJ⟩ := exists_square_factor_of_te hA hli
  exact hasRegularUnimodularHilbertTriangulation_of_factor hBdet hBU hUJ
    (hasRegularUnimodularHilbertTriangulation_square_te hbound k (A.submatrix id J)
      (hA.submatrix id J) hBdet)

/-- Triangulation of te-cones from `HasThickTeInterlaceRowBound.{u, v} 6`. -/
theorem IsTeCone.hasRegularUnimodularHilbertTriangulation_of_rowBound
    {n : Type*} [Finite n] {C : Set (n → ℝ)} (hC : IsTeCone C)
    (hbound : HasThickTeInterlaceRowBound.{u, v} 6) :
    HasRegularUnimodularHilbertTriangulation C :=
  chervetGrappeVallee_hasRegularUnimodularHilbertTriangulation
    ((hasThickTeInterlaceRowBound_iff_forall_fin.{0, 0} 6).mpr
      ((hasThickTeInterlaceRowBound_iff_forall_fin.{u, v} 6).mp hbound)) hC

/-- Triangulation of te-cones from the `Fin`-indexed full thick te-interlace order bound `6`. -/
theorem IsTeCone.hasRegularUnimodularHilbertTriangulation_of_fullOrderBound
    {n : Type*} [Finite n] {C : Set (n → ℝ)} (hC : IsTeCone C)
    (hbound : ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℤ), H.IsFullThickTeInterlace → d ≤ 6) :
    HasRegularUnimodularHilbertTriangulation C :=
  chervetGrappeVallee_hasRegularUnimodularHilbertTriangulation
    ((hasThickTeInterlaceRowBound_iff_forall_fin.{0, 0} 6).mpr hbound) hC

private lemma isTeCone_rowCone_of_fintype {m n : Type*} [Fintype m] {A : Matrix m n ℤ}
    (hA : A.IsTotallyEquimodular) (hli : LinearIndependent ℝ (fun i j ↦ (A i j : ℝ))) :
    IsTeCone A.rowCone := by
  let em := (Fintype.equivFin m).symm
  refine ⟨Fintype.card m, A.submatrix em id, hA.submatrix em id, hli.comp em em.injective, ?_⟩
  ext x; rw [mem_rowCone_iff, mem_rowCone_iff]
  exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨c ∘ em, fun i ↦ hc (em i), hx.trans (Fintype.sum_equiv em
      (fun i ↦ c (em i) • fun j ↦ (A (em i) j : ℝ)) _ (fun _ ↦ rfl)).symm⟩,
    fun ⟨c, hc, hx⟩ ↦ ⟨c ∘ em.symm, fun k ↦ hc (em.symm k), hx.trans (Fintype.sum_equiv em
      _ (fun k ↦ c (em.symm k) • fun j ↦ (A k j : ℝ)) (fun _ ↦ by simp))⟩⟩

/-- Triangulation of finite-indexed totally equimodular row cones from the order bound `6`. -/
theorem rowCone_hasRegularUnimodularHilbertTriangulation_of_fullOrderBound
    {m n : Type*} [Fintype m] [Finite n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyEquimodular) (hli : LinearIndependent ℝ (fun i j ↦ (A i j : ℝ)))
    (hbound : ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℤ), H.IsFullThickTeInterlace → d ≤ 6) :
    HasRegularUnimodularHilbertTriangulation A.rowCone :=
  (isTeCone_rowCone_of_fintype hA hli).hasRegularUnimodularHilbertTriangulation_of_fullOrderBound
    hbound

/-- Triangulation of te-cones from signed-permutation classification into `H_4` or `H_6`. -/
theorem IsTeCone.hasRegularUnimodularHilbertTriangulation_of_signedPerm
    {n : Type*} [Finite n] {C : Set (n → ℝ)} (hC : IsTeCone C)
    (hclass : ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℤ), H.IsFullThickTeInterlace →
      H.IsSignedPermEquiv thickInterlaceFour ∨ H.IsSignedPermEquiv thickInterlaceSix) :
    HasRegularUnimodularHilbertTriangulation C :=
  hC.hasRegularUnimodularHilbertTriangulation_of_fullOrderBound
    ((hasFullThickTeInterlaceOrderBound_iff_forall_fin.{0} 6).mp
      (hasFullThickTeInterlaceOrderBound_six_of_forall_isSignedPermEquiv hclass))

/-- Triangulation of totally equimodular row cones from signed-permutation classification. -/
theorem rowCone_hasRegularUnimodularHilbertTriangulation_of_signedPerm
    {m n : Type*} [Fintype m] [Finite n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyEquimodular) (hli : LinearIndependent ℝ (fun i j ↦ (A i j : ℝ)))
    (hclass : ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℤ), H.IsFullThickTeInterlace →
      H.IsSignedPermEquiv thickInterlaceFour ∨ H.IsSignedPermEquiv thickInterlaceSix) :
    HasRegularUnimodularHilbertTriangulation A.rowCone :=
  (isTeCone_rowCone_of_fintype hA hli).hasRegularUnimodularHilbertTriangulation_of_signedPerm hclass

/-- Triangulation of te-cones from complement-core classification into `C_3` or `C_5`. -/
theorem IsTeCone.hasRegularUnimodularHilbertTriangulation_of_complementCore
    {n : Type*} [Finite n] {C : Set (n → ℝ)} (hC : IsTeCone C)
    (hcore : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℤ), B.IsComplementMinimallyNonTU →
      B.IsComplementPermEquiv oddCycleCoreThree ∨ B.IsComplementPermEquiv oddCycleCoreFive) :
    HasRegularUnimodularHilbertTriangulation C :=
  hC.hasRegularUnimodularHilbertTriangulation_of_fullOrderBound
    ((hasFullThickTeInterlaceOrderBound_iff_forall_fin.{0} 6).mp
      (hasFullThickTeInterlaceOrderBound_six_of_forall_isComplementPermEquiv hcore))

/-- Triangulation of totally equimodular row cones from complement-core classification. -/
theorem rowCone_hasRegularUnimodularHilbertTriangulation_of_complementCore
    {m n : Type*} [Fintype m] [Finite n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyEquimodular) (hli : LinearIndependent ℝ (fun i j ↦ (A i j : ℝ)))
    (hcore : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℤ), B.IsComplementMinimallyNonTU →
      B.IsComplementPermEquiv oddCycleCoreThree ∨ B.IsComplementPermEquiv oddCycleCoreFive) :
    HasRegularUnimodularHilbertTriangulation A.rowCone :=
  (isTeCone_rowCone_of_fintype hA hli).hasRegularUnimodularHilbertTriangulation_of_complementCore
    hcore

end Matrix
