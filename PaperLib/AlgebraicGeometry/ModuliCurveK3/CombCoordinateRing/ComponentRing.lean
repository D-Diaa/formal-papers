module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.RationalCombGeometry.Alignment
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.RationalCombGeometry.CombQuadrics
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.RationalCombGeometry.NodeTransversality
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Component Coordinate Rings of Rational Combs

Given an aligned nodal rational comb `C : RationalComb k r s` in `ℙʳ_k`, this module defines the
homogeneous coordinate polynomials `compPoly C α j`, the chart denominators `compF C α` (`X₀`) and
`compG C α` (`Xᵣ`), the projective node scaling factors `nodeRatio C i m`, the two-chart affine
coordinate rings `compChart0 C α` and `compChart1 C α` inside `RatFunc k`, their point evaluation
homomorphisms `evalCompChart0` and `evalCompChart1`, and the two-chart characterization of global
sections `mem_compSections_iff` on each rational component.

## Main declarations

* `AlgebraicGeometry.compPoly`, `AlgebraicGeometry.compF`, `AlgebraicGeometry.compG`: homogeneous
  coordinate polynomials on component `α` of a rational comb.
* `AlgebraicGeometry.isCoprime_compF_compG`: coprimality of `compF C α` and `compG C α` over an
  algebraically closed field.
* `AlgebraicGeometry.nodeRatio`, `AlgebraicGeometry.nodeRatio_spec`,
  `AlgebraicGeometry.compPoly_tooth_eq_nodeRatio_mul_spine`: projective scaling factor relating
  tooth and spine homogeneous coordinates at each node.
* `AlgebraicGeometry.compChart0`, `AlgebraicGeometry.compChart1`,
  `AlgebraicGeometry.mem_compChart0_iff`, `AlgebraicGeometry.mem_compChart1_iff`: affine
  coordinate algebras `𝒪_{R_α}(U₀)` and `𝒪_{R_α}(U₁)` inside `RatFunc k`.
* `AlgebraicGeometry.eval_div_pow_well_defined`, `AlgebraicGeometry.evalCompChart0`,
  `AlgebraicGeometry.evalCompChart0_eq`, `AlgebraicGeometry.evalCompChart1`,
  `AlgebraicGeometry.evalCompChart1_eq`: finite-point evaluation algebra homomorphisms.
* `AlgebraicGeometry.mem_compSections_iff`: two-chart characterization of `H⁰(R_α, 𝒪_{R_α}(n))`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section ComponentCoordinateRings

variable {k : Type*} [Field k] {r s : ℕ}

private theorem finset_sum_coeff {ι R : Type*} [Semiring R] (t : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ t, f i).coeff n = ∑ i ∈ t, (f i).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha]

/-- The `j`-th homogeneous coordinate polynomial of component `α` of `C` on the affine chart
`(1, X)` of `ℙ¹`. -/
noncomputable def compPoly (C : RationalComb k r s) (α : Fin (s + 1)) (j : Fin (r + 1)) : k[X] :=
  ((C.comp α).map Polynomial.C).mulVec (veroneseHom r 1 Polynomial.X) j

/-- The `X₀`-coordinate polynomial on component `α` of `C`. -/
noncomputable def compF (C : RationalComb k r s) (α : Fin (s + 1)) : k[X] :=
  compPoly C α 0

/-- The `Xᵣ`-coordinate polynomial on component `α` of `C`. -/
noncomputable def compG (C : RationalComb k r s) (α : Fin (s + 1)) : k[X] :=
  compPoly C α (Fin.last r)

/-- Unfolding lemma expressing `compF C α` as the `0`-th coordinate polynomial `compPoly C α 0`. -/
theorem compF_def (C : RationalComb k r s) (α : Fin (s + 1)) :
    compF C α = compPoly C α 0 :=
  rfl

/-- Unfolding lemma expressing `compG C α` as the `r`-th coordinate polynomial
`compPoly C α (Fin.last r)`. -/
theorem compG_def (C : RationalComb k r s) (α : Fin (s + 1)) :
    compG C α = compPoly C α (Fin.last r) :=
  rfl

/-- Evaluating `compPoly C α j` at `z : k` recovers the `j`-th homogeneous coordinate of
component `α` at `(1, z) ∈ ℙ¹`. -/
@[simp]
theorem compPoly_eval (C : RationalComb k r s) (α : Fin (s + 1)) (j : Fin (r + 1)) (z : k) :
    (compPoly C α j).eval z = (C.comp α).mulVec (veroneseHom r 1 z) j := by
  simp only [compPoly, Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow,
    one_mul]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by simp

/-- The `n`-th coefficient of `compPoly C α j` is the `(j, n)` entry of `C.comp α` for
`n < r + 1`, and `0` otherwise. -/
theorem compPoly_coeff (C : RationalComb k r s) (α : Fin (s + 1)) (j : Fin (r + 1)) (n : ℕ) :
    (compPoly C α j).coeff n =
      if h : n < r + 1 then C.comp α j ⟨n, h⟩ else 0 := by
  simp only [compPoly, Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow,
    one_mul, finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro l _ hl
      have hne : n ≠ l.val := fun heq ↦ hl (Fin.ext heq.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : n ≠ l.val := fun heq ↦ h (heq ▸ l.isLt)
    simp [hne]

/-- Every component homogeneous coordinate polynomial `compPoly C α j` has degree at most `r`. -/
theorem natDegree_compPoly_le (C : RationalComb k r s) (α : Fin (s + 1)) (j : Fin (r + 1)) :
    (compPoly C α j).natDegree ≤ r := by
  simp only [compPoly, Matrix.mulVec, dotProduct]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  simp only [veroneseHom_apply, one_pow, one_mul, Polynomial.natDegree_X_pow]
  exact Nat.le_of_lt_succ l.isLt

/-- The degree-`r` coefficient of `compPoly C α j` equals the `j`-th homogeneous coordinate of
component `α` at the point `(0, 1) ∈ ℙ¹`. -/
theorem compPoly_coeff_r (C : RationalComb k r s) (α : Fin (s + 1)) (j : Fin (r + 1)) :
    (compPoly C α j).coeff r = ((C.comp α).mulVec (veroneseHom r 0 1)) j := by
  rw [compPoly_coeff]
  simp only [Nat.lt_succ_self, ↓reduceDIte]
  simp only [Matrix.mulVec, dotProduct, veroneseHom_apply, one_pow, mul_one]
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp [Fin.last]
  · intro l _ hl
    have hne : r - l.val ≠ 0 := by
      have := l.isLt
      have hval : l.val ≠ r := fun h ↦ hl (Fin.ext h)
      omega
    simp [zero_pow hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- The degree-`r` coefficient of `compF C α` is nonzero. -/
theorem compF_coeff_r_ne_zero (C : RationalComb k r s) (α : Fin (s + 1)) :
    (compF C α).coeff r ≠ 0 := by
  rw [compF, compPoly_coeff_r]
  exact C.inf_X0_ne_zero α

/-- The degree-`r` coefficient of `compG C α` is nonzero. -/
theorem compG_coeff_r_ne_zero (C : RationalComb k r s) (α : Fin (s + 1)) :
    (compG C α).coeff r ≠ 0 := by
  rw [compG, compPoly_coeff_r]
  exact C.inf_Xr_ne_zero α

/-- The `X₀`-coordinate polynomial `compF C α` has exact degree `r`. -/
@[simp]
theorem natDegree_compF (C : RationalComb k r s) (α : Fin (s + 1)) :
    (compF C α).natDegree = r :=
  le_antisymm (natDegree_compPoly_le C α 0)
    (Polynomial.le_natDegree_of_ne_zero (compF_coeff_r_ne_zero C α))

/-- The `Xᵣ`-coordinate polynomial `compG C α` has exact degree `r`. -/
@[simp]
theorem natDegree_compG (C : RationalComb k r s) (α : Fin (s + 1)) :
    (compG C α).natDegree = r :=
  le_antisymm (natDegree_compPoly_le C α (Fin.last r))
    (Polynomial.le_natDegree_of_ne_zero (compG_coeff_r_ne_zero C α))

/-- The `X₀`-coordinate polynomial `compF C α` is nonzero. -/
theorem compF_ne_zero (C : RationalComb k r s) (α : Fin (s + 1)) : compF C α ≠ 0 :=
  fun h ↦ compF_coeff_r_ne_zero C α (by simp [h])

/-- The `Xᵣ`-coordinate polynomial `compG C α` is nonzero. -/
theorem compG_ne_zero (C : RationalComb k r s) (α : Fin (s + 1)) : compG C α ≠ 0 :=
  fun h ↦ compG_coeff_r_ne_zero C α (by simp [h])

/-- Over an algebraically closed field `k`, the endpoint coordinate polynomials `compF C α` and
`compG C α` are coprime in `k[X]`. -/
theorem isCoprime_compF_compG [IsAlgClosed k] (C : RationalComb k r s) (α : Fin (s + 1)) :
    IsCoprime (compF C α) (compG C α) := by
  classical
  let g := EuclideanDomain.gcd (compF C α) (compG C α)
  have hgF : g ∣ compF C α := EuclideanDomain.gcd_dvd_left _ _
  have hgG : g ∣ compG C α := EuclideanDomain.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := fun h ↦ compF_ne_zero C α (zero_dvd_iff.mp (h ▸ hgF))
  have hdeg : g.degree = 0 := by
    by_contra hne
    have hgt : 0 < g.degree := lt_of_le_of_ne (Polynomial.zero_le_degree_iff.mpr hg0)
      (Ne.symm hne)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (ne_of_gt hgt)
    have hFz : (compF C α).eval z = 0 := by
      rcases hgF with ⟨q, hq⟩
      rw [hq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hz, zero_mul]
    have hGz : (compG C α).eval z = 0 := by
      rcases hgG with ⟨q, hq⟩
      rw [hq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hz, zero_mul]
    rw [compF, compPoly_eval] at hFz
    rw [compG, compPoly_eval] at hGz
    rcases C.X0_Xr_coprime α 1 z (Or.inl one_ne_zero) with h0 | hr
    · exact h0 hFz
    · exact hr hGz
  have hunit : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg
  obtain ⟨u, hu⟩ := hunit
  let ui : k[X] := ↑(u⁻¹)
  refine ⟨ui * EuclideanDomain.gcdA (compF C α) (compG C α),
    ui * EuclideanDomain.gcdB (compF C α) (compG C α), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (compF C α) (compG C α)
  have hmul : ui * g = 1 := by
    rw [← hu]
    exact u.inv_val
  calc (ui * EuclideanDomain.gcdA (compF C α) (compG C α)) * compF C α +
        (ui * EuclideanDomain.gcdB (compF C α) (compG C α)) * compG C α
      = ui * (compF C α * EuclideanDomain.gcdA (compF C α) (compG C α) +
          compG C α * EuclideanDomain.gcdB (compF C α) (compG C α)) := by ring
    _ = ui * g := by rw [← hbez]
    _ = 1 := hmul

/-- The nonzero projective scaling factor relating the homogeneous vectors of tooth `i` and
the spine at node `(i, m)`. -/
noncomputable def nodeRatio (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) : k :=
  ((C.comp i.succ).mulVec (veroneseHom r 1 (C.toothPt i m)) 0) /
    ((C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) 0)

/-- `nodeRatio C i m` is nonzero and scales the spine homogeneous coordinate vector at node
`(i, m)` to the tooth homogeneous coordinate vector. -/
theorem nodeRatio_spec (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    nodeRatio C i m ≠ 0 ∧
      (C.comp i.succ).mulVec (veroneseHom r 1 (C.toothPt i m)) =
        nodeRatio C i m • (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) := by
  obtain ⟨c, hc, heq⟩ := C.hits_node i m
  have h0 : ((C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m))) 0 ≠ 0 := C.node_X0_ne_zero i m
  have hval : nodeRatio C i m = c := by
    simp only [nodeRatio, heq, Pi.smul_apply, smul_eq_mul]
    exact mul_div_cancel_right₀ c h0
  rw [hval]
  exact ⟨hc, heq⟩

/-- The projective node scaling ratio `nodeRatio C i m` is nonzero. -/
theorem nodeRatio_ne_zero (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    nodeRatio C i m ≠ 0 :=
  (nodeRatio_spec C i m).1

/-- At node `(i, m)`, each coordinate polynomial on tooth `i` evaluates to `nodeRatio C i m`
times the corresponding spine coordinate polynomial. -/
theorem compPoly_tooth_eq_nodeRatio_mul_spine (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (j : Fin (r + 1)) :
    (compPoly C i.succ j).eval (C.toothPt i m) =
      nodeRatio C i m * (compPoly C 0 j).eval (C.spinePt i m) := by
  rw [compPoly_eval, compPoly_eval, (nodeRatio_spec C i m).2, Pi.smul_apply, smul_eq_mul]

/-- The spine `X₀`-coordinate polynomial `compF C 0` does not vanish at node `(i, m)`. -/
theorem compF_eval_spine_ne_zero (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    (compF C 0).eval (C.spinePt i m) ≠ 0 := by
  rw [compF, compPoly_eval]; exact C.node_X0_ne_zero i m

/-- The spine `Xᵣ`-coordinate polynomial `compG C 0` does not vanish at node `(i, m)`. -/
theorem compG_eval_spine_ne_zero (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    (compG C 0).eval (C.spinePt i m) ≠ 0 := by
  rw [compG, compPoly_eval]; exact C.node_Xr_ne_zero i m

/-- The tooth `X₀`-coordinate polynomial `compF C i.succ` does not vanish at node `(i, m)`. -/
theorem compF_eval_tooth_ne_zero (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    (compF C i.succ).eval (C.toothPt i m) ≠ 0 := by
  rw [compF, compPoly_tooth_eq_nodeRatio_mul_spine]
  exact mul_ne_zero (nodeRatio_ne_zero C i m) (compF_eval_spine_ne_zero C i m)

/-- The tooth `Xᵣ`-coordinate polynomial `compG C i.succ` does not vanish at node `(i, m)`. -/
theorem compG_eval_tooth_ne_zero (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    (compG C i.succ).eval (C.toothPt i m) ≠ 0 := by
  rw [compG, compPoly_tooth_eq_nodeRatio_mul_spine]
  exact mul_ne_zero (nodeRatio_ne_zero C i m) (compG_eval_spine_ne_zero C i m)

/-- The affine coordinate subalgebra `𝒪_{R_α}(U₀)` of rational functions regular outside
`{X₀ = 0}` inside `RatFunc k`, consisting of fractions `P / (compF C α)^N` with
`natDegree P ≤ N * r`. -/
noncomputable def compChart0 (C : RationalComb k r s) (α : Fin (s + 1)) :
    Subalgebra k (RatFunc k) where
  carrier := {f : RatFunc k | ∃ (N : ℕ) (P : k[X]), P.natDegree ≤ N * r ∧
    f = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compF C α)) ^ N}
  mul_mem' := by
    rintro _ _ ⟨N₁, P₁, hP₁, rfl⟩ ⟨N₂, P₂, hP₂, rfl⟩
    refine ⟨N₁ + N₂, P₁ * P₂, ?_, ?_⟩
    · exact Polynomial.natDegree_mul_le.trans (by rw [add_mul]; omega)
    · rw [map_mul, pow_add, div_mul_div_comm]
  one_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨N₁, P₁, hP₁, rfl⟩ ⟨N₂, P₂, hP₂, rfl⟩
    have hF : algebraMap k[X] (RatFunc k) (compF C α) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
    refine ⟨N₁ + N₂, P₁ * (compF C α) ^ N₂ + P₂ * (compF C α) ^ N₁, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hpow : ((compF C α) ^ N₂).natDegree ≤ N₂ * r :=
          Polynomial.natDegree_pow_le.trans (by rw [natDegree_compF])
        rw [add_mul]; omega
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hpow : ((compF C α) ^ N₁).natDegree ≤ N₁ * r :=
          Polynomial.natDegree_pow_le.trans (by rw [natDegree_compF])
        rw [add_mul]; omega
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
      field_simp [hF]
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  algebraMap_mem' c := ⟨0, Polynomial.C c, by simp, by
    rw [pow_zero, div_one]; rfl⟩

/-- The affine coordinate subalgebra `𝒪_{R_α}(U₁)` of rational functions regular outside
`{Xᵣ = 0}` inside `RatFunc k`, consisting of fractions `P / (compG C α)^N` with
`natDegree P ≤ N * r`. -/
noncomputable def compChart1 (C : RationalComb k r s) (α : Fin (s + 1)) :
    Subalgebra k (RatFunc k) where
  carrier := {f : RatFunc k | ∃ (N : ℕ) (P : k[X]), P.natDegree ≤ N * r ∧
    f = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compG C α)) ^ N}
  mul_mem' := by
    rintro _ _ ⟨N₁, P₁, hP₁, rfl⟩ ⟨N₂, P₂, hP₂, rfl⟩
    refine ⟨N₁ + N₂, P₁ * P₂, ?_, ?_⟩
    · exact Polynomial.natDegree_mul_le.trans (by rw [add_mul]; omega)
    · rw [map_mul, pow_add, div_mul_div_comm]
  one_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨N₁, P₁, hP₁, rfl⟩ ⟨N₂, P₂, hP₂, rfl⟩
    have hG : algebraMap k[X] (RatFunc k) (compG C α) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (compG_ne_zero C α)
    refine ⟨N₁ + N₂, P₁ * (compG C α) ^ N₂ + P₂ * (compG C α) ^ N₁, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hpow : ((compG C α) ^ N₂).natDegree ≤ N₂ * r :=
          Polynomial.natDegree_pow_le.trans (by rw [natDegree_compG])
        rw [add_mul]; omega
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hpow : ((compG C α) ^ N₁).natDegree ≤ N₁ * r :=
          Polynomial.natDegree_pow_le.trans (by rw [natDegree_compG])
        rw [add_mul]; omega
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
      field_simp [hG]
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  algebraMap_mem' c := ⟨0, Polynomial.C c, by simp, by
    rw [pow_zero, div_one]; rfl⟩

/-- Membership characterization of `compChart0 C α` as fractions `P / (compF C α)^N` with
`P.natDegree ≤ N * r`. -/
theorem mem_compChart0_iff (C : RationalComb k r s) (α : Fin (s + 1)) (f : RatFunc k) :
    f ∈ compChart0 C α ↔ ∃ (N : ℕ) (P : k[X]), P.natDegree ≤ N * r ∧
      f = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compF C α)) ^ N :=
  Iff.rfl

/-- Membership characterization of `compChart1 C α` as fractions `P / (compG C α)^N` with
`P.natDegree ≤ N * r`. -/
theorem mem_compChart1_iff (C : RationalComb k r s) (α : Fin (s + 1)) (f : RatFunc k) :
    f ∈ compChart1 C α ↔ ∃ (N : ℕ) (P : k[X]), P.natDegree ≤ N * r ∧
      f = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compG C α)) ^ N :=
  Iff.rfl

/-- Evaluating `P / D^N` at a point `z` with `D(z) ≠ 0` is independent of the fraction
representation. -/
theorem eval_div_pow_well_defined {D : k[X]} (hD0 : D ≠ 0) {z : k} (hz : D.eval z ≠ 0)
    {N₁ N₂ : ℕ} {P₁ P₂ : k[X]}
    (heq : algebraMap k[X] (RatFunc k) P₁ / (algebraMap k[X] (RatFunc k) D) ^ N₁ =
      algebraMap k[X] (RatFunc k) P₂ / (algebraMap k[X] (RatFunc k) D) ^ N₂) :
    P₁.eval z / (D.eval z) ^ N₁ = P₂.eval z / (D.eval z) ^ N₂ := by
  have hD : algebraMap k[X] (RatFunc k) D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have hcross : algebraMap k[X] (RatFunc k) (P₁ * D ^ N₂) =
      algebraMap k[X] (RatFunc k) (P₂ * D ^ N₁) := by
    rw [map_mul, map_mul, map_pow, map_pow]
    exact (div_eq_div_iff (pow_ne_zero N₁ hD) (pow_ne_zero N₂ hD)).mp heq
  have hpoly : P₁ * D ^ N₂ = P₂ * D ^ N₁ := RatFunc.algebraMap_injective k hcross
  have hev := congrArg (Polynomial.eval z) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow] at hev
  exact (div_eq_div_iff (pow_ne_zero N₁ hz) (pow_ne_zero N₂ hz)).mpr hev

/-- Evaluation homomorphism `compChart0 C α →ₐ[k] k` at a finite point `z` where `compF C α`
does not vanish. -/
noncomputable def evalCompChart0 (C : RationalComb k r s) (α : Fin (s + 1)) (z : k)
    (hz : (compF C α).eval z ≠ 0) : compChart0 C α →ₐ[k] k := by
  let evalFun : compChart0 C α → k := fun f ↦
    let N := f.2.choose
    let P := f.2.choose_spec.choose
    P.eval z / ((compF C α).eval z) ^ N
  have heval : ∀ (f : compChart0 C α) (N : ℕ) (P : k[X]),
      f.1 = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compF C α)) ^ N →
      evalFun f = P.eval z / ((compF C α).eval z) ^ N := fun f N P hP ↦
    eval_div_pow_well_defined (compF_ne_zero C α) hz (f.2.choose_spec.choose_spec.2.symm.trans hP)
  exact
    { toFun := evalFun
      map_one' := by
        rw [heval 1 0 1 (by simp)]
        simp
      map_mul' := fun f g ↦ by
        obtain ⟨N₁, P₁, _, h₁⟩ := f.2
        obtain ⟨N₂, P₂, _, h₂⟩ := g.2
        rw [heval f N₁ P₁ h₁, heval g N₂ P₂ h₂, heval (f * g) (N₁ + N₂) (P₁ * P₂) (by
          change f.1 * g.1 = _
          rw [h₁, h₂, map_mul, pow_add, div_mul_div_comm])]
        simp only [Polynomial.eval_mul, pow_add]
        ring
      map_zero' := by
        rw [heval 0 0 0 (by simp)]
        simp
      map_add' := fun f g ↦ by
        obtain ⟨N₁, P₁, _, h₁⟩ := f.2
        obtain ⟨N₂, P₂, _, h₂⟩ := g.2
        have hF : algebraMap k[X] (RatFunc k) (compF C α) ≠ 0 :=
          RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
        rw [heval f N₁ P₁ h₁, heval g N₂ P₂ h₂,
          heval (f + g) (N₁ + N₂) (P₁ * (compF C α) ^ N₂ + P₂ * (compF C α) ^ N₁) (by
            change f.1 + g.1 = _
            rw [h₁, h₂, map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
            field_simp [hF])]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, pow_add]
        field_simp [hz]
      commutes' := fun c ↦ by
        rw [heval (algebraMap k (compChart0 C α) c) 0 (Polynomial.C c) (by
          rw [pow_zero, div_one]; rfl)]
        simp }

/-- Evaluates `evalCompChart0 C α z hz f` on any fraction representation
`P / (compF C α)^N` of `f`. -/
theorem evalCompChart0_eq (C : RationalComb k r s) (α : Fin (s + 1)) (z : k)
    (hz : (compF C α).eval z ≠ 0) (f : compChart0 C α) (N : ℕ) (P : k[X])
    (hP : f.1 = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compF C α)) ^ N) :
    evalCompChart0 C α z hz f = P.eval z / ((compF C α).eval z) ^ N :=
  eval_div_pow_well_defined (compF_ne_zero C α) hz (f.2.choose_spec.choose_spec.2.symm.trans hP)

/-- Evaluation homomorphism `compChart1 C α →ₐ[k] k` at a finite point `z` where `compG C α`
does not vanish. -/
noncomputable def evalCompChart1 (C : RationalComb k r s) (α : Fin (s + 1)) (z : k)
    (hz : (compG C α).eval z ≠ 0) : compChart1 C α →ₐ[k] k := by
  let evalFun : compChart1 C α → k := fun f ↦
    let N := f.2.choose
    let P := f.2.choose_spec.choose
    P.eval z / ((compG C α).eval z) ^ N
  have heval : ∀ (f : compChart1 C α) (N : ℕ) (P : k[X]),
      f.1 = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compG C α)) ^ N →
      evalFun f = P.eval z / ((compG C α).eval z) ^ N := fun f N P hP ↦
    eval_div_pow_well_defined (compG_ne_zero C α) hz (f.2.choose_spec.choose_spec.2.symm.trans hP)
  exact
    { toFun := evalFun
      map_one' := by
        rw [heval 1 0 1 (by simp)]
        simp
      map_mul' := fun f g ↦ by
        obtain ⟨N₁, P₁, _, h₁⟩ := f.2
        obtain ⟨N₂, P₂, _, h₂⟩ := g.2
        rw [heval f N₁ P₁ h₁, heval g N₂ P₂ h₂, heval (f * g) (N₁ + N₂) (P₁ * P₂) (by
          change f.1 * g.1 = _
          rw [h₁, h₂, map_mul, pow_add, div_mul_div_comm])]
        simp only [Polynomial.eval_mul, pow_add]
        ring
      map_zero' := by
        rw [heval 0 0 0 (by simp)]
        simp
      map_add' := fun f g ↦ by
        obtain ⟨N₁, P₁, _, h₁⟩ := f.2
        obtain ⟨N₂, P₂, _, h₂⟩ := g.2
        have hG : algebraMap k[X] (RatFunc k) (compG C α) ≠ 0 :=
          RatFunc.algebraMap_ne_zero (compG_ne_zero C α)
        rw [heval f N₁ P₁ h₁, heval g N₂ P₂ h₂,
          heval (f + g) (N₁ + N₂) (P₁ * (compG C α) ^ N₂ + P₂ * (compG C α) ^ N₁) (by
            change f.1 + g.1 = _
            rw [h₁, h₂, map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
            field_simp [hG])]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, pow_add]
        field_simp [hz]
      commutes' := fun c ↦ by
        rw [heval (algebraMap k (compChart1 C α) c) 0 (Polynomial.C c) (by
          rw [pow_zero, div_one]; rfl)]
        simp }

/-- Evaluates `evalCompChart1 C α z hz f` on any fraction representation
`P / (compG C α)^N` of `f`. -/
theorem evalCompChart1_eq (C : RationalComb k r s) (α : Fin (s + 1)) (z : k)
    (hz : (compG C α).eval z ≠ 0) (f : compChart1 C α) (N : ℕ) (P : k[X])
    (hP : f.1 = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compG C α)) ^ N) :
    evalCompChart1 C α z hz f = P.eval z / ((compG C α).eval z) ^ N :=
  eval_div_pow_well_defined (compG_ne_zero C α) hz (f.2.choose_spec.choose_spec.2.symm.trans hP)

/-- Over an algebraically closed field `k`, characterizes global sections of `𝒪_{R_α}(n)` via the
two affine charts `compChart0` and `compChart1`. -/
theorem mem_compSections_iff [IsAlgClosed k] (C : RationalComb k r s) (α : Fin (s + 1))
    (n : ℕ) (f : RatFunc k) :
    (f ∈ compChart0 C α ∧
        (algebraMap k[X] (RatFunc k) (compF C α) /
          algebraMap k[X] (RatFunc k) (compG C α)) ^ n * f ∈ compChart1 C α) ↔
      ∃ P : k[X], P.natDegree ≤ n * r ∧
        f = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compF C α)) ^ n := by
  have hF0 : algebraMap k[X] (RatFunc k) (compF C α) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
  have hG0 : algebraMap k[X] (RatFunc k) (compG C α) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (compG_ne_zero C α)
  constructor
  · rintro ⟨⟨N₀, P, hP, hf0⟩, ⟨N₁, Q, hQ, hf1⟩⟩
    by_cases hle : N₀ ≤ n
    · refine ⟨P * (compF C α) ^ (n - N₀), ?_, ?_⟩
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hpow : ((compF C α) ^ (n - N₀)).natDegree ≤ (n - N₀) * r :=
          Polynomial.natDegree_pow_le.trans (by rw [natDegree_compF])
        have hsum : N₀ * r + (n - N₀) * r = n * r := by
          rw [← add_mul, Nat.add_sub_of_le hle]
        omega
      · rw [hf0, map_mul, map_pow]
        have hpow : (algebraMap k[X] (RatFunc k) (compF C α)) ^ n =
            (algebraMap k[X] (RatFunc k) (compF C α)) ^ N₀ *
              (algebraMap k[X] (RatFunc k) (compF C α)) ^ (n - N₀) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hpow]
        field_simp [hF0]
    · have hlt : n < N₀ := Nat.lt_of_not_ge hle
      rw [hf0] at hf1
      have hcross_rf : algebraMap k[X] (RatFunc k) ((compF C α) ^ n * P * (compG C α) ^ N₁) =
          algebraMap k[X] (RatFunc k) (Q * (compG C α) ^ n * (compF C α) ^ N₀) := by
        simp only [map_mul, map_pow]
        rw [div_pow, div_mul_div_comm] at hf1
        have hden1 : (algebraMap k[X] (RatFunc k) (compG C α)) ^ n *
            (algebraMap k[X] (RatFunc k) (compF C α)) ^ N₀ ≠ 0 :=
          mul_ne_zero (pow_ne_zero n hG0) (pow_ne_zero N₀ hF0)
        have hden2 : (algebraMap k[X] (RatFunc k) (compG C α)) ^ N₁ ≠ 0 :=
          pow_ne_zero N₁ hG0
        simpa [mul_assoc] using (div_eq_div_iff hden1 hden2).mp hf1
      have hcross : (compF C α) ^ n * P * (compG C α) ^ N₁ =
          Q * (compG C α) ^ n * (compF C α) ^ N₀ :=
        RatFunc.algebraMap_injective k hcross_rf
      have hsplit : (compF C α) ^ N₀ = (compF C α) ^ n * (compF C α) ^ (N₀ - n) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hsplit] at hcross
      have hcancel : P * (compG C α) ^ N₁ = Q * (compG C α) ^ n * (compF C α) ^ (N₀ - n) := by
        apply mul_left_cancel₀ (pow_ne_zero n (compF_ne_zero C α))
        linear_combination hcross
      have hdvd_mul : (compF C α) ^ (N₀ - n) ∣ P * (compG C α) ^ N₁ :=
        ⟨Q * (compG C α) ^ n, by linear_combination hcancel⟩
      have hcop : IsCoprime ((compF C α) ^ (N₀ - n)) ((compG C α) ^ N₁) :=
        ((isCoprime_compF_compG C α).pow_left).pow_right
      obtain ⟨P', hP'⟩ := hcop.dvd_of_dvd_mul_right hdvd_mul
      refine ⟨P', ?_, ?_⟩
      · by_cases hP'0 : P' = 0
        · simp [hP'0]
        · have hdegP : P.natDegree = (N₀ - n) * r + P'.natDegree := by
            rw [hP', Polynomial.natDegree_mul (pow_ne_zero _ (compF_ne_zero C α)) hP'0,
              Polynomial.natDegree_pow, natDegree_compF]
          have hsub : (N₀ - n) * r + n * r = N₀ * r := by
            rw [← add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
          omega
      · have hsplit_rf : (algebraMap k[X] (RatFunc k) (compF C α)) ^ N₀ =
            (algebraMap k[X] (RatFunc k) (compF C α)) ^ n *
              (algebraMap k[X] (RatFunc k) (compF C α)) ^ (N₀ - n) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [hf0, hP', map_mul, map_pow, hsplit_rf]
        field_simp [hF0]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨⟨n, P, hP, rfl⟩, ⟨n, P, hP, ?_⟩⟩
    rw [div_pow]
    field_simp [hF0, hG0]

end ComponentCoordinateRings

end AlgebraicGeometry
