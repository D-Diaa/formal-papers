module

public import PaperLib.Geometry.MetricLieGroup.ExteriorCurvature

/-!
# Szabó $V$-Decomposition and Second-Bianchi Covariant Derivative Relations

Algebraic Szabó $V$-decomposition (orthogonal irreducible decomposition under the primitive
holonomy operator span $S = \mathrm{span}\{R(u, v) \mid u, v \in \mathfrak{g}\}$) of a
finite-dimensional real metric Lie algebra, rank-$1$ bivector eigenvector localization, and
the five covariant-derivative relations on the $V$-summands proved via the second Bianchi
identity.

## Main declarations

* `LieAlgebra.metricCurvatureEndo`, `LieAlgebra.metricHolonomySpan`,
  `LieAlgebra.range_bivectorEndo_comp_metricCurvatureOp_eq`,
  `LieAlgebra.bivectorEndo_mem_metricHolonomySpan_of_eigenvector`,
  `LieAlgebra.inner_apply_add_eq_zero_of_mem_metricHolonomySpan`,
  `LieAlgebra.curvatureNullity`, `LieAlgebra.mem_curvatureNullity_iff`,
  `LieAlgebra.mem_curvatureNullity_iff_forall_mem_metricHolonomySpan`.
* `LieAlgebra.IsVDecomposition`, `LieAlgebra.IsVDecomposition.two_le_finrank`,
  `LieAlgebra.IsVDecomposition.not_of_metricCurvatureOp_eq_zero`,
  `LieAlgebra.IsVDecomposition.subsingleton_of_range_bivectorEndo_le_of_injective`,
  `LieAlgebra.IsVDecomposition.exists_decomp`,
  `LieAlgebra.IsVDecomposition.range_bivectorEndo_le_of_finrank_ker_add_two_eq`,
  `LieAlgebra.IsVDecomposition.metricCurvature_eq_zero_of_mem_ne`,
  `LieAlgebra.IsVDecomposition.metricCurvature_eq_zero_of_mem_orth`,
  `LieAlgebra.IsVDecomposition.metricLeviCivita_mem_zero_of_mem_zero`,
  `LieAlgebra.IsVDecomposition.metricLeviCivita_mem_of_mem_zero`,
  `LieAlgebra.IsVDecomposition.metricLeviCivita_mem_sup_zero`,
  `LieAlgebra.IsVDecomposition.metricLeviCivita_mem_sup_zero_of_mem_zero`,
  `LieAlgebra.IsVDecomposition.metricLeviCivita_mem_of_ne`,
  `LieAlgebra.IsVDecomposition.lie_mem_zero_of_mem_zero`,
  `LieAlgebra.IsVDecomposition.lie_mem_sup_zero`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The curvature endomorphism $R(u, v) \in \mathrm{End}(L)$ sending $x \mapsto R(u, v) x$. -/
def metricCurvatureEndo (u v : L) : Module.End ℝ L where
  toFun x := metricCurvature u v x
  map_add' x y := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_add_left, inner_metricCurvature_swap_right u v (x + y) z,
      inner_metricCurvature_swap_right u v x z, inner_metricCurvature_swap_right u v y z,
      inner_add_right]; ring
  map_smul' c x := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [real_inner_smul_left, inner_metricCurvature_swap_right u v (c • x) z,
      inner_metricCurvature_swap_right u v x z, real_inner_smul_right, RingHom.id_apply]; ring

/-- Definitional unfolding of `LieAlgebra.metricCurvatureEndo`. -/
theorem metricCurvatureEndo_def (u v : L) :
    metricCurvatureEndo u v =
      { toFun := fun x ↦ metricCurvature u v x
        map_add' := fun x y ↦ by
          refine ext_inner_right ℝ fun z ↦ ?_
          rw [inner_add_left, inner_metricCurvature_swap_right u v (x + y) z,
            inner_metricCurvature_swap_right u v x z, inner_metricCurvature_swap_right u v y z,
            inner_add_right]; ring
        map_smul' := fun c x ↦ by
          refine ext_inner_right ℝ fun z ↦ ?_
          rw [real_inner_smul_left, inner_metricCurvature_swap_right u v (c • x) z,
            inner_metricCurvature_swap_right u v x z, real_inner_smul_right, RingHom.id_apply]
          ring } := rfl

@[simp]
theorem metricCurvatureEndo_apply (u v x : L) :
    metricCurvatureEndo u v x = metricCurvature u v x := rfl

/-- The primitive holonomy operator span
$S = \mathrm{span}_{\mathbb{R}}\{R(u, v) \mid u, v \in L\} \le \mathrm{End}(L)$. -/
def metricHolonomySpan : Submodule ℝ (Module.End ℝ L) :=
  Submodule.span ℝ (Set.range fun p : L × L ↦ metricCurvatureEndo p.1 p.2)

/-- Definitional unfolding of `LieAlgebra.metricHolonomySpan`. -/
theorem metricHolonomySpan_def :
    (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)) =
      Submodule.span ℝ (Set.range fun p : L × L ↦ metricCurvatureEndo p.1 p.2) := rfl

/-- Every curvature endomorphism $R(u, v)$ belongs to `metricHolonomySpan`. -/
theorem metricCurvatureEndo_mem_metricHolonomySpan (u v : L) :
    metricCurvatureEndo u v ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)) :=
  Submodule.subset_span ⟨(u, v), rfl⟩

/-- The image of $\overline{R}$ under bivector identification coincides with
`(metricHolonomySpan : Submodule ℝ (Module.End ℝ L))`. -/
theorem range_bivectorEndo_comp_metricCurvatureOp_eq :
    LinearMap.range (bivectorEndo.comp metricCurvatureOp) =
      (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    let f : (⋀[ℝ]^2 L) →ₗ[ℝ] Module.End ℝ L := bivectorEndo.comp metricCurvatureOp
    have hmem : ∀ η : ⋀[ℝ]^2 L, f η ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)) := by
      intro η
      let p : Submodule ℝ (⋀[ℝ]^2 L) :=
        (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)).comap f
      change η ∈ p
      have htop : p = ⊤ := by
        rw [eq_top_iff]
        intro ζ _
        rw [← ((stdOrthonormalBasis ℝ L).exteriorPower 2).sum_repr' ζ]
        refine Submodule.sum_mem p fun s _ ↦ Submodule.smul_mem p _ ?_
        change bivectorEndo (metricCurvatureOp ((stdOrthonormalBasis ℝ L).exteriorPower 2 s)) ∈
          (metricHolonomySpan : Submodule ℝ (Module.End ℝ L))
        let idx := Set.powersetCard.ofFinEmbEquiv.symm s
        have hs : (stdOrthonormalBasis ℝ L).exteriorPower 2 s =
            exteriorPower.ιMulti ℝ 2 ![stdOrthonormalBasis ℝ L (idx 0),
              stdOrthonormalBasis ℝ L (idx 1)] := by
          simp only [OrthonormalBasis.exteriorPower, Module.Basis.coe_toOrthonormalBasis,
            exteriorPower.coe_basis, exteriorPower.ιMulti_family, idx]
          congr 1; ext t; fin_cases t <;> rfl
        rw [hs]
        have heq : bivectorEndo (metricCurvatureOp (exteriorPower.ιMulti ℝ 2
            ![stdOrthonormalBasis ℝ L (idx 0), stdOrthonormalBasis ℝ L (idx 1)])) =
            -metricCurvatureEndo (stdOrthonormalBasis ℝ L (idx 0))
              (stdOrthonormalBasis ℝ L (idx 1)) := by
          ext x; exact bivectorEndo_metricCurvatureOp_ιMulti _ x
        rw [heq]
        exact Submodule.neg_mem _ (metricCurvatureEndo_mem_metricHolonomySpan _ _)
      rw [htop]; trivial
    exact hmem ξ
  · rw [metricHolonomySpan_def, Submodule.span_le]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    refine ⟨-exteriorPower.ιMulti ℝ 2 ![u, v], ?_⟩
    ext x
    simp only [LinearMap.comp_apply, map_neg, LinearMap.neg_apply,
      bivectorEndo_metricCurvatureOp_ιMulti, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_neg, metricCurvatureEndo_apply]

/-- Every nonzero-eigenvalue eigenvector $h \in \Lambda^2 L$ of $\overline{R}$ induces an operator
$\widetilde{h} \in \mathrm{metricHolonomySpan}(L)$. -/
theorem bivectorEndo_mem_metricHolonomySpan_of_eigenvector {h : ⋀[ℝ]^2 L} {c : ℝ}
    (hc : c ≠ 0) (hh : metricCurvatureOp h = c • h) :
    bivectorEndo h ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)) := by
  have h1 : h = c⁻¹ • metricCurvatureOp h := by
    rw [hh, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h1, map_smul, ← range_bivectorEndo_comp_metricCurvatureOp_eq]
  exact Submodule.smul_mem _ _ ⟨h, rfl⟩

/-- Every operator in `(metricHolonomySpan : Submodule ℝ (Module.End ℝ L))` is skew-adjoint. -/
theorem inner_apply_add_eq_zero_of_mem_metricHolonomySpan {T : Module.End ℝ L}
    (hT : T ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L))) (x y : L) :
    ⟪T x, y⟫ + ⟪x, T y⟫ = 0 := by
  rw [metricHolonomySpan_def] at hT
  induction hT using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨⟨u, v⟩, rfl⟩
    exact inner_metricCurvature_add u v x y
  | zero => simp
  | add _ _ _ _ ih1 ih2 =>
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    linarith
  | smul c _ _ ih =>
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_add, ih, mul_zero]

/-- The curvature nullity subspace $V_0 = \{x \in L \mid \forall u, v \in L,\; R(u, v) x = 0\}$. -/
def curvatureNullity : Submodule ℝ L where
  carrier := { x : L | ∀ u v : L, metricCurvature u v x = 0 }
  zero_mem' u v := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_metricCurvature_swap_right, inner_zero_right, neg_zero, inner_zero_left]
  add_mem' {x y} hx hy u v := by
    have h := map_add (metricCurvatureEndo u v) x y
    simp only [metricCurvatureEndo_apply, hx u v, hy u v, add_zero] at h
    exact h
  smul_mem' c {x} hx u v := by
    have h := map_smul (metricCurvatureEndo u v) c x
    simp only [metricCurvatureEndo_apply, hx u v, smul_zero] at h
    exact h

/-- Membership characterization for `LieAlgebra.curvatureNullity`. -/
theorem mem_curvatureNullity_iff (x : L) :
    x ∈ (curvatureNullity : Submodule ℝ L) ↔ ∀ u v : L, metricCurvature u v x = 0 := Iff.rfl

/-- Membership in `curvatureNullity` is equivalent to annihilation by `metricHolonomySpan`. -/
theorem mem_curvatureNullity_iff_forall_mem_metricHolonomySpan (x : L) :
    x ∈ (curvatureNullity : Submodule ℝ L) ↔
      ∀ T ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)), T x = 0 := by
  refine ⟨fun hx T hT ↦ ?_, fun h u v ↦ h _ (metricCurvatureEndo_mem_metricHolonomySpan u v)⟩
  rw [metricHolonomySpan_def] at hT
  induction hT using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨⟨u, v⟩, rfl⟩
    exact hx u v
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
  | smul c _ _ ih => simp [ih]

/-- If $x \in V_0$, then $R(x, y) z = 0$ for all $y, z \in L$. -/
theorem metricCurvature_eq_zero_of_mem_curvatureNullity_left {x : L}
    (hx : x ∈ (curvatureNullity : Submodule ℝ L)) (y z : L) :
    metricCurvature x y z = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_metricCurvature_swap_pairs, (mem_curvatureNullity_iff x).mp hx z w]
  simp

/-- If $y \in V_0$, then $R(x, y) z = 0$ for all $x, z \in L$. -/
theorem metricCurvature_eq_zero_of_mem_curvatureNullity_right {y : L}
    (hy : y ∈ (curvatureNullity : Submodule ℝ L)) (x z : L) :
    metricCurvature x y z = 0 := by
  rw [metricCurvature_swap, metricCurvature_eq_zero_of_mem_curvatureNullity_left hy, neg_zero]

/-! ### Szabó $V$-Decomposition and Second-Bianchi Covariant Derivative Relations -/



/-- An orthogonal, primitive-holonomy-irreducible $V$-decomposition
$L = V_0 \oplus^\perp \bigoplus_{i=1}^k V_i$ of a finite-dimensional real metric Lie algebra. -/
structure IsVDecomposition {k : ℕ} (V₀ : Submodule ℝ L)
    (V : Fin k → Submodule ℝ L) : Prop where
  nullity_eq : V₀ = (curvatureNullity : Submodule ℝ L)
  nontrivial : ∀ i : Fin k, V i ≠ ⊥
  orth_zero : ∀ i : Fin k, ∀ x ∈ V₀, ∀ y ∈ V i, ⟪x, y⟫ = 0
  pairwise_orth : Pairwise fun i j : Fin k ↦ ∀ x ∈ V i, ∀ y ∈ V j, ⟪x, y⟫ = 0
  span_eq : V₀ ⊔ (⨆ i : Fin k, V i) = ⊤
  invariant : ∀ i : Fin k,
    ∀ T ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)), ∀ x ∈ V i, T x ∈ V i
  irreducible : ∀ i : Fin k, ∀ W : Submodule ℝ L, W ≤ V i →
    (∀ T ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)), ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = V i

namespace IsVDecomposition

variable {k : ℕ} {V₀ : Submodule ℝ L} {V : Fin k → Submodule ℝ L}

private theorem two_le_finrank_of_skew_witness {T : Module.End ℝ L}
    (hskew : ∀ x y : L, ⟪T x, y⟫ + ⟪x, T y⟫ = 0)
    {W : Submodule ℝ L} {x : L} (hxW : x ∈ W) (hx0 : x ≠ 0)
    (hTxW : T x ∈ W) (hTx0 : T x ≠ 0) :
    2 ≤ Module.finrank ℝ W := by
  have horth : ⟪T x, x⟫ = 0 := by
    have hsk := hskew x x
    rw [real_inner_comm (T x) x] at hsk
    linarith
  let v : Fin 2 → W := ![⟨x, hxW⟩, ⟨T x, hTxW⟩]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    have hc' : c 0 • x + c 1 • T x = 0 := congrArg Subtype.val hc
    have h0 : c 0 * ⟪x, x⟫ = 0 := by
      have h1 := congrArg (fun z ↦ ⟪z, x⟫) hc'
      simp only [inner_add_left, real_inner_smul_left, horth, mul_zero, add_zero,
        inner_zero_left] at h1
      exact h1
    have h1 : c 1 * ⟪T x, T x⟫ = 0 := by
      have h2 := congrArg (fun z ↦ ⟪z, T x⟫) hc'
      rw [real_inner_comm x (T x)] at horth
      simp only [inner_add_left, real_inner_smul_left, horth, mul_zero, zero_add,
        inner_zero_left] at h2
      exact h2
    have hxx : ⟪x, x⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
    have hTT : ⟪T x, T x⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hTx0)
    intro j; fin_cases j
    · exact (mul_eq_zero.mp h0).resolve_right hxx
    · exact (mul_eq_zero.mp h1).resolve_right hTT
  simpa using hli.fintype_card_le_finrank

/-- Each irreducible summand $V_i$ of a $V$-decomposition has dimension at least $2$. -/
theorem two_le_finrank (hV : IsVDecomposition V₀ V) (i : Fin k) :
    2 ≤ Module.finrank ℝ (V i) := by
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hV.nontrivial i)
  have hxnot0 : x ∉ V₀ := by
    intro hx0'
    have hinner := hV.orth_zero i x hx0' x hxV
    rw [real_inner_self_eq_norm_sq] at hinner
    exact hx0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))
  rw [hV.nullity_eq, mem_curvatureNullity_iff_forall_mem_metricHolonomySpan, not_forall] at hxnot0
  obtain ⟨T, hT⟩ := hxnot0
  rw [not_forall] at hT
  obtain ⟨hTS, hTx0⟩ := hT
  exact two_le_finrank_of_skew_witness (inner_apply_add_eq_zero_of_mem_metricHolonomySpan hTS)
    hxV hx0 (hV.invariant i T hTS x hxV) hTx0

/-- If $\overline{R} = 0$, no $V$-decomposition with $k \ge 1$ exists. -/
theorem not_of_metricCurvatureOp_eq_zero (hR : (metricCurvatureOp : Module.End ℝ (⋀[ℝ]^2 L)) = 0)
    (hV : IsVDecomposition V₀ V) : k = 0 := by
  by_contra hk
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  let i₀ : Fin k := ⟨0, hkpos⟩
  have hSbot : (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)) = ⊥ := by
    rw [← range_bivectorEndo_comp_metricCurvatureOp_eq, hR, LinearMap.comp_zero,
      LinearMap.range_zero]
  have hV0top : V₀ = ⊤ := by
    rw [hV.nullity_eq, eq_top_iff]
    intro x _
    rw [mem_curvatureNullity_iff_forall_mem_metricHolonomySpan]
    intro T hT; rw [hSbot, Submodule.mem_bot] at hT; subst hT; simp
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hV.nontrivial i₀)
  have hxV0 : x ∈ V₀ := by rw [hV0top]; trivial
  have hinner := hV.orth_zero i₀ x hxV0 x hxV
  rw [real_inner_self_eq_norm_sq] at hinner
  exact hx0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))

/-- If an irreducible eigenvector $h$ has $\mathrm{range}(\widetilde{h}) \le V_j$ and
$\widetilde{h}$ is injective, then $V_0 = \{0\}$ and $k = 1$ (so $V_0 = \{0\}, V_1 = L$). -/
theorem subsingleton_of_range_bivectorEndo_le_of_injective (hV : IsVDecomposition V₀ V)
    {h : ⋀[ℝ]^2 L} {j : Fin k} (hVj : LinearMap.range (bivectorEndo h) ≤ V j)
    (hinj : Function.Injective (bivectorEndo h)) :
    V₀ = ⊥ ∧ k = 1 := by
  have hrange : LinearMap.range (bivectorEndo h) = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
  have hVj_top : V j = ⊤ := eq_top_iff.mpr (hrange ▸ hVj)
  have hV0 : V₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hi := hV.orth_zero j x hx x (by rw [hVj_top]; trivial)
    rw [real_inner_self_eq_norm_sq] at hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  refine ⟨hV0, ?_⟩
  have hkpos : 0 < k := Fin.pos j
  by_contra hk1
  have hk2 : 2 ≤ k := by omega
  let i' : Fin k := if (j : ℕ) = 0 then ⟨1, hk2⟩ else ⟨0, hkpos⟩
  have hne : j ≠ i' := by
    dsimp [i']; split_ifs with h0
    · intro hji; have := congrArg Fin.val hji; simp [h0] at this
    · intro hji; exact h0 (congrArg Fin.val hji)
  obtain ⟨y, hyV, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hV.nontrivial i')
  have hi := hV.pairwise_orth hne y (by rw [hVj_top]; trivial) y hyV
  rw [real_inner_self_eq_norm_sq] at hi
  exact hy0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))

theorem exists_decomp (hV : IsVDecomposition V₀ V) (x : L) :
    ∃ (x₀ : L) (xi : Fin k → L),
      x₀ ∈ V₀ ∧ (∀ i : Fin k, xi i ∈ V i) ∧ x = x₀ + ∑ i : Fin k, xi i := by
  let S : Submodule ℝ L :=
    { carrier := { z : L | ∃ (x₀ : L) (xi : Fin k → L),
        x₀ ∈ V₀ ∧ (∀ i : Fin k, xi i ∈ V i) ∧ z = x₀ + ∑ i : Fin k, xi i }
      zero_mem' := ⟨0, 0, V₀.zero_mem, fun _ ↦ (V _).zero_mem, by simp⟩
      add_mem' := by
        rintro a b ⟨a₀, ai, ha₀, hai, rfl⟩ ⟨b₀, bi, hb₀, hbi, rfl⟩
        refine ⟨a₀ + b₀, ai + bi, V₀.add_mem ha₀ hb₀, fun i ↦ (V i).add_mem (hai i) (hbi i), ?_⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib]; abel
      smul_mem' := by
        rintro c a ⟨a₀, ai, ha₀, hai, rfl⟩
        refine ⟨c • a₀, fun i ↦ c • ai i, V₀.smul_mem c ha₀, fun i ↦ (V i).smul_mem c (hai i), ?_⟩
        simp only [smul_add, Finset.smul_sum] }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← hV.span_eq, sup_le_iff]
    refine ⟨fun z hz ↦ ⟨z, 0, hz, fun _ ↦ (V _).zero_mem, by simp⟩, iSup_le fun i z hz ↦ ?_⟩
    refine ⟨0, Pi.single i z, V₀.zero_mem, fun j ↦ ?_, by simp⟩
    by_cases hji : j = i
    · subst hji; simpa using hz
    · simp [Pi.single_eq_of_ne hji]
  have hx : x ∈ S := by rw [htop]; trivial
  exact hx

/-- **Rank-1 eigenvector localization (Szabó Proposition 3.2).** If $h \in \Lambda^2 L$ is a
nonzero eigenvector of $\overline{R}$ with nonzero eigenvalue and
$\dim \ker(\widetilde{h}) + 2 = \dim L$, then $\mathrm{range}(\widetilde{h}) \le V_j$ for a
unique summand $V_j$. -/
theorem range_bivectorEndo_le_of_finrank_ker_add_two_eq (hV : IsVDecomposition V₀ V)
    {h : ⋀[ℝ]^2 L} {c : ℝ} (hc : c ≠ 0) (hh : metricCurvatureOp h = c • h)
    (hh_ne : h ≠ 0)
    (hker : Module.finrank ℝ (LinearMap.ker (bivectorEndo h)) + 2 = Module.finrank ℝ L) :
    ∃! j : Fin k, LinearMap.range (bivectorEndo h) ≤ V j := by
  let T : Module.End ℝ L := bivectorEndo h
  have hTS : T ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)) :=
    bivectorEndo_mem_metricHolonomySpan_of_eigenvector hc hh
  have hT_ne : T ≠ 0 := fun h0 ↦ hh_ne (bivectorEndo_injective (h0.trans (map_zero _).symm))
  have hrange_dim : Module.finrank ℝ (LinearMap.range T) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hker' : Module.finrank ℝ (LinearMap.ker T) + 2 = Module.finrank ℝ L := hker
    omega
  have hdisj : LinearMap.range T ⊓ LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro y ⟨⟨x, rfl⟩, hyk⟩
    have hyk' : T (T x) = 0 := LinearMap.mem_ker.mp (show T x ∈ LinearMap.ker T from hyk)
    have hsk := inner_apply_add_eq_zero_of_mem_metricHolonomySpan hTS x (T x)
    rw [hyk', inner_zero_right, add_zero, real_inner_self_eq_norm_sq] at hsk
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsk)
  have hinj_on_range : ∀ y ∈ LinearMap.range T, T y = 0 → y = 0 := fun y hy hy0 ↦ by
    have hmem : y ∈ LinearMap.range T ⊓ LinearMap.ker T := ⟨hy, hy0⟩
    rwa [hdisj, Submodule.mem_bot] at hmem
  have hV0_ker : ∀ x ∈ V₀, T x = 0 := fun x hx ↦ by
    rw [hV.nullity_eq, mem_curvatureNullity_iff_forall_mem_metricHolonomySpan] at hx
    exact hx T hTS
  have hrange_le_sup : LinearMap.range T ≤ ⨆ i : Fin k, (LinearMap.range T ⊓ V i) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨x₀, xi, hx₀, hxi, rfl⟩ := exists_decomp hV x
    simp only [map_add, map_sum, hV0_ker x₀ hx₀, zero_add]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
    exact ⟨⟨xi i, rfl⟩, hV.invariant i T hTS (xi i) (hxi i)⟩
  have hex : ∃ j : Fin k, LinearMap.range T ⊓ V j ≠ ⊥ := by
    by_contra hall; push Not at hall
    have hbot : LinearMap.range T = ⊥ := by
      rw [eq_bot_iff]; refine hrange_le_sup.trans (iSup_le fun i ↦ ?_)
      rw [hall i]
    apply hT_ne; ext x
    have hx : T x ∈ LinearMap.range T := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx; exact hx
  obtain ⟨j, hj_ne⟩ := hex
  obtain ⟨y, hyW, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj_ne
  have hTyW : T y ∈ LinearMap.range T ⊓ V j := ⟨⟨y, rfl⟩, hV.invariant j T hTS y hyW.2⟩
  have hTy0 : T y ≠ 0 := fun h0 ↦ hy0 (hinj_on_range y hyW.1 h0)
  have hWj_dim : 2 ≤ Module.finrank ℝ (LinearMap.range T ⊓ V j : Submodule ℝ L) :=
    two_le_finrank_of_skew_witness (inner_apply_add_eq_zero_of_mem_metricHolonomySpan hTS)
      hyW hy0 hTyW hTy0
  have hWj_eq : LinearMap.range T ⊓ V j = LinearMap.range T :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left
      (le_antisymm (Submodule.finrank_mono inf_le_left) (by omega))
  have hle_j : LinearMap.range T ≤ V j := by
    rw [← hWj_eq]; exact inf_le_right
  refine ⟨j, hle_j, fun j' hle_j' ↦ ?_⟩
  by_contra hne
  have hne' : j ≠ j' := fun h ↦ hne h.symm
  have hrange_bot : LinearMap.range T = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    have hi := hV.pairwise_orth hne' z (hle_j hz) z (hle_j' hz)
    rw [real_inner_self_eq_norm_sq] at hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  apply hT_ne; ext x
  have hx : T x ∈ LinearMap.range T := ⟨x, rfl⟩
  rw [hrange_bot, Submodule.mem_bot] at hx; exact hx

/-- Curvature endomorphisms $R(x, y)$ vanish whenever $x \in V_i$ and $y \in V_j$ with $i \ne j$. -/
theorem metricCurvature_eq_zero_of_mem_ne (hV : IsVDecomposition V₀ V) {i j : Fin k}
    (hij : i ≠ j) {x y : L} (hx : x ∈ V i) (hy : y ∈ V j) (z : L) :
    metricCurvature x y z = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_metricCurvature_swap_pairs, inner_zero_left]
  exact hV.pairwise_orth hij _
    (hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan z w) x hx) y hy

/-- If $z \in V_j$ and $x \in V_i, y \in V_l$ with $i \ne j$ and $l \ne j$, then
$R(x, y) z = 0$. -/
theorem metricCurvature_eq_zero_of_mem_orth (hV : IsVDecomposition V₀ V) {i j l : Fin k}
    (hij : i ≠ j) (hlj : l ≠ j) {x y z : L} (hx : x ∈ V i) (hy : y ∈ V l) (hz : z ∈ V j) :
    metricCurvature x y z = 0 := by
  have hbi := metricCurvature_cyclic_eq_zero x y z
  rw [hV.metricCurvature_eq_zero_of_mem_ne hlj hy hz x,
    hV.metricCurvature_eq_zero_of_mem_ne hij.symm hz hx y, add_zero, add_zero] at hbi
  exact hbi

private theorem metricCurvature_mem_of_mem_mem (hV : IsVDecomposition V₀ V) {j : Fin k}
    {u v : L} (hu : u ∈ V j) (hv : v ∈ V j) (y : L) :
    metricCurvature u v y ∈ V j := by
  obtain ⟨y₀, yi, hy₀, hyi, rfl⟩ := exists_decomp hV y
  have hy₀' : y₀ ∈ (curvatureNullity : Submodule ℝ L) := by rwa [← hV.nullity_eq]
  rw [mem_curvatureNullity_iff] at hy₀'
  have hsum : metricCurvature u v (∑ a, yi a) = ∑ a, metricCurvature u v (yi a) :=
    map_sum (metricCurvatureEndo u v) yi Finset.univ
  have hadd : metricCurvature u v (y₀ + ∑ a, yi a) =
      metricCurvature u v y₀ + metricCurvature u v (∑ a, yi a) :=
    map_add (metricCurvatureEndo u v) y₀ (∑ a, yi a)
  rw [hadd, hy₀' u v, zero_add, hsum]
  refine Submodule.sum_mem (V j) fun a _ ↦ ?_
  by_cases haj : a = j
  · subst haj
    exact hV.invariant a _ (metricCurvatureEndo_mem_metricHolonomySpan u v) (yi a) (hyi a)
  · rw [hV.metricCurvature_eq_zero_of_mem_orth (Ne.symm haj) (Ne.symm haj) hu hv (hyi a)]
    exact (V j).zero_mem

private theorem eq_zero_of_mem_of_metricCurvature_eq_zero (hV : IsVDecomposition V₀ V) {j : Fin k}
    {w : L} (hw : w ∈ V j)
    (hR : ∀ u ∈ V j, ∀ v ∈ V j, metricCurvature u v w = 0) : w = 0 := by
  have hw0 : w ∈ V₀ := by
    rw [hV.nullity_eq, mem_curvatureNullity_iff]; intro u v
    obtain ⟨u₀, ui, hu₀, hui, rfl⟩ := exists_decomp hV u
    obtain ⟨v₀, vi, hv₀, hvi, rfl⟩ := exists_decomp hV v
    have hV0L (a : L) (ha : a ∈ V₀) (b : L) : metricCurvature a b w = 0 := by
      rw [hV.nullity_eq] at ha
      exact metricCurvature_eq_zero_of_mem_curvatureNullity_left ha b w
    have hV0R (a : L) (b : L) (hb : b ∈ V₀) : metricCurvature a b w = 0 := by
      rw [hV.nullity_eq] at hb
      exact metricCurvature_eq_zero_of_mem_curvatureNullity_right hb a w
    have hsum1 (f : Fin k → L) (b : L) :
        metricCurvature (∑ a, f a) b w = ∑ a, metricCurvature (f a) b w := by
      induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
      | empty => simp [metricCurvature_def]
      | cons a s ha ih => simp only [Finset.sum_cons, metricCurvature_add_first, ih]
    have hsum2 (a : L) (f : Fin k → L) :
        metricCurvature a (∑ b, f b) w = ∑ b, metricCurvature a (f b) w := by
      have h1 : metricCurvature a (∑ b, f b) w = -metricCurvature (∑ b, f b) a w :=
        metricCurvature_swap _ _ _
      rw [h1, hsum1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [metricCurvature_swap, neg_neg]
    rw [metricCurvature_add_first, hV0L u₀ hu₀, zero_add, metricCurvature_swap,
      metricCurvature_add_first, hV0L v₀ hv₀, zero_add, ← metricCurvature_swap,
      hsum1 ui (∑ b, vi b)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hsum2 (ui a) vi]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases haj : a = j
    · subst haj
      by_cases hba : b = a
      · subst hba; exact hR (ui b) (hui b) (vi b) (hvi b)
      · exact hV.metricCurvature_eq_zero_of_mem_ne (Ne.symm hba) (hui a) (hvi b) w
    · by_cases hbj : b = j
      · subst hbj
        rw [metricCurvature_swap]
        have hba : b ≠ a := fun h ↦ haj h.symm
        have hz := hV.metricCurvature_eq_zero_of_mem_ne hba (hvi b) (hui a) w
        rw [hz, neg_zero]
      · exact hV.metricCurvature_eq_zero_of_mem_orth haj hbj (hui a) (hvi b) hw
  have hi := hV.orth_zero j w hw0 w hw
  rw [real_inner_self_eq_norm_sq] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- **Szabó relation (1):** $\nabla_{V_0} V_0 \subseteq V_0$. -/
theorem metricLeviCivita_mem_zero_of_mem_zero (hV : IsVDecomposition V₀ V) {x y : L}
    (hx : x ∈ V₀) (hy : y ∈ V₀) : metricLeviCivita x y ∈ V₀ := by
  have hx0 : x ∈ (curvatureNullity : Submodule ℝ L) := by rwa [← hV.nullity_eq]
  have hL (a b : L) : metricCurvature x a b = 0 :=
    metricCurvature_eq_zero_of_mem_curvatureNullity_left hx0 a b
  have hR (a b : L) : metricCurvature a x b = 0 :=
    metricCurvature_eq_zero_of_mem_curvatureNullity_right hx0 a b
  rw [hV.nullity_eq, mem_curvatureNullity_iff] at hy ⊢
  intro u v
  have hbi := metric_secondBianchi x u v y
  simp only [derivMetricCurvature_def, hy, metricLeviCivita_zero_right, sub_zero, zero_sub,
    add_zero, hL, hR] at hbi
  exact neg_eq_zero.mp hbi

/-- **Szabó relation (2):** $\nabla_{V_0} V_i \subseteq V_i$. -/
theorem metricLeviCivita_mem_of_mem_zero (hV : IsVDecomposition V₀ V) {i : Fin k} {x y : L}
    (hx : x ∈ V₀) (hy : y ∈ V i) : metricLeviCivita x y ∈ V i := by
  let W : Submodule ℝ L :=
    { carrier := { z ∈ V i | metricLeviCivita x z ∈ V i }
      zero_mem' := ⟨(V i).zero_mem, by simp⟩
      add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
        ⟨(V i).add_mem ha1 hb1, by rw [metricLeviCivita_add_right]; exact (V i).add_mem ha2 hb2⟩
      smul_mem' := fun c _ ⟨ha1, ha2⟩ ↦
        ⟨(V i).smul_mem c ha1, by rw [metricLeviCivita_smul_right]; exact (V i).smul_mem c ha2⟩ }
  have hx0 : x ∈ (curvatureNullity : Submodule ℝ L) := by rwa [← hV.nullity_eq]
  have hcurv_mem {u v z : L} (hu : u ∈ V i) (hv : v ∈ V i) (hz : z ∈ V i) :
      metricCurvature u v z ∈ W := by
    refine ⟨hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan u v) z hz, ?_⟩
    have hbi := metric_secondBianchi x u v z
    simp only [derivMetricCurvature_def,
      metricCurvature_eq_zero_of_mem_curvatureNullity_left hx0,
      metricCurvature_eq_zero_of_mem_curvatureNullity_right hx0,
      metricLeviCivita_zero_right, sub_zero, zero_sub] at hbi
    have h1 : metricCurvature (metricLeviCivita x u) v z ∈ V i :=
      hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) z hz
    have h2 : metricCurvature u (metricLeviCivita x v) z ∈ V i :=
      hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) z hz
    have h3 : metricCurvature u v (metricLeviCivita x z) ∈ V i :=
      hV.metricCurvature_mem_of_mem_mem hu hv _
    have h4 : metricCurvature (metricLeviCivita v x) u z ∈ V i :=
      hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) z hz
    have h5 : metricCurvature (metricLeviCivita u x) v z ∈ V i :=
      hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) z hz
    have heq : metricLeviCivita x (metricCurvature u v z) =
        metricCurvature (metricLeviCivita x u) v z +
        metricCurvature u (metricLeviCivita x v) z +
        metricCurvature u v (metricLeviCivita x z) +
        metricCurvature (metricLeviCivita v x) u z -
        metricCurvature (metricLeviCivita u x) v z := by
      rw [metricCurvature_swap v (metricLeviCivita u x)] at hbi
      rw [← sub_eq_zero]
      calc
        metricLeviCivita x (metricCurvature u v z) -
          (metricCurvature (metricLeviCivita x u) v z +
            metricCurvature u (metricLeviCivita x v) z +
            metricCurvature u v (metricLeviCivita x z) +
            metricCurvature (metricLeviCivita v x) u z -
            metricCurvature (metricLeviCivita u x) v z)
        _ = metricLeviCivita x (metricCurvature u v z) -
              metricCurvature (metricLeviCivita x u) v z -
              metricCurvature u (metricLeviCivita x v) z -
              metricCurvature u v (metricLeviCivita x z) +
              - -metricCurvature (metricLeviCivita u x) v z +
              -metricCurvature (metricLeviCivita v x) u z := by abel
        _ = 0 := hbi
    rw [heq]
    exact (V i).sub_mem ((V i).add_mem ((V i).add_mem ((V i).add_mem h1 h2) h3) h4) h5
  have hWinv : ∀ T ∈ (metricHolonomySpan : Submodule ℝ (Module.End ℝ L)), ∀ z ∈ W, T z ∈ W := by
    intro T hT z ⟨hzV, hxzV⟩
    refine ⟨hV.invariant i T hT z hzV, ?_⟩
    rw [metricHolonomySpan_def] at hT
    induction hT using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨⟨u, v⟩, rfl⟩
      simp only [metricCurvatureEndo_apply]
      have hbi := metric_secondBianchi x u v z
      simp only [derivMetricCurvature_def,
        metricCurvature_eq_zero_of_mem_curvatureNullity_left hx0,
        metricCurvature_eq_zero_of_mem_curvatureNullity_right hx0,
        metricLeviCivita_zero_right, sub_zero, zero_sub] at hbi
      have h1 : metricCurvature (metricLeviCivita x u) v z ∈ V i :=
        hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) z hzV
      have h2 : metricCurvature u (metricLeviCivita x v) z ∈ V i :=
        hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) z hzV
      have h3 : metricCurvature u v (metricLeviCivita x z) ∈ V i :=
        hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) _ hxzV
      have h4 : metricCurvature (metricLeviCivita v x) u z ∈ V i :=
        hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) z hzV
      have h5 : metricCurvature (metricLeviCivita u x) v z ∈ V i :=
        hV.invariant i _ (metricCurvatureEndo_mem_metricHolonomySpan _ _) z hzV
      have heq : metricLeviCivita x (metricCurvature u v z) =
          metricCurvature (metricLeviCivita x u) v z +
          metricCurvature u (metricLeviCivita x v) z +
          metricCurvature u v (metricLeviCivita x z) +
          metricCurvature (metricLeviCivita v x) u z -
          metricCurvature (metricLeviCivita u x) v z := by
        rw [metricCurvature_swap v (metricLeviCivita u x)] at hbi
        rw [← sub_eq_zero]
        calc
          metricLeviCivita x (metricCurvature u v z) -
            (metricCurvature (metricLeviCivita x u) v z +
              metricCurvature u (metricLeviCivita x v) z +
              metricCurvature u v (metricLeviCivita x z) +
              metricCurvature (metricLeviCivita v x) u z -
              metricCurvature (metricLeviCivita u x) v z)
          _ = metricLeviCivita x (metricCurvature u v z) -
                metricCurvature (metricLeviCivita x u) v z -
                metricCurvature u (metricLeviCivita x v) z -
                metricCurvature u v (metricLeviCivita x z) +
                - -metricCurvature (metricLeviCivita u x) v z +
                -metricCurvature (metricLeviCivita v x) u z := by abel
          _ = 0 := hbi
      rw [heq]
      exact (V i).sub_mem ((V i).add_mem ((V i).add_mem ((V i).add_mem h1 h2) h3) h4) h5
    | zero => simp
    | add _ _ _ _ ih1 ih2 =>
      simp only [LinearMap.add_apply, metricLeviCivita_add_right]
      exact (V i).add_mem ih1 ih2
    | smul c _ _ ih =>
      simp only [LinearMap.smul_apply, metricLeviCivita_smul_right]
      exact (V i).smul_mem c ih
  rcases hV.irreducible i W (fun _ hz ↦ hz.1) hWinv with hbot | heq
  · exfalso
    obtain ⟨z, hzV, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hV.nontrivial i)
    refine hz0 (hV.eq_zero_of_mem_of_metricCurvature_eq_zero hzV fun u hu v hv ↦ ?_)
    have hm := hcurv_mem hu hv hzV
    rw [hbot, Submodule.mem_bot] at hm
    exact hm
  · have hyW : y ∈ W := by rw [heq]; exact hy
    exact hyW.2

/-- **Szabó relation (3):** $\nabla_{V_i} V_i \subseteq V_0 \oplus V_i$. -/
theorem metricLeviCivita_mem_sup_zero (hV : IsVDecomposition V₀ V) {i : Fin k} {x y : L}
    (hx : x ∈ V i) (hy : y ∈ V i) : metricLeviCivita x y ∈ V₀ ⊔ V i := by
  obtain ⟨w₀, wi, hw₀, hwi, hw_eq⟩ := exists_decomp hV (metricLeviCivita x y)
  have hzero_ne (j : Fin k) (hji : j ≠ i) : wi j = 0 := by
    refine hV.eq_zero_of_mem_of_metricCurvature_eq_zero (hwi j) fun u hu v hv ↦ ?_
    have hR : metricCurvature u v (metricLeviCivita x y) = metricCurvature u v (wi j) := by
      have h0 : w₀ ∈ (curvatureNullity : Submodule ℝ L) := by rwa [← hV.nullity_eq]
      have hsum : metricCurvature u v (∑ a, wi a) = ∑ a, metricCurvature u v (wi a) :=
        map_sum (metricCurvatureEndo u v) wi Finset.univ
      have hadd : metricCurvature u v (w₀ + ∑ a, wi a) =
          metricCurvature u v w₀ + metricCurvature u v (∑ a, wi a) :=
        map_add (metricCurvatureEndo u v) w₀ (∑ a, wi a)
      rw [hw_eq, hadd, h0 u v, zero_add, hsum, Finset.sum_eq_single j]
      · intro a _ haj; exact hV.metricCurvature_eq_zero_of_mem_orth haj.symm haj.symm hu hv (hwi a)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hR]
    refine ext_inner_right ℝ fun z ↦ ?_
    have hin_Vj : metricCurvature u v (metricLeviCivita x y) ∈ V j :=
      hV.metricCurvature_mem_of_mem_mem hu hv _
    have htest (z' : L) (hz' : z' ∈ V j) :
        ⟪metricCurvature u v (metricLeviCivita x y), z'⟫ = 0 := by
      have hbi := metric_secondBianchi u v x y
      have huvy : metricCurvature u v y = 0 :=
        hV.metricCurvature_eq_zero_of_mem_orth hji hji hu hv hy
      have hvx : ∀ a, metricCurvature v x a = 0 :=
        hV.metricCurvature_eq_zero_of_mem_ne hji hv hx
      have hxu : ∀ a, metricCurvature x u a = 0 :=
        hV.metricCurvature_eq_zero_of_mem_ne hji.symm hx hu
      simp only [derivMetricCurvature_def, huvy, metricLeviCivita_zero_right, hvx, hxu,
        zero_sub, sub_zero] at hbi
      have hrel : metricCurvature u v (metricLeviCivita x y) =
          -metricCurvature ⁅u, v⁆ x y - metricCurvature ⁅x, u⁆ v y -
            metricCurvature ⁅v, x⁆ u y := by
        have h1 : metricCurvature ⁅u, v⁆ x y =
            metricCurvature (metricLeviCivita u v) x y -
              metricCurvature (metricLeviCivita v u) x y := by
          rw [← metricLeviCivita_sub_swap u v,
            show metricLeviCivita u v - metricLeviCivita v u =
              metricLeviCivita u v + (-metricLeviCivita v u) from sub_eq_add_neg _ _,
            metricCurvature_add_first]
          have hneg : metricCurvature (-metricLeviCivita v u) x y =
              -metricCurvature (metricLeviCivita v u) x y := by
            simpa using metricCurvature_smul_first (-1 : ℝ) (metricLeviCivita v u) x y
          rw [hneg, sub_eq_add_neg]
        have h2 : metricCurvature ⁅x, u⁆ v y =
            metricCurvature (metricLeviCivita x u) v y -
              metricCurvature (metricLeviCivita u x) v y := by
          rw [← metricLeviCivita_sub_swap x u,
            show metricLeviCivita x u - metricLeviCivita u x =
              metricLeviCivita x u + (-metricLeviCivita u x) from sub_eq_add_neg _ _,
            metricCurvature_add_first]
          have hneg : metricCurvature (-metricLeviCivita u x) v y =
              -metricCurvature (metricLeviCivita u x) v y := by
            simpa using metricCurvature_smul_first (-1 : ℝ) (metricLeviCivita u x) v y
          rw [hneg, sub_eq_add_neg]
        have h3 : metricCurvature ⁅v, x⁆ u y =
            metricCurvature (metricLeviCivita v x) u y -
              metricCurvature (metricLeviCivita x v) u y := by
          rw [← metricLeviCivita_sub_swap v x,
            show metricLeviCivita v x - metricLeviCivita x v =
              metricLeviCivita v x + (-metricLeviCivita x v) from sub_eq_add_neg _ _,
            metricCurvature_add_first]
          have hneg : metricCurvature (-metricLeviCivita x v) u y =
              -metricCurvature (metricLeviCivita x v) u y := by
            simpa using metricCurvature_smul_first (-1 : ℝ) (metricLeviCivita x v) u y
          rw [hneg, sub_eq_add_neg]
        rw [metricCurvature_swap v (metricLeviCivita u x),
          metricCurvature_swap x (metricLeviCivita v u),
          metricCurvature_swap u (metricLeviCivita x v)] at hbi
        rw [h1, h2, h3, ← sub_eq_zero]
        calc
          metricCurvature u v (metricLeviCivita x y) -
            (-(metricCurvature (metricLeviCivita u v) x y -
                metricCurvature (metricLeviCivita v u) x y) -
              (metricCurvature (metricLeviCivita x u) v y -
                metricCurvature (metricLeviCivita u x) v y) -
              (metricCurvature (metricLeviCivita v x) u y -
                metricCurvature (metricLeviCivita x v) u y))
          _ = -(-metricCurvature (metricLeviCivita u v) x y -
                -metricCurvature (metricLeviCivita u x) v y +
                (-metricCurvature (metricLeviCivita v x) u y -
                  -metricCurvature (metricLeviCivita v u) x y) +
                (-metricCurvature (metricLeviCivita x u) v y -
                  -metricCurvature (metricLeviCivita x v) u y -
                  metricCurvature u v (metricLeviCivita x y))) := by abel
          _ = -0 := congrArg Neg.neg hbi
          _ = 0 := neg_zero
      have ht1 : ⟪metricCurvature ⁅u, v⁆ x y, z'⟫ = 0 := by
        rw [inner_metricCurvature_swap_pairs,
          hV.metricCurvature_eq_zero_of_mem_ne hji.symm hy hz' ⁅u, v⁆, inner_zero_left]
      have ht2 : ⟪metricCurvature ⁅x, u⁆ v y, z'⟫ = 0 := by
        rw [inner_metricCurvature_swap_pairs,
          hV.metricCurvature_eq_zero_of_mem_ne hji.symm hy hz' ⁅x, u⁆, inner_zero_left]
      have ht3 : ⟪metricCurvature ⁅v, x⁆ u y, z'⟫ = 0 := by
        rw [inner_metricCurvature_swap_pairs,
          hV.metricCurvature_eq_zero_of_mem_ne hji.symm hy hz' ⁅v, x⁆, inner_zero_left]
      rw [hrel, inner_sub_left, inner_sub_left, inner_neg_left, ht1, ht2, ht3]
      ring
    obtain ⟨z₀, zi, hz₀, hzi, rfl⟩ := exists_decomp hV z
    have horth0 : ⟪metricCurvature u v (metricLeviCivita x y), z₀⟫ = 0 := by
      rw [real_inner_comm]; exact hV.orth_zero j z₀ hz₀ _ hin_Vj
    simp only [inner_add_right, inner_sum, inner_zero_left, Finset.sum_const_zero, horth0, zero_add]
    rw [Finset.sum_eq_single j]
    · exact htest (zi j) (hzi j)
    · intro a _ haj
      rw [real_inner_comm]
      exact hV.pairwise_orth haj (zi a) (hzi a) _ hin_Vj
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hw_eq, Finset.sum_eq_single i]
  · exact Submodule.add_mem_sup hw₀ (hwi i)
  · intro j _ hji; exact hzero_ne j hji
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Szabó relation (5):** $\nabla_{V_i} V_j \subseteq V_j$ for $i \ne j$. -/
theorem metricLeviCivita_mem_of_ne (hV : IsVDecomposition V₀ V) {i j : Fin k}
    (hij : i ≠ j) {x y : L} (hx : x ∈ V i) (hy : y ∈ V j) :
    metricLeviCivita x y ∈ V j := by
  obtain ⟨w₀, wl, hw₀, hwl, hw_eq⟩ := exists_decomp hV (metricLeviCivita x y)
  have hw₀_zero : w₀ = 0 := by
    have horth_Vj : ∀ z₀ ∈ V₀, ∀ z ∈ V j, ⟪metricLeviCivita x z₀, z⟫ = 0 := by
      intro z₀ hz₀ z hz
      have hz₀' : z₀ ∈ (curvatureNullity : Submodule ℝ L) := by rwa [← hV.nullity_eq]
      obtain ⟨u₀, ui, hu₀, hui, hxz_eq⟩ := exists_decomp hV (metricLeviCivita x z₀)
      have hui_zero : ui j = 0 := by
        refine hV.eq_zero_of_mem_of_metricCurvature_eq_zero (hui j) fun u hu v hv ↦ ?_
        have hR : metricCurvature u v (metricLeviCivita x z₀) = metricCurvature u v (ui j) := by
          have hu₀' : u₀ ∈ (curvatureNullity : Submodule ℝ L) := by rwa [← hV.nullity_eq]
          have hsum : metricCurvature u v (∑ a, ui a) = ∑ a, metricCurvature u v (ui a) :=
            map_sum (metricCurvatureEndo u v) ui Finset.univ
          have hadd : metricCurvature u v (u₀ + ∑ a, ui a) =
              metricCurvature u v u₀ + metricCurvature u v (∑ a, ui a) :=
            map_add (metricCurvatureEndo u v) u₀ (∑ a, ui a)
          rw [hxz_eq, hadd, hu₀' u v, zero_add, hsum, Finset.sum_eq_single j]
          · intro a _ haj
            exact hV.metricCurvature_eq_zero_of_mem_orth haj.symm haj.symm hu hv (hui a)
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [← hR]
        have hbi := metric_secondBianchi x u v z₀
        have hvx : ∀ a, metricCurvature v x a = 0 :=
          hV.metricCurvature_eq_zero_of_mem_ne hij.symm hv hx
        have hxu : ∀ a, metricCurvature x u a = 0 :=
          hV.metricCurvature_eq_zero_of_mem_ne hij hx hu
        have hz0_all (a b : L) : metricCurvature a b z₀ = 0 :=
          (mem_curvatureNullity_iff z₀).mp hz₀' a b
        simp only [derivMetricCurvature_def, metricLeviCivita_zero_right, hz0_all,
          hvx, hxu, sub_zero, zero_sub, add_zero] at hbi
        exact neg_eq_zero.mp hbi
      have hsum_ui : ⟪∑ a, ui a, z⟫ = 0 := by
        rw [real_inner_comm, inner_sum, Finset.sum_eq_single j]
        · rw [hui_zero, inner_zero_right]
        · intro a _ haj
          rw [real_inner_comm]
          exact hV.pairwise_orth haj (ui a) (hui a) z hz
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hxz_eq, inner_add_left, hV.orth_zero j u₀ hu₀ z hz, zero_add, hsum_ui]
    have hinner : ⟪metricLeviCivita x y, w₀⟫ = 0 := by
      have hsk := inner_metricLeviCivita_add x y w₀
      have horth_sk : ⟪y, metricLeviCivita x w₀⟫ = 0 := by
        rw [real_inner_comm]; exact horth_Vj w₀ hw₀ y hy
      linarith
    have hsum0 : ⟪∑ l, wl l, w₀⟫ = 0 := by
      rw [real_inner_comm, inner_sum]
      exact Finset.sum_eq_zero fun l _ ↦ hV.orth_zero l w₀ hw₀ (wl l) (hwl l)
    rw [hw_eq, inner_add_left, hsum0, add_zero, real_inner_self_eq_norm_sq] at hinner
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  have hwl_zero (l : Fin k) (hlj : l ≠ j) : wl l = 0 := by
    by_cases hli : l = i
    · subst hli
      have hinner : ⟪metricLeviCivita x y, wl l⟫ = 0 := by
        have hsk := inner_metricLeviCivita_add x y (wl l)
        have hmem := hV.metricLeviCivita_mem_sup_zero hx (hwl l)
        have horth : ⟪y, metricLeviCivita x (wl l)⟫ = 0 := by
          rw [Submodule.mem_sup] at hmem
          rcases hmem with ⟨a, ha, b, hb, hab⟩
          have ha0 : ⟪y, a⟫ = 0 := by rw [real_inner_comm]; exact hV.orth_zero j a ha y hy
          have hb0 : ⟪y, b⟫ = 0 := by rw [real_inner_comm]; exact hV.pairwise_orth hij b hb y hy
          rw [← hab, inner_add_right, ha0, hb0, add_zero]
        linarith
      have hsum_wl : ⟪∑ a, wl a, wl l⟫ = ⟪wl l, wl l⟫ := by
        rw [real_inner_comm, inner_sum, Finset.sum_eq_single l]
        · intro a _ hal
          rw [real_inner_comm]
          exact hV.pairwise_orth hal (wl a) (hwl a) (wl l) (hwl l)
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hw_eq, hw₀_zero, zero_add, hsum_wl, real_inner_self_eq_norm_sq] at hinner
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
    · refine hV.eq_zero_of_mem_of_metricCurvature_eq_zero (hwl l) fun u hu v hv ↦ ?_
      have hR : metricCurvature u v (metricLeviCivita x y) = metricCurvature u v (wl l) := by
        have hsum : metricCurvature u v (∑ a, wl a) = ∑ a, metricCurvature u v (wl a) :=
          map_sum (metricCurvatureEndo u v) wl Finset.univ
        rw [hw_eq, hw₀_zero, zero_add, hsum, Finset.sum_eq_single l]
        · intro a _ hal
          exact hV.metricCurvature_eq_zero_of_mem_orth hal.symm hal.symm hu hv (hwl a)
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [← hR]
      have hbi := metric_secondBianchi u v x y
      have huvy : metricCurvature u v y = 0 :=
        hV.metricCurvature_eq_zero_of_mem_orth hlj hlj hu hv hy
      have hvx : ∀ a, metricCurvature v x a = 0 :=
        hV.metricCurvature_eq_zero_of_mem_ne hli hv hx
      have hxu : ∀ a, metricCurvature x u a = 0 :=
        hV.metricCurvature_eq_zero_of_mem_ne (Ne.symm hli) hx hu
      simp only [derivMetricCurvature_def, huvy, metricLeviCivita_zero_right, hvx, hxu,
        zero_sub, sub_zero] at hbi
      have hrel : metricCurvature u v (metricLeviCivita x y) =
          -metricCurvature ⁅u, v⁆ x y - metricCurvature ⁅x, u⁆ v y -
            metricCurvature ⁅v, x⁆ u y := by
        have h1 : metricCurvature ⁅u, v⁆ x y =
            metricCurvature (metricLeviCivita u v) x y -
              metricCurvature (metricLeviCivita v u) x y := by
          rw [← metricLeviCivita_sub_swap u v,
            show metricLeviCivita u v - metricLeviCivita v u =
              metricLeviCivita u v + (-metricLeviCivita v u) from sub_eq_add_neg _ _,
            metricCurvature_add_first]
          have hneg : metricCurvature (-metricLeviCivita v u) x y =
              -metricCurvature (metricLeviCivita v u) x y := by
            simpa using metricCurvature_smul_first (-1 : ℝ) (metricLeviCivita v u) x y
          rw [hneg, sub_eq_add_neg]
        have h2 : metricCurvature ⁅x, u⁆ v y =
            metricCurvature (metricLeviCivita x u) v y -
              metricCurvature (metricLeviCivita u x) v y := by
          rw [← metricLeviCivita_sub_swap x u,
            show metricLeviCivita x u - metricLeviCivita u x =
              metricLeviCivita x u + (-metricLeviCivita u x) from sub_eq_add_neg _ _,
            metricCurvature_add_first]
          have hneg : metricCurvature (-metricLeviCivita u x) v y =
              -metricCurvature (metricLeviCivita u x) v y := by
            simpa using metricCurvature_smul_first (-1 : ℝ) (metricLeviCivita u x) v y
          rw [hneg, sub_eq_add_neg]
        have h3 : metricCurvature ⁅v, x⁆ u y =
            metricCurvature (metricLeviCivita v x) u y -
              metricCurvature (metricLeviCivita x v) u y := by
          rw [← metricLeviCivita_sub_swap v x,
            show metricLeviCivita v x - metricLeviCivita x v =
              metricLeviCivita v x + (-metricLeviCivita x v) from sub_eq_add_neg _ _,
            metricCurvature_add_first]
          have hneg : metricCurvature (-metricLeviCivita x v) u y =
              -metricCurvature (metricLeviCivita x v) u y := by
            simpa using metricCurvature_smul_first (-1 : ℝ) (metricLeviCivita x v) u y
          rw [hneg, sub_eq_add_neg]
        rw [metricCurvature_swap v (metricLeviCivita u x),
          metricCurvature_swap x (metricLeviCivita v u),
          metricCurvature_swap u (metricLeviCivita x v)] at hbi
        rw [h1, h2, h3, ← sub_eq_zero]
        calc
          metricCurvature u v (metricLeviCivita x y) -
            (-(metricCurvature (metricLeviCivita u v) x y -
                metricCurvature (metricLeviCivita v u) x y) -
              (metricCurvature (metricLeviCivita x u) v y -
                metricCurvature (metricLeviCivita u x) v y) -
              (metricCurvature (metricLeviCivita v x) u y -
                metricCurvature (metricLeviCivita x v) u y))
          _ = -(-metricCurvature (metricLeviCivita u v) x y -
                -metricCurvature (metricLeviCivita u x) v y +
                (-metricCurvature (metricLeviCivita v x) u y -
                  -metricCurvature (metricLeviCivita v u) x y) +
                (-metricCurvature (metricLeviCivita x u) v y -
                  -metricCurvature (metricLeviCivita x v) u y -
                  metricCurvature u v (metricLeviCivita x y))) := by abel
          _ = -0 := congrArg Neg.neg hbi
          _ = 0 := neg_zero
      have ht1 : metricCurvature ⁅u, v⁆ x y = 0 := by
        have hmem := Submodule.sub_mem (V₀ ⊔ V l) (hV.metricLeviCivita_mem_sup_zero hu hv)
          (hV.metricLeviCivita_mem_sup_zero hv hu)
        rw [metricLeviCivita_sub_swap, Submodule.mem_sup] at hmem
        rcases hmem with ⟨a, ha, b, hb, hab⟩
        rw [← hab, metricCurvature_add_first]
        have ha0 : a ∈ (curvatureNullity : Submodule ℝ L) := by rwa [← hV.nullity_eq]
        rw [metricCurvature_eq_zero_of_mem_curvatureNullity_left ha0, zero_add,
          hV.metricCurvature_eq_zero_of_mem_orth hlj hij hb hx hy]
      refine ext_inner_right ℝ fun z ↦ ?_
      have hin_Vl : metricCurvature u v (metricLeviCivita x y) ∈ V l :=
        hV.metricCurvature_mem_of_mem_mem hu hv _
      have htest (z' : L) (hz' : z' ∈ V l) :
          ⟪metricCurvature u v (metricLeviCivita x y), z'⟫ = 0 := by
        have ht2 : ⟪metricCurvature ⁅x, u⁆ v y, z'⟫ = 0 := by
          rw [inner_metricCurvature_swap_pairs,
            hV.metricCurvature_eq_zero_of_mem_ne hlj.symm hy hz' ⁅x, u⁆, inner_zero_left]
        have ht3 : ⟪metricCurvature ⁅v, x⁆ u y, z'⟫ = 0 := by
          rw [inner_metricCurvature_swap_pairs,
            hV.metricCurvature_eq_zero_of_mem_ne hlj.symm hy hz' ⁅v, x⁆, inner_zero_left]
        rw [hrel, ht1, neg_zero, zero_sub, inner_sub_left, inner_neg_left, ht2, ht3]
        ring
      obtain ⟨z₀, zi, hz₀, hzi, rfl⟩ := exists_decomp hV z
      have horth0 : ⟪metricCurvature u v (metricLeviCivita x y), z₀⟫ = 0 := by
        rw [real_inner_comm]; exact hV.orth_zero l z₀ hz₀ _ hin_Vl
      simp only [inner_add_right, inner_sum, inner_zero_left, Finset.sum_const_zero,
        horth0, zero_add]
      rw [Finset.sum_eq_single l]
      · exact htest (zi l) (hzi l)
      · intro a _ hal
        rw [real_inner_comm]
        exact hV.pairwise_orth hal (zi a) (hzi a) _ hin_Vl
      · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [hw_eq, hw₀_zero, zero_add, Finset.sum_eq_single j]
  · exact hwl j
  · intro l _ hlj; exact hwl_zero l hlj
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Szabó relation (4):** $\nabla_{V_i} V_0 \subseteq V_0 \oplus V_i$. -/
theorem metricLeviCivita_mem_sup_zero_of_mem_zero (hV : IsVDecomposition V₀ V) {i : Fin k}
    {x y : L} (hx : x ∈ V i) (hy : y ∈ V₀) :
    metricLeviCivita x y ∈ V₀ ⊔ V i := by
  obtain ⟨w₀, wj, hw₀, hwj, hw_eq⟩ := exists_decomp hV (metricLeviCivita x y)
  have hzero_ne (j : Fin k) (hji : j ≠ i) : wj j = 0 := by
    have hinner : ⟪metricLeviCivita x y, wj j⟫ = 0 := by
      have hsk := inner_metricLeviCivita_add x y (wj j)
      have hmem := hV.metricLeviCivita_mem_of_ne hji.symm hx (hwj j)
      have horth : ⟪y, metricLeviCivita x (wj j)⟫ = 0 :=
        hV.orth_zero j y hy _ hmem
      linarith
    have hsum_wj : ⟪∑ a, wj a, wj j⟫ = ⟪wj j, wj j⟫ := by
      rw [real_inner_comm, inner_sum, Finset.sum_eq_single j]
      · intro a _ haj
        rw [real_inner_comm]
        exact hV.pairwise_orth haj (wj a) (hwj a) (wj j) (hwj j)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hw_eq, inner_add_left, hV.orth_zero j w₀ hw₀ (wj j) (hwj j), zero_add,
      hsum_wj, real_inner_self_eq_norm_sq] at hinner
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  rw [hw_eq, Finset.sum_eq_single i]
  · exact Submodule.add_mem_sup hw₀ (hwj i)
  · intro j _ hji; exact hzero_ne j hji
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Involutivity of $V_0$: $[V_0, V_0] \subseteq V_0$. -/
theorem lie_mem_zero_of_mem_zero (hV : IsVDecomposition V₀ V) {x y : L}
    (hx : x ∈ V₀) (hy : y ∈ V₀) : ⁅x, y⁆ ∈ V₀ := by
  rw [← metricLeviCivita_sub_swap]
  exact V₀.sub_mem (hV.metricLeviCivita_mem_zero_of_mem_zero hx hy)
    (hV.metricLeviCivita_mem_zero_of_mem_zero hy hx)

/-- Involutivity of $V_0 \oplus V_i$:
$[V_0 \oplus V_i, V_0 \oplus V_i] \subseteq V_0 \oplus V_i$. -/
theorem lie_mem_sup_zero (hV : IsVDecomposition V₀ V) {i : Fin k} {x y : L}
    (hx : x ∈ V₀ ⊔ V i) (hy : y ∈ V₀ ⊔ V i) : ⁅x, y⁆ ∈ V₀ ⊔ V i := by
  rw [Submodule.mem_sup] at hx hy
  rcases hx with ⟨x₀, hx₀, xi, hxi, rfl⟩
  rcases hy with ⟨y₀, hy₀, yi, hyi, rfl⟩
  have hcov : metricLeviCivita (x₀ + xi) (y₀ + yi) ∈ V₀ ⊔ V i := by
    simp only [metricLeviCivita_add_left, metricLeviCivita_add_right]
    exact (V₀ ⊔ V i).add_mem
      ((V₀ ⊔ V i).add_mem
        (Submodule.mem_sup_left (hV.metricLeviCivita_mem_zero_of_mem_zero hx₀ hy₀))
        (hV.metricLeviCivita_mem_sup_zero_of_mem_zero (i := i) hxi hy₀))
      ((V₀ ⊔ V i).add_mem
        (Submodule.mem_sup_right (hV.metricLeviCivita_mem_of_mem_zero (i := i) hx₀ hyi))
        (hV.metricLeviCivita_mem_sup_zero (i := i) hxi hyi))
  have hcov' : metricLeviCivita (y₀ + yi) (x₀ + xi) ∈ V₀ ⊔ V i := by
    simp only [metricLeviCivita_add_left, metricLeviCivita_add_right]
    exact (V₀ ⊔ V i).add_mem
      ((V₀ ⊔ V i).add_mem
        (Submodule.mem_sup_left (hV.metricLeviCivita_mem_zero_of_mem_zero hy₀ hx₀))
        (hV.metricLeviCivita_mem_sup_zero_of_mem_zero (i := i) hyi hx₀))
      ((V₀ ⊔ V i).add_mem
        (Submodule.mem_sup_right (hV.metricLeviCivita_mem_of_mem_zero (i := i) hy₀ hxi))
        (hV.metricLeviCivita_mem_sup_zero (i := i) hyi hxi))
  rw [← metricLeviCivita_sub_swap]
  exact (V₀ ⊔ V i).sub_mem hcov hcov'

end IsVDecomposition


end LieAlgebra

end
