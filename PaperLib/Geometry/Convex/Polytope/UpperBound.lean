module

public import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Seidel's Asymptotic Upper Bound Theorem for Polyhedra and Polytopes

Formalization (under standard Lean axioms) of Seidel's (1995) upper bound theorem for extreme points
of finite
half-space intersections and polar dual facet bounds for finitely generated polyhedra and convex
polytopes:

- **Combinatorial Seidel envelope** (`Convex.seidelBound`):
  $\mathrm{seidelBound}(d, n) = 2 \sum_{k=0}^{\lfloor d/2 \rfloor} \binom{n}{k}$, its base values,
  monotonicity in constraint count and half-dimension, and the polynomial upper envelope
  $\mathrm{seidelBound}(d, n) \le 2 (\lfloor d/2 \rfloor + 1) \max(1, n)^{\lfloor d/2 \rfloor}$.
- **Primal half-space vertex upper bound** (`Matrix.ncard_extremePoints_halfspacePolyhedron_le`,
  `Convex.ncard_extremePoints_biInter_halfspace_le`): for any matrix $A \in \mathbb{R}^{m \times d}$
  and $b \in \mathbb{R}^m$ (bounded or unbounded, simple or degenerate), the polyhedron
  $\{x \in \mathbb{R}^d \mid A x \le b\}$ has at most $\mathrm{seidelBound}(d, |m|)$ extreme
  points, proved via dual active-basis edge directions and general-position objective orientation
  splitting.
- **Polar dual facet upper bounds** (`Convex.finite_isFacet_convexHull_add_cone`,
  `Convex.ncard_isFacet_convexHull_add_cone_le`, `Convex.ncard_isFacet_convexHull_le`): for any
  finitely generated polyhedron $P = \mathrm{conv}(V) + \mathrm{cone}(R)$ with nonempty interior in
  a finite-dimensional real inner product space $E$ (or on $\mathbb{R}^d = \mathrm{Fin}\,d \to
  \mathbb{R}$), $P$ has finitely many facets and at most
  $\mathrm{seidelBound}(\dim_{\mathbb{R}} E, |V| + |R|)$ facets (and facet-supporting half-spaces),
  together with an unconditional facet bound for convex polytopes $\mathrm{conv}(S)$ without
  requiring nonempty interior.
- **Sharpness and base witnesses**: the 1-dimensional interval $[-1, 1]$ cut out by $2$ half-spaces
  attaining $2 = \mathrm{seidelBound}(1, 2)$ extreme points, and the planar square
  `Convex.symmUnitCube 2` having $4$ extreme points and $4$ facets.

## Main declarations

- `Convex.seidelBound`, `Convex.seidelBound_def`, `Convex.seidelBound_pos`,
  `Convex.seidelBound_mono_right`, `Convex.seidelBound_mono_div`, `Convex.seidelBound_mono_left`,
  `Convex.seidelBound_le_mul_pow`
- `Matrix.ncard_extremePoints_halfspacePolyhedron_le`
- `Convex.finite_extremePoints_biInter_halfspace`,
  `Convex.ncard_extremePoints_biInter_halfspace_le`
- `Convex.finite_isFacet_convexHull_add_cone`, `Convex.ncard_isFacet_convexHull_add_cone_le`,
  `Convex.ncard_isFacet_convexHull_le`
- `Convex.finite_isFacet_convexHull_add_cone_pi`,
  `Convex.ncard_isFacet_convexHull_add_cone_pi_le`, `Convex.ncard_isFacet_convexHull_pi_le`,
  `Convex.isFacet_pi_iff_exists_dotProduct`, `Convex.ncard_dotProductFacet_convexHull_add_cone_le`,
  `Convex.ncard_facetSupportingHalfspace_convexHull_add_cone_le`
- `Convex.ncard_extremePoints_interval_fin_one`, `Convex.ncard_extremePoints_symmUnitCube_two`,
  `Convex.ncard_isFacet_symmUnitCube_two`
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace NNReal

/-! ### 1. Seidel combinatorial bound -/

namespace Convex

section SeidelBound

/-- **Seidel's upper-bound envelope** $2 \sum_{k=0}^{\lfloor d/2 \rfloor} \binom{n}{k}$, bounding
the number of extreme points of an $n$-half-space polyhedron (and, dually, the number of facets of
an $n$-generator polyhedron) in ambient dimension $d$. -/
def seidelBound (d n : ℕ) : ℕ :=
  2 * ∑ k ∈ Finset.range (d / 2 + 1), n.choose k

/-- Definitional unfolding of `Convex.seidelBound`. -/
theorem seidelBound_def (d n : ℕ) :
    seidelBound d n = 2 * ∑ k ∈ Finset.range (d / 2 + 1), n.choose k := rfl

@[simp, grind =]
theorem seidelBound_zero_left (n : ℕ) : seidelBound 0 n = 2 := by simp [seidelBound]

@[simp, grind =]
theorem seidelBound_one_left (n : ℕ) : seidelBound 1 n = 2 := by simp [seidelBound]

@[simp, grind =]
theorem seidelBound_zero_right (d : ℕ) : seidelBound d 0 = 2 := by
  rw [seidelBound_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; cases k with | zero => exact False.elim (hk0 rfl) | succ k => simp
  · exact fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- `Convex.seidelBound d n` is always at least `2` (from the `k = 0` binomial term). -/
theorem seidelBound_pos (d n : ℕ) : 2 ≤ seidelBound d n := by
  rw [seidelBound_def]
  have h1 : 1 ≤ ∑ k ∈ Finset.range (d / 2 + 1), n.choose k := by
    simpa using Finset.single_le_sum (f := fun k ↦ n.choose k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos _))
  omega

/-- `Convex.seidelBound d n` is monotone in the number of constraints/generators `n`. -/
theorem seidelBound_mono_right {d n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    seidelBound d n₁ ≤ seidelBound d n₂ :=
  Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun k _ ↦ Nat.choose_le_choose k hn)

/-- `Convex.seidelBound d n` is monotone in the half-dimension `d / 2`. -/
theorem seidelBound_mono_div {d₁ d₂ n : ℕ} (hd : d₁ / 2 ≤ d₂ / 2) :
    seidelBound d₁ n ≤ seidelBound d₂ n :=
  Nat.mul_le_mul_left 2
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hd 1)))

/-- `Convex.seidelBound d n` is monotone in the ambient dimension `d`. -/
theorem seidelBound_mono_left {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂) :
    seidelBound d₁ n ≤ seidelBound d₂ n :=
  seidelBound_mono_div (Nat.div_le_div_right hd)

private lemma choose_le_pow (m k : ℕ) : m.choose k ≤ m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc m.choose (k + 1)
        ≤ m.choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      _ = m.choose k * (m - k) := Nat.choose_succ_right_eq m k
      _ ≤ m.choose k * m := Nat.mul_le_mul_left _ (Nat.sub_le m k)
      _ ≤ m ^ k * m := Nat.mul_le_mul_right m ih
      _ = m ^ (k + 1) := (pow_succ m k).symm

/-- Polynomial upper envelope for `Convex.seidelBound`:
$\mathrm{seidelBound}(d, n) \le 2 (\lfloor d/2 \rfloor + 1) \max(1, n)^{\lfloor d/2 \rfloor}$. -/
theorem seidelBound_le_mul_pow (d n : ℕ) :
    seidelBound d n ≤ 2 * (d / 2 + 1) * (max 1 n) ^ (d / 2) := by
  rw [seidelBound_def, mul_assoc]
  refine Nat.mul_le_mul_left 2 ?_
  calc ∑ k ∈ Finset.range (d / 2 + 1), n.choose k
      ≤ ∑ _k ∈ Finset.range (d / 2 + 1), (max 1 n) ^ (d / 2) := Finset.sum_le_sum fun k hk ↦
        (Nat.choose_le_choose k (le_max_right 1 n)).trans ((choose_le_pow (max 1 n) k).trans
          (Nat.pow_le_pow_right (le_max_left 1 n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
    _ = (d / 2 + 1) * (max 1 n) ^ (d / 2) := by simp

end SeidelBound

end Convex

/-! ### 2. Primal half-space intersection vertex upper bound (Seidel 1995) -/

namespace Matrix

section SeidelPrimal

private lemma span_active_rows_eq_top {m : Type*} [Finite m] {d : ℕ}
    {A : Matrix m (Fin d) ℝ} {b : m → ℝ} {v : Fin d → ℝ}
    (hv : v ∈ (A.halfspacePolyhedron b).extremePoints ℝ) :
    Submodule.span ℝ (A '' {i : m | (A *ᵥ v) i = b i}) = ⊤ := by
  obtain ⟨-, hker⟩ := mem_extremePoints_halfspacePolyhedron_iff.mp hv
  let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (A '' {i : m | (A *ᵥ v) i = b i})
  by_contra hne
  let dotDual : (Fin d → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun w ↦
        { toFun := fun u ↦ u.1 ⬝ᵥ w
          map_add' := fun u₁ u₂ ↦ add_dotProduct u₁.1 u₂.1 w
          map_smul' := fun r u ↦ by simp [smul_dotProduct] }
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun u ↦ dotProduct_add u.1 w₁ w₂
      map_smul' := fun r w ↦ LinearMap.ext fun u ↦ by simp [dotProduct_smul] }
  have hnot_inj : ¬ Function.Injective dotDual := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hWlt : W < ⊤ := lt_top_iff_ne_top.mpr hne
    have hlt_dim := Submodule.finrank_lt_finrank_of_lt hWlt
    rw [Subspace.dual_finrank_eq] at hle; rw [finrank_top] at hlt_dim; omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
  obtain ⟨w, hw_ker, hw_ne⟩ := hnot_inj
  exact hw_ne (hker w fun i hi ↦
    LinearMap.congr_fun hw_ker ⟨A i, Submodule.subset_span ⟨i, hi, rfl⟩⟩)

private lemma exists_active_basis_finset {m : Type*} [Finite m] {d : ℕ}
    {A : Matrix m (Fin d) ℝ} {b : m → ℝ} {v : Fin d → ℝ}
    (hv : v ∈ (A.halfspacePolyhedron b).extremePoints ℝ) :
    ∃ I : Finset m, (∀ i ∈ I, (A *ᵥ v) i = b i) ∧ I.card = d ∧
      Submodule.span ℝ (Set.range fun i : I ↦ A i.1) = ⊤ := by
  classical
  obtain ⟨s, hst, -, hspan_sub, hli⟩ :=
    exists_linearIndepOn_extension (K := ℝ) (v := (A : m → Fin d → ℝ))
      (s := (∅ : Set m)) (linearIndepOn_empty ℝ _) (Set.empty_subset {i : m | (A *ᵥ v) i = b i})
  let I : Finset m := s.toFinite.toFinset
  have hIcoe : (I : Set m) = s := s.toFinite.coe_toFinset
  have hrange : (Set.range fun i : I ↦ A i.1) = A '' s := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.1, hIcoe ▸ i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, Finset.mem_coe.mp (hIcoe.symm ▸ hi)⟩, rfl⟩
  have hspan_top : Submodule.span ℝ (Set.range fun i : I ↦ A i.1) = ⊤ := by
    rw [hrange, eq_top_iff, ← span_active_rows_eq_top hv]
    exact Submodule.span_le.mpr hspan_sub
  have hli' : LinearIndependent ℝ (fun i : I ↦ A i.1) := by
    rw [← hIcoe] at hli; exact hli
  have hcard : I.card = d := by
    have hfin := Module.finrank_eq_card_basis (Module.Basis.mk hli' hspan_top.ge)
    rw [Module.finrank_fin_fun ℝ, Fintype.card_coe] at hfin; exact hfin.symm
  exact ⟨I, fun i hi ↦ hst (hIcoe ▸ hi), hcard, hspan_top⟩

private noncomputable def activeEvalEquiv {m : Type*} {d : ℕ}
    (A : Matrix m (Fin d) ℝ) (I : Finset m) (hcard : I.card = d)
    (hspan : Submodule.span ℝ (Set.range fun i : I ↦ A i.1) = ⊤) :
    (Fin d → ℝ) ≃ₗ[ℝ] (I → ℝ) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x j ↦ (A *ᵥ x) j.1
      map_add' := fun x y ↦ funext fun j ↦ by simp [mulVec_add]
      map_smul' := fun r x ↦ funext fun j ↦ by simp [mulVec_smul] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have horth : ∀ u ∈ (⊤ : Submodule ℝ (Fin d → ℝ)), u ⬝ᵥ x = 0 := by
      rw [← hspan]; intro u hu
      refine Submodule.span_induction (p := fun u _ ↦ u ⬝ᵥ x = 0) ?_ (by simp)
        (fun y z _ _ hy hz ↦ by rw [add_dotProduct, hy, hz, add_zero])
        (fun r y _ hy ↦ by rw [smul_dotProduct, hy, smul_zero]) hu
      rintro _ ⟨j, rfl⟩; exact congr_fun hx j
    ext k; simpa using horth (Pi.single k 1) Submodule.mem_top
  have hdim : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ (I → ℝ) := by
    rw [Module.finrank_fin_fun ℝ, Module.finrank_pi, Fintype.card_coe, hcard]
  exact LinearEquiv.ofBijective L
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

private lemma activeEvalEquiv_apply {m : Type*} {d : ℕ}
    (A : Matrix m (Fin d) ℝ) (I : Finset m) (hcard : I.card = d)
    (hspan : Submodule.span ℝ (Set.range fun i : I ↦ A i.1) = ⊤) (x : Fin d → ℝ) (j : I) :
    activeEvalEquiv A I hcard hspan x j = (A *ᵥ x) j.1 := rfl

private lemma exists_dotProduct_ne_zero {d : ℕ} (R : Finset (Fin d → ℝ)) (hR : ∀ r ∈ R, r ≠ 0) :
    ∃ c : Fin d → ℝ, ∀ r ∈ R, c ⬝ᵥ r ≠ 0 := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert r₀ R _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih fun r hr ↦ hR r (Finset.mem_insert_of_mem hr)
    have hr₀_ne : r₀ ≠ 0 := hR r₀ (Finset.mem_insert_self r₀ R)
    by_cases h0 : c₀ ⬝ᵥ r₀ ≠ 0
    · exact ⟨c₀, fun r hr ↦ (Finset.mem_insert.mp hr).elim (fun h ↦ h ▸ h0) (hc₀ r)⟩
    · push Not at h0
      have hself : r₀ ⬝ᵥ r₀ ≠ 0 := fun hzero ↦ hr₀_ne <| funext fun k ↦ mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (r₀ i)).mp hzero k
          (Finset.mem_univ k)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
        (insert (0 : ℝ) (R.image fun r ↦ -(c₀ ⬝ᵥ r) / (r₀ ⬝ᵥ r)))
      have ht0 : t ≠ 0 := fun h ↦ ht (by rw [h]; exact Finset.mem_insert_self 0 _)
      refine ⟨c₀ + t • r₀, fun r hr ↦ ?_⟩
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rcases Finset.mem_insert.mp hr with rfl | hrR
      · rw [h0, zero_add]; exact mul_ne_zero ht0 hself
      · intro hsum
        by_cases hrr : r₀ ⬝ᵥ r = 0
        · rw [hrr, mul_zero, add_zero] at hsum; exact hc₀ r hrR hsum
        · exact ht (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨r, hrR, by rw [div_eq_iff hrr]; linarith⟩))

private lemma card_powerset_le_half_eq {m : Type*} [Fintype m] (k : ℕ) :
    (Finset.univ.filter fun S : Finset m ↦ S.card ≤ k).card =
      ∑ j ∈ Finset.range (k + 1), (Fintype.card m).choose j := by
  classical
  have heq : (Finset.univ.filter fun S : Finset m ↦ S.card ≤ k) =
      (Finset.range (k + 1)).biUnion fun j ↦ (Finset.univ : Finset m).powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨_, hj, hS⟩ ↦ by omega⟩
  rw [heq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_powersetCard, Finset.card_univ]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro S h₁ h₂
    exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)

/-- **Seidel's primal upper bound theorem (1995)**: for any finite index type `m`, ambient dimension
`d`, matrix `A : Matrix m (Fin d) ℝ`, and vector `b : m → ℝ`, the polyhedron
`A.halfspacePolyhedron b = {x : Fin d → ℝ | A *ᵥ x ≤ b}` (bounded or unbounded, simple or
degenerate) has at most `Convex.seidelBound d (Fintype.card m)` extreme points. -/
theorem ncard_extremePoints_halfspacePolyhedron_le {m : Type*} [Fintype m] {d : ℕ}
    (A : Matrix m (Fin d) ℝ) (b : m → ℝ) :
    ((A.halfspacePolyhedron b).extremePoints ℝ).ncard ≤
      Convex.seidelBound d (Fintype.card m) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | _
  · have hsub : (A.halfspacePolyhedron b).extremePoints ℝ ⊆ {0} :=
      fun x _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim x 0)
    exact ((Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans_eq
      (Set.ncard_singleton 0)).trans (by simp)
  · let Q : Set (Fin d → ℝ) := A.halfspacePolyhedron b
    have hfin : (Q.extremePoints ℝ).Finite := A.finite_extremePoints_halfspacePolyhedron b
    let V : Finset (Fin d → ℝ) := hfin.toFinset
    have hVmem (v : V) : v.1 ∈ Q.extremePoints ℝ := hfin.mem_toFinset.mp v.2
    choose I hI_act hI_card hI_span using fun v : V ↦ exists_active_basis_finset (hVmem v)
    let Φ : ∀ v : V, (Fin d → ℝ) ≃ₗ[ℝ] (I v → ℝ) :=
      fun v ↦ activeEvalEquiv A (I v) (hI_card v) (hI_span v)
    let r : ∀ v : V, I v → (Fin d → ℝ) := fun v j ↦ (Φ v).symm (Pi.single j (-1))
    have hr_eval (v : V) (j i : I v) : (A *ᵥ r v j) i.1 = if i = j then -1 else 0 := by
      simpa [Φ, activeEvalEquiv_apply, Pi.single_apply, eq_comm] using
        congr_fun ((Φ v).apply_symm_apply (Pi.single j (-1))) i
    have hr_ne (v : V) (j : I v) : r v j ≠ 0 := fun h0 ↦ by have h := hr_eval v j j; simp [h0] at h
    have hexpand (v : V) (x : Fin d → ℝ) :
        x - v.1 = ∑ j : I v, (b j.1 - (A *ᵥ x) j.1) • r v j := by
      apply (Φ v).injective; ext i
      simp only [map_sub, map_sum, map_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      have hsum : ∑ j : I v, (b j.1 - (A *ᵥ x) j.1) * (Φ v (r v j) i) =
          -(b i.1 - (A *ᵥ x) i.1) := by
        have hstep (j : I v) : Φ v (r v j) i = if i = j then -1 else 0 := hr_eval v j i
        simp_rw [hstep, mul_ite, mul_neg_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
      rw [hsum, show Φ v x i = (A *ᵥ x) i.1 from rfl, show Φ v v.1 i = (A *ᵥ v.1) i.1 from rfl,
        hI_act v i.1 i.2]
      ring
    let AllDirs : Finset (Fin d → ℝ) :=
      Finset.univ.biUnion fun v : V ↦ Finset.univ.image fun j : I v ↦ r v j
    obtain ⟨c₀, hc₀_all⟩ := exists_dotProduct_ne_zero AllDirs fun u hu ↦ by
      obtain ⟨v, -, hu'⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu'; exact hr_ne v j
    have hc₀ (v : V) (j : I v) : c₀ ⬝ᵥ r v j ≠ 0 :=
      hc₀_all (r v j) (Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_univ v, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    let Sneg : (Fin d → ℝ) → V → Finset m := fun c v ↦
      (Finset.univ.filter fun j : I v ↦ c ⬝ᵥ r v j < 0).map (Function.Embedding.subtype _)
    have hSneg_inj (c : Fin d → ℝ) (hc : ∀ v : V, ∀ j : I v, c ⬝ᵥ r v j ≠ 0) :
        Function.Injective (Sneg c) := by
      have hstrict (v₁ v₂ : V) (hsub : Sneg c v₁ ⊆ I v₂) (hne : v₁ ≠ v₂) :
          c ⬝ᵥ v₁.1 < c ⬝ᵥ v₂.1 := by
        have hv₂Q : A *ᵥ v₂.1 ≤ b := (hVmem v₂).1
        have hdiff : c ⬝ᵥ v₂.1 - c ⬝ᵥ v₁.1 =
            ∑ j : I v₁, (b j.1 - (A *ᵥ v₂.1) j.1) * (c ⬝ᵥ r v₁ j) := by
          rw [← dotProduct_sub, hexpand v₁ v₂.1, dotProduct_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul]
        have hterm_nn (j : I v₁) : 0 ≤ (b j.1 - (A *ᵥ v₂.1) j.1) * (c ⬝ᵥ r v₁ j) := by
          by_cases hneg : c ⬝ᵥ r v₁ j < 0
          · have hj_in : j.1 ∈ I v₂ := hsub (Finset.mem_map.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩, rfl⟩)
            rw [hI_act v₂ j.1 hj_in, sub_self, zero_mul]
          · exact mul_nonneg (sub_nonneg.mpr (hv₂Q j.1)) (le_of_not_gt hneg)
        have hpos : 0 < ∑ j : I v₁, (b j.1 - (A *ᵥ v₂.1) j.1) * (c ⬝ᵥ r v₁ j) := by
          refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hterm_nn j) fun hzero ↦ ?_
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hzero.symm
          have heq_vec : v₂.1 - v₁.1 = 0 := by
            rw [hexpand v₁ v₂.1]; refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [(mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_right (hc v₁ j), zero_smul]
          exact hne (Subtype.ext (sub_eq_zero.mp heq_vec).symm)
        linarith
      intro v₁ v₂ heq; by_contra hne
      have hsub1 : Sneg c v₁ ⊆ I v₂ := by
        rw [heq]; intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx; exact j.2
      have hsub2 : Sneg c v₂ ⊆ I v₁ := by
        rw [← heq]; intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx; exact j.2
      exact lt_asymm (hstrict v₁ v₂ hsub1 hne) (hstrict v₂ v₁ hsub2 (Ne.symm hne))
    have hc₀_neg (v : V) (j : I v) : (-c₀) ⬝ᵥ r v j ≠ 0 := by
      rw [neg_dotProduct]; exact neg_ne_zero.mpr (hc₀ v j)
    have hcard_sum (v : V) : (Sneg c₀ v).card + (Sneg (-c₀) v).card = d := by
      simp only [Sneg, Finset.card_map]
      have hfilt : (Finset.univ.filter fun j : I v ↦ (-c₀) ⬝ᵥ r v j < 0) =
          Finset.univ.filter fun j : I v ↦ ¬ (c₀ ⬝ᵥ r v j < 0) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_dotProduct,
          neg_lt_zero, not_lt]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hc₀ v j).symm⟩
      rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_coe, hI_card v]
    let Small : Finset (Finset m) := Finset.univ.filter fun S : Finset m ↦ S.card ≤ d / 2
    let V₁ : Finset V := Finset.univ.filter fun v : V ↦ (Sneg c₀ v).card ≤ d / 2
    let V₂ : Finset V := Finset.univ.filter fun v : V ↦ (Sneg (-c₀) v).card ≤ d / 2
    have hcov : (Finset.univ : Finset V) ⊆ V₁ ∪ V₂ := fun v _ ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have h := hcard_sum v; simp only [Finset.mem_univ, true_and]; omega
    have hV₁_le : V₁.card ≤ Small.card :=
      Finset.card_le_card_of_injOn (Sneg c₀)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ hSneg_inj c₀ hc₀ h)
    have hV₂_le : V₂.card ≤ Small.card :=
      Finset.card_le_card_of_injOn (Sneg (-c₀))
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ hSneg_inj (-c₀) hc₀_neg h)
    rw [Set.ncard_eq_toFinset_card _ hfin, Convex.seidelBound_def,
      ← card_powerset_le_half_eq (m := m) (d / 2)]
    have hVcard : hfin.toFinset.card = (Finset.univ : Finset V).card := by simp [V]
    have hunion := (Finset.card_le_card hcov).trans (Finset.card_union_le V₁ V₂)
    dsimp only [Small] at hV₁_le hV₂_le
    omega

end SeidelPrimal

end Matrix

/-! ### 3. Coordinate-free half-space intersection bound & polar dual facet bounds -/

namespace Convex

section CoordinateFreeHalfspace

private lemma affineEquiv_image_extremePoints_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (s : Set E) :
    (e '' s).extremePoints ℝ = e '' s.extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  have hseg (a b : E) : e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma biInter_halfspace_eq_image_halfspacePolyhedron
    (s : Finset ι) (a : ι → E) (b : ι → ℝ) :
    ∃ (φ : (Fin (Module.finrank ℝ E) → ℝ) ≃ᵃ[ℝ] E)
      (A : Matrix s (Fin (Module.finrank ℝ E)) ℝ),
      (⋂ i ∈ s, {x : E | ⟪a i, x⟫ ≤ b i}) = φ '' (A.halfspacePolyhedron (fun i : s ↦ b i.1)) := by
  let B : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let φL : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ] E :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv.trans
      B.repr.symm.toLinearEquiv
  let A : Matrix s (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun (i : s) k ↦ (B.repr (a i.1)).ofLp k
  refine ⟨φL.toAffineEquiv, A, Set.ext fun x ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φL.toAffineEquiv.surjective x
  rw [φL.toAffineEquiv.injective.mem_set_image, Matrix.mem_halfspacePolyhedron_iff]
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Pi.le_def, Subtype.forall, Matrix.mulVec,
    dotProduct, A, Matrix.of_apply]
  refine forall₂_congr fun i _ ↦ ?_
  have hinner : ⟪a i, φL.toAffineEquiv u⟫ =
      ∑ k : Fin (Module.finrank ℝ E), (B.repr (a i)).ofLp k * u k := by
    change ⟪a i, φL u⟫ = _
    dsimp [φL]; rw [← B.repr.inner_map_map (a i), LinearIsometryEquiv.apply_symm_apply,
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hinner]

/-- Any finite intersection of closed half-spaces `⋂ i ∈ s, {x : E | ⟪a i, x⟫ ≤ b i}` in a
finite-dimensional real inner product space `E` has finitely many extreme points. -/
theorem finite_extremePoints_biInter_halfspace (s : Finset ι) (a : ι → E) (b : ι → ℝ) :
    ((⋂ i ∈ s, {x : E | ⟪a i, x⟫ ≤ b i}).extremePoints ℝ).Finite := by
  obtain ⟨φ, A, hEq⟩ := biInter_halfspace_eq_image_halfspacePolyhedron s a b
  rw [hEq, affineEquiv_image_extremePoints_eq φ]
  exact (A.finite_extremePoints_halfspacePolyhedron _).image φ

/-- **Coordinate-free Seidel vertex upper bound**: in any finite-dimensional real inner product
space `E`, the intersection of `s.card` closed half-spaces `⋂ i ∈ s, {x : E | ⟪a i, x⟫ ≤ b i}` has
at most `Convex.seidelBound (Module.finrank ℝ E) s.card` extreme points. -/
theorem ncard_extremePoints_biInter_halfspace_le (s : Finset ι) (a : ι → E) (b : ι → ℝ) :
    ((⋂ i ∈ s, {x : E | ⟪a i, x⟫ ≤ b i}).extremePoints ℝ).ncard ≤
      seidelBound (Module.finrank ℝ E) s.card := by
  obtain ⟨φ, A, hEq⟩ := biInter_halfspace_eq_image_halfspacePolyhedron s a b
  rw [hEq, affineEquiv_image_extremePoints_eq φ, Set.ncard_image_of_injective _ φ.injective]
  simpa [Fintype.card_coe] using A.ncard_extremePoints_halfspacePolyhedron_le (fun i : s ↦ b i.1)

end CoordinateFreeHalfspace

section PolarFacetUpperBound

section InnerProductSpace

private lemma finrank_vectorSpan_eq_finrank_of_interior_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : (interior K).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E := by
  rw [← direction_affineSpan, eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hK).symm.le.trans
    (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]

private lemma facets_eq_image_vadd {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (p₀ : E) (P : Set E) :
    {F : Set E | IsFacet P F} = (p₀ +ᵥ ·) '' {F₀ : Set E | IsFacet ((-p₀) +ᵥ P) F₀} := by
  ext F; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hF ↦ ⟨(-p₀) +ᵥ F, (isFacet_vadd (-p₀) P F).mpr hF, by simp [vadd_vadd]⟩,
    fun ⟨F₀, hF₀, hEq⟩ ↦ ?_⟩
  subst hEq; simpa [vadd_vadd] using (isFacet_vadd p₀ ((-p₀) +ᵥ P) F₀).mpr hF₀

private lemma mem_polar_vadd_convexHull_add_cone_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V R : Finset E} {p₀ : E}
    (hp₀ : p₀ ∈ convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E)) {y : E} :
    (∀ z ∈ (-p₀) +ᵥ (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E)),
      ⟪z, y⟫ ≤ 1) ↔ (∀ v ∈ V, ⟪v - p₀, y⟫ ≤ 1) ∧ (∀ r ∈ R, ⟪r, y⟫ ≤ 0) := by
  obtain ⟨x₀, hx₀V, -, -, _⟩ := Set.mem_add.mp hp₀
  obtain ⟨v₀, hv₀V⟩ := convexHull_nonempty_iff.mp ⟨x₀, hx₀V⟩
  constructor
  · intro hy; refine ⟨fun v hv ↦ ?_, fun r hr ↦ ?_⟩
    · refine hy (v - p₀) ⟨v + 0, ⟨v, subset_convexHull ℝ _ hv, 0, Submodule.zero_mem _, rfl⟩, ?_⟩
      simp [vadd_eq_add, sub_eq_add_neg, add_comm]
    · by_contra hpos; push Not at hpos
      let t : ℝ := (|⟪v₀ - p₀, y⟫| + 2) / ⟪r, y⟫
      have ht_nn : 0 ≤ t := div_nonneg (by positivity) hpos.le
      have hcr : t • r ∈ PointedCone.hull ℝ (R : Set E) :=
        Submodule.smul_mem _ (⟨t, ht_nn⟩ : ℝ≥0) (PointedCone.subset_hull hr)
      have hle := hy ((v₀ - p₀) + t • r) ⟨v₀ + t • r,
        ⟨v₀, subset_convexHull ℝ _ hv₀V, t • r, hcr, rfl⟩, by abel_nf; rfl⟩
      rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hpos.ne'] at hle
      linarith [neg_abs_le ⟪v₀ - p₀, y⟫]
  · rintro ⟨hV, hR⟩ _ ⟨_, ⟨x, hxV, c, hcR, rfl⟩, rfl⟩
    have hx_le : ⟪x - p₀, y⟫ ≤ 1 := by
      have hconv : Convex ℝ {x : E | ⟪x - p₀, y⟫ ≤ 1} := by
        rw [show {x : E | ⟪x - p₀, y⟫ ≤ 1} = {x : E | ⟪y, x⟫ ≤ 1 + ⟪p₀, y⟫} from by
          ext z; simp only [Set.mem_ofPred_eq, inner_sub_left, real_inner_comm]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
        exact (convex_Iic (1 + ⟪p₀, y⟫)).linear_preimage (innerSL ℝ y).toLinearMap
      exact convexHull_min (fun v hv ↦ hV v hv) hconv hxV
    have hc_le : ⟪c, y⟫ ≤ 0 :=
      Submodule.span_induction (p := fun c _ ↦ ⟪c, y⟫ ≤ 0) (fun r hr ↦ hR r hr) (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left]; linarith)
        (fun t a _ ha ↦ by
          change ⟪(t : ℝ) • a, y⟫ ≤ 0; rw [real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos t.2 ha) hcR
    dsimp only
    rw [show (-p₀) +ᵥ (x + c) = (x - p₀) + c by simp [vadd_eq_add]; abel, inner_add_left]; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_polar_extremePoint_of_isFacet_zero_mem_interior {P₀ : Set E}
    (h0 : (0 : E) ∈ interior P₀) :
    let Q : Set E := {y : E | ∀ z ∈ P₀, ⟪z, y⟫ ≤ 1}
    ∃ u : {F : Set E // IsFacet P₀ F} → E,
      Function.Injective u ∧ ∀ F, u F ∈ Q.extremePoints ℝ := by
  intro Q
  have hdimP₀ := finrank_vectorSpan_eq_finrank_of_interior_nonempty ⟨0, h0⟩
  have hex (F : {F : Set E // IsFacet P₀ F}) :
      ∃ u : E, F.1 = {z ∈ P₀ | ⟪z, u⟫ = 1} ∧ u ∈ Q.extremePoints ℝ := by
    have hF : IsFacet P₀ F.1 := F.2
    obtain ⟨w, hwF⟩ := (isFace_iff_exists_supportFaceSet hF.nonempty).mp hF.isFace
    obtain ⟨x₀, hx₀F⟩ := hF.nonempty
    have hx₀_supp : x₀ ∈ P₀ ∧ ∀ z ∈ P₀, ⟪z, w⟫ ≤ ⟪x₀, w⟫ := by
      rwa [hwF, mem_supportFaceSet_iff] at hx₀F
    let m : ℝ := ⟪x₀, w⟫
    have hm_pos : 0 < m := by
      have hw_ne : w ≠ 0 := fun h0w ↦ hF.ne (by rw [hwF, h0w, supportFaceSet_zero])
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
      let t : ℝ := r / (2 * (‖w‖ + 1))
      have ht : 0 < t := div_pos hr (by positivity)
      have htw : t • w ∈ P₀ := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖w‖ + 1))]
        nlinarith [norm_nonneg w]
      have hle := hx₀_supp.2 (t • w) htw; rw [real_inner_smul_left] at hle
      exact lt_of_lt_of_le (mul_pos ht (real_inner_self_pos.mpr hw_ne)) hle
    let u : E := m⁻¹ • w
    have huQ : u ∈ Q := fun z hz ↦ by
      rw [real_inner_smul_right]; exact (inv_mul_le_iff₀ hm_pos).mpr (by linarith [hx₀_supp.2 z hz])
    have hFeq : F.1 = {z ∈ P₀ | ⟪z, u⟫ = 1} := by
      ext z; rw [hwF, mem_supportFaceSet_iff]; simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun hzP₀ ↦ ⟨fun hmax ↦ ?_, fun heq y hyP₀ ↦ ?_⟩
      · rw [real_inner_smul_right, le_antisymm (hx₀_supp.2 z hzP₀) (hmax x₀ hx₀_supp.1),
          inv_mul_cancel₀ hm_pos.ne']
      · rw [real_inner_smul_right, inv_mul_eq_one₀ hm_pos.ne'] at heq
        exact heq.symm ▸ hx₀_supp.2 y hyP₀
    have hx₀_eq : ⟪x₀, u⟫ = 1 := ((Set.ext_iff.mp hFeq x₀).mp hx₀F).2
    have hspanF : Submodule.span ℝ F.1 = ⊤ := by
      have hle_span : vectorSpan ℝ F.1 ≤ Submodule.span ℝ F.1 := by
        rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
      have hx₀_not : x₀ ∉ vectorSpan ℝ F.1 := fun hx₀_vs ↦ by
        have horth : ∀ v ∈ vectorSpan ℝ F.1, ⟪v, u⟫ = 0 := fun v hv ↦ by
          rw [vectorSpan_def] at hv
          refine Submodule.span_induction (p := fun v _ ↦ ⟪v, u⟫ = 0) ?_ (by simp)
            (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
            (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
          rintro _ ⟨a, ha, b, hb, rfl⟩
          dsimp only; rw [vsub_eq_sub, inner_sub_left, ((Set.ext_iff.mp hFeq a).mp ha).2,
            ((Set.ext_iff.mp hFeq b).mp hb).2, sub_self]
        linarith [horth x₀ hx₀_vs]
      have hlt_dim := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hle_span fun hEq ↦ hx₀_not (hEq ▸ Submodule.subset_span hx₀F))
      have hle_top := Submodule.finrank_le (Submodule.span ℝ F.1)
      have hfac := hF.finrank_vectorSpan
      exact Submodule.eq_top_of_finrank_eq (by omega)
    have hu_ext : u ∈ Q.extremePoints ℝ := by
      rw [mem_extremePoints_iff_left]
      refine ⟨huQ, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
      have horth_all : ∀ w' ∈ (⊤ : Submodule ℝ E), ⟪w', y₁ - u⟫ = 0 := by
        rw [← hspanF]; intro w' hw'
        refine Submodule.span_induction (p := fun w' _ ↦ ⟪w', y₁ - u⟫ = 0) ?_ (by simp)
          (fun p q _ _ hp hq ↦ by rw [inner_add_left, hp, hq, add_zero])
          (fun r p _ hp ↦ by rw [real_inner_smul_left, hp, mul_zero]) hw'
        intro z hzF
        obtain ⟨hzP₀, hzu⟩ := (Set.ext_iff.mp hFeq z).mp hzF
        have hsum : a * ⟪z, y₁⟫ + b * ⟪z, y₂⟫ = 1 := by
          rw [← hzu, ← hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have heq1 : ⟪z, y₁⟫ = 1 := by nlinarith [hy₁ z hzP₀, hy₂ z hzP₀]
        rw [inner_sub_right, heq1, hzu, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth_all (y₁ - u) Submodule.mem_top))
    exact ⟨u, hFeq, hu_ext⟩
  choose u hu_eq hu_ext using hex
  exact ⟨u, fun F₁ F₂ h12 ↦ Subtype.ext (by rw [hu_eq F₁, hu_eq F₂, h12]), hu_ext⟩

private lemma finite_and_ncard_isFacet_convexHull_add_cone {V R : Finset E}
    (hPint :
      (interior (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E))).Nonempty) :
    let P := convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E)
    {F : Set E | IsFacet P F}.Finite ∧
      {F : Set E | IsFacet P F}.ncard ≤ seidelBound (Module.finrank ℝ E) (V.card + R.card) := by
  classical
  intro P
  obtain ⟨p₀, hp₀⟩ := hPint
  let P₀ : Set E := (-p₀) +ᵥ P
  have h0 : (0 : E) ∈ interior P₀ := by
    have h : (-p₀) +ᵥ p₀ ∈ (-p₀) +ᵥ interior P := vadd_mem_vadd_set hp₀
    rw [vadd_eq_add, neg_add_cancel] at h; rwa [interior_vadd]
  obtain ⟨u, hu_inj, hu_ext⟩ := exists_polar_extremePoint_of_isFacet_zero_mem_interior h0
  let Q : Set E := {y : E | ∀ z ∈ P₀, ⟪z, y⟫ ≤ 1}
  let a : V ⊕ R → E := Sum.elim (fun v ↦ v.1 - p₀) (fun r ↦ r.1)
  let b : V ⊕ R → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hQ_eq : Q = ⋂ i ∈ (Finset.univ : Finset (V ⊕ R)), {y : E | ⟪a i, y⟫ ≤ b i} := by
    ext y
    simp only [Q, P₀, P, mem_polar_vadd_convexHull_add_cone_iff (interior_subset hp₀),
      Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_implies, Sum.forall, Subtype.forall,
      a, b, Sum.elim_inl, Sum.elim_inr]
  have hQ_fin : (Q.extremePoints ℝ).Finite :=
    hQ_eq ▸ finite_extremePoints_biInter_halfspace Finset.univ a b
  have hQ_le : (Q.extremePoints ℝ).ncard ≤ seidelBound (Module.finrank ℝ E) (V.card + R.card) := by
    rw [hQ_eq]
    simpa [Finset.card_univ, Fintype.card_sum, Fintype.card_coe] using
      ncard_extremePoints_biInter_halfspace_le (Finset.univ : Finset (V ⊕ R)) a b
  let f : Set E → E := fun F₀ ↦ if h : IsFacet P₀ F₀ then u ⟨F₀, h⟩ else 0
  have hf_maps : Set.MapsTo f {F₀ : Set E | IsFacet P₀ F₀} (Q.extremePoints ℝ) := fun F₀ hF₀ ↦ by
    simp only [f, show IsFacet P₀ F₀ from hF₀, ↓reduceDIte]; exact hu_ext ⟨F₀, hF₀⟩
  have hf_inj : Set.InjOn f {F₀ : Set E | IsFacet P₀ F₀} := fun F₁ hF₁ F₂ hF₂ heq ↦ by
    simp only [f, show IsFacet P₀ F₁ from hF₁, show IsFacet P₀ F₂ from hF₂, ↓reduceDIte] at heq
    exact Subtype.mk.inj (hu_inj heq)
  have hvadd_inj : Function.Injective (fun F₀ : Set E ↦ p₀ +ᵥ F₀) := fun A B hAB ↦ by
    simpa [vadd_vadd] using congrArg ((-p₀) +ᵥ ·) hAB
  rw [facets_eq_image_vadd p₀ P, Set.ncard_image_of_injective _ hvadd_inj]
  exact ⟨(hQ_fin.of_injOn hf_maps hf_inj).image _,
    (Set.ncard_le_ncard_of_injOn f hf_maps hf_inj hQ_fin).trans hQ_le⟩

/-- Any finitely generated polyhedron `convexHull ℝ ↑V + PointedCone.hull ℝ ↑R` with nonempty
interior in a finite-dimensional real inner product space `E` has finitely many facets. -/
theorem finite_isFacet_convexHull_add_cone {V R : Finset E}
    (hPint :
      (interior (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E))).Nonempty) :
    {F : Set E |
      IsFacet (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E)) F}.Finite :=
  (finite_and_ncard_isFacet_convexHull_add_cone hPint).1

/-- **Polar dual Seidel facet upper bound**: in any finite-dimensional real inner product space `E`,
if `P = convexHull ℝ ↑V + PointedCone.hull ℝ ↑R` has nonempty interior, then `P` has at most
`Convex.seidelBound (Module.finrank ℝ E) (V.card + R.card)` facets. -/
theorem ncard_isFacet_convexHull_add_cone_le {V R : Finset E}
    (hPint :
      (interior (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E))).Nonempty) :
    {F : Set E |
      IsFacet (convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E)) F}.ncard ≤
        seidelBound (Module.finrank ℝ E) (V.card + R.card) :=
  (finite_and_ncard_isFacet_convexHull_add_cone hPint).2

/-- **Unconditional polytope facet upper bound**: for any finite set `S : Finset E` in a
finite-dimensional real inner product space `E` (without requiring nonempty interior), the polytope
`convexHull ℝ (S : Set E)` has at most `Convex.seidelBound (Module.finrank ℝ E) S.card` facets. -/
theorem ncard_isFacet_convexHull_le (S : Finset E) :
    {F : Set E | IsFacet (convexHull ℝ (S : Set E)) F}.ncard ≤
      seidelBound (Module.finrank ℝ E) S.card := by
  classical
  let P : Set E := convexHull ℝ (S : Set E)
  let W : Submodule ℝ E := vectorSpan ℝ P
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with hk0 | hk_pos
  · have hemp : {F : Set E | IsFacet P F} = ∅ := by
      ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hF; have hdim := hF.finrank_vectorSpan
      change Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ W at hdim; omega
    rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  · have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hW0 : W = ⊥ := by simp [W, P, h]
      rw [hW0, finrank_bot] at hk_pos; omega
    obtain ⟨s₀, hs₀S⟩ := hSne
    have hs₀P : s₀ ∈ P := subset_convexHull ℝ (S : Set E) hs₀S
    let P₀ : Set E := (-s₀) +ᵥ P
    have hsubW : ∀ s ∈ S, s - s₀ ∈ W := fun s hs ↦
      vsub_mem_vectorSpan ℝ (subset_convexHull ℝ (S : Set E) hs) hs₀P
    let SW : Finset W := S.attach.image fun s ↦ ⟨s.1 - s₀, hsubW s.1 s.2⟩
    have hSW_card : SW.card ≤ S.card := Finset.card_image_le.trans (by simp)
    let PW : Set W := convexHull ℝ (SW : Set W)
    have himg_SW : W.subtype '' (SW : Set W) = (-s₀) +ᵥ (S : Set E) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨s, -, hsy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rw [← hsy]; exact ⟨s.1, s.2, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨⟨s - s₀, hsubW s hs⟩, Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
        simp [vadd_eq_add, sub_eq_add_neg, add_comm]
    have himg_PW : W.subtype '' PW = P₀ := by
      change W.subtype '' convexHull ℝ (SW : Set W) = (-s₀) +ᵥ convexHull ℝ (S : Set E)
      rw [LinearMap.image_convexHull, himg_SW, convexHull_vadd]
    have hP₀_sub_W : P₀ ⊆ (W : Set E) := by rw [← himg_PW]; rintro _ ⟨x, -, rfl⟩; exact x.2
    have h0_mem_PW : (0 : W) ∈ PW := subset_convexHull ℝ (SW : Set W) <| Finset.mem_coe.mpr <|
      Finset.mem_image.mpr ⟨⟨s₀, hs₀S⟩, Finset.mem_attach _ _, by ext; simp⟩
    have hvs_map (A : Set W) : (vectorSpan ℝ A).map W.subtype = vectorSpan ℝ (W.subtype '' A) := by
      rw [← direction_affineSpan, ← direction_affineSpan,
        show W.subtype '' A = W.subtype.toAffineMap '' A from rfl,
        ← AffineSubspace.map_span, AffineSubspace.map_direction]; rfl
    have hPW_int : (interior PW).Nonempty := by
      have hvs_vadd : vectorSpan ℝ P₀ = W := by
        dsimp [P₀, W]; rw [vectorSpan_def, vectorSpan_def]; congr 1; ext v; constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a, ha, b, hb, by simp [vadd_eq_add]⟩
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact ⟨-s₀ +ᵥ a, vadd_mem_vadd_set ha, -s₀ +ᵥ b, vadd_mem_vadd_set hb,
            by simp [vadd_eq_add]⟩
      have hmap : (vectorSpan ℝ PW).map W.subtype = LinearMap.range W.subtype := by
        rw [hvs_map, himg_PW, Submodule.range_subtype, hvs_vadd]
      have hdir_top : (affineSpan ℝ PW).direction = ⊤ := by
        rw [direction_affineSpan, eq_top_iff]; intro x _
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ LinearMap.mem_range_self _ x)
        exact W.subtype_injective hyx ▸ hy
      exact (convex_convexHull ℝ (SW : Set W)).interior_nonempty_iff_affineSpan_eq_top.mpr
        ((AffineSubspace.direction_eq_top_iff_of_nonempty
          ⟨0, subset_affineSpan ℝ _ h0_mem_PW⟩).mp hdir_top)
    have hPW_add_zero :
        convexHull ℝ (SW : Set W) + (PointedCone.hull ℝ ((∅ : Finset W) : Set W) : Set W) = PW := by
      have hcone0 : (PointedCone.hull ℝ ((∅ : Finset W) : Set W) : Set W) = {0} := by
        ext x; simp only [Finset.coe_empty, SetLike.mem_coe, Set.mem_singleton_iff]
        change x ∈ Submodule.span ℝ≥0 (∅ : Set W) ↔ x = 0; simp
      rw [hcone0]; ext x; simp [PW]
    have hPW_int' : (interior (convexHull ℝ (SW : Set W) +
        (PointedCone.hull ℝ ((∅ : Finset W) : Set W) : Set W))).Nonempty := by rwa [hPW_add_zero]
    obtain ⟨hPW_fin, hPW_bound⟩ := finite_and_ncard_isFacet_convexHull_add_cone hPW_int'
    rw [hPW_add_zero] at hPW_fin hPW_bound
    rw [Finset.card_empty, add_zero] at hPW_bound
    let pre : Set E → Set W := fun F ↦ W.subtype ⁻¹' F
    have hpre_img {F : Set E} (hFsub : F ⊆ P₀) : W.subtype '' (pre F) = F :=
      Set.image_preimage_eq_of_subset
        (by rw [Submodule.coe_subtype, Subtype.range_coe]; exact hFsub.trans hP₀_sub_W)
    have hpre_maps : Set.MapsTo pre {F : Set E | IsFacet P₀ F} {G : Set W | IsFacet PW G} := by
      intro F hF
      rw [Set.mem_ofPred_eq, isFacet_iff_finrank_vectorSpan]
      have hF_img : W.subtype '' (pre F) = F := hpre_img hF.isFace.subset
      obtain ⟨x, hxF⟩ := hF.nonempty
      have hface_W : IsFace PW (pre F) := by
        intro _
        obtain ⟨l, hl⟩ := hF.isFace ⟨x, hxF⟩
        refine ⟨l.comp W.subtypeL, Set.ext fun z ↦ ?_⟩
        have hz := Set.ext_iff.mp hl z.1
        simp only [pre, Set.mem_preimage, Submodule.coe_subtype, Set.mem_ofPred_eq,
          ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL] at hz ⊢
        rw [hz, ← himg_PW]
        exact ⟨fun ⟨⟨y, hy, hyz⟩, hmax⟩ ↦
            ⟨Subtype.ext hyz ▸ hy, fun q hq ↦ hmax q.1 (Set.mem_image_of_mem W.subtype hq)⟩,
          fun ⟨hzPW, hmax⟩ ↦ ⟨Set.mem_image_of_mem W.subtype hzPW,
            fun _ ⟨q, hq, hqw⟩ ↦ hqw ▸ hmax q hq⟩⟩
      have hdim_F : Module.finrank ℝ (vectorSpan ℝ (pre F)) = Module.finrank ℝ (vectorSpan ℝ F) :=
        by rw [← W.finrank_map_subtype_eq, hvs_map, hF_img]
      have hdim_P : Module.finrank ℝ (vectorSpan ℝ PW) = Module.finrank ℝ (vectorSpan ℝ P₀) := by
        rw [← W.finrank_map_subtype_eq, hvs_map, himg_PW]
      exact ⟨hface_W, ⟨⟨x, hP₀_sub_W (hF.isFace.subset hxF)⟩, hxF⟩,
        by rw [hdim_F, hdim_P]; exact hF.finrank_vectorSpan⟩
    have hpre_inj : Set.InjOn pre {F : Set E | IsFacet P₀ F} := fun F₁ hF₁ F₂ hF₂ heq ↦ by
      rw [← hpre_img hF₁.isFace.subset, ← hpre_img hF₂.isFace.subset, heq]
    have hvadd_inj : Function.Injective (fun F₀ : Set E ↦ s₀ +ᵥ F₀) := fun A B hAB ↦ by
      simpa [vadd_vadd] using congrArg ((-s₀) +ᵥ ·) hAB
    rw [facets_eq_image_vadd s₀ P, Set.ncard_image_of_injective _ hvadd_inj]
    exact (Set.ncard_le_ncard_of_injOn pre hpre_maps hpre_inj hPW_fin).trans
      (hPW_bound.trans ((seidelBound_mono_right hSW_card).trans
        (seidelBound_mono_left (Submodule.finrank_le W))))

end InnerProductSpace

section CoordinateSpacePi

private lemma image_pointedCone_hull_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (s : Set E) :
    e '' (PointedCone.hull ℝ s : Set E) = (PointedCone.hull ℝ (e '' s) : Set F) := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y; rw [e.injective.mem_set_image]
  change x ∈ Submodule.span ℝ≥0 s ↔ e x ∈ Submodule.span ℝ≥0 (e '' s)
  refine ⟨fun hx ↦ Submodule.span_induction (p := fun x _ ↦ e x ∈ Submodule.span ℝ≥0 (e '' s))
      (fun z hz ↦ Submodule.subset_span ⟨z, hz, rfl⟩) (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun t a _ ha ↦ by
        change e ((t : ℝ) • a) ∈ Submodule.span ℝ≥0 (e '' s)
        rw [map_smul]; exact Submodule.smul_mem _ t ha) hx,
    fun hy ↦ ?_⟩
  have hback : ∀ w ∈ Submodule.span ℝ≥0 (e '' s), e.symm w ∈ Submodule.span ℝ≥0 s := fun w hw ↦
    Submodule.span_induction (p := fun w _ ↦ e.symm w ∈ Submodule.span ℝ≥0 s)
      (by rintro _ ⟨z, hz, rfl⟩; simpa using Submodule.subset_span hz) (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun t a _ ha ↦ by
        change e.symm ((t : ℝ) • a) ∈ Submodule.span ℝ≥0 s
        rw [map_smul]; exact Submodule.smul_mem _ t ha) hw
  simpa using hback (e x) hy

private lemma facets_eq_image_symm_continuousLinearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (e : E ≃L[ℝ] F) (P : Set E) :
    {Q : Set E | IsFacet P Q} = (Set.image e.symm) '' {G : Set F | IsFacet (e '' P) G} := by
  ext Q; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hQ ↦ ⟨e '' Q,
      (isFacet_image_continuousAffineEquiv e.toContinuousAffineEquiv P Q).mpr hQ, by ext x; simp⟩,
    fun ⟨G, hG, hEq⟩ ↦ ?_⟩
  subst hEq
  have h := (isFacet_image_continuousAffineEquiv e.symm.toContinuousAffineEquiv (e '' P) G).mpr hG
  change IsFacet (e.symm '' (e '' P)) (e.symm '' G) at h
  rwa [show e.symm '' (e '' P) = P by ext x; simp] at h

private lemma finite_and_ncard_isFacet_convexHull_add_cone_pi {d : ℕ} {V R : Finset (Fin d → ℝ)}
    (hPint : (interior (convexHull ℝ (V : Set (Fin d → ℝ)) +
      (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ)))).Nonempty) :
    let P := convexHull ℝ (V : Set (Fin d → ℝ)) +
      (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ))
    {F : Set (Fin d → ℝ) | IsFacet P F}.Finite ∧
      {F : Set (Fin d → ℝ) | IsFacet P F}.ncard ≤ seidelBound d (V.card + R.card) := by
  classical
  intro P
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let V' : Finset (EuclideanSpace ℝ (Fin d)) := V.image e
  let R' : Finset (EuclideanSpace ℝ (Fin d)) := R.image e
  have hconv : e '' convexHull ℝ (V : Set (Fin d → ℝ)) =
      convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin d))) := by
    change (e.toLinearEquiv.toLinearMap : _ → _) '' convexHull ℝ (V : Set _) = _
    rw [LinearMap.image_convexHull]; simp [V']
  have hcone : e '' (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) =
      (PointedCone.hull ℝ (R' : Set (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    change (e.toLinearEquiv : _ → _) '' (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set _) = _
    rw [image_pointedCone_hull_linearEquiv]; simp [R']
  have himgP : e '' P = convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin d))) +
      (PointedCone.hull ℝ (R' : Set (EuclideanSpace ℝ (Fin d))) : Set _) := by
    dsimp [P]; rw [Set.image_add, hconv, hcone]
  have hint_eq : interior (e '' P) = e '' interior P := (e.toHomeomorph.image_interior P).symm
  have hint' : (interior (convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin d))) +
      (PointedCone.hull ℝ (R' : Set (EuclideanSpace ℝ (Fin d))) : Set _))).Nonempty := by
    rw [← himgP, hint_eq]; exact hPint.image e
  obtain ⟨hfin', hle'⟩ := finite_and_ncard_isFacet_convexHull_add_cone hint'
  rw [← himgP] at hfin' hle'
  rw [finrank_euclideanSpace_fin] at hle'
  rw [facets_eq_image_symm_continuousLinearEquiv e P,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr e.symm.injective)]
  exact ⟨hfin'.image _, hle'.trans
    (seidelBound_mono_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le))⟩

/-- Coordinate-space specialization of `Convex.finite_isFacet_convexHull_add_cone` on
`Fin d → ℝ`: if `P = convexHull ℝ ↑V + PointedCone.hull ℝ ↑R` has nonempty interior, then `P` has
finitely many facets. -/
theorem finite_isFacet_convexHull_add_cone_pi {d : ℕ} {V R : Finset (Fin d → ℝ)}
    (hPint : (interior (convexHull ℝ (V : Set (Fin d → ℝ)) +
      (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ)))).Nonempty) :
    {F : Set (Fin d → ℝ) | IsFacet (convexHull ℝ (V : Set (Fin d → ℝ)) +
      (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ))) F}.Finite :=
  (finite_and_ncard_isFacet_convexHull_add_cone_pi hPint).1

/-- Coordinate-space specialization of `Convex.ncard_isFacet_convexHull_add_cone_le` on
`Fin d → ℝ`: if `P = convexHull ℝ ↑V + PointedCone.hull ℝ ↑R` has nonempty interior, then `P` has
at most `Convex.seidelBound d (V.card + R.card)` facets. -/
theorem ncard_isFacet_convexHull_add_cone_pi_le {d : ℕ} {V R : Finset (Fin d → ℝ)}
    (hPint : (interior (convexHull ℝ (V : Set (Fin d → ℝ)) +
      (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ)))).Nonempty) :
    {F : Set (Fin d → ℝ) | IsFacet (convexHull ℝ (V : Set (Fin d → ℝ)) +
      (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ))) F}.ncard ≤
        seidelBound d (V.card + R.card) :=
  (finite_and_ncard_isFacet_convexHull_add_cone_pi hPint).2

/-- Unconditional coordinate-space polytope facet upper bound on `Fin d → ℝ`: for any
`S : Finset (Fin d → ℝ)`, `convexHull ℝ (S : Set (Fin d → ℝ))` has at most
`Convex.seidelBound d S.card` facets. -/
theorem ncard_isFacet_convexHull_pi_le {d : ℕ} (S : Finset (Fin d → ℝ)) :
    {F : Set (Fin d → ℝ) | IsFacet (convexHull ℝ (S : Set (Fin d → ℝ))) F}.ncard ≤
      seidelBound d S.card := by
  classical
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let P : Set (Fin d → ℝ) := convexHull ℝ (S : Set (Fin d → ℝ))
  have himgP : e '' P = convexHull ℝ ((S.image e : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
    change (e.toLinearEquiv.toLinearMap : _ → _) '' convexHull ℝ (S : Set _) = _
    rw [LinearMap.image_convexHull]; simp
  rw [facets_eq_image_symm_continuousLinearEquiv e P,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr e.symm.injective), himgP]
  exact (ncard_isFacet_convexHull_le (S.image e)).trans
    (by rw [finrank_euclideanSpace_fin]; exact seidelBound_mono_right Finset.card_image_le)

private def negDotStrongDual {d : ℕ} (w : Fin d → ℝ) : StrongDual ℝ (Fin d → ℝ) :=
  ∑ i : Fin d, (-w i) • ContinuousLinearMap.proj i

private lemma negDotStrongDual_apply {d : ℕ} (w z : Fin d → ℝ) :
    negDotStrongDual w z = -(w ⬝ᵥ z) := by
  simp [negDotStrongDual, dotProduct, Finset.sum_neg_distrib]

/-- Dot-product characterization of `Convex.IsFacet` on `Fin d → ℝ`: a subset `F` is a facet of
`P ⊆ Fin d → ℝ` if and only if `F` is nonempty, has codimension one in `vectorSpan ℝ P`, and is
cut out from `P` by a valid supporting half-space `{z | c ≤ w ⬝ᵥ z}` with `w ≠ 0`. -/
theorem isFacet_pi_iff_exists_dotProduct {d : ℕ} {P F : Set (Fin d → ℝ)} :
    IsFacet P F ↔ F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P) ∧
      ∃ (w : Fin d → ℝ) (c : ℝ), w ≠ 0 ∧ (∀ z ∈ P, c ≤ w ⬝ᵥ z) ∧ F = {z ∈ P | w ⬝ᵥ z = c} := by
  rw [isFacet_iff_finrank_vectorSpan]
  refine ⟨fun ⟨hFace, hne, hdim⟩ ↦ ⟨hne, hdim, ?_⟩,
    fun ⟨hne, hdim, w, c, _, hvalid, hFeq⟩ ↦ ⟨?_, hne, hdim⟩⟩
  · obtain ⟨l, hl⟩ := hFace hne
    obtain ⟨x₀, hx₀F⟩ := hne
    let w : Fin d → ℝ := fun i ↦ -l (Pi.single i 1)
    have hlw (z : Fin d → ℝ) : w ⬝ᵥ z = -l z := by
      conv_rhs => rw [pi_eq_sum_univ' z]
      simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul, mul_comm, mul_neg,
        Finset.sum_neg_distrib]
    have hx₀_pair : x₀ ∈ P ∧ ∀ y ∈ P, l y ≤ l x₀ := by rwa [hl] at hx₀F
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hl0 (z : Fin d → ℝ) : l z = 0 := by
        have h := hlw z; rw [hw0, zero_dotProduct] at h; linarith
      have hFP : F = P := by rw [hl]; ext z; simp [hl0]
      rw [hFP] at hdim; omega
    refine ⟨w, w ⬝ᵥ x₀, hw_ne, fun y hyP ↦ by linarith [hx₀_pair.2 y hyP, hlw y, hlw x₀], ?_⟩
    rw [hl]; ext z; simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hzP ↦
      ⟨fun hmax ↦ by linarith [hx₀_pair.2 z hzP, hmax x₀ hx₀_pair.1, hlw z, hlw x₀],
       fun hzc y hyP ↦ by linarith [hx₀_pair.2 y hyP, hlw z, hlw y, hlw x₀]⟩
  · intro _
    obtain ⟨x₀, hx₀F⟩ := hne
    have hx₀_eq : x₀ ∈ P ∧ w ⬝ᵥ x₀ = c := by rwa [hFeq] at hx₀F
    refine ⟨negDotStrongDual w, ?_⟩
    rw [hFeq]; ext z; simp only [Set.mem_ofPred_eq, negDotStrongDual_apply, neg_le_neg_iff]
    exact and_congr_right fun hzP ↦
      ⟨fun hzc y hyP ↦ hzc ▸ hvalid y hyP,
       fun hmin ↦ le_antisymm (hx₀_eq.2 ▸ hmin x₀ hx₀_eq.1) (hvalid z hzP)⟩

/-- Direct Seidel upper bound for half-space-defined facets in `Fin d → ℝ`: for
`P = convexHull ℝ ↑V + PointedCone.hull ℝ ↑R` with nonempty interior, the collection of nonempty
codimension-one subsets `F = {z ∈ P | w ⬝ᵥ z = c}` (`w ≠ 0`, `∀ z ∈ P, c ≤ w ⬝ᵥ z`) has
cardinality at most `Convex.seidelBound d (V.card + R.card)`. -/
theorem ncard_dotProductFacet_convexHull_add_cone_le {d : ℕ} {V R : Finset (Fin d → ℝ)}
    {P : Set (Fin d → ℝ)}
    (hP : P = convexHull ℝ (V : Set (Fin d → ℝ)) +
      (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (hPint : (interior P).Nonempty) :
    {F : Set (Fin d → ℝ) | F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P) ∧
      ∃ (w : Fin d → ℝ) (c : ℝ), w ≠ 0 ∧ (∀ z ∈ P, c ≤ w ⬝ᵥ z) ∧
        F = {z ∈ P | w ⬝ᵥ z = c}}.ncard ≤
      seidelBound d (V.card + R.card) := by
  have heq : {F : Set (Fin d → ℝ) | F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ P) ∧
      ∃ (w : Fin d → ℝ) (c : ℝ), w ≠ 0 ∧ (∀ z ∈ P, c ≤ w ⬝ᵥ z) ∧
        F = {z ∈ P | w ⬝ᵥ z = c}} = {F : Set (Fin d → ℝ) | IsFacet P F} :=
    Set.ext fun _ ↦ isFacet_pi_iff_exists_dotProduct.symm
  rw [heq]; subst hP; exact ncard_isFacet_convexHull_add_cone_pi_le hPint

private lemma frontier_setOf_le_dotProduct {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) (c : ℝ) :
    frontier {z : Fin d → ℝ | c ≤ w ⬝ᵥ z} = {z : Fin d → ℝ | w ⬝ᵥ z = c} := by
  have hl_ne : negDotStrongDual w ≠ 0 := fun hl0 ↦ hw <| funext fun i ↦ by
    have h := DFunLike.congr_fun hl0 (Pi.single i 1)
    rw [negDotStrongDual_apply, zero_apply, neg_eq_zero, dotProduct_single, mul_one] at h
    exact h
  have hset : {z : Fin d → ℝ | c ≤ w ⬝ᵥ z} = (negDotStrongDual w).supportingHalfspace (-c) := by
    ext z; simp [ContinuousLinearMap.mem_supportingHalfspace_iff, negDotStrongDual_apply]
  rw [hset, (negDotStrongDual w).frontier_supportingHalfspace hl_ne (-c)]
  ext z; simp only [Set.mem_ofPred_eq, negDotStrongDual_apply, neg_inj]

/-- Direct Seidel upper bound for **facet-supporting half-spaces** $\mathcal{H}(P)$ in `Fin d → ℝ`:
for `P = convexHull ℝ ↑V + PointedCone.hull ℝ ↑R` with nonempty interior, the set of half-spaces
`H = {z : Fin d → ℝ | c ≤ w ⬝ᵥ z}` (`w ≠ 0`, `P ⊆ H`) whose boundary `P ∩ {z | w ⬝ᵥ z = c}` is a
facet of `P` has cardinality at most `Convex.seidelBound d (V.card + R.card)`. -/
theorem ncard_facetSupportingHalfspace_convexHull_add_cone_le {d : ℕ} {V R : Finset (Fin d → ℝ)}
    {P : Set (Fin d → ℝ)}
    (hP : P = convexHull ℝ (V : Set (Fin d → ℝ)) +
      (PointedCone.hull ℝ (R : Set (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (hPint : (interior P).Nonempty) :
    {H : Set (Fin d → ℝ) | ∃ (w : Fin d → ℝ) (c : ℝ),
      w ≠ 0 ∧ P ⊆ H ∧ H = {z : Fin d → ℝ | c ≤ w ⬝ᵥ z} ∧
        IsFacet P {z ∈ P | w ⬝ᵥ z = c}}.ncard ≤
      seidelBound d (V.card + R.card) := by
  let HS : Set (Set (Fin d → ℝ)) := {H : Set (Fin d → ℝ) | ∃ (w : Fin d → ℝ) (c : ℝ),
    w ≠ 0 ∧ P ⊆ H ∧ H = {z : Fin d → ℝ | c ≤ w ⬝ᵥ z} ∧ IsFacet P {z ∈ P | w ⬝ᵥ z = c}}
  let bd : Set (Fin d → ℝ) → Set (Fin d → ℝ) := fun H ↦ P ∩ frontier H
  have hbd_eq {H w c} (hw : w ≠ 0) (hH : H = {z : Fin d → ℝ | c ≤ w ⬝ᵥ z}) :
      bd H = {z ∈ P | w ⬝ᵥ z = c} := by dsimp [bd]; rw [hH, frontier_setOf_le_dotProduct hw c]; rfl
  have hmaps : Set.MapsTo bd HS {F : Set (Fin d → ℝ) | IsFacet P F} := by
    rintro H ⟨w, c, hw, -, hH, hF⟩; rw [Set.mem_ofPred_eq, hbd_eq hw hH]; exact hF
  have hinj : Set.InjOn bd HS := by
    rintro H₁ ⟨w₁, c₁, hw₁, hPH₁, hH₁, hF₁⟩ H₂ ⟨w₂, c₂, hw₂, hPH₂, hH₂, _⟩ hbd12
    let F : Set (Fin d → ℝ) := {z ∈ P | w₁ ⬝ᵥ z = c₁}
    have hF2 : F = {z ∈ P | w₂ ⬝ᵥ z = c₂} :=
      show {z ∈ P | w₁ ⬝ᵥ z = c₁} = {z ∈ P | w₂ ⬝ᵥ z = c₂} by
        rw [← hbd_eq hw₁ hH₁, hbd12, hbd_eq hw₂ hH₂]
    obtain ⟨x₀, hx₀F⟩ := hF₁.nonempty; obtain ⟨p₀, hp₀⟩ := hPint
    let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
    have he_inner (u v : Fin d → ℝ) : ⟪e u, e v⟫ = u ⬝ᵥ v := by
      simp [e, PiLp.inner_apply, dotProduct, mul_comm]
    have hFe_fac : IsFacet (e '' P) (e '' F) :=
      (isFacet_image_continuousAffineEquiv e.toContinuousAffineEquiv P F).mpr hF₁
    have hint_eq : interior (e '' P) = e '' interior P := (e.toHomeomorph.image_interior P).symm
    have hint_e : (interior (e '' P)).Nonempty := by
      rw [hint_eq]; exact ⟨e p₀, Set.mem_image_of_mem e hp₀⟩
    have hdim_P : Module.finrank ℝ (vectorSpan ℝ (e '' P)) = d := by
      rw [finrank_vectorSpan_eq_finrank_of_interior_nonempty hint_e, finrank_euclideanSpace_fin]
    have hdim_orth : Module.finrank ℝ (vectorSpan ℝ (e '' F))ᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ (e '' F))
      have hfac := hFe_fac.finrank_vectorSpan; rw [finrank_euclideanSpace_fin] at hsum; omega
    have horth_mem {w : Fin d → ℝ} {c : ℝ} (hFw : F = {z ∈ P | w ⬝ᵥ z = c}) :
        e w ∈ (vectorSpan ℝ (e '' F))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hv; rw [vectorSpan_def] at hv
      refine Submodule.span_induction (p := fun v _ ↦ ⟪v, e w⟫ = 0) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; dsimp only
      rw [vsub_eq_sub, ← map_sub, real_inner_comm, he_inner, dotProduct_sub,
        ((Set.ext_iff.mp hFw a).mp ha).2, ((Set.ext_iff.mp hFw b).mp hb).2, sub_self]
    have hew₁_ne : e w₁ ≠ 0 := fun h0 ↦ hw₁ (e.injective (by simpa using h0))
    have hspan_orth : Submodule.span ℝ {e w₁} = (vectorSpan ℝ (e '' F))ᗮ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (horth_mem rfl)))
        (by rw [finrank_span_singleton hew₁_ne, hdim_orth])
    obtain ⟨t, ht_eq⟩ := Submodule.mem_span_singleton.mp (hspan_orth.symm ▸ horth_mem hF2)
    have hw₂_eq : w₂ = t • w₁ := e.injective (by rw [map_smul, ht_eq])
    have hstrict {w : Fin d → ℝ} {c : ℝ} (hw : w ≠ 0)
        (hPH : P ⊆ {z : Fin d → ℝ | c ≤ w ⬝ᵥ z}) (hFw : F = {z ∈ P | w ⬝ᵥ z = c}) :
        0 < w ⬝ᵥ (p₀ - x₀) := by
      have hcont : Continuous (fun s : ℝ ↦ p₀ - s • w) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have htend : Tendsto (fun s : ℝ ↦ p₀ - s • w) (𝓝[>] (0 : ℝ)) (𝓝 p₀) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨s, hs_pos, hsP⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (htend.eventually (mem_interior_iff_mem_nhds.mp hp₀))).exists
      have hle := hPH hsP
      simp only [Set.mem_ofPred_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hle
      have hww : 0 < w ⬝ᵥ w := by
        rw [← he_inner]; exact real_inner_self_pos.mpr fun h0 ↦ hw (e.injective (by simpa using h0))
      rw [dotProduct_sub, ((Set.ext_iff.mp hFw x₀).mp hx₀F).2]; nlinarith
    have h1 := hstrict hw₁ (hH₁ ▸ hPH₁) rfl
    have h2 := hstrict hw₂ (hH₂ ▸ hPH₂) hF2
    rw [hw₂_eq, smul_dotProduct, smul_eq_mul] at h2
    have ht_pos : 0 < t := pos_of_mul_pos_left h2 h1.le
    have hc₂_eq : c₂ = t * c₁ := by
      rw [← ((Set.ext_iff.mp hF2 x₀).mp hx₀F).2, hw₂_eq, smul_dotProduct, smul_eq_mul, hx₀F.2]
    rw [hH₁, hH₂, hw₂_eq, hc₂_eq]; ext z
    simp only [Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul, mul_le_mul_iff_right₀ ht_pos]
  have hfin_fac : {F : Set (Fin d → ℝ) | IsFacet P F}.Finite := by
    subst hP; exact finite_isFacet_convexHull_add_cone_pi hPint
  refine (Set.ncard_le_ncard_of_injOn bd hmaps hinj hfin_fac).trans ?_
  subst hP; exact ncard_isFacet_convexHull_add_cone_pi_le hPint

end CoordinateSpacePi

end PolarFacetUpperBound

/-! ### 4. Sharpness and concrete base witnesses -/

section Witnesses

/-- **Sharpness witness in dimension `d = 1`**: the closed interval `[-1, 1] ⊂ Fin 1 → ℝ` cut out
by the `2` half-spaces `x 0 ≤ 1` and `-x 0 ≤ 1` achieves exact equality
`ncard = 2 = Convex.seidelBound 1 2` in `Matrix.ncard_extremePoints_halfspacePolyhedron_le`. -/
theorem ncard_extremePoints_interval_fin_one :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    A.halfspacePolyhedron b = {x : Fin 1 → ℝ | -1 ≤ x 0 ∧ x 0 ≤ 1} ∧
      ((A.halfspacePolyhedron b).extremePoints ℝ).ncard = 2 ∧
      seidelBound 1 (Fintype.card (Fin 2)) = 2 := by
  intro A b
  have hpoly : A.halfspacePolyhedron b = {x : Fin 1 → ℝ | -1 ≤ x 0 ∧ x 0 ≤ 1} := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext x; rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Fin.forall_fin_two]
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, A, b, Matrix.of_apply, ↓reduceIte, h10, one_mul, neg_one_mul,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
  have hext_pos : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ (A.halfspacePolyhedron b).extremePoints ℝ := by
    rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    refine ⟨by rw [hpoly]; simp, fun w hw ↦ funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    simpa [A, Matrix.mulVec, dotProduct] using hw 0 (by simp [A, b, Matrix.mulVec, dotProduct])
  have hext_neg : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ (A.halfspacePolyhedron b).extremePoints ℝ := by
    rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    refine ⟨by rw [hpoly]; simp, fun w hw ↦ funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    simpa [A, Matrix.mulVec, dotProduct] using hw 1 (by simp [A, b, Matrix.mulVec, dotProduct])
  have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ (fun _ : Fin 1 ↦ (-1 : ℝ)) := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  have hge : 2 ≤ ((A.halfspacePolyhedron b).extremePoints ℝ).ncard := by
    have hsub : ({(fun _ : Fin 1 ↦ (1 : ℝ)), (fun _ : Fin 1 ↦ (-1 : ℝ))} : Set (Fin 1 → ℝ)) ⊆
        (A.halfspacePolyhedron b).extremePoints ℝ :=
      fun _ hx ↦ hx.elim (fun h ↦ h ▸ hext_pos) (fun h ↦ h ▸ hext_neg)
    simpa [Set.ncard_pair hne] using
      Set.ncard_le_ncard hsub (A.finite_extremePoints_halfspacePolyhedron b)
  have hsb : seidelBound 1 (Fintype.card (Fin 2)) = 2 := by simp
  exact ⟨hpoly, le_antisymm ((A.ncard_extremePoints_halfspacePolyhedron_le b).trans_eq hsb) hge,
    hsb⟩

private def squareCorner (f : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if f i then (1 : ℝ) else -1

private lemma squareCorner_injective : Function.Injective squareCorner := fun f₁ f₂ heq ↦ by
  ext i; have hi : (squareCorner f₁) i = (squareCorner f₂) i := by rw [heq]
  dsimp [squareCorner] at hi
  cases h1 : f₁ i <;> cases h2 : f₂ i <;> simp [h1, h2] at hi ⊢ <;> norm_num at hi

private lemma symmUnitCube_two_eq_convexHull_squareCorner :
    symmUnitCube 2 = convexHull ℝ (Set.range squareCorner) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ (isConvexBody_symmUnitCube 2).convex)
  · rw [mem_symmUnitCube_iff] at hx
    have hx0 := abs_le.mp (hx 0); have hx1 := abs_le.mp (hx 1)
    let t₀ : ℝ := (x 0 + 1) / 2; let t₁ : ℝ := (x 1 + 1) / 2
    let w : (Fin 2 → Bool) → ℝ := fun f ↦
      (if f 0 then t₀ else 1 - t₀) * (if f 1 then t₁ else 1 - t₁)
    have hw_nn (f : Fin 2 → Bool) : 0 ≤ w f := by
      dsimp [w, t₀, t₁]; refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
    have hw_sum : ∑ f : Fin 2 → Bool, w f = 1 := by
      rw [huniv]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; dsimp [w]; ring
    have hcomb : ∑ f : Fin 2 → Bool, w f • squareCorner f = x := by
      ext i; rw [huniv]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; fin_cases i <;> simp [w, squareCorner, t₀, t₁] <;> ring
    rw [← hcomb]
    exact (convex_convexHull ℝ _).sum_mem (fun f _ ↦ hw_nn f) hw_sum
      fun f _ ↦ subset_convexHull ℝ _ (Set.mem_range_self f)
  · rintro _ ⟨f, rfl⟩; rw [mem_symmUnitCube_iff]; intro i
    dsimp [squareCorner]; split_ifs <;> norm_num

/-- **Planar square vertex witness**: the symmetric unit square `Convex.symmUnitCube 2` in
`EuclideanSpace ℝ (Fin 2)` has `4` extreme points. -/
theorem ncard_extremePoints_symmUnitCube_two :
    ((symmUnitCube 2).extremePoints ℝ).ncard = 4 := by
  have hrange_sub : Set.range squareCorner ⊆ (symmUnitCube 2).extremePoints ℝ := by
    rintro _ ⟨f, rfl⟩; rw [mem_extremePoints_iff_left]
    refine ⟨symmUnitCube_two_eq_convexHull_squareCorner ▸
      subset_convexHull ℝ _ (Set.mem_range_self f), fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    rw [mem_symmUnitCube_iff] at hx hy; ext i
    have hi : a * x i + b * y i = squareCorner f i := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hcomb
    have hxi := abs_le.mp (hx i); have hyi := abs_le.mp (hy i)
    dsimp [squareCorner] at hi ⊢; split_ifs at hi ⊢ <;> nlinarith
  have hext_eq : (symmUnitCube 2).extremePoints ℝ = Set.range squareCorner :=
    Subset.antisymm (by nth_rw 1 [symmUnitCube_two_eq_convexHull_squareCorner]; exact
      extremePoints_convexHull_subset) hrange_sub
  rw [hext_eq, Set.ncard_range_of_injective squareCorner_injective, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- **Planar square facet witness**: the symmetric unit square `Convex.symmUnitCube 2` in
`EuclideanSpace ℝ (Fin 2)` has `4` facets. -/
theorem ncard_isFacet_symmUnitCube_two :
    {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFacet (symmUnitCube 2) F}.ncard = 4 := by
  let P : Set (EuclideanSpace ℝ (Fin 2)) := symmUnitCube 2
  have hP : IsPolytope P := isSimplePolytope_symmUnitCube_two.isPolytope
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior P :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans
      (closedBall_subset_symmUnitCube 2), Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  let P' : Set (EuclideanSpace ℝ (Fin 2)) := InnerProductSpace.oneSidedPolar P
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![((x 0 + x 1) / 2), ((x 0 - x 1) / 2)]
      invFun := fun y ↦ WithLp.toLp 2 ![(y 0 + y 1), (y 0 - y 1)]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hTP : T.toAffineEquiv '' P = P' := by
    ext y; obtain ⟨x, rfl⟩ := T.toAffineEquiv.surjective y
    rw [T.toAffineEquiv.injective.mem_set_image]
    change x ∈ P ↔ T x ∈ P'
    rw [mem_symmUnitCube_iff, InnerProductSpace.mem_oneSidedPolar]
    constructor
    · intro hx z hz; rw [mem_symmUnitCube_iff] at hz
      have hz0 := abs_le.mp (hz 0); have hz1 := abs_le.mp (hz 1)
      have hinner : ⟪z, T x⟫ = x 0 * ((z 0 + z 1) / 2) + x 1 * ((z 0 - z 1) / 2) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [T]; ring
      rw [hinner]
      have ha : |(z 0 + z 1) / 2| + |(z 0 - z 1) / 2| ≤ 1 := by
        rcases abs_cases ((z 0 + z 1) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases ((z 0 - z 1) / 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
      calc x 0 * ((z 0 + z 1) / 2) + x 1 * ((z 0 - z 1) / 2)
          ≤ |x 0 * ((z 0 + z 1) / 2)| + |x 1 * ((z 0 - z 1) / 2)| :=
            add_le_add (le_abs_self _) (le_abs_self _)
        _ = |x 0| * |(z 0 + z 1) / 2| + |x 1| * |(z 0 - z 1) / 2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |(z 0 + z 1) / 2| + 1 * |(z 0 - z 1) / 2| :=
            add_le_add (mul_le_mul_of_nonneg_right (hx 0) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (hx 1) (abs_nonneg _))
        _ ≤ 1 := by linarith
    · intro hy i
      have hmem_c (s₀ s₁ : ℝ) (hs₀ : |s₀| ≤ 1) (hs₁ : |s₁| ≤ 1) :
          WithLp.toLp 2 ![s₀, s₁] ∈ P := by
        rw [mem_symmUnitCube_iff]; intro j; fin_cases j <;> simpa
      have hpp := hy _ (hmem_c 1 1 (by norm_num) (by norm_num))
      have hnn := hy _ (hmem_c (-1) (-1) (by norm_num) (by norm_num))
      have hpn := hy _ (hmem_c 1 (-1) (by norm_num) (by norm_num))
      have hnp := hy _ (hmem_c (-1) 1 (by norm_num) (by norm_num))
      simp [PiLp.inner_apply, Fin.sum_univ_two, T] at hpp hnn hpn hnp
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        refine abs_le.mpr ⟨by linarith, by linarith⟩
  have hbij : {F : Set (EuclideanSpace ℝ (Fin 2)) | IsFacet P F} =
      (fun w ↦ dualFace P {w}) '' (P'.extremePoints ℝ) := by
    ext F; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hF ↦ ?_, fun ⟨w, hw_ext, hEq⟩ ↦ ?_⟩
    · obtain ⟨w, hw_ext, hw_eq⟩ :=
        exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF
      exact ⟨w, hw_ext, by rw [← hw_eq, dualFace_dualFace_of_zero_mem_interior hP h0 hF.isFace]⟩
    · subst hEq; have hfac := isFacet_dualFace_singleton_of_mem_extremePoints hP'_poly h0' hw_ext
      rwa [hP''] at hfac
  have hinj : Set.InjOn (fun w ↦ dualFace P {w}) (P'.extremePoints ℝ) := by
    intro w₁ hw₁ w₂ hw₂ heq; dsimp only at heq
    have hf₁ : IsFace P' {w₁} :=
      (hP'_poly.isFace_iff_isExtreme (convex_singleton w₁)).mpr (isExtreme_singleton.mpr hw₁)
    have hf₂ : IsFace P' {w₂} :=
      (hP'_poly.isFace_iff_isExtreme (convex_singleton w₂)).mpr (isExtreme_singleton.mpr hw₂)
    have h1 := dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hf₁
    have h2 := dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hf₂
    rw [hP''] at h1 h2
    exact Set.singleton_eq_singleton_iff.mp (h1.symm.trans (by rw [heq]; exact h2))
  rw [hbij, hinj.ncard_image, ← hTP, affineEquiv_image_extremePoints_eq T.toAffineEquiv,
    Set.ncard_image_of_injective _ T.toAffineEquiv.injective]
  exact ncard_extremePoints_symmUnitCube_two

end Witnesses

end Convex
