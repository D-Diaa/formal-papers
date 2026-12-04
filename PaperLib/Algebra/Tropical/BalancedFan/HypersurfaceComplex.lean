module

public import PaperLib.Algebra.Tropical.Hypersurface.Configuration
public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Algebra.Tropical.Hypersurface.EdgeHyperplane
public import PaperLib.Algebra.Tropical.RecessionFan

import PaperLib.Algebra.Tropical.BalancedFan.RationalCone

/-!
# Tropical Hypersurface Cone Complexes and Pure Recession Covering

This module bundles zero-coefficient normal cell cones
(`TropicalPolynomial.zeroNormalCellPointedCone`) as H-polyhedral `PointedCone`s, constructs the
zero-coefficient tropical hypersurface cone complex (`TropicalPolynomial.hypersurfaceComplex`) in
$\mathbb{R}^n$, characterizes its nonemptiness, pure dimension $n - 1$, codimension $1$, and
support, and proves unconditional pure recession covering of $\mathcal{F}_A$
(`TropicalPolynomial.isPureRecessionCoveringComplex_hypersurfaceComplex`).

## Main declarations

- `TropicalPolynomial.zeroNormalCellPointedCone`,
  `TropicalPolynomial.isHPolyhedral_zeroNormalCellPointedCone`,
  `TropicalPolynomial.coneSpan_zeroNormalCellPointedCone_le_edgeHyperplane`,
  `TropicalPolynomial.coneDim_zeroNormalCellPointedCone_le`
- `TropicalPolynomial.hypersurfaceComplex`,
  `TropicalPolynomial.exists_mem_cones_hypersurfaceComplex_of_mem_normalCellCone`,
  `TropicalPolynomial.cones_hypersurfaceComplex_nonempty_iff`,
  `TropicalPolynomial.isPureComplex_hypersurfaceComplex`,
  `TropicalPolynomial.complexDim_hypersurfaceComplex`,
  `TropicalPolynomial.complexCodim_hypersurfaceComplex`
- `TropicalPolynomial.support_hypersurfaceComplex`,
  `TropicalPolynomial.support_hypersurfaceComplex_of_injective`,
  `TropicalPolynomial.support_hypersurfaceComplex_add_span_singleton_eq_univ_of_notMem`,
  `TropicalPolynomial.isPureRecessionCoveringComplex_hypersurfaceComplex`
-/

@[expose] public section

namespace TropicalPolynomial

open scoped Pointwise

variable {n m : ℕ}

private lemma exists_notMem_edgeHyperplane (A : Fin m → Fin n → ℝ) :
    ∃ v : Fin n → ℝ,
      ∀ j₁ j₂ : Fin m, A j₁ ≠ A j₂ → v ∉ edgeHyperplane A j₁ j₂ := by
  classical
  let P : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ A p.1 ≠ A p.2
  have hP : ∀ p ∈ P,
      ¬ ((⊤ : Submodule ℝ (Fin n → ℝ)) ≤ edgeHyperplane A p.1 p.2) := by
    intro p hp htop
    have hdim := finrank_edgeHyperplane_add_one (Finset.mem_filter.mp hp).2
    have hle := Submodule.finrank_mono htop
    rw [finrank_top, Module.finrank_fin_fun] at hle; omega
  obtain ⟨v, -, hv⟩ := Submodule.exists_mem_and_forall_notMem P hP
  exact ⟨v, fun j₁ j₂ hne ↦
    hv (j₁, j₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)⟩

/-- Zero-coefficient normal cell cone $C_{A,0}(S)$ bundled as a
`PointedCone ℝ (Fin n → ℝ)`. -/
def zeroNormalCellPointedCone (A : Fin m → Fin n → ℝ) (S : Set (Fin m)) :
    PointedCone ℝ (Fin n → ℝ) where
  carrier := normalCellCone A 0 S
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' {x y} hx hy j hj r := by
    have h1 := hx j hj r; have h2 := hy j hj r
    simp only [Pi.zero_apply, zero_add, dotProduct_add] at h1 h2 ⊢; linarith
  smul_mem' c {x} hx j hj r := by
    have h1 := mul_le_mul_of_nonneg_left (hx j hj r) c.2
    simp only [Pi.zero_apply, zero_add] at h1
    simpa only [Pi.zero_apply, zero_add, ← Nonneg.coe_smul, dotProduct_smul, smul_eq_mul] using h1

/-- The underlying set of `zeroNormalCellPointedCone A S` is `normalCellCone A 0 S`. -/
@[simp, grind =]
lemma coe_zeroNormalCellPointedCone (A : Fin m → Fin n → ℝ) (S : Set (Fin m)) :
    (zeroNormalCellPointedCone A S : Set (Fin n → ℝ)) = normalCellCone A 0 S := rfl

/-- Membership in `zeroNormalCellPointedCone A S` coincides with membership in
`normalCellCone A 0 S`. -/
@[simp, grind =] lemma mem_zeroNormalCellPointedCone_iff {A : Fin m → Fin n → ℝ}
    {S : Set (Fin m)} {x : Fin n → ℝ} :
    x ∈ zeroNormalCellPointedCone A S ↔ x ∈ normalCellCone A 0 S := Iff.rfl

/-- Every zero-coefficient normal cell cone $C_{A,0}(S)$ is H-polyhedral. -/
theorem isHPolyhedral_zeroNormalCellPointedCone (A : Fin m → Fin n → ℝ) (S : Set (Fin m)) :
    (zeroNormalCellPointedCone A S).IsHPolyhedral := by
  classical
  rw [PointedCone.isHPolyhedral_iff_exists_finset_dotProduct]
  let U : Finset (Fin n → ℝ) :=
    ((Finset.univ.filter (· ∈ S)) ×ˢ Finset.univ).image
      fun p : Fin m × Fin m ↦ A p.1 - A p.2
  refine ⟨U, fun x ↦ ?_⟩
  simp only [mem_zeroNormalCellPointedCone_iff, mem_normalCellCone_iff, isTropMaximizer_iff,
    Pi.zero_apply, zero_add, U, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true, Prod.exists, forall_exists_index, and_imp]
  exact ⟨fun hx u j r hj h_eq ↦ by rw [← h_eq, sub_dotProduct]; linarith [hx j hj r],
    fun hx j hj r ↦ by
      have hjr := hx (A j - A r) j r hj rfl; rw [sub_dotProduct] at hjr; linarith⟩

/-- The linear span of `zeroNormalCellPointedCone A {j₁, j₂}` lies inside the edge hyperplane
`edgeHyperplane A j₁ j₂`. -/
lemma coneSpan_zeroNormalCellPointedCone_le_edgeHyperplane (A : Fin m → Fin n → ℝ)
    (j₁ j₂ : Fin m) :
    (zeroNormalCellPointedCone A {j₁, j₂}).coneSpan ≤ edgeHyperplane A j₁ j₂ := by
  refine Submodule.span_le.mpr fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_edgeHyperplane_iff]
  rw [SetLike.mem_coe, mem_zeroNormalCellPointedCone_iff, mem_normalCellCone_iff] at hx
  simpa using dotProduct_sub_eq_of_isTropMaximizer
    (hx j₂ (Set.mem_insert_of_mem _ rfl)) (hx j₁ (Set.mem_insert _ _))

/-- Whenever $A_{j_1} \ne A_{j_2}$, the cone `zeroNormalCellPointedCone A {j₁, j₂}` has dimension
at most $n - 1$. -/
lemma coneDim_zeroNormalCellPointedCone_le {A : Fin m → Fin n → ℝ} {j₁ j₂ : Fin m}
    (h : A j₁ ≠ A j₂) : (zeroNormalCellPointedCone A {j₁, j₂}).coneDim ≤ n - 1 := by
  have hle :=
    Submodule.finrank_mono (coneSpan_zeroNormalCellPointedCone_le_edgeHyperplane A j₁ j₂)
  have h1 := finrank_edgeHyperplane_add_one h
  rw [PointedCone.coneDim_def]; omega

private lemma exists_sup_tie {A : Fin m → Fin n → ℝ} {M : Finset (Fin m)} {jpos : Fin m}
    {v w : Fin n → ℝ} (hS : (M.filter fun r ↦ A r ≠ A jpos).Nonempty)
    (hdv : ∀ r ∈ M.filter (fun r ↦ A r ≠ A jpos), 0 < dotProduct (A jpos - A r) v) :
    ∃ (t : ℝ) (r₀ : Fin m), r₀ ∈ M ∧ A r₀ ≠ A jpos ∧
      (∀ r ∈ M, dotProduct (A r) (w + t • v) ≤ dotProduct (A jpos) (w + t • v)) ∧
      dotProduct (A r₀) (w + t • v) = dotProduct (A jpos) (w + t • v) := by
  classical
  let S := M.filter fun r ↦ A r ≠ A jpos
  let f : Fin m → ℝ := fun r ↦ dotProduct (A r - A jpos) w / dotProduct (A jpos - A r) v
  let t : ℝ := S.sup' hS f
  obtain ⟨r₀, hr₀S, hr₀_eq⟩ := Finset.exists_mem_eq_sup' hS f
  rcases Finset.mem_filter.mp hr₀S with ⟨hr₀M, hr₀_ne⟩
  refine ⟨t, r₀, hr₀M, hr₀_ne, fun r hrM ↦ ?_, ?_⟩
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hr_eq : A r = A jpos
    · rw [hr_eq]
    · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hrM, hr_eq⟩
      have hdiv_le : f r ≤ t := Finset.le_sup' f hrS
      have hmul := (div_le_iff₀ (hdv r hrS)).mp hdiv_le
      rw [sub_dotProduct, sub_dotProduct] at hmul; linarith
  · have hmul : dotProduct (A r₀ - A jpos) w = t * dotProduct (A jpos - A r₀) v := by
      have ht : t = f r₀ := hr₀_eq
      rw [ht, div_mul_cancel₀ _ (ne_of_gt (hdv r₀ hr₀S))]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [sub_dotProduct, sub_dotProduct] at hmul; linarith

private lemma one_le_of_ne_vec {u v : Fin n → ℝ} (h : u ≠ v) : 1 ≤ n := by
  by_contra h0; have hn : n = 0 := by omega
  subst hn; exact h (Subsingleton.elim u v)

/-- Tropical hypersurface cone complex $\mathcal{F}_A$ of $A : \mathrm{Fin}\,m \to \mathbb{R}^n$,
with unit-weight facets $C_{A,0}(\{j_1, j_2\})$ ranging over pairs with $A_{j_1} \ne A_{j_2}$ and
$\dim(C_{A,0}(\{j_1, j_2\})) = n - 1$. -/
noncomputable def hypersurfaceComplex (A : Fin m → Fin n → ℝ) : WeightedConeComplex n where
  cones := by
    classical
    exact ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
      A p.1 ≠ A p.2 ∧ (zeroNormalCellPointedCone A {p.1, p.2}).coneDim = n - 1).image
        fun p ↦ zeroNormalCellPointedCone A {p.1, p.2}
  weight := fun _ ↦ 1

/-- Membership characterization for the facets of `hypersurfaceComplex A`. -/
@[simp, grind =] lemma mem_cones_hypersurfaceComplex_iff {A : Fin m → Fin n → ℝ}
    {C : PointedCone ℝ (Fin n → ℝ)} :
    C ∈ (hypersurfaceComplex A).cones ↔
      ∃ j₁ j₂ : Fin m, A j₁ ≠ A j₂ ∧
        (zeroNormalCellPointedCone A {j₁, j₂}).coneDim = n - 1 ∧
        zeroNormalCellPointedCone A {j₁, j₂} = C := by
  classical
  simp only [hypersurfaceComplex, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨j₁, j₂, ⟨h₁, h₂⟩, h₃⟩ ↦ ⟨j₁, j₂, h₁, h₂, h₃⟩,
    fun ⟨j₁, j₂, h₁, h₂, h₃⟩ ↦ ⟨j₁, j₂, ⟨h₁, h₂⟩, h₃⟩⟩

/-- Every cone has weight $1$ in `hypersurfaceComplex A`. -/
@[simp, grind =] lemma weight_hypersurfaceComplex (A : Fin m → Fin n → ℝ)
    (C : PointedCone ℝ (Fin n → ℝ)) : (hypersurfaceComplex A).weight C = 1 := rfl

/-- Every point $u \in C_{A,0}(\{k_1, k_2\})$ with $A_{k_1} \ne A_{k_2}$ lies in an
$(n - 1)$-dimensional facet of `hypersurfaceComplex A`. -/
theorem exists_mem_cones_hypersurfaceComplex_of_mem_normalCellCone
    {A : Fin m → Fin n → ℝ} {k₁ k₂ : Fin m} (hk : A k₁ ≠ A k₂) {u : Fin n → ℝ}
    (hu : u ∈ normalCellCone A 0 {k₁, k₂}) :
    ∃ C ∈ (hypersurfaceComplex A).cones, u ∈ C := by
  classical
  have hn1 : 1 ≤ n := one_le_of_ne_vec hk
  obtain ⟨v, hv⟩ := exists_notMem_edgeHyperplane A
  let B : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦
    A p.1 ≠ A p.2 ∧ (zeroNormalCellPointedCone A {p.1, p.2}).coneDim < n - 1
  let W : Fin m × Fin m → Submodule ℝ (Fin n → ℝ) :=
    fun p ↦ (zeroNormalCellPointedCone A {p.1, p.2}).coneSpan ⊔ Submodule.span ℝ {v}
  have hB_proper : ∀ p ∈ B, ¬ ((⊤ : Submodule ℝ (Fin n → ℝ)) ≤ W p) := by
    intro p hp htop
    have hlt := (Finset.mem_filter.mp hp).2.2
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (zeroNormalCellPointedCone A {p.1, p.2}).coneSpan (Submodule.span ℝ {v})
    have hspan_v : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Fin n → ℝ))) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({v} : Set (Fin n → ℝ))
    have hle := Submodule.finrank_mono htop
    dsimp only [W] at hle
    rw [finrank_top, Module.finrank_fin_fun] at hle
    rw [← PointedCone.coneDim_def] at hgrass; omega
  obtain ⟨w, -, hw⟩ := Submodule.exists_mem_and_forall_notMem B hB_proper
  let Mu : Finset (Fin m) := Finset.univ.filter fun j ↦ IsTropMaximizer A 0 u j
  have hk₁M : k₁ ∈ Mu :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu k₁ (Set.mem_insert _ _)⟩
  have hk₂M : k₂ ∈ Mu :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu k₂ (Set.mem_insert_of_mem _ rfl)⟩
  obtain ⟨jpos, hjposM, hjpos_max⟩ :=
    Mu.exists_max_image (fun j ↦ dotProduct (A j) v) ⟨k₁, hk₁M⟩
  let Su : Finset (Fin m) := Mu.filter fun j ↦ A j ≠ A jpos
  have hSu : Su.Nonempty := by
    by_cases h1 : A k₁ = A jpos
    · exact ⟨k₂, Finset.mem_filter.mpr ⟨hk₂M, fun h2 ↦ hk (h1.trans h2.symm)⟩⟩
    · exact ⟨k₁, Finset.mem_filter.mpr ⟨hk₁M, h1⟩⟩
  have hdv_pos : ∀ j ∈ Su, 0 < dotProduct (A jpos - A j) v := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjM, hj_ne⟩
    have hle := hjpos_max j hjM
    have hne0 : dotProduct (A jpos - A j) v ≠ 0 :=
      by simpa [mem_edgeHyperplane_iff] using hv jpos j hj_ne.symm
    rw [sub_dotProduct] at hne0 ⊢
    exact lt_of_le_of_ne (by linarith) (Ne.symm hne0)
  obtain ⟨cStar, j₀, hj₀M, hj₀_ne, hy_le, hy_j₀⟩ := exists_sup_tie (w := w) hSu hdv_pos
  have hjpos_max_u := (Finset.mem_filter.mp hjposM).2
  have hj₀_max_u := (Finset.mem_filter.mp hj₀M).2
  have hu_mem : u ∈ zeroNormalCellPointedCone A {jpos, j₀} := fun j hj ↦
    (Set.mem_insert_iff.mp hj).elim (fun h ↦ h ▸ hjpos_max_u)
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hj₀_max_u)
  refine ⟨zeroNormalCellPointedCone A {jpos, j₀},
    mem_cones_hypersurfaceComplex_iff.mpr ⟨jpos, j₀, hj₀_ne.symm, ?_, rfl⟩, hu_mem⟩
  have hdim_le := coneDim_zeroNormalCellPointedCone_le hj₀_ne.symm
  by_contra hdim_ne
  have hpB : (jpos, j₀) ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hj₀_ne.symm, lt_of_le_of_ne hdim_le hdim_ne⟩
  let y : Fin n → ℝ := w + cStar • v
  let Uinact : Finset (Fin m) := Finset.univ.filter fun r ↦ r ∉ Mu
  have hgap_pos : ∀ r ∈ Uinact, 0 < dotProduct (A jpos - A r) u := fun r hr ↦ by
    have hr_not : ¬ IsTropMaximizer A 0 u r := fun hrm ↦
      (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩)
    have hle : dotProduct (A r) u ≤ dotProduct (A jpos) u := by simpa using hjpos_max_u r
    have hne_u : dotProduct (A r) u ≠ dotProduct (A jpos) u := fun heq ↦ hr_not fun s ↦ by
      have hs := hjpos_max_u s; simp only [Pi.zero_apply, zero_add] at hs ⊢; linarith
    rw [sub_dotProduct]; exact lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hne_u.symm).symm
  let stepBound : Fin m → ℝ :=
    fun r ↦ dotProduct (A jpos - A r) u / (|dotProduct (A r - A jpos) y| + 1)
  let ε : ℝ := if hU : Uinact.Nonempty then Uinact.inf' hU stepBound else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]; split_ifs with hU
    · exact (Finset.lt_inf'_iff hU).mpr fun r hr ↦ div_pos (hgap_pos r hr) (by positivity)
    · exact zero_lt_one
  have hjpos_pert : IsTropMaximizer A 0 (u + ε • y) jpos := by
    intro r
    simp only [Pi.zero_apply, zero_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hrM : r ∈ Mu
    · have h1 := hjpos_max_u r; have h2 := (Finset.mem_filter.mp hrM).2 jpos
      simp only [Pi.zero_apply, zero_add] at h1 h2
      have hu_eq : dotProduct (A r) u = dotProduct (A jpos) u := by linarith
      nlinarith [hy_le r hrM]
    · have hrU : r ∈ Uinact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrM⟩
      have hε_le : ε ≤ stepBound r := by
        dsimp [ε]; split_ifs with hU
        · exact Finset.inf'_le stepBound hrU
        · exact absurd ⟨r, hrU⟩ hU
      have hden_pos : 0 < |dotProduct (A r - A jpos) y| + 1 := by positivity
      have hmul1 : ε * (|dotProduct (A r - A jpos) y| + 1) ≤ dotProduct (A jpos - A r) u := by
        have hm := mul_le_mul_of_nonneg_right hε_le hden_pos.le
        rwa [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hm
      have habs : dotProduct (A r - A jpos) y ≤ |dotProduct (A r - A jpos) y| + 1 :=
        (le_abs_self _).trans (by linarith)
      have hmul2 := (mul_le_mul_of_nonneg_left habs hε_pos.le).trans hmul1
      rw [sub_dotProduct, sub_dotProduct] at hmul2; linarith
  have hj₀_pert : IsTropMaximizer A 0 (u + ε • y) j₀ := by
    refine isTropMaximizer_of_dotProduct_sub_eq hjpos_pert ?_
    have hu_eq := dotProduct_sub_eq_of_isTropMaximizer hjpos_max_u hj₀_max_u
    simp only [Pi.zero_apply, sub_zero] at hu_eq ⊢
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hu_eq, sub_dotProduct, hy_j₀, sub_self,
      mul_zero, add_zero]
  let C₀ := zeroNormalCellPointedCone A {jpos, j₀}
  have hpert_mem : u + ε • y ∈ C₀ := fun j hj ↦
    (Set.mem_insert_iff.mp hj).elim (fun h ↦ h ▸ hjpos_pert)
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hj₀_pert)
  have hy_span : y ∈ C₀.coneSpan := by
    have hdiff :=
      C₀.coneSpan.sub_mem (C₀.subset_coneSpan hpert_mem) (C₀.subset_coneSpan hu_mem)
    have heq : (u + ε • y) - u = ε • y := by abel
    rw [heq] at hdiff
    simpa [inv_smul_smul₀ (ne_of_gt hε_pos)] using C₀.coneSpan.smul_mem ε⁻¹ hdiff
  have hw_eq : w = y - cStar • v := by simp [y]
  exact hw (jpos, j₀) hpB (hw_eq ▸ Submodule.sub_mem _ (Submodule.mem_sup_left hy_span)
    (Submodule.mem_sup_right (Submodule.smul_mem _ cStar (Submodule.subset_span rfl))))

/-- $\Sigma(\mathcal{F}_A)$ is nonempty iff $A$ takes at least two distinct values. -/
theorem cones_hypersurfaceComplex_nonempty_iff (A : Fin m → Fin n → ℝ) :
    (hypersurfaceComplex A).cones.Nonempty ↔ ∃ j₁ j₂ : Fin m, A j₁ ≠ A j₂ := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨j₁, j₂, hne⟩ ↦ ?_⟩
  · rcases mem_cones_hypersurfaceComplex_iff.mp hC with ⟨j₁, j₂, hne, -, -⟩
    exact ⟨j₁, j₂, hne⟩
  · obtain ⟨C, hC, -⟩ := exists_mem_cones_hypersurfaceComplex_of_mem_normalCellCone hne
      (zeroNormalCellPointedCone A {j₁, j₂}).zero_mem
    exact ⟨C, hC⟩

/-- `hypersurfaceComplex A` is unconditionally a pure cone complex. -/
theorem isPureComplex_hypersurfaceComplex (A : Fin m → Fin n → ℝ) :
    (hypersurfaceComplex A).IsPureComplex := by
  intro C hC
  rcases mem_cones_hypersurfaceComplex_iff.mp hC with ⟨_, _, _, hdim, rfl⟩
  rw [hdim, WeightedConeComplex.complexDim_def]
  refine le_antisymm (by have h := Finset.le_sup (f := PointedCone.coneDim) hC; rwa [hdim] at h) ?_
  refine Finset.sup_le fun D hD ↦ ?_
  rcases mem_cones_hypersurfaceComplex_iff.mp hD with ⟨_, _, _, hdimD, rfl⟩
  exact hdimD.le

/-- Whenever $A$ takes at least two distinct values, $\dim(\mathcal{F}_A) = n - 1$. -/
theorem complexDim_hypersurfaceComplex {A : Fin m → Fin n → ℝ}
    (h : ∃ j₁ j₂ : Fin m, A j₁ ≠ A j₂) :
    (hypersurfaceComplex A).complexDim = n - 1 := by
  obtain ⟨C, hC⟩ := (cones_hypersurfaceComplex_nonempty_iff A).mpr h
  rcases mem_cones_hypersurfaceComplex_iff.mp hC with ⟨_, _, _, hdim, rfl⟩
  rw [← isPureComplex_hypersurfaceComplex A _ hC, hdim]

/-- Whenever $A$ takes at least two distinct values, $\mathrm{codim}(\mathcal{F}_A) = 1$. -/
theorem complexCodim_hypersurfaceComplex {A : Fin m → Fin n → ℝ}
    (h : ∃ j₁ j₂ : Fin m, A j₁ ≠ A j₂) : (hypersurfaceComplex A).complexCodim = 1 := by
  rcases h with ⟨j₁, j₂, hne⟩
  have hn1 := one_le_of_ne_vec hne
  rw [WeightedConeComplex.complexCodim_def, complexDim_hypersurfaceComplex ⟨j₁, j₂, hne⟩]
  omega

/-- The support of `hypersurfaceComplex A` equals $\bigcup_{A_{j_1} \ne A_{j_2}}
C_{A,0}(\{j_1, j_2\})$. -/
theorem support_hypersurfaceComplex (A : Fin m → Fin n → ℝ) :
    (hypersurfaceComplex A).support =
      ⋃ (j₁ : Fin m) (j₂ : Fin m) (_ : A j₁ ≠ A j₂),
        normalCellCone A 0 {j₁, j₂} := by
  ext x; rw [WeightedConeComplex.mem_support_iff]; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨C, hC, hx⟩ ↦ ?_, fun ⟨j₁, j₂, hne, hx⟩ ↦
    exists_mem_cones_hypersurfaceComplex_of_mem_normalCellCone hne hx⟩
  rcases mem_cones_hypersurfaceComplex_iff.mp hC with ⟨j₁, j₂, hne, -, rfl⟩
  exact ⟨j₁, j₂, hne, hx⟩

/-- For injective $A$, `(hypersurfaceComplex A).support = zeroTropConfigHypersurface A`. -/
theorem support_hypersurfaceComplex_of_injective {A : Fin m → Fin n → ℝ}
    (hA : Function.Injective A) :
    (hypersurfaceComplex A).support = zeroTropConfigHypersurface A := by
  rw [support_hypersurfaceComplex, zeroTropConfigHypersurface_def,
    tropConfigHypersurface_eq_biUnion_normalCellCone]
  ext x; simp only [Set.mem_iUnion, exists_prop, hA.ne_iff]

/-- Whenever $A$ takes at least two distinct values and $v \notin |\mathcal{F}_A|$, translating
$|\mathcal{F}_A|$ along $\mathbb{R} v$ covers $\mathbb{R}^n$. -/
theorem support_hypersurfaceComplex_add_span_singleton_eq_univ_of_notMem
    {A : Fin m → Fin n → ℝ} (h : ∃ j₁ j₂ : Fin m, A j₁ ≠ A j₂) {v : Fin n → ℝ}
    (hv : v ∉ (hypersurfaceComplex A).support) :
    (hypersurfaceComplex A).support +
      (Submodule.span ℝ ({v} : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) = Set.univ := by
  classical
  rcases h with ⟨k₁, k₂, hk⟩
  have : Nonempty (Fin m) := ⟨k₁⟩
  obtain ⟨jpos, hjpos⟩ := exists_isTropMaximizer A 0 v
  let S : Finset (Fin m) := Finset.univ.filter fun r ↦ A r ≠ A jpos
  have hS : S.Nonempty := by
    by_cases h1 : A k₁ = A jpos
    · exact ⟨k₂,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 ↦ hk (h1.trans h2.symm)⟩⟩
    · exact ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  have hdv_pos : ∀ r ∈ S, 0 < dotProduct (A jpos - A r) v := by
    intro r hr
    have hr_ne := (Finset.mem_filter.mp hr).2
    have hle : dotProduct (A r) v ≤ dotProduct (A jpos) v := by simpa using hjpos r
    have hne0 : dotProduct (A r) v ≠ dotProduct (A jpos) v := fun heq ↦ hv <| by
      rw [support_hypersurfaceComplex]
      refine Set.mem_iUnion.mpr
        ⟨jpos, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hr_ne.symm, ?_⟩⟩⟩
      refine fun j hj ↦ (Set.mem_insert_iff.mp hj).elim (fun h ↦ h ▸ hjpos) fun h ↦ ?_
      rw [Set.mem_singleton_iff.mp h]
      intro s; have hs := hjpos s; simp only [Pi.zero_apply, zero_add] at hs ⊢; linarith
    rw [sub_dotProduct]
    exact lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hne0.symm).symm
  ext z
  simp only [Set.mem_univ, iff_true, Set.mem_add, SetLike.mem_coe]
  obtain ⟨tStar, r₀, -, hr₀_ne, hz_le, hz_r₀⟩ :=
    exists_sup_tie (M := Finset.univ) (w := z) hS hdv_pos
  have hjpos_z : IsTropMaximizer A 0 (z + tStar • v) jpos := fun r ↦ by
    simpa using hz_le r (Finset.mem_univ r)
  have hr₀_z : IsTropMaximizer A 0 (z + tStar • v) r₀ :=
    isTropMaximizer_of_dotProduct_sub_eq hjpos_z
      (by simp only [Pi.zero_apply, sub_dotProduct, hz_r₀, sub_self])
  have hz_supp : z + tStar • v ∈ (hypersurfaceComplex A).support := by
    rw [support_hypersurfaceComplex]
    refine Set.mem_iUnion.mpr
      ⟨jpos, Set.mem_iUnion.mpr ⟨r₀, Set.mem_iUnion.mpr ⟨hr₀_ne.symm, ?_⟩⟩⟩
    exact fun j hj ↦ (Set.mem_insert_iff.mp hj).elim (fun h ↦ h ▸ hjpos_z)
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hr₀_z)
  refine ⟨z + tStar • v, hz_supp, -(tStar • v),
    Submodule.neg_mem _ (Submodule.smul_mem _ tStar (Submodule.subset_span rfl)), by abel⟩

/-- **Unconditional Pure Recession Covering of $\mathcal{F}_A$**: for every configuration
$A : \mathrm{Fin}\,m \to \mathbb{R}^n$, `hypersurfaceComplex A` is a pure recession-covering complex
in $\mathbb{R}^n$. -/
theorem isPureRecessionCoveringComplex_hypersurfaceComplex (A : Fin m → Fin n → ℝ) :
    (hypersurfaceComplex A).IsPureRecessionCoveringComplex := by
  refine ⟨⟨?_, ?_⟩, isPureComplex_hypersurfaceComplex A⟩
  · intro C hC
    rcases mem_cones_hypersurfaceComplex_iff.mp hC with ⟨j₁, j₂, _, _, rfl⟩
    exact ⟨isHPolyhedral_zeroNormalCellPointedCone A {j₁, j₂}, Nat.zero_lt_one⟩
  · intro hnon
    have hex := (cones_hypersurfaceComplex_nonempty_iff A).mp hnon
    obtain ⟨v, hv⟩ := exists_notMem_edgeHyperplane A
    have hv_notMem : v ∉ (hypersurfaceComplex A).support := by
      rw [support_hypersurfaceComplex]
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro i₁ i₂ hne hmem
      have heq := dotProduct_sub_eq_of_isTropMaximizer
        (hmem i₂ (Set.mem_insert_of_mem _ rfl)) (hmem i₁ (Set.mem_insert _ _))
      simp only [Pi.zero_apply, sub_zero] at heq
      exact hv i₁ i₂ hne (mem_edgeHyperplane_iff.mpr heq)
    refine ⟨Submodule.span ℝ {v}, ?_,
      support_hypersurfaceComplex_add_span_singleton_eq_univ_of_notMem hex hv_notMem⟩
    rw [complexCodim_hypersurfaceComplex hex]
    simpa using finrank_span_le_card (R := ℝ) ({v} : Set (Fin n → ℝ))

end TropicalPolynomial
