module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularConed

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Regular Simplicial Cone Pulling and Hyperoctahedral Chamber Symmetry

General pulling lemma (`pull_preserves_regular`) for regular simplicial cone triangulations of
`nonnegOrthant n`, pair-swap symmetry (`swapAct` on `Fin (2 * m)`), orbit pulling
(`orbit_pull_preserves_regular`), and the Stage-1 chamber subdivision (`stageOne_regular`).

## Main declarations

* `Matrix.castZ`, `Matrix.IsRegTriang`, `Matrix.simplexBasis`, `Matrix.pullOne`, `Matrix.pullSet`
* `Matrix.pull_preserves_regular`
* `Matrix.swapPerm`, `Matrix.swapAct`, `Matrix.inChamber`, `Matrix.orbitLift`
* `Matrix.orbit_pull_preserves_regular`
* `Matrix.chamberInitRow`, `Matrix.chamberInitRow_det`, `Matrix.stageOne_regular`
-/

@[expose] public section

namespace Matrix

/-! ### Section 1: Regular simplicial triangulations and the general pulling lemma -/

/-- Coordinatewise cast of an integer vector `Fin n → ℤ` to `Fin n → ℝ`. -/
abbrev castZ {n : ℕ} (v : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

/-- Coordinate evaluation of `castZ`. -/
@[simp] lemma castZ_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : castZ v i = (v i : ℝ) := rfl

/-- A regular full-dimensional simplicial cone triangulation of `nonnegOrthant n`. -/
def IsRegTriang (n : ℕ) (T : Finset (Finset (Fin n → ℤ))) : Prop :=
  (∀ σ ∈ T, σ.card = n) ∧
  (∀ σ ∈ T, LinearIndependent ℝ (fun u : σ ↦ castZ u.1)) ∧
  (∀ σ ∈ T, ∀ u ∈ σ, u ≠ 0 ∧ castZ u ∈ nonnegOrthant n) ∧
  ((⋃ σ ∈ T, finsetCone σ) = nonnegOrthant n) ∧
  (∃ ω : (Fin n → ℤ) → ℝ, ∀ σ ∈ T,
    ∃ l : (Fin n → ℝ) →ₗ[ℝ] ℝ,
      (∀ u ∈ σ, l (castZ u) = ω u) ∧
      (∀ τ ∈ T, ∀ u ∈ τ, u ∉ σ → l (castZ u) < ω u))

/-- Characterization of `IsRegTriang`. -/
lemma isRegTriang_iff {n : ℕ} {T : Finset (Finset (Fin n → ℤ))} :
    IsRegTriang n T ↔
      (∀ σ ∈ T, σ.card = n) ∧
      (∀ σ ∈ T, LinearIndependent ℝ (fun u : σ ↦ castZ u.1)) ∧
      (∀ σ ∈ T, ∀ u ∈ σ, u ≠ 0 ∧ castZ u ∈ nonnegOrthant n) ∧
      ((⋃ σ ∈ T, finsetCone σ) = nonnegOrthant n) ∧
      (∃ ω : (Fin n → ℤ) → ℝ, ∀ σ ∈ T,
        ∃ l : (Fin n → ℝ) →ₗ[ℝ] ℝ,
          (∀ u ∈ σ, l (castZ u) = ω u) ∧
          (∀ τ ∈ T, ∀ u ∈ τ, u ∉ σ → l (castZ u) < ω u)) := Iff.rfl

/-- The `ℝ`-basis of `Fin n → ℝ` formed by an `n`-element linearly independent simplex `σ`. -/
noncomputable def simplexBasis {n : ℕ} {σ : Finset (Fin n → ℤ)}
    (hcard : σ.card = n) (hli : LinearIndependent ℝ (fun u : σ ↦ castZ u.1)) :
    Module.Basis σ ℝ (Fin n → ℝ) :=
  Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_coe, Module.finrank_fin_fun, hcard])).ge

/-- Basis vector evaluation for `simplexBasis`. -/
@[simp] lemma simplexBasis_apply {n : ℕ} {σ : Finset (Fin n → ℤ)}
    (hcard : σ.card = n) (hli : LinearIndependent ℝ (fun u : σ ↦ castZ u.1)) (u : σ) :
    simplexBasis hcard hli u = castZ u.1 := by
  simp [simplexBasis]

/-- Uniqueness of coordinates with respect to `simplexBasis`. -/
lemma simplexBasis_repr_eq_of_sum {n : ℕ} {σ : Finset (Fin n → ℤ)}
    (hcard : σ.card = n) (hli : LinearIndependent ℝ (fun u : σ ↦ castZ u.1))
    {x : Fin n → ℝ} {c : σ → ℝ} (hx : ∑ u : σ, c u • castZ u.1 = x) (u : σ) :
    (simplexBasis hcard hli).repr x u = c u := by
  let b := simplexBasis hcard hli
  have h1 : x = ∑ w : σ, c w • b w := by
    rw [← hx]; refine Finset.sum_congr rfl fun w _ ↦ by rw [simplexBasis_apply]
  change b.coord u x = c u
  rw [h1, map_sum]
  rw [Finset.sum_eq_single u (fun w _ hwu ↦ by
    simp [b.coord_apply, b.repr_self, hwu])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [b.coord_apply, b.repr_self]

/-- Membership in `finsetCone σ` is equivalent to nonnegativity of `simplexBasis` coordinates. -/
lemma mem_finsetCone_iff_repr_nonneg {n : ℕ} {σ : Finset (Fin n → ℤ)}
    (hcard : σ.card = n) (hli : LinearIndependent ℝ (fun u : σ ↦ castZ u.1))
    {x : Fin n → ℝ} :
    x ∈ finsetCone σ ↔ ∀ u : σ, 0 ≤ (simplexBasis hcard hli).repr x u := by
  classical
  let b := simplexBasis hcard hli
  constructor
  · intro hx u
    rw [mem_finsetCone_iff] at hx
    obtain ⟨c, hc0, rfl⟩ := hx
    have hsum : ∑ w : σ, c w.1 • castZ w.1 = ∑ v ∈ σ, c v • castZ v := by
      rw [← Finset.sum_coe_sort σ (fun v ↦ c v • castZ v)]
    rw [simplexBasis_repr_eq_of_sum hcard hli hsum u]
    exact hc0 u.1 u.2
  · intro hnn
    rw [mem_finsetCone_iff]
    refine ⟨fun v ↦ if h : v ∈ σ then b.repr x ⟨v, h⟩ else 0, fun v hv ↦ ?_, ?_⟩
    · simp only [hv, ↓reduceDIte]; exact hnn ⟨v, hv⟩
    · trans ∑ u : σ, b.repr x u • b u
      · exact (b.sum_repr x).symm
      · rw [← Finset.sum_coe_sort σ
          (fun v ↦ (if h : v ∈ σ then b.repr x ⟨v, h⟩ else 0) • castZ v)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [u.2, ↓reduceDIte]
        rw [simplexBasis_apply]

private lemma li_insert_erase_of_repr_ne_zero {n : ℕ} {σ : Finset (Fin n → ℤ)}
    (hcard : σ.card = n) (hli : LinearIndependent ℝ (fun u : σ ↦ castZ u.1))
    {v : Fin n → ℤ} (hv : v ∉ σ) (w : σ)
    (hcw : (simplexBasis hcard hli).repr (castZ v) w ≠ 0) :
    LinearIndependent ℝ (fun u : ↥(insert v (σ.erase w.1)) ↦ castZ u.1) := by
  classical
  let b := simplexBasis hcard hli
  let τ : Finset (Fin n → ℤ) := insert v (σ.erase w.1)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hv_mem : v ∈ τ := Finset.mem_insert_self v _
  have hgv : g ⟨v, hv_mem⟩ = 0 := by
    have happ := congrArg (b.coord w) hg
    rw [map_sum, map_zero] at happ
    have hsingle : ∀ u : τ, u ≠ ⟨v, hv_mem⟩ → b.coord w (g u • castZ u.1) = 0 := fun u hu ↦ by
      have hu_ne_v : u.1 ≠ v := fun h ↦ hu (Subtype.ext h)
      have hu_er : u.1 ∈ σ.erase w.1 := (Finset.mem_insert.mp u.2).resolve_left hu_ne_v
      have hu_σ : u.1 ∈ σ := Finset.mem_of_mem_erase hu_er
      have hu_ne_w : (⟨u.1, hu_σ⟩ : σ) ≠ w := fun h ↦
        (Finset.mem_erase.mp hu_er).1 (congrArg Subtype.val h)
      rw [map_smul, ← simplexBasis_apply hcard hli ⟨u.1, hu_σ⟩, b.coord_apply, b.repr_self,
        Finsupp.single_eq_of_ne hu_ne_w.symm, smul_zero]
    rw [Finset.sum_eq_single ⟨v, hv_mem⟩ (fun u _ hu ↦ hsingle u hu)
      (fun h ↦ (h (Finset.mem_univ _)).elim), map_smul, b.coord_apply, smul_eq_mul] at happ
    exact (mul_eq_zero.mp happ).resolve_right hcw
  have hsum_σ : ∑ u : σ, (if h : u.1 ∈ τ then g ⟨u.1, h⟩ else 0) • castZ u.1 = 0 := by
    rw [← hg]
    have h1 : ∑ u : σ, (if h : u.1 ∈ τ then g ⟨u.1, h⟩ else 0) • castZ u.1 =
        ∑ u ∈ σ.erase w.1,
          (if h : u ∈ τ then g ⟨u, h⟩ else 0) • castZ u := by
      trans ∑ x ∈ σ, (if h : x ∈ τ then g ⟨x, h⟩ else 0) • castZ x
      · exact Finset.sum_coe_sort σ
          (fun x ↦ (if h : x ∈ τ then g ⟨x, h⟩ else 0) • castZ x)
      rw [← Finset.add_sum_erase σ _ w.2]
      have hw_not : w.1 ∉ τ := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with hvw | her
        · exact hv (hvw ▸ w.2)
        · exact (Finset.mem_erase.mp her).1 rfl
      simp only [hw_not, ↓reduceDIte, zero_smul, zero_add]
    have h2 : ∑ u : τ, g u • castZ u.1 =
        ∑ u ∈ σ.erase w.1,
          (if h : u ∈ τ then g ⟨u, h⟩ else 0) • castZ u := by
      have hsub : ∑ u : τ, g u • castZ u.1 =
          ∑ x ∈ τ, (if h : x ∈ τ then g ⟨x, h⟩ else 0) • castZ x := by
        rw [← Finset.sum_coe_sort τ (fun x ↦ (if h : x ∈ τ then g ⟨x, h⟩ else 0) • castZ x)]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
      rw [hsub]
      change ∑ x ∈ insert v (σ.erase w.1), _ = _
      rw [Finset.sum_insert (fun h ↦ hv (Finset.mem_of_mem_erase h))]
      simp only [hv_mem, ↓reduceDIte, hgv, zero_smul, zero_add]
    rw [h1, h2]
  have hzero_σ := (Fintype.linearIndependent_iff.mp hli) _ hsum_σ
  intro u
  by_cases huv : u.1 = v
  · have hu_eq : u = ⟨v, hv_mem⟩ := Subtype.ext huv
    rw [hu_eq]; exact hgv
  · have hu_er : u.1 ∈ σ.erase w.1 := (Finset.mem_insert.mp u.2).resolve_left huv
    have hu_σ : u.1 ∈ σ := Finset.mem_of_mem_erase hu_er
    have h0 := hzero_σ ⟨u.1, hu_σ⟩
    have huτ : u.1 ∈ τ := u.2
    simp only [huτ, ↓reduceDIte] at h0
    exact h0

/-- Pulling a ray `v` on a simplex `σ`: splits `σ` if `v ∈ finsetCone σ`, else keeps `{σ}`. -/
noncomputable def pullOne (n : ℕ) (σ : Finset (Fin n → ℤ)) (v : Fin n → ℤ) :
    Finset (Finset (Fin n → ℤ)) := by
  classical
  exact if h : σ.card = n ∧ LinearIndependent ℝ (fun u : σ ↦ castZ u.1) then
    let b := simplexBasis h.1 h.2
    if ∀ u : σ, 0 ≤ b.repr (castZ v) u then
      (σ.attach.filter (fun u ↦ 0 < b.repr (castZ v) u)).image (fun u ↦ insert v (σ.erase u.1))
    else {σ}
  else {σ}

/-- Pulling a ray `v` across all simplices of `T`. -/
noncomputable def pullSet (n : ℕ) (T : Finset (Finset (Fin n → ℤ))) (v : Fin n → ℤ) :
    Finset (Finset (Fin n → ℤ)) := by
  classical
  exact T.biUnion (fun σ ↦ pullOne n σ v)

/-- Membership characterization of `pullSet`. -/
@[simp] lemma mem_pullSet_iff {n : ℕ} {T : Finset (Finset (Fin n → ℤ))} {v : Fin n → ℤ}
    {τ : Finset (Fin n → ℤ)} :
    τ ∈ pullSet n T v ↔ ∃ σ ∈ T, τ ∈ pullOne n σ v := by
  classical
  exact Finset.mem_biUnion

/-- `pullOne` leaves a simplex untouched when `castZ v ∉ finsetCone σ`. -/
lemma pullOne_of_not_mem_cone {n : ℕ} {σ : Finset (Fin n → ℤ)}
    (hcard : σ.card = n) (hli : LinearIndependent ℝ (fun u : σ ↦ castZ u.1))
    {v : Fin n → ℤ} (hnot : castZ v ∉ finsetCone σ) :
    pullOne n σ v = {σ} := by
  classical
  have hnot_nn : ¬ ∀ u : σ, 0 ≤ (simplexBasis hcard hli).repr (castZ v) u :=
    fun h ↦ hnot ((mem_finsetCone_iff_repr_nonneg hcard hli).mpr h)
  simp only [pullOne, hcard, hli, and_self, ↓reduceDIte, hnot_nn, ↓reduceIte]

/-- `pullOne` splits `σ` along positive barycentric coordinates when `castZ v ∈ finsetCone σ`. -/
lemma pullOne_of_mem_cone {n : ℕ} {σ : Finset (Fin n → ℤ)}
    (hcard : σ.card = n) (hli : LinearIndependent ℝ (fun u : σ ↦ castZ u.1))
    {v : Fin n → ℤ} (hmem : castZ v ∈ finsetCone σ) :
    pullOne n σ v =
      (σ.attach.filter (fun u ↦ 0 < (simplexBasis hcard hli).repr (castZ v) u)).image
        (fun u ↦ insert v (σ.erase u.1)) := by
  classical
  have hnn : ∀ u : σ, 0 ≤ (simplexBasis hcard hli).repr (castZ v) u :=
    (mem_finsetCone_iff_repr_nonneg hcard hli).mp hmem
  simp [pullOne, hcard, hli, hnn]

private lemma exists_pos_lt_finset {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ε < f x := by
  classical
  by_cases hne : S.Nonempty
  · have himg : (S.image f).Nonempty := hne.image f
    let m := (S.image f).min' himg
    have hm_mem := Finset.min'_mem (S.image f) himg
    rcases Finset.mem_image.mp hm_mem with ⟨x₀, hx₀, hx₀_eq⟩
    have hm_pos : 0 < m := by
      have : f x₀ = m := hx₀_eq
      rw [← this]; exact hf x₀ hx₀
    refine ⟨m / 2, by linarith, fun x hx ↦ ?_⟩
    have hle : m ≤ f x := Finset.min'_le (S.image f) (f x) (Finset.mem_image_of_mem f hx)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, by norm_num, fun x hx ↦ by simp [hne] at hx⟩

/-- Pulling a brand-new nonzero ray in `nonnegOrthant n` preserves regular simplicial
triangulations. -/
theorem pull_preserves_regular {n : ℕ} {T : Finset (Finset (Fin n → ℤ))}
    (hT : IsRegTriang n T) {v : Fin n → ℤ} (hv0 : v ≠ 0)
    (hv_nn : castZ v ∈ nonnegOrthant n) (hv_new : ∀ σ ∈ T, v ∉ σ) :
    IsRegTriang n (pullSet n T v) := by
  classical
  obtain ⟨hT_card, hT_li, hT_nn, hT_cov, ⟨ω, hω⟩⟩ := hT
  have hv_cast_ne : castZ v ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by
    have := congrFun h i; simp only [castZ, Pi.zero_apply, Int.cast_eq_zero] at this; exact this)
  have hmem_pull : ∀ σ' ∈ pullSet n T v,
      (∃ σ ∈ T, castZ v ∉ finsetCone σ ∧ σ' = σ) ∨
      (∃ σ, ∃ hσ : σ ∈ T, castZ v ∈ finsetCone σ ∧
        ∃ w : σ, 0 < (simplexBasis (hT_card σ hσ) (hT_li σ hσ)).repr (castZ v) w ∧
          σ' = insert v (σ.erase w.1)) := by
    intro σ' hσ'
    rcases mem_pullSet_iff.mp hσ' with ⟨σ, hσ, hmem⟩
    by_cases hvc : castZ v ∈ finsetCone σ
    · rw [pullOne_of_mem_cone (hT_card σ hσ) (hT_li σ hσ) hvc] at hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
      rw [Finset.mem_filter] at hw
      exact Or.inr ⟨σ, hσ, hvc, w, hw.2, rfl⟩
    · rw [pullOne_of_not_mem_cone (hT_card σ hσ) (hT_li σ hσ) hvc] at hmem
      exact Or.inl ⟨σ, hσ, hvc, Finset.mem_singleton.mp hmem⟩
  -- 1. Cardinality = n
  have hcard' : ∀ σ' ∈ pullSet n T v, σ'.card = n := by
    intro σ' hσ'
    rcases hmem_pull σ' hσ' with ⟨σ, hσ, _, hEq⟩ | ⟨σ, hσ, _, w, _, hEq⟩
    · rw [hEq]; exact hT_card σ hσ
    · rw [hEq, Finset.card_insert_of_notMem (fun h ↦ hv_new σ hσ (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem w.2, hT_card σ hσ]
      have hpos : 0 < σ.card := Finset.card_pos.mpr ⟨w.1, w.2⟩
      rw [hT_card σ hσ] at hpos; omega
  -- 2. Linear independence
  have hli' : ∀ σ' ∈ pullSet n T v, LinearIndependent ℝ (fun u : σ' ↦ castZ u.1) := by
    intro σ' hσ'
    rcases hmem_pull σ' hσ' with ⟨σ, hσ, _, hEq⟩ | ⟨σ, hσ, _, w, hw_pos, hEq⟩
    · rw [hEq]; exact hT_li σ hσ
    · rw [hEq]
      exact li_insert_erase_of_repr_ne_zero (hT_card σ hσ) (hT_li σ hσ) (hv_new σ hσ) w hw_pos.ne'
  -- 3. Nonzero & nonneg vertices
  have hnn' : ∀ σ' ∈ pullSet n T v, ∀ u ∈ σ', u ≠ 0 ∧ castZ u ∈ nonnegOrthant n := by
    intro σ' hσ' u hu
    rcases hmem_pull σ' hσ' with ⟨σ, hσ, _, hEq⟩ | ⟨σ, hσ, _, w, _, hEq⟩
    · rw [hEq] at hu; exact hT_nn σ hσ u hu
    · rw [hEq] at hu
      rcases Finset.mem_insert.mp hu with rfl | her
      · exact ⟨hv0, hv_nn⟩
      · exact hT_nn σ hσ u (Finset.mem_of_mem_erase her)
  -- 4. Covering of nonnegOrthant n
  have hcov' : (⋃ σ' ∈ pullSet n T v, finsetCone σ') = nonnegOrthant n := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨σ', hσ', hx⟩
      rw [mem_finsetCone_iff] at hx; obtain ⟨c, hc0, rfl⟩ := hx
      rw [mem_nonnegOrthant_iff]; intro i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun u hu ↦ mul_nonneg (hc0 u hu)
        (mem_nonnegOrthant_iff.mp (hnn' σ' hσ' u hu).2 i)
    · intro hx
      have hxT : x ∈ ⋃ σ ∈ T, finsetCone σ := hT_cov.symm ▸ hx
      simp only [Set.mem_iUnion, exists_prop] at hxT
      obtain ⟨σ, hσ, hxσ⟩ := hxT
      by_cases hvc : castZ v ∈ finsetCone σ
      · let b := simplexBasis (hT_card σ hσ) (hT_li σ hσ)
        let a : σ → ℝ := fun u ↦ b.repr x u
        let c : σ → ℝ := fun u ↦ b.repr (castZ v) u
        have ha0 : ∀ u : σ, 0 ≤ a u := (mem_finsetCone_iff_repr_nonneg _ _).mp hxσ
        have hc0 : ∀ u : σ, 0 ≤ c u := (mem_finsetCone_iff_repr_nonneg _ _).mp hvc
        let Spos : Finset σ := Finset.univ.filter (fun u : σ ↦ 0 < c u)
        have hSpos_ne : Spos.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hv_cast_ne
          rw [← b.sum_repr (castZ v)]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          have hcu : c u = 0 := by
            have hle : ¬ 0 < c u := fun hlt ↦ by
              have : u ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              simp [hempty] at this
            linarith [hc0 u]
          simp only [c] at hcu; rw [hcu, zero_smul]
        obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
          Finset.exists_min_image Spos (fun u : σ ↦ a u / c u) hSpos_ne
        have hw₀_pos : 0 < c w₀ := (Finset.mem_filter.mp hw₀_mem).2
        let t : ℝ := a w₀ / c w₀
        have ht0 : 0 ≤ t := div_nonneg (ha0 w₀) hw₀_pos.le
        let σ' := insert v (σ.erase w₀.1)
        have hσ'_mem : σ' ∈ pullSet n T v := by
          refine mem_pullSet_iff.mpr ⟨σ, hσ, ?_⟩
          rw [pullOne_of_mem_cone (hT_card σ hσ) (hT_li σ hσ) hvc]
          exact Finset.mem_image.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw₀_pos⟩,
            rfl⟩
        refine ⟨σ', hσ'_mem, ?_⟩
        rw [mem_finsetCone_iff]
        let coeff : (Fin n → ℤ) → ℝ := fun u ↦
          if u = v then t
          else if h : u ∈ σ then a ⟨u, h⟩ - t * c ⟨u, h⟩ else 0
        refine ⟨coeff, fun u hu ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hu with rfl | her
          · simp only [coeff, ↓reduceIte]; exact ht0
          · have hu_σ : u ∈ σ := Finset.mem_of_mem_erase her
            have huv : u ≠ v := fun h ↦ hv_new σ hσ (h ▸ hu_σ)
            simp only [coeff, huv, ↓reduceIte, hu_σ, ↓reduceDIte]
            by_cases hcp : 0 < c ⟨u, hu_σ⟩
            · have hle := hw₀_min ⟨u, hu_σ⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩)
              have hmul : t * c ⟨u, hu_σ⟩ ≤ a ⟨u, hu_σ⟩ := (le_div_iff₀ hcp).mp hle
              linarith
            · have hcz : c ⟨u, hu_σ⟩ = 0 := by linarith [hc0 ⟨u, hu_σ⟩]
              rw [hcz, mul_zero, sub_zero]; exact ha0 ⟨u, hu_σ⟩
        · rw [Finset.sum_insert (fun h ↦ hv_new σ hσ (Finset.mem_of_mem_erase h))]
          have hcoeff_v : coeff v = t := by simp [coeff]
          rw [hcoeff_v]
          change x = t • castZ v + ∑ u ∈ σ.erase w₀.1, coeff u • castZ u
          rw [← b.sum_repr x, ← b.sum_repr (castZ v), Finset.smul_sum]
          have hsum_er : ∑ u ∈ σ.erase w₀.1, coeff u • castZ u =
              ∑ u : σ, (a u - t * c u) • b u := by
            trans ∑ u ∈ σ, (if h : u ∈ σ then a ⟨u, h⟩ - t * c ⟨u, h⟩ else 0) • castZ u
            · rw [← Finset.add_sum_erase σ _ w₀.2]
              have hw₀_z : a w₀ - t * c w₀ = 0 := by
                simp only [t]; rw [div_mul_cancel₀ _ hw₀_pos.ne', sub_self]
              simp only [w₀.2, ↓reduceDIte, hw₀_z, zero_smul, zero_add]
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu_σ : u ∈ σ := Finset.mem_of_mem_erase hu
              have huv : u ≠ v := fun h ↦ hv_new σ hσ (h ▸ hu_σ)
              simp only [coeff, huv, ↓reduceIte, hu_σ, ↓reduceDIte]
            · rw [← Finset.sum_coe_sort σ
                (fun u ↦ (if h : u ∈ σ then a ⟨u, h⟩ - t * c ⟨u, h⟩ else 0) • castZ u)]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              simp only [u.2, ↓reduceDIte]
              rw [simplexBasis_apply]
          rw [hsum_er, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [smul_smul, ← add_smul]
          congr 1; simp only [a, c]; ring
      · refine ⟨σ, mem_pullSet_iff.mpr ⟨σ, hσ, ?_⟩, hxσ⟩
        rw [pullOne_of_not_mem_cone (hT_card σ hσ) (hT_li σ hσ) hvc]
        exact Finset.mem_singleton_self σ
  -- 5. Regularity
  have hreg' : ∃ ω' : (Fin n → ℤ) → ℝ, ∀ σ' ∈ pullSet n T v,
      ∃ l' : (Fin n → ℝ) →ₗ[ℝ] ℝ,
        (∀ u ∈ σ', l' (castZ u) = ω' u) ∧
        (∀ τ' ∈ pullSet n T v, ∀ u ∈ τ', u ∉ σ' → l' (castZ u) < ω' u) := by
    choose l hl_eq hl_lt using hω
    have hpl : ∀ σ, ∀ hσ : σ ∈ T, ∀ τ, ∀ hτ : τ ∈ T, ∀ x ∈ finsetCone σ,
        l τ hτ x ≤ l σ hσ x ∧ (x ∉ finsetCone τ → l τ hτ x < l σ hσ x) := by
      intro σ hσ τ hτ x hx
      rw [mem_finsetCone_iff] at hx
      obtain ⟨c, hc0, rfl⟩ := hx
      rw [map_sum, map_sum]
      have hterm : ∀ u ∈ σ, l τ hτ (c u • castZ u) ≤ l σ hσ (c u • castZ u) := fun u hu ↦ by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hl_eq σ hσ u hu]
        by_cases huτ : u ∈ τ
        · rw [hl_eq τ hτ u huτ]
        · exact mul_le_mul_of_nonneg_left (hl_lt τ hτ σ hσ u hu huτ).le (hc0 u hu)
      refine ⟨Finset.sum_le_sum hterm, fun hnot ↦ ?_⟩
      have hex : ∃ u ∈ σ, 0 < c u ∧ u ∉ τ := by
        by_contra hall; push Not at hall
        apply hnot; rw [mem_finsetCone_iff]
        refine ⟨fun u ↦ if u ∈ σ then c u else 0, fun u _ ↦ ?_, ?_⟩
        · dsimp only; split_ifs with h
          · exact hc0 u h
          · exact le_refl 0
        · rw [← Finset.sum_filter_add_sum_filter_not σ (· ∈ τ),
            ← Finset.sum_filter_add_sum_filter_not τ (· ∈ σ)]
          have hz1 : ∑ u ∈ σ.filter (fun u ↦ u ∉ τ), c u • castZ u = 0 :=
            Finset.sum_eq_zero fun u hu ↦ by
              have h1 := Finset.mem_filter.mp hu
              have hle : c u ≤ 0 := by
                by_contra hpos; push Not at hpos; exact h1.2 (hall u h1.1 hpos)
              have h0 : c u = 0 := le_antisymm hle (hc0 u h1.1)
              rw [h0, zero_smul]
          have hz2 : ∑ u ∈ τ.filter (fun u ↦ u ∉ σ), (if u ∈ σ then c u else 0) • castZ u = 0 :=
            Finset.sum_eq_zero fun u hu ↦ by
              simp [(Finset.mem_filter.mp hu).2]
          rw [hz1, hz2, add_zero, add_zero]
          have hfilt : σ.filter (· ∈ τ) = τ.filter (· ∈ σ) := by
            ext u; simp only [Finset.mem_filter, and_comm]
          rw [hfilt]
          refine Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      obtain ⟨u₀, hu₀_σ, hc_pos, hu₀_not⟩ := hex
      refine Finset.sum_lt_sum hterm ⟨u₀, hu₀_σ, ?_⟩
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hl_eq σ hσ u₀ hu₀_σ]
      exact mul_lt_mul_of_pos_left (hl_lt τ hτ σ hσ u₀ hu₀_σ hu₀_not) hc_pos
    have hvT : castZ v ∈ ⋃ σ ∈ T, finsetCone σ := hT_cov.symm ▸ hv_nn
    simp only [Set.mem_iUnion, exists_prop] at hvT
    obtain ⟨σ₀, hσ₀, hvσ₀⟩ := hvT
    let Mv : ℝ := l σ₀ hσ₀ (castZ v)
    have hMv_eq : ∀ σ, ∀ hσ : σ ∈ T, castZ v ∈ finsetCone σ → l σ hσ (castZ v) = Mv :=
      fun σ hσ hvσ ↦ le_antisymm
        (hpl σ₀ hσ₀ σ hσ (castZ v) hvσ₀).1 (hpl σ hσ σ₀ hσ₀ (castZ v) hvσ).1
    have hMv_lt : ∀ σ, ∀ hσ : σ ∈ T, castZ v ∉ finsetCone σ → l σ hσ (castZ v) < Mv :=
      fun σ hσ hnot ↦ (hpl σ₀ hσ₀ σ hσ (castZ v) hvσ₀).2 hnot
    let V : Finset (Fin n → ℤ) := T.biUnion id
    have hV_mem : ∀ u ∈ V, ∃ τ ∈ T, u ∈ τ := fun u hu ↦ by
      rcases Finset.mem_biUnion.mp hu with ⟨τ, hτ, huτ⟩; exact ⟨τ, hτ, huτ⟩
    have hvert_pull : ∀ τ' ∈ pullSet n T v, ∀ u ∈ τ', u = v ∨ u ∈ V := by
      intro τ' hτ' u hu
      rcases hmem_pull τ' hτ' with ⟨τ, hτ, _, hEq⟩ | ⟨τ, hτ, _, w, _, hEq⟩
      · rw [hEq] at hu; exact Or.inr (Finset.mem_biUnion.mpr ⟨τ, hτ, hu⟩)
      · rw [hEq] at hu
        rcases Finset.mem_insert.mp hu with rfl | her
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_of_mem_erase her⟩)
    let S₁ : Finset {σ // σ ∈ T} :=
      Finset.univ.filter (fun σ : {σ // σ ∈ T} ↦ castZ v ∉ finsetCone σ.1)
    obtain ⟨ε₁, hε₁_pos, hε₁_lt⟩ := exists_pos_lt_finset S₁
      (fun σ ↦ Mv - l σ.1 σ.2 (castZ v)) (fun σ hσ ↦ by
        have hnot := (Finset.mem_filter.mp hσ).2
        linarith [hMv_lt σ.1 σ.2 hnot])
    let S₂ : Finset ({σ // σ ∈ T} × (Fin n → ℤ) × (Fin n → ℤ)) :=
      (Finset.univ.product (V.product V)).filter (fun p ↦
        castZ v ∈ finsetCone p.1.1 ∧
        (∃ hw : p.2.1 ∈ p.1.1,
          0 < (simplexBasis (hT_card p.1.1 p.1.2) (hT_li p.1.1 p.1.2)).repr (castZ v) ⟨p.2.1, hw⟩) ∧
        p.2.2 ∉ p.1.1)
    let gap₂ : ({σ // σ ∈ T} × (Fin n → ℤ) × (Fin n → ℤ)) → ℝ := fun p ↦
      if hw : p.2.1 ∈ p.1.1 then
        let b := simplexBasis (hT_card p.1.1 p.1.2) (hT_li p.1.1 p.1.2)
        (b.repr (castZ v) ⟨p.2.1, hw⟩ * (ω p.2.2 - l p.1.1 p.1.2 (castZ p.2.2))) /
          (|b.coord ⟨p.2.1, hw⟩ (castZ p.2.2)| + 1)
      else 1
    obtain ⟨ε₂, hε₂_pos, hε₂_lt⟩ := exists_pos_lt_finset S₂ gap₂ (fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      obtain ⟨hmem_prod, _, ⟨hw, hcw_pos⟩, hu_not⟩ := hp
      have huV : p.2.2 ∈ V := (Finset.mem_product.mp (Finset.mem_product.mp hmem_prod).2).2
      obtain ⟨τ, hτ, huτ⟩ := hV_mem p.2.2 huV
      have hgap : 0 < ω p.2.2 - l p.1.1 p.1.2 (castZ p.2.2) :=
        sub_pos.mpr (hl_lt p.1.1 p.1.2 τ hτ p.2.2 huτ hu_not)
      simp only [gap₂, hw, ↓reduceDIte]
      have hden : 0 < |(simplexBasis (hT_card p.1.1 p.1.2) (hT_li p.1.1 p.1.2)).coord ⟨p.2.1, hw⟩
          (castZ p.2.2)| + 1 := by positivity
      exact div_pos (mul_pos hcw_pos hgap) hden)
    let ε : ℝ := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
    let ω' : (Fin n → ℤ) → ℝ := fun u ↦ if u = v then Mv - ε else ω u
    refine ⟨ω', fun σ' hσ' ↦ ?_⟩
    rcases hmem_pull σ' hσ' with ⟨σ, hσ, hnot, hEq⟩ | ⟨σ, hσ, hvc, w, hw_pos, hEq⟩
    · rw [hEq]
      refine ⟨l σ hσ, fun u hu ↦ ?_, fun τ' hτ' u hu hu_not ↦ ?_⟩
      · have huv : u ≠ v := fun h ↦ hv_new σ hσ (h ▸ hu)
        simp only [ω', huv, ↓reduceIte]; exact hl_eq σ hσ u hu
      · rcases hvert_pull τ' hτ' u hu with rfl | huV
        · simp only [ω', ↓reduceIte]
          have hlt := hε₁_lt ⟨σ, hσ⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
          have : ε ≤ ε₁ := min_le_left _ _
          linarith
        · have huv : u ≠ v := fun h ↦ by
            obtain ⟨τ, hτ, huτ⟩ := hV_mem u huV; exact hv_new τ hτ (h ▸ huτ)
          simp only [ω', huv, ↓reduceIte]
          obtain ⟨τ, hτ, huτ⟩ := hV_mem u huV
          exact hl_lt σ hσ τ hτ u huτ hu_not
    · rw [hEq]
      let b := simplexBasis (hT_card σ hσ) (hT_li σ hσ)
      let cw : ℝ := b.repr (castZ v) w
      have hcw_pos : 0 < cw := hw_pos
      let l' : (Fin n → ℝ) →ₗ[ℝ] ℝ := l σ hσ - (ε / cw) • b.coord w
      refine ⟨l', fun u hu ↦ ?_, fun τ' hτ' u hu hu_not ↦ ?_⟩
      · rcases Finset.mem_insert.mp hu with rfl | her
        · simp only [l', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, b.coord_apply,
            ω', ↓reduceIte]
          rw [hMv_eq σ hσ hvc, div_mul_cancel₀ _ hcw_pos.ne']
        · have hu_σ : u ∈ σ := Finset.mem_of_mem_erase her
          have huv : u ≠ v := fun h ↦ hv_new σ hσ (h ▸ hu_σ)
          have hu_ne_w : (⟨u, hu_σ⟩ : σ) ≠ w := fun h ↦
            (Finset.mem_erase.mp her).1 (congrArg Subtype.val h)
          simp only [l', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ω', huv,
            ↓reduceIte]
          rw [hl_eq σ hσ u hu_σ, ← simplexBasis_apply (hT_card σ hσ) (hT_li σ hσ) ⟨u, hu_σ⟩,
            b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hu_ne_w.symm, mul_zero, sub_zero]
      · have huv : u ≠ v := fun h ↦ hu_not (by rw [h]; exact Finset.mem_insert_self v _)
        simp only [ω', huv, ↓reduceIte]
        by_cases huw : u = w.1
        · subst huw
          simp only [l', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [hl_eq σ hσ w.1 w.2, ← simplexBasis_apply (hT_card σ hσ) (hT_li σ hσ) w,
            b.coord_apply, b.repr_self, Finsupp.single_eq_same, mul_one]
          have : 0 < ε / cw := div_pos hε_pos hcw_pos
          linarith
        · have hu_not_σ : u ∉ σ := fun hu_σ ↦
            hu_not (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huw, hu_σ⟩))
          have huV : u ∈ V := (hvert_pull τ' hτ' u hu).resolve_left huv
          have hwV : w.1 ∈ V := Finset.mem_biUnion.mpr ⟨σ, hσ, w.2⟩
          have hp_mem : (⟨σ, hσ⟩, w.1, u) ∈ S₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_product.mpr ⟨hwV, huV⟩⟩, hvc, ⟨w.2, hcw_pos⟩, hu_not_σ⟩
          have hlt := hε₂_lt (⟨σ, hσ⟩, w.1, u) hp_mem
          simp only [gap₂, w.2, ↓reduceDIte] at hlt
          have hε_le : ε ≤ ε₂ := min_le_right _ _
          have hden : 0 < |b.coord w (castZ u)| + 1 := by positivity
          have hmul : ε * (|b.coord w (castZ u)| + 1) <
              cw * (ω u - l σ hσ (castZ u)) := (lt_div_iff₀ hden).mp (lt_of_le_of_lt hε_le hlt)
          have hbound : (ε / cw) * |b.coord w (castZ u)| < ω u - l σ hσ (castZ u) := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hcw_pos]
            nlinarith
          have habs : -(b.coord w (castZ u)) ≤ |b.coord w (castZ u)| := neg_le_abs _
          have hmul2 : (ε / cw) * -(b.coord w (castZ u)) ≤ (ε / cw) * |b.coord w (castZ u)| :=
            mul_le_mul_of_nonneg_left habs (div_nonneg hε_pos.le hcw_pos.le)
          simp only [l', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          linarith
  exact ⟨hcard', hli', hnn', hcov', hreg'⟩

/-! ### Section 2: Pair-swap symmetry, chamber subdivision, and orbit pulling -/

/-- Swap each adjacent coordinate pair `(2j, 2j + 1)` in `Fin (2 * m)`. -/
def flipPair {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

/-- `flipPair` preserves the pair index `i.val / 2`. -/
@[simp] lemma flipPair_div_two {m : ℕ} (i : Fin (2 * m)) :
    (flipPair i).val / 2 = i.val / 2 := by
  unfold flipPair; split_ifs <;> dsimp only <;> omega

/-- `flipPair` is an involution. -/
@[simp] lemma flipPair_flipPair {m : ℕ} (i : Fin (2 * m)) : flipPair (flipPair i) = i := by
  by_cases h : i.val % 2 = 0
  · have h1 : flipPair i = ⟨i.val + 1, by omega⟩ := by simp [flipPair, h]
    rw [h1]
    have h2 : ¬ (i.val + 1) % 2 = 0 := by omega
    ext; simp [flipPair, h2]
  · have h1 : flipPair i = ⟨i.val - 1, by omega⟩ := by simp [flipPair, h]
    rw [h1]
    have h2 : (i.val - 1) % 2 = 0 := by omega
    ext; simp [flipPair, h2]; omega

/-- Involutive coordinate permutation swapping `(2j, 2j + 1)` whenever `s j = true`. -/
def swapPerm {m : ℕ} (s : Fin m → Bool) : Equiv.Perm (Fin (2 * m)) where
  toFun i := if s ⟨i.val / 2, by omega⟩ then flipPair i else i
  invFun i := if s ⟨i.val / 2, by omega⟩ then flipPair i else i
  left_inv i := by
    by_cases hs : s ⟨i.val / 2, by omega⟩ = true
    · simp only [hs, ↓reduceIte]
      have hdiv : (⟨(flipPair i).val / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
        Fin.ext (flipPair_div_two i)
      rw [hdiv, hs]; simp [flipPair_flipPair]
    · simp [hs]
  right_inv i := by
    by_cases hs : s ⟨i.val / 2, by omega⟩ = true
    · simp only [hs, ↓reduceIte]
      have hdiv : (⟨(flipPair i).val / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
        Fin.ext (flipPair_div_two i)
      rw [hdiv, hs]; simp [flipPair_flipPair]
    · simp [hs]

private lemma swapPerm_invol {m : ℕ} (s : Fin m → Bool) (i : Fin (2 * m)) :
    swapPerm s (swapPerm s i) = i :=
  (swapPerm s).left_inv i

private lemma swapPerm_eq_iff {m : ℕ} (s : Fin m → Bool) (i j : Fin (2 * m)) :
    swapPerm s j = i ↔ j = swapPerm s i :=
  ⟨fun h ↦ by rw [← swapPerm_invol s j, h], fun h ↦ by rw [h, swapPerm_invol]⟩

/-- Action of pair-swaps `s : Fin m → Bool` on integer vectors `Fin (2 * m) → ℤ`. -/
def swapAct {m : ℕ} (s : Fin m → Bool) (v : Fin (2 * m) → ℤ) : Fin (2 * m) → ℤ :=
  fun i ↦ v (swapPerm s i)

/-- Coordinate evaluation of `swapAct`. -/
@[simp] lemma swapAct_apply {m : ℕ} (s : Fin m → Bool) (v : Fin (2 * m) → ℤ) (i : Fin (2 * m)) :
    swapAct s v i = v (swapPerm s i) := rfl

/-- `swapAct s` is an involution. -/
@[simp] lemma swapAct_invol {m : ℕ} (s : Fin m → Bool) (v : Fin (2 * m) → ℤ) :
    swapAct s (swapAct s v) = v := by
  ext i; exact congrArg v (swapPerm_invol s i)

/-- `swapAct s` is injective. -/
lemma swapAct_injective {m : ℕ} (s : Fin m → Bool) :
    Function.Injective (swapAct (m := m) s) :=
  Function.LeftInverse.injective (swapAct_invol s)

/-- `swapAct` at the all-`false` vector is the identity. -/
@[simp] lemma swapAct_false {m : ℕ} (v : Fin (2 * m) → ℤ) :
    swapAct (fun _ : Fin m ↦ false) v = v := by
  ext i; simp [swapAct, swapPerm]

private lemma swapAct_comp {m : ℕ} (s t : Fin m → Bool) (v : Fin (2 * m) → ℤ) :
    swapAct s (swapAct t v) = swapAct (fun j ↦ xor (s j) (t j)) v := by
  ext i
  simp only [swapAct, swapPerm, Equiv.coe_fn_mk]
  by_cases hs : s ⟨i.val / 2, by omega⟩ = true <;>
    by_cases ht : t ⟨i.val / 2, by omega⟩ = true
  · simp [hs, ht, flipPair_flipPair]
  · simp [hs, ht]
  · simp [hs, ht]
  · simp [hs, ht]

private def swapActR {m : ℕ} (s : Fin m → Bool) :
    (Fin (2 * m) → ℝ) ≃ₗ[ℝ] (Fin (2 * m) → ℝ) where
  toFun x i := x (swapPerm s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x i := x (swapPerm s i)
  left_inv x := by ext i; exact congrArg x (swapPerm_invol s i)
  right_inv x := by ext i; exact congrArg x (swapPerm_invol s i)

private lemma swapActR_invol {m : ℕ} (s : Fin m → Bool) (x : Fin (2 * m) → ℝ) :
    swapActR s (swapActR s x) = x := by
  ext i; exact congrArg x (swapPerm_invol s i)

private lemma swapActR_castZ {m : ℕ} (s : Fin m → Bool) (v : Fin (2 * m) → ℤ) :
    swapActR s (castZ v) = castZ (swapAct s v) := rfl

private lemma mem_finsetCone_image_swapAct {m : ℕ} (s : Fin m → Bool)
    (σ : Finset (Fin (2 * m) → ℤ)) (x : Fin (2 * m) → ℝ) :
    x ∈ finsetCone (σ.image (swapAct s)) ↔ swapActR s x ∈ finsetCone σ := by
  classical
  constructor
  · intro hx
    rw [mem_finsetCone_iff] at hx ⊢
    obtain ⟨c, hc0, rfl⟩ := hx
    refine ⟨fun u ↦ c (swapAct s u), fun u hu ↦ hc0 _ (Finset.mem_image_of_mem _ hu), ?_⟩
    rw [Finset.sum_image (fun a _ b _ h ↦ swapAct_injective s h), map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, swapActR_castZ, swapAct_invol]
  · intro hx
    rw [mem_finsetCone_iff] at hx ⊢
    obtain ⟨c, hc0, hx_eq⟩ := hx
    refine ⟨fun u ↦ c (swapAct s u), fun u hu ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      dsimp only; rw [swapAct_invol]; exact hc0 w hw
    · rw [Finset.sum_image (fun a _ b _ h ↦ swapAct_injective s h)]
      have h2 := congrArg (swapActR s) hx_eq
      rw [swapActR_invol] at h2
      rw [h2, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only; rw [swapAct_invol, map_smul, swapActR_castZ]

/-- Membership in the canonical chamber `{v ≥ 0 | ∀ j, v_{2j+1} ≤ v_{2j}}`. -/
def inChamber {m : ℕ} (v : Fin (2 * m) → ℤ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∀ j : Fin m, v ⟨2 * j.val + 1, by omega⟩ ≤ v ⟨2 * j.val, by omega⟩

/-- Characterization of `inChamber`. -/
lemma inChamber_iff {m : ℕ} {v : Fin (2 * m) → ℤ} :
    inChamber v ↔
      (∀ i, 0 ≤ v i) ∧ ∀ j : Fin m, v ⟨2 * j.val + 1, by omega⟩ ≤ v ⟨2 * j.val, by omega⟩ :=
  Iff.rfl

private def inChamberR {m : ℕ} (x : Fin (2 * m) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ j : Fin m, x ⟨2 * j.val + 1, by omega⟩ ≤ x ⟨2 * j.val, by omega⟩

private lemma inChamberR_of_mem_finsetCone {m : ℕ} {σ : Finset (Fin (2 * m) → ℤ)}
    (hσ : ∀ u ∈ σ, inChamber u) {x : Fin (2 * m) → ℝ} (hx : x ∈ finsetCone σ) :
    inChamberR x := by
  rw [mem_finsetCone_iff] at hx
  obtain ⟨c, hc0, rfl⟩ := hx
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun u hu ↦ mul_nonneg (hc0 u hu) (by exact_mod_cast (hσ u hu).1 i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun u hu ↦
      mul_le_mul_of_nonneg_left (by exact_mod_cast (hσ u hu).2 j) (hc0 u hu)

private lemma pullOne_image_swapAct {m : ℕ} (s : Fin m → Bool)
    {σ : Finset (Fin (2 * m) → ℤ)} (hcard : σ.card = 2 * m)
    (hli : LinearIndependent ℝ (fun u : σ ↦ castZ u.1)) (v : Fin (2 * m) → ℤ) :
    pullOne (2 * m) (σ.image (swapAct s)) (swapAct s v) =
      (pullOne (2 * m) σ v).image (fun τ ↦ τ.image (swapAct s)) := by
  classical
  let σs := σ.image (swapAct s)
  have hcard_s : σs.card = 2 * m := by
    rw [Finset.card_image_of_injective _ (swapAct_injective s), hcard]
  let e : σ ≃ σs :=
    { toFun := fun z ↦ ⟨swapAct s z.1, Finset.mem_image_of_mem _ z.2⟩
      invFun := fun z ↦ ⟨swapAct s z.1, by
        rcases Finset.mem_image.mp z.2 with ⟨w, hw, hwz⟩
        rw [← hwz, swapAct_invol]; exact hw⟩
      left_inv := fun z ↦ Subtype.ext (swapAct_invol s z.1)
      right_inv := fun z ↦ Subtype.ext (swapAct_invol s z.1) }
  have hli_s : LinearIndependent ℝ (fun u : σs ↦ castZ u.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∑ u : σ, g (e u) • castZ u.1 = 0 := by
      have h1 := congrArg (swapActR s) hg
      rw [map_zero, map_sum] at h1
      rw [← h1]
      refine (Fintype.sum_equiv e (fun u : σ ↦ g (e u) • castZ u.1)
        (fun u : σs ↦ swapActR s (g u • castZ u.1)) fun u ↦ ?_)
      rw [map_smul, swapActR_castZ]; simp [e, swapAct_invol]
    have hg0 := (Fintype.linearIndependent_iff.mp hli) _ h0
    intro u
    have := hg0 (e.symm u); rwa [e.apply_symm_apply] at this
  have hrepr_eq : ∀ u : σ,
      (simplexBasis hcard_s hli_s).repr (castZ (swapAct s v)) (e u) =
      (simplexBasis hcard hli).repr (castZ v) u := by
    intro u
    let b := simplexBasis hcard hli
    have hsum : ∑ w : σs, b.repr (castZ v) (e.symm w) • castZ w.1 = castZ (swapAct s v) := by
      rw [← Fintype.sum_equiv e (fun z : σ ↦ b.repr (castZ v) z • castZ (swapAct s z.1))
        (fun w : σs ↦ b.repr (castZ v) (e.symm w) • castZ w.1) (fun z ↦ by
          rw [e.symm_apply_apply]; rfl)]
      have h2 := congrArg (swapActR s) (b.sum_repr (castZ v))
      rw [map_sum, swapActR_castZ] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, simplexBasis_apply, swapActR_castZ]
    have h := simplexBasis_repr_eq_of_sum hcard_s hli_s hsum (e u)
    rwa [e.symm_apply_apply] at h
  by_cases hvc : castZ v ∈ finsetCone σ
  · have hvc_s : castZ (swapAct s v) ∈ finsetCone σs := by
      rw [mem_finsetCone_image_swapAct, swapActR_castZ, swapAct_invol]; exact hvc
    rw [pullOne_of_mem_cone hcard_s hli_s hvc_s, pullOne_of_mem_cone hcard hli hvc]
    ext τ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨w, hw_s, hw_pos, rfl⟩
      rcases Finset.mem_image.mp hw_s with ⟨u, hu, rfl⟩
      have heu : e ⟨u, hu⟩ = ⟨swapAct s u, hw_s⟩ := rfl
      rw [← heu, hrepr_eq ⟨u, hu⟩] at hw_pos
      refine ⟨insert v (σ.erase u), ⟨u, hu, hw_pos, rfl⟩, ?_⟩
      rw [Finset.image_insert, Finset.image_erase (swapAct_injective s)]
    · rintro ⟨_, ⟨u, hu, hu_pos, rfl⟩, rfl⟩
      refine ⟨swapAct s u, Finset.mem_image_of_mem _ hu, ?_, ?_⟩
      · have heu : e ⟨u, hu⟩ = ⟨swapAct s u, Finset.mem_image_of_mem _ hu⟩ := rfl
        rw [← heu, hrepr_eq ⟨u, hu⟩]; exact hu_pos
      · rw [Finset.image_insert, Finset.image_erase (swapAct_injective s)]
  · have hvc_s : castZ (swapAct s v) ∉ finsetCone σs := by
      rw [mem_finsetCone_image_swapAct, swapActR_castZ, swapAct_invol]; exact hvc
    rw [pullOne_of_not_mem_cone hcard_s hli_s hvc_s, pullOne_of_not_mem_cone hcard hli hvc]
    simp [σs]

/-- Lift a collection `T₀` of chamber simplices across all `2 ^ m` pair-swap chambers. -/
noncomputable def orbitLift {m : ℕ} (T₀ : Finset (Finset (Fin (2 * m) → ℤ))) :
    Finset (Finset (Fin (2 * m) → ℤ)) := by
  classical
  exact Finset.univ.biUnion (fun s : Fin m → Bool ↦ T₀.image (fun σ ↦ σ.image (swapAct s)))

/-- Membership characterization of `orbitLift`. -/
@[simp] lemma mem_orbitLift_iff {m : ℕ} {T₀ : Finset (Finset (Fin (2 * m) → ℤ))}
    {σ : Finset (Fin (2 * m) → ℤ)} :
    σ ∈ orbitLift T₀ ↔ ∃ s : Fin m → Bool, ∃ ρ ∈ T₀, ρ.image (swapAct s) = σ := by
  classical
  simp only [orbitLift, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

/-- Pulling an orbit-separated chamber ray `v` across all `2 ^ m` chambers preserves regularity
and commutes with `orbitLift`. -/
theorem orbit_pull_preserves_regular {m : ℕ}
    {T₀ : Finset (Finset (Fin (2 * m) → ℤ))}
    (hT_reg : IsRegTriang (2 * m) (orbitLift T₀))
    (hT_ch : ∀ σ ∈ T₀, ∀ u ∈ σ, inChamber u)
    {v : Fin (2 * m) → ℤ} (hv0 : v ≠ 0) (hv_ch : inChamber v)
    (hv_sep : ∀ s : Fin m → Bool, inChamber (swapAct s v) → swapAct s v = v)
    (hv_new : ∀ σ ∈ T₀, v ∉ σ) :
    IsRegTriang (2 * m) (orbitLift (pullSet (2 * m) T₀ v)) := by
  classical
  have hT₀_sub : T₀ ⊆ orbitLift T₀ := fun σ hσ ↦
    mem_orbitLift_iff.mpr ⟨fun _ ↦ false, σ, hσ, by ext u; simp [swapAct_false]⟩
  have hT₀_card : ∀ σ ∈ T₀, σ.card = 2 * m := fun σ hσ ↦ hT_reg.1 σ (hT₀_sub hσ)
  have hT₀_li : ∀ σ ∈ T₀, LinearIndependent ℝ (fun u : σ ↦ castZ u.1) :=
    fun σ hσ ↦ hT_reg.2.1 σ (hT₀_sub hσ)
  have hpull_ch : ∀ τ ∈ pullSet (2 * m) T₀ v, ∀ u ∈ τ, inChamber u := by
    intro τ hτ u hu
    rcases mem_pullSet_iff.mp hτ with ⟨σ, hσ, hmem⟩
    by_cases hvc : castZ v ∈ finsetCone σ
    · rw [pullOne_of_mem_cone (hT₀_card σ hσ) (hT₀_li σ hσ) hvc] at hmem
      rcases Finset.mem_image.mp hmem with ⟨w, _, rfl⟩
      rcases Finset.mem_insert.mp hu with rfl | her
      · exact hv_ch
      · exact hT_ch σ hσ u (Finset.mem_of_mem_erase her)
    · rw [pullOne_of_not_mem_cone (hT₀_card σ hσ) (hT₀_li σ hσ) hvc] at hmem
      rw [Finset.mem_singleton.mp hmem] at hu; exact hT_ch σ hσ u hu
  have hnot_other : ∀ (σ : Finset (Fin (2 * m) → ℤ)), (∀ u ∈ σ, inChamber u) →
      ∀ s t : Fin m → Bool, swapAct s v ≠ swapAct t v →
        castZ (swapAct t v) ∉ finsetCone (σ.image (swapAct s)) := by
    intro σ hσ s t hne hmem
    rw [mem_finsetCone_image_swapAct, swapActR_castZ] at hmem
    have hchR := inChamberR_of_mem_finsetCone hσ hmem
    have hchZ : inChamber (swapAct s (swapAct t v)) :=
      ⟨fun i ↦ by have h := hchR.1 i; rw [castZ_apply] at h; exact_mod_cast h,
        fun j ↦ Int.cast_le.mp (hchR.2 j)⟩
    rw [swapAct_comp] at hchZ
    have heq := hv_sep _ hchZ
    rw [← swapAct_comp] at heq
    have := congrArg (swapAct s) heq
    rw [swapAct_invol] at this
    exact hne this.symm
  let state (L : List (Fin (2 * m) → ℤ)) : Finset (Finset (Fin (2 * m) → ℤ)) :=
    Finset.univ.biUnion (fun s : Fin m → Bool ↦
      (if swapAct s v ∈ L then pullSet (2 * m) T₀ v else T₀).image
        (fun σ ↦ σ.image (swapAct s)))
  have hstate_ind : ∀ L : List (Fin (2 * m) → ℤ), L.Nodup →
      (∀ w ∈ L, ∃ t : Fin m → Bool, w = swapAct t v) →
      IsRegTriang (2 * m) (state L) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      simpa [state, orbitLift] using hT_reg
    | cons w L' ih =>
      intro hnod horb
      rw [List.nodup_cons] at hnod
      have hreg' := ih hnod.2 (fun u hu ↦ horb u (List.mem_cons_of_mem w hu))
      obtain ⟨t, rfl⟩ := horb w (List.mem_cons_self ..)
      have hw0 : swapAct t v ≠ 0 := fun h ↦ hv0 (by
        have := congrArg (swapAct t) h; rw [swapAct_invol] at this
        ext i; simpa [swapAct] using congrFun this i)
      have hw_nn : castZ (swapAct t v) ∈ nonnegOrthant (2 * m) :=
        mem_nonnegOrthant_iff.mpr fun i ↦ by
          rw [castZ_apply, swapAct_apply]; exact_mod_cast hv_ch.1 (swapPerm t i)
      have hw_new : ∀ σ' ∈ state L', swapAct t v ∉ σ' := by
        intro σ' hσ' hmem
        rcases Finset.mem_biUnion.mp hσ' with ⟨s, _, himg⟩
        rcases Finset.mem_image.mp himg with ⟨σ, hσ, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
        have hch_u : inChamber u := by
          split_ifs at hσ with hsL
          · exact hpull_ch σ hσ u hu
          · exact hT_ch σ hσ u hu
        have hch_st : inChamber (swapAct (fun j ↦ xor (s j) (t j)) v) := by
          rw [← swapAct_comp, ← hu_eq, swapAct_invol]; exact hch_u
        have hsep := hv_sep _ hch_st
        rw [← swapAct_comp] at hsep
        have hst : swapAct s v = swapAct t v := by
          have := congrArg (swapAct s) hsep; rw [swapAct_invol] at this; exact this.symm
        have hs_not : swapAct s v ∉ L' := hst.symm ▸ hnod.1
        simp only [hs_not, ↓reduceIte] at hσ
        have huv : u = v := by
          have := congrArg (swapAct s) hu_eq; rw [swapAct_invol] at this
          rw [this, hsep]
        exact hv_new σ hσ (huv ▸ hu)
      have hpull_reg := pull_preserves_regular hreg' hw0 hw_nn hw_new
      have hstate_eq : pullSet (2 * m) (state L') (swapAct t v) =
          state (swapAct t v :: L') := by
        ext τ
        simp only [pullSet, state, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨σ', ⟨s, hσ'⟩, hτ⟩
          rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
          refine ⟨s, ?_⟩
          by_cases hst : swapAct s v = swapAct t v
          · have hs_not : swapAct s v ∉ L' := hst.symm ▸ hnod.1
            simp only [hs_not, ↓reduceIte] at hσ
            have hs_in : swapAct s v ∈ swapAct t v :: L' := by
              rw [hst]; exact List.mem_cons_self ..
            simp only [hs_in, ↓reduceIte, Finset.mem_image]
            rw [← hst, pullOne_image_swapAct s (hT₀_card σ hσ) (hT₀_li σ hσ) v] at hτ
            rcases Finset.mem_image.mp hτ with ⟨ρ, hρ, rfl⟩
            exact ⟨ρ, mem_pullSet_iff.mpr ⟨σ, hσ, hρ⟩, rfl⟩
          · have hch_σ : ∀ u ∈ σ, inChamber u := by
              split_ifs at hσ with hsL
              · exact hpull_ch σ hσ
              · exact hT_ch σ hσ
            have hnot_c := hnot_other σ hch_σ s t hst
            have hσ'_in : σ.image (swapAct s) ∈ state L' :=
              Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ hσ⟩
            rw [pullOne_of_not_mem_cone (hreg'.1 _ hσ'_in) (hreg'.2.1 _ hσ'_in) hnot_c] at hτ
            rw [Finset.mem_singleton.mp hτ]
            have hmem_iff : (swapAct s v ∈ swapAct t v :: L') ↔ (swapAct s v ∈ L') := by
              simp [hst]
            simp only [hmem_iff]
            exact Finset.mem_image_of_mem _ hσ
        · rintro ⟨s, hτ⟩
          rcases Finset.mem_image.mp hτ with ⟨ρ, hρ, rfl⟩
          by_cases hst : swapAct s v = swapAct t v
          · have hs_in : swapAct s v ∈ swapAct t v :: L' := by
              rw [hst]; exact List.mem_cons_self ..
            have hs_not : swapAct s v ∉ L' := hst.symm ▸ hnod.1
            simp only [hs_in, ↓reduceIte] at hρ
            rcases mem_pullSet_iff.mp hρ with ⟨σ, hσ, hρ_in⟩
            refine ⟨σ.image (swapAct s), ⟨s, ?_⟩, ?_⟩
            · simp only [hs_not, ↓reduceIte]; exact Finset.mem_image_of_mem _ hσ
            · rw [← hst, pullOne_image_swapAct s (hT₀_card σ hσ) (hT₀_li σ hσ) v]
              exact Finset.mem_image_of_mem _ hρ_in
          · have hmem_iff : (swapAct s v ∈ swapAct t v :: L') ↔ (swapAct s v ∈ L') := by
              simp [hst]
            simp only [hmem_iff] at hρ
            have hch_ρ : ∀ u ∈ ρ, inChamber u := by
              split_ifs at hρ with hsL
              · exact hpull_ch ρ hρ
              · exact hT_ch ρ hρ
            have hnot_c := hnot_other ρ hch_ρ s t hst
            have hρ'_in : ρ.image (swapAct s) ∈ state L' :=
              Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ hρ⟩
            refine ⟨ρ.image (swapAct s), ⟨s, Finset.mem_image_of_mem _ hρ⟩, ?_⟩
            rw [pullOne_of_not_mem_cone (hreg'.1 _ hρ'_in) (hreg'.2.1 _ hρ'_in) hnot_c]
            exact Finset.mem_singleton_self _
      rwa [hstate_eq] at hpull_reg
  let orbSet : Finset (Fin (2 * m) → ℤ) :=
    (Finset.univ : Finset (Fin m → Bool)).image (fun s ↦ swapAct s v)
  have hfull := hstate_ind orbSet.toList (Finset.nodup_toList orbSet) (fun w hw ↦ by
    rw [Finset.mem_toList] at hw
    rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩)
  have hfull_eq : state orbSet.toList = orbitLift (pullSet (2 * m) T₀ v) := by
    ext τ
    simp only [state, orbitLift, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine exists_congr fun s ↦ ?_
    have hs_mem : swapAct s v ∈ orbSet.toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    simp [hs_mem]
  rwa [hfull_eq] at hfull

/-! ### Stage 1: Initial chamber subdivision `{4 e_0, ..., 4 e_{2m-1}}` → `orbitLift {C₀}` -/

/-- Spanning rays of canonical chamber `C₀`: `4 e_{2j}` and `2 (e_{2j} + e_{2j+1})`. -/
def chamberInitRow (m : ℕ) : Fin (2 * m) → Fin (2 * m) → ℤ := fun i ↦
  if i.val % 2 = 0 then (4 : ℤ) • Pi.single i 1
  else (2 : ℤ) • pairVec ⟨i.val - 1, by omega⟩ i

/-- Definitional unfolding of `chamberInitRow`. -/
lemma chamberInitRow_def (m : ℕ) (i : Fin (2 * m)) :
    chamberInitRow m i =
      if i.val % 2 = 0 then (4 : ℤ) • Pi.single i 1
      else (2 : ℤ) • pairVec ⟨i.val - 1, by omega⟩ i := rfl

private def stageOneRow (m k : ℕ) (s : Fin m → Bool) : Fin (2 * m) → Fin (2 * m) → ℤ := fun i ↦
  if i.val / 2 < k then
    if h : i.val % 2 = 0 then
      if s ⟨i.val / 2, by omega⟩ then (4 : ℤ) • Pi.single ⟨i.val + 1, by omega⟩ 1
      else (4 : ℤ) • Pi.single i 1
    else (2 : ℤ) • pairVec ⟨i.val - 1, by omega⟩ i
  else (4 : ℤ) • Pi.single i 1

private lemma stageOneRow_eq_swapAct_chamberInit {m : ℕ} (s : Fin m → Bool) (i : Fin (2 * m)) :
    stageOneRow m m s i = swapAct s (chamberInitRow m i) := by
  ext j
  have hlt : i.val / 2 < m := by omega
  simp only [stageOneRow, hlt, ↓reduceIte, swapAct, chamberInitRow]
  by_cases he : i.val % 2 = 0
  · simp only [he, ↓reduceDIte, ↓reduceIte]
    by_cases hs : s ⟨i.val / 2, by omega⟩ = true
    · have hsp : swapPerm s i = ⟨i.val + 1, by omega⟩ := by
        simp [swapPerm, hs, flipPair, he]
      simp only [hs, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply, swapPerm_eq_iff, hsp]
    · have hsp : swapPerm s i = i := by simp [swapPerm, hs]
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        swapPerm_eq_iff, hsp]
  · simp only [he, ↓reduceDIte, ↓reduceIte, Pi.smul_apply, smul_eq_mul, pairVec_apply,
      Pi.single_apply, swapPerm_eq_iff]
    have hdiv_i : (⟨(i.val - 1) / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    by_cases hs : s ⟨i.val / 2, by omega⟩ = true
    · have hsp1 : swapPerm s i = ⟨i.val - 1, by omega⟩ := by
        simp [swapPerm, hs, flipPair, he]
      have hsp2 : swapPerm s ⟨i.val - 1, by omega⟩ = i := by
        have he1 : (i.val - 1) % 2 = 0 := by omega
        simp only [swapPerm, Equiv.coe_fn_mk, hdiv_i, hs, ↓reduceIte, flipPair, he1]
        exact Fin.ext (by dsimp; omega)
      rw [hsp1, hsp2, add_comm]
    · have hsp1 : swapPerm s i = i := by simp [swapPerm, hs]
      have hsp2 : swapPerm s ⟨i.val - 1, by omega⟩ = ⟨i.val - 1, by omega⟩ := by
        simp [swapPerm, hdiv_i, hs]
      rw [hsp1, hsp2]

/-- The determinant of `chamberInitRow m` equals `8 ^ m`. -/
theorem chamberInitRow_det (m : ℕ) :
    (Matrix.of (chamberInitRow m)).det = (8 : ℤ) ^ m := by
  have hlt : (Matrix.of (chamberInitRow m)).IsLowerTriangular := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    simp only [Matrix.of_apply, chamberInitRow]
    split_ifs with he
    · have hne : j ≠ i := fun h ↦ by subst h; omega
      simp [Pi.single_eq_of_ne hne]
    · have hne1 : j ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : j ≠ i := fun h ↦ by subst h; omega
      simp [pairVec_apply, hne1, hne2]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  have hdiag : ∀ i : Fin (2 * m), Matrix.of (chamberInitRow m) i i =
      if i.val % 2 = 0 then 4 else 2 := fun i ↦ by
    simp only [Matrix.of_apply, chamberInitRow]
    split_ifs with he
    · simp
    · have hne : i ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [pairVec_apply, hne]
  simp_rw [hdiag]
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  rw [← Fintype.prod_equiv e (fun p ↦ if (e p).val % 2 = 0 then (4 : ℤ) else 2) _ (fun _ ↦ rfl)]
  rw [Fintype.prod_prod_type]
  have hinner : ∀ a : Fin m,
      (∏ b : Fin 2, if (e (a, b)).val % 2 = 0 then (4 : ℤ) else 2) = 8 := fun a ↦ by
    rw [Fin.prod_univ_two]
    have h0 : (e (a, 0)).val % 2 = 0 := by simp [e]
    have h1 : (e (a, 1)).val % 2 ≠ 0 := by simp [e]
    simp [h0, h1]
  simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Stage 1: the `2 ^ m` chambers `orbitLift {Finset.univ.image (chamberInitRow m)}` form a
regular simplicial triangulation of `nonnegOrthant (2 * m)`. -/
theorem stageOne_regular (m : ℕ) :
    IsRegTriang (2 * m) (orbitLift {Finset.univ.image (chamberInitRow m)}) := by
  classical
  let T (k : ℕ) : Finset (Finset (Fin (2 * m) → ℤ)) :=
    (Finset.univ : Finset (Fin m → Bool)).image (fun s ↦ Finset.univ.image (stageOneRow m k s))
  have hbase : IsRegTriang (2 * m) (T 0) := by
    let e4 : Fin (2 * m) → Fin (2 * m) → ℤ := fun i ↦ (4 : ℤ) • Pi.single i 1
    have hT0 : T 0 = {Finset.univ.image e4} := by
      ext σ; simp only [T, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl⟩; exact Finset.image_congr fun i _ ↦ by simp [stageOneRow, e4]
      · rintro rfl
        exact ⟨fun _ ↦ false, Finset.image_congr fun i _ ↦ by simp [stageOneRow, e4]⟩
    have he4_inj : Function.Injective e4 := fun a b h ↦ by
      by_contra hne
      have := congrFun h a; simp [e4, Pi.single_eq_of_ne hne] at this
    have hcard : (Finset.univ.image e4).card = 2 * m := by
      rw [Finset.card_image_of_injective _ he4_inj, Finset.card_univ, Fintype.card_fin]
    have hli : LinearIndependent ℝ (fun u : Finset.univ.image e4 ↦ castZ u.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc u
      rcases Finset.mem_image.mp u.2 with ⟨i, _, hi⟩
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      rw [Finset.sum_eq_single u (fun w _ hw ↦ by
        rcases Finset.mem_image.mp w.2 with ⟨j, _, hj⟩
        have hji : i ≠ j := fun h ↦ hw (Subtype.ext (by rw [← hi, ← hj, h]))
        simp [← hj, castZ, e4, Pi.single_eq_of_ne hji])
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hci
      simp only [← hi, castZ, e4, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Int.cast_ofNat] at hci
      linarith
    rw [hT0]
    refine ⟨fun σ hσ ↦ (Finset.mem_singleton.mp hσ) ▸ hcard,
      fun σ hσ ↦ (Finset.mem_singleton.mp hσ) ▸ hli,
      fun σ hσ u hu ↦ ?_, ?_, ⟨fun _ ↦ 0, fun σ hσ ↦ ?_⟩⟩
    · rw [Finset.mem_singleton.mp hσ] at hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      refine ⟨fun h0 ↦ by have := congrFun h0 i; simp [e4] at this,
        mem_nonnegOrthant_iff.mpr fun j ↦ ?_⟩
      simp only [castZ, e4, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> norm_num
    · ext x
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_singleton, exists_eq_left,
        mem_finsetCone_iff, mem_nonnegOrthant_iff]
      constructor
      · rintro ⟨c, hc0, rfl⟩ i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg fun u hu ↦ mul_nonneg (hc0 u hu) ?_
        rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
        simp only [e4, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> norm_num
      · intro hx
        refine ⟨fun u ↦ if h : ∃ i, e4 i = u then x h.choose / 4 else 0, fun u _ ↦ ?_, ?_⟩
        · dsimp only; split_ifs with h
          · exact div_nonneg (hx _) (by norm_num)
          · exact le_refl 0
        · rw [Finset.sum_image (fun a _ b _ h ↦ he4_inj h)]
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            simp [e4, Pi.single_eq_of_ne hji.symm])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          have hex : ∃ j, e4 j = e4 i := ⟨i, rfl⟩
          simp only [hex, ↓reduceDIte, he4_inj hex.choose_spec, e4, Pi.smul_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one, Int.cast_ofNat]
          ring
    · rw [Finset.mem_singleton.mp hσ]
      exact ⟨0, fun _ _ ↦ rfl, fun τ hτ u hu hnot ↦ (hnot (Finset.mem_singleton.mp hτ ▸ hu)).elim⟩
  have hstep : ∀ k ≤ m, IsRegTriang (2 * m) (T k) := by
    intro k
    induction k with
    | zero => intro _; exact hbase
    | succ k ih =>
      intro hkm
      have hreg := ih (Nat.le_of_succ_le hkm)
      let i0 : Fin (2 * m) := ⟨2 * k, by omega⟩
      let i1 : Fin (2 * m) := ⟨2 * k + 1, by omega⟩
      let vk : Fin (2 * m) → ℤ := (2 : ℤ) • pairVec i0 i1
      have hvk0 : vk ≠ 0 := fun h ↦ by
        have := congrFun h i0
        simp [vk, pairVec_apply, i0, i1, Fin.ext_iff] at this
      have hvk_nn : castZ vk ∈ nonnegOrthant (2 * m) :=
        mem_nonnegOrthant_iff.mpr fun j ↦ by
          have := mem_nonnegOrthant_iff.mp (pairVec_nonneg i0 i1) j
          simp only [castZ, vk, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]; linarith
      have hvk_new : ∀ σ ∈ T k, vk ∉ σ := by
        intro σ hσ hmem
        rcases Finset.mem_image.mp hσ with ⟨s, _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        have h0 := congrFun hi i0
        have h1 := congrFun hi i1
        have hi01 : i0 ≠ i1 := fun h ↦ by
          have := congrArg Fin.val h; simp [i0, i1] at this
        have hv0 : vk i0 = 2 := by simp [vk, pairVec_apply, hi01]
        have hv1 : vk i1 = 2 := by simp [vk, pairVec_apply, hi01.symm]
        rw [hv0] at h0; rw [hv1] at h1
        simp only [stageOneRow] at h0 h1
        by_cases hik : i.val / 2 < k
        · have hni0 : i0 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [i0] at this; omega
          have hni0m : i0 ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp [i0] at this; omega
          simp only [hik, ↓reduceIte] at h0
          split_ifs at h0 with he
          · have hni0p : i0 ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp [i0] at this; omega
            simp [Pi.single_eq_of_ne hni0p] at h0
          · simp [Pi.single_eq_of_ne hni0] at h0
          · simp [pairVec_apply, hni0m, hni0] at h0
        · simp only [hik, ↓reduceIte] at h0 h1
          by_cases hA : i0 = i
          · subst hA; simp [hi01.symm] at h1
          · simp [hA] at h0
      have hpull := pull_preserves_regular hreg hvk0 hvk_nn hvk_new
      have hTk1 : pullSet (2 * m) (T k) vk = T (k + 1) := by
        have hsplit : ∀ s : Fin m → Bool,
            pullOne (2 * m) (Finset.univ.image (stageOneRow m k s)) vk =
              {Finset.univ.image (stageOneRow m (k + 1) (Function.update s ⟨k, by omega⟩ false)),
               Finset.univ.image (stageOneRow m (k + 1)
                 (Function.update s ⟨k, by omega⟩ true))} := by
          intro s
          let σ := Finset.univ.image (stageOneRow m k s)
          have hσ_in : σ ∈ T k := Finset.mem_image_of_mem _ (Finset.mem_univ s)
          have hcard := hreg.1 σ hσ_in
          have hli := hreg.2.1 σ hσ_in
          have hinj : Function.Injective (stageOneRow m k s) := by
            have hcard_eq : (Finset.univ.image (stageOneRow m k s)).card =
                (Finset.univ : Finset (Fin (2 * m))).card := by
              rw [hcard, Finset.card_univ, Fintype.card_fin]
            exact fun a b h ↦
              Finset.card_image_iff.mp hcard_eq (Finset.mem_univ a) (Finset.mem_univ b) h
          have hrow0 : stageOneRow m k s i0 = (4 : ℤ) • Pi.single i0 1 := by
            have : ¬ i0.val / 2 < k := by simp [i0]
            simp [stageOneRow, this]
          have hrow1 : stageOneRow m k s i1 = (4 : ℤ) • Pi.single i1 1 := by
            have : ¬ i1.val / 2 < k := by simp [i1]; omega
            simp [stageOneRow, this]
          have hcomb : ∑ u : σ, (if u.1 = stageOneRow m k s i0 ∨ u.1 = stageOneRow m k s i1
              then (1 / 2 : ℝ) else 0) • castZ u.1 = castZ vk := by
            trans ∑ u ∈ σ, (if u = stageOneRow m k s i0 ∨ u = stageOneRow m k s i1
                then (1 / 2 : ℝ) else 0) • castZ u
            · exact Finset.sum_coe_sort σ (fun u ↦ (if u = stageOneRow m k s i0 ∨
                u = stageOneRow m k s i1 then (1 / 2 : ℝ) else 0) • castZ u)
            rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have hi1_er : i1 ∈ Finset.univ.erase i0 :=
              Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this,
                Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hi1_er]
            have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1,
                (if stageOneRow m k s x = stageOneRow m k s i0 ∨
                    stageOneRow m k s x = stageOneRow m k s i1 then (1 / 2 : ℝ) else 0) •
                  castZ (stageOneRow m k s x) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                have h1 := (Finset.mem_erase.mp hx).1
                have h0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
                simp [hinj.eq_iff, h0, h1]
            rw [hrest, add_zero]
            ext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, true_or, or_true, ↓reduceIte,
              hrow0, hrow1, castZ, vk, pairVec_apply, Pi.single_apply, Int.cast_mul,
              Int.cast_ofNat, Int.cast_add]
            split_ifs <;> norm_num
          have hrepr : ∀ u : σ, (simplexBasis hcard hli).repr (castZ vk) u =
              if u.1 = stageOneRow m k s i0 ∨ u.1 = stageOneRow m k s i1 then 1 / 2 else 0 :=
            fun u ↦ simplexBasis_repr_eq_of_sum hcard hli hcomb u
          have hvc : castZ vk ∈ finsetCone σ := (mem_finsetCone_iff_repr_nonneg hcard hli).mpr
            fun u ↦ by rw [hrepr u]; split_ifs <;> norm_num
          rw [pullOne_of_mem_cone hcard hli hvc]
          have hupd_eq : ∀ (b : Bool),
              Finset.univ.image (stageOneRow m (k + 1) (Function.update s ⟨k, by omega⟩ b)) =
                insert vk (σ.erase (stageOneRow m k s (if b then i0 else i1))) := by
            intro b
            have hpt : ∀ i : Fin (2 * m), i ≠ i0 → i ≠ i1 →
                stageOneRow m (k + 1) (Function.update s ⟨k, by omega⟩ b) i =
                  stageOneRow m k s i := fun i hi0 hi1 ↦ by
              have hdiv_ne : i.val / 2 ≠ k := by
                intro hd
                have : i.val = 2 * k ∨ i.val = 2 * k + 1 := by omega
                rcases this with h | h
                · exact hi0 (Fin.ext h)
                · exact hi1 (Fin.ext h)
              have hiff : (i.val / 2 < k + 1) ↔ (i.val / 2 < k) := by omega
              have hupd_ne : (⟨i.val / 2, by omega⟩ : Fin m) ≠ ⟨k, by omega⟩ :=
                fun h ↦ hdiv_ne (congrArg Fin.val h)
              simp only [stageOneRow, hiff, Function.update_of_ne hupd_ne]
            have hi0_eq : stageOneRow m (k + 1) (Function.update s ⟨k, by omega⟩ b) i0 =
                if b then stageOneRow m k s i1 else stageOneRow m k s i0 := by
              have hdiv : (⟨i0.val / 2, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by simp [i0])
              have hlt : i0.val / 2 < k + 1 := by simp [i0]
              have he0 : i0.val % 2 = 0 := by simp [i0]
              have hnext : (⟨i0.val + 1, by omega⟩ : Fin (2 * m)) = i1 := Fin.ext (by simp [i0, i1])
              rw [hrow0, hrow1]
              simp only [stageOneRow, hlt, ↓reduceIte, he0, ↓reduceDIte, hdiv, Function.update_self,
                hnext]
            have hi1_eq : stageOneRow m (k + 1) (Function.update s ⟨k, by omega⟩ b) i1 = vk := by
              have hlt : i1.val / 2 < k + 1 := by simp [i1]; omega
              have he1 : ¬ i1.val % 2 = 0 := by simp [i1]
              have hprev : (⟨i1.val - 1, by omega⟩ : Fin (2 * m)) = i0 := Fin.ext (by simp [i0, i1])
              simp only [stageOneRow, hlt, ↓reduceIte, he1, ↓reduceDIte, hprev, vk]
            ext u
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase, σ]
            constructor
            · rintro ⟨i, rfl⟩
              by_cases h1 : i = i1
              · left; rw [h1, hi1_eq]
              · by_cases h0 : i = i0
                · right
                  rw [h0, hi0_eq]
                  cases b
                  · refine ⟨fun h ↦ ?_, i0, rfl⟩
                    have := hinj h; have := congrArg Fin.val this; simp [i0, i1] at this
                  · refine ⟨fun h ↦ ?_, i1, rfl⟩
                    have := hinj h; have := congrArg Fin.val this; simp [i0, i1] at this
                · right; rw [hpt i h0 h1]
                  refine ⟨fun h ↦ ?_, i, rfl⟩
                  have := hinj h
                  cases b <;> simp_all
            · rintro (rfl | ⟨hne, i, rfl⟩)
              · exact ⟨i1, hi1_eq⟩
              · by_cases h0 : i = i0
                · cases b
                  · exact ⟨i0, by rw [hi0_eq, h0]; rfl⟩
                  · exact (hne (by simp [h0])).elim
                · by_cases h1 : i = i1
                  · cases b
                    · exact (hne (by simp [h1])).elim
                    · exact ⟨i0, by rw [hi0_eq, h1]; rfl⟩
                  · exact ⟨i, hpt i h0 h1⟩
          rw [hupd_eq false, hupd_eq true]
          ext τ
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_insert, Finset.mem_singleton, hrepr]
          constructor
          · rintro ⟨u, hu, hpos, rfl⟩
            by_cases h01 : u = stageOneRow m k s i0 ∨ u = stageOneRow m k s i1
            · rcases h01 with rfl | rfl
              · right; rfl
              · left; rfl
            · simp [h01] at hpos
          · rintro (rfl | rfl)
            · exact ⟨stageOneRow m k s i1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
                by simp, rfl⟩
            · exact ⟨stageOneRow m k s i0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
                by simp, rfl⟩
        ext τ
        simp only [pullSet, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨s, rfl⟩, hτ⟩
          rw [hsplit s] at hτ
          rcases Finset.mem_insert.mp hτ with rfl | hτ2
          · exact ⟨Function.update s ⟨k, by omega⟩ false, rfl⟩
          · exact ⟨Function.update s ⟨k, by omega⟩ true, (Finset.mem_singleton.mp hτ2).symm⟩
        · rintro ⟨s, rfl⟩
          refine ⟨Finset.univ.image (stageOneRow m k s), ⟨s, rfl⟩, ?_⟩
          rw [hsplit s, Finset.mem_insert, Finset.mem_singleton]
          have hupd : Function.update s ⟨k, by omega⟩ (s ⟨k, by omega⟩) = s :=
            Function.update_eq_self _ _
          cases hb : s ⟨k, by omega⟩
          · left; rw [← hb, hupd]
          · right; rw [← hb, hupd]
      rwa [hTk1] at hpull
  have hTm : T m = orbitLift {Finset.univ.image (chamberInitRow m)} := by
    ext σ
    simp only [T, orbitLift, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_singleton, exists_eq_left]
    refine exists_congr fun s ↦ ?_
    rw [Finset.image_image]
    have hfun : (swapAct s ∘ chamberInitRow m) = stageOneRow m m s := by
      ext i j; exact (congrFun (stageOneRow_eq_swapAct_chamberInit s i) j).symm
    rw [hfun]
  rw [← hTm]; exact hstep m (le_refl m)

end Matrix
