module

public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.CanonicalModels

/-!
# Combinatorial Four-Banana and Tetrahedral Metric Ribbon Classifications

Under standard Lean axioms, combinatorial classification of unit-perimeter planar metric ribbon
graphs on
`PaperLib.RibbonGraph`:

## Main declarations

* `RibbonGraph.not_faceDegree_eq_one_of_unit_perimeter`: a metric ribbon graph with minimum
  vertex degree `≥ 3` and constant unit face perimeters has no `1`-gon face (`2 ≤ faceDegree f`).
* `RibbonGraph.exists_fourBanana_iso_of_deg_four`: every connected `2`-vertex `4`-regular
  `4`-face metric ribbon graph with unit face perimeters is metric-isomorphic to
  `(fourBananaRibbonGraph, fourBananaWeight a b)` with `a, b > 0` and `a + b = 1`.
* `RibbonGraph.exists_tetrahedral_iso_of_deg_three`: every connected `4`-vertex trivalent
  `4`-face metric ribbon graph with unit face perimeters is metric-isomorphic to
  `(tetrahedralRibbonGraph, tetrahedralWeight a b c)` with `a, b, c > 0` and `a + b + c = 1`.
-/

@[expose] public section

namespace PaperLib.RibbonGraph
open TauCeti

private theorem card_filter_faceOf_eq_faceDegree (M : RibbonGraph.{0}) (f : M.Face) :
    (Finset.univ.filter fun d : M.D ↦ M.faceOf d = f).card = M.faceDegree f := by
  rw [M.faceDegree_def]

private theorem card_filter_vertexOf_eq_vertexDegree (M : RibbonGraph.{0}) (v : M.Vertex) :
    (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v).card = M.vertexDegree v := by
  rw [M.vertexDegree_def]

private theorem facePerm_apply_eq (M : RibbonGraph.{0}) (d : M.D) :
    M.facePerm d = M.rot⁻¹ (M.edgeRev d) := by
  rw [M.facePerm_def, mul_inv_rev, M.edgeRev_inv, Equiv.Perm.mul_apply]

private theorem rot_facePerm_eq (M : RibbonGraph.{0}) (d : M.D) :
    M.rot (M.facePerm d) = M.edgeRev d := by
  rw [M.facePerm_apply_eq, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private theorem sum_faceDegree_eq_card_D (M : RibbonGraph.{0}) :
    ∑ f : M.Face, M.faceDegree f = Fintype.card M.D := by
  simp_rw [← M.card_filter_faceOf_eq_faceDegree]
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := M.faceOf) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

private theorem sum_vertexDegree_eq_card_D (M : RibbonGraph.{0}) :
    ∑ v : M.Vertex, M.vertexDegree v = Fintype.card M.D := by
  simp_rw [← M.card_filter_vertexOf_eq_vertexDegree]
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := M.vertexOf) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

private theorem perm_orbit_props {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    let m := Function.minimalPeriod σ x
    0 < m ∧ (σ ^ m) x = x ∧
      (∀ i j : ℕ, i < m → j < m → (σ ^ i) x = (σ ^ j) x → i = j) ∧
      (∀ y : α, σ.SameCycle y x ↔ ∃ i : ℕ, i < m ∧ (σ ^ i) x = y) ∧
      (Finset.univ.filter fun y : α ↦ σ.SameCycle y x).card = m := by
  intro m
  have hper : Function.IsPeriodicPt σ (orderOf σ) x := by
    change (σ^[orderOf σ]) x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf σ, orderOf_pos σ, hper⟩
  have hm_eq : (σ ^ m) x = x := by
    rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hinj : ∀ i j : ℕ, i < m → j < m → (σ ^ i) x = (σ ^ j) x → i = j := fun i j hi hj h ↦ by
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at h
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  have hm_zpow : ∀ q : ℤ, (σ ^ ((m : ℤ) * q)) x = x := fun q ↦ by
    rw [zpow_mul, zpow_natCast]
    induction q with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hm_eq, ih]
    | pred n ih =>
      have hinv : (σ ^ m)⁻¹ x = x := by
        apply (σ ^ m).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hm_eq]
      rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
  have hsc : ∀ y : α, σ.SameCycle y x ↔ ∃ i : ℕ, i < m ∧ (σ ^ i) x = y := by
    intro y; constructor
    · rintro ⟨k, hk⟩
      have hstep : (σ ^ (-k)) x = y := by
        rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Equiv.Perm.one_apply]
      have hpos_mod : 0 ≤ (-k) % (m : ℤ) ∧ (-k) % (m : ℤ) < (m : ℤ) :=
        ⟨Int.emod_nonneg (-k) (Nat.cast_ne_zero.mpr hm_pos.ne'),
         Int.emod_lt_of_pos (-k) (Nat.cast_pos.mpr hm_pos)⟩
      let r : ℕ := ((-k) % (m : ℤ)).toNat
      have hr_lt : r < m := by omega
      have hrm : (r : ℤ) = (-k) % (m : ℤ) := Int.toNat_of_nonneg hpos_mod.1
      have hq : -k = (r : ℤ) + (m : ℤ) * ((-k) / (m : ℤ)) := by
        rw [hrm, add_comm]; exact (Int.mul_ediv_add_emod (-k) m).symm
      refine ⟨r, hr_lt, ?_⟩
      rw [← hstep, hq, zpow_add, Equiv.Perm.mul_apply, hm_zpow, zpow_natCast]
    · rintro ⟨i, -, rfl⟩
      exact ⟨-(i : ℤ), by
        rw [zpow_neg, zpow_natCast, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩
  have hcard : (Finset.univ.filter fun y : α ↦ σ.SameCycle y x).card = m := by
    have hbij : (Finset.univ.filter fun y : α ↦ σ.SameCycle y x) =
        Finset.univ.image (fun i : Fin m ↦ (σ ^ i.1) x) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hsc]
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i.1, i.2, h⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext (hinj i.1 j.1 i.2 j.2 h)),
      Finset.card_fin]
  exact ⟨hm_pos, hm_eq, hinj, hsc, hcard⟩

private theorem faceDegree_eq_minimalPeriod (M : RibbonGraph.{0}) (d : M.D) :
    M.faceDegree (M.faceOf d) = Function.minimalPeriod M.facePerm d := by
  rw [← M.card_filter_faceOf_eq_faceDegree]
  have heq : (Finset.univ.filter fun y : M.D ↦ M.faceOf y = M.faceOf d) =
      (Finset.univ.filter fun y : M.D ↦ M.facePerm.SameCycle y d) := by
    ext y; simp [M.faceOf_eq_faceOf_iff]
  rw [heq]
  exact (perm_orbit_props M.facePerm d).2.2.2.2

private theorem vertexDegree_eq_minimalPeriod (M : RibbonGraph.{0}) (d : M.D) :
    M.vertexDegree (M.vertexOf d) = Function.minimalPeriod M.rot d := by
  rw [← M.card_filter_vertexOf_eq_vertexDegree]
  have heq : (Finset.univ.filter fun y : M.D ↦ M.vertexOf y = M.vertexOf d) =
      (Finset.univ.filter fun y : M.D ↦ M.rot.SameCycle y d) := by
    ext y; simp [M.vertexOf_eq_vertexOf_iff]
  rw [heq]
  exact (perm_orbit_props M.rot d).2.2.2.2

private theorem pow_faceDegree_facePerm (M : RibbonGraph.{0}) (d : M.D) :
    (M.facePerm ^ M.faceDegree (M.faceOf d)) d = d := by
  rw [faceDegree_eq_minimalPeriod]
  exact (perm_orbit_props M.facePerm d).2.1

private theorem pow_vertexDegree_rot (M : RibbonGraph.{0}) (d : M.D) :
    (M.rot ^ M.vertexDegree (M.vertexOf d)) d = d := by
  rw [vertexDegree_eq_minimalPeriod]
  exact (perm_orbit_props M.rot d).2.1

private theorem surj_of_isConnected_of_closed {M : RibbonGraph.{0}} {n : ℕ}
    (hconn : M.IsConnected) (f : Fin n → M.D) (hne : Nonempty (Fin n))
    (hrot : ∀ i, ∃ j, M.rot (f i) = f j)
    (hrev : ∀ i, ∃ j, M.edgeRev (f i) = f j) :
    Function.Surjective f := by
  have hclosed : ∀ g : Equiv.Perm M.D, g ∈ M.monodromyGroup → ∀ i, ∃ j, g (f i) = f j := by
    intro g hg
    rw [M.monodromyGroup_def] at hg
    refine Subgroup.closure_induction (p := fun (g : Equiv.Perm M.D) _ ↦ ∀ i, ∃ j, g (f i) = f j)
      (fun x hx i ↦ by
        rcases hx with rfl | rfl
        · exact hrot i
        · exact hrev i)
      (fun i ↦ ⟨i, rfl⟩)
      (fun x y _ _ hx hy i ↦ by
        obtain ⟨j, hj⟩ := hy i
        obtain ⟨k, hk⟩ := hx j
        exact ⟨k, by rw [Equiv.Perm.mul_apply, hj, hk]⟩)
      (fun x _ hx i ↦ by
        have hp : ∀ k : ℕ, ∃ j, (x ^ k) (f i) = f j := fun k ↦ by
          induction k with
          | zero => exact ⟨i, rfl⟩
          | succ k ih =>
            obtain ⟨j, hj⟩ := ih
            obtain ⟨j', hj'⟩ := hx j
            exact ⟨j', by rw [pow_succ', Equiv.Perm.mul_apply, hj, hj']⟩
        obtain ⟨j, hj⟩ := hp (orderOf x - 1)
        refine ⟨j, ?_⟩
        rw [← hj]
        apply x.injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
          ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (orderOf_pos x),
          pow_orderOf_eq_one, Equiv.Perm.one_apply])
      hg
  intro d
  obtain ⟨i₀⟩ := hne
  obtain ⟨⟨g, hg⟩, hgd⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq (f i₀) d
  obtain ⟨j, hj⟩ := hclosed g hg i₀
  exact ⟨j, hj.symm.trans hgd⟩

/-- A metric ribbon graph with minimum vertex degree `≥ 3` and constant unit face perimeters
cannot have a `1`-gon face (`faceDegree = 1`). -/
theorem not_faceDegree_eq_one_of_unit_perimeter {M : RibbonGraph.{0}} {ℓ : M.Edge → ℝ}
    (hmin : ∀ v : M.Vertex, 3 ≤ M.vertexDegree v) (hℓ : M.IsMetric ℓ)
    (hperim : ∀ f : M.Face, M.facePerimeterLinearMap ℓ f = 1) (f : M.Face) :
    2 ≤ M.faceDegree f := by
  have hℓ_pos : ∀ e, 0 < ℓ e := (M.isMetric_iff ℓ).mp hℓ
  by_contra hlt
  have hf1 : M.faceDegree f = 1 := by
    have hpos : 0 < M.faceDegree f := by
      obtain ⟨d, rfl⟩ := M.faceOf_surjective f
      rw [faceDegree_eq_minimalPeriod]; exact (perm_orbit_props M.facePerm d).1
    omega
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  have hfp_d : M.facePerm d = d := by
    have := M.pow_faceDegree_facePerm d; rwa [hf1, pow_one] at this
  have hrev_d : M.edgeRev d = M.rot d := by
    rw [← M.rot_facePerm_eq d, hfp_d]
  have hfib_d : Finset.univ.filter (fun y : M.D ↦ M.faceOf y = M.faceOf d) = {d} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨by simp, fun y hy ↦ ?_⟩
    have hsc : M.facePerm.SameCycle y d :=
      M.faceOf_eq_faceOf_iff.mp (Finset.mem_filter.mp hy).2
    obtain ⟨i, hi, rfl⟩ := (perm_orbit_props M.facePerm d).2.2.2.1 y |>.mp hsc
    have hm1 : Function.minimalPeriod M.facePerm d = 1 := by
      rw [← faceDegree_eq_minimalPeriod, hf1]
    have hi0 : i = 0 := by omega
    simp [hi0]
  have hℓd : ℓ (M.edgeOf d) = 1 := by
    have hp := hperim (M.faceOf d)
    rw [M.facePerimeterLinearMap_apply, hfib_d, Finset.sum_singleton, M.dartWeight_def] at hp
    exact hp
  set d' := M.edgeRev d
  have hfp_d'_ne : M.facePerm d' ≠ d' := by
    intro heq
    have hrot_d' : M.rot d' = d := by
      rw [← heq, M.rot_facePerm_eq d', M.edgeRev_apply_apply]
    have hrot2 : (M.rot ^ 2) d = d := by
      rw [pow_two, Equiv.Perm.mul_apply, ← hrev_d]; exact hrot_d'
    have hper : Function.IsPeriodicPt M.rot 2 d := by
      change (M.rot^[2]) d = d; rw [← Equiv.Perm.coe_pow]; exact hrot2
    have hle : Function.minimalPeriod M.rot d ≤ 2 := hper.minimalPeriod_le (by norm_num)
    rw [← vertexDegree_eq_minimalPeriod] at hle
    have := hmin (M.vertexOf d); omega
  have hmem1 : d' ∈ Finset.univ.filter (fun y : M.D ↦ M.faceOf y = M.faceOf d') := by simp
  have hmem2 : M.facePerm d' ∈ Finset.univ.filter (fun y : M.D ↦ M.faceOf y = M.faceOf d') := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.faceOf_eq_faceOf_iff]
    exact ⟨-1, by rw [zpow_neg_one, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩
  have hsub : ({d', M.facePerm d'} : Finset M.D) ⊆
      Finset.univ.filter (fun y : M.D ↦ M.faceOf y = M.faceOf d') := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hsum_le : ∑ y ∈ ({d', M.facePerm d'} : Finset M.D), M.dartWeight ℓ y ≤
      M.facePerimeterLinearMap ℓ (M.faceOf d') := by
    rw [M.facePerimeterLinearMap_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ by
      rw [M.dartWeight_def]; exact (hℓ_pos (M.edgeOf y)).le
  rw [Finset.sum_pair hfp_d'_ne.symm, M.dartWeight_def, M.dartWeight_def,
    M.edgeOf_edgeRev d, hℓd, hperim (M.faceOf d')] at hsum_le
  have hpos := hℓ_pos (M.edgeOf (M.facePerm d'))
  linarith

private theorem fourBanana_weight_eq_of_unit_perimeter {w : fourBananaRibbonGraph.Edge → ℝ}
    (hw_pos : ∀ e, 0 < w e)
    (hw_perim : ∀ g : fourBananaRibbonGraph.Face,
      fourBananaRibbonGraph.facePerimeterLinearMap w g = 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      ∀ e : fourBananaRibbonGraph.Edge, w e = fourBananaWeight a b e := by
  let a := w (fourBananaRibbonGraph.edgeOf (0 : Fin 8))
  let b := w (fourBananaRibbonGraph.edgeOf (1 : Fin 8))
  let fp8 : Equiv.Perm (Fin 8) := fourBananaRibbonGraph.facePerm
  have hface_pair : ∀ x y : Fin 8,
      (Finset.univ.filter fun z : Fin 8 ↦ fp8.SameCycle z x) = {x, y} →
      x ≠ y →
      w (fourBananaRibbonGraph.edgeOf x) + w (fourBananaRibbonGraph.edgeOf y) = 1 :=
    fun x y hs hne ↦ by
      have hp := hw_perim (fourBananaRibbonGraph.faceOf x)
      rw [fourBananaRibbonGraph.facePerimeterLinearMap_apply] at hp
      have hsum : (∑ z ∈ Finset.univ.filter (fun z : fourBananaRibbonGraph.D ↦
            fourBananaRibbonGraph.faceOf z = fourBananaRibbonGraph.faceOf x),
            fourBananaRibbonGraph.dartWeight w z) =
          ∑ z ∈ ({x, y} : Finset (Fin 8)), w (fourBananaRibbonGraph.edgeOf z) := by
        refine Finset.sum_equiv (Equiv.refl _ : fourBananaRibbonGraph.D ≃ Fin 8) (fun z ↦ ?_)
          (fun z _ ↦ fourBananaRibbonGraph.dartWeight_def w z)
        rw [← hs]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fourBananaRibbonGraph.faceOf_eq_faceOf_iff
      have hp' : (∑ z ∈ ({x, y} : Finset (Fin 8)), w (fourBananaRibbonGraph.edgeOf z)) = 1 :=
        hsum.symm.trans hp
      rw [Finset.sum_pair hne] at hp'
      exact hp'
  have hp07 := hface_pair 0 7 (by decide) (by decide)
  have hp16 := hface_pair 1 6 (by decide) (by decide)
  have hp25 := hface_pair 2 5 (by decide) (by decide)
  have hp34 := hface_pair 3 4 (by decide) (by decide)
  have he40 : fourBananaRibbonGraph.edgeOf (4 : Fin 8) = fourBananaRibbonGraph.edgeOf (0 : Fin 8) :=
    fourBananaRibbonGraph.edgeOf_edgeRev (0 : Fin 8)
  have he71 : fourBananaRibbonGraph.edgeOf (7 : Fin 8) = fourBananaRibbonGraph.edgeOf (1 : Fin 8) :=
    fourBananaRibbonGraph.edgeOf_edgeRev (1 : Fin 8)
  have he62 : fourBananaRibbonGraph.edgeOf (6 : Fin 8) = fourBananaRibbonGraph.edgeOf (2 : Fin 8) :=
    fourBananaRibbonGraph.edgeOf_edgeRev (2 : Fin 8)
  have he53 : fourBananaRibbonGraph.edgeOf (5 : Fin 8) = fourBananaRibbonGraph.edgeOf (3 : Fin 8) :=
    fourBananaRibbonGraph.edgeOf_edgeRev (3 : Fin 8)
  rw [he71] at hp07; rw [he62] at hp16; rw [he53] at hp25; rw [he40] at hp34
  have hw2 : w (fourBananaRibbonGraph.edgeOf (2 : Fin 8)) = a := by dsimp only [a, b] at *; linarith
  have hw3 : w (fourBananaRibbonGraph.edgeOf (3 : Fin 8)) = b := by dsimp only [a, b] at *; linarith
  refine ⟨a, b, hw_pos _, hw_pos _, by dsimp only [a, b]; linarith, fun e ↦ ?_⟩
  obtain ⟨d, rfl⟩ := fourBananaRibbonGraph.edgeOf_surjective e
  let d' : Fin 8 := d
  change w (fourBananaRibbonGraph.edgeOf d') =
    fourBananaWeight a b (fourBananaRibbonGraph.edgeOf d')
  match d' with
  | 0 => rw [fourBananaWeight_edgeOf]; rfl
  | 1 => rw [fourBananaWeight_edgeOf]; rfl
  | 2 => rw [fourBananaWeight_edgeOf]; exact hw2
  | 3 => rw [fourBananaWeight_edgeOf]; exact hw3
  | 4 => rw [fourBananaWeight_edgeOf, he40]; rfl
  | 5 => rw [fourBananaWeight_edgeOf, he53]; exact hw3
  | 6 => rw [fourBananaWeight_edgeOf, he62]; exact hw2
  | 7 => rw [fourBananaWeight_edgeOf, he71]; rfl

/-- **Combinatorial four-banana classification**: every connected `2`-vertex `4`-regular `4`-face
metric ribbon graph with unit face perimeters is metric-isomorphic to
`(fourBananaRibbonGraph, fourBananaWeight a b)` with `a > 0`, `b > 0`, `a + b = 1`. -/
theorem exists_fourBanana_iso_of_deg_four {M : RibbonGraph.{0}} {ℓ : M.Edge → ℝ}
    (hconn : M.IsConnected) (hV : M.vertexCount = 2) (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 4)
    (hF : M.faceCount = 4) (hℓ : M.IsMetric ℓ)
    (hperim : ∀ f : M.Face, M.facePerimeterLinearMap ℓ f = 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      PaperLib.RibbonGraph.AreMetricIso fourBananaRibbonGraph (fourBananaWeight a b) M ℓ := by
  have hℓ_pos : ∀ e, 0 < ℓ e := (M.isMetric_iff ℓ).mp hℓ
  have hcardD : Fintype.card M.D = 8 := by
    rw [← M.sum_vertexDegree_eq_card_D, Finset.sum_congr rfl (fun v _ ↦ hdeg v),
      Finset.sum_const, Finset.card_univ, ← M.vertexCount_def, hV]; rfl
  have hf_ge2 : ∀ f : M.Face, 2 ≤ M.faceDegree f :=
    M.not_faceDegree_eq_one_of_unit_perimeter (fun v ↦ by rw [hdeg v]; omega) hℓ hperim
  have hf_eq2 : ∀ f : M.Face, M.faceDegree f = 2 := by
    intro f; by_contra hne
    have hgt : 2 < M.faceDegree f := by have := hf_ge2 f; omega
    have hsum_gt : 8 < ∑ g : M.Face, M.faceDegree g := by
      calc 8 = ∑ _g : M.Face, (2 : ℕ) := by
              rw [Finset.sum_const, Finset.card_univ, ← M.faceCount_def, hF]; rfl
        _ < ∑ g : M.Face, M.faceDegree g :=
              Finset.sum_lt_sum (fun g _ ↦ hf_ge2 g) ⟨f, Finset.mem_univ f, hgt⟩
    rw [M.sum_faceDegree_eq_card_D, hcardD] at hsum_gt; omega
  have hrot4 : ∀ d : M.D, (M.rot ^ 4) d = d := fun d ↦ by
    have := M.pow_vertexDegree_rot d; rwa [hdeg] at this
  have hrot_inv : ∀ d : M.D, M.rot⁻¹ d = (M.rot ^ 3) d := fun d ↦ by
    apply M.rot.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      ← Equiv.Perm.mul_apply, ← pow_succ', hrot4]
  have hrev_rot : ∀ d : M.D, M.edgeRev (M.rot d) = M.rot⁻¹ (M.edgeRev d) := fun d ↦ by
    have hfp2 : (M.facePerm ^ 2) (M.edgeRev (M.rot d)) = M.edgeRev (M.rot d) := by
      have := M.pow_faceDegree_facePerm (M.edgeRev (M.rot d)); rwa [hf_eq2] at this
    rw [pow_two, Equiv.Perm.mul_apply, M.facePerm_apply_eq, M.facePerm_apply_eq,
      M.edgeRev_apply_apply,
      show M.rot⁻¹ (M.rot d) = d by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]] at hfp2
    exact hfp2.symm
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hconn).1
  let f : Fin 8 → M.D
    | 0 => d₀ | 1 => M.rot d₀ | 2 => (M.rot ^ 2) d₀ | 3 => (M.rot ^ 3) d₀
    | 4 => M.edgeRev d₀ | 5 => M.rot (M.edgeRev d₀)
    | 6 => (M.rot ^ 2) (M.edgeRev d₀) | 7 => (M.rot ^ 3) (M.edgeRev d₀)
  have hmap_rot : ∀ i : Fin 8, f (fourBananaRibbonGraph.rot i) = M.rot (f i) := by
    intro i; fin_cases i
    · rfl
    · change (M.rot ^ 2) d₀ = M.rot (M.rot d₀); rw [pow_two, Equiv.Perm.mul_apply]
    · change (M.rot ^ 3) d₀ = M.rot ((M.rot ^ 2) d₀); rw [pow_succ', Equiv.Perm.mul_apply]
    · change d₀ = M.rot ((M.rot ^ 3) d₀); rw [← Equiv.Perm.mul_apply, ← pow_succ', hrot4]
    · rfl
    · change (M.rot ^ 2) (M.edgeRev d₀) = M.rot (M.rot (M.edgeRev d₀))
      rw [pow_two, Equiv.Perm.mul_apply]
    · change (M.rot ^ 3) (M.edgeRev d₀) = M.rot ((M.rot ^ 2) (M.edgeRev d₀))
      rw [pow_succ', Equiv.Perm.mul_apply]
    · change M.edgeRev d₀ = M.rot ((M.rot ^ 3) (M.edgeRev d₀))
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hrot4]
  have hrev_pow1 : M.edgeRev (M.rot d₀) = (M.rot ^ 3) (M.edgeRev d₀) := by rw [hrev_rot, hrot_inv]
  have hrev_pow2 : M.edgeRev ((M.rot ^ 2) d₀) = (M.rot ^ 2) (M.edgeRev d₀) := by
    rw [pow_two, Equiv.Perm.mul_apply, hrev_rot, hrev_pow1]
    apply M.rot.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      pow_succ', Equiv.Perm.mul_apply, pow_two]
  have hrev_pow3 : M.edgeRev ((M.rot ^ 3) d₀) = M.rot (M.edgeRev d₀) := by
    rw [pow_succ', Equiv.Perm.mul_apply, hrev_rot, hrev_pow2]
    apply M.rot.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      pow_two, Equiv.Perm.mul_apply]
  have hmap_rev : ∀ i : Fin 8, f (fourBananaRibbonGraph.edgeRev i) = M.edgeRev (f i) := by
    intro i; fin_cases i
    · rfl
    · exact hrev_pow1.symm
    · exact hrev_pow2.symm
    · exact hrev_pow3.symm
    · exact (M.edgeRev_apply_apply d₀).symm
    · exact (M.edgeRev_apply_apply _).symm.trans (congrArg M.edgeRev hrev_pow3)
    · exact (M.edgeRev_apply_apply _).symm.trans (congrArg M.edgeRev hrev_pow2)
    · exact (M.edgeRev_apply_apply _).symm.trans (congrArg M.edgeRev hrev_pow1)
  have hsurj : Function.Surjective f := surj_of_isConnected_of_closed hconn f ⟨0⟩
    (fun i ↦ ⟨fourBananaRibbonGraph.rot i, (hmap_rot i).symm⟩)
    (fun i ↦ ⟨fourBananaRibbonGraph.edgeRev i, (hmap_rev i).symm⟩)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by rw [Fintype.card_fin, hcardD]⟩
  let φ : fourBananaRibbonGraph.Iso M :=
    { dart := Equiv.ofBijective f hbij, map_rot := hmap_rot, map_edgeRev := hmap_rev }
  let w : fourBananaRibbonGraph.Edge → ℝ := fun e ↦ ℓ (φ.edgeEquiv e)
  have hw_perim : ∀ g : fourBananaRibbonGraph.Face,
      fourBananaRibbonGraph.facePerimeterLinearMap w g = 1 := fun g ↦ by
    have hmet : PaperLib.RibbonGraph.Iso.IsMetricIso φ w ℓ :=
      (PaperLib.RibbonGraph.Iso.isMetricIso_iff φ w ℓ).mpr fun _ ↦ rfl
    rw [← hmet.facePerimeterLinearMap_eq g, hperim]
  obtain ⟨a, b, ha, hb, hab, hw_eq⟩ :=
    fourBanana_weight_eq_of_unit_perimeter (fun e ↦ hℓ_pos (φ.edgeEquiv e)) hw_perim
  exact ⟨a, b, ha, hb, hab,
    (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr
      ⟨φ, (PaperLib.RibbonGraph.Iso.isMetricIso_iff φ _ _).mpr hw_eq⟩⟩

private theorem trivalent_sameVertex_cases {M : RibbonGraph.{0}}
    (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3) {a b : M.D}
    (hv : M.vertexOf a = M.vertexOf b) :
    a = b ∨ a = M.rot b ∨ a = (M.rot ^ 2) b := by
  obtain ⟨i, hi, rfl⟩ := (perm_orbit_props M.rot b).2.2.2.1 a |>.mp
    (M.vertexOf_eq_vertexOf_iff.mp hv)
  have hm3 : Function.minimalPeriod M.rot b = 3 := by rw [← vertexDegree_eq_minimalPeriod, hdeg]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

private theorem trivalent_no_loop_of_faceDegree_ge_two {M : RibbonGraph.{0}}
    (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3)
    (hf_ge2 : ∀ f : M.Face, 2 ≤ M.faceDegree f) (d : M.D) :
    M.vertexOf (M.edgeRev d) ≠ M.vertexOf d := by
  intro hv
  have hrot3 : ∀ u : M.D, (M.rot ^ 3) u = u := fun u ↦ by
    have := M.pow_vertexDegree_rot u; rwa [hdeg] at this
  have hfp_ne : ∀ u : M.D, M.facePerm u ≠ u := fun u h ↦ by
    have hle : Function.minimalPeriod M.facePerm u ≤ 1 :=
      (show Function.IsPeriodicPt M.facePerm 1 u by
        change (M.facePerm^[1]) u = u; simpa using h).minimalPeriod_le Nat.one_pos
    rw [← faceDegree_eq_minimalPeriod] at hle
    have := hf_ge2 (M.faceOf u); omega
  rcases trivalent_sameVertex_cases hdeg hv with h | h | h
  · exact (isPerfectMatching_iff.mp M.isPerfectMatching_edgeRev).2 d h
  · exact hfp_ne d (by
      rw [M.facePerm_apply_eq, h, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
  · have hrev_d' : M.edgeRev (M.edgeRev d) = M.rot (M.edgeRev d) := by
      rw [M.edgeRev_apply_apply, h, ← Equiv.Perm.mul_apply, ← pow_succ', hrot3]
    exact hfp_ne (M.edgeRev d) (by
      rw [M.facePerm_apply_eq, hrev_d', ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.one_apply])

private theorem twoGon_distinct_opposite_vertices {M : RibbonGraph.{0}}
    (hV : M.vertexCount = 4) (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3)
    (hno_loop : ∀ d : M.D, M.vertexOf (M.edgeRev d) ≠ M.vertexOf d)
    {x y : M.D} (hrev_x : M.edgeRev x = M.rot y) (hrev_y : M.edgeRev y = M.rot x)
    (hvxy : M.vertexOf x ≠ M.vertexOf y)
    (hva_x : M.vertexOf (M.edgeRev ((M.rot ^ 2) x)) ≠ M.vertexOf x)
    (hva_y : M.vertexOf (M.edgeRev ((M.rot ^ 2) x)) ≠ M.vertexOf y) :
    M.vertexOf (M.edgeRev ((M.rot ^ 2) y)) ≠ M.vertexOf (M.edgeRev ((M.rot ^ 2) x)) := by
  intro hba
  set zx := (M.rot ^ 2) x
  set zy := (M.rot ^ 2) y
  set a0 := M.edgeRev zx
  set b0 := M.edgeRev zy
  have hvzx : M.vertexOf zx = M.vertexOf x := by
    simp [zx, pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot]
  have hvzy : M.vertexOf zy = M.vertexOf y := by
    simp [zy, pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot]
  have hcard_three : ({M.vertexOf x, M.vertexOf y, M.vertexOf a0} : Finset M.Vertex).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
  have hex_v : ∃ v : M.Vertex, v ≠ M.vertexOf x ∧ v ≠ M.vertexOf y ∧ v ≠ M.vertexOf a0 := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset M.Vertex) ⊆
        {M.vertexOf x, M.vertexOf y, M.vertexOf a0} := fun v _ ↦ by
      by_cases h1 : v = M.vertexOf x
      · simp [h1]
      · by_cases h2 : v = M.vertexOf y
        · simp [h2]
        · simp [hall v h1 h2]
    have h4 : 4 ≤ 3 := calc
      4 = M.vertexCount := hV.symm
      _ = (Finset.univ : Finset M.Vertex).card := by rw [M.vertexCount_def, Finset.card_univ]
      _ ≤ ({M.vertexOf x, M.vertexOf y, M.vertexOf a0} : Finset M.Vertex).card :=
          Finset.card_le_card hsub
      _ ≤ 3 := hcard_three
    omega
  obtain ⟨v4, hv4x, hv4y, hv4a⟩ := hex_v
  have hmap_a : ∀ d : M.D, M.vertexOf d = v4 →
      M.vertexOf (M.edgeRev d) = M.vertexOf a0 ∧ M.edgeRev d ≠ a0 ∧ M.edgeRev d ≠ b0 := by
    intro d hd
    have hne_v4 : M.vertexOf (M.edgeRev d) ≠ v4 := by rw [← hd]; exact hno_loop d
    have hne_vx : M.vertexOf (M.edgeRev d) ≠ M.vertexOf x := by
      intro h; rcases trivalent_sameVertex_cases hdeg h with h' | h' | h'
      · have : d = M.rot y := by rw [← hrev_x, ← h', M.edgeRev_apply_apply]
        exact hv4y (by rw [← hd, this, M.vertexOf_rot])
      · have : d = y := by rw [← M.edgeRev_apply_apply d, h', ← hrev_y, M.edgeRev_apply_apply]
        exact hv4y (by rw [← hd, this])
      · have : d = a0 := by rw [← M.edgeRev_apply_apply d, h']
        exact hv4a (by rw [← hd, this])
    have hne_vy : M.vertexOf (M.edgeRev d) ≠ M.vertexOf y := by
      intro h; rcases trivalent_sameVertex_cases hdeg h with h' | h' | h'
      · have : d = M.rot x := by rw [← hrev_y, ← h', M.edgeRev_apply_apply]
        exact hv4x (by rw [← hd, this, M.vertexOf_rot])
      · have : d = x := by rw [← M.edgeRev_apply_apply d, h', ← hrev_x, M.edgeRev_apply_apply]
        exact hv4x (by rw [← hd, this])
      · have : d = b0 := by rw [← M.edgeRev_apply_apply d, h']
        exact hv4a (by rw [← hd, this, hba])
    have hfour : (Finset.univ : Finset M.Vertex) =
        {M.vertexOf x, M.vertexOf y, M.vertexOf a0, v4} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, ← M.vertexCount_def, hV,
        Finset.card_insert_of_notMem (by simp [hvxy, hva_x.symm, hv4x.symm]),
        Finset.card_insert_of_notMem (by simp [hva_y.symm, hv4y.symm]),
        Finset.card_pair hv4a.symm]
    have hmem := hfour ▸ Finset.mem_univ (M.vertexOf (M.edgeRev d))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    refine ⟨by tauto, fun h' ↦ ?_, fun h' ↦ ?_⟩
    · have : d = zx := by rw [← M.edgeRev_apply_apply d, h', M.edgeRev_apply_apply]
      exact hv4x (by rw [← hd, this, hvzx])
    · have : d = zy := by rw [← M.edgeRev_apply_apply d, h', M.edgeRev_apply_apply]
      exact hv4y (by rw [← hd, this, hvzy])
  have ha0_ne_b0 : a0 ≠ b0 := fun h ↦ by
    have := congrArg M.edgeRev h
    rw [M.edgeRev_apply_apply, M.edgeRev_apply_apply] at this
    exact hvxy (by rw [← hvzx, this, hvzy])
  have hcard_ge : 3 + 2 ≤ M.vertexDegree (M.vertexOf a0) := by
    rw [← M.card_filter_vertexOf_eq_vertexDegree]
    let S1 := (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v4).image M.edgeRev
    let S2 : Finset M.D := {a0, b0}
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz1
      have hma := hmap_a d (Finset.mem_filter.mp hd).2
      simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with h | h
      · exact hma.2.1 h
      · exact hma.2.2 h
    have hsub : S1 ∪ S2 ⊆ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = M.vertexOf a0) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap_a d (Finset.mem_filter.mp hd).2).1⟩
      · simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ M.edgeRev.injective,
      M.card_filter_vertexOf_eq_vertexDegree, hdeg v4, Finset.card_pair ha0_ne_b0] at hle
    exact hle
  rw [hdeg] at hcard_ge; omega

private theorem trivalent_rot_three {M : RibbonGraph.{0}}
    (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3) (d : M.D) : (M.rot ^ 3) d = d := by
  have := M.pow_vertexDegree_rot d; rwa [hdeg] at this

private theorem trivalent_rot_inv_eq_sq {M : RibbonGraph.{0}}
    (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3) (d : M.D) : M.rot⁻¹ d = (M.rot ^ 2) d := by
  apply M.rot.injective
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
    ← Equiv.Perm.mul_apply, ← pow_succ', trivalent_rot_three hdeg]

private theorem not_twoGon_twist_of_trivalent {M : RibbonGraph.{0}}
    (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3) (hF : M.faceCount = 4)
    {x : M.D} (hrev_x : M.edgeRev x = M.rot (M.facePerm x))
    (hrev_y : M.edgeRev (M.facePerm x) = M.rot x)
    (hfour_v : (Finset.univ : Finset M.Vertex) =
      {M.vertexOf x, M.vertexOf (M.facePerm x),
       M.vertexOf (M.edgeRev ((M.rot ^ 2) x)),
       M.vertexOf (M.edgeRev ((M.rot ^ 2) (M.facePerm x)))})
    (hsub2 : M.edgeRev (M.rot (M.edgeRev ((M.rot ^ 2) x))) =
      M.rot (M.edgeRev ((M.rot ^ 2) (M.facePerm x))))
    (hrev_a2 : M.edgeRev ((M.rot ^ 2) (M.edgeRev ((M.rot ^ 2) x))) =
      (M.rot ^ 2) (M.edgeRev ((M.rot ^ 2) (M.facePerm x)))) : False := by
  set y := M.facePerm x
  set zx := (M.rot ^ 2) x
  set zy := (M.rot ^ 2) y
  set a0 := M.edgeRev zx
  set b0 := M.edgeRev zy
  have hrot3 := trivalent_rot_three hdeg
  have hrot_inv := trivalent_rot_inv_eq_sq hdeg
  have hfp1 : M.facePerm (M.rot x) = zy := by
    rw [M.facePerm_apply_eq, ← hrev_y, M.edgeRev_apply_apply, hrot_inv]
  have hfp2 : M.facePerm zy = (M.rot ^ 2) b0 := by rw [M.facePerm_apply_eq, hrot_inv]
  have hfp3 : M.facePerm ((M.rot ^ 2) b0) = M.rot a0 := by
    rw [M.facePerm_apply_eq, ← hrev_a2, M.edgeRev_apply_apply, hrot_inv, ← Equiv.Perm.mul_apply,
      ← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_add, Equiv.Perm.mul_apply, hrot3, pow_one]
  have hfp4 : M.facePerm (M.rot a0) = b0 := by
    rw [M.facePerm_apply_eq, hsub2, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have hfp5 : M.facePerm b0 = M.rot y := by
    rw [M.facePerm_apply_eq, M.edgeRev_apply_apply, hrot_inv, ← Equiv.Perm.mul_apply,
      ← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_add, Equiv.Perm.mul_apply, hrot3, pow_one]
  have hfp6 : M.facePerm (M.rot y) = zx := by
    rw [M.facePerm_apply_eq, ← hrev_x, M.edgeRev_apply_apply, hrot_inv]
  have hfp7 : M.facePerm zx = (M.rot ^ 2) a0 := by rw [M.facePerm_apply_eq, hrot_inv]
  have hfp8 : M.facePerm ((M.rot ^ 2) a0) = M.rot b0 := by
    rw [M.facePerm_apply_eq, hrev_a2, hrot_inv, ← Equiv.Perm.mul_apply, ← pow_add,
      show 2 + 2 = 3 + 1 by rfl, pow_add, Equiv.Perm.mul_apply, hrot3, pow_one]
  have hfp9 : M.facePerm (M.rot b0) = a0 := by
    rw [M.facePerm_apply_eq, ← hsub2, M.edgeRev_apply_apply, ← Equiv.Perm.mul_apply,
      inv_mul_cancel, Equiv.Perm.one_apply]
  have hsc : ∀ u v : M.D, M.facePerm u = v → M.faceOf v = M.faceOf u := fun u v h ↦ by
    rw [← h, M.faceOf_eq_faceOf_iff]
    exact ⟨-1, by rw [zpow_neg_one, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩
  have h1 := hsc _ _ hfp1; have h2 := (hsc _ _ hfp2).trans h1
  have h3 := (hsc _ _ hfp3).trans h2; have h4 := (hsc _ _ hfp4).trans h3
  have h5 := (hsc _ _ hfp5).trans h4; have h6 := (hsc _ _ hfp6).trans h5
  have h7 := (hsc _ _ hfp7).trans h6; have h8 := (hsc _ _ hfp8).trans h7
  have h9 := (hsc _ _ hfp9).trans h8
  have hF_le2 : M.faceCount ≤ 2 := by
    rw [M.faceCount_def, ← Finset.card_univ]
    refine (Finset.card_le_card (t := {M.faceOf x, M.faceOf (M.rot x)}) fun g _ ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨d, rfl⟩ := M.faceOf_surjective g
    have hmem := hfour_v ▸ Finset.mem_univ (M.vertexOf d)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with hv | hv | hv | hv
    · rcases trivalent_sameVertex_cases hdeg hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr h6
    · rcases trivalent_sameVertex_cases hdeg hv with rfl | rfl | rfl
      · exact Or.inl (hsc _ _ rfl)
      · exact Or.inr h5
      · exact Or.inr h1
    · rcases trivalent_sameVertex_cases hdeg hv with rfl | rfl | rfl
      · exact Or.inr h9
      · exact Or.inr h3
      · exact Or.inr h7
    · rcases trivalent_sameVertex_cases hdeg hv with rfl | rfl | rfl
      · exact Or.inr h4
      · exact Or.inr h8
      · exact Or.inr h2
  omega

private theorem not_twoGon_parallel_of_trivalent {M : RibbonGraph.{0}} {ℓ : M.Edge → ℝ}
    (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3) (hF : M.faceCount = 4)
    (hℓ : M.IsMetric ℓ) (hperim : ∀ f : M.Face, M.facePerimeterLinearMap ℓ f = 1)
    (hf_ge2 : ∀ f : M.Face, 2 ≤ M.faceDegree f)
    {x : M.D} (hf2 : M.faceDegree (M.faceOf x) = 2)
    (hxy : x ≠ M.facePerm x) (hrev_x : M.edgeRev x = M.rot (M.facePerm x))
    (hrev_y : M.edgeRev (M.facePerm x) = M.rot x)
    (hvxy : M.vertexOf x ≠ M.vertexOf (M.facePerm x))
    (hva_x : M.vertexOf (M.edgeRev ((M.rot ^ 2) x)) ≠ M.vertexOf x)
    (hva_y : M.vertexOf (M.edgeRev ((M.rot ^ 2) x)) ≠ M.vertexOf (M.facePerm x))
    (hvb_x : M.vertexOf (M.edgeRev ((M.rot ^ 2) (M.facePerm x))) ≠ M.vertexOf x)
    (hvb_y : M.vertexOf (M.edgeRev ((M.rot ^ 2) (M.facePerm x))) ≠ M.vertexOf (M.facePerm x))
    (hvb_a : M.vertexOf (M.edgeRev ((M.rot ^ 2) (M.facePerm x))) ≠
      M.vertexOf (M.edgeRev ((M.rot ^ 2) x)))
    (hsub1 : M.edgeRev (M.rot (M.edgeRev ((M.rot ^ 2) x))) =
      (M.rot ^ 2) (M.edgeRev ((M.rot ^ 2) (M.facePerm x))))
    (hrev_a2 : M.edgeRev ((M.rot ^ 2) (M.edgeRev ((M.rot ^ 2) x))) =
      M.rot (M.edgeRev ((M.rot ^ 2) (M.facePerm x)))) : False := by
  set y := M.facePerm x
  set zx := (M.rot ^ 2) x
  set zy := (M.rot ^ 2) y
  set a0 := M.edgeRev zx
  set b0 := M.edgeRev zy
  have hℓ_pos : ∀ e, 0 < ℓ e := (M.isMetric_iff ℓ).mp hℓ
  have hrot3 := trivalent_rot_three hdeg
  have hrot_inv := trivalent_rot_inv_eq_sq hdeg
  have hrot_ne : ∀ d : M.D, M.rot d ≠ d := fun d h ↦ by
    have hle : Function.minimalPeriod M.rot d ≤ 1 :=
      (show Function.IsPeriodicPt M.rot 1 d by
        change (M.rot^[1]) d = d; simpa using h).minimalPeriod_le Nat.one_pos
    rw [← vertexDegree_eq_minimalPeriod, hdeg] at hle; omega
  have hrot2_ne : ∀ d : M.D, (M.rot ^ 2) d ≠ d := fun d h ↦ by
    have hle : Function.minimalPeriod M.rot d ≤ 2 :=
      (show Function.IsPeriodicPt M.rot 2 d by
        change (M.rot^[2]) d = d; rw [← Equiv.Perm.coe_pow]; exact h).minimalPeriod_le (by norm_num)
    rw [← vertexDegree_eq_minimalPeriod, hdeg] at hle; omega
  have hrot_ne_rot2 : ∀ d : M.D, M.rot d ≠ (M.rot ^ 2) d := fun d h ↦
    hrot_ne d (M.rot.injective (by rw [← Equiv.Perm.mul_apply, ← pow_two]; exact h.symm))
  have hvzx : M.vertexOf zx = M.vertexOf x := by
    simp [zx, pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot]
  have hfp_a1 : M.facePerm (M.rot a0) = M.rot b0 := by
    rw [M.facePerm_apply_eq, hsub1, hrot_inv, ← Equiv.Perm.mul_apply, ← pow_add,
      show 2 + 2 = 3 + 1 by rfl, pow_add, Equiv.Perm.mul_apply, hrot3, pow_one]
  have hfp_b1 : M.facePerm (M.rot b0) = M.rot a0 := by
    rw [M.facePerm_apply_eq, ← hrev_a2, M.edgeRev_apply_apply, hrot_inv,
      ← Equiv.Perm.mul_apply, ← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_add,
      Equiv.Perm.mul_apply, hrot3, pow_one]
  have hne_ab1 : M.rot a0 ≠ M.rot b0 := fun h ↦
    hvb_a (by rw [← M.vertexOf_rot b0, ← h, M.vertexOf_rot])
  have hsum_two : ∀ u v : M.D, M.facePerm u = v → M.facePerm v = u → u ≠ v →
      ℓ (M.edgeOf u) + ℓ (M.edgeOf v) = 1 := fun u v huv hvu hne ↦ by
    have hm2 : Function.minimalPeriod M.facePerm u = 2 := by
      have hper2 : Function.IsPeriodicPt M.facePerm 2 u := by
        change (M.facePerm^[2]) u = u
        rw [Function.iterate_succ_apply', Function.iterate_one, huv, hvu]
      have hle := hper2.minimalPeriod_le (by norm_num)
      have hge := hf_ge2 (M.faceOf u)
      rw [faceDegree_eq_minimalPeriod] at hge; omega
    have hfib : Finset.univ.filter (fun z : M.D ↦ M.faceOf z = M.faceOf u) = {u, v} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := (perm_orbit_props M.facePerm u).2.2.2.1 z |>.mp
          (M.faceOf_eq_faceOf_iff.mp (Finset.mem_filter.mp hz).2)
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> simp [huv]
      · rw [M.card_filter_faceOf_eq_faceDegree, faceDegree_eq_minimalPeriod, hm2,
          Finset.card_pair hne]
    have hp := hperim (M.faceOf u)
    rw [M.facePerimeterLinearMap_apply, hfib, Finset.sum_pair hne,
      M.dartWeight_def, M.dartWeight_def] at hp
    exact hp
  have hfp_y : M.facePerm y = x := by
    have := M.pow_faceDegree_facePerm x
    rw [hf2, pow_two, Equiv.Perm.mul_apply] at this; exact this
  have hsum_xy := hsum_two x y rfl hfp_y hxy
  have hsum_ab := hsum_two (M.rot a0) (M.rot b0) hfp_a1 hfp_b1 hne_ab1
  have htot : M.totalLength ℓ = 2 := by
    have h := M.sum_facePerimeterLinearMap ℓ
    rw [Finset.sum_congr rfl (fun g _ ↦ hperim g), Finset.sum_const, Finset.card_univ,
      ← M.faceCount_def, hF] at h
    norm_num at h; linarith
  have hed_ne : ∀ u v : M.D, M.edgeOf u = M.edgeOf v → u = v ∨ u = M.edgeRev v := fun u v h ↦
    M.edgeOf_eq_edgeOf_iff.mp h
  have hne_ex_ey : M.edgeOf x ≠ M.edgeOf y := fun h ↦ by
    rcases hed_ne x y h with h' | h'
    · exact hxy h'
    · rw [hrev_y] at h'; exact hrot_ne x h'.symm
  have hne_ex_ea : M.edgeOf x ≠ M.edgeOf (M.rot a0) := fun h ↦ by
    rcases hed_ne x (M.rot a0) h with h' | h'
    · exact hva_x (by rw [← M.vertexOf_rot a0, ← h'])
    · rw [hsub1] at h'; exact hvb_x (by
        rw [h']; simp [pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot])
  have hne_ex_eb : M.edgeOf x ≠ M.edgeOf (M.rot b0) := fun h ↦ by
    rcases hed_ne x (M.rot b0) h with h' | h'
    · exact hvb_x (by rw [← M.vertexOf_rot b0, ← h'])
    · rw [← hrev_a2, M.edgeRev_apply_apply] at h'
      exact hva_x (by rw [h']; simp [pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot])
  have hne_ey_ea : M.edgeOf y ≠ M.edgeOf (M.rot a0) := fun h ↦ by
    rcases hed_ne y (M.rot a0) h with h' | h'
    · exact hva_y (by rw [← M.vertexOf_rot a0, ← h'])
    · rw [hsub1] at h'; exact hvb_y (by
        rw [h']; simp [pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot])
  have hne_ey_eb : M.edgeOf y ≠ M.edgeOf (M.rot b0) := fun h ↦ by
    rcases hed_ne y (M.rot b0) h with h' | h'
    · exact hvb_y (by rw [← M.vertexOf_rot b0, ← h'])
    · rw [← hrev_a2, M.edgeRev_apply_apply] at h'
      exact hva_y (by rw [h']; simp [pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot])
  have hne_ea_eb : M.edgeOf (M.rot a0) ≠ M.edgeOf (M.rot b0) := fun h ↦ by
    rcases hed_ne (M.rot a0) (M.rot b0) h with h' | h'
    · exact hne_ab1 h'
    · rw [← hrev_a2, M.edgeRev_apply_apply] at h'; exact hrot_ne_rot2 a0 h'
  have hne_ez_ex : M.edgeOf zx ≠ M.edgeOf x := fun h ↦ by
    rcases hed_ne zx x h with h' | h'
    · exact hrot2_ne x h'
    · rw [hrev_x] at h'; exact hvxy (by rw [← hvzx, h', M.vertexOf_rot])
  have hne_ez_ey : M.edgeOf zx ≠ M.edgeOf y := fun h ↦ by
    rcases hed_ne zx y h with h' | h'
    · exact hvxy (by rw [← hvzx, h'])
    · rw [hrev_y] at h'; exact hrot_ne_rot2 x h'.symm
  have hne_ez_ea : M.edgeOf zx ≠ M.edgeOf (M.rot a0) := fun h ↦ by
    rcases hed_ne zx (M.rot a0) h with h' | h'
    · exact hva_x (by rw [← M.vertexOf_rot a0, ← h', hvzx])
    · rw [hsub1] at h'; exact hvb_x (by
        rw [← hvzx, h']; simp [pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot])
  have hne_ez_eb : M.edgeOf zx ≠ M.edgeOf (M.rot b0) := fun h ↦ by
    rcases hed_ne zx (M.rot b0) h with h' | h'
    · exact hvb_x (by rw [← M.vertexOf_rot b0, ← h', hvzx])
    · rw [← hrev_a2, M.edgeRev_apply_apply] at h'
      exact hva_x (by rw [← hvzx, h']; simp [pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot])
  let E5 : Finset M.Edge :=
    {M.edgeOf zx, M.edgeOf x, M.edgeOf y, M.edgeOf (M.rot a0), M.edgeOf (M.rot b0)}
  have hle_tot : ∑ e ∈ E5, ℓ e ≤ M.totalLength ℓ := by
    rw [M.totalLength_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E5) fun e _ _ ↦ (hℓ_pos e).le
  rw [Finset.sum_insert (by simp [hne_ez_ex, hne_ez_ey, hne_ez_ea, hne_ez_eb]),
    Finset.sum_insert (by simp [hne_ex_ey, hne_ex_ea, hne_ex_eb]),
    Finset.sum_insert (by simp [hne_ey_ea, hne_ey_eb]),
    Finset.sum_pair hne_ea_eb, htot] at hle_tot
  linarith [hℓ_pos (M.edgeOf zx)]

private theorem faceDegree_ge_three_of_trivalent_fourVertex {M : RibbonGraph.{0}} {ℓ : M.Edge → ℝ}
    (hconn : M.IsConnected) (hV : M.vertexCount = 4)
    (hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3) (hF : M.faceCount = 4)
    (hℓ : M.IsMetric ℓ) (hperim : ∀ f : M.Face, M.facePerimeterLinearMap ℓ f = 1)
    (f : M.Face) : 3 ≤ M.faceDegree f := by
  have hcardD : Fintype.card M.D = 12 := by
    rw [← M.sum_vertexDegree_eq_card_D, Finset.sum_congr rfl (fun v _ ↦ hdeg v),
      Finset.sum_const, Finset.card_univ, ← M.vertexCount_def, hV]; rfl
  have hrot3 : ∀ d : M.D, (M.rot ^ 3) d = d := fun d ↦ by
    have := M.pow_vertexDegree_rot d; rwa [hdeg] at this
  have hrot_ne : ∀ d : M.D, M.rot d ≠ d := fun d h ↦ by
    have hle : Function.minimalPeriod M.rot d ≤ 1 :=
      (show Function.IsPeriodicPt M.rot 1 d by
        change (M.rot^[1]) d = d; simpa using h).minimalPeriod_le Nat.one_pos
    rw [← vertexDegree_eq_minimalPeriod, hdeg] at hle; omega
  have hrot2_ne : ∀ d : M.D, (M.rot ^ 2) d ≠ d := fun d h ↦ by
    have hle : Function.minimalPeriod M.rot d ≤ 2 :=
      (show Function.IsPeriodicPt M.rot 2 d by
        change (M.rot^[2]) d = d; rw [← Equiv.Perm.coe_pow]; exact h).minimalPeriod_le (by norm_num)
    rw [← vertexDegree_eq_minimalPeriod, hdeg] at hle; omega
  have hrot_ne_rot2 : ∀ d : M.D, M.rot d ≠ (M.rot ^ 2) d := fun d h ↦
    hrot_ne d (M.rot.injective (by rw [← Equiv.Perm.mul_apply, ← pow_two]; exact h.symm))
  have hf_ge2 : ∀ g : M.Face, 2 ≤ M.faceDegree g :=
    M.not_faceDegree_eq_one_of_unit_perimeter (fun v ↦ by rw [hdeg v]) hℓ hperim
  have hno_loop : ∀ d : M.D, M.vertexOf (M.edgeRev d) ≠ M.vertexOf d :=
    trivalent_no_loop_of_faceDegree_ge_two hdeg hf_ge2
  by_contra hlt
  have hf2 : M.faceDegree f = 2 := by have := hf_ge2 f; omega
  obtain ⟨x, rfl⟩ := M.faceOf_surjective f
  set y := M.facePerm x
  have hxy : x ≠ y := fun h ↦ by
    have hle : Function.minimalPeriod M.facePerm x ≤ 1 :=
      (show Function.IsPeriodicPt M.facePerm 1 x by
        change (M.facePerm^[1]) x = x; simpa using h.symm).minimalPeriod_le Nat.one_pos
    rw [← faceDegree_eq_minimalPeriod, hf2] at hle; omega
  have hfp_y : M.facePerm y = x := by
    have := M.pow_faceDegree_facePerm x
    rw [hf2, pow_two, Equiv.Perm.mul_apply] at this; exact this
  have hrev_x : M.edgeRev x = M.rot y := (M.rot_facePerm_eq x).symm
  have hrev_y : M.edgeRev y = M.rot x := by rw [← hfp_y]; exact (M.rot_facePerm_eq y).symm
  have hvxy : M.vertexOf x ≠ M.vertexOf y := fun hv ↦ by
    have := hno_loop x; rw [hrev_x, M.vertexOf_rot] at this; exact this hv.symm
  set zx := (M.rot ^ 2) x; set zy := (M.rot ^ 2) y
  have hvzx : M.vertexOf zx = M.vertexOf x := by
    simp [zx, pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot]
  have hvzy : M.vertexOf zy = M.vertexOf y := by
    simp [zy, pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot]
  set a0 := M.edgeRev zx; set b0 := M.edgeRev zy
  have hva_x : M.vertexOf a0 ≠ M.vertexOf x := by rw [← hvzx]; exact hno_loop zx
  have hva_y : M.vertexOf a0 ≠ M.vertexOf y := fun hva ↦ by
    rcases trivalent_sameVertex_cases hdeg hva with h | h | h
    · have := congrArg M.edgeRev h; rw [M.edgeRev_apply_apply, hrev_y] at this
      exact hrot_ne_rot2 x this.symm
    · have := congrArg M.edgeRev h
      rw [M.edgeRev_apply_apply, ← hrev_x, M.edgeRev_apply_apply] at this
      exact hrot2_ne x this
    · let g6 : Fin 6 → M.D
        | 0 => x | 1 => M.rot x | 2 => zx | 3 => y | 4 => M.rot y | 5 => zy
      have hsurj6 : Function.Surjective g6 := surj_of_isConnected_of_closed hconn g6 ⟨0⟩
        (fun i ↦ by
          fin_cases i
          · exact ⟨1, rfl⟩
          · exact ⟨2, by simp [g6, zx, pow_two, Equiv.Perm.mul_apply]⟩
          · exact ⟨0, by simp [g6, zx, ← Equiv.Perm.mul_apply, ← pow_succ', hrot3]⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, by simp [g6, zy, pow_two, Equiv.Perm.mul_apply]⟩
          · exact ⟨3, by simp [g6, zy, ← Equiv.Perm.mul_apply, ← pow_succ', hrot3]⟩)
        (fun i ↦ by
          fin_cases i
          · exact ⟨4, hrev_x⟩
          · exact ⟨3, by dsimp only [g6]; rw [← hrev_y, M.edgeRev_apply_apply]⟩
          · exact ⟨5, h⟩
          · exact ⟨1, hrev_y⟩
          · exact ⟨0, by dsimp only [g6]; rw [← hrev_x, M.edgeRev_apply_apply]⟩
          · exact ⟨2, by
              change M.edgeRev ((M.rot ^ 2) y) = zx
              rw [← h]; exact M.edgeRev_apply_apply zx⟩)
      have hle := Fintype.card_le_of_surjective g6 hsurj6
      rw [Fintype.card_fin, hcardD] at hle; omega
  have hvb_y : M.vertexOf b0 ≠ M.vertexOf y := by rw [← hvzy]; exact hno_loop zy
  have hvb_x : M.vertexOf b0 ≠ M.vertexOf x := fun hvb ↦ by
    rcases trivalent_sameVertex_cases hdeg hvb with h | h | h
    · have := congrArg M.edgeRev h; rw [M.edgeRev_apply_apply, hrev_x] at this
      exact hrot_ne_rot2 y this.symm
    · have := congrArg M.edgeRev h
      rw [M.edgeRev_apply_apply, ← hrev_y, M.edgeRev_apply_apply] at this
      exact hrot2_ne y this
    · have : a0 = zy := by
        have := congrArg M.edgeRev h; rw [M.edgeRev_apply_apply] at this; exact this.symm
      exact hva_y (by rw [this, hvzy])
  have hvb_a : M.vertexOf b0 ≠ M.vertexOf a0 :=
    twoGon_distinct_opposite_vertices hV hdeg hno_loop hrev_x hrev_y hvxy hva_x hva_y
  have hfour_v : (Finset.univ : Finset M.Vertex) =
      {M.vertexOf x, M.vertexOf y, M.vertexOf a0, M.vertexOf b0} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← M.vertexCount_def, hV,
      Finset.card_insert_of_notMem (by simp [hvxy, hva_x.symm, hvb_x.symm]),
      Finset.card_insert_of_notMem (by simp [hva_y.symm, hvb_y.symm]),
      Finset.card_pair hvb_a.symm]
  have hnot_xy : ∀ d : M.D, d = M.rot a0 ∨ d = (M.rot ^ 2) a0 →
      M.edgeRev d = M.rot b0 ∨ M.edgeRev d = (M.rot ^ 2) b0 := by
    intro d hd
    have hva_d : M.vertexOf d = M.vertexOf a0 := by
      rcases hd with rfl | rfl <;> simp [pow_two, Equiv.Perm.mul_apply, M.vertexOf_rot]
    have hne_a0 : d ≠ a0 := by rcases hd with rfl | rfl; exacts [hrot_ne a0, hrot2_ne a0]
    have hne_va : M.vertexOf (M.edgeRev d) ≠ M.vertexOf a0 := by rw [← hva_d]; exact hno_loop d
    have hne_vx : M.vertexOf (M.edgeRev d) ≠ M.vertexOf x := fun h ↦ by
      rcases trivalent_sameVertex_cases hdeg h with h' | h' | h'
      · have : d = M.rot y := by rw [← hrev_x, ← h', M.edgeRev_apply_apply]
        exact hva_y (by rw [← hva_d, this, M.vertexOf_rot])
      · have : d = y := by rw [← M.edgeRev_apply_apply d, h', ← hrev_y, M.edgeRev_apply_apply]
        exact hva_y (by rw [← hva_d, this])
      · exact hne_a0 (by rw [← M.edgeRev_apply_apply d, h'])
    have hne_vy : M.vertexOf (M.edgeRev d) ≠ M.vertexOf y := fun h ↦ by
      rcases trivalent_sameVertex_cases hdeg h with h' | h' | h'
      · have : d = M.rot x := by rw [← hrev_y, ← h', M.edgeRev_apply_apply]
        exact hva_x (by rw [← hva_d, this, M.vertexOf_rot])
      · have : d = x := by rw [← M.edgeRev_apply_apply d, h', ← hrev_x, M.edgeRev_apply_apply]
        exact hva_x (by rw [← hva_d, this])
      · exact hvb_a (by rw [← (show d = b0 by rw [← M.edgeRev_apply_apply d, h']), hva_d])
    have hmem := hfour_v ▸ Finset.mem_univ (M.vertexOf (M.edgeRev d))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases trivalent_sameVertex_cases hdeg (by tauto : M.vertexOf (M.edgeRev d) = M.vertexOf b0)
        with h' | h' | h'
    · exact absurd (by rw [← hva_d, (show d = zy by rw [← M.edgeRev_apply_apply d, h',
        M.edgeRev_apply_apply]), hvzy]) hva_y
    · exact Or.inl h'
    · exact Or.inr h'
  rcases hnot_xy (M.rot a0) (Or.inl rfl) with hsub2 | hsub1
  · have hrev_a2 : M.edgeRev ((M.rot ^ 2) a0) = (M.rot ^ 2) b0 :=
      (hnot_xy ((M.rot ^ 2) a0) (Or.inr rfl)).resolve_left fun h ↦
        hrot_ne_rot2 a0 (M.edgeRev.injective (hsub2.trans h.symm))
    exact not_twoGon_twist_of_trivalent hdeg hF hrev_x hrev_y hfour_v hsub2 hrev_a2
  · have hrev_a2 : M.edgeRev ((M.rot ^ 2) a0) = M.rot b0 :=
      (hnot_xy ((M.rot ^ 2) a0) (Or.inr rfl)).resolve_right fun h ↦
        hrot_ne_rot2 a0 (M.edgeRev.injective (hsub1.trans h.symm))
    exact not_twoGon_parallel_of_trivalent hdeg hF hℓ hperim hf_ge2 hf2 hxy hrev_x hrev_y hvxy
      hva_x hva_y hvb_x hvb_y hvb_a hsub1 hrev_a2

private theorem tetrahedral_weight_eq_of_unit_perimeter {w : tetrahedralRibbonGraph.Edge → ℝ}
    (hw_pos : ∀ e, 0 < w e)
    (hw_perim : ∀ g : tetrahedralRibbonGraph.Face,
      tetrahedralRibbonGraph.facePerimeterLinearMap w g = 1) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
      ∀ e : tetrahedralRibbonGraph.Edge, w e = tetrahedralWeight a b c e := by
  let fp12 : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.facePerm
  have hface_tri : ∀ x y z : Fin 12,
      (Finset.univ.filter fun u : Fin 12 ↦ fp12.SameCycle u x) = {x, y, z} →
      x ≠ y → x ≠ z → y ≠ z →
      w (tetrahedralRibbonGraph.edgeOf x) + w (tetrahedralRibbonGraph.edgeOf y) +
        w (tetrahedralRibbonGraph.edgeOf z) = 1 := fun x y z hs hxy hxz hyz ↦ by
    have hp := hw_perim (tetrahedralRibbonGraph.faceOf x)
    rw [tetrahedralRibbonGraph.facePerimeterLinearMap_apply] at hp
    have hsum : (∑ u ∈ Finset.univ.filter (fun u : tetrahedralRibbonGraph.D ↦
          tetrahedralRibbonGraph.faceOf u = tetrahedralRibbonGraph.faceOf x),
          tetrahedralRibbonGraph.dartWeight w u) =
        ∑ u ∈ ({x, y, z} : Finset (Fin 12)), w (tetrahedralRibbonGraph.edgeOf u) := by
      refine Finset.sum_equiv (Equiv.refl _ : tetrahedralRibbonGraph.D ≃ Fin 12) (fun u ↦ ?_)
        (fun u _ ↦ tetrahedralRibbonGraph.dartWeight_def w u)
      rw [← hs]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact tetrahedralRibbonGraph.faceOf_eq_faceOf_iff
    have hp' : (∑ u ∈ ({x, y, z} : Finset (Fin 12)), w (tetrahedralRibbonGraph.edgeOf u)) = 1 :=
      hsum.symm.trans hp
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hp'
    linarith
  have he30 : tetrahedralRibbonGraph.edgeOf (3 : Fin 12) =
      tetrahedralRibbonGraph.edgeOf (0 : Fin 12) :=
    tetrahedralRibbonGraph.edgeOf_edgeRev (0 : Fin 12)
  have he61 : tetrahedralRibbonGraph.edgeOf (6 : Fin 12) =
      tetrahedralRibbonGraph.edgeOf (1 : Fin 12) :=
    tetrahedralRibbonGraph.edgeOf_edgeRev (1 : Fin 12)
  have he92 : tetrahedralRibbonGraph.edgeOf (9 : Fin 12) =
      tetrahedralRibbonGraph.edgeOf (2 : Fin 12) :=
    tetrahedralRibbonGraph.edgeOf_edgeRev (2 : Fin 12)
  have he108 : tetrahedralRibbonGraph.edgeOf (10 : Fin 12) =
      tetrahedralRibbonGraph.edgeOf (8 : Fin 12) :=
    tetrahedralRibbonGraph.edgeOf_edgeRev (8 : Fin 12)
  have he114 : tetrahedralRibbonGraph.edgeOf (11 : Fin 12) =
      tetrahedralRibbonGraph.edgeOf (4 : Fin 12) :=
    tetrahedralRibbonGraph.edgeOf_edgeRev (4 : Fin 12)
  have he75 : tetrahedralRibbonGraph.edgeOf (7 : Fin 12) =
      tetrahedralRibbonGraph.edgeOf (5 : Fin 12) :=
    tetrahedralRibbonGraph.edgeOf_edgeRev (5 : Fin 12)
  have hf0 := hface_tri 0 5 6 (by decide) (by decide) (by decide) (by decide)
  have hf1 := hface_tri 1 8 9 (by decide) (by decide) (by decide) (by decide)
  have hf2 := hface_tri 2 11 3 (by decide) (by decide) (by decide) (by decide)
  have hf3 := hface_tri 4 10 7 (by decide) (by decide) (by decide) (by decide)
  rw [he61] at hf0; rw [he92] at hf1; rw [he114, he30] at hf2; rw [he108, he75] at hf3
  let a := w (tetrahedralRibbonGraph.edgeOf (0 : Fin 12))
  let b := w (tetrahedralRibbonGraph.edgeOf (1 : Fin 12))
  let c := w (tetrahedralRibbonGraph.edgeOf (2 : Fin 12))
  have hw8 : w (tetrahedralRibbonGraph.edgeOf (8 : Fin 12)) = a := by dsimp only [a, b, c]; linarith
  have hw4 : w (tetrahedralRibbonGraph.edgeOf (4 : Fin 12)) = b := by dsimp only [a, b, c]; linarith
  have hw5 : w (tetrahedralRibbonGraph.edgeOf (5 : Fin 12)) = c := by dsimp only [a, b, c]; linarith
  refine ⟨a, b, c, hw_pos _, hw_pos _, hw_pos _, by dsimp only [a, b, c]; linarith, fun e ↦ ?_⟩
  obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
  let d' : Fin 12 := d
  change w (tetrahedralRibbonGraph.edgeOf d') =
    tetrahedralWeight a b c (tetrahedralRibbonGraph.edgeOf d')
  match d' with
  | 0 => rw [tetrahedralWeight_edgeOf]; rfl
  | 1 => rw [tetrahedralWeight_edgeOf]; rfl
  | 2 => rw [tetrahedralWeight_edgeOf]; rfl
  | 3 => rw [tetrahedralWeight_edgeOf, he30]; rfl
  | 4 => rw [tetrahedralWeight_edgeOf]; exact hw4
  | 5 => rw [tetrahedralWeight_edgeOf]; exact hw5
  | 6 => rw [tetrahedralWeight_edgeOf, he61]; rfl
  | 7 => rw [tetrahedralWeight_edgeOf, he75]; exact hw5
  | 8 => rw [tetrahedralWeight_edgeOf]; exact hw8
  | 9 => rw [tetrahedralWeight_edgeOf, he92]; rfl
  | 10 => rw [tetrahedralWeight_edgeOf, he108]; exact hw8
  | 11 => rw [tetrahedralWeight_edgeOf, he114]; exact hw4

/-- **Combinatorial tetrahedral ($K_4$) classification**: every connected `4`-vertex trivalent
`4`-face metric ribbon graph with unit face perimeters is metric-isomorphic to
`(tetrahedralRibbonGraph, tetrahedralWeight a b c)` with `a, b, c > 0` and `a + b + c = 1`. -/
theorem exists_tetrahedral_iso_of_deg_three {M : RibbonGraph.{0}} {ℓ : M.Edge → ℝ}
    (hconn : M.IsConnected) (hV : M.vertexCount = 4) (htriv : M.IsTrivalent)
    (hF : M.faceCount = 4) (hℓ : M.IsMetric ℓ)
    (hperim : ∀ f : M.Face, M.facePerimeterLinearMap ℓ f = 1) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
      PaperLib.RibbonGraph.AreMetricIso tetrahedralRibbonGraph (tetrahedralWeight a b c) M ℓ := by
  have hℓ_pos : ∀ e, 0 < ℓ e := (M.isMetric_iff ℓ).mp hℓ
  have hdeg : ∀ v : M.Vertex, M.vertexDegree v = 3 := M.isTrivalent_iff.mp htriv
  have hcardD : Fintype.card M.D = 12 := by
    rw [← M.sum_vertexDegree_eq_card_D, Finset.sum_congr rfl (fun v _ ↦ hdeg v),
      Finset.sum_const, Finset.card_univ, ← M.vertexCount_def, hV]; rfl
  have hrot3 := trivalent_rot_three hdeg
  have hrot_inv := trivalent_rot_inv_eq_sq hdeg
  have hf_ge3 : ∀ f : M.Face, 3 ≤ M.faceDegree f :=
    faceDegree_ge_three_of_trivalent_fourVertex hconn hV hdeg hF hℓ hperim
  have hf_eq3 : ∀ f : M.Face, M.faceDegree f = 3 := by
    intro f; by_contra hne
    have hgt : 3 < M.faceDegree f := by have := hf_ge3 f; omega
    have hsum_gt : 12 < ∑ g : M.Face, M.faceDegree g := by
      calc 12 = ∑ _g : M.Face, (3 : ℕ) := by
              rw [Finset.sum_const, Finset.card_univ, ← M.faceCount_def, hF]; rfl
        _ < ∑ g : M.Face, M.faceDegree g :=
              Finset.sum_lt_sum (fun g _ ↦ hf_ge3 g) ⟨f, Finset.mem_univ f, hgt⟩
    rw [M.sum_faceDegree_eq_card_D, hcardD] at hsum_gt; omega
  have hfp3 : ∀ d : M.D, (M.facePerm ^ 3) d = d := fun d ↦ by
    have := M.pow_faceDegree_facePerm d; rwa [hf_eq3] at this
  have hrev_of_fp3 : ∀ d : M.D,
      M.edgeRev ((M.rot ^ 2) (M.edgeRev d)) = M.rot (M.edgeRev (M.rot d)) := fun d ↦ by
    have h1 := hfp3 d
    rw [pow_succ', pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h1
    have h2 : M.facePerm (M.facePerm d) = M.facePerm⁻¹ d := by
      apply M.facePerm.injective
      exact h1.trans (show M.facePerm (M.facePerm⁻¹ d) = d by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]).symm
    rw [M.facePerm_apply_eq, M.facePerm_apply_eq,
      show M.facePerm⁻¹ d = M.edgeRev (M.rot d) by
        rw [M.facePerm_def, inv_inv, Equiv.Perm.mul_apply]] at h2
    have h3 := congrArg M.rot h2
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hrot_inv] at h3
    exact h3
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hconn).1
  let d1 := M.rot d₀; let d2 := (M.rot ^ 2) d₀
  let d3 := M.edgeRev d₀; let d4 := M.rot d3; let d5 := (M.rot ^ 2) d3
  let d6 := M.edgeRev d1; let d7 := M.rot d6; let d8 := (M.rot ^ 2) d6
  let d9 := M.edgeRev d2; let d10 := M.rot d9; let d11 := (M.rot ^ 2) d9
  have hrev5 : M.edgeRev d5 = d7 := hrev_of_fp3 d₀
  have hrev8 : M.edgeRev d8 = d10 := by
    have h := hrev_of_fp3 d1
    simpa only [d1, d2, d6, d8, d9, d10, pow_two, Equiv.Perm.mul_apply] using h
  have hrev11 : M.edgeRev d11 = d4 := by
    have h := hrev_of_fp3 d2
    have hrot_d2 : M.rot d2 = d₀ := by
      dsimp only [d2]; rw [← Equiv.Perm.mul_apply, ← pow_succ', hrot3]
    simpa only [d2, d3, d4, d9, d11, hrot_d2] using h
  let f : Fin 12 → M.D
    | 0 => d₀ | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5
    | 6 => d6 | 7 => d7 | 8 => d8 | 9 => d9 | 10 => d10 | 11 => d11
  have hmap_rot : ∀ i : Fin 12, f (tetrahedralRibbonGraph.rot i) = M.rot (f i) := by
    intro i; fin_cases i
    · rfl
    · change (M.rot ^ 2) d₀ = M.rot (M.rot d₀); rw [pow_two, Equiv.Perm.mul_apply]
    · change d₀ = M.rot ((M.rot ^ 2) d₀); rw [← Equiv.Perm.mul_apply, ← pow_succ', hrot3]
    · rfl
    · change (M.rot ^ 2) d3 = M.rot (M.rot d3); rw [pow_two, Equiv.Perm.mul_apply]
    · change d3 = M.rot ((M.rot ^ 2) d3); rw [← Equiv.Perm.mul_apply, ← pow_succ', hrot3]
    · rfl
    · change (M.rot ^ 2) d6 = M.rot (M.rot d6); rw [pow_two, Equiv.Perm.mul_apply]
    · change d6 = M.rot ((M.rot ^ 2) d6); rw [← Equiv.Perm.mul_apply, ← pow_succ', hrot3]
    · rfl
    · change (M.rot ^ 2) d9 = M.rot (M.rot d9); rw [pow_two, Equiv.Perm.mul_apply]
    · change d9 = M.rot ((M.rot ^ 2) d9); rw [← Equiv.Perm.mul_apply, ← pow_succ', hrot3]
  have hmap_rev : ∀ i : Fin 12, f (tetrahedralRibbonGraph.edgeRev i) = M.edgeRev (f i) := by
    intro i; fin_cases i
    · rfl
    · rfl
    · rfl
    · exact (M.edgeRev_apply_apply d₀).symm
    · exact (M.edgeRev_apply_apply d11).symm.trans (congrArg M.edgeRev hrev11)
    · exact hrev5.symm
    · exact (M.edgeRev_apply_apply d1).symm
    · exact (M.edgeRev_apply_apply d5).symm.trans (congrArg M.edgeRev hrev5)
    · exact hrev8.symm
    · exact (M.edgeRev_apply_apply d2).symm
    · exact (M.edgeRev_apply_apply d8).symm.trans (congrArg M.edgeRev hrev8)
    · exact hrev11.symm
  have hsurj : Function.Surjective f := surj_of_isConnected_of_closed hconn f ⟨0⟩
    (fun i ↦ ⟨tetrahedralRibbonGraph.rot i, (hmap_rot i).symm⟩)
    (fun i ↦ ⟨tetrahedralRibbonGraph.edgeRev i, (hmap_rev i).symm⟩)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by rw [Fintype.card_fin, hcardD]⟩
  let φ : tetrahedralRibbonGraph.Iso M :=
    { dart := Equiv.ofBijective f hbij, map_rot := hmap_rot, map_edgeRev := hmap_rev }
  let w : tetrahedralRibbonGraph.Edge → ℝ := fun e ↦ ℓ (φ.edgeEquiv e)
  have hw_perim : ∀ g : tetrahedralRibbonGraph.Face,
      tetrahedralRibbonGraph.facePerimeterLinearMap w g = 1 := fun g ↦ by
    have hmet : PaperLib.RibbonGraph.Iso.IsMetricIso φ w ℓ :=
      (PaperLib.RibbonGraph.Iso.isMetricIso_iff φ w ℓ).mpr fun _ ↦ rfl
    rw [← hmet.facePerimeterLinearMap_eq g, hperim]
  obtain ⟨a, b, c, ha, hb, hc, habc, hw_eq⟩ :=
    tetrahedral_weight_eq_of_unit_perimeter (fun e ↦ hℓ_pos (φ.edgeEquiv e)) hw_perim
  exact ⟨a, b, c, ha, hb, hc, habc,
    (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr
      ⟨φ, (PaperLib.RibbonGraph.Iso.isMetricIso_iff φ _ _).mpr hw_eq⟩⟩

end PaperLib.RibbonGraph
